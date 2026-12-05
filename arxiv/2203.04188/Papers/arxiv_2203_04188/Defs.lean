module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Yu, Purnanand Elango, Behçet Açıkmeşe,
   Ufuk Topcu, "Extrapolated Proportional-Integral Projected Gradient Method for Conic
   Optimization", arXiv:2203.04188, https://arxiv.org/abs/2203.04188. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.Defs
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Convex.Recession.Basic

/-!
# Definitions and Preliminaries for Extrapolated PIPG (`arXiv:2203.04188`)

Formalizes the definitions, geometric primitives, conic optimization problem, primal/dual
infeasibility certificates, matrix-weighted inner products and norms, averaged operators, and the
extrapolated proportional-integral projected gradient method (Algorithm 1, `xPIPG`) from Sections
I–III of Yue Yu, Purnanand Elango, Behçet Açıkmeşe, and Ufuk Topcu, *"Extrapolated
Proportional-Integral Projected Gradient Method for Conic Optimization"* (`arXiv:2203.04188`).

## Main declarations

- **Section I (Conic optimization and infeasibility certificates)**:
  - `Papers.arxiv_2203_04188.matVec`, `Papers.arxiv_2203_04188.matVecLin`,
    `Papers.arxiv_2203_04188.conicObjective`, `Papers.arxiv_2203_04188.conicFeasibleSet`.
  - `Papers.arxiv_2203_04188.IsPrimalInfeasibilityProof`,
    `Papers.arxiv_2203_04188.IsPrimalInfeasible`,
    `Papers.arxiv_2203_04188.conicFeasibleSet_eq_empty_of_isPrimalInfeasibilityProof`.
  - `Papers.arxiv_2203_04188.IsDualInfeasibilityProof`,
    `Papers.arxiv_2203_04188.IsDualInfeasible`,
    `Papers.arxiv_2203_04188.conicObjective_ray_eq_of_isDualInfeasibilityProof`.
- **Section II (Notation, convex cones, projections, and averaged operators)**:
  - `Papers.arxiv_2203_04188.weightedInner`, `Papers.arxiv_2203_04188.weightedNorm`,
    `Papers.arxiv_2203_04188.weightedBilinForm`,
    `Papers.arxiv_2203_04188.isInnerProductForm_weightedBilinForm`.
  - `Papers.arxiv_2203_04188.IsConvexCone`, `Papers.arxiv_2203_04188.setDist`,
    `Papers.arxiv_2203_04188.proj`, `Papers.arxiv_2203_04188.normalCone`,
    `Papers.arxiv_2203_04188.recessionCone`, `Papers.arxiv_2203_04188.supportFun`,
    `Papers.arxiv_2203_04188.polarCone`, `Papers.arxiv_2203_04188.IsWeightedAveraged`.
- **Section III (Algorithm 1 `xPIPG`, Assumption 1, and block metric matrix)**:
  - `Papers.arxiv_2203_04188.BasicAssumption`, `Papers.arxiv_2203_04188.StepSizeCondition`.
  - `Papers.arxiv_2203_04188.xpipgZStep`, `Papers.arxiv_2203_04188.xpipgWStep`,
    `Papers.arxiv_2203_04188.xpipgXiStep`, `Papers.arxiv_2203_04188.xpipgEtaStep`,
    `Papers.arxiv_2203_04188.xpipgStateStep`, `Papers.arxiv_2203_04188.xpipgState`,
    `Papers.arxiv_2203_04188.xpipgXi`, `Papers.arxiv_2203_04188.xpipgEta`,
    `Papers.arxiv_2203_04188.xpipgZ`, `Papers.arxiv_2203_04188.xpipgW`,
    `Papers.arxiv_2203_04188.xpipgZHat`, `Papers.arxiv_2203_04188.xpipgWHat`.
  - `Papers.arxiv_2203_04188.XpipgResult`, `Papers.arxiv_2203_04188.xpipgTerminate`,
    `Papers.arxiv_2203_04188.stackVec`, `Papers.arxiv_2203_04188.fstVec`,
    `Papers.arxiv_2203_04188.sndVec`, `Papers.arxiv_2203_04188.xpipgZeta`,
    `Papers.arxiv_2203_04188.xpipgOperator`, `Papers.arxiv_2203_04188.blockMetricMatrix`,
    `Papers.arxiv_2203_04188.IsPrimalDualOptimal`.
-/

public section

open scoped InnerProductSpace Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2203_04188

/-! ### Matrix action on `EuclideanSpace` and matrix-weighted inner product / norm -/

section MatrixAndWeightedNorm

/-- Action of a real matrix `A : Matrix q p ℝ` on `z : EuclideanSpace ℝ p`. -/
def matVec {p q : Type*} [Fintype p] (A : Matrix q p ℝ) (z : EuclideanSpace ℝ p) :
    EuclideanSpace ℝ q :=
  WithLp.toLp 2 (A.mulVec z.ofLp)

/-- Definitional unfolding of `matVec`. -/
theorem matVec_def {p q : Type*} [Fintype p] (A : Matrix q p ℝ) (z : EuclideanSpace ℝ p) :
    matVec A z = WithLp.toLp 2 (A.mulVec z.ofLp) := by rfl

/-- Coordinate evaluation of `matVec A z` via `Matrix.mulVec`. -/
@[simp] theorem ofLp_matVec {p q : Type*} [Fintype p] (A : Matrix q p ℝ)
    (z : EuclideanSpace ℝ p) : (matVec A z).ofLp = A.mulVec z.ofLp := by rfl

@[simp] theorem matVec_zero {p q : Type*} [Fintype p] (A : Matrix q p ℝ) :
    matVec A 0 = 0 := by ext i; simp [ofLp_matVec]

@[simp] theorem matVec_zero_left {p q : Type*} [Fintype p] (z : EuclideanSpace ℝ p) :
    matVec (0 : Matrix q p ℝ) z = 0 := by ext i; simp [ofLp_matVec]

@[simp] theorem matVec_add {p q : Type*} [Fintype p] (A : Matrix q p ℝ)
    (x y : EuclideanSpace ℝ p) : matVec A (x + y) = matVec A x + matVec A y := by
  ext i; simp [ofLp_matVec, Matrix.mulVec_add]

@[simp] theorem matVec_sub {p q : Type*} [Fintype p] (A : Matrix q p ℝ)
    (x y : EuclideanSpace ℝ p) : matVec A (x - y) = matVec A x - matVec A y := by
  ext i; simp [ofLp_matVec, Matrix.mulVec_sub]

@[simp] theorem matVec_neg {p q : Type*} [Fintype p] (A : Matrix q p ℝ)
    (x : EuclideanSpace ℝ p) : matVec A (-x) = -matVec A x := by
  ext i; simp [ofLp_matVec, Matrix.mulVec_neg]

@[simp] theorem matVec_smul {p q : Type*} [Fintype p] (A : Matrix q p ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ p) : matVec A (c • x) = c • matVec A x := by
  ext i; simp [ofLp_matVec, Matrix.mulVec_smul]

@[simp] theorem matVec_add_left {p q : Type*} [Fintype p] (A B : Matrix q p ℝ)
    (x : EuclideanSpace ℝ p) : matVec (A + B) x = matVec A x + matVec B x := by
  ext i; simp [ofLp_matVec, Matrix.add_mulVec]

@[simp] theorem matVec_sub_left {p q : Type*} [Fintype p] (A B : Matrix q p ℝ)
    (x : EuclideanSpace ℝ p) : matVec (A - B) x = matVec A x - matVec B x := by
  ext i; simp [ofLp_matVec, Matrix.sub_mulVec]

@[simp] theorem matVec_neg_left {p q : Type*} [Fintype p] (A : Matrix q p ℝ)
    (x : EuclideanSpace ℝ p) : matVec (-A) x = -matVec A x := by
  ext i; simp [ofLp_matVec, Matrix.neg_mulVec]

@[simp] theorem matVec_smul_left {p q : Type*} [Fintype p] (c : ℝ) (A : Matrix q p ℝ)
    (x : EuclideanSpace ℝ p) : matVec (c • A) x = c • matVec A x := by
  ext i; simp [ofLp_matVec, Matrix.smul_mulVec]

@[simp] theorem matVec_one {p : Type*} [Fintype p] [DecidableEq p] (x : EuclideanSpace ℝ p) :
    matVec (1 : Matrix p p ℝ) x = x := by ext i; simp [ofLp_matVec]

/-- Linear map packaging of `matVec A`. -/
def matVecLin {p q : Type*} [Fintype p] (A : Matrix q p ℝ) :
    EuclideanSpace ℝ p →ₗ[ℝ] EuclideanSpace ℝ q where
  toFun := matVec A
  map_add' := matVec_add A
  map_smul' := matVec_smul A

@[simp] theorem matVecLin_apply {p q : Type*} [Fintype p] (A : Matrix q p ℝ)
    (z : EuclideanSpace ℝ p) : matVecLin A z = matVec A z := by rfl

/-- Composition of `matVec` corresponds to matrix multiplication. -/
theorem matVec_matVec {p q r : Type*} [Fintype p] [Fintype q]
    (B : Matrix r q ℝ) (A : Matrix q p ℝ) (x : EuclideanSpace ℝ p) :
    matVec B (matVec A x) = matVec (B * A) x := by
  ext i; simp [ofLp_matVec, Matrix.mulVec_mulVec]

/-- Inner product with `matVec A y` equals dot product `x.ofLp ⬝ᵥ A.mulVec y.ofLp`. -/
theorem inner_matVec_eq_dotProduct {p : Type*} [Fintype p] (A : Matrix p p ℝ)
    (x y : EuclideanSpace ℝ p) : ⟪x, matVec A y⟫_ℝ = dotProduct x.ofLp (A.mulVec y.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_matVec, dotProduct_comm]

/-- Adjoint identity for `matVec`: `⟪x, matVec Aᵀ y⟫_ℝ = ⟪matVec A x, y⟫_ℝ`. -/
theorem inner_matVec_transpose {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix q p ℝ) (x : EuclideanSpace ℝ p) (y : EuclideanSpace ℝ q) :
    ⟪x, matVec Aᵀ y⟫_ℝ = ⟪matVec A x, y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, ofLp_matVec, ofLp_matVec, dotProduct_comm,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Adjoint identity on the left: `⟪matVec Aᵀ y, x⟫_ℝ = ⟪y, matVec A x⟫_ℝ`. -/
theorem inner_matVec_transpose_left {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix q p ℝ) (y : EuclideanSpace ℝ q) (x : EuclideanSpace ℝ p) :
    ⟪matVec Aᵀ y, x⟫_ℝ = ⟪y, matVec A x⟫_ℝ := by
  rw [real_inner_comm, inner_matVec_transpose, real_inner_comm]

/-- For a symmetric matrix `P`, `⟪x, matVec P y⟫_ℝ = ⟪matVec P x, y⟫_ℝ`. -/
theorem inner_matVec_of_isSymm {p : Type*} [Fintype p] {P : Matrix p p ℝ} (hP : P.IsSymm)
    (x y : EuclideanSpace ℝ p) : ⟪x, matVec P y⟫_ℝ = ⟪matVec P x, y⟫_ℝ := by
  have h := inner_matVec_transpose P x y; rwa [hP.eq] at h

/-- Operator norm bound `‖matVec A x‖ ≤ ‖A‖ * ‖x‖`. -/
theorem norm_matVec_le {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (A : Matrix q p ℝ) (x : EuclideanSpace ℝ p) : ‖matVec A x‖ ≤ ‖A‖ * ‖x‖ :=
  Matrix.l2_opNorm_mulVec A x

/-- For a positive semidefinite matrix `P`, `0 ≤ ⟪x, matVec P x⟫_ℝ`. -/
theorem inner_matVec_self_nonneg {p : Type*} [Fintype p] {P : Matrix p p ℝ} (hP : P.PosSemidef)
    (x : EuclideanSpace ℝ p) : 0 ≤ ⟪x, matVec P x⟫_ℝ := by
  rw [inner_matVec_eq_dotProduct]; simpa using hP.dotProduct_mulVec_nonneg x.ofLp

/-- For a positive semidefinite matrix `P`, `⟪x, matVec P x⟫_ℝ = 0 ↔ matVec P x = 0`. -/
theorem inner_matVec_self_eq_zero_iff {p : Type*} [Fintype p] {P : Matrix p p ℝ}
    (hP : P.PosSemidef) (x : EuclideanSpace ℝ p) :
    ⟪x, matVec P x⟫_ℝ = 0 ↔ matVec P x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, inner_zero_right]⟩
  set y := matVec P x
  set a := ⟪y, y⟫_ℝ
  set b := ⟪y, matVec P y⟫_ℝ
  have hPsym : P.IsSymm := hP.isHermitian
  have hb_nonneg : 0 ≤ b := inner_matVec_self_nonneg hP y
  have hxy : ⟪x, matVec P y⟫_ℝ = a := by rw [inner_matVec_of_isSymm hPsym x y]
  have hyx : ⟪y, matVec P x⟫_ℝ = a := rfl
  have hyPy : ⟪y, matVec P y⟫_ℝ = b := rfl
  have hu := inner_matVec_self_nonneg hP ((b + 1) • x - a • y)
  simp only [matVec_sub, matVec_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real] at hu
  rw [h0, hxy, hyx, hyPy] at hu
  have ha_sq : a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a, hb_nonneg]
  have ha0 : a = 0 := by nlinarith [sq_nonneg a, ha_sq]
  exact inner_self_eq_zero.mp ha0

variable {p : Type*} [Fintype p]

/-- Matrix-weighted inner product `⟪z, z'⟫_M := ⟪z, M z'⟫_ℝ` (`preliminary.tex:4`). -/
noncomputable def weightedInner (M : Matrix p p ℝ) (z z' : EuclideanSpace ℝ p) : ℝ :=
  ⟪z, matVec M z'⟫_ℝ

/-- Definitional unfolding of `weightedInner`. -/
theorem weightedInner_def (M : Matrix p p ℝ) (z z' : EuclideanSpace ℝ p) :
    weightedInner M z z' = ⟪z, matVec M z'⟫_ℝ := by rfl

/-- Bilinear form representation of `weightedInner M`. -/
noncomputable def weightedBilinForm (M : Matrix p p ℝ) :
    EuclideanSpace ℝ p →ₗ[ℝ] EuclideanSpace ℝ p →ₗ[ℝ] ℝ :=
  (innerₗ (EuclideanSpace ℝ p)).compl₂ (matVecLin M)

/-- Evaluation of `weightedBilinForm M` equals `weightedInner M`. -/
@[simp] theorem weightedBilinForm_apply (M : Matrix p p ℝ) (z z' : EuclideanSpace ℝ p) :
    weightedBilinForm M z z' = weightedInner M z z' := by rfl

/-- When `M` is positive definite (`M.PosDef`), `weightedBilinForm M` is an inner product form. -/
theorem isInnerProductForm_weightedBilinForm {M : Matrix p p ℝ} (hM : M.PosDef) :
    IsInnerProductForm (weightedBilinForm M) := by
  rw [isInnerProductForm_iff]
  have hsymm : M.IsSymm := hM.isHermitian
  refine ⟨fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [weightedBilinForm_apply, weightedInner_def]
    rw [inner_matVec_of_isSymm hsymm, real_inner_comm]
  · simp only [weightedBilinForm_apply, weightedInner_def, inner_matVec_eq_dotProduct]
    have hx' : x.ofLp ≠ 0 := fun h ↦ hx (by ext i; exact congrFun h i)
    simpa using hM.dotProduct_mulVec_pos hx'

/-- Matrix-weighted norm `‖z‖_M := √⟪z, M z⟫` (`preliminary.tex:4`). -/
noncomputable def weightedNorm (M : Matrix p p ℝ) (z : EuclideanSpace ℝ p) : ℝ :=
  Real.sqrt (weightedInner M z z)

/-- Definitional unfolding of `weightedNorm`. -/
theorem weightedNorm_def (M : Matrix p p ℝ) (z : EuclideanSpace ℝ p) :
    weightedNorm M z = Real.sqrt (weightedInner M z z) := by rfl

/-- `weightedNorm M` agrees with `formNorm (weightedBilinForm M)`. -/
theorem weightedNorm_eq_formNorm (M : Matrix p p ℝ) (z : EuclideanSpace ℝ p) :
    weightedNorm M z = formNorm (weightedBilinForm M) z := by
  rw [weightedNorm_def, formNorm_def, weightedBilinForm_apply]

/-- For positive definite `M`, `weightedNorm M z ^ 2 = weightedInner M z z`. -/
theorem weightedNorm_sq {M : Matrix p p ℝ} (hM : M.PosDef) (z : EuclideanSpace ℝ p) :
    weightedNorm M z ^ 2 = weightedInner M z z := by
  rw [weightedNorm_eq_formNorm, ← weightedBilinForm_apply]
  exact formNorm_sq (isInnerProductForm_weightedBilinForm hM) z

theorem weightedNorm_nonneg (M : Matrix p p ℝ) (z : EuclideanSpace ℝ p) :
    0 ≤ weightedNorm M z := Real.sqrt_nonneg _

@[simp] theorem weightedNorm_zero (M : Matrix p p ℝ) : weightedNorm M 0 = 0 := by
  rw [weightedNorm_eq_formNorm]; exact formNorm_zero (weightedBilinForm M)

theorem weightedNorm_eq_zero_iff {M : Matrix p p ℝ} (hM : M.PosDef) {z : EuclideanSpace ℝ p} :
    weightedNorm M z = 0 ↔ z = 0 := by
  rw [weightedNorm_eq_formNorm]
  exact formNorm_eq_zero_iff (isInnerProductForm_weightedBilinForm hM)

theorem weightedNorm_sub_comm (M : Matrix p p ℝ) (x y : EuclideanSpace ℝ p) :
    weightedNorm M (x - y) = weightedNorm M (y - x) := by
  rw [weightedNorm_eq_formNorm, weightedNorm_eq_formNorm]
  exact formNorm_sub_comm (weightedBilinForm M) x y

end MatrixAndWeightedNorm

/-! ### Section I: Conic optimization and primal/dual infeasibility certificates -/

section ConicOptimization

variable {n m : ℕ}

/-- Quadratic objective function `(1/2) zᵀ P z + qᵀ z` of the conic optimization problem (1)
(`introduction.tex:6`, `opt: conic`). -/
noncomputable def conicObjective (P : Matrix (Fin n) (Fin n) ℝ) (q z : EuclideanSpace ℝ (Fin n)) :
    ℝ := (1 / 2 : ℝ) * ⟪z, matVec P z⟫_ℝ + ⟪q, z⟫_ℝ

theorem conicObjective_def (P : Matrix (Fin n) (Fin n) ℝ) (q z : EuclideanSpace ℝ (Fin n)) :
    conicObjective P q z = (1 / 2 : ℝ) * ⟪z, matVec P z⟫_ℝ + ⟪q, z⟫_ℝ := by rfl

/-- Primal feasible set `{z ∈ D | H z - g ∈ K}` of the conic optimization problem (1)
(`introduction.tex:7`, `opt: conic`). -/
def conicFeasibleSet (H : Matrix (Fin m) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m))) :
    Set (EuclideanSpace ℝ (Fin n)) := {z ∈ D | matVec H z - g ∈ K}

theorem conicFeasibleSet_def (H : Matrix (Fin m) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m))) :
    conicFeasibleSet H g D K = {z ∈ D | matVec H z - g ∈ K} := by rfl

@[simp] theorem mem_conicFeasibleSet_iff {H : Matrix (Fin m) (Fin n) ℝ}
    {g : EuclideanSpace ℝ (Fin m)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin m))} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ conicFeasibleSet H g D K ↔ z ∈ D ∧ matVec H z - g ∈ K := by rfl

/-- A vector `wBar ∈ ℝ^m` is a *proof of primal infeasibility* (`introduction.tex:13-16`,
Eq. (2), `eqn: primal inf`) if `{⟪H z - g, wBar⟫ | z ∈ D}` is bounded below,
`{⟪y, wBar⟫ | y ∈ K}` is bounded above, and
`inf_{z ∈ D} ⟪H z - g, wBar⟫ > sup_{y ∈ K} ⟪y, wBar⟫`. -/
def IsPrimalInfeasibilityProof (H : Matrix (Fin m) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (wBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  BddBelow ((fun z ↦ ⟪matVec H z - g, wBar⟫_ℝ) '' D) ∧
    BddAbove ((fun y ↦ ⟪y, wBar⟫_ℝ) '' K) ∧
    sSup ((fun y ↦ ⟪y, wBar⟫_ℝ) '' K) < sInf ((fun z ↦ ⟪matVec H z - g, wBar⟫_ℝ) '' D)

theorem isPrimalInfeasibilityProof_def (H : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin m)) (D : Set (EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin m))) (wBar : EuclideanSpace ℝ (Fin m)) :
    IsPrimalInfeasibilityProof H g D K wBar =
      (BddBelow ((fun z ↦ ⟪matVec H z - g, wBar⟫_ℝ) '' D) ∧
        BddAbove ((fun y ↦ ⟪y, wBar⟫_ℝ) '' K) ∧
        sSup ((fun y ↦ ⟪y, wBar⟫_ℝ) '' K) <
          sInf ((fun z ↦ ⟪matVec H z - g, wBar⟫_ℝ) '' D)) := by rfl

@[simp] theorem isPrimalInfeasibilityProof_iff {H : Matrix (Fin m) (Fin n) ℝ}
    {g : EuclideanSpace ℝ (Fin m)} {D : Set (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin m))} {wBar : EuclideanSpace ℝ (Fin m)} :
    IsPrimalInfeasibilityProof H g D K wBar ↔
      BddBelow ((fun z ↦ ⟪matVec H z - g, wBar⟫_ℝ) '' D) ∧
        BddAbove ((fun y ↦ ⟪y, wBar⟫_ℝ) '' K) ∧
        sSup ((fun y ↦ ⟪y, wBar⟫_ℝ) '' K) <
          sInf ((fun z ↦ ⟪matVec H z - g, wBar⟫_ℝ) '' D) := by rfl

/-- Conic optimization (1) is *primal infeasible* in the sense of Eq. (2) (`eqn: primal inf`) if
there exists a proof of primal infeasibility `wBar ∈ ℝ^m`. -/
def IsPrimalInfeasible (H : Matrix (Fin m) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ wBar : EuclideanSpace ℝ (Fin m), IsPrimalInfeasibilityProof H g D K wBar

theorem isPrimalInfeasible_def (H : Matrix (Fin m) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m))) :
    IsPrimalInfeasible H g D K =
      ∃ wBar : EuclideanSpace ℝ (Fin m), IsPrimalInfeasibilityProof H g D K wBar := by rfl

/-- Any proof of primal infeasibility `wBar` separates `{H z - g | z ∈ D}` from `K` and certifies
that `conicFeasibleSet H g D K = ∅`. -/
theorem conicFeasibleSet_eq_empty_of_isPrimalInfeasibilityProof
    {H : Matrix (Fin m) (Fin n) ℝ} {g : EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin m))}
    {wBar : EuclideanSpace ℝ (Fin m)} (hw : IsPrimalInfeasibilityProof H g D K wBar) :
    conicFeasibleSet H g D K = ∅ := by
  rcases hw with ⟨hbddD, hbddK, hlt⟩
  refine Set.eq_empty_of_forall_notMem fun z ⟨hzD, hzK⟩ ↦ ?_
  have h1 := csInf_le hbddD ⟨z, hzD, rfl⟩
  have h2 := le_csSup hbddK ⟨matVec H z - g, hzK, rfl⟩
  linarith

/-- A vector `zBar ∈ ℝ^n` is a *proof of dual infeasibility* (`introduction.tex:16-20`, Eq. (3),
`eqn: dual inf`) if `P zBar = 0`, `⟪q, zBar⟫ < 0`, `H zBar ∈ K`, and `z + zBar ∈ D` for all
`z ∈ D`. -/
def IsDualInfeasibilityProof (P : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin m) (Fin n) ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin m))) (zBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  matVec P zBar = 0 ∧ ⟪q, zBar⟫_ℝ < 0 ∧ matVec H zBar ∈ K ∧ ∀ z ∈ D, z + zBar ∈ D

theorem isDualInfeasibilityProof_def (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin m) (Fin n) ℝ)
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (zBar : EuclideanSpace ℝ (Fin n)) :
    IsDualInfeasibilityProof P q H D K zBar =
      (matVec P zBar = 0 ∧ ⟪q, zBar⟫_ℝ < 0 ∧ matVec H zBar ∈ K ∧
        ∀ z ∈ D, z + zBar ∈ D) := by rfl

@[simp] theorem isDualInfeasibilityProof_iff {P : Matrix (Fin n) (Fin n) ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin m) (Fin n) ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin m))}
    {zBar : EuclideanSpace ℝ (Fin n)} :
    IsDualInfeasibilityProof P q H D K zBar ↔
      matVec P zBar = 0 ∧ ⟪q, zBar⟫_ℝ < 0 ∧ matVec H zBar ∈ K ∧
        ∀ z ∈ D, z + zBar ∈ D := by rfl

/-- Conic optimization (1) is *dual infeasible* in the sense of Eq. (3) (`eqn: dual inf`) if
there exists a proof of dual infeasibility `zBar ∈ ℝ^n`. -/
def IsDualInfeasible (P : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin m) (Fin n) ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ zBar : EuclideanSpace ℝ (Fin n), IsDualInfeasibilityProof P q H D K zBar

theorem isDualInfeasible_def (P : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin m) (Fin n) ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin m))) :
    IsDualInfeasible P q H D K =
      ∃ zBar : EuclideanSpace ℝ (Fin n), IsDualInfeasibilityProof P q H D K zBar := by rfl

/-- Along a proof of dual infeasibility `zBar` (with symmetric `P`), the objective value satisfies
`conicObjective P q (z + t • zBar) = conicObjective P q z + t * ⟪q, zBar⟫_ℝ` with strict negative
slope `⟪q, zBar⟫_ℝ < 0`. -/
theorem conicObjective_ray_eq_of_isDualInfeasibilityProof
    {P : Matrix (Fin n) (Fin n) ℝ} (hPsym : P.IsSymm) {q : EuclideanSpace ℝ (Fin n)}
    {H : Matrix (Fin m) (Fin n) ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin m))} {zBar : EuclideanSpace ℝ (Fin n)}
    (hzBar : IsDualInfeasibilityProof P q H D K zBar) (z : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    conicObjective P q (z + t • zBar) = conicObjective P q z + t * ⟪q, zBar⟫_ℝ := by
  rcases hzBar with ⟨hPz, _, _, _⟩
  have hPz'' : ⟪zBar, matVec P z⟫_ℝ = 0 := by
    rw [inner_matVec_of_isSymm hPsym zBar z, hPz, inner_zero_left]
  simp only [conicObjective_def, matVec_add, matVec_smul, hPz, smul_zero, add_zero,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hPz'',
    RCLike.conj_to_real]
  ring

end ConicOptimization

/-! ### Section II: Convex cones, projections, recession/normal/polar cones, averaged operators -/

section Preliminaries

/-- A set `K ⊆ E` is a *convex cone* (`preliminary.tex:4`) if `K` is convex and `α • w ∈ K` for
all `w ∈ K` and `α ≥ 0`. -/
def IsConvexCone {E : Type*} [AddCommMonoid E] [Module ℝ E] (K : Set E) : Prop :=
  Convex ℝ K ∧ ∀ w ∈ K, ∀ α : ℝ, 0 ≤ α → α • w ∈ K

theorem isConvexCone_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (K : Set E) :
    IsConvexCone K = (Convex ℝ K ∧ ∀ w ∈ K, ∀ α : ℝ, 0 ≤ α → α • w ∈ K) := by rfl

@[simp] theorem isConvexCone_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : Set E} :
    IsConvexCone K ↔ Convex ℝ K ∧ ∀ w ∈ K, ∀ α : ℝ, 0 ≤ α → α • w ∈ K := by rfl

theorem IsConvexCone.convex {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : Set E}
    (hK : IsConvexCone K) : Convex ℝ K := hK.1

theorem IsConvexCone.smul_mem {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : Set E}
    (hK : IsConvexCone K) {w : E} (hw : w ∈ K) {α : ℝ} (hα : 0 ≤ α) : α • w ∈ K :=
  hK.2 w hw α hα

theorem IsConvexCone.zero_mem {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : Set E}
    (hK : IsConvexCone K) (hne : K.Nonempty) : (0 : E) ∈ K := by
  obtain ⟨w, hw⟩ := hne; simpa using hK.2 w hw 0 le_rfl

theorem IsConvexCone.add_mem {E : Type*} [AddCommMonoid E] [Module ℝ E] {K : Set E}
    (hK : IsConvexCone K) {u v : E} (hu : u ∈ K) (hv : v ∈ K) : u + v ∈ K := by
  have hmid : (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v ∈ K :=
    hK.1 hu hv (by norm_num) (by norm_num) (by norm_num)
  simpa [smul_add, smul_smul] using hK.2 _ hmid 2 (by norm_num)

/-- Recession cone `rec D := {y | ∀ z ∈ D, y + z ∈ D}` (`preliminary.tex:20-22`, Eq. (7),
`eqn: rec cone`). -/
def recessionCone {E : Type*} [AddCommGroup E] (D : Set E) : Set E :=
  {y : E | ∀ z ∈ D, y + z ∈ D}

theorem recessionCone_def {E : Type*} [AddCommGroup E] (D : Set E) :
    recessionCone D = {y : E | ∀ z ∈ D, y + z ∈ D} := by rfl

@[simp] theorem mem_recessionCone_iff {E : Type*} [AddCommGroup E] {D : Set E} {y : E} :
    y ∈ recessionCone D ↔ ∀ z ∈ D, y + z ∈ D := by rfl

theorem zero_mem_recessionCone {E : Type*} [AddCommGroup E] (D : Set E) :
    (0 : E) ∈ recessionCone D := fun z hz ↦ by simpa using hz

/-- For a convex set `D`, `recessionCone D` agrees with `(Set.recessionCone ℝ D : Set _)`. -/
theorem recessionCone_eq_tauCeti_recessionCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} (hconv : Convex ℝ D) :
    recessionCone D = (Set.recessionCone ℝ D : Set E) := by
  ext y
  simp only [mem_recessionCone_iff, SetLike.mem_coe, Set.mem_recessionCone]
  refine ⟨fun hy z hz t ht ↦ ?_, fun hy z hz ↦ ?_⟩
  · have hnat : ∀ k : ℕ, z + (k : ℝ) • y ∈ D := fun k ↦ by
      induction k with
      | zero => simpa using hz
      | succ k ih =>
          rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, add_comm (z + (k : ℝ) • y) y]
          exact hy _ ih
    obtain ⟨m : ℕ, hm : t ≤ (m : ℝ)⟩ := exists_nat_ge t
    by_cases hm0 : m = 0
    · have ht0 : t = 0 := le_antisymm (hm.trans (by simp [hm0])) ht
      simpa [ht0] using hz
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hcomb := hconv hz (hnat m) (a := 1 - t / m) (b := t / m)
        (by rw [sub_nonneg, div_le_one hm_pos]; exact hm) (div_nonneg ht hm_pos.le) (by ring)
      have hrew : (1 - t / (m : ℝ)) • z + (t / (m : ℝ)) • (z + (m : ℝ) • y) = z + t • y := by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ hm_pos.ne', sub_smul, one_smul]; abel
      rwa [hrew] at hcomb
  · simpa [add_comm, one_smul] using hy z hz 1 zero_le_one

theorem isClosed_recessionCone {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [ContinuousAdd E] {D : Set E} (hclosed : IsClosed D) :
    IsClosed (recessionCone D) := by
  have h : recessionCone D = ⋂ z ∈ D, (fun y ↦ y + z) ⁻¹' D := by ext y; simp [recessionCone_def]
  rw [h]; exact isClosed_biInter fun z _ ↦ hclosed.preimage (continuous_id.add continuous_const)

theorem isConvexCone_recessionCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} (hconv : Convex ℝ D) : IsConvexCone (recessionCone D) := by
  rw [recessionCone_eq_tauCeti_recessionCone hconv, isConvexCone_iff]
  refine ⟨(Set.recessionCone ℝ D).convex, fun w hw α hα ↦ ?_⟩
  rw [SetLike.mem_coe, Set.mem_recessionCone] at hw ⊢
  intro x hx t ht; rw [smul_smul]; exact hw x hx (t * α) (mul_nonneg ht hα)

/-- The recession cone of a nonempty convex cone `K` is itself: `rec K = K`
(`preliminary.tex:27`, \cite[Cor. 6.50]{bauschke2017convex}). -/
theorem recessionCone_of_isConvexCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : IsConvexCone K) (hne : K.Nonempty) : recessionCone K = K := by
  ext y; simp only [mem_recessionCone_iff]
  exact ⟨fun hy ↦ by simpa using hy 0 (hK.zero_mem hne), fun hy z hz ↦ hK.add_mem hy hz⟩

variable {p : Type*} [Fintype p]

/-- Point-to-set distance `d(z | D) := inf_{z' ∈ D} ‖z - z'‖` (`preliminary.tex:8-10`, Eq. (4),
`eqn: distance func`). -/
noncomputable def setDist (z : EuclideanSpace ℝ p) (D : Set (EuclideanSpace ℝ p)) : ℝ :=
  sInf ((fun z' ↦ ‖z - z'‖) '' D)

theorem setDist_def (z : EuclideanSpace ℝ p) (D : Set (EuclideanSpace ℝ p)) :
    setDist z D = sInf ((fun z' ↦ ‖z - z'‖) '' D) := by rfl

theorem setDist_le_norm_sub (z : EuclideanSpace ℝ p) {D : Set (EuclideanSpace ℝ p)}
    {z' : EuclideanSpace ℝ p} (hz' : z' ∈ D) : setDist z D ≤ ‖z - z'‖ :=
  csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _⟩ ⟨z', hz', rfl⟩

theorem setDist_nonneg (z : EuclideanSpace ℝ p) (D : Set (EuclideanSpace ℝ p)) :
    0 ≤ setDist z D := Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

/-- Euclidean projection `π_D[z]` onto a set `D` (`preliminary.tex:12-14`, Eq. (5),
`eqn: projection`), defined via `Optimization.metricProj`. -/
noncomputable def proj (D : Set (EuclideanSpace ℝ p)) (z : EuclideanSpace ℝ p) :
    EuclideanSpace ℝ p := Optimization.metricProj D z

theorem proj_def (D : Set (EuclideanSpace ℝ p)) (z : EuclideanSpace ℝ p) :
    proj D z = Optimization.metricProj D z := by rfl

theorem proj_mem {D : Set (EuclideanSpace ℝ p)} (hne : D.Nonempty) (hclosed : IsClosed D)
    (hconv : Convex ℝ D) (z : EuclideanSpace ℝ p) : proj D z ∈ D :=
  Optimization.metricProj_mem hne hclosed hconv z

/-- Variational inequality for `proj`: `⟪z - π_D[z], z' - π_D[z]⟫ ≤ 0` for all `z' ∈ D`
(\cite[Thm. 3.16]{bauschke2017convex}). -/
theorem inner_sub_proj_le_zero {D : Set (EuclideanSpace ℝ p)} (hne : D.Nonempty)
    (hclosed : IsClosed D) (hconv : Convex ℝ D) (z : EuclideanSpace ℝ p)
    {z' : EuclideanSpace ℝ p} (hz' : z' ∈ D) : ⟪z - proj D z, z' - proj D z⟫_ℝ ≤ 0 :=
  Optimization.inner_sub_metricProj_le_zero hne hclosed hconv z hz'

theorem eq_proj_iff {D : Set (EuclideanSpace ℝ p)} (hne : D.Nonempty) (hclosed : IsClosed D)
    (hconv : Convex ℝ D) {z q : EuclideanSpace ℝ p} :
    q = proj D z ↔ q ∈ D ∧ ∀ y ∈ D, ⟪z - q, y - q⟫_ℝ ≤ 0 :=
  Optimization.eq_metricProj_iff hne hclosed hconv

/-- For a nonempty closed convex set `D`, `d(z | D) = ‖z - π_D[z]‖` (`preliminary.tex:8-14`). -/
theorem setDist_eq_norm_sub_proj {D : Set (EuclideanSpace ℝ p)} (hne : D.Nonempty)
    (hclosed : IsClosed D) (hconv : Convex ℝ D) (z : EuclideanSpace ℝ p) :
    setDist z D = ‖z - proj D z‖ := by
  refine le_antisymm (setDist_le_norm_sub z (proj_mem hne hclosed hconv z)) ?_
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨z', hz', rfl⟩
  have hvi := inner_sub_proj_le_zero hne hclosed hconv z hz'
  have hsq : ‖z - z'‖ ^ 2 =
      ‖z - proj D z‖ ^ 2 - 2 * ⟪z - proj D z, z' - proj D z⟫_ℝ + ‖z' - proj D z‖ ^ 2 := by
    rw [show z - z' = (z - proj D z) - (z' - proj D z) by abel, norm_sub_sq_real]
  have hle : ‖z - proj D z‖ * ‖z - proj D z‖ ≤ ‖z - z'‖ * ‖z - z'‖ := by
    nlinarith [sq_nonneg ‖z' - proj D z‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg (z - z')) hle

/-- Normal cone `N_D(z) := {y | ∀ z' ∈ D, ⟪y, z' - z⟫ ≤ 0}` (`preliminary.tex:16-18`, Eq. (6),
`eqn: normal cone`). -/
def normalCone (D : Set (EuclideanSpace ℝ p)) (z : EuclideanSpace ℝ p) :
    Set (EuclideanSpace ℝ p) := {y : EuclideanSpace ℝ p | ∀ z' ∈ D, ⟪y, z' - z⟫_ℝ ≤ 0}

theorem normalCone_def (D : Set (EuclideanSpace ℝ p)) (z : EuclideanSpace ℝ p) :
    normalCone D z = {y : EuclideanSpace ℝ p | ∀ z' ∈ D, ⟪y, z' - z⟫_ℝ ≤ 0} := by rfl

@[simp] theorem mem_normalCone_iff {D : Set (EuclideanSpace ℝ p)} {z y : EuclideanSpace ℝ p} :
    y ∈ normalCone D z ↔ ∀ z' ∈ D, ⟪y, z' - z⟫_ℝ ≤ 0 := by rfl

theorem normalCone_eq_optimization_normalCone {D : Set (EuclideanSpace ℝ p)}
    {z : EuclideanSpace ℝ p} (hz : z ∈ D) : normalCone D z = Optimization.normalCone D z := by
  ext y; simp [normalCone_def, Optimization.mem_normalCone_iff, hz]

theorem zero_mem_normalCone (D : Set (EuclideanSpace ℝ p)) (z : EuclideanSpace ℝ p) :
    (0 : EuclideanSpace ℝ p) ∈ normalCone D z := fun _ _ ↦ by simp

/-- Normal cone characterization of projection: `z - π_D[z] ∈ N_D(π_D[z])`
(\cite[Thm. 27.4]{rockafellar2015convex}). -/
theorem sub_proj_mem_normalCone {D : Set (EuclideanSpace ℝ p)} (hne : D.Nonempty)
    (hclosed : IsClosed D) (hconv : Convex ℝ D) (z : EuclideanSpace ℝ p) :
    z - proj D z ∈ normalCone D (proj D z) := fun _ hz' ↦
  inner_sub_proj_le_zero hne hclosed hconv z hz'

theorem smul_sub_proj_mem_normalCone {D : Set (EuclideanSpace ℝ p)} (hne : D.Nonempty)
    (hclosed : IsClosed D) (hconv : Convex ℝ D) {c : ℝ} (hc : 0 ≤ c) (z : EuclideanSpace ℝ p) :
    c • (z - proj D z) ∈ normalCone D (proj D z) := fun _ hz' ↦ by
  rw [inner_smul_left, RCLike.conj_to_real]
  exact mul_nonpos_of_nonneg_of_nonpos hc (inner_sub_proj_le_zero hne hclosed hconv z hz')

/-- Support function `σ_D(z) := sup_{y ∈ D} ⟪y, z⟫` (`preliminary.tex:24-26`, Eq. (8),
`eqn: support`). -/
noncomputable def supportFun (D : Set (EuclideanSpace ℝ p)) (z : EuclideanSpace ℝ p) : ℝ :=
  sSup ((fun y ↦ ⟪y, z⟫_ℝ) '' D)

theorem supportFun_def (D : Set (EuclideanSpace ℝ p)) (z : EuclideanSpace ℝ p) :
    supportFun D z = sSup ((fun y ↦ ⟪y, z⟫_ℝ) '' D) := by rfl

theorem inner_le_supportFun {D : Set (EuclideanSpace ℝ p)} {y z : EuclideanSpace ℝ p}
    (hy : y ∈ D) (hbdd : BddAbove ((fun x ↦ ⟪x, z⟫_ℝ) '' D)) :
    ⟪y, z⟫_ℝ ≤ supportFun D z := le_csSup hbdd ⟨y, hy, rfl⟩

theorem supportFun_smul_of_nonneg (D : Set (EuclideanSpace ℝ p)) {α : ℝ} (hα : 0 ≤ α)
    (z : EuclideanSpace ℝ p) : supportFun D (α • z) = α * supportFun D z := by
  rw [supportFun_def, supportFun_def]
  have h1 := Real.sSup_smul_of_nonneg hα ((fun y ↦ ⟪y, z⟫_ℝ) '' D)
  rw [smul_eq_mul] at h1; rw [← h1]
  congr 1; ext r
  simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
  exact ⟨fun ⟨y, hy, hr⟩ ↦ ⟨⟪y, z⟫_ℝ, ⟨y, hy, rfl⟩, by rw [← hr, inner_smul_right]⟩,
    fun ⟨_, ⟨y, hy, rfl⟩, hr⟩ ↦ ⟨y, hy, by rw [← hr, inner_smul_right]⟩⟩

/-- Polar cone `K^∘ := {w | ∀ y ∈ K, ⟪w, y⟫ ≤ 0}` (`preliminary.tex:29-31`, Eq. (9),
`eqn: polar cone`), defined via `Optimization.polarCone`. -/
noncomputable def polarCone (K : Set (EuclideanSpace ℝ p)) : Set (EuclideanSpace ℝ p) :=
  Optimization.polarCone K

theorem polarCone_eq_optimization_polarCone (K : Set (EuclideanSpace ℝ p)) :
    polarCone K = Optimization.polarCone K := by rfl

theorem polarCone_def (K : Set (EuclideanSpace ℝ p)) :
    polarCone K = {w : EuclideanSpace ℝ p | ∀ y ∈ K, ⟪w, y⟫_ℝ ≤ 0} :=
  Optimization.polarCone_def K

@[simp] theorem mem_polarCone_iff {K : Set (EuclideanSpace ℝ p)} {w : EuclideanSpace ℝ p} :
    w ∈ polarCone K ↔ ∀ y ∈ K, ⟪w, y⟫_ℝ ≤ 0 :=
  Optimization.mem_polarCone_iff

theorem isClosed_polarCone (K : Set (EuclideanSpace ℝ p)) : IsClosed (polarCone K) :=
  Optimization.isClosed_polarCone K

theorem isConvexCone_polarCone (K : Set (EuclideanSpace ℝ p)) : IsConvexCone (polarCone K) :=
  ⟨Optimization.convex_polarCone K, fun _ hw _ hα ↦ Optimization.smul_mem_polarCone hα hw⟩

theorem nonempty_polarCone (K : Set (EuclideanSpace ℝ p)) : (polarCone K).Nonempty :=
  ⟨0, Optimization.zero_mem_polarCone K⟩

/-- Bipolar theorem `(K^∘)^∘ = K` for a nonempty closed convex cone `K` (`appendix/thm.tex:69`). -/
theorem polarCone_polarCone {K : Set (EuclideanSpace ℝ p)} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hK : IsConvexCone K) : polarCone (polarCone K) = K :=
  Optimization.polarCone_polarCone hne hclosed hK.1 fun c hc u hu ↦ hK.2 u hu c hc

/-- Support function of `K^∘` evaluated at any `v ∈ K` is `0` (`appendix/thm.tex:66`). -/
theorem supportFun_polarCone_eq_zero {K : Set (EuclideanSpace ℝ p)} {v : EuclideanSpace ℝ p}
    (hv : v ∈ K) : supportFun (polarCone K) v = 0 := by
  rw [supportFun_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, Optimization.zero_mem_polarCone K, inner_zero_left v⟩ ?_
    rintro _ ⟨w, hw, rfl⟩; exact mem_polarCone_iff.mp hw v hv
  · exact le_csSup ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact mem_polarCone_iff.mp hw v hv⟩
      ⟨0, Optimization.zero_mem_polarCone K, inner_zero_left v⟩

/-- `T : ℝ^p → ℝ^p` is a *`γ`-averaged operator* with respect to `‖·‖_M` (`preliminary.tex:32-38`,
Eq. (10), `def: avg op`, \cite[Prop. 4.35]{bauschke2017convex}). -/
def IsWeightedAveraged (M : Matrix p p ℝ) (γ : ℝ)
    (T : EuclideanSpace ℝ p → EuclideanSpace ℝ p) : Prop :=
  γ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ ζ₁ ζ₂ : EuclideanSpace ℝ p,
      weightedNorm M (T ζ₁ - T ζ₂) ^ 2 - weightedNorm M (ζ₁ - ζ₂) ^ 2 ≤
        ((γ - 1) / γ) * weightedNorm M (ζ₁ - ζ₂ - T ζ₁ + T ζ₂) ^ 2

theorem isWeightedAveraged_def (M : Matrix p p ℝ) (γ : ℝ)
    (T : EuclideanSpace ℝ p → EuclideanSpace ℝ p) :
    IsWeightedAveraged M γ T =
      (γ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ ζ₁ ζ₂ : EuclideanSpace ℝ p,
          weightedNorm M (T ζ₁ - T ζ₂) ^ 2 - weightedNorm M (ζ₁ - ζ₂) ^ 2 ≤
            ((γ - 1) / γ) * weightedNorm M (ζ₁ - ζ₂ - T ζ₁ + T ζ₂) ^ 2) := by rfl

@[simp] theorem isWeightedAveraged_iff {M : Matrix p p ℝ} {γ : ℝ}
    {T : EuclideanSpace ℝ p → EuclideanSpace ℝ p} :
    IsWeightedAveraged M γ T ↔
      γ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ ζ₁ ζ₂ : EuclideanSpace ℝ p,
          weightedNorm M (T ζ₁ - T ζ₂) ^ 2 - weightedNorm M (ζ₁ - ζ₂) ^ 2 ≤
            ((γ - 1) / γ) * weightedNorm M (ζ₁ - ζ₂ - T ζ₁ + T ζ₂) ^ 2 := by rfl

end Preliminaries

/-! ### Section III: Algorithm 1 (`xPIPG`), Assumption 1, and block metric matrix `M` -/

section Method

variable {n m : ℕ}

/-- **Assumption 1** (`method.tex:39-41`, `asp: basic`, together with the Section II standing
nonemptiness assumptions `preliminary.tex:6,27`). -/
structure BasicAssumption (P : Matrix (Fin n) (Fin n) ℝ)
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m))) : Prop where
  posSemidef_P : P.PosSemidef
  nonempty_D : D.Nonempty
  isClosed_D : IsClosed D
  convex_D : Convex ℝ D
  nonempty_K : K.Nonempty
  isClosed_K : IsClosed K
  isConvexCone_K : IsConvexCone K

/-- Step-size condition of Lemma 2 and Theorem 1 (`method.tex:53,70`):
`α > 0`, `β > 0`, `α (‖P‖ + β ‖H‖^2) < 1`, and `ρ ∈ (0, 2)`. -/
structure StepSizeCondition (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (α β ρ : ℝ) : Prop where
  α_pos : 0 < α
  β_pos : 0 < β
  step_lt_one : α * (‖P‖ + β * ‖H‖ ^ 2) < 1
  ρ_pos : 0 < ρ
  ρ_lt_two : ρ < 2

/-- Line 3 of Algorithm 1 (`method.tex:13`, `alg: z`):
`z^+ = π_D[ξ - α (P ξ + q + Hᵀ η)]`. -/
noncomputable def xpipgZStep (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (D : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  proj D (ξ - α • (matVec P ξ + q + matVec Hᵀ η))

theorem xpipgZStep_def (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (D : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin m)) :
    xpipgZStep P H q D α ξ η = proj D (ξ - α • (matVec P ξ + q + matVec Hᵀ η)) := by rfl

/-- Line 4 of Algorithm 1 (`method.tex:14`, `alg: w`):
`w^+ = π_{K^∘}[η + β (H (2 z^+ - ξ) - g)]`. -/
noncomputable def xpipgWStep (H : Matrix (Fin m) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin m))) (β : ℝ) (ξ zPlus : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  proj (polarCone K) (η + β • (matVec H ((2 : ℝ) • zPlus - ξ) - g))

theorem xpipgWStep_def (H : Matrix (Fin m) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin m))
    (K : Set (EuclideanSpace ℝ (Fin m))) (β : ℝ) (ξ zPlus : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin m)) :
    xpipgWStep H g K β ξ zPlus η =
      proj (polarCone K) (η + β • (matVec H ((2 : ℝ) • zPlus - ξ) - g)) := by rfl

/-- Line 5 of Algorithm 1 (`method.tex:15`, `alg: relaxed z`):
`ξ^+ = (1 - ρ) ξ + ρ z^+`. -/
noncomputable def xpipgXiStep (ρ : ℝ) (ξ zPlus : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := (1 - ρ) • ξ + ρ • zPlus

theorem xpipgXiStep_def (ρ : ℝ) (ξ zPlus : EuclideanSpace ℝ (Fin n)) :
    xpipgXiStep ρ ξ zPlus = (1 - ρ) • ξ + ρ • zPlus := by rfl

/-- Line 6 of Algorithm 1 (`method.tex:16`, `alg: relaxed w`):
`η^+ = (1 - ρ) η + ρ w^+`. -/
noncomputable def xpipgEtaStep (ρ : ℝ) (η wPlus : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := (1 - ρ) • η + ρ • wPlus

theorem xpipgEtaStep_def (ρ : ℝ) (η wPlus : EuclideanSpace ℝ (Fin m)) :
    xpipgEtaStep ρ η wPlus = (1 - ρ) • η + ρ • wPlus := by rfl

/-- One full `(ξ, η)` update step of lines 3–6 in Algorithm 1 (`method.tex:13-16`). -/
noncomputable def xpipgStateStep (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let zPlus := xpipgZStep P H q D α s.1 s.2
  let wPlus := xpipgWStep H g K β s.1 zPlus s.2
  (xpipgXiStep ρ s.1 zPlus, xpipgEtaStep ρ s.2 wPlus)

/-- Recursive sequence `(ξ^j, η^j)` generated by Algorithm 1 starting from `(ξ_0, η_0)`. -/
noncomputable def xpipgState (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  | 0 => (ξ₀, η₀)
  | j + 1 => xpipgStateStep P H q g D K α β ρ (xpipgState P H q g D K α β ρ ξ₀ η₀ j)

/-- Sequence `ξ^j` in Algorithm 1 (`method.tex:15`). -/
noncomputable def xpipgXi (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    EuclideanSpace ℝ (Fin n) := (xpipgState P H q g D K α β ρ ξ₀ η₀ j).1

/-- Sequence `η^j` in Algorithm 1 (`method.tex:16`). -/
noncomputable def xpipgEta (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    EuclideanSpace ℝ (Fin m) := (xpipgState P H q g D K α β ρ ξ₀ η₀ j).2

/-- Pre-projection primal sequence `ẑ^j = ξ^j - α (P ξ^j + q + Hᵀ η^j)` (`appendix/thm.tex:46`). -/
noncomputable def xpipgZHat (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  let ξ := xpipgXi P H q g D K α β ρ ξ₀ η₀ j
  let η := xpipgEta P H q g D K α β ρ ξ₀ η₀ j
  ξ - α • (matVec P ξ + q + matVec Hᵀ η)

theorem xpipgZHat_def (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    xpipgZHat P H q g D K α β ρ ξ₀ η₀ j =
      xpipgXi P H q g D K α β ρ ξ₀ η₀ j -
        α • (matVec P (xpipgXi P H q g D K α β ρ ξ₀ η₀ j) + q +
          matVec Hᵀ (xpipgEta P H q g D K α β ρ ξ₀ η₀ j)) := by rfl

/-- Primal projected sequence `z^j = π_D[ẑ^j]` in Algorithm 1 (`method.tex:13`). -/
noncomputable def xpipgZ (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    EuclideanSpace ℝ (Fin n) := proj D (xpipgZHat P H q g D K α β ρ ξ₀ η₀ j)

theorem xpipgZ_def (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    xpipgZ P H q g D K α β ρ ξ₀ η₀ j =
      proj D (xpipgZHat P H q g D K α β ρ ξ₀ η₀ j) := by rfl

theorem xpipgZ_eq_xpipgZStep (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    xpipgZ P H q g D K α β ρ ξ₀ η₀ j =
      xpipgZStep P H q D α (xpipgXi P H q g D K α β ρ ξ₀ η₀ j)
        (xpipgEta P H q g D K α β ρ ξ₀ η₀ j) := by rfl

/-- Pre-projection dual sequence `ŵ^j = η^j + β (H (2 z^j - ξ^j) - g)` (`appendix/thm.tex:47`). -/
noncomputable def xpipgWHat (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  let ξ := xpipgXi P H q g D K α β ρ ξ₀ η₀ j
  let η := xpipgEta P H q g D K α β ρ ξ₀ η₀ j
  let z := xpipgZ P H q g D K α β ρ ξ₀ η₀ j
  η + β • (matVec H ((2 : ℝ) • z - ξ) - g)

theorem xpipgWHat_def (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    xpipgWHat P H q g D K α β ρ ξ₀ η₀ j =
      xpipgEta P H q g D K α β ρ ξ₀ η₀ j +
        β • (matVec H ((2 : ℝ) • xpipgZ P H q g D K α β ρ ξ₀ η₀ j -
          xpipgXi P H q g D K α β ρ ξ₀ η₀ j) - g) := by rfl

/-- Dual projected sequence `w^j = π_{K^∘}[ŵ^j]` in Algorithm 1 (`method.tex:14`). -/
noncomputable def xpipgW (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    EuclideanSpace ℝ (Fin m) := proj (polarCone K) (xpipgWHat P H q g D K α β ρ ξ₀ η₀ j)

theorem xpipgW_def (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    xpipgW P H q g D K α β ρ ξ₀ η₀ j =
      proj (polarCone K) (xpipgWHat P H q g D K α β ρ ξ₀ η₀ j) := by rfl

theorem xpipgW_eq_xpipgWStep (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    xpipgW P H q g D K α β ρ ξ₀ η₀ j =
      xpipgWStep H g K β (xpipgXi P H q g D K α β ρ ξ₀ η₀ j)
        (xpipgZ P H q g D K α β ρ ξ₀ η₀ j)
        (xpipgEta P H q g D K α β ρ ξ₀ η₀ j) := by rfl

@[simp] theorem xpipgXi_zero (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) :
    xpipgXi P H q g D K α β ρ ξ₀ η₀ 0 = ξ₀ := by rfl

@[simp] theorem xpipgEta_zero (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) :
    xpipgEta P H q g D K α β ρ ξ₀ η₀ 0 = η₀ := by rfl

theorem xpipgXi_succ (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    xpipgXi P H q g D K α β ρ ξ₀ η₀ (j + 1) =
      (1 - ρ) • xpipgXi P H q g D K α β ρ ξ₀ η₀ j +
        ρ • xpipgZ P H q g D K α β ρ ξ₀ η₀ j := by rfl

theorem xpipgEta_succ (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    xpipgEta P H q g D K α β ρ ξ₀ η₀ (j + 1) =
      (1 - ρ) • xpipgEta P H q g D K α β ρ ξ₀ η₀ j +
        ρ • xpipgW P H q g D K α β ρ ξ₀ η₀ j := by rfl

/-- Figure 1 (`method/line.tex`, `method.tex:6`): for `ρ ∈ [0, 1]`, the update
`ξ^+ = (1 - ρ) ξ + ρ z^+` is an interpolation in `segment ℝ ξ z^+`. -/
theorem xpipgXiStep_mem_segment_of_mem_Icc {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (ξ zPlus : EuclideanSpace ℝ (Fin n)) :
    xpipgXiStep ρ ξ zPlus ∈ segment ℝ ξ zPlus :=
  ⟨1 - ρ, ρ, sub_nonneg.mpr hρ.2, hρ.1, by ring, rfl⟩

@[simp] theorem xpipgXiStep_one (ξ zPlus : EuclideanSpace ℝ (Fin n)) :
    xpipgXiStep 1 ξ zPlus = zPlus := by simp [xpipgXiStep]

/-- Output type of the termination test in lines 7–16 of Algorithm 1 (`method.tex:18-27`). -/
inductive XpipgResult (n : ℕ) : Type
  | optimal (z : EuclideanSpace ℝ (Fin n))
  | primalInfeasible
  | dualInfeasible
  | bothInfeasible

/-- Termination test in lines 7–16 of Algorithm 1 (`method.tex:18-27`). -/
noncomputable def xpipgTerminate (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ ε : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    XpipgResult n :=
  let zk := xpipgZ P H q g D K α β ρ ξ₀ η₀ k
  let zk1 := xpipgZ P H q g D K α β ρ ξ₀ η₀ (k + 1)
  let wk := xpipgW P H q g D K α β ρ ξ₀ η₀ k
  let wk1 := xpipgW P H q g D K α β ρ ξ₀ η₀ (k + 1)
  let zErr := (1 / (α * ρ)) * ‖zk1 - zk‖
  let wErr := (1 / (β * ρ)) * ‖wk1 - wk‖
  by
    classical
    exact if max zErr wErr ≤ ε then XpipgResult.optimal zk
      else if wErr > ε ∧ zErr ≤ ε then XpipgResult.primalInfeasible
      else if zErr > ε ∧ wErr ≤ ε then XpipgResult.dualInfeasible
      else XpipgResult.bothInfeasible

/-- Stacked primal-dual vector `ζ = [ξᵀ, ηᵀ]ᵀ ∈ ℝ^{n+m}` (`method.tex:47-50`). -/
def stackVec (ξ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin m) := WithLp.toLp 2 (Sum.elim ξ.ofLp η.ofLp)

@[simp] theorem ofLp_stackVec_inl (ξ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin m))
    (i : Fin n) : (stackVec ξ η).ofLp (Sum.inl i) = ξ.ofLp i := by rfl

@[simp] theorem ofLp_stackVec_inr (ξ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : (stackVec ξ η).ofLp (Sum.inr i) = η.ofLp i := by rfl

/-- First block component `ξ ∈ ℝ^n` of `ζ ∈ ℝ^{n+m}`. -/
def fstVec (ζ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ ζ.ofLp (Sum.inl i))

/-- Second block component `η ∈ ℝ^m` of `ζ ∈ ℝ^{n+m}`. -/
def sndVec (ζ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ ζ.ofLp (Sum.inr i))

@[simp] theorem fstVec_stackVec (ξ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin m)) :
    fstVec (stackVec ξ η) = ξ := by rfl

@[simp] theorem sndVec_stackVec (ξ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin m)) :
    sndVec (stackVec ξ η) = η := by rfl

@[simp] theorem stackVec_fstVec_sndVec (ζ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    stackVec (fstVec ζ) (sndVec ζ) = ζ := by ext i; rcases i with i | i <;> rfl

@[simp] theorem stackVec_zero :
    stackVec (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  ext i; rcases i with i | i <;> rfl

@[simp] theorem stackVec_add (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n))
    (η₁ η₂ : EuclideanSpace ℝ (Fin m)) :
    stackVec (ξ₁ + ξ₂) (η₁ + η₂) = stackVec ξ₁ η₁ + stackVec ξ₂ η₂ := by
  ext i; rcases i with i | i <;> rfl

@[simp] theorem stackVec_sub (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n))
    (η₁ η₂ : EuclideanSpace ℝ (Fin m)) :
    stackVec (ξ₁ - ξ₂) (η₁ - η₂) = stackVec ξ₁ η₁ - stackVec ξ₂ η₂ := by
  ext i; rcases i with i | i <;> rfl

@[simp] theorem stackVec_smul (c : ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin m)) :
    stackVec (c • ξ) (c • η) = c • stackVec ξ η := by
  ext i; rcases i with i | i <;> rfl

@[simp] theorem fstVec_add (ζ₁ ζ₂ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    fstVec (ζ₁ + ζ₂) = fstVec ζ₁ + fstVec ζ₂ := by rfl

@[simp] theorem sndVec_add (ζ₁ ζ₂ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    sndVec (ζ₁ + ζ₂) = sndVec ζ₁ + sndVec ζ₂ := by rfl

@[simp] theorem fstVec_sub (ζ₁ ζ₂ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    fstVec (ζ₁ - ζ₂) = fstVec ζ₁ - fstVec ζ₂ := by rfl

@[simp] theorem sndVec_sub (ζ₁ ζ₂ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    sndVec (ζ₁ - ζ₂) = sndVec ζ₁ - sndVec ζ₂ := by rfl

@[simp] theorem fstVec_smul (c : ℝ) (ζ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    fstVec (c • ζ) = c • fstVec ζ := by rfl

@[simp] theorem sndVec_smul (c : ℝ) (ζ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    sndVec (c • ζ) = c • sndVec ζ := by rfl

theorem inner_stackVec (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)) (η₁ η₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪stackVec ξ₁ η₁, stackVec ξ₂ η₂⟫_ℝ = ⟪ξ₁, ξ₂⟫_ℝ + ⟪η₁, η₂⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, stackVec]

theorem norm_stackVec_sq (ξ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin m)) :
    ‖stackVec ξ η‖ ^ 2 = ‖ξ‖ ^ 2 + ‖η‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_stackVec, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Stacked iterate sequence `ζ^j = [(ξ^j)ᵀ, (η^j)ᵀ]ᵀ` (`method.tex:47-50`). -/
noncomputable def xpipgZeta (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  stackVec (xpipgXi P H q g D K α β ρ ξ₀ η₀ j) (xpipgEta P H q g D K α β ρ ξ₀ η₀ j)

theorem xpipgZeta_def (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    xpipgZeta P H q g D K α β ρ ξ₀ η₀ j =
      stackVec (xpipgXi P H q g D K α β ρ ξ₀ η₀ j)
        (xpipgEta P H q g D K α β ρ ξ₀ η₀ j) := by rfl

/-- Fixed-point operator `T : ℝ^{n+m} → ℝ^{n+m}` of lines 3–6 in Algorithm 1 (`method.tex:53`). -/
noncomputable def xpipgOperator (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ζ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  let s := xpipgStateStep P H q g D K α β ρ (fstVec ζ, sndVec ζ)
  stackVec s.1 s.2

theorem xpipgOperator_apply (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ζ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    xpipgOperator P H q g D K α β ρ ζ =
      let ξ := fstVec ζ
      let η := sndVec ζ
      let zPlus := xpipgZStep P H q D α ξ η
      let wPlus := xpipgWStep H g K β ξ zPlus η
      stackVec ((1 - ρ) • ξ + ρ • zPlus) ((1 - ρ) • η + ρ • wPlus) := by rfl

@[simp] theorem xpipgZeta_zero (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) :
    xpipgZeta P H q g D K α β ρ ξ₀ η₀ 0 = stackVec ξ₀ η₀ := by rfl

theorem xpipgZeta_succ (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (α β ρ : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin n)) (η₀ : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    xpipgZeta P H q g D K α β ρ ξ₀ η₀ (j + 1) =
      xpipgOperator P H q g D K α β ρ (xpipgZeta P H q g D K α β ρ ξ₀ η₀ j) := by rfl

/-- Block metric matrix `M = [[(1/α) I - P, -Hᵀ], [-H, (1/β) I]]` (`method.tex:50-53`). -/
noncomputable def blockMetricMatrix (P : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ) (α β : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks ((1 / α) • (1 : Matrix (Fin n) (Fin n) ℝ) - P) (-Hᵀ) (-H)
    ((1 / β) • (1 : Matrix (Fin m) (Fin m) ℝ))

theorem blockMetricMatrix_def (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (α β : ℝ) :
    blockMetricMatrix P H α β =
      Matrix.fromBlocks ((1 / α) • (1 : Matrix (Fin n) (Fin n) ℝ) - P) (-Hᵀ) (-H)
        ((1 / β) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by rfl

/-- Primal-dual optimality conditions (15) (`method.tex:96-98`, `eqn: optimality`). -/
def IsPrimalDualOptimal (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (z : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) : Prop :=
  z ∈ D ∧ w ∈ polarCone K ∧
    matVec H z - g ∈ normalCone (polarCone K) w ∧
    -matVec P z - q - matVec Hᵀ w ∈ normalCone D z

theorem isPrimalDualOptimal_def (P : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin m)))
    (z : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) :
    IsPrimalDualOptimal P H q g D K z w =
      (z ∈ D ∧ w ∈ polarCone K ∧
        matVec H z - g ∈ normalCone (polarCone K) w ∧
        -matVec P z - q - matVec Hᵀ w ∈ normalCone D z) := by rfl

end Method

end Papers.arxiv_2203_04188
