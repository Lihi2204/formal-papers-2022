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

public import PaperLib.Optimization.AffinelyConstrained.PrimalDualAPDG
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2207_04555.ChebyshevPrecond
public import Papers.arxiv_2207_04555.ProblemFormulation

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Decentralized Primal Approach via APDG and Chebyshev Acceleration

Stacked primal-dual saddle-point reformulation, stacked block constraint operator
`\mathbf{A} = [\mathbf{B}; \gamma\mathbf{W}]`, Gram spectrum and optimal penalty scaling
`\gamma_*`, convergence rate of APDG (Algorithm 1), and Chebyshev polynomial preconditioning
(`arXiv:2207.04555`, Section 4).

## Main declarations

* `Papers.arxiv_2207_04555.PrimalDualVec`, `Papers.arxiv_2207_04555.mkPrimalDualVec`,
  `Papers.arxiv_2207_04555.primalDualU`, `Papers.arxiv_2207_04555.primalDualV`,
  `Papers.arxiv_2207_04555.norm_mkPrimalDualVec_sq`,
  `Papers.arxiv_2207_04555.inner_mkPrimalDualVec`.
* `Papers.arxiv_2207_04555.primalBlockOp`, `Papers.arxiv_2207_04555.primalBlockAdj`,
  `Papers.arxiv_2207_04555.inner_primalBlockOp_eq_inner_primalBlockAdj`,
  `Papers.arxiv_2207_04555.primalBlockOp_eq_zero_iff`,
  `Papers.arxiv_2207_04555.primalLagrangian`, `Papers.arxiv_2207_04555.primal_kkt_iff_isMinOn`.
* `Papers.arxiv_2207_04555.primalBlockGram`,
  `Papers.arxiv_2207_04555.primalBlockGram_toEuclideanLin_eq`,
  `Papers.arxiv_2207_04555.primalBlockGram_posSemidef`,
  `Papers.arxiv_2207_04555.primalBlockGram_symmMaxEig_eq`,
  `Papers.arxiv_2207_04555.primalBlockGram_symmMinPosEig_eq`,
  `Papers.arxiv_2207_04555.primalBlockGram_cond_lower_bound`,
  `Papers.arxiv_2207_04555.primalBlockGram_cond_min_at_gammaStar`,
  `Papers.arxiv_2207_04555.norm_primalBlockOp_sq_le`,
  `Papers.arxiv_2207_04555.le_norm_primalBlockAdj_sq_of_mem_range`.
* `Papers.arxiv_2207_04555.decentralizedAPDGSeq`,
  `Papers.arxiv_2207_04555.decentralizedAPDG_lyapunov_iter_le`,
  `Papers.arxiv_2207_04555.decentralizedAPDG_complexity`,
  `Papers.arxiv_2207_04555.chebyshevAPDG_cond_le_twelve`,
  `Papers.arxiv_2207_04555.chebyshevAPDG_complexity`.

## Source correspondence

* `main.tex` (,
  `\eqref{eq:saddle_point_problem}`, , lines 157–230).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped ComplexOrder InnerProductSpace Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2207_04555

private lemma ofLp_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) : (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin]

private lemma toEuclideanLin_add_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (M₁ M₂ : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (M₁ + M₂).toEuclideanLin x = M₁.toEuclideanLin x + M₂.toEuclideanLin x := by
  ext i; simp

private lemma toEuclideanLin_smul_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (c • M).toEuclideanLin x = c • M.toEuclideanLin x := by
  ext i; simp

private lemma toEuclideanLin_mul {m k n : Type*} [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (M₁ : Matrix m k ℝ) (M₂ : Matrix k n ℝ)
    (x : EuclideanSpace ℝ n) :
    (M₁ * M₂).toEuclideanLin x = M₁.toEuclideanLin (M₂.toEuclideanLin x) := by
  ext i; simp

private lemma inner_toEuclideanLin_eq_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ m) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  rw [real_inner_comm y (M.toEuclideanLin x), real_inner_comm (Mᵀ.toEuclideanLin y) x]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ofLp_toEuclideanLin_apply, dotProduct_mulVec, vecMul_transpose]

/-! ### 1. Stacked Dual Carrier `(u, v) ∈ ℝ^{mp} × ℝ^{md}` -/

section DualCarrier

/-- Canonical Hilbert carrier `\mathbb{R}^{mp} \times \mathbb{R}^{md}` for stacked dual
multipliers `(u, v)` in `\eqref{eq:saddle_point_problem}`. -/
abbrev PrimalDualVec (m p d : ℕ) : Type := WithLp 2 (StackedVec m p × StackedVec m d)

/-- Pack affine multipliers `u ∈ ℝ^{mp}` and consensus multipliers `v ∈ ℝ^{md}` into
`PrimalDualVec m p d`. -/
def mkPrimalDualVec {m p d : ℕ} (u : StackedVec m p) (v : StackedVec m d) :
    PrimalDualVec m p d := WithLp.toLp 2 (u, v)

/-- First dual block `u ∈ ℝ^{mp}` corresponding to `\mathbf{B}\mathbf{x} = 0`. -/
def primalDualU {m p d : ℕ} (y : PrimalDualVec m p d) : StackedVec m p := y.ofLp.1

/-- Second dual block `v ∈ ℝ^{md}` corresponding to `\gamma\mathbf{W}\mathbf{x} = 0`. -/
def primalDualV {m p d : ℕ} (y : PrimalDualVec m p d) : StackedVec m d := y.ofLp.2

@[simp] theorem primalDualU_mkPrimalDualVec {m p d : ℕ} (u : StackedVec m p)
    (v : StackedVec m d) : primalDualU (mkPrimalDualVec u v) = u := rfl

@[simp] theorem primalDualV_mkPrimalDualVec {m p d : ℕ} (u : StackedVec m p)
    (v : StackedVec m d) : primalDualV (mkPrimalDualVec u v) = v := rfl

@[simp] theorem mkPrimalDualVec_primalDualU_primalDualV {m p d : ℕ}
    (y : PrimalDualVec m p d) : mkPrimalDualVec (primalDualU y) (primalDualV y) = y := rfl

@[simp] theorem primalDualU_zero {m p d : ℕ} : primalDualU (0 : PrimalDualVec m p d) = 0 := rfl
@[simp] theorem primalDualV_zero {m p d : ℕ} : primalDualV (0 : PrimalDualVec m p d) = 0 := rfl

@[simp] theorem primalDualU_add {m p d : ℕ} (y₁ y₂ : PrimalDualVec m p d) :
    primalDualU (y₁ + y₂) = primalDualU y₁ + primalDualU y₂ := rfl

@[simp] theorem primalDualV_add {m p d : ℕ} (y₁ y₂ : PrimalDualVec m p d) :
    primalDualV (y₁ + y₂) = primalDualV y₁ + primalDualV y₂ := rfl

@[simp] theorem primalDualU_sub {m p d : ℕ} (y₁ y₂ : PrimalDualVec m p d) :
    primalDualU (y₁ - y₂) = primalDualU y₁ - primalDualU y₂ := rfl

@[simp] theorem primalDualV_sub {m p d : ℕ} (y₁ y₂ : PrimalDualVec m p d) :
    primalDualV (y₁ - y₂) = primalDualV y₁ - primalDualV y₂ := rfl

@[simp] theorem primalDualU_smul {m p d : ℕ} (c : ℝ) (y : PrimalDualVec m p d) :
    primalDualU (c • y) = c • primalDualU y := rfl

@[simp] theorem primalDualV_smul {m p d : ℕ} (c : ℝ) (y : PrimalDualVec m p d) :
    primalDualV (c • y) = c • primalDualV y := rfl

/-- Squared Euclidean norm `‖(u, v)‖^2 = ‖u‖^2 + ‖v‖^2` on `PrimalDualVec m p d`. -/
theorem norm_mkPrimalDualVec_sq {m p d : ℕ} (u : StackedVec m p) (v : StackedVec m d) :
    ‖mkPrimalDualVec u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  simp [mkPrimalDualVec, WithLp.prod_norm_sq_eq_of_L2]

/-- Block inner product `⟪(u₁, v₁), (u₂, v₂)⟫ = ⟪u₁, u₂⟫ + ⟪v₁, v₂⟫` on `PrimalDualVec m p d`. -/
theorem inner_mkPrimalDualVec {m p d : ℕ} (u₁ u₂ : StackedVec m p) (v₁ v₂ : StackedVec m d) :
    ⟪mkPrimalDualVec u₁ v₁, mkPrimalDualVec u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ + ⟪v₁, v₂⟫_ℝ := rfl

end DualCarrier

/-! ### 2. Stacked Constraint Operator `A = [B; γ W]`, Adjoint, and KKT Equivalence -/

section PrimalOperator

/-- Stacked constraint linear map `\mathbf{A} = [\mathbf{B}; \gamma\mathbf{W}]`
(`main.tex:164, 187`). -/
noncomputable def primalBlockOp {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    StackedVec m d →ₗ[ℝ] PrimalDualVec m p d where
  toFun x := mkPrimalDualVec ((constraintMatrix m B).toEuclideanLin x)
    (γ • (commMatrix W d).toEuclideanLin x)
  map_add' x y := by rw [map_add, map_add, smul_add]; rfl
  map_smul' c x := by rw [map_smul, map_smul, ← smul_comm c γ]; rfl

/-- Adjoint linear map `\mathbf{A}^\top(u, v) = \mathbf{B}^\top u + \gamma \mathbf{W}^\top v`. -/
noncomputable def primalBlockAdj {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    PrimalDualVec m p d →ₗ[ℝ] StackedVec m d where
  toFun y := (constraintMatrix m B)ᵀ.toEuclideanLin y.ofLp.1 +
    γ • (commMatrix W d)ᵀ.toEuclideanLin y.ofLp.2
  map_add' y₁ y₂ := by
    change (constraintMatrix m B)ᵀ.toEuclideanLin (y₁.ofLp.1 + y₂.ofLp.1) +
      γ • (commMatrix W d)ᵀ.toEuclideanLin (y₁.ofLp.2 + y₂.ofLp.2) = _
    rw [map_add, map_add, smul_add]; abel
  map_smul' c y := by
    change (constraintMatrix m B)ᵀ.toEuclideanLin (c • y.ofLp.1) +
      γ • (commMatrix W d)ᵀ.toEuclideanLin (c • y.ofLp.2) = _
    rw [map_smul, map_smul, smul_add, ← smul_comm c γ, RingHom.id_apply]

@[simp] theorem primalBlockOp_apply {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (x : StackedVec m d) :
    primalBlockOp B W γ x = mkPrimalDualVec ((constraintMatrix m B).toEuclideanLin x)
      (γ • (commMatrix W d).toEuclideanLin x) := rfl

@[simp] theorem primalBlockAdj_apply {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (y : PrimalDualVec m p d) :
    primalBlockAdj B W γ y = (constraintMatrix m B)ᵀ.toEuclideanLin y.ofLp.1 +
      γ • (commMatrix W d)ᵀ.toEuclideanLin y.ofLp.2 := rfl

/-- Hilbert adjoint identity `⟪\mathbf{A} x, y⟫ = ⟪x, \mathbf{A}^\top y⟫`. -/
theorem inner_primalBlockOp_eq_inner_primalBlockAdj {m p d : ℕ}
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (x : StackedVec m d) (y : PrimalDualVec m p d) :
    ⟪primalBlockOp B W γ x, y⟫_ℝ = ⟪x, primalBlockAdj B W γ y⟫_ℝ := by
  change ⟪(constraintMatrix m B).toEuclideanLin x, y.ofLp.1⟫_ℝ +
    ⟪γ • (commMatrix W d).toEuclideanLin x, y.ofLp.2⟫_ℝ =
    ⟪x, (constraintMatrix m B)ᵀ.toEuclideanLin y.ofLp.1 +
      γ • (commMatrix W d)ᵀ.toEuclideanLin y.ofLp.2⟫_ℝ
  rw [inner_add_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
    inner_toEuclideanLin_eq_transpose, inner_toEuclideanLin_eq_transpose]

/-- For `γ ≠ 0`, `\mathbf{A} x = 0` iff `\mathbf{B} x = 0` and `\mathbf{W} x = 0`. -/
theorem primalBlockOp_eq_zero_iff {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : γ ≠ 0) (x : StackedVec m d) :
    primalBlockOp B W γ x = 0 ↔
      (constraintMatrix m B).toEuclideanLin x = 0 ∧ (commMatrix W d).toEuclideanLin x = 0 := by
  constructor
  · intro h0
    have hu : primalDualU (primalBlockOp B W γ x) = 0 := by rw [h0]; rfl
    have hv : primalDualV (primalBlockOp B W γ x) = 0 := by rw [h0]; rfl
    rw [primalBlockOp_apply, primalDualU_mkPrimalDualVec] at hu
    rw [primalBlockOp_apply, primalDualV_mkPrimalDualVec, smul_eq_zero] at hv
    exact ⟨hu, hv.resolve_left hγ⟩
  · rintro ⟨hB, hW⟩
    rw [primalBlockOp_apply, hB, hW, smul_zero]; rfl

/-- Saddle-point Lagrangian `F(x) + ⟪u, \mathbf{B} x⟫ + \gamma ⟪v, \mathbf{W} x⟫`
(`\eqref{eq:saddle_point_problem}`, `main.tex:162-165`). -/
noncomputable def primalLagrangian {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (x : StackedVec m d) (u : StackedVec m p) (v : StackedVec m d) : ℝ :=
  liftedObj f x + ⟪u, (constraintMatrix m B).toEuclideanLin x⟫_ℝ +
    γ * ⟪v, (commMatrix W d).toEuclideanLin x⟫_ℝ

theorem primalLagrangian_def {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (x : StackedVec m d) (u : StackedVec m p) (v : StackedVec m d) :
    primalLagrangian f B W γ x u v =
      liftedObj f x + ⟪u, (constraintMatrix m B).toEuclideanLin x⟫_ℝ +
        γ * ⟪v, (commMatrix W d).toEuclideanLin x⟫_ℝ := rfl

/-- Identity `\eqref{eq:saddle_point_problem}` rewriting `primalLagrangian` via `primalBlockOp`. -/
theorem primalLagrangian_eq_add_inner_primalBlockOp {m p d : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (x : StackedVec m d) (u : StackedVec m p)
    (v : StackedVec m d) :
    primalLagrangian f B W γ x u v =
      liftedObj f x + ⟪mkPrimalDualVec u v, primalBlockOp B W γ x⟫_ℝ := by
  rw [primalLagrangian_def, primalBlockOp_apply, inner_mkPrimalDualVec, inner_smul_right, add_assoc]

private lemma liftedObj_hasFDerivAt {m d : ℕ} {L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : ∀ i : Fin m, TauCeti.HasLipschitzGrad L (f i) (g i)) (x : StackedVec m d) :
    HasFDerivAt (liftedObj f) (innerSL ℝ (liftedGrad g x)) x := by
  by_cases hm : 0 < m
  · exact (liftedObj_hasLipschitzGrad (hsmooth ⟨0, hm⟩).1 hsmooth).hasFDerivAt x
  · have _ : IsEmpty (Fin m) := ⟨fun i ↦ hm i.pos⟩
    have hf0 : liftedObj f = fun _ ↦ 0 := by ext z; simp [liftedObj_def]
    have hg0 : liftedGrad g x = 0 := by ext ⟨i, _⟩; exact absurd i.pos hm
    rw [hf0, hg0, map_zero]
    exact hasFDerivAt_const (0 : ℝ) x

/-- **KKT optimality equivalence for `\eqref{eq:problem_constraints}`**: for differentiable convex
local objectives `f_i` and `γ ≠ 0`, `xStar` is an optimal feasible point iff
`\mathbf{A} xStar = 0` and there exists `yStar ∈ \mathrm{range}\,\mathbf{A}` with
`\nabla F(xStar) + \mathbf{A}^\top yStar = 0`. -/
theorem primal_kkt_iff_isMinOn {m p d : ℕ} {L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ i : Fin m, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin m, TauCeti.HasLipschitzGrad L (f i) (g i))
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (xStar : StackedVec m d) :
    ((constraintMatrix m B).toEuclideanLin xStar = 0 ∧
      (commMatrix W d).toEuclideanLin xStar = 0 ∧
      IsMinOn (liftedObj f)
        {z : StackedVec m d | (constraintMatrix m B).toEuclideanLin z = 0 ∧
          (commMatrix W d).toEuclideanLin z = 0} xStar) ↔
    (primalBlockOp B W γ xStar = 0 ∧
      ∃ yStar ∈ LinearMap.range (primalBlockOp B W γ),
        liftedGrad g xStar + primalBlockAdj B W γ yStar = 0) := by
  let A := primalBlockOp B W γ
  let AT := primalBlockAdj B W γ
  have hFconv : ConvexOn ℝ Set.univ (liftedObj f) := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [liftedObj_def, unstackVec_add, unstackVec_smul, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      (hconv i).2 (mem_univ (unstackVec x i)) (mem_univ (unstackVec y i)) ha hb hab⟩
  have hFsmooth : TauCeti.HasLipschitzGrad (max L 0) (liftedObj f) (liftedGrad g) := by
    by_cases hm : 0 < m
    · have hL : 0 ≤ L := (hsmooth ⟨0, hm⟩).1
      rw [max_eq_left hL]
      exact liftedObj_hasLipschitzGrad hL hsmooth
    · have _ : IsEmpty (Fin m) := ⟨fun i ↦ hm i.pos⟩
      rw [TauCeti.hasLipschitzGrad_iff]
      refine ⟨le_max_right _ _, fun x ↦ liftedObj_hasFDerivAt hsmooth x, fun x y ↦ ?_⟩
      have hg0 : ∀ z, liftedGrad g z = 0 := fun z ↦ by ext ⟨i, _⟩; exact absurd i.pos hm
      rw [hg0, hg0, sub_self, norm_zero]; positivity
  constructor
  · rintro ⟨hB, hW, hmin⟩
    have hxA : A xStar = 0 := (primalBlockOp_eq_zero_iff B W hγ xStar).2 ⟨hB, hW⟩
    refine ⟨hxA, ?_⟩
    have hker_orth : liftedGrad g xStar ∈ (LinearMap.ker A)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hquad : ∀ t : ℝ, 0 ≤ t * ⟪liftedGrad g xStar, v⟫_ℝ +
          ((max L 0 / 2) * ‖v‖ ^ 2) * t ^ 2 := fun t ↦ by
        have htA : A (xStar + t • v) = 0 := by rw [map_add, map_smul, hxA, hv, smul_zero, add_zero]
        have hle : liftedObj f xStar ≤ liftedObj f (xStar + t • v) :=
          hmin ((primalBlockOp_eq_zero_iff B W hγ _).1 htA)
        have hsm := hFsmooth.apply_le_add_inner_add_div_norm_sq xStar (xStar + t • v)
        rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs] at hsm
        nlinarith
      set a := ⟪liftedGrad g xStar, v⟫_ℝ
      set b := (max L 0 / 2) * ‖v‖ ^ 2
      have hb_nn : 0 ≤ b := by positivity
      have hden_pos : 0 < 2 * b + 1 := by linarith
      have hspec := hquad (-a / (2 * b + 1))
      have hid : (-a / (2 * b + 1)) * a + b * (-a / (2 * b + 1)) ^ 2 =
          -(a ^ 2 * (b + 1)) / (2 * b + 1) ^ 2 := by
        have := hden_pos.ne'; field_simp; ring
      rw [hid, div_nonneg_iff] at hspec
      have ha0 : a = 0 := by
        rcases hspec with ⟨hnum, _⟩ | ⟨_, hden⟩
        · nlinarith [sq_nonneg a]
        · nlinarith [sq_pos_of_pos hden_pos]
      rw [real_inner_comm]; exact ha0
    have hker_eq : LinearMap.ker A = (LinearMap.range AT)ᗮ := by
      ext v
      simp only [LinearMap.mem_ker, Submodule.mem_orthogonal, LinearMap.mem_range,
        forall_exists_index, forall_apply_eq_imp_iff]
      refine ⟨fun hv0 y ↦ ?_, fun hall ↦ ?_⟩
      · rw [real_inner_comm, ← inner_primalBlockOp_eq_inner_primalBlockAdj, hv0, inner_zero_left]
      · have hself := hall (A v)
        rw [real_inner_comm, ← inner_primalBlockOp_eq_inner_primalBlockAdj,
          real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
        exact hself
    rw [hker_eq, Submodule.orthogonal_orthogonal] at hker_orth
    obtain ⟨y₀, hy₀⟩ := neg_mem hker_orth
    let yStar := (LinearMap.range A).starProjection y₀
    refine ⟨yStar, Submodule.starProjection_apply_mem _ y₀, ?_⟩
    have horth_diff : AT (y₀ - yStar) = 0 := by
      have hmem := Submodule.sub_starProjection_mem_orthogonal (K := LinearMap.range A) y₀
      rw [Submodule.mem_orthogonal] at hmem
      have hself := hmem (A (AT (y₀ - yStar))) (LinearMap.mem_range_self A _)
      rw [inner_primalBlockOp_eq_inner_primalBlockAdj, real_inner_self_eq_norm_sq,
        sq_eq_zero_iff, norm_eq_zero] at hself
      exact hself
    have hyStar_eq : AT yStar = AT y₀ :=
      sub_eq_zero.1 (by rw [← map_sub, ← neg_sub y₀ yStar, map_neg, horth_diff, neg_zero])
    rw [hyStar_eq, hy₀, add_neg_cancel]
  · rintro ⟨hxA, yStar, _, hKKT⟩
    obtain ⟨hB, hW⟩ := (primalBlockOp_eq_zero_iff B W hγ xStar).1 hxA
    refine ⟨hB, hW, fun z ⟨hzB, hzW⟩ ↦ ?_⟩
    have hzA : A z = 0 := (primalBlockOp_eq_zero_iff B W hγ z).2 ⟨hzB, hzW⟩
    have hsub := hFconv.add_inner_le_of_hasFDerivAt (liftedObj_hasFDerivAt hsmooth xStar) z
    have hinner0 : ⟪liftedGrad g xStar, z - xStar⟫_ℝ = 0 := by
      rw [eq_neg_of_add_eq_zero_left hKKT, inner_neg_left, real_inner_comm,
        ← inner_primalBlockOp_eq_inner_primalBlockAdj, map_sub, hzA, hxA, sub_self,
        inner_zero_left, neg_zero]
    rw [hinner0, add_zero] at hsub
    exact hsub

end PrimalOperator

/-! ### 3. Gram Matrix `Aᵀ A`, Spectral Formulas, and Optimal Penalty Scaling `γ_*` -/

section GramSpectrum

/-- Gram matrix `\mathbf{A}^\top\mathbf{A} = I_m \otimes (B^\top B) + \gamma^2 W^2 \otimes I_d`
(`main.tex:187`). -/
def primalBlockGram {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (Bᵀ * B) +
    (γ ^ 2 • (W * W)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Symmetry of `primalBlockGram B W γ` for symmetric `W`. -/
theorem primalBlockGram_isSymm {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (hW : W.IsSymm) :
    (primalBlockGram B W γ).IsSymm := by
  have hWW : (γ ^ 2 • (W * W)).IsSymm := by
    rw [IsSymm, transpose_smul, transpose_mul, hW.eq]
  rw [primalBlockGram, add_comm]
  exact isSymm_kronecker_sum hWW (isSymm_gram B)

/-- Factorization `\mathbf{A}^\top(\mathbf{A} x) = (\mathbf{A}^\top\mathbf{A}) x` when `W` is
symmetric. -/
theorem primalBlockGram_toEuclideanLin_eq {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (hW : W.IsSymm) (x : StackedVec m d) :
    (primalBlockGram B W γ).toEuclideanLin x = primalBlockAdj B W γ (primalBlockOp B W γ x) := by
  have h1 : (constraintMatrix m B)ᵀ * constraintMatrix m B =
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (Bᵀ * B) := by
    rw [constraintMatrix_def, ← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, one_mul]
  have h2 : (commMatrix W d)ᵀ * commMatrix W d =
      (W * W) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [commMatrix_def, ← kroneckerMap_transpose, transpose_one, hW.eq, ← mul_kronecker_mul,
      one_mul]
  have hsmul_mat : ((γ ^ 2 • (W * W)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x =
      γ • (commMatrix W d)ᵀ.toEuclideanLin (γ • (commMatrix W d).toEuclideanLin x) := by
    rw [map_smul, ← toEuclideanLin_mul, h2, smul_smul, sq, smul_kronecker,
      toEuclideanLin_smul_apply]
  rw [primalBlockGram, toEuclideanLin_add_apply, ← h1, toEuclideanLin_mul, hsmul_mat]
  rfl

/-- Positive semidefiniteness of `primalBlockGram B W γ` for PSD `W`. -/
theorem primalBlockGram_posSemidef {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (hW : W.PosSemidef) :
    (primalBlockGram B W γ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨primalBlockGram_isSymm B W γ hW.isHermitian.isSymm, fun x ↦ ?_⟩
  let vx : StackedVec m d := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ (primalBlockGram B W γ) *ᵥ x =
      ⟪vx, (primalBlockGram B W γ).toEuclideanLin vx⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      ofLp_toEuclideanLin_apply, dotProduct_comm]
  rw [h1, primalBlockGram_toEuclideanLin_eq B W γ hW.isHermitian.isSymm,
    ← inner_primalBlockOp_eq_inner_primalBlockAdj, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

private lemma symmMaxEig_smul_pos {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) {c : ℝ} (hc : 0 < c) :
    symmMaxEig (c • S) (hS.smul hc.le).isHermitian.isSymm =
      c * symmMaxEig S hS.isHermitian.isSymm := by
  by_cases hne : Nonempty n
  · have _ : Nonempty n := hne
    have hnormS : ‖S‖ = symmMaxEig S hS.isHermitian.isSymm := by
      rw [hS.l2_opNorm_eq_maxEigenvalue, symmMaxEig_of_nonempty]
    have hnormcS : ‖c • S‖ = symmMaxEig (c • S) (hS.smul hc.le).isHermitian.isSymm := by
      rw [(hS.smul hc.le).l2_opNorm_eq_maxEigenvalue, symmMaxEig_of_nonempty]
    rw [← hnormcS, ← hnormS, norm_smul, Real.norm_of_nonneg hc.le]
  · have _ : IsEmpty n := not_nonempty_iff.mp hne
    rw [symmMaxEig_of_isEmpty, symmMaxEig_of_isEmpty, mul_zero]

private lemma symmMinPosEig_smul_pos {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) {c : ℝ} (hc : 0 < c) :
    symmMinPosEig (c • S) (hS.smul hc.le).isHermitian.isSymm =
      c * symmMinPosEig S hS.isHermitian.isSymm := by
  have hcS := hS.smul hc.le
  have hH := isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm
  have hHc := isHermitian_iff_isSymm.mpr hcS.isHermitian.isSymm
  have hset : {r : ℝ | 0 < r ∧ ∃ i : n, hHc.eigenvalues i = r} =
      (fun t ↦ c * t) '' {t : ℝ | 0 < t ∧ ∃ i : n, hH.eigenvalues i = t} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
    · rintro ⟨hr, i, rfl⟩
      let v := hHc.eigenvectorBasis i; let b := hH.eigenvectorBasis
      have hv0 : v ≠ 0 := fun h0 ↦ by
        have h1 := hHc.eigenvectorBasis.norm_eq_one i; simp [v, h0] at h1
      obtain ⟨k, hk⟩ : ∃ k : n, b.repr v k ≠ 0 := by
        by_contra hall; push Not at hall
        apply hv0; apply b.repr.injective; ext k; simp [hall k]
      have hsym : LinearMap.IsSymmetric S.toEuclideanLin :=
        isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian.isSymm
      have hv : (c • S).toEuclideanLin v = hHc.eigenvalues i • v := by
        ext j; exact congrFun (hHc.mulVec_eigenvectorBasis i) j
      have hbk : S.toEuclideanLin (b k) = hH.eigenvalues k • b k := by
        ext j; exact congrFun (hH.mulVec_eigenvectorBasis k) j
      have h1 : ⟪b k, (c • S).toEuclideanLin v⟫_ℝ = hHc.eigenvalues i * b.repr v k := by
        rw [hv, real_inner_smul_right, b.repr_apply_apply]
      have h2 : ⟪b k, (c • S).toEuclideanLin v⟫_ℝ = c * hH.eigenvalues k * b.repr v k := by
        rw [toEuclideanLin_smul_apply, inner_smul_right, ← hsym (b k) v, hbk,
          real_inner_smul_left, b.repr_apply_apply]; ring
      have heq := mul_right_cancel₀ hk (h1.symm.trans h2)
      exact ⟨hH.eigenvalues k, ⟨pos_of_mul_pos_right (heq ▸ hr) hc.le, k, rfl⟩, heq.symm⟩
    · rintro ⟨t, ⟨ht, k, rfl⟩, rfl⟩
      refine ⟨mul_pos hc ht, ?_⟩
      let v := hH.eigenvectorBasis k; let bc := hHc.eigenvectorBasis
      have hv0 : v ≠ 0 := fun h0 ↦ by
        have h1 := hH.eigenvectorBasis.norm_eq_one k; simp [v, h0] at h1
      obtain ⟨i, hi⟩ : ∃ i : n, bc.repr v i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hv0; apply bc.repr.injective; ext i; simp [hall i]
      have hsymc : LinearMap.IsSymmetric (c • S).toEuclideanLin :=
        isSymmetric_toEuclideanLin_iff.mpr hcS.isHermitian.isSymm
      have hv : S.toEuclideanLin v = hH.eigenvalues k • v := by
        ext j; exact congrFun (hH.mulVec_eigenvectorBasis k) j
      have hbi : (c • S).toEuclideanLin (bc i) = hHc.eigenvalues i • bc i := by
        ext j; exact congrFun (hHc.mulVec_eigenvectorBasis i) j
      have h1 : ⟪bc i, (c • S).toEuclideanLin v⟫_ℝ = hHc.eigenvalues i * bc.repr v i := by
        rw [← hsymc, hbi, real_inner_smul_left, bc.repr_apply_apply]
      have h2 : ⟪bc i, (c • S).toEuclideanLin v⟫_ℝ = (c * hH.eigenvalues k) * bc.repr v i := by
        rw [toEuclideanLin_smul_apply, hv, smul_smul, real_inner_smul_right, bc.repr_apply_apply]
      exact ⟨i, mul_right_cancel₀ hi (h1.symm.trans h2)⟩
  rw [symmMinPosEig_def, symmMinPosEig_def, hset]
  by_cases hemp : {t : ℝ | 0 < t ∧ ∃ i : n, hH.eigenvalues i = t} = ∅
  · simp [hemp]
  · exact (Monotone.map_csInf_of_continuousAt (f := fun t ↦ c * t)
      (continuous_const.mul continuous_id).continuousAt
      (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc.le)
      (Set.nonempty_iff_ne_empty.2 hemp) ⟨0, fun _ h ↦ h.1.le⟩).symm

private lemma gram_posSemidef {m n : Type*} [Fintype m] [Finite n] (M : Matrix m n ℝ) :
    (Mᵀ * M).PosSemidef := by
  cases nonempty_fintype n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_gram M, fun x ↦ ?_⟩
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

private lemma gram_ne_zero_of_ne_zero {m n : Type*} [Fintype m] {M : Matrix m n ℝ} (hM : M ≠ 0) :
    Mᵀ * M ≠ 0 := by
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hM (Matrix.ext fun i j ↦ hall i j)
  intro h0
  have hdiag : (Mᵀ * M) j₀ j₀ = ∑ i : m, M i j₀ ^ 2 := by
    simp only [Matrix.mul_apply, transpose_apply, sq]
  have hpos : 0 < ∑ i : m, M i j₀ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hij)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (M i j₀)) (Finset.mem_univ i₀))
  have hzero := congrFun (congrFun h0 j₀) j₀
  rw [hdiag, Matrix.zero_apply] at hzero
  linarith

private lemma symmMaxEig_sq_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.PosSemidef) :
    symmMaxEig (W * W) (by rw [IsSymm, transpose_mul, hW.isHermitian.isSymm.eq]) =
      symmMaxEig W hW.isHermitian.isSymm ^ 2 := by
  have hWW_eq : W * W = Wᵀ * W := by rw [hW.isHermitian.isSymm.eq]
  have hsing := singularMax_posSemidef_eq_symmMaxEig hW
  rw [singularMax_def] at hsing
  have hnn : 0 ≤ symmMaxEig (Wᵀ * W) (isSymm_gram W) := by
    by_cases hne : Nonempty n
    · have _ : Nonempty n := hne; rw [symmMaxEig_of_nonempty]
      have hH := isHermitian_iff_isSymm.mpr (isSymm_gram W)
      exact (hH.posSemidef_iff_minEigenvalue_nonneg.mp (gram_posSemidef W)).trans
        hH.minEigenvalue_le_maxEigenvalue
    · have _ : IsEmpty n := not_nonempty_iff.mp hne; rw [symmMaxEig_of_isEmpty]
  have hsq : symmMaxEig (Wᵀ * W) (isSymm_gram W) = symmMaxEig W hW.isHermitian.isSymm ^ 2 := by
    rw [← hsing, Real.sq_sqrt hnn]
  simpa only [hWW_eq] using hsq

private lemma symmMinPosEig_sq_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.PosSemidef) :
    symmMinPosEig (W * W) (by rw [IsSymm, transpose_mul, hW.isHermitian.isSymm.eq]) =
      symmMinPosEig W hW.isHermitian.isSymm ^ 2 := by
  have hWW_eq : W * W = Wᵀ * W := by rw [hW.isHermitian.isSymm.eq]
  have hsing := singularMinPos_posSemidef_eq_symmMinPosEig hW
  rw [singularMinPos_def] at hsing
  have hnn : 0 ≤ symmMinPosEig (Wᵀ * W) (isSymm_gram W) :=
    Real.sInf_nonneg fun _ h ↦ h.1.le
  have hsq : symmMinPosEig (Wᵀ * W) (isSymm_gram W) =
      symmMinPosEig W hW.isHermitian.isSymm ^ 2 := by
    rw [← hsing, Real.sq_sqrt hnn]
  simpa only [hWW_eq] using hsq

/-- **Maximal eigenvalue of `\mathbf{A}^\top\mathbf{A}` (`main.tex:189`)**:
`\lambda_{\max}(\mathbf{A}^\top\mathbf{A}) =`
`\lambda_{\max}(B^\top B) + \gamma^2 \lambda_{\max}^2(W)`. -/
theorem primalBlockGram_symmMaxEig_eq {m p d : ℕ} {B : Matrix (Fin p) (Fin d) ℝ}
    (hB : B ≠ 0) {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    {γ : ℝ} (hγ : γ ≠ 0) :
    symmMaxEig (primalBlockGram B W γ) (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) =
      symmMaxEig (Bᵀ * B) (isSymm_gram B) +
        γ ^ 2 * symmMaxEig W hW.isHermitian.isSymm ^ 2 := by
  have hWW_eq : W * W = Wᵀ * W := by rw [hW.isHermitian.isSymm.eq]
  have hWW_psd : (W * W).PosSemidef := hWW_eq ▸ gram_posSemidef W
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have hP_psd := hWW_psd.smul hγ2.le
  have hP0 : γ ^ 2 • (W * W) ≠ 0 := smul_ne_zero hγ2.ne' (hWW_eq ▸ gram_ne_zero_of_ne_zero hW0)
  have hcomm : primalBlockGram B W γ =
      (γ ^ 2 • (W * W)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) +
        (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (Bᵀ * B) := add_comm _ _
  have hmax := kronecker_sum_symmMaxEig_eq hP_psd (gram_posSemidef B) hP0
    (gram_ne_zero_of_ne_zero hB)
  have hcongr : symmMaxEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) =
      symmMaxEig ((γ ^ 2 • (W * W)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) +
        (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (Bᵀ * B))
        (isSymm_kronecker_sum hP_psd.isHermitian.isSymm (isSymm_gram B)) := by
    simp only [hcomm]
  rw [hcongr, hmax, symmMaxEig_smul_pos hWW_psd hγ2, symmMaxEig_sq_of_posSemidef hW, add_comm]

/-- **Minimal positive eigenvalue of `\mathbf{A}^\top\mathbf{A}` (`main.tex:190`)**:
`\lambda_{\min}^+(\mathbf{A}^\top\mathbf{A}) =`
`\min\{\lambda_{\min}^+(B^\top B), \gamma^2 (\lambda_{\min}^+(W))^2\}`. -/
theorem primalBlockGram_symmMinPosEig_eq {m p d : ℕ} {B : Matrix (Fin p) (Fin d) ℝ}
    (hB0 : B ≠ 0) (hBker : ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ B.toEuclideanLin u = 0)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    (hWker : ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ W.toEuclideanLin v = 0)
    {γ : ℝ} (hγ : γ ≠ 0) :
    symmMinPosEig (primalBlockGram B W γ) (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) =
      min (symmMinPosEig (Bᵀ * B) (isSymm_gram B))
        (γ ^ 2 * symmMinPosEig W hW.isHermitian.isSymm ^ 2) := by
  have hWW_eq : W * W = Wᵀ * W := by rw [hW.isHermitian.isSymm.eq]
  have hWW_psd : (W * W).PosSemidef := hWW_eq ▸ gram_posSemidef W
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have hP_psd := hWW_psd.smul hγ2.le
  have hP0 : γ ^ 2 • (W * W) ≠ 0 := smul_ne_zero hγ2.ne' (hWW_eq ▸ gram_ne_zero_of_ne_zero hW0)
  have hPker : ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧
      (γ ^ 2 • (W * W)).toEuclideanLin v = 0 := by
    obtain ⟨v, hv0, hv⟩ := hWker
    exact ⟨v, hv0, by rw [toEuclideanLin_smul_apply, toEuclideanLin_mul, hv, map_zero, smul_zero]⟩
  have hQker : ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ (Bᵀ * B).toEuclideanLin u = 0 := by
    obtain ⟨u, hu0, hu⟩ := hBker
    exact ⟨u, hu0, by rw [toEuclideanLin_mul, hu, map_zero]⟩
  have hcomm : primalBlockGram B W γ =
      (γ ^ 2 • (W * W)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) +
        (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (Bᵀ * B) := add_comm _ _
  have hmin := kronecker_sum_symmMinPosEig_eq hP_psd (gram_posSemidef B) hP0
    (gram_ne_zero_of_ne_zero hB0) hPker hQker
  have hcongr : symmMinPosEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) =
      symmMinPosEig ((γ ^ 2 • (W * W)) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) +
        (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (Bᵀ * B))
        (isSymm_kronecker_sum hP_psd.isHermitian.isSymm (isSymm_gram B)) := by
    simp only [hcomm]
  rw [hcongr, hmin, symmMinPosEig_smul_pos hWW_psd hγ2, symmMinPosEig_sq_of_posSemidef hW, min_comm]

/-- **Condition number lower bound (`main.tex:208-212`)**:
`\chi(\mathbf{A}^\top\mathbf{A}) \ge \chi(B^\top B) + \chi^2(W)` for every `\gamma > 0`. -/
theorem primalBlockGram_cond_lower_bound {m p d : ℕ} {B : Matrix (Fin p) (Fin d) ℝ}
    (hB0 : B ≠ 0) (hBker : ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ B.toEuclideanLin u = 0)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    (hWker : ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ W.toEuclideanLin v = 0)
    {γ : ℝ} (hγ : 0 < γ) :
    symmPosCond (Bᵀ * B) (isSymm_gram B) + symmPosCond W hW.isHermitian.isSymm ^ 2 ≤
      symmPosCond (primalBlockGram B W γ) (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) := by
  have haMin := symmMinPosEig_pos_of_ne_zero (gram_posSemidef B) (gram_ne_zero_of_ne_zero hB0)
  have haMax := (symmMaxEig_pos_of_ne_zero (gram_posSemidef B) (gram_ne_zero_of_ne_zero hB0)).le
  have hwMin := symmMinPosEig_pos_of_ne_zero hW hW0
  rw [symmPosCond_def, symmPosCond_def, symmPosCond_def,
    primalBlockGram_symmMaxEig_eq hB0 hW hW0 hγ.ne',
    primalBlockGram_symmMinPosEig_eq hB0 hBker hW hW0 hWker hγ.ne']
  exact gamma_balance_lower_bound haMin haMax hwMin hγ

/-- **Optimal penalty scaling (`main.tex:212`)**: at
`\gamma_* = \sqrt{\lambda_{\min}^+(B^\top B)} / \lambda_{\min}^+(W)`,
`\chi(\mathbf{A}^\top\mathbf{A}) = \chi(B^\top B) + \chi^2(W)`. -/
theorem primalBlockGram_cond_min_at_gammaStar {m p d : ℕ} {B : Matrix (Fin p) (Fin d) ℝ}
    (hB0 : B ≠ 0) (hBker : ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ B.toEuclideanLin u = 0)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    (hWker : ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ W.toEuclideanLin v = 0) :
    let γStar := Real.sqrt (symmMinPosEig (Bᵀ * B) (isSymm_gram B)) /
      symmMinPosEig W hW.isHermitian.isSymm
    symmPosCond (primalBlockGram B W γStar)
        (primalBlockGram_isSymm B W γStar hW.isHermitian.isSymm) =
      symmPosCond (Bᵀ * B) (isSymm_gram B) + symmPosCond W hW.isHermitian.isSymm ^ 2 := by
  intro γStar
  have haMin := symmMinPosEig_pos_of_ne_zero (gram_posSemidef B) (gram_ne_zero_of_ne_zero hB0)
  have hwMin := symmMinPosEig_pos_of_ne_zero hW hW0
  have hγStar : γStar ≠ 0 := (div_pos (Real.sqrt_pos.2 haMin) hwMin).ne'
  rw [symmPosCond_def, symmPosCond_def, symmPosCond_def,
    primalBlockGram_symmMaxEig_eq hB0 hW hW0 hγStar,
    primalBlockGram_symmMinPosEig_eq hB0 hBker hW hW0 hWker hγStar]
  exact gamma_balance_attained haMin hwMin

/-- Upper Rayleigh bound `‖\mathbf{A} x‖^2 \le \lambda_{\max}(\mathbf{A}^\top\mathbf{A}) ‖x‖^2`.
-/
theorem norm_primalBlockOp_sq_le {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ) (x : StackedVec m d) :
    ‖primalBlockOp B W γ x‖ ^ 2 ≤
      symmMaxEig (primalBlockGram B W γ) (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) *
        ‖x‖ ^ 2 := by
  by_cases hne : Nonempty (Fin m × Fin d)
  · have _ : Nonempty (Fin m × Fin d) := hne
    have h1 : ‖primalBlockOp B W γ x‖ ^ 2 =
        ⟪x, (primalBlockGram B W γ).toEuclideanLin x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, inner_primalBlockOp_eq_inner_primalBlockAdj,
        primalBlockGram_toEuclideanLin_eq B W γ hW.isHermitian.isSymm]
    have h2 := (isHermitian_iff_isSymm.mpr
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm)).re_inner_le_maxEigenvalue_mul_norm_sq x
    rw [RCLike.re_to_real] at h2
    rw [symmMaxEig_of_nonempty]
    linarith
  · have _ : IsEmpty (Fin m × Fin d) := not_nonempty_iff.mp hne
    have hx0 : x = 0 := Subsingleton.elim _ _
    rw [hx0, map_zero, norm_zero]
    simp

/-- Lower Rayleigh bound
`\lambda_{\min}^+(\mathbf{A}^\top\mathbf{A}) ‖y‖^2 \le ‖\mathbf{A}^⊤ y‖^2` on
`LinearMap.range (primalBlockOp B W γ)`. -/
theorem le_norm_primalBlockAdj_sq_of_mem_range {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ) {y : PrimalDualVec m p d}
    (hy : y ∈ LinearMap.range (primalBlockOp B W γ)) :
    symmMinPosEig (primalBlockGram B W γ)
        (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) * ‖y‖ ^ 2 ≤
      ‖primalBlockAdj B W γ y‖ ^ 2 := by
  obtain ⟨x, rfl⟩ := hy
  let G := primalBlockGram B W γ
  have hG : G.PosSemidef := primalBlockGram_posSemidef B W γ hW
  have hy_norm : ‖primalBlockOp B W γ x‖ ^ 2 = ⟪x, G.toEuclideanLin x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_primalBlockOp_eq_inner_primalBlockAdj,
      primalBlockGram_toEuclideanLin_eq B W γ hW.isHermitian.isSymm]
  have hAdj : primalBlockAdj B W γ (primalBlockOp B W γ x) = G.toEuclideanLin x :=
    (primalBlockGram_toEuclideanLin_eq B W γ hW.isHermitian.isSymm x).symm
  have hH := isHermitian_iff_isSymm.mpr hG.isHermitian.isSymm
  let b := hH.eigenvectorBasis
  have hbdd : BddBelow {r : ℝ | 0 < r ∧ ∃ j : Fin m × Fin d, hH.eigenvalues j = r} :=
    ⟨0, fun _ h ↦ h.1.le⟩
  have heig_repr : ∀ (z : StackedVec m d) (i : Fin m × Fin d),
      b.repr (G.toEuclideanLin z) i = hH.eigenvalues i * b.repr z i := fun z i ↦ by
    have hsym : LinearMap.IsSymmetric G.toEuclideanLin :=
      isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian.isSymm
    calc b.repr (G.toEuclideanLin z) i = ⟪G.toEuclideanLin (b i), z⟫_ℝ := by
          rw [b.repr_apply_apply, (hsym (b i) z).symm]
      _ = hH.eigenvalues i * b.repr z i := by
          have hb : G.toEuclideanLin (b i) = hH.eigenvalues i • b i := by
            ext j; exact congrFun (hH.mulVec_eigenvectorBasis i) j
          rw [hb, real_inner_smul_left, b.repr_apply_apply]
  have hquad : ⟪x, G.toEuclideanLin x⟫_ℝ =
      ∑ i : Fin m × Fin d, hH.eigenvalues i * b.repr x i ^ 2 := by
    rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [heig_repr x i]; ring
  have hsq : ‖G.toEuclideanLin x‖ ^ 2 =
      ∑ i : Fin m × Fin d, hH.eigenvalues i ^ 2 * b.repr x i ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [heig_repr x i, Real.norm_eq_abs, sq_abs]; ring
  rw [hy_norm, hAdj, hquad, hsq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heig_nn : 0 ≤ hH.eigenvalues i := hH.posSemidef_iff_eigenvalues_nonneg.mp hG i
  rcases eq_or_lt_of_le heig_nn with h0 | hpos
  · simp [← h0]
  · have hle : symmMinPosEig G hG.isHermitian.isSymm ≤ hH.eigenvalues i :=
      csInf_le hbdd ⟨hpos, i, rfl⟩
    have hnonneg : 0 ≤ hH.eigenvalues i * b.repr x i ^ 2 :=
      mul_nonneg heig_nn (sq_nonneg (b.repr x i))
    nlinarith

end GramSpectrum

/-! ### 4. Decentralized APDG (Algorithm 1) and Chebyshev Acceleration -/

section DecentralizedAPDG

/-- Decentralized APDG iterate sequence (, `main.tex:166-186`) instantiating
`Optimization.apdgIter` on `(liftedGrad g, primalBlockOp B W γ, primalBlockAdj B W γ)`. -/
noncomputable def decentralizedAPDGSeq {m p d : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (γ μ L μA LA : ℝ) (x0 : StackedVec m d) (y0 : PrimalDualVec m p d) :
    ℕ → Optimization.APDGState (StackedVec m d) (PrimalDualVec m p d) :=
  Optimization.apdgIter (Optimization.apdgCanonicalConfig μ L μA LA)
    (liftedGrad g) (primalBlockOp B W γ) (primalBlockAdj B W γ) x0 y0

/-- Geometric Lyapunov decrease `\mathcal{V}_k \le \theta^k \mathcal{V}_0` for decentralized
APDG on `\eqref{eq:saddle_point_problem}`. -/
theorem decentralizedAPDG_lyapunov_iter_le {m p d : ℕ} {μ L μA LA : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g) (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ)
    (hμA_pos : 0 < μA)
    (hμA_le : μA ≤ symmMinPosEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm))
    (hLA_ge : symmMaxEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) ≤ LA)
    {xStar : StackedVec m d} {yStar : PrimalDualVec m p d}
    (hyStar : yStar ∈ LinearMap.range (primalBlockOp B W γ))
    (hxStar : primalBlockOp B W γ xStar = 0)
    (hKKT : liftedGrad g xStar + primalBlockAdj B W γ yStar = 0)
    (x0 : StackedVec m d) {y0 : PrimalDualVec m p d}
    (hy0 : y0 ∈ LinearMap.range (primalBlockOp B W γ)) (k : ℕ) :
    let c := Optimization.apdgCanonicalConfig μ L μA LA
    let seq := decentralizedAPDGSeq g B W γ μ L μA LA x0 y0
    Optimization.apdgLyapunov c (liftedObj f) (liftedGrad g) (primalBlockOp B W γ) xStar yStar
        (seq k) ≤
      c.theta ^ k * Optimization.apdgLyapunov c (liftedObj f) (liftedGrad g)
        (primalBlockOp B W γ) xStar yStar (seq 0) := by
  obtain ⟨hμ, hμL, hfl⟩ := hobj
  have hμALA : μA ≤ LA := hμA_le.trans
    ((symmMinPosEig_le_symmMaxEig (primalBlockGram_posSemidef B W γ hW)).trans hLA_ge)
  exact Optimization.apdgLyapunov_iter_le hμ hμL hμA_pos hμALA
    (liftedObj_strongConvexOn fun i ↦ (hfl i).1)
    (liftedObj_hasLipschitzGrad (hμ.trans_le hμL).le fun i ↦ (hfl i).2)
    (inner_primalBlockOp_eq_inner_primalBlockAdj B W γ)
    (fun x ↦ (norm_primalBlockOp_sq_le B hW γ x).trans
      (mul_le_mul_of_nonneg_right hLA_ge (sq_nonneg _)))
    le_rfl
    (fun y hy ↦ (mul_le_mul_of_nonneg_right hμA_le (sq_nonneg _)).trans
      (le_norm_primalBlockAdj_sq_of_mem_range B hW γ hy))
    hyStar hxStar hKKT x0 hy0 k

private lemma accuracy_of_rate_bound {m p d : ℕ} {μ L μA LA ε R : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g) (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ)
    (hμA_pos : 0 < μA)
    (hμA_le : μA ≤ symmMinPosEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm))
    (hLA_ge : symmMaxEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) ≤ LA)
    {xStar : StackedVec m d} {yStar : PrimalDualVec m p d}
    (hyStar : yStar ∈ LinearMap.range (primalBlockOp B W γ))
    (hxStar : primalBlockOp B W γ xStar = 0)
    (hKKT : liftedGrad g xStar + primalBlockAdj B W γ yStar = 0)
    (x0 : StackedVec m d) {y0 : PrimalDualVec m p d}
    (hy0 : y0 ∈ LinearMap.range (primalBlockOp B W γ))
    {N : ℕ} (hε : 0 < ε)
    (hR : 4 * max (Real.sqrt ((LA / μA) * (L / μ))) (LA / μA) ≤ R)
    (hN : R * Real.log (max 1 (2 * (Optimization.apdgCanonicalConfig μ L μA LA).etaX *
      Optimization.apdgLyapunov (Optimization.apdgCanonicalConfig μ L μA LA) (liftedObj f)
        (liftedGrad g) (primalBlockOp B W γ) xStar yStar
        (Optimization.apdgInit x0 y0) / ε ^ 2)) ≤ (N : ℝ)) :
    let seq := decentralizedAPDGSeq g B W γ μ L μA LA x0 y0
    ‖(seq N).x - xStar‖ ≤ ε ∧
      ‖primalBlockOp B W γ (seq N).x‖ ≤ Real.sqrt LA * ε ∧
      liftedObj f (seq N).x - liftedObj f xStar ≤ ‖liftedGrad g xStar‖ * ε + (L / 2) * ε ^ 2 ∧
      (primalBlockOp B W γ (seq N).x = 0 →
        liftedObj f (seq N).x - liftedObj f xStar ≤ (L / 2) * ε ^ 2) := by
  obtain ⟨hμ, hμL, hfl⟩ := hobj
  have hμALA : μA ≤ LA := hμA_le.trans
    ((symmMinPosEig_le_symmMaxEig (primalBlockGram_posSemidef B W γ hW)).trans hLA_ge)
  set c := Optimization.apdgCanonicalConfig μ L μA LA
  set V0 := Optimization.apdgLyapunov c (liftedObj f) (liftedGrad g) (primalBlockOp B W γ)
    xStar yStar (Optimization.apdgInit x0 y0)
  set κ := 4 * max (Real.sqrt ((LA / μA) * (L / μ))) (LA / μA)
  have hκ_pos : 0 < κ := by
    have : 0 < max (Real.sqrt ((LA / μA) * (L / μ))) (LA / μA) :=
      lt_max_of_lt_right (div_pos (hμA_pos.trans_le hμALA) hμA_pos)
    positivity
  have hstep1 : κ * Real.log (max 1 (2 * c.etaX * V0 / ε ^ 2)) ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_right hR (Real.log_nonneg (le_max_left _ _))).trans hN
  have hstep2 : Real.log (max 1 (2 * c.etaX * V0 / ε ^ 2)) ≤ (1 - c.theta) * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.2 hκ_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hκ_pos.ne', one_mul] at hmul
    refine hmul.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N))
    simpa only [one_div] using
      Optimization.one_sub_apdgCanonicalConfig_theta_ge hμ hμL hμA_pos hμALA
  exact Optimization.apdgIter_accuracy_of_steps hμ hμL hμA_pos hμALA
    (liftedObj_strongConvexOn fun i ↦ (hfl i).1)
    (liftedObj_hasLipschitzGrad (hμ.trans_le hμL).le fun i ↦ (hfl i).2)
    (inner_primalBlockOp_eq_inner_primalBlockAdj B W γ)
    (fun x ↦ (norm_primalBlockOp_sq_le B hW γ x).trans
      (mul_le_mul_of_nonneg_right hLA_ge (sq_nonneg _)))
    le_rfl
    (fun y hy ↦ (mul_le_mul_of_nonneg_right hμA_le (sq_nonneg _)).trans
      (le_norm_primalBlockAdj_sq_of_mem_range B hW γ hy))
    hyStar hxStar hKKT x0 hy0 hε hstep2

/-- **Iteration complexity of decentralized APDG (`main.tex:213-220`)**:
at optimal penalty scaling `\gamma_*`, `LA / \mu_A = \chi(B^\top B) + \chi^2(W)` and
`N = O(\max\{\sqrt{(\chi^2(W) + \chi(B^\top B))(L/\mu)},`
`\chi^2(W) + \chi(B^\top B)\} \log(1/\varepsilon))`
iterations suffice for `‖x^N - xStar‖ ≤ ε`, `‖\mathbf{A} x^N‖ ≤ \sqrt{LA} ε`, and
`F(x^N) - F(xStar) ≤ ‖\nabla F(xStar)‖ ε + (L/2) ε^2`. -/
theorem decentralizedAPDG_complexity {m p d : ℕ} {μ L ε : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g)
    {B : Matrix (Fin p) (Fin d) ℝ} (hB0 : B ≠ 0)
    (hBker : ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ B.toEuclideanLin u = 0)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    (hWker : ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ W.toEuclideanLin v = 0)
    (hε : 0 < ε) :
    let γStar := Real.sqrt (symmMinPosEig (Bᵀ * B) (isSymm_gram B)) /
      symmMinPosEig W hW.isHermitian.isSymm
    let μA := symmMinPosEig (primalBlockGram B W γStar)
      (primalBlockGram_isSymm B W γStar hW.isHermitian.isSymm)
    let LA := symmMaxEig (primalBlockGram B W γStar)
      (primalBlockGram_isSymm B W γStar hW.isHermitian.isSymm)
    let χ := symmPosCond (Bᵀ * B) (isSymm_gram B) + symmPosCond W hW.isHermitian.isSymm ^ 2
    LA / μA = χ ∧
      ∀ {xStar : StackedVec m d} {yStar : PrimalDualVec m p d},
        yStar ∈ LinearMap.range (primalBlockOp B W γStar) →
        primalBlockOp B W γStar xStar = 0 →
        liftedGrad g xStar + primalBlockAdj B W γStar yStar = 0 →
        ∀ (x0 : StackedVec m d) {y0 : PrimalDualVec m p d},
          y0 ∈ LinearMap.range (primalBlockOp B W γStar) →
          ∀ {N : ℕ},
            4 * max (Real.sqrt (χ * (L / μ))) χ *
              Real.log (max 1 (2 * (Optimization.apdgCanonicalConfig μ L μA LA).etaX *
                Optimization.apdgLyapunov (Optimization.apdgCanonicalConfig μ L μA LA)
                  (liftedObj f) (liftedGrad g) (primalBlockOp B W γStar) xStar yStar
                  (Optimization.apdgInit x0 y0) / ε ^ 2)) ≤ (N : ℝ) →
            let seq := decentralizedAPDGSeq g B W γStar μ L μA LA x0 y0
            ‖(seq N).x - xStar‖ ≤ ε ∧
              ‖primalBlockOp B W γStar (seq N).x‖ ≤ Real.sqrt LA * ε ∧
              liftedObj f (seq N).x - liftedObj f xStar ≤
                ‖liftedGrad g xStar‖ * ε + (L / 2) * ε ^ 2 ∧
              (primalBlockOp B W γStar (seq N).x = 0 →
                liftedObj f (seq N).x - liftedObj f xStar ≤ (L / 2) * ε ^ 2) := by
  intro γStar μA LA χ
  have hcond : LA / μA = χ := primalBlockGram_cond_min_at_gammaStar hB0 hBker hW hW0 hWker
  have haMin := symmMinPosEig_pos_of_ne_zero (gram_posSemidef B) (gram_ne_zero_of_ne_zero hB0)
  have hwMin := symmMinPosEig_pos_of_ne_zero hW hW0
  have hγStar : γStar ≠ 0 := (div_pos (Real.sqrt_pos.2 haMin) hwMin).ne'
  have hμA_pos : 0 < μA := by
    dsimp only [μA]
    rw [primalBlockGram_symmMinPosEig_eq hB0 hBker hW hW0 hWker hγStar]
    exact lt_min haMin (mul_pos (sq_pos_of_ne_zero hγStar) (sq_pos_of_pos hwMin))
  refine ⟨hcond, fun {xStar yStar} hyStar hxStar hKKT x0 {y0} hy0 {N} hN ↦ ?_⟩
  exact accuracy_of_rate_bound hobj B hW γStar hμA_pos le_rfl le_rfl hyStar hxStar hKKT
    x0 hy0 hε (by rw [hcond]) hN

private lemma exists_vec_toEuclideanLin_ne_zero_of_ne_zero {m n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix m n ℝ} (hM : M ≠ 0) :
    ∃ v : EuclideanSpace ℝ n, M.toEuclideanLin v ≠ 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hM (Matrix.ext fun i j ↦ hall i j)
  refine ⟨WithLp.toLp 2 (Pi.single j 1), fun h0 ↦ hij ?_⟩
  have hi := congrFun (congrArg WithLp.ofLp h0) i
  simpa [ofLp_toEuclideanLin_apply, mulVec_single_one] using hi

private noncomputable def posSemidefSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) : Matrix n n ℝ :=
  let hH := isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm
  Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
    (diagonal fun i ↦ Real.sqrt (hH.eigenvalues i))

private lemma posSemidefSqrt_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    (posSemidefSqrt hS)ᵀ * posSemidefSqrt hS = S := by
  let hH := isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm
  have hsym : (posSemidefSqrt hS)ᵀ = posSemidefSqrt hS := by
    dsimp only [posSemidefSqrt]
    rw [Unitary.conjStarAlgAut_apply, transpose_mul, transpose_mul, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose, diagonal_transpose, mul_assoc]
  rw [hsym, posSemidefSqrt, ← map_mul, diagonal_mul_diagonal]
  have hdiag : (diagonal fun i ↦ Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i)) =
      diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    ext i j
    simp only [diagonal_apply, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
    split_ifs with hij
    · exact Real.mul_self_sqrt (hH.posSemidef_iff_eigenvalues_nonneg.mp hS i)
    · rfl
  rw [hdiag, ← hH.spectral_theorem]

/-- **Chebyshev preconditioning condition bound (`main.tex:223-224`)**:
for `K = max 1 ⌈√χ(W)⌉` and `M = max 1 ⌈√χ(Bᵀ * B)⌉`, the Chebyshev-filtered mixing matrix
`W_tilde = P_K(W)` and constraint factor `B_tilde` (`B_tildeᵀ * B_tilde = P_M(Bᵀ * B)`) have
degree bounds `≤ K, ≤ M`, preserve the kernels of `W` and `B`, and satisfy
`\chi(\mathbf{A}_{\mathrm{cheb}}^\top \mathbf{A}_{\mathrm{cheb}}) \le 3 + 3^2 = 12` at optimal
`\gamma_*`. -/
theorem chebyshevAPDG_cond_le_twelve {m p d : ℕ} {B : Matrix (Fin p) (Fin d) ℝ}
    (hB0 : B ≠ 0) (hBker : ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ B.toEuclideanLin u = 0)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    (hWker : ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ W.toEuclideanLin v = 0) :
    let K := max 1 ⌈Real.sqrt (symmPosCond W hW.isHermitian.isSymm)⌉₊
    let M := max 1 ⌈Real.sqrt (symmPosCond (Bᵀ * B) (isSymm_gram B))⌉₊
    let pW := chebyshevFilterPoly (symmMinPosEig W hW.isHermitian.isSymm)
      (symmMaxEig W hW.isHermitian.isSymm) K
    let pB := chebyshevFilterPoly (symmMinPosEig (Bᵀ * B) (isSymm_gram B))
      (symmMaxEig (Bᵀ * B) (isSymm_gram B)) M
    let W_tilde := Polynomial.aeval W pW
    let G_tilde := Polynomial.aeval (Bᵀ * B) pB
    ∃ (hW_tilde : W_tilde.PosSemidef) (B_tilde : Matrix (Fin d) (Fin d) ℝ),
      B_tildeᵀ * B_tilde = G_tilde ∧
      pW.natDegree ≤ K ∧
      pB.natDegree ≤ M ∧
      (∀ v : EuclideanSpace ℝ (Fin m), W_tilde.toEuclideanLin v = 0 ↔ W.toEuclideanLin v = 0) ∧
      (∀ u : EuclideanSpace ℝ (Fin d), B_tilde.toEuclideanLin u = 0 ↔ B.toEuclideanLin u = 0) ∧
      let γStar := Real.sqrt (symmMinPosEig (B_tildeᵀ * B_tilde) (isSymm_gram B_tilde)) /
        symmMinPosEig W_tilde hW_tilde.isHermitian.isSymm
      symmPosCond (primalBlockGram B_tilde W_tilde γStar)
        (primalBlockGram_isSymm B_tilde W_tilde γStar hW_tilde.isHermitian.isSymm) ≤ 12 := by
  intro K M pW pB W_tilde G_tilde
  have hK1 : 1 ≤ K := le_max_left _ _
  have hM1 : 1 ≤ M := le_max_left _ _
  obtain ⟨hW_tilde, hW_ker, hW_min, hW_max⟩ := chebyshevFilterPoly_cond_le_three hW hW0 hK1
    ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _)))
  obtain ⟨hG_tilde, hG_ker, hG_min, hG_max⟩ := chebyshevFilterPoly_cond_le_three
    (gram_posSemidef B) (gram_ne_zero_of_ne_zero hB0) hM1
    ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _)))
  let B_tilde := posSemidefSqrt hG_tilde
  have hB_gram : B_tildeᵀ * B_tilde = G_tilde := posSemidefSqrt_transpose_mul_self hG_tilde
  have hW_tilde0 : W_tilde ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_vec_toEuclideanLin_ne_zero_of_ne_zero hW0
    intro h0; exact hv ((hW_ker v).1 (by
      change W_tilde.toEuclideanLin v = 0; rw [h0]; simp))
  have hB_ker : ∀ u : EuclideanSpace ℝ (Fin d),
      B_tilde.toEuclideanLin u = 0 ↔ B.toEuclideanLin u = 0 := by
    intro u
    have h1 : B_tilde.toEuclideanLin u = 0 ↔ G_tilde.toEuclideanLin u = 0 := by
      rw [← hB_gram, toEuclideanLin_mul]
      refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
      have hsq : ‖B_tilde.toEuclideanLin u‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_eq_transpose, h, inner_zero_right]
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    have h2 : (Bᵀ * B).toEuclideanLin u = 0 ↔ B.toEuclideanLin u = 0 := by
      rw [toEuclideanLin_mul]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
      have hsq : ‖B.toEuclideanLin u‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_eq_transpose, h, inner_zero_right]
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    exact h1.trans ((hG_ker u).trans h2)
  have hB_tilde0 : B_tilde ≠ 0 := by
    obtain ⟨u, hu⟩ := exists_vec_toEuclideanLin_ne_zero_of_ne_zero hB0
    intro h0; exact hu ((hB_ker u).1 (by rw [h0]; simp))
  refine ⟨hW_tilde, B_tilde, hB_gram, chebyshevFilterPoly_natDegree_le _ _ hK1,
    chebyshevFilterPoly_natDegree_le _ _ hM1, hW_ker, hB_ker, ?_⟩
  intro γStar
  obtain ⟨u₀, hu₀0, hu₀⟩ := hBker
  obtain ⟨v₀, hv₀0, hv₀⟩ := hWker
  rw [primalBlockGram_cond_min_at_gammaStar hB_tilde0 ⟨u₀, hu₀0, (hB_ker u₀).2 hu₀⟩
    hW_tilde hW_tilde0 ⟨v₀, hv₀0, (hW_ker v₀).2 hv₀⟩]
  have hW_cond : symmPosCond W_tilde hW_tilde.isHermitian.isSymm ≤ 3 := by
    rw [symmPosCond_def, div_le_iff₀ (by linarith)]; linarith
  have hB_cond : symmPosCond (B_tildeᵀ * B_tilde) (isSymm_gram B_tilde) ≤ 3 := by
    have hmin_eq : symmMinPosEig (B_tildeᵀ * B_tilde) (isSymm_gram B_tilde) =
        symmMinPosEig G_tilde hG_tilde.isHermitian.isSymm := by simp only [hB_gram]
    have hmax_eq : symmMaxEig (B_tildeᵀ * B_tilde) (isSymm_gram B_tilde) =
        symmMaxEig G_tilde hG_tilde.isHermitian.isSymm := by simp only [hB_gram]
    rw [symmPosCond_def, hmin_eq, hmax_eq, div_le_iff₀ (by linarith)]; linarith
  have hW_cond_nn : 0 ≤ symmPosCond W_tilde hW_tilde.isHermitian.isSymm :=
    div_nonneg (by linarith [symmMinPosEig_le_symmMaxEig hW_tilde]) (by linarith)
  nlinarith

/-- **Chebyshev-preconditioned APDG complexity (`main.tex:225-230`)**:
with `K = max 1 ⌈√χ(W)⌉` and `M = max 1 ⌈√χ(Bᵀ * B)⌉`, running APDG on the Chebyshev-filtered
system reaches `‖x^N - xStar‖ ≤ ε` in `N = O(√(L / μ) log(1 / ε))` gradient evaluations per node
(explicitly `48 * √(L / μ) * log(max 1 (2 * η_x * V_0 / ε^2)) ≤ N`), at most `N * K`
communication rounds, and at most `2 * N * M` multiplications by `B, Bᵀ` per node. -/
theorem chebyshevAPDG_complexity {m p d : ℕ} {μ L ε : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g)
    {B : Matrix (Fin p) (Fin d) ℝ} (hB0 : B ≠ 0)
    (hBker : ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ B.toEuclideanLin u = 0)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    (hWker : ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ W.toEuclideanLin v = 0)
    (hε : 0 < ε) :
    let K := max 1 ⌈Real.sqrt (symmPosCond W hW.isHermitian.isSymm)⌉₊
    let M := max 1 ⌈Real.sqrt (symmPosCond (Bᵀ * B) (isSymm_gram B))⌉₊
    let pW := chebyshevFilterPoly (symmMinPosEig W hW.isHermitian.isSymm)
      (symmMaxEig W hW.isHermitian.isSymm) K
    let pB := chebyshevFilterPoly (symmMinPosEig (Bᵀ * B) (isSymm_gram B))
      (symmMaxEig (Bᵀ * B) (isSymm_gram B)) M
    ∃ (W_tilde : Matrix (Fin m) (Fin m) ℝ) (hW_tilde : W_tilde.PosSemidef)
      (B_tilde : Matrix (Fin d) (Fin d) ℝ),
      W_tilde = Polynomial.aeval W pW ∧
      B_tildeᵀ * B_tilde = Polynomial.aeval (Bᵀ * B) pB ∧
      pW.natDegree ≤ K ∧
      2 * pB.natDegree ≤ 2 * M ∧
      let γStar := Real.sqrt (symmMinPosEig (B_tildeᵀ * B_tilde) (isSymm_gram B_tilde)) /
        symmMinPosEig W_tilde hW_tilde.isHermitian.isSymm
      let μA := symmMinPosEig (primalBlockGram B_tilde W_tilde γStar)
        (primalBlockGram_isSymm B_tilde W_tilde γStar hW_tilde.isHermitian.isSymm)
      let LA := symmMaxEig (primalBlockGram B_tilde W_tilde γStar)
        (primalBlockGram_isSymm B_tilde W_tilde γStar hW_tilde.isHermitian.isSymm)
      ∀ {xStar : StackedVec m d} {yStar : PrimalDualVec m d d},
        yStar ∈ LinearMap.range (primalBlockOp B_tilde W_tilde γStar) →
        primalBlockOp B_tilde W_tilde γStar xStar = 0 →
        liftedGrad g xStar + primalBlockAdj B_tilde W_tilde γStar yStar = 0 →
        ∀ (x0 : StackedVec m d) {y0 : PrimalDualVec m d d},
          y0 ∈ LinearMap.range (primalBlockOp B_tilde W_tilde γStar) →
          ∀ {N : ℕ},
            48 * Real.sqrt (L / μ) *
              Real.log (max 1 (2 * (Optimization.apdgCanonicalConfig μ L μA LA).etaX *
                Optimization.apdgLyapunov (Optimization.apdgCanonicalConfig μ L μA LA)
                  (liftedObj f) (liftedGrad g) (primalBlockOp B_tilde W_tilde γStar) xStar yStar
                  (Optimization.apdgInit x0 y0) / ε ^ 2)) ≤ (N : ℝ) →
            let seq := decentralizedAPDGSeq g B_tilde W_tilde γStar μ L μA LA x0 y0
            ‖(seq N).x - xStar‖ ≤ ε ∧
              ‖primalBlockOp B_tilde W_tilde γStar (seq N).x‖ ≤ Real.sqrt LA * ε ∧
              liftedObj f (seq N).x - liftedObj f xStar ≤
                ‖liftedGrad g xStar‖ * ε + (L / 2) * ε ^ 2 ∧
              N * pW.natDegree ≤ N * K ∧
              N * (2 * pB.natDegree) ≤ 2 * N * M := by
  intro K M pW pB
  obtain ⟨hW_tilde, B_tilde, hB_gram, hdegW, hdegB, hkerW, hkerB, hcond12⟩ :=
    chebyshevAPDG_cond_le_twelve hB0 hBker hW hW0 hWker
  set W_tilde := Polynomial.aeval W pW
  refine ⟨W_tilde, hW_tilde, B_tilde, rfl, hB_gram, hdegW, Nat.mul_le_mul_left 2 hdegB, ?_⟩
  intro γStar μA LA xStar yStar hyStar hxStar hKKT x0 y0 hy0 N hN
  obtain ⟨hμ, hμL, hfl⟩ := hobj
  have hW_tilde0 : W_tilde ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_vec_toEuclideanLin_ne_zero_of_ne_zero hW0
    intro h0; exact hv ((hkerW v).1 (by rw [h0]; simp))
  have hB_tilde0 : B_tilde ≠ 0 := by
    obtain ⟨u, hu⟩ := exists_vec_toEuclideanLin_ne_zero_of_ne_zero hB0
    intro h0; exact hu ((hkerB u).1 (by rw [h0]; simp))
  have haMin := symmMinPosEig_pos_of_ne_zero (gram_posSemidef B_tilde)
    (gram_ne_zero_of_ne_zero hB_tilde0)
  have hwMin := symmMinPosEig_pos_of_ne_zero hW_tilde hW_tilde0
  have hγStar : γStar ≠ 0 := (div_pos (Real.sqrt_pos.2 haMin) hwMin).ne'
  obtain ⟨u₀, hu₀0, hu₀⟩ := hBker
  obtain ⟨v₀, hv₀0, hv₀⟩ := hWker
  have hμA_pos : 0 < μA := by
    dsimp only [μA]
    rw [primalBlockGram_symmMinPosEig_eq hB_tilde0 ⟨u₀, hu₀0, (hkerB u₀).2 hu₀⟩
      hW_tilde hW_tilde0 ⟨v₀, hv₀0, (hkerW v₀).2 hv₀⟩ hγStar]
    exact lt_min haMin (mul_pos (sq_pos_of_ne_zero hγStar) (sq_pos_of_pos hwMin))
  have hLA_ge : μA ≤ LA := symmMinPosEig_le_symmMaxEig
    (primalBlockGram_posSemidef B_tilde W_tilde γStar hW_tilde)
  have hLAμA : LA / μA ≤ 12 := hcond12
  have hLμ_ge : 1 ≤ Real.sqrt (L / μ) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt ((one_le_div hμ).2 hμL)
  have hrate_le :
      4 * max (Real.sqrt ((LA / μA) * (L / μ))) (LA / μA) ≤ 48 * Real.sqrt (L / μ) := by
    have hb1 : Real.sqrt ((LA / μA) * (L / μ)) ≤ 12 * Real.sqrt (L / μ) := by
      rw [Real.sqrt_mul (div_nonneg (hμA_pos.trans_le hLA_ge).le hμA_pos.le)]
      exact mul_le_mul_of_nonneg_right
        ((Real.sqrt_le_left (by norm_num)).2 (by nlinarith)) (Real.sqrt_nonneg _)
    have hb2 : LA / μA ≤ 12 * Real.sqrt (L / μ) := by nlinarith
    have hmax := max_le hb1 hb2
    linarith
  obtain ⟨h1, h2, h3, _⟩ := accuracy_of_rate_bound ⟨hμ, hμL, hfl⟩ B_tilde hW_tilde γStar
    hμA_pos le_rfl le_rfl hyStar hxStar hKKT x0 hy0 hε hrate_le hN
  refine ⟨h1, h2, h3, Nat.mul_le_mul_left N hdegW, ?_⟩
  calc N * (2 * pB.natDegree) ≤ N * (2 * M) := Nat.mul_le_mul_left N (Nat.mul_le_mul_left 2 hdegB)
    _ = 2 * N * M := by ring

end DecentralizedAPDG

end Papers.arxiv_2207_04555

end
