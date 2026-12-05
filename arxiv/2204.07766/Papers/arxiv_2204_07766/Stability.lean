module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Venus Pasandi, Hamid Sadeghian, Mehdi Keshmiri, and Daniele Pucci, "An Integrated Programmable
CPG with Bounded Output", arXiv:2204.07766 (v1), https://arxiv.org/abs/2204.07766 (DOI:
10.1109/TAC.2022.3166715). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Notations, Stability Predicates, and Global Forward ODE Well-Posedness

This module formalizes the foundational notation, periodic-trajectory and orbital stability
definitions, and global forward ODE well-posedness infrastructure used throughout the programmable
oscillator and integrated CPG formalization (`arXiv:2204.07766v1`, Sections 3 and 4.1).

## Main declarations

* Componentwise hyperbolic and matrix operators: `vecTanh`, `vecArtanh`, `vecAbs`, `diagVec`,
  `matMulVec`, `coordCLM`, `vecTanh_def`, `vecTanh_apply`, `vecTanh_zero`, `abs_vecTanh_lt_one`,
  `norm_vecTanh_le`, `continuous_vecTanh`, `contDiff_vecTanh`, `lipschitzWith_vecTanh`,
  `hasDerivAt_vecTanh`, `vecArtanh_def`, `vecArtanh_apply`, `vecArtanh_vecTanh`,
  `vecTanh_vecArtanh`, `vecAbs_def`, `vecAbs_apply`, `diagVec_def`, `diagVec_apply`,
  `isSymm_diagVec`, `matMulVec_def`, `matMulVec_apply`, `matMulVec_clm`, `matMulVec_zero`,
  `matMulVec_add`, `matMulVec_sub`, `matMulVec_smul`, `matMulVec_one`, `matMulVec_mul`,
  `matMulVec_diagVec`, `inner_matMulVec_eq_dotProduct`, `inner_matMulVec_symm`,
  `exists_pos_quadratic_bounds`, `inner_matMulVec_pos`, `inner_matMulVec_nonneg`.
* Shape and full-state coordinates: `mkShape`, `shapeFst`, `shapeSnd`, `mkShape_def`,
  `shapeFst_def`, `shapeSnd_def`, `shapeFst_mkShape`, `shapeSnd_mkShape`,
  `mkShape_shapeFst_shapeSnd`, `shape_ext`, `mkShape_clm`, `shapeFst_clm`, `shapeSnd_clm`,
  `inner_mkShape`, `norm_sq_mkShape`, `hasDerivAt_mkShape`, `mkState`, `stateShape`,
  `statePhase`, `mkState_def`, `stateShape_def`, `statePhase_def`, `stateShape_mkState`,
  `statePhase_mkState`, `mkState_stateShape_statePhase`, `state_ext`, `mkState_clm`,
  `stateShape_clm`, `statePhase_clm`, `inner_mkState`, `norm_sq_mkState`, `hasDerivAt_mkState`.
* Periodicity and stability predicates: `IsSmallestPeriod`, `isSmallestPeriod_def`, `orbitDist`,
  `orbitDist_def`, `orbitDist_nonneg`, `orbitDist_le_dist`, `exists_mem_Icc_orbitDist_eq_dist`,
  `IsForwardSolutionOn`, `isForwardSolutionOn_def`, `IsForwardSolutionOn.shift`,
  `IsForwardSolutionOn.unshift`, `IsTrajStable`, `isTrajStable_def`, `IsTrajAS`, `isTrajAS_def`,
  `IsGloballyTrajAS`, `isGloballyTrajAS_def`, `IsOrbitallyStable`, `isOrbitallyStable_def`,
  `IsAOS`, `isAOS_def`, `IsGloballyAOS`, `isGloballyAOS_def`.
* Global forward ODE existence, uniqueness, and Barbalat helpers: `radialClamp`,
  `lipschitzWith_radialClamp`, `exists_forward_solution_of_barrier`,
  `eqOn_Ici_of_isForwardSolution_of_barrier`, `uniformContinuousOn_of_norm_hasDerivAt_le`,
  `tendsto_zero_of_hasDerivAt_add_of_uniformContinuousOn`.

## Source correspondence

* Section 3: `vecTanh`, `vecArtanh`, `vecAbs`, `diagVec`, `matMulVec`,
  `mkShape`, `mkState`, `IsSmallestPeriod`.
* Section 4.1: `orbitDist`, `IsTrajStable`, `IsTrajAS`,
  `IsGloballyTrajAS`, `IsOrbitallyStable`, `IsAOS`, `IsGloballyAOS`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_07766

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal RealInnerProductSpace

section Operators

/-- Coordinate projection on `EuclideanSpace ℝ (Fin m)` as a continuous linear map. -/
noncomputable def coordCLM {m : ℕ} (i : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).toContinuousLinearMap

/-- Definitional equation for `coordCLM`. -/
lemma coordCLM_def {m : ℕ} (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    coordCLM i x = x i := rfl

@[simp]
lemma coordCLM_apply {m : ℕ} (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    coordCLM i x = x i := rfl

/-- Componentwise hyperbolic tangent $\tanh(\boldsymbol{q}) : \mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def vecTanh {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.tanh (q i))

/-- Definitional equation for `vecTanh`. -/
lemma vecTanh_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    vecTanh q = WithLp.toLp 2 (fun i ↦ Real.tanh (q i)) := rfl

@[simp]
lemma vecTanh_apply {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecTanh q i = Real.tanh (q i) := rfl

@[simp]
lemma vecTanh_zero {n : ℕ} : vecTanh (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i
  simp

/-- Each component of `vecTanh q` has absolute value strictly less than `1`. -/
theorem abs_vecTanh_lt_one {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |vecTanh q i| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh (q i), Real.tanh_lt_one (q i)⟩

/-- Euclidean norm bound `‖vecTanh q‖ ≤ √n`. -/
theorem norm_vecTanh_le {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    ‖vecTanh q‖ ≤ Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, ‖vecTanh q i‖ ^ 2
      ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlt := abs_vecTanh_lt_one q i
        rw [abs_lt] at hlt
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [hlt.1, hlt.2]
    _ = n := by simp

/-- Continuity of `vecTanh`. -/
@[continuity, fun_prop]
theorem continuous_vecTanh {n : ℕ} : Continuous (vecTanh (n := n)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  change Continuous (fun q ↦ e (fun i ↦ Real.tanh (coordCLM i q)))
  exact e.continuous.comp (continuous_pi fun i ↦ Real.continuous_tanh.comp (coordCLM i).continuous)

/-- Smoothness of `vecTanh`. -/
@[fun_prop]
theorem contDiff_vecTanh {n : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (vecTanh (n := n)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  change ContDiff ℝ k (fun q ↦ e (fun i ↦ Real.tanh (coordCLM i q)))
  exact e.contDiff.comp (contDiff_pi.mpr fun i ↦ Real.contDiff_tanh.comp (coordCLM i).contDiff)

/-- `vecTanh` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_vecTanh {n : ℕ} : LipschitzWith 1 (vecTanh (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.dist_eq, Real.dist_eq, vecTanh_apply, vecTanh_apply, sq_abs, sq_abs]
  have hderiv : ∀ z : ℝ, ‖deriv Real.tanh z‖ ≤ 1 := fun z ↦ by
    rw [Real.deriv_tanh, ← Real.one_sub_tanh_sq, Real.norm_of_nonneg (by
      nlinarith [Real.neg_one_lt_tanh z, Real.tanh_lt_one z])]
    nlinarith [sq_nonneg (Real.tanh z)]
  have hlip : LipschitzWith 1 Real.tanh :=
    lipschitzWith_of_nnNorm_deriv_le Real.contDiff_tanh.differentiable_one fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact hderiv z
  have hle := hlip.dist_le_mul (x i) (y i)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hle
  exact sq_le_sq.mpr hle

/-- Chain rule for `vecTanh` along a differentiable curve. -/
theorem hasDerivAt_vecTanh {n : ℕ} {q q' : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hq : HasDerivAt q (q' t) t) :
    HasDerivAt (fun s ↦ vecTanh (q s))
      (WithLp.toLp 2 (fun i ↦ (1 - Real.tanh (q t i) ^ 2) * q' t i)) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have hcoord : ∀ i : Fin n, HasDerivAt (fun s ↦ Real.tanh (q s i))
      ((1 - Real.tanh (q t i) ^ 2) * q' t i) t := fun i ↦ by
    have hi : HasDerivAt (fun s ↦ q s i) (q' t i) t := (coordCLM i).hasFDerivAt.comp_hasDerivAt t hq
    exact ((Real.hasDerivAt_tanh (q t i)).scomp t hi).congr_deriv
      (show (q' t i) • (1 / Real.cosh (q t i) ^ 2) =
        (1 - Real.tanh (q t i) ^ 2) * q' t i by
        rw [smul_eq_mul, mul_comm, Real.one_sub_tanh_sq])
  have hpi : HasDerivAt (fun s (i : Fin n) ↦ Real.tanh (q s i))
      (fun i ↦ (1 - Real.tanh (q t i) ^ 2) * q' t i) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    exact (hasDerivAt_iff_tendsto_slope.mp (hcoord i)).congr fun s ↦ rfl
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

/-- Componentwise inverse hyperbolic tangent $\tanh^{-1}(\boldsymbol{q})$. -/
noncomputable def vecArtanh {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.artanh (q i))

/-- Definitional equation for `vecArtanh`. -/
lemma vecArtanh_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    vecArtanh q = WithLp.toLp 2 (fun i ↦ Real.artanh (q i)) := rfl

@[simp]
lemma vecArtanh_apply {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecArtanh q i = Real.artanh (q i) := rfl

@[simp]
lemma vecArtanh_vecTanh {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    vecArtanh (vecTanh q) = q := by
  ext i
  exact Real.artanh_tanh (q i)

/-- Left-inversion `vecTanh (vecArtanh q) = q` when `|q i| < 1` componentwise. -/
theorem vecTanh_vecArtanh {n : ℕ} {q : EuclideanSpace ℝ (Fin n)} (hq : ∀ i, |q i| < 1) :
    vecTanh (vecArtanh q) = q := by
  ext i
  exact Real.tanh_artanh (abs_lt.mp (hq i))

/-- Componentwise absolute value vector $|\boldsymbol{q}| \in \mathbb{R}^n$. -/
noncomputable def vecAbs {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ |q i|)

/-- Definitional equation for `vecAbs`. -/
lemma vecAbs_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    vecAbs q = WithLp.toLp 2 (fun i ↦ |q i|) := rfl

@[simp]
lemma vecAbs_apply {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecAbs q i = |q i| := rfl

/-- Diagonal matrix $\breve{\boldsymbol{q}} = \mathrm{diag}(\boldsymbol{q})$ attached to
$\boldsymbol{q} \in \mathbb{R}^n$. -/
noncomputable def diagVec {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ q i)

/-- Definitional equation for `diagVec`. -/
lemma diagVec_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    diagVec q = Matrix.diagonal (fun i ↦ q i) := rfl

@[simp]
lemma diagVec_apply {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    diagVec q i j = if i = j then q i else 0 :=
  Matrix.diagonal_apply (fun k ↦ q k) i j

/-- `diagVec q` is symmetric for every `q`. -/
theorem isSymm_diagVec {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) : (diagVec q).IsSymm :=
  Matrix.isSymm_diagonal (fun i ↦ q i)

/-- Matrix-vector product $A \boldsymbol{x}$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matMulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (A *ᵥ x.ofLp)

/-- Definitional equation for `matMulVec`. -/
lemma matMulVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

@[simp]
lemma matMulVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    matMulVec A x i = (A *ᵥ x.ofLp) i := rfl

/-- `matMulVec A` as a continuous linear map. -/
noncomputable def matMulVecCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
    ((Matrix.toLin' A).toContinuousLinearMap.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap)

@[simp]
lemma matMulVecCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVecCLM A x = matMulVec A x := rfl

@[simp]
lemma matMulVec_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matMulVec A 0 = 0 :=
  (matMulVecCLM A).map_zero

@[simp]
lemma matMulVec_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matMulVec A (x + y) = matMulVec A x + matMulVec A y :=
  (matMulVecCLM A).map_add x y

@[simp]
lemma matMulVec_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matMulVec A (x - y) = matMulVec A x - matMulVec A y :=
  (matMulVecCLM A).map_sub x y

@[simp]
lemma matMulVec_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec A (c • x) = c • matMulVec A x :=
  (matMulVecCLM A).map_smul c x

@[simp]
lemma matMulVec_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  ext i
  simp

/-- Associativity `matMulVec (A * B) x = matMulVec A (matMulVec B x)`. -/
theorem matMulVec_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec (A * B) x = matMulVec A (matMulVec B x) := by
  apply WithLp.ofLp_injective 2
  dsimp [matMulVec]
  rw [Matrix.mulVec_mulVec]

@[simp]
lemma diagVec_mulVec {n : ℕ} (d x : EuclideanSpace ℝ (Fin n)) :
    diagVec d *ᵥ x.ofLp = fun i ↦ d i * x i := by
  ext i
  exact Matrix.mulVec_diagonal _ _ i

/-- Coordinate formula for `matMulVec (diagVec d) x`. -/
theorem matMulVec_diagVec {n : ℕ} (d x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    matMulVec (diagVec d) x i = d i * x i := by
  simp

/-- Inner product `⟪x, matMulVec A y⟫` equals `x.ofLp ⬝ᵥ A *ᵥ y.ofLp`. -/
theorem inner_matMulVec_eq_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, matMulVec A y⟫ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Symmetry of `⟪·, matMulVec A ·⟫` for symmetric matrices `A`. -/
theorem inner_matMulVec_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪matMulVec A x, y⟫ = ⟪x, matMulVec A y⟫ := by
  rw [real_inner_comm, inner_matMulVec_eq_dotProduct, inner_matMulVec_eq_dotProduct,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

/-- Uniform positive quadratic bounds `c₁ ‖x‖² ≤ ⟪x, A x⟫ ≤ c₂ ‖x‖²` for positive definite `A`. -/
theorem exists_pos_quadratic_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      c₁ * ‖x‖ ^ 2 ≤ ⟪x, matMulVec A x⟫ ∧ ⟪x, matMulVec A x⟫ ≤ c₂ * ‖x‖ ^ 2 := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := TauCeti.exists_uniform_quadratic_bounds (X := Unit)
    (fun _ ↦ A) continuous_const (fun _ ↦ hA)
  refine ⟨c₁, c₂, hc₁, hc₂, fun x ↦ ?_⟩
  have hx := hbd () x
  rwa [Matrix.toQuadraticForm'_apply, ← inner_matMulVec_eq_dotProduct] at hx

/-- Strict positivity `0 < ⟪x, matMulVec A x⟫` for positive definite `A` and nonzero `x`. -/
theorem inner_matMulVec_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < ⟪x, matMulVec A x⟫ := by
  rw [inner_matMulVec_eq_dotProduct]
  exact hA.dotProduct_mulVec_pos fun h0 ↦ hx (WithLp.ofLp_injective 2 h0)

/-- Nonnegativity `0 ≤ ⟪x, matMulVec A x⟫` for positive definite `A`. -/
theorem inner_matMulVec_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪x, matMulVec A x⟫ := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (inner_matMulVec_pos hA hx).le

end Operators

section Coordinates

/-- Concatenation $\boldsymbol{x} = [\boldsymbol{s}_1^\top, \boldsymbol{s}_2^\top]^\top \in
\mathbb{R}^{2n}$ of two $n$-vectors in shape space. -/
noncomputable def mkShape {n : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 (fun i : Fin (2 * n) ↦
    if h : i.1 < n then s₁ ⟨i.1, h⟩ else s₂ ⟨i.1 - n, by omega⟩)

/-- First $n$-vector component $\boldsymbol{s}_1$ of a shape vector $\boldsymbol{x}$. -/
noncomputable def shapeFst {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ x ⟨i.1, by omega⟩)

/-- Second $n$-vector component $\boldsymbol{s}_2$ of a shape vector $\boldsymbol{x}$. -/
noncomputable def shapeSnd {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ x ⟨n + i.1, by omega⟩)

/-- Definitional equation for `mkShape`. -/
lemma mkShape_def {n : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin n)) :
    mkShape s₁ s₂ = WithLp.toLp 2 (fun i : Fin (2 * n) ↦
      if h : i.1 < n then s₁ ⟨i.1, h⟩ else s₂ ⟨i.1 - n, by omega⟩) := rfl

/-- Definitional equation for `shapeFst`. -/
lemma shapeFst_def {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeFst x = WithLp.toLp 2 (fun i : Fin n ↦ x ⟨i.1, by omega⟩) := rfl

/-- Definitional equation for `shapeSnd`. -/
lemma shapeSnd_def {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeSnd x = WithLp.toLp 2 (fun i : Fin n ↦ x ⟨n + i.1, by omega⟩) := rfl

@[simp]
lemma shapeFst_mkShape {n : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin n)) :
    shapeFst (mkShape s₁ s₂) = s₁ := by
  ext i
  simp [shapeFst_def, mkShape_def]

@[simp]
lemma shapeSnd_mkShape {n : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin n)) :
    shapeSnd (mkShape s₁ s₂) = s₂ := by
  ext i
  simp [shapeSnd_def, mkShape_def]

@[simp]
lemma mkShape_shapeFst_shapeSnd {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) :
    mkShape (shapeFst x) (shapeSnd x) = x := by
  ext ⟨i, hi⟩
  by_cases h : i < n
  · simp [mkShape_def, shapeFst_def, h]
  · have heq : n + (i - n) = i := by omega
    simp [mkShape_def, shapeSnd_def, h, heq]

/-- Extensionality on `EuclideanSpace ℝ (Fin (2 * n))` via `shapeFst` and `shapeSnd`. -/
@[scoped ext]
theorem shape_ext {n : ℕ} {x y : EuclideanSpace ℝ (Fin (2 * n))}
    (h₁ : shapeFst x = shapeFst y) (h₂ : shapeSnd x = shapeSnd y) : x = y := by
  rw [← mkShape_shapeFst_shapeSnd x, ← mkShape_shapeFst_shapeSnd y, h₁, h₂]

private lemma sum_fin_two_mul {n : ℕ} (f : Fin (2 * n) → ℝ) :
    (∑ i : Fin (2 * n), f i) =
      (∑ i : Fin n, f ⟨i.1, by omega⟩) + ∑ i : Fin n, f ⟨n + i.1, by omega⟩ := by
  let e : Fin (n + n) ≃ Fin (2 * n) := finCongr (two_mul n).symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  congr 1

/-- Inner product on `EuclideanSpace ℝ (Fin (2 * n))` splits orthogonally along `mkShape`. -/
theorem inner_mkShape {n : ℕ} (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪mkShape u₁ u₂, mkShape v₁ v₂⟫ = ⟪u₁, v₁⟫ + ⟪u₂, v₂⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [sum_fin_two_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mkShape_def]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mkShape_def]

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin (2 * n))` splits along `mkShape`. -/
theorem norm_sq_mkShape {n : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin n)) :
    ‖mkShape u₁ u₂‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkShape,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- `mkShape` as a continuous linear map from the product space. -/
noncomputable def mkShapeCLM {n : ℕ} :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ mkShape p.1 p.2
      map_add' := fun p q ↦ by
        apply WithLp.ofLp_injective 2
        ext i
        dsimp [mkShape_def]
        split_ifs <;> rfl
      map_smul' := fun c p ↦ by
        apply WithLp.ofLp_injective 2
        ext i
        dsimp [mkShape_def]
        split_ifs <;> rfl }
    (Real.sqrt 2) fun p ↦ by
      refine le_of_sq_le_sq ?_ (by positivity)
      change ‖mkShape p.1 p.2‖ ^ 2 ≤ (Real.sqrt 2 * ‖p‖) ^ 2
      rw [mul_pow, Real.sq_sqrt (by norm_num), norm_sq_mkShape]
      have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
      have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
      nlinarith [norm_nonneg p.1, norm_nonneg p.2]

@[simp]
lemma mkShapeCLM_apply {n : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin n)) :
    mkShapeCLM (s₁, s₂) = mkShape s₁ s₂ := rfl

/-- `shapeFst` as a continuous linear map. -/
noncomputable def shapeFstCLM {n : ℕ} :
    EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n ↦ coordCLM ⟨i.1, by omega⟩)

@[simp]
lemma shapeFstCLM_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeFstCLM x = shapeFst x := rfl

/-- `shapeSnd` as a continuous linear map. -/
noncomputable def shapeSndCLM {n : ℕ} :
    EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n ↦ coordCLM ⟨n + i.1, by omega⟩)

@[simp]
lemma shapeSndCLM_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeSndCLM x = shapeSnd x := rfl

/-- Product rule for `HasDerivAt` through `mkShape`. -/
theorem hasDerivAt_mkShape {n : ℕ} {s₁ s₂ s₁' s₂' : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (h₁ : HasDerivAt s₁ (s₁' t) t) (h₂ : HasDerivAt s₂ (s₂' t) t) :
    HasDerivAt (fun u ↦ mkShape (s₁ u) (s₂ u)) (mkShape (s₁' t) (s₂' t)) t := by
  have hinl : HasDerivAt (fun u ↦ (s₁ u, (0 : EuclideanSpace ℝ (Fin n)))) (s₁' t, 0) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.inl_apply] using
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivAt t h₁
  have hinr : HasDerivAt (fun u ↦ ((0 : EuclideanSpace ℝ (Fin n)), s₂ u)) (0, s₂' t) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.inr_apply] using
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivAt t h₂
  have hpair : HasDerivAt (fun u ↦ (s₁ u, s₂ u)) (s₁' t, s₂' t) t :=
    ((hinl.add hinr).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).congr_deriv
      (by simp)
  simpa only [Function.comp_def, mkShapeCLM_apply] using
    mkShapeCLM.hasFDerivAt.comp_hasDerivAt t hpair

/-- Full state $[\boldsymbol{x}^\top, \varphi]^\top \in \mathbb{R}^{2n+1}$ combining shape
vector $\boldsymbol{x}$ and phase $\varphi$. -/
noncomputable def mkState {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) (φ : ℝ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  WithLp.toLp 2 (fun i : Fin (2 * n + 1) ↦ if h : i.1 < 2 * n then x ⟨i.1, h⟩ else φ)

/-- Shape projection $\boldsymbol{x} \in \mathbb{R}^{2n}$ of a full state $z$. -/
noncomputable def stateShape {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 (fun i : Fin (2 * n) ↦ z ⟨i.1, by omega⟩)

/-- Phase projection $\varphi \in \mathbb{R}$ of a full state $z \in \mathbb{R}^{2n+1}$. -/
noncomputable def statePhase {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  z ⟨2 * n, by omega⟩

/-- Definitional equation for `mkState`. -/
lemma mkState_def {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) (φ : ℝ) :
    mkState x φ = WithLp.toLp 2 (fun i : Fin (2 * n + 1) ↦
      if h : i.1 < 2 * n then x ⟨i.1, h⟩ else φ) := rfl

/-- Definitional equation for `stateShape`. -/
lemma stateShape_def {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    stateShape z = WithLp.toLp 2 (fun i : Fin (2 * n) ↦ z ⟨i.1, by omega⟩) := rfl

/-- Definitional equation for `statePhase`. -/
lemma statePhase_def {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    statePhase z = z ⟨2 * n, by omega⟩ := rfl

@[simp]
lemma stateShape_mkState {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) (φ : ℝ) :
    stateShape (mkState x φ) = x := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [stateShape_def, mkState_def]

@[simp]
lemma statePhase_mkState {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) (φ : ℝ) :
    statePhase (mkState x φ) = φ := by
  simp [statePhase_def, mkState_def]

@[simp]
lemma mkState_stateShape_statePhase {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    mkState (stateShape z) (statePhase z) = z := by
  apply WithLp.ofLp_injective 2
  ext ⟨i, hi⟩
  by_cases h : i < 2 * n
  · simp [mkState_def, stateShape_def, h]
  · have heq : i = 2 * n := by omega
    subst heq
    simp [mkState_def, statePhase_def]

/-- Extensionality on `EuclideanSpace ℝ (Fin (2 * n + 1))` via `stateShape` and `statePhase`. -/
@[scoped ext]
theorem state_ext {n : ℕ} {z₁ z₂ : EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hx : stateShape z₁ = stateShape z₂) (hφ : statePhase z₁ = statePhase z₂) : z₁ = z₂ := by
  rw [← mkState_stateShape_statePhase z₁, ← mkState_stateShape_statePhase z₂, hx, hφ]

/-- Inner product on `EuclideanSpace ℝ (Fin (2 * n + 1))` splits orthogonally along `mkState`. -/
theorem inner_mkState {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin (2 * n))) (φ₁ φ₂ : ℝ) :
    ⟪mkState x₁ φ₁, mkState x₂ φ₂⟫ = ⟪x₁, x₂⟫ + φ₁ * φ₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mkState_def]
  · simp [mkState_def, mul_comm]

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin (2 * n + 1))` splits along `mkState`. -/
theorem norm_sq_mkState {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) (φ : ℝ) :
    ‖mkState x φ‖ ^ 2 = ‖x‖ ^ 2 + φ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkState, real_inner_self_eq_norm_sq, ← sq φ]

/-- `mkState` as a continuous linear map from `EuclideanSpace ℝ (Fin (2 * n)) × ℝ`. -/
noncomputable def mkStateCLM {n : ℕ} :
    (EuclideanSpace ℝ (Fin (2 * n)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ mkState p.1 p.2
      map_add' := fun p q ↦ by
        apply WithLp.ofLp_injective 2
        ext i
        dsimp [mkState_def]
        split_ifs <;> rfl
      map_smul' := fun c p ↦ by
        apply WithLp.ofLp_injective 2
        ext i
        dsimp [mkState_def]
        split_ifs <;> rfl }
    (Real.sqrt 2) fun p ↦ by
      refine le_of_sq_le_sq ?_ (by positivity)
      change ‖mkState p.1 p.2‖ ^ 2 ≤ (Real.sqrt 2 * ‖p‖) ^ 2
      rw [mul_pow, Real.sq_sqrt (by norm_num), norm_sq_mkState]
      have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
      have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
      rw [Real.norm_eq_abs] at h2
      rw [← sq_abs p.2]
      nlinarith [norm_nonneg p.1, abs_nonneg p.2]

@[simp]
lemma mkStateCLM_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) (φ : ℝ) :
    mkStateCLM (x, φ) = mkState x φ := rfl

/-- `stateShape` as a continuous linear map. -/
noncomputable def stateShapeCLM {n : ℕ} :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (2 * n) ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin (2 * n) ↦ coordCLM ⟨i.1, by omega⟩)

@[simp]
lemma stateShapeCLM_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    stateShapeCLM z = stateShape z := rfl

/-- `statePhase` as a continuous linear map. -/
noncomputable def statePhaseCLM {n : ℕ} :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] ℝ :=
  coordCLM ⟨2 * n, by omega⟩

@[simp]
lemma statePhaseCLM_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    statePhaseCLM z = statePhase z := rfl

/-- Product rule for `HasDerivAt` through `mkState`. -/
theorem hasDerivAt_mkState {n : ℕ} {x x' : ℝ → EuclideanSpace ℝ (Fin (2 * n))} {φ φ' : ℝ → ℝ}
    {t : ℝ} (hx : HasDerivAt x (x' t) t) (hφ : HasDerivAt φ (φ' t) t) :
    HasDerivAt (fun u ↦ mkState (x u) (φ u)) (mkState (x' t) (φ' t)) t := by
  have hinl : HasDerivAt (fun u ↦ (x u, (0 : ℝ))) (x' t, 0) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.inl_apply] using
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (2 * n)))
        ℝ).hasFDerivAt.comp_hasDerivAt t hx
  have hinr : HasDerivAt (fun u ↦ ((0 : EuclideanSpace ℝ (Fin (2 * n))), φ u)) (0, φ' t) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.inr_apply] using
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (2 * n)))
        ℝ).hasFDerivAt.comp_hasDerivAt t hφ
  have hpair : HasDerivAt (fun u ↦ (x u, φ u)) (x' t, φ' t) t :=
    ((hinl.add hinr).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).congr_deriv
      (by simp)
  simpa only [Function.comp_def, mkStateCLM_apply] using
    mkStateCLM.hasFDerivAt.comp_hasDerivAt t hpair

end Coordinates

section StabilityPredicates

/-- A function `f : ℝ → α` has smallest positive period `T` if `T > 0`, `f(t + T) = f(t)` for
all `t`, and every positive period `p` satisfies `T ≤ p`. -/
def IsSmallestPeriod {α : Type*} (f : ℝ → α) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic f T ∧ ∀ p : ℝ, 0 < p → Function.Periodic f p → T ≤ p

/-- Definitional unfolding of `IsSmallestPeriod`. -/
lemma isSmallestPeriod_def {α : Type*} (f : ℝ → α) (T : ℝ) :
    IsSmallestPeriod f T ↔
      0 < T ∧ Function.Periodic f T ∧ ∀ p : ℝ, 0 < p → Function.Periodic f p → T ≤ p :=
  Iff.rfl

/-- Distance from a point `x` to the closed trajectory curve `Set.range γ` in state space. -/
noncomputable def orbitDist {E : Type*} [PseudoMetricSpace E] (x : E) (γ : ℝ → E) : ℝ :=
  Metric.infDist x (Set.range γ)

/-- Definitional unfolding of `orbitDist`. -/
lemma orbitDist_def {E : Type*} [PseudoMetricSpace E] (x : E) (γ : ℝ → E) :
    orbitDist x γ = Metric.infDist x (Set.range γ) := rfl

/-- `orbitDist x γ` is always nonnegative. -/
theorem orbitDist_nonneg {E : Type*} [PseudoMetricSpace E] (x : E) (γ : ℝ → E) :
    0 ≤ orbitDist x γ :=
  Metric.infDist_nonneg

/-- `orbitDist x γ ≤ dist x (γ τ)` for every parameter `τ : ℝ`. -/
theorem orbitDist_le_dist {E : Type*} [PseudoMetricSpace E] (x : E) (γ : ℝ → E) (τ : ℝ) :
    orbitDist x γ ≤ dist x (γ τ) :=
  Metric.infDist_le_dist_of_mem ⟨τ, rfl⟩

private lemma exists_shift_mem_Ico {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ∃ τ ∈ Ico (0 : ℝ) T, ∃ k : ℤ, x + (k : ℝ) * T = τ := by
  let q : ℝ := x / T
  let k : ℤ := -⌊q⌋
  have hk : x + (k : ℝ) * T = (q - (⌊q⌋ : ℝ)) * T := by
    have hq : x = q * T := (div_mul_cancel₀ x hT.ne').symm
    calc x + (k : ℝ) * T = q * T + (-(⌊q⌋ : ℝ)) * T := by rw [hq, Int.cast_neg]
      _ = (q - (⌊q⌋ : ℝ)) * T := by ring
  refine ⟨x + (k : ℝ) * T, ⟨?_, ?_⟩, k, rfl⟩
  · rw [hk]
    exact mul_nonneg (sub_nonneg.mpr (Int.floor_le q)) hT.le
  · rw [hk]
    nlinarith [Int.lt_floor_add_one q]

/-- For a continuous `T`-periodic curve `γ` with `T > 0`, `orbitDist x γ` is attained at some
parameter `τ ∈ [0, T]`. -/
theorem exists_mem_Icc_orbitDist_eq_dist {E : Type*} [PseudoMetricSpace E] (x : E)
    {γ : ℝ → E} {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T) (hcont : Continuous γ) :
    ∃ τ ∈ Icc (0 : ℝ) T, orbitDist x γ = dist x (γ τ) := by
  have himg : Set.range γ = γ '' Icc (0 : ℝ) T := by
    ext y
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨τ, hτ, k, hk_eq⟩ := exists_shift_mem_Ico hT t
      have hshift : ∀ m : ℤ, γ (t + m * T) = γ t := fun m ↦ by
        induction m using Int.induction_on with
        | zero => simp
        | succ m ih =>
            push_cast
            rw [add_mul, one_mul, ← add_assoc]
            exact (hper _).trans ih
        | pred m ih =>
            have h1 := hper (t + ((-↑m - 1 : ℤ) : ℝ) * T)
            have heq : t + (((-↑m - 1 : ℤ) : ℝ)) * T + T = t + (((-↑m : ℤ) : ℝ)) * T := by
              push_cast; ring
            rw [heq] at h1
            exact h1.symm.trans ih
      exact ⟨τ, Ico_subset_Icc_self hτ, by rw [← hk_eq, hshift k]⟩
    · rintro ⟨τ, _, rfl⟩
      exact ⟨τ, rfl⟩
  have hcomp : IsCompact (Set.range γ) := by
    rw [himg]
    exact isCompact_Icc.image hcont
  obtain ⟨y, hy_mem, hy_dist⟩ := hcomp.exists_infDist_eq_dist ⟨γ 0, 0, rfl⟩ x
  rw [himg] at hy_mem
  obtain ⟨τ, hτ, rfl⟩ := hy_mem
  exact ⟨τ, hτ, hy_dist⟩

/-- Forward ODE solution predicate on `[t₀, ∞)` for an autonomous vector field `h : E → E`. -/
def IsForwardSolutionOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → E) (z : ℝ → E) (t₀ : ℝ) : Prop :=
  ContinuousOn z (Ici t₀) ∧ ∀ t ≥ t₀, HasDerivWithinAt z (h (z t)) (Ici t₀) t

/-- Definitional unfolding of `IsForwardSolutionOn`. -/
lemma isForwardSolutionOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → E) (z : ℝ → E) (t₀ : ℝ) :
    IsForwardSolutionOn h z t₀ ↔
      ContinuousOn z (Ici t₀) ∧ ∀ t ≥ t₀, HasDerivWithinAt z (h (z t)) (Ici t₀) t :=
  Iff.rfl

/-- Time-shifting a forward solution on `[t₀, ∞)` yields a forward solution on `[0, ∞)`. -/
theorem IsForwardSolutionOn.shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → E} {z : ℝ → E} {t₀ : ℝ} (hz : IsForwardSolutionOn h z t₀) :
    IsForwardSolutionOn h (fun s ↦ z (t₀ + s)) 0 := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · have hmaps : MapsTo (fun s : ℝ ↦ t₀ + s) (Ici 0) (Ici t₀) := fun s hs ↦ by
      simp only [mem_Ici] at hs ⊢; linarith
    exact hz.1.comp (continuous_const.add continuous_id).continuousOn hmaps
  · have hmaps : MapsTo (fun r : ℝ ↦ t₀ + r) (Ici 0) (Ici t₀) := fun r hr ↦ by
      simp only [mem_Ici] at hr ⊢; linarith
    have hf : HasDerivWithinAt (fun r : ℝ ↦ t₀ + r) (1 : ℝ) (Ici 0) s := by
      simpa using ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
    have hcomp := (hz.2 (t₀ + s) (by linarith)).scomp s hf hmaps
    simpa [Function.comp_def, one_smul] using hcomp

/-- Unshifting a forward solution on `[0, ∞)` yields a forward solution on `[t₀, ∞)`. -/
theorem IsForwardSolutionOn.unshift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → E} {w : ℝ → E} (hw : IsForwardSolutionOn h w 0) (t₀ : ℝ) :
    IsForwardSolutionOn h (fun t ↦ w (t - t₀)) t₀ := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hmaps : MapsTo (fun t : ℝ ↦ t - t₀) (Ici t₀) (Ici 0) := fun t ht ↦ by
      simp only [mem_Ici] at ht ⊢; linarith
    exact hw.1.comp (continuous_id.sub continuous_const).continuousOn hmaps
  · have hmaps : MapsTo (fun r : ℝ ↦ r - t₀) (Ici t₀) (Ici 0) := fun r hr ↦ by
      simp only [mem_Ici] at hr ⊢; linarith
    have hf : HasDerivWithinAt (fun r : ℝ ↦ r - t₀) (1 : ℝ) (Ici t₀) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt
    have hcomp := (hw.2 (t - t₀) (by linarith)).scomp t hf hmaps
    simpa [Function.comp_def, one_smul] using hcomp

/-- Trajectory stability (Lyapunov stability of `zStar`) for $\dot{z} = h(z)$. -/
def IsTrajStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → E) (zStar : ℝ → E) : Prop :=
  ∀ ε > 0, ∀ t₀ ≥ (0 : ℝ), ∃ δ > 0, ∀ z : ℝ → E,
    IsForwardSolutionOn h z t₀ → ‖z t₀ - zStar t₀‖ < δ → ∀ t ≥ t₀, ‖z t - zStar t‖ < ε

/-- Definitional unfolding of `IsTrajStable`. -/
lemma isTrajStable_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → E) (zStar : ℝ → E) :
    IsTrajStable h zStar ↔
      ∀ ε > 0, ∀ t₀ ≥ (0 : ℝ), ∃ δ > 0, ∀ z : ℝ → E,
        IsForwardSolutionOn h z t₀ → ‖z t₀ - zStar t₀‖ < δ → ∀ t ≥ t₀, ‖z t - zStar t‖ < ε :=
  Iff.rfl

/-- Local asymptotic trajectory stability of `zStar` for $\dot{z} = h(z)$. -/
def IsTrajAS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → E) (zStar : ℝ → E) : Prop :=
  IsTrajStable h zStar ∧ ∀ t₀ ≥ (0 : ℝ), ∃ η > 0, ∀ z : ℝ → E,
    IsForwardSolutionOn h z t₀ → ‖z t₀ - zStar t₀‖ < η →
      Tendsto (fun t ↦ ‖z t - zStar t‖) atTop (𝓝 0)

/-- Definitional unfolding of `IsTrajAS`. -/
lemma isTrajAS_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → E) (zStar : ℝ → E) :
    IsTrajAS h zStar ↔
      IsTrajStable h zStar ∧ ∀ t₀ ≥ (0 : ℝ), ∃ η > 0, ∀ z : ℝ → E,
        IsForwardSolutionOn h z t₀ → ‖z t₀ - zStar t₀‖ < η →
          Tendsto (fun t ↦ ‖z t - zStar t‖) atTop (𝓝 0) :=
  Iff.rfl

/-- Global asymptotic trajectory stability of `zStar` for $\dot{z} = h(z)$. -/
def IsGloballyTrajAS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → E) (zStar : ℝ → E) : Prop :=
  IsTrajStable h zStar ∧ ∀ t₀ ≥ (0 : ℝ), ∀ z : ℝ → E,
    IsForwardSolutionOn h z t₀ → Tendsto (fun t ↦ ‖z t - zStar t‖) atTop (𝓝 0)

/-- Definitional unfolding of `IsGloballyTrajAS`. -/
lemma isGloballyTrajAS_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → E) (zStar : ℝ → E) :
    IsGloballyTrajAS h zStar ↔
      IsTrajStable h zStar ∧ ∀ t₀ ≥ (0 : ℝ), ∀ z : ℝ → E,
        IsForwardSolutionOn h z t₀ → Tendsto (fun t ↦ ‖z t - zStar t‖) atTop (𝓝 0) :=
  Iff.rfl

/-- Orbital stability of `Set.range γ` under projection `π` for $\dot{z} = h(z)$. -/
def IsOrbitallyStable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace F] (h : E → E) (π : E → F) (γ : ℝ → F) : Prop :=
  ∀ ε > 0, ∀ t₀ ≥ (0 : ℝ), ∃ δ > 0, ∀ z : ℝ → E,
    IsForwardSolutionOn h z t₀ → orbitDist (π (z t₀)) γ < δ →
      ∀ t ≥ t₀, orbitDist (π (z t)) γ < ε

/-- Definitional unfolding of `IsOrbitallyStable`. -/
lemma isOrbitallyStable_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace F] (h : E → E) (π : E → F) (γ : ℝ → F) :
    IsOrbitallyStable h π γ ↔
      ∀ ε > 0, ∀ t₀ ≥ (0 : ℝ), ∃ δ > 0, ∀ z : ℝ → E,
        IsForwardSolutionOn h z t₀ → orbitDist (π (z t₀)) γ < δ →
          ∀ t ≥ t₀, orbitDist (π (z t)) γ < ε :=
  Iff.rfl

/-- Local asymptotic orbital stability (AOS / stable limit cycle) of `Set.range γ` under `π`. -/
def IsAOS {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace F] (h : E → E) (π : E → F) (γ : ℝ → F) : Prop :=
  IsOrbitallyStable h π γ ∧ ∀ t₀ ≥ (0 : ℝ), ∃ η > 0, ∀ z : ℝ → E,
    IsForwardSolutionOn h z t₀ → orbitDist (π (z t₀)) γ < η →
      Tendsto (fun t ↦ orbitDist (π (z t)) γ) atTop (𝓝 0)

/-- Definitional unfolding of `IsAOS`. -/
lemma isAOS_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace F] (h : E → E) (π : E → F) (γ : ℝ → F) :
    IsAOS h π γ ↔
      IsOrbitallyStable h π γ ∧ ∀ t₀ ≥ (0 : ℝ), ∃ η > 0, ∀ z : ℝ → E,
        IsForwardSolutionOn h z t₀ → orbitDist (π (z t₀)) γ < η →
          Tendsto (fun t ↦ orbitDist (π (z t)) γ) atTop (𝓝 0) :=
  Iff.rfl

/-- Global asymptotic orbital stability (globally AOS) of `Set.range γ` under `π`. -/
def IsGloballyAOS {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace F] (h : E → E) (π : E → F) (γ : ℝ → F) : Prop :=
  IsOrbitallyStable h π γ ∧ ∀ t₀ ≥ (0 : ℝ), ∀ z : ℝ → E,
    IsForwardSolutionOn h z t₀ → Tendsto (fun t ↦ orbitDist (π (z t)) γ) atTop (𝓝 0)

/-- Definitional unfolding of `IsGloballyAOS`. -/
lemma isGloballyAOS_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace F] (h : E → E) (π : E → F) (γ : ℝ → F) :
    IsGloballyAOS h π γ ↔
      IsOrbitallyStable h π γ ∧ ∀ t₀ ≥ (0 : ℝ), ∀ z : ℝ → E,
        IsForwardSolutionOn h z t₀ → Tendsto (fun t ↦ orbitDist (π (z t)) γ) atTop (𝓝 0) :=
  Iff.rfl

end StabilityPredicates

section GlobalWellPosedness

/-- Radial projection onto the closed ball `Metric.closedBall 0 R` in a real inner product space. -/
noncomputable def radialClamp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

/-- Definitional unfolding of `radialClamp`. -/
lemma radialClamp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (x : E) :
    radialClamp R x = if ‖x‖ ≤ R then x else (R / ‖x‖) • x := rfl

lemma radialClamp_eq_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : radialClamp R x = x := by
  rw [radialClamp_def]
  split_ifs
  rfl

lemma norm_radialClamp_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialClamp R x‖ ≤ R := by
  rw [radialClamp_def]
  split_ifs with hx
  · exact hx
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hxpos.le), div_mul_cancel₀ R hxpos.ne']

private lemma norm_radialClamp_sub_le_of_le_of_gt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {x y : E} (hx : ‖x‖ ≤ R) (hy : R < ‖y‖) :
    ‖x - (R / ‖y‖) • y‖ ≤ ‖x - y‖ := by
  have hypos : 0 < ‖y‖ := lt_of_le_of_lt hR hy
  let y' : E := (R / ‖y‖) • y
  have hy'_norm : ‖y'‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hypos.le), div_mul_cancel₀ R hypos.ne']
  have hdiff : y - y' = (1 - R / ‖y‖) • y := by
    dsimp [y']
    rw [sub_smul, one_smul]
  have hinner : ⟪x - y', y - y'⟫ ≤ 0 := by
    rw [hdiff, real_inner_smul_right]
    have hcoeff : 0 ≤ 1 - R / ‖y‖ := sub_nonneg.mpr ((div_le_one hypos).mpr hy.le)
    have hxy' : ⟪x - y', y⟫ ≤ 0 := by
      rw [inner_sub_left]
      have h1 : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      have h2 : ⟪y', y⟫ = R * ‖y‖ := by
        dsimp [y']
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
        field_simp [hypos.ne']
      nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff hxy'
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hsub : x - y = (x - y') - (y - y') := by abel
  have hsq : ‖x - y‖ ^ 2 = ‖x - y'‖ ^ 2 - 2 * ⟪x - y', y - y'⟫ + ‖y - y'‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real]
  nlinarith [sq_nonneg ‖y - y'‖]

/-- Radial projection onto `Metric.closedBall 0 R` (`0 ≤ R`) is `1`-Lipschitz. -/
theorem lipschitzWith_radialClamp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (radialClamp (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, radialClamp_def, radialClamp_def]
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
  · simp only [hx, hy, ↓reduceIte, le_rfl]
  · simp only [hx, hy, ↓reduceIte]
    exact norm_radialClamp_sub_le_of_le_of_gt hR hx (lt_of_not_ge hy)
  · simp only [hx, hy, ↓reduceIte]
    rw [norm_sub_rev, norm_sub_rev x y]
    exact norm_radialClamp_sub_le_of_le_of_gt hR hy (lt_of_not_ge hx)
  · simp only [hx, hy, ↓reduceIte]
    have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge hx)
    have hypos : 0 < ‖y‖ := lt_of_le_of_lt hR (lt_of_not_ge hy)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg hR hxpos.le),
      Real.norm_of_nonneg (div_nonneg hR hypos.le),
      div_mul_cancel₀ R hxpos.ne', div_mul_cancel₀ R hypos.ne']
    have hinner : ⟪(R / ‖x‖) • x, (R / ‖y‖) • y⟫ = (R * R / (‖x‖ * ‖y‖)) * ⟪x, y⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hinner]
    have hcs : 0 ≤ ‖x‖ * ‖y‖ - ⟪x, y⟫ := sub_nonneg.mpr (real_inner_le_norm x y)
    have hcoeff : R * R / (‖x‖ * ‖y‖) ≤ 1 :=
      (div_le_one (mul_pos hxpos hypos)).mpr
        (mul_le_mul (lt_of_not_ge hx).le (lt_of_not_ge hy).le hR hxpos.le)
    have h1 : 2 * (R * R / (‖x‖ * ‖y‖)) * (‖x‖ * ‖y‖ - ⟪x, y⟫) ≤
        2 * 1 * (‖x‖ * ‖y‖ - ⟪x, y⟫) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff (by norm_num)) hcs
    have hident1 : R ^ 2 - 2 * (R * R / (‖x‖ * ‖y‖) * ⟪x, y⟫) + R ^ 2 =
        2 * (R * R / (‖x‖ * ‖y‖)) * (‖x‖ * ‖y‖ - ⟪x, y⟫) := by
      field_simp [hxpos.ne', hypos.ne']
      ring
    have hident2 : ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 =
        (‖x‖ - ‖y‖) ^ 2 + 2 * 1 * (‖x‖ * ‖y‖ - ⟪x, y⟫) := by
      ring
    rw [hident1, hident2]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma lipschitzWith_cylinder_clamp {n : ℕ}
    {h : EuclideanSpace ℝ (Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hh : ContDiff ℝ 1 h) {T : ℝ} (hT : 0 < T)
    (hper : ∀ z, h (mkState (stateShape z) (statePhase z + T)) = h z)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, ∀ z₁ z₂ : EuclideanSpace ℝ (Fin (2 * n + 1)),
      dist (h (mkState (radialClamp R (stateShape z₁)) (statePhase z₁)))
        (h (mkState (radialClamp R (stateShape z₂)) (statePhase z₂))) ≤ L * dist z₁ z₂ := by
  let K : Set (EuclideanSpace ℝ (Fin (2 * n + 1))) :=
    {z | ‖stateShape z‖ ≤ R ∧ statePhase z ∈ Icc (-T) (2 * T)}
  have hK_eq : K = (stateShapeCLM ⁻¹' Metric.closedBall 0 R) ∩
      (statePhaseCLM ⁻¹' Icc (-T) (2 * T)) := by
    ext z
    simp [K, Metric.mem_closedBall, dist_zero_right]
  have hK_closed : IsClosed K := by
    rw [hK_eq]
    exact (Metric.isClosed_closedBall.preimage stateShapeCLM.continuous).inter
      (isClosed_Icc.preimage statePhaseCLM.continuous)
  have hK_bdd : Bornology.IsBounded K := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨R + 2 * T, fun z hz ↦ ?_⟩
    rw [← mkState_stateShape_statePhase z]
    have h1 : ‖mkState (stateShape z) (statePhase z)‖ ≤ ‖stateShape z‖ + |statePhase z| := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [norm_sq_mkState, ← sq_abs (statePhase z)]
      nlinarith [norm_nonneg (stateShape z), abs_nonneg (statePhase z)]
    have h2 : |statePhase z| ≤ 2 * T := abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2⟩
    linarith [hz.1]
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_conv : Convex ℝ K := by
    rw [hK_eq]
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) R).linear_preimage
      stateShapeCLM.toLinearMap |>.inter
      ((convex_Icc (-T) (2 * T)).linear_preimage statePhaseCLM.toLinearMap)
  obtain ⟨L₁, hL₁⟩ := hh.contDiffOn.exists_lipschitzOnWith one_ne_zero hK_conv hK_compact
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hh.continuous.continuousOn
  have hMnn : 0 ≤ M := by
    have h0K : mkState 0 0 ∈ K := ⟨by simp [hR], by simp [hT.le]⟩
    exact (norm_nonneg _).trans (hM _ h0K)
  let L₂ : ℝ≥0 := ⟨2 * M / T, by positivity⟩
  refine ⟨max L₁ L₂, fun z₁ z₂ ↦ ?_⟩
  let u₁ : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    mkState (radialClamp R (stateShape z₁)) (statePhase z₁)
  let u₂ : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    mkState (radialClamp R (stateShape z₂)) (statePhase z₂)
  have hshift : ∀ (z : EuclideanSpace ℝ (Fin (2 * n + 1))) (k : ℤ),
      h (mkState (stateShape z) (statePhase z + k * T)) = h z := by
    intro z k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
        push_cast
        rw [add_mul, one_mul, ← add_assoc]
        have h1 := hper (mkState (stateShape z) (statePhase z + (k : ℝ) * T))
        simpa [stateShape_mkState, statePhase_mkState] using h1.trans ih
    | pred k ih =>
        have h1 := hper (mkState (stateShape z) (statePhase z + ((-↑k - 1 : ℤ) : ℝ) * T))
        rw [stateShape_mkState, statePhase_mkState] at h1
        have heq : statePhase z + (((-↑k - 1 : ℤ) : ℝ)) * T + T =
            statePhase z + (((-↑k : ℤ) : ℝ)) * T := by
          push_cast; ring
        rw [heq] at h1
        exact h1.symm.trans ih
  have hu_dist : dist u₁ u₂ ≤ dist z₁ z₂ := by
    rw [dist_eq_norm, dist_eq_norm, ← mkState_stateShape_statePhase z₁,
      ← mkState_stateShape_statePhase z₂]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have hsub₁ : mkState (radialClamp R (stateShape z₁)) (statePhase z₁) -
        mkState (radialClamp R (stateShape z₂)) (statePhase z₂) =
        mkState (radialClamp R (stateShape z₁) - radialClamp R (stateShape z₂))
          (statePhase z₁ - statePhase z₂) := by
      apply WithLp.ofLp_injective 2
      ext ⟨i, hi⟩
      dsimp [mkState_def]
      split_ifs <;> rfl
    have hsub₂ : mkState (stateShape z₁) (statePhase z₁) -
        mkState (stateShape z₂) (statePhase z₂) =
        mkState (stateShape z₁ - stateShape z₂) (statePhase z₁ - statePhase z₂) := by
      apply WithLp.ofLp_injective 2
      ext ⟨i, hi⟩
      dsimp [mkState_def]
      split_ifs <;> rfl
    rw [hsub₁, hsub₂, norm_sq_mkState, norm_sq_mkState]
    have hc := (lipschitzWith_radialClamp hR).dist_le_mul (stateShape z₁) (stateShape z₂)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hc
    have hc2 : ‖radialClamp R (stateShape z₁) - radialClamp R (stateShape z₂)‖ ^ 2 ≤
        ‖stateShape z₁ - stateShape z₂‖ ^ 2 := by
      nlinarith [norm_nonneg (radialClamp R (stateShape z₁) - radialClamp R (stateShape z₂)),
        norm_nonneg (stateShape z₁ - stateShape z₂)]
    linarith
  rcases le_total |statePhase z₁ - statePhase z₂| T with hgap | hgap
  · obtain ⟨τ₁, hτ₁, k, hk_eq⟩ := exists_shift_mem_Ico hT (statePhase z₁)
    let w₁ := mkState (stateShape u₁) (statePhase u₁ + (k : ℝ) * T)
    let w₂ := mkState (stateShape u₂) (statePhase u₂ + (k : ℝ) * T)
    have hw₁K : w₁ ∈ K := by
      refine ⟨by simpa [w₁, u₁] using norm_radialClamp_le hR (stateShape z₁), ?_⟩
      have hph : statePhase w₁ = τ₁ := by
        simpa [w₁, statePhase_mkState, u₁] using hk_eq
      rw [hph]
      exact ⟨by linarith [hτ₁.1], by linarith [hτ₁.2]⟩
    have hw₂K : w₂ ∈ K := by
      refine ⟨by simpa [w₂, u₂] using norm_radialClamp_le hR (stateShape z₂), ?_⟩
      have hph1 : statePhase w₁ = τ₁ := by
        simpa [w₁, statePhase_mkState, u₁] using hk_eq
      have hdiff : statePhase w₂ - statePhase w₁ = statePhase z₂ - statePhase z₁ := by
        simp [w₁, w₂, u₁, u₂]
      have habs : |statePhase z₂ - statePhase z₁| ≤ T := by rwa [abs_sub_comm]
      exact ⟨by linarith [(abs_le.mp habs).1, hτ₁.1], by linarith [(abs_le.mp habs).2, hτ₁.2]⟩
    have hw_dist : dist w₁ w₂ = dist u₁ u₂ := by
      rw [dist_eq_norm, dist_eq_norm, ← mkState_stateShape_statePhase u₁,
        ← mkState_stateShape_statePhase u₂]
      congr 1
      apply WithLp.ofLp_injective 2
      ext ⟨i, hi⟩
      dsimp [w₁, w₂, mkState_def]
      split_ifs <;> ring
    have h1 := hL₁.dist_le_mul (x := w₁) (y := w₂) hw₁K hw₂K
    rw [hshift u₁ k, hshift u₂ k, hw_dist] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hu_dist L₁.2) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · have hb_each : ∀ u : EuclideanSpace ℝ (Fin (2 * n + 1)),
        ‖stateShape u‖ ≤ R → ‖h u‖ ≤ M := fun u hu ↦ by
      obtain ⟨τ, hτ, k, hk_eq⟩ := exists_shift_mem_Ico hT (statePhase u)
      let w := mkState (stateShape u) (statePhase u + (k : ℝ) * T)
      have hwK : w ∈ K := ⟨by simpa [w] using hu, by
        have hph : statePhase w = τ := by
          simpa [w, statePhase_mkState] using hk_eq
        rw [hph]
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
      simpa [w, hshift u k] using hM w hwK
    have hu₁M : ‖h u₁‖ ≤ M := hb_each u₁ (by simpa [u₁] using norm_radialClamp_le hR _)
    have hu₂M : ‖h u₂‖ ≤ M := hb_each u₂ (by simpa [u₂] using norm_radialClamp_le hR _)
    have hphase_le : |statePhase z₁ - statePhase z₂| ≤ dist z₁ z₂ := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (z₁ - z₂) ⟨2 * n, by omega⟩
    calc dist (h u₁) (h u₂) = ‖h u₁ - h u₂‖ := dist_eq_norm _ _
      _ ≤ ‖h u₁‖ + ‖h u₂‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith
      _ = (2 * M / T) * T := by field_simp [hT.ne']
      _ ≤ (2 * M / T) * |statePhase z₁ - statePhase z₂| :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
      _ ≤ (2 * M / T) * dist z₁ z₂ :=
          mul_le_mul_of_nonneg_left hphase_le (by positivity)
      _ ≤ (max L₁ L₂ : ℝ) * dist z₁ z₂ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- Global forward ODE existence on `[t₀, ∞)` for a `C¹`, phase-periodic vector field admitting a
dissipative Lyapunov barrier function whose sublevel sets have uniformly bounded shape state. -/
theorem exists_forward_solution_of_barrier {n : ℕ}
    {h : EuclideanSpace ℝ (Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hh : ContDiff ℝ 1 h) {T : ℝ} (hT : 0 < T)
    (hper : ∀ z, h (mkState (stateShape z) (statePhase z + T)) = h z)
    {V V' : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℝ}
    (hV_cont : Continuous V)
    (hV_deriv : ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)), ∀ t,
      HasDerivAt z (h (z t)) t → HasDerivAt (V ∘ z) (V' (z t)) t)
    (hV_nonpos : ∀ z, V' z ≤ 0)
    (hV_coercive : ∀ C : ℝ, ∃ R : ℝ, ∀ z, V z ≤ C → ‖stateShape z‖ ≤ R)
    (t₀ : ℝ) (z₀ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
      z t₀ = z₀ ∧ ∀ t ≥ t₀, HasDerivAt z (h (z t)) t := by
  obtain ⟨R₀, hR₀⟩ := hV_coercive (V z₀)
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hR₀_lt : R₀ < R := by linarith [le_max_left R₀ 0]
  obtain ⟨L, hL⟩ := lipschitzWith_cylinder_clamp hh hT hper hR_pos.le
  let hClamp : EuclideanSpace ℝ (Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    fun z ↦ h (mkState (radialClamp R (stateShape z)) (statePhase z))
  have hhClamp : LipschitzWith L hClamp := LipschitzWith.of_dist_le_mul hL
  let φ : Flow ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) := TauCeti.flowOfLipschitz hClamp hhClamp
  let z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)) := fun t ↦ φ (t - t₀) z₀
  have hz_cont : Continuous z :=
    φ.continuous (continuous_id.sub continuous_const) continuous_const
  have hz_init : z t₀ = z₀ := by dsimp [z, φ]; simp
  have hz_deriv : ∀ t, HasDerivAt z (hClamp (z t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ φ s z₀) (hClamp (φ (t - t₀) z₀)) (t - t₀) :=
      TauCeti.hasDerivAt_flowOfLipschitz hhClamp z₀ (t - t₀)
    have h2 : HasDerivAt (fun s : ℝ ↦ s - t₀) (1 : ℝ) t := (hasDerivAt_id t).sub_const t₀
    exact (h1.scomp t h2).congr_deriv (one_smul ℝ _)
  have hnorm_lt : ∀ t ≥ t₀, ‖stateShape (z t)‖ < R := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁, hge⟩ := hnot
    let g : ℝ → ℝ := fun t ↦ ‖stateShape (z t)‖ - R
    have hg_cont : ContinuousOn g (Icc t₀ t₁) :=
      ((stateShapeCLM.continuous.comp hz_cont).norm.sub continuous_const).continuousOn
    have hg_t₀ : g t₀ < 0 := by
      dsimp [g]
      rw [hz_init]
      linarith [hR₀ z₀ le_rfl]
    have hg_t₁ : 0 ≤ g t₁ := by dsimp [g]; linarith
    let S : Set ℝ := {s ∈ Icc t₀ t₁ | 0 ≤ g s}
    have hS_closed : IsClosed S := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar : ℝ := sInf S
    have hmem : tstar ∈ S :=
      hS_closed.csInf_mem ⟨t₁, ⟨ht₁, le_rfl⟩, hg_t₁⟩ ⟨t₀, fun _ hs ↦ hs.1.1⟩
    have hlt_star : t₀ < tstar := lt_of_le_of_ne hmem.1.1 (fun heq ↦ by linarith [heq ▸ hmem.2])
    have hle_on : ∀ s ∈ Icc t₀ tstar, ‖stateShape (z s)‖ ≤ R := fun s hs ↦ by
      rcases hs.2.eq_or_lt with rfl | hlt
      · have hcont : ContinuousWithinAt g (Ico t₀ tstar) tstar :=
          (hg_cont tstar hmem.1).mono (fun r hr ↦ ⟨hr.1, hr.2.le.trans hmem.1.2⟩)
        have hne : (𝓝[Ico t₀ tstar] tstar).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT hlt_star]; infer_instance
        have hle0 : g tstar ≤ 0 := by
          refine le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
          by_contra hpos
          exact (not_le_of_gt hr.2) (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩
            ⟨⟨hr.1, hr.2.le.trans hmem.1.2⟩, (lt_of_not_ge hpos).le⟩)
        dsimp [g] at hle0; linarith
      · by_contra hgt
        exact (not_le_of_gt hlt) (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩
          ⟨⟨hs.1, hs.2.trans hmem.1.2⟩, by dsimp [g]; linarith [not_le.mp hgt]⟩)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (stateShapeCLM.continuous.continuousAt.comp (hz_deriv t₀).continuousAt) (R - R₀) (by linarith)
    have hle_ext : ∀ r ∈ Ioo (t₀ - δ) tstar, ‖stateShape (z r)‖ ≤ R := fun r hr ↦ by
      rcases le_total t₀ r with hr0 | hr0
      · exact hle_on r ⟨hr0, hr.2.le⟩
      · have hdist : dist r t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr0)]
          linarith [hr.1]
        have hzr : dist (stateShape (z r)) (stateShape (z t₀)) < R - R₀ := hδ hdist
        rw [dist_eq_norm, hz_init] at hzr
        have htri : ‖stateShape (z r)‖ ≤ ‖stateShape (z r) - stateShape z₀‖ + ‖stateShape z₀‖ := by
          calc ‖stateShape (z r)‖
              = ‖(stateShape (z r) - stateShape z₀) + stateShape z₀‖ := by abel_nf
            _ ≤ ‖stateShape (z r) - stateShape z₀‖ + ‖stateShape z₀‖ := norm_add_le _ _
        linarith [hR₀ z₀ le_rfl]
    have hV_deriv_on : ∀ s ∈ Ico t₀ tstar, HasDerivWithinAt (V ∘ z) (V' (z s)) (Ici s) s := by
      intro s hs
      have hcz : HasDerivAt z (h (z s)) s := by
        refine (hz_deriv s).congr_deriv ?_
        dsimp [hClamp]
        rw [radialClamp_eq_self (hle_ext s ⟨by linarith [hs.1], hs.2⟩),
          mkState_stateShape_statePhase]
      exact (hV_deriv z s hcz).hasDerivWithinAt
    have hV_cont_on : ContinuousOn (V ∘ z) (Icc t₀ tstar) :=
      (hV_cont.comp hz_cont).continuousOn
    have hV_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      hV_cont_on hV_deriv_on (fun s _ ↦ by simpa using hV_nonpos (z s))
      ⟨hlt_star.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, Function.comp_apply, hz_init] at hV_le
    have hstar_le : ‖stateShape (z tstar)‖ ≤ R₀ := hR₀ (z tstar) hV_le
    have hstar_ge : R ≤ ‖stateShape (z tstar)‖ := by
      have := hmem.2
      dsimp [g] at this
      linarith
    linarith
  exact ⟨z, hz_init, fun t ht ↦ by
    have hcz : hClamp (z t) = h (z t) := by
      dsimp [hClamp]
      rw [radialClamp_eq_self (hnorm_lt t ht).le, mkState_stateShape_statePhase]
    simpa [hcz] using hz_deriv t⟩

/-- Forward ODE uniqueness on `[t₀, ∞)` for any `C¹` vector field on `EuclideanSpace ℝ (Fin m)`. -/
theorem eqOn_Ici_of_isForwardSolution_of_barrier {m : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hh : ContDiff ℝ 1 h)
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ : ℝ}
    (hz₁ : IsForwardSolutionOn h z₁ t₀) (hz₂ : IsForwardSolutionOn h z₂ t₀)
    (hinit : z₁ t₀ = z₂ t₀) :
    Set.EqOn z₁ z₂ (Ici t₀) := by
  intro t ht
  rw [mem_Ici] at ht
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image_of_continuousOn
    (hz₁.1.mono Icc_subset_Ici_self)).exists_bound_of_continuousOn continuousOn_id
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn
    (hz₂.1.mono Icc_subset_Ici_self)).exists_bound_of_continuousOn continuousOn_id
  let R : ℝ := max (max M₁ M₂) 0 + 1
  have hR : 0 < R := by positivity
  have hK_conv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R) :=
    convex_closedBall 0 R
  obtain ⟨L, hL⟩ := hh.contDiffOn.exists_lipschitzOnWith one_ne_zero hK_conv
    (isCompact_closedBall 0 R)
  let hClamp : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ h (radialClamp R z)
  have hhClamp : LipschitzWith L hClamp := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hx : radialClamp R x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R :=
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using norm_radialClamp_le hR.le x)
    have hy : radialClamp R y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R :=
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using norm_radialClamp_le hR.le y)
    have h1 : dist (h (radialClamp R x)) (h (radialClamp R y)) ≤
        L * dist (radialClamp R x) (radialClamp R y) := hL.dist_le_mul _ hx _ hy
    have h2 : dist (radialClamp R x) (radialClamp R y) ≤ dist x y := by
      simpa using (lipschitzWith_radialClamp hR.le).dist_le_mul x y
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L.2)
  let w₁ : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ z₁ (t₀ + s)
  let w₂ : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ z₂ (t₀ + s)
  have hw₁_shift := hz₁.shift
  have hw₂_shift := hz₂.shift
  have hw₁_curve : IsIntegralCurveOn w₁ (fun _ y ↦ hClamp y) (Icc 0 (t - t₀)) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hts : t₀ + s ∈ Icc t₀ t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hnorm : ‖w₁ s‖ ≤ R := by
      have := hM₁ (z₁ (t₀ + s)) ⟨t₀ + s, hts, rfl⟩
      simp only [id_eq] at this
      exact this.trans ((le_max_left M₁ M₂).trans ((le_max_left _ 0).trans (by linarith)))
    have hclamp_eq : hClamp (w₁ s) = h (w₁ s) := by
      dsimp [hClamp]
      rw [radialClamp_eq_self hnorm]
    change HasDerivWithinAt w₁ (hClamp (w₁ s)) (Icc 0 (t - t₀)) s
    rw [hclamp_eq]
    exact (hw₁_shift.2 s hs0).mono Icc_subset_Ici_self
  have hw₂_curve : IsIntegralCurveOn w₂ (fun _ y ↦ hClamp y) (Icc 0 (t - t₀)) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hts : t₀ + s ∈ Icc t₀ t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hnorm : ‖w₂ s‖ ≤ R := by
      have := hM₂ (z₂ (t₀ + s)) ⟨t₀ + s, hts, rfl⟩
      simp only [id_eq] at this
      exact this.trans ((le_max_right M₁ M₂).trans ((le_max_left _ 0).trans (by linarith)))
    have hclamp_eq : hClamp (w₂ s) = h (w₂ s) := by
      dsimp [hClamp]
      rw [radialClamp_eq_self hnorm]
    change HasDerivWithinAt w₂ (hClamp (w₂ s)) (Icc 0 (t - t₀)) s
    rw [hclamp_eq]
    exact (hw₂_shift.2 s hs0).mono Icc_subset_Ici_self
  have huicc : uIcc 0 (t - t₀) ⊆ Icc 0 (t - t₀) := by
    rw [uIcc_of_le (sub_nonneg.mpr ht)]
  have heq₁ := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hhClamp hw₁_curve huicc
  have heq₂ := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hhClamp hw₂_curve huicc
  have hw_init : w₁ 0 = w₂ 0 := by simpa [w₁, w₂] using hinit
  have hw_eq : w₁ (t - t₀) = w₂ (t - t₀) := by rw [heq₁, heq₂, hw_init]
  simpa [w₁, w₂] using hw_eq

/-- A function on `[0, ∞)` whose derivative has uniformly bounded norm is uniformly continuous
on `[0, ∞)`. -/
theorem uniformContinuousOn_of_norm_hasDerivAt_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u u' : ℝ → E} {M : ℝ}
    (hu_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt u (u' t) t)
    (hu'_bd : ∀ t ≥ (0 : ℝ), ‖u' t‖ ≤ M) :
    UniformContinuousOn u (Ici (0 : ℝ)) := by
  have hM : 0 ≤ max M 0 := le_max_right M 0
  have hLip : LipschitzOnWith (⟨max M 0, hM⟩ : ℝ≥0) u (Ici (0 : ℝ)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, Real.dist_eq]
    exact (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hu_deriv t ht).hasDerivWithinAt)
      (fun t ht ↦ (hu'_bd t ht).trans (le_max_left M 0)) hy hx
  exact hLip.uniformContinuousOn

/-- If `g : ℝ → E` tends to `0` at `+∞` and has derivative `η t + u t` on `[0, ∞)` where
`η t → 0` at `+∞` and `u` is uniformly continuous on `[0, ∞)`, then `u t → 0` at `+∞`. -/
theorem tendsto_zero_of_hasDerivAt_add_of_uniformContinuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g η u : ℝ → E}
    (hg_lim : Tendsto g atTop (𝓝 0))
    (hg_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt g (η t + u t) t)
    (hη_cont : ContinuousOn η (Ici (0 : ℝ)))
    (hη_lim : Tendsto η atTop (𝓝 0))
    (hu_uc : UniformContinuousOn u (Ici (0 : ℝ))) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp hu_uc (ε / 3) (by positivity)
  let h : ℝ := δ / 2
  have hh_pos : 0 < h := half_pos hδ_pos
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hg_lim (ε * h / 6) (by positivity)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hη_lim (ε / 3) (by positivity)
  refine ⟨max (max T₁ T₂) 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right _ 0).trans ht
  have htT₁ : T₁ ≤ t := ((le_max_left T₁ T₂).trans (le_max_left _ 0)).trans ht
  have htT₂ : T₂ ≤ t := ((le_max_right T₁ T₂).trans (le_max_left _ 0)).trans ht
  have hsub : Icc t (t + h) ⊆ Ici (0 : ℝ) := fun s hs ↦ ht0.trans hs.1
  have hη_int : IntervalIntegrable η volume t (t + h) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (hη_cont.mono hsub).integrableOn_Icc
  have hu_int : IntervalIntegrable u volume t (t + h) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (hu_uc.continuousOn.mono hsub).integrableOn_Icc
  have hftc : ∫ s in t..(t + h), (η s + u s) = g (t + h) - g t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hg_deriv s (ht0.trans ((uIcc_of_le (by linarith)).subset hs).1))
      (hη_int.add hu_int)
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ u t) volume t (t + h) :=
    intervalIntegrable_const
  have hident : h • u t = (g (t + h) - g t) - (∫ s in t..(t + h), η s) -
      ∫ s in t..(t + h), (u s - u t) := by
    rw [← hftc, intervalIntegral.integral_add hη_int hu_int,
      intervalIntegral.integral_sub hu_int hconst_int, intervalIntegral.integral_const,
      add_sub_cancel_left]
    abel_nf
  have hg_bd : ‖g (t + h) - g t‖ < ε * h / 3 := by
    have h1 := hT₁ (t + h) (by linarith)
    have h2 := hT₁ t htT₁
    rw [dist_zero_right] at h1 h2
    calc ‖g (t + h) - g t‖ ≤ ‖g (t + h)‖ + ‖g t‖ := norm_sub_le _ _
      _ < ε * h / 6 + ε * h / 6 := add_lt_add h1 h2
      _ = ε * h / 3 := by ring
  have hlen : |t + h - t| = h := by rw [show t + h - t = h by ring, abs_of_pos hh_pos]
  have hη_bd : ‖∫ s in t..(t + h), η s‖ ≤ (ε / 3) * h := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 3) fun s hs ↦ ?_).trans_eq
      (by rw [hlen])
    rw [uIoc_of_le (by linarith)] at hs
    have hsT₂ : T₂ ≤ s := htT₂.trans hs.1.le
    simpa [dist_zero_right] using (hT₂ s hsT₂).le
  have hu_bd : ‖∫ s in t..(t + h), (u s - u t)‖ ≤ (ε / 3) * h := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 3) fun s hs ↦ ?_).trans_eq
      (by rw [hlen])
    rw [uIoc_of_le (by linarith)] at hs
    have hs0 : 0 ≤ s := ht0.trans hs.1.le
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
      have hs_le : s - t ≤ δ / 2 := by dsimp [h] at hs; linarith [hs.2]
      linarith
    simpa [dist_eq_norm] using (huc s hs0 t ht0 hdist).le
  have hnorm_smul : ‖h‖ * ‖u t‖ < ‖h‖ * ε := by
    rw [← norm_smul, hident]
    calc ‖(g (t + h) - g t) - (∫ s in t..(t + h), η s) - ∫ s in t..(t + h), (u s - u t)‖
        ≤ ‖(g (t + h) - g t) - ∫ s in t..(t + h), η s‖ +
            ‖∫ s in t..(t + h), (u s - u t)‖ := norm_sub_le _ _
      _ ≤ (‖g (t + h) - g t‖ + ‖∫ s in t..(t + h), η s‖) +
            ‖∫ s in t..(t + h), (u s - u t)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ < (ε * h / 3 + (ε / 3) * h) + (ε / 3) * h := by linarith
      _ = ‖h‖ * ε := by rw [Real.norm_of_nonneg hh_pos.le]; ring
  rw [dist_zero_right]
  exact lt_of_mul_lt_mul_left hnorm_smul (norm_nonneg h)

/-- If `V : ℝ → ℝ` is nonnegative and `C¹` on `[0, ∞)` with `V' t ≤ -c * ‖u t‖ ^ 2` (`0 < c`)
and `u : ℝ → E` is uniformly continuous on `[0, ∞)`, then `u t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_hasDerivAt_le_neg_sq {E : Type*} [NormedAddCommGroup E]
    {V V' : ℝ → ℝ} {u : ℝ → E} {c : ℝ} (hc : 0 < c)
    (hV_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ V t)
    (hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t)
    (hV'_cont : ContinuousOn V' (Ici (0 : ℝ)))
    (hV'_le : ∀ t ≥ (0 : ℝ), V' t ≤ -c * ‖u t‖ ^ 2)
    (hu_uc : UniformContinuousOn u (Ici (0 : ℝ))) :
    Tendsto u atTop (𝓝 0) := by
  have hV_cont : ContinuousOn V (Ici (0 : ℝ)) :=
    fun t ht ↦ (hV_deriv t ht).continuousAt.continuousWithinAt
  have hV_nonpos : ∀ t ≥ (0 : ℝ), V' t ≤ 0 := fun t ht ↦
    (hV'_le t ht).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
  have hanti : AntitoneOn V (Ici (0 : ℝ)) := fun a ha b hb hab ↦ by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (hV_cont.mono (fun _ hs ↦ ha.trans hs))
      (fun s hs ↦ (hV_deriv s (ha.trans hs)).hasDerivWithinAt)
      (fun s hs ↦ by simpa using hV_nonpos s (ha.trans hs)) hab
  let L : ℝ := sInf (V '' Ici (0 : ℝ))
  have hbdd : BddBelow (V '' Ici (0 : ℝ)) := ⟨0, fun _ ⟨t, ht, heq⟩ ↦ heq ▸ hV_nonneg t ht⟩
  have hV_lim : Tendsto V atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    have hne : (V '' Ici (0 : ℝ)).Nonempty := ⟨V 0, 0, le_rfl, rfl⟩
    obtain ⟨y, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have hVt_le : V t ≤ V T := hanti hT0 ht0 ((le_max_left T 0).trans ht)
    have hL_le : L ≤ V t := csInf_le hbdd ⟨t, ht0, rfl⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hL_le)]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp hu_uc (ε / 2) (half_pos hε)
  let η : ℝ := c * (δ / 2) * (ε / 2) ^ 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hV_lim (η / 3) (by positivity)
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have htT : T ≤ t := (le_max_left T 0).trans ht
  by_contra hnot
  rw [dist_zero_right, not_lt] at hnot
  have hsub : Icc t (t + δ / 2) ⊆ Ici (0 : ℝ) := fun s hs ↦ ht0.trans hs.1
  have hftc : ∫ s in t..(t + δ / 2), V' s = V (t + δ / 2) - V t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hV_deriv s (ht0.trans ((uIcc_of_le (by linarith)).subset hs).1))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        (hV'_cont.mono hsub).integrableOn_Icc)
  have hint_le : ∫ s in t..(t + δ / 2), V' s ≤ -η := by
    calc ∫ s in t..(t + δ / 2), V' s
        ≤ ∫ _s in t..(t + δ / 2), (-c * (ε / 2) ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
              (hV'_cont.mono hsub).integrableOn_Icc)
            intervalIntegrable_const fun s hs ↦ ?_
          have hs0 : 0 ≤ s := ht0.trans hs.1
          have hdist : dist s t < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            linarith [hs.2]
          have hudist : ‖u s - u t‖ < ε / 2 := by simpa [dist_eq_norm] using huc s hs0 t ht0 hdist
          have hu_ge : ε / 2 ≤ ‖u s‖ := by
            have h1 : ‖u t‖ ≤ ‖u s‖ + ‖u s - u t‖ := by
              calc ‖u t‖ = ‖u s - (u s - u t)‖ := by abel_nf
                _ ≤ ‖u s‖ + ‖u s - u t‖ := norm_sub_le _ _
            linarith
          have hsq : (ε / 2) ^ 2 ≤ ‖u s‖ ^ 2 := by nlinarith
          exact (hV'_le s hs0).trans (mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr hc.le))
      _ = -η := by
          rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
          dsimp [η]
          ring
  have h1 := hT t htT
  have h2 := hT (t + δ / 2) (by linarith)
  rw [Real.dist_eq] at h1 h2
  linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]

end GlobalWellPosedness

end Papers.arxiv_2204_07766

end

