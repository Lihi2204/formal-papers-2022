module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang and Cosmin G. Petra,
"An optimization algorithm for nonsmooth nonconvex problems with upper-C^2 objective",
arXiv:2204.09631 (arXiv:2204.09631v1), https://arxiv.org/abs/2204.09631. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Geometry.Diffeomorphism.CubeReflection.BoxSwap
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Problem Formulations, Box Geometry, and Clarke KKT Necessary Conditions

This module formalizes the Euclidean box domains, vector $\ell_1$ norm, constrained composite
and simplified nonsmooth nonconvex optimization problems, LICQ, calmness, and Clarke
Karush–Kuhn–Tucker (KKT) necessary optimality conditions from `arXiv:2204.09631v1`.

## Main declarations

- **Euclidean boxes and vector $\ell_1$ norm bounds** (built on canonical `EuclideanSpace.box`
  and `Matrix.vecL1Norm`):
  `Papers.«arxiv-2204.09631».zeroBox`, `Papers.«arxiv-2204.09631».convex_zeroBox`,
  `Papers.«arxiv-2204.09631».isClosed_zeroBox`, `Papers.«arxiv-2204.09631».isCompact_zeroBox`,
  `Papers.«arxiv-2204.09631».nonempty_zeroBox_iff`,
  `Papers.«arxiv-2204.09631».mem_convexNormalCone_box_iff`,
  `Papers.«arxiv-2204.09631».norm_le_vecL1Norm`,
  `Papers.«arxiv-2204.09631».abs_dotProduct_le_norm_mul_vecL1Norm`.
- **Problem formulations, LICQ, calmness, and Clarke KKT necessity**:
  `Papers.«arxiv-2204.09631».GeneralUpperC2Problem`, `Papers.«arxiv-2204.09631».BoxEqProblem`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.toGeneralUpperC2Problem`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.toNonlinearProgram`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.IsClarkeKKTAt`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.IsClarkeKKTPoint`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.IsCalmAt`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.isClarkeKKTPoint_of_isCalmAt`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.isCalmAt_of_isLocalMinOn_hasLICQ`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.isClarkeKKTPoint_of_isLocalMinOn_hasLICQ`.

## Source correspondence

Anchored to `arXiv:2204.09631v1`:
- `Sections_journal/Introduction.tex` (`\eqref{eqn:opt0}`): `GeneralUpperC2Problem`.
- `Sections_journal/Twostage.tex` (`\eqref{eqn:opt-ms-simp}`, `\eqref{eqn:opt-ms-simp-KKT}`):
  `BoxEqProblem`, `BoxEqProblem.toNonlinearProgram`, `BoxEqProblem.IsClarkeKKTAt`,
  `BoxEqProblem.IsClarkeKKTPoint`, `BoxEqProblem.IsCalmAt`,
  `BoxEqProblem.isClarkeKKTPoint_of_isCalmAt`, `BoxEqProblem.isCalmAt_of_isLocalMinOn_hasLICQ`,
  `BoxEqProblem.isClarkeKKTPoint_of_isLocalMinOn_hasLICQ`.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal

namespace Papers.arxiv_2204_09631

open Optimization VariationalAnalysis NonsmoothOptimization

private lemma innerSL_eq_toDual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : innerSL ℝ g = InnerProductSpace.toDual ℝ H g := by
  ext v; rfl

private lemma hasStrictFDerivAt_innerSL_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x : H} (hf : ContDiffAt ℝ 1 f x) :
    HasStrictFDerivAt f (innerSL ℝ (∇ f x)) x := by
  have hstrict := hf.hasStrictFDerivAt_fderiv one_ne_zero
  have hgrad := (hf.differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt
  have heq : fderiv ℝ f x = innerSL ℝ (∇ f x) := by
    rw [innerSL_eq_toDual]
    exact hstrict.hasFDerivAt.unique hgrad
  rwa [← heq]

private lemma toDual_gradient_eq_fderiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {x : H} (hf : DifferentiableAt ℝ f x) :
    InnerProductSpace.toDual ℝ H (∇ f x) = fderiv ℝ f x :=
  hf.hasGradientAt.hasFDerivAt.fderiv.symm

private lemma hasStrictFDerivAt_eucCoord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasStrictFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasStrictFDerivAt

private lemma gradient_eucCoord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x = EuclideanSpace.single i (1 : ℝ) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasStrictFDerivAt_eucCoord i x).hasFDerivAt using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma gradient_sub_eucCoord {n : ℕ} (c : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ c - y i) x = -EuclideanSpace.single i (1 : ℝ) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  convert ((hasStrictFDerivAt_const c x).sub (hasStrictFDerivAt_eucCoord i x)).hasFDerivAt using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

/-! ### 1. Euclidean Box Domains and Normal Cones -/

section EucBox

/-- Lower-zero box `EuclideanSpace.box 0 xU = {x | ∀ i, 0 ≤ x i ∧ x i ≤ xU i}` in
`EuclideanSpace ℝ (Fin n)`. -/
abbrev zeroBox {n : ℕ} (xU : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  EuclideanSpace.box 0 xU

/-- Coordinate characterization of membership in `zeroBox`. -/
theorem mem_zeroBox_iff {n : ℕ} {xU x : EuclideanSpace ℝ (Fin n)} :
    x ∈ zeroBox xU ↔ ∀ i, 0 ≤ x i ∧ x i ≤ xU i :=
  EuclideanSpace.mem_box

/-- Every `zeroBox xU` is convex. -/
theorem convex_zeroBox {n : ℕ} (xU : EuclideanSpace ℝ (Fin n)) : Convex ℝ (zeroBox xU) :=
  EuclideanSpace.convex_box 0 xU

/-- Every `zeroBox xU` is closed. -/
theorem isClosed_zeroBox {n : ℕ} (xU : EuclideanSpace ℝ (Fin n)) : IsClosed (zeroBox xU) :=
  EuclideanSpace.isClosed_box 0 xU

/-- Every `zeroBox xU` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_zeroBox {n : ℕ} (xU : EuclideanSpace ℝ (Fin n)) : IsCompact (zeroBox xU) :=
  EuclideanSpace.isCompact_box 0 xU

/-- Nonemptiness characterization of `zeroBox xU`: nonempty iff `0 ≤ xU i` for all `i`. -/
theorem nonempty_zeroBox_iff {n : ℕ} {xU : EuclideanSpace ℝ (Fin n)} :
    (zeroBox xU).Nonempty ↔ ∀ i, 0 ≤ xU i :=
  ⟨fun ⟨_, hx⟩ i ↦ (mem_zeroBox_iff.1 hx i).1.trans (mem_zeroBox_iff.1 hx i).2,
    fun h ↦ ⟨0, mem_zeroBox_iff.2 fun i ↦ ⟨le_rfl, h i⟩⟩⟩

/-- Coordinatewise multiplier characterization of `VariationalAnalysis.convexNormalCone` on
`EuclideanSpace.box xL xU`. -/
theorem mem_convexNormalCone_box_iff {n : ℕ} {xL xU : Fin n → ℝ}
    {xBar v : EuclideanSpace ℝ (Fin n)} :
    v ∈ VariationalAnalysis.convexNormalCone (EuclideanSpace.box xL xU) xBar ↔
      xBar ∈ EuclideanSpace.box xL xU ∧
        ∃ zetaL zetaU : EuclideanSpace ℝ (Fin n),
          v = zetaU - zetaL ∧
          (∀ i, 0 ≤ zetaL i ∧ 0 ≤ zetaU i) ∧
          (∀ i, zetaU i * (xBar i - xU i) = 0) ∧
          (∀ i, zetaL i * (xBar i - xL i) = 0) := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨fun ⟨hx, hv⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, zetaL, zetaU, hv, hnn, hU, hL⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  · let zetaU : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ max (v i) 0
    let zetaL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ max (-v i) 0
    refine ⟨zetaL, zetaU, ?_, fun i ↦ ⟨le_max_right _ _, le_max_right _ _⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · ext i
      change v i = max (v i) 0 - max (-v i) 0
      rcases le_total 0 (v i) with hvi | hvi
      · rw [max_eq_left hvi, max_eq_right (neg_nonpos.2 hvi), sub_zero]
      · rw [max_eq_right hvi, max_eq_left (neg_nonneg.2 hvi)]; ring
    · let y : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (Function.update (WithLp.ofLp xBar) i (xU i))
      have hy : y ∈ EuclideanSpace.box xL xU := EuclideanSpace.mem_box.2 fun k ↦ by
        have hxk := EuclideanSpace.mem_box.1 hx k
        by_cases hk : k = i
        · subst hk
          have hLU : xL k ≤ xU k := hxk.1.trans hxk.2
          have hyk : y k = xU k := by simp [y]
          rw [hyk]
          exact ⟨hLU, le_rfl⟩
        · simpa [y, hk] using hxk
      have hy_diff : y - xBar = EuclideanSpace.single i (xU i - xBar i) := by
        ext k
        by_cases hk : k = i
        · subst hk; simp [y]
        · simp [y, hk]
      have hle := hv y hy
      rw [hy_diff, EuclideanSpace.inner_single_right] at hle
      simp only [conj_trivial] at hle
      change max (v i) 0 * (xBar i - xU i) = 0
      rcases le_or_gt (v i) 0 with hvi | hvi
      · rw [max_eq_right hvi, zero_mul]
      · have hdiff_le : xU i - xBar i ≤ 0 := nonpos_of_mul_nonpos_left (by linarith) hvi
        have heq : xBar i - xU i = 0 := by linarith [(EuclideanSpace.mem_box.1 hx i).2]
        rw [heq, mul_zero]
    · let y : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (Function.update (WithLp.ofLp xBar) i (xL i))
      have hy : y ∈ EuclideanSpace.box xL xU := EuclideanSpace.mem_box.2 fun k ↦ by
        have hxk := EuclideanSpace.mem_box.1 hx k
        by_cases hk : k = i
        · subst hk
          have hLU : xL k ≤ xU k := hxk.1.trans hxk.2
          have hyk : y k = xL k := by simp [y]
          rw [hyk]
          exact ⟨le_rfl, hLU⟩
        · simpa [y, hk] using hxk
      have hy_diff : y - xBar = EuclideanSpace.single i (xL i - xBar i) := by
        ext k
        by_cases hk : k = i
        · subst hk; simp [y]
        · simp [y, hk]
      have hle := hv y hy
      rw [hy_diff, EuclideanSpace.inner_single_right] at hle
      simp only [conj_trivial] at hle
      change max (-v i) 0 * (xBar i - xL i) = 0
      rcases le_or_gt (-v i) 0 with hvi | hvi
      · rw [max_eq_right hvi, zero_mul]
      · have hdiff_le : xBar i - xL i ≤ 0 := nonpos_of_mul_nonpos_left (by linarith) hvi
        have heq : xBar i - xL i = 0 := by linarith [(EuclideanSpace.mem_box.1 hx i).1]
        rw [heq, mul_zero]
  · rw [hv, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hyi := EuclideanSpace.mem_box.1 hy i
    have hUi : (y i - xBar i) * zetaU i ≤ 0 := by
      rcases eq_or_ne (zetaU i) 0 with h0 | hne
      · simp [h0]
      · have hxU : xBar i = xU i := sub_eq_zero.1 ((mul_eq_zero.1 (hU i)).resolve_left hne)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hyi.2]) (hnn i).2
    have hLi : 0 ≤ (y i - xBar i) * zetaL i := by
      rcases eq_or_ne (zetaL i) 0 with h0 | hne
      · simp [h0]
      · have hxL : xBar i = xL i := sub_eq_zero.1 ((mul_eq_zero.1 (hL i)).resolve_left hne)
        exact mul_nonneg (by linarith [hyi.1]) (hnn i).1
    linarith

end EucBox

/-! ### 2. Coordinate $\ell_1$ Norm Inequalities on `Fin m → ℝ` -/

section VecL1Norm

/-- Coordinate $\ell_1$ norm `∑ j, |v j|` on `Fin m → ℝ`. -/
def Matrix.vecL1Norm {m : ℕ} (v : Fin m → ℝ) : ℝ := ∑ j : Fin m, |v j|

/-- Definitional unfolding of `Matrix.vecL1Norm`. -/
theorem Matrix.vecL1Norm_def {m : ℕ} (v : Fin m → ℝ) :
    Matrix.vecL1Norm v = ∑ j : Fin m, |v j| := rfl

/-- Nonnegativity of `Matrix.vecL1Norm`. -/
theorem Matrix.vecL1Norm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ Matrix.vecL1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Value of `Matrix.vecL1Norm` at `0`. -/
@[simp]
theorem Matrix.vecL1Norm_zero {m : ℕ} : Matrix.vecL1Norm (0 : Fin m → ℝ) = 0 := by
  simp [Matrix.vecL1Norm]

/-- The $\ell_\infty$ (`sup`) norm on `Fin m → ℝ` is dominated by `Matrix.vecL1Norm`. -/
theorem norm_le_vecL1Norm {m : ℕ} (v : Fin m → ℝ) : ‖v‖ ≤ Matrix.vecL1Norm v :=
  (pi_norm_le_iff_of_nonneg (Matrix.vecL1Norm_nonneg v)).2 fun j ↦ by
    rw [Real.norm_eq_abs, Matrix.vecL1Norm_def]
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ j)

/-- $\ell_\infty$–$\ell_1$ Hölder inequality `|lam ⬝ᵥ v| ≤ ‖lam‖ * Matrix.vecL1Norm v` on
`Fin m → ℝ`. -/
theorem abs_dotProduct_le_norm_mul_vecL1Norm {m : ℕ} (lam v : Fin m → ℝ) :
    |lam ⬝ᵥ v| ≤ ‖lam‖ * Matrix.vecL1Norm v := by
  calc |lam ⬝ᵥ v|
      = |∑ j : Fin m, lam j * v j| := rfl
    _ ≤ ∑ j : Fin m, |lam j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin m, ‖lam‖ * |v j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm lam j) (abs_nonneg _)
    _ = ‖lam‖ * Matrix.vecL1Norm v := by rw [← Finset.mul_sum, Matrix.vecL1Norm_def]

end VecL1Norm

/-! ### 3. Problem Formulations, LICQ, Calmness, and Clarke KKT Necessity -/

/-- General constrained composite upper-$C^2$ optimization problem
$\min_x \{f(x) + r(x) \mid c(x) = 0,\ d(x) \ge 0\}$ on `EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure GeneralUpperC2Problem (n mc md : ℕ) where
  /-- Smooth component $f : \mathbb{R}^n \to \mathbb{R}$ of the objective. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonsmooth component $r : \mathbb{R}^n \to \mathbb{R}$ of the objective. -/
  r : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Equality constraint mapping $c : \mathbb{R}^n \to \mathbb{R}^{m_c}$ ($c(x) = 0$). -/
  c : EuclideanSpace ℝ (Fin n) → (Fin mc → ℝ)
  /-- Inequality constraint mapping $d : \mathbb{R}^n \to \mathbb{R}^{m_d}$ ($d(x) \ge 0$). -/
  d : EuclideanSpace ℝ (Fin n) → (Fin md → ℝ)

namespace GeneralUpperC2Problem

/-- Composite objective `f x + r x` of a `GeneralUpperC2Problem`. -/
def totalObj {n mc md : ℕ} (P : GeneralUpperC2Problem n mc md)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.f x + P.r x

/-- Definitional unfolding of `GeneralUpperC2Problem.totalObj`. -/
theorem totalObj_def {n mc md : ℕ} (P : GeneralUpperC2Problem n mc md) :
    P.totalObj = fun x ↦ P.f x + P.r x := rfl

@[simp, grind =]
theorem totalObj_apply {n mc md : ℕ} (P : GeneralUpperC2Problem n mc md)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.totalObj x = P.f x + P.r x := rfl

/-- Feasibility predicate `c x = 0 ∧ ∀ k, 0 ≤ d x k` for `GeneralUpperC2Problem`. -/
def IsFeasible {n mc md : ℕ} (P : GeneralUpperC2Problem n mc md)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.c x = 0 ∧ ∀ k : Fin md, 0 ≤ P.d x k

/-- Definitional unfolding of `GeneralUpperC2Problem.IsFeasible`. -/
theorem isFeasible_def {n mc md : ℕ} (P : GeneralUpperC2Problem n mc md)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x = (P.c x = 0 ∧ ∀ k : Fin md, 0 ≤ P.d x k) := rfl

@[simp, grind =]
theorem isFeasible_iff {n mc md : ℕ} (P : GeneralUpperC2Problem n mc md)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x ↔ P.c x = 0 ∧ ∀ k : Fin md, 0 ≤ P.d x k := Iff.rfl

/-- Feasible set `{x | P.IsFeasible x}` of a `GeneralUpperC2Problem`. -/
def feasibleSet {n mc md : ℕ} (P : GeneralUpperC2Problem n mc md) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.IsFeasible x}

/-- Definitional unfolding of `GeneralUpperC2Problem.feasibleSet`. -/
theorem feasibleSet_def {n mc md : ℕ} (P : GeneralUpperC2Problem n mc md) :
    P.feasibleSet = {x | P.IsFeasible x} := rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {n mc md : ℕ} (P : GeneralUpperC2Problem n mc md)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

end GeneralUpperC2Problem

/-- Simplified box- and equality-constrained nonsmooth optimization problem
$\min_x \{r(x) \mid c(x) = 0,\ 0 \le x \le x_u\}$ on `EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure BoxEqProblem (n m : ℕ) where
  /-- Nonsmooth objective function $r : \mathbb{R}^n \to \mathbb{R}$. -/
  r : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Equality constraint mapping $c : \mathbb{R}^n \to \mathbb{R}^m$ ($c(x) = 0$). -/
  c : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)
  /-- Coordinatewise upper bound vector $x_u \in \mathbb{R}^n$ for $0 \le x \le x_u$. -/
  xUpper : EuclideanSpace ℝ (Fin n)

namespace BoxEqProblem

/-- Feasibility predicate `P.c x = 0 ∧ x ∈ zeroBox P.xUpper` for `BoxEqProblem`. -/
def IsFeasible {n m : ℕ} (P : BoxEqProblem n m) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.c x = 0 ∧ x ∈ zeroBox P.xUpper

/-- Definitional unfolding of `BoxEqProblem.IsFeasible`. -/
theorem isFeasible_def {n m : ℕ} (P : BoxEqProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x = (P.c x = 0 ∧ x ∈ zeroBox P.xUpper) := rfl

@[simp, grind =]
theorem isFeasible_iff {n m : ℕ} (P : BoxEqProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x ↔ P.c x = 0 ∧ x ∈ zeroBox P.xUpper := Iff.rfl

/-- Feasible set `{x | P.IsFeasible x}` of a `BoxEqProblem`. -/
def feasibleSet {n m : ℕ} (P : BoxEqProblem n m) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.IsFeasible x}

/-- Definitional unfolding of `BoxEqProblem.feasibleSet`. -/
theorem feasibleSet_def {n m : ℕ} (P : BoxEqProblem n m) :
    P.feasibleSet = {x | P.IsFeasible x} := rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {n m : ℕ} (P : BoxEqProblem n m) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- Canonical embedding of `P : BoxEqProblem n m` into `GeneralUpperC2Problem n m (n + n)` with
zero smooth objective part and split box inequalities `0 ≤ x_i`, `0 ≤ (x_u)_i - x_i`. -/
def toGeneralUpperC2Problem {n m : ℕ} (P : BoxEqProblem n m) :
    GeneralUpperC2Problem n m (n + n) where
  f := 0
  r := P.r
  c := P.c
  d x k :=
    match finSumFinEquiv.symm k with
    | Sum.inl i => x i
    | Sum.inr i => P.xUpper i - x i

/-- The embedded `toGeneralUpperC2Problem` objective agrees with `P.r`. -/
@[grind =]
theorem toGeneralUpperC2Problem_totalObj {n m : ℕ} (P : BoxEqProblem n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.toGeneralUpperC2Problem.totalObj x = P.r x := by
  simp [toGeneralUpperC2Problem]

/-- Feasibility of `P.toGeneralUpperC2Problem` coincides with `P.IsFeasible`. -/
@[grind =]
theorem toGeneralUpperC2Problem_isFeasible_iff {n m : ℕ} (P : BoxEqProblem n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.toGeneralUpperC2Problem.IsFeasible x ↔ P.IsFeasible x := by
  simp only [GeneralUpperC2Problem.isFeasible_iff, isFeasible_iff, mem_zeroBox_iff,
    toGeneralUpperC2Problem]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h k ↦ ?_⟩
  · have h1 := h (finSumFinEquiv (Sum.inl i))
    have h2 := h (finSumFinEquiv (Sum.inr i))
    simp only [Equiv.symm_apply_apply] at h1 h2
    exact ⟨h1, sub_nonneg.1 h2⟩
  · cases hsym : finSumFinEquiv.symm k with
    | inl i => exact (h i).1
    | inr i => exact sub_nonneg.2 (h i).2

/-- Representation of `P : BoxEqProblem n m` as a `NonlinearProgram` with equality constraints
`P.c x j = 0` and inequality constraints `0 ≤ x i` (`Sum.inl i`) and `0 ≤ P.xUpper i - x i`
(`Sum.inr i`). -/
def toNonlinearProgram {n m : ℕ} (P : BoxEqProblem n m) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) (Fin n ⊕ Fin n) where
  obj := P.r
  eqCon j x := P.c x j
  ineqCon s x :=
    match s with
    | Sum.inl i => x i
    | Sum.inr i => P.xUpper i - x i

/-- Definitional unfolding of `BoxEqProblem.toNonlinearProgram`. -/
theorem toNonlinearProgram_def {n m : ℕ} (P : BoxEqProblem n m) :
    P.toNonlinearProgram =
      { obj := P.r
        eqCon := fun j x ↦ P.c x j
        ineqCon := fun s x ↦ match s with | Sum.inl i => x i | Sum.inr i => P.xUpper i - x i } :=
  rfl

@[simp, grind =]
theorem toNonlinearProgram_obj {n m : ℕ} (P : BoxEqProblem n m) :
    P.toNonlinearProgram.obj = P.r := rfl

@[simp, grind =]
theorem toNonlinearProgram_eqCon {n m : ℕ} (P : BoxEqProblem n m) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.eqCon j x = P.c x j := rfl

@[simp, grind =]
theorem toNonlinearProgram_ineqCon_inl {n m : ℕ} (P : BoxEqProblem n m) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.ineqCon (Sum.inl i) x = x i := rfl

@[simp, grind =]
theorem toNonlinearProgram_ineqCon_inr {n m : ℕ} (P : BoxEqProblem n m) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.ineqCon (Sum.inr i) x = P.xUpper i - x i := rfl

/-- Feasibility of `P.toNonlinearProgram` coincides with `P.IsFeasible`. -/
@[grind =]
theorem toNonlinearProgram_isFeasible_iff {n m : ℕ} (P : BoxEqProblem n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.IsFeasible x ↔ P.IsFeasible x := by
  rw [NonlinearProgram.isFeasible_iff, isFeasible_iff, mem_zeroBox_iff]
  constructor
  · rintro ⟨hEq, hIneq⟩
    refine ⟨funext fun j ↦ hEq j, fun i ↦ ?_⟩
    have h1 : 0 ≤ x i := by
      simpa only [toNonlinearProgram_ineqCon_inl] using hIneq (Sum.inl i)
    have h2 : x i ≤ P.xUpper i := by
      have hi := hIneq (Sum.inr i)
      rw [toNonlinearProgram_ineqCon_inr] at hi
      exact sub_nonneg.1 hi
    exact ⟨h1, h2⟩
  · rintro ⟨hEq, hBox⟩
    refine ⟨fun j ↦ congr_fun hEq j, fun s ↦ ?_⟩
    cases s with
    | inl i =>
        rw [toNonlinearProgram_ineqCon_inl]
        exact (hBox i).1
    | inr i =>
        rw [toNonlinearProgram_ineqCon_inr]
        exact sub_nonneg.2 (hBox i).2

/-- The feasible set of `P.toNonlinearProgram` equals `P.feasibleSet`. -/
@[simp]
theorem toNonlinearProgram_feasibleSet {n m : ℕ} (P : BoxEqProblem n m) :
    P.toNonlinearProgram.feasibleSet = P.feasibleSet := by
  ext x
  change P.toNonlinearProgram.IsFeasible x ↔ P.IsFeasible x
  exact P.toNonlinearProgram_isFeasible_iff x

/-- Explicit gradient characterization of `P.toNonlinearProgram.HasLICQ xBar` in terms of
`∇ (fun x ↦ P.c x j) xBar` and the signed standard basis vectors `± e_i` at active box bounds. -/
theorem toNonlinearProgram_hasLICQ_iff {n m : ℕ} (P : BoxEqProblem n m)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.HasLICQ xBar ↔
      LinearIndependent ℝ
        (Sum.elim (fun j : Fin m ↦ ∇ (fun x ↦ P.c x j) xBar)
          (fun k : {s : Fin n ⊕ Fin n // P.toNonlinearProgram.ineqCon s xBar = 0} ↦
            match k.1 with
            | Sum.inl i => EuclideanSpace.single i (1 : ℝ)
            | Sum.inr i => -EuclideanSpace.single i (1 : ℝ))) := by
  rw [NonlinearProgram.hasLICQ_iff_gradient]
  have hfun :
      Sum.elim (fun i : Fin m ↦ ∇ (P.toNonlinearProgram.eqCon i) xBar)
        (fun j : {s : Fin n ⊕ Fin n // P.toNonlinearProgram.ineqCon s xBar = 0} ↦
          ∇ (P.toNonlinearProgram.ineqCon j.1) xBar) =
      Sum.elim (fun j : Fin m ↦ ∇ (fun x ↦ P.c x j) xBar)
        (fun k : {s : Fin n ⊕ Fin n // P.toNonlinearProgram.ineqCon s xBar = 0} ↦
          match k.1 with
          | Sum.inl i => EuclideanSpace.single i (1 : ℝ)
          | Sum.inr i => -EuclideanSpace.single i (1 : ℝ)) := by
    funext w
    cases w with
    | inl j => rfl
    | inr k =>
        rcases k with ⟨s, hs⟩
        cases s with
        | inl i => exact gradient_eucCoord i xBar
        | inr i => exact gradient_sub_eucCoord (P.xUpper i) i xBar
  rw [hfun]

/-- Multiplier-sum characterization of `P.toNonlinearProgram.HasLICQ xBar`: any linear combination
of equality constraint gradients and active bound-constraint unit vectors that vanishes has all
zero coefficients. -/
theorem toNonlinearProgram_hasLICQ_iff_forall_sum_eq_zero {n m : ℕ} (P : BoxEqProblem n m)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.HasLICQ xBar ↔
      ∀ (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)),
        (∀ i, xBar i ≠ 0 → zetaL i = 0) →
        (∀ i, P.xUpper i - xBar i ≠ 0 → zetaU i = 0) →
        (∑ j : Fin m, lam j • ∇ (fun x ↦ P.c x j) xBar) + zetaL - zetaU = 0 →
        lam = 0 ∧ zetaL = 0 ∧ zetaU = 0 := by
  rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  have hf_eq : ∀ j : Fin m, fderiv ℝ (P.toNonlinearProgram.eqCon j) xBar =
      e (∇ (fun x ↦ P.c x j) xBar) := fun j ↦ by
    change fderiv ℝ (fun x ↦ P.c x j) xBar = _
    by_cases hdiff : DifferentiableAt ℝ (fun x ↦ P.c x j) xBar
    · exact (toDual_gradient_eq_fderiv hdiff).symm
    · rw [fderiv_zero_of_not_differentiableAt hdiff, gradient_eq_zero_of_not_differentiableAt hdiff,
        map_zero]
  have hf_inl : ∀ i : Fin n, fderiv ℝ (P.toNonlinearProgram.ineqCon (Sum.inl i)) xBar =
      e (EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
    have hdiff : DifferentiableAt ℝ (P.toNonlinearProgram.ineqCon (Sum.inl i)) xBar :=
      (hasStrictFDerivAt_eucCoord i xBar).differentiableAt
    rw [← gradient_eucCoord i xBar]
    exact (toDual_gradient_eq_fderiv hdiff).symm
  have hf_inr : ∀ i : Fin n, fderiv ℝ (P.toNonlinearProgram.ineqCon (Sum.inr i)) xBar =
      e (-EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
    have hdiff : DifferentiableAt ℝ (P.toNonlinearProgram.ineqCon (Sum.inr i)) xBar :=
      ((hasStrictFDerivAt_const (P.xUpper i) xBar).sub
        (hasStrictFDerivAt_eucCoord i xBar)).differentiableAt
    rw [← gradient_sub_eucCoord (P.xUpper i) i xBar]
    exact (toDual_gradient_eq_fderiv hdiff).symm
  have hsingle_sum : ∀ (v : Fin n → ℝ),
      ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) = WithLp.toLp 2 v := fun v ↦ by
    ext k
    change (∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ)).ofLp k = v k
    rw [WithLp.ofLp_sum]
    simp [Finset.sum_apply, Pi.single_apply]
  constructor
  · intro hlicq lam zetaL zetaU hL hU hsum
    let μIneq : Fin n ⊕ Fin n → ℝ := Sum.elim (fun i ↦ zetaL i) (fun i ↦ zetaU i)
    have hinact : ∀ s, s ∉ P.toNonlinearProgram.activeSet xBar → μIneq s = 0 := by
      rintro (i | i) hs
      · exact hL i hs
      · exact hU i hs
    have hzetaL_eq : ∑ i : Fin n, zetaL i • EuclideanSpace.single i (1 : ℝ) = zetaL :=
      hsingle_sum (fun i ↦ zetaL i)
    have hzetaU_eq : ∑ i : Fin n, zetaU i • (-EuclideanSpace.single i (1 : ℝ)) = -zetaU := by
      simp only [smul_neg, Finset.sum_neg_distrib, hsingle_sum]
    have hdual : (∑ j : Fin m, lam j • fderiv ℝ (P.toNonlinearProgram.eqCon j) xBar) +
        (∑ s : Fin n ⊕ Fin n, μIneq s • fderiv ℝ (P.toNonlinearProgram.ineqCon s) xBar) = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [hf_eq, μIneq, Sum.elim_inl, Sum.elim_inr, hf_inl, hf_inr, ← map_smul, ← map_sum]
      rw [hzetaL_eq, hzetaU_eq, ← map_add, ← map_add, ← add_assoc, ← sub_eq_add_neg, hsum, map_zero]
    obtain ⟨hlam, hμ⟩ := hlicq lam μIneq hinact hdual
    refine ⟨hlam, ?_, ?_⟩
    · ext i; exact congr_fun hμ (Sum.inl i)
    · ext i; exact congr_fun hμ (Sum.inr i)
  · intro hall lam μIneq hinact hdual
    let zetaL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ μIneq (Sum.inl i)
    let zetaU : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ μIneq (Sum.inr i)
    have hzetaL_eq : ∑ i : Fin n, μIneq (Sum.inl i) • EuclideanSpace.single i (1 : ℝ) = zetaL :=
      hsingle_sum (fun i ↦ μIneq (Sum.inl i))
    have hzetaU_eq : ∑ i : Fin n, μIneq (Sum.inr i) • (-EuclideanSpace.single i (1 : ℝ)) =
        -zetaU := by
      simp only [smul_neg, Finset.sum_neg_distrib, hsingle_sum]; rfl
    have hvec : (∑ j : Fin m, lam j • ∇ (fun x ↦ P.c x j) xBar) + zetaL - zetaU = 0 := by
      apply e.injective
      rw [Fintype.sum_sum_type] at hdual
      simp only [hf_eq, hf_inl, hf_inr] at hdual
      have he_eq : e (∑ j : Fin m, lam j • ∇ (fun x ↦ P.c x j) xBar + zetaL - zetaU) =
          (∑ j : Fin m, lam j • e (∇ (fun x ↦ P.c x j) xBar)) +
            ((∑ i : Fin n, μIneq (Sum.inl i) • e (EuclideanSpace.single i (1 : ℝ))) +
              ∑ i : Fin n, μIneq (Sum.inr i) • e (-EuclideanSpace.single i (1 : ℝ))) := by
        rw [map_sub, map_add, map_sum, ← hzetaL_eq, ← neg_neg zetaU, ← hzetaU_eq]
        simp [map_sum, map_smul, sub_eq_add_neg, add_assoc]
      rw [he_eq, hdual, map_zero]
    obtain ⟨hlam, hzL, hzU⟩ := hall lam zetaL zetaU
      (fun i hi ↦ hinact (Sum.inl i) hi) (fun i hi ↦ hinact (Sum.inr i) hi) hvec
    refine ⟨hlam, funext fun s ↦ ?_⟩
    cases s with
    | inl i => exact congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hzL
    | inr i => exact congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hzU

/-- If `P.toNonlinearProgram.HasLICQ xBar` holds at `xBar ∈ zeroBox P.xUpper`, then every coordinate
upper bound `P.xUpper i` is strictly positive (since `xBar i = 0` and `P.xUpper i - xBar i = 0`
cannot be simultaneously active with linearly independent gradients `e_i` and `-e_i`). -/
theorem xUpper_pos_of_hasLICQ {n m : ℕ} {P : BoxEqProblem n m} {xBar : EuclideanSpace ℝ (Fin n)}
    (hx : xBar ∈ zeroBox P.xUpper) (hlicq : P.toNonlinearProgram.HasLICQ xBar) (i : Fin n) :
    0 < P.xUpper i := by
  have hnn : 0 ≤ P.xUpper i := (hx i).1.trans (hx i).2
  rcases eq_or_lt_of_le hnn with hzero | hpos
  · exfalso
    have hx0 : xBar i = 0 := le_antisymm ((hx i).2.trans hzero.symm.le) (hx i).1
    have hU0 : P.xUpper i - xBar i = 0 := by linarith
    let zeta : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
    have hL_inact : ∀ k, xBar k ≠ 0 → zeta k = 0 := fun k hk ↦ by
      have hki : k ≠ i := fun h ↦ hk (h ▸ hx0)
      simp [zeta, hki]
    have hU_inact : ∀ k, P.xUpper k - xBar k ≠ 0 → zeta k = 0 := fun k hk ↦ by
      have hki : k ≠ i := fun h ↦ hk (h ▸ hU0)
      simp [zeta, hki]
    have hsum : (∑ j : Fin m, (0 : Fin m → ℝ) j • ∇ (fun x ↦ P.c x j) xBar) + zeta - zeta = 0 := by
      simp
    have hzeta0 := ((P.toNonlinearProgram_hasLICQ_iff_forall_sum_eq_zero xBar).1 hlicq
      0 zeta zeta hL_inact hU_inact hsum).2.1
    have h10 : (1 : ℝ) = 0 := by
      simpa [zeta] using congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hzeta0
    exact one_ne_zero h10
  · exact hpos

/-- Clarke Karush–Kuhn–Tucker optimality system at `(xBar, lam, zetaL, zetaU)` for `BoxEqProblem`:
$0 \in \bar{\partial} r(\bar{x}) + \nabla c(\bar{x}) \bar{\lambda} - \bar{\zeta}_l + \bar{\zeta}_u$
together with bound and equality complementarity, primal feasibility, and multiplier nonnegativity.
-/
def IsClarkeKKTAt {n m : ℕ} (P : BoxEqProblem n m) (xBar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∃ g ∈ VariationalAnalysis.clarkeGradSubdiff P.r xBar,
      g + (∑ j : Fin m, lam j • ∇ (fun x ↦ P.c x j) xBar) - zetaL + zetaU = 0) ∧
    (∀ i, zetaU i * (xBar i - P.xUpper i) = 0) ∧
    (∀ i, zetaL i * xBar i = 0) ∧
    (∀ j, P.c xBar j = 0) ∧
    (∀ j, lam j * P.c xBar j = 0) ∧
    (∀ i, 0 ≤ zetaL i ∧ 0 ≤ zetaU i ∧ 0 ≤ P.xUpper i - xBar i ∧ 0 ≤ xBar i)

/-- Definitional unfolding of `BoxEqProblem.IsClarkeKKTAt`. -/
theorem isClarkeKKTAt_def {n m : ℕ} (P : BoxEqProblem n m) (xBar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)) :
    P.IsClarkeKKTAt xBar lam zetaL zetaU =
      ((∃ g ∈ VariationalAnalysis.clarkeGradSubdiff P.r xBar,
          g + (∑ j : Fin m, lam j • ∇ (fun x ↦ P.c x j) xBar) - zetaL + zetaU = 0) ∧
        (∀ i, zetaU i * (xBar i - P.xUpper i) = 0) ∧
        (∀ i, zetaL i * xBar i = 0) ∧
        (∀ j, P.c xBar j = 0) ∧
        (∀ j, lam j * P.c xBar j = 0) ∧
        (∀ i, 0 ≤ zetaL i ∧ 0 ≤ zetaU i ∧ 0 ≤ P.xUpper i - xBar i ∧ 0 ≤ xBar i)) := rfl

@[simp, grind =]
theorem isClarkeKKTAt_iff {n m : ℕ} (P : BoxEqProblem n m) (xBar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)) :
    P.IsClarkeKKTAt xBar lam zetaL zetaU ↔
      (∃ g ∈ VariationalAnalysis.clarkeGradSubdiff P.r xBar,
          g + (∑ j : Fin m, lam j • ∇ (fun x ↦ P.c x j) xBar) - zetaL + zetaU = 0) ∧
        (∀ i, zetaU i * (xBar i - P.xUpper i) = 0) ∧
        (∀ i, zetaL i * xBar i = 0) ∧
        (∀ j, P.c xBar j = 0) ∧
        (∀ j, lam j * P.c xBar j = 0) ∧
        (∀ i, 0 ≤ zetaL i ∧ 0 ≤ zetaU i ∧ 0 ≤ P.xUpper i - xBar i ∧ 0 ≤ xBar i) := Iff.rfl

/-- Primal Clarke KKT stationarity predicate: existence of multipliers `(lam, zetaL, zetaU)`
satisfying `P.IsClarkeKKTAt xBar lam zetaL zetaU`. -/
def IsClarkeKKTPoint {n m : ℕ} (P : BoxEqProblem n m) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)),
    P.IsClarkeKKTAt xBar lam zetaL zetaU

/-- Definitional unfolding of `BoxEqProblem.IsClarkeKKTPoint`. -/
theorem isClarkeKKTPoint_def {n m : ℕ} (P : BoxEqProblem n m) (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsClarkeKKTPoint xBar =
      ∃ (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)),
        P.IsClarkeKKTAt xBar lam zetaL zetaU := rfl

@[simp, grind =]
theorem isClarkeKKTPoint_iff {n m : ℕ} (P : BoxEqProblem n m) (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsClarkeKKTPoint xBar ↔
      ∃ (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)),
        P.IsClarkeKKTAt xBar lam zetaL zetaU := Iff.rfl

/-- Every tuple satisfying `P.IsClarkeKKTAt xBar lam zetaL zetaU` is feasible for `P`. -/
theorem IsClarkeKKTAt.isFeasible {n m : ℕ} {P : BoxEqProblem n m}
    {xBar : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}
    {zetaL zetaU : EuclideanSpace ℝ (Fin n)} (hkkt : P.IsClarkeKKTAt xBar lam zetaL zetaU) :
    P.IsFeasible xBar :=
  ⟨funext hkkt.2.2.2.1, fun i ↦ ⟨(hkkt.2.2.2.2.2 i).2.2.2, sub_nonneg.1 (hkkt.2.2.2.2.2 i).2.2.1⟩⟩

/-- Every `IsClarkeKKTPoint` of `P` is feasible for `P`. -/
theorem IsClarkeKKTPoint.isFeasible {n m : ℕ} {P : BoxEqProblem n m}
    {xBar : EuclideanSpace ℝ (Fin n)} (hkkt : P.IsClarkeKKTPoint xBar) :
    P.IsFeasible xBar := by
  rcases hkkt with ⟨_, _, _, h⟩
  exact h.isFeasible

/-- Clarke calmness of `P : BoxEqProblem n m` at `xBar`: `xBar` is feasible and locally minimizes
the exact $\ell_1$-penalized objective `r x + M * Matrix.vecL1Norm (c x)` over `zeroBox P.xUpper`
for some `M ≥ 0`. -/
def IsCalmAt {n m : ℕ} (P : BoxEqProblem n m) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xBar ∧
    ∃ M ≥ 0, ∀ᶠ x in 𝓝[zeroBox P.xUpper] xBar,
      P.r xBar ≤ P.r x + M * Matrix.vecL1Norm (P.c x)

/-- Definitional unfolding of `BoxEqProblem.IsCalmAt`. -/
theorem isCalmAt_def {n m : ℕ} (P : BoxEqProblem n m) (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsCalmAt xBar =
      (P.IsFeasible xBar ∧
        ∃ M ≥ 0, ∀ᶠ x in 𝓝[zeroBox P.xUpper] xBar,
          P.r xBar ≤ P.r x + M * Matrix.vecL1Norm (P.c x)) :=
  rfl

@[simp, grind =]
theorem isCalmAt_iff {n m : ℕ} (P : BoxEqProblem n m) (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsCalmAt xBar ↔
      P.IsFeasible xBar ∧
        ∃ M ≥ 0, ∀ᶠ x in 𝓝[zeroBox P.xUpper] xBar,
          P.r xBar ≤ P.r x + M * Matrix.vecL1Norm (P.c x) :=
  Iff.rfl

private lemma isLocallyLipschitzAt_abs_of_strictFDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {g x : H}
    (hf : HasStrictFDerivAt f (innerSL ℝ g) x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ |f y|) x := by
  obtain ⟨K, U, hU, hlip⟩ := hf.exists_lipschitzOnWith
  refine ⟨(K : ℝ), K.coe_nonneg, U, hU, fun y hy z hz ↦ ?_⟩
  calc |(|f y|) - (|f z|)|
      ≤ |f y - f z| := abs_abs_sub_abs_le_abs_sub (f y) (f z)
    _ ≤ (K : ℝ) * ‖y - z‖ := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using hlip.dist_le_mul y hy z hz

private lemma isLocallyLipschitzAt_finset_sum_abs {n m : ℕ} (P : BoxEqProblem n m)
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hc : ∀ j : Fin m, ContDiffAt ℝ 1 (fun x ↦ P.c x j) xBar) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ ∑ j : Fin m, |P.c x j|) xBar := by
  have hterm : ∀ j : Fin m,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ |P.c x j|) xBar := fun j ↦
    isLocallyLipschitzAt_abs_of_strictFDeriv (hasStrictFDerivAt_innerSL_gradient (hc j))
  have hgen : ∀ s : Finset (Fin m),
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ ∑ j ∈ s, |P.c x j|) xBar := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by simp⟩
    | @insert a t ha ih =>
        have hsum : (fun x ↦ ∑ j ∈ insert a t, |P.c x j|) =
            (fun x ↦ |P.c x a|) + fun x ↦ ∑ j ∈ t, |P.c x j| := by
          ext x; simp [Finset.sum_insert ha]
        rw [hsum]
        exact (hterm a).add ih
  exact hgen Finset.univ

private lemma mem_clarkeGradSubdiff_abs_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {g x u : H}
    (hf : HasStrictFDerivAt f (innerSL ℝ g) x)
    (hu : u ∈ VariationalAnalysis.clarkeGradSubdiff (fun y ↦ |f y|) x) :
    ∃ s ∈ Set.Icc (-1 : ℝ) 1, u = s • g := by
  have hdir : ∀ v : H, ⟪u, v⟫_ℝ ≤ |⟪g, v⟫_ℝ| := fun v ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / (‖v‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hf.isLittleO.bound hδ)
    have hle_ev : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        ((((|f (p.1 + p.2 • v)|) - (|f p.1|)) / p.2 : ℝ) : EReal) ≤
          ((|⟪g, v⟫_ℝ| + ε : ℝ) : EReal) := by
      filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hr))
        (Ioo_mem_nhdsGT (div_pos hr (by positivity : 0 < 2 * (‖v‖ + 1))))] with p ⟨hp1, ht0, ht1⟩
      have hp1_ball : p.1 ∈ Metric.ball x r := Metric.ball_subset_ball (half_le_self hr.le) hp1
      have hp2_ball : p.1 + p.2 • v ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm, show p.1 + p.2 • v - x = p.2 • v + (p.1 - x) by abel]
        have h1 : ‖p.1 - x‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hp1
        have h2 : ‖p.2 • v‖ < r / 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht0.le]
          calc p.2 * ‖v‖ ≤ p.2 * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
            _ < (r / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := mul_lt_mul_of_pos_right ht1 (by positivity)
            _ = r / 2 := by field_simp
        exact (norm_add_le _ _).trans_lt ((add_lt_add h2 h1).trans_eq (add_halves r))
      have hdiff_bound : |f (p.1 + p.2 • v) - f p.1 - ⟪g, p.2 • v⟫_ℝ| ≤ δ * p.2 * ‖v‖ := by
        have hb := hball (show (p.1 + p.2 • v, p.1) ∈ Metric.ball (x, x) r by
          rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp2_ball hp1_ball)
        simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, Real.norm_eq_abs,
          innerSL_apply_apply, mul_assoc] using hb
      have hquot : (|f (p.1 + p.2 • v)| - |f p.1|) / p.2 ≤ |⟪g, v⟫_ℝ| + ε := by
        have h1 : |f (p.1 + p.2 • v)| - |f p.1| ≤ |f (p.1 + p.2 • v) - f p.1| :=
          sub_le_iff_le_add.2 (by
            simpa [sub_add_cancel] using abs_add_le (f (p.1 + p.2 • v) - f p.1) (f p.1))
        have h2 : |f (p.1 + p.2 • v) - f p.1| ≤
            |f (p.1 + p.2 • v) - f p.1 - ⟪g, p.2 • v⟫_ℝ| + |⟪g, p.2 • v⟫_ℝ| := by
          simpa [sub_add_cancel] using
            abs_add_le (f (p.1 + p.2 • v) - f p.1 - ⟪g, p.2 • v⟫_ℝ) (⟪g, p.2 • v⟫_ℝ)
        have h3 : |⟪g, p.2 • v⟫_ℝ| = p.2 * |⟪g, v⟫_ℝ| := by
          rw [inner_smul_right, abs_mul, abs_of_pos ht0]
        have hδε : δ * ‖v‖ ≤ ε := by
          dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
        rw [div_le_iff₀ ht0]
        calc |f (p.1 + p.2 • v)| - |f p.1|
            ≤ δ * p.2 * ‖v‖ + p.2 * |⟪g, v⟫_ℝ| := by linarith
          _ = p.2 * (|⟪g, v⟫_ℝ| + δ * ‖v‖) := by ring
          _ ≤ p.2 * (|⟪g, v⟫_ℝ| + ε) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
          _ = (|⟪g, v⟫_ℝ| + ε) * p.2 := by ring
      exact EReal.coe_le_coe_iff.2 hquot
    have hdir_le : VariationalAnalysis.clarkeDirDeriv (fun y ↦ |f y|) x v ≤
        ((|⟪g, v⟫_ℝ| + ε : ℝ) : EReal) := by
      rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq]
      exact sInf_le hle_ev
    exact EReal.coe_le_coe_iff.1 ((hu v).trans hdir_le)
  rcases eq_or_ne g 0 with rfl | hg
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [zero_smul]
    have h0 : ⟪u, u⟫_ℝ ≤ 0 := by simpa using hdir u
    exact inner_self_eq_zero.1 (le_antisymm h0 real_inner_self_nonneg)
  · have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg)
    let s : ℝ := ⟪u, g⟫_ℝ / ‖g‖ ^ 2
    have hker : ∀ v : H, ⟪g, v⟫_ℝ = 0 → ⟪u, v⟫_ℝ = 0 := fun v hv ↦ by
      have hpos := hdir v
      have hneg := hdir (-v)
      rw [hv, abs_zero] at hpos
      rw [inner_neg_right, inner_neg_right, hv, neg_zero, abs_zero] at hneg
      linarith
    have hu_eq : u = s • g := by
      let w : H := u - s • g
      have hw_g : ⟪g, w⟫_ℝ = 0 := by
        dsimp [w, s]
        rw [inner_sub_right, inner_smul_right, real_inner_comm g u, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hg_pos.ne', sub_self]
      have hw_u : ⟪u, w⟫_ℝ = 0 := hker w hw_g
      have hw_self : ⟪w, w⟫_ℝ = 0 := by
        calc ⟪w, w⟫_ℝ
            = ⟪u, w⟫_ℝ - s * ⟪g, w⟫_ℝ := by
                dsimp [w]; rw [inner_sub_left, real_inner_smul_left]
          _ = 0 := by rw [hw_u, hw_g, mul_zero, sub_zero]
      exact sub_eq_zero.1 (inner_self_eq_zero.1 hw_self)
    have hs_abs : |s| ≤ 1 := by
      have h1 := hdir g
      have h2 := hdir (-g)
      rw [hu_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, abs_of_pos hg_pos] at h1
      rw [hu_eq, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
        inner_neg_right, real_inner_self_eq_norm_sq, abs_neg, abs_of_pos hg_pos] at h2
      have h1' : s ≤ 1 := by
        rw [← div_self hg_pos.ne']
        exact (le_div_iff₀ hg_pos).2 h1
      have h2' : -1 ≤ s := by
        have hneg_le : -s ≤ 1 := by
          rw [← div_self hg_pos.ne']
          exact (le_div_iff₀ hg_pos).2 (by linarith)
        linarith
      exact abs_le.2 ⟨h2', h1'⟩
    exact ⟨s, abs_le.1 hs_abs, hu_eq⟩

private lemma clarkeGradSubdiff_finset_sum_subset {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) (f : ι → H → ℝ) (x : H)
    (hf : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (f i) x) :
    VariationalAnalysis.clarkeGradSubdiff (fun y ↦ ∑ i ∈ s, f i y) x ⊆
      {u | ∃ g : ι → H, (∀ i ∈ s, g i ∈ VariationalAnalysis.clarkeGradSubdiff (f i) x) ∧
        u = ∑ i ∈ s, g i} := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro _ u hu
      simp only [Finset.sum_empty, VariationalAnalysis.clarkeGradSubdiff_const,
        Set.mem_singleton_iff] at hu
      exact ⟨fun _ ↦ 0, fun _ hi ↦ absurd hi (Finset.notMem_empty _), hu⟩
  | @insert a t ha ih =>
      intro hlip u hu
      have hlip_a : VariationalAnalysis.IsLocallyLipschitzAt (f a) x :=
        hlip a (Finset.mem_insert_self a t)
      have hlip_t : ∀ i ∈ t, VariationalAnalysis.IsLocallyLipschitzAt (f i) x :=
        fun i hi ↦ hlip i (Finset.mem_insert_of_mem hi)
      have hlip_sum : VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ ∑ i ∈ t, f i y) x := by
        clear hu ih
        have hgen : ∀ s₀ : Finset ι,
            (∀ i ∈ s₀, VariationalAnalysis.IsLocallyLipschitzAt (f i) x) →
            VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ ∑ i ∈ s₀, f i y) x := by
          intro s₀ hs₀
          induction s₀ using Finset.induction_on with
          | empty =>
              simp only [Finset.sum_empty]
              exact ⟨0, le_rfl, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by simp⟩
          | @insert b u hb ihu =>
              have h1 := hs₀ b (Finset.mem_insert_self b u)
              have h2 := ihu (fun i hi ↦ hs₀ i (Finset.mem_insert_of_mem hi))
              have hsum_bu : (fun y ↦ ∑ i ∈ insert b u, f i y) =
                  f b + fun y ↦ ∑ i ∈ u, f i y := by
                ext y; simp [Finset.sum_insert hb]
              rw [hsum_bu]
              exact h1.add h2
        exact hgen t hlip_t
      have hfun_eq : (fun y ↦ ∑ i ∈ insert a t, f i y) = f a + (fun y ↦ ∑ i ∈ t, f i y) := by
        ext y; simp [Finset.sum_insert ha]
      rw [hfun_eq] at hu
      obtain ⟨ga, hga, gt, hgt, hsum⟩ :=
        Set.mem_add.1 (VariationalAnalysis.clarkeGradSubdiff_add_subset hlip_a hlip_sum hu)
      obtain ⟨gfun, hgfun, hgt_eq⟩ := ih hlip_t hgt
      refine ⟨Function.update gfun a ga, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hit
        · simpa using hga
        · have hne : i ≠ a := fun h ↦ ha (h ▸ hit)
          simpa [hne] using hgfun i hit
      · rw [Finset.sum_insert ha, Function.update_self, ← hsum, hgt_eq]
        have hcongr : ∑ i ∈ t, Function.update gfun a ga i = ∑ i ∈ t, gfun i := by
          refine Finset.sum_congr rfl fun i hit ↦ ?_
          have hne : i ≠ a := fun h ↦ ha (h ▸ hit)
          simp [hne]
        rw [hcongr]

/-- **Calmness implies Clarke KKT necessity** (`Twostage.tex:327-346`): if `P` is calm at `xBar`,
`P.r` is locally Lipschitz at `xBar`, and each `c_j` is `C^1` at `xBar`, then
`P.IsClarkeKKTPoint xBar`. -/
theorem isClarkeKKTPoint_of_isCalmAt {n m : ℕ} (P : BoxEqProblem n m)
    {xBar : EuclideanSpace ℝ (Fin n)} (hcalm : P.IsCalmAt xBar)
    (hr : VariationalAnalysis.IsLocallyLipschitzAt P.r xBar)
    (hc : ∀ j : Fin m, ContDiffAt ℝ 1 (fun x ↦ P.c x j) xBar) :
    P.IsClarkeKKTPoint xBar := by
  obtain ⟨hfeas, M, hM, hmin⟩ := hcalm
  have hsum_abs_lip : VariationalAnalysis.IsLocallyLipschitzAt
      (fun x ↦ ∑ j : Fin m, |P.c x j|) xBar :=
    isLocallyLipschitzAt_finset_sum_abs P hc
  let pen : EuclideanSpace ℝ (Fin n) → ℝ := M • fun x ↦ ∑ j : Fin m, |P.c x j|
  have hpen_eq : ∀ x, pen x = M * Matrix.vecL1Norm (P.c x) := fun x ↦ by
    simp [pen, Matrix.vecL1Norm_def]
  have hpen_lip : VariationalAnalysis.IsLocallyLipschitzAt pen xBar := by
    obtain ⟨K, hK0, U, hU, hK⟩ := hsum_abs_lip
    refine ⟨M * K, mul_nonneg hM hK0, U, hU, fun y hy z hz ↦ ?_⟩
    rw [hpen_eq, hpen_eq, Matrix.vecL1Norm_def, Matrix.vecL1Norm_def, ← mul_sub, abs_mul,
      abs_of_nonneg hM, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK y hy z hz) hM
  have hloc_min : IsLocalMinOn (P.r + pen) (zeroBox P.xUpper) xBar := by
    rw [IsLocalMinOn, IsMinFilter]
    filter_upwards [hmin] with x hx
    change P.r xBar + pen xBar ≤ P.r x + pen x
    rw [hpen_eq, hpen_eq, hfeas.1]
    simpa [Matrix.vecL1Norm_zero] using hx
  have hfermat :=
    VariationalAnalysis.zero_mem_clarkeGradSubdiff_add_convexNormalCone_of_isLocalMinOn
      (convex_zeroBox P.xUpper) hfeas.2 (hr.add hpen_lip) hloc_min
  obtain ⟨gsum, hgsum, vnorm, hvnorm, hadd0⟩ := Set.mem_add.1 hfermat
  obtain ⟨gr, hgr, gpen, hgpen, hgsum_eq⟩ :=
    Set.mem_add.1 (VariationalAnalysis.clarkeGradSubdiff_add_subset hr hpen_lip hgsum)
  dsimp only [pen] at hgpen
  rw [VariationalAnalysis.clarkeGradSubdiff_smul hsum_abs_lip M] at hgpen
  obtain ⟨w, hw, rfl⟩ := hgpen
  obtain ⟨gj, hgj, hw_eq⟩ := clarkeGradSubdiff_finset_sum_subset Finset.univ
    (fun j x ↦ |P.c x j|) xBar (fun j _ ↦
      isLocallyLipschitzAt_abs_of_strictFDeriv (hasStrictFDerivAt_innerSL_gradient (hc j))) hw
  have hs_ex : ∀ j : Fin m, ∃ s ∈ Set.Icc (-1 : ℝ) 1,
      gj j = s • ∇ (fun x ↦ P.c x j) xBar := fun j ↦
    mem_clarkeGradSubdiff_abs_subset (hasStrictFDerivAt_innerSL_gradient (hc j))
      (hgj j (Finset.mem_univ j))
  choose s _ hgj_eq using hs_ex
  obtain ⟨_, zetaL, zetaU, hvnorm_eq, hzeta_nn, hzetaU_comp, hzetaL_comp⟩ :=
    mem_convexNormalCone_box_iff.1 hvnorm
  let lam : Fin m → ℝ := fun j ↦ M * s j
  refine ⟨lam, zetaL, zetaU, ⟨gr, hgr, ?_⟩, hzetaU_comp, fun i ↦ ?_,
    fun j ↦ congr_fun hfeas.1 j, fun j ↦ by simp [congr_fun hfeas.1 j], fun i ↦ ?_⟩
  · have hlam_sum : ∑ j : Fin m, lam j • ∇ (fun x ↦ P.c x j) xBar = M • w := by
      rw [hw_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hgj_eq j, smul_smul]
    rw [hlam_sum]
    have hgsum_w : gr + M • w = gsum := hgsum_eq
    have hsub : gr + M • w + (zetaU - zetaL) = 0 := by
      rw [hgsum_w, ← hvnorm_eq, hadd0]
    rw [← hsub]; abel
  · simpa using hzetaL_comp i
  · exact ⟨(hzeta_nn i).1, (hzeta_nn i).2, sub_nonneg.2 (hfeas.2 i).2, (hfeas.2 i).1⟩

/-- **LICQ implies calmness** (`Twostage.tex:329-331`): if `xBar` is a local minimizer on
`P.feasibleSet` where `P.r` is locally Lipschitz, each `c_j` is `C^1`, and `P.toNonlinearProgram`
satisfies LICQ at `xBar`, then `P.IsCalmAt xBar`. -/
theorem isCalmAt_of_isLocalMinOn_hasLICQ {n m : ℕ} (P : BoxEqProblem n m)
    {xBar : EuclideanSpace ℝ (Fin n)} (hmin : IsLocalMinOn P.r P.feasibleSet xBar)
    (hfeas : P.IsFeasible xBar)
    (hr : VariationalAnalysis.IsLocallyLipschitzAt P.r xBar)
    (hc : ∀ j : Fin m, ContDiffAt ℝ 1 (fun x ↦ P.c x j) xBar)
    (hlicq : P.toNonlinearProgram.HasLICQ xBar) :
    P.IsCalmAt xBar := by
  classical
  refine ⟨hfeas, ?_⟩
  let E := EuclideanSpace ℝ (Fin n)
  let A := {s : Fin n ⊕ Fin n // P.toNonlinearProgram.ineqCon s xBar = 0}
  let F : E → (Fin m ⊕ A → ℝ) := fun z w ↦
    match w with
    | Sum.inl j => P.c z j
    | Sum.inr k => P.toNonlinearProgram.ineqCon k.1 z
  let DF : E →L[ℝ] (Fin m ⊕ A → ℝ) := ContinuousLinearMap.pi
    (Sum.elim (fun j : Fin m ↦ fderiv ℝ (fun x ↦ P.c x j) xBar)
      (fun k : A ↦ fderiv ℝ (P.toNonlinearProgram.ineqCon k.1) xBar))
  have hstrict_ineq : ∀ s : Fin n ⊕ Fin n,
      HasStrictFDerivAt (P.toNonlinearProgram.ineqCon s)
        (fderiv ℝ (P.toNonlinearProgram.ineqCon s) xBar) xBar := fun s ↦ by
    cases s with
    | inl i =>
        have hs : HasStrictFDerivAt (fun y : E ↦ y i)
            (EuclideanSpace.proj (𝕜 := ℝ) i) xBar := hasStrictFDerivAt_eucCoord i xBar
        have heq : (fun y : E ↦ y i) = P.toNonlinearProgram.ineqCon (Sum.inl i) := rfl
        rw [heq] at hs
        rwa [hs.hasFDerivAt.fderiv]
    | inr i =>
        have hs : HasStrictFDerivAt (fun y : E ↦ P.xUpper i - y i)
            (-(EuclideanSpace.proj (𝕜 := ℝ) i)) xBar := by
          convert (hasStrictFDerivAt_const (P.xUpper i) xBar).sub
            (hasStrictFDerivAt_eucCoord i xBar) using 1
          simp
        have heq : (fun y : E ↦ P.xUpper i - y i) = P.toNonlinearProgram.ineqCon (Sum.inr i) := rfl
        rw [heq] at hs
        rwa [hs.hasFDerivAt.fderiv]
  have hF_strict : HasStrictFDerivAt F DF xBar :=
    hasStrictFDerivAt_pi.2 fun w ↦ match w with
      | Sum.inl j => (hc j).hasStrictFDerivAt_fderiv one_ne_zero
      | Sum.inr k => hstrict_ineq k.1
  have hDF_surj : Function.Surjective DF := by
    have hrange : DF.range = ⊤ := (P.toNonlinearProgram.hasLICQ_iff_range_eq_top xBar).1 hlicq
    exact LinearMap.range_eq_top.1 hrange
  have hreg : VariationalAnalysis.IsMetricallyRegularAt F xBar :=
    VariationalAnalysis.isMetricallyRegularAt_of_hasStrictFDerivAt_surjective hF_strict hDF_surj
  obtain ⟨κ, hκ, U, hU, V, hV, Hreg⟩ := hreg
  obtain ⟨Kr, hKr0, Ur, hUr, hrlip⟩ := hr
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem hU (Filter.inter_mem hUr
      (Filter.inter_mem
        (by
          rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
          exact hmin)
        (hF_strict.continuousAt.preimage_mem_nhds hV))))
  have hinact_pos : ∀ s : Fin n ⊕ Fin n, s ∉ P.toNonlinearProgram.activeSet xBar →
      0 < P.toNonlinearProgram.ineqCon s xBar := by
    intro s hs
    have hfeas_nlp : P.toNonlinearProgram.IsFeasible xBar :=
      (P.toNonlinearProgram_isFeasible_iff xBar).2 hfeas
    exact hfeas_nlp.ineqCon_pos_of_not_mem_activeSet hs
  have hinact_nhds : ∀ᶠ z in 𝓝 xBar,
      ∀ s : Fin n ⊕ Fin n, P.toNonlinearProgram.ineqCon s xBar ≠ 0 →
        0 ≤ P.toNonlinearProgram.ineqCon s z := by
    refine Filter.eventually_all.2 fun s ↦ ?_
    by_cases hs : P.toNonlinearProgram.ineqCon s xBar = 0
    · exact Eventually.of_forall fun _ hne ↦ absurd hs hne
    · have hcont : ContinuousAt (P.toNonlinearProgram.ineqCon s) xBar :=
        (hstrict_ineq s).continuousAt
      filter_upwards [hcont.eventually (Ioi_mem_nhds (hinact_pos s hs))] with z hz _
      exact hz.le
  obtain ⟨δ₁, hδ₁, hball_inact⟩ := Metric.mem_nhds_iff.1 hinact_nhds
  let ρ : ℝ := min (δ / 2) (δ₁ / 2)
  have hρ : 0 < ρ := lt_min (half_pos hδ) (half_pos hδ₁)
  have hball_target : ∀ᶠ x in 𝓝 xBar,
      (fun w : Fin m ⊕ A ↦ match w with
        | Sum.inl _ => (0 : ℝ)
        | Sum.inr k => P.toNonlinearProgram.ineqCon k.1 x) ∈ V := by
    have hcont_t : ContinuousAt (fun x : E ↦ fun w : Fin m ⊕ A ↦
        match w with
        | Sum.inl _ => (0 : ℝ)
        | Sum.inr k => P.toNonlinearProgram.ineqCon k.1 x) xBar := by
      refine continuousAt_pi.2 fun w ↦ match w with
        | Sum.inl _ => continuousAt_const
        | Sum.inr k => (hstrict_ineq k.1).continuousAt
    have htx : (fun w : Fin m ⊕ A ↦ match w with
        | Sum.inl _ => (0 : ℝ)
        | Sum.inr k => P.toNonlinearProgram.ineqCon k.1 xBar) = F xBar := by
      funext w
      cases w with
      | inl j => exact (congr_fun hfeas.1 j).symm
      | inr k => rfl
    rw [← htx] at hV
    exact hcont_t.preimage_mem_nhds hV
  have hsmall_dist : ∀ᶠ x in 𝓝 xBar,
      κ * Matrix.vecL1Norm (P.c x) < ρ := by
    have hcont_c : ContinuousAt (fun x : E ↦ κ * Matrix.vecL1Norm (P.c x)) xBar := by
      refine continuousAt_const.mul ?_
      change ContinuousAt (fun x : E ↦ ∑ j : Fin m, |P.c x j|) xBar
      exact tendsto_finsetSum Finset.univ fun j _ ↦
        continuous_abs.continuousAt.comp (hc j).continuousAt
    have hc0 : (fun x : E ↦ κ * Matrix.vecL1Norm (P.c x)) xBar = 0 := by
      change κ * Matrix.vecL1Norm (P.c xBar) = 0
      rw [hfeas.1, Matrix.vecL1Norm_zero, mul_zero]
    exact hcont_c.eventually (by rw [hc0]; exact Iio_mem_nhds hρ)
  refine ⟨Kr * κ, mul_nonneg hKr0 hκ.le, ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds xBar hρ, hball_target, hsmall_dist] with
    x hx_ball hxV hxsmall hx_box
  let y : Fin m ⊕ A → ℝ := fun w ↦
    match w with
    | Sum.inl _ => 0
    | Sum.inr k => P.toNonlinearProgram.ineqCon k.1 x
  have hx_ball_δ : x ∈ Metric.ball xBar δ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hδ.le)) hx_ball
  have hx_U : x ∈ U := (hball_sub hx_ball_δ).1
  have hx_Ur : x ∈ Ur := (hball_sub hx_ball_δ).2.1
  obtain ⟨z, hzF, hz_dist⟩ := Hreg x hx_U y hxV
  have hy_diff_norm : ‖y - F x‖ ≤ Matrix.vecL1Norm (P.c x) := by
    refine (pi_norm_le_iff_of_nonneg (Matrix.vecL1Norm_nonneg _)).2 fun w ↦ ?_
    cases w with
    | inl j =>
        change |0 - P.c x j| ≤ Matrix.vecL1Norm (P.c x)
        rw [zero_sub, abs_neg, Matrix.vecL1Norm_def]
        exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (P.c x k)) (Finset.mem_univ j)
    | inr k =>
        change |P.toNonlinearProgram.ineqCon k.1 x - P.toNonlinearProgram.ineqCon k.1 x| ≤ _
        rw [sub_self, abs_zero]
        exact Matrix.vecL1Norm_nonneg _
  have hz_x_norm : ‖z - x‖ ≤ κ * Matrix.vecL1Norm (P.c x) :=
    hz_dist.trans (mul_le_mul_of_nonneg_left hy_diff_norm hκ.le)
  have hz_ball_δ : z ∈ Metric.ball xBar δ := by
    rw [Metric.mem_ball, dist_eq_norm, show z - xBar = (z - x) + (x - xBar) by abel]
    have hx_half : ‖x - xBar‖ < δ / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        (Metric.mem_ball.1 hx_ball).trans_le (min_le_left _ _)
    have hρ_le : ρ ≤ δ / 2 := min_le_left _ _
    have hsum1 : ‖z - x‖ + ‖x - xBar‖ < ρ + δ / 2 := by linarith
    have hsum2 : ρ + δ / 2 ≤ δ / 2 + δ / 2 := by linarith
    exact (norm_add_le _ _).trans_lt ((hsum1.trans_le hsum2).trans_eq (add_halves δ))
  have hz_ball_δ₁ : z ∈ Metric.ball xBar δ₁ := by
    rw [Metric.mem_ball, dist_eq_norm, show z - xBar = (z - x) + (x - xBar) by abel]
    have hx_half : ‖x - xBar‖ < δ₁ / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        (Metric.mem_ball.1 hx_ball).trans_le (min_le_right _ _)
    have hρ_le : ρ ≤ δ₁ / 2 := min_le_right _ _
    have hsum1 : ‖z - x‖ + ‖x - xBar‖ < ρ + δ₁ / 2 := by linarith
    have hsum2 : ρ + δ₁ / 2 ≤ δ₁ / 2 + δ₁ / 2 := by linarith
    exact (norm_add_le _ _).trans_lt ((hsum1.trans_le hsum2).trans_eq (add_halves δ₁))
  have hz_feas : z ∈ P.feasibleSet := by
    rw [mem_feasibleSet_iff, ← toNonlinearProgram_isFeasible_iff, NonlinearProgram.isFeasible_iff]
    refine ⟨fun j ↦ ?_, fun s ↦ ?_⟩
    · exact congr_fun hzF (Sum.inl j)
    · by_cases hs : P.toNonlinearProgram.ineqCon s xBar = 0
      · have hs_eq := congr_fun hzF (Sum.inr ⟨s, hs⟩)
        change P.toNonlinearProgram.ineqCon s z = P.toNonlinearProgram.ineqCon s x at hs_eq
        rw [hs_eq]
        cases s with
        | inl i => exact (hx_box i).1
        | inr i => exact sub_nonneg.2 (hx_box i).2
      · exact hball_inact hz_ball_δ₁ s hs
  have hz_Ur : z ∈ Ur := (hball_sub hz_ball_δ).2.1
  have hz_min : P.r xBar ≤ P.r z := (hball_sub hz_ball_δ).2.2.1 hz_feas
  have hdiff_r : P.r z - P.r x ≤ Kr * ‖z - x‖ := (le_abs_self _).trans (hrlip z hz_Ur x hx_Ur)
  have hkr_le : Kr * ‖z - x‖ ≤ Kr * (κ * Matrix.vecL1Norm (P.c x)) :=
    mul_le_mul_of_nonneg_left hz_x_norm hKr0
  calc P.r xBar
      ≤ P.r z := hz_min
    _ ≤ P.r x + Kr * ‖z - x‖ := by linarith
    _ ≤ P.r x + Kr * (κ * Matrix.vecL1Norm (P.c x)) := by linarith
    _ = P.r x + (Kr * κ) * Matrix.vecL1Norm (P.c x) := by ring

/-- **LICQ implies Clarke KKT necessity** (`Twostage.tex:329-346`): combines
`isCalmAt_of_isLocalMinOn_hasLICQ` and `isClarkeKKTPoint_of_isCalmAt`. -/
theorem isClarkeKKTPoint_of_isLocalMinOn_hasLICQ {n m : ℕ} (P : BoxEqProblem n m)
    {xBar : EuclideanSpace ℝ (Fin n)} (hmin : IsLocalMinOn P.r P.feasibleSet xBar)
    (hfeas : P.IsFeasible xBar)
    (hr : VariationalAnalysis.IsLocallyLipschitzAt P.r xBar)
    (hc : ∀ j : Fin m, ContDiffAt ℝ 1 (fun x ↦ P.c x j) xBar)
    (hlicq : P.toNonlinearProgram.HasLICQ xBar) :
    P.IsClarkeKKTPoint xBar :=
  P.isClarkeKKTPoint_of_isCalmAt
    (P.isCalmAt_of_isLocalMinOn_hasLICQ hmin hfeas hr hc hlicq) hr hc

end BoxEqProblem

end Papers.arxiv_2204_09631
