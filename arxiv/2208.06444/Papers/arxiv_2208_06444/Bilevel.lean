module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Grübel, Richard Krug, Martin Schmidt,
   Winnifried Wollner, "A Successive Linear Relaxation Method for MINLPs with Multivariate
   Lipschitz Continuous Nonlinearities", arXiv:2208.06444 (v1), https://arxiv.org/abs/2208.06444.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import Mathlib.Algebra.Order.Star.Real

/-!
# Nonlinear Bilevel Quadratic Problems and Hoffman-Based Lipschitz Bounds

Formalization under standard Lean axioms of the nonlinear optimistic bilevel quadratic program
application and implementation theory from `arXiv:2208.06444v1`: convex-quadratic upper levels
coupled with parameterized possibly indefinite quadratic lower levels, optimal-value function
reformulations, tight gradient-norm Lipschitz constants on compact boxes, the parameterized
Hoffman error bound for lower-level polyhedra, global Lipschitz continuity of $\varphi$, slow
versus fast Lipschitz bounds, bilinear lower-level reformulations, box filtering, tighter bilinear
Lipschitz bounds $L_F$ on box-constrained lower levels, bilevel Big-$M$ bounds, and a concrete
$2 \times 2$ indefinite witness.

## Main declarations

* `Papers.arxiv_2208_06444.eucNorm`, `Papers.arxiv_2208_06444.eucOpNorm`,
  `Papers.arxiv_2208_06444.BilevelQP`, `Papers.arxiv_2208_06444.IsWellPosedBilevelQP`,
  `Papers.arxiv_2208_06444.ulObj`, `Papers.arxiv_2208_06444.llObj`,
  `Papers.arxiv_2208_06444.llFeasibleSet`, `Papers.arxiv_2208_06444.llOptVal`,
  `Papers.arxiv_2208_06444.bilevelProjX`, `Papers.arxiv_2208_06444.bilevelProjY`,
  `Papers.arxiv_2208_06444.HasNonemptyLLPolyhedra`,
  `Papers.arxiv_2208_06444.isBilevelOptimal_iff_isSingleLevelOptimal`,
  `Papers.arxiv_2208_06444.isAuxSingleLevelOptimal_iff_bilevel`: bilevel QP structure and
  single-level equivalences.
* `Papers.arxiv_2208_06444.fastGradBound`, `Papers.arxiv_2208_06444.isLeast_fastGradBound`,
  `Papers.arxiv_2208_06444.hoffman_llFeasibleSet`, `Papers.arxiv_2208_06444.slowGradBound`,
  `Papers.arxiv_2208_06444.abs_llOptVal_sub_le`,
  `Papers.arxiv_2208_06444.exists_lipschitz_llOptVal`,
  `Papers.arxiv_2208_06444.slowGradBound_le_fastGradBound`,
  `Papers.arxiv_2208_06444.reformulateBilinearLL`,
  `Papers.arxiv_2208_06444.bilevelBoxFilter_equiv`,
  `Papers.arxiv_2208_06444.abs_bilinearLLVal_sub_le`, `Papers.arxiv_2208_06444.bilevelBigM`,
  `Papers.arxiv_2208_06444.indefiniteBilevelWitness`: Lipschitz bounds, reductions, and witness.

## Source correspondence

Anchored to `case-study-bilevel.tex`:
* `\eqref{prob:nonlinear-bilevel}`, `\eqref{prob:lower-level}`,
  `\eqref{prob:nonlinear-bilevel-single-level}`,
  `\eqref{prob:nonlinear-bilevel-single-level-reform-to-fit-our-setup}`,
  `\label{ass:compactness_LL}`: `BilevelQP`, `IsWellPosedBilevelQP`, `ulObj`, `llObj`,
  `llFeasibleSet`, `llOptVal`, `bilevelProjX`, `bilevelProjY`, `HasNonemptyLLPolyhedra`,
  `IsBilevelFeasible`, `IsSingleLevelFeasible`, `IsAuxSingleLevelFeasible`, and equivalences.
* `\label{sec:lipsch-cont-prop}`, `\eqref{eq:Lipschitz_constant_f}`,
  `\label{lemma:variant_Hoffman_lemma}`: `fastGradBound`, `isLeast_fastGradBound`,
  `hoffman_llFeasibleSet`, `slowGradBound`, `abs_llOptVal_sub_le`, `exists_lipschitz_llOptVal`.
* `\label{sec:impl-deta}` (`\label{sec:additional-nonlinearities}`,
  `\eqref{eq:tighter_Lipschitz_constant}`): `slowGradBound_le_fastGradBound`,
  `slowGradBound_eq_fastGradBound`, `fSlowGradBound`, `reformulateBilinearLL`,
  `bilevelBoxFilter_equiv`, `bilinearLLObj`, `bilinearLLVal`, `bilinearLipConst`,
  `abs_bilinearLLVal_sub_le`, `bilevelBigM`, `indefiniteBilevelWitness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2208_06444

/-! ### Euclidean 2-norm and matrix operator norm helpers -/

/-- The Euclidean $2$-norm $\|v\|_2$ of a finite real vector `v : ι → ℝ`. -/
def eucNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ‖WithLp.toLp 2 v‖

theorem eucNorm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) : eucNorm v = ‖WithLp.toLp 2 v‖ := rfl

/-- Nonnegativity of `eucNorm`. -/
theorem eucNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ eucNorm v := norm_nonneg _

@[simp, grind =]
theorem eucNorm_zero {ι : Type*} [Fintype ι] : eucNorm (0 : ι → ℝ) = 0 := by simp [eucNorm]

/-- Symmetry of Euclidean distance `eucNorm (u - v) = eucNorm (v - u)`. -/
theorem eucNorm_sub_comm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    eucNorm (u - v) = eucNorm (v - u) := by
  simpa [eucNorm, WithLp.toLp_sub] using norm_sub_rev (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- Triangle inequality for `eucNorm`. -/
theorem eucNorm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    eucNorm (u + v) ≤ eucNorm u + eucNorm v := by
  simpa [eucNorm, WithLp.toLp_add] using norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- Positive homogeneity of `eucNorm`. -/
theorem eucNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    eucNorm (c • v) = |c| * eucNorm v := by
  simpa [eucNorm, WithLp.toLp_smul, Real.norm_eq_abs] using norm_smul c (WithLp.toLp 2 v)

/-- Coordinatewise bound `|v i| ≤ eucNorm v`. -/
theorem abs_apply_le_eucNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) : |v i| ≤ eucNorm v := by
  simpa [eucNorm, Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 v) i

private theorem inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = dotProduct u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Self dot product identity `dotProduct v v = eucNorm v ^ 2`. -/
theorem dotProduct_self_eq_eucNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    dotProduct v v = eucNorm v ^ 2 := by
  rw [← inner_toLp_eq_dotProduct, real_inner_self_eq_norm_sq, eucNorm]

/-- Cauchy–Schwarz inequality `|dotProduct u v| ≤ eucNorm u * eucNorm v`. -/
theorem abs_dotProduct_le_eucNorm_mul {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |dotProduct u v| ≤ eucNorm u * eucNorm v := by
  rw [← inner_toLp_eq_dotProduct]; exact abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private theorem continuous_eucNorm {ι : Type*} [Fintype ι] : Continuous (eucNorm (ι := ι)) :=
  continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))

private def eucLinCLM {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (M : Matrix κ ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

/-- The Euclidean operator $2$-norm $\|M\|_2$ of `M : Matrix κ ι ℝ`. -/
def eucOpNorm {κ ι : Type*} [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) : ℝ :=
  have := Classical.decEq ι; ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖

theorem eucOpNorm_def {κ ι : Type*} [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) :
    eucOpNorm M =
      (have := Classical.decEq ι; ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖) :=
  rfl

@[simp, grind =]
theorem eucOpNorm_eq_norm_toEuclideanLin {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (M : Matrix κ ι ℝ) :
    eucOpNorm M = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ :=
  congrArg (norm : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) → ℝ)
    (show @eucLinCLM κ ι _ _ (Classical.decEq ι) M = @eucLinCLM κ ι _ _ _ M by ext; rfl)

/-- Nonnegativity of `eucOpNorm`. -/
theorem eucOpNorm_nonneg {κ ι : Type*} [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) :
    0 ≤ eucOpNorm M := by rw [eucOpNorm_def]; exact norm_nonneg _

/-- Submultiplicativity bound `eucNorm (M *ᵥ v) ≤ eucOpNorm M * eucNorm v`. -/
theorem eucNorm_mulVec_le {κ ι : Type*} [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) (v : ι → ℝ) :
    eucNorm (M *ᵥ v) ≤ eucOpNorm M * eucNorm v := by
  classical
  simpa [eucOpNorm_eq_norm_toEuclideanLin, eucNorm, eucLinCLM] using
    (eucLinCLM M).le_opNorm (WithLp.toLp 2 v)

/-! ### Optimistic bilevel QP problem, value function, and single-level reformulations -/

/-- An optimistic quadratic-quadratic bilevel program with upper-level dimension `nx`,
lower-level dimension `ny`, `mu` upper-level linear inequalities, and `ml` lower-level linear
inequalities. -/
@[ext]
structure BilevelQP (nx ny mu ml : ℕ) where
  /-- Upper-level quadratic matrix $H_{\mathrm{u}}$ on `x`. -/
  Hu : Matrix (Fin nx) (Fin nx) ℝ
  /-- Upper-level linear cost vector $c_{\mathrm{u}}$ on `x`. -/
  cu : Fin nx → ℝ
  /-- Upper-level quadratic matrix $G_{\mathrm{u}}$ on `y`. -/
  Gu : Matrix (Fin ny) (Fin ny) ℝ
  /-- Upper-level linear cost vector $d_{\mathrm{u}}$ on `y`. -/
  du : Fin ny → ℝ
  /-- Lower-level (possibly indefinite) symmetric quadratic matrix $G_{\mathrm{l}}$ on `y`. -/
  Gl : Matrix (Fin ny) (Fin ny) ℝ
  /-- Lower-level linear cost vector $d_{\mathrm{l}}$ on `y`. -/
  dl : Fin ny → ℝ
  /-- Upper-level constraint matrix $A$ on `x`. -/
  A : Matrix (Fin mu) (Fin nx) ℝ
  /-- Upper-level constraint matrix $B$ on `y`. -/
  B : Matrix (Fin mu) (Fin ny) ℝ
  /-- Upper-level constraint right-hand side vector $a$. -/
  a : Fin mu → ℝ
  /-- Lower-level constraint matrix $C$ on `x`. -/
  C : Matrix (Fin ml) (Fin nx) ℝ
  /-- Lower-level constraint matrix $D$ on `y`. -/
  D : Matrix (Fin ml) (Fin ny) ℝ
  /-- Lower-level constraint right-hand side vector $b$. -/
  b : Fin ml → ℝ
  /-- Lower bound vector $\underline{x}$ on upper-level variables. -/
  xLb : Fin nx → ℝ
  /-- Upper bound vector $\bar{x}$ on upper-level variables. -/
  xUb : Fin nx → ℝ
  /-- Lower bound vector $\underline{y}$ on lower-level variables. -/
  yLb : Fin ny → ℝ
  /-- Upper bound vector $\bar{y}$ on lower-level variables. -/
  yUb : Fin ny → ℝ

section ProblemFormulations

variable {nx ny mu ml : ℕ}

/-- Standing structural conditions on a `BilevelQP`: positive semidefinite $H_{\mathrm{u}}$,
$G_{\mathrm{u}}$, symmetric $G_{\mathrm{l}}$, and consistent bounds $\underline{x} \le \bar{x}$,
$\underline{y} \le \bar{y}$. -/
def IsWellPosedBilevelQP (Q : BilevelQP nx ny mu ml) : Prop :=
  Q.Hu.PosSemidef ∧ Q.Gu.PosSemidef ∧ Q.Gl.IsSymm ∧ Q.xLb ≤ Q.xUb ∧ Q.yLb ≤ Q.yUb

theorem isWellPosedBilevelQP_def (Q : BilevelQP nx ny mu ml) :
    IsWellPosedBilevelQP Q =
      (Q.Hu.PosSemidef ∧ Q.Gu.PosSemidef ∧ Q.Gl.IsSymm ∧ Q.xLb ≤ Q.xUb ∧ Q.yLb ≤ Q.yUb) := rfl

@[simp, grind =]
theorem isWellPosedBilevelQP_iff {Q : BilevelQP nx ny mu ml} :
    IsWellPosedBilevelQP Q ↔
      Q.Hu.PosSemidef ∧ Q.Gu.PosSemidef ∧ Q.Gl.IsSymm ∧ Q.xLb ≤ Q.xUb ∧ Q.yLb ≤ Q.yUb := Iff.rfl

/-- Upper-level quadratic objective
$\frac{1}{2} x^\top H_{\mathrm{u}} x + c_{\mathrm{u}}^\top x +
\frac{1}{2} y^\top G_{\mathrm{u}} y + d_{\mathrm{u}}^\top y$. -/
def ulObj (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct x (Q.Hu *ᵥ x) + dotProduct Q.cu x +
    (1 / 2 : ℝ) * dotProduct y (Q.Gu *ᵥ y) + dotProduct Q.du y

theorem ulObj_def (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    ulObj Q x y = (1 / 2 : ℝ) * dotProduct x (Q.Hu *ᵥ x) + dotProduct Q.cu x +
      (1 / 2 : ℝ) * dotProduct y (Q.Gu *ᵥ y) + dotProduct Q.du y := rfl

@[simp, grind =]
theorem ulObj_apply (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    ulObj Q x y = (1 / 2 : ℝ) * dotProduct x (Q.Hu *ᵥ x) + dotProduct Q.cu x +
      (1 / 2 : ℝ) * dotProduct y (Q.Gu *ᵥ y) + dotProduct Q.du y := rfl

/-- Lower-level quadratic objective
$f(y) = \frac{1}{2} y^\top G_{\mathrm{l}} y + d_{\mathrm{l}}^\top y$. -/
def llObj (Gl : Matrix (Fin ny) (Fin ny) ℝ) (dl : Fin ny → ℝ) (y : Fin ny → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct y (Gl *ᵥ y) + dotProduct dl y

theorem llObj_def (Gl : Matrix (Fin ny) (Fin ny) ℝ) (dl : Fin ny → ℝ) :
    llObj Gl dl = fun y ↦ (1 / 2 : ℝ) * dotProduct y (Gl *ᵥ y) + dotProduct dl y := rfl

@[simp, grind =]
theorem llObj_apply (Gl : Matrix (Fin ny) (Fin ny) ℝ) (dl : Fin ny → ℝ) (y : Fin ny → ℝ) :
    llObj Gl dl y = (1 / 2 : ℝ) * dotProduct y (Gl *ᵥ y) + dotProduct dl y := rfl

private theorem continuous_dotProduct_pair {ι : Type*} [Fintype ι] {α : Type*}
    [TopologicalSpace α] {f g : α → ι → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a ↦ dotProduct (f a) (g a) := by
  rw [show (fun a ↦ dotProduct (f a) (g a)) =
    fun a ↦ ⟪WithLp.toLp 2 (f a), WithLp.toLp 2 (g a)⟫ from funext fun _ ↦
      (inner_toLp_eq_dotProduct _ _).symm]
  exact ((PiLp.continuous_toLp 2 _).comp hf).inner ((PiLp.continuous_toLp 2 _).comp hg)

private theorem continuous_mulVec_const {κ ι : Type*} [Fintype ι] (M : Matrix κ ι ℝ) :
    Continuous fun v : ι → ℝ ↦ M *ᵥ v :=
  continuous_pi fun k ↦ continuous_dotProduct_pair (continuous_const (y := M k)) continuous_id

/-- Continuity of `llObj Gl dl`. -/
theorem continuous_llObj (Gl : Matrix (Fin ny) (Fin ny) ℝ) (dl : Fin ny → ℝ) :
    Continuous (llObj Gl dl) :=
  (continuous_const.mul (continuous_dotProduct_pair continuous_id (continuous_mulVec_const Gl))).add
    (continuous_dotProduct_pair continuous_const continuous_id)

private theorem isCompact_pi_Icc {d : ℕ} (l u : Fin d → ℝ) : IsCompact (Set.Icc l u) := by
  have heq : Set.Icc l u = Set.univ.pi fun i : Fin d ↦ Set.Icc (l i) (u i) := by
    ext v; simp [Set.mem_Icc, Pi.le_def]
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private theorem isClosed_vecLe {α : Type*} [TopologicalSpace α] {m : ℕ}
    {f : α → Fin m → ℝ} (hf : Continuous f) (rhs : Fin m → ℝ) : IsClosed {a : α | f a ≤ rhs} := by
  have heq : {a : α | f a ≤ rhs} = ⋂ k : Fin m, {a : α | f a k ≤ rhs k} := by
    ext a; simp [Pi.le_def]
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_le ((continuous_apply k).comp hf) continuous_const

private theorem exists_min_sInf_on {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : IsCompact S) (hne : S.Nonempty) {g : α → ℝ} (hg : Continuous g) :
    ∃ x ∈ S, IsMinOn g S x ∧ g x = sInf (g '' S) := by
  obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hne hg.continuousOn
  refine ⟨x, hx, hmin, le_antisymm ?_ (csInf_le (hS.image hg).bddBelow ⟨x, hx, rfl⟩)⟩
  exact le_csInf (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hmin hz)

private theorem exists_max_sSup_on {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : IsCompact S) (hne : S.Nonempty) {g : α → ℝ} (hg : Continuous g) :
    ∃ x ∈ S, IsMaxOn g S x ∧ g x = sSup (g '' S) := by
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn hne hg.continuousOn
  refine ⟨x, hx, hmax, le_antisymm (le_csSup (hS.image hg).bddAbove ⟨x, hx, rfl⟩) ?_⟩
  exact csSup_le (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hmax hz)

/-- Parameterized lower-level feasible polyhedron
$\mathcal{T}(x) =
\{y \in \mathbb{R}^{n_y} : C x + D y \le b,\ \underline{y} \le y \le \bar{y}\}$. -/
def llFeasibleSet (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) : Set (Fin ny → ℝ) :=
  {y | Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb}

theorem llFeasibleSet_def (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) :
    llFeasibleSet Q x = {y | Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb} := rfl

@[simp, grind =]
theorem mem_llFeasibleSet_iff {Q : BilevelQP nx ny mu ml} {x : Fin nx → ℝ} {y : Fin ny → ℝ} :
    y ∈ llFeasibleSet Q x ↔ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb := Iff.rfl

/-- Inclusion $\mathcal{T}(x) \subseteq B(\underline{y}, \bar{y})$. -/
theorem llFeasibleSet_subset_Icc (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) :
    llFeasibleSet Q x ⊆ Set.Icc Q.yLb Q.yUb := fun _ hy ↦ ⟨hy.2.1, hy.2.2⟩

/-- Compactness of the lower-level feasible set $\mathcal{T}(x)$ for every $x$. -/
theorem isCompact_llFeasibleSet (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) :
    IsCompact (llFeasibleSet Q x) := by
  have hcl : IsClosed (llFeasibleSet Q x) := by
    have heq : llFeasibleSet Q x =
        {y : Fin ny → ℝ | Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b} ∩ Set.Icc Q.yLb Q.yUb := by
      ext y; simp [llFeasibleSet_def, Set.mem_Icc]
    rw [heq]
    exact (isClosed_vecLe (continuous_const.add (continuous_mulVec_const Q.D)) Q.b).inter
      isClosed_Icc
  exact (isCompact_pi_Icc Q.yLb Q.yUb).of_isClosed_subset hcl (llFeasibleSet_subset_Icc Q x)

/-- Lower-level optimal-value function $\varphi(x) = \inf_{y \in \mathcal{T}(x)} f(y)$. -/
def llOptVal (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) : ℝ :=
  sInf (llObj Q.Gl Q.dl '' llFeasibleSet Q x)

theorem llOptVal_def (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) :
    llOptVal Q x = sInf (llObj Q.Gl Q.dl '' llFeasibleSet Q x) := rfl

/-- Every $y \in \mathcal{T}(x)$ satisfies $\varphi(x) \le f(y)$. -/
theorem llOptVal_le_of_mem {Q : BilevelQP nx ny mu ml} {x : Fin nx → ℝ} {y : Fin ny → ℝ}
    (hy : y ∈ llFeasibleSet Q x) : llOptVal Q x ≤ llObj Q.Gl Q.dl y :=
  csInf_le ((isCompact_llFeasibleSet Q x).image (continuous_llObj Q.Gl Q.dl)).bddBelow ⟨y, hy, rfl⟩

/-- Projection $\mathcal{F}_x$ of the joint linear constraint region onto upper-level space. -/
def bilevelProjX (Q : BilevelQP nx ny mu ml) : Set (Fin nx → ℝ) :=
  {x ∈ Set.Icc Q.xLb Q.xUb | ∃ y : Fin ny → ℝ,
    Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb}

theorem bilevelProjX_def (Q : BilevelQP nx ny mu ml) :
    bilevelProjX Q = {x ∈ Set.Icc Q.xLb Q.xUb | ∃ y : Fin ny → ℝ,
      Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb} := rfl

@[simp, grind =]
theorem mem_bilevelProjX_iff {Q : BilevelQP nx ny mu ml} {x : Fin nx → ℝ} :
    x ∈ bilevelProjX Q ↔ x ∈ Set.Icc Q.xLb Q.xUb ∧ ∃ y : Fin ny → ℝ,
      Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb := Iff.rfl

/-- Projection $\mathcal{F}_y$ of the joint linear constraint region onto lower-level space. -/
def bilevelProjY (Q : BilevelQP nx ny mu ml) : Set (Fin ny → ℝ) :=
  {y ∈ Set.Icc Q.yLb Q.yUb | ∃ x : Fin nx → ℝ,
    Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧ Q.xLb ≤ x ∧ x ≤ Q.xUb}

theorem bilevelProjY_def (Q : BilevelQP nx ny mu ml) :
    bilevelProjY Q = {y ∈ Set.Icc Q.yLb Q.yUb | ∃ x : Fin nx → ℝ,
      Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧ Q.xLb ≤ x ∧ x ≤ Q.xUb} := rfl

@[simp, grind =]
theorem mem_bilevelProjY_iff {Q : BilevelQP nx ny mu ml} {y : Fin ny → ℝ} :
    y ∈ bilevelProjY Q ↔ y ∈ Set.Icc Q.yLb Q.yUb ∧ ∃ x : Fin nx → ℝ,
      Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧ Q.xLb ≤ x ∧ x ≤ Q.xUb := Iff.rfl

/-- Lower-level nonemptiness condition: $\mathcal{T}(x) \neq \emptyset$ for all
$x \in B(\underline{x}, \bar{x})$. -/
def HasNonemptyLLPolyhedra (Q : BilevelQP nx ny mu ml) : Prop :=
  ∀ x ∈ Set.Icc Q.xLb Q.xUb, (llFeasibleSet Q x).Nonempty

theorem hasNonemptyLLPolyhedra_def (Q : BilevelQP nx ny mu ml) :
    HasNonemptyLLPolyhedra Q = ∀ x ∈ Set.Icc Q.xLb Q.xUb, (llFeasibleSet Q x).Nonempty := rfl

@[simp, grind =]
theorem hasNonemptyLLPolyhedra_iff {Q : BilevelQP nx ny mu ml} :
    HasNonemptyLLPolyhedra Q ↔ ∀ x ∈ Set.Icc Q.xLb Q.xUb, (llFeasibleSet Q x).Nonempty := Iff.rfl

/-- Under `HasNonemptyLLPolyhedra Q`, every $x \in B(\underline{x}, \bar{x})$ admits a lower-level
minimizer $y \in \mathcal{T}(x)$ attaining $\varphi(x)$. -/
theorem exists_llMinimizer_of_mem_Icc {Q : BilevelQP nx ny mu ml}
    (hLL : HasNonemptyLLPolyhedra Q) {x : Fin nx → ℝ} (hx : x ∈ Set.Icc Q.xLb Q.xUb) :
    ∃ y ∈ llFeasibleSet Q x,
      IsMinOn (llObj Q.Gl Q.dl) (llFeasibleSet Q x) y ∧ llObj Q.Gl Q.dl y = llOptVal Q x :=
  exists_min_sInf_on (isCompact_llFeasibleSet Q x) (hLL x hx) (continuous_llObj Q.Gl Q.dl)

/-- Feasibility of `(x, y)` for the optimistic bilevel problem. -/
def IsBilevelFeasible (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ) : Prop :=
  Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.xLb ≤ x ∧ x ≤ Q.xUb ∧
    y ∈ llFeasibleSet Q x ∧ IsMinOn (llObj Q.Gl Q.dl) (llFeasibleSet Q x) y

theorem isBilevelFeasible_def (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    IsBilevelFeasible Q x y = (Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.xLb ≤ x ∧ x ≤ Q.xUb ∧
      y ∈ llFeasibleSet Q x ∧ IsMinOn (llObj Q.Gl Q.dl) (llFeasibleSet Q x) y) := rfl

@[simp, grind =]
theorem isBilevelFeasible_iff {Q : BilevelQP nx ny mu ml} {x : Fin nx → ℝ} {y : Fin ny → ℝ} :
    IsBilevelFeasible Q x y ↔ Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.xLb ≤ x ∧ x ≤ Q.xUb ∧
      y ∈ llFeasibleSet Q x ∧ IsMinOn (llObj Q.Gl Q.dl) (llFeasibleSet Q x) y := Iff.rfl

/-- Global optimality of `(x, y)` for the optimistic bilevel problem. -/
def IsBilevelOptimal (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ) : Prop :=
  IsBilevelFeasible Q x y ∧ ∀ x' y', IsBilevelFeasible Q x' y' → ulObj Q x y ≤ ulObj Q x' y'

theorem isBilevelOptimal_def (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    IsBilevelOptimal Q x y = (IsBilevelFeasible Q x y ∧
      ∀ x' y', IsBilevelFeasible Q x' y' → ulObj Q x y ≤ ulObj Q x' y') := rfl

@[simp, grind =]
theorem isBilevelOptimal_iff {Q : BilevelQP nx ny mu ml} {x : Fin nx → ℝ} {y : Fin ny → ℝ} :
    IsBilevelOptimal Q x y ↔ IsBilevelFeasible Q x y ∧
      ∀ x' y', IsBilevelFeasible Q x' y' → ulObj Q x y ≤ ulObj Q x' y' := Iff.rfl

/-- Feasibility of `(x, y)` for the optimal-value single-level reformulation
($f(y) \le \varphi(x)$). -/
def IsSingleLevelFeasible (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ) : Prop :=
  Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧
    Q.xLb ≤ x ∧ x ≤ Q.xUb ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb ∧ llObj Q.Gl Q.dl y ≤ llOptVal Q x

theorem isSingleLevelFeasible_def (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    IsSingleLevelFeasible Q x y = (Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧
      Q.xLb ≤ x ∧ x ≤ Q.xUb ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb ∧ llObj Q.Gl Q.dl y ≤ llOptVal Q x) := rfl

@[simp, grind =]
theorem isSingleLevelFeasible_iff {Q : BilevelQP nx ny mu ml} {x : Fin nx → ℝ} {y : Fin ny → ℝ} :
    IsSingleLevelFeasible Q x y ↔ Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧
      Q.xLb ≤ x ∧ x ≤ Q.xUb ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb ∧ llObj Q.Gl Q.dl y ≤ llOptVal Q x := Iff.rfl

/-- Global optimality of `(x, y)` for the single-level value-function problem. -/
def IsSingleLevelOptimal (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ) : Prop :=
  IsSingleLevelFeasible Q x y ∧
    ∀ x' y', IsSingleLevelFeasible Q x' y' → ulObj Q x y ≤ ulObj Q x' y'

theorem isSingleLevelOptimal_def (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    IsSingleLevelOptimal Q x y = (IsSingleLevelFeasible Q x y ∧
      ∀ x' y', IsSingleLevelFeasible Q x' y' → ulObj Q x y ≤ ulObj Q x' y') := rfl

@[simp, grind =]
theorem isSingleLevelOptimal_iff {Q : BilevelQP nx ny mu ml} {x : Fin nx → ℝ} {y : Fin ny → ℝ} :
    IsSingleLevelOptimal Q x y ↔ IsSingleLevelFeasible Q x y ∧
      ∀ x' y', IsSingleLevelFeasible Q x' y' → ulObj Q x y ≤ ulObj Q x' y' := Iff.rfl

/-- Feasibility of `(x, y, η₁, η₂)` for the auxiliary-variable single-level reformulation with
$\eta_2 - \eta_1 \le 0$, $\varphi(x) = \eta_1$, and $f(y) = \eta_2$. -/
def IsAuxSingleLevelFeasible (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (η₁ η₂ : ℝ) : Prop :=
  Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧
    Q.xLb ≤ x ∧ x ≤ Q.xUb ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb ∧
    η₂ - η₁ ≤ 0 ∧ llOptVal Q x = η₁ ∧ llObj Q.Gl Q.dl y = η₂

theorem isAuxSingleLevelFeasible_def (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (η₁ η₂ : ℝ) :
    IsAuxSingleLevelFeasible Q x y η₁ η₂ =
      (Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧
        Q.xLb ≤ x ∧ x ≤ Q.xUb ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb ∧
        η₂ - η₁ ≤ 0 ∧ llOptVal Q x = η₁ ∧ llObj Q.Gl Q.dl y = η₂) := rfl

@[simp, grind =]
theorem isAuxSingleLevelFeasible_iff {Q : BilevelQP nx ny mu ml} {x : Fin nx → ℝ} {y : Fin ny → ℝ}
    {η₁ η₂ : ℝ} :
    IsAuxSingleLevelFeasible Q x y η₁ η₂ ↔
      Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧
        Q.xLb ≤ x ∧ x ≤ Q.xUb ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb ∧
        η₂ - η₁ ≤ 0 ∧ llOptVal Q x = η₁ ∧ llObj Q.Gl Q.dl y = η₂ := Iff.rfl

/-- Global optimality of `(x, y, η₁, η₂)` for the auxiliary-variable single-level reformulation. -/
def IsAuxSingleLevelOptimal (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (η₁ η₂ : ℝ) : Prop :=
  IsAuxSingleLevelFeasible Q x y η₁ η₂ ∧
    ∀ x' y' η₁' η₂', IsAuxSingleLevelFeasible Q x' y' η₁' η₂' → ulObj Q x y ≤ ulObj Q x' y'

theorem isAuxSingleLevelOptimal_def (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (η₁ η₂ : ℝ) :
    IsAuxSingleLevelOptimal Q x y η₁ η₂ = (IsAuxSingleLevelFeasible Q x y η₁ η₂ ∧
      ∀ x' y' η₁' η₂', IsAuxSingleLevelFeasible Q x' y' η₁' η₂' → ulObj Q x y ≤ ulObj Q x' y') :=
  rfl

@[simp, grind =]
theorem isAuxSingleLevelOptimal_iff {Q : BilevelQP nx ny mu ml} {x : Fin nx → ℝ} {y : Fin ny → ℝ}
    {η₁ η₂ : ℝ} :
    IsAuxSingleLevelOptimal Q x y η₁ η₂ ↔ IsAuxSingleLevelFeasible Q x y η₁ η₂ ∧
      ∀ x' y' η₁' η₂', IsAuxSingleLevelFeasible Q x' y' η₁' η₂' → ulObj Q x y ≤ ulObj Q x' y' :=
  Iff.rfl

/-- Equivalence between optimistic bilevel feasibility and optimal-value single-level
feasibility. -/
theorem isBilevelFeasible_iff_isSingleLevelFeasible {Q : BilevelQP nx ny mu ml}
    {x : Fin nx → ℝ} {y : Fin ny → ℝ} :
    IsBilevelFeasible Q x y ↔ IsSingleLevelFeasible Q x y :=
  ⟨fun ⟨hA, hx1, hx2, hy, hmin⟩ ↦ ⟨hA, hy.1, hx1, hx2, hy.2.1, hy.2.2,
      le_csInf ⟨llObj Q.Gl Q.dl y, y, hy, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hmin hz)⟩,
    fun ⟨hA, hC, hx1, hx2, hy1, hy2, hval⟩ ↦
      ⟨hA, hx1, hx2, ⟨hC, hy1, hy2⟩, fun _ hz ↦ hval.trans (llOptVal_le_of_mem hz)⟩⟩

/-- Equivalence between optimistic bilevel optimality and optimal-value single-level optimality. -/
theorem isBilevelOptimal_iff_isSingleLevelOptimal {Q : BilevelQP nx ny mu ml}
    {x : Fin nx → ℝ} {y : Fin ny → ℝ} :
    IsBilevelOptimal Q x y ↔ IsSingleLevelOptimal Q x y := by
  simp only [IsBilevelOptimal, IsSingleLevelOptimal, isBilevelFeasible_iff_isSingleLevelFeasible]

/-- Exact characterization of auxiliary single-level feasibility via bilevel feasibility and
$\eta_1 = \varphi(x)$, $\eta_2 = f(y)$. -/
theorem isAuxSingleLevelFeasible_iff_bilevel {Q : BilevelQP nx ny mu ml}
    {x : Fin nx → ℝ} {y : Fin ny → ℝ} {η₁ η₂ : ℝ} :
    IsAuxSingleLevelFeasible Q x y η₁ η₂ ↔
      IsBilevelFeasible Q x y ∧ η₁ = llOptVal Q x ∧ η₂ = llObj Q.Gl Q.dl y := by
  rw [isBilevelFeasible_iff_isSingleLevelFeasible]
  exact ⟨fun ⟨hA, hC, hx1, hx2, hy1, hy2, hη, h1, h2⟩ ↦
      ⟨⟨hA, hC, hx1, hx2, hy1, hy2, by linarith⟩, h1.symm, h2.symm⟩,
    fun ⟨⟨hA, hC, hx1, hx2, hy1, hy2, hle⟩, h1, h2⟩ ↦
      ⟨hA, hC, hx1, hx2, hy1, hy2, by linarith, h1.symm, h2.symm⟩⟩

/-- Projection bijection between auxiliary single-level feasible solutions and bilevel feasible
solutions. -/
theorem exists_isAuxSingleLevelFeasible_iff {Q : BilevelQP nx ny mu ml}
    {x : Fin nx → ℝ} {y : Fin ny → ℝ} :
    (∃ η₁ η₂, IsAuxSingleLevelFeasible Q x y η₁ η₂) ↔ IsBilevelFeasible Q x y :=
  ⟨fun ⟨_, _, h⟩ ↦ (isAuxSingleLevelFeasible_iff_bilevel.mp h).1,
    fun h ↦ ⟨_, _, isAuxSingleLevelFeasible_iff_bilevel.mpr ⟨h, rfl, rfl⟩⟩⟩

/-- Exact optimality equivalence between the auxiliary single-level reformulation and the
optimistic bilevel problem. -/
theorem isAuxSingleLevelOptimal_iff_bilevel {Q : BilevelQP nx ny mu ml}
    {x : Fin nx → ℝ} {y : Fin ny → ℝ} {η₁ η₂ : ℝ} :
    IsAuxSingleLevelOptimal Q x y η₁ η₂ ↔
      IsBilevelOptimal Q x y ∧ η₁ = llOptVal Q x ∧ η₂ = llObj Q.Gl Q.dl y :=
  ⟨fun ⟨hfeas, hopt⟩ ↦
      let ⟨hb, h1, h2⟩ := isAuxSingleLevelFeasible_iff_bilevel.mp hfeas
      ⟨⟨hb, fun x' y' hb' ↦ hopt x' y' _ _
        (isAuxSingleLevelFeasible_iff_bilevel.mpr ⟨hb', rfl, rfl⟩)⟩, h1, h2⟩,
    fun ⟨⟨hb, hopt⟩, h1, h2⟩ ↦
      ⟨isAuxSingleLevelFeasible_iff_bilevel.mpr ⟨hb, h1, h2⟩, fun x' y' _ _ h' ↦
        hopt x' y' (isAuxSingleLevelFeasible_iff_bilevel.mp h').1⟩⟩

/-- Lift of bilevel optimality to the auxiliary single-level reformulation. -/
theorem isBilevelOptimal_iff_isAuxSingleLevelOptimal {Q : BilevelQP nx ny mu ml}
    {x : Fin nx → ℝ} {y : Fin ny → ℝ} :
    IsBilevelOptimal Q x y ↔
      IsAuxSingleLevelOptimal Q x y (llOptVal Q x) (llObj Q.Gl Q.dl y) := by
  rw [isAuxSingleLevelOptimal_iff_bilevel]; exact ⟨fun h ↦ ⟨h, rfl, rfl⟩, fun h ↦ h.1⟩

end ProblemFormulations

/-! ### Lipschitz continuity of the lower-level objective and optimal-value function -/

section LipschitzProperties

variable {nx ny mu ml : ℕ}

/-- Exact quadratic difference identity for symmetric $G_{\mathrm{l}}$. -/
theorem llObj_sub_llObj_eq {Gl : Matrix (Fin ny) (Fin ny) ℝ} (hGl : Gl.IsSymm)
    (dl y₁ y₂ : Fin ny → ℝ) :
    llObj Gl dl y₁ - llObj Gl dl y₂ =
      (1 / 2 : ℝ) * dotProduct ((Gl *ᵥ y₁ + dl) + (Gl *ᵥ y₂ + dl)) (y₁ - y₂) := by
  have hcross : dotProduct (Gl *ᵥ y₁) y₂ = dotProduct (Gl *ᵥ y₂) y₁ := by
    calc dotProduct (Gl *ᵥ y₁) y₂ = dotProduct y₂ (Gl *ᵥ y₁) := dotProduct_comm _ _
      _ = dotProduct y₁ (Glᵀ *ᵥ y₂) := (dotProduct_transpose_mulVec Gl y₁ y₂).symm
      _ = dotProduct (Gl *ᵥ y₂) y₁ := by rw [hGl.eq, dotProduct_comm]
  simp only [llObj_apply, add_dotProduct, dotProduct_sub]
  rw [dotProduct_comm (Gl *ᵥ y₁) y₁, dotProduct_comm (Gl *ᵥ y₂) y₂, hcross]; ring

private theorem abs_llObj_sub_le_avg_grad {Gl : Matrix (Fin ny) (Fin ny) ℝ} (hGl : Gl.IsSymm)
    (dl y₁ y₂ : Fin ny → ℝ) :
    |llObj Gl dl y₁ - llObj Gl dl y₂| ≤
      (1 / 2 : ℝ) * (eucNorm (Gl *ᵥ y₁ + dl) + eucNorm (Gl *ᵥ y₂ + dl)) * eucNorm (y₁ - y₂) := by
  rw [llObj_sub_llObj_eq hGl dl y₁ y₂, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hcs := abs_dotProduct_le_eucNorm_mul ((Gl *ᵥ y₁ + dl) + (Gl *ᵥ y₂ + dl)) (y₁ - y₂)
  have htri := eucNorm_add_le (Gl *ᵥ y₁ + dl) (Gl *ᵥ y₂ + dl)
  calc (1 / 2 : ℝ) * |dotProduct ((Gl *ᵥ y₁ + dl) + (Gl *ᵥ y₂ + dl)) (y₁ - y₂)|
      ≤ (1 / 2 : ℝ) * (eucNorm ((Gl *ᵥ y₁ + dl) + (Gl *ᵥ y₂ + dl)) * eucNorm (y₁ - y₂)) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((eucNorm (Gl *ᵥ y₁ + dl) + eucNorm (Gl *ᵥ y₂ + dl)) * eucNorm (y₁ - y₂)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htri (eucNorm_nonneg _)) (by norm_num)
    _ = (1 / 2 : ℝ) * (eucNorm (Gl *ᵥ y₁ + dl) + eucNorm (Gl *ᵥ y₂ + dl)) *
          eucNorm (y₁ - y₂) := by ring

/-- Fast box-based Lipschitz constant
$\max_{y \in B(\underline{y}, \bar{y})} \|G_{\mathrm{l}} y + d_{\mathrm{l}}\|_2$ for $f$. -/
def fastGradBound (Gl : Matrix (Fin ny) (Fin ny) ℝ) (dl yLb yUb : Fin ny → ℝ) : ℝ :=
  sSup ((fun y ↦ eucNorm (Gl *ᵥ y + dl)) '' Set.Icc yLb yUb)

theorem fastGradBound_def (Gl : Matrix (Fin ny) (Fin ny) ℝ) (dl yLb yUb : Fin ny → ℝ) :
    fastGradBound Gl dl yLb yUb =
      sSup ((fun y ↦ eucNorm (Gl *ᵥ y + dl)) '' Set.Icc yLb yUb) := rfl

private theorem continuous_eucNorm_grad (Gl : Matrix (Fin ny) (Fin ny) ℝ) (dl : Fin ny → ℝ) :
    Continuous fun y : Fin ny → ℝ ↦ eucNorm (Gl *ᵥ y + dl) :=
  continuous_eucNorm.comp ((continuous_mulVec_const Gl).add continuous_const)

/-- Attainment of `fastGradBound` on $B(\underline{y}, \bar{y})$ under
$\underline{y} \le \bar{y}$. -/
theorem exists_isMaxOn_fastGradBound (Gl : Matrix (Fin ny) (Fin ny) ℝ) (dl : Fin ny → ℝ)
    {yLb yUb : Fin ny → ℝ} (hy : yLb ≤ yUb) :
    ∃ yStar ∈ Set.Icc yLb yUb,
      IsMaxOn (fun y ↦ eucNorm (Gl *ᵥ y + dl)) (Set.Icc yLb yUb) yStar ∧
        eucNorm (Gl *ᵥ yStar + dl) = fastGradBound Gl dl yLb yUb :=
  exists_max_sSup_on (isCompact_pi_Icc yLb yUb) ⟨yLb, Set.left_mem_Icc.mpr hy⟩
    (continuous_eucNorm_grad Gl dl)

/-- Nonnegativity of `fastGradBound` when $\underline{y} \le \bar{y}$. -/
theorem fastGradBound_nonneg (Gl : Matrix (Fin ny) (Fin ny) ℝ) (dl : Fin ny → ℝ)
    {yLb yUb : Fin ny → ℝ} (hy : yLb ≤ yUb) : 0 ≤ fastGradBound Gl dl yLb yUb :=
  (eucNorm_nonneg (Gl *ᵥ yLb + dl)).trans <|
    le_csSup ((isCompact_pi_Icc yLb yUb).image (continuous_eucNorm_grad Gl dl)).bddAbove
      ⟨yLb, Set.left_mem_Icc.mpr hy, rfl⟩

/-- Global Lipschitz continuity of $f$ on $B(\underline{y}, \bar{y})$ with constant
`fastGradBound`. -/
theorem abs_llObj_sub_le_fastGradBound {Gl : Matrix (Fin ny) (Fin ny) ℝ} (hGl : Gl.IsSymm)
    (dl : Fin ny → ℝ) {yLb yUb y₁ y₂ : Fin ny → ℝ} (hy₁ : y₁ ∈ Set.Icc yLb yUb)
    (hy₂ : y₂ ∈ Set.Icc yLb yUb) :
    |llObj Gl dl y₁ - llObj Gl dl y₂| ≤ fastGradBound Gl dl yLb yUb * eucNorm (y₁ - y₂) := by
  have hb := ((isCompact_pi_Icc yLb yUb).image (continuous_eucNorm_grad Gl dl)).bddAbove
  have h1 : eucNorm (Gl *ᵥ y₁ + dl) ≤ fastGradBound Gl dl yLb yUb := le_csSup hb ⟨y₁, hy₁, rfl⟩
  have h2 : eucNorm (Gl *ᵥ y₂ + dl) ≤ fastGradBound Gl dl yLb yUb := le_csSup hb ⟨y₂, hy₂, rfl⟩
  calc |llObj Gl dl y₁ - llObj Gl dl y₂|
      ≤ (1 / 2 : ℝ) * (eucNorm (Gl *ᵥ y₁ + dl) + eucNorm (Gl *ᵥ y₂ + dl)) *
          eucNorm (y₁ - y₂) := abs_llObj_sub_le_avg_grad hGl dl y₁ y₂
    _ ≤ (1 / 2 : ℝ) * (fastGradBound Gl dl yLb yUb + fastGradBound Gl dl yLb yUb) *
          eucNorm (y₁ - y₂) := mul_le_mul_of_nonneg_right (by linarith) (eucNorm_nonneg _)
    _ = fastGradBound Gl dl yLb yUb * eucNorm (y₁ - y₂) := by ring

private theorem eucNorm_grad_le_of_interior_lipschitz {Gl : Matrix (Fin ny) (Fin ny) ℝ}
    (hGl : Gl.IsSymm) {dl yLb yUb z : Fin ny → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hz : ∀ i, yLb i < z i ∧ z i < yUb i)
    (hLip : ∀ y₁ ∈ Set.Icc yLb yUb, ∀ y₂ ∈ Set.Icc yLb yUb,
      |llObj Gl dl y₁ - llObj Gl dl y₂| ≤ L * eucNorm (y₁ - y₂)) :
    eucNorm (Gl *ᵥ z + dl) ≤ L := by
  let v := Gl *ᵥ z + dl
  by_cases hv0 : eucNorm v = 0
  · change eucNorm v ≤ L; rw [hv0]; exact hL
  · have hv_pos : 0 < eucNorm v := lt_of_le_of_ne (eucNorm_nonneg v) (Ne.symm hv0)
    have hne_u : (Finset.univ : Finset (Fin ny)).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hv0 (by simp [show v = 0 from funext fun i ↦
        False.elim (Finset.notMem_empty i (hempty ▸ Finset.mem_univ i))])
    let r : ℝ := Finset.univ.inf' hne_u fun i ↦ min (z i - yLb i) (yUb i - z i)
    have hr_pos : 0 < r := (Finset.lt_inf'_iff hne_u).mpr fun i _ ↦
      lt_min (sub_pos.mpr (hz i).1) (sub_pos.mpr (hz i).2)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let denom : ℝ := 1 + |dotProduct (Gl *ᵥ v) v|
    have hd_pos : 0 < denom := by positivity
    let t : ℝ := min (r / eucNorm v) (2 * ε * eucNorm v / denom)
    have ht_pos : 0 < t := lt_min (div_pos hr_pos hv_pos) (div_pos (by positivity) hd_pos)
    have htv_le_r : t * eucNorm v ≤ r :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hv_pos.le).trans_eq
        (div_mul_cancel₀ r hv_pos.ne')
    have hzt_mem : z + t • v ∈ Set.Icc yLb yUb := by
      have hcoord (i : Fin ny) : |t * v i| ≤ min (z i - yLb i) (yUb i - z i) :=
        calc |t * v i| = t * |v i| := by rw [abs_mul, abs_of_pos ht_pos]
          _ ≤ t * eucNorm v := mul_le_mul_of_nonneg_left (abs_apply_le_eucNorm v i) ht_pos.le
          _ ≤ min (z i - yLb i) (yUb i - z i) := htv_le_r.trans (Finset.inf'_le _ (by simp))
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi := (hcoord i).trans (min_le_left _ _)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [(abs_le.mp hi).1]
      · have hi := (hcoord i).trans (min_le_right _ _)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [(abs_le.mp hi).2]
    have hdiff : llObj Gl dl (z + t • v) - llObj Gl dl z =
        t * eucNorm v ^ 2 + (1 / 2 : ℝ) * t ^ 2 * dotProduct (Gl *ᵥ v) v := by
      rw [llObj_sub_llObj_eq hGl dl (z + t • v) z, show z + t • v - z = t • v by abel,
        show (Gl *ᵥ (z + t • v) + dl) + (Gl *ᵥ z + dl) = (2 : ℝ) • v + t • (Gl *ᵥ v) by
          simp only [v, mulVec_add, mulVec_smul]; module,
        add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        dotProduct_self_eq_eucNorm_sq]
      simp only [smul_eq_mul]; ring
    have hbound := hLip (z + t • v) hzt_mem z ⟨fun i ↦ (hz i).1.le, fun i ↦ (hz i).2.le⟩
    rw [hdiff, show z + t • v - z = t • v by abel, eucNorm_smul, abs_of_pos ht_pos] at hbound
    have hstep1 : eucNorm v ^ 2 + (1 / 2 : ℝ) * t * dotProduct (Gl *ᵥ v) v ≤ L * eucNorm v := by
      have hle := (le_abs_self _).trans hbound; nlinarith
    have ht_le : t * denom ≤ 2 * ε * eucNorm v := (le_div_iff₀ hd_pos).mp (min_le_right _ _)
    have hneg_le : -(ε * eucNorm v) ≤ (1 / 2 : ℝ) * t * dotProduct (Gl *ᵥ v) v := by
      have h1 := mul_le_mul_of_nonneg_left (by simp [denom] : |dotProduct (Gl *ᵥ v) v| ≤ denom)
        ht_pos.le
      have h2 := mul_le_mul_of_nonneg_left (neg_abs_le (dotProduct (Gl *ᵥ v) v)) ht_pos.le
      linarith
    have hv_le : eucNorm v - ε ≤ L := le_of_mul_le_mul_right (by nlinarith) hv_pos
    change eucNorm v ≤ L + ε; linarith

/-- Tightness of `fastGradBound` when $\underline{y}_i < \bar{y}_i$ for all $i$: `fastGradBound`
bounds from below every nonnegative Euclidean Lipschitz constant of $f$ on
$B(\underline{y}, \bar{y})$. -/
theorem fastGradBound_le_of_lipschitz {Gl : Matrix (Fin ny) (Fin ny) ℝ} (hGl : Gl.IsSymm)
    {dl yLb yUb : Fin ny → ℝ} (hInt : ∀ i, yLb i < yUb i) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ y₁ ∈ Set.Icc yLb yUb, ∀ y₂ ∈ Set.Icc yLb yUb,
      |llObj Gl dl y₁ - llObj Gl dl y₂| ≤ L * eucNorm (y₁ - y₂)) :
    fastGradBound Gl dl yLb yUb ≤ L := by
  have hne : (Set.Icc yLb yUb).Nonempty := ⟨yLb, Set.left_mem_Icc.mpr fun i ↦ (hInt i).le⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let m : Fin ny → ℝ := fun i ↦ (yLb i + yUb i) / 2
  have hd_pos : 0 < 1 + eucNorm (Gl *ᵥ (m - y)) := by linarith [eucNorm_nonneg (Gl *ᵥ (m - y))]
  let s : ℝ := min (1 / 2) (ε / (1 + eucNorm (Gl *ᵥ (m - y))))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hε hd_pos)
  have hs_lt_one : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let z : Fin ny → ℝ := y + s • (m - y)
  have hz_int : ∀ i, yLb i < z i ∧ z i < yUb i := fun i ↦ by
    have hyi1 := hy.1 i; have hyi2 := hy.2 i; have hlt := hInt i
    simp only [z, m, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    constructor <;> nlinarith
  have hz_le := eucNorm_grad_le_of_interior_lipschitz hGl hL hz_int hLip
  have hrel : Gl *ᵥ y + dl = (Gl *ᵥ z + dl) + (-s) • (Gl *ᵥ (m - y)) := by
    simp only [z, mulVec_add, mulVec_smul]; module
  have herr : s * eucNorm (Gl *ᵥ (m - y)) ≤ ε := by
    have hs_le := (le_div_iff₀ hd_pos).mp (min_le_right (1 / 2) (ε / (1 + eucNorm (Gl *ᵥ (m - y)))))
    nlinarith [eucNorm_nonneg (Gl *ᵥ (m - y)), hs_pos.le]
  calc eucNorm (Gl *ᵥ y + dl)
      ≤ eucNorm (Gl *ᵥ z + dl) + eucNorm ((-s) • (Gl *ᵥ (m - y))) := by
        rw [hrel]; exact eucNorm_add_le _ _
    _ = eucNorm (Gl *ᵥ z + dl) + s * eucNorm (Gl *ᵥ (m - y)) := by
        rw [eucNorm_smul, abs_neg, abs_of_pos hs_pos]
    _ ≤ L + ε := add_le_add hz_le herr

/-- Optimality of `fastGradBound` as the least nonnegative Euclidean Lipschitz constant of
`llObj Gl dl` on $B(\underline{y}, \bar{y})$ whenever $\underline{y}_i < \bar{y}_i$ for all $i$. -/
theorem isLeast_fastGradBound {Gl : Matrix (Fin ny) (Fin ny) ℝ} (hGl : Gl.IsSymm)
    {dl yLb yUb : Fin ny → ℝ} (hInt : ∀ i, yLb i < yUb i) :
    IsLeast
      {L : ℝ | 0 ≤ L ∧ ∀ y₁ ∈ Set.Icc yLb yUb, ∀ y₂ ∈ Set.Icc yLb yUb,
        |llObj Gl dl y₁ - llObj Gl dl y₂| ≤ L * eucNorm (y₁ - y₂)}
      (fastGradBound Gl dl yLb yUb) :=
  ⟨⟨fastGradBound_nonneg Gl dl (fun i ↦ (hInt i).le),
      fun _ hy₁ _ hy₂ ↦ abs_llObj_sub_le_fastGradBound hGl dl hy₁ hy₂⟩,
    fun _ ⟨hL, hLip⟩ ↦ fastGradBound_le_of_lipschitz hGl hInt hL hLip⟩

private theorem exists_uniform_hoffman {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (a : ι → E) :
    ∃ LH > 0, ∀ (rhs : ι → ℝ) (hne : ({w : E | ∀ i, ⟪a i, w⟫ ≤ rhs i}).Nonempty) (z : E),
      ‖z - GameTheory.hilbertProjection {w : E | ∀ i, ⟪a i, w⟫ ≤ rhs i} hne
        (TauCeti.isConvexPolyhedron_halfspaceInter a rhs).isClosed.isComplete
        (TauCeti.isConvexPolyhedron_halfspaceInter a rhs).convex z‖ ≤
        LH * Real.sqrt (∑ i : ι, (max 0 (⟪a i, z⟫ - rhs i)) ^ 2) := by
  classical
  have hli : ∀ J : Finset ι, ∃ cJ > 0, LinearIndependent ℝ (fun j : J ↦ a j.1) →
      ∀ μ : ι → ℝ, Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ cJ * ‖∑ j ∈ J, μ j • a j‖ := fun J ↦ by
    by_cases hJ : LinearIndependent ℝ (fun j : J ↦ a j.1)
    · let f : EuclideanSpace ℝ J →ₗ[ℝ] E :=
        { toFun := fun w ↦ ∑ j : J, w j • a j.1
          map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
      obtain ⟨K, hK0, hK⟩ := f.exists_antilipschitzWith <| LinearMap.ker_eq_bot'.mpr fun w hw ↦ by
        ext j
        exact (Fintype.linearIndependent_iff.mp hJ) (fun j ↦ w j)
          (by simpa [f, Fintype.linearCombination_apply] using hw) j
      refine ⟨(K : ℝ), NNReal.coe_pos.mpr hK0, fun _ μ ↦ ?_⟩
      let w : EuclideanSpace ℝ J := WithLp.toLp 2 fun j : J ↦ μ j.1
      have hw : ‖w‖ = Real.sqrt (∑ j ∈ J, (μ j) ^ 2) := by
        rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort J fun j ↦ (μ j) ^ 2]
        exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦
          by simp [w, Real.norm_eq_abs, sq_abs])
      rw [← hw, ← (Finset.sum_coe_sort J fun j ↦ μ j • a j : ∑ j : J, w j • a j.1 = _)]
      exact ZeroHomClass.bound_of_antilipschitz f hK w
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hJ⟩
  choose cJ hcJ0 hcJ using hli
  let LH : ℝ := 1 + ∑ J : Finset ι, cJ J
  have hLH0 : 0 < LH :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun J _ ↦ (hcJ0 J).le)
  refine ⟨LH, hLH0, fun rhs hne z ↦ ?_⟩
  have hP := TauCeti.isConvexPolyhedron_halfspaceInter a rhs
  let p := GameTheory.hilbertProjection _ hne hP.isClosed.isComplete hP.convex z
  have hp : ∀ i, ⟪a i, p⟫ ≤ rhs i :=
    GameTheory.hilbertProjection_mem _ hne hP.isClosed.isComplete hP.convex z
  obtain ⟨c₀, hc₀, hinact, hv⟩ := TauCeti.mem_active_cone_of_forall_inner_le_zero a rhs hp
    fun y hy ↦ GameTheory.inner_hilbertProjection_le_zero hne hP.isClosed.isComplete hP.convex z hy
  obtain ⟨J, μ, hJli, hμ0, _, hsupp, hvμ⟩ := TauCeti.exists_linearIndependent_nonneg_sum_eq hc₀ hv
  have hact (j : ι) : μ j * (⟪a j, p⟫ - rhs j) = 0 :=
    (hp j).eq_or_lt.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [hsupp j (hinact j h)])
  have hmu_le : Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ LH * ‖z - p‖ := (hcJ J hJli μ).trans <| by
    rw [← hvμ]; exact mul_le_mul_of_nonneg_right
      (by linarith [Finset.single_le_sum (fun K _ ↦ (hcJ0 K).le) (Finset.mem_univ J)])
      (norm_nonneg _)
  have hsq : ‖z - p‖ ^ 2 ≤ LH * ‖z - p‖ * Real.sqrt (∑ i, (max 0 (⟪a i, z⟫ - rhs i)) ^ 2) := by
    calc ‖z - p‖ ^ 2 = ∑ j ∈ J, μ j * (⟪a j, z⟫ - rhs j) := by
          rw [← real_inner_self_eq_norm_sq, show ⟪z - p, z - p⟫ = ⟪∑ j ∈ J, μ j • a j, z - p⟫
            by rw [hvμ], sum_inner]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [real_inner_smul_left, inner_sub_right]; linarith [hact j]
      _ ≤ ∑ j ∈ J, μ j * max 0 (⟪a j, z⟫ - rhs j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_max_right 0 _) (hμ0 j)
      _ ≤ Real.sqrt (∑ j ∈ J, (μ j) ^ 2) * Real.sqrt (∑ j ∈ J, (max 0 (⟪a j, z⟫ - rhs j)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt J μ _
      _ ≤ (LH * ‖z - p‖) * Real.sqrt (∑ i, (max 0 (⟪a i, z⟫ - rhs i)) ^ 2) :=
          mul_le_mul hmu_le
            (Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _))
            (Real.sqrt_nonneg _) (mul_nonneg hLH0.le (norm_nonneg _))
  by_cases h0 : ‖z - p‖ = 0
  · rw [h0]; exact mul_nonneg hLH0.le (Real.sqrt_nonneg _)
  · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- **Parameterized Hoffman bound for the lower-level feasible polyhedron $\mathcal{T}(x)$.**
Under `HasNonemptyLLPolyhedra Q`, there exists $L_H > 0$ such that for all
$x, \tilde{x} \in B(\underline{x}, \bar{x})$ and every $y \in \mathcal{T}(x)$, there exists
$\tilde{y} \in \mathcal{T}(\tilde{x})$ satisfying
$\|\tilde{y} - y\|_2 \le L_H \|C (x - \tilde{x})\|_2 \le L_H \|C\|_2 \|\tilde{x} - x\|_2$. -/
theorem hoffman_llFeasibleSet (Q : BilevelQP nx ny mu ml) (hLL : HasNonemptyLLPolyhedra Q) :
    ∃ LH > 0, ∀ x ∈ Set.Icc Q.xLb Q.xUb, ∀ xTilde ∈ Set.Icc Q.xLb Q.xUb,
      ∀ y ∈ llFeasibleSet Q x, ∃ yTilde ∈ llFeasibleSet Q xTilde,
        eucNorm (yTilde - y) ≤ LH * eucNorm (Q.C *ᵥ (x - xTilde)) ∧
          LH * eucNorm (Q.C *ᵥ (x - xTilde)) ≤ LH * eucOpNorm Q.C * eucNorm (xTilde - x) := by
  let aV : Fin ml ⊕ Fin ny ⊕ Fin ny → EuclideanSpace ℝ (Fin ny) :=
    Sum.elim (fun k ↦ WithLp.toLp 2 (Q.D k))
      (Sum.elim (fun j ↦ EuclideanSpace.single j (1 : ℝ))
        (fun j ↦ -EuclideanSpace.single j (1 : ℝ)))
  let rhs (x : Fin nx → ℝ) : Fin ml ⊕ Fin ny ⊕ Fin ny → ℝ :=
    Sum.elim (fun k ↦ Q.b k - (Q.C *ᵥ x) k) (Sum.elim Q.yUb (-Q.yLb))
  have hmem (x : Fin nx → ℝ) (yE : EuclideanSpace ℝ (Fin ny)) :
      (∀ idx, ⟪aV idx, yE⟫ ≤ rhs x idx) ↔ yE.ofLp ∈ llFeasibleSet Q x := by
    have hrow (k : Fin ml) : ⟪WithLp.toLp 2 (Q.D k), yE⟫ = (Q.D *ᵥ yE.ofLp) k := by
      rw [show yE = WithLp.toLp 2 yE.ofLp from rfl, inner_toLp_eq_dotProduct]; rfl
    have hc (j : Fin ny) : ⟪EuclideanSpace.single j (1 : ℝ), yE⟫ = yE.ofLp j := by
      simp [EuclideanSpace.inner_single_left]
    simp only [Sum.forall, aV, rhs, Sum.elim_inl, Sum.elim_inr, mem_llFeasibleSet_iff, Pi.le_def,
      Pi.add_apply, Pi.neg_apply, inner_neg_left, neg_le_neg_iff, hrow, hc]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun k ↦ by linarith [h1 k], h3, h2⟩,
      fun ⟨h1, h3, h2⟩ ↦ ⟨fun k ↦ by linarith [h1 k], h2, h3⟩⟩
  obtain ⟨LH, hLH0, hHoff⟩ := exists_uniform_hoffman aV
  refine ⟨LH, hLH0, fun x _ xTilde hxTilde y hy ↦ ?_⟩
  obtain ⟨y0, hy0⟩ := hLL xTilde hxTilde
  have hne : ({w | ∀ idx, ⟪aV idx, w⟫ ≤ rhs xTilde idx}).Nonempty :=
    ⟨WithLp.toLp 2 y0, (hmem xTilde (WithLp.toLp 2 y0)).mpr hy0⟩
  let yE : EuclideanSpace ℝ (Fin ny) := WithLp.toLp 2 y
  let hP := TauCeti.isConvexPolyhedron_halfspaceInter aV (rhs xTilde)
  let pE := GameTheory.hilbertProjection _ hne hP.isClosed.isComplete hP.convex yE
  refine ⟨pE.ofLp, (hmem xTilde pE).mp
    (GameTheory.hilbertProjection_mem _ hne hP.isClosed.isComplete hP.convex yE), ?_, ?_⟩
  · have hviol : ∑ idx, (max 0 (⟪aV idx, yE⟫ - rhs xTilde idx)) ^ 2 ≤
        eucNorm (Q.C *ᵥ (x - xTilde)) ^ 2 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hub : ∑ j : Fin ny, (max 0 (⟪aV (Sum.inr (Sum.inl j)), yE⟫ -
          rhs xTilde (Sum.inr (Sum.inl j)))) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          simp [aV, rhs, yE, EuclideanSpace.inner_single_left, hy.2.2 j]
      have hlb : ∑ j : Fin ny, (max 0 (⟪aV (Sum.inr (Sum.inr j)), yE⟫ -
          rhs xTilde (Sum.inr (Sum.inr j)))) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          simp [aV, rhs, yE, EuclideanSpace.inner_single_left, hy.2.1 j]
      rw [hub, hlb, add_zero, add_zero]
      have hterm (k : Fin ml) :
          (max 0 (⟪aV (Sum.inl k), yE⟫ - rhs xTilde (Sum.inl k))) ^ 2 ≤
            ((Q.C *ᵥ (x - xTilde)) k) ^ 2 := by
        have hk : ⟪WithLp.toLp 2 (Q.D k), yE⟫ = (Q.D *ᵥ y) k := inner_toLp_eq_dotProduct (Q.D k) y
        have hfeas : (Q.C *ᵥ x) k + (Q.D *ᵥ y) k ≤ Q.b k := hy.1 k
        have hsub : (Q.C *ᵥ xTilde) k - (Q.C *ᵥ x) k = -((Q.C *ᵥ (x - xTilde)) k) := by
          simp [mulVec_sub]
        have hle : ⟪aV (Sum.inl k), yE⟫ - rhs xTilde (Sum.inl k) ≤ |(Q.C *ᵥ (x - xTilde)) k| := by
          simp only [aV, rhs, Sum.elim_inl, hk]
          linarith [neg_le_abs ((Q.C *ᵥ (x - xTilde)) k)]
        exact (pow_le_pow_left₀ (le_max_left 0 _) (max_le (abs_nonneg _) hle) 2).trans_eq (sq_abs _)
      calc ∑ k : Fin ml, (max 0 (⟪aV (Sum.inl k), yE⟫ - rhs xTilde (Sum.inl k))) ^ 2
          ≤ ∑ k : Fin ml, ((Q.C *ᵥ (x - xTilde)) k) ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = eucNorm (Q.C *ᵥ (x - xTilde)) ^ 2 := by
            rw [← dotProduct_self_eq_eucNorm_sq]; simp [dotProduct, sq]
    rw [show eucNorm (pE.ofLp - y) = ‖yE - pE‖ by
      simpa [eucNorm, yE, WithLp.toLp_sub] using norm_sub_rev pE yE]
    exact (hHoff (rhs xTilde) hne yE).trans <|
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hviol) hLH0.le).trans_eq
        (by rw [Real.sqrt_sq (eucNorm_nonneg _)])
  · exact (mul_le_mul_of_nonneg_left (eucNorm_mulVec_le Q.C (x - xTilde)) hLH0.le).trans_eq
      (by rw [eucNorm_sub_comm x xTilde, mul_assoc])

/-- Slow gradient bound
$L_{G_{\mathrm{l}}} = \max \{\|G_{\mathrm{l}} y + d_{\mathrm{l}}\|_2 :
x \in B(\underline{x}, \bar{x}),\ y \in \mathcal{T}(x)\}$. -/
def slowGradBound (Q : BilevelQP nx ny mu ml) : ℝ :=
  sSup ((fun y ↦ eucNorm (Q.Gl *ᵥ y + Q.dl)) '' (⋃ x ∈ Set.Icc Q.xLb Q.xUb, llFeasibleSet Q x))

theorem slowGradBound_def (Q : BilevelQP nx ny mu ml) :
    slowGradBound Q = sSup ((fun y ↦ eucNorm (Q.Gl *ᵥ y + Q.dl)) ''
      (⋃ x ∈ Set.Icc Q.xLb Q.xUb, llFeasibleSet Q x)) := rfl

/-- Compactness of $\bigcup_{x \in B(\underline{x}, \bar{x})} \mathcal{T}(x)$. -/
theorem isCompact_biUnion_llFeasibleSet (Q : BilevelQP nx ny mu ml) :
    IsCompact (⋃ x ∈ Set.Icc Q.xLb Q.xUb, llFeasibleSet Q x) := by
  let K : Set ((Fin nx → ℝ) × (Fin ny → ℝ)) :=
    (Set.Icc Q.xLb Q.xUb ×ˢ Set.Icc Q.yLb Q.yUb) ∩ {p | Q.C *ᵥ p.1 + Q.D *ᵥ p.2 ≤ Q.b}
  have hK_cl : IsClosed K := (isClosed_Icc.prod isClosed_Icc).inter
    (isClosed_vecLe (((continuous_mulVec_const Q.C).comp continuous_fst).add
      ((continuous_mulVec_const Q.D).comp continuous_snd)) Q.b)
  have hK_comp : IsCompact K :=
    ((isCompact_pi_Icc Q.xLb Q.xUb).prod (isCompact_pi_Icc Q.yLb Q.yUb)).of_isClosed_subset
      hK_cl fun _ hp ↦ hp.1
  have himg : Prod.snd '' K = ⋃ x ∈ Set.Icc Q.xLb Q.xUb, llFeasibleSet Q x := by
    ext y; constructor
    · rintro ⟨⟨x, _⟩, ⟨⟨hx, hy⟩, hC⟩, rfl⟩; exact Set.mem_biUnion hx ⟨hC, hy.1, hy.2⟩
    · intro hyU; obtain ⟨x, hx, hC, hy1, hy2⟩ := Set.mem_iUnion₂.mp hyU
      exact ⟨(x, y), ⟨⟨hx, hy1, hy2⟩, hC⟩, rfl⟩
  rw [← himg]; exact hK_comp.image continuous_snd

/-- Attainment of `slowGradBound Q` under $\underline{x} \le \bar{x}$ and
`HasNonemptyLLPolyhedra Q`. -/
theorem exists_isMaxOn_slowGradBound {Q : BilevelQP nx ny mu ml} (hx : Q.xLb ≤ Q.xUb)
    (hLL : HasNonemptyLLPolyhedra Q) :
    ∃ xStar ∈ Set.Icc Q.xLb Q.xUb, ∃ yStar ∈ llFeasibleSet Q xStar,
      IsMaxOn (fun y ↦ eucNorm (Q.Gl *ᵥ y + Q.dl))
        (⋃ x ∈ Set.Icc Q.xLb Q.xUb, llFeasibleSet Q x) yStar ∧
        eucNorm (Q.Gl *ᵥ yStar + Q.dl) = slowGradBound Q := by
  obtain ⟨y₀, hy₀⟩ := hLL Q.xLb (Set.left_mem_Icc.mpr hx)
  obtain ⟨yStar, hyStarU, hmax, heq⟩ := exists_max_sSup_on (isCompact_biUnion_llFeasibleSet Q)
    ⟨y₀, Set.mem_biUnion (Set.left_mem_Icc.mpr hx) hy₀⟩ (continuous_eucNorm_grad Q.Gl Q.dl)
  obtain ⟨xStar, hxStar, hyStar⟩ := Set.mem_iUnion₂.mp hyStarU
  exact ⟨xStar, hxStar, yStar, hyStar, hmax, heq⟩

/-- Quantitative Hoffman–gradient Lipschitz bound:
$|\varphi(\tilde{x}) - \varphi(x)| \le L_H \|C\|_2 L_{G_{\mathrm{l}}} \|\tilde{x} - x\|_2$. -/
theorem abs_llOptVal_sub_le {Q : BilevelQP nx ny mu ml} (hGl : Q.Gl.IsSymm)
    (hLL : HasNonemptyLLPolyhedra Q) {LH : ℝ}
    (hLH : ∀ x ∈ Set.Icc Q.xLb Q.xUb, ∀ xTilde ∈ Set.Icc Q.xLb Q.xUb,
      ∀ y ∈ llFeasibleSet Q x, ∃ yTilde ∈ llFeasibleSet Q xTilde,
        eucNorm (yTilde - y) ≤ LH * eucOpNorm Q.C * eucNorm (xTilde - x))
    {x xTilde : Fin nx → ℝ} (hx : x ∈ Set.Icc Q.xLb Q.xUb)
    (hxTilde : xTilde ∈ Set.Icc Q.xLb Q.xUb) :
    |llOptVal Q xTilde - llOptVal Q x| ≤
      LH * eucOpNorm Q.C * slowGradBound Q * eucNorm (xTilde - x) := by
  have hb :=
    ((isCompact_biUnion_llFeasibleSet Q).image (continuous_eucNorm_grad Q.Gl Q.dl)).bddAbove
  obtain ⟨y₀, hy₀⟩ := hLL x hx
  have hLG_nonneg : 0 ≤ slowGradBound Q :=
    (eucNorm_nonneg _).trans (le_csSup hb ⟨y₀, Set.mem_biUnion hx hy₀, rfl⟩)
  have hone_side : ∀ u ∈ Set.Icc Q.xLb Q.xUb, ∀ v ∈ Set.Icc Q.xLb Q.xUb,
      llOptVal Q v - llOptVal Q u ≤
        LH * eucOpNorm Q.C * slowGradBound Q * eucNorm (v - u) := by
    intro u hu v hv
    obtain ⟨y, hy, _, hy_val⟩ := exists_llMinimizer_of_mem_Icc hLL hu
    obtain ⟨yHat, hyHat, hyHat_dist⟩ := hLH u hu v hv y hy
    have hg1 : eucNorm (Q.Gl *ᵥ yHat + Q.dl) ≤ slowGradBound Q :=
      le_csSup hb ⟨yHat, Set.mem_biUnion hv hyHat, rfl⟩
    have hg2 : eucNorm (Q.Gl *ᵥ y + Q.dl) ≤ slowGradBound Q :=
      le_csSup hb ⟨y, Set.mem_biUnion hu hy, rfl⟩
    calc llOptVal Q v - llOptVal Q u
        ≤ |llObj Q.Gl Q.dl yHat - llObj Q.Gl Q.dl y| :=
          (by linarith [llOptVal_le_of_mem hyHat, hy_val] : _ ≤ llObj Q.Gl Q.dl yHat - _).trans
            (le_abs_self _)
      _ ≤ (1 / 2 : ℝ) * (eucNorm (Q.Gl *ᵥ yHat + Q.dl) + eucNorm (Q.Gl *ᵥ y + Q.dl)) *
            eucNorm (yHat - y) := abs_llObj_sub_le_avg_grad hGl Q.dl yHat y
      _ ≤ slowGradBound Q * eucNorm (yHat - y) := by
          linarith [mul_le_mul_of_nonneg_right (add_le_add hg1 hg2) (eucNorm_nonneg (yHat - y))]
      _ ≤ LH * eucOpNorm Q.C * slowGradBound Q * eucNorm (v - u) := by
          linarith [mul_le_mul_of_nonneg_left hyHat_dist hLG_nonneg]
  rw [abs_sub_le_iff]
  exact ⟨hone_side x hx xTilde hxTilde,
    by simpa [eucNorm_sub_comm x xTilde] using hone_side xTilde hxTilde x hx⟩

/-- **Global Lipschitz continuity of the lower-level optimal-value function $\varphi$.** -/
theorem exists_lipschitz_llOptVal {Q : BilevelQP nx ny mu ml} (hLL : HasNonemptyLLPolyhedra Q)
    (hGl : Q.Gl.IsSymm) :
    ∃ L > 0, ∀ x ∈ Set.Icc Q.xLb Q.xUb, ∀ xTilde ∈ Set.Icc Q.xLb Q.xUb,
      |llOptVal Q xTilde - llOptVal Q x| ≤ L * eucNorm (xTilde - x) := by
  obtain ⟨LH, _, hHoff⟩ := hoffman_llFeasibleSet Q hLL
  refine ⟨max 1 (LH * eucOpNorm Q.C * slowGradBound Q),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx xTilde hxTilde ↦
      (abs_llOptVal_sub_le hGl hLL (fun u hu v hv y hy ↦
        let ⟨yt, hyt, h1, h2⟩ := hHoff u hu v hv y hy; ⟨yt, hyt, h1.trans h2⟩) hx hxTilde).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (eucNorm_nonneg _))⟩

end LipschitzProperties

/-! ### Implementation details: slow vs. fast bounds, bilinear reformulation, filtering, Big-M -/

section ImplementationDetails

variable {nx ny mu ml : ℕ}

/-- Comparison $L_{G_{\mathrm{l}}} \le \text{fastGradBound}$ under $\underline{x} \le \bar{x}$ and
`HasNonemptyLLPolyhedra Q`. -/
theorem slowGradBound_le_fastGradBound {Q : BilevelQP nx ny mu ml} (hx : Q.xLb ≤ Q.xUb)
    (hLL : HasNonemptyLLPolyhedra Q) :
    slowGradBound Q ≤ fastGradBound Q.Gl Q.dl Q.yLb Q.yUb := by
  obtain ⟨y₀, hy₀⟩ := hLL Q.xLb (Set.left_mem_Icc.mpr hx)
  exact csSup_le_csSup
    ((isCompact_pi_Icc Q.yLb Q.yUb).image (continuous_eucNorm_grad Q.Gl Q.dl)).bddAbove
    ⟨_, y₀, Set.mem_biUnion (Set.left_mem_Icc.mpr hx) hy₀, rfl⟩
    (Set.image_mono (Set.iUnion₂_subset fun x _ ↦ llFeasibleSet_subset_Icc Q x))

/-- Equality `slowGradBound = fastGradBound` when $C = 0$, $D = 0$, and $0 \le b$. -/
theorem slowGradBound_eq_fastGradBound {Q : BilevelQP nx ny mu ml} (hx : Q.xLb ≤ Q.xUb)
    (hC : Q.C = 0) (hD : Q.D = 0) (hb : 0 ≤ Q.b) :
    slowGradBound Q = fastGradBound Q.Gl Q.dl Q.yLb Q.yUb := by
  rw [slowGradBound_def, fastGradBound_def, show (⋃ x ∈ Set.Icc Q.xLb Q.xUb, llFeasibleSet Q x) =
    Set.Icc Q.yLb Q.yUb by
      ext y; simp only [Set.mem_iUnion, exists_prop, mem_llFeasibleSet_iff, hC, hD, zero_mulVec,
        add_zero, Set.mem_Icc]
      exact ⟨fun ⟨_, _, _, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨Q.xLb, ⟨le_rfl, hx⟩, hb, h1, h2⟩⟩]

/-- Slow gradient bound $\max_{y \in \mathcal{F}_y} \|G_{\mathrm{l}} y + d_{\mathrm{l}}\|_2$
for $f$ over $\mathcal{F}_y$. -/
def fSlowGradBound (Q : BilevelQP nx ny mu ml) : ℝ :=
  sSup ((fun y ↦ eucNorm (Q.Gl *ᵥ y + Q.dl)) '' bilevelProjY Q)

theorem fSlowGradBound_def (Q : BilevelQP nx ny mu ml) :
    fSlowGradBound Q = sSup ((fun y ↦ eucNorm (Q.Gl *ᵥ y + Q.dl)) '' bilevelProjY Q) := rfl

/-- Bound `fSlowGradBound ≤ fastGradBound` when $\mathcal{F}_y$ is nonempty, and equality without
general linear constraints. -/
theorem fSlowGradBound_le_and_eq_fastGradBound {Q : BilevelQP nx ny mu ml} :
    ((bilevelProjY Q).Nonempty → fSlowGradBound Q ≤ fastGradBound Q.Gl Q.dl Q.yLb Q.yUb) ∧
      (Q.xLb ≤ Q.xUb → Q.A = 0 → Q.B = 0 → 0 ≤ Q.a → Q.C = 0 → Q.D = 0 → 0 ≤ Q.b →
        fSlowGradBound Q = fastGradBound Q.Gl Q.dl Q.yLb Q.yUb) := by
  refine ⟨fun hne ↦ csSup_le_csSup
    ((isCompact_pi_Icc Q.yLb Q.yUb).image (continuous_eucNorm_grad Q.Gl Q.dl)).bddAbove
    (hne.image _) (Set.image_mono fun _ hy ↦ hy.1), fun hx hA hB ha hC hD hb ↦ ?_⟩
  have hproj : bilevelProjY Q = Set.Icc Q.yLb Q.yUb := by
    ext y; simp only [mem_bilevelProjY_iff, hA, hB, hC, hD, zero_mulVec, add_zero]
    exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, Q.xLb, ha, hb, le_rfl, hx⟩⟩
  rw [fSlowGradBound_def, fastGradBound_def, hproj]

/-- Reformulation of a lower-level bilinear term $\alpha x_{i_0} y_{j_0}$ into `BilevelQP` by
introducing an auxiliary lower-level variable $y_{\mathrm{aux}}$ at `Fin.last ny` constrained by
$y_{\mathrm{aux}} = x_{i_0}$ with bounds $[\underline{x}_{i_0}, \bar{x}_{i_0}]$. -/
def reformulateBilinearLL (Q : BilevelQP nx ny mu ml) (α : ℝ) (i₀ : Fin nx) (j₀ : Fin ny) :
    BilevelQP nx (ny + 1) mu (ml + 2) where
  Hu := Q.Hu
  cu := Q.cu
  Gu := Matrix.of (Fin.snoc (fun p' ↦ Fin.snoc (Q.Gu p') 0) 0)
  du := Fin.snoc Q.du 0
  Gl := Matrix.of (Fin.snoc
    (fun p' ↦ Fin.snoc (Q.Gl p') (if p' = j₀ then α else 0))
    (Fin.snoc (fun q' ↦ if q' = j₀ then α else 0) 0))
  dl := Fin.snoc Q.dl 0
  A := Q.A
  B := Matrix.of fun k ↦ Fin.snoc (Q.B k) 0
  a := Q.a
  C := Matrix.of fun r i ↦
    Fin.snoc (α := fun _ : Fin (ml + 2) ↦ ℝ)
      (Fin.snoc (α := fun _ : Fin (ml + 1) ↦ ℝ) (fun r₀ ↦ Q.C r₀ i)
        (if i = i₀ then -1 else 0))
      (if i = i₀ then 1 else 0) r
  D := Matrix.of (Fin.snoc
    (Fin.snoc (fun r₀ ↦ Fin.snoc (Q.D r₀) 0) (Fin.snoc 0 1))
    (Fin.snoc 0 (-1)))
  b := Fin.snoc (Fin.snoc Q.b 0) 0
  xLb := Q.xLb
  xUb := Q.xUb
  yLb := Fin.snoc Q.yLb (Q.xLb i₀)
  yUb := Fin.snoc Q.yUb (Q.xUb i₀)

/-- Preservation of `IsWellPosedBilevelQP` under `reformulateBilinearLL`. -/
theorem isWellPosedBilevelQP_reformulateBilinearLL {Q : BilevelQP nx ny mu ml}
    (hQ : IsWellPosedBilevelQP Q) (α : ℝ) (i₀ : Fin nx) (j₀ : Fin ny) :
    IsWellPosedBilevelQP (reformulateBilinearLL Q α i₀ j₀) := by
  rcases hQ with ⟨hHu, hGu, hGl, hx, hy⟩
  refine ⟨hHu, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩, ?_, hx, ?_⟩
  · ext p q; cases p using Fin.lastCases <;> cases q using Fin.lastCases
    · simp [reformulateBilinearLL]
    · simp [reformulateBilinearLL]
    · simp [reformulateBilinearLL]
    · simpa [reformulateBilinearLL] using congr_fun (congr_fun hGu.1 _) _
  · rw [show dotProduct (star v) ((reformulateBilinearLL Q α i₀ j₀).Gu *ᵥ v) =
      dotProduct (star (Fin.init v)) (Q.Gu *ᵥ Fin.init v) by
      simp [reformulateBilinearLL, dotProduct, mulVec, Fin.sum_univ_castSucc, Fin.init]]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hGu).2 (Fin.init v)
  · ext p q; cases p using Fin.lastCases <;> cases q using Fin.lastCases
    · simp [reformulateBilinearLL]
    · simp [reformulateBilinearLL]
    · simp [reformulateBilinearLL]
    · simpa [reformulateBilinearLL] using congr_fun (congr_fun hGl _) _
  · intro q; cases q using Fin.lastCases
    · simpa [reformulateBilinearLL] using hx i₀
    · rename_i q'; simpa [reformulateBilinearLL] using hy q'

/-- Exact characterization of the reformulated lower-level feasible set for
$x \in B(\underline{x}, \bar{x})$. -/
theorem mem_llFeasibleSet_reformulateBilinearLL_iff (Q : BilevelQP nx ny mu ml) (α : ℝ)
    (i₀ : Fin nx) (j₀ : Fin ny) {x : Fin nx → ℝ} (hx : x ∈ Set.Icc Q.xLb Q.xUb)
    (yExt : Fin (ny + 1) → ℝ) :
    yExt ∈ llFeasibleSet (reformulateBilinearLL Q α i₀ j₀) x ↔
      Fin.init yExt ∈ llFeasibleSet Q x ∧ yExt (Fin.last ny) = x i₀ := by
  let Q' := reformulateBilinearLL Q α i₀ j₀
  have hlast : (Q'.C *ᵥ x + Q'.D *ᵥ yExt) (Fin.last (ml + 1)) = x i₀ - yExt (Fin.last ny) := by
    simp [Q', reformulateBilinearLL, mulVec, dotProduct, Fin.sum_univ_castSucc]; ring
  have hpen : (Q'.C *ᵥ x + Q'.D *ᵥ yExt) (Fin.castSucc (Fin.last ml)) =
      -x i₀ + yExt (Fin.last ny) := by
    simp [Q', reformulateBilinearLL, mulVec, dotProduct, Fin.sum_univ_castSucc]
  have hinit (r₀ : Fin ml) : (Q'.C *ᵥ x + Q'.D *ᵥ yExt) (Fin.castSucc (Fin.castSucc r₀)) =
      (Q.C *ᵥ x + Q.D *ᵥ Fin.init yExt) r₀ := by
    simp [Q', reformulateBilinearLL, mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.init]
  have hb0 : Q'.b (Fin.last (ml + 1)) = 0 ∧ Q'.b (Fin.castSucc (Fin.last ml)) = 0 := by
    simp [Q', reformulateBilinearLL]
  have hb_init (r₀ : Fin ml) : Q'.b (Fin.castSucc (Fin.castSucc r₀)) = Q.b r₀ := by
    simp [Q', reformulateBilinearLL]
  constructor
  · rintro ⟨hCD, hy1, hy2⟩
    have h1 := hCD (Fin.last (ml + 1)); rw [hlast, hb0.1] at h1
    have h2 := hCD (Fin.castSucc (Fin.last ml)); rw [hpen, hb0.2] at h2
    refine ⟨⟨fun r₀ ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, by linarith⟩
    · have h := hCD (Fin.castSucc (Fin.castSucc r₀)); rwa [hinit r₀, hb_init r₀] at h
    · simpa [Q', reformulateBilinearLL, Fin.init] using hy1 (Fin.castSucc j)
    · simpa [Q', reformulateBilinearLL, Fin.init] using hy2 (Fin.castSucc j)
  · rintro ⟨⟨hCD, hy1, hy2⟩, heq⟩
    refine ⟨fun r ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
    · cases r using Fin.lastCases
      · change (Q'.C *ᵥ x + Q'.D *ᵥ yExt) (Fin.last (ml + 1)) ≤ Q'.b (Fin.last (ml + 1))
        rw [hlast, hb0.1, heq, sub_self]
      · rename_i r₁; cases r₁ using Fin.lastCases
        · change (Q'.C *ᵥ x + Q'.D *ᵥ yExt) (Fin.castSucc (Fin.last ml)) ≤
            Q'.b (Fin.castSucc (Fin.last ml))
          rw [hpen, hb0.2, heq]; linarith
        · rename_i r₀
          change (Q'.C *ᵥ x + Q'.D *ᵥ yExt) (Fin.castSucc (Fin.castSucc r₀)) ≤
            Q'.b (Fin.castSucc (Fin.castSucc r₀))
          rw [hinit r₀, hb_init r₀]; exact hCD r₀
    · cases q using Fin.lastCases
      · change Q'.yLb (Fin.last ny) ≤ yExt (Fin.last ny)
        simpa [Q', reformulateBilinearLL, heq] using hx.1 i₀
      · rename_i q'; change Q'.yLb q'.castSucc ≤ yExt q'.castSucc
        simpa [Q', reformulateBilinearLL, Fin.init] using hy1 q'
    · cases q using Fin.lastCases
      · change yExt (Fin.last ny) ≤ Q'.yUb (Fin.last ny)
        simpa [Q', reformulateBilinearLL, heq] using hx.2 i₀
      · rename_i q'; change yExt q'.castSucc ≤ Q'.yUb q'.castSucc
        simpa [Q', reformulateBilinearLL, Fin.init] using hy2 q'

/-- Evaluation of the reformulated lower-level objective when `yExt (Fin.last ny) = x i₀`. -/
theorem llObj_reformulateBilinearLL (Q : BilevelQP nx ny mu ml) (α : ℝ) (i₀ : Fin nx)
    (j₀ : Fin ny) (x : Fin nx → ℝ) (yExt : Fin (ny + 1) → ℝ)
    (hlast : yExt (Fin.last ny) = x i₀) :
    llObj (reformulateBilinearLL Q α i₀ j₀).Gl (reformulateBilinearLL Q α i₀ j₀).dl yExt =
      llObj Q.Gl Q.dl (Fin.init yExt) + α * x i₀ * Fin.init yExt j₀ := by
  simp only [llObj_apply, reformulateBilinearLL, dotProduct, mulVec, of_apply,
    Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc, Fin.init, hlast, ite_mul, zero_mul,
    add_zero]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

private theorem ulObj_reformulateBilinearLL (Q : BilevelQP nx ny mu ml) (α : ℝ) (i₀ : Fin nx)
    (j₀ : Fin ny) (x : Fin nx → ℝ) (yExt : Fin (ny + 1) → ℝ) :
    ulObj (reformulateBilinearLL Q α i₀ j₀) x yExt = ulObj Q x (Fin.init yExt) := by
  simp [ulObj_apply, reformulateBilinearLL, dotProduct, mulVec, Fin.sum_univ_castSucc, Fin.init]

/-- Preservation of the lower-level optimal-value function under `reformulateBilinearLL`. -/
theorem llOptVal_reformulateBilinearLL (Q : BilevelQP nx ny mu ml) (α : ℝ) (i₀ : Fin nx)
    (j₀ : Fin ny) {x : Fin nx → ℝ} (hx : x ∈ Set.Icc Q.xLb Q.xUb) :
    llOptVal (reformulateBilinearLL Q α i₀ j₀) x =
      sInf ((fun y ↦ llObj Q.Gl Q.dl y + α * x i₀ * y j₀) '' llFeasibleSet Q x) := by
  let Q' := reformulateBilinearLL Q α i₀ j₀
  have himg : llObj Q'.Gl Q'.dl '' llFeasibleSet Q' x =
      (fun y ↦ llObj Q.Gl Q.dl y + α * x i₀ * y j₀) '' llFeasibleSet Q x := by
    ext v; constructor
    · rintro ⟨yExt, hyExt, rfl⟩
      obtain ⟨hy, hlast⟩ := (mem_llFeasibleSet_reformulateBilinearLL_iff Q α i₀ j₀ hx yExt).mp hyExt
      exact ⟨Fin.init yExt, hy, (llObj_reformulateBilinearLL Q α i₀ j₀ x yExt hlast).symm⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Fin.snoc y (x i₀), ?_, ?_⟩
      · rw [mem_llFeasibleSet_reformulateBilinearLL_iff Q α i₀ j₀ hx, Fin.init_snoc, Fin.snoc_last]
        exact ⟨hy, rfl⟩
      · rw [llObj_reformulateBilinearLL Q α i₀ j₀ x _ (Fin.snoc_last _ _), Fin.init_snoc]
  rw [llOptVal_def, himg]

/-- Exact equivalence of bilevel feasibility under `reformulateBilinearLL`. -/
theorem isBilevelFeasible_reformulateBilinearLL_iff (Q : BilevelQP nx ny mu ml) (α : ℝ)
    (i₀ : Fin nx) (j₀ : Fin ny) (x : Fin nx → ℝ) (yExt : Fin (ny + 1) → ℝ) :
    IsBilevelFeasible (reformulateBilinearLL Q α i₀ j₀) x yExt ↔
      (Q.A *ᵥ x + Q.B *ᵥ Fin.init yExt ≤ Q.a ∧ Q.xLb ≤ x ∧ x ≤ Q.xUb ∧
        Fin.init yExt ∈ llFeasibleSet Q x ∧
        IsMinOn (fun y ↦ llObj Q.Gl Q.dl y + α * x i₀ * y j₀) (llFeasibleSet Q x)
          (Fin.init yExt)) ∧
      yExt (Fin.last ny) = x i₀ := by
  let Q' := reformulateBilinearLL Q α i₀ j₀
  have hAB_eq : Q'.A *ᵥ x + Q'.B *ᵥ yExt = Q.A *ᵥ x + Q.B *ᵥ Fin.init yExt := by
    ext k; simp [Q', reformulateBilinearLL, mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.init]
  constructor
  · rintro ⟨hAB, hx1, hx2, hyExt, hmin⟩
    obtain ⟨hy, hlast⟩ :=
      (mem_llFeasibleSet_reformulateBilinearLL_iff Q α i₀ j₀ ⟨hx1, hx2⟩ yExt).mp hyExt
    rw [hAB_eq] at hAB
    refine ⟨⟨hAB, hx1, hx2, hy, fun z hz ↦ ?_⟩, hlast⟩
    have hzExt : Fin.snoc z (x i₀) ∈ llFeasibleSet Q' x := by
      rw [mem_llFeasibleSet_reformulateBilinearLL_iff Q α i₀ j₀ ⟨hx1, hx2⟩, Fin.init_snoc,
        Fin.snoc_last]
      exact ⟨hz, rfl⟩
    have hle : llObj Q'.Gl Q'.dl yExt ≤ llObj Q'.Gl Q'.dl (Fin.snoc z (x i₀)) := hmin hzExt
    rwa [llObj_reformulateBilinearLL Q α i₀ j₀ x yExt hlast,
      llObj_reformulateBilinearLL Q α i₀ j₀ x (Fin.snoc z (x i₀)) (Fin.snoc_last _ _),
      Fin.init_snoc] at hle
  · rintro ⟨⟨hAB, hx1, hx2, hy, hmin⟩, hlast⟩
    refine ⟨by change Q'.A *ᵥ x + Q'.B *ᵥ yExt ≤ Q.a; rwa [hAB_eq], hx1, hx2,
      (mem_llFeasibleSet_reformulateBilinearLL_iff Q α i₀ j₀ ⟨hx1, hx2⟩ yExt).mpr ⟨hy, hlast⟩,
      fun zExt hzExt ↦ ?_⟩
    obtain ⟨hz, hzlast⟩ :=
      (mem_llFeasibleSet_reformulateBilinearLL_iff Q α i₀ j₀ ⟨hx1, hx2⟩ zExt).mp hzExt
    change llObj Q'.Gl Q'.dl yExt ≤ llObj Q'.Gl Q'.dl zExt
    rw [llObj_reformulateBilinearLL Q α i₀ j₀ x yExt hlast,
      llObj_reformulateBilinearLL Q α i₀ j₀ x zExt hzlast]
    exact hmin hz

/-- Exact equivalence of bilevel global optimality under `reformulateBilinearLL`. -/
theorem isBilevelOptimal_reformulateBilinearLL_iff (Q : BilevelQP nx ny mu ml) (α : ℝ)
    (i₀ : Fin nx) (j₀ : Fin ny) (x : Fin nx → ℝ) (yExt : Fin (ny + 1) → ℝ) :
    IsBilevelOptimal (reformulateBilinearLL Q α i₀ j₀) x yExt ↔
      IsBilevelFeasible (reformulateBilinearLL Q α i₀ j₀) x yExt ∧
      ∀ x' y', (Q.A *ᵥ x' + Q.B *ᵥ y' ≤ Q.a ∧ Q.xLb ≤ x' ∧ x' ≤ Q.xUb ∧
        y' ∈ llFeasibleSet Q x' ∧
        IsMinOn (fun z ↦ llObj Q.Gl Q.dl z + α * x' i₀ * z j₀) (llFeasibleSet Q x') y') →
        ulObj Q x (Fin.init yExt) ≤ ulObj Q x' y' := by
  refine ⟨fun ⟨hf, hopt⟩ ↦ ⟨hf, fun x' y' hb' ↦ ?_⟩, fun ⟨hf, hopt⟩ ↦ ⟨hf, fun x' yExt' hb' ↦ ?_⟩⟩
  · have hbExt : IsBilevelFeasible (reformulateBilinearLL Q α i₀ j₀) x' (Fin.snoc y' (x' i₀)) := by
      rw [isBilevelFeasible_reformulateBilinearLL_iff, Fin.init_snoc, Fin.snoc_last]
      exact ⟨hb', rfl⟩
    have hle := hopt x' (Fin.snoc y' (x' i₀)) hbExt
    rwa [ulObj_reformulateBilinearLL, ulObj_reformulateBilinearLL, Fin.init_snoc] at hle
  · rw [ulObj_reformulateBilinearLL, ulObj_reformulateBilinearLL]
    exact hopt x' (Fin.init yExt')
      ((isBilevelFeasible_reformulateBilinearLL_iff Q α i₀ j₀ x' yExt').mp hb').1

/-- Box-centered Lipschitz graph relaxation $\Omega(l, u)$ of $g$ with constant $L$. -/
def relaxedGraphBox {d : ℕ} (g : (Fin d → ℝ) → ℝ) (L : ℝ) (l u : Fin d → ℝ) :
    Set ((Fin d → ℝ) × ℝ) :=
  {p | l ≤ p.1 ∧ p.1 ≤ u ∧
    g ((1 / 2 : ℝ) • (l + u)) - (1 / 2 : ℝ) * L * eucNorm (u - l) ≤ p.2 ∧
    p.2 ≤ g ((1 / 2 : ℝ) • (l + u)) + (1 / 2 : ℝ) * L * eucNorm (u - l)}

theorem relaxedGraphBox_def {d : ℕ} (g : (Fin d → ℝ) → ℝ) (L : ℝ) (l u : Fin d → ℝ) :
    relaxedGraphBox g L l u = {p | l ≤ p.1 ∧ p.1 ≤ u ∧
      g ((1 / 2 : ℝ) • (l + u)) - (1 / 2 : ℝ) * L * eucNorm (u - l) ≤ p.2 ∧
      p.2 ≤ g ((1 / 2 : ℝ) • (l + u)) + (1 / 2 : ℝ) * L * eucNorm (u - l)} := rfl

@[simp, grind =]
theorem mem_relaxedGraphBox_iff {d : ℕ} {g : (Fin d → ℝ) → ℝ} {L : ℝ} {l u : Fin d → ℝ}
    {p : (Fin d → ℝ) × ℝ} :
    p ∈ relaxedGraphBox g L l u ↔ l ≤ p.1 ∧ p.1 ≤ u ∧
      g ((1 / 2 : ℝ) • (l + u)) - (1 / 2 : ℝ) * L * eucNorm (u - l) ≤ p.2 ∧
      p.2 ≤ g ((1 / 2 : ℝ) • (l + u)) + (1 / 2 : ℝ) * L * eucNorm (u - l) := Iff.rfl

/-- Joint linear constraints of the bilevel master problem on `(x, y, η₁, η₂)`. -/
def IsBilevelMasterLinFeasible (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ)
    (y : Fin ny → ℝ) (η₁ η₂ : ℝ) : Prop :=
  Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧
    Q.xLb ≤ x ∧ x ≤ Q.xUb ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb ∧ η₂ - η₁ ≤ 0

theorem isBilevelMasterLinFeasible_def (Q : BilevelQP nx ny mu ml) (x : Fin nx → ℝ)
    (y : Fin ny → ℝ) (η₁ η₂ : ℝ) :
    IsBilevelMasterLinFeasible Q x y η₁ η₂ =
      (Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧
        Q.xLb ≤ x ∧ x ≤ Q.xUb ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb ∧ η₂ - η₁ ≤ 0) := rfl

@[simp, grind =]
theorem isBilevelMasterLinFeasible_iff {Q : BilevelQP nx ny mu ml} {x : Fin nx → ℝ}
    {y : Fin ny → ℝ} {η₁ η₂ : ℝ} :
    IsBilevelMasterLinFeasible Q x y η₁ η₂ ↔
      Q.A *ᵥ x + Q.B *ᵥ y ≤ Q.a ∧ Q.C *ᵥ x + Q.D *ᵥ y ≤ Q.b ∧
        Q.xLb ≤ x ∧ x ≤ Q.xUb ∧ Q.yLb ≤ y ∧ y ≤ Q.yUb ∧ η₂ - η₁ ≤ 0 := Iff.rfl

/-- **Box filtering equivalence.** Discarding `x`-boxes disjoint from $\mathcal{F}_x$ and
`y`-boxes disjoint from $\mathcal{F}_y$ leaves the master-feasible set of `(x, y, η₁, η₂)`
unchanged. -/
theorem bilevelBoxFilter_equiv (Q : BilevelQP nx ny mu ml) (Lφ Lf : ℝ)
    {ιx ιy : Type*} {Jx Jx' : Set ιx} {Jy Jy' : Set ιy}
    (xl xu : ιx → Fin nx → ℝ) (yl yu : ιy → Fin ny → ℝ) (hJx_sub : Jx' ⊆ Jx)
    (hJx_keep : ∀ j ∈ Jx, (Set.Icc (xl j) (xu j) ∩ bilevelProjX Q).Nonempty → j ∈ Jx')
    (hJy_sub : Jy' ⊆ Jy)
    (hJy_keep : ∀ k ∈ Jy, (Set.Icc (yl k) (yu k) ∩ bilevelProjY Q).Nonempty → k ∈ Jy')
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) (η₁ η₂ : ℝ) :
    (IsBilevelMasterLinFeasible Q x y η₁ η₂ ∧
        (x, η₁) ∈ (⋃ j ∈ Jx', relaxedGraphBox (llOptVal Q) Lφ (xl j) (xu j)) ∧
        (y, η₂) ∈ (⋃ k ∈ Jy', relaxedGraphBox (llObj Q.Gl Q.dl) Lf (yl k) (yu k))) ↔
      (IsBilevelMasterLinFeasible Q x y η₁ η₂ ∧
        (x, η₁) ∈ (⋃ j ∈ Jx, relaxedGraphBox (llOptVal Q) Lφ (xl j) (xu j)) ∧
        (y, η₂) ∈ (⋃ k ∈ Jy, relaxedGraphBox (llObj Q.Gl Q.dl) Lf (yl k) (yu k))) := by
  refine ⟨fun ⟨hl, hxU, hyU⟩ ↦ ⟨hl, Set.biUnion_mono hJx_sub (fun _ _ ↦ Subset.rfl) hxU,
    Set.biUnion_mono hJy_sub (fun _ _ ↦ Subset.rfl) hyU⟩, ?_⟩
  rintro ⟨⟨hAB, hCD, hx1, hx2, hy1, hy2, hη⟩, hxU, hyU⟩
  obtain ⟨j, hjJx, hjMem⟩ := Set.mem_iUnion₂.mp hxU
  obtain ⟨k, hkJy, hkMem⟩ := Set.mem_iUnion₂.mp hyU
  exact ⟨⟨hAB, hCD, hx1, hx2, hy1, hy2, hη⟩,
    Set.mem_biUnion (hJx_keep j hjJx ⟨x, ⟨hjMem.1, hjMem.2.1⟩, ⟨hx1, hx2⟩, y, hAB, hCD, hy1,
      hy2⟩) hjMem,
    Set.mem_biUnion (hJy_keep k hkJy ⟨y, ⟨hkMem.1, hkMem.2.1⟩, ⟨hy1, hy2⟩, x, hAB, hCD, hx1,
      hx2⟩) hkMem⟩

/-- Bilinear lower-level objective
$f(y, x) = \frac{1}{2} y^\top E y + y^\top F^\top x + e^\top y$. -/
def bilinearLLObj (E : Matrix (Fin ny) (Fin ny) ℝ) (F : Matrix (Fin nx) (Fin ny) ℝ)
    (e y : Fin ny → ℝ) (x : Fin nx → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct y (E *ᵥ y) + dotProduct y (Fᵀ *ᵥ x) + dotProduct e y

theorem bilinearLLObj_def (E : Matrix (Fin ny) (Fin ny) ℝ) (F : Matrix (Fin nx) (Fin ny) ℝ)
    (e y : Fin ny → ℝ) (x : Fin nx → ℝ) :
    bilinearLLObj E F e y x =
      (1 / 2 : ℝ) * dotProduct y (E *ᵥ y) + dotProduct y (Fᵀ *ᵥ x) + dotProduct e y := rfl

@[simp, grind =]
theorem bilinearLLObj_apply (E : Matrix (Fin ny) (Fin ny) ℝ) (F : Matrix (Fin nx) (Fin ny) ℝ)
    (e y : Fin ny → ℝ) (x : Fin nx → ℝ) :
    bilinearLLObj E F e y x =
      (1 / 2 : ℝ) * dotProduct y (E *ᵥ y) + dotProduct y (Fᵀ *ᵥ x) + dotProduct e y := rfl

/-- Block-matrix quadratic form representation of `bilinearLLObj`. -/
theorem bilinearLLObj_eq_fromBlocks (E : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ) (e y : Fin ny → ℝ) (x : Fin nx → ℝ) :
    bilinearLLObj E F e y x =
      (1 / 2 : ℝ) *
        dotProduct (Sum.elim y x) (Matrix.fromBlocks E Fᵀ F 0 *ᵥ Sum.elim y x) +
        dotProduct (Sum.elim e 0) (Sum.elim y x) := by
  have helim_dot {u₁ u₂ : Fin ny → ℝ} {v₁ v₂ : Fin nx → ℝ} :
      dotProduct (Sum.elim u₁ v₁) (Sum.elim u₂ v₂) = dotProduct u₁ u₂ + dotProduct v₁ v₂ := by
    simp [dotProduct, Fintype.sum_sum_type]
  simp only [bilinearLLObj_apply, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, add_zero, helim_dot, dotProduct_add, zero_dotProduct,
    (dotProduct_transpose_mulVec F y x).symm]
  ring

/-- Box-constrained bilinear lower-level optimal-value function
$\varphi(x) = \inf_{y \in B(\underline{y}, \bar{y})} f(y, x)$. -/
def bilinearLLVal (E : Matrix (Fin ny) (Fin ny) ℝ) (F : Matrix (Fin nx) (Fin ny) ℝ)
    (e yLb yUb : Fin ny → ℝ) (x : Fin nx → ℝ) : ℝ :=
  sInf ((fun y ↦ bilinearLLObj E F e y x) '' Set.Icc yLb yUb)

theorem bilinearLLVal_def (E : Matrix (Fin ny) (Fin ny) ℝ) (F : Matrix (Fin nx) (Fin ny) ℝ)
    (e yLb yUb : Fin ny → ℝ) (x : Fin nx → ℝ) :
    bilinearLLVal E F e yLb yUb x =
      sInf ((fun y ↦ bilinearLLObj E F e y x) '' Set.Icc yLb yUb) := rfl

/-- Tighter Lipschitz constant $L_F = \max_{y \in B(\underline{y}, \bar{y})} \|F y\|_2$ for
box-constrained bilinear lower levels. -/
def bilinearLipConst (F : Matrix (Fin nx) (Fin ny) ℝ) (yLb yUb : Fin ny → ℝ) : ℝ :=
  sSup ((fun y ↦ eucNorm (F *ᵥ y)) '' Set.Icc yLb yUb)

theorem bilinearLipConst_def (F : Matrix (Fin nx) (Fin ny) ℝ) (yLb yUb : Fin ny → ℝ) :
    bilinearLipConst F yLb yUb = sSup ((fun y ↦ eucNorm (F *ᵥ y)) '' Set.Icc yLb yUb) := rfl

/-- **Tighter Lipschitz constant $L_F$ for box-constrained bilinear lower levels.**
Whenever $\underline{y} \le \bar{y}$, for all $\hat{x}, \tilde{x} \in \mathbb{R}^{n_x}$,
$|\varphi(\hat{x}) - \varphi(\tilde{x})| \le L_F \|\hat{x} - \tilde{x}\|_2$. -/
theorem abs_bilinearLLVal_sub_le (E : Matrix (Fin ny) (Fin ny) ℝ) (F : Matrix (Fin nx) (Fin ny) ℝ)
    (e : Fin ny → ℝ) {yLb yUb : Fin ny → ℝ} (hy : yLb ≤ yUb) (xHat xTilde : Fin nx → ℝ) :
    |bilinearLLVal E F e yLb yUb xHat - bilinearLLVal E F e yLb yUb xTilde| ≤
      bilinearLipConst F yLb yUb * eucNorm (xHat - xTilde) := by
  have hcomp_F :=
    (isCompact_pi_Icc yLb yUb).image (continuous_eucNorm.comp (continuous_mulVec_const F))
  have hmin_ex (x : Fin nx → ℝ) : ∃ yStar ∈ Set.Icc yLb yUb,
      IsMinOn (fun y ↦ bilinearLLObj E F e y x) (Set.Icc yLb yUb) yStar ∧
        bilinearLLObj E F e yStar x = bilinearLLVal E F e yLb yUb x := by
    have hcont : Continuous fun y : Fin ny → ℝ ↦ bilinearLLObj E F e y x := by
      have heq : (fun y ↦ bilinearLLObj E F e y x) = llObj E (Fᵀ *ᵥ x + e) := by
        ext y; simp [bilinearLLObj_apply, llObj_apply, add_dotProduct, dotProduct_comm y (Fᵀ *ᵥ x)]
        ring
      rw [heq]; exact continuous_llObj E (Fᵀ *ᵥ x + e)
    exact exists_min_sInf_on (isCompact_pi_Icc yLb yUb) ⟨yLb, Set.left_mem_Icc.mpr hy⟩ hcont
  have hone_side : ∀ u v : Fin nx → ℝ,
      bilinearLLVal E F e yLb yUb u - bilinearLLVal E F e yLb yUb v ≤
        bilinearLipConst F yLb yUb * eucNorm (u - v) := by
    intro u v
    obtain ⟨yV, hyV, _, hvalV⟩ := hmin_ex v
    obtain ⟨_, _, hminU, hvalU⟩ := hmin_ex u
    have hval_u_le : bilinearLLVal E F e yLb yUb u ≤ bilinearLLObj E F e yV u := by
      rw [← hvalU]; exact hminU hyV
    have hdiff_eq : bilinearLLObj E F e yV u - bilinearLLObj E F e yV v =
        dotProduct (F *ᵥ yV) (u - v) := by
      calc bilinearLLObj E F e yV u - bilinearLLObj E F e yV v
          = dotProduct yV (Fᵀ *ᵥ u) - dotProduct yV (Fᵀ *ᵥ v) := by simp [bilinearLLObj_apply]
        _ = dotProduct yV (Fᵀ *ᵥ (u - v)) := by rw [mulVec_sub, dotProduct_sub]
        _ = dotProduct (F *ᵥ yV) (u - v) := by rw [dotProduct_transpose_mulVec, dotProduct_comm]
    calc bilinearLLVal E F e yLb yUb u - bilinearLLVal E F e yLb yUb v
        ≤ dotProduct (F *ᵥ yV) (u - v) := by linarith
      _ ≤ eucNorm (F *ᵥ yV) * eucNorm (u - v) :=
          (le_abs_self _).trans (abs_dotProduct_le_eucNorm_mul _ _)
      _ ≤ bilinearLipConst F yLb yUb * eucNorm (u - v) :=
          mul_le_mul_of_nonneg_right (le_csSup hcomp_F.bddAbove ⟨yV, hyV, rfl⟩) (eucNorm_nonneg _)
  rw [abs_sub_le_iff]
  refine ⟨hone_side xHat xTilde, ?_⟩
  have hrev := hone_side xTilde xHat
  rwa [eucNorm_sub_comm xTilde xHat] at hrev

/-- Bilevel master-problem Big-$M$: maximum of $\|\bar{y} - \underline{y}\|_\infty$,
$\|\bar{x} - \underline{x}\|_\infty$, and the oscillation of $f$ on $B(\underline{y}, \bar{y})$. -/
def bilevelBigM (Q : BilevelQP nx ny mu ml) : ℝ :=
  max (max ‖Q.yUb - Q.yLb‖ ‖Q.xUb - Q.xLb‖)
    (sSup (llObj Q.Gl Q.dl '' Set.Icc Q.yLb Q.yUb) -
      sInf (llObj Q.Gl Q.dl '' Set.Icc Q.yLb Q.yUb))

theorem bilevelBigM_def (Q : BilevelQP nx ny mu ml) :
    bilevelBigM Q = max (max ‖Q.yUb - Q.yLb‖ ‖Q.xUb - Q.xLb‖)
      (sSup (llObj Q.Gl Q.dl '' Set.Icc Q.yLb Q.yUb) -
        sInf (llObj Q.Gl Q.dl '' Set.Icc Q.yLb Q.yUb)) := rfl

private theorem norm_sub_le_norm_Icc {d : ℕ} {l u v₁ v₂ : Fin d → ℝ} (hv₁ : v₁ ∈ Set.Icc l u)
    (hv₂ : v₂ ∈ Set.Icc l u) : ‖v₁ - v₂‖ ≤ ‖u - l‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
    have h1 : |v₁ i - v₂ i| ≤ u i - l i :=
      abs_le.mpr ⟨by linarith [hv₁.1 i, hv₂.2 i], by linarith [hv₁.2 i, hv₂.1 i]⟩
    have h2 : u i - l i ≤ ‖u - l‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - l) i)
    simpa [Real.norm_eq_abs] using h1.trans h2

/-- Sup-norm bound $\|x_1 - x_2\|_\infty \le M$ across $B(\underline{x}, \bar{x})$. -/
theorem norm_sub_le_bilevelBigM_x {Q : BilevelQP nx ny mu ml}
    {x₁ x₂ : Fin nx → ℝ} (hx₁ : x₁ ∈ Set.Icc Q.xLb Q.xUb) (hx₂ : x₂ ∈ Set.Icc Q.xLb Q.xUb) :
    ‖x₁ - x₂‖ ≤ bilevelBigM Q :=
  (norm_sub_le_norm_Icc hx₁ hx₂).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- Sup-norm bound $\|y_1 - y_2\|_\infty \le M$ across $B(\underline{y}, \bar{y})$. -/
theorem norm_sub_le_bilevelBigM_y {Q : BilevelQP nx ny mu ml}
    {y₁ y₂ : Fin ny → ℝ} (hy₁ : y₁ ∈ Set.Icc Q.yLb Q.yUb) (hy₂ : y₂ ∈ Set.Icc Q.yLb Q.yUb) :
    ‖y₁ - y₂‖ ≤ bilevelBigM Q :=
  (norm_sub_le_norm_Icc hy₁ hy₂).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Oscillation bound $|f(y_1) - f(y_2)| \le M$ across $B(\underline{y}, \bar{y})$. -/
theorem abs_llObj_sub_le_bilevelBigM {Q : BilevelQP nx ny mu ml}
    {y₁ y₂ : Fin ny → ℝ} (hy₁ : y₁ ∈ Set.Icc Q.yLb Q.yUb) (hy₂ : y₂ ∈ Set.Icc Q.yLb Q.yUb) :
    |llObj Q.Gl Q.dl y₁ - llObj Q.Gl Q.dl y₂| ≤ bilevelBigM Q := by
  have hc := (isCompact_pi_Icc Q.yLb Q.yUb).image (continuous_llObj Q.Gl Q.dl)
  have h1 := csInf_le hc.bddBelow ⟨y₁, hy₁, rfl⟩; have h2 := le_csSup hc.bddAbove ⟨y₁, hy₁, rfl⟩
  have h3 := csInf_le hc.bddBelow ⟨y₂, hy₂, rfl⟩; have h4 := le_csSup hc.bddAbove ⟨y₂, hy₂, rfl⟩
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_max_right _ _)

/-- Oscillation bound $|\varphi(x_1) - \varphi(x_2)| \le M$ across $B(\underline{x}, \bar{x})$
under `HasNonemptyLLPolyhedra Q`. -/
theorem abs_llOptVal_sub_le_bilevelBigM {Q : BilevelQP nx ny mu ml}
    (hLL : HasNonemptyLLPolyhedra Q) {x₁ x₂ : Fin nx → ℝ}
    (hx₁ : x₁ ∈ Set.Icc Q.xLb Q.xUb) (hx₂ : x₂ ∈ Set.Icc Q.xLb Q.xUb) :
    |llOptVal Q x₁ - llOptVal Q x₂| ≤ bilevelBigM Q := by
  obtain ⟨y₁, hy₁, _, hval₁⟩ := exists_llMinimizer_of_mem_Icc hLL hx₁
  obtain ⟨y₂, hy₂, _, hval₂⟩ := exists_llMinimizer_of_mem_Icc hLL hx₂
  rw [← hval₁, ← hval₂]
  exact abs_llObj_sub_le_bilevelBigM (llFeasibleSet_subset_Icc Q x₁ hy₁)
    (llFeasibleSet_subset_Icc Q x₂ hy₂)

end ImplementationDetails

/-! ### Concrete 2x2 non-vacuity witness with indefinite lower-level Hessian -/

/-- Concrete `nx = 2`, `ny = 2`, `mu = 1`, `ml = 1` bilevel QP instance with strictly convex
upper-level Hessians, symmetric **indefinite** lower-level Hessian
$G_{\mathrm{l}} = \mathrm{diag}(1, -2)$, active coupling $C \neq 0$, $D \neq 0$, and nonempty
lower-level polyhedron $\mathcal{T}(x)$ for every $x \in [0, 1]^2$. -/
def indefiniteBilevelWitness : BilevelQP 2 2 1 1 where
  Hu := Matrix.diagonal ![2, 1]
  cu := ![-1, 0]
  Gu := Matrix.diagonal ![1, 1]
  du := ![0, -1]
  Gl := Matrix.diagonal ![1, -2]
  dl := ![0, 0]
  A := Matrix.of fun _ _ ↦ 1
  B := Matrix.of fun _ _ ↦ 1
  a := fun _ ↦ 4
  C := Matrix.of fun _ i ↦ if i = 0 then 1 else 0
  D := Matrix.of fun _ _ ↦ 1
  b := fun _ ↦ 3 / 2
  xLb := ![0, 0]
  xUb := ![1, 1]
  yLb := ![0, 0]
  yUb := ![1, 1]

/-- Standing matrix and box conditions hold for `indefiniteBilevelWitness`. -/
theorem isWellPosedBilevelQP_indefiniteBilevelWitness :
    IsWellPosedBilevelQP indefiniteBilevelWitness :=
  ⟨Matrix.PosSemidef.diagonal (fun i ↦ by fin_cases i <;> simp),
    Matrix.PosSemidef.diagonal (fun j ↦ by fin_cases j <;> simp),
    Matrix.isSymm_diagonal _, fun i ↦ by fin_cases i <;> simp [indefiniteBilevelWitness],
    fun j ↦ by fin_cases j <;> simp [indefiniteBilevelWitness]⟩

/-- The lower-level Hessian $G_{\mathrm{l}} = \mathrm{diag}(1, -2)$ of `indefiniteBilevelWitness`
is genuinely indefinite (`¬ Gl.PosSemidef`). -/
theorem not_posSemidef_Gl_indefiniteBilevelWitness :
    ¬ indefiniteBilevelWitness.Gl.PosSemidef := fun hpsd ↦ by
  have h := (Matrix.posSemidef_diagonal_iff.mp hpsd) 1; norm_num at h

/-- Lower-level nonemptiness (`HasNonemptyLLPolyhedra`) holds on `indefiniteBilevelWitness`. -/
theorem hasNonemptyLLPolyhedra_indefiniteBilevelWitness :
    HasNonemptyLLPolyhedra indefiniteBilevelWitness := fun x hx ↦
  ⟨![0, 0], fun k ↦ by
      rw [Subsingleton.elim k 0]
      have hx0 : x 0 ≤ 1 := hx.2 0
      have h : (indefiniteBilevelWitness.C *ᵥ x + indefiniteBilevelWitness.D *ᵥ ![0, 0]) 0 = x 0 :=
        by simp [indefiniteBilevelWitness, mulVec, dotProduct]
      rw [h]; change x 0 ≤ 3 / 2; linarith,
    fun j ↦ by fin_cases j <;> simp [indefiniteBilevelWitness],
    fun j ↦ by fin_cases j <;> simp [indefiniteBilevelWitness]⟩

/-- Joint intended-domain non-vacuity certificate: `indefiniteBilevelWitness` simultaneously
satisfies `IsWellPosedBilevelQP`, `HasNonemptyLLPolyhedra`, `¬ Gl.PosSemidef`, `C ≠ 0`, `D ≠ 0`,
and admits a global Lipschitz constant $L > 0$ for $\varphi$. -/
theorem indefiniteBilevelWitness_joint_nonvacuous :
    IsWellPosedBilevelQP indefiniteBilevelWitness ∧
      HasNonemptyLLPolyhedra indefiniteBilevelWitness ∧
      ¬ indefiniteBilevelWitness.Gl.PosSemidef ∧
      indefiniteBilevelWitness.C ≠ 0 ∧
      indefiniteBilevelWitness.D ≠ 0 ∧
      ∃ L > 0, ∀ x ∈ Set.Icc indefiniteBilevelWitness.xLb indefiniteBilevelWitness.xUb,
        ∀ xTilde ∈ Set.Icc indefiniteBilevelWitness.xLb indefiniteBilevelWitness.xUb,
          |llOptVal indefiniteBilevelWitness xTilde - llOptVal indefiniteBilevelWitness x| ≤
            L * eucNorm (xTilde - x) :=
  ⟨isWellPosedBilevelQP_indefiniteBilevelWitness,
    hasNonemptyLLPolyhedra_indefiniteBilevelWitness,
    not_posSemidef_Gl_indefiniteBilevelWitness,
    fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; norm_num [indefiniteBilevelWitness] at h0,
    fun h ↦ by have h0 := congr_fun (congr_fun h 0) 0; norm_num [indefiniteBilevelWitness] at h0,
    exists_lipschitz_llOptVal hasNonemptyLLPolyhedra_indefiniteBilevelWitness
      isWellPosedBilevelQP_indefiniteBilevelWitness.2.2.1⟩

end Papers.arxiv_2208_06444
