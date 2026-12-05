module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Guthrie, "Inner and Outer Approximations of Star-Convex Semialgebraic Sets",
arXiv:2203.13071 (v1), https://arxiv.org/abs/2203.13071.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Geometry.Convex.StarKernel
public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Basic Definitions: Semialgebraic Sets, Active Boundaries, and Polynomial Gradients

This module introduces the basic mathematical objects used throughout the formalization of
James Guthrie's paper *Inner and Outer Approximations of Star-Convex Semialgebraic Sets*
(`arXiv:2203.13071`):

- **Basic closed semialgebraic sets (`Papers.arxiv_2203_13071.semialgebraicSet`)**: given a
  family of polynomials $g : \mathrm{Fin}\, m \to \mathbb{R}[x_1, \dots, x_n]$ on
  $\mathbb{R}^n = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\, n)$, the $1$-sublevel
  intersection $\mathcal{X} = \{ x \in \mathbb{R}^n \mid \forall i,\; g_i(x) \le 1 \}$ (closed
  by `isClosed_semialgebraicSet`).
- **Sublevel sets and complement closures (`Papers.arxiv_2203_13071.sublevelSet`,
  `complClosure`)**: the $\alpha$-sublevel set $\{ x \mid f(x) \le \alpha \}$ and
  the closed outer complement approximation
  $\bar{\mathcal{X}} = \bigcup_{i=1}^m \{ x \in \mathbb{R}^n \mid g_i(x) \ge 1 \}$, together with
  the inclusion $\mathcal{X}^{\mathsf{c}} \subseteq \bar{\mathcal{X}}$.
- **Active boundary decomposition (`Papers.arxiv_2203_13071.activeBoundary`,
  `activeBoundaryUnion`, `BoundarySample`)**: the active boundary
  faces $\partial \mathcal{X}_i = \{ x \in \mathbb{R}^n \mid
  g_i(x) = 1 \wedge \forall j,\; g_j(x) \le 1 \}$,
  their union $\bigcup_{i=1}^m \partial \mathcal{X}_i$, sampled active boundary points
  `BoundarySample g`, and the topological frontier inclusion
  $\mathrm{frontier}(\mathcal{X}) \subseteq \bigcup_{i=1}^m \partial \mathcal{X}_i$.
- **Polynomial evaluation, Euclidean gradients, and scaling/translation actions**:
  `evalPoly`, `polyGrad`, Fréchet differentiability and exact
  gradient identity `hasGradientAt_evalPoly`, directional derivative formula along
  line segments, and coordinate scaling `Papers.arxiv_2203_13071.scalePoly` and translation
  `Papers.arxiv_2203_13071.translatePoly` on `MvPolynomial (Fin n) ℝ` preserving `IsSumSq` and total
  degree.

## Main declarations

- `evalPoly`, `sublevelSet`, `semialgebraicSet`,
  `Papers.arxiv_2203_13071.complClosure`, `Papers.arxiv_2203_13071.activeBoundary`,
  `Papers.arxiv_2203_13071.activeBoundaryUnion`, `Papers.arxiv_2203_13071.BoundarySample`.
- `isClosed_semialgebraicSet`, `isClosed_complClosure`,
  `Papers.arxiv_2203_13071.compl_semialgebraicSet_subset_complClosure`,
  `Papers.arxiv_2203_13071.frontier_semialgebraicSet_subset_activeBoundaryUnion`.
- `Papers.arxiv_2203_13071.polyGrad`, `Papers.arxiv_2203_13071.hasGradientAt_evalPoly`,
  `Papers.arxiv_2203_13071.hasDerivAt_evalPoly_segment`.
- `Papers.arxiv_2203_13071.scalePoly`, `Papers.arxiv_2203_13071.translatePoly`,
  `Papers.arxiv_2203_13071.evalPoly_scalePoly`, `Papers.arxiv_2203_13071.evalPoly_translatePoly`,
  `Papers.arxiv_2203_13071.isSumSq_scalePoly`, `Papers.arxiv_2203_13071.isSumSq_translatePoly`.

## Source correspondence

Corresponds to `ms.tex`:
- Equation `(1)` (`\label{eqn:setX}`): `Papers.arxiv_2203_13071.semialgebraicSet`.
- Section 1.2 (Notation): `Papers.arxiv_2203_13071.sublevelSet`, `Papers.arxiv_2203_13071.evalPoly`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_tfae`.
- Section 2 (Definition 1, Eq. `(2)`): `Convex.starKernel`, `Convex.IsStarConvex`,
  `Convex.convex_starKernel`, `Convex.starKernel_eq_self`.
- Section 4, Equation `(6)`: `Papers.arxiv_2203_13071.complClosure`,
  `Papers.arxiv_2203_13071.compl_semialgebraicSet_subset_complClosure`.
- Section 5, Equations `(12)`–`(13)` & Section 5.1: `Papers.arxiv_2203_13071.activeBoundary`,
  `Papers.arxiv_2203_13071.activeBoundaryUnion`, `Papers.arxiv_2203_13071.BoundarySample`,
  `Papers.arxiv_2203_13071.frontier_semialgebraicSet_subset_activeBoundaryUnion`.
-/

@[expose] public section

open MvPolynomial Set Filter
open scoped Pointwise Topology

namespace Papers.arxiv_2203_13071

section BasicSets

variable {n m : ℕ}

/-- Evaluate a real multivariate polynomial `p : MvPolynomial (Fin n) ℝ` at a point
`x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def evalPoly (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval (fun i ↦ x.ofLp i) p

/-- Definitional unfolding of `Papers.arxiv_2203_13071.evalPoly`. -/
theorem evalPoly_def (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalPoly p x = MvPolynomial.eval (fun i ↦ x.ofLp i) p := rfl

@[simp, grind =]
theorem evalPoly_C (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalPoly (C r) x = r := by
  simp [evalPoly_def]

@[simp, grind =]
theorem evalPoly_X (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    evalPoly (X i) x = x.ofLp i := by
  simp [evalPoly_def]

@[simp, grind =]
theorem evalPoly_zero (x : EuclideanSpace ℝ (Fin n)) : evalPoly 0 x = 0 := by
  simp [evalPoly_def]

@[simp, grind =]
theorem evalPoly_one (x : EuclideanSpace ℝ (Fin n)) : evalPoly 1 x = 1 := by
  simp [evalPoly_def]

@[simp, grind =]
theorem evalPoly_add (p q : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalPoly (p + q) x = evalPoly p x + evalPoly q x := by
  simp [evalPoly_def]

@[simp, grind =]
theorem evalPoly_sub (p q : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalPoly (p - q) x = evalPoly p x - evalPoly q x := by
  simp [evalPoly_def]

@[simp, grind =]
theorem evalPoly_neg (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalPoly (-p) x = -evalPoly p x := by
  simp [evalPoly_def]

@[simp, grind =]
theorem evalPoly_mul (p q : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalPoly (p * q) x = evalPoly p x * evalPoly q x := by
  simp [evalPoly_def]

@[simp, grind =]
theorem evalPoly_pow (p : MvPolynomial (Fin n) ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    evalPoly (p ^ k) x = evalPoly p x ^ k := by
  simp [evalPoly_def]

@[simp, grind =]
theorem evalPoly_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalPoly (∑ i ∈ s, f i) x = ∑ i ∈ s, evalPoly (f i) x := by
  simp [evalPoly_def]

/-- Every real sum-of-squares polynomial evaluates nonnegatively at every Euclidean point. -/
theorem evalPoly_nonneg_of_isSumSq {p : MvPolynomial (Fin n) ℝ} (hp : IsSumSq p)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ evalPoly p x := by
  induction hp with
  | zero => simp
  | sq_add a _ ih =>
    rw [evalPoly_add, evalPoly_mul]
    exact add_nonneg (mul_self_nonneg _) ih

/-- The `α`-sublevel set `{ x ∈ ℝ^n | f(x) ≤ α }` of a function `f : EuclideanSpace ℝ (Fin n) → ℝ`.
-/
def sublevelSet (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | f x ≤ α}

/-- Definitional unfolding of `Papers.arxiv_2203_13071.sublevelSet`. -/
theorem sublevelSet_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) :
    sublevelSet f α = {x | f x ≤ α} := rfl

/-- Membership characterization of `Papers.arxiv_2203_13071.sublevelSet`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sublevelSet f α ↔ f x ≤ α := Iff.rfl

/-- The basic closed semialgebraic set `{ x ∈ ℝ^n | ∀ i, g_i(x) ≤ 1 }` defined by a polynomial
family `g : Fin m → MvPolynomial (Fin n) ℝ`. -/
def semialgebraicSet (g : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin m, evalPoly (g i) x ≤ 1}

/-- Definitional unfolding of `Papers.arxiv_2203_13071.semialgebraicSet`. -/
theorem semialgebraicSet_def (g : Fin m → MvPolynomial (Fin n) ℝ) :
    semialgebraicSet g = {x | ∀ i : Fin m, evalPoly (g i) x ≤ 1} := rfl

/-- Membership characterization of `Papers.arxiv_2203_13071.semialgebraicSet`. -/
@[simp, grind =]
theorem mem_semialgebraicSet_iff {g : Fin m → MvPolynomial (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ semialgebraicSet g ↔ ∀ i : Fin m, evalPoly (g i) x ≤ 1 := Iff.rfl

/-- The outer union `⋃ i, { x ∈ ℝ^n | g_i(x) ≥ 1 }` covering `(semialgebraicSet g)ᶜ` with
non-strict inequalities. -/
def complClosure (g : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ i : Fin m, {x | 1 ≤ evalPoly (g i) x}

/-- Definitional unfolding of `Papers.arxiv_2203_13071.complClosure`. -/
theorem complClosure_def (g : Fin m → MvPolynomial (Fin n) ℝ) :
    complClosure g = ⋃ i : Fin m, {x | 1 ≤ evalPoly (g i) x} := rfl

/-- Membership characterization of `Papers.arxiv_2203_13071.complClosure`. -/
@[simp, grind =]
theorem mem_complClosure_iff {g : Fin m → MvPolynomial (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ complClosure g ↔ ∃ i : Fin m, 1 ≤ evalPoly (g i) x := by
  simp [complClosure_def]

/-- The complement of `semialgebraicSet g` is contained in `complClosure g`. -/
theorem compl_semialgebraicSet_subset_complClosure (g : Fin m → MvPolynomial (Fin n) ℝ) :
    (semialgebraicSet g)ᶜ ⊆ complClosure g := by
  intro x hx
  simp only [mem_compl_iff, mem_semialgebraicSet_iff, not_forall, not_le] at hx
  obtain ⟨i, hi⟩ := hx
  exact mem_complClosure_iff.mpr ⟨i, hi.le⟩

/-- The `i`-th active boundary face `{ x ∈ ℝ^n | g_i(x) = 1 ∧ ∀ j, g_j(x) ≤ 1 }`. -/
def activeBoundary (g : Fin m → MvPolynomial (Fin n) ℝ) (i : Fin m) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | evalPoly (g i) x = 1 ∧ ∀ j : Fin m, evalPoly (g j) x ≤ 1}

/-- Definitional unfolding of `Papers.arxiv_2203_13071.activeBoundary`. -/
theorem activeBoundary_def (g : Fin m → MvPolynomial (Fin n) ℝ) (i : Fin m) :
    activeBoundary g i = {x | evalPoly (g i) x = 1 ∧ ∀ j : Fin m, evalPoly (g j) x ≤ 1} := rfl

/-- Membership characterization of `Papers.arxiv_2203_13071.activeBoundary`. -/
@[simp, grind =]
theorem mem_activeBoundary_iff {g : Fin m → MvPolynomial (Fin n) ℝ} {i : Fin m}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ activeBoundary g i ↔ evalPoly (g i) x = 1 ∧ ∀ j : Fin m, evalPoly (g j) x ≤ 1 :=
  Iff.rfl

/-- Every active boundary face is a subset of `semialgebraicSet g`. -/
theorem activeBoundary_subset_semialgebraicSet (g : Fin m → MvPolynomial (Fin n) ℝ) (i : Fin m) :
    activeBoundary g i ⊆ semialgebraicSet g :=
  fun _ hx ↦ hx.2

/-- The union `⋃ i, activeBoundary g i` of all active boundary faces. -/
def activeBoundaryUnion (g : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ i : Fin m, activeBoundary g i

/-- Definitional unfolding of `Papers.arxiv_2203_13071.activeBoundaryUnion`. -/
theorem activeBoundaryUnion_def (g : Fin m → MvPolynomial (Fin n) ℝ) :
    activeBoundaryUnion g = ⋃ i : Fin m, activeBoundary g i := rfl

/-- Membership characterization of `Papers.arxiv_2203_13071.activeBoundaryUnion`. -/
@[simp, grind =]
theorem mem_activeBoundaryUnion_iff {g : Fin m → MvPolynomial (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ activeBoundaryUnion g ↔ ∃ i : Fin m, x ∈ activeBoundary g i := by
  simp [activeBoundaryUnion_def]

/-- A sampled active boundary point of `semialgebraicSet g`: a point `point ∈ semialgebraicSet g`
together with a nonempty finite set `activeIdx` of active constraint indices attaining equality
`evalPoly (g i) point = 1`. -/
@[ext]
structure BoundarySample (g : Fin m → MvPolynomial (Fin n) ℝ) where
  /-- Sampled boundary point `point ∈ semialgebraicSet g`. -/
  point : EuclideanSpace ℝ (Fin n)
  /-- Proof that `point` belongs to `semialgebraicSet g`. -/
  mem_set : point ∈ semialgebraicSet g
  /-- Nonempty set of active constraint indices at `point`. -/
  activeIdx : Finset (Fin m)
  /-- Proof that at least one constraint is active at `point`. -/
  active_nonempty : activeIdx.Nonempty
  /-- Proof that every index in `activeIdx` attains `1` at `point`. -/
  active_eq : ∀ i ∈ activeIdx, evalPoly (g i) point = 1

/-- Every `BoundarySample g` lies in `activeBoundaryUnion g`. -/
theorem BoundarySample.mem_activeBoundaryUnion {g : Fin m → MvPolynomial (Fin n) ℝ}
    (s : BoundarySample g) : s.point ∈ activeBoundaryUnion g := by
  obtain ⟨i, hi⟩ := s.active_nonempty
  exact mem_activeBoundaryUnion_iff.mpr ⟨i, s.active_eq i hi, s.mem_set⟩

end BasicSets

/-! ### Polynomial gradients and differentiability on `EuclideanSpace ℝ (Fin n)` -/

section Calculus

variable {n m : ℕ}

/-- The Euclidean gradient vector `∇ p(x) ∈ EuclideanSpace ℝ (Fin n)` of a polynomial
`p : MvPolynomial (Fin n) ℝ` at `x`, whose `k`-th coordinate is `evalPoly (pderiv k p) x`. -/
noncomputable def polyGrad (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ evalPoly (MvPolynomial.pderiv k p) x)

/-- Definitional unfolding of `Papers.arxiv_2203_13071.polyGrad`. -/
theorem polyGrad_def (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyGrad p x = WithLp.toLp 2 (fun k : Fin n ↦ evalPoly (MvPolynomial.pderiv k p) x) := rfl

/-- Coordinate formula for `Papers.arxiv_2203_13071.polyGrad`. -/
@[simp, grind =]
theorem polyGrad_apply (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (polyGrad p x).ofLp k = evalPoly (MvPolynomial.pderiv k p) x := rfl

/-- Inner product with `polyGrad p x`: `⟪polyGrad p x, v⟫_ℝ = ∑ k, ∂_k p(x) * v_k`. -/
theorem inner_polyGrad (p : MvPolynomial (Fin n) ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (polyGrad p x) v = ∑ k : Fin n, evalPoly (MvPolynomial.pderiv k p) x * v.ofLp k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [polyGrad_apply, mul_comm]

/-- Polynomial evaluation is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_evalPoly (p : MvPolynomial (Fin n) ℝ) : Continuous (evalPoly p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have heq : evalPoly (C a : MvPolynomial (Fin n) ℝ) = fun _ ↦ a := funext (evalPoly_C a)
    rw [heq]
    exact continuous_const
  | add p q hp hq =>
    have heq : evalPoly (p + q) = fun x ↦ evalPoly p x + evalPoly q x := funext (evalPoly_add p q)
    rw [heq]
    exact hp.add hq
  | mul_X p i hp =>
    have heq : evalPoly (p * X i) = fun x ↦ evalPoly p x * x.ofLp i :=
      funext fun x ↦ by simp [evalPoly_mul, evalPoly_X]
    rw [heq]
    exact hp.mul ((EuclideanSpace.proj i).continuous)

/-- Polynomial gradient `polyGrad p` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_polyGrad (p : MvPolynomial (Fin n) ℝ) : Continuous (polyGrad p) := by
  have heq : polyGrad p =
      fun x ↦ WithLp.toLp 2 (fun k : Fin n ↦ evalPoly (MvPolynomial.pderiv k p) x) :=
    funext (polyGrad_def p)
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ continuous_evalPoly _)

/-- Every polynomial `evalPoly p` has Fréchet derivative `inner ℝ (polyGrad p x) ·` at `x`. -/
theorem hasFDerivAt_evalPoly (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (evalPoly p) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
      (polyGrad p x)) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hgrad : polyGrad (C a : MvPolynomial (Fin n) ℝ) x = 0 := by
      ext k; simp [polyGrad_apply]
    rw [hgrad, map_zero]
    have heq : evalPoly (C a : MvPolynomial (Fin n) ℝ) = fun _ ↦ a := funext (evalPoly_C a)
    rw [heq]
    exact hasFDerivAt_const a x
  | add p q hp hq =>
    have hgrad : polyGrad (p + q) x = polyGrad p x + polyGrad q x := by
      ext k; simp [polyGrad_apply, map_add]
    rw [hgrad, map_add]
    have heq : evalPoly (p + q) = fun y ↦ evalPoly p y + evalPoly q y := funext (evalPoly_add p q)
    rw [heq]
    exact HasFDerivAt.add hp hq
  | mul_X p i hp =>
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
    have hprod := HasFDerivAt.mul hp hproj
    have hgrad : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (polyGrad (p * X i) x)) =
        evalPoly p x • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) +
          x.ofLp i • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (polyGrad p x) := by
      ext v
      rw [InnerProductSpace.toDual_apply_apply, inner_polyGrad]
      simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        inner_polyGrad]
      have hterm : ∀ k : Fin n,
          evalPoly (MvPolynomial.pderiv k (p * X i)) x * v.ofLp k =
          (if k = i then evalPoly p x * v.ofLp i else 0) +
            x.ofLp i * (evalPoly (MvPolynomial.pderiv k p) x * v.ofLp k) := by
        intro k
        rw [MvPolynomial.pderiv_mul, evalPoly_add, evalPoly_mul, evalPoly_mul, evalPoly_X]
        by_cases hki : k = i
        · subst hki
          rw [MvPolynomial.pderiv_X_self, evalPoly_one, mul_one,
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
          ring
        · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hki), evalPoly_zero, mul_zero, add_zero,
            ite_eq_right_iff.mpr (fun h ↦ (hki h).elim), zero_add]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ← Finset.mul_sum]
      simp [PiLp.proj_apply]
    rw [hgrad]
    have heq : evalPoly (p * X i) = fun y ↦ evalPoly p y * y.ofLp i :=
      funext fun y ↦ by simp [evalPoly_mul, evalPoly_X]
    rw [heq]
    exact hprod

/-- Every polynomial `evalPoly p` has exact Euclidean gradient `polyGrad p x` at every point `x`. -/
theorem hasGradientAt_evalPoly (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (evalPoly p) (polyGrad p x) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_evalPoly p x)

/-- Directional derivative of `evalPoly p` along the affine line `t ↦ t • u + (1 - t) • v` at any
`t : ℝ`: its derivative is `⟪polyGrad p (t • u + (1 - t) • v), u - v⟫_ℝ`. -/
theorem hasDerivAt_evalPoly_segment (p : MvPolynomial (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ evalPoly p (s • u + (1 - s) • v))
      (inner ℝ (polyGrad p (t • u + (1 - t) • v)) (u - v)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • u) ((1 : ℝ) • u) t :=
    HasDerivAt.smul_const (hasDerivAt_id t) u
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1 : ℝ) t :=
    HasDerivAt.sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id t)
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) • v) ((0 - 1 : ℝ) • v) t :=
    HasDerivAt.smul_const hsub v
  have hline : HasDerivAt (fun s : ℝ ↦ s • u + (1 - s) • v) (u - v) t := by
    convert HasDerivAt.add h1 h2 using 1
    simp [sub_eq_add_neg]
  have hcomp := (hasFDerivAt_evalPoly p (t • u + (1 - t) • v)).comp_hasDerivAt t hline
  change HasDerivAt (evalPoly p ∘ fun s : ℝ ↦ s • u + (1 - s) • v) _ t
  simpa [InnerProductSpace.toDual_apply_apply] using hcomp

/-- `semialgebraicSet g` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_semialgebraicSet (g : Fin m → MvPolynomial (Fin n) ℝ) :
    IsClosed (semialgebraicSet g) := by
  have heq : semialgebraicSet g = ⋂ i : Fin m, (evalPoly (g i)) ⁻¹' Iic 1 := by
    ext x; simp [semialgebraicSet_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (continuous_evalPoly (g i))

/-- `complClosure g` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_complClosure (g : Fin m → MvPolynomial (Fin n) ℝ) :
    IsClosed (complClosure g) := by
  rw [complClosure_def]
  exact isClosed_iUnion_of_finite fun i ↦ isClosed_Ici.preimage (continuous_evalPoly (g i))

/-- Every point of the topological frontier of `semialgebraicSet g` lies in `activeBoundaryUnion g`.
(Note: the converse can fail when an active constraint is tangent without leaving the set, as in
`g(x) = 1 - x^2` at `x = 0`.) -/
theorem frontier_semialgebraicSet_subset_activeBoundaryUnion
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    frontier (semialgebraicSet g) ⊆ activeBoundaryUnion g := by
  intro x hx
  have hx_mem : x ∈ semialgebraicSet g := (isClosed_semialgebraicSet g).closure_eq ▸ hx.1
  have hx_not_int : x ∉ interior (semialgebraicSet g) := hx.2
  by_contra hnot
  simp only [mem_activeBoundaryUnion_iff, mem_activeBoundary_iff, not_exists, not_and] at hnot
  have hstrict : ∀ i : Fin m, evalPoly (g i) x < 1 := fun i ↦
    lt_of_le_of_ne (hx_mem i) fun heq ↦ hnot i heq hx_mem
  have hopen : IsOpen (⋂ i : Fin m, (evalPoly (g i)) ⁻¹' Iio 1) :=
    isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage (continuous_evalPoly (g i))
  have hsub : (⋂ i : Fin m, (evalPoly (g i)) ⁻¹' Iio 1) ⊆ semialgebraicSet g := by
    intro y hy i
    simp only [mem_iInter, mem_preimage, mem_Iio] at hy
    exact (hy i).le
  have hx_in : x ∈ ⋂ i : Fin m, (evalPoly (g i)) ⁻¹' Iio 1 := by
    simp only [mem_iInter, mem_preimage, mem_Iio]
    exact hstrict
  exact hx_not_int (mem_interior.mpr ⟨_, hsub, hopen, hx_in⟩)

end Calculus

/-! ### Polynomial coordinate scaling and translation (scale-invariance infrastructure) -/

section PolynomialActions

variable {n : ℕ}

/-- Substitute `X i ↦ C α⁻¹ * X i` into a polynomial `p`, corresponding to `x ↦ p(x / α)`. -/
noncomputable def scalePoly (α : ℝ) (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i : Fin n ↦ C α⁻¹ * X i) p

/-- Definitional unfolding of `Papers.arxiv_2203_13071.scalePoly`. -/
theorem scalePoly_def (α : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    scalePoly α p = MvPolynomial.aeval (fun i : Fin n ↦ C α⁻¹ * X i) p := rfl

/-- Evaluation of `scalePoly α p` at `x` equals `evalPoly p (α⁻¹ • x)`. -/
@[simp, grind =]
theorem evalPoly_scalePoly (α : ℝ) (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalPoly (scalePoly α p) x = evalPoly p (α⁻¹ • x) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scalePoly_def, evalPoly_def]
  | add p q hp hq =>
    simp only [scalePoly_def, map_add, evalPoly_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [scalePoly_def, map_mul, evalPoly_mul, aeval_X, evalPoly_C, evalPoly_X,
      PiLp.smul_apply, smul_eq_mul] at hp ⊢
    rw [hp]

/-- `scalePoly α` is a ring homomorphism, hence preserves `IsSumSq`. -/
theorem isSumSq_scalePoly (α : ℝ) {p : MvPolynomial (Fin n) ℝ} (hp : IsSumSq p) :
    IsSumSq (scalePoly α p) := by
  induction hp with
  | zero => simp [scalePoly_def]
  | sq_add a _ ih =>
    rw [scalePoly_def, map_add, map_mul]
    exact ih.sq_add (MvPolynomial.aeval (fun i : Fin n ↦ (C α⁻¹ : MvPolynomial (Fin n) ℝ) * X i) a)

/-- `scalePoly` respects scaling of `semialgebraicSet`: for `α > 0`,
`semialgebraicSet (fun i ↦ scalePoly α (g i)) = α • semialgebraicSet g`. -/
theorem semialgebraicSet_scalePoly {m : ℕ} {α : ℝ} (hα : 0 < α)
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    semialgebraicSet (fun i ↦ scalePoly α (g i)) = α • semialgebraicSet g := by
  ext x
  simp only [mem_semialgebraicSet_iff, evalPoly_scalePoly, mem_smul_set]
  constructor
  · intro hx
    exact ⟨α⁻¹ • x, hx, smul_inv_smul₀ hα.ne' x⟩
  · rintro ⟨y, hy, rfl⟩ i
    simpa [inv_smul_smul₀ hα.ne'] using hy i

/-- Substitute `X i ↦ X i - C (t.ofLp i)` into a polynomial `p`, corresponding to `x ↦ p(x - t)`. -/
noncomputable def translatePoly (t : EuclideanSpace ℝ (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i : Fin n ↦ X i - C (t.ofLp i)) p

/-- Definitional unfolding of `Papers.arxiv_2203_13071.translatePoly`. -/
theorem translatePoly_def (t : EuclideanSpace ℝ (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    translatePoly t p = MvPolynomial.aeval (fun i : Fin n ↦ X i - C (t.ofLp i)) p := rfl

/-- Evaluation of `translatePoly t p` at `x` equals `evalPoly p (x - t)`. -/
@[simp, grind =]
theorem evalPoly_translatePoly (t : EuclideanSpace ℝ (Fin n)) (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalPoly (translatePoly t p) x = evalPoly p (x - t) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [translatePoly_def, evalPoly_def]
  | add p q hp hq =>
    simp only [translatePoly_def, map_add, evalPoly_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [translatePoly_def, map_mul, evalPoly_mul, aeval_X, evalPoly_sub, evalPoly_X,
      evalPoly_C, PiLp.sub_apply] at hp ⊢
    rw [hp]

/-- `translatePoly t` preserves `IsSumSq`. -/
theorem isSumSq_translatePoly (t : EuclideanSpace ℝ (Fin n)) {p : MvPolynomial (Fin n) ℝ}
    (hp : IsSumSq p) : IsSumSq (translatePoly t p) := by
  induction hp with
  | zero => simp [translatePoly_def]
  | sq_add a _ ih =>
    rw [translatePoly_def, map_add, map_mul]
    exact ih.sq_add (MvPolynomial.aeval (fun i : Fin n ↦ X i - C (t.ofLp i)) a)

/-- `translatePoly t` shifts `semialgebraicSet g` by `t`:
`semialgebraicSet (fun i ↦ translatePoly t (g i)) = t +ᵥ semialgebraicSet g`. -/
theorem semialgebraicSet_translatePoly {m : ℕ} (t : EuclideanSpace ℝ (Fin n))
    (g : Fin m → MvPolynomial (Fin n) ℝ) :
    semialgebraicSet (fun i ↦ translatePoly t (g i)) = t +ᵥ semialgebraicSet g := by
  ext x
  simp only [mem_semialgebraicSet_iff, evalPoly_translatePoly, mem_vadd_set]
  constructor
  · intro hx
    exact ⟨x - t, hx, add_sub_cancel t x⟩
  · rintro ⟨y, hy, rfl⟩ i
    simpa [vadd_eq_add, add_sub_cancel_left] using hy i

end PolynomialActions

end Papers.arxiv_2203_13071
