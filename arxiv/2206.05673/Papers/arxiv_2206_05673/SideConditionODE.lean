module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicoleta Bîlă, "On a Side Condition for
   Wronskian-Involving Differential Equations", arXiv:2206.05673 (v2),
   https://arxiv.org/abs/2206.05673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ChebyshevSystem
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Side Condition for Wronskian-Involving Third-Order Differential Equations

Formalization of Section 2.1 (`arXiv:2206.05673v2`) on third-order Wronskians, the
Abel–Liouville–Ostrogradski derivative identity, reduction of homogeneous third-order linear ODEs
with constant nonvanishing Wronskian to trace-free form, linear independence criteria, and
the side-condition reduction theorem for Wronskian-involving nonlinear ODEs, verified under
standard Lean axioms.

## Main declarations

* `wronskian3`, `wronskian3_eq`, `wronskian3_smul_left`, `wronskian3_comp_add`,
  `wronskian3_comp_mul_left`: three-function smooth Wronskian built on `Real.smoothWronskian`,
  with explicit Sarrus expansion, left functional scaling, translation, and dilation laws.
* `wronskian3Deriv`, `wronskian3Deriv_eq`: Wronskian of the first derivatives `(x', y', z')` and
  its third-order Sarrus expansion.
* `SatisfiesWronskianNonvanishing`, `SolvesThirdOrderLinearODE`, `SolvesTraceFreeThirdOrderODE`,
  `SolvesWronskianODE`: predicates for simultaneous Wronskian nonvanishing, full and trace-free
  homogeneous third-order linear ODEs, and Wronskian-involving ODEs.
* `wronskian3Deriv_eq_neg_mul_wronskian3`, `hasDerivAt_wronskian3`,
  `hasDerivAt_wronskian3_eq_neg_mul`, `deriv_wronskian3_eq_neg_mul`,
  `beta_eq_zero_of_wronskian3_const`, `beta_eq_zero_of_reducedODE_nondegenerate`,
  `wronskian3_const_of_traceFreeODE`, `exists_const_wronskian3_of_traceFreeODE`,
  `linearIndependent_on_of_wronskian3_ne_zero`,
  `linearIndependent_deriv_on_of_wronskian3Deriv_ne_zero`, `sideCondition_solves_wronskianODE`:
  core identities and reduction theorems for Wronskian-involving ODEs.
* `exp_triple_wronskianODE_witness`: canonical non-vacuity witness on an exponential triple.

## Source correspondence

* `NBila_v2.tex` (`arXiv:2206.05673v2`, Section 2.1):
  * : `wronskian3`, `wronskian3_eq`.
  * : `wronskian3Deriv`, `wronskian3Deriv_eq`.
  * : `SatisfiesWronskianNonvanishing`.
  * : `SolvesWronskianODE`.
  * : `SolvesThirdOrderLinearODE`.
  * : `wronskian3Deriv_eq_neg_mul_wronskian3`.
  * : `hasDerivAt_wronskian3`, `hasDerivAt_wronskian3_eq_neg_mul`,
    `deriv_wronskian3_eq_neg_mul`.
  * : `beta_eq_zero_of_reducedODE_nondegenerate`.
  * : `SolvesTraceFreeThirdOrderODE`, `beta_eq_zero_of_wronskian3_const`,
    `wronskian3_const_of_traceFreeODE`, `exists_const_wronskian3_of_traceFreeODE`.
  * : `linearIndependent_on_of_wronskian3_ne_zero`,
    `linearIndependent_deriv_on_of_wronskian3Deriv_ne_zero`, `sideCondition_solves_wronskianODE`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2206_05673

/-! ### 1. Three-Function Wronskian and Derivative Wronskian -/

section Wronskian3

/-- The `3 × 3` Wronskian determinant `W(x, y, z)(t)` of three real-valued functions. -/
noncomputable def wronskian3 (x y z : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.smoothWronskian ![x, y, z] t

theorem wronskian3_def (x y z : ℝ → ℝ) (t : ℝ) :
    wronskian3 x y z t = Real.smoothWronskian ![x, y, z] t := rfl

@[simp, grind =] theorem wronskian3_apply (x y z : ℝ → ℝ) (t : ℝ) :
    wronskian3 x y z t = Real.smoothWronskian ![x, y, z] t := rfl

/-- Explicit Sarrus expansion of `wronskian3 x y z t`. -/
theorem wronskian3_eq (x y z : ℝ → ℝ) (t : ℝ) :
    wronskian3 x y z t =
      x t * deriv y t * iteratedDeriv 2 z t -
      x t * deriv z t * iteratedDeriv 2 y t -
      y t * deriv x t * iteratedDeriv 2 z t +
      y t * deriv z t * iteratedDeriv 2 x t +
      z t * deriv x t * iteratedDeriv 2 y t -
      z t * deriv y t * iteratedDeriv 2 x t :=
  Real.smoothWronskian_three ![x, y, z] t

private lemma deriv_mul_at {f u : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (hu : ContDiffAt ℝ 2 u t) :
    deriv (fun s ↦ f s * u s) t = deriv f t * u t + f t * deriv u t :=
  deriv_mul ((hf.of_le (by norm_num)).differentiableAt one_ne_zero)
    ((hu.of_le (by norm_num)).differentiableAt one_ne_zero)

private lemma iteratedDeriv_two_mul_at {f u : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (hu : ContDiffAt ℝ 2 u t) :
    iteratedDeriv 2 (fun s ↦ f s * u s) t =
      iteratedDeriv 2 f t * u t + 2 * deriv f t * deriv u t + f t * iteratedDeriv 2 u t := by
  change iteratedDeriv 2 (f * u) t = _
  rw [iteratedDeriv_mul hf hu, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
    Nat.choose_one_right, Nat.cast_ofNat, Nat.reduceSub, iteratedDeriv_one, Nat.choose_self,
    Nat.sub_self]
  ring

/-- Left functional scaling law for `wronskian3`: multiplying `C^2` functions `(x, y, z)` on the
left by a `C^2` function `f` scales `wronskian3` by `f t ^ 3`. -/
theorem wronskian3_smul_left {f x y z : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (hx : ContDiffAt ℝ 2 x t)
    (hy : ContDiffAt ℝ 2 y t) (hz : ContDiffAt ℝ 2 z t) :
    wronskian3 (fun s ↦ f s * x s) (fun s ↦ f s * y s) (fun s ↦ f s * z s) t =
      f t ^ 3 * wronskian3 x y z t := by
  rw [wronskian3_eq, wronskian3_eq, deriv_mul_at hf hx, deriv_mul_at hf hy, deriv_mul_at hf hz,
    iteratedDeriv_two_mul_at hf hx, iteratedDeriv_two_mul_at hf hy,
    iteratedDeriv_two_mul_at hf hz]
  ring

/-- Translation invariance of `wronskian3`. -/
theorem wronskian3_comp_add (x y z : ℝ → ℝ) (a t : ℝ) :
    wronskian3 (fun s ↦ x (s + a)) (fun s ↦ y (s + a)) (fun s ↦ z (s + a)) t =
      wronskian3 x y z (t + a) := by
  rw [wronskian3_def, wronskian3_def, ← Real.smoothWronskian_comp_add ![x, y, z] a t]
  congr 1
  ext j s
  fin_cases j <;> rfl

/-- Dilation law for `wronskian3`: scaling the argument by `c` scales `wronskian3` by `c ^ 3`. -/
theorem wronskian3_comp_mul_left (x y z : ℝ → ℝ) (c t : ℝ)
    (hx : ContDiffAt ℝ 2 x (c * t)) (hy : ContDiffAt ℝ 2 y (c * t))
    (hz : ContDiffAt ℝ 2 z (c * t)) :
    wronskian3 (fun s ↦ x (c * s)) (fun s ↦ y (c * s)) (fun s ↦ z (c * s)) t =
      c ^ 3 * wronskian3 x y z (c * t) := by
  have hu : ∀ j : Fin 3, ContDiffAt ℝ (3 - 1 : ℕ) (![x, y, z] j) (c * t) := fun j ↦ by
    fin_cases j <;> assumption
  have h := Real.smoothWronskian_comp_mul_left ![x, y, z] c t hu
  rw [show 3 * (3 - 1) / 2 = 3 by norm_num] at h
  rw [wronskian3_def, wronskian3_def, ← h]
  congr 1
  ext j s
  fin_cases j <;> rfl

/-- The `3 × 3` Wronskian determinant `W(x', y', z')(t)` of the first derivatives. -/
noncomputable def wronskian3Deriv (x y z : ℝ → ℝ) (t : ℝ) : ℝ :=
  wronskian3 (deriv x) (deriv y) (deriv z) t

theorem wronskian3Deriv_def (x y z : ℝ → ℝ) (t : ℝ) :
    wronskian3Deriv x y z t = wronskian3 (deriv x) (deriv y) (deriv z) t := rfl

@[simp, grind =] theorem wronskian3Deriv_apply (x y z : ℝ → ℝ) (t : ℝ) :
    wronskian3Deriv x y z t = Real.smoothWronskian ![deriv x, deriv y, deriv z] t := rfl

private lemma iteratedDeriv_two_eq (u : ℝ → ℝ) (t : ℝ) :
    deriv (deriv u) t = iteratedDeriv 2 u t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- Explicit Sarrus expansion of `wronskian3Deriv x y z t` in terms of first, second, and third
derivatives. -/
theorem wronskian3Deriv_eq (x y z : ℝ → ℝ) (t : ℝ) :
    wronskian3Deriv x y z t =
      deriv x t * iteratedDeriv 2 y t * iteratedDeriv 3 z t -
      deriv x t * iteratedDeriv 2 z t * iteratedDeriv 3 y t -
      deriv y t * iteratedDeriv 2 x t * iteratedDeriv 3 z t +
      deriv y t * iteratedDeriv 2 z t * iteratedDeriv 3 x t +
      deriv z t * iteratedDeriv 2 x t * iteratedDeriv 3 y t -
      deriv z t * iteratedDeriv 2 y t * iteratedDeriv 3 x t := by
  rw [wronskian3Deriv_def, wronskian3_eq]
  simp_rw [← iteratedDeriv_succ', iteratedDeriv_two_eq]

end Wronskian3

/-! ### 2. Differential Equation and Nonvanishing Predicates -/

section Predicates

/-- Nonvanishing condition on `I`: both `W(x, y, z)(t)` and `W(x', y', z')(t)` are nonzero for
all `t ∈ I`. -/
def SatisfiesWronskianNonvanishing (x y z : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, wronskian3 x y z t ≠ 0 ∧ wronskian3Deriv x y z t ≠ 0

theorem satisfiesWronskianNonvanishing_def (x y z : ℝ → ℝ) (I : Set ℝ) :
    SatisfiesWronskianNonvanishing x y z I ↔
      ∀ t ∈ I, wronskian3 x y z t ≠ 0 ∧ wronskian3Deriv x y z t ≠ 0 := Iff.rfl

@[simp, grind =] theorem satisfiesWronskianNonvanishing_iff (x y z : ℝ → ℝ) (I : Set ℝ) :
    SatisfiesWronskianNonvanishing x y z I ↔
      ∀ t ∈ I, Real.smoothWronskian ![x, y, z] t ≠ 0 ∧
        Real.smoothWronskian ![deriv x, deriv y, deriv z] t ≠ 0 := Iff.rfl

/-- Homogeneous third-order linear ODE `u''' + β(t) u'' + γ(t) u' + δ u = 0` on `I`. -/
def SolvesThirdOrderLinearODE (β γ : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, iteratedDeriv 3 u t + β t * iteratedDeriv 2 u t + γ t * deriv u t + δ * u t = 0

theorem solvesThirdOrderLinearODE_def (β γ : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) (I : Set ℝ) :
    SolvesThirdOrderLinearODE β γ δ u I ↔
      ∀ t ∈ I, iteratedDeriv 3 u t + β t * iteratedDeriv 2 u t +
        γ t * deriv u t + δ * u t = 0 := Iff.rfl

@[simp, grind =] theorem solvesThirdOrderLinearODE_iff (β γ : ℝ → ℝ) (δ : ℝ)
    (u : ℝ → ℝ) (I : Set ℝ) :
    SolvesThirdOrderLinearODE β γ δ u I ↔
      ∀ t ∈ I, iteratedDeriv 3 u t + β t * iteratedDeriv 2 u t +
        γ t * deriv u t + δ * u t = 0 := Iff.rfl

/-- Trace-free homogeneous third-order linear ODE `u''' + γ(t) u' + δ u = 0` on `I`. -/
def SolvesTraceFreeThirdOrderODE (γ : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, iteratedDeriv 3 u t + γ t * deriv u t + δ * u t = 0

theorem solvesTraceFreeThirdOrderODE_def (γ : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) (I : Set ℝ) :
    SolvesTraceFreeThirdOrderODE γ δ u I ↔
      ∀ t ∈ I, iteratedDeriv 3 u t + γ t * deriv u t + δ * u t = 0 := Iff.rfl

@[simp, grind =] theorem solvesTraceFreeThirdOrderODE_iff (γ : ℝ → ℝ) (δ : ℝ)
    (u : ℝ → ℝ) (I : Set ℝ) :
    SolvesTraceFreeThirdOrderODE γ δ u I ↔
      ∀ t ∈ I, iteratedDeriv 3 u t + γ t * deriv u t + δ * u t = 0 := Iff.rfl

/-- Wronskian-involving nonlinear ODE `F(W(x, y, z)(t), W(x', y', z')(t)) = 0` on `I`. -/
def SolvesWronskianODE (F : ℝ → ℝ → ℝ) (x y z : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, F (wronskian3 x y z t) (wronskian3Deriv x y z t) = 0

theorem solvesWronskianODE_def (F : ℝ → ℝ → ℝ) (x y z : ℝ → ℝ) (I : Set ℝ) :
    SolvesWronskianODE F x y z I ↔
      ∀ t ∈ I, F (wronskian3 x y z t) (wronskian3Deriv x y z t) = 0 := Iff.rfl

@[simp, grind =] theorem solvesWronskianODE_iff (F : ℝ → ℝ → ℝ) (x y z : ℝ → ℝ) (I : Set ℝ) :
    SolvesWronskianODE F x y z I ↔
      ∀ t ∈ I, F (Real.smoothWronskian ![x, y, z] t)
        (Real.smoothWronskian ![deriv x, deriv y, deriv z] t) = 0 := Iff.rfl

end Predicates

/-! ### 3. Abel–Liouville–Ostrogradski Identity and Side-Condition Theorem -/

section CoreTheorems

/-- Algebraic reduction of `W(x', y', z')(t)` along solutions of
`u''' + β(t) u'' + γ(t) u' + δ u = 0`: `W(x', y', z')(t) = -δ * W(x, y, z)(t)`. -/
theorem wronskian3Deriv_eq_neg_mul_wronskian3 {β γ : ℝ → ℝ} {δ : ℝ}
    {x y z : ℝ → ℝ} {I : Set ℝ}
    (hsolx : SolvesThirdOrderLinearODE β γ δ x I)
    (hsoly : SolvesThirdOrderLinearODE β γ δ y I)
    (hsolz : SolvesThirdOrderLinearODE β γ δ z I) :
    ∀ t ∈ I, wronskian3Deriv x y z t = -δ * wronskian3 x y z t := by
  intro t ht
  rw [wronskian3Deriv_eq, wronskian3_eq]
  have hx3 : iteratedDeriv 3 x t =
      -(β t * iteratedDeriv 2 x t + γ t * deriv x t + δ * x t) := by
    linarith [hsolx t ht]
  have hy3 : iteratedDeriv 3 y t =
      -(β t * iteratedDeriv 2 y t + γ t * deriv y t + δ * y t) := by
    linarith [hsoly t ht]
  have hz3 : iteratedDeriv 3 z t =
      -(β t * iteratedDeriv 2 z t + γ t * deriv z t + δ * z t) := by
    linarith [hsolz t ht]
  rw [hx3, hy3, hz3]
  ring

private lemma hasDerivAt_zero_of_contDiffAt3 {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 3 u t) :
    HasDerivAt u (deriv u t) t :=
  ((hu.of_le (by norm_num)).differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_deriv_of_contDiffAt3 {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 3 u t) :
    HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
  have hcd2 : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) u t := hu.of_le (by norm_num)
  have hcd1 : ContDiffAt ℝ (1 : ℕ) (deriv u) t := by
    simpa using hcd2.derivWithin (m := (1 : ℕ)) (by norm_cast)
  rw [← iteratedDeriv_two_eq]
  exact (hcd1.differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_iteratedDeriv2_of_contDiffAt3 {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) :
    HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u t) t := by
  have hdiff2 : DifferentiableAt ℝ (iteratedDeriv 2 u) t := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).symm.differentiableAt.comp _
      (hu.differentiableAt_iteratedFDeriv (by norm_num))
  have hd := hdiff2.hasDerivAt
  rwa [← iteratedDeriv_succ] at hd

private lemma hasDerivAt_wronskian3_term {a b c : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 3 a t) (hb : ContDiffAt ℝ 3 b t) (hc : ContDiffAt ℝ 3 c t) :
    HasDerivAt (fun s ↦ a s * deriv b s * iteratedDeriv 2 c s)
      ((deriv a t * deriv b t + a t * iteratedDeriv 2 b t) * iteratedDeriv 2 c t +
        a t * deriv b t * iteratedDeriv 3 c t) t :=
  ((hasDerivAt_zero_of_contDiffAt3 ha).mul (hasDerivAt_deriv_of_contDiffAt3 hb)).mul
    (hasDerivAt_iteratedDeriv2_of_contDiffAt3 hc)

/-- Exact derivative of the `3 × 3` smooth Wronskian `W(x, y, z)` at a `C^3` point `t`:
differentiating rows `0` and `1` produces repeated rows, leaving only the determinant with
third derivatives in the bottom row. -/
theorem hasDerivAt_wronskian3 {x y z : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hy : ContDiffAt ℝ 3 y t) (hz : ContDiffAt ℝ 3 z t) :
    HasDerivAt (wronskian3 x y z)
      (x t * deriv y t * iteratedDeriv 3 z t -
       x t * deriv z t * iteratedDeriv 3 y t -
       y t * deriv x t * iteratedDeriv 3 z t +
       y t * deriv z t * iteratedDeriv 3 x t +
       z t * deriv x t * iteratedDeriv 3 y t -
       z t * deriv y t * iteratedDeriv 3 x t) t := by
  have hfun : wronskian3 x y z = fun s ↦
      x s * deriv y s * iteratedDeriv 2 z s -
      x s * deriv z s * iteratedDeriv 2 y s -
      y s * deriv x s * iteratedDeriv 2 z s +
      y s * deriv z s * iteratedDeriv 2 x s +
      z s * deriv x s * iteratedDeriv 2 y s -
      z s * deriv y s * iteratedDeriv 2 x s :=
    funext fun s ↦ wronskian3_eq x y z s
  rw [hfun]
  refine ((((((hasDerivAt_wronskian3_term hx hy hz).sub
    (hasDerivAt_wronskian3_term hx hz hy)).sub
    (hasDerivAt_wronskian3_term hy hx hz)).add
    (hasDerivAt_wronskian3_term hy hz hx)).add
    (hasDerivAt_wronskian3_term hz hx hy)).sub
    (hasDerivAt_wronskian3_term hz hy hx)).congr_deriv ?_
  ring

/-- **Abel–Liouville–Ostrogradski identity** in `HasDerivAt` form: along `C^3` solutions of
`u''' + β(t) u'' + γ(t) u' + δ u = 0`, `W'(x, y, z)(t) = -β(t) W(x, y, z)(t)`. -/
theorem hasDerivAt_wronskian3_eq_neg_mul {β γ : ℝ → ℝ} {δ : ℝ}
    {x y z : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hy : ContDiffAt ℝ 3 y t) (hz : ContDiffAt ℝ 3 z t)
    (hsolx : iteratedDeriv 3 x t + β t * iteratedDeriv 2 x t +
      γ t * deriv x t + δ * x t = 0)
    (hsoly : iteratedDeriv 3 y t + β t * iteratedDeriv 2 y t +
      γ t * deriv y t + δ * y t = 0)
    (hsolz : iteratedDeriv 3 z t + β t * iteratedDeriv 2 z t +
      γ t * deriv z t + δ * z t = 0) :
    HasDerivAt (wronskian3 x y z) (-β t * wronskian3 x y z t) t := by
  refine (hasDerivAt_wronskian3 hx hy hz).congr_deriv ?_
  have hx3 : iteratedDeriv 3 x t =
      -(β t * iteratedDeriv 2 x t + γ t * deriv x t + δ * x t) := by linarith
  have hy3 : iteratedDeriv 3 y t =
      -(β t * iteratedDeriv 2 y t + γ t * deriv y t + δ * y t) := by linarith
  have hz3 : iteratedDeriv 3 z t =
      -(β t * iteratedDeriv 2 z t + γ t * deriv z t + δ * z t) := by linarith
  rw [hx3, hy3, hz3, wronskian3_eq]
  ring

/-- **Abel–Liouville–Ostrogradski identity** in `deriv` form. -/
theorem deriv_wronskian3_eq_neg_mul {β γ : ℝ → ℝ} {δ : ℝ}
    {x y z : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hy : ContDiffAt ℝ 3 y t) (hz : ContDiffAt ℝ 3 z t)
    (hsolx : iteratedDeriv 3 x t + β t * iteratedDeriv 2 x t +
      γ t * deriv x t + δ * x t = 0)
    (hsoly : iteratedDeriv 3 y t + β t * iteratedDeriv 2 y t +
      γ t * deriv y t + δ * y t = 0)
    (hsolz : iteratedDeriv 3 z t + β t * iteratedDeriv 2 z t +
      γ t * deriv z t + δ * z t = 0) :
    deriv (wronskian3 x y z) t = -β t * wronskian3 x y z t :=
  (hasDerivAt_wronskian3_eq_neg_mul hx hy hz hsolx hsoly hsolz).deriv

/-- If three `C^3` solutions of `u''' + β(t) u'' + γ(t) u' + δ u = 0` on an open set `I` have
constant nonvanishing Wronskian on `I`, then `β` vanishes identically on `I`. -/
theorem beta_eq_zero_of_wronskian3_const {I : Set ℝ} (hI : IsOpen I)
    {β γ : ℝ → ℝ} {δ : ℝ} {x y z : ℝ → ℝ}
    (hx : ContDiffOn ℝ 3 x I) (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I)
    (hsolx : SolvesThirdOrderLinearODE β γ δ x I)
    (hsoly : SolvesThirdOrderLinearODE β γ δ y I)
    (hsolz : SolvesThirdOrderLinearODE β γ δ z I)
    (hne : ∀ t ∈ I, wronskian3 x y z t ≠ 0)
    (hconst : ∀ t₁ ∈ I, ∀ t₂ ∈ I, wronskian3 x y z t₁ = wronskian3 x y z t₂) :
    ∀ t ∈ I, β t = 0 := by
  intro t ht
  have h1 := hasDerivAt_wronskian3_eq_neg_mul
    (hx.contDiffAt (hI.mem_nhds ht)) (hy.contDiffAt (hI.mem_nhds ht))
    (hz.contDiffAt (hI.mem_nhds ht)) (hsolx t ht) (hsoly t ht) (hsolz t ht)
  have hev : wronskian3 x y z =ᶠ[𝓝 t] fun _ ↦ wronskian3 x y z t :=
    eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, fun s hs ↦ hconst s hs t ht⟩
  have h0 : HasDerivAt (wronskian3 x y z) 0 t :=
    (hasDerivAt_const t (wronskian3 x y z t)).congr_of_eventuallyEq hev
  have hmul : -β t * wronskian3 x y z t = 0 := h1.unique h0
  exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hne t ht))

/-- If three `C^3` solutions of `u''' + β(t) u'' + γ(t) u' + δ u = 0` on an open set `I` satisfy
a reduced Wronskian equation `G (W(x, y, z)(t)) = 0` on `I` at points where `G` has nonzero
derivative and `W(x, y, z)(t) ≠ 0`, then `W'(x, y, z)(t) = 0` and `β(t) = 0` for all `t ∈ I`. -/
theorem beta_eq_zero_of_reducedODE_nondegenerate {I : Set ℝ} (hI : IsOpen I)
    {β γ G G' : ℝ → ℝ} {δ : ℝ} {x y z : ℝ → ℝ}
    (hx : ContDiffOn ℝ 3 x I) (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I)
    (hsolx : SolvesThirdOrderLinearODE β γ δ x I)
    (hsoly : SolvesThirdOrderLinearODE β γ δ y I)
    (hsolz : SolvesThirdOrderLinearODE β γ δ z I)
    (hne : ∀ t ∈ I, wronskian3 x y z t ≠ 0)
    (hG : ∀ t ∈ I, G (wronskian3 x y z t) = 0)
    (hGd : ∀ t ∈ I, HasDerivAt G (G' t) (wronskian3 x y z t))
    (hG'_ne : ∀ t ∈ I, G' t ≠ 0) :
    ∀ t ∈ I, deriv (wronskian3 x y z) t = 0 ∧ β t = 0 := by
  intro t ht
  have hW := hasDerivAt_wronskian3_eq_neg_mul
    (hx.contDiffAt (hI.mem_nhds ht)) (hy.contDiffAt (hI.mem_nhds ht))
    (hz.contDiffAt (hI.mem_nhds ht)) (hsolx t ht) (hsoly t ht) (hsolz t ht)
  have hcomp : HasDerivAt (fun s ↦ G (wronskian3 x y z s))
      (G' t * (-β t * wronskian3 x y z t)) t := (hGd t ht).comp t hW
  have hev : (fun s ↦ G (wronskian3 x y z s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, hG⟩
  have hzero : HasDerivAt (fun s ↦ G (wronskian3 x y z s)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hprod : G' t * (-β t * wronskian3 x y z t) = 0 := hcomp.unique hzero
  have hWd : -β t * wronskian3 x y z t = 0 := (mul_eq_zero.mp hprod).resolve_left (hG'_ne t ht)
  have hβ : β t = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hWd).resolve_right (hne t ht))
  exact ⟨hW.deriv.trans hWd, hβ⟩

private lemma solvesThirdOrderLinearODE_zero_of_traceFree {γ : ℝ → ℝ} {δ : ℝ}
    {u : ℝ → ℝ} {I : Set ℝ} (hsol : SolvesTraceFreeThirdOrderODE γ δ u I) :
    SolvesThirdOrderLinearODE (fun _ ↦ 0) γ δ u I := fun t ht ↦ by
  simpa using hsol t ht

/-- On a connected open set `I ⊆ ℝ`, any three `C^3` solutions of the trace-free linear ODE
`u''' + γ(t) u' + δ u = 0` have constant Wronskian. -/
theorem wronskian3_const_of_traceFreeODE {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    {γ : ℝ → ℝ} {δ : ℝ} {x y z : ℝ → ℝ}
    (hx : ContDiffOn ℝ 3 x I) (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I)
    (hsolx : SolvesTraceFreeThirdOrderODE γ δ x I)
    (hsoly : SolvesTraceFreeThirdOrderODE γ δ y I)
    (hsolz : SolvesTraceFreeThirdOrderODE γ δ z I) :
    ∀ t₁ ∈ I, ∀ t₂ ∈ I, wronskian3 x y z t₁ = wronskian3 x y z t₂ := by
  have hderiv : ∀ t ∈ I, HasDerivAt (wronskian3 x y z) 0 t := fun t ht ↦ by
    have h := hasDerivAt_wronskian3_eq_neg_mul (β := fun _ ↦ 0)
      (hx.contDiffAt (hI_open.mem_nhds ht)) (hy.contDiffAt (hI_open.mem_nhds ht))
      (hz.contDiffAt (hI_open.mem_nhds ht))
      (solvesThirdOrderLinearODE_zero_of_traceFree hsolx t ht)
      (solvesThirdOrderLinearODE_zero_of_traceFree hsoly t ht)
      (solvesThirdOrderLinearODE_zero_of_traceFree hsolz t ht)
    simpa using h
  have hconv : Convex ℝ I := hI_conn.ordConnected.convex
  have hcont : ContinuousOn (wronskian3 x y z) I :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (wronskian3 x y z) (interior I) :=
    fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hle : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≤ t₂ → wronskian3 x y z t₁ = wronskian3 x y z t₂ := by
    intro t₁ ht₁ t₂ ht₂ h12
    have h1 := hconv.mul_sub_le_image_sub_of_le_deriv hcont hdiff
      (fun t ht ↦ le_of_eq ((hderiv t (interior_subset ht)).deriv).symm) t₁ ht₁ t₂ ht₂ h12
    have h2 := hconv.image_sub_le_mul_sub_of_deriv_le hcont hdiff
      (fun t ht ↦ le_of_eq (hderiv t (interior_subset ht)).deriv) t₁ ht₁ t₂ ht₂ h12
    linarith
  intro t₁ ht₁ t₂ ht₂
  rcases le_total t₁ t₂ with h12 | h21
  · exact hle t₁ ht₁ t₂ ht₂ h12
  · exact (hle t₂ ht₂ t₁ ht₁ h21).symm

/-- Existence of a constant `C₀ : ℝ` equal to `W(x, y, z)(t)` on a nonempty connected open set
`I ⊆ ℝ` for `C^3` solutions of the trace-free third-order linear ODE. -/
theorem exists_const_wronskian3_of_traceFreeODE {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    {γ : ℝ → ℝ} {δ : ℝ} {x y z : ℝ → ℝ}
    (hx : ContDiffOn ℝ 3 x I) (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I)
    (hsolx : SolvesTraceFreeThirdOrderODE γ δ x I)
    (hsoly : SolvesTraceFreeThirdOrderODE γ δ y I)
    (hsolz : SolvesTraceFreeThirdOrderODE γ δ z I) :
    ∃ C₀ : ℝ, ∀ t ∈ I, wronskian3 x y z t = C₀ := by
  obtain ⟨t₀, ht₀⟩ := hI_ne
  exact ⟨wronskian3 x y z t₀, fun t ht ↦
    wronskian3_const_of_traceFreeODE hI_open hI_conn hx hy hz hsolx hsoly hsolz t ht t₀ ht₀⟩

private lemma deriv_linearComb3_at {x y z : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ 2 x t₀) (hy : ContDiffAt ℝ 2 y t₀) (hz : ContDiffAt ℝ 2 z t₀)
    (c₀ c₁ c₂ : ℝ) :
    deriv (fun t ↦ c₀ * x t + c₁ * y t + c₂ * z t) t₀ =
      c₀ * deriv x t₀ + c₁ * deriv y t₀ + c₂ * deriv z t₀ := by
  have hx1 : DifferentiableAt ℝ x t₀ := (hx.of_le (by norm_num)).differentiableAt one_ne_zero
  have hy1 : DifferentiableAt ℝ y t₀ := (hy.of_le (by norm_num)).differentiableAt one_ne_zero
  have hz1 : DifferentiableAt ℝ z t₀ := (hz.of_le (by norm_num)).differentiableAt one_ne_zero
  have h1 := ((hx1.hasDerivAt.const_mul c₀).add (hy1.hasDerivAt.const_mul c₁)).add
    (hz1.hasDerivAt.const_mul c₂)
  exact h1.deriv

private lemma iteratedDeriv2_linearComb3_at {x y z : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ 2 x t₀) (hy : ContDiffAt ℝ 2 y t₀) (hz : ContDiffAt ℝ 2 z t₀)
    (c₀ c₁ c₂ : ℝ) :
    iteratedDeriv 2 (fun t ↦ c₀ * x t + c₁ * y t + c₂ * z t) t₀ =
      c₀ * iteratedDeriv 2 x t₀ + c₁ * iteratedDeriv 2 y t₀ + c₂ * iteratedDeriv 2 z t₀ := by
  have hx' : ContDiffAt ℝ 2 (fun t ↦ c₀ * x t) t₀ := contDiffAt_const.mul hx
  have hy' : ContDiffAt ℝ 2 (fun t ↦ c₁ * y t) t₀ := contDiffAt_const.mul hy
  have hz' : ContDiffAt ℝ 2 (fun t ↦ c₂ * z t) t₀ := contDiffAt_const.mul hz
  have hxy : ContDiffAt ℝ 2 (fun t ↦ c₀ * x t + c₁ * y t) t₀ := hx'.add hy'
  rw [show (fun t ↦ c₀ * x t + c₁ * y t + c₂ * z t) =
      (fun t ↦ c₀ * x t + c₁ * y t) + (fun t ↦ c₂ * z t) from rfl,
    iteratedDeriv_add hxy hz',
    show (fun t ↦ c₀ * x t + c₁ * y t) = (fun t ↦ c₀ * x t) + (fun t ↦ c₁ * y t) from rfl,
    iteratedDeriv_add hx' hy',
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

private lemma wronskian3_mul_fst_eq_zero {x y z : ℝ → ℝ} {t₀ c₀ c₁ c₂ : ℝ}
    (h0 : c₀ * x t₀ + c₁ * y t₀ + c₂ * z t₀ = 0)
    (h1 : c₀ * deriv x t₀ + c₁ * deriv y t₀ + c₂ * deriv z t₀ = 0)
    (h2 : c₀ * iteratedDeriv 2 x t₀ + c₁ * iteratedDeriv 2 y t₀ +
      c₂ * iteratedDeriv 2 z t₀ = 0) :
    wronskian3 x y z t₀ * c₀ = 0 := by
  calc wronskian3 x y z t₀ * c₀
    _ = (deriv y t₀ * iteratedDeriv 2 z t₀ - deriv z t₀ * iteratedDeriv 2 y t₀) *
          (c₀ * x t₀ + c₁ * y t₀ + c₂ * z t₀) -
        (y t₀ * iteratedDeriv 2 z t₀ - z t₀ * iteratedDeriv 2 y t₀) *
          (c₀ * deriv x t₀ + c₁ * deriv y t₀ + c₂ * deriv z t₀) +
        (y t₀ * deriv z t₀ - z t₀ * deriv y t₀) *
          (c₀ * iteratedDeriv 2 x t₀ + c₁ * iteratedDeriv 2 y t₀ +
            c₂ * iteratedDeriv 2 z t₀) := by rw [wronskian3_eq]; ring
    _ = 0 := by rw [h0, h1, h2]; ring

/-- If three `C^2` functions at `t₀ ∈ I` (`I` open) have nonvanishing Wronskian at `t₀`, then
their restrictions to `I` are `ℝ`-linearly independent. -/
theorem linearIndependent_on_of_wronskian3_ne_zero {I : Set ℝ} (hI_open : IsOpen I)
    {x y z : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hx : ContDiffAt ℝ 2 x t₀) (hy : ContDiffAt ℝ 2 y t₀) (hz : ContDiffAt ℝ 2 z t₀)
    (hW : wronskian3 x y z t₀ ≠ 0) :
    LinearIndependent ℝ ![Set.domRestrict I x, Set.domRestrict I y, Set.domRestrict I z] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc_sum
  let f : ℝ → ℝ := fun t ↦ c 0 * x t + c 1 * y t + c 2 * z t
  have hfI : ∀ t ∈ I, f t = 0 := fun t ht ↦ by
    have hpt := congrFun hc_sum ⟨t, ht⟩
    simp only [Finset.sum_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.smul_apply, Set.domRestrict_apply,
      smul_eq_mul, Pi.zero_apply] at hpt
    exact hpt
  have hfev : f =ᶠ[𝓝 t₀] (fun _ ↦ (0 : ℝ)) :=
    eventuallyEq_iff_exists_mem.mpr ⟨I, hI_open.mem_nhds ht₀, hfI⟩
  have h0 : c 0 * x t₀ + c 1 * y t₀ + c 2 * z t₀ = 0 := hfI t₀ ht₀
  have h1 : c 0 * deriv x t₀ + c 1 * deriv y t₀ + c 2 * deriv z t₀ = 0 := by
    rw [← deriv_linearComb3_at hx hy hz, hfev.deriv_eq, deriv_const]
  have h2 : c 0 * iteratedDeriv 2 x t₀ + c 1 * iteratedDeriv 2 y t₀ +
      c 2 * iteratedDeriv 2 z t₀ = 0 := by
    rw [← iteratedDeriv2_linearComb3_at hx hy hz, hfev.iteratedDeriv_eq 2, iteratedDeriv_const]
    simp
  have hc0 : wronskian3 x y z t₀ * c 0 = 0 := wronskian3_mul_fst_eq_zero h0 h1 h2
  have hc1 : wronskian3 x y z t₀ * c 1 = 0 := by
    have h := wronskian3_mul_fst_eq_zero (x := y) (y := x) (z := z) (t₀ := t₀)
      (c₀ := c 1) (c₁ := c 0) (c₂ := c 2)
      (by linarith) (by linarith) (by linarith)
    have hswap : wronskian3 y x z t₀ = -wronskian3 x y z t₀ := by
      rw [wronskian3_eq, wronskian3_eq]; ring
    rw [hswap, neg_mul, neg_eq_zero] at h
    exact h
  have hc2 : wronskian3 x y z t₀ * c 2 = 0 := by
    have h := wronskian3_mul_fst_eq_zero (x := z) (y := x) (z := y) (t₀ := t₀)
      (c₀ := c 2) (c₁ := c 0) (c₂ := c 1)
      (by linarith) (by linarith) (by linarith)
    have hcyc : wronskian3 z x y t₀ = wronskian3 x y z t₀ := by
      rw [wronskian3_eq, wronskian3_eq]; ring
    rw [hcyc] at h
    exact h
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_left hW
  · exact (mul_eq_zero.mp hc1).resolve_left hW
  · exact (mul_eq_zero.mp hc2).resolve_left hW

private lemma contDiffAt2_deriv_of_contDiffAt3 {u : ℝ → ℝ} {t₀ : ℝ}
    (hu : ContDiffAt ℝ 3 u t₀) : ContDiffAt ℝ 2 (deriv u) t₀ := by
  have hu' : ContDiffAt ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) u t₀ := hu
  simpa using hu'.derivWithin (m := (2 : ℕ)) (by norm_cast)

/-- If three `C^3` functions at `t₀ ∈ I` (`I` open) have nonvanishing derivative Wronskian
`W(x', y', z')(t₀) ≠ 0`, then the restrictions of `(x', y', z')` to `I` are `ℝ`-linearly
independent. -/
theorem linearIndependent_deriv_on_of_wronskian3Deriv_ne_zero {I : Set ℝ}
    (hI_open : IsOpen I) {x y z : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hx : ContDiffAt ℝ 3 x t₀) (hy : ContDiffAt ℝ 3 y t₀) (hz : ContDiffAt ℝ 3 z t₀)
    (hW : wronskian3Deriv x y z t₀ ≠ 0) :
    LinearIndependent ℝ
      ![Set.domRestrict I (deriv x), Set.domRestrict I (deriv y),
        Set.domRestrict I (deriv z)] :=
  linearIndependent_on_of_wronskian3_ne_zero hI_open ht₀
    (contDiffAt2_deriv_of_contDiffAt3 hx) (contDiffAt2_deriv_of_contDiffAt3 hy)
    (contDiffAt2_deriv_of_contDiffAt3 hz) hW

/-- **Side-condition reduction theorem for Wronskian-involving ODEs**: any three `C^3` solutions
`(x, y, z)` on a connected open set `I ⊆ ℝ` of the trace-free linear ODE
`u''' + γ(t) u' + δ u = 0` satisfy the Wronskian-involving nonlinear ODE
`F(W(x, y, z)(t), W(x', y', z')(t)) = 0` on `I` whenever `F(C₀, -δ C₀) = 0` holds for the
constant value `C₀` of `W(x, y, z)` on `I`. -/
theorem sideCondition_solves_wronskianODE {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    {γ : ℝ → ℝ} {δ : ℝ} {F : ℝ → ℝ → ℝ} {x y z : ℝ → ℝ}
    (hx : ContDiffOn ℝ 3 x I) (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I)
    (hsolx : SolvesTraceFreeThirdOrderODE γ δ x I)
    (hsoly : SolvesTraceFreeThirdOrderODE γ δ y I)
    (hsolz : SolvesTraceFreeThirdOrderODE γ δ z I)
    (hcompat : ∀ C₀ : ℝ, (∀ t ∈ I, wronskian3 x y z t = C₀) → F C₀ (-δ * C₀) = 0) :
    SolvesWronskianODE F x y z I := by
  intro t ht
  obtain ⟨C₀, hC₀⟩ := exists_const_wronskian3_of_traceFreeODE hI_open hI_conn ⟨t, ht⟩
    hx hy hz hsolx hsoly hsolz
  have hder := wronskian3Deriv_eq_neg_mul_wronskian3
    (solvesThirdOrderLinearODE_zero_of_traceFree hsolx)
    (solvesThirdOrderLinearODE_zero_of_traceFree hsoly)
    (solvesThirdOrderLinearODE_zero_of_traceFree hsolz) t ht
  rw [hder, hC₀ t ht]
  exact hcompat C₀ hC₀

end CoreTheorems

/-! ### 4. Canonical Non-Vacuity Benchmark Witness -/

section BenchmarkWitness

private lemma exp_solves_traceFreeODE {μ : ℝ} (hμ : μ ^ 3 - 7 * μ + 6 = 0) :
    SolvesTraceFreeThirdOrderODE (fun _ ↦ -7) 6 (fun t ↦ Real.exp (μ * t)) Set.univ := by
  intro t _
  rw [← iteratedDeriv_one, iteratedDeriv_exp_const_mul, iteratedDeriv_exp_const_mul]
  calc μ ^ 3 * Real.exp (μ * t) + -7 * (μ ^ 1 * Real.exp (μ * t)) + 6 * Real.exp (μ * t)
    _ = (μ ^ 3 - 7 * μ + 6) * Real.exp (μ * t) := by ring
    _ = 0 := by rw [hμ, zero_mul]

/-- Canonical non-vacuity witness from the depressed-cubic exponential family: the triple
`x(t) = exp(t)`, `y(t) = exp(2t)`, `z(t) = exp(-3t)` solves `u''' - 7 u' + 6 u = 0` on `ℝ`,
has constant Wronskian `W(x, y, z)(t) = 20` and derivative Wronskian `W(x', y', z')(t) = -120`,
satisfies `SatisfiesWronskianNonvanishing`, and solves the Tzitzeica-type Wronskian ODE
`W' + (3 / 10) W^2 = 0` via `sideCondition_solves_wronskianODE`. -/
theorem exp_triple_wronskianODE_witness :
    let x : ℝ → ℝ := fun t ↦ Real.exp t
    let y : ℝ → ℝ := fun t ↦ Real.exp (2 * t)
    let z : ℝ → ℝ := fun t ↦ Real.exp (-3 * t)
    (∀ t : ℝ, wronskian3 x y z t = 20) ∧
    (∀ t : ℝ, wronskian3Deriv x y z t = -120) ∧
    SatisfiesWronskianNonvanishing x y z Set.univ ∧
    SolvesWronskianODE (fun W W' ↦ W' + (3 / 10) * W ^ 2) x y z Set.univ := by
  intro x y z
  have hx_eq : x = fun t ↦ Real.exp ((1 : ℝ) * t) := by ext t; simp [x]
  have hsolx : SolvesTraceFreeThirdOrderODE (fun _ ↦ -7) 6 x Set.univ := by
    rw [hx_eq]; exact exp_solves_traceFreeODE (by norm_num)
  have hsoly : SolvesTraceFreeThirdOrderODE (fun _ ↦ -7) 6 y Set.univ :=
    exp_solves_traceFreeODE (by norm_num)
  have hsolz : SolvesTraceFreeThirdOrderODE (fun _ ↦ -7) 6 z Set.univ :=
    exp_solves_traceFreeODE (by norm_num)
  have hW : ∀ t : ℝ, wronskian3 x y z t = 20 := fun t ↦ by
    rw [wronskian3_eq, hx_eq]
    dsimp only [y, z]
    simp_rw [← iteratedDeriv_one, iteratedDeriv_exp_const_mul]
    have hexp : Real.exp (1 * t) * Real.exp (2 * t) * Real.exp (-3 * t) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    calc Real.exp (1 * t) * ((2 : ℝ) ^ 1 * Real.exp (2 * t)) *
          ((-3 : ℝ) ^ 2 * Real.exp (-3 * t)) -
        Real.exp (1 * t) * ((-3 : ℝ) ^ 1 * Real.exp (-3 * t)) *
          ((2 : ℝ) ^ 2 * Real.exp (2 * t)) -
        Real.exp (2 * t) * ((1 : ℝ) ^ 1 * Real.exp (1 * t)) *
          ((-3 : ℝ) ^ 2 * Real.exp (-3 * t)) +
        Real.exp (2 * t) * ((-3 : ℝ) ^ 1 * Real.exp (-3 * t)) *
          ((1 : ℝ) ^ 2 * Real.exp (1 * t)) +
        Real.exp (-3 * t) * ((1 : ℝ) ^ 1 * Real.exp (1 * t)) *
          ((2 : ℝ) ^ 2 * Real.exp (2 * t)) -
        Real.exp (-3 * t) * ((2 : ℝ) ^ 1 * Real.exp (2 * t)) *
          ((1 : ℝ) ^ 2 * Real.exp (1 * t))
      _ = 20 * (Real.exp (1 * t) * Real.exp (2 * t) * Real.exp (-3 * t)) := by ring
      _ = 20 := by rw [hexp, mul_one]
  have hWd : ∀ t : ℝ, wronskian3Deriv x y z t = -120 := fun t ↦ by
    have h := wronskian3Deriv_eq_neg_mul_wronskian3
      (solvesThirdOrderLinearODE_zero_of_traceFree hsolx)
      (solvesThirdOrderLinearODE_zero_of_traceFree hsoly)
      (solvesThirdOrderLinearODE_zero_of_traceFree hsolz) t trivial
    rw [h, hW t]
    norm_num
  have hnv : SatisfiesWronskianNonvanishing x y z Set.univ := fun t _ ↦ by
    rw [hW t, hWd t]; norm_num
  have hode : SolvesWronskianODE (fun W W' ↦ W' + (3 / 10) * W ^ 2) x y z Set.univ := by
    refine sideCondition_solves_wronskianODE isOpen_univ isPreconnected_univ ?_ ?_ ?_
      hsolx hsoly hsolz fun C₀ hC₀ ↦ ?_
    · exact contDiff_id.exp.contDiffOn
    · exact ((contDiff_const (c := (2 : ℝ))).mul contDiff_id).exp.contDiffOn
    · exact ((contDiff_const (c := (-3 : ℝ))).mul contDiff_id).exp.contDiffOn
    · have h20 : C₀ = 20 := (hC₀ 0 trivial).symm.trans (hW 0)
      rw [h20]; norm_num
  exact ⟨hW, hWd, hnv, hode⟩

end BenchmarkWitness

end Papers.arxiv_2206_05673
