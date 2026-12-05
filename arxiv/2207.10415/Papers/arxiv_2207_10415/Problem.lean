module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Yarden As, Maryam
   Kamgarpour, Andreas Krause, "Log Barriers for Safe Black-box Optimization with Application to
   Safe Reinforcement Learning", arXiv:2207.10415, https://arxiv.org/abs/2207.10415. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-Barrier Safe Optimization Problem, Standing Assumptions, and KKT Criterion

This module formalizes the constrained optimization problem `(P)`, standing regularity and
constraint-qualification assumptions (Assumptions 1–5), logarithmic barrier objective $B_\eta$,
and the $\varepsilon$-KKT stationarity criterion from `arXiv:2207.10415`
(`ExtendedLogBarriers.tex`).

## Main declarations

- `Papers.«arxiv-2207.10415».BarrierProgram`: constrained problem `min f⁰(x) s.t. fⁱ(x) ≤ 0` on
  `EuclideanSpace ℝ (Fin d)` with `m` inequality constraints, and `toNonlinearProgram`.
- `Papers.«arxiv-2207.10415».BarrierProgram.feasibleSet`,
  `Papers.«arxiv-2207.10415».BarrierProgram.strictFeasibleSet`,
  `Papers.«arxiv-2207.10415».BarrierProgram.lagrangian`,
  `Papers.«arxiv-2207.10415».BarrierProgram.logBarrier`,
  `Papers.«arxiv-2207.10415».BarrierProgram.logBarrierGrad`,
  `Papers.«arxiv-2207.10415».BarrierProgram.approxActiveSet`.
- `Papers.«arxiv-2207.10415».BarrierProgram.HasBoundedDiameter`,
  `Papers.«arxiv-2207.10415».BarrierProgram.HasLipSmoothOn`,
  `Papers.«arxiv-2207.10415».BarrierProgram.HasSafeStart`,
  `Papers.«arxiv-2207.10415».BarrierProgram.HasExtendedMFCQ`,
  `Papers.«arxiv-2207.10415».BarrierProgram.IsConvex`: standing regularity, Slater start, extended
  MFCQ, and convexity predicates, with `hasMFCQ_of_hasExtendedMFCQ`.
- `Papers.«arxiv-2207.10415».BarrierProgram.IsEpsKKTPoint`,
  `Papers.«arxiv-2207.10415».BarrierProgram.isEpsKKTPoint_zero_iff_isKKTPoint`,
  `Papers.«arxiv-2207.10415».BarrierProgram.isEpsKKTPoint_of_norm_logBarrierGrad_le`.

## Source correspondence

- `ExtendedLogBarriers.tex` (`\label{problem}`, L67–80): `BarrierProgram`, `feasibleSet`,
  `strictFeasibleSet`, `lagrangian`.
- `ExtendedLogBarriers.tex` (`\label{assumption:2_diameter}`–`\label{assumption:mfcq}`, L85–102):
  `HasBoundedDiameter`, `HasLipSmoothOn`, `HasSafeStart`, `approxActiveSet`, `HasExtendedMFCQ`.
- `ExtendedLogBarriers.tex` (`\label{assumption:convexity}`, L665–667): `IsConvex`.
- `ExtendedLogBarriers.tex` (`\label{eq:LB}`, `\label{KKT.1}`–`\label{KKT.3}`, L148–165):
  `logBarrier`, `logBarrierGrad`, `hasGradientAt_logBarrier`, `IsEpsKKTPoint`.
- `ExtendedLogBarriers.tex` (`\label{crit:1}`, L544–548):
  `isEpsKKTPoint_of_norm_logBarrierGrad_le`.

## Formalization notes

- `HasLipSmoothOn` uses two-sided $M_i$-gradient Lipschitz smoothness on $\mathcal{X}$ rather than
  only the one-sided quadratic upper bound stated at `ExtendedLogBarriers.tex` L76–77
  (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2207_10415

open Filter Metric Optimization Set
open scoped BigOperators Gradient InnerProductSpace Topology

/-- A constrained optimization problem `(P)` on `ℝ^d` with objective `obj` and `m` inequality
constraints `con i x ≤ 0`. -/
@[ext]
structure BarrierProgram (d m : ℕ) where
  /-- Objective function `f⁰ : ℝ^d → ℝ`. -/
  obj : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Inequality constraint functions `fⁱ : ℝ^d → ℝ` (`fⁱ(x) ≤ 0`). -/
  con : Fin m → EuclideanSpace ℝ (Fin d) → ℝ

namespace BarrierProgram

section Basic

variable {d m : ℕ} (P : BarrierProgram d m)

/-- Embed `P` into `Optimization.NonlinearProgram` by negating constraints (`0 ≤ -con i x`). -/
def toNonlinearProgram : NonlinearProgram (EuclideanSpace ℝ (Fin d)) Empty (Fin m) where
  obj := P.obj
  eqCon := Empty.elim
  ineqCon i x := -P.con i x

/-- The feasible set `{x ∈ ℝ^d | ∀ i, fⁱ(x) ≤ 0}`. -/
def feasibleSet : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, P.con i x ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def : P.feasibleSet = {x | ∀ i, P.con i x ≤ 0} := rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.feasibleSet ↔ ∀ i, P.con i x ≤ 0 := Iff.rfl

/-- Membership in `P.feasibleSet` coincides with `P.toNonlinearProgram.IsFeasible`. -/
theorem mem_feasibleSet_iff_isFeasible {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.feasibleSet ↔ P.toNonlinearProgram.IsFeasible x := by
  simp [toNonlinearProgram]

/-- The strictly feasible set `{x ∈ ℝ^d | ∀ i, fⁱ(x) < 0}`. -/
def strictFeasibleSet : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, P.con i x < 0}

/-- Definitional unfolding of `strictFeasibleSet`. -/
theorem strictFeasibleSet_def : P.strictFeasibleSet = {x | ∀ i, P.con i x < 0} := rfl

@[simp, grind =]
theorem mem_strictFeasibleSet_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.strictFeasibleSet ↔ ∀ i, P.con i x < 0 := Iff.rfl

/-- Every strictly feasible point is feasible. -/
theorem strictFeasibleSet_subset_feasibleSet : P.strictFeasibleSet ⊆ P.feasibleSet :=
  fun _ hx i ↦ (hx i).le

/-- Under continuous constraints, `P.strictFeasibleSet` is open. -/
theorem isOpen_strictFeasibleSet (hcont : ∀ i, Continuous (P.con i)) :
    IsOpen P.strictFeasibleSet := by
  have heq : P.strictFeasibleSet = ⋂ i : Fin m, {x | P.con i x < 0} := by ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (hcont i) continuous_const

/-- Under continuous constraints, `P.feasibleSet` is closed. -/
theorem isClosed_feasibleSet (hcont : ∀ i, Continuous (P.con i)) :
    IsClosed P.feasibleSet := by
  have heq : P.feasibleSet = ⋂ i : Fin m, {x | P.con i x ≤ 0} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le (hcont i) continuous_const

/-- The Lagrangian `L(x, λ) = f⁰(x) + ∑ i, λⁱ fⁱ(x)`. -/
def lagrangian (x : EuclideanSpace ℝ (Fin d)) (lam : Fin m → ℝ) : ℝ :=
  P.obj x + ∑ i : Fin m, lam i * P.con i x

/-- Definitional unfolding of `lagrangian`. -/
theorem lagrangian_def :
    P.lagrangian = fun x lam ↦ P.obj x + ∑ i : Fin m, lam i * P.con i x := rfl

@[simp, grind =]
theorem lagrangian_apply (x : EuclideanSpace ℝ (Fin d)) (lam : Fin m → ℝ) :
    P.lagrangian x lam = P.obj x + ∑ i : Fin m, lam i * P.con i x := rfl

/-- `P.lagrangian` agrees with `P.toNonlinearProgram.lagrangian`. -/
theorem lagrangian_eq_toNonlinearProgram (x : EuclideanSpace ℝ (Fin d)) (lam : Fin m → ℝ) :
    P.lagrangian x lam = P.toNonlinearProgram.lagrangian x Empty.elim lam := by
  simp [toNonlinearProgram, lagrangian, sub_eq_add_neg, mul_neg]

/-- The `η`-logarithmic barrier function `B_η(x) = f⁰(x) + η ∑ i, -log(-fⁱ(x))`. -/
noncomputable def logBarrier (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.obj x + η * ∑ i : Fin m, -Real.log (-P.con i x)

/-- Definitional unfolding of `logBarrier`. -/
theorem logBarrier_def (η : ℝ) :
    P.logBarrier η = fun x ↦ P.obj x + η * ∑ i : Fin m, -Real.log (-P.con i x) := rfl

@[simp, grind =]
theorem logBarrier_apply (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.logBarrier η x = P.obj x + η * ∑ i : Fin m, -Real.log (-P.con i x) := rfl

/-- Explicit gradient formula for the `η`-log barrier:
`∇ B_η(x) = ∇ f⁰(x) + η ∑ i, (-fⁱ(x))⁻¹ • ∇ fⁱ(x)`. -/
noncomputable def logBarrierGrad (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∇ P.obj x + η • ∑ i : Fin m, (-P.con i x)⁻¹ • ∇ (P.con i) x

/-- Definitional unfolding of `logBarrierGrad`. -/
theorem logBarrierGrad_def (η : ℝ) :
    P.logBarrierGrad η = fun x ↦
      ∇ P.obj x + η • ∑ i : Fin m, (-P.con i x)⁻¹ • ∇ (P.con i) x := rfl

@[simp, grind =]
theorem logBarrierGrad_apply (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.logBarrierGrad η x = ∇ P.obj x + η • ∑ i : Fin m, (-P.con i x)⁻¹ • ∇ (P.con i) x := rfl

/-- At a strictly feasible point `x` where `obj` and every `con i` are differentiable,
`P.logBarrier η` has gradient `P.logBarrierGrad η x`. -/
theorem hasGradientAt_logBarrier {η : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictFeasibleSet) (hobj : DifferentiableAt ℝ P.obj x)
    (hcon : ∀ i, DifferentiableAt ℝ (P.con i) x) :
    HasGradientAt (P.logBarrier η) (P.logBarrierGrad η x) x := by
  have hterm : ∀ i : Fin m,
      HasFDerivAt (fun y ↦ -Real.log (-P.con i y))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          ((-P.con i x)⁻¹ • ∇ (P.con i) x)) x := by
    intro i
    have hneg_pos : 0 < -P.con i x := neg_pos.mpr (hx i)
    have hneg_fd : HasFDerivAt (fun y ↦ -P.con i y)
        (-InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ (P.con i) x)) x :=
      (hasGradientAt_iff_hasFDerivAt.mp (hcon i).hasGradientAt).neg
    have hlog : HasDerivAt Real.log (-P.con i x)⁻¹ (-P.con i x) :=
      Real.hasDerivAt_log hneg_pos.ne'
    have hcomp : HasFDerivAt (Real.log ∘ fun y ↦ -P.con i y)
        ((-P.con i x)⁻¹ • (-InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (∇ (P.con i) x))) x :=
      hlog.comp_hasFDerivAt x hneg_fd
    refine hcomp.neg.congr_fderiv ?_
    ext v
    simp [smul_neg, neg_neg]
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin m, -Real.log (-P.con i y))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (∑ i : Fin m, (-P.con i x)⁻¹ • ∇ (P.con i) x)) x := by
    simpa [map_sum] using HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hmul : HasFDerivAt (fun y ↦ η * ∑ i : Fin m, -Real.log (-P.con i y))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (η • ∑ i : Fin m, (-P.con i x)⁻¹ • ∇ (P.con i) x)) x := by
    simpa [map_smul] using hsum.const_mul η
  rw [hasGradientAt_iff_hasFDerivAt]
  have hobj_fd : HasFDerivAt P.obj
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ P.obj x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hobj.hasGradientAt
  have hadd := hobj_fd.fun_add hmul
  change HasFDerivAt (P.logBarrier η) _ x at hadd
  rwa [← map_add] at hadd

/-- Gradient equality for `P.logBarrier η` at a strictly feasible differentiable point. -/
theorem gradient_logBarrier_eq {η : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictFeasibleSet) (hobj : DifferentiableAt ℝ P.obj x)
    (hcon : ∀ i, DifferentiableAt ℝ (P.con i) x) :
    ∇ (P.logBarrier η) x = P.logBarrierGrad η x :=
  (P.hasGradientAt_logBarrier hx hobj hcon).gradient

/-- Differentiability of `P.logBarrier η` at a strictly feasible differentiable point. -/
theorem differentiableAt_logBarrier {η : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictFeasibleSet) (hobj : DifferentiableAt ℝ P.obj x)
    (hcon : ∀ i, DifferentiableAt ℝ (P.con i) x) :
    DifferentiableAt ℝ (P.logBarrier η) x :=
  (P.hasGradientAt_logBarrier hx hobj hcon).differentiableAt

/-- Continuity of `P.logBarrier η` on `P.strictFeasibleSet` under continuous objective and
constraints. -/
theorem continuousOn_logBarrier {η : ℝ} (hobj : Continuous P.obj)
    (hcon : ∀ i, Continuous (P.con i)) :
    ContinuousOn (P.logBarrier η) P.strictFeasibleSet := by
  refine hobj.continuousOn.add (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦ ?_))
  refine ContinuousOn.neg ?_
  have hne : ContinuousOn (fun x ↦ -P.con i x) P.strictFeasibleSet := (hcon i).neg.continuousOn
  exact Real.continuousOn_log.comp hne fun x hx ↦ by
    have hx' : P.con i x < 0 := hx i
    exact neg_ne_zero.mpr hx'.ne

/-- Gradient of the Lagrangian `(x ↦ P.lagrangian x lam)` at `x`. -/
theorem hasGradientAt_lagrangian {x : EuclideanSpace ℝ (Fin d)} (lam : Fin m → ℝ)
    (hobj : DifferentiableAt ℝ P.obj x) (hcon : ∀ i, DifferentiableAt ℝ (P.con i) x) :
    HasGradientAt (fun y ↦ P.lagrangian y lam)
      (∇ P.obj x + ∑ i : Fin m, lam i • ∇ (P.con i) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin m, lam i * P.con i y)
      (∑ i : Fin m, lam i • fderiv ℝ (P.con i) x) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hcon i).hasFDerivAt.const_mul (lam i)
  refine (hobj.hasFDerivAt.fun_add hsum).congr_fderiv ?_
  ext v
  have hobj_v : fderiv ℝ P.obj x v = ⟪∇ P.obj x, v⟫_ℝ := by
    rw [hobj.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  have hcon_v : ∀ i, fderiv ℝ (P.con i) x v = ⟪∇ (P.con i) x, v⟫_ℝ := fun i ↦ by
    rw [(hcon i).hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  rw [FunLike.coe_add, FunLike.coe_sum, Pi.add_apply, Finset.sum_apply, hobj_v]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hcon_v,
    InnerProductSpace.toDual_apply_apply, inner_add_left, sum_inner, real_inner_smul_left]

/-- Formula for `∇ (fun y ↦ P.lagrangian y lam) x`. -/
theorem gradient_lagrangian_eq {x : EuclideanSpace ℝ (Fin d)} (lam : Fin m → ℝ)
    (hobj : DifferentiableAt ℝ P.obj x) (hcon : ∀ i, DifferentiableAt ℝ (P.con i) x) :
    ∇ (fun y ↦ P.lagrangian y lam) x = ∇ P.obj x + ∑ i : Fin m, lam i • ∇ (P.con i) x :=
  (P.hasGradientAt_lagrangian lam hobj hcon).gradient

end Basic

/-! ### Standing Assumptions (Assumptions 1–5) and $\varepsilon$-KKT Criterion -/

section Assumptions

variable {d m : ℕ} (P : BarrierProgram d m)

/-- **Assumption 1** (`assumption:2_diameter`): `P.feasibleSet` has bounded diameter `R > 0`. -/
def HasBoundedDiameter (R : ℝ) : Prop :=
  0 < R ∧ ∀ x ∈ P.feasibleSet, ∀ y ∈ P.feasibleSet, ‖x - y‖ ≤ R

/-- Definitional unfolding of `HasBoundedDiameter`. -/
theorem hasBoundedDiameter_def (R : ℝ) :
    P.HasBoundedDiameter R =
      (0 < R ∧ ∀ x ∈ P.feasibleSet, ∀ y ∈ P.feasibleSet, ‖x - y‖ ≤ R) := rfl

@[simp, grind =]
theorem hasBoundedDiameter_iff (R : ℝ) :
    P.HasBoundedDiameter R ↔
      0 < R ∧ ∀ x ∈ P.feasibleSet, ∀ y ∈ P.feasibleSet, ‖x - y‖ ≤ R := Iff.rfl

/-- **Assumption 2** (`assumption:1`, two-sided smoothness): on a set `S`, `obj` and each `con i`
are differentiable, Lipschitz with constants `L₀, L i > 0`, and have Lipschitz gradients with
constants `M₀, M i > 0`. -/
def HasLipSmoothOn (S : Set (EuclideanSpace ℝ (Fin d)))
    (L₀ M₀ : ℝ) (L M : Fin m → ℝ) : Prop :=
  0 < L₀ ∧ 0 < M₀ ∧ (∀ i, 0 < L i) ∧ (∀ i, 0 < M i) ∧
  (∀ x ∈ S, DifferentiableAt ℝ P.obj x) ∧
  (∀ i, ∀ x ∈ S, DifferentiableAt ℝ (P.con i) x) ∧
  (∀ x ∈ S, ∀ y ∈ S, |P.obj x - P.obj y| ≤ L₀ * ‖x - y‖) ∧
  (∀ i, ∀ x ∈ S, ∀ y ∈ S, |P.con i x - P.con i y| ≤ L i * ‖x - y‖) ∧
  (∀ x ∈ S, ∀ y ∈ S, ‖∇ P.obj x - ∇ P.obj y‖ ≤ M₀ * ‖x - y‖) ∧
  (∀ i, ∀ x ∈ S, ∀ y ∈ S, ‖∇ (P.con i) x - ∇ (P.con i) y‖ ≤ M i * ‖x - y‖)

/-- Restriction monotonicity of `HasLipSmoothOn`. -/
theorem hasLipSmoothOn_mono {S T : Set (EuclideanSpace ℝ (Fin d))} {L₀ M₀ : ℝ} {L M : Fin m → ℝ}
    (hST : T ⊆ S) (h : P.HasLipSmoothOn S L₀ M₀ L M) : P.HasLipSmoothOn T L₀ M₀ L M :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx ↦ h.2.2.2.2.1 x (hST hx),
    fun i x hx ↦ h.2.2.2.2.2.1 i x (hST hx), fun x hx y hy ↦ h.2.2.2.2.2.2.1 x (hST hx) y (hST hy),
    fun i x hx y hy ↦ h.2.2.2.2.2.2.2.1 i x (hST hx) y (hST hy),
    fun x hx y hy ↦ h.2.2.2.2.2.2.2.2.1 x (hST hx) y (hST hy),
    fun i x hx y hy ↦ h.2.2.2.2.2.2.2.2.2 i x (hST hx) y (hST hy)⟩

/-- **Gradient norm bound from Lipschitz continuity** on a neighborhood of `x`. -/
theorem norm_gradient_le_of_lipschitz_nhds {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 ≤ L)
    (hS : S ∈ 𝓝 x) (hdiff : DifferentiableAt ℝ f x)
    (hlip : ∀ y ∈ S, |f y - f x| ≤ L * ‖y - x‖) : ‖∇ f x‖ ≤ L := by
  by_cases hgrad : ∇ f x = 0
  · rw [hgrad, norm_zero]; exact hL
  · have hpos : 0 < ‖∇ f x‖ := norm_pos_iff.mpr hgrad
    have hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • ∇ f x)) (‖∇ f x‖ ^ 2) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • ∇ f x) (∇ f x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (∇ f x)).const_add x
      have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ f x))
          (x + (0 : ℝ) • ∇ f x) := by
        simpa using hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
      have hcomp := hfd.comp_hasDerivAt 0 hline
      change HasDerivAt (fun t : ℝ ↦ f (x + t • ∇ f x))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ f x)) (∇ f x)) 0 at hcomp
      rwa [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] at hcomp
    have hslope : Tendsto (fun t : ℝ ↦ (f (x + t • ∇ f x) - f x) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (‖∇ f x‖ ^ 2)) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))
      refine hs.congr' (Eventually.of_forall fun t ↦ ?_)
      simp [slope_def_field]
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • ∇ f x ∈ S := by
      have hc : Tendsto (fun t : ℝ ↦ x + t • ∇ f x) (𝓝 (0 : ℝ)) (𝓝 x) := by
        have ht0 : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0) := tendsto_id
        simpa using tendsto_const_nhds.add (ht0.smul_const (∇ f x))
      exact (hc.mono_left nhdsWithin_le_nhds).eventually hS
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (f (x + t • ∇ f x) - f x) / t ≤ L * ‖∇ f x‖ := by
      filter_upwards [hmem, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
      have h1 := (le_abs_self _).trans (hlip _ ht)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le] at h1
      rw [div_le_iff₀ ht0]
      linarith
    have hsq : ‖∇ f x‖ ^ 2 ≤ L * ‖∇ f x‖ := le_of_tendsto hslope hbound
    nlinarith

/-- At a strictly feasible point `x` where all constraints are continuous, `HasLipSmoothOn` on
`P.feasibleSet` gives `‖∇ P.obj x‖ ≤ L₀`. -/
theorem norm_gradient_obj_le_of_strictFeasible {L₀ M₀ : ℝ} {L M : Fin m → ℝ}
    (hcont : ∀ i, Continuous (P.con i)) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictFeasibleSet) : ‖∇ P.obj x‖ ≤ L₀ :=
  norm_gradient_le_of_lipschitz_nhds hls.1.le
    (mem_of_superset ((P.isOpen_strictFeasibleSet hcont).mem_nhds hx)
      P.strictFeasibleSet_subset_feasibleSet)
    (hls.2.2.2.2.1 x (P.strictFeasibleSet_subset_feasibleSet hx))
    fun y hy ↦ hls.2.2.2.2.2.2.1 y hy x (P.strictFeasibleSet_subset_feasibleSet hx)

/-- At a strictly feasible point `x` where all constraints are continuous, `HasLipSmoothOn` on
`P.feasibleSet` gives `‖∇ (P.con i) x‖ ≤ L i`. -/
theorem norm_gradient_con_le_of_strictFeasible {L₀ M₀ : ℝ} {L M : Fin m → ℝ}
    (hcont : ∀ i, Continuous (P.con i)) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictFeasibleSet) (i : Fin m) :
    ‖∇ (P.con i) x‖ ≤ L i :=
  norm_gradient_le_of_lipschitz_nhds (hls.2.2.1 i).le
    (mem_of_superset ((P.isOpen_strictFeasibleSet hcont).mem_nhds hx)
      P.strictFeasibleSet_subset_feasibleSet)
    (hls.2.2.2.2.2.1 i x (P.strictFeasibleSet_subset_feasibleSet hx))
    fun y hy ↦ hls.2.2.2.2.2.2.2.1 i y hy x (P.strictFeasibleSet_subset_feasibleSet hx)

/-- **Assumption 3** (`assumption:3`): Slater starting point `x₀` with `con i x₀ ≤ -β`
for `β > 0`. -/
def HasSafeStart (x₀ : EuclideanSpace ℝ (Fin d)) (β : ℝ) : Prop :=
  0 < β ∧ ∀ i, P.con i x₀ ≤ -β

/-- Definitional unfolding of `HasSafeStart`. -/
theorem hasSafeStart_def (x₀ : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    P.HasSafeStart x₀ β = (0 < β ∧ ∀ i, P.con i x₀ ≤ -β) := rfl

@[simp, grind =]
theorem hasSafeStart_iff (x₀ : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    P.HasSafeStart x₀ β ↔ 0 < β ∧ ∀ i, P.con i x₀ ≤ -β := Iff.rfl

/-- A safe starting point is strictly feasible. -/
theorem HasSafeStart.mem_strictFeasibleSet {x₀ : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (h : P.HasSafeStart x₀ β) : x₀ ∈ P.strictFeasibleSet :=
  fun i ↦ lt_of_le_of_lt (h.2 i) (neg_lt_zero.mpr h.1)

/-- A safe starting point is feasible. -/
theorem HasSafeStart.mem_feasibleSet {x₀ : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (h : P.HasSafeStart x₀ β) : x₀ ∈ P.feasibleSet :=
  P.strictFeasibleSet_subset_feasibleSet h.mem_strictFeasibleSet

/-- Set of `ρ`-approximately active constraints `I_ρ(x) = {i | -fⁱ(x) ≤ ρ}`. -/
def approxActiveSet (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Set (Fin m) :=
  {i | -P.con i x ≤ ρ}

/-- Definitional unfolding of `approxActiveSet`. -/
theorem approxActiveSet_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    P.approxActiveSet ρ x = {i | -P.con i x ≤ ρ} := rfl

@[simp, grind =]
theorem mem_approxActiveSet_iff {ρ : ℝ} {x : EuclideanSpace ℝ (Fin d)} {i : Fin m} :
    i ∈ P.approxActiveSet ρ x ↔ -P.con i x ≤ ρ := Iff.rfl

/-- **Assumption 4** (`assumption:mfcq`, Extended MFCQ): for `ρ ∈ (0, β/2]` and every
`x ∈ P.feasibleSet`, there exists a unit direction `s_x` with `l < ⟪s_x, ∇ (P.con i) x⟫_ℝ` for
all `i ∈ P.approxActiveSet ρ x`. -/
def HasExtendedMFCQ (β ρ l : ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ β / 2 ∧ 0 < l ∧
  ∀ x ∈ P.feasibleSet, ∃ s : EuclideanSpace ℝ (Fin d),
    ‖s‖ = 1 ∧ ∀ i ∈ P.approxActiveSet ρ x, l < ⟪s, ∇ (P.con i) x⟫_ℝ

/-- Definitional unfolding of `HasExtendedMFCQ`. -/
theorem hasExtendedMFCQ_def (β ρ l : ℝ) :
    P.HasExtendedMFCQ β ρ l = (0 < ρ ∧ ρ ≤ β / 2 ∧ 0 < l ∧
      ∀ x ∈ P.feasibleSet, ∃ s : EuclideanSpace ℝ (Fin d),
        ‖s‖ = 1 ∧ ∀ i ∈ P.approxActiveSet ρ x, l < ⟪s, ∇ (P.con i) x⟫_ℝ) := rfl

@[simp, grind =]
theorem hasExtendedMFCQ_iff (β ρ l : ℝ) :
    P.HasExtendedMFCQ β ρ l ↔ 0 < ρ ∧ ρ ≤ β / 2 ∧ 0 < l ∧
      ∀ x ∈ P.feasibleSet, ∃ s : EuclideanSpace ℝ (Fin d),
        ‖s‖ = 1 ∧ ∀ i ∈ P.approxActiveSet ρ x, l < ⟪s, ∇ (P.con i) x⟫_ℝ := Iff.rfl

/-- Extended MFCQ implies classical `Optimization.NonlinearProgram.HasMFCQ` at every differentiable
feasible point `x`. -/
theorem hasMFCQ_of_hasExtendedMFCQ {β ρ l : ℝ} (hmfcq : P.HasExtendedMFCQ β ρ l)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.feasibleSet)
    (hdiff : ∀ i, DifferentiableAt ℝ (P.con i) x) :
    P.toNonlinearProgram.HasMFCQ x := by
  obtain ⟨hρ, -, hl, hdir⟩ := hmfcq
  obtain ⟨s, _, hs⟩ := hdir x hx
  rw [NonlinearProgram.hasMFCQ_iff_gradient]
  refine ⟨linearIndependent_empty_type, -s, fun i ↦ i.elim, fun i hi ↦ ?_⟩
  have hact : -P.con i x = 0 := by simpa [toNonlinearProgram] using hi
  have hi' : i ∈ P.approxActiveSet ρ x := by rw [mem_approxActiveSet_iff, hact]; exact hρ.le
  have hgrad : ∇ (P.toNonlinearProgram.ineqCon i) x = -∇ (P.con i) x := by
    have hhas : HasGradientAt (fun y ↦ -P.con i y) (-∇ (P.con i) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (hasGradientAt_iff_hasFDerivAt.mp (hdiff i).hasGradientAt).neg
    simpa [toNonlinearProgram] using hhas.gradient
  rw [hgrad, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
  exact hl.trans (hs i hi')

/-- **Assumption 5** (`assumption:convexity`): `obj` and all `con i` are convex on `ℝ^d`. -/
def IsConvex : Prop :=
  ConvexOn ℝ Set.univ P.obj ∧ ∀ i, ConvexOn ℝ Set.univ (P.con i)

/-- Definitional unfolding of `IsConvex`. -/
theorem isConvex_def :
    P.IsConvex = (ConvexOn ℝ Set.univ P.obj ∧ ∀ i, ConvexOn ℝ Set.univ (P.con i)) := rfl

@[simp, grind =]
theorem isConvex_iff :
    P.IsConvex ↔ ConvexOn ℝ Set.univ P.obj ∧ ∀ i, ConvexOn ℝ Set.univ (P.con i) := Iff.rfl

/-- **`ε`-approximate KKT condition** (`KKT.1`–`KKT.3`). -/
def IsEpsKKTPoint (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) (lam : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ (∀ i, 0 ≤ -P.con i x) ∧ (∀ i, lam i * (-P.con i x) ≤ ε) ∧
    ‖∇ P.obj x + ∑ i : Fin m, lam i • ∇ (P.con i) x‖ ≤ ε

/-- Definitional unfolding of `IsEpsKKTPoint`. -/
theorem isEpsKKTPoint_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) (lam : Fin m → ℝ) :
    P.IsEpsKKTPoint ε x lam =
      ((∀ i, 0 ≤ lam i) ∧ (∀ i, 0 ≤ -P.con i x) ∧ (∀ i, lam i * (-P.con i x) ≤ ε) ∧
        ‖∇ P.obj x + ∑ i : Fin m, lam i • ∇ (P.con i) x‖ ≤ ε) := rfl

@[simp, grind =]
theorem isEpsKKTPoint_iff (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) (lam : Fin m → ℝ) :
    P.IsEpsKKTPoint ε x lam ↔
      (∀ i, 0 ≤ lam i) ∧ (∀ i, 0 ≤ -P.con i x) ∧ (∀ i, lam i * (-P.con i x) ≤ ε) ∧
        ‖∇ P.obj x + ∑ i : Fin m, lam i • ∇ (P.con i) x‖ ≤ ε := Iff.rfl

/-- Exact `0`-KKT equivalence with `Optimization.NonlinearProgram.IsKKTPoint` at differentiable
points. -/
theorem isEpsKKTPoint_zero_iff_isKKTPoint {x : EuclideanSpace ℝ (Fin d)} (lam : Fin m → ℝ)
    (hdiff : ∀ i, DifferentiableAt ℝ (P.con i) x) :
    P.IsEpsKKTPoint 0 x lam ↔ P.toNonlinearProgram.IsKKTPoint x Empty.elim lam := by
  rw [isEpsKKTPoint_iff, NonlinearProgram.isKKTPoint_iff_gradient]
  have hfeas : (∀ i, 0 ≤ -P.con i x) ↔ P.toNonlinearProgram.IsFeasible x := by
    simp [toNonlinearProgram]
  have hgrad_con : ∀ i : Fin m, ∇ (fun y ↦ -P.con i y) x = -∇ (P.con i) x := fun i ↦ by
    have hhas : HasGradientAt (fun y ↦ -P.con i y) (-∇ (P.con i) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (hasGradientAt_iff_hasFDerivAt.mp (hdiff i).hasGradientAt).neg
    exact hhas.gradient
  have hstat :
      ‖∇ P.obj x + ∑ i : Fin m, lam i • ∇ (P.con i) x‖ ≤ 0 ↔
        ∇ P.toNonlinearProgram.obj x -
          (∑ i : Empty, (Empty.elim i : ℝ) • ∇ (P.toNonlinearProgram.eqCon i) x) -
          ∑ i : Fin m, lam i • ∇ (P.toNonlinearProgram.ineqCon i) x = 0 := by
    simp only [toNonlinearProgram, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      norm_le_zero_iff]
    simp_rw [hgrad_con, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  constructor
  · rintro ⟨hlam, hcon, hcs, hst⟩
    refine ⟨hfeas.mp hcon, hlam, fun i ↦ ?_, hstat.mp hst⟩
    have h1 := hcs i
    have h2 : 0 ≤ lam i * (-P.con i x) := mul_nonneg (hlam i) (hcon i)
    simpa [toNonlinearProgram] using le_antisymm h1 h2
  · rintro ⟨hf, hlam, hcs, hst⟩
    refine ⟨hlam, hfeas.mpr hf, fun i ↦ ?_, hstat.mpr hst⟩
    have h1 : lam i * (-P.con i x) = 0 := by simpa [toNonlinearProgram] using hcs i
    exact h1.le

/-- **Log-barrier stationarity criterion (`crit:1`)**: if `x` is strictly feasible and
`‖∇ B_η(x)‖ ≤ η` (`η > 0`), then `(x, λ)` with `λⁱ = η / (-fⁱ(x))` is an `η`-approximate
KKT point of `(P)`. -/
theorem isEpsKKTPoint_of_norm_logBarrierGrad_le {η : ℝ} (hη : 0 < η)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.strictFeasibleSet)
    (hgrad : ‖P.logBarrierGrad η x‖ ≤ η) :
    P.IsEpsKKTPoint η x (fun i ↦ η / (-P.con i x)) := by
  refine ⟨fun i ↦ div_nonneg hη.le (neg_pos.mpr (hx i)).le,
    fun i ↦ (neg_pos.mpr (hx i)).le, fun i ↦ ?_, ?_⟩
  · have hpos : 0 < -P.con i x := neg_pos.mpr (hx i)
    rw [div_mul_cancel₀ _ hpos.ne']
  · simpa [logBarrierGrad_apply, Finset.smul_sum, smul_smul, div_eq_mul_inv] using hgrad

end Assumptions

end BarrierProgram

end Papers.arxiv_2207_10415
