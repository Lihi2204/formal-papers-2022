module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Nguyen Thanh Huong, Dang
   Quang Long, "Existence results and numerical solution of fully fourth order nonlinear
   functional differential equations", arXiv:2208.05685 (v1), https://arxiv.org/abs/2208.05685.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ClampedBeamBVP.Operators
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc

/-!
# Existence and Uniqueness for Fourth-Order Nonlinear Functional BVPs

Reduction of the fully fourth-order clamped-beam nonlinear functional differential boundary value
problem on $[0, 1]$ with four delaying/deviating arguments $\varphi_0, \dots, \varphi_3$ to a
fixed-point equation $A\psi = \psi$ on $C([0, 1], \mathbb{R})$, together with the Banach
contraction existence and uniqueness theorem on the closed ball $B[0, M]$ and a non-uniqueness
witness showing that the a priori derivative bound is essential when $f$ is only constrained on
$\mathcal{D}_M$, formalized under standard Lean axioms.

## Main declarations

* Problem specification and classical solution predicate: `BVPProblem`, `BVPProblem.hermitePoly`,
  `BVPProblem.evalState`, `BVPProblem.IsSolution`, `BVPProblem.isSolution_iff_iteratedDeriv`,
  `BVPProblem.isSolution_iff_iteratedDeriv_of_domainD`.
* Green $L^1$ bounds, Hermite norms, and invariant domain: `greenL1Bound`,
  `BVPProblem.hermiteDerivNorm`, `BVPProblem.stateBound`, `BVPProblem.domainD`,
  `BVPProblem.SatisfiesAPrioriBound`.
* Integral operator reduction and equivalence: `BVPProblem.inducedState`, `BVPProblem.opA`,
  `BVPProblem.evalState_eq_inducedState_of_isClampedBeamBVPSol`,
  `BVPProblem.opA_eq_f_evalState_of_isClampedBeamBVPSol`,
  `BVPProblem.prop1_of_fixedPt`, `BVPProblem.prop1_to_fixedPt`, `BVPProblem.prop1_iff`.
* Contraction constant, fixed point, exact solution, and uniqueness: `contractionConst`,
  `BVPProblem.thm1_existsUnique_fixedPt`, `BVPProblem.fixedPtPsi`, `BVPProblem.exactSolU`,
  `BVPProblem.satisfiesAPrioriBound_of_isClampedBeamBVPSol`, `BVPProblem.thm1`,
  `thm1_nonunique_without_aPrioriBound`.

## Source correspondence

`Paper1_11-8_.tex` (`arXiv:2208.05685v1`):
* Section 1 (eqs. (1)–(2)): `BVPProblem`, `BVPProblem.evalState`, `BVPProblem.IsSolution`.
* Section 2 (eqs. (3)–(17)): `BVPProblem.opA`,
  `BVPProblem.opA_eq_f_evalState_of_isClampedBeamBVPSol`, `BVPProblem.prop1_of_fixedPt`,
  `BVPProblem.prop1_to_fixedPt`, `BVPProblem.prop1_iff`, `greenL1Bound`,
  `BVPProblem.hermiteDerivNorm`, `BVPProblem.domainD`,
  `BVPProblem.satisfiesAPrioriBound_of_isClampedBeamBVPSol`, `contractionConst`, `BVPProblem.thm1`.

## Formalization Notes

In `\label{thm1}`, when boundedness and Lipschitz hypotheses on $f$ are imposed only on
$\mathcal{D}_M$, uniqueness holds within the class of $C^4([0, 1])$ solutions satisfying the
a priori bound~\eqref{eq17} (`BVPProblem.SatisfiesAPrioriBound`), whereas additional solutions
leaving $\mathcal{D}_M$ can exist (`thm1_nonunique_without_aPrioriBound`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2208_05685

/-! ### 1. BVP Problem Specification and Classical Solutions -/

section Problem

/-- Data specifying a fourth-order clamped-beam functional differential boundary value problem on
`[0, 1]`, consisting of the nonlinearity `f`, four deviating arguments `φ 0` through `φ 3`, and
clamped boundary values `u(0) = a`, `u(1) = b`, `u'(0) = c`, `u'(1) = d`. -/
@[ext]
structure BVPProblem where
  /-- Right-hand nonlinearity `f(t, u(t), u(φ₀(t)), ..., u'''(φ₃(t)))`. -/
  f : ℝ → (Fin 8 → ℝ) → ℝ
  /-- Four deviating arguments `φ₀, φ₁, φ₂, φ₃`. -/
  φ : Fin 4 → ℝ → ℝ
  /-- Boundary value `u(0) = a`. -/
  a : ℝ
  /-- Boundary value `u(1) = b`. -/
  b : ℝ
  /-- Boundary slope `u'(0) = c`. -/
  c : ℝ
  /-- Boundary slope `u'(1) = d`. -/
  d : ℝ

namespace BVPProblem

/-- Cubic Hermite polynomial matching the clamped boundary values `(a, b, c, d)` on `[0, 1]`. -/
@[expose] noncomputable def hermitePoly (prob : BVPProblem) : ℝ → ℝ :=
  ODE.clampedBeamBoundaryPoly prob.a prob.b prob.c prob.d

/-- Definitional formula for `BVPProblem.hermitePoly`. -/
theorem hermitePoly_def (prob : BVPProblem) :
    prob.hermitePoly = ODE.clampedBeamBoundaryPoly prob.a prob.b prob.c prob.d := rfl

/-- Pointwise formula for `BVPProblem.hermitePoly`. -/
theorem hermitePoly_apply (prob : BVPProblem) (t : ℝ) :
    prob.hermitePoly t = ODE.clampedBeamBoundaryPoly prob.a prob.b prob.c prob.d t := rfl

/-- Smoothness of `BVPProblem.hermitePoly` of arbitrary order on `ℝ`. -/
theorem contDiff_hermitePoly (prob : BVPProblem) (n : WithTop ℕ∞) :
    ContDiff ℝ n prob.hermitePoly :=
  ODE.contDiff_clampedBeamBoundaryPoly prob.a prob.b prob.c prob.d n

/-- Smoothness of `BVPProblem.hermitePoly` of arbitrary order on `[0, 1]`. -/
theorem contDiffOn_hermitePoly (prob : BVPProblem) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n prob.hermitePoly (Icc 0 1) :=
  ODE.contDiffOn_clampedBeamBoundaryPoly prob.a prob.b prob.c prob.d n

@[simp, grind =] theorem hermitePoly_zero (prob : BVPProblem) : prob.hermitePoly 0 = prob.a :=
  ODE.clampedBeamBoundaryPoly_zero prob.a prob.b prob.c prob.d

@[simp, grind =] theorem hermitePoly_one (prob : BVPProblem) : prob.hermitePoly 1 = prob.b :=
  ODE.clampedBeamBoundaryPoly_one prob.a prob.b prob.c prob.d

@[simp, grind =] theorem deriv_hermitePoly_zero (prob : BVPProblem) :
    deriv prob.hermitePoly 0 = prob.c :=
  ODE.deriv_clampedBeamBoundaryPoly_zero prob.a prob.b prob.c prob.d

@[simp, grind =] theorem deriv_hermitePoly_one (prob : BVPProblem) :
    deriv prob.hermitePoly 1 = prob.d :=
  ODE.deriv_clampedBeamBoundaryPoly_one prob.a prob.b prob.c prob.d

/-- Eight-component state vector `(u(t), u(φ₀(t)), u'(t), u'(φ₁(t)), u''(t), u''(φ₂(t)),
u'''(t), u'''(φ₃(t)))` associated to `u` at `t`, using derivatives within `[0, 1]`. -/
@[expose] noncomputable def evalState (prob : BVPProblem) (u : ℝ → ℝ) (t : ℝ) : Fin 8 → ℝ
  | 0 => u t
  | 1 => u (prob.φ 0 t)
  | 2 => derivWithin u (Icc 0 1) t
  | 3 => derivWithin u (Icc 0 1) (prob.φ 1 t)
  | 4 => iteratedDerivWithin 2 u (Icc 0 1) t
  | 5 => iteratedDerivWithin 2 u (Icc 0 1) (prob.φ 2 t)
  | 6 => iteratedDerivWithin 3 u (Icc 0 1) t
  | 7 => iteratedDerivWithin 3 u (Icc 0 1) (prob.φ 3 t)

@[simp] theorem evalState_zero (prob : BVPProblem) (u : ℝ → ℝ) (t : ℝ) :
    prob.evalState u t 0 = u t := rfl

@[simp] theorem evalState_one (prob : BVPProblem) (u : ℝ → ℝ) (t : ℝ) :
    prob.evalState u t 1 = u (prob.φ 0 t) := rfl

@[simp] theorem evalState_two (prob : BVPProblem) (u : ℝ → ℝ) (t : ℝ) :
    prob.evalState u t 2 = derivWithin u (Icc 0 1) t := rfl

@[simp] theorem evalState_three (prob : BVPProblem) (u : ℝ → ℝ) (t : ℝ) :
    prob.evalState u t 3 = derivWithin u (Icc 0 1) (prob.φ 1 t) := rfl

@[simp] theorem evalState_four (prob : BVPProblem) (u : ℝ → ℝ) (t : ℝ) :
    prob.evalState u t 4 = iteratedDerivWithin 2 u (Icc 0 1) t := rfl

@[simp] theorem evalState_five (prob : BVPProblem) (u : ℝ → ℝ) (t : ℝ) :
    prob.evalState u t 5 = iteratedDerivWithin 2 u (Icc 0 1) (prob.φ 2 t) := rfl

@[simp] theorem evalState_six (prob : BVPProblem) (u : ℝ → ℝ) (t : ℝ) :
    prob.evalState u t 6 = iteratedDerivWithin 3 u (Icc 0 1) t := rfl

@[simp] theorem evalState_seven (prob : BVPProblem) (u : ℝ → ℝ) (t : ℝ) :
    prob.evalState u t 7 = iteratedDerivWithin 3 u (Icc 0 1) (prob.φ 3 t) := rfl

/-- Continuity on `[0, 1]` of `prob.evalState u` whenever `u ∈ C⁴([0, 1])` and each `prob.φ m`
maps `[0, 1]` continuously into `[0, 1]`. -/
theorem continuousOn_evalState (prob : BVPProblem) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 4 u (Icc 0 1)) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1) :
    ContinuousOn (prob.evalState u) (Icc 0 1) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hc0 : ContinuousOn u (Icc 0 1) := hu.continuousOn
  have hc1 : ContinuousOn (derivWithin u (Icc 0 1)) (Icc 0 1) := by
    simpa only [iteratedDerivWithin_one] using
      hu.continuousOn_iteratedDerivWithin (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ 4) hud
  have hc2 : ContinuousOn (iteratedDerivWithin 2 u (Icc 0 1)) (Icc 0 1) :=
    hu.continuousOn_iteratedDerivWithin (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ 4) hud
  have hc3 : ContinuousOn (iteratedDerivWithin 3 u (Icc 0 1)) (Icc 0 1) :=
    hu.continuousOn_iteratedDerivWithin (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ 4) hud
  refine continuousOn_pi.2 fun i ↦ ?_
  fin_cases i
  · exact hc0
  · exact hc0.comp (hφ 0) fun t ht ↦ hφ_mem 0 t ht
  · exact hc1
  · exact hc1.comp (hφ 1) fun t ht ↦ hφ_mem 1 t ht
  · exact hc2
  · exact hc2.comp (hφ 2) fun t ht ↦ hφ_mem 2 t ht
  · exact hc3
  · exact hc3.comp (hφ 3) fun t ht ↦ hφ_mem 3 t ht

/-- Classical solution predicate for the fourth-order functional BVP on `[0, 1]`: `u ∈ C⁴([0, 1])`
satisfies the clamped boundary conditions and `u⁽⁴⁾(t) = f(t, U(t))` on `[0, 1]`. -/
@[expose] def IsSolution (prob : BVPProblem) (u : ℝ → ℝ) : Prop :=
  ODE.IsClampedBeamBVPSol prob.a prob.b prob.c prob.d
    (fun t ↦ prob.f t (prob.evalState u t)) u

/-- Definitional formula for `BVPProblem.IsSolution`. -/
theorem isSolution_def (prob : BVPProblem) (u : ℝ → ℝ) :
    prob.IsSolution u =
      ODE.IsClampedBeamBVPSol prob.a prob.b prob.c prob.d
        (fun t ↦ prob.f t (prob.evalState u t)) u := rfl

@[simp, grind =] theorem isSolution_iff (prob : BVPProblem) (u : ℝ → ℝ) :
    prob.IsSolution u ↔
      ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = prob.a ∧ u 1 = prob.b ∧
        derivWithin u (Icc 0 1) 0 = prob.c ∧ derivWithin u (Icc 0 1) 1 = prob.d ∧
        EqOn (iteratedDerivWithin 4 u (Icc 0 1)) (fun t ↦ prob.f t (prob.evalState u t))
          (Icc 0 1) :=
  ODE.isClampedBeamBVPSol_iff prob.a prob.b prob.c prob.d
    (fun t ↦ prob.f t (prob.evalState u t)) u

/-- Equivalence between `BVPProblem.IsSolution` and the interior ordinary-derivative equation
`iteratedDeriv 4 u t = f(t, U(t))` on `(0, 1)` when `t ↦ f(t, U(t))` is continuous on `[0, 1]`.
-/
theorem isSolution_iff_iteratedDeriv (prob : BVPProblem) {u : ℝ → ℝ}
    (hf : ContinuousOn (fun t ↦ prob.f t (prob.evalState u t)) (Icc 0 1)) :
    prob.IsSolution u ↔
      ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = prob.a ∧ u 1 = prob.b ∧
        derivWithin u (Icc 0 1) 0 = prob.c ∧ derivWithin u (Icc 0 1) 1 = prob.d ∧
        ∀ t ∈ Ioo 0 1, iteratedDeriv 4 u t = prob.f t (prob.evalState u t) :=
  ODE.isClampedBeamBVPSol_iff_iteratedDeriv hf

/-- Equivalence between `BVPProblem.IsSolution` and the interior ordinary-derivative equation
`iteratedDeriv 4 u t = f(t, U(t))` on `(0, 1)` when `f` and `φ₀, ..., φ₃` are continuous. -/
theorem isSolution_iff_iteratedDeriv_of_continuousOn (prob : BVPProblem) {u : ℝ → ℝ}
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf : ContinuousOn (Function.uncurry prob.f) (Icc (0 : ℝ) 1 ×ˢ univ)) :
    prob.IsSolution u ↔
      ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = prob.a ∧ u 1 = prob.b ∧
        derivWithin u (Icc 0 1) 0 = prob.c ∧ derivWithin u (Icc 0 1) 1 = prob.d ∧
        ∀ t ∈ Ioo 0 1, iteratedDeriv 4 u t = prob.f t (prob.evalState u t) := by
  have hcont_of : ContDiffOn ℝ 4 u (Icc 0 1) →
      ContinuousOn (fun t ↦ prob.f t (prob.evalState u t)) (Icc 0 1) := fun hu ↦ by
    have heval := prob.continuousOn_evalState hu hφ hφ_mem
    exact hf.comp (continuousOn_id.prodMk heval) fun t ht ↦ ⟨ht, trivial⟩
  constructor
  · intro hsol
    have hu := (prob.isSolution_iff u).mp hsol |>.1
    exact (prob.isSolution_iff_iteratedDeriv (hcont_of hu)).mp hsol
  · intro h
    exact (prob.isSolution_iff_iteratedDeriv (hcont_of h.1)).mpr h

end BVPProblem

end Problem

/-! ### 2. Green $L^1$ Bounds, Hermite Derivative Norms, and Domain $\mathcal{D}_M$ -/

section BoundsAndDomain

/-- Sharp $L^1$ upper bounds `M₀, M₁, M₂, M₃` on the Green kernels `G₀, G₁, G₂, G₃` over `[0, 1]`.
-/
@[expose] noncomputable def greenL1Bound : Fin 4 → ℝ
  | 0 => 1 / 384
  | 1 => 1 / (72 * Real.sqrt 3)
  | 2 => 1 / 12
  | 3 => 1 / 2

@[simp] theorem greenL1Bound_zero : greenL1Bound 0 = 1 / 384 := rfl
@[simp] theorem greenL1Bound_one : greenL1Bound 1 = 1 / (72 * Real.sqrt 3) := rfl
@[simp] theorem greenL1Bound_two : greenL1Bound 2 = 1 / 12 := rfl
@[simp] theorem greenL1Bound_three : greenL1Bound 3 = 1 / 2 := rfl

/-- Positivity of `greenL1Bound m` for all `m : Fin 4`. -/
theorem greenL1Bound_pos (m : Fin 4) : 0 < greenL1Bound m := by
  fin_cases m <;> dsimp only [greenL1Bound]
  · norm_num
  · exact one_div_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
  · norm_num
  · norm_num

/-- Nonnegativity of `greenL1Bound m` for all `m : Fin 4`. -/
theorem greenL1Bound_nonneg (m : Fin 4) : 0 ≤ greenL1Bound m :=
  (greenL1Bound_pos m).le

namespace BVPProblem

/-- Supremum norm `‖g^(m)‖` of the `m`-th derivative of the Hermite boundary polynomial on `[0, 1]`.
-/
@[expose] noncomputable def hermiteDerivNorm (prob : BVPProblem) (m : Fin 4) : ℝ :=
  sSup ((fun t ↦ |iteratedDeriv m.1 prob.hermitePoly t|) '' Icc 0 1)

/-- Definitional formula for `BVPProblem.hermiteDerivNorm`. -/
theorem hermiteDerivNorm_def (prob : BVPProblem) (m : Fin 4) :
    prob.hermiteDerivNorm m =
      sSup ((fun t ↦ |iteratedDeriv m.1 prob.hermitePoly t|) '' Icc 0 1) := rfl

private lemma bddAbove_image_hermiteDeriv (prob : BVPProblem) (m : Fin 4) :
    BddAbove ((fun t ↦ |iteratedDeriv m.1 prob.hermitePoly t|) '' Icc 0 1) := by
  have hiter : Continuous (iteratedDeriv m.1 prob.hermitePoly) :=
    ContDiff.continuous_iteratedDeriv' m.1 (prob.contDiff_hermitePoly (m.1 : ℕ))
  have hcont : Continuous fun t ↦ |iteratedDeriv m.1 prob.hermitePoly t| :=
    continuous_abs.comp hiter
  exact (isCompact_Icc.image hcont).bddAbove

private lemma nonempty_image_hermiteDeriv (prob : BVPProblem) (m : Fin 4) :
    ((fun t ↦ |iteratedDeriv m.1 prob.hermitePoly t|) '' Icc 0 1).Nonempty :=
  ⟨_, 0, left_mem_Icc.mpr zero_le_one, rfl⟩

/-- Nonnegativity of `BVPProblem.hermiteDerivNorm`. -/
theorem hermiteDerivNorm_nonneg (prob : BVPProblem) (m : Fin 4) :
    0 ≤ prob.hermiteDerivNorm m :=
  (abs_nonneg _).trans (le_csSup (prob.bddAbove_image_hermiteDeriv m)
    ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩)

/-- Pointwise bound `|g^(m)(t)| ≤ ‖g^(m)‖` for `t ∈ [0, 1]`. -/
theorem abs_iteratedDeriv_hermitePoly_le_hermiteDerivNorm (prob : BVPProblem) (m : Fin 4)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iteratedDeriv m.1 prob.hermitePoly t| ≤ prob.hermiteDerivNorm m :=
  le_csSup (prob.bddAbove_image_hermiteDeriv m) (mem_image_of_mem _ ht)

/-- Characterization of upper bounds on `BVPProblem.hermiteDerivNorm`. -/
theorem hermiteDerivNorm_le_iff (prob : BVPProblem) (m : Fin 4) (B : ℝ) :
    prob.hermiteDerivNorm m ≤ B ↔
      ∀ t ∈ Icc 0 1, |iteratedDeriv m.1 prob.hermitePoly t| ≤ B :=
  ⟨fun h _ ht ↦ (prob.abs_iteratedDeriv_hermitePoly_le_hermiteDerivNorm m ht).trans h,
    fun h ↦ csSup_le (prob.nonempty_image_hermiteDeriv m) (forall_mem_image.2 h)⟩

/-- Coincidence of `iteratedDerivWithin m.1` and `iteratedDeriv m.1` for `prob.hermitePoly` on
`[0, 1]`. -/
theorem iteratedDerivWithin_hermitePoly_eq (prob : BVPProblem) (m : Fin 4)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    iteratedDerivWithin m.1 prob.hermitePoly (Icc 0 1) t =
      iteratedDeriv m.1 prob.hermitePoly t :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    ((prob.contDiff_hermitePoly (m.1 : ℕ)).contDiffAt) ht

/-- Pointwise bound `|iteratedDerivWithin m.1 prob.hermitePoly (Icc 0 1) t| ≤ ‖g^(m)‖` on
`[0, 1]`. -/
theorem abs_iteratedDerivWithin_hermitePoly_le_hermiteDerivNorm (prob : BVPProblem) (m : Fin 4)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    |iteratedDerivWithin m.1 prob.hermitePoly (Icc 0 1) t| ≤ prob.hermiteDerivNorm m := by
  rw [prob.iteratedDerivWithin_hermitePoly_eq m ht]
  exact prob.abs_iteratedDeriv_hermitePoly_le_hermiteDerivNorm m ht

/-- Componentwise state bound `‖g^(m)‖ + M_m * M` for the `i`-th coordinate of `U(t)`. -/
@[expose] noncomputable def stateBound (prob : BVPProblem) (M : ℝ) (i : Fin 8) : ℝ :=
  prob.hermiteDerivNorm ⟨i.1 / 2, by omega⟩ + greenL1Bound ⟨i.1 / 2, by omega⟩ * M

/-- Definitional formula for `BVPProblem.stateBound`. -/
theorem stateBound_def (prob : BVPProblem) (M : ℝ) (i : Fin 8) :
    prob.stateBound M i =
      prob.hermiteDerivNorm ⟨i.1 / 2, by omega⟩ + greenL1Bound ⟨i.1 / 2, by omega⟩ * M := rfl

@[simp] theorem stateBound_zero (prob : BVPProblem) (M : ℝ) :
    prob.stateBound M 0 = prob.hermiteDerivNorm 0 + greenL1Bound 0 * M := rfl
@[simp] theorem stateBound_one (prob : BVPProblem) (M : ℝ) :
    prob.stateBound M 1 = prob.hermiteDerivNorm 0 + greenL1Bound 0 * M := rfl
@[simp] theorem stateBound_two (prob : BVPProblem) (M : ℝ) :
    prob.stateBound M 2 = prob.hermiteDerivNorm 1 + greenL1Bound 1 * M := rfl
@[simp] theorem stateBound_three (prob : BVPProblem) (M : ℝ) :
    prob.stateBound M 3 = prob.hermiteDerivNorm 1 + greenL1Bound 1 * M := rfl
@[simp] theorem stateBound_four (prob : BVPProblem) (M : ℝ) :
    prob.stateBound M 4 = prob.hermiteDerivNorm 2 + greenL1Bound 2 * M := rfl
@[simp] theorem stateBound_five (prob : BVPProblem) (M : ℝ) :
    prob.stateBound M 5 = prob.hermiteDerivNorm 2 + greenL1Bound 2 * M := rfl
@[simp] theorem stateBound_six (prob : BVPProblem) (M : ℝ) :
    prob.stateBound M 6 = prob.hermiteDerivNorm 3 + greenL1Bound 3 * M := rfl
@[simp] theorem stateBound_seven (prob : BVPProblem) (M : ℝ) :
    prob.stateBound M 7 = prob.hermiteDerivNorm 3 + greenL1Bound 3 * M := rfl

/-- Nonnegativity of `BVPProblem.stateBound` when `0 ≤ M`. -/
theorem stateBound_nonneg (prob : BVPProblem) {M : ℝ} (hM : 0 ≤ M) (i : Fin 8) :
    0 ≤ prob.stateBound M i :=
  add_nonneg (prob.hermiteDerivNorm_nonneg _) (mul_nonneg (greenL1Bound_nonneg _) hM)

/-- Invariant domain `D_M ⊆ ℝ × ℝ⁸` where `t ∈ [0, 1]` and each coordinate `i` is bounded by
`prob.stateBound M i`. -/
@[expose] def domainD (prob : BVPProblem) (M : ℝ) : Set (ℝ × (Fin 8 → ℝ)) :=
  { p | p.1 ∈ Icc (0 : ℝ) 1 ∧ ∀ i : Fin 8, |p.2 i| ≤ prob.stateBound M i }

/-- Definitional formula for `BVPProblem.domainD`. -/
theorem domainD_def (prob : BVPProblem) (M : ℝ) :
    prob.domainD M =
      { p | p.1 ∈ Icc (0 : ℝ) 1 ∧ ∀ i : Fin 8, |p.2 i| ≤ prob.stateBound M i } := rfl

/-- Membership characterization for `BVPProblem.domainD`. -/
theorem mem_domainD_iff (prob : BVPProblem) (M : ℝ) (p : ℝ × (Fin 8 → ℝ)) :
    p ∈ prob.domainD M ↔
      p.1 ∈ Icc (0 : ℝ) 1 ∧ ∀ i : Fin 8, |p.2 i| ≤ prob.stateBound M i :=
  Iff.rfl

/-- Origin `(0, 0)` belongs to `prob.domainD M` whenever `0 ≤ M`. -/
theorem zero_mem_domainD (prob : BVPProblem) {M : ℝ} (hM : 0 ≤ M) :
    (0 : ℝ × (Fin 8 → ℝ)) ∈ prob.domainD M :=
  ⟨left_mem_Icc.mpr zero_le_one, fun i ↦ by
    simpa only [Prod.snd_zero, Pi.zero_apply, abs_zero] using prob.stateBound_nonneg hM i⟩

/-- Any `(t, 0)` with `t ∈ [0, 1]` belongs to `prob.domainD M` whenever `0 ≤ M`. -/
theorem pair_zero_mem_domainD (prob : BVPProblem) {M : ℝ} (hM : 0 ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 1) : (t, (0 : Fin 8 → ℝ)) ∈ prob.domainD M :=
  ⟨ht, fun i ↦ by simpa only [Pi.zero_apply, abs_zero] using prob.stateBound_nonneg hM i⟩

/-- Product representation of `BVPProblem.domainD` as `[0, 1] × ∏_i [-B_i, B_i]`. -/
theorem domainD_eq_univ_prod (prob : BVPProblem) (M : ℝ) :
    prob.domainD M =
      Icc (0 : ℝ) 1 ×ˢ Set.univ.pi (fun i ↦ Icc (-prob.stateBound M i) (prob.stateBound M i)) := by
  ext ⟨t, x⟩
  simp only [mem_domainD_iff, mem_prod, mem_univ_pi, mem_Icc, abs_le]

/-- Compactness of `BVPProblem.domainD M`. -/
theorem isCompact_domainD (prob : BVPProblem) (M : ℝ) : IsCompact (prob.domainD M) := by
  rw [prob.domainD_eq_univ_prod M]
  exact isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- A priori derivative bound `|u^(m)(t)| ≤ ‖g^(m)‖ + M_m * M` on `[0, 1]` for `m = 0, ..., 3`.
-/
@[expose] def SatisfiesAPrioriBound (prob : BVPProblem) (M : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ m : Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
    |iteratedDerivWithin m.1 u (Icc 0 1) t| ≤ prob.hermiteDerivNorm m + greenL1Bound m * M

/-- Definitional formula for `BVPProblem.SatisfiesAPrioriBound`. -/
theorem satisfiesAPrioriBound_def (prob : BVPProblem) (M : ℝ) (u : ℝ → ℝ) :
    prob.SatisfiesAPrioriBound M u =
      (∀ m : Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin m.1 u (Icc 0 1) t| ≤
          prob.hermiteDerivNorm m + greenL1Bound m * M) := rfl

@[simp, grind =] theorem satisfiesAPrioriBound_iff (prob : BVPProblem) (M : ℝ) (u : ℝ → ℝ) :
    prob.SatisfiesAPrioriBound M u ↔
      ∀ m : Fin 4, ∀ t ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin m.1 u (Icc 0 1) t| ≤
          prob.hermiteDerivNorm m + greenL1Bound m * M := Iff.rfl

/-- If `u` satisfies the a priori bound for `M` and each `φ m` preserves `[0, 1]`, then
`(t, prob.evalState u t)` lies in `prob.domainD M` for all `t ∈ [0, 1]`. -/
theorem evalState_mem_domainD_of_satisfiesAPrioriBound (prob : BVPProblem) {M : ℝ} {u : ℝ → ℝ}
    (hbd : prob.SatisfiesAPrioriBound M u)
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) : (t, prob.evalState u t) ∈ prob.domainD M := by
  refine ⟨ht, fun i ↦ ?_⟩
  fin_cases i
  · change |u t| ≤ prob.hermiteDerivNorm 0 + greenL1Bound 0 * M
    simpa only [Fin.val_zero, iteratedDerivWithin_zero] using hbd 0 t ht
  · change |u (prob.φ 0 t)| ≤ prob.hermiteDerivNorm 0 + greenL1Bound 0 * M
    simpa only [Fin.val_zero, iteratedDerivWithin_zero] using hbd 0 (prob.φ 0 t) (hφ_mem 0 t ht)
  · change |derivWithin u (Icc 0 1) t| ≤ prob.hermiteDerivNorm 1 + greenL1Bound 1 * M
    simpa only [Fin.val_one, iteratedDerivWithin_one] using hbd 1 t ht
  · change |derivWithin u (Icc 0 1) (prob.φ 1 t)| ≤ prob.hermiteDerivNorm 1 + greenL1Bound 1 * M
    simpa only [Fin.val_one, iteratedDerivWithin_one] using hbd 1 (prob.φ 1 t) (hφ_mem 1 t ht)
  · change |iteratedDerivWithin 2 u (Icc 0 1) t| ≤ prob.hermiteDerivNorm 2 + greenL1Bound 2 * M
    exact hbd 2 t ht
  · change |iteratedDerivWithin 2 u (Icc 0 1) (prob.φ 2 t)| ≤
      prob.hermiteDerivNorm 2 + greenL1Bound 2 * M
    exact hbd 2 (prob.φ 2 t) (hφ_mem 2 t ht)
  · change |iteratedDerivWithin 3 u (Icc 0 1) t| ≤ prob.hermiteDerivNorm 3 + greenL1Bound 3 * M
    exact hbd 3 t ht
  · change |iteratedDerivWithin 3 u (Icc 0 1) (prob.φ 3 t)| ≤
      prob.hermiteDerivNorm 3 + greenL1Bound 3 * M
    exact hbd 3 (prob.φ 3 t) (hφ_mem 3 t ht)

/-- Equivalence between `BVPProblem.IsSolution` and the interior ordinary-derivative equation
`iteratedDeriv 4 u t = f(t, U(t))` on `(0, 1)` when `f` is continuous on `prob.domainD M` and
`u` satisfies the a priori derivative bound for `M`. -/
theorem isSolution_iff_iteratedDeriv_of_domainD (prob : BVPProblem) {M : ℝ} {u : ℝ → ℝ}
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hu_bd : prob.SatisfiesAPrioriBound M u) :
    prob.IsSolution u ↔
      ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = prob.a ∧ u 1 = prob.b ∧
        derivWithin u (Icc 0 1) 0 = prob.c ∧ derivWithin u (Icc 0 1) 1 = prob.d ∧
        ∀ t ∈ Ioo 0 1, iteratedDeriv 4 u t = prob.f t (prob.evalState u t) := by
  have hcont_of : ContDiffOn ℝ 4 u (Icc 0 1) →
      ContinuousOn (fun t ↦ prob.f t (prob.evalState u t)) (Icc 0 1) := fun hu ↦ by
    have heval := prob.continuousOn_evalState hu hφ hφ_mem
    exact hf_cont.comp (continuousOn_id.prodMk heval) fun t ht ↦
      prob.evalState_mem_domainD_of_satisfiesAPrioriBound hu_bd hφ_mem ht
  constructor
  · intro hsol
    have hu := (prob.isSolution_iff u).mp hsol |>.1
    exact (prob.isSolution_iff_iteratedDeriv (hcont_of hu)).mp hsol
  · intro h
    exact (prob.isSolution_iff_iteratedDeriv (hcont_of h.1)).mpr h

end BVPProblem

end BoundsAndDomain

/-! ### 3. Operator $A$ and Fixed-Point Reduction -/

section OperatorAndProp1

namespace BVPProblem

/-- State vector induced by `ψ` via the Green integral representation `u = g + G₀ ψ` and its
derivatives `g^(m) + G_m ψ`. -/
@[expose] noncomputable def inducedState (prob : BVPProblem) (ψ : ℝ → ℝ) (t : ℝ) : Fin 8 → ℝ
  | 0 => prob.hermitePoly t + ODE.clampedBeamOp0 ψ t
  | 1 => prob.hermitePoly (prob.φ 0 t) + ODE.clampedBeamOp0 ψ (prob.φ 0 t)
  | 2 => deriv prob.hermitePoly t + ODE.clampedBeamOp1 ψ t
  | 3 => deriv prob.hermitePoly (prob.φ 1 t) + ODE.clampedBeamOp1 ψ (prob.φ 1 t)
  | 4 => iteratedDeriv 2 prob.hermitePoly t + ODE.clampedBeamOp2 ψ t
  | 5 => iteratedDeriv 2 prob.hermitePoly (prob.φ 2 t) + ODE.clampedBeamOp2 ψ (prob.φ 2 t)
  | 6 => iteratedDeriv 3 prob.hermitePoly t + ODE.clampedBeamOp3 ψ t
  | 7 => iteratedDeriv 3 prob.hermitePoly (prob.φ 3 t) + ODE.clampedBeamOp3 ψ (prob.φ 3 t)

@[simp] theorem inducedState_zero (prob : BVPProblem) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.inducedState ψ t 0 = prob.hermitePoly t + ODE.clampedBeamOp0 ψ t := rfl

@[simp] theorem inducedState_one (prob : BVPProblem) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.inducedState ψ t 1 =
      prob.hermitePoly (prob.φ 0 t) + ODE.clampedBeamOp0 ψ (prob.φ 0 t) := rfl

@[simp] theorem inducedState_two (prob : BVPProblem) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.inducedState ψ t 2 = deriv prob.hermitePoly t + ODE.clampedBeamOp1 ψ t := rfl

@[simp] theorem inducedState_three (prob : BVPProblem) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.inducedState ψ t 3 =
      deriv prob.hermitePoly (prob.φ 1 t) + ODE.clampedBeamOp1 ψ (prob.φ 1 t) := rfl

@[simp] theorem inducedState_four (prob : BVPProblem) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.inducedState ψ t 4 = iteratedDeriv 2 prob.hermitePoly t + ODE.clampedBeamOp2 ψ t := rfl

@[simp] theorem inducedState_five (prob : BVPProblem) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.inducedState ψ t 5 =
      iteratedDeriv 2 prob.hermitePoly (prob.φ 2 t) + ODE.clampedBeamOp2 ψ (prob.φ 2 t) := rfl

@[simp] theorem inducedState_six (prob : BVPProblem) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.inducedState ψ t 6 = iteratedDeriv 3 prob.hermitePoly t + ODE.clampedBeamOp3 ψ t := rfl

@[simp] theorem inducedState_seven (prob : BVPProblem) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.inducedState ψ t 7 =
      iteratedDeriv 3 prob.hermitePoly (prob.φ 3 t) + ODE.clampedBeamOp3 ψ (prob.φ 3 t) := rfl

/-- Congruence of `BVPProblem.inducedState` when `ψ₁ = ψ₂` on `[0, 1]`. -/
theorem inducedState_congr_Icc (prob : BVPProblem) {ψ₁ ψ₂ : ℝ → ℝ}
    (hEq : EqOn ψ₁ ψ₂ (Icc 0 1)) (t : ℝ) :
    prob.inducedState ψ₁ t = prob.inducedState ψ₂ t := by
  ext i
  fin_cases i
  · simp [ODE.clampedBeamOp0_congr_Icc hEq]
  · simp [ODE.clampedBeamOp0_congr_Icc hEq]
  · simp [ODE.clampedBeamOp1_congr_Icc hEq]
  · simp [ODE.clampedBeamOp1_congr_Icc hEq]
  · simp [ODE.clampedBeamOp2_congr_Icc hEq]
  · simp [ODE.clampedBeamOp2_congr_Icc hEq]
  · simp [ODE.clampedBeamOp3_congr_Icc hEq]
  · simp [ODE.clampedBeamOp3_congr_Icc hEq]

/-- Nonlinear integral fixed-point operator `(A ψ)(t) = f(t, inducedState ψ t)`. -/
@[expose] noncomputable def opA (prob : BVPProblem) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  prob.f t (prob.inducedState ψ t)

/-- Definitional formula for `BVPProblem.opA`. -/
theorem opA_def (prob : BVPProblem) (ψ : ℝ → ℝ) :
    prob.opA ψ = fun t ↦ prob.f t (prob.inducedState ψ t) := rfl

/-- Pointwise formula for `BVPProblem.opA`. -/
theorem opA_apply (prob : BVPProblem) (ψ : ℝ → ℝ) (t : ℝ) :
    prob.opA ψ t = prob.f t (prob.inducedState ψ t) := rfl

/-- Congruence of `BVPProblem.opA` when `ψ₁ = ψ₂` on `[0, 1]`. -/
theorem opA_congr_Icc (prob : BVPProblem) {ψ₁ ψ₂ : ℝ → ℝ} (hEq : EqOn ψ₁ ψ₂ (Icc 0 1)) :
    prob.opA ψ₁ = prob.opA ψ₂ := by
  funext t
  simp only [opA_apply, prob.inducedState_congr_Icc hEq t]

/-- If `ψ` is continuous on `[0, 1]` and bounded by `M` on `[0, 1]`, and each `φ m` maps `[0, 1]`
into `[0, 1]`, then `(t, prob.inducedState ψ t) ∈ prob.domainD M` for all `t ∈ [0, 1]`. -/
theorem inducedState_mem_domainD (prob : BVPProblem) {M : ℝ} {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Icc 0 1)) (hψ_bd : ∀ s ∈ Icc 0 1, |ψ s| ≤ M)
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (t, prob.inducedState ψ t) ∈ prob.domainD M := by
  refine ⟨ht, fun i ↦ ?_⟩
  have hbnd : ∀ (m : Fin 4) {s : ℝ} (hs : s ∈ Icc 0 1) (op : ℝ → ℝ),
      |op s| ≤ greenL1Bound m * M →
      |iteratedDeriv m.1 prob.hermitePoly s + op s| ≤
        prob.hermiteDerivNorm m + greenL1Bound m * M :=
    fun (m : Fin 4) {s : ℝ} (hs : s ∈ Icc 0 1) (op : ℝ → ℝ) hop ↦
      (abs_add_le _ _).trans (add_le_add
        (prob.abs_iteratedDeriv_hermitePoly_le_hermiteDerivNorm m hs) hop)
  fin_cases i
  · exact hbnd 0 ht _ (ODE.abs_clampedBeamOp0_le hψ_cont hψ_bd ht)
  · exact hbnd 0 (hφ_mem 0 t ht) _ (ODE.abs_clampedBeamOp0_le hψ_cont hψ_bd (hφ_mem 0 t ht))
  · change |deriv prob.hermitePoly t + ODE.clampedBeamOp1 ψ t| ≤
      prob.hermiteDerivNorm 1 + greenL1Bound 1 * M
    simpa only [Fin.val_one, iteratedDeriv_one] using
      hbnd 1 ht _ (ODE.abs_clampedBeamOp1_le hψ_cont hψ_bd ht)
  · change |deriv prob.hermitePoly (prob.φ 1 t) + ODE.clampedBeamOp1 ψ (prob.φ 1 t)| ≤
      prob.hermiteDerivNorm 1 + greenL1Bound 1 * M
    simpa only [Fin.val_one, iteratedDeriv_one] using
      hbnd 1 (hφ_mem 1 t ht) _ (ODE.abs_clampedBeamOp1_le hψ_cont hψ_bd (hφ_mem 1 t ht))
  · exact hbnd 2 ht _ (ODE.abs_clampedBeamOp2_le hψ_cont hψ_bd ht)
  · exact hbnd 2 (hφ_mem 2 t ht) _ (ODE.abs_clampedBeamOp2_le hψ_cont hψ_bd (hφ_mem 2 t ht))
  · exact hbnd 3 ht _ (ODE.abs_clampedBeamOp3_le hψ_cont hψ_bd ht)
  · exact hbnd 3 (hφ_mem 3 t ht) _ (ODE.abs_clampedBeamOp3_le hψ_cont hψ_bd (hφ_mem 3 t ht))

/-- Continuity on `[0, 1]` of `prob.inducedState ψ` when `ψ` and each `φ m` are continuous on
`[0, 1]` and each `φ m` maps `[0, 1]` into `[0, 1]`. -/
theorem continuousOn_inducedState (prob : BVPProblem) {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Icc 0 1)) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1) :
    ContinuousOn (prob.inducedState ψ) (Icc 0 1) := by
  have hg (m : ℕ) : Continuous (iteratedDeriv m prob.hermitePoly) :=
    ContDiff.continuous_iteratedDeriv' m (prob.contDiff_hermitePoly m)
  have hg0 : ContinuousOn prob.hermitePoly (Icc 0 1) := (hg 0).continuousOn
  have hg1 : ContinuousOn (deriv prob.hermitePoly) (Icc 0 1) := by
    simpa only [iteratedDeriv_one] using (hg 1).continuousOn
  have hg2 : ContinuousOn (iteratedDeriv 2 prob.hermitePoly) (Icc 0 1) := (hg 2).continuousOn
  have hg3 : ContinuousOn (iteratedDeriv 3 prob.hermitePoly) (Icc 0 1) := (hg 3).continuousOn
  have ho0 := hg0.add (ODE.continuousOn_clampedBeamOp0 hψ_cont)
  have ho1 := hg1.add (ODE.continuousOn_clampedBeamOp1 hψ_cont)
  have ho2 := hg2.add (ODE.continuousOn_clampedBeamOp2 hψ_cont)
  have ho3 := hg3.add (ODE.continuousOn_clampedBeamOp3 hψ_cont)
  refine continuousOn_pi.2 fun i ↦ ?_
  fin_cases i
  · exact ho0
  · exact ho0.comp (hφ 0) fun t ht ↦ hφ_mem 0 t ht
  · exact ho1
  · exact ho1.comp (hφ 1) fun t ht ↦ hφ_mem 1 t ht
  · exact ho2
  · exact ho2.comp (hφ 2) fun t ht ↦ hφ_mem 2 t ht
  · exact ho3
  · exact ho3.comp (hφ 3) fun t ht ↦ hφ_mem 3 t ht

/-- Continuity on `[0, 1]` of `prob.opA ψ` for `ψ` continuous and bounded by `M` on `[0, 1]`. -/
theorem continuousOn_opA (prob : BVPProblem) {M : ℝ} {ψ : ℝ → ℝ}
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hψ_cont : ContinuousOn ψ (Icc 0 1)) (hψ_bd : ∀ s ∈ Icc 0 1, |ψ s| ≤ M) :
    ContinuousOn (prob.opA ψ) (Icc 0 1) := by
  refine hf_cont.comp (continuousOn_id.prodMk (prob.continuousOn_inducedState hψ_cont hφ hφ_mem))
    fun t ht ↦ prob.inducedState_mem_domainD hψ_cont hψ_bd hφ_mem ht

/-- Pointwise bound `|prob.opA ψ t| ≤ M` on `[0, 1]` when `ψ` is continuous and bounded by `M` on
`[0, 1]`. -/
theorem abs_opA_le (prob : BVPProblem) {M : ℝ} {ψ : ℝ → ℝ}
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hψ_cont : ContinuousOn ψ (Icc 0 1)) (hψ_bd : ∀ s ∈ Icc 0 1, |ψ s| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 1) : |prob.opA ψ t| ≤ M :=
  hf_bd _ (prob.inducedState_mem_domainD hψ_cont hψ_bd hφ_mem ht)

/-- For any solution `u` of the linear BVP `u⁽⁴⁾ = ψ` with boundary data `(a, b, c, d)`,
`prob.evalState u t` coincides with `prob.inducedState ψ t` on `[0, 1]`. -/
theorem evalState_eq_inducedState_of_isClampedBeamBVPSol (prob : BVPProblem) {ψ u : ℝ → ℝ}
    (hsol : ODE.IsClampedBeamBVPSol prob.a prob.b prob.c prob.d ψ u)
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    prob.evalState u t = prob.inducedState ψ t := by
  obtain ⟨hu_cd, hu0, hu1, hud0, hud1, hu4⟩ := id hsol
  have h0 : ∀ s ∈ Icc 0 1, u s = prob.hermitePoly s + ODE.clampedBeamOp0 ψ s := fun s hs ↦ by
    have h := ODE.eqOn_clampedBeamOp0_of_contDiffOn hu_cd hs
    dsimp only at h
    rw [hu0, hu1, hud0, hud1, ODE.clampedBeamOp0_congr_Icc hu4 s] at h
    exact h
  have h1 : ∀ s ∈ Icc 0 1,
      derivWithin u (Icc 0 1) s = deriv prob.hermitePoly s + ODE.clampedBeamOp1 ψ s :=
    fun s hs ↦ by
      have h := ODE.eqOn_deriv_of_isClampedBeamBVPSol hsol hs
      dsimp only at h
      rwa [ODE.derivWithin_clampedBeamBoundaryPoly _ _ _ _ hs,
        ← ODE.deriv_clampedBeamBoundaryPoly] at h
  have h2 : ∀ s ∈ Icc 0 1, iteratedDerivWithin 2 u (Icc 0 1) s =
      iteratedDeriv 2 prob.hermitePoly s + ODE.clampedBeamOp2 ψ s := fun s hs ↦ by
    have h := ODE.eqOn_iteratedDerivWithin_two_of_isClampedBeamBVPSol hsol hs
    dsimp only at h
    rwa [ODE.iteratedDerivWithin_two_clampedBeamBoundaryPoly _ _ _ _ hs,
      ← ODE.iteratedDeriv_two_clampedBeamBoundaryPoly] at h
  have h3 : ∀ s ∈ Icc 0 1, iteratedDerivWithin 3 u (Icc 0 1) s =
      iteratedDeriv 3 prob.hermitePoly s + ODE.clampedBeamOp3 ψ s := fun s hs ↦ by
    have h := ODE.eqOn_iteratedDerivWithin_three_of_isClampedBeamBVPSol hsol hs
    dsimp only at h
    rwa [ODE.iteratedDerivWithin_three_clampedBeamBoundaryPoly _ _ _ _ hs,
      ← ODE.iteratedDeriv_three_clampedBeamBoundaryPoly] at h
  ext i
  fin_cases i
  · exact h0 t ht
  · exact h0 (prob.φ 0 t) (hφ_mem 0 t ht)
  · exact h1 t ht
  · exact h1 (prob.φ 1 t) (hφ_mem 1 t ht)
  · exact h2 t ht
  · exact h2 (prob.φ 2 t) (hφ_mem 2 t ht)
  · exact h3 t ht
  · exact h3 (prob.φ 3 t) (hφ_mem 3 t ht)

/-- For any solution `u` of the linear BVP `u⁽⁴⁾ = ψ` with boundary data `(a, b, c, d)`,
`(prob.opA ψ)(t)` coincides with `f(t, prob.evalState u t)` on `[0, 1]`. -/
theorem opA_eq_f_evalState_of_isClampedBeamBVPSol (prob : BVPProblem) {ψ u : ℝ → ℝ}
    (hsol : ODE.IsClampedBeamBVPSol prob.a prob.b prob.c prob.d ψ u)
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    prob.opA ψ t = prob.f t (prob.evalState u t) := by
  rw [opA_apply, prob.evalState_eq_inducedState_of_isClampedBeamBVPSol hsol hφ_mem ht]

/-- For continuous `ψ` on `[0, 1]`, the state of `hermitePoly + clampedBeamOp0 ψ` equals
`prob.inducedState ψ` on `[0, 1]`. -/
theorem evalState_hermitePoly_add_op0_eq (prob : BVPProblem) {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    prob.evalState (fun s ↦ prob.hermitePoly s + ODE.clampedBeamOp0 ψ s) t =
      prob.inducedState ψ t :=
  prob.evalState_eq_inducedState_of_isClampedBeamBVPSol
    (ODE.isClampedBeamBVPSol_hermite_add_op prob.a prob.b prob.c prob.d hψ_cont) hφ_mem ht

/-- Fixed-point to solution implication: if `ψ` is continuous on `[0, 1]` and satisfies
`prob.opA ψ = ψ` on `[0, 1]`, then `hermitePoly + clampedBeamOp0 ψ` solves the nonlinear BVP. -/
theorem prop1_of_fixedPt (prob : BVPProblem) {ψ : ℝ → ℝ}
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hψ_cont : ContinuousOn ψ (Icc 0 1)) (hfix : EqOn (prob.opA ψ) ψ (Icc 0 1)) :
    prob.IsSolution (fun t ↦ prob.hermitePoly t + ODE.clampedBeamOp0 ψ t) := by
  have hsol : ODE.IsClampedBeamBVPSol prob.a prob.b prob.c prob.d ψ
      (fun t ↦ prob.hermitePoly t + ODE.clampedBeamOp0 ψ t) := by
    simpa only [← prob.hermitePoly_apply] using
      ODE.isClampedBeamBVPSol_hermite_add_op prob.a prob.b prob.c prob.d hψ_cont
  rw [prob.isSolution_iff]
  refine ⟨hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1, hsol.2.2.2.2.1, fun t ht ↦ ?_⟩
  dsimp only
  rw [hsol.2.2.2.2.2 ht, ← hfix ht, opA_apply,
    prob.evalState_hermitePoly_add_op0_eq hψ_cont hφ_mem ht]

/-- Solution to fixed-point implication: if `u` solves the nonlinear BVP, then
`ψ(t) := f(t, evalState u t)` is continuous on `[0, 1]` and satisfies `prob.opA ψ = ψ` on `[0, 1]`.
-/
theorem prop1_to_fixedPt (prob : BVPProblem) {u : ℝ → ℝ}
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1) (hu : prob.IsSolution u) :
    let ψ : ℝ → ℝ := fun t ↦ prob.f t (prob.evalState u t)
    ContinuousOn ψ (Icc 0 1) ∧ EqOn (prob.opA ψ) ψ (Icc 0 1) := by
  intro ψ
  have hsol : ODE.IsClampedBeamBVPSol prob.a prob.b prob.c prob.d ψ u := hu
  have hcont : ContinuousOn ψ (Icc 0 1) :=
    (hsol.1.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)).congr
      fun t ht ↦ (hsol.2.2.2.2.2 ht).symm
  refine ⟨hcont, fun t ht ↦ ?_⟩
  rw [opA_apply, ← prob.evalState_eq_inducedState_of_isClampedBeamBVPSol hsol hφ_mem ht]

/-- Complete equivalence between continuous fixed points of `prob.opA` on `[0, 1]` and solutions
of the nonlinear BVP with fourth derivative `ψ` on `[0, 1]`. -/
theorem prop1_iff (prob : BVPProblem)
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1) (ψ : ℝ → ℝ) :
    ContinuousOn ψ (Icc 0 1) ∧ EqOn (prob.opA ψ) ψ (Icc 0 1) ↔
      ∃ u : ℝ → ℝ, prob.IsSolution u ∧ EqOn (iteratedDerivWithin 4 u (Icc 0 1)) ψ (Icc 0 1) := by
  constructor
  · rintro ⟨hψ_cont, hfix⟩
    refine ⟨fun t ↦ prob.hermitePoly t + ODE.clampedBeamOp0 ψ t,
      prob.prop1_of_fixedPt hφ_mem hψ_cont hfix, ?_⟩
    have hsol := ODE.isClampedBeamBVPSol_hermite_add_op prob.a prob.b prob.c prob.d hψ_cont
    simpa only [← prob.hermitePoly_apply] using hsol.2.2.2.2.2
  · rintro ⟨u, hu_sol, hu4_ψ⟩
    have hu_cd := hu_sol.1
    have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
      (hu_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)).congr
        fun t ht ↦ (hu4_ψ ht).symm
    have hsol_ψ : ODE.IsClampedBeamBVPSol prob.a prob.b prob.c prob.d ψ u :=
      ⟨hu_sol.1, hu_sol.2.1, hu_sol.2.2.1, hu_sol.2.2.2.1, hu_sol.2.2.2.2.1, hu4_ψ⟩
    refine ⟨hψ_cont, fun t ht ↦ ?_⟩
    calc prob.opA ψ t
        = prob.f t (prob.evalState u t) := by
          rw [opA_apply, ← prob.evalState_eq_inducedState_of_isClampedBeamBVPSol hsol_ψ hφ_mem ht]
      _ = iteratedDerivWithin 4 u (Icc 0 1) t := (hu_sol.2.2.2.2.2 ht).symm
      _ = ψ t := hu4_ψ ht

end BVPProblem

end OperatorAndProp1

/-! ### 4. Contraction Estimate and Banach Fixed-Point Existence (Theorem 1) -/

section BanachExistence

/-- Contraction factor `q = (L₀ + L₁)M₀ + (L₂ + L₃)M₁ + (L₄ + L₅)M₂ + (L₆ + L₇)M₃`. -/
@[expose] noncomputable def contractionConst (L : Fin 8 → ℝ) : ℝ :=
  (L 0 + L 1) * greenL1Bound 0 + (L 2 + L 3) * greenL1Bound 1 +
    (L 4 + L 5) * greenL1Bound 2 + (L 6 + L 7) * greenL1Bound 3

/-- Definitional formula for `contractionConst`. -/
theorem contractionConst_def (L : Fin 8 → ℝ) :
    contractionConst L =
      (L 0 + L 1) * greenL1Bound 0 + (L 2 + L 3) * greenL1Bound 1 +
        (L 4 + L 5) * greenL1Bound 2 + (L 6 + L 7) * greenL1Bound 3 := rfl

/-- Nonnegativity of `contractionConst L` whenever all `L i ≥ 0`. -/
theorem contractionConst_nonneg (L : Fin 8 → ℝ) (hL_nn : ∀ i, 0 ≤ L i) :
    0 ≤ contractionConst L :=
  add_nonneg
    (add_nonneg
      (add_nonneg (mul_nonneg (add_nonneg (hL_nn 0) (hL_nn 1)) (greenL1Bound_nonneg 0))
        (mul_nonneg (add_nonneg (hL_nn 2) (hL_nn 3)) (greenL1Bound_nonneg 1)))
      (mul_nonneg (add_nonneg (hL_nn 4) (hL_nn 5)) (greenL1Bound_nonneg 2)))
    (mul_nonneg (add_nonneg (hL_nn 6) (hL_nn 7)) (greenL1Bound_nonneg 3))

namespace BVPProblem

/-- Lipschitz estimate for `prob.opA` on `[0, 1]` with factor `contractionConst L`. -/
theorem abs_opA_sub_le (prob : BVPProblem) {M D : ℝ} {L : Fin 8 → ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hψ₁_cont : ContinuousOn ψ₁ (Icc 0 1)) (hψ₂_cont : ContinuousOn ψ₂ (Icc 0 1))
    (hψ₁_bd : ∀ s ∈ Icc 0 1, |ψ₁ s| ≤ M) (hψ₂_bd : ∀ s ∈ Icc 0 1, |ψ₂ s| ≤ M)
    (hD : ∀ s ∈ Icc 0 1, |ψ₁ s - ψ₂ s| ≤ D) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |prob.opA ψ₁ t - prob.opA ψ₂ t| ≤ contractionConst L * D := by
  have h1 := prob.inducedState_mem_domainD hψ₁_cont hψ₁_bd hφ_mem ht
  have h2 := prob.inducedState_mem_domainD hψ₂_cont hψ₂_bd hφ_mem ht
  have h0_le : |ODE.clampedBeamOp0 ψ₁ t - ODE.clampedBeamOp0 ψ₂ t| ≤ greenL1Bound 0 * D :=
    ODE.abs_clampedBeamOp0_sub_le hψ₁_cont hψ₂_cont hD ht
  have h0_del : |ODE.clampedBeamOp0 ψ₁ (prob.φ 0 t) - ODE.clampedBeamOp0 ψ₂ (prob.φ 0 t)| ≤
      greenL1Bound 0 * D :=
    ODE.abs_clampedBeamOp0_sub_le hψ₁_cont hψ₂_cont hD (hφ_mem 0 t ht)
  have h1_le : |ODE.clampedBeamOp1 ψ₁ t - ODE.clampedBeamOp1 ψ₂ t| ≤ greenL1Bound 1 * D :=
    ODE.abs_clampedBeamOp1_sub_le hψ₁_cont hψ₂_cont hD ht
  have h1_del : |ODE.clampedBeamOp1 ψ₁ (prob.φ 1 t) - ODE.clampedBeamOp1 ψ₂ (prob.φ 1 t)| ≤
      greenL1Bound 1 * D :=
    ODE.abs_clampedBeamOp1_sub_le hψ₁_cont hψ₂_cont hD (hφ_mem 1 t ht)
  have h2_le : |ODE.clampedBeamOp2 ψ₁ t - ODE.clampedBeamOp2 ψ₂ t| ≤ greenL1Bound 2 * D :=
    ODE.abs_clampedBeamOp2_sub_le hψ₁_cont hψ₂_cont hD ht
  have h2_del : |ODE.clampedBeamOp2 ψ₁ (prob.φ 2 t) - ODE.clampedBeamOp2 ψ₂ (prob.φ 2 t)| ≤
      greenL1Bound 2 * D :=
    ODE.abs_clampedBeamOp2_sub_le hψ₁_cont hψ₂_cont hD (hφ_mem 2 t ht)
  have h3_le : |ODE.clampedBeamOp3 ψ₁ t - ODE.clampedBeamOp3 ψ₂ t| ≤ greenL1Bound 3 * D :=
    ODE.abs_clampedBeamOp3_sub_le hψ₁_cont hψ₂_cont hD ht
  have h3_del : |ODE.clampedBeamOp3 ψ₁ (prob.φ 3 t) - ODE.clampedBeamOp3 ψ₂ (prob.φ 3 t)| ≤
      greenL1Bound 3 * D :=
    ODE.abs_clampedBeamOp3_sub_le hψ₁_cont hψ₂_cont hD (hφ_mem 3 t ht)
  have hlip := hf_lip t (prob.inducedState ψ₁ t) (prob.inducedState ψ₂ t) h1 h2
  rw [Fin.sum_univ_eight] at hlip
  simp only [Fin.isValue, inducedState_zero, inducedState_one, inducedState_two,
    inducedState_three, inducedState_four, inducedState_five, inducedState_six,
    inducedState_seven, add_sub_add_left_eq_sub] at hlip
  have hsum :
      L 0 * |ODE.clampedBeamOp0 ψ₁ t - ODE.clampedBeamOp0 ψ₂ t| +
        L 1 * |ODE.clampedBeamOp0 ψ₁ (prob.φ 0 t) - ODE.clampedBeamOp0 ψ₂ (prob.φ 0 t)| +
        L 2 * |ODE.clampedBeamOp1 ψ₁ t - ODE.clampedBeamOp1 ψ₂ t| +
        L 3 * |ODE.clampedBeamOp1 ψ₁ (prob.φ 1 t) - ODE.clampedBeamOp1 ψ₂ (prob.φ 1 t)| +
        L 4 * |ODE.clampedBeamOp2 ψ₁ t - ODE.clampedBeamOp2 ψ₂ t| +
        L 5 * |ODE.clampedBeamOp2 ψ₁ (prob.φ 2 t) - ODE.clampedBeamOp2 ψ₂ (prob.φ 2 t)| +
        L 6 * |ODE.clampedBeamOp3 ψ₁ t - ODE.clampedBeamOp3 ψ₂ t| +
        L 7 * |ODE.clampedBeamOp3 ψ₁ (prob.φ 3 t) - ODE.clampedBeamOp3 ψ₂ (prob.φ 3 t)| ≤
      contractionConst L * D := by
    have hmul0 := mul_le_mul_of_nonneg_left h0_le (hL_nn 0)
    have hmul1 := mul_le_mul_of_nonneg_left h0_del (hL_nn 1)
    have hmul2 := mul_le_mul_of_nonneg_left h1_le (hL_nn 2)
    have hmul3 := mul_le_mul_of_nonneg_left h1_del (hL_nn 3)
    have hmul4 := mul_le_mul_of_nonneg_left h2_le (hL_nn 4)
    have hmul5 := mul_le_mul_of_nonneg_left h2_del (hL_nn 5)
    have hmul6 := mul_le_mul_of_nonneg_left h3_le (hL_nn 6)
    have hmul7 := mul_le_mul_of_nonneg_left h3_del (hL_nn 7)
    rw [contractionConst_def]
    linarith
  exact hlip.trans hsum

private lemma iccExtend_continuousOn (ψ : C(Icc (0 : ℝ) 1, ℝ)) :
    ContinuousOn (Set.IccExtend zero_le_one ψ) (Icc 0 1) :=
  ψ.continuous.Icc_extend'.continuousOn

private lemma iccExtend_abs_le_norm (ψ : C(Icc (0 : ℝ) 1, ℝ)) {M : ℝ} (hψ : ‖ψ‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 1) : |Set.IccExtend zero_le_one ψ t| ≤ M := by
  rw [Set.IccExtend_of_mem zero_le_one ψ ht]
  exact (ψ.norm_coe_le_norm ⟨t, ht⟩).trans hψ

private noncomputable def opABallMap (prob : BVPProblem) {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M) :
    Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M →
      Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M :=
  fun ψ ↦
    let hψ_bd : ‖ψ.1‖ ≤ M := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using ψ.2
    let hcont := prob.continuousOn_opA hφ hφ_mem hf_cont (iccExtend_continuousOn ψ.1)
      fun _ hs ↦ iccExtend_abs_le_norm ψ.1 hψ_bd hs
    let F : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨(Icc (0 : ℝ) 1).domRestrict (prob.opA (Set.IccExtend zero_le_one ψ.1)), hcont.domRestrict⟩
    ⟨F, Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact (ContinuousMap.norm_le F hM).2 fun x ↦
        prob.abs_opA_le hφ_mem hf_bd (iccExtend_continuousOn ψ.1)
          (fun _ hs ↦ iccExtend_abs_le_norm ψ.1 hψ_bd hs) x.2)⟩

private lemma opABallMap_contractingWith (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) :
    ContractingWith ⟨contractionConst L, contractionConst_nonneg L hL_nn⟩
      (opABallMap prob hM hφ hφ_mem hf_cont hf_bd) := by
  refine And.intro (by exact_mod_cast hq) ?_
  refine LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_
  have h1_bd : ‖ψ₁.1‖ ≤ M := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using ψ₁.2
  have h2_bd : ‖ψ₂.1‖ ≤ M := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using ψ₂.2
  change dist (opABallMap prob hM hφ hφ_mem hf_cont hf_bd ψ₁).1
      (opABallMap prob hM hφ hφ_mem hf_cont hf_bd ψ₂).1 ≤
    contractionConst L * dist ψ₁.1 ψ₂.1
  rw [ContinuousMap.dist_le (mul_nonneg (contractionConst_nonneg L hL_nn) dist_nonneg)]
  intro x
  refine prob.abs_opA_sub_le hφ_mem hL_nn hf_lip
    (iccExtend_continuousOn ψ₁.1) (iccExtend_continuousOn ψ₂.1)
    (fun _ hs ↦ iccExtend_abs_le_norm ψ₁.1 h1_bd hs)
    (fun _ hs ↦ iccExtend_abs_le_norm ψ₂.1 h2_bd hs)
    (fun s hs ↦ ?_) x.2
  rw [Set.IccExtend_of_mem zero_le_one ψ₁.1 hs, Set.IccExtend_of_mem zero_le_one ψ₂.1 hs]
  simpa only [Real.dist_eq] using
    ContinuousMap.dist_apply_le_dist (f := ψ₁.1) (g := ψ₂.1) ⟨s, hs⟩

private lemma opABallMap_isFixedPt_iff (prob : BVPProblem) {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (ψ : Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :
    Function.IsFixedPt (opABallMap prob hM hφ hφ_mem hf_cont hf_bd) ψ ↔
      EqOn (prob.opA (Set.IccExtend zero_le_one ψ.1))
        (Set.IccExtend zero_le_one ψ.1) (Icc 0 1) := by
  constructor
  · intro hfix t ht
    have hval :=
      congrArg (fun z : Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M ↦ z.1 ⟨t, ht⟩) hfix
    change prob.opA (Set.IccExtend zero_le_one ψ.1) t = ψ.1 ⟨t, ht⟩ at hval
    rwa [Set.IccExtend_of_mem zero_le_one ψ.1 ht]
  · intro hEq
    ext ⟨t, ht⟩
    change prob.opA (Set.IccExtend zero_le_one ψ.1) t = ψ.1 ⟨t, ht⟩
    rw [hEq ht, Set.IccExtend_of_mem zero_le_one ψ.1 ht]

/-- Existence and uniqueness of the fixed point of `prob.opA` in the closed ball
`B[0, M] ⊆ C([0, 1], ℝ)` under the contraction hypotheses. -/
theorem thm1_existsUnique_fixedPt (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) :
    ∃! ψ : C(Icc (0 : ℝ) 1, ℝ),
      ψ ∈ Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M ∧
        EqOn (prob.opA (Set.IccExtend zero_le_one ψ))
          (Set.IccExtend zero_le_one ψ) (Icc 0 1) := by
  have : CompleteSpace (Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :=
    Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty (Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :=
    ⟨⟨0, Metric.mem_closedBall_self hM⟩⟩
  have hcw := opABallMap_contractingWith prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
  let T := opABallMap prob hM hφ hφ_mem hf_cont hf_bd
  let y := hcw.fixedPoint T
  have hy_fix : EqOn (prob.opA (Set.IccExtend zero_le_one y.1))
      (Set.IccExtend zero_le_one y.1) (Icc 0 1) :=
    (opABallMap_isFixedPt_iff prob hM hφ hφ_mem hf_cont hf_bd y).mp hcw.fixedPoint_isFixedPt
  refine ⟨y.1, ⟨y.2, hy_fix⟩, fun ψ' ⟨hψ'_ball, hψ'_fix⟩ ↦ ?_⟩
  have hsub : (⟨ψ', hψ'_ball⟩ : Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) = y :=
    hcw.fixedPoint_unique
      ((opABallMap_isFixedPt_iff prob hM hφ hφ_mem hf_cont hf_bd ⟨ψ', hψ'_ball⟩).mpr hψ'_fix)
  exact congrArg Subtype.val hsub

/-- Unique fixed point `ψ ∈ B[0, M]` of `prob.opA`, extended continuously to `ℝ` via `Set.projIcc`.
-/
noncomputable def fixedPtPsi (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) : ℝ → ℝ :=
  Set.IccExtend zero_le_one
    ⇑(Classical.choose
      (prob.thm1_existsUnique_fixedPt hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq).exists)

/-- Continuity of `BVPProblem.fixedPtPsi` on `[0, 1]`. -/
theorem fixedPtPsi_continuousOn (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) :
    ContinuousOn (prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) :=
  iccExtend_continuousOn _

/-- Pointwise bound `|fixedPtPsi t| ≤ M` on `[0, 1]`. -/
theorem fixedPtPsi_abs_le (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq t| ≤ M := by
  have hspec :=
    (Classical.choose_spec
      (prob.thm1_existsUnique_fixedPt hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq).exists).1
  rw [Metric.mem_closedBall, dist_zero_right] at hspec
  exact iccExtend_abs_le_norm _ hspec ht

/-- Fixed-point property `prob.opA fixedPtPsi = fixedPtPsi` on `[0, 1]`. -/
theorem fixedPtPsi_fixedPt (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) :
    EqOn (prob.opA (prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq))
      (prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) :=
  (Classical.choose_spec
    (prob.thm1_existsUnique_fixedPt hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq).exists).2

/-- Uniqueness of `BVPProblem.fixedPtPsi` among continuous fixed points of `prob.opA` bounded by
`M` on `[0, 1]`. -/
theorem fixedPtPsi_unique (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Icc 0 1))
    (hψ_bd : ∀ t ∈ Icc 0 1, |ψ t| ≤ M) (hψ_fix : EqOn (prob.opA ψ) ψ (Icc 0 1)) :
    EqOn ψ (prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) := by
  let ψ_cm : C(Icc (0 : ℝ) 1, ℝ) := ⟨(Icc (0 : ℝ) 1).domRestrict ψ, hψ_cont.domRestrict⟩
  have hψ_ball : ψ_cm ∈ Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ContinuousMap.norm_le ψ_cm hM).2 fun x ↦ hψ_bd x.1 x.2
  have hEq_ext : EqOn (Set.IccExtend zero_le_one ψ_cm) ψ (Icc 0 1) := fun t ht ↦ by
    rw [Set.IccExtend_of_mem zero_le_one ψ_cm ht]
    rfl
  have hψ_cm_fix : EqOn (prob.opA (Set.IccExtend zero_le_one ψ_cm))
      (Set.IccExtend zero_le_one ψ_cm) (Icc 0 1) := fun t ht ↦ by
    rw [prob.opA_congr_Icc hEq_ext, hψ_fix ht, hEq_ext ht]
  have heu := prob.thm1_existsUnique_fixedPt hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
  have huniq := heu.unique ⟨hψ_ball, hψ_cm_fix⟩ (Classical.choose_spec heu.exists)
  intro t ht
  have hpt := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨t, ht⟩) huniq
  simpa only [ψ_cm, fixedPtPsi, ContinuousMap.coe_mk, Set.domRestrict_apply,
    Set.IccExtend_of_mem zero_le_one _ ht] using hpt

/-- Exact solution `u(t) = hermitePoly(t) + G₀(fixedPtPsi)(t)` constructed from the unique fixed
point of `prob.opA` in `B[0, M]`. -/
@[expose] noncomputable def exactSolU (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) (t : ℝ) : ℝ :=
  prob.hermitePoly t +
    ODE.clampedBeamOp0 (prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) t

/-- Definitional formula for `BVPProblem.exactSolU`. -/
theorem exactSolU_def (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) :
    prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq = fun t ↦
      prob.hermitePoly t +
        ODE.clampedBeamOp0 (prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) t :=
  rfl

/-- Pointwise formula for `BVPProblem.exactSolU`. -/
theorem exactSolU_apply (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) (t : ℝ) :
    prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq t =
      prob.hermitePoly t +
        ODE.clampedBeamOp0 (prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) t :=
  rfl

/-- The constructed function `BVPProblem.exactSolU` is a classical solution of `prob`. -/
theorem exactSolU_isSolution (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) :
    prob.IsSolution (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) :=
  prob.prop1_of_fixedPt hφ_mem
    (prob.fixedPtPsi_continuousOn hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq)
    (prob.fixedPtPsi_fixedPt hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq)

/-- Any solution `u` of the linear BVP `u⁽⁴⁾ = ψ` with boundary data `(a, b, c, d)` and
`|ψ| ≤ M` on `[0, 1]` satisfies the a priori derivative bounds on `[0, 1]`. -/
theorem satisfiesAPrioriBound_of_isClampedBeamBVPSol (prob : BVPProblem) {M : ℝ} {ψ u : ℝ → ℝ}
    (hsol : ODE.IsClampedBeamBVPSol prob.a prob.b prob.c prob.d ψ u)
    (hψ_cont : ContinuousOn ψ (Icc 0 1))
    (hψ_bd : ∀ s ∈ Icc 0 1, |ψ s| ≤ M) :
    prob.SatisfiesAPrioriBound M u := by
  obtain ⟨hu_cd, hu0, hu1, hud0, hud1, hu4⟩ := id hsol
  have h1 := ODE.eqOn_deriv_of_isClampedBeamBVPSol hsol
  have h2 := ODE.eqOn_iteratedDerivWithin_two_of_isClampedBeamBVPSol hsol
  have h3 := ODE.eqOn_iteratedDerivWithin_three_of_isClampedBeamBVPSol hsol
  intro m t ht
  fin_cases m <;> dsimp only
  · have h0 := ODE.eqOn_clampedBeamOp0_of_contDiffOn hu_cd ht
    dsimp only at h0
    rw [hu0, hu1, hud0, hud1, ODE.clampedBeamOp0_congr_Icc hu4 t] at h0
    change |u t| ≤ prob.hermiteDerivNorm 0 + greenL1Bound 0 * M
    rw [h0, ← prob.hermitePoly_def]
    exact (abs_add_le _ _).trans (add_le_add
      (prob.abs_iteratedDeriv_hermitePoly_le_hermiteDerivNorm 0 ht)
      (ODE.abs_clampedBeamOp0_le hψ_cont hψ_bd ht))
  · rw [iteratedDerivWithin_one]
    change |derivWithin u (Icc 0 1) t| ≤ prob.hermiteDerivNorm 1 + greenL1Bound 1 * M
    rw [h1 ht, ← prob.hermitePoly_def]
    have hnorm1 := prob.abs_iteratedDerivWithin_hermitePoly_le_hermiteDerivNorm 1 ht
    simp only [Fin.val_one, iteratedDerivWithin_one] at hnorm1
    exact (abs_add_le _ _).trans (add_le_add hnorm1 (ODE.abs_clampedBeamOp1_le hψ_cont hψ_bd ht))
  · change |iteratedDerivWithin 2 u (Icc 0 1) t| ≤ prob.hermiteDerivNorm 2 + greenL1Bound 2 * M
    rw [h2 ht, ← prob.hermitePoly_def]
    exact (abs_add_le _ _).trans (add_le_add
      (prob.abs_iteratedDerivWithin_hermitePoly_le_hermiteDerivNorm 2 ht)
      (ODE.abs_clampedBeamOp2_le hψ_cont hψ_bd ht))
  · change |iteratedDerivWithin 3 u (Icc 0 1) t| ≤ prob.hermiteDerivNorm 3 + greenL1Bound 3 * M
    rw [h3 ht, ← prob.hermitePoly_def]
    exact (abs_add_le _ _).trans (add_le_add
      (prob.abs_iteratedDerivWithin_hermitePoly_le_hermiteDerivNorm 3 ht)
      (ODE.abs_clampedBeamOp3_le hψ_cont hψ_bd ht))

/-- The constructed solution `BVPProblem.exactSolU` satisfies the a priori derivative bounds on
`[0, 1]`. -/
theorem exactSolU_satisfiesAPrioriBound (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 ≤ M) (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) :
    prob.SatisfiesAPrioriBound M (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) := by
  let ψ := prob.fixedPtPsi hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
  have hψ_cont := prob.fixedPtPsi_continuousOn hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
  have hsol : ODE.IsClampedBeamBVPSol prob.a prob.b prob.c prob.d ψ
      (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) := by
    change ODE.IsClampedBeamBVPSol prob.a prob.b prob.c prob.d ψ
      (fun t ↦ prob.hermitePoly t + ODE.clampedBeamOp0 ψ t)
    simpa only [← prob.hermitePoly_apply] using
      ODE.isClampedBeamBVPSol_hermite_add_op prob.a prob.b prob.c prob.d hψ_cont
  exact prob.satisfiesAPrioriBound_of_isClampedBeamBVPSol hsol hψ_cont fun _ ht ↦
    prob.fixedPtPsi_abs_le hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq ht

/-- Existence and uniqueness of a `C⁴([0, 1])` solution satisfying the a priori derivative
estimates on `[0, 1]` under continuity, boundedness by `M > 0`, and Lipschitz contraction on
`D_M`. -/
theorem thm1 (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ}
    (hM : 0 < M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) :
    ∃ u : ℝ → ℝ, prob.IsSolution u ∧ prob.SatisfiesAPrioriBound M u ∧
      (∀ v, prob.IsSolution v → prob.SatisfiesAPrioriBound M v → EqOn v u (Icc 0 1)) := by
  let u := prob.exactSolU hM.le hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
  refine ⟨u, prob.exactSolU_isSolution hM.le hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq,
    prob.exactSolU_satisfiesAPrioriBound hM.le hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq,
    fun v hv_sol hv_bd ↦ ?_⟩
  let χ : ℝ → ℝ := fun t ↦ prob.f t (prob.evalState v t)
  obtain ⟨hχ_cont, hχ_fix⟩ := prob.prop1_to_fixedPt hφ_mem hv_sol
  have hχ_bd : ∀ t ∈ Icc 0 1, |χ t| ≤ M := fun t ht ↦
    hf_bd _ (prob.evalState_mem_domainD_of_satisfiesAPrioriBound hv_bd hφ_mem ht)
  have hχ_eq := prob.fixedPtPsi_unique hM.le hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
    hχ_cont hχ_bd hχ_fix
  have hv_eq := (ODE.isClampedBeamBVPSol_iff_eqOn hχ_cont).mp hv_sol
  intro t ht
  rw [hv_eq ht]
  change prob.hermitePoly t + ODE.clampedBeamOp0 χ t =
    prob.hermitePoly t +
      ODE.clampedBeamOp0 (prob.fixedPtPsi hM.le hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) t
  rw [ODE.clampedBeamOp0_congr_Icc hχ_eq t]

end BVPProblem

end BanachExistence

/-- Counterexample showing that the a priori bound in the uniqueness conclusion is necessary when
the boundedness and Lipschitz hypotheses on `f` are only assumed on `domainD prob M` (even with
`f` globally continuous on `ℝ × ℝ⁸`): with zero boundary data and `M = 1`, `L = 0`, the BVP
admits both `u₁ = 0` and `u₂(t) = 100 * t² * (1 - t)²` as smooth solutions. -/
theorem thm1_nonunique_without_aPrioriBound :
    let f : ℝ → (Fin 8 → ℝ) → ℝ := fun _ x ↦
      2400 * min 1 (max 0 (|x 4| - 1 / 12) + max 0 (|x 6| - 1 / 2))
    let prob : BVPProblem := ⟨f, fun _ t ↦ t, 0, 0, 0, 0⟩
    let u₁ : ℝ → ℝ := fun _ ↦ 0
    let u₂ : ℝ → ℝ := fun t ↦ 100 * t ^ 2 * (1 - t) ^ 2
    Continuous (Function.uncurry prob.f) ∧
      (∀ p ∈ prob.domainD 1, |prob.f p.1 p.2| ≤ 1) ∧
      (∀ t (x₁ x₂ : Fin 8 → ℝ), (t, x₁) ∈ prob.domainD 1 → (t, x₂) ∈ prob.domainD 1 →
        |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, (0 : Fin 8 → ℝ) i * |x₁ i - x₂ i|) ∧
      contractionConst 0 < 1 ∧
      prob.IsSolution u₁ ∧ prob.IsSolution u₂ ∧
      prob.SatisfiesAPrioriBound 1 u₁ ∧ ¬ EqOn u₁ u₂ (Icc 0 1) := by
  intro f prob u₁ u₂
  have hf_cont : Continuous (Function.uncurry prob.f) := by
    change Continuous fun p : ℝ × (Fin 8 → ℝ) ↦
      2400 * min 1 (max 0 (|p.2 4| - 1 / 12) + max 0 (|p.2 6| - 1 / 2))
    fun_prop
  have hpoly_zero : prob.hermitePoly = fun _ ↦ 0 := by
    ext t
    rw [prob.hermitePoly_apply, ODE.clampedBeamBoundaryPoly_def]
    ring
  have hnorm_zero : ∀ m : Fin 4, prob.hermiteDerivNorm m = 0 := fun m ↦ by
    apply le_antisymm _ (prob.hermiteDerivNorm_nonneg m)
    rw [prob.hermiteDerivNorm_le_iff]
    intro t _
    have h0 : iteratedDeriv m.1 prob.hermitePoly t = 0 := by
      rw [hpoly_zero]
      fin_cases m <;> simp
    rw [h0, abs_zero]
  have hf_zero_on_D : ∀ p ∈ prob.domainD 1, prob.f p.1 p.2 = 0 := fun p hp ↦ by
    have h4 : |p.2 4| ≤ 1 / 12 := by
      simpa only [BVPProblem.stateBound_four, hnorm_zero, zero_add,
        greenL1Bound_two, mul_one] using hp.2 4
    have h6 : |p.2 6| ≤ 1 / 2 := by
      simpa only [BVPProblem.stateBound_six, hnorm_zero, zero_add,
        greenL1Bound_three, mul_one] using hp.2 6
    have hm1 : max (0 : ℝ) (|p.2 4| - 1 / 12) = 0 := max_eq_left (by linarith)
    have hm2 : max (0 : ℝ) (|p.2 6| - 1 / 2) = 0 := max_eq_left (by linarith)
    change 2400 * min 1 (max 0 (|p.2 4| - 1 / 12) + max 0 (|p.2 6| - 1 / 2)) = 0
    rw [hm1, hm2, add_zero, min_eq_right zero_le_one, mul_zero]
  have hf_bd : ∀ p ∈ prob.domainD 1, |prob.f p.1 p.2| ≤ 1 := fun p hp ↦ by
    rw [hf_zero_on_D p hp, abs_zero]
    norm_num
  have hf_lip : ∀ t (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD 1 → (t, x₂) ∈ prob.domainD 1 →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, (0 : Fin 8 → ℝ) i * |x₁ i - x₂ i| :=
    fun t x₁ x₂ h1 h2 ↦ by
      rw [hf_zero_on_D (t, x₁) h1, hf_zero_on_D (t, x₂) h2, sub_self, abs_zero]
      simp
  have hq : contractionConst 0 < 1 := by
    rw [contractionConst_def]
    simp
  have hu1_sol : prob.IsSolution u₁ := by
    rw [prob.isSolution_iff]
    refine ⟨contDiffOn_const, rfl, rfl, ?_, ?_, fun t ht ↦ ?_⟩
    · simp [u₁]; rfl
    · simp [u₁]; rfl
    · have hu1_mem : (t, prob.evalState u₁ t) ∈ prob.domainD 1 := by
        refine ⟨ht, fun i ↦ ?_⟩
        have hz : prob.evalState u₁ t i = 0 := by
          fin_cases i <;> simp [u₁]
        dsimp only
        rw [hz, abs_zero]
        exact prob.stateBound_nonneg zero_le_one i
      dsimp only
      rw [hf_zero_on_D _ hu1_mem]
      simp [u₁]
  have hu1_ap : prob.SatisfiesAPrioriBound 1 u₁ := fun m t _ ↦ by
    have hz : iteratedDerivWithin m.1 u₁ (Icc 0 1) t = 0 := by
      fin_cases m <;> simp [u₁]
    rw [hz, abs_zero]
    exact add_nonneg (prob.hermiteDerivNorm_nonneg m)
      (mul_nonneg (greenL1Bound_nonneg m) zero_le_one)
  have hu2_sol : prob.IsSolution u₂ := by
    let g_const : ℝ → ℝ := fun s ↦ (2400 : ℝ) * (fun _ ↦ 1) s
    have hu2_eqOn : EqOn u₂
        (fun t ↦ ODE.clampedBeamBoundaryPoly 0 0 0 0 t + ODE.clampedBeamOp0 g_const t)
        (Icc 0 1) := fun t ht ↦ by
      dsimp only
      rw [ODE.clampedBeamBoundaryPoly_def]
      have hsmul : ODE.clampedBeamOp0 g_const t = 2400 * ODE.clampedBeamOp0 (fun _ ↦ 1) t :=
        ODE.clampedBeamOp0_smul 2400 (fun _ ↦ 1) t
      rw [hsmul, ODE.clampedBeamOp0_const_one ht]
      dsimp only [u₂]
      ring
    have hsol2 : ODE.IsClampedBeamBVPSol 0 0 0 0 g_const u₂ :=
      (ODE.isClampedBeamBVPSol_iff_eqOn continuousOn_const).mpr hu2_eqOn
    obtain ⟨hcd2, hu20, hu21, hu2d0, hu2d1, hu2_4⟩ := id hsol2
    rw [prob.isSolution_iff]
    refine ⟨hcd2, hu20, hu21, hu2d0, hu2d1, fun t ht ↦ ?_⟩
    have h2_eq := ODE.eqOn_iteratedDerivWithin_two_of_isClampedBeamBVPSol hsol2 ht
    dsimp only at h2_eq
    rw [ODE.iteratedDerivWithin_two_clampedBeamBoundaryPoly _ _ _ _ ht] at h2_eq
    have hop2 : ODE.clampedBeamOp2 g_const t = 200 * (1 - 6 * t + 6 * t ^ 2) := by
      rw [ODE.clampedBeamOp2_smul 2400 (fun _ ↦ 1) t, ODE.clampedBeamOp2_const_one ht]
      ring
    have heval4 : prob.evalState u₂ t 4 = 200 * (1 - 6 * t + 6 * t ^ 2) := by
      rw [BVPProblem.evalState_four, h2_eq, hop2]
      ring
    have h3_eq := ODE.eqOn_iteratedDerivWithin_three_of_isClampedBeamBVPSol hsol2 ht
    dsimp only at h3_eq
    rw [ODE.iteratedDerivWithin_three_clampedBeamBoundaryPoly _ _ _ _ ht] at h3_eq
    have hop3 : ODE.clampedBeamOp3 g_const t = 1200 * (2 * t - 1) := by
      rw [ODE.clampedBeamOp3_smul 2400 (fun _ ↦ 1) t, ODE.clampedBeamOp3_const_one ht]
      ring
    have heval6 : prob.evalState u₂ t 6 = 1200 * (2 * t - 1) := by
      rw [BVPProblem.evalState_six, h3_eq, hop3]
      ring
    have hge : 1 ≤ max 0 (|prob.evalState u₂ t 4| - 1 / 12) +
        max 0 (|prob.evalState u₂ t 6| - 1 / 2) := by
      rw [heval4, heval6]
      rcases le_or_gt |2 * t - 1| (1 / 100) with hle | hgt
      · have hsq : (2 * t - 1) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
          have hab := abs_le.mp hle
          nlinarith
        have hneg : 200 * (1 - 6 * t + 6 * t ^ 2) ≤ -98 := by
          have hid : 1 - 6 * t + 6 * t ^ 2 = (3 / 2 : ℝ) * (2 * t - 1) ^ 2 - 1 / 2 := by ring
          nlinarith
        have habs : 98 ≤ |200 * (1 - 6 * t + 6 * t ^ 2)| :=
          le_trans (by linarith) (neg_le_abs _)
        linarith [le_max_right (0 : ℝ) (|200 * (1 - 6 * t + 6 * t ^ 2)| - 1 / 12),
          le_max_left (0 : ℝ) (|1200 * (2 * t - 1)| - 1 / 2)]
      · have habs : 12 ≤ |1200 * (2 * t - 1)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1200)]
          linarith
        linarith [le_max_left (0 : ℝ) (|200 * (1 - 6 * t + 6 * t ^ 2)| - 1 / 12),
          le_max_right (0 : ℝ) (|1200 * (2 * t - 1)| - 1 / 2)]
    dsimp only
    have hf_u2 : prob.f t (prob.evalState u₂ t) = g_const t := by
      change 2400 * min 1 (max 0 (|prob.evalState u₂ t 4| - 1 / 12) +
        max 0 (|prob.evalState u₂ t 6| - 1 / 2)) = 2400 * 1
      rw [min_eq_left hge]
    rw [hf_u2, hu2_4 ht]
  refine ⟨hf_cont, hf_bd, hf_lip, hq, hu1_sol, hu2_sol, hu1_ap, fun hEq ↦ ?_⟩
  have hhalf := hEq (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num [u₁, u₂] at hhalf

end Papers.arxiv_2208_05685

end
