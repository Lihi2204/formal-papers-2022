module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue-Cheng Tai, Ragnar Winther, Xiaodi
   Zhang, Weiying Zheng, "A Uniform Preconditioner for a Newton Algorithm for Total Variation
   Minimization and Minimum-Surface Problems", arXiv:2208.01390,
   https://arxiv.org/abs/2208.01390, DOI: https://doi.org/10.1137/22m1512776. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2208_01390.VariationalModel
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Primal-Dual Lagrangian Formulation and Continuous Newton Linearization

This module formalizes the constrained ROF minimization problem, the primal-dual Lagrangian
saddle-point characterization, the classical Euler--Lagrange and primal-dual PDE operators with
homogeneous Neumann boundary conditions, and the continuous Newton linearization from Sections 1, 2,
and 3 of Xue-Cheng Tai, Ragnar Winther, Xiaodi Zhang, and Weiying Zheng, *A Uniform Preconditioner
for a Newton Algorithm for Total-Variation Minimization and Minimum-surface Problems*
(`arXiv:2208.01390v1`).

## Main declarations

* `Papers.arxiv_2208_01390.constrainedROFEnergy` and
  `Papers.arxiv_2208_01390.rofLagrangian`: constrained variational objective and primal-dual
  Lagrangian on $\mathbf{L}^2(\Omega) \times W^{1,2}(\Omega) \times \mathbf{L}^2(\Omega)$, with
  equivalences `minimizes_constrainedROFEnergy_iff_minimizes_regROFEnergy`,
  `isSaddlePoint_rofLagrangian_iff_weakPrimalDual`, and
  `isSaddlePoint_rofLagrangian_iff_minimizes_regROFEnergy`.
* `Papers.arxiv_2208_01390.gradClassical`, `Papers.arxiv_2208_01390.divClassical`,
  `Papers.arxiv_2208_01390.regEulerLagrangeResidual`,
  `Papers.arxiv_2208_01390.primalDualOp`, and
  `Papers.arxiv_2208_01390.SatisfiesHomogNeumannBC`: classical differential operators,
  regularized Euler--Lagrange PDE residual, primal-dual nonlinear operator $F$, and homogeneous
  Neumann boundary conditions.
* `Papers.arxiv_2208_01390.continuousSaddleOp`,
  `Papers.arxiv_2208_01390.newtonResidualRhs`, `Papers.arxiv_2208_01390.newtonStepUpdate`, and
  `Papers.arxiv_2208_01390.hasDerivAt_primalDualOp`: linearized saddle-point operator
  $\mathcal{A}(r)$, Newton residual right-hand side, step update, and directional Fréchet
  linearization.

## Source correspondence

* Section 1:
  * `\eqref{eq:rofpmodelu}` classical residual (`ROF20211230.tex`, lines 117--121):
    `regEulerLagrangeResidual`.
* Section 2:
  * `\eqref{eq:constr_pro}` and Lagrangian $\mathcal{L}$ (`ROF20211230.tex`, lines 215--221):
    `constrainedROFEnergy`, `rofLagrangian`, `isSaddlePoint_rofLagrangian_iff_weakPrimalDual`,
    `isSaddlePoint_rofLagrangian_iff_minimizes_regROFEnergy`.
  * `\eqref{eq:ROFmodel}`--`\eqref{eq:ROFbc}` (`ROF20211230.tex`, lines 225--231):
    `primalDualOp`, `SatisfiesHomogNeumannBC`, `primalDualOp_eq_zero_imp_regEulerLagrangeResidual`.
  * `\eqref{eq:update}`--`\eqref{eq:Newton}` and `\eqref{eq:Residual}` (`ROF20211230.tex`,
    lines 247--284): `continuousSaddleOp`, `newtonResidualRhs`, `newtonStepUpdate`,
    `hasDerivAt_primalDualOp`, `continuousSaddleOp_eq_newtonResidualRhs_iff`.
* Section 3:
  * `\eqref{eq:cAr}` (`ROF20211230.tex`, lines 384--388): `continuousSaddleOp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01390

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

section PrimalDualAndNewton

/-- The objective functional of the constrained formulation
$\min_{p = \nabla u} \{\int_\Omega \alpha |p|_\beta \,dx + \frac{1}{2}\int_\Omega (u - f)^2 \,dx\}$.
-/
noncomputable def constrainedROFEnergy {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (α β : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) : ℝ :=
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * regNorm β (q x)) +
    (1 / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (TauCeti.W1p.value v x - f x) ^ 2)

/-- Definitional formula for `constrainedROFEnergy`. -/
theorem constrainedROFEnergy_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (α β : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2) :
    constrainedROFEnergy Ω α β f q v =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * regNorm β (q x)) +
        (1 / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value v x - f x) ^ 2) :=
  by rfl

/-- Equivalence between `constrainedROFEnergy` along the constraint $p = \nabla u$ and
`regROFEnergy`. -/
theorem constrainedROFEnergy_eq_regROFEnergy {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (α β : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {p : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : TauCeti.W1p volume Ω 2} (hp : p = TauCeti.W1p.gradient u) :
    constrainedROFEnergy Ω α β f p u = regROFEnergy Ω α β f u := by
  rw [constrainedROFEnergy_def, regROFEnergy_def, hp, integral_const_mul]

/-- Equivalence between constrained minimization over pairs $(q, v)$ with $q = \nabla v$ and
unconstrained minimization of `regROFEnergy`. -/
theorem minimizes_constrainedROFEnergy_iff_minimizes_regROFEnergy {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (α β : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {p : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : TauCeti.W1p volume Ω 2} (hp : p = TauCeti.W1p.gradient u) :
    (∀ q v, q = TauCeti.W1p.gradient v →
        constrainedROFEnergy Ω α β f p u ≤ constrainedROFEnergy Ω α β f q v) ↔
      ∀ v : TauCeti.W1p volume Ω 2, regROFEnergy Ω α β f u ≤ regROFEnergy Ω α β f v := by
  constructor
  · intro h v
    rw [← constrainedROFEnergy_eq_regROFEnergy Ω α β f hp,
      ← constrainedROFEnergy_eq_regROFEnergy Ω α β f (rfl : TauCeti.W1p.gradient v = _)]
    exact h (TauCeti.W1p.gradient v) v rfl
  · intro h q v hq
    rw [constrainedROFEnergy_eq_regROFEnergy Ω α β f hp,
      constrainedROFEnergy_eq_regROFEnergy Ω α β f hq]
    exact h v

/-- The primal-dual Lagrangian functional
$\mathcal{L}(q, v, \mu) = \int_\Omega \alpha |q|_\beta \,dx +
\frac{1}{2} \int_\Omega (v - f)^2 \,dx - \langle \mu, q - \nabla v \rangle$
on `L²(Ω; ℝ^d) × W^{1,2}(Ω) × L²(Ω; ℝ^d)`. -/
noncomputable def rofLagrangian {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (α β : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2)
    (μ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ℝ :=
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * regNorm β (q x)) +
    (1 / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (TauCeti.W1p.value v x - f x) ^ 2) -
    ⟪μ, q - TauCeti.W1p.gradient v⟫_ℝ

/-- Definitional formula for `rofLagrangian`. -/
theorem rofLagrangian_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (α β : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2)
    (μ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    rofLagrangian Ω α β f q v μ =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * regNorm β (q x)) +
        (1 / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value v x - f x) ^ 2) -
        ⟪μ, q - TauCeti.W1p.gradient v⟫_ℝ :=
  by rfl

private lemma l2_inner_eq_setIntegral {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g h : Lp E 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪g, h⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪g x, h x⟫_ℝ :=
  by rfl

private lemma hasDerivAt_rofLagrangian_q {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {α β : ℝ} (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.W1p volume Ω 2)
    (lam q :
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    HasDerivAt (fun t : ℝ ↦ rofLagrangian Ω α β f (p + t • q) u lam)
      ⟪regFluxLp Ω α β hβ p - lam, q⟫_ℝ 0 := by
  have htv_eq :
      (fun t : ℝ ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * regNorm β ((p + t • q) x)) =
      fun t : ℝ ↦
        α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), regNorm β (p x + t • q x) := by
    ext t
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add p (t • q), Lp.coeFn_smul t q] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Pi.smul_apply]
  have htv_deriv_val :
      α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪regUnitFlux β (p x), q x⟫_ℝ =
        ⟪regFluxLp Ω α β hβ p, q⟫_ℝ := by
    rw [l2_inner_eq_setIntegral, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [regFluxLp_ae Ω α β hβ p] with x hx
    rw [hx, regFlux_def, inner_smul_left, starRingEnd_apply, star_trivial]
  have htv_deriv :
      HasDerivAt (fun t : ℝ ↦
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * regNorm β ((p + t • q) x))
        ⟪regFluxLp Ω α β hβ p, q⟫_ℝ 0 := by
    rw [htv_eq, ← htv_deriv_val]
    exact (hasDerivAt_tvIntegral Ω hβ p q).const_mul α
  have hlag_eq :
      (fun t : ℝ ↦ rofLagrangian Ω α β f (p + t • q) u lam) =
      fun t : ℝ ↦
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * regNorm β ((p + t • q) x)) +
          ((1 / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              (TauCeti.W1p.value u x - f x) ^ 2) -
            ⟪lam, p - TauCeti.W1p.gradient u⟫_ℝ - ⟪lam, q⟫_ℝ * t) := by
    ext t
    rw [rofLagrangian_def]
    have hlin : ⟪lam, (p + t • q) - TauCeti.W1p.gradient u⟫_ℝ =
        ⟪lam, p - TauCeti.W1p.gradient u⟫_ℝ + t * ⟪lam, q⟫_ℝ := by
      rw [show (p + t • q) - TauCeti.W1p.gradient u = (p - TauCeti.W1p.gradient u) + t • q by abel,
        inner_add_right, inner_smul_right]
    rw [hlin, mul_comm t ⟪lam, q⟫_ℝ, add_sub_assoc]
    congr 1
    rw [sub_add_eq_sub_sub]
  have hlin_deriv :
      HasDerivAt (fun t : ℝ ↦
        (1 / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (TauCeti.W1p.value u x - f x) ^ 2) -
          ⟪lam, p - TauCeti.W1p.gradient u⟫_ℝ - ⟪lam, q⟫_ℝ * t) (-⟪lam, q⟫_ℝ) 0 := by
    have h := (hasDerivAt_const (0 : ℝ)
      ((1 / 2) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (TauCeti.W1p.value u x - f x) ^ 2) - ⟪lam, p - TauCeti.W1p.gradient u⟫_ℝ)).fun_sub
      ((hasDerivAt_id' 0).const_mul ⟪lam, q⟫_ℝ)
    simpa only [zero_sub, mul_one] using h
  rw [hlag_eq, inner_sub_left, sub_eq_add_neg ⟪regFluxLp Ω α β hβ p, q⟫_ℝ ⟪lam, q⟫_ℝ]
  exact htv_deriv.fun_add hlin_deriv

private lemma rofLagrangian_eq_add_norm_sq {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (α β : ℝ) (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p volume Ω 2)
    (μ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    rofLagrangian Ω α β f q v μ =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * regNorm β (q x)) +
        (1 / 2) * ‖TauCeti.W1p.value v - f‖ ^ 2 - ⟪μ, q - TauCeti.W1p.gradient v⟫_ℝ := by
  rw [rofLagrangian_def, integral_sub_sq_eq_norm_sq]

private lemma hasDerivAt_rofLagrangian_v {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {α β : ℝ}
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : TauCeti.W1p volume Ω 2)
    (lam : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    HasDerivAt (fun t : ℝ ↦ rofLagrangian Ω α β f p (u + t • v) lam)
      (⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ +
        ⟪lam, TauCeti.W1p.gradient v⟫_ℝ) 0 := by
  have hlag_eq :
      (fun t : ℝ ↦ rofLagrangian Ω α β f p (u + t • v) lam) =
      fun t : ℝ ↦
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * regNorm β (p x)) -
          ⟪lam, p - TauCeti.W1p.gradient u⟫_ℝ + (1 / 2 : ℝ) * ‖TauCeti.W1p.value u - f‖ ^ 2) +
          ((⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ +
              ⟪lam, TauCeti.W1p.gradient v⟫_ℝ) * t +
            (1 / 2 : ℝ) * ‖TauCeti.W1p.value v‖ ^ 2 * t ^ 2) := by
    ext t
    rw [rofLagrangian_eq_add_norm_sq]
    have hval : TauCeti.W1p.value (u + t • v) - f =
        (TauCeti.W1p.value u - f) + t • TauCeti.W1p.value v := by
      rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply]
      abel
    have hgrad : p - TauCeti.W1p.gradient (u + t • v) =
        (p - TauCeti.W1p.gradient u) - t • TauCeti.W1p.gradient v := by
      rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply]
      abel
    rw [hval, hgrad, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right, inner_sub_right, inner_smul_right]
    ring
  rw [hlag_eq]
  have hlin : HasDerivAt
      (fun t : ℝ ↦
        (⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ + ⟪lam, TauCeti.W1p.gradient v⟫_ℝ) * t)
      (⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ + ⟪lam, TauCeti.W1p.gradient v⟫_ℝ) 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' 0).const_mul
      (⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v⟫_ℝ + ⟪lam, TauCeti.W1p.gradient v⟫_ℝ))
  have hquad : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖TauCeti.W1p.value v‖ ^ 2 * t ^ 2) 0 0 := by
    have h := ((hasDerivAt_id' 0).pow 2).const_mul ((1 / 2 : ℝ) * ‖TauCeti.W1p.value v‖ ^ 2)
    have h' : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖TauCeti.W1p.value v‖ ^ 2 * t ^ 2)
        ((1 / 2 : ℝ) * ‖TauCeti.W1p.value v‖ ^ 2 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1)) 0 := by
      simpa only [Pi.pow_apply, mul_assoc] using h
    convert h' using 1
    ring
  have h0 := (hasDerivAt_const (0 : ℝ)
    ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * regNorm β (p x)) -
      ⟪lam, p - TauCeti.W1p.gradient u⟫_ℝ + (1 / 2 : ℝ) * ‖TauCeti.W1p.value u - f‖ ^ 2)).fun_add
    (hlin.fun_add hquad)
  simpa only [zero_add, add_zero] using h0

/-- Saddle-point characterization of the weak primal-dual system:
$(p, u, \lambda)$ is a saddle point of `rofLagrangian Ω α β f` if and only if
$\alpha p / |p|_\beta - \lambda = 0$, $\langle u, v \rangle + \langle \lambda, \nabla v \rangle =
\langle f, v \rangle$ for all $v \in W^{1,2}(\Omega)$, and $-p + \nabla u = 0$. -/
theorem isSaddlePoint_rofLagrangian_iff_weakPrimalDual {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.W1p volume Ω 2)
    (lam : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ((∀ μ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
          rofLagrangian Ω α β f p u μ ≤ rofLagrangian Ω α β f p u lam) ∧
        (∀ q :
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
          ∀ v : TauCeti.W1p volume Ω 2,
          rofLagrangian Ω α β f p u lam ≤ rofLagrangian Ω α β f q v lam)) ↔
      (regFluxLp Ω α β hβ p - lam = 0 ∧
        (∀ v : TauCeti.W1p volume Ω 2,
          ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ + ⟪lam, TauCeti.W1p.gradient v⟫_ℝ =
            ⟪f, TauCeti.W1p.value v⟫_ℝ) ∧
        -p + TauCeti.W1p.gradient u = 0) := by
  constructor
  · rintro ⟨hmax, hmin⟩
    have hconstraint : -p + TauCeti.W1p.gradient u = 0 := by
      have h0 : ⟪p - TauCeti.W1p.gradient u, p - TauCeti.W1p.gradient u⟫_ℝ = 0 := by
        have h1 := hmax (lam - (p - TauCeti.W1p.gradient u))
        rw [rofLagrangian_def, rofLagrangian_def, inner_sub_left] at h1
        have h1' : 0 ≤ ⟪p - TauCeti.W1p.gradient u, p - TauCeti.W1p.gradient u⟫_ℝ :=
          real_inner_self_nonneg
        have hsub : ⟪lam, p - TauCeti.W1p.gradient u⟫_ℝ -
            ⟪p - TauCeti.W1p.gradient u, p - TauCeti.W1p.gradient u⟫_ℝ ≥
            ⟪lam, p - TauCeti.W1p.gradient u⟫_ℝ :=
          (sub_le_sub_iff_left _).mp h1
        have hle : ⟪p - TauCeti.W1p.gradient u, p - TauCeti.W1p.gradient u⟫_ℝ ≤ 0 :=
          sub_nonneg.mp (by linarith only [hsub])
        exact le_antisymm hle h1'
      have hpq : p - TauCeti.W1p.gradient u = 0 := inner_self_eq_zero.mp h0
      rw [neg_add_eq_sub, ← neg_sub, hpq, neg_zero]
    have hflux : regFluxLp Ω α β hβ p - lam = 0 := by
      have h_orth : ∀ q, ⟪regFluxLp Ω α β hβ p - lam, q⟫_ℝ = 0 := by
        intro q
        have hloc : IsLocalMin (fun t : ℝ ↦ rofLagrangian Ω α β f (p + t • q) u lam) 0 :=
          Filter.Eventually.of_forall fun t ↦ by simpa using hmin (p + t • q) u
        rw [← (hasDerivAt_rofLagrangian_q Ω hβ f p u lam q).deriv]
        exact hloc.deriv_eq_zero
      exact inner_self_eq_zero.mp (h_orth (regFluxLp Ω α β hβ p - lam))
    have hu_eq : ∀ v : TauCeti.W1p volume Ω 2,
        ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ + ⟪lam, TauCeti.W1p.gradient v⟫_ℝ =
          ⟪f, TauCeti.W1p.value v⟫_ℝ := by
      intro v
      have hloc : IsLocalMin (fun t : ℝ ↦ rofLagrangian Ω α β f p (u + t • v) lam) 0 :=
        Filter.Eventually.of_forall fun t ↦ by simpa using hmin p (u + t • v)
      have hderiv0 := hloc.deriv_eq_zero
      rw [(hasDerivAt_rofLagrangian_v Ω f p u v lam).deriv, inner_sub_left] at hderiv0
      linarith
    exact ⟨hflux, hu_eq, hconstraint⟩
  · rintro ⟨hflux, hu_eq, hconstraint⟩
    have hpq : p - TauCeti.W1p.gradient u = 0 := by
      calc
        p - TauCeti.W1p.gradient u = -(-p + TauCeti.W1p.gradient u) := by abel
        _ = 0 := by rw [hconstraint, neg_zero]
    have hlam : regFluxLp Ω α β hβ p = lam := sub_eq_zero.mp hflux
    constructor
    · intro μ
      rw [rofLagrangian_def, rofLagrangian_def, hpq, inner_zero_right, inner_zero_right]
    · intro q v
      have htv := tvIntegral_sub_ge_inner Ω hα.le hβ p q
      have hfid :
          ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v - TauCeti.W1p.value u⟫_ℝ ≤
            (1 / 2 : ℝ) * ‖TauCeti.W1p.value v - f‖ ^ 2 -
              (1 / 2 : ℝ) * ‖TauCeti.W1p.value u - f‖ ^ 2 := by
        have hid :
            ‖TauCeti.W1p.value v - f‖ ^ 2 - ‖TauCeti.W1p.value u - f‖ ^ 2 =
              2 * ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v - TauCeti.W1p.value u⟫_ℝ +
                ‖TauCeti.W1p.value v - TauCeti.W1p.value u‖ ^ 2 := by
          have hsplit : TauCeti.W1p.value v - f =
              (TauCeti.W1p.value u - f) + (TauCeti.W1p.value v - TauCeti.W1p.value u) := by abel
          rw [hsplit, norm_add_sq_real]
          ring
        linarith [sq_nonneg ‖TauCeti.W1p.value v - TauCeti.W1p.value u‖]
      have hu_diff :
          ⟪TauCeti.W1p.value u - f, TauCeti.W1p.value v - TauCeti.W1p.value u⟫_ℝ +
            ⟪lam, TauCeti.W1p.gradient v - TauCeti.W1p.gradient u⟫_ℝ = 0 := by
        have hval : TauCeti.W1p.value (v - u) = TauCeti.W1p.value v - TauCeti.W1p.value u := by
          rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
            TauCeti.W1p.valueL_apply]
        have hgrad : TauCeti.W1p.gradient (v - u) =
            TauCeti.W1p.gradient v - TauCeti.W1p.gradient u := by
          rw [TauCeti.W1p.gradient_sub]
        have h0 := hu_eq (v - u)
        rw [hval, hgrad] at h0
        rw [inner_sub_left]
        linarith
      have htv_eq_p :
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * regNorm β (p x)) =
            α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), regNorm β (p x) := by
        rw [integral_const_mul]
      have htv_eq_q :
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), α * regNorm β (q x)) =
            α * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), regNorm β (q x) := by
        rw [integral_const_mul]
      have hlin_diff :
          ⟪lam, q - TauCeti.W1p.gradient v⟫_ℝ - ⟪lam, p - TauCeti.W1p.gradient u⟫_ℝ =
            ⟪lam, q - p⟫_ℝ - ⟪lam, TauCeti.W1p.gradient v - TauCeti.W1p.gradient u⟫_ℝ := by
        rw [← inner_sub_right,
          show (q - TauCeti.W1p.gradient v) - (p - TauCeti.W1p.gradient u) =
            (q - p) - (TauCeti.W1p.gradient v - TauCeti.W1p.gradient u) by abel,
          inner_sub_right]
      rw [rofLagrangian_eq_add_norm_sq, rofLagrangian_eq_add_norm_sq, htv_eq_p, htv_eq_q]
      rw [hlam] at htv
      linarith only [htv, hfid, hu_diff, hlin_diff]

/-- Equivalence between saddle points of `rofLagrangian` and minimizers of `regROFEnergy`. -/
theorem isSaddlePoint_rofLagrangian_iff_minimizes_regROFEnergy {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.W1p volume Ω 2)
    (lam : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ((∀ μ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
          rofLagrangian Ω α β f p u μ ≤ rofLagrangian Ω α β f p u lam) ∧
        (∀ q :
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
          ∀ v : TauCeti.W1p volume Ω 2,
          rofLagrangian Ω α β f p u lam ≤ rofLagrangian Ω α β f q v lam)) ↔
      (p = TauCeti.W1p.gradient u ∧ lam = regFluxLp Ω α β hβ (TauCeti.W1p.gradient u) ∧
        ∀ v : TauCeti.W1p volume Ω 2, regROFEnergy Ω α β f u ≤ regROFEnergy Ω α β f v) := by
  rw [isSaddlePoint_rofLagrangian_iff_weakPrimalDual Ω hα hβ f p u lam,
    minimizes_regROFEnergy_iff_weakEulerLagrange Ω hα hβ f u]
  constructor
  · rintro ⟨hflux, hu_eq, hconstraint⟩
    have hp : p = TauCeti.W1p.gradient u := by
      calc
        p = TauCeti.W1p.gradient u - (-p + TauCeti.W1p.gradient u) := by abel
        _ = TauCeti.W1p.gradient u := by rw [hconstraint, sub_zero]
    have hlam : lam = regFluxLp Ω α β hβ (TauCeti.W1p.gradient u) := by
      rw [← hp, (sub_eq_zero.mp hflux).symm]
    refine ⟨hp, hlam, fun v ↦ ?_⟩
    rw [← hlam, inner_sub_left]
    linarith [hu_eq v]
  · rintro ⟨hp, hlam, hwel⟩
    refine ⟨?_, fun v ↦ ?_, ?_⟩
    · rw [hp, hlam, sub_self]
    · have h0 := hwel v
      rw [← hlam, inner_sub_left] at h0
      linarith
    · rw [hp, neg_add_cancel]

/-- Classical gradient of a scalar field $u : \mathbb{R}^d \to \mathbb{R}$, given via the Riesz
representation of its Fréchet derivative. -/
noncomputable def gradClassical {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ u x)

/-- Definitional formula for `gradClassical`. -/
theorem gradClassical_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradClassical u x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ u x) :=
  by rfl

/-- Classical divergence of a vector field $w : \mathbb{R}^d \to \mathbb{R}^d$, defined as the
trace of its Fréchet derivative $Dw(x)$. -/
noncomputable def divClassical {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
    (fderiv ℝ w x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

/-- Definitional formula for `divClassical`. -/
theorem divClassical_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divClassical w x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ w x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  by rfl

/-- Classical Euler--Lagrange residual
$-\alpha \nabla \cdot (\nabla u / \sqrt{|\nabla u|^2 + \beta}) + u - f$
of the $\beta$-regularized ROF energy. -/
noncomputable def regEulerLagrangeResidual {d : ℕ} (α β : ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -divClassical (fun y ↦ regFlux α β (gradClassical u y)) x + u x - f x

/-- Definitional formula for `regEulerLagrangeResidual`. -/
theorem regEulerLagrangeResidual_def {d : ℕ} (α β : ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regEulerLagrangeResidual α β f u x =
      -divClassical (fun y ↦ regFlux α β (gradClassical u y)) x + u x - f x :=
  by rfl

/-- Additivity and scaling of `gradClassical` at a point of differentiability. -/
theorem gradClassical_add_smul {d : ℕ}
    {u du : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hdu : DifferentiableAt ℝ du x) (t : ℝ) :
    gradClassical (u + t • du) x = gradClassical u x + t • gradClassical du x := by
  rw [gradClassical_def, gradClassical_def, gradClassical_def,
    fderiv_add hu (hdu.const_smul t), fderiv_const_smul hdu t, map_add, map_smul]

/-- Additivity and scaling of `divClassical` at a point of differentiability. -/
theorem divClassical_add_smul {d : ℕ}
    {w dw : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hw : DifferentiableAt ℝ w x) (hdw : DifferentiableAt ℝ dw x) (t : ℝ) :
    divClassical (w + t • dw) x = divClassical w x + t • divClassical dw x := by
  rw [divClassical_def, divClassical_def, divClassical_def,
    fderiv_add hw (hdw.const_smul t), fderiv_const_smul hdw t,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, smul_eq_mul]

/-- Pointwise primal-dual nonlinear PDE operator
$F(p, u, \lambda)(x) = (\alpha p(x)/|p(x)|_\beta - \lambda(x), u(x) - f(x) -
\nabla \cdot \lambda(x), -p(x) + \nabla u(x))$. -/
noncomputable def primalDualOp {d : ℕ} (α β : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) → ℝ) ×
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) :=
  (regFlux α β (z.1 x) - z.2.2 x,
    z.2.1 x - f x - divClassical z.2.2 x,
    -z.1 x + gradClassical z.2.1 x)

/-- Evaluation formula for `primalDualOp`. -/
@[simp, grind =]
theorem primalDualOp_apply {d : ℕ} (α β : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    primalDualOp α β f (p, u, lam) x =
      (regFlux α β (p x) - lam x, u x - f x - divClassical lam x, -p x + gradClassical u x) :=
  by rfl

/-- Any classical solution of $F(p, u, \lambda) = 0$ on an open set $U$ solves the classical
$\beta$-regularized Euler--Lagrange equation on $U$. -/
theorem primalDualOp_eq_zero_imp_regEulerLagrangeResidual {d : ℕ} {α β : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hF : ∀ y ∈ U, primalDualOp α β f (p, u, lam) y = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    regEulerLagrangeResidual α β f u x = 0 := by
  have heq : Set.EqOn lam (fun y ↦ regFlux α β (gradClassical u y)) U := fun y hy ↦ by
    have hy0 := hF y hy
    rw [primalDualOp_apply, Prod.mk_eq_zero, Prod.mk_eq_zero] at hy0
    have hp : p y = gradClassical u y := by
      calc
        p y = gradClassical u y - (-p y + gradClassical u y) := by abel
        _ = gradClassical u y := by rw [hy0.2.2, sub_zero]
    dsimp only
    rw [← hp, (sub_eq_zero.mp hy0.1).symm]
  have hfderiv : fderiv ℝ lam x = fderiv ℝ (fun y ↦ regFlux α β (gradClassical u y)) x :=
    Filter.EventuallyEq.fderiv_eq (heq.eventuallyEq_of_mem (hU.mem_nhds hx))
  have hx0 := hF x hx
  rw [primalDualOp_apply, Prod.mk_eq_zero, Prod.mk_eq_zero] at hx0
  rw [regEulerLagrangeResidual_def, divClassical_def, ← hfderiv, ← divClassical_def]
  linarith [hx0.2.1]

/-- Homogeneous Neumann boundary conditions $\lambda \cdot n = \nabla u \cdot n = 0$ on a
boundary set `bdry` with normal field `n`. -/
def SatisfiesHomogNeumannBC {d : ℕ} (bdry : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x ∈ bdry, ⟪lam x, n x⟫_ℝ = 0 ∧ ⟪gradClassical u x, n x⟫_ℝ = 0

/-- Characterization of `SatisfiesHomogNeumannBC`. -/
@[simp, grind =]
theorem satisfiesHomogNeumannBC_iff {d : ℕ} (bdry : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    SatisfiesHomogNeumannBC bdry n u lam ↔
      ∀ x ∈ bdry, ⟪lam x, n x⟫_ℝ = 0 ∧ ⟪gradClassical u x, n x⟫_ℝ = 0 :=
  by rfl

/-- Continuous linearized primal-dual saddle-point operator
$\mathcal{A}(r)(dp, du, d\lambda)(x) = (\alpha H(r(x)) dp(x) - d\lambda(x),
du(x) - \nabla \cdot d\lambda(x), -dp(x) + \nabla du(x))$. -/
noncomputable def continuousSaddleOp {d : ℕ} (α β : ℝ)
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dz : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) → ℝ) ×
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) :=
  (α • newtonMatrix β (r x) (dz.1 x) - dz.2.2 x,
    dz.2.1 x - divClassical dz.2.2 x,
    -dz.1 x + gradClassical dz.2.1 x)

/-- Evaluation formula for `continuousSaddleOp`. -/
@[simp, grind =]
theorem continuousSaddleOp_apply {d : ℕ} (α β : ℝ)
    (r dp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (du : EuclideanSpace ℝ (Fin d) → ℝ)
    (dlam : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    continuousSaddleOp α β r (dp, du, dlam) x =
      (α • newtonMatrix β (r x) (dp x) - dlam x,
        du x - divClassical dlam x,
        -dp x + gradClassical du x) :=
  by rfl

/-- Pointwise Newton residual right-hand side $-F(p, u, \lambda)(x)$. -/
noncomputable def newtonResidualRhs {d : ℕ} (α β : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) → ℝ) ×
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) :=
  -primalDualOp α β f z x

/-- Evaluation formula for `newtonResidualRhs`. -/
@[simp, grind =]
theorem newtonResidualRhs_apply {d : ℕ} (α β : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    newtonResidualRhs α β f (p, u, lam) x =
      (-regFlux α β (p x) + lam x,
        f x - u x + divClassical lam x,
        p x - gradClassical u x) := by
  simp only [newtonResidualRhs, primalDualOp_apply, Prod.neg_mk, neg_sub]
  refine Prod.ext (sub_eq_neg_add _ _) (Prod.ext (by ring) ?_)
  dsimp only
  rw [neg_add, neg_neg, sub_eq_add_neg]

/-- One Newton update step $(p, u, \lambda) + (dp, du, d\lambda)$. -/
def newtonStepUpdate {d : ℕ}
    (z dz : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) → ℝ) ×
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :
    (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) → ℝ) ×
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  z + dz

/-- Evaluation formula for `newtonStepUpdate`. -/
@[simp, grind =]
theorem newtonStepUpdate_apply {d : ℕ}
    (p dp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u du : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam dlam : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    newtonStepUpdate (p, u, lam) (dp, du, dlam) = (p + dp, u + du, lam + dlam) :=
  by rfl

/-- Directional Fréchet linearization of the pointwise primal-dual operator `primalDualOp` at
$(p, u, \lambda)$ in direction $(dp, du, d\lambda)$, yielding `continuousSaddleOp α β p`. -/
theorem hasDerivAt_primalDualOp {d : ℕ} (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p dp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u du : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam dlam : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (hu : DifferentiableAt ℝ u x) (hdu : DifferentiableAt ℝ du x)
    (hlam : DifferentiableAt ℝ lam x) (hdlam : DifferentiableAt ℝ dlam x) :
    HasDerivAt (fun t : ℝ ↦ primalDualOp α β f (p + t • dp, u + t • du, lam + t • dlam) x)
      (continuousSaddleOp α β p (dp, du, dlam) x) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ p x + t • dp x) (dp x) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (p x)).fun_add ((hasDerivAt_id' 0).smul_const (dp x))
    simpa only [zero_add, one_smul] using h
  have hflux_d :
      HasDerivAt (fun t : ℝ ↦ regFlux α β ((p + t • dp) x) - (lam + t • dlam) x)
        (α • newtonMatrix β (p x) (dp x) - dlam x) 0 := by
    have hcomp := (hasFDerivAt_regFlux α hβ (p x)).comp_hasDerivAt_of_eq 0 hline
      (by simp only [zero_smul, add_zero])
    have hlam_d : HasDerivAt (fun t : ℝ ↦ lam x + t • dlam x) (dlam x) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (lam x)).fun_add ((hasDerivAt_id' 0).smul_const (dlam x))
      simpa only [zero_add, one_smul] using h
    simpa only [Function.comp_def, Pi.add_apply, Pi.smul_apply, smul_apply] using
      hcomp.fun_sub hlam_d
  have hdiv_eq :
      (fun t : ℝ ↦ (u + t • du) x - f x - divClassical (lam + t • dlam) x) =
      fun t : ℝ ↦ (u x - f x - divClassical lam x) + (du x - divClassical dlam x) * t := by
    ext t
    rw [divClassical_add_smul hlam hdlam t]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdiv_d :
      HasDerivAt (fun t : ℝ ↦ (u + t • du) x - f x - divClassical (lam + t • dlam) x)
        (du x - divClassical dlam x) 0 := by
    rw [hdiv_eq]
    have h := (hasDerivAt_const (0 : ℝ) (u x - f x - divClassical lam x)).fun_add
      ((hasDerivAt_id' 0).const_mul (du x - divClassical dlam x))
    simpa only [zero_add, mul_one] using h
  have hgrad_eq :
      (fun t : ℝ ↦ -(p + t • dp) x + gradClassical (u + t • du) x) =
      fun t : ℝ ↦ (-p x + gradClassical u x) + t • (-dp x + gradClassical du x) := by
    ext t i
    rw [gradClassical_add_smul hu hdu t]
    simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul]
    ring
  have hgrad_d :
      HasDerivAt (fun t : ℝ ↦ -(p + t • dp) x + gradClassical (u + t • du) x)
        (-dp x + gradClassical du x) 0 := by
    rw [hgrad_eq]
    have h := (hasDerivAt_const (0 : ℝ) (-p x + gradClassical u x)).fun_add
      ((hasDerivAt_id' 0).smul_const (-dp x + gradClassical du x))
    simpa only [zero_add, one_smul] using h
  exact hflux_d.prodMk (hdiv_d.prodMk hgrad_d)

/-- Equivalence between the linearized operator equation
`continuousSaddleOp α β p (dp, du, dlam) x = newtonResidualRhs α β f (p, u, lam) x`
and the componentwise residual system. -/
theorem continuousSaddleOp_eq_newtonResidualRhs_iff {d : ℕ} (α β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p dp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u du : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam dlam : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    continuousSaddleOp α β p (dp, du, dlam) x = newtonResidualRhs α β f (p, u, lam) x ↔
      (α • newtonMatrix β (p x) (dp x) - dlam x = -regFlux α β (p x) + lam x ∧
        du x - divClassical dlam x = f x - u x + divClassical lam x ∧
        -dp x + gradClassical du x = p x - gradClassical u x) := by
  simp [continuousSaddleOp_apply, newtonResidualRhs_apply]

end PrimalDualAndNewton

end Papers.arxiv_2208_01390
