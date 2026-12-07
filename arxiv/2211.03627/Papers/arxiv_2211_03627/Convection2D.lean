module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Uriarte, David Pardo, Ignacio Muga,
   Judit Muñoz-Matute, "A Deep Double Ritz Method (D$^2$RM) for solving Partial Differential
   Equations using Neural Networks", arXiv:2211.03627 (v3), https://arxiv.org/abs/2211.03627v3, DOI:
   https://doi.org/10.1016/j.cma.2023.115892. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2211_03627.DoubleRitz
public import Papers.arxiv_2211_03627.TwoDimTransportSpace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 2D Pure Convection in Strong Variational Form (Section 5.5)

This module formalizes Section 5.5 (`\label{2D section}`,
`main.tex`, lines 1074–1117) of Carlos Uriarte, David Pardo,
Ignacio Muga, and Judit Muñoz-Matute, *A Deep Double Ritz Method (D²RM) for solving Partial
Differential Equations using Neural Networks* (`arXiv:2211.03627v3`):

1. **Strong variational formulation**: on `U = TransportInflowH1` and `V = UnitSquareL2`, the
   continuous bilinear form `convection2DBilin u v = ⟪advL u, v⟫_{L²}` satisfies the upper
   continuity bound `‖convection2DBilin u‖ ≤ 1 * ‖u‖`, the inf–sup condition with constant
   `1 / Real.sqrt 5`, adjoint nondegeneracy, and exact trial-to-test identification
   `trialToTest convection2DBilin = TransportInflowH1.advL`.
2. **Parametric exact solution and forcing**: for every `k : ℝ`, the smooth inflow-zero function
   `u_k(x, y) = sin(k π x) sin(k π y)` embeds into `TransportInflowH1` (`convection2DSol k`) and
   solves `(∂_x + ∂_y) u_k = k π sin(k π (x + y))` (`convection2DRHS k`), hence coincides with
   `pgSolution`, uniquely minimizes `genRitzFunctional convection2DBilin (convection2DRHS k)`,
   and forms a fixed point of the Double Ritz loop with optimal test function
   `trialToTest convection2DBilin (convection2DSol k) = convection2DRHSL2 k`.
3. **Specialization `k = 3 / 2` and Figure 16 caption discrepancy**: specializes the solution,
   optimal test function, and non-degeneracy checks to `k = 3 / 2`, and formalizes both a
   pointwise counterexample at `(1 / 3, 1 / 3) ∈ UnitSquare` and an `L²(UnitSquare)`
   Hilbert-space counterexample refuting the caption formula
   `Tu* = (3π/2) sin(3πx/2) sin(3πy/2)`.

## Main declarations

* `convection2DBilin`, `convection2DBilin_apply`,
  `convection2DBilin_eq_integral`: strong convection bilinear form on
  `TransportInflowH1 × UnitSquareL2`.
* `norm_convection2DBilin_apply`, `convection2DBilin_upper_bound`,
  `convection2DBilin_satisfiesInfSupWith`,
  `convection2DBilin_isAdjointNondegenerate`,
  `convection2DBilin_residual_error_relation`: Nečas–Babuška well-posedness and
  residual–error equivalence.
* `trialToTest_convection2DBilin`, `trialToTest_convection2DBilin_apply`,
  `trialToTestForm_convection2DBilin_apply`,
  `isCoercive_trialToTestForm_convection2DBilin`: identification of the trial-to-test
  operator with the PDE operator `TransportInflowH1.advL` and coercivity of the normal form.
* `convection2DSolFun`, `convection2DRHSFun`,
  `contDiff_convection2DSolFun`, `hasLineDerivAt_convection2DSolFun`,
  `lineDeriv_convection2DSolFun`: smooth parametric solution and exact directional
  derivative `(∂_x + ∂_y) u_k = k π sin(k π (x + y))`.
* `convection2DSol`, `convection2DRHSL2`, `convection2DRHS`,
  `convection2DRHS_eq_integral`, `advL_convection2DSol`,
  `convection2DBilin_convection2DSol`, `pgSolution_convection2DRHS`,
  `trialToTest_convection2DSol`: exact Petrov–Galerkin solution and optimal test
  identities for every `k : ℝ`.
* `genRitzFunctional_convection2DBilin_eq`,
  `genRitzFunctional_convection2DBilin_sub`,
  `isMinOn_genRitzFunctional_convection2DBilin_iff`,
  `existsUnique_isMinOn_genRitzFunctional_convection2DBilin`,
  `doubleRitz_convection2D_fixedPoint`,
  `doubleRitz_convection2D_fixedPoint_iff`,
  `doubleRitz_convection2D_fixedPoint_univ`,
  `isMinOn_saddleJ_convection2DBilin_iff`: generalized Ritz minimization, saddle-point
  optimality, and D²RM fixed-point characterizations.
* `convection2DSolFun_three_halves`, `convection2DRHSFun_three_halves`,
  `trialToTest_convection2DSol_three_halves_ae`,
  `pgSolution_convection2DRHS_three_halves`,
  `convection2DSol_three_halves_ne_zero`,
  `convection2DRHS_three_halves_ne_zero`: `k = 3 / 2` specialization and
  non-degeneracy.
* `erratum3Point`, `erratum3Point_mem_unitSquare`,
  `erratum3_pointwise_counterexample`, `erratum3_l2_counterexample`:
  pointwise and `L²(UnitSquare)` counterexamples for the Figure 16 caption formula.

## Source correspondence

* `main.tex` (`arXiv:2211.03627v3`, Section 5.5, lines 1074–1117):
  * Strong variational problem `(1084)`–`(1086)` on `U = TransportInflowH1`,
    `V = UnitSquareL2`: `convection2DBilin`, `convection2DBilin_eq_integral`,
    `convection2DRHS`, `convection2DRHS_eq_integral`,
    `convection2DBilin_satisfiesInfSupWith`,
    `convection2DBilin_isAdjointNondegenerate`,
    `trialToTest_convection2DBilin`.
  * Analytic solution `u* = sin(3πx/2) sin(3πy/2)` and forcing `(1080)`–`(1082)` with
    `k = 3 / 2`: `convection2DSolFun`, `convection2DRHSFun`,
    `convection2DSol`, `advL_convection2DSol`,
    `pgSolution_convection2DRHS`, `trialToTest_convection2DSol`,
    `convection2DSolFun_three_halves`, `convection2DRHSFun_three_halves`,
    `trialToTest_convection2DSol_three_halves_ae`.

## Formalization Notes

* Figure 16 caption (`main.tex`, line 1114) writes the exact
  optimal test function as $Tu^* = 3\pi/2 \sin(3\pi x/2) \sin(3\pi y/2)$ alongside
  $u^* = \sin(3\pi x/2) \sin(3\pi y/2)$. By line 1086, the trial-to-test operator is the PDE
  operator $\partial_x + \partial_y$, which gives
  $Tu^* = \frac{3\pi}{2} \sin(\frac{3\pi}{2}(x + y))$ (`trialToTest_convection2DSol`).
  At $(1 / 3, 1 / 3) \in (0, 1) \times (0, 1)$,
  $\frac{3\pi}{2}\sin(\frac{3\pi}{2}(1/3 + 1/3)) = 0$ whereas
  $\frac{3\pi}{2}\sin(\frac{\pi}{2})\sin(\frac{\pi}{2}) = \frac{3\pi}{2} \neq 0$, giving both a
  pointwise counterexample (`erratum3_pointwise_counterexample`) and an
  `L²(UnitSquare)` Hilbert-space counterexample (`erratum3_l2_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03627

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

/-! ### 1. Strong Variational Formulation (Section 5.5) -/

section StrongFormulation

/-- Strong convection bilinear form `b(u, v) = ⟪(∂_x + ∂_y) u, v⟫_{L²}` on
`TransportInflowH1 × UnitSquareL2`. -/
def convection2DBilin : TransportInflowH1 →L[ℝ] UnitSquareL2 →L[ℝ] ℝ :=
  (innerSL ℝ : UnitSquareL2 →L[ℝ] UnitSquareL2 →L[ℝ] ℝ).comp TransportInflowH1.advL

/-- Definitional unfolding of `convection2DBilin`. -/
lemma convection2DBilin_def :
    convection2DBilin =
      (innerSL ℝ : UnitSquareL2 →L[ℝ] UnitSquareL2 →L[ℝ] ℝ).comp TransportInflowH1.advL := by
  rfl

/-- Pointwise evaluation `convection2DBilin u v = ⟪TransportInflowH1.advL u, v⟫_ℝ`. -/
@[simp, grind =]
lemma convection2DBilin_apply (u : TransportInflowH1) (v : UnitSquareL2) :
    convection2DBilin u v = ⟪TransportInflowH1.advL u, v⟫_ℝ := by
  rfl

/-- Integral representation of `convection2DBilin` over `UnitSquare = (0, 1) × (0, 1)`.
-/
theorem convection2DBilin_eq_integral (u : TransportInflowH1) (v : UnitSquareL2) :
    convection2DBilin u v =
      ∫ p in (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))),
        (TransportInflowH1.advL u : EuclideanSpace ℝ (Fin 2) → ℝ) p *
          (v : EuclideanSpace ℝ (Fin 2) → ℝ) p := by
  rw [convection2DBilin_apply, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- Exact dual norm identity `‖convection2DBilin u‖ = ‖TransportInflowH1.advL u‖`. -/
theorem norm_convection2DBilin_apply (u : TransportInflowH1) :
    ‖convection2DBilin u‖ = ‖TransportInflowH1.advL u‖ := by
  change ‖(innerSL ℝ : UnitSquareL2 →L[ℝ] UnitSquareL2 →L[ℝ] ℝ) (TransportInflowH1.advL u)‖ = _
  exact (InnerProductSpace.toDual ℝ UnitSquareL2).norm_map (TransportInflowH1.advL u)

/-- Continuity upper bound `‖convection2DBilin u‖ ≤ 1 * ‖u‖` for all
`u : TransportInflowH1`. -/
theorem convection2DBilin_upper_bound (u : TransportInflowH1) :
    ‖convection2DBilin u‖ ≤ 1 * ‖u‖ := by
  rw [norm_convection2DBilin_apply, one_mul]
  exact TransportInflowH1.norm_advL_le_norm u

/-- Operator norm bound `‖convection2DBilin‖ ≤ 1`. -/
theorem norm_convection2DBilin_le_one : ‖convection2DBilin‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  exact convection2DBilin_upper_bound u

/-- Trial inf–sup stability `convection2DBilin.SatisfiesInfSupWith (1 / Real.sqrt 5)`. -/
theorem convection2DBilin_satisfiesInfSupWith :
    convection2DBilin.SatisfiesInfSupWith (1 / Real.sqrt 5) := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨by positivity, fun u ↦ ?_⟩
  rw [norm_convection2DBilin_apply]
  exact TransportInflowH1.one_div_sqrt_five_mul_norm_le_norm_advL u

/-- Adjoint nondegeneracy of `convection2DBilin` on `UnitSquareL2`. -/
theorem convection2DBilin_isAdjointNondegenerate :
    convection2DBilin.IsAdjointNondegenerate := by
  rw [ContinuousLinearMap.isAdjointNondegenerate_iff]
  intro v hv
  exact TransportInflowH1.eq_zero_of_inner_advL_eq_zero v fun u ↦ by
    simpa [convection2DBilin_apply] using hv u

/-- Pointwise identification of the trial-to-test operator of `convection2DBilin` with the PDE
operator `TransportInflowH1.advL`. -/
@[grind =]
theorem trialToTest_convection2DBilin_apply (u : TransportInflowH1) :
    trialToTest convection2DBilin u = TransportInflowH1.advL u := by
  refine (eq_trialToTest_of_inner (b := convection2DBilin) (u := u)
    (w := TransportInflowH1.advL u) fun v ↦ ?_).symm
  rw [convection2DBilin_apply]

/-- Operator identification `trialToTest convection2DBilin = TransportInflowH1.advL`. -/
theorem trialToTest_convection2DBilin :
    trialToTest convection2DBilin = TransportInflowH1.advL := by
  ext1 u
  exact trialToTest_convection2DBilin_apply u

/-- Nontriviality of the test Hilbert space `UnitSquareL2`. -/
theorem nontrivial_unitSquareL2 : Nontrivial UnitSquareL2 :=
  TransportInflowH1.valL_injective.nontrivial

/-- Two-sided residual–error equivalence for `convection2DBilin` around `pgSolution`:
`‖b u - l‖ ≤ ‖u - u*‖ ≤ √5 ‖b u - l‖`. -/
theorem convection2DBilin_residual_error_relation (l : StrongDual ℝ UnitSquareL2)
    (u : TransportInflowH1) :
    1 * ‖convection2DBilin u - l‖ ≤
        ‖u - pgSolution convection2DBilin convection2DBilin_satisfiesInfSupWith
          convection2DBilin_isAdjointNondegenerate l‖ ∧
      ‖u - pgSolution convection2DBilin convection2DBilin_satisfiesInfSupWith
          convection2DBilin_isAdjointNondegenerate l‖ ≤
        Real.sqrt 5 * ‖convection2DBilin u - l‖ := by
  have hrel := residual_error_relation convection2DBilin_satisfiesInfSupWith
    convection2DBilin_isAdjointNondegenerate zero_lt_one
    (fun w ↦ convection2DBilin_upper_bound w) l u
  simpa using hrel

/-- Evaluation formula for the normal bilinear form `trialToTestForm convection2DBilin`. -/
@[grind =]
theorem trialToTestForm_convection2DBilin_apply (u₁ u₂ : TransportInflowH1) :
    trialToTestForm convection2DBilin u₁ u₂ =
      ⟪TransportInflowH1.advL u₁, TransportInflowH1.advL u₂⟫_ℝ := by
  rw [trialToTestForm_apply, trialToTest_convection2DBilin_apply,
    trialToTest_convection2DBilin_apply]

/-- Coercivity of the normal bilinear form `trialToTestForm convection2DBilin`. -/
theorem isCoercive_trialToTestForm_convection2DBilin :
    IsCoercive (trialToTestForm convection2DBilin) :=
  isCoercive_trialToTestForm convection2DBilin convection2DBilin_satisfiesInfSupWith

end StrongFormulation

/-! ### 2. Parametric Exact Solution and Forcing for All `k : ℝ` -/

section ParametricSolution

/-- Parametric exact solution formula `u_k(x, y) = sin(k π x) sin(k π y)` on `ℝ²`. -/
def convection2DSolFun (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (k * Real.pi * p 0) * Real.sin (k * Real.pi * p 1)

/-- Definitional unfolding of `convection2DSolFun`. -/
lemma convection2DSolFun_def (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    convection2DSolFun k p = Real.sin (k * Real.pi * p 0) * Real.sin (k * Real.pi * p 1) := by
  rfl

/-- Parametric right-hand side function `f_k(x, y) = k π sin(k π (x + y))` on `ℝ²`. -/
def convection2DRHSFun (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (k * Real.pi) * Real.sin (k * Real.pi * (p 0 + p 1))

/-- Definitional unfolding of `convection2DRHSFun`. -/
lemma convection2DRHSFun_def (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    convection2DRHSFun k p = (k * Real.pi) * Real.sin (k * Real.pi * (p 0 + p 1)) := by
  rfl

/-- Analyticity (`ContDiff ℝ ⊤`) of `convection2DSolFun k` on `ℝ²`. -/
theorem contDiff_convection2DSolFun (k : ℝ) : ContDiff ℝ ⊤ (convection2DSolFun k) := by
  have h0 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  exact ((contDiff_const.mul h0).sin).mul ((contDiff_const.mul h1).sin)

/-- Continuous differentiability (`ContDiff ℝ 1`) of `convection2DSolFun k` on `ℝ²`. -/
theorem contDiff_one_convection2DSolFun (k : ℝ) : ContDiff ℝ 1 (convection2DSolFun k) :=
  (contDiff_convection2DSolFun k).of_le le_top

/-- Continuity of `convection2DRHSFun k` on `ℝ²`. -/
theorem continuous_convection2DRHSFun (k : ℝ) : Continuous (convection2DRHSFun k) := by
  have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul (h0.add h1)))

/-- Vanishing of `convection2DSolFun k` on the left inflow edge `x = 0`. -/
@[simp, grind =]
theorem convection2DSolFun_inflow_left (k y : ℝ) :
    convection2DSolFun k (EuclideanSpace.single 1 y) = 0 := by
  simp [convection2DSolFun_def]

/-- Vanishing of `convection2DSolFun k` on the bottom inflow edge `y = 0`. -/
@[simp, grind =]
theorem convection2DSolFun_inflow_bot (k x : ℝ) :
    convection2DSolFun k (EuclideanSpace.single 0 x) = 0 := by
  simp [convection2DSolFun_def]

/-- Exact Fréchet derivative of `convection2DSolFun k` at any `p : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_convection2DSolFun (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (convection2DSolFun k)
      ((Real.sin (k * Real.pi * p 0) * (Real.cos (k * Real.pi * p 1) * (k * Real.pi))) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 +
        (Real.sin (k * Real.pi * p 1) * (Real.cos (k * Real.pi * p 0) * (k * Real.pi))) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)
      p := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hp0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ k * Real.pi * q 0)
      ((k * Real.pi) • p0) p :=
    (p0.hasFDerivAt.const_mul (k * Real.pi)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [p0, mul_assoc])
  have hp1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ k * Real.pi * q 1)
      ((k * Real.pi) • p1) p :=
    (p1.hasFDerivAt.const_mul (k * Real.pi)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [p1, mul_assoc])
  have hs0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (k * Real.pi * q 0))
      ((Real.cos (k * Real.pi * p 0)) • ((k * Real.pi) • p0)) p := hp0.sin
  have hs1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (k * Real.pi * q 1))
      ((Real.cos (k * Real.pi * p 1)) • ((k * Real.pi) • p1)) p := hp1.sin
  refine (hs0.mul hs1).congr_fderiv ?_
  ext q
  simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, p0, p1]
  ring

/-- Exact directional derivative `HasLineDerivAt` of `convection2DSolFun k` along `advDir`:
`(∂_x + ∂_y) u_k(x, y) = k π sin(k π (x + y))`. -/
theorem hasLineDerivAt_convection2DSolFun (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasLineDerivAt ℝ (convection2DSolFun k) (convection2DRHSFun k p) p advDir := by
  have hlin := (hasFDerivAt_convection2DSolFun k p).hasLineDerivAt advDir
  refine hlin.congr_deriv ?_
  simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, advDir_apply_zero,
    advDir_apply_one, mul_one, convection2DRHSFun_def]
  have hadd : k * Real.pi * (p 0 + p 1) = k * Real.pi * p 0 + k * Real.pi * p 1 := by ring
  rw [hadd, Real.sin_add]
  ring

/-- Exact pointwise `lineDeriv` identity `lineDeriv ℝ (convection2DSolFun k) p advDir =
convection2DRHSFun k p`. -/
@[simp, grind =]
theorem lineDeriv_convection2DSolFun (k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lineDeriv ℝ (convection2DSolFun k) p advDir = convection2DRHSFun k p :=
  (hasLineDerivAt_convection2DSolFun k p).lineDeriv

/-- Embedding of `u_k(x, y) = sin(k π x) sin(k π y)` into `TransportInflowH1`. -/
def convection2DSol (k : ℝ) : TransportInflowH1 :=
  TransportInflowH1.ofContDiff (convection2DSolFun k) ((contDiff_convection2DSolFun k).of_le le_top)
    (fun y _ ↦ convection2DSolFun_inflow_left k y)
    (fun x _ ↦ convection2DSolFun_inflow_bot k x)

/-- Definitional unfolding of `convection2DSol`. -/
lemma convection2DSol_def (k : ℝ) :
    convection2DSol k =
      TransportInflowH1.ofContDiff (convection2DSolFun k)
        ((contDiff_convection2DSolFun k).of_le le_top)
        (fun y _ ↦ convection2DSolFun_inflow_left k y)
        (fun x _ ↦ convection2DSolFun_inflow_bot k x) := by
  rfl

/-- Almost-everywhere value representative of `convection2DSol k` on `UnitSquare`. -/
theorem valL_convection2DSol_ae (k : ℝ) :
    (TransportInflowH1.valL (convection2DSol k) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
      convection2DSolFun k :=
  TransportInflowH1.valL_ofContDiff_ae (convection2DSolFun k)
    ((contDiff_convection2DSolFun k).of_le le_top)
    (fun y _ ↦ convection2DSolFun_inflow_left k y)
    (fun x _ ↦ convection2DSolFun_inflow_bot k x)

/-- Exact `UnitSquareL2` class of the value component `TransportInflowH1.valL (convection2DSol k)`.
-/
theorem valL_convection2DSol (k : ℝ) :
    TransportInflowH1.valL (convection2DSol k) =
      (memLp_unitSquare_of_continuous (contDiff_convection2DSolFun k).continuous).toLp
        (convection2DSolFun k) :=
  TransportInflowH1.valL_ofContDiff (convection2DSolFun k)
    ((contDiff_convection2DSolFun k).of_le le_top)
    (fun y _ ↦ convection2DSolFun_inflow_left k y)
    (fun x _ ↦ convection2DSolFun_inflow_bot k x)

/-- The parametric forcing function `f_k(x, y) = k π sin(k π (x + y))` as an element of
`UnitSquareL2`. -/
def convection2DRHSL2 (k : ℝ) : UnitSquareL2 :=
  (memLp_unitSquare_of_continuous (continuous_convection2DRHSFun k)).toLp (convection2DRHSFun k)

/-- Definitional unfolding of `convection2DRHSL2`. -/
lemma convection2DRHSL2_def (k : ℝ) :
    convection2DRHSL2 k =
      (memLp_unitSquare_of_continuous (continuous_convection2DRHSFun k)).toLp
        (convection2DRHSFun k) := by
  rfl

/-- Almost-everywhere representative of `convection2DRHSL2 k` on `UnitSquare`. -/
theorem convection2DRHSL2_ae (k : ℝ) :
    (convection2DRHSL2 k : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
      convection2DRHSFun k :=
  (memLp_unitSquare_of_continuous (continuous_convection2DRHSFun k)).coeFn_toLp

/-- Parametric right-hand side functional `l_k(v) = ∫_Ω k π sin(k π (x + y)) v` in
`StrongDual ℝ UnitSquareL2`. -/
def convection2DRHS (k : ℝ) : StrongDual ℝ UnitSquareL2 :=
  innerSL ℝ (convection2DRHSL2 k)

/-- Definitional unfolding of `convection2DRHS`. -/
lemma convection2DRHS_def (k : ℝ) :
    convection2DRHS k = innerSL ℝ (convection2DRHSL2 k) := by
  rfl

/-- Evaluation formula `convection2DRHS k v = ⟪convection2DRHSL2 k, v⟫_ℝ`. -/
@[simp, grind =]
lemma convection2DRHS_apply (k : ℝ) (v : UnitSquareL2) :
    convection2DRHS k v = ⟪convection2DRHSL2 k, v⟫_ℝ := by
  rfl

/-- Integral representation of `convection2DRHS k` over `UnitSquare = (0, 1) × (0, 1)`.
-/
theorem convection2DRHS_eq_integral (k : ℝ) (v : UnitSquareL2) :
    convection2DRHS k v =
      ∫ p in (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))),
        convection2DRHSFun k p * (v : EuclideanSpace ℝ (Fin 2) → ℝ) p := by
  rw [convection2DRHS_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [convection2DRHSL2_ae k] with p hp
  simp [hp, RCLike.inner_apply, mul_comm]

/-- Exact PDE operator action `TransportInflowH1.advL (convection2DSol k) = convection2DRHSL2 k`
in `UnitSquareL2`. -/
theorem advL_convection2DSol (k : ℝ) :
    TransportInflowH1.advL (convection2DSol k) = convection2DRHSL2 k := by
  rw [convection2DSol_def, TransportInflowH1.advL_ofContDiff, convection2DRHSL2_def]
  exact MemLp.toLp_congr _ _ (ae_of_all _ fun p ↦ lineDeriv_convection2DSolFun k p)

/-- Explicit `.toLp` form of `TransportInflowH1.advL (convection2DSol k)`. -/
theorem advL_convection2DSol_eq_toLp (k : ℝ) :
    TransportInflowH1.advL (convection2DSol k) =
      (memLp_unitSquare_of_continuous (continuous_convection2DRHSFun k)).toLp
        (convection2DRHSFun k) := by
  rw [advL_convection2DSol, convection2DRHSL2_def]

/-- Almost-everywhere PDE action `(∂_x + ∂_y) (convection2DSol k) = f_k` on `UnitSquare`. -/
theorem advL_convection2DSol_ae (k : ℝ) :
    (TransportInflowH1.advL (convection2DSol k) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
      convection2DRHSFun k := by
  rw [advL_convection2DSol]
  exact convection2DRHSL2_ae k

/-- Operator equation `convection2DBilin (convection2DSol k) = convection2DRHS k` for all
`k : ℝ`. -/
theorem convection2DBilin_convection2DSol (k : ℝ) :
    convection2DBilin (convection2DSol k) = convection2DRHS k := by
  ext v
  rw [convection2DBilin_apply, advL_convection2DSol, convection2DRHS_apply]

/-- Variational identity `convection2DBilin (convection2DSol k) v = convection2DRHS k v` for all
`k : ℝ` and `v : UnitSquareL2`. -/
theorem convection2DBilin_convection2DSol_apply (k : ℝ) (v : UnitSquareL2) :
    convection2DBilin (convection2DSol k) v = convection2DRHS k v := by
  rw [convection2DBilin_convection2DSol]

/-- Exact Petrov–Galerkin solution identity `pgSolution ... (convection2DRHS k) =
convection2DSol k` for all `k : ℝ`. -/
theorem pgSolution_convection2DRHS (k : ℝ) :
    pgSolution convection2DBilin convection2DBilin_satisfiesInfSupWith
        convection2DBilin_isAdjointNondegenerate (convection2DRHS k) =
      convection2DSol k :=
  (eq_pgSolution convection2DBilin_satisfiesInfSupWith convection2DBilin_isAdjointNondegenerate
    (convection2DBilin_convection2DSol k)).symm

/-- Exact optimal test function `trialToTest convection2DBilin (convection2DSol k) =
convection2DRHSL2 k` for all `k : ℝ`. -/
theorem trialToTest_convection2DSol (k : ℝ) :
    trialToTest convection2DBilin (convection2DSol k) = convection2DRHSL2 k := by
  rw [trialToTest_convection2DBilin_apply, advL_convection2DSol]

/-- Explicit `.toLp` form of `trialToTest convection2DBilin (convection2DSol k)`. -/
theorem trialToTest_convection2DSol_eq_toLp (k : ℝ) :
    trialToTest convection2DBilin (convection2DSol k) =
      (memLp_unitSquare_of_continuous (continuous_convection2DRHSFun k)).toLp
        (convection2DRHSFun k) := by
  rw [trialToTest_convection2DSol, convection2DRHSL2_def]

/-- Almost-everywhere identity for the optimal test function of `convection2DSol k` on
`UnitSquare`. -/
theorem trialToTest_convection2DSol_ae (k : ℝ) :
    (trialToTest convection2DBilin (convection2DSol k) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
      convection2DRHSFun k := by
  rw [trialToTest_convection2DSol]
  exact convection2DRHSL2_ae k

/-- Least-squares formula for the generalized Ritz functional of the strong 2D convection form:
`genRitzFunctional convection2DBilin (convection2DRHS k) u =
(1 / 2) * ‖advL u - convection2DRHSL2 k‖ ^ 2 - (1 / 2) * ‖convection2DRHSL2 k‖ ^ 2`. -/
theorem genRitzFunctional_convection2DBilin_eq (k : ℝ) (u : TransportInflowH1) :
    genRitzFunctional convection2DBilin (convection2DRHS k) u =
      (1 / 2 : ℝ) * ‖TransportInflowH1.advL u - convection2DRHSL2 k‖ ^ 2 -
        (1 / 2 : ℝ) * ‖convection2DRHSL2 k‖ ^ 2 := by
  rw [genRitzFunctional_apply, trialToTest_convection2DBilin_apply, convection2DRHS_apply,
    real_inner_comm, norm_sub_sq_real]
  ring

/-- Quadratic residual energy gap for `genRitzFunctional convection2DBilin (convection2DRHS k)`
around `convection2DSol k`. -/
theorem genRitzFunctional_convection2DBilin_sub (k : ℝ) (u : TransportInflowH1) :
    genRitzFunctional convection2DBilin (convection2DRHS k) u -
        genRitzFunctional convection2DBilin (convection2DRHS k) (convection2DSol k) =
      (1 / 2 : ℝ) * ‖convection2DBilin u - convection2DRHS k‖ ^ 2 :=
  genRitzFunctional_sub_eq_of_apply_eq (convection2DBilin_convection2DSol k) u

/-- Global minimizer characterization of `convection2DSol k` for
`genRitzFunctional convection2DBilin (convection2DRHS k)`. -/
theorem isMinOn_genRitzFunctional_convection2DBilin_iff (k : ℝ) (u : TransportInflowH1) :
    IsMinOn (genRitzFunctional convection2DBilin (convection2DRHS k)) Set.univ u ↔
      u = convection2DSol k := by
  rw [isMinOn_genRitzFunctional_iff convection2DBilin_satisfiesInfSupWith
    convection2DBilin_isAdjointNondegenerate, pgSolution_convection2DRHS]

/-- Existence and uniqueness of the global minimizer of
`genRitzFunctional convection2DBilin (convection2DRHS k)` over `TransportInflowH1`. -/
theorem existsUnique_isMinOn_genRitzFunctional_convection2DBilin (k : ℝ) :
    ∃! u : TransportInflowH1,
      IsMinOn (genRitzFunctional convection2DBilin (convection2DRHS k)) Set.univ u :=
  existsUnique_isMinOn_genRitzFunctional convection2DBilin convection2DBilin_satisfiesInfSupWith
    convection2DBilin_isAdjointNondegenerate (convection2DRHS k)

/-- Saddle-point min–max optimality characterization of `convection2DSol k` for
`convection2DBilin` with forcing `convection2DRHS k`. -/
theorem isMinOn_saddleJ_convection2DBilin_iff (k : ℝ) (u : TransportInflowH1) :
    IsMinOn (fun w : TransportInflowH1 ↦
        sSup ((saddleJ convection2DBilin (convection2DRHS k) w) '' Metric.sphere 0 1))
      Set.univ u ↔ u = convection2DSol k := by
  let _ := nontrivial_unitSquareL2
  rw [isMinOn_sSup_sphere_saddleJ_iff convection2DBilin_satisfiesInfSupWith
    convection2DBilin_isAdjointNondegenerate, pgSolution_convection2DRHS]

/-- Double Ritz fixed-point property at `(convection2DSol k, TransportInflowH1.advL)` for any
operator set `M` containing `TransportInflowH1.advL`. -/
theorem doubleRitz_convection2D_fixedPoint (k : ℝ)
    {M : Set (TransportInflowH1 → UnitSquareL2)}
    (hM : (TransportInflowH1.advL : TransportInflowH1 → UnitSquareL2) ∈ M) :
    IsMinOn (fun τ : TransportInflowH1 → UnitSquareL2 ↦
        innerRitzFunctional convection2DBilin (convection2DSol k) (τ (convection2DSol k)))
      M TransportInflowH1.advL ∧
      IsMinOn (fun w : TransportInflowH1 ↦
        ritzFunctional (convection2DRHS k) (TransportInflowH1.advL w))
        Set.univ (convection2DSol k) := by
  have hatt : ∃ τ ∈ M, τ (pgSolution convection2DBilin convection2DBilin_satisfiesInfSupWith
        convection2DBilin_isAdjointNondegenerate (convection2DRHS k)) =
      trialToTest convection2DBilin (pgSolution convection2DBilin
        convection2DBilin_satisfiesInfSupWith convection2DBilin_isAdjointNondegenerate
        (convection2DRHS k)) :=
    ⟨TransportInflowH1.advL, hM, (trialToTest_convection2DBilin_apply _).symm⟩
  have hfp := doubleRitz_fixedPoint_of_pgSolution convection2DBilin_satisfiesInfSupWith
    convection2DBilin_isAdjointNondegenerate (convection2DRHS k) hatt hM
    (trialToTest_convection2DBilin_apply _).symm
  rw [pgSolution_convection2DRHS] at hfp
  exact hfp.2

/-- Exact fixed-point equivalence at `TransportInflowH1.advL ∈ M`: `(u, TransportInflowH1.advL)`
is a simultaneous inner–outer minimizer of the Double Ritz loop if and only if
`u = convection2DSol k`. -/
theorem doubleRitz_convection2D_fixedPoint_iff (k : ℝ)
    {M : Set (TransportInflowH1 → UnitSquareL2)}
    (hM : (TransportInflowH1.advL : TransportInflowH1 → UnitSquareL2) ∈ M)
    (u : TransportInflowH1) :
    (IsMinOn (fun τ : TransportInflowH1 → UnitSquareL2 ↦
        innerRitzFunctional convection2DBilin u (τ u)) M TransportInflowH1.advL ∧
      IsMinOn (fun w : TransportInflowH1 ↦
        ritzFunctional (convection2DRHS k) (TransportInflowH1.advL w)) Set.univ u) ↔
      u = convection2DSol k := by
  have htrial : (trialToTest convection2DBilin : TransportInflowH1 → UnitSquareL2) ∈ M := by
    simpa only [trialToTest_convection2DBilin] using hM
  have hiff := doubleRitz_fixedPoint_trialToTest_iff convection2DBilin_satisfiesInfSupWith
    convection2DBilin_isAdjointNondegenerate (convection2DRHS k) htrial u
  simpa only [trialToTest_convection2DBilin, pgSolution_convection2DRHS] using hiff

/-- Unconditional Double Ritz fixed-point property over `M = Set.univ` at
`(convection2DSol k, TransportInflowH1.advL)`. -/
theorem doubleRitz_convection2D_fixedPoint_univ (k : ℝ) :
    IsMinOn (fun τ : TransportInflowH1 → UnitSquareL2 ↦
        innerRitzFunctional convection2DBilin (convection2DSol k) (τ (convection2DSol k)))
      Set.univ TransportInflowH1.advL ∧
      IsMinOn (fun w : TransportInflowH1 ↦
        ritzFunctional (convection2DRHS k) (TransportInflowH1.advL w))
        Set.univ (convection2DSol k) :=
  doubleRitz_convection2D_fixedPoint k (Set.mem_univ _)

end ParametricSolution

/-! ### 3. Specialization `k = 3 / 2`, Non-Degeneracy, and Figure 16 Caption Discrepancy -/

section SpecializationAndErratum3

/-- Specialization of `convection2DSolFun` at `k = 3 / 2`:
`sin(3π x / 2) * sin(3π y / 2)`. -/
theorem convection2DSolFun_three_halves (p : EuclideanSpace ℝ (Fin 2)) :
    convection2DSolFun (3 / 2) p =
      Real.sin (3 * Real.pi * p 0 / 2) * Real.sin (3 * Real.pi * p 1 / 2) := by
  rw [convection2DSolFun_def]
  congr 1 <;> ring_nf

/-- Specialization of `convection2DRHSFun` at `k = 3 / 2`:
`(3π / 2) * sin(3π (x + y) / 2)`. -/
theorem convection2DRHSFun_three_halves (p : EuclideanSpace ℝ (Fin 2)) :
    convection2DRHSFun (3 / 2) p =
      (3 * Real.pi / 2) * Real.sin (3 * Real.pi * (p 0 + p 1) / 2) := by
  rw [convection2DRHSFun_def]
  ring_nf

/-- Almost-everywhere formula for the exact optimal test function at `k = 3 / 2`:
`Tu* = (3π / 2) sin(3π (x + y) / 2)`. -/
theorem trialToTest_convection2DSol_three_halves_ae :
    (trialToTest convection2DBilin (convection2DSol (3 / 2)) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ (3 * Real.pi / 2) * Real.sin (3 * Real.pi * (p 0 + p 1) / 2) := by
  filter_upwards [trialToTest_convection2DSol_ae (3 / 2)] with p hp
  rw [hp, convection2DRHSFun_three_halves]

/-- Exact Petrov–Galerkin solution specialization at `k = 3 / 2`. -/
theorem pgSolution_convection2DRHS_three_halves :
    pgSolution convection2DBilin convection2DBilin_satisfiesInfSupWith
        convection2DBilin_isAdjointNondegenerate (convection2DRHS (3 / 2)) =
      convection2DSol (3 / 2) :=
  pgSolution_convection2DRHS (3 / 2)

/-- The counterexample point `p₀ = (1 / 3, 1 / 3)` in `(0, 1) × (0, 1)`. -/
def erratum3Point : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 / 3) + EuclideanSpace.single 1 (1 / 3)

/-- Definitional unfolding of `erratum3Point`. -/
lemma erratum3Point_def :
    erratum3Point = EuclideanSpace.single 0 (1 / 3) + EuclideanSpace.single 1 (1 / 3) := by
  rfl

/-- Zeroth coordinate `erratum3Point 0 = 1 / 3`. -/
@[grind =]
lemma erratum3Point_apply_zero : erratum3Point 0 = 1 / 3 := by
  simp [erratum3Point_def]

/-- First coordinate `erratum3Point 1 = 1 / 3`. -/
@[grind =]
lemma erratum3Point_apply_one : erratum3Point 1 = 1 / 3 := by
  simp [erratum3Point_def]

/-- `erratum3Point` lies in the open unit square `UnitSquare = (0, 1) × (0, 1)`. -/
theorem erratum3Point_mem_unitSquare : erratum3Point ∈ UnitSquare := by
  rw [mem_unitSquare_iff, erratum3Point_apply_zero, erratum3Point_apply_one]
  constructor <;> norm_num

private lemma ae_zero_and_mem_unitSquare_false_of_continuous {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : Continuous g) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ UnitSquare) (hgp : g p ≠ 0)
    (hae : g =ᵐ[volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))] 0) : False := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) ∩ {q | g q ≠ 0}
  have hU_open : IsOpen U := UnitSquare.isOpen.inter (isOpen_ne.preimage hg)
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨p, hp, hgp⟩
  have hU_le : volume U ≤ 0 := by
    have hae0 : volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) {q | g q ≠ 0} = 0 :=
      ae_iff.mp hae
    have hU_sub_unit : U ⊆ (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) := Set.inter_subset_left
    have hU_sub_ne : U ⊆ {q | g q ≠ 0} := Set.inter_subset_right
    calc volume U = volume (U ∩ (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))) := by
          rw [Set.inter_eq_left.mpr hU_sub_unit]
      _ = volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) U :=
          (Measure.restrict_apply hU_open.measurableSet).symm
      _ ≤ volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))) {q | g q ≠ 0} :=
          measure_mono hU_sub_ne
      _ = 0 := hae0
  exact hU_pos.not_ge hU_le

/-- Non-degeneracy: the exact solution `convection2DSol (3 / 2)` is nonzero in
`TransportInflowH1`. -/
theorem convection2DSol_three_halves_ne_zero : convection2DSol (3 / 2) ≠ 0 := by
  intro h0
  have hval0 : TransportInflowH1.valL (convection2DSol (3 / 2)) = 0 := by
    rw [h0, map_zero]
  have hae : convection2DSolFun (3 / 2) =ᵐ[
      volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
    filter_upwards [(valL_convection2DSol_ae (3 / 2)).symm,
      Lp.coeFn_zero ℝ 2 (volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))))] with
      p hp1 hp2
    rw [hp1, hval0]
    exact hp2
  have hval_pt : convection2DSolFun (3 / 2) erratum3Point = 1 := by
    rw [convection2DSolFun_three_halves, erratum3Point_apply_zero, erratum3Point_apply_one]
    have harg : 3 * Real.pi * (1 / 3 : ℝ) / 2 = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two, mul_one]
  exact ae_zero_and_mem_unitSquare_false_of_continuous
    (contDiff_convection2DSolFun (3 / 2)).continuous erratum3Point_mem_unitSquare
    (by rw [hval_pt]; norm_num) hae

/-- Non-degeneracy: the forcing functional `convection2DRHS (3 / 2)` is nonzero in
`StrongDual ℝ UnitSquareL2`. -/
theorem convection2DRHS_three_halves_ne_zero : convection2DRHS (3 / 2) ≠ 0 := by
  intro h0
  have hL2_zero : convection2DRHSL2 (3 / 2) = 0 := by
    apply (rieszOp UnitSquareL2).injective
    ext v
    rw [rieszOp_apply_apply, ← convection2DRHS_apply, h0, zero_apply, rieszOp_apply_apply,
      inner_zero_left]
  have hae : convection2DRHSFun (3 / 2) =ᵐ[
      volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
    filter_upwards [(convection2DRHSL2_ae (3 / 2)).symm,
      Lp.coeFn_zero ℝ 2 (volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2))))] with
      p hp1 hp2
    rw [hp1, hL2_zero]
    exact hp2
  let p₁ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (1 / 6) + EuclideanSpace.single 1 (1 / 6)
  have hp₁ : p₁ ∈ UnitSquare := by
    rw [mem_unitSquare_iff]
    simp only [p₁, PiLp.add_apply, PiLp.single_apply, Fin.isValue]
    constructor <;> norm_num
  have hp₁_val : convection2DRHSFun (3 / 2) p₁ = 3 * Real.pi / 2 := by
    rw [convection2DRHSFun_three_halves]
    have h0' : p₁ 0 = 1 / 6 := by simp [p₁]
    have h1' : p₁ 1 = 1 / 6 := by simp [p₁]
    have harg : 3 * Real.pi * (p₁ 0 + p₁ 1) / 2 = Real.pi / 2 := by
      rw [h0', h1']
      ring
    rw [harg, Real.sin_pi_div_two, mul_one]
  have hne : convection2DRHSFun (3 / 2) p₁ ≠ 0 := by
    rw [hp₁_val]
    positivity
  exact ae_zero_and_mem_unitSquare_false_of_continuous
    (continuous_convection2DRHSFun (3 / 2)) hp₁ hne hae

/-- **Pointwise optimal-test-function counterexample**: at `p₀ = (1 / 3, 1 / 3) ∈
UnitSquare`, the true optimal test function `(∂_x + ∂_y) u*(p₀) = (3π / 2) sin(3π(x + y) / 2)`
evaluates to `0`, whereas `(3π / 2) u*(p₀) = (3π / 2) sin(3π x / 2) sin(3π y / 2)` evaluates to
`3π / 2 ≠ 0`. -/
theorem erratum3_pointwise_counterexample :
    erratum3Point ∈ UnitSquare ∧
      convection2DRHSFun (3 / 2) erratum3Point = 0 ∧
      (3 * Real.pi / 2) * convection2DSolFun (3 / 2) erratum3Point = 3 * Real.pi / 2 ∧
      (3 * Real.pi / 2) * convection2DSolFun (3 / 2) erratum3Point ≠ 0 ∧
      convection2DRHSFun (3 / 2) erratum3Point ≠
        (3 * Real.pi / 2) * convection2DSolFun (3 / 2) erratum3Point := by
  have hrhs : convection2DRHSFun (3 / 2) erratum3Point = 0 := by
    rw [convection2DRHSFun_three_halves, erratum3Point_apply_zero, erratum3Point_apply_one]
    have harg : 3 * Real.pi * (1 / 3 + 1 / 3 : ℝ) / 2 = Real.pi := by ring
    rw [harg, Real.sin_pi, mul_zero]
  have hsol : (3 * Real.pi / 2) * convection2DSolFun (3 / 2) erratum3Point = 3 * Real.pi / 2 := by
    rw [convection2DSolFun_three_halves, erratum3Point_apply_zero, erratum3Point_apply_one]
    have harg : 3 * Real.pi * (1 / 3 : ℝ) / 2 = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two, mul_one, mul_one]
  have hsol_ne : (3 * Real.pi / 2) * convection2DSolFun (3 / 2) erratum3Point ≠ 0 := by
    rw [hsol]
    positivity
  refine ⟨erratum3Point_mem_unitSquare, hrhs, hsol, hsol_ne, ?_⟩
  rw [hrhs]
  exact hsol_ne.symm

/-- **Hilbert-space `L²(UnitSquare)` optimal-test-function counterexample**: in
`UnitSquareL2`, `trialToTest convection2DBilin (convection2DSol (3 / 2))` does not equal
`(3 * Real.pi / 2) • TransportInflowH1.valL (convection2DSol (3 / 2))`. -/
theorem erratum3_l2_counterexample :
    trialToTest convection2DBilin (convection2DSol (3 / 2)) ≠
      (3 * Real.pi / 2) • TransportInflowH1.valL (convection2DSol (3 / 2)) := by
  intro heq
  let d : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    convection2DRHSFun (3 / 2) p - (3 * Real.pi / 2) * convection2DSolFun (3 / 2) p
  have hd_cont : Continuous d :=
    (continuous_convection2DRHSFun (3 / 2)).sub
      (continuous_const.mul (contDiff_convection2DSolFun (3 / 2)).continuous)
  have hd_ae : d =ᵐ[volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
    let u₀ := convection2DSol (3 / 2)
    have hsmul_ae : ((3 * Real.pi / 2) • TransportInflowH1.valL u₀ : UnitSquareL2) =ᵐ[
          volume.restrict (UnitSquare : Set (EuclideanSpace ℝ (Fin 2)))]
        fun p ↦ (3 * Real.pi / 2) * convection2DSolFun (3 / 2) p := by
      filter_upwards [Lp.coeFn_smul (3 * Real.pi / 2) (TransportInflowH1.valL u₀),
        valL_convection2DSol_ae (3 / 2)] with p hp1 hp2
      rw [hp1, Pi.smul_apply, hp2, smul_eq_mul]
    filter_upwards [trialToTest_convection2DSol_ae (3 / 2), hsmul_ae] with p hp1 hp2
    have hpt : (trialToTest convection2DBilin u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) p =
        ((3 * Real.pi / 2) • TransportInflowH1.valL u₀ : UnitSquareL2) p := by
      rw [heq]
    dsimp only [d, Pi.zero_apply]
    linarith
  obtain ⟨hp0, hrhs0, hsol_val, hsol_ne, _⟩ := erratum3_pointwise_counterexample
  have hd_ne : d erratum3Point ≠ 0 := by
    dsimp only [d]
    rw [hrhs0, hsol_val, zero_sub, neg_ne_zero]
    exact hsol_val ▸ hsol_ne
  exact ae_zero_and_mem_unitSquare_false_of_continuous hd_cont hp0 hd_ne hd_ae

end SpecializationAndErratum3

end Papers.arxiv_2211_03627

end
