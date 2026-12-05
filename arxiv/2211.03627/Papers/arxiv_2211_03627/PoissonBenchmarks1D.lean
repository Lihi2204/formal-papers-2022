module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Uriarte, David Pardo, Ignacio Muga,
   Judit Muñoz-Matute, "A Deep Double Ritz Method (D$^2$RM) for solving Partial Differential
   Equations using Neural Networks", arXiv:2211.03627 (v1), https://arxiv.org/abs/2211.03627v1, DOI:
   https://doi.org/10.1016/j.cma.2023.115892. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2211_03627.AdjointRitz
public import Papers.arxiv_2211_03627.MinMaxInstability
public import Papers.arxiv_2211_03627.QuadratureLosses

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# One-Dimensional Poisson Variational Formulations and Smooth/Singular Benchmarks

This module formalizes Section 2.4 Example 1,
Section 5.1, and Section 5.2 of Carlos Uriarte, David Pardo,
Ignacio Muga, and Judit Muñoz-Matute, *A Deep Double Ritz Method (D²RM) for solving Partial
Differential Equations using Neural Networks* (`arXiv:2211.03627v1`,
`main.tex`, lines 273–288 and 494–770):

1. **Example 1 — Three variational formulations of 1D Poisson (`-u'' = f`, `u(0) = u(1) = 0`)**:
   explicit interval-integral bilinear forms, test inner products, `trialToTest` operator laws, and
   integration-by-parts derivations connecting strong (`U = DirichletH2`, `V = UnitIntervalL2`,
   `b(u, v) = ∫₀¹ (-u''(x)) v(x) dx`, `T u = -u''`), weak (`U = DirichletH10 = V`,
   `b(u, v) = ∫₀¹ u'(x) v'(x) dx`, `T u = u`), and ultraweak (`U = UnitIntervalL2`,
   `V = DirichletH2Lap` with `⟪v₁, v₂⟫ = ⟪-v₁'', -v₂''⟫_{L²}`, `b(u, v) = ∫₀¹ -u(x) v''(x) dx`,
   `-(T u)'' = u`) formulations.
2. **Section 5.1 — Quadratic benchmark (`f = -2`, `u*(x) = x(x - 1)`)**:
   genuine `DirichletH2` and `DirichletH10` lifts (`quadraticPoissonH2`, `quadraticPoissonH10`),
   strong identity `-u*'' = -2`, unique weak Petrov–Galerkin / DRM / WAN / D²RM optimality,
   Footnote 2 exact energy norm `‖u*‖_U = √3 / 3` (`‖u*‖_U² = 1 / 3`) and optimal Ritz value
   `-1 / 6`, and Appendix A WAN `testMaximizer` non-Lipschitz instability around `u*`.
3. **Section 5.2 — Parametric power benchmark (`u_α*(x) = x^α(x - 1)`)**:
   - *Sharp Sobolev threshold `α > 1 / 2` (eq. 612)*: `MemLp` membership of `powerPoissonFun α` and
     `powerPoissonDerivFun α`, weak line derivative `HasWeakLineDerivOn`, `DirichletH10` lift
     `powerPoissonH10 α hα` with zero endpoint traces, failure of `L²(0, 1)` derivative
     integrability for `0 < α ≤ 1 / 2` (including `α = 1 / 2`), full equivalence
     `(∃ u : DirichletH10, u =ᵐ u_α*) ↔ 1 / 2 < α` for all `α : ℝ`, and closed-form energy norm
     `‖powerPoissonH10 α hα‖ ^ 2 = α / ((2 * α - 1) * (2 * α + 1))`.
   - *Smooth regime `α ≥ 1` (Section 5.2.1)*: derivative boundedness on `(0, 1)` for `α ≥ 1`,
     right-hand limit `0` at `0⁺` for `α > 1`, `C^∞` `DirichletH2` lifts `natPowerPoissonH2 n hn`
     for integers `n ≥ 1` (including `n ∈ {2, 5, 10}` from Table 2) with classical polynomial
     `L²(0, 1)` forcing, and real `L²(0, 1)` second-derivative membership for `α > 3 / 2`.
   - *Singular regime `1 / 2 < α < 1` (Section 5.2.2)*: derivative blow-up `(u_α*)'(x) → -∞` as
     `x → 0⁺`, non-membership in `DirichletH2`, canonical distributional forcing
     `powerPoissonForcing α hα ∈ H⁻¹(0, 1) \ L²(0, 1)`, and exact rational optimal Ritz values
     `-15 / 22`, `-35 / 96`, and `-10 / 39` at `α = 3 / 5`, `7 / 10`, and `4 / 5` (`0.6, 0.7, 0.8`,
     matching `-0.6818`, `-0.3646`, and `-0.2564` on line 770).

## Main declarations

- **Example 1**: `strongBilin_negSecondDerivL_eq_intervalIntegral`,
  `trialToTest_strongBilin_negSecondDerivL`,
  `innerSL_dirichletH10_eq_intervalIntegral`,
  `trialToTest_innerSL_dirichletH10`,
  `ultraweakPoissonBilin_eq_intervalIntegral`,
  `ultraweakPoissonBilin_eq_intervalIntegral_secondDerivL`,
  `negSecondDerivL_trialToTest_ultraweakPoissonBilin`,
  `strongBilin_negSecondDerivL_eq_weak_dirichletH10`,
  `inner_dirichletH10_eq_ultraweakPoissonBilin`,
  `poisson1D_three_formulations_summary`.
- **Section 5.1**: `quadraticPoissonRHS`, `quadraticPoissonFun`,
  `quadraticPoissonH2`, `quadraticPoissonH10`,
  `negSecondDerivL_quadraticPoissonH2`, `pgSolution_quadraticPoissonRHS`,
  `trialToTest_quadraticPoissonH10`, `norm_sq_quadraticPoissonH10`,
  `norm_quadraticPoissonH10`, `ritzFunctional_quadraticPoissonH10`,
  `isMinOn_sSup_sphere_saddleJ_quadraticPoissonRHS_iff`,
  `doubleRitz_fixedPoint_quadraticPoissonRHS_iff`,
  `not_lipschitzOnWith_testMaximizer_quadraticPoissonRHS`.
- **Section 5.2**: `powerPoissonFun`, `powerPoissonDerivFun`,
  `hasWeakLineDerivOn_powerPoissonFun`, `memLp_powerPoissonDerivFun`,
  `not_memLp_powerPoissonDerivFun_of_le_half`,
  `not_memLp_powerPoissonDerivFun_half`,
  `powerPoissonH10`, `exists_dirichletH10_ae_eq_powerPoissonFun_iff`,
  `norm_sq_powerPoissonH10`, `powerPoissonForcing`,
  `pgSolution_powerPoissonForcing`, `ritzFunctional_powerPoissonH10`,
  `natPowerPoissonH2`, `natPowerPoissonRHS`,
  `tendsto_powerPoissonDerivFun_atBot`,
  `not_exists_dirichletH10Forcing_eq_powerPoissonForcing`,
  `ritzFunctional_powerPoissonH10_three_fifths`,
  `ritzFunctional_powerPoissonH10_seven_tenths`,
  `ritzFunctional_powerPoissonH10_four_fifths`.

## Source correspondence

- `main.tex`:
  - Section 2.4, Example 1 (`\label{Poisson's Equation}`, lines 273–288):
    Section 1 (`ExampleOnePoisson1D`).
  - Section 5.1 (`\label{section51}`, Footnote 2 on line 607, lines 494–608):
    Section 2 (`QuadraticBenchmark`).
  - Section 5.2 (`\label{section:Comparison of performances by approaches}`, eq. (612),
    Sections 5.2.1–5.2.2, Tables 2–3, lines 609–770): Section 3 (`ParametricPowerBenchmark`).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_03627

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace

local instance instIsFiniteMeasureΩ₁Poisson : IsFiniteMeasure (volume.restrict (Ω₁ : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

private lemma intervalIntegral_congr_ae_Ioo_bench {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]; exact integral_congr_ae h

private lemma dirichletH10ValueL_injective_bench : Function.Injective dirichletH10ValueL :=
  fun _ _ h ↦ DirichletH10.toW1p0_injective (Subtype.ext (TauCeti.W1p.ext_value (by simpa using h)))

/-! ### 1. Example 1: Three Variational Formulations of 1D Poisson (Section 2.4, lines 273–288) -/

section ExampleOnePoisson1D
/-- Identification of `strongBilin negSecondDerivL` with `dirichletStrongBilin`. -/
theorem strongBilin_negSecondDerivL_eq_dirichletStrongBilin :
    strongBilin negSecondDerivL = dirichletStrongBilin := by
  ext u v; rw [strongBilin_apply, dirichletStrongBilin_apply]
/-- **Strong formulation bilinear form**:
`b(u, v) = ∫₀¹ (-u''(x)) v(x) dx` on `DirichletH2 × UnitIntervalL2`. -/
theorem strongBilin_negSecondDerivL_eq_intervalIntegral (u : DirichletH2) (v : UnitIntervalL2) :
    strongBilin negSecondDerivL u v =
      ∫ x in (0 : ℝ)..1, (negSecondDerivL u : ℝ → ℝ) x * (v : ℝ → ℝ) x := by
  rw [strongBilin_apply, inner_unitIntervalL2_eq_intervalIntegral]
/-- Strong formulation bilinear form written explicitly via `secondDerivL`:
`b(u, v) = ∫₀¹ -u''(x) v(x) dx`. -/
theorem strongBilin_negSecondDerivL_eq_intervalIntegral_secondDerivL
    (u : DirichletH2) (v : UnitIntervalL2) :
    strongBilin negSecondDerivL u v =
      ∫ x in (0 : ℝ)..1, -(secondDerivL u : ℝ → ℝ) x * (v : ℝ → ℝ) x := by
  rw [strongBilin_negSecondDerivL_eq_intervalIntegral]
  refine intervalIntegral_congr_ae_Ioo_bench ?_
  filter_upwards [Lp.coeFn_neg (secondDerivL u)] with x hx
  rw [negSecondDerivL_apply, hx, Pi.neg_apply]
/-- **Strong formulation trial-to-test operator**:
`T u = -u''` (`negSecondDerivL u`) for every `u : DirichletH2`. -/
@[grind =] theorem trialToTest_strongBilin_negSecondDerivL (u : DirichletH2) :
    trialToTest (strongBilin negSecondDerivL) u = negSecondDerivL u :=
  trialToTest_strongBilin_apply negSecondDerivL u
/-- Strong variational characterization of `-u'' = f` in interval-integral form on
`DirichletH2 × UnitIntervalL2`. -/
theorem strongPoisson_variational_iff (f : UnitIntervalL2) (u : DirichletH2) :
    (∀ v : UnitIntervalL2,
      ∫ x in (0 : ℝ)..1, (negSecondDerivL u : ℝ → ℝ) x * (v : ℝ → ℝ) x =
        ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x * (v : ℝ → ℝ) x) ↔ negSecondDerivL u = f := by
  simp_rw [← inner_unitIntervalL2_eq_intervalIntegral]
  refine ⟨fun h ↦ sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp ?_), fun h _ ↦ by rw [h]⟩
  rw [inner_sub_left, h (negSecondDerivL u - f), sub_self]
/-- **Weak formulation bilinear form**:
`b(u, v) = ∫₀¹ u'(x) v'(x) dx` on `DirichletH10 × DirichletH10`. -/
theorem innerSL_dirichletH10_eq_intervalIntegral (u v : DirichletH10) :
    (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) u v =
      ∫ x in (0 : ℝ)..1, (dirichletH10DerivL u : ℝ → ℝ) x * (dirichletH10DerivL v : ℝ → ℝ) x := by
  rw [innerSL_apply_apply, DirichletH10.inner_eq_intervalIntegral, dirichletH10DerivL_apply,
    dirichletH10DerivL_apply]
/-- Interval-integral representation of `dirichletH10Forcing f v = ∫₀¹ f(x) v(x) dx`. -/
theorem dirichletH10Forcing_eq_intervalIntegral (f : UnitIntervalL2) (v : DirichletH10) :
    dirichletH10Forcing f v =
      ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x * (dirichletH10ValueL v : ℝ → ℝ) x := by
  rw [dirichletH10Forcing_apply, inner_unitIntervalL2_eq_intervalIntegral, dirichletH10ValueL_apply]
/-- **Weak formulation trial-to-test operator**:
`T u = u` for every `u : DirichletH10`. -/
@[grind =] theorem trialToTest_innerSL_dirichletH10 (u : DirichletH10) :
    trialToTest (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) u = u :=
  trialToTest_innerSL_apply u
/-- **First integration by parts**:
passing one derivative from `u : DirichletH2` to `v : DirichletH10` turns the strong bilinear form
into the weak gradient form. -/
theorem strongBilin_negSecondDerivL_eq_weak_dirichletH10 (u : DirichletH2) (v : DirichletH10) :
    strongBilin negSecondDerivL u (dirichletH10ValueL v) =
      (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) (dirichletH2ToH10L u) v := by
  rw [strongBilin_apply, dirichletH10ValueL_apply, innerSL_apply_apply,
    inner_negSecondDerivL_value_eq_inner_dirichletH10]
/-- **Ultraweak formulation bilinear form**:
`b(u, v) = ∫₀¹ u(x) (-v''(x)) dx` on `UnitIntervalL2 × DirichletH2Lap`. -/
theorem ultraweakPoissonBilin_eq_intervalIntegral (u : UnitIntervalL2) (v : DirichletH2Lap) :
    ultraweakPoissonBilin u v =
      ∫ x in (0 : ℝ)..1, (u : ℝ → ℝ) x * (negSecondDerivL v.toDirichletH2 : ℝ → ℝ) x := by
  rw [ultraweakPoissonBilin_apply, inner_unitIntervalL2_eq_intervalIntegral]
/-- Ultraweak formulation bilinear form written explicitly via `secondDerivL`:
`b(u, v) = ∫₀¹ -u(x) v''(x) dx`. -/
theorem ultraweakPoissonBilin_eq_intervalIntegral_secondDerivL
    (u : UnitIntervalL2) (v : DirichletH2Lap) :
    ultraweakPoissonBilin u v =
      ∫ x in (0 : ℝ)..1, -(u : ℝ → ℝ) x * (secondDerivL v.toDirichletH2 : ℝ → ℝ) x := by
  rw [ultraweakPoissonBilin_eq_intervalIntegral]
  refine intervalIntegral_congr_ae_Ioo_bench ?_
  filter_upwards [Lp.coeFn_neg (secondDerivL v.toDirichletH2)] with x hx
  rw [negSecondDerivL_apply, hx, Pi.neg_apply]; ring
/-- Interval-integral representation of `ultraweakPoissonForcing f v = ∫₀¹ f(x) v(x) dx`. -/
theorem ultraweakPoissonForcing_eq_intervalIntegral (f : UnitIntervalL2) (v : DirichletH2Lap) :
    ultraweakPoissonForcing f v =
      ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x * (h2ValueL v.toDirichletH2 : ℝ → ℝ) x := by
  rw [ultraweakPoissonForcing_apply, inner_unitIntervalL2_eq_intervalIntegral]
/-- **Ultraweak formulation trial-to-test operator**:
`-(T u)'' = u` (`negSecondDerivL (trialToTest ultraweakPoissonBilin u).toDirichletH2 = u`) for
every `u : UnitIntervalL2`. -/
@[grind =] theorem negSecondDerivL_trialToTest_ultraweakPoissonBilin (u : UnitIntervalL2) :
    negSecondDerivL (trialToTest ultraweakPoissonBilin u).toDirichletH2 = u := by
  have horth : ∀ w : UnitIntervalL2,
      ⟪negSecondDerivL (trialToTest ultraweakPoissonBilin u).toDirichletH2 - u, w⟫_ℝ = 0 := by
    intro w
    let v : DirichletH2Lap := negSecondDerivLIso.symm w
    have hv : negSecondDerivL v.toDirichletH2 = w := by
      rw [← negSecondDerivLIso_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [inner_sub_left, ← hv, ← DirichletH2Lap.inner_eq, trialToTest_inner,
      ultraweakPoissonBilin_apply, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp (horth _))
/-- **Second integration by parts**:
passing the remaining derivative from `u : DirichletH10` to `v : DirichletH2Lap` turns the weak
form into the ultraweak bilinear form. -/
theorem inner_dirichletH10_eq_ultraweakPoissonBilin (u : DirichletH10) (v : DirichletH2Lap) :
    ⟪u, dirichletH2ToH10L v.toDirichletH2⟫_ℝ =
      ultraweakPoissonBilin (dirichletH10ValueL u) v := by
  rw [real_inner_comm, ← inner_negSecondDerivL_value_eq_inner_dirichletH10,
    ← dirichletH10ValueL_apply, real_inner_comm, ultraweakPoissonBilin_apply]
/-- **Two-fold integration by parts**:
passing both derivatives from `u : DirichletH2` to `v : DirichletH2Lap` turns the strong form into
the ultraweak form. -/
theorem strongBilin_negSecondDerivL_eq_ultraweakPoissonBilin
    (u : DirichletH2) (v : DirichletH2Lap) :
    strongBilin negSecondDerivL u (h2ValueL v.toDirichletH2) =
      ultraweakPoissonBilin (h2ValueL u) v := by
  rw [strongBilin_apply, ultraweakPoissonBilin_apply, inner_negSecondDerivL_value_comm]
/-- **Three-formulation synthesis for 1D Dirichlet Poisson**:
for every `f : UnitIntervalL2`, the strong (`DirichletH2 × UnitIntervalL2`), weak
(`DirichletH10 × DirichletH10`), and ultraweak (`UnitIntervalL2 × DirichletH2Lap`) variational
formulations of `-u'' = f`, `u(0) = u(1) = 0` satisfy their respective interval-integral formulas,
test inner-product laws, trial-to-test identities (`T u = -u''`, `T u = u`, `-(T u)'' = u`), and
mutually consistent `pgSolution`s in `L²(0, 1)`. -/
theorem poisson1D_three_formulations_summary (f : UnitIntervalL2) :
    (∀ (u : DirichletH2) (v : UnitIntervalL2),
      strongBilin negSecondDerivL u v =
        ∫ x in (0 : ℝ)..1, (negSecondDerivL u : ℝ → ℝ) x * (v : ℝ → ℝ) x ∧
      trialToTest (strongBilin negSecondDerivL) u = negSecondDerivL u) ∧
    (∀ u v : DirichletH10,
      (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) u v =
        ∫ x in (0 : ℝ)..1, (dirichletH10DerivL u : ℝ → ℝ) x * (dirichletH10DerivL v : ℝ → ℝ) x ∧
      ⟪u, v⟫_ℝ = (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) u v ∧
      trialToTest (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) u = u) ∧
    (∀ (u : UnitIntervalL2) (v₁ v₂ : DirichletH2Lap),
      ultraweakPoissonBilin u v₁ =
        ∫ x in (0 : ℝ)..1, (u : ℝ → ℝ) x * (negSecondDerivL v₁.toDirichletH2 : ℝ → ℝ) x ∧
      ⟪v₁, v₂⟫_ℝ = ⟪negSecondDerivL v₁.toDirichletH2, negSecondDerivL v₂.toDirichletH2⟫_ℝ ∧
      negSecondDerivL (trialToTest ultraweakPoissonBilin u).toDirichletH2 = u) ∧
    (let uWeak := pgSolution (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
        (satisfiesInfSupWith_innerSL DirichletH10) (isAdjointNondegenerate_innerSL DirichletH10)
        (dirichletH10Forcing f)
      let uUltra := pgSolution ultraweakPoissonBilin satisfiesInfSupWith_ultraweakPoissonBilin
        isAdjointNondegenerate_ultraweakPoissonBilin (ultraweakPoissonForcing f)
      h2ValueL (pgSolution (strongBilin negSecondDerivL)
          (satisfiesInfSupWith_strongBilin (inv_pos.mpr (Real.sqrt_pos.mpr
            (by norm_num : (0 : ℝ) < 17))) inv_sqrt17_mul_norm_le_norm_negSecondDerivL)
          (isAdjointNondegenerate_strongBilin_of_surjective surjective_negSecondDerivL)
          (innerSL ℝ f)) = dirichletH10ValueL uWeak ∧
        dirichletH10ValueL uWeak = uUltra) :=
  ⟨fun u v ↦ ⟨strongBilin_negSecondDerivL_eq_intervalIntegral u v,
      trialToTest_strongBilin_negSecondDerivL u⟩,
    fun u v ↦ ⟨innerSL_dirichletH10_eq_intervalIntegral u v, rfl,
      trialToTest_innerSL_dirichletH10 u⟩,
    fun u v₁ v₂ ↦ ⟨ultraweakPoissonBilin_eq_intervalIntegral u v₁,
      DirichletH2Lap.inner_eq v₁ v₂, negSecondDerivL_trialToTest_ultraweakPoissonBilin u⟩,
    poisson1D_strong_weak_ultraweak_agree f⟩
end ExampleOnePoisson1D

/-! ### 2. Section 5.1: Quadratic Benchmark `f = -2`, `u*(x) = x(x - 1)` (lines 494–608) -/

section QuadraticBenchmark
/-- Constant forcing `f = -2` in `UnitIntervalL2 = L²(0, 1)`. -/
def quadraticPoissonRHS : UnitIntervalL2 :=
  Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (-2 : ℝ)
lemma quadraticPoissonRHS_def :
    quadraticPoissonRHS = Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (-2 : ℝ) := by rfl
/-- Almost everywhere on `(0, 1)`, `quadraticPoissonRHS` equals `-2`. -/
theorem quadraticPoissonRHS_ae :
    (quadraticPoissonRHS : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (-2 : ℝ) := by
  rw [quadraticPoissonRHS_def]; exact Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (-2 : ℝ)
/-- Analytic quadratic solution function `u*(x) = x(x - 1)` of `-u'' = -2`, `u(0) = u(1) = 0`. -/
def quadraticPoissonFun (x : ℝ) : ℝ := x * (x - 1)
lemma quadraticPoissonFun_def (x : ℝ) : quadraticPoissonFun x = x * (x - 1) := by rfl
@[simp, grind =] lemma quadraticPoissonFun_apply (x : ℝ) :
    quadraticPoissonFun x = x * (x - 1) := by rfl
lemma quadraticPoissonFun_zero : quadraticPoissonFun 0 = 0 := by simp
lemma quadraticPoissonFun_one : quadraticPoissonFun 1 = 0 := by simp
/-- Smoothness (`ContDiff ℝ ⊤`) of `quadraticPoissonFun`. -/
theorem contDiff_quadraticPoissonFun : ContDiff ℝ ⊤ quadraticPoissonFun :=
  contDiff_id.mul (contDiff_id.sub contDiff_const)
/-- Exact first derivative `HasDerivAt quadraticPoissonFun (2 * x - 1) x`. -/
theorem hasDerivAt_quadraticPoissonFun (x : ℝ) :
    HasDerivAt quadraticPoissonFun (2 * x - 1) x :=
  ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).sub_const 1)).congr_deriv (by ring)
/-- Pointwise first derivative `deriv quadraticPoissonFun x = 2 * x - 1`. -/
theorem deriv_quadraticPoissonFun (x : ℝ) : deriv quadraticPoissonFun x = 2 * x - 1 :=
  (hasDerivAt_quadraticPoissonFun x).deriv
/-- Pointwise second derivative `iteratedDeriv 2 quadraticPoissonFun x = 2`. -/
theorem iteratedDeriv_two_quadraticPoissonFun (x : ℝ) :
    iteratedDeriv 2 quadraticPoissonFun x = 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_quadraticPoissonFun]
  exact ((((hasDerivAt_id' x).const_mul 2).sub_const 1).congr_deriv (by ring)).deriv
/-- Lift of `quadraticPoissonFun` into `DirichletH2 = H²(0, 1) ∩ H¹₀(0, 1)`. -/
def quadraticPoissonH2 : DirichletH2 :=
  contDiffOnIccToDirichletH2 quadraticPoissonFun
    (contDiff_quadraticPoissonFun.of_le le_top).contDiffOn
    quadraticPoissonFun_zero quadraticPoissonFun_one
lemma quadraticPoissonH2_def :
    quadraticPoissonH2 = contDiffOnIccToDirichletH2 quadraticPoissonFun
      (contDiff_quadraticPoissonFun.of_le le_top).contDiffOn
      quadraticPoissonFun_zero quadraticPoissonFun_one := by rfl
/-- Lift of `quadraticPoissonFun` into `DirichletH10 = H¹₀(0, 1)`. -/
def quadraticPoissonH10 : DirichletH10 :=
  contDiffOnIccToDirichletH10 quadraticPoissonFun
    (contDiff_quadraticPoissonFun.of_le le_top).contDiffOn
    quadraticPoissonFun_zero quadraticPoissonFun_one
lemma quadraticPoissonH10_def :
    quadraticPoissonH10 = contDiffOnIccToDirichletH10 quadraticPoissonFun
      (contDiff_quadraticPoissonFun.of_le le_top).contDiffOn
      quadraticPoissonFun_zero quadraticPoissonFun_one := by rfl
/-- Compatibility of the `DirichletH2` and `DirichletH10` lifts of `quadraticPoissonFun`. -/
@[grind =] theorem dirichletH2ToH10L_quadraticPoissonH2 :
    dirichletH2ToH10L quadraticPoissonH2 = quadraticPoissonH10 := by
  rw [quadraticPoissonH2_def, quadraticPoissonH10_def]
  exact dirichletH2ToH10L_contDiffOnIcc _ _ _ _
/-- Continuous evaluation of `quadraticPoissonH10` on `[0, 1]`. -/
@[grind =] theorem dirichletH10EvalAt_quadraticPoissonH10 (t : Icc (0 : ℝ) 1) :
    dirichletH10EvalAt t quadraticPoissonH10 = t.1 * (t.1 - 1) := by
  rw [quadraticPoissonH10_def, dirichletH10EvalAt_contDiffOnIcc, quadraticPoissonFun_apply]
/-- Almost-everywhere value formula for `quadraticPoissonH10`. -/
theorem dirichletH10ValueL_quadraticPoissonH10_ae :
    (dirichletH10ValueL quadraticPoissonH10 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      quadraticPoissonFun := by
  rw [quadraticPoissonH10_def]; exact dirichletH10ValueL_contDiffOnIcc_ae _ _ _ _
/-- Almost-everywhere weak derivative formula `(quadraticPoissonH10)'(x) = 2x - 1`. -/
theorem dirichletH10DerivL_quadraticPoissonH10_ae :
    (dirichletH10DerivL quadraticPoissonH10 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ 2 * x - 1 := by
  rw [quadraticPoissonH10_def]
  filter_upwards [dirichletH10DerivL_contDiffOnIcc_ae quadraticPoissonFun
    (contDiff_quadraticPoissonFun.of_le le_top).contDiffOn
    quadraticPoissonFun_zero quadraticPoissonFun_one] with x hx
  rw [hx, deriv_quadraticPoissonFun]
/-- **Strong PDE identity**: `-u*'' = -2` in `L²(0, 1)`. -/
@[grind =] theorem negSecondDerivL_quadraticPoissonH2 :
    negSecondDerivL quadraticPoissonH2 = quadraticPoissonRHS := by
  apply Lp.ext; rw [quadraticPoissonH2_def]
  filter_upwards [negSecondDerivL_contDiffOnIcc_ae quadraticPoissonFun
    (contDiff_quadraticPoissonFun.of_le le_top).contDiffOn
    quadraticPoissonFun_zero quadraticPoissonFun_one, quadraticPoissonRHS_ae] with x hx1 hx2
  rw [hx1, iteratedDeriv_two_quadraticPoissonFun, hx2]
/-- Inverse Laplacian identity `negSecondDerivCLE.symm quadraticPoissonRHS = quadraticPoissonH2`. -/
@[grind =] theorem negSecondDerivCLE_symm_quadraticPoissonRHS :
    negSecondDerivCLE.symm quadraticPoissonRHS = quadraticPoissonH2 := by
  apply negSecondDerivCLE.injective
  rw [negSecondDerivCLE.apply_symm_apply, negSecondDerivCLE_apply,
    negSecondDerivL_quadraticPoissonH2]
/-- **Unique weak Petrov–Galerkin solution**: on `DirichletH10` with
forcing `dirichletH10Forcing quadraticPoissonRHS`, `pgSolution` equals `quadraticPoissonH10`. -/
theorem pgSolution_quadraticPoissonRHS :
    pgSolution (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
      (satisfiesInfSupWith_innerSL DirichletH10) (isAdjointNondegenerate_innerSL DirichletH10)
      (dirichletH10Forcing quadraticPoissonRHS) = quadraticPoissonH10 := by
  rw [(weakPoisson_solution_eq_dirichletH2ToH10L quadraticPoissonRHS).1,
    negSecondDerivCLE_symm_quadraticPoissonRHS, dirichletH2ToH10L_quadraticPoissonH2]
/-- Riesz representative identity `(rieszOp DirichletH10).symm (dirichletH10Forcing
quadraticPoissonRHS) = quadraticPoissonH10`. -/
theorem rieszOp_symm_quadraticPoissonRHS :
    (rieszOp DirichletH10).symm (dirichletH10Forcing quadraticPoissonRHS) =
      quadraticPoissonH10 := by
  rw [← pgSolution_innerSL (satisfiesInfSupWith_innerSL DirichletH10)
    (isAdjointNondegenerate_innerSL DirichletH10), pgSolution_quadraticPoissonRHS]
/-- **Optimal test function**: `T u* = u*` on `DirichletH10`. -/
@[grind =] theorem trialToTest_quadraticPoissonH10 :
    trialToTest (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) quadraticPoissonH10 =
      quadraticPoissonH10 :=
  trialToTest_innerSL_apply quadraticPoissonH10
/-- **DRM unique global minimizer**: `u` minimizes
`ritzFunctional (dirichletH10Forcing quadraticPoissonRHS)` over `DirichletH10` iff
`u = quadraticPoissonH10`. -/
theorem isMinOn_ritzFunctional_quadraticPoissonRHS_iff (u : DirichletH10) :
    IsMinOn (ritzFunctional (dirichletH10Forcing quadraticPoissonRHS)) Set.univ u ↔
      u = quadraticPoissonH10 := by
  rw [isMinOn_ritzFunctional_iff, rieszOp_symm_quadraticPoissonRHS]
/-- **GDRM unique global minimizer**: `u` minimizes `genRitzFunctional` on
`DirichletH10` with forcing `dirichletH10Forcing quadraticPoissonRHS` iff
`u = quadraticPoissonH10`. -/
theorem isMinOn_genRitzFunctional_quadraticPoissonRHS_iff (u : DirichletH10) :
    IsMinOn (genRitzFunctional (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
        (dirichletH10Forcing quadraticPoissonRHS)) Set.univ u ↔
      u = quadraticPoissonH10 := by
  rw [isMinOn_genRitzFunctional_iff (satisfiesInfSupWith_innerSL DirichletH10)
    (isAdjointNondegenerate_innerSL DirichletH10), pgSolution_quadraticPoissonRHS]
/-- **WAN min–max saddle-point optimality**: `u` minimizes the unit-sphere supremum
of `saddleJ` for `quadraticPoissonRHS` iff `u = quadraticPoissonH10`. -/
theorem isMinOn_sSup_sphere_saddleJ_quadraticPoissonRHS_iff (u : DirichletH10) :
    IsMinOn (fun w : DirichletH10 ↦ sSup ((saddleJ
        (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
        (dirichletH10Forcing quadraticPoissonRHS) w) '' Metric.sphere 0 1)) Set.univ u ↔
      u = quadraticPoissonH10 := by
  rw [isMinOn_sSup_sphere_saddleJ_iff (satisfiesInfSupWith_innerSL DirichletH10)
    (isAdjointNondegenerate_innerSL DirichletH10), pgSolution_quadraticPoissonRHS]
/-- **D²RM fixed-point characterization**: when `(trialToTest (innerSL ℝ) :
DirichletH10 → DirichletH10) ∈ M`, `(u, trialToTest (innerSL ℝ))` is a simultaneous inner–outer
Double Ritz minimizer iff `u = quadraticPoissonH10`. -/
theorem doubleRitz_fixedPoint_quadraticPoissonRHS_iff {M : Set (DirichletH10 → DirichletH10)}
    (hM : (trialToTest (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) :
      DirichletH10 → DirichletH10) ∈ M) (u : DirichletH10) :
    (IsMinOn (fun τ' : DirichletH10 → DirichletH10 ↦
        innerRitzFunctional (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) u (τ' u)) M
        (trialToTest (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)) ∧
      IsMinOn (fun w : DirichletH10 ↦ ritzFunctional (dirichletH10Forcing quadraticPoissonRHS)
        (trialToTest (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) w)) Set.univ u) ↔
      u = quadraticPoissonH10 := by
  rw [doubleRitz_fixedPoint_trialToTest_iff (satisfiesInfSupWith_innerSL DirichletH10)
    (isAdjointNondegenerate_innerSL DirichletH10) (dirichletH10Forcing quadraticPoissonRHS) hM u,
    pgSolution_quadraticPoissonRHS]
/-- **Squared energy norm**:
`‖quadraticPoissonH10‖ ^ 2 = ∫₀¹ (2x - 1)² dx = 1 / 3`. -/
theorem norm_sq_quadraticPoissonH10 : ‖quadraticPoissonH10‖ ^ 2 = 1 / 3 := by
  rw [← real_inner_self_eq_norm_sq, DirichletH10.inner_eq_intervalIntegral]
  have hint : ∫ x in (0 : ℝ)..1,
      TauCeti.W1p.gradient (quadraticPoissonH10.toW1p0 : TauCeti.W1p volume Ω₁ 2) x *
        TauCeti.W1p.gradient (quadraticPoissonH10.toW1p0 : TauCeti.W1p volume Ω₁ 2) x =
      ∫ x in (0 : ℝ)..1, (2 * x - 1) ^ 2 := by
    refine intervalIntegral_congr_ae_Ioo_bench ?_
    filter_upwards [dirichletH10DerivL_quadraticPoissonH10_ae] with x hx
    rw [dirichletH10DerivL_apply] at hx; rw [hx, sq]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (2 * t - 1) ^ 3 / 6) ((2 * x - 1) ^ 2) x := fun x _ ↦
    (((((hasDerivAt_id' x).const_mul 2).sub_const 1).pow 3).div_const 6).congr_deriv (by ring)
  have hi : IntervalIntegrable (fun x : ℝ ↦ (2 * x - 1) ^ 2) volume 0 1 :=
    (((continuous_const.mul continuous_id').sub continuous_const).pow 2).intervalIntegrable 0 1
  rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; norm_num
/-- **Exact energy norm**:
`‖quadraticPoissonH10‖ = √3 / 3`. -/
theorem norm_quadraticPoissonH10 : ‖quadraticPoissonH10‖ = Real.sqrt 3 / 3 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_quadraticPoissonH10, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
/-- Non-degeneracy `quadraticPoissonH10 ≠ 0`. -/
theorem quadraticPoissonH10_ne_zero : quadraticPoissonH10 ≠ 0 := fun h0 ↦ by
  have hn := norm_sq_quadraticPoissonH10; rw [h0, norm_zero] at hn; norm_num at hn
/-- **Optimal Ritz value**:
`ritzFunctional (dirichletH10Forcing quadraticPoissonRHS) quadraticPoissonH10 = -1 / 6`. -/
theorem ritzFunctional_quadraticPoissonH10 :
    ritzFunctional (dirichletH10Forcing quadraticPoissonRHS)
      quadraticPoissonH10 = -(1 / 6 : ℝ) := by
  have hnorm : ‖dirichletH10Forcing quadraticPoissonRHS‖ = ‖quadraticPoissonH10‖ := by
    rw [← norm_rieszOp_symm, rieszOp_symm_quadraticPoissonRHS]
  rw [← rieszOp_symm_quadraticPoissonRHS, ritzFunctional_rieszOp_symm, hnorm,
    norm_sq_quadraticPoissonH10]; norm_num
/-- Optimal generalized Ritz value `genRitzFunctional ... quadraticPoissonH10 = -1 / 6`. -/
theorem genRitzFunctional_quadraticPoissonH10 :
    genRitzFunctional (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
      (dirichletH10Forcing quadraticPoissonRHS) quadraticPoissonH10 = -(1 / 6 : ℝ) := by
  rw [genRitzFunctional_innerSL, ritzFunctional_quadraticPoissonH10]
/-- **WAN test-maximizer instability**:
`testMaximizer (innerSL ℝ) (dirichletH10Forcing quadraticPoissonRHS)` fails `LipschitzOnWith C` on
`{u : DirichletH10 | u ≠ quadraticPoissonH10}` for every `C : NNReal`. -/
theorem not_lipschitzOnWith_testMaximizer_quadraticPoissonRHS (C : NNReal) :
    ¬ LipschitzOnWith C
      (testMaximizer (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
        (dirichletH10Forcing quadraticPoissonRHS))
      {u : DirichletH10 | u ≠ quadraticPoissonH10} := by
  rw [← pgSolution_quadraticPoissonRHS]
  exact not_lipschitzOnWith_testMaximizer (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
    (satisfiesInfSupWith_innerSL DirichletH10) (isAdjointNondegenerate_innerSL DirichletH10)
    (dirichletH10Forcing quadraticPoissonRHS) C
/-- Local failure of Lipschitz continuity of `testMaximizer` on every punctured ball
`Metric.ball quadraticPoissonH10 δ \ {quadraticPoissonH10}` (`δ > 0`). -/
theorem not_lipschitzOnWith_ball_punctured_testMaximizer_quadraticPoissonRHS {δ : ℝ} (hδ : 0 < δ)
    (C : NNReal) :
    ¬ LipschitzOnWith C
      (testMaximizer (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
        (dirichletH10Forcing quadraticPoissonRHS))
      (Metric.ball quadraticPoissonH10 δ \ {quadraticPoissonH10}) := by
  rw [← pgSolution_quadraticPoissonRHS]
  exact not_lipschitzOnWith_ball_punctured_testMaximizer
    (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
    (satisfiesInfSupWith_innerSL DirichletH10) (isAdjointNondegenerate_innerSL DirichletH10)
    (dirichletH10Forcing quadraticPoissonRHS) hδ C
/-- Non-uniqueness of unit-sphere WAN test maximizers at `quadraticPoissonH10`. -/
theorem exists_ne_sphere_maximizers_quadraticPoissonRHS :
    ∃ v₁ v₂ : DirichletH10, v₁ ≠ v₂ ∧
      v₁ ∈ Metric.sphere (0 : DirichletH10) 1 ∧ v₂ ∈ Metric.sphere (0 : DirichletH10) 1 ∧
      IsMaxOn (saddleJ (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
        (dirichletH10Forcing quadraticPoissonRHS) quadraticPoissonH10)
        (Metric.sphere (0 : DirichletH10) 1) v₁ ∧
      IsMaxOn (saddleJ (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
        (dirichletH10Forcing quadraticPoissonRHS) quadraticPoissonH10)
        (Metric.sphere (0 : DirichletH10) 1) v₂ := by
  obtain ⟨v₁, v₂, hne, hv₁, hv₂, -, -, hm₁, hm₂⟩ :=
    exists_ne_sphere_maximizers_pgSolution (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
      (satisfiesInfSupWith_innerSL DirichletH10) (isAdjointNondegenerate_innerSL DirichletH10)
      (dirichletH10Forcing quadraticPoissonRHS)
  rw [pgSolution_quadraticPoissonRHS] at hm₁ hm₂
  exact ⟨v₁, v₂, hne, hv₁, hv₂, hm₁, hm₂⟩
end QuadraticBenchmark

/-! ### 3. Section 5.2: Parametric Power Benchmark `u_α*(x) = x^α(x - 1)` (lines 609–770) -/

section ParametricPowerBenchmark

/-! #### 3.1 Parametric Family, Sharp `α > 1 / 2` Threshold, and Closed-Form Energy Norm -/

/-- Parametric exact solution function `u_α*(x) = x^α(x - 1)` (`eq. 612`). -/
def powerPoissonFun (α x : ℝ) : ℝ := x ^ α * (x - 1)
lemma powerPoissonFun_def (α x : ℝ) : powerPoissonFun α x = x ^ α * (x - 1) := by rfl
@[simp, grind =] lemma powerPoissonFun_apply (α x : ℝ) :
    powerPoissonFun α x = x ^ α * (x - 1) := by rfl
/-- Pointwise derivative function `(u_α*)'(x) = (α + 1) x^α - α x^(α - 1)` on `(0, 1)`. -/
def powerPoissonDerivFun (α x : ℝ) : ℝ := (α + 1) * x ^ α - α * x ^ (α - 1)
lemma powerPoissonDerivFun_def (α x : ℝ) :
    powerPoissonDerivFun α x = (α + 1) * x ^ α - α * x ^ (α - 1) := by rfl
@[simp, grind =] lemma powerPoissonDerivFun_apply (α x : ℝ) :
    powerPoissonDerivFun α x = (α + 1) * x ^ α - α * x ^ (α - 1) := by rfl
/-- Right-endpoint vanishing `powerPoissonFun α 1 = 0` for every `α : ℝ`. -/
@[grind =] theorem powerPoissonFun_one (α : ℝ) : powerPoissonFun α 1 = 0 := by simp
/-- Left-endpoint vanishing `powerPoissonFun α 0 = 0` whenever `α ≠ 0`. -/
theorem powerPoissonFun_zero_of_ne_zero {α : ℝ} (hα : α ≠ 0) : powerPoissonFun α 0 = 0 := by
  simp [Real.zero_rpow hα]
/-- At `α = 0`, `powerPoissonFun 0 0 = -1 ≠ 0` (left Dirichlet boundary condition fails). -/
@[grind =] theorem powerPoissonFun_zero_zero : powerPoissonFun 0 0 = -1 := by simp
/-- Exact equality `powerPoissonFun 1 = quadraticPoissonFun` on `ℝ`. -/
theorem powerPoissonFun_one_eq : powerPoissonFun 1 = quadraticPoissonFun := by ext x; simp
/-- Continuity of `powerPoissonFun α` on `ℝ` whenever `0 ≤ α`. -/
theorem continuous_powerPoissonFun {α : ℝ} (hα : 0 ≤ α) : Continuous (powerPoissonFun α) :=
  (Real.continuous_rpow_const hα).mul (continuous_id.sub continuous_const)
/-- Classical derivative `HasDerivAt (powerPoissonFun α) (powerPoissonDerivFun α x) x` at `x > 0`.
-/
theorem hasDerivAt_powerPoissonFun {α x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerPoissonFun α) (powerPoissonDerivFun α x) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * x ^ (α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd2 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hmul : x ^ (α - 1) * x = x ^ α := by
    calc x ^ (α - 1) * x = x ^ (α - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ (α - 1 + 1) := (Real.rpow_add hx (α - 1) 1).symm
      _ = x ^ α := by ring_nf
  exact (hd1.mul hd2 : HasDerivAt (powerPoissonFun α) _ x).congr_deriv (by
    calc α * x ^ (α - 1) * (x - 1) + x ^ α * 1
        = α * (x ^ (α - 1) * x) - α * x ^ (α - 1) + x ^ α := by ring
      _ = (α + 1) * x ^ α - α * x ^ (α - 1) := by rw [hmul]; ring)
/-- Pointwise derivative `deriv (powerPoissonFun α) x = powerPoissonDerivFun α x` for `x > 0`. -/
theorem deriv_powerPoissonFun {α x : ℝ} (hx : 0 < x) :
    deriv (powerPoissonFun α) x = powerPoissonDerivFun α x :=
  (hasDerivAt_powerPoissonFun hx).deriv
/-- Weak line derivative `TauCeti.HasWeakLineDerivOn volume Ω₁ (powerPoissonFun α)
(powerPoissonDerivFun α) 1` on `Ω₁ = (0, 1)` for every `α : ℝ`. -/
theorem hasWeakLineDerivOn_powerPoissonFun (α : ℝ) :
    TauCeti.HasWeakLineDerivOn volume Ω₁ (powerPoissonFun α) (powerPoissonDerivFun α) 1 := by
  have hc0 : ContinuousOn (powerPoissonFun α) (Ioo 0 1) :=
    ((continuousOn_id' (Ioo (0 : ℝ) 1)).rpow_const fun _ hx ↦ Or.inl hx.1.ne').mul
      (continuousOn_id.sub continuousOn_const)
  have hc1 : ContinuousOn (powerPoissonDerivFun α) (Ioo 0 1) :=
    (continuousOn_const.mul ((continuousOn_id' (Ioo (0 : ℝ) 1)).rpow_const fun _ hx ↦
      Or.inl hx.1.ne')).sub
      (continuousOn_const.mul ((continuousOn_id' (Ioo (0 : ℝ) 1)).rpow_const fun _ hx ↦
        Or.inl hx.1.ne'))
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hc0.locallyIntegrableOn measurableSet_Ioo)
    (hc1.locallyIntegrableOn measurableSet_Ioo) fun x hx ↦ ?_
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hasDerivAt_powerPoissonFun hx.1).hasFDerivAt.hasLineDerivAt (1 : ℝ)
/-- Sharp `L²(0, 1)` integrability characterization of real powers `x ↦ x^r`:
`MemLp (fun x ↦ x ^ r) 2 (volume.restrict (Ioo 0 1)) ↔ -1 / 2 < r`. -/
theorem memLp_Ioo_rpow_two_iff {r : ℝ} :
    MemLp (fun x : ℝ ↦ x ^ r) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↔ -1 / 2 < r := by
  have haesm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ r) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((continuousOn_id' (Ioo (0 : ℝ) 1)).rpow_const fun _ hx ↦
      Or.inl hx.1.ne').aestronglyMeasurable measurableSet_Ioo
  rw [memLp_two_iff_integrable_sq haesm]
  have hcongr : IntegrableOn (fun x : ℝ ↦ (x ^ r) ^ 2) (Ioo 0 1) volume ↔
      IntegrableOn (fun x : ℝ ↦ x ^ (2 * r)) (Ioo 0 1) volume :=
    integrableOn_congr_fun (fun x hx ↦ by rw [sq, ← Real.rpow_add hx.1, two_mul]) measurableSet_Ioo
  change IntegrableOn (fun x : ℝ ↦ (x ^ r) ^ 2) (Ioo 0 1) volume ↔ -1 / 2 < r
  rw [hcongr, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- `L²(0, 1)` membership of `powerPoissonFun α` whenever `-1 / 2 < α`. -/
theorem memLp_powerPoissonFun_of_gt_neg_half {α : ℝ} (hα : -1 / 2 < α) :
    MemLp (powerPoissonFun α) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ((memLp_Ioo_rpow_two_iff.mpr (by linarith : -1 / 2 < α + 1)).sub
    (memLp_Ioo_rpow_two_iff.mpr hα)).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Pi.sub_apply, powerPoissonFun_apply]; rw [Real.rpow_add hx.1 α 1, Real.rpow_one]; ring
/-- `L²(0, 1)` membership of `powerPoissonFun α` for `1 / 2 < α`. -/
theorem memLp_powerPoissonFun {α : ℝ} (hα : 1 / 2 < α) :
    MemLp (powerPoissonFun α) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_powerPoissonFun_of_gt_neg_half (by linarith)
/-- `L²(0, 1)` membership of `powerPoissonDerivFun α` for `1 / 2 < α`. -/
theorem memLp_powerPoissonDerivFun {α : ℝ} (hα : 1 / 2 < α) :
    MemLp (powerPoissonDerivFun α) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ((memLp_Ioo_rpow_two_iff.mpr (by linarith)).const_mul (α + 1)).sub
    ((memLp_Ioo_rpow_two_iff.mpr (by linarith)).const_mul α)
/-- Failure of `L²(0, 1)` integrability of `powerPoissonFun α` when `α ≤ -1 / 2`. -/
theorem not_memLp_powerPoissonFun_of_le_neg_half {α : ℝ} (hα : α ≤ -1 / 2) :
    ¬ MemLp (powerPoissonFun α) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  intro hmem
  have hint_full : IntegrableOn (fun x : ℝ ↦ powerPoissonFun α x ^ 2) (Ioo 0 1) volume :=
    (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hint_half : IntegrableOn (fun x : ℝ ↦ powerPoissonFun α x ^ 2) (Ioo 0 (1 / 2)) volume :=
    hint_full.mono_set (Ioo_subset_Ioo_right (by norm_num))
  have hrpow_half : IntegrableOn (fun x : ℝ ↦ x ^ (2 * α)) (Ioo 0 (1 / 2)) volume := by
    refine (hint_half.const_mul 4).mono'
      (((continuousOn_id' (Ioo (0 : ℝ) (1 / 2))).rpow_const fun _ hx ↦
        Or.inl hx.1.ne').aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), powerPoissonFun_apply, mul_pow, sq,
      ← Real.rpow_add hx.1, ← two_mul]
    have hpos : 0 ≤ x ^ (2 * α) := Real.rpow_nonneg hx.1.le _
    have hxm1 : (1 / 4 : ℝ) ≤ (x - 1) ^ 2 := by nlinarith [hx.2]
    nlinarith
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp
    hrpow_half]
/-- **Sharpness of `α > 1 / 2` for derivative `L²(0, 1)` membership**: for every
`α ∈ (-1 / 2, 1 / 2]` with `α ≠ 0`, `powerPoissonDerivFun α` is not in `L²(0, 1)`. -/
theorem not_memLp_powerPoissonDerivFun {α : ℝ} (hα_gt : -1 / 2 < α) (hα_le : α ≤ 1 / 2)
    (hα_ne : α ≠ 0) :
    ¬ MemLp (powerPoissonDerivFun α) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  intro hmem
  have h1 : MemLp (fun x : ℝ ↦ (α + 1) * x ^ α) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_Ioo_rpow_two_iff.mpr hα_gt).const_mul (α + 1)
  have hsub : MemLp (fun x : ℝ ↦ α * x ^ (α - 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hfun : (fun x : ℝ ↦ α * x ^ (α - 1)) =
        fun x ↦ (α + 1) * x ^ α - powerPoissonDerivFun α x := by ext x; simp
    exact hfun ▸ h1.sub hmem
  have hrpow : MemLp (fun x : ℝ ↦ x ^ (α - 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hfun : (fun x : ℝ ↦ x ^ (α - 1)) = fun x ↦ α⁻¹ * (α * x ^ (α - 1)) := by
      ext x; rw [← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]
    exact hfun ▸ hsub.const_mul α⁻¹
  linarith [memLp_Ioo_rpow_two_iff.mp hrpow]
/-- **Sharpness for `0 < α ≤ 1 / 2`**: `powerPoissonDerivFun α ∉ L²(0, 1)`. -/
theorem not_memLp_powerPoissonDerivFun_of_le_half {α : ℝ} (hα0 : 0 < α) (hα_le : α ≤ 1 / 2) :
    ¬ MemLp (powerPoissonDerivFun α) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  not_memLp_powerPoissonDerivFun (by linarith) hα_le hα0.ne'
/-- **Critical endpoint sharpness at `α = 1 / 2`**: `powerPoissonDerivFun (1 / 2) ∉ L²(0, 1)`. -/
theorem not_memLp_powerPoissonDerivFun_half :
    ¬ MemLp (powerPoissonDerivFun (1 / 2)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  not_memLp_powerPoissonDerivFun_of_le_half (by norm_num) le_rfl
/-- Lift of `powerPoissonFun α` into `TauCeti.W1p volume Ω₁ 2` for `1 / 2 < α`. -/
def powerPoissonW1p (α : ℝ) (hα : 1 / 2 < α) : TauCeti.W1p volume Ω₁ 2 :=
  let hu := memLp_powerPoissonFun hα
  let hg := memLp_powerPoissonDerivFun hα
  TauCeti.W1p.mk (hu.toLp (powerPoissonFun α)) (hg.toLp (powerPoissonDerivFun α)) (by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := (hasWeakLineDerivOn_powerPoissonFun α).smul_direction v
    simp only [smul_eq_mul, mul_one] at hsmul
    refine (hsmul.congr_ae hu.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
    rw [hx])
/-- Almost-everywhere value formula for `powerPoissonW1p α hα`. -/
theorem value_powerPoissonW1p_ae (α : ℝ) (hα : 1 / 2 < α) :
    (TauCeti.W1p.value (powerPoissonW1p α hα) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      powerPoissonFun α := by
  rw [powerPoissonW1p, TauCeti.W1p.value_mk]; exact (memLp_powerPoissonFun hα).coeFn_toLp
/-- Almost-everywhere weak gradient formula for `powerPoissonW1p α hα`. -/
theorem gradient_powerPoissonW1p_ae (α : ℝ) (hα : 1 / 2 < α) :
    (TauCeti.W1p.gradient (powerPoissonW1p α hα) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      powerPoissonDerivFun α := by
  rw [powerPoissonW1p, TauCeti.W1p.gradient_mk]; exact (memLp_powerPoissonDerivFun hα).coeFn_toLp
/-- Continuous interval representative of `powerPoissonW1p α hα` on `[0, 1]`. -/
@[grind =] theorem intervalRepresentativeL_powerPoissonW1p (α : ℝ) (hα : 1 / 2 < α)
    (t : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (powerPoissonW1p α hα) t =
      powerPoissonFun α t.1 := by
  let gc : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun s ↦ powerPoissonFun α s.1,
    (continuous_powerPoissonFun (by linarith)).continuousOn.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one (powerPoissonW1p α hα) = gc := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ gc]
    filter_upwards [value_powerPoissonW1p_ae α hα, ae_restrict_mem measurableSet_Ioo] with x hx hmx
    change TauCeti.W1p.value (powerPoissonW1p α hα) x =
      powerPoissonFun α (projIcc 0 1 zero_le_one x)
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmx)]; exact hx
  rw [hrep]; rfl
/-- Zero endpoint traces `(u_α*(0), u_α*(1)) = (0, 0)` of `powerPoissonW1p α hα`. -/
@[grind =] theorem intervalTraceL_powerPoissonW1p (α : ℝ) (hα : 1 / 2 < α) :
    TauCeti.W1p.intervalTraceL zero_lt_one (powerPoissonW1p α hα) = (0, 0) := by
  rw [TauCeti.W1p.intervalTraceL_apply]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [intervalRepresentativeL_powerPoissonW1p]
    exact powerPoissonFun_zero_of_ne_zero (by linarith)
  · rw [intervalRepresentativeL_powerPoissonW1p]; exact powerPoissonFun_one α
/-- **Parametric `DirichletH10` solution `u_α*(x) = x^α(x - 1)` (`eq. 612`)** for `1 / 2 < α`. -/
def powerPoissonH10 (α : ℝ) (hα : 1 / 2 < α) : DirichletH10 :=
  ⟨⟨powerPoissonW1p α hα, by
    change powerPoissonW1p α hα ∈ TauCeti.w1p0Submodule volume Ω₁ 2
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one,
      intervalTraceL_powerPoissonW1p]; rfl⟩⟩
lemma powerPoissonH10_toW1p (α : ℝ) (hα : 1 / 2 < α) :
    ((powerPoissonH10 α hα).toW1p0 : TauCeti.W1p volume Ω₁ 2) = powerPoissonW1p α hα := by rfl
/-- Almost-everywhere value formula `(dirichletH10ValueL (powerPoissonH10 α hα)) =ᵐ powerPoissonFun
α` on `(0, 1)`. -/
theorem dirichletH10ValueL_powerPoissonH10_ae (α : ℝ) (hα : 1 / 2 < α) :
    (dirichletH10ValueL (powerPoissonH10 α hα) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      powerPoissonFun α := by
  rw [dirichletH10ValueL_apply, powerPoissonH10_toW1p]; exact value_powerPoissonW1p_ae α hα
/-- Almost-everywhere weak derivative formula `(dirichletH10DerivL (powerPoissonH10 α hα)) =ᵐ
powerPoissonDerivFun α` on `(0, 1)`. -/
theorem dirichletH10DerivL_powerPoissonH10_ae (α : ℝ) (hα : 1 / 2 < α) :
    (dirichletH10DerivL (powerPoissonH10 α hα) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      powerPoissonDerivFun α := by
  rw [dirichletH10DerivL_apply, powerPoissonH10_toW1p]; exact gradient_powerPoissonW1p_ae α hα
/-- Continuous representative of `powerPoissonH10 α hα` on `[0, 1]` equals `powerPoissonFun α`. -/
@[grind =] theorem dirichletH10EvalAt_powerPoissonH10 (α : ℝ) (hα : 1 / 2 < α) (t : Icc (0 : ℝ) 1) :
    dirichletH10EvalAt t (powerPoissonH10 α hα) = powerPoissonFun α t.1 := by
  rw [dirichletH10EvalAt_apply, powerPoissonH10_toW1p, intervalRepresentativeL_powerPoissonW1p]
/-- At `α = 1`, `powerPoissonH10 1 _` coincides with `quadraticPoissonH10`. -/
theorem powerPoissonH10_one_eq_quadraticPoissonH10 (h1 : (1 / 2 : ℝ) < 1 := by norm_num) :
    powerPoissonH10 1 h1 = quadraticPoissonH10 := by
  apply dirichletH10ValueL_injective_bench; apply Lp.ext
  filter_upwards [dirichletH10ValueL_powerPoissonH10_ae 1 h1,
    dirichletH10ValueL_quadraticPoissonH10_ae] with x hx1 hx2
  rw [hx1, hx2, powerPoissonFun_one_eq]
/-- **Complete `H¹₀(0, 1)` threshold equivalence (`eq. 612`)**: for every `α : ℝ`, there exists
`u : DirichletH10` equal a.e. on `(0, 1)` to `powerPoissonFun α` if and only if `1 / 2 < α`. -/
theorem exists_dirichletH10_ae_eq_powerPoissonFun_iff (α : ℝ) :
    (∃ u : DirichletH10,
      (dirichletH10ValueL u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] powerPoissonFun α) ↔
      1 / 2 < α := by
  refine ⟨?_, fun hα ↦ ⟨powerPoissonH10 α hα, dirichletH10ValueL_powerPoissonH10_ae α hα⟩⟩
  rintro ⟨u, hu_ae⟩; by_contra hnot; push Not at hnot
  rcases le_or_gt α (-1 / 2) with hle_neg | hgt_neg
  · exact not_memLp_powerPoissonFun_of_le_neg_half hle_neg
      ((Lp.memLp (dirichletH10ValueL u)).ae_eq hu_ae)
  · rcases eq_or_ne α 0 with rfl | hne0
    · let gc : C(Icc (0 : ℝ) 1, ℝ) :=
        ⟨fun s ↦ s.1 - 1, (continuous_id.sub continuous_const).continuousOn.domRestrict⟩
      have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one
          (u.toW1p0 : TauCeti.W1p volume Ω₁ 2) = gc := by
        rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ gc]
        filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with x hx hmx
        rw [dirichletH10ValueL_apply] at hx
        rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmx), powerPoissonFun_apply,
          Real.rpow_zero, one_mul]; rfl
      have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.toW1p0.2
      rw [TauCeti.W1p.intervalTraceL_apply, hrep] at htr
      have htr0 : (0 : ℝ) - 1 = 0 := congrArg Prod.fst htr; norm_num at htr0
    · rw [dirichletH10ValueL_apply] at hu_ae
      have hw1 : TauCeti.HasWeakLineDerivOn volume Ω₁ (powerPoissonFun α)
          (dirichletH10DerivL u : ℝ → ℝ) 1 := by
        have hf := (TauCeti.hasWeakFDerivOn_iff.mp
          (TauCeti.W1p.hasWeakFDerivOn (u.toW1p0 : TauCeti.W1p volume Ω₁ 2)) 1).congr_ae hu_ae
        exact hf.congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp [dirichletH10DerivL_apply])
      exact not_memLp_powerPoissonDerivFun hgt_neg hnot hne0
        ((Lp.memLp (dirichletH10DerivL u)).ae_eq (hw1.ae_eq (hasWeakLineDerivOn_powerPoissonFun α)))
/-- **Closed-form squared energy norm**: for every `α > 1 / 2`,
`‖powerPoissonH10 α hα‖ ^ 2 = α / ((2 * α - 1) * (2 * α + 1))`. -/
theorem norm_sq_powerPoissonH10 (α : ℝ) (hα : 1 / 2 < α) :
    ‖powerPoissonH10 α hα‖ ^ 2 = α / ((2 * α - 1) * (2 * α + 1)) := by
  rw [← real_inner_self_eq_norm_sq, DirichletH10.inner_eq_intervalIntegral]
  have hint_eq : ∫ x in (0 : ℝ)..1,
      TauCeti.W1p.gradient ((powerPoissonH10 α hα).toW1p0 : TauCeti.W1p volume Ω₁ 2) x *
        TauCeti.W1p.gradient ((powerPoissonH10 α hα).toW1p0 : TauCeti.W1p volume Ω₁ 2) x =
      ∫ x in (0 : ℝ)..1, ((α + 1) ^ 2 * x ^ (2 * α) - 2 * α * (α + 1) * x ^ (2 * α - 1) +
        α ^ 2 * x ^ (2 * α - 2)) := by
    refine intervalIntegral_congr_ae_Ioo_bench ?_
    filter_upwards [gradient_powerPoissonW1p_ae α hα, ae_restrict_mem measurableSet_Ioo]
      with x hx hmx
    rw [powerPoissonH10_toW1p, hx, powerPoissonDerivFun_apply]
    have h1 : x ^ α * x ^ α = x ^ (2 * α) := by rw [← Real.rpow_add hmx.1, two_mul]
    have h2 : x ^ α * x ^ (α - 1) = x ^ (2 * α - 1) := by rw [← Real.rpow_add hmx.1]; ring_nf
    have h3 : x ^ (α - 1) * x ^ (α - 1) = x ^ (2 * α - 2) := by
      rw [← Real.rpow_add hmx.1]; ring_nf
    linear_combination (α + 1) ^ 2 * h1 - 2 * α * (α + 1) * h2 + α ^ 2 * h3
  rw [hint_eq]
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ (α + 1) ^ 2 * x ^ (2 * α)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ 2 * α * (α + 1) * x ^ (2 * α - 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ α ^ 2 * x ^ (2 * α - 2)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inl (by linarith)),
    Real.one_rpow, Real.one_rpow, Real.one_rpow,
    Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  field_simp (disch := linarith); ring
/-- Closed-form energy norm `‖powerPoissonH10 α hα‖ = √(α / ((2α - 1)(2α + 1)))` for `α > 1 / 2`. -/
theorem norm_powerPoissonH10 (α : ℝ) (hα : 1 / 2 < α) :
    ‖powerPoissonH10 α hα‖ = Real.sqrt (α / ((2 * α - 1) * (2 * α + 1))) := by
  have hpos : 0 < α / ((2 * α - 1) * (2 * α + 1)) :=
    div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [norm_sq_powerPoissonH10, Real.sq_sqrt hpos.le]
/-- Non-degeneracy `powerPoissonH10 α hα ≠ 0` for every `α > 1 / 2`. -/
theorem powerPoissonH10_ne_zero (α : ℝ) (hα : 1 / 2 < α) : powerPoissonH10 α hα ≠ 0 := fun h0 ↦ by
  have hn := norm_sq_powerPoissonH10 α hα
  have hpos : 0 < α / ((2 * α - 1) * (2 * α + 1)) :=
    div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  rw [h0, norm_zero] at hn; linarith

/-! #### 3.2 Canonical Distributional Forcing and Weak Variational Optimality (`α > 1 / 2`) -/

/-- Canonical distributional forcing `l_α := rieszOp DirichletH10 (powerPoissonH10 α hα) ∈
H⁻¹(0, 1)` selecting `u_α* = powerPoissonH10 α hα` as the weak Poisson solution. -/
def powerPoissonForcing (α : ℝ) (hα : 1 / 2 < α) : StrongDual ℝ DirichletH10 :=
  rieszOp DirichletH10 (powerPoissonH10 α hα)
lemma powerPoissonForcing_def (α : ℝ) (hα : 1 / 2 < α) :
    powerPoissonForcing α hα = rieszOp DirichletH10 (powerPoissonH10 α hα) := by rfl
@[simp, grind =] lemma powerPoissonForcing_apply (α : ℝ) (hα : 1 / 2 < α) (v : DirichletH10) :
    powerPoissonForcing α hα v = ⟪powerPoissonH10 α hα, v⟫_ℝ := by
  rw [powerPoissonForcing_def, rieszOp_apply_apply]
/-- Dual norm `‖powerPoissonForcing α hα‖ = ‖powerPoissonH10 α hα‖`. -/
theorem norm_powerPoissonForcing (α : ℝ) (hα : 1 / 2 < α) :
    ‖powerPoissonForcing α hα‖ = ‖powerPoissonH10 α hα‖ :=
  (rieszOp DirichletH10).norm_map (powerPoissonH10 α hα)
/-- `pgSolution` on `DirichletH10` with forcing `powerPoissonForcing α hα` equals
`powerPoissonH10 α hα`. -/
theorem pgSolution_powerPoissonForcing (α : ℝ) (hα : 1 / 2 < α) :
    pgSolution (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
      (satisfiesInfSupWith_innerSL DirichletH10) (isAdjointNondegenerate_innerSL DirichletH10)
      (powerPoissonForcing α hα) = powerPoissonH10 α hα := by
  rw [pgSolution_innerSL, powerPoissonForcing_def, LinearIsometryEquiv.symm_apply_apply]
/-- Global minimizer characterization of `powerPoissonH10 α hα` for
`ritzFunctional (powerPoissonForcing α hα)`. -/
theorem isMinOn_ritzFunctional_powerPoissonForcing_iff (α : ℝ) (hα : 1 / 2 < α) (u : DirichletH10) :
    IsMinOn (ritzFunctional (powerPoissonForcing α hα)) Set.univ u ↔ u = powerPoissonH10 α hα := by
  rw [isMinOn_ritzFunctional_pgSolution_iff (satisfiesInfSupWith_innerSL DirichletH10)
    (isAdjointNondegenerate_innerSL DirichletH10), pgSolution_powerPoissonForcing]
/-- **Closed-form optimal Ritz value for all `α > 1 / 2`**:
`ritzFunctional (powerPoissonForcing α hα) (powerPoissonH10 α hα) =
-α / (2 * (2 * α - 1) * (2 * α + 1))`. -/
theorem ritzFunctional_powerPoissonH10 (α : ℝ) (hα : 1 / 2 < α) :
    ritzFunctional (powerPoissonForcing α hα) (powerPoissonH10 α hα) =
      -α / (2 * (2 * α - 1) * (2 * α + 1)) := by
  have hsymm : (rieszOp DirichletH10).symm (powerPoissonForcing α hα) = powerPoissonH10 α hα :=
    (rieszOp DirichletH10).symm_apply_apply _
  rw [← hsymm, ritzFunctional_rieszOp_symm, norm_powerPoissonForcing, norm_sq_powerPoissonH10]
  field_simp (disch := linarith)
/-- D²RM fixed-point characterization on `DirichletH10` for `powerPoissonForcing α hα`. -/
theorem doubleRitz_fixedPoint_powerPoissonForcing_iff (α : ℝ) (hα : 1 / 2 < α)
    {M : Set (DirichletH10 → DirichletH10)}
    (hM : (trialToTest (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) :
      DirichletH10 → DirichletH10) ∈ M) (u : DirichletH10) :
    (IsMinOn (fun τ' : DirichletH10 → DirichletH10 ↦
        innerRitzFunctional (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) u (τ' u)) M
        (trialToTest (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)) ∧
      IsMinOn (fun w : DirichletH10 ↦ ritzFunctional (powerPoissonForcing α hα)
        (trialToTest (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ) w)) Set.univ u) ↔
      u = powerPoissonH10 α hα := by
  rw [doubleRitz_fixedPoint_trialToTest_iff (satisfiesInfSupWith_innerSL DirichletH10)
    (isAdjointNondegenerate_innerSL DirichletH10) (powerPoissonForcing α hα) hM u,
    pgSolution_powerPoissonForcing]
/-- Failure of Lipschitz continuity of the WAN `testMaximizer` around `powerPoissonH10 α hα` for
every `α > 1 / 2`. -/
theorem not_lipschitzOnWith_testMaximizer_powerPoissonForcing (α : ℝ) (hα : 1 / 2 < α)
    (C : NNReal) :
    ¬ LipschitzOnWith C
      (testMaximizer (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
        (powerPoissonForcing α hα))
      {u : DirichletH10 | u ≠ powerPoissonH10 α hα} := by
  rw [← pgSolution_powerPoissonForcing α hα]
  exact not_lipschitzOnWith_testMaximizer (innerSL ℝ : DirichletH10 →L[ℝ] DirichletH10 →L[ℝ] ℝ)
    (satisfiesInfSupWith_innerSL DirichletH10) (isAdjointNondegenerate_innerSL DirichletH10)
    (powerPoissonForcing α hα) C

/-! #### 3.3 Smooth Regime Without Singularities: `α ≥ 1` (Section 5.2.1, Table 2) -/

/-- For `α > 1`, `(u_α*)'(x) → 0` as `x → 0⁺` (no derivative singularity at `x = 0`). -/
theorem tendsto_powerPoissonDerivFun_zero_of_one_lt {α : ℝ} (hα : 1 < α) :
    Tendsto (powerPoissonDerivFun α) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hc : Continuous (powerPoissonDerivFun α) :=
    (continuous_const.mul (Real.continuous_rpow_const (by linarith))).sub
      (continuous_const.mul (Real.continuous_rpow_const (by linarith)))
  have h0 : powerPoissonDerivFun α 0 = 0 := by
    simp [Real.zero_rpow (by linarith : α ≠ 0), Real.zero_rpow (by linarith : α - 1 ≠ 0)]
  have ht : Tendsto (powerPoissonDerivFun α) (nhdsWithin 0 (Ioi 0))
      (nhds (powerPoissonDerivFun α 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rwa [h0] at ht
/-- For every `α ≥ 1`, `powerPoissonDerivFun α` is uniformly bounded on `(0, 1)` by `2α + 1`. -/
theorem abs_powerPoissonDerivFun_le_of_one_le {α : ℝ} (hα : 1 ≤ α) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    |powerPoissonDerivFun α x| ≤ 2 * α + 1 := by
  have hr1 : 0 ≤ x ^ α := Real.rpow_nonneg hx.1.le α
  have hr1_le : x ^ α ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le (by linarith)
  have hr2 : 0 ≤ x ^ (α - 1) := Real.rpow_nonneg hx.1.le (α - 1)
  have hr2_le : x ^ (α - 1) ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le (by linarith)
  rw [powerPoissonDerivFun_apply, abs_le]; exact ⟨by nlinarith, by nlinarith⟩
/-- Classical pointwise second-derivative forcing `f_α(x) = -((α + 1) α x^(α - 1) - α(α - 1)
x^(α - 2))` on `(0, 1)`. -/
def powerPoissonRHSFun (α x : ℝ) : ℝ :=
  -((α + 1) * α * x ^ (α - 1) - α * (α - 1) * x ^ (α - 2))
lemma powerPoissonRHSFun_def (α x : ℝ) :
    powerPoissonRHSFun α x = -((α + 1) * α * x ^ (α - 1) - α * (α - 1) * x ^ (α - 2)) := by rfl
@[simp, grind =] lemma powerPoissonRHSFun_apply (α x : ℝ) :
    powerPoissonRHSFun α x = -((α + 1) * α * x ^ (α - 1) - α * (α - 1) * x ^ (α - 2)) := by rfl
/-- For real `α > 3 / 2`, `powerPoissonRHSFun α` belongs to `L²(0, 1)`. -/
theorem memLp_powerPoissonRHSFun {α : ℝ} (hα : 3 / 2 < α) :
    MemLp (powerPoissonRHSFun α) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (((memLp_Ioo_rpow_two_iff.mpr (by linarith)).const_mul ((α + 1) * α)).sub
    ((memLp_Ioo_rpow_two_iff.mpr (by linarith)).const_mul (α * (α - 1)))).neg
/-- Smooth polynomial benchmark `u_n*(x) = x^n(x - 1)` for integer exponents `n : ℕ`
(including `n ∈ {2, 5, 10}`). -/
def natPowerPoissonFun (n : ℕ) (x : ℝ) : ℝ := x ^ n * (x - 1)
lemma natPowerPoissonFun_def (n : ℕ) (x : ℝ) : natPowerPoissonFun n x = x ^ n * (x - 1) := by rfl
@[simp, grind =] lemma natPowerPoissonFun_apply (n : ℕ) (x : ℝ) :
    natPowerPoissonFun n x = x ^ n * (x - 1) := by rfl
/-- Exact agreement `natPowerPoissonFun n = powerPoissonFun (n : ℝ)` on `ℝ`. -/
theorem natPowerPoissonFun_eq_powerPoissonFun (n : ℕ) (x : ℝ) :
    natPowerPoissonFun n x = powerPoissonFun (n : ℝ) x := by
  rw [natPowerPoissonFun_apply, powerPoissonFun_apply, Real.rpow_natCast]
/-- `C^∞` smoothness (`ContDiff ℝ ⊤`) of `natPowerPoissonFun n` on `ℝ` for every `n : ℕ`. -/
theorem contDiff_natPowerPoissonFun (n : ℕ) : ContDiff ℝ ⊤ (natPowerPoissonFun n) :=
  (contDiff_id.pow n).mul (contDiff_id.sub contDiff_const)
lemma natPowerPoissonFun_zero {n : ℕ} (hn : 1 ≤ n) : natPowerPoissonFun n 0 = 0 := by
  simp [zero_pow (by omega : n ≠ 0)]
lemma natPowerPoissonFun_one (n : ℕ) : natPowerPoissonFun n 1 = 0 := by simp
/-- `DirichletH2` lift of `natPowerPoissonFun n` for every integer `n ≥ 1`. -/
def natPowerPoissonH2 (n : ℕ) (hn : 1 ≤ n) : DirichletH2 :=
  contDiffOnIccToDirichletH2 (natPowerPoissonFun n)
    ((contDiff_natPowerPoissonFun n).of_le le_top).contDiffOn
    (natPowerPoissonFun_zero hn) (natPowerPoissonFun_one n)
/-- Classical `L²(0, 1)` forcing `f_n := -u_n*''` for integer `n ≥ 1`. -/
def natPowerPoissonRHS (n : ℕ) (hn : 1 ≤ n) : UnitIntervalL2 :=
  negSecondDerivL (natPowerPoissonH2 n hn)
lemma natPowerPoissonRHS_def (n : ℕ) (hn : 1 ≤ n) :
    natPowerPoissonRHS n hn = negSecondDerivL (natPowerPoissonH2 n hn) := by rfl
/-- Embedding `natPowerPoissonH2 n hn` into `DirichletH10` recovers `powerPoissonH10 (n : ℝ)`. -/
theorem dirichletH2ToH10L_natPowerPoissonH2 (n : ℕ) (hn : 1 ≤ n)
    (hn_half : (1 / 2 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.one_le_cast.mpr hn)) :
    dirichletH2ToH10L (natPowerPoissonH2 n hn) = powerPoissonH10 (n : ℝ) hn_half := by
  apply dirichletH10ValueL_injective_bench; apply Lp.ext
  rw [natPowerPoissonH2, dirichletH2ToH10L_contDiffOnIcc]
  filter_upwards [dirichletH10ValueL_contDiffOnIcc_ae (natPowerPoissonFun n)
    (((contDiff_natPowerPoissonFun n).of_le le_top).contDiffOn.of_le one_le_two)
    (natPowerPoissonFun_zero hn) (natPowerPoissonFun_one n),
    dirichletH10ValueL_powerPoissonH10_ae (n : ℝ) hn_half] with x hx1 hx2
  rw [hx1, hx2, natPowerPoissonFun_eq_powerPoissonFun n x]
/-- For every integer `n ≥ 1`, the classical `L²(0, 1)` forcing `natPowerPoissonRHS n hn` induces
the distributional forcing `powerPoissonForcing (n : ℝ)` on `DirichletH10`. -/
theorem dirichletH10Forcing_natPowerPoissonRHS (n : ℕ) (hn : 1 ≤ n)
    (hn_half : (1 / 2 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.one_le_cast.mpr hn)) :
    dirichletH10Forcing (natPowerPoissonRHS n hn) = powerPoissonForcing (n : ℝ) hn_half := by
  ext v; rw [dirichletH10Forcing_apply, natPowerPoissonRHS_def,
    inner_negSecondDerivL_value_eq_inner_dirichletH10,
    dirichletH2ToH10L_natPowerPoissonH2 n hn hn_half, powerPoissonForcing_apply]
/-- Explicit polynomial second-derivative formula for `natPowerPoissonFun n` for all `2 ≤ n`
(covering `n ∈ {2, 5, 10}` without truncated subtraction). -/
theorem iteratedDeriv_two_natPowerPoissonFun {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    iteratedDeriv 2 (natPowerPoissonFun n) x =
      ((n : ℝ) + 1) * (n : ℝ) * x ^ (n - 1) - (n : ℝ) * ((n : ℝ) - 1) * x ^ (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := Nat.exists_eq_add_of_le' hn
  have hfun : natPowerPoissonFun (m + 2) = fun t : ℝ ↦ t ^ (m + 3) - t ^ (m + 2) := by
    ext t; simp; ring
  have hd1 : deriv (natPowerPoissonFun (m + 2)) =
      fun t : ℝ ↦ ((m + 3 : ℕ) : ℝ) * t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) := by
    ext t; rw [hfun]; exact ((hasDerivAt_pow (m + 3) t).sub (hasDerivAt_pow (m + 2) t)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have hd2 : deriv (fun t : ℝ ↦ ((m + 3 : ℕ) : ℝ) * t ^ (m + 2) -
      ((m + 2 : ℕ) : ℝ) * t ^ (m + 1)) x =
      ((m + 3 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) * x ^ (m + 2 - 1)) -
        ((m + 2 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * x ^ (m + 1 - 1)) :=
    (((hasDerivAt_pow (m + 2) x).const_mul ((m + 3 : ℕ) : ℝ)).sub
      ((hasDerivAt_pow (m + 1) x).const_mul ((m + 2 : ℕ) : ℝ))).deriv
  rw [hd2, show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
    show m + 2 - 2 = m by omega]; push_cast; ring
/-- Almost-everywhere polynomial formula for `natPowerPoissonRHS n _` when `2 ≤ n`:
`f_n(x) = -((n + 1) n x^(n - 1) - n (n - 1) x^(n - 2))`. -/
theorem natPowerPoissonRHS_ae_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (natPowerPoissonRHS n (by omega) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ -(((n : ℝ) + 1) * (n : ℝ) * x ^ (n - 1) -
        (n : ℝ) * ((n : ℝ) - 1) * x ^ (n - 2)) := by
  rw [natPowerPoissonRHS_def, natPowerPoissonH2]
  filter_upwards [negSecondDerivL_contDiffOnIcc_ae (natPowerPoissonFun n)
    ((contDiff_natPowerPoissonFun n).of_le le_top).contDiffOn
    (natPowerPoissonFun_zero (by omega)) (natPowerPoissonFun_one n)] with x hx
  rw [hx, iteratedDeriv_two_natPowerPoissonFun hn]
/-- Exact squared energy norms for the integer exponents `α ∈ {2, 5, 10}`:
`2 / 15`, `5 / 99`, and `10 / 399`. -/
theorem norm_sq_powerPoissonH10_table2 :
    ‖powerPoissonH10 2 (by norm_num)‖ ^ 2 = 2 / 15 ∧
      ‖powerPoissonH10 5 (by norm_num)‖ ^ 2 = 5 / 99 ∧
      ‖powerPoissonH10 10 (by norm_num)‖ ^ 2 = 10 / 399 := by
  rw [norm_sq_powerPoissonH10, norm_sq_powerPoissonH10, norm_sq_powerPoissonH10]; norm_num

/-! #### 3.4 Singular Regime: `1 / 2 < α < 1` (Section 5.2.2, Table 3, lines 700–770) -/

/-- **Derivative blow-up at the origin**: for `0 < α < 1` (in
particular for `1 / 2 < α < 1`), `(u_α*)'(x) → -∞` as `x → 0⁺`. -/
theorem tendsto_powerPoissonDerivFun_atBot {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (powerPoissonDerivFun α) (nhdsWithin 0 (Ioi 0)) atBot := by
  have h1 : Tendsto (fun x : ℝ ↦ (α + 1) * x ^ α) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun x : ℝ ↦ (α + 1) * x ^ α) :=
      continuous_const.mul (Real.continuous_rpow_const hα0.le)
    simpa [Real.zero_rpow hα0.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ ↦ -(α * x ^ (α - 1))) (nhdsWithin 0 (Ioi 0)) atBot :=
    tendsto_neg_atTop_atBot.comp
      ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα1)).const_mul_atTop hα0)
  exact (h1.add_atBot h2).congr fun x ↦ by simp [sub_eq_add_neg]
/-- **Genuine `H¹₀ \ H²` singularity**: for `1 / 2 < α < 1`, `powerPoissonH10 α
hα` does not belong to the image of `dirichletH2ToH10L : DirichletH2 →L[ℝ] DirichletH10`. -/
theorem not_exists_dirichletH2_eq_powerPoissonH10 {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) :
    ¬ ∃ w : DirichletH2, dirichletH2ToH10L w = powerPoissonH10 α hα := by
  rintro ⟨w, hw⟩
  let du : TauCeti.W1p volume Ω₁ 2 := TauCeti.Wkp.derivW1pL 0 1 2 w.toWkp
  let g : C(Icc (0 : ℝ) 1, ℝ) := TauCeti.W1p.intervalRepresentativeL zero_lt_one du
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
  have hdu_eq : TauCeti.W1p.value du = dirichletH10DerivL (powerPoissonH10 α hα) := by
    rw [TauCeti.Wkp.value_derivW1pL, ← hw, dirichletH10DerivL_apply, dirichletH2ToH10L_apply_toW1p0]
  have hae_bdd : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), -M ≤ powerPoissonDerivFun α x := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one du,
      dirichletH10DerivL_powerPoissonH10_ae α hα] with x hrep hder
    have hbound := hM (projIcc 0 1 zero_le_one x) (Set.mem_univ _)
    change ‖g (projIcc 0 1 zero_le_one x)‖ ≤ M at hbound
    have hrep' : g (projIcc 0 1 zero_le_one x) = powerPoissonDerivFun α x := by
      rw [← hder, ← hdu_eq]; exact hrep.symm
    rw [hrep', Real.norm_eq_abs, abs_le] at hbound; exact hbound.1
  have hev : ∀ᶠ x in nhdsWithin 0 (Ioi (0 : ℝ)), powerPoissonDerivFun α x < -M - 1 :=
    (tendsto_powerPoissonDerivFun_atBot (by linarith) hα1).eventually (eventually_lt_atBot (-M - 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hlt⟩ := hev
  let r : ℝ := min (δ / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hδ) zero_lt_one
  have hfalse : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) r), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (min_le_right _ _)) hae_bdd,
      ae_restrict_mem measurableSet_Ioo] with x hge hmx
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hmx.1]
      exact hmx.2.trans_le ((min_le_left _ _).trans (half_lt_self hδ).le)
    linarith [hlt hdist hmx.1]
  have hvol0 : (volume.restrict (Ioo (0 : ℝ) r)) Set.univ = 0 := by simpa using ae_iff.mp hfalse
  rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hvol0
  exact (by simp [hr_pos] : ENNReal.ofReal (r - 0) ≠ 0) hvol0
/-- **Genuine `H⁻¹(0, 1) \ L²(0, 1)` distributional source**: for `1 / 2 < α < 1`,
`powerPoissonForcing α hα` is not equal to `dirichletH10Forcing f` for any `f : UnitIntervalL2`. -/
theorem not_exists_dirichletH10Forcing_eq_powerPoissonForcing {α : ℝ} (hα : 1 / 2 < α)
    (hα1 : α < 1) :
    ¬ ∃ f : UnitIntervalL2, dirichletH10Forcing f = powerPoissonForcing α hα := by
  rintro ⟨f, hf⟩
  refine not_exists_dirichletH2_eq_powerPoissonH10 hα hα1 ⟨negSecondDerivCLE.symm f, ?_⟩
  rw [← (weakPoisson_solution_eq_dirichletH2ToH10L f).1, hf, pgSolution_powerPoissonForcing]
/-- **Exact optimal Ritz value at `α = 3 / 5 = 0.6`**:
`ritzFunctional (powerPoissonForcing (3 / 5) _) (powerPoissonH10 (3 / 5) _) = -15 / 22`
(`≈ -0.6818`). -/
theorem ritzFunctional_powerPoissonH10_three_fifths (h : (1 / 2 : ℝ) < 3 / 5 := by norm_num) :
    ritzFunctional (powerPoissonForcing (3 / 5) h) (powerPoissonH10 (3 / 5) h) =
      -(15 / 22 : ℝ) := by
  rw [ritzFunctional_powerPoissonH10]; norm_num
/-- **Exact optimal Ritz value at `α = 7 / 10 = 0.7`**:
`ritzFunctional (powerPoissonForcing (7 / 10) _) (powerPoissonH10 (7 / 10) _) = -35 / 96`
(`≈ -0.3646`). -/
theorem ritzFunctional_powerPoissonH10_seven_tenths (h : (1 / 2 : ℝ) < 7 / 10 := by norm_num) :
    ritzFunctional (powerPoissonForcing (7 / 10) h) (powerPoissonH10 (7 / 10) h) =
      -(35 / 96 : ℝ) := by
  rw [ritzFunctional_powerPoissonH10]; norm_num
/-- **Exact optimal Ritz value at `α = 4 / 5 = 0.8`**:
`ritzFunctional (powerPoissonForcing (4 / 5) _) (powerPoissonH10 (4 / 5) _) = -10 / 39`
(`≈ -0.2564`). -/
theorem ritzFunctional_powerPoissonH10_four_fifths (h : (1 / 2 : ℝ) < 4 / 5 := by norm_num) :
    ritzFunctional (powerPoissonForcing (4 / 5) h) (powerPoissonH10 (4 / 5) h) =
      -(10 / 39 : ℝ) := by
  rw [ritzFunctional_powerPoissonH10]; norm_num
end ParametricPowerBenchmark
end Papers.arxiv_2211_03627
end
