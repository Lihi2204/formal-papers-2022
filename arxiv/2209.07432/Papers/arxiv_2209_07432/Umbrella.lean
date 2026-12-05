module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Covella, Giovanni Fantuzzi,
   "Uncertainty propagation for nonlinear dynamics: A polynomial optimization approach",
   arXiv:2209.07432, https://arxiv.org/abs/2209.07432, DOI:
   https://doi.org/10.23919/ACC55779.2023.10156169. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.Positivstellensatz
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2209_07432.Defs
public import Papers.arxiv_2209_07432.Liouville
public import Papers.arxiv_2209_07432.LiouvilleSetup
public import Papers.arxiv_2209_07432.Method
public import Papers.arxiv_2209_07432.SOS
public import Papers.arxiv_2209_07432.StrongDuality

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Uncertainty Propagation for Nonlinear Dynamics: A Polynomial Optimization Approach

Public umbrella and joint non-vacuity verification for the formalization of
Francesca Covella and Giovanni Fantuzzi, *"Uncertainty propagation for nonlinear dynamics:
A polynomial optimization approach"*, `arXiv:2209.07432` (Proc. 2023 American Control Conference,
pp. 4142–4147, DOI `10.23919/ACC55779.2023.10156169`), verified under standard Lean axioms.

## Module Structure

- `Papers.arxiv_2209_07432.Defs`: ODE trajectories, `lieDerivative`, primal and dual
  expectation optimization problems (inequality and equality variants), polynomial evaluation,
  semialgebraic sets, truncated quadratic modules, and degree-`ω` SOS relaxation.
- `Papers.arxiv_2209_07432.Method`: Lyapunov-like upper/lower bounds, weak duality, global ODE
  uniqueness criterion via one-sided inner-product growth bounds, the van der Pol counterexamples
  and rescaled repair (`\label{e:vdp}`, `tab:vdp-res`), and Lorenz well-posedness and witness.
- `Papers.arxiv_2209_07432.SOS`: truncated quadratic module nonnegativity, space-time Archimedean
  lifting, SOS upper bounds, degree monotonicity, and Putinar-based
  convergence (`tendsto_sosOptimalValue_dualOptimalValue`).
- `Papers.arxiv_2209_07432.LiouvilleSetup`: smooth spatial cutoff velocity/flow construction,
  `pushforwardCurve`, `occupationMeasure`, relaxed Liouville identity, and forward relaxation bound.
- `Liouville`: converse Liouville disintegration and exactness of the occupation measure relaxation.
- `Papers.arxiv_2209_07432.StrongDuality`: Lagrangian minimax proof via Sion's minimax theorem
  (`\label{e:strong-duality:step1}`–`\label{e:strong-duality:step3}`), strong duality
  `\label{th:strong-duality}`, and compact Archimedean SOS convergence
  `\label{th:sos-convergence-compact}`.

## Formalization Notes

Discrepancies in `\label{e:vdp}` and `tab:vdp-res` (`Sections/04-examples.tex:28–41, 94–104`) are
documented in `README.md#formalization-notes` and formally verified in
`Papers.arxiv_2209_07432.Method`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2209_07432

section JointNonVacuityWitness

/-- One-dimensional decaying polynomial vector field `fPoly = ![ -X 1 ]` corresponding to
`x' = -x` in space-time coordinates `(t, x) = (X 0, X 1)`. -/
@[expose] noncomputable def decayFieldPoly : Fin 1 → MvPolynomial (Fin 2) ℝ :=
  ![-MvPolynomial.X 1]

/-- Definitional unfolding of `decayFieldPoly`. -/
theorem decayFieldPoly_def : decayFieldPoly = ![-MvPolynomial.X (1 : Fin 2)] :=
  rfl

/-- Unit-interval semialgebraic generator family `![1 - X 0 ^ 2]` in `ℝ¹`. -/
@[expose] noncomputable def unitIntervalGenerators : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  ![(1 : MvPolynomial (Fin 1) ℝ) - MvPolynomial.X 0 ^ 2]

/-- Definitional unfolding of `unitIntervalGenerators`. -/
theorem unitIntervalGenerators_def :
    unitIntervalGenerators = ![(1 : MvPolynomial (Fin 1) ℝ) - MvPolynomial.X 0 ^ 2] :=
  rfl

/-- Observable polynomial `gPoly = X 0 ^ 2` (`g(x) = x₀²`). -/
@[expose] noncomputable def decayObservablePoly : MvPolynomial (Fin 1) ℝ :=
  MvPolynomial.X 0 ^ 2

/-- Moment polynomial family `hPoly = ![X 0, X 0 ^ 2]`. -/
@[expose] noncomputable def decayMomentsPoly : Fin 2 → MvPolynomial (Fin 1) ℝ :=
  ![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2]

/-- Moment upper-bound vector `c = ![0, 1 / 4]`. -/
@[expose] noncomputable def decayTargetMoments : Fin 2 → ℝ :=
  ![0, 1 / 4]

/-- Symmetric two-point initial probability measure `(1/2) δ_{-1/2} + (1/2) δ_{1/2}` on `[-1, 1]`
satisfying `∫ x₀ dμ₀ = 0` and `∫ x₀² dμ₀ = 1/4`. -/
noncomputable def decayInitialMeasure : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
  ⟨(1 / 2 : ℝ≥0) • Measure.dirac (WithLp.toLp 2 ![-1 / 2]) +
      (1 / 2 : ℝ≥0) • Measure.dirac (WithLp.toLp 2 ![1 / 2]),
    ⟨by
      simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one]
      have hhalf : (1 / 2 : ℝ≥0) + 1 / 2 = 1 := by ext; norm_num
      exact_mod_cast hhalf⟩⟩

/-- Pointwise evaluation of `evalVecPoly decayFieldPoly t x` equals `-x`. -/
theorem evalVecPoly_decayFieldPoly (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    evalVecPoly decayFieldPoly t x = -x := by
  ext i
  fin_cases i
  simp [evalVecPoly_def, evalSpaceTimePoly_def, decayFieldPoly]

/-- `semialgebraicSet unitIntervalGenerators` equals the closed unit ball
`{x : EuclideanSpace ℝ (Fin 1) | |x.ofLp 0| ≤ 1}`. -/
theorem mem_semialgebraicSet_unitIntervalGenerators_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ semialgebraicSet unitIntervalGenerators ↔ |x.ofLp 0| ≤ 1 := by
  rw [mem_semialgebraicSet_iff]
  constructor
  · intro h
    have h0 := h 0
    simp only [evalStatePoly_def, unitIntervalGenerators, Matrix.cons_val_zero, map_sub, map_one,
      map_pow, MvPolynomial.eval_X, sub_nonneg] at h0
    have hsq : x.ofLp 0 ^ 2 ≤ 1 := by linarith
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x.ofLp 0 + 1)],
      by nlinarith [sq_nonneg (1 - x.ofLp 0)]⟩
  · intro h i
    fin_cases i
    change 0 ≤ evalStatePoly (unitIntervalGenerators 0) x
    simp only [evalStatePoly_def, unitIntervalGenerators, Matrix.cons_val_zero, map_sub, map_one,
      map_pow, MvPolynomial.eval_X, sub_nonneg]
    nlinarith [abs_le.mp h]

/-- Both spatial generator sets equal `{(1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2}`, hence generate
Archimedean quadratic modules. -/
theorem isArchimedean_unitIntervalGenerators :
    (AddSubmonoid.quadraticModuleClosure
      (Set.range unitIntervalGenerators)).IsArchimedeanQuadraticModule := by
  have hrange : Set.range unitIntervalGenerators =
      {(1 : MvPolynomial (Fin 1) ℝ) - MvPolynomial.X 0 ^ 2} := by
    ext q
    simp [unitIntervalGenerators]
  rw [hrange]
  exact AddSubmonoid.isArchimedeanQuadraticModule_quadraticModuleClosure_one_sub_sq.1

/-- Global forward ODE uniqueness for `evalVecPoly decayFieldPoly`. -/
theorem isUniqueForwardODE_decayFieldPoly :
    IsUniqueForwardODE (evalVecPoly decayFieldPoly) := by
  refine isUniqueForwardODE_of_contDiff_inner_le ?_ 0 0 0 fun _ _ x ↦ ?_
  · have hfun : Function.uncurry (evalVecPoly decayFieldPoly) =
        fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ -p.2 := funext fun p ↦
      evalVecPoly_decayFieldPoly p.1 p.2
    rw [hfun]
    exact contDiff_snd.neg
  · rw [sub_zero, evalVecPoly_decayFieldPoly, zero_mul, add_zero, inner_neg_right,
      real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg x]

private lemma exp_pos_eq_const_mul_neg {γ : ℝ → ℝ} (hcont : ContinuousOn γ (Ici 0))
    (hderiv : ∀ t ∈ Ici 0, HasDerivWithinAt γ (-γ t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    γ t = γ 0 * Real.exp (-t) := by
  let w : ℝ → ℝ := fun τ ↦ Real.exp τ * γ τ
  have hw_cont : ContinuousOn w (Ici 0) := Real.continuous_exp.continuousOn.mul hcont
  have hw_deriv : ∀ τ ∈ interior (Ici 0), HasDerivWithinAt w 0 (interior (Ici 0)) τ := by
    intro τ hτ
    have hexp : HasDerivAt Real.exp (Real.exp τ) τ := Real.hasDerivAt_exp τ
    have hmul := (hexp.hasDerivWithinAt.mono interior_subset).mul
      ((hderiv τ (interior_subset hτ)).mono interior_subset)
    refine hmul.congr_deriv ?_
    ring
  have hanti : AntitoneOn w (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hw_cont hw_deriv fun _ _ ↦ le_rfl
  have hmono : MonotoneOn w (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hw_cont hw_deriv fun _ _ ↦ le_rfl
  have hw_eq : w t = w 0 := le_antisymm (hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht)
    (hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht)
  have hpos : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hcalc : Real.exp (-t) * w t = γ t := by
    dsimp [w]
    rw [← mul_assoc, hpos, one_mul]
  rw [← hcalc, hw_eq]
  simp [w, mul_comm]

/-- Closed-form forward flow for `decayFieldPoly`: `odeFlow (evalVecPoly decayFieldPoly) x₀ t =
Real.exp (-t) • x₀` for `t ≥ 0`. -/
theorem odeFlow_decayFieldPoly (x₀ : EuclideanSpace ℝ (Fin 1)) {t : ℝ} (ht : 0 ≤ t) :
    odeFlow (evalVecPoly decayFieldPoly) x₀ t = Real.exp (-t) • x₀ := by
  obtain ⟨γ, hγ, _⟩ := isUniqueForwardODE_decayFieldPoly x₀
  have hsol := isODESolution_odeFlow ⟨γ, hγ⟩
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hcont : ContinuousOn (fun s ↦ (odeFlow (evalVecPoly decayFieldPoly) x₀ s).ofLp 0)
      (Ici 0) :=
    p0.continuous.comp_continuousOn hsol.continuousOn
  have hderiv : ∀ s ∈ Ici 0,
      HasDerivWithinAt (fun τ ↦ (odeFlow (evalVecPoly decayFieldPoly) x₀ τ).ofLp 0)
        (-(odeFlow (evalVecPoly decayFieldPoly) x₀ s).ofLp 0) (Ici 0) s := fun s hs ↦ by
    have hd := p0.hasFDerivAt.comp_hasDerivWithinAt s (hsol.hasDerivWithinAt hs)
    convert hd using 1
    · rfl
    · simp [p0, evalVecPoly_decayFieldPoly]
  have heq := exp_pos_eq_const_mul_neg hcont hderiv ht
  ext i
  fin_cases i
  simpa [odeFlow_zero, mul_comm] using heq

/-- Trajectory invariance of `semialgebraicSet unitIntervalGenerators` along `[0, 1]`. -/
theorem decayFieldPoly_invariant :
    ∀ x₀ ∈ semialgebraicSet unitIntervalGenerators,
      ∀ t ∈ Icc (0 : ℝ) 1,
        odeFlow (evalVecPoly decayFieldPoly) x₀ t ∈
          semialgebraicSet unitIntervalGenerators := by
  intro x₀ hx₀ t ht
  rw [mem_semialgebraicSet_unitIntervalGenerators_iff] at hx₀ ⊢
  rw [odeFlow_decayFieldPoly x₀ ht.1]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  nlinarith [Real.exp_pos (-t)]

/-- **Joint Non-Vacuity Verification**: on the non-Dirac compact Archimedean polynomial system
`(decayFieldPoly, decayObservablePoly, decayMomentsPoly, unitIntervalGenerators,
decayTargetMoments)` with `T = 1` and symmetric initial distribution `decayInitialMeasure`:
1. `(decayInitialMeasure, occupationMeasure ..., pushforwardCurve ...)` satisfies the relaxed
   Liouville measure constraints and yields a genuine non-zero expectation lower bound
   `e⁻² / 4 ≤ p⋆`.
2. `liouville_characterization` and `max_expectation_measures` hold on this witness.
3. `strong_duality` and `sos_convergence_compact` hold jointly (`p⋆ = d⋆ = lim_{ω → ∞} d_ω⋆`) with
   a finite nontrivial bracket `e⁻² / 4 ≤ p⋆ ≤ 1 / 4`. -/
theorem joint_nonvacuity_domain_witness :
    let f := evalVecPoly decayFieldPoly
    let X₀ := semialgebraicSet unitIntervalGenerators
    let g := evalStatePoly decayObservablePoly
    let h := fun x j ↦ evalStatePoly (decayMomentsPoly j) x
    let c := decayTargetMoments
    let T : ℝ := 1
    IsPrimalAdmissible f X₀ T g h c decayInitialMeasure ∧
    IsRelaxedMeasuresIdentity f T decayInitialMeasure
      (occupationMeasure f T decayInitialMeasure)
      (pushforwardCurve f decayInitialMeasure T) ∧
    (∃ μ_t : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)),
      (∀ t ∈ Icc 0 T, μ_t t ∈ probMeasuresOn X₀) ∧
      TauCeti.IsContinuityEquation (fun t ↦ (μ_t t : Measure _)) f 0 T ∧
      μ_t 0 = decayInitialMeasure ∧ μ_t T = pushforwardCurve f decayInitialMeasure T) ∧
    primalMaxExpectation f X₀ T g h c =
      primalMeasureMaxExpectation f X₀ X₀ T g h c ∧
    primalMaxExpectation f X₀ T g h c = dualOptimalValue f X₀ X₀ T g h c ∧
    Filter.Tendsto
      (fun ω ↦ sosOptimalValue decayFieldPoly decayObservablePoly decayMomentsPoly
        unitIntervalGenerators unitIntervalGenerators c T ω)
      Filter.atTop (𝓝 (primalMaxExpectation f X₀ T g h c)) ∧
    ((Real.exp (-2) / 4 : ℝ) : EReal) ≤ primalMaxExpectation f X₀ T g h c ∧
    primalMaxExpectation f X₀ T g h c ≤ ((1 / 4 : ℝ) : EReal) := by
  intro f X₀ g h c T
  have hT : (0 : ℝ) ≤ T := zero_le_one
  have hf : ContDiff ℝ 1 (Function.uncurry f) := by
    have heq : Function.uncurry f = fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ -p.2 := funext fun p ↦
      evalVecPoly_decayFieldPoly p.1 p.2
    rw [heq]
    exact contDiff_snd.neg
  have huniq : IsUniqueForwardODE f := isUniqueForwardODE_decayFieldPoly
  have hArch := isArchimedean_unitIntervalGenerators
  have hX₀ : IsCompact X₀ := isCompact_semialgebraicSet_of_isArchimedeanQuadraticModule hArch
  have hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X₀ := decayFieldPoly_invariant
  have hg : ContinuousOn g X₀ :=
    (contDiff_evalStatePoly decayObservablePoly).continuous.continuousOn
  have hh : ∀ j : Fin 2, ContinuousOn (fun x ↦ h x j) X₀ := fun j ↦
    (contDiff_evalStatePoly (decayMomentsPoly j)).continuous.continuousOn
  have hsupp : decayInitialMeasure ∈ probMeasuresOn X₀ := by
    rw [mem_probMeasuresOn_iff]
    change (((1 / 2 : ℝ≥0) • Measure.dirac (WithLp.toLp 2 ![-1 / 2]) +
        (1 / 2 : ℝ≥0) • Measure.dirac (WithLp.toLp 2 ![1 / 2]) :
        Measure (EuclideanSpace ℝ (Fin 1)))) X₀ᶜ = 0
    have hm : WithLp.toLp 2 ![-1 / 2] ∈ X₀ := by
      rw [mem_semialgebraicSet_unitIntervalGenerators_iff]
      norm_num
    have hp : WithLp.toLp 2 ![1 / 2] ∈ X₀ := by
      rw [mem_semialgebraicSet_unitIntervalGenerators_iff]
      norm_num
    rw [add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
      Measure.dirac_apply' _ hX₀.isClosed.measurableSet.compl,
      Measure.dirac_apply' _ hX₀.isClosed.measurableSet.compl]
    have h1 : (WithLp.toLp 2 ![-1 / 2] : EuclideanSpace ℝ (Fin 1)) ∉ X₀ᶜ := not_not.mpr hm
    have h2 : (WithLp.toLp 2 ![1 / 2] : EuclideanSpace ℝ (Fin 1)) ∉ X₀ᶜ := not_not.mpr hp
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    simp
  have hmom_int : ∀ j : Fin 2, Integrable (fun x₀ ↦ h x₀ j) (decayInitialMeasure : Measure _) :=
    fun j ↦ integrable_of_continuousOn_isCompact hX₀ (hh j) hsupp
  have hmom_le : ∀ j : Fin 2, ∫ x₀, h x₀ j ∂(decayInitialMeasure : Measure _) ≤ c j := by
    intro j
    have hint1 : Integrable (fun x₀ ↦ h x₀ j)
        ((1 / 2 : ℝ≥0) • Measure.dirac (WithLp.toLp 2 ![-1 / 2])) :=
      (integrable_dirac (by simp)).smul_measure_nnreal
    have hint2 : Integrable (fun x₀ ↦ h x₀ j)
        ((1 / 2 : ℝ≥0) • Measure.dirac (WithLp.toLp 2 ![1 / 2])) :=
      (integrable_dirac (by simp)).smul_measure_nnreal
    change ∫ x₀, h x₀ j ∂((1 / 2 : ℝ≥0) • Measure.dirac (WithLp.toLp 2 ![-1 / 2]) +
        (1 / 2 : ℝ≥0) • Measure.dirac (WithLp.toLp 2 ![1 / 2])) ≤ c j
    rw [integral_add_measure hint1 hint2, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    fin_cases j <;>
      · simp [h, c, evalStatePoly_def, decayMomentsPoly, decayTargetMoments, NNReal.smul_def]
        norm_num
  have hg_cont : Continuous fun x₀ ↦ g (odeFlow f x₀ T) := by
    have hflow : (fun x₀ ↦ odeFlow f x₀ T) = fun x₀ ↦ Real.exp (-T) • x₀ := funext fun x₀ ↦
      odeFlow_decayFieldPoly x₀ hT
    have hcomp : (fun x₀ ↦ g (odeFlow f x₀ T)) = fun x₀ ↦ g (Real.exp (-T) • x₀) :=
      funext fun x₀ ↦ congrArg g (congrFun hflow x₀)
    rw [hcomp]
    exact (contDiff_evalStatePoly decayObservablePoly).continuous.comp
      (continuous_const_smul (Real.exp (-T)))
  have hg_int : Integrable (fun x₀ ↦ g (odeFlow f x₀ T)) (decayInitialMeasure : Measure _) :=
    integrable_of_continuousOn_isCompact hX₀ hg_cont.continuousOn hsupp
  have hadm : IsPrimalAdmissible f X₀ T g h c decayInitialMeasure :=
    ⟨hsupp, ⟨hmom_int, hmom_le⟩, hg_int⟩
  have hrel : IsRelaxedMeasuresIdentity f T decayInitialMeasure
      (occupationMeasure f T decayInitialMeasure)
      (pushforwardCurve f decayInitialMeasure T) :=
    isRelaxedMeasuresIdentity_occupationMeasure hT hf huniq hX₀ hinv hsupp
  have hnu_mem := pushforwardCurve_mem_probMeasuresOn hT hf huniq hX₀ hinv hsupp ⟨hT, le_rfl⟩
  have hmu_mem := occupationMeasure_mem_massMeasuresOn hT hf huniq hX₀ hinv hsupp
  obtain ⟨μ_t, hμt_supp, _, _, hμt_ce, _, hμt0, hμtT⟩ :=
    liouville_characterization hT hf hX₀ Subset.rfl hsupp hnu_mem hmu_mem hrel
  have hmeas_eq := max_expectation_measures hT hf huniq hX₀ hinv hg (h := h) (c := c)
  obtain ⟨hstrong, hsos_conv⟩ :=
    sos_convergence_compact decayFieldPoly decayObservablePoly decayMomentsPoly
      unitIntervalGenerators unitIntervalGenerators c hT huniq hinv hArch hArch
  have h_lb : ((Real.exp (-2) / 4 : ℝ) : EReal) ≤ primalMaxExpectation f X₀ T g h c := by
    have hle := le_primalMaxExpectation_of_admissible hadm
    have heval : ∫ x₀, g (odeFlow f x₀ T) ∂(decayInitialMeasure : Measure _) =
        Real.exp (-2) / 4 := by
      have hint1 : Integrable (fun x₀ ↦ g (odeFlow f x₀ T))
          ((1 / 2 : ℝ≥0) • Measure.dirac (WithLp.toLp 2 ![-1 / 2])) :=
        (integrable_dirac (by simp)).smul_measure_nnreal
      have hint2 : Integrable (fun x₀ ↦ g (odeFlow f x₀ T))
          ((1 / 2 : ℝ≥0) • Measure.dirac (WithLp.toLp 2 ![1 / 2])) :=
        (integrable_dirac (by simp)).smul_measure_nnreal
      change ∫ x₀, g (odeFlow f x₀ T) ∂((1 / 2 : ℝ≥0) • Measure.dirac (WithLp.toLp 2 ![-1 / 2]) +
          (1 / 2 : ℝ≥0) • Measure.dirac (WithLp.toLp 2 ![1 / 2])) = Real.exp (-2) / 4
      rw [integral_add_measure hint1 hint2, integral_smul_nnreal_measure,
        integral_smul_nnreal_measure, integral_dirac, integral_dirac,
        odeFlow_decayFieldPoly _ hT, odeFlow_decayFieldPoly _ hT]
      simp only [g, evalStatePoly_def, decayObservablePoly, map_pow, MvPolynomial.eval_X,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, NNReal.smul_def, NNReal.coe_div,
        NNReal.coe_one, NNReal.coe_ofNat, T]
      have hexp2 : Real.exp (-1) ^ 2 = Real.exp (-2) := by
        rw [sq, ← Real.exp_add, show (-1 : ℝ) + -1 = -2 by norm_num]
      nlinarith [hexp2]
    rw [heval] at hle
    exact hle
  have h_ub : primalMaxExpectation f X₀ T g h c ≤ ((1 / 4 : ℝ) : EReal) := by
    let v : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ p.2.ofLp 0 ^ 2
    let β : Fin 2 → ℝ := ![0, 1]
    have hv : ContDiff ℝ 1 v :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd).pow 2
    have hdual : IsDualAdmissible f X₀ X₀ T g h 0 β v := by
      refine ⟨fun j ↦ by fin_cases j <;> norm_num [β], hv, fun t _ x _ ↦ ?_,
        fun x _ ↦ ?_, fun x _ ↦ ?_⟩
      · have hL : lieDerivative f v t x = -2 * x.ofLp 0 ^ 2 := by
          have hd : DifferentiableAt ℝ v (t, x) :=
            (hv.differentiable one_ne_zero).differentiableAt
          rw [lieDerivative_eq_fderiv hd]
          have hf_eq : f t x = -x := evalVecPoly_decayFieldPoly t x
          rw [hf_eq]
          have hvx : HasFDerivAt v
              ((2 * x.ofLp 0) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
                (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))))) (t, x) := by
            simpa [v, pow_two] using
              (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp (t, x)
                (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt).pow 2)
          rw [hvx.fderiv]
          simp
          ring
        rw [hL]
        nlinarith [sq_nonneg (x.ofLp 0)]
      · simp [g, v, evalStatePoly_def, decayObservablePoly]
      · simp [v, β, h, evalStatePoly_def, decayMomentsPoly]
    have hweak := weak_duality hT huniq hinv (g := g) (h := h) (c := c)
    have hle := dualOptimalValue_le_of_admissible (c := c) hdual
    have hval : 0 + ∑ j : Fin 2, β j * c j = (1 / 4 : ℝ) := by
      simp [β, c, decayTargetMoments]
    have hle' : dualOptimalValue f X₀ X₀ T g h c ≤ ((1 / 4 : ℝ) : EReal) := by
      simpa only [hval] using hle
    exact hweak.trans hle'
  exact ⟨hadm, hrel, ⟨μ_t, hμt_supp, hμt_ce, hμt0, hμtT⟩, hmeas_eq, hstrong, hsos_conv,
    h_lb, h_ub⟩

end JointNonVacuityWitness

end Papers.arxiv_2209_07432
