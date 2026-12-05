module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Diffusion Approximation for Transport Equations with Dissipative Drifts for Time
   Dependent Coefficients", arXiv:2211.03839, https://arxiv.org/abs/2211.03839. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
public import Papers.arxiv_2211_03839.DissipativeWellPosedness
public import Papers.arxiv_2211_03839.ParabolicDefs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample to Literal Forward Feynman–Kac Formula for Time-Dependent Drift

This module establishes a self-contained, `sorry`-free counterexample on `MultiWienerSpace (Fin 1)`
showing why the literal forward Feynman–Kac formula (`\eqref{Feynman-Kac}`, Section 4.3,
`main.tex`, lines 627–659) in Luca Di Persio, Yuri Kondratiev, and Viktorya Vardanyan,
*Diffusion Approximation for Transport Equations with Dissipative Drifts for Time Dependent
Coefficients* (`arXiv:2211.03839v1`), fails for time-dependent coefficients unless the SDE
coefficients are time-reversed on $[0, t]$.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_03839.timeDepDrift`,
  `Papers.arxiv_2211_03839.unitDiff`,
  `Papers.arxiv_2211_03839.timeDepParabolicSol`:
  explicit 1D time-dependent drift, unit diffusion, and classical parabolic solution for the
  Section 4.3 Feynman–Kac counterexample.
* `Papers.arxiv_2211_03839.counterexample_forward_feynman_kac_timeDependent`:
  counterexample to the literal forward Feynman–Kac formula for time-dependent coefficients.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03839

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma inner_fin1_eq (x y : EuclideanSpace ℝ (Fin 1)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 := by
  rw [PiLp.inner_apply]; simp [mul_comm]

/-! ### 2. Counterexample 2: Literal Forward Feynman–Kac Formula Fails for Time-Dependent Drift -/

section FeynmanKacCounterexample

/-- Time-dependent 1D drift $b(t, x) = -t x + 1$ for the Section 4.3 counterexample. -/
def timeDepDrift (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![-(t : ℝ) * x.ofLp 0 + 1]

/-- Definitional unfolding of `timeDepDrift`. -/
theorem timeDepDrift_def :
    timeDepDrift = fun (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)) ↦
      WithLp.toLp 2 ![-(t : ℝ) * x.ofLp 0 + 1] := by rfl

/-- Pointwise evaluation of `timeDepDrift`. -/
@[simp, grind =]
theorem timeDepDrift_apply (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)) :
    timeDepDrift t x = WithLp.toLp 2 ![-(t : ℝ) * x.ofLp 0 + 1] := by rfl

/-- Constant unit 1D diffusion $\sigma_0(t, x) = 1$ for the Section 4.3 counterexample. -/
def unitDiff (_k : Fin 1) (_t : ℝ≥0) (_x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

/-- Definitional unfolding of `unitDiff`. -/
theorem unitDiff_def :
    unitDiff = fun (_k : Fin 1) (_t : ℝ≥0) (_x : EuclideanSpace ℝ (Fin 1)) ↦
      WithLp.toLp 2 ![1] := by rfl

/-- Pointwise evaluation of `unitDiff`. -/
@[simp, grind =]
theorem unitDiff_apply (k : Fin 1) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)) :
    unitDiff k t x = WithLp.toLp 2 ![1] := by rfl

/-- Explicit classical solution of the forward parabolic Cauchy problem
$\partial_t v = \frac{\varepsilon^2}{2} \partial_{xx} v + (-t x + 1) \partial_x v$,
$v(0, x) = \cos x$. -/
def timeDepParabolicSol (ε : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-(ε ^ 2 / 2) * ∫ u in (0 : ℝ)..t, Real.exp (-u ^ 2)) *
    Real.cos (Real.exp (-t ^ 2 / 2) * x.ofLp 0 + ∫ u in (0 : ℝ)..t, Real.exp (-u ^ 2 / 2))

/-- Definitional unfolding of `timeDepParabolicSol`. -/
theorem timeDepParabolicSol_def (ε : ℝ) :
    timeDepParabolicSol ε = fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) ↦
      Real.exp (-(ε ^ 2 / 2) * ∫ u in (0 : ℝ)..t, Real.exp (-u ^ 2)) *
        Real.cos (Real.exp (-t ^ 2 / 2) * x.ofLp 0 +
          ∫ u in (0 : ℝ)..t, Real.exp (-u ^ 2 / 2)) := by rfl

/-- Pointwise evaluation of `timeDepParabolicSol`. -/
@[simp, grind =]
theorem timeDepParabolicSol_apply (ε : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    timeDepParabolicSol ε t x =
      Real.exp (-(ε ^ 2 / 2) * ∫ u in (0 : ℝ)..t, Real.exp (-u ^ 2)) *
        Real.cos (Real.exp (-t ^ 2 / 2) * x.ofLp 0 +
          ∫ u in (0 : ℝ)..t, Real.exp (-u ^ 2 / 2)) := by rfl

/-- Explicit classical solution of the time-reversed parabolic Cauchy problem on $[0, 1]$. -/
private def timeDepRevParabolicSol (ε : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-(ε ^ 2 / 2) * ∫ u in (0 : ℝ)..t, Real.exp (u ^ 2 - 2 * u)) *
    Real.cos (Real.exp ((t ^ 2 - 2 * t) / 2) * x.ofLp 0 +
      ∫ u in (0 : ℝ)..t, Real.exp ((u ^ 2 - 2 * u) / 2))

private lemma hasDerivAt_integral_zero {φ : ℝ → ℝ} (hφ : Continuous φ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, φ u) (φ t) t :=
  intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 t)
    (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt

private lemma contDiff_two_integral_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 2 (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, φ u) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, φ u) (φ t) t :=
    hasDerivAt_integral_zero hφ.continuous
  have hderiv : deriv (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, φ u) = φ := funext fun t ↦ (hd t).deriv
  have h2 : ContDiff ℝ ((1 : ℕ∞) + 1) (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, φ u) :=
    contDiff_succ_iff_deriv.mpr ⟨fun t ↦ (hd t).differentiableAt,
      fun h ↦ absurd h (by simp), by simpa [hderiv] using hφ⟩
  exact (show ((1 : ℕ∞) + 1 : WithTop ℕ∞) = 2 by norm_num) ▸ h2

private lemma fderiv_comp_proj0 {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y.ofLp 0)) x =
      deriv g (x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
  let e0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (e0 y))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g (e0 x))).comp e0) x :=
    (hg (e0 x)).hasDerivAt.hasFDerivAt.comp x e0.hasFDerivAt
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (e0 y)) x = _
  rw [hcomp.fderiv]
  ext v
  simp [e0, mul_comm]

private lemma fderiv2_comp_proj0 {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (x v w : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y.ofLp 0))) x v w =
      deriv (deriv g) (x.ofLp 0) * v.ofLp 0 * w.ofLp 0 := by
  let e0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y.ofLp 0)) =
      fun y ↦ deriv g (e0 y) • e0 :=
    funext fun y ↦ fderiv_comp_proj0 (hg.differentiable (by norm_num)) y
  have hg11 : ContDiff ℝ ((1 : ℕ∞) + 1) g :=
    (show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by norm_num) ▸ hg
  have hdg : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mp hg11).2.2.differentiable
      one_ne_zero
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ deriv g (e0 y))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (deriv g) (e0 x))).comp e0) x :=
    (hdg (e0 x)).hasDerivAt.hasFDerivAt.comp x e0.hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ deriv g (e0 y) • e0)
      (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (deriv g) (e0 x))).comp e0).smulRight
        e0) x :=
    h1.smul_const e0
  rw [hfd, h2.fderiv]
  have he0 (z : EuclideanSpace ℝ (Fin 1)) : e0 z = z.ofLp 0 := rfl
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    one_apply_eq_self, smul_eq_mul, smul_apply, he0]
  ring

private lemma isClassicalParabolicSolution_of_phase
    {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (hp0 : p 0 = 0)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {T : ℝ≥0} (hb : ∀ t ≤ T, ∀ x : EuclideanSpace ℝ (Fin 1),
      (b t x).ofLp 0 = deriv p (t : ℝ) * x.ofLp 0 + 1)
    (ε : ℝ) :
    let v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦
      Real.exp (-(ε ^ 2 / 2) * ∫ u in (0 : ℝ)..t, Real.exp (2 * p u)) *
        Real.cos (Real.exp (p t) * x.ofLp 0 + ∫ u in (0 : ℝ)..t, Real.exp (p u))
    IsClassicalParabolicSolution b unitDiff (fun _ ↦ 0) (fun _ ↦ 0)
      (fun x ↦ Real.cos (x.ofLp 0)) ε T v ∧
    ∀ s : ℝ, 0 ≤ s → p s ≤ 0 → ∀ y : EuclideanSpace ℝ (Fin 1), ‖fderiv ℝ (v s) y‖ ≤ 1 := by
  intro v
  let A (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, Real.exp (2 * p u)
  let B (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, Real.exp (p u)
  have hA_cd : ContDiff ℝ 2 A :=
    contDiff_two_integral_zero ((contDiff_const.mul (hp.of_le (by norm_num))).exp)
  have hB_cd : ContDiff ℝ 2 B :=
    contDiff_two_integral_zero ((hp.of_le (by norm_num)).exp)
  have hA_deriv (t : ℝ) : HasDerivAt A (Real.exp (2 * p t)) t :=
    hasDerivAt_integral_zero (Real.continuous_exp.comp (continuous_const.mul hp.continuous)) t
  have hB_deriv (t : ℝ) : HasDerivAt B (Real.exp (p t)) t :=
    hasDerivAt_integral_zero (Real.continuous_exp.comp hp.continuous) t
  have hv_cd : ContDiff ℝ 2 (Function.uncurry v) := by
    have hx : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.2.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd
    exact ((contDiff_const.mul (hA_cd.comp contDiff_fst)).exp).mul
      ((((hp.comp contDiff_fst).exp.mul hx).add (hB_cd.comp contDiff_fst)).cos)
  have hv_init (x : EuclideanSpace ℝ (Fin 1)) : v 0 x = Real.cos (x.ofLp 0) := by simp [v, hp0]
  have hcos_deriv (c₁ α β r : ℝ) :
      HasDerivAt (fun z : ℝ ↦ c₁ * Real.cos (α * z + β)) (-(c₁ * Real.sin (α * r + β) * α)) r := by
    have harg : HasDerivAt (fun z : ℝ ↦ α * z + β) α r := by
      simpa using ((hasDerivAt_id r).const_mul α).add_const β
    have h1 := ((Real.hasDerivAt_cos _).comp r harg).const_mul c₁
    have hfun : (fun z : ℝ ↦ c₁ * Real.cos (α * z + β)) =
        fun y ↦ c₁ * (Real.cos ∘ fun z ↦ α * z + β) y := rfl
    rw [hfun]
    convert h1 using 1; ring
  have hspatial_fd (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
      fderiv ℝ (v s) y =
        (-(Real.exp (-(ε ^ 2 / 2) * A s) * Real.sin (Real.exp (p s) * y.ofLp 0 + B s) *
          Real.exp (p s))) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
    let g (r : ℝ) : ℝ := Real.exp (-(ε ^ 2 / 2) * A s) * Real.cos (Real.exp (p s) * r + B s)
    have hvg : v s = fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z.ofLp 0) := rfl
    rw [hvg, fderiv_comp_proj0 (fun r ↦ (hcos_deriv _ _ _ r).differentiableAt),
      (hcos_deriv _ _ _ _).deriv]
  have hv_pde (t : ℝ≥0) (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin 1)) :
      deriv (fun s ↦ v s x) (t : ℝ) =
        parabolicOp b unitDiff ε v t x + 0 * v (t : ℝ) x + 0 := by
    let g (r : ℝ) : ℝ :=
      Real.exp (-(ε ^ 2 / 2) * A (t : ℝ)) * Real.cos (Real.exp (p (t : ℝ)) * r + B (t : ℝ))
    have hg_cd : ContDiff ℝ 2 g :=
      contDiff_const.mul (((contDiff_const.mul contDiff_id).add contDiff_const).cos)
    have hg_d1_eq : deriv g = fun r ↦
        -(Real.exp (-(ε ^ 2 / 2) * A (t : ℝ)) *
          Real.sin (Real.exp (p (t : ℝ)) * r + B (t : ℝ)) * Real.exp (p (t : ℝ))) :=
      funext fun r ↦ (hcos_deriv _ _ _ r).deriv
    have hg_d2 (r : ℝ) : HasDerivAt (deriv g)
        (-(Real.exp (-(ε ^ 2 / 2) * A (t : ℝ)) *
          Real.cos (Real.exp (p (t : ℝ)) * r + B (t : ℝ)) * Real.exp (2 * p (t : ℝ)))) r := by
      have harg : HasDerivAt (fun z : ℝ ↦ Real.exp (p (t : ℝ)) * z + B (t : ℝ))
          (Real.exp (p (t : ℝ))) r := by
        simpa using ((hasDerivAt_id r).const_mul (Real.exp (p (t : ℝ)))).add_const (B (t : ℝ))
      have hmul := ((((Real.hasDerivAt_sin _).comp r harg).const_mul
        (Real.exp (-(ε ^ 2 / 2) * A (t : ℝ)))).mul_const (Real.exp (p (t : ℝ)))).neg
      have hfun : deriv g =
          -fun y ↦ Real.exp (-(ε ^ 2 / 2) * A (t : ℝ)) *
            (Real.sin ∘ fun z ↦ Real.exp (p (t : ℝ)) * z + B (t : ℝ)) y * Real.exp (p (t : ℝ)) := by
        rw [hg_d1_eq]; ext y; simp [Function.comp_apply]
      rw [hfun]
      convert hmul using 1
      have hexp2 : Real.exp (p (t : ℝ)) * Real.exp (p (t : ℝ)) = Real.exp (2 * p (t : ℝ)) := by
        rw [← Real.exp_add, two_mul]
      rw [← hexp2]; ring
    have hfd2 : fderiv ℝ (fderiv ℝ (v (t : ℝ))) x (unitDiff 0 t x) (unitDiff 0 t x) =
        -(Real.exp (-(ε ^ 2 / 2) * A (t : ℝ)) *
          Real.cos (Real.exp (p (t : ℝ)) * x.ofLp 0 + B (t : ℝ)) * Real.exp (2 * p (t : ℝ))) := by
      have hvg : v (t : ℝ) = fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z.ofLp 0) := rfl
      rw [hvg, fderiv2_comp_proj0 hg_cd, (hg_d2 _).deriv]; simp [unitDiff]
    have hdt : HasDerivAt (fun s ↦ v s x)
        (-(ε ^ 2 / 2) * Real.exp (2 * p (t : ℝ)) * v (t : ℝ) x -
          Real.exp (-(ε ^ 2 / 2) * A (t : ℝ)) *
            Real.sin (Real.exp (p (t : ℝ)) * x.ofLp 0 + B (t : ℝ)) *
            (Real.exp (p (t : ℝ)) * (deriv p (t : ℝ) * x.ofLp 0 + 1))) (t : ℝ) := by
      have hE := ((hA_deriv (t : ℝ)).const_mul (-(ε ^ 2 / 2))).exp
      have hθ := (((hp.differentiable (by norm_num) (t : ℝ)).hasDerivAt.exp).mul_const
        (x.ofLp 0)).add (hB_deriv (t : ℝ))
      have hmul := hE.mul ((Real.hasDerivAt_cos _).comp (t : ℝ) hθ)
      have hfun : (fun s ↦ v s x) = (fun s ↦ Real.exp (-(ε ^ 2 / 2) * A s)) *
          (Real.cos ∘ ((fun y ↦ Real.exp (p y) * x.ofLp 0) + B)) := by
        ext s; rfl
      rw [hfun]
      convert hmul using 1
      simp only [Function.comp_apply, Pi.add_apply, v, A, B]; ring
    have he0 (z : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) z =
        z.ofLp 0 := rfl
    rw [hdt.deriv, parabolicOp_apply, Fin.sum_univ_one, hfd2, hspatial_fd]
    simp only [smul_apply, he0, smul_eq_mul, zero_mul, add_zero]
    rw [hb t ht x]
    dsimp only [v, A, B]; ring
  refine ⟨isClassicalParabolicSolution_iff.mpr ⟨hv_cd, hv_init, hv_pde⟩, fun s hs hps y ↦ ?_⟩
  rw [hspatial_fd s y, norm_smul, Real.norm_eq_abs, abs_neg]
  have hA_nn : 0 ≤ A s :=
    intervalIntegral.integral_nonneg hs fun _ _ ↦ (Real.exp_pos _).le
  have hE1 : Real.exp (-(ε ^ 2 / 2) * A s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hA_nn)
  have hE2 : Real.exp (p s) ≤ 1 := Real.exp_le_one_iff.mpr hps
  have hproj : ‖EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      change |z.ofLp 0| ≤ 1 * ‖z‖
      rw [one_mul, norm_fin1_eq_abs]
  have hcoef : |Real.exp (-(ε ^ 2 / 2) * A s) * Real.sin (Real.exp (p s) * y.ofLp 0 + B s) *
      Real.exp (p s)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hsin : |Real.sin (Real.exp (p s) * y.ofLp 0 + B s)| ≤ 1 := Real.abs_sin_le_one _
    have h1 : Real.exp (-(ε ^ 2 / 2) * A s) * |Real.sin (Real.exp (p s) * y.ofLp 0 + B s)| ≤ 1 :=
      (mul_le_mul_of_nonneg_left hsin (Real.exp_pos _).le).trans (by linarith)
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left hproj (abs_nonneg _)).trans (by linarith)

/-- **Counterexample to the literal forward Feynman–Kac formula (`\eqref{Feynman-Kac}`,
Section 4.3, `main.tex`, lines 627–659) for time-dependent coefficients**:
on `MultiWienerSpace (Fin 1)` with drift $b(t, x) = -t x + 1$, unit diffusion $\sigma \equiv 1$,
$c = g = 0$, and $f(x) = \cos x$, all Section 4.3 hypotheses hold, `timeDepParabolicSol ε` is a
classical parabolic solution on $[0, 1]$ with uniformly bounded spatial gradient, a global strong
$L^2$ forward SDE solution $X^\varepsilon$ starting at $0$ exists for every
$\varepsilon \in \mathbb{R}$, and yet for every $\varepsilon \in \mathbb{R}$ and every such
solution $X^\varepsilon$,
$$v^\varepsilon(1, 0) < \mathbb{E}[f(X^\varepsilon(1))].$$
-/
theorem counterexample_forward_feynman_kac_timeDependent :
    let hW := isFilteredIndepPreBrownian_multiWiener (Fin 1)
    let b := timeDepDrift
    let σ := unitDiff
    let c : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.cos (x.ofLp 0)
    (UniformContinuous c ∧ (∃ C_c : ℝ, ∀ x, |c x| ≤ C_c)) ∧
    Measurable (Function.uncurry b) ∧
    (∀ k : Fin 1, Measurable (Function.uncurry (σ k))) ∧
    (∀ T : ℝ≥0, ∃ K_T : ℝ,
      HasDissipativeCoeff T K_T b σ ∧
      HasDifferenceDissipativeDrift T K_T b ∧
      HasLinearGrowthCoeff T K_T b σ) ∧
    (∀ T : ℝ≥0, ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, HasLocalLipschitzCoeff T N L_NT b σ) ∧
    (∀ T : ℝ≥0, IsUniformlyElliptic T 1 σ) ∧
    (∀ ε : ℝ,
      IsClassicalParabolicSolution b σ c g f ε 1 (timeDepParabolicSol ε) ∧
      (∃ C_v : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : EuclideanSpace ℝ (Fin 1),
        ‖fderiv ℝ (timeDepParabolicSol ε s) y‖ ≤ C_v)) ∧
    (∀ ε : ℝ,
      (∃ X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1),
        IsPerturbedSDESolution (multiWienerFiltration (Fin 1))
          (fun k : Fin 1 ↦ multiWienerCoord k) (multiWienerMeasure (Fin 1))
          hW.coord_isFilteredPreBrownianReal b σ ε (fun _ ↦ 0) X) ∧
      (∀ X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1),
        IsPerturbedSDESolution (multiWienerFiltration (Fin 1))
          (fun k : Fin 1 ↦ multiWienerCoord k) (multiWienerMeasure (Fin 1))
          hW.coord_isFilteredPreBrownianReal b σ ε (fun _ ↦ 0) X →
        timeDepParabolicSol ε 1 0 <
          ∫ ω, feynmanKacFunctional c g f 1 X ω ∂(multiWienerMeasure (Fin 1)))) := by
  let hW := isFilteredIndepPreBrownian_multiWiener (Fin 1)
  let b := timeDepDrift
  let σ := unitDiff
  let c : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.cos (x.ofLp 0)
  have hb_meas : Measurable (Function.uncurry b) := by
    have hcont : Continuous (Function.uncurry b) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      exact ((NNReal.continuous_coe.comp continuous_fst).neg.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd)).add continuous_const
    exact hcont.measurable
  have hσ_meas (k : Fin 1) : Measurable (Function.uncurry (σ k)) := by
    have heq : Function.uncurry (σ k) = fun _ ↦ WithLp.toLp 2 ![1] := rfl
    rw [heq]; exact measurable_const
  have hgrow (T : ℝ≥0) : HasLinearGrowthCoeff T ((T : ℝ) + 2) b σ := by
    rw [hasLinearGrowthCoeff_iff]
    refine ⟨by positivity, fun t ht x ↦ ?_⟩
    rw [diffusionNormSq_apply, Fin.sum_univ_one, norm_fin1_eq_abs, norm_fin1_eq_abs,
      norm_fin1_eq_abs]
    simp only [b, σ, timeDepDrift_apply, unitDiff_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      abs_one, one_pow, sq_abs]
    have ht2 : (t : ℝ) ^ 2 * x.ofLp 0 ^ 2 ≤ (T : ℝ) ^ 2 * x.ofLp 0 ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t.coe_nonneg (NNReal.coe_le_coe.mpr ht) 2)
        (sq_nonneg _)
    have hsq : (-(t : ℝ) * x.ofLp 0 + 1) ^ 2 ≤ 2 * (t : ℝ) ^ 2 * x.ofLp 0 ^ 2 + 2 := by
      nlinarith [sq_nonneg ((t : ℝ) * x.ofLp 0 + 1)]
    have hTx : 0 ≤ (T : ℝ) * x.ofLp 0 ^ 2 := mul_nonneg T.coe_nonneg (sq_nonneg _)
    have hT2x : 0 ≤ (T : ℝ) ^ 2 * x.ofLp 0 ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith [sq_nonneg (x.ofLp 0), T.coe_nonneg]
  have hlip (T : ℝ≥0) : HasSumLipschitzCoeff T (T : ℝ) b σ := by
    rw [hasSumLipschitzCoeff_iff]
    refine ⟨T.coe_nonneg, fun t ht x y ↦ ?_⟩
    have hσ0 : diffusionDistSq σ σ t x y = 0 := by simp [diffusionDistSq_apply, σ, unitDiff_apply]
    rw [hσ0, Real.sqrt_zero, add_zero, norm_fin1_eq_abs, norm_fin1_eq_abs]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, b, timeDepDrift_apply, Matrix.cons_val_zero]
    rw [show (-(t : ℝ) * x.ofLp 0 + 1) - (-(t : ℝ) * y.ofLp 0 + 1) =
        -(t : ℝ) * (x.ofLp 0 - y.ofLp 0) by ring, abs_mul, abs_neg, abs_of_nonneg t.coe_nonneg]
    exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) (abs_nonneg _)
  have hdiss (T : ℝ≥0) : HasDissipativeCoeff T ((T : ℝ) + 2) b σ := by
    rw [hasDissipativeCoeff_iff]
    refine ⟨by positivity, fun t _ x ↦ ?_⟩
    rw [inner_fin1_eq, diffusionNormSq_apply, Fin.sum_univ_one, norm_fin1_eq_abs, norm_fin1_eq_abs]
    simp only [b, σ, timeDepDrift_apply, unitDiff_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      abs_one, one_pow, sq_abs]
    have hTx : 0 ≤ (T : ℝ) * x.ofLp 0 ^ 2 := mul_nonneg T.coe_nonneg (sq_nonneg _)
    have hT2x : 0 ≤ (T : ℝ) ^ 2 * x.ofLp 0 ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith [sq_nonneg (x.ofLp 0 - 1), mul_nonneg t.coe_nonneg (sq_nonneg (x.ofLp 0)),
      T.coe_nonneg]
  have hdiff_diss (T : ℝ≥0) : HasDifferenceDissipativeDrift T ((T : ℝ) + 2) b := by
    rw [hasDifferenceDissipativeDrift_iff]
    refine ⟨by positivity, fun t _ x y ↦ ?_⟩
    rw [inner_fin1_eq]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, b, timeDepDrift_apply, Matrix.cons_val_zero]
    rw [show (x.ofLp 0 - y.ofLp 0) *
        ((-(t : ℝ) * x.ofLp 0 + 1) - (-(t : ℝ) * y.ofLp 0 + 1)) =
        -(t : ℝ) * (x.ofLp 0 - y.ofLp 0) ^ 2 by ring]
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.coe_nonneg) (sq_nonneg _)).trans
      (by positivity)
  have hell (T : ℝ≥0) : IsUniformlyElliptic T 1 σ := by
    rw [isUniformlyElliptic_iff]
    refine ⟨one_pos, fun _ _ _ v ↦ ?_⟩
    rw [sum_diffusionMatrix_mul_ofLp_eq, Fin.sum_univ_one, inner_fin1_eq, norm_fin1_eq_abs]
    simp [σ, unitDiff_apply, sq_abs]
  have hv_fwd (ε : ℝ) :
      IsClassicalParabolicSolution b σ c g f ε 1 (timeDepParabolicSol ε) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : EuclideanSpace ℝ (Fin 1),
        ‖fderiv ℝ (timeDepParabolicSol ε s) y‖ ≤ 1 := by
    let p (t : ℝ) : ℝ := -t ^ 2 / 2
    have hp_d (t : ℝ) : HasDerivAt p (-t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-(2 * t)) t := by
        convert (hasDerivAt_pow 2 t).neg using 1; ring
      convert h1.div_const 2 using 1; ring
    have hres := isClassicalParabolicSolution_of_phase (p := p)
      (((contDiff_id.pow 2).neg).div_const 2) (by simp [p]) (b := b) (T := 1)
      (fun t _ x ↦ by simp [b, timeDepDrift_apply, (hp_d (t : ℝ)).deriv]) ε
    have hveq : (fun t x ↦ Real.exp (-(ε ^ 2 / 2) * ∫ u in (0 : ℝ)..t, Real.exp (2 * p u)) *
        Real.cos (Real.exp (p t) * x.ofLp 0 + ∫ u in (0 : ℝ)..t, Real.exp (p u))) =
        timeDepParabolicSol ε := by
      ext t x; rw [timeDepParabolicSol_apply]; congr 2; congr 1
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [p]; ring_nf
    rw [hveq] at hres
    exact ⟨hres.1, fun s hs y ↦ hres.2 s hs.1 (by dsimp only [p]; nlinarith) y⟩
  have hv_rev (ε : ℝ) :
      IsClassicalParabolicSolution (revDrift b 1) (revDiffusion σ 1) c g f ε 1
        (timeDepRevParabolicSol ε) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : EuclideanSpace ℝ (Fin 1),
        ‖fderiv ℝ (timeDepRevParabolicSol ε s) y‖ ≤ 1 := by
    let p (t : ℝ) : ℝ := (t ^ 2 - 2 * t) / 2
    have hp_d (t : ℝ) : HasDerivAt p (t - 1) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 2 * s) (2 * t - 2) t := by
        have hsub := (hasDerivAt_pow 2 t).sub ((hasDerivAt_id t).const_mul 2)
        have hfun : ((fun x : ℝ ↦ x ^ 2) - fun y : ℝ ↦ 2 * id y) = fun s : ℝ ↦ s ^ 2 - 2 * s := rfl
        rw [hfun] at hsub
        convert hsub using 1; ring
      convert h1.div_const 2 using 1; ring
    have hres := isClassicalParabolicSolution_of_phase (p := p)
      (((contDiff_id.pow 2).sub (contDiff_const.mul contDiff_id)).div_const 2) (by simp [p])
      (b := revDrift b 1) (T := 1) (fun t ht x ↦ by
        simp only [revDrift_apply, b, timeDepDrift_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          NNReal.coe_sub ht, NNReal.coe_one, (hp_d (t : ℝ)).deriv]; ring) ε
    have hveq : (fun t x ↦ Real.exp (-(ε ^ 2 / 2) * ∫ u in (0 : ℝ)..t, Real.exp (2 * p u)) *
        Real.cos (Real.exp (p t) * x.ofLp 0 + ∫ u in (0 : ℝ)..t, Real.exp (p u))) =
        timeDepRevParabolicSol ε := by
      ext t x; dsimp only [timeDepRevParabolicSol]; congr 2; congr 1
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [p]; ring_nf
    rw [hveq] at hres
    have hrevσ : revDiffusion σ 1 = unitDiff := by ext k s y i; simp [revDiffusion_apply, σ]
    rw [hrevσ]
    exact ⟨hres.1, fun s hs y ↦ hres.2 s hs.1 (by dsimp only [p]; nlinarith [hs.1, hs.2]) y⟩
  have hstrict (ε : ℝ) : timeDepParabolicSol ε 1 0 < timeDepRevParabolicSol ε 1 0 := by
    rw [timeDepParabolicSol_apply]; dsimp only [timeDepRevParabolicSol]
    simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, zero_add]
    have hc1 : Continuous (fun u : ℝ ↦ Real.exp (u ^ 2 - 2 * u)) :=
      Real.continuous_exp.comp ((continuous_pow 2).sub (continuous_const.mul continuous_id))
    have hc2 : Continuous (fun u : ℝ ↦ Real.exp (-u ^ 2)) :=
      Real.continuous_exp.comp (continuous_pow 2).neg
    have hc3 : Continuous (fun u : ℝ ↦ Real.exp ((u ^ 2 - 2 * u) / 2)) :=
      Real.continuous_exp.comp
        (((continuous_pow 2).sub (continuous_const.mul continuous_id)).div_const 2)
    have hc4 : Continuous (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) :=
      Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)
    have hA_le : (∫ u in (0 : ℝ)..1, Real.exp (u ^ 2 - 2 * u)) ≤
        ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2) :=
      intervalIntegral.integral_mono_on zero_le_one (hc1.intervalIntegrable 0 1)
        (hc2.intervalIntegrable 0 1) fun u hu ↦
          Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])
    have hexp_le :
        Real.exp (-(ε ^ 2 / 2) * ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2)) ≤
          Real.exp (-(ε ^ 2 / 2) * ∫ u in (0 : ℝ)..1, Real.exp (u ^ 2 - 2 * u)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hA_le (neg_nonpos.mpr (by positivity)))
    have hB_lt : (∫ u in (0 : ℝ)..1, Real.exp ((u ^ 2 - 2 * u) / 2)) <
        ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2) :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        hc3.continuousOn hc4.continuousOn
        (fun u hu ↦ Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2]))
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Real.exp_lt_exp.mpr (by norm_num)⟩
    have hB_lo : 0 ≤ ∫ u in (0 : ℝ)..1, Real.exp ((u ^ 2 - 2 * u) / 2) :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (Real.exp_pos _).le
    have hB_hi : (∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2)) < Real.pi / 2 := by
      have hle1 : (∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2)) ≤ ∫ _u in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one (hc4.intervalIntegrable 0 1)
          intervalIntegrable_const fun _ _ ↦ Real.exp_le_one_iff.mpr (by nlinarith)
      have h1 : (∫ _u in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
      linarith [Real.pi_gt_three]
    have hcos_lt :
        Real.cos (∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2)) <
          Real.cos (∫ u in (0 : ℝ)..1, Real.exp ((u ^ 2 - 2 * u) / 2)) :=
      Real.strictAntiOn_cos ⟨hB_lo, hB_lt.le.trans (hB_hi.le.trans (by linarith [Real.pi_pos]))⟩
        ⟨hB_lo.trans hB_lt.le, hB_hi.le.trans (by linarith [Real.pi_pos])⟩ hB_lt
    have hcos_pos : 0 < Real.cos (∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hB_hi⟩
    calc Real.exp (-(ε ^ 2 / 2) * ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2)) *
          Real.cos (∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2))
        < Real.exp (-(ε ^ 2 / 2) * ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2)) *
          Real.cos (∫ u in (0 : ℝ)..1, Real.exp ((u ^ 2 - 2 * u) / 2)) :=
          mul_lt_mul_of_pos_left hcos_lt (Real.exp_pos _)
      _ ≤ Real.exp (-(ε ^ 2 / 2) * ∫ u in (0 : ℝ)..1, Real.exp (u ^ 2 - 2 * u)) *
          Real.cos (∫ u in (0 : ℝ)..1, Real.exp ((u ^ 2 - 2 * u) / 2)) :=
          mul_le_mul_of_nonneg_right hexp_le (hcos_pos.trans hcos_lt).le
  refine ⟨⟨uniformContinuous_const, ⟨0, fun _ ↦ by simp⟩⟩,
    hb_meas, hσ_meas,
    fun T ↦ ⟨(T : ℝ) + 2, hdiss T, hdiff_diss T, hgrow T⟩,
    fun T N _ ↦ ⟨(T : ℝ), (hlip T).hasLocalLipschitzCoeff N⟩,
    hell,
    fun ε ↦ ⟨(hv_fwd ε).1, ⟨1, (hv_fwd ε).2⟩⟩,
    fun ε ↦ ⟨?_, ?_⟩⟩
  · exact exists_isPerturbedSDESolution_of_sumLipschitz_linearGrowth
      hW.coord_isFilteredPreBrownianReal
      (fun k ↦ .of_forall fun ω ↦ continuous_multiWienerCoord k ω)
      hb_meas hσ_meas (fun T ↦ ⟨(T : ℝ) + 2, hgrow T⟩) (fun T ↦ ⟨(T : ℝ), hlip T⟩)
      ε stronglyMeasurable_const (memLp_const 0)
  · intro X hX
    let b_rr := revDrift (revDrift b 1) 1
    let σ_rr := revDiffusion (revDiffusion σ 1) 1
    obtain ⟨Xrev, hXrev⟩ := exists_isPerturbedSDESolution_of_sumLipschitz_linearGrowth
      hW.coord_isFilteredPreBrownianReal
      (fun k ↦ .of_forall fun ω ↦ continuous_multiWienerCoord k ω)
      (measurable_uncurry_revDrift (measurable_uncurry_revDrift hb_meas 1) 1)
      (fun k ↦ measurable_uncurry_revDiffusion
        (fun j ↦ measurable_uncurry_revDiffusion hσ_meas 1 j) 1 k)
      (fun T ↦ ⟨(1 : ℝ≥0) + 2, ((hgrow 1).revCoeff le_rfl 1).revCoeff le_rfl T⟩)
      (fun T ↦ ⟨(1 : ℝ≥0), ((hlip 1).revCoeff le_rfl 1).revCoeff le_rfl T⟩)
      ε stronglyMeasurable_const (memLp_const 0)
    have hXrev_fk : timeDepRevParabolicSol ε 1 0 =
        ∫ ω, feynmanKacFunctional c g f 1 Xrev ω ∂(multiWienerMeasure (Fin 1)) :=
      feynman_kac_timeReversed hW
        (fun k ↦ .of_forall fun ω ↦ continuous_multiWienerCoord k ω)
        le_rfl (hv_rev ε).1 continuous_const ⟨0, fun _ ↦ by simp [c]⟩
        continuous_const ⟨0, fun _ ↦ by simp [g]⟩
        ⟨1, fun s hs _ ↦ by
          dsimp only [timeDepRevParabolicSol]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..s, Real.exp (u ^ 2 - 2 * u) :=
            intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ (Real.exp_pos _).le
          have hexp_le :
              Real.exp (-(ε ^ 2 / 2) * ∫ u in (0 : ℝ)..s, Real.exp (u ^ 2 - 2 * u)) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hint_nn)
          exact (mul_le_mul hexp_le (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq
            (mul_one 1)⟩
        (hXrev.isLocalPerturbedSDESolution
          (fun k ↦ .of_forall fun ω ↦ continuous_multiWienerCoord k ω))
    have hX_eq_Xrev : X 1 =ᵐ[multiWienerMeasure (Fin 1)] Xrev 1 := by
      have hN (N : ℕ) : ∀ᵐ ω ∂(multiWienerMeasure (Fin 1)),
          ballExitTime X 1 (N : ℝ) ω = ballExitTime Xrev 1 (N : ℝ) ω ∧
          ∀ s ≤ ballExitTime X 1 (N : ℝ) ω, X s ω = Xrev s ω :=
        theorem_local_agreement_lipschitz_ae
          (fun k ↦ .of_forall fun ω ↦ continuous_multiWienerCoord k ω)
          hX hXrev (Nat.cast_nonneg N) (hlip 1)
          (((hlip 1).revCoeff le_rfl 1).revCoeff le_rfl 1)
          fun s hs z _ ↦ ⟨by simp only [revDrift_apply, tsub_tsub_cancel_of_le hs]; rfl,
            fun k ↦ by simp [σ]⟩
      filter_upwards [hX.isVectorMultiItoProcess.ae_continuous, ae_all_iff.mpr hN] with ω hcX hall
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).exists_bound_of_continuousOn
        hcX.continuousOn
      obtain ⟨N, hN_ge⟩ := exists_nat_ge C
      have htau : ballExitTime X 1 (N : ℝ) ω = 1 :=
        ballExitTime_eq_of_forall_norm_le fun s hs ↦ (hC s ⟨zero_le, hs⟩).trans hN_ge
      have hle : (1 : ℝ≥0) ≤ ballExitTime X 1 (N : ℝ) ω := htau.symm.le
      exact (hall N).2 1 hle
    have hFK_eq :
        ∫ ω, feynmanKacFunctional c g f 1 X ω ∂(multiWienerMeasure (Fin 1)) =
          ∫ ω, feynmanKacFunctional c g f 1 Xrev ω ∂(multiWienerMeasure (Fin 1)) := by
      refine integral_congr_ae ?_
      filter_upwards [hX_eq_Xrev] with ω hω
      dsimp only [c, g]
      rw [feynmanKacFunctional_zero_cg, feynmanKacFunctional_zero_cg, hω]
    rw [hFK_eq, ← hXrev_fk]
    exact hstrict ε

end FeynmanKacCounterexample

end Papers.arxiv_2211_03839

end
end
