module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Yihong Chen, Wen-An Yong
   (Huang Qian, Chen Yihong, Yong Wen-An), "Discrete-velocity-direction models of BGK-type with
   minimum entropy: I. Basic idea", arXiv:2206.00572 (v1), https://arxiv.org/abs/2206.00572,
   DOI: https://doi.org/10.1007/s10915-023-02211-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.GaussianMoments
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2206_00572.ContinuousBGK
public import Papers.arxiv_2206_00572.Defs
public import Papers.arxiv_2206_00572.DiscreteModels
public import Papers.arxiv_2206_00572.DvdmCore
public import Papers.arxiv_2206_00572.Transport
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Numerical Schemes and Benchmark Problem Specifications (Sections 5–6)

This module formalizes Sections 5 (`sec:numer`, spatial-time IMEX schemes `subsec:sptm` and
equilibrium gradient-descent computation `sec:diseq_comp`) and 6 (`Sec:numsim`, Couette flow and
1-D Riemann problem mathematical specifications) of Qian Huang, Yihong Chen, and Wen-An Yong,
*Discrete-velocity-direction models of BGK-type with minimum entropy: I. Basic idea*
(`arXiv:2206.00572v1`), under standard Lean axioms:

* **DVD-DVM IMEX Scheme (`eq:sch_dvddvm`, `eq:fluxdvddvm`)**: `dvddvmFlux`,
  `dvddvmFirstOrderFlux`, `dvddvmImexStep`, `dvddvmImexStep_satisfies_imex_eq`, CFL
  convex-combination nonnegativity and positivity (`dvddvmImexStep_nonneg`, `dvddvmImexStep_pos`),
  and periodic telescopic conservation (`dvddvmImexStep_sum_conserve`).
* **DVD-EQMOM IMEX Scheme & Half-Range Flux (`eq:sch_dvdeqmom`, `eq:flux_mom_2`)**:
  `dvdeqmomImexStep`, `dvdeqmomImexStep_satisfies_imex_eq`, `dvdeqmomImexStep_sum_conserve`,
  `dvdeqmomKineticFlux`, `dvdeqmomKineticFlux_firstOrder_eq_upwind`, half-range Gaussian-EQMOM
  moment evaluation (`dvdeqmomHalfFluxPos_eq_sum_gaussianHalfMoment`,
  `dvdeqmomHalfFluxNeg_eq_sum_gaussianHalfMoment`), and
  `dvdmEquilMoment_eq_dirDensity_mul_gaussianMoment`.
* **Equilibrium Computation (`sec:diseq_comp`, L791–818)**: `dvdmDualGradFormula`,
  `hasGradientAt_dvdmDualObj_formula`, Armijo backtracking step existence inside `dvdmDomain`
  (`exists_armijo_step_dvdmDualObj`), and mass-rescaling shift `dvdmMassRescaleShift` on `α₀`.
* **Benchmark Problem Specifications (`Sec:numsim`, L865–962)**: `couetteMachNumber`,
  `couetteMachNumber_eq`, `couetteKnudsen`, `couetteKappa_eq`, `dvdmShearStress`,
  `riemannProblemAInit`, `riemannProblemBInit`, `eulerHeatCapacityRatio`,
  `eulerHeatCapacityRatio_two`, and exact collisionless (`τ = ∞`) traveling-wave transport
  (`collisionlessTravelingWave_isSolution`).
-/

public section

namespace Papers.arxiv_2206_00572

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal

/-! ## Section 5.1.1: DVD-DVM IMEX Scheme (`eq:sch_dvddvm`, `eq:fluxdvddvm`) -/

/-- Numerical interface flux for the 1-D DVD-DVM spatial discretization (`eq:fluxdvddvm`), with
wave speed `c = ξ_{mk} (l_m · e_1)`, left/right states `fL, fR`, and slope limiter `Φ`. -/
noncomputable def dvddvmFlux (c fL fR Φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (c * (fR + fL) - |c| * (fR - fL - Φ))

theorem dvddvmFlux_def (c fL fR Φ : ℝ) :
    dvddvmFlux c fL fR Φ = (1 / 2 : ℝ) * (c * (fR + fL) - |c| * (fR - fL - Φ)) := by rfl

@[simp, grind =]
theorem dvddvmFlux_apply (c fL fR Φ : ℝ) :
    dvddvmFlux c fL fR Φ = (1 / 2 : ℝ) * (c * (fR + fL) - |c| * (fR - fL - Φ)) := by rfl

/-- First-order upwind numerical flux for DVD-DVM (`Φ = 0` in `eq:fluxdvddvm`). -/
noncomputable def dvddvmFirstOrderFlux (c fL fR : ℝ) : ℝ :=
  dvddvmFlux c fL fR 0

theorem dvddvmFirstOrderFlux_def (c fL fR : ℝ) :
    dvddvmFirstOrderFlux c fL fR = dvddvmFlux c fL fR 0 := by rfl

@[simp, grind =]
theorem dvddvmFirstOrderFlux_apply (c fL fR : ℝ) :
    dvddvmFirstOrderFlux c fL fR = dvddvmFlux c fL fR 0 := by rfl

/-- Explicit expanded formula for the first-order DVD-DVM flux (`Φ = 0`). -/
theorem dvddvmFirstOrderFlux_eq (c fL fR : ℝ) :
    dvddvmFirstOrderFlux c fL fR = (1 / 2 : ℝ) * (c * (fR + fL) - |c| * (fR - fL)) := by
  rw [dvddvmFirstOrderFlux_apply, dvddvmFlux_apply, sub_zero]

/-- Explicit closed-form update solving the semi-implicit DVD-DVM IMEX step (`eq:sch_dvddvm`). -/
noncomputable def dvddvmImexStep (dt dx τ f E FluxL FluxR : ℝ) : ℝ :=
  (f - (dt / dx) * (FluxR - FluxL) + (dt / τ) * E) / (1 + dt / τ)

theorem dvddvmImexStep_def (dt dx τ f E FluxL FluxR : ℝ) :
    dvddvmImexStep dt dx τ f E FluxL FluxR =
      (f - (dt / dx) * (FluxR - FluxL) + (dt / τ) * E) / (1 + dt / τ) := by rfl

@[simp, grind =]
theorem dvddvmImexStep_apply (dt dx τ f E FluxL FluxR : ℝ) :
    dvddvmImexStep dt dx τ f E FluxL FluxR =
      (f - (dt / dx) * (FluxR - FluxL) + (dt / τ) * E) / (1 + dt / τ) := by rfl

/-- The explicit update `dvddvmImexStep` solves the semi-implicit equation (`eq:sch_dvddvm`)
whenever `0 ≤ dt` and `0 < τ`. -/
theorem dvddvmImexStep_satisfies_imex_eq {dt dx τ : ℝ} (hdt : 0 ≤ dt) (hτ : 0 < τ)
    (f E FluxL FluxR : ℝ) :
    let f_next := dvddvmImexStep dt dx τ f E FluxL FluxR
    f_next = f - (dt / dx) * (FluxR - FluxL) + (dt / τ) * (E - f_next) := by
  have hden : 1 + dt / τ ≠ 0 := by positivity
  have hτ0 : τ ≠ 0 := hτ.ne'
  dsimp only
  rw [dvddvmImexStep_apply]
  field_simp [hden, hτ0]
  ring

/-- Convex-combination form of a first-order DVD-DVM IMEX step using wave speed `c`. -/
theorem dvddvmImexStep_firstOrder_convex_eq (dt dx τ c fL f fR E : ℝ) :
    dvddvmImexStep dt dx τ f E (dvddvmFirstOrderFlux c fL f)
        (dvddvmFirstOrderFlux c f fR) =
      ((1 - (dt / dx) * |c|) * f + ((dt / dx) * ((|c| + c) / 2)) * fL +
        ((dt / dx) * ((|c| - c) / 2)) * fR + (dt / τ) * E) / (1 + dt / τ) := by
  rw [dvddvmImexStep_apply, dvddvmFirstOrderFlux_eq, dvddvmFirstOrderFlux_eq]
  ring

/-- Nonnegativity preservation of the first-order DVD-DVM IMEX scheme under the CFL condition
`(dt / dx) * |c| ≤ 1` (`0 ≤ dt`, `0 < dx`, `0 < τ`). -/
theorem dvddvmImexStep_nonneg {dt dx τ c fL f fR E : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hτ : 0 < τ) (hcfl : (dt / dx) * |c| ≤ 1)
    (hfL : 0 ≤ fL) (hf : 0 ≤ f) (hfR : 0 ≤ fR) (hE : 0 ≤ E) :
    0 ≤ dvddvmImexStep dt dx τ f E (dvddvmFirstOrderFlux c fL f)
      (dvddvmFirstOrderFlux c f fR) := by
  rw [dvddvmImexStep_firstOrder_convex_eq]
  have hr : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hc_bnd := abs_le.mp (le_refl |c|)
  have h_mid : 0 ≤ 1 - (dt / dx) * |c| := sub_nonneg.mpr hcfl
  have h_plus : 0 ≤ (dt / dx) * ((|c| + c) / 2) :=
    mul_nonneg hr (div_nonneg (by linarith) zero_le_two)
  have h_minus : 0 ≤ (dt / dx) * ((|c| - c) / 2) :=
    mul_nonneg hr (div_nonneg (by linarith) zero_le_two)
  have h_src : 0 ≤ (dt / τ) * E := mul_nonneg (div_nonneg hdt hτ.le) hE
  have h_den : 0 < 1 + dt / τ := by positivity
  exact div_nonneg
    (add_nonneg (add_nonneg (add_nonneg (mul_nonneg h_mid hf) (mul_nonneg h_plus hfL))
      (mul_nonneg h_minus hfR)) h_src) h_den.le

/-- Strict positivity preservation of the first-order DVD-DVM IMEX scheme under the CFL condition
`(dt / dx) * |c| ≤ 1` (`0 ≤ dt`, `0 < dx`, `0 < τ`). -/
theorem dvddvmImexStep_pos {dt dx τ c fL f fR E : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hτ : 0 < τ) (hcfl : (dt / dx) * |c| ≤ 1)
    (hfL : 0 < fL) (hf : 0 < f) (hfR : 0 < fR) (hE : 0 ≤ E) :
    0 < dvddvmImexStep dt dx τ f E (dvddvmFirstOrderFlux c fL f)
      (dvddvmFirstOrderFlux c f fR) := by
  rw [dvddvmImexStep_firstOrder_convex_eq]
  have hr : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hc_bnd := abs_le.mp (le_refl |c|)
  have h_mid : 0 ≤ 1 - (dt / dx) * |c| := sub_nonneg.mpr hcfl
  have h_plus : 0 ≤ (dt / dx) * ((|c| + c) / 2) :=
    mul_nonneg hr (div_nonneg (by linarith) zero_le_two)
  have h_minus : 0 ≤ (dt / dx) * ((|c| - c) / 2) :=
    mul_nonneg hr (div_nonneg (by linarith) zero_le_two)
  have h_src : 0 ≤ (dt / τ) * E := mul_nonneg (div_nonneg hdt hτ.le) hE
  have h_den : 0 < 1 + dt / τ := by positivity
  let m₀ : ℝ := min f (min fL fR)
  have hm₀ : 0 < m₀ := lt_min hf (lt_min hfL hfR)
  have hcomb :
      m₀ ≤ (1 - (dt / dx) * |c|) * f + ((dt / dx) * ((|c| + c) / 2)) * fL +
        ((dt / dx) * ((|c| - c) / 2)) * fR := by
    have h1 : (1 - (dt / dx) * |c|) * m₀ ≤ (1 - (dt / dx) * |c|) * f :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) h_mid
    have h2 : ((dt / dx) * ((|c| + c) / 2)) * m₀ ≤ ((dt / dx) * ((|c| + c) / 2)) * fL :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) h_plus
    have h3 : ((dt / dx) * ((|c| - c) / 2)) * m₀ ≤ ((dt / dx) * ((|c| - c) / 2)) * fR :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) h_minus
    linarith
  exact div_pos (by linarith) h_den

private lemma dvddvmMacroVec_smul {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ)
    (c : ℝ) (g : ∀ m : Fin N, Fin (N' m) → ℝ) :
    dvddvmMacroVec l nodes dxi (fun m k ↦ c * g m k) = c • dvddvmMacroVec l nodes dxi g := by
  simp only [dvddvmMacroVec_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]; congr 1; ring

private lemma dvddvmMacroVec_add {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ)
    (g₁ g₂ : ∀ m : Fin N, Fin (N' m) → ℝ) :
    dvddvmMacroVec l nodes dxi (fun m k ↦ g₁ m k + g₂ m k) =
      dvddvmMacroVec l nodes dxi g₁ + dvddvmMacroVec l nodes dxi g₂ := by
  simp only [dvddvmMacroVec_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_mul, add_smul]

private lemma dvddvmMacroVec_sub {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ)
    (g₁ g₂ : ∀ m : Fin N, Fin (N' m) → ℝ) :
    dvddvmMacroVec l nodes dxi (fun m k ↦ g₁ m k - g₂ m k) =
      dvddvmMacroVec l nodes dxi g₁ - dvddvmMacroVec l nodes dxi g₂ := by
  simp only [dvddvmMacroVec_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sub_mul, sub_smul]

/-- Discrete telescopic conservation of total macroscopic mass, momentum, and energy across
periodic spatial cells `Fin (M + 1)` for the DVD-DVM IMEX scheme whenever `E` matches `f`'s
macroscopic moments in each cell (`dvddvmMacroVec l nodes dxi (E i) = dvddvmMacroVec ... (f i)`).
-/
theorem dvddvmImexStep_sum_conserve {D N M : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ)
    {dt dx τ : ℝ} (hdt : 0 ≤ dt) (hτ : 0 < τ)
    (f E FluxL FluxR Flux : Fin (M + 1) → ∀ m : Fin N, Fin (N' m) → ℝ)
    (hE : ∀ i : Fin (M + 1),
      dvddvmMacroVec l nodes dxi (E i) = dvddvmMacroVec l nodes dxi (f i))
    (hFluxR : ∀ i : Fin (M + 1), FluxR i = Flux i)
    (hFluxL : ∀ i : Fin (M + 1), FluxL i = Flux (i - 1)) :
    (∑ i : Fin (M + 1), dvddvmMacroVec l nodes dxi
      (fun m k ↦ dvddvmImexStep dt dx τ (f i m k) (E i m k) (FluxL i m k) (FluxR i m k))) =
      ∑ i : Fin (M + 1), dvddvmMacroVec l nodes dxi (f i) := by
  have hden : 1 + dt / τ ≠ 0 := by positivity
  let f_next : Fin (M + 1) → ∀ m : Fin N, Fin (N' m) → ℝ :=
    fun i m k ↦ dvddvmImexStep dt dx τ (f i m k) (E i m k) (FluxL i m k) (FluxR i m k)
  have hcell : ∀ i : Fin (M + 1),
      (1 + dt / τ) • dvddvmMacroVec l nodes dxi (f_next i) =
        dvddvmMacroVec l nodes dxi (f i) -
          (dt / dx) • (dvddvmMacroVec l nodes dxi (Flux i) -
            dvddvmMacroVec l nodes dxi (Flux (i - 1))) +
          (dt / τ) • dvddvmMacroVec l nodes dxi (E i) := by
    intro i
    have hpt : (fun m k ↦ (1 + dt / τ) * f_next i m k) = fun m k ↦
        f i m k - (dt / dx) * (Flux i m k - Flux (i - 1) m k) + (dt / τ) * E i m k := by
      ext m k
      dsimp only [f_next]
      rw [dvddvmImexStep_apply, hFluxR i, hFluxL i]
      exact mul_div_cancel₀ _ hden
    rw [← dvddvmMacroVec_smul, hpt, dvddvmMacroVec_add, dvddvmMacroVec_sub,
      dvddvmMacroVec_smul, dvddvmMacroVec_sub, dvddvmMacroVec_smul]
  have hsum :
      (1 + dt / τ) • (∑ i : Fin (M + 1), dvddvmMacroVec l nodes dxi (f_next i)) =
        (1 + dt / τ) • (∑ i : Fin (M + 1), dvddvmMacroVec l nodes dxi (f i)) := by
    have htel :
        (∑ i : Fin (M + 1),
          (dvddvmMacroVec l nodes dxi (Flux i) -
            dvddvmMacroVec l nodes dxi (Flux (i - 1)))) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hshift :
          (∑ i : Fin (M + 1), dvddvmMacroVec l nodes dxi (Flux (i - 1))) =
            ∑ i : Fin (M + 1), dvddvmMacroVec l nodes dxi (Flux i) :=
        Fintype.sum_equiv (Equiv.subRight (1 : Fin (M + 1))) _ _ fun _ ↦ rfl
      rw [hshift, sub_self]
    calc
      (1 + dt / τ) • (∑ i : Fin (M + 1), dvddvmMacroVec l nodes dxi (f_next i))
          = ∑ i : Fin (M + 1), (1 + dt / τ) • dvddvmMacroVec l nodes dxi (f_next i) :=
            Finset.smul_sum
      _ = ∑ i : Fin (M + 1),
            (dvddvmMacroVec l nodes dxi (f i) -
              (dt / dx) • (dvddvmMacroVec l nodes dxi (Flux i) -
                dvddvmMacroVec l nodes dxi (Flux (i - 1))) +
              (dt / τ) • dvddvmMacroVec l nodes dxi (E i)) :=
            Finset.sum_congr rfl fun i _ ↦ hcell i
      _ = (∑ i : Fin (M + 1), dvddvmMacroVec l nodes dxi (f i)) -
            (dt / dx) • (∑ i : Fin (M + 1),
              (dvddvmMacroVec l nodes dxi (Flux i) -
                dvddvmMacroVec l nodes dxi (Flux (i - 1)))) +
            (dt / τ) • (∑ i : Fin (M + 1), dvddvmMacroVec l nodes dxi (E i)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
      _ = (∑ i : Fin (M + 1), dvddvmMacroVec l nodes dxi (f i)) +
            (dt / τ) • (∑ i : Fin (M + 1), dvddvmMacroVec l nodes dxi (f i)) := by
            rw [htel, smul_zero, sub_zero]
            congr 2
            exact Finset.sum_congr rfl fun i _ ↦ hE i
      _ = (1 + dt / τ) • (∑ i : Fin (M + 1), dvddvmMacroVec l nodes dxi (f i)) := by
            rw [add_smul, one_smul]
  exact smul_right_injective _ hden hsum

/-! ## Section 5.1.2: DVD-EQMOM IMEX Scheme & Half-Range Flux
(`eq:sch_dvdeqmom`, `eq:flux_mom_2`) -/

/-- Explicit closed-form update solving the semi-implicit DVD-EQMOM IMEX step (`eq:sch_dvdeqmom`),
with `c₁ = l_m · e_1`. -/
noncomputable def dvdeqmomImexStep (dt dx τ c₁ M M_E FluxL FluxR : ℝ) : ℝ :=
  (M - (dt / dx) * c₁ * (FluxR - FluxL) + (dt / τ) * M_E) / (1 + dt / τ)

theorem dvdeqmomImexStep_def (dt dx τ c₁ M M_E FluxL FluxR : ℝ) :
    dvdeqmomImexStep dt dx τ c₁ M M_E FluxL FluxR =
      (M - (dt / dx) * c₁ * (FluxR - FluxL) + (dt / τ) * M_E) / (1 + dt / τ) := by rfl

@[simp, grind =]
theorem dvdeqmomImexStep_apply (dt dx τ c₁ M M_E FluxL FluxR : ℝ) :
    dvdeqmomImexStep dt dx τ c₁ M M_E FluxL FluxR =
      (M - (dt / dx) * c₁ * (FluxR - FluxL) + (dt / τ) * M_E) / (1 + dt / τ) := by rfl

/-- The explicit update `dvdeqmomImexStep` satisfies the semi-implicit moment equation
(`eq:sch_dvdeqmom`) whenever `0 ≤ dt` and `0 < τ`. -/
theorem dvdeqmomImexStep_satisfies_imex_eq {dt dx τ : ℝ} (hdt : 0 ≤ dt) (hτ : 0 < τ)
    (c₁ M M_E FluxL FluxR : ℝ) :
    let M_next := dvdeqmomImexStep dt dx τ c₁ M M_E FluxL FluxR
    M_next = M - (dt / dx) * c₁ * (FluxR - FluxL) + (dt / τ) * (M_E - M_next) := by
  have hden : 1 + dt / τ ≠ 0 := by positivity
  have hτ0 : τ ≠ 0 := hτ.ne'
  dsimp only
  rw [dvdeqmomImexStep_apply]
  field_simp [hden, hτ0]
  ring

private lemma dvdeqmomImexStep_sum_cell_eq {cellCount : ℕ} {dt dx τ c₁ : ℝ}
    (hden : 1 + dt / τ ≠ 0) (M M_E FluxL FluxR Flux : Fin (cellCount + 1) → ℝ)
    (hR : ∀ i, FluxR i = Flux i) (hL : ∀ i, FluxL i = Flux (i - 1)) :
    (1 + dt / τ) * (∑ i : Fin (cellCount + 1),
        dvdeqmomImexStep dt dx τ c₁ (M i) (M_E i) (FluxL i) (FluxR i)) =
      (∑ i : Fin (cellCount + 1), M i) + (dt / τ) * (∑ i : Fin (cellCount + 1), M_E i) := by
  have htel : (∑ i : Fin (cellCount + 1), (Flux i - Flux (i - 1))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift :
        (∑ i : Fin (cellCount + 1), Flux (i - 1)) = ∑ i : Fin (cellCount + 1), Flux i :=
      Fintype.sum_equiv (Equiv.subRight (1 : Fin (cellCount + 1))) _ _ fun _ ↦ rfl
    rw [hshift, sub_self]
  rw [Finset.mul_sum]
  calc
    ∑ i : Fin (cellCount + 1),
        (1 + dt / τ) * dvdeqmomImexStep dt dx τ c₁ (M i) (M_E i) (FluxL i) (FluxR i)
        = ∑ i : Fin (cellCount + 1),
            (M i - (dt / dx) * c₁ * (Flux i - Flux (i - 1)) + (dt / τ) * M_E i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dvdeqmomImexStep_apply, hR i, hL i, mul_div_cancel₀ _ hden]
    _ = (∑ i : Fin (cellCount + 1), M i) -
          (dt / dx) * c₁ * (∑ i : Fin (cellCount + 1), (Flux i - Flux (i - 1))) +
          (dt / τ) * (∑ i : Fin (cellCount + 1), M_E i) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ i : Fin (cellCount + 1), M i) + (dt / τ) * (∑ i : Fin (cellCount + 1), M_E i) := by
          rw [htel, mul_zero, sub_zero]

/-- Periodic telescopic conservation of the macroscopic `(ρ, ρ U, ρ E)` vector
(`eq:dvdm_mom_macdef`) for the DVD-EQMOM IMEX scheme over `Fin (cellCount + 1)` cells. -/
theorem dvdeqmomImexStep_sum_conserve {D N cellCount : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    {dt dx τ : ℝ} (hdt : 0 ≤ dt) (hτ : 0 < τ) (c₁ : Fin N → ℝ)
    (M M_E FluxL FluxR Flux : Fin (cellCount + 1) → Fin N → ℕ → ℝ)
    (hE0 : ∀ i : Fin (cellCount + 1), ∑ m : Fin N, M_E i m 0 = ∑ m : Fin N, M i m 0)
    (hE1 : ∀ i : Fin (cellCount + 1),
      ∑ m : Fin N, M_E i m 1 • l m = ∑ m : Fin N, M i m 1 • l m)
    (hE2 : ∀ i : Fin (cellCount + 1),
      ∑ m : Fin N, M_E i m 2 / 2 = ∑ m : Fin N, M i m 2 / 2)
    (hFluxR : ∀ i m k, FluxR i m k = Flux i m k)
    (hFluxL : ∀ i m k, FluxL i m k = Flux (i - 1) m k) :
    let M_next : Fin (cellCount + 1) → Fin N → ℕ → ℝ := fun i m k ↦
      dvdeqmomImexStep dt dx τ (c₁ m) (M i m k) (M_E i m k)
        (FluxL i m (k + 1)) (FluxR i m (k + 1))
    (∑ i : Fin (cellCount + 1), dvdmPack (∑ m : Fin N, M_next i m 0)
        (∑ m : Fin N, M_next i m 1 • l m) (∑ m : Fin N, M_next i m 2 / 2)) =
      ∑ i : Fin (cellCount + 1), dvdmPack (∑ m : Fin N, M i m 0)
        (∑ m : Fin N, M i m 1 • l m) (∑ m : Fin N, M i m 2 / 2) := by
  have hden : 1 + dt / τ ≠ 0 := by positivity
  dsimp only
  have hmom : ∀ (m : Fin N) (k : ℕ),
      (1 + dt / τ) * (∑ i : Fin (cellCount + 1),
          dvdeqmomImexStep dt dx τ (c₁ m) (M i m k) (M_E i m k)
            (FluxL i m (k + 1)) (FluxR i m (k + 1))) =
        (∑ i : Fin (cellCount + 1), M i m k) +
          (dt / τ) * (∑ i : Fin (cellCount + 1), M_E i m k) := fun m k ↦
    dvdeqmomImexStep_sum_cell_eq hden (fun i ↦ M i m k) (fun i ↦ M_E i m k)
      (fun i ↦ FluxL i m (k + 1)) (fun i ↦ FluxR i m (k + 1)) (fun i ↦ Flux i m (k + 1))
      (fun i ↦ hFluxR i m (k + 1)) (fun i ↦ hFluxL i m (k + 1))
  rw [dvdmPack_sum, dvdmPack_sum]
  refine dvdm_ext ?_ ?_ ?_
  · simp only [dvdmHead_dvdmPack]
    refine mul_left_cancel₀ hden ?_
    calc
      (1 + dt / τ) * ∑ i : Fin (cellCount + 1), ∑ m : Fin N,
          dvdeqmomImexStep dt dx τ (c₁ m) (M i m 0) (M_E i m 0)
            (FluxL i m 1) (FluxR i m 1)
          = ∑ m : Fin N, (1 + dt / τ) * ∑ i : Fin (cellCount + 1),
              dvdeqmomImexStep dt dx τ (c₁ m) (M i m 0) (M_E i m 0)
                (FluxL i m 1) (FluxR i m 1) := by
            rw [Finset.sum_comm, Finset.mul_sum]
      _ = (∑ m : Fin N, ∑ i : Fin (cellCount + 1), M i m 0) +
            (dt / τ) * (∑ m : Fin N, ∑ i : Fin (cellCount + 1), M_E i m 0) := by
            simp_rw [hmom _ 0, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (1 + dt / τ) * ∑ i : Fin (cellCount + 1), ∑ m : Fin N, M i m 0 := by
            have hEsum : (∑ m : Fin N, ∑ i : Fin (cellCount + 1), M_E i m 0) =
                ∑ m : Fin N, ∑ i : Fin (cellCount + 1), M i m 0 := by
              rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ hE0 i
            rw [hEsum, Finset.sum_comm]; ring
  · simp only [dvdmMid_dvdmPack]
    refine smul_right_injective _ hden ?_
    calc
      (1 + dt / τ) • ∑ i : Fin (cellCount + 1), ∑ m : Fin N,
          dvdeqmomImexStep dt dx τ (c₁ m) (M i m 1) (M_E i m 1)
            (FluxL i m 2) (FluxR i m 2) • l m
          = ∑ m : Fin N, ((1 + dt / τ) * ∑ i : Fin (cellCount + 1),
              dvdeqmomImexStep dt dx τ (c₁ m) (M i m 1) (M_E i m 1)
                (FluxL i m 2) (FluxR i m 2)) • l m := by
            rw [Finset.sum_comm, Finset.smul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_smul, smul_smul]
      _ = (∑ m : Fin N, ∑ i : Fin (cellCount + 1), M i m 1 • l m) +
            (dt / τ) • (∑ m : Fin N, ∑ i : Fin (cellCount + 1), M_E i m 1 • l m) := by
            simp_rw [hmom _ 1, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
              ← Finset.sum_smul]
      _ = (1 + dt / τ) • ∑ i : Fin (cellCount + 1), ∑ m : Fin N, M i m 1 • l m := by
            have hEsum : (∑ m : Fin N, ∑ i : Fin (cellCount + 1), M_E i m 1 • l m) =
                ∑ m : Fin N, ∑ i : Fin (cellCount + 1), M i m 1 • l m := by
              rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ hE1 i
            rw [hEsum, Finset.sum_comm, add_smul, one_smul]
  · simp only [dvdmLast_dvdmPack]
    refine mul_left_cancel₀ hden ?_
    have hEsum : (∑ m : Fin N, ∑ i : Fin (cellCount + 1), M_E i m 2) =
        ∑ m : Fin N, ∑ i : Fin (cellCount + 1), M i m 2 := by
      rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := hE2 i
      simp_rw [← Finset.sum_div] at hi
      linarith
    simp_rw [← Finset.sum_div]
    rw [mul_div_assoc', Finset.sum_comm, Finset.mul_sum]
    simp_rw [hmom _ 2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hEsum, Finset.sum_comm, mul_div_assoc']
    congr 1
    ring

/-- Kinetic-based numerical flux `F^n_{m, k+1, i+1/2}` for the 1-D DVD-EQMOM scheme (`L759–762`),
where `l₁ = l_m · e_1`. -/
noncomputable def dvdeqmomKineticFlux (k : ℕ) (l₁ : ℝ) (fL fR Φ : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ ξ : ℝ, ξ ^ k * (ξ * (fR ξ + fL ξ) - Real.sign l₁ * |ξ| * (fR ξ - fL ξ - Φ ξ))

theorem dvdeqmomKineticFlux_def (k : ℕ) (l₁ : ℝ) (fL fR Φ : ℝ → ℝ) :
    dvdeqmomKineticFlux k l₁ fL fR Φ =
      (1 / 2 : ℝ) *
        ∫ ξ : ℝ, ξ ^ k * (ξ * (fR ξ + fL ξ) - Real.sign l₁ * |ξ| * (fR ξ - fL ξ - Φ ξ)) := by
  rfl

@[simp, grind =]
theorem dvdeqmomKineticFlux_apply (k : ℕ) (l₁ : ℝ) (fL fR Φ : ℝ → ℝ) :
    dvdeqmomKineticFlux k l₁ fL fR Φ =
      (1 / 2 : ℝ) *
        ∫ ξ : ℝ, ξ ^ k * (ξ * (fR ξ + fL ξ) - Real.sign l₁ * |ξ| * (fR ξ - fL ξ - Φ ξ)) := by
  rfl

private lemma dvdeqmomFirstOrder_integrable {k : ℕ} {l₁ : ℝ} {fL fR : ℝ → ℝ}
    (hl₁ : l₁ ≠ 0)
    (hfL : Integrable (fun ξ : ℝ ↦ ξ ^ (k + 1) * fL ξ))
    (hfR : Integrable (fun ξ : ℝ ↦ ξ ^ (k + 1) * fR ξ)) :
    Integrable (fun ξ : ℝ ↦
      ξ ^ k * (ξ * (fR ξ + fL ξ) - Real.sign l₁ * |ξ| * (fR ξ - fL ξ - 0))) := by
  rcases lt_or_gt_of_ne hl₁ with hl_neg | hl_pos
  · have hfn :
        (fun ξ : ℝ ↦
          ξ ^ k * (ξ * (fR ξ + fL ξ) - Real.sign l₁ * |ξ| * (fR ξ - fL ξ - 0))) =
        fun ξ ↦
          2 * Set.indicator (Set.Ioi (0 : ℝ)) (fun ξ ↦ ξ ^ (k + 1) * fR ξ) ξ +
            2 * Set.indicator (Set.Iic (0 : ℝ)) (fun ξ ↦ ξ ^ (k + 1) * fL ξ) ξ := by
      ext ξ
      rw [Real.sign_of_neg hl_neg]
      by_cases hξ : 0 < ξ
      · have hnot : ξ ∉ Set.Iic (0 : ℝ) := fun hm ↦ (not_le.mpr hξ) (Set.mem_Iic.mp hm)
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hξ), Set.indicator_of_notMem hnot,
          abs_of_pos hξ, pow_succ]
        ring
      · have hle : ξ ≤ 0 := not_lt.mp hξ
        have hnot : ξ ∉ Set.Ioi (0 : ℝ) := fun hm ↦ hξ (Set.mem_Ioi.mp hm)
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem (Set.mem_Iic.mpr hle),
          abs_of_nonpos hle, pow_succ]
        ring
    rw [hfn]
    exact ((hfR.indicator measurableSet_Ioi).const_mul 2).add
      ((hfL.indicator measurableSet_Iic).const_mul 2)
  · have hfn :
        (fun ξ : ℝ ↦
          ξ ^ k * (ξ * (fR ξ + fL ξ) - Real.sign l₁ * |ξ| * (fR ξ - fL ξ - 0))) =
        fun ξ ↦
          2 * Set.indicator (Set.Ioi (0 : ℝ)) (fun ξ ↦ ξ ^ (k + 1) * fL ξ) ξ +
            2 * Set.indicator (Set.Iic (0 : ℝ)) (fun ξ ↦ ξ ^ (k + 1) * fR ξ) ξ := by
      ext ξ
      rw [Real.sign_of_pos hl_pos]
      by_cases hξ : 0 < ξ
      · have hnot : ξ ∉ Set.Iic (0 : ℝ) := fun hm ↦ (not_le.mpr hξ) (Set.mem_Iic.mp hm)
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hξ), Set.indicator_of_notMem hnot,
          abs_of_pos hξ, pow_succ]
        ring
      · have hle : ξ ≤ 0 := not_lt.mp hξ
        have hnot : ξ ∉ Set.Ioi (0 : ℝ) := fun hm ↦ hξ (Set.mem_Ioi.mp hm)
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem (Set.mem_Iic.mpr hle),
          abs_of_nonpos hle, pow_succ]
        ring
    rw [hfn]
    exact ((hfL.indicator measurableSet_Ioi).const_mul 2).add
      ((hfR.indicator measurableSet_Iic).const_mul 2)

/-- First-order (`Φ = 0`) kinetic flux splitting when `0 < l₁` (`eq:flux_mom_2`, first case). -/
theorem dvdeqmomKineticFlux_firstOrder_eq_upwind_pos {k : ℕ} {l₁ : ℝ} (hl₁ : 0 < l₁)
    {fL fR : ℝ → ℝ} (hfL : Integrable (fun ξ : ℝ ↦ ξ ^ (k + 1) * fL ξ))
    (hfR : Integrable (fun ξ : ℝ ↦ ξ ^ (k + 1) * fR ξ)) :
    dvdeqmomKineticFlux k l₁ fL fR 0 =
      (∫ ξ in Set.Ioi (0 : ℝ), ξ ^ (k + 1) * fL ξ) +
        (∫ ξ in Set.Iic (0 : ℝ), ξ ^ (k + 1) * fR ξ) := by
  have hint := dvdeqmomFirstOrder_integrable hl₁.ne' hfL hfR
  have hsplit := (MeasureTheory.integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint).symm
  rw [Set.compl_Iic] at hsplit
  have hpos_int :
      (∫ ξ in Set.Ioi (0 : ℝ),
        ξ ^ k * (ξ * (fR ξ + fL ξ) - Real.sign l₁ * |ξ| * (fR ξ - fL ξ - 0))) =
      2 * ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ (k + 1) * fL ξ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
    rw [Real.sign_of_pos hl₁, abs_of_pos hξ, pow_succ, sub_zero]
    ring
  have hneg_int :
      (∫ ξ in Set.Iic (0 : ℝ),
        ξ ^ k * (ξ * (fR ξ + fL ξ) - Real.sign l₁ * |ξ| * (fR ξ - fL ξ - 0))) =
      2 * ∫ ξ in Set.Iic (0 : ℝ), ξ ^ (k + 1) * fR ξ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun ξ hξ ↦ ?_
    rw [Real.sign_of_pos hl₁, abs_of_nonpos hξ, pow_succ, sub_zero]
    ring
  rw [dvdeqmomKineticFlux_apply]
  change (1 / 2 : ℝ) * (∫ ξ : ℝ,
      ξ ^ k * (ξ * (fR ξ + fL ξ) - Real.sign l₁ * |ξ| * (fR ξ - fL ξ - 0))) = _
  rw [hsplit, hneg_int, hpos_int]
  ring

/-- First-order (`Φ = 0`) kinetic flux splitting when `l₁ < 0` (`eq:flux_mom_2`, second case). -/
theorem dvdeqmomKineticFlux_firstOrder_eq_upwind_neg {k : ℕ} {l₁ : ℝ} (hl₁ : l₁ < 0)
    {fL fR : ℝ → ℝ} (hfL : Integrable (fun ξ : ℝ ↦ ξ ^ (k + 1) * fL ξ))
    (hfR : Integrable (fun ξ : ℝ ↦ ξ ^ (k + 1) * fR ξ)) :
    dvdeqmomKineticFlux k l₁ fL fR 0 =
      (∫ ξ in Set.Ioi (0 : ℝ), ξ ^ (k + 1) * fR ξ) +
        (∫ ξ in Set.Iic (0 : ℝ), ξ ^ (k + 1) * fL ξ) := by
  have hint := dvdeqmomFirstOrder_integrable hl₁.ne hfL hfR
  have hsplit := (MeasureTheory.integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint).symm
  rw [Set.compl_Iic] at hsplit
  have hpos_int :
      (∫ ξ in Set.Ioi (0 : ℝ),
        ξ ^ k * (ξ * (fR ξ + fL ξ) - Real.sign l₁ * |ξ| * (fR ξ - fL ξ - 0))) =
      2 * ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ (k + 1) * fR ξ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
    rw [Real.sign_of_neg hl₁, abs_of_pos hξ, pow_succ, sub_zero]
    ring
  have hneg_int :
      (∫ ξ in Set.Iic (0 : ℝ),
        ξ ^ k * (ξ * (fR ξ + fL ξ) - Real.sign l₁ * |ξ| * (fR ξ - fL ξ - 0))) =
      2 * ∫ ξ in Set.Iic (0 : ℝ), ξ ^ (k + 1) * fL ξ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun ξ hξ ↦ ?_
    rw [Real.sign_of_neg hl₁, abs_of_nonpos hξ, pow_succ, sub_zero]
    ring
  rw [dvdeqmomKineticFlux_apply]
  change (1 / 2 : ℝ) * (∫ ξ : ℝ,
      ξ ^ k * (ξ * (fR ξ + fL ξ) - Real.sign l₁ * |ξ| * (fR ξ - fL ξ - 0))) = _
  rw [hsplit, hneg_int, hpos_int]
  ring

/-- Combined first-order (`Φ = 0`) kinetic-based upwind half-range flux identity
(`eq:flux_mom_2`). -/
theorem dvdeqmomKineticFlux_firstOrder_eq_upwind {k : ℕ} (l₁ : ℝ) {fL fR : ℝ → ℝ}
    (hfL : Integrable (fun ξ : ℝ ↦ ξ ^ (k + 1) * fL ξ))
    (hfR : Integrable (fun ξ : ℝ ↦ ξ ^ (k + 1) * fR ξ)) :
    (0 < l₁ → dvdeqmomKineticFlux k l₁ fL fR 0 =
      (∫ ξ in Set.Ioi (0 : ℝ), ξ ^ (k + 1) * fL ξ) +
        (∫ ξ in Set.Iic (0 : ℝ), ξ ^ (k + 1) * fR ξ)) ∧
    (l₁ < 0 → dvdeqmomKineticFlux k l₁ fL fR 0 =
      (∫ ξ in Set.Ioi (0 : ℝ), ξ ^ (k + 1) * fR ξ) +
        (∫ ξ in Set.Iic (0 : ℝ), ξ ^ (k + 1) * fL ξ)) :=
  ⟨fun h ↦ dvdeqmomKineticFlux_firstOrder_eq_upwind_pos h hfL hfR,
   fun h ↦ dvdeqmomKineticFlux_firstOrder_eq_upwind_neg h hfL hfR⟩

/-- Moment integrability of a Gaussian-EQMOM ansatz (`eq:eqmom_assump`) with `0 < ϑ`. -/
theorem integrable_pow_mul_eqmomAnsatz {n : ℕ} (w v : Fin n → ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ)
    {f : ℝ → ℝ} (hf : ∀ ξ, f ξ = ∑ α : Fin n, w α * gaussianPDFReal (v α) ϑ.toNNReal ξ)
    (k : ℕ) :
    Integrable (fun ξ : ℝ ↦ ξ ^ k * f ξ) := by
  have hϑ_ne : ϑ.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hϑ).ne'
  have heq : (fun ξ : ℝ ↦ ξ ^ k * f ξ) =
      fun ξ ↦ ∑ α : Fin n, w α * (ξ ^ k * gaussianPDFReal (v α) ϑ.toNNReal ξ) := by
    ext ξ; rw [hf ξ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun α _ ↦
    (KineticTransport.integrable_pow_mul_gaussianPDFReal (v α) hϑ_ne k).const_mul (w α)

/-- Positive half-range flux integral of a Gaussian-EQMOM ansatz (`L781`, `+` branch). -/
theorem dvdeqmomHalfFluxPos_eq_sum_gaussianHalfMoment {n : ℕ} (k : ℕ) (w v : Fin n → ℝ)
    {ϑ : ℝ} (hϑ : 0 < ϑ) {f : ℝ → ℝ}
    (hf : ∀ ξ, f ξ = ∑ α : Fin n, w α * gaussianPDFReal (v α) ϑ.toNNReal ξ) :
    (∫ ξ in Set.Ioi (0 : ℝ), ξ ^ (k + 1) * f ξ) =
      ∑ α : Fin n, w α * KineticTransport.gaussianHalfMomentPos (k + 1) (v α) ϑ := by
  have hϑ_ne : ϑ.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hϑ).ne'
  have heq : (fun ξ : ℝ ↦ ξ ^ (k + 1) * f ξ) =
      fun ξ ↦ ∑ α : Fin n, w α * (ξ ^ (k + 1) * gaussianPDFReal (v α) ϑ.toNNReal ξ) := by
    ext ξ; rw [hf ξ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [heq, integral_finsetSum Finset.univ fun α _ ↦
    ((KineticTransport.integrable_pow_mul_gaussianPDFReal (v α) hϑ_ne (k + 1)).const_mul
      (w α)).integrableOn]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_const_mul, KineticTransport.gaussianHalfMomentPos_def]

/-- Negative half-range flux integral of a Gaussian-EQMOM ansatz (`L781`, `-` branch). -/
theorem dvdeqmomHalfFluxNeg_eq_sum_gaussianHalfMoment {n : ℕ} (k : ℕ) (w v : Fin n → ℝ)
    {ϑ : ℝ} (hϑ : 0 < ϑ) {f : ℝ → ℝ}
    (hf : ∀ ξ, f ξ = ∑ α : Fin n, w α * gaussianPDFReal (v α) ϑ.toNNReal ξ) :
    (∫ ξ in Set.Iic (0 : ℝ), ξ ^ (k + 1) * f ξ) =
      ∑ α : Fin n, w α * KineticTransport.gaussianHalfMomentNeg (k + 1) (v α) ϑ := by
  have hϑ_ne : ϑ.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hϑ).ne'
  have heq : (fun ξ : ℝ ↦ ξ ^ (k + 1) * f ξ) =
      fun ξ ↦ ∑ α : Fin n, w α * (ξ ^ (k + 1) * gaussianPDFReal (v α) ϑ.toNNReal ξ) := by
    ext ξ; rw [hf ξ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [heq, integral_finsetSum Finset.univ fun α _ ↦
    ((KineticTransport.integrable_pow_mul_gaussianPDFReal (v α) hϑ_ne (k + 1)).const_mul
      (w α)).integrableOn]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_const_mul, KineticTransport.gaussianHalfMomentNeg_def]

/-- Exact `k`-th equilibrium moment evaluation `M_{E,m,k} = ρ_m Δ_k(u_m, σ²)` (`L787`). -/
theorem dvdmEquilMoment_eq_dirDensity_mul_gaussianMoment {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) {α : EuclideanSpace ℝ (Fin (D + 2))}
    (hα : α ∈ dvdmDomain) (m : Fin N) (k : ℕ) :
    (∫ ξ : ℝ, ξ ^ k * dvdmExpEquil l α m ξ) =
      dvdmDirDensity l α m *
        KineticTransport.gaussianMoment k (dvdmDirVel l α m) (dvdmSigmaSq α) := by
  have hσ_pos : 0 < dvdmSigmaSq α := dvdmSigmaSq_pos hα
  have heq : (fun ξ : ℝ ↦ ξ ^ k * dvdmExpEquil l α m ξ) =
      fun ξ ↦ dvdmDirDensity l α m *
        (ξ ^ k * gaussianPDFReal (dvdmDirVel l α m) (dvdmSigmaSq α).toNNReal ξ) := by
    ext ξ; rw [dvdmExpEquil_eq_gaussianPDFReal l hα m ξ]; ring
  rw [heq, integral_const_mul,
    KineticTransport.integral_pow_mul_gaussianPDFReal (dvdmDirVel l α m) hσ_pos k]

/-! ## Section 5.2: Equilibrium Computation (`sec:diseq_comp`, L791–818) -/

/-- Explicit dual gradient formula `∇_α J(α)` in terms of `(ρ_m, u_m, σ²)` (`L805`). -/
noncomputable def dvdmDualGradFormula {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (ρVec α : EuclideanSpace ℝ (Fin (D + 2))) : EuclideanSpace ℝ (Fin (D + 2)) :=
  dvdmPack (∑ m : Fin N, dvdmDirDensity l α m)
    (∑ m : Fin N, (dvdmDirDensity l α m * dvdmDirVel l α m) • l m)
    (∑ m : Fin N, dvdmDirDensity l α m * (dvdmDirVel l α m ^ 2 + dvdmSigmaSq α) / 2) - ρVec

theorem dvdmDualGradFormula_def {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (ρVec α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmDualGradFormula l ρVec α =
      dvdmPack (∑ m : Fin N, dvdmDirDensity l α m)
        (∑ m : Fin N, (dvdmDirDensity l α m * dvdmDirVel l α m) • l m)
        (∑ m : Fin N, dvdmDirDensity l α m * (dvdmDirVel l α m ^ 2 + dvdmSigmaSq α) / 2) -
        ρVec := by
  rfl

@[simp, grind =]
theorem dvdmDualGradFormula_apply {D N : ℕ} (l : Fin N → EuclideanSpace ℝ (Fin D))
    (ρVec α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmDualGradFormula l ρVec α =
      dvdmPack (∑ m : Fin N, dvdmDirDensity l α m)
        (∑ m : Fin N, (dvdmDirDensity l α m * dvdmDirVel l α m) • l m)
        (∑ m : Fin N, dvdmDirDensity l α m * (dvdmDirVel l α m ^ 2 + dvdmSigmaSq α) / 2) -
        ρVec := by
  rfl

/-- On `dvdmDomain`, `dvdmDualGradFormula` equals `dvdmMacroVec l (dvdmExpEquil l α) - ρVec`. -/
theorem dvdmDualGradFormula_eq_macroVec_sub {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (ρVec : EuclideanSpace ℝ (Fin (D + 2)))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) :
    dvdmDualGradFormula l ρVec α = dvdmMacroVec l (dvdmExpEquil l α) - ρVec := by
  rw [dvdmDualGradFormula_apply, dvdmMacroVec_dvdmExpEquil l hα]

/-- Exact explicit gradient formula (`L805`) for `dvdmDualObj l ρVec` on `dvdmDomain`. -/
theorem hasGradientAt_dvdmDualObj_formula {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (ρVec : EuclideanSpace ℝ (Fin (D + 2)))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) :
    HasGradientAt (dvdmDualObj l ρVec) (dvdmDualGradFormula l ρVec α) α := by
  rw [dvdmDualGradFormula_eq_macroVec_sub l ρVec hα]
  exact hasGradientAt_dvdmDualObj l ρVec hα

/-- Existence of an Armijo-Goldstein backtracking step `l_r ∈ (0, 1)` keeping `α - l_r • g` inside
`dvdmDomain` and strictly decreasing `dvdmDualObj` (`L809`). -/
theorem exists_armijo_step_dvdmDualObj {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (ρVec : EuclideanSpace ℝ (Fin (D + 2)))
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain)
    (hg : dvdmDualGradFormula l ρVec α ≠ 0) {c₁ : ℝ} (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < 1) :
    let g := dvdmDualGradFormula l ρVec α
    ∃ l_r ∈ Set.Ioo (0 : ℝ) 1,
      α - l_r • g ∈ dvdmDomain ∧
        Optimization.SatisfiesArmijo (fun t ↦ dvdmDualObj l ρVec (α - t • g)) c₁ l_r ∧
        dvdmDualObj l ρVec (α - l_r • g) < dvdmDualObj l ρVec α := by
  let g := dvdmDualGradFormula l ρVec α
  let φ : ℝ → ℝ := fun t ↦ dvdmDualObj l ρVec (α - t • g)
  have hopen_line : IsOpen {t : ℝ | α - t • g ∈ dvdmDomain} :=
    isOpen_dvdmDomain.preimage (continuous_const.sub (continuous_id.smul continuous_const))
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | α - t • g ∈ dvdmDomain} := by simpa using hα
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen_line 0 h0_mem
  have hray : HasDerivAt (fun t : ℝ ↦ α - t • g) (-g) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_sub α
  have hgrad0 :
      HasFDerivAt (dvdmDualObj l ρVec)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (D + 2))) g) (α - (0 : ℝ) • g) := by
    rw [zero_smul, sub_zero]
    exact (hasGradientAt_dvdmDualObj_formula l ρVec hα).hasFDerivAt
  have hφ0 : HasDerivAt φ (-‖g‖ ^ 2) 0 := by
    refine (hgrad0.comp_hasDerivAt 0 hray).congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  have hd0_neg : deriv φ 0 < 0 := by
    rw [hφ0.deriv]
    exact neg_neg_iff_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hg))
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t⁻¹ * (φ t - φ 0) < c₁ * deriv φ 0 := by
    have hlim := hφ0.tendsto_slope_zero_right
    have hlt : -‖g‖ ^ 2 < c₁ * deriv φ 0 := by
      rw [hφ0.deriv]
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hg)]
    simpa [zero_add, smul_eq_mul] using hlim.eventually (gt_mem_nhds hlt)
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hev
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hev
  let l_r : ℝ := min (1 / 2 : ℝ) (min (r₁ / 2) (δ / 2))
  have hl_r_pos : 0 < l_r := lt_min (by norm_num) (lt_min (half_pos hr₁_pos) (half_pos hδ_pos))
  have hl_r_lt1 : l_r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hl_r_mem : l_r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hl_r_pos, hl_r_lt1⟩
  have hl_r_r₁ : l_r < r₁ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁_pos))
  have hl_r_δ : l_r < δ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
  have hdom : α - l_r • g ∈ dvdmDomain := by
    refine hr₁_sub ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hl_r_pos.le]
    exact hl_r_r₁
  have hslope : l_r⁻¹ * (φ l_r - φ 0) < c₁ * deriv φ 0 := hδ_sub ⟨hl_r_pos, hl_r_δ⟩
  have harm_le : φ l_r ≤ φ 0 + c₁ * l_r * deriv φ 0 := by
    have hmul : φ l_r - φ 0 < l_r * (c₁ * deriv φ 0) :=
      (inv_mul_lt_iff₀ hl_r_pos).mp hslope
    linarith
  have harm : Optimization.SatisfiesArmijo φ c₁ l_r :=
    (Optimization.satisfiesArmijo_iff φ c₁ l_r).mpr ⟨hl_r_pos, harm_le⟩
  have hdec : dvdmDualObj l ρVec (α - l_r • g) < dvdmDualObj l ρVec α := by
    simpa [φ] using harm.lt_zero hc₁_pos hd0_neg
  exact ⟨l_r, hl_r_mem, hdom, harm, hdec⟩

/-- Mass-rescaling shift on the scalar head multiplier `α₀` (`L811–813`):
`α₀ ↦ α₀ + log (ρ / ∑ m, ρ_m)` while leaving `αHat` and `α_{D+1}` unchanged. -/
noncomputable def dvdmMassRescaleShift {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (ρ : ℝ)
    (α : EuclideanSpace ℝ (Fin (D + 2))) : EuclideanSpace ℝ (Fin (D + 2)) :=
  dvdmPack (dvdmHead α + Real.log (ρ / ∑ m : Fin N, dvdmDirDensity l α m))
    (dvdmMid α) (dvdmLast α)

theorem dvdmMassRescaleShift_def {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (ρ : ℝ)
    (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmMassRescaleShift l ρ α =
      dvdmPack (dvdmHead α + Real.log (ρ / ∑ m : Fin N, dvdmDirDensity l α m))
        (dvdmMid α) (dvdmLast α) := by rfl

@[simp]
theorem dvdmHead_dvdmMassRescaleShift {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (ρ : ℝ)
    (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmHead (dvdmMassRescaleShift l ρ α) =
      dvdmHead α + Real.log (ρ / ∑ m : Fin N, dvdmDirDensity l α m) := by
  rw [dvdmMassRescaleShift_def, dvdmHead_dvdmPack]

@[simp]
theorem dvdmMid_dvdmMassRescaleShift {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (ρ : ℝ)
    (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmMid (dvdmMassRescaleShift l ρ α) = dvdmMid α := by
  rw [dvdmMassRescaleShift_def, dvdmMid_dvdmPack]

@[simp]
theorem dvdmLast_dvdmMassRescaleShift {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (ρ : ℝ)
    (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmLast (dvdmMassRescaleShift l ρ α) = dvdmLast α := by
  rw [dvdmMassRescaleShift_def, dvdmLast_dvdmPack]

/-- The mass-rescaling shift preserves membership in `dvdmDomain`. -/
theorem dvdmMassRescaleShift_mem_domain {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (ρ : ℝ)
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) :
    dvdmMassRescaleShift l ρ α ∈ dvdmDomain := by
  rw [mem_dvdmDomain_iff, dvdmLast_dvdmMassRescaleShift]
  exact mem_dvdmDomain_iff.mp hα

/-- The mass-rescaling shift preserves the variance parameter `σ²`. -/
theorem dvdmSigmaSq_dvdmMassRescaleShift {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (ρ : ℝ)
    (α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvdmSigmaSq (dvdmMassRescaleShift l ρ α) = dvdmSigmaSq α := by
  simp only [dvdmSigmaSq_def, dvdmLast_dvdmMassRescaleShift]

/-- The mass-rescaling shift preserves every directional drift velocity `u_m`. -/
theorem dvdmDirVel_dvdmMassRescaleShift {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (ρ : ℝ)
    (α : EuclideanSpace ℝ (Fin (D + 2))) (m : Fin N) :
    dvdmDirVel l (dvdmMassRescaleShift l ρ α) m = dvdmDirVel l α m := by
  rw [dvdmDirVel_def, dvdmDirVel_def, dvdmSigmaSq_dvdmMassRescaleShift,
    dvdmMid_dvdmMassRescaleShift]

/-- Under `0 < N`, `0 < ρ`, and `α ∈ dvdmDomain`, the mass-rescaling shift scales every
directional density `ρ_m` by `ρ / ∑ m', ρ_{m'}` (`L812`). -/
theorem dvdmDirDensity_dvdmMassRescaleShift {D N : ℕ} (hN : 0 < N)
    (l : Fin N → EuclideanSpace ℝ (Fin D)) {ρ : ℝ} (hρ : 0 < ρ)
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) (m : Fin N) :
    dvdmDirDensity l (dvdmMassRescaleShift l ρ α) m =
      dvdmDirDensity l α m * (ρ / ∑ m' : Fin N, dvdmDirDensity l α m') := by
  have hsum_pos : 0 < ∑ m' : Fin N, dvdmDirDensity l α m' :=
    Finset.sum_pos (fun m' _ ↦ dvdmDirDensity_pos l hα m')
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hratio_pos : 0 < ρ / ∑ m' : Fin N, dvdmDirDensity l α m' := div_pos hρ hsum_pos
  rw [dvdmDirDensity_def, dvdmDirDensity_def, dvdmSigmaSq_dvdmMassRescaleShift,
    dvdmDirVel_dvdmMassRescaleShift, dvdmHead_dvdmMassRescaleShift]
  rw [show dvdmHead α + Real.log (ρ / ∑ m' : Fin N, dvdmDirDensity l α m') +
        dvdmDirVel l α m ^ 2 / (2 * dvdmSigmaSq α) =
      (dvdmHead α + dvdmDirVel l α m ^ 2 / (2 * dvdmSigmaSq α)) +
        Real.log (ρ / ∑ m' : Fin N, dvdmDirDensity l α m') by ring]
  rw [Real.exp_add, Real.exp_log hratio_pos]
  ring

/-- Under `0 < N`, `0 < ρ`, and `α ∈ dvdmDomain`, the mass-rescaling shift enforces exact total
density `∑ m, ρ_m = ρ` (`L812`). -/
theorem sum_dvdmDirDensity_dvdmMassRescaleShift {D N : ℕ} (hN : 0 < N)
    (l : Fin N → EuclideanSpace ℝ (Fin D)) {ρ : ℝ} (hρ : 0 < ρ)
    {α : EuclideanSpace ℝ (Fin (D + 2))} (hα : α ∈ dvdmDomain) :
    (∑ m : Fin N, dvdmDirDensity l (dvdmMassRescaleShift l ρ α) m) = ρ := by
  have hsum_ne : (∑ m' : Fin N, dvdmDirDensity l α m') ≠ 0 :=
    (Finset.sum_pos (fun m' _ ↦ dvdmDirDensity_pos l hα m')
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩).ne'
  simp_rw [dvdmDirDensity_dvdmMassRescaleShift hN l hρ hα]
  rw [← Finset.sum_mul, mul_div_cancel₀ _ hsum_ne]

/-- The continuous Maxwellian multiplier `contMaxwellianAlpha ρ U θ` used as initial iterate
(`L798`) always lies in `dvdmDomain` whenever `0 < θ`. -/
theorem contMaxwellianAlpha_mem_dvdmDomain {D : ℕ} (ρ : ℝ) (U : EuclideanSpace ℝ (Fin D))
    {θ : ℝ} (hθ : 0 < θ) :
    contMaxwellianAlpha ρ U θ ∈ dvdmDomain := by
  rw [mem_dvdmDomain_iff, dvdmLast_contMaxwellianAlpha]
  exact neg_lt_zero.mpr (inv_pos.mpr hθ)

/-! ## Section 6: Benchmark Problem Mathematical Specifications (`Sec:numsim`, L865–962) -/

/-- Planar Couette flow Mach number `Ma = v_w / √(((D + 2) / D) θ_w)` (`L871`). -/
noncomputable def couetteMachNumber (D : ℕ) (v_w θ_w : ℝ) : ℝ :=
  v_w / Real.sqrt (((D + 2 : ℝ) / D) * θ_w)

theorem couetteMachNumber_def (D : ℕ) (v_w θ_w : ℝ) :
    couetteMachNumber D v_w θ_w = v_w / Real.sqrt (((D + 2 : ℝ) / D) * θ_w) := by rfl

@[simp, grind =]
theorem couetteMachNumber_apply (D : ℕ) (v_w θ_w : ℝ) :
    couetteMachNumber D v_w θ_w = v_w / Real.sqrt (((D + 2 : ℝ) / D) * θ_w) := by rfl

/-- Exact Couette flow Mach number evaluation for `D = 2`, `v_w = 0.1`, `θ_w = 1` (`L871`). -/
theorem couetteMachNumber_eq :
    couetteMachNumber 2 (1 / 10) 1 = 1 / (10 * Real.sqrt 2) := by
  rw [couetteMachNumber_apply]
  norm_num
  ring

/-- Couette flow Knudsen number `Kn = (τ / L) √(π θ / 2)` (`L879`). -/
noncomputable def couetteKnudsen (τ L θ : ℝ) : ℝ :=
  (τ / L) * Real.sqrt (Real.pi * θ / 2)

theorem couetteKnudsen_def (τ L θ : ℝ) :
    couetteKnudsen τ L θ = (τ / L) * Real.sqrt (Real.pi * θ / 2) := by rfl

@[simp, grind =]
theorem couetteKnudsen_apply (τ L θ : ℝ) :
    couetteKnudsen τ L θ = (τ / L) * Real.sqrt (Real.pi * θ / 2) := by rfl

/-- Scaled Knudsen flow-regime parameter `κ = (√π / 2) Kn` (`L877`). -/
noncomputable def couetteKappa (τ L θ : ℝ) : ℝ :=
  (Real.sqrt Real.pi / 2) * couetteKnudsen τ L θ

theorem couetteKappa_def (τ L θ : ℝ) :
    couetteKappa τ L θ = (Real.sqrt Real.pi / 2) * couetteKnudsen τ L θ := by rfl

@[simp, grind =]
theorem couetteKappa_apply (τ L θ : ℝ) :
    couetteKappa τ L θ = (Real.sqrt Real.pi / 2) * couetteKnudsen τ L θ := by rfl

/-- Algebraic identity relating `(√π / 2) * Kn` to `κ = (τ / (2 L)) π √(θ / 2)` (`L877–879`). -/
theorem couetteKappa_eq (τ L θ : ℝ) :
    (Real.sqrt Real.pi / 2) * couetteKnudsen τ L θ =
      (τ / (2 * L)) * Real.pi * Real.sqrt (θ / 2) := by
  rw [couetteKnudsen_apply, mul_div_assoc, Real.sqrt_mul Real.pi_pos.le]
  calc
    (Real.sqrt Real.pi / 2) * ((τ / L) * (Real.sqrt Real.pi * Real.sqrt (θ / 2)))
        = (τ / (2 * L)) * (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt (θ / 2) := by ring
    _ = (τ / (2 * L)) * Real.pi * Real.sqrt (θ / 2) := by
        rw [Real.mul_self_sqrt Real.pi_pos.le]

/-- DVDM planar shear stress `τ_{xy} = ⟨(ξ cos γ_m - u)(ξ sin γ_m - v) f_m⟩_L` (`L903`). -/
noncomputable def dvdmShearStress {N : ℕ} (γ : Fin N → ℝ) (u v : ℝ)
    (f : Fin N → ℝ → ℝ) : ℝ :=
  dvdmBracket (fun m ξ ↦ (ξ * Real.cos (γ m) - u) * (ξ * Real.sin (γ m) - v) * f m ξ)

theorem dvdmShearStress_def {N : ℕ} (γ : Fin N → ℝ) (u v : ℝ) (f : Fin N → ℝ → ℝ) :
    dvdmShearStress γ u v f =
      dvdmBracket (fun m ξ ↦ (ξ * Real.cos (γ m) - u) * (ξ * Real.sin (γ m) - v) * f m ξ) := by
  rfl

@[simp, grind =]
theorem dvdmShearStress_apply {N : ℕ} (γ : Fin N → ℝ) (u v : ℝ) (f : Fin N → ℝ → ℝ) :
    dvdmShearStress γ u v f =
      dvdmBracket (fun m ξ ↦ (ξ * Real.cos (γ m) - u) * (ξ * Real.sin (γ m) - v) * f m ξ) := by
  rfl

/-- `dvdmShearStress` coincides with the `(0, 1)` component of `dvdmStressTensor` for the planar
unit directions `m ↦ (cos γ_m, sin γ_m)` and bulk velocity `(u, v)`. -/
theorem dvdmShearStress_eq_stressTensor {N : ℕ} (γ : Fin N → ℝ) (u v : ℝ)
    (f : Fin N → ℝ → ℝ) :
    dvdmShearStress γ u v f =
      dvdmStressTensor (fun m ↦ WithLp.toLp 2 ![Real.cos (γ m), Real.sin (γ m)])
        (WithLp.toLp 2 ![u, v]) f 0 1 := by
  simp [dvdmShearStress_apply, dvdmStressTensor_apply]

/-- Specialization of `dvdmShearStress_eq_stressTensor` to the uniform half-circle directions
`halfCircleDir N` (`γ_m = m π / N`, `L873`, `L903`). -/
theorem dvdmShearStress_halfCircle_eq_stressTensor (N : ℕ) (u v : ℝ) (f : Fin N → ℝ → ℝ) :
    dvdmShearStress (fun m : Fin N ↦ (m : ℝ) * Real.pi / N) u v f =
      dvdmStressTensor (halfCircleDir N) (WithLp.toLp 2 ![u, v]) f 0 1 := by
  rw [dvdmShearStress_eq_stressTensor]
  congr 1
  ext m i
  fin_cases i <;> simp [halfCircleDir_apply]

/-- Initial macroscopic state `(ρ, ρ U, ρ E) ∈ ℝ⁴` for 1-D Riemann Problem (A) (`L916`):
`ρ = 1`, `θ = 1 / 6`, `U(0, x < 0) = (1, 0)^T`, `U(0, x > 0) = (-1, 0)^T`. -/
noncomputable def riemannProblemAInit (x : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let U : EuclideanSpace ℝ (Fin 2) :=
    if x < 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![-1, 0]
  contMacroState 1 U ((‖U‖ ^ 2 + 2 * (1 / 6 : ℝ)) / 2)

theorem riemannProblemAInit_def (x : ℝ) :
    riemannProblemAInit x =
      let U : EuclideanSpace ℝ (Fin 2) :=
        if x < 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![-1, 0]
      contMacroState 1 U ((‖U‖ ^ 2 + 2 * (1 / 6 : ℝ)) / 2) := by rfl

/-- Mass density `ρ(0, x) = 1` for Riemann Problem (A). -/
theorem riemannProblemAInit_head (x : ℝ) :
    dvdmHead (riemannProblemAInit x) = 1 := by
  rw [riemannProblemAInit_def, dvdmHead_contMacroState]

/-- Left-state momentum `U(0, x) = (1, 0)^T` for `x < 0` in Riemann Problem (A). -/
theorem riemannProblemAInit_mid_neg {x : ℝ} (hx : x < 0) :
    dvdmMid (riemannProblemAInit x) = WithLp.toLp 2 ![1, 0] := by
  rw [riemannProblemAInit_def, dvdmMid_contMacroState, one_smul,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)]

/-- Right-state momentum `U(0, x) = (-1, 0)^T` for `0 < x` in Riemann Problem (A). -/
theorem riemannProblemAInit_mid_pos {x : ℝ} (hx : 0 < x) :
    dvdmMid (riemannProblemAInit x) = WithLp.toLp 2 ![-1, 0] := by
  rw [riemannProblemAInit_def, dvdmMid_contMacroState, one_smul,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.le)]

/-- Total energy density `ρ E = 2 / 3` for Riemann Problem (A). -/
theorem riemannProblemAInit_last (x : ℝ) :
    dvdmLast (riemannProblemAInit x) = 2 / 3 := by
  rw [riemannProblemAInit_def, dvdmLast_contMacroState]
  split_ifs
  · have hsq : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
    rw [hsq]; norm_num
  · have hsq : ‖WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
    rw [hsq]; norm_num

/-- Uniform initial temperature `θ(0, x) = 1 / 6` for Riemann Problem (A). -/
theorem riemannProblemAInit_temperature (x : ℝ) :
    contTemperature 2 (dvdmMid (riemannProblemAInit x)) (dvdmLast (riemannProblemAInit x)) =
      1 / 6 := by
  rw [riemannProblemAInit_last, riemannProblemAInit_def, dvdmMid_contMacroState, one_smul,
    contTemperature_def]
  split_ifs
  · have hsq : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
    rw [hsq]; norm_num
  · have hsq : ‖WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
    rw [hsq]; norm_num

/-- The initial 2-D Maxwellian equilibrium reproduces `riemannProblemAInit x` (`L919`). -/
theorem riemannProblemAInit_equil_moments (x : ℝ) :
    (∫ ξ : EuclideanSpace ℝ (Fin 2),
      MeasureTheory.globalMaxwellian 1 (dvdmMid (riemannProblemAInit x)) (1 / 6) ξ •
        contElemMoment ξ) = riemannProblemAInit x := by
  have hT := riemannProblemAInit_temperature x
  have hθ : 0 < contTemperature 2 (dvdmMid (riemannProblemAInit x))
      (dvdmLast (riemannProblemAInit x)) := by rw [hT]; norm_num
  have hmom := integral_globalMaxwellian_smul_contElemMoment_of_temperature (D := 2) (by decide)
    (ρ := 1) (dvdmMid (riemannProblemAInit x)) hθ
  rw [hT] at hmom
  rw [hmom]
  refine dvdm_ext (by simp [riemannProblemAInit_head]) (by simp) ?_
  rw [dvdmLast_contMacroState, one_mul]

/-- Initial macroscopic state `(ρ, ρ U, ρ E) ∈ ℝ⁴` for 1-D Riemann Problem (B) (`L917`):
`ρ(0, x < 0) = 3.093`, `ρ(0, x > 0) = 1`, `U = (0, 0)^T`, `θ = 1`. -/
noncomputable def riemannProblemBInit (x : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let ρ : ℝ := if x < 0 then (3093 / 1000 : ℝ) else 1
  contMacroState ρ 0 ((‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + 2 * (1 : ℝ)) / 2)

theorem riemannProblemBInit_def (x : ℝ) :
    riemannProblemBInit x =
      let ρ : ℝ := if x < 0 then (3093 / 1000 : ℝ) else 1
      contMacroState ρ 0 ((‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + 2 * (1 : ℝ)) / 2) := by rfl

/-- Left-state mass density `ρ(0, x) = 3.093` for `x < 0` in Riemann Problem (B). -/
theorem riemannProblemBInit_head_neg {x : ℝ} (hx : x < 0) :
    dvdmHead (riemannProblemBInit x) = 3093 / 1000 := by
  rw [riemannProblemBInit_def, dvdmHead_contMacroState,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)]

/-- Right-state mass density `ρ(0, x) = 1` for `0 < x` in Riemann Problem (B). -/
theorem riemannProblemBInit_head_pos {x : ℝ} (hx : 0 < x) :
    dvdmHead (riemannProblemBInit x) = 1 := by
  rw [riemannProblemBInit_def, dvdmHead_contMacroState,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.le)]

/-- Vanishing initial bulk momentum `ρ U = 0` for Riemann Problem (B). -/
theorem riemannProblemBInit_mid (x : ℝ) :
    dvdmMid (riemannProblemBInit x) = 0 := by
  rw [riemannProblemBInit_def, dvdmMid_contMacroState, smul_zero]

/-- Total energy density `ρ E = ρ` (`E = 1`) for Riemann Problem (B). -/
theorem riemannProblemBInit_last (x : ℝ) :
    dvdmLast (riemannProblemBInit x) = dvdmHead (riemannProblemBInit x) := by
  rw [riemannProblemBInit_def, dvdmLast_contMacroState, dvdmHead_contMacroState]
  norm_num

/-- Uniform initial temperature `θ(0, x) = 1` for Riemann Problem (B). -/
theorem riemannProblemBInit_temperature (x : ℝ) :
    contTemperature 2 0 (dvdmLast (riemannProblemBInit x) / dvdmHead (riemannProblemBInit x)) =
      1 := by
  have hρ : 0 < dvdmHead (riemannProblemBInit x) := by
    rw [riemannProblemBInit_def, dvdmHead_contMacroState]
    split_ifs <;> norm_num
  rw [riemannProblemBInit_last, div_self hρ.ne', contTemperature_def]
  norm_num

/-- The initial 2-D Maxwellian equilibrium reproduces `riemannProblemBInit x` (`L919`). -/
theorem riemannProblemBInit_equil_moments (x : ℝ) :
    (∫ ξ : EuclideanSpace ℝ (Fin 2),
      MeasureTheory.globalMaxwellian (dvdmHead (riemannProblemBInit x)) 0 1 ξ •
        contElemMoment ξ) = riemannProblemBInit x := by
  have hρ : 0 < dvdmHead (riemannProblemBInit x) := by
    rw [riemannProblemBInit_def, dvdmHead_contMacroState]
    split_ifs <;> norm_num
  have hT := riemannProblemBInit_temperature x
  have hθ : 0 < contTemperature 2 (0 : EuclideanSpace ℝ (Fin 2))
      (dvdmLast (riemannProblemBInit x) / dvdmHead (riemannProblemBInit x)) := by
    rw [hT]; norm_num
  have hmom := integral_globalMaxwellian_smul_contElemMoment_of_temperature (D := 2) (by decide)
    (ρ := dvdmHead (riemannProblemBInit x)) (0 : EuclideanSpace ℝ (Fin 2)) hθ
  rw [hT] at hmom
  rw [hmom]
  refine dvdm_ext (by simp) (by simp [riemannProblemBInit_mid]) ?_
  rw [dvdmLast_contMacroState, mul_div_cancel₀ _ hρ.ne']

/-- Monatomic ideal-gas specific heat ratio `γ = (D + 2) / D` for `D`-dimensional velocity space
(`L922`). -/
noncomputable def eulerHeatCapacityRatio (D : ℕ) : ℝ :=
  (D + 2 : ℝ) / D

theorem eulerHeatCapacityRatio_def (D : ℕ) :
    eulerHeatCapacityRatio D = (D + 2 : ℝ) / D := by rfl

@[simp, grind =]
theorem eulerHeatCapacityRatio_apply (D : ℕ) :
    eulerHeatCapacityRatio D = (D + 2 : ℝ) / D := by rfl

/-- In `D = 2` velocity dimensions, the specific heat ratio equals `2` (`L922`). -/
theorem eulerHeatCapacityRatio_two : eulerHeatCapacityRatio 2 = 2 := by
  rw [eulerHeatCapacityRatio_apply]
  norm_num

/-- Exact collisionless (`τ = ∞`) DVDM traveling-wave solution
`f_m(t, x, ξ) = f₀(m, x - t ξ l_m, ξ)` (`L921`). -/
noncomputable def collisionlessTravelingWave {D Dx N : ℕ} (hDx : Dx ≤ D)
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (f₀ : Fin N → EuclideanSpace ℝ (Fin Dx) → ℝ → ℝ)
    (m : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin Dx)) (ξ : ℝ) : ℝ :=
  f₀ m (x - t • (ξ • dvdmSpatialProj hDx (l m))) ξ

theorem collisionlessTravelingWave_def {D Dx N : ℕ} (hDx : Dx ≤ D)
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (f₀ : Fin N → EuclideanSpace ℝ (Fin Dx) → ℝ → ℝ) :
    collisionlessTravelingWave hDx l f₀ = fun m t x ξ ↦
      f₀ m (x - t • (ξ • dvdmSpatialProj hDx (l m))) ξ := by rfl

@[simp, grind =]
theorem collisionlessTravelingWave_apply {D Dx N : ℕ} (hDx : Dx ≤ D)
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (f₀ : Fin N → EuclideanSpace ℝ (Fin Dx) → ℝ → ℝ)
    (m : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin Dx)) (ξ : ℝ) :
    collisionlessTravelingWave hDx l f₀ m t x ξ =
      f₀ m (x - t • (ξ • dvdmSpatialProj hDx (l m))) ξ := by rfl

/-- At `t = 0`, `collisionlessTravelingWave` recovers the initial datum `f₀`. -/
theorem collisionlessTravelingWave_zero {D Dx N : ℕ} (hDx : Dx ≤ D)
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (f₀ : Fin N → EuclideanSpace ℝ (Fin Dx) → ℝ → ℝ)
    (m : Fin N) (x : EuclideanSpace ℝ (Fin Dx)) (ξ : ℝ) :
    collisionlessTravelingWave hDx l f₀ m 0 x ξ = f₀ m x ξ := by
  simp [collisionlessTravelingWave_apply]

/-- For spatially differentiable initial data `f₀`, `collisionlessTravelingWave` solves the
collisionless (`τ = ∞`) transport equation `∂_t f + (ξ • dvdmSpatialProj hDx (l m)) · ∇_x f = 0`
(`L921`). -/
theorem collisionlessTravelingWave_isSolution {D Dx N : ℕ} (hDx : Dx ≤ D)
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (f₀ : Fin N → EuclideanSpace ℝ (Fin Dx) → ℝ → ℝ)
    (m : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin Dx)) (ξ : ℝ)
    (hf₀ : DifferentiableAt ℝ (fun y ↦ f₀ m y ξ)
      (x - t • (ξ • dvdmSpatialProj hDx (l m)))) :
    DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin Dx) ↦
          collisionlessTravelingWave hDx l f₀ m p.1 p.2 ξ) (t, x) ∧
      deriv (fun s ↦ collisionlessTravelingWave hDx l f₀ m s x ξ) t +
        fderiv ℝ (fun y ↦ collisionlessTravelingWave hDx l f₀ m t y ξ) x
          (ξ • dvdmSpatialProj hDx (l m)) = 0 := by
  let v : EuclideanSpace ℝ (Fin Dx) := ξ • dvdmSpatialProj hDx (l m)
  have harg_diff :
      DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin Dx) ↦ p.2 - p.1 • v) (t, x) :=
    differentiableAt_snd.sub (differentiableAt_fst.smul_const v)
  have hjoint :
      DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin Dx) ↦
          collisionlessTravelingWave hDx l f₀ m p.1 p.2 ξ) (t, x) := by
    change DifferentiableAt ℝ
      ((fun y ↦ f₀ m y ξ) ∘
        fun p : ℝ × EuclideanSpace ℝ (Fin Dx) ↦ p.2 - p.1 • v) (t, x)
    exact hf₀.comp (t, x) harg_diff
  have ht_arg : HasDerivAt (fun s : ℝ ↦ x - s • v) (-v) t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_sub x
  have ht_deriv : HasDerivAt (fun s ↦ collisionlessTravelingWave hDx l f₀ m s x ξ)
      (fderiv ℝ (fun y ↦ f₀ m y ξ) (x - t • v) (-v)) t := by
    change HasDerivAt ((fun y ↦ f₀ m y ξ) ∘ fun s : ℝ ↦ x - s • v) _ t
    exact hf₀.hasFDerivAt.comp_hasDerivAt t ht_arg
  have hx_arg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin Dx) ↦ y - t • v)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin Dx))) x :=
    (hasFDerivAt_id x).sub_const (t • v)
  have hx_fderiv :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin Dx) ↦
        collisionlessTravelingWave hDx l f₀ m t y ξ)
        (fderiv ℝ (fun y ↦ f₀ m y ξ) (x - t • v)) x := by
    have hcomp := hf₀.hasFDerivAt.comp x hx_arg
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  refine ⟨hjoint, ?_⟩
  rw [ht_deriv.deriv, hx_fderiv.fderiv, map_neg]
  exact neg_add_cancel _

/-- Continuous-velocity collisionless (`τ = ∞`) traveling-wave identity
`f(t, x, ξ) = f₀(x - t dvdmSpatialProj hDx ξ, ξ)` (`L921`). -/
theorem contCollisionlessTravelingWave_isSolution {D Dx : ℕ} (hDx : Dx ≤ D)
    (f₀ : EuclideanSpace ℝ (Fin Dx) → EuclideanSpace ℝ (Fin D) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin Dx)) (ξ : EuclideanSpace ℝ (Fin D))
    (hf₀ : DifferentiableAt ℝ (fun y ↦ f₀ y ξ) (x - t • dvdmSpatialProj hDx ξ)) :
    let f : ℝ → EuclideanSpace ℝ (Fin Dx) → EuclideanSpace ℝ (Fin D) → ℝ :=
      fun s y η ↦ f₀ (y - s • dvdmSpatialProj hDx η) η
    deriv (fun s ↦ f s x ξ) t +
      fderiv ℝ (fun y ↦ f t y ξ) x (dvdmSpatialProj hDx ξ) = 0 := by
  let v := dvdmSpatialProj hDx ξ
  have ht_arg : HasDerivAt (fun s : ℝ ↦ x - s • v) (-v) t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_sub x
  have ht_deriv : HasDerivAt (fun s : ℝ ↦ f₀ (x - s • v) ξ)
      (fderiv ℝ (fun y ↦ f₀ y ξ) (x - t • v) (-v)) t := by
    change HasDerivAt ((fun y ↦ f₀ y ξ) ∘ fun s : ℝ ↦ x - s • v) _ t
    exact hf₀.hasFDerivAt.comp_hasDerivAt t ht_arg
  have hx_arg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin Dx) ↦ y - t • v)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin Dx))) x :=
    (hasFDerivAt_id x).sub_const (t • v)
  have hx_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin Dx) ↦ f₀ (y - t • v) ξ)
      (fderiv ℝ (fun y ↦ f₀ y ξ) (x - t • v)) x := by
    have hcomp := hf₀.hasFDerivAt.comp x hx_arg
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  dsimp only
  change deriv (fun s ↦ f₀ (x - s • v) ξ) t + fderiv ℝ (fun y ↦ f₀ (y - t • v) ξ) x v = 0
  rw [ht_deriv.deriv, hx_fderiv.fderiv, map_neg]
  exact neg_add_cancel _

/-- Explicit non-vacuity witness for `collisionlessTravelingWave_isSolution` on `D = 2, Dx = 1`
using the half-circle directions and smooth Gaussian spatial-velocity initial data. -/
theorem collisionlessTravelingWave_gaussian_witness :
    let hDx : 1 ≤ 2 := by decide
    let l := halfCircleDir 2
    let f₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
      fun _ y ξ ↦ Real.exp (-‖y‖ ^ 2 - ξ ^ 2)
    ∀ (m : Fin 2) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (ξ : ℝ),
      collisionlessTravelingWave hDx l f₀ m 0 x ξ = f₀ m x ξ ∧
      DifferentiableAt ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
          collisionlessTravelingWave hDx l f₀ m p.1 p.2 ξ) (t, x) ∧
      deriv (fun s ↦ collisionlessTravelingWave hDx l f₀ m s x ξ) t +
        fderiv ℝ (fun y ↦ collisionlessTravelingWave hDx l f₀ m t y ξ) x
          (ξ • dvdmSpatialProj hDx (l m)) = 0 := by
  intro hDx l f₀ m t x ξ
  have hf₀ : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ f₀ m y ξ)
      (x - t • (ξ • dvdmSpatialProj hDx (l m))) := by
    have hinner : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ⟪y, y⟫_ℝ) :=
      differentiable_id.inner ℝ differentiable_id
    have hnorm_sq : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using hinner
    have hdiff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ f₀ m y ξ) :=
      ((hnorm_sq.neg).sub_const (ξ ^ 2)).exp
    exact hdiff _
  exact ⟨collisionlessTravelingWave_zero hDx l f₀ m x ξ,
    collisionlessTravelingWave_isSolution hDx l f₀ m t x ξ hf₀⟩

end Papers.arxiv_2206_00572
