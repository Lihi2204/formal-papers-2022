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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2206_00572.Defs
public import Papers.arxiv_2206_00572.DvdmCore
public import Papers.arxiv_2206_00572.Transport
import PaperLib.Analysis.KineticTransport.GaussianMoments
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Joint Non-Vacuity Witnesses for the DVDM-BGK Transport Theorems

This module provides a non-degenerate homogeneous joint satisfiability witness for the kinetic
transport theorems in `Papers.arxiv_2206_00572.Transport` under standard Lean axioms
(`inhomogeneousDvdmRelaxation` lives in `Papers.arxiv_2206_00572.TransportInhWitness`):

* `homogeneousDvdmRelaxation`: spatially uniform `D = Dx = 2` non-equilibrium relaxation mixture
  exercising `IsDvdmBgkSolution`, `dvdmBgk_positivity`, `dvdmBgk_macro_conservation`,
  `dvdmBgk_hTheorem`, and strict entropy decrease `H[f(t)] < H[f(0)]`.
-/

public section

namespace Papers.arxiv_2206_00572

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal Topology

private lemma integrable_const_mul_gaussianPDFReal_mul_log_sub_witness {c : ℝ} (μ : ℝ)
    {v : ℝ≥0} (hc : 0 < c) (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦
      (c * gaussianPDFReal μ v x) * Real.log (c * gaussianPDFReal μ v x) -
        c * gaussianPDFReal μ v x) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let a₀ : ℝ := Real.log (c / Real.sqrt (2 * Real.pi * v)) - 1 - μ ^ 2 / (2 * v)
  let a₁ : ℝ := μ / v
  let a₂ : ℝ := (2 * v)⁻¹
  have harg_pos : 0 < c / Real.sqrt (2 * Real.pi * v) :=
    div_pos hc (Real.sqrt_pos.mpr (by positivity))
  have heq :
      (fun x : ℝ ↦ (c * gaussianPDFReal μ v x) * Real.log (c * gaussianPDFReal μ v x) -
        c * gaussianPDFReal μ v x) =
      fun x ↦ c * (a₀ * gaussianPDFReal μ v x + a₁ * (x * gaussianPDFReal μ v x) -
        a₂ * (x ^ 2 * gaussianPDFReal μ v x)) := by
    ext x; rw [gaussianPDFReal_def]
    rw [show c * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v))) =
        (c / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(x - μ) ^ 2 / (2 * v)) by ring,
      Real.log_mul harg_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [a₀, a₁, a₂]; field_simp [hv_pos.ne']; ring
  rw [heq]
  have h1_aux : Integrable (fun x : ℝ ↦ x * gaussianPDFReal μ v x) :=
    (KineticTransport.integrable_pow_mul_gaussianPDFReal μ hv 1).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [pow_one])
  exact (((((integrable_gaussianPDFReal μ v).const_mul a₀).add (h1_aux.const_mul a₁)).sub
    ((KineticTransport.integrable_pow_mul_gaussianPDFReal μ hv 2).const_mul a₂)).const_mul c).congr
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma integrable_smul_elemMoment_witness {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) {g : Fin N → ℝ → ℝ}
    (hg0 : ∀ m, Integrable (g m)) (hg1 : ∀ m, Integrable (fun ξ ↦ ξ * g m ξ))
    (hg2 : ∀ m, Integrable (fun ξ ↦ ξ ^ 2 * g m ξ)) (m : Fin N) :
    Integrable (fun ξ : ℝ ↦ g m ξ • dvdmElemMoment l m ξ) := by
  have h2 : Integrable (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * g m ξ) :=
    ((hg2 m).div_const 2).congr (Filter.Eventually.of_forall fun ξ ↦ by ring)
  refine ((dvdmSplitCLE D).symm.toContinuousLinearMap.integrable_comp
    ((hg0 m).prodMk (((hg1 m).smul_const (l m)).prodMk h2))).congr
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  apply dvdm_ext <;> simp [dvdmElemMoment_def, smul_smul, mul_comm]

/-- **Joint non-vacuity witness (`homogeneousDvdmRelaxation`)**:
with `D = Dx = 2`, `l = coordDir 2`, `τ = 1`, `α₀ = dvdmPack 0 0 (-1)`, and non-equilibrium
Gaussian mixture `f₀` matching `dvdmMacroVec l (dvdmExpEquil l α₀)`, the homogeneous relaxation
`f m t x ξ = exp (-t) * f₀ m ξ + (1 - exp (-t)) * dvdmExpEquil l α₀ m ξ` satisfies
`IsDvdmBgkSolution`, strict positivity via `dvdmBgk_positivity`, macroscopic conservation via
`dvdmBgk_macro_conservation`, entropy dissipation via `dvdmBgk_hTheorem`, and strict entropy decay
`H[f(t)] < H[f(0)]` for all `0 < t`. -/
theorem homogeneousDvdmRelaxation :
    ∃ (f : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
      (α : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (2 + 2))),
      IsDvdmDirectionSet (coordDir 2) ∧
      IsDvdmBgkSolution (le_refl 2) (coordDir 2) 1 f α ∧
      (∀ (m : Fin 2) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ),
        0 ≤ t → 0 < f m t x ξ) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ t →
        deriv (fun s ↦ dvdmMacroVec (coordDir 2) (fun m ξ ↦ f m s x ξ)) t +
          ∑ i : Fin 2,
            fderiv ℝ (fun y ↦
              dvdmMacroFlux (le_refl 2) (coordDir 2) (fun m ξ ↦ f m t y ξ) i) x
              (EuclideanSpace.single i (1 : ℝ)) = 0) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 < t →
        deriv (fun s ↦ dvdmEntropy (fun m ξ ↦ f m s x ξ)) t +
          ∑ i : Fin 2,
            fderiv ℝ (fun y ↦
              dvdmEntropyFlux (le_refl 2) (coordDir 2) (fun m ξ ↦ f m t y ξ) i) x
              (EuclideanSpace.single i (1 : ℝ)) ≤ 0) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 < t →
        dvdmEntropy (fun m ξ ↦ f m t x ξ) < dvdmEntropy (fun m ξ ↦ f m 0 x ξ)) := by
  let l := coordDir 2
  let α₀ : EuclideanSpace ℝ (Fin (2 + 2)) := dvdmPack 0 0 (-1)
  have hα₀ : α₀ ∈ dvdmDomain := by rw [mem_dvdmDomain_iff]; simp [α₀]
  let C : ℝ := Real.sqrt (2 * Real.pi)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  let w : Fin 2 → ℝ := ![3 / 2 * C, 1 / 2 * C]
  let v : Fin 2 → ℝ≥0 := ![(1 / 2 : ℝ≥0), (5 / 2 : ℝ≥0)]
  let f₀ : Fin 2 → ℝ → ℝ := fun m ξ ↦ w m * gaussianPDFReal 0 (v m) ξ
  let E₀ : Fin 2 → ℝ → ℝ := dvdmExpEquil l α₀
  let f : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun m t _ ξ ↦ Real.exp (-t) * f₀ m ξ + (1 - Real.exp (-t)) * E₀ m ξ
  let α : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (2 + 2)) := fun _ _ ↦ α₀
  have hw_pos : ∀ m : Fin 2, 0 < w m := fun m ↦ by fin_cases m <;> dsimp [w] <;> positivity
  have hv_ne : ∀ m : Fin 2, v m ≠ 0 := fun m ↦ by fin_cases m <;> norm_num [v]
  have hf₀_pos : ∀ m ξ, 0 < f₀ m ξ := fun m ξ ↦
    mul_pos (hw_pos m) (gaussianPDFReal_pos 0 (v m) ξ (hv_ne m))
  have hE₀_pos : ∀ m ξ, 0 < E₀ m ξ := fun m ξ ↦ dvdmExpEquil_pos l α₀ m ξ
  have hf₀_cont : ∀ m : Fin 2, Continuous (f₀ m) := fun m ↦ by
    dsimp [f₀]; rw [gaussianPDFReal_def]; fun_prop
  have hf_cont : ∀ (m : Fin 2) (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      Continuous (fun ξ ↦ f m s x ξ) := fun m s x ↦
    (continuous_const.mul (hf₀_cont m)).add
      (continuous_const.mul (continuous_dvdmExpEquil l α₀ m))
  have hσ : dvdmSigmaSq α₀ = 1 := by rw [dvdmSigmaSq_def]; simp [α₀]
  have hu : ∀ m, dvdmDirVel l α₀ m = 0 := fun m ↦ by rw [dvdmDirVel_def]; simp [α₀]
  have hρ : ∀ m, dvdmDirDensity l α₀ m = C := fun m ↦ by
    rw [dvdmDirDensity_def, hσ, hu m]; simp [α₀, C]
  have hf₀_ent : ∀ m, Integrable (fun ξ : ℝ ↦ f₀ m ξ * Real.log (f₀ m ξ) - f₀ m ξ) :=
    fun m ↦ integrable_const_mul_gaussianPDFReal_mul_log_sub_witness 0 (hw_pos m) (hv_ne m)
  have hE₀_ent : ∀ m, Integrable (fun ξ : ℝ ↦ E₀ m ξ * Real.log (E₀ m ξ) - E₀ m ξ) :=
    fun m ↦ integrable_dvdmExpEquil_mul_log_sub l hα₀ m
  have hf₀_mom : ∀ m, Integrable (fun ξ : ℝ ↦ f₀ m ξ • dvdmElemMoment l m ξ) :=
    integrable_smul_elemMoment_witness l
      (fun m ↦ (integrable_gaussianPDFReal 0 (v m)).const_mul (w m))
      (fun m ↦ ((KineticTransport.integrable_pow_mul_gaussianPDFReal 0 (hv_ne m) 1).const_mul
        (w m)).congr (Filter.Eventually.of_forall fun ξ ↦ by dsimp [f₀]; ring))
      (fun m ↦ ((KineticTransport.integrable_pow_mul_gaussianPDFReal 0 (hv_ne m) 2).const_mul
        (w m)).congr (Filter.Eventually.of_forall fun ξ ↦ by dsimp [f₀]; ring))
  have hE₀_mom : ∀ m, Integrable (fun ξ : ℝ ↦ E₀ m ξ • dvdmElemMoment l m ξ) :=
    fun m ↦ integrable_dvdmExpEquil_smul_moment l hα₀ m
  have hint0 : ∀ m, (∫ ξ : ℝ, f₀ m ξ) = w m := fun m ↦ by
    simp [f₀, integral_const_mul, integral_gaussianPDFReal_eq_one 0 (hv_ne m)]
  have hint1 : ∀ m, (∫ ξ : ℝ, ξ * f₀ m ξ) = 0 := fun m ↦ by
    rw [show (fun ξ : ℝ ↦ ξ * f₀ m ξ) = fun ξ ↦ w m * (gaussianPDFReal 0 (v m) ξ • ξ) from
        funext fun ξ ↦ by simp only [f₀, smul_eq_mul]; ring,
      integral_const_mul, ← integral_gaussianReal_eq_integral_smul (hv_ne m),
      integral_id_gaussianReal, mul_zero]
  have hint2 : ∀ m, (∫ ξ : ℝ, ξ ^ 2 * f₀ m ξ) = w m * (v m : ℝ) := fun m ↦ by
    rw [show (fun ξ : ℝ ↦ ξ ^ 2 * f₀ m ξ) =
        fun ξ ↦ w m * (gaussianPDFReal 0 (v m) ξ • (ξ ^ 2)) from
        funext fun ξ ↦ by simp only [f₀, smul_eq_mul]; ring,
      integral_const_mul, ← integral_gaussianReal_eq_integral_smul (hv_ne m),
      TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]
  have hv0 : (v 0 : ℝ) = 1 / 2 := rfl
  have hv1 : (v 1 : ℝ) = 5 / 2 := rfl
  have hw0 : w 0 = 3 / 2 * C := rfl
  have hw1 : w 1 = 1 / 2 * C := rfl
  have hmacro₀ : dvdmMacroVec l f₀ = dvdmMacroVec l E₀ := by
    dsimp only [E₀]; rw [dvdmMacroVec_dvdmExpEquil l hα₀]
    refine dvdm_ext ?_ ?_ ?_
    · rw [dvdmHead_dvdmMacroVec l hf₀_mom, dvdmHead_dvdmPack, dvdmBracket_apply,
        Fin.sum_univ_two, Fin.sum_univ_two, hint0 0, hint0 1, hρ 0, hρ 1, hw0, hw1]; ring
    · rw [dvdmMid_dvdmMacroVec l hf₀_mom, dvdmMid_dvdmPack, Fin.sum_univ_two, Fin.sum_univ_two,
        hint1 0, hint1 1, hu 0, hu 1]; simp
    · rw [dvdmLast_dvdmMacroVec l hf₀_mom, dvdmLast_dvdmPack, Fin.sum_univ_two, Fin.sum_univ_two]
      have hdiv : ∀ m, (∫ ξ : ℝ, (ξ ^ 2 / 2) * f₀ m ξ) = w m * (v m : ℝ) / 2 := fun m ↦ by
        rw [show (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * f₀ m ξ) = fun ξ ↦ (ξ ^ 2 * f₀ m ξ) / 2 from
          funext fun _ ↦ by ring, integral_div, hint2 m]
      rw [hdiv 0, hdiv 1, hρ 0, hρ 1, hu 0, hu 1, hσ, hw0, hw1, hv0, hv1]; ring
  have hf_mom : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 2),
      Integrable (fun ξ' : ℝ ↦ f m s x ξ' • dvdmElemMoment l m ξ') := fun s x m ↦ by
    rw [show (fun ξ' : ℝ ↦ f m s x ξ' • dvdmElemMoment l m ξ') =
        fun ξ' ↦ Real.exp (-s) • (f₀ m ξ' • dvdmElemMoment l m ξ') +
          (1 - Real.exp (-s)) • (E₀ m ξ' • dvdmElemMoment l m ξ')
      from funext fun ξ' ↦ by dsimp only [f]; rw [add_smul, smul_smul, smul_smul]]
    exact ((hf₀_mom m).smul (Real.exp (-s))).add ((hE₀_mom m).smul (1 - Real.exp (-s)))
  have hmacro_const : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      dvdmMacroVec l (fun m ξ ↦ f m s x ξ) = dvdmMacroVec l E₀ := fun s x ↦ by
    have hfm : ∀ m : Fin 2, (∫ ξ : ℝ, f m s x ξ • dvdmElemMoment l m ξ) =
        Real.exp (-s) • (∫ ξ : ℝ, f₀ m ξ • dvdmElemMoment l m ξ) +
          (1 - Real.exp (-s)) • (∫ ξ : ℝ, E₀ m ξ • dvdmElemMoment l m ξ) := fun m ↦ by
      have hi1 : Integrable (fun ξ : ℝ ↦ Real.exp (-s) • (f₀ m ξ • dvdmElemMoment l m ξ)) :=
        (hf₀_mom m).smul (Real.exp (-s))
      have hi2 : Integrable (fun ξ : ℝ ↦ (1 - Real.exp (-s)) • (E₀ m ξ • dvdmElemMoment l m ξ)) :=
        (hE₀_mom m).smul (1 - Real.exp (-s))
      rw [show (fun ξ : ℝ ↦ f m s x ξ • dvdmElemMoment l m ξ) =
          fun ξ ↦ Real.exp (-s) • (f₀ m ξ • dvdmElemMoment l m ξ) +
            (1 - Real.exp (-s)) • (E₀ m ξ • dvdmElemMoment l m ξ)
          from funext fun ξ ↦ by dsimp only [f]; rw [add_smul, smul_smul, smul_smul],
        integral_add hi1 hi2, integral_smul, integral_smul]
    simp only [dvdmMacroVec_apply, hfm, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [← dvdmMacroVec_apply, ← dvdmMacroVec_apply, hmacro₀, ← add_smul]; simp
  have hderiv_f : ∀ m ξ x s,
      HasDerivAt (fun r ↦ f m r x ξ) (Real.exp (-s) * (E₀ m ξ - f₀ m ξ)) s := fun m ξ x s ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    refine ((hexp.mul_const (f₀ m ξ)).add
      (((hasDerivAt_const s (1 : ℝ)).sub hexp).mul_const (E₀ m ξ))).congr_deriv ?_; ring
  have hsol : IsDvdmBgkSolution (le_refl 2) l 1 f α :=
    { pos_tau := one_pos
      mem_domain := fun _ _ _ ↦ hα₀
      integrable_moment := fun t _ x m ↦ hf_mom t x m
      macroVec_eq := fun t _ x ↦ (hmacro_const t x).symm
      differentiableAt := fun t _ x ξ m ↦ by
        change DifferentiableAt ℝ
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            Real.exp (-p.1) * f₀ m ξ + (1 - Real.exp (-p.1)) * E₀ m ξ) (t, x)
        exact (((differentiableAt_id.comp _ differentiableAt_fst).neg.exp.mul_const _).add
          ((differentiableAt_const _ |>.sub
            (differentiableAt_id.comp _ differentiableAt_fst).neg.exp).mul_const _))
      pde := fun t _ x ξ m ↦ by
        rw [(hderiv_f m ξ x t).deriv, (hasFDerivAt_const _ x).fderiv, zero_apply, add_zero]
        dsimp only [f, α, E₀]; ring }
  have hpos : ∀ m t x ξ, 0 ≤ t → 0 < f m t x ξ := fun m t x ξ ht ↦
    dvdmBgk_positivity hsol ht x ξ m (by simpa [f] using hf₀_pos m ξ)
  have hf_pow : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 2) (k : ℕ),
      Integrable (fun ξ : ℝ ↦ ξ ^ k * f m t x ξ) := by
    intro t x m k
    have hf0_pow : Integrable (fun ξ : ℝ ↦ ξ ^ k * f₀ m ξ) := by
      rw [show (fun ξ : ℝ ↦ ξ ^ k * f₀ m ξ) = fun ξ ↦ w m * (ξ ^ k * gaussianPDFReal 0 (v m) ξ)
        from funext fun ξ ↦ by dsimp [f₀]; ring]
      exact (KineticTransport.integrable_pow_mul_gaussianPDFReal 0 (hv_ne m) k).const_mul (w m)
    rw [show (fun ξ : ℝ ↦ ξ ^ k * f m t x ξ) =
        fun ξ ↦ Real.exp (-t) * (ξ ^ k * f₀ m ξ) +
          (1 - Real.exp (-t)) * (ξ ^ k * E₀ m ξ)
      from funext fun ξ ↦ by dsimp [f]; ring]
    exact (hf0_pow.const_mul _).add ((integrable_pow_mul_dvdmExpEquil l hα₀ m k).const_mul _)
  have hf_flux_int : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 2) (i : Fin 2),
      Integrable (fun ξ : ℝ ↦ (ξ * l m i * f m t x ξ) • dvdmElemMoment l m ξ) := by
    intro t x m i
    have h0 : ∀ m' : Fin 2, Integrable (fun ξ : ℝ ↦ ξ * l m' i * f m' t x ξ) := fun m' ↦
      ((hf_pow t x m' 1).const_mul (l m' i)).congr
        (Filter.Eventually.of_forall fun ξ ↦ by simp only [pow_one]; ring)
    have h1 : ∀ m' : Fin 2, Integrable (fun ξ : ℝ ↦ ξ * (ξ * l m' i * f m' t x ξ)) := fun m' ↦
      ((hf_pow t x m' 2).const_mul (l m' i)).congr
        (Filter.Eventually.of_forall fun ξ ↦ by ring)
    have h2 : ∀ m' : Fin 2, Integrable (fun ξ : ℝ ↦ ξ ^ 2 * (ξ * l m' i * f m' t x ξ)) := fun m' ↦
      ((hf_pow t x m' 3).const_mul (l m' i)).congr
        (Filter.Eventually.of_forall fun ξ ↦ by ring)
    exact integrable_smul_elemMoment_witness l h0 h1 h2 m
  have hconsv : ∀ t x, 0 ≤ t →
      deriv (fun s ↦ dvdmMacroVec l (fun m ξ ↦ f m s x ξ)) t +
        ∑ i : Fin 2, fderiv ℝ (fun y ↦
          dvdmMacroFlux (le_refl 2) l (fun m ξ ↦ f m t y ξ) i) x
          (EuclideanSpace.single i (1 : ℝ)) = 0 := fun t x ht ↦ by
    let B := Metric.ball t 1
    have hB : B ∈ 𝓝 t := Metric.ball_mem_nhds t one_pos
    let M : ℝ := Real.exp (|t| + 1)
    have ht_meas : ∀ m : Fin 2, ∀ᶠ s in 𝓝 t,
        AEStronglyMeasurable (fun ξ ↦ f m s x ξ • dvdmElemMoment l m ξ) volume :=
      fun m ↦ Filter.Eventually.of_forall fun s ↦ (hf_mom s x m).aestronglyMeasurable
    have ht_deriv_meas : ∀ m : Fin 2,
        AEStronglyMeasurable
          (fun ξ ↦ deriv (fun s ↦ f m s x ξ) t • dvdmElemMoment l m ξ) volume := fun m ↦ by
      rw [show (fun ξ ↦ deriv (fun s ↦ f m s x ξ) t • dvdmElemMoment l m ξ) =
          fun ξ ↦ Real.exp (-t) • (E₀ m ξ • dvdmElemMoment l m ξ -
            f₀ m ξ • dvdmElemMoment l m ξ)
        from funext fun ξ ↦ by
          rw [(hderiv_f m ξ x t).deriv, mul_sub, sub_smul, ← smul_smul, ← smul_smul, ← smul_sub]]
      exact (((hE₀_mom m).sub (hf₀_mom m)).smul (Real.exp (-t))).aestronglyMeasurable
    have ht_bound : ∀ m : Fin 2, ∃ bound : ℝ → ℝ, Integrable bound ∧
        ∀ᵐ ξ ∂volume, ∀ s ∈ B,
          ‖deriv (fun r ↦ f m r x ξ) s • dvdmElemMoment l m ξ‖ ≤ bound ξ := fun m ↦ by
      refine ⟨fun ξ ↦ M * (‖E₀ m ξ • dvdmElemMoment l m ξ‖ + ‖f₀ m ξ • dvdmElemMoment l m ξ‖),
        (((hE₀_mom m).norm).add ((hf₀_mom m).norm)).const_mul M,
        Filter.Eventually.of_forall fun ξ s hs ↦ ?_⟩
      have hs_exp : Real.exp (-s) ≤ M := by
        refine Real.exp_le_exp.mpr ?_
        have hdist : |s - t| < 1 := by simpa [B, Metric.mem_ball, Real.dist_eq] using hs
        linarith [neg_abs_le s, abs_sub_abs_le_abs_sub s t]
      rw [(hderiv_f m ξ x s).deriv, mul_sub, sub_smul, ← smul_smul, ← smul_smul, ← smul_sub,
        norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hs_exp (by positivity))
    have ht_diff : ∀ m : Fin 2, ∀ᵐ ξ ∂volume, ∀ s ∈ B,
        DifferentiableAt ℝ (fun r ↦ f m r x ξ) s :=
      fun m ↦ Filter.Eventually.of_forall fun ξ s _ ↦ (hderiv_f m ξ x s).differentiableAt
    have hx_diff : ∀ m : Fin 2, ∀ᵐ ξ ∂volume, ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        DifferentiableAt ℝ (fun z ↦ f m t z ξ) y :=
      fun m ↦ Filter.Eventually.of_forall fun ξ y _ ↦ differentiableAt_const (f m t x ξ)
    have hfd : ∀ m ξ y, fderiv ℝ (fun z ↦ f m t z ξ) y = 0 :=
      fun m ξ y ↦ (hasFDerivAt_const (f m t x ξ) y).fderiv
    refine dvdmBgk_macro_conservation hsol ht x hB ht_meas ht_deriv_meas ht_bound ht_diff
      Filter.univ_mem (hf_flux_int t x)
      (fun i m ↦ Filter.Eventually.of_forall fun y ↦ (hf_flux_int t y m i).aestronglyMeasurable)
      (fun i m ↦ by
        simp_rw [hfd]
        exact (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4))) volume).congr
          (Filter.Eventually.of_forall fun ξ ↦ by simp))
      (fun i m ↦ ⟨fun _ ↦ 0, integrable_zero _ _ _, Filter.Eventually.of_forall fun ξ y _ ↦ by
        simp [hfd]⟩)
      hx_diff
  have hH_strict_eq : dvdmEntropy E₀ < dvdmEntropy f₀ := by
    have hle := dvdmEntropy_dvdmExpEquil_le l hα₀ (fun m ξ ↦ (hf₀_pos m ξ).le)
      hf₀_ent hf₀_mom hmacro₀
    refine lt_of_le_of_ne hle.1 fun heq ↦ ?_
    have hint_eq := integral_congr_ae ((hle.2.mp heq) 0)
    have hE0_int : (∫ ξ : ℝ, E₀ 0 ξ) = C := by
      simpa [E₀, hρ 0] using integral_dvdmExpEquil l hα₀ 0
    rw [hint0 0, hw0, hE0_int] at hint_eq; linarith
  have hf_ent : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 2), 0 ≤ t →
      Integrable (fun ξ : ℝ ↦ f m t x ξ * Real.log (f m t x ξ) - f m t x ξ) := by
    intro t x m ht
    let lam : ℝ := Real.exp (-t)
    have hlam0 : 0 ≤ lam := (Real.exp_pos _).le
    have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
    have hlin : Integrable (fun ξ : ℝ ↦ Real.log (E₀ m ξ) * (f₀ m ξ - E₀ m ξ)) := by
      rw [show (fun ξ : ℝ ↦ Real.log (E₀ m ξ) * (f₀ m ξ - E₀ m ξ)) =
          fun ξ ↦ (innerSL ℝ α₀) ((f₀ m ξ - E₀ m ξ) • dvdmElemMoment l m ξ)
        from funext fun ξ ↦ by simp [E₀, mul_comm]]
      exact (innerSL ℝ α₀).integrable_comp
        (((hf₀_mom m).sub (hE₀_mom m)).congr
          (Filter.Eventually.of_forall fun _ ↦ (sub_smul _ _ _).symm))
    let lo : ℝ → ℝ := fun ξ ↦
      (E₀ m ξ * Real.log (E₀ m ξ) - E₀ m ξ) + lam * (Real.log (E₀ m ξ) * (f₀ m ξ - E₀ m ξ))
    let hi : ℝ → ℝ := fun ξ ↦
      lam * (f₀ m ξ * Real.log (f₀ m ξ) - f₀ m ξ) +
        (1 - lam) * (E₀ m ξ * Real.log (E₀ m ξ) - E₀ m ξ)
    have hcont : Continuous (fun ξ : ℝ ↦ f m t x ξ * Real.log (f m t x ξ) - f m t x ξ) :=
      ((hf_cont m t x).mul ((hf_cont m t x).log fun ξ ↦ (hpos m t x ξ ht).ne')).sub
        (hf_cont m t x)
    refine (((hE₀_ent m).add (hlin.const_mul lam)).norm.add
      (((hf₀_ent m).const_mul lam).add ((hE₀_ent m).const_mul (1 - lam))).norm).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have h_lo_le : lo ξ ≤ f m t x ξ * Real.log (f m t x ξ) - f m t x ξ := by
      have hbreg := dvdmBregmanTerm_nonneg (hpos m t x ξ ht).le (hE₀_pos m ξ)
      rw [dvdmBregmanTerm_apply] at hbreg
      have hdiff : f m t x ξ - E₀ m ξ = lam * (f₀ m ξ - E₀ m ξ) := by dsimp only [f, lam]; ring
      dsimp only [lo]; linarith
    have h_le_hi : f m t x ξ * Real.log (f m t x ξ) - f m t x ξ ≤ hi ξ := by
      have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (hf₀_pos m ξ).le)
        (Set.mem_Ici.mpr (hE₀_pos m ξ).le) hlam0 h1lam (by ring)
      simp only [smul_eq_mul] at hconv
      change _ ≤ _ at hconv; dsimp only [f, lam, hi]; linarith
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (lo ξ), abs_nonneg (hi ξ)],
      by linarith [le_abs_self (hi ξ), abs_nonneg (lo ξ)]⟩
  have hH_thm : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 < t →
      deriv (fun s ↦ dvdmEntropy (fun m ξ ↦ f m s x ξ)) t +
        ∑ i : Fin 2, fderiv ℝ (fun y ↦
          dvdmEntropyFlux (le_refl 2) l (fun m ξ ↦ f m t y ξ) i) x
          (EuclideanSpace.single i (1 : ℝ)) ≤ 0 := by
    intro t x ht
    let F' : Fin 2 → ℝ → ℝ → ℝ := fun m s ξ ↦
      Real.log (f m s x ξ) * (Real.exp (-s) * (E₀ m ξ - f₀ m ξ))
    have hball : Metric.ball t (t / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (half_pos ht)
    have hball_pos : ∀ s ∈ Metric.ball t (t / 2), 0 < s := fun s hs ↦ by
      linarith [(abs_lt.mp (Metric.mem_ball.mp hs)).1]
    have hbound : ∀ m : Fin 2, ∃ bound : ℝ → ℝ, Integrable bound ∧
        ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball t (t / 2), ‖F' m s ξ‖ ≤ bound ξ := by
      intro m
      have hv_pos : (0 : ℝ) < v m := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv_ne m))
      let c0 : ℝ := w m / Real.sqrt (2 * Real.pi * (v m : ℝ))
      have hc0_pos : 0 < c0 := div_pos (hw_pos m) (Real.sqrt_pos.mpr (by positivity))
      let K : ℝ := |Real.log c0|
      let A : ℝ := (2 * (v m : ℝ))⁻¹ + (1 / 2 : ℝ)
      let bound : ℝ → ℝ := fun ξ ↦ (K + A * ξ ^ 2) * (E₀ m ξ + f₀ m ξ)
      have hbound_int : Integrable bound := by
        rw [show bound = fun ξ ↦
            K * E₀ m ξ + A * (ξ ^ 2 * E₀ m ξ) + (K * f₀ m ξ + A * (ξ ^ 2 * f₀ m ξ))
          from funext fun ξ ↦ by dsimp only [bound]; ring]
        have i4 : Integrable (fun ξ ↦ A * (ξ ^ 2 * f₀ m ξ)) :=
          (((KineticTransport.integrable_pow_mul_gaussianPDFReal 0 (hv_ne m) 2).const_mul
            (w m)).const_mul A).congr (Filter.Eventually.of_forall fun ξ ↦ by dsimp only [f₀]; ring)
        exact (((integrable_dvdmExpEquil l hα₀ m).const_mul K).add
          ((integrable_pow_mul_dvdmExpEquil l hα₀ m 2).const_mul A)).add
          ((((integrable_gaussianPDFReal 0 (v m)).const_mul (w m)).const_mul K).add i4)
      refine ⟨bound, hbound_int, Filter.Eventually.of_forall fun ξ s hs ↦ ?_⟩
      have hs_pos := hball_pos s hs
      have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
      have hexp_le1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs_pos.le)
      have h1exp : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.mpr hexp_le1
      have hlog_abs : |Real.log (f m s x ξ)| ≤ |Real.log (f₀ m ξ)| + |Real.log (E₀ m ξ)| := by
        rcases le_total (f₀ m ξ) (E₀ m ξ) with hle | hle
        · have h1 : Real.log (f₀ m ξ) ≤ Real.log (f m s x ξ) :=
            Real.log_le_log (hf₀_pos m ξ) (by dsimp only [f]; nlinarith)
          have h2 : Real.log (f m s x ξ) ≤ Real.log (E₀ m ξ) :=
            Real.log_le_log (hpos m s x ξ hs_pos.le) (by dsimp only [f]; nlinarith)
          exact abs_le.mpr
            ⟨by linarith [neg_abs_le (Real.log (f₀ m ξ)), abs_nonneg (Real.log (E₀ m ξ))],
             by linarith [le_abs_self (Real.log (E₀ m ξ)), abs_nonneg (Real.log (f₀ m ξ))]⟩
        · have h1 : Real.log (E₀ m ξ) ≤ Real.log (f m s x ξ) :=
            Real.log_le_log (hE₀_pos m ξ) (by dsimp only [f]; nlinarith)
          have h2 : Real.log (f m s x ξ) ≤ Real.log (f₀ m ξ) :=
            Real.log_le_log (hpos m s x ξ hs_pos.le) (by dsimp only [f]; nlinarith)
          exact abs_le.mpr
            ⟨by linarith [neg_abs_le (Real.log (E₀ m ξ)), abs_nonneg (Real.log (f₀ m ξ))],
             by linarith [le_abs_self (Real.log (f₀ m ξ)), abs_nonneg (Real.log (E₀ m ξ))]⟩
      have hlog_f0 : |Real.log (f₀ m ξ)| ≤ K + (2 * (v m : ℝ))⁻¹ * ξ ^ 2 := by
        rw [show f₀ m ξ = c0 * Real.exp (-(ξ ^ 2) / (2 * (v m : ℝ))) from by
            simp [f₀, gaussianPDFReal_def, c0]; ring,
          Real.log_mul hc0_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ξ))
          (by positivity))]
        exact le_of_eq (by dsimp only [K]; ring)
      have hlog_E0 : |Real.log (E₀ m ξ)| ≤ (1 / 2 : ℝ) * ξ ^ 2 := by
        rw [show E₀ m ξ = Real.exp (-(ξ ^ 2 / 2)) from by
            simp [E₀, dvdmExpEquil_apply, inner_dvdmElemMoment, α₀],
          Real.log_exp, abs_neg, abs_of_nonneg (by positivity)]
        exact le_of_eq (by ring)
      have hdiff_abs : |E₀ m ξ - f₀ m ξ| ≤ E₀ m ξ + f₀ m ξ := by
        rw [abs_le]; constructor <;> linarith [hE₀_pos m ξ, hf₀_pos m ξ]
      have hlog_bd : |Real.log (f m s x ξ)| ≤ K + A * ξ ^ 2 := by dsimp only [A]; linarith
      rw [Real.norm_eq_abs]; dsimp only [F']; rw [abs_mul, abs_mul, abs_of_pos hexp_pos]
      exact (mul_le_mul hlog_bd (mul_le_mul hexp_le1 hdiff_abs (abs_nonneg _) zero_le_one)
        (mul_nonneg hexp_pos.le (abs_nonneg _)) (by positivity)).trans_eq (by
          dsimp only [bound]; ring)
    have hF'_meas : ∀ m s, 0 ≤ s → AEStronglyMeasurable (F' m s) volume := fun m s hs ↦
      (((hf_cont m s x).log fun ξ ↦ (hpos m s x ξ hs).ne').mul (continuous_const.mul
        ((continuous_dvdmExpEquil l α₀ m).sub (hf₀_cont m)))).aestronglyMeasurable
    have ht_bound' : ∀ m : Fin 2, ∃ bound : ℝ → ℝ, Integrable bound ∧
        ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball t (t / 2),
          ‖Real.log (f m s x ξ) * deriv (fun r ↦ f m r x ξ) s‖ ≤ bound ξ := by
      intro m
      obtain ⟨bound, hbound_int, hbound_le⟩ := hbound m
      refine ⟨bound, hbound_int, hbound_le.mono fun ξ hξ s hs ↦ ?_⟩
      rw [(hderiv_f m ξ x s).deriv]
      exact hξ s hs
    have hx_flux_int : ∀ (m : Fin 2) (i : Fin 2),
        Integrable (fun ξ : ℝ ↦
          ξ * l m i * (f m t x ξ * Real.log (f m t x ξ) - f m t x ξ)) := by
      intro m i
      have hf0_pow : ∀ k : ℕ, Integrable (fun ξ : ℝ ↦ ξ ^ k * f₀ m ξ) := fun k ↦ by
        rw [show (fun ξ : ℝ ↦ ξ ^ k * f₀ m ξ) = fun ξ ↦ w m * (ξ ^ k * gaussianPDFReal 0 (v m) ξ)
          from funext fun ξ ↦ by dsimp [f₀]; ring]
        exact (KineticTransport.integrable_pow_mul_gaussianPDFReal 0 (hv_ne m) k).const_mul (w m)
      have hv_pos : (0 : ℝ) < v m := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv_ne m))
      let c0 : ℝ := w m / Real.sqrt (2 * Real.pi * (v m : ℝ))
      have hc0_pos : 0 < c0 := div_pos (hw_pos m) (Real.sqrt_pos.mpr (by positivity))
      let K : ℝ := |Real.log c0| + 1
      let A : ℝ := (2 * (v m : ℝ))⁻¹ + (1 / 2 : ℝ)
      let bound : ℝ → ℝ := fun ξ ↦
        |l m i| * (K * (1 + ξ ^ 2) + A * (ξ ^ 2 + ξ ^ 4)) * (E₀ m ξ + f₀ m ξ)
      have hbound_int : Integrable bound := by
        have hdom_e : Integrable (fun ξ ↦ (K * (1 + ξ ^ 2) + A * (ξ ^ 2 + ξ ^ 4)) * E₀ m ξ) := by
          rw [show (fun ξ ↦ (K * (1 + ξ ^ 2) + A * (ξ ^ 2 + ξ ^ 4)) * E₀ m ξ) =
              fun ξ ↦ K * (E₀ m ξ + ξ ^ 2 * E₀ m ξ) + A * (ξ ^ 2 * E₀ m ξ + ξ ^ 4 * E₀ m ξ)
            from funext fun ξ ↦ by ring]
          exact (((integrable_dvdmExpEquil l hα₀ m).add
              (integrable_pow_mul_dvdmExpEquil l hα₀ m 2)).const_mul K).add
            (((integrable_pow_mul_dvdmExpEquil l hα₀ m 2).add
              (integrable_pow_mul_dvdmExpEquil l hα₀ m 4)).const_mul A)
        have hdom_f : Integrable (fun ξ ↦ (K * (1 + ξ ^ 2) + A * (ξ ^ 2 + ξ ^ 4)) * f₀ m ξ) := by
          rw [show (fun ξ ↦ (K * (1 + ξ ^ 2) + A * (ξ ^ 2 + ξ ^ 4)) * f₀ m ξ) =
              fun ξ ↦ K * (ξ ^ 0 * f₀ m ξ + ξ ^ 2 * f₀ m ξ) +
                A * (ξ ^ 2 * f₀ m ξ + ξ ^ 4 * f₀ m ξ)
            from funext fun ξ ↦ by simp; ring]
          exact (((hf0_pow 0).add (hf0_pow 2)).const_mul K).add
            (((hf0_pow 2).add (hf0_pow 4)).const_mul A)
        rw [show bound = fun ξ ↦ |l m i| *
            ((K * (1 + ξ ^ 2) + A * (ξ ^ 2 + ξ ^ 4)) * E₀ m ξ +
              (K * (1 + ξ ^ 2) + A * (ξ ^ 2 + ξ ^ 4)) * f₀ m ξ)
          from funext fun ξ ↦ by dsimp only [bound]; ring]
        exact (hdom_e.add hdom_f).const_mul _
      have hcont : Continuous (fun ξ : ℝ ↦
          ξ * l m i * (f m t x ξ * Real.log (f m t x ξ) - f m t x ξ)) :=
        (continuous_id.mul continuous_const).mul
          (((hf_cont m t x).mul ((hf_cont m t x).log fun ξ ↦ (hpos m t x ξ ht.le).ne')).sub
            (hf_cont m t x))
      refine hbound_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
      have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
      have hlog_abs : |Real.log (f m t x ξ)| ≤ |Real.log (f₀ m ξ)| + |Real.log (E₀ m ξ)| := by
        rcases le_total (f₀ m ξ) (E₀ m ξ) with hle | hle
        · have h1 : Real.log (f₀ m ξ) ≤ Real.log (f m t x ξ) :=
            Real.log_le_log (hf₀_pos m ξ) (by dsimp only [f]; nlinarith [(Real.exp_pos (-t)).le])
          have h2 : Real.log (f m t x ξ) ≤ Real.log (E₀ m ξ) :=
            Real.log_le_log (hpos m t x ξ ht.le)
              (by dsimp only [f]; nlinarith [(Real.exp_pos (-t)).le])
          exact abs_le.mpr
            ⟨by linarith [neg_abs_le (Real.log (f₀ m ξ)), abs_nonneg (Real.log (E₀ m ξ))],
             by linarith [le_abs_self (Real.log (E₀ m ξ)), abs_nonneg (Real.log (f₀ m ξ))]⟩
        · have h1 : Real.log (E₀ m ξ) ≤ Real.log (f m t x ξ) :=
            Real.log_le_log (hE₀_pos m ξ) (by dsimp only [f]; nlinarith [(Real.exp_pos (-t)).le])
          have h2 : Real.log (f m t x ξ) ≤ Real.log (f₀ m ξ) :=
            Real.log_le_log (hpos m t x ξ ht.le)
              (by dsimp only [f]; nlinarith [(Real.exp_pos (-t)).le])
          exact abs_le.mpr
            ⟨by linarith [neg_abs_le (Real.log (E₀ m ξ)), abs_nonneg (Real.log (f₀ m ξ))],
             by linarith [le_abs_self (Real.log (f₀ m ξ)), abs_nonneg (Real.log (E₀ m ξ))]⟩
      have hlog_f0 : |Real.log (f₀ m ξ)| ≤ |Real.log c0| + (2 * (v m : ℝ))⁻¹ * ξ ^ 2 := by
        rw [show f₀ m ξ = c0 * Real.exp (-(ξ ^ 2) / (2 * (v m : ℝ))) from by
            simp [f₀, gaussianPDFReal_def, c0]; ring,
          Real.log_mul hc0_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ξ))
          (by positivity))]
        exact le_of_eq (by ring)
      have hlog_E0 : |Real.log (E₀ m ξ)| ≤ (1 / 2 : ℝ) * ξ ^ 2 := by
        rw [show E₀ m ξ = Real.exp (-(ξ ^ 2 / 2)) from by
            simp [E₀, dvdmExpEquil_apply, inner_dvdmElemMoment, α₀],
          Real.log_exp, abs_neg, abs_of_nonneg (by positivity)]
        exact le_of_eq (by ring)
      have hf_le_sum : f m t x ξ ≤ E₀ m ξ + f₀ m ξ := by
        have hpos_e := (Real.exp_pos (-t)).le
        have h1 : 1 - Real.exp (-t) ≤ 1 := by linarith
        dsimp only [f]; nlinarith [hf₀_pos m ξ, hE₀_pos m ξ]
      have habs_xi : |ξ| ≤ 1 + ξ ^ 2 := by nlinarith [sq_abs ξ]
      have hlog1 : |Real.log (f m t x ξ) - 1| ≤ K + A * ξ ^ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_one]
        dsimp only [K, A]
        linarith
      have hxi_sq : |ξ| * (K + A * ξ ^ 2) ≤ K * (1 + ξ ^ 2) + A * (ξ ^ 2 + ξ ^ 4) := by
        have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
        have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
        calc |ξ| * (K + A * ξ ^ 2)
            = K * |ξ| + A * (|ξ| * ξ ^ 2) := by ring
          _ ≤ K * (1 + ξ ^ 2) + A * ((1 + ξ ^ 2) * ξ ^ 2) := by gcongr
          _ = K * (1 + ξ ^ 2) + A * (ξ ^ 2 + ξ ^ 4) := by ring
      rw [Real.norm_eq_abs, show ξ * l m i * (f m t x ξ * Real.log (f m t x ξ) - f m t x ξ) =
          l m i * (ξ * ((Real.log (f m t x ξ) - 1) * f m t x ξ)) by ring,
        abs_mul, abs_mul, abs_mul, abs_of_pos (hpos m t x ξ ht.le)]
      have hpos_f := (hpos m t x ξ ht.le).le
      have hpos_sum : 0 ≤ E₀ m ξ + f₀ m ξ := add_nonneg (hE₀_pos m ξ).le (hf₀_pos m ξ).le
      have hK_A : 0 ≤ K + A * ξ ^ 2 := by dsimp only [K, A]; positivity
      calc |l m i| * (|ξ| * (|Real.log (f m t x ξ) - 1| * f m t x ξ))
          ≤ |l m i| * (|ξ| * ((K + A * ξ ^ 2) * (E₀ m ξ + f₀ m ξ))) := by
            gcongr
        _ = |l m i| * ((|ξ| * (K + A * ξ ^ 2)) * (E₀ m ξ + f₀ m ξ)) := by ring
        _ ≤ |l m i| * ((K * (1 + ξ ^ 2) + A * (ξ ^ 2 + ξ ^ 4)) * (E₀ m ξ + f₀ m ξ)) := by
            gcongr
        _ = bound ξ := by dsimp only [bound]; ring
    have hfd : ∀ m ξ y, fderiv ℝ (fun z ↦ f m t z ξ) y = 0 :=
      fun m ξ y ↦ (hasFDerivAt_const (f m t x ξ) y).fderiv
    exact dvdmBgk_hTheorem hsol ht.le x (fun m ξ ↦ hpos m t x ξ ht.le) hball
      (fun m ↦ hf_ent t x m ht.le)
      (fun m ↦ by
        filter_upwards [hball] with s hs
        exact (((hf_cont m s x).mul ((hf_cont m s x).log fun ξ ↦
          (hpos m s x ξ (hball_pos s hs).le).ne')).sub (hf_cont m s x)).aestronglyMeasurable)
      (fun m ↦ by
        rw [show (fun ξ ↦ Real.log (f m t x ξ) * deriv (fun s ↦ f m s x ξ) t) = F' m t
          from funext fun ξ ↦ by dsimp only [F']; rw [(hderiv_f m ξ x t).deriv]]
        exact hF'_meas m t ht.le)
      ht_bound'
      (fun m ↦ Filter.Eventually.of_forall fun ξ s hs ↦ hpos m s x ξ (hball_pos s hs).le)
      (fun m ↦ Filter.Eventually.of_forall fun ξ s _ ↦ (hderiv_f m ξ x s).differentiableAt)
      Filter.univ_mem hx_flux_int
      (fun i m ↦ Filter.Eventually.of_forall fun y ↦ (hx_flux_int m i).aestronglyMeasurable)
      (fun i m ↦ by
        simp_rw [hfd]
        exact (aestronglyMeasurable_const :
          AEStronglyMeasurable (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) volume).congr
          (Filter.Eventually.of_forall fun ξ ↦ by simp))
      (fun i m ↦ ⟨fun _ ↦ 0, integrable_zero _ _ _, Filter.Eventually.of_forall fun ξ y _ ↦ by
        simp [hfd]⟩)
      (fun m ↦ Filter.Eventually.of_forall fun ξ y _ ↦ hpos m t x ξ ht.le)
      (fun m ↦ Filter.Eventually.of_forall fun ξ y _ ↦ differentiableAt_const (f m t x ξ))
  have hH_decay : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 < t →
      dvdmEntropy (fun m ξ ↦ f m t x ξ) < dvdmEntropy (fun m ξ ↦ f m 0 x ξ) := by
    intro t x ht
    let lam : ℝ := Real.exp (-t)
    have h1lam_pos : 0 < 1 - lam := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    have hle : dvdmEntropy (fun m ξ ↦ f m t x ξ) ≤
        lam * dvdmEntropy f₀ + (1 - lam) * dvdmEntropy E₀ := by
      simp only [dvdmEntropy_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hf₀_ent m).const_mul lam) ((hE₀_ent m).const_mul (1 - lam))]
      refine integral_mono (hf_ent t x m ht.le)
        (((hf₀_ent m).const_mul lam).add ((hE₀_ent m).const_mul (1 - lam))) fun ξ ↦ ?_
      have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (hf₀_pos m ξ).le)
        (Set.mem_Ici.mpr (hE₀_pos m ξ).le) (Real.exp_pos _).le h1lam_pos.le (by ring)
      simp only [smul_eq_mul] at hconv
      change _ ≤ _ at hconv; dsimp only [f, lam] at *; linarith
    rw [show (fun m ξ ↦ f m 0 x ξ) = f₀ by ext m ξ; simp [f]]
    exact lt_of_le_of_lt hle (by nlinarith)
  exact ⟨f, α, isDvdmDirectionSet_coordDir 2, hsol, hpos, hconsv, hH_thm, hH_decay⟩

end Papers.arxiv_2206_00572
