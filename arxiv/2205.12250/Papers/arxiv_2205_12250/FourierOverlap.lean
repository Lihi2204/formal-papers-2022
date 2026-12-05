module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilin Abrahamsen, Lin Lin, "Efficient
   anti-symmetrization of a neural network layer by taming the sign problem", arXiv:2205.12250
   (v1), https://arxiv.org/abs/2205.12250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2205_12250.OverlapKernel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Fourier Overlap Representation, High-Pass Approximation, and Kernel Derivatives

Formalizes the Fourier-domain overlap identities for antisymmetrized single neurons, the weight
separation lemma, high-pass convolution approximation and norm bounds, and adjugate/derivative
bounds on the Gaussian overlap line in Lean with standard axioms.

## Main declarations

* Fourier representation: `shiftedHat`, `highPassOn`, `singleNeuron_highPassOn`,
  `antisym_singleNeuron_highPassOn`, `memLp_singleNeuron_highPassOn`,
  `tendsto_rhoNormSq_antisym_singleNeuron_sub_highPass`, `rhoInner_antisym_singleNeuron`,
  `rhoNormSq_antisym_singleNeuron`, `rhoNormSq_antisym_singleNeuron_gaussEnv`,
  `sqrt_rhoNormSq_antisym_singleNeuron_le`.
* Separation & convolution approximation: `exists_weightSep_le_norm_sub_smul`,
  `norm_overlapLine_sub_multiFourier_le`, `rhoNormSq_singleNeuron_highPass_eq_double_integral`,
  `abs_rhoNormSq_antisym_highPass_sub_le`.
* Adjugate & gradient bounds: `norm_adjugate_overlapMatrix_le_one`,
  `differentiable_overlapLine_gaussEnv_left`, `norm_deriv_overlapLine_gaussEnv_left_le`,
  `differentiable_overlapLine_gaussEnv_right`, `norm_deriv_overlapLine_gaussEnv_right_le`.

## Source correspondence

Sections 5 (`\eqref{FdefA}`, `lem:Eiint`), 6 (`lem:highpass_A_or_not`, `lem:almost_fourier_X`,
`lem:delta`), and 9 (`lem:gradbound`, `cor:Dgradbound`) of `arXiv:2205.12250v1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_12250

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix NNReal ENNReal Topology

/-! ### 1. Fourier Representation and Overlap Formula (`\eqref{FdefA}`, `lem:Eiint`) -/
section FourierRep

/-- Bias-shifted frequency profile `τ̂_b(θ) = τ̂(θ) e^{i θ b}`. -/
def shiftedHat (τhat : ℝ → ℂ) (b : ℝ) (θ : ℝ) : ℂ :=
  τhat θ * Complex.exp (Complex.I * (θ : ℂ) * (b : ℂ))

/-- Frequency-restricted high-pass synthesis `(2π)^(-1/2) ∫_S τ̂(θ) e^{iθy} dθ`. -/
noncomputable def highPassOn (τhat : ℝ → ℂ) (S : Set ℝ) (y : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    ∫ θ in S, τhat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))

theorem shiftedHat_def (τhat : ℝ → ℂ) (b θ : ℝ) :
    shiftedHat τhat b θ = τhat θ * Complex.exp (Complex.I * (θ : ℂ) * (b : ℂ)) := rfl

theorem highPassOn_def (τhat : ℝ → ℂ) (S : Set ℝ) (y : ℝ) :
    highPassOn τhat S y = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ θ in S, τhat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) := rfl

/-- Pointwise modulus preservation `‖τ̂_b(θ)‖ = ‖τ̂(θ)‖`. -/
theorem norm_shiftedHat (τhat : ℝ → ℂ) (b θ : ℝ) : ‖shiftedHat τhat b θ‖ = ‖τhat θ‖ := by
  rw [shiftedHat_def, norm_mul,
    show Complex.I * (θ : ℂ) * (b : ℂ) = ((θ * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Identification of `highPass τhat t` with `highPassOn τhat {θ | t < |θ|}`. -/
theorem highPass_eq_highPassOn (τhat : ℝ → ℂ) (t y : ℝ) :
    highPass τhat t y = highPassOn τhat {θ : ℝ | t < |θ|} y := rfl

/-- Integral representation of `singleNeuron (highPassOn τhat S) w b`. -/
theorem singleNeuron_highPassOn {n d : ℕ} (τhat : ℝ → ℂ) (S : Set ℝ)
    (w : Config n d) (b : ℝ) (x : Config n d) :
    singleNeuron (highPassOn τhat S) w b x = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ θ in S, shiftedHat τhat b θ * expNeuron (θ • w) 0 x := by
  rw [singleNeuron_apply, highPassOn_def]
  congr 1; refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  simp only [shiftedHat_def, expNeuron_def, configInner_smul_left, add_zero]
  rw [show Complex.I * (θ : ℂ) * ((configInner w x + b : ℝ) : ℂ) =
    Complex.I * (θ : ℂ) * (b : ℂ) + Complex.I * ((θ * configInner w x : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_add]; ring

/-- Integral representation of `singleNeuron (highPass τhat ε) w b`. -/
theorem singleNeuron_highPass {n d : ℕ} (τhat : ℝ → ℂ) (ε : ℝ)
    (w : Config n d) (b : ℝ) (x : Config n d) :
    singleNeuron (highPass τhat ε) w b x = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ θ in {θ : ℝ | ε < |θ|}, shiftedHat τhat b θ * expNeuron (θ • w) 0 x :=
  singleNeuron_highPassOn τhat {θ : ℝ | ε < |θ|} w b x

/-- Antisymmetrization commutes with frequency-restricted Fourier synthesis integrals. -/
theorem antisym_singleNeuron_highPassOn {n d : ℕ} {τhat : ℝ → ℂ} {S : Set ℝ}
    (hint : IntegrableOn τhat S) (w : Config n d) (b : ℝ) (x : Config n d) :
    antisym (singleNeuron (highPassOn τhat S) w b) x = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ θ in S, shiftedHat τhat b θ * antisym (expNeuron (θ • w) 0) x := by
  have hint_perm : ∀ π : Equiv.Perm (Fin n),
      IntegrableOn (fun θ ↦ shiftedHat τhat b θ * permAct π (expNeuron (θ • w) 0) x) S :=
    fun π ↦ by
      refine Integrable.mono' hint.norm ?_ (ae_of_all _ fun θ ↦ by
        rw [norm_mul, norm_shiftedHat, permAct_def, norm_expNeuron, mul_one])
      have hc : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ) * (b : ℂ)) *
          expNeuron (θ • w) 0 (fun i ↦ x (π i))) := by
        simp only [expNeuron_def, configInner_smul_left, add_zero]; fun_prop
      exact (hint.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr
        (ae_of_all _ fun θ ↦ by simp [shiftedHat_def, permAct_def, mul_assoc])
  rw [antisym_def]
  have hperm : ∀ π : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign π : ℤ) : ℂ) * permAct π (singleNeuron (highPassOn τhat S) w b) x =
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ θ in S, ((Equiv.Perm.sign π : ℤ) : ℂ) *
          (shiftedHat τhat b θ * permAct π (expNeuron (θ • w) 0) x) := fun π ↦ by
    rw [permAct_def, singleNeuron_highPassOn, mul_left_comm,
      ← integral_const_mul (μ := volume.restrict S)]; rfl
  simp_rw [hperm, ← Finset.mul_sum]
  rw [← integral_finsetSum _ fun π _ ↦ (hint_perm π).const_mul _, mul_left_comm]
  have hpull : ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) * ∫ θ in S, ∑ π : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign π : ℤ) : ℂ) * (shiftedHat τhat b θ * permAct π (expNeuron (θ • w) 0) x) =
      ∫ θ in S, ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) * ∑ π : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign π : ℤ) : ℂ) * (shiftedHat τhat b θ * permAct π (expNeuron (θ • w) 0) x) :=
    (integral_const_mul _ _).symm
  rw [hpull]; congr 1; refine integral_congr_ae (ae_of_all (volume.restrict S) fun θ ↦ ?_)
  dsimp only; rw [antisym_def]; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun π _ ↦ by ring

/-- Boundedness and `L^2(ρ_n)` membership of `singleNeuron (highPassOn τhat S) w b`. -/
theorem memLp_singleNeuron_highPassOn {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] {τhat : ℝ → ℂ} {S : Set ℝ} (hint : IntegrableOn τhat S)
    (w : Config n d) (b : ℝ) : MemLp (singleNeuron (highPassOn τhat S) w b) 2 (prodMeasure ρ) := by
  obtain ⟨hc, hb⟩ := continuous_and_bound_highPassOn hint
  have hcont : Continuous (singleNeuron (highPassOn τhat S) w b) := by
    rw [show singleNeuron (highPassOn τhat S) w b =
      (fun y : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ θ in S, τhat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))) ∘
      (fun x : Config n d ↦ configInner w x + b) from funext fun x ↦ by
        simp [singleNeuron_apply, highPassOn_def]]
    exact hc.comp ((continuous_configInner_right w).add continuous_const)
  exact MemLp.of_bound hcont.aestronglyMeasurable
    ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ θ in S, ‖τhat θ‖)
    (ae_of_all _ fun x ↦ hb (configInner w x + b))

private lemma aestronglyMeasurable_shiftedHat_mul
    {β : Type*} [MeasurableSpace β] {μ₁ μ₂ : Measure ℝ} {μ : Measure β}
    {q₁ q₂ : β → ℝ} {τhat₁ τhat₂ : ℝ → ℂ} (h₁ : AEStronglyMeasurable τhat₁ μ₁)
    (h₂ : AEStronglyMeasurable τhat₂ μ₂)
    (hq₁ : QuasiMeasurePreserving q₁ μ μ₁)
    (hq₂ : QuasiMeasurePreserving q₂ μ μ₂)
    (b₁ b₂ : ℝ) {K : β → ℂ} (hK : AEStronglyMeasurable K μ) :
    AEStronglyMeasurable (fun q : β ↦
      starRingEnd ℂ (shiftedHat τhat₁ b₁ (q₁ q)) * shiftedHat τhat₂ b₂ (q₂ q) * K q) μ := by
  have hc : Continuous (fun p : ℝ × ℝ ↦
      starRingEnd ℂ (Complex.exp (Complex.I * (p.1 : ℂ) * (b₁ : ℂ))) *
        Complex.exp (Complex.I * (p.2 : ℂ) * (b₂ : ℂ))) := by fun_prop
  have hm : AEStronglyMeasurable (fun q : β ↦
      starRingEnd ℂ (Complex.exp (Complex.I * (q₁ q : ℂ) * (b₁ : ℂ))) *
        Complex.exp (Complex.I * (q₂ q : ℂ) * (b₂ : ℂ))) μ :=
    (hc.measurable.comp_aemeasurable
      (hq₁.aemeasurable.prodMk hq₂.aemeasurable)).aestronglyMeasurable
  exact (((h₁.comp_quasiMeasurePreserving hq₁).star.mul
    (h₂.comp_quasiMeasurePreserving hq₂)).mul (hm.mul hK)).congr
    (ae_of_all _ fun q ↦ by
      simp only [Pi.mul_apply, Pi.star_apply, Function.comp_apply, Complex.star_def,
        shiftedHat_def, map_mul]; ring)

/-- `L^2(ρ_n)` convergence `𝒜(τ_{w,b}^{HP(ε)}) → 𝒜(τ_{w,b})` from explicit Fourier inversion
error bounds. -/
theorem tendsto_rhoNormSq_antisym_singleNeuron_sub_highPass_of_bound {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τ τhat : ℝ → ℂ} (hτ : Measurable τ)
    (hint : ∀ ε > 0, IntegrableOn τhat {θ : ℝ | ε < |θ|})
    (p : Polynomial ℂ) (C : ℝ → ℂ) (g : ℝ → ℝ) (P : Polynomial ℝ) (M ε₀ : ℝ)
    (hpdeg : p.natDegree + 2 ≤ n) (hε₀ : 0 < ε₀) (hM : 0 < M)
    (hg : ∀ y, 0 ≤ g y ∧ g y ≤ P.eval |y|)
    (hbound : ∀ ε, 0 < ε → ε < ε₀ → ∀ y,
      ‖lowPass τ τhat ε y - p.eval (y : ℂ) - C ε‖ ≤ M * ε * g y)
    (hmom : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (2 * P.natDegree)) ρ)
    (w : Config n d) (b : ℝ) :
    Filter.Tendsto (fun ε ↦ rhoNormSq ρ (fun x ↦
      antisym (singleNeuron τ w b) x - antisym (singleNeuron (highPass τhat ε) w b) x))
      (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ := (Nat.factorial n : ℝ) * (M ^ 2 *
    ∫ x : Config n d, (P.eval |configInner w x + b|) ^ 2 ∂(prodMeasure ρ))
  have hP_mem := memLp_polyEval_abs_configInner ρ w b P hmom
  have hP_int := (memLp_two_iff_integrable_sq_norm hP_mem.aestronglyMeasurable).mp hP_mem
  have hle : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ rhoNormSq ρ (fun x ↦
        antisym (singleNeuron τ w b) x - antisym (singleNeuron (highPass τhat ε) w b) x) ∧
      rhoNormSq ρ (fun x ↦ antisym (singleNeuron τ w b) x -
        antisym (singleNeuron (highPass τhat ε) w b) x) ≤ K * ε ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    refine ⟨rhoNormSq_nonneg ρ _, ?_⟩
    let rem : ℝ → ℂ := fun y ↦ lowPass τ τhat ε y - p.eval (y : ℂ) - C ε
    have hrem_meas : Measurable rem :=
      (hτ.sub ((continuous_and_bound_highPassOn (hint ε hε.1)).1.congr fun y ↦
        (highPass_def τhat ε y).symm).measurable).sub
        (p.continuous.comp Complex.continuous_ofReal).measurable |>.sub measurable_const
    have hrem_mem : MemLp (singleNeuron rem w b) 2 (prodMeasure ρ) := by
      refine (hP_mem.const_mul (M * ε)).mono
        (hrem_meas.comp ((measurable_configInner_right w).add_const b)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      simpa only [singleNeuron_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_pos hM hε.1).le,
        abs_of_nonneg (le_trans (hg _).1 (hg _).2)] using
        (hbound ε hε.1 hε.2 (configInner w x + b)).trans
          (mul_le_mul_of_nonneg_left (hg _).2 (mul_pos hM hε.1).le)
    have hsub_eq : (fun x ↦ antisym (singleNeuron τ w b) x -
        antisym (singleNeuron (highPass τhat ε) w b) x) = antisym (singleNeuron rem w b) := by
      have hpoly := antisym_singleNeuron_polynomial_eq_zero (p + Polynomial.C (C ε))
        (le_trans (Nat.add_le_add_right ((Polynomial.natDegree_add_le p (Polynomial.C (C ε))).trans
          (by simp)) 2) hpdeg) w b
      rw [show (fun x ↦ antisym (singleNeuron τ w b) x -
          antisym (singleNeuron (highPass τhat ε) w b) x) =
          antisym (singleNeuron (lowPass τ τhat ε) w b) from by
        rw [show singleNeuron (lowPass τ τhat ε) w b =
          singleNeuron τ w b - singleNeuron (highPass τhat ε) w b from by
            ext x; simp [singleNeuron_apply, lowPass_def], antisym_sub]; rfl,
        show singleNeuron (lowPass τ τhat ε) w b = singleNeuron rem w b +
          singleNeuron (fun y : ℝ ↦ (p + Polynomial.C (C ε)).eval (y : ℂ)) w b from by
        ext x; simp [singleNeuron_apply, rem], antisym_add, hpoly, add_zero]
    rw [hsub_eq]
    refine (rhoNormSq_antisym_le_factorial_mul ρ hrem_mem).trans ?_
    rw [rhoNormSq_def]
    calc (Nat.factorial n : ℝ) * ∫ x, ‖singleNeuron rem w b x‖ ^ 2 ∂(prodMeasure ρ)
        ≤ (Nat.factorial n : ℝ) *
            ∫ x, (M * ε) ^ 2 * (P.eval |configInner w x + b|) ^ 2 ∂(prodMeasure ρ) := by
          refine mul_le_mul_of_nonneg_left (integral_mono (integrable_norm_sq_of_memLp ρ hrem_mem)
            ((hP_int.congr (ae_of_all _ fun x ↦ by
              simp only [Real.norm_eq_abs, sq_abs])).const_mul ((M * ε) ^ 2)) fun x ↦ ?_)
            (by positivity)
          have hsq := pow_le_pow_left₀ (norm_nonneg _)
            ((hbound ε hε.1 hε.2 (configInner w x + b)).trans
              (mul_le_mul_of_nonneg_left (hg _).2 (mul_pos hM hε.1).le)) 2
          calc ‖singleNeuron rem w b x‖ ^ 2 ≤ (M * ε * P.eval |configInner w x + b|) ^ 2 := hsq
            _ = (M * ε) ^ 2 * P.eval |configInner w x + b| ^ 2 := by ring
      _ = K * ε ^ 2 := by rw [integral_const_mul]; simp only [K, mul_pow]; ring
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ K * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have ht : Filter.Tendsto (fun ε : ℝ ↦ K * ε ^ 2) (𝓝 0) (𝓝 (K * 0 ^ 2)) :=
      (continuous_const.mul (continuous_pow 2)).tendsto 0
    rw [zero_pow two_ne_zero, mul_zero] at ht; exact ht.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

/-- `L^2(ρ_n)` convergence `𝒜(τ_{w,b}^{HP(ε)}) → 𝒜(τ_{w,b})` (`\eqref{FdefA}`) under
`HasFourierInversionDeg`. -/
theorem tendsto_rhoNormSq_antisym_singleNeuron_sub_highPass {n d deg : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg) (hdeg : deg + 2 ≤ n)
    (hmom : ∀ k : ℕ, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ k) ρ)
    (w : Config n d) (b : ℝ) :
    Filter.Tendsto (fun ε ↦ rhoNormSq ρ (fun x ↦
      antisym (singleNeuron τ w b) x - antisym (singleNeuron (highPass τhat ε) w b) x))
      (𝓝[>] 0) (𝓝 0) := by
  rcases (hasFourierInversionDeg_def τ τhat deg).mp hfi with
    ⟨hτ, _, hint, p, C, g, P, M, ε₀, hpdeg, hε₀, hM, hg, hbound⟩
  exact tendsto_rhoNormSq_antisym_singleNeuron_sub_highPass_of_bound ρ hτ hint p C g P M ε₀
    (le_trans (Nat.add_le_add_right hpdeg 2) hdeg) hε₀ hM hg hbound (hmom (2 * P.natDegree)) w b

/-- Gaussian specialization of `tendsto_rhoNormSq_antisym_singleNeuron_sub_highPass`. -/
theorem tendsto_rhoNormSq_antisym_singleNeuron_sub_highPass_gaussEnv {n d deg : ℕ}
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg) (hdeg : deg + 2 ≤ n)
    (w : Config n d) (b : ℝ) :
    Filter.Tendsto (fun ε ↦ rhoNormSq (gaussEnv d) (fun x ↦
      antisym (singleNeuron τ w b) x - antisym (singleNeuron (highPass τhat ε) w b) x))
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_rhoNormSq_antisym_singleNeuron_sub_highPass (gaussEnv d) hfi hdeg
    (integrable_norm_pow_gaussEnv d) w b

private lemma rhoInner_fourier_pair {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] {τhat₁ τhat₂ : ℝ → ℂ} {S₁ S₂ : Set ℝ}
    (hint₁ : IntegrableOn τhat₁ S₁) (hint₂ : IntegrableOn τhat₂ S₂)
    {b₁ b₂ Cbd : ℝ} (hCbd : 0 ≤ Cbd) {ψ₁ ψ₂ : ℝ → Config n d → ℂ}
    (hψ_joint : Continuous fun q : Config n d × ℝ × ℝ ↦
      starRingEnd ℂ (ψ₁ q.2.1 q.1) * ψ₂ q.2.2 q.1)
    (hψ₁_bd : ∀ θ x, ‖ψ₁ θ x‖ ≤ Cbd) (hψ₂_bd : ∀ θ' x, ‖ψ₂ θ' x‖ ≤ Cbd)
    {f₁ f₂ : Config n d → ℂ}
    (hf₁ : ∀ x, f₁ x = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ θ in S₁, shiftedHat τhat₁ b₁ θ * ψ₁ θ x)
    (hf₂ : ∀ x, f₂ x = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ θ' in S₂, shiftedHat τhat₂ b₂ θ' * ψ₂ θ' x) :
    rhoInner ρ f₁ f₂ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ p : ℝ × ℝ in S₁ ×ˢ S₂,
      starRingEnd ℂ (shiftedHat τhat₁ b₁ p.1) * shiftedHat τhat₂ b₂ p.2 *
        ∫ x : Config n d, starRingEnd ℂ (ψ₁ p.1 x) * ψ₂ p.2 x ∂(prodMeasure ρ) := by
  let F₁ : Config n d → ℝ → ℂ := fun x θ ↦ shiftedHat τhat₁ b₁ θ * ψ₁ θ x
  let F₂ : Config n d → ℝ → ℂ := fun x θ' ↦ shiftedHat τhat₂ b₂ θ' * ψ₂ θ' x
  let G : Config n d → ℝ × ℝ → ℂ := fun x p ↦ starRingEnd ℂ (F₁ x p.1) * F₂ x p.2
  have hG_int : Integrable (Function.uncurry G)
      ((prodMeasure ρ).prod ((volume.restrict S₁).prod (volume.restrict S₂))) := by
    have hbd : Integrable (fun q : Config n d × (ℝ × ℝ) ↦
        Cbd ^ 2 * (‖τhat₁ q.2.1‖ * ‖τhat₂ q.2.2‖))
        ((prodMeasure ρ).prod ((volume.restrict S₁).prod (volume.restrict S₂))) :=
      ((integrable_const (1 : ℝ)).mul_prod
        ((hint₁.norm.mul_prod hint₂.norm).const_mul (Cbd ^ 2))).congr
        (ae_of_all _ fun _ ↦ by simp only [one_mul])
    refine hbd.mono' ((aestronglyMeasurable_shiftedHat_mul hint₁.aestronglyMeasurable
      hint₂.aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      b₁ b₂ hψ_joint.aestronglyMeasurable).congr (ae_of_all _ fun q ↦ by
        simp only [Function.uncurry, Function.comp_apply, G, F₁, F₂, map_mul]; ring))
      (ae_of_all _ fun q ↦ ?_)
    simp only [Function.uncurry, G, F₁, F₂, norm_mul, Complex.norm_conj, norm_shiftedHat]
    calc ‖τhat₁ q.2.1‖ * ‖ψ₁ q.2.1 q.1‖ * (‖τhat₂ q.2.2‖ * ‖ψ₂ q.2.2 q.1‖)
        ≤ (‖τhat₁ q.2.1‖ * Cbd) * (‖τhat₂ q.2.2‖ * Cbd) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hψ₁_bd _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hψ₂_bd _ _) (norm_nonneg _)) (by positivity) (by positivity)
      _ = Cbd ^ 2 * (‖τhat₁ q.2.1‖ * ‖τhat₂ q.2.2‖) := by ring
  rw [rhoInner_def]
  have hint_step : (fun x : Config n d ↦ starRingEnd ℂ (f₁ x) * f₂ x) =
      fun x ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ p : ℝ × ℝ, G x p ∂((volume.restrict S₁).prod (volume.restrict S₂)) := by
    ext x; rw [hf₁ x, hf₂ x, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
    have hprod_int := (integral_prod_mul (fun θ ↦ starRingEnd ℂ (F₁ x θ)) (F₂ x)
      (μ := volume.restrict S₁) (ν := volume.restrict S₂)).symm
    have hc : (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
      norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
    calc ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (∫ θ in S₁, starRingEnd ℂ (F₁ x θ)) *
          (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ θ' in S₂, F₂ x θ')
        = (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)) *
            ((∫ θ in S₁, starRingEnd ℂ (F₁ x θ)) * ∫ θ' in S₂, F₂ x θ') := by ring
      _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ p : ℝ × ℝ, G x p ∂((volume.restrict S₁).prod (volume.restrict S₂)) := by
          rw [← Complex.ofReal_inv, hc, hprod_int]
  rw [hint_step, integral_const_mul, integral_integral_swap hG_int, Measure.prod_restrict]
  congr 1; refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  calc ∫ x : Config n d, G x p ∂(prodMeasure ρ)
      = ∫ x : Config n d, (starRingEnd ℂ (shiftedHat τhat₁ b₁ p.1) * shiftedHat τhat₂ b₂ p.2) *
          (starRingEnd ℂ (ψ₁ p.1 x) * ψ₂ p.2 x) ∂(prodMeasure ρ) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by simp only [G, F₁, F₂, map_mul]; ring)
    _ = starRingEnd ℂ (shiftedHat τhat₁ b₁ p.1) * shiftedHat τhat₂ b₂ p.2 *
          ∫ x : Config n d, starRingEnd ℂ (ψ₁ p.1 x) * ψ₂ p.2 x ∂(prodMeasure ρ) :=
        integral_const_mul _ _

/-- Overlap integral formula for frequency-restricted high-pass neurons on `S₁ ×ˢ S₂`. -/
theorem rhoInner_antisym_singleNeuron_highPassOn {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τhat₁ τhat₂ : ℝ → ℂ} {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hint₁ : IntegrableOn τhat₁ S₁) (hint₂ : IntegrableOn τhat₂ S₂)
    (v w : Config n d) (b₁ b₂ : ℝ) :
    rhoInner ρ (antisym (singleNeuron (highPassOn τhat₁ S₁) v b₁))
        (antisym (singleNeuron (highPassOn τhat₂ S₂) w b₂)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ p : ℝ × ℝ in S₁ ×ˢ S₂,
          starRingEnd ℂ (shiftedHat τhat₁ b₁ p.1) * shiftedHat τhat₂ b₂ p.2 *
            overlapKernel ρ (p.1 • v) (p.2 • w) := by
  refine (rhoInner_fourier_pair ρ hint₁ hint₂ (Real.sqrt_nonneg (Nat.factorial n : ℝ))
    (ψ₁ := fun θ x ↦ antisym (expNeuron (θ • v) 0) x)
    (ψ₂ := fun θ' x ↦ antisym (expNeuron (θ' • w) 0) x)
    (by simp only [antisym_def, permAct_def, expNeuron_def, configInner_def, Pi.smul_apply,
      real_inner_smul_left]; fun_prop)
    (fun θ x ↦ norm_antisym_expNeuron_le (θ • v) 0 x)
    (fun θ' x ↦ norm_antisym_expNeuron_le (θ' • w) 0 x)
    (fun x ↦ antisym_singleNeuron_highPassOn hint₁ v b₁ x)
    (fun x ↦ antisym_singleNeuron_highPassOn hint₂ w b₂ x)).trans ?_
  congr 1; refine setIntegral_congr_fun (hS₁.prod hS₂) fun p _ ↦ ?_
  rw [← rhoInner_def, rhoInner_antisym_expNeuron_zero]

/-- Overlap integral formula for high-pass neurons `HP(ε₁)` and `HP(ε₂)`. -/
theorem rhoInner_antisym_singleNeuron_highPass {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τhat₁ τhat₂ : ℝ → ℂ} {ε₁ ε₂ : ℝ}
    (hint₁ : IntegrableOn τhat₁ {θ : ℝ | ε₁ < |θ|})
    (hint₂ : IntegrableOn τhat₂ {θ : ℝ | ε₂ < |θ|})
    (v w : Config n d) (b₁ b₂ : ℝ) :
    rhoInner ρ (antisym (singleNeuron (highPass τhat₁ ε₁) v b₁))
        (antisym (singleNeuron (highPass τhat₂ ε₂) w b₂)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ p : ℝ × ℝ in {θ : ℝ | ε₁ < |θ|} ×ˢ {θ' : ℝ | ε₂ < |θ'|},
          starRingEnd ℂ (shiftedHat τhat₁ b₁ p.1) * shiftedHat τhat₂ b₂ p.2 *
            overlapKernel ρ (p.1 • v) (p.2 • w) :=
  rhoInner_antisym_singleNeuron_highPassOn ρ
    (measurableSet_lt measurable_const continuous_abs.measurable)
    (measurableSet_lt measurable_const continuous_abs.measurable) hint₁ hint₂ v w b₁ b₂

private lemma integrableOn_shiftedHat_mul_of_bound {τhat : ℝ → ℂ} {S : Set ℝ}
    (hint : IntegrableOn τhat S) (b : ℝ) {K : ℝ × ℝ → ℂ}
    (hKc : Continuous K) (hKb : ∀ p : ℝ × ℝ, ‖K p‖ ≤ 1) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      starRingEnd ℂ (shiftedHat τhat b p.1) * shiftedHat τhat b p.2 * K p) (S ×ˢ S) := by
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  refine (hint.norm.mul_prod hint.norm).mono' ?_ (ae_of_all _ fun p ↦ ?_)
  · exact aestronglyMeasurable_shiftedHat_mul hint.aestronglyMeasurable hint.aestronglyMeasurable
      Measure.quasiMeasurePreserving_fst Measure.quasiMeasurePreserving_snd b b
      hKc.aestronglyMeasurable
  · simp only [norm_mul, Complex.norm_conj, norm_shiftedHat]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hKb p)

/-- Triangle inequality `‖𝒜(τ_{w,b}^{HP(S)})‖_ρ ≤ (2π)^(-1/2) ∫_S ‖τ̂(θ)‖ √Re(D_ρ^{(w)}(θ, θ))`. -/
theorem sqrt_rhoNormSq_antisym_highPassOn_le {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τhat : ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S) (hint : IntegrableOn τhat S)
    (w : Config n d) (b : ℝ) :
    Real.sqrt (rhoNormSq ρ (antisym (singleNeuron (highPassOn τhat S) w b))) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ θ in S, ‖τhat θ‖ * Real.sqrt (overlapLine ρ w θ θ).re := by
  have hform := rhoInner_antisym_singleNeuron_highPassOn ρ hS hS hint hint w w b b
  rw [rhoInner_self_eq_ofReal_rhoNormSq] at hform
  have hnorm_eq : rhoNormSq ρ (antisym (singleNeuron (highPassOn τhat S) w b)) =
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ p : ℝ × ℝ in S ×ˢ S,
        starRingEnd ℂ (shiftedHat τhat b p.1) * shiftedHat τhat b p.2 *
          overlapKernel ρ (p.1 • w) (p.2 • w)‖ := by
    rw [← hform, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rhoNormSq_nonneg ρ _)]
  have hK_cont := continuous_overlapKernel_smul ρ w w
  have hf_int : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ * Real.sqrt (overlapLine ρ w θ θ).re) S :=
    Integrable.mono' hint.norm (hint.norm.aestronglyMeasurable.mul ((Complex.continuous_re.comp
      (hK_cont.comp (continuous_id.prodMk continuous_id))).sqrt.measurable.aestronglyMeasurable))
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Real.sqrt_le_one.mpr (re_overlapLine_self_le_one ρ w θ)))
  have hpt : ∀ p : ℝ × ℝ, ‖starRingEnd ℂ (shiftedHat τhat b p.1) * shiftedHat τhat b p.2 *
        overlapKernel ρ (p.1 • w) (p.2 • w)‖ ≤
      (‖τhat p.1‖ * Real.sqrt (overlapLine ρ w p.1 p.1).re) *
        (‖τhat p.2‖ * Real.sqrt (overlapLine ρ w p.2 p.2).re) := fun p ↦ by
    simp only [norm_mul, Complex.norm_conj, norm_shiftedHat]
    have hcs_sqrt : ‖overlapLine ρ w p.1 p.2‖ ≤
        Real.sqrt (overlapLine ρ w p.1 p.1).re * Real.sqrt (overlapLine ρ w p.2 p.2).re := by
      rw [← Real.sqrt_mul (re_overlapLine_self_nonneg ρ w p.1)]
      exact Real.le_sqrt_of_sq_le (norm_overlapLine_sq_le ρ w p.1 p.2)
    calc ‖τhat p.1‖ * ‖τhat p.2‖ * ‖overlapKernel ρ (p.1 • w) (p.2 • w)‖
        ≤ ‖τhat p.1‖ * ‖τhat p.2‖ *
            (Real.sqrt (overlapLine ρ w p.1 p.1).re * Real.sqrt (overlapLine ρ w p.2 p.2).re) := by
          gcongr; exact hcs_sqrt
      _ = (‖τhat p.1‖ * Real.sqrt (overlapLine ρ w p.1 p.1).re) *
            (‖τhat p.2‖ * Real.sqrt (overlapLine ρ w p.2 p.2).re) := by ring
  have hint_lhs := (integrableOn_shiftedHat_mul_of_bound hint b hK_cont
    (fun p ↦ norm_overlapKernel_le_one ρ (p.1 • w) (p.2 • w))).norm
  have hint_rhs : IntegrableOn (fun p : ℝ × ℝ ↦
      (‖τhat p.1‖ * Real.sqrt (overlapLine ρ w p.1 p.1).re) *
        (‖τhat p.2‖ * Real.sqrt (overlapLine ρ w p.2 p.2).re)) (S ×ˢ S) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact hf_int.mul_prod hf_int
  have hbound : rhoNormSq ρ (antisym (singleNeuron (highPassOn τhat S) w b)) ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ θ in S, ‖τhat θ‖ * Real.sqrt (overlapLine ρ w θ θ).re) ^ 2 := by
    rw [hnorm_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))]
    calc (1 / (2 * Real.pi)) * ‖∫ p : ℝ × ℝ in S ×ˢ S,
          starRingEnd ℂ (shiftedHat τhat b p.1) * shiftedHat τhat b p.2 *
            overlapKernel ρ (p.1 • w) (p.2 • w)‖
        ≤ (1 / (2 * Real.pi)) * ∫ p : ℝ × ℝ in S ×ˢ S,
            ‖starRingEnd ℂ (shiftedHat τhat b p.1) * shiftedHat τhat b p.2 *
              overlapKernel ρ (p.1 • w) (p.2 • w)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * ∫ p : ℝ × ℝ in S ×ˢ S,
            (‖τhat p.1‖ * Real.sqrt (overlapLine ρ w p.1 p.1).re) *
              (‖τhat p.2‖ * Real.sqrt (overlapLine ρ w p.2 p.2).re) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint_lhs hint_rhs (hS.prod hS) fun p _ ↦ hpt p) (by positivity)
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ θ in S, ‖τhat θ‖ * Real.sqrt (overlapLine ρ w θ θ).re) ^ 2 := by
          rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
            integral_prod_mul (fun θ ↦ ‖τhat θ‖ * Real.sqrt (overlapLine ρ w θ θ).re)
              (fun θ ↦ ‖τhat θ‖ * Real.sqrt (overlapLine ρ w θ θ).re),
            mul_pow, inv_pow, Real.sq_sqrt (by positivity), one_div, sq]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hbound⟩

private lemma tendsto_toLp_of_rhoNormSq {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    {ι : Type*} {l : Filter ι} {f : ι → Config n d → ℂ} {g : Config n d → ℂ}
    (F : ι → Lp ℂ 2 (prodMeasure ρ))
    (hF : ∀ᶠ i in l, ∃ hi : MemLp (f i) 2 (prodMeasure ρ), F i = hi.toLp (f i))
    (hg : MemLp g 2 (prodMeasure ρ))
    (ht : Filter.Tendsto (fun i ↦ rhoNormSq ρ (fun x ↦ g x - f i x)) l (𝓝 0)) :
    Filter.Tendsto F l (𝓝 (hg.toLp g)) := by
  have hsqrt : Filter.Tendsto (fun i ↦ Real.sqrt (rhoNormSq ρ (fun x ↦ g x - f i x))) l (𝓝 0) :=
    by simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hF] with i ⟨hi, hFi⟩
  rw [hFi, norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (hg.toLp g - hi.toLp (f i))),
    ← MemLp.toLp_sub hg hi, norm_sq_toLp ρ (hg.sub hi)]; rfl

private lemma tendsto_rhoInner_of_memLp {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    {ι : Type*} {l : Filter ι} {f₁ f₂ : ι → Config n d → ℂ} {g₁ g₂ : Config n d → ℂ}
    (hf₁ : ∀ᶠ i in l, MemLp (f₁ i) 2 (prodMeasure ρ))
    (hf₂ : ∀ᶠ i in l, MemLp (f₂ i) 2 (prodMeasure ρ))
    (hg₁ : MemLp g₁ 2 (prodMeasure ρ)) (hg₂ : MemLp g₂ 2 (prodMeasure ρ))
    (ht₁ : Filter.Tendsto (fun i ↦ rhoNormSq ρ (fun x ↦ g₁ x - f₁ i x)) l (𝓝 0))
    (ht₂ : Filter.Tendsto (fun i ↦ rhoNormSq ρ (fun x ↦ g₂ x - f₂ i x)) l (𝓝 0)) :
    Filter.Tendsto (fun i ↦ rhoInner ρ (f₁ i) (f₂ i)) l (𝓝 (rhoInner ρ g₁ g₂)) := by
  classical
  let F₁ : ι → Lp ℂ 2 (prodMeasure ρ) := fun i ↦
    if h : MemLp (f₁ i) 2 (prodMeasure ρ) then h.toLp (f₁ i) else 0
  let F₂ : ι → Lp ℂ 2 (prodMeasure ρ) := fun i ↦
    if h : MemLp (f₂ i) 2 (prodMeasure ρ) then h.toLp (f₂ i) else 0
  have h1 := tendsto_toLp_of_rhoNormSq ρ F₁
    (hf₁.mono fun i hi ↦ ⟨hi, by dsimp only [F₁]; split_ifs; rfl⟩) hg₁ ht₁
  have h2 := tendsto_toLp_of_rhoNormSq ρ F₂
    (hf₂.mono fun i hi ↦ ⟨hi, by dsimp only [F₂]; split_ifs; rfl⟩) hg₂ ht₂
  have hin := Filter.Tendsto.inner (𝕜 := ℂ) h1 h2
  rw [rhoInner_toLp ρ hg₁ hg₂] at hin; refine hin.congr' ?_
  filter_upwards [hf₁, hf₂] with i h1i h2i
  dsimp only [F₁, F₂]; split_ifs; exact rhoInner_toLp ρ h1i h2i

private lemma ae_ne_zero_prod_volume :
    ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ 0 ∧ p.2 ≠ 0 :=
  ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae (by
    rw [ae_iff, show {a : ℝ | ¬a ≠ 0} = {0} from Set.ext fun x ↦ by simp]
    exact measure_singleton 0)).and
    ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae (by
      rw [ae_iff, show {a : ℝ | ¬a ≠ 0} = {0} from Set.ext fun x ↦ by simp]
      exact measure_singleton 0))

/-- Fourier overlap integral representation of `⟨𝒜(τ₁, v, b₁) | 𝒜(τ₂, w, b₂)⟩_ρ`
(`lem:Eiint`, polarized). -/
theorem rhoInner_antisym_singleNeuron {n d deg₁ deg₂ : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τ₁ τhat₁ τ₂ τhat₂ : ℝ → ℂ}
    (hfi₁ : HasFourierInversionDeg τ₁ τhat₁ deg₁) (hdeg₁ : deg₁ + 2 ≤ n)
    (hfi₂ : HasFourierInversionDeg τ₂ τhat₂ deg₂) (hdeg₂ : deg₂ + 2 ≤ n)
    (hmom : ∀ k : ℕ, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ k) ρ)
    (v w : Config n d) (b₁ b₂ : ℝ)
    (hint : Integrable (fun p : ℝ × ℝ ↦
      ‖τhat₁ p.1‖ * ‖τhat₂ p.2‖ * ‖overlapKernel ρ (p.1 • v) (p.2 • w)‖)
      (volume.prod volume)) :
    rhoInner ρ (antisym (singleNeuron τ₁ v b₁)) (antisym (singleNeuron τ₂ w b₂)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ p : ℝ × ℝ,
          starRingEnd ℂ (shiftedHat τhat₁ b₁ p.1) * shiftedHat τhat₂ b₂ p.2 *
            overlapKernel ρ (p.1 • v) (p.2 • w) := by
  rcases (hasFourierInversionDeg_def τ₁ τhat₁ deg₁).mp hfi₁ with ⟨_, hτhat₁, hint₁, _⟩
  rcases (hasFourierInversionDeg_def τ₂ τhat₂ deg₂).mp hfi₂ with ⟨_, hτhat₂, hint₂, _⟩
  have hm₁ := memLp_two_antisym ρ (memLp_singleNeuron_of_hasFourierInversion ρ
    ((hasFourierInversion_iff_exists_deg _ _).mpr ⟨deg₁, hfi₁⟩) hmom v b₁)
  have hm₂ := memLp_two_antisym ρ (memLp_singleNeuron_of_hasFourierInversion ρ
    ((hasFourierInversion_iff_exists_deg _ _).mpr ⟨deg₂, hfi₂⟩) hmom w b₂)
  have ht_lhs := tendsto_rhoInner_of_memLp ρ
    (by filter_upwards [self_mem_nhdsWithin] with ε hε
        exact memLp_two_antisym ρ (memLp_singleNeuron_highPassOn ρ (hint₁ ε hε) v b₁))
    (by filter_upwards [self_mem_nhdsWithin] with ε hε
        exact memLp_two_antisym ρ (memLp_singleNeuron_highPassOn ρ (hint₂ ε hε) w b₂))
    hm₁ hm₂
    (tendsto_rhoNormSq_antisym_singleNeuron_sub_highPass ρ hfi₁ hdeg₁ hmom v b₁)
    (tendsto_rhoNormSq_antisym_singleNeuron_sub_highPass ρ hfi₂ hdeg₂ hmom w b₂)
  let F : ℝ × ℝ → ℂ := fun p ↦
    starRingEnd ℂ (shiftedHat τhat₁ b₁ p.1) * shiftedHat τhat₂ b₂ p.2 *
      overlapKernel ρ (p.1 • v) (p.2 • w)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    aestronglyMeasurable_shiftedHat_mul hτhat₁.aestronglyMeasurable hτhat₂.aestronglyMeasurable
      Measure.quasiMeasurePreserving_fst Measure.quasiMeasurePreserving_snd b₁ b₂
      (continuous_overlapKernel_smul ρ v w).aestronglyMeasurable
  have ht_rhs : Filter.Tendsto (fun ε : ℝ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ p : ℝ × ℝ in {θ : ℝ | ε < |θ|} ×ˢ {θ' : ℝ | ε < |θ'|}, F p)
      (𝓝[>] 0) (𝓝 (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ p : ℝ × ℝ, F p)) := by
    refine tendsto_const_nhds.mul ?_
    have hset : ∀ ε : ℝ, MeasurableSet ({θ : ℝ | ε < |θ|} ×ˢ {θ' : ℝ | ε < |θ'|}) := fun ε ↦
      (measurableSet_lt measurable_const continuous_abs.measurable).prod
        (measurableSet_lt measurable_const continuous_abs.measurable)
    simp_rw [← integral_indicator (hset _)]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p ↦ ‖τhat₁ p.1‖ * ‖τhat₂ p.2‖ * ‖overlapKernel ρ (p.1 • v) (p.2 • w)‖)
      (by filter_upwards [self_mem_nhdsWithin] with ε _; exact hF_meas.indicator (hset ε))
      (by filter_upwards [self_mem_nhdsWithin] with ε _
          refine ae_of_all _ fun p ↦ (norm_indicator_le_norm_self F p).trans_eq ?_
          simp [F, norm_shiftedHat, mul_assoc])
      hint ?_
    filter_upwards [ae_ne_zero_prod_volume] with p hp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min (abs_pos.mpr hp.1) (abs_pos.mpr hp.2))] with ε hε
    exact (Set.indicator_of_mem (Set.mk_mem_prod (lt_of_lt_of_le hε.2 (min_le_left _ _))
      (lt_of_lt_of_le hε.2 (min_le_right _ _))) F).symm
  exact tendsto_nhds_unique (ht_lhs.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact rhoInner_antisym_singleNeuron_highPass ρ (hint₁ ε hε) (hint₂ ε hε) v w b₁ b₂)) ht_rhs

/-- Fourier overlap integral representation of `‖𝒜(singleNeuron τ w b)‖_ρ^2` (`lem:Eiint`). -/
theorem rhoNormSq_antisym_singleNeuron {n d deg : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg) (hdeg : deg + 2 ≤ n)
    (hmom : ∀ k : ℕ, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ k) ρ)
    (w : Config n d) (b : ℝ)
    (hint : Integrable (fun p : ℝ × ℝ ↦
      ‖τhat p.1‖ * ‖τhat p.2‖ * ‖overlapLine ρ w p.1 p.2‖) (volume.prod volume)) :
    rhoNormSq ρ (antisym (singleNeuron τ w b)) = ((1 / (2 * Real.pi) : ℂ) *
        ∫ p : ℝ × ℝ, starRingEnd ℂ (shiftedHat τhat b p.1) * shiftedHat τhat b p.2 *
          overlapLine ρ w p.1 p.2).re := by
  have h := congrArg Complex.re
    (rhoInner_antisym_singleNeuron ρ hfi hdeg hfi hdeg hmom w w b b hint)
  rw [rhoInner_self_eq_ofReal_rhoNormSq, Complex.ofReal_re] at h; simpa [overlapLine_def] using h

/-- Gaussian specialization of `rhoNormSq_antisym_singleNeuron` (`\eqref{Eiint}`). -/
theorem rhoNormSq_antisym_singleNeuron_gaussEnv {n d deg : ℕ}
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg) (hdeg : deg + 2 ≤ n)
    (w : Config n d) (b : ℝ)
    (hint : Integrable (fun p : ℝ × ℝ ↦ ‖τhat p.1‖ * ‖τhat p.2‖ *
      ‖overlapLine (gaussEnv d) w p.1 p.2‖) (volume.prod volume)) :
    rhoNormSq (gaussEnv d) (antisym (singleNeuron τ w b)) = ((1 / (2 * Real.pi) : ℂ) *
        ∫ p : ℝ × ℝ, starRingEnd ℂ (shiftedHat τhat b p.1) * shiftedHat τhat b p.2 *
          overlapLine (gaussEnv d) w p.1 p.2).re :=
  rhoNormSq_antisym_singleNeuron (gaussEnv d) hfi hdeg (integrable_norm_pow_gaussEnv d) w b hint

/-- Triangle inequality `‖𝒜(singleNeuron τ w b)‖_ρ ≤ (2π)^(-1/2) ∫ ‖τ̂(θ)‖ √Re(D_ρ^{(w)}(θ, θ))`. -/
theorem sqrt_rhoNormSq_antisym_singleNeuron_le {n d deg : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg) (hdeg : deg + 2 ≤ n)
    (hmom : ∀ k : ℕ, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ k) ρ)
    (w : Config n d) (b : ℝ)
    (hint : Integrable (fun θ : ℝ ↦ ‖τhat θ‖ * Real.sqrt (overlapLine ρ w θ θ).re)) :
    Real.sqrt (rhoNormSq ρ (antisym (singleNeuron τ w b))) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ θ : ℝ, ‖τhat θ‖ * Real.sqrt (overlapLine ρ w θ θ).re := by
  classical
  rcases (hasFourierInversionDeg_def τ τhat deg).mp hfi with ⟨_, _, hint_hp, _⟩
  have hm := memLp_two_antisym ρ (memLp_singleNeuron_of_hasFourierInversion ρ
    ((hasFourierInversion_iff_exists_deg _ _).mpr ⟨deg, hfi⟩) hmom w b)
  let F : ℝ → Lp ℂ 2 (prodMeasure ρ) := fun ε ↦
    if h : 0 < ε then
      (memLp_two_antisym ρ (memLp_singleNeuron_highPassOn ρ (hint_hp ε h) w b)).toLp _
    else 0
  have hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ hi : MemLp
      (antisym (singleNeuron (highPass τhat ε) w b)) 2 (prodMeasure ρ), F ε = hi.toLp _ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine ⟨memLp_two_antisym ρ (memLp_singleNeuron_highPassOn ρ (hint_hp ε hε) w b), ?_⟩
    dsimp only [F]; split_ifs with h0
    · rfl
    · exact absurd hε h0
  have hnorm_t := (tendsto_toLp_of_rhoNormSq ρ F hF hm
    (tendsto_rhoNormSq_antisym_singleNeuron_sub_highPass ρ hfi hdeg hmom w b)).norm
  rw [← Real.sqrt_sq (norm_nonneg (hm.toLp _)), norm_sq_toLp ρ hm] at hnorm_t
  have ht_lhs : Filter.Tendsto
      (fun ε ↦ Real.sqrt (rhoNormSq ρ (antisym (singleNeuron (highPass τhat ε) w b))))
      (𝓝[>] 0) (𝓝 (Real.sqrt (rhoNormSq ρ (antisym (singleNeuron τ w b))))) := by
    refine hnorm_t.congr' ?_
    filter_upwards [hF] with ε ⟨hε, hFε⟩
    rw [hFε, ← Real.sqrt_sq (norm_nonneg (hε.toLp _)), norm_sq_toLp ρ hε]
  refine le_of_tendsto ht_lhs ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine (sqrt_rhoNormSq_antisym_highPassOn_le ρ
    (measurableSet_lt measurable_const continuous_abs.measurable) (hint_hp ε hε) w b).trans
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral hint (ae_of_all _ fun _ ↦
      mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))) (by positivity))

end FourierRep

/-! ### 2. Weight Separation, Convolution Approximation, and High-Pass Norm -/
section ConvolutionApprox

/-- Separation inequality `δ_w ≤ ‖w_i - θ' w_{π(i)}‖` (`lem:delta`) for any `π ≠ 1` and `θ' : ℝ`. -/
theorem exists_weightSep_le_norm_sub_smul {n d : ℕ} (hn : 2 ≤ n)
    (w : Config n d) (θ' : ℝ) {π : Equiv.Perm (Fin n)} (hπ : π ≠ 1) :
    ∃ i : Fin n, weightSep w ≤ ‖w i - θ' • w (π i)‖ := by
  by_cases hw0 : weightSep w ≤ 0
  · refine ⟨⟨0, by omega⟩, le_trans hw0 (norm_nonneg _)⟩
  push Not at hw0
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, π i₀ ≠ i₀ := by
    by_contra h; push Not at h; exact hπ (Equiv.ext h)
  by_cases hi₀_ge : weightSep w ≤ ‖w i₀ - θ' • w (π i₀)‖
  · exact ⟨i₀, hi₀_ge⟩
  push Not at hi₀_ge
  let s : ℝ := if 0 ≤ θ' then 1 else -1
  have hs_abs : |θ' - s| = |(|θ'| - 1)| := by
    dsimp only [s]; split_ifs with hθ
    · simp [abs_of_nonneg hθ]
    · push Not at hθ; rw [abs_of_neg hθ, ← abs_neg]; congr 1; ring
  have h2_s : 2 * weightSep w ≤ ‖w i₀ - s • w (π i₀)‖ := by
    dsimp only [s]; split_ifs with hθ
    · simpa using two_mul_weightSep_le_norm_sub w hi₀.symm
    · simpa [sub_neg_eq_add] using two_mul_weightSep_le_norm_add w hi₀.symm
  let R : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ ‖w j‖)
  obtain ⟨j, _, hjR⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun k : Fin n ↦ ‖w k‖)
  have hR_eq : ‖w j‖ = R := hjR.symm
  have hle_R : ∀ k : Fin n, ‖w k‖ ≤ R := fun k ↦
    Finset.le_sup' (fun k : Fin n ↦ ‖w k‖) (Finset.mem_univ k)
  have htri : 2 * weightSep w ≤ ‖w i₀ - θ' • w (π i₀)‖ + |θ' - s| * ‖w (π i₀)‖ := by
    refine h2_s.trans ?_
    rw [show w i₀ - s • w (π i₀) = (w i₀ - θ' • w (π i₀)) + (θ' - s) • w (π i₀) by
      rw [sub_smul]; abel]
    exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
  have hR_gap : weightSep w < |(|θ'| - 1)| * R := by
    rw [← hs_abs]; have := mul_le_mul_of_nonneg_left (hle_R (π i₀)) (abs_nonneg (θ' - s)); linarith
  by_cases hge1 : 1 ≤ |θ'|
  · have hgap1 : weightSep w < (|θ'| - 1) * R := by
      rwa [abs_of_nonneg (sub_nonneg.mpr hge1)] at hR_gap
    refine ⟨π⁻¹ j, ?_⟩; rw [show π (π⁻¹ j) = j from π.apply_symm_apply j]
    have hnorm_rev : |θ'| * R - ‖w (π⁻¹ j)‖ ≤ ‖w (π⁻¹ j) - θ' • w j‖ := by
      calc |θ'| * R - ‖w (π⁻¹ j)‖ = ‖θ' • w j‖ - ‖w (π⁻¹ j)‖ := by
            rw [norm_smul, Real.norm_eq_abs, hR_eq]
        _ ≤ ‖θ' • w j - w (π⁻¹ j)‖ := norm_sub_norm_le _ _
        _ = ‖w (π⁻¹ j) - θ' • w j‖ := norm_sub_rev _ _
    have hw_le := hle_R (π⁻¹ j); linarith
  · push Not at hge1
    have hgap2 : weightSep w < (1 - |θ'|) * R := by
      rwa [abs_of_neg (sub_neg.mpr hge1), neg_sub] at hR_gap
    refine ⟨j, ?_⟩
    have hnorm_rev : R - ‖θ' • w (π j)‖ ≤ ‖w j - θ' • w (π j)‖ := by
      rw [← hR_eq]; exact norm_sub_norm_le _ _
    rw [norm_smul, Real.norm_eq_abs] at hnorm_rev
    have hw_le := mul_le_mul_of_nonneg_left (hle_R (π j)) (abs_nonneg θ'); linarith

private lemma multiFourier_neg {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (v : Config n d) : multiFourier ρ (-v) = starRingEnd ℂ (multiFourier ρ v) := by
  rw [multiFourier_def, multiFourier_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [← Complex.exp_conj]; simp [map_mul, configInner_neg_left]

private lemma norm_overlapLine_sub_multiFourier_of_le {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (hn : 2 ≤ n) (w : Config n d) {θ θ' : ℝ} (hθ : |θ'| ≤ |θ|) :
    ‖overlapLine ρ w θ θ' - multiFourier ρ ((θ - θ') • w)‖ ≤
      (Nat.factorial n : ℝ) * tailSup ρ (weightSep w * |θ|) := by
  have hdet : overlapLine ρ w θ θ' =
      ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℂ) *
        ∏ i : Fin n, singleFourier ρ (θ • w i - θ' • w (π i)) := by
    rw [overlapLine_def, overlapKernel_def, ← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    simp only [Matrix.transpose_apply, overlapMatrix_apply]; rfl
  have hone : (∏ i : Fin n, singleFourier ρ (θ • w i - θ' • w ((1 : Equiv.Perm (Fin n)) i))) =
      multiFourier ρ ((θ - θ') • w) := by
    rw [multiFourier_eq_prod_singleFourier]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [sub_smul]
  have hdiff : overlapLine ρ w θ θ' - multiFourier ρ ((θ - θ') • w) =
      ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ i : Fin n, singleFourier ρ (θ • w i - θ' • w (π i)) := by
    rw [hdet, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n))),
      Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, hone, add_sub_cancel_left]
  rw [hdiff]; refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      ‖((Equiv.Perm.sign π : ℤ) : ℂ) *
        ∏ i : Fin n, singleFourier ρ (θ • w i - θ' • w (π i))‖ ≤
        tailSup ρ (weightSep w * |θ|) := fun π hπ ↦ by
    have hsign : ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [norm_mul, hsign, one_mul, norm_prod]
    have hprod_le_single : ∀ i₀ : Fin n,
        (∏ i : Fin n, ‖singleFourier ρ (θ • w i - θ' • w (π i))‖) ≤
          ‖singleFourier ρ (θ • w i₀ - θ' • w (π i₀))‖ := fun i₀ ↦ by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i ↦ ‖singleFourier ρ (θ • w i - θ' • w (π i))‖) (Finset.mem_univ i₀)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ norm_singleFourier_le_one ρ _)
    by_cases hθ0 : θ = 0
    · subst hθ0; rw [abs_zero, mul_zero]
      exact (hprod_le_single ⟨0, by omega⟩).trans (norm_singleFourier_le_tailSup ρ (norm_nonneg _))
    · obtain ⟨i₀, hi₀⟩ := exists_weightSep_le_norm_sub_smul hn w (θ' / θ) (Finset.mem_erase.mp hπ).1
      refine (hprod_le_single i₀).trans (norm_singleFourier_le_tailSup ρ ?_)
      have hscale := mul_le_mul_of_nonneg_left hi₀ (abs_nonneg θ)
      have heq : θ • w i₀ - θ' • w (π i₀) = θ • (w i₀ - (θ' / θ) • w (π i₀)) := by
        rw [smul_sub, smul_smul, mul_div_cancel₀ _ hθ0]
      rwa [heq, norm_smul, Real.norm_eq_abs, mul_comm (weightSep w) |θ|]
  have hcard : ((Finset.univ.erase (1 : Equiv.Perm (Fin n))).card : ℝ) ≤ Nat.factorial n := by
    exact_mod_cast le_trans Finset.card_erase_le (by simp [Fintype.card_perm, Fintype.card_fin])
  calc ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        ‖((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ i : Fin n, singleFourier ρ (θ • w i - θ' • w (π i))‖
      ≤ ∑ _π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), tailSup ρ (weightSep w * |θ|) :=
        Finset.sum_le_sum hterm
    _ ≤ (Nat.factorial n : ℝ) * tailSup ρ (weightSep w * |θ|) := by
        simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard (tailSup_nonneg ρ _)

/-- Convolution approximation bound
`‖D_ρ^{(w)}(θ, θ') - ℱ_{nd}(ρ_n)((θ - θ')w)‖ ≤ n! ε_ρ(δ_w max(|θ|,|θ'|))`
(`lem:almost_fourier_X`). -/
theorem norm_overlapLine_sub_multiFourier_le {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (hn : 2 ≤ n) (w : Config n d) (θ θ' : ℝ) :
    ‖overlapLine ρ w θ θ' - multiFourier ρ ((θ - θ') • w)‖ ≤
      (Nat.factorial n : ℝ) * tailSup ρ (weightSep w * max |θ| |θ'|) := by
  by_cases hθ : |θ'| ≤ |θ|
  · rw [max_eq_left hθ]; exact norm_overlapLine_sub_multiFourier_of_le ρ hn w hθ
  · push Not at hθ; rw [max_eq_right hθ.le]
    have hconj : ‖overlapLine ρ w θ θ' - multiFourier ρ ((θ - θ') • w)‖ =
        ‖overlapLine ρ w θ' θ - multiFourier ρ ((θ' - θ) • w)‖ := by
      rw [← Complex.norm_conj, map_sub, overlapLine_conj_symm, ← multiFourier_neg, ← neg_smul,
        neg_sub]
    rw [hconj]; exact norm_overlapLine_sub_multiFourier_of_le ρ hn w hθ.le

/-- Double-integral formula for the un-antisymmetrized high-pass squared norm `‖h_w‖_ρ^2`. -/
theorem rhoNormSq_singleNeuron_highPass_eq_double_integral {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (τhat : ℝ → ℂ) (w : Config n d) (b T : ℝ)
    (hint : IntegrableOn τhat {θ : ℝ | T < |θ|}) :
    rhoNormSq ρ (singleNeuron (highPass τhat T) w b) =
      ((1 / (2 * Real.pi) : ℂ) *
        ∫ p : ℝ × ℝ in {θ : ℝ | T < |θ|} ×ˢ {θ' : ℝ | T < |θ'|},
          starRingEnd ℂ (shiftedHat τhat b p.1) * shiftedHat τhat b p.2 *
            multiFourier ρ ((p.1 - p.2) • w)).re := by
  let S : Set ℝ := {θ : ℝ | T < |θ|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hinner := rhoInner_fourier_pair ρ hint hint zero_le_one
    (ψ₁ := fun θ x ↦ expNeuron (θ • w) 0 x) (ψ₂ := fun θ' x ↦ expNeuron (θ' • w) 0 x)
    (by simp only [expNeuron_def, configInner_def, Pi.smul_apply, real_inner_smul_left,
      add_zero]; fun_prop)
    (fun θ x ↦ (norm_expNeuron (θ • w) 0 x).le) (fun θ' x ↦ (norm_expNeuron (θ' • w) 0 x).le)
    (fun x ↦ singleNeuron_highPass τhat T w b x) (fun x ↦ singleNeuron_highPass τhat T w b x)
  have hre := congrArg Complex.re hinner
  rw [rhoInner_self_eq_ofReal_rhoNormSq, Complex.ofReal_re] at hre
  rw [hre]; congr 1
  rw [show ((1 / (2 * Real.pi) : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℂ) by push_cast; rfl]
  congr 1; refine setIntegral_congr_fun (hS.prod hS) fun p _ ↦ ?_
  congr 1; rw [multiFourier_def]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [expNeuron_def]; rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add,
    configInner_smul_left, Complex.ofReal_sub, Complex.ofReal_mul]
  congr 1; push_cast; ring

private lemma lintegral_comp_abs_eq_two_mul_Ioi (g : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, g |x| = 2 * ∫⁻ x in Set.Ioi (0 : ℝ), g x := by
  rw [← setLIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl)]
  have h1 : ∫⁻ x in Set.Iic (0 : ℝ), g |x| = ∫⁻ x in Set.Ioi (0 : ℝ), g x := by
    rw [← lintegral_indicator measurableSet_Iic,
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
        (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
        (f := (Set.Iic (0 : ℝ)).indicator (fun x ↦ g |x|))).symm]
    have hind : ∫⁻ x : ℝ, (Set.Iic (0 : ℝ)).indicator (fun x ↦ g |x|) (-x) =
        ∫⁻ x : ℝ, (Set.Ici (0 : ℝ)).indicator g x := lintegral_congr fun x ↦ by
      by_cases hx : 0 ≤ x
      · simp [Set.mem_Iic.mpr (neg_nonpos.mpr hx), Set.mem_Ici.mpr hx, abs_neg, abs_of_nonneg hx]
      · push Not at hx; simp [show ¬ (-x ≤ 0) by linarith, hx.not_ge]
    rw [hind, lintegral_indicator measurableSet_Ici, Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have h2 : ∫⁻ x in Set.Ioi (0 : ℝ), g |x| = ∫⁻ x in Set.Ioi (0 : ℝ), g x :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [abs_of_pos (Set.mem_Ioi.mp hx)]
  rw [h1, h2, two_mul]

private lemma lintegral_tailSup_max_le {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    ∫⁻ p : ℝ × ℝ in {θ : ℝ | T < |θ|} ×ˢ {θ' : ℝ | T < |θ'|},
        ENNReal.ofReal (tailSup ρ (δ * max |p.1| |p.2|)) ≤
      8 * ENNReal.ofReal (δ⁻¹ ^ 2) *
        ∫⁻ t in Set.Ioi (δ * T), ENNReal.ofReal (tailSup ρ t * t) := by
  have htail_m : Measurable (fun t : ℝ ↦ tailSup ρ t) :=
    Antitone.measurable fun _ _ h ↦ tailSup_anti ρ h
  let f : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (tailSup ρ (δ * max p.1 p.2))
  have hf_m : Measurable f :=
    (htail_m.comp (measurable_const.mul (measurable_fst.max measurable_snd))).ennreal_ofReal
  let S : Set ℝ := {θ : ℝ | T < |θ|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hIoi : ∀ h : ℝ → ℝ≥0∞, ∫⁻ x in S, h |x| = 2 * ∫⁻ x in Set.Ioi T, h x := fun h ↦ by
    rw [← lintegral_indicator hS, show (fun x : ℝ ↦ S.indicator (fun y ↦ h |y|) x) =
      fun x ↦ (Set.Ioi T).indicator h |x| from
        funext fun x ↦ by by_cases hx : T < |x| <;> simp [S, hx],
      lintegral_comp_abs_eq_two_mul_Ioi _]
    congr 1; rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : 0 < x <;> by_cases hTx : T < x <;> simp [hx, hTx]; linarith
  have h1 : ∫⁻ p : ℝ × ℝ in S ×ˢ S, ENNReal.ofReal (tailSup ρ (δ * max |p.1| |p.2|)) =
      4 * ∫⁻ p : ℝ × ℝ in Set.Ioi T ×ˢ Set.Ioi T, f p := by
    have hfab : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (tailSup ρ (δ * max |p.1| |p.2|))) =
        fun p ↦ f (|p.1|, |p.2|) := rfl
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, ← Measure.prod_restrict, hfab,
      lintegral_prod (fun p : ℝ × ℝ ↦ f (|p.1|, |p.2|))
        (hf_m.comp (continuous_abs.measurable.prodMap continuous_abs.measurable)).aemeasurable,
      lintegral_prod f hf_m.aemeasurable]
    simp_rw [fun x : ℝ ↦ hIoi (fun u ↦ f (|x|, u))]
    rw [lintegral_const_mul' (2 : ℝ≥0∞) _ (by simp),
      hIoi (fun u ↦ ∫⁻ y in Set.Ioi T, f (u, y)), ← mul_assoc]
    norm_num
  let g₁ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.2 ≤ p.1 then f (p.1, p.1) else 0
  let g₂ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.1 ≤ p.2 then f (p.2, p.2) else 0
  have hg₁_m : Measurable g₁ := Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    (hf_m.comp (measurable_fst.prodMk measurable_fst)) measurable_const
  have hg₂_m : Measurable g₂ := Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    (hf_m.comp (measurable_snd.prodMk measurable_snd)) measurable_const
  have hpiece : ∀ (u : ℝ × ℝ → ℝ≥0∞), u = g₁ ∨ u = g₂ →
      ∫⁻ p : ℝ × ℝ in Set.Ioi T ×ˢ Set.Ioi T, u p ≤
        ∫⁻ x in Set.Ioi T, ENNReal.ofReal (tailSup ρ (δ * x) * x) := fun u hu ↦ by
    have hsym : ∫⁻ p : ℝ × ℝ in Set.Ioi T ×ˢ Set.Ioi T, u p =
        ∫⁻ x in Set.Ioi T, ∫⁻ y in Set.Ioi T, if y ≤ x then f (x, x) else 0 := by
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      rcases hu with rfl | rfl
      · exact lintegral_prod g₁ hg₁_m.aemeasurable
      · exact lintegral_prod_symm g₂ hg₂_m.aemeasurable
    rw [hsym]; refine setLIntegral_mono' measurableSet_Ioi fun x _ ↦ ?_
    have hinner : ∫⁻ y in Set.Ioi T, (if y ≤ x then f (x, x) else 0) =
        f (x, x) * volume (Set.Ioc T x) := by
      rw [show (fun y : ℝ ↦ if y ≤ x then f (x, x) else 0) =
        (Set.Iic x).indicator (fun _ ↦ f (x, x)) from by ext y; simp [Set.indicator],
        setLIntegral_indicator measurableSet_Iic, Set.inter_comm,
        show Set.Ioi T ∩ Set.Iic x = Set.Ioc T x from rfl, setLIntegral_const]
    rw [hinner, show f (x, x) = ENNReal.ofReal (tailSup ρ (δ * x)) by simp [f]]
    have hvol : volume (Set.Ioc T x) ≤ ENNReal.ofReal x := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_le_ofReal (by linarith)
    calc ENNReal.ofReal (tailSup ρ (δ * x)) * volume (Set.Ioc T x)
        ≤ ENNReal.ofReal (tailSup ρ (δ * x)) * ENNReal.ofReal x := by gcongr
      _ = ENNReal.ofReal (tailSup ρ (δ * x) * x) := (ENNReal.ofReal_mul (tailSup_nonneg ρ _)).symm
  have h2 : ∫⁻ p : ℝ × ℝ in Set.Ioi T ×ˢ Set.Ioi T, f p ≤
      2 * ∫⁻ x in Set.Ioi T, ENNReal.ofReal (tailSup ρ (δ * x) * x) :=
    ((lintegral_mono fun p ↦ by rcases le_total p.2 p.1 with h | h <;> simp [f, g₁, g₂, h]).trans_eq
      (lintegral_add_left hg₁_m _)).trans
      ((add_le_add (hpiece g₁ (Or.inl rfl)) (hpiece g₂ (Or.inr rfl))).trans_eq (two_mul _).symm)
  have h3 : ∫⁻ x in Set.Ioi T, ENNReal.ofReal (tailSup ρ (δ * x) * x) =
      ENNReal.ofReal (δ⁻¹ ^ 2) * ∫⁻ t in Set.Ioi (δ * T), ENNReal.ofReal (tailSup ρ t * t) := by
    let k : ℝ → ℝ≥0∞ := fun t ↦
      (Set.Ioi (δ * T)).indicator (fun u ↦ ENNReal.ofReal (tailSup ρ u * (δ⁻¹ * u))) t
    have heq : ∫⁻ x in Set.Ioi T, ENNReal.ofReal (tailSup ρ (δ * x) * x) = ∫⁻ x : ℝ, k (δ * x) := by
      rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun x ↦ ?_
      by_cases hx : T < x
      · have hdx : δ * T < δ * x := mul_lt_mul_of_pos_left hx hδ
        simp only [k, Set.mem_Ioi, hx, Set.indicator_of_mem, hdx]
        congr 1; rw [← mul_assoc δ⁻¹ δ x, inv_mul_cancel₀ hδ.ne', one_mul]
      · simp [k, hx, show ¬ (δ * T < δ * x) from fun h ↦ hx (lt_of_mul_lt_mul_left h hδ.le)]
    have hm_smul : Measure.map (fun x : ℝ ↦ δ * x) volume = ENNReal.ofReal δ⁻¹ • volume := by
      simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hδ)] using
        Measure.map_addHaar_smul (volume : Measure ℝ) hδ.ne'
    have hk_m : Measurable k := Measurable.indicator
      ((htail_m.mul (measurable_const.mul measurable_id)).ennreal_ofReal) measurableSet_Ioi
    have hmap : ∫⁻ x : ℝ, k (δ * x) =
        ENNReal.ofReal δ⁻¹ * ∫⁻ t in Set.Ioi (δ * T), ENNReal.ofReal (tailSup ρ t * (δ⁻¹ * t)) := by
      rw [← lintegral_map hk_m (measurable_const_mul δ), hm_smul, lintegral_smul_measure]
      simp [k, lintegral_indicator measurableSet_Ioi]
    have hpull : ∫⁻ t in Set.Ioi (δ * T), ENNReal.ofReal (tailSup ρ t * (δ⁻¹ * t)) =
        ENNReal.ofReal δ⁻¹ * ∫⁻ t in Set.Ioi (δ * T), ENNReal.ofReal (tailSup ρ t * t) :=
      (setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]; congr 1; ring).trans
        (lintegral_const_mul _ ((htail_m.mul measurable_id).ennreal_ofReal))
    rw [heq, hmap, hpull, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le), sq]
  calc ∫⁻ p in S ×ˢ S, ENNReal.ofReal (tailSup ρ (δ * max |p.1| |p.2|))
      = 4 * ∫⁻ p in Set.Ioi T ×ˢ Set.Ioi T, f p := h1
    _ ≤ 4 * (2 * ∫⁻ x in Set.Ioi T, ENNReal.ofReal (tailSup ρ (δ * x) * x)) := by gcongr
    _ = 8 * ENNReal.ofReal (δ⁻¹ ^ 2) *
          ∫⁻ t in Set.Ioi (δ * T), ENNReal.ofReal (tailSup ρ t * t) := by rw [h3]; ring

/-- High-pass antisymmetrization error bound `|‖𝒜 h_w‖_ρ^2 - ‖h_w‖_ρ^2|`
(`lem:highpass_A_or_not`). -/
theorem abs_rhoNormSq_antisym_highPass_sub_le {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] (hn : 2 ≤ n)
    (τhat : ℝ → ℂ) (w : Config n d) (b T M : ℝ) (hw : 0 < weightSep w) (hT : 0 < T)
    (hint : IntegrableOn τhat {θ : ℝ | T < |θ|}) (hbd : ∀ θ : ℝ, T < |θ| → ‖τhat θ‖ ≤ M)
    (htail : IntegrableOn (fun t : ℝ ↦ tailSup ρ t * t) (Set.Ioi (weightSep w * T))) :
    |rhoNormSq ρ (antisym (singleNeuron (highPass τhat T) w b)) -
      rhoNormSq ρ (singleNeuron (highPass τhat T) w b)| ≤
        (4 / Real.pi) * M ^ 2 * (Nat.factorial n : ℝ) * (weightSep w)⁻¹ ^ 2 *
          ∫ t in Set.Ioi (weightSep w * T), tailSup ρ t * t := by
  let S : Set ℝ := {θ : ℝ | T < |θ|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hM : 0 ≤ M :=
    le_trans (norm_nonneg _) (hbd (T + 1) (by rw [abs_of_pos (by linarith)]; linarith))
  have h1 := congrArg Complex.re (rhoInner_antisym_singleNeuron_highPass ρ hint hint w w b b)
  rw [rhoInner_self_eq_ofReal_rhoNormSq, Complex.ofReal_re] at h1
  have h2 := rhoNormSq_singleNeuron_highPass_eq_double_integral ρ τhat w b T hint
  have hmF_cont : Continuous (fun p : ℝ × ℝ ↦ multiFourier ρ ((p.1 - p.2) • w)) := by
    simp only [multiFourier_def]
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun _ ↦ ?_) (fun _ ↦ ae_of_all _ fun x ↦ by
        rw [show -Complex.I * (configInner ((_ - _) • w) x : ℂ) =
          (-configInner ((_ - _) • w) x : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
      (integrable_const 1) (ae_of_all _ fun x ↦ ?_) <;>
      · simp only [configInner_def, Pi.smul_apply, real_inner_smul_left]
        first | exact (by fun_prop : Continuous _).aestronglyMeasurable | fun_prop
  let F₁ : ℝ × ℝ → ℂ := fun p ↦
    starRingEnd ℂ (shiftedHat τhat b p.1) * shiftedHat τhat b p.2 * overlapLine ρ w p.1 p.2
  let F₂ : ℝ × ℝ → ℂ := fun p ↦
    starRingEnd ℂ (shiftedHat τhat b p.1) * shiftedHat τhat b p.2 *
      multiFourier ρ ((p.1 - p.2) • w)
  have hF₁_int : IntegrableOn F₁ (S ×ˢ S) := integrableOn_shiftedHat_mul_of_bound hint b
    (continuous_overlapKernel_smul ρ w w) (fun p ↦ norm_overlapLine_le_one ρ w p.1 p.2)
  have hF₂_int : IntegrableOn F₂ (S ×ˢ S) :=
    integrableOn_shiftedHat_mul_of_bound hint b hmF_cont (fun p ↦ norm_multiFourier_le_one ρ _)
  have htail_m : Measurable (fun t : ℝ ↦ tailSup ρ t) :=
    Antitone.measurable fun _ _ h ↦ tailSup_anti ρ h
  have hmax_m : Measurable (fun p : ℝ × ℝ ↦ tailSup ρ (weightSep w * max |p.1| |p.2|)) :=
    htail_m.comp (measurable_const.mul
      ((continuous_abs.comp continuous_fst).max (continuous_abs.comp continuous_snd)).measurable)
  have hlint := lintegral_tailSup_max_le ρ hw hT
  have htail_lint_lt : ∫⁻ t in Set.Ioi (weightSep w * T), ENNReal.ofReal (tailSup ρ t * t) < ⊤ := by
    have hnn : ∀ᵐ t ∂(volume.restrict (Set.Ioi (weightSep w * T))), 0 ≤ tailSup ρ t * t :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (tailSup_nonneg ρ t) (le_of_lt (lt_trans (mul_pos hw hT) ht))
    refine lt_of_le_of_lt (lintegral_mono_ae (hnn.mono fun t ht ↦ ?_)) htail.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ht]
  have hmax_int : IntegrableOn (fun p : ℝ × ℝ ↦ tailSup ρ (weightSep w * max |p.1| |p.2|))
      (S ×ˢ S) := ⟨hmax_m.aestronglyMeasurable, by
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (tailSup_nonneg ρ _)] using lt_of_le_of_lt hlint
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) htail_lint_lt)⟩
  have hmax_le : ∫ p : ℝ × ℝ in S ×ˢ S, tailSup ρ (weightSep w * max |p.1| |p.2|) ≤
      8 * (weightSep w)⁻¹ ^ 2 * ∫ t in Set.Ioi (weightSep w * T), tailSup ρ t * t := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ tailSup_nonneg ρ _)
      hmax_m.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (tailSup_nonneg ρ t) (le_of_lt (lt_trans (mul_pos hw hT) ht)))
      (htail_m.mul measurable_id).aestronglyMeasurable]
    calc (∫⁻ p in S ×ˢ S, ENNReal.ofReal (tailSup ρ (weightSep w * max |p.1| |p.2|))).toReal
        ≤ (8 * ENNReal.ofReal ((weightSep w)⁻¹ ^ 2) *
            ∫⁻ t in Set.Ioi (weightSep w * T), ENNReal.ofReal (tailSup ρ t * t)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) htail_lint_lt.ne) hlint
      _ = 8 * (weightSep w)⁻¹ ^ 2 *
            (∫⁻ t in Set.Ioi (weightSep w * T), ENNReal.ofReal (tailSup ρ t * t)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]; norm_num
  have hdiff_sub : rhoNormSq ρ (antisym (singleNeuron (highPass τhat T) w b)) -
      rhoNormSq ρ (singleNeuron (highPass τhat T) w b) =
      ((1 / (2 * Real.pi) : ℂ) * ∫ p : ℝ × ℝ in S ×ˢ S, (F₁ p - F₂ p)).re := by
    have hc : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℂ) := by push_cast; rfl
    rw [h1, h2, hc]
    change ((1 / (2 * Real.pi) : ℂ) * ∫ p in S ×ˢ S, F₁ p).re -
      ((1 / (2 * Real.pi) : ℂ) * ∫ p in S ×ˢ S, F₂ p).re = _
    rw [← Complex.sub_re, ← mul_sub, ← integral_sub hF₁_int hF₂_int]
  rw [hdiff_sub]
  calc |((1 / (2 * Real.pi) : ℂ) * ∫ p : ℝ × ℝ in S ×ˢ S, (F₁ p - F₂ p)).re|
      ≤ ‖((1 / (2 * Real.pi) : ℂ) * ∫ p : ℝ × ℝ in S ×ˢ S, (F₁ p - F₂ p))‖ :=
        Complex.abs_re_le_norm _
    _ = (1 / (2 * Real.pi)) * ‖∫ p : ℝ × ℝ in S ×ˢ S, (F₁ p - F₂ p)‖ := by
        rw [norm_mul, show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by
          push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ (1 / (2 * Real.pi)) * ∫ p : ℝ × ℝ in S ×ˢ S, ‖F₁ p - F₂ p‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * ∫ p : ℝ × ℝ in S ×ˢ S,
          M ^ 2 * (Nat.factorial n : ℝ) * tailSup ρ (weightSep w * max |p.1| |p.2|) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hF₁_int.sub hF₂_int).norm
          (hmax_int.const_mul _) (hS.prod hS) fun p hp ↦ ?_) (by positivity)
        rw [show F₁ p - F₂ p = starRingEnd ℂ (shiftedHat τhat b p.1) * shiftedHat τhat b p.2 *
            (overlapLine ρ w p.1 p.2 - multiFourier ρ ((p.1 - p.2) • w)) from by
          simp only [F₁, F₂]; ring, norm_mul, norm_mul, Complex.norm_conj,
          norm_shiftedHat, norm_shiftedHat]
        calc ‖τhat p.1‖ * ‖τhat p.2‖ *
              ‖overlapLine ρ w p.1 p.2 - multiFourier ρ ((p.1 - p.2) • w)‖
            ≤ (M * M) * ((Nat.factorial n : ℝ) * tailSup ρ (weightSep w * max |p.1| |p.2|)) :=
              mul_le_mul (mul_le_mul (hbd p.1 hp.1) (hbd p.2 hp.2) (norm_nonneg _) hM)
                (norm_overlapLine_sub_multiFourier_le ρ hn w p.1 p.2)
                (norm_nonneg _) (by positivity)
          _ = M ^ 2 * (Nat.factorial n : ℝ) * tailSup ρ (weightSep w * max |p.1| |p.2|) := by ring
    _ = (1 / (2 * Real.pi)) * (M ^ 2 * (Nat.factorial n : ℝ) *
          ∫ p : ℝ × ℝ in S ×ˢ S, tailSup ρ (weightSep w * max |p.1| |p.2|)) := by
        rw [integral_const_mul]
    _ ≤ (1 / (2 * Real.pi)) * (M ^ 2 * (Nat.factorial n : ℝ) *
          (8 * (weightSep w)⁻¹ ^ 2 * ∫ t in Set.Ioi (weightSep w * T), tailSup ρ t * t)) := by
        gcongr
    _ = (4 / Real.pi) * M ^ 2 * (Nat.factorial n : ℝ) * (weightSep w)⁻¹ ^ 2 *
          ∫ t in Set.Ioi (weightSep w * T), tailSup ρ t * t := by ring

end ConvolutionApprox

/-! ### 3. Adjugate Bound and Derivative of the Gaussian Overlap Line -/
section GradBound

open scoped Matrix.Norms.Operator

/-- Explicit cofactor formula for entries of the adjugate of `overlapMatrix ρ v w`. -/
theorem adjugate_overlapMatrix_apply {m d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (v w : Config (m + 1) d) (i j : Fin (m + 1)) :
    (overlapMatrix ρ v w).adjugate j i =
      (-1 : ℂ) ^ (i + j : ℕ) * overlapKernel ρ (v ∘ i.succAbove) (w ∘ j.succAbove) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, overlapKernel_def,
    show (overlapMatrix ρ v w).submatrix i.succAbove j.succAbove =
      overlapMatrix ρ (v ∘ i.succAbove) (w ∘ j.succAbove) from by ext; rfl]

/-- Cofactor derivative bound `‖adj(B^{(v,w)})_{j,i}‖ ≤ 1` (`lem:gradbound`). -/
theorem norm_adjugate_overlapMatrix_le_one {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (v w : Config n d) (j i : Fin n) : ‖(overlapMatrix ρ v w).adjugate j i‖ ≤ 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
      rw [adjugate_overlapMatrix_apply, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact norm_overlapKernel_le_one ρ _ _

private lemma mul_exp_neg_sq_div_two_le (r : ℝ) :
    r * Real.exp (-(r ^ 2) / 2) ≤ (Real.sqrt (Real.exp 1))⁻¹ := by
  by_cases hr : r ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hr (Real.exp_pos _).le).trans (by positivity)
  push Not at hr
  have hexp : r ^ 2 ≤ Real.exp (r ^ 2 - 1) := by linarith [Real.add_one_le_exp (r ^ 2 - 1)]
  have hsq : (r * Real.exp (-(r ^ 2) / 2)) ^ 2 ≤ ((Real.sqrt (Real.exp 1))⁻¹) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, inv_pow, Real.sq_sqrt (Real.exp_pos 1).le,
      show (2 : ℕ) * (-(r ^ 2) / 2) = -(r ^ 2) by push_cast; ring,
      Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc r ^ 2 ≤ Real.exp (r ^ 2 - 1) := hexp
      _ = (Real.exp 1)⁻¹ * Real.exp (r ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, mul_comm]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma norm_smul_sub_smul_sq {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    ((‖a • u - b • v‖ : ℂ) ^ 2) =
      ((a ^ 2 * ‖u‖ ^ 2 - 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
  have hn := norm_sub_sq_real (a • u) (b • v)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right] at hn
  rw [← Complex.ofReal_pow, hn]; congr 1; ring

private lemma hasDerivAt_overlapLine_gaussEnv_left {n d : ℕ} (w : Config n d) (θ θ' : ℝ) :
    HasDerivAt (fun t ↦ overlapLine (gaussEnv d) w t θ')
      (((overlapMatrix (gaussEnv d) (θ • w) (θ' • w)).adjugate *
        Matrix.of fun i j : Fin n ↦
          (-⟪w i, θ • w i - θ' • w j⟫_ℝ : ℂ) *
            Complex.exp (-((‖θ • w i - θ' • w j‖ : ℂ) ^ 2) / 2)).trace) θ := by
  let B : ℝ → Fin n → Fin n → ℂ :=
    fun t i j ↦ overlapMatrix (gaussEnv d) (t • w) (θ' • w) i j
  let B' : Fin n → Fin n → ℂ := fun i j ↦
    (-⟪w i, θ • w i - θ' • w j⟫_ℝ : ℂ) *
      Complex.exp (-((‖θ • w i - θ' • w j‖ : ℂ) ^ 2) / 2)
  have hB_entry : ∀ i j : Fin n, HasDerivAt (fun t ↦ B t i j) (B' i j) θ := fun i j ↦ by
    have heq : (fun t : ℝ ↦ B t i j) = fun t ↦
        Complex.exp (((-(t ^ 2 * ‖w i‖ ^ 2 - 2 * t * θ' * ⟪w i, w j⟫_ℝ +
          θ' ^ 2 * ‖w j‖ ^ 2) / 2 : ℝ) : ℂ)) := by
      ext t; simp only [B, overlapMatrix_apply, singleFourier_gaussEnv, Pi.smul_apply]
      congr 1; rw [norm_smul_sub_smul_sq]; push_cast; ring
    rw [heq]
    have hq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 * ‖w i‖ ^ 2 - 2 * t * θ' * ⟪w i, w j⟫_ℝ +
        θ' ^ 2 * ‖w j‖ ^ 2) / 2) (-⟪w i, θ • w i - θ' • w j⟫_ℝ) θ := by
      have ht2 := (hasDerivAt_pow 2 θ).mul_const (‖w i‖ ^ 2)
      have ht1 := ((hasDerivAt_id θ).const_mul 2).mul_const (θ' * ⟪w i, w j⟫_ℝ)
      convert ((ht2.sub (by simpa [mul_assoc] using ht1)).add_const
        (θ' ^ 2 * ‖w j‖ ^ 2)).neg.div_const 2 using 1
      · ext t; simp; ring
      · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]; ring
    convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hq).cexp using 1
    · rfl
    change (-⟪w i, θ • w i - θ' • w j⟫_ℝ : ℂ) *
        Complex.exp (-((‖θ • w i - θ' • w j‖ : ℂ) ^ 2) / 2) = _
    rw [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, mul_comm]
    congr 2
    · rw [norm_smul_sub_smul_sq]; push_cast; ring
    · simp
  let rowsToMatrix : (Fin n → Fin n → ℂ) →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℂ).toLinearMap
      cont := by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          Matrix.coe_ofLinearEquiv, id_eq] using
          (continuous_id : Continuous (fun M : Fin n → Fin n → ℂ ↦ M)).matrixOf }
  have hB_mat : HasDerivAt (fun t ↦ Matrix.of (B t)) (Matrix.of B') θ :=
    (rowsToMatrix.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hB_entry i j)
  have hdet := ((Matrix.differentiable_det
    (Matrix.of (B θ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hB_mat
  convert hdet using 1
  · ext t; exact (overlapLine_def (gaussEnv d) w t θ').symm
  · change _ = (fderiv ℂ Matrix.det (Matrix.of (B θ))) (Matrix.of B')
    exact (Matrix.fderiv_det_apply_adjugate (Matrix.of (B θ)) (Matrix.of B')).symm

/-- Real differentiability of `θ ↦ D_𝒩^{(w)}(θ, θ')`. -/
theorem differentiable_overlapLine_gaussEnv_left {n d : ℕ} (w : Config n d) (θ' : ℝ) :
    Differentiable ℝ (fun θ ↦ overlapLine (gaussEnv d) w θ θ') :=
  fun θ ↦ (hasDerivAt_overlapLine_gaussEnv_left w θ θ').differentiableAt

/-- Partial-derivative bound `‖∂_θ D_𝒩^{(w)}(θ, θ')‖ ≤ n^{3/2} ‖w‖ / √e` (`cor:Dgradbound`). -/
theorem norm_deriv_overlapLine_gaussEnv_left_le {n d : ℕ} (w : Config n d) (θ θ' : ℝ) :
    ‖deriv (fun t ↦ overlapLine (gaussEnv d) w t θ') θ‖ ≤
      (n : ℝ) ^ (3 / 2 : ℝ) * configNorm w / Real.sqrt (Real.exp 1) := by
  rw [(hasDerivAt_overlapLine_gaussEnv_left w θ θ').deriv]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  calc ‖∑ j : Fin n, ∑ i : Fin n,
        (overlapMatrix (gaussEnv d) (θ • w) (θ' • w)).adjugate j i *
          ((-⟪w i, θ • w i - θ' • w j⟫_ℝ : ℂ) *
            Complex.exp (-((‖θ • w i - θ' • w j‖ : ℂ) ^ 2) / 2))‖
      ≤ ∑ j : Fin n, ∑ i : Fin n,
          ‖(overlapMatrix (gaussEnv d) (θ • w) (θ' • w)).adjugate j i‖ *
            ‖(-⟪w i, θ • w i - θ' • w j⟫_ℝ : ℂ) *
              Complex.exp (-((‖θ • w i - θ' • w j‖ : ℂ) ^ 2) / 2)‖ := by
        refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        exact (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_mul _ _).le)
    _ ≤ ∑ _j : Fin n, ∑ i : Fin n, 1 * (‖w i‖ * (Real.sqrt (Real.exp 1))⁻¹) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
          mul_le_mul (norm_adjugate_overlapMatrix_le_one (gaussEnv d) _ _ j i) ?_
            (norm_nonneg _) zero_le_one
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          show (-((‖θ • w i - θ' • w j‖ : ℂ) ^ 2) / 2) =
            ((-(‖θ • w i - θ' • w j‖ ^ 2) / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_ofReal]
        calc |⟪w i, θ • w i - θ' • w j⟫_ℝ| * Real.exp (-(‖θ • w i - θ' • w j‖ ^ 2) / 2)
            ≤ ‖w i‖ * (‖θ • w i - θ' • w j‖ * Real.exp (-(‖θ • w i - θ' • w j‖ ^ 2) / 2)) := by
              rw [← mul_assoc]; gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ ‖w i‖ * (Real.sqrt (Real.exp 1))⁻¹ := by
              gcongr; exact mul_exp_neg_sq_div_two_le _
    _ = (n : ℝ) * (Real.sqrt (Real.exp 1))⁻¹ * ∑ i : Fin n, ‖w i‖ := by
        simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp_rw [mul_comm (‖w _‖) _]; rw [← Finset.mul_sum]; ring
    _ ≤ (n : ℝ) * (Real.sqrt (Real.exp 1))⁻¹ *
          (Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, ‖w i‖ ^ 2)) := by
        gcongr
        simpa [Finset.card_univ, Fintype.card_fin] using
          Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
            (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖w i‖)
    _ = (n : ℝ) ^ (3 / 2 : ℝ) * configNorm w / Real.sqrt (Real.exp 1) := by
        rw [← configNormSq_def, ← configNorm_def, div_eq_mul_inv]
        have hn : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · simp
          · rw [Real.sqrt_eq_rpow]
            conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add (by positivity)]; norm_num
        rw [← hn]; ring

/-- Real differentiability of `θ' ↦ D_𝒩^{(w)}(θ, θ')`. -/
theorem differentiable_overlapLine_gaussEnv_right {n d : ℕ} (w : Config n d) (θ : ℝ) :
    Differentiable ℝ (fun θ' ↦ overlapLine (gaussEnv d) w θ θ') := by
  have heq : (fun θ' : ℝ ↦ overlapLine (gaussEnv d) w θ θ') =
      fun θ' ↦ star (overlapLine (gaussEnv d) w θ' θ) := by
    ext θ'; change overlapLine (gaussEnv d) w θ θ' = starRingEnd ℂ (overlapLine (gaussEnv d) w θ' θ)
    exact (overlapLine_conj_symm (gaussEnv d) w θ' θ).symm
  rw [heq]
  exact fun θ' ↦ (differentiable_overlapLine_gaussEnv_left w θ θ').hasDerivAt.star.differentiableAt

/-- Partial-derivative bound `‖∂_{θ'} D_𝒩^{(w)}(θ, θ')‖ ≤ n^{3/2} ‖w‖ / √e` (`cor:Dgradbound`). -/
theorem norm_deriv_overlapLine_gaussEnv_right_le {n d : ℕ} (w : Config n d) (θ θ' : ℝ) :
    ‖deriv (fun t ↦ overlapLine (gaussEnv d) w θ t) θ'‖ ≤
      (n : ℝ) ^ (3 / 2 : ℝ) * configNorm w / Real.sqrt (Real.exp 1) := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ overlapLine (gaussEnv d) w θ t)
      (star (deriv (fun t ↦ overlapLine (gaussEnv d) w t θ) θ')) θ' := by
    convert (differentiable_overlapLine_gaussEnv_left w θ θ').hasDerivAt.star using 1
    ext t; exact (overlapLine_conj_symm (gaussEnv d) w t θ).symm
  rw [hcomp.deriv, norm_star]
  exact norm_deriv_overlapLine_gaussEnv_left_le w θ' θ

end GradBound

end Papers.arxiv_2205_12250

end
