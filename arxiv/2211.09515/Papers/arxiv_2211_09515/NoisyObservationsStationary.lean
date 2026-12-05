module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G Hart, "Generalised
   Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir Computers",
   arXiv:2211.09515, https://arxiv.org/abs/2211.09515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import Papers.arxiv_2211_09515.NoisyObservationsConvergence

import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Noisy Observations: Asymptotic Merging, Stationary OU Limit, and Lyapunov Equation

Final part of Section 7 (*Generalised Synchronisations with Noisy Observations*,
`elsarticle-template-num.tex:988-1074`) of Allen G. Hart, *"Generalised Synchronisations,
Embeddings, and Approximations for Continuous Time Reservoir Computers"*, `arXiv:2211.09515`
(`CC BY 4.0`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `tendsto_abs_integral_sub_perturbedLinearGS_lip`,
  `tendsto_abs_integral_sub_perturbedLinearGS_bcf`: quantitative `O(exp (-t λ_min(A)))` merging
  of `𝔼[g(X_t)]` and `𝔼[g(Y_t)]` for bounded Lipschitz tests and asymptotic merging for all
  bounded continuous tests (`L1050–1059`).
- `not_tendstoInDistribution_const_limit_general`: counterexample showing that for oscillating
  `ω = cos` and `σ = 0`, `X_t` has no time-independent weak limit `ν` (`L998–1005`).
- `stationaryOUCov`, `ouErrorCov_const_eq`, `stationaryOUCov_lyapunov_eq`,
  `integral_exp_neg_smul_mul_transpose_eq`, `stationaryOUCov_fin_one_ne_paper_claim`:
  stationary Ornstein–Uhlenbeck covariance `Σ_∞`, exact Lyapunov equation
  `A Σ_∞ + Σ_∞ Aᵀ = σ₀² C Cᵀ`, exponential matrix integral `(1 / 2) A⁻¹`, and `N = 1` repair of
  the `L1065–1069` covariance factor.
- `tendstoInDistribution_const_obs`, `tendstoInDistribution_fixedPoint`,
  `tendstoInDistribution_sub_linearGS_const_sigma`: weak convergence (`TendstoInDistribution`)
  for constant `(ω, σ)`, at fixed points of `φ`, and of the centered error `X_t - f(φ^t m)` for
  constant `σ` (`L1065–1073`).
- `stochasticReservoirSol_nonempty_witness`: non-vacuity witness on `SingleWienerSpace`.

## Source correspondence (`elsarticle-template-num.tex`)

- `L998-1005`, `L1050-1059`: `tendsto_abs_integral_sub_perturbedLinearGS_lip`,
  `tendsto_abs_integral_sub_perturbedLinearGS_bcf`,
  `not_tendstoInDistribution_const_limit_general`.
- `L1065-1073`: `stationaryOUCov`, `stationaryOUCov_lyapunov_eq`,
  `integral_exp_neg_smul_mul_transpose_eq`, `stationaryOUCov_fin_one_ne_paper_claim`,
  `tendstoInDistribution_const_obs`, `tendstoInDistribution_fixedPoint`,
  `tendstoInDistribution_sub_linearGS_const_sigma`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2211_09515

/-! ### 1. Asymptotic Merging of Laws and Oscillating Counterexample (`L1050–1059`) -/

section AsymptoticMerging

private lemma aemeasurable_toLp_pi {N : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {f : Fin N → Ω' → ℝ} (hf : ∀ i, AEMeasurable (f i) P') :
    AEMeasurable (fun x' ↦ WithLp.toLp 2 (fun i ↦ f i x')) P' :=
  (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr hf)

private lemma integrable_bounded_comp {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → EuclideanSpace ℝ (Fin N)} (hf : AEMeasurable f P)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g) {M_g : ℝ} (hMg : ∀ x, |g x| ≤ M_g) :
    Integrable (fun x ↦ g (f x)) P :=
  Integrable.of_bound (hg.aestronglyMeasurable.comp_aemeasurable hf) M_g
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hMg _)

private lemma euclideanSpace_norm_le_sum {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ‖x‖ ≤ ∑ i : Fin N, |x.ofLp i| := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin N, |x.ofLp i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x.ofLp j)) (Finset.mem_univ i))
      (abs_nonneg _)
  nlinarith [norm_nonneg x,
    Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (x.ofLp i)]

private lemma integral_norm_Lp_le {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (dLp : Lp ℝ 2 P') :
    ∫ x', ‖dLp x'‖ ∂P' ≤ ‖dLp‖ := by
  have h1 : eLpNorm (⇑dLp) 1 P' ≤ eLpNorm (⇑dLp) 2 P' :=
    eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have h2 : (eLpNorm (⇑dLp) 2 P').toReal = ‖dLp‖ := (Lp.norm_def dLp).symm
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable dLp),
    ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp dLp).integrable one_le_two),
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top dLp), h2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg dLp)).mp h1

private lemma tendsto_const_mul_exp_neg_zero {c lamMin : ℝ} (hlam : 0 < lamMin) :
    Tendsto (fun t : ℝ≥0 ↦ c * Real.exp (-(t : ℝ) * lamMin)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ≥0 ↦ -lamMin * (t : ℝ)) atTop atBot :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
  simpa only [Function.comp_apply, mul_zero,
    show ∀ t : ℝ≥0, -lamMin * (t : ℝ) = -(t : ℝ) * lamMin from fun _ ↦ by ring] using
    (Real.tendsto_exp_atBot.comp hmul).const_mul c

private lemma integral_norm_sub_duhamel_le {M : Type*} [TopologicalSpace M] {N : ℕ} [NeZero N]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω σ : M → ℝ} (hω_cont : Continuous ω) (hσ_cont : Continuous σ)
    (hω_bdd : ∃ B₁ : ℝ, ∀ m' : M, |ω m'| ≤ B₁) (m : M)
    {X₀ : Ω → EuclideanSpace ℝ (Fin N)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    (hX : IsStochasticReservoirSol ℱ W P hW A C φ ω σ m X₀ X) (t : ℝ≥0) :
    let Z : Ω → EuclideanSpace ℝ (Fin N) := fun x ↦ linearGS A C φ ω (φ (t : ℝ) m) +
      WithLp.toLp 2 (fun i : Fin N ↦
        hW.toIsPreBrownianReal.wienerIntegralL2 t (duhamelKernelLp A C φ hσ_cont m t i) x)
    (fun x ↦ X t x - Z x) =ᵐ[P] (fun x ↦
      (NormedSpace.exp (-(t : ℝ) • A)).toEuclideanLin (X₀ x - linearGS A C φ ω m)) ∧
    Integrable (fun x ↦ ‖X t x - Z x‖) P ∧
    ∫ x, ‖X t x - Z x‖ ∂P ≤
      (∫ x, ‖X₀ x - linearGS A C φ ω m‖ ∂P) *
        Real.exp (-(t : ℝ) * hA.isHermitian.minEigenvalue) := by
  intro Z
  have hX₀_int : Integrable (fun x ↦ ‖X₀ x - linearGS A C φ ω m‖) P :=
    ((hX.memLp_init.integrable one_le_two).sub (integrable_const _)).norm
  have hae : (fun x ↦ X t x - Z x) =ᵐ[P] fun x ↦
      (NormedSpace.exp (-(t : ℝ) • A)).toEuclideanLin (X₀ x - linearGS A C φ ω m) := by
    filter_upwards [isStochasticReservoirSol_duhamel_ae_eq hW_cont A C φ hω_cont hσ_cont m
      hX t] with x hx
    have hlin := linearGS_duhamel hA C φ hω_cont hω_bdd m 0 (t : ℝ)
    rw [zero_sub, map_neg, map_zero, zero_add, ← sub_eq_add_neg] at hlin
    rw [hx, ← hlin]
    simp only [Z, map_sub]
    abel
  have hint : Integrable (fun x ↦ ‖X t x - Z x‖) P := by
    refine Integrable.congr ?_ (hae.symm.mono fun x hx ↦ congrArg norm hx)
    have hclm := (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (-(t : ℝ) • A))).continuous
    exact ((hX₀_int.const_mul (Real.exp (-(t : ℝ) * hA.isHermitian.minEigenvalue))).mono'
      ((hclm.comp_aestronglyMeasurable
        (hX.memLp_init.aestronglyMeasurable.sub aestronglyMeasurable_const)).norm)
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian t.coe_nonneg _))
  refine ⟨hae, hint, ?_⟩
  have hmono : ∫ x, ‖X t x - Z x‖ ∂P ≤
      ∫ x, Real.exp (-(t : ℝ) * hA.isHermitian.minEigenvalue) *
        ‖X₀ x - linearGS A C φ ω m‖ ∂P := by
    refine integral_mono_ae hint (hX₀_int.const_mul _) (hae.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx]
    exact norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian t.coe_nonneg _
  refine hmono.trans_eq ?_
  rw [integral_const_mul]
  ring

private lemma integral_norm_truncatedOU_sub_ouError_le {M : Type*} [TopologicalSpace M] {N : ℕ}
    [Nonempty (Fin N)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) (ω : M → ℝ) {σ : M → ℝ}
    (hσ_cont : Continuous σ) {B₂ : ℝ} (hB₂ : ∀ m' : M, |σ m'| ≤ B₂) (m : M) (t : ℝ≥0) :
    let Z' : Ω' → EuclideanSpace ℝ (Fin N) := fun x' ↦ linearGS A C φ ω (φ (t : ℝ) m) +
      WithLp.toLp 2 (fun i : Fin N ↦
        hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i) x')
    let Y := perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ)
    Integrable (fun x' ↦ ‖Z' x' - Y x'‖) P' ∧
    ∫ x', ‖Z' x' - Y x'‖ ∂P' ≤
      ((N : ℝ) * (B₂ * ‖C‖ / √(2 * hA.isHermitian.minEigenvalue))) *
        Real.exp (-(t : ℝ) * hA.isHermitian.minEigenvalue) := by
  have := (hB'.hasLaw_wienerIntegralL2 0 0).isProbabilityMeasure
  intro Z' Y
  have hsub_ae : (fun x' ↦ Z' x' - Y x') = fun x' ↦ WithLp.toLp 2 (fun i : Fin N ↦
      hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i) x' -
        ⇑(ouErrorCoordLp hB' A C φ hσ_cont m (t : ℝ) i) x') := by
    ext x' i
    simp only [Z', Y, perturbedLinearGS_def, ouErrorProcess_def, PiLp.sub_apply, PiLp.add_apply]
    ring
  have hZ'_meas : AEMeasurable Z' P' :=
    aemeasurable_const.add (aemeasurable_toLp_pi fun i ↦ (Lp.stronglyMeasurable _).aemeasurable)
  have hY_meas : AEMeasurable Y P' :=
    aemeasurable_const.add (aemeasurable_ouErrorProcess hB' A C φ hσ_cont m (t : ℝ))
  have hnorm_sum (x' : Ω') : ‖Z' x' - Y x'‖ ≤ ∑ i : Fin N,
      |hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i) x' -
        ⇑(ouErrorCoordLp hB' A C φ hσ_cont m (t : ℝ) i) x'| := by
    rw [congrFun hsub_ae x']
    exact (euclideanSpace_norm_le_sum _).trans_eq (by simp)
  have hint_coord (i : Fin N) : Integrable (fun x' ↦
      |hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i) x' -
        ⇑(ouErrorCoordLp hB' A C φ hσ_cont m (t : ℝ) i) x'|) P' :=
    (((Lp.memLp _).sub (Lp.memLp _)).integrable one_le_two).abs
  have hint_sub : Integrable (fun x' ↦ ‖Z' x' - Y x'‖) P' := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i).mono'
      ((hZ'_meas.aestronglyMeasurable.sub hY_meas.aestronglyMeasurable).norm)
      (.of_forall fun x' ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hnorm_sum x'
  refine ⟨hint_sub, ?_⟩
  refine (integral_mono_ae hint_sub (integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i)
    (.of_forall hnorm_sum)).trans ?_
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  have hcoord_le (i : Fin N) :
      ∫ x', |hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i) x' -
        ⇑(ouErrorCoordLp hB' A C φ hσ_cont m (t : ℝ) i) x'| ∂P' ≤
        (B₂ * ‖C‖ / √(2 * hA.isHermitian.minEigenvalue)) *
          Real.exp (-(t : ℝ) * hA.isHermitian.minEigenvalue) := by
    let dLp := ouErrorCoordLp hB' A C φ hσ_cont m (t : ℝ) i -
      hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i)
    have h1 : ∫ x', |hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i) x' -
        ⇑(ouErrorCoordLp hB' A C φ hσ_cont m (t : ℝ) i) x'| ∂P' =
        ∫ x', ‖dLp x'‖ ∂P' := by
      have hsub : ⇑dLp =ᵐ[P'] ⇑(ouErrorCoordLp hB' A C φ hσ_cont m (t : ℝ) i) -
          ⇑(hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i)) :=
        Lp.coeFn_sub _ _
      refine integral_congr_ae (hsub.mono fun x' hx' ↦ ?_)
      dsimp only; rw [hx', Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
    exact (h1 ▸ integral_norm_Lp_le dLp).trans
      (norm_ouErrorCoordLp_sub_le hB' hA C φ hσ_cont hB₂ m (t : ℝ) t i)
  calc ∑ i : Fin N, ∫ x', |hB'.wienerIntegralL2 t
        (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i) x' -
        ⇑(ouErrorCoordLp hB' A C φ hσ_cont m (t : ℝ) i) x'| ∂P'
    _ ≤ ∑ _i : Fin N, (B₂ * ‖C‖ / √(2 * hA.isHermitian.minEigenvalue)) *
          Real.exp (-(t : ℝ) * hA.isHermitian.minEigenvalue) :=
        Finset.sum_le_sum fun i _ ↦ hcoord_le i
    _ = ((N : ℝ) * (B₂ * ‖C‖ / √(2 * hA.isHermitian.minEigenvalue))) *
          Real.exp (-(t : ℝ) * hA.isHermitian.minEigenvalue) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma integral_norm_truncatedOU_le {M : Type*} [TopologicalSpace M] {N : ℕ}
    [Nonempty (Fin N)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ_cont : Continuous σ)
    {B₂ : ℝ} (hB₂ : ∀ m' : M, |σ m'| ≤ B₂) (m : M) (t : ℝ≥0) :
    let S_rev : Ω' → EuclideanSpace ℝ (Fin N) := fun x' ↦ WithLp.toLp 2 (fun i : Fin N ↦
      hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i) x')
    Integrable (fun x' ↦ ‖S_rev x'‖) P' ∧
    ∫ x', ‖S_rev x'‖ ∂P' ≤ (N : ℝ) * (B₂ * ‖C‖ / √(2 * hA.isHermitian.minEigenvalue)) := by
  have := (hB'.hasLaw_wienerIntegralL2 0 0).isProbabilityMeasure
  intro S_rev
  have hS_meas : AEMeasurable S_rev P' :=
    aemeasurable_toLp_pi fun i ↦ (Lp.stronglyMeasurable _).aemeasurable
  have hint_coord (i : Fin N) : Integrable (fun x' ↦
      ‖hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i) x'‖) P' :=
    ((Lp.memLp _).integrable one_le_two).norm
  have hnorm_sum (x' : Ω') : ‖S_rev x'‖ ≤ ∑ i : Fin N,
      ‖hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i) x'‖ :=
    (euclideanSpace_norm_le_sum (S_rev x')).trans_eq (by simp [S_rev, Real.norm_eq_abs])
  have hint_S : Integrable (fun x' ↦ ‖S_rev x'‖) P' := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i).mono'
      hS_meas.aestronglyMeasurable.norm (.of_forall fun x' ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hnorm_sum x'
  refine ⟨hint_S, ?_⟩
  refine (integral_mono_ae hint_S (integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i)
    (.of_forall hnorm_sum)).trans ?_
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  calc ∑ i : Fin N, ∫ x',
        ‖hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i) x'‖ ∂P'
    _ ≤ ∑ i : Fin N,
          ‖hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i)‖ :=
        Finset.sum_le_sum fun i _ ↦ integral_norm_Lp_le _
    _ = ∑ i : Fin N, ‖ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i‖ :=
        Finset.sum_congr rfl fun i _ ↦ hB'.norm_wienerIntegralL2 _ _
    _ ≤ ∑ _i : Fin N, (B₂ * ‖C‖ / √(2 * hA.isHermitian.minEigenvalue)) :=
        Finset.sum_le_sum fun i _ ↦ norm_ouDecayKernelLp_le hA C φ hσ_cont hB₂ m (t : ℝ) t i
    _ = (N : ℝ) * (B₂ * ‖C‖ / √(2 * hA.isHermitian.minEigenvalue)) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma tendsto_abs_integral_sub_of_coupling_bcf {N : ℕ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {lamMin c₀ c₁ C_Z : ℝ} (hlam : 0 < lamMin) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hCZ : 0 ≤ C_Z)
    {X_lhs : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    {Y_rhs : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin N)}
    {S_fwd : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    {S_rev : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin N)}
    (shift : ℝ≥0 → EuclideanSpace ℝ (Fin N))
    (hX_meas : ∀ t, AEStronglyMeasurable (X_lhs t) P)
    (hY_meas : ∀ t, AEMeasurable (Y_rhs t) P')
    (hSfwd_meas : ∀ t, AEMeasurable (S_fwd t) P)
    (hSrev_meas : ∀ t, AEMeasurable (S_rev t) P')
    (hmap_eq : ∀ t, P.map (S_fwd t) = P'.map (S_rev t))
    (hXZ : ∀ t, Integrable (fun x ↦ ‖X_lhs t x - (shift t + S_fwd t x)‖) P ∧
      ∫ x, ‖X_lhs t x - (shift t + S_fwd t x)‖ ∂P ≤ c₀ * Real.exp (-(t : ℝ) * lamMin))
    (hZY : ∀ t, Integrable (fun x' ↦ ‖(shift t + S_rev t x') - Y_rhs t x'‖) P' ∧
      ∫ x', ‖(shift t + S_rev t x') - Y_rhs t x'‖ ∂P' ≤ c₁ * Real.exp (-(t : ℝ) * lamMin))
    (hZ_norm : ∀ t, Integrable (fun x' ↦ ‖S_rev t x'‖) P' ∧
      ‖shift t‖ + ∫ x', ‖S_rev t x'‖ ∂P' ≤ C_Z)
    (g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin N)) ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ |∫ x, g (X_lhs t x) ∂P - ∫ x', g (Y_rhs t x') ∂P'|)
      atTop (𝓝 0) := by
  obtain ⟨D_g, hDg⟩ := g.bounded
  let M_g : ℝ := |g 0| + max D_g 0 + 1
  have hMg_pos : 0 < M_g := by positivity
  have hMg : ∀ x, |g x| ≤ M_g := fun x ↦ by
    have h1 := hDg x 0
    rw [Real.dist_eq] at h1
    have h2 : |g x| ≤ |g 0| + D_g := by linarith [abs_sub_abs_le_abs_sub (g x) (g 0)]
    linarith [le_max_left D_g 0]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R : ℝ := 1 + 16 * M_g * C_Z / ε
  have hR_pos : 0 < R := by positivity
  have hCZ_R : 2 * M_g / R * C_Z < ε / 8 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hR_pos]
    dsimp only [R]
    have hpos1 : 0 ≤ 2 * M_g * C_Z := by positivity
    nlinarith [mul_div_cancel₀ (16 * M_g * C_Z) hε.ne']
  have huc := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N))
    (R + 1)).uniformContinuousOn_of_continuous g.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 4) (by positivity)
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ_pos one_pos
  have hexp_lim : Tendsto (fun t : ℝ≥0 ↦ (c₀ + c₁) * Real.exp (-(t : ℝ) * lamMin))
      atTop (𝓝 0) :=
    tendsto_const_mul_exp_neg_zero hlam
  have htarget_pos : 0 < δ' * ε / (16 * M_g) := by positivity
  filter_upwards [(tendsto_order.1 hexp_lim).2 _ htarget_pos] with t ht
  rw [Real.dist_eq, sub_zero, abs_abs]
  let Z : Ω → EuclideanSpace ℝ (Fin N) := fun x ↦ shift t + S_fwd t x
  let Z' : Ω' → EuclideanSpace ℝ (Fin N) := fun x' ↦ shift t + S_rev t x'
  have hgX_int : Integrable (fun x ↦ g (X_lhs t x)) P :=
    integrable_bounded_comp (hX_meas t).aemeasurable g.continuous hMg
  have hgZ_int : Integrable (fun x ↦ g (Z x)) P :=
    integrable_bounded_comp (aemeasurable_const.add (hSfwd_meas t)) g.continuous hMg
  have hgZ'_int : Integrable (fun x' ↦ g (Z' x')) P' :=
    integrable_bounded_comp (aemeasurable_const.add (hSrev_meas t)) g.continuous hMg
  have hgY_int : Integrable (fun x' ↦ g (Y_rhs t x')) P' :=
    integrable_bounded_comp (hY_meas t) g.continuous hMg
  have h_law_eq : ∫ x, g (Z x) ∂P = ∫ x', g (Z' x') ∂P' := by
    have h1 : ∫ x, g (Z x) ∂P = ∫ y, g (shift t + y) ∂(P.map (S_fwd t)) :=
      (integral_map (hSfwd_meas t)
        (g.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable).symm
    have h2 : ∫ x', g (Z' x') ∂P' = ∫ y, g (shift t + y) ∂(P'.map (S_rev t)) :=
      (integral_map (hSrev_meas t)
        (g.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable).symm
    rw [h1, h2, hmap_eq t]
  obtain ⟨hXZ_int, hXZ_le⟩ := hXZ t
  obtain ⟨hZY_int, hZY_le⟩ := hZY t
  obtain ⟨hS_rev_int, hZ_bd⟩ := hZ_norm t
  have hS_fwd_int : Integrable (fun x ↦ ‖S_fwd t x‖) P := by
    have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖) (P.map (S_fwd t)) := by
      rw [hmap_eq t]
      exact (integrable_map_measure continuous_norm.aestronglyMeasurable
        (hSrev_meas t)).mpr hS_rev_int
    exact (integrable_map_measure continuous_norm.aestronglyMeasurable (hSfwd_meas t)).mp h1
  have hS_fwd_norm_eq : ∫ x, ‖S_fwd t x‖ ∂P = ∫ x', ‖S_rev t x'‖ ∂P' := by
    have h1 : ∫ x, ‖S_fwd t x‖ ∂P = ∫ y, ‖y‖ ∂(P.map (S_fwd t)) :=
      (integral_map (hSfwd_meas t) continuous_norm.aestronglyMeasurable).symm
    have h2 : ∫ x', ‖S_rev t x'‖ ∂P' = ∫ y, ‖y‖ ∂(P'.map (S_rev t)) :=
      (integral_map (hSrev_meas t) continuous_norm.aestronglyMeasurable).symm
    rw [h1, h2, hmap_eq t]
  have hZ_int : Integrable (fun x ↦ ‖Z x‖) P :=
    (integrable_const ‖shift t‖ |>.add hS_fwd_int).mono'
      (aemeasurable_const.add (hSfwd_meas t)).aestronglyMeasurable.norm
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_add_le (shift t) (S_fwd t x))
  have hZ'_int : Integrable (fun x' ↦ ‖Z' x'‖) P' :=
    (integrable_const ‖shift t‖ |>.add hS_rev_int).mono'
      (aemeasurable_const.add (hSrev_meas t)).aestronglyMeasurable.norm
      (.of_forall fun x' ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_add_le (shift t) (S_rev t x'))
  have hZ_le : ∫ x, ‖Z x‖ ∂P ≤ C_Z := by
    have h1 : ∫ x, ‖Z x‖ ∂P ≤ ∫ x, (‖shift t‖ + ‖S_fwd t x‖) ∂P :=
      integral_mono_ae hZ_int ((integrable_const ‖shift t‖).add hS_fwd_int)
        (.of_forall fun x ↦ norm_add_le (shift t) (S_fwd t x))
    rw [integral_add (integrable_const _) hS_fwd_int, integral_const, probReal_univ, one_smul,
      hS_fwd_norm_eq] at h1
    exact h1.trans hZ_bd
  have hZ'_le : ∫ x', ‖Z' x'‖ ∂P' ≤ C_Z := by
    have h1 : ∫ x', ‖Z' x'‖ ∂P' ≤ ∫ x', (‖shift t‖ + ‖S_rev t x'‖) ∂P' :=
      integral_mono_ae hZ'_int ((integrable_const ‖shift t‖).add hS_rev_int)
        (.of_forall fun x' ↦ norm_add_le (shift t) (S_rev t x'))
    rw [integral_add (integrable_const _) hS_rev_int, integral_const, probReal_univ,
      one_smul] at h1
    exact h1.trans hZ_bd
  have hpt_maj (a b : EuclideanSpace ℝ (Fin N)) :
      ‖g a - g b‖ ≤ ε / 4 + (2 * M_g / R) * ‖b‖ + (2 * M_g / δ') * ‖a - b‖ := by
    by_cases hbR : ‖b‖ ≤ R
    · by_cases hab : ‖a - b‖ < δ'
      · have hmem_b : b ∈ Metric.closedBall 0 (R + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith
        have hmem_a : a ∈ Metric.closedBall 0 (R + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have htri : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
            simpa only [add_sub_cancel] using norm_add_le b (a - b)
          have h1 : ‖a - b‖ ≤ 1 := hab.le.trans (min_le_right δ 1)
          linarith
        have hdist : dist a b < δ := by
          rw [dist_eq_norm]; exact hab.trans_le (min_le_left δ 1)
        have hgd : ‖g a - g b‖ < ε / 4 := by
          rw [Real.norm_eq_abs, ← Real.dist_eq]; exact hδ a hmem_a b hmem_b hdist
        have h1 : 0 ≤ (2 * M_g / R) * ‖b‖ := by positivity
        have h2 : 0 ≤ (2 * M_g / δ') * ‖a - b‖ := by positivity
        linarith
      · have hbig : 1 ≤ ‖a - b‖ / δ' := (one_le_div hδ'_pos).mpr (not_lt.mp hab)
        have hgb : ‖g a - g b‖ ≤ 2 * M_g := by
          rw [Real.norm_eq_abs]
          exact (abs_sub _ _).trans (by linarith [hMg a, hMg b])
        have h3 : 2 * M_g ≤ (2 * M_g / δ') * ‖a - b‖ := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          exact le_mul_of_one_le_right (by positivity) hbig
        have h1 : 0 ≤ (2 * M_g / R) * ‖b‖ := by positivity
        linarith
    · have hbig : 1 ≤ ‖b‖ / R := (one_le_div hR_pos).mpr (not_le.mp hbR).le
      have hgb : ‖g a - g b‖ ≤ 2 * M_g := by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith [hMg a, hMg b])
      have h3 : 2 * M_g ≤ (2 * M_g / R) * ‖b‖ := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact le_mul_of_one_le_right (by positivity) hbig
      have h2 : 0 ≤ (2 * M_g / δ') * ‖a - b‖ := by positivity
      linarith
  have herr1 : |∫ x, g (X_lhs t x) ∂P - ∫ x, g (Z x) ∂P| < ε / 2 := by
    rw [← integral_sub hgX_int hgZ_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hXZ_int' : Integrable (fun x ↦ ‖X_lhs t x - Z x‖) P := hXZ_int
    have h12 : Integrable (fun x ↦ ε / 4 + (2 * M_g / R) * ‖Z x‖) P :=
      (integrable_const (ε / 4)).add (hZ_int.const_mul _)
    have hint_rhs : Integrable (fun x ↦
        ε / 4 + (2 * M_g / R) * ‖Z x‖ + (2 * M_g / δ') * ‖X_lhs t x - Z x‖) P :=
      h12.add (hXZ_int'.const_mul _)
    have hmono := integral_mono_ae (hgX_int.sub hgZ_int).norm hint_rhs
      (.of_forall fun x ↦ hpt_maj (X_lhs t x) (Z x))
    simp only [Pi.sub_apply] at hmono
    rw [integral_add h12 (hXZ_int'.const_mul _),
      integral_add (integrable_const _) (hZ_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul] at hmono
    have hterm2 : (2 * M_g / R) * ∫ x, ‖Z x‖ ∂P < ε / 8 :=
      (mul_le_mul_of_nonneg_left hZ_le (by positivity)).trans_lt hCZ_R
    have hterm3 : (2 * M_g / δ') * ∫ x, ‖X_lhs t x - Z x‖ ∂P < ε / 8 := by
      have hle_c0 : c₀ * Real.exp (-(t : ℝ) * lamMin) ≤
          (c₀ + c₁) * Real.exp (-(t : ℝ) * lamMin) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc₁) (Real.exp_pos _).le
      have hlt : ∫ x, ‖X_lhs t x - Z x‖ ∂P < δ' * ε / (16 * M_g) :=
        (hXZ_le.trans hle_c0).trans_lt ht
      calc (2 * M_g / δ') * ∫ x, ‖X_lhs t x - Z x‖ ∂P
        _ < (2 * M_g / δ') * (δ' * ε / (16 * M_g)) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
        _ = ε / 8 := by field_simp [hδ'_pos.ne', hMg_pos.ne']; norm_num
    linarith
  have herr2 : |∫ x', g (Z' x') ∂P' - ∫ x', g (Y_rhs t x') ∂P'| < ε / 2 := by
    rw [← integral_sub hgZ'_int hgY_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hZY_int' : Integrable (fun x' ↦ ‖Z' x' - Y_rhs t x'‖) P' := hZY_int
    have h12 : Integrable (fun x' ↦ ε / 4 + (2 * M_g / R) * ‖Z' x'‖) P' :=
      (integrable_const (ε / 4)).add (hZ'_int.const_mul _)
    have hint_rhs : Integrable (fun x' ↦
        ε / 4 + (2 * M_g / R) * ‖Z' x'‖ + (2 * M_g / δ') * ‖Z' x' - Y_rhs t x'‖) P' :=
      h12.add (hZY_int'.const_mul _)
    have hmono := integral_mono_ae (hgZ'_int.sub hgY_int).norm hint_rhs
      (.of_forall fun x' ↦ by
        have h := hpt_maj (Y_rhs t x') (Z' x')
        rwa [norm_sub_rev (g (Y_rhs t x')) (g (Z' x')), norm_sub_rev (Y_rhs t x') (Z' x')] at h)
    simp only [Pi.sub_apply] at hmono
    rw [integral_add h12 (hZY_int'.const_mul _),
      integral_add (integrable_const _) (hZ'_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul] at hmono
    have hterm2 : (2 * M_g / R) * ∫ x', ‖Z' x'‖ ∂P' < ε / 8 :=
      (mul_le_mul_of_nonneg_left hZ'_le (by positivity)).trans_lt hCZ_R
    have hterm3 : (2 * M_g / δ') * ∫ x', ‖Z' x' - Y_rhs t x'‖ ∂P' < ε / 8 := by
      have hle_c1 : c₁ * Real.exp (-(t : ℝ) * lamMin) ≤
          (c₀ + c₁) * Real.exp (-(t : ℝ) * lamMin) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc₀) (Real.exp_pos _).le
      have hlt : ∫ x', ‖Z' x' - Y_rhs t x'‖ ∂P' < δ' * ε / (16 * M_g) :=
        (hZY_le.trans hle_c1).trans_lt ht
      calc (2 * M_g / δ') * ∫ x', ‖Z' x' - Y_rhs t x'‖ ∂P'
        _ < (2 * M_g / δ') * (δ' * ε / (16 * M_g)) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
        _ = ε / 8 := by field_simp [hδ'_pos.ne', hMg_pos.ne']; norm_num
    linarith
  calc |∫ x, g (X_lhs t x) ∂P - ∫ x', g (Y_rhs t x') ∂P'|
    _ = |(∫ x, g (X_lhs t x) ∂P - ∫ x, g (Z x) ∂P) +
          (∫ x', g (Z' x') ∂P' - ∫ x', g (Y_rhs t x') ∂P')| := by
        rw [h_law_eq]; ring_nf
    _ ≤ |∫ x, g (X_lhs t x) ∂P - ∫ x, g (Z x) ∂P| +
          |∫ x', g (Z' x') ∂P' - ∫ x', g (Y_rhs t x') ∂P'| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add herr1 herr2
    _ = ε := add_halves ε

/-- **Quantitative asymptotic merging for bounded Lipschitz tests (`L1050–1059`)**:
for any strong solution `X` of the noisy linear reservoir SDE with positive definite `A` and
bounded continuous `(ω, σ)`, and any bounded `L`-Lipschitz test `g`,
`|𝔼[g(X_t)] - 𝔼[g(Y_t)]| ≤ K * exp (-t * λ_min(A)) → 0` as `t → ∞`. -/
theorem tendsto_abs_integral_sub_perturbedLinearGS_lip {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {P' : Measure Ω'}
    {B' : ℝ≥0 → Ω' → ℝ} [IsProbabilityMeasure P]
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hB' : IsPreBrownianReal B' P')
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω σ : M → ℝ} (hω_cont : Continuous ω) (hσ_cont : Continuous σ)
    (hω_bdd : ∃ B₁ : ℝ, ∀ m' : M, |ω m'| ≤ B₁)
    (hσ_bdd : ∃ B₂ : ℝ, ∀ m' : M, |σ m'| ≤ B₂) (m : M)
    {X₀ : Ω → EuclideanSpace ℝ (Fin N)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    (hX : IsStochasticReservoirSol ℱ W P hW A C φ ω σ m X₀ X)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ≥0} (hg_lip : LipschitzWith L g)
    (hg_bdd : ∃ M_g : ℝ, ∀ x, |g x| ≤ M_g) :
    Tendsto (fun t : ℝ≥0 ↦
      |∫ x, g (X t x) ∂P -
        ∫ x', g (perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ) x') ∂P'|)
      atTop (𝓝 0) := by
  have := (hB'.hasLaw_wienerIntegralL2 0 0).isProbabilityMeasure
  by_cases hN : N = 0
  · subst hN
    simp only [show ∀ t x, g (X t x) = g 0 from fun _ _ ↦ congrArg g (Subsingleton.elim _ _),
      show ∀ t x', g (perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ) x') = g 0 from
        fun _ _ ↦ congrArg g (Subsingleton.elim _ _),
      integral_const, probReal_univ, one_smul, sub_self, abs_zero]
    exact tendsto_const_nhds
  have : NeZero N := ⟨hN⟩
  have : Nonempty (Fin N) := ⟨0⟩
  obtain ⟨B₂, hB₂⟩ := hσ_bdd
  obtain ⟨M_g, hMg⟩ := hg_bdd
  let lamMin : ℝ := hA.isHermitian.minEigenvalue
  have hlam : 0 < lamMin := hA.minEigenvalue_pos
  let c₀ : ℝ := ∫ x, ‖X₀ x - linearGS A C φ ω m‖ ∂P
  let c₁ : ℝ := (N : ℝ) * (B₂ * ‖C‖ / √(2 * lamMin))
  have h_bound (t : ℝ≥0) :
      |∫ x, g (X t x) ∂P -
        ∫ x', g (perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ) x') ∂P'| ≤
        (L : ℝ) * (c₀ + c₁) * Real.exp (-(t : ℝ) * lamMin) := by
    let f_t : EuclideanSpace ℝ (Fin N) := linearGS A C φ ω (φ (t : ℝ) m)
    let S_fwd : Ω → EuclideanSpace ℝ (Fin N) := fun x ↦ WithLp.toLp 2 (fun i : Fin N ↦
      hW.toIsPreBrownianReal.wienerIntegralL2 t (duhamelKernelLp A C φ hσ_cont m t i) x)
    let S_rev : Ω' → EuclideanSpace ℝ (Fin N) := fun x' ↦ WithLp.toLp 2 (fun i : Fin N ↦
      hB'.wienerIntegralL2 t (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i) x')
    let Z : Ω → EuclideanSpace ℝ (Fin N) := fun x ↦ f_t + S_fwd x
    let Z' : Ω' → EuclideanSpace ℝ (Fin N) := fun x' ↦ f_t + S_rev x'
    have hS_fwd_meas : AEMeasurable S_fwd P :=
      aemeasurable_toLp_pi fun i ↦ (Lp.stronglyMeasurable _).aemeasurable
    have hS_rev_meas : AEMeasurable S_rev P' :=
      aemeasurable_toLp_pi fun i ↦ (Lp.stronglyMeasurable _).aemeasurable
    have hX_meas : AEStronglyMeasurable (X t) P :=
      ((hX.isVectorMultiItoProcess.isStronglyPredictable.stronglyAdapted t).mono
        (ℱ.le t)).aestronglyMeasurable
    have hY_meas : AEMeasurable (perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ)) P' :=
      aemeasurable_const.add (aemeasurable_ouErrorProcess hB' A C φ hσ_cont m (t : ℝ))
    have hg_cont : Continuous g := hg_lip.continuous
    have hgX_int : Integrable (fun x ↦ g (X t x)) P :=
      integrable_bounded_comp hX_meas.aemeasurable hg_cont hMg
    have hgZ_int : Integrable (fun x ↦ g (Z x)) P :=
      integrable_bounded_comp (aemeasurable_const.add hS_fwd_meas) hg_cont hMg
    have hgZ'_int : Integrable (fun x' ↦ g (Z' x')) P' :=
      integrable_bounded_comp (aemeasurable_const.add hS_rev_meas) hg_cont hMg
    have hgY_int : Integrable (fun x' ↦
        g (perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ) x')) P' :=
      integrable_bounded_comp hY_meas hg_cont hMg
    have h_law_eq : ∫ x, g (Z x) ∂P = ∫ x', g (Z' x') ∂P' := by
      have hmap_eq := map_duhamelStochastic_eq_map_truncatedOU
        hW.toIsPreBrownianReal hB' A C φ hσ_cont m t
      have h1 : ∫ x, g (Z x) ∂P = ∫ y, g (f_t + y) ∂(P.map S_fwd) :=
        (integral_map hS_fwd_meas
          (hg_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable).symm
      have h2 : ∫ x', g (Z' x') ∂P' = ∫ y, g (f_t + y) ∂(P'.map S_rev) :=
        (integral_map hS_rev_meas
          (hg_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable).symm
      rw [h1, h2, hmap_eq]
    obtain ⟨_, hXZ_int, hXZ_le⟩ := integral_norm_sub_duhamel_le hW_cont hA C φ hω_cont
      hσ_cont hω_bdd m hX t
    obtain ⟨hZY_int, hZY_le⟩ := integral_norm_truncatedOU_sub_ouError_le hB' hA C φ ω
      hσ_cont hB₂ m t
    have h_err1 : |∫ x, g (X t x) ∂P - ∫ x, g (Z x) ∂P| ≤
        (L : ℝ) * c₀ * Real.exp (-(t : ℝ) * lamMin) := by
      rw [← integral_sub hgX_int hgZ_int, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmono : ∫ x, ‖g (X t x) - g (Z x)‖ ∂P ≤ ∫ x, (L : ℝ) * ‖X t x - Z x‖ ∂P := by
        refine integral_mono_ae (hgX_int.sub hgZ_int).norm (hXZ_int.const_mul _)
          (.of_forall fun x ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, ← Real.dist_eq, ← dist_eq_norm]
        exact hg_lip.dist_le_mul (X t x) (Z x)
      rw [integral_const_mul] at hmono
      calc ∫ x, ‖g (X t x) - g (Z x)‖ ∂P
        _ ≤ (L : ℝ) * ∫ x, ‖X t x - Z x‖ ∂P := hmono
        _ ≤ (L : ℝ) * (c₀ * Real.exp (-(t : ℝ) * lamMin)) :=
            mul_le_mul_of_nonneg_left hXZ_le L.coe_nonneg
        _ = (L : ℝ) * c₀ * Real.exp (-(t : ℝ) * lamMin) := by ring
    have h_err2 : |∫ x', g (Z' x') ∂P' -
        ∫ x', g (perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ) x') ∂P'| ≤
        (L : ℝ) * c₁ * Real.exp (-(t : ℝ) * lamMin) := by
      rw [← integral_sub hgZ'_int hgY_int, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      let Y := perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ)
      have hmono : ∫ x', ‖g (Z' x') - g (Y x')‖ ∂P' ≤
          ∫ x', (L : ℝ) * ‖Z' x' - Y x'‖ ∂P' := by
        refine integral_mono_ae (hgZ'_int.sub hgY_int).norm (hZY_int.const_mul _)
          (.of_forall fun x' ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, ← Real.dist_eq, ← dist_eq_norm]
        exact hg_lip.dist_le_mul _ _
      rw [integral_const_mul] at hmono
      calc ∫ x', ‖g (Z' x') - g (Y x')‖ ∂P'
        _ ≤ (L : ℝ) * ∫ x', ‖Z' x' - Y x'‖ ∂P' := hmono
        _ ≤ (L : ℝ) * (c₁ * Real.exp (-(t : ℝ) * lamMin)) :=
            mul_le_mul_of_nonneg_left hZY_le L.coe_nonneg
        _ = (L : ℝ) * c₁ * Real.exp (-(t : ℝ) * lamMin) := by ring
    calc |∫ x, g (X t x) ∂P -
          ∫ x', g (perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ) x') ∂P'|
      _ = |(∫ x, g (X t x) ∂P - ∫ x, g (Z x) ∂P) +
            (∫ x', g (Z' x') ∂P' -
              ∫ x', g (perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ) x') ∂P')| := by
          rw [h_law_eq]; ring_nf
      _ ≤ |∫ x, g (X t x) ∂P - ∫ x, g (Z x) ∂P| +
            |∫ x', g (Z' x') ∂P' -
              ∫ x', g (perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ) x') ∂P'| :=
          abs_add_le _ _
      _ ≤ (L : ℝ) * c₀ * Real.exp (-(t : ℝ) * lamMin) +
            (L : ℝ) * c₁ * Real.exp (-(t : ℝ) * lamMin) := add_le_add h_err1 h_err2
      _ = (L : ℝ) * (c₀ + c₁) * Real.exp (-(t : ℝ) * lamMin) := by ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_mul_exp_neg_zero hlam) (fun _ ↦ abs_nonneg _) h_bound

/-- **Asymptotic merging for arbitrary bounded continuous test functions (`L1050–1059`)**:
for any strong solution `X` of the noisy linear reservoir SDE with positive definite `A` and
bounded continuous `(ω, σ)`, and any `g : EuclideanSpace ℝ (Fin N) →ᵇ ℝ`,
`|𝔼[g(X_t)] - 𝔼[g(Y_t)]| → 0` as `t → ∞`. -/
theorem tendsto_abs_integral_sub_perturbedLinearGS_bcf {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {P' : Measure Ω'}
    {B' : ℝ≥0 → Ω' → ℝ} [IsProbabilityMeasure P]
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hB' : IsPreBrownianReal B' P')
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω σ : M → ℝ} (hω_cont : Continuous ω) (hσ_cont : Continuous σ)
    (hω_bdd : ∃ B₁ : ℝ, ∀ m' : M, |ω m'| ≤ B₁)
    (hσ_bdd : ∃ B₂ : ℝ, ∀ m' : M, |σ m'| ≤ B₂) (m : M)
    {X₀ : Ω → EuclideanSpace ℝ (Fin N)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    (hX : IsStochasticReservoirSol ℱ W P hW A C φ ω σ m X₀ X)
    (g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin N)) ℝ) :
    Tendsto (fun t : ℝ≥0 ↦
      |∫ x, g (X t x) ∂P -
        ∫ x', g (perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ) x') ∂P'|)
      atTop (𝓝 0) := by
  have := (hB'.hasLaw_wienerIntegralL2 0 0).isProbabilityMeasure
  by_cases hN : N = 0
  · subst hN
    simp only [show ∀ t x, g (X t x) = g 0 from fun _ _ ↦ congrArg g (Subsingleton.elim _ _),
      show ∀ t x', g (perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ) x') = g 0 from
        fun _ _ ↦ congrArg g (Subsingleton.elim _ _),
      integral_const, probReal_univ, one_smul, sub_self, abs_zero]
    exact tendsto_const_nhds
  have : NeZero N := ⟨hN⟩
  have : Nonempty (Fin N) := ⟨0⟩
  obtain ⟨B₁, hB₁⟩ := hω_bdd
  obtain ⟨B₂, hB₂⟩ := hσ_bdd
  let lamMin : ℝ := hA.isHermitian.minEigenvalue
  have hlam : 0 < lamMin := hA.minEigenvalue_pos
  let c₀ : ℝ := ∫ x, ‖X₀ x - linearGS A C φ ω m‖ ∂P
  let c₁ : ℝ := (N : ℝ) * (B₂ * ‖C‖ / √(2 * lamMin))
  let C_Z : ℝ := max (B₁ * ‖C‖ / lamMin + c₁) 0
  have hc₀0 : 0 ≤ c₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hc₁0 : 0 ≤ c₁ := by
    have hB2_0 : 0 ≤ B₂ := (abs_nonneg (σ m)).trans (hB₂ m)
    positivity
  refine tendsto_abs_integral_sub_of_coupling_bcf hlam hc₀0 hc₁0 (le_max_right _ _)
    (fun t ↦ linearGS A C φ ω (φ (t : ℝ) m))
    (fun t ↦ ((hX.isVectorMultiItoProcess.isStronglyPredictable.stronglyAdapted t).mono
      (ℱ.le t)).aestronglyMeasurable)
    (fun t ↦ aemeasurable_const.add (aemeasurable_ouErrorProcess hB' A C φ hσ_cont m (t : ℝ)))
    (fun t ↦ aemeasurable_toLp_pi fun i ↦ (Lp.stronglyMeasurable _).aemeasurable)
    (fun t ↦ aemeasurable_toLp_pi fun i ↦ (Lp.stronglyMeasurable _).aemeasurable)
    (fun t ↦ map_duhamelStochastic_eq_map_truncatedOU
      hW.toIsPreBrownianReal hB' A C φ hσ_cont m t)
    (fun t ↦ (integral_norm_sub_duhamel_le hW_cont hA C φ hω_cont hσ_cont
      ⟨B₁, hB₁⟩ m hX t).2)
    (fun t ↦ integral_norm_truncatedOU_sub_ouError_le hB' hA C φ ω hσ_cont hB₂ m t)
    (fun t ↦ by
      obtain ⟨hint, hle⟩ := integral_norm_truncatedOU_le hB' hA C φ hσ_cont hB₂ m t
      exact ⟨hint, (add_le_add (norm_linearGS_le hA C φ hω_cont hB₁ (φ (t : ℝ) m)) hle).trans
        (le_max_left _ _)⟩)
    g

/-- **Non-existence of a time-independent limiting distribution for oscillating `ω`
(`L1002`, `L1054–1059`)**: for `N = 1`, `A = 1`, `C = ![1]`, `M = ℝ`, `φ t m = t + m`,
`ω = Real.cos`, `σ = 0`, `X₀ = 0`, `m = 0`, the noisy linear reservoir solution
`stochasticReservoirSol` has no time-independent weak limit `ν` (`TendstoInDistribution`)
as `t → ∞`. -/
theorem not_tendstoInDistribution_const_limit_general :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let φ : Flow ℝ ℝ :=
      { toFun := fun t m ↦ t + m
        cont' := continuous_fst.add continuous_snd
        map_add' := fun t₁ t₂ m ↦ by ring
        map_zero' := fun m ↦ zero_add m }
    let ω : ℝ → ℝ := Real.cos
    let σ : ℝ → ℝ := 0
    let X := stochasticReservoirSol singleWienerFiltration gluedWienerProcess
      stdWienerInfinitePi isFilteredPreBrownianReal_singleGluedWiener A C φ ω σ 0 0
    ¬ ∃ (ν : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure ν),
      TendstoInDistribution X atTop id (fun _ ↦ stdWienerInfinitePi) ν := by
  intro A C φ ω σ X ⟨ν, hν, hdist⟩
  have hA : A.PosDef := Matrix.PosDef.one
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ max (-2) (min 2 (v.ofLp 0))
  have hg_lip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have hcoord : |x.ofLp 0 - y.ofLp 0| ≤ dist x y := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (x - y) 0).trans_eq (dist_eq_norm x y).symm
    have h1 : |min (2 : ℝ) (x.ofLp 0) - min 2 (y.ofLp 0)| ≤ |x.ofLp 0 - y.ofLp 0| := by
      rcases le_total 2 (x.ofLp 0) with hx | hx <;>
        rcases le_total 2 (y.ofLp 0) with hy | hy
      · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right hx, min_eq_right hy]
    have h2 : |max (-2) (min (2 : ℝ) (x.ofLp 0)) - max (-2) (min 2 (y.ofLp 0))| ≤
        |min (2 : ℝ) (x.ofLp 0) - min 2 (y.ofLp 0)| := by
      rcases le_total (-2) (min (2 : ℝ) (x.ofLp 0)) with hx | hx <;>
        rcases le_total (-2) (min (2 : ℝ) (y.ofLp 0)) with hy | hy
      · rw [max_eq_right hx, max_eq_right hy]
      · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
    exact h2.trans (h1.trans hcoord)
  have hg_bdd : ∀ v, |g v| ≤ 2 := fun v ↦ by
    have h1 : -2 ≤ g v := le_max_left _ _
    have h2 : g v ≤ 2 := max_le (by norm_num) (min_le_left _ _)
    exact abs_le.mpr ⟨h1, h2⟩
  let g_bcf : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 1)) ℝ :=
    { toFun := g
      continuous_toFun := hg_lip.continuous
      map_bounded' := ⟨4, fun a b ↦ by
        rw [Real.dist_eq]
        exact (abs_sub (g a) (g b)).trans (by linarith [hg_bdd a, hg_bdd b])⟩ }
  have hlim_X : Tendsto (fun t : ℝ≥0 ↦ ∫ w, g (X t w) ∂stdWienerInfinitePi)
      atTop (𝓝 (∫ y, g y ∂ν)) := by
    have hcf := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hdist.forall_aemeasurable hdist.aemeasurable_limit).mp hdist g_bcf
    dsimp only [g_bcf] at hcf
    simpa only [id_eq, BoundedContinuousFunction.coe_mk] using hcf
  have hX_sol : IsStochasticReservoirSol singleWienerFiltration gluedWienerProcess
      stdWienerInfinitePi isFilteredPreBrownianReal_singleGluedWiener A C φ ω σ 0 0 X :=
    isStochasticReservoirSol_stochasticReservoirSol
      (Eventually.of_forall continuous_gluedWienerProcess) A C φ Real.continuous_cos
      continuous_zero 0 stronglyMeasurable_zero MemLp.zero
  have hmerge := tendsto_abs_integral_sub_perturbedLinearGS_lip
    (Eventually.of_forall continuous_gluedWienerProcess) isPreBrownianReal_gluedWienerProcess
    hA C φ Real.continuous_cos continuous_zero ⟨1, Real.abs_cos_le_one⟩ ⟨0, fun _ ↦ by simp⟩ 0
    hX_sol hg_lip ⟨2, hg_bdd⟩
  have hou_zero (t : ℝ) : ouErrorProcess isPreBrownianReal_gluedWienerProcess A C φ
      continuous_zero 0 t = 0 := by
    ext w i
    have hi : ouErrorCoordLp isPreBrownianReal_gluedWienerProcess A C φ
        continuous_zero 0 t i = 0 := by
      have h0 : (fun n : ℕ ↦
          isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 (n : ℝ≥0)
            (ouDecayKernelLp A C φ continuous_zero 0 t (n : ℝ≥0) i)) = 0 := by
        ext n
        have hk : ouDecayKernelLp A C φ continuous_zero 0 t (n : ℝ≥0) i = 0 := by
          apply Lp.ext
          filter_upwards [ouDecayKernelLp_coeFn A C φ continuous_zero 0 t (n : ℝ≥0) i,
            Lp.coeFn_zero ℝ 2 (timeMeasure (n : ℝ≥0))] with τ h1 h2
          rw [h1, h2, ouDecayKernel_def]
          dsimp only [σ]
          simp
        rw [hk, map_zero]
        rfl
      have htend := tendsto_ouErrorCoordLp_nat isPreBrownianReal_gluedWienerProcess hA C φ
        continuous_zero ⟨0, fun _ ↦ by simp⟩ 0 t i
      rw [h0] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    simp [ouErrorProcess_def, hi]
  have hgs_val (t : ℝ) : (linearGS A C φ ω (φ t 0)).ofLp 0 =
      (Real.cos t + Real.sin t) / 2 := by
    have hexp_1 (τ : ℝ) :
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp 0 = Real.exp (-τ) := by
      have hmat : NormedSpace.exp ((-τ) • A) = Matrix.diagonal (fun _ ↦ Real.exp (-τ)) := by
        rw [show (-τ) • A = Matrix.diagonal (fun _ : Fin 1 ↦ -τ) by
          ext i j; fin_cases i; fin_cases j; simp [A], Matrix.exp_diagonal]
        congr 1; rw [NormedSpace.exp_eq_tsum_rat]
        exact (Pi.hasSum.mpr fun _ ↦ by
          simpa only [Pi.smul_apply, Pi.pow_apply, Real.exp_eq_exp_ℝ] using
            NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (-τ)).tsum_eq
      rw [hmat, Matrix.toLpLin_apply]
      change ((Matrix.diagonal fun _ ↦ Real.exp (-τ)) *ᵥ C.ofLp) 0 = _
      simp [C]
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      { toFun := fun v ↦ v.ofLp 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 fun _ : Fin 1 ↦ ℝ) }
    have hint := integrableOn_linearGS hA C φ Real.continuous_cos ⟨1, Real.abs_cos_le_one⟩ (φ t 0)
    change p0 (linearGS A C φ ω (φ t 0)) = _
    rw [linearGS_def, ← p0.integral_comp_comm hint]
    have hcongr : ∫ τ in Set.Ici (0 : ℝ),
        p0 ((ω (φ (-τ) (φ t 0))) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C) =
        ∫ τ in Set.Ici (0 : ℝ), Real.cos (t - τ) * Real.exp (-τ) := by
      refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
      change Real.cos (-τ + (t + 0)) * ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp 0 = _
      rw [hexp_1 τ, show -τ + (t + 0) = t - τ by ring]
    rw [hcongr, integral_Ici_eq_integral_Ioi]
    let F : ℝ → ℝ := fun τ ↦ -Real.exp (-τ) * (Real.cos (t - τ) + Real.sin (t - τ)) / 2
    have hderiv : ∀ τ ∈ Set.Ici (0 : ℝ),
        HasDerivAt F (Real.cos (t - τ) * Real.exp (-τ)) τ := by
      intro τ _
      have hd_sub : HasDerivAt (fun x : ℝ ↦ t - x) (-1) τ :=
        (hasDerivAt_id τ).const_sub t
      have hd1 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-τ)) τ := by
        simpa using ((hasDerivAt_neg τ).exp).fun_neg
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.cos (t - x) + Real.sin (t - x))
          (Real.sin (t - τ) - Real.cos (t - τ)) τ :=
        (((Real.hasDerivAt_cos (t - τ)).comp τ hd_sub).add
          ((Real.hasDerivAt_sin (t - τ)).comp τ hd_sub)).congr_deriv (by simp; ring)
      have hprod := (hd1.mul hd2).div_const 2
      convert hprod using 1; ring
    have hint_ioi : IntegrableOn (fun τ : ℝ ↦ Real.cos (t - τ) * Real.exp (-τ)) (Set.Ioi 0) := by
      refine (integrableOn_exp_neg_mul_Ici' zero_lt_one).mono_set Set.Ioi_subset_Ici_self |>.mono'
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hFtend : Tendsto F atTop (𝓝 0) := by
      have hnorm : Tendsto (fun τ : ℝ ↦ Real.exp (-τ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun τ ↦ ?_)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
        show |(2 : ℝ)| = 2 by norm_num]
      have htri := (abs_add_le (Real.cos (t - τ)) (Real.sin (t - τ))).trans
        (add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _))
      linarith [mul_le_mul_of_nonneg_left htri (Real.exp_pos (-τ)).le]
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_ioi hFtend]
    dsimp only [F]; simp only [neg_zero, Real.exp_zero, sub_zero]; ring
  have hY_int (t : ℝ≥0) :
      ∫ x', g (perturbedLinearGS isPreBrownianReal_gluedWienerProcess A C φ ω continuous_zero
        0 (t : ℝ) x') ∂stdWienerInfinitePi = (Real.cos (t : ℝ) + Real.sin (t : ℝ)) / 2 := by
    have heq : (fun x' ↦ g (perturbedLinearGS isPreBrownianReal_gluedWienerProcess A C φ ω
        continuous_zero 0 (t : ℝ) x')) = fun _ ↦ (Real.cos (t : ℝ) + Real.sin (t : ℝ)) / 2 := by
      ext x'
      simp only [perturbedLinearGS_def, hou_zero, Pi.zero_apply, add_zero, g, hgs_val]
      have hbd1 : -2 ≤ (Real.cos (t : ℝ) + Real.sin (t : ℝ)) / 2 := by
        linarith [Real.neg_one_le_cos (t : ℝ), Real.neg_one_le_sin (t : ℝ)]
      have hbd2 : (Real.cos (t : ℝ) + Real.sin (t : ℝ)) / 2 ≤ 2 := by
        linarith [Real.cos_le_one (t : ℝ), Real.sin_le_one (t : ℝ)]
      rw [min_eq_right hbd2, max_eq_right hbd1]
    rw [heq, integral_const, probReal_univ, one_smul]
  have hmerge' : Tendsto (fun t : ℝ≥0 ↦
      |∫ x, g (X t x) ∂stdWienerInfinitePi - (Real.cos (t : ℝ) + Real.sin (t : ℝ)) / 2|)
      atTop (𝓝 0) :=
    hmerge.congr fun t ↦ by rw [hY_int t]
  have hlim_osc : Tendsto (fun t : ℝ≥0 ↦ (Real.cos (t : ℝ) + Real.sin (t : ℝ)) / 2)
      atTop (𝓝 (∫ y, g y ∂ν)) := by
    have hdiff0 : Tendsto (fun t : ℝ≥0 ↦
        (Real.cos (t : ℝ) + Real.sin (t : ℝ)) / 2 - ∫ w, g (X t w) ∂stdWienerInfinitePi)
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simpa only [Real.norm_eq_abs, abs_sub_comm] using hmerge'
    simpa only [sub_add_cancel, zero_add] using hdiff0.add hlim_X
  have hseq (c : ℝ) :
      Tendsto (fun n : ℕ ↦ (2 * Real.pi * n + c).toNNReal) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).atTop_add
        (tendsto_const_nhds (x := c))) (b : ℝ)
    exact ⟨K, fun n hn ↦ by simpa using Real.toNNReal_mono (hK n hn)⟩
  have h0 : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 (∫ y, g y ∂ν)) :=
    (hlim_osc.comp (hseq 0)).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.coe_toNNReal _ (by positivity), add_zero,
        show (2 : ℝ) * Real.pi * n = (n : ℝ) * (2 * Real.pi) by ring, Real.cos_nat_mul_two_pi,
        show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]; norm_num
  have hpi : Tendsto (fun _ : ℕ ↦ (-1 / 2 : ℝ)) atTop (𝓝 (∫ y, g y ∂ν)) :=
    (hlim_osc.comp (hseq Real.pi)).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.coe_toNNReal _ (by positivity), Real.cos_add_pi, Real.sin_add_pi,
        show (2 : ℝ) * Real.pi * n = (n : ℝ) * (2 * Real.pi) by ring, Real.cos_nat_mul_two_pi,
        show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]; norm_num
  have heq := (tendsto_nhds_unique h0 tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique hpi tendsto_const_nhds)
  norm_num at heq

end AsymptoticMerging

/-! ### 2. Stationary Ornstein–Uhlenbeck Limit and Lyapunov Covariance (`L1065–1073`) -/

section StationaryOUAndLyapunov

/-- Stationary Ornstein–Uhlenbeck covariance matrix for constant noise amplitude `σ₀`:
`Σ_∞(A, C, σ₀) = σ₀² • ∫ τ in Set.Ici 0, (e^{-τ A} C)(e^{-τ A} C)ᵀ`. -/
@[expose] def stationaryOUCov {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (σ₀ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  σ₀ ^ 2 • ∫ τ in Set.Ici (0 : ℝ),
    Matrix.vecMulVec
      ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
      ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp

/-- Definitional unfolding of `stationaryOUCov`. -/
theorem stationaryOUCov_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (σ₀ : ℝ) :
    stationaryOUCov A C σ₀ =
      σ₀ ^ 2 • ∫ τ in Set.Ici (0 : ℝ),
        Matrix.vecMulVec
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp := rfl

/-- When `σ` is constant `σ₀`, `ouErrorCov A C φ σ m t` is independent of `(φ, m, t)` and
equals `stationaryOUCov A C σ₀`. -/
theorem ouErrorCov_const_eq {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M)
    {σ : M → ℝ} {σ₀ : ℝ} (hσ_const : ∀ m' : M, σ m' = σ₀) (m : M) (t : ℝ) :
    ouErrorCov A C φ σ m t = stationaryOUCov A C σ₀ := by
  rw [ouErrorCov_def, stationaryOUCov_def]
  have hcongr : (fun τ : ℝ ↦ (σ (φ (-τ + t) m)) ^ 2 •
      Matrix.vecMulVec
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp) =
      fun τ : ℝ ↦ σ₀ ^ 2 • Matrix.vecMulVec
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp := by
    ext τ i j; simp [hσ_const]
  rw [hcongr, integral_smul]

private def matrixMulLeftCLM {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  { toFun := fun X ↦ B * X
    map_add' := fun X Y ↦ Matrix.mul_add B X Y
    map_smul' := fun c X ↦ Matrix.mul_smul B c X
    cont := continuous_const.mul continuous_id }

private def matrixMulRightCLM {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  { toFun := fun X ↦ X * B
    map_add' := fun X Y ↦ Matrix.add_mul X Y B
    map_smul' := fun c X ↦ Matrix.smul_mul c X B
    cont := continuous_id.mul continuous_const }

private def matrixEntryCLM {N : ℕ} (i j : Fin N) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  { toFun := fun X ↦ X i j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (continuous_apply j : Continuous fun r : Fin N → ℝ ↦ r j).comp
      (continuous_apply i : Continuous fun M : Fin N → Fin N → ℝ ↦ M i) }

/-- **Lyapunov equation for `stationaryOUCov` (`L1065–1072`)**: for any positive definite `A`,
`A * Σ_∞ + Σ_∞ * Aᵀ = σ₀² • (C Cᵀ)`. -/
theorem stationaryOUCov_lyapunov_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (σ₀ : ℝ) :
    A * stationaryOUCov A C σ₀ + stationaryOUCov A C σ₀ * Aᵀ =
      σ₀ ^ 2 • Matrix.vecMulVec C.ofLp C.ofLp := by
  by_cases hN : N = 0
  · subst hN; exact Subsingleton.elim _ _
  have : NeZero N := ⟨hN⟩
  let v : ℝ → Fin N → ℝ := fun τ ↦ ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C).ofLp
  let K : ℝ → Matrix (Fin N) (Fin N) ℝ := fun τ ↦ Matrix.vecMulVec (v τ) (v τ)
  have hint_K : IntegrableOn K (Set.Ici 0) := by
    have h1 := integrableOn_ouErrorCov hA C (Flow.id ℝ Unit)
      (continuous_const : Continuous fun _ : Unit ↦ (1 : ℝ)) ⟨1, fun _ ↦ by norm_num⟩ () 0
    simpa only [one_pow, one_smul] using h1
  let I_K : Matrix (Fin N) (Fin N) ℝ := ∫ τ in Set.Ici (0 : ℝ), K τ
  have hcomm_lyap : A * I_K + I_K * Aᵀ = Matrix.vecMulVec C.ofLp C.ofLp := by
    have hL := (matrixMulLeftCLM A).integral_comp_comm hint_K
    have hR := (matrixMulRightCLM Aᵀ).integral_comp_comm hint_K
    have hAK_int : IntegrableOn (fun τ ↦ A * K τ) (Set.Ici 0) :=
      (matrixMulLeftCLM A).integrable_comp hint_K
    have hKAT_int : IntegrableOn (fun τ ↦ K τ * Aᵀ) (Set.Ici 0) :=
      (matrixMulRightCLM Aᵀ).integrable_comp hint_K
    have hsum_int : A * I_K + I_K * Aᵀ = ∫ τ in Set.Ici (0 : ℝ), (A * K τ + K τ * Aᵀ) := by
      have hL' : ∫ τ in Set.Ici (0 : ℝ), A * K τ = A * I_K := hL
      have hR' : ∫ τ in Set.Ici (0 : ℝ), K τ * Aᵀ = I_K * Aᵀ := hR
      rw [← hL', ← hR', ← integral_add hAK_int hKAT_int]
    ext i j
    have hsum_integrable : IntegrableOn (fun τ : ℝ ↦ A * K τ + K τ * Aᵀ) (Set.Ici 0) :=
      hAK_int.add hKAT_int
    have he_int := (matrixEntryCLM i j).integral_comp_comm hsum_integrable
    change matrixEntryCLM i j (A * I_K + I_K * Aᵀ) = _
    rw [hsum_int, ← he_int, integral_Ici_eq_integral_Ioi]
    let mulVecC : Matrix (Fin N) (Fin N) ℝ →L[ℝ] (Fin N → ℝ) :=
      { toFun := fun X ↦ X *ᵥ C.ofLp
        map_add' := fun X Y ↦ Matrix.add_mulVec X Y C.ofLp
        map_smul' := fun c X ↦ Matrix.smul_mulVec c X C.ofLp
        cont := continuous_pi fun k ↦
          continuous_finsetSum Finset.univ fun l _ ↦
            ((continuous_apply l : Continuous fun r : Fin N → ℝ ↦ r l).comp
              (continuous_apply k : Continuous fun M : Fin N → Fin N → ℝ ↦ M k)).mul
              (continuous_const (y := C.ofLp l)) }
    have hv_deriv (τ : ℝ) (k : Fin N) :
        HasDerivAt (fun s : ℝ ↦ v s k) (-(A *ᵥ v τ) k) τ := by
      let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
      have hexp := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (-τ)).scomp τ (hasDerivAt_id τ).fun_neg
      have hvec := mulVecC.hasFDerivAt.comp_hasDerivAt τ hexp
      have hcoord := (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin N ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt τ hvec
      dsimp only [Function.comp_def, ContinuousLinearMap.proj_apply, mulVecC,
        ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk] at hcoord
      refine hcoord.congr_deriv ?_
      simp only [neg_one_smul, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec_mulVec, v,
        Matrix.toLpLin_apply]
    have hK_deriv : ∀ τ ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ K s i j) (-(matrixEntryCLM i j (A * K τ + K τ * Aᵀ))) τ :=
      fun τ _ ↦ by
        have hmul := (hv_deriv τ i).mul (hv_deriv τ j)
        refine hmul.congr_deriv ?_
        have h1 : (A * K τ) i j = (A *ᵥ v τ) i * v τ j := by
          simp only [Matrix.mul_apply, K, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
            Finset.sum_mul, mul_assoc]
        have h2 : (K τ * Aᵀ) i j = v τ i * (A *ᵥ v τ) j := by
          simp only [Matrix.mul_apply, K, Matrix.vecMulVec_apply, Matrix.transpose_apply,
            Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        change -(A *ᵥ v τ) i * v τ j + v τ i * -(A *ᵥ v τ) j = -((A * K τ + K τ * Aᵀ) i j)
        rw [Matrix.add_apply, h1, h2]
        ring
    have hK_tend : Tendsto (fun τ : ℝ ↦ K τ i j) atTop (𝓝 0) := by
      have hzero : Tendsto (fun τ : ℝ ↦
          (Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖) ^ 2) atTop (𝓝 0) := by
        have hmul : Tendsto (fun τ : ℝ ↦ -hA.isHermitian.minEigenvalue * τ) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hA.minEigenvalue_pos)
        have heq : (fun τ : ℝ ↦ Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖) =
            fun τ ↦ Real.exp (-hA.isHermitian.minEigenvalue * τ) * ‖C‖ :=
          funext fun τ ↦ by ring_nf
        have h1 : Tendsto (fun τ : ℝ ↦ Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖)
            atTop (𝓝 0) := by
          rw [heq]
          simpa only [Function.comp_apply, zero_mul] using
            (Real.tendsto_exp_atBot.comp hmul).mul_const ‖C‖
        simpa only [zero_pow two_ne_zero] using h1.pow 2
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop 0).mono fun τ hτ ↦ ?_)
      rw [Real.norm_eq_abs]
      have hv_bd (r : Fin N) : |v τ r| ≤ Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖ := by
        have h1 := PiLp.norm_apply_le ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C) r
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ C)
      simpa only [K, Matrix.vecMulVec_apply, abs_mul, sq] using
        mul_le_mul (hv_bd i) (hv_bd j) (abs_nonneg _) (by positivity)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hK_deriv
      (Integrable.neg (IntegrableOn.mono_set
        ((matrixEntryCLM i j).integrable_comp (hAK_int.add hKAT_int)) Set.Ioi_subset_Ici_self))
      hK_tend
    rw [integral_neg, neg_eq_iff_eq_neg] at hftc
    have hK0 : K 0 = Matrix.vecMulVec C.ofLp C.ofLp := by
      ext a b; simp [K, v, zero_smul, NormedSpace.exp_zero]
    simpa only [zero_sub, neg_neg, hK0] using hftc
  rw [stationaryOUCov_def]
  change A * (σ₀ ^ 2 • I_K) + (σ₀ ^ 2 • I_K) * Aᵀ = _
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hcomm_lyap]

/-- Exact exponential integral identity for positive definite `A`:
`∫ τ in Set.Ici 0, NormedSpace.exp ((-τ) • A) * (NormedSpace.exp ((-τ) • A))ᵀ =
(1 / 2 : ℝ) • A⁻¹`. -/
theorem integral_exp_neg_smul_mul_transpose_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) :
    ∫ τ in Set.Ici (0 : ℝ), NormedSpace.exp ((-τ) • A) * (NormedSpace.exp ((-τ) • A))ᵀ =
      (1 / 2 : ℝ) • A⁻¹ := by
  by_cases hN : N = 0
  · subst hN; exact Subsingleton.elim _ _
  have : NeZero N := ⟨hN⟩
  have hAT : Aᵀ = A := by
    have hh := hA.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have hcongr : (fun τ : ℝ ↦
      NormedSpace.exp ((-τ) • A) * (NormedSpace.exp ((-τ) • A))ᵀ) =
      fun τ : ℝ ↦ NormedSpace.exp ((-2 * τ) • A) := by
    ext τ
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, hAT,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul,
      show (-τ + -τ : ℝ) = -2 * τ by ring]
  rw [hcongr]
  let lamMin : ℝ := hA.isHermitian.minEigenvalue
  have hlam : 0 < lamMin := hA.minEigenvalue_pos
  have hint_exp : IntegrableOn (fun τ : ℝ ↦ NormedSpace.exp ((-2 * τ) • A)) (Set.Ici 0) := by
    have hcont : Continuous fun τ : ℝ ↦ NormedSpace.exp ((-2 * τ) • A) := by
      have h1 : Continuous fun τ : ℝ ↦ NormedSpace.exp (-(2 * τ) • A) :=
        (continuous_exp_neg_smul A).comp (continuous_const.mul continuous_id)
      exact h1.congr fun τ ↦ by rw [neg_mul]
    refine (integrableOn_exp_neg_mul_Ici' (mul_pos two_pos hlam)).mono' hcont.aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with τ (hτ : 0 ≤ τ)
    have h2τ : 0 ≤ 2 * τ := by linarith
    have heq : (-2 * τ) • A = (-(2 * τ)) • A := by ring_nf
    rw [heq, eig_lemma_l2_opNorm hA.isHermitian h2τ]
    refine le_of_eq ?_
    congr 1; ring
  let I_E : Matrix (Fin N) (Fin N) ℝ := ∫ τ in Set.Ici (0 : ℝ), NormedSpace.exp ((-2 * τ) • A)
  have hmul_eq : ((-2 : ℝ) • A) * I_E = -1 := by
    have hL := (matrixMulLeftCLM ((-2 : ℝ) • A)).integral_comp_comm hint_exp
    have hint_L : IntegrableOn (fun τ : ℝ ↦ ((-2 : ℝ) • A) * NormedSpace.exp ((-2 * τ) • A))
        (Set.Ici 0) :=
      (matrixMulLeftCLM ((-2 : ℝ) • A)).integrable_comp hint_exp
    ext i j
    have hL' : ∫ τ in Set.Ici (0 : ℝ), ((-2 : ℝ) • A) * NormedSpace.exp ((-2 * τ) • A) =
        ((-2 : ℝ) • A) * I_E := hL
    have he_int := (matrixEntryCLM i j).integral_comp_comm hint_L
    change matrixEntryCLM i j (((-2 : ℝ) • A) * I_E) = (-1 : Matrix (Fin N) (Fin N) ℝ) i j
    rw [← hL', ← he_int, integral_Ici_eq_integral_Ioi]
    have hderiv : ∀ τ ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp ((-2 * s) • A)) i j)
          ((((-2 : ℝ) • A) * NormedSpace.exp ((-2 * τ) • A)) i j) τ := fun τ _ ↦ by
      let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) τ :=
        ((hasDerivAt_const τ (-2 : ℝ)).mul (hasDerivAt_id τ)).congr_deriv (by ring)
      have hexp := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (-2 * τ)).scomp τ hlin
      have hcoord := (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt τ hexp
      refine hcoord.congr_deriv ?_
      change matrixEntryCLM i j ((-2 : ℝ) • (A * NormedSpace.exp ((-2 * τ) • A))) =
        ((-2 : ℝ) • A * NormedSpace.exp ((-2 * τ) • A)) i j
      rw [Matrix.smul_mul]; rfl
    have htend : Tendsto (fun τ : ℝ ↦ (NormedSpace.exp ((-2 * τ) • A)) i j) atTop (𝓝 0) := by
      have hnorm0 : Tendsto (fun τ : ℝ ↦ Real.exp (-τ * (2 * lamMin))) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos two_pos hlam)))).congr
          fun τ ↦ by dsimp only [Function.comp_apply, id_eq]; congr 1; ring
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm0
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop 0).mono fun τ (hτ : 0 ≤ τ) ↦ ?_)
      have h1 : ‖(NormedSpace.exp ((-2 * τ) • A)) i j‖ ≤ ‖NormedSpace.exp ((-2 * τ) • A)‖ := by
        let M := NormedSpace.exp ((-2 * τ) • A)
        let ej : EuclideanSpace ℝ (Fin N) := PiLp.single 2 j (1 : ℝ)
        have hcol : (Matrix.toEuclideanCLM (𝕜 := ℝ) M ej).ofLp i = M i j := by
          rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
          simp [ej, Matrix.mulVec, dotProduct, PiLp.single_apply]
        calc ‖M i j‖ = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M ej).ofLp i‖ := by rw [hcol]
          _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M ej‖ := PiLp.norm_apply_le _ i
          _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖ej‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖M‖ := by
              rw [Matrix.l2_opNorm_toEuclideanCLM, PiLp.norm_single, norm_one, mul_one]
      have h2τ : 0 ≤ 2 * τ := by linarith
      have heq : (-2 * τ) • A = (-(2 * τ)) • A := by ring_nf
      rw [heq] at h1 ⊢
      rw [eig_lemma_l2_opNorm hA.isHermitian h2τ] at h1
      refine h1.trans_eq ?_
      congr 1; ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (IntegrableOn.mono_set ((matrixEntryCLM i j).integrable_comp hint_L)
        Set.Ioi_subset_Ici_self) htend
    change (∫ t in Set.Ioi (0 : ℝ), ((-2 : ℝ) • A * NormedSpace.exp ((-2 * t) • A)) i j) = _
    simpa only [mul_zero, zero_smul, NormedSpace.exp_zero, zero_sub, Matrix.neg_apply] using hftc
  have hAI : A * I_E = (1 / 2 : ℝ) • 1 := by
    have h1 := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ -(1 / 2 : ℝ) • M) hmul_eq
    simpa [Matrix.smul_mul, smul_smul] using h1
  have hinv := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ A⁻¹ * M) hAI
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA.det_pos.ne'.isUnit,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] using hinv

/-- **Lyapunov covariance repair for Section 7 (`L1065–1069`)**: for `N = 1`, `A = 1`,
`C = ![1]`, `σ₀ = 1`, `stationaryOUCov A C σ₀ = (1 / 2 : ℝ) • 1`, which satisfies
`A * Σ_∞ + Σ_∞ * Aᵀ = σ₀² • (C Cᵀ)` and differs from `σ₀² • A⁻¹` and `σ₀ • A⁻¹`. -/
theorem stationaryOUCov_fin_one_ne_paper_claim :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let σ₀ : ℝ := 1
    stationaryOUCov A C σ₀ = (1 / 2 : ℝ) • 1 ∧
      A * stationaryOUCov A C σ₀ + stationaryOUCov A C σ₀ * Aᵀ =
        σ₀ ^ 2 • Matrix.vecMulVec C.ofLp C.ofLp ∧
      stationaryOUCov A C σ₀ ≠ σ₀ ^ 2 • A⁻¹ ∧
      stationaryOUCov A C σ₀ ≠ σ₀ • A⁻¹ := by
  intro A C σ₀
  have hA : A.PosDef := Matrix.PosDef.one
  have hlyap := stationaryOUCov_lyapunov_eq hA C σ₀
  have hcov : stationaryOUCov A C σ₀ = (1 / 2 : ℝ) • 1 := by
    have hCC : Matrix.vecMulVec C.ofLp C.ofLp = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [C]
    rw [hCC, show A = 1 from rfl, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      one_pow, one_smul] at hlyap
    have h2 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ (1 / 2 : ℝ) • M) hlyap
    have hlhs : (1 / 2 : ℝ) • (stationaryOUCov 1 C σ₀ + stationaryOUCov 1 C σ₀) =
        stationaryOUCov A C σ₀ := by
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, A]; ring
    simpa only [hlhs] using h2
  refine ⟨hcov, hlyap, ?_, ?_⟩ <;>
  · intro h
    rw [hcov] at h
    have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    norm_num [A, σ₀] at h0

private lemma ouErrorProcess_congr_kernel {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} (hσ_cont : Continuous σ)
    (hσ_bdd : ∃ B₂ : ℝ, ∀ m' : M, |σ m'| ≤ B₂) (m : M) (t₁ t₂ : ℝ)
    (hker_pt : ∀ (i : Fin N) (τ : ℝ≥0),
      ouDecayKernel A C φ σ m t₁ i τ = ouDecayKernel A C φ σ m t₂ i τ) :
    ouErrorProcess hB' A C φ hσ_cont m t₁ = ouErrorProcess hB' A C φ hσ_cont m t₂ := by
  ext ω' i
  have hker (T : ℝ≥0) :
      ouDecayKernelLp A C φ hσ_cont m t₁ T i = ouDecayKernelLp A C φ hσ_cont m t₂ T i := by
    apply Lp.ext
    filter_upwards [ouDecayKernelLp_coeFn A C φ hσ_cont m t₁ T i,
      ouDecayKernelLp_coeFn A C φ hσ_cont m t₂ T i] with τ h1 h2
    rw [h1, h2, hker_pt i τ]
  have hcoord : ouErrorCoordLp hB' A C φ hσ_cont m t₁ i =
      ouErrorCoordLp hB' A C φ hσ_cont m t₂ i := by
    have ht1 := tendsto_ouErrorCoordLp_nat hB' hA C φ hσ_cont hσ_bdd m t₁ i
    have ht2 := tendsto_ouErrorCoordLp_nat hB' hA C φ hσ_cont hσ_bdd m t₂ i
    have hseq : (fun n : ℕ ↦ hB'.wienerIntegralL2 (n : ℝ≥0)
        (ouDecayKernelLp A C φ hσ_cont m t₁ (n : ℝ≥0) i)) =
        fun n : ℕ ↦ hB'.wienerIntegralL2 (n : ℝ≥0)
          (ouDecayKernelLp A C φ hσ_cont m t₂ (n : ℝ≥0) i) :=
      funext fun n ↦ by rw [hker (n : ℝ≥0)]
    rw [hseq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  simp only [ouErrorProcess_def, hcoord]

private lemma ouErrorProcess_const_sigma_eq {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {σ : M → ℝ} {σ₀ : ℝ}
    (hσ_cont : Continuous σ) (hσ_const : ∀ m' : M, σ m' = σ₀) (m : M) (t : ℝ) :
    ouErrorProcess hB' A C φ hσ_cont m t =
      ouErrorProcess hB' A C φ hσ_cont m 0 :=
  ouErrorProcess_congr_kernel hB' hA C φ hσ_cont ⟨|σ₀|, fun m' ↦ by rw [hσ_const]⟩ m t 0
    fun i τ ↦ by simp only [ouDecayKernel_def, hσ_const]

private lemma perturbedLinearGS_const_obs_eq {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) {ω σ : M → ℝ} {ω₀ σ₀ : ℝ}
    (hσ_cont : Continuous σ) (hω_const : ∀ m' : M, ω m' = ω₀)
    (hσ_const : ∀ m' : M, σ m' = σ₀) (m : M) (t : ℝ) :
    perturbedLinearGS hB' A C φ ω hσ_cont m t =
      perturbedLinearGS hB' A C φ ω hσ_cont m 0 := by
  ext ω' i
  have hgs : linearGS A C φ ω (φ t m) = linearGS A C φ ω (φ 0 m) := by
    simp only [linearGS_def, hω_const]
  simp only [perturbedLinearGS_def, hgs, ouErrorProcess_const_sigma_eq hB' hA C φ hσ_cont
    hσ_const m t]

private lemma perturbedLinearGS_fixedPoint_eq {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ}
    (hB' : IsPreBrownianReal B' P') {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (C : EuclideanSpace ℝ (Fin N)) (φ : Flow ℝ M) (ω : M → ℝ) {σ : M → ℝ}
    (hσ_cont : Continuous σ) (hσ_bdd : ∃ B₂ : ℝ, ∀ m' : M, |σ m'| ≤ B₂)
    {m : M} (hfix : ∀ τ : ℝ, φ τ m = m) (t : ℝ) :
    perturbedLinearGS hB' A C φ ω hσ_cont m t =
      perturbedLinearGS hB' A C φ ω hσ_cont m 0 := by
  have hou := ouErrorProcess_congr_kernel hB' hA C φ hσ_cont hσ_bdd m t 0 fun i τ ↦ by
    simp only [ouDecayKernel_def, hfix]
  ext ω' i
  simp only [perturbedLinearGS_def, hou, hfix]

private lemma tendstoInDistribution_of_tendsto_abs_sub {N : ℕ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {Y₀ : Ω' → EuclideanSpace ℝ (Fin N)}
    (hX_meas : ∀ t : ℝ≥0, AEMeasurable (X t) P) (hY_meas : AEMeasurable Y₀ P')
    (hmerge : ∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin N)) ℝ,
      Tendsto (fun t : ℝ≥0 ↦ |∫ x, f (X t x) ∂P - ∫ x', f (Y₀ x') ∂P'|) atTop (𝓝 0)) :
    TendstoInDistribution X atTop Y₀ (fun _ ↦ P) P' := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX_meas hY_meas]
  intro f
  have hdiff : Tendsto (fun t : ℝ≥0 ↦ ∫ x, f (X t x) ∂P - ∫ x', f (Y₀ x') ∂P') atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hmerge f)
  simpa only [sub_add_cancel, zero_add] using
    hdiff.add (tendsto_const_nhds (x := ∫ x', f (Y₀ x') ∂P'))

/-- **Stationary weak convergence for constant `(ω, σ)` (`L1065–1073`)**: when `ω ≡ ω₀` and
`σ ≡ σ₀` are constant, `X t` converges in distribution (`TendstoInDistribution`) as `t → ∞` to
the stationary limit `Y₀ = perturbedLinearGS hB' A C φ ω hσ_cont m 0`. -/
theorem tendstoInDistribution_const_obs {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {P' : Measure Ω'}
    {B' : ℝ≥0 → Ω' → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hB' : IsPreBrownianReal B' P')
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω σ : M → ℝ} {ω₀ σ₀ : ℝ}
    (hω_cont : Continuous ω) (hσ_cont : Continuous σ)
    (hω_const : ∀ m' : M, ω m' = ω₀) (hσ_const : ∀ m' : M, σ m' = σ₀) (m : M)
    {X₀ : Ω → EuclideanSpace ℝ (Fin N)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    (hX : IsStochasticReservoirSol ℱ W P hW A C φ ω σ m X₀ X) :
    TendstoInDistribution X atTop
      (perturbedLinearGS hB' A C φ ω hσ_cont m 0) (fun _ ↦ P) P' := by
  refine tendstoInDistribution_of_tendsto_abs_sub
    (fun t ↦ ((hX.isVectorMultiItoProcess.isStronglyPredictable.stronglyAdapted t).mono
      (ℱ.le t)).aestronglyMeasurable.aemeasurable)
    (aemeasurable_const.add (aemeasurable_ouErrorProcess hB' A C φ hσ_cont m 0)) fun f ↦ ?_
  have hmerge := tendsto_abs_integral_sub_perturbedLinearGS_bcf hW_cont hB' hA C φ
    hω_cont hσ_cont ⟨|ω₀|, fun m' ↦ by rw [hω_const]⟩ ⟨|σ₀|, fun m' ↦ by rw [hσ_const]⟩
    m hX f
  have hconst (t : ℝ≥0) :
      ∫ x', f (perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ) x') ∂P' =
        ∫ x', f (perturbedLinearGS hB' A C φ ω hσ_cont m 0 x') ∂P' := by
    rw [perturbedLinearGS_const_obs_eq hB' hA C φ hσ_cont hω_const hσ_const m (t : ℝ)]
  simpa only [hconst] using hmerge

/-- **Stationary weak convergence at a fixed point (`L612`, `L1002`, `L1065–1073`)**: for
arbitrary bounded continuous `(ω, σ)`, if `m` is a fixed point of `φ`, `X t` converges in
distribution as `t → ∞` to `perturbedLinearGS hB' A C φ ω hσ_cont m 0`. -/
theorem tendstoInDistribution_fixedPoint {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {P' : Measure Ω'}
    {B' : ℝ≥0 → Ω' → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hB' : IsPreBrownianReal B' P')
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω σ : M → ℝ} (hω_cont : Continuous ω) (hσ_cont : Continuous σ)
    (hω_bdd : ∃ B₁ : ℝ, ∀ m' : M, |ω m'| ≤ B₁)
    (hσ_bdd : ∃ B₂ : ℝ, ∀ m' : M, |σ m'| ≤ B₂) {m : M} (hfix : ∀ τ : ℝ, φ τ m = m)
    {X₀ : Ω → EuclideanSpace ℝ (Fin N)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    (hX : IsStochasticReservoirSol ℱ W P hW A C φ ω σ m X₀ X) :
    TendstoInDistribution X atTop
      (perturbedLinearGS hB' A C φ ω hσ_cont m 0) (fun _ ↦ P) P' := by
  refine tendstoInDistribution_of_tendsto_abs_sub
    (fun t ↦ ((hX.isVectorMultiItoProcess.isStronglyPredictable.stronglyAdapted t).mono
      (ℱ.le t)).aestronglyMeasurable.aemeasurable)
    (aemeasurable_const.add (aemeasurable_ouErrorProcess hB' A C φ hσ_cont m 0)) fun f ↦ ?_
  have hmerge := tendsto_abs_integral_sub_perturbedLinearGS_bcf hW_cont hB' hA C φ
    hω_cont hσ_cont hω_bdd hσ_bdd m hX f
  have hconst (t : ℝ≥0) :
      ∫ x', f (perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ) x') ∂P' =
        ∫ x', f (perturbedLinearGS hB' A C φ ω hσ_cont m 0 x') ∂P' := by
    rw [perturbedLinearGS_fixedPoint_eq hB' hA C φ ω hσ_cont hσ_bdd hfix (t : ℝ)]
  simpa only [hconst] using hmerge

/-- **Stationary Ornstein–Uhlenbeck weak limit of the error `X_t - f(φ^t m)` (`L1065–1073`)**:
for any bounded continuous `ω` (even oscillating) and constant `σ ≡ σ₀`, the centered reservoir
error `X t - linearGS A C φ ω (φ^t m)` converges in distribution as `t → ∞` to the stationary
Gaussian vector `ouErrorProcess hB' A C φ hσ_cont m 0` with covariance
`stationaryOUCov A C σ₀`. -/
theorem tendstoInDistribution_sub_linearGS_const_sigma {M : Type*} [TopologicalSpace M] {N : ℕ}
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {P' : Measure Ω'}
    {B' : ℝ≥0 → Ω' → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hB' : IsPreBrownianReal B' P')
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω σ : M → ℝ} {σ₀ : ℝ}
    (hω_cont : Continuous ω) (hσ_cont : Continuous σ)
    (hω_bdd : ∃ B₁ : ℝ, ∀ m' : M, |ω m'| ≤ B₁)
    (hσ_const : ∀ m' : M, σ m' = σ₀) (m : M)
    {X₀ : Ω → EuclideanSpace ℝ (Fin N)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    (hX : IsStochasticReservoirSol ℱ W P hW A C φ ω σ m X₀ X) :
    TendstoInDistribution (fun t x ↦ X t x - linearGS A C φ ω (φ (t : ℝ) m)) atTop
      (ouErrorProcess hB' A C φ hσ_cont m 0) (fun _ ↦ P) P' := by
  have hX_meas : ∀ t : ℝ≥0,
      AEMeasurable (fun x ↦ X t x - linearGS A C φ ω (φ (t : ℝ) m)) P := fun t ↦
    (((hX.isVectorMultiItoProcess.isStronglyPredictable.stronglyAdapted t).mono
      (ℱ.le t)).aestronglyMeasurable.aemeasurable).sub aemeasurable_const
  have hY_meas : AEMeasurable (ouErrorProcess hB' A C φ hσ_cont m 0) P' :=
    aemeasurable_ouErrorProcess hB' A C φ hσ_cont m 0
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX_meas hY_meas]
  intro f
  by_cases hN : N = 0
  · subst hN
    simp only [show ∀ t x, f (X t x - linearGS A C φ ω (φ (t : ℝ) m)) = f 0 from
        fun _ _ ↦ congrArg f (Subsingleton.elim _ _),
      show ∀ x', f (ouErrorProcess hB' A C φ hσ_cont m 0 x') = f 0 from
        fun _ ↦ congrArg f (Subsingleton.elim _ _),
      integral_const, probReal_univ, one_smul]
    exact tendsto_const_nhds
  have : NeZero N := ⟨hN⟩
  have : Nonempty (Fin N) := ⟨0⟩
  let lamMin : ℝ := hA.isHermitian.minEigenvalue
  have hlam : 0 < lamMin := hA.minEigenvalue_pos
  let c₀ : ℝ := ∫ x, ‖X₀ x - linearGS A C φ ω m‖ ∂P
  let c₁ : ℝ := (N : ℝ) * (|σ₀| * ‖C‖ / √(2 * lamMin))
  have hc₀0 : 0 ≤ c₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hB₂ : ∀ m' : M, |σ m'| ≤ |σ₀| := fun m' ↦ by rw [hσ_const]
  let S_fwd : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N) := fun t x ↦ WithLp.toLp 2
    (fun i : Fin N ↦ hW.toIsPreBrownianReal.wienerIntegralL2 t
      (duhamelKernelLp A C φ hσ_cont m t i) x)
  let S_rev : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin N) := fun t x' ↦ WithLp.toLp 2
    (fun i : Fin N ↦ hB'.wienerIntegralL2 t
      (ouDecayKernelLp A C φ hσ_cont m (t : ℝ) t i) x')
  have hSfwd_meas (t : ℝ≥0) : AEMeasurable (S_fwd t) P :=
    aemeasurable_toLp_pi fun i ↦ (Lp.stronglyMeasurable _).aemeasurable
  have hSrev_meas (t : ℝ≥0) : AEMeasurable (S_rev t) P' :=
    aemeasurable_toLp_pi fun i ↦ (Lp.stronglyMeasurable _).aemeasurable
  have hmerge := tendsto_abs_integral_sub_of_coupling_bcf hlam hc₀0 hc₁0 hc₁0
    (fun _ ↦ (0 : EuclideanSpace ℝ (Fin N)))
    (fun t ↦ (hX_meas t).aestronglyMeasurable) (fun _ ↦ hY_meas) hSfwd_meas hSrev_meas
    (fun t ↦ map_duhamelStochastic_eq_map_truncatedOU
      hW.toIsPreBrownianReal hB' A C φ hσ_cont m t)
    (fun t ↦ by
      obtain ⟨_, hint, hle⟩ :=
        integral_norm_sub_duhamel_le hW_cont hA C φ hω_cont hσ_cont hω_bdd m hX t
      have heq (x : Ω) : (X t x - linearGS A C φ ω (φ (t : ℝ) m)) - (0 + S_fwd t x) =
          X t x - (linearGS A C φ ω (φ (t : ℝ) m) + S_fwd t x) := by
        ext i; simp only [zero_add, PiLp.sub_apply, PiLp.add_apply]; ring
      refine ⟨hint.congr (.of_forall fun x ↦ by dsimp only; rw [← heq x]), ?_⟩
      simp_rw [heq]; exact hle)
    (fun t ↦ by
      obtain ⟨hint, hle⟩ :=
        integral_norm_truncatedOU_sub_ouError_le hB' hA C φ ω hσ_cont hB₂ m t
      have heq (x' : Ω') : (0 + S_rev t x') - ouErrorProcess hB' A C φ hσ_cont m 0 x' =
          (linearGS A C φ ω (φ (t : ℝ) m) + S_rev t x') -
            perturbedLinearGS hB' A C φ ω hσ_cont m (t : ℝ) x' := by
        ext i
        simp only [zero_add, perturbedLinearGS_def,
          ouErrorProcess_const_sigma_eq hB' hA C φ hσ_cont hσ_const m (t : ℝ),
          PiLp.sub_apply, PiLp.add_apply]
        ring
      refine ⟨hint.congr (.of_forall fun x' ↦ by dsimp only; rw [← heq x']), ?_⟩
      simp_rw [heq]; exact hle)
    (fun t ↦ by
      obtain ⟨hint, hle⟩ := integral_norm_truncatedOU_le hB' hA C φ hσ_cont hB₂ m t
      refine ⟨hint, ?_⟩
      simpa only [norm_zero, zero_add] using hle)
    f
  have hdiff : Tendsto (fun t : ℝ≥0 ↦
      ∫ x, f (X t x - linearGS A C φ ω (φ (t : ℝ) m)) ∂P -
        ∫ x', f (ouErrorProcess hB' A C φ hσ_cont m 0 x') ∂P')
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hmerge)
  simpa only [sub_add_cancel, zero_add] using hdiff.add
    (tendsto_const_nhds (x := ∫ x', f (ouErrorProcess hB' A C φ hσ_cont m 0 x') ∂P'))

end StationaryOUAndLyapunov

/-! ### 3. Non-Vacuity Witness on `SingleWienerSpace` -/

section NonVacuity

/-- **Non-vacuity check for Section 7**: on the canonical single-coordinate Wiener space
`SingleWienerSpace` (`stdWienerInfinitePi`, `singleWienerFiltration`, `gluedWienerProcess`),
with `N = 1`, `A = 1`, `C = ![1]`, `M = Unit`, `φ = Flow.id ℝ Unit`, `ω ≡ 1`, `σ ≡ 1`,
`X₀ = 0`, all existence, uniqueness, stochastic Duhamel, Gaussian law, stationary OU limit,
and Lyapunov covariance hypotheses are jointly satisfied. -/
theorem stochasticReservoirSol_nonempty_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (C : EuclideanSpace ℝ (Fin 1)) (φ : Flow ℝ Unit)
      (ω σ : Unit → ℝ) (_ : Continuous ω) (hσ_cont : Continuous σ)
      (X₀ : Ω → EuclideanSpace ℝ (Fin 1)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)),
      (∀ᵐ ω' ∂P, Continuous fun t ↦ W t ω') ∧ A.PosDef ∧
      (∃ B₁ : ℝ, ∀ m', |ω m'| ≤ B₁) ∧ (∃ B₂ : ℝ, ∀ m', |σ m'| ≤ B₂) ∧
      StronglyMeasurable[ℱ 0] X₀ ∧ MemLp X₀ 2 P ∧
      IsStochasticReservoirSol ℱ W P hW A C φ ω σ () X₀ X ∧
      HasGaussianLaw (ouErrorProcess hW.toIsPreBrownianReal A C φ hσ_cont () 0) P ∧
      ouErrorCov A C φ σ () 0 = stationaryOUCov A C 1 ∧
      A * stationaryOUCov A C 1 + stationaryOUCov A C 1 * Aᵀ =
        (1 : ℝ) ^ 2 • Matrix.vecMulVec C.ofLp C.ofLp ∧
      TendstoInDistribution X atTop
        (perturbedLinearGS hW.toIsPreBrownianReal A C φ ω hσ_cont () 0) (fun _ ↦ P) P := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let C : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let φ : Flow ℝ Unit := Flow.id ℝ Unit; let ω : Unit → ℝ := fun _ ↦ 1
  let σ : Unit → ℝ := fun _ ↦ 1; let X₀ : SingleWienerSpace → EuclideanSpace ℝ (Fin 1) := 0
  let hW := isFilteredPreBrownianReal_singleGluedWiener
  let X := stochasticReservoirSol singleWienerFiltration gluedWienerProcess stdWienerInfinitePi
    hW A C φ ω σ () X₀
  have hW_cont : ∀ᵐ ω' ∂stdWienerInfinitePi, Continuous fun t ↦ gluedWienerProcess t ω' :=
    Eventually.of_forall continuous_gluedWienerProcess
  have hA : A.PosDef := Matrix.PosDef.one
  have hω_bdd : ∃ B₁ : ℝ, ∀ m', |ω m'| ≤ B₁ := ⟨1, fun _ ↦ by norm_num [ω]⟩
  have hσ_bdd : ∃ B₂ : ℝ, ∀ m', |σ m'| ≤ B₂ := ⟨1, fun _ ↦ by norm_num [σ]⟩
  have hω_cont : Continuous ω := continuous_const; have hσ_cont : Continuous σ := continuous_const
  have hX : IsStochasticReservoirSol singleWienerFiltration gluedWienerProcess
      stdWienerInfinitePi hW A C φ ω σ () X₀ X :=
    isStochasticReservoirSol_stochasticReservoirSol hW_cont A C φ hω_cont hσ_cont ()
      stronglyMeasurable_zero MemLp.zero
  have hgauss := hasGaussianLaw_ouErrorProcess hW.toIsPreBrownianReal hA C φ hσ_cont hσ_bdd () 0
  have hcov := ouErrorCov_const_eq A C φ (σ := σ) (σ₀ := 1) (fun _ ↦ rfl) () 0
  have hlyap := stationaryOUCov_lyapunov_eq hA C 1
  have hdist := tendstoInDistribution_const_obs hW_cont hW.toIsPreBrownianReal hA C φ
    hω_cont hσ_cont (fun _ ↦ rfl) (fun _ ↦ rfl) () hX
  exact ⟨SingleWienerSpace, inferInstance, singleWienerFiltration, stdWienerInfinitePi,
    inferInstance, gluedWienerProcess, hW, A, C, φ, ω, σ, hω_cont, hσ_cont,
    X₀, X, hW_cont, hA, hω_bdd, hσ_bdd, stronglyMeasurable_zero, MemLp.zero,
    hX, hgauss, hcov, hlyap, hdist⟩

end NonVacuity

end Papers.arxiv_2211_09515
