module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09411.GaussianWienerSeries
public import Papers.arxiv_2201_09411.IndexFunctions
public import Papers.arxiv_2201_09411.ModalSarFlow
public import Papers.arxiv_2201_09411.SingularShowalter
public import Papers.arxiv_2201_09411.StochasticFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.ODE.Gronwall

/-!
# Hilbert-Space Mild Solution, Gaussian Law, Bias-Variance Decomposition, and Source Conditions

Formalizes Proposition 1, the Hilbert-space modal decomposition, the
bias-variance decomposition, the total variance trace
bound and asymptotic decay, and the range-type source
condition bound for Ye Zhang and Chuchu Chen,
*Stochastic asymptotical regularization for linear inverse problems* (`arXiv:2201.09411v1`,
`ChenZhang.tex`), under standard Lean axioms:

1. **Hilbert-space mild SAR solution**: `sarNoiseL2`, `sarRawNoiseL2`, and `sarMildSolutionL2`,
   initial condition, pathwise `L²(P)` uniqueness (`IsHilbertSarMildSolution`), and modal
   projection onto `modalSarL2`.
2. **Gaussian law, mean, and covariance operator**: Bochner mean `showalterMean`, Gaussian law
   `hasGaussianLaw_sarMildSolutionL2` on separable Hilbert spaces, and centered covariance
   operator quadratic/bilinear formula.
3. **Trace-class variance bounds and decay**: Hilbert-Schmidt trace bound
   `𝔼‖x^δ(t) - 𝔼x^δ(t)‖² ≤ (1/2) ‖f‖_∞² tr(Q (A*A)⁻¹)`, lower bound for nonincreasing `f`,
   and dominated-convergence decay as `t → ∞` when `f(t) → 0`.
4. **Bias-variance decomposition, MSE estimate, and source condition**: exact orthogonal
   splitting `𝔼‖x^δ(t) - x†‖² = ‖𝔼x^δ(t) - x†‖² + 𝔼‖x^δ(t) - 𝔼x^δ(t)‖²`, residual MSE
   decomposition `𝔼‖A x^δ(t) - yδ‖²`, and `HasSourceCondition` spectral decay bound.

## Main declarations

* `Papers.arxiv_2201_09411.sarNoiseL2`, `Papers.arxiv_2201_09411.sarRawNoiseL2`,
  `Papers.arxiv_2201_09411.sarMildSolutionL2`,
  `Papers.arxiv_2201_09411.IsHilbertSarMildSolution`,
  `Papers.arxiv_2201_09411.isHilbertSarMildSolution_sarMildSolutionL2`,
  `Papers.arxiv_2201_09411.eq_sarMildSolutionL2_of_isHilbertSarMildSolution`
* `Papers.arxiv_2201_09411.integral_sarMildSolutionL2`,
  `Papers.arxiv_2201_09411.hasGaussianLaw_sarMildSolutionL2`,
  `Papers.arxiv_2201_09411.inner_centeredCovarianceOperator_sarMildSolutionL2`
* `Papers.arxiv_2201_09411.integral_norm_sarNoiseL2_sq`,
  `Papers.arxiv_2201_09411.integral_norm_sarNoiseL2_sq_le_half_invGramTrace`,
  `Papers.arxiv_2201_09411.tendsto_integral_norm_sarNoiseL2_sq_atTop`
* `Papers.arxiv_2201_09411.bias_variance_decomposition_sarMildSolutionL2`,
  `Papers.arxiv_2201_09411.integral_norm_sarMildSolutionL2_sub_sq_le`,
  `Papers.arxiv_2201_09411.integral_norm_apply_sarMildSolutionL2_sub_sq`,
  `Papers.arxiv_2201_09411.HasSourceCondition`,
  `Papers.arxiv_2201_09411.HasSourceCondition.norm_exp_neg_smul_gramOp_le`
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2201_09411

/-! ### 1. Hilbert-Space Mild SAR Solution and Uniqueness -/

section HilbertMildDefinitions

variable {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma orthonormal_coe_basis {A : X →L[ℝ] Y}
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) :
    Orthonormal ℝ (fun j : ℕ ↦ (u j : X)) :=
  (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ.subtypeₗᵢ.orthonormal_comp_iff.mpr u.orthonormal

/-- Hilbert-space stochastic convolution `∫_0^t exp(-(t - s) A* A) f(s) dB_s` in `Lp X 2 P`. -/
noncomputable def sarNoiseL2 {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (t : ℝ≥0) : Lp X 2 P :=
  hilbertWienerSeriesL2 hβ (fun j ↦ (u j : X)) t
    (fun j ↦ modalSarIntegrand (lam j) (q j) f t)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem sarNoiseL2_def {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (t : ℝ≥0) :
    sarNoiseL2 hβ u lam q f t =
      hilbertWienerSeriesL2 hβ (fun j ↦ (u j : X)) t
        (fun j ↦ modalSarIntegrand (lam j) (q j) f t) := by rfl

omit [CompleteSpace X] [CompleteSpace Y] in
@[simp]
theorem sarNoiseL2_zero {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) :
    sarNoiseL2 hβ u lam q f 0 = 0 := by
  rw [sarNoiseL2_def, hilbertWienerSeriesL2_horizon_zero]

/-- Raw Hilbert-space stochastic integral `∫_0^t f(s) dB_s` in `Lp X 2 P`. -/
noncomputable def sarRawNoiseL2 {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ)
    (f : ℝ → ℝ) (t : ℝ≥0) : Lp X 2 P :=
  hilbertWienerSeriesL2 hβ (fun j ↦ (u j : X)) t
    (fun j ↦ modalNoiseIntegrand (q j) f t)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem sarRawNoiseL2_def {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ)
    (f : ℝ → ℝ) (t : ℝ≥0) :
    sarRawNoiseL2 hβ u q f t =
      hilbertWienerSeriesL2 hβ (fun j ↦ (u j : X)) t
        (fun j ↦ modalNoiseIntegrand (q j) f t) := by rfl

omit [CompleteSpace X] [CompleteSpace Y] in
@[simp]
theorem sarRawNoiseL2_zero {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ)
    (f : ℝ → ℝ) :
    sarRawNoiseL2 hβ u q f 0 = 0 := by
  rw [sarRawNoiseL2_def, hilbertWienerSeriesL2_horizon_zero]

/-- Hilbert-space mild solution `x^δ(t)` of Stochastic Asymptotical Regularization in `Lp X 2 P`:
`showalterMean A x₀ yδ t + ∫_0^t exp(-(t - s) A* A) f(s) dB_s`. -/
noncomputable def sarMildSolutionL2 (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (t : ℝ≥0) : Lp X 2 P :=
  let _ := hβ.isProbabilityMeasure
  Lp.const 2 P (showalterMean A x₀ yδ t) + sarNoiseL2 hβ u lam q f t

theorem sarMildSolutionL2_def (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (t : ℝ≥0) :
    sarMildSolutionL2 A x₀ yδ hβ u lam q f t =
      let _ := hβ.isProbabilityMeasure
      Lp.const 2 P (showalterMean A x₀ yδ t) + sarNoiseL2 hβ u lam q f t := by rfl

@[simp]
theorem sarMildSolutionL2_zero (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) :
    sarMildSolutionL2 A x₀ yδ hβ u lam q f 0 =
      let _ := hβ.isProbabilityMeasure
      Lp.const 2 P x₀ := by
  have := hβ.isProbabilityMeasure
  rw [sarMildSolutionL2_def, sarNoiseL2_zero, add_zero, NNReal.coe_zero, showalterMean_zero]

theorem coeFn_sarMildSolutionL2 (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (t : ℝ≥0) :
    (sarMildSolutionL2 A x₀ yδ hβ u lam q f t : Ω → X) =ᵐ[P]
      fun ω ↦ showalterMean A x₀ yδ t + (sarNoiseL2 hβ u lam q f t) ω := by
  have := hβ.isProbabilityMeasure
  rw [sarMildSolutionL2_def]
  filter_upwards [Lp.coeFn_add (Lp.const 2 P (showalterMean A x₀ yδ t))
    (sarNoiseL2 hβ u lam q f t),
    Lp.coeFn_const 2 P (showalterMean A x₀ yδ t)] with ω hadd hconst
  rw [hadd, Pi.add_apply, hconst]
  rfl

/-- Summability of squared `L²(timeMeasure t)` norms of `modalSarIntegrand` under
`SummableInvGramTrace lam q` and `IsBoundedAuxFun f`. -/
theorem summable_norm_modalSarIntegrand_sq {lam q : ℕ → ℝ} (hlam : ∀ j, 0 < lam j)
    (hq : ∀ j, 0 ≤ q j) (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ}
    (hf : IsBoundedAuxFun f) (t : ℝ≥0) :
    Summable fun j : ℕ ↦ ‖modalSarIntegrand (lam j) (q j) f t‖ ^ 2 := by
  rw [summableInvGramTrace_def] at htr
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
    ((htr.mul_right ((auxSupNorm f) ^ 2)).div_const 2)
  refine (norm_modalSarIntegrand_sq_le_div (hlam j) (hq j) hf t).trans_eq ?_
  ring

/-- Modal coordinate projection of `sarMildSolutionL2` onto `u j` equals `modalSarL2`
`P`-almost everywhere. -/
theorem inner_sarMildSolutionL2_ae {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) (x₀ : X) (yδ : Y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (t : ℝ≥0) (j : ℕ) :
    (fun ω ↦ ⟪(sarMildSolutionL2 A x₀ yδ hβ u lam q f t) ω, (u j : X)⟫_ℝ) =ᵐ[P]
      (modalSarL2 (hβ.isPreBrownian j) (lam j) (q j)
        ⟪x₀, (u j : X)⟫_ℝ ⟪yδ, v j⟫_ℝ f t : Ω → ℝ) := by
  have hsum := summable_norm_modalSarIntegrand_sq hA.lam_pos hq htr hf t
  filter_upwards [coeFn_sarMildSolutionL2 A x₀ yδ hβ u lam q f t,
    inner_hilbertWienerSeriesL2_ae hβ (orthonormal_coe_basis u) t hsum j,
    coeFn_modalSarL2 (hβ.isPreBrownian j) (lam j) (q j)
      ⟪x₀, (u j : X)⟫_ℝ ⟪yδ, v j⟫_ℝ f t] with ω hsol hwiener hmod
  rw [hsol, inner_add_left, inner_u_showalterMean hA x₀ yδ t j, sarNoiseL2_def, hwiener, hmod,
    modalSarMean_def]

private lemma summable_norm_modalNoiseIntegrand_sq {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j)
    (hq_sum : Summable q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (t : ℝ≥0) :
    Summable fun j : ℕ ↦ ‖modalNoiseIntegrand (q j) f t‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
    (hq_sum.mul_right ((auxSupNorm f) ^ 2 * (t : ℝ)))
  refine (norm_modalNoiseIntegrand_sq_le (hq j) hf t).trans_eq ?_
  ring

private lemma inner_hilbertWienerTermL2_cross_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hβ : IsIndepBrownianFamily β P) {e : ℕ → E}
    (he : Orthonormal ℝ e) (t₁ t₂ : ℝ≥0) (g₁ : ℕ → Lp ℝ 2 (timeMeasure t₁))
    (g₂ : ℕ → Lp ℝ 2 (timeMeasure t₂)) {i j : ℕ} (hij : i ≠ j) :
    ⟪hilbertWienerTermL2 hβ e t₁ g₁ i, hilbertWienerTermL2 hβ e t₂ g₂ j⟫_ℝ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_hilbertWienerTermL2 hβ e t₁ g₁ i,
    coeFn_hilbertWienerTermL2 hβ e t₂ g₂ j] with ω h1 h2
  rw [h1, h2]
  simp only [Pi.zero_apply, real_inner_smul_left, real_inner_smul_right,
    he.inner_eq_zero hij, mul_zero]

private lemma abs_exp_neg_mul_sub_exp_neg_mul_le {c s₁ s₂ : ℝ} (hc : 0 ≤ c)
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    |Real.exp (-c * s₁) - Real.exp (-c * s₂)| ≤ c * |s₁ - s₂| := by
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-c * u)) (-c * Real.exp (-c * s))
        (Set.Ici 0) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -c * u) (-c) s := by
      simpa using (hasDerivAt_id s).const_mul (-c)
    exact ((Real.hasDerivAt_exp _).comp s hlin).congr_deriv (by ring) |>.hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Ici (0 : ℝ), ‖-c * Real.exp (-c * s)‖ ≤ c := fun s hs ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hc, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp hs])
    exact mul_le_of_le_one_right hc hexp
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Set.mem_Ici.mpr hs₂) (Set.mem_Ici.mpr hs₁)
  simpa only [Real.norm_eq_abs] using h

private lemma continuous_sarNoiseL2 {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) :
    Continuous (sarNoiseL2 hβ u lam q f) := by
  have := hβ.isProbabilityMeasure
  have hq_sum : Summable q :=
    summable_q_of_summableInvGramTrace hA.lam_pos hA.lam_antitone hq htr
  rw [continuous_iff_continuousAt]
  intro t₀
  let T : ℝ≥0 := t₀ + 1
  have ht₀T : t₀ ≤ T := le_self_add
  let C : ℝ := (∑' j, q j) * (auxSupNorm f) ^ 2
  let bound : ℝ≥0 → ℝ := fun t ↦ Real.sqrt (C * (2 * |(t : ℝ) - (t₀ : ℝ)| +
    2 * (T : ℝ) * ((lam 0) ^ 2 * |(t : ℝ) - (t₀ : ℝ)|) ^ 2 *
      Real.exp (2 * (lam 0) ^ 2 * (T : ℝ))))
  have hbound_tend : Tendsto bound (𝓝 t₀) (𝓝 0) := by
    have hc : Continuous bound := by dsimp only [bound]; fun_prop
    simpa [bound] using hc.tendsto t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hbound_tend
  filter_upwards [isOpen_Iio.mem_nhds (lt_add_of_pos_right t₀ zero_lt_one)] with t (ht : t < T)
  have htT : t ≤ T := ht.le
  rw [Real.norm_of_nonneg (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  let Z : ℝ≥0 → ℕ → Lp X 2 P := fun r j ↦
    hilbertWienerTermL2 hβ (fun k ↦ (u k : X)) r
      (fun k ↦ modalSarIntegrand (lam k) (q k) f r) j
  have hsum_t : HasSum (Z t) (sarNoiseL2 hβ u lam q f t) := by
    rw [sarNoiseL2_def]
    exact hasSum_hilbertWienerTermL2 hβ (orthonormal_coe_basis u) t
      (summable_norm_modalSarIntegrand_sq hA.lam_pos hq htr hf t)
  have hsum_t₀ : HasSum (Z t₀) (sarNoiseL2 hβ u lam q f t₀) := by
    rw [sarNoiseL2_def]
    exact hasSum_hilbertWienerTermL2 hβ (orthonormal_coe_basis u) t₀
      (summable_norm_modalSarIntegrand_sq hA.lam_pos hq htr hf t₀)
  have hsum_sub : HasSum (fun j ↦ Z t j - Z t₀ j)
      (sarNoiseL2 hβ u lam q f t - sarNoiseL2 hβ u lam q f t₀) := hsum_t.sub hsum_t₀
  have horth : Pairwise fun i j ↦ ⟪Z t i - Z t₀ i, Z t j - Z t₀ j⟫_ℝ = 0 := by
    intro i j hij
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_hilbertWienerTermL2_cross_eq_zero hβ (orthonormal_coe_basis u) t t _ _ hij,
      inner_hilbertWienerTermL2_cross_eq_zero hβ (orthonormal_coe_basis u) t t₀ _ _ hij,
      inner_hilbertWienerTermL2_cross_eq_zero hβ (orthonormal_coe_basis u) t₀ t _ _ hij,
      inner_hilbertWienerTermL2_cross_eq_zero hβ (orthonormal_coe_basis u) t₀ t₀ _ _ hij]
    ring
  have hsq_sum := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth hsum_sub
  let factor : ℝ := (auxSupNorm f) ^ 2 * (2 * |(t : ℝ) - (t₀ : ℝ)| +
    2 * (T : ℝ) * ((lam 0) ^ 2 * |(t : ℝ) - (t₀ : ℝ)|) ^ 2 *
      Real.exp (2 * (lam 0) ^ 2 * (T : ℝ)))
  have hterm_le (j : ℕ) : ‖Z t j - Z t₀ j‖ ^ 2 ≤ q j * factor := by
    let L := ContinuousLinearMap.toSpanSingleton ℝ (u j : X)
    let W₁ := (hβ.isPreBrownian j).wienerIntegralL2 t (modalSarIntegrand (lam j) (q j) f t)
    let W₂ := (hβ.isPreBrownian j).wienerIntegralL2 t₀ (modalSarIntegrand (lam j) (q j) f t₀)
    have hZ_eq : Z t j - Z t₀ j = L.compLpL 2 P (W₁ - W₂) := by
      dsimp only [Z, L, W₁, W₂]
      rw [hilbertWienerTermL2_def, hilbertWienerTermL2_def]
      exact (map_sub (L.compLpL 2 P) _ _).symm
    have hnorm_L : ‖L.compLpL 2 P (W₁ - W₂)‖ ≤ ‖W₁ - W₂‖ := by
      calc ‖L.compLpL 2 P (W₁ - W₂)‖
          ≤ ‖L.compLpL 2 P‖ * ‖W₁ - W₂‖ := (L.compLpL 2 P).le_opNorm (W₁ - W₂)
        _ ≤ ‖L‖ * ‖W₁ - W₂‖ := mul_le_mul_of_nonneg_right (L.norm_compLpL_le) (norm_nonneg _)
        _ = ‖W₁ - W₂‖ := by
          rw [ContinuousLinearMap.norm_toSpanSingleton, (orthonormal_coe_basis u).1 j, one_mul]
    have hsq_le : ‖Z t j - Z t₀ j‖ ^ 2 ≤ ‖W₁ - W₂‖ ^ 2 := by
      rw [hZ_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_L 2
    have hwiener := norm_wienerIntegralL2_modalSarIntegrand_sub_sq_le
      (hβ.isPreBrownian j) (lam j) (q j) f htT ht₀T
    have hlam_sq : (lam j) ^ 2 ≤ (lam 0) ^ 2 :=
      pow_le_pow_left₀ (hA.lam_pos j).le (hA.lam_antitone (Nat.zero_le j)) 2
    have hexp_diff :
        (Real.exp (-(lam j) ^ 2 * (t : ℝ)) - Real.exp (-(lam j) ^ 2 * (t₀ : ℝ))) ^ 2 ≤
          ((lam 0) ^ 2 * |(t : ℝ) - (t₀ : ℝ)|) ^ 2 := by
      rw [← sq_abs (Real.exp (-(lam j) ^ 2 * (t : ℝ)) - Real.exp (-(lam j) ^ 2 * (t₀ : ℝ)))]
      have hlip := (abs_exp_neg_mul_sub_exp_neg_mul_le (sq_nonneg (lam j))
        t.coe_nonneg t₀.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right hlam_sq (abs_nonneg _))
      exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
    have hexp_T : Real.exp (2 * (lam j) ^ 2 * (T : ℝ)) ≤
        Real.exp (2 * (lam 0) ^ 2 * (T : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      gcongr
    have hq_sq : |Real.sqrt (q j)| ^ 2 = q j := by
      rw [sq_abs, Real.sq_sqrt (hq j)]
    refine hsq_le.trans (hwiener.trans ?_)
    rw [hq_sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hq j)
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hmul_le :
        2 * (T : ℝ) *
            (Real.exp (-(lam j) ^ 2 * (t : ℝ)) - Real.exp (-(lam j) ^ 2 * (t₀ : ℝ))) ^ 2 *
            Real.exp (2 * (lam j) ^ 2 * (T : ℝ)) ≤
          2 * (T : ℝ) * ((lam 0) ^ 2 * |(t : ℝ) - (t₀ : ℝ)|) ^ 2 *
            Real.exp (2 * (lam 0) ^ 2 * (T : ℝ)) := by
      gcongr
    linarith
  have hsum_bound : Summable fun j ↦ q j * factor := hq_sum.mul_right factor
  calc ‖sarNoiseL2 hβ u lam q f t - sarNoiseL2 hβ u lam q f t₀‖ ^ 2
      = ∑' j : ℕ, ‖Z t j - Z t₀ j‖ ^ 2 := hsq_sum.tsum_eq.symm
    _ ≤ ∑' j : ℕ, q j * factor := Summable.tsum_le_tsum hterm_le hsq_sum.summable hsum_bound
    _ = C * (2 * |(t : ℝ) - (t₀ : ℝ)| +
          2 * (T : ℝ) * ((lam 0) ^ 2 * |(t : ℝ) - (t₀ : ℝ)|) ^ 2 *
            Real.exp (2 * (lam 0) ^ 2 * (T : ℝ))) := by
        rw [tsum_mul_right]
        dsimp only [C, factor]
        ring

private lemma compLpL_lpConst {Ω' E F : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (c : E) :
    T.compLpL 2 P' (Lp.const 2 P' c) = Lp.const 2 P' (T c) := by
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL T (Lp.const 2 P' c),
    Lp.coeFn_const 2 P' c, Lp.coeFn_const 2 P' (T c)] with ω h1 h2 h3
  rw [h1, h2, h3]
  rfl

private lemma compLpL_compLpL {Ω' E F G : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T₁ : F →L[ℝ] G) (T₂ : E →L[ℝ] F) (z : Lp E 2 P') :
    T₁.compLpL 2 P' (T₂.compLpL 2 P' z) = (T₁ ∘L T₂).compLpL 2 P' z := by
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL T₁ (T₂.compLpL 2 P' z),
    ContinuousLinearMap.coeFn_compLpL T₂ z,
    ContinuousLinearMap.coeFn_compLpL (T₁ ∘L T₂) z] with ω h1 h2 h3
  rw [h1, h2, h3]
  rfl

private lemma hilbertWienerTermL2_modalSarIntegrand_fubini {A : X →L[ℝ] Y}
    (hβ : IsIndepBrownianFamily β P)
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (f : ℝ → ℝ) (t : ℝ≥0) (j : ℕ) :
    hilbertWienerTermL2 hβ (fun k ↦ (u k : X)) t
        (fun k ↦ modalSarIntegrand (lam k) (q k) f t) j =
      -(∫ s in (0 : ℝ)..(t : ℝ),
          (A.gramOp.compLpL 2 P) (hilbertWienerTermL2 hβ (fun k ↦ (u k : X)) s.toNNReal
            (fun k ↦ modalSarIntegrand (lam k) (q k) f s.toNNReal) j)) +
        hilbertWienerTermL2 hβ (fun k ↦ (u k : X)) t
          (fun k ↦ modalNoiseIntegrand (q k) f t) j := by
  have := hβ.isProbabilityMeasure
  let L0 : ℝ →L[ℝ] X := ContinuousLinearMap.toSpanSingleton ℝ (u j : X)
  let L : Lp ℝ 2 P →L[ℝ] Lp X 2 P := L0.compLpL 2 P
  let W : ℝ≥0 → Lp ℝ 2 P := fun r ↦
    (hβ.isPreBrownian j).wienerIntegralL2 r (modalSarIntegrand (lam j) (q j) f r)
  have hgram_term (w : Lp ℝ 2 P) :
      (A.gramOp.compLpL 2 P) (L w) = L ((lam j) ^ 2 • w) := by
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLpL A.gramOp (L w),
      ContinuousLinearMap.coeFn_compLpL L0 w,
      ContinuousLinearMap.coeFn_compLpL L0 ((lam j) ^ 2 • w),
      Lp.coeFn_smul ((lam j) ^ 2) w] with ω h1 h2 h3 h4
    change (A.gramOp.compLpL 2 P (L0.compLpL 2 P w)) ω =
      (L0.compLpL 2 P ((lam j) ^ 2 • w)) ω
    rw [h1, h2, h3, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.toSpanSingleton_apply, map_smul, gramOp_apply_u hA j, h4,
      Pi.smul_apply, smul_eq_mul, smul_smul, mul_comm]
  have hW_int : IntervalIntegrable (fun s : ℝ ↦ (lam j) ^ 2 • W s.toNNReal) volume 0 (t : ℝ) :=
    (((continuous_wienerIntegralL2_modalSarIntegrand (hβ.isPreBrownian j) (lam j) (q j) f).comp
      continuous_real_toNNReal).const_smul ((lam j) ^ 2)).intervalIntegrable 0 (t : ℝ)
  have hint_eq : (∫ s in (0 : ℝ)..(t : ℝ),
      (A.gramOp.compLpL 2 P) (hilbertWienerTermL2 hβ (fun k ↦ (u k : X)) s.toNNReal
        (fun k ↦ modalSarIntegrand (lam k) (q k) f s.toNNReal) j)) =
      L ((lam j) ^ 2 • ∫ s in (0 : ℝ)..(t : ℝ), W s.toNNReal) := by
    have hcongr : (∫ s in (0 : ℝ)..(t : ℝ),
        (A.gramOp.compLpL 2 P) (hilbertWienerTermL2 hβ (fun k ↦ (u k : X)) s.toNNReal
          (fun k ↦ modalSarIntegrand (lam k) (q k) f s.toNNReal) j)) =
        ∫ s in (0 : ℝ)..(t : ℝ), L ((lam j) ^ 2 • W s.toNNReal) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hilbertWienerTermL2_def]
      exact hgram_term (W s.toNNReal)
    rw [hcongr, L.intervalIntegral_comp_comm hW_int, intervalIntegral.integral_smul]
  have hfub := modalSarIntegrand_stochastic_fubini (hβ.isPreBrownian j) (lam j) (q j) f t
  have hL_fub := congrArg L hfub
  rw [map_add, map_neg] at hL_fub
  rw [hilbertWienerTermL2_def, hilbertWienerTermL2_def]
  change L (W t) = -(∫ s in (0 : ℝ)..(t : ℝ),
      (A.gramOp.compLpL 2 P) (hilbertWienerTermL2 hβ (fun k ↦ (u k : X)) s.toNNReal
        (fun k ↦ modalSarIntegrand (lam k) (q k) f s.toNNReal) j)) +
    L ((hβ.isPreBrownian j).wienerIntegralL2 t (modalNoiseIntegrand (q j) f t))
  rw [hint_eq]
  exact hL_fub

private lemma sarNoiseL2_stochastic_fubini {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (t : ℝ≥0) :
    sarNoiseL2 hβ u lam q f t =
      -(∫ s in (0 : ℝ)..(t : ℝ),
          (A.gramOp.compLpL 2 P) (sarNoiseL2 hβ u lam q f s.toNNReal)) +
        sarRawNoiseL2 hβ u q f t := by
  have := hβ.isProbabilityMeasure
  have hq_sum : Summable q :=
    summable_q_of_summableInvGramTrace hA.lam_pos hA.lam_antitone hq htr
  let term : ℝ≥0 → ℕ → Lp X 2 P := fun r j ↦
    hilbertWienerTermL2 hβ (fun k ↦ (u k : X)) r (fun k ↦ modalSarIntegrand (lam k) (q k) f r) j
  let S_N : ℕ → ℝ≥0 → Lp X 2 P := fun N r ↦ ∑ j ∈ Finset.range N, term r j
  let rawTerm : ℕ → Lp X 2 P := fun j ↦
    hilbertWienerTermL2 hβ (fun k ↦ (u k : X)) t (fun k ↦ modalNoiseIntegrand (q k) f t) j
  let R_N : ℕ → Lp X 2 P := fun N ↦ ∑ j ∈ Finset.range N, rawTerm j
  have hcont_term (j : ℕ) : Continuous fun s : ℝ ↦ (A.gramOp.compLpL 2 P) (term s.toNNReal j) := by
    let L := (ContinuousLinearMap.toSpanSingleton ℝ (u j : X)).compLpL 2 P
    let W : ℝ≥0 → Lp ℝ 2 P := fun r ↦
      (hβ.isPreBrownian j).wienerIntegralL2 r (modalSarIntegrand (lam j) (q j) f r)
    have hcont_w : Continuous fun s : ℝ ↦ W s.toNNReal :=
      (continuous_wienerIntegralL2_modalSarIntegrand (hβ.isPreBrownian j) (lam j) (q j) f).comp
        continuous_real_toNNReal
    have hterm_eq : (fun s : ℝ ↦ (A.gramOp.compLpL 2 P) (term s.toNNReal j)) =
        fun s : ℝ ↦ ((A.gramOp.compLpL 2 P).comp L) (W s.toNNReal) := funext fun s ↦ by
      dsimp only [term, L, W]
      rw [hilbertWienerTermL2_def]
      rfl
    rw [hterm_eq]
    exact ((A.gramOp.compLpL 2 P).comp L).continuous.comp hcont_w
  have hfin (N : ℕ) : S_N N t =
      -(∫ s in (0 : ℝ)..(t : ℝ), (A.gramOp.compLpL 2 P) (S_N N s.toNNReal)) + R_N N := by
    have hsum_terms : S_N N t = ∑ j ∈ Finset.range N,
        (-(∫ s in (0 : ℝ)..(t : ℝ), (A.gramOp.compLpL 2 P) (term s.toNNReal j)) +
          rawTerm j) :=
      Finset.sum_congr rfl fun j _ ↦ hilbertWienerTermL2_modalSarIntegrand_fubini hβ hA f t j
    rw [hsum_terms, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← intervalIntegral.integral_finsetSum fun j _ ↦ (hcont_term j).intervalIntegrable 0 (t : ℝ)]
    congr 2
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact (map_sum (A.gramOp.compLpL 2 P) (fun j ↦ term s.toNNReal j) (Finset.range N)).symm
  have hS_tend : Tendsto (fun N : ℕ ↦ S_N N t) atTop (𝓝 (sarNoiseL2 hβ u lam q f t)) := by
    rw [sarNoiseL2_def]
    exact tendsto_sum_hilbertWienerTermL2 hβ (orthonormal_coe_basis u) t
      (summable_norm_modalSarIntegrand_sq hA.lam_pos hq htr hf t)
  have hR_tend : Tendsto R_N atTop (𝓝 (sarRawNoiseL2 hβ u q f t)) := by
    rw [sarRawNoiseL2_def]
    exact tendsto_sum_hilbertWienerTermL2 hβ (orthonormal_coe_basis u) t
      (summable_norm_modalNoiseIntegrand_sq hq hq_sum hf t)
  let tail : ℕ → ℝ := fun N ↦ invGramTrace lam q - ∑ j ∈ Finset.range N, q j / (lam j) ^ 2
  have htr_sum : Summable fun j : ℕ ↦ q j / (lam j) ^ 2 :=
    (summableInvGramTrace_def lam q).mp htr
  have htail_sq (r : ℝ≥0) (N : ℕ) :
      ‖sarNoiseL2 hβ u lam q f r - S_N N r‖ ^ 2 ≤ ((auxSupNorm f) ^ 2 / 2) * tail N := by
    have hM_tend : Tendsto (fun M : ℕ ↦ ‖S_N M r - S_N N r‖ ^ 2) atTop
        (𝓝 (‖sarNoiseL2 hβ u lam q f r - S_N N r‖ ^ 2)) := by
      have h1 : Tendsto (fun M : ℕ ↦ S_N M r) atTop (𝓝 (sarNoiseL2 hβ u lam q f r)) := by
        rw [sarNoiseL2_def]
        exact tendsto_sum_hilbertWienerTermL2 hβ (orthonormal_coe_basis u) r
          (summable_norm_modalSarIntegrand_sq hA.lam_pos hq htr hf r)
      exact ((h1.sub_const (S_N N r)).norm.pow 2)
    refine le_of_tendsto hM_tend (eventually_atTop.mpr ⟨N, fun M hNM ↦ ?_⟩)
    have hdiff : S_N M r - S_N N r = ∑ j ∈ Finset.Ico N M, term r j :=
      (Finset.sum_Ico_eq_sub (fun j ↦ term r j) hNM).symm
    have horth : (↑(Finset.Ico N M) : Set ℕ).Pairwise fun i j ↦ ⟪term r i, term r j⟫_ℝ = 0 :=
      fun _ _ _ _ hij ↦ inner_hilbertWienerTermL2_eq_zero_of_ne hβ (fun k ↦ (u k : X)) r _ _ hij
    rw [hdiff, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero horth]
    have hle_sum : ∑ j ∈ Finset.Ico N M, ‖term r j‖ ^ 2 ≤
        ∑ j ∈ Finset.Ico N M, ((auxSupNorm f) ^ 2 / 2) * (q j / (lam j) ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_hilbertWienerTermL2_sq hβ (orthonormal_coe_basis u) r]
      refine (norm_modalSarIntegrand_sq_le_div (hA.lam_pos j) (hq j) hf r).trans_eq ?_
      ring
    refine hle_sum.trans ?_
    rw [← Finset.mul_sum, Finset.sum_Ico_eq_sub (fun j ↦ q j / (lam j) ^ 2) hNM]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_le := htr_sum.sum_le_tsum (Finset.range M) fun j _ ↦ div_nonneg (hq j) (sq_nonneg _)
    rw [← invGramTrace_def] at hsum_le
    linarith
  let I_lim : Lp X 2 P :=
    ∫ s in (0 : ℝ)..(t : ℝ), (A.gramOp.compLpL 2 P) (sarNoiseL2 hβ u lam q f s.toNNReal)
  let I_N : ℕ → Lp X 2 P := fun N ↦
    ∫ s in (0 : ℝ)..(t : ℝ), (A.gramOp.compLpL 2 P) (S_N N s.toNNReal)
  have hcont_lim : Continuous fun s : ℝ ↦
      (A.gramOp.compLpL 2 P) (sarNoiseL2 hβ u lam q f s.toNNReal) :=
    (A.gramOp.compLpL 2 P).continuous.comp
      ((continuous_sarNoiseL2 hβ hA hq htr hf).comp continuous_real_toNNReal)
  have hcont_SN (N : ℕ) : Continuous fun s : ℝ ↦
      (A.gramOp.compLpL 2 P) (S_N N s.toNNReal) := by
    have hcongr : (fun s : ℝ ↦ (A.gramOp.compLpL 2 P) (S_N N s.toNNReal)) =
        fun s : ℝ ↦ ∑ j ∈ Finset.range N, (A.gramOp.compLpL 2 P) (term s.toNNReal j) :=
      funext fun s ↦ map_sum (A.gramOp.compLpL 2 P) (fun j ↦ term s.toNNReal j) (Finset.range N)
    rw [hcongr]
    induction (Finset.range N) using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hcont_term a).add ih
  have htail_tend : Tendsto tail atTop (𝓝 0) := by
    have hsub := tendsto_const_nhds (x := invGramTrace lam q) |>.sub
      (htr_sum.hasSum.tendsto_sum_nat)
    simpa only [tail, invGramTrace_def, sub_self] using hsub
  have hB_tend : Tendsto (fun N : ℕ ↦
      (‖A.gramOp.compLpL 2 P‖ * Real.sqrt (((auxSupNorm f) ^ 2 / 2) * tail N)) *
        |(t : ℝ) - 0|) atTop (𝓝 0) := by
    have htail_mul : Tendsto (fun N : ℕ ↦ ((auxSupNorm f) ^ 2 / 2) * tail N) atTop (𝓝 0) := by
      simpa only [mul_zero] using htail_tend.const_mul ((auxSupNorm f) ^ 2 / 2)
    have h1 : Tendsto (fun N : ℕ ↦ Real.sqrt (((auxSupNorm f) ^ 2 / 2) * tail N))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ Real.sqrt (((auxSupNorm f) ^ 2 / 2) * tail N))
          atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp htail_mul
      rwa [Real.sqrt_zero] at h0
    simpa only [mul_zero, zero_mul] using
      (h1.const_mul ‖A.gramOp.compLpL 2 P‖).mul_const |(t : ℝ) - 0|
  have hI_tend : Tendsto I_N atTop (𝓝 I_lim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hB_tend
    rw [norm_sub_rev]
    have hsub_int : I_lim - I_N N = ∫ s in (0 : ℝ)..(t : ℝ),
        (A.gramOp.compLpL 2 P) (sarNoiseL2 hβ u lam q f s.toNNReal - S_N N s.toNNReal) := by
      dsimp only [I_lim, I_N]
      rw [← intervalIntegral.integral_sub (hcont_lim.intervalIntegrable 0 (t : ℝ))
        ((hcont_SN N).intervalIntegrable 0 (t : ℝ))]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← map_sub]
    rw [hsub_int]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ ?_
    have h1 : ‖(A.gramOp.compLpL 2 P) (sarNoiseL2 hβ u lam q f s.toNNReal - S_N N s.toNNReal)‖ ≤
        ‖A.gramOp.compLpL 2 P‖ * ‖sarNoiseL2 hβ u lam q f s.toNNReal - S_N N s.toNNReal‖ :=
      (A.gramOp.compLpL 2 P).le_opNorm _
    have h2 : ‖sarNoiseL2 hβ u lam q f s.toNNReal - S_N N s.toNNReal‖ ≤
        Real.sqrt (((auxSupNorm f) ^ 2 / 2) * tail N) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (htail_sq s.toNNReal N)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have hRHS_tend : Tendsto (fun N : ℕ ↦ -(I_N N) + R_N N) atTop
      (𝓝 (-I_lim + sarRawNoiseL2 hβ u q f t)) := hI_tend.neg.add hR_tend
  have heq : (fun N : ℕ ↦ S_N N t) = fun N : ℕ ↦ -(I_N N) + R_N N := funext hfin
  rw [heq] at hS_tend
  exact tendsto_nhds_unique hS_tend hRHS_tend

/-- Mild-solution integral equation in `Lp X 2 P` for the Hilbert-space SAR flow:
`Z t = x₀ + ∫_0^t A*(yδ - A (Z s)) ds + ∫_0^t f(s) dB_s`. -/
def IsHilbertSarMildSolution (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (q : ℕ → ℝ)
    (f : ℝ → ℝ) (Z : ℝ≥0 → Lp X 2 P) : Prop :=
  let _ := hβ.isProbabilityMeasure
  Continuous Z ∧
    ∀ t : ℝ≥0, Z t =
      Lp.const 2 P x₀ +
        (∫ s in (0 : ℝ)..(t : ℝ),
          (A.adjoint.compLpL 2 P) (Lp.const 2 P yδ - (A.compLpL 2 P) (Z s.toNNReal))) +
        sarRawNoiseL2 hβ u q f t

/-- `sarMildSolutionL2` solves `IsHilbertSarMildSolution`. -/
theorem isHilbertSarMildSolution_sarMildSolutionL2 {Q : X →L[ℝ] X} (A : X →L[ℝ] Y)
    (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hQ : IsDiagonalizedOn Q A u q)
    (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) :
    IsHilbertSarMildSolution A x₀ yδ hβ u q f
      (sarMildSolutionL2 A x₀ yδ hβ u lam q f) := by
  have := hβ.isProbabilityMeasure
  have hcont_m : Continuous (fun s : ℝ ↦ showalterMean A x₀ yδ s) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_showalterMean A x₀ yδ s).continuousAt
  have hcont_lp_m : Continuous (fun t : ℝ≥0 ↦ Lp.const 2 P (showalterMean A x₀ yδ t)) :=
    (Lp.constL 2 P ℝ).continuous.comp (hcont_m.comp NNReal.continuous_coe)
  have hcont_noise : Continuous (sarNoiseL2 hβ u lam q f) :=
    continuous_sarNoiseL2 hβ hA hQ.q_nonneg htr hf
  refine ⟨hcont_lp_m.add hcont_noise, fun t ↦ ?_⟩
  let g_det : ℝ → Lp X 2 P := fun s ↦
    Lp.const 2 P (A.adjoint (yδ - A (showalterMean A x₀ yδ s)))
  let g_stoch : ℝ → Lp X 2 P := fun s ↦
    (A.gramOp.compLpL 2 P) (sarNoiseL2 hβ u lam q f s.toNNReal)
  have hg_det_int : IntervalIntegrable g_det volume 0 (t : ℝ) := by
    have hc : Continuous fun s : ℝ ↦ A.adjoint (yδ - A (showalterMean A x₀ yδ s)) :=
      A.adjoint.continuous.comp (continuous_const.sub (A.continuous.comp hcont_m))
    exact ((Lp.constL 2 P ℝ).continuous.comp hc).intervalIntegrable 0 (t : ℝ)
  have hg_stoch_int : IntervalIntegrable g_stoch volume 0 (t : ℝ) :=
    ((A.gramOp.compLpL 2 P).continuous.comp
      (hcont_noise.comp continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ)
  have hcongr : (∫ s in (0 : ℝ)..(t : ℝ),
      (A.adjoint.compLpL 2 P) (Lp.const 2 P yδ -
        (A.compLpL 2 P) (sarMildSolutionL2 A x₀ yδ hβ u lam q f s.toNNReal))) =
      ∫ s in (0 : ℝ)..(t : ℝ), (g_det s - g_stoch s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hs
    rw [sarMildSolutionL2_def, map_sub, compLpL_lpConst P A.adjoint yδ,
      compLpL_compLpL P A.adjoint A, ← ContinuousLinearMap.gramOp_def, map_add,
      compLpL_lpConst P A.gramOp (showalterMean A x₀ yδ s.toNNReal),
      Real.coe_toNNReal s hs.1]
    dsimp only [g_det, g_stoch]
    have hsub_const : Lp.const 2 P (A.adjoint yδ) -
        Lp.const 2 P (A.gramOp (showalterMean A x₀ yδ s)) =
        Lp.const 2 P (A.adjoint (yδ - A (showalterMean A x₀ yδ s))) := by
      rw [ContinuousLinearMap.gramOp_apply, map_sub A.adjoint]
      exact ((Lp.constL 2 P ℝ).map_sub _ _).symm
    rw [← hsub_const]
    abel
  have hdet_int_eq : (∫ s in (0 : ℝ)..(t : ℝ), g_det s) =
      Lp.const 2 P (∫ s in (0 : ℝ)..(t : ℝ), A.adjoint (yδ - A (showalterMean A x₀ yδ s))) := by
    have h_inner_int : IntervalIntegrable
        (fun s : ℝ ↦ A.adjoint (yδ - A (showalterMean A x₀ yδ s))) volume 0 (t : ℝ) :=
      (A.adjoint.continuous.comp
        (continuous_const.sub (A.continuous.comp hcont_m))).intervalIntegrable 0 (t : ℝ)
    exact (Lp.constL 2 P ℝ).intervalIntegral_comp_comm h_inner_int
  have hode : showalterMean A x₀ yδ t =
      x₀ + ∫ s in (0 : ℝ)..(t : ℝ), A.adjoint (yδ - A (showalterMean A x₀ yδ s)) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (showalterMean A x₀ yδ) (A.adjoint (yδ - A (showalterMean A x₀ yδ s))) s :=
      fun s _ ↦ hasDerivAt_showalterMean A x₀ yδ s
    have hint : IntervalIntegrable
        (fun s ↦ A.adjoint (yδ - A (showalterMean A x₀ yδ s))) volume 0 (t : ℝ) :=
      (A.adjoint.continuous.comp (continuous_const.sub (A.continuous.comp hcont_m)))
        |>.intervalIntegrable 0 (t : ℝ)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [showalterMean_zero] at hftc
    rw [hftc]
    abel
  have hfub := sarNoiseL2_stochastic_fubini hβ hA hQ.q_nonneg htr hf t
  have hconst_add :
      Lp.const 2 P (x₀ + ∫ s in (0 : ℝ)..(t : ℝ), A.adjoint (yδ - A (showalterMean A x₀ yδ s))) =
        Lp.const 2 P x₀ +
          Lp.const 2 P (∫ s in (0 : ℝ)..(t : ℝ), A.adjoint (yδ - A (showalterMean A x₀ yδ s))) :=
    (Lp.constL 2 P ℝ).map_add _ _
  rw [sarMildSolutionL2_def]
  dsimp only
  rw [hode, hconst_add, ← hdet_int_eq, hcongr,
    intervalIntegral.integral_sub hg_det_int hg_stoch_int, hfub]
  dsimp only [g_stoch]
  abel

/-- Pathwise `L²(P)` uniqueness of `IsHilbertSarMildSolution`. -/
theorem eq_sarMildSolutionL2_of_isHilbertSarMildSolution {Q : X →L[ℝ] X}
    (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hQ : IsDiagonalizedOn Q A u q)
    (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {Z : ℝ≥0 → Lp X 2 P} (hZ : IsHilbertSarMildSolution A x₀ yδ hβ u q f Z) (t : ℝ≥0) :
    Z t = sarMildSolutionL2 A x₀ yδ hβ u lam q f t := by
  have := hβ.isProbabilityMeasure
  let Z₀ : ℝ≥0 → Lp X 2 P := sarMildSolutionL2 A x₀ yδ hβ u lam q f
  have hZ₀ : IsHilbertSarMildSolution A x₀ yδ hβ u q f Z₀ :=
    isHilbertSarMildSolution_sarMildSolutionL2 A x₀ yδ hβ u hA hQ htr hf
  let φ : ℝ → ℝ := fun s ↦ ‖Z s.toNNReal - Z₀ s.toNNReal‖
  have hφ_cont : Continuous φ := ((hZ.1.sub hZ₀.1).comp continuous_real_toNNReal).norm
  let K : ℝ := ‖A.gramOp.compLpL 2 P‖
  have hgron : ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ), φ s ≤ 0 + K * ∫ u in (0 : ℝ)..s, φ u := by
    intro s hs
    have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
    have hcont_rhs (W : ℝ≥0 → Lp X 2 P) (hW : Continuous W) :
        Continuous fun u : ℝ ↦
          (A.adjoint.compLpL 2 P) (Lp.const 2 P yδ - (A.compLpL 2 P) (W u.toNNReal)) :=
      (A.adjoint.compLpL 2 P).continuous.comp
        (continuous_const.sub ((A.compLpL 2 P).continuous.comp (hW.comp continuous_real_toNNReal)))
    have hdiff : Z s.toNNReal - Z₀ s.toNNReal =
        ∫ u in (0 : ℝ)..s, -(A.gramOp.compLpL 2 P) (Z u.toNNReal - Z₀ u.toNNReal) := by
      rw [hZ.2 s.toNNReal, hZ₀.2 s.toNNReal, hs_coe]
      have hcancel :
          (Lp.const 2 P x₀ + (∫ u in (0 : ℝ)..s, (A.adjoint.compLpL 2 P)
              (Lp.const 2 P yδ - (A.compLpL 2 P) (Z u.toNNReal))) +
            sarRawNoiseL2 hβ u q f s.toNNReal) -
          (Lp.const 2 P x₀ + (∫ u in (0 : ℝ)..s, (A.adjoint.compLpL 2 P)
              (Lp.const 2 P yδ - (A.compLpL 2 P) (Z₀ u.toNNReal))) +
            sarRawNoiseL2 hβ u q f s.toNNReal) =
          (∫ u in (0 : ℝ)..s, (A.adjoint.compLpL 2 P)
              (Lp.const 2 P yδ - (A.compLpL 2 P) (Z u.toNNReal))) -
            (∫ u in (0 : ℝ)..s, (A.adjoint.compLpL 2 P)
              (Lp.const 2 P yδ - (A.compLpL 2 P) (Z₀ u.toNNReal))) := by
        abel
      rw [hcancel, ← intervalIntegral.integral_sub
        ((hcont_rhs Z hZ.1).intervalIntegrable 0 s)
        ((hcont_rhs Z₀ hZ₀.1).intervalIntegrable 0 s)]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [← map_sub (A.adjoint.compLpL 2 P)]
      have hsub_inner : (Lp.const 2 P yδ - (A.compLpL 2 P) (Z u.toNNReal)) -
          (Lp.const 2 P yδ - (A.compLpL 2 P) (Z₀ u.toNNReal)) =
          -((A.compLpL 2 P) (Z u.toNNReal - Z₀ u.toNNReal)) := by
        rw [map_sub]
        abel
      rw [hsub_inner, map_neg, compLpL_compLpL P A.adjoint A, ← ContinuousLinearMap.gramOp_def]
    have hnorm : φ s ≤ ∫ u in (0 : ℝ)..s,
        ‖-(A.gramOp.compLpL 2 P) (Z u.toNNReal - Z₀ u.toNNReal)‖ := by
      dsimp only [φ]
      rw [hdiff]
      exact intervalIntegral.norm_integral_le_integral_norm hs.1
    have hle_int : (∫ u in (0 : ℝ)..s,
        ‖-(A.gramOp.compLpL 2 P) (Z u.toNNReal - Z₀ u.toNNReal)‖) ≤
        ∫ u in (0 : ℝ)..s, K * φ u := by
      refine intervalIntegral.integral_mono_on hs.1 ?_ ?_ fun u _ ↦ ?_
      · exact (((A.gramOp.compLpL 2 P).continuous.comp
          ((hZ.1.sub hZ₀.1).comp continuous_real_toNNReal)).neg.norm).intervalIntegrable 0 s
      · exact (hφ_cont.const_mul K).intervalIntegrable 0 s
      · rw [norm_neg]
        exact (A.gramOp.compLpL 2 P).le_opNorm (Z u.toNNReal - Z₀ u.toNNReal)
    refine hnorm.trans (hle_int.trans_eq ?_)
    rw [zero_add, intervalIntegral.integral_const_mul]
  have hle0 := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.continuousOn (norm_nonneg _)
    hgron (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  rw [zero_mul] at hle0
  have h0 : φ (t : ℝ) = 0 := le_antisymm hle0 (norm_nonneg _)
  dsimp only [φ] at h0
  rw [Real.toNNReal_coe, norm_eq_zero, sub_eq_zero] at h0
  exact h0

end HilbertMildDefinitions

/-! ### 2. Mean, Gaussian Law, Covariance Operator, and Variance Bounds -/

section HilbertMildProperties

variable {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Bochner expectation `∫ ω, (sarMildSolutionL2 ... t) ω ∂P = showalterMean A x₀ yδ t`
(Eq. (8), line 156). -/
@[simp]
theorem integral_sarMildSolutionL2 (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (t : ℝ≥0) :
    ∫ ω, (sarMildSolutionL2 A x₀ yδ hβ u lam q f t) ω ∂P = showalterMean A x₀ yδ t := by
  rw [integral_congr_ae (coeFn_sarMildSolutionL2 A x₀ yδ hβ u lam q f t), sarNoiseL2_def,
    integral_const_add_hilbertWienerSeriesL2]

/-- Gaussian law of `sarMildSolutionL2` on a separable real Hilbert space `X`
(Proposition 1, line 153). -/
theorem hasGaussianLaw_sarMildSolutionL2 [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {lam q : ℕ → ℝ}
    (hlam : ∀ j, 0 < lam j) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (t : ℝ≥0) :
    HasGaussianLaw (sarMildSolutionL2 A x₀ yδ hβ u lam q f t) P := by
  have hsum := summable_norm_modalSarIntegrand_sq hlam hq htr hf t
  have hlaw := hasGaussianLaw_const_add_hilbertWienerSeriesL2 hβ (showalterMean A x₀ yδ t)
    (orthonormal_coe_basis u) t hsum
  have hmap : P.map (sarMildSolutionL2 A x₀ yδ hβ u lam q f t) =
      P.map (fun ω ↦ showalterMean A x₀ yδ t + (sarNoiseL2 hβ u lam q f t) ω) :=
    Measure.map_congr (coeFn_sarMildSolutionL2 A x₀ yδ hβ u lam q f t)
  exact ⟨(Lp.stronglyMeasurable _).aemeasurable, hmap ▸ hlaw.2⟩

/-- Centered covariance operator quadratic/bilinear form of `sarMildSolutionL2`
(Eq. (9), line 161). -/
theorem inner_centeredCovarianceOperator_sarMildSolutionL2 [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {lam q : ℕ → ℝ}
    (hlam : ∀ j, 0 < lam j) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (t : ℝ≥0) (x y : X) :
    ⟪centeredCovarianceOperator
      (P.map (sarMildSolutionL2 A x₀ yδ hβ u lam q f t)) x, y⟫_ℝ =
      ∑' j : ℕ, modalSarVariance (lam j) (q j) f t * ⟪(u j : X), x⟫_ℝ * ⟪(u j : X), y⟫_ℝ := by
  have hsum := summable_norm_modalSarIntegrand_sq hlam hq htr hf t
  have hmap : P.map (sarMildSolutionL2 A x₀ yδ hβ u lam q f t) =
      P.map (fun ω ↦ showalterMean A x₀ yδ t + (sarNoiseL2 hβ u lam q f t) ω) :=
    Measure.map_congr (coeFn_sarMildSolutionL2 A x₀ yδ hβ u lam q f t)
  rw [hmap, sarNoiseL2_def,
    inner_centeredCovarianceOperator_const_add_hilbertWienerSeriesL2 hβ _
      (orthonormal_coe_basis u) t hsum x y]
  refine tsum_congr fun j ↦ ?_
  rw [norm_modalSarIntegrand_sq_eq_modalSarVariance (lam j) (hq j) hf t]

omit [CompleteSpace Y] in
/-- Exact mean-square variance trace formula
`∫ ω, ‖(sarNoiseL2 hβ u lam q f t) ω‖ ^ 2 ∂P = ∑' j, modalSarVariance (lam j) (q j) f t`. -/
theorem integral_norm_sarNoiseL2_sq {A : X →L[ℝ] Y} (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {lam q : ℕ → ℝ}
    (hlam : ∀ j, 0 < lam j) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (t : ℝ≥0) :
    ∫ ω, ‖(sarNoiseL2 hβ u lam q f t) ω‖ ^ 2 ∂P =
      ∑' j : ℕ, modalSarVariance (lam j) (q j) f t := by
  have hsum := summable_norm_modalSarIntegrand_sq hlam hq htr hf t
  rw [sarNoiseL2_def, integral_norm_hilbertWienerSeriesL2_sq hβ (orthonormal_coe_basis u) t hsum]
  exact tsum_congr fun j ↦ norm_modalSarIntegrand_sq_eq_modalSarVariance (lam j) (hq j) hf t

omit [CompleteSpace Y] in
/-- Proposition 1 Hilbert-Schmidt trace bound (proof of Proposition 1, lines 169–180):
`𝔼‖∫_0^t exp(-A*A(t-s)) f(s) dB_s‖² ≤ (1/2) * (auxSupNorm f)² * invGramTrace lam q`. -/
theorem integral_norm_sarNoiseL2_sq_le_half_invGramTrace {A : X →L[ℝ] Y}
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {lam q : ℕ → ℝ}
    (hlam : ∀ j, 0 < lam j) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (t : ℝ≥0) :
    ∫ ω, ‖(sarNoiseL2 hβ u lam q f t) ω‖ ^ 2 ∂P ≤
      (1 / 2) * (auxSupNorm f) ^ 2 * invGramTrace lam q := by
  rw [integral_norm_sarNoiseL2_sq hβ u hlam hq htr hf t, invGramTrace_def, ← tsum_mul_left]
  have hsum_var := summable_modalSarVariance hlam hq htr hf t
  rw [summableInvGramTrace_def] at htr
  refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum_var
    (htr.mul_left ((1 / 2) * (auxSupNorm f) ^ 2))
  refine (modalSarVariance_le_div (hlam j) (hq j) hf t).trans_eq ?_
  ring

omit [CompleteSpace Y] in
/-- Uniform-in-`t` variance trace bound
`𝔼‖∫_0^t exp(-A*A(t-s)) f(s) dB_s‖² ≤ (auxSupNorm f)² * invGramTrace lam q`. -/
theorem integral_norm_sarNoiseL2_sq_le_mul_invGramTrace {A : X →L[ℝ] Y}
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {lam q : ℕ → ℝ}
    (hlam : ∀ j, 0 < lam j) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (t : ℝ≥0) :
    ∫ ω, ‖(sarNoiseL2 hβ u lam q f t) ω‖ ^ 2 ∂P ≤
      (auxSupNorm f) ^ 2 * invGramTrace lam q := by
  refine (integral_norm_sarNoiseL2_sq_le_half_invGramTrace hβ u hlam hq htr hf t).trans ?_
  have hnonneg : 0 ≤ (auxSupNorm f) ^ 2 * invGramTrace lam q :=
    mul_nonneg (sq_nonneg _) (invGramTrace_nonneg hq)
  linarith

/-- Lower bound on `modalSarVariance` when `f` is non-negative and antitone on `[0, ∞)`. -/
theorem modalSarVariance_ge_of_antitoneOn {lam_j q_j : ℝ} (hlam : 0 < lam_j) (hq : 0 ≤ q_j)
    {f : ℝ → ℝ} (hf_nn : ∀ s ≥ 0, 0 ≤ f s) (hf_anti : AntitoneOn f (Set.Ici 0))
    (t : ℝ≥0) :
    ((q_j / (2 * lam_j ^ 2)) * (1 - Real.exp (-2 * lam_j ^ 2 * (t : ℝ)))) * (f t) ^ 2 ≤
      modalSarVariance lam_j q_j f t := by
  rw [modalSarVariance_def]
  let c : ℝ := 2 * lam_j ^ 2
  have hc_pos : 0 < c := by positivity
  have hlow : (∫ s in (0 : ℝ)..(t : ℝ), q_j * Real.exp (-c * ((t : ℝ) - s)) * (f t) ^ 2) ≤
      ∫ s in (0 : ℝ)..(t : ℝ), q_j * Real.exp (-c * ((t : ℝ) - s)) * (f s) ^ 2 := by
    refine intervalIntegral.integral_mono_on t.coe_nonneg
      ((by fun_prop : Continuous fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)) * (f t) ^ 2)
        |>.intervalIntegrable _ _)
      ?_ fun s hs ↦ ?_
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
      have hdom : IntegrableOn (fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)) * (f 0) ^ 2)
          (Set.Ioc 0 (t : ℝ)) volume :=
        ((by fun_prop : Continuous fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)) * (f 0) ^ 2)
          |>.continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hmeas_f : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 (t : ℝ))) :=
        (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
          (hf_anti.mono fun _ h ↦ (Set.mem_Ioc.mp h).1.le)).aestronglyMeasurable
      have hmeas : AEStronglyMeasurable
          (fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)) * (f s) ^ 2)
          (volume.restrict (Set.Ioc 0 (t : ℝ))) :=
        ((by fun_prop : Continuous fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)))
          |>.aestronglyMeasurable).mul (hmeas_f.pow 2)
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs_mem
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hq (Real.exp_pos _).le) (sq_nonneg _))]
      have hfs : f s ≤ f 0 := hf_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs_mem.1.le)
        hs_mem.1.le
      have hsq : (f s) ^ 2 ≤ (f 0) ^ 2 :=
        pow_le_pow_left₀ (hf_nn s hs_mem.1.le) hfs 2
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hq (Real.exp_pos _).le)
    · have hft_le : f t ≤ f s :=
        hf_anti (Set.mem_Ici.mpr hs.1) (Set.mem_Ici.mpr t.coe_nonneg) hs.2
      have hsq : (f t) ^ 2 ≤ (f s) ^ 2 :=
        pow_le_pow_left₀ (hf_nn t t.coe_nonneg) hft_le 2
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hq (Real.exp_pos _).le)
  have heval : (∫ s in (0 : ℝ)..(t : ℝ), q_j * Real.exp (-c * ((t : ℝ) - s)) * (f t) ^ 2) =
      ((q_j / c) * (1 - Real.exp (-c * (t : ℝ)))) * (f t) ^ 2 := by
    have hpull : (∫ s in (0 : ℝ)..(t : ℝ), q_j * Real.exp (-c * ((t : ℝ) - s)) * (f t) ^ 2) =
        (q_j * (f t) ^ 2) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-c * ((t : ℝ) - s)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hpull]
    let G : ℝ → ℝ := fun s ↦ Real.exp (-c * ((t : ℝ) - s)) / c
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt G (Real.exp (-c * ((t : ℝ) - s))) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ -c * ((t : ℝ) - u)) c s := by
        simpa using ((hasDerivAt_const s (t : ℝ)).sub (hasDerivAt_id s)).const_mul (-c)
      refine ((Real.hasDerivAt_exp _).comp s hlin |>.div_const c).congr_deriv ?_
      field_simp [hc_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s ↦ Real.exp (-c * ((t : ℝ) - s))).intervalIntegrable _ _)]
    simp only [G, sub_self, mul_zero, Real.exp_zero, sub_zero]
    ring
  dsimp only [c] at heval hlow
  have hneg1 : -(2 * lam_j ^ 2) * (t : ℝ) = -2 * lam_j ^ 2 * (t : ℝ) := by ring
  have hneg2 : ∀ s : ℝ, -(2 * lam_j ^ 2) * ((t : ℝ) - s) = -2 * lam_j ^ 2 * ((t : ℝ) - s) :=
    fun s ↦ by ring
  simp_rw [hneg1, hneg2] at heval hlow
  rw [← heval]
  exact hlow

omit [CompleteSpace Y] in
/-- **Asymptotic variance decay (Eq. (28), lines 373–378)**:
if `IsBoundedAuxFun f`, `Tendsto f atTop (𝓝 0)`, and `SummableInvGramTrace lam q`, then
`∫ ω, ‖(sarNoiseL2 hβ u lam q f t) ω‖ ^ 2 ∂P → 0` as `t → ∞`. -/
theorem tendsto_integral_norm_sarNoiseL2_sq_atTop {A : X →L[ℝ] Y}
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {lam q : ℕ → ℝ}
    (hlam : ∀ j, 0 < lam j) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (hf0 : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ ω, ‖(sarNoiseL2 hβ u lam q f t) ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
  have hcongr : (fun t : ℝ≥0 ↦ ∫ ω, ‖(sarNoiseL2 hβ u lam q f t) ω‖ ^ 2 ∂P) =
      fun t : ℝ≥0 ↦ ∑' j : ℕ, modalSarVariance (lam j) (q j) f t :=
    funext fun t ↦ integral_norm_sarNoiseL2_sq hβ u hlam hq htr hf t
  rw [summableInvGramTrace_def] at htr
  rw [hcongr, ← tsum_zero (α := ℝ)]
  refine tendsto_tsum_of_dominated_convergence
    (htr.mul_left ((1 / 2) * (auxSupNorm f) ^ 2))
    (fun j ↦ tendsto_modalSarVariance_atTop (hlam j) (hq j) hf hf0)
    (Eventually.of_forall fun t j ↦ ?_)
  rw [Real.norm_of_nonneg (modalSarVariance_nonneg (hq j) (lam j) f t)]
  refine (modalSarVariance_le_div (hlam j) (hq j) hf t).trans_eq ?_
  ring

end HilbertMildProperties

/-! ### 3. Bias-Variance Decomposition, MSE Estimate, and Source Conditions -/

section BiasVarianceAndSource

variable {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Mean-square bias-variance decomposition (Eq. (22), line 340)**:
`𝔼‖x^δ(t) - x†‖² = ‖showalterMean A x₀ yδ t - x†‖² + 𝔼‖sarNoiseL2(t)‖²`. -/
theorem bias_variance_decomposition_sarMildSolutionL2 (A : X →L[ℝ] Y) (x₀ x_dag : X) (yδ : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {lam q : ℕ → ℝ}
    (hlam : ∀ j, 0 < lam j) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (t : ℝ≥0) :
    ∫ ω, ‖(sarMildSolutionL2 A x₀ yδ hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P =
      ‖showalterMean A x₀ yδ t - x_dag‖ ^ 2 +
        ∫ ω, ‖(sarNoiseL2 hβ u lam q f t) ω‖ ^ 2 ∂P := by
  have hsum := summable_norm_modalSarIntegrand_sq hlam hq htr hf t
  have hae : (fun ω ↦ ‖(sarMildSolutionL2 A x₀ yδ hβ u lam q f t) ω - x_dag‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖(showalterMean A x₀ yδ t + (sarNoiseL2 hβ u lam q f t) ω) - x_dag‖ ^ 2 := by
    filter_upwards [coeFn_sarMildSolutionL2 A x₀ yδ hβ u lam q f t] with ω hω
    rw [hω]
  rw [integral_congr_ae hae, sarNoiseL2_def,
    integral_norm_const_add_sub_sq hβ (showalterMean A x₀ yδ t) x_dag
      (orthonormal_coe_basis u) t hsum,
    integral_norm_hilbertWienerSeriesL2_sq hβ (orthonormal_coe_basis u) t hsum]

/-- **Master mean-square error bound**:
combines bias-variance decomposition with the exact-data semigroup term and Vainikko noise
estimate. -/
theorem integral_norm_sarMildSolutionL2_sub_sq_le {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) (x₀ x_dag : X) {yδ y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (t : ℝ≥0) :
    ∫ ω, ‖(sarMildSolutionL2 A x₀ yδ hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P ≤
      (‖NormedSpace.exp (-(t : ℝ) • A.gramOp) (x₀ - x_dag)‖ +
        vainikkoConst * Real.sqrt (t : ℝ) * ‖yδ - y‖) ^ 2 +
        ∫ ω, ‖(sarNoiseL2 hβ u lam q f t) ω‖ ^ 2 ∂P := by
  rw [bias_variance_decomposition_sarMildSolutionL2 A x₀ x_dag yδ hβ u hA.lam_pos hq htr hf t]
  have hbias := norm_showalterMean_sub_le (yδ := yδ) hA x₀ x_dag hy t.coe_nonneg
  have hsq : ‖showalterMean A x₀ yδ t - x_dag‖ ^ 2 ≤
      (‖NormedSpace.exp (-(t : ℝ) • A.gramOp) (x₀ - x_dag)‖ +
        vainikkoConst * Real.sqrt (t : ℝ) * ‖yδ - y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbias 2
  linarith

/-- **Expected squared residual decomposition (Eq. (32), line 420)**:
`𝔼‖A x^δ(t) - yδ‖² = ‖A (showalterMean A x₀ yδ t) - yδ‖² + ∑' j, (lam j)² * modalSarVariance j t`.
-/
theorem integral_norm_apply_sarMildSolutionL2_sub_sq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) (x₀ : X) (yδ : Y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (t : ℝ≥0) :
    ∫ ω, ‖A ((sarMildSolutionL2 A x₀ yδ hβ u lam q f t) ω) - yδ‖ ^ 2 ∂P =
      ‖A (showalterMean A x₀ yδ t) - yδ‖ ^ 2 +
        ∑' j : ℕ, (lam j) ^ 2 * modalSarVariance (lam j) (q j) f t := by
  have hsum := summable_norm_modalSarIntegrand_sq hA.lam_pos hq htr hf t
  have hae : (fun ω ↦ ‖A ((sarMildSolutionL2 A x₀ yδ hβ u lam q f t) ω) - yδ‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖A (showalterMean A x₀ yδ t + (sarNoiseL2 hβ u lam q f t) ω) - yδ‖ ^ 2 := by
    filter_upwards [coeFn_sarMildSolutionL2 A x₀ yδ hβ u lam q f t] with ω hω
    rw [hω]
  rw [integral_congr_ae hae, sarNoiseL2_def,
    integral_norm_clm_const_add_sub_sq hβ A (showalterMean A x₀ yδ t) yδ
      (orthonormal_coe_basis u) t hsum]
  congr 1
  refine tsum_congr fun j ↦ ?_
  have hAu : ‖A (u j : X)‖ ^ 2 = (lam j) ^ 2 := by
    rw [hA.apply_u j, norm_smul, Real.norm_of_nonneg (hA.lam_pos j).le,
      hA.orthonormal_v.1 j, mul_one]
  rw [hAu, norm_modalSarIntegrand_sq_eq_modalSarVariance (lam j) (hq j) hf t]

/-- General range-type source condition `x₀ - x† = φ(A* A) v` with `‖v‖ ≤ ρ`
(Eq. (13), line 238). -/
def HasSourceCondition (A : X →L[ℝ] Y) (x₀ x_dag : X) (φ : ℝ → ℝ) (ρ : ℝ) : Prop :=
  ∃ v : X, ‖v‖ ≤ ρ ∧ x₀ - x_dag = cfc (indexZeroExt φ) A.gramOp v

theorem hasSourceCondition_def (A : X →L[ℝ] Y) (x₀ x_dag : X) (φ : ℝ → ℝ) (ρ : ℝ) :
    HasSourceCondition A x₀ x_dag φ ρ ↔
      ∃ v : X, ‖v‖ ≤ ρ ∧ x₀ - x_dag = cfc (indexZeroExt φ) A.gramOp v :=
  Iff.rfl

/-- Under `HasSourceCondition A x₀ x_dag φ ρ` with `φ ∈ InSourceClassConst φ (‖A‖ ^ 2) C_σ σ`
and `σ ≤ 1`, `‖exp(-t A* A) (x₀ - x_dag)‖ ≤ C_σ * ρ * φ (t⁻¹)` for all `t > 0`
(Eq. (29), line 403). -/
theorem HasSourceCondition.norm_exp_neg_smul_gramOp_le {A : X →L[ℝ] Y}
    {x₀ x_dag : X} {φ : ℝ → ℝ} {ρ C_σ σ : ℝ}
    (hsrc : HasSourceCondition A x₀ x_dag φ ρ)
    (hφ : InSourceClassConst φ (‖A‖ ^ 2) C_σ σ) (hσ1 : σ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ‖NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)‖ ≤ C_σ * ρ * φ t⁻¹ := by
  obtain ⟨v, hv_norm, hxv⟩ := hsrc
  have hsa_t : IsSelfAdjoint (-t • A.gramOp) := by
    simpa [IsSelfAdjoint, StarModule.star_smul] using congrArg ((-t) • ·) A.isSelfAdjoint_gramOp
  have hcont_exp : ContinuousOn (fun s : ℝ ↦ Real.exp ((-t) • s)) (spectrum ℝ A.gramOp) :=
    by fun_prop
  have hcont_phi : ContinuousOn (indexZeroExt φ) (spectrum ℝ A.gramOp) :=
    (continuous_indexZeroExt hφ.isIndexFunction).continuousOn
  have hexp_cfc : NormedSpace.exp (-t • A.gramOp) (cfc (indexZeroExt φ) A.gramOp v) =
      cfc (fun s : ℝ ↦ Real.exp (-t * s) * indexZeroExt φ s) A.gramOp v := by
    rw [← CFC.real_exp_eq_normedSpace_exp hsa_t,
      ← cfc_comp_smul (-t) Real.exp A.gramOp Real.continuous_exp.continuousOn
        A.isSelfAdjoint_gramOp,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← cfc_mul (fun s : ℝ ↦ Real.exp ((-t) • s)) (indexZeroExt φ) A.gramOp hcont_exp hcont_phi]
    congr 2
  rw [hxv, hexp_cfc]
  have hbound_op : ‖cfc (fun s : ℝ ↦ Real.exp (-t * s) * indexZeroExt φ s) A.gramOp‖ ≤
      C_σ * φ t⁻¹ := by
    refine norm_cfc_le (mul_nonneg hφ.const_pos.le (hφ.isIndexFunction.nonneg (inv_pos.mpr ht)))
      fun s hs ↦ ?_
    have hs_nonneg : 0 ≤ s := spectrum_nonneg_of_nonneg A.nonneg_gramOp hs
    have hs_le_norm : s ≤ ‖A‖ ^ 2 := by
      rcases subsingleton_or_nontrivial (X →L[ℝ] X) with hsub | hnontriv
      · exfalso
        exact hs ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
      · have h1 : s ≤ ‖A.gramOp‖ :=
          (Real.le_norm_self s).trans (spectrum.norm_le_norm_of_mem hs)
        simpa only [A.opNorm_gramOp] using h1
    have hprod_nonneg : 0 ≤ Real.exp (-t * s) * indexZeroExt φ s :=
      mul_nonneg (Real.exp_pos _).le (hφ.isIndexFunction.indexZeroExt_nonneg s)
    rw [Real.norm_of_nonneg hprod_nonneg]
    have hts : -t * s = -s * t := by ring
    rw [hts]
    exact hφ.exp_neg_mul_indexZeroExt_le_of_sigma_le_one hσ1 ⟨hs_nonneg, hs_le_norm⟩ ht
  calc ‖cfc (fun s : ℝ ↦ Real.exp (-t * s) * indexZeroExt φ s) A.gramOp v‖
      ≤ ‖cfc (fun s : ℝ ↦ Real.exp (-t * s) * indexZeroExt φ s) A.gramOp‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
    _ ≤ (C_σ * φ t⁻¹) * ρ :=
        mul_le_mul hbound_op hv_norm (norm_nonneg v)
          (mul_nonneg hφ.const_pos.le (hφ.isIndexFunction.nonneg (inv_pos.mpr ht)))
    _ = C_σ * ρ * φ t⁻¹ := by ring

end BiasVarianceAndSource

end Papers.arxiv_2201_09411
