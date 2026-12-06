module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey McGregor, Andy T. S. Wan,
   "Improving sampling efficacy on high dimensional distributions with thin high density regions
   using Conservative Hamiltonian Monte Carlo", arXiv:2206.06901v2,
   https://arxiv.org/abs/2206.06901, DOI: https://doi.org/10.1093/pnasnexus/pgag178. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06901.CompressibleStationarityDefs

/-!
# Stationarity Error Bounds for Compressible Hamiltonian Monte Carlo

Formalization of the stationarity theory of Compressible Hamiltonian Monte Carlo (CHMC) with
approximate Jacobian determinants (`CHMC-main.tex`, Section 1 and `SI.pdf`, Section A) on Euclidean
phase space `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`, building on
`Papers.arxiv_2206_06901.CompressibleStationarityDefs`:

1. **Pushforward densities and Radon–Nikodym kernel bridges**: `chmcPushforwardDensity`,
   change-of-variables identities via `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`
   and `ProbabilityTheory.measurePreserving_momentumFlip_volume`, and kernel pushforward binding
   `withDensity_chmcPushforwardDensity_eq_bind`.
2. **Exact and approximate stationarity bounds**: guarded prefactors `chmcStationarityWeight`,
   `chmcStationarityConstEssSup`, and `chmcStationarityConstSup`, exact stationarity without
   detailed balance when $J = \det D\Psi > 0$, and $L^\infty$ almost-everywhere, pointwise, and
   asymptotic $\tau \to 0^+$ / $\tau \to 0$ stationarity bounds with uniform $\tau$-independent
   prefactors.
3. **Sharpness counterexamples**: explicit $d = 1$ reflection disproofs showing that positivity of
   $\det D\Psi$ cannot be omitted at fixed step size $\tau$, and $p > 0$ ($p \ge 1$ for natural
   orders) cannot be omitted in the asymptotic $\tau \to 0$ regime.

## Main declarations

* `chmcPushforwardDensity`, `setIntegral_chmcPushforwardDensity_of_nonneg`,
  `setIntegral_chmcPushforwardDensity`, `withDensity_chmcPushforwardDensity_eq_bind`.
* `chmcStationarityWeight`, `chmcStationarityConstEssSup`, `chmcStationarityConstSup`,
  `abs_chmcPushforwardDensity_sub_le_pointwise`, `chmcPushforwardDensity_eq_of_eq_det`,
  `invariant_chmcTransitionKernel_of_eq_det`, `bddAbove_range_abs_of_continuous_of_memLp_top`,
  `abs_chmcPushforwardDensity_sub_le`, `ae_abs_chmcPushforwardDensity_sub_le`,
  `eventually_ae_abs_chmcPushforwardDensity_sub_le`,
  `eventually_ae_abs_chmcPushforwardDensity_zero_approx_sub_le`,
  `eventually_ae_abs_chmcPushforwardDensity_nat_sub_le`.
* `not_chmcStationarity_bound_without_pos_det`,
  `not_chmcStationarity_asymptotic_bound_zero_order`.

## Source correspondence

* `CHMC-main.tex`:
  * Theorem 1 (Section 1, lines 114–122): `chmcPushforwardDensity`,
    `setIntegral_chmcPushforwardDensity`, `withDensity_chmcPushforwardDensity_eq_bind`,
    `chmcStationarityWeight`, `chmcStationarityConstEssSup`, `chmcStationarityConstSup`,
    `abs_chmcPushforwardDensity_sub_le_pointwise`, `abs_chmcPushforwardDensity_sub_le`,
    `ae_abs_chmcPushforwardDensity_sub_le`.
  * Corollary 1 (Section 1, lines 124–126):
    `eventually_ae_abs_chmcPushforwardDensity_sub_le`,
    `eventually_ae_abs_chmcPushforwardDensity_zero_approx_sub_le`,
    `eventually_ae_abs_chmcPushforwardDensity_nat_sub_le`.
  * Exact determinant $J_\infty = \det J_\Psi$ (`CHMC-main.tex`, Section 1 & `SI.pdf` Section A):
    `chmcPushforwardDensity_eq_of_eq_det`, `invariant_chmcTransitionKernel_of_eq_det`.

## Formalization notes

* `not_chmcStationarity_bound_without_pos_det` and
  `not_chmcStationarity_asymptotic_bound_zero_order`
  demonstrate sharpness of the orientation-positivity hypothesis $\det D\Psi > 0$ (explicit in
  `CHMC-main.tex` Theorem 1) and positive expansion order using the $R$-reversible reflection
  $\Psi(q, p) = (-q, p)$ on $\mathbb{R} \times \mathbb{R}$ ($\det D\Psi \equiv -1$, $J \equiv -1$,
  where the unclamped `chmcAcceptRate` becomes negative and diverges from `chmcClampedAcceptProb`).
* In odd dimension $d$, $\det D R(v) = (-1)^d$ (`det_fderiv_momentumFlip`), and the two occurrences
  of $R$ in $R \circ \Psi \circ R \circ \Psi = \mathrm{id}$ contribute $((-1)^d)^2 = 1$, so
  $(\det D\Psi(R(\Psi(v))))(\det D\Psi(v)) = 1$ holds for every $d \in \mathbb{N}$
  (`det_fderiv_momentumFlip_comp_mul_self`).
-/

public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2206_06901

local notation:max "PhaseSpace[" d "]" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

section PushforwardDensityAndBridge

private lemma phaseSpace_volume_isAddHaarMeasure (d : ℕ) :
    (volume : Measure (PhaseSpace[d])).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- Pointwise Radon–Nikodym pushforward density of the target measure $\pi\,\mathrm{d}z$ under
one compressible Hamiltonian Monte Carlo transition with proposal $\Psi$, rejection map
`ProbabilityTheory.momentumFlip`, and Jacobian weight $J$ on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def chmcPushforwardDensity {d : ℕ} (Ψ : PhaseSpace[d] → PhaseSpace[d])
    (π J : PhaseSpace[d] → ℝ) (z' : PhaseSpace[d]) : ℝ :=
  chmcAcceptRate Ψ π J (momentumFlip (Ψ (momentumFlip z'))) *
      π (momentumFlip (Ψ (momentumFlip z'))) * |(fderiv ℝ Ψ (momentumFlip z')).det| +
    (1 - chmcAcceptRate Ψ π J (momentumFlip z')) * π (momentumFlip z')

/-- Definitional unfolding of `chmcPushforwardDensity`. -/
theorem chmcPushforwardDensity_def {d : ℕ} (Ψ : PhaseSpace[d] → PhaseSpace[d])
    (π J : PhaseSpace[d] → ℝ) (z' : PhaseSpace[d]) :
    chmcPushforwardDensity Ψ π J z' =
      chmcAcceptRate Ψ π J (momentumFlip (Ψ (momentumFlip z'))) *
          π (momentumFlip (Ψ (momentumFlip z'))) * |(fderiv ℝ Ψ (momentumFlip z')).det| +
        (1 - chmcAcceptRate Ψ π J (momentumFlip z')) * π (momentumFlip z') := rfl

/-- When $0 \le \pi$ and $0 \le J$ everywhere, `chmcPushforwardDensity` is
nonnegative everywhere. -/
theorem chmcPushforwardDensity_nonneg {d : ℕ} (Ψ : PhaseSpace[d] → PhaseSpace[d])
    {π J : PhaseSpace[d] → ℝ} (hπ : ∀ z, 0 ≤ π z) (hJ : ∀ z, 0 ≤ J z) (z' : PhaseSpace[d]) :
    0 ≤ chmcPushforwardDensity Ψ π J z' := by
  rw [chmcPushforwardDensity_def]
  refine add_nonneg (mul_nonneg (mul_nonneg ?_ (hπ _)) (abs_nonneg _))
    (mul_nonneg (sub_nonneg.mpr (chmcAcceptRate_le_one Ψ π J _)) (hπ _))
  exact chmcAcceptRate_nonneg Ψ (hπ _) (hπ _) (hJ _)

private lemma quasiMeasurePreserving_of_momentumFlip_reversible {d : ℕ}
    {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ) :
    QuasiMeasurePreserving Ψ volume volume := by
  have hhaar := phaseSpace_volume_isAddHaarMeasure d
  refine ⟨hΨ.continuous.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_⟩
  have hpre : Ψ ⁻¹' s = (momentumFlip ∘ Ψ ∘ momentumFlip) '' s := by
    ext z
    constructor
    · intro hz; exact ⟨Ψ z, hz, leftInverse_momentumFlip_comp_momentumFlip hR z⟩
    · rintro ⟨z', hz', rfl⟩
      simpa [Function.comp_apply] using
        (rightInverse_momentumFlip_comp_momentumFlip hR z').symm ▸ hz'
  rw [Measure.map_apply hΨ.continuous.measurable ‹_›, hpre]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((contDiff_momentumFlip_comp_momentumFlip hΨ).differentiable one_ne_zero).differentiableOn hs

private lemma aestronglyMeasurable_chmcAcceptRate {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π J : PhaseSpace[d] → ℝ} (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hπ : AEStronglyMeasurable π volume) (hJ : AEStronglyMeasurable J volume) :
    AEStronglyMeasurable (chmcAcceptRate Ψ π J) volume := by
  rw [aestronglyMeasurable_iff_aemeasurable] at hπ hJ ⊢
  have hπΨ : AEMeasurable (π ∘ Ψ) volume :=
    hπ.comp_quasiMeasurePreserving (quasiMeasurePreserving_of_momentumFlip_reversible hR hΨ)
  exact aemeasurable_const.min ((hπΨ.div hπ).mul hJ)

private lemma memLp_top_abs_det_fderiv {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    (hΨ : ContDiff ℝ 1 Ψ) (hJΨ : MemLp (fun z ↦ fderiv ℝ Ψ z) ⊤ volume) :
    MemLp (fun z ↦ |(fderiv ℝ Ψ z).det|) ⊤ volume := by
  have hcont : Continuous (fun z ↦ |(fderiv ℝ Ψ z).det|) :=
    continuous_abs.comp (ContinuousLinearMap.continuous_det.comp (hΨ.continuous_fderiv one_ne_zero))
  have hne_top : eLpNormEssSup (fun z ↦ fderiv ℝ Ψ z) volume ≠ ⊤ :=
    (eLpNorm_exponent_top (hΨ.continuous_fderiv one_ne_zero).aestronglyMeasurable ▸
      hJΨ.eLpNorm_lt_top).ne
  let M : ℝ := (eLpNormEssSup (fun z ↦ fderiv ℝ Ψ z) volume).toReal
  have hae_norm : ∀ᵐ z ∂volume, ‖fderiv ℝ Ψ z‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun z ↦ fderiv ℝ Ψ z) (μ := volume)] with z hz
    have h := ENNReal.toReal_mono hne_top hz
    rwa [toReal_eNorm] at h
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : PhaseSpace[d] →L[ℝ] PhaseSpace[d]) M).bddAbove_image
    (continuous_abs.comp ContinuousLinearMap.continuous_det).continuousOn
  refine memLp_top_of_bound hcont.aestronglyMeasurable (max B 0) ?_
  filter_upwards [hae_norm] with z hz
  rw [Real.norm_eq_abs, abs_abs]
  have hmem : fderiv ℝ Ψ z ∈ Metric.closedBall 0 M := by simpa [mem_closedBall_zero_iff] using hz
  exact (hB ⟨fderiv ℝ Ψ z, hmem, rfl⟩).trans (le_max_left B 0)

private lemma setIntegral_chmcPushforwardDensity_core {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π J : PhaseSpace[d] → ℝ} (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hf₁ : Integrable (fun z ↦ chmcAcceptRate Ψ π J z * π z) volume)
    (hf₂ : Integrable (fun z ↦ (1 - chmcAcceptRate Ψ π J z) * π z) volume) :
    Integrable (chmcPushforwardDensity Ψ π J) volume ∧
      ∀ {S : Set (PhaseSpace[d])}, MeasurableSet S →
        ∫ z' in S, chmcPushforwardDensity Ψ π J z' ∂volume =
          ∫ z, (chmcAcceptRate Ψ π J z * S.indicator 1 (Ψ z) +
            (1 - chmcAcceptRate Ψ π J z) * S.indicator 1 (momentumFlip z)) * π z ∂volume := by
  have hhaar := phaseSpace_volume_isAddHaarMeasure d
  let Ψinv := momentumFlip ∘ Ψ ∘ momentumFlip
  have hΨinv_diff : Differentiable ℝ Ψinv :=
    (contDiff_momentumFlip_comp_momentumFlip hΨ).differentiable one_ne_zero
  have hinj : Function.Injective Ψinv :=
    (rightInverse_momentumFlip_comp_momentumFlip hR).injective
  have himg_univ : Ψinv '' univ = univ := by
    ext z
    exact ⟨fun _ ↦ mem_univ z, fun _ ↦ ⟨Ψ z, mem_univ _,
      leftInverse_momentumFlip_comp_momentumFlip hR z⟩⟩
  have hg₁_int : Integrable (fun z' ↦ chmcAcceptRate Ψ π J (Ψinv z') * π (Ψinv z') *
      |(fderiv ℝ Ψ (momentumFlip z')).det|) volume := by
    have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun z' _ ↦ (hΨinv_diff z').hasFDerivAt.hasFDerivWithinAt) hinj.injOn
      (fun z ↦ chmcAcceptRate Ψ π J z * π z)
    rw [himg_univ, integrableOn_univ, integrableOn_univ] at hiff
    refine (hiff.mp hf₁).congr (Eventually.of_forall fun z' ↦ ?_)
    simp only [smul_eq_mul, Ψinv]
    rw [abs_det_fderiv_momentumFlip_comp_momentumFlip hΨ z']
    ring
  have hg₂_int : Integrable (fun z' ↦ (1 - chmcAcceptRate Ψ π J (momentumFlip z')) *
      π (momentumFlip z')) volume :=
    measurePreserving_momentumFlip_volume.integrable_comp_of_integrable hf₂
  refine ⟨hg₁_int.add hg₂_int, fun {S} hS ↦ ?_⟩
  have hΨ_meas : Measurable Ψ := hΨ.continuous.measurable
  have himg_S : Ψinv '' S = Ψ ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨z', hz', rfl⟩
      have h := rightInverse_momentumFlip_comp_momentumFlip hR z'
      simpa [Ψinv] using h.symm ▸ hz'
    · intro hz
      exact ⟨Ψ z, hz, leftInverse_momentumFlip_comp_momentumFlip hR z⟩
  have hcov₁ := integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun z' _ ↦ (hΨinv_diff z').hasFDerivAt.hasFDerivWithinAt) hinj.injOn
    (fun z ↦ chmcAcceptRate Ψ π J z * π z)
  rw [himg_S, ← integral_indicator (hΨ_meas hS)] at hcov₁
  have hcov₁' : ∫ z' in S, chmcAcceptRate Ψ π J (Ψinv z') * π (Ψinv z') *
      |(fderiv ℝ Ψ (momentumFlip z')).det| ∂volume =
      ∫ z, chmcAcceptRate Ψ π J z * S.indicator 1 (Ψ z) * π z ∂volume := by
    have hrew : ∫ z' in S, |(fderiv ℝ Ψinv z').det| • (chmcAcceptRate Ψ π J (Ψinv z') *
        π (Ψinv z')) ∂volume = ∫ z' in S, chmcAcceptRate Ψ π J (Ψinv z') * π (Ψinv z') *
        |(fderiv ℝ Ψ (momentumFlip z')).det| ∂volume := by
      refine setIntegral_congr_fun hS fun z' _ ↦ ?_
      simp only [smul_eq_mul, Ψinv]
      rw [abs_det_fderiv_momentumFlip_comp_momentumFlip hΨ z']
      ring
    rw [← hrew, ← hcov₁]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : Ψ z ∈ S <;> simp [hz, mul_comm]
  have hcov₂ : ∫ z' in S, (1 - chmcAcceptRate Ψ π J (momentumFlip z')) *
      π (momentumFlip z') ∂volume =
      ∫ z, (1 - chmcAcceptRate Ψ π J z) * S.indicator 1 (momentumFlip z) * π z ∂volume := by
    rw [← integral_indicator hS]
    have hmp := measurePreserving_momentumFlip_volume (ι := Fin d)
    rw [← hmp.integral_comp
      (measurable_momentumFlip.measurableEmbedding momentumFlip_involutive.injective)
      (fun y ↦ S.indicator (fun z' ↦ (1 - chmcAcceptRate Ψ π J (momentumFlip z')) *
        π (momentumFlip z')) y)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : momentumFlip z ∈ S <;> simp [hz, momentumFlip_momentumFlip, mul_comm]
  have hdecomp : chmcPushforwardDensity Ψ π J =
      (fun z' ↦ chmcAcceptRate Ψ π J (Ψinv z') * π (Ψinv z') *
        |(fderiv ℝ Ψ (momentumFlip z')).det|) +
      (fun z' ↦ (1 - chmcAcceptRate Ψ π J (momentumFlip z')) * π (momentumFlip z')) := rfl
  have hi₁' : Integrable (fun z ↦ chmcAcceptRate Ψ π J z * S.indicator 1 (Ψ z) * π z) volume := by
    refine (hf₁.indicator (hΨ_meas hS)).congr (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : Ψ z ∈ S <;> simp [hz, mul_comm]
  have hi₂' : Integrable (fun z ↦ (1 - chmcAcceptRate Ψ π J z) *
      S.indicator 1 (momentumFlip z) * π z) volume := by
    refine (hf₂.indicator (measurable_momentumFlip hS)).congr (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : momentumFlip z ∈ S <;> simp [hz, mul_comm]
  rw [hdecomp]
  change ∫ z' in S, (fun z' ↦ chmcAcceptRate Ψ π J (Ψinv z') * π (Ψinv z') *
      |(fderiv ℝ Ψ (momentumFlip z')).det|) z' +
      (fun z' ↦ (1 - chmcAcceptRate Ψ π J (momentumFlip z')) * π (momentumFlip z')) z' ∂volume = _
  rw [integral_add hg₁_int.integrableOn hg₂_int.integrableOn, hcov₁', hcov₂,
    ← integral_add hi₁' hi₂']
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  ring

private lemma integrable_one_sub_chmcAcceptRate_mul {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π J : PhaseSpace[d] → ℝ} (hπ_int : Integrable π volume)
    (hf₁ : Integrable (fun z ↦ chmcAcceptRate Ψ π J z * π z) volume) :
    Integrable (fun z ↦ (1 - chmcAcceptRate Ψ π J z) * π z) volume := by
  refine (hπ_int.sub hf₁).congr (Eventually.of_forall fun z ↦ ?_)
  change π z - chmcAcceptRate Ψ π J z * π z = (1 - chmcAcceptRate Ψ π J z) * π z
  ring

private lemma integrable_chmcAcceptRate_mul_of_nonneg {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π J : PhaseSpace[d] → ℝ} (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hπ_int : Integrable π volume) (hπ_nonneg : ∀ z, 0 ≤ π z)
    (hJ_meas : AEStronglyMeasurable J volume) (hJ_nonneg : ∀ z, 0 ≤ J z) :
    Integrable (fun z ↦ chmcAcceptRate Ψ π J z * π z) volume := by
  have hα_meas := aestronglyMeasurable_chmcAcceptRate hR hΨ hπ_int.aestronglyMeasurable hJ_meas
  refine hπ_int.mono' (hα_meas.mul hπ_int.aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
  have h0 := chmcAcceptRate_nonneg Ψ (hπ_nonneg z) (hπ_nonneg (Ψ z)) (hJ_nonneg z)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (hπ_nonneg z))]
  exact mul_le_of_le_one_left (hπ_nonneg z) (chmcAcceptRate_le_one Ψ π J z)

/-- Integrability of `chmcPushforwardDensity` when $0 \le \pi \in L^1$ and
$0 \le J$ is almost everywhere strongly measurable. -/
theorem integrable_chmcPushforwardDensity_of_nonneg {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π J : PhaseSpace[d] → ℝ} (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hπ_int : Integrable π volume) (hπ_nonneg : ∀ z, 0 ≤ π z)
    (hJ_meas : AEStronglyMeasurable J volume) (hJ_nonneg : ∀ z, 0 ≤ J z) :
    Integrable (chmcPushforwardDensity Ψ π J) volume := by
  have hf₁ := integrable_chmcAcceptRate_mul_of_nonneg hR hΨ hπ_int hπ_nonneg hJ_meas hJ_nonneg
  exact (setIntegral_chmcPushforwardDensity_core hR hΨ hf₁
    (integrable_one_sub_chmcAcceptRate_mul hπ_int hf₁)).1

/-- Measure-theoretic change-of-variables formula for `chmcPushforwardDensity`
when $0 \le \pi \in L^1$ and $0 \le J$. -/
theorem setIntegral_chmcPushforwardDensity_of_nonneg {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π J : PhaseSpace[d] → ℝ} (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hπ_int : Integrable π volume) (hπ_nonneg : ∀ z, 0 ≤ π z)
    (hJ_meas : AEStronglyMeasurable J volume) (hJ_nonneg : ∀ z, 0 ≤ J z)
    {S : Set (PhaseSpace[d])} (hS : MeasurableSet S) :
    ∫ z' in S, chmcPushforwardDensity Ψ π J z' ∂volume =
      ∫ z, (chmcAcceptRate Ψ π J z * S.indicator 1 (Ψ z) +
        (1 - chmcAcceptRate Ψ π J z) * S.indicator 1 (momentumFlip z)) * π z ∂volume := by
  have hf₁ := integrable_chmcAcceptRate_mul_of_nonneg hR hΨ hπ_int hπ_nonneg hJ_meas hJ_nonneg
  exact (setIntegral_chmcPushforwardDensity_core hR hΨ hf₁
    (integrable_one_sub_chmcAcceptRate_mul hπ_int hf₁)).2 hS

private lemma integrable_chmcAcceptRate_mul_of_memLp {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π J : PhaseSpace[d] → ℝ} (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hJΨ : MemLp (fun z ↦ fderiv ℝ Ψ z) ⊤ volume)
    (hπ_int : Integrable π volume) (hπ_nonneg : ∀ z, 0 ≤ π z) (hJ : MemLp J ⊤ volume) :
    Integrable (fun z ↦ chmcAcceptRate Ψ π J z * π z) volume := by
  have hhaar := phaseSpace_volume_isAddHaarMeasure d
  let Ψinv := momentumFlip ∘ Ψ ∘ momentumFlip
  have hΨinv_diff : Differentiable ℝ Ψinv :=
    (contDiff_momentumFlip_comp_momentumFlip hΨ).differentiable one_ne_zero
  have hinj : Function.Injective Ψinv :=
    (rightInverse_momentumFlip_comp_momentumFlip hR).injective
  have himg_univ : Ψinv '' univ = univ := by
    ext z
    exact ⟨fun _ ↦ mem_univ z, fun _ ↦ ⟨Ψ z, mem_univ _,
      leftInverse_momentumFlip_comp_momentumFlip hR z⟩⟩
  have hdet_lp : MemLp (fun z' ↦ |(fderiv ℝ Ψ (momentumFlip z')).det|) ⊤ volume :=
    (memLp_top_abs_det_fderiv hΨ hJΨ).comp_measurePreserving measurePreserving_momentumFlip_volume
  have hπΨ_int : Integrable (π ∘ Ψ) volume := by
    have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun z' _ ↦ (hΨinv_diff z').hasFDerivAt.hasFDerivWithinAt) hinj.injOn (π ∘ Ψ)
    rw [himg_univ, integrableOn_univ, integrableOn_univ] at hiff
    refine hiff.mpr ((hπ_int.mul_of_top_right hdet_lp).congr (Eventually.of_forall fun z' ↦ ?_))
    simp only [Function.comp_apply, smul_eq_mul, Pi.mul_apply]
    rw [rightInverse_momentumFlip_comp_momentumFlip hR z',
      abs_det_fderiv_momentumFlip_comp_momentumFlip hΨ z', mul_comm]
  have hmul : Integrable (fun z ↦ π (Ψ z) * |J z|) volume := by
    refine (hπΨ_int.mul_of_top_right hJ.abs).congr (Eventually.of_forall fun z ↦ ?_)
    change |J z| * π (Ψ z) = π (Ψ z) * |J z|; ring
  have hdom : Integrable (fun z ↦ π z + π (Ψ z) * |J z|) volume := hπ_int.add hmul
  have hα_meas := aestronglyMeasurable_chmcAcceptRate hR hΨ
    hπ_int.aestronglyMeasurable hJ.aestronglyMeasurable
  refine hdom.mono' (hα_meas.mul hπ_int.aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases eq_or_lt_of_le (hπ_nonneg z) with h0 | hpos
  · simp [← h0, mul_nonneg (hπ_nonneg (Ψ z)) (abs_nonneg (J z))]
  · have hmin : chmcAcceptRate Ψ π J z * π z = min (π z) (π (Ψ z) * J z) := by
      rw [chmcAcceptRate_def, min_mul_of_nonneg _ _ hpos.le, one_mul, mul_assoc,
        mul_comm (J z) (π z), ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
    rw [hmin]
    rcases le_total (π z) (π (Ψ z) * J z) with hle | hle
    · rw [min_eq_left hle, abs_of_nonneg hpos.le]
      exact le_add_of_nonneg_right (mul_nonneg (hπ_nonneg (Ψ z)) (abs_nonneg (J z)))
    · rw [min_eq_right hle, abs_mul, abs_of_nonneg (hπ_nonneg (Ψ z))]
      exact le_add_of_nonneg_left hpos.le

/-- Integrability of `chmcPushforwardDensity` when $\Psi$ is a $C^1$
$R$-reversible map with $D\Psi \in L^\infty$, $0 \le \pi \in L^1$, and $J \in L^\infty$. -/
theorem integrable_chmcPushforwardDensity {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π J : PhaseSpace[d] → ℝ} (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hJΨ : MemLp (fun z ↦ fderiv ℝ Ψ z) ⊤ volume)
    (hπ_int : Integrable π volume) (hπ_nonneg : ∀ z, 0 ≤ π z) (hJ : MemLp J ⊤ volume) :
    Integrable (chmcPushforwardDensity Ψ π J) volume := by
  have hf₁ := integrable_chmcAcceptRate_mul_of_memLp hR hΨ hJΨ hπ_int hπ_nonneg hJ
  exact (setIntegral_chmcPushforwardDensity_core hR hΨ hf₁
    (integrable_one_sub_chmcAcceptRate_mul hπ_int hf₁)).1

/-- Measure-theoretic change-of-variables identity equating the set integral of
`chmcPushforwardDensity` over any measurable set $S$ to the CHMC transition
integral against $\pi$. -/
theorem setIntegral_chmcPushforwardDensity {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π J : PhaseSpace[d] → ℝ} (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hJΨ : MemLp (fun z ↦ fderiv ℝ Ψ z) ⊤ volume)
    (hπ_int : Integrable π volume) (hπ_nonneg : ∀ z, 0 ≤ π z) (hJ : MemLp J ⊤ volume)
    {S : Set (PhaseSpace[d])} (hS : MeasurableSet S) :
    ∫ z' in S, chmcPushforwardDensity Ψ π J z' ∂volume =
      ∫ z, (chmcAcceptRate Ψ π J z * S.indicator 1 (Ψ z) +
        (1 - chmcAcceptRate Ψ π J z) * S.indicator 1 (momentumFlip z)) * π z ∂volume := by
  have hf₁ := integrable_chmcAcceptRate_mul_of_memLp hR hΨ hJΨ hπ_int hπ_nonneg hJ
  exact (setIntegral_chmcPushforwardDensity_core hR hΨ hf₁
    (integrable_one_sub_chmcAcceptRate_mul hπ_int hf₁)).2 hS

/-- Exact Radon–Nikodym pushforward representation: when $0 \le \pi \in L^1$ and $0 \le J$ are
measurable, binding `volume.withDensity (ENNReal.ofReal ∘ π)` along
`chmcTransitionKernel` yields
`volume.withDensity (ENNReal.ofReal ∘ chmcPushforwardDensity Ψ π J)`. -/
theorem withDensity_chmcPushforwardDensity_eq_bind {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π J : PhaseSpace[d] → ℝ} (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hπ_meas : Measurable π) (hπ_int : Integrable π volume) (hπ_nonneg : ∀ z, 0 ≤ π z)
    (hJ_meas : Measurable J) (hJ_nonneg : ∀ z, 0 ≤ J z) :
    (volume.withDensity (fun z ↦ ENNReal.ofReal (π z))).bind
        (chmcTransitionKernel Ψ momentumFlip π J) =
      volume.withDensity (fun z' ↦ ENNReal.ofReal (chmcPushforwardDensity Ψ π J z')) := by
  have hΨ_meas : Measurable Ψ := hΨ.continuous.measurable
  ext S hS
  rw [Measure.bind_apply hS (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul _ hπ_meas.ennreal_ofReal
      (Kernel.measurable_coe _ hS),
    withDensity_apply _ hS]
  have hd_int := (integrable_chmcPushforwardDensity_of_nonneg hR hΨ hπ_int hπ_nonneg
    hJ_meas.aestronglyMeasurable hJ_nonneg).integrableOn (s := S)
  rw [← ofReal_integral_eq_lintegral_ofReal hd_int
    (Eventually.of_forall fun z' ↦ chmcPushforwardDensity_nonneg Ψ hπ_nonneg hJ_nonneg z'),
    setIntegral_chmcPushforwardDensity_of_nonneg hR hΨ hπ_int hπ_nonneg
      hJ_meas.aestronglyMeasurable hJ_nonneg hS]
  let indS : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    S.indicator (fun _ ↦ (1 : ℝ))
  have h_rhs_int : Integrable (fun z ↦ (chmcAcceptRate Ψ π J z * indS (Ψ z) +
      (1 - chmcAcceptRate Ψ π J z) * indS (momentumFlip z)) * π z) volume := by
    have hα_meas := measurable_chmcAcceptRate hΨ_meas hπ_meas hJ_meas
    have hm : Measurable (fun z ↦ chmcAcceptRate Ψ π J z * indS (Ψ z) +
        (1 - chmcAcceptRate Ψ π J z) * indS (momentumFlip z)) :=
      (hα_meas.mul ((measurable_const.indicator hS).comp hΨ_meas)).add
        ((measurable_const.sub hα_meas).mul
          ((measurable_const.indicator hS).comp measurable_momentumFlip))
    refine hπ_int.mono' (hm.mul hπ_meas).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    have h0 := chmcAcceptRate_nonneg Ψ (hπ_nonneg z) (hπ_nonneg (Ψ z)) (hJ_nonneg z)
    have h1 := sub_nonneg.mpr (chmcAcceptRate_le_one Ψ π J z)
    have hiΨ : 0 ≤ indS (Ψ z) ∧ indS (Ψ z) ≤ 1 := by
      dsimp [indS]; by_cases hz : Ψ z ∈ S <;> simp [hz]
    have hiR : 0 ≤ indS (momentumFlip z) ∧ indS (momentumFlip z) ≤ 1 := by
      dsimp [indS]; by_cases hz : momentumFlip z ∈ S <;> simp [hz]
    have hsum_nonneg : 0 ≤ chmcAcceptRate Ψ π J z * indS (Ψ z) +
        (1 - chmcAcceptRate Ψ π J z) * indS (momentumFlip z) :=
      add_nonneg (mul_nonneg h0 hiΨ.1) (mul_nonneg h1 hiR.1)
    have hsum_le : chmcAcceptRate Ψ π J z * indS (Ψ z) +
        (1 - chmcAcceptRate Ψ π J z) * indS (momentumFlip z) ≤ 1 := by
      calc chmcAcceptRate Ψ π J z * indS (Ψ z) +
            (1 - chmcAcceptRate Ψ π J z) * indS (momentumFlip z)
          ≤ chmcAcceptRate Ψ π J z * 1 + (1 - chmcAcceptRate Ψ π J z) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hiΨ.2 h0) (mul_le_mul_of_nonneg_left hiR.2 h1)
        _ = 1 := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsum_nonneg (hπ_nonneg z))]
    exact mul_le_of_le_one_left (hπ_nonneg z) hsum_le
  have h_rhs_nonneg : ∀ z, 0 ≤ (chmcAcceptRate Ψ π J z * indS (Ψ z) +
      (1 - chmcAcceptRate Ψ π J z) * indS (momentumFlip z)) * π z := fun z ↦ by
    have h0 := chmcAcceptRate_nonneg Ψ (hπ_nonneg z) (hπ_nonneg (Ψ z)) (hJ_nonneg z)
    have h1 := sub_nonneg.mpr (chmcAcceptRate_le_one Ψ π J z)
    have hiΨ : 0 ≤ indS (Ψ z) := by dsimp [indS]; by_cases hz : Ψ z ∈ S <;> simp [hz]
    have hiR : 0 ≤ indS (momentumFlip z) := by
      dsimp [indS]; by_cases hz : momentumFlip z ∈ S <;> simp [hz]
    exact mul_nonneg (add_nonneg (mul_nonneg h0 hiΨ) (mul_nonneg h1 hiR)) (hπ_nonneg z)
  have h_ofReal :=
    ofReal_integral_eq_lintegral_ofReal h_rhs_int (Eventually.of_forall h_rhs_nonneg)
  have h_ind_eq : (∫ z, (chmcAcceptRate Ψ π J z * S.indicator 1 (Ψ z) +
      (1 - chmcAcceptRate Ψ π J z) * S.indicator 1 (momentumFlip z)) * π z ∂volume) =
      ∫ z, (chmcAcceptRate Ψ π J z * indS (Ψ z) +
        (1 - chmcAcceptRate Ψ π J z) * indS (momentumFlip z)) * π z ∂volume := rfl
  rw [h_ind_eq, h_ofReal]
  refine lintegral_congr fun z ↦ ?_
  rw [Pi.mul_apply,
    chmcTransitionKernel_apply' hΨ_meas measurable_momentumFlip hπ_meas hJ_meas z hS,
    chmcClampedAcceptProb_eq_of_nonneg Ψ hπ_nonneg hJ_nonneg z]
  have h0 := chmcAcceptRate_nonneg Ψ (hπ_nonneg z) (hπ_nonneg (Ψ z)) (hJ_nonneg z)
  have h1 := sub_nonneg.mpr (chmcAcceptRate_le_one Ψ π J z)
  have hiΨ : S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Ψ z) = ENNReal.ofReal (indS (Ψ z)) := by
    dsimp [indS]; by_cases hz : Ψ z ∈ S <;> simp [hz]
  have hiR : S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (momentumFlip z) =
      ENNReal.ofReal (indS (momentumFlip z)) := by
    dsimp [indS]; by_cases hz : momentumFlip z ∈ S <;> simp [hz]
  have hiΨ0 : 0 ≤ indS (Ψ z) := by dsimp [indS]; by_cases hz : Ψ z ∈ S <;> simp [hz]
  have hiR0 : 0 ≤ indS (momentumFlip z) := by
    dsimp [indS]; by_cases hz : momentumFlip z ∈ S <;> simp [hz]
  change ENNReal.ofReal (π z) *
      (ENNReal.ofReal (chmcAcceptRate Ψ π J z) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Ψ z) +
        ENNReal.ofReal (1 - chmcAcceptRate Ψ π J z) *
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (momentumFlip z)) =
      ENNReal.ofReal ((chmcAcceptRate Ψ π J z * indS (Ψ z) +
        (1 - chmcAcceptRate Ψ π J z) * indS (momentumFlip z)) * π z)
  rw [hiΨ, hiR, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h1,
    ← ENNReal.ofReal_add (mul_nonneg h0 hiΨ0) (mul_nonneg h1 hiR0),
    ← ENNReal.ofReal_mul (hπ_nonneg z), mul_comm (π z)]

end PushforwardDensityAndBridge

section StationarityBounds

/-- Pointwise density-weighted prefactor
$W(z') = 2\pi(z') + \pi(\Psi(R(z'))) + \pi(z')\,|\det D\Psi(R(z'))|$ appearing in the
stationarity error bound of compressible Hamiltonian Monte Carlo on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def chmcStationarityWeight {d : ℕ} (Ψ : PhaseSpace[d] → PhaseSpace[d])
    (π : PhaseSpace[d] → ℝ) (z' : PhaseSpace[d]) : ℝ :=
  2 * π z' + π (Ψ (momentumFlip z')) + π z' * |(fderiv ℝ Ψ (momentumFlip z')).det|

/-- Definitional unfolding of `chmcStationarityWeight`. -/
theorem chmcStationarityWeight_def {d : ℕ} (Ψ : PhaseSpace[d] → PhaseSpace[d])
    (π : PhaseSpace[d] → ℝ) (z' : PhaseSpace[d]) :
    chmcStationarityWeight Ψ π z' =
      2 * π z' + π (Ψ (momentumFlip z')) + π z' * |(fderiv ℝ Ψ (momentumFlip z')).det| := rfl

/-- When $0 \le \pi$ everywhere, `chmcStationarityWeight` is nonnegative. -/
theorem chmcStationarityWeight_nonneg {d : ℕ} (Ψ : PhaseSpace[d] → PhaseSpace[d])
    {π : PhaseSpace[d] → ℝ} (hπ : ∀ z, 0 ≤ π z) (z' : PhaseSpace[d]) :
    0 ≤ chmcStationarityWeight Ψ π z' := by
  have := hπ z'; have := hπ (Ψ (momentumFlip z')); rw [chmcStationarityWeight_def]; positivity

/-- Essential-supremum stationarity error prefactor
$C_{\mathrm{ess}}(z') = W(z')\,\|\varepsilon\|_{L^\infty(\mathrm{volume})}$ on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def chmcStationarityConstEssSup {d : ℕ}
    (Ψ : PhaseSpace[d] → PhaseSpace[d]) (π ε : PhaseSpace[d] → ℝ) (z' : PhaseSpace[d]) : ℝ :=
  chmcStationarityWeight Ψ π z' * (eLpNormEssSup ε volume).toReal

/-- Definitional unfolding of `chmcStationarityConstEssSup`. -/
theorem chmcStationarityConstEssSup_def {d : ℕ} (Ψ : PhaseSpace[d] → PhaseSpace[d])
    (π ε : PhaseSpace[d] → ℝ) (z' : PhaseSpace[d]) :
    chmcStationarityConstEssSup Ψ π ε z' =
      chmcStationarityWeight Ψ π z' * (eLpNormEssSup ε volume).toReal := rfl

/-- Pointwise-supremum stationarity error prefactor
$C_{\sup}(z') = W(z')\,\sup_{z \in \mathbb{R}^d \times \mathbb{R}^d} |\varepsilon(z)|$ on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def chmcStationarityConstSup {d : ℕ} (Ψ : PhaseSpace[d] → PhaseSpace[d])
    (π ε : PhaseSpace[d] → ℝ) (z' : PhaseSpace[d]) : ℝ :=
  chmcStationarityWeight Ψ π z' * sSup (Set.range fun z ↦ |ε z|)

/-- Definitional unfolding of `chmcStationarityConstSup`. -/
theorem chmcStationarityConstSup_def {d : ℕ} (Ψ : PhaseSpace[d] → PhaseSpace[d])
    (π ε : PhaseSpace[d] → ℝ) (z' : PhaseSpace[d]) :
    chmcStationarityConstSup Ψ π ε z' =
      chmcStationarityWeight Ψ π z' * sSup (Set.range fun z ↦ |ε z|) := rfl

private lemma abs_min_sub_min_le (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · rcases le_total a₂ b₂ with h | h <;> simp only [min_eq_left, min_eq_right, h]
    · linarith [min_le_left a₁ b₁, le_abs_self (a₁ - a₂), abs_nonneg (b₁ - b₂)]
    · linarith [min_le_right a₁ b₁, abs_nonneg (a₁ - a₂), le_abs_self (b₁ - b₂)]
  · rcases le_total a₁ b₁ with h | h <;> simp only [min_eq_left, min_eq_right, h]
    · linarith [min_le_left a₂ b₂, neg_le_abs (a₁ - a₂), abs_nonneg (b₁ - b₂)]
    · linarith [min_le_right a₂ b₂, abs_nonneg (a₁ - a₂), neg_le_abs (b₁ - b₂)]

private lemma abs_chmcPushforwardDensity_sub_le_pointwise_factor {d : ℕ}
    {Ψ : PhaseSpace[d] → PhaseSpace[d]} {π J ε : PhaseSpace[d] → ℝ} {s : ℝ}
    (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hpos : ∀ z, 0 < (fderiv ℝ Ψ z).det)
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_symm : π ∘ momentumFlip = π)
    (hdet : ∀ z, (fderiv ℝ Ψ z).det = J z + ε z * s) (z' : PhaseSpace[d]) :
    |chmcPushforwardDensity Ψ π J z' - π z'| ≤
      π (Ψ (momentumFlip z')) * |ε (momentumFlip z')| * |s| +
        π z' * (fderiv ℝ Ψ (momentumFlip z')).det *
          |ε (momentumFlip (Ψ (momentumFlip z')))| * |s| := by
  let v := momentumFlip z'
  let w := momentumFlip (Ψ v)
  let a := (fderiv ℝ Ψ v).det
  have ha_pos : 0 < a := hpos v
  have hπ_flip : ∀ u, π (momentumFlip u) = π u := fun u ↦ congrFun hπ_symm u
  have hπv : π v = π z' := hπ_flip z'
  have hπw : π w = π (Ψ v) := hπ_flip (Ψ v)
  have hΨw : Ψ w = z' := rightInverse_momentumFlip_comp_momentumFlip hR z'
  have hdiff_eq : chmcPushforwardDensity Ψ π J z' - π z' =
      chmcAcceptRate Ψ π J w * π w * a - chmcAcceptRate Ψ π J v * π z' := by
    rw [chmcPushforwardDensity_def]
    change chmcAcceptRate Ψ π J w * π w * |a| + (1 - chmcAcceptRate Ψ π J v) * π v - π z' = _
    rw [abs_of_pos ha_pos, hπv]; ring
  have hrhs_nonneg : 0 ≤ π (Ψ v) * |ε v| * |s| + π z' * a * |ε w| * |s| := by
    have hπ1 := hπ_nonneg (Ψ v); have hπ2 := hπ_nonneg z'; positivity
  rcases eq_or_lt_of_le (hπ_nonneg z') with hx0 | hx_pos
  · have hαw : chmcAcceptRate Ψ π J w = 0 := by rw [chmcAcceptRate_def, hΨw, ← hx0]; simp
    have hzero : chmcPushforwardDensity Ψ π J z' - π z' = 0 := by
      rw [hdiff_eq, hαw, ← hx0]; ring
    rw [hzero, abs_zero]; exact hrhs_nonneg
  · rcases eq_or_lt_of_le (hπ_nonneg (Ψ v)) with hy0 | hy_pos
    · have hπw0 : π w = 0 := hπw.trans hy0.symm
      have hαv : chmcAcceptRate Ψ π J v = 0 := by rw [chmcAcceptRate_def, ← hy0]; simp
      have hzero : chmcPushforwardDensity Ψ π J z' - π z' = 0 := by
        rw [hdiff_eq, hπw0, hαv]; ring
      rw [hzero, abs_zero]; exact hrhs_nonneg
    · have hdet_mul := det_fderiv_momentumFlip_comp_mul_self hR hΨ v
      have hJv : J v = a - ε v * s := by linarith [hdet v]
      have hJw_mul : J w * a = 1 - a * ε w * s := by have hw := hdet w; nlinarith
      have hterm₁ : chmcAcceptRate Ψ π J w * π w * a =
          min (π z' - π z' * a * ε w * s) (π (Ψ v) * a) := by
        rw [mul_assoc, chmcAcceptRate_def,
          min_mul_of_nonneg _ _ (mul_pos (hπw ▸ hy_pos) ha_pos).le, one_mul, hΨw, hπw]
        have hs : π z' / π (Ψ v) * J w * (π (Ψ v) * a) = π z' - π z' * a * ε w * s := by
          calc π z' / π (Ψ v) * J w * (π (Ψ v) * a)
              = (π z' / π (Ψ v) * π (Ψ v)) * (J w * a) := by ring
            _ = π z' - π z' * a * ε w * s := by
                rw [div_mul_cancel₀ _ hy_pos.ne', hJw_mul]; ring
        rw [hs, min_comm]
      have hterm₂ : chmcAcceptRate Ψ π J v * π z' =
          min (π z') (π (Ψ v) * a - π (Ψ v) * ε v * s) := by
        rw [chmcAcceptRate_def, min_mul_of_nonneg _ _ hx_pos.le, one_mul, hπv]
        have hs : π (Ψ v) / π z' * J v * π z' = π (Ψ v) * a - π (Ψ v) * ε v * s := by
          calc π (Ψ v) / π z' * J v * π z' = (π (Ψ v) / π z' * π z') * J v := by ring
            _ = π (Ψ v) * a - π (Ψ v) * ε v * s := by
                rw [div_mul_cancel₀ _ hx_pos.ne', hJv]; ring
        rw [hs]
      rw [hdiff_eq, hterm₁, hterm₂]
      refine (abs_min_sub_min_le _ _ _ _).trans_eq ?_
      have h₁ : |(π z' - π z' * a * ε w * s) - π z'| = π z' * a * |ε w| * |s| := by
        rw [show (π z' - π z' * a * ε w * s) - π z' = -(π z' * a * ε w * s) by ring,
          abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hx_pos, abs_of_pos ha_pos]
      have h₂ : |π (Ψ v) * a - (π (Ψ v) * a - π (Ψ v) * ε v * s)| =
          π (Ψ v) * |ε v| * |s| := by
        have hsub : π (Ψ v) * a - (π (Ψ v) * a - π (Ψ v) * ε v * s) =
            π (Ψ v) * ε v * s := by ring
        rw [hsub, abs_mul, abs_mul, abs_of_pos hy_pos]
      rw [h₁, h₂, add_comm]

/-- Sharp pointwise stationarity discrepancy bound for compressible Hamiltonian Monte Carlo: if
$\Psi$ is $C^1$, $R$-reversible, and orientation-preserving ($\det D\Psi > 0$ everywhere),
$0 \le \pi$ satisfies $\pi \circ R = \pi$, and $\det D\Psi(z) = J(z) + \varepsilon(z)\,\tau^q$
everywhere, then $|\mathrm{chmcPushforwardDensity}\,\Psi\,\pi\,J(z') - \pi(z')|$ is bounded by
$\pi(\Psi(R(z')))\,|\varepsilon(R(z'))|\,|\tau|^q +
\pi(z')\,\det D\Psi(R(z'))\,|\varepsilon(R(\Psi(R(z'))))|\,|\tau|^q$. -/
theorem abs_chmcPushforwardDensity_sub_le_pointwise {d q : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π J ε : PhaseSpace[d] → ℝ} {τ : ℝ}
    (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hpos : ∀ z, 0 < (fderiv ℝ Ψ z).det)
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_symm : π ∘ momentumFlip = π)
    (hdet : ∀ z, (fderiv ℝ Ψ z).det = J z + ε z * τ ^ q) (z' : PhaseSpace[d]) :
    |chmcPushforwardDensity Ψ π J z' - π z'| ≤
      π (Ψ (momentumFlip z')) * |ε (momentumFlip z')| * |τ| ^ q +
        π z' * (fderiv ℝ Ψ (momentumFlip z')).det *
          |ε (momentumFlip (Ψ (momentumFlip z')))| * |τ| ^ q := by
  simpa [abs_pow] using
    abs_chmcPushforwardDensity_sub_le_pointwise_factor hR hΨ hpos hπ_nonneg hπ_symm hdet z'

/-- Exact density stationarity for compressible Hamiltonian Monte Carlo: when $J$ equals the exact
positive Jacobian determinant $\det D\Psi > 0$ of a $C^1$ $R$-reversible map $\Psi$ and $0 \le \pi$
satisfies $\pi \circ R = \pi$, `chmcPushforwardDensity` equals $\pi$ pointwise everywhere without
requiring detailed balance. -/
theorem chmcPushforwardDensity_eq_of_eq_det {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π J : PhaseSpace[d] → ℝ} (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hpos : ∀ z, 0 < (fderiv ℝ Ψ z).det) (hπ_nonneg : ∀ z, 0 ≤ π z)
    (hπ_symm : π ∘ momentumFlip = π) (hJ : ∀ z, J z = (fderiv ℝ Ψ z).det) (z' : PhaseSpace[d]) :
    chmcPushforwardDensity Ψ π J z' = π z' := by
  have h := abs_chmcPushforwardDensity_sub_le_pointwise (q := 1) (J := J) (ε := 0) (τ := 0)
    hR hΨ hpos hπ_nonneg hπ_symm (fun z ↦ by rw [hJ z]; simp) z'
  simp only [Pi.zero_apply, abs_zero, mul_zero, zero_mul, add_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Exact measure invariance of `chmcTransitionKernel` with respect to
`volume.withDensity (ENNReal.ofReal ∘ π)` when $J$ equals the exact positive Jacobian determinant
$\det D\Psi > 0$ of a $C^1$ $R$-reversible map $\Psi$ and $0 \le \pi \in L^1(\mathrm{volume})$ is
measurable with $\pi \circ R = \pi$. -/
theorem invariant_chmcTransitionKernel_of_eq_det {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π J : PhaseSpace[d] → ℝ} (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hpos : ∀ z, 0 < (fderiv ℝ Ψ z).det) (hπ_meas : Measurable π) (hπ_int : Integrable π volume)
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_symm : π ∘ momentumFlip = π)
    (hJ : ∀ z, J z = (fderiv ℝ Ψ z).det) :
    Kernel.Invariant (chmcTransitionKernel Ψ momentumFlip π J)
      (volume.withDensity (fun z ↦ ENNReal.ofReal (π z))) := by
  have hJ_meas : Measurable J := (funext hJ) ▸
    (ContinuousLinearMap.continuous_det.comp (hΨ.continuous_fderiv one_ne_zero)).measurable
  have hJ_nonneg : ∀ z, 0 ≤ J z := fun z ↦ hJ z ▸ (hpos z).le
  rw [Kernel.Invariant,
    withDensity_chmcPushforwardDensity_eq_bind hR hΨ hπ_meas hπ_int hπ_nonneg hJ_meas hJ_nonneg]
  congr 1; ext z'
  rw [chmcPushforwardDensity_eq_of_eq_det hR hΨ hpos hπ_nonneg hπ_symm hJ z']

private lemma ae_abs_le_toReal_eLpNormEssSup {d : ℕ} {f : PhaseSpace[d] → ℝ}
    (hf : MemLp f ⊤ volume) : ∀ᵐ z ∂volume, |f z| ≤ (eLpNormEssSup f volume).toReal := by
  have hne_top : eLpNormEssSup f volume ≠ ⊤ :=
    (eLpNorm_exponent_top hf.aestronglyMeasurable ▸ hf.eLpNorm_lt_top).ne
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with z hz
  have h := ENNReal.toReal_mono hne_top hz
  rwa [toReal_eNorm, Real.norm_eq_abs] at h

private lemma forall_of_ae_isClosed {d : ℕ} {P : PhaseSpace[d] → Prop}
    (hclosed : IsClosed {z | P z}) (hae : ∀ᵐ z ∂(volume : Measure (PhaseSpace[d])), P z)
    (z : PhaseSpace[d]) : P z := by
  have hhaar := phaseSpace_volume_isAddHaarMeasure d
  have huniv : {w | P w} = univ := hclosed.ae_eq_univ_iff_eq.mp (ae_eq_univ.mpr hae)
  exact Set.ext_iff.mp huniv z |>.mpr (mem_univ z)

/-- Every continuous function $\varepsilon \in L^\infty(\mathrm{volume})$ on
$\mathbb{R}^d \times \mathbb{R}^d$ has bounded absolute range with pointwise supremum at most
$\|\varepsilon\|_{L^\infty(\mathrm{volume})}$. -/
theorem bddAbove_range_abs_of_continuous_of_memLp_top {d : ℕ} {ε : PhaseSpace[d] → ℝ}
    (hε_cont : Continuous ε) (hε : MemLp ε ⊤ volume) :
    BddAbove (Set.range fun z ↦ |ε z|) ∧
      sSup (Set.range fun z ↦ |ε z|) ≤ (eLpNormEssSup ε volume).toReal := by
  have hbound : ∀ z, |ε z| ≤ (eLpNormEssSup ε volume).toReal :=
    forall_of_ae_isClosed (isClosed_le (continuous_abs.comp hε_cont) continuous_const)
      (ae_abs_le_toReal_eLpNormEssSup hε)
  refine ⟨⟨(eLpNormEssSup ε volume).toReal, ?_⟩, csSup_le (range_nonempty _) ?_⟩ <;>
    · rintro _ ⟨z, rfl⟩; exact hbound z

private lemma pairwise_err_le_weight_mul {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π : PhaseSpace[d] → ℝ} {e₁ e₂ B r : ℝ} {z' : PhaseSpace[d]}
    (ha_pos : 0 < (fderiv ℝ Ψ (momentumFlip z')).det)
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hB : 0 ≤ B) (hr : 0 ≤ r) (he₁ : e₁ ≤ B) (he₂ : e₂ ≤ B) :
    π (Ψ (momentumFlip z')) * e₁ * r + π z' * (fderiv ℝ Ψ (momentumFlip z')).det * e₂ * r ≤
      chmcStationarityWeight Ψ π z' * B * r := by
  rw [chmcStationarityWeight_def, abs_of_pos ha_pos]
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he₁ (hπ_nonneg (Ψ (momentumFlip z')))) hr
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he₂ (mul_nonneg (hπ_nonneg z') ha_pos.le)) hr
  have h₃ : 0 ≤ 2 * π z' * B * r :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hπ_nonneg z')) hB) hr
  linarith

/-- Pointwise stationarity error bound for compressible Hamiltonian Monte Carlo with $m$-term
approximate determinant $J_m$: when $\Psi$ is $C^1$, $R$-reversible, and satisfies
$\det D\Psi > 0$ everywhere, $\varepsilon$ has bounded absolute range, and $0 \le \pi$ satisfies
$\pi \circ R = \pi$, the pushforward density discrepancy at every $z'$ is at most
`chmcStationarityConstSup Ψ π ε z' * |τ| ^ ((m + 1) * p)`. -/
theorem abs_chmcPushforwardDensity_sub_le {d m p : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {c : Fin m → PhaseSpace[d] → ℝ} {ε π : PhaseSpace[d] → ℝ} {τ : ℝ}
    (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hdet : ∀ z, (fderiv ℝ Ψ z).det = chmcApproxDet m p c τ z + ε z * τ ^ ((m + 1) * p))
    (hpos : ∀ z, 0 < (fderiv ℝ Ψ z).det) (hε_bdd : BddAbove (Set.range fun z ↦ |ε z|))
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_symm : π ∘ momentumFlip = π) (z' : PhaseSpace[d]) :
    |chmcPushforwardDensity Ψ π (chmcApproxDet m p c τ) z' - π z'| ≤
      chmcStationarityConstSup Ψ π ε z' * |τ| ^ ((m + 1) * p) := by
  have hle : ∀ u, |ε u| ≤ sSup (Set.range fun z ↦ |ε z|) := fun u ↦ le_csSup hε_bdd ⟨u, rfl⟩
  rw [chmcStationarityConstSup_def]
  exact (abs_chmcPushforwardDensity_sub_le_pointwise hR hΨ hpos hπ_nonneg hπ_symm hdet z').trans
    (pairwise_err_le_weight_mul (hpos _) hπ_nonneg ((abs_nonneg (ε z')).trans (hle z'))
      (pow_nonneg (abs_nonneg τ) _) (hle _) (hle _))

private lemma memLp_top_chmcStationarityWeight {d : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {π : PhaseSpace[d] → ℝ} (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hJΨ : MemLp (fun z ↦ fderiv ℝ Ψ z) ⊤ volume) (hπ_bdd : MemLp π ⊤ volume) :
    MemLp (chmcStationarityWeight Ψ π) ⊤ volume := by
  have qmpR : QuasiMeasurePreserving (momentumFlip : PhaseSpace[d] → PhaseSpace[d]) volume volume :=
    measurePreserving_momentumFlip_volume.quasiMeasurePreserving
  have qmpΨ := quasiMeasurePreserving_of_momentumFlip_reversible hR hΨ
  have h₂ : MemLp (fun z' ↦ π (Ψ (momentumFlip z'))) ⊤ volume := by
    refine memLp_top_of_bound
      (hπ_bdd.aestronglyMeasurable.comp_quasiMeasurePreserving (qmpΨ.comp qmpR))
      (eLpNormEssSup π volume).toReal ?_
    filter_upwards [(qmpΨ.comp qmpR).ae (ae_abs_le_toReal_eLpNormEssSup hπ_bdd)] with z' hz'
    simpa [Real.norm_eq_abs] using hz'
  have hdet_bdd : MemLp (fun z' ↦ |(fderiv ℝ Ψ (momentumFlip z')).det|) ⊤ volume :=
    (memLp_top_abs_det_fderiv hΨ hJΨ).comp_measurePreserving measurePreserving_momentumFlip_volume
  have h₃ : MemLp (fun z' ↦ π z' * |(fderiv ℝ Ψ (momentumFlip z')).det|) ⊤ volume := by
    let Mπ := max (eLpNormEssSup π volume).toReal 0
    let Md := max (eLpNormEssSup (fun z' ↦ |(fderiv ℝ Ψ (momentumFlip z')).det|) volume).toReal 0
    refine memLp_top_of_bound (hπ_bdd.aestronglyMeasurable.mul hdet_bdd.aestronglyMeasurable)
      (Mπ * Md) ?_
    filter_upwards [ae_abs_le_toReal_eLpNormEssSup hπ_bdd,
      ae_abs_le_toReal_eLpNormEssSup hdet_bdd] with z' hπz hdz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hπz.trans (le_max_left _ 0)) (hdz.trans (le_max_left _ 0))
      (abs_nonneg _) (le_max_right _ 0)
  exact ((hπ_bdd.const_mul 2).add h₂).add h₃

private lemma ae_abs_chmcPushforwardDensity_sub_le_of_factor {d : ℕ}
    {Ψ : PhaseSpace[d] → PhaseSpace[d]} {J ε π : PhaseSpace[d] → ℝ} {s : ℝ}
    (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hJΨ : MemLp (fun z ↦ fderiv ℝ Ψ z) ⊤ volume)
    (hJ : MemLp J ⊤ volume) (hε : MemLp ε ⊤ volume)
    (hdet : ∀ z, (fderiv ℝ Ψ z).det = J z + ε z * s)
    (hpos : ∀ z, 0 < (fderiv ℝ Ψ z).det)
    (hπ_int : Integrable π volume) (hπ_bdd : MemLp π ⊤ volume)
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_symm : π ∘ momentumFlip = π) :
    Integrable (chmcPushforwardDensity Ψ π J) volume ∧
      MemLp (chmcStationarityConstEssSup Ψ π ε) ⊤ volume ∧
      ∀ᵐ z' ∂volume,
        |chmcPushforwardDensity Ψ π J z' - π z'| ≤
          chmcStationarityConstEssSup Ψ π ε z' * |s| := by
  refine ⟨integrable_chmcPushforwardDensity hR hΨ hJΨ hπ_int hπ_nonneg hJ,
    (memLp_top_chmcStationarityWeight hR hΨ hJΨ hπ_bdd).mul_const _, ?_⟩
  have qmpR : QuasiMeasurePreserving (momentumFlip : PhaseSpace[d] → PhaseSpace[d]) volume volume :=
    measurePreserving_momentumFlip_volume.quasiMeasurePreserving
  have qmpΨ := quasiMeasurePreserving_of_momentumFlip_reversible hR hΨ
  have haeε := ae_abs_le_toReal_eLpNormEssSup hε
  filter_upwards [qmpR.ae haeε, (qmpR.comp (qmpΨ.comp qmpR)).ae haeε] with z' hε₁ hε₂
  rw [chmcStationarityConstEssSup_def]
  exact (abs_chmcPushforwardDensity_sub_le_pointwise_factor hR hΨ hpos hπ_nonneg hπ_symm hdet
      z').trans
    (pairwise_err_le_weight_mul (hpos _) hπ_nonneg ENNReal.toReal_nonneg (abs_nonneg s) hε₁ hε₂)

/-- Almost-everywhere $L^\infty$ stationarity error bound for compressible Hamiltonian Monte Carlo
with $m$-term approximate determinant $J_m$: under $R$-reversibility, $C^1$ regularity with
$D\Psi \in L^\infty$ and $\det D\Psi > 0$, $c_k, \varepsilon \in L^\infty$, and
$0 \le \pi \in L^1 \cap L^\infty$ with $\pi \circ R = \pi$, the pushforward density is integrable,
the essential-supremum prefactor belongs to $L^\infty$, and the stationarity error is bounded
almost everywhere by `chmcStationarityConstEssSup Ψ π ε z' * |τ| ^ ((m + 1) * p)`. -/
theorem ae_abs_chmcPushforwardDensity_sub_le {d m p : ℕ} {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {c : Fin m → PhaseSpace[d] → ℝ} {ε π : PhaseSpace[d] → ℝ} {τ : ℝ}
    (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hJΨ : MemLp (fun z ↦ fderiv ℝ Ψ z) ⊤ volume)
    (hc : ∀ k, MemLp (c k) ⊤ volume) (hε : MemLp ε ⊤ volume)
    (hdet : ∀ z, (fderiv ℝ Ψ z).det = chmcApproxDet m p c τ z + ε z * τ ^ ((m + 1) * p))
    (hpos : ∀ z, 0 < (fderiv ℝ Ψ z).det)
    (hπ_int : Integrable π volume) (hπ_bdd : MemLp π ⊤ volume)
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_symm : π ∘ momentumFlip = π) :
    Integrable (chmcPushforwardDensity Ψ π (chmcApproxDet m p c τ)) volume ∧
      MemLp (chmcStationarityConstEssSup Ψ π ε) ⊤ volume ∧
      ∀ᵐ z' ∂volume,
        |chmcPushforwardDensity Ψ π (chmcApproxDet m p c τ) z' - π z'| ≤
          chmcStationarityConstEssSup Ψ π ε z' * |τ| ^ ((m + 1) * p) := by
  simpa [abs_pow] using
    ae_abs_chmcPushforwardDensity_sub_le_of_factor hR hΨ hJΨ (memLp_top_chmcApproxDet hc τ)
      hε hdet hpos hπ_int hπ_bdd hπ_nonneg hπ_symm

/-- Fixed-step-size `chmcTransitionKernel` pushforward representation together with the
almost-everywhere $L^\infty$ stationarity error bound when `0 ≤ chmcApproxDet m p c τ` holds
everywhere and `c_k`, `π` are measurable. -/
theorem withDensity_chmcPushforwardDensity_eq_bind_and_ae_abs_sub_le {d m p : ℕ}
    {Ψ : PhaseSpace[d] → PhaseSpace[d]}
    {c : Fin m → PhaseSpace[d] → ℝ} {ε π : PhaseSpace[d] → ℝ} {τ : ℝ}
    (hR : momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id) (hΨ : ContDiff ℝ 1 Ψ)
    (hJΨ : MemLp (fun z ↦ fderiv ℝ Ψ z) ⊤ volume)
    (hc_meas : ∀ k, Measurable (c k)) (hc : ∀ k, MemLp (c k) ⊤ volume)
    (hε : MemLp ε ⊤ volume)
    (hdet : ∀ z, (fderiv ℝ Ψ z).det = chmcApproxDet m p c τ z + ε z * τ ^ ((m + 1) * p))
    (hpos : ∀ z, 0 < (fderiv ℝ Ψ z).det)
    (hJ_nonneg : ∀ z, 0 ≤ chmcApproxDet m p c τ z)
    (hπ_meas : Measurable π) (hπ_int : Integrable π volume) (hπ_bdd : MemLp π ⊤ volume)
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_symm : π ∘ momentumFlip = π) :
    (volume.withDensity (fun z ↦ ENNReal.ofReal (π z))).bind
        (chmcTransitionKernel Ψ momentumFlip π (chmcApproxDet m p c τ)) =
      volume.withDensity
        (fun z' ↦ ENNReal.ofReal (chmcPushforwardDensity Ψ π (chmcApproxDet m p c τ) z')) ∧
      Integrable (chmcPushforwardDensity Ψ π (chmcApproxDet m p c τ)) volume ∧
      MemLp (chmcStationarityConstEssSup Ψ π ε) ⊤ volume ∧
      ∀ᵐ z' ∂volume,
        |chmcPushforwardDensity Ψ π (chmcApproxDet m p c τ) z' - π z'| ≤
          chmcStationarityConstEssSup Ψ π ε z' * |τ| ^ ((m + 1) * p) :=
  ⟨withDensity_chmcPushforwardDensity_eq_bind hR hΨ hπ_meas hπ_int hπ_nonneg
      (measurable_chmcApproxDet hc_meas τ) hJ_nonneg,
    ae_abs_chmcPushforwardDensity_sub_le hR hΨ hJΨ hc hε hdet hpos
      hπ_int hπ_bdd hπ_nonneg hπ_symm⟩

private lemma eventually_ae_abs_chmcPushforwardDensity_core {d : ℕ} {l : Filter ℝ}
    {Ψ : ℝ → PhaseSpace[d] → PhaseSpace[d]} {J : ℝ → PhaseSpace[d] → ℝ}
    {ε : ℝ → PhaseSpace[d] → ℝ} {π : PhaseSpace[d] → ℝ} {s err : ℝ → ℝ} {R : ℝ}
    (hR : ∀ᶠ τ in l, momentumFlip ∘ Ψ τ ∘ momentumFlip ∘ Ψ τ = id)
    (hΨ : ∀ᶠ τ in l, ContDiff ℝ 1 (Ψ τ))
    (hJΨ : ∀ᶠ τ in l, MemLp (fun z ↦ fderiv ℝ (Ψ τ) z) ⊤ volume)
    (hJ_mem : ∀ᶠ τ in l, MemLp (J τ) ⊤ volume)
    (hε : ∀ᶠ τ in l, MemLp (ε τ) ⊤ volume)
    (hε_bdd : ∀ᶠ τ in l, (eLpNormEssSup (ε τ) volume).toReal ≤ R)
    (herr : ∀ᶠ τ in l, ∀ᵐ z ∂volume, |J τ z - 1| ≤ err τ)
    (hdet : ∀ᶠ τ in l, ∀ z, (fderiv ℝ (Ψ τ) z).det = J τ z + ε τ z * s τ)
    (hg_lt : ∀ᶠ τ in l, err τ + max R 0 * |s τ| < 1 / 2)
    (hπ_int : Integrable π volume) (hπ_bdd : MemLp π ⊤ volume)
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_symm : π ∘ momentumFlip = π) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ τ in l,
      (∀ z, 0 < (fderiv ℝ (Ψ τ) z).det) ∧
        (∀ᵐ z ∂volume, 0 ≤ J τ z) ∧
        Integrable (chmcPushforwardDensity (Ψ τ) π (J τ)) volume ∧
        ∀ᵐ z' ∂volume, |chmcPushforwardDensity (Ψ τ) π (J τ) z' - π z'| ≤ K * |s τ| := by
  let Mπ := max (eLpNormEssSup π volume).toReal 0
  let R' := max R 0
  refine ⟨(9 / 2 : ℝ) * Mπ * R', by positivity, ?_⟩
  filter_upwards [hR, hΨ, hJΨ, hJ_mem, hε, hε_bdd, herr, hdet, hg_lt] with
    τ hRτ hΨτ hJΨτ hJτ hετ hRετ herrτ hdetτ hgτ
  have hae_ε : ∀ᵐ z ∂volume, |ε τ z| ≤ R' := by
    filter_upwards [ae_abs_le_toReal_eLpNormEssSup hετ] with z hz
    exact hz.trans (hRετ.trans (le_max_left R 0))
  have hae_approx : ∀ᵐ z ∂volume, 0 ≤ J τ z := by
    filter_upwards [herrτ] with z hz
    have hnonneg : 0 ≤ R' * |s τ| := mul_nonneg (le_max_right R 0) (abs_nonneg _)
    linarith [neg_abs_le (J τ z - 1)]
  have hae_half : ∀ᵐ z ∂volume,
      (1 : ℝ) / 2 ≤ (fderiv ℝ (Ψ τ) z).det ∧ (fderiv ℝ (Ψ τ) z).det ≤ 3 / 2 := by
    filter_upwards [herrτ, hae_ε] with z hJz hεz
    have habs : |(fderiv ℝ (Ψ τ) z).det - 1| ≤ err τ + R' * |s τ| := by
      rw [hdetτ z, show J τ z + ε τ z * s τ - 1 = (J τ z - 1) + ε τ z * s τ by ring]
      refine (abs_add_le _ _).trans (add_le_add hJz ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hεz (abs_nonneg _)
    have hlt := habs.trans_lt hgτ
    exact ⟨by linarith [neg_abs_le ((fderiv ℝ (Ψ τ) z).det - 1)],
      by linarith [le_abs_self ((fderiv ℝ (Ψ τ) z).det - 1)]⟩
  have hdet_cont : Continuous (fun z ↦ (fderiv ℝ (Ψ τ) z).det) :=
    ContinuousLinearMap.continuous_det.comp (hΨτ.continuous_fderiv one_ne_zero)
  have hlow : ∀ z, (1 : ℝ) / 2 ≤ (fderiv ℝ (Ψ τ) z).det :=
    forall_of_ae_isClosed (isClosed_le continuous_const hdet_cont) (hae_half.mono fun _ h ↦ h.1)
  have hhigh : ∀ z, (fderiv ℝ (Ψ τ) z).det ≤ 3 / 2 :=
    forall_of_ae_isClosed (isClosed_le hdet_cont continuous_const) (hae_half.mono fun _ h ↦ h.2)
  have hposτ : ∀ z, 0 < (fderiv ℝ (Ψ τ) z).det := fun z ↦ by linarith [hlow z]
  have hcore := ae_abs_chmcPushforwardDensity_sub_le_of_factor hRτ hΨτ hJΨτ hJτ hετ hdetτ
    hposτ hπ_int hπ_bdd hπ_nonneg hπ_symm
  refine ⟨hposτ, hae_approx, hcore.1, ?_⟩
  have qmpR : QuasiMeasurePreserving (momentumFlip : PhaseSpace[d] → PhaseSpace[d]) volume volume :=
    measurePreserving_momentumFlip_volume.quasiMeasurePreserving
  have qmpΨ := quasiMeasurePreserving_of_momentumFlip_reversible hRτ hΨτ
  have haeπ := ae_abs_le_toReal_eLpNormEssSup hπ_bdd
  filter_upwards [hcore.2.2, haeπ, (qmpΨ.comp qmpR).ae haeπ] with z' hz' hπ₁ hπ₂
  refine hz'.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [chmcStationarityConstEssSup_def, chmcStationarityWeight_def]
  have hπz₁ : π z' ≤ Mπ := (le_abs_self (π z')).trans (hπ₁.trans (le_max_left _ 0))
  have hπz₂ : π (Ψ τ (momentumFlip z')) ≤ Mπ :=
    (le_abs_self _).trans (hπ₂.trans (le_max_left _ 0))
  have hdet_le : |(fderiv ℝ (Ψ τ) (momentumFlip z')).det| ≤ 3 / 2 := by
    rw [abs_of_pos (hposτ _)]; exact hhigh _
  have hW_le : 2 * π z' + π (Ψ τ (momentumFlip z')) +
      π z' * |(fderiv ℝ (Ψ τ) (momentumFlip z')).det| ≤ (9 / 2 : ℝ) * Mπ := by
    have hmul : π z' * |(fderiv ℝ (Ψ τ) (momentumFlip z')).det| ≤ Mπ * (3 / 2 : ℝ) :=
      mul_le_mul hπz₁ hdet_le (abs_nonneg _) (le_max_right _ 0)
    linarith
  exact mul_le_mul hW_le (hRετ.trans (le_max_left R 0)) ENNReal.toReal_nonneg (by positivity)

/-- Asymptotic $\tau \to 0^+$ stationarity error bound (`CHMC-main.tex`, Corollary 1) for real
expansion order $p > 0$ with a uniform $\tau$-independent prefactor $K \ge 0$: when
$\|c_{\tau, k}\|_{L^\infty}$ and $\|\varepsilon_\tau\|_{L^\infty}$ are uniformly bounded on a
right neighborhood of $\tau = 0$, positivity $\det D\Psi_\tau(z) > 0$ holds everywhere and
`0 ≤ chmcApproxDetReal m p (c τ) τ z` holds almost everywhere for all sufficiently small
$\tau > 0$, yielding $|P_{\Psi_\tau}\pi(z') - \pi(z')| \le K \tau^{(m+1)p}$ almost everywhere. -/
theorem eventually_ae_abs_chmcPushforwardDensity_sub_le {d m : ℕ} {p : ℝ} (hp : 0 < p)
    {Ψ : ℝ → PhaseSpace[d] → PhaseSpace[d]} {c : ℝ → Fin m → PhaseSpace[d] → ℝ}
    {ε : ℝ → PhaseSpace[d] → ℝ} {π : PhaseSpace[d] → ℝ}
    (hR : ∀ᶠ τ in 𝓝[>] 0, momentumFlip ∘ Ψ τ ∘ momentumFlip ∘ Ψ τ = id)
    (hΨ : ∀ᶠ τ in 𝓝[>] 0, ContDiff ℝ 1 (Ψ τ))
    (hJΨ : ∀ᶠ τ in 𝓝[>] 0, MemLp (fun z ↦ fderiv ℝ (Ψ τ) z) ⊤ volume)
    (hc : ∀ᶠ τ in 𝓝[>] 0, ∀ k, MemLp (c τ k) ⊤ volume)
    (hε : ∀ᶠ τ in 𝓝[>] 0, MemLp (ε τ) ⊤ volume)
    (hbdd : ∃ R : ℝ, ∀ᶠ τ in 𝓝[>] 0,
      (∀ k, (eLpNormEssSup (c τ k) volume).toReal ≤ R) ∧
        (eLpNormEssSup (ε τ) volume).toReal ≤ R)
    (hdet : ∀ᶠ τ in 𝓝[>] 0, ∀ z,
      (fderiv ℝ (Ψ τ) z).det =
        chmcApproxDetReal m p (c τ) τ z + ε τ z * τ ^ (((m : ℝ) + 1) * p))
    (hπ_int : Integrable π volume) (hπ_bdd : MemLp π ⊤ volume)
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_symm : π ∘ momentumFlip = π) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (∀ z, 0 < (fderiv ℝ (Ψ τ) z).det) ∧
        (∀ᵐ z ∂volume, 0 ≤ chmcApproxDetReal m p (c τ) τ z) ∧
        Integrable (chmcPushforwardDensity (Ψ τ) π (chmcApproxDetReal m p (c τ) τ)) volume ∧
        ∀ᵐ z' ∂volume,
          |chmcPushforwardDensity (Ψ τ) π (chmcApproxDetReal m p (c τ) τ) z' - π z'| ≤
            K * τ ^ (((m : ℝ) + 1) * p) := by
  obtain ⟨R, hR_bdd⟩ := hbdd
  let R' := max R 0
  let err : ℝ → ℝ := fun τ ↦ ∑ k : Fin m, R' * τ ^ (((k.val : ℝ) + 1) * p)
  have hIoo : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Set.Ioo (0 : ℝ) 1 :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have hτp_lt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ^ p < (1 / 2) / ((m : ℝ) * R' + R' + 1) := by
    have hct := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
    rw [Real.zero_rpow hp.ne'] at hct
    exact (hct.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds (by positivity))
  have hg_lt : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      err τ + max R 0 * |τ ^ (((m : ℝ) + 1) * p)| < 1 / 2 := by
    filter_upwards [hIoo, hτp_lt] with τ hτ hlt
    have hk : ∀ k : Fin m, τ ^ (((k.val : ℝ) + 1) * p) ≤ τ ^ p := fun k ↦
      Real.rpow_le_rpow_of_exponent_ge hτ.1 hτ.2.le
        (le_mul_of_one_le_left hp.le (by linarith [show (0 : ℝ) ≤ k.val from Nat.cast_nonneg _]))
    have hm : τ ^ (((m : ℝ) + 1) * p) ≤ τ ^ p :=
      Real.rpow_le_rpow_of_exponent_ge hτ.1 hτ.2.le (le_mul_of_one_le_left hp.le (by linarith))
    have herr_le : err τ ≤ (m : ℝ) * R' * τ ^ p := by
      calc err τ ≤ ∑ _ : Fin m, R' * τ ^ p := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hk k) (le_max_right R 0)
        _ = (m : ℝ) * R' * τ ^ p := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [abs_of_nonneg (Real.rpow_nonneg hτ.1.le _)]
    calc err τ + R' * τ ^ (((m : ℝ) + 1) * p)
        ≤ (m : ℝ) * R' * τ ^ p + R' * τ ^ p :=
          add_le_add herr_le (mul_le_mul_of_nonneg_left hm (le_max_right R 0))
      _ ≤ ((m : ℝ) * R' + R' + 1) * τ ^ p := by nlinarith [Real.rpow_nonneg hτ.1.le p]
      _ < 1 / 2 := (lt_div_iff₀' (by positivity)).mp hlt
  have herr_ae : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∀ᵐ z ∂volume, |chmcApproxDetReal m p (c τ) τ z - 1| ≤ err τ := by
    filter_upwards [eventually_mem_nhdsWithin, hc, hR_bdd] with τ hτ hcτ hRbτ
    have hae_c : ∀ᵐ z ∂volume, ∀ k : Fin m, |c τ k z| ≤ R' :=
      eventually_all.mpr fun k ↦ (ae_abs_le_toReal_eLpNormEssSup (hcτ k)).mono
        fun _ hz ↦ hz.trans ((hRbτ.1 k).trans (le_max_left R 0))
    filter_upwards [hae_c] with z hcz
    rw [chmcApproxDetReal_def, add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hτ) _)]
    exact mul_le_mul_of_nonneg_right (hcz k) (Real.rpow_nonneg (le_of_lt hτ) _)
  obtain ⟨K, hK, hev⟩ := eventually_ae_abs_chmcPushforwardDensity_core hR hΨ hJΨ
    (hc.mono fun τ hcτ ↦ memLp_top_chmcApproxDetReal hcτ τ) hε (hR_bdd.mono fun _ h ↦ h.2)
    herr_ae hdet hg_lt hπ_int hπ_bdd hπ_nonneg hπ_symm
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hev] with τ hτ hres
  refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_⟩
  filter_upwards [hres.2.2.2] with z' hz'
  rwa [abs_of_nonneg (Real.rpow_nonneg (le_of_lt hτ) _)] at hz'

/-- Asymptotic $\tau \to 0$ stationarity error bound for compressible Hamiltonian Monte Carlo
families with positive natural expansion order $p \ge 1$ and a uniform $\tau$-independent prefactor
$K \ge 0$. -/
theorem eventually_ae_abs_chmcPushforwardDensity_nat_sub_le {d m p : ℕ} (hp : 1 ≤ p)
    {Ψ : ℝ → PhaseSpace[d] → PhaseSpace[d]} {c : ℝ → Fin m → PhaseSpace[d] → ℝ}
    {ε : ℝ → PhaseSpace[d] → ℝ} {π : PhaseSpace[d] → ℝ}
    (hR : ∀ᶠ τ in 𝓝 0, momentumFlip ∘ Ψ τ ∘ momentumFlip ∘ Ψ τ = id)
    (hΨ : ∀ᶠ τ in 𝓝 0, ContDiff ℝ 1 (Ψ τ))
    (hJΨ : ∀ᶠ τ in 𝓝 0, MemLp (fun z ↦ fderiv ℝ (Ψ τ) z) ⊤ volume)
    (hc : ∀ᶠ τ in 𝓝 0, ∀ k, MemLp (c τ k) ⊤ volume)
    (hε : ∀ᶠ τ in 𝓝 0, MemLp (ε τ) ⊤ volume)
    (hbdd : ∃ R : ℝ, ∀ᶠ τ in 𝓝 0,
      (∀ k, (eLpNormEssSup (c τ k) volume).toReal ≤ R) ∧
        (eLpNormEssSup (ε τ) volume).toReal ≤ R)
    (hdet : ∀ᶠ τ in 𝓝 0, ∀ z,
      (fderiv ℝ (Ψ τ) z).det = chmcApproxDet m p (c τ) τ z + ε τ z * τ ^ ((m + 1) * p))
    (hπ_int : Integrable π volume) (hπ_bdd : MemLp π ⊤ volume)
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_symm : π ∘ momentumFlip = π) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ τ in 𝓝 (0 : ℝ),
      (∀ z, 0 < (fderiv ℝ (Ψ τ) z).det) ∧
        (∀ᵐ z ∂volume, 0 ≤ chmcApproxDet m p (c τ) τ z) ∧
        Integrable (chmcPushforwardDensity (Ψ τ) π (chmcApproxDet m p (c τ) τ)) volume ∧
        ∀ᵐ z' ∂volume,
          |chmcPushforwardDensity (Ψ τ) π (chmcApproxDet m p (c τ) τ) z' - π z'| ≤
            K * |τ| ^ ((m + 1) * p) := by
  obtain ⟨R, hR_bdd⟩ := hbdd
  let R' := max R 0
  let err : ℝ → ℝ := fun τ ↦ ∑ k : Fin m, R' * |τ| ^ ((k.val + 1) * p)
  have hg_cont : Continuous (fun τ : ℝ ↦ err τ + R' * |τ ^ ((m + 1) * p)|) := by fun_prop
  have hg0 : err 0 + R' * |(0 : ℝ) ^ ((m + 1) * p)| = 0 := by
    dsimp [err]
    rw [abs_zero, Finset.sum_eq_zero fun k _ ↦ by
      rw [zero_pow (Nat.mul_ne_zero (Nat.succ_ne_zero _) (by omega)), mul_zero],
      zero_pow (Nat.mul_ne_zero (Nat.succ_ne_zero _) (by omega)), abs_zero, mul_zero, add_zero]
  have hg_lt : ∀ᶠ τ in 𝓝 (0 : ℝ), err τ + max R 0 * |τ ^ ((m + 1) * p)| < 1 / 2 :=
    (isOpen_lt hg_cont continuous_const).mem_nhds (by simpa [R'] using hg0.trans_lt (by norm_num))
  have herr_ae : ∀ᶠ τ in 𝓝 (0 : ℝ),
      ∀ᵐ z ∂volume, |chmcApproxDet m p (c τ) τ z - 1| ≤ err τ := by
    filter_upwards [hc, hR_bdd] with τ hcτ hRbτ
    have hae_c : ∀ᵐ z ∂volume, ∀ k : Fin m, |c τ k z| ≤ R' :=
      eventually_all.mpr fun k ↦ (ae_abs_le_toReal_eLpNormEssSup (hcτ k)).mono
        fun _ hz ↦ hz.trans ((hRbτ.1 k).trans (le_max_left R 0))
    filter_upwards [hae_c] with z hcz
    rw [chmcApproxDet_def, add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (hcz k) (pow_nonneg (abs_nonneg τ) _)
  obtain ⟨K, hK, hev⟩ := eventually_ae_abs_chmcPushforwardDensity_core hR hΨ hJΨ
    (hc.mono fun τ hcτ ↦ memLp_top_chmcApproxDet hcτ τ) hε (hR_bdd.mono fun _ h ↦ h.2)
    herr_ae hdet hg_lt hπ_int hπ_bdd hπ_nonneg hπ_symm
  refine ⟨K, hK, hev.mono fun τ hres ↦ ⟨hres.1, hres.2.1, hres.2.2.1, ?_⟩⟩
  filter_upwards [hres.2.2.2] with z' hz'
  rwa [abs_pow] at hz'

/-- Direct Corollary 1 (`CHMC-main.tex`, lines 124–126) specialization for $J_{\Psi_{EP}} \equiv 1$
and $\det D\Psi_\tau(z) = 1 + C(z)\tau^p + \varepsilon_\tau(z)\tau^{2p}$ ($p > 0$): yields a
$\tau$-independent constant $K \ge 0$ with $O(\tau^p)$ almost-everywhere stationarity error as
$\tau \to 0^+$. -/
theorem eventually_ae_abs_chmcPushforwardDensity_zero_approx_sub_le {d : ℕ} {p : ℝ} (hp : 0 < p)
    {Ψ : ℝ → PhaseSpace[d] → PhaseSpace[d]} {C : PhaseSpace[d] → ℝ}
    {ε : ℝ → PhaseSpace[d] → ℝ} {π : PhaseSpace[d] → ℝ}
    (hR : ∀ᶠ τ in 𝓝[>] 0, momentumFlip ∘ Ψ τ ∘ momentumFlip ∘ Ψ τ = id)
    (hΨ : ∀ᶠ τ in 𝓝[>] 0, ContDiff ℝ 1 (Ψ τ))
    (hJΨ : ∀ᶠ τ in 𝓝[>] 0, MemLp (fun z ↦ fderiv ℝ (Ψ τ) z) ⊤ volume)
    (hC : MemLp C ⊤ volume)
    (hε : ∀ᶠ τ in 𝓝[>] 0, MemLp (ε τ) ⊤ volume)
    (hbdd : ∃ R : ℝ, ∀ᶠ τ in 𝓝[>] 0, (eLpNormEssSup (ε τ) volume).toReal ≤ R)
    (hdet : ∀ᶠ τ in 𝓝[>] 0, ∀ z,
      (fderiv ℝ (Ψ τ) z).det = 1 + C z * τ ^ p + ε τ z * τ ^ (2 * p))
    (hπ_int : Integrable π volume) (hπ_bdd : MemLp π ⊤ volume)
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_symm : π ∘ momentumFlip = π) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (∀ z, 0 < (fderiv ℝ (Ψ τ) z).det) ∧
        Integrable (chmcPushforwardDensity (Ψ τ) π (fun _ ↦ 1)) volume ∧
        ∀ᵐ z' ∂volume, |chmcPushforwardDensity (Ψ τ) π (fun _ ↦ 1) z' - π z'| ≤ K * τ ^ p := by
  obtain ⟨R, hR_bdd⟩ := hbdd
  let MC := max (eLpNormEssSup C volume).toReal 0
  let R' := max R 0
  let ε' : ℝ → PhaseSpace[d] → ℝ := fun τ z ↦ C z + ε τ z * τ ^ p
  have hε'_mem : ∀ᶠ τ in 𝓝[>] (0 : ℝ), MemLp (ε' τ) ⊤ volume :=
    hε.mono fun τ hετ ↦ hC.add (hετ.mul_const (τ ^ p))
  have hIoo : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Set.Ioo (0 : ℝ) 1 :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have hε'_bdd : ∃ R₀ : ℝ, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (∀ k : Fin 0, (eLpNormEssSup (Fin.elim0 k : PhaseSpace[d] → ℝ) volume).toReal ≤ R₀) ∧
        (eLpNormEssSup (ε' τ) volume).toReal ≤ R₀ := by
    refine ⟨MC + R', ?_⟩
    filter_upwards [hIoo, hε, hR_bdd] with τ hτ hετ hRτ
    refine ⟨fun k ↦ Fin.elim0 k, ?_⟩
    have hτp_le : τ ^ p ≤ 1 := Real.rpow_le_one hτ.1.le hτ.2.le hp.le
    have hτp_nonneg : 0 ≤ τ ^ p := Real.rpow_nonneg hτ.1.le _
    have hae : ∀ᵐ z ∂volume, ‖ε' τ z‖ ≤ MC + R' := by
      filter_upwards [ae_abs_le_toReal_eLpNormEssSup hC,
        ae_abs_le_toReal_eLpNormEssSup hετ] with z hCz hεz
      rw [Real.norm_eq_abs]
      calc |C z + ε τ z * τ ^ p| ≤ |C z| + |ε τ z * τ ^ p| := abs_add_le _ _
        _ = |C z| + |ε τ z| * τ ^ p := by rw [abs_mul, abs_of_nonneg hτp_nonneg]
        _ ≤ MC + R' * 1 := add_le_add (hCz.trans (le_max_left _ 0))
            (mul_le_mul (hεz.trans (hRτ.trans (le_max_left R 0))) hτp_le hτp_nonneg
              (le_max_right R 0))
        _ = MC + R' := by ring
    have hnorm := eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure (PhaseSpace[d]))) hae
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hdet' : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ z,
      (fderiv ℝ (Ψ τ) z).det =
        chmcApproxDetReal 0 p Fin.elim0 τ z + ε' τ z * τ ^ (((0 : ℝ) + 1) * p) := by
    filter_upwards [hIoo, hdet] with τ hτ hdetτ z
    rw [hdetτ z, chmcApproxDetReal_zero_left, zero_add, one_mul]
    have h2p : τ ^ (2 * p) = τ ^ p * τ ^ p := by rw [two_mul, Real.rpow_add hτ.1]
    dsimp [ε']; rw [h2p]; ring
  obtain ⟨K, hK, hev⟩ := eventually_ae_abs_chmcPushforwardDensity_sub_le (m := 0) hp
    hR hΨ hJΨ (Eventually.of_forall fun _ k ↦ Fin.elim0 k) hε'_mem hε'_bdd
    (by simpa only [Nat.cast_zero] using hdet') hπ_int hπ_bdd hπ_nonneg hπ_symm
  refine ⟨K, hK, hev.mono fun τ hres ↦ ⟨hres.1, ?_, ?_⟩⟩
  · have hJ0 : chmcApproxDetReal (d := d) 0 p Fin.elim0 τ = fun _ ↦ 1 :=
      funext (chmcApproxDetReal_zero_left p Fin.elim0 τ)
    simpa [hJ0] using hres.2.2.1
  · have hJ0 : chmcApproxDetReal (d := d) 0 p Fin.elim0 τ = fun _ ↦ 1 :=
      funext (chmcApproxDetReal_zero_left p Fin.elim0 τ)
    simpa [hJ0] using hres.2.2.2

end StationarityBounds

section SharpnessCounterexamples

private noncomputable def posFlipCLM : PhaseSpace[1] →L[ℝ] PhaseSpace[1] :=
  (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))).prodMap
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))

private lemma posFlipCLM_reversible :
    momentumFlip ∘ (⇑posFlipCLM) ∘ momentumFlip ∘ (⇑posFlipCLM) = id := by
  ext ⟨q, p⟩ <;> simp [posFlipCLM, momentumFlip_def]

private lemma det_fderiv_posFlipCLM (z : PhaseSpace[1]) :
    (fderiv ℝ (⇑posFlipCLM) z).det = -1 := by
  rw [posFlipCLM.fderiv]
  change LinearMap.det (posFlipCLM : PhaseSpace[1] →ₗ[ℝ] PhaseSpace[1]) = -1
  have hlm : (posFlipCLM : PhaseSpace[1] →ₗ[ℝ] PhaseSpace[1]) =
      ((-1 : ℝ) • LinearMap.id).prodMap LinearMap.id := by
    apply LinearMap.ext; rintro ⟨q, p⟩; simp [posFlipCLM]
  rw [hlm, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
    finrank_euclideanSpace, Fintype.card_fin]
  norm_num

private noncomputable def shiftedGaussian1D (z : PhaseSpace[1]) : ℝ :=
  Real.exp (-(z.1 0 - 1) ^ 2 - (z.2 0) ^ 2)

private lemma shiftedGaussian1D_pos (z : PhaseSpace[1]) : 0 < shiftedGaussian1D z := Real.exp_pos _

private lemma continuous_shiftedGaussian1D : Continuous shiftedGaussian1D := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  exact Real.continuous_exp.comp
    ((((h0.comp continuous_fst).sub continuous_const).pow 2).neg.sub
      ((h0.comp continuous_snd).pow 2))

private lemma integrable_shiftedGaussian1D : Integrable shiftedGaussian1D volume := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hg₀ : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have hg₁ : Integrable (fun x : ℝ ↦ Real.exp (-(x - 1) ^ 2)) volume :=
    (measurePreserving_sub_right volume (1 : ℝ)).integrable_comp_of_integrable hg₀
  rw [Measure.volume_eq_prod]
  refine ((hmp.integrable_comp_of_integrable hg₁).mul_prod
    (hmp.integrable_comp_of_integrable hg₀)).congr (Eventually.of_forall fun z ↦ ?_)
  simp [shiftedGaussian1D, ← Real.exp_add, sub_eq_add_neg]

private lemma memLp_top_shiftedGaussian1D : MemLp shiftedGaussian1D ⊤ volume := by
  refine memLp_top_of_bound continuous_shiftedGaussian1D.aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (shiftedGaussian1D_pos z)]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

private lemma symm_shiftedGaussian1D : shiftedGaussian1D ∘ momentumFlip = shiftedGaussian1D := by
  ext ⟨q, p⟩; simp [shiftedGaussian1D, momentumFlip_def]

private lemma chmcPushforwardDensity_posFlip_neg_one (z' : PhaseSpace[1]) :
    chmcPushforwardDensity (⇑posFlipCLM) shiftedGaussian1D (fun _ ↦ -1) z' =
      shiftedGaussian1D (posFlipCLM z') := by
  have hα : ∀ u, chmcAcceptRate (⇑posFlipCLM) shiftedGaussian1D (fun _ ↦ -1) u =
      -(shiftedGaussian1D (posFlipCLM u) / shiftedGaussian1D u) := fun u ↦ by
    rw [chmcAcceptRate_def, mul_neg_one]
    exact min_eq_right ((neg_nonpos.mpr
      (div_nonneg (shiftedGaussian1D_pos _).le (shiftedGaussian1D_pos _).le)).trans zero_le_one)
  let v := momentumFlip z'
  let w := momentumFlip (posFlipCLM v)
  have hw : w = posFlipCLM z' := by rcases z' with ⟨q, p⟩; simp [w, v, posFlipCLM, momentumFlip_def]
  have hΨw : posFlipCLM w = z' := by rcases z' with ⟨q, p⟩; simp [hw, posFlipCLM]
  have hπv : shiftedGaussian1D v = shiftedGaussian1D z' := congrFun symm_shiftedGaussian1D z'
  have hπΨv : shiftedGaussian1D (posFlipCLM v) = shiftedGaussian1D (posFlipCLM z') := by
    have h := congrFun symm_shiftedGaussian1D (posFlipCLM v)
    simpa [Function.comp_apply, w, hw] using h.symm
  rw [chmcPushforwardDensity_def]
  change chmcAcceptRate (⇑posFlipCLM) shiftedGaussian1D (fun _ ↦ -1) w *
      shiftedGaussian1D w * |(fderiv ℝ (⇑posFlipCLM) v).det| +
      (1 - chmcAcceptRate (⇑posFlipCLM) shiftedGaussian1D (fun _ ↦ -1) v) *
        shiftedGaussian1D v = _
  rw [hα w, hα v, det_fderiv_posFlipCLM v, abs_neg, abs_one, mul_one, hΨw, neg_mul,
    div_mul_cancel₀ _ (shiftedGaussian1D_pos w).ne', sub_neg_eq_add, add_mul, one_mul,
    div_mul_cancel₀ _ (shiftedGaussian1D_pos v).ne', hπv, hπΨv]
  ring

private lemma not_bound_zero_posFlip :
    (¬ ∀ z', |chmcPushforwardDensity (⇑posFlipCLM) shiftedGaussian1D (fun _ ↦ -1) z' -
        shiftedGaussian1D z'| ≤ 0) ∧
      (¬ ∀ᵐ z' ∂volume, |chmcPushforwardDensity (⇑posFlipCLM) shiftedGaussian1D (fun _ ↦ -1) z' -
        shiftedGaussian1D z'| ≤ 0) := by
  let z₀ : PhaseSpace[1] := (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), 0)
  have hstrict : 0 < |chmcPushforwardDensity (⇑posFlipCLM) shiftedGaussian1D (fun _ ↦ -1) z₀ -
      shiftedGaussian1D z₀| := by
    rw [chmcPushforwardDensity_posFlip_neg_one z₀, abs_sub_pos]
    refine ne_of_lt (Real.exp_lt_exp.mpr ?_)
    dsimp [z₀, shiftedGaussian1D, posFlipCLM]
    norm_num
  refine ⟨fun hall ↦ (hall z₀).not_gt hstrict, fun hae ↦ ?_⟩
  have hcont : Continuous (fun z' ↦
      |chmcPushforwardDensity (⇑posFlipCLM) shiftedGaussian1D (fun _ ↦ -1) z' -
        shiftedGaussian1D z'|) := by
    simp_rw [chmcPushforwardDensity_posFlip_neg_one]
    exact continuous_abs.comp
      ((continuous_shiftedGaussian1D.comp posFlipCLM.continuous).sub continuous_shiftedGaussian1D)
  exact (forall_of_ae_isClosed (isClosed_le hcont continuous_const) hae z₀).not_gt hstrict

/-- Sharpness of orientation positivity at fixed step size: on $\mathbb{R}^1 \times \mathbb{R}^1$,
the orientation-reversing linear $R$-reversible reflection $\Psi(q, p) = (-q, p)$ with shifted
Gaussian density $\pi(q, p) = \exp(-(q_0 - 1)^2 - p_0^2)$, coefficient $c_0 = -2$, step size
$\tau = 1$, and zero remainder $\varepsilon = 0$ satisfies all regularity, $L^1 \cap L^\infty$,
and expansion hypotheses except $\det D\Psi > 0$, yet violates both the pointwise and
almost-everywhere stationarity bounds for every constant multiple $K \in \mathbb{R}$. -/
theorem not_chmcStationarity_bound_without_pos_det :
    ∃ (Ψ : PhaseSpace[1] → PhaseSpace[1]) (c : Fin 1 → PhaseSpace[1] → ℝ)
      (ε π : PhaseSpace[1] → ℝ) (τ : ℝ),
      momentumFlip ∘ Ψ ∘ momentumFlip ∘ Ψ = id ∧
        ContDiff ℝ 1 Ψ ∧
        MemLp (fun z ↦ fderiv ℝ Ψ z) ⊤ volume ∧
        (∀ k, MemLp (c k) ⊤ volume) ∧
        Continuous ε ∧
        MemLp ε ⊤ volume ∧
        BddAbove (Set.range fun z ↦ |ε z|) ∧
        (∀ z, (fderiv ℝ Ψ z).det = chmcApproxDet 1 1 c τ z + ε z * τ ^ ((1 + 1) * 1)) ∧
        Integrable π volume ∧
        MemLp π ⊤ volume ∧
        (∀ z, 0 ≤ π z) ∧
        π ∘ momentumFlip = π ∧
        (∀ K : ℝ, ¬ ∀ z',
          |chmcPushforwardDensity Ψ π (chmcApproxDet 1 1 c τ) z' - π z'| ≤
            K * chmcStationarityConstSup Ψ π ε z' * |τ| ^ ((1 + 1) * 1)) ∧
        (∀ K : ℝ, ¬ ∀ᵐ z' ∂volume,
          |chmcPushforwardDensity Ψ π (chmcApproxDet 1 1 c τ) z' - π z'| ≤
            K * chmcStationarityConstEssSup Ψ π ε z' * |τ| ^ ((1 + 1) * 1)) := by
  refine ⟨⇑posFlipCLM, fun _ _ ↦ -2, 0, shiftedGaussian1D, 1, posFlipCLM_reversible,
    posFlipCLM.contDiff.of_le le_top, ?_, fun _ ↦ memLp_top_const (-2), continuous_const,
    memLp_top_const 0, ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩, ?_, integrable_shiftedGaussian1D,
    memLp_top_shiftedGaussian1D, fun z ↦ (shiftedGaussian1D_pos z).le, symm_shiftedGaussian1D,
    ?_, ?_⟩
  · simpa [posFlipCLM.fderiv] using
      (memLp_top_const posFlipCLM : MemLp (fun _ ↦ posFlipCLM) ⊤ volume)
  · intro z; rw [det_fderiv_posFlipCLM z, chmcApproxDet_def]; norm_num
  · intro K hall
    refine not_bound_zero_posFlip.1 fun z' ↦ ?_
    have hJ : chmcApproxDet (d := 1) 1 1 (fun _ _ ↦ (-2 : ℝ)) 1 = fun _ ↦ -1 := by
      ext u; rw [chmcApproxDet_def]; norm_num
    have hsup : chmcStationarityConstSup (⇑posFlipCLM) shiftedGaussian1D 0 z' = 0 := by
      rw [chmcStationarityConstSup_def]; simp [Set.range_const]
    simpa [hJ, hsup] using hall z'
  · intro K hae
    refine not_bound_zero_posFlip.2 ?_
    have hJ : chmcApproxDet (d := 1) 1 1 (fun _ _ ↦ (-2 : ℝ)) 1 = fun _ ↦ -1 := by
      ext u; rw [chmcApproxDet_def]; norm_num
    filter_upwards [hae] with z' hz'
    simpa [hJ, chmcStationarityConstEssSup_def, eLpNormEssSup_zero] using hz'

/-- Sharpness of the positive expansion order $p \ge 1$ in the asymptotic $\tau \to 0$ regime: when
$p = 0$, the constant family $\Psi_\tau(q, p) = (-q, p)$ on $\mathbb{R}^1 \times \mathbb{R}^1$ with
$c_{\tau, 0} = -2$ and $\varepsilon_\tau = 0$ satisfies all uniform $L^\infty$, regularity, and
expansion hypotheses as $\tau \to 0$, yet violates both the eventual pointwise and eventual
almost-everywhere stationarity bounds for every $K \in \mathbb{R}$. -/
theorem not_chmcStationarity_asymptotic_bound_zero_order :
    ∃ (Ψ : ℝ → PhaseSpace[1] → PhaseSpace[1]) (c : ℝ → Fin 1 → PhaseSpace[1] → ℝ)
      (ε : ℝ → PhaseSpace[1] → ℝ) (π : PhaseSpace[1] → ℝ),
      (∀ τ, momentumFlip ∘ Ψ τ ∘ momentumFlip ∘ Ψ τ = id) ∧
        (∀ τ, ContDiff ℝ 1 (Ψ τ)) ∧
        (∀ τ, MemLp (fun z ↦ fderiv ℝ (Ψ τ) z) ⊤ volume) ∧
        (∀ τ k, MemLp (c τ k) ⊤ volume) ∧
        (∀ τ, Continuous (ε τ)) ∧
        (∀ τ, MemLp (ε τ) ⊤ volume) ∧
        (∃ R : ℝ, ∀ᶠ τ in 𝓝 0,
          (∀ k, (eLpNormEssSup (c τ k) volume).toReal ≤ R) ∧
            (eLpNormEssSup (ε τ) volume).toReal ≤ R) ∧
        (∀ τ z, (fderiv ℝ (Ψ τ) z).det = chmcApproxDet 1 0 (c τ) τ z + ε τ z * τ ^ ((1 + 1) * 0)) ∧
        Integrable π volume ∧
        MemLp π ⊤ volume ∧
        (∀ z, 0 ≤ π z) ∧
        π ∘ momentumFlip = π ∧
        (∀ K : ℝ, ¬ ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ z',
          |chmcPushforwardDensity (Ψ τ) π (chmcApproxDet 1 0 (c τ) τ) z' - π z'| ≤
            K * chmcStationarityConstSup (Ψ τ) π (ε τ) z' * |τ| ^ ((1 + 1) * 0)) ∧
        (∀ K : ℝ, ¬ ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ᵐ z' ∂volume,
          |chmcPushforwardDensity (Ψ τ) π (chmcApproxDet 1 0 (c τ) τ) z' - π z'| ≤
            K * chmcStationarityConstEssSup (Ψ τ) π (ε τ) z' * |τ| ^ ((1 + 1) * 0)) := by
  refine ⟨fun _ ↦ ⇑posFlipCLM, fun _ _ _ ↦ -2, fun _ ↦ 0, shiftedGaussian1D,
    fun _ ↦ posFlipCLM_reversible, fun _ ↦ posFlipCLM.contDiff.of_le le_top, ?_,
    fun _ _ ↦ memLp_top_const (-2), fun _ ↦ continuous_const, fun _ ↦ memLp_top_const 0,
    ⟨2, Eventually.of_forall fun _ ↦ ⟨fun _ ↦ ?_, ?_⟩⟩, ?_, integrable_shiftedGaussian1D,
    memLp_top_shiftedGaussian1D, fun z ↦ (shiftedGaussian1D_pos z).le, symm_shiftedGaussian1D,
    ?_, ?_⟩
  · intro _
    simpa [posFlipCLM.fderiv] using
      (memLp_top_const posFlipCLM : MemLp (fun _ ↦ posFlipCLM) ⊤ volume)
  · have hle := eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure (PhaseSpace[1])))
      (f := fun _ ↦ (-2 : ℝ)) (C := 2) (Eventually.of_forall fun _ ↦ by norm_num)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal zero_le_two)
  · simp [eLpNormEssSup_zero]
  · intro τ z; rw [det_fderiv_posFlipCLM z, chmcApproxDet_def]; norm_num
  · intro K hev
    obtain ⟨τ, hall⟩ := hev.exists
    refine not_bound_zero_posFlip.1 fun z' ↦ ?_
    have hJ : chmcApproxDet (d := 1) 1 0 (fun _ _ ↦ (-2 : ℝ)) τ = fun _ ↦ -1 := by
      ext u; rw [chmcApproxDet_def]; norm_num
    have hsup : chmcStationarityConstSup (⇑posFlipCLM) shiftedGaussian1D 0 z' = 0 := by
      rw [chmcStationarityConstSup_def]; simp [Set.range_const]
    simpa [hJ, hsup] using hall z'
  · intro K hev
    obtain ⟨τ, hae⟩ := hev.exists
    refine not_bound_zero_posFlip.2 ?_
    have hJ : chmcApproxDet (d := 1) 1 0 (fun _ _ ↦ (-2 : ℝ)) τ = fun _ ↦ -1 := by
      ext u; rw [chmcApproxDet_def]; norm_num
    filter_upwards [hae] with z' hz'
    simpa [hJ, chmcStationarityConstEssSup_def, eLpNormEssSup_zero] using hz'

end SharpnessCounterexamples

end Papers.arxiv_2206_06901
