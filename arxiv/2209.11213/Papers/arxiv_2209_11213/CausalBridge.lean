module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Banawan, Ahmed Arafa, and Karim G. Seddik, "Timely Multi-Process Estimation with Erasures",
arXiv:2209.11213 (v1), https://arxiv.org/abs/2209.11213. Original paper copyright (c) 2022 Karim
Banawan, Ahmed Arafa, and Karim G. Seddik, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11213.OptimalThreshold
public import Papers.arxiv_2209_11213.CompoundServiceLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Section III–IV Bridges and Causal Waiting Policy Analysis

This module bridges the Section III stochastic single-wait problem (`StationaryReformulation`) to
the Section IV `epochServiceMeasure` functional optimization problem (`OptimalThreshold`), and
analyzes the literal causal waiting policy $w(\tilde{Y}_{\mathrm{prev}})$ depending on the previous
epoch's total service time $\tilde{Y}_{\mathrm{prev}}$ (`main_Asilomar.tex`, Section IV, lines 201
and 210–224):

1. **Section III ↔ Section IV Constraint and Objective Bridges**:
   - `mem_feasibleWaitPolicies_iff_meetsOneWaitConstraint` and
     `mem_feasibleWaitPolicies_iff_meetsOneWaitConstraint_expMeasure`: equivalence between
     membership in `feasibleWaitPolicies` and `MeetsOneWaitConstraint`.
   - `sumMSEPenalty_oneWaitStationaryAvgMSE_eq_policySumMSE`: exact identification of the
     probability-space Section III sum-MSE objective `sumMSEPenalty (oneWaitStationaryAvgMSE ...)`
     with the Section IV coupled functional `policySumMSE` when the wait is $w(Z)$ for the epoch
     service time $Z \sim \mathrm{epochServiceMeasure}\ K\ \mu\ \epsilon$.
   - `epochServiceMeasure_one_zero` and `causal_singleProcess_noErasure_avgMSE_eq_policySumMSE`:
     at $K = 1, \epsilon = 0$, the compound service law collapses to
     `ProbabilityTheory.expMeasure μ` and the literal causal policy $w(Y_{\mathrm{prev}})$ (where
     $Y_{\mathrm{prev}}$ is both the initial delivery age and the previous service time) achieves
     the exact coupled objective `policySumMSE`.
2. **Literal Causal Decoupled $w(Z_{\mathrm{prev}})$ Objective and Refutation of Theorem 1**:
   - `causalPolicyExpectedMSENum`, `causalPolicySumMSE`, and
     `sumMSEPenalty_oneWaitStationaryAvgMSE_causal_eq`: exact probability-space expectation of the
     sum-MSE objective when $w$ acts on an independent previous-epoch service time
     $Z_{\mathrm{prev}}$ while the current epoch duration is $w(Z_{\mathrm{prev}}) +
     Z_{\mathrm{curr}}$.
   - `thm1_causal_strictly_beaten_by_const` and `thm1_causal_not_isMinOn`: strict Jensen /
     convexity proof that for all valid parameters $(K, \theta, \sigma, \mu, \epsilon, f_{\max})$,
     the constant waiting policy $w_{\mathrm{const}} \equiv H(\tau^*)$ is feasible and strictly
     beats `optimalWaitPolicy` under `causalPolicySumMSE`, refuting optimality of the threshold
     policy under the literal causal decoupled interpretation.
   - `thm1_causal_disproof_nonvacuous`: unconditional concrete non-vacuity witness on a
     heterogeneous $K = 2$ system.

## Main declarations

* `Papers.arxiv_2209_11213.mem_feasibleWaitPolicies_iff_meetsOneWaitConstraint`,
  `Papers.arxiv_2209_11213.mem_feasibleWaitPolicies_iff_meetsOneWaitConstraint_expMeasure`:
  constraint bridge between Section III and Section IV.
* `Papers.arxiv_2209_11213.sumMSEPenalty_oneWaitStationaryAvgMSE_eq_policySumMSE`:
  probability-space bridge from `oneWaitStationaryAvgMSE` to `policySumMSE`.
* `Papers.arxiv_2209_11213.epochServiceMeasure_one_zero`,
  `Papers.arxiv_2209_11213.causal_singleProcess_noErasure_avgMSE_eq_policySumMSE`:
  exact causal equivalence at $K = 1, \epsilon = 0$.
* `Papers.arxiv_2209_11213.causalPolicyExpectedMSENum`,
  `Papers.arxiv_2209_11213.causalPolicySumMSE`,
  `Papers.arxiv_2209_11213.sumMSEPenalty_oneWaitStationaryAvgMSE_causal_eq`:
  literal causal decoupled $w(Z_{\mathrm{prev}})$ objective and probability-space bridge.
* `Papers.arxiv_2209_11213.thm1_causal_strictly_beaten_by_const`,
  `Papers.arxiv_2209_11213.thm1_causal_not_isMinOn`,
  `Papers.arxiv_2209_11213.thm1_causal_disproof_nonvacuous`:
  strict suboptimality and refutation of Theorem 1 under literal causal $w(Z_{\mathrm{prev}})$.

## Source correspondence

* Section III, Eq. (16) (, lines 155–160) & Section IV, Problem (24)
  (`main_Asilomar.tex`, lines 204–207): `mem_feasibleWaitPolicies_iff_meetsOneWaitConstraint`,
  `mem_feasibleWaitPolicies_iff_meetsOneWaitConstraint_expMeasure`,
  `sumMSEPenalty_oneWaitStationaryAvgMSE_eq_policySumMSE`.
* Section IV, line 201 & Theorem 1, Eqs. (25)–(28) (, lines 210–224):
  `causal_singleProcess_noErasure_avgMSE_eq_policySumMSE`, `causalPolicyExpectedMSENum`,
  `causalPolicySumMSE`, `sumMSEPenalty_oneWaitStationaryAvgMSE_causal_eq`,
  `thm1_causal_strictly_beaten_by_const`, `thm1_causal_not_isMinOn`,
  `thm1_causal_disproof_nonvacuous`.

## Formalization notes

In Section IV (`main_Asilomar.tex:201`), the waiting policy $w(\cdot)$ is described as a
deterministic function of the previous epoch's total service time $\tilde{Y}$, while the proof
sketch (Eq. (33), lines 259–263) evaluates the epoch MSE on the coupled argument $w(z) + z$. For a
single process without erasures ($K = 1, \epsilon = 0$), the previous epoch's service time coincides
with the initial delivery age $Y_{\mathrm{prev}}$ and the literal causal objective equals the
coupled functional `policySumMSE` (`causal_singleProcess_noErasure_avgMSE_eq_policySumMSE`). When
instead $w$ depends on an independent previous-epoch service time $Z_{\mathrm{prev}}$ decoupled from
both $Y_{\mathrm{last}}$ and the current epoch's service time $Z_{\mathrm{curr}}$, strict convexity
of `cumMarginalMSE` implies that the constant policy $w_{\mathrm{const}} \equiv H(\tau^*)$ strictly
improves upon `optimalWaitPolicy` for all valid parameters (`thm1_causal_strictly_beaten_by_const`,
`thm1_causal_not_isMinOn`).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11213

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Explicit Section III ↔ Section IV Bridges -/

/-- Under `ε < 1`, a.e. nonnegativity, and integrability of `w`, membership in the Section IV
feasible set `feasibleWaitPolicies` is equivalent to the Section III single-wait constraint
`MeetsOneWaitConstraint` with mean service times `1 / μ`. -/
theorem mem_feasibleWaitPolicies_iff_meetsOneWaitConstraint {K : ℕ} {μ ε fmax : ℝ} {w : ℝ → ℝ}
    (hε₁ : ε < 1)
    (hw_nonneg : ∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ w z)
    (hw_int : Integrable w (epochServiceMeasure K μ ε)) :
    w ∈ feasibleWaitPolicies K μ ε fmax ↔
      MeetsOneWaitConstraint K ε fmax (policyExpectedWait K μ ε w) (fun _ ↦ 1 / μ) := by
  rw [mem_feasibleWaitPolicies_iff, meetsOneWaitConstraint_exp_iff hε₁]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hw_nonneg, hw_int, h⟩⟩

/-- Under `0 < μ`, `ε < 1`, a.e. nonnegativity, and integrability of `w`, membership in
`feasibleWaitPolicies` is equivalent to `MeetsOneWaitConstraint` with exponential mean service
times `∫ y, y ∂(ProbabilityTheory.expMeasure μ)`. -/
theorem mem_feasibleWaitPolicies_iff_meetsOneWaitConstraint_expMeasure {K : ℕ} {μ ε fmax : ℝ}
    {w : ℝ → ℝ} (hμ : 0 < μ) (hε₁ : ε < 1)
    (hw_nonneg : ∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ w z)
    (hw_int : Integrable w (epochServiceMeasure K μ ε)) :
    w ∈ feasibleWaitPolicies K μ ε fmax ↔
      MeetsOneWaitConstraint K ε fmax (policyExpectedWait K μ ε w)
        (fun _ ↦ ∫ y, y ∂(ProbabilityTheory.expMeasure μ)) := by
  rw [mem_feasibleWaitPolicies_iff, meetsOneWaitConstraint_expMeasure_iff hμ hε₁]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hw_nonneg, hw_int, h⟩⟩

/-- Transfer of integrability along `HasLaw`. -/
private theorem integrable_comp_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {ν : Measure α} {X : Ω → α} {f : α → ℝ}
    (hX : HasLaw X ν P) (hf : Integrable f ν) :
    Integrable (fun ω ↦ f (X ω)) P :=
  (hX.map_eq.symm ▸ hf).comp_aemeasurable hX.aemeasurable

/-- Integrating `epochMSEIntegral` against an independent `expMeasure μ` initial delivery age
`Y_last k` and summing over `k : Fin K` yields the expectation of `cumMarginalMSE` evaluated at
the epoch duration `Γ`. -/
private theorem sum_integral_epochMSEIntegral_eq_integral_cumMarginalMSE
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ} (hμ : 0 < μ) (hθ : ∀ k, 0 < θ k)
    {Y_last : Fin K → Ω → ℝ} {Γ : Ω → ℝ}
    (hY_last : ∀ k, HasLaw (Y_last k) (ProbabilityTheory.expMeasure μ) P)
    (hind : ∀ k, IndepFun (Y_last k) Γ P)
    (hΓ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Γ ω) (hΓ_int : Integrable Γ P) :
    ∑ k : Fin K, ∫ ω, epochMSEIntegral (θ k) (σ k) (Y_last k ω) (Γ ω) ∂P =
      ∫ ω, cumMarginalMSE θ σ μ (Γ ω) ∂P := by
  let Γ_m : Ω → ℝ := hΓ_int.aestronglyMeasurable.mk Γ
  have hΓ_meas : Measurable Γ_m := hΓ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hΓ_ae : Γ =ᵐ[P] Γ_m := hΓ_int.aestronglyMeasurable.ae_eq_mk
  have hterm : ∀ k : Fin K,
      ∫ ω, epochMSEIntegral (θ k) (σ k) (Y_last k ω) (Γ ω) ∂P =
        ∫ ω, (σ k ^ 2 / (2 * θ k)) *
          (Γ ω - (1 / (2 * θ k)) * (μ / (2 * θ k + μ)) *
            (1 - Real.exp (-2 * θ k * Γ ω))) ∂P := fun k ↦ by
    have hθk := hθ k
    let f₁ : ℝ → ℝ := fun y ↦ Real.exp (-2 * θ k * y)
    let f₂ : ℝ → ℝ := fun g ↦ 1 - Real.exp (-2 * θ k * g)
    have hf₁_cont : Continuous f₁ := by fun_prop
    have hf₂_cont : Continuous f₂ := by fun_prop
    have hf₁_int_exp : Integrable f₁ (ProbabilityTheory.expMeasure μ) :=
      (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hμ).mpr (by linarith)
    have hf₁_int : Integrable (fun ω ↦ f₁ (Y_last k ω)) P :=
      integrable_comp_of_hasLaw (hY_last k) hf₁_int_exp
    have hf₁_mean : ∫ ω, f₁ (Y_last k ω) ∂P = μ / (2 * θ k + μ) := by
      change ∫ ω, (f₁ ∘ Y_last k) ω ∂P = μ / (2 * θ k + μ)
      rw [(hY_last k).integral_comp hf₁_cont.aestronglyMeasurable]
      exact integral_exp_neg_two_mul_expMeasure hμ hθk
    have hf₂_int : Integrable (fun ω ↦ f₂ (Γ ω)) P := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (hf₂_cont.comp_aestronglyMeasurable hΓ_int.aestronglyMeasurable) ?_
      filter_upwards [hΓ_nonneg] with ω hω
      have hexp_le : Real.exp (-2 * θ k * Γ ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hexp_pos : 0 < Real.exp (-2 * θ k * Γ ω) := Real.exp_pos _
      dsimp only [f₂]
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hexp_le)]
      linarith
    have hf₂m_int : Integrable (fun ω ↦ f₂ (Γ_m ω)) P :=
      hf₂_int.congr (hΓ_ae.mono fun ω hω ↦ congrArg f₂ hω)
    have hind_m : IndepFun (Y_last k) Γ_m P := (hind k).congr (EventuallyEq.refl _ _) hΓ_ae
    have hind_f : IndepFun (fun ω ↦ f₁ (Y_last k ω)) (fun ω ↦ f₂ (Γ_m ω)) P :=
      hind_m.comp hf₁_cont.measurable hf₂_cont.measurable
    have hmul_int_m : Integrable (fun ω ↦ f₁ (Y_last k ω) * f₂ (Γ_m ω)) P :=
      hind_f.integrable_mul hf₁_int hf₂m_int
    have hmul_int : Integrable (fun ω ↦ f₁ (Y_last k ω) * f₂ (Γ ω)) P :=
      hmul_int_m.congr (hΓ_ae.symm.mono fun ω hω ↦ by dsimp only; rw [hω])
    have hmul_eq : ∫ ω, f₁ (Y_last k ω) * f₂ (Γ ω) ∂P =
        (μ / (2 * θ k + μ)) * ∫ ω, f₂ (Γ ω) ∂P := by
      have hcongr1 : ∫ ω, f₁ (Y_last k ω) * f₂ (Γ ω) ∂P =
          ∫ ω, f₁ (Y_last k ω) * f₂ (Γ_m ω) ∂P :=
        integral_congr_ae (hΓ_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
      have hcongr2 : ∫ ω, f₂ (Γ_m ω) ∂P = ∫ ω, f₂ (Γ ω) ∂P :=
        integral_congr_ae (hΓ_ae.symm.mono fun ω hω ↦ congrArg f₂ hω)
      rw [hcongr1,
        hind_f.integral_fun_mul_eq_mul_integral hf₁_int.aestronglyMeasurable
          hf₂m_int.aestronglyMeasurable,
        hf₁_mean, hcongr2]
    have hfun : (fun ω ↦ epochMSEIntegral (θ k) (σ k) (Y_last k ω) (Γ ω)) =
        fun ω ↦ (σ k ^ 2 / (2 * θ k)) *
          (Γ ω - (1 / (2 * θ k)) * (f₁ (Y_last k ω) * f₂ (Γ ω))) := by
      ext ω
      rw [epochMSEIntegral_closed_form hθk.ne']
      dsimp only [f₁, f₂]; ring
    rw [hfun, integral_const_mul, integral_sub hΓ_int (hmul_int.const_mul _), integral_const_mul,
      hmul_eq, ← integral_const_mul (μ / (2 * θ k + μ)),
      ← integral_const_mul (1 / (2 * θ k)),
      ← integral_sub hΓ_int ((hf₂_int.const_mul _).const_mul _),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [f₂]; ring
  have hterm_int : ∀ k : Fin K, Integrable (fun ω ↦ (σ k ^ 2 / (2 * θ k)) *
      (Γ ω - (1 / (2 * θ k)) * (μ / (2 * θ k + μ)) *
        (1 - Real.exp (-2 * θ k * Γ ω)))) P := fun k ↦ by
    have hθk := hθ k
    have hf₂_cont : Continuous (fun g : ℝ ↦ 1 - Real.exp (-2 * θ k * g)) := by fun_prop
    have hf₂_int : Integrable (fun ω ↦ 1 - Real.exp (-2 * θ k * Γ ω)) P := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (hf₂_cont.comp_aestronglyMeasurable hΓ_int.aestronglyMeasurable) ?_
      filter_upwards [hΓ_nonneg] with ω hω
      have hexp_le : Real.exp (-2 * θ k * Γ ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hexp_pos : 0 < Real.exp (-2 * θ k * Γ ω) := Real.exp_pos _
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hexp_le)]; linarith
    exact (hΓ_int.sub (hf₂_int.const_mul _)).const_mul _
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
    ← integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact (cumMarginalMSE_eq_sum θ σ μ (Γ ω) (fun k ↦ (hθ k).ne')).symm

/-- Explicit Section III ↔ Section IV objective bridge: on any probability space `(Ω, P)` where
`Z ω = totalEpochService (M · ω) (Y · · ω)` has law `epochServiceMeasure K μ ε`, each `Y_last k`
has law `expMeasure μ` independently of `Z`, and `w` is a.e. nonnegative and integrable under
`epochServiceMeasure K μ ε`, the Section III single-wait sum-MSE objective with wait `w (Z ω)`
equals `policySumMSE θ σ μ ε w`. -/
theorem sumMSEPenalty_oneWaitStationaryAvgMSE_eq_policySumMSE
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} (hK : 1 ≤ K) {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : ∀ k, 0 < θ k)
    {M : Fin K → Ω → ℕ} {Y_last : Fin K → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ} {w : ℝ → ℝ}
    (hZ : HasLaw (fun ω ↦ totalEpochService (fun j ↦ M j ω) (fun j m ↦ Y j m ω))
      (epochServiceMeasure K μ ε) P)
    (hY_last : ∀ k, HasLaw (Y_last k) (ProbabilityTheory.expMeasure μ) P)
    (hind : ∀ k, IndepFun (Y_last k)
      (fun ω ↦ totalEpochService (fun j ↦ M j ω) (fun j m ↦ Y j m ω)) P)
    (hw_nonneg : ∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ w z)
    (hw_int : Integrable w (epochServiceMeasure K μ ε)) :
    sumMSEPenalty (oneWaitStationaryAvgMSE P θ σ M Y_last Y
        (fun ω ↦ w (totalEpochService (fun j ↦ M j ω) (fun j m ↦ Y j m ω)))) =
      policySumMSE θ σ μ ε w := by
  let Z : Ω → ℝ := fun ω ↦ totalEpochService (fun j ↦ M j ω) (fun j m ↦ Y j m ω)
  let w_m : ℝ → ℝ := hw_int.aestronglyMeasurable.mk w
  have hw_meas : Measurable w_m := hw_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw_ae : ∀ᵐ z ∂(epochServiceMeasure K μ ε), w z = w_m z :=
    hw_int.aestronglyMeasurable.ae_eq_mk
  have hwZ_ae : ∀ᵐ ω ∂P, w (Z ω) = w_m (Z ω) :=
    ae_of_ae_map hZ.aemeasurable (by rw [hZ.map_eq]; exact hw_ae)
  have hZ_pos : ∀ᵐ ω ∂P, 0 < Z ω :=
    ae_of_ae_map hZ.aemeasurable (by rw [hZ.map_eq]; exact ae_pos_epochServiceMeasure K μ ε)
  have hwZ_nonneg : ∀ᵐ ω ∂P, 0 ≤ w (Z ω) :=
    ae_of_ae_map hZ.aemeasurable (by rw [hZ.map_eq]; exact hw_nonneg)
  let Γ : Ω → ℝ := fun ω ↦ w (Z ω) + Z ω
  have hΓ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Γ ω := by
    filter_upwards [hwZ_nonneg, hZ_pos] with ω hwω hZω
    exact add_nonneg hwω hZω.le
  have hsum_int_ν : Integrable (fun z ↦ w z + z) (epochServiceMeasure K μ ε) :=
    hw_int.add (integrable_id_epochServiceMeasure hK hμ hε₀ hε₁)
  have hΓ_int : Integrable Γ P := integrable_comp_of_hasLaw hZ hsum_int_ν
  have hind_Γ : ∀ k, IndepFun (Y_last k) Γ P := fun k ↦ by
    have hm : IndepFun (Y_last k) (fun ω ↦ w_m (Z ω) + Z ω) P :=
      (hind k).comp measurable_id (hw_meas.add measurable_id)
    refine hm.congr (EventuallyEq.refl _ _) ?_
    filter_upwards [hwZ_ae] with ω hω
    dsimp only [Γ]; rw [hω]
  have hden : ∫ ω, Γ ω ∂P = policyExpectedDuration K μ ε w := by
    change ∫ ω, ((fun z ↦ w z + z) ∘ Z) ω ∂P = policyExpectedDuration K μ ε w
    rw [hZ.integral_comp hsum_int_ν.aestronglyMeasurable, policyExpectedDuration_def]
    refine integral_congr_ae (ae_of_all _ fun z ↦ add_comm _ _)
  have hnum : ∫ ω, cumMarginalMSE θ σ μ (Γ ω) ∂P = policyExpectedMSENum θ σ μ ε w := by
    have hcm_meas : AEStronglyMeasurable (fun z ↦ cumMarginalMSE θ σ μ (w z + z))
        (epochServiceMeasure K μ ε) :=
      (continuous_cumMarginalMSE θ σ μ).comp_aestronglyMeasurable hsum_int_ν.aestronglyMeasurable
    change ∫ ω, ((fun z ↦ cumMarginalMSE θ σ μ (w z + z)) ∘ Z) ω ∂P =
      policyExpectedMSENum θ σ μ ε w
    rw [hZ.integral_comp hcm_meas, policyExpectedMSENum_def]
    refine integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [add_comm])
  rw [sumMSEPenalty_def, policySumMSE_def]
  simp_rw [oneWaitStationaryAvgMSE_def, stationaryAvgMSE_def]
  rw [← Finset.sum_div,
    sum_integral_epochMSEIntegral_eq_integral_cumMarginalMSE hμ hθ hY_last hind_Γ hΓ_nonneg hΓ_int,
    hnum, hden]

/-- For a single process ($K = 1$) with zero erasures ($\epsilon = 0$), `epochServiceMeasure 1 μ 0`
collapses identically to `ProbabilityTheory.expMeasure μ`. -/
theorem epochServiceMeasure_one_zero (μ : ℝ) :
    epochServiceMeasure 1 μ 0 = ProbabilityTheory.expMeasure μ := by
  refine Measure.ext fun s hs ↦ ?_
  rw [epochServiceMeasure_def, Measure.sum_apply _ hs]
  rw [tsum_eq_single 0]
  · rw [smul_apply, smul_eq_mul,
      negativeBinomialWeight_eq_ofReal (le_refl 1) le_rfl zero_lt_one 0,
      negBinomWeight_def]
    norm_num [ProbabilityTheory.expMeasure]
  · intro n hn
    rw [smul_apply, smul_eq_mul,
      negativeBinomialWeight_eq_ofReal (le_refl 1) le_rfl zero_lt_one n,
      negBinomWeight_def, zero_pow hn]
    simp

/-- Exact literal causal equivalence for a single process without erasures ($K = 1, \epsilon = 0$):
when `Y_prev` and `Y_curr` are independent `expMeasure μ` service times, the previous epoch's
service time `Y_prev` coincides with the initial delivery age and the causal policy `w (Y_prev)`
achieves the exact coupled objective `policySumMSE θ σ μ 0 w`. -/
theorem causal_singleProcess_noErasure_avgMSE_eq_policySumMSE
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ σ : Fin 1 → ℝ} {μ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ 0)
    {Y_prev Y_curr : Ω → ℝ} (hind : IndepFun Y_prev Y_curr P)
    (hprev : HasLaw Y_prev (ProbabilityTheory.expMeasure μ) P)
    (hcurr : HasLaw Y_curr (ProbabilityTheory.expMeasure μ) P)
    {w : ℝ → ℝ}
    (hw_nonneg : ∀ᵐ z ∂(ProbabilityTheory.expMeasure μ), 0 ≤ w z)
    (hw_int : Integrable w (ProbabilityTheory.expMeasure μ)) :
    epochServiceMeasure 1 μ 0 = ProbabilityTheory.expMeasure μ ∧
      (∫ ω, epochMSEIntegral (θ 0) (σ 0) (Y_prev ω) (w (Y_prev ω) + Y_curr ω) ∂P) /
          (∫ ω, (w (Y_prev ω) + Y_curr ω) ∂P) =
        policySumMSE θ σ μ 0 w := by
  have hlaw_eq : epochServiceMeasure 1 μ 0 = ProbabilityTheory.expMeasure μ :=
    epochServiceMeasure_one_zero μ
  refine ⟨hlaw_eq, ?_⟩
  have hprob_exp : IsProbabilityMeasure (ProbabilityTheory.expMeasure μ) :=
    isProbabilityMeasure_expMeasure hμ
  let w_m : ℝ → ℝ := hw_int.aestronglyMeasurable.mk w
  have hw_meas : Measurable w_m := hw_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw_ae : ∀ᵐ z ∂(ProbabilityTheory.expMeasure μ), w z = w_m z :=
    hw_int.aestronglyMeasurable.ae_eq_mk
  have hwP_ae : ∀ᵐ ω ∂P, w (Y_prev ω) = w_m (Y_prev ω) :=
    ae_of_ae_map hprev.aemeasurable (by rw [hprev.map_eq]; exact hw_ae)
  have hid_exp : Integrable (fun z : ℝ ↦ z) (ProbabilityTheory.expMeasure μ) := by
    rw [← hlaw_eq]
    exact integrable_id_epochServiceMeasure (le_refl 1) hμ le_rfl zero_lt_one
  have hwP_int : Integrable (fun ω ↦ w (Y_prev ω)) P := integrable_comp_of_hasLaw hprev hw_int
  have hYcurr_int : Integrable Y_curr P :=
    integrable_comp_of_hasLaw (f := fun z : ℝ ↦ z) hcurr hid_exp
  have hden_int : Integrable (fun ω ↦ w (Y_prev ω) + Y_curr ω) P := hwP_int.add hYcurr_int
  have hden : ∫ ω, (w (Y_prev ω) + Y_curr ω) ∂P = policyExpectedDuration 1 μ 0 w := by
    rw [integral_add hwP_int hYcurr_int]
    have h1 : ∫ ω, w (Y_prev ω) ∂P = ∫ z, w z ∂(ProbabilityTheory.expMeasure μ) :=
      hprev.integral_comp hw_int.aestronglyMeasurable
    have h2 : ∫ ω, Y_curr ω ∂P = ∫ z, z ∂(ProbabilityTheory.expMeasure μ) :=
      hcurr.integral_comp hid_exp.aestronglyMeasurable
    rw [h1, h2, add_comm, ← integral_add hid_exp hw_int, policyExpectedDuration_def, hlaw_eq]
  have hpos_exp : ∀ᵐ z ∂(ProbabilityTheory.expMeasure μ), 0 < z := by
    rw [← hlaw_eq]; exact ae_pos_epochServiceMeasure 1 μ 0
  let e₁ : ℝ → ℝ := fun y ↦ Real.exp (-2 * θ 0 * y)
  let e₂ : ℝ → ℝ := fun y ↦ Real.exp (-2 * θ 0 * (y + w y))
  let e₂_m : ℝ → ℝ := fun y ↦ Real.exp (-2 * θ 0 * (y + w_m y))
  have he₁_cont : Continuous e₁ := by fun_prop
  have he₂m_meas : Measurable e₂_m := by fun_prop
  have he₁_int_exp : Integrable e₁ (ProbabilityTheory.expMeasure μ) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hμ).mpr (by linarith)
  have he₁_prev_int : Integrable (fun ω ↦ e₁ (Y_prev ω)) P :=
    integrable_comp_of_hasLaw hprev he₁_int_exp
  have he₁_curr_int : Integrable (fun ω ↦ e₁ (Y_curr ω)) P :=
    integrable_comp_of_hasLaw hcurr he₁_int_exp
  have he₂_int_exp : Integrable e₂ (ProbabilityTheory.expMeasure μ) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (he₁_cont.comp_aestronglyMeasurable (hid_exp.add hw_int).aestronglyMeasurable) ?_
    filter_upwards [hpos_exp, hw_nonneg] with z hz hwz
    dsimp only [e₂]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith
  have he₂m_int_exp : Integrable e₂_m (ProbabilityTheory.expMeasure μ) :=
    he₂_int_exp.congr (hw_ae.mono fun z hz ↦ by dsimp only [e₂, e₂_m]; rw [hz])
  have he₂m_prev_int : Integrable (fun ω ↦ e₂_m (Y_prev ω)) P :=
    integrable_comp_of_hasLaw hprev he₂m_int_exp
  have hind_e : IndepFun (fun ω ↦ e₂_m (Y_prev ω)) (fun ω ↦ e₁ (Y_curr ω)) P :=
    hind.comp he₂m_meas he₁_cont.measurable
  have hprod_m_int : Integrable (fun ω ↦ e₂_m (Y_prev ω) * e₁ (Y_curr ω)) P :=
    hind_e.integrable_mul he₂m_prev_int he₁_curr_int
  have hprod_int : Integrable (fun ω ↦ e₂ (Y_prev ω) * e₁ (Y_curr ω)) P :=
    hprod_m_int.congr (hwP_ae.mono fun ω hω ↦ by dsimp only [e₂, e₂_m]; rw [hω])
  have hprod_mean : ∫ ω, e₂ (Y_prev ω) * e₁ (Y_curr ω) ∂P =
      (∫ z, e₂ z ∂(ProbabilityTheory.expMeasure μ)) * (μ / (2 * θ 0 + μ)) := by
    have hcongr : ∫ ω, e₂ (Y_prev ω) * e₁ (Y_curr ω) ∂P =
        ∫ ω, e₂_m (Y_prev ω) * e₁ (Y_curr ω) ∂P :=
      integral_congr_ae (hwP_ae.mono fun ω hω ↦ by dsimp only [e₂, e₂_m]; rw [hω])
    have he₂m_mean : ∫ ω, e₂_m (Y_prev ω) ∂P = ∫ z, e₂_m z ∂(ProbabilityTheory.expMeasure μ) :=
      hprev.integral_comp he₂m_int_exp.aestronglyMeasurable
    have he₁_curr_mean : ∫ ω, e₁ (Y_curr ω) ∂P = ∫ z, e₁ z ∂(ProbabilityTheory.expMeasure μ) :=
      hcurr.integral_comp he₁_cont.aestronglyMeasurable
    rw [hcongr,
      hind_e.integral_fun_mul_eq_mul_integral he₂m_prev_int.aestronglyMeasurable
        he₁_curr_int.aestronglyMeasurable,
      he₂m_mean, he₁_curr_mean, integral_exp_neg_two_mul_expMeasure hμ hθ]
    congr 1
    exact integral_congr_ae (hw_ae.mono fun z hz ↦ by dsimp only [e₂, e₂_m]; rw [hz])
  have he₁_prev_mean : ∫ ω, e₁ (Y_prev ω) ∂P = μ / (2 * θ 0 + μ) := by
    change ∫ ω, (e₁ ∘ Y_prev) ω ∂P = μ / (2 * θ 0 + μ)
    rw [hprev.integral_comp he₁_cont.aestronglyMeasurable]
    exact integral_exp_neg_two_mul_expMeasure hμ hθ
  have hfun : (fun ω ↦ epochMSEIntegral (θ 0) (σ 0) (Y_prev ω) (w (Y_prev ω) + Y_curr ω)) =
      fun ω ↦ (σ 0 ^ 2 / (2 * θ 0)) * ((w (Y_prev ω) + Y_curr ω) -
        (1 / (2 * θ 0)) * (e₁ (Y_prev ω) - e₂ (Y_prev ω) * e₁ (Y_curr ω))) := by
    ext ω
    rw [epochMSEIntegral_closed_form hθ.ne']
    dsimp only [e₁, e₂]
    have hexp_split :
        Real.exp (-2 * θ 0 * Y_prev ω) * Real.exp (-2 * θ 0 * (w (Y_prev ω) + Y_curr ω)) =
          Real.exp (-2 * θ 0 * (Y_prev ω + w (Y_prev ω))) * Real.exp (-2 * θ 0 * Y_curr ω) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hinner :
        Real.exp (-2 * θ 0 * Y_prev ω) * (1 - Real.exp (-2 * θ 0 * (w (Y_prev ω) + Y_curr ω))) =
          Real.exp (-2 * θ 0 * Y_prev ω) -
            Real.exp (-2 * θ 0 * (Y_prev ω + w (Y_prev ω))) * Real.exp (-2 * θ 0 * Y_curr ω) := by
      rw [mul_sub, mul_one, hexp_split]
    rw [mul_assoc (1 / (2 * θ 0)), hinner]
  have hsub_term_int : Integrable
      (fun ω ↦ (1 / (2 * θ 0)) * (e₁ (Y_prev ω) - e₂ (Y_prev ω) * e₁ (Y_curr ω))) P :=
    (he₁_prev_int.sub hprod_int).const_mul _
  have hnum : ∫ ω, epochMSEIntegral (θ 0) (σ 0) (Y_prev ω) (w (Y_prev ω) + Y_curr ω) ∂P =
      policyExpectedMSENum θ σ μ 0 w := by
    rw [hfun, integral_const_mul, integral_sub hden_int hsub_term_int,
      hden, integral_const_mul, integral_sub he₁_prev_int hprod_int,
      he₁_prev_mean, hprod_mean, policyExpectedMSENum_def, policyExpectedDuration_def, hlaw_eq]
    have h1sub : μ / (2 * θ 0 + μ) -
        (∫ z, e₂ z ∂(ProbabilityTheory.expMeasure μ)) * (μ / (2 * θ 0 + μ)) =
        (μ / (2 * θ 0 + μ)) * ∫ z, (1 - e₂ z) ∂(ProbabilityTheory.expMeasure μ) := by
      rw [integral_sub (integrable_const (1 : ℝ)) he₂_int_exp, integral_const, probReal_univ,
        one_smul]
      ring
    have h1sub_int : Integrable (fun z ↦ 1 - e₂ z) (ProbabilityTheory.expMeasure μ) :=
      (integrable_const (1 : ℝ)).sub he₂_int_exp
    have hadd_int : Integrable (fun z ↦ z + w z) (ProbabilityTheory.expMeasure μ) :=
      hid_exp.add hw_int
    rw [h1sub, ← integral_const_mul (μ / (2 * θ 0 + μ)), ← integral_const_mul (1 / (2 * θ 0)),
      ← integral_sub hadd_int ((h1sub_int.const_mul _).const_mul _), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [e₂]
    rw [cumMarginalMSE_eq_sum θ σ μ (z + w z) (fun k ↦ by fin_cases k; exact hθ.ne'),
      Fin.sum_univ_one]
    ring
  rw [hnum, hden, policySumMSE_def]

/-! ### 2. Literal Causal Decoupled $w(Z_{\mathrm{prev}})$ Objective and Disproof of Theorem 1 -/

/-- Expected cumulative sum-MSE numerator under a literal causal waiting policy
$w(Z_{\mathrm{prev}})$ acting on an independent previous-epoch service time
$Z_{\mathrm{prev}} \sim \mathrm{epochServiceMeasure}\ K\ \mu\ \epsilon$, while the current epoch
service time is $Z_{\mathrm{curr}} \sim \mathrm{epochServiceMeasure}\ K\ \mu\ \epsilon$. -/
def causalPolicyExpectedMSENum {K : ℕ} (θ σ : Fin K → ℝ) (μ ε : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ z_curr,
    (∫ z_prev, cumMarginalMSE θ σ μ (w z_prev + z_curr) ∂(epochServiceMeasure K μ ε))
    ∂(epochServiceMeasure K μ ε)

/-- Unfolding lemma for `causalPolicyExpectedMSENum`. -/
theorem causalPolicyExpectedMSENum_def {K : ℕ} (θ σ : Fin K → ℝ) (μ ε : ℝ) (w : ℝ → ℝ) :
    causalPolicyExpectedMSENum θ σ μ ε w =
      ∫ z_curr,
        (∫ z_prev, cumMarginalMSE θ σ μ (w z_prev + z_curr) ∂(epochServiceMeasure K μ ε))
        ∂(epochServiceMeasure K μ ε) := by rfl

/-- Long-term average sum MSE achieved by a deterministic waiting policy $w$ under the literal
causal decoupled dynamics where the epoch duration is $w(Z_{\mathrm{prev}}) + Z_{\mathrm{curr}}$. -/
def causalPolicySumMSE {K : ℕ} (θ σ : Fin K → ℝ) (μ ε : ℝ) (w : ℝ → ℝ) : ℝ :=
  causalPolicyExpectedMSENum θ σ μ ε w / policyExpectedDuration K μ ε w

/-- Unfolding lemma for `causalPolicySumMSE`. -/
theorem causalPolicySumMSE_def {K : ℕ} (θ σ : Fin K → ℝ) (μ ε : ℝ) (w : ℝ → ℝ) :
    causalPolicySumMSE θ σ μ ε w =
      causalPolicyExpectedMSENum θ σ μ ε w / policyExpectedDuration K μ ε w := by rfl

/-- Product-measure integrability of `(z_prev, z_curr) ↦ cumMarginalMSE θ σ μ (w z_prev + z_curr)`
under `(epochServiceMeasure K μ ε).prod (epochServiceMeasure K μ ε)`. -/
private theorem integrable_prod_cumMarginalMSE {K : ℕ} {θ σ : Fin K → ℝ} {μ ε : ℝ} {w : ℝ → ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : ∀ k, 0 < θ k)
    (hw_nonneg : ∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ w z)
    (hw_int : Integrable w (epochServiceMeasure K μ ε)) :
    Integrable (fun p : ℝ × ℝ ↦ cumMarginalMSE θ σ μ (w p.1 + p.2))
      ((epochServiceMeasure K μ ε).prod (epochServiceMeasure K μ ε)) := by
  let ν := epochServiceMeasure K μ ε
  have : IsProbabilityMeasure ν := isProbabilityMeasure_epochServiceMeasure hK hμ hε₀ hε₁
  have h1 : Integrable (fun p : ℝ × ℝ ↦ w p.1) (ν.prod ν) := hw_int.comp_fst ν
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (ν.prod ν) :=
    (integrable_id_epochServiceMeasure hK hμ hε₀ hε₁).comp_snd ν
  have hsum : Integrable (fun p : ℝ × ℝ ↦ w p.1 + p.2) (ν.prod ν) := h1.add h2
  have hae1 : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), 0 ≤ w p.1 := Measure.quasiMeasurePreserving_fst.ae hw_nonneg
  have hae2 : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_pos_epochServiceMeasure K μ ε)
  refine Integrable.mono' (hsum.const_mul (totalStationaryVar θ σ))
    ((continuous_cumMarginalMSE θ σ μ).comp_aestronglyMeasurable hsum.aestronglyMeasurable) ?_
  filter_upwards [hae1, hae2] with p hp1 hp2
  have hnn : 0 ≤ w p.1 + p.2 := add_nonneg hp1 hp2.le
  rw [Real.norm_of_nonneg (cumMarginalMSE_nonneg hθ hμ hnn)]
  exact cumMarginalMSE_le_mul hθ hμ hnn

/-- Probability-space bridge for the literal causal decoupled policy $w(Z_{\mathrm{prev}})$: when
`Z_prev` and `Z_curr = totalEpochService ...` are independent with law `epochServiceMeasure K μ ε`
and each `Y_last k` has law `expMeasure μ` independently of `(Z_prev, Z_curr)`, the Section III
objective `sumMSEPenalty (oneWaitStationaryAvgMSE ...)` equals `causalPolicySumMSE θ σ μ ε w`. -/
theorem sumMSEPenalty_oneWaitStationaryAvgMSE_causal_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} (hK : 1 ≤ K) {θ σ : Fin K → ℝ} {μ ε : ℝ}
    (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hθ : ∀ k, 0 < θ k)
    {M : Fin K → Ω → ℕ} {Y_last : Fin K → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {Z_prev : Ω → ℝ} {w : ℝ → ℝ}
    (hZ_prev : HasLaw Z_prev (epochServiceMeasure K μ ε) P)
    (hZ_curr : HasLaw (fun ω ↦ totalEpochService (fun j ↦ M j ω) (fun j m ↦ Y j m ω))
      (epochServiceMeasure K μ ε) P)
    (hind_Z : IndepFun Z_prev
      (fun ω ↦ totalEpochService (fun j ↦ M j ω) (fun j m ↦ Y j m ω)) P)
    (hY_last : ∀ k, HasLaw (Y_last k) (ProbabilityTheory.expMeasure μ) P)
    (hind_Y : ∀ k, IndepFun (Y_last k)
      (fun ω ↦ (Z_prev ω, totalEpochService (fun j ↦ M j ω) (fun j m ↦ Y j m ω))) P)
    (hw_nonneg : ∀ᵐ z ∂(epochServiceMeasure K μ ε), 0 ≤ w z)
    (hw_int : Integrable w (epochServiceMeasure K μ ε)) :
    sumMSEPenalty (oneWaitStationaryAvgMSE P θ σ M Y_last Y (fun ω ↦ w (Z_prev ω))) =
      causalPolicySumMSE θ σ μ ε w := by
  let ν := epochServiceMeasure K μ ε
  have : IsProbabilityMeasure ν := isProbabilityMeasure_epochServiceMeasure hK hμ hε₀ hε₁
  let Z_curr : Ω → ℝ := fun ω ↦ totalEpochService (fun j ↦ M j ω) (fun j m ↦ Y j m ω)
  let Z_pair : Ω → ℝ × ℝ := fun ω ↦ (Z_prev ω, Z_curr ω)
  have hpair_law : HasLaw Z_pair (ν.prod ν) P := by
    refine ⟨hZ_prev.aemeasurable.prodMk hZ_curr.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ_prev.aemeasurable hZ_curr.aemeasurable).mp hind_Z,
      hZ_prev.map_eq, hZ_curr.map_eq]
  let w_m : ℝ → ℝ := hw_int.aestronglyMeasurable.mk w
  have hw_meas : Measurable w_m := hw_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw_ae : ∀ᵐ z ∂ν, w z = w_m z := hw_int.aestronglyMeasurable.ae_eq_mk
  have hwP_ae : ∀ᵐ ω ∂P, w (Z_prev ω) = w_m (Z_prev ω) :=
    ae_of_ae_map hZ_prev.aemeasurable (by rw [hZ_prev.map_eq]; exact hw_ae)
  have hwP_nonneg : ∀ᵐ ω ∂P, 0 ≤ w (Z_prev ω) :=
    ae_of_ae_map hZ_prev.aemeasurable (by rw [hZ_prev.map_eq]; exact hw_nonneg)
  have hZcurr_pos : ∀ᵐ ω ∂P, 0 < Z_curr ω :=
    ae_of_ae_map hZ_curr.aemeasurable
      (by rw [hZ_curr.map_eq]; exact ae_pos_epochServiceMeasure K μ ε)
  let Γ : Ω → ℝ := fun ω ↦ w (Z_prev ω) + Z_curr ω
  have hΓ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Γ ω := by
    filter_upwards [hwP_nonneg, hZcurr_pos] with ω hwω hZω
    exact add_nonneg hwω hZω.le
  have hwP_int : Integrable (fun ω ↦ w (Z_prev ω)) P := integrable_comp_of_hasLaw hZ_prev hw_int
  have hZcurr_int : Integrable Z_curr P :=
    integrable_comp_of_hasLaw hZ_curr (integrable_id_epochServiceMeasure hK hμ hε₀ hε₁)
  have hΓ_int : Integrable Γ P := hwP_int.add hZcurr_int
  have hind_Γ : ∀ k, IndepFun (Y_last k) Γ P := fun k ↦ by
    have hm : IndepFun (Y_last k) (fun ω ↦ w_m (Z_prev ω) + Z_curr ω) P :=
      (hind_Y k).comp measurable_id ((hw_meas.comp measurable_fst).add measurable_snd)
    refine hm.congr (EventuallyEq.refl _ _) ?_
    filter_upwards [hwP_ae] with ω hω
    dsimp only [Γ]; rw [hω]
  have hden : ∫ ω, Γ ω ∂P = policyExpectedDuration K μ ε w := by
    rw [integral_add hwP_int hZcurr_int]
    have h1 : ∫ ω, w (Z_prev ω) ∂P = ∫ z, w z ∂ν :=
      hZ_prev.integral_comp hw_int.aestronglyMeasurable
    have h2 : ∫ ω, Z_curr ω ∂P = ∫ z, z ∂ν :=
      hZ_curr.integral_comp (integrable_id_epochServiceMeasure hK hμ hε₀ hε₁).aestronglyMeasurable
    rw [h1, h2, add_comm, ← integral_add (integrable_id_epochServiceMeasure hK hμ hε₀ hε₁) hw_int,
      policyExpectedDuration_def]
  have hprod_int := integrable_prod_cumMarginalMSE (σ := σ) hK hμ hε₀ hε₁ hθ hw_nonneg hw_int
  have hnum : ∫ ω, cumMarginalMSE θ σ μ (Γ ω) ∂P = causalPolicyExpectedMSENum θ σ μ ε w := by
    change ∫ ω, ((fun p : ℝ × ℝ ↦ cumMarginalMSE θ σ μ (w p.1 + p.2)) ∘ Z_pair) ω ∂P =
      causalPolicyExpectedMSENum θ σ μ ε w
    rw [hpair_law.integral_comp hprod_int.aestronglyMeasurable,
      integral_prod_symm _ hprod_int, causalPolicyExpectedMSENum_def]
  rw [sumMSEPenalty_def, causalPolicySumMSE_def]
  simp_rw [oneWaitStationaryAvgMSE_def, stationaryAvgMSE_def]
  rw [← Finset.sum_div,
    sum_integral_epochMSEIntegral_eq_integral_cumMarginalMSE hμ hθ hY_last hind_Γ hΓ_nonneg hΓ_int,
    hnum, hden]

/-- Strict tangent-line convexity inequality for `cumMarginalMSE θ σ μ`: for `a ≠ b`,
`marginalMSEG θ σ μ a * (b - a) < cumMarginalMSE θ σ μ b - cumMarginalMSE θ σ μ a`. -/
private theorem cumMarginalMSE_sub_tangent_gt {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ)
    {a b : ℝ} (hne : a ≠ b) :
    marginalMSEG θ σ μ a * (b - a) < cumMarginalMSE θ σ μ b - cumMarginalMSE θ σ μ a := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (cumMarginalMSE θ σ μ)
      (marginalMSEG θ σ μ) hlt (continuous_cumMarginalMSE θ σ μ).continuousOn
      (fun u _ ↦ hasDerivAt_cumMarginalMSE θ σ μ u)
    have hdiff_pos : 0 < b - a := sub_pos.mpr hlt
    have hEq : cumMarginalMSE θ σ μ b - cumMarginalMSE θ σ μ a =
        marginalMSEG θ σ μ c * (b - a) := ((eq_div_iff hdiff_pos.ne').mp hslope).symm
    rw [hEq]
    exact mul_lt_mul_of_pos_right (strictMono_marginalMSEG hK hθ hσ hμ hc.1) hdiff_pos
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (cumMarginalMSE θ σ μ)
      (marginalMSEG θ σ μ) hgt (continuous_cumMarginalMSE θ σ μ).continuousOn
      (fun u _ ↦ hasDerivAt_cumMarginalMSE θ σ μ u)
    have hdiff_pos : 0 < a - b := sub_pos.mpr hgt
    have hEq1 : cumMarginalMSE θ σ μ a - cumMarginalMSE θ σ μ b =
        marginalMSEG θ σ μ c * (a - b) := ((eq_div_iff hdiff_pos.ne').mp hslope).symm
    have hEq : cumMarginalMSE θ σ μ b - cumMarginalMSE θ σ μ a =
        marginalMSEG θ σ μ c * (b - a) := by linarith
    rw [hEq]
    exact mul_lt_mul_of_neg_right (strictMono_marginalMSEG hK hθ hσ hμ hc.2) (sub_neg.mpr hgt)

/-- Weak tangent-line convexity inequality for `cumMarginalMSE θ σ μ`. -/
private theorem cumMarginalMSE_sub_tangent_ge {K : ℕ} {θ σ : Fin K → ℝ} {μ : ℝ}
    (hK : 0 < K) (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hμ : 0 < μ) (a b : ℝ) :
    marginalMSEG θ σ μ a * (b - a) ≤ cumMarginalMSE θ σ μ b - cumMarginalMSE θ σ μ a := by
  rcases eq_or_ne a b with rfl | hne
  · simp
  · exact (cumMarginalMSE_sub_tangent_gt hK hθ hσ hμ hne).le

/-- Disproof of Theorem 1 under the literal causal decoupled policy $w(Z_{\mathrm{prev}})$:
for all valid system parameters, the constant waiting policy
$w_{\mathrm{const}} \equiv H(\tau^*)$ is feasible and achieves strictly smaller
`causalPolicySumMSE` than the Theorem 1 threshold policy `optimalWaitPolicy θ σ μ ε fmax`. -/
theorem thm1_causal_strictly_beaten_by_const {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (_hfmax : 0 < fmax) :
    let w_const : ℝ → ℝ := fun _ ↦ epochWaitH K μ ε (optimalThreshold θ σ μ ε fmax)
    w_const ∈ feasibleWaitPolicies K μ ε fmax ∧
      causalPolicySumMSE θ σ μ ε w_const <
        causalPolicySumMSE θ σ μ ε (optimalWaitPolicy θ σ μ ε fmax) := by
  let ν := epochServiceMeasure K μ ε
  have : IsProbabilityMeasure ν := isProbabilityMeasure_epochServiceMeasure hK hμ hε₀ hε₁
  set τ_star := optimalThreshold θ σ μ ε fmax
  set w_bar := epochWaitH K μ ε τ_star
  let w_const : ℝ → ℝ := fun _ ↦ w_bar
  let w_star : ℝ → ℝ := optimalWaitPolicy θ σ μ ε fmax
  have hτ_pos : 0 < τ_star := optimalThreshold_pos hK hμ hε₀ hε₁ hθ hσ fmax
  have hw_bar_pos : 0 < w_bar := epochWaitH_pos hK hμ hε₀ hε₁ hτ_pos
  have hw_const_wait : policyExpectedWait K μ ε w_const = w_bar := by
    rw [policyExpectedWait_def]; simp [w_const]
  have hw_star_eq : w_star = thresholdWaitPolicy τ_star :=
    funext (optimalWaitPolicy_def θ σ μ ε fmax)
  have hw_star_wait : policyExpectedWait K μ ε w_star = w_bar := by
    rw [hw_star_eq, policyExpectedWait_thresholdWaitPolicy hK hμ hε₀ hε₁ hτ_pos.le]
  have hw_star_int : Integrable w_star ν := by
    rw [hw_star_eq]
    exact integrable_thresholdWaitPolicy_epochServiceMeasure hK hμ hε₀ hε₁ hτ_pos.le
  have hw_const_int : Integrable w_const ν := integrable_const w_bar
  have hw_const_mem : w_const ∈ feasibleWaitPolicies K μ ε fmax := by
    rw [mem_feasibleWaitPolicies_iff]
    refine ⟨ae_of_all _ fun _ ↦ hw_bar_pos.le, hw_const_int, ?_⟩
    rw [hw_const_wait, ← hw_star_wait]
    exact policyExpectedWait_optimalWaitPolicy_ge hK hμ hε₀ hε₁ hθ hσ fmax
  have hden_const : policyExpectedDuration K μ ε w_const = thresholdEpochDuration K μ ε τ_star := by
    rw [policyExpectedDuration_eq_add hK hμ hε₀ hε₁ hw_const_int, hw_const_wait,
      thresholdEpochDuration_def]
  have hden_star : policyExpectedDuration K μ ε w_star = thresholdEpochDuration K μ ε τ_star := by
    rw [hw_star_eq, policyExpectedDuration_thresholdWaitPolicy hK hμ hε₀ hε₁ hτ_pos.le]
  have hden_pos : 0 < thresholdEpochDuration K μ ε τ_star :=
    thresholdEpochDuration_pos hK hμ hε₀ hε₁ hτ_pos.le
  have htail_pos : 0 < ν (Set.Ioi τ_star) := by
    have hcdf_lt : ν.real (Set.Iic τ_star) < 1 := by
      rw [← epochCDF_eq_measureReal_Iic hK hμ hε₀ hε₁ τ_star]
      exact epochCDF_lt_one hK hε₀ hε₁ τ_star
    have hcompl : (Set.Iic τ_star)ᶜ = Set.Ioi τ_star := Set.compl_Iic
    have hreal_tail : 0 < ν.real (Set.Ioi τ_star) := by
      rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Iic]
      linarith
    exact ENNReal.toReal_pos_iff.mp hreal_tail |>.1
  have hinner_lt : ∀ z_curr : ℝ,
      (∫ z_prev, cumMarginalMSE θ σ μ (w_const z_prev + z_curr) ∂ν) <
        ∫ z_prev, cumMarginalMSE θ σ μ (w_star z_prev + z_curr) ∂ν := by
    intro z_curr
    let g : ℝ → ℝ := fun z_prev ↦
      (cumMarginalMSE θ σ μ (w_star z_prev + z_curr) -
          cumMarginalMSE θ σ μ (w_bar + z_curr)) -
        marginalMSEG θ σ μ (w_bar + z_curr) * (w_star z_prev - w_bar)
    have hg_nonneg : ∀ z_prev : ℝ, 0 ≤ g z_prev := fun z_prev ↦ by
      dsimp only [g]
      have hge := cumMarginalMSE_sub_tangent_ge hK hθ hσ hμ (w_bar + z_curr)
        (w_star z_prev + z_curr)
      have hsub : (w_star z_prev + z_curr) - (w_bar + z_curr) = w_star z_prev - w_bar := by ring
      rw [hsub] at hge; linarith
    have hg_pos_tail : ∀ z_prev ∈ Set.Ioi τ_star, 0 < g z_prev := fun z_prev hz ↦ by
      dsimp only [g]
      have hzero : w_star z_prev = 0 := by
        rw [hw_star_eq]; exact thresholdWaitPolicy_of_ge (le_of_lt hz)
      have hne : w_bar + z_curr ≠ w_star z_prev + z_curr := by rw [hzero]; linarith
      have hgt := cumMarginalMSE_sub_tangent_gt hK hθ hσ hμ hne
      have hsub : (w_star z_prev + z_curr) - (w_bar + z_curr) = w_star z_prev - w_bar := by ring
      rw [hsub] at hgt; linarith
    have hcum_star_int : Integrable (fun z_prev ↦ cumMarginalMSE θ σ μ (w_star z_prev + z_curr))
        ν := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuous_cumMarginalMSE θ σ μ).continuousOn (s := Set.Icc z_curr (τ_star + z_curr)))
      have hmeas : Measurable (fun z_prev ↦ cumMarginalMSE θ σ μ (w_star z_prev + z_curr)) :=
        (continuous_cumMarginalMSE θ σ μ).measurable.comp
          ((hw_star_eq ▸ measurable_thresholdWaitPolicy τ_star).add measurable_const)
      refine Integrable.mono' (integrable_const C) hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_pos_epochServiceMeasure K μ ε] with z_prev hz
      have hw_nn : 0 ≤ w_star z_prev := optimalWaitPolicy_nonneg θ σ μ ε fmax z_prev
      have hw_le : w_star z_prev ≤ τ_star := by
        rw [hw_star_eq, thresholdWaitPolicy_def]; exact max_le (by linarith) hτ_pos.le
      exact hC (w_star z_prev + z_curr) ⟨by linarith, by linarith⟩
    have hsub1_int : Integrable
        (fun z_prev ↦ cumMarginalMSE θ σ μ (w_star z_prev + z_curr) -
          cumMarginalMSE θ σ μ (w_bar + z_curr)) ν :=
      hcum_star_int.sub (integrable_const _)
    have hsub2_int : Integrable
        (fun z_prev ↦ marginalMSEG θ σ μ (w_bar + z_curr) * (w_star z_prev - w_bar)) ν :=
      (hw_star_int.sub (integrable_const w_bar)).const_mul _
    have hg_int : Integrable g ν := hsub1_int.sub hsub2_int
    have hg_int_pos : 0 < ∫ z_prev, g z_prev ∂ν := by
      by_contra hle
      have hzero : ∫ z_prev, g z_prev ∂ν = 0 :=
        le_antisymm (not_lt.mp hle) (integral_nonneg hg_nonneg)
      have hae0 : g =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hzero
      have hsub : Set.Ioi τ_star ⊆ {z_prev | ¬ g z_prev = 0} := fun z hz ↦ (hg_pos_tail z hz).ne'
      have hnull : ν {z_prev | ¬ g z_prev = 0} = 0 := by
        rw [Filter.EventuallyEq, ae_iff] at hae0
        exact hae0
      have htail0 : ν (Set.Ioi τ_star) = 0 := measure_mono_null hsub hnull
      exact htail_pos.ne' htail0
    have hwait_diff : ∫ z_prev, (w_star z_prev - w_bar) ∂ν = 0 := by
      rw [integral_sub hw_star_int (integrable_const w_bar), integral_const, probReal_univ,
        one_smul, ← policyExpectedWait_def, hw_star_wait, sub_self]
    have hg_eval : ∫ z_prev, g z_prev ∂ν =
        (∫ z_prev, cumMarginalMSE θ σ μ (w_star z_prev + z_curr) ∂ν) -
          ∫ z_prev, cumMarginalMSE θ σ μ (w_const z_prev + z_curr) ∂ν := by
      dsimp only [g, w_const]
      rw [integral_sub hsub1_int hsub2_int, integral_sub hcum_star_int (integrable_const _),
        integral_const_mul, hwait_diff, mul_zero, sub_zero]
    linarith
  have hint_const_outer : Integrable
      (fun z_curr ↦ ∫ z_prev, cumMarginalMSE θ σ μ (w_const z_prev + z_curr) ∂ν) ν :=
    (integrable_prod_cumMarginalMSE hK hμ hε₀ hε₁ hθ
      (ae_of_all _ fun _ ↦ hw_bar_pos.le) hw_const_int).integral_prod_right
  have hint_star_outer : Integrable
      (fun z_curr ↦ ∫ z_prev, cumMarginalMSE θ σ μ (w_star z_prev + z_curr) ∂ν) ν :=
    (integrable_prod_cumMarginalMSE hK hμ hε₀ hε₁ hθ
      (ae_of_all _ (optimalWaitPolicy_nonneg θ σ μ ε fmax)) hw_star_int).integral_prod_right
  have hnum_lt : causalPolicyExpectedMSENum θ σ μ ε w_const <
      causalPolicyExpectedMSENum θ σ μ ε w_star := by
    let Δ : ℝ → ℝ := fun z_curr ↦
      (∫ z_prev, cumMarginalMSE θ σ μ (w_star z_prev + z_curr) ∂ν) -
        ∫ z_prev, cumMarginalMSE θ σ μ (w_const z_prev + z_curr) ∂ν
    have hΔ_pos : ∀ z_curr : ℝ, 0 < Δ z_curr := fun z_curr ↦ sub_pos.mpr (hinner_lt z_curr)
    have hΔ_int : Integrable Δ ν := hint_star_outer.sub hint_const_outer
    have hΔ_int_pos : 0 < ∫ z_curr, Δ z_curr ∂ν := by
      by_contra hle
      have hzero : ∫ z_curr, Δ z_curr ∂ν = 0 :=
        le_antisymm (not_lt.mp hle) (integral_nonneg fun z ↦ (hΔ_pos z).le)
      have hae0 : Δ =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun z ↦ (hΔ_pos z).le) hΔ_int).mp hzero
      have hne : (ae ν).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero ν)
      obtain ⟨z_curr, hz⟩ := hae0.exists
      exact (hΔ_pos z_curr).ne' hz
    rw [integral_sub hint_star_outer hint_const_outer, ← causalPolicyExpectedMSENum_def,
      ← causalPolicyExpectedMSENum_def] at hΔ_int_pos
    linarith
  refine ⟨hw_const_mem, ?_⟩
  rw [causalPolicySumMSE_def, causalPolicySumMSE_def, hden_const, hden_star]
  exact div_lt_div_of_pos_right hnum_lt hden_pos

/-- Refutation of Theorem 1 under the literal causal decoupled waiting objective
`causalPolicySumMSE`: for all valid system parameters, `optimalWaitPolicy θ σ μ ε fmax` is not a
minimizer of `causalPolicySumMSE` on `feasibleWaitPolicies K μ ε fmax`. -/
theorem thm1_causal_not_isMinOn {K : ℕ} {θ σ : Fin K → ℝ} {μ ε fmax : ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hθ : ∀ k, 0 < θ k) (hσ : ∀ k, 0 < σ k) (hfmax : 0 < fmax) :
    ¬ IsMinOn (causalPolicySumMSE θ σ μ ε) (feasibleWaitPolicies K μ ε fmax)
      (optimalWaitPolicy θ σ μ ε fmax) := by
  intro hmin
  obtain ⟨hmem, hlt⟩ := thm1_causal_strictly_beaten_by_const hK hμ hε₀ hε₁ hθ hσ hfmax
  exact absurd (hmin hmem) (not_le_of_gt hlt)

/-- Unconditional concrete non-vacuity witness for the causal disproof of Theorem 1 on a
heterogeneous 2-process system ($K = 2$, $\theta = [1/10, 1/2]$, $\sigma = [1, \sqrt{2}]$,
$\mu = 1$, $\epsilon = 1/2$, $f_{\max} = 1/2$). -/
theorem thm1_causal_disproof_nonvacuous :
    let θ : Fin 2 → ℝ := ![(1 : ℝ) / 10, 1 / 2]
    let σ : Fin 2 → ℝ := ![(1 : ℝ), Real.sqrt 2]
    let w_const : ℝ → ℝ := fun _ ↦
      epochWaitH 2 1 (1 / 2) (optimalThreshold θ σ 1 (1 / 2) (1 / 2))
    w_const ∈ feasibleWaitPolicies 2 1 (1 / 2) (1 / 2) ∧
      causalPolicySumMSE θ σ 1 (1 / 2) w_const <
        causalPolicySumMSE θ σ 1 (1 / 2) (optimalWaitPolicy θ σ 1 (1 / 2) (1 / 2)) ∧
      ¬ IsMinOn (causalPolicySumMSE θ σ 1 (1 / 2)) (feasibleWaitPolicies 2 1 (1 / 2) (1 / 2))
        (optimalWaitPolicy θ σ 1 (1 / 2) (1 / 2)) := by
  intro θ σ w_const
  have hK : 1 ≤ 2 := by norm_num
  have hμ : (0 : ℝ) < 1 := by norm_num
  have hε₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hε₁ : (1 : ℝ) / 2 < 1 := by norm_num
  have hθ : ∀ k : Fin 2, 0 < θ k := fun k ↦ by fin_cases k <;> dsimp [θ] <;> norm_num
  have hσ : ∀ k : Fin 2, 0 < σ k := fun k ↦ by fin_cases k <;> dsimp [σ] <;> positivity
  have hfmax : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨hmem, hlt⟩ := thm1_causal_strictly_beaten_by_const hK hμ hε₀ hε₁ hθ hσ hfmax
  exact ⟨hmem, hlt, thm1_causal_not_isMinOn hK hμ hε₀ hε₁ hθ hσ hfmax⟩

end Papers.arxiv_2209_11213

end
