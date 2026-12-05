module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su-Chan Park, Joachim Krug, Léo Touzo,
   Peter Mörters, "Branching with selection and mutation I: Mutant fitness of Fr\'echet type",
   arXiv:2212.02631, https://arxiv.org/abs/2212.02631, DOI:
   https://doi.org/10.1007/s10955-023-03125-3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02631.LowerBound
public import Papers.arxiv_2212_02631.UpperBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Pareto

/-!
# Main Theorem (`Th:mainthm`), Survival Positivity, Asymptotics, and Witness

Formalizes the survival-probability limits and strict positivity for `FMM` and `MMM`, the main
almost-sure double-exponential growth rate theorem (`Th:mainthm` / `Eq:finala`) in both `∀ᵐ` and
conditional-probability forms, a concrete non-vacuity witness on `paretoMeasure 1 1`, the
continuous-relaxation comparison (`Eq:naive`, coincidence for `α * exp 1 ≤ 1`, and `< 7%` error
bound), and the large-`α` asymptotics from `Sec:steady` (`T(α) / α → exp 1`, `ν(α) * α → exp (-1)`,
`α * (exp (ν(α)) - 1) → exp (-1)`, and `O(α⁻²)` convergence of admissible periodic multipliers)
of `arXiv:2212.02631` (`fre_arxiv.tex`) under standard Lean axioms.

## Main declarations

- **Survival probabilities**: `tendsto_fmmLaw_real_survival_atTop`,
  `tendsto_mmmLaw_real_survival_atTop`, `fmmLaw_real_survival_pos`, `mmmLaw_real_survival_pos`,
  `fmmLaw_survival_pos`, `mmmLaw_survival_pos`.
- **Main theorem (`Th:mainthm` / `Eq:finala`)**: `thMainthm_fmm`, `thMainthm_mmm`,
  `thMainthm_fmm_cond`, `thMainthm_mmm_cond`, `thMainthm`.
- **Concrete Pareto witness**: `exists_pareto_survival_pos_and_mainthm_witness`.
- **Continuous relaxation (`Eq:naive`) and `α → ∞` asymptotics**: `naiveNu`, `nu_le_naiveNu`,
  `timeLag_eq_one_of_mul_exp_le_one`, `nu_eq_naiveNu_of_mul_exp_le_one`, `naiveNu_rel_err_lt`,
  `tendsto_timeLag_div_atTop`, `tendsto_nu_mul_atTop`,
  `tendsto_timeLag_mul_exp_nu_sub_one_atTop`, `tendsto_alpha_mul_exp_nu_sub_one_atTop`,
  `admissibleMultipliers_interval_width`, `admissibleMultipliers_sub_exp_nu_le`,
  `admissibleMultipliers_sub_exp_nu_eventually_le_div_sq`, `homogeneous_R_formula`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2212_02631

open TauCeti.Probability (markovChainLaw markovChainLaw_map_eval_zero)

/-! ### 1. Survival Probability Limits and Positivity -/

section SurvivalProbability

private lemma fmmLaw_ae_eval_zero_pos (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (f : ℝ) : ∀ᵐ ω ∂(fmmLaw β μ f), 0 < popSize (ω 0) := by
  let S : Set PopState := popSize ⁻¹' Set.Ioi 0
  have hS : MeasurableSet S := measurable_popSize measurableSet_Ioi
  have hm : (fmmLaw β μ f) {ω : ℕ → PopState | 0 < popSize (ω 0)}ᶜ = 0 := by
    rw [show {ω : ℕ → PopState | 0 < popSize (ω 0)}ᶜ =
        (fun ω : ℕ → PopState ↦ ω 0) ⁻¹' Sᶜ from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) hS.compl, fmmLaw_apply,
      markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hS.compl, Set.indicator_of_notMem]
    simp [S, popSize_apply]
  exact ae_iff.mpr hm

private lemma survival_of_lower_bound {β : unitInterval} (hβ₁ : (β : ℝ) < 1) {f α' : ℝ}
    (hf : 0 < f) {ω : ℕ → PopState} (h0 : 0 < popSize (ω 0))
    (hge : ∀ t ≥ 1,
      (1 - (β : ℝ)) ^ t * f ^ (chi α' (fun n : ℕ ↦ (n : ℝ) / 2) t) ≤ (popSize (ω t) : ℝ)) :
    ω ∈ survivalEvent := by
  refine (mem_survivalEvent_iff ω).mpr fun t ↦ ?_
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact h0
  · have h1β : 0 < 1 - (β : ℝ) := sub_pos.mpr hβ₁
    have hpos : 0 < (1 - (β : ℝ)) ^ t * f ^ (chi α' (fun n : ℕ ↦ (n : ℝ) / 2) t) := by positivity
    have : (0 : ℝ) < (popSize (ω t) : ℝ) := hpos.trans_le (hge t ht)
    exact_mod_cast this

/-- As initial fitness `f → ∞`, the survival probability of `FMM` converges to `1`. -/
theorem tendsto_fmmLaw_real_survival_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ)
    (hα : 0 < α) {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval)
    (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) :
    Tendsto (fun f : ℝ ↦ (fmmLaw β μ f).real survivalEvent) atTop (𝓝 1) := by
  have hlow := thMainlow_fmm α hα hμ β hβ₀ hβ₁ (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hle : ∀ᶠ f : ℝ in atTop,
      (fmmLaw β μ f).real {ω | ∀ t ≥ 1, (1 - (β : ℝ)) ^ t *
        f ^ (chi (α / (1 - 2 * (1 / 4))) (fun n : ℕ ↦ (n : ℝ) / 2) t) ≤
          (popSize (ω t) : ℝ)} ≤
      (fmmLaw β μ f).real survivalEvent := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun f hf ↦ ?_
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    exact (fmmLaw_ae_eval_zero_pos β μ f).mono fun ω h0 hge ↦
      survival_of_lower_bound hβ₁ hf h0 hge
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hle
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- As initial fitness `f → ∞`, the survival probability of `MMM` converges to `1`. -/
theorem tendsto_mmmLaw_real_survival_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ)
    (hα : 0 < α) {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval)
    (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) :
    Tendsto (fun f : ℝ ↦ (mmmLaw β μ f).real survivalEvent) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_fmmLaw_real_survival_atTop α hα hμ β hβ₀ hβ₁) tendsto_const_nhds
    (Eventually.of_forall fun f ↦ fmmLaw_real_survival_le_mmmLaw β μ f)
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- For every `f > 0`, `β ∈ (0, 1)`, and regularly varying right-tail distribution `μ`, the `FMM`
process survives with strictly positive probability. -/
theorem fmmLaw_real_survival_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval)
    (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) {f : ℝ} (hf : 0 < f) :
    0 < (fmmLaw β μ f).real survivalEvent := by
  have hev : ∀ᶠ F₀ : ℝ in atTop, 1 / 2 ≤ (fmmLaw β μ F₀).real survivalEvent :=
    (tendsto_fmmLaw_real_survival_atTop α hα hμ β hβ₀ hβ₁).eventually
      (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨F₀, hF₀, hsurv_F₀⟩ := ((eventually_ge_atTop (0 : ℝ)).and hev).exists
  let B₀ : Set PopState := popSize ⁻¹' Set.Ioi 0 ∩ totalFitness ⁻¹' {f}
  have hB₀ : MeasurableSet B₀ :=
    (measurable_popSize measurableSet_Ioi).inter
      (measurable_totalFitness (measurableSet_singleton f))
  let A₀ : Set (Π _ : Finset.Iic 0, PopState) :=
    {p | p ⟨0, Finset.mem_Iic.2 le_rfl⟩ ∈ B₀}
  have hA₀ : MeasurableSet A₀ := hB₀.preimage (measurable_pi_apply _)
  let A₁ : Set (Π _ : Finset.Iic 1, PopState) :=
    {p | 0 < popSize (p ⟨0, Finset.mem_Iic.2 (Nat.zero_le 1)⟩) ∧
      F₀ < maxMutant (p ⟨1, Finset.mem_Iic.2 le_rfl⟩)}
  have hA₁ : MeasurableSet A₁ :=
    ((measurable_popSize.comp (measurable_pi_apply _)) measurableSet_Ioi).inter
      ((measurable_maxMutant.comp (measurable_pi_apply _)) measurableSet_Ioi)
  have hstep0 : 0 < fmmLaw β μ f (Preorder.frestrictLe 1 ⁻¹' A₁) := by
    have hsub : Preorder.frestrictLe 0 ⁻¹' A₀ ∩ {ω : ℕ → PopState | F₀ < maxMutant (ω 1)} ⊆
        Preorder.frestrictLe 1 ⁻¹' A₁ := fun ω ⟨h0, h1⟩ ↦ ⟨h0.1, h1⟩
    have hval := fmmLaw_prefix_inter_succ_lt_maxMutant β μ f 0 hA₀ hF₀
    have hmem0 : [(f, false)] ∈ B₀ := by
      refine ⟨by simp [popSize_apply], ?_⟩
      simp [totalFitness_apply, max_eq_left hf.le]
    have hmap0 : ((fmmLaw β μ f).map (Preorder.frestrictLe 0)) A₀ = 1 := by
      rw [Measure.map_apply (Preorder.measurable_frestrictLe 0) hA₀,
        show Preorder.frestrictLe 0 ⁻¹' A₀ = (fun ω : ℕ → PopState ↦ ω 0) ⁻¹' B₀ from rfl,
        ← Measure.map_apply (measurable_pi_apply 0) hB₀, fmmLaw_apply,
        markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hB₀, Set.indicator_of_mem hmem0,
        Pi.one_apply]
    have hconst : ∀ p ∈ A₀, totalFitness (p ⟨0, Finset.mem_Iic.2 le_rfl⟩) = f := fun _ hp ↦ hp.2
    have hG : 0 < μ.real (Set.Ioi F₀) :=
      measureReal_Ioi_pos_of_hasRegularlyVaryingRightTail hμ F₀
    have hprob_pos : 0 < 1 - Real.exp (-((β : ℝ) * f * μ.real (Set.Ioi F₀))) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (mul_pos hβ₀ hf) hG)))
    have hlint : fmmLaw β μ f (Preorder.frestrictLe 0 ⁻¹' A₀ ∩
          {ω : ℕ → PopState | F₀ < maxMutant (ω 1)}) =
        ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * f * μ.real (Set.Ioi F₀)))) := by
      rw [hval, setLIntegral_congr_fun hA₀ (fun p hp ↦ by rw [hconst p hp]), setLIntegral_const,
        hmap0, mul_one]
    exact (ENNReal.ofReal_pos.mpr hprob_pos).trans_le (hlint ▸ measure_mono hsub)
  have hsurv_enn : ENNReal.ofReal (1 / 2) * fmmLaw β μ f (Preorder.frestrictLe 1 ⁻¹' A₁) ≤
      fmmLaw β μ f survivalEvent := by
    have hsub : Preorder.frestrictLe 1 ⁻¹' A₁ ∩ shiftPath 1 ⁻¹' survivalEvent ⊆
        survivalEvent := fun ω ⟨hpre, hsh⟩ ↦ (mem_survivalEvent_iff ω).mpr fun t ↦ by
      cases t with
      | zero => exact hpre.1
      | succ k =>
        simpa [shiftPath_apply, Nat.add_comm] using
          (mem_survivalEvent_iff (shiftPath 1 ω)).mp hsh k
    refine le_trans ?_ (measure_mono hsub)
    rw [fmmLaw_apply, markovChainLaw_prefix_inter_shift _ _ 1 hA₁ measurableSet_survivalEvent]
    have hmono : ∀ p ∈ A₁,
        ENNReal.ofReal (1 / 2) ≤
          markovChainLaw (Measure.dirac (p ⟨1, Finset.mem_Iic.2 le_rfl⟩)) (fmmStepKernel β μ)
            survivalEvent := fun p hp ↦ by
      have hdom := popDom_singleton_of_lt_maxMutant hF₀ hp.2
      have hle := fmmLaw_real_le_markovChainLaw_of_popDom_of_mono β μ F₀ hdom
        measurableSet_survivalEvent measurableSet_survivalEvent fun hd h ↦
        (mem_survivalEvent_iff _).mpr fun t ↦
          ((mem_survivalEvent_iff _).mp h t).trans_le (popSize_le_of_popDom (hd t))
      have hreal : 1 / 2 ≤
          (markovChainLaw (Measure.dirac (p ⟨1, Finset.mem_Iic.2 le_rfl⟩)) (fmmStepKernel β μ)).real
            survivalEvent := hsurv_F₀.trans hle
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ survivalEvent)]
      exact ENNReal.ofReal_le_ofReal hreal
    refine le_trans ?_ (setLIntegral_mono' hA₁ hmono)
    rw [setLIntegral_const, Measure.map_apply (Preorder.measurable_frestrictLe 1) hA₁,
      ← fmmLaw_apply]
  have hpos_enn : 0 < fmmLaw β μ f survivalEvent :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hstep0.ne').trans_le hsurv_enn
  exact ENNReal.toReal_pos hpos_enn.ne' (measure_ne_top _ _)

/-- For every `f > 0`, `β ∈ (0, 1)`, and regularly varying right-tail distribution `μ`, the `MMM`
process survives with strictly positive probability. -/
theorem mmmLaw_real_survival_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval)
    (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) {f : ℝ} (hf : 0 < f) :
    0 < (mmmLaw β μ f).real survivalEvent :=
  (fmmLaw_real_survival_pos α hα hμ β hβ₀ hβ₁ hf).trans_le (fmmLaw_real_survival_le_mmmLaw β μ f)

/-- Extended-nonnegative survival positivity for `FMM`. -/
theorem fmmLaw_survival_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval)
    (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) {f : ℝ} (hf : 0 < f) :
    0 < fmmLaw β μ f survivalEvent := by
  by_contra h0
  have hle : fmmLaw β μ f survivalEvent = 0 := le_antisymm (not_lt.mp h0) bot_le
  have hreal : (fmmLaw β μ f).real survivalEvent = 0 := by rw [Measure.real_def, hle]; simp
  linarith [fmmLaw_real_survival_pos α hα hμ β hβ₀ hβ₁ hf]

/-- Extended-nonnegative survival positivity for `MMM`. -/
theorem mmmLaw_survival_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval)
    (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) {f : ℝ} (hf : 0 < f) :
    0 < mmmLaw β μ f survivalEvent :=
  (fmmLaw_survival_pos α hα hμ β hβ₀ hβ₁ hf).trans_le (by
    have := fmmLaw_real_survival_le_mmmLaw β μ f
    rw [Measure.real_def, Measure.real_def] at this
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp this)

end SurvivalProbability

/-! ### 2. Main Theorem (`Th:mainthm` / `Eq:finala`) and Concrete Pareto Witness -/

section MainTheoremStatements

private lemma ae_tendsto_nu_of_bounds {P : Measure (ℕ → PopState)} (α : ℝ) (hα : 0 < α)
    (hlo : ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ survivalEvent →
      ∀ᶠ t : ℕ in atTop, nu (α + 1 / ((n : ℝ) + 1)) ≤
        Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ))
    (hhi : ∀ n : ℕ, ∀ᵐ ω ∂P,
      ∀ᶠ t : ℕ in atTop, Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) ≤
        nu (α / (1 + 1 / ((n : ℝ) + 1)))) :
    ∀ᵐ ω ∂P, ω ∈ survivalEvent →
      Tendsto (fun t : ℕ ↦ Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ)) atTop
        (𝓝 (nu α)) := by
  have hcont : ContinuousAt nu α := nu_continuousOn.continuousAt (isOpen_Ioi.mem_nhds hα)
  have hrec : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_lo : Tendsto (fun n : ℕ ↦ nu (α + 1 / ((n : ℝ) + 1))) atTop (𝓝 (nu α)) :=
    hcont.tendsto.comp (by simpa using tendsto_const_nhds.add hrec)
  have hlim_hi : Tendsto (fun n : ℕ ↦ nu (α / (1 + 1 / ((n : ℝ) + 1)))) atTop (𝓝 (nu α)) := by
    refine hcont.tendsto.comp ?_
    have hdiv : Tendsto (fun n : ℕ ↦ α / (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 (α / (1 + 0))) :=
      tendsto_const_nhds.div ((tendsto_const_nhds (x := (1 : ℝ))).add hrec) (by norm_num)
    simpa using hdiv
  refine ((ae_all_iff.mpr hlo).and (ae_all_iff.mpr hhi)).mono fun ω ⟨hω_lo, hω_hi⟩ hsurv ↦ ?_
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hev_lo := (hω_lo · hsurv)
  have hn_lo : ∀ᶠ n : ℕ in atTop, nu α - ε < nu (α + 1 / ((n : ℝ) + 1)) :=
    hlim_lo.eventually (lt_mem_nhds (by linarith))
  have hn_hi : ∀ᶠ n : ℕ in atTop, nu (α / (1 + 1 / ((n : ℝ) + 1))) < nu α + ε :=
    hlim_hi.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n, hlo_n, hhi_n⟩ := (hn_lo.and hn_hi).exists
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hev_lo n).and (hω_hi n))
  refine ⟨N, fun t ht ↦ ?_⟩
  obtain ⟨ht_lo, ht_hi⟩ := hN t ht
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

private lemma cond_eq_one_of_ae_on {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Set Ω} (hS : MeasurableSet S) (hS_pos : 0 < P S) {E : Set Ω}
    (hae : ∀ᵐ ω ∂P, ω ∈ S → ω ∈ E) : P[E | S] = 1 := by
  rw [ProbabilityTheory.cond_apply hS]
  have hdiff : P (S \ E) = 0 :=
    measure_mono_null (t := {ω : Ω | ¬ (ω ∈ S → ω ∈ E)})
      (fun _ ⟨h1, h2⟩ h ↦ h2 (h h1)) (ae_iff.mp hae)
  have hSE : P (S ∩ E) = P S := by
    have hsplit : S = (S ∩ E) ∪ (S \ E) := (Set.inter_union_sdiff S E).symm
    have hle1 : P (S ∩ E) ≤ P S := measure_mono Set.inter_subset_left
    have hle2 : P S ≤ P (S ∩ E) + P (S \ E) :=
      (measure_mono hsplit.subset).trans (measure_union_le _ _)
    rw [hdiff, add_zero] at hle2
    exact le_antisymm hle1 hle2
  rw [hSE, ENNReal.inv_mul_cancel hS_pos.ne' (measure_ne_top P S)]

/-- `Th:mainthm` (`Eq:finala`) for `FMM` (almost-sure form): almost surely on `survivalEvent`,
`Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) → nu α`. -/
theorem thMainthm_fmm {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α) {L : ℝ → ℝ}
    (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval) (hβ₀ : 0 < (β : ℝ))
    (hβ₁ : (β : ℝ) < 1) (f : ℝ) :
    ∀ᵐ ω ∂(fmmLaw β μ f), ω ∈ survivalEvent →
      Tendsto (fun t : ℕ ↦ Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ)) atTop
        (𝓝 (nu α)) :=
  ae_tendsto_nu_of_bounds α hα
    (fun n ↦ eqMain1_fmm α hα (lt_add_of_pos_right α (by positivity)) hμ β hβ₀ hβ₁ f)
    (fun n ↦ eqMain2_fmm α hα (by positivity)
      (div_lt_self hα (lt_add_of_pos_right 1 (by positivity))) hμ β hβ₁ f)

/-- `Th:mainthm` (`Eq:finala`) for `MMM` (almost-sure form): almost surely on `survivalEvent`,
`Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ) → nu α`. -/
theorem thMainthm_mmm {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α) {L : ℝ → ℝ}
    (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval) (hβ₀ : 0 < (β : ℝ))
    (hβ₁ : (β : ℝ) < 1) (f : ℝ) :
    ∀ᵐ ω ∂(mmmLaw β μ f), ω ∈ survivalEvent →
      Tendsto (fun t : ℕ ↦ Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ)) atTop
        (𝓝 (nu α)) :=
  ae_tendsto_nu_of_bounds α hα
    (fun n ↦ eqMain1_mmm α hα (lt_add_of_pos_right α (by positivity)) hμ β hβ₀ hβ₁ f)
    (fun n ↦ eqMain2_mmm α hα (by positivity)
      (div_lt_self hα (lt_add_of_pos_right 1 (by positivity))) hμ β hβ₁ f)

/-- `Th:mainthm` (`Eq:finala`) for `FMM` (conditional-probability form): for `f > 0`,
`P(log(log(X(t)))/t → nu α | survivalEvent) = 1`. -/
theorem thMainthm_fmm_cond {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval)
    (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) {f : ℝ} (hf : 0 < f) :
    (fmmLaw β μ f)[{ω | Tendsto (fun t : ℕ ↦ Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ))
      atTop (𝓝 (nu α))} | survivalEvent] = 1 :=
  cond_eq_one_of_ae_on (fmmLaw β μ f) measurableSet_survivalEvent
    (fmmLaw_survival_pos α hα hμ β hβ₀ hβ₁ hf) (thMainthm_fmm α hα hμ β hβ₀ hβ₁ f)

/-- `Th:mainthm` (`Eq:finala`) for `MMM` (conditional-probability form): for `f > 0`,
`P(log(log(X(t)))/t → nu α | survivalEvent) = 1`. -/
theorem thMainthm_mmm_cond {μ : Measure ℝ} [IsProbabilityMeasure μ] (α : ℝ) (hα : 0 < α)
    {L : ℝ → ℝ} (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval)
    (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) {f : ℝ} (hf : 0 < f) :
    (mmmLaw β μ f)[{ω | Tendsto (fun t : ℕ ↦ Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ))
      atTop (𝓝 (nu α))} | survivalEvent] = 1 :=
  cond_eq_one_of_ae_on (mmmLaw β μ f) measurableSet_survivalEvent
    (mmmLaw_survival_pos α hα hμ β hβ₀ hβ₁ hf) (thMainthm_mmm α hα hμ β hβ₀ hβ₁ f)

/-- Full statement of `Th:mainthm` (`Eq:finala`): for `α > 0`, there is a unique `T : ℕ` with
`1 ≤ T` and `((T : ℝ) - 1) ^ T / T ^ (T - 1) < α ≤ T ^ (T + 1) / (T + 1) ^ T`, and setting
`ν = (1 / T) * Real.log (T / α)`, both `FMM` and `MMM` survive with positive probability and
converge conditionally almost surely on survival at double-exponential rate `ν`. -/
theorem thMainthm {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {L : ℝ → ℝ}
    (hμ : μ.HasRegularlyVaryingRightTail α L) (β : unitInterval) (hβ₀ : 0 < (β : ℝ))
    (hβ₁ : (β : ℝ) < 1) {f : ℝ} (hf : 0 < f) :
    ∃! T : ℕ, 1 ≤ T ∧
      ((T : ℝ) - 1) ^ T / (T : ℝ) ^ (T - 1) < α ∧
      α ≤ (T : ℝ) ^ (T + 1) / (T + 1 : ℝ) ^ T ∧
      let ν := (1 / (T : ℝ)) * Real.log ((T : ℝ) / α)
      (0 < (fmmLaw β μ f).real survivalEvent ∧
        (fmmLaw β μ f)[{ω | Tendsto (fun t : ℕ ↦
          Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ)) atTop (𝓝 ν)} | survivalEvent] = 1) ∧
      (0 < (mmmLaw β μ f).real survivalEvent ∧
        (mmmLaw β μ f)[{ω | Tendsto (fun t : ℕ ↦
          Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ))
            atTop (𝓝 ν)} | survivalEvent] = 1) := by
  obtain ⟨T, ⟨hT, hlo, hhi⟩, huniq⟩ := existsUnique_timeLag_pow hα
  have hT_eq : T = timeLag α := by
    refine (timeLag_eq_of_bounds hT ?_ ?_).symm
    · rw [← alphaBoundary_pred_sub_eq hT]; exact hlo
    · rw [alphaBoundary_apply]; exact hhi
  have hν : (1 / (T : ℝ)) * Real.log ((T : ℝ) / α) = nu α := by rw [hT_eq, nu_apply]
  refine ⟨T, ⟨hT, hlo, hhi, ?_, ?_⟩, fun T' ⟨hT', hlo', hhi', _⟩ ↦ huniq T' ⟨hT', hlo', hhi'⟩⟩
  · exact ⟨fmmLaw_real_survival_pos α hα hμ β hβ₀ hβ₁ hf,
      hν ▸ thMainthm_fmm_cond α hα hμ β hβ₀ hβ₁ hf⟩
  · exact ⟨mmmLaw_real_survival_pos α hα hμ β hβ₀ hβ₁ hf,
      hν ▸ thMainthm_mmm_cond α hα hμ β hβ₀ hβ₁ hf⟩

/-- Concrete joint non-vacuity witness on `paretoMeasure 1 1` (`α = 1`, `timeLag 1 = 3`,
`nu 1 = (1 / 3) * Real.log 3`, `β = 1 / 2`, `f = 2`), establishing that all standing hypotheses
and conclusions of `Th:mainthm` are jointly realized on a canonical heavy-tailed distribution
with strictly positive survival probability. -/
theorem exists_pareto_survival_pos_and_mainthm_witness :
    let μ : Measure ℝ := paretoMeasure 1 1
    let _ : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure one_pos one_pos
    let β : unitInterval := ⟨1 / 2, by norm_num⟩
    IsProbabilityMeasure μ ∧
      (∃ L : ℝ → ℝ, μ.HasRegularlyVaryingRightTail 1 L) ∧
      timeLag 1 = 3 ∧
      nu 1 = (1 / 3 : ℝ) * Real.log 3 ∧
      0 < (fmmLaw β μ 2).real survivalEvent ∧
      0 < (mmmLaw β μ 2).real survivalEvent ∧
      (fmmLaw β μ 2)[{ω | Tendsto (fun t : ℕ ↦
        Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ)) atTop
          (𝓝 ((1 / 3 : ℝ) * Real.log 3))} | survivalEvent] = 1 ∧
      (mmmLaw β μ 2)[{ω | Tendsto (fun t : ℕ ↦
        Real.log (Real.log (popSize (ω t) : ℝ)) / (t : ℝ)) atTop
          (𝓝 ((1 / 3 : ℝ) * Real.log 3))} | survivalEvent] = 1 := by
  let μ : Measure ℝ := paretoMeasure 1 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure one_pos one_pos
  let β : unitInterval := ⟨1 / 2, by norm_num⟩
  obtain ⟨L, hμ⟩ := exists_hasRegularlyVaryingRightTail_paretoMeasure one_pos
  have hν : nu 1 = (1 / 3 : ℝ) * Real.log 3 := by
    rw [nu_apply, timeLag_one]; norm_num
  have hβ₀ : 0 < (β : ℝ) := by norm_num [β]
  have hβ₁ : (β : ℝ) < 1 := by norm_num [β]
  exact ⟨inferInstance, ⟨L, hμ⟩, timeLag_one, hν,
    fmmLaw_real_survival_pos 1 one_pos hμ β hβ₀ hβ₁ (by norm_num),
    mmmLaw_real_survival_pos 1 one_pos hμ β hβ₀ hβ₁ (by norm_num),
    hν ▸ thMainthm_fmm_cond 1 one_pos hμ β hβ₀ hβ₁ (by norm_num),
    hν ▸ thMainthm_mmm_cond 1 one_pos hμ β hβ₀ hβ₁ (by norm_num)⟩

end MainTheoremStatements

/-! ### 3. Continuous Relaxation (`Eq:naive`) and Large-`α` Asymptotics (`Sec:steady`) -/

section RemarksAndAsymptotics

/-- Continuous relaxation of `nu α` maximizing `(1 / x) * Real.log (x / α)` over real `x ≥ 1`
(`Eq:naive` in `Sec:sim`). -/
def naiveNu (α : ℝ) : ℝ :=
  if 1 ≤ α * Real.exp 1 then 1 / (Real.exp 1 * α) else -Real.log α

/-- Definitional unfolding of `naiveNu`. -/
theorem naiveNu_def :
    naiveNu = fun α : ℝ ↦ if 1 ≤ α * Real.exp 1 then 1 / (Real.exp 1 * α) else -Real.log α := by
  rfl

/-- Pointwise evaluation of `naiveNu`. -/
@[simp, grind =]
theorem naiveNu_apply (α : ℝ) :
    naiveNu α = if 1 ≤ α * Real.exp 1 then 1 / (Real.exp 1 * α) else -Real.log α := by
  rfl

/-- `nu α ≤ naiveNu α` for every `α > 0`. -/
theorem nu_le_naiveNu {α : ℝ} (hα : 0 < α) : nu α ≤ naiveNu α := by
  rw [nu_apply, naiveNu_apply]
  exact (naiveNu_isGreatest hα).2 ⟨(timeLag α : ℝ), by exact_mod_cast one_le_timeLag α, rfl⟩

/-- Whenever `0 < α` and `α * Real.exp 1 ≤ 1`, `timeLag α = 1`. -/
theorem timeLag_eq_one_of_mul_exp_le_one {α : ℝ} (hα : 0 < α) (hle : α * Real.exp 1 ≤ 1) :
    timeLag α = 1 := by
  have hexp : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hα_half : α ≤ 1 / 2 := by
    have h1 : α ≤ 1 / Real.exp 1 := (le_div_iff₀ (Real.exp_pos 1)).mpr hle
    exact h1.trans (one_div_le_one_div_of_le (by norm_num) hexp.le)
  refine timeLag_eq_of_bounds le_rfl (by simpa [alphaBoundary_zero] using hα) ?_
  rw [alphaBoundary_one]
  exact hα_half

/-- Whenever `0 < α` and `α * Real.exp 1 ≤ 1`, `nu α = -Real.log α = naiveNu α`. -/
theorem nu_eq_naiveNu_of_mul_exp_le_one {α : ℝ} (hα : 0 < α) (hle : α * Real.exp 1 ≤ 1) :
    nu α = naiveNu α := by
  rw [nu_apply, timeLag_eq_one_of_mul_exp_le_one hα hle, Nat.cast_one, one_div_one, one_mul,
    one_div, Real.log_inv, naiveNu_apply]
  split_ifs with h1
  · have heq : α * Real.exp 1 = 1 := le_antisymm hle h1
    have hα_eq : α = (Real.exp 1)⁻¹ := eq_inv_of_mul_eq_one_left heq
    rw [hα_eq, Real.log_inv, neg_neg, Real.log_exp, mul_inv_cancel₀ (Real.exp_pos 1).ne',
      div_one]
  · rfl

private lemma ratio_timeLag_div_alpha_ge_two {α : ℝ} (hα : 0 < α) :
    (2 : ℝ) ≤ (timeLag α : ℝ) / α := by
  let T := timeLag α
  have hT := one_le_timeLag α
  have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hspec := timeLag_spec hα
  have h1 : ((T : ℝ) / alphaBoundary T) ≤ (T : ℝ) / α :=
    div_le_div_of_nonneg_left hT_r.le hα hspec.2.2
  have h_eq : (T : ℝ) / alphaBoundary T = (1 + 1 / (T : ℝ)) ^ T := by
    rw [alphaBoundary_apply, div_div_eq_mul_div, pow_succ',
      show (T : ℝ) * (T + 1 : ℝ) ^ T / ((T : ℝ) * (T : ℝ) ^ T) =
        ((T + 1 : ℝ) / (T : ℝ)) ^ T by rw [div_pow]; field_simp [hT_r.ne']]
    congr 1; field_simp [hT_r.ne']
  have hnonneg : (-2 : ℝ) ≤ 1 / (T : ℝ) := by
    have : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
    linarith
  have hbern := one_add_mul_le_pow hnonneg T
  have h2 : (2 : ℝ) ≤ (1 + 1 / (T : ℝ)) ^ T := by
    have : (T : ℝ) * (1 / (T : ℝ)) = 1 := mul_one_div_cancel hT_r.ne'
    linarith
  exact h2.trans (h_eq ▸ h1)

private lemma ratio_timeLag_div_alpha_le_four {α : ℝ} (hα : 0 < α) (hlt : 1 < α * Real.exp 1) :
    (timeLag α : ℝ) / α ≤ 4 := by
  let T := timeLag α
  have hT := one_le_timeLag α
  rcases eq_or_lt_of_le hT with hT1 | hT2
  · have h1 : (T : ℝ) / α = 1 / α := by rw [show T = 1 from hT1.symm, Nat.cast_one]
    have h2 : 1 / α < Real.exp 1 := (div_lt_iff₀ hα).mpr (by linarith)
    have h3 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    exact (h1 ▸ (h2.trans h3)).le
  · have hspec := timeLag_spec hα
    have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hT2)
    have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have h1 : (T : ℝ) / α < (T : ℝ) / alphaBoundary (T - 1) :=
      div_lt_div_of_pos_left hT_r (alphaBoundary_pos (by omega)) hspec.2.1
    have h_eq : (T : ℝ) / alphaBoundary (T - 1) = ((T : ℝ) / ((T : ℝ) - 1)) ^ T := by
      rw [← alphaBoundary_pred_sub_eq hT, div_div_eq_mul_div,
        show (T : ℝ) * (T : ℝ) ^ (T - 1) = (T : ℝ) ^ T by
          rw [← pow_succ', Nat.sub_add_cancel hT], div_pow]
    rcases eq_or_lt_of_le (show 2 ≤ T by omega) with h2 | h3
    · have hT2' : T = 2 := h2.symm
      rw [hT2', show (2 - 1 : ℕ) = 1 by omega, alphaBoundary_one] at h1
      change (T : ℝ) / α ≤ 4
      rw [hT2']; norm_num at h1 ⊢; linarith
    · rcases eq_or_lt_of_le (show 3 ≤ T by omega) with h3' | h4
      · have hT3' : T = 3 := h3'.symm
        rw [hT3', show (3 - 1 : ℕ) = 2 by omega, alphaBoundary_two] at h1
        change (T : ℝ) / α ≤ 4
        rw [hT3']; norm_num at h1 ⊢; linarith
      · have h_base : (T : ℝ) / ((T : ℝ) - 1) = 1 + 1 / ((T : ℝ) - 1) := by
          field_simp [hTm1_pos.ne']; ring
        have h_step : 1 + 1 / ((T : ℝ) - 1) ≤ Real.exp (1 / ((T : ℝ) - 1)) := by
          linarith [Real.add_one_le_exp (1 / ((T : ℝ) - 1))]
        have h_pow : (1 + 1 / ((T : ℝ) - 1)) ^ (T - 1) ≤ Real.exp 1 := by
          calc (1 + 1 / ((T : ℝ) - 1)) ^ (T - 1)
              ≤ (Real.exp (1 / ((T : ℝ) - 1))) ^ (T - 1) :=
                pow_le_pow_left₀ (by positivity) h_step (T - 1)
            _ = Real.exp (((T - 1 : ℕ) : ℝ) * (1 / ((T : ℝ) - 1))) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp 1 := by
                rw [Nat.cast_sub hT, Nat.cast_one, mul_one_div_cancel hTm1_pos.ne']
        have h_fac : 1 + 1 / ((T : ℝ) - 1) ≤ 4 / 3 := by
          have : (3 : ℝ) ≤ (T : ℝ) - 1 := by
            have : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (h4 : 4 ≤ T)
            linarith
          have := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 3) this
          linarith
        have h_pow_succ : (1 + 1 / ((T : ℝ) - 1)) ^ T =
            (1 + 1 / ((T : ℝ) - 1)) ^ (T - 1) * (1 + 1 / ((T : ℝ) - 1)) := by
          rw [← pow_succ, Nat.sub_add_cancel hT]
        have h_prod : ((T : ℝ) / ((T : ℝ) - 1)) ^ T ≤ Real.exp 1 * (4 / 3) := by
          rw [h_base, h_pow_succ]
          refine mul_le_mul h_pow h_fac ?_ (Real.exp_pos 1).le
          have : (0 : ℝ) ≤ (T : ℝ) - 1 := hTm1_pos.le
          positivity
        have h_e43 : Real.exp 1 * (4 / 3) < 4 := by linarith [Real.exp_one_lt_d9]
        linarith [h1, h_eq, h_prod, h_e43]

/-- Relative-error bound from `Sec:sim` (`fre_arxiv.tex:398`): for every `α > 0`, the continuous
relaxation `naiveNu α` approximates `nu α` within strictly less than `7%` relative error. -/
theorem naiveNu_rel_err_lt {α : ℝ} (hα : 0 < α) :
    (naiveNu α - nu α) / nu α < 7 / 100 := by
  have hnu_pos : 0 < nu α := nu_pos hα
  by_cases hle : α * Real.exp 1 ≤ 1
  · rw [nu_eq_naiveNu_of_mul_exp_le_one hα hle, sub_self, zero_div]; norm_num
  · have hlt : 1 < α * Real.exp 1 := not_le.mp hle
    rw [naiveNu_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h)]
    have hlo : 2 ≤ (timeLag α : ℝ) / α := ratio_timeLag_div_alpha_ge_two hα
    have hhi : (timeLag α : ℝ) / α ≤ 4 := ratio_timeLag_div_alpha_le_four hα hlt
    let x : ℝ := (timeLag α : ℝ) * nu α
    have hx_eq : x = Real.log ((timeLag α : ℝ) / α) := by
      dsimp only [x]; rw [nu_apply]; field_simp [(Nat.cast_pos.mpr (timeLag_pos α)).ne']
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hx_lo : Real.log 2 ≤ x := hx_eq ▸ Real.log_le_log (by norm_num) hlo
    have hx_hi : x ≤ 2 * Real.log 2 := by
      rw [hx_eq, show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by
        rw [Real.log_pow]; norm_num]
      refine Real.log_le_log (div_pos (Nat.cast_pos.mpr (timeLag_pos α)) hα) ?_
      norm_num; exact hhi
    let t : ℝ := (x - Real.log 2) / Real.log 2
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx_lo) hlog2_pos.le
    have ht1 : t ≤ 1 := (div_le_one hlog2_pos).mpr (by linarith)
    have hconv := convexOn_exp.2 (Set.mem_univ (Real.log 2)) (Set.mem_univ (2 * Real.log 2))
      (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hconv
    have hlin : (1 - t) * Real.log 2 + t * (2 * Real.log 2) = x := by
      dsimp only [t]; field_simp [hlog2_pos.ne']; ring
    have hexp_2log2 : Real.exp (2 * Real.log 2) = 4 := by
      rw [show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by norm_num)]
      norm_num
    rw [hlin, Real.exp_log (by norm_num), hexp_2log2] at hconv
    have hexp_x : Real.exp x = (timeLag α : ℝ) / α := by
      rw [hx_eq, Real.exp_log (div_pos (Nat.cast_pos.mpr (timeLag_pos α)) hα)]
    have h_const : 2 < (107 / 100 : ℝ) * Real.exp 1 * Real.log 2 := by
      nlinarith [Real.exp_one_gt_d9, Real.log_two_gt_d9]
    have h_mul_pos : 0 < 1 + t := by linarith
    have h_secant : (1 - t) * 2 + t * 4 < (107 / 100 : ℝ) * Real.exp 1 * x := by
      calc (1 - t) * 2 + t * 4 = (1 + t) * 2 := by ring
        _ < (1 + t) * ((107 / 100 : ℝ) * Real.exp 1 * Real.log 2) :=
          mul_lt_mul_of_pos_left h_const h_mul_pos
        _ = (107 / 100 : ℝ) * Real.exp 1 * ((1 - t) * Real.log 2 + t * (2 * Real.log 2)) := by ring
        _ = (107 / 100 : ℝ) * Real.exp 1 * x := by rw [hlin]
    have h_bound : (timeLag α : ℝ) / α <
        (107 / 100 : ℝ) * Real.exp 1 * ((timeLag α : ℝ) * nu α) :=
      hexp_x ▸ hconv.trans_lt h_secant
    have hT_pos : (0 : ℝ) < (timeLag α : ℝ) := Nat.cast_pos.mpr (timeLag_pos α)
    have h_inv : 1 / (Real.exp 1 * α) < (107 / 100 : ℝ) * nu α := by
      have h1 : (timeLag α : ℝ) * (1 / (Real.exp 1 * α)) <
          (timeLag α : ℝ) * ((107 / 100 : ℝ) * nu α) := by
        calc (timeLag α : ℝ) * (1 / (Real.exp 1 * α)) = ((timeLag α : ℝ) / α) / Real.exp 1 := by
              ring
          _ < ((107 / 100 : ℝ) * Real.exp 1 * ((timeLag α : ℝ) * nu α)) / Real.exp 1 :=
              div_lt_div_of_pos_right h_bound (Real.exp_pos 1)
          _ = (timeLag α : ℝ) * ((107 / 100 : ℝ) * nu α) := by
              field_simp [(Real.exp_pos 1).ne']
      exact lt_of_mul_lt_mul_left h1 hT_pos.le
    rw [div_lt_iff₀ hnu_pos]
    linarith

/-- As `α → ∞`, `timeLag α / α → exp 1` (`fre_arxiv.tex:1710`). -/
theorem tendsto_timeLag_div_atTop :
    Tendsto (fun α : ℝ ↦ (timeLag α : ℝ) / α) atTop (𝓝 (Real.exp 1)) := by
  have hT_atTop : Tendsto (fun α : ℝ ↦ timeLag α) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ) + 1, fun α hα ↦ ?_⟩
    have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα
    have hlt : (N : ℝ) + 1 < (timeLag α : ℝ) := hα.trans_lt (alpha_lt_timeLag hα_pos)
    exact Nat.le_of_lt_succ (by exact_mod_cast (by linarith : (N : ℝ) < (timeLag α : ℝ) + 1))
  have h_low_tend : Tendsto (fun α : ℝ ↦ (1 + 1 / (timeLag α : ℝ)) ^ timeLag α) atTop
      (𝓝 (Real.exp 1)) :=
    (Real.tendsto_one_add_div_pow_exp 1).comp hT_atTop
  have h_up_tend : Tendsto (fun α : ℝ ↦ Real.exp 1 + 1 / α) atTop (𝓝 (Real.exp 1)) := by
    simpa using (tendsto_const_nhds (x := Real.exp 1)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have h_low_ev : ∀ᶠ α : ℝ in atTop,
      (1 + 1 / (timeLag α : ℝ)) ^ timeLag α ≤ (timeLag α : ℝ) / α := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦ ?_
    have hT := one_le_timeLag α
    have hT_r : (0 : ℝ) < (timeLag α : ℝ) := Nat.cast_pos.mpr hT
    have h1 := div_le_div_of_nonneg_left hT_r.le hα (timeLag_spec hα).2.2
    have h_eq : (timeLag α : ℝ) / alphaBoundary (timeLag α) =
        (1 + 1 / (timeLag α : ℝ)) ^ timeLag α := by
      rw [alphaBoundary_apply, div_div_eq_mul_div, pow_succ',
        show (timeLag α : ℝ) * (timeLag α + 1 : ℝ) ^ timeLag α /
            ((timeLag α : ℝ) * (timeLag α : ℝ) ^ timeLag α) =
          ((timeLag α + 1 : ℝ) / (timeLag α : ℝ)) ^ timeLag α by
            rw [div_pow]; field_simp [hT_r.ne']]
      congr 1; field_simp [hT_r.ne']
    exact h_eq ▸ h1
  have h_up_ev : ∀ᶠ α : ℝ in atTop, (timeLag α : ℝ) / α ≤ Real.exp 1 + 1 / α := by
    refine (eventually_gt_atTop (1 / 2 : ℝ)).mono fun α hα ↦ ?_
    have hα_pos : 0 < α := lt_trans (by norm_num) hα
    have hspec := timeLag_spec hα_pos
    have h_exp := alphaBoundary_div_exp_le (timeLag α - 1)
    have hT1 : ((timeLag α - 1 : ℕ) : ℝ) / Real.exp 1 < α := h_exp.trans_lt hspec.2.1
    have hT_sub : ((timeLag α - 1 : ℕ) : ℝ) = (timeLag α : ℝ) - 1 := by
      rw [Nat.cast_sub hspec.1, Nat.cast_one]
    rw [hT_sub, div_lt_iff₀ (Real.exp_pos 1)] at hT1
    exact (div_le_iff₀ hα_pos).mpr (by
      have h_calc : (timeLag α : ℝ) < (Real.exp 1 + 1 / α) * α := by
        calc (timeLag α : ℝ) < α * Real.exp 1 + 1 := by linarith
          _ = (Real.exp 1 + 1 / α) * α := by field_simp [hα_pos.ne']
      exact h_calc.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low_tend h_up_tend h_low_ev h_up_ev

/-- As `α → ∞`, `nu α * α → (exp 1)⁻¹` (`fre_arxiv.tex:1700`). -/
theorem tendsto_nu_mul_atTop :
    Tendsto (fun α : ℝ ↦ nu α * α) atTop (𝓝 (Real.exp 1)⁻¹) := by
  have hcont : ContinuousAt (fun u : ℝ ↦ u⁻¹ * Real.log u) (Real.exp 1) :=
    (continuousAt_inv₀ (Real.exp_pos 1).ne').mul
      (Real.continuousAt_log (Real.exp_pos 1).ne')
  have hlim : Tendsto (fun α : ℝ ↦ ((timeLag α : ℝ) / α)⁻¹ * Real.log ((timeLag α : ℝ) / α))
      atTop (𝓝 ((Real.exp 1)⁻¹ * Real.log (Real.exp 1))) :=
    hcont.tendsto.comp tendsto_timeLag_div_atTop
  rw [Real.log_exp, mul_one] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦ ?_)
  have hT_pos : (0 : ℝ) < (timeLag α : ℝ) := Nat.cast_pos.mpr (timeLag_pos α)
  dsimp only
  rw [nu_apply]
  field_simp [hα.ne', hT_pos.ne']

/-- As `α → ∞`, `timeLag α * (exp (nu α) - 1) → 1`. -/
theorem tendsto_timeLag_mul_exp_nu_sub_one_atTop :
    Tendsto (fun α : ℝ ↦ (timeLag α : ℝ) * (Real.exp (nu α) - 1)) atTop (𝓝 1) := by
  have hTnu : Tendsto (fun α : ℝ ↦ (timeLag α : ℝ) * nu α) atTop (𝓝 1) := by
    have hlog := (Real.continuousAt_log (Real.exp_pos 1).ne').tendsto.comp
      tendsto_timeLag_div_atTop
    rw [Real.log_exp] at hlog
    refine hlog.congr fun α ↦ ?_
    dsimp only [Function.comp_def]
    have hT_pos : (0 : ℝ) < (timeLag α : ℝ) := Nat.cast_pos.mpr (timeLag_pos α)
    rw [nu_apply]
    field_simp [hT_pos.ne']
  have hT_atTop : Tendsto (fun α : ℝ ↦ (timeLag α : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_refl _) (tendsto_id.congr' ((eventually_gt_atTop (0 : ℝ)).mono
      fun _ hα ↦ by rfl) |> fun _ ↦
        tendsto_atTop.mpr fun b ↦ (eventually_gt_atTop (max b 0)).mono fun α hα ↦
          (le_max_left b 0).trans (hα.trans (alpha_lt_timeLag ((le_max_right b 0).trans_lt hα))).le)
  have hnu_zero : Tendsto nu atTop (𝓝 0) := by
    have hinv : Tendsto (fun α : ℝ ↦ (timeLag α : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hT_atTop
    have hprod := hinv.mul hTnu
    rw [zero_mul] at hprod
    exact hprod.congr fun α ↦ by
      have hT_pos : (0 : ℝ) < (timeLag α : ℝ) := Nat.cast_pos.mpr (timeLag_pos α)
      field_simp [hT_pos.ne']
  have hslope : Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
    have hs := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    simp only [Real.exp_zero, zero_add, smul_eq_mul] at hs
    exact hs.congr fun t ↦ by rw [div_eq_inv_mul]
  have hnu_within : Tendsto nu atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within nu hnu_zero
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hα ↦ (nu_pos hα).ne')
  have h_ratio := hslope.comp hnu_within
  have hprod := hTnu.mul h_ratio
  rw [one_mul] at hprod
  exact hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦ by
    dsimp only [Function.comp_def]
    rw [mul_assoc, mul_div_cancel₀ _ (nu_pos hα).ne'])

/-- As `α → ∞`, `α * (exp (nu α) - 1) → (exp 1)⁻¹` (asymptotic mean log fitness `P = 1 / e`,
`fre_arxiv.tex:1706`). -/
theorem tendsto_alpha_mul_exp_nu_sub_one_atTop :
    Tendsto (fun α : ℝ ↦ α * (Real.exp (nu α) - 1)) atTop (𝓝 (Real.exp 1)⁻¹) := by
  have h_inv : Tendsto (fun α : ℝ ↦ ((timeLag α : ℝ) / α)⁻¹) atTop (𝓝 (Real.exp 1)⁻¹) :=
    (continuousAt_inv₀ (Real.exp_pos 1).ne').tendsto.comp tendsto_timeLag_div_atTop
  have hprod := h_inv.mul tendsto_timeLag_mul_exp_nu_sub_one_atTop
  rw [mul_one] at hprod
  exact hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦ by
    have hT_pos : (0 : ℝ) < (timeLag α : ℝ) := Nat.cast_pos.mpr (timeLag_pos α)
    field_simp [hα.ne', hT_pos.ne'])

/-- Exact width of the admissible periodic multiplier band (`fre_arxiv.tex:1709`):
`T / (T - 1) - (T + 1) / T = 1 / ((T - 1) * T)`. -/
theorem admissibleMultipliers_interval_width (α : ℝ) (hT : 1 < timeLag α) :
    (timeLag α : ℝ) / ((timeLag α : ℝ) - 1) - ((timeLag α : ℝ) + 1) / (timeLag α : ℝ) =
      1 / (((timeLag α : ℝ) - 1) * (timeLag α : ℝ)) := by
  have hT_r : (timeLag α : ℝ) ≠ 0 := (Nat.cast_pos.mpr (timeLag_pos α)).ne'
  have hTm1 : (timeLag α : ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hT)).ne'
  field_simp [hT_r, hTm1]
  ring

/-- Uniform bound on deviation of any admissible periodic multiplier sequence from `exp (nu α)`
(`fre_arxiv.tex:1712-1713`): `|φ k - exp (nu α)| ≤ 1 / ((T - 1) * T)` when `1 < timeLag α`. -/
theorem admissibleMultipliers_sub_exp_nu_le {α : ℝ} (hα : 0 < α) (hT : 1 < timeLag α)
    {φ : ℕ → ℝ} (hφ : AdmissibleMultipliers α φ) (k : ℕ) :
    |φ k - Real.exp (nu α)| ≤ 1 / (((timeLag α : ℝ) - 1) * (timeLag α : ℝ)) := by
  let lo : ℝ := ((timeLag α : ℝ) + 1) / (timeLag α : ℝ)
  let hi : ℝ := (timeLag α : ℝ) / ((timeLag α : ℝ) - 1)
  have hhom := homogeneousMultipliers_admissible hα
  rw [admissibleMultipliers_iff] at hφ hhom
  have hφ_lo : lo ≤ φ k := hφ.2.2.1 k
  have hφ_hi : φ k ≤ hi := hφ.2.2.2.1 hT k
  have he_lo : lo ≤ Real.exp (nu α) := hhom.2.2.1 k
  have he_hi : Real.exp (nu α) ≤ hi := hhom.2.2.2.1 hT k
  rw [← admissibleMultipliers_interval_width α hT, abs_sub_le_iff]
  constructor <;> linarith

/-- Explicit `O(α⁻²)` bound for admissible periodic multipliers as `α → ∞` (`fre_arxiv.tex:1713`):
eventually `|φ k - exp (nu α)| ≤ 2 / ((exp 1) ^ 2 * α ^ 2)` for all admissible `φ` and `k`. -/
theorem admissibleMultipliers_sub_exp_nu_eventually_le_div_sq :
    ∀ᶠ α : ℝ in atTop, ∀ {φ : ℕ → ℝ}, AdmissibleMultipliers α φ → ∀ k : ℕ,
      |φ k - Real.exp (nu α)| ≤ 2 / (Real.exp 1 ^ 2 * α ^ 2) := by
  have h_prod : Tendsto (fun α : ℝ ↦ ((timeLag α : ℝ) / α - 1 / α) * ((timeLag α : ℝ) / α))
      atTop (𝓝 (Real.exp 1 ^ 2)) := by
    have h1 := tendsto_timeLag_div_atTop.sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    have h2 := h1.mul tendsto_timeLag_div_atTop
    simpa [sub_zero, sq] using h2
  have hev_lb : ∀ᶠ α : ℝ in atTop,
      Real.exp 1 ^ 2 / 2 ≤ ((timeLag α : ℝ) / α - 1 / α) * ((timeLag α : ℝ) / α) :=
    h_prod.eventually (le_mem_nhds (by linarith [sq_pos_of_pos (Real.exp_pos 1)] :
      Real.exp 1 ^ 2 / 2 < Real.exp 1 ^ 2))
  refine ((eventually_gt_atTop (1 / 2 : ℝ)).and hev_lb).mono fun α ⟨hα_half, hlb⟩ φ hφ k ↦ ?_
  have hα : 0 < α := lt_trans (by norm_num) hα_half
  have hT : 1 < timeLag α := by
    have hspec := timeLag_spec hα
    by_contra hle
    have hT1 : timeLag α = 1 := le_antisymm (not_lt.mp hle) hspec.1
    have hbad := hspec.2.2
    rw [hT1, alphaBoundary_one] at hbad
    linarith
  have h_eq : (((timeLag α : ℝ) - 1) * (timeLag α : ℝ)) =
      (((timeLag α : ℝ) / α - 1 / α) * ((timeLag α : ℝ) / α)) * α ^ 2 := by
    field_simp [hα.ne']
  have h_den : Real.exp 1 ^ 2 * α ^ 2 / 2 ≤ ((timeLag α : ℝ) - 1) * (timeLag α : ℝ) := by
    rw [h_eq]
    nlinarith [sq_pos_of_pos hα]
  refine (admissibleMultipliers_sub_exp_nu_le hα hT hφ k).trans ?_
  have he_pos : 0 < Real.exp 1 ^ 2 * α ^ 2 / 2 := by positivity
  exact (div_le_div_of_nonneg_left zero_le_one he_pos h_den).trans_eq (by ring)

/-- Algebraic identity for the homogeneous-state logarithmic frequency profile
(`fre_arxiv.tex:1696-1697`): for `J = exp (-nu α * m)`,
`(m / α) * J - 1 = -(1 / (nu α * α)) * J * Real.log J - 1`. -/
theorem homogeneous_R_formula {α : ℝ} (hα : 0 < α) (m : ℝ) :
    let J := Real.exp (-nu α * m)
    (m / α) * J - 1 = -(1 / (nu α * α)) * J * Real.log J - 1 := by
  intro J
  have hnu : nu α ≠ 0 := (nu_pos hα).ne'
  have hα_ne : α ≠ 0 := hα.ne'
  dsimp only [J]
  rw [Real.log_exp]
  field_simp [hnu, hα_ne]

end RemarksAndAsymptotics

end Papers.arxiv_2212_02631

end
