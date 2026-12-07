module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gael Carranza, Sanath Kumar
   Krishnamurthy, Susan Athey, "Flexible and Efficient Contextual Bandits with Heterogeneous
   Treatment Effect Oracles", arXiv:2203.16668 (v2), https://arxiv.org/abs/2203.16668. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16668.PerEpochBounds
public import Papers.arxiv_2203_16668.Schedules

import Mathlib.Probability.Kernel.Disintegration.Integral
import Papers.arxiv_2203_16668.RLossProperties

/-!
# Counterexamples for Early-Epoch Inductive Regret Claims

This module isolates the counterexamples for the boundary index claim in `Lemma 5`
(`lem:reg-est-accuracy`) at $m = \min(m^*, \hat{m}) + 1$ and the omitted learning-rate growth
condition $\gamma_m \le 2\gamma_{m+1}$ ($m \ge 2$) in `Lemma 6` (`lem:policy-reg-bound`) and
`Lemma 7` (`lem:QmRegTrue`), under standard Lean axioms.

## Main results

- `Papers.arxiv_2203_16668.erratum_lemma5_boundary_counterexample`: counterexample on a 2-action
  bandit with $B = 1/4$ and $m^* = 1$ showing that the evaluation-error bound of `Lemma 5` can
  fail at the boundary epoch $m = \min(m^*, \hat{m}) + 1 = 2$.
- `Papers.arxiv_2203_16668.erratum_lemma6_gamma_ratio_counterexample`: counterexample on a
  realizable 2-action bandit ($B = 0$, $m^* = \top$) with `Assumption 1`, strictly increasing
  schedule $\tau$, in-support datasets $S_1, S_2$ ($\hat{g}_3 = g_{\mathrm{bad}}$ with probability
  $> 9/10$), and `eventReg` for all $m \ge 1$, showing that $\gamma_2 > 2\gamma_3$ breaks both
  inequalities of `Lemma 6` and the expected regret bound of `Lemma 7` at $m = 3$.

## Formalization notes

Corresponds to `main.tex` (`arXiv:2203.16668v2`):
- Appendix B.7 states the bound for
  $m \le \min\{m^*, \hat{m}\} + 1$, whereas `eventReg` controls $\mathcal{E}_{p_m}(\hat{g}_{m+1})$
  only for $m \le \min\{m^*, \hat{m}\}$.
- Appendix B.8 omits the learning-rate
  growth condition $\gamma_m \le 2\gamma_{m+1}$ ($m \ge 2$) inherited from epoch doubling while
  Section 4 permits arbitrary valid schedules $\tau_m$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2203_16668

section EarlyEpochCounterexamples

private lemma condMeanReward_dirac_two (rDet : Fin 2 → unitInterval)
    (hr0 : (rDet 0 : ℝ) = 1) (hr1 : (rDet 1 : ℝ) = 0) (a : Fin 2) :
    condMeanReward (Measure.dirac ((), rDet)) () a = if a = 0 then 1 else 0 := by
  have hfst : (Measure.dirac ((), rDet)).fst = Measure.dirac () := by
    rw [Measure.fst, Measure.map_dirac' measurable_fst]
  let F : Unit → (Fin 2 → unitInterval) → ℝ := fun _ r ↦ (r a : ℝ)
  have hF_meas : Measurable (fun z : Unit × (Fin 2 → unitInterval) ↦ F z.1 z.2) :=
    continuous_subtype_val.comp ((continuous_apply a).comp continuous_snd) |>.measurable
  have hF_int : Integrable (fun z : Unit × (Fin 2 → unitInterval) ↦ F z.1 z.2)
      (Measure.dirac ((), rDet)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg _)]
      exact unitInterval.le_one _)
  have hck := Measure.integral_condKernel hF_int
  have hlhs : ∫ x, ∫ r, F x r ∂((Measure.dirac ((), rDet)).condKernel x)
      ∂(Measure.dirac ((), rDet)).fst = condMeanReward (Measure.dirac ((), rDet)) () a := by
    rw [hfst, integral_dirac, condMeanReward_def]
  have hrhs : ∫ z, F z.1 z.2 ∂(Measure.dirac ((), rDet)) = if a = 0 then 1 else 0 := by
    rw [integral_dirac]
    fin_cases a <;> simp [F, hr0, hr1]
  linarith

/-- Counterexample demonstrating that `Lemma 5` (`lem:reg-est-accuracy`) does not hold at the
boundary epoch $m = \min(m^*, \hat{m}) + 1$: even when all standing hypotheses (`Assumption 1`,
`IsTreatmentEffectDecomp`, `IsUnitModel` for $\mathcal{G}$, dyadic `eventReg` for all
$m \le m^*$, and $\gamma_k \le 2\gamma_{k+1}$) hold on a 2-action bandit with $B = 1/4$ and
$m^* = 1$, at epoch $m = 2 = m^* + 1$ the LHS equals $1/2$ while the RHS equals $1/4$. -/
theorem erratum_lemma5_boundary_counterexample :
    let rDet : Fin 2 → unitInterval := fun a ↦ if a = 0 then 1 else 0
    let D : Measure (Unit × (Fin 2 → unitInterval)) := Measure.dirac ((), rDet)
    let 𝒢 : Set (Unit → Fin 2 → ℝ) := {0}
    let ξ : ℕ → ℝ → ℝ := fun n _ ↦ 1 / (4 * (n : ℝ) ^ 4)
    let oracle : ∀ n : ℕ, (Fin n → Unit × Fin 2 × unitInterval) → Unit → Fin 2 → ℝ :=
      fun _ _ _ _ ↦ 0
    let gHat : ℕ → Unit → Fin 2 → ℝ := fun _ _ _ ↦ 0
    let mStar := safeThresholdEpoch ξ (1 / 2) dyadicTau 1 (rLossMisspecification D 𝒢)
    let π : Unit → Fin 2 := fun _ ↦ 0
    let p₂ := hteigwKernel (gHat 2) (fun _ ↦ measurable_const)
      (igwLearningRate 2 ξ (1 / 2) dyadicTau 2) (igwLearningRate_nonneg 2 ξ (1 / 2) dyadicTau 2)
    ∃ (_ : IsProbabilityMeasure D),
      (𝒢 ⊆ {g | IsUnitModel g}) ∧
      (∀ ζ ∈ Set.Ioo (0 : ℝ) 1, AntitoneOn (fun n ↦ ξ n ζ) {n : ℕ | 1 ≤ n}) ∧
      (∀ (p : Kernel Unit (Fin 2)) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
        (∀ 𝒟 : Fin n → Unit × Fin 2 × unitInterval, oracle n 𝒟 ∈ 𝒢) ∧
        ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
          1 - ENNReal.ofReal ζ ≤
            (Measure.pi fun _ : Fin n ↦ inducedDataDist D p)
              {𝒟 | rLossExcessRiskCanonical D p (oracle n 𝒟) ≤
                ξ n ζ + 1 * rLossMisspecification D 𝒢}) ∧
      IsTreatmentEffectDecomp D (condMeanReward D) 0 ∧
      mStar = (1 : WithTop ℕ) ∧
      (∀ m : ℕ, 1 ≤ m → (m : WithTop ℕ) ≤ mStar →
        rLossExcessRiskCanonical D
          (hteigwKernel (gHat m) (fun _ ↦ measurable_const)
            (igwLearningRate 2 ξ (1 / 2) dyadicTau m)
            (igwLearningRate_nonneg 2 ξ (1 / 2) dyadicTau m))
          (gHat (m + 1)) ≤
          2 * ξ (dyadicTau m - dyadicTau (m - 1)) ((1 / 2 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 2))) ∧
      (2 : WithTop ℕ) ≤ mStar + 1 ∧
      |instTreatmentEffect D p₂ (gHat 3) π -
        instTreatmentEffect D p₂ (condMeanReward D) π| = 1 / 2 ∧
      (√(decisionalDivergence D p₂ π) * √(Fintype.card (Fin 2) : ℝ)) /
        (2 * igwLearningRate 2 ξ (1 / 2) dyadicTau 3) = 1 / 4 := by
  intro rDet D 𝒢 ξ oracle gHat mStar π p₂
  have hgHat_meas : ∀ (m : ℕ) (a : Fin 2), Measurable (fun x ↦ gHat m x a) :=
    fun _ _ ↦ measurable_const
  have hprob : IsProbabilityMeasure D := inferInstance
  have h𝒢_sub : 𝒢 ⊆ {g | IsUnitModel g} := by
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact (isUnitModel_iff _).mpr ⟨fun _ ↦ measurable_const, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hcm_eq : ∀ a : Fin 2, condMeanReward D () a = if a = 0 then 1 else 0 :=
    condMeanReward_dirac_two rDet (by simp [rDet]) (by simp [rDet])
  have hmarg : contextMarginal D = Measure.dirac () := by
    rw [contextMarginal_def, Measure.map_dirac' measurable_fst]
  have hcm_zero : ∀ (p : Kernel Unit (Fin 2)) [IsMarkovKernel p],
      rLossExcessRiskCanonical D p 0 = (p ()).real {0} * (1 - (p ()).real {0}) := by
    intro p _
    rw [rLossExcessRiskCanonical_eq_two_action D p 0 1 (by decide)
      (fun a ↦ by fin_cases a <;> simp) isBoundedMeasurableModel_zero, hmarg, integral_dirac]
    have hp : (p ()).real {0} + (p ()).real {1} = 1 := by
      have h := sum_measureReal_singleton p ()
      rwa [Fin.sum_univ_two] at h
    simp [hcm_eq 0, hcm_eq 1, show (p ()).real {1} = 1 - (p ()).real {0} by linarith]
  have hs_inf : ∀ (p : Kernel Unit (Fin 2)) [IsMarkovKernel p],
      sInf {c : ℝ | ∃ g ∈ 𝒢, c = rLossExcessRiskCanonical D p g} =
        (p ()).real {0} * (1 - (p ()).real {0}) := fun p _ ↦ by
    have hs : {c : ℝ | ∃ g ∈ 𝒢, c = rLossExcessRiskCanonical D p g} =
        {(p ()).real {0} * (1 - (p ()).real {0})} := by ext c; simp [𝒢, hcm_zero p]
    rw [hs, csInf_singleton]
  have hmisspec : rLossMisspecification D 𝒢 = 1 / 4 := by
    rw [rLossMisspecification_eq_sSup]
    refine le_antisymm (csSup_le
      ⟨0, ⟨Kernel.const Unit (Measure.dirac 0), inferInstance, by simp [hs_inf]⟩⟩ ?_) ?_
    · rintro b ⟨p, hp, rfl⟩; rw [hs_inf p]; nlinarith [sq_nonneg ((p ()).real {0} - 1 / 2)]
    · let pUnif : Kernel Unit (Fin 2) := Kernel.const Unit
        (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : Fin 2) +
          ENNReal.ofReal (1 / 2) • Measure.dirac 1)
      have hpUnif_mk : IsMarkovKernel pUnif := ⟨fun _ ↦ ⟨by
        simp [pUnif, ENNReal.ofReal_inv_of_pos, ENNReal.inv_two_add_inv_two]⟩⟩
      have hq : (pUnif ()).real {0} = 1 / 2 := by simp [pUnif, Measure.real]
      refine le_csSup ⟨1 / 4, ?_⟩ ⟨pUnif, hpUnif_mk, by rw [hs_inf pUnif, hq]; norm_num⟩
      rintro b ⟨p, hp, rfl⟩; rw [hs_inf p]; nlinarith [sq_nonneg ((p ()).real {0} - 1 / 2)]
  have hOracle :
      (∀ ζ ∈ Set.Ioo (0 : ℝ) 1, AntitoneOn (fun n ↦ ξ n ζ) {n : ℕ | 1 ≤ n}) ∧
      ∀ (p : Kernel Unit (Fin 2)) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
        (∀ 𝒟 : Fin n → Unit × Fin 2 × unitInterval, oracle n 𝒟 ∈ 𝒢) ∧
        ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
          1 - ENNReal.ofReal ζ ≤
            (Measure.pi fun _ : Fin n ↦ inducedDataDist D p)
              {𝒟 | rLossExcessRiskCanonical D p (oracle n 𝒟) ≤
                ξ n ζ + 1 * rLossMisspecification D 𝒢} := by
    refine ⟨fun _ _ a ha b _ hab ↦ ?_, fun p _ n _ ↦ ⟨fun _ ↦ Set.mem_singleton _, fun ζ _ ↦ ?_⟩⟩
    · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hab' 4) (by norm_num))
    · have heq : {𝒟 : Fin n → Unit × Fin 2 × unitInterval |
          rLossExcessRiskCanonical D p (oracle n 𝒟) ≤ ξ n ζ + 1 * rLossMisspecification D 𝒢} =
          Set.univ := by
        ext 𝒟; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hmisspec]
        change rLossExcessRiskCanonical D p 0 ≤ 1 / (4 * (n : ℝ) ^ 4) + 1 * (1 / 4)
        rw [hcm_zero p]
        have hξn : 0 ≤ 1 / (4 * (n : ℝ) ^ 4) := by positivity
        nlinarith [sq_nonneg ((p ()).real {0} - 1 / 2)]
      rw [heq, measure_univ]; exact tsub_le_self
  have hmStar : mStar = (1 : WithTop ℕ) := by
    dsimp only [mStar]; rw [safeThresholdEpoch_def, hmisspec]
    refine le_antisymm (sSup_le fun w hw ↦ ?_) (le_sSup fun n hn hnw ↦ ?_)
    · by_contra! hgt
      have h2w : (2 : WithTop ℕ) ≤ w := by
        cases w with
        | top => exact le_top
        | coe k => exact Nat.cast_le.mpr (Nat.cast_lt.mp hgt)
      have hle := hw 2 (by omega) h2w
      rw [dyadicTau_batch_size (by omega : 1 ≤ 2)] at hle
      dsimp only [ξ] at hle; norm_num at hle
    · have hn1 : n = 1 := by have : n ≤ 1 := Nat.cast_le.mp hnw; omega
      subst hn1; simp [ξ, dyadicTau_def]
  have hγ2 : igwLearningRate 2 ξ (1 / 2) dyadicTau 2 = 1 := by
    change igwLearningRate 2 ξ (1 / 2) dyadicTau (1 + 1) = 1
    rw [igwLearningRate_succ _ _ _ _ le_rfl, show dyadicTau 1 - dyadicTau 0 = 1 by decide]
    dsimp only [ξ]
    rw [show (1 : ℝ) / (4 * ((1 : ℕ) : ℝ) ^ 4) = 1 / 4 by norm_num,
      show ((2 : ℕ) : ℝ) / (1 / 4 : ℝ) = 8 by norm_num,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    norm_num
  have hγ3 : igwLearningRate 2 ξ (1 / 2) dyadicTau 3 = 4 := by
    change igwLearningRate 2 ξ (1 / 2) dyadicTau (2 + 1) = 4
    rw [igwLearningRate_succ _ _ _ _ (by omega : 1 ≤ 2),
      show dyadicTau 2 - dyadicTau 1 = 2 by decide]
    dsimp only [ξ]
    rw [show (1 : ℝ) / (4 * ((2 : ℕ) : ℝ) ^ 4) = 1 / 64 by norm_num,
      show ((2 : ℕ) : ℝ) / (1 / 64 : ℝ) = 128 by norm_num,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 8),
      show (1 / 8 : ℝ) * 128 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp2_val : ∀ a : Fin 2, (p₂ ()).real {a} = 1 / 2 := by
    intro a
    change (hteigwKernel (gHat 2) (hgHat_meas 2) (igwLearningRate 2 ξ (1 / 2) dyadicTau 2)
      (igwLearningRate_nonneg 2 ξ (1 / 2) dyadicTau 2) ()).real {a} = 1 / 2
    rw [hteigwKernel_real_singleton, hγ2]
    by_cases ha : a = greedyPolicy (gHat 2) ()
    · rw [ha, hteigwWeight_apply_greedy]; simp [gHat]; norm_num
    · rw [hteigwWeight_apply_ne _ _ _ ha]; simp [gHat]
  have hLHS : |instTreatmentEffect D p₂ (gHat 3) π -
      instTreatmentEffect D p₂ (condMeanReward D) π| = 1 / 2 := by
    rw [instTreatmentEffect_def, instTreatmentEffect_def, hmarg, integral_dirac, integral_dirac]
    have hc1 : centeredModel p₂ (gHat 3) () (π ()) = 0 := by simp [centeredModel_apply, gHat]
    have hc2 : centeredModel p₂ (condMeanReward D) () (π ()) = 1 / 2 := by
      dsimp only [π]
      rw [centeredModel_apply, Fin.sum_univ_two, hp2_val 0, hp2_val 1, hcm_eq 0, hcm_eq 1]
      norm_num
    rw [hc1, hc2]; norm_num
  have hV : decisionalDivergence D p₂ π = 2 := by
    rw [decisionalDivergence_def, hmarg, integral_dirac]; simp [π, hp2_val 0]
  have hRHS : (√(decisionalDivergence D p₂ π) * √(Fintype.card (Fin 2) : ℝ)) /
      (2 * igwLearningRate 2 ξ (1 / 2) dyadicTau 3) = 1 / 4 := by
    rw [hV, hγ3, Fintype.card_fin]
    norm_num [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hprob, h𝒢_sub, hOracle.1, hOracle.2, isTreatmentEffectDecomp_self_zero D, hmStar,
    ?_, ?_, hLHS, hRHS⟩
  · intro m hm1 hmle
    have hm_eq : m = 1 := by
      rw [hmStar] at hmle; have : m ≤ 1 := Nat.cast_le.mp hmle; omega
    subst hm_eq
    let p₁ := hteigwKernel (gHat 1) (hgHat_meas 1)
      (igwLearningRate 2 ξ (1 / 2) dyadicTau 1) (igwLearningRate_nonneg 2 ξ (1 / 2) dyadicTau 1)
    have hcm1 : rLossExcessRiskCanonical D p₁ (0 : Unit → Fin 2 → ℝ) ≤ 1 / 4 := by
      rw [hcm_zero p₁]; nlinarith [sq_nonneg ((p₁ ()).real {0} - 1 / 2)]
    exact hcm1.trans (by simp [ξ, dyadicTau_def])
  · rw [hmStar]; norm_num

private lemma inducedDataDist_dirac_singleton
    (rDet : Fin 2 → unitInterval) (p : Kernel Unit (Fin 2)) [IsMarkovKernel p]
    (a₀ : Fin 2) :
    inducedDataDist (Measure.dirac ((), rDet)) p {((), a₀, rDet a₀)} = (p ()) {a₀} := by
  let f : (Unit × (Fin 2 → unitInterval)) × Fin 2 → Unit × Fin 2 × unitInterval :=
    fun q ↦ (q.1.1, q.2, q.1.2 q.2)
  have hf_meas : Measurable f := by
    refine (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk ?_)
    intro s hs
    have hpre : (fun q : (Unit × (Fin 2 → unitInterval)) × Fin 2 ↦ q.1.2 q.2) ⁻¹' s =
        ⋃ a : Fin 2, ((fun q : (Unit × (Fin 2 → unitInterval)) × Fin 2 ↦ q.1.2 a) ⁻¹' s) ∩
          (Prod.snd ⁻¹' {a}) := by
      ext q; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun a ↦ MeasurableSet.inter
      (((measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)) hs)
      (measurable_snd (measurableSet_singleton a))
  have hs_meas : MeasurableSet ({((), a₀, rDet a₀)} : Set (Unit × Fin 2 × unitInterval)) :=
    measurableSet_singleton _
  rw [inducedDataDist_def]
  change ((Measure.dirac ((), rDet) ⊗ₘ (p.comap Prod.fst measurable_fst)).map f)
    {((), a₀, rDet a₀)} = (p ()) {a₀}
  rw [Measure.map_apply hf_meas hs_meas, Measure.compProd_apply (hf_meas hs_meas),
    MeasureTheory.lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left (hf_meas hs_meas)),
    Kernel.comap_apply]
  have hset : Prod.mk ((), rDet) ⁻¹' (f ⁻¹' {((), a₀, rDet a₀)}) = {a₀} := by
    ext a
    constructor <;> intro ha
    · exact (Prod.mk.inj (Prod.mk.inj ha).2).1
    · subst ha; rfl
  rw [hset]

private lemma pi_inducedDataDist_dirac_const_pos
    (rDet : Fin 2 → unitInterval) (p : Kernel Unit (Fin 2)) [IsMarkovKernel p]
    (a₀ : Fin 2) (hp_pos : 0 < (p ()).real {a₀}) (n : ℕ) :
    0 < (Measure.pi fun _ : Fin n ↦ inducedDataDist (Measure.dirac ((), rDet)) p)
      {fun _ ↦ ((), a₀, rDet a₀)} := by
  have hpi_eq : ({fun _ : Fin n ↦ ((), a₀, rDet a₀)} :
      Set (Fin n → Unit × Fin 2 × unitInterval)) = Set.univ.pi fun _ ↦ {((), a₀, rDet a₀)} := by
    ext 𝒟
    exact ⟨fun h i _ ↦ congrFun h i, fun h ↦ funext fun i ↦ h i (Set.mem_univ i)⟩
  rw [hpi_eq, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
    inducedDataDist_dirac_singleton rDet p a₀]
  have hp_e_pos : 0 < (p ()) {a₀} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (p ()) {a₀}), ENNReal.ofReal_pos,
      ← Measure.real_def]
    exact hp_pos
  exact ENNReal.pow_pos hp_e_pos n

private lemma pi_inducedDataDist_dirac_ne_one_eq
    (rDet : Fin 2 → unitInterval) (p : Kernel Unit (Fin 2)) [IsMarkovKernel p] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ inducedDataDist (Measure.dirac ((), rDet)) p)
      (Set.univ.pi fun _ ↦ {z : Unit × Fin 2 × unitInterval | z.2.1 ≠ 1}) =
      ENNReal.ofReal ((1 - (p ()).real {1}) ^ n) := by
  let D := Measure.dirac ((), rDet)
  let μ := inducedDataDist D p
  let q : ℝ := (p ()).real {1}
  let B₁ : Set (Unit × Fin 2 × unitInterval) := {z | z.2.1 ≠ 1}
  have hB₁_meas : MeasurableSet B₁ :=
    ((measurable_fst.comp measurable_snd) (measurableSet_singleton 1)).compl
  have hmarg : contextMarginal D = Measure.dirac () := by
    rw [contextMarginal_def, Measure.map_dirac' measurable_fst]
  have hp01 : (p ()).real {0} + q = 1 := by
    have h := sum_measureReal_singleton p ()
    rwa [Fin.sum_univ_two] at h
  have hμB₁ : μ B₁ = ENNReal.ofReal (1 - q) := by
    let φ : Unit → Fin 2 → ℝ := fun _ a ↦ if a ≠ 1 then 1 else 0
    have heq_ind : (fun z : Unit × Fin 2 × unitInterval ↦ φ z.1 z.2.1) =
        B₁.indicator 1 := funext fun z ↦ by simp [φ, B₁, Set.indicator_apply]
    have hint : Integrable (fun z : Unit × Fin 2 × unitInterval ↦ φ z.1 z.2.1) μ := by
      rw [heq_ind]
      exact (integrable_const (1 : ℝ)).indicator hB₁_meas
    have h1 := integral_inducedDataDist_fst_snd D p hint
    rw [heq_ind, integral_indicator_one hB₁_meas, hmarg, integral_dirac, Fin.sum_univ_two] at h1
    have hμr : (μ B₁).toReal = 1 - q := by
      rw [← Measure.real_def, h1]; simp [φ]; linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ B₁), hμr]
  rw [Measure.pi_pi (fun _ ↦ μ), Finset.prod_const, Finset.card_fin, hμB₁,
    ENNReal.ofReal_pow (by linarith [measureReal_nonneg (μ := p ()) (s := {0})])]

private lemma nine_tenths_lt_ofReal_one_sub_pow {n : ℕ} (hn : n = 10 ^ 6)
    {q : ℝ} (hq1 : q ≤ 1 / 11000000) :
    (9 / 10 : ℝ≥0∞) < ENNReal.ofReal ((1 - q) ^ n) := by
  have h1 := one_add_mul_le_pow (a := -q) (by linarith) n
  have hnr : (n : ℝ) = 1000000 := by subst hn; norm_num
  rw [hnr, ← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at h1
  have hlt : (9 / 10 : ℝ) < (1 - q) ^ n := by linarith
  have h910_eq : (9 / 10 : ℝ≥0∞) = ENNReal.ofReal (9 / 10) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h910_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt

/-- Counterexample demonstrating that `Lemma 6` (`lem:policy-reg-bound`) and `Lemma 7`
(`lem:QmRegTrue`) fail when the learning-rate growth condition $\gamma_m \le 2\gamma_{m+1}$
($m \ge 2$) is omitted: on a two-action realizable contextual bandit ($B = 0$, $m^* = \top$)
satisfying `Assumption 1` ($\xi(n, \zeta) = 4(1 + \max(0, \log(1/\zeta)))/n$), strictly
increasing epoch schedule $\tau$ ($\tau_0 = 0, \tau_1 = 10^{16}, \tau_2 = 10^{16} + 10^6,
\tau_m = 10^{16} + 10^6 + (m - 2)$ for $m \ge 2$), in-support epoch datasets $S_1, S_2$
generating $\hat{g}_2, \hat{g}_3$ via `oracle` (with $\hat{g}_3 = g_{\mathrm{bad}}$ occurring
with probability $> 9/10$ under $D(p_2)^{\tau_2 - \tau_1}$), and `eventReg` holding for all
$m \ge 1$, $\gamma_2 > 2\gamma_3$ causes both inequalities of `Lemma 6` and `Lemma 7` to fail at
$m = 3$. -/
theorem erratum_lemma6_gamma_ratio_counterexample :
    let rDet : Fin 2 → unitInterval := fun a ↦ if a = 0 then 1 else 0
    let D : Measure (Unit × (Fin 2 → unitInterval)) := Measure.dirac ((), rDet)
    let 𝒢 : Set (Unit → Fin 2 → ℝ) := {g | IsUnitModel g}
    let ξ : ℕ → ℝ → ℝ := fun n ζ ↦ 4 * (1 + max 0 (Real.log (1 / ζ))) / (n : ℝ)
    let τ : ℕ → ℕ := fun m ↦
      match m with | 0 => 0 | 1 => 10 ^ 16 | k + 2 => 10 ^ 16 + 10 ^ 6 + k
    let gBad : Unit → Fin 2 → ℝ := fun _ a ↦ if a = 1 then 1 else 0
    let oracle : ∀ n : ℕ, (Fin n → Unit × Fin 2 × unitInterval) → Unit → Fin 2 → ℝ :=
      fun n S ↦ if ∃ i : Fin n, (S i).2.1 = 1 then condMeanReward D else gBad
    let gHat : ℕ → Unit → Fin 2 → ℝ := fun m ↦
      match m with | 0 | 1 => 0 | 2 => condMeanReward D | 3 => gBad | _ => condMeanReward D
    let S₁ : Fin (τ 1 - τ 0) → Unit × Fin 2 × unitInterval := fun _ ↦ ((), 1, 0)
    let S₂ : Fin (τ 2 - τ 1) → Unit × Fin 2 × unitInterval := fun _ ↦ ((), 0, 1)
    let mStar := safeThresholdEpoch ξ (1 / 2) τ 1 (rLossMisspecification D 𝒢)
    let γ₃ := igwLearningRate 2 ξ (1 / 2) τ 3
    let p₃ := hteigwKernel (gHat 3) (fun _ ↦ measurable_const) γ₃
      (igwLearningRate_nonneg 2 ξ (1 / 2) τ 3)
    let π₀ : Unit → Fin 2 := fun _ ↦ 0
    let π₁ : Unit → Fin 2 := fun _ ↦ 1
    ∃ (_ : IsProbabilityMeasure D) (hgHat : ∀ m, IsBoundedMeasurableModel (gHat m)),
      𝒢 ⊆ {g | IsUnitModel g} ∧
      τ 0 = 0 ∧ StrictMono τ ∧
      rLossMisspecification D 𝒢 = 0 ∧
      mStar = ⊤ ∧
      (∀ ζ ∈ Set.Ioo (0 : ℝ) 1, AntitoneOn (fun n ↦ ξ n ζ) {n : ℕ | 1 ≤ n}) ∧
      (∀ (p : Kernel Unit (Fin 2)) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
        (∀ 𝒟 : Fin n → Unit × Fin 2 × unitInterval, oracle n 𝒟 ∈ 𝒢) ∧
        ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
          1 - ENNReal.ofReal ζ ≤
            (Measure.pi fun _ : Fin n ↦ inducedDataDist D p)
              {𝒟 | rLossExcessRiskCanonical D p (oracle n 𝒟) ≤
                ξ n ζ + 1 * rLossMisspecification D 𝒢}) ∧
      IsTreatmentEffectDecomp D (condMeanReward D) 0 ∧
      gHat 1 = 0 ∧
      gHat 2 = oracle (τ 1 - τ 0) S₁ ∧
      gHat 3 = oracle (τ 2 - τ 1) S₂ ∧
      (∀ m, 4 ≤ m → gHat m = condMeanReward D) ∧
      (∀ m, 1 ≤ m → 0 < ξ (τ m - τ (m - 1)) ((1 / 2 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 2))) ∧
      (∀ m : ℕ, 1 ≤ m →
        rLossExcessRiskCanonical D
          (hteigwKernel (gHat m) (hgHat m).measurable
            (igwLearningRate 2 ξ (1 / 2) τ m)
            (igwLearningRate_nonneg 2 ξ (1 / 2) τ m))
          (gHat (m + 1)) ≤
          2 * ξ (τ m - τ (m - 1)) ((1 / 2 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 2))) ∧
      2 * γ₃ < igwLearningRate 2 ξ (1 / 2) τ 2 ∧
      2 * instRegret D (gHat 3) π₁ + 5.15 * 2 / γ₃ < trueInstRegret D π₁ ∧
      2 * trueInstRegret D π₀ + 5.15 * 2 / γ₃ < instRegret D (gHat 3) π₀ ∧
      (2 + 5.15) * 2 / γ₃ <
        ∑ π : Unit → Fin 2, policyProductProb p₃ π * trueInstRegret D π ∧
      0 < (Measure.pi fun _ : Fin (τ 1 - τ 0) ↦
        inducedDataDist D (hteigwKernel (gHat 1) (hgHat 1).measurable
          (igwLearningRate 2 ξ (1 / 2) τ 1) (igwLearningRate_nonneg 2 ξ (1 / 2) τ 1))) {S₁} ∧
      0 < (Measure.pi fun _ : Fin (τ 2 - τ 1) ↦
        inducedDataDist D (hteigwKernel (gHat 2) (hgHat 2).measurable
          (igwLearningRate 2 ξ (1 / 2) τ 2) (igwLearningRate_nonneg 2 ξ (1 / 2) τ 2))) {S₂} ∧
      (9 / 10 : ℝ≥0∞) < (Measure.pi fun _ : Fin (τ 2 - τ 1) ↦
        inducedDataDist D (hteigwKernel (gHat 2) (hgHat 2).measurable
          (igwLearningRate 2 ξ (1 / 2) τ 2) (igwLearningRate_nonneg 2 ξ (1 / 2) τ 2)))
          {𝒟 | oracle (τ 2 - τ 1) 𝒟 = gBad} := by
  intro rDet D 𝒢 ξ τ gBad oracle gHat S₁ S₂ mStar γ₃ p₃ π₀ π₁
  have hprob : IsProbabilityMeasure D := inferInstance
  have hcm_eq : ∀ a : Fin 2, condMeanReward D () a = if a = 0 then 1 else 0 :=
    condMeanReward_dirac_two rDet (by simp [rDet]) (by simp [rDet])
  have hmarg : contextMarginal D = Measure.dirac () := by
    rw [contextMarginal_def, Measure.map_dirac' measurable_fst]
  have h01 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have hgBad_unit : IsUnitModel gBad :=
    (isUnitModel_iff _).mpr ⟨fun _ ↦ measurable_const, fun _ a ↦ by fin_cases a <;> simp [gBad]⟩
  have hgBad_bm : IsBoundedMeasurableModel gBad := hgBad_unit.isBoundedMeasurableModel
  have hgHat : ∀ m, IsBoundedMeasurableModel (gHat m) := fun m ↦ by
    match m with
    | 0 | 1 => exact isBoundedMeasurableModel_zero
    | 2 | _ + 4 => exact isBoundedMeasurableModel_condMeanReward D
    | 3 => exact hgBad_bm
  have hτ_batch : ∀ m, 1 ≤ m →
      τ m - τ (m - 1) = match m with | 1 => 10 ^ 16 | 2 => 10 ^ 6 | _ => 1 := fun m hm ↦ by
    rcases m with _ | _ | _ | k <;> simp [τ] <;> omega
  have hτ_strict : StrictMono τ := strictMono_nat_of_lt_succ fun m ↦ by
    rcases m with _ | _ | k <;> simp [τ]
  have hmisspec : rLossMisspecification D 𝒢 = 0 := by
    have : Nonempty {p : Kernel Unit (Fin 2) // IsMarkovKernel p} :=
      ⟨⟨Kernel.const Unit (Measure.dirac 0), inferInstance⟩⟩
    have : Nonempty 𝒢 := ⟨⟨condMeanReward D, isUnitModel_condMeanReward D⟩⟩
    have hinf : ∀ p : {p : Kernel Unit (Fin 2) // IsMarkovKernel p},
        (⨅ g : 𝒢, rLossExcessRiskCanonical D p.1 g.1) = 0 := fun p ↦ by
      have := p.2
      have hbdd : BddBelow (Set.range fun g : 𝒢 ↦ rLossExcessRiskCanonical D p.1 g.1) :=
        ⟨0, by rintro _ ⟨g, rfl⟩; exact rLossExcessRiskCanonical_nonneg D p.1 g.1⟩
      exact le_antisymm
        ((ciInf_le hbdd ⟨condMeanReward D, isUnitModel_condMeanReward D⟩).trans
          (rLossExcessRiskCanonical_self D p.1).le)
        (le_ciInf fun g ↦ rLossExcessRiskCanonical_nonneg D p.1 g.1)
    rw [rLossMisspecification_def]; simp [hinf]
  have hmStar : mStar = ⊤ := by
    dsimp only [mStar]; rw [hmisspec]
    exact safeThresholdEpoch_zero_eq_top fun n _ ↦ by dsimp only [ξ]; positivity
  have hcm_gBad : ∀ (p : Kernel Unit (Fin 2)) [IsMarkovKernel p],
      rLossExcessRiskCanonical D p gBad = 4 * (p ()).real {0} * (p ()).real {1} := fun p _ ↦ by
    rw [rLossExcessRiskCanonical_eq_two_action D p 0 1 (by decide) h01 hgBad_bm,
      hmarg, integral_dirac]
    simp only [gBad, hcm_eq 0, hcm_eq 1]; norm_num; ring
  have hOracle :
      (∀ ζ ∈ Set.Ioo (0 : ℝ) 1, AntitoneOn (fun n ↦ ξ n ζ) {n : ℕ | 1 ≤ n}) ∧
      ∀ (p : Kernel Unit (Fin 2)) [IsMarkovKernel p] (n : ℕ), 1 ≤ n →
        (∀ 𝒟 : Fin n → Unit × Fin 2 × unitInterval, oracle n 𝒟 ∈ 𝒢) ∧
        ∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
          1 - ENNReal.ofReal ζ ≤
            (Measure.pi fun _ : Fin n ↦ inducedDataDist D p)
              {𝒟 | rLossExcessRiskCanonical D p (oracle n 𝒟) ≤
                ξ n ζ + 1 * rLossMisspecification D 𝒢} := by
    refine ⟨fun ζ _ a ha b _ hab ↦ div_le_div_of_nonneg_left
      (by positivity) (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab),
      fun p _ n hn ↦ ⟨fun 𝒟 ↦ ?_, fun ζ hζ ↦ ?_⟩⟩
    · dsimp only [oracle]
      split_ifs <;> [exact isUnitModel_condMeanReward D; exact hgBad_unit]
    · rw [hmisspec, mul_zero, add_zero]
      let q : ℝ := (p ()).real {1}
      have hp01 : (p ()).real {0} + q = 1 := by
        have h := sum_measureReal_singleton p ()
        rwa [Fin.sum_univ_two] at h
      have hexcess_gBad : rLossExcessRiskCanonical D p gBad ≤ 4 * q := by
        rw [hcm_gBad p]
        nlinarith [measureReal_nonneg (μ := p ()) (s := {0}),
          measureReal_nonneg (μ := p ()) (s := {1})]
      by_cases hcase : 4 * q ≤ ξ n ζ
      · have huniv : {𝒟 : Fin n → Unit × Fin 2 × unitInterval |
            rLossExcessRiskCanonical D p (oracle n 𝒟) ≤ ξ n ζ} = Set.univ := by
          ext 𝒟; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, oracle]
          split_ifs
          · rw [rLossExcessRiskCanonical_self]; dsimp only [ξ]; positivity
          · exact hexcess_gBad.trans hcase
        rw [huniv, measure_univ]; exact tsub_le_self
      · push Not at hcase
        let B₁ : Set (Unit × Fin 2 × unitInterval) := {z | z.2.1 ≠ 1}
        have hB₁_meas : MeasurableSet B₁ :=
          ((measurable_fst.comp measurable_snd) (measurableSet_singleton 1)).compl
        let badPi : Set (Fin n → Unit × Fin 2 × unitInterval) := Set.univ.pi fun _ ↦ B₁
        have hbadPi_meas : MeasurableSet badPi := MeasurableSet.univ_pi fun _ ↦ hB₁_meas
        have hsub : badPiᶜ ⊆ {𝒟 : Fin n → Unit × Fin 2 × unitInterval |
            rLossExcessRiskCanonical D p (oracle n 𝒟) ≤ ξ n ζ} := by
          intro 𝒟 h𝒟
          simp only [badPi, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, B₁,
            Set.mem_ofPred_eq, not_forall, not_not] at h𝒟
          simp only [Set.mem_ofPred_eq, oracle, h𝒟, ↓reduceIte, rLossExcessRiskCanonical_self]
          dsimp only [ξ]; positivity
        have hbad_eq : (Measure.pi fun _ : Fin n ↦ inducedDataDist D p) badPi =
            ENNReal.ofReal ((1 - q) ^ n) :=
          pi_inducedDataDist_dirac_ne_one_eq rDet p n
        have hpow_le_ζ : (1 - q) ^ n ≤ ζ := by
          have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
          have h2 : (1 - q) ^ n ≤ Real.exp ((n : ℝ) * (-q)) := by
            rw [Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by linarith [measureReal_nonneg (μ := p ()) (s := {0})]) h1 n
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hnq : Real.log (1 / ζ) ≤ (n : ℝ) * q := by
            dsimp only [ξ] at hcase
            rw [mul_div_assoc, mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4)] at hcase
            have hlt := (div_lt_iff₀ hn_pos).mp hcase
            linarith [le_max_right (0 : ℝ) (Real.log (1 / ζ))]
          have hexp : Real.exp ((n : ℝ) * (-q)) ≤ ζ := by
            calc Real.exp ((n : ℝ) * (-q)) ≤ Real.exp (Real.log ζ) :=
                  Real.exp_le_exp.mpr (by rw [one_div, Real.log_inv] at hnq; linarith)
              _ = ζ := Real.exp_log hζ.1
          exact h2.trans hexp
        have hbad_le : (Measure.pi fun _ : Fin n ↦ inducedDataDist D p) badPi ≤ ENNReal.ofReal ζ :=
          hbad_eq ▸ ENNReal.ofReal_le_ofReal hpow_le_ζ
        have hcompl_ge :
            1 - ENNReal.ofReal ζ ≤
              (Measure.pi fun _ : Fin n ↦ inducedDataDist D p) badPiᶜ := by
          rw [measure_compl hbadPi_meas (measure_ne_top _ _), measure_univ]
          exact tsub_le_tsub_left hbad_le 1
        exact hcompl_ge.trans (measure_mono hsub)
  have hgHat2 : gHat 2 = oracle (τ 1 - τ 0) S₁ := by
    have hS₁ : ∃ i : Fin (τ 1 - τ 0), (S₁ i).2.1 = 1 := ⟨⟨0, by decide⟩, rfl⟩
    simp [oracle, hS₁, gHat]
  have hgHat3 : gHat 3 = oracle (τ 2 - τ 1) S₂ := by
    have hS₂ : ¬ ∃ i : Fin (τ 2 - τ 1), (S₂ i).2.1 = 1 := fun ⟨i, hi⟩ ↦ by simp [S₂] at hi
    simp [oracle, hS₂, gHat]
  have hgHat4 : ∀ m, 4 ≤ m → gHat m = condMeanReward D := fun m hm ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩; rfl
  have hξ_pos : ∀ m, 1 ≤ m →
      0 < ξ (τ m - τ (m - 1)) ((1 / 2 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) := fun m hm ↦ by
    dsimp only [ξ]
    have hlen : 0 < τ m - τ (m - 1) := by rw [hτ_batch m hm]; split <;> positivity
    have hnum : 0 ≤ max 0 (Real.log (1 / ((1 / 2 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)))) :=
      le_max_left _ _
    exact div_pos (by linarith) (Nat.cast_pos.mpr hlen)
  have hlog_le : ∀ {x : ℝ}, 1 ≤ x → 1 + max 0 (Real.log x) ≤ x := fun {x} hx ↦ by
    rw [max_eq_right (Real.log_nonneg hx)]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
  let γ₂ := igwLearningRate 2 ξ (1 / 2) τ 2
  have hγ2_eq : γ₂ = √((10 : ℝ) ^ 16 / (16 * (1 + max 0 (Real.log 16)))) := by
    dsimp only [γ₂]; change igwLearningRate 2 ξ (1 / 2) τ (1 + 1) = _
    rw [igwLearningRate_succ 2 ξ (1 / 2) τ le_rfl, show τ 1 - τ (1 - 1) = 10 ^ 16 from rfl]
    dsimp only [ξ]
    rw [show (1 : ℝ) / ((1 / 2 : ℝ) / (2 * ((1 + 1 : ℕ) : ℝ) ^ 2)) = 16 by norm_num,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    congr 1
    have hL₂ : 0 < 1 + max 0 (Real.log 16) := by linarith [le_max_left (0 : ℝ) (Real.log 16)]
    field_simp; push_cast; ring
  have hγ2_11M : (11000000 : ℝ) ≤ γ₂ := by
    rw [hγ2_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11000000)]
    refine Real.sqrt_le_sqrt ?_
    have hlog16 : Real.log 16 ≤ 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hL₂_pos : 0 < 1 + max 0 (Real.log 16) := by
      linarith [le_max_left (0 : ℝ) (Real.log 16)]
    have hL₂_le : 1 + max 0 (Real.log 16) ≤ 5 := by
      have hmax : max 0 (Real.log 16) ≤ 4 := max_le (by norm_num) hlog16
      linarith
    refine (by norm_num : (11000000 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 16 / (16 * 5)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hL₂_le (by norm_num))
  have hγ2_ge : (6250000 : ℝ) ≤ γ₂ := by linarith
  have hτ2 : τ 2 - τ (2 - 1) = 10 ^ 6 := by decide
  have hγ3_eq : γ₃ = √((10 : ℝ) ^ 6 / (16 * (1 + max 0 (Real.log 36)))) := by
    dsimp only [γ₃]; change igwLearningRate 2 ξ (1 / 2) τ (2 + 1) = _
    rw [igwLearningRate_succ 2 ξ (1 / 2) τ (by omega : 1 ≤ 2), hτ2]
    dsimp only [ξ]
    rw [show (1 : ℝ) / ((1 / 2 : ℝ) / (2 * ((2 + 1 : ℕ) : ℝ) ^ 2)) = 36 by norm_num,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    apply congrArg Real.sqrt
    have hL₃ : 0 < 1 + max 0 (Real.log 36) := by linarith [le_max_left (0 : ℝ) (Real.log 36)]
    push_cast; field_simp; ring
  have hγ3_ge : (41 : ℝ) ≤ γ₃ := by
    rw [hγ3_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 41)]
    refine Real.sqrt_le_sqrt ?_
    have hL₃ : 0 < 1 + max 0 (Real.log 36) := by linarith [le_max_left (0 : ℝ) (Real.log 36)]
    refine (by norm_num : (41 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 6 / (16 * 36)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (hlog_le (by norm_num)) (by norm_num))
  have hγ3_le : γ₃ ≤ 250 := by
    rw [hγ3_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 250)]
    refine Real.sqrt_le_sqrt ?_
    have hL₃ : 1 ≤ 1 + max 0 (Real.log 36) := by linarith [le_max_left (0 : ℝ) (Real.log 36)]
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (mul_le_mul_of_nonneg_left hL₃ (by norm_num))).trans (by norm_num)
  let p₂ := hteigwKernel (gHat 2) (hgHat 2).measurable γ₂
    (igwLearningRate_nonneg 2 ξ (1 / 2) τ 2)
  have hp2_mk : IsMarkovKernel p₂ :=
    isMarkovKernel_hteigwKernel (gHat 2) (hgHat 2).measurable γ₂
      (igwLearningRate_nonneg 2 ξ (1 / 2) τ 2)
  have hgr2 : greedyPolicy (gHat 2) () = 0 := by
    rcases h01 (greedyPolicy (gHat 2) ()) with h0 | h1
    · exact h0
    · have hle := le_greedyPolicy (gHat 2) () 0
      change condMeanReward D () 0 ≤ condMeanReward D () (greedyPolicy (gHat 2) ()) at hle
      rw [h1, hcm_eq 0, hcm_eq 1] at hle; norm_num at hle
  have hp2_1 : (p₂ ()).real {1} = 1 / (2 + γ₂) := by
    dsimp only [p₂]
    rw [hteigwKernel_real_singleton, hteigwWeight_apply_ne _ _ _ (by rw [hgr2]; decide),
      Fintype.card_fin, Nat.cast_ofNat, hgr2]
    change 1 / (2 + γ₂ * (condMeanReward D () 0 - condMeanReward D () 1)) = _
    simp [hcm_eq 0, hcm_eq 1]
  have hReg : ∀ m : ℕ, 1 ≤ m →
      rLossExcessRiskCanonical D
        (hteigwKernel (gHat m) (hgHat m).measurable
          (igwLearningRate 2 ξ (1 / 2) τ m) (igwLearningRate_nonneg 2 ξ (1 / 2) τ m))
        (gHat (m + 1)) ≤
        2 * ξ (τ m - τ (m - 1)) ((1 / 2 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
    intro m hm
    rcases Nat.lt_trichotomy m 2 with hm2 | rfl | hm2
    · have hm1 : m = 1 := by omega
      subst hm1; rw [show gHat (1 + 1) = condMeanReward D from rfl, rLossExcessRiskCanonical_self]
      linarith [hξ_pos 1 le_rfl]
    · have hp2_0_le : (p₂ ()).real {0} ≤ 1 := by
        have h := sum_measureReal_singleton (hteigwKernel (gHat 2) (hgHat 2).measurable γ₂
          (igwLearningRate_nonneg 2 ξ (1 / 2) τ 2)) ()
        rw [Fin.sum_univ_two] at h
        change (p₂ ()).real {0} + (p₂ ()).real {1} = 1 at h
        linarith [measureReal_nonneg (μ := p₂ ()) (s := {1})]
      have hrisk : rLossExcessRiskCanonical D p₂ (gHat (2 + 1)) ≤ 4 / (2 + γ₂) := by
        change rLossExcessRiskCanonical D p₂ gBad ≤ _
        rw [@hcm_gBad p₂ hp2_mk, hp2_1, mul_one_div]
        exact div_le_div_of_nonneg_right
          (by have hp0 := measureReal_nonneg (μ := p₂ ()) (s := {0}); linarith only [hp0, hp2_0_le])
          (by linarith)
      have h4_le : 4 / (2 + γ₂) ≤ 8 / (10 : ℝ) ^ 6 := by
        have h1 : 4 / (2 + γ₂) ≤ (4 : ℝ) / 6250000 :=
          div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 6250000)
            (by linarith)
        exact h1.trans (by norm_num)
      have hξ2 : 8 / (10 : ℝ) ^ 6 ≤
          2 * ξ (τ 2 - τ (2 - 1)) ((1 / 2 : ℝ) / (2 * ((2 + 1 : ℕ) : ℝ) ^ 2)) := by
        rw [hτ2]; dsimp only [ξ]
        have h1 : (1 : ℝ) ≤
            1 + max 0 (Real.log (1 / ((1 / 2 : ℝ) / (2 * ((2 + 1 : ℕ) : ℝ) ^ 2)))) := by
          linarith [le_max_left (0 : ℝ)
            (Real.log (1 / ((1 / 2 : ℝ) / (2 * ((2 + 1 : ℕ) : ℝ) ^ 2))))]
        calc 8 / (10 : ℝ) ^ 6 = 2 * (4 * 1 / ((10 ^ 6 : ℕ) : ℝ)) := by push_cast; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)) (by norm_num)
      exact hrisk.trans (h4_le.trans hξ2)
    · rw [hgHat4 (m + 1) (by omega), rLossExcessRiskCanonical_self]; linarith [hξ_pos m hm]
  have hopt : optimalPolicy D () = 0 := by
    rcases h01 (optimalPolicy D ()) with h0 | h1
    · exact h0
    · have hle := le_condMeanReward_optimalPolicy D () 0
      rw [h1, hcm_eq 0, hcm_eq 1] at hle; norm_num at hle
  have hgr3 : greedyPolicy (gHat 3) () = 1 := by
    rcases h01 (greedyPolicy (gHat 3) ()) with h0 | h1
    · have hle := le_greedyPolicy (gHat 3) () 1
      rw [h0] at hle; simp [gHat, gBad] at hle; linarith
    · exact h1
  have hRtrue0 : trueInstRegret D π₀ = 0 := by
    rw [trueInstRegret_eq_integral D measurable_const, hmarg, integral_dirac, hopt]; simp
  have hRtrue1 : trueInstRegret D π₁ = 1 := by
    rw [trueInstRegret_eq_integral D measurable_const, hmarg, integral_dirac, hopt,
      hcm_eq 0, hcm_eq 1]
    simp
  have hRest0 : instRegret D (gHat 3) π₀ = 1 := by
    rw [instRegret_def, hmarg, integral_dirac, hgr3]; simp [π₀, gHat, gBad]
  have hRest1 : instRegret D (gHat 3) π₁ = 0 := by
    rw [instRegret_def, hmarg, integral_dirac, hgr3]; simp [π₁]
  have hfail_ratio : 2 * γ₃ < igwLearningRate 2 ξ (1 / 2) τ 2 := by
    change 2 * γ₃ < γ₂; linarith
  have hfail6_1 : 2 * instRegret D (gHat 3) π₁ + 5.15 * 2 / γ₃ < trueInstRegret D π₁ := by
    rw [hRest1, hRtrue1, mul_zero, zero_add]
    have hle := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.15 * 2) (by norm_num) hγ3_ge
    linarith
  have hfail6_2 : 2 * trueInstRegret D π₀ + 5.15 * 2 / γ₃ < instRegret D (gHat 3) π₀ := by
    rw [hRtrue0, hRest0, mul_zero, zero_add]
    have hle := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.15 * 2) (by norm_num) hγ3_ge
    linarith
  have hfail7 : (2 + 5.15) * 2 / γ₃ <
      ∑ π : Unit → Fin 2, policyProductProb p₃ π * trueInstRegret D π := by
    rw [← condExpectedRegret_eq_sum_policyProductProb D p₃, hmarg, integral_dirac,
      Fin.sum_univ_two, hopt, hcm_eq 0, hcm_eq 1,
      show (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) = 1 from rfl,
      show (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0 from rfl]
    simp only [sub_self, mul_zero, zero_add]
    have hp3_1 : (p₃ ()).real {1} = 1 - 1 / (2 + γ₃) := by
      have hsum := sum_hteigwWeight_eq_one (gHat 3) γ₃ ()
      rw [Fin.sum_univ_two, hteigwWeight_apply_ne _ _ _ (by rw [hgr3]; decide),
        hgr3, Fintype.card_fin, Nat.cast_ofNat] at hsum
      have hg3_1 : gHat 3 () 1 = 1 := rfl
      have hg3_0 : gHat 3 () 0 = 0 := rfl
      rw [hg3_1, hg3_0, sub_zero, mul_one] at hsum
      dsimp only [p₃]
      rw [hteigwKernel_real_singleton]
      linarith
    rw [hp3_1]
    have hinv : 1 / (2 + γ₃) ≤ 1 / (43 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hrhs := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (2 + 5.15) * 2)
      (by norm_num) hγ3_ge
    linarith
  let p₁ := hteigwKernel (gHat 1) (hgHat 1).measurable
    (igwLearningRate 2 ξ (1 / 2) τ 1) (igwLearningRate_nonneg 2 ξ (1 / 2) τ 1)
  have hp1_mk : IsMarkovKernel p₁ :=
    isMarkovKernel_hteigwKernel (gHat 1) (hgHat 1).measurable
      (igwLearningRate 2 ξ (1 / 2) τ 1) (igwLearningRate_nonneg 2 ξ (1 / 2) τ 1)
  have hS1_pos : 0 < (Measure.pi fun _ : Fin (τ 1 - τ 0) ↦ inducedDataDist D p₁) {S₁} := by
    have hr1 : (0 : unitInterval) = rDet 1 := by simp [rDet]
    have hS1_eq : S₁ = fun _ ↦ ((), 1, rDet 1) :=
      funext fun _ ↦ congrArg (fun r ↦ ((), (1 : Fin 2), r)) hr1
    rw [hS1_eq]
    refine @pi_inducedDataDist_dirac_const_pos rDet p₁ hp1_mk 1 ?_ (τ 1 - τ 0)
    dsimp only [p₁]
    rw [hteigwKernel_real_singleton]
    exact hteigwWeight_pos _ (igwLearningRate_nonneg _ _ _ _ _) _ _
  have hS2_pos : 0 < (Measure.pi fun _ : Fin (τ 2 - τ 1) ↦ inducedDataDist D p₂) {S₂} := by
    have hr0 : (1 : unitInterval) = rDet 0 := by simp [rDet]
    have hS2_eq : S₂ = fun _ ↦ ((), 0, rDet 0) :=
      funext fun _ ↦ congrArg (fun r ↦ ((), (0 : Fin 2), r)) hr0
    rw [hS2_eq]
    refine @pi_inducedDataDist_dirac_const_pos rDet p₂ hp2_mk 0 ?_ (τ 2 - τ 1)
    dsimp only [p₂]
    rw [hteigwKernel_real_singleton]
    exact hteigwWeight_pos _ (igwLearningRate_nonneg _ _ _ _ _) _ _
  have hprob_gBad : (9 / 10 : ℝ≥0∞) <
      (Measure.pi fun _ : Fin (τ 2 - τ 1) ↦ inducedDataDist D p₂)
        {𝒟 | oracle (τ 2 - τ 1) 𝒟 = gBad} := by
    have hevent_eq : {𝒟 : Fin (τ 2 - τ 1) → Unit × Fin 2 × unitInterval |
        oracle (τ 2 - τ 1) 𝒟 = gBad} =
        Set.univ.pi fun _ ↦ {z : Unit × Fin 2 × unitInterval | z.2.1 ≠ 1} := by
      ext 𝒟
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, oracle]
      split_ifs with hex
      · constructor
        · intro heq
          have h0 := congrFun (congrFun heq ()) 0
          rw [hcm_eq 0] at h0
          simp [gBad] at h0
        · intro hall
          obtain ⟨i, hi⟩ := hex
          exact absurd hi (hall i)
      · exact iff_of_true rfl fun i hi ↦ hex ⟨i, hi⟩
    have hq2_le : (p₂ ()).real {1} ≤ 1 / 11000000 := by
      rw [hp2_1]
      exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) < 11000000) (by linarith)
    rw [hevent_eq]
    change (9 / 10 : ℝ≥0∞) < (Measure.pi fun _ : Fin (τ 2 - τ 1) ↦ inducedDataDist D p₂)
      (Set.univ.pi fun _ ↦ {z : Unit × Fin 2 × unitInterval | z.2.1 ≠ 1})
    rw [@pi_inducedDataDist_dirac_ne_one_eq rDet p₂ hp2_mk (τ 2 - τ 1)]
    exact nine_tenths_lt_ofReal_one_sub_pow hτ2 hq2_le
  exact ⟨hprob, hgHat, Set.Subset.rfl, rfl, hτ_strict, hmisspec, hmStar, hOracle.1, hOracle.2,
    isTreatmentEffectDecomp_self_zero D, rfl, hgHat2, hgHat3, hgHat4, hξ_pos, hReg,
    hfail_ratio, hfail6_1, hfail6_2, hfail7, hS1_pos, hS2_pos, hprob_gBad⟩

end EarlyEpochCounterexamples

end Papers.arxiv_2203_16668
