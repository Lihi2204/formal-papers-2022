module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v3),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.IntegralIdentities

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Relations

/-!
# Shared Channel-Law Coupling, Tonelli Integration, and Active-Subset Helpers

This module provides the shared probabilistic infrastructure used across all six transmitter
selection schemes (`MIN-ES`, `TTS`, `OTS` under `BKU` and `BKA`) in Section III of
`arXiv:2212.13931v3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_13931

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators

/-! ### Exponential-Mixture SNR Ratio Integration Helpers -/

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (M : Finset ι) {f : ι → α → ℝ} (hf : ∀ m ∈ M, Integrable (f m) μ) :
    (∫ x, ∑ m ∈ M, f m x ∂μ) = ∑ m ∈ M, ∫ x, f m x ∂μ := by
  classical
  induction M using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hint_s : Integrable (fun x ↦ ∑ m ∈ s, f m x) μ := by
      have hfs : ∀ m ∈ s, Integrable (f m) μ := fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
      clear ih ha hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        simp only [Finset.sum_insert hb]
        exact (hfs b (Finset.mem_insert_self b t)).add
          (iht fun m hm ↦ hfs m (Finset.mem_insert_of_mem hm))
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hint_s,
      ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)]

/-- Monotone-limit integral of `(if t < x then α * exp (-α * t) else 0)` over `(0, ∞)`. -/
lemma integral_Ioi_mul_exp_neg_sub {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), (if t < x then α * Real.exp (-(α * t)) else 0) =
      1 - Real.exp (-(α * x)) := by
  have hint0 : IntegrableOn (fun t : ℝ ↦ α * Real.exp (-(α * t))) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul α)
      (fun t _ ↦ by rw [neg_mul]) measurableSet_Ioi
  have h1 : Set.indicator (Ioi (0 : ℝ)) (fun t : ℝ ↦ if t < x then α * Real.exp (-(α * t)) else 0) =
      Set.indicator (Ioo 0 x) (fun t : ℝ ↦ α * Real.exp (-(α * t))) := by
    ext t
    simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioo]
    by_cases ht0 : 0 < t <;> by_cases htx : t < x <;> simp [ht0, htx]
  have h2 : Set.indicator (Ioo (0 : ℝ) x) (fun t : ℝ ↦ α * Real.exp (-(α * t))) =ᵐ[volume]
      Set.indicator (Ioc 0 x) (fun t : ℝ ↦ α * Real.exp (-(α * t))) :=
    indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Ioc
  rw [← integral_indicator measurableSet_Ioi, h1, integral_congr_ae h2,
    integral_indicator measurableSet_Ioc]
  have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Set.Ioc_union_Ioi_eq_Ioi hx).symm
  have hsum := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint0.mono_set Ioc_subset_Ioi_self) (hint0.mono_set (Ioi_subset_Ioi hx))
  rw [← hunion] at hsum
  have hI0 := integral_Ioi_exp_neg_mul hα 0
  have hIx := integral_Ioi_exp_neg_mul hα x
  rw [mul_zero, neg_zero, Real.exp_zero] at hI0
  have hI0' : ∫ t in Ioi (0 : ℝ), α * Real.exp (-(α * t)) = 1 := by
    rw [integral_const_mul, hI0, mul_div_cancel₀ _ hα.ne']
  have hIx' : ∫ t in Ioi x, α * Real.exp (-(α * t)) = Real.exp (-(α * x)) := by
    rw [integral_const_mul, hIx, mul_div_cancel₀ _ hα.ne']
  rw [hI0', hIx'] at hsum
  linarith

/-- Unified Tonelli integration identity for `∫ cdf (expMeasure a) (y * (x + 1) - 1) ∂ν`
against any probability measure `ν` supported on `[0, ∞)` whose survival function on `(0, ∞)` is
a finite exponential sum `∑ m ∈ M, c m * exp (-β m * t)`. -/
theorem integral_exp_cdf_comp_mul_add_sub {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nonneg : ∀ᵐ x ∂ν, 0 ≤ x) {ι : Type*} (M : Finset ι) (c β : ι → ℝ)
    (hβ : ∀ m ∈ M, 0 < β m)
    (hF : ∀ t : ℝ, 0 < t → 1 - cdf ν t = ∑ m ∈ M, c m * Real.exp (-(β m * t)))
    {a y : ℝ} (ha : 0 < a) (hy : 1 ≤ y) :
    ∫ x, cdf (expMeasure a) (y * (x + 1) - 1) ∂ν =
      1 - Real.exp (-(a * (y - 1))) *
        (1 - ∑ m ∈ M, c m * (a * y) / (a * y + β m)) := by
  have hay : 0 < a * y := by positivity
  let F : ℝ → ℝ → ℝ := fun t x ↦ if t < x then a * y * Real.exp (-(a * y * t)) else 0
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (measurable_const.mul (measurable_const.mul measurable_fst).neg.exp) measurable_const
  have hint_dom : IntegrableOn (fun t : ℝ ↦ a * y * Real.exp (-(a * y * t))) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hay) 0).const_mul (a * y))
      (fun t _ ↦ by rw [neg_mul]) measurableSet_Ioi
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod ν) := by
    refine (hint_dom.integrable.comp_fst (ν := ν)).mono' hF_meas.aestronglyMeasurable ?_
    refine ae_of_all _ fun p ↦ ?_
    dsimp only [Function.uncurry, F]
    split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg hay.le (Real.exp_nonneg _))]
    · rw [norm_zero]
      exact mul_nonneg hay.le (Real.exp_nonneg _)
  have hswap := integral_integral_swap (f := F) hF_int
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-(a * y * x))) ν := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards [hν_nonneg] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hay.le hx
  have hrhs : ∫ x, (∫ t in Ioi (0 : ℝ), F t x) ∂ν =
      1 - ∫ x, Real.exp (-(a * y * x)) ∂ν := by
    have hcongr : ∫ x, (∫ t in Ioi (0 : ℝ), F t x) ∂ν =
        ∫ x, (1 - Real.exp (-(a * y * x))) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hν_nonneg] with x hx
      exact integral_Ioi_mul_exp_neg_sub hay hx
    rw [hcongr, integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ,
      one_smul]
  have hlhs : ∫ t in Ioi (0 : ℝ), (∫ x, F t x ∂ν) =
      ∑ m ∈ M, c m * (a * y) / (a * y + β m) := by
    have hinner : ∀ t : ℝ, 0 < t →
        (∫ x, F t x ∂ν) = (a * y * Real.exp (-(a * y * t))) * (1 - cdf ν t) := by
      intro t _
      have hfun : (fun x : ℝ ↦ F t x) =
          Set.indicator (Ioi t) (fun _ ↦ a * y * Real.exp (-(a * y * t))) := by
        ext x
        by_cases htx : t < x
        · simp [F, htx]
        · simp [F, htx]
      rw [hfun, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
        MeasureTheory.Measure.measureReal_Ioi_eq_one_sub_cdf ν t, mul_comm]
    have hcongr : ∫ t in Ioi (0 : ℝ), (∫ x, F t x ∂ν) =
        ∫ t in Ioi (0 : ℝ), ∑ m ∈ M, c m * (a * y) * Real.exp (-((a * y + β m) * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [hinner t ht, hF t ht, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hexp : -(a * y * t) + -(β m * t) = -((a * y + β m) * t) := by ring
      calc (a * y * Real.exp (-(a * y * t))) * (c m * Real.exp (-(β m * t)))
          = c m * (a * y) * (Real.exp (-(a * y * t)) * Real.exp (-(β m * t))) := by ring
        _ = c m * (a * y) * Real.exp (-((a * y + β m) * t)) := by
            rw [← Real.exp_add, hexp]
    have hint_sum : ∀ m ∈ M,
        IntegrableOn (fun t : ℝ ↦ c m * (a * y) * Real.exp (-((a * y + β m) * t))) (Ioi 0) := by
      intro m hm
      have habm : 0 < a * y + β m := add_pos hay (hβ m hm)
      exact IntegrableOn.congr_fun
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr habm) 0).const_mul (c m * (a * y)))
        (fun t _ ↦ by rw [neg_mul]) measurableSet_Ioi
    rw [hcongr, integral_finset_sum_aux M hint_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have habm : 0 < a * y + β m := add_pos hay (hβ m hm)
    rw [integral_const_mul, integral_Ioi_exp_neg_mul habm 0]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    ring
  have hexp_int : ∫ x, Real.exp (-(a * y * x)) ∂ν =
      1 - ∑ m ∈ M, c m * (a * y) / (a * y + β m) := by
    linarith [hswap, hlhs, hrhs]
  have hcdf_congr : ∫ x, cdf (expMeasure a) (y * (x + 1) - 1) ∂ν =
      ∫ x, (1 - Real.exp (-(a * (y - 1))) * Real.exp (-(a * y * x))) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hν_nonneg] with x hx
    have hnonneg : 0 ≤ y * (x + 1) - 1 := by nlinarith
    rw [cdf_expMeasure_eq ha]
    simp only [hnonneg, ↓reduceIte]
    have hexp : -(a * (y * (x + 1) - 1)) = -(a * (y - 1)) + -(a * y * x) := by ring
    rw [hexp, Real.exp_add]
  rw [hcdf_congr, integral_sub (integrable_const 1) (hint_exp.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, hexp_int]

/-- Single-link SNR ratio integral against the colluding hypoexponential eavesdropper law. -/
theorem integral_exp_hypo_cdf_comp_mul_add_sub {K : ℕ} [NeZero K]
    {lamE : Fin K → ℝ} (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    {a y : ℝ} (ha : 0 < a) (hy : 1 ≤ y) :
    ∫ x, cdf (expMeasure a) (y * (x + 1) - 1) ∂(TauCeti.Probability.hypoexponentialMeasure lamE) =
      1 - ∑ k : Fin K,
        hypoDistinctPDFWeight lamE k * Real.exp (-(a * (y - 1))) / (a * y + lamE k) := by
  let ν := TauCeti.Probability.hypoexponentialMeasure lamE
  let _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE_pos
  have hν_nonneg : ∀ᵐ x ∂ν, 0 ≤ x :=
    (TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE).mono fun _ h ↦ h.le
  have hF : ∀ t : ℝ, 0 < t →
      1 - cdf ν t = ∑ k : Fin K, hypoDistinctWeight lamE k * Real.exp (-(lamE k * t)) := by
    intro t ht
    rw [cdf_colludingEavesSNR_eq hlamE_pos hlamE_inj ht.le]
    ring
  have hint := integral_exp_cdf_comp_mul_add_sub hν_nonneg Finset.univ
    (hypoDistinctWeight lamE) lamE (fun k _ ↦ hlamE_pos k) hF ha hy
  rw [hint]
  have hsplit : (1 : ℝ) - ∑ k : Fin K,
      hypoDistinctWeight lamE k * (a * y) / (a * y + lamE k) =
      ∑ k : Fin K, hypoDistinctWeight lamE k * lamE k / (a * y + lamE k) := by
    have hsum1 : (1 : ℝ) = ∑ k : Fin K, hypoDistinctWeight lamE k :=
      (sum_hypoDistinctWeight_eq_one hlamE_pos hlamE_inj).symm
    rw [hsum1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := hlamE_pos k
    have hden : a * y + lamE k ≠ 0 := by nlinarith
    field_simp [hden]
    ring
  rw [hsplit, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hypoDistinctPDFWeight_eq_mul (hlamE_pos k).ne']
  ring

/-- Multinomial expansion identity for products of distinct hypoexponential weights and
exponentials. -/
lemma prod_hypoDistinctWeight_mul_exp {K : ℕ} (lamE : Fin K → ℝ)
    (i : Fin K → ℕ) (x : ℝ) :
    (multiCoeff i : ℝ) *
        ∏ k : Fin K, (hypoDistinctWeight lamE k * Real.exp (-(lamE k * x))) ^ i k =
      hypoMinWeight lamE i * Real.exp (-(tildeLamE lamE i * x)) := by
  simp only [mul_pow, Finset.prod_mul_distrib, hypoMinWeight_apply, tildeLamE_apply]
  have hexp : ∏ k : Fin K, Real.exp (-(lamE k * x)) ^ i k =
      Real.exp (-((∑ k : Fin K, (i k : ℝ) * lamE k) * x)) := by
    have hterm : ∀ k : Fin K,
        Real.exp (-(lamE k * x)) ^ i k = Real.exp (-((i k : ℝ) * lamE k * x)) := fun k ↦ by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    simp_rw [hterm]
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [hexp, mul_assoc]

/-! ### Joint Channel Law & Random-Selector Independence -/

/-- Canonical joint channel-and-backhaul trajectory space
$(\{0, 1\}^N \times \mathbb{R}^N \times \mathbb{R}^N)$ for $N$ transmitters. -/
abbrev CanonicalChannelTuple (N : ℕ) : Type :=
  (Fin N → Bool) × (Fin N → ℝ) × (Fin N → ℝ)

/-- Canonical product law on `CanonicalChannelTuple N`. -/
def canonicalChannelMeasure (N : ℕ) {K : ℕ} (s lamD : ℝ) (lamE : Fin K → ℝ) :
    Measure (CanonicalChannelTuple N) :=
  (Measure.pi fun _ : Fin N ↦ bernoulliBool s).prod
    ((Measure.pi fun _ : Fin N ↦ expMeasure lamD).prod
      (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.hypoexponentialMeasure lamE))

/-- Definitional unfolding lemma for `canonicalChannelMeasure`. -/
lemma canonicalChannelMeasure_def (N : ℕ) {K : ℕ} (s lamD : ℝ) (lamE : Fin K → ℝ) :
    canonicalChannelMeasure N s lamD lamE =
      (Measure.pi fun _ : Fin N ↦ bernoulliBool s).prod
        ((Measure.pi fun _ : Fin N ↦ expMeasure lamD).prod
          (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.hypoexponentialMeasure lamE)) := rfl

/-- `canonicalChannelMeasure` is a probability measure for valid parameters. -/
lemma isProbabilityMeasure_canonicalChannelMeasure (N K : ℕ) {s lamD : ℝ}
    {lamE : Fin K → ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD)
    (hlamE : ∀ k, 0 < lamE k) :
    IsProbabilityMeasure (canonicalChannelMeasure N s lamD lamE) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE
  rw [canonicalChannelMeasure]
  infer_instance

/-- Pushforward of `(B, SD, SE)` equals `canonicalChannelMeasure`. -/
lemma map_triples_eq_canonicalChannelMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N K : ℕ} {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k)
    {B : Fin N → Ω → Bool} {SD SE : Fin N → Ω → ℝ}
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSD_indep : iIndepFun SD P) (hSD_law : ∀ n, HasLaw (SD n) (expMeasure lamD) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SDSE : IndepFun (fun ω n ↦ B n ω) (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) P)
    (hSD_BSE : IndepFun (fun ω n ↦ SD n ω) (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SE n ω)) P) :
    P.map (fun ω ↦ (fun n ↦ B n ω, fun n ↦ SD n ω, fun n ↦ SE n ω)) =
      canonicalChannelMeasure N s lamD lamE := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE
  have hmB : AEMeasurable (fun ω n ↦ B n ω) P :=
    aemeasurable_pi_iff.mpr fun n ↦ (hB_law n).aemeasurable
  have hmD : AEMeasurable (fun ω n ↦ SD n ω) P :=
    aemeasurable_pi_iff.mpr fun n ↦ (hSD_law n).aemeasurable
  have hmE : AEMeasurable (fun ω n ↦ SE n ω) P :=
    aemeasurable_pi_iff.mpr fun n ↦ (hSE_law n).aemeasurable
  have hmapB : P.map (fun ω n ↦ B n ω) = Measure.pi fun _ : Fin N ↦ bernoulliBool s := by
    rw [hB_indep.map_fun_eq_pi_map (fun n ↦ (hB_law n).aemeasurable)]
    congr 1; funext n; exact (hB_law n).map_eq
  have hmapD : P.map (fun ω n ↦ SD n ω) = Measure.pi fun _ : Fin N ↦ expMeasure lamD := by
    rw [hSD_indep.map_fun_eq_pi_map (fun n ↦ (hSD_law n).aemeasurable)]
    congr 1; funext n; exact (hSD_law n).map_eq
  have hmapE : P.map (fun ω n ↦ SE n ω) =
      Measure.pi fun _ : Fin N ↦ TauCeti.Probability.hypoexponentialMeasure lamE := by
    rw [hSE_indep.map_fun_eq_pi_map (fun n ↦ (hSE_law n).aemeasurable)]
    congr 1; funext n; exact (hSE_law n).map_eq
  have hSD_SE : IndepFun (fun ω n ↦ SD n ω) (fun ω n ↦ SE n ω) P :=
    hSD_BSE.comp measurable_id measurable_snd
  have hmapDE : P.map (fun ω ↦ (fun n ↦ SD n ω, fun n ↦ SE n ω)) =
      (Measure.pi fun _ : Fin N ↦ expMeasure lamD).prod
        (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.hypoexponentialMeasure lamE) := by
    rw [hSD_SE.map_prod_eq_prod_map_map hmD hmE, hmapD, hmapE]
  rw [canonicalChannelMeasure, ← hmapB, ← hmapDE]
  exact hB_SDSE.map_prod_eq_prod_map_map hmB (hmD.prodMk hmE)

/-- Random indexing of identically distributed variables by an independent measurable selector
preserves law and independence. -/
lemma hasLaw_and_indepFun_eval_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {U : Fin N → Ω → α} {V : Ω → β} {μU : Measure α} [IsProbabilityMeasure μU]
    (hU_meas : ∀ n, Measurable (U n)) (hU_law : ∀ n, HasLaw (U n) μU P)
    (hV_meas : Measurable V) (hUV : IndepFun (fun ω n ↦ U n ω) V P)
    {σ : β → Fin N} (hσ : Measurable σ) :
    HasLaw (fun ω ↦ U (σ (V ω)) ω) μU P ∧ IndepFun (fun ω ↦ U (σ (V ω)) ω) V P := by
  have heval_meas : Measurable (fun ω ↦ U (σ (V ω)) ω) := by
    intro s hs
    have hpre : (fun ω ↦ U (σ (V ω)) ω) ⁻¹' s =
        ⋃ n : Fin N, (U n ⁻¹' s) ∩ (V ⁻¹' (σ ⁻¹' {n})) := by
      ext ω; simp [eq_comm]
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      (hU_meas n hs).inter (hV_meas (hσ (measurableSet_singleton n)))
  let W : Ω → α × β := fun ω ↦ (U (σ (V ω)) ω, V ω)
  have hW_meas : Measurable W := heval_meas.prodMk hV_meas
  have hmapW : P.map W = μU.prod (P.map V) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hW_meas (hs.prod ht), Measure.map_apply hV_meas ht]
    have hpre : W ⁻¹' (s ×ˢ t) =
        ⋃ n : Fin N, (U n ⁻¹' s) ∩ (V ⁻¹' (t ∩ σ ⁻¹' {n})) := by
      ext ω; simp [W, eq_comm]
    have hdisj : Pairwise (Function.onFun Disjoint
        fun n : Fin N ↦ (U n ⁻¹' s) ∩ (V ⁻¹' (t ∩ σ ⁻¹' {n}))) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro ω hi hj
      exact hij (hi.2.2.symm.trans hj.2.2)
    have hm : ∀ n : Fin N, MeasurableSet ((U n ⁻¹' s) ∩ (V ⁻¹' (t ∩ σ ⁻¹' {n}))) := fun n ↦
      (hU_meas n hs).inter (hV_meas (ht.inter (hσ (measurableSet_singleton n))))
    rw [hpre, measure_iUnion hdisj hm]
    have hterm : ∀ n : Fin N,
        P ((U n ⁻¹' s) ∩ (V ⁻¹' (t ∩ σ ⁻¹' {n}))) =
          μU s * P (V ⁻¹' (t ∩ σ ⁻¹' {n})) := fun n ↦ by
      have hUn_pre : U n ⁻¹' s = (fun ω k ↦ U k ω) ⁻¹' ((fun f : Fin N → α ↦ f n) ⁻¹' s) := rfl
      rw [hUn_pre, hUV.measure_inter_preimage_eq_mul _ _
        ((measurable_pi_apply n) hs) (ht.inter (hσ (measurableSet_singleton n)))]
      congr 1
      change P (U n ⁻¹' s) = μU s
      rw [← (hU_law n).map_eq, Measure.map_apply (hU_meas n) hs]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left]
    congr 1
    have ht_part : V ⁻¹' t = ⋃ n : Fin N, V ⁻¹' (t ∩ σ ⁻¹' {n}) := by
      ext ω; simp
    have ht_disj : Pairwise (Function.onFun Disjoint
        fun n : Fin N ↦ V ⁻¹' (t ∩ σ ⁻¹' {n})) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro ω hi hj
      exact hij (hi.2.symm.trans hj.2)
    rw [ht_part, measure_iUnion ht_disj fun n ↦ hV_meas (ht.inter (hσ (measurableSet_singleton n)))]
  have hlaw : HasLaw (fun ω ↦ U (σ (V ω)) ω) μU P := by
    refine ⟨heval_meas.aemeasurable, ?_⟩
    have hfst : (fun ω ↦ U (σ (V ω)) ω) = Prod.fst ∘ W := rfl
    rw [hfst, ← Measure.map_map measurable_fst hW_meas, hmapW, Measure.map_fst_prod,
      measure_univ, one_smul]
  refine ⟨hlaw, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map heval_meas.aemeasurable hV_meas.aemeasurable,
    hlaw.map_eq]
  exact hmapW

/-- Middle coordinate independence on triple product measures. -/
lemma indepFun_prod_mid {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ1 : Measure α) (μ2 : Measure β) (μ3 : Measure γ)
    [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2] [IsProbabilityMeasure μ3] :
    IndepFun (fun ω : α × β × γ ↦ ω.2.1) (fun ω ↦ (ω.1, ω.2.2)) (μ1.prod (μ2.prod μ3)) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  let φ : α × β × γ → β × α × γ := fun ω ↦ (ω.2.1, (ω.1, ω.2.2))
  have hφ : Measurable φ :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hfst : (μ1.prod (μ2.prod μ3)).map (fun ω : α × β × γ ↦ ω.2.1) = μ2 := by
    have hcomp : (fun ω : α × β × γ ↦ ω.2.1) = Prod.fst ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (μ1.prod (μ2.prod μ3)).map (fun ω : α × β × γ ↦ (ω.1, ω.2.2)) = μ1.prod μ3 := by
    have hcomp : (fun ω : α × β × γ ↦ (ω.1, ω.2.2)) = Prod.map id Prod.snd := rfl
    rw [hcomp, ← Measure.map_prod_map μ1 (μ2.prod μ3) measurable_id measurable_snd]
    simp
  rw [hfst, hsnd]
  refine (Measure.prod_eq fun s2 s13 hs2 hs13 ↦ ?_).symm
  rw [Measure.map_apply hφ (hs2.prod hs13)]
  let f : α × β × γ → ENNReal := fun ω ↦
    Set.indicator s2 (fun _ ↦ (1 : ENNReal)) ω.2.1 *
      Set.indicator s13 (fun _ ↦ (1 : ENNReal)) (ω.1, ω.2.2)
  have hf : Measurable f :=
    ((Measurable.indicator measurable_const hs2).comp (measurable_fst.comp measurable_snd)).mul
      ((Measurable.indicator measurable_const hs13).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hind_pre : ((φ ⁻¹' (s2 ×ˢ s13)).indicator (fun _ ↦ (1 : ENNReal))) = f := by
    ext ω
    by_cases h1 : ω.2.1 ∈ s2 <;> by_cases h2 : (ω.1, ω.2.2) ∈ s13 <;>
      simp [f, φ, Set.indicator, h1, h2]
  rw [← setLIntegral_one, ← lintegral_indicator (hφ (hs2.prod hs13)), hind_pre,
    lintegral_prod f hf.aemeasurable]
  have hinner : ∀ x1 : α,
      ∫⁻ x23 : β × γ, f (x1, x23) ∂(μ2.prod μ3) =
        μ2 s2 * ∫⁻ x3 : γ, Set.indicator s13 (fun _ ↦ (1 : ENNReal)) (x1, x3) ∂μ3 := by
    intro x1
    rw [lintegral_prod (fun x23 ↦ f (x1, x23))
      (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    have hinner2 : ∀ x2 : β,
        (∫⁻ x3 : γ, Set.indicator s2 (fun _ ↦ (1 : ENNReal)) x2 *
          Set.indicator s13 (fun _ ↦ (1 : ENNReal)) (x1, x3) ∂μ3) =
          Set.indicator s2 (fun _ ↦ (1 : ENNReal)) x2 *
            ∫⁻ x3 : γ, Set.indicator s13 (fun _ ↦ (1 : ENNReal)) (x1, x3) ∂μ3 := fun x2 ↦
      lintegral_const_mul _
        ((Measurable.indicator measurable_const hs13).comp (measurable_const.prodMk measurable_id))
    simp_rw [f, hinner2]
    rw [lintegral_mul_const _ (Measurable.indicator measurable_const hs2),
      lintegral_indicator hs2, setLIntegral_one]
  simp_rw [hinner]
  rw [lintegral_const_mul _
      (Measurable.lintegral_prod_right' (Measurable.indicator measurable_const hs13)),
    ← lintegral_prod _ (Measurable.indicator measurable_const hs13).aemeasurable,
    lintegral_indicator hs13, setLIntegral_one]

/-- Right coordinate independence on triple product measures. -/
lemma indepFun_prod_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ1 : Measure α) (μ2 : Measure β) (μ3 : Measure γ)
    [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2] [IsProbabilityMeasure μ3] :
    IndepFun (fun ω : α × β × γ ↦ ω.2.2) (fun ω ↦ (ω.1, ω.2.1)) (μ1.prod (μ2.prod μ3)) := by
  have hmid := indepFun_prod_mid μ1 μ3 μ2
  let swap23 : α × β × γ → α × γ × β := fun ω ↦ (ω.1, (ω.2.2, ω.2.1))
  have hswap_meas : Measurable swap23 :=
    measurable_fst.prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have hmap_swap : (μ1.prod (μ2.prod μ3)).map swap23 = μ1.prod (μ3.prod μ2) := by
    have hcomp : swap23 = Prod.map id Prod.swap := rfl
    rw [hcomp, ← Measure.map_prod_map μ1 (μ2.prod μ3) measurable_id measurable_swap,
      Measure.map_id, Measure.prod_swap]
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)] at hmid
  have hm1 : Measurable (fun p : (α × γ × β) ↦ (p.2.1, (p.1, p.2.2))) := by fun_prop
  have hL : (μ1.prod (μ2.prod μ3)).map
      (fun ω : α × β × γ ↦ (ω.2.2, (ω.1, ω.2.1))) =
      (μ1.prod (μ3.prod μ2)).map (fun p : α × γ × β ↦ (p.2.1, (p.1, p.2.2))) := by
    have hc : (fun ω : α × β × γ ↦ (ω.2.2, (ω.1, ω.2.1))) =
        (fun p : α × γ × β ↦ (p.2.1, (p.1, p.2.2))) ∘ swap23 := rfl
    rw [hc, ← hmap_swap, Measure.map_map hm1 hswap_meas]
  have hF1 : (μ1.prod (μ2.prod μ3)).map (fun ω : α × β × γ ↦ ω.2.2) =
      (μ1.prod (μ3.prod μ2)).map (fun p : α × γ × β ↦ p.2.1) := by
    rw [← hmap_swap]
    exact (Measure.map_map (measurable_fst.comp measurable_snd) hswap_meas).symm
  have hF2 : (μ1.prod (μ2.prod μ3)).map (fun ω : α × β × γ ↦ (ω.1, ω.2.1)) =
      (μ1.prod (μ3.prod μ2)).map (fun p : α × γ × β ↦ (p.1, p.2.2)) := by
    rw [← hmap_swap]
    exact (Measure.map_map
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hswap_meas).symm
  rw [hL, hF1, hF2]
  exact hmid

/-- CDF of `gatedSnrRatio B D (fV ∘ V)` when `(B, D)` has product law and is independent of `V`. -/
lemma cdf_gatedSnrRatio_of_pair {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → Bool} {D : Ω → ℝ} {V : Ω → β}
    {μD : Measure ℝ} [IsProbabilityMeasure μD] {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hBD_law : HasLaw (fun ω ↦ (B ω, D ω)) ((bernoulliBool s).prod μD) P)
    (hBD_V : IndepFun (fun ω ↦ (B ω, D ω)) V P) (hV_meas : Measurable V)
    {fV : β → ℝ} (hfV_meas : Measurable fV) (hfV_nonneg : ∀ᵐ ω ∂P, 0 ≤ fV (V ω))
    {y : ℝ} (hy : 1 ≤ y) :
    cdf (P.map (gatedSnrRatio B D (fV ∘ V))) y =
      (1 - s) + s * ∫ x, cdf μD (y * (x + 1) - 1) ∂(P.map (fV ∘ V)) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ : IsProbabilityMeasure (P.map (fV ∘ V)) := ⟨by
    rw [Measure.map_apply_of_aemeasurable (hfV_meas.comp hV_meas).aemeasurable MeasurableSet.univ]
    exact measure_univ⟩
  have hB_law : HasLaw B (bernoulliBool s) P := by
    refine ⟨measurable_fst.aemeasurable.comp_aemeasurable hBD_law.aemeasurable, ?_⟩
    have hc : B = Prod.fst ∘ (fun ω ↦ (B ω, D ω)) := rfl
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      hBD_law.aemeasurable, hBD_law.map_eq, Measure.map_fst_prod, measure_univ, one_smul]
  have hD_law : HasLaw D μD P := by
    refine ⟨measurable_snd.aemeasurable.comp_aemeasurable hBD_law.aemeasurable, ?_⟩
    have hc : D = Prod.snd ∘ (fun ω ↦ (B ω, D ω)) := rfl
    rw [hc, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      hBD_law.aemeasurable, hBD_law.map_eq, Measure.map_snd_prod, measure_univ, one_smul]
  have hfV_law : HasLaw (fV ∘ V) (P.map (fV ∘ V)) P :=
    ⟨(hfV_meas.comp hV_meas).aemeasurable, rfl⟩
  have htri : P.map (fun ω ↦ (B ω, D ω, fV (V ω))) =
      (bernoulliBool s).prod (μD.prod (P.map (fV ∘ V))) := by
    have hBD_fV : IndepFun (fun ω ↦ (B ω, D ω)) (fV ∘ V) P :=
      hBD_V.comp measurable_id hfV_meas
    have hpair1 : P.map (fun ω ↦ ((B ω, D ω), (fV ∘ V) ω)) =
        ((bernoulliBool s).prod μD).prod (P.map (fV ∘ V)) := by
      rw [hBD_fV.map_prod_eq_prod_map_map hBD_law.aemeasurable hfV_law.aemeasurable,
        hBD_law.map_eq]
    have hcomp : (fun ω ↦ (B ω, D ω, fV (V ω))) =
        MeasurableEquiv.prodAssoc ∘ (fun ω ↦ ((B ω, D ω), (fV ∘ V) ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
        MeasurableEquiv.prodAssoc.measurable.aemeasurable
        (hBD_law.aemeasurable.prodMk hfV_law.aemeasurable), hpair1]
    refine (Measure.prod_eq fun s1 s23 hs1m hs23m ↦ ?_).symm
    rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable (hs1m.prod hs23m)]
    let g : (Bool × ℝ) × ℝ → ENNReal := fun q ↦
      Set.indicator s1 (fun _ ↦ (1 : ENNReal)) q.1.1 *
        Set.indicator s23 (fun _ ↦ (1 : ENNReal)) (q.1.2, q.2)
    have hg : Measurable g :=
      ((Measurable.indicator measurable_const hs1m).comp (measurable_fst.comp measurable_fst)).mul
        ((Measurable.indicator measurable_const hs23m).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hpre : ((MeasurableEquiv.prodAssoc ⁻¹' (s1 ×ˢ s23)).indicator (fun _ ↦ (1 : ENNReal))) =
        g := by
      ext q
      by_cases h1 : q.1.1 ∈ s1 <;> by_cases h2 : (q.1.2, q.2) ∈ s23 <;>
        simp [g, Set.indicator, h1, h2, MeasurableEquiv.prodAssoc]
    rw [← setLIntegral_one, ← lintegral_indicator
      (MeasurableEquiv.prodAssoc.measurable (hs1m.prod hs23m)), hpre,
      lintegral_prod g hg.aemeasurable]
    have hinner : ∀ q1 : Bool × ℝ,
        ∫⁻ q2 : ℝ, g (q1, q2) ∂(P.map (fV ∘ V)) =
          Set.indicator s1 (fun _ ↦ (1 : ENNReal)) q1.1 *
            ∫⁻ q2 : ℝ, Set.indicator s23 (fun _ ↦ (1 : ENNReal)) (q1.2, q2) ∂(P.map (fV ∘ V)) := by
      intro q1
      dsimp only [g]
      exact lintegral_const_mul _
        ((Measurable.indicator measurable_const hs23m).comp (measurable_const.prodMk measurable_id))
    simp_rw [hinner]
    rw [lintegral_prod (fun q1 : Bool × ℝ ↦
        Set.indicator s1 (fun _ ↦ (1 : ENNReal)) q1.1 *
          ∫⁻ q2 : ℝ, Set.indicator s23 (fun _ ↦ (1 : ENNReal)) (q1.2, q2) ∂(P.map (fV ∘ V)))
      (((Measurable.indicator measurable_const hs1m).comp measurable_fst).mul
        ((Measurable.lintegral_prod_right' (Measurable.indicator measurable_const hs23m)).comp
          measurable_snd)).aemeasurable]
    have hinner2 : ∀ b1 : Bool,
        ∫⁻ d1 : ℝ, Set.indicator s1 (fun _ ↦ (1 : ENNReal)) b1 *
          ∫⁻ q2 : ℝ, Set.indicator s23 (fun _ ↦ (1 : ENNReal)) (d1, q2) ∂(P.map (fV ∘ V)) ∂μD =
          Set.indicator s1 (fun _ ↦ (1 : ENNReal)) b1 *
            ∫⁻ d1 : ℝ, ∫⁻ q2 : ℝ, Set.indicator s23 (fun _ ↦ (1 : ENNReal)) (d1, q2)
              ∂(P.map (fV ∘ V)) ∂μD := fun _ ↦
      lintegral_const_mul _
        (Measurable.lintegral_prod_right' (Measurable.indicator measurable_const hs23m))
    simp_rw [hinner2]
    rw [lintegral_mul_const _ (Measurable.indicator measurable_const hs1m),
      lintegral_indicator hs1m, setLIntegral_one,
      ← lintegral_prod _ (Measurable.indicator measurable_const hs23m).aemeasurable,
      lintegral_indicator hs23m, setLIntegral_one]
  have hD_fV_meas : AEMeasurable (fun ω ↦ (D ω, fV (V ω))) P :=
    hD_law.aemeasurable.prodMk hfV_law.aemeasurable
  have hsnd_tri : P.map (fun ω ↦ (D ω, fV (V ω))) = μD.prod (P.map (fV ∘ V)) := by
    have hcomp : (fun ω ↦ (D ω, fV (V ω))) = Prod.snd ∘ (fun ω ↦ (B ω, D ω, fV (V ω))) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        (hB_law.aemeasurable.prodMk hD_fV_meas),
      htri, Measure.map_snd_prod, measure_univ, one_smul]
  have hB_DfV : IndepFun B (fun ω ↦ (D ω, fV (V ω))) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hB_law.aemeasurable hD_fV_meas,
      hB_law.map_eq, hsnd_tri]
    exact htri
  have hD_fV : IndepFun D (fV ∘ V) P := by
    have hcomp : (fun ω ↦ (D ω, (fV ∘ V) ω)) = fun ω ↦ (D ω, fV (V ω)) := rfl
    rw [indepFun_iff_map_prod_eq_prod_map_map hD_law.aemeasurable hfV_law.aemeasurable,
      hcomp, hD_law.map_eq, hsnd_tri]
  exact cdf_gatedSnrRatio_eq hs0 hs1 hB_law hB_DfV hD_fV hD_law hfV_law hfV_nonneg hy

/-! ### Active Backhaul Subset Probability & Binomial Helpers -/

/-- Characterization of `activeTransmitters b = A`. -/
lemma activeTransmitters_eq_iff {N : ℕ} (b : Fin N → Bool) (A : Finset (Fin N)) :
    (Finset.univ.filter fun n ↦ b n = true) = A ↔ b = (fun n ↦ decide (n ∈ A)) := by
  constructor
  · intro h
    funext n
    have hn : n ∈ Finset.univ.filter (fun m ↦ b m = true) ↔ n ∈ A := h ▸ Iff.rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    cases hbn : b n
    · have hnot : n ∉ A := fun hmem ↦ by
        have htrue := hn.mpr hmem
        rw [hbn] at htrue
        exact Bool.false_ne_true htrue
      simp [hnot]
    · simp [hn.mp hbn]
  · rintro rfl
    ext n
    simp

/-- Singleton probability of an active subset pattern under i.i.d. `bernoulliBool s`. -/
lemma measure_pi_bernoulliBool_eq_singleton {N : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (A : Finset (Fin N)) :
    (Measure.pi fun _ : Fin N ↦ bernoulliBool s) {fun n ↦ decide (n ∈ A)} =
      ENNReal.ofReal ((1 - s) ^ (N - A.card) * s ^ A.card) := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  have hpi : ({fun n : Fin N ↦ decide (n ∈ A)} : Set (Fin N → Bool)) =
      Set.univ.pi (fun n ↦ {decide (n ∈ A)}) := by
    ext b
    simp [funext_iff]
  rw [hpi, Measure.pi_pi]
  have hprod : ∏ n : Fin N, bernoulliBool s {decide (n ∈ A)} =
      (∏ _ ∈ Finset.univ \ A, ENNReal.ofReal (1 - s)) * (∏ _ ∈ A, ENNReal.ofReal s) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ A)]
    congr 1
    · refine Finset.prod_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_sdiff] at hn
      simp [hn.2, bernoulliBool_apply_false]
    · refine Finset.prod_congr rfl fun n hn ↦ ?_
      simp [hn, bernoulliBool_apply_true]
  rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (sub_nonneg.mpr hs1),
    ← ENNReal.ofReal_pow hs0, ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hs1) _)]

/-- Binomial expansion of `(1 - u)^N` as `1 - ∑ n ∈ Icc 1 N, C(N, n) (-1)^(n+1) u^n`. -/
lemma one_sub_pow_eq_sum_Icc (u : ℝ) (N : ℕ) :
    (1 - u) ^ N = 1 - ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * u ^ n := by
  have hbin := add_pow (-u) 1 N
  rw [add_comm (-u) 1, ← sub_eq_add_neg] at hbin
  have hbin' : (1 - u) ^ N =
      1 + ∑ n ∈ Finset.range N, (Nat.choose N (n + 1) : ℝ) * (-u) ^ (n + 1) := by
    rw [Finset.sum_range_succ'] at hbin
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, pow_zero, tsub_zero] at hbin
    rw [add_comm] at hbin
    convert hbin using 2
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hbin', ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [add_comm 1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hneg : (-u) ^ (n + 1) = -((-1 : ℝ) ^ ((n + 1) + 1) * u ^ (n + 1)) := by
    rw [neg_eq_neg_one_mul, mul_pow, pow_succ (-1 : ℝ) (n + 1)]
    ring
  rw [hneg]
  ring

/-- Double-binomial identity used in `TTS-BKA` (Lemma 4). -/
lemma sum_Icc_choose_one_sub_pow (s u : ℝ) (N : ℕ) :
    (1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * (1 - u) ^ n =
      1 - ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) * u ^ q := by
  have hmix : (1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * (1 - u) ^ n =
      ((1 - s) + s * (1 - u)) ^ N := by
    have hbin := add_pow (s * (1 - u)) (1 - s) N
    rw [add_comm (s * (1 - u)) (1 - s), Finset.sum_range_succ'] at hbin
    simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero, one_mul, mul_one] at hbin
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show Order.succ N - 1 = N from rfl, add_comm ((1 - s) ^ N), hbin]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_pow, add_comm 1 n]
    ring
  have hsimp : (1 - s) + s * (1 - u) = 1 - s * u := by ring
  have hsum1 : (1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n = 1 := by
    have hbin := add_pow s (1 - s) N
    rw [add_comm s (1 - s), sub_add_cancel, one_pow, Finset.sum_range_succ'] at hbin
    simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero, one_mul, mul_one] at hbin
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show Order.succ N - 1 = N from rfl, add_comm ((1 - s) ^ N)]
    refine Eq.trans ?_ hbin.symm
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [add_comm 1 n]
    ring
  have hstep1 : (1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * (1 - u) ^ n =
      1 - ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n + 1) * (s * u) ^ n := by
    rw [hmix, hsimp, one_sub_pow_eq_sum_Icc]
  have hstep2 : (1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * (1 - u) ^ n =
      ((1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n) -
      ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 n,
        (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (-1 : ℝ) ^ (q + 1) * u ^ q := by
    have hrewrite : ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n * (1 - u) ^ n =
        (∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n) -
        ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 n,
          (Nat.choose N n : ℝ) * (Nat.choose n q : ℝ) * (1 - s) ^ (N - n) * s ^ n *
            (-1 : ℝ) ^ (q + 1) * u ^ q := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [one_sub_pow_eq_sum_Icc u n, mul_sub, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    rw [hrewrite, add_sub_assoc]
  rw [hstep2, hsum1]

/-- Sum over all subsets of `Fin N` grouped by cardinality. -/
lemma sum_powerset_term {N : ℕ} (f : ℕ → ℝ) :
    ∑ A : Finset (Fin N), f A.card =
      f 0 + ∑ n ∈ Finset.Icc 1 N, (Nat.choose N n : ℝ) * f n := by
  have huniv : (Finset.univ : Finset (Finset (Fin N))) =
      (Finset.univ : Finset (Fin N)).powerset := Finset.powerset_univ.symm
  rw [huniv, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin, Finset.sum_range_succ']
  simp only [Finset.powersetCard_zero, Finset.sum_singleton]
  rw [add_comm (f 0), ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show Order.succ N - 1 = N from rfl]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hconst : ∑ t ∈ Finset.powersetCard (n + 1) (Finset.univ : Finset (Fin N)), f t.card =
      ∑ _t ∈ Finset.powersetCard (n + 1) (Finset.univ : Finset (Fin N)), f (n + 1) :=
    Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_powersetCard.mp ht).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, add_comm 1 n]

/-- Reindex `A.inf' hA f` over `Fin A.card` via `Finset.equivFin`. -/
lemma inf'_finset_eq_univ_inf'_equivFin {N : ℕ} (A : Finset (Fin N)) (hA : A.Nonempty)
    (f : Fin N → ℝ) :
    A.inf' hA f =
      (Finset.univ : Finset (Fin A.card)).inf'
        (@Finset.univ_nonempty (Fin A.card) _ ⟨⟨0, hA.card_pos⟩⟩)
        (fun j : Fin A.card ↦ f ((Finset.equivFin A).symm j).1) := by
  let _ : NeZero A.card := ⟨hA.card_pos.ne'⟩
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro j _
    exact Finset.inf'_le f ((Finset.equivFin A).symm j).2
  · rw [Finset.le_inf'_iff]
    intro a ha
    have hle := Finset.inf'_le (fun j : Fin A.card ↦ f ((Finset.equivFin A).symm j).1)
      (Finset.mem_univ (Finset.equivFin A ⟨a, ha⟩))
    have hsymm : ((Finset.equivFin A).symm (Finset.equivFin A ⟨a, ha⟩)).1 = a := by simp
    rwa [hsymm] at hle

/-- Reindex `A.sup' hA f` over `Fin A.card` via `Finset.equivFin`. -/
lemma sup'_finset_eq_univ_sup'_equivFin {N : ℕ} (A : Finset (Fin N)) (hA : A.Nonempty)
    (f : Fin N → ℝ) :
    A.sup' hA f =
      (Finset.univ : Finset (Fin A.card)).sup'
        (@Finset.univ_nonempty (Fin A.card) _ ⟨⟨0, hA.card_pos⟩⟩)
        (fun j : Fin A.card ↦ f ((Finset.equivFin A).symm j).1) := by
  let _ : NeZero A.card := ⟨hA.card_pos.ne'⟩
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro a ha
    have hle := Finset.le_sup' (fun j : Fin A.card ↦ f ((Finset.equivFin A).symm j).1)
      (Finset.mem_univ (Finset.equivFin A ⟨a, ha⟩))
    have hsymm : ((Finset.equivFin A).symm (Finset.equivFin A ⟨a, ha⟩)).1 = a := by simp
    rwa [hsymm] at hle
  · rw [Finset.sup'_le_iff]
    intro j _
    exact Finset.le_sup' f ((Finset.equivFin A).symm j).2

/-- Partition of `P.real {ω | g ω ≤ y}` by active transmitter subsets `A : Finset (Fin N)`. -/
lemma measureReal_bka_partition {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (B : Fin N → Ω → Bool)
    (hB_meas : ∀ n, Measurable (B n)) {g : Ω → ℝ} (hg_meas : Measurable g) (y : ℝ) :
    P.real {ω | g ω ≤ y} =
      ∑ A : Finset (Fin N), (P {ω | (fun n ↦ B n ω) = (fun n ↦ decide (n ∈ A)) ∧
        g ω ≤ y}).toReal := by
  have hpart : {ω | g ω ≤ y} =
      ⋃ A : Finset (Fin N),
        {ω | (fun n ↦ B n ω) = (fun n ↦ decide (n ∈ A)) ∧ g ω ≤ y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hgy
      exact ⟨activeTransmitters B ω, (activeTransmitters_eq_iff (fun n ↦ B n ω) _).mp rfl, hgy⟩
    · rintro ⟨_, _, hgy⟩
      exact hgy
  have hdisj : Pairwise (Function.onFun Disjoint fun A : Finset (Fin N) ↦
      {ω | (fun n ↦ B n ω) = (fun n ↦ decide (n ∈ A)) ∧ g ω ≤ y}) := by
    intro A1 A2 h12
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨h2, _⟩
    have hA1 := (activeTransmitters_eq_iff (fun n ↦ B n ω) A1).mpr h1
    have hA2 := (activeTransmitters_eq_iff (fun n ↦ B n ω) A2).mpr h2
    exact h12 (hA1.symm.trans hA2)
  have hm : ∀ A : Finset (Fin N),
      MeasurableSet {ω | (fun n ↦ B n ω) = (fun n ↦ decide (n ∈ A)) ∧ g ω ≤ y} := fun A ↦
    ((measurable_pi_iff.mpr hB_meas) (measurableSet_singleton _)).inter
      (hg_meas measurableSet_Iic)
  rw [measureReal_def, hpart, measure_iUnion hdisj hm, tsum_fintype,
    ENNReal.toReal_sum (fun A _ ↦ measure_ne_top P _)]

/-- Active-subset conditioning helper on `CanonicalChannelTuple N`. -/
lemma active_subset_integral_helper {N K : ℕ} {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k)
    (A : Finset (Fin N))
    {sel : (Fin N → ℝ) → (Fin N → ℝ) → Fin N}
    (hsel_meas : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ sel p.1 p.2))
    {g : CanonicalChannelTuple N → ℝ}
    (hg_eq : ∀ p : CanonicalChannelTuple N, p.1 = (fun n ↦ decide (n ∈ A)) →
      g p = snrRatio (fun q ↦ q.2.1 (sel q.2.1 q.2.2)) (fun q ↦ q.2.2 (sel q.2.1 q.2.2)) p)
    (y : ℝ) :
    canonicalChannelMeasure N s lamD lamE
      {p : CanonicalChannelTuple N | p.1 = (fun n ↦ decide (n ∈ A)) ∧ g p ≤ y} =
      ENNReal.ofReal ((1 - s) ^ (N - A.card) * s ^ A.card) *
        canonicalChannelMeasure N s lamD lamE
          {p : CanonicalChannelTuple N |
            snrRatio (fun q ↦ q.2.1 (sel q.2.1 q.2.2))
              (fun q ↦ q.2.2 (sel q.2.1 q.2.2)) p ≤ y} := by
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlamE
  let Q := canonicalChannelMeasure N s lamD lamE
  let _ : IsProbabilityMeasure Q :=
    isProbabilityMeasure_canonicalChannelMeasure N K hs0 hs1 hlamD hlamE
  have hset_eq : {p : CanonicalChannelTuple N | p.1 = (fun n ↦ decide (n ∈ A)) ∧ g p ≤ y} =
      {p : CanonicalChannelTuple N | p.1 = (fun n ↦ decide (n ∈ A))} ∩
        {p : CanonicalChannelTuple N |
          snrRatio (fun q ↦ q.2.1 (sel q.2.1 q.2.2))
            (fun q ↦ q.2.2 (sel q.2.1 q.2.2)) p ≤ y} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hp1, hgp⟩
      exact ⟨hp1, hg_eq p hp1 ▸ hgp⟩
    · rintro ⟨hp1, hrp⟩
      exact ⟨hp1, (hg_eq p hp1).symm ▸ hrp⟩
  have hindep : IndepFun (fun p : CanonicalChannelTuple N ↦ p.1)
      (fun p : CanonicalChannelTuple N ↦ (p.2.1, p.2.2))
      ((Measure.pi fun _ : Fin N ↦ bernoulliBool s).prod
        ((Measure.pi fun _ : Fin N ↦ expMeasure lamD).prod
          (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.hypoexponentialMeasure lamE))) :=
    indepFun_prod measurable_id measurable_id
  let R23 : (Fin N → ℝ) × (Fin N → ℝ) → ℝ :=
    fun de ↦ snrRatio (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ q.1 (sel q.1 q.2))
      (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦ q.2 (sel q.1 q.2)) de
  have hR23 : Measurable R23 := by
    have hd : Measurable (fun de : (Fin N → ℝ) × (Fin N → ℝ) ↦ de.1 (sel de.1 de.2)) := by
      intro u hu
      have hpre : (fun de : (Fin N → ℝ) × (Fin N → ℝ) ↦ de.1 (sel de.1 de.2)) ⁻¹' u =
          ⋃ n : Fin N, ((fun de : (Fin N → ℝ) × (Fin N → ℝ) ↦ de.1 n) ⁻¹' u) ∩
            ((fun de : (Fin N → ℝ) × (Fin N → ℝ) ↦ sel de.1 de.2) ⁻¹' {n}) := by
        ext de; simp [eq_comm]
      rw [hpre]
      exact MeasurableSet.iUnion fun n ↦
        (((measurable_pi_apply n).comp measurable_fst) hu).inter
          (hsel_meas (measurableSet_singleton n))
    have he : Measurable (fun de : (Fin N → ℝ) × (Fin N → ℝ) ↦ de.2 (sel de.1 de.2)) := by
      intro u hu
      have hpre : (fun de : (Fin N → ℝ) × (Fin N → ℝ) ↦ de.2 (sel de.1 de.2)) ⁻¹' u =
          ⋃ n : Fin N, ((fun de : (Fin N → ℝ) × (Fin N → ℝ) ↦ de.2 n) ⁻¹' u) ∩
            ((fun de : (Fin N → ℝ) × (Fin N → ℝ) ↦ sel de.1 de.2) ⁻¹' {n}) := by
        ext de; simp [eq_comm]
      rw [hpre]
      exact MeasurableSet.iUnion fun n ↦
        (((measurable_pi_apply n).comp measurable_snd) hu).inter
          (hsel_meas (measurableSet_singleton n))
    exact (measurable_const.add hd).div (measurable_const.add he)
  have hpre1 : {p : CanonicalChannelTuple N | p.1 = (fun n ↦ decide (n ∈ A))} =
      (fun p : CanonicalChannelTuple N ↦ p.1) ⁻¹' {fun n ↦ decide (n ∈ A)} := rfl
  have hpre2 : {p : CanonicalChannelTuple N |
      snrRatio (fun q ↦ q.2.1 (sel q.2.1 q.2.2))
        (fun q ↦ q.2.2 (sel q.2.1 q.2.2)) p ≤ y} =
      (fun p : CanonicalChannelTuple N ↦ (p.2.1, p.2.2)) ⁻¹' (R23 ⁻¹' Iic y) := rfl
  rw [canonicalChannelMeasure, hset_eq, hpre1, hpre2, hindep.measure_inter_preimage_eq_mul _ _
    (measurableSet_singleton _) (hR23 measurableSet_Iic)]
  congr 1
  have hfst : (fun p : CanonicalChannelTuple N ↦ p.1) ⁻¹' {fun n ↦ decide (n ∈ A)} =
      Prod.fst ⁻¹' {fun n ↦ decide (n ∈ A)} := rfl
  rw [hfst, ← Measure.map_apply measurable_fst (measurableSet_singleton _),
    Measure.map_fst_prod, measure_univ, one_smul, measure_pi_bernoulliBool_eq_singleton hs0 hs1 A]

end Papers.arxiv_2212_13931
