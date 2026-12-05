module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v1),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.MinEsBka
public import Papers.arxiv_2212_13931.TtsBku
public import Papers.arxiv_2212_13931.TtsBka
public import Papers.arxiv_2212_13931.OtsCdf
public import Papers.arxiv_2212_13931.CanonicalSpace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Relations

/-!
# Minimum-SNR Densities and Unconditional Non-Vacuity Witnesses

This module proves the absolute-continuity / density characterizations corresponding to Lemma 1
(`\label{lemma1}`) and Lemma 2 (`\label{lemma2}`) of `arXiv:2212.13931v1`, together with an
unconditional non-degenerate witness inhabiting all Section II system-model hypotheses and
instantiating the closed-form secrecy outage probability formulas.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13931

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-! ### Private Measurability, Derivative, and Density Helpers -/

private lemma continuous_finset_inf' {N : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) :
    Continuous (fun e : Fin N → ℝ ↦ S.inf' hS e) := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s _ ih =>
    by_cases hs : s.Nonempty
    · have hfun : (fun e : Fin N → ℝ ↦ (insert a s).inf' hS e) =
          fun e ↦ min (e a) (s.inf' hs e) := by
        ext e
        exact Finset.inf'_insert hs e
      rw [hfun]
      exact (continuous_apply a).min (ih hs)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using continuous_apply a

private lemma aemeasurable_minEavesSnrBku {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {SE : Fin N → Ω → ℝ} (hSE : ∀ n, AEMeasurable (SE n) P) :
    AEMeasurable (minEavesSnrBku SE) P := by
  have hm : Measurable (fun e : Fin N → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty e) :=
    (continuous_finset_inf' Finset.univ Finset.univ_nonempty).measurable
  exact hm.comp_aemeasurable (aemeasurable_pi_iff.mpr hSE)

private lemma aemeasurable_minEavesSnrBka {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin N → Ω → Bool} {SE : Fin N → Ω → ℝ}
    (hB : ∀ n, AEMeasurable (B n) P) (hSE : ∀ n, AEMeasurable (SE n) P) :
    AEMeasurable (minEavesSnrBka B SE) P := by
  let b0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) → Bool := fun n q ↦ q.1 n
  let e0 : Fin N → (Fin N → Bool) × (Fin N → ℝ) → ℝ := fun n q ↦ q.2 n
  have hg_sum : minEavesSnrBka b0 e0 = fun q ↦
      ∑ A : Finset (Fin N),
        if q.1 = (fun n ↦ decide (n ∈ A)) then
          (if hA : A.Nonempty then A.inf' hA fun n ↦ e0 n q else 0)
        else 0 := by
    ext q
    have huniq := (activeTransmitters_eq_iff q.1 (activeTransmitters b0 q)).mp rfl
    rw [Finset.sum_eq_single (activeTransmitters b0 q)]
    · simp only [huniq, ↓reduceIte]
      rfl
    · intro A _ hne
      have hneq : q.1 ≠ fun n ↦ decide (n ∈ A) :=
        fun heq ↦ hne ((activeTransmitters_eq_iff q.1 A).mpr heq).symm
      simp [hneq]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hg_meas : Measurable (minEavesSnrBka b0 e0) := by
    rw [hg_sum]
    refine Finset.measurable_sum Finset.univ fun A _ ↦
      Measurable.ite (measurable_fst (measurableSet_singleton _)) ?_ measurable_const
    by_cases hA : A.Nonempty
    · simp only [hA, ↓reduceDIte]
      exact (continuous_finset_inf' A hA).measurable.comp measurable_snd
    · simp only [hA, ↓reduceDIte]
      exact measurable_const
  exact hg_meas.comp_aemeasurable
    ((aemeasurable_pi_iff.mpr hB).prodMk (aemeasurable_pi_iff.mpr hSE))

private lemma ae_nonneg_minEavesSnrBku {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {SE : Fin N → Ω → ℝ} {lamE : Fin K → ℝ}
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P) :
    ∀ᵐ ω ∂P, 0 ≤ minEavesSnrBku SE ω := by
  have hae : ∀ᵐ ω ∂P, ∀ n : Fin N, 0 < SE n ω := by
    rw [ae_all_iff]
    intro n
    have hpos : ∀ᵐ x ∂(P.map (SE n)), 0 < x := by
      rw [(hSE_law n).map_eq]
      exact TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE
    exact ae_of_ae_map (hSE_law n).aemeasurable hpos
  filter_upwards [hae] with ω hω
  rw [minEavesSnrBku_apply, Finset.le_inf'_iff]
  intro n _
  exact (hω n).le

private lemma ae_nonneg_minEavesSnrBka {N K : ℕ} [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin N → Ω → Bool} {SE : Fin N → Ω → ℝ}
    {lamE : Fin K → ℝ}
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P) :
    ∀ᵐ ω ∂P, 0 ≤ minEavesSnrBka B SE ω := by
  have hae : ∀ᵐ ω ∂P, ∀ n : Fin N, 0 < SE n ω := by
    rw [ae_all_iff]
    intro n
    have hpos : ∀ᵐ x ∂(P.map (SE n)), 0 < x := by
      rw [(hSE_law n).map_eq]
      exact TauCeti.Probability.ae_pos_hypoexponentialMeasure lamE
    exact ae_of_ae_map (hSE_law n).aemeasurable hpos
  filter_upwards [hae] with ω hω
  rw [minEavesSnrBka_apply]
  split_ifs with hS
  · rw [Finset.le_inf'_iff]
    intro n _
    exact (hω n).le
  · exact le_rfl

private lemma hasDerivAt_exp_mixture {ι : Type*} (M : Finset ι) (w rate : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 - ∑ i ∈ M, w i * Real.exp (-(rate i * u)))
      (∑ i ∈ M, w i * rate i * Real.exp (-(rate i * t))) t := by
  have hterm : ∀ i ∈ M,
      HasDerivAt (fun u : ℝ ↦ w i * Real.exp (-(rate i * u)))
        (-(w i * rate i * Real.exp (-(rate i * t)))) t := by
    intro i _
    have hlin : HasDerivAt (fun u : ℝ ↦ -(rate i * u)) (-rate i) t :=
      ((hasDerivAt_neg (rate i * t)).comp t ((hasDerivAt_id t).const_mul (rate i))).congr_deriv
        (by ring)
    have hexp := (Real.hasDerivAt_exp (-(rate i * t))).comp t hlin
    refine (hexp.const_mul (w i)).congr_deriv ?_
    ring
  have hsum := HasDerivAt.fun_sum hterm
  refine (hsum.const_sub (1 : ℝ)).congr_deriv ?_
  rw [Finset.sum_neg_distrib, neg_neg]

private lemma setLIntegral_Iic_ofReal_ite_nonneg {f F : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x, 0 ≤ x → 0 ≤ f x) (hF_deriv : ∀ t, HasDerivAt F (f t) t)
    {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x in Iic a, ENNReal.ofReal (if 0 ≤ x then f x else 0) = ENNReal.ofReal (F a - F 0) := by
  have hind_eq : Set.indicator (Iic a) (fun x ↦ ENNReal.ofReal (if 0 ≤ x then f x else 0)) =
      Set.indicator (Icc 0 a) (fun x ↦ ENNReal.ofReal (f x)) := by
    ext x
    by_cases hxa : x ≤ a <;> by_cases hx0 : 0 ≤ x <;>
      simp [Set.indicator, Set.mem_Iic, Set.mem_Icc, hxa, hx0]
  rw [← lintegral_indicator measurableSet_Iic, hind_eq,
    lintegral_indicator measurableSet_Icc]
  have hf_int : IntegrableOn f (Icc 0 a) := hf_cont.continuousOn.integrableOn_Icc
  have hf_nn : 0 ≤ᵐ[volume.restrict (Icc 0 a)] f := by
    change ∀ᵐ x ∂volume.restrict (Icc 0 a), 0 ≤ f x
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun x hx ↦ hf_nonneg x hx.1
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
      (hf_cont.intervalIntegrable 0 a)]

private lemma indepFun_canonicalBackhaul_B_SDSE (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k) :
    IndepFun (fun ω n ↦ canonicalBackhaulB N K n ω)
      (fun ω ↦ (fun n ↦ canonicalBackhaulSD N K n ω, fun n ↦ canonicalBackhaulSE N K n ω))
      (canonicalBackhaulMeasure N K s lamD lamE) := by
  let πE : (Fin N → Fin K → ℝ) → Fin N → ℝ := fun g n ↦ ∑ k : Fin K, g n k
  have hπE : Measurable πE :=
    Measurable.of_eval fun n ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_pi_apply k).comp (measurable_pi_apply n)
  have hB_eq : (fun ω : CanonicalBackhaulOmega N K ↦ fun n ↦ canonicalBackhaulB N K n ω) =
      id ∘ (fun ω ↦ ω.1) := rfl
  have hSDSE_eq : (fun ω : CanonicalBackhaulOmega N K ↦
      (fun n ↦ canonicalBackhaulSD N K n ω, fun n ↦ canonicalBackhaulSE N K n ω)) =
      (Prod.map id πE) ∘ (fun ω ↦ (ω.2.1, ω.2.2)) := rfl
  rw [hB_eq, hSDSE_eq]
  exact (indepFun_canonicalBackhaul_B_SD_SE N K hs0 hs1 hlamD hlamE).comp
    measurable_id (measurable_id.prodMap hπE)

private lemma indepFun_canonicalBackhaul_SD_BSE (N K : ℕ) {s lamD : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlamD : 0 < lamD) (hlamE : ∀ k, 0 < lamE k) :
    IndepFun (fun ω n ↦ canonicalBackhaulSD N K n ω)
      (fun ω ↦ (fun n ↦ canonicalBackhaulB N K n ω, fun n ↦ canonicalBackhaulSE N K n ω))
      (canonicalBackhaulMeasure N K s lamD lamE) := by
  let πE : (Fin N → Fin K → ℝ) → Fin N → ℝ := fun g n ↦ ∑ k : Fin K, g n k
  have hπE : Measurable πE :=
    Measurable.of_eval fun n ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_pi_apply k).comp (measurable_pi_apply n)
  have hSD_eq : (fun ω : CanonicalBackhaulOmega N K ↦ fun n ↦ canonicalBackhaulSD N K n ω) =
      id ∘ (fun ω ↦ ω.2.1) := rfl
  have hBSE_eq : (fun ω : CanonicalBackhaulOmega N K ↦
      (fun n ↦ canonicalBackhaulB N K n ω, fun n ↦ canonicalBackhaulSE N K n ω)) =
      (Prod.map id πE) ∘ (fun ω ↦ (ω.1, ω.2.2)) := rfl
  rw [hSD_eq, hBSE_eq]
  exact (indepFun_canonicalBackhaul_SD_B_SE N K hs0 hs1 hlamD hlamE).comp
    measurable_id (measurable_id.prodMap hπE)

/-! ### Density and Derivative Characterizations -/

/-- Derivative of the `MIN-ES-BKU` minimum eavesdropper SNR CDF on `(0, ∞)`, yielding the
closed-form probability density function. -/
theorem hasDerivAt_cdf_minEavesSnrBku {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {SE : Fin N → Ω → ℝ}
    {lamE : Fin K → ℝ} (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cdf (P.map (minEavesSnrBku SE)))
      (∑ i ∈ multiIndexSet K N,
        hypoMinWeight lamE i * tildeLamE lamE i * Real.exp (-(tildeLamE lamE i * x))) x := by
  have hd := hasDerivAt_exp_mixture (multiIndexSet K N) (hypoMinWeight lamE) (tildeLamE lamE) x
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact cdf_minEavesSnrBku_eq hlamE_pos hlamE_inj hSE_indep hSE_law (le_of_lt ht)

/-- Absolute-continuity / density representation of the pushforward law of
`minEavesSnrBku SE` relative to Lebesgue measure on `ℝ`. -/
theorem map_minEavesSnrBku_eq_withDensity {N K : ℕ} [NeZero N] [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {SE : Fin N → Ω → ℝ}
    {lamE : Fin K → ℝ} (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P) :
    P.map (minEavesSnrBku SE) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (if 0 ≤ x then
          ∑ i ∈ multiIndexSet K N,
            hypoMinWeight lamE i * tildeLamE lamE i * Real.exp (-(tildeLamE lamE i * x))
        else 0)) := by
  let μ := P.map (minEavesSnrBku SE)
  have hmeas : AEMeasurable (minEavesSnrBku SE) P :=
    aemeasurable_minEavesSnrBku fun n ↦ (hSE_law n).aemeasurable
  let _ : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let g1 : ℝ → ℝ := fun x ↦
    ∑ i ∈ multiIndexSet K N,
      hypoMinWeight lamE i * tildeLamE lamE i * Real.exp (-(tildeLamE lamE i * x))
  let F1 : ℝ → ℝ := fun x ↦
    1 - ∑ i ∈ multiIndexSet K N, hypoMinWeight lamE i * Real.exp (-(tildeLamE lamE i * x))
  have hg1_cont : Continuous g1 := by fun_prop
  have hg1_nonneg_pos : ∀ t : ℝ, 0 < t → 0 ≤ g1 t := fun t ht ↦ by
    have hd := hasDerivAt_cdf_minEavesSnrBku hlamE_pos hlamE_inj hSE_indep hSE_law ht
    dsimp only [g1]
    rw [← hd.deriv]
    exact (monotone_cdf μ).deriv_nonneg
  have hg1_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g1 x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · have htend : Tendsto g1 (𝓝[>] 0) (𝓝 (g1 0)) :=
        hg1_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ hg1_nonneg_pos t ht)
    · exact hg1_nonneg_pos x hpos
  have hF1_deriv : ∀ t : ℝ, HasDerivAt F1 (g1 t) t :=
    fun t ↦ hasDerivAt_exp_mixture (multiIndexSet K N) (hypoMinWeight lamE) (tildeLamE lamE) t
  have hF1_zero : F1 0 = 0 := by
    simp only [F1, mul_zero, neg_zero, Real.exp_zero, mul_one,
      sum_hypoMinWeight_eq_one hlamE_pos hlamE_inj N, sub_self]
  refine Measure.ext_of_Iic' μ _ (fun a ↦ measure_ne_top μ _) fun a ↦ ?_
  rw [withDensity_apply _ measurableSet_Iic]
  by_cases ha : 0 ≤ a
  · have hμa : μ (Iic a) = ENNReal.ofReal (F1 a) := by
      dsimp only [F1]
      rw [← cdf_minEavesSnrBku_eq hlamE_pos hlamE_inj hSE_indep hSE_law ha, cdf_eq_real,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [hμa, setLIntegral_Iic_ofReal_ite_nonneg hg1_cont hg1_nonneg hF1_deriv ha, hF1_zero,
      sub_zero]
  · have ha_lt : a < 0 := not_le.mp ha
    have hμa : μ (Iic a) = 0 := by
      rw [Measure.map_apply_of_aemeasurable hmeas measurableSet_Iic]
      refine measure_mono_null (fun ω hω ↦ ?_)
        (ae_iff.mp (ae_nonneg_minEavesSnrBku hSE_law))
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, not_le] at hω ⊢
      exact lt_of_le_of_lt hω ha_lt
    have hrhs : ∫⁻ x in Iic a, ENNReal.ofReal (if 0 ≤ x then g1 x else 0) = 0 := by
      have hzero : ∫⁻ _ in Iic a, (0 : ENNReal) = 0 := lintegral_zero
      refine (setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_).trans hzero
      have hx_not : ¬(0 ≤ x) := not_le.mpr (lt_of_le_of_lt hx ha_lt)
      simp [hx_not]
    rw [hμa, hrhs]

/-- Derivative of the `MIN-ES-BKA` effective minimum eavesdropper SNR CDF on `(0, ∞)`, yielding
the continuous part of the mixed discrete-continuous density. -/
theorem hasDerivAt_cdf_minEavesSnrBka {N K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool} {SE : Fin N → Ω → ℝ}
    {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SE : IndepFun (fun ω n ↦ B n ω) (fun ω n ↦ SE n ω) P)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cdf (P.map (minEavesSnrBka B SE)))
      (∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          hypoMinWeight lamE i * tildeLamE lamE i * Real.exp (-(tildeLamE lamE i * x))) x := by
  let F2 : ℝ → ℝ := fun u ↦
    (1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
        (1 - ∑ i ∈ multiIndexSet K n, hypoMinWeight lamE i * Real.exp (-(tildeLamE lamE i * u)))
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      HasDerivAt
        (fun u : ℝ ↦ (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (1 - ∑ i ∈ multiIndexSet K n,
            hypoMinWeight lamE i * Real.exp (-(tildeLamE lamE i * u))))
        (∑ i ∈ multiIndexSet K n,
          (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
            hypoMinWeight lamE i * tildeLamE lamE i * Real.exp (-(tildeLamE lamE i * x))) x := by
    intro n _
    have hinner := hasDerivAt_exp_mixture (multiIndexSet K n) (hypoMinWeight lamE)
      (tildeLamE lamE) x
    have hmul := hinner.const_mul ((Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n)
    refine hmul.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hF2 : HasDerivAt F2
      (∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          hypoMinWeight lamE i * tildeLamE lamE i * Real.exp (-(tildeLamE lamE i * x))) x :=
    (HasDerivAt.fun_sum hterm).const_add ((1 - s) ^ N)
  refine hF2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact cdf_minEavesSnrBka_eq hs0 hs1 hlamE_pos hlamE_inj hB_indep hB_law hSE_indep hSE_law hB_SE
    (le_of_lt ht)

/-- Mixed discrete-continuous distribution of `minEavesSnrBka B SE`, consisting of a point mass
of weight `(1 - s) ^ N` at `0` plus an absolutely continuous Lebesgue density on `[0, ∞)`. -/
theorem map_minEavesSnrBka_eq_dirac_add_withDensity {N K : ℕ} [NeZero K] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin N → Ω → Bool}
    {SE : Fin N → Ω → ℝ} {s : ℝ} {lamE : Fin K → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlamE_pos : ∀ k, 0 < lamE k) (hlamE_inj : Function.Injective lamE)
    (hB_indep : iIndepFun B P) (hB_law : ∀ n, HasLaw (B n) (bernoulliBool s) P)
    (hSE_indep : iIndepFun SE P)
    (hSE_law : ∀ n, HasLaw (SE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P)
    (hB_SE : IndepFun (fun ω n ↦ B n ω) (fun ω n ↦ SE n ω) P) :
    P.map (minEavesSnrBka B SE) =
      ENNReal.ofReal ((1 - s) ^ N) • Measure.dirac 0 +
        volume.withDensity (fun x ↦ ENNReal.ofReal
          (if 0 ≤ x then
            ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
              (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
                hypoMinWeight lamE i * tildeLamE lamE i * Real.exp (-(tildeLamE lamE i * x))
          else 0)) := by
  let μ := P.map (minEavesSnrBka B SE)
  have hmeas : AEMeasurable (minEavesSnrBka B SE) P :=
    aemeasurable_minEavesSnrBka (fun n ↦ (hB_law n).aemeasurable) (fun n ↦ (hSE_law n).aemeasurable)
  let _ : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let g2 : ℝ → ℝ := fun x ↦
    ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ multiIndexSet K n,
      (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
        hypoMinWeight lamE i * tildeLamE lamE i * Real.exp (-(tildeLamE lamE i * x))
  let F2 : ℝ → ℝ := fun x ↦
    (1 - s) ^ N + ∑ n ∈ Finset.Icc 1 N,
      (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
        (1 - ∑ i ∈ multiIndexSet K n, hypoMinWeight lamE i * Real.exp (-(tildeLamE lamE i * x)))
  have hg2_cont : Continuous g2 := by fun_prop
  have hg2_nonneg_pos : ∀ t : ℝ, 0 < t → 0 ≤ g2 t := fun t ht ↦ by
    have hd := hasDerivAt_cdf_minEavesSnrBka hs0 hs1 hlamE_pos hlamE_inj hB_indep hB_law
      hSE_indep hSE_law hB_SE ht
    dsimp only [g2]
    rw [← hd.deriv]
    exact (monotone_cdf μ).deriv_nonneg
  have hg2_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g2 x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · have htend : Tendsto g2 (𝓝[>] 0) (𝓝 (g2 0)) :=
        hg2_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ hg2_nonneg_pos t ht)
    · exact hg2_nonneg_pos x hpos
  have hF2_deriv : ∀ t : ℝ, HasDerivAt F2 (g2 t) t := fun t ↦ by
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        HasDerivAt
          (fun u : ℝ ↦ (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
            (1 - ∑ i ∈ multiIndexSet K n,
              hypoMinWeight lamE i * Real.exp (-(tildeLamE lamE i * u))))
          (∑ i ∈ multiIndexSet K n,
            (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
              hypoMinWeight lamE i * tildeLamE lamE i * Real.exp (-(tildeLamE lamE i * t))) t := by
      intro n _
      have hinner := hasDerivAt_exp_mixture (multiIndexSet K n) (hypoMinWeight lamE)
        (tildeLamE lamE) t
      refine (hinner.const_mul ((Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n)).congr_deriv ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    exact (HasDerivAt.fun_sum hterm).const_add ((1 - s) ^ N)
  have hF2_zero : F2 0 = (1 - s) ^ N := by
    simp only [F2, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hzero : ∀ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (1 - s) ^ (N - n) * s ^ n *
          (1 - ∑ i ∈ multiIndexSet K n, hypoMinWeight lamE i) = 0 := fun n _ ↦ by
      rw [sum_hypoMinWeight_eq_one hlamE_pos hlamE_inj n, sub_self, mul_zero]
    rw [Finset.sum_eq_zero hzero, add_zero]
  refine Measure.ext_of_Iic' μ _ (fun a ↦ measure_ne_top μ _) fun a ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_Iic]
  by_cases ha : 0 ≤ a
  · have hμa : μ (Iic a) = ENNReal.ofReal (F2 a) := by
      dsimp only [F2]
      rw [← cdf_minEavesSnrBka_eq hs0 hs1 hlamE_pos hlamE_inj hB_indep hB_law hSE_indep hSE_law
        hB_SE ha, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    have hdir : Measure.dirac (0 : ℝ) (Iic a) = 1 :=
      Measure.dirac_apply_of_mem (Set.mem_Iic.mpr ha)
    have hsub_nn : 0 ≤ F2 a - (1 - s) ^ N := by
      have hpos_int : 0 ≤ ∫ x in Icc 0 a, g2 x :=
        setIntegral_nonneg measurableSet_Icc fun x hx ↦ hg2_nonneg x hx.1
      have heq_int : ∫ x in Icc 0 a, g2 x = F2 a - (1 - s) ^ N := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF2_deriv t)
            (hg2_cont.intervalIntegrable 0 a), hF2_zero]
      linarith
    have hpow_nn : 0 ≤ (1 - s) ^ N := pow_nonneg (sub_nonneg.mpr hs1) N
    rw [hμa, hdir, mul_one, setLIntegral_Iic_ofReal_ite_nonneg hg2_cont hg2_nonneg hF2_deriv ha,
      hF2_zero, ← ENNReal.ofReal_add hpow_nn hsub_nn, add_sub_cancel]
  · have ha_lt : a < 0 := not_le.mp ha
    have hμa : μ (Iic a) = 0 := by
      rw [Measure.map_apply_of_aemeasurable hmeas measurableSet_Iic]
      refine measure_mono_null (fun ω hω ↦ ?_)
        (ae_iff.mp (ae_nonneg_minEavesSnrBka (B := B) hSE_law))
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, not_le] at hω ⊢
      exact lt_of_le_of_lt hω ha_lt
    have hdir : Measure.dirac (0 : ℝ) (Iic a) = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem ha]
    have hrhs : ∫⁻ x in Iic a, ENNReal.ofReal (if 0 ≤ x then g2 x else 0) = 0 := by
      have hzero : ∫⁻ _ in Iic a, (0 : ENNReal) = 0 := lintegral_zero
      refine (setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_).trans hzero
      have hx_not : ¬(0 ≤ x) := not_le.mpr (lt_of_le_of_lt hx ha_lt)
      simp [hx_not]
    rw [hμa, hdir, mul_zero, hrhs, zero_add]

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate witness on `CanonicalBackhaulOmega 2 3` showing that all
system-model parameter constraints, marginal laws, coordinatewise independence, and mutual
independence hypotheses across `(B, SD, SE)` hold simultaneously for $N = 2$, $K = 3$,
$s = 4/5$, $\lambda_{\mathrm{D}} = 1/10$, and $\lambda_{\mathrm{E}} = (1/4, 1/8, 1/20)$. -/
theorem nonvacuity_channel_model :
    IsProbabilityMeasure
        (canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) ![1 / 4, 1 / 8, 1 / 20]) ∧
      ((0 : ℝ) ≤ 4 / 5 ∧ (4 / 5 : ℝ) ≤ 1) ∧
      (0 : ℝ) < 1 / 10 ∧
      (∀ k : Fin 3, 0 < (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) k) ∧
      Function.Injective (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) ∧
      iIndepFun (canonicalBackhaulB 2 3)
        (canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) ![1 / 4, 1 / 8, 1 / 20]) ∧
      (∀ n : Fin 2, HasLaw (canonicalBackhaulB 2 3 n) (bernoulliBool (4 / 5))
        (canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) ![1 / 4, 1 / 8, 1 / 20])) ∧
      iIndepFun (canonicalBackhaulSD 2 3)
        (canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) ![1 / 4, 1 / 8, 1 / 20]) ∧
      (∀ n : Fin 2, HasLaw (canonicalBackhaulSD 2 3 n) (expMeasure (1 / 10))
        (canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) ![1 / 4, 1 / 8, 1 / 20])) ∧
      iIndepFun (canonicalBackhaulSE 2 3)
        (canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) ![1 / 4, 1 / 8, 1 / 20]) ∧
      (∀ n : Fin 2, HasLaw (canonicalBackhaulSE 2 3 n)
        (TauCeti.Probability.hypoexponentialMeasure (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ))
        (canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) ![1 / 4, 1 / 8, 1 / 20])) ∧
      IndepFun (fun ω n ↦ canonicalBackhaulB 2 3 n ω)
        (fun ω ↦ (fun n ↦ canonicalBackhaulSD 2 3 n ω, fun n ↦ canonicalBackhaulSE 2 3 n ω))
        (canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) ![1 / 4, 1 / 8, 1 / 20]) ∧
      IndepFun (fun ω n ↦ canonicalBackhaulSD 2 3 n ω)
        (fun ω ↦ (fun n ↦ canonicalBackhaulB 2 3 n ω, fun n ↦ canonicalBackhaulSE 2 3 n ω))
        (canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) ![1 / 4, 1 / 8, 1 / 20]) := by
  have hs0 : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have hs1 : (4 / 5 : ℝ) ≤ 1 := by norm_num
  have hlamD : (0 : ℝ) < 1 / 10 := by norm_num
  have hlamE_pos : ∀ k : Fin 3, 0 < (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) k := fun k ↦ by
    fin_cases k <;> norm_num
  have hlamE_inj : Function.Injective (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  exact ⟨isProbabilityMeasure_canonicalBackhaulMeasure 2 3 hs0 hs1 hlamD hlamE_pos,
    ⟨hs0, hs1⟩, hlamD, hlamE_pos, hlamE_inj,
    iIndepFun_canonicalBackhaulB 2 3 hs0 hs1 hlamD hlamE_pos,
    hasLaw_canonicalBackhaulB 2 3 hs0 hs1 hlamD hlamE_pos,
    iIndepFun_canonicalBackhaulSD 2 3 hs0 hs1 hlamD hlamE_pos,
    hasLaw_canonicalBackhaulSD 2 3 hs0 hs1 hlamD hlamE_pos,
    iIndepFun_canonicalBackhaulSE 2 3 hs0 hs1 hlamD hlamE_pos,
    hasLaw_canonicalBackhaulSE 2 3 hs0 hs1 hlamD hlamE_pos,
    indepFun_canonicalBackhaul_B_SDSE 2 3 hs0 hs1 hlamD hlamE_pos,
    indepFun_canonicalBackhaul_SD_BSE 2 3 hs0 hs1 hlamD hlamE_pos⟩

/-- Unconditional instantiation of the closed-form secrecy outage probability identities
`sop_minEsBku_eq`, `sop_ttsBku_eq`, and `sop_otsBku_eq` on `CanonicalBackhaulOmega 2 3` at
threshold rate $1$ bpcu. -/
theorem nonvacuity_sop_witness :
    sop (canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) ![1 / 4, 1 / 8, 1 / 20])
        (snrRatioMinEsBku (canonicalBackhaulB 2 3) (canonicalBackhaulSD 2 3)
          (canonicalBackhaulSE 2 3)) 1 =
      1 - ∑ i ∈ multiIndexSet 3 2,
        hypoMinWeight (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) i *
          ((4 / 5 : ℝ) * tildeLamE (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) i *
            Real.exp (-((1 / 10 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) - 1))) /
            ((2 : ℝ) ^ (1 : ℝ) * (1 / 10 : ℝ) +
              tildeLamE (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) i)) ∧
    sop (canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) ![1 / 4, 1 / 8, 1 / 20])
        (snrRatioTtsBku (canonicalBackhaulB 2 3) (canonicalBackhaulSD 2 3)
          (canonicalBackhaulSE 2 3)) 1 =
      1 - ∑ n ∈ Finset.Icc 1 2, ∑ k : Fin 3,
        (Nat.choose 2 n : ℝ) *
          ((-1 : ℝ) ^ (n + 1) * (4 / 5 : ℝ) *
            hypoDistinctPDFWeight (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) k *
            Real.exp (-(n * (1 / 10 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) - 1))) /
            (n * (2 : ℝ) ^ (1 : ℝ) * (1 / 10 : ℝ) +
              (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) k)) ∧
    sop (canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) ![1 / 4, 1 / 8, 1 / 20])
        (snrRatioOtsBku (canonicalBackhaulB 2 3) (canonicalBackhaulSD 2 3)
          (canonicalBackhaulSE 2 3)) 1 =
      1 - (4 / 5 : ℝ) * ∑ n ∈ Finset.Icc 1 2,
        (Nat.choose 2 n : ℝ) * (-1 : ℝ) ^ (n + 1) *
        (∑ k : Fin 3,
          hypoDistinctPDFWeight (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) k *
            Real.exp (-((1 / 10 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) - 1))) /
            ((1 / 10 : ℝ) * (2 : ℝ) ^ (1 : ℝ) +
              (![1 / 4, 1 / 8, 1 / 20] : Fin 3 → ℝ) k)) ^ n := by
  obtain ⟨hprob, ⟨hs0, hs1⟩, hlamD, hlamE_pos, hlamE_inj,
    hB_indep, hB_law, hSD_indep, hSD_law, hSE_indep, hSE_law, hB_SDSE, hSD_BSE⟩ :=
    nonvacuity_channel_model
  let _ := hprob
  exact ⟨sop_minEsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law
      hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE zero_le_one,
    sop_ttsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law
      hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE zero_le_one,
    sop_otsBku_eq hs0 hs1 hlamD hlamE_pos hlamE_inj hB_indep hB_law
      hSD_indep hSD_law hSE_indep hSE_law hB_SDSE hSD_BSE zero_le_one⟩

/-- Unconditional strict non-degeneracy of the `MIN-ES-BKU` secrecy outage probability on the
concrete witness space: $0 < \mathcal{P}_{\mathrm{out}}(1) < 1$. -/
theorem nonvacuity_sop_minEsBku_pos :
    0 < sop (canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) ![1 / 4, 1 / 8, 1 / 20])
        (snrRatioMinEsBku (canonicalBackhaulB 2 3) (canonicalBackhaulSD 2 3)
          (canonicalBackhaulSE 2 3)) 1 ∧
      sop (canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) ![1 / 4, 1 / 8, 1 / 20])
        (snrRatioMinEsBku (canonicalBackhaulB 2 3) (canonicalBackhaulSD 2 3)
          (canonicalBackhaulSE 2 3)) 1 < 1 := by
  let lamE : Fin 3 → ℝ := ![1 / 4, 1 / 8, 1 / 20]
  let P := canonicalBackhaulMeasure 2 3 (4 / 5) (1 / 10) lamE
  let B := canonicalBackhaulB 2 3
  let SD := canonicalBackhaulSD 2 3
  let SE := canonicalBackhaulSE 2 3
  obtain ⟨hprob, ⟨hs0, hs1⟩, hlamD, hlamE_pos, _, _, _, _, _, _, _, _, _⟩ :=
    nonvacuity_channel_model
  let _ : IsProbabilityMeasure P := hprob
  let _ := isProbabilityMeasure_bernoulliBool hs0 hs1
  let _ := isProbabilityMeasure_expMeasure hlamD
  let _ := fun k : Fin 3 ↦ isProbabilityMeasure_expMeasure (hlamE_pos k)
  constructor
  · let E0 : Set (CanonicalBackhaulOmega 2 3) :=
      Prod.fst ⁻¹' {fun n : Fin 2 ↦ decide (n ∈ (∅ : Finset (Fin 2)))}
    have hE0_sub : E0 ⊆ {ω | secrecyRate (snrRatioMinEsBku B SD SE) ω ≤ 1} := by
      intro ω hω
      have hfalse : ∀ n : Fin 2, B n ω = false := fun n ↦ congrFun hω n
      have hrat : snrRatioMinEsBku B SD SE ω = 1 := by
        simp only [snrRatioMinEsBku_apply, gatedSnrRatio_apply, hfalse]
        simp
      simp only [Set.mem_ofPred_eq, secrecyRate_apply, hrat, Real.logb_one, max_self]
      exact zero_le_one
    have hE0_meas : P E0 = ENNReal.ofReal ((1 - (4 / 5 : ℝ)) ^ 2) := by
      dsimp only [E0, P]
      rw [canonicalBackhaulMeasure_def,
        ← Measure.map_apply measurable_fst (measurableSet_singleton _),
        Measure.map_fst_prod, measure_univ, one_smul,
        measure_pi_bernoulliBool_eq_singleton hs0 hs1 (∅ : Finset (Fin 2))]
      simp
    have hE0_real : (0 : ℝ) < P.real E0 := by
      rw [measureReal_def, hE0_meas, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have hE0_le : P.real E0 ≤ sop P (snrRatioMinEsBku B SD SE) 1 := by
      rw [sop_def]
      exact measureReal_mono hE0_sub
    exact lt_of_lt_of_le hE0_real hE0_le
  · let S1 : Set (Fin 2 → Bool) := {fun _ : Fin 2 ↦ true}
    let S2 : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Ioi (5 : ℝ)
    let S3 : Set (Fin 2 → Fin 3 → ℝ) :=
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Ioo (0 : ℝ) (1 / 4)
    let E1 : Set (CanonicalBackhaulOmega 2 3) := S1 ×ˢ (S2 ×ˢ S3)
    have hS1_meas : MeasurableSet S1 := measurableSet_singleton _
    have hS2_meas : MeasurableSet S2 := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    have hS3_meas : MeasurableSet S3 :=
      MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hE1_meas : MeasurableSet E1 := hS1_meas.prod (hS2_meas.prod hS3_meas)
    have hE1_sub : E1 ⊆ {ω | secrecyRate (snrRatioMinEsBku B SD SE) ω ≤ 1}ᶜ := by
      rintro ω ⟨hω1, hω2, hω3⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      have htrue : ∀ n : Fin 2, B n ω = true := fun n ↦ congrFun hω1 n
      have hD_gt : ∀ n : Fin 2, 5 < SD n ω := fun n ↦ hω2 n (Set.mem_univ n)
      have hE_lt : ∀ n : Fin 2, SE n ω < 3 / 4 := fun n ↦ by
        have hSE_eq : SE n ω = ∑ k : Fin 3, ω.2.2 n k := rfl
        have hlt : ∀ k : Fin 3, ω.2.2 n k < 1 / 4 := fun k ↦
          (hω3 n (Set.mem_univ n) k (Set.mem_univ k)).2
        have hsum : ∑ k : Fin 3, ω.2.2 n k < ∑ _k : Fin 3, (1 / 4 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hlt k
        rw [hSE_eq]
        exact lt_of_lt_of_eq hsum (by norm_num)
      have hE_pos : ∀ n : Fin 2, 0 < SE n ω := fun n ↦ by
        have hSE_eq : SE n ω = ∑ k : Fin 3, ω.2.2 n k := rfl
        have hpos : ∀ k : Fin 3, 0 < ω.2.2 n k := fun k ↦
          (hω3 n (Set.mem_univ n) k (Set.mem_univ k)).1
        rw [hSE_eq]
        exact Finset.sum_pos (fun k _ ↦ hpos k) Finset.univ_nonempty
      let nStar := argMinFin fun n ↦ SE n ω
      have hrat_gt : (2 : ℝ) < snrRatioMinEsBku B SD SE ω := by
        simp only [snrRatioMinEsBku_apply, gatedSnrRatio_apply]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (htrue _) h]
        have hnum : (6 : ℝ) < 1 + SD nStar ω := by linarith [hD_gt nStar]
        have hden_pos : 0 < 1 + SE nStar ω := by linarith [hE_pos nStar]
        have hden_lt : 1 + SE nStar ω < 7 / 4 := by linarith [hE_lt nStar]
        change (2 : ℝ) < (1 + SD nStar ω) / (1 + SE nStar ω)
        rw [lt_div_iff₀ hden_pos]
        linarith
      have hlog_gt : 1 < Real.logb 2 (snrRatioMinEsBku B SD SE ω) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by linarith), Real.rpow_one]
        exact hrat_gt
      exact lt_of_lt_of_le hlog_gt (le_max_left _ 0)
    have hE1_pos : 0 < P E1 := by
      have hP_prod : P E1 =
          (Measure.pi fun _ : Fin 2 ↦ bernoulliBool (4 / 5)) S1 *
            ((Measure.pi fun _ : Fin 2 ↦ expMeasure (1 / 10)) S2 *
              (Measure.pi fun _ : Fin 2 ↦ Measure.pi fun k : Fin 3 ↦ expMeasure (lamE k)) S3) := by
        dsimp only [E1, P]
        rw [canonicalBackhaulMeasure_def, Measure.prod_prod, Measure.prod_prod]
      have h1 : 0 < (Measure.pi fun _ : Fin 2 ↦ bernoulliBool (4 / 5)) S1 := by
        have hS1_eq : S1 = {fun n : Fin 2 ↦ decide (n ∈ (Finset.univ : Finset (Fin 2)))} := by
          ext b; simp [S1]
        rw [hS1_eq, measure_pi_bernoulliBool_eq_singleton hs0 hs1 (Finset.univ : Finset (Fin 2))]
        simp only [Finset.card_univ, Fintype.card_fin]
        norm_num
      have h2 : 0 < (Measure.pi fun _ : Fin 2 ↦ expMeasure (1 / 10)) S2 := by
        dsimp only [S2]
        rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          TauCeti.Probability.measure_Ioi_expMeasure hlamD 5]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 5) h]
        have hexp : 0 < ENNReal.ofReal (Real.exp (-((1 / 10 : ℝ) * 5))) :=
          ENNReal.ofReal_pos.mpr (Real.exp_pos _)
        rw [pos_iff_ne_zero]
        exact pow_ne_zero 2 hexp.ne'
      have hIoo_pos : ∀ k : Fin 3, 0 < expMeasure (lamE k) (Ioo (0 : ℝ) (1 / 4)) := fun k ↦ by
        have hIoi : Ioc (0 : ℝ) (1 / 4) ∪ Ioi (1 / 4) = Ioi (0 : ℝ) :=
          Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
        have hle : expMeasure (lamE k) (Ioi (1 / 4)) < expMeasure (lamE k) (Ioi (0 : ℝ)) := by
          rw [TauCeti.Probability.measure_Ioi_expMeasure (hlamE_pos k) (1 / 4),
            TauCeti.Probability.measure_Ioi_expMeasure (hlamE_pos k) 0]
          simp only [show (0 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte, le_rfl, mul_zero, neg_zero,
            Real.exp_zero, ENNReal.ofReal_one]
          rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one,
            Real.exp_lt_one_iff, neg_lt_zero]
          exact mul_pos (hlamE_pos k) (by norm_num)
        have hIoc_pos : 0 < expMeasure (lamE k) (Ioc (0 : ℝ) (1 / 4)) := by
          by_contra h0
          rw [not_lt, nonpos_iff_eq_zero] at h0
          have hsub : expMeasure (lamE k) (Ioi (0 : ℝ)) ≤ expMeasure (lamE k) (Ioi (1 / 4)) := by
            calc expMeasure (lamE k) (Ioi (0 : ℝ))
                = expMeasure (lamE k) (Ioc 0 (1 / 4) ∪ Ioi (1 / 4)) := by rw [hIoi]
              _ ≤ expMeasure (lamE k) (Ioc 0 (1 / 4)) + expMeasure (lamE k) (Ioi (1 / 4)) :=
                  measure_union_le _ _
              _ = expMeasure (lamE k) (Ioi (1 / 4)) := by rw [h0, zero_add]
          exact (not_le_of_gt hle) hsub
        have hIoo_eq : expMeasure (lamE k) (Ioo (0 : ℝ) (1 / 4)) =
            expMeasure (lamE k) (Ioc (0 : ℝ) (1 / 4)) := by
          have hunion : Ioo (0 : ℝ) (1 / 4) ∪ {(1 / 4 : ℝ)} = Ioc (0 : ℝ) (1 / 4) :=
            Set.Ioo_union_right (by norm_num)
          rw [← hunion,
            measure_union (Set.disjoint_singleton_right.mpr
                (fun h ↦ lt_irrefl _ (Set.mem_Ioo.mp h).2))
              (measurableSet_singleton _), measure_singleton, add_zero]
        rwa [hIoo_eq]
      have h3 : 0 <
          (Measure.pi fun _ : Fin 2 ↦ Measure.pi fun k : Fin 3 ↦ expMeasure (lamE k)) S3 := by
        dsimp only [S3]
        rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
        intro _ _
        rw [Measure.pi_pi, Finset.prod_ne_zero_iff]
        exact fun k _ ↦ (hIoo_pos k).ne'
      rw [hP_prod]
      exact ENNReal.mul_pos h1.ne' (ENNReal.mul_pos h2.ne' h3.ne').ne'
    have hsub_compl : {ω | secrecyRate (snrRatioMinEsBku B SD SE) ω ≤ 1} ⊆ E1ᶜ :=
      Set.subset_compl_comm.mp hE1_sub
    have hP_lt : P {ω | secrecyRate (snrRatioMinEsBku B SD SE) ω ≤ 1} < 1 := by
      have hle : P {ω | secrecyRate (snrRatioMinEsBku B SD SE) ω ≤ 1} ≤ P E1ᶜ :=
        measure_mono hsub_compl
      have hcompl_eq : P E1ᶜ = 1 - P E1 := by
        rw [measure_compl hE1_meas (measure_ne_top P E1), measure_univ]
      rw [hcompl_eq] at hle
      exact lt_of_le_of_lt hle (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hE1_pos.ne')
    rw [sop_def, measureReal_def, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.one_ne_top).mpr hP_lt

end Papers.arxiv_2212_13931
