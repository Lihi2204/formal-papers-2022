module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pearce, Elena A. Erosheva, "On the
   validity of bootstrap uncertainty estimates in the Mallows-Binomial model", arXiv:2206.12365,
   https://arxiv.org/abs/2206.12365. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Resampling.BootstrapCLT
public import Papers.arxiv_2206_12365.DispersionLAN
public import Papers.arxiv_2206_12365.QualityLAN

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Coordinate-Wise Local Asymptotic Normality and Nonparametric Bootstrap Validity

Formalizes Sections 3.3 and 4 of Pearce and Erosheva (2022), *On the validity of bootstrap
uncertainty estimates in the Mallows-Binomial model*, `arXiv:2206.12365`, in Lean with standard
axioms (`ms.tex`, §3.3 lines 172--175, §4 lines 176--181):
- `canonicalMLE_coordinatewiseLAN`: strong consistency, eventual constancy of
  $\pi_{\hat{p}} = \pi_{p_0}$ almost surely and in probability, and coordinate-wise LAN.
- `bootCanonicalMLE`, `measurable_bootCanonicalMLE`, `bootCanonicalMLE_mem_paramBox`,
  `ae_tendsto_kolmogorovCdfDist_bootstrap_canonicalMLE_{fst,snd}`,
  `tendstoInMeasure_kolmogorovCdfDist_bootstrap_canonicalMLE_{fst,snd}`: nonparametric bootstrap MLE
  and almost-sure / in-probability Kolmogorov-distance validity.
- `tendsto_measureReal_mem_Icc_bootstrap_{percentile,basic}CI_canonicalMLE_{fst,snd}`,
  `eventually_measureReal_mem_hypercube_bootstrap_{percentile,basic}CI_ge`,
  `liminf_measureReal_mem_hypercube_bootstrap_{percentile,basic}CI`,
  `jointBootstrap_fin3_witness`: marginal CI coverage, $(J + 1)$-dimensional hypercube coverage
  lower bound $1 - (J + 1)\alpha$, and `Fin 3`, `M = 2` intended-domain witness.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_12365

/-! ### 1. Coordinate-Wise Local Asymptotic Normality of $(\hat{p}, \hat{\theta})$ (§3.3) -/

section JointCoordinatewiseLAN

private lemma measureReal_compl_eq_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) :
    P.real sᶜ = 1 - P.real s := by
  have h1 := measureReal_add_measureReal_compl (μ := P) hs; rw [probReal_univ] at h1; linarith

private lemma tendsto_measureReal_of_ae_eventually {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω}
    (hE_meas : ∀ I : ℕ, MeasurableSet (E I)) (hae : ∀ᵐ ω ∂P, ∀ᶠ I in atTop, ω ∈ E I) :
    Tendsto (fun I ↦ P.real (E I)) atTop (𝓝 1) := by
  let B : ℕ → Set Ω := fun I ↦ ⋃ (k : ℕ) (_ : I ≤ k), (E k)ᶜ
  have hB_anti : Antitone B := fun _ _ hle _ hω ↦
    let ⟨k, hk, hm⟩ := Set.mem_iUnion₂.mp hω; Set.mem_iUnion₂.mpr ⟨k, hle.trans hk, hm⟩
  have hB_inter : (⋂ I, B I) ⊆ {ω | ∀ᶠ I in atTop, ω ∈ E I}ᶜ := fun ω hω hev ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    rcases Set.mem_iUnion₂.mp (Set.mem_iInter.mp hω N) with ⟨k, hk, hnot⟩; exact hnot (hN k hk)
  have htend_enn : Tendsto (fun I ↦ P (B I)) atTop (𝓝 0) := by
    rw [← measure_mono_null hB_inter hae]
    exact tendsto_measure_iInter_atTop (fun _ ↦ (MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ (hE_meas k).compl).nullMeasurableSet)
      hB_anti ⟨0, measure_ne_top P (B 0)⟩
  have hEc_lim : Tendsto (fun I ↦ P.real (E I)ᶜ) atTop (𝓝 0) := squeeze_zero
    (fun _ ↦ measureReal_nonneg) (fun I ↦ measureReal_mono
      (fun _ hω ↦ Set.mem_iUnion₂.mpr ⟨I, le_rfl, hω⟩) (measure_ne_top P _)) <| by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn
  simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hEc_lim).congr fun I ↦ by
    rw [measureReal_compl_eq_one_sub (hE_meas I), sub_sub_cancel]

/-- **Coordinate-wise Local Asymptotic Normality of $(\hat{p}, \hat{\theta})$** (§3.3): strong
consistency, eventual membership in the constant-consensus-ranking open ball around $p_0$ a.s. and
in probability, and simultaneous coordinate-wise asymptotic normality. -/
theorem canonicalMLE_coordinatewiseLAN {J M : ℕ} (hJ : 2 ≤ J) (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) :
    (∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      Tendsto (fun I ↦ canonicalMLE J M a b c d I ω) atTop (𝓝 (p₀, θ₀))) ∧
    (∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ᶠ I in atTop,
      consensusRanking (canonicalMLE J M a b c d I ω).1 = consensusRanking p₀ ∧
      Pairwise fun j k ↦
        (canonicalMLE J M a b c d I ω).1 j ≠ (canonicalMLE J M a b c d I ω).1 k) ∧
    Tendsto (fun I ↦ (mallowsBinomialInfiniteMeasure J M p₀ θ₀).real
      {ω | consensusRanking (canonicalMLE J M a b c d I ω).1 = consensusRanking p₀ ∧
        Pairwise fun j k ↦
          (canonicalMLE J M a b c d I ω).1 j ≠ (canonicalMLE J M a b c d I ω).1 k})
      atTop (𝓝 1) ∧
    (∀ (j : Fin J) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Y : Ω' → ℝ},
      HasLaw Y (gaussianReal 0 (p₀ j * (1 - p₀ j) / (M : ℝ)).toNNReal) P' →
      TendstoInDistribution
        (fun (I : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦
          √(I : ℝ) * ((canonicalMLE J M a b c d I ω).1 j - p₀ j))
        atTop Y (fun _ ↦ mallowsBinomialInfiniteMeasure J M p₀ θ₀) P') ∧
    (∀ {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
      {Z : Ω' → ℝ} {W : Ω'' → ℝ},
      HasLaw Z (gaussianReal 0 (⟨mallowsVar J θ₀, mallowsVar_nonneg J θ₀⟩ : ℝ≥0)) P' →
      HasLaw W (gaussianReal 0
        (⟨dispersionAsympVar J θ₀, (dispersionAsympVar_pos hJ θ₀).le⟩ : ℝ≥0)) P'' →
      TendstoInDistribution
        (fun (I : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦
          √(I : ℝ) * ((canonicalMLE J M a b c d I ω).2 - θ₀))
        atTop W (fun _ ↦ mallowsBinomialInfiniteMeasure J M p₀ θ₀) P'') := by
  have hae_loc : ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ᶠ I in atTop,
      consensusRanking (canonicalMLE J M a b c d I ω).1 = consensusRanking p₀ ∧
      Pairwise fun j k ↦
        (canonicalMLE J M a b c d I ω).1 j ≠ (canonicalMLE J M a b c d I ω).1 k :=
    (ae_eventually_distinct_and_isEmpiricalMaximizerOn_canonicalMLE
      hJ hM ha hb hc hp₀ hθ₀ hp₀_pw).mono fun _ hω ↦ hω.mono fun _ hI ↦ ⟨hI.2.1, hI.1⟩
  have hS_open : IsOpen {p : Fin J → ℝ |
      consensusRanking p = consensusRanking p₀ ∧ Pairwise fun j k ↦ p j ≠ p k} :=
    Metric.isOpen_iff.mpr fun p hp ↦
      let ⟨ε, hε, hball⟩ := exists_ball_consensusRanking_eq hp.2
      ⟨ε, hε, fun q hq ↦ ⟨(hball q hq).1.trans hp.1, (hball q hq).2⟩⟩
  exact ⟨ae_tendsto_canonicalMLE hJ hM ha hb hc hp₀ hθ₀, hae_loc,
    tendsto_measureReal_of_ae_eventually (fun I ↦ hS_open.measurableSet.preimage
      (measurable_fst.comp (measurable_canonicalMLE J M a b c d I))) hae_loc,
    fun j {_ _ _ _ _} hY ↦
      tendstoInDistribution_canonicalMLE_fst hJ hM ha hb hc hp₀ hθ₀ hp₀_pw j hY,
    fun {_ _ _ _ _ _ _ _ _ _} hZ hW ↦
      tendstoInDistribution_canonicalMLE_snd hJ hM ha hb hc hp₀ hθ₀ hp₀_pw hZ hW⟩

end JointCoordinatewiseLAN

/-! ### 2. Nonparametric Bootstrap MLE and Conditional Bootstrap Validity -/

section BootstrapValidity

/-- Canonical Mallows--Binomial MLE on a finite bootstrap resample of size `n + 1`. -/
noncomputable def bootCanonicalMLE (J M : ℕ) (a b c d : ℝ) (n : ℕ)
    (y : Fin (n + 1) → MallowsBinomialSample J) : (Fin J → ℝ) × ℝ :=
  canonicalMLE J M a b c d (n + 1)
    (fun k ↦ if hk : k < n + 1 then y ⟨k, hk⟩ else (fun _ ↦ 0, 1))

/-- Definitional unfolding of `bootCanonicalMLE`. -/
theorem bootCanonicalMLE_def (J M : ℕ) (a b c d : ℝ) (n : ℕ)
    (y : Fin (n + 1) → MallowsBinomialSample J) :
    bootCanonicalMLE J M a b c d n y =
      canonicalMLE J M a b c d (n + 1)
        (fun k ↦ if hk : k < n + 1 then y ⟨k, hk⟩ else (fun _ ↦ 0, 1)) := by
  rw [bootCanonicalMLE]

/-- Measurability of `bootCanonicalMLE J M a b c d n`. -/
theorem measurable_bootCanonicalMLE (J M : ℕ) (a b c d : ℝ) (n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))] :
    Measurable (bootCanonicalMLE J M a b c d n) := Measurable.of_discrete

/-- Membership of `bootCanonicalMLE` in `paramBox J a b c d` whenever `a ≤ b` and `c ≤ d`. -/
theorem bootCanonicalMLE_mem_paramBox {J M : ℕ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (n : ℕ) (y : Fin (n + 1) → MallowsBinomialSample J) :
    bootCanonicalMLE J M a b c d n y ∈ paramBox J a b c d := by
  rw [bootCanonicalMLE_def]; exact canonicalMLE_mem_paramBox hab hcd (n + 1) _

private noncomputable def bootSampleLaw {J : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] (n : ℕ) (ω : ℕ → MallowsBinomialSample J) :
    Measure (Fin (n + 1) → MallowsBinomialSample J) :=
  bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ ω k.1)

private lemma bootSampleLaw_def {J : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] (n : ℕ) (ω : ℕ → MallowsBinomialSample J) :
    bootSampleLaw n ω = bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ ω k.1) := rfl

private instance instIsProbabilityMeasureBootSampleLaw {J : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] (n : ℕ) (ω : ℕ → MallowsBinomialSample J) :
    IsProbabilityMeasure (bootSampleLaw n ω) := by
  rw [bootSampleLaw_def]; infer_instance

private noncomputable def bootQualityMean {J : ℕ} (M n : ℕ)
    (y : Fin (n + 1) → MallowsBinomialSample J) (j : Fin J) : ℝ :=
  (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), ((y i).1 j : ℝ)) / (M : ℝ)

private noncomputable def bootKendallMean {J : ℕ} (p₀ : Fin J → ℝ) (n : ℕ)
    (y : Fin (n + 1) → MallowsBinomialSample J) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), (kendallTauDist (y i).2 (consensusRanking p₀) : ℝ)

private lemma binomialLogTerm_le_and_lt {M : ℕ} (hM : 1 ≤ M) {xbar t : ℝ}
    (hq : xbar / (M : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    xbar * Real.log t + ((M : ℝ) - xbar) * Real.log (1 - t) ≤
      xbar * Real.log (xbar / (M : ℝ)) + ((M : ℝ) - xbar) * Real.log (1 - xbar / (M : ℝ)) ∧
    (t ≠ xbar / (M : ℝ) →
      xbar * Real.log t + ((M : ℝ) - xbar) * Real.log (1 - t) <
        xbar * Real.log (xbar / (M : ℝ)) + ((M : ℝ) - xbar) * Real.log (1 - xbar / (M : ℝ))) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM; let q₀ : ℝ := xbar / (M : ℝ)
  have hmul : ∀ {u v : ℝ}, 0 < u → 0 < v →
      u * (Real.log v - Real.log u) ≤ v - u ∧ (v ≠ u → u * (Real.log v - Real.log u) < v - u) :=
    fun {u v} hu hv ↦ ⟨by
      rw [← Real.log_div hv.ne' hu.ne']
      exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv hu))
        hu.le).trans_eq (by rw [mul_sub, mul_div_cancel₀ _ hu.ne', mul_one]), fun hne ↦ by
      have h1 := Real.log_lt_sub_one_of_pos (div_pos hv hu)
        fun h ↦ hne ((div_eq_one_iff_eq hu.ne').mp h)
      rw [Real.log_div hv.ne' hu.ne'] at h1
      exact (mul_lt_mul_of_pos_left h1 hu).trans_eq
        (by rw [mul_sub, mul_div_cancel₀ _ hu.ne', mul_one])⟩
  have hm1 := hmul hq.1 ht.1; have hm2 := hmul (sub_pos.mpr hq.2) (sub_pos.mpr ht.2)
  have hid : (M : ℝ) * (q₀ * (Real.log t - Real.log q₀) +
      (1 - q₀) * (Real.log (1 - t) - Real.log (1 - q₀))) =
    (xbar * Real.log t + ((M : ℝ) - xbar) * Real.log (1 - t)) -
      (xbar * Real.log q₀ + ((M : ℝ) - xbar) * Real.log (1 - q₀)) := by
    simp only [q₀]; field_simp [hM_pos.ne']; ring
  exact ⟨by nlinarith [hm1.1, hm2.1, hM_pos.le], fun hne ↦ by
    have h2 : q₀ * (Real.log t - Real.log q₀) +
        (1 - q₀) * (Real.log (1 - t) - Real.log (1 - q₀)) < 0 := by linarith [hm1.2 hne, hm2.1]
    nlinarith [hM_pos]⟩

private lemma hasDerivAt_mallowsNegLogCriterion {J : ℕ} (dbar t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -u * dbar - Real.log (mallowsPsi J u)) (mallowsKappa J t - dbar) t :=
  (((hasDerivAt_id t).neg.mul_const dbar).sub
    ((hasDerivAt_mallowsPsi J t).log (mallowsPsi_ne_zero J t))).congr_deriv (by
      simp only [mallowsKappa_eq_neg_mallowsPsiDeriv_div]; ring)

private lemma mallowsLogTerm_le_and_lt {J : ℕ} (hJ : 2 ≤ J) {dbar : ℝ}
    (hd : dbar ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ)) (θ : ℝ) :
    -θ * dbar - Real.log (mallowsPsi J θ) ≤
      -(mallowsKappaInv J dbar) * dbar - Real.log (mallowsPsi J (mallowsKappaInv J dbar)) ∧
    (θ ≠ mallowsKappaInv J dbar →
      -θ * dbar - Real.log (mallowsPsi J θ) <
        -(mallowsKappaInv J dbar) * dbar - Real.log (mallowsPsi J (mallowsKappaInv J dbar))) := by
  let θStar : ℝ := mallowsKappaInv J dbar
  have hkap : mallowsKappa J θStar = dbar := mallowsKappa_mallowsKappaInv hJ hd
  have hcont : Continuous (fun u : ℝ ↦ -u * dbar - Real.log (mallowsPsi J u)) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_mallowsNegLogCriterion dbar u).continuousAt
  have hmono : StrictMonoOn (fun u : ℝ ↦ -u * dbar - Real.log (mallowsPsi J u)) (Set.Iic θStar) :=
    strictMonoOn_of_deriv_pos (convex_Iic θStar) hcont.continuousOn fun t ht ↦ by
      rw [interior_Iic] at ht
      rw [(hasDerivAt_mallowsNegLogCriterion dbar t).deriv, sub_pos, ← hkap]
      exact strictAnti_mallowsKappa hJ ht
  have hanti : StrictAntiOn (fun u : ℝ ↦ -u * dbar - Real.log (mallowsPsi J u)) (Set.Ici θStar) :=
    strictAntiOn_of_deriv_neg (convex_Ici θStar) hcont.continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [(hasDerivAt_mallowsNegLogCriterion dbar t).deriv, sub_neg, ← hkap]
      exact strictAnti_mallowsKappa hJ ht
  exact ⟨(le_total θ θStar).elim (fun h ↦ hmono.monotoneOn h Set.self_mem_Iic h)
    (fun h ↦ hanti.antitoneOn Set.self_mem_Ici h h), fun hne ↦ (lt_or_gt_of_ne hne).elim
    (fun h ↦ hmono h.le Set.self_mem_Iic h) (fun h ↦ hanti Set.self_mem_Ici h.le h)⟩

private lemma bootCanonicalMLE_eq_pair_of_regular {J M : ℕ} (hJ : 2 ≤ J) (hM : 1 ≤ M)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c)
    (p₀ : Fin J → ℝ) (n : ℕ) (y : Fin (n + 1) → MallowsBinomialSample J)
    (hbnd : ∀ i : Fin (n + 1), ∀ j : Fin J, (y i).1 j ≤ M)
    (hp_int : ∀ j : Fin J, bootQualityMean M n y j ∈ Set.Ioo a b)
    (hp_ord : consensusRanking (bootQualityMean M n y) = consensusRanking p₀)
    (hd_int : bootKendallMean p₀ n y ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ))
    (hθ_int : mallowsKappaInv J (bootKendallMean p₀ n y) ∈ Set.Ioo c d)
    (hd_min : ∀ σ : Equiv.Perm (Fin J), σ ≠ consensusRanking p₀ →
      bootKendallMean p₀ n y <
        ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), (kendallTauDist (y i).2 σ : ℝ)) :
    bootCanonicalMLE J M a b c d n y =
      (bootQualityMean M n y, mallowsKappaInv J (bootKendallMean p₀ n y)) := by
  have hab : a ≤ b := (hp_int ⟨0, by omega⟩).1.le.trans (hp_int ⟨0, by omega⟩).2.le
  have hcd : c ≤ d := hθ_int.1.le.trans hθ_int.2.le
  let s_y : ℕ → MallowsBinomialSample J :=
    fun k ↦ if hk : k < n + 1 then y ⟨k, hk⟩ else (fun _ ↦ 0, 1)
  let pStar := bootQualityMean M n y; let θStar := mallowsKappaInv J (bootKendallMean p₀ n y)
  have havgR : ∀ j : Fin J, avgRating s_y (n + 1) j / (M : ℝ) = pStar j := fun j ↦ by
    dsimp only [pStar, bootQualityMean]; rw [avgRating_def, ← Fin.sum_univ_eq_sum_range]
    simp only [Nat.cast_add, Nat.cast_one]; congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by simp [s_y, Nat.le_of_lt_succ i.isLt]
  have havgD : ∀ σ : Equiv.Perm (Fin J), avgKendallDist s_y (n + 1) σ =
      ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), (kendallTauDist (y i).2 σ : ℝ) := fun σ ↦ by
    rw [avgKendallDist_def, ← Fin.sum_univ_eq_sum_range, Nat.cast_add, Nat.cast_one]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by simp [s_y, Nat.le_of_lt_succ i.isLt])
  have hpStar_01 : ∀ j : Fin J, pStar j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦
    ⟨ha.trans_lt (hp_int j).1, (hp_int j).2.trans_le hb⟩
  have hspec := Classical.choose_spec (exists_isotonicMaximizer M y hab hcd)
  let xHat := bootCanonicalMLE J M a b c d n y
  let σHat := (Classical.choose (exists_isotonicMaximizer M y hab hcd)).2
  have hxHat_eq : xHat = (Classical.choose (exists_isotonicMaximizer M y hab hcd)).1 := by
    change bootCanonicalMLE J M a b c d n y = _
    rw [bootCanonicalMLE_def, canonicalMLE_def, dite_eq_left ⟨hab, hcd⟩]
    exact congrArg (fun t ↦ (Classical.choose (exists_isotonicMaximizer M t hab hcd)).1)
      (funext fun i ↦ by simp [Nat.le_of_lt_succ i.isLt])
  have hxHat_box : xHat ∈ paramBox J a b c d := hxHat_eq ▸ (mem_isotonicParamBox_iff.mp hspec.1).1
  have hdom : fixedOrderScaledLikelihood M s_y (n + 1) (consensusRanking p₀) pStar θStar ≤
      fixedOrderScaledLikelihood M s_y (n + 1) σHat xHat.1 xHat.2 :=
    hxHat_eq ▸ hspec.2 hbnd (consensusRanking p₀) (pStar, θStar)
      (mem_isotonicParamBox_iff.mpr ⟨mem_paramBox_iff.mpr
        ⟨fun j ↦ ⟨(hp_int j).1.le, (hp_int j).2.le⟩, ⟨hθ_int.1.le, hθ_int.2.le⟩⟩,
        hp_ord ▸ monotone_comp_consensusRanking pStar⟩)
  have hpos_star :
      0 < fixedOrderScaledLikelihood M s_y (n + 1) (consensusRanking p₀) pStar θStar :=
    (fixedOrderScaledLikelihood_eq_exp_fixedOrderLogLikCriterion
      M s_y (n + 1) _ hpStar_01 θStar).symm ▸ Real.exp_pos _
  have hxHat_01 : ∀ j : Fin J, xHat.1 j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦ by
    have hxIcc : xHat.1 j ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ha.trans ((mem_paramBox_iff.mp hxHat_box).1 j).1,
       ((mem_paramBox_iff.mp hxHat_box).1 j).2.trans hb⟩
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have havg_pos : 0 < avgRating s_y (n + 1) j := by
      have hp := (hpStar_01 j).1; rwa [← havgR j, div_pos_iff_of_pos_right hM_pos] at hp
    have hM_sub_pos : 0 < (M : ℝ) - avgRating s_y (n + 1) j := by
      have hp := (hpStar_01 j).2; rw [← havgR j, div_lt_one hM_pos] at hp; linarith
    refine ⟨lt_of_le_of_ne hxIcc.1 fun h0 ↦ ?_, lt_of_le_of_ne hxIcc.2 fun h1 ↦ ?_⟩
    · have hpos := hpos_star.trans_le hdom
      rw [fixedOrderScaledLikelihood_def, Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [← h0, Real.zero_rpow havg_pos.ne', zero_mul]), mul_zero] at hpos; linarith
    · have hpos := hpos_star.trans_le hdom
      rw [fixedOrderScaledLikelihood_def, Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [h1, sub_self, Real.zero_rpow hM_sub_pos.ne', mul_zero]), mul_zero] at hpos; linarith
  rw [fixedOrderScaledLikelihood_eq_exp_fixedOrderLogLikCriterion M s_y (n + 1) _ hpStar_01 θStar,
    fixedOrderScaledLikelihood_eq_exp_fixedOrderLogLikCriterion M s_y (n + 1) _ hxHat_01 xHat.2,
    Real.exp_le_exp] at hdom
  have hθHat_nonneg : 0 ≤ xHat.2 := hc.trans (mem_paramBox_iff.mp hxHat_box).2.1
  have hdist_le : avgKendallDist s_y (n + 1) (consensusRanking p₀) ≤
      avgKendallDist s_y (n + 1) σHat := by
    by_cases hσ : σHat = consensusRanking p₀
    · rw [hσ]
    · rw [havgD, havgD]; exact (hd_min σHat hσ).le
  have hbin : ∀ j : Fin J,
      avgRating s_y (n + 1) j * Real.log (xHat.1 j) +
        ((M : ℝ) - avgRating s_y (n + 1) j) * Real.log (1 - xHat.1 j) ≤
      avgRating s_y (n + 1) j * Real.log (pStar j) +
        ((M : ℝ) - avgRating s_y (n + 1) j) * Real.log (1 - pStar j) ∧
      (xHat.1 j ≠ pStar j →
        avgRating s_y (n + 1) j * Real.log (xHat.1 j) +
          ((M : ℝ) - avgRating s_y (n + 1) j) * Real.log (1 - xHat.1 j) <
        avgRating s_y (n + 1) j * Real.log (pStar j) +
          ((M : ℝ) - avgRating s_y (n + 1) j) * Real.log (1 - pStar j)) := fun j ↦ by
    rw [← havgR j]; exact binomialLogTerm_le_and_lt hM (havgR j ▸ hpStar_01 j) (hxHat_01 j)
  have h1 := mul_le_mul_of_nonneg_left hdist_le hθHat_nonneg
  have hk_eq : bootKendallMean p₀ n y = avgKendallDist s_y (n + 1) (consensusRanking p₀) :=
    (havgD (consensusRanking p₀)).symm
  have h2_le := (mallowsLogTerm_le_and_lt hJ hd_int xHat.2).1
  change -xHat.2 * bootKendallMean p₀ n y - Real.log (mallowsPsi J xHat.2) ≤
    -θStar * bootKendallMean p₀ n y - Real.log (mallowsPsi J θStar) at h2_le
  rw [hk_eq] at h2_le
  refine Prod.ext (funext fun j ↦ by_contra fun hne ↦ ?_) (by_contra fun hne ↦ ?_)
  · have hsum_lt :=
      Finset.sum_lt_sum (fun k _ ↦ (hbin k).1) ⟨j, Finset.mem_univ j, (hbin j).2 hne⟩
    rw [fixedOrderLogLikCriterion_def, fixedOrderLogLikCriterion_def] at hdom; linarith
  · have h2_lt := (mallowsLogTerm_le_and_lt hJ hd_int xHat.2).2 hne
    change -xHat.2 * bootKendallMean p₀ n y - Real.log (mallowsPsi J xHat.2) <
      -θStar * bootKendallMean p₀ n y - Real.log (mallowsPsi J θStar) at h2_lt
    rw [hk_eq] at h2_lt
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ (hbin k).1
    rw [fixedOrderLogLikCriterion_def, fixedOrderLogLikCriterion_def] at hdom; linarith

private lemma tendsto_bootstrapSampleLaw_bounded_sampleMean {α : Type*} [MeasurableSpace α]
    {g : α → ℝ} (hg : Measurable g) {B : ℝ} (hB_pos : 0 < B)
    (hg_bnd : ∀ a : α, 0 ≤ g a ∧ g a ≤ B) (x : ℕ → α) {μ : ℝ}
    (hx_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), g (x k.1))
      atTop (𝓝 μ)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ x k.1)).real
      {y : Fin (n + 1) → α | δ ≤ |((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), g (y i) - μ|})
      atTop (𝓝 0) := by
  let T1 : (n : ℕ) → (Fin (n + 1) → α) → ℝ :=
    fun n y ↦ ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), g (y i)
  let T2 : (n : ℕ) → (Fin (n + 1) → α) → ℝ :=
    fun n y ↦ ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), (B - g (y i))
  have hbd_aux : ∀ (h : α → ℝ), (∀ a, 0 ≤ h a ∧ h a ≤ B) →
      ∀ (n : ℕ) (i : Fin (n + 1)) (y y' : Fin (n + 1) → α), (∀ l, l ≠ i → y l = y' l) →
        |((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), h (y l) -
          ((n : ℝ) + 1)⁻¹ * ∑ l : Fin (n + 1), h (y' l)| ≤ B / ((n : ℝ) + 1) := by
    intro h hh n i y y' hdiff; have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos),
      ← Finset.add_sum_erase Finset.univ (fun l ↦ h (y l)) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun l ↦ h (y' l)) (Finset.mem_univ i),
      Finset.sum_congr rfl fun l hl ↦ by rw [hdiff l (Finset.ne_of_mem_erase hl)],
      add_sub_add_right_eq_sub, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) hn_pos.le <;>
      linarith [hh (y i), hh (y' i)]
  have hexp_tendsto : Tendsto (fun n : ℕ ↦ Real.exp (-(δ / 2) ^ 2 /
      (2 * ((1 / 4 : ℝ) * ∑ _ : Fin (n + 1), (max (B / ((n : ℝ) + 1)) 0) ^ 2)))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const
      (by positivity) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (δ ^ 2 / (2 * B ^ 2))) atTop atTop))).congr fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [Function.comp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, max_eq_left (div_nonneg hB_pos.le hn_pos.le), Nat.cast_add, Nat.cast_one]
    congr 1; field_simp [hn_pos.ne', hB_pos.ne']; ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hexp_tendsto.add hexp_tendsto)
  filter_upwards [(Metric.tendsto_nhds.mp hx_tendsto) (δ / 2) (half_pos hδ)] with n hn
  let m_n : ℝ := ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), g (x k.1)
  have hm_close : |m_n - μ| < δ / 2 := by simpa only [Real.dist_eq] using hn
  have hT2_id : ∀ y : Fin (n + 1) → α, T2 n y = B - T1 n y := fun y ↦ by
    dsimp only [T1, T2]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), one_mul]
  have hmeas_sum : ∀ {h : α → ℝ}, Measurable h →
      Measurable fun y : Fin (n + 1) → α ↦ ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), h (y i) :=
    fun hh ↦ measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦
      hh.comp (measurable_pi_apply i))
  have hint1 : ∫ z, T1 n z ∂bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ x k.1) =
      m_n := by
    simpa only [T1, m_n, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      integral_sampleMean_bootstrapSampleLaw (ι := Fin (n + 1)) hg (fun k : Fin (n + 1) ↦ x k.1)
  have hint2 : ∫ z, T2 n z ∂bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ x k.1) =
      B - m_n := by
    have hint_t1 : Integrable (T1 n)
        (bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ x k.1)) :=
      Integrable.of_mem_Icc 0 B (hmeas_sum hg).aemeasurable (ae_of_all _ fun z ↦
        ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (hg_bnd (z i)).1), by
          have hs : ∑ i : Fin (n + 1), g (z i) ≤ ((n : ℝ) + 1) * B :=
            (Finset.sum_le_sum fun i _ ↦ (hg_bnd (z i)).2).trans_eq (by simp)
          exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
            (inv_mul_cancel_left₀ (by positivity) B)⟩)
    simp_rw [hT2_id]
    rw [integral_sub (integrable_const _) hint_t1, integral_const, probReal_univ, one_smul, hint1]
  have hc_pos : 0 < ∑ _ : Fin (n + 1), (max (B / ((n : ℝ) + 1)) 0) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; positivity
  have hsub : {y : Fin (n + 1) → α | δ ≤ |T1 n y - μ|} ⊆
      {y | δ / 2 ≤ T1 n y - ∫ z, T1 n z ∂bootstrapSampleLaw (Fin (n + 1))
        (fun k : Fin (n + 1) ↦ x k.1)} ∪
      {y | δ / 2 ≤ T2 n y - ∫ z, T2 n z ∂bootstrapSampleLaw (Fin (n + 1))
        (fun k : Fin (n + 1) ↦ x k.1)} := fun y hy ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, hint1, hint2] at hy ⊢
    rcases le_total μ (T1 n y) with hge | hle
    · left; rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hy; linarith [(abs_lt.mp hm_close).2]
    · right; rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hy
      rw [hT2_id]; linarith [(abs_lt.mp hm_close).1]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add
      (measureReal_bootstrapSampleLaw_sub_integral_ge_le (fun k : Fin (n + 1) ↦ x k.1)
        (hmeas_sum hg) (fun _ ↦ B / ((n : ℝ) + 1)) (hbd_aux g hg_bnd n) hc_pos (half_pos hδ).le)
      (measureReal_bootstrapSampleLaw_sub_integral_ge_le (fun k : Fin (n + 1) ↦ x k.1)
        (hmeas_sum (measurable_const.sub hg)) (fun _ ↦ B / ((n : ℝ) + 1))
        (hbd_aux (fun a ↦ B - g a) (fun a ↦ ⟨by linarith [hg_bnd a], by linarith [hg_bnd a]⟩) n)
        hc_pos (half_pos hδ).le)))

private lemma integral_kendallTauDist_mallowsBinomialMeasure_consensus {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (p₀ : Fin J → ℝ) (θ₀ : ℝ) :
    ∫ z : MallowsBinomialSample J, (kendallTauDist z.2 (consensusRanking p₀) : ℝ)
      ∂mallowsBinomialMeasure J M p₀ θ₀ = mallowsKappa J θ₀ := by
  have hmp : MeasurePreserving Prod.snd (mallowsBinomialMeasure J M p₀ θ₀)
      (mallowsMeasure J (consensusRanking p₀) θ₀) := by
    rw [mallowsBinomialMeasure_def]; exact MeasureTheory.measurePreserving_snd
  rw [← integral_map hmp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable
      (f := fun rho : Equiv.Perm (Fin J) ↦ (kendallTauDist rho (consensusRanking p₀) : ℝ)),
    hmp.map_eq, integral_kendallTauDist_mallowsMeasure]

private lemma mallowsKappa_lt_integral_kendallTauDist_of_ne {J M : ℕ} (hJ : 2 ≤ J) (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {p₀ : Fin J → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo (0 : ℝ) 1) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {σ : Equiv.Perm (Fin J)} (hσ : σ ≠ consensusRanking p₀) :
    mallowsKappa J θ₀ < ∫ z : MallowsBinomialSample J, (kendallTauDist z.2 σ : ℝ)
      ∂mallowsBinomialMeasure J M p₀ θ₀ := by
  have hkl := popFixedOrderLogLik_lt_popLogLik hJ hM hp₀ hθ₀ hp₀ hθ₀.le (Or.inl hσ)
  rw [popFixedOrderLogLik_def, popLogLik_def, popFixedOrderLogLik_def] at hkl
  have hmp : MeasurePreserving Prod.snd (mallowsBinomialMeasure J M p₀ θ₀)
      (mallowsMeasure J (consensusRanking p₀) θ₀) := by
    rw [mallowsBinomialMeasure_def]; exact MeasureTheory.measurePreserving_snd
  rw [← integral_map hmp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable
      (f := fun rho : Equiv.Perm (Fin J) ↦ (kendallTauDist rho σ : ℝ)), hmp.map_eq,
    integral_mallowsMeasure_real,
    ← integral_kendallTauDist_mallowsMeasure J (consensusRanking p₀) θ₀,
    integral_mallowsMeasure_real]
  nlinarith

private lemma tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ae_tendsto_bootstrapSampleLaw_bootQualityMean {J M : ℕ} (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {p₀ : Fin J → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc (0 : ℝ) 1) (θ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ j : Fin J,
      Tendsto (fun n : ℕ ↦
        (bootSampleLaw n ω).real {y | δ ≤ |bootQualityMean M n y j - p₀ j|}) atTop (𝓝 0) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine ae_all_iff.mpr fun j ↦ ?_
  filter_upwards [ae_mallowsBinomialInfiniteMeasure_le J M p₀ θ₀,
    ae_tendsto_avgRating hp₀ θ₀ j] with ω hleω havgω
  let g_clamped : MallowsBinomialSample J → ℝ := fun z ↦ (min (z.1 j) M : ℝ) / (M : ℝ)
  have hg_bnd : ∀ z : MallowsBinomialSample J, 0 ≤ g_clamped z ∧ g_clamped z ≤ 1 := fun z ↦
    ⟨div_nonneg (le_min (Nat.cast_nonneg _) hM_pos.le) hM_pos.le,
     (div_le_one hM_pos).mpr (min_le_right _ _)⟩
  have hmean_j : Tendsto (fun n : ℕ ↦
      ((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), g_clamped (ω k.1)) atTop (𝓝 (p₀ j)) := by
    have h1 := (havgω.comp (tendsto_add_atTop_nat 1)).div_const (M : ℝ)
    rw [mul_div_cancel_left₀ _ hM_pos.ne'] at h1
    refine h1.congr fun n ↦ ?_
    simp only [Function.comp_apply, avgRating_def, Nat.cast_add, Nat.cast_one, g_clamped,
      min_eq_left (Nat.cast_le (α := ℝ).mpr (hleω _ j)), ← Finset.sum_div, mul_div_assoc]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((ω k).1 j : ℝ)) (n + 1)]
  refine (tendsto_bootstrapSampleLaw_bounded_sampleMean Measurable.of_discrete
    zero_lt_one hg_bnd ω hmean_j hδ).congr fun n ↦ ?_
  rw [bootSampleLaw_def]
  have hsupp : ∀ᵐ y ∂bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ ω k.1),
      ∀ i : Fin (n + 1), (y i).1 j ≤ M := by
    rw [bootstrapSampleLaw_eq_map_uniformOn,
      ae_map_iff (measurable_of_finite _).aemeasurable MeasurableSet.of_discrete]
    exact ae_of_all _ fun sel i ↦ hleω (sel i).1 j
  refine measureReal_congr ?_
  filter_upwards [hsupp] with y hy
  simp only [g_clamped, bootQualityMean]
  have hsum_eq : ∑ i : Fin (n + 1), (min ((y i).1 j : ℝ) (M : ℝ)) / (M : ℝ) =
      (∑ i : Fin (n + 1), ((y i).1 j : ℝ)) / (M : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [min_eq_left (Nat.cast_le.mpr (hy i))]
  rw [hsum_eq, mul_div_assoc]

private lemma strong_law_ae_mallowsBinomial {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] (p₀ : Fin J → ℝ) (θ₀ : ℝ)
    {f : MallowsBinomialSample J → ℝ} (hf : Integrable f (mallowsBinomialMeasure J M p₀ θ₀)) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (ω k)) atTop
        (𝓝 (∫ z, f z ∂mallowsBinomialMeasure J M p₀ θ₀)) := by
  rw [mallowsBinomialInfiniteMeasure_def]
  simpa only [smul_eq_mul] using
    TauCeti.Probability.strong_law_ae_infinitePi (mallowsBinomialMeasure J M p₀ θ₀) hf

private lemma ae_tendsto_bootstrapSampleLaw_kendall {J M : ℕ} (hJ : 2 ≤ J)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (p₀ : Fin J → ℝ) (θ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ σ : Equiv.Perm (Fin J),
      Tendsto (fun n : ℕ ↦ (bootSampleLaw n ω).real
        {y | δ ≤ |((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), (kendallTauDist (y i).2 σ : ℝ) -
          ∫ z : MallowsBinomialSample J, (kendallTauDist z.2 σ : ℝ)
            ∂mallowsBinomialMeasure J M p₀ θ₀|})
        atTop (𝓝 0) := by
  refine ae_all_iff.mpr fun σ ↦ ?_
  let g_σ : MallowsBinomialSample J → ℝ := fun z ↦ (kendallTauDist z.2 σ : ℝ)
  have hbnd_σ : ∀ z : MallowsBinomialSample J, 0 ≤ g_σ z ∧ g_σ z ≤ (J.choose 2 : ℝ) := fun z ↦
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (kendallTauDist_le_choose_two z.2 σ)⟩
  filter_upwards [strong_law_ae_mallowsBinomial p₀ θ₀ (Integrable.of_bound
    Measurable.of_discrete.aestronglyMeasurable (J.choose 2 : ℝ) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbnd_σ z).1]; exact (hbnd_σ z).2))] with ω hω
  exact tendsto_bootstrapSampleLaw_bounded_sampleMean Measurable.of_discrete
    (Nat.cast_pos.mpr (Nat.choose_pos hJ)) hbnd_σ ω ((hω.comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
                 rw [Fin.sum_univ_eq_sum_range (fun k ↦ g_σ (ω k)) (n + 1)]) hδ

private lemma ae_tendsto_bootstrapSampleLaw_bootCanonicalMLE_ne {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c)
    {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      Tendsto (fun n : ℕ ↦ (bootSampleLaw n ω).real
        {y : Fin (n + 1) → MallowsBinomialSample J |
          bootCanonicalMLE J M a b c d n y ≠
            (bootQualityMean M n y, mallowsKappaInv J (bootKendallMean p₀ n y))})
        atTop (𝓝 0) := by
  obtain ⟨ε_ball, hε_ball_pos, hball⟩ := exists_ball_consensusRanking_eq hp₀_pw
  let δ_p_coord : Fin J → ℝ := fun j ↦ min ((p₀ j - a) / 2) (min ((b - p₀ j) / 2) (ε_ball / 2))
  let δ_p : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ δ_p_coord
  have hδ_p_le : ∀ j, δ_p ≤ δ_p_coord j := fun j ↦ Finset.inf'_le δ_p_coord (Finset.mem_univ j)
  have hδ_p_pos : 0 < δ_p := (Finset.lt_inf'_iff _).mpr fun j _ ↦ lt_min
    (half_pos (sub_pos.mpr (hp₀ j).1))
    (lt_min (half_pos (sub_pos.mpr (hp₀ j).2)) (half_pos hε_ball_pos))
  let μ₀ : ℝ := mallowsKappa J θ₀
  have hμ₀_mem : μ₀ ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ) :=
    ⟨mallowsKappa_pos hJ θ₀, mallowsKappa_lt_choose_two hJ θ₀⟩
  obtain ⟨δ_k1, hδ_k1_pos, hδ_k1⟩ := Metric.continuousAt_iff.mp
    (continuousAt_mallowsKappaInv hJ hμ₀_mem) (min ((θ₀ - c) / 2) ((d - θ₀) / 2))
    (lt_min (half_pos (sub_pos.mpr hθ₀.1)) (half_pos (sub_pos.mpr hθ₀.2)))
  let δ_k : ℝ := min (μ₀ / 2) (min (((J.choose 2 : ℝ) - μ₀) / 2) (δ_k1 / 2))
  have hδ_k_pos : 0 < δ_k := lt_min (half_pos hμ₀_mem.1)
    (lt_min (half_pos (sub_pos.mpr hμ₀_mem.2)) (half_pos hδ_k1_pos))
  let gap_fn : Equiv.Perm (Fin J) → ℝ := fun σ ↦ if σ = consensusRanking p₀ then 1 else
    ((∫ z : MallowsBinomialSample J, (kendallTauDist z.2 σ : ℝ)
      ∂mallowsBinomialMeasure J M p₀ θ₀) - μ₀) / 3
  let δ_σ : ℝ := Finset.univ.inf' Finset.univ_nonempty gap_fn
  have hδ_σ_pos : 0 < δ_σ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun σ _ ↦ by
    dsimp only [gap_fn]; split_ifs with hσ
    · exact zero_lt_one
    · exact div_pos (sub_pos.mpr (mallowsKappa_lt_integral_kendallTauDist_of_ne hJ hM
        (fun j ↦ ⟨ha.trans_lt (hp₀ j).1, (hp₀ j).2.trans_le hb⟩)
        (hc.trans_lt hθ₀.1) hσ)) (by norm_num)
  filter_upwards [ae_mallowsBinomialInfiniteMeasure_le J M p₀ θ₀,
    ae_tendsto_bootstrapSampleLaw_bootQualityMean hM
      (fun j ↦ ⟨ha.trans (hp₀ j).1.le, (hp₀ j).2.le.trans hb⟩) θ₀ hδ_p_pos,
    ae_tendsto_bootstrapSampleLaw_kendall hJ p₀ θ₀ hδ_k_pos,
    ae_tendsto_bootstrapSampleLaw_kendall hJ p₀ θ₀ hδ_σ_pos]
    with ω hleω hconc_p hconc_dk hconc_dσ
  have hconc_d0 : Tendsto (fun n : ℕ ↦
      (bootSampleLaw n ω).real {y | δ_k ≤ |bootKendallMean p₀ n y - μ₀|}) atTop (𝓝 0) := by
    simpa only [integral_kendallTauDist_mallowsBinomialMeasure_consensus p₀ θ₀, bootKendallMean]
      using hconc_dk (consensusRanking p₀)
  have hsp := tendsto_finset_sum Finset.univ fun j _ ↦ hconc_p j
  have hsσ := tendsto_finset_sum Finset.univ fun σ _ ↦ hconc_dσ σ
  simp only [Finset.sum_const_zero] at hsp hsσ
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using (hsp.add hconc_d0).add hsσ)
  let Q := bootSampleLaw n ω
  let B_bnd : Set (Fin (n + 1) → MallowsBinomialSample J) :=
    {y | ¬ ∀ i : Fin (n + 1), ∀ j : Fin J, (y i).1 j ≤ M}
  let B_p : Fin J → Set (Fin (n + 1) → MallowsBinomialSample J) :=
    fun j ↦ {y | δ_p ≤ |bootQualityMean M n y j - p₀ j|}
  let B_k : Set (Fin (n + 1) → MallowsBinomialSample J) :=
    {y | δ_k ≤ |bootKendallMean p₀ n y - μ₀|}
  let B_σ : Equiv.Perm (Fin J) → Set (Fin (n + 1) → MallowsBinomialSample J) := fun σ ↦
    {y | δ_σ ≤ |((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), (kendallTauDist (y i).2 σ : ℝ) -
      ∫ z : MallowsBinomialSample J, (kendallTauDist z.2 σ : ℝ)
        ∂mallowsBinomialMeasure J M p₀ θ₀|}
  have hB_bnd_zero : Q.real B_bnd = 0 := by
    dsimp only [Q, B_bnd]; rw [bootSampleLaw_def, bootstrapSampleLaw_eq_map_uniformOn,
      Measure.real, Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete,
      show (fun (k : Fin (n + 1) → Fin (n + 1)) (i : Fin (n + 1)) ↦ ω (k i).1) ⁻¹'
        {y | ¬ ∀ i j, (y i).1 j ≤ M} = ∅ from by
          ext sel; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_not]; exact fun i j ↦ hleω (sel i).1 j,
      measure_empty, ENNReal.toReal_zero]
  have hsub : {y | bootCanonicalMLE J M a b c d n y ≠
      (bootQualityMean M n y, mallowsKappaInv J (bootKendallMean p₀ n y))} ⊆
      B_bnd ∪ ((⋃ j ∈ Finset.univ, B_p j) ∪ (B_k ∪ ⋃ σ ∈ Finset.univ, B_σ σ)) := fun y hy ↦ by
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    by_cases hbnd : ∀ i : Fin (n + 1), ∀ j : Fin J, (y i).1 j ≤ M
    · right; by_cases hbp : ∃ j : Fin J, y ∈ B_p j
      · exact Or.inl hbp
      · right; by_cases hbk : y ∈ B_k
        · exact Or.inl hbk
        · right; by_contra hbσ
          dsimp only [B_p, B_k, B_σ, Set.mem_ofPred_eq] at hbp hbk hbσ; push Not at hbp hbk hbσ
          have hδk1 : δ_k ≤ δ_k1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
          have hδk2 : δ_k ≤ μ₀ / 2 := min_le_left _ _
          have hδk3 : δ_k ≤ ((J.choose 2 : ℝ) - μ₀) / 2 :=
            (min_le_right _ _).trans (min_le_left _ _)
          have hdist_θ := hδ_k1 (show dist (bootKendallMean p₀ n y) μ₀ < δ_k1 by
            rw [Real.dist_eq]; linarith)
          rw [Real.dist_eq, mallowsKappaInv_mallowsKappa hJ θ₀] at hdist_θ
          have hdist_θ' := lt_min_iff.mp hdist_θ
          exact hy (bootCanonicalMLE_eq_pair_of_regular hJ hM ha hb hc p₀ n y hbnd
            (fun j ↦
              ⟨by linarith [(abs_lt.mp (hbp j)).1, (min_le_left _ _).trans' (hδ_p_le j)],
               by linarith [(abs_lt.mp (hbp j)).2,
                 ((min_le_right _ _).trans (min_le_left _ _)).trans' (hδ_p_le j)]⟩)
            (hball _ ((Metric.mem_ball.trans (dist_pi_lt_iff hε_ball_pos)).mpr fun j ↦ by
              rw [Real.dist_eq]; linarith [hbp j,
                ((min_le_right _ _).trans (min_le_right _ _)).trans' (hδ_p_le j)])).1
            ⟨by linarith [(abs_lt.mp hbk).1], by linarith [(abs_lt.mp hbk).2]⟩
            ⟨by linarith [(abs_lt.mp hdist_θ'.1).1, hθ₀.1],
             by linarith [(abs_lt.mp hdist_θ'.2).2, hθ₀.2]⟩
            fun σ hσ ↦ by
              have h0_lt := abs_lt.mp (hbσ (consensusRanking p₀))
              rw [integral_kendallTauDist_mallowsBinomialMeasure_consensus p₀ θ₀] at h0_lt
              have hσ_lt := abs_lt.mp (hbσ σ)
              have hgap : δ_σ ≤ ((∫ z : MallowsBinomialSample J, (kendallTauDist z.2 σ : ℝ)
                ∂mallowsBinomialMeasure J M p₀ θ₀) - μ₀) / 3 := by
                simpa only [gap_fn, ite_eq_right hσ] using
                  Finset.inf'_le gap_fn (Finset.mem_univ σ)
              dsimp only [bootKendallMean, μ₀] at *; linarith)
    · exact Or.inl hbnd
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  linarith [hB_bnd_zero, measureReal_biUnion_finset_le (μ := Q) Finset.univ B_p,
    measureReal_biUnion_finset_le (μ := Q) Finset.univ B_σ,
    measureReal_union_le (μ := Q) (⋃ j ∈ Finset.univ, B_p j) (B_k ∪ ⋃ σ ∈ Finset.univ, B_σ σ),
    measureReal_union_le (μ := Q) B_k (⋃ σ ∈ Finset.univ, B_σ σ)]

private lemma kolmogorovCdfDist_nonneg (F G : StieltjesFunction ℝ) : 0 ≤ kolmogorovCdfDist F G :=
  (kolmogorovCdfDist_def F G).symm ▸ Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact abs_nonneg _)

private lemma kolmogorovCdfDist_map_le_add_measureReal_ne {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {U V : Ω → ℝ}
    (hU : Measurable U) (hV : Measurable V) {B : Set Ω} (hsub : {y | U y ≠ V y} ⊆ B)
    (μ : Measure ℝ) :
    kolmogorovCdfDist (cdf (Q.map U)) (cdf μ) ≤
      Q.real B + kolmogorovCdfDist (cdf (Q.map V)) (cdf μ) := by
  rw [kolmogorovCdfDist_def]; refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  have hbound : ∀ {f g : Ω → ℝ}, Measurable f → Measurable g → (∀ y, f y ≠ g y → y ∈ B) →
      cdf (Q.map f) t ≤ cdf (Q.map g) t + Q.real B := fun {f g} hf hg hfg ↦ by
    rw [cdf_eq_real, Measure.real, Measure.map_apply hf measurableSet_Iic,
      cdf_eq_real, Measure.real, Measure.map_apply hg measurableSet_Iic]
    exact (measureReal_mono (fun y hy ↦ (eq_or_ne (f y) (g y)).elim
      (fun h ↦ Or.inl (by simp only [Set.mem_preimage, Set.mem_Iic] at hy ⊢; rwa [← h]))
      (fun h ↦ Or.inr (hfg y h))) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have habs_UV : |cdf (Q.map U) t - cdf (Q.map V) t| ≤ Q.real B := abs_le.mpr
    ⟨by linarith [hbound hV hU fun y h ↦ hsub h.symm],
     by linarith [hbound hU hV fun y h ↦ hsub h]⟩
  have habs_Vμ := abs_sub_le_kolmogorovCdfDist (bddAbove_range_abs_cdf_sub (Q.map V) μ) t
  have htri := abs_add_le (cdf (Q.map U) t - cdf (Q.map V) t) (cdf (Q.map V) t - cdf μ t)
  rw [sub_add_sub_cancel] at htri; linarith

private lemma tendstoInMeasure_kolmogorovCdfDist_boot_of_ae {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] (p₀ : Fin J → ℝ) (θ₀ : ℝ)
    {φ : (n : ℕ) → (Fin (n + 1) → MallowsBinomialSample J) → (ℕ → MallowsBinomialSample J) → ℝ}
    (hφ : ∀ n : ℕ, Measurable (fun p : (Fin (n + 1) → MallowsBinomialSample J) ×
      (ℕ → MallowsBinomialSample J) ↦ φ n p.1 p.2))
    {v : ℝ≥0} (hv : v ≠ 0)
    (hae : ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, Tendsto (fun n : ℕ ↦
      kolmogorovCdfDist (cdf ((bootSampleLaw n ω).map (fun y ↦ φ n y ω)))
        (cdf (gaussianReal 0 v))) atTop (𝓝 0)) :
    TendstoInMeasure (mallowsBinomialInfiniteMeasure J M p₀ θ₀)
      (fun n ω ↦ kolmogorovCdfDist (cdf ((bootSampleLaw n ω).map (fun y ↦ φ n y ω)))
        (cdf (gaussianReal 0 v))) atTop (fun _ ↦ 0) := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  refine tendstoInMeasure_kolmogorovCdfDist_of_pointwise
    (fun _ _ ↦ monotone_cdf _) (fun _ _ t ↦ (isCdf_cdf _).mem_Icc t)
    (monotone_cdf _) (Measure.continuous_cdf_of_noAtoms _)
    (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) fun t ↦ ?_
  have hmeas_t : ∀ n : ℕ, Measurable (fun ω : ℕ → MallowsBinomialSample J ↦
      cdf ((bootSampleLaw n ω).map (fun y ↦ φ n y ω)) t) := fun n ↦ by
    have h_eval : (fun ω : ℕ → MallowsBinomialSample J ↦
        cdf ((bootSampleLaw n ω).map (fun y ↦ φ n y ω)) t) =
        fun ω ↦ (((n : ℝ) + 1) ^ (n + 1))⁻¹ * ∑ k : Fin (n + 1) → Fin (n + 1),
          (Set.Iic t).indicator (1 : ℝ → ℝ) (φ n (fun i ↦ ω (k i).1) ω) := by
      ext ω
      have hmeas_y : Measurable (fun y : Fin (n + 1) → MallowsBinomialSample J ↦ φ n y ω) :=
        (hφ n).comp (measurable_id.prodMk measurable_const)
      have hsm : StronglyMeasurable (fun y : Fin (n + 1) → MallowsBinomialSample J ↦
          ((fun y ↦ φ n y ω) ⁻¹' Set.Iic t).indicator
            (1 : (Fin (n + 1) → MallowsBinomialSample J) → ℝ) y) :=
        ((measurable_const.indicator measurableSet_Iic).comp hmeas_y).stronglyMeasurable
      rw [cdf_eq_real, MeasureTheory.map_measureReal_apply hmeas_y measurableSet_Iic,
        ← integral_indicator_one (measurableSet_Iic.preimage hmeas_y), bootSampleLaw_def,
        integral_bootstrapSampleLaw hsm (fun k : Fin (n + 1) ↦ ω k.1)]
      simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, smul_eq_mul,
        Fintype.card_fin, Nat.cast_add, Nat.cast_one]; rfl
    rw [h_eval]
    exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun k _ ↦
      (measurable_const.indicator measurableSet_Iic).comp ((hφ n).comp
        (Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (k i).1)
          measurable_id)))
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (hmeas_t n).aestronglyMeasurable) ?_
  filter_upwards [hae] with ω hω
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hω)
  rw [Real.norm_eq_abs]; exact abs_sub_le_kolmogorovCdfDist (bddAbove_range_abs_cdf_sub _ _) t

private lemma bootstrapSampleLaw_map_comp_mean {J : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (g : MallowsBinomialSample J → ℝ) {h : ℝ → ℝ} (hh : Measurable h)
    (n : ℕ) (ω : ℕ → MallowsBinomialSample J) :
    (bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ g (ω k.1)).map
      (fun z : Fin (n + 1) → ℝ ↦ √((n : ℝ) + 1) *
        (h (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), z i) -
          h (((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), g (ω k.1)))) =
    (bootSampleLaw n ω).map (fun y : Fin (n + 1) → MallowsBinomialSample J ↦
      √((n : ℝ) + 1) * (h (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), g (y i)) -
        h (((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), g (ω k)))) := by
  have hmg : Measurable (fun y : Fin (n + 1) → MallowsBinomialSample J ↦ fun i ↦ g (y i)) :=
    measurable_pi_iff.mpr fun i ↦ (Measurable.of_discrete (f := g)).comp (measurable_pi_apply i)
  have houter : Measurable (fun z : Fin (n + 1) → ℝ ↦ √((n : ℝ) + 1) *
      (h (((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), z i) -
        h (((n : ℝ) + 1)⁻¹ * ∑ k : Fin (n + 1), g (ω k.1)))) :=
    measurable_const.mul ((hh.comp (measurable_const.mul
      (Finset.measurable_fun_sum Finset.univ fun i _ ↦ measurable_pi_apply i))).sub
      measurable_const)
  have hmap : (bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ g (ω k.1)) =
      (bootSampleLaw n ω).map (fun y i ↦ g (y i)) := by
    rw [bootSampleLaw_def, bootstrapSampleLaw_eq_map_uniformOn,
      bootstrapSampleLaw_eq_map_uniformOn, Measure.map_map hmg (measurable_of_finite _)]; rfl
  rw [hmap, Measure.map_map houter hmg]; congr 1; ext y
  simp only [Function.comp_apply, Fin.sum_univ_eq_sum_range (fun k ↦ g (ω k)) (n + 1)]

private lemma iIndepFun_and_identDistrib_eval_mallowsBinomial {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (p₀ : Fin J → ℝ) (θ₀ : ℝ) (g : MallowsBinomialSample J → ℝ) :
    (Pairwise fun k l ↦ (fun ω : ℕ → MallowsBinomialSample J ↦ g (ω k))
      ⟂ᵢ[mallowsBinomialInfiniteMeasure J M p₀ θ₀]
      (fun ω : ℕ → MallowsBinomialSample J ↦ g (ω l))) ∧
    (∀ k : ℕ, IdentDistrib (fun ω : ℕ → MallowsBinomialSample J ↦ g (ω k))
      (fun ω : ℕ → MallowsBinomialSample J ↦ g (ω 0))
      (mallowsBinomialInfiniteMeasure J M p₀ θ₀)
      (mallowsBinomialInfiniteMeasure J M p₀ θ₀)) ∧
    MeasurePreserving (fun ω : ℕ → MallowsBinomialSample J ↦ ω 0)
      (mallowsBinomialInfiniteMeasure J M p₀ θ₀) (mallowsBinomialMeasure J M p₀ θ₀) := by
  rw [mallowsBinomialInfiniteMeasure_def]
  exact ⟨fun _ _ hkl ↦ ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ mallowsBinomialMeasure J M p₀ θ₀)).comp
      (fun _ ↦ g) (fun _ ↦ Measurable.of_discrete)).indepFun hkl,
    fun k ↦ (Measure.identDistrib_eval_infinitePi
      (mallowsBinomialMeasure J M p₀ θ₀) k 0).comp (Measurable.of_discrete (f := g)),
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ mallowsBinomialMeasure J M p₀ θ₀) 0⟩

private lemma ae_tendsto_kolmogorovCdfDist_of_boot_coupling {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (p₀ : Fin J → ℝ) (θ₀ : ℝ) {v : ℝ≥0}
    {U V : (n : ℕ) → (Fin (n + 1) → MallowsBinomialSample J) →
      (ℕ → MallowsBinomialSample J) → ℝ}
    {B : (n : ℕ) → (ℕ → MallowsBinomialSample J) → Set (Fin (n + 1) → MallowsBinomialSample J)}
    (hB_tendsto : ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      Tendsto (fun n ↦ (bootSampleLaw n ω).real (B n ω)) atTop (𝓝 0))
    (hV_tendsto : ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      Tendsto (fun n ↦ kolmogorovCdfDist
        (cdf ((bootSampleLaw n ω).map (fun y ↦ V n y ω))) (cdf (gaussianReal 0 v))) atTop (𝓝 0))
    (hsub : ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ᶠ n in atTop,
      {y | U n y ω ≠ V n y ω} ⊆ B n ω) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      Tendsto (fun n ↦ kolmogorovCdfDist
        (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ ω k.1)).map
          (fun y ↦ U n y ω))) (cdf (gaussianReal 0 v))) atTop (𝓝 0) := by
  filter_upwards [hB_tendsto, hV_tendsto, hsub] with ω hBω hVω hsubω
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ kolmogorovCdfDist_nonneg _ _) ?_
    (by simpa only [add_zero] using hBω.add hVω)
  filter_upwards [hsubω] with n hn; rw [← bootSampleLaw_def]
  exact kolmogorovCdfDist_map_le_add_measureReal_ne
    Measurable.of_discrete Measurable.of_discrete hn (gaussianReal 0 v)

private lemma measurable_canonicalMLE_fst {J M : ℕ} (a b c d : ℝ) (I : ℕ) (j : Fin J)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))] :
    Measurable fun ω ↦ (canonicalMLE J M a b c d I ω).1 j :=
  (measurable_pi_apply j).comp (measurable_fst.comp (measurable_canonicalMLE J M a b c d I))

private lemma measurable_canonicalMLE_snd {J M : ℕ} (a b c d : ℝ) (I : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))] :
    Measurable fun ω ↦ (canonicalMLE J M a b c d I ω).2 :=
  measurable_snd.comp (measurable_canonicalMLE J M a b c d I)

private lemma asympVar_fst_ne_zero {J M : ℕ} (hM : 1 ≤ M) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {p₀ : Fin J → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (j : Fin J) :
    (p₀ j * (1 - p₀ j) / (M : ℝ)).toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr (div_pos
    (mul_pos (ha.trans_lt (hp₀ j).1) (sub_pos.mpr ((hp₀ j).2.trans_le hb)))
    (Nat.cast_pos.mpr hM))).ne'

private lemma asympVar_snd_ne_zero {J : ℕ} (hJ : 2 ≤ J) (θ₀ : ℝ) :
    (dispersionAsympVar J θ₀).toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr (dispersionAsympVar_pos hJ θ₀)).ne'

private lemma measurePreserving_eval_zero_mallowsBinomial {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] (p₀ : Fin J → ℝ) (θ₀ : ℝ) :
    MeasurePreserving (fun ω : ℕ → MallowsBinomialSample J ↦ ω 0)
      (mallowsBinomialInfiniteMeasure J M p₀ θ₀) (mallowsBinomialMeasure J M p₀ θ₀) := by
  rw [mallowsBinomialInfiniteMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ mallowsBinomialMeasure J M p₀ θ₀) 0

private lemma variance_rating_div_eval_zero {J M : ℕ} (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] {p₀ : Fin J → ℝ}
    (hp₀ : ∀ j, p₀ j ∈ Set.Icc (0 : ℝ) 1) (θ₀ : ℝ) (j : Fin J) :
    Var[fun ω : ℕ → MallowsBinomialSample J ↦ ((ω 0).1 j : ℝ) / (M : ℝ);
      mallowsBinomialInfiniteMeasure J M p₀ θ₀] = p₀ j * (1 - p₀ j) / (M : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hcoord : Measurable (fun z : MallowsBinomialSample J ↦ (z.1 j : ℝ)) :=
    Measurable.of_discrete.comp ((measurable_pi_apply j).comp measurable_fst)
  have hfun : (fun ω : ℕ → MallowsBinomialSample J ↦ ((ω 0).1 j : ℝ) / (M : ℝ)) =
      fun ω ↦ (M : ℝ)⁻¹ * (fun z : MallowsBinomialSample J ↦ (z.1 j : ℝ)) (ω 0) :=
    funext fun ω ↦ div_eq_inv_mul _ _
  rw [hfun, variance_const_mul,
    (measurePreserving_eval_zero_mallowsBinomial p₀ θ₀).variance_fun_comp hcoord.aemeasurable,
    variance_rating_mallowsBinomialMeasure hp₀ θ₀ j]; field_simp [hM_ne]

private lemma variance_kendallTauDist_eval_zero {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (p₀ : Fin J → ℝ) (θ₀ : ℝ) :
    Var[fun ω : ℕ → MallowsBinomialSample J ↦ (kendallTauDist (ω 0).2 (consensusRanking p₀) : ℝ);
      mallowsBinomialInfiniteMeasure J M p₀ θ₀] = mallowsVar J θ₀ := by
  have hmp_snd : MeasurePreserving Prod.snd (mallowsBinomialMeasure J M p₀ θ₀)
      (mallowsMeasure J (consensusRanking p₀) θ₀) := by
    rw [mallowsBinomialMeasure_def]; exact MeasureTheory.measurePreserving_snd
  have hcomp := (hmp_snd.comp (measurePreserving_eval_zero_mallowsBinomial p₀ θ₀)).variance_fun_comp
    (Measurable.of_discrete (f := fun ρ : Equiv.Perm (Fin J) ↦
      (kendallTauDist ρ (consensusRanking p₀) : ℝ))).aemeasurable
  dsimp only [Function.comp_apply] at hcomp
  rw [hcomp, variance_kendallTauDist_mallowsMeasure J (consensusRanking p₀) θ₀]

/-- **Almost-sure nonparametric bootstrap validity for $\hat{p}_{n+1, j}$** (§3.3): a.s. under
`mallowsBinomialInfiniteMeasure J M p₀ θ₀`, the Kolmogorov distance between the conditional
bootstrap CDF of $\sqrt{n + 1}(\hat{p}^*_{n+1, j} - \hat{p}_{n+1, j})$ and
$\mathcal{N}(0, p_{0j}(1 - p_{0j}) / M)$ converges to $0$. -/
theorem ae_tendsto_kolmogorovCdfDist_bootstrap_canonicalMLE_fst {J M : ℕ} (hJ : 2 ≤ J) (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) (j : Fin J) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      Tendsto (fun n : ℕ ↦ kolmogorovCdfDist
        (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ ω k.1)).map
          (fun y : Fin (n + 1) → MallowsBinomialSample J ↦
            √((n : ℝ) + 1) * ((bootCanonicalMLE J M a b c d n y).1 j -
              (canonicalMLE J M a b c d (n + 1) ω).1 j))))
        (cdf (gaussianReal 0 (p₀ j * (1 - p₀ j) / (M : ℝ)).toNNReal)))
        atTop (𝓝 0) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let g_q : MallowsBinomialSample J → ℝ := fun z ↦ (z.1 j : ℝ) / (M : ℝ)
  let X : ℕ → (ℕ → MallowsBinomialSample J) → ℝ := fun k ω ↦ g_q (ω k)
  obtain ⟨hindep, hident, _⟩ := iIndepFun_and_identDistrib_eval_mallowsBinomial (M := M) p₀ θ₀ g_q
  have hX0_mem : MemLp (X 0) 2 (mallowsBinomialInfiniteMeasure J M p₀ θ₀) := by
    refine MemLp.of_bound ((Measurable.of_discrete (f := g_q)).comp
      (measurable_pi_apply 0)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_mallowsBinomialInfiniteMeasure_le J M p₀ θ₀] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hM_pos.le)]
    exact (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hω 0 j))
  have hvar_raw : Var[X 0; mallowsBinomialInfiniteMeasure J M p₀ θ₀] =
      p₀ j * (1 - p₀ j) / (M : ℝ) :=
    variance_rating_div_eval_zero hM (fun k ↦ ⟨ha.trans (hp₀ k).1.le, (hp₀ k).2.le.trans hb⟩) θ₀ j
  have hvar_eq : Var[X 0; mallowsBinomialInfiniteMeasure J M p₀ θ₀].toNNReal =
      (p₀ j * (1 - p₀ j) / (M : ℝ)).toNNReal := by rw [hvar_raw]
  have hvar_ne : Var[X 0; mallowsBinomialInfiniteMeasure J M p₀ θ₀] ≠ 0 := by
    rw [hvar_raw]
    exact (div_pos (mul_pos (ha.trans_lt (hp₀ j).1) (sub_pos.mpr ((hp₀ j).2.trans_le hb)))
      hM_pos).ne'
  have hbf := bickelFreedman_ae_tendsto_kolmogorovCdfDist_sampleMean (r := id) tendsto_id
    hX0_mem hvar_ne hindep hident
  refine ae_tendsto_kolmogorovCdfDist_of_boot_coupling p₀ θ₀
    (V := fun n y ω ↦
      √((n : ℝ) + 1) * (bootQualityMean M n y j - avgRating ω (n + 1) j / (M : ℝ)))
    (ae_tendsto_bootstrapSampleLaw_bootCanonicalMLE_ne hJ hM ha hb hc hp₀ hθ₀ hp₀_pw) ?_ ?_
  · filter_upwards [hbf] with ω hbfω
    rw [hvar_eq] at hbfω; refine hbfω.congr fun n ↦ ?_; congr 2
    have hmap := bootstrapSampleLaw_map_comp_mean g_q measurable_id n ω
    dsimp only [id_eq] at hmap
    dsimp only [X, id_eq]; rw [hmap]; congr 1; ext y
    simp only [g_q, bootQualityMean, avgRating_def, Nat.cast_add, Nat.cast_one,
      ← Finset.sum_div, mul_div_assoc]
  · filter_upwards [ae_eventually_canonicalMLE_fst_eq_avgRating_div
      hJ hM ha hb hc hp₀ hθ₀ hp₀_pw] with ω hfstω
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hfstω] with n hn y hy heq
    apply hy; rw [heq]; dsimp only; rw [hn j]

/-- **In-probability nonparametric bootstrap validity for the quality MLE $\hat{p}_{n+1, j}$**. -/
theorem tendstoInMeasure_kolmogorovCdfDist_bootstrap_canonicalMLE_fst {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M) [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) (j : Fin J) :
    TendstoInMeasure (mallowsBinomialInfiniteMeasure J M p₀ θ₀)
      (fun n ω ↦ kolmogorovCdfDist
        (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ ω k.1)).map
          (fun y : Fin (n + 1) → MallowsBinomialSample J ↦
            √((n : ℝ) + 1) * ((bootCanonicalMLE J M a b c d n y).1 j -
              (canonicalMLE J M a b c d (n + 1) ω).1 j))))
        (cdf (gaussianReal 0 (p₀ j * (1 - p₀ j) / (M : ℝ)).toNNReal)))
      atTop (fun _ ↦ 0) :=
  tendstoInMeasure_kolmogorovCdfDist_boot_of_ae p₀ θ₀
    (fun n ↦ measurable_const.mul
      (((Measurable.of_discrete (f := fun y : Fin (n + 1) → MallowsBinomialSample J ↦
        (bootCanonicalMLE J M a b c d n y).1 j)).comp measurable_fst).sub
        ((measurable_canonicalMLE_fst a b c d (n + 1) j).comp measurable_snd)))
    (asympVar_fst_ne_zero hM ha hb hp₀ j)
    (ae_tendsto_kolmogorovCdfDist_bootstrap_canonicalMLE_fst hJ hM ha hb hc hp₀ hθ₀ hp₀_pw j)

/-- **Almost-sure nonparametric bootstrap validity for $\hat{\theta}_{n+1}$** (§3.3): a.s. under
`mallowsBinomialInfiniteMeasure J M p₀ θ₀`, the Kolmogorov distance between the conditional
bootstrap CDF of $\sqrt{n + 1}(\hat{\theta}^*_{n+1} - \hat{\theta}_{n+1})$ and
$\mathcal{N}(0, \mathrm{dispersionAsympVar}\ J\ \theta_0)$ converges to $0$. -/
theorem ae_tendsto_kolmogorovCdfDist_bootstrap_canonicalMLE_snd {J M : ℕ} (hJ : 2 ≤ J) (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      Tendsto (fun n : ℕ ↦ kolmogorovCdfDist
        (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ ω k.1)).map
          (fun y : Fin (n + 1) → MallowsBinomialSample J ↦
            √((n : ℝ) + 1) * ((bootCanonicalMLE J M a b c d n y).2 -
              (canonicalMLE J M a b c d (n + 1) ω).2))))
        (cdf (gaussianReal 0 (dispersionAsympVar J θ₀).toNNReal)))
        atTop (𝓝 0) := by
  let g_d : MallowsBinomialSample J → ℝ :=
    fun z ↦ (kendallTauDist z.2 (consensusRanking p₀) : ℝ)
  let D : ℕ → (ℕ → MallowsBinomialSample J) → ℝ := fun k ω ↦ g_d (ω k)
  obtain ⟨hindep, hident, hmp0⟩ :=
    iIndepFun_and_identDistrib_eval_mallowsBinomial (M := M) p₀ θ₀ g_d
  have hD0_mem : MemLp (D 0) 2 (mallowsBinomialInfiniteMeasure J M p₀ θ₀) :=
    MemLp.of_bound ((Measurable.of_discrete (f := g_d)).comp
      (measurable_pi_apply 0)).aestronglyMeasurable (J.choose 2 : ℝ) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (kendallTauDist_le_choose_two (ω 0).2 _))
  have hD0_mean : ∫ ω, D 0 ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀ = mallowsKappa J θ₀ := by
    change ∫ ω, g_d (ω 0) ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀ = _
    rw [← integral_map hmp0.measurable.aemeasurable
        (Measurable.of_discrete (f := g_d)).aestronglyMeasurable,
      hmp0.map_eq, integral_kendallTauDist_mallowsBinomialMeasure_consensus p₀ θ₀]
  have hD0_var : Var[D 0; mallowsBinomialInfiniteMeasure J M p₀ θ₀] = mallowsVar J θ₀ :=
    variance_kendallTauDist_eval_zero p₀ θ₀
  let g' : ℝ → ℝ := fun u ↦ -(mallowsVar J (mallowsKappaInv J u))⁻¹
  have hg_meas : Measurable (mallowsKappaInv J) := by
    classical
    rw [show mallowsKappaInv J =
        (Set.Ioo (0 : ℝ) (J.choose 2 : ℝ)).piecewise (mallowsKappaInv J) 0 from funext fun u ↦ by
      by_cases hu : u ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ) <;> simp [mallowsKappaInv_def, hu]]
    exact ContinuousOn.measurable_piecewise
      (continuousOn_mallowsKappaInv hJ) continuousOn_const measurableSet_Ioo
  have hμ_mem : ∫ ω, D 0 ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀ ∈
      Set.Ioo (0 : ℝ) (J.choose 2 : ℝ) := by
    rw [hD0_mean]; exact ⟨mallowsKappa_pos hJ θ₀, mallowsKappa_lt_choose_two hJ θ₀⟩
  have hg'_at : g' (∫ ω, D 0 ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀) =
      -(mallowsVar J θ₀)⁻¹ := by simp [g', hD0_mean, mallowsKappaInv_mallowsKappa hJ θ₀]
  have hg'_cont : ContinuousAt g' (∫ ω, D 0 ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀) := by
    have hsum_cont : Continuous fun x : ℝ ↦
        ∑ σ : Equiv.Perm (Fin J),
          (PaperLib.Equiv.Perm.invCount σ : ℝ) ^ 2 *
            Real.exp (-x * (PaperLib.Equiv.Perm.invCount σ : ℝ)) := by
      classical
      induction (Finset.univ : Finset (Equiv.Perm (Fin J))) using Finset.induction_on with
      | empty => simp only [sum_empty]; exact continuous_const
      | insert σ s hσ ih =>
        simp_rw [Finset.sum_insert hσ]
        exact (continuous_const.mul (Real.continuous_exp.comp
          (continuous_id.neg.mul continuous_const))).add ih
    have hvar_cont : Continuous (mallowsVar J) := by
      rw [funext (mallowsVar_eq_secondMoment_sub_sq J)]; simp_rw [mallowsPsiDeriv2_def]
      exact (hsum_cont.div (contDiff_mallowsPsi J).continuous (mallowsPsi_ne_zero J)).sub
        ((continuous_mallowsKappa J).pow 2)
    exact ((hvar_cont.continuousAt.comp (continuousAt_mallowsKappaInv hJ hμ_mem)).inv₀
      (mallowsVar_pos hJ _).ne').neg
  have hv_nnreal :
      (g' (∫ ω, D 0 ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀) ^ 2 *
        Var[D 0; mallowsBinomialInfiniteMeasure J M p₀ θ₀]).toNNReal =
      (dispersionAsympVar J θ₀).toNNReal := by
    congr 1; simp only [hg'_at, hD0_var, dispersionAsympVar_def, mul_comm (mallowsVar J θ₀)]
  dsimp only [g'] at hv_nnreal
  have hbf := bickelFreedman_ae_tendsto_kolmogorovCdfDist_comp_sampleMean (r := id) tendsto_id
    hD0_mem (by rw [hD0_var]; exact (mallowsVar_pos hJ θ₀).ne') hindep hident hg_meas
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hμ_mem) fun u hu ↦
      hasDerivAt_mallowsKappaInv hJ hu) hg'_cont
    (neg_ne_zero.mpr (inv_ne_zero (mallowsVar_pos hJ _).ne'))
  refine ae_tendsto_kolmogorovCdfDist_of_boot_coupling p₀ θ₀
    (V := fun n y ω ↦ √((n : ℝ) + 1) * (mallowsKappaInv J (bootKendallMean p₀ n y) -
      mallowsKappaInv J (avgKendallDist ω (n + 1) (consensusRanking p₀))))
    (ae_tendsto_bootstrapSampleLaw_bootCanonicalMLE_ne hJ hM ha hb hc hp₀ hθ₀ hp₀_pw) ?_ ?_
  · filter_upwards [hbf] with ω hbfω
    rw [hv_nnreal] at hbfω; refine hbfω.congr fun n ↦ ?_; congr 2
    dsimp only [D, id_eq]; rw [bootstrapSampleLaw_map_comp_mean g_d hg_meas n ω]; congr 1; ext y
    simp only [g_d, bootKendallMean, avgKendallDist_def, Nat.cast_add, Nat.cast_one]
  · filter_upwards [ae_eventually_canonicalMLE_snd_eq_mallowsKappaInv
      hJ hM ha hb hc hp₀ hθ₀ hp₀_pw] with ω hsndω
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hsndω] with n hn y hy heq
    apply hy; rw [heq]; dsimp only; rw [hn.2.2]

/-- **In-probability nonparametric bootstrap validity for the dispersion MLE
$\hat{\theta}_{n+1}$**. -/
theorem tendstoInMeasure_kolmogorovCdfDist_bootstrap_canonicalMLE_snd {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M) [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) :
    TendstoInMeasure (mallowsBinomialInfiniteMeasure J M p₀ θ₀)
      (fun n ω ↦ kolmogorovCdfDist
        (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun k : Fin (n + 1) ↦ ω k.1)).map
          (fun y : Fin (n + 1) → MallowsBinomialSample J ↦
            √((n : ℝ) + 1) * ((bootCanonicalMLE J M a b c d n y).2 -
              (canonicalMLE J M a b c d (n + 1) ω).2))))
        (cdf (gaussianReal 0 (dispersionAsympVar J θ₀).toNNReal)))
      atTop (fun _ ↦ 0) :=
  tendstoInMeasure_kolmogorovCdfDist_boot_of_ae p₀ θ₀
    (fun n ↦ measurable_const.mul
      (((Measurable.of_discrete (f := fun y : Fin (n + 1) → MallowsBinomialSample J ↦
        (bootCanonicalMLE J M a b c d n y).2)).comp measurable_fst).sub
        ((measurable_canonicalMLE_snd a b c d (n + 1)).comp measurable_snd)))
    (asympVar_snd_ne_zero hJ θ₀)
    (ae_tendsto_kolmogorovCdfDist_bootstrap_canonicalMLE_snd hJ hM ha hb hc hp₀ hθ₀ hp₀_pw)

end BootstrapValidity

/-! ### 3. Marginal Bootstrap CI Coverage and §4 Hypercube Region Guarantee -/

section BootstrapConfidenceRegions

private lemma tendsto_measureReal_gt_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} (hf_nonneg : ∀ n ω, 0 ≤ f n ω)
    (hf : TendstoInMeasure P f atTop (fun _ ↦ 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ < f n ω}) atTop (𝓝 0) := by
  have hm_real : Tendsto (fun n ↦ P.real {ω | δ ≤ dist (f n ω) 0}) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((tendstoInMeasure_iff_dist.mp hf) δ hδ)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (fun ω hω ↦ ?_)
    (measure_ne_top P _)) hm_real
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg n ω)] at hω ⊢
  exact hω.le

private lemma tendstoInDistribution_canonicalMLE_fst_succ {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M) [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) (j : Fin J) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦
      √((n : ℝ) + 1) * ((canonicalMLE J M a b c d (n + 1) ω).1 j - p₀ j))
      atTop (id : ℝ → ℝ) (fun _ ↦ mallowsBinomialInfiniteMeasure J M p₀ θ₀)
      (gaussianReal 0 (p₀ j * (1 - p₀ j) / (M : ℝ)).toNNReal) := by
  have hclt := tendstoInDistribution_canonicalMLE_fst hJ hM ha hb hc hp₀ hθ₀ hp₀_pw j HasLaw.id
  rw [show (fun (n : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦
        √((n : ℝ) + 1) * ((canonicalMLE J M a b c d (n + 1) ω).1 j - p₀ j)) =
      fun (n : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦
        √(((n + 1 : ℕ) : ℝ)) * ((canonicalMLE J M a b c d (n + 1) ω).1 j - p₀ j) from
    funext fun n ↦ funext fun ω ↦ by rw [Nat.cast_add, Nat.cast_one]]
  exact ⟨fun n ↦ hclt.forall_aemeasurable (n + 1), hclt.aemeasurable_limit,
    hclt.tendsto.comp (tendsto_add_atTop_nat 1)⟩

private lemma tendstoInDistribution_canonicalMLE_snd_succ {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M) [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦
      √((n : ℝ) + 1) * ((canonicalMLE J M a b c d (n + 1) ω).2 - θ₀))
      atTop (id : ℝ → ℝ) (fun _ ↦ mallowsBinomialInfiniteMeasure J M p₀ θ₀)
      (gaussianReal 0 (dispersionAsympVar J θ₀).toNNReal) := by
  let vm : ℝ≥0 := ⟨mallowsVar J θ₀, mallowsVar_nonneg J θ₀⟩
  let vv : ℝ≥0 := ⟨dispersionAsympVar J θ₀, (dispersionAsympVar_pos hJ θ₀).le⟩
  have hv_eq : vv = (dispersionAsympVar J θ₀).toNNReal :=
    Subtype.ext (Real.coe_toNNReal _ (dispersionAsympVar_pos hJ θ₀).le).symm
  have hclt := tendstoInDistribution_canonicalMLE_snd hJ hM ha hb hc hp₀ hθ₀ hp₀_pw
    (HasLaw.id (μ := gaussianReal 0 vm)) (HasLaw.id (μ := gaussianReal 0 vv))
  rw [← hv_eq, show (fun (n : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦
        √((n : ℝ) + 1) * ((canonicalMLE J M a b c d (n + 1) ω).2 - θ₀)) =
      fun (n : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦
        √(((n + 1 : ℕ) : ℝ)) * ((canonicalMLE J M a b c d (n + 1) ω).2 - θ₀) from
    funext fun n ↦ funext fun ω ↦ by rw [Nat.cast_add, Nat.cast_one]]
  exact ⟨fun n ↦ hclt.forall_aemeasurable (n + 1), hclt.aemeasurable_limit,
    hclt.tendsto.comp (tendsto_add_atTop_nat 1)⟩

private lemma tendsto_prob_kolmogorovCdfDist_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F G : ℕ → Ω → StieltjesFunction ℝ}
    (hf : TendstoInMeasure P (fun n ω ↦ kolmogorovCdfDist (F n ω) (G n ω)) atTop (fun _ ↦ 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F n ω) (G n ω)}) atTop (𝓝 0) :=
  tendsto_measureReal_gt_of_tendstoInMeasure (fun _ _ ↦ kolmogorovCdfDist_nonneg _ _) hf hδ

private lemma tendsto_boot_percentileCI {J : ℕ} [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] {P : Measure (ℕ → MallowsBinomialSample J)}
    [IsProbabilityMeasure P] {T : (n : ℕ) → (Fin (n + 1) → MallowsBinomialSample J) → ℝ}
    {θ_hat : (n : ℕ) → (ℕ → MallowsBinomialSample J) → ℝ} {θ₀ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) * (θ_hat n ω - θ₀))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v))
    (hboot : TendstoInMeasure P (fun n ω ↦ kolmogorovCdfDist
      (cdf ((bootSampleLaw n ω).map fun y ↦ √((n : ℝ) + 1) * (T n y - θ_hat n ω)))
      (cdf (gaussianReal 0 v))) atTop (fun _ ↦ 0))
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₁ + α₂ < 1) :
    Tendsto (fun n : ℕ ↦ P.real {ω | θ₀ ∈ Set.Icc
      (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
        (T n))) α₁)
      (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
        (T n))) (1 - α₂))}) atTop (𝓝 (1 - α₁ - α₂)) :=
  tendsto_measureReal_mem_Icc_percentileBootstrapCI_of_map bootSampleLaw
    (Eventually.of_forall fun _ ↦ Real.sqrt_pos.mpr (by positivity))
    (fun n _ y ↦ T n y) (fun n _ ↦ (Measurable.of_discrete (f := T n)).aemeasurable) hv hclt
    (fun _ ↦ tendsto_prob_kolmogorovCdfDist_gt hboot) hα₁ hα₂ hα_sum

private lemma tendsto_boot_basicCI {J : ℕ} [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] {P : Measure (ℕ → MallowsBinomialSample J)}
    [IsProbabilityMeasure P] {T : (n : ℕ) → (Fin (n + 1) → MallowsBinomialSample J) → ℝ}
    {θ_hat : (n : ℕ) → (ℕ → MallowsBinomialSample J) → ℝ} {θ₀ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) * (θ_hat n ω - θ₀))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v))
    (hboot : TendstoInMeasure P (fun n ω ↦ kolmogorovCdfDist
      (cdf ((bootSampleLaw n ω).map fun y ↦ √((n : ℝ) + 1) * (T n y - θ_hat n ω)))
      (cdf (gaussianReal 0 v))) atTop (fun _ ↦ 0))
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₁ + α₂ < 1) :
    Tendsto (fun n : ℕ ↦ P.real {ω | θ₀ ∈ Set.Icc
      (2 * θ_hat n ω - genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1))
        fun k : Fin (n + 1) ↦ ω k.1).map (T n))) (1 - α₂))
      (2 * θ_hat n ω - genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1))
        fun k : Fin (n + 1) ↦ ω k.1).map (T n))) α₁)}) atTop (𝓝 (1 - α₁ - α₂)) :=
  tendsto_measureReal_mem_Icc_basicBootstrapCI_of_map bootSampleLaw
    (Eventually.of_forall fun _ ↦ Real.sqrt_pos.mpr (by positivity))
    (fun n _ y ↦ T n y) (fun n _ ↦ (Measurable.of_discrete (f := T n)).aemeasurable) hv hclt
    (fun _ ↦ tendsto_prob_kolmogorovCdfDist_gt hboot) hα₁ hα₂ hα_sum

/-- **Asymptotic marginal coverage of the nonparametric percentile bootstrap CI for $p_{0j}$**. -/
theorem tendsto_measureReal_mem_Icc_bootstrap_percentileCI_canonicalMLE_fst {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M) [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) (j : Fin J)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₁ + α₂ < 1) :
    Tendsto (fun n : ℕ ↦ (mallowsBinomialInfiniteMeasure J M p₀ θ₀).real
      {ω | p₀ j ∈ Set.Icc
        (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
          fun y ↦ (bootCanonicalMLE J M a b c d n y).1 j)) α₁)
        (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
          fun y ↦ (bootCanonicalMLE J M a b c d n y).1 j)) (1 - α₂))})
      atTop (𝓝 (1 - α₁ - α₂)) :=
  tendsto_boot_percentileCI (asympVar_fst_ne_zero hM ha hb hp₀ j)
    (tendstoInDistribution_canonicalMLE_fst_succ hJ hM ha hb hc hp₀ hθ₀ hp₀_pw j)
    (tendstoInMeasure_kolmogorovCdfDist_bootstrap_canonicalMLE_fst hJ hM ha hb hc hp₀ hθ₀ hp₀_pw j)
    hα₁ hα₂ hα_sum

/-- **Asymptotic marginal coverage of the nonparametric basic (Hall) bootstrap CI for $p_{0j}$**. -/
theorem tendsto_measureReal_mem_Icc_bootstrap_basicCI_canonicalMLE_fst {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M) [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) (j : Fin J)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₁ + α₂ < 1) :
    Tendsto (fun n : ℕ ↦ (mallowsBinomialInfiniteMeasure J M p₀ θ₀).real
      {ω | p₀ j ∈ Set.Icc
        (2 * (canonicalMLE J M a b c d (n + 1) ω).1 j -
          genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
            fun y ↦ (bootCanonicalMLE J M a b c d n y).1 j)) (1 - α₂))
        (2 * (canonicalMLE J M a b c d (n + 1) ω).1 j -
          genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
            fun y ↦ (bootCanonicalMLE J M a b c d n y).1 j)) α₁)})
      atTop (𝓝 (1 - α₁ - α₂)) :=
  tendsto_boot_basicCI (asympVar_fst_ne_zero hM ha hb hp₀ j)
    (tendstoInDistribution_canonicalMLE_fst_succ hJ hM ha hb hc hp₀ hθ₀ hp₀_pw j)
    (tendstoInMeasure_kolmogorovCdfDist_bootstrap_canonicalMLE_fst hJ hM ha hb hc hp₀ hθ₀ hp₀_pw j)
    hα₁ hα₂ hα_sum

/-- **Asymptotic marginal coverage of the nonparametric percentile bootstrap CI for $\theta_0$**. -/
theorem tendsto_measureReal_mem_Icc_bootstrap_percentileCI_canonicalMLE_snd {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M) [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₁ + α₂ < 1) :
    Tendsto (fun n : ℕ ↦ (mallowsBinomialInfiniteMeasure J M p₀ θ₀).real
      {ω | θ₀ ∈ Set.Icc
        (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
          fun y ↦ (bootCanonicalMLE J M a b c d n y).2)) α₁)
        (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
          fun y ↦ (bootCanonicalMLE J M a b c d n y).2)) (1 - α₂))})
      atTop (𝓝 (1 - α₁ - α₂)) :=
  tendsto_boot_percentileCI (asympVar_snd_ne_zero hJ θ₀)
    (tendstoInDistribution_canonicalMLE_snd_succ hJ hM ha hb hc hp₀ hθ₀ hp₀_pw)
    (tendstoInMeasure_kolmogorovCdfDist_bootstrap_canonicalMLE_snd hJ hM ha hb hc hp₀ hθ₀ hp₀_pw)
    hα₁ hα₂ hα_sum

/-- **Asymptotic marginal coverage of the basic (Hall) bootstrap CI for $\theta_0$**. -/
theorem tendsto_measureReal_mem_Icc_bootstrap_basicCI_canonicalMLE_snd {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M) [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₁ + α₂ < 1) :
    Tendsto (fun n : ℕ ↦ (mallowsBinomialInfiniteMeasure J M p₀ θ₀).real
      {ω | θ₀ ∈ Set.Icc
        (2 * (canonicalMLE J M a b c d (n + 1) ω).2 -
          genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
            fun y ↦ (bootCanonicalMLE J M a b c d n y).2)) (1 - α₂))
        (2 * (canonicalMLE J M a b c d (n + 1) ω).2 -
          genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
            fun y ↦ (bootCanonicalMLE J M a b c d n y).2)) α₁)})
      atTop (𝓝 (1 - α₁ - α₂)) :=
  tendsto_boot_basicCI (asympVar_snd_ne_zero hJ θ₀)
    (tendstoInDistribution_canonicalMLE_snd_succ hJ hM ha hb hc hp₀ hθ₀ hp₀_pw)
    (tendstoInMeasure_kolmogorovCdfDist_bootstrap_canonicalMLE_snd hJ hM ha hb hc hp₀ hθ₀ hp₀_pw)
    hα₁ hα₂ hα_sum

private lemma eventually_measureReal_mem_hypercube_of_marginal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : ℕ} {p₀ : Fin J → ℝ} {θ₀ : ℝ}
    {L_p U_p : ℕ → Ω → Fin J → ℝ} {L_θ U_θ : ℕ → Ω → ℝ}
    (hL_p : ∀ n j, Measurable fun ω ↦ L_p n ω j) (hU_p : ∀ n j, Measurable fun ω ↦ U_p n ω j)
    (hL_θ : ∀ n, Measurable (L_θ n)) (hU_θ : ∀ n, Measurable (U_θ n))
    {α ε : ℝ} (hε : 0 < ε)
    (hcov_p : ∀ j : Fin J, Tendsto (fun n : ℕ ↦
      P.real {ω | p₀ j ∈ Set.Icc (L_p n ω j) (U_p n ω j)}) atTop (𝓝 (1 - α)))
    (hcov_θ : Tendsto (fun n : ℕ ↦
      P.real {ω | θ₀ ∈ Set.Icc (L_θ n ω) (U_θ n ω)}) atTop (𝓝 (1 - α))) :
    ∀ᶠ n : ℕ in atTop,
      1 - ((J : ℝ) + 1) * α - ε ≤
        P.real {ω | (p₀, θ₀) ∈
          (Set.pi Set.univ fun j ↦ Set.Icc (L_p n ω j) (U_p n ω j)) ×ˢ
            Set.Icc (L_θ n ω) (U_θ n ω)} := by
  let A : ℕ → Fin J → Set Ω := fun n j ↦ {ω | p₀ j ∈ Set.Icc (L_p n ω j) (U_p n ω j)}
  let B : ℕ → Set Ω := fun n ↦ {ω | θ₀ ∈ Set.Icc (L_θ n ω) (U_θ n ω)}
  have hm_p : ∀ n j, MeasurableSet (A n j) := fun n j ↦
    (measurableSet_le (hL_p n j) measurable_const).inter
      (measurableSet_le measurable_const (hU_p n j))
  have hm_θ : ∀ n, MeasurableSet (B n) := fun n ↦
    (measurableSet_le (hL_θ n) measurable_const).inter (measurableSet_le measurable_const (hU_θ n))
  have herr_tendsto : Tendsto (fun n : ℕ ↦
      (∑ j : Fin J, (1 - P.real (A n j))) + (1 - P.real (B n))) atTop (𝓝 (((J : ℝ) + 1) * α)) := by
    have hlim : (∑ _ : Fin J, (1 - (1 - α))) + (1 - (1 - α)) = ((J : ℝ) + 1) * α := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact hlim ▸ (tendsto_finset_sum Finset.univ fun j _ ↦
      tendsto_const_nhds.sub (hcov_p j)).add (tendsto_const_nhds.sub hcov_θ)
  filter_upwards [(tendsto_order.mp herr_tendsto).2 (((J : ℝ) + 1) * α + ε) (by linarith)] with n hn
  let E : Set Ω := {ω | (p₀, θ₀) ∈
    (Set.pi Set.univ fun j ↦ Set.Icc (L_p n ω j) (U_p n ω j)) ×ˢ Set.Icc (L_θ n ω) (U_θ n ω)}
  have hE_eq : E = (⋂ j : Fin J, A n j) ∩ B n := by
    ext ω; simp only [E, A, B, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_iInter, Set.mem_inter_iff]
  have hcompl_sub : Eᶜ ⊆ (⋃ j ∈ Finset.univ, (A n j)ᶜ) ∪ (B n)ᶜ := fun ω hω ↦ by
    rw [hE_eq, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter, not_and_or] at hω
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and,
      Set.mem_compl_iff]
    exact hω.imp (fun h ↦ by push Not at h; exact h) id
  have hcompl_bound : P.real Eᶜ ≤ (∑ j : Fin J, (1 - P.real (A n j))) + (1 - P.real (B n)) := by
    refine (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans ?_)
    have hbi := measureReal_biUnion_finset_le (μ := P) Finset.univ (fun j ↦ (A n j)ᶜ)
    simp_rw [measureReal_compl_eq_one_sub (hm_p n _),
      measureReal_compl_eq_one_sub (hm_θ n)] at hbi ⊢
    linarith
  rw [measureReal_compl_eq_one_sub
    (hE_eq ▸ (MeasurableSet.iInter (hm_p n)).inter (hm_θ n))] at hcompl_bound
  change 1 - ((J : ℝ) + 1) * α - ε ≤ P.real E; linarith

private lemma measurable_genInvCdf_bootSampleLaw {J : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (n : ℕ) (T : (Fin (n + 1) → MallowsBinomialSample J) → ℝ) (β : ℝ) :
    Measurable (fun ω : ℕ → MallowsBinomialSample J ↦
      genInvCdf (cdf ((bootSampleLaw n ω).map T)) β) :=
  (Measurable.of_discrete (f := fun z : Fin (n + 1) → MallowsBinomialSample J ↦
    genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) z).map T)) β)).comp
    (measurable_pi_iff.mpr fun (k : Fin (n + 1)) ↦ measurable_pi_apply k.1)

private lemma liminf_ge_of_eventually_sub {P : ℕ → ℝ} {L : ℝ}
    (hP : ∀ n, P n ≤ 1) (hev : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop, L - ε ≤ P n) :
    L ≤ Filter.liminf P atTop :=
  le_of_forall_sub_le fun _ hε ↦ Filter.le_liminf_of_le
    ⟨1, fun _ ha ↦ let ⟨n, hn⟩ := (Filter.eventually_map.mp ha).exists; hn.trans (hP n)⟩ (hev hε)

/-- **Eventual $(J + 1)$-dimensional percentile bootstrap hypercube coverage lower bound**
(Section 4 of Pearce and Erosheva, 2022). -/
theorem eventually_measureReal_mem_hypercube_bootstrap_percentileCI_ge {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M) [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 - ((J : ℝ) + 1) * α - ε ≤
        (mallowsBinomialInfiniteMeasure J M p₀ θ₀).real
          {ω | (p₀, θ₀) ∈
            (Set.pi Set.univ fun j : Fin J ↦ Set.Icc
              (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                fun y ↦ (bootCanonicalMLE J M a b c d n y).1 j)) (α / 2))
              (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                fun y ↦ (bootCanonicalMLE J M a b c d n y).1 j)) (1 - α / 2))) ×ˢ
            Set.Icc
              (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                fun y ↦ (bootCanonicalMLE J M a b c d n y).2)) (α / 2))
              (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                fun y ↦ (bootCanonicalMLE J M a b c d n y).2)) (1 - α / 2))} :=
  eventually_measureReal_mem_hypercube_of_marginal
    (fun _ _ ↦ measurable_genInvCdf_bootSampleLaw _ _ _)
    (fun _ _ ↦ measurable_genInvCdf_bootSampleLaw _ _ _)
    (fun _ ↦ measurable_genInvCdf_bootSampleLaw _ _ _)
    (fun _ ↦ measurable_genInvCdf_bootSampleLaw _ _ _) hε
    (fun j ↦ ((sub_sub 1 (α / 2) (α / 2)).trans (congrArg (1 - ·) (add_halves α))) ▸
      tendsto_measureReal_mem_Icc_bootstrap_percentileCI_canonicalMLE_fst hJ hM ha hb hc
        hp₀ hθ₀ hp₀_pw j (half_pos hα0) (half_pos hα0) (by linarith))
    (((sub_sub 1 (α / 2) (α / 2)).trans (congrArg (1 - ·) (add_halves α))) ▸
      tendsto_measureReal_mem_Icc_bootstrap_percentileCI_canonicalMLE_snd hJ hM ha hb hc
        hp₀ hθ₀ hp₀_pw (half_pos hα0) (half_pos hα0) (by linarith))

/-- **Asymptotic `liminf` lower bound for $(J + 1)$-dimensional percentile bootstrap hypercube
coverage** (Section 4 of Pearce and Erosheva, 2022). -/
theorem liminf_measureReal_mem_hypercube_bootstrap_percentileCI {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M) [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - ((J : ℝ) + 1) * α ≤
      Filter.liminf (fun n : ℕ ↦ (mallowsBinomialInfiniteMeasure J M p₀ θ₀).real
        {ω | (p₀, θ₀) ∈
          (Set.pi Set.univ fun j : Fin J ↦ Set.Icc
            (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
              fun y ↦ (bootCanonicalMLE J M a b c d n y).1 j)) (α / 2))
            (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
              fun y ↦ (bootCanonicalMLE J M a b c d n y).1 j)) (1 - α / 2))) ×ˢ
          Set.Icc
            (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
              fun y ↦ (bootCanonicalMLE J M a b c d n y).2)) (α / 2))
            (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
              fun y ↦ (bootCanonicalMLE J M a b c d n y).2)) (1 - α / 2))}) atTop :=
  liminf_ge_of_eventually_sub
    (fun _ ↦ (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
    (eventually_measureReal_mem_hypercube_bootstrap_percentileCI_ge
      hJ hM ha hb hc hp₀ hθ₀ hp₀_pw hα0 hα1)

/-- **Eventual $(J + 1)$-dimensional basic (Hall) bootstrap hypercube coverage lower bound**
(Section 4 of Pearce and Erosheva, 2022). -/
theorem eventually_measureReal_mem_hypercube_bootstrap_basicCI_ge {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M) [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 - ((J : ℝ) + 1) * α - ε ≤
        (mallowsBinomialInfiniteMeasure J M p₀ θ₀).real
          {ω | (p₀, θ₀) ∈
            (Set.pi Set.univ fun j : Fin J ↦ Set.Icc
              (2 * (canonicalMLE J M a b c d (n + 1) ω).1 j -
                genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                  fun y ↦ (bootCanonicalMLE J M a b c d n y).1 j)) (1 - α / 2))
              (2 * (canonicalMLE J M a b c d (n + 1) ω).1 j -
                genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                  fun y ↦ (bootCanonicalMLE J M a b c d n y).1 j)) (α / 2))) ×ˢ
            Set.Icc
              (2 * (canonicalMLE J M a b c d (n + 1) ω).2 -
                genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                  fun y ↦ (bootCanonicalMLE J M a b c d n y).2)) (1 - α / 2))
              (2 * (canonicalMLE J M a b c d (n + 1) ω).2 -
                genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                  fun y ↦ (bootCanonicalMLE J M a b c d n y).2)) (α / 2))} :=
  eventually_measureReal_mem_hypercube_of_marginal
    (fun n j ↦ (measurable_const.mul (measurable_canonicalMLE_fst a b c d (n + 1) j)).sub
      (measurable_genInvCdf_bootSampleLaw n _ _))
    (fun n j ↦ (measurable_const.mul (measurable_canonicalMLE_fst a b c d (n + 1) j)).sub
      (measurable_genInvCdf_bootSampleLaw n _ _))
    (fun n ↦ (measurable_const.mul (measurable_canonicalMLE_snd a b c d (n + 1))).sub
      (measurable_genInvCdf_bootSampleLaw n _ _))
    (fun n ↦ (measurable_const.mul (measurable_canonicalMLE_snd a b c d (n + 1))).sub
      (measurable_genInvCdf_bootSampleLaw n _ _)) hε
    (fun j ↦ ((sub_sub 1 (α / 2) (α / 2)).trans (congrArg (1 - ·) (add_halves α))) ▸
      tendsto_measureReal_mem_Icc_bootstrap_basicCI_canonicalMLE_fst hJ hM ha hb hc
        hp₀ hθ₀ hp₀_pw j (half_pos hα0) (half_pos hα0) (by linarith))
    (((sub_sub 1 (α / 2) (α / 2)).trans (congrArg (1 - ·) (add_halves α))) ▸
      tendsto_measureReal_mem_Icc_bootstrap_basicCI_canonicalMLE_snd hJ hM ha hb hc
        hp₀ hθ₀ hp₀_pw (half_pos hα0) (half_pos hα0) (by linarith))

/-- **Asymptotic `liminf` lower bound for $(J + 1)$-dimensional basic (Hall) bootstrap hypercube
coverage** (Section 4 of Pearce and Erosheva, 2022). -/
theorem liminf_measureReal_mem_hypercube_bootstrap_basicCI {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M) [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - ((J : ℝ) + 1) * α ≤
      Filter.liminf (fun n : ℕ ↦ (mallowsBinomialInfiniteMeasure J M p₀ θ₀).real
        {ω | (p₀, θ₀) ∈
          (Set.pi Set.univ fun j : Fin J ↦ Set.Icc
            (2 * (canonicalMLE J M a b c d (n + 1) ω).1 j -
              genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                fun y ↦ (bootCanonicalMLE J M a b c d n y).1 j)) (1 - α / 2))
            (2 * (canonicalMLE J M a b c d (n + 1) ω).1 j -
              genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                fun y ↦ (bootCanonicalMLE J M a b c d n y).1 j)) (α / 2))) ×ˢ
          Set.Icc
            (2 * (canonicalMLE J M a b c d (n + 1) ω).2 -
              genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                fun y ↦ (bootCanonicalMLE J M a b c d n y).2)) (1 - α / 2))
            (2 * (canonicalMLE J M a b c d (n + 1) ω).2 -
              genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                fun y ↦ (bootCanonicalMLE J M a b c d n y).2)) (α / 2))}) atTop :=
  liminf_ge_of_eventually_sub
    (fun _ ↦ (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
    (eventually_measureReal_mem_hypercube_bootstrap_basicCI_ge
      hJ hM ha hb hc hp₀ hθ₀ hp₀_pw hα0 hα1)

end BootstrapConfidenceRegions

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete intended-domain witness on `Fin 3`, `M = 2`, `p₀ = ![0.1, 0.4, 0.8]`, `θ₀ = 1`
verifying strong consistency, almost-sure bootstrap validity, and the `4`-dimensional hypercube
coverage lower bound `0.80` at marginal level `1 - 0.05 = 0.95`. -/
theorem jointBootstrap_fin3_witness :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    let p₀ : Fin 3 → ℝ := ![0.1, 0.4, 0.8]; let θ₀ : ℝ := 1
    (∀ᵐ ω ∂mallowsBinomialInfiniteMeasure 3 2 p₀ θ₀,
      Tendsto (fun I ↦ canonicalMLE 3 2 0 1 0 5 I ω) atTop (𝓝 (p₀, θ₀))) ∧
    (∀ j : Fin 3, ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure 3 2 p₀ θ₀,
      Tendsto (fun n : ℕ ↦ kolmogorovCdfDist
        (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
          fun y ↦ √((n : ℝ) + 1) * ((bootCanonicalMLE 3 2 0 1 0 5 n y).1 j -
            (canonicalMLE 3 2 0 1 0 5 (n + 1) ω).1 j)))
        (cdf (gaussianReal 0 (p₀ j * (1 - p₀ j) / 2).toNNReal))) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂mallowsBinomialInfiniteMeasure 3 2 p₀ θ₀,
      Tendsto (fun n : ℕ ↦ kolmogorovCdfDist
        (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
          fun y ↦ √((n : ℝ) + 1) * ((bootCanonicalMLE 3 2 0 1 0 5 n y).2 -
            (canonicalMLE 3 2 0 1 0 5 (n + 1) ω).2)))
        (cdf (gaussianReal 0 (dispersionAsympVar 3 θ₀).toNNReal))) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (0.8 : ℝ) - ε ≤
        (mallowsBinomialInfiniteMeasure 3 2 p₀ θ₀).real
          {ω | (p₀, θ₀) ∈
            (Set.pi Set.univ fun j : Fin 3 ↦ Set.Icc
              (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                fun y ↦ (bootCanonicalMLE 3 2 0 1 0 5 n y).1 j)) (0.05 / 2))
              (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                fun y ↦ (bootCanonicalMLE 3 2 0 1 0 5 n y).1 j)) (1 - 0.05 / 2))) ×ˢ
            Set.Icc
              (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                fun y ↦ (bootCanonicalMLE 3 2 0 1 0 5 n y).2)) (0.05 / 2))
              (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) fun k : Fin (n + 1) ↦ ω k.1).map
                fun y ↦ (bootCanonicalMLE 3 2 0 1 0 5 n y).2)) (1 - 0.05 / 2))}) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  let p₀ : Fin 3 → ℝ := ![0.1, 0.4, 0.8]; let θ₀ : ℝ := 1
  have hp₀ : ∀ j : Fin 3, p₀ j ∈ Set.Ioo (0 : ℝ) 1 := by intro j; fin_cases j <;> norm_num [p₀]
  have hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 5 := by norm_num [θ₀]
  have hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k := by
    intro j k hjk; fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;> norm_num [p₀]
  exact ⟨(canonicalMLE_coordinatewiseLAN.{0, 0, 0} (J := 3) (M := 2) (by decide) (by decide)
      le_rfl le_rfl le_rfl hp₀ hθ₀ hp₀_pw).1,
    fun j ↦ ae_tendsto_kolmogorovCdfDist_bootstrap_canonicalMLE_fst
      (J := 3) (M := 2) (by decide) (by decide) le_rfl le_rfl le_rfl hp₀ hθ₀ hp₀_pw j,
    ae_tendsto_kolmogorovCdfDist_bootstrap_canonicalMLE_snd
      (J := 3) (M := 2) (by decide) (by decide) le_rfl le_rfl le_rfl hp₀ hθ₀ hp₀_pw,
    fun ε hε ↦ by
      have hhyp := eventually_measureReal_mem_hypercube_bootstrap_percentileCI_ge
        (J := 3) (M := 2) (by decide) (by decide) le_rfl le_rfl le_rfl hp₀ hθ₀ hp₀_pw
        (α := 0.05) (by norm_num) (by norm_num) hε
      dsimp only [p₀, θ₀] at hhyp ⊢; filter_upwards [hhyp] with n hn; norm_num at hn ⊢; exact hn⟩

end Witness

end Papers.arxiv_2206_12365
