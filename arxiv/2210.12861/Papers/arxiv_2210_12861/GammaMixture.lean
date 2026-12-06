module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Huber, "Tight relative estimation in
   the mean of Bernoulli random variables", arXiv:2210.12861 (v1),
   https://arxiv.org/abs/2210.12861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12861.Defs

import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Gamma–Negative Binomial Mixture and Inverse Transform Sampling

Formalizes the Gamma–Negative Binomial hierarchical mixture identity and inverse transform
sampling via the inverse regularized incomplete Gamma function from Section 3 of Mark Huber,
*Tight relative estimation in the mean of Bernoulli random variables* (`arXiv:2210.12861v1`).

## Main declarations

* `Papers.arxiv_2210_12861.gamma_negBin_mixture_eq`: hierarchical mixture identity
  `∑_m ℙ(M = m) Gamma(m, 1) = Gamma(k, p)` for `M ~ NegBin(k, p)`.
* `Papers.arxiv_2210_12861.hasLaw_inverseRegularizedGamma_uniform`: inverse transform sampling
  `F⁻¹_{[G | M]}(U) ~ Gamma(M, 1)`.

## Source correspondence

* Section 3 (`arXiv:2210.12861v1`, eq. (19) & `L457–L464`): `gamma_negBin_mixture_eq`,
  `hasLaw_inverseRegularizedGamma_uniform`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12861

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal BigOperators

private lemma measure_eq_of_Ioi_eq' {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ a : ℝ, μ (Ioi a) = ν (Ioi a)) : μ = ν := by
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  have hμ := measure_add_measure_compl (μ := μ) measurableSet_Iic (s := Iic a)
  have hν := measure_add_measure_compl (μ := ν) measurableSet_Iic (s := Iic a)
  rw [compl_Iic, measure_univ] at hμ hν
  rw [h a] at hμ
  exact WithTop.add_right_cancel (measure_ne_top ν (Ioi a)) (hμ.trans hν.symm)

private lemma tsum_negBin_gamma_tail {k : ℕ} (hk : 1 ≤ k) {p a : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) :
    (∑' n : ℕ, ENNReal.ofReal ((Nat.choose (n + k - 1) n : ℝ) * p ^ k * (1 - p) ^ n) *
      (ProbabilityTheory.gammaMeasure ((n + k : ℕ) : ℝ) 1) (Ioi a)) =
      (ProbabilityTheory.gammaMeasure (k : ℝ) p) (Ioi a) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hterm (n : ℕ) :
      ENNReal.ofReal ((Nat.choose (n + k - 1) n : ℝ) * p ^ k * (1 - p) ^ n) *
        (ProbabilityTheory.gammaMeasure ((n + k : ℕ) : ℝ) 1) (Ioi a) =
      ∫⁻ x in Ioi a, ENNReal.ofReal
        ((Nat.choose (n + k - 1) n : ℝ) * p ^ k * (1 - p) ^ n *
          (x ^ (n + k - 1) * Real.exp (-x) / (n + k - 1).factorial)) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi _ 1,
      withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_left ha,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := lt_of_le_of_lt ha hx
    have hcoeff : 0 ≤ (Nat.choose (n + k - 1) n : ℝ) * p ^ k * (1 - p) ^ n :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.le k))
        (pow_nonneg (sub_nonneg.mpr hp1) n)
    have hsub_cast : (((n + k : ℕ) : ℝ) - 1) = ((n + k - 1 : ℕ) : ℝ) := by
      have h1 : 1 ≤ n + k := by omega
      rw [Nat.cast_sub h1]
      ring
    have hgamma_nk : Real.Gamma ((n + k : ℕ) : ℝ) = ((n + k - 1).factorial : ℝ) := by
      have h1 : (n + k - 1) + 1 = n + k := by omega
      rw [← h1]
      push_cast
      exact Real.Gamma_nat_eq_factorial _
    simp only [ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDFReal, hx0.le, ↓reduceIte,
      hsub_cast, rpow_natCast, one_pow, one_mul, hgamma_nk]
    rw [← ENNReal.ofReal_mul hcoeff]
    congr 1
    have hfac_ne : ((n + k - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac_ne]
  simp_rw [hterm]
  have hmeas_term (n : ℕ) :
      Measurable fun x : ℝ ↦
        ENNReal.ofReal ((Nat.choose (n + k - 1) n : ℝ) * p ^ k * (1 - p) ^ n *
          (x ^ (n + k - 1) * Real.exp (-x) / (n + k - 1).factorial)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [← lintegral_tsum fun n ↦ (hmeas_term n).aemeasurable.restrict]
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi (k : ℝ) p,
    withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_left ha]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := lt_of_le_of_lt ha hx
  have hsub_k : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]
    ring
  have hgamma_k : Real.Gamma (k : ℝ) = ((k - 1).factorial : ℝ) := by
    have h1 : (k - 1) + 1 = k := by omega
    rw [← h1]
    push_cast
    exact Real.Gamma_nat_eq_factorial _
  have hsum : HasSum
      (fun n : ℕ ↦ (Nat.choose (n + k - 1) n : ℝ) * p ^ k * (1 - p) ^ n *
        (x ^ (n + k - 1) * Real.exp (-x) / (n + k - 1).factorial))
      (p ^ (k : ℝ) / Real.Gamma (k : ℝ) * x ^ ((k : ℝ) - 1) * Real.exp (-(p * x))) := by
    have hexp : HasSum (fun n : ℕ ↦ ((1 - p) * x) ^ n / n.factorial) (Real.exp ((1 - p) * x)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ((1 - p) * x)
    have hmul := hexp.mul_left
      (p ^ k * x ^ (k - 1) * Real.exp (-x) / ((k - 1).factorial : ℝ))
    convert hmul using 1
    · ext n
      have hchoose_fact :
          (Nat.choose (n + k - 1) n : ℝ) / ((n + k - 1).factorial : ℝ) =
          1 / ((n.factorial : ℝ) * ((k - 1).factorial : ℝ)) := by
        have hch := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + k - 1 by omega)
        have hsub_nk : n + k - 1 - n = k - 1 := by omega
        rw [hsub_nk] at hch
        have hch_cast : (Nat.choose (n + k - 1) n : ℝ) * (n.factorial : ℝ) *
            ((k - 1).factorial : ℝ) = ((n + k - 1).factorial : ℝ) := by
          exact_mod_cast hch
        have hf2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf3 : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hch_ne : (Nat.choose (n + k - 1) n : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        rw [← hch_cast]
        field_simp [hf2, hf3, hch_ne]
      have hpow_x : x ^ (n + k - 1) = x ^ (k - 1) * x ^ n := by
        rw [← pow_add]
        congr 1
        omega
      rw [mul_pow, hpow_x]
      calc (Nat.choose (n + k - 1) n : ℝ) * p ^ k * (1 - p) ^ n *
            (x ^ (k - 1) * x ^ n * Real.exp (-x) / ((n + k - 1).factorial : ℝ))
          = ((Nat.choose (n + k - 1) n : ℝ) / ((n + k - 1).factorial : ℝ)) *
              (p ^ k * x ^ (k - 1) * Real.exp (-x) * ((1 - p) ^ n * x ^ n)) := by ring
        _ = (1 / ((n.factorial : ℝ) * ((k - 1).factorial : ℝ))) *
              (p ^ k * x ^ (k - 1) * Real.exp (-x) * ((1 - p) ^ n * x ^ n)) := by
            rw [hchoose_fact]
        _ = p ^ k * x ^ (k - 1) * Real.exp (-x) / ((k - 1).factorial : ℝ) *
              ((1 - p) ^ n * x ^ n / (n.factorial : ℝ)) := by ring
    · rw [Real.rpow_natCast, hsub_k, Real.rpow_natCast, hgamma_k]
      calc p ^ k / ((k - 1).factorial : ℝ) * x ^ (k - 1) * Real.exp (-(p * x))
          = p ^ k / ((k - 1).factorial : ℝ) * x ^ (k - 1) *
              (Real.exp (-x) * Real.exp ((1 - p) * x)) := by
            rw [← Real.exp_add]
            congr 2
            ring
        _ = p ^ k * x ^ (k - 1) * Real.exp (-x) / ((k - 1).factorial : ℝ) *
              Real.exp ((1 - p) * x) := by ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ ?_) hsum.summable, hsum.tsum_eq]
  · simp [ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDFReal, hx0.le]
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.le k))
      (pow_nonneg (sub_nonneg.mpr hp1) n))
      (div_nonneg (mul_nonneg (pow_nonneg hx0.le _) (Real.exp_pos _).le) (Nat.cast_nonneg _))

/-- **Gamma–Negative Binomial Hierarchical Mixture (`arXiv:2210.12861v1`, §3)**:
If `M ~ NegBin(k, p)` (`k ≥ 1`, `0 < p ≤ 1`) and `G | M ~ Gamma(M, 1)`, then marginally
`G ~ Gamma(k, p)`:
`∑_m ℙ(M = m) Gamma(m, 1) = Gamma(k, p)`. -/
theorem gamma_negBin_mixture_eq {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    Measure.sum (fun m : ℕ ↦
      (shiftedNegBinMeasure k p) {m} • ProbabilityTheory.gammaMeasure (m : ℝ) 1) =
    ProbabilityTheory.gammaMeasure (k : ℝ) p := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have : IsProbabilityMeasure (shiftedNegBinMeasure k p) :=
    isProbabilityMeasure_shiftedNegBinMeasure hp hp1
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (k : ℝ) p) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk_pos hp
  have hprob_sum : IsProbabilityMeasure (Measure.sum fun m : ℕ ↦
      (shiftedNegBinMeasure k p) {m} • ProbabilityTheory.gammaMeasure (m : ℝ) 1) := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul]
    have hsplit : (∑' m : ℕ, (shiftedNegBinMeasure k p) {m} *
        (ProbabilityTheory.gammaMeasure (m : ℝ) 1) univ) =
        ∑' n : ℕ, (shiftedNegBinMeasure k p) {n + k} *
          (ProbabilityTheory.gammaMeasure ((n + k : ℕ) : ℝ) 1) univ := by
      have hzero_lt (m : ℕ) (hm : m < k) :
          (shiftedNegBinMeasure k p) {m} *
            (ProbabilityTheory.gammaMeasure (m : ℝ) 1) univ = 0 := by
        have hreal := shiftedNegBinMeasure_real_singleton_of_lt hm p
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
        rcases hreal with h | h
        · simp [h]
        · exact absurd h (measure_ne_top (shiftedNegBinMeasure k p) _)
      have hshift := (Summable.tsum_add_tsum_compl (s := (Finset.range k : Set ℕ))
        (f := fun m : ℕ ↦ (shiftedNegBinMeasure k p) {m} *
          (ProbabilityTheory.gammaMeasure (m : ℝ) 1) univ)
        CompleteLattice.summable CompleteLattice.summable).symm
      rw [hshift, tsum_fintype]
      have hfin : ∑ x : ↑(Finset.range k : Set ℕ), (shiftedNegBinMeasure k p) {x.1} *
          (ProbabilityTheory.gammaMeasure (x.1 : ℝ) 1) univ = 0 :=
        Finset.sum_eq_zero fun x _ ↦
          hzero_lt x.1 (Finset.mem_range.mp (Finset.mem_coe.mp x.2))
      rw [hfin, zero_add]
      let hequiv : ℕ ≃ ↑(Finset.range k : Set ℕ)ᶜ :=
        { toFun := fun n ↦ ⟨n + k, by simp⟩
          invFun := fun m ↦ m.1 - k
          left_inv := fun n ↦ by simp
          right_inv := fun m ↦ by
            ext
            dsimp only
            have : k ≤ m.1 := by
              have := m.2
              simp only [mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at this
              exact this
            omega }
      rw [← Equiv.tsum_eq hequiv]
      rfl
    rw [hsplit]
    have hterm_univ (n : ℕ) :
        (shiftedNegBinMeasure k p) {n + k} *
          (ProbabilityTheory.gammaMeasure ((n + k : ℕ) : ℝ) 1) univ =
        (shiftedNegBinMeasure k p) {n + k} := by
      have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure ((n + k : ℕ) : ℝ) 1) :=
        ProbabilityTheory.isProbabilityMeasure_gammaMeasure
          (Nat.cast_pos.mpr (by omega)) one_pos
      rw [measure_univ, mul_one]
    simp_rw [hterm_univ]
    have htot : (∑' n : ℕ, (shiftedNegBinMeasure k p) {n + k}) =
        (shiftedNegBinMeasure k p) univ := by
      have hdisj : Pairwise fun n₁ n₂ : ℕ ↦ Disjoint ({n₁ + k} : Set ℕ) {n₂ + k} := by
        intro n₁ n₂ hne
        simp [hne]
      rw [← measure_iUnion hdisj fun _ ↦ measurableSet_singleton _]
      have hunion : (⋃ n : ℕ, ({n + k} : Set ℕ)) = (Finset.range k : Set ℕ)ᶜ := by
        ext m
        simp only [mem_iUnion, mem_singleton_iff, mem_compl_iff, Finset.mem_coe,
          Finset.mem_range, not_lt]
        exact ⟨fun ⟨n, hn⟩ ↦ by omega, fun hm ↦ ⟨m - k, by omega⟩⟩
      rw [hunion]
      have hnull : (shiftedNegBinMeasure k p) (Finset.range k : Set ℕ) = 0 := by
        have hset_eq : (Finset.range k : Set ℕ) = ⋃ m ∈ Finset.range k, ({m} : Set ℕ) := by
          ext m; simp
        rw [hset_eq, measure_biUnion_finset]
        · refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hreal := shiftedNegBinMeasure_real_singleton_of_lt (Finset.mem_range.mp hm) p
          rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
          rcases hreal with h | h
          · exact h
          · exact absurd h (measure_ne_top (shiftedNegBinMeasure k p) _)
        · intro m₁ _ m₂ _ hne
          simp [hne]
        · intro _ _
          exact measurableSet_singleton _
      have huniv := measure_add_measure_compl (μ := shiftedNegBinMeasure k p)
        (s := (Finset.range k : Set ℕ)) (Finset.measurableSet _)
      rw [hnull, zero_add] at huniv
      exact huniv
    rw [htot, measure_univ]
  refine measure_eq_of_Ioi_eq' fun a ↦ ?_
  rw [Measure.sum_apply _ measurableSet_Ioi]
  simp only [smul_apply, smul_eq_mul]
  have hshift : (∑' m : ℕ, (shiftedNegBinMeasure k p) {m} *
      (ProbabilityTheory.gammaMeasure (m : ℝ) 1) (Ioi a)) =
      ∑' n : ℕ, ENNReal.ofReal ((Nat.choose (n + k - 1) n : ℝ) * p ^ k * (1 - p) ^ n) *
        (ProbabilityTheory.gammaMeasure ((n + k : ℕ) : ℝ) 1) (Ioi a) := by
    have hzero_lt (m : ℕ) (hm : m < k) :
        (shiftedNegBinMeasure k p) {m} *
          (ProbabilityTheory.gammaMeasure (m : ℝ) 1) (Ioi a) = 0 := by
      have hreal := shiftedNegBinMeasure_real_singleton_of_lt hm p
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
      rcases hreal with h | h
      · simp [h]
      · exact absurd h (measure_ne_top (shiftedNegBinMeasure k p) _)
    have hsplit := (Summable.tsum_add_tsum_compl (s := (Finset.range k : Set ℕ))
      (f := fun m : ℕ ↦ (shiftedNegBinMeasure k p) {m} *
        (ProbabilityTheory.gammaMeasure (m : ℝ) 1) (Ioi a))
      CompleteLattice.summable CompleteLattice.summable).symm
    rw [hsplit, tsum_fintype]
    have hfin : ∑ x : ↑(Finset.range k : Set ℕ), (shiftedNegBinMeasure k p) {x.1} *
        (ProbabilityTheory.gammaMeasure (x.1 : ℝ) 1) (Ioi a) = 0 :=
      Finset.sum_eq_zero fun x _ ↦
        hzero_lt x.1 (Finset.mem_range.mp (Finset.mem_coe.mp x.2))
    rw [hfin, zero_add]
    let hequiv : ℕ ≃ ↑(Finset.range k : Set ℕ)ᶜ :=
      { toFun := fun n ↦ ⟨n + k, by simp⟩
        invFun := fun m ↦ m.1 - k
        left_inv := fun n ↦ by simp
        right_inv := fun m ↦ by
          ext
          dsimp only
          have : k ≤ m.1 := by
            have := m.2
            simp only [mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at this
            exact this
          omega }
    rw [← Equiv.tsum_eq hequiv]
    congr 1 with n
    have hreal := shiftedNegBinMeasure_real_singleton_add (k := k) (n := n) hp hp1
    rw [Measure.real] at hreal
    have hmeas_eq : (shiftedNegBinMeasure k p) {n + k} =
        ENNReal.ofReal ((Nat.choose (n + k - 1) n : ℝ) * p ^ k * (1 - p) ^ n) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (shiftedNegBinMeasure k p) _), hreal]
    simp only [hequiv, Equiv.coe_fn_mk, hmeas_eq]
  rw [hshift]
  rcases lt_or_ge a 0 with ha | ha
  · have hgamma_one (n : ℕ) :
        (ProbabilityTheory.gammaMeasure ((n + k : ℕ) : ℝ) 1) (Ioi a) = 1 := by
      have hiic : Iic (0 : ℝ) = {x : ℝ | ¬ 0 < x} := by ext x; simp
      have hpos : (ProbabilityTheory.gammaMeasure ((n + k : ℕ) : ℝ) 1) (Iic 0) = 0 := by
        rw [hiic]
        exact ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure _ _)
      have hcompl : (Ioi a)ᶜ ⊆ Iic 0 := fun x hx ↦ le_trans (not_lt.mp hx) ha.le
      have hnull : (ProbabilityTheory.gammaMeasure ((n + k : ℕ) : ℝ) 1) (Ioi a)ᶜ = 0 :=
        measure_mono_null hcompl hpos
      have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure ((n + k : ℕ) : ℝ) 1) :=
        ProbabilityTheory.isProbabilityMeasure_gammaMeasure
          (Nat.cast_pos.mpr (by omega)) one_pos
      have huniv := measure_add_measure_compl
        (μ := ProbabilityTheory.gammaMeasure ((n + k : ℕ) : ℝ) 1) (s := Ioi a) measurableSet_Ioi
      rw [hnull, add_zero, measure_univ] at huniv
      exact huniv
    have hgamma_k_one : (ProbabilityTheory.gammaMeasure (k : ℝ) p) (Ioi a) = 1 := by
      have hiic : Iic (0 : ℝ) = {x : ℝ | ¬ 0 < x} := by ext x; simp
      have hpos : (ProbabilityTheory.gammaMeasure (k : ℝ) p) (Iic 0) = 0 := by
        rw [hiic]
        exact ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure _ _)
      have hcompl : (Ioi a)ᶜ ⊆ Iic 0 := fun x hx ↦ le_trans (not_lt.mp hx) ha.le
      have hnull : (ProbabilityTheory.gammaMeasure (k : ℝ) p) (Ioi a)ᶜ = 0 :=
        measure_mono_null hcompl hpos
      have huniv := measure_add_measure_compl
        (μ := ProbabilityTheory.gammaMeasure (k : ℝ) p) (s := Ioi a) measurableSet_Ioi
      rw [hnull, add_zero, measure_univ] at huniv
      exact huniv
    simp_rw [hgamma_one, mul_one]
    rw [hgamma_k_one]
    have hsum1 : (∑' n : ℕ, ENNReal.ofReal ((Nat.choose (n + k - 1) n : ℝ) * p ^ k * (1 - p) ^ n)) =
        ∑' n : ℕ, (shiftedNegBinMeasure k p) {n + k} := by
      congr 1 with n
      have hreal := shiftedNegBinMeasure_real_singleton_add (k := k) (n := n) hp hp1
      rw [Measure.real] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top (shiftedNegBinMeasure k p) _), hreal]
    rw [hsum1]
    have hdisj : Pairwise fun n₁ n₂ : ℕ ↦ Disjoint ({n₁ + k} : Set ℕ) {n₂ + k} := by
      intro n₁ n₂ hne; simp [hne]
    rw [← measure_iUnion hdisj fun _ ↦ measurableSet_singleton _]
    have hunion : (⋃ n : ℕ, ({n + k} : Set ℕ)) = (Finset.range k : Set ℕ)ᶜ := by
      ext m
      simp only [mem_iUnion, mem_singleton_iff, mem_compl_iff, Finset.mem_coe,
        Finset.mem_range, not_lt]
      exact ⟨fun ⟨n, hn⟩ ↦ by omega, fun hm ↦ ⟨m - k, by omega⟩⟩
    rw [hunion]
    have hnull : (shiftedNegBinMeasure k p) (Finset.range k : Set ℕ) = 0 := by
      have hset_eq : (Finset.range k : Set ℕ) = ⋃ m ∈ Finset.range k, ({m} : Set ℕ) := by
        ext m; simp
      rw [hset_eq, measure_biUnion_finset]
      · refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hreal := shiftedNegBinMeasure_real_singleton_of_lt (Finset.mem_range.mp hm) p
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
        rcases hreal with h | h
        · exact h
        · exact absurd h (measure_ne_top (shiftedNegBinMeasure k p) _)
      · intro m₁ _ m₂ _ hne; simp [hne]
      · intro _ _; exact measurableSet_singleton _
    have huniv := measure_add_measure_compl (μ := shiftedNegBinMeasure k p)
      (s := (Finset.range k : Set ℕ)) (Finset.measurableSet _)
    rw [hnull, zero_add] at huniv
    exact huniv.trans measure_univ
  · exact tsum_negBin_gamma_tail hk hp hp1 ha

/-- **Inverse Transform Method (`arXiv:2210.12861v1`, eq. (22))**: For `M > 0` and
`U ~ Unif([0, 1])`, `F⁻¹_{[G | M]}(U) = TauCeti.inverseRegularizedGamma M U` has law
`Gamma(M, 1)`. -/
theorem hasLaw_inverseRegularizedGamma_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {M : ℝ} (hM : 0 < M)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ TauCeti.inverseRegularizedGamma M (U ω))
      (ProbabilityTheory.gammaMeasure M 1) P := by
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure M 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hM one_pos
  have hmap_vol : (volume.restrict (Ioo (0 : ℝ) 1)).map (TauCeti.inverseRegularizedGamma M) =
      ProbabilityTheory.gammaMeasure M 1 := by
    have hq := MeasureTheory.Measure.map_quantile_volume_Ioo (ProbabilityTheory.gammaMeasure M 1)
    convert hq using 2
    ext u
    exact TauCeti.inverseRegularizedGamma_eq_quantile hM
  have hunif_eq : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
      one_smul, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hmeas_q : Measurable (TauCeti.inverseRegularizedGamma M) := by
    have hq := MeasureTheory.Measure.measurable_quantile (ProbabilityTheory.gammaMeasure M 1)
    convert hq using 1
    ext u
    exact TauCeti.inverseRegularizedGamma_eq_quantile hM
  have hmp : MeasurePreserving (TauCeti.inverseRegularizedGamma M)
      (TauCeti.Probability.uniformMeasure 0 1) (ProbabilityTheory.gammaMeasure M 1) :=
    ⟨hmeas_q, hunif_eq ▸ hmap_vol⟩
  exact hmp.fun_comp_hasLaw hU

end Papers.arxiv_2210_12861

end
