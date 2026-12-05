module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery",
   arXiv:2210.07754, https://arxiv.org/abs/2210.07754, DOI:
   https://doi.org/10.1109/tit.2024.3430842. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import PaperLib.Probability.LargeDeviations.Cramer
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import TauCeti.Data.EReal.Operations

/-!
# Base-$q$ Cramér Large Deviations and Hypergraph Ramsey Numbers (`arxiv-2210.07754`)

Formalization under standard Lean axioms of the auxiliary large-deviation and Ramsey-theoretic
lemmas for `arXiv:2210.07754`:

1. Non-asymptotic base-$q$ Chernoff bounds (`prob_sum_ge_le_rpow_mgf`,
   `prob_sum_le_le_rpow_mgf`) and Cramér's large deviation theorem in base $q$
   (`tendsto_neg_logb_prob_sum_ge_cramer`, `tendsto_neg_logb_prob_sum_le_cramer`,
   `iSup_cramerBase_nonneg_eq_iSup_of_integral_le`,
   `tendsto_neg_logb_prob_sum_ge_cramer_of_integral_lt`,
   `limsup_neg_logb_prob_sum_ge_le_cramer`).
2. Multicolor uniform hypergraph Ramsey numbers `hypergraphRamseyNum` and monochromatic
   subset extraction (`exists_monochromatic_subset_of_hypergraphRamseyNum`,
   `le_hypergraphRamseyNum`).

## Main declarations

- `prob_sum_ge_le_rpow_mgf`, `prob_sum_le_le_rpow_mgf`,
  `tendsto_neg_logb_prob_sum_ge_cramer`, `tendsto_neg_logb_prob_sum_le_cramer`,
  `iSup_cramerBase_nonneg_eq_iSup_of_integral_le`,
  `tendsto_neg_logb_prob_sum_ge_cramer_of_integral_lt`,
  `limsup_neg_logb_prob_sum_ge_le_cramer`.
- `hypergraphRamseyNum`, `hypergraphRamseyNum_def`, `le_hypergraphRamseyNum`,
  `exists_monochromatic_subset_of_hypergraphRamseyNum`.

## Source correspondence

- `app-aux-lem.tex`:
  - `\label{thm:cramer}`: `prob_sum_ge_le_rpow_mgf`, `prob_sum_le_le_rpow_mgf`,
    `tendsto_neg_logb_prob_sum_ge_cramer`, `tendsto_neg_logb_prob_sum_le_cramer`,
    `iSup_cramerBase_nonneg_eq_iSup_of_integral_le`,
    `tendsto_neg_logb_prob_sum_ge_cramer_of_integral_lt`,
    `limsup_neg_logb_prob_sum_ge_le_cramer`.
  - `\label{thm:hypergraph-ramsey}`: `hypergraphRamseyNum`, `hypergraphRamseyNum_def`,
    `le_hypergraphRamseyNum`, `exists_monochromatic_subset_of_hypergraphRamseyNum`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_07754

/-! ### 1. Non-Asymptotic Base-$q$ Chernoff Bounds and Cramér's Theorem -/

section Cramer

open Real

private lemma rpow_nat_eq_exp_mul {q : ℕ} (hq : 2 ≤ q) (lam x : ℝ) :
    (q : ℝ) ^ (lam * x) = Real.exp ((lam * Real.log q) * x) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [Real.rpow_def_of_pos hq0]
  ring_nf

private lemma integrable_exp_of_integrable_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℕ} (hq : 2 ≤ q) {Y : Ω → ℝ}
    (hint : ∀ lam : ℝ, Integrable (fun ω ↦ (q : ℝ) ^ (lam * Y ω)) μ) (u : ℝ) :
    Integrable (fun ω ↦ Real.exp (u * Y ω)) μ := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : Real.log q ≠ 0 := (Real.log_pos hq1).ne'
  refine (hint (u / Real.log q)).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [rpow_nat_eq_exp_mul hq, div_mul_cancel₀ u hlogq]

private lemma integrable_of_forall_integrable_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℕ} (hq : 2 ≤ q) {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    (hint : ∀ lam : ℝ, Integrable (fun ω ↦ (q : ℝ) ^ (lam * Y ω)) μ) :
    Integrable Y μ := by
  have h1 : Integrable (fun ω ↦ Real.exp (1 * Y ω)) μ :=
    integrable_exp_of_integrable_rpow hq hint 1
  have hm1 : Integrable (fun ω ↦ Real.exp (-1 * Y ω)) μ :=
    integrable_exp_of_integrable_rpow hq hint (-1)
  refine (h1.add hm1).mono' hY.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hpos := (Real.exp_pos (1 * Y ω)).le
  have hneg := (Real.exp_pos (-1 * Y ω)).le
  have ha := Real.add_one_le_exp (1 * Y ω)
  have hb := Real.add_one_le_exp (-1 * Y ω)
  rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Non-asymptotic right-tail base-$q$ Chernoff bound** for sums of i.i.d. real random
variables with finite base-$q$ MGF at `lam`. -/
theorem prob_sum_ge_le_rpow_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q : ℕ} (hq : 2 ≤ q) (n : ℕ) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {lam : ℝ} (hint : Integrable (fun ω ↦ (q : ℝ) ^ (lam * X 0 ω)) μ)
    (t : ℝ) (hlam : 0 ≤ lam) :
    μ.real {ω | (n : ℝ) * t ≤ ∑ k ∈ Finset.range n, X k ω} ≤
      (∫ ω, (q : ℝ) ^ (lam * X 0 ω) ∂μ) ^ n * (q : ℝ) ^ (-(n : ℝ) * lam * t) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  let u : ℝ := lam * Real.log q
  have hu : 0 ≤ u := mul_nonneg hlam hlogq.le
  have hmeas : ∀ k, AEMeasurable (X k) μ := fun k ↦ (hident k).aemeasurable_fst
  have hint0 : Integrable (fun ω ↦ Real.exp (u * X 0 ω)) μ :=
    hint.congr (ae_of_all _ fun ω ↦ rpow_nat_eq_exp_mul hq lam (X 0 ω))
  have hint_k : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (u * X k ω)) μ := fun k _ ↦
    ((hident k).comp (measurable_const_mul u).exp).integrable_iff.mpr hint0
  have hsum_int : Integrable (fun ω ↦ Real.exp (u * (∑ k ∈ Finset.range n, X k) ω)) μ := by
    rw [← mgf_pos_iff, hindep.mgf_sum₀ hmeas]
    exact Finset.prod_pos fun k hk ↦ mgf_pos (hint_k k hk)
  have hmgf_sum : mgf (∑ k ∈ Finset.range n, X k) μ u = (mgf (X 0) μ u) ^ n := by
    rw [hindep.mgf_sum₀ hmeas]
    have hid : ∀ k ∈ Finset.range n, mgf (X k) μ u = mgf (X 0) μ u :=
      fun k _ ↦ mgf_congr_of_identDistrib (X k) (X 0) (hident k) u
    rw [Finset.prod_congr rfl hid, Finset.prod_const, Finset.card_range]
  have hmgf0 : mgf (X 0) μ u = ∫ ω, (q : ℝ) ^ (lam * X 0 ω) ∂μ := by
    simp_rw [mgf, rpow_nat_eq_exp_mul hq, u]
  have hexp_t : Real.exp (-u * ((n : ℝ) * t)) = (q : ℝ) ^ (-(n : ℝ) * lam * t) := by
    rw [Real.rpow_def_of_pos hq0]
    dsimp only [u]
    congr 1
    ring
  have hset : {ω | (n : ℝ) * t ≤ ∑ k ∈ Finset.range n, X k ω} =
      {ω | (n : ℝ) * t ≤ (∑ k ∈ Finset.range n, X k) ω} := by
    ext ω; simp
  rw [hset]
  calc μ.real {ω | (n : ℝ) * t ≤ (∑ k ∈ Finset.range n, X k) ω}
    _ ≤ Real.exp (-u * ((n : ℝ) * t)) * mgf (∑ k ∈ Finset.range n, X k) μ u :=
        measure_ge_le_exp_mul_mgf ((n : ℝ) * t) hu hsum_int
    _ = (∫ ω, (q : ℝ) ^ (lam * X 0 ω) ∂μ) ^ n * (q : ℝ) ^ (-(n : ℝ) * lam * t) := by
        rw [hmgf_sum, hmgf0, hexp_t, mul_comm]

/-- **Non-asymptotic left-tail base-$q$ Chernoff bound** for sums of i.i.d. real random
variables with finite base-$q$ MGF at `-lam`. -/
theorem prob_sum_le_le_rpow_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q : ℕ} (hq : 2 ≤ q) (n : ℕ) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {lam : ℝ} (hint : Integrable (fun ω ↦ (q : ℝ) ^ (-lam * X 0 ω)) μ)
    (p : ℝ) (hlam : 0 ≤ lam) :
    μ.real {ω | ∑ k ∈ Finset.range n, X k ω ≤ (n : ℝ) * p} ≤
      (∫ ω, (q : ℝ) ^ (-lam * X 0 ω) ∂μ) ^ n * (q : ℝ) ^ ((n : ℝ) * lam * p) := by
  have hint' : Integrable (fun ω ↦ (q : ℝ) ^ (lam * ((fun x ↦ -x) ∘ X 0) ω)) μ :=
    hint.congr (ae_of_all _ fun ω ↦ by simp only [Function.comp_apply, mul_neg, neg_mul])
  have hge := prob_sum_ge_le_rpow_mgf hq n
    (hindep.comp (fun _ ↦ (- ·)) (fun _ ↦ measurable_neg))
    (fun k ↦ (hident k).comp measurable_neg)
    hint' (-p) hlam
  have hset : {ω | ((n : ℝ)) * -p ≤ ∑ k ∈ Finset.range n, ((fun x ↦ -x) ∘ X k) ω} =
      {ω | ∑ k ∈ Finset.range n, X k ω ≤ (n : ℝ) * p} := by
    ext ω
    simp only [Function.comp_apply, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff]
  have hint_eq : (∫ ω, (q : ℝ) ^ (lam * ((fun x ↦ -x) ∘ X 0) ω) ∂μ) =
      ∫ ω, (q : ℝ) ^ (-lam * X 0 ω) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [Function.comp_apply, mul_neg, neg_mul]
  rw [hset, hint_eq, show -(n : ℝ) * lam * -p = (n : ℝ) * lam * p by ring] at hge
  exact hge

private lemma tendsto_ereal_mul_log_prob_empiricalMean_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX0_int : Integrable (X 0) μ) (hint_exp : ∀ u : ℝ, u ∈ integrableExpSet (X 0) μ) (t : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (μ {ω | t ≤ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω}))
      atTop
      (𝓝 (-((cramerRatePos (X 0) μ t : ℝ≥0∞) : EReal))) := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω
  let seq : ℕ → EReal := fun n ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ {ω | t ≤ S n ω})
  have hlimsup : limsup seq atTop ≤ -((cramerRatePos (X 0) μ t : ℝ≥0∞) : EReal) :=
    limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ ereal_mul_log_prob_empiricalMean_ge_le hindep hident n t)
  refine tendsto_of_le_liminf_of_limsup_le ?_ hlimsup
  by_cases h_top : cramerRatePos (X 0) μ t = ∞
  · rw [h_top, EReal.coe_ennreal_top, EReal.neg_top]; exact bot_le
  lift cramerRatePos (X 0) μ t to ℝ≥0 using h_top with r₀ hr₀
  have hmeas0 : AEMeasurable (X 0) μ := (hident 0).aemeasurable_fst
  have hr₀_le : ∀ u : ℝ, 0 ≤ u → u * t - cgf (X 0) μ u ≤ (r₀ : ℝ) := fun u hu ↦
    (ENNReal.ofReal_le_ofReal_iff r₀.coe_nonneg).mp
      (ENNReal.ofReal_coe_nnreal ▸ hr₀ ▸ le_sSup ⟨u, ⟨hint_exp u, hu⟩, rfl⟩)
  let ν : Measure ℝ := μ.map (X 0)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmeas0).mpr inferInstance
  have hS_meas (n : ℕ) : AEMeasurable (S n) μ :=
    (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hident k).aemeasurable_fst).const_mul _
  have hopen_bound (hinf_le : sInf (cramerRate (X 0) μ '' Ioi t) ≤ (r₀ : ℝ≥0∞)) :
      -(((r₀ : ℝ≥0∞) : EReal)) ≤ liminf seq atTop := by
    have hop := le_liminf_empiricalMean_isOpen hindep hident (G := Ioi t) isOpen_Ioi
    have h1 : -(((r₀ : ℝ≥0∞) : EReal)) ≤
        -((sInf (cramerRate (X 0) μ '' Ioi t) : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_le)
    refine h1.trans (hop.trans (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)))
    have hmap : (μ.map (S n)) (Ioi t) = μ {ω | t < S n ω} :=
      Measure.map_apply_of_aemeasurable (hS_meas n) measurableSet_Ioi
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr (by positivity)))
    rw [hmap]
    exact measure_mono fun ω (hω : t < S n ω) ↦ hω.le
  by_cases h_lt_mean : t < μ[X 0]
  · refine hopen_bound ?_
    have h0 : cramerRate (X 0) μ (μ[X 0]) = 0 := cramerRate_integral_eq_zero hX0_int
    exact (sInf_le (mem_image_of_mem (cramerRate (X 0) μ) h_lt_mean)).trans (h0 ▸ bot_le)
  push Not at h_lt_mean
  by_cases h_right0 : ν (Ioi t) = 0
  · have hae_le : ∀ᵐ u ∂ν, u ≤ t := by rw [ae_iff]; change ν (Iic t)ᶜ = 0; rwa [compl_Iic]
    let g : ℕ → ℝ → ℝ≥0∞ := fun m u ↦
      (Iic t).indicator (fun v ↦ ENNReal.ofReal (Real.exp ((m : ℝ) * (v - t)))) u
    have hg_meas : ∀ m, Measurable (g m) := fun m ↦
      (((measurable_id.sub_const t).const_mul (m : ℝ)).exp.ennreal_ofReal).indicator
        measurableSet_Iic
    have hg_le (m : ℕ) (u : ℝ) : g m u ≤ 1 := by
      dsimp only [g]; by_cases hu : u ∈ Iic t
      · rw [indicator_of_mem hu]; exact ENNReal.ofReal_le_one.mpr
          (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos m.cast_nonneg (sub_nonpos.mpr hu)))
      · rw [indicator_of_notMem hu]; exact bot_le
    have hg_tendsto (u : ℝ) : Tendsto (fun m ↦ g m u) atTop (𝓝 (({t} : Set ℝ).indicator 1 u)) := by
      dsimp only [g]; by_cases hu : u ∈ Iic t
      · simp_rw [indicator_of_mem hu]; rcases (mem_Iic.mp hu).eq_or_lt with rfl | hlt
        · rw [indicator_of_mem (mem_singleton u)]; simp
        · rw [indicator_of_notMem (mem_singleton_iff.not.mpr hlt.ne)]
          exact (ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.tendsto 0).comp
            (tendsto_exp_atBot.comp
              (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.mpr hlt)))
      · have hne : u ∉ ({t} : Set ℝ) := fun h ↦ hu (mem_Iic.mpr (mem_singleton_iff.mp h).le)
        simp_rw [indicator_of_notMem hne, indicator_of_notMem hu]; exact tendsto_const_nhds
    have hlim_int : Tendsto (fun m ↦ ∫⁻ u, g m u ∂ν) atTop (𝓝 (ν {t})) := by
      have hdct := tendsto_lintegral_of_dominated_convergence (μ := ν) (fun _ ↦ (1 : ℝ≥0∞))
        hg_meas (fun m ↦ ae_of_all _ (hg_le m)) (by simp) (ae_of_all _ hg_tendsto)
      rwa [lintegral_indicator_one (measurableSet_singleton t)] at hdct
    have hatom : ENNReal.ofReal (Real.exp (-(r₀ : ℝ))) ≤ ν {t} := by
      refine ge_of_tendsto' hlim_int fun m ↦ ?_
      have hint_m : Integrable (fun u : ℝ ↦ Real.exp ((m : ℝ) * u)) ν :=
        integrable_exp_mul_of_le (m : ℝ) t m.cast_nonneg measurable_id.aemeasurable hae_le
      have hint_shift : Integrable (fun u : ℝ ↦ Real.exp ((m : ℝ) * (u - t))) ν :=
        (hint_m.const_mul (Real.exp (-((m : ℝ) * t)))).congr (ae_of_all _ fun _ ↦ by
          dsimp only; rw [← Real.exp_add]; ring_nf)
      rw [lintegral_congr_ae (hae_le.mono fun _ hu ↦ indicator_of_mem hu _),
        ← ofReal_integral_eq_lintegral_ofReal hint_shift (ae_of_all _ fun _ ↦ (exp_pos _).le)]
      have hcgf_eq : cgf id ν (m : ℝ) = cgf (X 0) μ (m : ℝ) := by
        rw [cgf, mgf_id_map hmeas0, ← cgf]
      have hmgf : Real.exp (cgf id ν (m : ℝ)) = ∫ u, Real.exp ((m : ℝ) * u) ∂ν :=
        exp_cgf (X := id) hint_m
      rw [show (fun u : ℝ ↦ Real.exp ((m : ℝ) * (u - t))) =
          fun u ↦ Real.exp (-((m : ℝ) * t)) * Real.exp ((m : ℝ) * u) by
            ext; rw [← Real.exp_add]; ring_nf,
        integral_const_mul, ← hmgf, ← Real.exp_add, hcgf_eq]
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [hr₀_le (m : ℝ) m.cast_nonneg]))
    have hpoint (n : ℕ) : ((-(r₀ : ℝ) : ℝ) : EReal) ≤ seq n := by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      let avg : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ ((n + 1 : ℝ))⁻¹ * ∑ i, y i
      have havg_meas : Measurable avg := by fun_prop
      let tup : Ω → Fin (n + 1) → ℝ := fun ω i ↦ X (i : ℕ) ω
      have htup_meas : ∀ i : Fin (n + 1), AEMeasurable (X (i : ℕ)) μ :=
        fun i ↦ (hident (i : ℕ)).aemeasurable_fst
      have hpi_eq : μ.map tup = Measure.pi (fun _ : Fin (n + 1) ↦ ν) :=
        ((hindep.precomp Fin.val_injective).map_fun_eq_pi_map htup_meas).trans
          (congrArg Measure.pi (funext fun i ↦ (hident (i : ℕ)).map_eq))
      have hlaw_ici : μ {ω | t ≤ S n ω} =
          Measure.pi (fun _ : Fin (n + 1) ↦ ν) {y : Fin (n + 1) → ℝ | t ≤ avg y} := by
        have hcomp : S n = avg ∘ tup := by
          ext ω; simp only [S, avg, tup, Function.comp_apply]
          rw [← Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) (n + 1)]
        have h1 : (μ.map (S n)) (Ici t) = μ {ω | t ≤ S n ω} :=
          Measure.map_apply_of_aemeasurable (hS_meas n) measurableSet_Ici
        rw [← h1, hcomp, ← AEMeasurable.map_map_of_aemeasurable havg_meas.aemeasurable
          (AEMeasurable.of_eval htup_meas), hpi_eq, Measure.map_apply havg_meas measurableSet_Ici]
        rfl
      have hsub : (Set.univ.pi fun _ : Fin (n + 1) ↦ ({t} : Set ℝ)) ⊆
          {y : Fin (n + 1) → ℝ | t ≤ avg y} := fun y hy ↦ by
        simp only [mem_ofPred_eq, avg, fun i ↦ mem_singleton_iff.mp (hy i trivial),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
        rw [inv_mul_cancel_left₀ hn_pos.ne']
      have hmeas_ge : ENNReal.ofReal (Real.exp (-(r₀ : ℝ))) ^ (n + 1) ≤ μ {ω | t ≤ S n ω} := by
        rw [hlaw_ici]
        calc ENNReal.ofReal (Real.exp (-(r₀ : ℝ))) ^ (n + 1)
          _ ≤ ν {t} ^ (n + 1) := pow_le_pow_left' hatom (n + 1)
          _ = Measure.pi (fun _ : Fin (n + 1) ↦ ν)
                (Set.univ.pi fun _ : Fin (n + 1) ↦ ({t} : Set ℝ)) := by
              rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ _ := measure_mono hsub
      have hlog_ge := ENNReal.log_monotone hmeas_ge
      rw [ENNReal.log_pow, ENNReal.log_ofReal_of_pos (exp_pos _), log_exp] at hlog_ge
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog_ge
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le)))
      have hnat_eq : ((n + 1 : ℕ) : EReal) = (((n + 1 : ℕ) : ℝ) : EReal) := EReal.coe_natCast.symm
      rw [hnat_eq, ← EReal.coe_mul, ← EReal.coe_mul]
      exact EReal.coe_le_coe_iff.mpr (by push_cast; field_simp [hn_pos.ne']; rfl)
    change -(((r₀ : ℝ) : EReal)) ≤ _; rw [← EReal.coe_neg]
    exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hpoint)
  · have h_right_pos : 0 < ν (Ioi t) := pos_iff_ne_zero.mpr h_right0
    obtain ⟨m₀, hm₀⟩ : ∃ m : ℕ, 0 < ν (Ici (t + ((m : ℝ) + 1)⁻¹)) := by
      by_contra! hall
      have hunion : (⋃ m : ℕ, Ici (t + ((m : ℝ) + 1)⁻¹)) = Ioi t := by
        ext x; simp only [mem_iUnion, mem_Ici, mem_Ioi]
        refine ⟨fun ⟨m, hm⟩ ↦ (lt_add_of_pos_right t (by positivity)).trans_le hm, fun hxt ↦ ?_⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (x - t)⁻¹
        refine ⟨N, ?_⟩
        have h1 : ((N : ℝ) + 1)⁻¹ < x - t :=
          (inv_lt_comm₀ (sub_pos.mpr hxt) (by positivity)).mp
            (hN.trans_le (by linarith : (N : ℝ) ≤ (N : ℝ) + 1))
        linarith
      have h0 : ν (Ioi t) = 0 := by
        rw [← hunion]
        exact measure_iUnion_null fun m ↦ nonpos_iff_eq_zero.mp (hall m)
      exact h_right_pos.ne' h0
    let b : ℝ := t + ((m₀ : ℝ) + 1)⁻¹
    have htb : t < b := lt_add_of_pos_right t (by positivity)
    have hqb_real : 0 < ν.real (Ici b) :=
      ENNReal.toReal_pos hm₀.ne' (measure_ne_top ν (Ici b))
    have hIb_le : cramerRate (X 0) μ b ≤ ENNReal.ofReal (-Real.log (ν.real (Ici b))) := by
      rw [cramerRate_eq_cramerRatePos_of_ge hX0_int (h_lt_mean.trans htb.le), cramerRatePos_def]
      refine sSup_le ?_; rintro _ ⟨u, ⟨hu_int, hu0⟩, rfl⟩
      refine ENNReal.ofReal_le_ofReal ?_
      have hint_ν : Integrable (fun x : ℝ ↦ Real.exp (u * x)) ν :=
        (integrable_map_measure ((measurable_const_mul u).exp.aestronglyMeasurable) hmeas0).mpr
          hu_int
      have hmgf_ge : ν.real (Ici b) * Real.exp (u * b) ≤ mgf (X 0) μ u := by
        rw [← mgf_id_map hmeas0, mgf]
        calc ν.real (Ici b) * Real.exp (u * b)
          _ = ∫ _ in Ici b, Real.exp (u * b) ∂ν := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ ∫ x in Ici b, Real.exp (u * x) ∂ν :=
              setIntegral_mono_on (integrableOn_const (by finiteness)) hint_ν.integrableOn
                measurableSet_Ici fun x hx ↦ exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hu0)
          _ ≤ ∫ x, Real.exp (u * x) ∂ν :=
              setIntegral_le_integral hint_ν (ae_of_all _ fun _ ↦ (exp_pos _).le)
      have hlog := Real.log_le_log (mul_pos hqb_real (exp_pos _)) hmgf_ge
      rw [Real.log_mul hqb_real.ne' (exp_pos _).ne', Real.log_exp, ← cgf] at hlog
      linarith
    lift cramerRate (X 0) μ b to ℝ≥0 using ne_top_of_le_ne_top ENNReal.ofReal_ne_top hIb_le
      with rb hrb
    have hIt : cramerRate (X 0) μ t = (r₀ : ℝ≥0∞) := by
      rw [cramerRate_eq_cramerRatePos_of_ge hX0_int h_lt_mean, ← hr₀]
    refine hopen_bound (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    let θ : ℝ := min (1 / 2) ((ε : ℝ) / ((rb : ℝ) + 1))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (NNReal.coe_pos.mpr hε) (by positivity))
    have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let a_nn : ℝ≥0 := ⟨1 - θ, sub_nonneg.mpr hθ_lt1.le⟩
    let b_nn : ℝ≥0 := ⟨θ, hθ_pos.le⟩
    have hab : a_nn + b_nn = 1 := NNReal.eq (by change (1 - θ) + θ = 1; ring)
    let x : ℝ := (a_nn : ℝ) * t + (b_nn : ℝ) * b
    have hxt : x ∈ Ioi t := by change t < (1 - θ) * t + θ * b; nlinarith
    have hcomb := cramerRate_combo_le (X 0) μ (x := t) (y := b) hab
    rw [hIt, ← hrb] at hcomb
    have hθ_rb : θ * (rb : ℝ) < (ε : ℝ) := by
      have hle : θ ≤ (ε : ℝ) / ((rb : ℝ) + 1) := min_le_right _ _
      calc θ * (rb : ℝ)
        _ ≤ ((ε : ℝ) / ((rb : ℝ) + 1)) * (rb : ℝ) :=
            mul_le_mul_of_nonneg_right hle rb.coe_nonneg
        _ < ((ε : ℝ) / ((rb : ℝ) + 1)) * ((rb : ℝ) + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one _) (div_pos (NNReal.coe_pos.mpr hε) (by positivity))
        _ = (ε : ℝ) := div_mul_cancel₀ _ (by positivity)
    have hx_lt : cramerRate (X 0) μ x ≤ ((r₀ : ℝ≥0∞) + (ε : ℝ≥0∞)) := by
      refine hcomb.trans ?_
      rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_add,
        ENNReal.coe_le_coe]
      exact NNReal.coe_le_coe.mp (by
        change (1 - θ) * (r₀ : ℝ) + θ * (rb : ℝ) ≤ (r₀ : ℝ) + (ε : ℝ)
        nlinarith [r₀.coe_nonneg])
    exact (sInf_le (mem_image_of_mem (cramerRate (X 0) μ) hxt)).trans hx_lt

private lemma cgf_div_log_eq_logb_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℕ} (hq : 2 ≤ q) {Y : Ω → ℝ} (t lam : ℝ) :
    ((lam * Real.log q) * t - cgf Y μ (lam * Real.log q)) / Real.log q =
      lam * t - Real.logb q (∫ ω, (q : ℝ) ^ (lam * Y ω) ∂μ) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : Real.log q ≠ 0 := (Real.log_pos hq1).ne'
  have hmgf : mgf Y μ (lam * Real.log q) = ∫ ω, (q : ℝ) ^ (lam * Y ω) ∂μ := by
    simp_rw [mgf, rpow_nat_eq_exp_mul hq]
  rw [cgf, hmgf, Real.logb]
  field_simp [hlogq]

/-- **Cramér's large deviation theorem in base $q$**: for i.i.d. real
random variables with everywhere-finite base-$q$ MGF and `2 ≤ q`, the normalized negative base-$q$
log right-tail probability converges on `EReal` to the one-sided base-$q$ Legendre transform. -/
theorem tendsto_neg_logb_prob_sum_ge_cramer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q : ℕ} (hq : 2 ≤ q) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hint : ∀ lam : ℝ, Integrable (fun ω ↦ (q : ℝ) ^ (lam * X 0 ω)) μ) (t : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        -(ENNReal.log (μ {ω | ((n + 1 : ℝ)) * t ≤ ∑ k ∈ Finset.range (n + 1), X k ω}) /
          (((n + 1 : ℝ) * Real.log q : ℝ) : EReal)))
      atTop
      (𝓝 (⨆ lam : {l : ℝ // 0 ≤ l},
        (((lam : ℝ) * t - Real.logb q (∫ ω, (q : ℝ) ^ ((lam : ℝ) * X 0 ω) ∂μ) : ℝ) : EReal))) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hlogq_inv : 0 < (Real.log q)⁻¹ := inv_pos.mpr hlogq
  have hmeas0 : AEMeasurable (X 0) μ := (hident 0).aemeasurable_fst
  have hX0_int : Integrable (X 0) μ := integrable_of_forall_integrable_rpow hq hmeas0 hint
  have hint_exp : ∀ u : ℝ, u ∈ integrableExpSet (X 0) μ :=
    fun u ↦ integrable_exp_of_integrable_rpow hq hint u
  let scaleIso : EReal ≃o EReal :=
    { toFun := fun x ↦ (((Real.log q)⁻¹ : ℝ) : EReal) * x
      invFun := fun x ↦ ((Real.log q : ℝ) : EReal) * x
      left_inv := fun x ↦ by
        cases x with
        | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hlogq_inv),
            EReal.mul_bot_of_pos (EReal.coe_pos.mpr hlogq)]
        | top => simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hlogq_inv),
            EReal.mul_top_of_pos (EReal.coe_pos.mpr hlogq)]
        | coe r =>
          change ((Real.log q : ℝ) : EReal) * ((((Real.log q)⁻¹ : ℝ) : EReal) * (r : EReal)) = _
          rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
          field_simp [hlogq.ne']
      right_inv := fun x ↦ by
        cases x with
        | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hlogq_inv),
            EReal.mul_bot_of_pos (EReal.coe_pos.mpr hlogq)]
        | top => simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hlogq_inv),
            EReal.mul_top_of_pos (EReal.coe_pos.mpr hlogq)]
        | coe r =>
          change (((Real.log q)⁻¹ : ℝ) : EReal) * (((Real.log q : ℝ) : EReal) * (r : EReal)) = _
          rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
          field_simp [hlogq.ne']
      map_rel_iff' := fun {a b} ↦ EReal.coe_mul_le_coe_mul_iff hlogq_inv (a := a) (b := b) }
  have hcont : Continuous (fun x : EReal ↦ scaleIso (-x)) :=
    scaleIso.toHomeomorph.continuous.comp continuous_neg
  have hbase := (hcont.tendsto _).comp
    (tendsto_ereal_mul_log_prob_empiricalMean_ge hindep hident hX0_int hint_exp t)
  have hseq_eq :
      (fun n : ℕ ↦ scaleIso
        (-((((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (μ {ω | t ≤ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω})))) =
      (fun n : ℕ ↦
        -(ENNReal.log (μ {ω | ((n + 1 : ℝ)) * t ≤ ∑ k ∈ Finset.range (n + 1), X k ω}) /
          (((n + 1 : ℝ) * Real.log q : ℝ) : EReal))) := by
    ext n
    have hn_pos : 0 < (n : ℝ) + 1 := by positivity
    have hset : {ω | t ≤ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω} =
        {ω | ((n + 1 : ℝ)) * t ≤ ∑ k ∈ Finset.range (n + 1), X k ω} := by
      ext ω; simp only [mem_ofPred_eq]; rw [inv_mul_eq_div, le_div_iff₀' hn_pos]
    rw [hset]
    change (((Real.log q)⁻¹ : ℝ) : EReal) *
      (-((((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (μ {ω | ((n + 1 : ℝ)) * t ≤ ∑ k ∈ Finset.range (n + 1), X k ω}))) = _
    cases ENNReal.log (μ {ω | ((n + 1 : ℝ)) * t ≤ ∑ k ∈ Finset.range (n + 1), X k ω}) with
    | bot =>
      rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hn_pos)), EReal.neg_bot,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr hlogq_inv),
        EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr (mul_pos hn_pos hlogq))
          (EReal.coe_ne_top _), EReal.neg_bot]
    | top =>
      rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hn_pos)), EReal.neg_top,
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr hlogq_inv),
        EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr (mul_pos hn_pos hlogq))
          (EReal.coe_ne_top _), EReal.neg_top]
    | coe v =>
      rw [← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_div, ← EReal.coe_neg]
      exact EReal.coe_eq_coe_iff.mpr (by field_simp [hn_pos.ne', hlogq.ne'])
  have hrhs_eq :
      scaleIso (-(-((cramerRatePos (X 0) μ t : ℝ≥0∞) : EReal))) =
      ⨆ lam : {l : ℝ // 0 ≤ l},
        (((lam : ℝ) * t - Real.logb q (∫ ω, (q : ℝ) ^ ((lam : ℝ) * X 0 ω) ∂μ) : ℝ) : EReal) := by
    rw [neg_neg]
    change (((Real.log q)⁻¹ : ℝ) : EReal) * ((cramerRatePos (X 0) μ t : ℝ≥0∞) : EReal) = _
    apply le_antisymm
    · by_cases h_top : cramerRatePos (X 0) μ t = ∞
      · rw [h_top, EReal.coe_ennreal_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hlogq_inv)]
        refine top_le_iff.mpr (eq_top_iff.mpr (le_of_forall_lt fun w hw ↦ ?_))
        cases w with
        | bot =>
          refine lt_iSup_iff.mpr ⟨⟨0, le_rfl⟩, ?_⟩
          exact EReal.bot_lt_coe _
        | top => exact (not_top_lt hw).elim
        | coe r =>
          have hlt_top : ENNReal.ofReal ((max r 0 + 1) * Real.log q) < cramerRatePos (X 0) μ t := by
            rw [h_top]; exact ENNReal.ofReal_lt_top
          rw [cramerRatePos_def, lt_sSup_iff] at hlt_top
          obtain ⟨_, ⟨u, ⟨_, hu0⟩, rfl⟩, hu_gt⟩ := hlt_top
          have hu_real : (max r 0 + 1) * Real.log q < u * t - cgf (X 0) μ u :=
            (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hu_gt
          let lam : {l : ℝ // 0 ≤ l} := ⟨u / Real.log q, div_nonneg hu0 hlogq.le⟩
          refine lt_iSup_iff.mpr ⟨lam, ?_⟩
          have h1 := cgf_div_log_eq_logb_rpow (μ := μ) hq (Y := X 0) t lam.1
          have hlam_u : lam.1 * Real.log q = u := div_mul_cancel₀ u hlogq.ne'
          rw [hlam_u] at h1
          rw [← h1, EReal.coe_lt_coe_iff, lt_div_iff₀ hlogq]
          nlinarith [le_max_left r 0]
      · lift cramerRatePos (X 0) μ t to ℝ≥0 using h_top with r₀ hr₀
        change (((Real.log q)⁻¹ : ℝ) : EReal) * ((r₀ : ℝ) : EReal) ≤ _
        rw [← EReal.coe_mul]
        refine le_of_forall_lt fun w hw ↦ ?_
        cases w with
        | bot => exact lt_iSup_iff.mpr ⟨⟨0, le_rfl⟩, EReal.bot_lt_coe _⟩
        | top => exact (not_top_lt hw).elim
        | coe w_r =>
          have hw' : w_r < (Real.log q)⁻¹ * (r₀ : ℝ) := EReal.coe_lt_coe_iff.mp hw
          by_cases hw0 : w_r < 0
          · refine lt_iSup_iff.mpr ⟨⟨0, le_rfl⟩, EReal.coe_lt_coe_iff.mpr ?_⟩
            simpa only [zero_mul, Real.rpow_zero, integral_const, probReal_univ, smul_eq_mul,
              mul_one, Real.logb_one, sub_zero] using hw0
          · push Not at hw0
            have hlt_r₀ : ENNReal.ofReal (w_r * Real.log q) < cramerRatePos (X 0) μ t := by
              rw [← hr₀, ← ENNReal.ofReal_coe_nnreal]
              refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hw0 hlogq.le)).mpr ?_
              have := (inv_mul_eq_div (Real.log q) (r₀ : ℝ)) ▸ hw'
              rwa [lt_div_iff₀ hlogq] at this
            rw [cramerRatePos_def, lt_sSup_iff] at hlt_r₀
            obtain ⟨_, ⟨u, ⟨_, hu0⟩, rfl⟩, hu_gt⟩ := hlt_r₀
            have hu_real : w_r * Real.log q < u * t - cgf (X 0) μ u :=
              (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hw0 hlogq.le)).mp hu_gt
            let lam : {l : ℝ // 0 ≤ l} := ⟨u / Real.log q, div_nonneg hu0 hlogq.le⟩
            refine lt_iSup_iff.mpr ⟨lam, ?_⟩
            have h1 := cgf_div_log_eq_logb_rpow (μ := μ) hq (Y := X 0) t lam.1
            rw [show lam.1 * Real.log q = u from div_mul_cancel₀ u hlogq.ne'] at h1
            rw [← h1, EReal.coe_lt_coe_iff, lt_div_iff₀ hlogq]
            exact hu_real
    · refine iSup_le fun lam ↦ ?_
      have h1 := cgf_div_log_eq_logb_rpow (μ := μ) hq (Y := X 0) t lam.1
      rw [← h1]
      let u : ℝ := lam.1 * Real.log q
      have hu0 : 0 ≤ u := mul_nonneg lam.2 hlogq.le
      have hle_pos : ENNReal.ofReal (u * t - cgf (X 0) μ u) ≤ cramerRatePos (X 0) μ t :=
        le_cramerRatePos_of_mem (hint_exp u) hu0 t
      have hle_ereal : ((u * t - cgf (X 0) μ u : ℝ) : EReal) ≤
          ((cramerRatePos (X 0) μ t : ℝ≥0∞) : EReal) :=
        EReal.coe_le_coe_ennreal_of_ofReal_le hle_pos
      have hmul := mul_le_mul_of_nonneg_left hle_ereal (EReal.coe_nonneg.mpr hlogq_inv.le)
      rwa [← EReal.coe_mul, inv_mul_eq_div] at hmul
  rw [Function.comp_def, hseq_eq, hrhs_eq] at hbase
  exact hbase

/-- **Left-tail Cramér theorem in base $q$** (for `∑ X_k ≤ (n + 1) * p`): exact limit of the
normalized negative base-$q$ log left-tail probability on `EReal`. -/
theorem tendsto_neg_logb_prob_sum_le_cramer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q : ℕ} (hq : 2 ≤ q) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hint : ∀ lam : ℝ, Integrable (fun ω ↦ (q : ℝ) ^ (lam * X 0 ω)) μ) (p : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        -(ENNReal.log (μ {ω | ∑ k ∈ Finset.range (n + 1), X k ω ≤ ((n + 1 : ℝ)) * p}) /
          (((n + 1 : ℝ) * Real.log q : ℝ) : EReal)))
      atTop
      (𝓝 (⨆ lam : {l : ℝ // 0 ≤ l},
        ((-(lam : ℝ) * p - Real.logb q (∫ ω, (q : ℝ) ^ (-(lam : ℝ) * X 0 ω) ∂μ) : ℝ) :
          EReal))) := by
  have hint' : ∀ lam : ℝ, Integrable (fun ω ↦ (q : ℝ) ^ (lam * ((fun x ↦ -x) ∘ X 0) ω)) μ :=
    fun lam ↦ (hint (-lam)).congr (ae_of_all _ fun ω ↦ by
      simp only [Function.comp_apply, mul_neg, neg_mul])
  have hge := tendsto_neg_logb_prob_sum_ge_cramer hq
    (hindep.comp (fun _ ↦ (- ·)) (fun _ ↦ measurable_neg))
    (fun k ↦ (hident k).comp measurable_neg)
    hint' (-p)
  have hset_eq : (fun n : ℕ ↦
      -(ENNReal.log (μ {ω | ((n + 1 : ℝ)) * -p ≤
        ∑ k ∈ Finset.range (n + 1), ((fun x ↦ -x) ∘ X k) ω}) /
        (((n + 1 : ℝ) * Real.log q : ℝ) : EReal))) =
      (fun n : ℕ ↦
        -(ENNReal.log (μ {ω | ∑ k ∈ Finset.range (n + 1), X k ω ≤ ((n + 1 : ℝ)) * p}) /
          (((n + 1 : ℝ) * Real.log q : ℝ) : EReal))) := by
    ext n
    have hmeas_eq : μ {ω | ((n + 1 : ℝ)) * -p ≤
          ∑ k ∈ Finset.range (n + 1), ((fun x ↦ -x) ∘ X k) ω} =
        μ {ω | ∑ k ∈ Finset.range (n + 1), X k ω ≤ ((n + 1 : ℝ)) * p} := by
      congr 1; ext ω
      simp only [Function.comp_apply, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff]
    rw [hmeas_eq]
  have hsup_eq : (⨆ lam : {l : ℝ // 0 ≤ l},
      (((lam : ℝ) * -p -
        Real.logb q (∫ ω, (q : ℝ) ^ ((lam : ℝ) * ((fun x ↦ -x) ∘ X 0) ω) ∂μ) : ℝ) : EReal)) =
      ⨆ lam : {l : ℝ // 0 ≤ l},
        ((-(lam : ℝ) * p - Real.logb q (∫ ω, (q : ℝ) ^ (-(lam : ℝ) * X 0 ω) ∂μ) : ℝ) :
          EReal) := by
    refine iSup_congr fun lam ↦ ?_
    congr 1; congr 1
    · ring
    · congr 1; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [Function.comp_apply, mul_neg, neg_mul]
  rwa [hset_eq, hsup_eq] at hge

/-- Above the expectation `μ[Y]`, the base-$q$ Legendre supremum over `0 ≤ lam` agrees with the
two-sided supremum over all `lam : ℝ`. -/
theorem iSup_cramerBase_nonneg_eq_iSup_of_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℕ} (hq : 2 ≤ q) {Y : Ω → ℝ}
    (hY : AEMeasurable Y μ)
    (hint : ∀ lam : ℝ, Integrable (fun ω ↦ (q : ℝ) ^ (lam * Y ω)) μ) (t : ℝ) (ht : μ[Y] ≤ t) :
    (⨆ lam : {l : ℝ // 0 ≤ l},
      (((lam : ℝ) * t - Real.logb q (∫ ω, (q : ℝ) ^ ((lam : ℝ) * Y ω) ∂μ) : ℝ) : EReal)) =
    ⨆ lam : ℝ,
      ((lam * t - Real.logb q (∫ ω, (q : ℝ) ^ (lam * Y ω) ∂μ) : ℝ) : EReal) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hY_int : Integrable Y μ := integrable_of_forall_integrable_rpow hq hY hint
  refine le_antisymm (iSup_le fun lam ↦ le_iSup
      (fun l : ℝ ↦ ((l * t - Real.logb q (∫ ω, (q : ℝ) ^ (l * Y ω) ∂μ) : ℝ) : EReal)) (lam : ℝ))
    (iSup_le fun lam ↦ ?_)
  rcases le_total 0 lam with hlam | hlam
  · exact le_iSup (fun l : {l : ℝ // 0 ≤ l} ↦
      (((l : ℝ) * t - Real.logb q (∫ ω, (q : ℝ) ^ ((l : ℝ) * Y ω) ∂μ) : ℝ) : EReal)) ⟨lam, hlam⟩
  · refine le_trans ?_ (le_iSup (fun l : {l : ℝ // 0 ≤ l} ↦
      (((l : ℝ) * t - Real.logb q (∫ ω, (q : ℝ) ^ ((l : ℝ) * Y ω) ∂μ) : ℝ) : EReal)) ⟨0, le_rfl⟩)
    rw [EReal.coe_le_coe_iff]
    have h1 : ((lam * Real.log q) * t - cgf Y μ (lam * Real.log q)) / Real.log q =
        lam * t - Real.logb q (∫ ω, (q : ℝ) ^ (lam * Y ω) ∂μ) := by
      have hmgf : mgf Y μ (lam * Real.log q) = ∫ ω, (q : ℝ) ^ (lam * Y ω) ∂μ := by
        simp_rw [mgf, rpow_nat_eq_exp_mul hq]
      rw [cgf, hmgf, Real.logb]
      field_simp [hlogq.ne']
    have h0 : (0 : ℝ) = (⟨0, le_rfl⟩ : {l : ℝ // 0 ≤ l}) * t -
        Real.logb q (∫ ω, (q : ℝ) ^ (((⟨0, le_rfl⟩ : {l : ℝ // 0 ≤ l}) : ℝ) * Y ω) ∂μ) := by
      simp only [zero_mul, Real.rpow_zero, integral_const, probReal_univ, smul_eq_mul,
        mul_one, Real.logb_one, sub_zero]
    rw [← h1, ← h0, div_nonpos_iff]
    right
    refine ⟨?_, hlogq.le⟩
    have hu_le : lam * Real.log q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam hlogq.le
    have hj := mul_integral_le_cgf hY_int
      (integrable_exp_of_integrable_rpow hq hint (lam * Real.log q))
    nlinarith

/-- **Cramér's large deviation theorem in base $q$ (two-sided supremum above the mean)**
(`\label{thm:cramer}`, `app-aux-lem.tex:6-16`): for `2 ≤ q` and i.i.d. real random variables
whose base-$q$ moment generating function is finite for every `lam : ℝ`, whenever `μ[X 0] < t`,
the normalized negative base-$q$ log right-tail probability converges on `EReal` to the
unrestricted two-sided supremum over `lam : ℝ`. -/
theorem tendsto_neg_logb_prob_sum_ge_cramer_of_integral_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℕ} (hq : 2 ≤ q) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hint : ∀ lam : ℝ, Integrable (fun ω ↦ (q : ℝ) ^ (lam * X 0 ω)) μ)
    {t : ℝ} (ht : μ[X 0] < t) :
    Tendsto
      (fun n : ℕ ↦
        -(ENNReal.log (μ {ω | ((n + 1 : ℝ)) * t ≤ ∑ k ∈ Finset.range (n + 1), X k ω}) /
          (((n + 1 : ℝ) * Real.log q : ℝ) : EReal)))
      atTop
      (𝓝 (⨆ lam : ℝ,
        ((lam * t - Real.logb q (∫ ω, (q : ℝ) ^ (lam * X 0 ω) ∂μ) : ℝ) : EReal))) := by
  rw [← iSup_cramerBase_nonneg_eq_iSup_of_integral_le hq
    (hident 0).aemeasurable_fst hint t ht.le]
  exact tendsto_neg_logb_prob_sum_ge_cramer hq hindep hident hint t

/-- **`limsup` form matching the literal display of `\label{thm:cramer}`**
(`app-aux-lem.tex:6-16`): under everywhere-finite base-$q$ MGF and `μ[X 0] < t`,
`limsup` of the normalized negative base-$q$ log right-tail probability is bounded above by the
unrestricted supremum over `lam : ℝ`. -/
theorem limsup_neg_logb_prob_sum_ge_le_cramer {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℕ} (hq : 2 ≤ q) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hint : ∀ lam : ℝ, Integrable (fun ω ↦ (q : ℝ) ^ (lam * X 0 ω)) μ)
    {t : ℝ} (ht : μ[X 0] < t) :
    limsup
      (fun n : ℕ ↦
        -(ENNReal.log (μ {ω | ((n + 1 : ℝ)) * t ≤ ∑ k ∈ Finset.range (n + 1), X k ω}) /
          (((n + 1 : ℝ) * Real.log q : ℝ) : EReal)))
      atTop ≤
      ⨆ lam : ℝ, ((lam * t - Real.logb q (∫ ω, (q : ℝ) ^ (lam * X 0 ω) ∂μ) : ℝ) : EReal) :=
  (tendsto_neg_logb_prob_sum_ge_cramer_of_integral_lt hq hindep hident hint ht).limsup_eq.le

end Cramer

/-! ### 2. Multicolor Uniform Hypergraph Ramsey Numbers -/

section Ramsey

/-- Multicolor $k$-uniform hypergraph Ramsey number $N(c, k, m)$, defined as
`Finset.hypergraphRamsey k (fun _ : Fin c ↦ m)`. -/
noncomputable def hypergraphRamseyNum (c k m : ℕ) : ℕ :=
  Finset.hypergraphRamsey k (fun _ : Fin c ↦ m)

/-- Definitional unfolding of `hypergraphRamseyNum`. -/
lemma hypergraphRamseyNum_def (c k m : ℕ) :
    hypergraphRamseyNum c k m = Finset.hypergraphRamsey k (fun _ : Fin c ↦ m) := by rfl

/-- Trivial lower bound `m ≤ hypergraphRamseyNum c k m` whenever `1 ≤ c`. -/
theorem le_hypergraphRamseyNum {c k m : ℕ} (hc : 1 ≤ c) :
    m ≤ hypergraphRamseyNum c k m := by
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  obtain ⟨_, hi⟩ := Finset.exists_le_of_isHypergraphRamsey
    (Finset.isHypergraphRamsey_hypergraphRamsey k (fun _ : Fin c ↦ m))
  exact hi

/-- **Multicolor uniform hypergraph Ramsey theorem**: for any
`N ≥ hypergraphRamseyNum c k m` and any `c`-coloring `χ` of the `k`-element subsets of `Fin N`,
there exist a color `col : Fin c` and a subset `S : Finset (Fin N)` of cardinality `m` that is
monochromatic of color `col` (`S.IsUniformMono k χ col`). -/
theorem exists_monochromatic_subset_of_hypergraphRamseyNum {c k m N : ℕ}
    (hN : hypergraphRamseyNum c k m ≤ N)
    (χ : {e : Finset (Fin N) // e.card = k} → Fin c) :
    ∃ (col : Fin c) (S : Finset (Fin N)), S.card = m ∧ S.IsUniformMono k χ col := by
  rw [hypergraphRamseyNum_def, Finset.hypergraphRamsey_le_iff,
    Finset.isHypergraphRamsey_iff] at hN
  exact hN χ

end Ramsey

end Papers.arxiv_2210_07754
