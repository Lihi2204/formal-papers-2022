module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Arman Tadevosian, "On the
   maximum of a special random assignment process", arXiv:2205.01199,
   https://arxiv.org/abs/2205.01199. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01199.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Tail Probability, Tail Quantile, and Annealed-Quenched Fubini Identities

This module establishes the tail probability identity
$\mathbb{P}(\log(1 + \gamma h) \ge r) = \Lambda(e^r - 1)$ and the tail quantile equivalence
$g_W(p) = g(p)$ from Section 2 of Lifshits and Tadevosian (`arXiv:2205.01199`), together with the
quenched expected maximum $\mathbb{E}_{h \sim \mathrm{Exp}(1)}[\mathcal{M}_R]$ and the
annealed-quenched Fubini identities from Section 4.

## Main declarations

- `Papers.arxiv_2205_01199.prob_specialWeight_ge_eq_laplaceInv`: tail probability identity
  $\mathbb{P}(\log(1 + \gamma h) \ge r) = \Lambda(e^r - 1)$ for independent $\gamma \sim \mu$
  and $h \sim \mathrm{Exp}(1)$.
- `Papers.arxiv_2205_01199.rvTailQuantile_specialWeight_eq_tailQuantile`: equivalence of the
  random-variable tail quantile and $\Lambda$-based tail quantile $g(p)$.
- `Papers.arxiv_2205_01199.quenchedExpectedMax`: quenched expected maximum assignment
  $\mathbb{E}_{h \sim \mathrm{Exp}(1)}[\mathcal{M}_R]$ for a fixed matrix $\gamma$.
- `Papers.arxiv_2205_01199.annealed_eq_integral_quenchedExpectedMax` and
  `Papers.arxiv_2205_01199.annealed_eq_integral_quenchedExpectedMax_of_integrable_log`:
  annealed-quenched Fubini identities.
- `Papers.arxiv_2205_01199.integrable_maxAssignment_specialMatrix_prod`: joint product-space
  integrability of $\mathcal{M}_R$ when $\mathbb{E}[\log(1 + \gamma)] < \infty$.

## Source correspondence

- `main.tex` lines 171–182 (tail probability and quantile
  equivalence), and lines 342, 418 (annealed and quenched expectations).
-/

public section

namespace Papers.arxiv_2205_01199

open Filter MeasureTheory ProbabilityTheory Set Topology

private lemma expMeasure_one_Iio_zero : expMeasure 1 (Set.Iio 0) = 0 := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hunion : Set.Iio (0 : ℝ) = ⋃ n : ℕ, Set.Iic (-(1 / ((n : ℝ) + 1))) := by
    ext x
    simp only [mem_Iio, mem_iUnion, mem_Iic]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)⁻¹
      refine ⟨n, ?_⟩
      have hx_pos : 0 < -x := neg_pos.mpr hx
      have hn_pos : 0 < (n : ℝ) + 1 := by positivity
      have h1 : 1 / ((n : ℝ) + 1) ≤ -x := by
        rw [div_le_iff₀ hn_pos]
        have h2 : (-x)⁻¹ < (n : ℝ) + 1 := hn.trans (by linarith)
        have h3 := mul_lt_mul_of_pos_left h2 hx_pos
        rw [mul_inv_cancel₀ hx_pos.ne'] at h3
        linarith
      linarith
    · rintro ⟨n, hn⟩
      have hn_pos : 0 < (n : ℝ) + 1 := by positivity
      linarith [div_pos zero_lt_one hn_pos]
  rw [hunion]
  refine measure_iUnion_null fun n ↦ ?_
  have hn_pos : 0 < (n : ℝ) + 1 := by positivity
  have hneg : ¬ (0 ≤ -(1 / ((n : ℝ) + 1))) := by
    linarith [div_pos zero_lt_one hn_pos]
  have hcdf : cdf (expMeasure 1) (-(1 / ((n : ℝ) + 1))) = 0 := by
    rw [cdf_expMeasure_eq zero_lt_one, ite_eq_right]
    intro h0
    exact False.elim (hneg h0)
  rw [cdf_eq_real, measureReal_def, ENNReal.toReal_eq_zero_iff] at hcdf
  exact hcdf.resolve_right (measure_ne_top _ _)

private lemma expMeasure_one_Ici {x : ℝ} (hx : 0 ≤ x) :
    expMeasure 1 (Set.Ici x) = ENNReal.ofReal (Real.exp (-x)) := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hiic : (expMeasure 1).real (Set.Iic x) = 1 - Real.exp (-x) := by
    rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]
    ring_nf
  have hioi : (expMeasure 1).real (Set.Ioi x) = Real.exp (-x) := by
    have hcomp :=
      measureReal_add_measureReal_compl (μ := expMeasure 1) (measurableSet_Iic (a := x))
    rw [Set.compl_Iic, hiic, probReal_univ] at hcomp
    linarith
  have hsing : expMeasure 1 {x} = 0 := by
    have hsub : ∀ n : ℕ, (expMeasure 1).real (Set.Ioc (x - 1 / ((n : ℝ) + 1)) x) =
        cdf (expMeasure 1) x - cdf (expMeasure 1) (x - 1 / ((n : ℝ) + 1)) := by
      intro n
      have hle : x - 1 / ((n : ℝ) + 1) ≤ x := by
        linarith [div_pos zero_lt_one (by positivity : 0 < (n : ℝ) + 1)]
      have hunion : Set.Iic (x - 1 / ((n : ℝ) + 1)) ∪ Set.Ioc (x - 1 / ((n : ℝ) + 1)) x =
          Set.Iic x := Set.Iic_union_Ioc_eq_Iic hle
      have hdisj : Disjoint (Set.Iic (x - 1 / ((n : ℝ) + 1))) (Set.Ioc (x - 1 / ((n : ℝ) + 1)) x) :=
        Set.Iic_disjoint_Ioc le_rfl
      have hm := measureReal_union (μ := expMeasure 1) hdisj measurableSet_Ioc
      rw [hunion, ← cdf_eq_real, ← cdf_eq_real] at hm
      linarith
    have hcont_cdf : Continuous (cdf (expMeasure 1)) := by
      have h_eq : (cdf (expMeasure 1) : ℝ → ℝ) =
          fun y : ℝ ↦ if 0 ≤ y then 1 - Real.exp (-y) else 0 := by
        ext y; simp [cdf_expMeasure_eq zero_lt_one]
      rw [h_eq]
      refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id ?_
      intro y hy
      rw [← hy, neg_zero, Real.exp_zero, sub_self]
    have ht : Tendsto (fun n : ℕ ↦ (expMeasure 1).real (Set.Ioc (x - 1 / ((n : ℝ) + 1)) x))
        atTop (𝓝 0) := by
      simp_rw [hsub]
      have hlim : Tendsto (fun n : ℕ ↦ x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hlim2 : Tendsto (fun n : ℕ ↦ cdf (expMeasure 1) x -
          cdf (expMeasure 1) (x - 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (cdf (expMeasure 1) x - cdf (expMeasure 1) x)) :=
        tendsto_const_nhds.sub (hcont_cdf.continuousAt.tendsto.comp hlim)
      simpa using hlim2
    have hle : ∀ n : ℕ, (expMeasure 1).real {x} ≤
        (expMeasure 1).real (Set.Ioc (x - 1 / ((n : ℝ) + 1)) x) := by
      intro n
      refine measureReal_mono ?_
      intro z hz
      rw [mem_singleton_iff] at hz
      subst hz
      have hn_pos : 0 < (n : ℝ) + 1 := by positivity
      exact ⟨by linarith [div_pos zero_lt_one hn_pos], le_rfl⟩
    have h0 : (expMeasure 1).real {x} ≤ 0 := ge_of_tendsto' ht hle
    have h0' : (expMeasure 1).real {x} = 0 := le_antisymm h0 measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0'
    exact h0'.resolve_right (measure_ne_top _ _)
  have hici_eq : expMeasure 1 (Set.Ici x) = expMeasure 1 (Set.Ioi x) := by
    have hunion : {x} ∪ Set.Ioi x = Set.Ici x := Set.singleton_union.trans Set.insert_Ioi
    rw [← hunion, measure_union (by simp) measurableSet_Ioi, hsing, zero_add]
  rw [hici_eq, ← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) (Set.Ioi x)),
    ← measureReal_def, hioi]

/-- Tail probability identity from `main.tex` lines 172–178: for independent $\gamma \sim \mu$
(supported on $[0, \infty)$) and $h \sim \mathrm{Exp}(1)$,
$\mathbb{P}(\log(1 + \gamma h) \ge r) = \Lambda(e^r - 1)$ for every $r > 0$. -/
theorem prob_specialWeight_ge_eq_laplaceInv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ h : Ω → ℝ} {μ : Measure ℝ}
    (hγ_law : HasLaw γ μ P) (hh_law : HasLaw h (expMeasure 1) P)
    (hind : IndepFun γ h P) (hμ_nonneg : μ (Set.Iio 0) = 0) {r : ℝ} (hr : 0 < r) :
    P.real { ω | r ≤ specialWeight (γ ω) (h ω) } = laplaceInv μ (Real.exp r - 1) := by
  have hprobExp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let ρ : ℝ := Real.exp r - 1
  have hρ_pos : 0 < ρ := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
  let A : Set (ℝ × ℝ) := { x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ ρ ≤ x.1 * x.2 }
  have hA_meas : MeasurableSet A := by
    have h1 : MeasurableSet { x : ℝ × ℝ | 0 ≤ x.1 } := measurableSet_Ici.preimage measurable_fst
    have h2 : MeasurableSet { x : ℝ × ℝ | 0 ≤ x.2 } := measurableSet_Ici.preimage measurable_snd
    have h3 : MeasurableSet { x : ℝ × ℝ | ρ ≤ x.1 * x.2 } :=
      measurableSet_Ici.preimage (measurable_fst.mul measurable_snd)
    exact h1.inter (h2.inter h3)
  have hγ_ae : ∀ᵐ ω ∂P, 0 ≤ γ ω := by
    rw [ae_iff]
    have h0 : P.map γ (Set.Iio 0) = 0 := by rw [hγ_law.map_eq]; exact hμ_nonneg
    rw [Measure.map_apply_of_aemeasurable hγ_law.aemeasurable measurableSet_Iio] at h0
    convert h0 using 2
    ext ω
    simp [not_le]
  have hh_ae : ∀ᵐ ω ∂P, 0 ≤ h ω := by
    rw [ae_iff]
    have h0 : P.map h (Set.Iio 0) = 0 := by rw [hh_law.map_eq]; exact expMeasure_one_Iio_zero
    rw [Measure.map_apply_of_aemeasurable hh_law.aemeasurable measurableSet_Iio] at h0
    convert h0 using 2
    ext ω
    simp [not_le]
  have hae_set : { ω | r ≤ specialWeight (γ ω) (h ω) } =ᵐ[P] { ω | (γ ω, h ω) ∈ A } := by
    filter_upwards [hγ_ae, hh_ae] with ω hγω hhω
    simp only [mem_ofPred_eq, A, hγω, hhω, true_and, specialWeight_ge_iff hγω hhω, ρ]
  have hmap_prod : P.map (fun ω ↦ (γ ω, h ω)) = μ.prod (expMeasure 1) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hγ_law.aemeasurable hh_law.aemeasurable] at hind
    rw [hind, hγ_law.map_eq, hh_law.map_eq]
  have hprob : P { ω | r ≤ specialWeight (γ ω) (h ω) } = (μ.prod (expMeasure 1)) A := by
    rw [measure_congr hae_set, ← hmap_prod,
      Measure.map_apply_of_aemeasurable (hγ_law.aemeasurable.prodMk hh_law.aemeasurable) hA_meas]
    rfl
  have hprod : (μ.prod (expMeasure 1)) A =
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * y⁻¹)) ∂μ := by
    rw [Measure.prod_apply hA_meas]
    have hcompl : ∫⁻ y in (Set.Ioi (0 : ℝ))ᶜ, expMeasure 1 (Prod.mk y ⁻¹' A) ∂μ = 0 := by
      have hunion : (Set.Ioi (0 : ℝ))ᶜ = Set.Iio 0 ∪ {0} := by
        ext y; simp [le_iff_lt_or_eq]
      have hdisj : Disjoint (Set.Iio (0 : ℝ)) {0} := by simp
      have hsplit := lintegral_union (μ := μ) (measurableSet_singleton 0) hdisj
        (f := fun y ↦ expMeasure 1 (Prod.mk y ⁻¹' A))
      rw [hunion, hsplit, setLIntegral_measure_zero _ _ hμ_nonneg, zero_add]
      have hempty : Prod.mk (0 : ℝ) ⁻¹' A = ∅ := by
        ext z
        simp only [mem_preimage, A, mem_ofPred_eq, zero_mul, mem_empty_iff_false, iff_false,
          not_and]
        intro _ _ hle
        linarith
      rw [lintegral_singleton, hempty, measure_empty, zero_mul]
    rw [← lintegral_add_compl _ measurableSet_Ioi, hcompl, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy_pos : 0 < y := hy
    have hslice : Prod.mk y ⁻¹' A = Set.Ici (ρ * y⁻¹) := by
      ext z
      simp only [mem_preimage, A, mem_ofPred_eq, hy_pos.le, true_and, mem_Ici, ← div_eq_mul_inv]
      constructor
      · rintro ⟨_, hle⟩
        exact (div_le_iff₀ hy_pos).mpr (by simpa [mul_comm] using hle)
      · intro hle
        have hz0 : 0 ≤ z := (div_nonneg hρ_pos.le hy_pos.le).trans hle
        exact ⟨hz0, by simpa [mul_comm] using (div_le_iff₀ hy_pos).mp hle⟩
    rw [hslice, expMeasure_one_Ici (mul_nonneg hρ_pos.le (inv_nonneg.mpr hy_pos.le))]
    ring_nf
  rw [Measure.real, hprob, hprod, laplaceInv_def,
    integral_eq_lintegral_of_nonneg_ae (μ := μ.restrict (Set.Ioi 0))
      (ae_of_all _ fun y ↦ (Real.exp_pos _).le) (by fun_prop)]

/-- Equivalence of tail quantile functions: under the hypotheses of Theorem 1 (`main.tex` line 181),
`rvTailQuantile P (fun ω ↦ specialWeight (γ ω) (h ω)) p = tailQuantile μ p` for every
$p \in (0, \mu((0, \infty)))$. -/
theorem rvTailQuantile_specialWeight_eq_tailQuantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ h : Ω → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hγ_law : HasLaw γ μ P) (hh_law : HasLaw h (expMeasure 1) P)
    (hind : IndepFun γ h P) (hμ_nonneg : μ (Set.Iio 0) = 0) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < μ.real (Set.Ioi 0)) :
    rvTailQuantile P (fun ω ↦ specialWeight (γ ω) (h ω)) p = tailQuantile μ p := by
  have hμ_pos : 0 < μ (Set.Ioi 0) := by
    by_contra h0
    simp only [not_lt, nonpos_iff_eq_zero] at h0
    simp [Measure.real, h0] at hp1
    linarith
  obtain ⟨hr_pos, hr_eq⟩ := laplaceInv_tailQuantile_eq μ hμ_pos hp0 hp1
  rw [rvTailQuantile_def]
  have hprob_r : P.real { ω | tailQuantile μ p ≤ specialWeight (γ ω) (h ω) } = p := by
    rw [prob_specialWeight_ge_eq_laplaceInv hγ_law hh_law hind hμ_nonneg hr_pos, hr_eq]
  have hγ_ae : ∀ᵐ ω ∂P, 0 ≤ γ ω := by
    rw [ae_iff]
    have h0 : P.map γ (Set.Iio 0) = 0 := by rw [hγ_law.map_eq]; exact hμ_nonneg
    rw [Measure.map_apply_of_aemeasurable hγ_law.aemeasurable measurableSet_Iio] at h0
    convert h0 using 2
    ext ω
    simp [not_le]
  have hh_ae : ∀ᵐ ω ∂P, 0 ≤ h ω := by
    rw [ae_iff]
    have h0 : P.map h (Set.Iio 0) = 0 := by rw [hh_law.map_eq]; exact expMeasure_one_Iio_zero
    rw [Measure.map_apply_of_aemeasurable hh_law.aemeasurable measurableSet_Iio] at h0
    convert h0 using 2
    ext ω
    simp [not_le]
  have hp_lt_one : p < 1 := hp1.trans_le
    (ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using measure_mono (μ := μ) (Set.subset_univ (Set.Ioi (0 : ℝ)))))
  have hnonpos_gt : ∀ x ≤ 0, p < P.real { ω | x ≤ specialWeight (γ ω) (h ω) } := by
    intro x hx
    have huniv : P.real { ω | x ≤ specialWeight (γ ω) (h ω) } = 1 := by
      have hae1 : { ω | x ≤ specialWeight (γ ω) (h ω) } =ᵐ[P] Set.univ := by
        filter_upwards [hγ_ae, hh_ae] with ω hγω hhω
        rw [mem_ofPred_eq]
        exact ⟨fun _ ↦ mem_univ ω, fun _ ↦ hx.trans (specialWeight_nonneg hγω hhω)⟩
      rw [measureReal_congr hae1]
      simp
    linarith
  have hbdd : BddBelow { r : ℝ | P.real { ω | r ≤ specialWeight (γ ω) (h ω) } ≤ p } := by
    refine ⟨0, fun r hr ↦ ?_⟩
    by_contra hr_neg
    push Not at hr_neg
    have h1 := hnonpos_gt r hr_neg.le
    have h2 : P.real { ω | r ≤ specialWeight (γ ω) (h ω) } ≤ p := hr
    linarith
  refine le_antisymm ?_ ?_
  · exact csInf_le hbdd (le_of_eq hprob_r)
  · refine le_csInf ⟨tailQuantile μ p, le_of_eq hprob_r⟩ ?_
    intro x hx
    by_contra hlt
    push Not at hlt
    have hx_mem : P.real { ω | x ≤ specialWeight (γ ω) (h ω) } ≤ p := hx
    by_cases hx0 : x ≤ 0
    · linarith [hnonpos_gt x hx0]
    · push Not at hx0
      rw [prob_specialWeight_ge_eq_laplaceInv hγ_law hh_law hind hμ_nonneg hx0] at hx_mem
      have hexp_lt : Real.exp x - 1 < Real.exp (tailQuantile μ p) - 1 := by
        linarith [Real.exp_lt_exp.mpr hlt]
      have hgt := laplaceInv_strictAntiOn_Ici μ hμ_pos
        (sub_nonneg.mpr (Real.one_le_exp hx0.le))
        (sub_nonneg.mpr (Real.one_le_exp hr_pos.le)) hexp_lt
      linarith

/-- Quenched expected maximum assignment $\mathbb{E}_{h \sim \mathrm{Exp}(1)}[\mathcal{M}_R]$ for a
fixed non-negative matrix $\gamma$ (`main.tex` line 418), integrated over i.i.d. standard
exponential entries `(Fin n × Fin n → ℝ)`. -/
noncomputable def quenchedExpectedMax {n : ℕ} (γ : Fin n → Fin n → ℝ) : ℝ :=
  ∫ h : Fin n × Fin n → ℝ, maxAssignment (specialMatrix γ (Function.curry h)) ∂
    (Measure.pi fun _ : Fin n × Fin n ↦ expMeasure 1)

lemma quenchedExpectedMax_def {n : ℕ} (γ : Fin n → Fin n → ℝ) :
    quenchedExpectedMax γ =
      ∫ h : Fin n × Fin n → ℝ, maxAssignment (specialMatrix γ (Function.curry h)) ∂
        (Measure.pi fun _ : Fin n × Fin n ↦ expMeasure 1) := by
  rfl

/-- Quenched integrability of `maxAssignment (specialMatrix γ (Function.curry h))` under the
product standard exponential law for any fixed non-negative matrix $\gamma$
(`main.tex` line 418). -/
theorem integrable_maxAssignment_specialMatrix_quenched {n : ℕ} {γ : Fin n → Fin n → ℝ}
    (hγ : ∀ i j, 0 ≤ γ i j) :
    Integrable (fun h : Fin n × Fin n → ℝ ↦ maxAssignment (specialMatrix γ (Function.curry h)))
      (Measure.pi fun _ : Fin n × Fin n ↦ expMeasure 1) := by
  have hprobExp : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let P : Measure (Fin n × Fin n → ℝ) := Measure.pi fun _ : Fin n × Fin n ↦ expMeasure 1
  have hmeas_entry : ∀ i j : Fin n,
      Measurable fun h : Fin n × Fin n → ℝ ↦ specialMatrix γ (Function.curry h) i j := fun i j ↦ by
    simp only [specialMatrix_apply, specialWeight_apply, Function.curry_apply]
    exact Real.measurable_log.comp (by fun_prop)
  have hmeas_max : Measurable fun h : Fin n × Fin n → ℝ ↦
      maxAssignment (specialMatrix γ (Function.curry h)) := by
    refine measurable_of_Iic fun c ↦ ?_
    have hset : (fun h : Fin n × Fin n → ℝ ↦
        maxAssignment (specialMatrix γ (Function.curry h))) ⁻¹' Set.Iic c =
        ⋂ π : Equiv.Perm (Fin n),
          (fun h : Fin n × Fin n → ℝ ↦
            ∑ i : Fin n, specialMatrix γ (Function.curry h) i (π i)) ⁻¹' Set.Iic c := by
      ext h
      simp only [Set.mem_preimage, Set.mem_Iic, maxAssignment_def, Finset.sup'_le_iff,
        Finset.mem_univ, true_implies, Set.mem_iInter, assignmentSum_apply]
    rw [hset]
    exact MeasurableSet.iInter fun π ↦
      (Finset.measurable_sum Finset.univ fun i _ ↦ hmeas_entry i (π i)) measurableSet_Iic
  have hint_coord : ∀ ij : Fin n × Fin n, Integrable (fun h : Fin n × Fin n → ℝ ↦ h ij) P := by
    intro ij
    have hpow : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
      simpa using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1
    exact ((measurePreserving_eval (fun _ : Fin n × Fin n ↦ expMeasure 1) ij).integrable_comp
      measurable_id.aestronglyMeasurable).mpr hpow
  have hint_sum : Integrable (fun h : Fin n × Fin n → ℝ ↦
      ∑ ij : Fin n × Fin n, γ ij.1 ij.2 * h ij) P :=
    integrable_finsetSum Finset.univ fun ij _ ↦ (hint_coord ij).const_mul (γ ij.1 ij.2)
  have hexp_ae : ∀ᵐ x ∂expMeasure 1, 0 ≤ x :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le
  have hh_ae : ∀ᵐ h ∂P, ∀ ij : Fin n × Fin n, 0 ≤ h ij :=
    ae_all_iff.mpr fun ij ↦
      (measurePreserving_eval (fun _ : Fin n × Fin n ↦ expMeasure 1) ij).quasiMeasurePreserving.ae
        hexp_ae
  refine hint_sum.mono' hmeas_max.aestronglyMeasurable ?_
  filter_upwards [hh_ae] with h hh
  have hnonneg : 0 ≤ maxAssignment (specialMatrix γ (Function.curry h)) :=
    maxAssignment_nonneg fun i j ↦ specialMatrix_nonneg hγ (fun i' j' ↦ hh (i', j')) i j
  rw [Real.norm_of_nonneg hnonneg, maxAssignment_def, Finset.sup'_le_iff]
  intro π _
  rw [assignmentSum_apply]
  have hbd : ∀ i : Fin n,
      specialMatrix γ (Function.curry h) i (π i) ≤ γ i (π i) * h (i, π i) := by
    intro i
    simp only [specialMatrix_apply, specialWeight_apply, Function.curry_apply]
    have hpos : 0 < 1 + γ i (π i) * h (i, π i) := by
      nlinarith [hγ i (π i), hh (i, π i)]
    have hlog := Real.log_le_sub_one_of_pos hpos
    linarith
  have hpos_rhs : ∀ ij : Fin n × Fin n, 0 ≤ γ ij.1 ij.2 * h ij := fun ij ↦
    mul_nonneg (hγ ij.1 ij.2) (hh ij)
  calc
    ∑ i : Fin n, specialMatrix γ (Function.curry h) i (π i)
        ≤ ∑ i : Fin n, γ i (π i) * h (i, π i) := Finset.sum_le_sum fun i _ ↦ hbd i
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, γ i j * h (i, j) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum (fun j _ ↦ hpos_rhs (i, j)) (Finset.mem_univ (π i))
    _ = ∑ ij : Fin n × Fin n, γ ij.1 ij.2 * h ij :=
          (Fintype.sum_prod_type (fun ij : Fin n × Fin n ↦ γ ij.1 ij.2 * h ij)).symm

/-- Annealed-quenched expectation identity (`main.tex` lines 342 and 418): when $\gamma$ has
product law $\mu^{\otimes (n \times n)}$ and $h$ has independent product law
$\mathrm{Exp}(1)^{\otimes (n \times n)}$, the annealed expectation
$\mathbb{E}_{(h, \gamma)}[\mathcal{M}_R]$ equals the expectation of the quenched expectation
$\mathbb{E}_{\gamma}[\mathbb{E}_{h \sim \mathrm{Exp}(1)}[\mathcal{M}_R]]$. -/
theorem annealed_eq_integral_quenchedExpectedMax {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦
      maxAssignment (specialMatrix (Function.curry p.1) (Function.curry p.2)))
      ((Measure.pi fun _ : Fin n × Fin n ↦ μ).prod
        (Measure.pi fun _ : Fin n × Fin n ↦ expMeasure 1))) :
    ∫ p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ),
        maxAssignment (specialMatrix (Function.curry p.1) (Function.curry p.2)) ∂
        ((Measure.pi fun _ : Fin n × Fin n ↦ μ).prod
          (Measure.pi fun _ : Fin n × Fin n ↦ expMeasure 1)) =
      ∫ γ : Fin n × Fin n → ℝ, quenchedExpectedMax (Function.curry γ) ∂
        (Measure.pi fun _ : Fin n × Fin n ↦ μ) := by
  have hprobExp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact integral_prod _ hint

/-- Joint product-space integrability of `maxAssignment (specialMatrix γ h)` whenever
$\gamma \sim \mu$ is supported on $[0, \infty)$ and satisfies
$\mathbb{E}[\log(1 + \gamma)] < \infty$. -/
theorem integrable_maxAssignment_specialMatrix_prod {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ_nonneg : μ (Set.Iio 0) = 0)
    (hμ_log : Integrable (fun y : ℝ ↦ Real.log (1 + y)) μ) :
    Integrable (fun p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦
      maxAssignment (specialMatrix (Function.curry p.1) (Function.curry p.2)))
      ((Measure.pi fun _ : Fin n × Fin n ↦ μ).prod
        (Measure.pi fun _ : Fin n × Fin n ↦ expMeasure 1)) := by
  have hprobExp : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let μ₁ : Measure (Fin n × Fin n → ℝ) := Measure.pi fun _ : Fin n × Fin n ↦ μ
  let μ₂ : Measure (Fin n × Fin n → ℝ) := Measure.pi fun _ : Fin n × Fin n ↦ expMeasure 1
  let P : Measure ((Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)) := μ₁.prod μ₂
  have hmeas_entry : ∀ i j : Fin n,
      Measurable fun p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦
        specialMatrix (Function.curry p.1) (Function.curry p.2) i j := fun i j ↦ by
    have h1 : Measurable fun p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦ p.1 (i, j) :=
      (measurable_pi_apply (i, j)).comp measurable_fst
    have h2 : Measurable fun p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦ p.2 (i, j) :=
      (measurable_pi_apply (i, j)).comp measurable_snd
    simp only [specialMatrix_apply, specialWeight_apply]
    exact Real.measurable_log.comp (by fun_prop)
  have hmeas_max : Measurable fun p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦
      maxAssignment (specialMatrix (Function.curry p.1) (Function.curry p.2)) := by
    refine measurable_of_Iic fun c ↦ ?_
    have hset : (fun p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦
        maxAssignment (specialMatrix (Function.curry p.1) (Function.curry p.2))) ⁻¹'
          Set.Iic c =
        ⋂ π : Equiv.Perm (Fin n),
          (fun p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦
            ∑ i : Fin n, specialMatrix (Function.curry p.1) (Function.curry p.2) i (π i)) ⁻¹'
            Set.Iic c := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Iic, maxAssignment_def, Finset.sup'_le_iff,
        Finset.mem_univ, true_implies, Set.mem_iInter, assignmentSum_apply]
    rw [hset]
    exact MeasurableSet.iInter fun π ↦
      (Finset.measurable_sum Finset.univ fun i _ ↦ hmeas_entry i (π i)) measurableSet_Iic
  have hmp₁ : ∀ ij : Fin n × Fin n,
      MeasurePreserving (fun p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦ p.1 ij)
        P μ :=
    fun ij ↦ (measurePreserving_eval (fun _ : Fin n × Fin n ↦ μ) ij).comp
      measurePreserving_fst
  have hmp₂ : ∀ ij : Fin n × Fin n,
      MeasurePreserving (fun p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦ p.2 ij)
        P (expMeasure 1) :=
    fun ij ↦ (measurePreserving_eval (fun _ : Fin n × Fin n ↦ expMeasure 1) ij).comp
      measurePreserving_snd
  have hint_log : ∀ ij : Fin n × Fin n,
      Integrable (fun p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦
        Real.log (1 + p.1 ij)) P :=
    fun ij ↦ ((hmp₁ ij).integrable_comp hμ_log.aestronglyMeasurable).mpr hμ_log
  have hint_exp : ∀ ij : Fin n × Fin n,
      Integrable (fun p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦ p.2 ij) P := by
    intro ij
    have hpow : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
      simpa using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1
    exact ((hmp₂ ij).integrable_comp measurable_id.aestronglyMeasurable).mpr hpow
  have hint_finset : ∀ s : Finset (Fin n × Fin n),
      Integrable (fun p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ) ↦
        ∑ ij ∈ s, (Real.log (1 + p.1 ij) + p.2 ij)) P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hint_log a).add (hint_exp a)).add ih
  have hμ_ae : ∀ᵐ y ∂μ, 0 ≤ y := by
    rw [ae_iff, show {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 by ext; simp]
    exact hμ_nonneg
  have hexp_ae : ∀ᵐ x ∂expMeasure 1, 0 ≤ x :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le
  have hp1_ae : ∀ᵐ p ∂P, ∀ ij : Fin n × Fin n, 0 ≤ p.1 ij :=
    ae_all_iff.mpr fun ij ↦ (hmp₁ ij).quasiMeasurePreserving.ae hμ_ae
  have hp2_ae : ∀ᵐ p ∂P, ∀ ij : Fin n × Fin n, 0 ≤ p.2 ij :=
    ae_all_iff.mpr fun ij ↦ (hmp₂ ij).quasiMeasurePreserving.ae hexp_ae
  refine (hint_finset Finset.univ).mono' hmeas_max.aestronglyMeasurable ?_
  filter_upwards [hp1_ae, hp2_ae] with p hp1 hp2
  have hnonneg :
      0 ≤ maxAssignment (specialMatrix (Function.curry p.1) (Function.curry p.2)) :=
    maxAssignment_nonneg fun i j ↦ specialMatrix_nonneg (fun i' j' ↦ hp1 (i', j'))
      (fun i' j' ↦ hp2 (i', j')) i j
  rw [Real.norm_of_nonneg hnonneg, maxAssignment_def, Finset.sup'_le_iff]
  intro π _
  rw [assignmentSum_apply]
  have hbd : ∀ ij : Fin n × Fin n,
      specialWeight (p.1 ij) (p.2 ij) ≤ Real.log (1 + p.1 ij) + p.2 ij := by
    intro ij
    have h1 : 0 ≤ p.1 ij := hp1 ij
    have h2 : 0 ≤ p.2 ij := hp2 ij
    have hmul : 1 + p.1 ij * p.2 ij ≤ (1 + p.1 ij) * (1 + p.2 ij) := by nlinarith
    have hpos1 : 0 < 1 + p.1 ij * p.2 ij := by nlinarith
    have hlog_mul : Real.log (1 + p.1 ij * p.2 ij) ≤
        Real.log (1 + p.1 ij) + Real.log (1 + p.2 ij) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log hpos1 hmul
    have hlog_sub : Real.log (1 + p.2 ij) ≤ p.2 ij := by
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + p.2 ij)
      linarith
    rw [specialWeight_apply]
    linarith
  have hpos_rhs : ∀ ij : Fin n × Fin n, 0 ≤ Real.log (1 + p.1 ij) + p.2 ij := fun ij ↦
    add_nonneg (Real.log_nonneg (by linarith [hp1 ij])) (hp2 ij)
  calc
    ∑ i : Fin n, specialMatrix (Function.curry p.1) (Function.curry p.2) i (π i)
        = ∑ i : Fin n, specialWeight (p.1 (i, π i)) (p.2 (i, π i)) := rfl
    _ ≤ ∑ i : Fin n, (Real.log (1 + p.1 (i, π i)) + p.2 (i, π i)) :=
          Finset.sum_le_sum fun i _ ↦ hbd (i, π i)
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (Real.log (1 + p.1 (i, j)) + p.2 (i, j)) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum (fun j _ ↦ hpos_rhs (i, j)) (Finset.mem_univ (π i))
    _ = ∑ ij : Fin n × Fin n, (Real.log (1 + p.1 ij) + p.2 ij) :=
          (Fintype.sum_prod_type
            (fun ij : Fin n × Fin n ↦ Real.log (1 + p.1 ij) + p.2 ij)).symm

/-- Annealed-quenched Fubini identity under the finite logarithmic moment condition
$\mathbb{E}[\log(1 + \gamma)] < \infty$ (`main.tex` lines 342 and 418). -/
theorem annealed_eq_integral_quenchedExpectedMax_of_integrable_log {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ_nonneg : μ (Set.Iio 0) = 0)
    (hμ_log : Integrable (fun y : ℝ ↦ Real.log (1 + y)) μ) :
    ∫ p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ),
        maxAssignment (specialMatrix (Function.curry p.1) (Function.curry p.2)) ∂
        ((Measure.pi fun _ : Fin n × Fin n ↦ μ).prod
          (Measure.pi fun _ : Fin n × Fin n ↦ expMeasure 1)) =
      ∫ γ : Fin n × Fin n → ℝ, quenchedExpectedMax (Function.curry γ) ∂
        (Measure.pi fun _ : Fin n × Fin n ↦ μ) :=
  annealed_eq_integral_quenchedExpectedMax μ
    (integrable_maxAssignment_specialMatrix_prod μ hμ_nonneg hμ_log)

end Papers.arxiv_2205_01199
