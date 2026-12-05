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

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.RandomAssignment.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2205_01199.AsymptoticsHelpers
public import Papers.arxiv_2205_01199.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# General i.i.d. Assignment Upper Bound (`arXiv:2205.01199`)

This module establishes the quantile–tail inequalities, Potter bound polynomial tail estimate,
integrability of the maximum assignment weight, and the asymptotic upper bound
$\mathbb{E}[\mathcal{M}_R] \le (1 + 3\varepsilon) n \, g(1/n)$ for general i.i.d. non-negative
weights whose tail quantile function $g(p) = \inf\{r : \mathbb{P}(w \ge r) \le p\}$ is slowly
varying at $0^+$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_01199.exists_potter_bound_rvTailQuantile`: Potter-type bound for
  `rvTailQuantile ν id` when `g` is slowly varying at $0^+$.
- `Papers.arxiv_2205_01199.integrable_maxAssignment`: integrability of the maximum assignment
  weight for an i.i.d. non-negative weight array with integrable marginal.
- `Papers.arxiv_2205_01199.expected_maxAssignment_eq_canonical`: equality of expected maximum
  assignment weight with the canonical product-measure expectation.
- `Papers.arxiv_2205_01199.expected_maxAssignment_upper_bound`: upper bound
  $\mathbb{E}[\mathcal{M}_R] \le (1 + 3\varepsilon) n \, g(1/n)$ for large $n$.

## Source correspondence

- `main.tex` lines 169–188 (reduction of Theorem 1 to the general i.i.d. assignment upper bound
  `\cite{Lifshits2022GenAP}`).
-/

public section

namespace Papers.arxiv_2205_01199

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-! ### 1. Quantile–tail inequalities for `rvTailQuantile ν id` -/

/-- Any event under a probability measure has real measure at most `1`. -/
private lemma measureReal_le_one_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) :
    μ.real s ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using measure_mono (μ := μ) (Set.subset_univ s))

private lemma measureReal_Ici_eq_one_of_nonpos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nonneg : ν (Set.Iio 0) = 0) {r : ℝ} (hr : r ≤ 0) :
    ν.real (Set.Ici r) = 1 := by
  have huniv : ν.real (Set.Iio 0) + ν.real (Set.Ici 0) = 1 := by
    have hcomp := measureReal_add_measureReal_compl (μ := ν) (measurableSet_Iio (a := (0 : ℝ)))
    simpa [Set.compl_Iio, probReal_univ] using hcomp
  have h0 : ν.real (Set.Iio 0) = 0 := by simp [Measure.real, hν_nonneg]
  have hge : 1 ≤ ν.real (Set.Ici r) := by
    calc (1 : ℝ) = ν.real (Set.Ici 0) := by linarith
      _ ≤ ν.real (Set.Ici r) := measureReal_mono (Set.Ici_subset_Ici.mpr hr)
  exact le_antisymm (measureReal_le_one_of_isProbabilityMeasure ν _) hge

private lemma tendsto_measureReal_Ici_atTop (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Tendsto (fun r : ℝ ↦ ν.real (Set.Ici r)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun k : ℕ ↦ ν (Set.Ici (k : ℝ))) atTop (𝓝 (ν (⋂ k : ℕ, Set.Ici (k : ℝ)))) :=
    tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ici.nullMeasurableSet)
      (fun k l hkl ↦ Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr hkl))
      ⟨0, measure_ne_top ν _⟩
  have hinter : (⋂ k : ℕ, Set.Ici (k : ℝ)) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact exists_nat_gt x
  rw [hinter, measure_empty] at hnat
  have hnat_real : Tendsto (fun k : ℕ ↦ ν.real (Set.Ici (k : ℝ))) atTop (𝓝 0) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hnat
    simpa [Measure.real, Function.comp_def] using hcomp
  rw [Metric.tendsto_atTop] at hnat_real ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hnat_real ε hε
  refine ⟨(K : ℝ), fun r hr ↦ ?_⟩
  have hle : ν.real (Set.Ici r) ≤ ν.real (Set.Ici (K : ℝ)) :=
    measureReal_mono (Set.Ici_subset_Ici.mpr hr)
  have hK0 := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hK0 ⊢
  exact hle.trans_lt hK0

private lemma rvTailQuantile_id_bddBelow {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nonneg : ν (Set.Iio 0) = 0) {p : ℝ} (hp1 : p < 1) :
    0 ∈ lowerBounds { r : ℝ | ν.real { ω | r ≤ id ω } ≤ p } := by
  intro r hr
  by_contra hr_neg
  push Not at hr_neg
  have h1 : ν.real { ω | r ≤ id ω } = 1 :=
    measureReal_Ici_eq_one_of_nonpos hν_nonneg hr_neg.le
  linarith [show ν.real { ω | r ≤ id ω } ≤ p from hr]

private lemma rvTailQuantile_id_nonempty {ν : Measure ℝ} [IsFiniteMeasure ν]
    {p : ℝ} (hp0 : 0 < p) :
    { r : ℝ | ν.real { ω | r ≤ id ω } ≤ p }.Nonempty := by
  obtain ⟨R, hR⟩ := ((tendsto_measureReal_Ici_atTop ν).eventually (Iio_mem_nhds hp0)).exists
  exact ⟨R, hR.le⟩

private lemma measureReal_Ici_le_of_rvTailQuantile_id_lt {ν : Measure ℝ} [IsFiniteMeasure ν]
    {p r : ℝ} (hp0 : 0 < p) (hqr : rvTailQuantile ν id p < r) :
    ν.real (Set.Ici r) ≤ p := by
  rw [rvTailQuantile_def] at hqr
  have hnot_lb : ¬ (r ∈ lowerBounds { s : ℝ | ν.real { ω | s ≤ id ω } ≤ p }) :=
    fun hlb ↦ not_le_of_gt hqr (le_csInf (rvTailQuantile_id_nonempty hp0) hlb)
  simp only [lowerBounds, mem_ofPred_eq, not_forall, not_le] at hnot_lb
  obtain ⟨s, hs_mem, hsr⟩ := hnot_lb
  exact (measureReal_mono (Set.Ici_subset_Ici.mpr hsr.le)).trans hs_mem

/-- If $r < g(p)$ where $g$ is the tail quantile function of $\nu$, then $p < \nu([r, \infty))$. -/
lemma lt_measureReal_Ici_of_lt_rvTailQuantile_id {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nonneg : ν (Set.Iio 0) = 0) {p r : ℝ} (hp1 : p < 1)
    (hrq : r < rvTailQuantile ν id p) :
    p < ν.real (Set.Ici r) := by
  by_contra hle
  push Not at hle
  have hle_q : rvTailQuantile ν id p ≤ r := by
    rw [rvTailQuantile_def]
    exact csInf_le ⟨0, rvTailQuantile_id_bddBelow hν_nonneg hp1⟩ hle
  exact not_le_of_gt hrq hle_q

private lemma rvTailQuantile_id_antitoneOn {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nonneg : ν (Set.Iio 0) = 0) :
    AntitoneOn (rvTailQuantile ν id) (Set.Ioo 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hle
  rw [rvTailQuantile_def, rvTailQuantile_def]
  exact csInf_le_csInf ⟨0, rvTailQuantile_id_bddBelow hν_nonneg hp₂.2⟩
    (rvTailQuantile_id_nonempty hp₁.1) fun r hr ↦ hr.trans hle

/-! ### 2. Potter bound, polynomial tail bound, and integrability -/

/-- Existence of a Potter-type upper bound $g(1/t) \le 2 (t/s)^{1/2} g(1/s)$ for large $t \ge s$
when $g = \mathrm{rvTailQuantile}\,\nu\,\mathrm{id}$ is slowly varying at $0^+$. -/
lemma exists_potter_bound_rvTailQuantile {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nonneg : ν (Set.Iio 0) = 0) (hg : IsSlowlyVaryingAtZero (rvTailQuantile ν id)) :
    ∃ T₀ ≥ (2 : ℝ), (∀ t ≥ T₀, 0 < rvTailQuantile ν id t⁻¹) ∧
      ∀ s ≥ T₀, ∀ t ≥ s,
        rvTailQuantile ν id t⁻¹ ≤ 2 * (t / s) ^ ((1 : ℝ) / 2) * rvTailQuantile ν id s⁻¹ := by
  let g : ℝ → ℝ := rvTailQuantile ν id
  let L' : ℝ → ℝ := fun t ↦ if 1 < t then g t⁻¹ else 0
  have hL_sv : IsSlowlyVarying (fun t : ℝ ↦ g t⁻¹) :=
    isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hg
  have hL'_sv : IsSlowlyVarying L' := by
    refine hL_sv.congr ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)).symm
  have hL'_mono : Monotone L' := by
    intro t₁ t₂ hle
    dsimp only [L']
    split_ifs with h1 h2 h2
    · have ht₁_pos : 0 < t₁ := zero_lt_one.trans h1
      have ht₂_pos : 0 < t₂ := zero_lt_one.trans h2
      have hp₁ : t₁⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr ht₁_pos, inv_lt_one_of_one_lt₀ h1⟩
      have hp₂ : t₂⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr ht₂_pos, inv_lt_one_of_one_lt₀ h2⟩
      exact rvTailQuantile_id_antitoneOn hν_nonneg hp₂ hp₁ (inv_anti₀ ht₁_pos hle)
    · linarith
    · have ht₂_pos : 0 < t₂ := zero_lt_one.trans h2
      dsimp only [g]
      rw [rvTailQuantile_def]
      exact le_csInf (rvTailQuantile_id_nonempty (inv_pos.mpr ht₂_pos))
        (rvTailQuantile_id_bddBelow hν_nonneg (inv_lt_one_of_one_lt₀ h2))
    · exact le_rfl
  obtain ⟨T, _, hpos_T, hpot⟩ :=
    hL'_sv.exists_potter_bound hL'_mono.measurable one_lt_two (half_pos zero_lt_one)
  let T₀ : ℝ := max T 2
  have hT₀_ge2 : 2 ≤ T₀ := le_max_right T 2
  have hT₀_gt1 : 1 < T₀ := by linarith
  have hT_le : T ≤ T₀ := le_max_left T 2
  have hpos_g : ∀ t ≥ T₀, 0 < g t⁻¹ := by
    intro t ht
    have ht1 : 1 < t := hT₀_gt1.trans_le ht
    have hlt := hpos_T t (hT_le.trans ht)
    dsimp only [L'] at hlt
    rwa [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht1)] at hlt
  refine ⟨T₀, hT₀_ge2, hpos_g, fun s hs t hst ↦ ?_⟩
  have hs1 : 1 < s := hT₀_gt1.trans_le hs
  have ht1 : 1 < t := hs1.trans_le hst
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hbound := hpot s (hT_le.trans hs) t (hT_le.trans (hs.trans hst))
  dsimp only [L'] at hbound
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht1),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hs1),
    max_rpow_eq_of_one_le ((one_le_div hs_pos).mpr hst) (half_pos zero_lt_one)] at hbound
  exact (div_le_iff₀ (hpos_g s hs)).mp hbound

private lemma measureReal_Ici_le_inv_sq {ν : Measure ℝ} [IsFiniteMeasure ν]
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hpos : ∀ t ≥ T₀, 0 < rvTailQuantile ν id t⁻¹)
    (hpot : ∀ s ≥ T₀, ∀ t ≥ s,
      rvTailQuantile ν id t⁻¹ ≤ 2 * (t / s) ^ ((1 : ℝ) / 2) * rvTailQuantile ν id s⁻¹)
    {s r : ℝ} (hs : T₀ ≤ s) (hr : 3 * rvTailQuantile ν id s⁻¹ ≤ r) :
    ν.real (Set.Ici r) ≤ 9 * s⁻¹ * (rvTailQuantile ν id s⁻¹) ^ 2 * r⁻¹ ^ 2 := by
  let g : ℝ → ℝ := rvTailQuantile ν id
  have hs_pos : 0 < s := by linarith
  have hgs_pos : 0 < g s⁻¹ := hpos s hs
  have hr_pos : 0 < r := by linarith
  let u : ℝ := r / (3 * g s⁻¹)
  have hu1 : 1 ≤ u := (one_le_div (by positivity)).mpr hr
  let t : ℝ := s * u ^ 2
  have hst : s ≤ t := le_mul_of_one_le_right hs_pos.le (one_le_pow₀ hu1)
  have ht_pos : 0 < t := hs_pos.trans_le hst
  have hgt_lt : g t⁻¹ < r := by
    have h1 := hpot s hs t hst
    have hdiv : t / s = u ^ 2 := mul_div_cancel_left₀ (u ^ 2) hs_pos.ne'
    have hrpow : (u ^ 2) ^ ((1 : ℝ) / 2) = u := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul (zero_le_one.trans hu1)]
      norm_num
    rw [hdiv, hrpow] at h1
    have h2 : 3 * u * g s⁻¹ = r := by
      dsimp only [u]
      field_simp [hgs_pos.ne']
    have hu_pos : 0 < u := zero_lt_one.trans_le hu1
    have hmul_pos : 0 < u * g s⁻¹ := mul_pos hu_pos hgs_pos
    linarith
  have htail : ν.real (Set.Ici r) ≤ t⁻¹ :=
    measureReal_Ici_le_of_rvTailQuantile_id_lt (inv_pos.mpr ht_pos) hgt_lt
  have ht_inv : t⁻¹ = 9 * s⁻¹ * (g s⁻¹) ^ 2 * r⁻¹ ^ 2 := by
    dsimp only [t, u]
    field_simp [hs_pos.ne', hgs_pos.ne', hr_pos.ne']
    ring
  rwa [ht_inv] at htail

/-- Integrability of the identity function under a non-negative probability measure $\nu$ whose
tail quantile function satisfies a Potter bound. -/
lemma integrable_id_of_potter {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nonneg : ν (Set.Iio 0) = 0) {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hpos : ∀ t ≥ T₀, 0 < rvTailQuantile ν id t⁻¹)
    (hpot : ∀ s ≥ T₀, ∀ t ≥ s,
      rvTailQuantile ν id t⁻¹ ≤ 2 * (t / s) ^ ((1 : ℝ) / 2) * rvTailQuantile ν id s⁻¹) :
    Integrable id ν := by
  have hunion : (Set.univ : Set ℝ) = Set.Iio 0 ∪ Set.Ici 0 := (Set.Iio_union_Ici).symm
  have hint_iio : IntegrableOn id (Set.Iio 0) ν := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hν_nonneg]
    exact integrable_zero_measure
  have hint_ici : IntegrableOn id (Set.Ici 0) ν := by
    refine ⟨aestronglyMeasurable_id, ?_⟩
    have hfin_eq : ∫⁻ x in Set.Ici (0 : ℝ), ‖id x‖ₑ ∂ν =
        ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal x ∂ν :=
      setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ Real.eNorm_eq_ofReal hx
    rw [HasFiniteIntegral, hfin_eq, lintegral_eq_lintegral_meas_le (ν.restrict (Set.Ici 0))
      (ae_restrict_mem measurableSet_Ici) aemeasurable_id]
    let R₀ : ℝ := 3 * rvTailQuantile ν id T₀⁻¹
    have hR₀_pos : 0 < R₀ := mul_pos (by norm_num) (hpos T₀ le_rfl)
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 R₀ ∪ Set.Ioi R₀ :=
      (Set.Ioc_union_Ioi_eq_Ioi hR₀_pos.le).symm
    rw [hsplit, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · have hle1 : ∀ r ∈ Set.Ioc 0 R₀, (ν.restrict (Set.Ici 0)) {a : ℝ | r ≤ a} ≤ 1 := by
        intro r _
        calc (ν.restrict (Set.Ici 0)) {a : ℝ | r ≤ a}
            ≤ ν {a : ℝ | r ≤ a} := Measure.restrict_le_self _
          _ ≤ ν Set.univ := measure_mono (μ := ν) (Set.subset_univ _)
          _ = 1 := measure_univ
      calc ∫⁻ r in Set.Ioc 0 R₀, (ν.restrict (Set.Ici 0)) {a : ℝ | r ≤ a}
          ≤ ∫⁻ _ in Set.Ioc 0 R₀, 1 := setLIntegral_mono' measurableSet_Ioc hle1
        _ < ⊤ := by simp [Real.volume_Ioc]
    · let C : ℝ := 9 * T₀⁻¹ * (rvTailQuantile ν id T₀⁻¹) ^ 2
      have hC_nonneg : 0 ≤ C := by positivity
      have hdom : ∀ r ∈ Set.Ioi R₀,
          (ν.restrict (Set.Ici 0)) {a : ℝ | r ≤ a} ≤ ENNReal.ofReal (C * r ^ (-2 : ℝ)) := by
        intro r hr
        have hr_pos : 0 < r := hR₀_pos.trans hr
        change (ν.restrict (Set.Ici 0)) (Set.Ici r) ≤ ENNReal.ofReal (C * r ^ (-2 : ℝ))
        have hset : Set.Ici r ∩ Set.Ici 0 = Set.Ici r :=
          Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr hr_pos.le)
        rw [Measure.restrict_apply measurableSet_Ici, hset,
          ← ENNReal.ofReal_toReal (measure_ne_top ν _), ← measureReal_def]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq := measureReal_Ici_le_inv_sq hT₀ hpos hpot le_rfl (le_of_lt hr)
        have hrpow : r⁻¹ ^ 2 = r ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast r⁻¹ 2, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
          norm_num
        simpa only [C, hrpow, mul_assoc] using hsq
      have hint_rpow : IntegrableOn (fun r : ℝ ↦ C * r ^ (-2 : ℝ)) (Set.Ioi R₀) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR₀_pos).const_mul C
      have hfin_rpow : ∫⁻ r in Set.Ioi R₀, ENNReal.ofReal (C * r ^ (-2 : ℝ)) < ⊤ := by
        have h2 := hint_rpow.2
        have hcongr : ∫⁻ r in Set.Ioi R₀, ‖C * r ^ (-2 : ℝ)‖ₑ =
            ∫⁻ r in Set.Ioi R₀, ENNReal.ofReal (C * r ^ (-2 : ℝ)) :=
          setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦
            Real.eNorm_eq_ofReal (mul_nonneg hC_nonneg (Real.rpow_nonneg (hR₀_pos.trans hr).le _))
        rwa [HasFiniteIntegral, hcongr] at h2
      calc ∫⁻ r in Set.Ioi R₀, (ν.restrict (Set.Ici 0)) {a : ℝ | r ≤ a}
          ≤ ∫⁻ r in Set.Ioi R₀, ENNReal.ofReal (C * r ^ (-2 : ℝ)) :=
            setLIntegral_mono' measurableSet_Ioi hdom
        _ < ⊤ := hfin_rpow
  rw [← integrableOn_univ, hunion]
  exact hint_iio.union hint_ici

/-- Integrability of `maxAssignment` when the i.i.d. non-negative weights have integrable marginal
law $\nu$. -/
lemma integrable_maxAssignment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {W : Fin n → Fin n → Ω → ℝ} {ν : Measure ℝ}
    (hW : IsIIDNonnegAssignment P W ν) (hint_id : Integrable id ν) :
    Integrable (fun ω ↦ maxAssignment (fun i j ↦ W i j ω)) P := by
  have hint_entry : ∀ i j : Fin n, Integrable (W i j) P :=
    fun i j ↦ (hW.hasLaw i j).integrable hint_id
  have hint_sum : Integrable (fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, W i j ω) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_entry i j
  have hae_nonneg_all : ∀ᵐ ω ∂P, ∀ i j : Fin n, 0 ≤ W i j ω := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact fun j ↦ hW.ae_nonneg i j
  have hae_bound : ∀ᵐ ω ∂P, ‖maxAssignment (fun i j ↦ W i j ω)‖ ≤
      ∑ i : Fin n, ∑ j : Fin n, W i j ω := by
    filter_upwards [hae_nonneg_all] with ω hω
    have h0 : 0 ≤ maxAssignment (fun i j ↦ W i j ω) := maxAssignment_nonneg hω
    rw [Real.norm_eq_abs, abs_of_nonneg h0, maxAssignment_def, Finset.sup'_le_iff]
    exact fun π _ ↦ (assignmentSum_apply _ π).trans_le <| Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (fun j _ ↦ hω i j) (Finset.mem_univ (π i))
  have hmeas : AEStronglyMeasurable (fun ω ↦ maxAssignment (fun i j ↦ W i j ω)) P := by
    let maxFn : (Fin n × Fin n → ℝ) → ℝ :=
      Finset.univ.sup' Finset.univ_nonempty fun (π : Equiv.Perm (Fin n)) (x : Fin n × Fin n → ℝ) ↦
        ∑ i : Fin n, x (i, π i)
    have hmax_meas : Measurable maxFn :=
      Finset.measurable_sup' Finset.univ_nonempty fun π _ ↦
        Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply (i, π i)
    have hae_pi : AEMeasurable (fun ω (ij : Fin n × Fin n) ↦ W ij.1 ij.2 ω) P :=
      AEMeasurable.of_eval fun ij ↦ (hint_entry ij.1 ij.2).aemeasurable
    have hfun : (fun ω ↦ maxAssignment (fun i j ↦ W i j ω)) =
        maxFn ∘ fun ω (ij : Fin n × Fin n) ↦ W ij.1 ij.2 ω := by
      ext ω
      simp [maxFn, maxAssignment_def, Finset.sup'_apply]
    rw [hfun]
    exact (hmax_meas.comp_aemeasurable hae_pi).aestronglyMeasurable
  exact hint_sum.mono' hmeas hae_bound

/-- Equality of the expected maximum assignment weight on `(Ω, P)` with the expectation on the
canonical i.i.d. product space. -/
lemma expected_maxAssignment_eq_canonical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {W : Fin n → Fin n → Ω → ℝ} {ν : Measure ℝ}
    (hW : IsIIDNonnegAssignment P W ν) :
    ∫ ω, maxAssignment (fun i j ↦ W i j ω) ∂P =
      ∫ w : Fin n × Fin n → ℝ,
        maxAssignment (fun i j ↦ canonicalIIDEntry (Fin n) i j w)
          ∂(canonicalIIDMeasure (Fin n) ν) := by
  let Φ : Ω → (Fin n × Fin n → ℝ) := fun ω ij ↦ W ij.1 ij.2 ω
  have hΦ_meas : AEMeasurable Φ P :=
    AEMeasurable.of_eval fun ij ↦ (hW.hasLaw ij.1 ij.2).aemeasurable
  let maxFn : (Fin n × Fin n → ℝ) → ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun (π : Equiv.Perm (Fin n)) (x : Fin n × Fin n → ℝ) ↦
      ∑ i : Fin n, x (i, π i)
  have hmax_meas : Measurable maxFn :=
    Finset.measurable_sup' Finset.univ_nonempty fun π _ ↦
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply (i, π i)
  have h1 : (fun ω ↦ maxAssignment (fun i j ↦ W i j ω)) = maxFn ∘ Φ := by
    ext ω; simp [maxFn, Φ, maxAssignment_def, Finset.sup'_apply]
  have h2 : (fun w : Fin n × Fin n → ℝ ↦
      maxAssignment (fun i j ↦ canonicalIIDEntry (Fin n) i j w)) = maxFn := by
    ext w; simp [maxFn, maxAssignment_def, Finset.sup'_apply]
  rw [h1, h2, ← map_canonicalIID_eq hW]
  exact (integral_map hΦ_meas hmax_meas.aestronglyMeasurable).symm

/-! ### 3. Upper bound for general i.i.d. random assignment -/

private noncomputable def rowMax {n : ℕ} [Nonempty (Fin n)] (w : Fin n → Fin n → ℝ)
    (i : Fin n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ w i j)

private noncomputable def rowSupFn (n : ℕ) [Nonempty (Fin n)] : (Fin n → ℝ) → ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun (j : Fin n) (x : Fin n → ℝ) ↦ x j

private lemma measurable_rowSupFn (n : ℕ) [Nonempty (Fin n)] : Measurable (rowSupFn n) :=
  Finset.measurable_sup' Finset.univ_nonempty fun j _ ↦ measurable_pi_apply j

private lemma integrable_rowMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [Nonempty (Fin n)] {W : Fin n → Fin n → Ω → ℝ} {ν : Measure ℝ}
    (hW : IsIIDNonnegAssignment P W ν) (hint_id : Integrable id ν) (i : Fin n) :
    Integrable (fun ω ↦ rowMax (fun a b ↦ W a b ω) i) P := by
  have hint_entry : ∀ j : Fin n, Integrable (W i j) P :=
    fun j ↦ (hW.hasLaw i j).integrable hint_id
  have hint_sum : Integrable (fun ω ↦ ∑ j : Fin n, W i j ω) P :=
    integrable_finsetSum Finset.univ fun j _ ↦ hint_entry j
  have hae_bound : ∀ᵐ ω ∂P, ‖rowMax (fun a b ↦ W a b ω) i‖ ≤ ∑ j : Fin n, W i j ω := by
    have hae_row : ∀ᵐ ω ∂P, ∀ j : Fin n, 0 ≤ W i j ω := ae_all_iff.mpr fun j ↦ hW.ae_nonneg i j
    filter_upwards [hae_row] with ω hω
    let j₀ : Fin n := Classical.arbitrary (Fin n)
    have h0 : 0 ≤ rowMax (fun a b ↦ W a b ω) i :=
      (hω j₀).trans (Finset.le_sup' (fun j ↦ W i j ω) (Finset.mem_univ j₀))
    rw [Real.norm_eq_abs, abs_of_nonneg h0, rowMax, Finset.sup'_le_iff]
    exact fun j _ ↦ Finset.single_le_sum (fun b _ ↦ hω b) (Finset.mem_univ j)
  have hmeas : AEStronglyMeasurable (fun ω ↦ rowMax (fun a b ↦ W a b ω) i) P := by
    have hae_pi : AEMeasurable (fun ω (j : Fin n) ↦ W i j ω) P :=
      AEMeasurable.of_eval fun j ↦ (hint_entry j).aemeasurable
    have hfun : (fun ω ↦ rowMax (fun a b ↦ W a b ω) i) =
        rowSupFn n ∘ fun ω (j : Fin n) ↦ W i j ω := by
      ext ω; simp [rowSupFn, rowMax, Finset.sup'_apply]
    rw [hfun]
    exact ((measurable_rowSupFn n).comp_aemeasurable hae_pi).aestronglyMeasurable
  exact hint_sum.mono' hmeas hae_bound

private lemma expected_maxAssignment_le_mul_rowMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {W : Fin n → Fin n → Ω → ℝ} {ν : Measure ℝ}
    (hW : IsIIDNonnegAssignment P W ν) (hint_id : Integrable id ν) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    ∫ ω, maxAssignment (fun i j ↦ W i j ω) ∂P ≤
      (n : ℝ) * ∫ ω, rowMax (fun i j ↦ W i j ω) ⟨0, hn⟩ ∂P := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hint_max := integrable_maxAssignment hW hint_id
  have hint_row := integrable_rowMax hW hint_id
  have hle : ∫ ω, maxAssignment (fun i j ↦ W i j ω) ∂P ≤
      ∑ i : Fin n, ∫ ω, rowMax (fun a b ↦ W a b ω) i ∂P := by
    calc ∫ ω, maxAssignment (fun i j ↦ W i j ω) ∂P
        ≤ ∫ ω, ∑ i : Fin n, rowMax (fun a b ↦ W a b ω) i ∂P :=
          integral_mono hint_max (integrable_finsetSum Finset.univ fun i _ ↦ hint_row i)
            fun ω ↦ maxAssignment_le_sum_rowMax hn (fun a b ↦ W a b ω)
      _ = ∑ i : Fin n, ∫ ω, rowMax (fun a b ↦ W a b ω) i ∂P :=
          integral_finsetSum Finset.univ fun i _ ↦ hint_row i
  have hlaw_row : ∀ i : Fin n, HasLaw (fun ω (j : Fin n) ↦ W i j ω)
      (Measure.pi fun _ : Fin n ↦ ν) P := fun i ↦
    ((hW.iIndepFun).precomp (g := fun j : Fin n ↦ (i, j))
      fun j₁ j₂ h ↦ (Prod.mk.inj h).2).hasLaw_pi (fun j ↦ hW.hasLaw i j)
  have hrow_eq : ∀ i : Fin n, ∫ ω, rowMax (fun a b ↦ W a b ω) i ∂P =
      ∫ ω, rowMax (fun a b ↦ W a b ω) ⟨0, hn⟩ ∂P := by
    intro i
    have hfun : ∀ a : Fin n, (fun ω ↦ rowMax (fun r c ↦ W r c ω) a) =
        rowSupFn n ∘ fun ω (j : Fin n) ↦ W a j ω := by
      intro a; ext ω; simp [rowSupFn, rowMax, Finset.sup'_apply]
    rw [hfun i, hfun ⟨0, hn⟩]
    exact ((hlaw_row i).integral_comp (measurable_rowSupFn n).aestronglyMeasurable).trans
      ((hlaw_row ⟨0, hn⟩).integral_comp (measurable_rowSupFn n).aestronglyMeasurable).symm
  rw [Finset.sum_congr rfl fun i _ ↦ hrow_eq i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hle
  exact hle

private lemma expected_rowMax_le_integral_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [Nonempty (Fin n)] {W : Fin n → Fin n → Ω → ℝ} {ν : Measure ℝ}
    (hW : IsIIDNonnegAssignment P W ν) (hint_id : Integrable id ν) (i₀ : Fin n) :
    ∫ ω, rowMax (fun i j ↦ W i j ω) i₀ ∂P ≤
      ∫ r in Set.Ioi (0 : ℝ), min 1 ((n : ℝ) * ν.real (Set.Ici r)) := by
  have := hW.isProbabilityMeasure_space
  have := hW.isProbabilityMeasure_law
  have hint_row := integrable_rowMax hW hint_id i₀
  have hae_nn : 0 ≤ᵐ[P] fun ω ↦ rowMax (fun i j ↦ W i j ω) i₀ := by
    filter_upwards [hW.ae_nonneg i₀ i₀] with ω hω
    exact hω.trans (Finset.le_sup' (fun j ↦ W i₀ j ω) (Finset.mem_univ i₀))
  rw [hint_row.integral_eq_integral_meas_le hae_nn]
  have hpt : ∀ r : ℝ, P.real {ω | r ≤ rowMax (fun i j ↦ W i j ω) i₀} ≤
      min 1 ((n : ℝ) * ν.real (Set.Ici r)) := by
    intro r
    refine le_min (measureReal_le_one_of_isProbabilityMeasure P _) ?_
    have hunion : {ω | r ≤ rowMax (fun i j ↦ W i j ω) i₀} =
        ⋃ j ∈ (Finset.univ : Finset (Fin n)), {ω | r ≤ W i₀ j ω} := by
      ext ω
      simp only [mem_ofPred_eq, rowMax, Finset.le_sup'_iff, Finset.mem_univ, true_and, mem_iUnion,
        exists_prop]
    rw [hunion]
    calc P.real (⋃ j ∈ (Finset.univ : Finset (Fin n)), {ω | r ≤ W i₀ j ω})
        ≤ ∑ j : Fin n, P.real {ω | r ≤ W i₀ j ω} := measureReal_biUnion_finset_le _ _
      _ = ∑ _ : Fin n, ν.real (Set.Ici r) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact (hW.hasLaw i₀ j).measureReal_eq measurableSet_Ici
      _ = (n : ℝ) * ν.real (Set.Ici r) := by simp
  have hint_rhs : IntegrableOn (fun r : ℝ ↦ min 1 ((n : ℝ) * ν.real (Set.Ici r))) (Set.Ioi 0) := by
    refine Integrable.mono' (g := fun r : ℝ ↦ (n : ℝ) * ν.real (Set.Ici r)) ?_ ?_ ?_
    · have hint_tail : IntegrableOn (fun r : ℝ ↦ ν.real (Set.Ici r)) (Set.Ioi 0) := by
        have hint_pos : IntegrableOn id (Set.Ici 0) ν := hint_id.integrableOn
        have hlc_int : IntegrableOn
            (fun r : ℝ ↦ (ν.restrict (Set.Ici 0)).real {a : ℝ | r ≤ a}) (Set.Ioi 0) := by
          refine ⟨Measurable.aestronglyMeasurable
            (Measurable.ennreal_toReal (Antitone.measurable fun r₁ r₂ hr ↦
              measure_mono (Set.Ici_subset_Ici.mpr hr))), ?_⟩
          have hfin := hint_pos.2
          have hfin_eq : ∫⁻ x in Set.Ici (0 : ℝ), ‖id x‖ₑ ∂ν =
              ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal x ∂ν :=
            setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ Real.eNorm_eq_ofReal hx
          rw [HasFiniteIntegral, hfin_eq, lintegral_eq_lintegral_meas_le (ν.restrict (Set.Ici 0))
            (ae_restrict_mem measurableSet_Ici) aemeasurable_id] at hfin
          refine lt_of_le_of_lt ?_ hfin
          refine setLIntegral_mono' measurableSet_Ioi fun r _ ↦ ?_
          rw [Real.eNorm_eq_ofReal measureReal_nonneg, Measure.real,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
        refine hlc_int.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
        have hr_pos : 0 < r := hr
        change (ν.restrict (Set.Ici 0)).real (Set.Ici r) = ν.real (Set.Ici r)
        have hset : Set.Ici r ∩ Set.Ici 0 = Set.Ici r :=
          Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr hr_pos.le)
        dsimp only [Measure.real]
        rw [Measure.restrict_apply measurableSet_Ici, hset]
      exact hint_tail.const_mul (n : ℝ)
    · refine Measurable.aestronglyMeasurable (measurable_const.min (measurable_const.mul ?_))
      exact Measurable.ennreal_toReal
        (Antitone.measurable fun r₁ r₂ hr ↦ measure_mono (Set.Ici_subset_Ici.mpr hr))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      have hnn : 0 ≤ min 1 ((n : ℝ) * ν.real (Set.Ici r)) :=
        le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact min_le_right _ _
  have hint_lhs : IntegrableOn
      (fun r : ℝ ↦ P.real {ω | r ≤ rowMax (fun i j ↦ W i j ω) i₀}) (Set.Ioi 0) := by
    refine hint_rhs.mono' ?_ ?_
    · exact Measurable.aestronglyMeasurable (Measurable.ennreal_toReal
        (Antitone.measurable fun r₁ r₂ hr ↦ measure_mono fun ω h ↦ hr.trans h))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact hpt r
  exact setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun r _ ↦ hpt r

private lemma integral_min_tail_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hpos : ∀ t ≥ T₀, 0 < rvTailQuantile ν id t⁻¹)
    (hpot : ∀ s ≥ T₀, ∀ t ≥ s,
      rvTailQuantile ν id t⁻¹ ≤ 2 * (t / s) ^ ((1 : ℝ) / 2) * rvTailQuantile ν id s⁻¹)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℝ} (hK3 : 3 ≤ K) (hKε : 9 / K ≤ ε)
    {M : ℕ} (hM1 : 1 ≤ M) (hMε : K / (M : ℝ) ≤ ε)
    {n : ℕ} (hnT : T₀ ≤ (n : ℝ))
    (hgm : rvTailQuantile ν id (((M : ℝ) * (n : ℝ))⁻¹) <
      (1 + ε) * rvTailQuantile ν id ((n : ℝ)⁻¹)) :
    ∫ r in Set.Ioi (0 : ℝ), min 1 ((n : ℝ) * ν.real (Set.Ici r)) ≤
      (1 + 3 * ε) * rvTailQuantile ν id ((n : ℝ)⁻¹) := by
  let g : ℝ → ℝ := rvTailQuantile ν id
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hgn_pos : 0 < g ((n : ℝ)⁻¹) := hpos (n : ℝ) hnT
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let a₁ : ℝ := (1 + ε) * g ((n : ℝ)⁻¹)
  let a₂ : ℝ := K * g ((n : ℝ)⁻¹)
  have ha₁_pos : 0 < a₁ := mul_pos (by linarith) hgn_pos
  have ha₁_lt_a₂ : a₁ < a₂ := mul_lt_mul_of_pos_right (by linarith) hgn_pos
  have ha₂_pos : 0 < a₂ := ha₁_pos.trans ha₁_lt_a₂
  let f : ℝ → ℝ := fun r ↦ min 1 ((n : ℝ) * ν.real (Set.Ici r))
  have hf_meas : Measurable f :=
    measurable_const.min (measurable_const.mul
      (Measurable.ennreal_toReal
        (Antitone.measurable fun r₁ r₂ hr ↦ measure_mono (Set.Ici_subset_Ici.mpr hr))))
  have hf_int_Ioc : ∀ a b : ℝ, IntegrableOn f (Set.Ioc a b) := by
    intro a b
    refine Integrable.mono' (g := fun _ : ℝ ↦ (1 : ℝ))
      (integrableOn_const (hs := by simp [Real.volume_Ioc])) hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
    have hnn : 0 ≤ f r := le_min zero_le_one (mul_nonneg hn_pos.le measureReal_nonneg)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact min_le_left _ _
  let C : ℝ := 9 * (g ((n : ℝ)⁻¹)) ^ 2
  have hC_nonneg : 0 ≤ C := by positivity
  have hf_bound_tail : ∀ r ∈ Set.Ioi a₂, f r ≤ C * r ^ (-2 : ℝ) := by
    intro r hr
    have hr_pos : 0 < r := ha₂_pos.trans hr
    have hr3 : 3 * g ((n : ℝ)⁻¹) ≤ r :=
      (mul_le_mul_of_nonneg_right hK3 hgn_pos.le).trans (le_of_lt hr)
    have hsq := measureReal_Ici_le_inv_sq hT₀ hpos hpot hnT hr3
    have hrpow : r⁻¹ ^ 2 = r ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast r⁻¹ 2, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
      norm_num
    have hmul : (n : ℝ) * ν.real (Set.Ici r) ≤ C * r ^ (-2 : ℝ) := by
      calc (n : ℝ) * ν.real (Set.Ici r)
          ≤ (n : ℝ) * (9 * (n : ℝ)⁻¹ * (g ((n : ℝ)⁻¹)) ^ 2 * r⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hn_pos.le
        _ = C * r ^ (-2 : ℝ) := by
            dsimp only [C]
            rw [hrpow]
            field_simp [hn_pos.ne']
    exact (min_le_right _ _).trans hmul
  have hint_rpow : IntegrableOn (fun r : ℝ ↦ C * r ^ (-2 : ℝ)) (Set.Ioi a₂) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha₂_pos).const_mul C
  have hf_int_Ioi : IntegrableOn f (Set.Ioi a₂) := by
    refine hint_rpow.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hnn : 0 ≤ f r := le_min zero_le_one (mul_nonneg hn_pos.le measureReal_nonneg)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hf_bound_tail r hr
  have hsplit1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 a₂ ∪ Set.Ioi a₂ :=
    (Set.Ioc_union_Ioi_eq_Ioi ha₂_pos.le).symm
  have hsplit2 : Set.Ioc 0 a₂ = Set.Ioc 0 a₁ ∪ Set.Ioc a₁ a₂ :=
    (Set.Ioc_union_Ioc_eq_Ioc ha₁_pos.le ha₁_lt_a₂.le).symm
  have hint_eq : ∫ r in Set.Ioi (0 : ℝ), f r =
      (∫ r in Set.Ioc 0 a₁, f r) + (∫ r in Set.Ioc a₁ a₂, f r) + (∫ r in Set.Ioi a₂, f r) := by
    rw [hsplit1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf_int_Ioc 0 a₂) hf_int_Ioi,
      hsplit2, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf_int_Ioc 0 a₁) (hf_int_Ioc a₁ a₂)]
  have hpiece1 : ∫ r in Set.Ioc 0 a₁, f r ≤ a₁ := by
    calc ∫ r in Set.Ioc 0 a₁, f r
        ≤ ∫ _ in Set.Ioc 0 a₁, (1 : ℝ) :=
          setIntegral_mono_on (hf_int_Ioc 0 a₁)
            (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc
            fun _ _ ↦ min_le_left _ _
      _ = a₁ := by simp [Measure.real, Real.volume_Ioc, ha₁_pos.le]
  have hpiece2 : ∫ r in Set.Ioc a₁ a₂, f r ≤ ε * g ((n : ℝ)⁻¹) := by
    have hMn_pos : 0 < (M : ℝ) * (n : ℝ) := mul_pos hM_pos hn_pos
    have hpt2 : ∀ r ∈ Set.Ioc a₁ a₂, f r ≤ (M : ℝ)⁻¹ := by
      intro r hr
      have hgr : g (((M : ℝ) * (n : ℝ))⁻¹) < r := hgm.trans hr.1
      have htail := measureReal_Ici_le_of_rvTailQuantile_id_lt (inv_pos.mpr hMn_pos) hgr
      have hmul : (n : ℝ) * ν.real (Set.Ici r) ≤ (M : ℝ)⁻¹ := by
        calc (n : ℝ) * ν.real (Set.Ici r)
            ≤ (n : ℝ) * ((M : ℝ) * (n : ℝ))⁻¹ := mul_le_mul_of_nonneg_left htail hn_pos.le
          _ = (M : ℝ)⁻¹ := by field_simp [hn_pos.ne', hM_pos.ne']
      exact (min_le_right _ _).trans hmul
    calc ∫ r in Set.Ioc a₁ a₂, f r
        ≤ ∫ _ in Set.Ioc a₁ a₂, (M : ℝ)⁻¹ :=
          setIntegral_mono_on (hf_int_Ioc a₁ a₂)
            (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc hpt2
      _ = (a₂ - a₁) * (M : ℝ)⁻¹ := by simp [Measure.real, Real.volume_Ioc, ha₁_lt_a₂.le]
      _ ≤ a₂ * (M : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hM_pos.le)
      _ = (K / (M : ℝ)) * g ((n : ℝ)⁻¹) := by dsimp only [a₂]; ring
      _ ≤ ε * g ((n : ℝ)⁻¹) := mul_le_mul_of_nonneg_right hMε hgn_pos.le
  have hpiece3 : ∫ r in Set.Ioi a₂, f r ≤ ε * g ((n : ℝ)⁻¹) := by
    have hrpow_val : ∫ r in Set.Ioi a₂, r ^ (-2 : ℝ) = a₂⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha₂_pos]
      norm_num
      exact Real.rpow_neg_one a₂
    calc ∫ r in Set.Ioi a₂, f r
        ≤ ∫ r in Set.Ioi a₂, C * r ^ (-2 : ℝ) :=
          setIntegral_mono_on hf_int_Ioi hint_rpow measurableSet_Ioi hf_bound_tail
      _ = C * ∫ r in Set.Ioi a₂, r ^ (-2 : ℝ) := integral_const_mul C _
      _ = (9 / K) * g ((n : ℝ)⁻¹) := by
          rw [hrpow_val]
          dsimp only [C, a₂]
          field_simp [hgn_pos.ne', (show K ≠ 0 by linarith)]
      _ ≤ ε * g ((n : ℝ)⁻¹) := mul_le_mul_of_nonneg_right hKε hgn_pos.le
  dsimp only [a₁] at hpiece1
  linarith

/-- Asymptotic upper bound $\mathbb{E}[\mathcal{M}_R] \le (1 + 3\varepsilon) n \, g(1/n)$ for
large $n$ under slow variation at $0^+$ of $g = \mathrm{rvTailQuantile}\,\nu\,\mathrm{id}$. -/
lemma expected_maxAssignment_upper_bound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)}
    {W : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {ν : Measure ℝ}
    (hW : ∀ n, IsIIDNonnegAssignment (P n) (W n) ν)
    (hg : IsSlowlyVaryingAtZero (rvTailQuantile ν id))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop,
      ∫ ω, maxAssignment (fun i j ↦ W n i j ω) ∂(P n) ≤
        (1 + 3 * ε) * ((n : ℝ) * rvTailQuantile ν id ((n : ℝ)⁻¹)) := by
  have := (hW 0).isProbabilityMeasure_law
  have hν_nonneg : ν (Set.Iio 0) = 0 := (hW 0).measure_Iio_zero
  obtain ⟨T₀, hT₀, hpos, hpot⟩ := exists_potter_bound_rvTailQuantile hν_nonneg hg
  have hint_id : Integrable id ν := integrable_id_of_potter hν_nonneg hT₀ hpos hpot
  let K : ℝ := max 3 (9 / ε)
  have hK3 : 3 ≤ K := le_max_left 3 (9 / ε)
  have hK_pos : 0 < K := by linarith
  have hKε : 9 / K ≤ ε := (div_le_iff₀ hK_pos).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hε0).mp (le_max_right 3 (9 / ε)))
  let M : ℕ := max 1 ⌈K / ε⌉₊
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMε : K / (M : ℝ) ≤ ε := by
    rw [div_le_iff₀ hM_pos, mul_comm]
    have hceil : K / ε ≤ (M : ℝ) :=
      (Nat.le_ceil (K / ε)).trans (Nat.cast_le.mpr (le_max_right 1 _))
    exact (div_le_iff₀ hε0).mp hceil
  let g : ℝ → ℝ := rvTailQuantile ν id
  have hL_sv : IsSlowlyVarying (fun t : ℝ ↦ g t⁻¹) :=
    isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hg
  have hlim : Tendsto (fun t : ℝ ↦ g (((M : ℝ) * t)⁻¹) / g t⁻¹) atTop (𝓝 1) :=
    hL_sv.tendsto_div hM_pos
  have hev_nat : ∀ᶠ n : ℕ in atTop,
      T₀ ≤ (n : ℝ) ∧ g (((M : ℝ) * (n : ℝ))⁻¹) / g ((n : ℝ)⁻¹) < 1 + ε :=
    tendsto_natCast_atTop_atTop.eventually
      ((eventually_ge_atTop T₀).and (hlim.eventually (gt_mem_nhds (by linarith))))
  filter_upwards [hev_nat] with n ⟨hnT, hratio⟩
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn : 0 < n := Nat.cast_pos.mp hn_real_pos
  have hgn_pos : 0 < g ((n : ℝ)⁻¹) := hpos (n : ℝ) hnT
  have hgm : g (((M : ℝ) * (n : ℝ))⁻¹) < (1 + ε) * g ((n : ℝ)⁻¹) :=
    (div_lt_iff₀ hgn_pos).mp hratio
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  calc ∫ ω, maxAssignment (fun i j ↦ W n i j ω) ∂(P n)
      ≤ (n : ℝ) * ∫ ω, rowMax (fun i j ↦ W n i j ω) ⟨0, hn⟩ ∂(P n) :=
        expected_maxAssignment_le_mul_rowMax hn (hW n) hint_id
    _ ≤ (n : ℝ) * ∫ r in Set.Ioi (0 : ℝ), min 1 ((n : ℝ) * ν.real (Set.Ici r)) :=
        mul_le_mul_of_nonneg_left (expected_rowMax_le_integral_tail (hW n) hint_id ⟨0, hn⟩)
          hn_real_pos.le
    _ ≤ (n : ℝ) * ((1 + 3 * ε) * g ((n : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left
          (integral_min_tail_le hT₀ hpos hpot hε0 hε1 hK3 hKε hM1 hMε hnT hgm)
          hn_real_pos.le
    _ = (1 + 3 * ε) * ((n : ℝ) * g ((n : ℝ)⁻¹)) := by ring

end Papers.arxiv_2205_01199
