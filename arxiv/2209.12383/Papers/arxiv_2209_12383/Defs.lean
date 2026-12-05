module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, "On Robustness of Double
   Linear Trading with Transaction Costs", arXiv:2209.12383 (v1),
   https://arxiv.org/abs/2209.12383, DOI: https://doi.org/10.1109/LCSYS.2022.3218541. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Moments.Variance

/-!
# Double Linear Trading Policy with Transaction Costs: Definitions and Dynamics

This module formalizes the foundational definitions, admissible weight set, account value
dynamics, and classical Simultaneous Long-Short (SLS) and risk-free asset specializations from
Section II of Chung-Han Hsieh, *On Robustness of Double Linear Trading with Transaction Costs*
(`arXiv:2209.12383v1`).

## Main declarations

* `Papers.arxiv_2209_12383.perPeriodReturn`,
  `Papers.arxiv_2209_12383.price_pos_and_perPeriodReturn_of_succ`: per-period return
  $X(k) := (S(k+1) - S(k)) / S(k)$ and positivity/return recovery from multiplicative price
  updates.
* `Papers.arxiv_2209_12383.integral_mem_Ioo_of_support_bounds`,
  `Papers.arxiv_2209_12383.variance_pos_of_support_bounds`: strict interior expectation and
  positive variance for bounded random variables with distinct support endpoints.
* `Papers.arxiv_2209_12383.wMax`, `Papers.arxiv_2209_12383.admissibleWeightSet`: maximum
  admissible weight $w_{\max} := \min\{1/(1+\varepsilon), 1/(X_{\max}+\varepsilon)\}$ and
  admissible weight interval $\mathcal{W} := [0, w_{\max}]$.
* `Papers.arxiv_2209_12383.longAccountValue`, `Papers.arxiv_2209_12383.shortAccountValue`,
  `Papers.arxiv_2209_12383.accountValue`, `Papers.arxiv_2209_12383.accountValue_eq_of_rec`,
  `Papers.arxiv_2209_12383.accountValue_eq_of_rec_of_bounded`: long, short, and overall account
  values $V_L(k)$, $V_S(k)$, and $V(k)$ and equivalence between recursive and product forms.
* `Papers.arxiv_2209_12383.longPolicy`, `Papers.arxiv_2209_12383.shortPolicy`,
  `Papers.arxiv_2209_12383.doubleLinearPolicy`,
  `Papers.arxiv_2209_12383.pure_long_of_alpha_one`: double linear feedback policies $\pi_L(k)$,
  $\pi_S(k)$, and $\pi(k) = \pi_L(k) + \pi_S(k)$, and pure long specialization at $\alpha = 1$.
* `Papers.arxiv_2209_12383.slsLongPolicy`, `Papers.arxiv_2209_12383.slsShortPolicy`,
  `Papers.arxiv_2209_12383.sls_eq_doubleLinearPolicy`: equivalence with the classical SLS
  controller at $\alpha = 1/2$, $\pi_0 = w V_0 / 2$, and $V_L(0) = V_S(0) = V_0 / 2$.
* `Papers.arxiv_2209_12383.riskFreeLongAccountStep`,
  `Papers.arxiv_2209_12383.riskFreeLongAccountValue`,
  `Papers.arxiv_2209_12383.riskFreeLongAccountValue_zero_rate`,
  `Papers.arxiv_2209_12383.riskFreeLongAccountValue_zero_rate_of_eq`: risk-free asset long-account
  trajectory and reduction to the zero-interest recursion when $r(k) = 0$.

## Source correspondence

* Section II-A (`SECTION: Problem Formulation`): `perPeriodReturn`,
  `price_succ_of_perPeriodReturn`, `price_pos_and_perPeriodReturn_of_succ`,
  `memLp_two_of_ae_bounds`, `integral_mem_Icc_of_ae_bounds`,
  `integral_mem_Ioo_of_support_bounds`, `variance_pos_of_support_bounds`.
* Section II-B (`eq: double linear feedback`, Remark 2.2): `wMax`, `admissibleWeightSet`,
  `longPolicy`, `shortPolicy`, `doubleLinearPolicy`, `pure_long_of_alpha_one`.
* Section II-C (`eq: V_L and V_S`, Remark 2.3): `shiftedLongReturn`, `shiftedShortReturn`,
  `longAccountValue`, `shortAccountValue`, `accountValue`, `longAccountValue_succ`,
  `longAccountValue_nonneg_ae`, `shortAccountValue_nonneg_and_succ_ae`, `accountValue_eq_of_rec`,
  `accountValue_eq_of_rec_of_bounded`, `slsLongPolicy`, `slsShortPolicy`,
  `sls_eq_doubleLinearPolicy`, `riskFreeLongAccountStep`, `riskFreeLongAccountValue`,
  `riskFreeLongAccountStep_zero_rate`, `riskFreeLongAccountValue_zero_rate`,
  `riskFreeLongAccountValue_zero_rate_of_eq`.

## Formalization notes

None in Section II.
-/

public section

namespace Papers.arxiv_2209_12383

open MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal

section Returns

variable {Ω : Type*}

/-- The per-period return $X(k) := (S(k+1) - S(k)) / S(k)$ of an asset price process $S$. -/
@[expose]
noncomputable def perPeriodReturn (S : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (S (k + 1) ω - S k ω) / S k ω

lemma perPeriodReturn_def (S : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    perPeriodReturn S k ω = (S (k + 1) ω - S k ω) / S k ω := by
  rfl

/-- Price evolution in terms of the per-period return when $S(k, \omega) \neq 0$. -/
lemma price_succ_of_perPeriodReturn {S : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω} (hS : S k ω ≠ 0) :
    S (k + 1) ω = S k ω * (1 + perPeriodReturn S k ω) := by
  simp only [perPeriodReturn]
  field_simp [hS]
  ring

/-- If $S(0, \omega) > 0$, $X(k, \omega) > -1$, and
$S(k + 1, \omega) = S(k, \omega)(1 + X(k, \omega))$ for all $k$, then $S(k, \omega) > 0$ and the
per-period return equals $X(k, \omega)$ for all $k$. -/
lemma price_pos_and_perPeriodReturn_of_succ {S X : ℕ → Ω → ℝ} {ω : Ω}
    (hS0 : 0 < S 0 ω) (hX : ∀ k, -1 < X k ω)
    (hsucc : ∀ k, S (k + 1) ω = S k ω * (1 + X k ω)) :
    ∀ k, 0 < S k ω ∧ perPeriodReturn S k ω = X k ω := by
  have hpos : ∀ k, 0 < S k ω := by
    intro k
    induction k with
    | zero => exact hS0
    | succ k ih =>
      rw [hsucc k]
      exact mul_pos ih (by linarith [hX k])
  intro k
  refine ⟨hpos k, ?_⟩
  simp only [perPeriodReturn, hsucc k]
  field_simp [(hpos k).ne']
  ring

end Returns

section ReturnMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measurable random variable bounded almost everywhere in $[X_{\min}, X_{\max}]$ belongs to
$L^2(P)$ and is integrable under any probability measure $P$. -/
lemma memLp_two_of_ae_bounds {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hYm : AEMeasurable Y P) {Xmin Xmax : ℝ} (hY : ∀ᵐ ω ∂P, Xmin ≤ Y ω ∧ Y ω ≤ Xmax) :
    MemLp Y 2 P := by
  refine MemLp.of_bound hYm.aestronglyMeasurable (max |Xmin| |Xmax|) ?_
  filter_upwards [hY] with ω ⟨hlo, hhi⟩
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : -|Xmin| ≤ Xmin := neg_abs_le Xmin
    have h2 : |Xmin| ≤ max |Xmin| |Xmax| := le_max_left _ _
    linarith
  · have h1 : Xmax ≤ |Xmax| := le_abs_self Xmax
    have h2 : |Xmax| ≤ max |Xmin| |Xmax| := le_max_right _ _
    linarith

/-- If $X_{\min} \le Y \le X_{\max}$ almost everywhere under a probability measure $P$, then
$\mathbb{E}[Y] \in [X_{\min}, X_{\max}]$. -/
lemma integral_mem_Icc_of_ae_bounds {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hYi : Integrable Y P) {Xmin Xmax : ℝ} (hY : ∀ᵐ ω ∂P, Xmin ≤ Y ω ∧ Y ω ≤ Xmax) :
    P[Y] ∈ Set.Icc Xmin Xmax := by
  refine ⟨?_, ?_⟩
  · have hle : P[fun _ ↦ Xmin] ≤ P[Y] :=
      integral_mono_ae (integrable_const Xmin) hYi (hY.mono fun _ h ↦ h.1)
    simpa using hle
  · have hle : P[Y] ≤ P[fun _ ↦ Xmax] :=
      integral_mono_ae hYi (integrable_const Xmax) (hY.mono fun _ h ↦ h.2)
    simpa using hle

/-- If $X_{\min} < X_{\max}$ both lie in the topological support of the law of $Y$ and
$X_{\min} \le Y \le X_{\max}$ almost everywhere, then the expectation $\mathbb{E}[Y]$ lies
strictly inside $(X_{\min}, X_{\max})$. -/
lemma integral_mem_Ioo_of_support_bounds {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hYm : Measurable Y) {Xmin Xmax : ℝ} (hlt : Xmin < Xmax)
    (hY : ∀ᵐ ω ∂P, Xmin ≤ Y ω ∧ Y ω ≤ Xmax)
    (hsupp_min : Xmin ∈ (P.map Y).support) (hsupp_max : Xmax ∈ (P.map Y).support) :
    P[Y] ∈ Set.Ioo Xmin Xmax := by
  have hYi : Integrable Y P := (memLp_two_of_ae_bounds hYm.aemeasurable hY).integrable one_le_two
  set mid : ℝ := (Xmin + Xmax) / 2
  have hmin_lt_mid : Xmin < mid := by simp only [mid]; linarith
  have hmid_lt_max : mid < Xmax := by simp only [mid]; linarith
  refine ⟨?_, ?_⟩
  · set B : Set Ω := {ω | mid < Y ω}
    have hBm : MeasurableSet B := hYm measurableSet_Ioi
    have hB_pos : 0 < P B := by
      have hnhds : Set.Ioi mid ∈ 𝓝 Xmax := Ioi_mem_nhds hmid_lt_max
      have hmap_pos : 0 < (P.map Y) (Set.Ioi mid) :=
        (Measure.mem_support_iff_forall Xmax).mp hsupp_max (Set.Ioi mid) hnhds
      rwa [Measure.map_apply hYm measurableSet_Ioi] at hmap_pos
    have hB_real_pos : 0 < P.real B := ENNReal.toReal_pos hB_pos.ne' (measure_ne_top P B)
    have h_ind_le : B.indicator (fun _ ↦ mid - Xmin) ≤ᵐ[P] fun ω ↦ Y ω - Xmin := by
      filter_upwards [hY] with ω ⟨hlo, _⟩
      by_cases hω_mem : ω ∈ B
      · rw [Set.indicator_of_mem hω_mem]
        have hω : mid < Y ω := hω_mem
        linarith
      · rw [Set.indicator_of_notMem hω_mem]
        linarith
    have h_int_pos : 0 < P[fun ω ↦ Y ω - Xmin] := by
      have h1 : P[B.indicator (fun _ ↦ mid - Xmin)] ≤ P[fun ω ↦ Y ω - Xmin] :=
        integral_mono_ae ((integrable_const _).indicator hBm) (hYi.sub (integrable_const Xmin))
          h_ind_le
      rw [integral_indicator_const _ hBm, smul_eq_mul] at h1
      have h2 : 0 < P.real B * (mid - Xmin) := mul_pos hB_real_pos (by linarith)
      linarith
    have hsub : P[fun ω ↦ Y ω - Xmin] = P[Y] - Xmin := by
      rw [integral_sub hYi (integrable_const Xmin), integral_const]
      simp
    linarith
  · set A : Set Ω := {ω | Y ω < mid}
    have hAm : MeasurableSet A := hYm measurableSet_Iio
    have hA_pos : 0 < P A := by
      have hnhds : Set.Iio mid ∈ 𝓝 Xmin := Iio_mem_nhds hmin_lt_mid
      have hmap_pos : 0 < (P.map Y) (Set.Iio mid) :=
        (Measure.mem_support_iff_forall Xmin).mp hsupp_min (Set.Iio mid) hnhds
      rwa [Measure.map_apply hYm measurableSet_Iio] at hmap_pos
    have hA_real_pos : 0 < P.real A := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top P A)
    have h_ind_le : A.indicator (fun _ ↦ Xmax - mid) ≤ᵐ[P] fun ω ↦ Xmax - Y ω := by
      filter_upwards [hY] with ω ⟨_, hhi⟩
      by_cases hω_mem : ω ∈ A
      · rw [Set.indicator_of_mem hω_mem]
        have hω : Y ω < mid := hω_mem
        linarith
      · rw [Set.indicator_of_notMem hω_mem]
        linarith
    have h_int_pos : 0 < P[fun ω ↦ Xmax - Y ω] := by
      have h1 : P[A.indicator (fun _ ↦ Xmax - mid)] ≤ P[fun ω ↦ Xmax - Y ω] :=
        integral_mono_ae ((integrable_const _).indicator hAm) ((integrable_const Xmax).sub hYi)
          h_ind_le
      rw [integral_indicator_const _ hAm, smul_eq_mul] at h1
      have h2 : 0 < P.real A * (Xmax - mid) := mul_pos hA_real_pos (by linarith)
      linarith
    have hsub : P[fun ω ↦ Xmax - Y ω] = Xmax - P[Y] := by
      rw [integral_sub (integrable_const Xmax) hYi, integral_const]
      simp
    linarith

/-- If $X_{\min} < X_{\max}$ both lie in the topological support of the law of $Y$ and
$X_{\min} \le Y \le X_{\max}$ almost everywhere under a probability measure $P$, then
$\mathrm{Var}(Y) > 0$. -/
lemma variance_pos_of_support_bounds {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hYm : Measurable Y) {Xmin Xmax : ℝ} (hlt : Xmin < Xmax)
    (hY : ∀ᵐ ω ∂P, Xmin ≤ Y ω ∧ Y ω ≤ Xmax)
    (hsupp_min : Xmin ∈ (P.map Y).support) (hsupp_max : Xmax ∈ (P.map Y).support) :
    0 < Var[Y; P] := by
  have hY2 : MemLp Y 2 P := memLp_two_of_ae_bounds hYm.aemeasurable hY
  have hYi : Integrable Y P := hY2.integrable one_le_two
  have hmean : P[Y] ∈ Set.Ioo Xmin Xmax :=
    integral_mem_Ioo_of_support_bounds hYm hlt hY hsupp_min hsupp_max
  have hYsq_i : Integrable (fun ω ↦ Y ω ^ 2) P := by
    refine (memLp_two_of_ae_bounds (Xmin := 0) (Xmax := (max |Xmin| |Xmax|) ^ 2)
      (hYm.pow_const 2).aemeasurable ?_).integrable one_le_two
    filter_upwards [hY] with ω ⟨hlo, hhi⟩
    refine ⟨sq_nonneg _, ?_⟩
    have h1 : -|Xmin| ≤ Xmin := neg_abs_le Xmin
    have h2 : Xmax ≤ |Xmax| := le_abs_self Xmax
    have h3 : |Xmin| ≤ max |Xmin| |Xmax| := le_max_left _ _
    have h4 : |Xmax| ≤ max |Xmin| |Xmax| := le_max_right _ _
    nlinarith
  have h_sq_i : Integrable (fun ω ↦ (Y ω - P[Y]) ^ 2) P := by
    have hfun : (fun ω ↦ (Y ω - P[Y]) ^ 2) =
        fun ω ↦ (Y ω ^ 2 - 2 * P[Y] * Y ω) + P[Y] ^ 2 := by
      ext ω
      ring
    rw [hfun]
    exact (hYsq_i.sub (hYi.const_mul (2 * P[Y]))).add (integrable_const _)
  have h_int_expanded : P[fun ω ↦ (Y ω - P[Y]) ^ 2] =
      P[fun ω ↦ Y ω ^ 2] - 2 * P[Y] * P[Y] + P[Y] ^ 2 := by
    have h1 : P[fun ω ↦ (Y ω - P[Y]) ^ 2] =
        P[fun ω ↦ Y ω ^ 2 - 2 * P[Y] * Y ω + P[Y] ^ 2] :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    have h2 : P[fun ω ↦ Y ω ^ 2 - 2 * P[Y] * Y ω + P[Y] ^ 2] =
        P[fun ω ↦ Y ω ^ 2 - 2 * P[Y] * Y ω] + P[fun _ : Ω ↦ P[Y] ^ 2] :=
      integral_add (f := fun ω ↦ Y ω ^ 2 - 2 * P[Y] * Y ω) (g := fun _ ↦ P[Y] ^ 2)
        (hYsq_i.sub (hYi.const_mul (2 * P[Y]))) (integrable_const _)
    have h3 : P[fun ω ↦ Y ω ^ 2 - 2 * P[Y] * Y ω] =
        P[fun ω ↦ Y ω ^ 2] - P[fun ω ↦ 2 * P[Y] * Y ω] :=
      integral_sub (f := fun ω ↦ Y ω ^ 2) (g := fun ω ↦ 2 * P[Y] * Y ω)
        hYsq_i (hYi.const_mul (2 * P[Y]))
    rw [h1, h2, h3, integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
  have hvar_eq : Var[Y; P] = P[fun ω ↦ (Y ω - P[Y]) ^ 2] := by
    rw [variance_eq_sub hY2, h_int_expanded]
    simp only [Pi.pow_apply]
    ring
  set mid : ℝ := (P[Y] + Xmin) / 2
  have hmin_lt_mid : Xmin < mid := by simp only [mid]; linarith [hmean.1]
  have hmid_lt_mean : mid < P[Y] := by simp only [mid]; linarith [hmean.1]
  set A : Set Ω := {ω | Y ω < mid}
  have hAm : MeasurableSet A := hYm measurableSet_Iio
  have hA_pos : 0 < P A := by
    have hnhds : Set.Iio mid ∈ 𝓝 Xmin := Iio_mem_nhds hmin_lt_mid
    have hmap_pos : 0 < (P.map Y) (Set.Iio mid) :=
      (Measure.mem_support_iff_forall Xmin).mp hsupp_min (Set.Iio mid) hnhds
    rwa [Measure.map_apply hYm measurableSet_Iio] at hmap_pos
  have hA_real_pos : 0 < P.real A := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top P A)
  set c : ℝ := (P[Y] - mid) ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (by linarith)
  have h_ind_le : A.indicator (fun _ ↦ c) ≤ᵐ[P] fun ω ↦ (Y ω - P[Y]) ^ 2 := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    by_cases hω_mem : ω ∈ A
    · rw [Set.indicator_of_mem hω_mem]
      have hω : Y ω < mid := hω_mem
      simp only [c]
      nlinarith
    · rw [Set.indicator_of_notMem hω_mem]
      exact sq_nonneg _
  have hle : P[A.indicator (fun _ ↦ c)] ≤ P[fun ω ↦ (Y ω - P[Y]) ^ 2] :=
    integral_mono_ae ((integrable_const c).indicator hAm) h_sq_i h_ind_le
  rw [integral_indicator_const _ hAm, smul_eq_mul] at hle
  have hpos : 0 < P.real A * c := mul_pos hA_real_pos hc_pos
  linarith

end ReturnMoments

section AdmissibleWeight

/-- The maximum admissible decision weight
$w_{\max} := \min\{1/(1+\varepsilon),\, 1/(X_{\max}+\varepsilon)\}$. -/
@[expose]
noncomputable def wMax (Xmax ε : ℝ) : ℝ :=
  min (1 / (1 + ε)) (1 / (Xmax + ε))

lemma wMax_def (Xmax ε : ℝ) :
    wMax Xmax ε = min (1 / (1 + ε)) (1 / (Xmax + ε)) := by
  rfl

/-- The admissible weight interval $\mathcal{W} := [0, w_{\max}]$. -/
@[expose]
noncomputable def admissibleWeightSet (Xmax ε : ℝ) : Set ℝ :=
  Set.Icc 0 (wMax Xmax ε)

lemma mem_admissibleWeightSet_iff {Xmax ε w : ℝ} :
    w ∈ admissibleWeightSet Xmax ε ↔ 0 ≤ w ∧ w ≤ wMax Xmax ε := by
  rfl

lemma nonneg_of_mem_admissibleWeightSet {Xmax ε w : ℝ} (hw : w ∈ admissibleWeightSet Xmax ε) :
    0 ≤ w :=
  hw.1

lemma wMax_pos {Xmax ε : ℝ} (hXmax : 0 < Xmax) (hε : 0 ≤ ε) :
    0 < wMax Xmax ε := by
  simp only [wMax, lt_min_iff]
  exact ⟨one_div_pos.mpr (by linarith), one_div_pos.mpr (by linarith)⟩

lemma wMax_le_one_div_one_add (Xmax ε : ℝ) :
    wMax Xmax ε ≤ 1 / (1 + ε) :=
  min_le_left _ _

lemma wMax_le_one_div_xmax_add (Xmax ε : ℝ) :
    wMax Xmax ε ≤ 1 / (Xmax + ε) :=
  min_le_right _ _

lemma wMax_le_one {Xmax ε : ℝ} (hε : 0 ≤ ε) :
    wMax Xmax ε ≤ 1 := by
  have h1 : wMax Xmax ε ≤ 1 / (1 + ε) := wMax_le_one_div_one_add Xmax ε
  have h2 : 1 / (1 + ε) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  linarith

lemma le_one_of_mem_admissibleWeightSet {Xmax ε w : ℝ} (hε : 0 ≤ ε)
    (hw : w ∈ admissibleWeightSet Xmax ε) : w ≤ 1 :=
  hw.2.trans (wMax_le_one hε)

end AdmissibleWeight

section Dynamics

variable {Ω : Type*}

/-- Transaction-cost-shifted return for the long position:
$\widetilde{X}_L(k) := X(k) - \varepsilon$. -/
@[expose]
def shiftedLongReturn (X : ℕ → Ω → ℝ) (ε : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  X k ω - ε

/-- Transaction-cost-shifted return for the short position:
$\widetilde{X}_S(k) := X(k) + \varepsilon$. -/
@[expose]
def shiftedShortReturn (X : ℕ → Ω → ℝ) (ε : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  X k ω + ε

/-- One-period multiplicative growth factor $1 + w \widetilde{X}_L(k)$ for the long account. -/
@[expose]
def longReturnFactor (X : ℕ → Ω → ℝ) (w ε : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  1 + w * shiftedLongReturn X ε k ω

/-- One-period multiplicative growth factor $1 - w \widetilde{X}_S(k)$ for the short account. -/
@[expose]
def shortReturnFactor (X : ℕ → Ω → ℝ) (w ε : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  1 - w * shiftedShortReturn X ε k ω

/-- Long account value
$V_L(k) := \left(\prod_{j=0}^{k-1} (1 + w \widetilde{X}_L(j))\right) \alpha V_0$. -/
@[expose]
def longAccountValue (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (∏ j ∈ Finset.range k, longReturnFactor X w ε j ω) * (α * V0)

/-- Short account value
$V_S(k) := \left(\prod_{j=0}^{k-1} (1 - w \widetilde{X}_S(j))\right) (1 - \alpha) V_0$. -/
@[expose]
def shortAccountValue (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (∏ j ∈ Finset.range k, shortReturnFactor X w ε j ω) * ((1 - α) * V0)

/-- Overall account value $V(k) := V_L(k) + V_S(k)$. -/
@[expose]
def accountValue (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  longAccountValue V0 α w ε X k ω + shortAccountValue V0 α w ε X k ω

/-- Long trading policy $\pi_L(k) := w V_L(k)$. -/
@[expose]
def longPolicy (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  w * longAccountValue V0 α w ε X k ω

/-- Short trading policy $\pi_S(k) := -w V_S(k)$. -/
@[expose]
def shortPolicy (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  -w * shortAccountValue V0 α w ε X k ω

/-- Double linear trading policy $\pi(k) := \pi_L(k) + \pi_S(k)$. -/
@[expose]
def doubleLinearPolicy (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  longPolicy V0 α w ε X k ω + shortPolicy V0 α w ε X k ω

lemma shiftedLongReturn_def (X : ℕ → Ω → ℝ) (ε : ℝ) (k : ℕ) (ω : Ω) :
    shiftedLongReturn X ε k ω = X k ω - ε := by
  rfl

lemma shiftedShortReturn_def (X : ℕ → Ω → ℝ) (ε : ℝ) (k : ℕ) (ω : Ω) :
    shiftedShortReturn X ε k ω = X k ω + ε := by
  rfl

lemma longReturnFactor_def (X : ℕ → Ω → ℝ) (w ε : ℝ) (k : ℕ) (ω : Ω) :
    longReturnFactor X w ε k ω = 1 + w * (X k ω - ε) := by
  rfl

lemma shortReturnFactor_def (X : ℕ → Ω → ℝ) (w ε : ℝ) (k : ℕ) (ω : Ω) :
    shortReturnFactor X w ε k ω = 1 - w * (X k ω + ε) := by
  rfl

lemma longAccountValue_def (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    longAccountValue V0 α w ε X k ω =
      (∏ j ∈ Finset.range k, longReturnFactor X w ε j ω) * (α * V0) := by
  rfl

lemma shortAccountValue_def (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    shortAccountValue V0 α w ε X k ω =
      (∏ j ∈ Finset.range k, shortReturnFactor X w ε j ω) * ((1 - α) * V0) := by
  rfl

lemma accountValue_def (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    accountValue V0 α w ε X k ω =
      longAccountValue V0 α w ε X k ω + shortAccountValue V0 α w ε X k ω := by
  rfl

lemma longPolicy_def (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    longPolicy V0 α w ε X k ω = w * longAccountValue V0 α w ε X k ω := by
  rfl

lemma shortPolicy_def (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    shortPolicy V0 α w ε X k ω = -w * shortAccountValue V0 α w ε X k ω := by
  rfl

lemma doubleLinearPolicy_def (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    doubleLinearPolicy V0 α w ε X k ω =
      longPolicy V0 α w ε X k ω + shortPolicy V0 α w ε X k ω := by
  rfl

@[simp]
lemma longAccountValue_zero (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    longAccountValue V0 α w ε X 0 ω = α * V0 := by
  simp [longAccountValue]

@[simp]
lemma shortAccountValue_zero (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    shortAccountValue V0 α w ε X 0 ω = (1 - α) * V0 := by
  simp [shortAccountValue]

@[simp]
lemma accountValue_zero (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    accountValue V0 α w ε X 0 ω = V0 := by
  simp only [accountValue, longAccountValue_zero, shortAccountValue_zero]
  ring

/-- Closed-form expression for the overall account value $V(k)$ in terms of $V_0$ and $\alpha$. -/
lemma accountValue_eq_closed_form (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    accountValue V0 α w ε X k ω =
      V0 * (α * (∏ j ∈ Finset.range k, longReturnFactor X w ε j ω) +
        (1 - α) * (∏ j ∈ Finset.range k, shortReturnFactor X w ε j ω)) := by
  simp only [accountValue, longAccountValue, shortAccountValue]
  ring

/-- Reduction to the pure long linear strategy when $\alpha = 1$:
$V_S(k) = 0$, $\pi_S(k) = 0$, $V(k) = V_L(k)$, and $\pi(k) = w V(k)$. -/
lemma pure_long_of_alpha_one (V0 w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    shortAccountValue V0 1 w ε X k ω = 0 ∧
      shortPolicy V0 1 w ε X k ω = 0 ∧
      accountValue V0 1 w ε X k ω = longAccountValue V0 1 w ε X k ω ∧
      doubleLinearPolicy V0 1 w ε X k ω = w * accountValue V0 1 w ε X k ω := by
  simp only [shortAccountValue, shortPolicy, accountValue, doubleLinearPolicy, longPolicy]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Recursive update equation for the long account value:
$V_L(k+1) = V_L(k) + X(k)\pi_L(k) - \varepsilon \pi_L(k)$. -/
lemma longAccountValue_succ (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    longAccountValue V0 α w ε X (k + 1) ω =
      longAccountValue V0 α w ε X k ω +
        X k ω * longPolicy V0 α w ε X k ω - ε * longPolicy V0 α w ε X k ω := by
  simp only [longAccountValue, longPolicy, longReturnFactor, shiftedLongReturn,
    Finset.prod_range_succ]
  ring

/-- Recursive update equation for the short account value when $w \ge 0$ and $V_S(k) \ge 0$:
$V_S(k+1) = V_S(k) + X(k)\pi_S(k) - \varepsilon |\pi_S(k)|$. -/
lemma shortAccountValue_succ_of_nonneg {V0 α w ε : ℝ} {X : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω}
    (hw : 0 ≤ w) (hVS : 0 ≤ shortAccountValue V0 α w ε X k ω) :
    shortAccountValue V0 α w ε X (k + 1) ω =
      shortAccountValue V0 α w ε X k ω +
        X k ω * shortPolicy V0 α w ε X k ω - ε * |shortPolicy V0 α w ε X k ω| := by
  have habs : |shortPolicy V0 α w ε X k ω| = w * shortAccountValue V0 α w ε X k ω := by
    simp only [shortPolicy, neg_mul, abs_neg, abs_mul, abs_of_nonneg hw, abs_of_nonneg hVS]
  rw [habs]
  simp only [shortAccountValue, shortPolicy, shortReturnFactor, shiftedShortReturn,
    Finset.prod_range_succ]
  ring

/-- Under $V_0 > 0$, $-1 < X_{\min}$, $\varepsilon \in [0, 1]$,
$\alpha \in [0, 1]$, $w \in \mathcal{W}$, and $X_{\min} \le X(j) \le X_{\max}$ almost everywhere,
the long account value $V_L(k)$ is almost surely nonnegative for all $k$. -/
lemma longAccountValue_nonneg_ae [MeasurableSpace Ω] {P : Measure Ω}
    {V0 α w ε Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hV0 : 0 < V0) (hXmin : -1 < Xmin)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ admissibleWeightSet Xmax ε)
    (hX : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax) :
    ∀ᵐ ω ∂P, ∀ k, 0 ≤ longAccountValue V0 α w ε X k ω := by
  have hpos_one_add : 0 < 1 + ε := by linarith [hε.1]
  rw [← ae_all_iff] at hX
  filter_upwards [hX] with ω hω k
  simp only [longAccountValue]
  refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (mul_nonneg hα.1 hV0.le)
  simp only [longReturnFactor, shiftedLongReturn]
  have hw_le : w ≤ 1 / (1 + ε) := hw.2.trans (wMax_le_one_div_one_add Xmax ε)
  have h1 : w * (1 + ε) ≤ 1 := (le_div_iff₀ hpos_one_add).mp hw_le
  have h2 : -(1 + ε) ≤ X j ω - ε := by linarith [(hω j).1, hXmin]
  have h3 : w * (-(1 + ε)) ≤ w * (X j ω - ε) := mul_le_mul_of_nonneg_left h2 hw.1
  linarith

/-- Under $V_0 > 0$, $\alpha \in [0, 1]$, $\varepsilon \in [0, 1]$, $w \in \mathcal{W}$, and
$X(j) \le X_{\max}$ almost everywhere, the short account value $V_S(k)$ is almost surely
nonnegative for all $k$, and the stochastic recursive equation
$V_S(k+1) = V_S(k) + X(k)\pi_S(k) - \varepsilon |\pi_S(k)|$ holds almost surely. -/
lemma shortAccountValue_nonneg_and_succ_ae [MeasurableSpace Ω] {P : Measure Ω}
    {V0 α w ε Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hV0 : 0 < V0) (hXmax : 0 < Xmax) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ admissibleWeightSet Xmax ε)
    (hX : ∀ j, ∀ᵐ ω ∂P, X j ω ≤ Xmax) :
    ∀ᵐ ω ∂P, ∀ k, 0 ≤ shortAccountValue V0 α w ε X k ω ∧
      shortAccountValue V0 α w ε X (k + 1) ω =
        shortAccountValue V0 α w ε X k ω +
          X k ω * shortPolicy V0 α w ε X k ω - ε * |shortPolicy V0 α w ε X k ω| := by
  rw [← ae_all_iff] at hX
  filter_upwards [hX] with ω hω k
  have hVS_nonneg : 0 ≤ shortAccountValue V0 α w ε X k ω := by
    simp only [shortAccountValue]
    refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (mul_nonneg (by linarith [hα.2]) hV0.le)
    simp only [shortReturnFactor, shiftedShortReturn]
    have hw_le : w ≤ 1 / (Xmax + ε) := hw.2.trans (wMax_le_one_div_xmax_add Xmax ε)
    have h1 : w * (X j ω + ε) ≤ w * (Xmax + ε) :=
      mul_le_mul_of_nonneg_left (by linarith [hω j]) hw.1
    have h2 : w * (Xmax + ε) ≤ 1 :=
      (le_div_iff₀ (by linarith [hXmax, hε.1])).mp hw_le
    linarith
  exact ⟨hVS_nonneg, shortAccountValue_succ_of_nonneg hw.1 hVS_nonneg⟩

/-- Any pair of trajectories $(V_L(k), V_S(k))$ starting from $V_L(0) = \alpha V_0$ and
$V_S(0) = (1 - \alpha) V_0$ and satisfying the recursive dynamics with $w \ge 0$ and
$V_S(k) \ge 0$ coincides with the closed-form product expressions for $V_L(k)$, $V_S(k)$, and
$V(k) = V_L(k) + V_S(k)$. -/
lemma accountValue_eq_of_rec {V0 α w ε : ℝ} {X VL VS : ℕ → Ω → ℝ} {ω : Ω}
    (hw : 0 ≤ w) (hVS : ∀ k, 0 ≤ VS k ω)
    (hVL0 : VL 0 ω = α * V0) (hVS0 : VS 0 ω = (1 - α) * V0)
    (hVL_rec : ∀ k, VL (k + 1) ω = VL k ω + X k ω * (w * VL k ω) - ε * (w * VL k ω))
    (hVS_rec : ∀ k, VS (k + 1) ω = VS k ω + X k ω * (-w * VS k ω) - ε * |-w * VS k ω|) :
    ∀ k, VL k ω = longAccountValue V0 α w ε X k ω ∧
      VS k ω = shortAccountValue V0 α w ε X k ω ∧
      VL k ω + VS k ω = accountValue V0 α w ε X k ω := by
  intro k
  induction k with
  | zero =>
    have h1 : VL 0 ω = longAccountValue V0 α w ε X 0 ω := by
      rw [hVL0, longAccountValue_zero]
    have h2 : VS 0 ω = shortAccountValue V0 α w ε X 0 ω := by
      rw [hVS0, shortAccountValue_zero]
    refine ⟨h1, h2, ?_⟩
    rw [h1, h2, accountValue_def]
  | succ k ih =>
    have h1 : VL (k + 1) ω = longAccountValue V0 α w ε X (k + 1) ω := by
      rw [hVL_rec k, ih.1, longAccountValue_succ, longPolicy_def]
    have hVS_nonneg : 0 ≤ shortAccountValue V0 α w ε X k ω := ih.2.1 ▸ hVS k
    have h2 : VS (k + 1) ω = shortAccountValue V0 α w ε X (k + 1) ω := by
      rw [hVS_rec k, ih.2.1, shortAccountValue_succ_of_nonneg hw hVS_nonneg, shortPolicy_def]
    refine ⟨h1, h2, ?_⟩
    rw [h1, h2, accountValue_def]

/-- Any pair of trajectories $(V_L(k), V_S(k))$ starting from $V_L(0) = \alpha V_0$ and
$V_S(0) = (1 - \alpha) V_0$ and satisfying the recursive dynamics under $V_0 > 0$,
$X_{\max} > 0$, $\varepsilon \in [0, 1]$, $\alpha \in [0, 1]$, $w \in \mathcal{W}$, and
$X(j, \omega) \le X_{\max}$ satisfies $V_S(k, \omega) \ge 0$ and coincides with the closed-form
product expressions for $V_L(k)$, $V_S(k)$, and $V(k) = V_L(k) + V_S(k)$. -/
lemma accountValue_eq_of_rec_of_bounded {V0 α w ε Xmax : ℝ} {X VL VS : ℕ → Ω → ℝ} {ω : Ω}
    (hV0 : 0 < V0) (hXmax : 0 < Xmax) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ admissibleWeightSet Xmax ε)
    (hX : ∀ j, X j ω ≤ Xmax)
    (hVL0 : VL 0 ω = α * V0) (hVS0 : VS 0 ω = (1 - α) * V0)
    (hVL_rec : ∀ k, VL (k + 1) ω = VL k ω + X k ω * (w * VL k ω) - ε * (w * VL k ω))
    (hVS_rec : ∀ k, VS (k + 1) ω = VS k ω + X k ω * (-w * VS k ω) - ε * |-w * VS k ω|) :
    ∀ k, 0 ≤ VS k ω ∧ VL k ω = longAccountValue V0 α w ε X k ω ∧
      VS k ω = shortAccountValue V0 α w ε X k ω ∧
      VL k ω + VS k ω = accountValue V0 α w ε X k ω := by
  have hVS : ∀ k, 0 ≤ VS k ω := by
    intro k
    induction k with
    | zero =>
      rw [hVS0]
      exact mul_nonneg (by linarith [hα.2]) hV0.le
    | succ k ih =>
      rw [hVS_rec k]
      have habs : |-w * VS k ω| = w * VS k ω := by
        simp only [neg_mul, abs_neg, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg ih]
      rw [habs]
      have hfactor_eq :
          VS k ω + X k ω * (-w * VS k ω) - ε * (w * VS k ω) =
            (1 - w * (X k ω + ε)) * VS k ω := by
        ring
      rw [hfactor_eq]
      have hw_le : w ≤ 1 / (Xmax + ε) := hw.2.trans (wMax_le_one_div_xmax_add Xmax ε)
      have h1 : w * (X k ω + ε) ≤ w * (Xmax + ε) :=
        mul_le_mul_of_nonneg_left (by linarith [hX k]) hw.1
      have h2 : w * (Xmax + ε) ≤ 1 :=
        (le_div_iff₀ (by linarith [hXmax, hε.1])).mp hw_le
      exact mul_nonneg (by linarith) ih
  have hrec := accountValue_eq_of_rec hw.1 hVS hVL0 hVS0 hVL_rec hVS_rec
  intro k
  exact ⟨hVS k, (hrec k).1, (hrec k).2.1, (hrec k).2.2⟩

/-- Classical Simultaneous Long-Short (SLS) long feedback law
$\pi_L^{\mathrm{SLS}}(k) := \pi_0 + w (V_L(k) - V_L(0))$. -/
@[expose]
def slsLongPolicy (π0 w VL VL0 : ℝ) : ℝ :=
  π0 + w * (VL - VL0)

/-- Classical Simultaneous Long-Short (SLS) short feedback law
$\pi_S^{\mathrm{SLS}}(k) := -\pi_0 - w (V_S(k) - V_S(0))$. -/
@[expose]
def slsShortPolicy (π0 w VS VS0 : ℝ) : ℝ :=
  -π0 - w * (VS - VS0)

lemma slsLongPolicy_def (π0 w VL VL0 : ℝ) :
    slsLongPolicy π0 w VL VL0 = π0 + w * (VL - VL0) := by
  rfl

lemma slsShortPolicy_def (π0 w VS VS0 : ℝ) :
    slsShortPolicy π0 w VS VS0 = -π0 - w * (VS - VS0) := by
  rfl

/-- Equivalence between the classical SLS controller and the double linear policy when
$\alpha = 1/2$, $\pi_0 = w V_0 / 2$, and $V_L(0) = V_S(0) = V_0 / 2$. -/
lemma sls_eq_doubleLinearPolicy (V0 w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    longAccountValue V0 (1 / 2) w ε X 0 ω = V0 / 2 ∧
      shortAccountValue V0 (1 / 2) w ε X 0 ω = V0 / 2 ∧
      slsLongPolicy (w * V0 / 2) w
          (longAccountValue V0 (1 / 2) w ε X k ω)
          (longAccountValue V0 (1 / 2) w ε X 0 ω) =
        longPolicy V0 (1 / 2) w ε X k ω ∧
      slsShortPolicy (w * V0 / 2) w
          (shortAccountValue V0 (1 / 2) w ε X k ω)
          (shortAccountValue V0 (1 / 2) w ε X 0 ω) =
        shortPolicy V0 (1 / 2) w ε X k ω := by
  simp only [slsLongPolicy, slsShortPolicy, longPolicy, shortPolicy,
    longAccountValue_zero, shortAccountValue_zero]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- One-step long account update when a risk-free asset with per-period rate $r(k)$ is included:
$(1 + r(k)) V_L(k) + (X(k) - \varepsilon - r(k)) \pi_L(k)$. -/
@[expose]
def riskFreeLongAccountStep (VL Xk πLk rk ε : ℝ) : ℝ :=
  (1 + rk) * VL + (Xk - ε - rk) * πLk

lemma riskFreeLongAccountStep_def (VL Xk πLk rk ε : ℝ) :
    riskFreeLongAccountStep VL Xk πLk rk ε = (1 + rk) * VL + (Xk - ε - rk) * πLk := by
  rfl

/-- Taking the risk-free rate $r(k) = 0$ recovers the cash long-account recursion. -/
@[simp]
lemma riskFreeLongAccountStep_zero_rate (VL Xk πLk ε : ℝ) :
    riskFreeLongAccountStep VL Xk πLk 0 ε = VL + Xk * πLk - ε * πLk := by
  simp only [riskFreeLongAccountStep]
  ring

/-- Recursive long account trajectory $V_L(k)$ under the double linear long policy
$\pi_L(k) = w V_L(k)$ in the presence of a risk-free asset with per-period rate $r(k)$. -/
@[expose]
def riskFreeLongAccountValue (V0 α w ε : ℝ) (X r : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => α * V0
  | k + 1, ω =>
    let VL := riskFreeLongAccountValue V0 α w ε X r k ω
    riskFreeLongAccountStep VL (X k ω) (w * VL) (r k ω) ε

lemma riskFreeLongAccountValue_def (V0 α w ε : ℝ) (X r : ℕ → Ω → ℝ) :
    riskFreeLongAccountValue V0 α w ε X r = fun
      | 0, _ => α * V0
      | k + 1, ω =>
        let VL := riskFreeLongAccountValue V0 α w ε X r k ω
        riskFreeLongAccountStep VL (X k ω) (w * VL) (r k ω) ε := by
  funext k ω
  cases k <;> rfl

@[simp]
lemma riskFreeLongAccountValue_zero (V0 α w ε : ℝ) (X r : ℕ → Ω → ℝ) (ω : Ω) :
    riskFreeLongAccountValue V0 α w ε X r 0 ω = α * V0 := by
  rfl

lemma riskFreeLongAccountValue_succ (V0 α w ε : ℝ) (X r : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    riskFreeLongAccountValue V0 α w ε X r (k + 1) ω =
      riskFreeLongAccountStep
        (riskFreeLongAccountValue V0 α w ε X r k ω)
        (X k ω)
        (w * riskFreeLongAccountValue V0 α w ε X r k ω)
        (r k ω) ε := by
  rfl

/-- Setting the risk-free interest rate $r(k) = 0$ for all $k$ recovers the zero-interest long
account trajectory $V_L(k)$. -/
lemma riskFreeLongAccountValue_zero_rate (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    riskFreeLongAccountValue V0 α w ε X (fun _ _ ↦ 0) k ω =
      longAccountValue V0 α w ε X k ω := by
  induction k with
  | zero =>
    simp only [riskFreeLongAccountValue_zero, longAccountValue_zero]
  | succ k ih =>
    rw [riskFreeLongAccountValue_succ, riskFreeLongAccountStep_zero_rate, ih,
      longAccountValue_succ, longPolicy_def]

/-- Setting a pointwise zero risk-free interest rate $r(j, \omega) = 0$ for all $j$ recovers
the zero-interest long account trajectory $V_L(k, \omega)$. -/
lemma riskFreeLongAccountValue_zero_rate_of_eq (V0 α w ε : ℝ) {X r : ℕ → Ω → ℝ}
    {ω : Ω} (hr : ∀ j, r j ω = 0) (k : ℕ) :
    riskFreeLongAccountValue V0 α w ε X r k ω = longAccountValue V0 α w ε X k ω := by
  induction k with
  | zero =>
    simp only [riskFreeLongAccountValue_zero, longAccountValue_zero]
  | succ k ih =>
    rw [riskFreeLongAccountValue_succ, hr k, riskFreeLongAccountStep_zero_rate, ih,
      longAccountValue_succ, longPolicy_def]

end Dynamics

end Papers.arxiv_2209_12383
