module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Yen-Chi Lee, Min-Hsiu Hsieh, "On the Capacity of Zero-Drift First Arrival Position Channels in
   Diffusive Molecular Communication", arXiv:2201.11383 (v3), https://arxiv.org/abs/2201.11383,
   DOI: https://doi.org/10.1109/ICC51166.2024.10622901. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Notation
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Digamma Difference `w₂(t; a)` and the `1`-Power Dispersion Measure `P₁`

Formalization of the digamma difference function `w₂(t; a) = ψ(t) - ψ(t - a)` and the `1`-power
dispersion measure `P₁` on `ℝ^p`, together with its uniqueness root theorem, nonnegativity,
Dirac-zero characterization (Axiom P1), and absolute homogeneity (Axiom P2), from Yen-Chi Lee and
Min-Hsiu Hsieh, *On the Capacity of Zero-Drift First Arrival Position Channels in Diffusive
Molecular Communication* (`arXiv:2201.11383v3`, <https://arxiv.org/abs/2201.11383>).

## Main declarations

* `Papers.arxiv_2201_11383.w2`, `Papers.arxiv_2201_11383.w2_def`,
  `Papers.arxiv_2201_11383.w2_pos`, `Papers.arxiv_2201_11383.w2_one_half`,
  `Papers.arxiv_2201_11383.w2_dim_one`, `Papers.arxiv_2201_11383.w2_three_halves_one`,
  `Papers.arxiv_2201_11383.w2_three_halves_one_eq_two_log_exp`,
  `Papers.arxiv_2201_11383.w2_dim_two`: digamma difference `w₂(t; a) = ψ(t) - ψ(t - a)` and
  its special values `2 log 2` (`p = 1`) and `2` (`p = 2`).
* `Papers.arxiv_2201_11383.onePower`, `Papers.arxiv_2201_11383.onePower_nonneg`,
  `Papers.arxiv_2201_11383.onePower_eq_zero_iff`,
  `Papers.arxiv_2201_11383.onePower_map_eq_zero_iff_ae_eq_zero`,
  `Papers.arxiv_2201_11383.onePower_map_smul`,
  `Papers.arxiv_2201_11383.onePower_map_const_smul`,
  `Papers.arxiv_2201_11383.integral_log_one_add_norm_sq_div_onePower_sq`,
  `Papers.arxiv_2201_11383.integral_log_one_add_norm_div_onePower_sq`,
  `Papers.arxiv_2201_11383.integral_log_one_add_norm_div_onePower_sq_map`,
  `Papers.arxiv_2201_11383.onePower_eq_of_integral_log_eq`: `1`-power dispersion measure `P₁` on
  `ℝ^p`, Axioms P1–P2, defining logarithmic moment equation, and unique-root identification.

## Source correspondence

`arXiv:2201.11383v3`:

* Section III (`model-v1.tex`, Axioms P1–P2, lines 34–56): `w2`, `w2_pos`, `w2_one_half`,
  `w2_dim_one`, `w2_three_halves_one`, `w2_three_halves_one_eq_two_log_exp`, `w2_dim_two`,
  `onePower`, `onePower_nonneg`, `onePower_eq_zero_iff`, `onePower_map_eq_zero_iff_ae_eq_zero`,
  `onePower_map_smul`, `onePower_map_const_smul`,
  `integral_log_one_add_norm_sq_div_onePower_sq`, `integral_log_one_add_norm_div_onePower_sq`,
  `integral_log_one_add_norm_div_onePower_sq_map`, and `onePower_eq_of_integral_log_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_11383

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Digamma Difference `w₂(t; a)` -/

/-- The digamma difference function `w₂(t; a) = ψ(t) - ψ(t - a)`. -/
def w2 (t a : ℝ) : ℝ :=
  Real.digamma t - Real.digamma (t - a)

/-- Definitional unfolding of `w2`. -/
theorem w2_def (t a : ℝ) : w2 t a = Real.digamma t - Real.digamma (t - a) := by
  unfold w2
  rfl

/-- Positivity of `w₂(t; a)` for `0 < a < t`. -/
theorem w2_pos {t a : ℝ} (ha : 0 < a) (ht : a < t) : 0 < w2 t a := by
  rw [w2_def, sub_pos]
  exact Real.strictMonoOn_digamma_Ioi (mem_Ioi.mpr (sub_pos.mpr ht))
    (mem_Ioi.mpr (ha.trans ht)) (sub_lt_self t ha)

/-- For `p = 1`, `w₂(1; 1/2) = 2 log 2`. -/
theorem w2_one_half : w2 1 (1 / 2) = 2 * Real.log 2 := by
  rw [w2_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    Real.digamma_sub_digamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one]
  have hint_orig :=
    Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      (Real.exp (-(1 / 2) * t) - Real.exp (-1 * t)) / (1 - Real.exp (-t)) =
        Real.exp (-t / 2) / (1 + Real.exp (-t / 2)) := by
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    set x : ℝ := Real.exp (-t / 2)
    have hx_lt : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hne1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt.ne'
    have hne2 : 1 + x ≠ 0 := by positivity
    have hhalf : Real.exp (-(1 / 2) * t) = x := by
      dsimp only [x]; congr 1; ring
    have h1 : Real.exp (-1 * t) = x * x := by
      dsimp only [x]; rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-t) = x * x := by
      dsimp only [x]; rw [← Real.exp_add]; congr 1; ring
    rw [hhalf, h1, h2, show 1 - x * x = (1 - x) * (1 + x) by ring]
    field_simp [hne1, hne2]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint_deriv : IntegrableOn (fun t : ℝ ↦ Real.exp (-t / 2) / (1 + Real.exp (-t / 2)))
      (Ioi 0) :=
    hint_orig.congr_fun hcongr measurableSet_Ioi
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-s / 2)))
        (Real.exp (-t / 2) / (1 + Real.exp (-t / 2))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t := by
      convert (hasDerivAt_id' t).neg.div_const (2 : ℝ) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s / 2))
        (Real.exp (-t / 2) * (-(1 / 2))) t := by
      simpa using (h1.exp.const_add (1 : ℝ))
    have hpos : 0 < 1 + Real.exp (-t / 2) := by positivity
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp (-s / 2)))
        ((Real.exp (-t / 2) * (-(1 / 2))) / (1 + Real.exp (-t / 2))) t :=
      h2.log hpos.ne'
    convert h3.const_mul (-2 : ℝ) using 1
    ring
  have hcont_zero :
      ContinuousWithinAt (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-s / 2))) (Ici 0) 0 := by
    have hc : Continuous (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-s / 2))) := by
      refine continuous_const.mul (Continuous.log ?_ fun s ↦ by positivity)
      fun_prop
    exact hc.continuousAt.continuousWithinAt
  have htendsto_top :
      Tendsto (fun s : ℝ ↦ -2 * Real.log (1 + Real.exp (-s / 2))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun s : ℝ ↦ -s / 2) atTop atBot := by
      have hhalf : Tendsto (fun s : ℝ ↦ s * (1 / 2 : ℝ)) atTop atTop :=
        Tendsto.atTop_mul_const (by norm_num) tendsto_id
      refine (tendsto_neg_atTop_atBot.comp hhalf).congr fun s ↦ ?_
      dsimp only [Function.comp_apply]
      ring
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-s / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hlog : Tendsto (fun s : ℝ ↦ Real.log (1 + Real.exp (-s / 2))) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa using hexp.const_add (1 : ℝ))
      simpa [Function.comp_def, Real.log_one] using h
    simpa using hlog.const_mul (-2 : ℝ)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont_zero hderiv hint_deriv htendsto_top
  have hval0 : -2 * Real.log (1 + Real.exp (-(0 : ℝ) / 2)) = -2 * Real.log 2 := by norm_num
  linarith

/-- Dimension-`1` specialization of the `1`-power constant: `w₂((1 + 1)/2; 1/2) = 2 log 2`. -/
theorem w2_dim_one : w2 ((1 + ((1 : ℕ) : ℝ)) / 2) (((1 : ℕ) : ℝ) / 2) = 2 * Real.log 2 := by
  norm_num
  exact w2_one_half

/-- For `p = 2`, `w₂(3/2; 1) = 2`. -/
theorem w2_three_halves_one : w2 (3 / 2) 1 = 2 := by
  rw [w2_def, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, add_sub_cancel_right]
  have hne : ∀ m : ℕ, (1 / 2 : ℝ) ≠ -(m : ℝ) := by
    intro m
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  rw [Real.digamma_apply_add_one hne]
  ring

/-- For `p = 2`, `w₂(3/2; 1) = 2 log e`. -/
theorem w2_three_halves_one_eq_two_log_exp : w2 (3 / 2) 1 = 2 * Real.log (Real.exp 1) := by
  rw [w2_three_halves_one, Real.log_exp, mul_one]

/-- Dimension-`2` specialization of the `1`-power constant: `w₂((1 + 2)/2; 2/2) = 2`. -/
theorem w2_dim_two : w2 ((1 + ((2 : ℕ) : ℝ)) / 2) (((2 : ℕ) : ℝ) / 2) = 2 := by
  norm_num
  exact w2_three_halves_one

/-! ### Root Existence and Uniqueness for the `1`-Power Measure -/

private lemma eq_dirac_zero_of_ae_eq_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, x = 0) :
    μ = Measure.dirac 0 := by
  have hnull : μ ({(0 : E)}ᶜ) = 0 := by
    rw [ae_iff] at h
    convert h using 2
    ext x
    simp
  ext s hs
  by_cases h0 : (0 : E) ∈ s
  · rw [Measure.dirac_apply' _ hs, indicator_of_mem h0, Pi.one_apply]
    have hsub : sᶜ ⊆ ({(0 : E)}ᶜ) := fun x hx hmem ↦ hx (mem_singleton_iff.mp hmem ▸ h0)
    have hsc : μ sᶜ = 0 :=
      le_antisymm ((measure_mono hsub).trans hnull.le) (zero_le (a := μ sᶜ))
    have huniv : μ s + μ sᶜ = 1 := by
      rw [measure_add_measure_compl hs, measure_univ]
    rw [hsc, add_zero] at huniv
    exact huniv
  · rw [Measure.dirac_apply' _ hs, indicator_of_notMem h0]
    have hsub : s ⊆ ({(0 : E)}ᶜ) := fun x hx hmem ↦ h0 (mem_singleton_iff.mp hmem ▸ hx)
    exact le_antisymm ((measure_mono hsub).trans hnull.le) (zero_le (a := μ s))

private lemma one_add_nat_mul_le_pow {u : ℝ} (hu : 0 ≤ u) :
    ∀ n : ℕ, 1 + (n : ℝ) * u ≤ (1 + u) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_add_nat_mul_le_pow hu n
    have h1 : 0 ≤ (1 + u) ^ n := by positivity
    have h2 : 0 ≤ (n : ℝ) * u ^ 2 := by positivity
    calc
      1 + ((n + 1 : ℕ) : ℝ) * u ≤ (1 + (n : ℝ) * u) * (1 + u) := by
        push_cast
        nlinarith
      _ ≤ (1 + u) ^ n * (1 + u) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + u) ^ (n + 1) := (pow_succ _ _).symm

private lemma log_one_add_div_sq_le_nat_mul {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    Real.log (1 + u / r ^ 2) ≤ (Nat.ceil (1 / r ^ 2) : ℝ) * Real.log (1 + u) := by
  let n : ℕ := Nat.ceil (1 / r ^ 2)
  have hceil : 1 / r ^ 2 ≤ (n : ℝ) := Nat.le_ceil (1 / r ^ 2)
  have hdiv : u / r ^ 2 ≤ (n : ℝ) * u := by
    rw [div_eq_mul_inv, mul_comm (n : ℝ) u]
    exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hceil) hu
  have hpos : 0 < 1 + u / r ^ 2 := by positivity
  calc
    Real.log (1 + u / r ^ 2) ≤ Real.log (1 + (n : ℝ) * u) :=
      Real.log_le_log hpos (by linarith)
    _ ≤ Real.log ((1 + u) ^ n) :=
      Real.log_le_log (by positivity) (one_add_nat_mul_le_pow hu n)
    _ = (n : ℝ) * Real.log (1 + u) := Real.log_pow (1 + u) n

private lemma integrable_log_one_add_norm_sq_div {p : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))}
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2 / r ^ 2)) μ := by
  refine (hint.const_mul (Nat.ceil (1 / r ^ 2) : ℝ)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnonneg : 0 ≤ Real.log (1 + ‖x‖ ^ 2 / r ^ 2) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rw [Real.norm_of_nonneg hnonneg]
  exact log_one_add_div_sq_le_nat_mul (sq_nonneg _) hr

private lemma pos_dim_of_ne_dirac_zero {p : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin p))}
    [IsProbabilityMeasure μ] (h0 : μ ≠ Measure.dirac 0) : 0 < p := by
  by_contra hp0
  push Not at hp0
  have hp_eq : p = 0 := Nat.le_zero.mp hp0
  subst hp_eq
  exact h0 (eq_dirac_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x ↦ Subsingleton.elim x 0))

private lemma exists_pos_measure_norm_ge {p : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin p))}
    [IsProbabilityMeasure μ] (h0 : μ ≠ Measure.dirac 0) :
    ∃ δ > 0, 0 < μ.real {x : EuclideanSpace ℝ (Fin p) | δ ≤ ‖x‖} := by
  by_contra h
  push Not at h
  have hnull_n : ∀ n : ℕ, μ {x : EuclideanSpace ℝ (Fin p) | 1 / ((n : ℝ) + 1) ≤ ‖x‖} = 0 := by
    intro n
    have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hle := h (1 / ((n : ℝ) + 1)) hδ
    have hge : 0 ≤ μ.real {x : EuclideanSpace ℝ (Fin p) | 1 / ((n : ℝ) + 1) ≤ ‖x‖} :=
      measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (le_antisymm hle hge)
  have hunion : {x : EuclideanSpace ℝ (Fin p) | x ≠ 0} =
      ⋃ n : ℕ, {x : EuclideanSpace ℝ (Fin p) | 1 / ((n : ℝ) + 1) ≤ ‖x‖} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact norm_pos_iff.mp (hpos.trans_le hn)
  have hnull : μ {x : EuclideanSpace ℝ (Fin p) | x ≠ 0} = 0 := by
    rw [hunion]
    exact measure_iUnion_null hnull_n
  have hae : ∀ᵐ x ∂μ, x = 0 := by
    rw [ae_iff]
    exact hnull
  exact h0 (eq_dirac_zero_of_ae_eq_zero hae)

private lemma continuousOn_integral_log_one_add_norm_sq_div {p : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))}
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ) :
    ContinuousOn (fun r : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin p), Real.log (1 + ‖x‖ ^ 2 / r ^ 2) ∂μ)
      (Ioi 0) := by
  intro r₀ hr₀
  have hr₀_pos : 0 < r₀ := mem_Ioi.mp hr₀
  have ha_pos : 0 < r₀ / 2 := half_pos hr₀_pos
  have hmem : Ioi (r₀ / 2) ∈ 𝓝 r₀ := Ioi_mem_nhds (half_lt_self hr₀_pos)
  let N : ℕ := Nat.ceil (1 / (r₀ / 2) ^ 2)
  have hF_meas : ∀ᶠ r in 𝓝 r₀,
      AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2 / r ^ 2)) μ :=
    Filter.Eventually.of_forall fun r ↦ Measurable.aestronglyMeasurable (by fun_prop)
  have h_bound : ∀ᶠ r in 𝓝 r₀, ∀ᵐ x ∂μ,
      ‖Real.log (1 + ‖x‖ ^ 2 / r ^ 2)‖ ≤ (N : ℝ) * Real.log (1 + ‖x‖ ^ 2) := by
    filter_upwards [hmem] with r hr
    have hr_pos : 0 < r := ha_pos.trans (mem_Ioi.mp hr)
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]
    have hle1 : 1 + ‖x‖ ^ 2 / r ^ 2 ≤ 1 + ‖x‖ ^ 2 / (r₀ / 2) ^ 2 := by
      have hsq : (r₀ / 2) ^ 2 ≤ r ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos ha_pos, abs_of_pos hr_pos]; exact (mem_Ioi.mp hr).le)
      exact add_le_add_right
        (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha_pos) hsq) 1
    exact (Real.log_le_log (by positivity) hle1).trans
      (log_one_add_div_sq_le_nat_mul (sq_nonneg _) ha_pos)
  have h_lim : ∀ᵐ x ∂μ,
      Tendsto (fun r : ℝ ↦ Real.log (1 + ‖x‖ ^ 2 / r ^ 2)) (𝓝 r₀)
        (𝓝 (Real.log (1 + ‖x‖ ^ 2 / r₀ ^ 2))) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hc : ContinuousAt (fun r : ℝ ↦ Real.log (1 + ‖x‖ ^ 2 / r ^ 2)) r₀ := by
      refine Real.continuousAt_log (by positivity) |>.comp ?_
      exact continuousAt_const.add
        (continuousAt_const.div (continuousAt_id.pow 2) (sq_pos_of_pos hr₀_pos).ne')
    exact hc.tendsto
  have h_cont : ContinuousAt
      (fun r : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin p), Real.log (1 + ‖x‖ ^ 2 / r ^ 2) ∂μ) r₀ :=
    tendsto_integral_filter_of_dominated_convergence
      (fun x : EuclideanSpace ℝ (Fin p) ↦ (N : ℝ) * Real.log (1 + ‖x‖ ^ 2))
      hF_meas h_bound (hint.const_mul (N : ℝ)) h_lim
  exact h_cont.continuousWithinAt

private lemma tendsto_integral_log_one_add_norm_sq_div_atTop {p : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))}
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ) :
    Tendsto (fun r : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin p), Real.log (1 + ‖x‖ ^ 2 / r ^ 2) ∂μ)
      atTop (𝓝 0) := by
  have hF_meas : ∀ᶠ r : ℝ in atTop,
      AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2 / r ^ 2)) μ :=
    Filter.Eventually.of_forall fun r ↦ Measurable.aestronglyMeasurable (by fun_prop)
  have h_bound : ∀ᶠ r : ℝ in atTop, ∀ᵐ x ∂μ,
      ‖Real.log (1 + ‖x‖ ^ 2 / r ^ 2)‖ ≤ Real.log (1 + ‖x‖ ^ 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]
    have hsq : 1 ≤ r ^ 2 := by nlinarith
    have hdiv : ‖x‖ ^ 2 / r ^ 2 ≤ ‖x‖ ^ 2 := div_le_self (sq_nonneg _) hsq
    exact Real.log_le_log (by positivity) (by linarith)
  have h_lim : ∀ᵐ x ∂μ,
      Tendsto (fun r : ℝ ↦ Real.log (1 + ‖x‖ ^ 2 / r ^ 2)) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hpow : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
      Tendsto.atTop_mul_atTop₀ tendsto_id tendsto_id |>.congr fun r ↦ (sq r).symm
    have hdiv : Tendsto (fun r : ℝ ↦ ‖x‖ ^ 2 / r ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow
    have hlog : Tendsto (fun r : ℝ ↦ Real.log (1 + ‖x‖ ^ 2 / r ^ 2)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa using hdiv.const_add (1 : ℝ))
      simpa [Function.comp_def, Real.log_one] using h
    exact hlog
  simpa using tendsto_integral_filter_of_dominated_convergence
    (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2))
    hF_meas h_bound hint h_lim

private lemma strictAntiOn_integral_log_one_add_norm_sq_div {p : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μ]
    (h0 : μ ≠ Measure.dirac 0)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ) :
    StrictAntiOn (fun r : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin p), Real.log (1 + ‖x‖ ^ 2 / r ^ 2) ∂μ)
      (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁_pos : 0 < r₁ := mem_Ioi.mp hr₁
  have hr₂_pos : 0 < r₂ := mem_Ioi.mp hr₂
  have hsq_lt : r₁ ^ 2 < r₂ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos hr₁_pos, abs_of_pos hr₂_pos]; exact hlt)
  have hle_pt : ∀ x : EuclideanSpace ℝ (Fin p),
      Real.log (1 + ‖x‖ ^ 2 / r₂ ^ 2) ≤ Real.log (1 + ‖x‖ ^ 2 / r₁ ^ 2) := by
    intro x
    exact Real.log_le_log (by positivity)
      (add_le_add_right
        (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hr₁_pos) hsq_lt.le) 1)
  have hint₁ := integrable_log_one_add_norm_sq_div hint hr₁_pos
  have hint₂ := integrable_log_one_add_norm_sq_div hint hr₂_pos
  have hle_int := integral_mono hint₂ hint₁ hle_pt
  refine lt_of_le_of_ne hle_int fun heq ↦ ?_
  dsimp only at heq
  have hsub_zero : ∫ x : EuclideanSpace ℝ (Fin p),
      (Real.log (1 + ‖x‖ ^ 2 / r₁ ^ 2) - Real.log (1 + ‖x‖ ^ 2 / r₂ ^ 2)) ∂μ = 0 := by
    rw [integral_sub hint₁ hint₂, heq, sub_self]
  have hae_sub : (fun x : EuclideanSpace ℝ (Fin p) ↦
      Real.log (1 + ‖x‖ ^ 2 / r₁ ^ 2) - Real.log (1 + ‖x‖ ^ 2 / r₂ ^ 2)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hle_pt x)) (hint₁.sub hint₂)).mp
      hsub_zero
  have hae_zero : ∀ᵐ x ∂μ, x = 0 := by
    filter_upwards [hae_sub] with x hx
    by_contra hx0
    have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have hdiv_lt : ‖x‖ ^ 2 / r₂ ^ 2 < ‖x‖ ^ 2 / r₁ ^ 2 :=
      div_lt_div_of_pos_left hnorm_pos (sq_pos_of_pos hr₁_pos) hsq_lt
    have hlog_lt : Real.log (1 + ‖x‖ ^ 2 / r₂ ^ 2) < Real.log (1 + ‖x‖ ^ 2 / r₁ ^ 2) :=
      Real.log_lt_log (by positivity) (by linarith)
    simp only [Pi.zero_apply] at hx
    linarith
  exact h0 (eq_dirac_zero_of_ae_eq_zero hae_zero)

private lemma exists_unique_onePower_root {p : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin p))}
    [IsProbabilityMeasure μ] (h0 : μ ≠ Measure.dirac 0)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ) :
    ∃! r : ℝ, 0 < r ∧
      ∫ x : EuclideanSpace ℝ (Fin p), Real.log (1 + ‖x‖ ^ 2 / r ^ 2) ∂μ =
        w2 ((1 + (p : ℝ)) / 2) ((p : ℝ) / 2) := by
  let C : ℝ := w2 ((1 + (p : ℝ)) / 2) ((p : ℝ) / 2)
  have hp_pos : 0 < p := pos_dim_of_ne_dirac_zero h0
  have hC_pos : 0 < C := w2_pos (by positivity) (by
    have : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp_pos
    linarith)
  let g : ℝ → ℝ := fun r ↦ ∫ x : EuclideanSpace ℝ (Fin p), Real.log (1 + ‖x‖ ^ 2 / r ^ 2) ∂μ
  have hg_cont : ContinuousOn g (Ioi 0) := continuousOn_integral_log_one_add_norm_sq_div hint
  have hg_anti : StrictAntiOn g (Ioi 0) := strictAntiOn_integral_log_one_add_norm_sq_div h0 hint
  obtain ⟨R, hR1, hR_lt⟩ : ∃ R ≥ (1 : ℝ), g R < C := by
    have hlim := tendsto_integral_log_one_add_norm_sq_div_atTop hint
    obtain ⟨R, hR⟩ := (eventually_atTop.mp (hlim.eventually (gt_mem_nhds hC_pos)))
    exact ⟨max R 1, le_max_right R 1, hR (max R 1) (le_max_left R 1)⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  obtain ⟨δ, hδ_pos, hm_pos⟩ := exists_pos_measure_norm_ge h0
  let S : Set (EuclideanSpace ℝ (Fin p)) := {x | δ ≤ ‖x‖}
  have hS_meas : MeasurableSet S := isClosed_le continuous_const continuous_norm |>.measurableSet
  let m : ℝ := μ.real S
  let r₀ : ℝ := δ / Real.exp (C / (2 * m))
  have hr₀_pos : 0 < r₀ := div_pos hδ_pos (Real.exp_pos _)
  have hr₀_gt : C < g r₀ := by
    have hint_r₀ := integrable_log_one_add_norm_sq_div hint hr₀_pos
    have hconst_int : Integrable (S.indicator fun _ : EuclideanSpace ℝ (Fin p) ↦
        Real.log (1 + δ ^ 2 / r₀ ^ 2)) μ :=
      (integrable_const _).indicator hS_meas
    have hle_ind : ∀ x : EuclideanSpace ℝ (Fin p),
        S.indicator (fun _ ↦ Real.log (1 + δ ^ 2 / r₀ ^ 2)) x ≤
          Real.log (1 + ‖x‖ ^ 2 / r₀ ^ 2) := by
      intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        have hδ_le : δ ≤ ‖x‖ := hx
        have hsq : δ ^ 2 ≤ ‖x‖ ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hδ_pos, abs_of_nonneg (norm_nonneg x)]; exact hδ_le)
        exact Real.log_le_log (by positivity)
          (add_le_add_right (div_le_div_of_nonneg_right hsq (sq_nonneg r₀)) 1)
      · rw [indicator_of_notMem hx]
        exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hint_le : m * Real.log (1 + δ ^ 2 / r₀ ^ 2) ≤ g r₀ := by
      have h1 := integral_mono hconst_int hint_r₀ hle_ind
      rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul] at h1
      exact h1
    have hdiv_eq : δ ^ 2 / r₀ ^ 2 = Real.exp (C / m) := by
      dsimp only [r₀]
      rw [div_pow, div_div_eq_mul_div, mul_div_cancel_left₀ _ (sq_pos_of_pos hδ_pos).ne',
        ← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp [hm_pos.ne']
    have hlog_gt : C / m < Real.log (1 + δ ^ 2 / r₀ ^ 2) := by
      rw [hdiv_eq]
      calc
        C / m = Real.log (Real.exp (C / m)) := (Real.log_exp (C / m)).symm
        _ < Real.log (1 + Real.exp (C / m)) :=
          Real.log_lt_log (Real.exp_pos _) (lt_one_add _)
    have hm_gt : C < m * Real.log (1 + δ ^ 2 / r₀ ^ 2) := by
      have := mul_lt_mul_of_pos_left hlog_gt hm_pos
      rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
    exact hm_gt.trans_le hint_le
  have hr₀_lt_R : r₀ < R := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have := hg_anti (mem_Ioi.mpr hR_pos) (mem_Ioi.mpr hr₀_pos) hlt
      linarith
  have hsub : Icc r₀ R ⊆ Ioi 0 := fun r hr ↦ hr₀_pos.trans_le hr.1
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hr₀_lt_R.le (hg_cont.mono hsub)
    ⟨hR_lt.le, hr₀_gt.le⟩
  refine ⟨r, ⟨hr₀_pos.trans_le hr_mem.1, hr_eq⟩, fun r' ⟨hr'_pos, hr'_eq⟩ ↦ ?_⟩
  exact hg_anti.injOn (mem_Ioi.mpr hr'_pos) (mem_Ioi.mpr (hr₀_pos.trans_le hr_mem.1))
    (hr'_eq.trans hr_eq.symm)

/-! ### Definition and Axioms of the `1`-Power Measure `P₁` -/

/-- The `1`-power dispersion measure `P₁(μ)` of a probability distribution `μ` on `ℝ^p`, equal to
`0` if `μ` is not a probability measure, equals `Measure.dirac 0`, or fails log-moment
integrability, and otherwise the unique `r > 0` satisfying
`∫ x, Real.log (1 + ‖x‖ ^ 2 / r ^ 2) ∂μ = w₂((1 + p) / 2; p / 2)`. -/
def onePower {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) : ℝ := by
  classical
  exact if h : IsProbabilityMeasure μ ∧ μ ≠ Measure.dirac 0 ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ then
    have := h.1
    Classical.choose (exists_unique_onePower_root h.2.1 h.2.2)
  else 0

private lemma onePower_of_valid {p : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin p))}
    [IsProbabilityMeasure μ] (h0 : μ ≠ Measure.dirac 0)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ) :
    onePower μ = Classical.choose (exists_unique_onePower_root h0 hint) := by
  classical
  have hp : IsProbabilityMeasure μ := inferInstance
  have hvalid : IsProbabilityMeasure μ ∧ μ ≠ Measure.dirac 0 ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ :=
    ⟨hp, h0, hint⟩
  simp only [onePower, dite_eq_left hvalid]

private lemma onePower_of_not_valid {p : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin p))}
    (h : ¬ (IsProbabilityMeasure μ ∧ μ ≠ Measure.dirac 0 ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ)) :
    onePower μ = 0 := by
  classical
  simp only [onePower, dite_eq_right h]

/-- Nonnegativity of the `1`-power measure `P₁(μ) ≥ 0` (Axiom P1, first part). -/
theorem onePower_nonneg {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) : 0 ≤ onePower μ := by
  by_cases h : IsProbabilityMeasure μ ∧ μ ≠ Measure.dirac 0 ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ
  · have := h.1
    rw [onePower_of_valid h.2.1 h.2.2]
    exact (Classical.choose_spec (exists_unique_onePower_root h.2.1 h.2.2)).1.1.le
  · rw [onePower_of_not_valid h]

/-- Scalar-quotient form of the defining logarithmic moment identity for `onePower`:
when `μ` is a non-Dirac probability measure with finite logarithmic moment, `0 < onePower μ` and
`∫ x, Real.log (1 + ‖x‖ ^ 2 / onePower μ ^ 2) ∂μ = w₂((1 + p) / 2; p / 2)`. -/
theorem integral_log_one_add_norm_sq_div_onePower_sq {p : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μ]
    (h0 : μ ≠ Measure.dirac 0)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ) :
    0 < onePower μ ∧
      ∫ x : EuclideanSpace ℝ (Fin p), Real.log (1 + ‖x‖ ^ 2 / onePower μ ^ 2) ∂μ =
        w2 ((1 + (p : ℝ)) / 2) ((p : ℝ) / 2) := by
  have hval := onePower_of_valid h0 hint
  have hspec := (Classical.choose_spec (exists_unique_onePower_root h0 hint)).1
  rw [← hval] at hspec
  exact hspec

/-- Defining logarithmic moment identity for `onePower`: when `μ` is a non-Dirac
probability measure with finite logarithmic moment, `0 < onePower μ` and
`∫ x, Real.log (1 + ‖(onePower μ)⁻¹ • x‖ ^ 2) ∂μ = w₂((1 + p) / 2; p / 2)`. -/
theorem integral_log_one_add_norm_div_onePower_sq {p : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μ]
    (h0 : μ ≠ Measure.dirac 0)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ) :
    0 < onePower μ ∧
      ∫ x : EuclideanSpace ℝ (Fin p), Real.log (1 + ‖(onePower μ)⁻¹ • x‖ ^ 2) ∂μ =
        w2 ((1 + (p : ℝ)) / 2) ((p : ℝ) / 2) := by
  obtain ⟨hpos, heq⟩ := integral_log_one_add_norm_sq_div_onePower_sq h0 hint
  refine ⟨hpos, ?_⟩
  rw [← heq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, mul_pow, inv_pow,
    div_eq_mul_inv, mul_comm]

/-- Random-variable form of the defining logarithmic moment identity for `onePower`:
for an `AEMeasurable` random vector `X` with `P.map X ≠ Measure.dirac 0` and finite logarithmic
moment, `0 < onePower (P.map X)` and
`∫ ω, Real.log (1 + ‖(onePower (P.map X))⁻¹ • X ω‖ ^ 2) ∂P = w₂((1 + p) / 2; p / 2)`. -/
theorem integral_log_one_add_norm_div_onePower_sq_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} {X : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : AEMeasurable X P) (h0 : P.map X ≠ Measure.dirac 0)
    (hint : Integrable (fun ω : Ω ↦ Real.log (1 + ‖X ω‖ ^ 2)) P) :
    0 < onePower (P.map X) ∧
      ∫ ω : Ω, Real.log (1 + ‖(onePower (P.map X))⁻¹ • X ω‖ ^ 2) ∂P =
        w2 ((1 + (p : ℝ)) / 2) ((p : ℝ) / 2) := by
  have hint_map : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2))
      (P.map X) := by
    rw [integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) hX]
    exact hint
  obtain ⟨hpos, heq⟩ := integral_log_one_add_norm_div_onePower_sq h0 hint_map
  refine ⟨hpos, ?_⟩
  rw [← heq, integral_map hX (Measurable.aestronglyMeasurable (by fun_prop))]

/-- Unique-root identification for `onePower`: on `ℝ^p` (`0 < p`), any probability measure `μ`
with `𝔼[log (1 + ‖k⁻¹ • X‖²)] = w₂((1 + p)/2; p/2)` for some `k > 0` is necessarily non-Dirac and
satisfies `onePower μ = k`. -/
theorem onePower_eq_of_integral_log_eq {p : ℕ} (hp : 0 < p)
    {μ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k)
    (h_mom : ∫ x : EuclideanSpace ℝ (Fin p), Real.log (1 + ‖k⁻¹ • x‖ ^ 2) ∂μ =
      w2 ((1 + (p : ℝ)) / 2) ((p : ℝ) / 2)) :
    onePower μ = k := by
  have hw_pos : 0 < w2 ((1 + (p : ℝ)) / 2) ((p : ℝ) / 2) := by
    refine w2_pos (by positivity) ?_
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
    linarith
  have h0 : μ ≠ Measure.dirac 0 := by
    intro hdirac
    rw [hdirac, integral_dirac] at h_mom
    simp only [smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.log_one] at h_mom
    linarith
  have hint_k : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖k⁻¹ • x‖ ^ 2)) μ :=
    Integrable.of_integral_ne_zero (by rw [h_mom]; exact hw_pos.ne')
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ := by
    let m : ℕ := Nat.ceil (k ^ 2) + 1
    have hm : k ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    refine ((integrable_const (0 : ℝ)).add (hint_k.const_mul (m : ℝ))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x ↦ ?_)
    have hnonneg : 0 ≤ Real.log (1 + ‖x‖ ^ 2) :=
      Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg hnonneg, zero_add]
    have hsq : ‖x‖ ^ 2 = k ^ 2 * ‖k⁻¹ • x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk, mul_pow, inv_pow]
      field_simp [hk.ne']
    have h1 : 1 + ‖x‖ ^ 2 ≤ 1 + (m : ℝ) * ‖k⁻¹ • x‖ ^ 2 := by
      have hmul : k ^ 2 * ‖k⁻¹ • x‖ ^ 2 ≤ (m : ℝ) * ‖k⁻¹ • x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      linarith
    calc
      Real.log (1 + ‖x‖ ^ 2) ≤ Real.log (1 + (m : ℝ) * ‖k⁻¹ • x‖ ^ 2) :=
        Real.log_le_log (by positivity) h1
      _ ≤ Real.log ((1 + ‖k⁻¹ • x‖ ^ 2) ^ m) :=
        Real.log_le_log (by positivity) (one_add_nat_mul_le_pow (sq_nonneg _) m)
      _ = (m : ℝ) * Real.log (1 + ‖k⁻¹ • x‖ ^ 2) := Real.log_pow _ m
  have hdiv_mom : ∫ x : EuclideanSpace ℝ (Fin p), Real.log (1 + ‖x‖ ^ 2 / k ^ 2) ∂μ =
      w2 ((1 + (p : ℝ)) / 2) ((p : ℝ) / 2) := by
    rw [← h_mom]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    congr 2
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk, mul_pow, inv_pow,
      div_eq_mul_inv, mul_comm]
  rw [onePower_of_valid h0 hint1]
  exact ((Classical.choose_spec (exists_unique_onePower_root h0 hint1)).2 k ⟨hk, hdiv_mom⟩).symm

/-- Characterization of zero `1`-power for probability measures with finite logarithmic moment
(Axiom P1): `P₁(μ) = 0 ↔ μ = Measure.dirac 0`. -/
theorem onePower_eq_zero_iff {p : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin p))}
    [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ) :
    onePower μ = 0 ↔ μ = Measure.dirac 0 := by
  constructor
  · intro hzero
    by_contra h0
    have hpos := (integral_log_one_add_norm_div_onePower_sq h0 hint).1
    linarith
  · intro hdirac
    exact onePower_of_not_valid fun h ↦ h.2.1 hdirac

/-- Random-variable characterization of zero `1`-power (Axiom P1): for an `AEMeasurable` random
vector `X` with finite logarithmic moment `𝔼[log(1 + ‖X‖²)] < ∞`, `P₁(P.map X) = 0` if and only
if `X = 0` almost surely. -/
theorem onePower_map_eq_zero_iff_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {X : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : AEMeasurable X P)
    (hint : Integrable (fun ω : Ω ↦ Real.log (1 + ‖X ω‖ ^ 2)) P) :
    onePower (P.map X) = 0 ↔ X =ᵐ[P] 0 := by
  have hint_map : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2))
      (P.map X) := by
    rw [integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) hX]
    exact hint
  rw [onePower_eq_zero_iff hint_map]
  constructor
  · intro hmap
    have hmap' : P.map (hX.mk X) = Measure.dirac 0 := by
      rw [← Measure.map_congr hX.ae_eq_mk]
      exact hmap
    have hmeas : Measurable (hX.mk X) := hX.measurable_mk
    have hnull : P {ω : Ω | hX.mk X ω ≠ 0} = 0 := by
      have heq : {ω : Ω | hX.mk X ω ≠ 0} = (hX.mk X) ⁻¹' ({(0 : EuclideanSpace ℝ (Fin p))}ᶜ) := rfl
      rw [heq, ← Measure.map_apply hmeas (measurableSet_singleton _).compl, hmap',
        Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
    have hae_mk : hX.mk X =ᵐ[P] 0 := by
      change ∀ᵐ ω ∂P, hX.mk X ω = 0
      rw [ae_iff]
      exact hnull
    exact hX.ae_eq_mk.trans hae_mk
  · intro hae
    rw [Measure.map_congr hae, show (0 : Ω → EuclideanSpace ℝ (Fin p)) = fun _ ↦ 0 from rfl,
      Measure.map_const, measure_univ, one_smul]

/-- Absolute homogeneity of the `1`-power measure under scalar multiplication (Axiom P2):
`P₁(μ.map (k • ·)) = |k| * P₁(μ)` for any `k : ℝ`. -/
theorem onePower_map_smul {p : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin p))}
    [IsProbabilityMeasure μ] (k : ℝ) :
    onePower (μ.map (fun x : EuclideanSpace ℝ (Fin p) ↦ k • x)) = |k| * onePower μ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [zero_smul, abs_zero, zero_mul, Measure.map_const, measure_univ, one_smul]
    exact onePower_of_not_valid fun h ↦ h.2.1 rfl
  · let T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun x ↦ k • x
    let Tinv : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun x ↦ k⁻¹ • x
    have hT_meas : Measurable T := (continuous_const_smul k).measurable
    have hTinv_meas : Measurable Tinv := (continuous_const_smul k⁻¹).measurable
    have hdir_iff : μ.map T = Measure.dirac 0 ↔ μ = Measure.dirac 0 := by
      constructor
      · intro hmap
        have hcomp : μ.map (Tinv ∘ T) = μ := by
          have hid : Tinv ∘ T = id := by
            ext x
            simp [T, Tinv, smul_smul, inv_mul_cancel₀ hk]
          rw [hid, Measure.map_id]
        rw [← hcomp, ← Measure.map_map hTinv_meas hT_meas, hmap, Measure.map_dirac 0]
        simp [Tinv]
      · intro hdir
        rw [hdir, Measure.map_dirac 0]
        simp [T]
    have hint_iff : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖y‖ ^ 2))
        (μ.map T) ↔ Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ := by
      constructor
      · intro hint_k
        have h := integrable_log_one_add_norm_sq_div hint_k (abs_pos.mpr hk)
        rw [integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
          hT_meas.aemeasurable] at h
        refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only [Function.comp_apply, T]
        congr 2
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          mul_div_cancel_left₀ _ (pow_ne_zero 2 hk)]
      · intro hint_0
        rw [integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
          hT_meas.aemeasurable]
        have h := integrable_log_one_add_norm_sq_div hint_0 (inv_pos.mpr (abs_pos.mpr hk))
        refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only [Function.comp_apply, T]
        congr 2
        rw [norm_smul, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, div_inv_eq_mul, mul_comm]
    by_cases h0 : μ = Measure.dirac 0
    · have h0_k : μ.map T = Measure.dirac 0 := hdir_iff.mpr h0
      rw [onePower_of_not_valid (fun h ↦ h.2.1 h0_k),
        onePower_of_not_valid (fun h ↦ h.2.1 h0), mul_zero]
    · by_cases hint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖x‖ ^ 2)) μ
      · have h0_k : μ.map T ≠ Measure.dirac 0 := fun h ↦ h0 (hdir_iff.mp h)
        have hint_k : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖y‖ ^ 2))
            (μ.map T) := hint_iff.mpr hint
        have hr_spec := (Classical.choose_spec (exists_unique_onePower_root h0 hint)).1
        let r : ℝ := onePower μ
        have hr_eq : r = Classical.choose (exists_unique_onePower_root h0 hint) :=
          onePower_of_valid h0 hint
        have hr_pos : 0 < r := hr_eq ▸ hr_spec.1
        have hr_int : ∫ x : EuclideanSpace ℝ (Fin p), Real.log (1 + ‖x‖ ^ 2 / r ^ 2) ∂μ =
            w2 ((1 + (p : ℝ)) / 2) ((p : ℝ) / 2) := hr_eq ▸ hr_spec.2
        have hkr_pos : 0 < |k| * r := mul_pos (abs_pos.mpr hk) hr_pos
        have hkr_int : ∫ y : EuclideanSpace ℝ (Fin p),
            Real.log (1 + ‖y‖ ^ 2 / (|k| * r) ^ 2) ∂(μ.map T) =
            w2 ((1 + (p : ℝ)) / 2) ((p : ℝ) / 2) := by
          rw [integral_map hT_meas.aemeasurable
            (Measurable.aestronglyMeasurable (by fun_prop)), ← hr_int]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only [T]
          congr 2
          rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_pow,
            mul_div_mul_left _ _ (sq_pos_of_pos (abs_pos.mpr hk)).ne']
        have huniq := (Classical.choose_spec (exists_unique_onePower_root h0_k hint_k)).2
          (|k| * r) ⟨hkr_pos, hkr_int⟩
        rw [onePower_of_valid h0_k hint_k, huniq]
      · have hint_k : ¬ Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ Real.log (1 + ‖y‖ ^ 2))
            (μ.map T) := fun h ↦ hint (hint_iff.mp h)
        rw [onePower_of_not_valid (fun h ↦ hint_k h.2.2),
          onePower_of_not_valid (fun h ↦ hint h.2.2), mul_zero]

/-- Random-variable scaling homogeneity of the `1`-power measure (Axiom P2):
`P₁(P.map (fun ω ↦ k • X ω)) = |k| * P₁(P.map X)`. -/
theorem onePower_map_const_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {X : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : AEMeasurable X P) (k : ℝ) :
    onePower (P.map (fun ω : Ω ↦ k • X ω)) = |k| * onePower (P.map X) := by
  have hmap : P.map (fun ω : Ω ↦ k • X ω) =
      (P.map X).map (fun x : EuclideanSpace ℝ (Fin p) ↦ k • x) :=
    (AEMeasurable.map_map_of_aemeasurable
      (continuous_const_smul k).measurable.aemeasurable hX).symm
  rw [hmap, onePower_map_smul k]

end Papers.arxiv_2201_11383
