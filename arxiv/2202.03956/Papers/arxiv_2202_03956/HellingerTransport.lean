module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Michael Gastpar,
   "From Generalisation Error to Transportation-cost Inequalities and Back", arXiv:2202.03956
   (v1), https://arxiv.org/abs/2202.03956. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
public import PaperLib.InformationTheory.Renyi.Hellinger
public import Papers.arxiv_2202_03956.Transport
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.MeanInequalities
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Hellinger and Chi-Square Transportation-Cost Inequalities

This module formalizes the Hellinger and $\chi^2$ transportation-cost inequalities of Amedeo
Roberto Esposito and Michael Gastpar, *From Generalisation Error to Transportation-cost
Inequalities and Back* (`arXiv:2202.03956v1`, Section V, Theorem 3):

* **Scaled Hellinger integral and $f$-divergence identification**:
  `Papers.arxiv_2202_03956.scaledHellingerIntegral` and
  `Papers.arxiv_2202_03956.scaledHellingerIntegral_eq_fDiv` relate
  $H_\alpha(\nu \Vert \mu) / \alpha$ to Csiszár $f$-divergences.
* **Section V, Theorem 3 (`β > 1` Hellinger transportation-cost equivalence)**:
  `Papers.arxiv_2202_03956.wassersteinEDist_one_le_of_forall_lipschitzWith_integral_rpow`,
  `Papers.arxiv_2202_03956.wassersteinDist_one_le_of_forall_lipschitzWith_integral_rpow`,
  `Papers.arxiv_2202_03956.integral_rpow_le_two_mul_of_forall_wassersteinEDist_le`, and
  `Papers.arxiv_2202_03956.exists_lipschitzWith_integral_rpow_iff_exists_wassersteinEDist_le`
  establish the forward bound (constant `c`), sharp converse bound (constant `2 ^ (1 / β) * c`),
  and full existential equivalence for all `β > 1`.
* **Section V, Theorem 3 (`β = 2` $\chi^2$ specialization & Rademacher witness)**:
  `wassersteinEDist_one_le_sqrt_chiSqDiv`, `wassersteinEDist_one_le_sqrt_two_mul_chiSqDiv`,
  `wassersteinDist_one_le_sqrt_two_mul_chiSqDiv`,
  `exists_lipschitzWith_integral_sq_iff_exists_wassersteinEDist_le_chiSqDiv`, and
  `exists_rademacherMeasure_chiSqDiv_sharp_witness` specialize to `β = 2` (`χ²`-divergence) and
  calibrate sharpness on `rademacherMeasure`.

## Main declarations

* `scaledHellingerIntegral`, `scaledHellingerIntegral_def`, `scaledHellingerIntegral_eq_fDiv`:
  scaled Hellinger integral and $f$-divergence representation.
* `wassersteinEDist_one_le_of_forall_lipschitzWith_integral_rpow`,
  `wassersteinDist_one_le_of_forall_lipschitzWith_integral_rpow`,
  `integral_rpow_le_two_mul_of_forall_wassersteinEDist_le`,
  `exists_lipschitzWith_integral_rpow_iff_exists_wassersteinEDist_le`: general `β > 1` Hellinger
  transportation-cost equivalence.
* `wassersteinEDist_one_le_sqrt_chiSqDiv`, `wassersteinEDist_one_le_sqrt_two_mul_chiSqDiv`,
  `wassersteinDist_one_le_sqrt_two_mul_chiSqDiv`,
  `exists_lipschitzWith_integral_sq_iff_exists_wassersteinEDist_le_chiSqDiv`,
  `exists_rademacherMeasure_chiSqDiv_sharp_witness`: `β = 2` (`χ²`) transportation-cost bounds,
  equivalence, and Rademacher sharpness witness.

## Source correspondence

* `conference_041818.tex` (`arXiv:2202.03956v1`):
  Section V Theorem 3 (, , Eqs. `(25)`–`(27)`, lines
  498–522).

## Formalization Notes

* Theorem 3 (, Eqs. `(25)`–`(27)`, lines 498–522 of `arXiv:2202.03956v1`)
  omits centering `∫ x, f x ∂μ = 0` and `0 < lam` in Eq. `(25)`, and the fixed-`c` converse from
  Eq. `(26)` (or Eq. `(27)`) to Eq. `(25)` requires `2 ^ (1 / β) * c` on the moment side because
  `W₁(μ, ν)` restricts `ν` to probability measures rather than all signed measures (restoring full
  equivalence when `c ≥ 0` is quantified existentially).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_03956

/-! ### Section V Theorem 3: Hellinger and $\chi^2$ Transportation-Cost Inequalities -/

section HellingerAndChiSq

private lemma wassersteinEDist_comm_raw {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (p : ℝ≥0∞) (μ ν : Measure X) :
    TauCeti.wassersteinEDist p μ ν = TauCeti.wassersteinEDist p ν μ := by
  have hle (A B : Measure X) : TauCeti.wassersteinEDist p B A ≤ TauCeti.wassersteinEDist p A B := by
    refine TauCeti.le_wassersteinEDist fun γ hγ ↦ ?_
    refine (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_map_swap_iff.2 hγ) p).trans_eq ?_
    change eLpNorm (fun z : X × X ↦ edist z.1 z.2) p
      (γ.map (MeasurableEquiv.prodComm : X × X ≃ᵐ X × X)) = _
    rw [MeasurableEquiv.prodComm.measurableEmbedding.eLpNorm_map_measure]
    exact eLpNorm_congr_ae (.of_forall fun z ↦ edist_comm z.2 z.1)
  exact le_antisymm (hle ν μ) (hle μ ν)

/-- Scaled Hellinger integral `H_α(ν ‖ μ) / ENNReal.ofReal α`, matching the `φ(x) = x ^ α / α`
divergence normalization. -/
noncomputable def scaledHellingerIntegral {X : Type*} [MeasurableSpace X]
    (α : ℝ) (ν μ : Measure X) : ℝ≥0∞ :=
  hellingerIntegral α ν μ / ENNReal.ofReal α

/-- Definitional unfolding of `Papers.arxiv_2202_03956.scaledHellingerIntegral`. -/
theorem scaledHellingerIntegral_def {X : Type*} [MeasurableSpace X]
    (α : ℝ) (ν μ : Measure X) :
    scaledHellingerIntegral α ν μ = hellingerIntegral α ν μ / ENNReal.ofReal α := by rfl

/-- For `α > 1` and probability measures `ν` and `μ`, `scaledHellingerIntegral α ν μ` equals
`fDiv (fun t : ℝ ↦ (t ^ α - 1) / α) ν μ + ENNReal.ofReal (1 / α)`. -/
theorem scaledHellingerIntegral_eq_fDiv {X : Type*} [MeasurableSpace X] {α : ℝ} (hα : 1 < α)
    (ν μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    scaledHellingerIntegral α ν μ =
      fDiv (fun t : ℝ ↦ (t ^ α - 1) / α) ν μ + ENNReal.ofReal (1 / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα0).ne'
  have hα_top : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
  by_cases hνμ : ν ≪ μ
  swap
  · rw [scaledHellingerIntegral_def, hellingerIntegral_of_one_lt_of_not_ac hα hνμ,
      ENNReal.top_div_of_ne_top hα_top, fDiv_of_not_ac _ hνμ, top_add]
  let f : ℝ → ℝ := fun t ↦ (t ^ α - 1) / α
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f := by
    have hpow : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t ^ α) :=
      (convexOn_rpow hα.le).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
    refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
    have h := hpow.2 hx hy hu hv huv
    simp only [smul_eq_mul] at h ⊢
    dsimp [f]
    rw [sub_div, sub_div, sub_div]
    have h1 : (1 : ℝ) / α = u * (1 / α) + v * (1 / α) := by
      linear_combination -(1 / α) * huv
    have h2 : (u * x + v * y) ^ α / α ≤ u * (x ^ α / α) + v * (y ^ α / α) := by
      rw [mul_div_assoc', mul_div_assoc', ← add_div]
      exact div_le_div_of_nonneg_right h hα0.le
    linarith
  have hf1 : f 1 = 0 := by simp [f]
  let q : ℝ := α / (α - 1)
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hpq : α.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hα, by dsimp [q]; field_simp; ring⟩
  have ha : ∀ t > 0, (1 : ℝ) * (t - 1) ≤ f t := fun t ht ↦ by
    have hy := Real.young_inequality t 1 hpq
    rw [mul_one, abs_of_pos ht, abs_one, Real.one_rpow] at hy
    have hq_eq : q⁻¹ = 1 - 1 / α := by dsimp [q]; field_simp
    rw [div_eq_mul_inv (1 : ℝ) q, one_mul, hq_eq] at hy
    dsimp [f]
    rw [one_mul, sub_div]
    linarith
  rw [fDiv_eq_lintegral_of_subgrad hf_cvx hf1 ha hνμ]
  have h0_eq : fDivShifted f 1 0 = ENNReal.ofReal (1 - 1 / α) := by
    have hcont : Continuous (fun s : ℝ ↦ (s ^ α - 1) / α - (s - 1)) :=
      ((Real.continuous_rpow_const hα0.le).sub continuous_const).div_const α |>.sub
        (continuous_id.sub continuous_const)
    have htend : Tendsto (fDivShifted f 1) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 - 1 / α))) := by
      have hev : fDivShifted f 1 =ᶠ[𝓝[>] 0]
          fun s : ℝ ↦ ENNReal.ofReal ((s ^ α - 1) / α - (s - 1)) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [fDivShifted_of_pos f 1 hs]
        simp [f]
      have h0_val : ((0 : ℝ) ^ α - 1) / α - ((0 : ℝ) - 1) = 1 - 1 / α := by
        rw [Real.zero_rpow hα0.ne']
        ring
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        (h0_val ▸ (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) |>.congr'
        hev.symm
    have hcont0 : Tendsto (fDivShifted f 1) (𝓝[>] 0) (𝓝 (fDivShifted f 1 0)) :=
      (continuousOn_fDivShifted hf_cvx hf1 ha 0 le_rfl).tendsto.mono_left
        (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    exact tendsto_nhds_unique hcont0 htend
  have hpt (t : ℝ) (ht : 0 ≤ t) :
      fDivShifted f 1 t + ENNReal.ofReal t =
        ENNReal.ofReal (t ^ α) / ENNReal.ofReal α + ENNReal.ofReal (1 - 1 / α) := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [h0_eq, ENNReal.ofReal_zero, add_zero, Real.zero_rpow hα0.ne', ENNReal.ofReal_zero,
        ENNReal.zero_div, zero_add]
    · rw [fDivShifted_of_pos f 1 ht_pos]
      have h1 : 0 ≤ f t - 1 * (t - 1) := sub_nonneg.mpr (ha t ht_pos)
      have h2 : 0 ≤ 1 - 1 / α := sub_nonneg.mpr (div_le_one_of_le₀ hα.le hα0.le)
      rw [← ENNReal.ofReal_add h1 ht_pos.le,
        ← ENNReal.ofReal_div_of_pos hα0,
        ← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg ht_pos.le α) hα0.le) h2]
      congr 1
      dsimp [f]
      ring
  have hrn_meas : Measurable (fun x ↦ (ν.rnDeriv μ x).toReal) :=
    (ν.measurable_rnDeriv μ).ennreal_toReal
  have hrn_int : ∫⁻ x, ENNReal.ofReal (ν.rnDeriv μ x).toReal ∂μ = 1 := by
    have hae : (fun x ↦ ENNReal.ofReal (ν.rnDeriv μ x).toReal) =ᵐ[μ] ν.rnDeriv μ := by
      filter_upwards [ν.rnDeriv_ne_top μ] with x hx using ENNReal.ofReal_toReal hx
    rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hνμ, measure_univ]
  have hH_eq : ∫⁻ x, ENNReal.ofReal ((ν.rnDeriv μ x).toReal ^ α) ∂μ = hellingerIntegral α ν μ := by
    rw [hellingerIntegral_of_one_lt_of_ac hα hνμ]
    refine lintegral_congr_ae ?_
    filter_upwards [ν.rnDeriv_ne_top μ] with x hx
    have hx_nn : 0 ≤ (ν.rnDeriv μ x).toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_rpow_of_nonneg hx_nn hα0.le, ENNReal.ofReal_toReal hx]
  have hf_meas : Measurable (fun x ↦ fDivShifted f 1 (ν.rnDeriv μ x).toReal) :=
    (measurable_fDivShifted hf_cvx 1).comp hrn_meas
  have hg_meas : Measurable
      (fun x ↦ ENNReal.ofReal ((ν.rnDeriv μ x).toReal ^ α) / ENNReal.ofReal α) :=
    (ENNReal.measurable_ofReal.comp (hrn_meas.pow_const α)).div_const _
  have hg_mul : (fun x ↦ ENNReal.ofReal ((ν.rnDeriv μ x).toReal ^ α) / ENNReal.ofReal α) =
      fun x ↦ (ENNReal.ofReal α)⁻¹ * ENNReal.ofReal ((ν.rnDeriv μ x).toReal ^ α) :=
    funext fun x ↦ by rw [div_eq_mul_inv, mul_comm]
  have hint := lintegral_congr (fun x ↦ hpt (ν.rnDeriv μ x).toReal ENNReal.toReal_nonneg) (μ := μ)
  rw [lintegral_add_left hf_meas, hrn_int, lintegral_add_left hg_meas, hg_mul,
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hα_ne0), hH_eq, mul_comm,
    ← div_eq_mul_inv, lintegral_const, measure_univ, mul_one, ← scaledHellingerIntegral_def] at hint
  have hsum_one : ENNReal.ofReal (1 - 1 / α) + ENNReal.ofReal (1 / α) = 1 := by
    have h1 : 0 ≤ 1 - 1 / α := sub_nonneg.mpr (div_le_one_of_le₀ hα.le hα0.le)
    have h2 : 0 ≤ 1 / α := div_nonneg zero_le_one hα0.le
    rw [← ENNReal.ofReal_add h1 h2, sub_add_cancel, ENNReal.ofReal_one]
  refine (ENNReal.add_left_inj ENNReal.one_ne_top).mp ?_
  calc scaledHellingerIntegral α ν μ + 1
      = scaledHellingerIntegral α ν μ + (ENNReal.ofReal (1 - 1 / α) + ENNReal.ofReal (1 / α)) := by
          rw [hsum_one]
    _ = (scaledHellingerIntegral α ν μ + ENNReal.ofReal (1 - 1 / α)) + ENNReal.ofReal (1 / α) := by
          ring
    _ = (∫⁻ x, fDivShifted f 1 (ν.rnDeriv μ x).toReal ∂μ + 1) + ENNReal.ofReal (1 / α) := by
          rw [← hint]
    _ = (∫⁻ x, fDivShifted f 1 (ν.rnDeriv μ x).toReal ∂μ + ENNReal.ofReal (1 / α)) + 1 := by
          ring

private lemma conj_exponent_props {β : ℝ} (hβ : 1 < β) :
    0 < β ∧ 0 < β - 1 ∧ 1 < β / (β - 1) ∧ 0 < β / (β - 1) ∧
      1 / β + 1 / (β / (β - 1)) = 1 ∧ (β - 1) * (β / (β - 1)) = β ∧
      1 - 1 / (β / (β - 1)) = 1 / β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hα1 : 1 < β / (β - 1) := (one_lt_div hβ1).mpr (sub_lt_self β zero_lt_one)
  have hα0 : 0 < β / (β - 1) := zero_lt_one.trans hα1
  refine ⟨hβ0, hβ1, hα1, hα0, ?_, ?_, ?_⟩ <;> field_simp <;> ring

private lemma scaledHellingerIntegral_rhs_eq {α c : ℝ} (hα : 1 < α)
    {X : Type*} [MeasurableSpace X] (ν μ : Measure X) :
    (ENNReal.ofReal α * ENNReal.ofReal c ^ α * scaledHellingerIntegral α ν μ) ^ (1 / α) =
      ENNReal.ofReal c * hellingerIntegral α ν μ ^ (1 / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [scaledHellingerIntegral_def, div_eq_mul_inv, mul_comm (hellingerIntegral α ν μ),
    mul_assoc (ENNReal.ofReal α), mul_left_comm (ENNReal.ofReal c ^ α),
    ← mul_assoc (ENNReal.ofReal α),
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top,
    one_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one]

private lemma integrable_of_lipschitzWith_of_rpow_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (hνμ : ν ≪ μ) {β c : ℝ} (hβ : 1 < β) (hc : 0 ≤ c)
    (hH : hellingerIntegral (β / (β - 1)) ν μ ≠ ∞)
    (hmom : ∀ f : X → ℝ, LipschitzWith 1 f → ∫ x, f x ∂μ = 0 → ∀ lam : ℝ, 0 < lam →
      Integrable (fun x ↦ |lam * f x| ^ β) μ ∧ ∫ x, |lam * f x| ^ β ∂μ ≤ (c * lam) ^ β)
    {f : X → ℝ} (hf : LipschitzWith 1 f) :
    Integrable f ν ∧
      ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) ≤
        ENNReal.ofReal c * hellingerIntegral (β / (β - 1)) ν μ ^ (1 / (β / (β - 1))) := by
  set α : ℝ := β / (β - 1)
  obtain ⟨hβ0, _, hα1, hα0, hconj, _, _⟩ := conj_exponent_props hβ
  let g : X → ℝ := fun x ↦ f x - ∫ y, f y ∂μ
  have hf_int : Integrable f μ := hμ.integrable_of_lipschitzWith hf
  have hg_lip : LipschitzWith 1 g := by
    simpa [g] using hf.sub (LipschitzWith.const (∫ y, f y ∂μ))
  have hg_mean : ∫ x, g x ∂μ = 0 := by
    rw [integral_sub hf_int (integrable_const _)]
    simp
  obtain ⟨hg_pow_int, hg_pow_le⟩ := hmom g hg_lip hg_mean 1 zero_lt_one
  simp only [one_mul, mul_one] at hg_pow_int hg_pow_le
  have hlin_bound : ∫⁻ x, ENNReal.ofReal |g x| * ν.rnDeriv μ x ∂μ ≤
      ENNReal.ofReal c * hellingerIntegral α ν μ ^ (1 / α) := by
    have hrew : (fun x ↦ ENNReal.ofReal |g x| * ν.rnDeriv μ x) =
        fun x ↦ ENNReal.ofReal (|g x| ^ β) ^ (1 / β) * (ν.rnDeriv μ x ^ α) ^ (1 / α) := by
      ext x
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) β) (by positivity),
        ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hβ0.ne', Real.rpow_one,
        ← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one]
    rw [hrew]
    have hholder := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
      (ENNReal.measurable_ofReal.comp (hg_lip.continuous.abs.measurable.pow_const β)).aemeasurable
      ((ν.measurable_rnDeriv μ).pow_const α).aemeasurable
      (by positivity : (0 : ℝ) ≤ 1 / β) (by positivity : (0 : ℝ) ≤ 1 / α) hconj
    refine hholder.trans ?_
    have hint1 : (∫⁻ x, ENNReal.ofReal (|g x| ^ β) ∂μ) = ENNReal.ofReal (∫ x, |g x| ^ β ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hg_pow_int
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) β)).symm
    have hint2 : (∫⁻ x, ν.rnDeriv μ x ^ α ∂μ) = hellingerIntegral α ν μ :=
      (hellingerIntegral_of_one_lt_of_ac hα1 hνμ).symm
    change (∫⁻ x, ENNReal.ofReal (|g x| ^ β) ∂μ) ^ (1 / β) *
        (∫⁻ x, ν.rnDeriv μ x ^ α ∂μ) ^ (1 / α) ≤ _
    rw [hint1, hint2]
    gcongr
    calc ENNReal.ofReal (∫ x, |g x| ^ β ∂μ) ^ (1 / β)
        ≤ ENNReal.ofReal (c ^ β) ^ (1 / β) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hg_pow_le) (by positivity)
      _ = ENNReal.ofReal c := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc β) (by positivity),
            ← Real.rpow_mul hc, mul_one_div_cancel hβ0.ne', Real.rpow_one]
  have hlin_ν : ∫⁻ x, ENNReal.ofReal |g x| ∂ν =
      ∫⁻ x, ENNReal.ofReal |g x| * ν.rnDeriv μ x ∂μ := by
    have h1 : (fun x ↦ ENNReal.ofReal |g x| * ν.rnDeriv μ x) =
        fun x ↦ ν.rnDeriv μ x * ENNReal.ofReal |g x| := funext fun x ↦ mul_comm _ _
    rw [h1]
    exact (lintegral_rnDeriv_mul hνμ
      (ENNReal.measurable_ofReal.comp hg_lip.continuous.abs.measurable).aemeasurable).symm
  have hlin_ν_lt : ∫⁻ x, ENNReal.ofReal |g x| ∂ν < ∞ := by
    rw [hlin_ν]
    exact hlin_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hH).lt_top)
  have hg_ν : Integrable g ν := by
    refine (integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp hg_lip.continuous.abs.measurable).aemeasurable
      hlin_ν_lt.ne).mono' hg_lip.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hf_ν : Integrable f ν := by
    have hfeq : f = fun x ↦ g x + ∫ y, f y ∂μ := by ext x; dsimp [g]; ring
    rw [hfeq]
    exact hg_ν.add (integrable_const _)
  refine ⟨hf_ν, ?_⟩
  have hdiff_eq : ∫ x, f x ∂μ - ∫ x, f x ∂ν = - ∫ x, g x ∂ν := by
    rw [integral_sub hf_ν (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  calc ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν)
      = ENNReal.ofReal (- ∫ x, g x ∂ν) := by rw [hdiff_eq]
    _ ≤ ENNReal.ofReal |∫ x, g x ∂ν| := ENNReal.ofReal_le_ofReal (neg_le_abs _)
    _ ≤ ENNReal.ofReal (∫ x, |g x| ∂ν) := ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
    _ = ∫⁻ x, ENNReal.ofReal |g x| ∂ν :=
        ofReal_integral_eq_lintegral_ofReal hg_ν.abs (.of_forall fun _ ↦ abs_nonneg _)
    _ ≤ ENNReal.ofReal c * hellingerIntegral α ν μ ^ (1 / α) := hlin_ν ▸ hlin_bound

/-- Forward Hellinger transportation-cost bound (sharp constant `c`): if `0 ≤ c` and every
centered `1`-Lipschitz function `f` satisfies `∫ x, |lam * f x| ^ β ∂μ ≤ (c * lam) ^ β` for all
`lam > 0` (`β > 1`), then for every probability measure `ν ≪ μ`,
`TauCeti.wassersteinEDist 1 μ ν` is at most
`(ENNReal.ofReal α * ENNReal.ofReal c ^ α * scaledHellingerIntegral α ν μ) ^ (1 / α)`
where `α = β / (β - 1)`. -/
theorem wassersteinEDist_one_le_of_forall_lipschitzWith_integral_rpow
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 ≤ c)
    (hmom : ∀ f : X → ℝ, LipschitzWith 1 f → ∫ x, f x ∂μ = 0 → ∀ lam : ℝ, 0 < lam →
      Integrable (fun x ↦ |lam * f x| ^ β) μ ∧ ∫ x, |lam * f x| ^ β ∂μ ≤ (c * lam) ^ β)
    {ν : Measure X} [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) :
    TauCeti.wassersteinEDist 1 μ ν ≤
      (ENNReal.ofReal (β / (β - 1)) * ENNReal.ofReal c ^ (β / (β - 1)) *
        scaledHellingerIntegral (β / (β - 1)) ν μ) ^ (1 / (β / (β - 1))) := by
  set α : ℝ := β / (β - 1)
  obtain ⟨hβ0, _, hα1, _, _, _, _⟩ := conj_exponent_props hβ
  rw [scaledHellingerIntegral_rhs_eq hα1]
  by_cases hH : hellingerIntegral α ν μ = ∞
  · rcases hc.eq_or_lt with rfl | hc_pos
    · have hae_zero {f : X → ℝ} (hf : LipschitzWith 1 f) :
          (fun x ↦ f x - ∫ y, f y ∂μ) =ᵐ[ν] 0 := by
        let g : X → ℝ := fun x ↦ f x - ∫ y, f y ∂μ
        have hg_lip : LipschitzWith 1 g := by
          simpa [g] using hf.sub (LipschitzWith.const (∫ y, f y ∂μ))
        have hg_mean : ∫ x, g x ∂μ = 0 := by
          rw [integral_sub (hμ.integrable_of_lipschitzWith hf) (integrable_const _)]
          simp
        obtain ⟨hg_int, hg_le⟩ := hmom g hg_lip hg_mean 1 zero_lt_one
        simp only [one_mul, zero_mul, Real.zero_rpow hβ0.ne'] at hg_int hg_le
        have hg_pow0 : (fun x ↦ |g x| ^ β) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) β) hg_int).mp
            (le_antisymm hg_le (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) β))
        refine hνμ.ae_eq (hg_pow0.mono fun x hx ↦ ?_)
        simp only [Pi.zero_apply, Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _), abs_eq_zero] at hx
        exact hx.1
      have hν_mom : TauCeti.HasFiniteMoment 1 ν := by
        obtain ⟨x₀⟩ := μ.nonempty_of_neZero
        refine TauCeti.hasFiniteMoment_def.mpr ⟨x₀, MemLp.of_eNorm_bound
          (C := ENNReal.ofReal |∫ y, dist x₀ y ∂μ|)
          measurable_edist_right.aestronglyMeasurable ENNReal.ofReal_ne_top ?_⟩
        filter_upwards [hae_zero (LipschitzWith.dist_right x₀)] with x hx
        simp only [Pi.zero_apply, sub_eq_zero] at hx
        rw [eNorm_eq_self, edist_dist, hx]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      rw [TauCeti.wassersteinEDist_one_eq_iSup hμ hν_mom]
      refine iSup₂_le fun f hf ↦ ?_
      have hf_ν : Integrable f ν := hν_mom.integrable_of_lipschitzWith hf
      have heq : ∫ x, f x ∂ν = ∫ y, f y ∂μ := by
        have h1 : ∫ x, (f x - ∫ y, f y ∂μ) ∂ν = 0 := by
          rw [integral_congr_ae (hae_zero hf)]
          simp
        rw [integral_sub hf_ν (integrable_const _)] at h1
        simp only [integral_const, probReal_univ, one_smul, sub_eq_zero] at h1
        exact h1
      simp [heq]
    · rw [hH, ENNReal.top_rpow_of_pos (by positivity),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
      exact le_top
  · have hν_mom : TauCeti.HasFiniteMoment 1 ν := by
      obtain ⟨x₀⟩ := μ.nonempty_of_neZero
      have hf_int := (integrable_of_lipschitzWith_of_rpow_le hμ hνμ hβ hc hH hmom
        (LipschitzWith.dist_right x₀)).1
      exact TauCeti.hasFiniteMoment_def.mpr ⟨x₀, memLp_dist_iff_memLp_edist.1
        (memLp_one_iff_integrable.2 (hf_int.congr (.of_forall fun y ↦ dist_comm x₀ y)))⟩
    rw [TauCeti.wassersteinEDist_one_eq_iSup hμ hν_mom]
    exact iSup₂_le fun f hf ↦ (integrable_of_lipschitzWith_of_rpow_le hμ hνμ hβ hc hH hmom hf).2

/-- Real-valued forward Hellinger transportation-cost bound: under the hypotheses of
`wassersteinEDist_one_le_of_forall_lipschitzWith_integral_rpow`, when `hellingerIntegral α ν μ ≠ ∞`,
`wassersteinDist 1 μ ν ≤ (α * c ^ α * (scaledHellingerIntegral α ν μ).toReal) ^ (1 / α)`. -/
theorem wassersteinDist_one_le_of_forall_lipschitzWith_integral_rpow
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 ≤ c)
    (hmom : ∀ f : X → ℝ, LipschitzWith 1 f → ∫ x, f x ∂μ = 0 → ∀ lam : ℝ, 0 < lam →
      Integrable (fun x ↦ |lam * f x| ^ β) μ ∧ ∫ x, |lam * f x| ^ β ∂μ ≤ (c * lam) ^ β)
    {ν : Measure X} [IsProbabilityMeasure ν] (hνμ : ν ≪ μ)
    (hH : hellingerIntegral (β / (β - 1)) ν μ ≠ ∞) :
    wassersteinDist 1 μ ν ≤
      (β / (β - 1) * c ^ (β / (β - 1)) *
        (scaledHellingerIntegral (β / (β - 1)) ν μ).toReal) ^ (1 / (β / (β - 1))) := by
  set α : ℝ := β / (β - 1)
  obtain ⟨_, _, _, hα0, _, _, _⟩ := conj_exponent_props hβ
  have hsH_top : scaledHellingerIntegral α ν μ ≠ ∞ :=
    ENNReal.div_ne_top hH (ENNReal.ofReal_pos.mpr hα0).ne'
  have hED := wassersteinEDist_one_le_of_forall_lipschitzWith_integral_rpow μ hμ hβ hc hmom hνμ
  have hrhs :
      (ENNReal.ofReal α * ENNReal.ofReal c ^ α * scaledHellingerIntegral α ν μ) ^ (1 / α) =
        ENNReal.ofReal ((α * c ^ α * (scaledHellingerIntegral α ν μ).toReal) ^ (1 / α)) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hsH_top]
    rw [ENNReal.ofReal_rpow_of_nonneg hc hα0.le,
      ← ENNReal.ofReal_mul hα0.le,
      ← ENNReal.ofReal_mul (mul_nonneg hα0.le (Real.rpow_nonneg hc α)),
      ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hc α)) ENNReal.toReal_nonneg)
        (by positivity)]
  rw [hrhs] at hED
  rw [wassersteinDist_def]
  exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg
    (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hc α)) ENNReal.toReal_nonneg) _) hED

private lemma integral_trunc_posPart_rpow_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 ≤ c)
    (hW : ∀ ν : Measure X, IsProbabilityMeasure ν → ν ≪ μ →
      hellingerIntegral (β / (β - 1)) ν μ ≠ ∞ →
      TauCeti.wassersteinEDist 1 μ ν ≤
        (ENNReal.ofReal (β / (β - 1)) * ENNReal.ofReal c ^ (β / (β - 1)) *
          scaledHellingerIntegral (β / (β - 1)) ν μ) ^ (1 / (β / (β - 1))))
    {g : X → ℝ} (hg : LipschitzWith 1 g) (hg_mean : ∫ x, g x ∂μ = 0) (n : ℕ) :
    Integrable (fun x ↦ min (max (g x) 0) n ^ β) μ ∧
      ∫ x, min (max (g x) 0) n ^ β ∂μ ≤ c ^ β := by
  set α : ℝ := β / (β - 1)
  obtain ⟨hβ0, hβ1, hα1, hα0, _, hba, h1sub⟩ := conj_exponent_props hβ
  let gp : X → ℝ := fun x ↦ max (g x) 0
  have hgp_cont : Continuous gp := hg.continuous.max continuous_const
  have hgp_nn : ∀ x, 0 ≤ gp x := fun x ↦ le_max_right _ _
  let hn : X → ℝ := fun x ↦ min (gp x) n
  have hhn_cont : Continuous hn := hgp_cont.min continuous_const
  have hhn_nn : ∀ x, 0 ≤ hn x := fun x ↦ le_min (hgp_nn x) (Nat.cast_nonneg n)
  have hhn_le : ∀ x, hn x ≤ n := fun x ↦ min_le_right _ _
  have hhn_pow_int : Integrable (fun x ↦ hn x ^ β) μ :=
    .of_bound (hhn_cont.measurable.pow_const β).aestronglyMeasurable ((n : ℝ) ^ β)
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hhn_nn x) β)]
        exact Real.rpow_le_rpow (hhn_nn x) (hhn_le x) hβ0.le)
  have hhn_sub_int : Integrable (fun x ↦ hn x ^ (β - 1)) μ :=
    .of_bound (hhn_cont.measurable.pow_const (β - 1)).aestronglyMeasurable ((n : ℝ) ^ (β - 1))
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hhn_nn x) (β - 1))]
        exact Real.rpow_le_rpow (hhn_nn x) (hhn_le x) hβ1.le)
  refine ⟨hhn_pow_int, ?_⟩
  set Zn : ℝ := ∫ x, hn x ^ (β - 1) ∂μ
  have hZn_nn : 0 ≤ Zn := integral_nonneg fun x ↦ Real.rpow_nonneg (hhn_nn x) (β - 1)
  rcases hZn_nn.eq_or_lt with hZn0 | hZn_pos
  · have hae : (fun x ↦ hn x ^ (β - 1)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun x ↦ Real.rpow_nonneg (hhn_nn x) (β - 1)) hhn_sub_int).mp hZn0.symm
    have hae_β : (fun x ↦ hn x ^ β) =ᵐ[μ] 0 := hae.mono fun x hx ↦ by
      simp only [Pi.zero_apply, Real.rpow_eq_zero_iff_of_nonneg (hhn_nn x)] at hx ⊢
      exact ⟨hx.1, hβ0.ne'⟩
    rw [integral_congr_ae hae_β]
    simp [Real.rpow_nonneg hc β]
  · let d : X → ℝ := fun x ↦ hn x ^ (β - 1) / Zn
    have hd_nn : ∀ x, 0 ≤ d x := fun x ↦
      div_nonneg (Real.rpow_nonneg (hhn_nn x) (β - 1)) hZn_pos.le
    have hd_meas : Measurable d := (hhn_cont.measurable.pow_const (β - 1)).div_const Zn
    have hd_int : Integrable d μ := hhn_sub_int.div_const Zn
    have hd_one : ∫ x, d x ∂μ = 1 := by
      rw [integral_div]
      exact div_self hZn_pos.ne'
    let dNN : X → ℝ≥0 := fun x ↦ ⟨d x, hd_nn x⟩
    have hdNN_meas : Measurable dNN := hd_meas.subtype_mk
    let ν : Measure X := μ.withDensity (fun x ↦ (dNN x : ℝ≥0∞))
    have hνμ : ν ≪ μ := withDensity_absolutelyContinuous μ _
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      have hcoe : (fun x ↦ (dNN x : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (d x) := by
        ext x
        exact (ENNReal.ofReal_eq_coe_nnreal (hd_nn x)).symm
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hcoe,
        ← ofReal_integral_eq_lintegral_ofReal hd_int (.of_forall hd_nn), hd_one,
        ENNReal.ofReal_one]⟩
    have hd_rpow_eq : (fun x ↦ d x ^ α) = fun x ↦ hn x ^ β / Zn ^ α := by
      ext x
      dsimp [d]
      rw [Real.div_rpow (Real.rpow_nonneg (hhn_nn x) (β - 1)) hZn_pos.le,
        ← Real.rpow_mul (hhn_nn x), hba]
    have hd_rpow_int : Integrable (fun x ↦ d x ^ α) μ := by
      rw [hd_rpow_eq]
      exact hhn_pow_int.div_const (Zn ^ α)
    have hH_eq : hellingerIntegral α ν μ =
        ENNReal.ofReal ((∫ x, hn x ^ β ∂μ) / Zn ^ α) := by
      rw [hellingerIntegral_withDensity hdNN_meas.coe_nnreal_ennreal.aemeasurable hα0]
      have h1 : (fun x ↦ (dNN x : ℝ≥0∞) ^ α) = fun x ↦ ENNReal.ofReal (d x ^ α) := by
        ext x
        have hcoe : (dNN x : ℝ≥0∞) = ENNReal.ofReal (d x) :=
          (ENNReal.ofReal_eq_coe_nnreal (hd_nn x)).symm
        rw [hcoe, ENNReal.ofReal_rpow_of_nonneg (hd_nn x) hα0.le]
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal hd_rpow_int
          (.of_forall fun x ↦ Real.rpow_nonneg (hd_nn x) α),
        hd_rpow_eq, integral_div]
    have hH_ne_top : hellingerIntegral α ν μ ≠ ∞ := by
      rw [hH_eq]
      exact ENNReal.ofReal_ne_top
    have hg_ν : Integrable g ν := by
      refine (integrable_withDensity_iff_integrable_smul hdNN_meas).2 ?_
      have hbd : ∀ x, ‖dNN x • g x‖ ≤ ((n : ℝ) ^ (β - 1) / Zn) * |g x| := fun x ↦ by
        rw [NNReal.smul_def, smul_eq_mul, Real.norm_eq_abs, abs_mul]
        change |d x| * |g x| ≤ _
        rw [abs_of_nonneg (hd_nn x)]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (hhn_nn x) (hhn_le x) hβ1.le) hZn_pos.le)
          (abs_nonneg _)
      exact ((hμ.integrable_of_lipschitzWith hg).abs.const_mul _).mono'
        (hdNN_meas.coe_nnreal_real.mul hg.continuous.measurable).aestronglyMeasurable
        (.of_forall hbd)
    have hg_ν_eq : ∫ x, g x ∂ν = ∫ x, d x * g x ∂μ :=
      integral_withDensity_eq_integral_smul hdNN_meas g
    have hpt_le : ∀ x, hn x ^ β / Zn ≤ d x * g x := fun x ↦ by
      rcases le_or_gt (g x) 0 with hgx | hgx
      · have hhn0 : hn x = 0 := by
          have hgp0 : gp x = 0 := max_eq_right hgx
          simp [hn, hgp0]
        simp [d, hhn0, Real.zero_rpow hβ0.ne', Real.zero_rpow hβ1.ne']
      · have hhn_le_g : hn x ≤ g x :=
          (min_le_left _ _).trans_eq (max_eq_left hgx.le)
        have h1 : hn x ^ β = hn x ^ (β - 1) * hn x := by
          rcases (hhn_nn x).eq_or_lt with h0 | hpos
          · simp [← h0, Real.zero_rpow hβ0.ne', Real.zero_rpow hβ1.ne']
          · conv_lhs => rw [show β = (β - 1) + 1 by ring]
            rw [Real.rpow_add hpos, Real.rpow_one]
        dsimp [d]
        rw [h1, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhn_le_g (Real.rpow_nonneg (hhn_nn x) (β - 1)))
          hZn_pos.le
    have hdg_int : Integrable (fun x ↦ d x * g x) μ := by
      have hbd : ∀ x, ‖d x * g x‖ ≤ ((n : ℝ) ^ (β - 1) / Zn) * |g x| := fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd_nn x)]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (hhn_nn x) (hhn_le x) hβ1.le) hZn_pos.le)
          (abs_nonneg _)
      exact ((hμ.integrable_of_lipschitzWith hg).abs.const_mul _).mono'
        (hd_meas.mul hg.continuous.measurable).aestronglyMeasurable (.of_forall hbd)
    have hint_low : (∫ x, hn x ^ β ∂μ) / Zn ≤ ∫ x, g x ∂ν - ∫ x, g x ∂μ := by
      rw [hg_mean, sub_zero, hg_ν_eq, ← integral_div]
      exact integral_mono (hhn_pow_int.div_const Zn) hdg_int hpt_le
    have hW_bound :=
      (hW ν hν_prob hνμ hH_ne_top).trans_eq (scaledHellingerIntegral_rhs_eq hα1 ν μ)
    have hKR := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      hg hg_ν (hμ.integrable_of_lipschitzWith hg)
    rw [wassersteinEDist_comm_raw] at hW_bound
    set In : ℝ := ∫ x, hn x ^ β ∂μ
    have hIn_nn : 0 ≤ In := integral_nonneg fun x ↦ Real.rpow_nonneg (hhn_nn x) β
    have hrhs_real : ENNReal.ofReal c * hellingerIntegral α ν μ ^ (1 / α) =
        ENNReal.ofReal (c * In ^ (1 / α) / Zn) := by
      rw [hH_eq, ENNReal.ofReal_rpow_of_nonneg
          (div_nonneg hIn_nn (Real.rpow_nonneg hZn_pos.le α)) (by positivity),
        Real.div_rpow hIn_nn (Real.rpow_nonneg hZn_pos.le α),
        ← Real.rpow_mul hZn_pos.le, mul_one_div_cancel hα0.ne', Real.rpow_one,
        ← ENNReal.ofReal_mul hc, mul_div_assoc']
    have hle_enn : ENNReal.ofReal (In / Zn) ≤ ENNReal.ofReal (c * In ^ (1 / α) / Zn) :=
      (ENNReal.ofReal_le_ofReal hint_low).trans (hKR.trans (hW_bound.trans_eq hrhs_real))
    have hle_real : In / Zn ≤ c * In ^ (1 / α) / Zn :=
      (ENNReal.ofReal_le_ofReal_iff
        (div_nonneg (mul_nonneg hc (Real.rpow_nonneg hIn_nn (1 / α))) hZn_pos.le)).mp hle_enn
    have hIn_le : In ≤ c * In ^ (1 / α) := (div_le_div_iff_of_pos_right hZn_pos).mp hle_real
    rcases hIn_nn.eq_or_lt with hIn0 | hIn_pos
    · rw [← hIn0]
      exact Real.rpow_nonneg hc β
    · have hIn_rpow : In ^ (1 / β) ≤ c := by
        rw [← h1sub, Real.rpow_sub hIn_pos, Real.rpow_one,
          div_le_iff₀ (Real.rpow_pos_of_pos hIn_pos (1 / α))]
        exact hIn_le
      calc In = (In ^ (1 / β)) ^ β := by rw [one_div, Real.rpow_inv_rpow hIn_nn hβ0.ne']
        _ ≤ c ^ β := Real.rpow_le_rpow (Real.rpow_nonneg hIn_nn _) hIn_rpow hβ0.le

private lemma integrable_posPart_rpow_and_integral_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 ≤ c)
    (hW : ∀ ν : Measure X, IsProbabilityMeasure ν → ν ≪ μ →
      hellingerIntegral (β / (β - 1)) ν μ ≠ ∞ →
      TauCeti.wassersteinEDist 1 μ ν ≤
        (ENNReal.ofReal (β / (β - 1)) * ENNReal.ofReal c ^ (β / (β - 1)) *
          scaledHellingerIntegral (β / (β - 1)) ν μ) ^ (1 / (β / (β - 1))))
    {g : X → ℝ} (hg : LipschitzWith 1 g) (hg_mean : ∫ x, g x ∂μ = 0) :
    Integrable (fun x ↦ max (g x) 0 ^ β) μ ∧ ∫ x, max (g x) 0 ^ β ∂μ ≤ c ^ β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  let gp : X → ℝ := fun x ↦ max (g x) 0
  have hgp_cont : Continuous gp := hg.continuous.max continuous_const
  have hgp_nn : ∀ x, 0 ≤ gp x := fun x ↦ le_max_right _ _
  let hn : ℕ → X → ℝ := fun n x ↦ min (gp x) n
  have hhn_cont : ∀ n, Continuous (hn n) := fun n ↦ hgp_cont.min continuous_const
  have hhn_nn : ∀ n x, 0 ≤ hn n x := fun n x ↦ le_min (hgp_nn x) (Nat.cast_nonneg n)
  have hmono : ∀ x (m n : ℕ), m ≤ n → ENNReal.ofReal (hn m x ^ β) ≤ ENNReal.ofReal (hn n x ^ β) :=
    fun x m n hmn ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hhn_nn m x)
      (min_le_min_left _ (Nat.cast_le.mpr hmn)) hβ0.le)
  have hsup_eq (x : X) : (⨆ n : ℕ, ENNReal.ofReal (hn n x ^ β)) = ENNReal.ofReal (gp x ^ β) := by
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (hhn_nn n x) (min_le_left _ _) hβ0.le)) ?_
    refine le_iSup_of_le ⌈gp x⌉₊ (le_of_eq ?_)
    have hle : gp x ≤ ⌈gp x⌉₊ := Nat.le_ceil _
    simp [hn, min_eq_left hle]
  have hlin_gp : ∫⁻ x, ENNReal.ofReal (gp x ^ β) ∂μ ≤ ENNReal.ofReal (c ^ β) := by
    rw [lintegral_congr fun x ↦ (hsup_eq x).symm,
      lintegral_iSup' (f := fun n x ↦ ENNReal.ofReal (hn n x ^ β))
        (fun n ↦ (ENNReal.measurable_ofReal.comp
          ((hhn_cont n).measurable.pow_const β)).aemeasurable)
        (.of_forall hmono)]
    refine iSup_le fun n ↦ ?_
    obtain ⟨hn_int, hn_le⟩ :=
      integral_trunc_posPart_rpow_le μ hμ hβ hc hW hg hg_mean n
    rw [← ofReal_integral_eq_lintegral_ofReal hn_int
      (.of_forall fun x ↦ Real.rpow_nonneg (hhn_nn n x) β)]
    exact ENNReal.ofReal_le_ofReal hn_le
  have hgp_int : Integrable (fun x ↦ gp x ^ β) μ := by
    refine (integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp (hgp_cont.measurable.pow_const β)).aemeasurable
      (hlin_gp.trans_lt ENNReal.ofReal_lt_top).ne).congr (.of_forall fun x ↦ ?_)
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (hgp_nn x) β)
  refine ⟨hgp_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hc β),
    ofReal_integral_eq_lintegral_ofReal hgp_int (.of_forall fun x ↦ Real.rpow_nonneg (hgp_nn x) β)]
  exact hlin_gp

/-- Reverse Hellinger transportation-cost bound (sharp constant `2 ^ (1 / β) * c`): if `0 ≤ c` and
every probability measure `ν ≪ μ` with `hellingerIntegral α ν μ ≠ ∞` satisfies
`TauCeti.wassersteinEDist 1 μ ν` at most
`(ENNReal.ofReal α * ENNReal.ofReal c ^ α * scaledHellingerIntegral α ν μ) ^ (1 / α)`
where `α = β / (β - 1)`, then every centered `1`-Lipschitz function `f` satisfies
`Integrable (fun x ↦ |lam * f x| ^ β) μ ∧ ∫ x, |lam * f x| ^ β ∂μ ≤ 2 * (c * lam) ^ β` for all
`lam > 0`. -/
theorem integral_rpow_le_two_mul_of_forall_wassersteinEDist_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) {β : ℝ} (hβ : 1 < β) {c : ℝ} (hc : 0 ≤ c)
    (hW : ∀ ν : Measure X, IsProbabilityMeasure ν → ν ≪ μ →
      hellingerIntegral (β / (β - 1)) ν μ ≠ ∞ →
      TauCeti.wassersteinEDist 1 μ ν ≤
        (ENNReal.ofReal (β / (β - 1)) * ENNReal.ofReal c ^ (β / (β - 1)) *
          scaledHellingerIntegral (β / (β - 1)) ν μ) ^ (1 / (β / (β - 1))))
    {f : X → ℝ} (hf : LipschitzWith 1 f) (hf_mean : ∫ x, f x ∂μ = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x ↦ |lam * f x| ^ β) μ ∧
      ∫ x, |lam * f x| ^ β ∂μ ≤ 2 * (c * lam) ^ β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  obtain ⟨hp_int, hp_le⟩ :=
    integrable_posPart_rpow_and_integral_le μ hμ hβ hc hW hf hf_mean
  have hneg_mean : ∫ x, (-f) x ∂μ = 0 := by
    change ∫ x, -f x ∂μ = 0
    rw [integral_neg, hf_mean, neg_zero]
  obtain ⟨hn_int, hn_le⟩ :=
    integrable_posPart_rpow_and_integral_le μ hμ hβ hc hW hf.neg hneg_mean
  have habs_eq (x : X) : |f x| ^ β = max (f x) 0 ^ β + max ((-f) x) 0 ^ β := by
    rcases le_total 0 (f x) with hx | hx
    · have hnx : (-f) x ≤ 0 := neg_nonpos.mpr hx
      rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right hnx, Real.zero_rpow hβ0.ne', add_zero]
    · have hnx : 0 ≤ (-f) x := neg_nonneg.mpr hx
      have hneg_app : (-f) x = -f x := rfl
      rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left hnx, hneg_app, Real.zero_rpow hβ0.ne',
        zero_add]
  have hf_pow_int : Integrable (fun x ↦ |f x| ^ β) μ :=
    (hp_int.add hn_int).congr (.of_forall fun x ↦ (habs_eq x).symm)
  have hf_pow_le : ∫ x, |f x| ^ β ∂μ ≤ 2 * c ^ β := by
    simp_rw [habs_eq]
    rw [integral_add hp_int hn_int]
    linarith
  have hlam_eq : (fun x ↦ |lam * f x| ^ β) = fun x ↦ lam ^ β * |f x| ^ β := by
    ext x
    rw [abs_mul, abs_of_pos hlam, Real.mul_rpow hlam.le (abs_nonneg _)]
  rw [hlam_eq]
  refine ⟨hf_pow_int.const_mul (lam ^ β), ?_⟩
  rw [integral_const_mul, Real.mul_rpow hc hlam.le]
  calc lam ^ β * ∫ x, |f x| ^ β ∂μ
      ≤ lam ^ β * (2 * c ^ β) :=
        mul_le_mul_of_nonneg_left hf_pow_le (Real.rpow_nonneg hlam.le β)
    _ = 2 * (c ^ β * lam ^ β) := by ring

/-- Full existential Hellinger transportation-cost equivalence for `β > 1`: there exists `c ≥ 0`
such that `∫ x, |lam * f x| ^ β ∂μ ≤ (c * lam) ^ β` for all centered `1`-Lipschitz `f` and
`lam > 0` if and only if there exists `c ≥ 0` such that `TauCeti.wassersteinEDist 1 μ ν` is at
most `(ENNReal.ofReal α * ENNReal.ofReal c ^ α * scaledHellingerIntegral α ν μ) ^ (1 / α)` for
all probability measures `ν ≪ μ`, where `α = β / (β - 1)`. -/
theorem exists_lipschitzWith_integral_rpow_iff_exists_wassersteinEDist_le
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) {β : ℝ} (hβ : 1 < β) :
    (∃ c ≥ 0, ∀ f : X → ℝ, LipschitzWith 1 f → ∫ x, f x ∂μ = 0 → ∀ lam : ℝ, 0 < lam →
        Integrable (fun x ↦ |lam * f x| ^ β) μ ∧ ∫ x, |lam * f x| ^ β ∂μ ≤ (c * lam) ^ β) ↔
      (∃ c ≥ 0, ∀ ν : Measure X, IsProbabilityMeasure ν → ν ≪ μ →
        TauCeti.wassersteinEDist 1 μ ν ≤
          (ENNReal.ofReal (β / (β - 1)) * ENNReal.ofReal c ^ (β / (β - 1)) *
            scaledHellingerIntegral (β / (β - 1)) ν μ) ^ (1 / (β / (β - 1)))) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  refine ⟨fun ⟨c, hc, hmom⟩ ↦ ⟨c, hc, fun ν _ hνμ ↦
    wassersteinEDist_one_le_of_forall_lipschitzWith_integral_rpow μ hμ hβ hc hmom hνμ⟩,
    fun ⟨c, hc, hW⟩ ↦ ?_⟩
  refine ⟨2 ^ (1 / β) * c, mul_nonneg (Real.rpow_nonneg zero_le_two _) hc,
    fun f hf hf_mean lam hlam ↦ ?_⟩
  obtain ⟨hint, hle⟩ := integral_rpow_le_two_mul_of_forall_wassersteinEDist_le μ hμ hβ hc
    (fun ν _ hνμ _ ↦ hW ν inferInstance hνμ) hf hf_mean hlam
  refine ⟨hint, hle.trans_eq ?_⟩
  rw [mul_assoc, Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (mul_nonneg hc hlam.le),
    one_div, Real.rpow_inv_rpow zero_le_two hβ0.ne']

/-- Sharp `β = 2` (`χ²`) forward transportation-cost bound: if `0 ≤ c` and every centered
`1`-Lipschitz function `f` satisfies `∫ x, (lam * f x) ^ 2 ∂μ ≤ (c * lam) ^ 2` for all `lam > 0`,
then for every probability measure `ν ≪ μ`,
`TauCeti.wassersteinEDist 1 μ ν ≤ (ENNReal.ofReal (c ^ 2) * (chiSqDiv ν μ + 1)) ^ (1 / 2 : ℝ)`. -/
theorem wassersteinEDist_one_le_sqrt_chiSqDiv
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) {c : ℝ} (hc : 0 ≤ c)
    (hmom : ∀ f : X → ℝ, LipschitzWith 1 f → ∫ x, f x ∂μ = 0 → ∀ lam : ℝ, 0 < lam →
      Integrable (fun x ↦ (lam * f x) ^ 2) μ ∧ ∫ x, (lam * f x) ^ 2 ∂μ ≤ (c * lam) ^ 2)
    {ν : Measure X} [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) :
    TauCeti.wassersteinEDist 1 μ ν ≤
      (ENNReal.ofReal (c ^ 2) * (chiSqDiv ν μ + 1)) ^ (1 / 2 : ℝ) := by
  by_cases hχ : chiSqDiv ν μ = ∞
  · have hmom2 : ∀ f : X → ℝ, LipschitzWith 1 f → ∫ x, f x ∂μ = 0 → ∀ lam : ℝ, 0 < lam →
        Integrable (fun x ↦ |lam * f x| ^ (2 : ℝ)) μ ∧
          ∫ x, |lam * f x| ^ (2 : ℝ) ∂μ ≤ (c * lam) ^ (2 : ℝ) := by
      intro f hf hf_mean lam hlam
      simpa only [Real.rpow_two, sq_abs] using hmom f hf hf_mean lam hlam
    have hgen := wassersteinEDist_one_le_of_forall_lipschitzWith_integral_rpow
      μ hμ one_lt_two hc hmom2 hνμ
    have h2 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    rw [h2, scaledHellingerIntegral_rhs_eq one_lt_two, hellingerIntegral_two_eq_chiSqDiv_add_one]
      at hgen
    refine hgen.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg c) (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hc]
  · have hf_L2 {f : X → ℝ} (hf : LipschitzWith 1 f) :
        MemLp (fun x ↦ f x - ∫ y, f y ∂μ) 2 μ ∧
          ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ ≤ c ^ 2 := by
      let g : X → ℝ := fun x ↦ f x - ∫ y, f y ∂μ
      have hg_lip : LipschitzWith 1 g := by
        simpa [g] using hf.sub (LipschitzWith.const (∫ y, f y ∂μ))
      have hg_mean : ∫ x, g x ∂μ = 0 := by
        rw [integral_sub (hμ.integrable_of_lipschitzWith hf) (integrable_const _)]
        simp
      obtain ⟨hg_int, hg_le⟩ := hmom g hg_lip hg_mean 1 zero_lt_one
      simp only [one_mul, mul_one] at hg_int hg_le
      exact ⟨(memLp_two_iff_integrable_sq hg_lip.continuous.aestronglyMeasurable).mpr hg_int, hg_le⟩
    have hν_mom : TauCeti.HasFiniteMoment 1 ν := by
      obtain ⟨x₀⟩ := μ.nonempty_of_neZero
      have hg_L2 := (hf_L2 (LipschitzWith.dist_right x₀)).1
      have hg_ν := integrable_of_memLp_two_of_chiSqDiv_ne_top hg_L2 hχ
      have hf_ν : Integrable (dist x₀) ν := by
        have hfeq : dist x₀ = fun x ↦ (dist x₀ x - ∫ y, dist x₀ y ∂μ) + ∫ y, dist x₀ y ∂μ := by
          ext x
          ring
        rw [hfeq]
        exact hg_ν.add (integrable_const _)
      exact TauCeti.hasFiniteMoment_def.mpr ⟨x₀, memLp_dist_iff_memLp_edist.1
        (memLp_one_iff_integrable.2 (hf_ν.congr (.of_forall fun y ↦ dist_comm x₀ y)))⟩
    rw [TauCeti.wassersteinEDist_one_eq_iSup hμ hν_mom]
    refine iSup₂_le fun f hf ↦ ?_
    obtain ⟨hg_L2, hg_le⟩ := hf_L2 hf
    have hg_ν := integrable_of_memLp_two_of_chiSqDiv_ne_top hg_L2 hχ
    have hcs := abs_integral_le_sqrt_integral_sq_mul_sqrt_one_add_chiSqDiv hg_L2 hχ
    have hdiff_eq : ∫ x, f x ∂μ - ∫ x, f x ∂ν = - ∫ x, (f x - ∫ y, f y ∂μ) ∂ν := by
      rw [integral_sub (hν_mom.integrable_of_lipschitzWith hf) (integrable_const _)]
      simp
    have hbound : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ c * √(1 + (chiSqDiv ν μ).toReal) := by
      calc ∫ x, f x ∂μ - ∫ x, f x ∂ν
          = - ∫ x, (f x - ∫ y, f y ∂μ) ∂ν := hdiff_eq
        _ ≤ |∫ x, (f x - ∫ y, f y ∂μ) ∂ν| := neg_le_abs _
        _ ≤ √(∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) * √(1 + (chiSqDiv ν μ).toReal) := hcs
        _ ≤ √(c ^ 2) * √(1 + (chiSqDiv ν μ).toReal) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hg_le) (Real.sqrt_nonneg _)
        _ = c * √(1 + (chiSqDiv ν μ).toReal) := by rw [Real.sqrt_sq hc]
    have hrhs_eq : ENNReal.ofReal (c * √(1 + (chiSqDiv ν μ).toReal)) =
        (ENNReal.ofReal (c ^ 2) * (chiSqDiv ν μ + 1)) ^ (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_mul hc, Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (add_nonneg zero_le_one ENNReal.toReal_nonneg)
          (by positivity),
        ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
        ENNReal.ofReal_one, ENNReal.ofReal_toReal hχ, add_comm 1 (chiSqDiv ν μ)]
      have hc_eq : ENNReal.ofReal c = ENNReal.ofReal (c ^ 2) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg c) (by positivity),
          ← Real.sqrt_eq_rpow, Real.sqrt_sq hc]
      rw [hc_eq, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact (ENNReal.ofReal_le_ofReal hbound).trans_eq hrhs_eq

/-- Factor-of-two `β = 2` (`χ²`) forward transportation-cost bound: under the hypotheses of
`wassersteinEDist_one_le_sqrt_chiSqDiv`,
`TauCeti.wassersteinEDist 1 μ ν ≤ (ENNReal.ofReal (c ^ 2 * 2) * (chiSqDiv ν μ + 1)) ^ (1 / 2 : ℝ)`.
-/
theorem wassersteinEDist_one_le_sqrt_two_mul_chiSqDiv
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) {c : ℝ} (hc : 0 ≤ c)
    (hmom : ∀ f : X → ℝ, LipschitzWith 1 f → ∫ x, f x ∂μ = 0 → ∀ lam : ℝ, 0 < lam →
      Integrable (fun x ↦ (lam * f x) ^ 2) μ ∧ ∫ x, (lam * f x) ^ 2 ∂μ ≤ (c * lam) ^ 2)
    {ν : Measure X} [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) :
    TauCeti.wassersteinEDist 1 μ ν ≤
      (ENNReal.ofReal (c ^ 2 * 2) * (chiSqDiv ν μ + 1)) ^ (1 / 2 : ℝ) := by
  refine (wassersteinEDist_one_le_sqrt_chiSqDiv μ hμ hc hmom hνμ).trans ?_
  gcongr
  nlinarith [sq_nonneg c]

/-- Real-valued factor-of-two `β = 2` (`χ²`) forward transportation-cost bound: under the
hypotheses of `wassersteinEDist_one_le_sqrt_chiSqDiv`, when `chiSqDiv ν μ ≠ ∞`,
`wassersteinDist 1 μ ν ≤ √(c ^ 2 * 2 * ((chiSqDiv ν μ).toReal + 1))`. -/
theorem wassersteinDist_one_le_sqrt_two_mul_chiSqDiv
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) {c : ℝ} (hc : 0 ≤ c)
    (hmom : ∀ f : X → ℝ, LipschitzWith 1 f → ∫ x, f x ∂μ = 0 → ∀ lam : ℝ, 0 < lam →
      Integrable (fun x ↦ (lam * f x) ^ 2) μ ∧ ∫ x, (lam * f x) ^ 2 ∂μ ≤ (c * lam) ^ 2)
    {ν : Measure X} [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) (hχ : chiSqDiv ν μ ≠ ∞) :
    wassersteinDist 1 μ ν ≤ √(c ^ 2 * 2 * ((chiSqDiv ν μ).toReal + 1)) := by
  have hED := wassersteinEDist_one_le_sqrt_two_mul_chiSqDiv μ hμ hc hmom hνμ
  have hrhs : (ENNReal.ofReal (c ^ 2 * 2) * (chiSqDiv ν μ + 1)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal √(c ^ 2 * 2 * ((chiSqDiv ν μ).toReal + 1)) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hχ]
    rw [← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
      ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg c) zero_le_two),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg c) zero_le_two)
        (add_nonneg ENNReal.toReal_nonneg zero_le_one)) (by positivity),
      ← Real.sqrt_eq_rpow]
  rw [hrhs] at hED
  rw [wassersteinDist_def]
  exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hED

/-- Full existential `β = 2` (`χ²`) transportation-cost equivalence: there exists `c ≥ 0` such
that `∫ x, (lam * f x) ^ 2 ∂μ ≤ (c * lam) ^ 2` for all centered `1`-Lipschitz `f` and `lam > 0`
if and only if there exists `c ≥ 0` such that `TauCeti.wassersteinEDist 1 μ ν` is at most
`(ENNReal.ofReal (c ^ 2 * 2) * (chiSqDiv ν μ + 1)) ^ (1 / 2 : ℝ)` for all probability measures
`ν ≪ μ`. -/
theorem exists_lipschitzWith_integral_sq_iff_exists_wassersteinEDist_le_chiSqDiv
    {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) :
    (∃ c ≥ 0, ∀ f : X → ℝ, LipschitzWith 1 f → ∫ x, f x ∂μ = 0 → ∀ lam : ℝ, 0 < lam →
        Integrable (fun x ↦ (lam * f x) ^ 2) μ ∧ ∫ x, (lam * f x) ^ 2 ∂μ ≤ (c * lam) ^ 2) ↔
      (∃ c ≥ 0, ∀ ν : Measure X, IsProbabilityMeasure ν → ν ≪ μ →
        TauCeti.wassersteinEDist 1 μ ν ≤
          (ENNReal.ofReal (c ^ 2 * 2) * (chiSqDiv ν μ + 1)) ^ (1 / 2 : ℝ)) := by
  refine ⟨fun ⟨c, hc, hmom⟩ ↦ ⟨c, hc, fun ν _ hνμ ↦
    wassersteinEDist_one_le_sqrt_two_mul_chiSqDiv μ hμ hc hmom hνμ⟩,
    fun ⟨c, hc, hW⟩ ↦ ?_⟩
  have h2 : (2 : ℝ) / ((2 : ℝ) - 1) = 2 := by norm_num
  have hW' : ∀ ν : Measure X, IsProbabilityMeasure ν → ν ≪ μ →
      hellingerIntegral ((2 : ℝ) / ((2 : ℝ) - 1)) ν μ ≠ ∞ →
      TauCeti.wassersteinEDist 1 μ ν ≤
        (ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1)) *
          ENNReal.ofReal (c * √2) ^ ((2 : ℝ) / ((2 : ℝ) - 1)) *
          scaledHellingerIntegral ((2 : ℝ) / ((2 : ℝ) - 1)) ν μ) ^
          (1 / ((2 : ℝ) / ((2 : ℝ) - 1))) := by
    intro ν hν hνμ _
    rw [h2, scaledHellingerIntegral_rhs_eq one_lt_two, hellingerIntegral_two_eq_chiSqDiv_add_one]
    refine (hW ν hν hνμ).trans_eq ?_
    have hbc : ENNReal.ofReal (c * √2) = ENNReal.ofReal (c ^ 2 * 2) ^ (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (sq_nonneg c) zero_le_two) (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    rw [hbc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine ⟨2 * c, mul_nonneg zero_le_two hc, fun f hf hf_mean lam hlam ↦ ?_⟩
  obtain ⟨hint, hle⟩ := integral_rpow_le_two_mul_of_forall_wassersteinEDist_le
    μ hμ one_lt_two (mul_nonneg hc (Real.sqrt_nonneg 2)) hW' hf hf_mean hlam
  have hsq_eq : (fun x ↦ |lam * f x| ^ (2 : ℝ)) = fun x ↦ (lam * f x) ^ 2 := by
    ext x
    rw [Real.rpow_two, sq_abs]
  rw [hsq_eq] at hint hle
  refine ⟨hint, hle.trans_eq ?_⟩
  rw [Real.rpow_two, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  ring

private lemma integral_rademacherMeasure {φ : ℝ → ℝ} (hφ : StronglyMeasurable φ) :
    ∫ x, φ x ∂rademacherMeasure = (φ 1 + φ (-1)) / 2 := by
  have h1 : Integrable φ ((2⁻¹ : ℝ≥0) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.coe_ne_top
  have h2 : Integrable φ ((2⁻¹ : ℝ≥0) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.coe_ne_top
  rw [rademacherMeasure_def, integral_add_measure h1 h2,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac' φ 1 hφ, integral_dirac' φ (-1) hφ,
    NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
    NNReal.coe_inv, NNReal.coe_ofNat]
  ring

/-- Concrete non-vacuous witness and converse sharpness calibration on `rademacherMeasure`:
`rademacherMeasure` has `W₁(rademacherMeasure, δ₁) = 1`, `chiSqDiv δ₁ rademacherMeasure = 1`,
and satisfies `W₁(rademacherMeasure, ν) ≤ √(c² * (χ²(ν ‖ rademacherMeasure) + 1))` with
`c = 1 / √2`, while the identity `f(x) = x` attains `∫ f² d(rademacherMeasure) = 1 = 2 * c²`. -/
theorem exists_rademacherMeasure_chiSqDiv_sharp_witness :
    let c : ℝ := 1 / √2
    0 < c ∧
      TauCeti.wassersteinEDist 1 rademacherMeasure (Measure.dirac 1) =
        (ENNReal.ofReal (c ^ 2) * (chiSqDiv (Measure.dirac 1) rademacherMeasure + 1)) ^
          (1 / 2 : ℝ) ∧
      LipschitzWith 1 (id : ℝ → ℝ) ∧
      ∫ x, (id x) ∂rademacherMeasure = 0 ∧
      ∫ x, (id x) ^ 2 ∂rademacherMeasure = 2 * c ^ 2 := by
  let c : ℝ := 1 / √2
  have hc_pos : 0 < c := one_div_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  have hc_sq : c ^ 2 = 1 / 2 := by
    dsimp [c]
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hw : TauCeti.wassersteinEDist 1 rademacherMeasure (Measure.dirac 1) = 1 := by
    rw [wassersteinEDist_comm_raw]
    exact wassersteinEDist_one_dirac_one_rademacherMeasure
  have hchi : chiSqDiv (Measure.dirac 1) rademacherMeasure = 1 := by
    let dens : ℝ → ℝ≥0∞ := ({(1 : ℝ)} : Set ℝ).indicator (fun _ ↦ 2)
    have hdens_meas : Measurable dens := measurable_const.indicator (measurableSet_singleton 1)
    have hdirac_eq : Measure.dirac (1 : ℝ) = rademacherMeasure.withDensity dens := by
      ext s hs
      rw [withDensity_apply _ hs, ← lintegral_indicator hs, rademacherMeasure_def,
        lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ (hdens_meas.indicator hs),
        lintegral_dirac' _ (hdens_meas.indicator hs)]
      have hne : (-1 : ℝ) ≠ 1 := by norm_num
      have hdens_neg1 : s.indicator dens (-1) = 0 := by
        by_cases hm : (-1 : ℝ) ∈ s <;> simp [dens, hm, hne]
      rw [hdens_neg1, smul_zero, add_zero, ENNReal.smul_def, smul_eq_mul,
        ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
      by_cases h1s : (1 : ℝ) ∈ s
      · have hdens1 : s.indicator dens 1 = 2 := by simp [dens, h1s]
        rw [hdens1, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          Measure.dirac_apply' _ hs, Set.indicator_of_mem h1s, Pi.one_apply]
      · have hdens1 : s.indicator dens 1 = 0 := by simp [h1s]
        rw [hdens1, mul_zero, Measure.dirac_apply' _ hs, Set.indicator_of_notMem h1s]
    have hH2 : hellingerIntegral 2 (Measure.dirac 1) rademacherMeasure = 2 := by
      rw [hdirac_eq, hellingerIntegral_withDensity hdens_meas.aemeasurable zero_lt_two,
        rademacherMeasure_def, lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure, lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop)]
      have hne : (-1 : ℝ) ≠ 1 := by norm_num
      have hd1 : dens 1 ^ (2 : ℝ) = 4 := by norm_num [dens]
      have hdn1 : dens (-1) ^ (2 : ℝ) = 0 := by simp [dens, hne]
      rw [hd1, hdn1, smul_zero, add_zero, ENNReal.smul_def, smul_eq_mul,
        ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
        show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [hellingerIntegral_two_eq_chiSqDiv_add_one] at hH2
    have h2 : (1 : ℝ≥0∞) + 1 = 2 := one_add_one_eq_two
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (hH2.trans h2.symm)
  have hrhs : (ENNReal.ofReal (c ^ 2) * (chiSqDiv (Measure.dirac 1) rademacherMeasure + 1)) ^
      (1 / 2 : ℝ) = 1 := by
    rw [hc_sq, hchi, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.one_rpow]
  have hmean : ∫ x, (id x) ∂rademacherMeasure = 0 := by
    rw [integral_rademacherMeasure continuous_id.stronglyMeasurable]
    norm_num
  have hsq : ∫ x, (id x) ^ 2 ∂rademacherMeasure = 2 * c ^ 2 := by
    have hsq_cont : Continuous (fun x : ℝ ↦ (id x) ^ 2) := continuous_id.pow 2
    rw [hc_sq, integral_rademacherMeasure hsq_cont.stronglyMeasurable]
    norm_num
  exact ⟨hc_pos, hw.trans hrhs.symm, LipschitzWith.id, hmean, hsq⟩

end HellingerAndChiSq

end Papers.arxiv_2202_03956

end
