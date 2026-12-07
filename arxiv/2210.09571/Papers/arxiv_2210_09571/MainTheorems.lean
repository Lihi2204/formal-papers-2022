module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "On Relations Between
   Tight Bounds for Symmetric $f$-Divergences and Binary Divergences", arXiv:2210.09571 (v2),
   https://arxiv.org/abs/2210.09571. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09571.BinaryAnalysis

import Mathlib.Analysis.Convex.Integral

/-!
# Main Lower Bounds and Tightness Theorems (Lemmas 2–3, Theorems 1–2, Remark 1)

Formalizes Section 3 (`Main results`) and Section 3.1 (`Proofs`) of Tomohiro Nishiyama,
*On Relations Between Tight Bounds for Symmetric $f$-Divergences and Binary Divergences*
(`arXiv:2210.09571v2`):

* `sedrakyan_integral`, `sedrakyan_integral_eq_iff`: Lemma 2 (Eq. (20), lines 232–248),
  integral Sedrakyan's inequality `∫ u^2 / v dμ ≥ (∫ u dμ)^2 / ∫ v dμ` and its proportionality
  equality condition.
* `lemma3Measure_mem_momentConstraintSet`, `symmFDiv_lemma3Measure`: Lemma 3 (lines 250–257),
  proving `(R_r, R_r†) ∈ 𝒫[m_P, σ; m_Q, σ]` and `D_f^{sym}(R_r, R_r†) = g(r)`.
* `symmFDiv_ge_binaryFDiv_sqrt_triangularDisc`, `symmFDiv_binaryMeasure_sqrt_eq`,
  `sInf_symmFDiv_eq_binaryFDiv_sqrt`: Theorem 1 (Eq. (8), Eqs. (22)–(25)), the
  tight lower bound `D_f^{sym}(P, Q) ≥ g(√Δ(P, Q))` under non-decreasing `g'(t) / t` and its
  attainment by `(R_{√d}, R_{√d}†)`.
* `symmFDiv_ge_binaryFDiv_tvDist`, `symmFDiv_binaryMeasure_tvDist_eq`,
  `sInf_symmFDiv_eq_binaryFDiv_tvDist`: Remark 1 (line 286), the tight total variation lower
  bound `D_f^{sym}(P, Q) ≥ g(TV(P, Q))` for arbitrary convex generators `f` and its attainment
  and exact infimum by `(R_t, R_t†)`.
* `symmFDiv_ge_binaryFDiv_momentParamS`, `sInf_symmFDiv_momentConstraintSet_ge`,
  `sInf_symmFDiv_momentConstraintSet_eq_of_eq_var`: Theorem 2 (Eqs. (9)–(13), Eq. (26)),
  the moment-constrained lower bound `D_f^{sym}(P, Q) ≥ g(s)` and equal-variance
  tightness `min_{(P,Q) ∈ 𝒫[m_P, σ; m_Q, σ]} D_f^{sym}(P, Q) = g(r)`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_09571

/-! ### Lemma 2: Integral Sedrakyan's inequality and equality characterization -/

section Sedrakyan

variable {α : Type*} [MeasurableSpace α]

/-- **Lemma 2 (Eq. (20))**: Sedrakyan's inequality in integral form: for
`v(x) > 0` everywhere with `0 < ∫ x, v x ∂μ`,
`(∫ x, u x ∂μ) ^ 2 / ∫ x, v x ∂μ ≤ ∫ x, u x ^ 2 / v x ∂μ`. -/
theorem sedrakyan_integral {μ : Measure α} {u v : α → ℝ}
    (hv_pos : ∀ x, 0 < v x) (hu : Integrable u μ) (hv : Integrable v μ)
    (huv : Integrable (fun x ↦ u x ^ 2 / v x) μ) (hv_int_pos : 0 < ∫ x, v x ∂μ) :
    (∫ x, u x ∂μ) ^ 2 / ∫ x, v x ∂μ ≤ ∫ x, u x ^ 2 / v x ∂μ := by
  set c : ℝ := (∫ x, u x ∂μ) / ∫ x, v x ∂μ
  have hpt : ∀ x, 0 ≤ u x ^ 2 / v x - 2 * c * u x + c ^ 2 * v x := by
    intro x
    have hvx : 0 < v x := hv_pos x
    have hid : (u x - c * v x) ^ 2 / v x = u x ^ 2 / v x - 2 * c * u x + c ^ 2 * v x := by
      field_simp [hvx.ne']; ring
    rw [← hid]
    exact div_nonneg (sq_nonneg _) hvx.le
  have hint : 0 ≤ ∫ x, (u x ^ 2 / v x - 2 * c * u x + c ^ 2 * v x) ∂μ :=
    integral_nonneg hpt
  have hlin : ∫ x, (u x ^ 2 / v x - 2 * c * u x + c ^ 2 * v x) ∂μ =
      (∫ x, u x ^ 2 / v x ∂μ) - 2 * c * (∫ x, u x ∂μ) + c ^ 2 * (∫ x, v x ∂μ) := by
    rw [integral_add (f := fun x ↦ u x ^ 2 / v x - 2 * c * u x) (g := fun x ↦ c ^ 2 * v x)
        (huv.sub (hu.const_mul (2 * c))) (hv.const_mul (c ^ 2)),
      integral_sub (f := fun x ↦ u x ^ 2 / v x) (g := fun x ↦ 2 * c * u x)
        huv (hu.const_mul (2 * c)),
      integral_const_mul, integral_const_mul]
  rw [hlin] at hint
  have hquad : 2 * c * (∫ x, u x ∂μ) - c ^ 2 * (∫ x, v x ∂μ) =
      (∫ x, u x ∂μ) ^ 2 / ∫ x, v x ∂μ := by
    dsimp [c]
    field_simp [hv_int_pos.ne']; ring
  linarith

/-- **Equality characterization in Lemma 2 (Eq. (21))**: equality holds in
Sedrakyan's inequality if and only if `u =ᵐ[μ] fun x ↦ c * v x` for some constant `c : ℝ`. -/
theorem sedrakyan_integral_eq_iff {μ : Measure α} {u v : α → ℝ}
    (hv_pos : ∀ x, 0 < v x) (hu : Integrable u μ) (hv : Integrable v μ)
    (huv : Integrable (fun x ↦ u x ^ 2 / v x) μ) (hv_int_pos : 0 < ∫ x, v x ∂μ) :
    (∫ x, u x ∂μ) ^ 2 / ∫ x, v x ∂μ = ∫ x, u x ^ 2 / v x ∂μ ↔
      ∃ c : ℝ, u =ᵐ[μ] fun x ↦ c * v x := by
  constructor
  · intro heq
    set c : ℝ := (∫ x, u x ∂μ) / ∫ x, v x ∂μ
    refine ⟨c, ?_⟩
    have hpt_nn : ∀ x, 0 ≤ (u x - c * v x) ^ 2 / v x := fun x ↦
      div_nonneg (sq_nonneg _) (hv_pos x).le
    have hpt_eq : (fun x ↦ (u x - c * v x) ^ 2 / v x) =
        fun x ↦ u x ^ 2 / v x - 2 * c * u x + c ^ 2 * v x := by
      ext x
      have hvx : 0 < v x := hv_pos x
      field_simp [hvx.ne']; ring
    have hint_f : Integrable (fun x ↦ (u x - c * v x) ^ 2 / v x) μ := by
      rw [hpt_eq]
      exact (huv.sub (hu.const_mul (2 * c))).add (hv.const_mul (c ^ 2))
    have hint_zero : ∫ x, (u x - c * v x) ^ 2 / v x ∂μ = 0 := by
      rw [hpt_eq,
        integral_add (f := fun x ↦ u x ^ 2 / v x - 2 * c * u x) (g := fun x ↦ c ^ 2 * v x)
          (huv.sub (hu.const_mul (2 * c))) (hv.const_mul (c ^ 2)),
        integral_sub (f := fun x ↦ u x ^ 2 / v x) (g := fun x ↦ 2 * c * u x)
          huv (hu.const_mul (2 * c)),
        integral_const_mul, integral_const_mul]
      have hquad : 2 * c * (∫ x, u x ∂μ) - c ^ 2 * (∫ x, v x ∂μ) =
          (∫ x, u x ∂μ) ^ 2 / ∫ x, v x ∂μ := by
        dsimp [c]
        field_simp [hv_int_pos.ne']; ring
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg hpt_nn hint_f).mp hint_zero
    filter_upwards [hae] with x hx
    have hvx : 0 < v x := hv_pos x
    have hsq0 : (u x - c * v x) ^ 2 = 0 := (div_eq_zero_iff.mp hx).resolve_right hvx.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro ⟨c, hc⟩
    have hu_int : ∫ x, u x ∂μ = c * ∫ x, v x ∂μ := by
      rw [integral_congr_ae hc, integral_const_mul]
    have huv_ae : (fun x ↦ u x ^ 2 / v x) =ᵐ[μ] fun x ↦ c ^ 2 * v x := by
      filter_upwards [hc] with x hx
      rw [hx]
      have hvx : 0 < v x := hv_pos x
      field_simp [hvx.ne']
    have huv_int : ∫ x, u x ^ 2 / v x ∂μ = c ^ 2 * ∫ x, v x ∂μ := by
      rw [integral_congr_ae huv_ae, integral_const_mul]
    rw [hu_int, huv_int]
    field_simp [hv_int_pos.ne']

end Sedrakyan

/-! ### Lemma 3: Two-point equal-variance witness `(R_r, R_r†) ∈ 𝒫[m_P, σ; m_Q, σ]` -/

section Lemma3Witness

private lemma memLp_two_bernoulliMeasure (x y : ℝ) (p : unitInterval) :
    MemLp id 2 (bernoulliMeasure x y p) := by
  refine MemLp.of_bound aestronglyMeasurable_id (max |x| |y|) ?_
  rw [ae_iff]
  have hsub : {z : ℝ | ¬ ‖id z‖ ≤ max |x| |y|} ⊆ ({x, y} : Set ℝ)ᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz ⊢
    refine ⟨fun hzx ↦ hz ?_, fun hzy ↦ hz ?_⟩
    · rw [hzx, id_eq, Real.norm_eq_abs]; exact le_max_left _ _
    · rw [hzy, id_eq, Real.norm_eq_abs]; exact le_max_right _ _
  refine measure_mono_null hsub ?_
  rw [bernoulliMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' x (by simp), Measure.dirac_apply' y (by simp)]
  simp

private lemma variance_bernoulliMeasure (x y : ℝ) (p : unitInterval) :
    variance id (bernoulliMeasure x y p) =
      (p : ℝ) * (1 - (p : ℝ)) * (x - y) ^ 2 := by
  have hmem : MemLp id 2 (bernoulliMeasure x y p) := memLp_two_bernoulliMeasure x y p
  rw [variance_eq_integral hmem.aemeasurable, integral_bernoulliMeasure]
  simp only [id_eq]
  rw [integral_bernoulliMeasure]
  ring

/-- **Lemma 3 (lines 250–257)**: the two-point Bernoulli pair
`(lemma3MeasureLeft mP σ mQ, lemma3MeasureRight mP σ mQ)` belongs to
`momentConstraintSet mP σ mQ σ`. -/
theorem lemma3Measure_mem_momentConstraintSet (mP σ mQ : ℝ) :
    (lemma3MeasureLeft mP σ mQ, lemma3MeasureRight mP σ mQ) ∈
      momentConstraintSet mP σ mQ σ := by
  rw [mem_momentConstraintSet]
  set a : ℝ := mP - mQ
  set mid : ℝ := (mP + mQ) / 2
  set sgn : ℝ := signWithOne a
  set rad : ℝ := Real.sqrt (4 * σ ^ 2 + a ^ 2)
  set x : ℝ := rad / 2
  set r : ℝ := momentParamR mP σ mQ
  have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [r]; rw [← momentParamS_eq_momentParamR]
    exact ⟨momentParamS_nonneg mP σ mQ σ, momentParamS_le_one mP σ mQ σ⟩
  have hrad_sq : rad ^ 2 = 4 * σ ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hrx : r * rad = |a| := by
    dsimp [r, rad, a]
    rw [momentParamR_def]
    rcases (show 0 ≤ 4 * σ ^ 2 + (mP - mQ) ^ 2 by positivity).eq_or_lt with h0 | hpos
    · have ha0 : mP - mQ = 0 := by nlinarith [sq_nonneg σ, sq_nonneg (mP - mQ)]
      simp [ha0]
    · exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'
  have hrxs : r * x * sgn = a / 2 := by
    calc r * x * sgn = (r * rad) * sgn / 2 := by dsimp [x]; ring
      _ = (|a| * sgn) / 2 := by rw [hrx]
      _ = (sgn * |a|) / 2 := by ring
      _ = a / 2 := by rw [signWithOne_mul_abs]
  have hleft_pt : lemma3SupportLeft mP σ mQ = -x * sgn + mid := lemma3SupportLeft_def mP σ mQ
  have hright_pt : lemma3SupportRight mP σ mQ = x * sgn + mid := lemma3SupportRight_def mP σ mQ
  refine ⟨inferInstance, inferInstance,
    by rw [lemma3MeasureLeft_def]; exact memLp_two_bernoulliMeasure _ _ _,
    by rw [lemma3MeasureRight_def]; exact memLp_two_bernoulliMeasure _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [lemma3MeasureLeft_def, integral_bernoulliMeasure, binaryWeightLeft_coe_of_mem_Icc hr_mem,
      hleft_pt, hright_pt, smul_eq_mul, smul_eq_mul]
    have hlin : ((1 - r) / 2) * (-x * sgn + mid) + (1 - (1 - r) / 2) * (x * sgn + mid) =
        r * x * sgn + mid := by ring
    rw [hlin, hrxs]
    dsimp [a, mid]; ring
  · rw [lemma3MeasureRight_def, integral_bernoulliMeasure,
      binaryWeightRight_coe_of_mem_Icc hr_mem, hleft_pt, hright_pt, smul_eq_mul, smul_eq_mul]
    have hlin : ((1 + r) / 2) * (-x * sgn + mid) + (1 - (1 + r) / 2) * (x * sgn + mid) =
        -(r * x * sgn) + mid := by ring
    rw [hlin, hrxs]
    dsimp [a, mid]; ring
  · rw [lemma3MeasureLeft_def, variance_bernoulliMeasure, binaryWeightLeft_coe_of_mem_Icc hr_mem,
      hleft_pt, hright_pt]
    have hdiff : (-x * sgn + mid) - (x * sgn + mid) = -rad * sgn := by
      dsimp [x]; ring
    rw [hdiff]
    have hvar : ((1 - r) / 2) * (1 - (1 - r) / 2) * (-rad * sgn) ^ 2 =
        ((1 - r ^ 2) * rad ^ 2 / 4) * sgn ^ 2 := by ring
    rw [hvar, signWithOne_sq, mul_one]
    have hsub : (1 - r ^ 2) * rad ^ 2 = rad ^ 2 - (r * rad) ^ 2 := by ring
    rw [hsub, hrx, hrad_sq, sq_abs]
    ring
  · rw [lemma3MeasureRight_def, variance_bernoulliMeasure,
      binaryWeightRight_coe_of_mem_Icc hr_mem, hleft_pt, hright_pt]
    have hdiff : (-x * sgn + mid) - (x * sgn + mid) = -rad * sgn := by
      dsimp [x]; ring
    rw [hdiff]
    have hvar : ((1 + r) / 2) * (1 - (1 + r) / 2) * (-rad * sgn) ^ 2 =
        ((1 - r ^ 2) * rad ^ 2 / 4) * sgn ^ 2 := by ring
    rw [hvar, signWithOne_sq, mul_one]
    have hsub : (1 - r ^ 2) * rad ^ 2 = rad ^ 2 - (r * rad) ^ 2 := by ring
    rw [hsub, hrx, hrad_sq, sq_abs]
    ring

private lemma map_bool_ac_and_rnDeriv {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (φ : Bool → α) (hφ_inj : Function.Injective φ) (μ : Measure Bool) :
    μ.map φ ≪ Measure.count.map φ ∧
      ∀ b : Bool, (μ.map φ).rnDeriv (Measure.count.map φ) (φ b) = μ {b} := by
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hpre (b : Bool) : φ ⁻¹' {φ b} = {b} := by
    ext b'; simp only [mem_preimage, mem_singleton_iff]; exact hφ_inj.eq_iff
  have hξb (b : Bool) : (Measure.count.map φ) {φ b} = 1 := by
    rw [Measure.map_apply hφ_meas (measurableSet_singleton _), hpre b, Measure.count_singleton]
  have hmapb (b : Bool) : (μ.map φ) {φ b} = μ {b} := by
    rw [Measure.map_apply hφ_meas (measurableSet_singleton _), hpre b]
  refine ⟨Measure.AbsolutelyContinuous.mk fun s hs hξs ↦ ?_, fun b ↦ ?_⟩
  · rw [Measure.map_apply hφ_meas hs] at hξs ⊢
    have hemp : φ ⁻¹' s = ∅ := by
      by_contra hne_s
      obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hne_s
      have h1 : (1 : ℝ≥0∞) ≤ Measure.count (φ ⁻¹' s) :=
        (Measure.count_singleton b).symm.trans_le (measure_mono (singleton_subset_iff.mpr hb))
      exact one_ne_zero (le_antisymm (h1.trans_eq hξs) bot_le)
    simp [hemp]
  · rw [Measure.rnDeriv_eq_measure_singleton_div (by rw [hξb]; exact one_ne_zero)
      (by rw [hξb]; exact ENNReal.one_ne_top), hmapb, hξb, div_one]

private lemma perspectiveFDiv_map_bool_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (φ : Bool → α) (hφ_inj : Function.Injective φ) (μ ν : Measure Bool)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    perspectiveFDiv f (μ.map φ) (ν.map φ) = perspectiveFDiv f μ ν := by
  have hφ_meas : Measurable φ := measurable_of_countable φ
  set ξ : Measure α := Measure.count.map φ
  have hξ_fin : IsFiniteMeasure ξ := Measure.isFiniteMeasure_map Measure.count φ
  have hμ := map_bool_ac_and_rnDeriv φ hφ_inj μ
  have hν := map_bool_ac_and_rnDeriv φ hφ_inj ν
  set a := fDivSubgrad f
  have ha : ∀ u > 0, a * (u - 1) ≤ f u := fun u hu ↦ fDivSubgrad_spec hf hf1 hu
  rw [perspectiveFDiv_eq_lintegral_of_subgrad hf hf1 ha
      (by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ,
        measure_univ, measure_univ]) hμ.1 hν.1,
    lintegral_map (measurable_perspectiveFDivIntegrand hf a
      ((μ.map φ).measurable_rnDeriv ξ).ennreal_toReal
      ((ν.map φ).measurable_rnDeriv ξ).ennreal_toReal) hφ_meas,
    lintegral_fintype,
    perspectiveFDiv_fintype_of_subgrad hf hf1 ha μ ν (by rw [measure_univ, measure_univ])]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Measure.count_singleton, mul_one, hμ.2 b, hν.2 b]
  rfl

/-- The symmetric $f$-divergence of `(lemma3MeasureLeft mP σ mQ, lemma3MeasureRight mP σ mQ)`
equals `binaryFDiv f (momentParamR mP σ mQ)` (eq. 295). -/
theorem symmFDiv_lemma3Measure {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (mP σ mQ : ℝ) :
    symmFDiv f (lemma3MeasureLeft mP σ mQ) (lemma3MeasureRight mP σ mQ) =
      binaryFDiv f (momentParamR mP σ mQ) := by
  set r := momentParamR mP σ mQ
  by_cases hdeg : σ = 0 ∧ mP = mQ
  · rcases hdeg with ⟨rfl, rfl⟩
    have hr0 : r = 0 := by simp [r, momentParamR_def]
    have hsup := lemma3SupportLeft_def mP 0 mP
    have hsup' := lemma3SupportRight_def mP 0 mP
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, Real.sqrt_zero, zero_div, neg_zero, zero_mul, add_self_div_two] at hsup hsup'
    have hl : lemma3MeasureLeft mP 0 mP = Measure.dirac mP := by
      refine Measure.ext fun s _ ↦ ?_
      rw [lemma3MeasureLeft_def, hsup, hsup', bernoulliMeasure_def, zero_add, add_apply,
        smul_apply, smul_apply, ← add_smul,
        show (unitInterval.toNNReal (binaryWeightLeft (momentParamR mP 0 mP))) +
          (unitInterval.toNNReal (unitInterval.symm (binaryWeightLeft (momentParamR mP 0 mP)))) = 1
          from Subtype.ext (by simp),
        one_smul]
    have hr : lemma3MeasureRight mP 0 mP = Measure.dirac mP := by
      refine Measure.ext fun s _ ↦ ?_
      rw [lemma3MeasureRight_def, hsup, hsup', bernoulliMeasure_def, zero_add, add_apply,
        smul_apply, smul_apply, ← add_smul,
        show (unitInterval.toNNReal (binaryWeightRight (momentParamR mP 0 mP))) +
          (unitInterval.toNNReal (unitInterval.symm (binaryWeightRight (momentParamR mP 0 mP)))) =
          1 from Subtype.ext (by simp),
        one_smul]
    rw [hl, hr, hr0, symmFDiv_self hf1, binaryFDiv_zero hf1]
  · have hpos : 0 < 4 * σ ^ 2 + (mP - mQ) ^ 2 := by
      by_cases hσ : σ = 0
      · have hm : mP - mQ ≠ 0 := sub_ne_zero.mpr fun h ↦ hdeg ⟨hσ, h⟩
        positivity
      · positivity
    have hrad_pos : 0 < Real.sqrt (4 * σ ^ 2 + (mP - mQ) ^ 2) := Real.sqrt_pos.mpr hpos
    have hne : lemma3SupportLeft mP σ mQ ≠ lemma3SupportRight mP σ mQ := by
      intro heq
      have hdiff : lemma3SupportRight mP σ mQ - lemma3SupportLeft mP σ mQ =
          Real.sqrt (4 * σ ^ 2 + (mP - mQ) ^ 2) * signWithOne (mP - mQ) := by
        rw [lemma3SupportRight_def, lemma3SupportLeft_def]; ring
      rw [heq, sub_self] at hdiff
      have hsq := congrArg (· ^ 2) hdiff.symm
      rw [mul_pow, signWithOne_sq, mul_one, zero_pow two_ne_zero] at hsq
      exact hrad_pos.ne' (sq_eq_zero_iff.mp hsq)
    let φ : Bool → ℝ := fun b ↦ bif b then lemma3SupportLeft mP σ mQ else lemma3SupportRight mP σ mQ
    have hφ_inj : Function.Injective φ := by
      intro b₁ b₂ hb
      cases b₁ <;> cases b₂ <;> simp only [φ, Bool.cond_true, Bool.cond_false] at hb
      · rfl
      · exact False.elim (hne hb.symm)
      · exact False.elim (hne hb)
      · rfl
    have hmapL : (binaryMeasureLeft r).map φ = lemma3MeasureLeft mP σ mQ := by
      rw [binaryMeasureLeft_def, lemma3MeasureLeft_def,
        map_bernoulliMeasure true false φ (binaryWeightLeft r)]
      rfl
    have hmapR : (binaryMeasureRight r).map φ = lemma3MeasureRight mP σ mQ := by
      rw [binaryMeasureRight_def, lemma3MeasureRight_def,
        map_bernoulliMeasure true false φ (binaryWeightRight r)]
      rfl
    have hpres (μ ν : Measure Bool) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
        perspectiveFDiv f (μ.map φ) (ν.map φ) = perspectiveFDiv f μ ν :=
      perspectiveFDiv_map_bool_eq hf hf1 φ hφ_inj μ ν
    rw [← hmapL, ← hmapR, symmFDiv_def, hpres, hpres, ← symmFDiv_def,
      symmFDiv_binaryMeasure hf hf1]

end Lemma3Witness

/-! ### Theorem 1 (eqs. 155–158), Remark 1 (eq. 286), and Theorem 2 (eqs. 166–185) -/

section MainTheoremsSection

variable {α : Type*} [MeasurableSpace α]

private lemma symm_perspectiveFDivIntegrand_eq_binaryFDiv {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 2) :
    (perspectiveFDivIntegrand f (fDivSubgrad f) p q +
        perspectiveFDivIntegrand f (fDivSubgrad f) q p) / 2 =
      binaryFDiv f (|p - q| / 2) := by
  set a := fDivSubgrad f
  have ha : ∀ u > 0, a * (u - 1) ≤ f u := fun u hu ↦ fDivSubgrad_spec hf hf1 hu
  set t := |p - q| / 2
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [t]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one zero_lt_two, abs_le]
    constructor <;> linarith
  have heval : binaryFDiv f t =
      (perspectiveFDivIntegrand f a ((1 - t) / 2) ((1 + t) / 2) +
        perspectiveFDivIntegrand f a ((1 + t) / 2) ((1 - t) / 2)) := by
    rw [binaryFDiv_def, perspectiveFDiv_fintype_of_subgrad hf hf1 ha _ _
        (by rw [measure_univ, measure_univ]),
      Fintype.sum_bool, binaryMeasureLeft_real_true ht_mem, binaryMeasureLeft_real_false ht_mem,
      binaryMeasureRight_real_true ht_mem, binaryMeasureRight_real_false ht_mem]
  have hhalf_eq : (perspectiveFDivIntegrand f a p q + perspectiveFDivIntegrand f a q p) / 2 =
      perspectiveFDivIntegrand f a (p / 2) (q / 2) +
        perspectiveFDivIntegrand f a (q / 2) (p / 2) := by
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num
    rw [div_eq_mul_inv, mul_comm, h2, mul_add,
      ← perspectiveFDivIntegrand_smul f a (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← perspectiveFDivIntegrand_smul f a (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1 <;> congr 1 <;> ring
  rw [hhalf_eq, heval]
  rcases le_total q p with hqp | hpq'
  · have ht_val : t = (p - q) / 2 := by dsimp [t]; rw [abs_of_nonneg (sub_nonneg.mpr hqp)]
    have h1 : (1 - t) / 2 = q / 2 := by rw [ht_val]; linarith
    have h2 : (1 + t) / 2 = p / 2 := by rw [ht_val]; linarith
    rw [h1, h2, add_comm]
  · have ht_val : t = (q - p) / 2 := by
      dsimp [t]; rw [abs_of_nonpos (sub_nonpos.mpr hpq'), neg_sub]
    have h1 : (1 - t) / 2 = p / 2 := by rw [ht_val]; linarith
    have h2 : (1 + t) / 2 = q / 2 := by rw [ht_val]; linarith
    rw [h1, h2]

private lemma half_sum_ac_left (P Q : Measure α) :
    P ≪ (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q :=
  Measure.AbsolutelyContinuous.mk fun s _ hξs ↦ by
    simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, add_eq_zero,
      mul_eq_zero] at hξs
    exact hξs.1.resolve_left (by simp)

private lemma half_sum_ac_right (P Q : Measure α) :
    Q ≪ (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q :=
  Measure.AbsolutelyContinuous.mk fun s _ hξs ↦ by
    simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, add_eq_zero,
      mul_eq_zero] at hξs
    exact hξs.2.resolve_left (by simp)

private lemma half_sum_rnDeriv_add_ae (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    let ξ : Measure α := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q
    ∀ᵐ x ∂ξ, (P.rnDeriv ξ x).toReal + (Q.rnDeriv ξ x).toReal = 2 := by
  dsimp only
  set ξ : Measure α := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q
  have h1 := ξ.rnDeriv_self
  have h2 := Measure.rnDeriv_add' ((2⁻¹ : ℝ≥0) • P) ((2⁻¹ : ℝ≥0) • Q) ξ
  have h3 := Measure.rnDeriv_smul_left' P ξ (2⁻¹ : ℝ≥0)
  have h4 := Measure.rnDeriv_smul_left' Q ξ (2⁻¹ : ℝ≥0)
  filter_upwards [h1, h2, h3, h4, P.rnDeriv_ne_top ξ, Q.rnDeriv_ne_top ξ] with
    x hx1 hx2 hx3 hx4 hP hQ
  have hsum : (2⁻¹ : ℝ≥0) * P.rnDeriv ξ x + (2⁻¹ : ℝ≥0) * Q.rnDeriv ξ x = 1 := by
    have h : (1 : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) • P).rnDeriv ξ x + ((2⁻¹ : ℝ≥0) • Q).rnDeriv ξ x :=
      hx1.symm.trans hx2
    rw [hx3, hx4, Pi.smul_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul,
      ENNReal.smul_def, smul_eq_mul] at h
    exact h.symm
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hP)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hQ),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_inv two_ne_zero,
    ENNReal.toReal_inv, ENNReal.coe_toReal, NNReal.coe_ofNat, ENNReal.toReal_one] at hreal
  linarith

private lemma half_sum_isProbabilityMeasure (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
    ENNReal.coe_inv two_ne_zero]
  exact ENNReal.inv_two_add_inv_two

private lemma symmFDiv_eq_lintegral_binaryFDiv {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    let ξ : Measure α := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q
    symmFDiv f P Q =
      ∫⁻ x, binaryFDiv f (|((P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal)| / 2) ∂ξ := by
  dsimp only
  set ξ : Measure α := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q
  have hξ_prob : IsProbabilityMeasure ξ := half_sum_isProbabilityMeasure P Q
  set a := fDivSubgrad f
  have ha : ∀ u > 0, a * (u - 1) ≤ f u := fun u hu ↦ fDivSubgrad_spec hf hf1 hu
  rw [symmFDiv_def,
    perspectiveFDiv_eq_lintegral_of_subgrad hf hf1 ha (by rw [measure_univ, measure_univ])
      (half_sum_ac_left P Q) (half_sum_ac_right P Q),
    perspectiveFDiv_eq_lintegral_of_subgrad hf hf1 ha (by rw [measure_univ, measure_univ])
      (half_sum_ac_right P Q) (half_sum_ac_left P Q)]
  change ((∫⁻ x, perspectiveFDivIntegrand f a (P.rnDeriv ξ x).toReal (Q.rnDeriv ξ x).toReal ∂ξ) +
    ∫⁻ x, perspectiveFDivIntegrand f a (Q.rnDeriv ξ x).toReal (P.rnDeriv ξ x).toReal ∂ξ) / 2 = _
  have hm1 := measurable_perspectiveFDivIntegrand hf a
    (P.measurable_rnDeriv ξ).ennreal_toReal (Q.measurable_rnDeriv ξ).ennreal_toReal
  have hm2 := measurable_perspectiveFDivIntegrand hf a
    (Q.measurable_rnDeriv ξ).ennreal_toReal (P.measurable_rnDeriv ξ).ennreal_toReal
  have hm12 : Measurable fun x ↦
      perspectiveFDivIntegrand f a (P.rnDeriv ξ x).toReal (Q.rnDeriv ξ x).toReal +
        perspectiveFDivIntegrand f a (Q.rnDeriv ξ x).toReal (P.rnDeriv ξ x).toReal :=
    hm1.add hm2
  rw [← lintegral_add_left hm1, div_eq_mul_inv, mul_comm,
    ← lintegral_const_mul (2⁻¹ : ℝ≥0∞) hm12]
  refine lintegral_congr_ae ?_
  filter_upwards [half_sum_rnDeriv_add_ae P Q] with x hx
  rw [← mul_comm, ← div_eq_mul_inv]
  exact symm_perspectiveFDivIntegrand_eq_binaryFDiv hf hf1 ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hx

private lemma integral_sq_half_abs_sub_rnDeriv {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    let ξ : Measure α := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q
    ∫ x, (|((P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal)| / 2) ^ 2 ∂ξ =
      (triangularDisc P Q).toReal := by
  dsimp only
  set ξ : Measure α := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q
  have hξ_prob : IsProbabilityMeasure ξ := half_sum_isProbabilityMeasure P Q
  rw [toReal_triangularDisc_eq_integral (by rw [measure_univ, measure_univ])
    (half_sum_ac_left P Q) (half_sum_ac_right P Q)]
  refine integral_congr_ae ?_
  filter_upwards [half_sum_rnDeriv_add_ae P Q] with x hx
  rw [div_pow, sq_abs, hx]
  ring

private lemma integral_half_abs_sub_rnDeriv {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    let ξ : Measure α := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q
    ∫ x, (|((P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal)| / 2) ∂ξ =
      (etvDist P Q).toReal / 2 := by
  dsimp only
  set ξ : Measure α := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q
  have hξ_prob : IsProbabilityMeasure ξ := half_sum_isProbabilityMeasure P Q
  set S₁ : Set α := {x | (Q.rnDeriv ξ x).toReal ≤ (P.rnDeriv ξ x).toReal}
  set S₂ : Set α := {x | (P.rnDeriv ξ x).toReal ≤ (Q.rnDeriv ξ x).toReal}
  have hS₁ : MeasurableSet S₁ := measurableSet_le
    (Q.measurable_rnDeriv ξ).ennreal_toReal (P.measurable_rnDeriv ξ).ennreal_toReal
  have hS₂ : MeasurableSet S₂ := measurableSet_le
    (P.measurable_rnDeriv ξ).ennreal_toReal (Q.measurable_rnDeriv ξ).ennreal_toReal
  have hetv : etvDist P Q =
      ∫⁻ x, ENNReal.ofReal |(P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal| ∂ξ := by
    apply le_antisymm
    · have hsub_set (A B : Measure α) [IsProbabilityMeasure A] [IsProbabilityMeasure B]
          (hA : A ≪ ξ) (hB : B ≪ ξ) (T : Set α) (hT : MeasurableSet T)
          (hcompl : ∀ x ∉ T, (A.rnDeriv ξ x).toReal ≤ (B.rnDeriv ξ x).toReal)
          (E : Set α) (hE : MeasurableSet E) :
          A E - B E ≤
            ∫⁻ x in T, ENNReal.ofReal |(A.rnDeriv ξ x).toReal - (B.rnDeriv ξ x).toReal| ∂ξ := by
        have hsum : A E ≤ B E +
            ∫⁻ x in T, ENNReal.ofReal |(A.rnDeriv ξ x).toReal - (B.rnDeriv ξ x).toReal| ∂ξ := by
          rw [← Measure.setLIntegral_rnDeriv' hB hE, ← Measure.setLIntegral_rnDeriv' hA hE,
            ← lintegral_inter_add_sdiff _ _ hT, ← lintegral_inter_add_sdiff (B.rnDeriv ξ) _ hT]
          have h1 : ∫⁻ x in E ∩ T, A.rnDeriv ξ x ∂ξ ≤
              (∫⁻ x in E ∩ T, B.rnDeriv ξ x ∂ξ) +
                ∫⁻ x in T, ENNReal.ofReal |(A.rnDeriv ξ x).toReal - (B.rnDeriv ξ x).toReal| ∂ξ := by
            calc ∫⁻ x in E ∩ T, A.rnDeriv ξ x ∂ξ
                ≤ ∫⁻ x in E ∩ T, (B.rnDeriv ξ x +
                    ENNReal.ofReal |(A.rnDeriv ξ x).toReal - (B.rnDeriv ξ x).toReal|) ∂ξ := by
                  refine setLIntegral_mono_ae (by fun_prop) ?_
                  filter_upwards [A.rnDeriv_ne_top ξ, B.rnDeriv_ne_top ξ] with x hAx hBx _
                  rcases le_total (B.rnDeriv ξ x).toReal (A.rnDeriv ξ x).toReal with hle | hge
                  · rw [abs_of_nonneg (sub_nonneg.mpr hle),
                      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
                      ENNReal.ofReal_toReal hAx, ENNReal.ofReal_toReal hBx,
                      add_tsub_cancel_of_le ((ENNReal.toReal_le_toReal hBx hAx).1 hle)]
                  · exact le_add_right ((ENNReal.toReal_le_toReal hAx hBx).1 hge)
              _ = (∫⁻ x in E ∩ T, B.rnDeriv ξ x ∂ξ) +
                    ∫⁻ x in E ∩ T,
                      ENNReal.ofReal |(A.rnDeriv ξ x).toReal - (B.rnDeriv ξ x).toReal| ∂ξ :=
                  lintegral_add_left (by fun_prop) _
              _ ≤ (∫⁻ x in E ∩ T, B.rnDeriv ξ x ∂ξ) +
                    ∫⁻ x in T,
                      ENNReal.ofReal |(A.rnDeriv ξ x).toReal - (B.rnDeriv ξ x).toReal| ∂ξ :=
                  add_le_add le_rfl (lintegral_mono_set inter_subset_right)
          have h2 : ∫⁻ x in E \ T, A.rnDeriv ξ x ∂ξ ≤ ∫⁻ x in E \ T, B.rnDeriv ξ x ∂ξ := by
            refine setLIntegral_mono_ae (B.measurable_rnDeriv ξ).aemeasurable ?_
            filter_upwards [A.rnDeriv_ne_top ξ, B.rnDeriv_ne_top ξ] with x hAx hBx hxET
            exact (ENNReal.toReal_le_toReal hAx hBx).1 (hcompl x hxET.2)
          calc (∫⁻ x in E ∩ T, A.rnDeriv ξ x ∂ξ) + ∫⁻ x in E \ T, A.rnDeriv ξ x ∂ξ
              ≤ ((∫⁻ x in E ∩ T, B.rnDeriv ξ x ∂ξ) +
                  ∫⁻ x in T, ENNReal.ofReal |(A.rnDeriv ξ x).toReal - (B.rnDeriv ξ x).toReal| ∂ξ) +
                  ∫⁻ x in E \ T, B.rnDeriv ξ x ∂ξ := add_le_add h1 h2
            _ = ((∫⁻ x in E ∩ T, B.rnDeriv ξ x ∂ξ) + ∫⁻ x in E \ T, B.rnDeriv ξ x ∂ξ) +
                  ∫⁻ x in T,
                    ENNReal.ofReal |(A.rnDeriv ξ x).toReal - (B.rnDeriv ξ x).toReal| ∂ξ := by
                ac_rfl
        exact tsub_le_iff_left.mpr (add_comm (B E) _ ▸ hsum)
      rw [etvDist_eq_iSup_sub_add_iSup_sub]
      have h1 : (⨆ (E : Set α) (_ : MeasurableSet E), P E - Q E) ≤
          ∫⁻ x in S₁, ENNReal.ofReal |(P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal| ∂ξ :=
        iSup₂_le fun E hE ↦ hsub_set P Q (half_sum_ac_left P Q) (half_sum_ac_right P Q) S₁ hS₁
          (fun x hx ↦ (not_le.mp hx).le) E hE
      have h2 : (⨆ (E : Set α) (_ : MeasurableSet E), Q E - P E) ≤
          ∫⁻ x in S₁ᶜ, ENNReal.ofReal |(P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal| ∂ξ := by
        refine iSup₂_le fun E hE ↦ ?_
        have h := hsub_set Q P (half_sum_ac_right P Q) (half_sum_ac_left P Q) S₁ᶜ hS₁.compl
          (fun x hx ↦ not_not.mp hx) E hE
        simpa only [abs_sub_comm] using h
      calc (⨆ (E : Set α) (_ : MeasurableSet E), P E - Q E) +
            ⨆ (E : Set α) (_ : MeasurableSet E), Q E - P E
          ≤ (∫⁻ x in S₁, ENNReal.ofReal |(P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal| ∂ξ) +
              ∫⁻ x in S₁ᶜ, ENNReal.ofReal |(P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal| ∂ξ :=
            add_le_add h1 h2
        _ = ∫⁻ x, ENNReal.ofReal |(P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal| ∂ξ :=
            lintegral_add_compl _ hS₁
    have hle_sup (A B : Measure α) [IsFiniteMeasure A] [IsFiniteMeasure B]
        (hA : A ≪ ξ) (hB : B ≪ ξ) :
        ∫⁻ x in {x | (B.rnDeriv ξ x).toReal ≤ (A.rnDeriv ξ x).toReal},
          ENNReal.ofReal ((A.rnDeriv ξ x).toReal - (B.rnDeriv ξ x).toReal) ∂ξ ≤
          ⨆ (E : Set α) (_ : MeasurableSet E), A E - B E := by
      let E : Set α := {x | (B.rnDeriv ξ x).toReal ≤ (A.rnDeriv ξ x).toReal}
      have hE : MeasurableSet E := measurableSet_le
        (B.measurable_rnDeriv ξ).ennreal_toReal (A.measurable_rnDeriv ξ).ennreal_toReal
      refine le_trans ?_ (le_iSup₂ (f := fun (s : Set α) (_ : MeasurableSet s) ↦ A s - B s) E hE)
      have hc : (∫⁻ x in E, ENNReal.ofReal ((A.rnDeriv ξ x).toReal - (B.rnDeriv ξ x).toReal) ∂ξ) +
          B E = A E := by
        rw [← Measure.setLIntegral_rnDeriv' hB hE, ← Measure.setLIntegral_rnDeriv' hA hE,
          ← lintegral_add_left (by fun_prop)]
        refine setLIntegral_congr_fun_ae hE ?_
        filter_upwards [A.rnDeriv_ne_top ξ, B.rnDeriv_ne_top ξ] with x hAx hBx hxE
        rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hAx,
          ENNReal.ofReal_toReal hBx,
          tsub_add_cancel_of_le ((ENNReal.toReal_le_toReal hBx hAx).1 hxE)]
      rw [← hc, ENNReal.add_sub_cancel_right (measure_ne_top B E)]
    have hsplit : ∫⁻ x, ENNReal.ofReal |(P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal| ∂ξ ≤
        (∫⁻ x in S₁, ENNReal.ofReal ((P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal) ∂ξ) +
          ∫⁻ x in S₂, ENNReal.ofReal ((Q.rnDeriv ξ x).toReal - (P.rnDeriv ξ x).toReal) ∂ξ := by
      rw [← lintegral_add_compl
        (fun x ↦ ENNReal.ofReal |(P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal|) hS₁]
      refine add_le_add
        (setLIntegral_congr_fun hS₁ fun x hx ↦ by rw [abs_of_nonneg (sub_nonneg.2 hx)]).le ?_
      have hsub : S₁ᶜ ⊆ S₂ := fun x hx ↦ (not_le.1 (show ¬ (Q.rnDeriv ξ x).toReal ≤
        (P.rnDeriv ξ x).toReal from hx)).le
      exact (setLIntegral_congr_fun hS₁.compl fun x hx ↦ by
        rw [abs_of_neg (sub_neg.2 (not_le.1 hx)), neg_sub]).le.trans (lintegral_mono_set hsub)
    rw [etvDist_eq_iSup_sub_add_iSup_sub]
    exact hsplit.trans (add_le_add (hle_sup P Q (half_sum_ac_left P Q) (half_sum_ac_right P Q))
      (hle_sup Q P (half_sum_ac_right P Q) (half_sum_ac_left P Q)))
  have hint : Integrable (fun x ↦ |(P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal|) ξ := by
    refine ((Measure.integrable_toReal_rnDeriv (μ := P)).add
      (Measure.integrable_toReal_rnDeriv (μ := Q))).mono'
      (continuous_abs.measurable.comp ((P.measurable_rnDeriv ξ).ennreal_toReal.sub
        (Q.measurable_rnDeriv ξ).ennreal_toReal)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    dsimp only [Pi.add_apply]
    exact abs_sub_le_iff.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := Q.rnDeriv ξ x)],
      by linarith [ENNReal.toReal_nonneg (a := P.rnDeriv ξ x)]⟩
  rw [hetv,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _), ← integral_div]

/-- **Theorem 1 (Eq. (8), Eq. (25))**: if `f` is twice differentiable and strictly
convex on `(0, ∞)` with `f(1) = 0` and `t ↦ g'(t) / t` is non-decreasing on `(0, 1)`, then for
every pair of probability measures `(P, Q)`,
`D_f^{sym}(P, Q) ≥ g(√Δ(P, Q))`. -/
theorem symmFDiv_ge_binaryFDiv_sqrt_triangularDisc {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioi 0))
    (hmono : MonotoneOn (fun t ↦ deriv (binaryFDivReal f) t / t) (Set.Ioo (0 : ℝ) 1))
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    binaryFDiv f (Real.sqrt (triangularDisc P Q).toReal) ≤ symmFDiv f P Q := by
  rcases eq_top_or_lt_top (symmFDiv f P Q) with htop | hfin
  · rw [htop]; exact le_top
  · set ξ : Measure α := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q
    have hξ_prob : IsProbabilityMeasure ξ := by
      refine ⟨?_⟩
      simp only [ξ, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
        ENNReal.coe_inv two_ne_zero]
      exact ENNReal.inv_two_add_inv_two
    let tFn : α → ℝ := fun x ↦ |((P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal)| / 2
    let TFn : α → ℝ := fun x ↦ (binaryFDiv f (tFn x)).toReal
    let I_meas : α → ℝ≥0∞ := fun x ↦
      (perspectiveFDivIntegrand f (fDivSubgrad f)
          (P.rnDeriv ξ x).toReal (Q.rnDeriv ξ x).toReal +
        perspectiveFDivIntegrand f (fDivSubgrad f)
          (Q.rnDeriv ξ x).toReal (P.rnDeriv ξ x).toReal) / 2
    have hI_meas : Measurable I_meas :=
      ((measurable_perspectiveFDivIntegrand hf.convexOn (fDivSubgrad f)
          (P.measurable_rnDeriv ξ).ennreal_toReal (Q.measurable_rnDeriv ξ).ennreal_toReal).add
        (measurable_perspectiveFDivIntegrand hf.convexOn (fDivSubgrad f)
          (Q.measurable_rnDeriv ξ).ennreal_toReal
          (P.measurable_rnDeriv ξ).ennreal_toReal)).div_const 2
    have hae_eq : (fun x ↦ binaryFDiv f (tFn x)) =ᵐ[ξ] I_meas := by
      filter_upwards [half_sum_rnDeriv_add_ae P Q] with x hx
      exact (symm_perspectiveFDivIntegrand_eq_binaryFDiv hf.convexOn hf1
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg hx).symm
    have hae_t : ∀ᵐ x ∂ξ, tFn x ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [half_sum_rnDeriv_add_ae P Q] with x hx
      change (P.rnDeriv ξ x).toReal + (Q.rnDeriv ξ x).toReal = 2 at hx
      refine ⟨by dsimp [tFn]; positivity, ?_⟩
      dsimp [tFn]
      rw [div_le_one zero_lt_two, abs_le]
      constructor <;> linarith [ENNReal.toReal_nonneg (a := P.rnDeriv ξ x),
        ENNReal.toReal_nonneg (a := Q.rnDeriv ξ x)]
    have hlint_I : ∫⁻ x, I_meas x ∂ξ = symmFDiv f P Q := by
      rw [← lintegral_congr_ae hae_eq]
      exact (symmFDiv_eq_lintegral_binaryFDiv hf.convexOn hf1 P Q).symm
    have hae_fin : ∀ᵐ x ∂ξ, binaryFDiv f (tFn x) ≠ ⊤ := by
      have hI_lt : ∀ᵐ x ∂ξ, I_meas x < ⊤ := ae_lt_top hI_meas (hlint_I ▸ hfin).ne
      filter_upwards [hae_eq, hI_lt] with x hx1 hx2
      rw [hx1]; exact hx2.ne
    have hTFn_meas : AEStronglyMeasurable TFn ξ := by
      refine hI_meas.ennreal_toReal.aestronglyMeasurable.congr ?_
      filter_upwards [hae_eq] with x hx
      simp [TFn, hx]
    have hTFn_lint : ∫⁻ x, ENNReal.ofReal (TFn x) ∂ξ = symmFDiv f P Q := by
      rw [← hlint_I, ← lintegral_congr_ae hae_eq]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_fin] with x hx
      simp [TFn, ENNReal.ofReal_toReal hx]
    have hTFn_nn : ∀ x, 0 ≤ TFn x := fun _ ↦ ENNReal.toReal_nonneg
    have hTFn_int : Integrable TFn ξ :=
      ⟨hTFn_meas, by
        simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hTFn_nn _)]
          using hTFn_lint.trans_lt hfin⟩
    have hTFn_bochner : ∫ x, TFn x ∂ξ = (symmFDiv f P Q).toReal := by
      have h := ofReal_integral_eq_lintegral_ofReal hTFn_int
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      rw [hTFn_lint, ← ENNReal.ofReal_toReal hfin.ne] at h
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg).mp h
    have hae_inv : (fun x ↦ (binaryFDivInv f (TFn x)) ^ 2) =ᵐ[ξ] fun x ↦ (tFn x) ^ 2 := by
      filter_upwards [hae_t, hae_fin] with x htx hfx
      dsimp [TFn]
      rw [binaryFDivInv_binaryFDiv_toReal hf hf1 hf_diff htx.1 htx.2 hfx]
    have hmeas_t : Measurable tFn :=
      (continuous_abs.measurable.comp ((P.measurable_rnDeriv ξ).ennreal_toReal.sub
        (Q.measurable_rnDeriv ξ).ennreal_toReal)).div_const 2
    have htsq_int : Integrable (fun x ↦ (tFn x) ^ 2) ξ := by
      refine Integrable.of_bound (hmeas_t.pow_const 2).aestronglyMeasurable 1 ?_
      filter_upwards [hae_t] with x htx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [htx.1, htx.2]
    have hcomp_int : Integrable ((fun T ↦ (binaryFDivInv f T) ^ 2) ∘ TFn) ξ :=
      htsq_int.congr hae_inv.symm
    have hjensen : ∫ x, (binaryFDivInv f (TFn x)) ^ 2 ∂ξ ≤
        (binaryFDivInv f (∫ x, TFn x ∂ξ)) ^ 2 :=
      (concaveOn_sq_binaryFDivInv hf hf1 hf_diff hf'_diff hmono).le_map_integral
        ((continuousOn_binaryFDivInv hf hf1 hf_diff).pow 2) isClosed_Ici
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hTFn_int hcomp_int
    rw [integral_congr_ae hae_inv, integral_sq_half_abs_sub_rnDeriv, hTFn_bochner] at hjensen
    have hsqrt_le : Real.sqrt (triangularDisc P Q).toReal ≤
        binaryFDivInv f (symmFDiv f P Q).toReal := by
      have hG_nn : 0 ≤ binaryFDivInv f (symmFDiv f P Q).toReal :=
        (binaryFDivInv_mem_Icc hf1 ENNReal.toReal_nonneg).1
      rw [Real.sqrt_le_left hG_nn]
      exact hjensen
    have hΔ_le_one : (triangularDisc P Q).toReal ≤ 1 := by
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (triangularDisc_le_one P Q)
      simpa using h1
    have hsqrt_mem : Real.sqrt (triangularDisc P Q).toReal ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hΔ_le_one⟩
    have hG_mem : binaryFDivInv f (symmFDiv f P Q).toReal ∈ Set.Icc (0 : ℝ) 1 :=
      binaryFDivInv_mem_Icc hf1 ENNReal.toReal_nonneg
    calc binaryFDiv f (Real.sqrt (triangularDisc P Q).toReal)
        ≤ binaryFDiv f (binaryFDivInv f (symmFDiv f P Q).toReal) :=
          (binaryFDiv_monoOn hf hf1 hf_diff) hsqrt_mem hG_mem hsqrt_le
      _ ≤ ENNReal.ofReal (symmFDiv f P Q).toReal :=
          binaryFDiv_binaryFDivInv_le hf hf1 hf_diff ENNReal.toReal_nonneg
      _ = symmFDiv f P Q := ENNReal.ofReal_toReal hfin.ne

/-- **Attainment in Theorem 1 (Eq. (8), line 283)**: for every `d ∈ [0, 1]`, the
binary pair `(R_{√d}, R_{√d}†)` satisfies `Δ(R_{√d}, R_{√d}†) = d` and attains
`D_f^{sym}(R_{√d}, R_{√d}†) = g(√d)`. -/
theorem symmFDiv_binaryMeasure_sqrt_eq {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    triangularDisc (binaryMeasureLeft (Real.sqrt d)) (binaryMeasureRight (Real.sqrt d)) =
        ENNReal.ofReal d ∧
      symmFDiv f (binaryMeasureLeft (Real.sqrt d)) (binaryMeasureRight (Real.sqrt d)) =
        binaryFDiv f (Real.sqrt d) := by
  have hsqrt : Real.sqrt d ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hd.2⟩
  refine ⟨?_, symmFDiv_binaryMeasure hf hf1 (Real.sqrt d)⟩
  rw [triangularDisc_binaryMeasure hsqrt, Real.sq_sqrt hd.1]

/-- **Theorem 1 minimum formulation (Eq. (8))**: on any measurable space with at
least two distinct measurable points, the infimum of `D_f^{sym}(P, Q)` over all probability measure
pairs `(P, Q)` with `Δ(P, Q) = d` equals `g(√d)`. -/
theorem sInf_symmFDiv_eq_binaryFDiv_sqrt {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioi 0))
    (hmono : MonotoneOn (fun t ↦ deriv (binaryFDivReal f) t / t) (Set.Ioo (0 : ℝ) 1))
    [MeasurableSingletonClass α] [Nontrivial α] {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    sInf {v : ℝ≥0∞ | ∃ (P Q : Measure α) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q),
        triangularDisc P Q = ENNReal.ofReal d ∧ v = symmFDiv f P Q} =
      binaryFDiv f (Real.sqrt d) := by
  apply le_antisymm
  · obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne α
    let φ : Bool → α := fun b ↦ bif b then x₀ else x₁
    have hφ_inj : Function.Injective φ := by
      intro b₁ b₂ hb
      cases b₁ <;> cases b₂ <;> simp only [φ, Bool.cond_true, Bool.cond_false] at hb
      · rfl
      · exact False.elim (hne hb.symm)
      · exact False.elim (hne hb)
      · rfl
    have hφ_meas : Measurable φ := measurable_of_countable φ
    let P₀ : Measure α := (binaryMeasureLeft (Real.sqrt d)).map φ
    let Q₀ : Measure α := (binaryMeasureRight (Real.sqrt d)).map φ
    have hP₀_prob : IsProbabilityMeasure P₀ :=
      ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hQ₀_prob : IsProbabilityMeasure Q₀ :=
      ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hpres (μ ν : Measure Bool) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
        perspectiveFDiv f (μ.map φ) (ν.map φ) = perspectiveFDiv f μ ν :=
      perspectiveFDiv_map_bool_eq hf.convexOn hf1 φ hφ_inj μ ν
    have hΔ₀ : triangularDisc P₀ Q₀ = ENNReal.ofReal d := by
      have hpres_Δ : triangularDisc P₀ Q₀ =
          triangularDisc (binaryMeasureLeft (Real.sqrt d)) (binaryMeasureRight (Real.sqrt d)) := by
        set ξ : Measure α := Measure.count.map φ
        have hξ_fin : IsFiniteMeasure ξ := Measure.isFiniteMeasure_map Measure.count φ
        have hL := map_bool_ac_and_rnDeriv φ hφ_inj (binaryMeasureLeft (Real.sqrt d))
        have hR := map_bool_ac_and_rnDeriv φ hφ_inj (binaryMeasureRight (Real.sqrt d))
        rw [triangularDisc_eq_lintegral
            (by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ,
              measure_univ, measure_univ]) hL.1 hR.1,
          lintegral_map (by fun_prop) hφ_meas, lintegral_fintype,
          triangularDisc_fintype _ _ (by rw [measure_univ, measure_univ])]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Measure.count_singleton, mul_one, hL.2 b, hR.2 b]
        rfl
      rw [hpres_Δ, (symmFDiv_binaryMeasure_sqrt_eq hf.convexOn hf1 hd).1]
    have hsymm₀ : symmFDiv f P₀ Q₀ = binaryFDiv f (Real.sqrt d) := by
      rw [symmFDiv_def, hpres, hpres, ← symmFDiv_def,
        (symmFDiv_binaryMeasure_sqrt_eq hf.convexOn hf1 hd).2]
    exact sInf_le ⟨P₀, Q₀, hP₀_prob, hQ₀_prob, hΔ₀, hsymm₀.symm⟩
  · refine le_sInf ?_
    rintro v ⟨P, Q, hP, hQ, hΔ, rfl⟩
    have hle := symmFDiv_ge_binaryFDiv_sqrt_triangularDisc hf hf1 hf_diff hf'_diff hmono P Q
    rw [hΔ, ENNReal.toReal_ofReal hd.1] at hle
    exact hle

/-! ### Remark 1: Tight lower bound under total variation distance (eq. 286) -/

/-- **Remark 1 (`eq. 286`)**: for any convex generator `f` on `(0, ∞)` with `f(1) = 0` (without
requiring monotonicity of `g'(t)/t`, strict convexity, or differentiability), the tight total
variation lower bound `D_f^{sym}(P, Q) ≥ g(TV(P, Q))` holds, where
`TV(P, Q) = (etvDist P Q).toReal / 2` in `[0, 1]`. -/
theorem symmFDiv_ge_binaryFDiv_tvDist {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    binaryFDiv f ((etvDist P Q).toReal / 2) ≤ symmFDiv f P Q := by
  rcases eq_top_or_lt_top (symmFDiv f P Q) with htop | hfin
  · rw [htop]; exact le_top
  · set ξ : Measure α := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q
    have hξ_prob : IsProbabilityMeasure ξ := by
      refine ⟨?_⟩
      simp only [ξ, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
        ENNReal.coe_inv two_ne_zero]
      exact ENNReal.inv_two_add_inv_two
    let tFn : α → ℝ := fun x ↦ |((P.rnDeriv ξ x).toReal - (Q.rnDeriv ξ x).toReal)| / 2
    let TFn : α → ℝ := fun x ↦ (binaryFDiv f (tFn x)).toReal
    let I_meas : α → ℝ≥0∞ := fun x ↦
      (perspectiveFDivIntegrand f (fDivSubgrad f)
          (P.rnDeriv ξ x).toReal (Q.rnDeriv ξ x).toReal +
        perspectiveFDivIntegrand f (fDivSubgrad f)
          (Q.rnDeriv ξ x).toReal (P.rnDeriv ξ x).toReal) / 2
    have hI_meas : Measurable I_meas :=
      ((measurable_perspectiveFDivIntegrand hf (fDivSubgrad f)
          (P.measurable_rnDeriv ξ).ennreal_toReal (Q.measurable_rnDeriv ξ).ennreal_toReal).add
        (measurable_perspectiveFDivIntegrand hf (fDivSubgrad f)
          (Q.measurable_rnDeriv ξ).ennreal_toReal
          (P.measurable_rnDeriv ξ).ennreal_toReal)).div_const 2
    have hae_eq : (fun x ↦ binaryFDiv f (tFn x)) =ᵐ[ξ] I_meas := by
      filter_upwards [half_sum_rnDeriv_add_ae P Q] with x hx
      exact (symm_perspectiveFDivIntegrand_eq_binaryFDiv hf hf1
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg hx).symm
    have hae_t : ∀ᵐ x ∂ξ, tFn x ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [half_sum_rnDeriv_add_ae P Q] with x hx
      change (P.rnDeriv ξ x).toReal + (Q.rnDeriv ξ x).toReal = 2 at hx
      refine ⟨by dsimp [tFn]; positivity, ?_⟩
      dsimp [tFn]
      rw [div_le_one zero_lt_two, abs_le]
      constructor <;> linarith [ENNReal.toReal_nonneg (a := P.rnDeriv ξ x),
        ENNReal.toReal_nonneg (a := Q.rnDeriv ξ x)]
    have hlint_I : ∫⁻ x, I_meas x ∂ξ = symmFDiv f P Q := by
      rw [← lintegral_congr_ae hae_eq]
      exact (symmFDiv_eq_lintegral_binaryFDiv hf hf1 P Q).symm
    have hae_fin : ∀ᵐ x ∂ξ, binaryFDiv f (tFn x) ≠ ⊤ := by
      have hI_lt : ∀ᵐ x ∂ξ, I_meas x < ⊤ := ae_lt_top hI_meas (hlint_I ▸ hfin).ne
      filter_upwards [hae_eq, hI_lt] with x hx1 hx2
      rw [hx1]; exact hx2.ne
    have hTFn_meas : AEStronglyMeasurable TFn ξ := by
      refine hI_meas.ennreal_toReal.aestronglyMeasurable.congr ?_
      filter_upwards [hae_eq] with x hx
      simp [TFn, hx]
    have hTFn_lint : ∫⁻ x, ENNReal.ofReal (TFn x) ∂ξ = symmFDiv f P Q := by
      rw [← hlint_I, ← lintegral_congr_ae hae_eq]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_fin] with x hx
      simp [TFn, ENNReal.ofReal_toReal hx]
    have hTFn_nn : ∀ x, 0 ≤ TFn x := fun _ ↦ ENNReal.toReal_nonneg
    have hTFn_int : Integrable TFn ξ :=
      ⟨hTFn_meas, by
        simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hTFn_nn _)]
          using hTFn_lint.trans_lt hfin⟩
    have hTFn_bochner : ∫ x, TFn x ∂ξ = (symmFDiv f P Q).toReal := by
      have h := ofReal_integral_eq_lintegral_ofReal hTFn_int
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      rw [hTFn_lint, ← ENNReal.ofReal_toReal hfin.ne] at h
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg).mp h
    have hmeas_t : Measurable tFn :=
      (continuous_abs.measurable.comp ((P.measurable_rnDeriv ξ).ennreal_toReal.sub
        (Q.measurable_rnDeriv ξ).ennreal_toReal)).div_const 2
    have ht_int : Integrable tFn ξ := by
      refine Integrable.of_bound hmeas_t.aestronglyMeasurable 1 ?_
      filter_upwards [hae_t] with x htx
      rw [Real.norm_of_nonneg htx.1]
      exact htx.2
    have ht_bochner : ∫ x, tFn x ∂ξ = (etvDist P Q).toReal / 2 := integral_half_abs_sub_rnDeriv
    have htv_nn : 0 ≤ (etvDist P Q).toReal / 2 := by positivity
    have htv_le : (etvDist P Q).toReal / 2 ≤ 1 := by
      rw [← ht_bochner]
      calc ∫ x, tFn x ∂ξ ≤ ∫ _ : α, (1 : ℝ) ∂ξ :=
            integral_mono_ae ht_int (integrable_const 1)
              (by filter_upwards [hae_t] with x htx; exact htx.2)
        _ = 1 := by simp
    rcases htv_le.eq_or_lt with htv_eq | htv_lt
    · have hae_one : tFn =ᵐ[ξ] fun _ ↦ (1 : ℝ) := by
        have hdiff_nn : (0 : α → ℝ) ≤ᵐ[ξ] fun x ↦ 1 - tFn x := by
          filter_upwards [hae_t] with x htx; exact sub_nonneg.mpr htx.2
        have hdiff_int : Integrable (fun x ↦ 1 - tFn x) ξ := (integrable_const 1).sub ht_int
        have hdiff_zero : ∫ x, (1 - tFn x) ∂ξ = 0 := by
          rw [integral_sub (integrable_const 1) ht_int, ht_bochner, htv_eq]
          simp
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
        filter_upwards [hae0] with x hx
        linarith [show 1 - tFn x = 0 from hx]
      have hconst : ∫⁻ x, binaryFDiv f (tFn x) ∂ξ = binaryFDiv f 1 := by
        calc ∫⁻ x, binaryFDiv f (tFn x) ∂ξ
            = ∫⁻ _ : α, binaryFDiv f 1 ∂ξ :=
              lintegral_congr_ae (hae_one.mono fun x hx ↦ by simp [hx])
          _ = binaryFDiv f 1 := by simp
      rw [htv_eq, ← hconst, ← symmFDiv_eq_lintegral_binaryFDiv hf hf1 P Q]
    · set tv : ℝ := (etvDist P Q).toReal / 2
      obtain ⟨m, hm⟩ := exists_subgradient_binaryFDivReal hf ⟨by linarith, htv_lt⟩
      have hae_sub : ∀ᵐ x ∂ξ, binaryFDivReal f tv + m * (tFn x - tv) ≤ TFn x := by
        filter_upwards [hae_t, hae_fin] with x htx hfx
        rcases htx.2.eq_or_lt with hx1 | hx_lt
        · have hbf1 : binaryFDiv f 1 ≠ ⊤ := hx1 ▸ hfx
          have hlim_enn := tendsto_ofReal_binaryFDivReal_nhdsLT_one hf hf1
          have hlim_real : Tendsto (fun s : ℝ ↦ (ENNReal.ofReal (binaryFDivReal f s)).toReal)
              (𝓝[<] 1) (𝓝 (binaryFDiv f 1).toReal) :=
            (ENNReal.tendsto_toReal hbf1).comp hlim_enn
          have hlim_aff : Tendsto (fun s : ℝ ↦ binaryFDivReal f tv + m * (s - tv))
              (𝓝[<] 1) (𝓝 (binaryFDivReal f tv + m * (1 - tv))) :=
            (continuous_const.add (continuous_const.mul
              (continuous_id.sub continuous_const))).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          have hge_ev : ∀ᶠ s in 𝓝[<] (1 : ℝ),
              binaryFDivReal f tv + m * (s - tv) ≤
                (ENNReal.ofReal (binaryFDivReal f s)).toReal := by
            filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
            have hnn := binaryFDivReal_nonneg_of_convex hf hf1 ⟨by linarith [hs.1], hs.2⟩
            rw [ENNReal.toReal_ofReal hnn]
            exact hm s ⟨by linarith [hs.1], hs.2⟩
          have hbound : binaryFDivReal f tv + m * (1 - tv) ≤ (binaryFDiv f 1).toReal :=
            le_of_tendsto_of_tendsto hlim_aff hlim_real hge_ev
          dsimp [TFn]
          rwa [hx1]
        · have hnn := binaryFDivReal_nonneg_of_convex hf hf1 ⟨by linarith [htx.1], hx_lt⟩
          dsimp [TFn]
          rw [binaryFDiv_eq_ofReal_binaryFDivReal hf hf1 htx.1 hx_lt, ENNReal.toReal_ofReal hnn]
          exact hm (tFn x) ⟨by linarith [htx.1], hx_lt⟩
      have haff_int : Integrable (fun x ↦ binaryFDivReal f tv + m * (tFn x - tv)) ξ :=
        (integrable_const _).add ((ht_int.sub (integrable_const tv)).const_mul m)
      have hint_le : ∫ x, (binaryFDivReal f tv + m * (tFn x - tv)) ∂ξ ≤ ∫ x, TFn x ∂ξ :=
        integral_mono_ae haff_int hTFn_int hae_sub
      have hint_aff : ∫ x, (binaryFDivReal f tv + m * (tFn x - tv)) ∂ξ = binaryFDivReal f tv := by
        rw [integral_add (f := fun _ ↦ binaryFDivReal f tv) (g := fun x ↦ m * (tFn x - tv))
            (integrable_const _) ((ht_int.sub (integrable_const tv)).const_mul m),
          integral_const, integral_const_mul,
          integral_sub (f := tFn) (g := fun _ ↦ tv) ht_int (integrable_const tv),
          integral_const, ht_bochner]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sub_self, mul_zero,
          add_zero]
      rw [hint_aff, hTFn_bochner] at hint_le
      calc binaryFDiv f tv
          = ENNReal.ofReal (binaryFDivReal f tv) :=
            binaryFDiv_eq_ofReal_binaryFDivReal hf hf1 htv_nn htv_lt
        _ ≤ ENNReal.ofReal (symmFDiv f P Q).toReal := ENNReal.ofReal_le_ofReal hint_le
        _ = symmFDiv f P Q := ENNReal.ofReal_toReal hfin.ne

/-- Total variation distance between `R_t` and `R_t†` equals `ENNReal.ofReal (2 * t)` for
`t ∈ [0, 1]` (Remark 1, eq. 286). -/
theorem etvDist_binaryMeasure {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    etvDist (binaryMeasureLeft t) (binaryMeasureRight t) = ENNReal.ofReal (2 * t) := by
  rw [etvDist_eq_iSup_sub_add_iSup_sub]
  set P := binaryMeasureLeft t
  set Q := binaryMeasureRight t
  have hPt : P ({true} : Set Bool) = ENNReal.ofReal ((1 - t) / 2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def,
      binaryMeasureLeft_real_true ht]
  have hPf : P ({false} : Set Bool) = ENNReal.ofReal ((1 + t) / 2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def,
      binaryMeasureLeft_real_false ht]
  have hQt : Q ({true} : Set Bool) = ENNReal.ofReal ((1 + t) / 2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q _), ← measureReal_def,
      binaryMeasureRight_real_true ht]
  have hQf : Q ({false} : Set Bool) = ENNReal.ofReal ((1 - t) / 2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q _), ← measureReal_def,
      binaryMeasureRight_real_false ht]
  have hle_half : (1 - t) / 2 ≤ (1 + t) / 2 := by linarith [ht.1]
  have hsub_t : ((1 + t) / 2) - ((1 - t) / 2) = t := by ring
  have hsup1 : (⨆ (E : Set Bool) (_ : MeasurableSet E), P E - Q E) = ENNReal.ofReal t := by
    refine le_antisymm (iSup₂_le fun E _ ↦ ?_) ?_
    · by_cases hT : true ∈ E <;> by_cases hF : false ∈ E
      · have hE : E = Set.univ := Set.eq_univ_iff_forall.mpr fun b ↦ by cases b <;> assumption
        rw [hE, measure_univ, measure_univ, tsub_self]; exact bot_le
      · have hE : E = {true} := by ext b; cases b <;> simp [hT, hF]
        rw [hE, hPt, hQt, tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal hle_half)]; exact bot_le
      · have hE : E = {false} := by ext b; cases b <;> simp [hT, hF]
        rw [hE, hPf, hQf, ← ENNReal.ofReal_sub _ (by linarith [ht.2]), hsub_t]
      · have hE : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b ↦ by cases b <;> assumption
        rw [hE, measure_empty, measure_empty, tsub_self]; exact bot_le
    · refine le_trans ?_ (le_iSup₂ (f := fun (E : Set Bool) (_ : MeasurableSet E) ↦ P E - Q E)
        ({false} : Set Bool) (MeasurableSet.singleton false))
      rw [hPf, hQf, ← ENNReal.ofReal_sub _ (by linarith [ht.2]), hsub_t]
  have hsup2 : (⨆ (E : Set Bool) (_ : MeasurableSet E), Q E - P E) = ENNReal.ofReal t := by
    refine le_antisymm (iSup₂_le fun E _ ↦ ?_) ?_
    · by_cases hT : true ∈ E <;> by_cases hF : false ∈ E
      · have hE : E = Set.univ := Set.eq_univ_iff_forall.mpr fun b ↦ by cases b <;> assumption
        rw [hE, measure_univ, measure_univ, tsub_self]; exact bot_le
      · have hE : E = {true} := by ext b; cases b <;> simp [hT, hF]
        rw [hE, hQt, hPt, ← ENNReal.ofReal_sub _ (by linarith [ht.2]), hsub_t]
      · have hE : E = {false} := by ext b; cases b <;> simp [hT, hF]
        rw [hE, hQf, hPf, tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal hle_half)]; exact bot_le
      · have hE : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b ↦ by cases b <;> assumption
        rw [hE, measure_empty, measure_empty, tsub_self]; exact bot_le
    · refine le_trans ?_ (le_iSup₂ (f := fun (E : Set Bool) (_ : MeasurableSet E) ↦ Q E - P E)
        ({true} : Set Bool) (MeasurableSet.singleton true))
      rw [hQt, hPt, ← ENNReal.ofReal_sub _ (by linarith [ht.2]), hsub_t]
  rw [hsup1, hsup2, ← ENNReal.ofReal_add ht.1 ht.1, two_mul]

/-- **Attainment in Remark 1 (eq. 286)**: for every `t ∈ [0, 1]`, the binary pair `(R_t, R_t†)`
satisfies `TV(R_t, R_t†) = t` and attains `D_f^{sym}(R_t, R_t†) = g(t)`. -/
theorem symmFDiv_binaryMeasure_tvDist_eq {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (etvDist (binaryMeasureLeft t) (binaryMeasureRight t)).toReal / 2 = t ∧
      symmFDiv f (binaryMeasureLeft t) (binaryMeasureRight t) = binaryFDiv f t := by
  refine ⟨?_, symmFDiv_binaryMeasure hf hf1 t⟩
  rw [etvDist_binaryMeasure ht, ENNReal.toReal_ofReal (by linarith [ht.1])]
  ring

/-- **Remark 1 minimum formulation (eq. 286)**: on any measurable space with at least two
distinct measurable points and any convex generator `f` on `(0, ∞)` with `f(1) = 0`, the infimum
of `D_f^{sym}(P, Q)` over all probability measure pairs `(P, Q)` with `TV(P, Q) = t` (i.e.
`etvDist P Q = ENNReal.ofReal (2 * t)`) equals `g(t)`. -/
theorem sInf_symmFDiv_eq_binaryFDiv_tvDist {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    [MeasurableSingletonClass α] [Nontrivial α] {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sInf {v : ℝ≥0∞ | ∃ (P Q : Measure α) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q),
        etvDist P Q = ENNReal.ofReal (2 * t) ∧ v = symmFDiv f P Q} =
      binaryFDiv f t := by
  apply le_antisymm
  · obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne α
    let φ : Bool → α := fun b ↦ bif b then x₀ else x₁
    have hφ_inj : Function.Injective φ := by
      intro b₁ b₂ hb
      cases b₁ <;> cases b₂ <;> simp only [φ, Bool.cond_true, Bool.cond_false] at hb
      · rfl
      · exact False.elim (hne hb.symm)
      · exact False.elim (hne hb)
      · rfl
    have hφ_meas : Measurable φ := measurable_of_countable φ
    let P₀ : Measure α := (binaryMeasureLeft t).map φ
    let Q₀ : Measure α := (binaryMeasureRight t).map φ
    have hP₀_prob : IsProbabilityMeasure P₀ :=
      ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hQ₀_prob : IsProbabilityMeasure Q₀ :=
      ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hpres (μ ν : Measure Bool) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
        perspectiveFDiv f (μ.map φ) (ν.map φ) = perspectiveFDiv f μ ν :=
      perspectiveFDiv_map_bool_eq hf hf1 φ hφ_inj μ ν
    have hetv_map : etvDist P₀ Q₀ = ENNReal.ofReal (2 * t) := by
      have hpres_etv : etvDist P₀ Q₀ = etvDist (binaryMeasureLeft t) (binaryMeasureRight t) := by
        rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub]
        have hsup_eq (μ ν : Measure Bool) :
            (⨆ (E : Set α) (_ : MeasurableSet E), (μ.map φ) E - (ν.map φ) E) =
              ⨆ (S : Set Bool) (_ : MeasurableSet S), μ S - ν S := by
          refine le_antisymm (iSup₂_le fun E hE ↦ ?_) (iSup₂_le fun S _ ↦ ?_)
          · rw [Measure.map_apply hφ_meas hE, Measure.map_apply hφ_meas hE]
            exact le_iSup₂ (f := fun (S : Set Bool) (_ : MeasurableSet S) ↦ μ S - ν S)
              (φ ⁻¹' E) (MeasurableSet.of_discrete)
          · have hφS : MeasurableSet (φ '' S) := (Set.toFinite (φ '' S)).measurableSet
            have h1 := le_iSup₂ (f := fun (E : Set α) (_ : MeasurableSet E) ↦
              (μ.map φ) E - (ν.map φ) E) (φ '' S) hφS
            rwa [Measure.map_apply hφ_meas hφS, Measure.map_apply hφ_meas hφS,
              hφ_inj.preimage_image S] at h1
        rw [hsup_eq, hsup_eq]
      rw [hpres_etv, etvDist_binaryMeasure ht]
    have hsymm₀ : symmFDiv f P₀ Q₀ = binaryFDiv f t := by
      rw [symmFDiv_def, hpres, hpres, ← symmFDiv_def, symmFDiv_binaryMeasure hf hf1 t]
    exact sInf_le ⟨P₀, Q₀, hP₀_prob, hQ₀_prob, hetv_map, hsymm₀.symm⟩
  · refine le_sInf ?_
    rintro v ⟨P, Q, hP, hQ, hetv, rfl⟩
    have hle := symmFDiv_ge_binaryFDiv_tvDist hf hf1 P Q
    rw [hetv, ENNReal.toReal_ofReal (by linarith [ht.1]),
      show 2 * t / 2 = t by ring] at hle
    exact hle

/-! ### Theorem 2: Moment-constrained lower bound and equal-variance tightness (eqs. 166–185) -/

private lemma integral_sq_sub_eq_variance_add_sq {P : Measure ℝ} [IsProbabilityMeasure P]
    (hMem : MemLp id 2 P) (mid : ℝ) :
    ∫ x, (x - mid) ^ 2 ∂P = variance id P + (∫ x, x ∂P - mid) ^ 2 := by
  set m := ∫ x, x ∂P
  have h1 : Integrable (fun x : ℝ ↦ x) P := hMem.integrable one_le_two
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using
      hMem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  rw [variance_eq_integral hMem.aemeasurable]
  simp only [id_eq]
  have hid1 : (fun x : ℝ ↦ (x - mid) ^ 2) =
      fun x : ℝ ↦ x ^ 2 - 2 * mid * x + mid ^ 2 := by ext x; ring
  have hid2 : (fun x : ℝ ↦ (x - m) ^ 2) =
      fun x : ℝ ↦ x ^ 2 - 2 * m * x + m ^ 2 := by ext x; ring
  rw [hid1, hid2,
    integral_add (f := fun x : ℝ ↦ x ^ 2 - 2 * mid * x) (g := fun _ : ℝ ↦ mid ^ 2)
      (h2.sub (h1.const_mul (2 * mid))) (integrable_const (mid ^ 2)),
    integral_sub (f := fun x : ℝ ↦ x ^ 2) (g := fun x : ℝ ↦ 2 * mid * x)
      h2 (h1.const_mul (2 * mid)),
    integral_const_mul, integral_const,
    integral_add (f := fun x : ℝ ↦ x ^ 2 - 2 * m * x) (g := fun _ : ℝ ↦ m ^ 2)
      (h2.sub (h1.const_mul (2 * m))) (integrable_const (m ^ 2)),
    integral_sub (f := fun x : ℝ ↦ x ^ 2) (g := fun x : ℝ ↦ 2 * m * x)
      h2 (h1.const_mul (2 * m)),
    integral_const_mul, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, m]
  ring

/-- **Moment-to-triangular-discrimination inequality**: for every `(P, Q) ∈ 𝒫[m_P, σ_P; m_Q, σ_Q]`,
`s ^ 2 ≤ (triangularDisc P Q).toReal` (eqs. 291–292). -/
theorem momentParamS_sq_le_triangularDisc {mP σP mQ σQ : ℝ} {P Q : Measure ℝ}
    (hpq : (P, Q) ∈ momentConstraintSet mP σP mQ σQ) :
    (momentParamS mP σP mQ σQ) ^ 2 ≤ (triangularDisc P Q).toReal := by
  rcases eq_or_ne mP mQ with rfl | hne
  · simp [momentParamS_def, ENNReal.toReal_nonneg]
  · obtain ⟨hP_prob, hQ_prob, hMemP, hMemQ, hmP, hmQ, hσP, hσQ⟩ :=
      (mem_momentConstraintSet).mp hpq
    set a : ℝ := mP - mQ
    have ha_ne : a ≠ 0 := sub_ne_zero.mpr hne
    set mid : ℝ := (mP + mQ) / 2
    set ξ : Measure ℝ := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • Q
    have hξ_prob : IsProbabilityMeasure ξ := by
      refine ⟨?_⟩
      simp only [ξ, add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
        ENNReal.coe_inv two_ne_zero]
      exact ENNReal.inv_two_add_inv_two
    have hPξ : P ≪ ξ := half_sum_ac_left P Q
    have hQξ : Q ≪ ξ := half_sum_ac_right P Q
    set p : ℝ → ℝ := fun x ↦ (P.rnDeriv ξ x).toReal
    set q : ℝ → ℝ := fun x ↦ (Q.rnDeriv ξ x).toReal
    let S : Set ℝ := {x : ℝ | x ≠ mid}
    have hS : MeasurableSet S := (isOpen_ne.measurableSet)
    let μ : Measure ℝ := ξ.restrict S
    let u : ℝ → ℝ := fun x ↦ (x - mid) * (p x - q x)
    let v : ℝ → ℝ := fun x ↦ if x ≠ mid ∧ 0 < p x + q x then (x - mid) ^ 2 * (p x + q x) else 1
    have hv_pos : ∀ x, 0 < v x := by
      intro x
      dsimp [v]
      split_ifs with h
      · exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h.1)) h.2
      · exact zero_lt_one
    have hae_v : v =ᵐ[μ] fun x ↦ (x - mid) ^ 2 * (p x + q x) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hS]
      filter_upwards [half_sum_rnDeriv_add_ae P Q] with x hx hxS
      change (P.rnDeriv ξ x).toReal + (Q.rnDeriv ξ x).toReal = 2 at hx
      have hxne : x ≠ mid := hxS
      have hpq_pos : 0 < p x + q x := by dsimp [p, q]; linarith
      dsimp [v]
      split_ifs with h
      · rfl
      · exact absurd ⟨hxne, hpq_pos⟩ h
    have h1P : Integrable (fun x : ℝ ↦ x - mid) P :=
      (hMemP.integrable one_le_two).sub (integrable_const mid)
    have h1Q : Integrable (fun x : ℝ ↦ x - mid) Q :=
      (hMemQ.integrable one_le_two).sub (integrable_const mid)
    have hp1 : Integrable (fun x : ℝ ↦ p x * (x - mid)) ξ :=
      (integrable_toReal_rnDeriv_mul_iff hPξ).mpr h1P
    have hq1 : Integrable (fun x : ℝ ↦ q x * (x - mid)) ξ :=
      (integrable_toReal_rnDeriv_mul_iff hQξ).mpr h1Q
    have hu_ξ : Integrable u ξ := by
      have heq : u = fun x ↦ p x * (x - mid) - q x * (x - mid) := by ext x; dsimp [u]; ring
      rw [heq]; exact hp1.sub hq1
    have hu_μ : Integrable u μ := hu_ξ.integrableOn
    have h2P : Integrable (fun x : ℝ ↦ (x - mid) ^ 2) P := by
      have hsq : Integrable (fun x : ℝ ↦ x ^ 2) P := by
        simpa [Real.norm_eq_abs, sq_abs] using
          hMemP.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      have hid : (fun x : ℝ ↦ (x - mid) ^ 2) = fun x : ℝ ↦ x ^ 2 - 2 * mid * x + mid ^ 2 := by
        ext x; ring
      rw [hid]
      exact (hsq.sub ((hMemP.integrable one_le_two).const_mul (2 * mid))).add
        (integrable_const (mid ^ 2))
    have h2Q : Integrable (fun x : ℝ ↦ (x - mid) ^ 2) Q := by
      have hsq : Integrable (fun x : ℝ ↦ x ^ 2) Q := by
        simpa [Real.norm_eq_abs, sq_abs] using
          hMemQ.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      have hid : (fun x : ℝ ↦ (x - mid) ^ 2) = fun x : ℝ ↦ x ^ 2 - 2 * mid * x + mid ^ 2 := by
        ext x; ring
      rw [hid]
      exact (hsq.sub ((hMemQ.integrable one_le_two).const_mul (2 * mid))).add
        (integrable_const (mid ^ 2))
    have hp2 : Integrable (fun x : ℝ ↦ p x * (x - mid) ^ 2) ξ :=
      (integrable_toReal_rnDeriv_mul_iff hPξ).mpr h2P
    have hq2 : Integrable (fun x : ℝ ↦ q x * (x - mid) ^ 2) ξ :=
      (integrable_toReal_rnDeriv_mul_iff hQξ).mpr h2Q
    have hv₀_ξ : Integrable (fun x ↦ (x - mid) ^ 2 * (p x + q x)) ξ := by
      have heq : (fun x ↦ (x - mid) ^ 2 * (p x + q x)) =
          fun x ↦ p x * (x - mid) ^ 2 + q x * (x - mid) ^ 2 := by ext x; ring
      rw [heq]; exact hp2.add hq2
    have hv_μ : Integrable v μ := hv₀_ξ.integrableOn.congr hae_v.symm
    have hcompl_u : ∫ x in Sᶜ, u x ∂ξ = 0 := by
      have hSc : Sᶜ = {mid} := compl_ne_eq_singleton mid
      rw [hSc, integral_singleton]
      simp [u]
    have hu_int : ∫ x, u x ∂μ = a := by
      have hadd := integral_add_compl hS hu_ξ
      rw [hcompl_u, add_zero] at hadd
      have heq : u = fun x ↦ p x * (x - mid) - q x * (x - mid) := by ext x; dsimp [u]; ring
      rw [hadd, heq, integral_sub hp1 hq1,
        integral_toReal_rnDeriv_mul hPξ, integral_toReal_rnDeriv_mul hQξ,
        integral_sub (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ mid)
          (hMemP.integrable one_le_two) (integrable_const mid),
        integral_sub (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ mid)
          (hMemQ.integrable one_le_two) (integrable_const mid),
        integral_const, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hmP, hmQ]
      dsimp [a, mid]; ring
    have hcompl_v : ∫ x in Sᶜ, ((x - mid) ^ 2 * (p x + q x)) ∂ξ = 0 := by
      have hSc : Sᶜ = {mid} := compl_ne_eq_singleton mid
      rw [hSc, integral_singleton]
      simp
    have hv_int : ∫ x, v x ∂μ = (2 * (σP ^ 2 + σQ ^ 2) + a ^ 2) / 2 := by
      rw [integral_congr_ae hae_v]
      have hadd := integral_add_compl hS hv₀_ξ
      rw [hcompl_v, add_zero] at hadd
      have heq : (fun x ↦ (x - mid) ^ 2 * (p x + q x)) =
          fun x ↦ p x * (x - mid) ^ 2 + q x * (x - mid) ^ 2 := by ext x; ring
      rw [hadd, heq, integral_add hp2 hq2,
        integral_toReal_rnDeriv_mul hPξ, integral_toReal_rnDeriv_mul hQξ,
        integral_sq_sub_eq_variance_add_sq hMemP mid,
        integral_sq_sub_eq_variance_add_sq hMemQ mid, hmP, hmQ, hσP, hσQ]
      dsimp [a, mid]; ring
    have hv_int_pos : 0 < ∫ x, v x ∂μ := by
      rw [hv_int]
      have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha_ne
      positivity
    let g : ℝ → ℝ := fun x ↦ 2 * (|p x - q x| / 2) ^ 2
    have hg_meas : Measurable g :=
      ((continuous_abs.measurable.comp ((P.measurable_rnDeriv ξ).ennreal_toReal.sub
        (Q.measurable_rnDeriv ξ).ennreal_toReal)).div_const 2).pow_const 2 |>.const_mul 2
    have hg_int_ξ : Integrable g ξ := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable 2 ?_
      filter_upwards [half_sum_rnDeriv_add_ae P Q] with x hx
      change (P.rnDeriv ξ x).toReal + (Q.rnDeriv ξ x).toReal = 2 at hx
      have h0 : 0 ≤ |p x - q x| / 2 := by positivity
      have habs_le : |p x - q x| ≤ p x + q x :=
        abs_sub_le_iff.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := Q.rnDeriv ξ x)],
          by linarith [ENNReal.toReal_nonneg (a := P.rnDeriv ξ x)]⟩
      have h1 : |p x - q x| / 2 ≤ 1 := by
        dsimp [p, q] at habs_le ⊢
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      dsimp [g]
      nlinarith
    have hae_uv : (fun x ↦ u x ^ 2 / v x) =ᵐ[μ] g := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hS]
      filter_upwards [half_sum_rnDeriv_add_ae P Q] with x hx hxS
      change (P.rnDeriv ξ x).toReal + (Q.rnDeriv ξ x).toReal = 2 at hx
      have hxne : x ≠ mid := hxS
      have hxm : x - mid ≠ 0 := sub_ne_zero.mpr hxne
      have hpq_pos : 0 < p x + q x := by dsimp [p, q]; linarith
      dsimp [u, v, g]
      have hv_eq : (if x ≠ mid ∧ 0 < p x + q x then (x - mid) ^ 2 * (p x + q x) else 1) =
          (x - mid) ^ 2 * (p x + q x) := by
        split_ifs with h
        · rfl
        · exact absurd ⟨hxne, hpq_pos⟩ h
      rw [hv_eq]
      have hdiv : ((x - mid) * (p x - q x)) ^ 2 / ((x - mid) ^ 2 * (p x + q x)) =
          (p x - q x) ^ 2 / (p x + q x) := by
        field_simp [hxm, hpq_pos.ne']
      rw [hdiv]
      dsimp [p, q] at hx ⊢
      rw [hx, div_pow, sq_abs]
      ring
    have huv_μ : Integrable (fun x ↦ u x ^ 2 / v x) μ := hg_int_ξ.integrableOn.congr hae_uv.symm
    have hsed := sedrakyan_integral hv_pos hu_μ hv_μ huv_μ hv_int_pos
    rw [hu_int, hv_int, integral_congr_ae hae_uv] at hsed
    have hset_le : ∫ x, g x ∂μ ≤ ∫ x, g x ∂ξ :=
      setIntegral_le_integral hg_int_ξ
        (Filter.Eventually.of_forall fun _ ↦ by dsimp [g]; positivity)
    have hg_int_val : ∫ x, g x ∂ξ = 2 * (triangularDisc P Q).toReal := by
      dsimp [g, p, q]
      rw [integral_const_mul, integral_sq_half_abs_sub_rnDeriv]
    have hden_pos : 0 < 2 * (σP ^ 2 + σQ ^ 2) + a ^ 2 := by
      have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha_ne
      positivity
    have hcomb : a ^ 2 / ((2 * (σP ^ 2 + σQ ^ 2) + a ^ 2) / 2) ≤
        2 * (triangularDisc P Q).toReal :=
      hsed.trans (hset_le.trans_eq hg_int_val)
    dsimp [a] at hcomb hden_pos
    rw [momentParamS_def, div_pow, sq_abs, Real.sq_sqrt hden_pos.le, div_le_iff₀ hden_pos]
    rw [div_le_iff₀ (half_pos hden_pos)] at hcomb
    linarith

/-- **Theorem 2 lower bound (Eq. (9), Eq. (26))**: under the hypotheses of Theorem 1,
every pair `(P, Q) ∈ 𝒫[m_P, σ_P; m_Q, σ_Q]` satisfies `D_f^{sym}(P, Q) ≥ g(s)`. -/
theorem symmFDiv_ge_binaryFDiv_momentParamS {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioi 0))
    (hmono : MonotoneOn (fun t ↦ deriv (binaryFDivReal f) t / t) (Set.Ioo (0 : ℝ) 1))
    {mP σP mQ σQ : ℝ} {P Q : Measure ℝ}
    (hpq : (P, Q) ∈ momentConstraintSet mP σP mQ σQ) :
    binaryFDiv f (momentParamS mP σP mQ σQ) ≤ symmFDiv f P Q := by
  obtain ⟨hP_prob, hQ_prob, _⟩ := (mem_momentConstraintSet).mp hpq
  have hs_le_sqrt : momentParamS mP σP mQ σQ ≤ Real.sqrt (triangularDisc P Q).toReal :=
    Real.le_sqrt_of_sq_le (momentParamS_sq_le_triangularDisc hpq)
  have hΔ_le_one : (triangularDisc P Q).toReal ≤ 1 := by
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (triangularDisc_le_one P Q)
    simpa using h1
  have hs_mem : momentParamS mP σP mQ σQ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨momentParamS_nonneg mP σP mQ σQ, momentParamS_le_one mP σP mQ σQ⟩
  have hsqrt_mem : Real.sqrt (triangularDisc P Q).toReal ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hΔ_le_one⟩
  calc binaryFDiv f (momentParamS mP σP mQ σQ)
      ≤ binaryFDiv f (Real.sqrt (triangularDisc P Q).toReal) :=
        (binaryFDiv_monoOn hf hf1 hf_diff) hs_mem hsqrt_mem hs_le_sqrt
    _ ≤ symmFDiv f P Q :=
        symmFDiv_ge_binaryFDiv_sqrt_triangularDisc hf hf1 hf_diff hf'_diff hmono P Q

/-- **Theorem 2 infimum inequality (Eq. (9))**:
`inf_{(P,Q) ∈ 𝒫[m_P, σ_P; m_Q, σ_Q]} D_f^{sym}(P, Q) ≥ g(s)`. -/
theorem sInf_symmFDiv_momentConstraintSet_ge {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioi 0))
    (hmono : MonotoneOn (fun t ↦ deriv (binaryFDivReal f) t / t) (Set.Ioo (0 : ℝ) 1))
    (mP σP mQ σQ : ℝ) :
    binaryFDiv f (momentParamS mP σP mQ σQ) ≤
      sInf {v : ℝ≥0∞ | ∃ pq ∈ momentConstraintSet mP σP mQ σQ, v = symmFDiv f pq.1 pq.2} := by
  refine le_sInf ?_
  rintro v ⟨⟨P, Q⟩, hpq, rfl⟩
  exact symmFDiv_ge_binaryFDiv_momentParamS hf hf1 hf_diff hf'_diff hmono hpq

/-- **Theorem 2 equal-variance tightness (Eqs. (12)–(13))**: when `σ_P = σ_Q = σ`,
`min_{(P,Q) ∈ 𝒫[m_P, σ; m_Q, σ]} D_f^{sym}(P, Q) = g(r)` with attainment at `(R_r, R_r†)`
(`lemma3MeasureLeft mP σ mQ`, `lemma3MeasureRight mP σ mQ`). -/
theorem sInf_symmFDiv_momentConstraintSet_eq_of_eq_var {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Ioi 0))
    (hmono : MonotoneOn (fun t ↦ deriv (binaryFDivReal f) t / t) (Set.Ioo (0 : ℝ) 1))
    (mP σ mQ : ℝ) :
    sInf {v : ℝ≥0∞ | ∃ pq ∈ momentConstraintSet mP σ mQ σ, v = symmFDiv f pq.1 pq.2} =
      binaryFDiv f (momentParamR mP σ mQ) := by
  apply le_antisymm
  · refine sInf_le ⟨(lemma3MeasureLeft mP σ mQ, lemma3MeasureRight mP σ mQ),
      lemma3Measure_mem_momentConstraintSet mP σ mQ, ?_⟩
    exact (symmFDiv_lemma3Measure hf.convexOn hf1 mP σ mQ).symm
  · rw [← momentParamS_eq_momentParamR]
    exact sInf_symmFDiv_momentConstraintSet_ge hf hf1 hf_diff hf'_diff hmono mP σ mQ σ

end MainTheoremsSection

end Papers.arxiv_2210_09571
