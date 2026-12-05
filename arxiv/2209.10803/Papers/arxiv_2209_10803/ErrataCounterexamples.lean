module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Garg, Neeraj Misra, "A unified study
   for estimation of order restricted location/scale parameters under the generalized Pitman
   nearness criterion", arXiv:2209.10803, https://arxiv.org/abs/2209.10803. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_10803.LocationNormal
public import Papers.arxiv_2209_10803.LocationExponential
public import Papers.arxiv_2209_10803.ScaleGamma
public import Papers.arxiv_2209_10803.ScalePower

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Density

/-!
# Errata Counterexamples for Garg and Misra (`arXiv:2209.10803`)

Counterexamples under all standing assumptions of `arXiv:2209.10803` (see
`README.md#formalization-notes`):
* **Erratum 1** (`Lemma 3.1`, `Lemma 4.1`, `Theorem 3.1.1`): `W_loc_disc`, `μ_unif_sym`
  (`μ_unif_sym_def`), `erratum1a_locCondGPN_eq_half`, `μ_gap_loc` (`μ_gap_loc_def`),
  `erratum1b_locCondGPN_eq_half`, `f_box`, `f_box_cond_props`, `erratum1c_f_box_gpn_eq_half`,
  `erratum1c_normal_not_isGenPitmanNearer`, `W_scale_disc`, `μ_scale_unif` (`μ_scale_unif_def`),
  `erratum1d_scale_disc_gpn_eq_half`, `μ_gap_scale` (`μ_gap_scale_def`),
  `erratum1d_gap_scale_gpn_eq_half`.
* **Errata 2–5**: `erratum2_gpn_lt_half`, `erratum2_not_isGenPitmanNearer`, `erratum3_alpha_zero`,
  `erratum4_ueStar_eq_ue`, `erratum5_311_caseIII_iv`, `erratum5_311_caseIV_iv`, `erratum5_312_iii`,
  `erratum5_312_iv`, `erratum5_322_iii`, `erratum5_412_ii`, `erratum5_422_ii`.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2209_10803

private lemma quantile_half_eq_of_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℝ}
    (hge : (1 / 2 : ℝ) ≤ μ.real (Iic m)) (hlt : ∀ x < m, μ.real (Iic x) < 1 / 2) :
    μ.quantile (1 / 2) = m := by
  refine le_antisymm
    ((Measure.quantile_le_iff μ (by norm_num) (by norm_num)).2 (by rwa [cdf_eq_real])) ?_
  by_contra hq; have hlt' := hlt _ (not_le.1 hq)
  rw [← cdf_eq_real, ← Measure.lt_quantile_iff μ (by norm_num) (by norm_num)] at hlt'
  exact lt_irrefl _ hlt'
private lemma integrable_ite_Ioo (a b c : ℝ) :
    Integrable (fun y : ℝ ↦ if y ∈ Ioo a b then c else 0) volume := by
  rw [show (fun y ↦ if y ∈ Ioo a b then c else (0 : ℝ)) = (Ioo a b).indicator fun _ ↦ c by
    ext y; simp [Set.indicator]]
  exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
private lemma setIntegral_ite_Ioo (a b c : ℝ) {S : Set ℝ} :
    ∫ y in S, (if y ∈ Ioo a b then c else 0) = volume.real (S ∩ Ioo a b) * c := by
  rw [show (fun y ↦ if y ∈ Ioo a b then c else (0 : ℝ)) = (Ioo a b).indicator fun _ ↦ c by
    ext y; simp [Set.indicator], setIntegral_indicator measurableSet_Ioo, setIntegral_const,
    smul_eq_mul]
private lemma real_withDensity_Ioo {a b c : ℝ} (hc : 0 ≤ c) {S : Set ℝ} (hS : MeasurableSet S) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (if y ∈ Ioo a b then c else 0)).real S =
      volume.real (S ∩ Ioo a b) * c := by
  rw [TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ fun y ↦ by dsimp; split_ifs <;> [exact hc; exact le_rfl]) hS
      (integrable_ite_Ioo a b c).integrableOn.aestronglyMeasurable.aemeasurable,
    setIntegral_ite_Ioo]
private lemma real_withDensity_twoIoo (a₁ b₁ a₂ b₂ c : ℝ) (hc : 0 ≤ c) (hb : b₁ ≤ a₂)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (volume.withDensity fun y ↦
        ENNReal.ofReal (if y ∈ Ioo a₁ b₁ ∪ Ioo a₂ b₂ then c else 0)).real S =
      volume.real (S ∩ Ioo a₁ b₁) * c + volume.real (S ∩ Ioo a₂ b₂) * c := by
  have heq : (fun y : ℝ ↦ if y ∈ Ioo a₁ b₁ ∪ Ioo a₂ b₂ then c else (0 : ℝ)) =
      fun y ↦ (if y ∈ Ioo a₁ b₁ then c else 0) + (if y ∈ Ioo a₂ b₂ then c else 0) := by
    ext y; by_cases h1 : y ∈ Ioo a₁ b₁ <;> by_cases h2 : y ∈ Ioo a₂ b₂
    · linarith [h1.2, h2.1]
    all_goals simp only [mem_union, h1, h2, or_true, or_false, ↓reduceIte, add_zero, zero_add]
  have hi1 := (integrable_ite_Ioo a₁ b₁ c).integrableOn (s := S)
  have hi2 := (integrable_ite_Ioo a₂ b₂ c).integrableOn (s := S)
  rw [TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ fun y ↦ by dsimp; split_ifs <;> [exact hc; exact le_rfl]) hS
      (by rw [heq]; exact (hi1.add hi2).aestronglyMeasurable.aemeasurable),
    setIntegral_congr_fun hS (fun y _ ↦ congrFun heq y),
    integral_add hi1 hi2, setIntegral_ite_Ioo, setIntegral_ite_Ioo]
private lemma volume_real_Iic_inter_Ioo (x a b : ℝ) :
    volume.real (Iic x ∩ Ioo a b) = max (min x b - a) 0 := by
  rcases lt_or_ge x b with hxb | hbx
  · rw [show Iic x ∩ Ioo a b = Ioc a x by ext y; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hxb⟩⟩, Real.volume_real_Ioc, min_eq_left hxb.le]
  · rw [show Iic x ∩ Ioo a b = Ioo a b from inter_eq_right.2 fun _ h ↦ h.2.le.trans hbx,
      Real.volume_real_Ioo, min_eq_right hbx]
private lemma unif_Ioo_props {a b c : ℝ} (hab : a < b) (hc : 0 < c) (hvol : (b - a) * c = 1) :
    let μ := volume.withDensity fun y ↦ ENNReal.ofReal (if y ∈ Ioo a b then c else 0)
    IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ.quantile (1 / 2) = (a + b) / 2 ∧
      HasStrictMedianNeighborhood μ ((a + b) / 2) := by
  intro μ
  have hp : IsProbabilityMeasure μ := ⟨(ENNReal.toReal_eq_one_iff _).1 <| by
    rw [← measureReal_def, real_withDensity_Ioo hc.le MeasurableSet.univ, univ_inter,
      Real.volume_real_Ioo, max_eq_left (sub_pos.2 hab).le, hvol]⟩
  refine ⟨hp, ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩,
    quantile_half_eq_of_cdf μ (by
      rw [real_withDensity_Ioo hc.le measurableSet_Iic, volume_real_Iic_inter_Ioo,
        min_eq_left (by linarith), max_eq_left (by linarith)]; linarith) fun x hx ↦ by
      rw [real_withDensity_Ioo hc.le measurableSet_Iic, volume_real_Iic_inter_Ioo]
      rcases le_or_gt (min x b - a) 0 with h | h
      · rw [max_eq_right h, zero_mul]; norm_num
      · rw [max_eq_left h.le]; nlinarith [min_le_left x b],
    hasStrictMedianNeighborhood_withDensity_of_pos_Ioo (a := a) (b := b)
      (Measurable.ite measurableSet_Ioo measurable_const measurable_const)
      ⟨by linarith, by linarith⟩ fun x hx ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]; exact hc⟩
private lemma twoIoo_gap_props {a₁ b₁ a₂ b₂ c : ℝ} (hc : 0 < c) (h1 : a₁ < b₁) (hb : b₁ ≤ a₂)
    (h2 : a₂ < b₂) (hm1 : (b₁ - a₁) * c = 1 / 2) (hm2 : (b₂ - a₂) * c = 1 / 2) :
    let μ := volume.withDensity fun y ↦ ENNReal.ofReal (if y ∈ Ioo a₁ b₁ ∪ Ioo a₂ b₂ then c else 0)
    IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ.quantile (1 / 2) = b₁ := by
  intro μ
  have hp : IsProbabilityMeasure μ := ⟨(ENNReal.toReal_eq_one_iff _).1 <| by
    rw [← measureReal_def, real_withDensity_twoIoo a₁ b₁ a₂ b₂ c hc.le hb MeasurableSet.univ,
      univ_inter, univ_inter, Real.volume_real_Ioo, Real.volume_real_Ioo,
      max_eq_left (sub_pos.2 h1).le, max_eq_left (sub_pos.2 h2).le]; linarith⟩
  refine ⟨hp, ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩,
    quantile_half_eq_of_cdf μ (by
      rw [real_withDensity_twoIoo a₁ b₁ a₂ b₂ c hc.le hb measurableSet_Iic,
        volume_real_Iic_inter_Ioo, volume_real_Iic_inter_Ioo, min_eq_right le_rfl,
        max_eq_left (sub_pos.2 h1).le, hm1]
      linarith [mul_nonneg (le_max_right (min b₁ b₂ - a₂) 0) hc.le]) fun x hx ↦ by
      rw [real_withDensity_twoIoo a₁ b₁ a₂ b₂ c hc.le hb measurableSet_Iic,
        volume_real_Iic_inter_Ioo, volume_real_Iic_inter_Ioo,
        min_eq_left (hx.le.trans (hb.trans h2.le)), max_eq_right (by linarith : x - a₂ ≤ 0),
        zero_mul, add_zero]
      rcases le_or_gt (min x b₁ - a₁) 0 with h | h
      · rw [max_eq_right h, zero_mul]; norm_num
      · rw [max_eq_left h.le]; nlinarith [min_le_left x b₁]⟩
private lemma withDensity_Iic_zero_of_pos {f : ℝ → ℝ} (h0 : ∀ y ≤ 0, f y = 0) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) (Iic 0) = 0 := by
  rw [withDensity_apply _ measurableSet_Iic, setLIntegral_congr_fun measurableSet_Iic
      (g := fun _ ↦ 0) fun y hy ↦ by rw [h0 y (mem_Iic.1 hy), ENNReal.ofReal_zero], lintegral_zero]
private lemma withDensity_Ioo_gpn_half {a b c : ℝ} (hc : 0 ≤ c) (x₀ : ℝ) (hax : a < x₀)
    (hxb : x₀ ≤ b) (hvol : (b - x₀) * c = 1 / 2) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hlo : ∀ y ∈ Ioo a b, y < x₀ → g y < f y)
    (hhi : ∀ y ∈ Ioo a b, x₀ ≤ y → f y < g y) :
    let μ := volume.withDensity fun y ↦ ENNReal.ofReal (if y ∈ Ioo a b then c else 0)
    μ.real {y | f y < g y} + (1 / 2 : ℝ) * μ.real {y | f y = g y} = 1 / 2 := by
  intro μ
  rw [real_withDensity_Ioo hc (measurableSet_lt hf hg),
    real_withDensity_Ioo hc (measurableSet_eq_fun hf hg),
    show {y | f y < g y} ∩ Ioo a b = Ico x₀ b by
      ext y; exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨not_lt.1 fun hy ↦ (show f y < g y from h).not_gt
        (hlo y ⟨h1, h2⟩ hy), h2⟩, fun ⟨hx, h2⟩ ↦ ⟨hhi y ⟨hax.trans_le hx, h2⟩ hx,
        hax.trans_le hx, h2⟩⟩,
    show {y | f y = g y} ∩ Ioo a b = ∅ from eq_empty_iff_forall_notMem.2 fun y ⟨h, hy⟩ ↦
      (lt_or_ge y x₀).elim (fun hlt ↦ (hlo y hy hlt).ne' h) (fun hge ↦ (hhi y hy hge).ne h),
    Real.volume_real_Ico, max_eq_left (sub_nonneg.2 hxb), measureReal_empty, hvol]; ring
private lemma withDensity_twoIoo_gpn_half {a₁ b₁ a₂ b₂ c : ℝ} (hc : 0 ≤ c) (hb : b₁ ≤ a₂)
    (h1 : a₁ ≤ b₁) (hm1 : (b₁ - a₁) * c = 1 / 2) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf1 : ∀ y ∈ Ioo a₁ b₁, f y < g y) (hf2 : ∀ y ∈ Ioo a₂ b₂, g y < f y) :
    let μ := volume.withDensity fun y ↦ ENNReal.ofReal (if y ∈ Ioo a₁ b₁ ∪ Ioo a₂ b₂ then c else 0)
    μ.real {y | f y < g y} + (1 / 2 : ℝ) * μ.real {y | f y = g y} = 1 / 2 := by
  intro μ
  rw [real_withDensity_twoIoo a₁ b₁ a₂ b₂ c hc hb (measurableSet_lt hf hg),
    real_withDensity_twoIoo a₁ b₁ a₂ b₂ c hc hb (measurableSet_eq_fun hf hg),
    show {y | f y < g y} ∩ Ioo a₁ b₁ = Ioo a₁ b₁ from inter_eq_right.2 hf1,
    show {y | f y < g y} ∩ Ioo a₂ b₂ = ∅ from eq_empty_iff_forall_notMem.2 fun y ⟨h, hy⟩ ↦
      (show f y < g y from h).not_gt (hf2 y hy),
    show {y | f y = g y} ∩ Ioo a₁ b₁ = ∅ from eq_empty_iff_forall_notMem.2 fun y ⟨h, hy⟩ ↦
      (hf1 y hy).ne h,
    show {y | f y = g y} ∩ Ioo a₂ b₂ = ∅ from eq_empty_iff_forall_notMem.2 fun y ⟨h, hy⟩ ↦
      (hf2 y hy).ne' h,
    Real.volume_real_Ioo, max_eq_left (sub_nonneg.2 h1), measureReal_empty]; linarith
private lemma not_isGenPitmanNearer_of_forall_eq_half {Ω Θ : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {L : Θ → ℝ → ℝ} {S : Set Θ} {δ₁ δ₂ : Ω → ℝ}
    (h : ∀ θ ∈ S, genPitmanNearness P L δ₁ δ₂ θ = 1 / 2) : ¬ IsGenPitmanNearer P L S δ₁ δ₂ := by
  intro hn; obtain ⟨_, θ, hθ, hlt⟩ := (isGenPitmanNearer_iff ..).1 hn; linarith [h θ hθ]
private lemma gpn_eq_half_of_eq {Ω Θ : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} (hP : ∀ θ, IsProbabilityMeasure (P θ)) {δ₁ δ₂ : Ω → ℝ}
    (heq : δ₁ = δ₂) (S : Set Θ) (L : Θ → ℝ → ℝ) :
    (∀ θ, genPitmanNearness P L δ₁ δ₂ θ = 1 / 2) ∧ ¬ IsGenPitmanNearer P L S δ₁ δ₂ :=
  have h : ∀ θ, genPitmanNearness P L δ₁ δ₂ θ = 1 / 2 := fun θ ↦ by
    have _ := hP θ; rw [heq, genPitmanNearness_self]
  ⟨h, not_isGenPitmanNearer_of_forall_eq_half fun θ _ ↦ h θ⟩

/-- Discontinuous general location loss `W_loc_disc(t) = 10 - t` (`t < 0`), `t` (`t ≥ 0`). -/
def W_loc_disc (t : ℝ) : ℝ := if t < 0 then 10 - t else t
/-- Unapplied unfolding lemma for `W_loc_disc`. -/
theorem W_loc_disc_def : W_loc_disc = fun t ↦ if t < 0 then 10 - t else t := by rfl
/-- Pointwise unfolding lemma for `W_loc_disc`. -/
@[simp] theorem W_loc_disc_apply (t : ℝ) : W_loc_disc t = if t < 0 then 10 - t else t := by rfl

/-- `W_loc_disc` satisfies `IsGeneralLocationLoss`. -/
theorem isGeneralLocationLoss_W_loc_disc : IsGeneralLocationLoss W_loc_disc where
  nonneg t := by rw [W_loc_disc_apply]; split_ifs <;> linarith
  zero_eq := by simp
  strictAntiOn_Iio _ ha _ hb _ := by
    rw [W_loc_disc_apply, W_loc_disc_apply]; split_ifs <;> linarith [mem_Iio.1 ha, mem_Iio.1 hb]
  strictMonoOn_Ioi _ ha _ hb _ := by
    rw [W_loc_disc_apply, W_loc_disc_apply]; split_ifs <;> linarith [mem_Ioi.1 ha, mem_Ioi.1 hb]

private lemma measurable_W_loc_disc : Measurable W_loc_disc :=
  Measurable.ite measurableSet_Iio (measurable_const.sub measurable_id) measurable_id

/-- Symmetric uniform distribution on `(-1, 1)` for Erratum 1(a). -/
def μ_unif_sym : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (if y ∈ Ioo (-1 : ℝ) 1 then 1 / 2 else 0)
/-- Unfolding lemma for `μ_unif_sym`. -/
theorem μ_unif_sym_def : μ_unif_sym =
    volume.withDensity fun y ↦ ENNReal.ofReal (if y ∈ Ioo (-1 : ℝ) 1 then 1 / 2 else 0) := by rfl

/-- `μ_unif_sym` is atomless, probability, with median `0` and strict median neighborhood. -/
theorem μ_unif_sym_props :
    IsProbabilityMeasure μ_unif_sym ∧ NullSingletonClass μ_unif_sym ∧
      μ_unif_sym.quantile (1 / 2) = 0 ∧ HasStrictMedianNeighborhood μ_unif_sym 0 := by
  simpa only [← μ_unif_sym_def, show ((-1 : ℝ) + 1) / 2 = 0 by norm_num] using
    unif_Ioo_props (a := -1) (b := 1) (c := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- **Erratum 1(a)**: `μ_unif_sym` and `W_loc_disc` at `c₁ = -1 < c₂ = 0` give `GPN = 1/2`. -/
theorem erratum1a_locCondGPN_eq_half :
    locCondGPN μ_unif_sym W_loc_disc 0 (-1) = 1 / 2 ∧
      (-1 : ℝ) < 0 ∧ (0 : ℝ) ≤ μ_unif_sym.quantile (1 / 2) := by
  refine ⟨?_, by norm_num, by linarith [μ_unif_sym_props.2.2.1]⟩
  rw [locCondGPN_def, μ_unif_sym_def]
  refine withDensity_Ioo_gpn_half (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
    (measurable_W_loc_disc.comp (measurable_sub_const 0))
    (measurable_W_loc_disc.comp (measurable_sub_const (-1)))
    (fun s hs _ ↦ by
      simp only [sub_zero, sub_neg_eq_add, W_loc_disc_apply]; split_ifs <;> linarith [hs.1, hs.2])
    (fun s hs _ ↦ by
      simp only [sub_zero, sub_neg_eq_add, W_loc_disc_apply]; split_ifs <;> linarith [hs.1, hs.2])

/-- Bimodal distribution on `(-2, -1) ∪ (1, 2)` lacking strict median neighborhood at `-1`. -/
def μ_gap_loc : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (if y ∈ Ioo (-2 : ℝ) (-1) ∪ Ioo 1 2 then 1 / 2 else 0)
/-- Unfolding lemma for `μ_gap_loc`. -/
theorem μ_gap_loc_def : μ_gap_loc = volume.withDensity
    fun y ↦ ENNReal.ofReal (if y ∈ Ioo (-2 : ℝ) (-1) ∪ Ioo 1 2 then 1 / 2 else 0) := by rfl

/-- `μ_gap_loc` is an atomless probability measure with median `-1`. -/
theorem μ_gap_loc_props :
    IsProbabilityMeasure μ_gap_loc ∧ NullSingletonClass μ_gap_loc ∧
      μ_gap_loc.quantile (1 / 2) = -1 := by
  simpa only [← μ_gap_loc_def] using
    twoIoo_gap_props (a₁ := -2) (b₁ := -1) (a₂ := 1) (b₂ := 2) (c := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Erratum 1(b)**: under `|·|`, `μ_gap_loc` at `c₂ = -1 < c₁ = 1` gives `GPN = 1 / 2`. -/
theorem erratum1b_locCondGPN_eq_half :
    IsGeneralLocationLoss (fun t : ℝ ↦ |t|) ∧ ContinuousAt (fun t : ℝ ↦ |t|) 0 ∧
      μ_gap_loc.quantile (1 / 2) ≤ (-1 : ℝ) ∧ (-1 : ℝ) < 1 ∧
      locCondGPN μ_gap_loc (fun t ↦ |t|) (-1) 1 = 1 / 2 := by
  refine ⟨isGeneralLocationLoss_abs, continuous_abs.continuousAt,
    by linarith [μ_gap_loc_props.2.2], by norm_num, ?_⟩
  rw [locCondGPN_def, μ_gap_loc_def]
  refine withDensity_twoIoo_gpn_half (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (continuous_abs.comp (continuous_sub_right _)).measurable
    (continuous_abs.comp (continuous_sub_right _)).measurable
    (fun s hs ↦ by rw [abs_of_neg (by linarith [hs.2]), abs_of_neg (by linarith [hs.2])]; linarith)
    (fun s hs ↦ by rw [abs_of_pos (by linarith [hs.1]), abs_of_pos (by linarith [hs.1])]; linarith)

/-- Uniform density `1/4` on `(-1, 1) × (-1, 1)` for Erratum 1(c). -/
def f_box (p : ℝ × ℝ) : ℝ := if p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 then 1 / 4 else 0
/-- Unapplied unfolding lemma for `f_box`. -/
theorem f_box_def :
    f_box = fun p ↦ if p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 then 1 / 4 else 0 := by rfl
/-- Pointwise unfolding lemma for `f_box`. -/
@[simp] theorem f_box_apply (p : ℝ × ℝ) :
    f_box p = if p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 then 1 / 4 else 0 := by rfl

/-- `f_box` is a valid bivariate probability density on `ℝ × ℝ`. -/
theorem isBivariateDensity_f_box : IsBivariateDensity f_box := by
  refine isBivariateDensity_iff.2 ⟨fun p ↦ by rw [f_box_apply]; split_ifs <;> norm_num,
    Measurable.ite (measurableSet_Ioo.prod measurableSet_Ioo) measurable_const measurable_const, ?_⟩
  let g : ℝ → ℝ := fun x ↦ if x ∈ Ioo (-1 : ℝ) 1 then 1 / 2 else 0
  rw [show f_box = fun p : ℝ × ℝ ↦ g p.1 * g p.2 by
      ext p; rw [f_box_apply]; dsimp [g]
      by_cases h1 : p.1 ∈ Ioo (-1 : ℝ) 1 <;> by_cases h2 : p.2 ∈ Ioo (-1 : ℝ) 1 <;>
        simp [h1, h2]; norm_num,
    Measure.volume_eq_prod, integral_prod_mul g g,
    show ∫ x, g x = 1 by rw [← setIntegral_univ, setIntegral_ite_Ioo, univ_inter,
      Real.volume_real_Ioo]; norm_num, mul_one]

private lemma f_box_slice_eq (lam t s : ℝ) :
    f_box (s, s + t - lam) =
      if s ∈ Ioo (max (-1 : ℝ) (-1 - t + lam)) (min 1 (1 - t + lam)) then 1 / 4 else 0 := by
  rw [f_box_apply]; simp only [mem_prod, mem_Ioo, max_lt_iff, lt_min_iff]
  exact if_congr ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩,
    fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ ↦ ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩⟩ rfl rfl

private lemma f_box_cond_params {lam t : ℝ} (hpos : 0 < locDiffPDF f_box lam t) :
    let a := max (-1 : ℝ) (-1 - t + lam); let b := min (1 : ℝ) (1 - t + lam)
    a < b ∧ a + b = lam - t ∧ locCondMeasure1 f_box lam t =
      volume.withDensity fun s ↦ ENNReal.ofReal (if s ∈ Ioo a b then (b - a)⁻¹ else 0) := by
  intro a b
  have hdiff : locDiffPDF f_box lam t = volume.real (Ioo a b) * (1 / 4) := by
    rw [locDiffPDF_def]; simp_rw [f_box_slice_eq lam t]
    rw [← setIntegral_univ, setIntegral_ite_Ioo, univ_inter]
  have hab : a < b := by
    by_contra hba; rw [Ioo_eq_empty hba, measureReal_empty, zero_mul] at hdiff; linarith
  have hdiff_eq : locDiffPDF f_box lam t = (b - a) / 4 := by
    rw [hdiff, Real.volume_real_Ioo, max_eq_left (sub_pos.2 hab).le]; ring
  refine ⟨hab, ?_, ?_⟩
  · dsimp [a, b]; rcases le_total (t - lam) 0 with h | h
    · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · rw [locCondMeasure1_def]; congr 1; ext s; rw [locCondPDF1_def, f_box_slice_eq, hdiff_eq]
    split_ifs
    · congr 1; field_simp [(sub_pos.2 hab).ne']
    · simp [zero_div]

/-- Conditional laws of `f_box` satisfy `HasStrictMedianNeighborhood` with median in `[-t/2, 1]`. -/
theorem f_box_cond_props :
    (∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f_box lam t →
      HasStrictMedianNeighborhood (locCondMeasure1 f_box lam t) (locCondMedian1 f_box lam t)) ∧
    (∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f_box lam t →
      locCondMedian1 f_box lam t ∈ Icc (-t / 2) 1) := by
  have hmed : ∀ lam t, 0 < locDiffPDF f_box lam t →
      locCondMedian1 f_box lam t = (lam - t) / 2 ∧
      HasStrictMedianNeighborhood (locCondMeasure1 f_box lam t) ((lam - t) / 2) := by
    intro lam t hpos; obtain ⟨hab, hsum, hmeas⟩ := f_box_cond_params hpos
    have hp := unif_Ioo_props hab (inv_pos.2 (sub_pos.2 hab)) (mul_inv_cancel₀ (sub_pos.2 hab).ne')
    dsimp only at hp
    rw [← hmeas, ← locCondMedian1_def, show (_ + _) / 2 = (lam - t) / 2 by rw [hsum]] at hp
    exact ⟨hp.2.2.1, hp.2.2.2⟩
  refine ⟨fun lam _ t hpos ↦ (hmed lam t hpos).1 ▸ (hmed lam t hpos).2, fun lam hlam t hpos ↦ ?_⟩
  obtain ⟨_, _, _⟩ := f_box_cond_params hpos
  rw [(hmed lam t hpos).1]; exact ⟨by linarith, by linarith [min_le_left (1 : ℝ) (1 - t + lam)]⟩

/-- **Erratum 1(c)**: for `f_box` and `W_loc_disc`, clamping `ψ t = -t/2 - 1` to `[-t/2, 1]` gives
`GPN = 1 / 2` at `(0, 0)`, refuting `IsGenPitmanNearerEverywhere` in Theorem 3.1.1. -/
theorem erratum1c_f_box_gpn_eq_half :
    let l : ℝ → ℝ := fun t ↦ -t / 2; let u : ℝ → ℝ := fun _ ↦ 1
    let ψ : ℝ → ℝ := fun t ↦ -t / 2 - 1
    (∀ t, max (l t) (min (ψ t) (u t)) = -t / 2) ∧
    ({p : ℝ × ℝ | l (p.2 - p.1) ≤ ψ (p.2 - p.1) ∧ ψ (p.2 - p.1) ≤ u (p.2 - p.1)} = ∅) ∧
    (0, 0) ∈ orderedLocationSet ∧
    genPitmanNearness (bivariateLocationMeasure f_box) (fun θ a ↦ W_loc_disc (a - θ.1))
      (fun p ↦ p.1 - (-(p.2 - p.1) / 2)) (fun p ↦ p.1 - (-(p.2 - p.1) / 2 - 1)) (0, 0) = 1 / 2 ∧
    ¬ IsGenPitmanNearerEverywhere (bivariateLocationMeasure f_box)
      (fun θ a ↦ W_loc_disc (a - θ.1)) orderedLocationSet
      (fun p ↦ p.1 - (-(p.2 - p.1) / 2)) (fun p ↦ p.1 - (-(p.2 - p.1) / 2 - 1)) := by
  have hgpn_eq : genPitmanNearness (bivariateLocationMeasure f_box)
      (fun θ a ↦ W_loc_disc (a - θ.1)) (fun p ↦ p.1 - (-(p.2 - p.1) / 2))
      (fun p ↦ p.1 - (-(p.2 - p.1) / 2 - 1)) (0, 0) = 1 / 2 := by
    rw [genPitmanNearness_location_first_eq_integral isBivariateDensity_f_box measurable_W_loc_disc
      (measurable_neg.div_const 2) ((measurable_neg.div_const 2).sub_const 1) (0, 0), sub_self]
    have hcond : ∀ t, locCondGPN (locCondMeasure1 f_box 0 t) W_loc_disc (-t / 2) (-t / 2 - 1) *
        locDiffPDF f_box 0 t = (1 / 2 : ℝ) * locDiffPDF f_box 0 t := fun t ↦ by
      rcases le_or_gt (locDiffPDF f_box 0 t) 0 with ht | hpos
      · rw [le_antisymm ht (locDiffPDF_nonneg isBivariateDensity_f_box 0 t), mul_zero, mul_zero]
      · obtain ⟨hab, hsum, hmeas⟩ := f_box_cond_params hpos
        set a := max (-1 : ℝ) (-1 - t + 0); set b := min (1 : ℝ) (1 - t + 0)
        have ha : -1 ≤ a := le_max_left _ _; have hb : b ≤ 1 := min_le_left _ _
        have hgpn := withDensity_Ioo_gpn_half (a := a) (b := b) (inv_pos.2 (sub_pos.2 hab)).le
          (-t / 2) (by linarith) (by linarith)
          (by rw [show b - -t / 2 = (b - a) / 2 by linarith]; field_simp [(sub_pos.2 hab).ne'])
          (f := fun s ↦ W_loc_disc (s - -t / 2)) (g := fun s ↦ W_loc_disc (s - (-t / 2 - 1)))
          (measurable_W_loc_disc.comp (measurable_sub_const _))
          (measurable_W_loc_disc.comp (measurable_sub_const _))
          (fun s hs _ ↦ by
            simp only [W_loc_disc_apply]; split_ifs <;> linarith [hs.1, hs.2, ha, hb, hsum])
          (fun s hs _ ↦ by
            simp only [W_loc_disc_apply]; split_ifs <;> linarith [hs.1, hs.2, ha, hb, hsum])
        rw [locCondGPN_def, hmeas]; dsimp at hgpn; rw [hgpn]
    simp_rw [hcond]
    rw [integral_const_mul, integral_locDiffPDF_eq_one isBivariateDensity_f_box, mul_one]
  refine ⟨fun t ↦ max_eq_left ((min_le_left _ _).trans (by linarith)), ?_, by simp, hgpn_eq, ?_⟩
  · ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; intro h; linarith
  · intro h; linarith [(isGenPitmanNearerEverywhere_iff ..).1 h (0, 0) (by simp), hgpn_eq]

/-- **Erratum 1(c) (refuting `IsGenPitmanNearer`)**: with `bivariateNormalZeroPDF 1 2 (1/2)`
(`α = 1`) and `W_loc_disc`, clamping `ψ = -1` to `[0, 0]` gives `GPN = 1/2` for all `θ`. -/
theorem erratum1c_normal_not_isGenPitmanNearer :
    let P := bivariateLocationMeasure (bivariateNormalZeroPDF 1 2 (1 / 2))
    (∀ lam ≥ 0, ∀ t, locCondMedian1 (bivariateNormalZeroPDF 1 2 (1 / 2)) lam t = 0) ∧
    (∀ θ, genPitmanNearness P (fun θ a ↦ W_loc_disc (a - θ.1))
      (fun p ↦ p.1 - (0 : ℝ)) (fun p ↦ p.1 - (-1 : ℝ)) θ = 1 / 2) ∧
    ¬ IsGenPitmanNearer P (fun θ a ↦ W_loc_disc (a - θ.1)) orderedLocationSet
      (fun p ↦ p.1 - (0 : ℝ)) (fun p ↦ p.1 - (-1 : ℝ)) := by
  have hα : bivNormAlpha 1 2 (1 / 2) = 1 := by rw [bivNormAlpha_apply, bivNormTauSq_apply]; norm_num
  have hcond : ∀ lam t, locCondGPN (locCondMeasure1 (bivariateNormalZeroPDF 1 2 (1 / 2)) lam t)
      W_loc_disc 0 (-1) = 1 / 2 := fun lam t ↦ by
    rw [locCondMeasure1_bivariateNormalZeroPDF (by norm_num) (by norm_num) (by norm_num),
      show (1 - bivNormAlpha 1 2 (1 / 2)) * (lam - t) = 0 by rw [hα]; simp]
    set v := bivNormCondVar 1 2 (1 / 2)
    have hv : v ≠ 0 := (bivNormCondVar_pos (by norm_num) (by norm_num) (by norm_num)).ne'
    have _ := nullSingletonClass_gaussianReal (μ := 0) hv
    rw [locCondGPN_def,
      show {s : ℝ | W_loc_disc (s - 0) < W_loc_disc (s - (-1))} = Ici 0 by
        ext s; simp only [mem_ofPred_eq, sub_zero, sub_neg_eq_add, W_loc_disc_apply, mem_Ici]
        exact ⟨fun h ↦ by by_contra hs; split_ifs at h <;> linarith,
          fun h ↦ by split_ifs <;> linarith⟩,
      show {s : ℝ | W_loc_disc (s - 0) = W_loc_disc (s - (-1))} = ∅ from
        eq_empty_iff_forall_notMem.2 fun s h ↦ by
          simp only [mem_ofPred_eq, sub_zero, sub_neg_eq_add, W_loc_disc_apply] at h
          split_ifs at h <;> linarith,
      measureReal_empty, mul_zero, add_zero,
      show Ici (0 : ℝ) = (Iic 0)ᶜ ∪ {0} by ext x; simp [le_iff_lt_or_eq, or_comm],
      measureReal_union (Set.disjoint_singleton_right.2 (by simp)) (measurableSet_singleton 0),
      show (gaussianReal 0 v).real {0} = 0 by simp [measureReal_def, measure_singleton],
      add_zero, measureReal_compl measurableSet_Iic, probReal_univ,
      ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 hv]; norm_num
  have hgpn : ∀ θ, genPitmanNearness (bivariateLocationMeasure (bivariateNormalZeroPDF 1 2 (1 / 2)))
      (fun θ a ↦ W_loc_disc (a - θ.1)) (fun p ↦ p.1 - (0 : ℝ)) (fun p ↦ p.1 - (-1 : ℝ)) θ =
      1 / 2 := fun θ ↦ by
    have hd := isBivariateDensity_bivariateNormalZeroPDF (σ₁ := 1) (σ₂ := 2) (ρ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [genPitmanNearness_location_first_eq_integral hd measurable_W_loc_disc
      measurable_const measurable_const]; simp_rw [hcond]
    rw [integral_const_mul, integral_locDiffPDF_eq_one hd, mul_one]
  exact ⟨fun lam _ t ↦ by
      rw [locCondMedian1_bivariateNormalZeroPDF (by norm_num) (by norm_num) (by norm_num), hα]
      simp, hgpn, not_isGenPitmanNearer_of_forall_eq_half fun θ _ ↦ hgpn θ⟩

/-- Discontinuous general scale loss `W_scale_disc(t) = 11 - t` (`t < 1`), `t - 1` (`t ≥ 1`). -/
def W_scale_disc (t : ℝ) : ℝ := if t < 1 then 11 - t else t - 1
/-- Unapplied unfolding lemma for `W_scale_disc`. -/
theorem W_scale_disc_def : W_scale_disc = fun t ↦ if t < 1 then 11 - t else t - 1 := by rfl
/-- Pointwise unfolding lemma for `W_scale_disc`. -/
@[simp] theorem W_scale_disc_apply (t : ℝ) :
    W_scale_disc t = if t < 1 then 11 - t else t - 1 := by rfl

/-- `W_scale_disc` satisfies `IsGeneralScaleLoss`. -/
theorem isGeneralScaleLoss_W_scale_disc : IsGeneralScaleLoss W_scale_disc where
  nonnegOn t _ := by rw [W_scale_disc_apply]; split_ifs <;> linarith
  one_eq := by simp
  strictAntiOn_Ioo _ ha _ hb _ := by
    rw [W_scale_disc_apply, W_scale_disc_apply]; split_ifs <;> linarith [ha.2, hb.2]
  strictMonoOn_Ioi _ ha _ hb _ := by
    rw [W_scale_disc_apply, W_scale_disc_apply]; split_ifs <;> linarith [mem_Ioi.1 ha, mem_Ioi.1 hb]

/-- Uniform distribution on `(1/2, 3/2)` for Erratum 1(d). -/
def μ_scale_unif : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (if y ∈ Ioo (1 / 2 : ℝ) (3 / 2) then 1 else 0)
/-- Unfolding lemma for `μ_scale_unif`. -/
theorem μ_scale_unif_def : μ_scale_unif =
    volume.withDensity fun y ↦ ENNReal.ofReal (if y ∈ Ioo (1 / 2 : ℝ) (3 / 2) then 1 else 0) :=
  by rfl

/-- `μ_scale_unif` is a positive atomless probability measure with median `1`. -/
theorem μ_scale_unif_props :
    IsProbabilityMeasure μ_scale_unif ∧ NullSingletonClass μ_scale_unif ∧
      μ_scale_unif (Iic 0) = 0 ∧ μ_scale_unif.quantile (1 / 2) = 1 ∧
      HasStrictMedianNeighborhood μ_scale_unif 1 := by
  have h := unif_Ioo_props (a := 1 / 2) (b := 3 / 2) (c := 1)
    (by norm_num) zero_lt_one (by norm_num)
  rw [← μ_scale_unif_def, show ((1 / 2 : ℝ) + 3 / 2) / 2 = 1 by norm_num] at h
  exact ⟨h.1, h.2.1, withDensity_Iic_zero_of_pos fun y hy ↦
    ite_eq_right_iff.mpr fun hm ↦ by linarith [hm.1], h.2.2.1, h.2.2.2⟩

/-- **Erratum 1(d) (scale loss)**: `μ_scale_unif` and `W_scale_disc` give `GPN = 1/2`. -/
theorem erratum1d_scale_disc_gpn_eq_half :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≤ μ_scale_unif.quantile (1 / 2) ∧
      μ_scale_unif.real {y | W_scale_disc (y / 1) < W_scale_disc (y / (1 / 2))} +
        (1 / 2 : ℝ) * μ_scale_unif.real {y | W_scale_disc (y / 1) = W_scale_disc (y / (1 / 2))} =
        1 / 2 := by
  refine ⟨by norm_num, by norm_num, by linarith [μ_scale_unif_props.2.2.2.1], ?_⟩
  have hW : Measurable W_scale_disc := Measurable.ite measurableSet_Iio
    (measurable_const.sub measurable_id) (measurable_id.sub_const 1)
  rw [μ_scale_unif_def]
  refine withDensity_Ioo_gpn_half zero_le_one 1 (by norm_num) (by norm_num) (by norm_num)
    (hW.comp (measurable_div_const 1)) (hW.comp (measurable_div_const (1 / 2)))
    (fun y hy _ ↦ by simp only [div_one, W_scale_disc_apply]; split_ifs <;> linarith [hy.1, hy.2])
    (fun y hy _ ↦ by simp only [div_one, W_scale_disc_apply]; split_ifs <;> linarith [hy.1, hy.2])

/-- Bimodal positive distribution on `(1/2, 1) ∪ (2, 5/2)` lacking strict median neighborhood. -/
def μ_gap_scale : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (if y ∈ Ioo (1 / 2 : ℝ) 1 ∪ Ioo 2 (5 / 2) then 1 else 0)
/-- Unfolding lemma for `μ_gap_scale`. -/
theorem μ_gap_scale_def : μ_gap_scale = volume.withDensity
    fun y ↦ ENNReal.ofReal (if y ∈ Ioo (1 / 2 : ℝ) 1 ∪ Ioo 2 (5 / 2) then 1 else 0) := by rfl

/-- `μ_gap_scale` is a positive atomless probability measure with median `1`. -/
theorem μ_gap_scale_props :
    IsProbabilityMeasure μ_gap_scale ∧ NullSingletonClass μ_gap_scale ∧
      μ_gap_scale (Iic 0) = 0 ∧ μ_gap_scale.quantile (1 / 2) = 1 := by
  have h := twoIoo_gap_props (a₁ := 1 / 2) (b₁ := 1) (a₂ := 2) (b₂ := 5 / 2) (c := 1)
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← μ_gap_scale_def] at h
  exact ⟨h.1, h.2.1, withDensity_Iic_zero_of_pos fun y hy ↦
    ite_eq_right_iff.mpr fun hm ↦ by rcases hm with h' | h' <;> linarith [h'.1], h.2.2⟩

/-- **Erratum 1(d) (gap median)**: under `|t - 1|`, `μ_gap_scale` at `1 < 3` gives `GPN = 1/2`. -/
theorem erratum1d_gap_scale_gpn_eq_half :
    IsGeneralScaleLoss (fun t : ℝ ↦ |t - 1|) ∧ ContinuousAt (fun t : ℝ ↦ |t - 1|) 1 ∧
      μ_gap_scale.quantile (1 / 2) ≤ (1 : ℝ) ∧ (1 : ℝ) < 3 ∧
      μ_gap_scale.real {y | |y / 1 - 1| < |y / 3 - 1|} +
        (1 / 2 : ℝ) * μ_gap_scale.real {y | |y / 1 - 1| = |y / 3 - 1|} = 1 / 2 := by
  refine ⟨isGeneralScaleLoss_abs_sub_one,
    (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt,
    by linarith [μ_gap_scale_props.2.2.2], by norm_num, ?_⟩
  rw [μ_gap_scale_def]
  refine withDensity_twoIoo_gpn_half zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (continuous_abs.comp ((continuous_id.div_const 1).sub continuous_const)).measurable
    (continuous_abs.comp ((continuous_id.div_const 3).sub continuous_const)).measurable
    (fun y hy ↦ by
      have h2 := hy.2
      rw [div_one, abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith [hy.1])
    (fun y hy ↦ by
      have h1 := hy.1; have h2 := hy.2
      rw [div_one, abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith)

/-- Parameter check for Erratum 2 (`Example 3.1.1 Case III(i)`): `α = 4/3 > 1`. -/
theorem erratum2_bivNormAlpha_eq :
    bivNormAlpha 1 2 (4 / 5) = 4 / 3 ∧ 1 < bivNormAlpha 1 2 (4 / 5) ∧
      (0, 20) ∈ orderedLocationSet :=
  have h : bivNormAlpha 1 2 (4 / 5) = 4 / 3 := by
    rw [bivNormAlpha_apply, bivNormTauSq_apply]; norm_num
  ⟨h, by linarith, by simp⟩

/-- **Erratum 2 (`Example 3.1.1 Case III(i)`)**: for `(σ₁, σ₂, ρ) = (1, 2, 4/5)`, `W = |·|`, and
`θ = (0, 20) ∈ orderedLocationSet`, `GPN(δ_{1,HP}, δ_{1,PDT}; (0, 20)) < 1 / 2`. -/
theorem erratum2_gpn_lt_half :
    genPitmanNearness (bivariateLocationMeasure (bivariateNormalZeroPDF 1 2 (4 / 5)))
      (fun θ a ↦ |a - θ.1|) (bivNormEst1HP (bivNormAlpha 1 2 (4 / 5)))
      (bivNormEst1PDT (bivNormAlpha 1 2 (4 / 5))) (0, 20) < 1 / 2 := by
  have hα := erratum2_bivNormAlpha_eq.1; have hρ : |(4 / 5 : ℝ)| < 1 := by norm_num
  have hd := isBivariateDensity_bivariateNormalZeroPDF (σ₁ := 1) (σ₂ := 2) zero_lt_one
    (by norm_num) hρ
  let P := bivariateLocationMeasure (bivariateNormalZeroPDF 1 2 (4 / 5)) (0, 20)
  have _ := isProbabilityMeasure_bivariateLocationMeasure hd (0, 20)
  let μ₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, 20 + 2 * ((4 / 5 : ℝ) * p.1 + (3 / 5 : ℝ) * p.2))
  have hg_meas : Measurable g := by fun_prop
  have hP_eq : P = μ₀.map g := by
    rw [show P = bivariateLocationMeasure (bivariateNormalZeroPDF 1 2 (4 / 5)) (0, 20) from rfl,
      bivariateLocationMeasure_bivariateNormalZeroPDF_eq_map zero_lt_one (by norm_num) hρ _,
      bivariateStdGaussian_eq_map_prod_gaussianReal hρ.le,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext p <;> dsimp [g]
    · ring
    · rw [show (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hm1 : Measurable (bivNormEst1HP (4 / 3)) := by
    rw [show bivNormEst1HP (4 / 3) = fun q ↦ min q.1 ((4 / 3) * q.1 + (1 - 4 / 3) * q.2) from
      funext (bivNormEst1HP_apply _)]
    exact measurable_fst.min ((measurable_fst.const_mul _).add (measurable_snd.const_mul _))
  have hm2 : Measurable (bivNormEst1PDT (4 / 3)) := by
    rw [(bivNorm_example311_caseIII_eq (by norm_num : (1 : ℝ) < 4 / 3)).1,
      show bivNormEst1PNLEE = Prod.fst from funext bivNormEst1PNLEE_apply]; exact measurable_fst
  let S : Set (ℝ × ℝ) := {q | |bivNormEst1HP (4 / 3) q - 0| ≤ |bivNormEst1PDT (4 / 3) q - 0|}
  have hS_meas : MeasurableSet S := measurableSet_le
    (continuous_abs.measurable.comp (hm1.sub_const 0))
    (continuous_abs.measurable.comp (hm2.sub_const 0))
  have hS_split : genPitmanNearness (bivariateLocationMeasure (bivariateNormalZeroPDF 1 2 (4 / 5)))
      (fun θ a ↦ |a - θ.1|) (bivNormEst1HP (bivNormAlpha 1 2 (4 / 5)))
      (bivNormEst1PDT (bivNormAlpha 1 2 (4 / 5))) (0, 20) ≤ P.real S := by
    rw [genPitmanNearness_def, hα]
    let A₁ := {q : ℝ × ℝ | |bivNormEst1HP (4 / 3) q - 0| < |bivNormEst1PDT (4 / 3) q - 0|}
    let A₂ := {q : ℝ × ℝ | |bivNormEst1HP (4 / 3) q - 0| = |bivNormEst1PDT (4 / 3) q - 0|}
    calc P.real A₁ + 1 / 2 * P.real A₂ ≤ P.real A₁ + P.real A₂ := by
           linarith [measureReal_nonneg (μ := P) (s := A₂)]
      _ = P.real (A₁ ∪ A₂) := (measureReal_union
            (Set.disjoint_left.2 fun _ h1 h2 ↦ (show _ < _ from h1).ne h2)
            (measurableSet_eq_fun (continuous_abs.measurable.comp (hm1.sub_const 0))
              (continuous_abs.measurable.comp (hm2.sub_const 0)))).symm
      _ ≤ P.real S := measureReal_mono fun q hq ↦ by
           simp only [A₁, A₂, S, mem_union, mem_ofPred_eq] at hq ⊢; exact hq.elim le_of_lt le_of_eq
  have hpre_sub : g ⁻¹' S ⊆ {p : ℝ × ℝ | (2000 / 9 : ℝ) ≤ p.1 ^ 2 + p.2 ^ 2} ∪
      {p : ℝ × ℝ | (10000 / 765 : ℝ) ≤ p.1 ^ 2 + p.2 ^ 2} := by
    intro p hp
    have hp' : |p.1 - (1 / 3 : ℝ) * max 0 ((g p).2 - p.1)| ≤ |p.1| := by
      have hmem := hp; simp only [mem_preimage, mem_ofPred_eq, sub_zero, S] at hmem
      rw [bivNormEst1HP_eq_of_one_le (by norm_num),
        (bivNorm_example311_caseIII_eq (by norm_num : (1 : ℝ) < 4 / 3)).1,
        bivNormEst1PNLEE_apply] at hmem; norm_num at hmem; exact hmem
    set D := 20 + (3 / 5 : ℝ) * p.1 + (6 / 5 : ℝ) * p.2
    rw [show (g p).2 - p.1 = D by dsimp [g, D]; ring] at hp'
    rcases le_or_gt D 0 with hD | hD
    · left; have : (100 : ℝ) ≤ -3 * p.1 - 6 * p.2 := by dsimp [D] at hD; linarith
      change (2000 / 9 : ℝ) ≤ p.1 ^ 2 + p.2 ^ 2; nlinarith [sq_nonneg (-6 * p.1 - (-3) * p.2)]
    · right; rw [max_eq_right hD.le] at hp'
      have hD_le : D ≤ 6 * p.1 := by
        rcases le_or_gt p.1 0 with hp1 | hp1
        · rw [abs_of_nonpos hp1, abs_of_neg (by linarith)] at hp'; linarith
        · rw [abs_of_pos hp1] at hp'; linarith [(abs_le.1 hp').1]
      have : (100 : ℝ) ≤ 27 * p.1 - 6 * p.2 := by dsimp [D] at hD_le; linarith
      change (10000 / 765 : ℝ) ≤ p.1 ^ 2 + p.2 ^ 2; nlinarith [sq_nonneg (-6 * p.1 - 27 * p.2)]
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).1 (memLp_id_gaussianReal 2)
  have hsq_eq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    rw [variance_id_gaussianReal] at hv
    change (1 : ℝ) = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 - (∫ x : ℝ, x ∂gaussianReal 0 1) ^ 2 at hv
    rw [integral_id_gaussianReal] at hv; linarith
  have hmark : ∀ c : ℝ, c * μ₀.real {p : ℝ × ℝ | c ≤ p.1 ^ 2 + p.2 ^ 2} ≤ 2 := fun c ↦ by
    have hsum_eq : ∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) ∂μ₀ = 2 := by
      rw [integral_add (hsq_int.comp_fst _) (hsq_int.comp_snd _),
        integral_fun_fst (fun x : ℝ ↦ x ^ 2), integral_fun_snd (fun x : ℝ ↦ x ^ 2),
        probReal_univ, one_smul, hsq_eq]; ring
    simpa [hsum_eq] using mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun p : ℝ × ℝ ↦ by positivity :
        (0 : ℝ × ℝ → ℝ) ≤ᵐ[μ₀] fun p ↦ p.1 ^ 2 + p.2 ^ 2)
      ((hsq_int.comp_fst _).add (hsq_int.comp_snd _)) c
  rw [hP_eq, map_measureReal_apply hg_meas hS_meas] at hS_split
  exact hS_split.trans_lt ((measureReal_mono (μ := μ₀) hpre_sub).trans_lt
    ((measureReal_union_le _ _).trans_lt (by linarith [hmark (2000 / 9), hmark (10000 / 765)])))

/-- Negation of `IsGenPitmanNearer` for `δ_{1,HP}` vs `δ_{1,PDT}` in Example 3.1.1 Case III(i). -/
theorem erratum2_not_isGenPitmanNearer :
    ¬ IsGenPitmanNearer (bivariateLocationMeasure (bivariateNormalZeroPDF 1 2 (4 / 5)))
      (fun θ a ↦ |a - θ.1|) orderedLocationSet (bivNormEst1HP (bivNormAlpha 1 2 (4 / 5)))
      (bivNormEst1PDT (bivNormAlpha 1 2 (4 / 5))) := by
  intro h; linarith [((isGenPitmanNearer_iff ..).1 h).1 (0, 20) (by simp), erratum2_gpn_lt_half]

private lemma bivNorm_gpn_half_of_eq {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {δ₁ δ₂ : ℝ × ℝ → ℝ} (heq : δ₁ = δ₂) (k : ℝ × ℝ → ℝ) :
    (∀ (W : ℝ → ℝ) (θ : ℝ × ℝ), genPitmanNearness
      (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
      (fun θ a ↦ W (a - k θ)) δ₁ δ₂ θ = 1 / 2) ∧
    (∀ (W : ℝ → ℝ), ¬ IsGenPitmanNearer
      (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
      (fun θ a ↦ W (a - k θ)) orderedLocationSet δ₁ δ₂) :=
  let hg := fun W : ℝ → ℝ ↦ gpn_eq_half_of_eq (fun θ ↦ isProbabilityMeasure_bivariateLocationMeasure
    (isBivariateDensity_bivariateNormalZeroPDF hσ₁ hσ₂ hρ) θ) heq orderedLocationSet
    (fun θ a ↦ W (a - k θ))
  ⟨fun W θ ↦ (hg W).1 θ, fun W ↦ (hg W).2⟩

/-- **Erratum 3 (`Example 3.2.1` at `α = 0`)**: at `(σ₁, σ₂, ρ) = (2, 1, 1/2)`, `α = 0`,
`δ*_{2,PNLEE} = δ_{2,PNLEE}`, `GPN = 1/2`, and `¬ IsGenPitmanNearer`. -/
theorem erratum3_alpha_zero :
    bivNormAlpha 2 1 (1 / 2) = 0 ∧
    bivNormEst2PNLEEStar (bivNormAlpha 2 1 (1 / 2)) = bivNormEst2PNLEE ∧
    (∀ (W : ℝ → ℝ) (θ : ℝ × ℝ),
      genPitmanNearness (bivariateLocationMeasure (bivariateNormalZeroPDF 2 1 (1 / 2)))
        (fun θ a ↦ W (a - θ.2)) (bivNormEst2PNLEEStar (bivNormAlpha 2 1 (1 / 2)))
        bivNormEst2PNLEE θ = 1 / 2) ∧
    (∀ (W : ℝ → ℝ),
      ¬ IsGenPitmanNearer (bivariateLocationMeasure (bivariateNormalZeroPDF 2 1 (1 / 2)))
        (fun θ a ↦ W (a - θ.2)) orderedLocationSet
        (bivNormEst2PNLEEStar (bivNormAlpha 2 1 (1 / 2))) bivNormEst2PNLEE) := by
  have hα : bivNormAlpha 2 1 (1 / 2) = 0 := by rw [bivNormAlpha_apply, bivNormTauSq_apply]; norm_num
  have heq : bivNormEst2PNLEEStar (bivNormAlpha 2 1 (1 / 2)) = bivNormEst2PNLEE := by
    rw [hα, bivNormEst2PNLEEStar_zero]
  exact ⟨hα, heq, bivNorm_gpn_half_of_eq (by norm_num) zero_lt_one (by norm_num) heq Prod.snd⟩

/-- Parameter check for Erratum 4 (`Example 4.1.1(iii)`): `α₁ = log 2`, `α₂ = 1 - log 2`. -/
theorem erratum4_params :
    0 < Real.log 2 ∧ 0 < 1 - Real.log 2 ∧
      gammaMedian (Real.log 2 + (1 - Real.log 2)) = Real.log 2 :=
  ⟨Real.log_pos (by norm_num),
    sub_pos.2 (by linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]),
    by rw [add_sub_cancel, gammaMedian_one]⟩

/-- **Erratum 4 (`Example 4.1.1(iii)`)**: at `(log 2, 1 - log 2)`, `gammaEst1UEStar = gammaEst1UE`,
giving `GPN = 1/2` on `orderedScaleSet` and refuting `IsGenPitmanNearer`. -/
theorem erratum4_ueStar_eq_ue :
    (∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      gammaEst1UEStar (Real.log 2) (1 - Real.log 2) p = gammaEst1UE (Real.log 2) p) ∧
    (∀ (W : ℝ → ℝ) (θ : ℝ × ℝ), θ ∈ orderedScaleSet →
      genPitmanNearness
        (bivariateScaleMeasure (bivariateGammaZeroPDF (Real.log 2) (1 - Real.log 2)))
        (fun θ a ↦ W (a / θ.1)) (gammaEst1UEStar (Real.log 2) (1 - Real.log 2))
        (gammaEst1UE (Real.log 2)) θ = 1 / 2) ∧
    (∀ (W : ℝ → ℝ),
      ¬ IsGenPitmanNearer
        (bivariateScaleMeasure (bivariateGammaZeroPDF (Real.log 2) (1 - Real.log 2)))
        (fun θ a ↦ W (a / θ.1)) orderedScaleSet
        (gammaEst1UEStar (Real.log 2) (1 - Real.log 2)) (gammaEst1UE (Real.log 2))) := by
  have ⟨hα₁, hα₂, hmed⟩ := erratum4_params
  have hgpn : ∀ (W : ℝ → ℝ) (θ : ℝ × ℝ), θ ∈ orderedScaleSet →
      genPitmanNearness
        (bivariateScaleMeasure (bivariateGammaZeroPDF (Real.log 2) (1 - Real.log 2)))
        (fun θ a ↦ W (a / θ.1)) (gammaEst1UEStar (Real.log 2) (1 - Real.log 2))
        (gammaEst1UE (Real.log 2)) θ = 1 / 2 := fun W θ hθ ↦
    let hθ' := mem_orderedScaleSet_iff.1 hθ
    gammaEst1UEStar_gpn_eq_half_of_eq hα₁ hα₂ hmed W ⟨hθ'.1, hθ'.1.trans_le hθ'.2⟩
  exact ⟨fun p _ ↦ congrFun (gammaEst1UEStar_eq_ue_of_eq hmed) p, hgpn,
    fun W ↦ not_isGenPitmanNearer_of_forall_eq_half fun θ hθ ↦ hgpn W θ hθ⟩

/-- **Erratum 5.1 (`Ex. 3.1.1 Case III(iv)`)**: `ψ₁₀` recovers `bivNormEst1HP α` (`GPN = 1/2`). -/
theorem erratum5_311_caseIII_iv {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (hα : 1 < bivNormAlpha σ₁ σ₂ ρ) :
    let α := bivNormAlpha σ₁ σ₂ ρ; let ψ₁₀ : ℝ → ℝ := fun t ↦ if t < 0 then 0 else -(1 - α) * t
    Measurable ψ₁₀ ∧ (∀ t < 0, -(1 - α) * t ≤ ψ₁₀ t ∧ ψ₁₀ t ≤ 0) ∧
    (∀ t ≥ 0, ψ₁₀ t = -(1 - α) * t) ∧
    (∀ p : ℝ × ℝ, p.1 - ψ₁₀ (p.2 - p.1) = bivNormEst1HP α p) ∧
    (∀ (W : ℝ → ℝ) (θ : ℝ × ℝ),
      genPitmanNearness (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
        (fun θ a ↦ W (a - θ.1)) (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) (bivNormEst1HP α) θ = 1 / 2) ∧
    (∀ (W : ℝ → ℝ),
      ¬ IsGenPitmanNearer (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
        (fun θ a ↦ W (a - θ.1)) orderedLocationSet
        (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) (bivNormEst1HP α)) := by
  intro α ψ₁₀
  have heq : (fun p : ℝ × ℝ ↦ p.1 - ψ₁₀ (p.2 - p.1)) = bivNormEst1HP α := by
    ext p; rw [bivNormEst1HP_eq_of_one_le hα.le]; dsimp [ψ₁₀]; split_ifs with ht
    · rw [max_eq_left ht.le, mul_zero, sub_zero]
    · rw [max_eq_right (not_lt.1 ht)]; ring
  exact ⟨Measurable.ite measurableSet_Iio measurable_const (measurable_const_mul _),
    fun t ht ↦ by dsimp [ψ₁₀]; split_ifs; exact ⟨by nlinarith, le_rfl⟩,
    fun t ht ↦ by dsimp [ψ₁₀]; split_ifs <;> [linarith; rfl],
    fun p ↦ congrFun heq p, bivNorm_gpn_half_of_eq hσ₁ hσ₂ hρ heq Prod.fst⟩

/-- **Erratum 5.2 (`Ex. 3.1.1 Case IV(iv)`)**: `ψ₁₀(t) = max 0 (-t)` recovers `bivNormEst1PDT`. -/
theorem erratum5_311_caseIV_iv {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (hα : bivNormAlpha σ₁ σ₂ ρ < 0) :
    let α := bivNormAlpha σ₁ σ₂ ρ; let ψ₁₀ : ℝ → ℝ := fun t ↦ max 0 (-t)
    Measurable ψ₁₀ ∧ (∀ t < 0, -t ≤ ψ₁₀ t ∧ ψ₁₀ t ≤ -(1 - α) * t) ∧ (∀ t ≥ 0, ψ₁₀ t = 0) ∧
    (∀ p : ℝ × ℝ, p.1 - ψ₁₀ (p.2 - p.1) = bivNormEst1PDT α p) ∧
    (∀ (W : ℝ → ℝ) (θ : ℝ × ℝ),
      genPitmanNearness (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
        (fun θ a ↦ W (a - θ.1)) (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) (bivNormEst1PDT α) θ = 1 / 2) ∧
    (∀ (W : ℝ → ℝ),
      ¬ IsGenPitmanNearer (bivariateLocationMeasure (bivariateNormalZeroPDF σ₁ σ₂ ρ))
        (fun θ a ↦ W (a - θ.1)) orderedLocationSet
        (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) (bivNormEst1PDT α)) := by
  intro α ψ₁₀
  have heq : (fun p : ℝ × ℝ ↦ p.1 - ψ₁₀ (p.2 - p.1)) = bivNormEst1PDT α := by
    ext p; rw [(bivNorm_example311_caseIV_eq hα).2]
  exact ⟨measurable_const.max measurable_neg,
    fun t ht ↦ by dsimp [ψ₁₀]; rw [max_eq_right (neg_nonneg.2 ht.le)]; exact ⟨le_rfl, by nlinarith⟩,
    fun t ht ↦ by dsimp [ψ₁₀]; rw [max_eq_left (neg_nonpos.2 ht)],
    fun p ↦ congrFun heq p, bivNorm_gpn_half_of_eq hσ₁ hσ₂ hρ heq Prod.fst⟩

/-- **Erratum 5.3 (`Ex. 3.1.2(iii)`)**: no `ψ₁₀` satisfies the double inequality on the ray. -/
theorem erratum5_312_iii {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ¬ ∃ ψ₁₀ : ℝ → ℝ, ∀ t ≤ -(σ₁ ^ 2 / (σ₁ + σ₂)) * Real.log 2,
      σ₁ * Real.log 2 < ψ₁₀ t ∧ ψ₁₀ t ≤ -t + σHarm σ₁ σ₂ * Real.log 2 := by
  rintro ⟨ψ₁₀, h⟩; obtain ⟨hlt, hle⟩ := h (-(σ₁ ^ 2 / (σ₁ + σ₂)) * Real.log 2) le_rfl
  rw [σHarm_def] at hle; have hsum : σ₁ + σ₂ ≠ 0 := (add_pos hσ₁ hσ₂).ne'
  linarith [show -(-(σ₁ ^ 2 / (σ₁ + σ₂)) * Real.log 2) +
    (σ₁ * σ₂ / (σ₁ + σ₂)) * Real.log 2 = σ₁ * Real.log 2 by field_simp]

/-- **Erratum 5.4 (`Ex. 3.1.2(iv)`)**: `ψ₁₀(t) = max 0 (-t)` recovers `expEst1RMLE`. -/
theorem erratum5_312_iv {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let c := σHarm σ₁ σ₂ * Real.log 2; let ψ₁₀ : ℝ → ℝ := fun t ↦ max 0 (-t)
    Measurable ψ₁₀ ∧ (∀ t ≤ 0, -t ≤ ψ₁₀ t ∧ ψ₁₀ t ≤ -t + c) ∧
    (∀ t > 0, 0 ≤ ψ₁₀ t ∧ ψ₁₀ t ≤ c) ∧
    (∀ p : ℝ × ℝ, p.1 - ψ₁₀ (p.2 - p.1) = expEst1RMLE p) ∧
    (∀ (W : ℝ → ℝ) (θ : ℝ × ℝ),
      genPitmanNearness (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂))
        (fun θ a ↦ W (a - θ.1)) (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) expEst1RMLE θ = 1 / 2) ∧
    (∀ (W : ℝ → ℝ),
      ¬ IsGenPitmanNearer (bivariateLocationMeasure (bivariateExpZeroPDF σ₁ σ₂))
        (fun θ a ↦ W (a - θ.1)) orderedLocationSet
        (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) expEst1RMLE) := by
  intro c ψ₁₀
  have hc : 0 ≤ c := mul_nonneg (σHarm_pos hσ₁ hσ₂).le (Real.log_nonneg (by norm_num))
  have heq : (fun p : ℝ × ℝ ↦ p.1 - ψ₁₀ (p.2 - p.1)) = expEst1RMLE :=
    funext fun p ↦ (expEst1RMLE_eq_sub_max p).symm
  have hg := fun W : ℝ → ℝ ↦ gpn_eq_half_of_eq
    (fun θ ↦ isProbabilityMeasure_bivariateLocationMeasure
      (isBivariateDensity_bivariateExpZeroPDF hσ₁ hσ₂) θ)
    heq orderedLocationSet (fun θ a ↦ W (a - θ.1))
  exact ⟨measurable_const.max measurable_neg,
    fun t ht ↦ by dsimp [ψ₁₀]; rw [max_eq_right (neg_nonneg.2 ht)]; exact ⟨le_rfl, by linarith⟩,
    fun t ht ↦ by dsimp [ψ₁₀]; rw [max_eq_left (neg_nonpos.2 ht.le)]; exact ⟨le_rfl, hc⟩,
    fun p ↦ congrFun heq p, fun W θ ↦ (hg W).1 θ, fun W ↦ (hg W).2⟩

/-- **Erratum 5.5 (`Ex. 3.2.2(iii)`)**: no `ψ₂₀` satisfies the double inequality on the ray. -/
theorem erratum5_322_iii {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ¬ ∃ ψ₂₀ : ℝ → ℝ, ∀ t ≤ (σ₂ ^ 2 / (σ₁ + σ₂)) * Real.log 2,
      max 0 t + σHarm σ₁ σ₂ * Real.log 2 ≤ ψ₂₀ t ∧ ψ₂₀ t < σ₂ * Real.log 2 := by
  rintro ⟨ψ₂₀, h⟩; let t₀ := (σ₂ ^ 2 / (σ₁ + σ₂)) * Real.log 2
  have ht₀ : 0 ≤ t₀ := mul_nonneg (div_nonneg (sq_nonneg _) (add_pos hσ₁ hσ₂).le)
    (Real.log_nonneg (by norm_num))
  obtain ⟨hle, hlt⟩ := h t₀ le_rfl; rw [max_eq_right ht₀, σHarm_def] at hle
  have hsum : σ₁ + σ₂ ≠ 0 := (add_pos hσ₁ hσ₂).ne'
  linarith [show t₀ + σ₁ * σ₂ / (σ₁ + σ₂) * Real.log 2 = σ₂ * Real.log 2 by
    dsimp [t₀]; field_simp; ring]

/-- **Erratum 5.6 (`Example 4.1.2(ii)`)**: no `ψ₁₀` satisfies the double inequality on `(0, t₀]`. -/
theorem erratum5_412_ii {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ¬ ∃ ψ₁₀ : ℝ → ℝ, ∀ t, 0 < t → t ≤ (2 : ℝ) ^ (α₂ / (α₁ * (α₁ + α₂))) →
      (2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 t ≤ ψ₁₀ t ∧ ψ₁₀ t < (2 : ℝ) ^ α₁⁻¹ := by
  rintro ⟨ψ₁₀, h⟩; let t₀ := (2 : ℝ) ^ (α₂ / (α₁ * (α₁ + α₂)))
  have ht₀ : 1 < t₀ := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < α₂ / (α₁ * (α₁ + α₂)))
  obtain ⟨hle, hlt⟩ := h t₀ (zero_lt_one.trans ht₀) le_rfl; rw [max_eq_right ht₀.le] at hle
  linarith [show (2 : ℝ) ^ (α₁ + α₂)⁻¹ * t₀ = (2 : ℝ) ^ α₁⁻¹ by
    dsimp [t₀]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; field_simp [hα₁.ne', (add_pos hα₁ hα₂).ne']]

/-- **Erratum 5.7 (`Example 4.2.2(ii)`)**: no `ψ₂₀` satisfies the double inequality on `(0, t₀]`. -/
theorem erratum5_422_ii {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ¬ ∃ ψ₂₀ : ℝ → ℝ, ∀ t, 0 < t → t ≤ (2 : ℝ) ^ (-(α₁ / (α₂ * (α₁ + α₂)))) →
      (2 : ℝ) ^ α₂⁻¹ < ψ₂₀ t ∧ ψ₂₀ t ≤ (2 : ℝ) ^ (α₁ + α₂)⁻¹ * max 1 t⁻¹ := by
  rintro ⟨ψ₂₀, h⟩; let t₀ := (2 : ℝ) ^ (-(α₁ / (α₂ * (α₁ + α₂))))
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (by norm_num) _
  have ht₀_lt : t₀ < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (neg_lt_zero.2 (by positivity : (0 : ℝ) < α₁ / (α₂ * (α₁ + α₂))))
  obtain ⟨hlt, hle⟩ := h t₀ ht₀_pos le_rfl
  rw [max_eq_right ((one_le_inv₀ ht₀_pos).2 ht₀_lt.le)] at hle
  linarith [show (2 : ℝ) ^ (α₁ + α₂)⁻¹ * t₀⁻¹ = (2 : ℝ) ^ α₂⁻¹ by
    dsimp [t₀]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; field_simp [hα₂.ne', (add_pos hα₁ hα₂).ne']; ring]

end Papers.arxiv_2209_10803
