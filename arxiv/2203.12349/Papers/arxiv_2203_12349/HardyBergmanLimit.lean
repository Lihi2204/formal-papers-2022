module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Functionals with extrema
   at reproducing kernels", arXiv:2203.12349, https://arxiv.org/abs/2203.12349, DOI:
   https://doi.org/10.1007/s00039-022-00608-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12349.HardyRadialDilation

import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyMaximal
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Hardy-to-Bergman Inclusion and Norm Limit (Sections 1 and 3)

Formalizes the Section 1 and Section 3 Hardy-to-Bergman embedding and boundary norm-limit results
of Aleksei Kulikov, *Functionals with extrema at reproducing kernels* (`arXiv:2203.12349`):

1. **Hardy-to-Bergman inclusion (`main.tex:219`)**:
   `integrable_norm_rpow_weightedBergman_of_diskHardySpace`, `hardyToWeightedBergman`
   ($H^p \hookrightarrow A^{p\alpha}_\alpha$ for $0 < p$ and $\alpha > 1$), and the uniform maximal
   estimate `norm_hardyToWeightedBergman_rpow_le`.
2. **Bergman-to-Hardy norm limit (`main.tex:220, 326`)**:
   `tendsto_norm_rpow_hardyToWeightedBergman` ($\|f\|_{A^{p\alpha}_\alpha}^{p\alpha} \to
   \|f\|_{H^p}^p$ as $\alpha \to 1^+$) and `tendsto_norm_hardyToWeightedBergman`
   ($\|f\|_{A^{p\alpha}_\alpha} \to \|f\|_{H^p}$ as $\alpha \to 1^+$).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2203.12349»`:

* `integrable_norm_rpow_weightedBergman_of_diskHardySpace`,
  `integral_norm_rpow_weightedBergman_le`, `hardyToWeightedBergman`, `hardyToWeightedBergman_def`,
  `hardyToWeightedBergman_apply_of_mem`, `hardyToWeightedBergman_apply_of_notMem`,
  `norm_hardyToWeightedBergman_rpow_le`
* `tendsto_norm_rpow_hardyToWeightedBergman`, `tendsto_norm_hardyToWeightedBergman`

## Source correspondence

* `main.tex` (`arXiv:2203.12349`):
  - Lines 217--221: `hardyToWeightedBergman`, `tendsto_norm_hardyToWeightedBergman`.
  - Line 326: `tendsto_norm_rpow_hardyToWeightedBergman`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2203_12349

private lemma diskHardy_sub_apply {p : ℝ} [Fact (0 < p)] (f g : Complex.DiskHardySpace p)
    (z : ℂ) : (f - g) z = f z - g z := by
  rw [Complex.DiskHardySpace.apply_eq_toPolydisc]
  exact PolydiscHardy.sub_apply f.toPolydisc g.toPolydisc (fun _ ↦ z)

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]
  exact hr1

private lemma mul_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
  exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hr1

/-! ### 1. Hardy-to-Bergman Inclusion (`main.tex:219`) -/

section HardyToBergman

private lemma measurable_indicator_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Zero Y] {s : Set X} (hs : IsOpen s) {f : X → Y}
    (hf : ContinuousOn f s) : Measurable (s.indicator f) := by
  classical
  intro t ht
  have heq : (s.indicator f) ⁻¹' t =
      ((s ∩ f ⁻¹' t) ∪ (if (0 : Y) ∈ t then sᶜ else ∅)) := by
    ext x
    by_cases hx : x ∈ s
    · simp [hx]
    · by_cases h0 : (0 : Y) ∈ t <;> simp [hx, h0]
  rw [heq]
  have h1 : MeasurableSet (s ∩ f ⁻¹' t) := by
    have hsub : MeasurableSet (((↑) : s → X) ⁻¹' (f ⁻¹' t)) :=
      (continuousOn_iff_continuous_domRestrict.mp hf).measurable ht
    have himg := (MeasurableEmbedding.subtype_coe hs.measurableSet).measurableSet_image.mpr hsub
    convert himg using 1
    ext x; simp
  refine h1.union ?_
  split_ifs
  · exact hs.measurableSet.compl
  · exact MeasurableSet.empty

private lemma circleAverage_eq_integral_unitCircleMeasure {g : ℂ → ℝ} {r : ℝ} :
    Real.circleAverage g 0 r = ∫ θ, g ((r : ℂ) * circleChar θ) ∂unitCircleMeasure := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ g (circleMap 0 r θ)) (a := (0 : ℝ)) (b := 1) Real.two_pi_pos.ne'
  rw [mul_zero, mul_one] at hsub
  rw [Real.circleAverage_def, inv_one, one_smul, ← hsub]
  congr 1; funext x
  rw [circleChar_coe_real]
  congr 1
  simp only [circleMap, zero_add]
  congr 2; push_cast; ring

private lemma lintegral_circleMap_eq_two_pi_mul_unitCircle {g : ℂ → ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hg_cont : ContinuousOn g (ball (0 : ℂ) 1))
    (hg_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (g (circleMap 0 r θ)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ t, ENNReal.ofReal (g ((r : ℂ) * circleChar t)) ∂unitCircleMeasure := by
  have hc_map : Continuous fun θ : ℝ ↦ g (circleMap 0 r θ) :=
    hg_cont.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1
  have hc_unit : Continuous fun t : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * circleChar t) :=
    hg_cont.comp_continuous (continuous_const.mul continuous_circleChar)
      (mul_circleChar_mem_ball hr0 hr1)
  have hnn_map : ∀ θ : ℝ, 0 ≤ g (circleMap 0 r θ) := fun θ ↦
    hg_nn _ (by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1)
  have hnn_unit : ∀ t : AddCircle (1 : ℝ), 0 ≤ g ((r : ℂ) * circleChar t) := fun t ↦
    hg_nn _ (mul_circleChar_mem_ball hr0 hr1 t)
  have hper : Function.Periodic (fun θ : ℝ ↦ g (circleMap 0 r θ)) (2 * Real.pi) :=
    fun θ ↦ by dsimp only; rw [periodic_circleMap 0 r θ]
  have hshift : ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) := by
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    rwa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  have hint_map : IntegrableOn (fun θ : ℝ ↦ g (circleMap 0 r θ)) (Ioo (-Real.pi) Real.pi) :=
    hc_map.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_map
      (ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ ↦ hnn_map θ),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    hshift,
    ← ofReal_integral_eq_lintegral_ofReal
      (hc_unit.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall hnn_unit),
    ← circleAverage_eq_integral_unitCircleMeasure,
    ← ENNReal.ofReal_mul Real.two_pi_pos.le, Real.circleAverage_def, smul_eq_mul,
    mul_inv_cancel_left₀ Real.two_pi_pos.ne']

private lemma radial_bergman_maximal_bound {α K M : ℝ} (hα : 1 < α) (hK : 0 < K) (hM : 0 ≤ M)
    {v : ℝ → ℝ}
    (hv_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ v r)
    (hv_M : ∀ r ∈ Ioo (0 : ℝ) 1, v r ≤ M)
    (hv_K : ∀ r ∈ Ioo (0 : ℝ) 1, v r ≤ K / (1 - r ^ 2)) :
    ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) * v r ^ α) ≤
      ENNReal.ofReal (α * K ^ (α - 1) * M) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hzero : ∀ r ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) * v r ^ α) = 0 := fun r hr ↦ by
      have hv0 : v r = 0 := le_antisymm (hv_M r hr) (hv_nn r hr)
      rw [hv0, Real.zero_rpow hα0.ne', mul_zero, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo hzero, lintegral_zero, mul_zero,
      ENNReal.ofReal_zero]
  · rcases le_or_gt M K with hMK | hKM
    · have hpt : ∀ r ∈ Ioo (0 : ℝ) 1,
          ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) * v r ^ α) ≤
            ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) * ENNReal.ofReal (M ^ α) :=
        fun r hr ↦ by
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          have hw_nn : 0 ≤ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) := by
            have := hr.1; positivity
          rw [← ENNReal.ofReal_mul hw_nn]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hv_nn r hr) (hv_M r hr) hα0.le) hw_nn)
      have hrad1 : ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_radial_bergmanWeight hα le_rfl)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
            have := hr.1; have : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
            positivity),
          integral_Ioo_radial_bergmanWeight hα zero_le_one le_rfl, one_pow, sub_self,
          Real.zero_rpow hα1.ne', sub_zero, ENNReal.ofReal_one]
      calc ∫⁻ r in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) * v r ^ α)
          ≤ ∫⁻ r in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) * ENNReal.ofReal (M ^ α) :=
            setLIntegral_mono' measurableSet_Ioo hpt
        _ = ENNReal.ofReal (M ^ α) := by
            rw [lintegral_mul_const _ (by fun_prop), hrad1, one_mul]
        _ ≤ ENNReal.ofReal (α * K ^ (α - 1) * M) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hMα : M ^ α = M ^ (α - 1) * M := by
              rw [← Real.rpow_add_one hM_pos.ne', sub_add_cancel]
            have h1 : M ^ (α - 1) * M ≤ K ^ (α - 1) * M :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hM_pos.le hMK hα1.le) hM_pos.le
            have h2 : 1 * (K ^ (α - 1) * M) ≤ α * (K ^ (α - 1) * M) :=
              mul_le_mul_of_nonneg_right hα.le (by positivity)
            linarith
    · set s₀ : ℝ := Real.sqrt (1 - K / M)
      have hKM_lt1 : K / M < 1 := (div_lt_one hM_pos).mpr hKM
      have hKM_pos : 0 < K / M := div_pos hK hM_pos
      have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by linarith)
      have hs₀_lt1 : s₀ < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
      have hs₀_sq : 1 - s₀ ^ 2 = K / M := by
        dsimp [s₀]; rw [Real.sq_sqrt (by linarith)]; ring
      let w : ℝ → ℝ≥0∞ := fun r ↦
        ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) * v r ^ α)
      have hsplit_set : ∫⁻ r in Ioo (0 : ℝ) 1, w r ≤
          (∫⁻ r in Ioo (0 : ℝ) s₀, w r) + ∫⁻ r in Ioo s₀ 1, w r := by
        have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (0 : ℝ) s₀ ∪ {s₀} ∪ Ioo s₀ 1 := fun r hr ↦ by
          rcases lt_trichotomy r s₀ with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨hr.1, hlt⟩)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hgt, hr.2⟩
        calc ∫⁻ r in Ioo (0 : ℝ) 1, w r
            ≤ ∫⁻ r in (Ioo (0 : ℝ) s₀ ∪ {s₀}) ∪ Ioo s₀ 1, w r := lintegral_mono_set hsub
          _ ≤ (∫⁻ r in Ioo (0 : ℝ) s₀ ∪ {s₀}, w r) + ∫⁻ r in Ioo s₀ 1, w r :=
              lintegral_union_le _ _ _
          _ ≤ ((∫⁻ r in Ioo (0 : ℝ) s₀, w r) + ∫⁻ r in ({s₀} : Set ℝ), w r) +
              ∫⁻ r in Ioo s₀ 1, w r := add_le_add_left (lintegral_union_le _ _ _) _
          _ = (∫⁻ r in Ioo (0 : ℝ) s₀, w r) + ∫⁻ r in Ioo s₀ 1, w r := by
              rw [show volume.restrict ({s₀} : Set ℝ) = 0 from
                Measure.restrict_eq_zero.mpr (measure_singleton s₀), lintegral_zero_measure,
                add_zero]
      -- Bound on `Ioo 0 s₀`:
      have hlo : ∫⁻ r in Ioo (0 : ℝ) s₀, w r ≤ ENNReal.ofReal ((α - 1) * K ^ (α - 1) * M) := by
        let g_lo : ℝ → ℝ := fun r ↦ (α - 1) * K ^ α * (2 * r / (1 - r ^ 2) ^ 2)
        have hpt_lo : ∀ r ∈ Ioo (0 : ℝ) s₀, w r ≤ ENNReal.ofReal (g_lo r) := fun r hr ↦ by
          have hr1 : r < 1 := hr.2.trans hs₀_lt1
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr1]
          have hw_nn : 0 ≤ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) := by
            have := hr.1; positivity
          refine ENNReal.ofReal_le_ofReal ?_
          calc 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) * v r ^ α
              ≤ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) * (K / (1 - r ^ 2)) ^ α :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (hv_nn r ⟨hr.1, hr1⟩) (hv_K r ⟨hr.1, hr1⟩) hα0.le) hw_nn
            _ = g_lo r := by
                dsimp [g_lo]
                rw [Real.div_rpow hK.le h1r.le]
                have hpow : (1 - r ^ 2) ^ (α - 2) / (1 - r ^ 2) ^ α = 1 / (1 - r ^ 2) ^ 2 := by
                  rw [← Real.rpow_sub h1r, show α - 2 - α = -2 by ring,
                    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1r.le,
                    Real.rpow_natCast, one_div]
                calc 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) * (K ^ α / (1 - r ^ 2) ^ α)
                    = (α - 1) * K ^ α * (2 * r * ((1 - r ^ 2) ^ (α - 2) / (1 - r ^ 2) ^ α)) := by
                        ring
                  _ = (α - 1) * K ^ α * (2 * r * (1 / (1 - r ^ 2) ^ 2)) := by rw [hpow]
                  _ = (α - 1) * K ^ α * (2 * r / (1 - r ^ 2) ^ 2) := by ring
        have hF_cont : ContinuousOn (fun r : ℝ ↦ (1 - r ^ 2)⁻¹) (Icc 0 s₀) :=
          (continuousOn_const.sub (continuous_pow 2).continuousOn).inv₀ fun r hr ↦ by
            have : r < 1 := hr.2.trans_lt hs₀_lt1
            have : 0 < 1 - r ^ 2 := by nlinarith [hr.1]
            exact this.ne'
        have hF_der : ∀ r ∈ Ioo (0 : ℝ) s₀,
            HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2)⁻¹) (2 * r / (1 - r ^ 2) ^ 2) r := fun r hr ↦ by
          have hr1 : r < 1 := hr.2.trans hs₀_lt1
          have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr1]
          convert (((hasDerivAt_pow 2 r).const_sub 1).inv h1r) using 1
          ring
        have hbase_cont : ContinuousOn (fun r : ℝ ↦ 2 * r / (1 - r ^ 2) ^ 2) (Icc 0 s₀) :=
          (continuous_const.mul continuous_id).continuousOn.div
            ((continuous_const.sub (continuous_pow 2)).pow 2).continuousOn fun r hr ↦ by
              have : r < 1 := hr.2.trans_lt hs₀_lt1
              exact pow_ne_zero 2 (by nlinarith [hr.1])
        have hint_lo : IntegrableOn g_lo (Ioo (0 : ℝ) s₀) :=
          (hbase_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _
        have heval_lo : ∫ r in Ioo (0 : ℝ) s₀, g_lo r ≤ (α - 1) * K ^ (α - 1) * M := by
          dsimp only [g_lo]
          rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hs₀_pos.le,
            intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs₀_pos.le hF_cont hF_der
              (hbase_cont.intervalIntegrable_of_Icc hs₀_pos.le)]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, inv_one]
          rw [hs₀_sq, inv_div]
          have hle1 : M / K - 1 ≤ M / K := by linarith
          calc (α - 1) * K ^ α * (M / K - 1)
              ≤ (α - 1) * K ^ α * (M / K) :=
                mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = (α - 1) * (K ^ α / K) * M := by ring
            _ = (α - 1) * K ^ (α - 1) * M := by
                rw [← Real.rpow_sub_one hK.ne']
        calc ∫⁻ r in Ioo (0 : ℝ) s₀, w r
            ≤ ∫⁻ r in Ioo (0 : ℝ) s₀, ENNReal.ofReal (g_lo r) :=
              setLIntegral_mono' measurableSet_Ioo hpt_lo
          _ = ENNReal.ofReal (∫ r in Ioo (0 : ℝ) s₀, g_lo r) :=
              (ofReal_integral_eq_lintegral_ofReal hint_lo
                (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
                  have hr0 := hr.1
                  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2.trans hs₀_lt1]
                  dsimp [g_lo]; positivity)).symm
          _ ≤ ENNReal.ofReal ((α - 1) * K ^ (α - 1) * M) := ENNReal.ofReal_le_ofReal heval_lo
      -- Bound on `Ioo s₀ 1`:
      have hhi : ∫⁻ r in Ioo s₀ 1, w r ≤ ENNReal.ofReal (K ^ (α - 1) * M) := by
        let g_hi : ℝ → ℝ := fun r ↦ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) * M ^ α
        have hpt_hi : ∀ r ∈ Ioo s₀ 1, w r ≤ ENNReal.ofReal (g_hi r) := fun r hr ↦ by
          have hr0 : 0 < r := hs₀_pos.trans hr.1
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr0, hr.2]
          have hw_nn : 0 ≤ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) := by positivity
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hv_nn r ⟨hr0, hr.2⟩) (hv_M r ⟨hr0, hr.2⟩) hα0.le) hw_nn)
        have hint_w1 := integrableOn_radial_bergmanWeight hα le_rfl
        have hint_hi : IntegrableOn g_hi (Ioo s₀ 1) :=
          (hint_w1.mono_set (Ioo_subset_Ioo_left hs₀_pos.le)).mul_const (M ^ α)
        have htail_eq : ∫ r in Ioo s₀ 1, 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) =
            (K / M) ^ (α - 1) := by
          have h1 := integral_Ioo_radial_bergmanWeight hα zero_le_one le_rfl
          have h2 := integral_Ioo_radial_bergmanWeight hα hs₀_pos.le hs₀_lt1.le
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le zero_le_one] at h1
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hs₀_pos.le] at h2
          have hadj := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := s₀) (c := 1)
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs₀_pos.le).mpr
              (integrableOn_radial_bergmanWeight hα hs₀_lt1.le))
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs₀_lt1.le).mpr
              (hint_w1.mono_set (Ioo_subset_Ioo_left hs₀_pos.le)))
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hs₀_lt1.le]
          rw [h1, h2, one_pow, sub_self, Real.zero_rpow hα1.ne', sub_zero, hs₀_sq] at hadj
          linarith
        have heval_hi : ∫ r in Ioo s₀ 1, g_hi r = K ^ (α - 1) * M := by
          dsimp only [g_hi]
          rw [integral_mul_const, htail_eq, Real.div_rpow hK.le hM_pos.le, div_mul_eq_mul_div,
            mul_div_assoc, ← Real.rpow_sub hM_pos, show α - (α - 1) = 1 by ring, Real.rpow_one]
        calc ∫⁻ r in Ioo s₀ 1, w r
            ≤ ∫⁻ r in Ioo s₀ 1, ENNReal.ofReal (g_hi r) :=
              setLIntegral_mono' measurableSet_Ioo hpt_hi
          _ = ENNReal.ofReal (∫ r in Ioo s₀ 1, g_hi r) :=
              (ofReal_integral_eq_lintegral_ofReal hint_hi
                (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
                  have hr0 : 0 < r := hs₀_pos.trans hr.1
                  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr0, hr.2]
                  dsimp [g_hi]; positivity)).symm
          _ = ENNReal.ofReal (K ^ (α - 1) * M) := by rw [heval_hi]
      calc ∫⁻ r in Ioo (0 : ℝ) 1, w r
          ≤ ENNReal.ofReal ((α - 1) * K ^ (α - 1) * M) + ENNReal.ofReal (K ^ (α - 1) * M) :=
            hsplit_set.trans (add_le_add hlo hhi)
        _ = ENNReal.ofReal (α * K ^ (α - 1) * M) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring

private lemma lintegral_weightedBergman_diskHardyTwo_le {α : ℝ} (hα : 1 < α)
    (u : Complex.DiskHardySpace 2) :
    ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ (2 * α)) ∂weightedBergmanMeasure α ≤
      ENNReal.ofReal (131072 * α * ‖u‖ ^ (2 * α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have h2α : 0 < 2 * α := by positivity
  rcases (hardy_norm_nonneg 2 u).eq_or_lt with hu0 | hu_pos
  · have hzero : ∀ z ∈ ball (0 : ℂ) 1, u z = 0 := (hardy_norm_eq_zero_iff two_pos u).mp hu0.symm
    have hae : (fun z ↦ ENNReal.ofReal (‖u z‖ ^ (2 * α))) =ᵐ[weightedBergmanMeasure α]
        fun _ ↦ 0 := by
      filter_upwards [ae_mem_ball_weightedBergmanMeasure α] with z hz
      simp [hzero z hz, Real.zero_rpow h2α.ne']
    rw [lintegral_congr_ae hae, lintegral_zero]
    exact zero_le
  · set K : ℝ := ‖u‖ ^ 2
    have hK_pos : 0 < K := sq_pos_of_pos hu_pos
    have hK_pow : K ^ α = ‖u‖ ^ (2 * α) := by
      dsimp [K]; rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul hu_pos.le, Nat.cast_ofNat]
    have hdil_le : ∀ {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1),
        ∫⁻ z, ENNReal.ofReal (‖u ((R : ℂ) * z)‖ ^ (2 * α)) ∂weightedBergmanMeasure α ≤
          ENNReal.ofReal (131072 * α * K ^ α) := fun {R} hR0 hR1 ↦ by
      let F : ℂ → ℂ := fun z ↦ u ((R : ℂ) * z)
      let uR : Complex.DiskHardySpace 2 := hardyRadDil 2 two_pos R hR0.le hR1 u
      have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
        u.differentiableOn.comp ((differentiable_const _).mul differentiable_id).differentiableOn
          fun _ hz ↦ mul_mem_ball hR0.le hR1 hz
      have hF_cont_cb : ContinuousOn F (closedBall (0 : ℂ) 1) :=
        u.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun z hz ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
          exact (mul_le_of_le_one_right hR0.le (mem_closedBall_zero_iff.mp hz)).trans_lt hR1
      have hF_cont : ContinuousOn (fun z : ℂ ↦ ‖F z‖ ^ (2 * α)) (ball (0 : ℂ) 1) :=
        (hF_cont_cb.mono ball_subset_closedBall).norm.rpow_const fun _ _ ↦ Or.inr h2α.le
      have hg_meas : Measurable ((ball (0 : ℂ) 1).indicator
          fun z : ℂ ↦ ENNReal.ofReal (‖F z‖ ^ (2 * α))) :=
        measurable_indicator_of_continuousOn isOpen_ball
          (ENNReal.continuous_ofReal.comp_continuousOn hF_cont)
      have hae_ind : (fun z : ℂ ↦ ENNReal.ofReal (‖F z‖ ^ (2 * α))) =ᵐ[weightedBergmanMeasure α]
          (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal (‖F z‖ ^ (2 * α))) :=
        (ae_mem_ball_weightedBergmanMeasure α).mono fun z hz ↦ by
          dsimp only; exact (indicator_of_mem hz (fun z ↦ ENNReal.ofReal (‖F z‖ ^ (2 * α)))).symm
      rw [lintegral_congr_ae hae_ind, lintegral_weightedBergmanMeasure_eq_polar α hg_meas]
      -- Pull `ENNReal.ofReal Real.pi⁻¹` inside and switch `Ioo (-π) π` to `unitCircleMeasure`:
      have hinner_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
          ENNReal.ofReal Real.pi⁻¹ *
            (ENNReal.ofReal ((α - 1) * r * (1 - r ^ 2) ^ (α - 2)) *
              ∫⁻ θ in Ioo (-Real.pi) Real.pi,
                (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal (‖F z‖ ^ (2 * α)))
                  (circleMap 0 r θ)) =
          ∫⁻ t, ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) *
            (‖F ((r : ℂ) * circleChar t)‖ ^ 2) ^ α) ∂unitCircleMeasure := fun r hr ↦ by
        have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
        have hwt_nn : 0 ≤ (α - 1) * r * (1 - r ^ 2) ^ (α - 2) := by
          have := hr.1; positivity
        have h2wt_nn : 0 ≤ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) := by linarith
        have hind_eq : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
            (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal (‖F z‖ ^ (2 * α)))
              (circleMap 0 r θ) = ENNReal.ofReal (‖F (circleMap 0 r θ)‖ ^ (2 * α)) :=
          fun θ _ ↦ indicator_of_mem (by
            rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]; exact hr.2) _
        rw [setLIntegral_congr_fun measurableSet_Ioo hind_eq,
          lintegral_circleMap_eq_two_pi_mul_unitCircle hr.1.le hr.2 hF_cont
            (fun _ _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _),
          ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
          ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) hwt_nn),
          show Real.pi⁻¹ * ((α - 1) * r * (1 - r ^ 2) ^ (α - 2)) * (2 * Real.pi) =
            2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) by field_simp [Real.pi_pos.ne'],
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun t ↦ ?_
        rw [← ENNReal.ofReal_mul h2wt_nn]
        congr 2
        rw [← Real.rpow_natCast ‖F ((r : ℂ) * circleChar t)‖ 2,
          ← Real.rpow_mul (_root_.norm_nonneg _), Nat.cast_ofNat]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        setLIntegral_congr_fun measurableSet_Ioo hinner_eq]
      -- Swap `r` and `t` via Tonelli on `Ioo 0 1 × AddCircle 1`:
      have hmeas_prod : Measurable (fun p : ℝ × AddCircle (1 : ℝ) ↦
          ENNReal.ofReal (2 * (α - 1) * p.1 * (1 - p.1 ^ 2) ^ (α - 2) *
            ((Ioo (0 : ℝ) 1).indicator (fun r ↦ ‖F ((r : ℂ) * circleChar p.2)‖ ^ 2) p.1) ^ α)) := by
        have hcont_Fprod : ContinuousOn
            (fun p : ℝ × AddCircle (1 : ℝ) ↦ ‖F ((p.1 : ℂ) * circleChar p.2)‖ ^ 2)
            (Ioo (0 : ℝ) 1 ×ˢ univ) := by
          have hcomp : ContinuousOn
              (fun p : ℝ × AddCircle (1 : ℝ) ↦ F ((p.1 : ℂ) * circleChar p.2))
              (Ioo (0 : ℝ) 1 ×ˢ univ) :=
            (hF_cont_cb.mono ball_subset_closedBall).comp
              ((Complex.continuous_ofReal.comp continuous_fst).mul
                (continuous_circleChar.comp continuous_snd)).continuousOn
              fun p hp ↦ mul_circleChar_mem_ball hp.1.1.le hp.1.2 p.2
          exact hcomp.norm.pow 2
        have hmeas_Fprod : Measurable (fun p : ℝ × AddCircle (1 : ℝ) ↦
            (Ioo (0 : ℝ) 1).indicator (fun r ↦ ‖F ((r : ℂ) * circleChar p.2)‖ ^ 2) p.1) := by
          have heq : (fun p : ℝ × AddCircle (1 : ℝ) ↦
              (Ioo (0 : ℝ) 1).indicator (fun r ↦ ‖F ((r : ℂ) * circleChar p.2)‖ ^ 2) p.1) =
            (Ioo (0 : ℝ) 1 ×ˢ univ).indicator
              (fun p : ℝ × AddCircle (1 : ℝ) ↦ ‖F ((p.1 : ℂ) * circleChar p.2)‖ ^ 2) := by
            funext p; by_cases hp : p.1 ∈ Ioo (0 : ℝ) 1
            · rw [indicator_of_mem hp, indicator_of_mem (mem_prod.mpr ⟨hp, mem_univ _⟩)]
            · rw [indicator_of_notMem hp, indicator_of_notMem (fun h ↦ hp (mem_prod.mp h).1)]
          rw [heq]
          exact measurable_indicator_of_continuousOn (isOpen_Ioo.prod isOpen_univ) hcont_Fprod
        refine ENNReal.measurable_ofReal.comp ?_
        exact (((((measurable_const.mul measurable_fst).mul
          ((measurable_const.sub (measurable_fst.pow_const 2)).pow_const (α - 2)))).mul
          (hmeas_Fprod.pow_const α)))
      have hrewrite :
          ∫⁻ r in Ioo (0 : ℝ) 1,
            ∫⁻ t, ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) *
              (‖F ((r : ℂ) * circleChar t)‖ ^ 2) ^ α) ∂unitCircleMeasure =
          ∫⁻ t, (∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) *
              (‖F ((r : ℂ) * circleChar t)‖ ^ 2) ^ α)) ∂unitCircleMeasure := by
        have h1 : ∀ r ∈ Ioo (0 : ℝ) 1,
            ∫⁻ t, ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) *
              (‖F ((r : ℂ) * circleChar t)‖ ^ 2) ^ α) ∂unitCircleMeasure =
            ∫⁻ t, ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) *
              ((Ioo (0 : ℝ) 1).indicator (fun s ↦ ‖F ((s : ℂ) * circleChar t)‖ ^ 2) r) ^ α)
              ∂unitCircleMeasure := fun r hr ↦ by
          refine lintegral_congr fun t ↦ by rw [indicator_of_mem hr]
        rw [setLIntegral_congr_fun measurableSet_Ioo h1,
          lintegral_lintegral_swap hmeas_prod.aemeasurable]
        refine lintegral_congr fun t ↦ setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [indicator_of_mem hr]
      rw [hrewrite]
      -- For each angle `t`, bound the radial integral via `radial_bergman_maximal_bound`:
      have hmax_fin : ∀ t : AddCircle (1 : ℝ), PolydiscHardyMaximal.radialMaximalE F t ≠ ⊤ := by
        obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF_cont_cb
        intro t
        have hle : PolydiscHardyMaximal.radialMaximalE F t ≤ ENNReal.ofReal (max B 0) := by
          refine iSup_le fun r ↦ iSup_le fun hr0 ↦ iSup_le fun hr1 ↦ ?_
          have hmem : (r : ℂ) * circleChar t ∈ closedBall (0 : ℂ) 1 :=
            ball_subset_closedBall (mul_circleChar_mem_ball hr0 hr1 t)
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hB _ hmem).trans (le_max_left _ _))
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
      have hrad_t : ∀ t : AddCircle (1 : ℝ),
          ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) *
              (‖F ((r : ℂ) * circleChar t)‖ ^ 2) ^ α) ≤
          ENNReal.ofReal (α * K ^ (α - 1)) * (PolydiscHardyMaximal.radialMaximalE F t) ^ (2 : ℝ) :=
        fun t ↦ by
          set M : ℝ := (PolydiscHardyMaximal.radialMaximalE F t).toReal ^ 2
          have hM_nn : 0 ≤ M := sq_nonneg _
          have hv_M : ∀ r ∈ Ioo (0 : ℝ) 1, ‖F ((r : ℂ) * circleChar t)‖ ^ 2 ≤ M := fun r hr ↦ by
            have hle_e := PolydiscHardyMaximal.enorm_apply_le_radialMaximalE F hr.1.le hr.2 t
            have hle_r : ‖F ((r : ℂ) * circleChar t)‖ ≤
                (PolydiscHardyMaximal.radialMaximalE F t).toReal := by
              rw [← ENNReal.toReal_ofReal (_root_.norm_nonneg _), ofReal_norm]
              exact ENNReal.toReal_mono (hmax_fin t) hle_e
            exact pow_le_pow_left₀ (_root_.norm_nonneg _) hle_r 2
          have hv_K : ∀ r ∈ Ioo (0 : ℝ) 1, ‖F ((r : ℂ) * circleChar t)‖ ^ 2 ≤ K / (1 - r ^ 2) :=
            fun r hr ↦ by
              have hmem := mul_circleChar_mem_ball hr.1.le hr.2 t
              have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
              have hnorm_pt : ‖(r : ℂ) * circleChar t‖ = r := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, norm_circleChar,
                  mul_one]
              have hpt := hardy_point_bound two_pos uR hmem
              rw [hardyRadDil_apply_of_mem 2 two_pos R hR0.le hR1 u hmem, hnorm_pt,
                Real.rpow_two, Real.rpow_two] at hpt
              have hle_u : ‖uR‖ ^ 2 ≤ K :=
                pow_le_pow_left₀ (hardy_norm_nonneg 2 uR) (norm_hardyRadDil_le two_pos hR0.le hR1 u)
                  2
              exact (le_div_iff₀ h1r).mpr (hpt.trans hle_u)
          have hrb := radial_bergman_maximal_bound hα hK_pos hM_nn
            (fun r _ ↦ sq_nonneg _) hv_M hv_K
          refine hrb.trans_eq ?_
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ α * K ^ (α - 1))]
          congr 1
          dsimp [M]
          rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (hmax_fin t), ENNReal.rpow_two]
      -- Integrate over `t` and invoke the Hardy–Littlewood radial maximal inequality:
      have hbd_circ : ∫⁻ t, ‖F (circleChar t)‖ₑ ^ (2 : ℝ) ∂unitCircleMeasure ≤
          ENNReal.ofReal K := by
        have hcont_c : Continuous fun t : AddCircle (1 : ℝ) ↦ ‖F (circleChar t)‖ ^ (2 : ℝ) :=
          ((hF_cont_cb.comp_continuous continuous_circleChar fun t ↦ by
            simp [norm_circleChar]).norm).rpow_const
            fun _ ↦ Or.inr zero_le_two
        have heq_e : (fun t : AddCircle (1 : ℝ) ↦ ‖F (circleChar t)‖ₑ ^ (2 : ℝ)) =
            fun t ↦ ENNReal.ofReal (‖F (circleChar t)‖ ^ (2 : ℝ)) := by
          funext t
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) zero_le_two]
        rw [heq_e, ← ofReal_integral_eq_lintegral_ofReal
          (hcont_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hrm := hardy_radialMean_le_norm_rpow two_pos u ⟨hR0.le, hR1⟩
        rw [Complex.DiskHardySpace.radialMean_def, Real.rpow_two] at hrm
        exact hrm
      calc ∫⁻ t, (∫⁻ r in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) *
                (‖F ((r : ℂ) * circleChar t)‖ ^ 2) ^ α)) ∂unitCircleMeasure
          ≤ ∫⁻ t, ENNReal.ofReal (α * K ^ (α - 1)) *
              (PolydiscHardyMaximal.radialMaximalE F t) ^ (2 : ℝ) ∂unitCircleMeasure :=
            lintegral_mono hrad_t
        _ = ENNReal.ofReal (α * K ^ (α - 1)) *
              ∫⁻ t, (PolydiscHardyMaximal.radialMaximalE F t) ^ (2 : ℝ) ∂unitCircleMeasure :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (α * K ^ (α - 1)) *
              (131072 * ∫⁻ t, ‖F (circleChar t)‖ₑ ^ (2 : ℝ) ∂unitCircleMeasure) :=
            mul_le_mul_right (PolydiscHardyMaximal.lintegral_radialMaximalE_rpow_le hF_diff
              hF_cont_cb two_pos) _
        _ ≤ ENNReal.ofReal (α * K ^ (α - 1)) * (131072 * ENNReal.ofReal K) :=
            mul_le_mul_right (mul_le_mul_right hbd_circ _) _
        _ = ENNReal.ofReal (131072 * α * K ^ α) := by
            rw [← ENNReal.ofReal_ofNat (n := 131072),
              ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 131072),
              ← ENNReal.ofReal_mul (by positivity : 0 ≤ α * K ^ (α - 1))]
            congr 1
            have hKα : K ^ (α - 1) * K = K ^ α := by
              rw [← Real.rpow_add_one hK_pos.ne', sub_add_cancel]
            calc α * K ^ (α - 1) * (131072 * K)
                = 131072 * α * (K ^ (α - 1) * K) := by ring
              _ = 131072 * α * K ^ α := by rw [hKα]
    -- Pass to the limit `R_n = 1 - 1 / (n + 2) → 1⁻` via Fatou's lemma:
    let R : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hR0 : ∀ n : ℕ, 0 < R n := fun n ↦ by
      have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      dsimp [R]; linarith
    have hR1 : ∀ n : ℕ, R n < 1 := fun n ↦ by
      have : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (by positivity)
      dsimp [R]; linarith
    have hR_lim : Tendsto R atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [R] using tendsto_const_nhds.sub h0
    have hae_lim : ∀ᵐ z ∂weightedBergmanMeasure α,
        ENNReal.ofReal (‖u z‖ ^ (2 * α)) ≤
          liminf (fun n ↦ ENNReal.ofReal (‖u ((R n : ℂ) * z)‖ ^ (2 * α))) atTop := by
      filter_upwards [ae_mem_ball_weightedBergmanMeasure α] with z hz
      have hRz : Tendsto (fun n ↦ (R n : ℂ) * z) atTop (𝓝 z) := by
        simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hR_lim).mul_const z
      have hcont_at : ContinuousAt (fun w : ℂ ↦ ENNReal.ofReal (‖u w‖ ^ (2 * α))) z :=
        (ENNReal.continuous_ofReal.comp
          (continuous_norm.rpow_const fun _ ↦ Or.inr h2α.le)).continuousAt.comp
          ((u.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)))
      exact (hcont_at.tendsto.comp hRz).liminf_eq.ge
    have hmeas_n : ∀ n : ℕ,
        AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal (‖u ((R n : ℂ) * z)‖ ^ (2 * α)))
          (weightedBergmanMeasure α) := fun n ↦ by
      have hcont : ContinuousOn (fun z : ℂ ↦ ENNReal.ofReal (‖u ((R n : ℂ) * z)‖ ^ (2 * α)))
          (ball (0 : ℂ) 1) :=
        ENNReal.continuous_ofReal.comp_continuousOn
          ((u.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
            fun _ hz ↦ mul_mem_ball (hR0 n).le (hR1 n) hz).norm.rpow_const
            fun _ _ ↦ Or.inr h2α.le)
      have hm : Measurable ((ball (0 : ℂ) 1).indicator
          fun z : ℂ ↦ ENNReal.ofReal (‖u ((R n : ℂ) * z)‖ ^ (2 * α))) :=
        measurable_indicator_of_continuousOn isOpen_ball hcont
      exact hm.aemeasurable.congr
        ((ae_mem_ball_weightedBergmanMeasure α).mono fun z hz ↦ indicator_of_mem hz _)
    calc ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ (2 * α)) ∂weightedBergmanMeasure α
        ≤ ∫⁻ z, liminf (fun n ↦ ENNReal.ofReal (‖u ((R n : ℂ) * z)‖ ^ (2 * α))) atTop
            ∂weightedBergmanMeasure α := lintegral_mono_ae hae_lim
      _ ≤ liminf (fun n ↦ ∫⁻ z, ENNReal.ofReal (‖u ((R n : ℂ) * z)‖ ^ (2 * α))
            ∂weightedBergmanMeasure α) atTop := lintegral_liminf_le' hmeas_n
      _ ≤ ENNReal.ofReal (131072 * α * K ^ α) :=
          Filter.liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦
            hdil_le (hR0 n) (hR1 n)).frequently
      _ = ENNReal.ofReal (131072 * α * ‖u‖ ^ (2 * α)) := by rw [hK_pow]

/-- **Hardy-to-Bergman integrability (`main.tex:219`)**: every `f : Complex.DiskHardySpace p`
(`0 < p`) satisfies `Integrable (fun z ↦ ‖f z‖ ^ (p * α)) (weightedBergmanMeasure α)` for every
`α > 1`. -/
theorem integrable_norm_rpow_weightedBergman_of_diskHardySpace {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : Complex.DiskHardySpace p) :
    Integrable (fun z : ℂ ↦ ‖f z‖ ^ (p * α)) (weightedBergmanMeasure α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hpα : 0 < p * α := mul_pos hp hα0
  obtain ⟨u, hu_pt, hu_norm⟩ := exists_diskHardySpaceTwo_majorant hp f
  have haesm : AEStronglyMeasurable (fun z : ℂ ↦ ‖f z‖ ^ (p * α)) (weightedBergmanMeasure α) :=
    WeightedBergman.aestronglyMeasurable_of_continuousOn_ball
      (f.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hpα.le)
  refine ⟨haesm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
    Real.rpow_nonneg (_root_.norm_nonneg _) _)]
  have hle_ae : (fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ (p * α))) ≤ᵐ[weightedBergmanMeasure α]
      fun z ↦ ENNReal.ofReal (‖u z‖ ^ (2 * α)) := by
    filter_upwards [ae_mem_ball_weightedBergmanMeasure α] with z hz
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_mul (_root_.norm_nonneg (f z)),
      show ‖u z‖ ^ (2 * α) = (‖u z‖ ^ 2) ^ α by
        rw [← Real.rpow_natCast ‖u z‖ 2, ← Real.rpow_mul (_root_.norm_nonneg _), Nat.cast_ofNat]]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (_root_.norm_nonneg _) _) (hu_pt z hz) hα0.le
  exact lt_of_le_of_lt ((lintegral_mono_ae hle_ae).trans
    (lintegral_weightedBergman_diskHardyTwo_le hα u)) ENNReal.ofReal_lt_top

/-- **Uniform Hardy-to-Bergman integral bound**: for `0 < p`, `1 < α`, and
`f : Complex.DiskHardySpace p`,
`∫ z, ‖f z‖ ^ (p * α) ∂weightedBergmanMeasure α ≤ 131072 * α * ‖f‖ ^ (p * α)`. -/
theorem integral_norm_rpow_weightedBergman_le {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : Complex.DiskHardySpace p) :
    ∫ z : ℂ, ‖f z‖ ^ (p * α) ∂weightedBergmanMeasure α ≤ 131072 * α * ‖f‖ ^ (p * α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  obtain ⟨u, hu_pt, hu_norm⟩ := exists_diskHardySpaceTwo_majorant hp f
  have hint := integrable_norm_rpow_weightedBergman_of_diskHardySpace hp hα f
  have hle_ae : (fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ (p * α))) ≤ᵐ[weightedBergmanMeasure α]
      fun z ↦ ENNReal.ofReal (‖u z‖ ^ (2 * α)) := by
    filter_upwards [ae_mem_ball_weightedBergmanMeasure α] with z hz
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_mul (_root_.norm_nonneg (f z)),
      show ‖u z‖ ^ (2 * α) = (‖u z‖ ^ 2) ^ α by
        rw [← Real.rpow_natCast ‖u z‖ 2, ← Real.rpow_mul (_root_.norm_nonneg _), Nat.cast_ofNat]]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (_root_.norm_nonneg _) _) (hu_pt z hz) hα0.le
  have hlin : ENNReal.ofReal (∫ z, ‖f z‖ ^ (p * α) ∂weightedBergmanMeasure α) ≤
      ENNReal.ofReal (131072 * α * ‖u‖ ^ (2 * α)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]
    exact (lintegral_mono_ae hle_ae).trans (lintegral_weightedBergman_diskHardyTwo_le hα u)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin
  refine hreal.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [show ‖u‖ ^ (2 * α) = (‖u‖ ^ 2) ^ α by
        rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (hardy_norm_nonneg 2 u), Nat.cast_ofNat],
    Real.rpow_mul (hardy_norm_nonneg p f)]
  exact Real.rpow_le_rpow (sq_nonneg _) hu_norm hα0.le

/-- Canonical inclusion `H^p ↪ A^{pα}_α` for `0 < p` and `1 < α` (`main.tex:219`). -/
def hardyToWeightedBergman {p α : ℝ} (hp : 0 < p) (hα : 1 < α) (f : Complex.DiskHardySpace p) :
    WeightedBergman (p * α) α :=
  WeightedBergman.mkOfDifferentiableOn (p * α) α f f.differentiableOn
    (integrable_norm_rpow_weightedBergman_of_diskHardySpace hp hα f)

/-- Definitional expansion of `hardyToWeightedBergman`. -/
theorem hardyToWeightedBergman_def {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : Complex.DiskHardySpace p) :
    hardyToWeightedBergman hp hα f =
      WeightedBergman.mkOfDifferentiableOn (p * α) α f f.differentiableOn
        (integrable_norm_rpow_weightedBergman_of_diskHardySpace hp hα f) := by
  rfl

/-- Evaluation of `hardyToWeightedBergman` inside `Metric.ball 0 1`. -/
@[simp]
theorem hardyToWeightedBergman_apply_of_mem {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyToWeightedBergman hp hα f z = f z :=
  WeightedBergman.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz

/-- Evaluation of `hardyToWeightedBergman` outside `Metric.ball 0 1`. -/
theorem hardyToWeightedBergman_apply_of_notMem {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    hardyToWeightedBergman hp hα f z = 0 :=
  WeightedBergman.mkOfDifferentiableOn_apply_of_notMem _ _ _ _ _ hz

/-- Norm estimate for the Hardy-to-Bergman inclusion (with constant `131072 * α`, prior to
Kulikov's sharp contractive bound `1`). -/
theorem norm_hardyToWeightedBergman_rpow_le {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : Complex.DiskHardySpace p) :
    ‖hardyToWeightedBergman hp hα f‖ ^ (p * α) ≤ 131072 * α * ‖f‖ ^ (p * α) := by
  have hpα : 0 < p * α := mul_pos hp (zero_lt_one.trans hα)
  rw [WeightedBergman.norm_rpow_eq_integral hpα]
  have hcongr : (fun z : ℂ ↦ ‖hardyToWeightedBergman hp hα f z‖ ^ (p * α)) =ᵐ[
      weightedBergmanMeasure α] fun z ↦ ‖f z‖ ^ (p * α) :=
    (ae_mem_ball_weightedBergmanMeasure α).mono fun z hz ↦ by
      dsimp only
      rw [hardyToWeightedBergman_apply_of_mem hp hα f hz]
  rw [integral_congr_ae hcongr]
  exact integral_norm_rpow_weightedBergman_le hp hα f

end HardyToBergman

/-! ### 3. Bergman-to-Hardy Norm Limit (`main.tex:220, 326`) -/

section BergmanToHardyLimit

private lemma tendsto_bergman_norm_rpow_of_continuousOn_closedBall {p : ℝ} (hp : 0 < p)
    {g : ℂ → ℂ} (hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1)) :
    Tendsto
      (fun α : ℝ ↦ ∫ z : ℂ, ‖g z‖ ^ (p * α) ∂weightedBergmanMeasure α)
      (𝓝[>] (1 : ℝ))
      (𝓝 (∫ θ, ‖g (circleChar θ)‖ ^ p ∂unitCircleMeasure)) := by
  let L : ℝ := ∫ θ, ‖g (circleChar θ)‖ ^ p ∂unitCircleMeasure
  obtain ⟨M, hM_raw⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg_cont
  let B : ℝ := max M 1
  have hB_ge1 : 1 ≤ B := le_max_right M 1
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge1
  have hM : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ B := fun z hz ↦
    (hM_raw z hz).trans (le_max_left _ _)
  -- Continuity of `(r, α) ↦ circleAverage (‖g ·‖^(p*α)) 0 r` at `(1, 1)`:
  have hcont_phi : ContinuousOn
      (fun q : (ℝ × ℝ) × AddCircle (1 : ℝ) ↦ ‖g ((q.1.1 : ℂ) * circleChar q.2)‖ ^ (p * q.1.2))
      ((Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2) ×ˢ univ) := by
    have hbase : ContinuousOn
        (fun q : (ℝ × ℝ) × AddCircle (1 : ℝ) ↦ ‖g ((q.1.1 : ℂ) * circleChar q.2)‖)
        ((Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2) ×ˢ univ) := by
      have harg : Continuous (fun q : (ℝ × ℝ) × AddCircle (1 : ℝ) ↦
          (q.1.1 : ℂ) * circleChar q.2) :=
        (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).mul
          (continuous_circleChar.comp continuous_snd)
      exact (hg_cont.comp harg.continuousOn fun q hq ↦ by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.1.1.1,
          norm_circleChar, mul_one]; exact hq.1.1.2).norm
    exact hbase.rpow (continuous_const.mul (continuous_snd.comp continuous_fst)).continuousOn
      fun q hq ↦ Or.inr (mul_pos hp (zero_lt_one.trans_le hq.1.2.1))
  -- For any `ε > 0`, pick `δ₁ ∈ (0, 1)` so `|‖g(r e^{iθ})‖^(pα) - ‖g(e^{iθ})‖^p| < ε / 2` on
  -- `[1 - δ₁, 1] × [1, 1 + δ₁]`:
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcomp_K : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2) ×ˢ (univ : Set (AddCircle (1 : ℝ)))) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  have huc := hcomp_K.uniformContinuousOn_of_continuous hcont_phi
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by positivity)
  set δ₁ : ℝ := min (min (δ / 2) (1 / 2)) 1
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_lt1 : δ₁ < 1 :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have hδ₁_le_half : δ₁ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₁_lt_δ : δ₁ < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  set r₀ : ℝ := 1 - δ₁
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt1 : r₀ < 1 := by dsimp [r₀]; linarith
  have h1r₀_pos : 0 < 1 - r₀ ^ 2 := by nlinarith
  have h1r₀_lt1 : 1 - r₀ ^ 2 < 1 := by nlinarith
  -- Uniform error bound for `r ∈ [r₀, 1]` and `α ∈ (1, 1 + δ₁]`:
  have hclose_avg : ∀ r ∈ Ioo r₀ 1, ∀ α ∈ Ioo (1 : ℝ) (1 + δ₁),
      |Real.circleAverage (fun z ↦ ‖g z‖ ^ (p * α)) 0 r - L| ≤ ε / 2 := fun r hr α hα ↦ by
    rw [circleAverage_eq_integral_unitCircleMeasure]
    have hc1 : Continuous fun t : AddCircle (1 : ℝ) ↦ ‖g ((r : ℂ) * circleChar t)‖ ^ (p * α) :=
      ((hg_cont.comp_continuous (continuous_const.mul continuous_circleChar) fun t ↦ by
        rw [mem_closedBall_zero_iff]; dsimp only [Pi.mul_apply]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr₀_pos.le.trans hr.1.le),
          norm_circleChar, mul_one]
        exact hr.2.le).norm).rpow_const fun _ ↦ Or.inr (mul_pos hp (zero_lt_one.trans hα.1)).le
    have hc2 : Continuous fun t : AddCircle (1 : ℝ) ↦ ‖g (circleChar t)‖ ^ p :=
      ((hg_cont.comp_continuous continuous_circleChar fun t ↦ by
        rw [mem_closedBall_zero_iff, norm_circleChar]).norm).rpow_const fun _ ↦ Or.inr hp.le
    rw [← MeasureTheory.integral_sub
      (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      ← Real.norm_eq_abs]
    calc ‖∫ t, (‖g ((r : ℂ) * circleChar t)‖ ^ (p * α) - ‖g (circleChar t)‖ ^ p)
            ∂unitCircleMeasure‖
        ≤ ∫ _t, (ε / 2) ∂unitCircleMeasure := by
          refine norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall fun t ↦ ?_)
          have hp1 : ((r, α), t) ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2) ×ˢ univ :=
            ⟨⟨⟨hr₀_pos.le.trans hr.1.le, hr.2.le⟩, ⟨hα.1.le, by linarith [hα.2, hδ₁_le_half]⟩⟩,
              mem_univ _⟩
          have hp2 : ((1, 1), t) ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2) ×ˢ univ :=
            ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, one_le_two⟩⟩, mem_univ _⟩
          have hdist_pt : dist ((r, α), t) ((1, 1), t) < δ := by
            rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_left (le_max_of_le_left dist_nonneg)]
            refine max_lt ?_ ?_
            · rw [Real.dist_eq, abs_of_neg (by linarith [hr.2])]; linarith [hr.1]
            · rw [Real.dist_eq, abs_of_pos (by linarith [hα.1])]; linarith [hα.2]
          have h := hδ _ hp1 _ hp2 hdist_pt
          simpa [Real.dist_eq, mul_one, Complex.ofReal_one, one_mul] using h.le
      _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
  -- Bound `|circleAverage (‖g ·‖^(p*α)) 0 r - L| ≤ B^(2*p) + |L|` for `r ∈ (0, 1)`, `α ∈ (1, 2)`:
  have hbd_avg : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ α ∈ Ioo (1 : ℝ) 2,
      |Real.circleAverage (fun z ↦ ‖g z‖ ^ (p * α)) 0 r - L| ≤ B ^ (2 * p) + |L| :=
    fun r hr α hα ↦ by
      have havg_nn : 0 ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ (p * α)) 0 r := by
        rw [circleAverage_eq_integral_unitCircleMeasure]
        exact integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _
      have havg_le : Real.circleAverage (fun z ↦ ‖g z‖ ^ (p * α)) 0 r ≤ B ^ (2 * p) := by
        rw [circleAverage_eq_integral_unitCircleMeasure]
        have hc : Continuous fun t : AddCircle (1 : ℝ) ↦ ‖g ((r : ℂ) * circleChar t)‖ ^ (p * α) :=
          ((hg_cont.comp_continuous (continuous_const.mul continuous_circleChar) fun t ↦ by
            rw [mem_closedBall_zero_iff]; dsimp only [Pi.mul_apply]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
              norm_circleChar, mul_one]; exact hr.2.le).norm).rpow_const
            fun _ ↦ Or.inr (mul_pos hp (zero_lt_one.trans hα.1)).le
        calc ∫ t, ‖g ((r : ℂ) * circleChar t)‖ ^ (p * α) ∂unitCircleMeasure
            ≤ ∫ _t, B ^ (2 * p) ∂unitCircleMeasure :=
              integral_mono
                (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                (integrable_const _) fun t ↦
                (Real.rpow_le_rpow (_root_.norm_nonneg _)
                  (hM _ (ball_subset_closedBall (mul_circleChar_mem_ball hr.1.le hr.2 t)))
                  (mul_pos hp (zero_lt_one.trans hα.1)).le).trans
                  (Real.rpow_le_rpow_of_exponent_le hB_ge1 (by nlinarith [hα.2]))
          _ = B ^ (2 * p) := by rw [integral_const, probReal_univ, one_smul]
      calc |Real.circleAverage (fun z ↦ ‖g z‖ ^ (p * α)) 0 r - L|
          ≤ |Real.circleAverage (fun z ↦ ‖g z‖ ^ (p * α)) 0 r| + |L| := abs_sub _ _
        _ = Real.circleAverage (fun z ↦ ‖g z‖ ^ (p * α)) 0 r + |L| := by rw [abs_of_nonneg havg_nn]
        _ ≤ B ^ (2 * p) + |L| := add_le_add_left havg_le _
  -- Since `1 - (1 - r₀^2)^(α - 1) → 0` as `α → 1⁺`, pick `α` close to `1`:
  have hwt_lim : Tendsto (fun α : ℝ ↦ (1 - (1 - r₀ ^ 2) ^ (α - 1)) * (B ^ (2 * p) + |L|))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun α : ℝ ↦ 1 - (1 - r₀ ^ 2) ^ (α - 1)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have hpow : Tendsto (fun α : ℝ ↦ (1 - r₀ ^ 2) ^ (α - 1)) (𝓝 (1 : ℝ)) (𝓝 1) := by
        have hsub0 : Tendsto (fun α : ℝ ↦ α - 1) (𝓝 (1 : ℝ)) (𝓝 0) := by
          simpa using (tendsto_id (x := 𝓝 (1 : ℝ))).sub (tendsto_const_nhds (x := (1 : ℝ)))
        have h := ((Real.continuousAt_const_rpow (a := 1 - r₀ ^ 2) (b := 0)
          h1r₀_pos.ne').tendsto).comp hsub0
        simpa [Function.comp_def] using h
      have hsub : Tendsto (fun α : ℝ ↦ 1 - (1 - r₀ ^ 2) ^ (α - 1)) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub hpow
      rw [sub_self] at hsub
      exact hsub.mono_left nhdsWithin_le_nhds
    simpa using h1.mul_const (B ^ (2 * p) + |L|)
  have hev_wt := (Metric.tendsto_nhds.mp hwt_lim) (ε / 2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (1 : ℝ) < 1 + δ₁), hev_wt] with α hα hwt
  have hα2 : α < 2 := by linarith [hα.2, hδ₁_le_half]
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have hcont_g : ContinuousOn (fun z : ℂ ↦ ‖g z‖ ^ (p * α)) (ball (0 : ℂ) 1) :=
    (hg_cont.mono ball_subset_closedBall).norm.rpow_const
      fun _ _ ↦ Or.inr (mul_pos hp (zero_lt_one.trans hα.1)).le
  have hint_g : Integrable (fun z : ℂ ↦ ‖g z‖ ^ (p * α)) (weightedBergmanMeasure α) := by
    let _ : Fact (1 < α) := ⟨hα.1⟩
    refine Integrable.mono' (integrable_const (B ^ (2 * p)))
      (WeightedBergman.aestronglyMeasurable_of_continuousOn_ball hcont_g) ?_
    filter_upwards [ae_mem_ball_weightedBergmanMeasure α] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
    exact (Real.rpow_le_rpow (_root_.norm_nonneg _) (hM z (ball_subset_closedBall hz))
      (mul_pos hp (zero_lt_one.trans hα.1)).le).trans
      (Real.rpow_le_rpow_of_exponent_le hB_ge1 (by nlinarith [hα2]))
  have hrad_int := integrableOn_radial_circleAverage_weightedBergman hα.1 hint_g
  have hw_int := integrableOn_radial_bergmanWeight hα.1 le_rfl
  have hw_tot : ∫ r in Ioo (0 : ℝ) 1, 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) = 1 := by
    rw [integral_Ioo_radial_bergmanWeight hα.1 zero_le_one le_rfl, one_pow, sub_self,
      Real.zero_rpow hα1.ne', sub_zero]
  have hdiff_eq : (∫ z : ℂ, ‖g z‖ ^ (p * α) ∂weightedBergmanMeasure α) - L =
      ∫ r in Ioo (0 : ℝ) 1, 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) *
        (Real.circleAverage (fun z ↦ ‖g z‖ ^ (p * α)) 0 r - L) := by
    rw [integral_weightedBergmanMeasure_eq_integral_circleAverage hα.1 hint_g]
    simp_rw [smul_eq_mul]
    have hsub_eq : (fun r : ℝ ↦ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) *
          (Real.circleAverage (fun z ↦ ‖g z‖ ^ (p * α)) 0 r - L)) =
        fun r ↦ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) *
          Real.circleAverage (fun z ↦ ‖g z‖ ^ (p * α)) 0 r -
          (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) * L := by
      funext r; ring
    rw [hsub_eq, integral_sub hrad_int (hw_int.mul_const L), integral_mul_const, hw_tot, one_mul]
  rw [Real.dist_eq, hdiff_eq]
  -- Split `Ioo 0 1` into `Ioo 0 r₀` and `Ioo r₀ 1`:
  let φ : ℝ → ℝ := fun r ↦ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) *
    (Real.circleAverage (fun z ↦ ‖g z‖ ^ (p * α)) 0 r - L)
  have hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1) := by
    have hsub_eq : φ = fun r ↦ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) *
        Real.circleAverage (fun z ↦ ‖g z‖ ^ (p * α)) 0 r -
        (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) * L := by funext r; dsimp [φ]; ring
    rw [hsub_eq]; exact hrad_int.sub (hw_int.mul_const L)
  have hsplit : ∫ r in Ioo (0 : ℝ) 1, φ r =
      (∫ r in Ioo (0 : ℝ) r₀, φ r) + ∫ r in Ioo r₀ 1, φ r := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le hr₀_pos.le,
      ← intervalIntegral.integral_of_le hr₀_lt1.le]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr₀_pos.le).mpr
        (hφ_int.mono_set (Ioo_subset_Ioo_right hr₀_lt1.le)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr₀_lt1.le).mpr
        (hφ_int.mono_set (Ioo_subset_Ioo_left hr₀_pos.le)))).symm
  have hlo : |∫ r in Ioo (0 : ℝ) r₀, φ r| ≤ (1 - (1 - r₀ ^ 2) ^ (α - 1)) * (B ^ (2 * p) + |L|) := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ r in Ioo (0 : ℝ) r₀, φ r‖
        ≤ ∫ r in Ioo (0 : ℝ) r₀, 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) * (B ^ (2 * p) + |L|) := by
          refine norm_integral_le_of_norm_le
            ((hw_int.mono_set (Ioo_subset_Ioo_right hr₀_lt1.le)).mul_const _)
            (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_)
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2.trans hr₀_lt1]
          have hw_nn : 0 ≤ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) := by
            have := hr.1; positivity
          dsimp only [φ]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
          exact mul_le_mul_of_nonneg_left (hbd_avg r ⟨hr.1, hr.2.trans hr₀_lt1⟩ α ⟨hα.1, hα2⟩) hw_nn
      _ = (1 - (1 - r₀ ^ 2) ^ (α - 1)) * (B ^ (2 * p) + |L|) := by
          rw [integral_mul_const, integral_Ioo_radial_bergmanWeight hα.1 hr₀_pos.le hr₀_lt1.le]
  have hhi : |∫ r in Ioo r₀ 1, φ r| ≤ ε / 2 := by
    rw [← Real.norm_eq_abs]
    have hhi_wt : ∫ r in Ioo r₀ 1, 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) ≤ 1 := by
      refine le_trans ?_ hw_tot.le
      exact setIntegral_mono_set hw_int
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
          have := hr.1; have : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          positivity)
        (Eventually.of_forall (Ioo_subset_Ioo_left hr₀_pos.le))
    calc ‖∫ r in Ioo r₀ 1, φ r‖
        ≤ ∫ r in Ioo r₀ 1, 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) * (ε / 2) := by
          refine norm_integral_le_of_norm_le
            ((hw_int.mono_set (Ioo_subset_Ioo_left hr₀_pos.le)).mul_const _)
            (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_)
          have hr0 : 0 < r := hr₀_pos.trans hr.1
          have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr0, hr.2]
          have hw_nn : 0 ≤ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) := by positivity
          dsimp only [φ]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
          exact mul_le_mul_of_nonneg_left (hclose_avg r hr α hα) hw_nn
      _ = (∫ r in Ioo r₀ 1, 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) * (ε / 2) :=
          integral_mul_const _ _
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hhi_wt (by positivity)
      _ = ε / 2 := one_mul _
  have hwt_pos : 0 ≤ (1 - (1 - r₀ ^ 2) ^ (α - 1)) * (B ^ (2 * p) + |L|) := by
    have hpow_le : (1 - r₀ ^ 2) ^ (α - 1) ≤ 1 := Real.rpow_le_one h1r₀_pos.le h1r₀_lt1.le hα1.le
    have : 0 ≤ 1 - (1 - r₀ ^ 2) ^ (α - 1) := sub_nonneg.mpr hpow_le
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hwt_pos] at hwt
  change |∫ r in Ioo (0 : ℝ) 1, φ r| < ε
  rw [hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma norm_rpow_sub_le_of_pos {q : ℝ} (hq : 0 < q) (a b : ℂ) :
    |‖a‖ ^ q - ‖b‖ ^ q| ≤
      if q ≤ 1 then ‖a - b‖ ^ q else q * (‖a‖ + ‖b‖) ^ (q - 1) * ‖a - b‖ := by
  split_ifs with hq1
  · have hstep : ∀ x y : ℂ, ‖x‖ ^ q - ‖y‖ ^ q ≤ ‖x - y‖ ^ q := fun x y ↦ by
      have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
        simpa [add_sub_cancel] using norm_add_le y (x - y)
      have hpow := (Real.rpow_le_rpow (_root_.norm_nonneg x) htri hq.le).trans
        (Real.rpow_add_le_add_rpow (_root_.norm_nonneg y) (_root_.norm_nonneg (x - y)) hq.le hq1)
      linarith
    exact abs_sub_le_iff.mpr ⟨hstep a b, by rw [norm_sub_rev]; exact hstep b a⟩
  · push Not at hq1
    have hmean : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y →
        y ^ q - x ^ q ≤ q * (x + y) ^ (q - 1) * (y - x) := fun x y hx hy hxy ↦ by
      rcases hxy.eq_or_lt with rfl | hlt
      · simp
      · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Icc x y) :=
          continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le
        have hder : ∀ t ∈ Ioo x y, HasDerivAt (fun t : ℝ ↦ t ^ q) (q * t ^ (q - 1)) t :=
          fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hx.trans_lt ht.1).ne')
        obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q) _ hlt hcont hder
        have hdiff : y ^ q - x ^ q = q * c ^ (q - 1) * (y - x) := by
          have := (div_eq_iff (sub_pos.mpr hlt).ne').mp hceq.symm
          linarith
        rw [hdiff]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hx.trans hc.1.le) (by linarith [hc.2]) (sub_pos.mpr hq1).le) hq.le)
          (sub_nonneg.mpr hxy)
    have htri : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
    rcases le_total ‖a‖ ‖b‖ with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow (_root_.norm_nonneg a) hab hq.le)),
        neg_sub]
      refine (hmean ‖a‖ ‖b‖ (_root_.norm_nonneg a) (_root_.norm_nonneg b) hab).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← abs_of_nonneg (sub_nonneg.mpr hab), abs_sub_comm]
      exact htri
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (_root_.norm_nonneg b) hba hq.le))]
      refine (hmean ‖b‖ ‖a‖ (_root_.norm_nonneg b) (_root_.norm_nonneg a) hba).trans ?_
      rw [add_comm ‖b‖ ‖a‖]
      exact mul_le_mul_of_nonneg_left (by rw [← abs_of_nonneg (sub_nonneg.mpr hba)]; exact htri)
        (by positivity)

private lemma abs_integral_weightedBergman_sub_le {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f g : Complex.DiskHardySpace p) :
    let _ : Fact (0 < p) := ⟨hp⟩
    |(∫ z : ℂ, ‖f z‖ ^ (p * α) ∂weightedBergmanMeasure α) -
      (∫ z : ℂ, ‖g z‖ ^ (p * α) ∂weightedBergmanMeasure α)| ≤
      if p * α ≤ 1 then
        131072 * α * ‖f - g‖ ^ (p * α)
      else
        (p * α) * (131072 * α) * (‖f‖ + ‖g‖) ^ (p * α - 1) * ‖f - g‖ := by
  let _ : Fact (0 < p) := ⟨hp⟩
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hq : 0 < p * α := mul_pos hp hα0
  have hint_f := integrable_norm_rpow_weightedBergman_of_diskHardySpace hp hα f
  have hint_g := integrable_norm_rpow_weightedBergman_of_diskHardySpace hp hα g
  have hint_fg := integrable_norm_rpow_weightedBergman_of_diskHardySpace hp hα (f - g)
  rw [← integral_sub hint_f hint_g]
  split_ifs with hq1
  · calc |∫ z, (‖f z‖ ^ (p * α) - ‖g z‖ ^ (p * α)) ∂weightedBergmanMeasure α|
        ≤ ∫ z, ‖(f - g) z‖ ^ (p * α) ∂weightedBergmanMeasure α := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le hint_fg (Eventually.of_forall fun z ↦ ?_)
          rw [Real.norm_eq_abs, diskHardy_sub_apply]
          have h := norm_rpow_sub_le_of_pos hq (f z) (g z)
          rwa [ite_eq_left hq1] at h
      _ ≤ 131072 * α * ‖f - g‖ ^ (p * α) := integral_norm_rpow_weightedBergman_le hp hα (f - g)
  · push Not at hq1
    let q : ℝ := p * α
    have hq_gt1 : 1 < q := hq1
    let r : ℝ := q / (q - 1)
    have hr_gt1 : 1 < r := (one_lt_div (sub_pos.mpr hq_gt1)).mpr (by linarith)
    have hconj : Real.HolderConjugate q r :=
      (Real.holderConjugate_iff).mpr
        ⟨hq_gt1, by dsimp [r]; field_simp [(sub_pos.mpr hq_gt1).ne']; ring⟩
    -- Use `eLpNorm` / Hölder on `lintegral`:
    let μ := weightedBergmanMeasure α
    have hf_e : ∫⁻ z, ENNReal.ofReal (‖f z‖) ^ q ∂μ ≤ ENNReal.ofReal (131072 * α * ‖f‖ ^ q) := by
      have heq : (fun z : ℂ ↦ ENNReal.ofReal ‖f z‖ ^ q) =
          fun z ↦ ENNReal.ofReal (‖f z‖ ^ q) := by
        funext z; rw [ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hq.le]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_f
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal (integral_norm_rpow_weightedBergman_le hp hα f)
    have hg_e : ∫⁻ z, ENNReal.ofReal (‖g z‖) ^ q ∂μ ≤ ENNReal.ofReal (131072 * α * ‖g‖ ^ q) := by
      have heq : (fun z : ℂ ↦ ENNReal.ofReal ‖g z‖ ^ q) =
          fun z ↦ ENNReal.ofReal (‖g z‖ ^ q) := by
        funext z; rw [ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hq.le]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_g
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal (integral_norm_rpow_weightedBergman_le hp hα g)
    have hfg_e : ∫⁻ z, ENNReal.ofReal (‖(f - g) z‖) ^ q ∂μ ≤
        ENNReal.ofReal (131072 * α * ‖f - g‖ ^ q) := by
      have heq : (fun z : ℂ ↦ ENNReal.ofReal ‖(f - g) z‖ ^ q) =
          fun z ↦ ENNReal.ofReal (‖(f - g) z‖ ^ q) := by
        funext z; rw [ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hq.le]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_fg
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal (integral_norm_rpow_weightedBergman_le hp hα (f - g))
    have hmeas_sum : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal ((‖f z‖ + ‖g z‖) ^ (q - 1))) μ :=
      (WeightedBergman.aestronglyMeasurable_of_continuousOn_ball
        ((f.continuousOn.norm.add g.continuousOn.norm).rpow_const
          fun _ _ ↦ Or.inr (sub_pos.mpr hq_gt1).le)).aemeasurable.ennreal_ofReal
    have hmeas_diff : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal ‖(f - g) z‖) μ :=
      (WeightedBergman.aestronglyMeasurable_of_continuousOn_ball
        ((f - g).continuousOn.norm)).aemeasurable.ennreal_ofReal
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj.symm hmeas_sum hmeas_diff
    -- Bound `(∫⁻ (‖f z‖ + ‖g z‖)^((q-1)*r))^(1/r)`:
    have hsum_r : (∫⁻ z, ENNReal.ofReal ((‖f z‖ + ‖g z‖) ^ (q - 1)) ^ r ∂μ) ^ (1 / r) ≤
        (ENNReal.ofReal (131072 * α) ^ (1 / q) * ENNReal.ofReal (‖f‖ + ‖g‖)) ^ (q - 1) := by
      have heq1 : ∀ z : ℂ, ENNReal.ofReal ((‖f z‖ + ‖g z‖) ^ (q - 1)) ^ r =
          (ENNReal.ofReal ‖f z‖ + ENNReal.ofReal ‖g z‖) ^ q := fun z ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg
            (add_nonneg (_root_.norm_nonneg _) (_root_.norm_nonneg _))
            (sub_pos.mpr hq_gt1).le,
          ← ENNReal.rpow_mul,
          show (q - 1) * r = q by dsimp [r]; field_simp [(sub_pos.mpr hq_gt1).ne'],
          ENNReal.ofReal_add (_root_.norm_nonneg _) (_root_.norm_nonneg _)]
      simp_rw [heq1]
      have hmink := ENNReal.lintegral_Lp_add_le
        (WeightedBergman.aestronglyMeasurable_of_continuousOn_ball (α := α)
          f.continuousOn.norm).aemeasurable.ennreal_ofReal
        (WeightedBergman.aestronglyMeasurable_of_continuousOn_ball (α := α)
          g.continuousOn.norm).aemeasurable.ennreal_ofReal
        hq_gt1.le
      have hfq : (∫⁻ z, ENNReal.ofReal ‖f z‖ ^ q ∂μ) ^ (1 / q) ≤
          ENNReal.ofReal (131072 * α) ^ (1 / q) * ENNReal.ofReal ‖f‖ := by
        refine (ENNReal.rpow_le_rpow hf_e (by positivity)).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 131072 * α),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (hardy_norm_nonneg p f) hq.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
      have hgq : (∫⁻ z, ENNReal.ofReal ‖g z‖ ^ q ∂μ) ^ (1 / q) ≤
          ENNReal.ofReal (131072 * α) ^ (1 / q) * ENNReal.ofReal ‖g‖ := by
        refine (ENNReal.rpow_le_rpow hg_e (by positivity)).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 131072 * α),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (hardy_norm_nonneg p g) hq.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
      have hbase : (∫⁻ z, (ENNReal.ofReal ‖f z‖ + ENNReal.ofReal ‖g z‖) ^ q ∂μ) ^ (1 / q) ≤
          ENNReal.ofReal (131072 * α) ^ (1 / q) * ENNReal.ofReal (‖f‖ + ‖g‖) := by
        calc (∫⁻ z, (ENNReal.ofReal ‖f z‖ + ENNReal.ofReal ‖g z‖) ^ q ∂μ) ^ (1 / q)
            ≤ (∫⁻ z, ENNReal.ofReal ‖f z‖ ^ q ∂μ) ^ (1 / q) +
                (∫⁻ z, ENNReal.ofReal ‖g z‖ ^ q ∂μ) ^ (1 / q) := hmink
          _ ≤ ENNReal.ofReal (131072 * α) ^ (1 / q) * ENNReal.ofReal ‖f‖ +
                ENNReal.ofReal (131072 * α) ^ (1 / q) * ENNReal.ofReal ‖g‖ :=
              add_le_add hfq hgq
          _ = ENNReal.ofReal (131072 * α) ^ (1 / q) * ENNReal.ofReal (‖f‖ + ‖g‖) := by
              rw [← mul_add, ← ENNReal.ofReal_add (hardy_norm_nonneg p f) (hardy_norm_nonneg p g)]
      calc (∫⁻ z, (ENNReal.ofReal ‖f z‖ + ENNReal.ofReal ‖g z‖) ^ q ∂μ) ^ (1 / r)
          = ((∫⁻ z, (ENNReal.ofReal ‖f z‖ + ENNReal.ofReal ‖g z‖) ^ q ∂μ) ^ (1 / q)) ^ (q - 1) := by
            rw [← ENNReal.rpow_mul, show (1 / q) * (q - 1) = 1 / r by
              dsimp [r]; field_simp [hq.ne', (sub_pos.mpr hq_gt1).ne']]
        _ ≤ (ENNReal.ofReal (131072 * α) ^ (1 / q) * ENNReal.ofReal (‖f‖ + ‖g‖)) ^ (q - 1) :=
            ENNReal.rpow_le_rpow hbase (sub_pos.mpr hq_gt1).le
    have hfg_q : (∫⁻ z, ENNReal.ofReal ‖(f - g) z‖ ^ q ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal (131072 * α) ^ (1 / q) * ENNReal.ofReal ‖f - g‖ := by
      refine (ENNReal.rpow_le_rpow hfg_e (by positivity)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 131072 * α),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (hardy_norm_nonneg p (f - g)) hq.le,
        ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
    have hlin_bd :
        ∫⁻ z, ENNReal.ofReal (|‖f z‖ ^ q - ‖g z‖ ^ q|) ∂μ ≤
          ENNReal.ofReal (q * (131072 * α) * (‖f‖ + ‖g‖) ^ (q - 1) * ‖f - g‖) := by
      calc ∫⁻ z, ENNReal.ofReal (|‖f z‖ ^ q - ‖g z‖ ^ q|) ∂μ
          ≤ ∫⁻ z, ENNReal.ofReal q *
              (ENNReal.ofReal ((‖f z‖ + ‖g z‖) ^ (q - 1)) * ENNReal.ofReal ‖(f - g) z‖) ∂μ := by
            refine lintegral_mono fun z ↦ ?_
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (add_nonneg (_root_.norm_nonneg _)
                  (_root_.norm_nonneg _)) _),
              ← ENNReal.ofReal_mul hq.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have h := norm_rpow_sub_le_of_pos hq (f z) (g z)
            rw [ite_eq_right (not_le.mpr hq_gt1), ← diskHardy_sub_apply, mul_assoc] at h
            exact h
        _ = ENNReal.ofReal q * ∫⁻ z,
              ENNReal.ofReal ((‖f z‖ + ‖g z‖) ^ (q - 1)) * ENNReal.ofReal ‖(f - g) z‖ ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal q *
              ((∫⁻ z, ENNReal.ofReal ((‖f z‖ + ‖g z‖) ^ (q - 1)) ^ r ∂μ) ^ (1 / r) *
                (∫⁻ z, ENNReal.ofReal ‖(f - g) z‖ ^ q ∂μ) ^ (1 / q)) :=
            mul_le_mul_right hholder _
        _ ≤ ENNReal.ofReal q *
              ((ENNReal.ofReal (131072 * α) ^ (1 / q) * ENNReal.ofReal (‖f‖ + ‖g‖)) ^ (q - 1) *
                (ENNReal.ofReal (131072 * α) ^ (1 / q) * ENNReal.ofReal ‖f - g‖)) :=
            mul_le_mul_right (mul_le_mul hsum_r hfg_q (bot_le) (bot_le)) _
        _ = ENNReal.ofReal (q * (131072 * α) * (‖f‖ + ‖g‖) ^ (q - 1) * ‖f - g‖) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_pos.mpr hq_gt1).le,
              ← ENNReal.rpow_mul,
              show ENNReal.ofReal (131072 * α) ^ ((1 / q) * (q - 1)) *
                    ENNReal.ofReal (‖f‖ + ‖g‖) ^ (q - 1) *
                    (ENNReal.ofReal (131072 * α) ^ (1 / q) * ENNReal.ofReal ‖f - g‖) =
                  (ENNReal.ofReal (131072 * α) ^ ((1 / q) * (q - 1)) *
                    ENNReal.ofReal (131072 * α) ^ (1 / q)) *
                    (ENNReal.ofReal (‖f‖ + ‖g‖) ^ (q - 1) * ENNReal.ofReal ‖f - g‖) by ring,
              ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
                ENNReal.ofReal_ne_top,
              show (1 / q) * (q - 1) + 1 / q = 1 by field_simp [hq.ne']; ring,
              ENNReal.rpow_one,
              ENNReal.ofReal_rpow_of_nonneg
                (add_nonneg (hardy_norm_nonneg p f) (hardy_norm_nonneg p g))
                (sub_pos.mpr hq_gt1).le,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg
                (add_nonneg (hardy_norm_nonneg p f) (hardy_norm_nonneg p g)) _),
              ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 131072 * α),
              ← ENNReal.ofReal_mul hq.le]
            congr 1; ring
    have hnorm_le : |∫ z, (‖f z‖ ^ q - ‖g z‖ ^ q) ∂μ| ≤
        ∫ z, |‖f z‖ ^ q - ‖g z‖ ^ q| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun z ↦ ‖f z‖ ^ q - ‖g z‖ ^ q)
    refine hnorm_le.trans ?_
    have habs_int : Integrable (fun z : ℂ ↦ |‖f z‖ ^ q - ‖g z‖ ^ q|) μ :=
      (hint_f.sub hint_g).abs
    have hof : ENNReal.ofReal (∫ z, |‖f z‖ ^ q - ‖g z‖ ^ q| ∂μ) ≤
        ENNReal.ofReal (q * (131072 * α) * (‖f‖ + ‖g‖) ^ (q - 1) * ‖f - g‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal habs_int (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      exact hlin_bd
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg hq.le (by positivity))
      (Real.rpow_nonneg (add_nonneg (hardy_norm_nonneg p f) (hardy_norm_nonneg p g)) _))
      (hardy_norm_nonneg p (f - g)))).mp hof

/-- **Bergman-to-Hardy `pα`-th power norm limit (`main.tex:326`)**: for every `0 < p` and
`f : Complex.DiskHardySpace p`,
`‖hardyToWeightedBergman hp hα f‖ ^ (p * α) → ‖f‖ ^ p` as `α → 1⁺`. -/
theorem tendsto_norm_rpow_hardyToWeightedBergman {p : ℝ} (hp : 0 < p)
    (f : Complex.DiskHardySpace p) :
    Tendsto
      (fun α : ℝ ↦ if hα : 1 < α then ‖hardyToWeightedBergman hp hα f‖ ^ (p * α) else 0)
      (𝓝[>] (1 : ℝ)) (𝓝 (‖f‖ ^ p)) := by
  let _ : Fact (0 < p) := ⟨hp⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Step 1: Choose `r ∈ (0, 1)` close enough to `1` that both the Hardy norm difference and
  -- uniform Bergman approximation error for `f_r` are `< ε / 3`:
  have hrad_lim := tendsto_hardy_radialMean hp f
  have hsub_lim := tendsto_norm_sub_hardyRadDil hp f
  have hB : 0 < max 1 (2 * ‖f‖) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_est : ℝ := max (262144 : ℝ) ((2 * p) * 262144 * (max 1 (2 * ‖f‖)) ^ (2 * p))
  have hC_pos : 0 < C_est := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h_err_lim : Tendsto (fun r : ℝ ↦
      let d := if hr : r ∈ Ico (0 : ℝ) 1 then ‖f - hardyRadDil p hp r hr.1 hr.2 f‖ else 0
      max (262144 * d ^ (min p 1)) (C_est * d)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hd_pow : Tendsto (fun r : ℝ ↦
        (if hr : r ∈ Ico (0 : ℝ) 1 then ‖f - hardyRadDil p hp r hr.1 hr.2 f‖ else 0) ^ (min p 1))
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (min p 1) = 0 := Real.zero_rpow (lt_min hp zero_lt_one).ne'
      have hc := ((Real.continuous_rpow_const (lt_min hp zero_lt_one).le).tendsto 0).comp hsub_lim
      rwa [h0] at hc
    simpa using (hd_pow.const_mul 262144).max (hsub_lim.const_mul C_est)
  have h1 := (Metric.tendsto_nhds.mp hrad_lim) (ε / 3) (by positivity)
  have h2 := (Metric.tendsto_nhds.mp h_err_lim) (ε / 3) (by positivity)
  have h3 := (Metric.tendsto_nhds.mp hsub_lim) 1 zero_lt_one
  have hev_r : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      r ∈ Ioo (0 : ℝ) 1 ∧
      dist (Complex.DiskHardySpace.radialMean p f r) (‖f‖ ^ p) < ε / 3 ∧
      dist (if hr : r ∈ Ico (0 : ℝ) 1 then ‖f - hardyRadDil p hp r hr.1 hr.2 f‖ else 0) 0 < 1 ∧
      dist (max (262144 * (if hr : r ∈ Ico (0 : ℝ) 1 then
          ‖f - hardyRadDil p hp r hr.1 hr.2 f‖ else 0) ^ (min p 1))
        (C_est * (if hr : r ∈ Ico (0 : ℝ) 1 then
          ‖f - hardyRadDil p hp r hr.1 hr.2 f‖ else 0))) 0 < ε / 3 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, h1, h3, h2] with r hr h1r h3r h2r
    exact ⟨hr, h1r, h3r, h2r⟩
  obtain ⟨r, hr, h1r, h3r, h2r⟩ := hev_r.exists
  have hrco : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  have hrad_close : |Complex.DiskHardySpace.radialMean p f r - ‖f‖ ^ p| < ε / 3 := by
    simpa [Real.dist_eq] using h1r
  have hdiff_lt1 : ‖f - hardyRadDil p hp r hr.1.le hr.2 f‖ < 1 := by
    rw [dite_eq_left hrco, Real.dist_eq, sub_zero, abs_of_nonneg (hardy_norm_nonneg p _)] at h3r
    exact h3r
  have herr_close :
      max (262144 * ‖f - hardyRadDil p hp r hr.1.le hr.2 f‖ ^ (min p 1))
        (C_est * ‖f - hardyRadDil p hp r hr.1.le hr.2 f‖) < ε / 3 := by
    simp only [dite_eq_left hrco, Real.dist_eq, sub_zero] at h2r
    rwa [abs_of_nonneg (le_trans (mul_nonneg hC_pos.le (hardy_norm_nonneg p _))
      (le_max_right _ _))] at h2r
  let fr : Complex.DiskHardySpace p := hardyRadDil p hp r hr.1.le hr.2 f
  let g : ℂ → ℂ := fun z ↦ f ((r : ℂ) * z)
  have hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1) :=
    f.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.mp hz)).trans_lt hr.2
  have hfr_lim := Metric.tendsto_nhds.mp
    (tendsto_bergman_norm_rpow_of_continuousOn_closedBall hp hg_cont)
    (ε / 3) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT one_lt_two, hfr_lim] with α hα hα_fr
  rw [dite_eq_left hα.1, Real.dist_eq]
  have hpα : 0 < p * α := mul_pos hp (zero_lt_one.trans hα.1)
  have hnorm_eq : ‖hardyToWeightedBergman hp hα.1 f‖ ^ (p * α) =
      ∫ z : ℂ, ‖f z‖ ^ (p * α) ∂weightedBergmanMeasure α := by
    rw [WeightedBergman.norm_rpow_eq_integral hpα]
    refine integral_congr_ae ((ae_mem_ball_weightedBergmanMeasure α).mono fun z hz ↦ ?_)
    dsimp only
    rw [hardyToWeightedBergman_apply_of_mem hp hα.1 f hz]
  have hg_int_eq : ∫ z : ℂ, ‖g z‖ ^ (p * α) ∂weightedBergmanMeasure α =
      ∫ z : ℂ, ‖fr z‖ ^ (p * α) ∂weightedBergmanMeasure α := by
    refine integral_congr_ae ((ae_mem_ball_weightedBergmanMeasure α).mono fun z hz ↦ ?_)
    dsimp only [fr, g]
    rw [hardyRadDil_apply_of_mem p hp r hr.1.le hr.2 f hz]
  have hrad_eq : ∫ θ, ‖g (circleChar θ)‖ ^ p ∂unitCircleMeasure =
      Complex.DiskHardySpace.radialMean p f r := by
    rw [Complex.DiskHardySpace.radialMean_def]
  -- Bound `|∫ ‖f‖^(pα) - ∫ ‖fr‖^(pα)| < ε / 3`:
  have hstep1 : |(∫ z : ℂ, ‖f z‖ ^ (p * α) ∂weightedBergmanMeasure α) -
      (∫ z : ℂ, ‖fr z‖ ^ (p * α) ∂weightedBergmanMeasure α)| < ε / 3 := by
    have hbd := abs_integral_weightedBergman_sub_le hp hα.1 f fr
    refine lt_of_le_of_lt hbd ?_
    split_ifs with hq1
    · have hmin_le : min p 1 ≤ p * α := le_trans (min_le_left p 1) (by nlinarith [hα.1])
      have hd_le : ‖f - fr‖ ^ (p * α) ≤ ‖f - fr‖ ^ (min p 1) := by
        rcases (hardy_norm_nonneg p (f - fr)).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow hpα.ne', Real.zero_rpow (lt_min hp zero_lt_one).ne']
        · exact Real.rpow_le_rpow_of_exponent_ge hpos hdiff_lt1.le hmin_le
      have h1 : 131072 * α * ‖f - fr‖ ^ (p * α) ≤ 262144 * ‖f - fr‖ ^ (min p 1) := by
        calc 131072 * α * ‖f - fr‖ ^ (p * α)
            ≤ 131072 * 2 * ‖f - fr‖ ^ (min p 1) :=
              mul_le_mul (by linarith [hα.2]) hd_le (Real.rpow_nonneg (hardy_norm_nonneg p _) _)
                (by norm_num)
          _ = 262144 * ‖f - fr‖ ^ (min p 1) := by ring
      exact h1.trans_lt (lt_of_le_of_lt (le_max_left _ _) herr_close)
    · push Not at hq1
      have hfr_le : ‖fr‖ ≤ ‖f‖ := norm_hardyRadDil_le hp hr.1.le hr.2 f
      have hsum_le : ‖f‖ + ‖fr‖ ≤ max 1 (2 * ‖f‖) :=
        (by linarith : ‖f‖ + ‖fr‖ ≤ 2 * ‖f‖).trans (le_max_right _ _)
      have hpow_le : (‖f‖ + ‖fr‖) ^ (p * α - 1) ≤ (max 1 (2 * ‖f‖)) ^ (2 * p) :=
        (Real.rpow_le_rpow (add_nonneg (hardy_norm_nonneg p f) (hardy_norm_nonneg p fr))
          hsum_le (sub_pos.mpr hq1).le).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by nlinarith [hα.2]))
      have hcoeff : p * α * (131072 * α) * (‖f‖ + ‖fr‖) ^ (p * α - 1) ≤ C_est := by
        calc p * α * (131072 * α) * (‖f‖ + ‖fr‖) ^ (p * α - 1)
            ≤ (2 * p) * 262144 * (max 1 (2 * ‖f‖)) ^ (2 * p) := by
              have h1 : p * α * (131072 * α) ≤ (2 * p) * 262144 := by nlinarith [hp, hα.1, hα.2]
              exact mul_le_mul h1 hpow_le
                (Real.rpow_nonneg (add_nonneg (hardy_norm_nonneg p f) (hardy_norm_nonneg p fr)) _)
                (by positivity)
          _ ≤ C_est := le_max_right _ _
      exact (mul_le_mul_of_nonneg_right hcoeff (hardy_norm_nonneg p (f - fr))).trans_lt
        (lt_of_le_of_lt (le_max_right _ _) herr_close)
  rw [Real.dist_eq, hg_int_eq, hrad_eq] at hα_fr
  rw [hnorm_eq]
  have htri : (∫ z : ℂ, ‖f z‖ ^ (p * α) ∂weightedBergmanMeasure α) - ‖f‖ ^ p =
      ((∫ z : ℂ, ‖f z‖ ^ (p * α) ∂weightedBergmanMeasure α) -
        (∫ z : ℂ, ‖fr z‖ ^ (p * α) ∂weightedBergmanMeasure α)) +
      ((∫ z : ℂ, ‖fr z‖ ^ (p * α) ∂weightedBergmanMeasure α) -
        Complex.DiskHardySpace.radialMean p f r) +
      (Complex.DiskHardySpace.radialMean p f r - ‖f‖ ^ p) := by ring
  rw [htri]
  calc |((∫ z : ℂ, ‖f z‖ ^ (p * α) ∂weightedBergmanMeasure α) -
          (∫ z : ℂ, ‖fr z‖ ^ (p * α) ∂weightedBergmanMeasure α)) +
        ((∫ z : ℂ, ‖fr z‖ ^ (p * α) ∂weightedBergmanMeasure α) -
          Complex.DiskHardySpace.radialMean p f r) +
        (Complex.DiskHardySpace.radialMean p f r - ‖f‖ ^ p)|
      ≤ |(∫ z : ℂ, ‖f z‖ ^ (p * α) ∂weightedBergmanMeasure α) -
          (∫ z : ℂ, ‖fr z‖ ^ (p * α) ∂weightedBergmanMeasure α)| +
        |(∫ z : ℂ, ‖fr z‖ ^ (p * α) ∂weightedBergmanMeasure α) -
          Complex.DiskHardySpace.radialMean p f r| +
        |Complex.DiskHardySpace.radialMean p f r - ‖f‖ ^ p| := by
        linarith [abs_add_le
          (((∫ z : ℂ, ‖f z‖ ^ (p * α) ∂weightedBergmanMeasure α) -
            (∫ z : ℂ, ‖fr z‖ ^ (p * α) ∂weightedBergmanMeasure α)) +
          ((∫ z : ℂ, ‖fr z‖ ^ (p * α) ∂weightedBergmanMeasure α) -
            Complex.DiskHardySpace.radialMean p f r))
          (Complex.DiskHardySpace.radialMean p f r - ‖f‖ ^ p),
          abs_add_le
            ((∫ z : ℂ, ‖f z‖ ^ (p * α) ∂weightedBergmanMeasure α) -
              (∫ z : ℂ, ‖fr z‖ ^ (p * α) ∂weightedBergmanMeasure α))
            ((∫ z : ℂ, ‖fr z‖ ^ (p * α) ∂weightedBergmanMeasure α) -
              Complex.DiskHardySpace.radialMean p f r)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Bergman-to-Hardy norm limit (`main.tex:220`)**: for every `0 < p` and
`f : Complex.DiskHardySpace p`, `‖hardyToWeightedBergman hp hα f‖ → ‖f‖` as `α → 1⁺`. -/
theorem tendsto_norm_hardyToWeightedBergman {p : ℝ} (hp : 0 < p)
    (f : Complex.DiskHardySpace p) :
    Tendsto
      (fun α : ℝ ↦ if hα : 1 < α then ‖hardyToWeightedBergman hp hα f‖ else 0)
      (𝓝[>] (1 : ℝ)) (𝓝 ‖f‖) := by
  have hlim_pow := tendsto_norm_rpow_hardyToWeightedBergman hp f
  have hexp_lim : Tendsto (fun α : ℝ ↦ 1 / (p * α)) (𝓝[>] (1 : ℝ)) (𝓝 (1 / p)) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ 1 / (p * α)) 1 :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by simp [hp.ne'])
    simpa [mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hcomb : Tendsto
      (fun α : ℝ ↦
        (if hα : 1 < α then ‖hardyToWeightedBergman hp hα f‖ ^ (p * α) else 0) ^ (1 / (p * α)))
      (𝓝[>] (1 : ℝ)) (𝓝 ((‖f‖ ^ p) ^ (1 / p))) := by
    rcases (hardy_norm_nonneg p f).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hp.ne', Real.zero_rpow (one_div_pos.mpr hp).ne']
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hpow0 := Metric.tendsto_nhds.mp hlim_pow ((min ε 1) ^ (2 * p)) (by positivity)
      rw [← h0, Real.zero_rpow hp.ne'] at hpow0
      filter_upwards [Ioo_mem_nhdsGT one_lt_two, hpow0] with α hα hαp
      rw [dite_eq_left hα.1, Real.dist_eq, sub_zero] at hαp ⊢
      have hpα : 0 < p * α := mul_pos hp (zero_lt_one.trans hα.1)
      rw [← Real.rpow_mul (WeightedBergman.norm_nonneg _), mul_one_div_cancel hpα.ne',
        Real.rpow_one, abs_of_nonneg (WeightedBergman.norm_nonneg _)]
      rw [abs_of_nonneg (Real.rpow_nonneg (WeightedBergman.norm_nonneg _) _)] at hαp
      have h1 : ‖hardyToWeightedBergman hp hα.1 f‖ ^ (p * α) < (min ε 1) ^ (p * α) :=
        hαp.trans_le (Real.rpow_le_rpow_of_exponent_ge (by positivity) (min_le_right ε 1)
          (by nlinarith [hα.2]))
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg (WeightedBergman.norm_nonneg _) _) h1
        (one_div_pos.mpr hpα)
      rw [← Real.rpow_mul (WeightedBergman.norm_nonneg _),
        ← Real.rpow_mul (by positivity : 0 ≤ min ε 1), mul_one_div_cancel hpα.ne',
        Real.rpow_one, Real.rpow_one] at h2
      exact h2.trans_le (min_le_left ε 1)
    · have hbase_pos : 0 < ‖f‖ ^ p := Real.rpow_pos_of_pos hpos p
      exact hlim_pow.rpow hexp_lim (Or.inl hbase_pos.ne')
  rw [← Real.rpow_mul (hardy_norm_nonneg p f), mul_one_div_cancel hp.ne', Real.rpow_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα1 : 1 < α := hα
  have hpα : 0 < p * α := mul_pos hp (zero_lt_one.trans hα1)
  rw [dite_eq_left hα1, dite_eq_left hα1, ← Real.rpow_mul (WeightedBergman.norm_nonneg _),
    mul_one_div_cancel hpα.ne', Real.rpow_one]

end BergmanToHardyLimit

end Papers.arxiv_2203_12349

end
