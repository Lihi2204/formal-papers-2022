module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515,
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14515.Defs
public import Papers.arxiv_2203_14515.BarycenterExample
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Cdf

/-!
# Example 2.10: Quantile PVF and Self-Similar Solutions

Formalization of Example 2.10 (`ex:2`) of Xiaoqian Gong and Benedetto Piccoli, *A measure model
for the spread of viral infections with mutations* (`arXiv:2203.14515`), using standard Lean
axioms. Includes the quantile PVF `V_φ`, the diffeomorphism solution from `δ₀`, the linear case
`φ(α) = α - 1/2`, the counterexample to the printed PDE `g_t + (x/t) g_x = 0`, and the actual
continuity PDE `g_t + (1/t) g + (x/t) g_x = 0`.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

public section

noncomputable section

/-! ### 5. Example 2.10: Quantile PVF and Self-Similar Solutions -/

/-- Quantile-ordered probability vector field `V_φ[I]` of Example 2.10 (`ex:2`). -/
def quantilePVF (φ : ℝ → ℝ) (I : Measure ℝ) : Measure (ℝ × ℝ) :=
  if I univ = 0 then 0
  else I univ • (volume.restrict (Ioo (0 : ℝ) 1)).map
    (fun u ↦ (((I univ)⁻¹ • I).quantile u, φ u))

theorem quantilePVF_def (φ : ℝ → ℝ) (I : Measure ℝ) :
    quantilePVF φ I = if I univ = 0 then 0 else
      I univ • (volume.restrict (Ioo (0 : ℝ) 1)).map
        (fun u ↦ (((I univ)⁻¹ • I).quantile u, φ u)) := by rfl

theorem quantilePVF_fst {φ : ℝ → ℝ} (hφ : Measurable φ) {I : Measure ℝ} [IsFiniteMeasure I] :
    (quantilePVF φ I).fst = I := by
  rw [quantilePVF_def]; split_ifs with h0
  · rw [Measure.measure_univ_eq_zero.mp h0]; simp [Measure.fst]
  · have : IsProbabilityMeasure ((I univ)⁻¹ • I) :=
      ⟨by simp [ENNReal.inv_mul_cancel h0 (measure_ne_top I univ)]⟩
    rw [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_map measurable_fst ((Measure.measurable_quantile _).prodMk hφ),
      show Prod.fst ∘ (fun u ↦ (((I univ)⁻¹ • I).quantile u, φ u)) =
        ((I univ)⁻¹ • I).quantile by rfl,
      Measure.map_quantile_volume_Ioo, smul_smul,
      ENNReal.mul_inv_cancel h0 (measure_ne_top I univ), one_smul]

theorem isCompactFiniteMeasure_quantilePVF {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ M) {I : Measure ℝ} (hI : IsCompactFiniteMeasure I) :
    IsCompactFiniteMeasure (quantilePVF φ I) := by
  have := hI.isFiniteMeasure; rw [quantilePVF_def]; split_ifs with h0
  · exact isCompactFiniteMeasure_zero
  · let ν := (I univ)⁻¹ • I
    have : IsProbabilityMeasure ν :=
      ⟨by simp [ν, ENNReal.inv_mul_cancel h0 (measure_ne_top I univ)]⟩
    have hfin : IsFiniteMeasure (I univ • (volume.restrict (Ioo (0 : ℝ) 1)).map
        (fun u ↦ (ν.quantile u, φ u))) := ⟨by
      rw [smul_apply, smul_eq_mul, Measure.map_apply ((Measure.measurable_quantile ν).prodMk hφ)
        MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
      simp⟩
    obtain ⟨R, _, hR⟩ := hI.exists_support_subset_ball
    have hK : IsCompact (Icc (-R) R ×ˢ Icc (-M) M) := isCompact_Icc.prod isCompact_Icc
    refine isCompactFiniteMeasure_iff.mpr
      ⟨hfin, hK.of_isClosed_subset Measure.isClosed_support ?_⟩
    rw [Measure.support_smul_measure _ _ h0]; intro p hp; by_contra hnot
    refine ((Measure.mem_support_iff_forall p).mp hp _
      (hK.isClosed.isOpen_compl.mem_nhds hnot)).ne' ?_
    rw [Measure.map_apply ((Measure.measurable_quantile ν).prodMk hφ)
      hK.isClosed.measurableSet.compl, Measure.restrict_apply' measurableSet_Ioo]
    refine measure_mono_null (fun u ⟨hno, hu0, hu1⟩ ↦ False.elim <| hno ⟨?_,
      abs_le.mp (hφ_bdd u ⟨hu0, hu1⟩)⟩) measure_empty
    have hνs : ν.support = I.support :=
      Measure.support_smul_measure _ _ (ENNReal.inv_ne_zero.mpr (measure_ne_top I univ))
    exact Set.ordConnected_Icc.quantile_mem (by
      filter_upwards [ae_iff.mpr ν.measure_compl_support] with x hx
      exact abs_le.mp (le_of_lt (by
        simpa [Metric.mem_ball, dist_zero_right] using hR (hνs ▸ hx))))
      hu0 hu1

theorem isPVF_quantilePVF {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ M) : IsPVF (liftPVF1D (quantilePVF φ)) :=
  isPVF_iff.mpr fun μ hμ ↦ by
    have := hμ.isFiniteMeasure
    have hμ1 : IsCompactFiniteMeasure (μ.map euc1ToReal) := isCompactFiniteMeasure_iff.mpr
      ⟨inferInstance, by
        rw [show (⇑euc1ToReal : Euc 1 → ℝ) = ⇑euc1ToReal.toHomeomorph from rfl,
          Measure.support_map_homeomorph]
        exact hμ.isCompact_support.image euc1ToReal.continuous⟩
    have hq := isCompactFiniteMeasure_quantilePVF hφ hφ_bdd hμ1
    have := hq.isFiniteMeasure; rw [liftPVF1D_def]
    let e : (ℝ × ℝ) ≃ₜ TangentEuc 1 :=
      euc1ToReal.symm.toHomeomorph.prodCongr euc1ToReal.symm.toHomeomorph
    refine ⟨isCompactFiniteMeasure_iff.mpr ⟨inferInstance, ?_⟩, ?_⟩
    · rw [show Prod.map (⇑euc1ToReal.symm) (⇑euc1ToReal.symm) = ⇑e by rfl,
        Measure.support_map_homeomorph _ e]; exact hq.isCompact_support.image e.continuous
    · rw [Measure.fst, Measure.map_map measurable_fst
        (euc1ToReal.symm.continuous.measurable.prodMap euc1ToReal.symm.continuous.measurable),
        show Prod.fst ∘ Prod.map (⇑euc1ToReal.symm) (⇑euc1ToReal.symm) =
          (⇑euc1ToReal.symm) ∘ Prod.fst by rfl,
        ← Measure.map_map euc1ToReal.symm.continuous.measurable measurable_fst, ← Measure.fst,
        quantilePVF_fst hφ,
        Measure.map_map euc1ToReal.symm.continuous.measurable euc1ToReal.continuous.measurable]
      simp

theorem isSupportSublinear_quantilePVF {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ M) :
    IsSupportSublinear (liftPVF1D (quantilePVF φ)) :=
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hφ_bdd (1 / 2) (by norm_num))
  isSupportSublinear_iff.mpr ⟨M + 1, by positivity, fun μ _ R hR _ p hp ↦ by
    let e : (ℝ × ℝ) ≃ₜ TangentEuc 1 :=
      euc1ToReal.symm.toHomeomorph.prodCongr euc1ToReal.symm.toHomeomorph
    rw [liftPVF1D_def, show Prod.map (⇑euc1ToReal.symm) (⇑euc1ToReal.symm) = ⇑e by rfl,
      Measure.support_map_homeomorph _ e] at hp
    obtain ⟨⟨x, v⟩, hxv, rfl⟩ := hp
    have hvM : |v| ≤ M := by
      by_contra hlt; push Not at hlt
      have ho : IsOpen {q : ℝ × ℝ | M < |q.2|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
      refine ((Measure.mem_support_iff_forall (x, v)).mp hxv _ (ho.mem_nhds hlt)).ne' ?_
      rw [quantilePVF_def]; split_ifs with h0
      · simp
      · rw [smul_apply, smul_eq_mul, Measure.map_apply ((Measure.measurable_quantile _).prodMk hφ)
          ho.measurableSet, Measure.restrict_apply' measurableSet_Ioo,
          show ((fun u ↦ ((((μ.map euc1ToReal) univ)⁻¹ • μ.map euc1ToReal).quantile u, φ u)) ⁻¹'
            {q : ℝ × ℝ | M < |q.2|}) ∩ Ioo (0 : ℝ) 1 = ∅ by
              ext u; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false,
                iff_false, not_and]; exact fun hgt hu ↦ (not_le_of_gt hgt) (hφ_bdd u hu),
          measure_empty, mul_zero]
    have hnorm : ‖(e (x, v)).2‖ = |v| := by
      change ‖euc1ToReal.symm v‖ = |v|; rw [euc1ToReal.symm.norm_map, Real.norm_eq_abs]
    rw [hnorm]; nlinarith⟩

/-- Equivalence of `quantilePVF` with `eq:MDE-cum-phi` on non-atomic probability measures. -/
theorem quantilePVF_eq_map_cdf_of_noAtoms {φ : ℝ → ℝ} (hφ : Measurable φ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    quantilePVF φ μ = μ.map fun x ↦ (x, φ (cdf μ x)) := by
  rw [quantilePVF_def]; simp only [measure_univ, one_ne_zero, ↓reduceIte, inv_one, one_smul]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc, ← Measure.cdf_map_eq_volume_restrict μ,
    Measure.map_map ((Measure.measurable_quantile μ).prodMk hφ) (cdf μ).mono.measurable]
  exact Measure.map_congr (by filter_upwards [Measure.quantile_cdf_ae μ] with x hx; simp [hx])

/-- Equivalence of `quantilePVF` with `eq:MDE-cum-phi` on atoms. -/
theorem quantilePVF_singleton_prod {φ : ℝ → ℝ} (hφ : Measurable φ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (x : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    quantilePVF φ μ ({x} ×ˢ B) =
      ((volume.restrict (Icc (μ.real (Iio x)) (cdf μ x))).map φ) B := by
  rw [quantilePVF_def]
  simp only [measure_univ, one_ne_zero, ↓reduceIte, inv_one, one_smul,
    Measure.map_apply ((Measure.measurable_quantile μ).prodMk hφ)
      ((measurableSet_singleton x).prod hB),
    Measure.map_apply hφ hB, Measure.restrict_apply' measurableSet_Ioo,
    Measure.restrict_apply' measurableSet_Icc]
  refine le_antisymm (measure_mono fun u ⟨⟨hq, huB⟩, h0, h1⟩ ↦
    ⟨huB, hq ▸ Measure.measureReal_Iio_quantile_le μ h0,
      (Measure.quantile_le_iff μ h0 h1).mp hq.le⟩)
    ((show volume ((φ ⁻¹' B) ∩ Ioo (μ.real (Iio x)) (cdf μ x)) =
        volume ((φ ⁻¹' B) ∩ Icc (μ.real (Iio x)) (cdf μ x)) by
      rw [← Measure.restrict_apply (hB.preimage hφ), ← Measure.restrict_apply (hB.preimage hφ),
        Measure.restrict_congr_set Ioo_ae_eq_Icc]) ▸ measure_mono fun u ⟨huB, hu1, hu2⟩ ↦ ?_)
  have h0 : 0 < u := lt_of_le_of_lt measureReal_nonneg hu1
  have h1 : u < 1 := lt_of_lt_of_le hu2 (cdf_le_one μ x)
  refine ⟨⟨le_antisymm ((Measure.quantile_le_iff μ h0 h1).mpr hu2.le) ?_, huB⟩, h0, h1⟩
  by_contra hlt; push Not at hlt
  have : cdf μ (μ.quantile u) ≤ μ.real (Iio x) := by
    rw [cdf_eq_real]; exact measureReal_mono (Iic_subset_Iio.mpr hlt)
  linarith [Measure.le_cdf_quantile μ h1]

/-- Density `g(t, x) = 1 / (t φ'(φ⁻¹(x / t)))` on `t · φ([0, 1])` (0 outside) of Example 2.10. -/
def diffeoDensity (φ ψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x ∈ Icc (t * φ 0) (t * φ 1) then (t * deriv φ (ψ (x / t)))⁻¹ else 0

theorem diffeoDensity_def (φ ψ : ℝ → ℝ) (t x : ℝ) :
    diffeoDensity φ ψ t x =
      if x ∈ Icc (t * φ 0) (t * φ 1) then (t * deriv φ (ψ (x / t)))⁻¹ else 0 := by rfl

/-- Measure `μ(t)` equal to `δ_0` at `t = 0` and `g(t, ·) λ` for `t > 0`. -/
def diffeoMeasure (φ ψ : ℝ → ℝ) (t : ℝ) : Measure ℝ :=
  if t = 0 then Measure.dirac 0
  else volume.withDensity fun x ↦ ENNReal.ofReal (diffeoDensity φ ψ t x)

theorem diffeoMeasure_def (φ ψ : ℝ → ℝ) (t : ℝ) :
    diffeoMeasure φ ψ t = if t = 0 then Measure.dirac 0
      else volume.withDensity fun x ↦ ENNReal.ofReal (diffeoDensity φ ψ t x) := by rfl

/-- Example 2.10 (`ex:2`), diffeomorphism case: `diffeoMeasure φ ψ t` equals the pushforward
`(volume.restrict (Ioo 0 1)).map (fun u ↦ t * φ u)` for all `t ≥ 0` and solves the weak MDE
`μ̇ = V_φ[μ]` from `δ_0` on `[0, T]`. -/
theorem example_2_10_diffeo_solution {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < deriv φ u)
    (hψ_left : ∀ u ∈ Icc (0 : ℝ) 1, ψ (φ u) = u)
    (hψ_right : ∀ y ∈ Icc (φ 0) (φ 1), φ (ψ y) = y)
    (hψ_maps : MapsTo ψ (Icc (φ 0) (φ 1)) (Icc (0 : ℝ) 1))
    {T : ℝ} (hT : 0 ≤ T) :
    (∀ t ≥ (0 : ℝ), diffeoMeasure φ ψ t =
      (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u ↦ t * φ u)) ∧
    IsMDESolution (liftPVF1D (quantilePVF φ)) T (Measure.dirac 0)
      (fun t ↦ (diffeoMeasure φ ψ t).map euc1ToReal.symm) := by
  have hφ_mono : StrictMonoOn φ (Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hφ.continuous.continuousOn fun u hu ↦
      hφ_pos u (interior_subset hu)
  have hmeas_eq : ∀ t ≥ (0 : ℝ),
      diffeoMeasure φ ψ t = (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u ↦ t * φ u) := by
    intro t ht; rcases ht.eq_or_lt with rfl | htpos
    · rw [diffeoMeasure_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ext s hs
      rw [Measure.map_apply (hφ.continuous.measurable.const_mul 0) hs,
        Measure.restrict_apply (hs.preimage (hφ.continuous.measurable.const_mul 0)),
        Measure.dirac_apply' _ hs]
      by_cases h0 : (0 : ℝ) ∈ s <;> simp [h0, Real.volume_Ioo]
    · rw [diffeoMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h htpos.ne']
      let h : ℝ → ℝ := fun u ↦ t * φ u
      have hh_inj : InjOn h (Ioo (0 : ℝ) 1) := fun _ hu₁ _ hu₂ heq ↦
        hφ_mono.injOn (Ioo_subset_Icc_self hu₁) (Ioo_subset_Icc_self hu₂)
          (mul_left_cancel₀ htpos.ne' heq)
      have hh_im : h '' Ioo (0 : ℝ) 1 = Ioo (t * φ 0) (t * φ 1) := by
        ext x; constructor
        · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
          exact ⟨mul_lt_mul_of_pos_left
            (hφ_mono (left_mem_Icc.mpr zero_le_one) ⟨h0.le, h1.le⟩ h0) htpos,
            mul_lt_mul_of_pos_left
            (hφ_mono ⟨h0.le, h1.le⟩ (right_mem_Icc.mpr zero_le_one) h1) htpos⟩
        · rintro ⟨h0, h1⟩
          have hxt : x / t ∈ Icc (φ 0) (φ 1) :=
            ⟨(le_div_iff₀ htpos).mpr (by linarith), (div_le_iff₀ htpos).mpr (by linarith)⟩
          have h0' : φ 0 < x / t := (lt_div_iff₀ htpos).mpr (by linarith)
          have h1' : x / t < φ 1 := (div_lt_iff₀ htpos).mpr (by linarith)
          have hu := hψ_maps hxt
          refine ⟨ψ (x / t), ⟨lt_of_le_of_ne hu.1 fun he ↦ ?_, lt_of_le_of_ne hu.2 fun he ↦ ?_⟩,
            by dsimp [h]; rw [hψ_right _ hxt, mul_div_cancel₀ _ htpos.ne']⟩ <;>
            · have := hψ_right _ hxt; (first | rw [← he] at this | rw [he] at this); linarith
      ext s hs
      rw [withDensity_apply _ hs, Measure.map_apply (hφ.continuous.measurable.const_mul t) hs,
        Measure.restrict_apply' measurableSet_Ioo,
        show ∫⁻ x in s, ENNReal.ofReal (diffeoDensity φ ψ t x) ∂volume =
            ∫⁻ x in Ioo (t * φ 0) (t * φ 1),
              s.indicator (fun x ↦ ENNReal.ofReal ((t * deriv φ (ψ (x / t)))⁻¹)) x ∂volume by
          rw [← lintegral_indicator hs, Measure.restrict_congr_set Ioo_ae_eq_Icc,
            ← lintegral_indicator measurableSet_Icc]
          exact lintegral_congr fun x ↦ by
            by_cases hxi : x ∈ Icc (t * φ 0) (t * φ 1) <;> by_cases hxs : x ∈ s <;>
              simp only [diffeoDensity_def, Set.indicator_of_mem, Set.indicator_of_notMem,
                hxi, hxs, ↓reduceIte, ENNReal.ofReal_zero, not_false_eq_true],
        ← hh_im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
          (fun u _ ↦ ((hφ.differentiable one_ne_zero u).hasDerivAt.const_mul t).hasDerivWithinAt)
          hh_inj,
        setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ show
            ENNReal.ofReal |t * deriv φ u| * s.indicator
              (fun x ↦ ENNReal.ofReal ((t * deriv φ (ψ (x / t)))⁻¹)) (h u) =
            (h ⁻¹' s).indicator 1 u by
          have hpos : 0 < t * deriv φ u := mul_pos htpos (hφ_pos u (Ioo_subset_Icc_self hu))
          by_cases hus : h u ∈ s
          · rw [Set.indicator_of_mem hus, Set.indicator_of_mem (show u ∈ h ⁻¹' s from hus),
              Pi.one_apply, abs_of_pos hpos,
              show ψ (h u / t) = u by dsimp [h]; rw [mul_div_cancel_left₀ _ htpos.ne',
                hψ_left u (Ioo_subset_Icc_self hu)],
              ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]
          · rw [Set.indicator_of_notMem hus, Set.indicator_of_notMem (show u ∉ h ⁻¹' s from hus),
              mul_zero],
        lintegral_indicator (hs.preimage (hφ.continuous.measurable.const_mul t))]
      simp [Measure.restrict_apply' measurableSet_Ioo]
  refine ⟨hmeas_eq, isMDESolution_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [diffeoMeasure_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Measure.map_dirac' euc1ToReal.symm.continuous.measurable]; simp
  · intro t ht
    have hm : Measurable (⇑euc1ToReal.symm ∘ fun u : ℝ ↦ t * φ u) :=
      euc1ToReal.symm.continuous.measurable.comp (hφ.continuous.measurable.const_mul t)
    rw [hmeas_eq t ht.1, Measure.map_map euc1ToReal.symm.continuous.measurable
      (hφ.continuous.measurable.const_mul t)]
    have hmass : ((volume.restrict (Ioo (0 : ℝ) 1)).map
        (⇑euc1ToReal.symm ∘ fun u ↦ t * φ u)) univ = 1 := by
      rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
        Real.volume_Ioo]; simp
    have hK : IsCompact (euc1ToReal.symm '' Icc (t * φ 0) (t * φ 1)) :=
      isCompact_Icc.image euc1ToReal.symm.continuous
    refine ⟨isCompactFiniteMeasure_iff.mpr ⟨⟨by rw [hmass]; simp⟩,
      hK.of_isClosed_subset Measure.isClosed_support fun p hp ↦ ?_⟩, by rw [hmass]; simp⟩
    by_contra hnot
    refine ((Measure.mem_support_iff_forall p).mp hp _
      (hK.isClosed.isOpen_compl.mem_nhds hnot)).ne' ?_
    rw [Measure.map_apply hm hK.isClosed.measurableSet.compl,
      Measure.restrict_apply' measurableSet_Ioo]
    exact measure_mono_null (fun u ⟨hnu, hu0, hu1⟩ ↦ False.elim <| hnu ⟨t * φ u,
      ⟨mul_le_mul_of_nonneg_left (hφ_mono.monotoneOn (left_mem_Icc.mpr zero_le_one)
        ⟨hu0.le, hu1.le⟩ hu0.le) ht.1,
       mul_le_mul_of_nonneg_left (hφ_mono.monotoneOn ⟨hu0.le, hu1.le⟩
        (right_mem_Icc.mpr zero_le_one) hu1.le) ht.1⟩, rfl⟩) measure_empty
  · intro f hf hf_supp
    let f₁ : ℝ → ℝ := f ∘ euc1ToReal.symm
    have hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁ := hf.comp euc1ToReal.symm.toContinuousLinearMap.contDiff
    have hf₁_supp : HasCompactSupport f₁ := hf_supp.comp_homeomorph euc1ToReal.symm.toHomeomorph
    obtain ⟨C₁, hC₁⟩ :=
      (hf₁.continuous_deriv (by simp)).bounded_above_of_compact_support hf₁_supp.deriv
    have hC₁_nn : 0 ≤ C₁ := le_trans (norm_nonneg _) (hC₁ 0)
    let M : ℝ := max |φ 0| |φ 1|
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    have hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ M := fun u hu ↦ by
      have h1 := hφ_mono.monotoneOn (left_mem_Icc.mpr zero_le_one)
        (Ioo_subset_Icc_self hu) hu.1.le
      have h2 := hφ_mono.monotoneOn (Ioo_subset_Icc_self hu)
        (right_mem_Icc.mpr zero_le_one) hu.2.le
      exact abs_le.mpr ⟨by linarith [neg_abs_le (φ 0), le_max_left |φ 0| |φ 1|],
        by linarith [le_abs_self (φ 1), le_max_right |φ 0| |φ 1|]⟩
    have hfderiv_eq : ∀ y v : ℝ,
        fderiv ℝ f (euc1ToReal.symm y) (euc1ToReal.symm v) = deriv f₁ y * v := fun y v ↦ by
      have hd1 : HasDerivAt f₁ (fderiv ℝ f (euc1ToReal.symm y) (euc1ToReal.symm 1)) y := by
        simpa [f₁] using ((hf.differentiable (by simp) (euc1ToReal.symm y)).hasFDerivAt.comp y
          (euc1ToReal.symm.toContinuousLinearMap.hasFDerivAt (x := y))).hasDerivAt
      rw [hd1.deriv, mul_comm, ← smul_eq_mul, ← map_smul, ← map_smul]; simp
    have hae_pos : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), 0 < s := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hs.1
    have hbound_u : ∀ s : ℝ, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ‖deriv f₁ (s * φ u) * φ u‖ ≤ C₁ * M := fun s ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hC₁ (s * φ u)) (hφ_bdd u hu)
        (abs_nonneg _) hC₁_nn
    have hmeas_u : ∀ s : ℝ, AEStronglyMeasurable (fun u ↦ deriv f₁ (s * φ u) * φ u)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      fun s ↦ (((hf₁.continuous_deriv (by simp)).comp (continuous_const.mul hφ.continuous)).mul
        hφ.continuous).aestronglyMeasurable
    have hint_u : ∀ s : ℝ, Integrable (fun u ↦ deriv f₁ (s * φ u) * φ u)
        (volume.restrict (Ioo (0 : ℝ) 1)) := fun s ↦
      Integrable.mono' (integrable_const (C₁ * M)) (hmeas_u s) (hbound_u s)
    have hint_eq : ∀ s > (0 : ℝ),
        Integrable (fun p : TangentEuc 1 ↦ fderiv ℝ f p.1 p.2)
          (liftPVF1D (quantilePVF φ) ((diffeoMeasure φ ψ s).map euc1ToReal.symm)) ∧
        ∫ p, fderiv ℝ f p.1 p.2 ∂(liftPVF1D (quantilePVF φ)
          ((diffeoMeasure φ ψ s).map euc1ToReal.symm)) =
          ∫ u in Ioo (0 : ℝ) 1, deriv f₁ (s * φ u) * φ u := fun s hs ↦ by
      have hPVF : liftPVF1D (quantilePVF φ) ((diffeoMeasure φ ψ s).map euc1ToReal.symm) =
          (volume.restrict (Ioo (0 : ℝ) 1)).map
            (fun u ↦ (euc1ToReal.symm (s * φ u), euc1ToReal.symm (φ u))) := by
        rw [liftPVF1D_def, Measure.map_map euc1ToReal.continuous.measurable
          euc1ToReal.symm.continuous.measurable]
        simp only [LinearIsometryEquiv.self_comp_symm, Measure.map_id, hmeas_eq s hs.le,
          quantilePVF_def]
        rw [show ((volume.restrict (Ioo (0 : ℝ) 1)).map (fun u ↦ s * φ u)) univ = 1 by
            rw [Measure.map_apply (hφ.continuous.measurable.const_mul s) MeasurableSet.univ,
              preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]; simp,
          ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, inv_one, one_smul, one_smul,
          Measure.map_map (euc1ToReal.symm.continuous.measurable.prodMap
            euc1ToReal.symm.continuous.measurable)
            ((Measure.measurable_quantile _).prodMk hφ.continuous.measurable)]
        have hmono : MonotoneOn (fun u ↦ s * φ u) (Ioo (0 : ℝ) 1) := fun _ hu₁ _ hu₂ hle ↦
          mul_le_mul_of_nonneg_left
            (hφ_mono.monotoneOn (Ioo_subset_Icc_self hu₁) (Ioo_subset_Icc_self hu₂) hle) hs.le
        exact Measure.map_congr
          (by filter_upwards [Measure.quantile_map_volume_Ioo_ae hmono] with u hu; simp [hu])
      rw [hPVF]
      have hcf : Continuous fun p : TangentEuc 1 ↦ fderiv ℝ f p.1 p.2 :=
        ((hf.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
      have hmg : Measurable fun u : ℝ ↦ (euc1ToReal.symm (s * φ u), euc1ToReal.symm (φ u)) :=
        (euc1ToReal.symm.continuous.measurable.comp (hφ.continuous.measurable.const_mul s)).prodMk
          (euc1ToReal.symm.continuous.measurable.comp hφ.continuous.measurable)
      refine ⟨(integrable_map_measure hcf.aestronglyMeasurable hmg.aemeasurable).mpr
        (by simpa [Function.comp_def, hfderiv_eq] using hint_u s), ?_⟩
      rw [integral_map hmg.aemeasurable hcf.aestronglyMeasurable]; simp [hfderiv_eq]
    let G : ℝ → ℝ := fun s ↦ ∫ u in Ioo (0 : ℝ) 1, f₁ (s * φ u)
    have hG_eq : ∀ s ≥ (0 : ℝ),
        ∫ x, f x ∂((diffeoMeasure φ ψ s).map euc1ToReal.symm) = G s := fun s hs ↦ by
      rw [hmeas_eq s hs, Measure.map_map euc1ToReal.symm.continuous.measurable
        (hφ.continuous.measurable.const_mul s),
        integral_map (euc1ToReal.symm.continuous.measurable.comp
          (hφ.continuous.measurable.const_mul s)).aemeasurable hf.continuous.aestronglyMeasurable]
      rfl
    have hG_deriv : ∀ t : ℝ, HasDerivAt G (∫ u in Ioo (0 : ℝ) 1, deriv f₁ (t * φ u) * φ u) t :=
      fun t ↦ (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s u ↦ f₁ (s * φ u))
        (F' := fun s u ↦ deriv f₁ (s * φ u) * φ u) (bound := fun _ ↦ C₁ * M) (s := univ) univ_mem
        (Eventually.of_forall fun s ↦ (hf₁.continuous.comp
          (continuous_const.mul hφ.continuous)).aestronglyMeasurable)
        (by obtain ⟨C₀, hC₀⟩ := hf₁.continuous.bounded_above_of_compact_support hf₁_supp
            exact Integrable.mono' (integrable_const C₀) (hf₁.continuous.comp
              (continuous_const.mul hφ.continuous)).aestronglyMeasurable
              (Eventually.of_forall fun u ↦ hC₀ _))
        (hmeas_u t)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu s _
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using hC₁ (s * φ u)) (hφ_bdd u hu)
              (abs_nonneg _) hC₁_nn)
        (integrable_const (C₁ * M))
        (by filter_upwards with u s _
            exact (hf₁.differentiable (by simp) _).hasDerivAt.comp s
              (by simpa using (hasDerivAt_id s).mul_const (φ u)))).2
    refine ⟨by filter_upwards [hae_pos] with s hs; exact (hint_eq s hs).1, ?_, ?_, ?_⟩
    · have hcont : Continuous fun s ↦ ∫ u in Ioo (0 : ℝ) 1, deriv f₁ (s * φ u) * φ u :=
        continuous_of_dominated hmeas_u hbound_u (integrable_const (C₁ * M))
          (Eventually.of_forall fun u ↦ ((hf₁.continuous_deriv (by simp)).comp
            (continuous_id.mul continuous_const)).mul continuous_const)
      exact hcont.integrableOn_Icc.congr_fun_ae
        (by filter_upwards [hae_pos] with s hs; exact (hint_eq s hs).2.symm)
    · let K : ℝ≥0 := ⟨C₁ * M, mul_nonneg hC₁_nn hM_nn⟩
      have hLip : LipschitzWith K G :=
        lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hG_deriv s).differentiableAt) fun s ↦ by
          rw [(hG_deriv s).deriv, ← NNReal.coe_le_coe, coe_nnNorm]
          exact ((norm_integral_le_integral_norm _).trans (integral_mono_ae (hint_u s).norm
            (integrable_const _) (hbound_u s))).trans (by simp [K]; rfl)
      exact (show LipschitzOnWith K
          (fun s ↦ ∫ x, f x ∂((diffeoMeasure φ ψ s).map euc1ToReal.symm)) (uIcc 0 T) from
        fun x hx y hy ↦ by
          rw [Set.uIcc_of_le hT] at hx hy; dsimp only; rw [hG_eq x hx.1, hG_eq y hy.1]
          exact hLip x y).absolutelyContinuousOnInterval
    · filter_upwards [hae_pos] with t ht
      rw [(hint_eq t ht).2]
      exact (hG_deriv t).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds ht] with s hs; exact hG_eq s (le_of_lt hs))

/-- Example 2.10 (`ex:2`), linear case `φ(α) = α - 1/2`: `g(t, x) = 1 / t` on `[-t/2, t/2]`. -/
theorem example_2_10_linear_case (t x : ℝ) :
    diffeoDensity (fun α ↦ α - 1 / 2) (fun y ↦ y + 1 / 2) t x =
      if x ∈ Icc (-t / 2) (t / 2) then 1 / t else 0 := by
  have hd : deriv (fun α : ℝ ↦ α - 1 / 2) (x / t + 1 / 2) = 1 :=
    ((hasDerivAt_id (x / t + 1 / 2)).sub_const (1 / 2 : ℝ)).deriv
  rw [diffeoDensity_def, hd, mul_one, ← one_div,
    show t * (0 - 1 / 2 : ℝ) = -t / 2 by ring, show t * (1 - 1 / 2 : ℝ) = t / 2 by ring]

/-- Example 2.10 (`ex:2`) PDE counterexample: the printed transport PDE `g_t + (x/t) g_x = 0`
fails for `g(t, x) = 1 / t`, yielding `-1 / t² ≠ 0`. -/
theorem example_2_10_pde_counterexample {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let g : ℝ → ℝ → ℝ := fun s _ ↦ 1 / s
    deriv (fun s ↦ g s x) t + (x / t) * deriv (fun y ↦ g t y) x = -(1 / t ^ 2) ∧
      deriv (fun s ↦ g s x) t + (x / t) * deriv (fun y ↦ g t y) x ≠ 0 := by
  intro g
  have heq : deriv (fun s ↦ g s x) t + (x / t) * deriv (fun y ↦ g t y) x = -(1 / t ^ 2) := by
    dsimp [g]
    rw [show deriv (fun s : ℝ ↦ 1 / s) t = -(1 / t ^ 2) by simp [one_div],
      deriv_const, mul_zero, add_zero]
  exact ⟨heq, heq ▸ neg_ne_zero.mpr (by positivity)⟩

/-- Example 2.10 (`ex:2`) repaired continuity PDE: every self-similar density
`g(t, x) = (1 / t) h(x / t)` with `h` differentiable at `x / t` satisfies
`∂_t g + (1 / t) g + (x / t) ∂_x g = 0` for `t ≠ 0`. -/
theorem example_2_10_continuity_pde {h : ℝ → ℝ} {t x : ℝ} (ht : t ≠ 0)
    (hh : DifferentiableAt ℝ h (x / t)) :
    let g : ℝ → ℝ → ℝ := fun s y ↦ (1 / s) * h (y / s)
    deriv (fun s ↦ g s x) t + (1 / t) * g t x + (x / t) * deriv (fun y ↦ g t y) x = 0 := by
  intro g
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(1 / t ^ 2)) t := by
    simpa [one_div] using hasDerivAt_inv ht
  have h2 : HasDerivAt (fun s : ℝ ↦ x / s) (-(x / t ^ 2)) t := by
    simpa [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv ht).const_mul x
  have hgt : HasDerivAt (fun s ↦ g s x)
      (-(1 / t ^ 2) * h (x / t) + (1 / t) * (deriv h (x / t) * (-(x / t ^ 2)))) t :=
    h1.mul (hh.hasDerivAt.comp t h2)
  have h3 : HasDerivAt (fun y : ℝ ↦ y / t) (1 / t) x := by
    simpa using (hasDerivAt_id x).div_const t
  have hgx : HasDerivAt (fun y ↦ g t y) ((1 / t) * (deriv h (x / t) * (1 / t))) x :=
    (hh.hasDerivAt.comp x h3).const_mul (1 / t)
  rw [hgt.deriv, hgx.deriv]; dsimp [g]; field_simp [ht]; ring

end

end

end Papers.arxiv_2203_14515
