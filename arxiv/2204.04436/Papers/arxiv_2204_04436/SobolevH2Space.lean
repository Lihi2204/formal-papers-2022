module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_04436.SobolevUnitInterval
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Sobolev Space `H²(0, 1)`: Definition, `W^{2,2}` Equivalence, and Compact Gram Operator

This module formalizes the weak-derivative Sobolev Hilbert space `H²(0, 1)` with inner product
`⟪u, v⟫_{L₂(0, 1)} + ⟪u'', v''⟫_{L₂(0, 1)}` from Felix Bartel, *Error Guarantees for Least
Squares Approximation with Noisy Samples in Domain Adaptation* (`arXiv:2204.04436v3`, Subsection
`\ref{subs:hs}`), under standard Lean axioms:

- `Papers.arxiv_2204_04436.sobolevH2Submodule`,
  `Papers.arxiv_2204_04436.SobolevH2Unit`,
  `Papers.arxiv_2204_04436.isClosed_sobolevH2Submodule`,
  `Papers.arxiv_2204_04436.sobolevH2ToL2`,
  `Papers.arxiv_2204_04436.sobolevH2Deriv1L2`,
  `Papers.arxiv_2204_04436.sobolevH2Deriv2L2`.
- `Papers.arxiv_2204_04436.sobolevH2UnitEquivWkp`: continuous linear equivalence to
  `TauCeti.Wkp volume unitOpenInterval 2 2` via the 1D Landau–Kolmogorov derivative bound.
- `Papers.arxiv_2204_04436.sobolevH2OfC2`,
  `Papers.arxiv_2204_04436.sobolevH2_exists_c1_representative`: smooth-function lifting and
  `C¹`/AC representatives.
- `Papers.arxiv_2204_04436.isCompactOperator_sobolevH2ToL2`,
  `Papers.arxiv_2204_04436.sobolevH2GramOp`,
  `Papers.arxiv_2204_04436.isCompactOperator_sobolevH2GramOp`,
  `Papers.arxiv_2204_04436.sobolevH2GramOp_isSymmetric`: compactness and self-adjointness of
  the embedding and Gram operator `W = Id* ∘ Id`.

## Source correspondence

* `paper_expand.tex`: Subsection `\ref{subs:hs}` (lines 661–696).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Real

private instance instIsFiniteMeasureUnitInterval : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact isFiniteMeasure_restrict.mpr (by simp)

private lemma unitIntervalMeasure_eq_restrict :
    unitIntervalMeasure = volume.restrict (unitOpenInterval : Set ℝ) := by
  rw [unitIntervalMeasure_def, unitOpenInterval_coe]

private lemma unitOpenInterval_eq_Ioo :
    unitOpenInterval = ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ :=
  TopologicalSpace.Opens.ext unitOpenInterval_coe

private lemma aeEq_unit_of_open {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)] g) : f =ᵐ[unitIntervalMeasure] g := by
  rwa [unitIntervalMeasure_eq_restrict]

private lemma aeEq_open_of_unit {f g : ℝ → ℝ} (h : f =ᵐ[unitIntervalMeasure] g) :
    f =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)] g := by
  rwa [← unitIntervalMeasure_eq_restrict]

private lemma aeEq_unit_of_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g) : f =ᵐ[unitIntervalMeasure] g := by
  rwa [unitIntervalMeasure_def]

private lemma aeEq_Ioo_of_unit {f g : ℝ → ℝ} (h : f =ᵐ[unitIntervalMeasure] g) :
    f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g := by
  rwa [← unitIntervalMeasure_def]

private lemma ae_Ioo_of_ae_unit {p : ℝ → Prop} (h : ∀ᵐ x ∂unitIntervalMeasure, p x) :
    ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), p x := by
  rwa [← unitIntervalMeasure_def]

private lemma ae_mem_Ioo_unit : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [unitIntervalMeasure_def]; exact ae_restrict_mem measurableSet_Ioo

private lemma lp_L2_eq_of_ae_eq {u v : Lp ℝ 2 unitIntervalMeasure}
    (h : (u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] (v : ℝ → ℝ)) : u = v := by
  apply ext_inner_right ℝ; intro w; rw [L2.inner_def, L2.inner_def]
  exact integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])

private noncomputable def continuousToL2 {f : ℝ → ℝ} (hf : Continuous f) :
    Lp ℝ 2 unitIntervalMeasure :=
  have hex : ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  (MemLp.of_bound hf.aestronglyMeasurable (Classical.choose hex) (by
    rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun x hx ↦
      Classical.choose_spec hex x (Set.Ioo_subset_Icc_self hx))).toLp f

private lemma continuousToL2_coeFn {f : ℝ → ℝ} (hf : Continuous f) :
    (continuousToL2 hf : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f := by
  dsimp only [continuousToL2]; exact MemLp.coeFn_toLp _

private lemma l2_inner_eq_intervalIntegral (u v : Lp ℝ 2 unitIntervalMeasure) :
    ⟪u, v⟫_ℝ = ∫ x in (0 : ℝ)..1, (u : ℝ → ℝ) x * (v : ℝ → ℝ) x := by
  let uf : ℝ → ℝ := fun x ↦ (u : ℝ → ℝ) x
  let vf : ℝ → ℝ := fun x ↦ (v : ℝ → ℝ) x
  change (∫ x, ⟪uf x, vf x⟫_ℝ ∂unitIntervalMeasure) = ∫ x in (0 : ℝ)..1, uf x * vf x
  rw [unitIntervalMeasure_def, setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_congr_ae
    (Filter.Eventually.of_forall fun x _ ↦ by simp [mul_comm])

private lemma intervalIntegral_congr_ae_unit {f g : ℝ → ℝ}
    (h : f =ᵐ[unitIntervalMeasure] g) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (ae_Ioo_of_ae_unit h), volume.ae_ne 1]
    with x hx hne hmem
  rw [Set.uIoc_of_le hab] at hmem
  exact hx ⟨ha.trans_lt hmem.1, lt_of_le_of_ne (hmem.2.trans hb) hne⟩

private lemma intervalIntegral_mul_congr_unit01 {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[unitIntervalMeasure] f₂) (hg : g₁ =ᵐ[unitIntervalMeasure] g₂) :
    (∫ x in (0 : ℝ)..1, f₁ x * g₁ x) = ∫ x in (0 : ℝ)..1, f₂ x * g₂ x :=
  intervalIntegral_congr_ae_unit (hf.mul hg) 0 1 le_rfl zero_le_one le_rfl

private lemma integral_abs_le_norm_L2 (f : Lp ℝ 2 unitIntervalMeasure) :
    ∫ x in (0 : ℝ)..1, |(f : ℝ → ℝ) x| ≤ ‖f‖ := by
  let oneLp : Lp ℝ 2 unitIntervalMeasure :=
    continuousToL2 (f := fun _ ↦ (1 : ℝ)) continuous_const
  let absLp : Lp ℝ 2 unitIntervalMeasure :=
    (Lp.memLp f).norm.toLp (fun x ↦ |(f : ℝ → ℝ) x|)
  have hae1 : (oneLp : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun _ ↦ 1 :=
    continuousToL2_coeFn (f := fun _ ↦ (1 : ℝ)) continuous_const
  have hae2 : (absLp : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun x ↦ |(f : ℝ → ℝ) x| :=
    (Lp.memLp f).norm.coeFn_toLp
  have hone_norm : ‖oneLp‖ = 1 := by
    have hsq : ‖oneLp‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, l2_inner_eq_intervalIntegral,
        intervalIntegral_mul_congr_unit01 hae1 hae1]
      simp
    nlinarith [norm_nonneg oneLp]
  have habs_norm : ‖absLp‖ = ‖f‖ := by
    have hsq : ‖absLp‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        l2_inner_eq_intervalIntegral, l2_inner_eq_intervalIntegral,
        intervalIntegral_mul_congr_unit01 hae2 hae2]
      exact intervalIntegral.integral_congr_ae
        (Filter.Eventually.of_forall fun x _ ↦ by simp [abs_mul_abs_self])
    nlinarith [norm_nonneg absLp, norm_nonneg f]
  have hint_eq : (∫ x in (0 : ℝ)..1, |(f : ℝ → ℝ) x|) = ⟪oneLp, absLp⟫_ℝ := by
    rw [l2_inner_eq_intervalIntegral, intervalIntegral_mul_congr_unit01 hae1 hae2]
    simp
  calc (∫ x in (0 : ℝ)..1, |(f : ℝ → ℝ) x|) = ⟪oneLp, absLp⟫_ℝ := hint_eq
    _ ≤ |⟪oneLp, absLp⟫_ℝ| := le_abs_self _
    _ ≤ ‖oneLp‖ * ‖absLp‖ := abs_real_inner_le_norm _ _
    _ = ‖f‖ := by rw [hone_norm, habs_norm, one_mul]

private lemma integrableOn_Ioo_of_L2 (w : Lp ℝ 2 unitIntervalMeasure) :
    IntegrableOn (w : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume := by
  let wf : ℝ → ℝ := fun x ↦ (w : ℝ → ℝ) x
  change IntegrableOn wf (Set.Ioo (0 : ℝ) 1) volume
  rw [IntegrableOn, ← unitIntervalMeasure_def]
  exact (MeasureTheory.Lp.memLp w).integrable (by norm_num)

private lemma locallyIntegrableOn_of_L2 (w : Lp ℝ 2 unitIntervalMeasure) :
    LocallyIntegrableOn (w : ℝ → ℝ) unitOpenInterval volume := by
  let wf : ℝ → ℝ := fun x ↦ (w : ℝ → ℝ) x
  change LocallyIntegrableOn wf (unitOpenInterval : Set ℝ) volume
  rw [unitOpenInterval_coe]
  exact (integrableOn_Ioo_of_L2 w).locallyIntegrableOn

private lemma continuous_testIntegral_L2 (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_sub : tsupport g ⊆ (unitOpenInterval : Set ℝ)) :
    Continuous (fun u : Lp ℝ 2 unitIntervalMeasure ↦ ∫ x, g x * (u : ℝ → ℝ) x) := by
  obtain ⟨M, hM⟩ := hg_cont.norm.bddAbove_range_of_hasCompactSupport hg_supp.norm
  have h_eq : ∀ u : Lp ℝ 2 unitIntervalMeasure,
      (∫ x, g x * (u : ℝ → ℝ) x) = ∫ x, g x * (u : ℝ → ℝ) x ∂unitIntervalMeasure := by
    intro u
    let uf : ℝ → ℝ := fun x ↦ (u : ℝ → ℝ) x
    change (∫ x, g x * uf x) = ∫ x, g x * uf x ∂unitIntervalMeasure
    rw [unitIntervalMeasure_def]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hgx : g x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (by rw [← unitOpenInterval_coe]; exact hg_sub h)
    simp [hgx]
  simp_rw [h_eq]
  have hg_mem : MemLp g 2 unitIntervalMeasure := by
    refine MemLp.of_bound hg_cont.aestronglyMeasurable (max M 0) ?_
    filter_upwards with x
    exact (hM ⟨x, rfl⟩).trans (le_max_left M 0)
  have h_inner : ∀ u : Lp ℝ 2 unitIntervalMeasure,
      (∫ x, g x * (u : ℝ → ℝ) x ∂unitIntervalMeasure) = ⟪hg_mem.toLp g, u⟫_ℝ := by
    intro u; rw [L2.inner_def]
    exact integral_congr_ae (by filter_upwards [hg_mem.coeFn_toLp] with x hx; simp [hx, mul_comm])
  simp_rw [h_inner]
  exact continuous_const.inner continuous_id

private lemma integral_abs_subinterval_le {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, |f x|) ≤ ∫ x in (0 : ℝ)..1, |f x| := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_mono_set hf.1.norm (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc ha hb))

private lemma landau_kolmogorov_deriv_bound {u v w : Lp ℝ 2 unitIntervalMeasure}
    (huv : TauCeti.HasWeakLineDerivOn volume unitOpenInterval (u : ℝ → ℝ) (v : ℝ → ℝ) 1)
    (hvw : TauCeti.HasWeakLineDerivOn volume unitOpenInterval (v : ℝ → ℝ) (w : ℝ → ℝ) 1) :
    ∃ uc vc : ℝ → ℝ,
      ContinuousOn uc (Set.Icc 0 1) ∧ (u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] uc ∧
      ContinuousOn vc (Set.Icc 0 1) ∧ (v : ℝ → ℝ) =ᵐ[unitIntervalMeasure] vc ∧
      (∀ t₀ ∈ Set.Icc (0 : ℝ) 1, |vc t₀| ≤ 9 * ‖u‖ + ‖w‖) ∧
      (∀ t₀ ∈ Set.Icc (0 : ℝ) 1, |uc t₀| ≤ 10 * ‖u‖ + ‖w‖) ∧
      ‖v‖ ≤ 9 * ‖u‖ + ‖w‖ := by
  rw [unitOpenInterval_eq_Ioo] at huv hvw
  have hv_int := integrableOn_Ioo_of_L2 v
  have hw_int := integrableOn_Ioo_of_L2 w
  obtain ⟨uc, huc_cont, huc_ae⟩ := huv.exists_continuousOn_ae_eq hv_int
  obtain ⟨vc, hvc_cont, hvc_ae⟩ := hvw.exists_continuousOn_ae_eq hw_int
  have huc_ae' : (u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] uc := aeEq_unit_of_Ioo huc_ae
  have hvc_ae' : (v : ℝ → ℝ) =ᵐ[unitIntervalMeasure] vc := aeEq_unit_of_Ioo hvc_ae
  have huc_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable uc volume a b :=
    fun a b ha hab hb ↦ (huc_cont.mono (by
      rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
  have hvc_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable vc volume a b :=
    fun a b ha hab hb ↦ (hvc_cont.mono (by
      rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
  have hw_int01 : IntervalIntegrable (w : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hw_int
  have hvc_osc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |vc t - vc s| ≤ ‖w‖ := by
    intro s hs t ht
    rw [← hvw.integral_eq_sub hw_int hvc_cont hvc_ae hs ht]
    have h_ab : |∫ r in s..t, (w : ℝ → ℝ) r| ≤
        ∫ r in (min s t)..(max s t), |(w : ℝ → ℝ) r| := by
      rcases le_total s t with hst | hts
      · rw [min_eq_left hst, max_eq_right hst]
        exact intervalIntegral.abs_integral_le_integral_abs hst
      · rw [min_eq_right hts, max_eq_left hts, intervalIntegral.integral_symm, abs_neg]
        exact intervalIntegral.abs_integral_le_integral_abs hts
    exact (h_ab.trans (integral_abs_subinterval_le hw_int01 (min s t) (max s t)
      (le_min hs.1 ht.1) min_le_max (max_le hs.2 ht.2))).trans (integral_abs_le_norm_L2 w)
  have hu_diff : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      uc b - uc a = ∫ t in a..b, vc t := fun a b ha hab hb ↦ by
    rw [← huv.integral_eq_sub hv_int huc_cont huc_ae ⟨ha, hab.trans hb⟩
      ⟨ha.trans hab, hb⟩, intervalIntegral_congr_ae_unit hvc_ae' a b ha hab hb]
  let I1 : ℝ := ∫ x in (0 : ℝ)..(1 / 3 : ℝ), uc x
  let I2 : ℝ := ∫ x in (2 / 3 : ℝ)..1, uc x
  have hI_uc : (∫ x in (0 : ℝ)..1, |uc x|) ≤ ‖u‖ := by
    have h_abs : (fun x ↦ |uc x|) =ᵐ[unitIntervalMeasure] fun x ↦ |(u : ℝ → ℝ) x| :=
      huc_ae'.symm.mono fun x hx ↦ congrArg abs hx
    rw [intervalIntegral_congr_ae_unit h_abs 0 1 le_rfl zero_le_one le_rfl]
    exact integral_abs_le_norm_L2 u
  have hI1_abs : |I1| ≤ ‖u‖ :=
    (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
      ((integral_abs_subinterval_le (huc_int 0 1 le_rfl zero_le_one le_rfl)
        0 (1 / 3) le_rfl (by norm_num) (by norm_num)).trans hI_uc)
  have hI2_abs : |I2| ≤ ‖u‖ :=
    (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
      ((integral_abs_subinterval_le (huc_int 0 1 le_rfl zero_le_one le_rfl)
        (2 / 3) 1 (by norm_num) (by norm_num) le_rfl).trans hI_uc)
  have hvc_bd : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, |vc t₀| ≤ 9 * ‖u‖ + ‖w‖ := by
    intro t₀ ht₀
    have hinner_bd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3),
        |(uc (x + 2 / 3) - uc x) - (2 / 3 : ℝ) * vc t₀| ≤ (2 / 3 : ℝ) * ‖w‖ := by
      intro x hx
      rw [hu_diff x (x + 2 / 3) hx.1 (by linarith) (by linarith [hx.2])]
      have h_sub : (2 / 3 : ℝ) * vc t₀ = ∫ _ in x..(x + 2 / 3), vc t₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [h_sub, ← intervalIntegral.integral_sub
        (hvc_int x (x + 2 / 3) hx.1 (by linarith) (by linarith [hx.2])) intervalIntegrable_const]
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
      calc (∫ t in x..(x + 2 / 3), |vc t - vc t₀|)
          ≤ ∫ _ in x..(x + 2 / 3), ‖w‖ :=
            intervalIntegral.integral_mono_on (by linarith)
              ((hvc_int x (x + 2 / 3) hx.1 (by linarith) (by linarith [hx.2])).sub
                intervalIntegrable_const).abs
              intervalIntegrable_const fun t ht ↦ hvc_osc t₀ ht₀ t
                ⟨hx.1.trans ht.1, ht.2.trans (by linarith [hx.2])⟩
        _ = (2 / 3 : ℝ) * ‖w‖ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hc_shift : ContinuousOn (fun x : ℝ ↦ uc (x + 2 / 3)) (Set.uIcc 0 (1 / 3)) := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact huc_cont.comp (continuous_id.add continuous_const).continuousOn
        fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have houter_int1 : IntervalIntegrable (fun x : ℝ ↦ uc (x + 2 / 3) - uc x) volume 0 (1 / 3) :=
      hc_shift.intervalIntegrable.sub (huc_int 0 (1 / 3) le_rfl (by norm_num) (by norm_num))
    have houter_eq : (∫ x in (0 : ℝ)..(1 / 3 : ℝ), (uc (x + 2 / 3) - uc x)) = I2 - I1 := by
      rw [intervalIntegral.integral_sub hc_shift.intervalIntegrable
        (huc_int 0 (1 / 3) le_rfl (by norm_num) (by norm_num)),
        intervalIntegral.integral_comp_add_right uc (2 / 3)]
      norm_num [I1, I2]
    have h_comb : |(I2 - I1) - (2 / 9 : ℝ) * vc t₀| ≤ (2 / 9 : ℝ) * ‖w‖ := by
      have h_sub : (2 / 9 : ℝ) * vc t₀ = ∫ _ in (0 : ℝ)..(1 / 3 : ℝ), ((2 / 3 : ℝ) * vc t₀) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← houter_eq, h_sub,
        ← intervalIntegral.integral_sub houter_int1 intervalIntegrable_const]
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      calc (∫ x in (0 : ℝ)..(1 / 3 : ℝ), |(uc (x + 2 / 3) - uc x) - (2 / 3 : ℝ) * vc t₀|)
          ≤ ∫ _ in (0 : ℝ)..(1 / 3 : ℝ), ((2 / 3 : ℝ) * ‖w‖) :=
            intervalIntegral.integral_mono_on (by norm_num)
              (houter_int1.sub intervalIntegrable_const).abs intervalIntegrable_const hinner_bd
        _ = (2 / 9 : ℝ) * ‖w‖ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have h_tri1 : (2 / 9 : ℝ) * |vc t₀| ≤ |I2 - I1| + (2 / 9 : ℝ) * ‖w‖ := by
      have h1 : (2 / 9 : ℝ) * |vc t₀| = |(2 / 9 : ℝ) * vc t₀| := by
        rw [abs_mul, abs_of_nonneg (a := (2 / 9 : ℝ)) (by norm_num)]
      have h2 := abs_sub_abs_le_abs_sub ((2 / 9 : ℝ) * vc t₀) (I2 - I1)
      have h_comm : |(2 / 9 : ℝ) * vc t₀ - (I2 - I1)| = |(I2 - I1) - (2 / 9 : ℝ) * vc t₀| :=
        abs_sub_comm _ _
      linarith
    have h_tri2 : |I2 - I1| ≤ 2 * ‖u‖ := (abs_sub _ _).trans (by linarith)
    linarith
  have huc_bd : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, |uc t₀| ≤ 10 * ‖u‖ + ‖w‖ := by
    intro t₀ ht₀
    have hu_osc : |uc t₀ - ∫ s in (0 : ℝ)..1, uc s| ≤ 9 * ‖u‖ + ‖w‖ := by
      have h1 : uc t₀ = ∫ _ in (0 : ℝ)..1, uc t₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      conv_lhs => rw [h1, ← intervalIntegral.integral_sub intervalIntegrable_const
        (huc_int 0 1 le_rfl zero_le_one le_rfl)]
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      calc (∫ s in (0 : ℝ)..1, |uc t₀ - uc s|)
          ≤ ∫ _ in (0 : ℝ)..1, (9 * ‖u‖ + ‖w‖) :=
            intervalIntegral.integral_mono_on zero_le_one
              (intervalIntegrable_const.sub (huc_int 0 1 le_rfl zero_le_one le_rfl)).abs
              intervalIntegrable_const fun s hs ↦ by
                have h_ab : |uc t₀ - uc s| ≤ ∫ r in (min s t₀)..(max s t₀), |vc r| := by
                  rcases le_total s t₀ with hst | hts
                  · rw [min_eq_left hst, max_eq_right hst, hu_diff s t₀ hs.1 hst ht₀.2]
                    exact intervalIntegral.abs_integral_le_integral_abs hst
                  · rw [min_eq_right hts, max_eq_left hts, ← abs_neg, neg_sub,
                      hu_diff t₀ s ht₀.1 hts hs.2]
                    exact intervalIntegral.abs_integral_le_integral_abs hts
                refine h_ab.trans ?_
                calc (∫ r in (min s t₀)..(max s t₀), |vc r|)
                    ≤ ∫ _ in (min s t₀)..(max s t₀), (9 * ‖u‖ + ‖w‖) :=
                      intervalIntegral.integral_mono_on min_le_max
                        (hvc_int (min s t₀) (max s t₀) (le_min hs.1 ht₀.1) min_le_max
                          (max_le hs.2 ht₀.2)).abs intervalIntegrable_const
                        fun r hr ↦ hvc_bd r ⟨(le_min hs.1 ht₀.1).trans hr.1,
                          hr.2.trans (max_le hs.2 ht₀.2)⟩
                  _ = (max s t₀ - min s t₀) * (9 * ‖u‖ + ‖w‖) := by
                      rw [intervalIntegral.integral_const, smul_eq_mul]
                  _ ≤ 9 * ‖u‖ + ‖w‖ := mul_le_of_le_one_left
                      (by linarith [norm_nonneg u, norm_nonneg w])
                      (by linarith [le_min hs.1 ht₀.1, max_le hs.2 ht₀.2])
        _ = 9 * ‖u‖ + ‖w‖ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have h_int_u : |∫ s in (0 : ℝ)..1, uc s| ≤ ‖u‖ :=
      (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans hI_uc
    calc |uc t₀| = |(uc t₀ - ∫ s in (0 : ℝ)..1, uc s) + ∫ s in (0 : ℝ)..1, uc s| := by ring_nf
      _ ≤ |uc t₀ - ∫ s in (0 : ℝ)..1, uc s| + |∫ s in (0 : ℝ)..1, uc s| := abs_add_le _ _
      _ ≤ (9 * ‖u‖ + ‖w‖) + ‖u‖ := add_le_add hu_osc h_int_u
      _ = 10 * ‖u‖ + ‖w‖ := by ring
  have hv_norm : ‖v‖ ≤ 9 * ‖u‖ + ‖w‖ := by
    have h_nonneg : 0 ≤ 9 * ‖u‖ + ‖w‖ := by linarith [norm_nonneg u, norm_nonneg w]
    have hsq : ‖v‖ ^ 2 ≤ (9 * ‖u‖ + ‖w‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, l2_inner_eq_intervalIntegral,
        intervalIntegral_mul_congr_unit01 hvc_ae' hvc_ae']
      calc (∫ x in (0 : ℝ)..1, vc x * vc x)
          ≤ ∫ _ in (0 : ℝ)..1, (9 * ‖u‖ + ‖w‖) ^ 2 :=
            intervalIntegral.integral_mono_on zero_le_one
              ((hvc_int 0 1 le_rfl zero_le_one le_rfl).mul_continuousOn
                (hvc_cont.mono (by rw [Set.uIcc_of_le zero_le_one])))
              intervalIntegrable_const fun x hx ↦ by
                rw [← sq]
                exact sq_le_sq' (by linarith [abs_le.mp (hvc_bd x hx)])
                  (by linarith [abs_le.mp (hvc_bd x hx)])
        _ = (9 * ‖u‖ + ‖w‖) ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    nlinarith [norm_nonneg v]
  exact ⟨uc, vc, huc_cont, huc_ae', hvc_cont, hvc_ae', hvc_bd, huc_bd, hv_norm⟩

/-! ### Weak-Derivative Sobolev Hilbert Space `H²(0, 1)` -/

/-- Closed submodule of `L₂(0, 1) ×₂ L₂(0, 1)` consisting of pairs `(u, u'')` with a weak first
derivative `u' ∈ L₂(0, 1)` satisfying `(u')' = u''` weakly on `(0, 1)`. -/
noncomputable def sobolevH2Submodule :
    Submodule ℝ (WithLp 2 (Lp ℝ 2 unitIntervalMeasure × Lp ℝ 2 unitIntervalMeasure)) where
  carrier := {p | ∃ v : Lp ℝ 2 unitIntervalMeasure,
    TauCeti.HasWeakLineDerivOn volume unitOpenInterval (p.fst : ℝ → ℝ) (v : ℝ → ℝ) 1 ∧
    TauCeti.HasWeakLineDerivOn volume unitOpenInterval (v : ℝ → ℝ) (p.snd : ℝ → ℝ) 1}
  zero_mem' := ⟨0,
    (TauCeti.hasWeakLineDerivOn_zero.congr_ae
      (aeEq_open_of_unit (Lp.coeFn_zero ℝ 2 unitIntervalMeasure)).symm).congr_ae_deriv
      (aeEq_open_of_unit (Lp.coeFn_zero ℝ 2 unitIntervalMeasure)).symm,
    (TauCeti.hasWeakLineDerivOn_zero.congr_ae
      (aeEq_open_of_unit (Lp.coeFn_zero ℝ 2 unitIntervalMeasure)).symm).congr_ae_deriv
      (aeEq_open_of_unit (Lp.coeFn_zero ℝ 2 unitIntervalMeasure)).symm⟩
  add_mem' {p q} := fun ⟨vp, hp1, hp2⟩ ⟨vq, hq1, hq2⟩ ↦ ⟨vp + vq,
    ((hp1.add hq1).congr_ae
      (aeEq_open_of_unit (Lp.coeFn_add p.fst q.fst)).symm).congr_ae_deriv
      (aeEq_open_of_unit (Lp.coeFn_add vp vq)).symm,
    ((hp2.add hq2).congr_ae
      (aeEq_open_of_unit (Lp.coeFn_add vp vq)).symm).congr_ae_deriv
      (aeEq_open_of_unit (Lp.coeFn_add p.snd q.snd)).symm⟩
  smul_mem' c p := fun ⟨vp, hp1, hp2⟩ ↦ ⟨c • vp,
    ((hp1.const_smul c).congr_ae
      (aeEq_open_of_unit (Lp.coeFn_smul c p.fst)).symm).congr_ae_deriv
      (aeEq_open_of_unit (Lp.coeFn_smul c vp)).symm,
    ((hp2.const_smul c).congr_ae
      (aeEq_open_of_unit (Lp.coeFn_smul c vp)).symm).congr_ae_deriv
      (aeEq_open_of_unit (Lp.coeFn_smul c p.snd)).symm⟩

/-- The Hilbert space `H²(0, 1)` equipped with `⟪u, v⟫_{L₂(0, 1)} + ⟪u'', v''⟫_{L₂(0, 1)}`. -/
abbrev SobolevH2Unit := ↥sobolevH2Submodule

theorem mem_sobolevH2Submodule_iff
    (p : WithLp 2 (Lp ℝ 2 unitIntervalMeasure × Lp ℝ 2 unitIntervalMeasure)) :
    p ∈ sobolevH2Submodule ↔ ∃ v : Lp ℝ 2 unitIntervalMeasure,
      TauCeti.HasWeakLineDerivOn volume unitOpenInterval (p.fst : ℝ → ℝ) (v : ℝ → ℝ) 1 ∧
      TauCeti.HasWeakLineDerivOn volume unitOpenInterval (v : ℝ → ℝ) (p.snd : ℝ → ℝ) 1 := by
  rfl

private lemma hasWeakLineDerivOn_limit_L2 {u_seq v_seq : ℕ → Lp ℝ 2 unitIntervalMeasure}
    {u v : Lp ℝ 2 unitIntervalMeasure}
    (hu : Tendsto u_seq atTop (𝓝 u)) (hv : Tendsto v_seq atTop (𝓝 v))
    (hw : ∀ n, TauCeti.HasWeakLineDerivOn volume unitOpenInterval
      (u_seq n : ℝ → ℝ) (v_seq n : ℝ → ℝ) 1) :
    TauCeti.HasWeakLineDerivOn volume unitOpenInterval (u : ℝ → ℝ) (v : ℝ → ℝ) 1 := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, locallyIntegrableOn_of_L2 u, locallyIntegrableOn_of_L2 v, fun φ ↦ ?_⟩
  have hφ_sub : tsupport (φ : ℝ → ℝ) ⊆ (unitOpenInterval : Set ℝ) := φ.tsupport_subset
  have hd : (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1) = deriv (φ : ℝ → ℝ) :=
    funext fun _ ↦ TauCeti.lineDeriv_one
  have hφ'_cont : Continuous (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1) := by
    rw [hd]; exact (φ.contDiff.of_le (by simp)).continuous_deriv le_rfl
  have hφ'_supp : HasCompactSupport (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1) := by
    rw [hd]; exact φ.hasCompactSupport.deriv
  have hφ'_sub : tsupport (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1) ⊆ (unitOpenInterval : Set ℝ) := by
    rw [hd]; exact fun _ hx ↦ hφ_sub (tsupport_deriv_subset hx)
  have hc1 := continuous_testIntegral_L2 _ hφ'_cont hφ'_supp hφ'_sub
  have hc2 := continuous_testIntegral_L2 _ φ.continuous φ.hasCompactSupport hφ_sub
  have h_lhs := (hc1.tendsto u).comp hu
  have h_rhs := ((hc2.tendsto v).comp hv).neg
  have h_eq_n : ∀ n,
      (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * (u_seq n : ℝ → ℝ) x) =
        -∫ x, (φ : ℝ → ℝ) x * (v_seq n : ℝ → ℝ) x := fun n ↦ by
    simpa only [smul_eq_mul] using (hw n).integral_lineDeriv_smul_eq_neg_integral_smul φ
  simpa only [smul_eq_mul] using tendsto_nhds_unique h_lhs
    (by simpa only [Function.comp_def, h_eq_n] using h_rhs)

theorem isClosed_sobolevH2Submodule :
    IsClosed (sobolevH2Submodule :
      Set (WithLp 2 (Lp ℝ 2 unitIntervalMeasure × Lp ℝ 2 unitIntervalMeasure))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq p hseq hp_lim
  choose v hv1 hv2 using fun n ↦ (mem_sobolevH2Submodule_iff (seq n)).mp (hseq n)
  have h_fst_lim : Tendsto (fun n ↦ (seq n).fst) atTop (𝓝 p.fst) :=
    ((WithLp.continuous_fst 2 _ _).tendsto p).comp hp_lim
  have h_snd_lim : Tendsto (fun n ↦ (seq n).snd) atTop (𝓝 p.snd) :=
    ((WithLp.continuous_snd 2 _ _).tendsto p).comp hp_lim
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.mp h_fst_lim.cauchySeq (ε / 18) (by positivity)
    obtain ⟨N2, hN2⟩ := Metric.cauchySeq_iff.mp h_snd_lim.cauchySeq (ε / 2) (by positivity)
    refine ⟨max N1 N2, fun m hm n hn ↦ ?_⟩
    have hdiff1 : TauCeti.HasWeakLineDerivOn volume unitOpenInterval
        ((seq m - seq n).fst : ℝ → ℝ) ((v m - v n : Lp ℝ 2 unitIntervalMeasure) : ℝ → ℝ) 1 :=
      (((hv1 m).sub (hv1 n)).congr_ae
        (aeEq_open_of_unit (Lp.coeFn_sub (seq m).fst (seq n).fst)).symm).congr_ae_deriv
        (aeEq_open_of_unit (Lp.coeFn_sub (v m) (v n))).symm
    have hdiff2 : TauCeti.HasWeakLineDerivOn volume unitOpenInterval
        ((v m - v n : Lp ℝ 2 unitIntervalMeasure) : ℝ → ℝ) ((seq m - seq n).snd : ℝ → ℝ) 1 :=
      (((hv2 m).sub (hv2 n)).congr_ae
        (aeEq_open_of_unit (Lp.coeFn_sub (v m) (v n))).symm).congr_ae_deriv
        (aeEq_open_of_unit (Lp.coeFn_sub (seq m).snd (seq n).snd)).symm
    obtain ⟨_, _, _, _, _, _, _, _, hlk⟩ := landau_kolmogorov_deriv_bound hdiff1 hdiff2
    simp only [dist_eq_norm] at hN1 hN2 ⊢
    have h1 := hN1 m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have h2 := hN2 m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    calc ‖v m - v n‖ ≤ 9 * ‖(seq m - seq n).fst‖ + ‖(seq m - seq n).snd‖ := hlk
      _ = 9 * ‖(seq m).fst - (seq n).fst‖ + ‖(seq m).snd - (seq n).snd‖ := rfl
      _ < 9 * (ε / 18) + ε / 2 := by linarith
      _ = ε := by ring
  obtain ⟨v_lim, hv_lim⟩ := CompleteSpace.complete hv_cauchy
  change p ∈ sobolevH2Submodule
  rw [mem_sobolevH2Submodule_iff]
  exact ⟨v_lim, hasWeakLineDerivOn_limit_L2 h_fst_lim hv_lim hv1,
    hasWeakLineDerivOn_limit_L2 hv_lim h_snd_lim hv2⟩

local instance instCompleteSpaceSobolevH2Unit : CompleteSpace SobolevH2Unit :=
  completeSpace_coe_iff_isComplete.mpr isClosed_sobolevH2Submodule.isComplete

/-- Continuous linear inclusion `Id : H²(0, 1) → L₂(0, 1)`. -/
noncomputable def sobolevH2ToL2 : SobolevH2Unit →L[ℝ] Lp ℝ 2 unitIntervalMeasure :=
  (WithLp.fstL 2 ℝ (Lp ℝ 2 unitIntervalMeasure) (Lp ℝ 2 unitIntervalMeasure)).comp
    sobolevH2Submodule.subtypeL

@[simp]
theorem sobolevH2ToL2_apply (u : SobolevH2Unit) : sobolevH2ToL2 u = u.1.fst := by rfl

/-- Continuous linear second-order weak derivative `u ↦ u'' : H²(0, 1) → L₂(0, 1)`. -/
noncomputable def sobolevH2Deriv2L2 : SobolevH2Unit →L[ℝ] Lp ℝ 2 unitIntervalMeasure :=
  (WithLp.sndL 2 ℝ (Lp ℝ 2 unitIntervalMeasure) (Lp ℝ 2 unitIntervalMeasure)).comp
    sobolevH2Submodule.subtypeL

@[simp]
theorem sobolevH2Deriv2L2_apply (u : SobolevH2Unit) : sobolevH2Deriv2L2 u = u.1.snd := by rfl

theorem sobolevH2Unit_inner_eq (u v : SobolevH2Unit) :
    ⟪u, v⟫_ℝ = ⟪sobolevH2ToL2 u, sobolevH2ToL2 v⟫_ℝ +
      ⟪sobolevH2Deriv2L2 u, sobolevH2Deriv2L2 v⟫_ℝ := by
  change ⟪u.1, v.1⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  rfl

/-- Uniqueness of first and second weak derivatives gives injectivity of `Id : H²(0, 1) → L₂`. -/
theorem sobolevH2ToL2_injective : Function.Injective sobolevH2ToL2 := by
  intro u v huv
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  obtain ⟨wu, hu1, hu2⟩ := (mem_sobolevH2Submodule_iff u.1).mp u.2
  obtain ⟨wv, hv1, hv2⟩ := (mem_sobolevH2Submodule_iff v.1).mp v.2
  have hfst : u.1.fst = v.1.fst := huv
  rw [hfst] at hu1
  have hwu : wu = wv := lp_L2_eq_of_ae_eq (aeEq_unit_of_open (hu1.ae_eq hv1))
  rw [hwu] at hu2
  have hsnd : u.1.snd = v.1.snd := lp_L2_eq_of_ae_eq (aeEq_unit_of_open (hu2.ae_eq hv2))
  exact Prod.ext hfst hsnd

private lemma exists_sobolevH2Deriv1L2_map :
    ∃ L : SobolevH2Unit →L[ℝ] Lp ℝ 2 unitIntervalMeasure,
      ‖L‖ ≤ 10 ∧
      ∀ u : SobolevH2Unit,
        TauCeti.HasWeakLineDerivOn volume unitOpenInterval
          (sobolevH2ToL2 u : ℝ → ℝ) (L u : ℝ → ℝ) 1 ∧
        TauCeti.HasWeakLineDerivOn volume unitOpenInterval
          (L u : ℝ → ℝ) (sobolevH2Deriv2L2 u : ℝ → ℝ) 1 := by
  choose v hv1 hv2 using fun u : SobolevH2Unit ↦ (mem_sobolevH2Submodule_iff u.1).mp u.2
  let L : SobolevH2Unit →L[ℝ] Lp ℝ 2 unitIntervalMeasure :=
    LinearMap.mkContinuous
      { toFun := v
        map_add' := fun u₁ u₂ ↦ by
          have hadd : TauCeti.HasWeakLineDerivOn volume unitOpenInterval ((u₁ + u₂).1.fst : ℝ → ℝ)
              ((v u₁ + v u₂ : Lp ℝ 2 unitIntervalMeasure) : ℝ → ℝ) 1 :=
            (((hv1 u₁).add (hv1 u₂)).congr_ae
              (aeEq_open_of_unit (Lp.coeFn_add u₁.1.fst u₂.1.fst)).symm).congr_ae_deriv
              (aeEq_open_of_unit (Lp.coeFn_add (v u₁) (v u₂))).symm
          exact lp_L2_eq_of_ae_eq (aeEq_unit_of_open ((hv1 (u₁ + u₂)).ae_eq hadd))
        map_smul' := fun c u ↦ by
          have hsmul : TauCeti.HasWeakLineDerivOn volume unitOpenInterval ((c • u).1.fst : ℝ → ℝ)
              ((c • v u : Lp ℝ 2 unitIntervalMeasure) : ℝ → ℝ) 1 :=
            (((hv1 u).const_smul c).congr_ae
              (aeEq_open_of_unit (Lp.coeFn_smul c u.1.fst)).symm).congr_ae_deriv
              (aeEq_open_of_unit (Lp.coeFn_smul c (v u))).symm
          exact lp_L2_eq_of_ae_eq (aeEq_unit_of_open ((hv1 (c • u)).ae_eq hsmul)) }
      10
      (fun u ↦ by
        obtain ⟨_, _, _, _, _, _, _, _, hlk⟩ := landau_kolmogorov_deriv_bound (hv1 u) (hv2 u)
        have hfst : ‖u.1.fst‖ ≤ ‖u‖ := WithLp.norm_fst_le _ u.1
        have hsnd : ‖u.1.snd‖ ≤ ‖u‖ := WithLp.norm_snd_le _ u.1
        change ‖v u‖ ≤ 10 * ‖u‖
        linarith)
  refine ⟨L, LinearMap.mkContinuous_norm_le _ (by norm_num) _, fun u ↦ ⟨hv1 u, hv2 u⟩⟩

/-- Continuous linear first-order weak derivative `u ↦ u' : H²(0, 1) → L₂(0, 1)`. -/
noncomputable def sobolevH2Deriv1L2 : SobolevH2Unit →L[ℝ] Lp ℝ 2 unitIntervalMeasure :=
  Classical.choose exists_sobolevH2Deriv1L2_map

theorem sobolevH2Deriv1L2_spec (u : SobolevH2Unit) :
    TauCeti.HasWeakLineDerivOn volume unitOpenInterval
        (sobolevH2ToL2 u : ℝ → ℝ) (sobolevH2Deriv1L2 u : ℝ → ℝ) 1 ∧
      TauCeti.HasWeakLineDerivOn volume unitOpenInterval
        (sobolevH2Deriv1L2 u : ℝ → ℝ) (sobolevH2Deriv2L2 u : ℝ → ℝ) 1 :=
  (Classical.choose_spec exists_sobolevH2Deriv1L2_map).2 u

theorem norm_sobolevH2Deriv1L2_le (u : SobolevH2Unit) : ‖sobolevH2Deriv1L2 u‖ ≤ 10 * ‖u‖ :=
  (sobolevH2Deriv1L2.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (Classical.choose_spec exists_sobolevH2Deriv1L2_map).1
      (norm_nonneg u))

private lemma lpUnit_bridge :
    ∃ e : Lp ℝ 2 (volume.restrict (unitOpenInterval : Set ℝ)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 unitIntervalMeasure,
      (∀ f, (e f : ℝ → ℝ) =ᵐ[unitIntervalMeasure] (f : ℝ → ℝ)) ∧
      (∀ g, (e.symm g : ℝ → ℝ) =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)] (g : ℝ → ℝ)) := by
  rw [← unitIntervalMeasure_eq_restrict]
  exact ⟨LinearIsometryEquiv.refl ℝ _,
    fun _ ↦ Filter.EventuallyEq.rfl, fun _ ↦ Filter.EventuallyEq.rfl⟩

private noncomputable def lpUnitEquiv :
    Lp ℝ 2 (volume.restrict (unitOpenInterval : Set ℝ)) ≃ₗᵢ[ℝ] Lp ℝ 2 unitIntervalMeasure :=
  Classical.choose lpUnit_bridge

private lemma lpUnitEquiv_coeFn (f : Lp ℝ 2 (volume.restrict (unitOpenInterval : Set ℝ))) :
    (lpUnitEquiv f : ℝ → ℝ) =ᵐ[unitIntervalMeasure] (f : ℝ → ℝ) :=
  (Classical.choose_spec lpUnit_bridge).1 f

private lemma lpUnitEquiv_symm_coeFn (g : Lp ℝ 2 unitIntervalMeasure) :
    (lpUnitEquiv.symm g : ℝ → ℝ) =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)] (g : ℝ → ℝ) :=
  (Classical.choose_spec lpUnit_bridge).2 g

private noncomputable def smulIdCLM : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight c
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun x ↦ by
        simp [ContinuousLinearMap.smulRight_apply, mul_add]
      map_smul' := fun r a ↦ ContinuousLinearMap.ext fun x ↦ by
        simp [ContinuousLinearMap.smulRight_apply]; ring }
    1
    (fun c ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun x ↦ by
        simp [ContinuousLinearMap.smulRight_apply, Real.norm_eq_abs, mul_comm])

private lemma smulIdCLM_apply (c x : ℝ) : smulIdCLM c x = x * c := rfl

private lemma sobolevH2ToW1p_proof (u : SobolevH2Unit) :
    TauCeti.HasWeakFDerivOn volume unitOpenInterval
      (lpUnitEquiv.symm (sobolevH2ToL2 u) : ℝ → ℝ)
      (fun x ↦ innerSL ℝ ((lpUnitEquiv.symm (sobolevH2Deriv1L2 u) : ℝ → ℝ) x)) :=
  TauCeti.hasWeakFDerivOn_iff.mpr fun y ↦ by
    have hw := (sobolevH2Deriv1L2_spec u).1.smul_direction y
    rw [smul_eq_mul, mul_one] at hw
    have h1_ae : (y • (sobolevH2Deriv1L2 u : ℝ → ℝ))
        =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)]
        (fun x ↦ innerSL ℝ ((lpUnitEquiv.symm (sobolevH2Deriv1L2 u) : ℝ → ℝ) x) y) := by
      filter_upwards [lpUnitEquiv_symm_coeFn (sobolevH2Deriv1L2 u)] with x hx
      simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply,
        conj_trivial]
      rw [hx, mul_comm]
    exact (hw.congr_ae (lpUnitEquiv_symm_coeFn _).symm).congr_ae_deriv h1_ae

private noncomputable def sobolevH2ToW1pFun (u : SobolevH2Unit) :
    TauCeti.Wkp volume unitOpenInterval 2 1 :=
  TauCeti.W1p.mk (lpUnitEquiv.symm (sobolevH2ToL2 u))
    (lpUnitEquiv.symm (sobolevH2Deriv1L2 u)) (sobolevH2ToW1p_proof u)

private lemma sobolevH2ToW1pFun_value (u : SobolevH2Unit) :
    TauCeti.W1p.value (sobolevH2ToW1pFun u) = lpUnitEquiv.symm (sobolevH2ToL2 u) := by
  dsimp only [sobolevH2ToW1pFun]
  exact TauCeti.W1p.value_mk _ _ _

private lemma sobolevH2ToW1pFun_gradient (u : SobolevH2Unit) :
    TauCeti.W1p.gradient (sobolevH2ToW1pFun u) = lpUnitEquiv.symm (sobolevH2Deriv1L2 u) := by
  dsimp only [sobolevH2ToW1pFun]
  exact TauCeti.W1p.gradient_mk _ _ _

private noncomputable def sobolevH2ToWkpFun (u : SobolevH2Unit) :
    TauCeti.Wkp volume unitOpenInterval 2 2 :=
  let u2 := lpUnitEquiv.symm (sobolevH2Deriv2L2 u)
  let D : Lp (ℝ →L[ℝ] ℝ) 2 (volume.restrict (unitOpenInterval : Set ℝ)) := smulIdCLM.compLp u2
  have h12 : TauCeti.HasWeakFDerivOn volume unitOpenInterval
      (TauCeti.Wkp.iteratedGradient 0 (sobolevH2ToW1pFun u) : ℝ → ℝ) (D : ℝ → ℝ →L[ℝ] ℝ) :=
    TauCeti.hasWeakFDerivOn_iff.mpr fun y ↦ by
      have hw := (sobolevH2Deriv1L2_spec u).2.smul_direction y
      rw [smul_eq_mul, mul_one] at hw
      have hw1_ae : (TauCeti.Wkp.iteratedGradient 0 (sobolevH2ToW1pFun u) : ℝ → ℝ)
          =ᵐ[volume.restrict (unitOpenInterval : Set ℝ)]
          (sobolevH2Deriv1L2 u : ℝ → ℝ) := by
        rw [TauCeti.Wkp.iteratedGradient_zero, sobolevH2ToW1pFun_gradient]
        exact lpUnitEquiv_symm_coeFn _
      have hD_ae : (y • (sobolevH2Deriv2L2 u : ℝ → ℝ)) =ᵐ[volume.restrict unitOpenInterval]
          (fun x ↦ (D : ℝ → ℝ →L[ℝ] ℝ) x y) := by
        filter_upwards [smulIdCLM.coeFn_compLp u2,
          lpUnitEquiv_symm_coeFn (sobolevH2Deriv2L2 u)] with x hcomp hx
        change y * (sobolevH2Deriv2L2 u : ℝ → ℝ) x = (D : ℝ → ℝ →L[ℝ] ℝ) x y
        rw [show (D : ℝ → ℝ →L[ℝ] ℝ) x = smulIdCLM ((u2 : ℝ → ℝ) x) from hcomp, smulIdCLM_apply,
          hx]
      exact (hw.congr_ae hw1_ae.symm).congr_ae_deriv hD_ae
  TauCeti.Wkp.mk 0 (sobolevH2ToW1pFun u) D h12

private lemma sobolevH2ToWkpFun_value (u : SobolevH2Unit) :
    TauCeti.Wkp.value 2 (sobolevH2ToWkpFun u) = lpUnitEquiv.symm (sobolevH2ToL2 u) := by
  dsimp only [sobolevH2ToWkpFun]
  rw [TauCeti.Wkp.value_mk, TauCeti.Wkp.value_one, sobolevH2ToW1pFun_value]

private lemma sobolevH2ToWkpFun_lowerOrder (u : SobolevH2Unit) :
    TauCeti.Wkp.lowerOrder 1 (sobolevH2ToWkpFun u) = sobolevH2ToW1pFun u := by
  dsimp only [sobolevH2ToWkpFun]
  exact TauCeti.Wkp.lowerOrder_mk 0 (sobolevH2ToW1pFun u) _ _

private lemma sobolevH2ToWkpFun_iteratedGradient (u : SobolevH2Unit) :
    TauCeti.Wkp.iteratedGradient 1 (sobolevH2ToWkpFun u) =
      smulIdCLM.compLp (lpUnitEquiv.symm (sobolevH2Deriv2L2 u)) := by
  dsimp only [sobolevH2ToWkpFun]
  exact TauCeti.Wkp.iteratedGradient_mk 0 (sobolevH2ToW1pFun u) _ _

private noncomputable def evalOneCLM : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ 1

private noncomputable def wkpToSobolevH2Fun
    (w : TauCeti.Wkp volume unitOpenInterval 2 2) : SobolevH2Unit :=
  let u0 := lpUnitEquiv (TauCeti.Wkp.value 2 w)
  let u1 := lpUnitEquiv (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w))
  let u2 := lpUnitEquiv (evalOneCLM.compLp (TauCeti.Wkp.iteratedGradient 1 w))
  ⟨WithLp.toLp 2 (u0, u2), (mem_sobolevH2Submodule_iff _).mpr ⟨u1, by
    have hw0 :=
      (TauCeti.Wkp.hasWeakFDerivOn_value (TauCeti.Wkp.lowerOrder 1 w)).hasWeakLineDerivOn 1
    rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_lowerOrder_one,
      TauCeti.Wkp.iteratedGradient_zero] at hw0
    have h0_ae := aeEq_open_of_unit (lpUnitEquiv_coeFn (TauCeti.Wkp.value 2 w))
    have h1_ae : (fun x ↦ innerSL ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) x) 1)
        =ᵐ[volume.restrict unitOpenInterval] (u1 : ℝ → ℝ) := by
      filter_upwards [aeEq_open_of_unit
        (lpUnitEquiv_coeFn (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w)))] with x hx
      simpa [innerSL_apply_apply] using hx.symm
    exact (hw0.congr_ae h0_ae.symm).congr_ae_deriv h1_ae, by
    have hw1 := TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder w
    have h1_ae := aeEq_open_of_unit
      (lpUnitEquiv_coeFn (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w)))
    have h2_ae : (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1)
        =ᵐ[volume.restrict unitOpenInterval] (u2 : ℝ → ℝ) := by
      filter_upwards [evalOneCLM.coeFn_compLp (TauCeti.Wkp.iteratedGradient 1 w),
        aeEq_open_of_unit
          (lpUnitEquiv_coeFn (evalOneCLM.compLp (TauCeti.Wkp.iteratedGradient 1 w)))]
        with x h1 h2
      change TauCeti.Wkp.iteratedGradient 1 w x 1 =
        (lpUnitEquiv (evalOneCLM.compLp (TauCeti.Wkp.iteratedGradient 1 w)) : ℝ → ℝ) x
      rw [h2, h1]; rfl
    exact (hw1.congr_ae h1_ae.symm).congr_ae_deriv h2_ae⟩⟩

private lemma sobolevH2ToL2_wkpToSobolevH2Fun
    (w : TauCeti.Wkp volume unitOpenInterval 2 2) :
    sobolevH2ToL2 (wkpToSobolevH2Fun w) = lpUnitEquiv (TauCeti.Wkp.value 2 w) := rfl

private lemma sobolevH2UnitEquivWkp_aux :
    ∃ e : SobolevH2Unit ≃L[ℝ] TauCeti.Wkp volume unitOpenInterval 2 2,
      ∀ u, (TauCeti.Wkp.value 2 (e u) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
        (sobolevH2ToL2 u : ℝ → ℝ) := by
  let fwdL : SobolevH2Unit →L[ℝ] TauCeti.Wkp volume unitOpenInterval 2 2 :=
    LinearMap.mkContinuous
      { toFun := sobolevH2ToWkpFun
        map_add' := fun u₁ u₂ ↦ by
          apply TauCeti.Wkp.ext 2
          rw [TauCeti.Wkp.value_add, sobolevH2ToWkpFun_value, sobolevH2ToWkpFun_value,
            sobolevH2ToWkpFun_value, map_add, map_add]
        map_smul' := fun c u ↦ by
          apply TauCeti.Wkp.ext 2
          rw [RingHom.id_apply, TauCeti.Wkp.value_smul, sobolevH2ToWkpFun_value,
            sobolevH2ToWkpFun_value, map_smul, map_smul] }
      12
      (fun u ↦ by
        change ‖sobolevH2ToWkpFun u‖ ≤ 12 * ‖u‖
        have h_le1 :=
          TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 (sobolevH2ToWkpFun u)
        have hw1_le : ‖TauCeti.Wkp.lowerOrder 1 (sobolevH2ToWkpFun u)‖ ≤ ‖u‖ + 10 * ‖u‖ := by
          rw [sobolevH2ToWkpFun_lowerOrder]
          have h1 := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (sobolevH2ToW1pFun u)
          rw [sobolevH2ToW1pFun_value, sobolevH2ToW1pFun_gradient, lpUnitEquiv.symm.norm_map,
            lpUnitEquiv.symm.norm_map] at h1
          have h0_le : ‖sobolevH2ToL2 u‖ ≤ ‖u‖ := WithLp.norm_fst_le _ u.1
          exact h1.trans (by linarith [norm_sobolevH2Deriv1L2_le u])
        have h2_le : ‖TauCeti.Wkp.iteratedGradient 1 (sobolevH2ToWkpFun u)‖ ≤ ‖u‖ := by
          rw [sobolevH2ToWkpFun_iteratedGradient]
          have h := smulIdCLM.norm_compLp_le (lpUnitEquiv.symm (sobolevH2Deriv2L2 u))
          have hsn : ‖smulIdCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
          have h2 : ‖sobolevH2Deriv2L2 u‖ ≤ ‖u‖ := WithLp.norm_snd_le _ u.1
          rw [lpUnitEquiv.symm.norm_map] at h
          exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hsn).trans h2)
        linarith)
  let invL : TauCeti.Wkp volume unitOpenInterval 2 2 →L[ℝ] SobolevH2Unit :=
    LinearMap.mkContinuous
      { toFun := wkpToSobolevH2Fun
        map_add' := fun w₁ w₂ ↦ sobolevH2ToL2_injective (by
          rw [sobolevH2ToL2_wkpToSobolevH2Fun, map_add, sobolevH2ToL2_wkpToSobolevH2Fun,
            sobolevH2ToL2_wkpToSobolevH2Fun, TauCeti.Wkp.value_add, map_add])
        map_smul' := fun c w ↦ sobolevH2ToL2_injective (by
          rw [sobolevH2ToL2_wkpToSobolevH2Fun, map_smul, sobolevH2ToL2_wkpToSobolevH2Fun,
            RingHom.id_apply, TauCeti.Wkp.value_smul, map_smul]) }
      2
      (fun w ↦ by
        change ‖wkpToSobolevH2Fun w‖ ≤ 2 * ‖w‖
        have h0 : ‖lpUnitEquiv (TauCeti.Wkp.value 2 w)‖ ≤ ‖w‖ := by
          rw [lpUnitEquiv.norm_map]; exact TauCeti.Wkp.norm_value_le 2 w
        have hev : ‖evalOneCLM‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
            simpa [evalOneCLM] using L.le_opNorm (1 : ℝ)
        have h2 : ‖lpUnitEquiv (evalOneCLM.compLp (TauCeti.Wkp.iteratedGradient 1 w))‖ ≤ ‖w‖ := by
          rw [lpUnitEquiv.norm_map]
          have h := (evalOneCLM.norm_compLp_le (TauCeti.Wkp.iteratedGradient 1 w)).trans
            (mul_le_of_le_one_left (norm_nonneg _) hev)
          exact h.trans (TauCeti.Wkp.norm_iteratedGradient_le 1 w)
        have hsq : ‖wkpToSobolevH2Fun w‖ ^ 2 = ‖lpUnitEquiv (TauCeti.Wkp.value 2 w)‖ ^ 2 +
            ‖lpUnitEquiv (evalOneCLM.compLp (TauCeti.Wkp.iteratedGradient 1 w))‖ ^ 2 := by
          change ‖(wkpToSobolevH2Fun w).1‖ ^ 2 = _
          rw [WithLp.prod_norm_sq_eq_of_L2]
          rfl
        have ha := norm_nonneg (lpUnitEquiv (TauCeti.Wkp.value 2 w))
        have hb :=
          norm_nonneg (lpUnitEquiv (evalOneCLM.compLp (TauCeti.Wkp.iteratedGradient 1 w)))
        nlinarith [norm_nonneg (wkpToSobolevH2Fun w), norm_nonneg w])
  refine ⟨ContinuousLinearEquiv.equivOfInverse fwdL invL
    (fun u ↦ sobolevH2ToL2_injective (by
      change sobolevH2ToL2 (wkpToSobolevH2Fun (sobolevH2ToWkpFun u)) = sobolevH2ToL2 u
      rw [sobolevH2ToL2_wkpToSobolevH2Fun, sobolevH2ToWkpFun_value,
        lpUnitEquiv.apply_symm_apply]))
    (fun w ↦ TauCeti.Wkp.ext 2 (by
      change TauCeti.Wkp.value 2 (sobolevH2ToWkpFun (wkpToSobolevH2Fun w)) = TauCeti.Wkp.value 2 w
      rw [sobolevH2ToWkpFun_value, sobolevH2ToL2_wkpToSobolevH2Fun,
        lpUnitEquiv.symm_apply_apply])), fun u ↦ ?_⟩
  change (TauCeti.Wkp.value 2 (sobolevH2ToWkpFun u) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] _
  rw [sobolevH2ToWkpFun_value]
  exact aeEq_unit_of_open (lpUnitEquiv_symm_coeFn (sobolevH2ToL2 u))

/-- Continuous linear equivalence between Bartel's `H²(0, 1)` Hilbert space and
`TauCeti.Wkp volume unitOpenInterval 2 2`. -/
noncomputable def sobolevH2UnitEquivWkp :
    SobolevH2Unit ≃L[ℝ] TauCeti.Wkp volume unitOpenInterval 2 2 :=
  Classical.choose sobolevH2UnitEquivWkp_aux

theorem sobolevH2UnitEquivWkp_value (u : SobolevH2Unit) :
    (TauCeti.Wkp.value 2 (sobolevH2UnitEquivWkp u) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      (sobolevH2ToL2 u : ℝ → ℝ) :=
  Classical.choose_spec sobolevH2UnitEquivWkp_aux u

theorem sobolevH2ToL2_sobolevH2UnitEquivWkp_symm
    (w : TauCeti.Wkp volume unitOpenInterval 2 2) :
    (sobolevH2ToL2 (sobolevH2UnitEquivWkp.symm w) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      (TauCeti.Wkp.value 2 w : ℝ → ℝ) := by
  have h := (sobolevH2UnitEquivWkp_value (sobolevH2UnitEquivWkp.symm w)).symm
  rwa [sobolevH2UnitEquivWkp.apply_symm_apply] at h

/-- Existence of a `C¹([0, 1])` representative `(φ, φ')` with `φ'` AC and
`‖φ'‖_∞ ≤ 9 ‖u‖ + ‖u''‖`. -/
theorem sobolevH2_exists_c1_representative (u : SobolevH2Unit) :
    ∃ φ φ' : ℝ → ℝ,
      Continuous φ ∧ Continuous φ' ∧
      (∀ x : ℝ, HasDerivAt φ (φ' x) x) ∧
      AbsolutelyContinuousOnInterval φ' 0 1 ∧
      (∀ᵐ x, x ∈ Set.uIoc (0 : ℝ) 1 →
        HasDerivAt φ' ((sobolevH2Deriv2L2 u : ℝ → ℝ) x) x) ∧
      (sobolevH2ToL2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] φ ∧
      (sobolevH2Deriv1L2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] φ' ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |φ' x| ≤ 9 * ‖sobolevH2ToL2 u‖ + ‖sobolevH2Deriv2L2 u‖) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |φ x| ≤ 10 * ‖sobolevH2ToL2 u‖ + ‖sobolevH2Deriv2L2 u‖) := by
  obtain ⟨h1, h2⟩ := sobolevH2Deriv1L2_spec u
  obtain ⟨uc, vc, huc_cont, huc_ae, hvc_cont, hvc_ae, hvc_bd, huc_bd, _⟩ :=
    landau_kolmogorov_deriv_bound h1 h2
  let φ' : ℝ → ℝ := fun x ↦ vc (Set.projIcc 0 1 zero_le_one x)
  let φ : ℝ → ℝ := fun x ↦ uc 0 + ∫ s in (0 : ℝ)..x, φ' s
  have hφ'_cont : Continuous φ' :=
    hvc_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun x ↦ (Set.projIcc 0 1 zero_le_one x).2
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (φ' x) x := fun x ↦
    ((hφ'_cont.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add (uc 0)
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun x ↦ (hφ_deriv x).continuousAt
  have hφ'_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ' x = vc x := fun x hx ↦
    congrArg (fun y : Set.Icc (0 : ℝ) 1 ↦ vc y.1) (Set.projIcc_of_mem zero_le_one hx)
  have h1' : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩
      (sobolevH2ToL2 u : ℝ → ℝ) (sobolevH2Deriv1L2 u : ℝ → ℝ) 1 := by
    rwa [← unitOpenInterval_eq_Ioo]
  have h2' : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩
      (sobolevH2Deriv1L2 u : ℝ → ℝ) (sobolevH2Deriv2L2 u : ℝ → ℝ) 1 := by
    rwa [← unitOpenInterval_eq_Ioo]
  have hφ_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x = uc x := fun x hx ↦ by
    have hftc := h1'.integral_eq_sub (integrableOn_Ioo_of_L2 _) huc_cont
      (aeEq_Ioo_of_unit huc_ae) ⟨le_rfl, zero_le_one⟩ hx
    have hcongr : (∫ s in (0 : ℝ)..x, (sobolevH2Deriv1L2 u : ℝ → ℝ) s) =
        ∫ s in (0 : ℝ)..x, φ' s := by
      refine intervalIntegral_congr_ae_unit ?_ 0 x le_rfl hx.1 hx.2
      filter_upwards [hvc_ae, ae_mem_Ioo_unit] with s hs hs01
      exact hs.trans (hφ'_eq s (Set.Ioo_subset_Icc_self hs01)).symm
    dsimp only [φ]
    rw [← hcongr, hftc]
    ring
  have hφ'_ae : (sobolevH2Deriv1L2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] φ' := by
    filter_upwards [hvc_ae, ae_mem_Ioo_unit] with x hx hx01
    exact hx.trans (hφ'_eq x (Set.Ioo_subset_Icc_self hx01)).symm
  have hφ_ae : (sobolevH2ToL2 u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] φ := by
    filter_upwards [huc_ae, ae_mem_Ioo_unit] with x hx hx01
    exact hx.trans (hφ_eq x (Set.Ioo_subset_Icc_self hx01)).symm
  refine ⟨φ, φ', hφ_cont, hφ'_cont, hφ_deriv,
    h2'.absolutelyContinuousOnInterval (integrableOn_Ioo_of_L2 _) hφ'_cont.continuousOn
      (aeEq_Ioo_of_unit hφ'_ae) zero_le_one,
    h2'.ae_hasDerivAt hφ'_cont.continuousOn (aeEq_Ioo_of_unit hφ'_ae) zero_le_one,
    hφ_ae, hφ'_ae,
    fun x hx ↦ (hφ'_eq x hx) ▸ hvc_bd x hx, fun x hx ↦ (hφ_eq x hx) ▸ huc_bd x hx⟩

/-- Compactness of `Id : H²(0, 1) → L₂(0, 1)` via Arzelà–Ascoli on `[0, 1]`. -/
theorem isCompactOperator_sobolevH2ToL2 : IsCompactOperator sobolevH2ToL2 := by
  change IsCompactOperator sobolevH2ToL2.toLinearMap
  rw [isCompactOperator_iff_image_closedBall_subset_compact _ zero_lt_one]
  let extBCF : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ →L[ℝ]
      BoundedContinuousFunction ℝ ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ BoundedContinuousFunction.ofNormedAddCommGroup
          (⇑f ∘ Set.projIcc 0 1 zero_le_one) (f.continuous.comp continuous_projIcc) ‖f‖
          (fun _ ↦ f.norm_coe_le_norm _)
        map_add' := fun _ _ ↦ by apply BoundedContinuousFunction.ext; intro _; rfl
        map_smul' := fun _ _ ↦ by apply BoundedContinuousFunction.ext; intro _; rfl }
      1
      (fun f ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        simpa only [one_mul] using BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
          (f.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))
          (norm_nonneg f) (fun x ↦ f.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one x)))
  let toL2BCF : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ →L[ℝ]
      Lp ℝ 2 unitIntervalMeasure :=
    (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ).comp extBCF
  let A : Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ) :=
    {f | (∀ x, f x ∈ Set.Icc (-11 : ℝ) 11) ∧ ∀ x y, dist (f x) (f y) ≤ 10 * dist x y}
  have hA_eq : Equicontinuous ((↑) : A → Set.Icc (0 : ℝ) 1 → ℝ) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    refine fun ε hε ↦ ⟨ε / 10, div_pos hε (by norm_num), fun y hy ⟨f, hf⟩ ↦ ?_⟩
    rw [dist_comm] at hy
    exact (hf.2 x₀ y).trans_lt (by linarith)
  have hK : IsCompact (toL2BCF '' closure A) :=
    (BoundedContinuousFunction.arzela_ascoli (Set.Icc (-11 : ℝ) 11) isCompact_Icc A
      (fun f x hf ↦ hf.1 x) hA_eq).image toL2BCF.continuous
  refine ⟨toL2BCF '' closure A, hK, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hu0 : ‖sobolevH2ToL2 u‖ ≤ 1 := (WithLp.norm_fst_le _ u.1).trans hu
  have hu2 : ‖sobolevH2Deriv2L2 u‖ ≤ 1 := (WithLp.norm_snd_le _ u.1).trans hu
  obtain ⟨φ, φ', hφ_cont, hφ'_cont, hφ_deriv, _, _, hφ_ae, _, hφ'_bd, hφ_bd⟩ :=
    sobolevH2_exists_c1_representative u
  let fu : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ φ x.1, hφ_cont.comp continuous_subtype_val⟩
  have hfu_mem : fu ∈ A := by
    refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h := hφ_bd x.1 x.2
      rw [abs_le] at h
      change φ x.1 ∈ Set.Icc (-11 : ℝ) 11
      exact ⟨by linarith, by linarith⟩
    · have h_int : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
          |φ b - φ a| ≤ 10 * (b - a) := fun a ha b hb hab ↦ by
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ hφ_deriv t) (hφ'_cont.intervalIntegrable a b)]
        refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
        calc (∫ t in a..b, |φ' t|) ≤ ∫ _ in a..b, (10 : ℝ) :=
            intervalIntegral.integral_mono_on hab (hφ'_cont.abs.intervalIntegrable a b)
              intervalIntegrable_const fun t ht ↦
                (hφ'_bd t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).trans (by linarith)
          _ = 10 * (b - a) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hdiff : |φ x.1 - φ y.1| ≤ 10 * |x.1 - y.1| := by
        rcases le_total x.1 y.1 with hxy | hyx
        · rw [abs_sub_comm (φ x.1), abs_sub_comm x.1, abs_of_nonneg (sub_nonneg.mpr hxy)]
          exact h_int x.1 x.2 y.1 y.2 hxy
        · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
          exact h_int y.1 y.2 x.1 x.2 hyx
      simpa [fu, Real.dist_eq, Subtype.dist_eq] using hdiff
  have hfu_eq : toL2BCF fu = sobolevH2ToL2 u := by
    apply lp_L2_eq_of_ae_eq
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ (extBCF fu),
      hφ_ae, ae_mem_Ioo_unit] with x hx1 hx2 hx01
    dsimp only [toL2BCF]
    rw [ContinuousLinearMap.comp_apply, hx1]
    change fu (Set.projIcc 0 1 zero_le_one x) = (sobolevH2ToL2 u : ℝ → ℝ) x
    rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hx01)]
    exact hx2.symm
  exact ⟨fu, subset_closure hfu_mem, hfu_eq⟩

/-- The self-adjoint Gram operator `W = Id* ∘ Id : H²(0, 1) →L[ℝ] H²(0, 1)`. -/
noncomputable def sobolevH2GramOp : SobolevH2Unit →L[ℝ] SobolevH2Unit :=
  sobolevH2ToL2.adjoint.comp sobolevH2ToL2

theorem sobolevH2GramOp_def :
    sobolevH2GramOp = sobolevH2ToL2.adjoint.comp sobolevH2ToL2 := by rfl

theorem sobolevH2GramOp_inner (u v : SobolevH2Unit) :
    ⟪sobolevH2GramOp u, v⟫_ℝ = ⟪sobolevH2ToL2 u, sobolevH2ToL2 v⟫_ℝ := by
  rw [sobolevH2GramOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

theorem isCompactOperator_sobolevH2GramOp : IsCompactOperator sobolevH2GramOp :=
  isCompactOperator_sobolevH2ToL2.clm_comp _

theorem sobolevH2GramOp_isSymmetric :
    (sobolevH2GramOp : SobolevH2Unit →ₗ[ℝ] SobolevH2Unit).IsSymmetric := fun u v ↦ by
  change ⟪sobolevH2GramOp u, v⟫_ℝ = ⟪u, sobolevH2GramOp v⟫_ℝ
  rw [sobolevH2GramOp_inner, real_inner_comm, ← sobolevH2GramOp_inner, real_inner_comm]


theorem isComplete_sobolevH2Unit : CompleteSpace SobolevH2Unit :=
  completeSpace_coe_iff_isComplete.mpr isClosed_sobolevH2Submodule.isComplete

/-- Lift a globally `C²` function `(f, f', f'')` on `ℝ` into `SobolevH2Unit`. -/
noncomputable def sobolevH2OfC2 {f f' f'' : ℝ → ℝ} (hf : Continuous f)
    (hf' : Continuous f') (hf'' : Continuous f'')
    (hd1 : ∀ x : ℝ, HasDerivAt f (f' x) x) (hd2 : ∀ x : ℝ, HasDerivAt f' (f'' x) x) :
    SobolevH2Unit :=
  ⟨WithLp.toLp 2 (continuousToL2 hf, continuousToL2 hf''), ⟨continuousToL2 hf',
    ((TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hf.locallyIntegrable.locallyIntegrableOn _)
      (hf'.locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ by simpa using (hd1 x).hasFDerivAt.hasLineDerivAt 1).congr_ae
      (aeEq_open_of_unit (continuousToL2_coeFn hf)).symm).congr_ae_deriv
      (aeEq_open_of_unit (continuousToL2_coeFn hf')).symm,
    ((TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hf'.locallyIntegrable.locallyIntegrableOn _)
      (hf''.locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ by simpa using (hd2 x).hasFDerivAt.hasLineDerivAt 1).congr_ae
      (aeEq_open_of_unit (continuousToL2_coeFn hf')).symm).congr_ae_deriv
      (aeEq_open_of_unit (continuousToL2_coeFn hf'')).symm⟩⟩

theorem sobolevH2ToL2_ofC2_ae {f f' f'' : ℝ → ℝ} (hf : Continuous f)
    (hf' : Continuous f') (hf'' : Continuous f'')
    (hd1 : ∀ x : ℝ, HasDerivAt f (f' x) x) (hd2 : ∀ x : ℝ, HasDerivAt f' (f'' x) x) :
    (sobolevH2ToL2 (sobolevH2OfC2 hf hf' hf'' hd1 hd2) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f :=
  continuousToL2_coeFn hf

theorem sobolevH2Deriv2L2_ofC2_ae {f f' f'' : ℝ → ℝ} (hf : Continuous f)
    (hf' : Continuous f') (hf'' : Continuous f'')
    (hd1 : ∀ x : ℝ, HasDerivAt f (f' x) x) (hd2 : ∀ x : ℝ, HasDerivAt f' (f'' x) x) :
    (sobolevH2Deriv2L2 (sobolevH2OfC2 hf hf' hf'' hd1 hd2) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      f'' :=
  continuousToL2_coeFn hf''

/-- Construct an element of `SobolevH2Unit` from `(u0, u2)` together with a witness `u1`
satisfying first- and second-order weak derivative relations on `(0, 1)`. -/
noncomputable def sobolevH2Mk (u0 u1 u2 : Lp ℝ 2 unitIntervalMeasure)
    (h1 : TauCeti.HasWeakLineDerivOn volume unitOpenInterval (u0 : ℝ → ℝ) (u1 : ℝ → ℝ) 1)
    (h2 : TauCeti.HasWeakLineDerivOn volume unitOpenInterval (u1 : ℝ → ℝ) (u2 : ℝ → ℝ) 1) :
    SobolevH2Unit :=
  ⟨WithLp.toLp 2 (u0, u2), (mem_sobolevH2Submodule_iff _).mpr ⟨u1, h1, h2⟩⟩

theorem sobolevH2ToL2_mk (u0 u1 u2 : Lp ℝ 2 unitIntervalMeasure)
    (h1 : TauCeti.HasWeakLineDerivOn volume unitOpenInterval (u0 : ℝ → ℝ) (u1 : ℝ → ℝ) 1)
    (h2 : TauCeti.HasWeakLineDerivOn volume unitOpenInterval (u1 : ℝ → ℝ) (u2 : ℝ → ℝ) 1) :
    sobolevH2ToL2 (sobolevH2Mk u0 u1 u2 h1 h2) = u0 := by
  dsimp only [sobolevH2Mk]
  rw [sobolevH2ToL2_apply]
  rfl

theorem sobolevH2Deriv2L2_mk (u0 u1 u2 : Lp ℝ 2 unitIntervalMeasure)
    (h1 : TauCeti.HasWeakLineDerivOn volume unitOpenInterval (u0 : ℝ → ℝ) (u1 : ℝ → ℝ) 1)
    (h2 : TauCeti.HasWeakLineDerivOn volume unitOpenInterval (u1 : ℝ → ℝ) (u2 : ℝ → ℝ) 1) :
    sobolevH2Deriv2L2 (sobolevH2Mk u0 u1 u2 h1 h2) = u2 := by
  dsimp only [sobolevH2Mk]
  rw [sobolevH2Deriv2L2_apply]
  rfl

end Papers.arxiv_2204_04436
