/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Filonov, Michael Levitin, Iosif
   Polterovich, David A. Sher, "Pólya’s conjecture for Euclidean balls", arXiv:2203.07696 (v4),
   https://arxiv.org/abs/2203.07696, DOI: https://doi.org/10.1007/s00222-023-01198-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07696.FreqCounting

import PaperLib.Analysis.SpecialFunctions.FourierBessel.HilbertBasis
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2203_07696.PhaseBounds
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Order.Northcott.Enumeration

/-!
# Separation of Variables, Sher's Bound, and Low-Frequency Neumann Pólya on the Disk

Exact Dini–Bessel separation-of-variables spectral counting formulas, Rellich compactness of
$W^{1, 2}(\mathbb{D}) \hookrightarrow L^2(\mathbb{D})$, Sher's planar Neumann lattice-point lower
bound $\mathcal{P}^{\mathrm{N}}_2(\lambda) \le \mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda)$, the
variational Rayleigh-quotient bound $\mu_2(\mathbb{D}) \le 4$, and the low-frequency Neumann Pólya
inequality on $[0, \Lambda_0]$ ($\Lambda_0 = 2\sqrt{3}$) from Sections 1–3 of N. Filonov,
M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's conjecture for Euclidean balls*
(`arXiv:2203.07696v4`).

## Main declarations

* `Papers.arxiv_2203_07696.isCompactOperator_valueL_unitDiskOpen`,
  `Papers.arxiv_2203_07696.neumannFreqCounting_unitDiskOpen_eq_sum_multiplicity`,
  `Papers.arxiv_2203_07696.neumannFreqCounting_unitDiskOpen_eq`,
  `Papers.arxiv_2203_07696.neumannFreqCounting_unitDiskOpen_eq_abs`,
  `Papers.arxiv_2203_07696.neumannFreqCounting_unitDiskOpen_zero`.
* `Papers.arxiv_2203_07696.neumannLatticeCount2D_le_neumannFreqCounting_unitDiskOpen`,
  `Papers.arxiv_2203_07696.neumannLatticeCount2D_lt_neumannFreqCounting_unitDiskOpen_quarter`.
* `Papers.arxiv_2203_07696.neumannEigenvalue_unitDiskOpen_two_le_four`,
  `Papers.arxiv_2203_07696.one_le_neumannFreqCounting_unitDiskOpen`,
  `Papers.arxiv_2203_07696.three_le_neumannFreqCounting_unitDiskOpen`,
  `Papers.arxiv_2203_07696.neumann_polya_unitDiskOpen_strict_of_lt_Lambda0`,
  `Papers.arxiv_2203_07696.neumann_polya_unitDiskOpen_of_le_Lambda0`.
* `Papers.arxiv_2203_07696.neumannFreqCounting_unitDiskOpen_neg_one_pos`,
  `Papers.arxiv_2203_07696.ncard_paperBesselDerivZero_neg_one_eq_zero`,
  `Papers.arxiv_2203_07696.double_m_neumann_sum_gt_neumannFreqCounting`.

## Source correspondence

Corresponds to `polya_balls_journal_arXiv_v4.tex`:
* `\label{lem:Lambda0}` (lines 324–340): `neumannEigenvalue_unitDiskOpen_two_le_four`,
  `one_le_neumannFreqCounting_unitDiskOpen`, `three_le_neumannFreqCounting_unitDiskOpen`,
  `neumann_polya_unitDiskOpen_of_le_Lambda0`, `neumann_polya_unitDiskOpen_strict_of_lt_Lambda0`.
* `\label{eq:NNdisk}` (line 472): `isCompactOperator_valueL_unitDiskOpen`,
  `neumannFreqCounting_unitDiskOpen_eq_sum_multiplicity`, `neumannFreqCounting_unitDiskOpen_eq`,
  `neumannFreqCounting_unitDiskOpen_eq_abs`, `neumannFreqCounting_unitDiskOpen_zero`.
* `\label{thm:sher}` (planar Neumann inequality, line 551):
  `neumannLatticeCount2D_le_neumannFreqCounting_unitDiskOpen`,
  `neumannLatticeCount2D_lt_neumannFreqCounting_unitDiskOpen_quarter`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_07696

open Filter Function MeasurableSpace MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Gradient InnerProductSpace Laplacian NNReal Pointwise Real Topology

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)
private abbrev UnitCircle := Metric.sphere (0 : Plane2) 1

/-! ### 1. Polar Measure-Preserving Equivalence and Dependent Separation-of-Variables Basis -/

section PolarBasis

private def unitCircleBasePoint : UnitCircle := ⟨EuclideanSpace.single 0 1, by simp⟩
private def diskPolar (x : Plane2) : UnitCircle × ℝ :=
  (if hx : x = 0 then unitCircleBasePoint
    else ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩, ‖x‖)
private def diskUnpolar (p : UnitCircle × ℝ) : Plane2 := p.2 • (p.1 : Plane2)
private lemma diskPolar_fst_of_ne_zero {x : Plane2} (hx : x ≠ 0) :
    ((diskPolar x).1 : Plane2) = ‖x‖⁻¹ • x := by simp only [diskPolar, dite_eq_right hx]
private lemma diskPolar_snd (x : Plane2) : (diskPolar x).2 = ‖x‖ := rfl
private lemma diskUnpolar_diskPolar_of_ne_zero {x : Plane2} (hx : x ≠ 0) :
    diskUnpolar (diskPolar x) = x := by
  rw [diskUnpolar, diskPolar_fst_of_ne_zero hx, diskPolar_snd, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
private lemma diskPolar_diskUnpolar_of_pos {u : UnitCircle} {r : ℝ} (hr : 0 < r) :
    diskPolar (diskUnpolar (u, r)) = (u, r) := by
  have hnorm : ‖diskUnpolar (u, r)‖ = r := by
    rw [diskUnpolar, norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one]
  have hx : diskUnpolar (u, r) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact hr.ne')
  refine Prod.ext (Subtype.ext ?_) hnorm
  rw [diskPolar_fst_of_ne_zero hx, hnorm, diskUnpolar, inv_smul_smul₀ hr.ne']
private lemma continuous_diskUnpolar : Continuous diskUnpolar :=
  continuous_snd.smul (continuous_subtype_val.comp continuous_fst)
private lemma measurable_diskPolar : Measurable diskPolar := by
  refine (Measurable.subtype_mk ?_).prodMk continuous_norm.measurable
  have heq : (fun x : Plane2 ↦ ((diskPolar x).1 : Plane2)) =
      fun x ↦ if x = 0 then (unitCircleBasePoint : Plane2) else ‖x‖⁻¹ • x := by
    ext x; by_cases hx : x = 0 <;> simp [diskPolar, hx]
  exact heq.symm ▸ Measurable.ite (measurableSet_singleton 0) measurable_const
    (continuous_norm.measurable.inv.smul measurable_id)
private lemma radialMeasure_Iio (b : ℝ) :
    Real.radialMeasure (Iio b) = if b ≤ 0 then 0 else ENNReal.ofReal ((min b 1) ^ 2 / 2) := by
  rw [Real.radialMeasure_def, withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  split_ifs with hb
  · have hemp : Iio b ∩ Ioo (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨h1, h2, _⟩ ↦ (h2.trans (mem_Iio.mp h1)).not_ge hb
    simp [hemp]
  · push Not at hb; set r : ℝ := min b 1
    have hr0 : 0 < r := lt_min hb zero_lt_one
    have hinter : Iio b ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) r := by
      ext y; simp [r, mem_inter_iff, mem_Iio, mem_Ioo, and_left_comm]
    have hint : Integrable (fun y : ℝ ↦ y) (volume.restrict (Ioo (0 : ℝ) r)) :=
      continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hinter, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ hy ↦ hy.1.le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr0.le,
      integral_id, zero_pow two_ne_zero, sub_zero]
private lemma preimage_diskPolar_inter_ball_sdiff_zero (s : Set UnitCircle) (b : ℝ) :
    (diskPolar ⁻¹' (s ×ˢ Iio b)) ∩ (Metric.ball (0 : Plane2) 1 \ {0}) =
      Ioo (0 : ℝ) (min b 1) • ((↑) '' s : Set Plane2) := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_prod, diskPolar_snd, mem_Iio, Metric.mem_ball,
    dist_zero_right, Set.mem_sdiff, mem_singleton_iff, Set.mem_smul, mem_Ioo, mem_image]
  refine ⟨fun ⟨⟨hs, hxb⟩, hx1, hx0⟩ ↦ ⟨‖x‖, ⟨norm_pos_iff.mpr hx0, lt_min hxb hx1⟩,
    ((diskPolar x).1 : Plane2), ⟨(diskPolar x).1, hs, rfl⟩,
    by rw [diskPolar_fst_of_ne_zero hx0, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0)]⟩, ?_⟩
  rintro ⟨r, ⟨hr0, hrb⟩, _, ⟨u, hus, rfl⟩, rfl⟩
  have hnorm : ‖r • (u : Plane2)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere u, mul_one]
  have hx0 : r • (u : Plane2) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact hr0.ne')
  have hpol := diskPolar_diskUnpolar_of_pos (u := u) hr0; rw [diskUnpolar] at hpol
  exact ⟨⟨by simpa [hpol] using hus, by rw [hnorm]; exact (lt_min_iff.mp hrb).1⟩,
    by rw [hnorm]; exact (lt_min_iff.mp hrb).2, hx0⟩
private lemma measurePreserving_diskPolar :
    MeasurePreserving diskPolar (volume.restrict (unitDiskOpen : Set Plane2))
      ((volume : Measure Plane2).toSphere.prod Real.radialMeasure) := by
  have hspan_Iio : Real.radialMeasure.FiniteSpanningSetsIn (range Iio) :=
    ⟨fun n : ℕ ↦ Iio (n : ℝ), fun _ ↦ mem_range_self _, fun _ ↦ measure_lt_top _ _, by
      ext x; simp [exists_nat_gt x]⟩
  refine ⟨measurable_diskPolar, .symm (Measure.prod_eq_generateFrom generateFrom_measurableSet
    ((borel_eq_generateFrom_Iio ℝ).symm.trans BorelSpace.measurable_eq.symm)
    isPiSystem_measurableSet isPiSystem_Iio
    (volume : Measure Plane2).toSphere.toFiniteSpanningSetsIn hspan_Iio
    fun s hs ↦ forall_mem_range.2 fun b ↦ ?_)⟩
  rw [Measure.map_apply measurable_diskPolar (hs.prod measurableSet_Iio),
    Measure.restrict_apply (measurable_diskPolar (hs.prod measurableSet_Iio)), coe_unitBallOpen,
    radialMeasure_Iio]
  split_ifs with hb
  · have hemp : diskPolar ⁻¹' (s ×ˢ Iio b) ∩ Metric.ball (0 : Plane2) 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨⟨_, hxb⟩, _⟩ ↦
        (norm_nonneg x).not_gt ((mem_Iio.mp hxb).trans_le hb)
    simp [hemp]
  · push Not at hb; set r : ℝ := min b 1
    have hr0 : 0 < r := lt_min hb zero_lt_one
    have hsmul_Ioo : Ioo (0 : ℝ) r = r • Ioo (0 : ℝ) 1 := by
      ext y; simp only [mem_Ioo, Set.mem_smul_set]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨y / r, ⟨div_pos h1 hr0, (div_lt_one hr0).mpr h2⟩,
        by rw [smul_eq_mul, mul_div_cancel₀ _ hr0.ne']⟩, fun ⟨t, ⟨ht0, ht1⟩, hty⟩ ↦ hty ▸
        ⟨mul_pos hr0 ht0, by simpa [smul_eq_mul] using mul_lt_mul_of_pos_left ht1 hr0⟩⟩
    rw [← measure_sdiff_null (measure_singleton (0 : Plane2)), Set.inter_sdiff_assoc,
      preimage_diskPolar_inter_ball_sdiff_zero s b, hsmul_Ioo, smul_assoc,
      Measure.addHaar_smul_of_nonneg volume hr0.le, finrank_euclideanSpace_fin,
      (volume : Measure Plane2).toSphere_apply' hs, finrank_euclideanSpace_fin]
    have h2mul : (2 : ENNReal) * ENNReal.ofReal (r ^ 2 / 2) = ENNReal.ofReal (r ^ 2) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    rw [Nat.cast_ofNat, mul_right_comm (2 : ENNReal), h2mul]
private lemma diskUnpolar_comp_diskPolar_ae :
    diskUnpolar ∘ diskPolar =ᵐ[volume.restrict (unitDiskOpen : Set Plane2)] id := by
  have h0 : (volume.restrict (unitDiskOpen : Set Plane2)) ({0} : Set Plane2) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton (0 : Plane2))]
    exact measure_mono_null inter_subset_left (measure_singleton (0 : Plane2))
  rw [EventuallyEq, ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) h0
  by_contra hx0; exact hx (diskUnpolar_diskPolar_of_ne_zero hx0)
private lemma diskPolar_comp_diskUnpolar_ae :
    diskPolar ∘ diskUnpolar =ᵐ[(volume : Measure Plane2).toSphere.prod Real.radialMeasure] id := by
  have hrad_compl : Real.radialMeasure (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [Real.radialMeasure_def, withDensity_apply _ measurableSet_Ioo.compl,
      Measure.restrict_restrict measurableSet_Ioo.compl, compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure]
  have hprod_null : ((volume : Measure Plane2).toSphere.prod Real.radialMeasure)
      ((univ : Set UnitCircle) ×ˢ (Ioo (0 : ℝ) 1)ᶜ) = 0 := by
    rw [Measure.prod_prod, hrad_compl, mul_zero]
  rw [EventuallyEq, ae_iff]; refine measure_mono_null (fun ⟨u, r⟩ hp ↦ ?_) hprod_null
  simp only [mem_ofPred_eq, Function.comp_apply, id_eq] at hp
  exact ⟨trivial, fun hr ↦ hp (diskPolar_diskUnpolar_of_pos hr.1)⟩
private lemma measurePreserving_diskUnpolar :
    MeasurePreserving diskUnpolar ((volume : Measure Plane2).toSphere.prod Real.radialMeasure)
      (volume.restrict (unitDiskOpen : Set Plane2)) :=
  ⟨continuous_diskUnpolar.measurable, by
    rw [← measurePreserving_diskPolar.map_eq,
      Measure.map_map continuous_diskUnpolar.measurable measurable_diskPolar,
      Measure.map_congr diskUnpolar_comp_diskPolar_ae, Measure.map_id]⟩
private lemma coeFn_compPolar_prodMul
    {f₁ : Lp ℝ 2 (volume : Measure Plane2).toSphere} {g₁ : UnitCircle → ℝ}
    (hf₁ : (f₁ : UnitCircle → ℝ) =ᵐ[(volume : Measure Plane2).toSphere] g₁)
    {f₂ : Lp ℝ 2 Real.radialMeasure} {g₂ : ℝ → ℝ}
    (hf₂ : (f₂ : ℝ → ℝ) =ᵐ[Real.radialMeasure] g₂) :
    (Lp.compMeasurePreserving diskPolar measurePreserving_diskPolar (Lp.prodMul f₁ f₂) :
      Plane2 → ℝ) =ᵐ[volume.restrict (unitDiskOpen : Set Plane2)]
      fun x ↦ g₁ (diskPolar x).1 * g₂ (diskPolar x).2 := by
  let μP := (volume : Measure Plane2).toSphere.prod Real.radialMeasure
  have hprod : (Lp.prodMul f₁ f₂ : UnitCircle × ℝ → ℝ) =ᵐ[μP] fun p ↦ g₁ p.1 * g₂ p.2 := by
    filter_upwards [Lp.coeFn_prodMul f₁ f₂, Measure.quasiMeasurePreserving_fst.ae hf₁,
      Measure.quasiMeasurePreserving_snd.ae hf₂] with p h0 h1 h2; rw [h0, h1, h2]
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.prodMul f₁ f₂) measurePreserving_diskPolar,
    measurePreserving_diskPolar.quasiMeasurePreserving.ae hprod] with x hx1 hx2
  exact hx1.trans hx2
private lemma finrank_sphericalHarmonicToSphereLpSubmodule_two (m : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 2) m) =
      sphericalMultiplicity 2 m := by
  have hinj := ContinuousMap.toLp_injective (E := ℝ) (p := 2) (𝕜 := ℝ)
    (volume : Measure Plane2).toSphere
  rw [MvPolynomial.sphericalHarmonicToSphereLpSubmodule_def,
    ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq,
    ← sphericalMultiplicity_eq_finrank_sphericalHarmonicSubmodule (by omega) m]
private lemma inner_L2_real_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])
private lemma inner_prodMul_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₁] [SFinite μ₂]
    (f₁ g₁ : Lp ℝ 2 μ₁) (f₂ g₂ : Lp ℝ 2 μ₂) :
    ⟪Lp.prodMul f₁ f₂, Lp.prodMul g₁ g₂⟫_ℝ = ⟪f₁, g₁⟫_ℝ * ⟪f₂, g₂⟫_ℝ := by
  rw [inner_L2_real_eq_integral, inner_L2_real_eq_integral, inner_L2_real_eq_integral]
  have hcongr : ∫ xy, Lp.prodMul f₁ f₂ xy * Lp.prodMul g₁ g₂ xy ∂(μ₁.prod μ₂) =
      ∫ xy, (f₁ xy.1 * g₁ xy.1) * (f₂ xy.2 * g₂ xy.2) ∂(μ₁.prod μ₂) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_prodMul f₁ f₂, Lp.coeFn_prodMul g₁ g₂] with xy h1 h2; rw [h1, h2]; ring
  rw [hcongr, integral_prod_mul (f := fun x ↦ f₁ x * g₁ x) (g := fun y ↦ f₂ y * g₂ y)]
private lemma norm_sq_toLp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : MemLp g 2 μ) : ‖hg.toLp g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_L2_real_eq_integral]
  exact integral_congr_ae (hg.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx, sq])
private lemma ae_slice_eq_zero_of_ortho_prodMul {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ₁ : Measure α} {μ₂ : Measure β} [SigmaFinite μ₁] [SigmaFinite μ₂]
    (b₁ : HilbertBasis ι ℝ (Lp ℝ 2 μ₁)) (b₂ : ι → HilbertBasis ℕ ℝ (Lp ℝ 2 μ₂))
    {f : Lp ℝ 2 (μ₁.prod μ₂)}
    (hperp : ∀ (i : ι) (j : ℕ), ⟪Lp.prodMul (b₁ i) (b₂ i j), f⟫_ℝ = 0) (i : ι) :
    ∀ᵐ r ∂μ₂, ∫ u, b₁ i u * f (u, r) ∂μ₁ = 0 := by
  have hint_f : Integrable (fun ur ↦ (f ur) ^ 2) (μ₁.prod μ₂) := (Lp.memLp f).integrable_sq
  have hint_prod (j : ℕ) : Integrable (fun ur : α × β ↦ (b₁ i ur.1 * b₂ i j ur.2) * f ur)
      (μ₁.prod μ₂) := ((Lp.memLp (b₁ i)).mul_prod (Lp.memLp (b₂ i j))).integrable_mul (Lp.memLp f)
  let h : β → ℝ := fun r ↦ ∫ u, b₁ i u * f (u, r) ∂μ₁
  have hh_meas : AEStronglyMeasurable h μ₂ :=
    ((Lp.aestronglyMeasurable (b₁ i)).comp_fst.mul
      (Lp.aestronglyMeasurable f)).prod_swap.integral_prod_right'
  have hh_sq : ∀ᵐ r ∂μ₂, (h r) ^ 2 ≤ ∫ u, (f (u, r)) ^ 2 ∂μ₁ := by
    filter_upwards [hint_f.prod_left_ae, (Lp.aestronglyMeasurable f).prodMk_right] with r hr hmr
    have hf_r : MemLp (fun u ↦ f (u, r)) 2 μ₁ := (memLp_two_iff_integrable_sq hmr).mpr hr
    have hcs := abs_real_inner_le_norm (b₁ i) (hf_r.toLp _)
    have hc : ∫ u, b₁ i u * (hf_r.toLp _) u ∂μ₁ = h r :=
      integral_congr_ae (hf_r.coeFn_toLp.mono fun _ hu ↦ by dsimp only; rw [hu])
    rw [b₁.orthonormal.1 i, one_mul, inner_L2_real_eq_integral, hc] at hcs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rwa [sq_abs, norm_sq_toLp_eq_integral hf_r] at hsq
  have hh_memLp : MemLp h 2 μ₂ := (memLp_two_iff_integrable_sq hh_meas).mpr
    (hint_f.integral_prod_right.mono' (hh_meas.pow 2) (hh_sq.mono fun r hr ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hr))
  have hh_ortho (j : ℕ) : ⟪b₂ i j, hh_memLp.toLp h⟫_ℝ = 0 := by
    have h0 := hperp i j; rw [inner_L2_real_eq_integral] at h0 ⊢
    have hc : ∫ ur, Lp.prodMul (b₁ i) (b₂ i j) ur * f ur ∂(μ₁.prod μ₂) =
        ∫ ur, (b₁ i ur.1 * b₂ i j ur.2) * f ur ∂(μ₁.prod μ₂) :=
      integral_congr_ae ((Lp.coeFn_prodMul (b₁ i) (b₂ i j)).mono fun _ hur ↦ by
        dsimp only at hur ⊢; rw [hur])
    rw [hc, integral_prod_symm _ (hint_prod j)] at h0
    calc ∫ r, b₂ i j r * (hh_memLp.toLp h) r ∂μ₂
        = ∫ r, b₂ i j r * h r ∂μ₂ :=
          integral_congr_ae (hh_memLp.coeFn_toLp.mono fun _ hr ↦ by dsimp only; rw [hr])
      _ = ∫ r, ∫ u, (b₁ i u * b₂ i j r) * f (u, r) ∂μ₁ ∂μ₂ :=
          integral_congr_ae (.of_forall fun r ↦ by
            dsimp only [h]; rw [← integral_const_mul]; congr 1; ext u; ring)
      _ = 0 := h0
  have hh_lp0 : hh_memLp.toLp h = 0 := (b₂ i).repr.injective (by
    ext j; rw [map_zero, lp.coeFn_zero, Pi.zero_apply, (b₂ i).repr_apply_apply, hh_ortho j])
  filter_upwards [hh_memLp.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ₂] with r hr1 hr2
  dsimp only [h] at hr1; rw [← hr1, hh_lp0, hr2, Pi.zero_apply]
private lemma exists_dependent_prod_hilbertBasis {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ₁ : Measure α} {μ₂ : Measure β} [SigmaFinite μ₁] [SigmaFinite μ₂]
    [Countable ι] (b₁ : HilbertBasis ι ℝ (Lp ℝ 2 μ₁)) (b₂ : ι → HilbertBasis ℕ ℝ (Lp ℝ 2 μ₂)) :
    ∃ b : HilbertBasis (ι × ℕ) ℝ (Lp ℝ 2 (μ₁.prod μ₂)),
      ∀ p : ι × ℕ, b p = Lp.prodMul (b₁ p.1) (b₂ p.1 p.2) := by
  classical
  let v : ι × ℕ → Lp ℝ 2 (μ₁.prod μ₂) := fun p ↦ Lp.prodMul (b₁ p.1) (b₂ p.1 p.2)
  have hortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro p q; rw [inner_prodMul_real]
    by_cases hpq : p = q
    · subst hpq; simp [b₁.orthonormal.1, (b₂ p.1).orthonormal.1]
    · simp only [hpq, ↓reduceIte]
      by_cases h1 : p.1 = q.1
      · rcases p with ⟨i, j⟩; rcases q with ⟨i', k⟩; dsimp only at h1 ⊢; subst h1
        rw [(b₂ i).orthonormal.2 (fun hjk ↦ hpq (Prod.ext rfl hjk)), mul_zero]
      · rw [b₁.orthonormal.2 h1, zero_mul]
  have hcomplete : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf
    have hperp (i : ι) (j : ℕ) : ⟪Lp.prodMul (b₁ i) (b₂ i j), f⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    have hint_f : Integrable (fun ur ↦ (f ur) ^ 2) (μ₁.prod μ₂) := (Lp.memLp f).integrable_sq
    have hnorm0 : ∫ ur, (f ur) ^ 2 ∂(μ₁.prod μ₂) = 0 := by
      rw [integral_prod_symm _ hint_f]; refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_all_iff.mpr (ae_slice_eq_zero_of_ortho_prodMul b₁ b₂ hperp),
        hint_f.prod_left_ae, (Lp.aestronglyMeasurable f).prodMk_right] with r hr0 hrint hmr
      have hf_r : MemLp (fun u ↦ f (u, r)) 2 μ₁ := (memLp_two_iff_integrable_sq hmr).mpr hrint
      have hfr_zero : hf_r.toLp _ = 0 := b₁.repr.injective (by
        ext i; rw [map_zero, lp.coeFn_zero, Pi.zero_apply, b₁.repr_apply_apply,
          inner_L2_real_eq_integral]
        have hc : ∫ u, b₁ i u * (hf_r.toLp _) u ∂μ₁ = ∫ u, b₁ i u * f (u, r) ∂μ₁ :=
          integral_congr_ae (hf_r.coeFn_toLp.mono fun _ hu ↦ by dsimp only; rw [hu])
        rw [hc, hr0 i])
      change ∫ u, (f (u, r)) ^ 2 ∂μ₁ = 0
      rw [← norm_sq_toLp_eq_integral hf_r, hfr_zero, norm_zero, zero_pow two_ne_zero]
    have hfnorm : ‖f‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_L2_real_eq_integral]
      exact (integral_congr_ae (.of_forall fun _ ↦ by simp [sq])).trans hnorm0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hfnorm)
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hortho hcomplete, fun p ↦ by
    simp only [HilbertBasis.coe_mkOfOrthogonalEqBot, v]⟩
private lemma compMeasurePreserving_comp_id {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → α}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ) (hfg : g ∘ f =ᵐ[μ] id)
    (u : Lp ℝ 2 μ) :
    Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving g hg u) = u := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving g hg u) hf,
    hf.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u hg), hfg] with x h1 h2 hid
  exact h1.trans (h2.trans (congrArg u hid))
private lemma exists_dependent_polar_hilbertBasis {ι : Type*} [Countable ι]
    (b₁ : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure Plane2).toSphere))
    (b₂ : ι → HilbertBasis ℕ ℝ (Lp ℝ 2 Real.radialMeasure)) :
    ∃ b : HilbertBasis (ι × ℕ) ℝ (Lp ℝ 2 (volume.restrict (unitDiskOpen : Set Plane2))),
      ∀ p : ι × ℕ, b p = Lp.compMeasurePreserving diskPolar measurePreserving_diskPolar
        (Lp.prodMul (b₁ p.1) (b₂ p.1 p.2)) := by
  let e : Lp ℝ 2 ((volume : Measure Plane2).toSphere.prod Real.radialMeasure) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (unitDiskOpen : Set Plane2)) :=
    LinearIsometryEquiv.ofLinearIsometry
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ diskPolar measurePreserving_diskPolar)
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ diskUnpolar measurePreserving_diskUnpolar)
      (LinearMap.ext fun f ↦ compMeasurePreserving_comp_id measurePreserving_diskPolar
        measurePreserving_diskUnpolar diskUnpolar_comp_diskPolar_ae f)
      (LinearMap.ext fun g ↦ compMeasurePreserving_comp_id measurePreserving_diskUnpolar
        measurePreserving_diskPolar diskPolar_comp_diskUnpolar_ae g)
  obtain ⟨b, hb⟩ := exists_dependent_prod_hilbertBasis b₁ b₂
  exact ⟨b.mapₗᵢ e, fun p ↦ by rw [HilbertBasis.mapₗᵢ_apply, hb]; rfl⟩
private lemma exists_reindex_hilbertBasis {ι ι' E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (b : HilbertBasis ι ℝ E) (e : ι' ≃ ι) :
    ∃ b' : HilbertBasis ι' ℝ E, ∀ k, b' k = b (e k) :=
  ⟨HilbertBasis.mk (b.orthonormal.comp e e.injective)
    (by rw [e.surjective.range_comp, b.dense_span]),
    fun k ↦ by simp only [HilbertBasis.coe_mk, Function.comp_apply]⟩

end PolarBasis

/-! ### 2. Smooth Cartesian Neumann Eigenmodes and Radial Green's First Identity -/

section CartesianModesAndGreen

private lemma contDiff_eval_plane2 (P : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Plane2 ↦ MvPolynomial.eval x P) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap P).contDiff
private lemma fderiv_eval_self_of_isHomogeneous {P : MvPolynomial (Fin 2) ℝ} {m : ℕ}
    (hP : P.IsHomogeneous m) (x : Plane2) :
    fderiv ℝ (fun y : Plane2 ↦ MvPolynomial.eval y P) x x = (m : ℝ) * MvPolynomial.eval x P := by
  rw [MvPolynomial.fderiv_eval_euclidean_apply]
  have heuler := congrArg (MvPolynomial.eval x) hP.sum_X_mul_pderiv
  simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at heuler
  simp_rw [mul_comm (MvPolynomial.eval _ _)]; exact heuler
private def cartesianNeumannMode (m : ℕ) (P : MvPolynomial (Fin 2) ℝ) (j : ℕ) (x : Plane2) : ℝ :=
  ((Real.diniBesselOrderRoot (m : ℝ) j / 2) ^ m / √(Real.diniBesselNormSq (m : ℝ) j)) *
    MvPolynomial.eval x P *
    Real.besselJReduced m ((Real.diniBesselOrderRoot (m : ℝ) j) ^ 2 * ‖x‖ ^ 2)
private lemma contDiff_cartesianNeumannMode (m : ℕ) (P : MvPolynomial (Fin 2) ℝ) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (cartesianNeumannMode m P j) :=
  (contDiff_const.mul (contDiff_eval_plane2 P)).mul
    ((Real.contDiff_besselJReduced m).comp (contDiff_const.mul (contDiff_norm_sq ℝ)))
private lemma cartesianNeumannMode_of_ne_zero {m : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.IsHomogeneous m) (j : ℕ) {x : Plane2} (hx : x ≠ 0) :
    cartesianNeumannMode m P j x =
      MvPolynomial.sphereEval P (diskPolar x).1 *
        Real.diniBesselMode (m : ℝ) j (diskPolar x).2 := by
  set s := Real.diniBesselOrderRoot (m : ℝ) j; set c := √(Real.diniBesselNormSq (m : ℝ) j)
  have hx_eq : x = ‖x‖ • ((diskPolar x).1 : Plane2) := by
    rw [diskPolar_fst_of_ne_zero hx, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
  have heval : MvPolynomial.eval x P = ‖x‖ ^ m * MvPolynomial.sphereEval P (diskPolar x).1 := by
    conv_lhs => rw [hx_eq, WithLp.ofLp_smul]
    rw [hP.eval_smul, MvPolynomial.sphereEval_apply]
  have hbessel : Real.besselJ (m : ℝ) (s * ‖x‖) =
      (s / 2) ^ m * ‖x‖ ^ m * Real.besselJReduced m (s ^ 2 * ‖x‖ ^ 2) := by
    rw [Real.besselJ_natCast_eq_pow_mul_besselJReduced,
      show s * ‖x‖ / 2 = (s / 2) * ‖x‖ by ring, mul_pow, mul_pow]
  rw [cartesianNeumannMode, heval, diskPolar_snd, Real.diniBesselMode_def]
  change ((s / 2) ^ m / c) * (‖x‖ ^ m * MvPolynomial.sphereEval P (diskPolar x).1) *
      Real.besselJReduced m (s ^ 2 * ‖x‖ ^ 2) =
    MvPolynomial.sphereEval P (diskPolar x).1 * (Real.besselJ (m : ℝ) (s * ‖x‖) / c)
  rw [hbessel]; ring
private lemma laplacian_cartesianNeumannMode {m : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin 2) ℝ m) (j : ℕ) (x : Plane2) :
    Δ (cartesianNeumannMode m P j) x =
      -(Real.diniBesselOrderRoot (m : ℝ) j) ^ 2 * cartesianNeumannMode m P j x := by
  obtain ⟨hPhom, hPΔ⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hP
  set s := Real.diniBesselOrderRoot (m : ℝ) j
  set a := (s / 2) ^ m / √(Real.diniBesselNormSq (m : ℝ) j)
  let h : Plane2 → ℝ := fun y ↦ MvPolynomial.eval y P
  let ρ : ℝ → ℝ := fun t ↦ Real.besselJReduced m (s ^ 2 * t)
  let rad : Plane2 → ℝ := fun y ↦ ρ (‖y‖ ^ 2)
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := contDiff_eval_plane2 P
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    (Real.contDiff_besselJReduced m).comp (contDiff_const.mul contDiff_id)
  have hrad_cd : ContDiff ℝ (⊤ : ℕ∞) rad := hρ_cd.comp (contDiff_norm_sq ℝ)
  have h2le : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by simp
  have hΔh : Δ h x = 0 := by
    have hl := congrFun (MvPolynomial.laplacian_eval_euclidean P) x; rwa [hPΔ, map_zero] at hl
  have hΔrad : Δ rad x = 4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) + 4 * deriv ρ (‖x‖ ^ 2) := by
    have h0 := (hρ_cd.of_le h2le).laplacian_comp_norm_sq x
    rw [finrank_euclideanSpace_fin] at h0; simpa [rad] using by linear_combination h0
  have hfderiv_h : fderiv ℝ h x x = (m : ℝ) * h x := fderiv_eval_self_of_isHomogeneous hPhom x
  have hgrad_rad : ∇ rad x = (2 * deriv ρ (‖x‖ ^ 2)) • x := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr
      ((((hρ_cd.differentiable (by simp) (‖x‖ ^ 2)).hasDerivAt).comp_hasFDerivAt x
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv ?_)).gradient
    ext v; simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hρ1 (t : ℝ) : deriv ρ t = s ^ 2 * deriv (Real.besselJReduced m) (s ^ 2 * t) :=
    (((Real.contDiff_besselJReduced m).differentiable (by simp) (s ^ 2 * t)).hasDerivAt.comp t
      (by simpa using (hasDerivAt_id t).const_mul (s ^ 2))).congr_deriv (mul_comm _ _) |>.deriv
  have hρ2 : deriv (deriv ρ) (‖x‖ ^ 2) =
      s ^ 4 * deriv (deriv (Real.besselJReduced m)) (s ^ 2 * ‖x‖ ^ 2) := by
    rw [funext hρ1]
    exact ((((Real.analyticAt_besselJReduced m (s ^ 2 * ‖x‖ ^ 2)).deriv.differentiableAt.hasDerivAt
      ).comp (‖x‖ ^ 2) (by simpa using (hasDerivAt_id (‖x‖ ^ 2)).const_mul (s ^ 2))).const_mul
      (s ^ 2)).congr_deriv (by ring) |>.deriv
  have hprod : Δ (fun y : Plane2 ↦ h y * rad y) x = -s ^ 2 * (h x * rad x) := by
    rw [(hh_cd.contDiffAt.of_le h2le).laplacian_fun_mul (hrad_cd.contDiffAt.of_le h2le),
      hΔh, hΔrad, hgrad_rad, real_inner_smul_right, inner_gradient_left, hfderiv_h, hρ2, hρ1]
    dsimp only [rad, ρ]
    linear_combination h x * (s ^ 2 * Real.besselJReduced_ode m (s ^ 2 * ‖x‖ ^ 2))
  have hsmul : cartesianNeumannMode m P j = a • fun y : Plane2 ↦ h y * rad y :=
    funext fun y ↦ by simp [cartesianNeumannMode, a, s, h, rad, ρ, mul_assoc]
  rw [hsmul, InnerProductSpace.laplacian_smul _
    ((hh_cd.contDiffAt.of_le h2le).mul (hrad_cd.contDiffAt.of_le h2le)), hprod]
  simp only [Pi.smul_apply, smul_eq_mul]; ring
private lemma inner_gradient_cartesianNeumannMode_eq_zero {m : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.IsHomogeneous m) (j : ℕ) {x : Plane2} (hx : ‖x‖ = 1) :
    ⟪∇ (cartesianNeumannMode m P j) x, x⟫_ℝ = 0 := by
  let u : UnitCircle := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
  have hev : (fun t : ℝ ↦ cartesianNeumannMode m P j (t • x)) =ᶠ[𝓝 1]
      fun t : ℝ ↦ MvPolynomial.sphereEval P u * Real.diniBesselMode (m : ℝ) j t := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t (ht : 0 < t)
    have htx_ne : t • x ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_smul, hx, ht.ne'])
    have hpol := diskPolar_diskUnpolar_of_pos (u := u) ht
    rw [diskUnpolar] at hpol; rw [cartesianNeumannMode_of_ne_zero hP j htx_ne, hpol]
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ cartesianNeumannMode m P j (t • x))
      (fderiv ℝ (cartesianNeumannMode m P j) x x) 1 :=
    ((contDiff_cartesianNeumannMode m P j).differentiable (by simp) x
      ).hasFDerivAt.comp_hasDerivAt_of_eq 1
      (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x) (one_smul ℝ x).symm
  have hd_mode : DifferentiableAt ℝ (Real.diniBesselMode (m : ℝ) j) 1 :=
    ((Real.contDiffOn_diniBesselMode (Nat.cast_nonneg m) j).differentiableOn
      (by simp)).differentiableAt (Ioi_mem_nhds zero_lt_one)
  have hd_rhs : HasDerivAt
      (fun t : ℝ ↦ MvPolynomial.sphereEval P u * Real.diniBesselMode (m : ℝ) j t) 0 1 := by
    simpa [Real.deriv_diniBesselMode_one (Nat.cast_nonneg m) j] using
      hd_mode.hasDerivAt.const_mul (MvPolynomial.sphereEval P u)
  rw [inner_gradient_left]; exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev)

private def hermiteSlope (s : ℝ) : ℝ := -6 * max 0 (min s 1) * (1 - max 0 (min s 1))
private lemma continuous_hermiteSlope : Continuous hermiteSlope := by unfold hermiteSlope; fun_prop
private lemma hermiteSlope_of_nonpos {s : ℝ} (hs : s ≤ 0) : hermiteSlope s = 0 := by
  simp [hermiteSlope, max_eq_left ((min_le_left s 1).trans hs)]
private lemma hermiteSlope_of_one_le {s : ℝ} (hs : 1 ≤ s) : hermiteSlope s = 0 := by
  simp [hermiteSlope, min_eq_right hs]
private lemma hermiteSlope_nonpos (s : ℝ) : hermiteSlope s ≤ 0 := by
  unfold hermiteSlope; nlinarith [le_max_left 0 (min s 1), max_le zero_le_one (min_le_right s 1)]
private lemma abs_hermiteSlope_le_two (s : ℝ) : |hermiteSlope s| ≤ 2 := by
  set u := max 0 (min s 1); rw [abs_of_nonpos (hermiteSlope_nonpos s)]
  change -(-6 * u * (1 - u)) ≤ 2; nlinarith [sq_nonneg (u - 1 / 2)]
private def hermiteCutoff (t : ℝ) : ℝ := 1 + ∫ s in (0 : ℝ)..t, hermiteSlope s
private lemma hasDerivAt_hermiteCutoff (t : ℝ) : HasDerivAt hermiteCutoff (hermiteSlope t) t :=
  (intervalIntegral.integral_hasDerivAt_right
    (continuous_hermiteSlope.intervalIntegrable (μ := volume) 0 t)
    (continuous_hermiteSlope.stronglyMeasurableAtFilter (volume : Measure ℝ) (𝓝 t))
    continuous_hermiteSlope.continuousAt).const_add 1
private lemma contDiff_hermiteCutoff : ContDiff ℝ 1 hermiteCutoff := by
  rw [contDiff_one_iff_deriv]; refine ⟨fun t ↦ (hasDerivAt_hermiteCutoff t).differentiableAt, ?_⟩
  have hd : deriv hermiteCutoff = hermiteSlope := funext fun t ↦ (hasDerivAt_hermiteCutoff t).deriv
  rw [hd]; exact continuous_hermiteSlope
private lemma hermiteCutoff_of_nonpos {t : ℝ} (ht : t ≤ 0) : hermiteCutoff t = 1 := by
  rw [hermiteCutoff, intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
  have h0 : ∫ s in Ioc t 0, hermiteSlope s = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun _ hs ↦ hermiteSlope_of_nonpos hs.2
  simp [h0]
private lemma hermiteCutoff_of_one_le {t : ℝ} (ht : 1 ≤ t) : hermiteCutoff t = 0 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (continuous_hermiteSlope.intervalIntegrable (μ := volume) 0 1)
    (continuous_hermiteSlope.intervalIntegrable (μ := volume) 1 t)
  have hcongr : ∫ s in (0 : ℝ)..1, hermiteSlope s = ∫ s in (0 : ℝ)..1, (-6 * s * (1 - s)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs; simp [hermiteSlope, min_eq_left hs.2, max_eq_right hs.1]
  have hftc : ∫ s in (0 : ℝ)..1, (-6 * s * (1 - s)) =
      (-3 * (1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 3) - (-3 * (0 : ℝ) ^ 2 + 2 * (0 : ℝ) ^ 3) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (((hasDerivAt_pow 2 s).const_mul (-3)).add
        ((hasDerivAt_pow 3 s).const_mul 2)).congr_deriv (by ring))
      ((by fun_prop : Continuous fun s : ℝ ↦ -6 * s * (1 - s)).intervalIntegrable 0 1)
  have h1t : ∫ s in (1 : ℝ)..t, hermiteSlope s = 0 := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ hs ↦ hermiteSlope_of_one_le hs.1.le
  rw [hermiteCutoff, ← hsplit, hcongr, hftc, h1t]; norm_num
private lemma hermiteCutoff_mem_Icc (t : ℝ) : 0 ≤ hermiteCutoff t ∧ hermiteCutoff t ≤ 1 := by
  have hant : Antitone hermiteCutoff := antitone_of_deriv_nonpos
    (fun s ↦ (hasDerivAt_hermiteCutoff s).differentiableAt)
    (fun s ↦ by rw [(hasDerivAt_hermiteCutoff s).deriv]; exact hermiteSlope_nonpos s)
  rcases le_total t 0 with ht0 | ht0
  · simp [hermiteCutoff_of_nonpos ht0]
  · rcases le_total 1 t with ht1 | ht1
    · simp [hermiteCutoff_of_one_le ht1]
    · exact ⟨by simpa [hermiteCutoff_of_one_le le_rfl] using hant ht1,
        by simpa [hermiteCutoff_of_nonpos le_rfl] using hant ht0⟩

private def shellEps (k : ℕ) : ℝ := 1 / ((k : ℝ) + 4)
private lemma shellEps_pos (k : ℕ) : 0 < shellEps k := by unfold shellEps; positivity
private lemma shellEps_le_quarter (k : ℕ) : shellEps k ≤ 1 / 4 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
private def radCutoff (k : ℕ) (x : Plane2) : ℝ :=
  hermiteCutoff ((‖x‖ ^ 2 - (1 - 2 * shellEps k)) / shellEps k)
private lemma contDiff_radCutoff (k : ℕ) : ContDiff ℝ 1 (radCutoff k) :=
  contDiff_hermiteCutoff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const (shellEps k))
private lemma radCutoff_mem_Icc (k : ℕ) (x : Plane2) :
    0 ≤ radCutoff k x ∧ radCutoff k x ≤ 1 := hermiteCutoff_mem_Icc _
private lemma tsupport_radCutoff_subset (k : ℕ) :
    tsupport (radCutoff k) ⊆ Metric.closedBall (0 : Plane2) √(1 - shellEps k) := by
  have h1e : 0 < 1 - shellEps k := by linarith [shellEps_le_quarter k]
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]; by_contra hlt; push Not at hlt
  have h2 := sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x) |>.mpr hlt
  rw [Real.sq_sqrt h1e.le] at h2
  exact hx (hermiteCutoff_of_one_le ((one_le_div (shellEps_pos k)).mpr (by linarith)))
private lemma hasFDerivAt_radCutoff (k : ℕ) (x : Plane2) :
    HasFDerivAt (radCutoff k)
      (((2 / shellEps k) * hermiteSlope ((‖x‖ ^ 2 - (1 - 2 * shellEps k)) / shellEps k)) •
        innerSL ℝ x) x := by
  have hinner : HasFDerivAt (fun y : Plane2 ↦ (‖y‖ ^ 2 - (1 - 2 * shellEps k)) / shellEps k)
      ((2 / shellEps k) • innerSL ℝ x) x := by
    refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const
      (1 - 2 * shellEps k)).const_smul ((shellEps k)⁻¹) |>.congr_of_eventuallyEq
      (.of_forall fun _ ↦ div_eq_inv_mul _ _)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  refine ((hasDerivAt_hermiteCutoff _).comp_hasFDerivAt x hinner).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
private lemma exists_lipschitzWith_of_contDiff_one_hasCompactSupport {g : Plane2 → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∃ L : ℝ≥0, LipschitzWith L g := by
  obtain ⟨C, hC⟩ := hgc.fderiv ℝ |>.isCompact.exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨Real.toNNReal C, lipschitzOnWith_univ.mp
    (convex_univ.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun x _ ↦ (hg.differentiable one_ne_zero) x) fun x _ ↦ ?_)⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  by_cases hx : x ∈ tsupport (fderiv ℝ g)
  · exact (hC x hx).trans (Real.le_coe_toNNReal C)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact NNReal.coe_nonneg _
private lemma norm_shellTerm_le {ψ : Plane2 → ℝ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hbdry : ∀ y : Plane2, ‖y‖ = 1 → ψ y = 0)
    (hψ_lip : ∀ x ∈ Metric.closedBall (0 : Plane2) 1,
      ∀ y ∈ Metric.closedBall (0 : Plane2) 1, ‖ψ x - ψ y‖ ≤ M * ‖x - y‖)
    (k : ℕ) {x : Plane2} (hx : x ∈ (unitDiskOpen : Set Plane2)) :
    ‖(2 / shellEps k) * hermiteSlope ((‖x‖ ^ 2 - (1 - 2 * shellEps k)) / shellEps k) * ψ x‖ ≤
      8 * M := by
  have hx1 : ‖x‖ < 1 := by simpa [mem_unitBallOpen_iff] using hx
  set s := (‖x‖ ^ 2 - (1 - 2 * shellEps k)) / shellEps k
  have heps_pos : 0 < shellEps k := shellEps_pos k
  have heps_q : shellEps k ≤ 1 / 4 := shellEps_le_quarter k
  rcases le_or_gt s 0 with hs0 | hs0
  · simp [s, hermiteSlope_of_nonpos hs0, hM_nn]
  · rcases le_or_gt 1 s with hs1 | hs1
    · simp [s, hermiteSlope_of_one_le hs1, hM_nn]
    · have hnorm_sq_gt : 1 - 2 * shellEps k < ‖x‖ ^ 2 := by
        have := (lt_div_iff₀ heps_pos).mp hs0; linarith
      have hx_pos : 0 < ‖x‖ := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (norm_nonneg x)] at hnorm_sq_gt; linarith
      set y : Plane2 := ‖x‖⁻¹ • x
      have hy1 : ‖y‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hx_pos)
      have hxy : ‖x - y‖ ≤ 2 * shellEps k := by
        rw [show x - y = (‖x‖ - 1) • y by
          dsimp only [y]; rw [sub_smul, one_smul, smul_inv_smul₀ hx_pos.ne'],
          norm_smul, hy1, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
        nlinarith [norm_nonneg x]
      have hψx : ‖ψ x‖ ≤ M * (2 * shellEps k) := by
        have hsub := hψ_lip x (Metric.ball_subset_closedBall hx)
          y (by rw [Metric.mem_closedBall, dist_zero_right, hy1])
        rw [hbdry y hy1, sub_zero] at hsub
        exact hsub.trans (mul_le_mul_of_nonneg_left hxy hM_nn)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (div_pos two_pos heps_pos)]
      calc (2 / shellEps k) * |hermiteSlope s| * |ψ x|
          ≤ (2 / shellEps k) * 2 * (M * (2 * shellEps k)) := by
            gcongr
            · exact abs_hermiteSlope_le_two s
            · simpa [Real.norm_eq_abs] using hψx
        _ = 8 * M := by field_simp [heps_pos.ne']; ring
private lemma hibp_radCutoff_step {Φ : Plane2 → ℝ} {κ : ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hΔ : ∀ x, Δ Φ x = -κ * Φ x) (w : TauCeti.W1p volume unitDiskOpen 2) (k : ℕ) :
    ∫ x in unitDiskOpen,
        (radCutoff k x * (-κ * Φ x) +
          (2 / shellEps k) * hermiteSlope ((‖x‖ ^ 2 - (1 - 2 * shellEps k)) / shellEps k) *
            ⟪∇ Φ x, x⟫_ℝ) * TauCeti.W1p.value w x =
      -∫ x in unitDiskOpen, radCutoff k x * ⟪∇ Φ x, TauCeti.W1p.gradient w x⟫_ℝ := by
  let e : Fin 2 → Plane2 := fun i ↦ EuclideanSpace.basisFun (Fin 2) ℝ i
  let g : Fin 2 → Plane2 → ℝ := fun i y ↦ radCutoff k y * fderiv ℝ Φ y (e i)
  have hfderiv_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) := hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hg_cd (i : Fin 2) : ContDiff ℝ 1 (g i) :=
    (contDiff_radCutoff k).mul ((hfderiv_cd.clm_apply contDiff_const).of_le (by simp))
  have hg_ball (i : Fin 2) : tsupport (g i) ⊆ Metric.closedBall (0 : Plane2) √(1 - shellEps k) :=
    fun _ hy ↦ tsupport_radCutoff_subset k (tsupport_mul_subset_left hy)
  have hg_supp (i : Fin 2) : tsupport (g i) ⊆ (unitDiskOpen : Set Plane2) := fun y hy ↦ by
    rw [coe_unitBallOpen, mem_ball_zero_iff, ← Real.sqrt_one]
    exact (mem_closedBall_zero_iff.mp (hg_ball i hy)).trans_lt
      (Real.sqrt_lt_sqrt (by linarith [shellEps_le_quarter k]) (by linarith [shellEps_pos k]))
  have hg_cs (i : Fin 2) : HasCompactSupport (g i) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Plane2) √(1 - shellEps k))
      ((subset_tsupport (g i)).trans (hg_ball i))
  choose L hL using
    fun i ↦ exists_lipschitzWith_of_contDiff_one_hasCompactSupport (hg_cd i) (hg_cs i)
  have hcoord (i : Fin 2) := TauCeti.W1p.setIntegral_lineDeriv_mul_value_eq_neg ENNReal.ofNat_ne_top
    w (hL i) (hg_cs i) (hg_supp i) (e i)
  have hint_lhs (i : Fin 2) := TauCeti.W1p.integrable_lineDeriv_mul_value w (hL i) (hg_cs i) (e i)
  have hint_rhs (i : Fin 2) :=
    TauCeti.W1p.integrable_mul_inner_gradient w (hg_cd i).continuous (hg_cs i) (e i)
  have hsum : ∫ x in unitDiskOpen, ∑ i : Fin 2, lineDeriv ℝ (g i) x (e i) * TauCeti.W1p.value w x =
      -∫ x in unitDiskOpen, ∑ i : Fin 2, g i x * ⟪TauCeti.W1p.gradient w x, e i⟫_ℝ := by
    simp_rw [Fin.sum_univ_two]
    rw [integral_add (hint_lhs 0) (hint_lhs 1), integral_add (hint_rhs 0) (hint_rhs 1),
      hcoord 0, hcoord 1]; ring
  have hlhs_pt (x : Plane2) :
      (∑ i : Fin 2, lineDeriv ℝ (g i) x (e i) * TauCeti.W1p.value w x) =
        (radCutoff k x * (-κ * Φ x) +
          (2 / shellEps k) * hermiteSlope ((‖x‖ ^ 2 - (1 - 2 * shellEps k)) / shellEps k) *
            ⟪∇ Φ x, x⟫_ℝ) * TauCeti.W1p.value w x := by
    rw [← Finset.sum_mul]; congr 1
    set c := (2 / shellEps k) * hermiteSlope ((‖x‖ ^ 2 - (1 - 2 * shellEps k)) / shellEps k)
    have hld (i : Fin 2) : lineDeriv ℝ (g i) x (e i) =
        radCutoff k x * fderiv ℝ (fun y ↦ fderiv ℝ Φ y (e i)) x (e i) +
          c * (⟪x, e i⟫_ℝ * fderiv ℝ Φ x (e i)) := by
      have hd_phi : DifferentiableAt ℝ (fun y ↦ fderiv ℝ Φ y (e i)) x :=
        (hfderiv_cd.clm_apply contDiff_const).differentiable (by simp) x
      rw [(((hasFDerivAt_radCutoff k x).fun_mul hd_phi.hasFDerivAt).hasLineDerivAt (e i)).lineDeriv]
      simp only [c, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
    simp_rw [hld, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlap_eq : (∑ i : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ Φ y (e i)) x (e i)) = Δ Φ x :=
      (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
        (hfderiv_cd.differentiable (by simp) x)).symm
    have hgrad_sum : (∑ i : Fin 2, ⟪x, e i⟫_ℝ * fderiv ℝ Φ x (e i)) = ⟪∇ Φ x, x⟫_ℝ :=
      calc ∑ i : Fin 2, ⟪x, e i⟫_ℝ * fderiv ℝ Φ x (e i)
          = fderiv ℝ Φ x (∑ i : Fin 2, ⟪e i, x⟫_ℝ • e i) := by
              rw [map_sum]; simp [real_inner_comm x, smul_eq_mul]
        _ = ⟪∇ Φ x, x⟫_ℝ := by
              rw [(EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr' x, inner_gradient_left]
    rw [hlap_eq, hΔ x, hgrad_sum]
  have hrhs_pt (x : Plane2) :
      (∑ i : Fin 2, g i x * ⟪TauCeti.W1p.gradient w x, e i⟫_ℝ) =
        radCutoff k x * ⟪∇ Φ x, TauCeti.W1p.gradient w x⟫_ℝ := by
    simp only [g, mul_assoc, ← Finset.mul_sum]; congr 1
    have hcomm (i : Fin 2) : ⟪TauCeti.W1p.gradient w x, e i⟫_ℝ =
        ⟪e i, TauCeti.W1p.gradient w x⟫_ℝ := real_inner_comm _ _
    simp_rw [← inner_gradient_left, hcomm]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).sum_inner_mul_inner (∇ Φ x) (TauCeti.W1p.gradient w x)
  simpa only [hlhs_pt, hrhs_pt] using hsum
private lemma integral_grad_eq_of_hibp_radCutoff {Φ : Plane2 → ℝ} {κ B₁ : ℝ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΔ : ∀ x, Δ Φ x = -κ * Φ x)
    (hbdry : ∀ x : Plane2, ‖x‖ = 1 → ⟪∇ Φ x, x⟫_ℝ = 0)
    (hgrad_cont : Continuous (∇ Φ))
    (hB₁ : ∀ x ∈ Metric.closedBall (0 : Plane2) 1, ‖∇ Φ x‖ ≤ B₁)
    (hΦ_memLp : MemLp Φ 2 (volume.restrict (unitDiskOpen : Set Plane2)))
    (w : TauCeti.W1p volume unitDiskOpen 2) :
    ∫ x in unitDiskOpen, ⟪∇ Φ x, TauCeti.W1p.gradient w x⟫_ℝ =
      κ * ∫ x in unitDiskOpen, Φ x * TauCeti.W1p.value w x := by
  have : IsFiniteMeasure (volume.restrict (unitDiskOpen : Set Plane2)) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  let ψ : Plane2 → ℝ := fun y ↦ ⟪∇ Φ y, y⟫_ℝ
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    rw [show ψ = fun y ↦ fderiv ℝ Φ y y from funext fun _ ↦ inner_gradient_left]
    exact (hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_id
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Plane2) 1).exists_bound_of_continuousOn
    (hψ_cd.continuous_fderiv (by simp)).continuousOn
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hψ_lip : ∀ x ∈ Metric.closedBall (0 : Plane2) 1,
      ∀ y ∈ Metric.closedBall (0 : Plane2) 1, ‖ψ x - ψ y‖ ≤ M * ‖x - y‖ :=
    fun x hx y hy ↦ Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hψ_cd.differentiable (by simp)) z)
      (fun z hz ↦ (hM₀ z hz).trans (le_max_left M₀ 0)) (convex_closedBall 0 1) hy hx
  let shellTerm (k : ℕ) (x : Plane2) : ℝ :=
    (2 / shellEps k) * hermiteSlope ((‖x‖ ^ 2 - (1 - 2 * shellEps k)) / shellEps k) * ψ x
  have hpt_rad (x : Plane2) (hx : x ∈ (unitDiskOpen : Set Plane2)) :
      Tendsto (fun k : ℕ ↦ radCutoff k x) atTop (𝓝 1) ∧
        Tendsto (fun k : ℕ ↦ shellTerm k x) atTop (𝓝 0) := by
    have hx1 : ‖x‖ < 1 := by simpa [mem_unitBallOpen_iff] using hx
    have hev_k : ∀ᶠ k : ℕ in atTop,
        (‖x‖ ^ 2 - (1 - 2 * shellEps k)) / shellEps k ≤ 0 := by
      have hb : Tendsto (fun k : ℕ ↦ (2 : ℝ) * (1 / ((k : ℝ) + 3 + 1))) atTop (𝓝 0) := by
        simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 3)).const_mul (2 : ℝ)
      refine ((hb.congr fun k ↦ by unfold shellEps; ring).eventually
        (Iio_mem_nhds (by nlinarith [norm_nonneg x]))).mono
        fun k (hk : 2 * shellEps k < 1 - ‖x‖ ^ 2) ↦
          div_nonpos_of_nonpos_of_nonneg (by linarith) (shellEps_pos k).le
    exact ⟨tendsto_const_nhds.congr' (hev_k.mono fun _ hk ↦ (hermiteCutoff_of_nonpos hk).symm),
      tendsto_const_nhds.congr' (hev_k.mono fun _ hk ↦ by
        simp [shellTerm, hermiteSlope_of_nonpos hk])⟩
  have hint_Φw := hΦ_memLp.integrable_mul (Lp.memLp (TauCeti.W1p.value w))
  have hint_w_abs := ((Lp.memLp (TauCeti.W1p.value w)).integrable one_le_two).norm
  have hint_grad : Integrable (fun x ↦ ⟪∇ Φ x, TauCeti.W1p.gradient w x⟫_ℝ)
      (volume.restrict (unitDiskOpen : Set Plane2)) := by
    refine (((Lp.memLp (TauCeti.W1p.gradient w)).integrable one_le_two).norm.const_mul (max B₁ 0)
      ).mono' (hgrad_cont.aestronglyMeasurable.inner
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient w))) ?_
    filter_upwards [ae_restrict_mem unitDiskOpen.isOpen.measurableSet] with x hx
    exact norm_inner_le_norm _ _ |>.trans (mul_le_mul_of_nonneg_right
      ((hB₁ x (Metric.ball_subset_closedBall hx)).trans (le_max_left B₁ 0)) (norm_nonneg _))
  have htend_lhs : Tendsto
      (fun k : ℕ ↦ ∫ x in unitDiskOpen,
        (radCutoff k x * (-κ * Φ x) + shellTerm k x) * TauCeti.W1p.value w x)
      atTop (𝓝 (∫ x in unitDiskOpen, (-κ * Φ x) * TauCeti.W1p.value w x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |κ| * ‖Φ x * TauCeti.W1p.value w x‖ + 8 * M * ‖TauCeti.W1p.value w x‖)
      (fun k ↦ ?_) ((hint_Φw.norm.const_mul |κ|).add (hint_w_abs.const_mul (8 * M)))
      (fun k ↦ ?_) ?_
    · have hsc : Continuous (shellTerm k) :=
        (continuous_const.mul (continuous_hermiteSlope.comp (by fun_prop))).mul hψ_cd.continuous
      exact (((contDiff_radCutoff k).continuous.mul
        (continuous_const.mul hΦ.continuous)).add hsc).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (TauCeti.W1p.value w))
    · filter_upwards [ae_restrict_mem unitDiskOpen.isOpen.measurableSet] with x hx
      rw [add_mul]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · obtain ⟨hr0, hr1⟩ := radCutoff_mem_Icc k x
        rw [show radCutoff k x * (-κ * Φ x) * TauCeti.W1p.value w x =
          radCutoff k x * -(κ * (Φ x * TauCeti.W1p.value w x)) by ring,
          norm_mul, Real.norm_of_nonneg hr0, norm_neg, norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (by positivity) hr1
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_shellTerm_le hM_nn hbdry hψ_lip k hx) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem unitDiskOpen.isOpen.measurableSet] with x hx
      obtain ⟨h1, h2⟩ := hpt_rad x hx
      simpa using ((h1.mul_const (-κ * Φ x)).add h2).mul_const (TauCeti.W1p.value w x)
  have htend_rhs : Tendsto
      (fun k : ℕ ↦ -∫ x in unitDiskOpen, radCutoff k x * ⟪∇ Φ x, TauCeti.W1p.gradient w x⟫_ℝ)
      atTop (𝓝 (-∫ x in unitDiskOpen, ⟪∇ Φ x, TauCeti.W1p.gradient w x⟫_ℝ)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖⟪∇ Φ x, TauCeti.W1p.gradient w x⟫_ℝ‖)
      (fun k ↦ (contDiff_radCutoff k).continuous.aestronglyMeasurable.mul
        hint_grad.aestronglyMeasurable) hint_grad.norm (fun k ↦ ?_) ?_)
    · filter_upwards with x
      obtain ⟨hr0, hr1⟩ := radCutoff_mem_Icc k x
      rw [norm_mul, Real.norm_of_nonneg hr0]; exact mul_le_of_le_one_left (norm_nonneg _) hr1
    · filter_upwards [ae_restrict_mem unitDiskOpen.isOpen.measurableSet] with x hx
      simpa using (hpt_rad x hx).1.mul_const _
  have hlim := tendsto_nhds_unique htend_lhs
    (htend_rhs.congr fun k ↦ (hibp_radCutoff_step hΦ hΔ w k).symm)
  simp_rw [mul_assoc, integral_const_mul (-κ)] at hlim; linarith
private lemma exists_w1p_neumann_eigenfunction_of_contDiff {Φ : Plane2 → ℝ} {κ : ℝ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΔ : ∀ x, Δ Φ x = -κ * Φ x)
    (hbdry : ∀ x : Plane2, ‖x‖ = 1 → ⟪∇ Φ x, x⟫_ℝ = 0) :
    ∃ u : TauCeti.W1p volume unitDiskOpen 2,
      (TauCeti.W1p.value u : Plane2 → ℝ) =ᵐ[volume.restrict (unitDiskOpen : Set Plane2)] Φ ∧
      ∀ w : TauCeti.W1p volume unitDiskOpen 2,
        TauCeti.PDE.neumannDirichletBilin unitDiskOpen u w =
          κ * TauCeti.PDE.neumannL2Bilin unitDiskOpen u w := by
  have : IsFiniteMeasure (volume.restrict (unitDiskOpen : Set Plane2)) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hK1 : IsCompact (Metric.closedBall (0 : Plane2) 1) := isCompact_closedBall 0 1
  obtain ⟨B₀, hB₀⟩ := hK1.exists_bound_of_continuousOn hΦ.continuous.continuousOn
  have hgrad_cont : Continuous (∇ Φ) := by
    rw [show ∇ Φ = fun x ↦ (InnerProductSpace.toDual ℝ Plane2).symm (fderiv ℝ Φ x) from
      funext fun x ↦ ((hΦ.differentiable (by simp) x).hasFDerivAt.hasGradientAt).gradient]
    exact (InnerProductSpace.toDual ℝ Plane2).symm.continuous.comp (hΦ.continuous_fderiv (by simp))
  obtain ⟨B₁, hB₁⟩ := hK1.exists_bound_of_continuousOn hgrad_cont.continuousOn
  have hΦ_memLp : MemLp Φ 2 (volume.restrict (unitDiskOpen : Set Plane2)) :=
    MemLp.of_bound hΦ.continuous.aestronglyMeasurable B₀
      ((ae_restrict_mem unitDiskOpen.isOpen.measurableSet).mono fun x hx ↦
        hB₀ x (Metric.ball_subset_closedBall hx))
  have hg_memLp : MemLp (∇ Φ) 2 (volume.restrict (unitDiskOpen : Set Plane2)) :=
    MemLp.of_bound hgrad_cont.aestronglyMeasurable B₁
      ((ae_restrict_mem unitDiskOpen.isOpen.measurableSet).mono fun x hx ↦
        hB₁ x (Metric.ball_subset_closedBall hx))
  obtain ⟨u, hu_val, hu_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := volume) (Omega := unitDiskOpen)
      (p := 2) (hΦ.of_le (by simp)).contDiffOn hΦ_memLp hg_memLp
  refine ⟨u, hu_val, fun w ↦ ?_⟩
  rw [TauCeti.PDE.neumannDirichletBilin_apply, TauCeti.PDE.neumannL2Bilin_apply,
    L2.inner_def, inner_L2_real_eq_integral]
  have hg_eq : ∫ x in unitDiskOpen, ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient w x⟫_ℝ =
      ∫ x in unitDiskOpen, ⟪∇ Φ x, TauCeti.W1p.gradient w x⟫_ℝ :=
    integral_congr_ae (hu_grad.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hv_eq : ∫ x in unitDiskOpen, TauCeti.W1p.value u x * TauCeti.W1p.value w x =
      ∫ x in unitDiskOpen, Φ x * TauCeti.W1p.value w x :=
    integral_congr_ae (hu_val.mono fun _ hx ↦ by dsimp only; rw [hx])
  change ∫ x in unitDiskOpen, ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient w x⟫_ℝ =
    κ * ∫ x in unitDiskOpen, TauCeti.W1p.value u x * TauCeti.W1p.value w x
  rw [hg_eq, hv_eq]
  exact integral_grad_eq_of_hibp_radCutoff hΦ hΔ hbdry hgrad_cont hB₁ hΦ_memLp w

end CartesianModesAndGreen

/-! ### 3. Separation-of-Variables Counting Formula and Planar Neumann Sher Bound -/

section SeparationOfVariablesCounting

private abbrev AngIdx :=
  Σ m : ℕ, Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 2) m))
private abbrev DiskModeIdx := AngIdx × ℕ
private instance instNonemptyAngIdx : Nonempty AngIdx :=
  ⟨⟨0, ⟨0, by rw [finrank_sphericalHarmonicToSphereLpSubmodule_two]; simp⟩⟩⟩
private def diskModalEig (idx : DiskModeIdx) : ℝ :=
  (Real.diniBesselOrderRoot (idx.1.1 : ℝ) idx.2) ^ 2
private lemma finite_diniBesselOrderRoot_le (m : ℕ) (L : ℝ) :
    {j : ℕ | Real.diniBesselOrderRoot (m : ℝ) j ≤ L}.Finite := by
  have htend := Real.tendsto_diniBesselOrderRoot_atTop (Nat.cast_nonneg m)
  rw [← Nat.cofinite_eq_atTop] at htend
  refine (eventually_cofinite.mp (tendsto_atTop.mp htend (L + 1))).subset fun j hj ↦ ?_
  have hj' : Real.diniBesselOrderRoot (m : ℝ) j ≤ L := hj
  change ¬ L + 1 ≤ Real.diniBesselOrderRoot (m : ℝ) j; linarith
private lemma finite_setOf_diskModalEig_le (M : ℝ) :
    {idx : DiskModeIdx | diskModalEig idx ≤ M}.Finite := by
  rcases lt_or_ge M 0 with hM | hM
  · refine Set.finite_empty.subset fun idx (h : diskModalEig idx ≤ M) ↦ ?_
    have h0 : 0 ≤ diskModalEig idx := sq_nonneg _; linarith
  · set L : ℝ := √M
    refine ((Finset.finite_toSet (Finset.Icc 0 ⌊L⌋₊)).biUnion fun m _ ↦
      (Set.finite_univ.image (Sigma.mk m)).prod (finite_diniBesselOrderRoot_le m L)).subset ?_
    rintro ⟨⟨m, r⟩, j⟩ (h : (Real.diniBesselOrderRoot (m : ℝ) j) ^ 2 ≤ M)
    have hroot_le : Real.diniBesselOrderRoot (m : ℝ) j ≤ L := Real.le_sqrt_of_sq_le h
    have hm_le : (m : ℝ) ≤ L :=
      (le_paperBesselDerivZero (Nat.cast_nonneg m) (Nat.le_add_left 1 j)).trans
        ((paperBesselDerivZero_succ_eq_diniBesselOrderRoot (m : ℝ) j).trans_le hroot_le)
    exact mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.zero_le m, Nat.le_floor hm_le⟩)
      ⟨⟨r, mem_univ r, rfl⟩, hroot_le⟩
private lemma coeFn_diniBesselBasis_real (m j : ℕ) :
    (Real.diniBesselWeightedHilbertBasis ℝ (Nat.cast_nonneg m) j : ℝ → ℝ) =ᵐ[Real.radialMeasure]
      Real.diniBesselMode (m : ℝ) j := by
  rw [Real.coe_diniBesselWeightedHilbertBasis]
  exact (Real.coeFn_diniBesselModeLp ℝ (Nat.cast_nonneg m) j).mono fun _ hr ↦ by simpa using hr
private lemma coeFn_sphericalHarmonicBasis (a : AngIdx) :
    ∃ P ∈ MvPolynomial.harmonicSubmodule (Fin 2) ℝ a.1,
      (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 2) a : UnitCircle → ℝ) =ᵐ[
        (volume : Measure Plane2).toSphere] MvPolynomial.sphereEval P := by
  obtain ⟨Y, hY, hY_lp⟩ := MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin 2) a)
  obtain ⟨P, hP, hPY⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  have h1 := Lp.ext_iff.mp hY_lp; rw [← hPY] at h1
  exact ⟨P, hP, h1.symm.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (volume : Measure Plane2).toSphere (MvPolynomial.sphereEval P))⟩
private lemma exists_diskModal_eigvec_at (a : AngIdx) (j : ℕ) :
    ∃ u : TauCeti.W1p volume unitDiskOpen 2,
      TauCeti.W1p.value u = Lp.compMeasurePreserving diskPolar measurePreserving_diskPolar
        (Lp.prodMul (MvPolynomial.sphericalHarmonicToSphereHilbertBasis a)
          (Real.diniBesselWeightedHilbertBasis ℝ (Nat.cast_nonneg a.1) j)) ∧
      ∀ w : TauCeti.W1p volume unitDiskOpen 2,
        TauCeti.PDE.neumannDirichletBilin unitDiskOpen u w =
          diskModalEig (a, j) * TauCeti.PDE.neumannL2Bilin unitDiskOpen u w := by
  obtain ⟨P, hP, hP_ae⟩ := coeFn_sphericalHarmonicBasis a
  have hPhom : P.IsHomogeneous a.1 := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1
  obtain ⟨u, hu_val, hu_eig⟩ := exists_w1p_neumann_eigenfunction_of_contDiff
    (contDiff_cartesianNeumannMode a.1 P j) (laplacian_cartesianNeumannMode hP j)
    (fun x hx ↦ inner_gradient_cartesianNeumannMode_eq_zero hPhom j hx)
  refine ⟨u, Lp.ext ?_, hu_eig⟩
  have h0_null : ∀ᵐ x ∂volume.restrict (unitDiskOpen : Set Plane2), x ≠ 0 := by
    rw [ae_iff, show {x : Plane2 | ¬ x ≠ 0} = {0} by ext; simp,
      Measure.restrict_apply (measurableSet_singleton (0 : Plane2))]
    exact measure_mono_null inter_subset_left (measure_singleton (0 : Plane2))
  filter_upwards [hu_val, coeFn_compPolar_prodMul hP_ae (coeFn_diniBesselBasis_real a.1 j),
    h0_null] with x h1 h2 hx0
  exact h1.trans ((cartesianNeumannMode_of_ne_zero hPhom j hx0).trans h2.symm)
private lemma exists_neumannEigenvalue_unitDiskOpen_enumeration :
    IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := unitDiskOpen) (p := 2)) ∧
      ∃ e : ℕ ≃ DiskModeIdx, Monotone (diskModalEig ∘ e) ∧
        ∀ k : ℕ, TauCeti.PDE.neumannEigenvalue unitDiskOpen k = diskModalEig (e k) := by
  obtain ⟨b_pol, hb_pol⟩ := exists_dependent_polar_hilbertBasis
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 2))
    (fun a ↦ Real.diniBesselWeightedHilbertBasis ℝ (Nat.cast_nonneg a.1))
  obtain ⟨e, hmono⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
    diskModalEig finite_setOf_diskModalEig_le
  have htend : Tendsto (diskModalEig ∘ e) atTop atTop :=
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le finite_setOf_diskModalEig_le e.injective
  obtain ⟨b_nat, hb_nat⟩ := exists_reindex_hilbertBasis b_pol e
  choose eigvec hval heig using fun k : ℕ ↦ exists_diskModal_eigvec_at (e k).1 (e k).2
  have hval' (k : ℕ) : TauCeti.W1p.value (eigvec k) = b_nat k :=
    (hval k).trans ((hb_pol (e k)).symm.trans (hb_nat k).symm)
  exact ⟨PDE.isCompactOperator_valueL_of_neumann_hilbertBasis b_nat (fun _ ↦ sq_nonneg _)
      hmono htend hval' heig,
    e, hmono, (TauCeti.PDE.neumannEigenvalue_and_counting_of_hilbertBasis
      hmono htend hval' heig).1⟩

/-- Rellich compactness of $W^{1, 2}(\mathbb{D}) \hookrightarrow L^2(\mathbb{D})$ on the open unit
disk, deduced from its orthonormal Dini–Bessel / spherical-harmonic Neumann eigenbasis. -/
theorem isCompactOperator_valueL_unitDiskOpen :
    IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := unitDiskOpen) (p := 2)) :=
  exists_neumannEigenvalue_unitDiskOpen_enumeration.1

private lemma ncard_biUnion_finset {α : Type*} (s : Finset ℕ) (f : ℕ → Set α)
    (hdisj : (s : Set ℕ).PairwiseDisjoint f) (hfin : ∀ m ∈ s, (f m).Finite) :
    (⋃ m ∈ s, f m).ncard = ∑ m ∈ s, (f m).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert]
    have hdisj_at : Disjoint (f a) (⋃ m ∈ t, f m) :=
      Set.disjoint_iUnion₂_right.mpr fun m hm ↦
        hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hm) fun h ↦ hat (h ▸ hm)
    have ht_fin : (⋃ m ∈ t, f m).Finite :=
      t.finite_toSet.biUnion fun m hm ↦ hfin m (Finset.mem_insert_of_mem hm)
    rw [Set.ncard_union_eq hdisj_at (hfin a (Finset.mem_insert_self a t)) ht_fin,
      Finset.sum_insert hat, ih (hdisj.subset (Finset.subset_insert a t))
        fun m hm ↦ hfin m (Finset.mem_insert_of_mem hm)]

/-- **Weighted-multiplicity separation-of-variables formula** for the planar unit-disk Neumann
frequency counting function ($\lambda \ge 0$): $\mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda) =
\sum_{m = 0}^{\lfloor \lambda \rfloor} \kappa_{2, m} \#\{k \ge 1 : j'_{m, k} \le \lambda\}$. -/
theorem neumannFreqCounting_unitDiskOpen_eq_sum_multiplicity {lam : ℝ} (hlam : 0 ≤ lam) :
    neumannFreqCounting unitDiskOpen lam =
      ∑ m ∈ Finset.Icc 0 ⌊lam⌋₊,
        sphericalMultiplicity 2 m *
          ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero (m : ℝ) k ≤ lam}).ncard := by
  obtain ⟨e, _, heig⟩ := exists_neumannEigenvalue_unitDiskOpen_enumeration.2
  rw [neumannFreqCounting_def, TauCeti.PDE.neumannCountingLe_def]
  have hbij_e : ({k : ℕ | TauCeti.PDE.neumannEigenvalue unitDiskOpen k ≤ lam ^ 2}).ncard =
      ({idx : DiskModeIdx | diskModalEig idx ≤ lam ^ 2}).ncard :=
    Set.ncard_congr (fun k _ ↦ e k)
      (fun k (hk : TauCeti.PDE.neumannEigenvalue unitDiskOpen k ≤ lam ^ 2) ↦ by
        change diskModalEig (e k) ≤ lam ^ 2; rwa [← heig k])
      (fun _ _ _ _ h ↦ e.injective h)
      (fun idx (hidx : diskModalEig idx ≤ lam ^ 2) ↦ ⟨e.symm idx, by
        change TauCeti.PDE.neumannEigenvalue unitDiskOpen (e.symm idx) ≤ lam ^ 2
        rwa [heig (e.symm idx), e.apply_symm_apply], e.apply_symm_apply idx⟩)
  rw [hbij_e]
  let fiber (m : ℕ) : Set DiskModeIdx :=
    (Sigma.mk m '' (univ : Set (Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 2) m))))) ×ˢ
      {j : ℕ | paperBesselDerivZero (m : ℝ) (j + 1) ≤ lam}
  have hset_eq : {idx : DiskModeIdx | diskModalEig idx ≤ lam ^ 2} =
      ⋃ m ∈ Finset.Icc 0 ⌊lam⌋₊, fiber m := by
    ext ⟨⟨m, r⟩, j⟩
    simp only [fiber, mem_ofPred_eq, diskModalEig, mem_iUnion, Finset.mem_Icc, Nat.zero_le,
      true_and, mem_prod, mem_image, mem_univ]
    rw [sq_le_sq₀ (Real.diniBesselOrderRoot_nonneg (Nat.cast_nonneg m) j) hlam,
      ← paperBesselDerivZero_succ_eq_diniBesselOrderRoot]
    refine ⟨fun hj ↦ ⟨m, Nat.le_floor ((le_paperBesselDerivZero (Nat.cast_nonneg m)
      (Nat.le_add_left 1 j)).trans hj), ⟨r, rfl⟩, hj⟩, ?_⟩
    rintro ⟨m', _, ⟨r', heq⟩, hj⟩; cases heq; exact hj
  have hfiber_fin (m : ℕ) : (fiber m).Finite :=
    (Set.finite_univ.image (Sigma.mk m)).prod <| by
      simpa only [paperBesselDerivZero_succ_eq_diniBesselOrderRoot] using
        finite_diniBesselOrderRoot_le m lam
  have hdisj : (Finset.Icc 0 ⌊lam⌋₊ : Set ℕ).PairwiseDisjoint fiber := fun m₁ _ m₂ _ hne ↦
    Set.disjoint_left.mpr fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _, h1⟩, _⟩ ⟨⟨_, _, h2⟩, _⟩ ↦
      hne ((congrArg Sigma.fst h1).trans (congrArg Sigma.fst h2).symm)
  rw [hset_eq, ncard_biUnion_finset _ fiber hdisj (fun m _ ↦ hfiber_fin m)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [fiber]
  rw [Set.ncard_prod, Set.ncard_image_of_injective _ sigma_mk_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin, finrank_sphericalHarmonicToSphereLpSubmodule_two]
  congr 1
  exact Set.ncard_congr (fun j _ ↦ j + 1)
    (fun j (hj : paperBesselDerivZero (m : ℝ) (j + 1) ≤ lam) ↦ ⟨Nat.le_add_left 1 j, hj⟩)
    (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
    fun k ⟨hk1, hk_le⟩ ↦ ⟨k - 1, by
      change paperBesselDerivZero (m : ℝ) (k - 1 + 1) ≤ lam; rwa [Nat.sub_add_cancel hk1],
      Nat.sub_add_cancel hk1⟩

/-- **Planar unit-disk Neumann separation-of-variables counting formula** ($\lambda \ge 0$):
$\mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda) = \#\{k \ge 1 : j'_{0, k} \le \lambda\} +
2 \sum_{m = 1}^{\lfloor \lambda \rfloor} \#\{k \ge 1 : j'_{m, k} \le \lambda\}$. -/
theorem neumannFreqCounting_unitDiskOpen_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    neumannFreqCounting unitDiskOpen lam =
      ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero 0 k ≤ lam}).ncard +
        2 * ∑ m ∈ Finset.Icc 1 ⌊lam⌋₊,
          ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero (m : ℝ) k ≤ lam}).ncard := by
  rw [neumannFreqCounting_unitDiskOpen_eq_sum_multiplicity hlam,
    show Finset.Icc 0 ⌊lam⌋₊ = insert 0 (Finset.Icc 1 ⌊lam⌋₊) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), sphericalMultiplicity_zero, one_mul, Nat.cast_zero]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [sphericalMultiplicity_two_pos (Finset.mem_Icc.mp hm).1]

/-- **Unconditional planar unit-disk Neumann counting formula** ($\lambda \in \mathbb{R}$):
$\mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda) = \#\{k \ge 1 : j'_{0, k} \le |\lambda|\} +
2 \sum_{m = 1}^{\lfloor |\lambda| \rfloor} \#\{k \ge 1 : j'_{m, k} \le |\lambda|\}$. -/
theorem neumannFreqCounting_unitDiskOpen_eq_abs (lam : ℝ) :
    neumannFreqCounting unitDiskOpen lam =
      ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero 0 k ≤ |lam|}).ncard +
        2 * ∑ m ∈ Finset.Icc 1 ⌊|lam|⌋₊,
          ({k : ℕ | 1 ≤ k ∧ paperBesselDerivZero (m : ℝ) k ≤ |lam|}).ncard := by
  rw [← neumannFreqCounting_abs, neumannFreqCounting_unitDiskOpen_eq (abs_nonneg lam)]

/-- At frequency $\lambda = 0$, $\mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(0) = 1$. -/
@[simp, grind =]
theorem neumannFreqCounting_unitDiskOpen_zero : neumannFreqCounting unitDiskOpen 0 = 1 := by
  rw [neumannFreqCounting_unitDiskOpen_eq le_rfl, ncard_paperBesselDerivZero_zero_zero,
    Nat.floor_zero]
  simp

/-- **Planar Neumann Sher lower bound**: for every $\lambda \ge 0$,
$\mathcal{P}^{\mathrm{N}}_2(\lambda) \le \mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda)$. -/
theorem neumannLatticeCount2D_le_neumannFreqCounting_unitDiskOpen {lam : ℝ} (hlam : 0 ≤ lam) :
    neumannLatticeCount2D lam ≤ neumannFreqCounting unitDiskOpen lam := by
  rw [neumannFreqCounting_unitDiskOpen_eq hlam]
  exact neumannLatticeCount2D_le_ncard_add_two_mul_sum hlam

end SeparationOfVariablesCounting

/-! ### 4. Variational Rayleigh-Quotient Bound and Low-Frequency Neumann Pólya Lemma -/

section RayleighBoundAndLowFrequencyPolya

private def rot90LIE : Plane2 ≃ₗᵢ[ℝ] Plane2 where
  toFun x := WithLp.toLp 2 ![-x 1, x 0]
  invFun x := WithLp.toLp 2 ![x 1, -x 0]
  left_inv x := by ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp
  right_inv x := by ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp
  map_add' x y := by
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp; ring
    · simp
  map_smul' c x := by ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp
  norm_map' x := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]
private lemma setIntegral_unitDisk_eq_of_lie (T : Plane2 ≃ₗᵢ[ℝ] Plane2) (f : Plane2 → ℝ) :
    ∫ x in Metric.ball (0 : Plane2) 1, f (T x) = ∫ x in Metric.ball (0 : Plane2) 1, f x := by
  have h := T.measurePreserving.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding f
    (Metric.ball (0 : Plane2) 1)
  rwa [show T ⁻¹' Metric.ball (0 : Plane2) 1 = Metric.ball (0 : Plane2) 1 by
    ext x; simp [Metric.mem_ball, dist_zero_right]] at h
private lemma setIntegral_unitDisk_coord_eq_zero (i : Fin 2) :
    ∫ x in Metric.ball (0 : Plane2) 1, x i = 0 := by
  have h0 := setIntegral_unitDisk_eq_of_lie rot90LIE (fun x ↦ x 0)
  have h1 := setIntegral_unitDisk_eq_of_lie rot90LIE (fun x ↦ x 1)
  simp only [rot90LIE, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, integral_neg] at h0 h1
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> linarith
private lemma setIntegral_unitDisk_coord_mul_eq_zero :
    ∫ x in Metric.ball (0 : Plane2) 1, x 0 * x 1 = 0 := by
  have h := setIntegral_unitDisk_eq_of_lie rot90LIE (fun x ↦ x 0 * x 1)
  have hneg : ∫ x in Metric.ball (0 : Plane2) 1, (rot90LIE x) 0 * (rot90LIE x) 1 =
      -∫ x in Metric.ball (0 : Plane2) 1, x 0 * x 1 := by
    simp_rw [show ∀ x : Plane2, (rot90LIE x) 0 * (rot90LIE x) 1 = -(x 0 * x 1) from
      fun x ↦ by simp [rot90LIE, mul_comm]]
    exact integral_neg _
  linarith
private lemma setIntegral_unitDisk_norm_sq :
    ∫ x in Metric.ball (0 : Plane2) 1, ‖x‖ ^ 2 = volume.real (Metric.ball (0 : Plane2) 1) / 2 := by
  have hmeas : AEStronglyMeasurable (fun p : UnitCircle × ℝ ↦ p.2 ^ 2)
      ((volume : Measure Plane2).toSphere.prod Real.radialMeasure) :=
    (continuous_snd.pow 2).aestronglyMeasurable
  have heq_pol : ∫ x, (diskPolar x).2 ^ 2 ∂volume.restrict (unitDiskOpen : Set Plane2) =
      ∫ p, p.2 ^ 2 ∂((volume : Measure Plane2).toSphere.prod Real.radialMeasure) := by
    have hmap := integral_map measurable_diskPolar.aemeasurable
      (f := fun p : UnitCircle × ℝ ↦ p.2 ^ 2)
      (by rw [measurePreserving_diskPolar.map_eq]; exact hmeas)
    rw [measurePreserving_diskPolar.map_eq] at hmap; exact hmap.symm
  have hprod : ∫ p, p.2 ^ 2 ∂((volume : Measure Plane2).toSphere.prod Real.radialMeasure) =
      ((volume : Measure Plane2).toSphere.real univ) * ∫ r, r ^ 2 ∂Real.radialMeasure := by
    simpa [Measure.real] using integral_prod_mul (μ := (volume : Measure Plane2).toSphere)
      (ν := Real.radialMeasure) (f := fun _ : UnitCircle ↦ (1 : ℝ)) (g := fun r : ℝ ↦ r ^ 2)
  have hrad : ∫ r, r ^ 2 ∂Real.radialMeasure = 1 / 4 := by
    rw [Real.integral_radialMeasure_eq_intervalIntegral,
      intervalIntegral.integral_congr fun r _ ↦ show r • r ^ 2 = r ^ 3 by simp [smul_eq_mul]; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ r ^ 4 / 4)
        (fun r _ ↦ ((hasDerivAt_pow 4 r).div_const 4).congr_deriv (by ring))
        ((continuous_pow 3).intervalIntegrable 0 1)]
    norm_num
  have hsph : (volume : Measure Plane2).toSphere.real univ =
      2 * volume.real (Metric.ball (0 : Plane2) 1) := by
    rw [(volume : Measure Plane2).toSphere_real_apply_univ, finrank_euclideanSpace_fin]; simp
  calc ∫ x in Metric.ball (0 : Plane2) 1, ‖x‖ ^ 2
      = ((volume : Measure Plane2).toSphere.real univ) * ∫ r, r ^ 2 ∂Real.radialMeasure :=
        heq_pol.trans hprod
    _ = volume.real (Metric.ball (0 : Plane2) 1) / 2 := by rw [hsph, hrad]; ring
private lemma setIntegral_unitDisk_coord_sq (i : Fin 2) :
    ∫ x in Metric.ball (0 : Plane2) 1, (x i) ^ 2 =
      volume.real (Metric.ball (0 : Plane2) 1) / 4 := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Plane2) 1)) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have h01 : ∫ x in Metric.ball (0 : Plane2) 1, (x 1) ^ 2 =
      ∫ x in Metric.ball (0 : Plane2) 1, (x 0) ^ 2 := by
    have h := setIntegral_unitDisk_eq_of_lie rot90LIE (fun x ↦ (x 0) ^ 2)
    simpa only [rot90LIE, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, neg_sq] using h
  have hi (j : Fin 2) : Integrable (fun x : Plane2 ↦ (x j) ^ 2)
      (volume.restrict (Metric.ball (0 : Plane2) 1)) :=
    (((EuclideanSpace.proj j : Plane2 →L[ℝ] ℝ).continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hsum : (∫ x in Metric.ball (0 : Plane2) 1, (x 0) ^ 2) +
      (∫ x in Metric.ball (0 : Plane2) 1, (x 1) ^ 2) =
      ∫ x in Metric.ball (0 : Plane2) 1, ‖x‖ ^ 2 := by
    rw [← integral_add (hi 0) (hi 1)]
    exact integral_congr_ae (.of_forall fun _ ↦ by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs])
  rw [setIntegral_unitDisk_norm_sq, h01] at hsum
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> linarith

private lemma exists_affine_w1p_basis :
    ∃ bvec : Fin 3 → TauCeti.W1p volume unitDiskOpen 2, ∀ c : Fin 3 → ℝ,
      ‖TauCeti.W1p.value (∑ i : Fin 3, c i • bvec i)‖ ^ 2 =
        (c 0) ^ 2 * volume.real (Metric.ball (0 : Plane2) 1) +
          ((c 1) ^ 2 + (c 2) ^ 2) * (volume.real (Metric.ball (0 : Plane2) 1) / 4) ∧
      ‖TauCeti.W1p.gradient (∑ i : Fin 3, c i • bvec i)‖ ^ 2 =
        ((c 1) ^ 2 + (c 2) ^ 2) * volume.real (Metric.ball (0 : Plane2) 1) := by
  let μD := volume.restrict (unitDiskOpen : Set Plane2)
  set V : ℝ := volume.real (Metric.ball (0 : Plane2) 1)
  have : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  let u₀ : TauCeti.W1p volume unitDiskOpen 2 := TauCeti.W1p.const 1
  choose u hu_val hu_grad using fun j : Fin 2 ↦
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume)
      (Omega := unitDiskOpen) (p := 2) Metric.isBounded_ball
      (EuclideanSpace.proj j : Plane2 →L[ℝ] ℝ)
  set v₀ := TauCeti.W1p.value u₀
  let v (j : Fin 2) := TauCeti.W1p.value (u j)
  let g (j : Fin 2) := TauCeti.W1p.gradient (u j)
  have hv₀_ae : (v₀ : Plane2 → ℝ) =ᵐ[μD] fun _ ↦ (1 : ℝ) := by
    rw [show v₀ = TauCeti.W1p.value u₀ from rfl, TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 μD (1 : ℝ)
  have hμD_real : μD.real univ = V := by
    rw [Measure.real, Measure.restrict_apply_univ, coe_unitBallOpen]; rfl
  have hv₀_self : ⟪v₀, v₀⟫_ℝ = V := by
    have hc : ∫ x, v₀ x * v₀ x ∂μD = ∫ _, (1 : ℝ) ∂μD :=
      integral_congr_ae (hv₀_ae.mono fun _ h ↦ by dsimp only; rw [h, mul_one])
    rw [inner_L2_real_eq_integral, hc, integral_const, smul_eq_mul, mul_one, hμD_real]
  have hv_self (j : Fin 2) : ⟪v j, v j⟫_ℝ = V / 4 := by
    have hc : ∫ x, v j x * v j x ∂μD = ∫ x in Metric.ball (0 : Plane2) 1, (x j) ^ 2 :=
      integral_congr_ae ((hu_val j).mono fun _ h ↦ by dsimp only; rw [h]; exact (sq _).symm)
    rw [inner_L2_real_eq_integral, hc, setIntegral_unitDisk_coord_sq j]
  have hv₀_orth (j : Fin 2) : ⟪v₀, v j⟫_ℝ = 0 := by
    have hc : ∫ x, v₀ x * v j x ∂μD = ∫ x in Metric.ball (0 : Plane2) 1, x j :=
      integral_congr_ae (hv₀_ae.and (hu_val j) |>.mono fun _ ⟨h0, hj⟩ ↦ by
        dsimp only; rw [h0, hj, one_mul]; rfl)
    rw [inner_L2_real_eq_integral, hc, setIntegral_unitDisk_coord_eq_zero j]
  have hv₀_orth' (j : Fin 2) : ⟪v j, v₀⟫_ℝ = 0 := by rw [real_inner_comm, hv₀_orth]
  have hv01_orth : ⟪v 0, v 1⟫_ℝ = 0 := by
    have hc : ∫ x, v 0 x * v 1 x ∂μD = ∫ x in Metric.ball (0 : Plane2) 1, x 0 * x 1 :=
      integral_congr_ae ((hu_val 0).and (hu_val 1) |>.mono fun _ ⟨h0, h1⟩ ↦ by
        dsimp only; rw [h0, h1]; rfl)
    rw [inner_L2_real_eq_integral, hc, setIntegral_unitDisk_coord_mul_eq_zero]
  have hv10_orth : ⟪v 1, v 0⟫_ℝ = 0 := by rw [real_inner_comm, hv01_orth]
  have hd_eq (j : Fin 2) :
      (InnerProductSpace.toDual ℝ Plane2).symm (EuclideanSpace.proj j : Plane2 →L[ℝ] ℝ) =
        EuclideanSpace.single j 1 := by
    apply ext_inner_right ℝ; intro x
    rw [InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_left]; simp
  have hg_inner (i j : Fin 2) : ⟪g i, g j⟫_ℝ = if i = j then V else 0 := by
    have hc : ∫ x, ⟪g i x, g j x⟫_ℝ ∂μD =
        ∫ _, ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1⟫_ℝ ∂μD :=
      integral_congr_ae ((hu_grad i).and (hu_grad j) |>.mono fun _ ⟨hi, hj⟩ ↦ by
        dsimp only; rw [hi, hj, hd_eq, hd_eq])
    rw [L2.inner_def, hc, integral_const, smul_eq_mul, hμD_real]
    by_cases hij : i = j <;> simp [hij, EuclideanSpace.inner_single_left]
  refine ⟨![u₀, u 0, u 1], fun c ↦ ?_⟩
  have hsum : (∑ i : Fin 3, c i • (![u₀, u 0, u 1] i)) = c 0 • u₀ + c 1 • u 0 + c 2 • u 1 := by
    rw [Fin.sum_univ_three]; simp
  refine ⟨?_, ?_⟩
  · have hmap : TauCeti.W1p.value (∑ i : Fin 3, c i • (![u₀, u 0, u 1] i)) =
        c 0 • v₀ + c 1 • v 0 + c 2 • v 1 := by
      simp only [hsum, ← TauCeti.W1p.valueL_apply, map_add, map_smul]
      simp only [TauCeti.W1p.valueL_apply]; rfl
    rw [hmap, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hv₀_self, hv_self, hv₀_orth, hv₀_orth', hv01_orth, hv10_orth]; ring
  · have hmap : TauCeti.W1p.gradient (∑ i : Fin 3, c i • (![u₀, u 0, u 1] i)) =
        c 1 • g 0 + c 2 • g 1 := by
      have hg0 : TauCeti.W1p.gradient u₀ = 0 := TauCeti.W1p.gradient_const 1
      have h1 : TauCeti.W1p.gradient (c 0 • u₀ + c 1 • u 0 + c 2 • u 1) =
          c 0 • TauCeti.W1p.gradient u₀ + c 1 • g 0 + c 2 • g 1 := by
        simp only [← TauCeti.W1p.gradientL_apply, map_add, map_smul]
        simp only [TauCeti.W1p.gradientL_apply]; rfl
      rw [hsum, h1, hg0, smul_zero, zero_add]
    have hg00 : ⟪g 0, g 0⟫_ℝ = V := by simpa using hg_inner 0 0
    have hg11 : ⟪g 1, g 1⟫_ℝ = V := by simpa using hg_inner 1 1
    have hg01 : ⟪g 0, g 1⟫_ℝ = 0 := by simpa using hg_inner 0 1
    have hg10 : ⟪g 1, g 0⟫_ℝ = 0 := by simpa using hg_inner 1 0
    rw [hmap, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hg00, hg11, hg01, hg10]; ring

/-- **Variational Rayleigh-quotient test bound $\mu_2(\mathbb{D}) \le 4$**: testing
$\mathrm{span}\{1, x_0, x_1\} \subset W^{1, 2}(\mathbb{D})$ in Courant–Fischer shows that the
$0$-indexed second Neumann eigenvalue of $\mathbb{D}$ ($1$-indexed $\mu_3(\mathbb{D})$) is
$\le 4$. -/
theorem neumannEigenvalue_unitDiskOpen_two_le_four :
    TauCeti.PDE.neumannEigenvalue unitDiskOpen 2 ≤ 4 := by
  obtain ⟨bvec, hcomb⟩ := exists_affine_w1p_basis
  set V : ℝ := volume.real (Metric.ball (0 : Plane2) 1)
  have hV_pos : 0 < V := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
    Metric.isBounded_ball.measure_lt_top.ne
  have hlin : LinearIndependent ℝ bvec := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := (hcomb c).1
    rw [hc, ← TauCeti.W1p.valueL_apply, map_zero, norm_zero, zero_pow two_ne_zero] at h0
    have hsum_zero : 4 * (c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 = 0 :=
      (mul_eq_zero.mp (show (4 * (c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2) * V = 0 by linarith)
        ).resolve_right hV_pos.ne'
    intro i; match i with
    | 0 => nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
    | 1 => nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
    | 2 => nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
  let W : Submodule ℝ (TauCeti.W1p volume unitDiskOpen 2) := Submodule.span ℝ (Set.range bvec)
  have : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range bvec)
  have hdim : Module.finrank ℝ W = 2 + 1 := by rw [finrank_span_eq_card hlin, Fintype.card_fin]
  refine TauCeti.PDE.neumannEigenvalue_le_of_finrank hdim fun u hu _ ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hu
  obtain ⟨hval_sq, hgrad_sq⟩ := hcomb c
  rw [hval_sq, hgrad_sq]; nlinarith [mul_nonneg (sq_nonneg (c 0)) hV_pos.le]

/-- For every $\lambda \in \mathbb{R}$, $1 \le \mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda)$. -/
theorem one_le_neumannFreqCounting_unitDiskOpen (lam : ℝ) :
    1 ≤ neumannFreqCounting unitDiskOpen lam :=
  one_le_neumannFreqCounting (by omega) ⟨0, by simp⟩ Metric.isBounded_ball.measure_lt_top
    isCompactOperator_valueL_unitDiskOpen lam

/-- Strict-inequality witness for the planar Neumann Sher bound at $\lambda = 1 / 4$:
$\mathcal{P}^{\mathrm{N}}_2(1 / 4) = 0 < 1 \le \mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(1 / 4)$. -/
theorem neumannLatticeCount2D_lt_neumannFreqCounting_unitDiskOpen_quarter :
    neumannLatticeCount2D (1 / 4) < neumannFreqCounting unitDiskOpen (1 / 4) := by
  have hP : neumannLatticeCount2D (1 / 4) = 0 := by
    rw [neumannLatticeCount2D_eq_floor_add_two_mul_sum (by norm_num)]
    have hlt1 : (1 / 4 : ℝ) / Real.pi + 3 / 4 < 1 := by
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
        Real.two_le_pi
      linarith
    rw [Nat.floor_eq_zero.mpr (by norm_num : (1 / 4 : ℝ) < 1), Nat.floor_eq_zero.mpr hlt1]; simp
  have hN := one_le_neumannFreqCounting_unitDiskOpen (1 / 4); omega

/-- For every $\lambda \ge 2$, $3 \le \mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda)$. -/
theorem three_le_neumannFreqCounting_unitDiskOpen {lam : ℝ} (hlam : 2 ≤ lam) :
    3 ≤ neumannFreqCounting unitDiskOpen lam := by
  rw [neumannFreqCounting_def, ← TauCeti.PDE.neumannEigenvalue_le_iff (by omega) ⟨0, by simp⟩
    isCompactOperator_valueL_unitDiskOpen 2 (lam ^ 2)]
  nlinarith [neumannEigenvalue_unitDiskOpen_two_le_four]

/-- **Strict low-frequency planar Neumann Pólya inequality**: for $\lambda \in [0, \Lambda_0)$
($\Lambda_0 = 2\sqrt{3}$), $W_2(\lambda) < \mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda)$. -/
theorem neumann_polya_unitDiskOpen_strict_of_lt_Lambda0 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam < Lambda0) :
    unitBallWeylTerm 2 lam < (neumannFreqCounting unitDiskOpen lam : ℝ) := by
  rw [unitBallWeylTerm_two]; rcases lt_or_ge lam 2 with hlt2 | hge2
  · have h1 : (1 : ℝ) ≤ (neumannFreqCounting unitDiskOpen lam : ℝ) := by
      exact_mod_cast one_le_neumannFreqCounting_unitDiskOpen lam
    nlinarith
  · have h3 : (3 : ℝ) ≤ (neumannFreqCounting unitDiskOpen lam : ℝ) := by
      exact_mod_cast three_le_neumannFreqCounting_unitDiskOpen hge2
    have hL0_sq : Lambda0 ^ 2 = 12 := by
      rw [Lambda0_def, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq := sq_lt_sq₀ hlam0 (by linarith : 0 ≤ Lambda0) |>.mpr hlam; linarith

/-- **Low-frequency planar Neumann Pólya inequality**: for $\lambda \in [0, \Lambda_0]$
($\Lambda_0 = 2\sqrt{3}$), $W_2(\lambda) \le \mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda)$. -/
theorem neumann_polya_unitDiskOpen_of_le_Lambda0 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ Lambda0) :
    unitBallWeylTerm 2 lam ≤ (neumannFreqCounting unitDiskOpen lam : ℝ) := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · rw [unitBallWeylTerm_two]
    have hL : Lambda0 ^ 2 / 4 = 3 := by
      rw [Lambda0_def, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h2 : (2 : ℝ) ≤ Lambda0 := by
      rw [Lambda0_def]; linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 3)]
    have h3 : (3 : ℝ) ≤ (neumannFreqCounting unitDiskOpen Lambda0 : ℝ) := by
      exact_mod_cast three_le_neumannFreqCounting_unitDiskOpen h2
    linarith
  · exact (neumann_polya_unitDiskOpen_strict_of_lt_Lambda0 hlam0 hlt).le

end RayleighBoundAndLowFrequencyPolya

/-! ### 5. Source Discrepancy Counterexamples -/

section ErrataCounterexamples

private lemma paperBesselDerivZero_one_one_lt_four : paperBesselDerivZero 1 1 < 4 := by
  rw [paperBesselDerivZero_of_pos zero_lt_one le_rfl, Nat.sub_self]
  have h1 := Real.besselJDerivPosZero_zero_lt_besselJOrderZero_one zero_lt_one
  have h2 := Real.besselJOrderZero_lt_add_half_sub_quarter_mul_pi
    (by norm_num : (1 / 2 : ℝ) < 1) (le_rfl : 1 ≤ 1)
  push_cast at h2; linarith [Real.pi_lt_d2]

/-- Counterexample to omitting $\lambda \ge 0$ in the unit-disk Neumann Bessel-derivative zero
counting formula: $\mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(-1) > 0$. -/
theorem neumannFreqCounting_unitDiskOpen_neg_one_pos :
    0 < neumannFreqCounting unitDiskOpen (-1) :=
  one_le_neumannFreqCounting_unitDiskOpen (-1)

/-- Companion to `neumannFreqCounting_unitDiskOpen_neg_one_pos`:
$\#\{k \ge 1 : j'_{0, k} \le -1\} = 0$, so the unit-disk Neumann Bessel-derivative zero counting
formula fails without $\lambda \ge 0$. -/
theorem ncard_paperBesselDerivZero_neg_one_eq_zero :
    {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero 0 k ≤ -1}.ncard = 0 := by
  rw [show {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero 0 k ≤ -1} = ∅ from
    Set.eq_empty_of_forall_notMem fun _ ⟨hk1, hle⟩ ↦ by
      linarith [le_paperBesselDerivZero (le_refl (0 : ℝ)) hk1], Set.ncard_empty]

/-- Summing the constant pair-set cardinality
$\#\{(m, k) \in \mathbb{N}^2 : 1 \le m \wedge 1 \le k \wedge j'_{m, k} \le 4\}$ over
$1 \le m \le \lfloor 4 \rfloor_+$ strictly exceeds $\mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(4)$. -/
theorem double_m_neumann_sum_gt_neumannFreqCounting :
    neumannFreqCounting unitDiskOpen 4 <
      {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero 0 k ≤ 4}.ncard +
        2 * Finset.sum (Finset.Icc 1 (Nat.floor (4 : ℝ)))
          (Function.const ℕ
            {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ paperBesselDerivZero (p.1 : ℝ) p.2 ≤ 4}.ncard) := by
  rw [neumannFreqCounting_unitDiskOpen_eq (by norm_num : (0 : ℝ) ≤ 4)]
  let Pset : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ paperBesselDerivZero (p.1 : ℝ) p.2 ≤ 4}
  have hshell_fin (m : ℕ) : {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero (m : ℝ) k ≤ 4}.Finite :=
    ((finite_diniBesselOrderRoot_le m 4).image (· + 1)).subset fun k ⟨hk1, hle⟩ ↦ ⟨k - 1, by
      change Real.diniBesselOrderRoot (m : ℝ) (k - 1) ≤ 4
      rwa [← paperBesselDerivZero_succ_eq_diniBesselOrderRoot, Nat.sub_add_cancel hk1],
      Nat.sub_add_cancel hk1⟩
  have hP_fin : Pset.Finite :=
    ((Finset.finite_toSet (Finset.Icc 1 4)).biUnion fun m _ ↦
      (Set.finite_singleton m).prod (hshell_fin m)).subset fun ⟨m, k⟩ ⟨hm1, hk1, hle⟩ ↦ by
      have hm4 : (m : ℝ) ≤ 4 := (le_paperBesselDerivZero (Nat.cast_nonneg m) hk1).trans hle
      exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hm1, by exact_mod_cast hm4⟩) ⟨rfl, hk1, hle⟩
  have hP_pos : 0 < Pset.ncard := (Set.ncard_pos hP_fin).mpr
    ⟨(1, 1), le_rfl, le_rfl, by simpa using paperBesselDerivZero_one_one_lt_four.le⟩
  have hfl : Nat.floor (4 : ℝ) = 4 := by norm_num
  have hrhs : Finset.sum (Finset.Icc 1 (Nat.floor (4 : ℝ))) (Function.const ℕ Pset.ncard) =
      4 * Pset.ncard := by
    rw [hfl]; change ∑ _ ∈ Finset.Icc 1 4, Pset.ncard = 4 * Pset.ncard
    rw [Finset.sum_const, show (Finset.Icc 1 4).card = 4 by decide, smul_eq_mul]
  have hshell_le (m : ℕ) (hm : 1 ≤ m) :
      {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero (m : ℝ) k ≤ 4}.ncard ≤ Pset.ncard := by
    have hinj : Function.Injective (fun k : ℕ ↦ (m, k)) := fun _ _ h ↦ (Prod.mk.inj h).2
    rw [← Set.ncard_image_of_injective _ hinj]
    exact Set.ncard_le_ncard (fun _ ⟨k, ⟨hk1, hle⟩, hmk⟩ ↦ hmk ▸ ⟨hm, hk1, hle⟩) hP_fin
  have hshell4 : {k : ℕ | 1 ≤ k ∧ paperBesselDerivZero ((4 : ℕ) : ℝ) k ≤ 4}.ncard = 0 :=
    ncard_paperBesselDerivZero_eq_zero_of_le_of_pos (by positivity) (by norm_num)
  rw [hrhs, hfl, show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  have := hshell_le 1 (by omega); have := hshell_le 2 (by omega); have := hshell_le 3 (by omega)
  rw [hshell4]; omega

end ErrataCounterexamples

end Papers.arxiv_2203_07696

end
