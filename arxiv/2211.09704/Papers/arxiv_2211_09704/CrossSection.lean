module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Regions exhibiting
   stationary values of average cross section", arXiv:2211.09704 (v1),
   https://arxiv.org/abs/2211.09704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09704.Defs
public import TauCeti.Geometry.Sphere.LinearIsometry

import PaperLib.Geometry.Convex.Tomography.SphericalAverage
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Average Cross-Sectional Thickness and Integral Geometry

Formalization of Section 3 (Eqs. 3.1--3.14), Eq. (1.4), and Eq. (4.1) of `arXiv:2211.09704v1`
(*Regions exhibiting stationary values of average cross section* by Kyeong Min Kim): equivalence
between $O(n)$-averaged $m$-plane slice volumes, the radial kernel integral (Eq. 3.13), and the
star-shaped boundary integral (Eq. 3.3); star-shaped volume (Eq. 4.1) and moment/centroid
(Eq. 1.4); homogeneity, $O(n)$ invariance, ball evaluations, and Eqs. (3.1), (3.2), (3.4); 3D
axis-averaged derivations (Eqs. 3.5--3.11); and the repaired $(m-1)$-frame formula with unit-ball
counterexample (Eq. 3.12).

## Main declarations

* `Papers.«arxiv-2211.09704».map_smul_inv_orthogonalGroupMeasure_unitSphereEquiv`,
  `Papers.«arxiv-2211.09704».avgCrossSectionENNReal_eq_lintegral_norm_rpow`,
  `Papers.«arxiv-2211.09704».integrableOn_norm_rpow_neg_codim_of_isBounded`,
  `Papers.«arxiv-2211.09704».avgCrossSection_eq_radialKernelThickness`.
* `Papers.«arxiv-2211.09704».radialKernelThickness_starSetOfSphereFun_eq_starThickness`,
  `Papers.«arxiv-2211.09704».avgCrossSection_starSetOfSphereFun_eq_starThickness`,
  `Papers.«arxiv-2211.09704».volume_real_starSetOfSphereFun`,
  `Papers.«arxiv-2211.09704».regionMoment_starSetOfSphereFun`,
  `Papers.«arxiv-2211.09704».centroid_starSetOfSphereFun`.
* `Papers.«arxiv-2211.09704».starThickness_const_mul`,
  `Papers.«arxiv-2211.09704».avgCrossSection_smul`,
  `Papers.«arxiv-2211.09704».avgCrossSection_image_linearIsometryEquiv`,
  `Papers.«arxiv-2211.09704».avgCrossSection_ball`,
  `Papers.«arxiv-2211.09704».avgCrossSection_closedBall`,
  `Papers.«arxiv-2211.09704».starThickness_one_two`,
  `Papers.«arxiv-2211.09704».starThickness_one_three`,
  `Papers.«arxiv-2211.09704».starThickness_two_three`.
* `Papers.«arxiv-2211.09704».axisAvgCrossSection3D`,
  `Papers.«arxiv-2211.09704».integral_inv_sqrt_one_sub_inner_sq_fin_three`,
  `Papers.«arxiv-2211.09704».integral_axisAvgCrossSection3D_eq_starThickness`,
  `Papers.«arxiv-2211.09704».frameAvgCrossSection`,
  `Papers.«arxiv-2211.09704».erratum_eq312_unnormalized_counterexample`.

## Source correspondence

* `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex`, Eq. (1.4), Section 3 Eqs.
  (3.1)--(3.14), and Eq. (4.1) (`arXiv:2211.09704v1`).

## Formalization notes

* Equation (3.12) omits $\frac{2}{m S_{n-m}}$; `frameAvgCrossSection` supplies the sharp prefactor
  and `erratum_eq312_unnormalized_counterexample` proves the discrepancy on $\overline{B}(0, 1)
  \subset \mathbb{R}^3$. See `Papers/arxiv-2211.09704/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_09704

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Pointwise

local notation "EFin " n:arg => EuclideanSpace ℝ (Fin n)
local notation "SFin " n:arg => sphere (0 : EuclideanSpace ℝ (Fin n)) 1
local notation "OFin " n:arg => Matrix.orthogonalGroup (Fin n) ℝ
local notation "σFin " n:arg => Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))
local notation "toLIE" => Matrix.UnitaryGroup.toLinearIsometryEquiv

/-! ### 1. Sphere orbit pushforward and integral-geometric radial kernel equivalence -/

private lemma nontrivial_eFin {k : ℕ} (hk : 1 ≤ k) : Nontrivial (EFin k) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩; infer_instance

private lemma continuous_orthoAction (n : ℕ) :
    Continuous (fun p : OFin n × SFin n ↦ (toLIE p.1).unitSphereEquiv p.2) := by
  refine Continuous.subtype_mk (((PiLp.continuous_toLp 2 _).comp
    ((continuous_subtype_val.comp continuous_fst).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp continuous_snd)))).congr fun p ↦ ?_) _
  change WithLp.toLp 2 ((p.1 : Matrix (Fin n) (Fin n) ℝ).mulVec (WithLp.ofLp p.2.1)) = _
  simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

private lemma isMulRightInvariant_orthoMeasure (n : ℕ) :
    (TauCeti.orthogonalGroupMeasure n).IsMulRightInvariant := ⟨fun h ↦ by
  set μ := TauCeti.orthogonalGroupMeasure n; set ν := μ.map (· * h)
  have : ν.IsMulLeftInvariant := ⟨fun g ↦ by
    dsimp only [ν]; rw [Measure.map_map (by fun_prop) (by fun_prop),
      show (g * ·) ∘ (· * h) = (· * h) ∘ (g * ·) by ext x; simp [mul_assoc],
      ← Measure.map_map (by fun_prop) (by fun_prop), map_mul_left_eq_self]⟩
  have hsmul := Measure.isMulInvariant_eq_smul_of_compactSpace ν μ
  have hEq : μ univ = (Measure.haarScalarFactor ν μ : ℝ≥0∞) * μ univ := by
    have h1 := congrArg (fun m : Measure _ ↦ m univ) hsmul
    rw [Measure.map_apply (by fun_prop : Measurable (· * h)) .univ, preimage_univ, smul_apply,
      ENNReal.smul_def, smul_eq_mul] at h1; exact h1
  have hfac : Measure.haarScalarFactor ν μ = 1 := ENNReal.coe_eq_one.mp <|
    (ENNReal.mul_left_inj (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))
      (measure_ne_top μ univ)).mp (by rw [one_mul]; exact hEq.symm)
  rw [hsmul, hfac, one_smul]⟩

private lemma map_orthoMeasure_unitSphere (d : ℕ) (w : SFin (d + 1)) :
    (TauCeti.orthogonalGroupMeasure (d + 1)).map (fun g ↦ (toLIE g).unitSphereEquiv w) =
      TauCeti.orthogonalGroupMeasure d univ • σFin (d + 1) := by
  obtain ⟨h, hh⟩ := TauCeti.orthogonalGroupLastColumn_surjective d w
  have hcomp : (fun g : OFin (d + 1) ↦ (toLIE g).unitSphereEquiv w) =
      TauCeti.orthogonalGroupLastColumn d ∘ (· * h) := funext fun g ↦ Subtype.ext <| by
    simp only [Function.comp_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      TauCeti.coe_orthogonalGroupLastColumn, Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
    congr 1; exact (congrArg Subtype.val hh).symm.trans (TauCeti.coe_orthogonalGroupLastColumn d h)
  have := isMulRightInvariant_orthoMeasure (d + 1)
  rw [hcomp, ← Measure.map_map (TauCeti.continuous_orthogonalGroupLastColumn d).measurable
    (by fun_prop : Measurable (· * h)),
    map_mul_right_eq_self (TauCeti.orthogonalGroupMeasure (d + 1)) h,
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure d]

private lemma orthoMeasure_univ_ne_zero (n : ℕ) : TauCeti.orthogonalGroupMeasure n univ ≠ 0 := by
  have hpos := TauCeti.orthogonalGroupVolume_pos n
  rw [TauCeti.orthogonalGroupVolume_def, measureReal_def] at hpos
  exact (ENNReal.toReal_pos_iff.mp hpos).1.ne'

private lemma σFin_univ_eq_ofReal {k : ℕ} (hk : 1 ≤ k) :
    (σFin k) univ = ENNReal.ofReal (TauCeti.roundSphereVolume (k - 1)) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [Nat.add_sub_cancel, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, Nat.cast_add, Nat.cast_one]

/-- Surface-to-volume identity $S_{m-1} = m V_m$ relating unit sphere surface measure and unit
ball volume for $m \ge 1$. -/
theorem roundSphereVolume_sub_one_eq_mul_unitBallVolume {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.roundSphereVolume (m - 1) = (m : ℝ) * EuclideanSpace.unitBallVolume m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [Nat.add_sub_cancel, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    EuclideanSpace.unitBallVolume_def, Nat.cast_add, Nat.cast_one,
    Real.Gamma_add_one (by positivity : (((k : ℝ) + 1) / 2) ≠ 0)]
  have := Real.Gamma_pos_of_pos (by positivity : 0 < ((k : ℝ) + 1) / 2); field_simp

/-- Pushing forward the normalized Haar probability measure on $O(n)$ along $g \mapsto g \cdot w$
for any $w \in S^{n-1}$ yields the normalized uniform surface measure on $S^{n-1}$. -/
theorem map_smul_inv_orthogonalGroupMeasure_unitSphereEquiv {n : ℕ} [NeZero n] (w : SFin n) :
    ((TauCeti.orthogonalGroupMeasure n univ)⁻¹ • TauCeti.orthogonalGroupMeasure n).map
      (fun g ↦ (toLIE g).unitSphereEquiv w) = ((σFin n) univ)⁻¹ • σFin n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hm : Measurable (fun g : OFin (d + 1) ↦ (toLIE g).unitSphereEquiv w) :=
    ((continuous_orthoAction (d + 1)).comp (continuous_id.prodMk continuous_const)).measurable
  ext s hs
  rw [Measure.map_apply hm hs, smul_apply, smul_apply, ← Measure.map_apply hm hs,
    map_orthoMeasure_unitSphere d w, smul_apply, TauCeti.orthogonalGroupMeasure_univ_succ d,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inl (measure_ne_top _ _)), mul_assoc,
    ← mul_assoc (TauCeti.orthogonalGroupMeasure d univ)⁻¹,
    ENNReal.inv_mul_cancel (orthoMeasure_univ_ne_zero d) (measure_ne_top _ _), one_mul]

/-- Extended-nonnegative Tonelli identity equating the $O(n)$-averaged $m$-plane slice measure of
a measurable set $\Omega \subseteq \mathbb{R}^n$ ($1 \le m \le n$) with
$\frac{m V_m}{S_{n-1}} \int_\Omega \|x\|^{-(n-m)} \, dx$. -/
theorem avgCrossSectionENNReal_eq_lintegral_norm_rpow {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω) :
    avgCrossSectionENNReal m n hmn Ω =
      ENNReal.ofReal ((m : ℝ) * EuclideanSpace.unitBallVolume m /
        TauCeti.roundSphereVolume (n - 1)) *
        ∫⁻ x in Ω, ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) - (m : ℝ)))) := by
  have hn : 1 ≤ n := hm.trans hmn
  have : NeZero n := ⟨by omega⟩
  have := nontrivial_eFin hm; have := nontrivial_eFin hn
  let Ψ : SFin n → ℝ≥0∞ := fun u ↦ ∫⁻ r, ENNReal.ofReal (r ^ (m - 1)) *
    Ω.indicator 1 (r • (u : EFin n)) ∂(volume.restrict (Ioi (0 : ℝ)))
  have hΨ_meas : Measurable Ψ := Measurable.lintegral_prod_right' <|
    (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
      ((measurable_const.indicator hΩ).comp
        (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable)
  have hslice (g : OFin n) : (volume : Measure (EFin m)) (orthogonalSliceEmbed hmn g ⁻¹' Ω) =
      ∫⁻ v : SFin m, Ψ ((toLIE g).unitSphereEquiv ((coordInclusion hmn).unitSphereMap v))
        ∂σFin m := by
    have hg_m : MeasurableSet (orthogonalSliceEmbed hmn g ⁻¹' Ω) :=
      (orthogonalSliceEmbed hmn g).continuous.measurable hΩ
    rw [← lintegral_indicator_one hg_m, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (f := (orthogonalSliceEmbed hmn g ⁻¹' Ω).indicator 1) (measurable_const.indicator hg_m),
      finrank_euclideanSpace_fin]
    refine lintegral_congr fun v ↦ setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    congr 1
    have hmap_eq : orthogonalSliceEmbed hmn g (r • (v : EFin m)) =
        r • ((toLIE g).unitSphereEquiv ((coordInclusion hmn).unitSphereMap v) : EFin n) := by
      rw [map_smul, orthogonalSliceEmbed_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        LinearIsometry.coe_unitSphereMap_apply]
    by_cases h : orthogonalSliceEmbed hmn g (r • (v : EFin m)) ∈ Ω
    · rw [indicator_of_mem (mem_preimage.mpr h), ← hmap_eq, indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (h ∘ mem_preimage.mp), ← hmap_eq, indicator_of_notMem h]
  have hact_meas : Measurable (fun p : OFin n × SFin m ↦
      Ψ ((toLIE p.1).unitSphereEquiv ((coordInclusion hmn).unitSphereMap p.2))) :=
    hΨ_meas.comp ((continuous_orthoAction n).comp (continuous_fst.prodMk
      ((coordInclusion hmn).continuous_unitSphereMap.comp continuous_snd))).measurable
  rw [avgCrossSectionENNReal_def]; simp_rw [hslice]
  rw [lintegral_lintegral_swap hact_meas.aemeasurable,
    ← lintegral_const_mul'' _ hact_meas.lintegral_prod_left'.aemeasurable]
  have horbit (v : SFin m) : (TauCeti.orthogonalGroupMeasure n univ)⁻¹ *
      ∫⁻ g, Ψ ((toLIE g).unitSphereEquiv ((coordInclusion hmn).unitSphereMap v))
        ∂TauCeti.orthogonalGroupMeasure n = ((σFin n) univ)⁻¹ * ∫⁻ u, Ψ u ∂σFin n := by
    let w := (coordInclusion hmn).unitSphereMap v
    have hm_v : Measurable (fun g : OFin n ↦ (toLIE g).unitSphereEquiv w) :=
      ((continuous_orthoAction n).comp (continuous_id.prodMk continuous_const)).measurable
    have h1 := lintegral_smul_measure (μ := TauCeti.orthogonalGroupMeasure n)
      (TauCeti.orthogonalGroupMeasure n univ)⁻¹ (fun g ↦ Ψ ((toLIE g).unitSphereEquiv w))
    have h2 := lintegral_smul_measure (μ := σFin n) ((σFin n) univ)⁻¹ Ψ
    rw [smul_eq_mul] at h1 h2
    rw [← h1, ← lintegral_map hΨ_meas hm_v, map_smul_inv_orthogonalGroupMeasure_unitSphereEquiv w,
      h2]
  rw [lintegral_congr horbit, lintegral_const]
  have hpolar : ∫⁻ u, Ψ u ∂σFin n = ∫⁻ x in Ω, ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) - (m : ℝ)))) := by
    have hf_m : Measurable (Ω.indicator fun x : EFin n ↦
        ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) - (m : ℝ))))) :=
      (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)).indicator hΩ
    rw [← lintegral_indicator hΩ, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf_m,
      finrank_euclideanSpace_fin]
    refine lintegral_congr fun u ↦ setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hu : ‖(u : EFin n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hpow : r ^ (m - 1) = r ^ (n - 1) * r ^ (-((n : ℝ) - (m : ℝ))) := by
      rw [← Real.rpow_natCast r (m - 1), ← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr]
      congr 1; rw [Nat.cast_sub hm, Nat.cast_sub hn, Nat.cast_one]; ring
    by_cases hmem : r • (u : EFin n) ∈ Ω
    · simp only [indicator_of_mem hmem, Pi.one_apply, mul_one, norm_smul,
        Real.norm_of_nonneg hr.le, hu, ← ENNReal.ofReal_mul (pow_nonneg hr.le _), hpow]
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, mul_zero, mul_zero]
  rw [hpolar, σFin_univ_eq_ofReal hm, σFin_univ_eq_ofReal hn,
    roundSphereVolume_sub_one_eq_mul_unitBallVolume hm,
    mul_comm ((ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1)))⁻¹), mul_assoc,
    ← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos (TauCeti.roundSphereVolume_pos (n - 1)),
    mul_comm]

/-- Automatic integrability of $\|x\|^{-(n-m)}$ on bounded $\Omega \subseteq \mathbb{R}^n$
($1 \le m \le n$). -/
theorem integrableOn_norm_rpow_neg_codim_of_isBounded {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {Ω : Set (EFin n)} (hΩ : Bornology.IsBounded Ω) :
    IntegrableOn (fun x : EFin n ↦ ‖x‖ ^ (-((n : ℝ) - (m : ℝ)))) Ω volume := by
  have hn : 1 ≤ n := hm.trans hmn; have := nontrivial_eFin hn
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_ball (0 : EFin n)
  refine IntegrableOn.mono_set ?_ (hR₀.trans (ball_subset_ball (le_max_left R₀ 1)))
  have hrad : IntegrableOn (fun y : ℝ ↦ y ^ (Module.finrank ℝ (EFin n) - 1) •
      y ^ (-((n : ℝ) - (m : ℝ)))) (Ioo 0 (max R₀ 1)) volume := by
    rw [finrank_euclideanSpace_fin]
    refine (((continuous_pow (m - 1)).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    dsimp only; rw [smul_eq_mul, ← Real.rpow_natCast y (m - 1), ← Real.rpow_natCast y (n - 1),
      ← Real.rpow_add hy.1]; congr 1; rw [Nat.cast_sub hm, Nat.cast_sub hn, Nat.cast_one]; ring
  simpa only [sub_zero] using (TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume)
    (c := (0 : EFin n)) (r := max R₀ 1) (f := fun y : ℝ ↦ y ^ (-((n : ℝ) - (m : ℝ))))).mpr hrad

/-- Real-valued radial kernel representation of the average $m$-dimensional cross-section of a
measurable region $\Omega \subseteq \mathbb{R}^n$ ($1 \le m \le n$) on which $\|x\|^{-(n-m)}$ is
integrable. -/
theorem avgCrossSection_eq_radialKernelThickness {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω)
    (hint : IntegrableOn (fun x : EFin n ↦ ‖x‖ ^ (-((n : ℝ) - (m : ℝ)))) Ω volume) :
    avgCrossSection m n hmn Ω = radialKernelThickness m n Ω := by
  have hc : 0 ≤ (m : ℝ) * EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1) := by
    have := TauCeti.roundSphereVolume_pos (n - 1); have := unitBallVolume_nonneg m; positivity
  rw [avgCrossSection_def, avgCrossSectionENNReal_eq_lintegral_norm_rpow hm hmn hΩ,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, radialKernelThickness_def,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg x) _) hint.aestronglyMeasurable]

/-- Bounded-set specialization of `avgCrossSection_eq_radialKernelThickness` ($1 \le m \le n$). -/
theorem avgCrossSection_eq_radialKernelThickness_of_isBounded {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω) :
    avgCrossSection m n hmn Ω = radialKernelThickness m n Ω :=
  avgCrossSection_eq_radialKernelThickness hm hmn hΩ
    (integrableOn_norm_rpow_neg_codim_of_isBounded hm hmn hbdd)

/-! ### 2. Star-shaped boundary integral formulas: thickness, volume, moment, and centroid -/

/-- For continuous nonnegative $f : S^{n-1} \to \mathbb{R}$, `Convex.starSetOfSphereFun f` is
compact. -/
theorem isCompact_starSetOfSphereFun {n : ℕ} {f : SFin n → ℝ} (hf_cont : Continuous f)
    (hf : ∀ u, 0 ≤ f u) : IsCompact (Convex.starSetOfSphereFun f) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  have hsub : Convex.starSetOfSphereFun f ⊆ closedBall (0 : EFin n) (max C 0) := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]; by_cases hx0 : x = 0; · simp [hx0]
    exact ((mem_starSetOfSphereFun_of_ne_zero hx0).mp hx).trans
      ((le_abs_self _).trans ((hC _ (mem_univ _)).trans (le_max_left C 0)))
  refine (isCompact_closedBall (0 : EFin n) (max C 0)).of_isClosed_subset ?_ hsub
  rw [← isOpen_compl_iff]
  let U : Set ({0}ᶜ : Set (EFin n)) := {y | f (radialDir y.1 y.2) < ‖y.1‖}
  have hrad_cont : Continuous (fun y : ({0}ᶜ : Set (EFin n)) ↦ radialDir y.1 y.2) := by
    have hc : Continuous (fun y : ({0}ᶜ : Set (EFin n)) ↦ ‖y.1‖⁻¹ • y.1) :=
      (continuous_subtype_val.norm.inv₀ fun y ↦ norm_ne_zero_iff.mpr y.2).smul
        continuous_subtype_val
    exact Topology.IsInducing.subtypeVal.continuous_iff.mpr
      (hc.congr fun y ↦ (coe_radialDir y.1 y.2).symm)
  have hcompl : (Convex.starSetOfSphereFun f)ᶜ = Subtype.val '' U := by
    ext x; constructor
    · intro hx; have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ Convex.zero_mem_starSetOfSphereFun hf)
      exact ⟨⟨x, hx0⟩, not_le.mp (mt (mem_starSetOfSphereFun_of_ne_zero hx0).mpr hx), rfl⟩
    · rintro ⟨⟨y, hy0⟩, hyU, rfl⟩ hy_mem
      exact hyU.not_ge ((mem_starSetOfSphereFun_of_ne_zero hy0).mp hy_mem)
  rw [hcompl]; exact isOpen_compl_singleton.isOpenMap_subtype_val U
    (isOpen_lt (hf_cont.comp hrad_cont) continuous_subtype_val.norm)

/-- Polar reduction of `radialKernelThickness` on the star-shaped region associated with a
continuous nonnegative radial profile $f : S^{n-1} \to \mathbb{R}$ ($1 \le m \le n$) to
`starThickness m n f`. -/
theorem radialKernelThickness_starSetOfSphereFun_eq_starThickness {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {f : SFin n → ℝ} (hf_cont : Continuous f) (hf : ∀ u, 0 ≤ f u) :
    radialKernelThickness m n (Convex.starSetOfSphereFun f) = starThickness m n f := by
  have hn : 1 ≤ n := hm.trans hmn; have := nontrivial_eFin hn
  set Ω := Convex.starSetOfSphereFun f
  have hcomp : IsCompact Ω := isCompact_starSetOfSphereFun hf_cont hf
  have hint := (integrableOn_norm_rpow_neg_codim_of_isBounded hm hmn
    hcomp.isBounded).integrable_indicator hcomp.measurableSet
  rw [radialKernelThickness_def, ← integral_indicator hcomp.measurableSet,
    TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint, finrank_euclideanSpace_fin]
  have hray (u : SFin n) : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • Ω.indicator
      (fun x : EFin n ↦ ‖x‖ ^ (-((n : ℝ) - (m : ℝ)))) (r • (u : EFin n)) = f u ^ m / (m : ℝ) := by
    have hu : ‖(u : EFin n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hcongr (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : r ^ (n - 1) • Ω.indicator
        (fun x : EFin n ↦ ‖x‖ ^ (-((n : ℝ) - (m : ℝ)))) (r • (u : EFin n)) =
        (Iic (f u)).indicator (fun r : ℝ ↦ r ^ (m - 1)) r := by
      have hr_pos : 0 < r := hr
      have hiff := smul_mem_starSetOfSphereFun_iff (f := f) hr_pos u; rw [smul_eq_mul]
      by_cases hmem : r • (u : EFin n) ∈ Ω
      · rw [indicator_of_mem hmem, indicator_of_mem (hiff.mp hmem : r ∈ Iic (f u)), norm_smul,
          Real.norm_of_nonneg hr_pos.le, hu, mul_one, ← Real.rpow_natCast r (n - 1),
          ← Real.rpow_natCast r (m - 1), ← Real.rpow_add hr_pos]; congr 1
        rw [Nat.cast_sub hm, Nat.cast_sub hn, Nat.cast_one]; ring
      · rw [indicator_of_notMem hmem, indicator_of_notMem (fun h ↦ hmem (hiff.mpr h)), mul_zero]
    have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Iic,
      Ioi_inter_Iic, ← intervalIntegral.integral_of_le (hf u), integral_pow, hm_sub,
      show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast hm_sub,
      zero_pow (by omega : m ≠ 0), sub_zero]
  simp_rw [hray, div_eq_inv_mul (f _ ^ m), integral_const_mul]; rw [starThickness_def]
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp

/-- Spherical boundary integral formula equating the average $m$-dimensional cross-section of the
star-shaped region of a continuous nonnegative profile $f : S^{n-1} \to \mathbb{R}$
($1 \le m \le n$) with `starThickness m n f`. -/
theorem avgCrossSection_starSetOfSphereFun_eq_starThickness {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {f : SFin n → ℝ} (hf_cont : Continuous f) (hf : ∀ u, 0 ≤ f u) :
    avgCrossSection m n hmn (Convex.starSetOfSphereFun f) = starThickness m n f := by
  have hcomp := isCompact_starSetOfSphereFun hf_cont hf
  rw [avgCrossSection_eq_radialKernelThickness_of_isBounded hm hmn hcomp.measurableSet
      hcomp.isBounded, radialKernelThickness_starSetOfSphereFun_eq_starThickness hm hmn hf_cont hf]

/-- Polar volume formula $\mathrm{vol}_n(\Omega_f) = \frac{1}{n} \int_{S^{n-1}} f(u)^n \,
d\sigma_{n-1}(u)$ for the star-shaped region of a continuous nonnegative profile
$f : S^{n-1} \to \mathbb{R}$ ($n \ge 1$). -/
theorem volume_real_starSetOfSphereFun {n : ℕ} (hn : 1 ≤ n) {f : SFin n → ℝ}
    (hf_cont : Continuous f) (hf : ∀ u, 0 ≤ f u) :
    volume.real (Convex.starSetOfSphereFun f) = (1 / (n : ℝ)) * ∫ u, f u ^ n ∂σFin n := by
  have : NeZero n := ⟨by omega⟩
  rw [Convex.volume_real_starBody_eq_one_div_mul_integral_radialFun_pow
    (isCompact_starSetOfSphereFun hf_cont hf) (starConvex_starSetOfSphereFun hf), one_div]
  congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [Convex.radialFun_starSetOfSphereFun hf u]

/-- Polar first-moment formula $M(\Omega_f) = \int_{S^{n-1}} \frac{f(u)^{n+1}}{n+1} u \,
d\sigma_{n-1}(u)$ for the star-shaped region of a continuous nonnegative profile
$f : S^{n-1} \to \mathbb{R}$ ($n \ge 1$). -/
theorem regionMoment_starSetOfSphereFun {n : ℕ} (hn : 1 ≤ n) {f : SFin n → ℝ}
    (hf_cont : Continuous f) (hf : ∀ u, 0 ≤ f u) :
    regionMoment (Convex.starSetOfSphereFun f) =
      ∫ u, (f u ^ (n + 1) / ((n : ℝ) + 1)) • (u : EFin n) ∂σFin n := by
  have := nontrivial_eFin hn; set Ω := Convex.starSetOfSphereFun f
  have hcomp : IsCompact Ω := isCompact_starSetOfSphereFun hf_cont hf
  have hint : Integrable (Ω.indicator fun x : EFin n ↦ x) volume :=
    (continuousOn_id.integrableOn_compact hcomp).integrable_indicator hcomp.measurableSet
  rw [regionMoment_def, ← integral_indicator hcomp.measurableSet,
    TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint, finrank_euclideanSpace_fin]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
  have hcongr (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ (n - 1) • Ω.indicator (fun x : EFin n ↦ x) (r • (u : EFin n)) =
        (Iic (f u)).indicator (fun r : ℝ ↦ (r ^ n) • (u : EFin n)) r := by
    have hr_pos : 0 < r := hr; have hiff := smul_mem_starSetOfSphereFun_iff (f := f) hr_pos u
    by_cases hmem : r • (u : EFin n) ∈ Ω
    · rw [indicator_of_mem hmem, indicator_of_mem (hiff.mp hmem : r ∈ Iic (f u)),
        smul_smul, ← pow_succ, Nat.sub_add_cancel hn]
    · rw [indicator_of_notMem hmem, indicator_of_notMem (fun h ↦ hmem (hiff.mpr h)), smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, ← intervalIntegral.integral_of_le (hf u), intervalIntegral.integral_smul_const,
    integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]

/-- Scalar axial moment of a star-shaped region along $e \in \mathbb{R}^n$. -/
theorem axialMoment_starSetOfSphereFun {n : ℕ} (hn : 1 ≤ n) (e : EFin n) {f : SFin n → ℝ}
    (hf_cont : Continuous f) (hf : ∀ u, 0 ≤ f u) :
    axialMoment e (Convex.starSetOfSphereFun f) =
      ∫ u, (f u ^ (n + 1) / ((n : ℝ) + 1)) * ⟪e, (u : EFin n)⟫ ∂σFin n := by
  have hg_int : Integrable (fun u : SFin n ↦ (f u ^ (n + 1) / ((n : ℝ) + 1)) • (u : EFin n))
      (σFin n) := (((hf_cont.pow (n + 1)).div_const _).smul
    continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [axialMoment_apply, regionMoment_starSetOfSphereFun hn hf_cont hf]
  simpa only [innerSL_apply_apply, real_inner_smul_right] using
    ((innerSL ℝ e).integral_comp_comm hg_int).symm

/-- Coordinatewise centroid formula for the star-shaped region of a continuous nonnegative profile
$f : S^{n-1} \to \mathbb{R}$ ($n \ge 1$). -/
theorem centroid_starSetOfSphereFun {n : ℕ} (hn : 1 ≤ n) {f : SFin n → ℝ}
    (hf_cont : Continuous f) (hf : ∀ u, 0 ≤ f u) (i : Fin n) :
    Convex.centroid (Convex.starSetOfSphereFun f) i =
      (volume.real (Convex.starSetOfSphereFun f))⁻¹ *
        ∫ u, (f u ^ (n + 1) / ((n : ℝ) + 1)) * (u : EFin n) i ∂σFin n := by
  rw [centroid_eq_inv_volume_smul_regionMoment, PiLp.smul_apply, smul_eq_mul]; congr 1
  have hsingle (x : EFin n) : x i = ⟪(EuclideanSpace.single i 1 : EFin n), x⟫ := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [hsingle, ← axialMoment_apply, axialMoment_starSetOfSphereFun hn _ hf_cont hf]
  simp_rw [← hsingle]

/-! ### 3. Characterizing properties and low-dimensional coordinate specializations -/

/-- Degree-$m$ homogeneity of `starThickness`. -/
theorem starThickness_const_mul (m n : ℕ) (c : ℝ) (f : SFin n → ℝ) :
    starThickness m n (fun u ↦ c * f u) = c ^ m * starThickness m n f := by
  rw [starThickness_def, starThickness_def]; simp_rw [mul_pow, integral_const_mul]; ring

/-- Degree-$m$ homogeneity of `avgCrossSection` for $c \ge 0$ and $1 \le m \le n$. -/
theorem avgCrossSection_smul {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (Ω : Set (EFin n)) : avgCrossSection m n hmn (c • Ω) = c ^ m * avgCrossSection m n hmn Ω := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_pow (by omega : m ≠ 0), zero_mul]
    rcases Ω.eq_empty_or_nonempty with rfl | hne
    · rw [smul_set_empty, avgCrossSection_def, avgCrossSectionENNReal_def]; simp
    · rw [zero_smul_set hne, ← singleton_zero, avgCrossSection_def, avgCrossSectionENNReal_def]
      have := nontrivial_eFin hm
      have hpre (g : OFin n) : orthogonalSliceEmbed hmn g ⁻¹' ({0} : Set (EFin n)) = {0} := by
        ext y; rw [mem_preimage, mem_singleton_iff, mem_singleton_iff,
          ← (orthogonalSliceEmbed hmn g).map_zero]
        exact (orthogonalSliceEmbed hmn g).injective.eq_iff
      simp_rw [hpre]; simp
  · rw [avgCrossSection_def, avgCrossSection_def, avgCrossSectionENNReal_def,
      avgCrossSectionENNReal_def]
    have hpre (g : OFin n) :
        orthogonalSliceEmbed hmn g ⁻¹' (c • Ω) = c • (orthogonalSliceEmbed hmn g ⁻¹' Ω) := by
      ext y; constructor
      · rintro ⟨x, hx, hxy⟩; refine ⟨c⁻¹ • y, ?_, smul_inv_smul₀ hc_pos.ne' y⟩
        change orthogonalSliceEmbed hmn g (c⁻¹ • y) ∈ Ω
        rw [map_smul, ← hxy, inv_smul_smul₀ hc_pos.ne']; exact hx
      · rintro ⟨z, hz, rfl⟩; exact ⟨orthogonalSliceEmbed hmn g z, hz, (map_smul _ c z).symm⟩
    simp_rw [hpre, Measure.addHaar_smul volume c (orthogonalSliceEmbed hmn _ ⁻¹' Ω),
      finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg hc_pos.le m)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      mul_comm _ (ENNReal.ofReal (c ^ m)), mul_assoc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hc_pos.le m)]

/-- $O(n)$ isometric invariance of `avgCrossSectionENNReal`. -/
theorem avgCrossSectionENNReal_image_linearIsometryEquiv {m n : ℕ} (hmn : m ≤ n)
    (T : EFin n ≃ₗᵢ[ℝ] EFin n) (Ω : Set (EFin n)) :
    avgCrossSectionENNReal m n hmn (T '' Ω) = avgCrossSectionENNReal m n hmn Ω := by
  obtain ⟨h, hh⟩ : ∃ h : OFin n, toLIE h = T.symm :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective T.symm
  have hpre (g : OFin n) :
      orthogonalSliceEmbed hmn g ⁻¹' (T '' Ω) = orthogonalSliceEmbed hmn (h * g) ⁻¹' Ω := by
    ext y; simp only [mem_preimage, orthogonalSliceEmbed_apply]; constructor
    · rintro ⟨x, hx, hxy⟩
      have h1 : T.symm (toLIE g (coordInclusion hmn y)) = x := by rw [← hxy, T.symm_apply_apply]
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, hh, h1]; exact hx
    · intro hy; refine ⟨T.symm (toLIE g (coordInclusion hmn y)), ?_, T.apply_symm_apply _⟩
      rwa [← hh, ← Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
  rw [avgCrossSectionENNReal_def, avgCrossSectionENNReal_def]; simp_rw [hpre]
  exact congrArg (_ * ·)
    (lintegral_mul_left_eq_self (fun g ↦ (volume : Measure _) (orthogonalSliceEmbed hmn g ⁻¹' Ω)) h)

/-- $O(n)$ isometric invariance of `avgCrossSection`. -/
theorem avgCrossSection_image_linearIsometryEquiv {m n : ℕ} (hmn : m ≤ n)
    (T : EFin n ≃ₗᵢ[ℝ] EFin n) (Ω : Set (EFin n)) :
    avgCrossSection m n hmn (T '' Ω) = avgCrossSection m n hmn Ω := by
  rw [avgCrossSection_def, avgCrossSection_def, avgCrossSectionENNReal_image_linearIsometryEquiv]

/-- $O(n)$ invariance of `starThickness` under orthogonal rotations of the radial profile. -/
theorem starThickness_comp_linearIsometryEquiv (m n : ℕ) (T : EFin n ≃ₗᵢ[ℝ] EFin n)
    (f : SFin n → ℝ) :
    starThickness m n (fun u ↦ f (T.unitSphereEquiv u)) = starThickness m n f := by
  rw [starThickness_def, starThickness_def]; congr 1
  have hinv := Convex.toSphere_volume_isGroupInvariantMeasure (⊤ : Subgroup (EFin n ≃ₗᵢ[ℝ] EFin n))
  have heq : (fun u ↦ f (T.unitSphereEquiv u) ^ m) =
      (fun u ↦ (fun v ↦ f v ^ m) (Convex.toHomeomorphSphere T u)) :=
    funext fun _ ↦ congrArg (· ^ m) (congrArg f (Subtype.ext
      (by simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply])))
  rw [heq]; exact hinv.integral_comp_toHomeomorphSphere (Subgroup.mem_top T) (fun v ↦ f v ^ m)

/-- Unit-ball normalization of `starThickness`: $T(m, n)(1) = V_m$ for $n \ge 1$. -/
theorem starThickness_const_one (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    starThickness m n (fun _ ↦ 1) = EuclideanSpace.unitBallVolume m := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [starThickness_def, Nat.add_sub_cancel]
  simp only [one_pow, integral_const, smul_eq_mul, mul_one,
    toSphere_real_univ_eq_roundSphereVolume d]
  exact div_mul_cancel₀ _ (TauCeti.roundSphereVolume_pos d).ne'

/-- Constant-profile evaluation of `starThickness`: $T(m, n)(R) = V_m R^m$ for $n \ge 1$. -/
theorem starThickness_const (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    starThickness m n (fun _ ↦ R) = EuclideanSpace.unitBallVolume m * R ^ m := by
  rw [show (fun _ : SFin n ↦ R) = fun u ↦ R * (fun _ ↦ 1) u by ext; simp only [mul_one],
    starThickness_const_mul, starThickness_const_one m hn, mul_comm]

/-- Average $m$-dimensional cross-section of $\overline{B}(0, R)$ equals $V_m R^m$ ($R \ge 0$). -/
theorem avgCrossSection_closedBall {m n : ℕ} (hmn : m ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    avgCrossSection m n hmn (closedBall 0 R) = EuclideanSpace.unitBallVolume m * R ^ m := by
  have hpre (g : OFin n) :
      orthogonalSliceEmbed hmn g ⁻¹' closedBall (0 : EFin n) R = closedBall (0 : EFin m) R := by
    ext y; rw [mem_preimage, mem_closedBall_zero_iff, mem_closedBall_zero_iff,
      (orthogonalSliceEmbed hmn g).norm_map]
  rw [avgCrossSection_def, avgCrossSectionENNReal_def]
  simp_rw [hpre, EuclideanSpace.volume_closedBall_eq_ofReal m hR, lintegral_const]
  rw [← mul_assoc, mul_comm _ (ENNReal.ofReal _), mul_assoc,
    ENNReal.inv_mul_cancel (orthoMeasure_univ_ne_zero n) (measure_ne_top _ _), mul_one,
    ENNReal.toReal_ofReal (mul_nonneg (unitBallVolume_nonneg m) (pow_nonneg hR m))]

/-- Average $m$-dimensional cross-section of $B(0, R)$ equals $V_m R^m$ ($1 \le m \le n$,
$R \ge 0$). -/
theorem avgCrossSection_ball {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    avgCrossSection m n hmn (ball 0 R) = EuclideanSpace.unitBallVolume m * R ^ m := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · simp [avgCrossSection_def, avgCrossSectionENNReal_def, zero_pow (by omega : m ≠ 0)]
  · have hpre (g : OFin n) :
        orthogonalSliceEmbed hmn g ⁻¹' ball (0 : EFin n) R = ball (0 : EFin m) R := by
      ext y; rw [mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff,
        (orthogonalSliceEmbed hmn g).norm_map]
    rw [avgCrossSection_def, avgCrossSectionENNReal_def]; simp_rw [hpre, lintegral_const]
    rw [← mul_assoc, mul_comm _ (volume (ball (0 : EFin m) R)), mul_assoc,
      ENNReal.inv_mul_cancel (orthoMeasure_univ_ne_zero n) (measure_ne_top _ _), mul_one,
      ← measureReal_def, volume_real_ball_eq_unitBallVolume_mul_pow m hR_pos]

/-! #### Explicit 2D and 3D spherical coordinate parametrizations (Eqs. 3.1, 3.2, 3.4) -/

/-- Unit vector $(\cos\theta, \sin\theta) \in S^1 \subset \mathbb{R}^2$ at polar angle $\theta$. -/
def circleUnitVec (θ : ℝ) : SFin 2 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩

theorem circleUnitVec_def (θ : ℝ) :
    (circleUnitVec θ : EFin 2) = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

@[simp] theorem circleUnitVec_apply_zero (θ : ℝ) : (circleUnitVec θ : EFin 2) 0 = Real.cos θ := by
  rfl

@[simp] theorem circleUnitVec_apply_one (θ : ℝ) : (circleUnitVec θ : EFin 2) 1 = Real.sin θ := by
  rfl

/-- Periodicity of `circleUnitVec` with period $2\pi$. -/
theorem circleUnitVec_periodic : Function.Periodic circleUnitVec (2 * Real.pi) := fun θ ↦ by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Continuity of the polar parametrization `circleUnitVec` of $S^1$. -/
theorem continuous_circleUnitVec : Continuous circleUnitVec := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i; exacts [Real.continuous_cos, Real.continuous_sin]

private def projSphere {n : ℕ} [NeZero n] (x : EFin n) : SFin n :=
  ⟨if x = 0 then EuclideanSpace.single 0 1 else ‖x‖⁻¹ • x, by
    split_ifs with hx
    · simp
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private lemma measurable_projSphere {n : ℕ} [NeZero n] : Measurable (@projSphere n _) :=
  Measurable.subtype_mk <| Measurable.ite (measurableSet_singleton 0) measurable_const
    ((continuous_norm.measurable.inv).smul measurable_id)

private lemma projSphere_smul {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r) (u : SFin n) :
    projSphere (r • (u : EFin n)) = u := by
  have hu : ‖(u : EFin n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hne : r • (u : EFin n) ≠ 0 := smul_ne_zero hr.ne' (by intro h0; simp [h0] at hu)
  ext1; simp [projSphere, hne, norm_smul, abs_of_pos hr, hu, inv_smul_smul₀ hr.ne']

private lemma volume_prod (α β : Type*) [MeasureSpace α] [MeasureSpace β] :
    (volume : Measure (α × β)) = volume.prod volume := rfl

private lemma map_Ioo_neg_pi_pi_eq_zero_two_pi {α : Type*} [MeasurableSpace α] {ψ : ℝ → α}
    (hψ : Measurable ψ) (hper : Function.Periodic ψ (2 * Real.pi)) :
    (volume.restrict (Ioo (-Real.pi) Real.pi)).map ψ =
      (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).map ψ := by
  ext s hs
  have hp : Function.Periodic ((ψ ⁻¹' s).indicator (1 : ℝ → ℝ)) (2 * Real.pi) := fun θ ↦ by
    by_cases h : ψ θ ∈ s <;> simp [mem_preimage, hper θ, h]
  have hsh := hp.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator (hψ hs), setIntegral_indicator (hψ hs)] at hsh
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    inter_comm (Ioo _ _)] at hsh
  rw [Measure.map_apply hψ hs, Measure.map_apply hψ hs, Measure.restrict_apply (hψ hs),
    Measure.restrict_apply (hψ hs)]
  exact (ENNReal.toReal_eq_toReal_iff'
    ((measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
    ((measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne).mp hsh

private lemma lintegral_Ioo_pow_pos_lt_top (k : ℕ) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ k) ≠ 0 ∧
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ k) ≠ ⊤ := by
  refine ⟨ne_of_gt ?_, ne_of_lt ?_⟩
  · calc (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume (Ioo (1 / 2 : ℝ) 1) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            (by rw [Real.volume_Ioo]; norm_num)
      _ = ∫⁻ _ in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (r ^ k) :=
          setLIntegral_mono' measurableSet_Ioo fun r hr ↦
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) hr.1.le k)
      _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ k) :=
          lintegral_mono_set (Ioo_subset_Ioo (by norm_num) le_rfl)
  · exact lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun r hr ↦
      ENNReal.ofReal_le_ofReal (pow_le_one₀ hr.1.le hr.2.le))
      (by rw [ENNReal.ofReal_one, setLIntegral_one, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)

/-- Lower Lebesgue integral on $S^1 \subset \mathbb{R}^2$ in polar angle $\theta \in (0, 2\pi)$. -/
theorem lintegral_toSphere_fin_two {g : SFin 2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g u ∂σFin 2 = ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), g (circleUnitVec θ) := by
  have := nontrivial_eFin (by decide : 1 ≤ 2)
  let c₁ := ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 1)
  let e2 : ℝ × ℝ → EFin 2 := WithLp.toLp 2 ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have he2 : MeasurePreserving e2 volume volume :=
    MeasurePreserving.comp (PiLp.volume_preserving_toLp (Fin 2))
      (volume_preserving_finTwoArrow ℝ).symm
  let G : EFin 2 → ℝ≥0∞ := (ball 0 1).indicator fun x ↦ g (projSphere x)
  have hG : Measurable G := (hg.comp measurable_projSphere).indicator measurableSet_ball
  have hw1 : ∫⁻ x, G x ∂volume = c₁ * ∫⁻ u, g u ∂σFin 2 := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hG, finrank_euclideanSpace_fin,
      ← lintegral_const_mul'' c₁ hg.aemeasurable]
    refine lintegral_congr fun u ↦ ?_
    have hu : ‖(u : EFin 2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := (Iio (1 : ℝ)).indicator fun r ↦
        ENNReal.ofReal (r ^ 1) * g u) (fun r (hr : 0 < r) ↦ by
      by_cases hr1 : r < 1 <;>
        simp [G, norm_smul, abs_of_pos hr, hu, hr1, projSphere_smul hr u]),
      setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi,
      lintegral_mul_const'' _ (by fun_prop : Measurable fun r : ℝ ↦
        ENNReal.ofReal (r ^ 1)).aemeasurable]
  have hw2 : ∫⁻ x, G x ∂volume = c₁ * ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), g (circleUnitVec θ) := by
    rw [← he2.lintegral_comp hG, ← lintegral_comp_polarCoord_symm, polarCoord_target]
    have hp_eq (p : ℝ × ℝ) (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :
        ENNReal.ofReal p.1 • G (e2 (polarCoord.symm p)) =
          ((Iio (1 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ 1)) p.1) *
            g (circleUnitVec p.2) := by
      have hr : 0 < p.1 := hp.1
      have heq : e2 (polarCoord.symm p) = p.1 • (circleUnitVec p.2 : EFin 2) := by
        ext i; fin_cases i <;> simp [e2, polarCoord_symm_apply]
      have hu : ‖(circleUnitVec p.2 : EFin 2)‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (circleUnitVec p.2).2
      rw [heq, smul_eq_mul]
      by_cases hr1 : p.1 < 1 <;>
        simp [G, norm_smul, abs_of_pos hr, hu, hr1, projSphere_smul hr (circleUnitVec p.2)]
    have hmap_per := map_Ioo_neg_pi_pi_eq_zero_two_pi continuous_circleUnitVec.measurable
      circleUnitVec_periodic
    rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hp_eq,
      volume_prod ℝ ℝ, ← Measure.prod_restrict, lintegral_prod_mul
        (g := fun θ ↦ g (circleUnitVec θ))
        ((by fun_prop : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ 1)).indicator
          measurableSet_Iio).aemeasurable
        (hg.comp continuous_circleUnitVec.measurable).aemeasurable,
      setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi,
      ← lintegral_map hg continuous_circleUnitVec.measurable, hmap_per,
      lintegral_map hg continuous_circleUnitVec.measurable]
  have ⟨hpos, htop⟩ := lintegral_Ioo_pow_pos_lt_top 1
  exact (ENNReal.mul_right_inj hpos htop).mp (hw1.symm.trans hw2)

/-- Bochner integral on $S^1 \subset \mathbb{R}^2$ in polar coordinates $\theta \in [0, 2\pi]$. -/
theorem integral_toSphere_fin_two {f : SFin 2 → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂σFin 2 = ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleUnitVec θ) := by
  have hmap : (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).map circleUnitVec = σFin 2 := by
    ext s hs; rw [Measure.map_apply continuous_circleUnitVec.measurable hs,
      ← lintegral_indicator_one hs,
      lintegral_toSphere_fin_two (g := s.indicator 1) (measurable_const.indicator hs),
      ← lintegral_indicator_one (continuous_circleUnitVec.measurable hs)]; rfl
  rw [← hmap, integral_map continuous_circleUnitVec.measurable.aemeasurable hf.aestronglyMeasurable,
    intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]

/-- Average 1D chord thickness $\frac{1}{\pi} \int_0^{2\pi} f(\cos\theta, \sin\theta) \, d\theta$
of a continuous planar radial profile $f : S^1 \to \mathbb{R}$. -/
theorem starThickness_one_two {f : SFin 2 → ℝ} (hf : Continuous f) :
    starThickness 1 2 f =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleUnitVec θ) := by
  rw [starThickness_def, EuclideanSpace.unitBallVolume_one, show (2 - 1 : ℕ) = 1 from rfl,
    roundSphereVolume_one]
  simp_rw [pow_one]; rw [integral_toSphere_fin_two hf]; field_simp

/-- Unit vector $(\sin\theta\cos\phi, \sin\theta\sin\phi, \cos\theta) \in S^2 \subset
\mathbb{R}^3$ in 3D spherical coordinates. -/
def sphere3UnitVec (θ ϕ : ℝ) : SFin 3 :=
  ⟨WithLp.toLp 2 ![Real.sin θ * Real.cos ϕ, Real.sin θ * Real.sin ϕ, Real.cos θ], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    change (Real.sin θ * Real.cos ϕ) ^ 2 + (Real.sin θ * Real.sin ϕ) ^ 2 + Real.cos θ ^ 2 = 1
    linear_combination Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq ϕ + Real.sin_sq_add_cos_sq θ⟩

theorem sphere3UnitVec_def (θ ϕ : ℝ) :
    (sphere3UnitVec θ ϕ : EFin 3) =
      WithLp.toLp 2 ![Real.sin θ * Real.cos ϕ, Real.sin θ * Real.sin ϕ, Real.cos θ] := by rfl

@[simp] theorem sphere3UnitVec_apply_zero (θ ϕ : ℝ) :
    (sphere3UnitVec θ ϕ : EFin 3) 0 = Real.sin θ * Real.cos ϕ := by rfl

@[simp] theorem sphere3UnitVec_apply_one (θ ϕ : ℝ) :
    (sphere3UnitVec θ ϕ : EFin 3) 1 = Real.sin θ * Real.sin ϕ := by rfl

@[simp] theorem sphere3UnitVec_apply_two (θ ϕ : ℝ) :
    (sphere3UnitVec θ ϕ : EFin 3) 2 = Real.cos θ := by rfl

/-- Joint continuity of the 3D spherical coordinate map `sphere3UnitVec`. -/
theorem continuous_sphere3UnitVec : Continuous (Function.uncurry sphere3UnitVec) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i
  · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
  · exact (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
  · exact Real.continuous_cos.comp continuous_fst

/-- Lower Lebesgue integral on $S^2 \subset \mathbb{R}^3$ in spherical coordinates
$(\theta, \phi) \in (0, \pi) \times (0, 2\pi)$ with solid-angle weight $\sin\theta$. -/
theorem lintegral_toSphere_fin_three {F : SFin 3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂σFin 3 = ∫⁻ ϕ in Ioo (0 : ℝ) (2 * Real.pi),
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin θ) * F (sphere3UnitVec θ ϕ) := by
  have := nontrivial_eFin (by decide : 1 ≤ 3)
  let c₂ := ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2)
  let e3 : ℝ × (ℝ × ℝ) → EFin 3 :=
    WithLp.toLp 2 ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm ∘
      Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have he3 : MeasurePreserving e3 volume volume :=
    MeasurePreserving.comp (PiLp.volume_preserving_toLp (Fin 3)) <|
      MeasurePreserving.comp (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm <|
        (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm
  let G : EFin 3 → ℝ≥0∞ := (ball 0 1).indicator fun x ↦ F (projSphere x)
  have hG : Measurable G := (hF.comp measurable_projSphere).indicator measurableSet_ball
  have hw1 : ∫⁻ x, G x ∂volume = c₂ * ∫⁻ u, F u ∂σFin 3 := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hG, finrank_euclideanSpace_fin,
      ← lintegral_const_mul'' c₂ hF.aemeasurable]
    refine lintegral_congr fun u ↦ ?_
    have hu : ‖(u : EFin 3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := (Iio (1 : ℝ)).indicator fun r ↦
        ENNReal.ofReal (r ^ 2) * F u) (fun r (hr : 0 < r) ↦ by
      by_cases hr1 : r < 1 <;>
        simp [G, norm_smul, abs_of_pos hr, hu, hr1, projSphere_smul hr u]),
      setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi,
      lintegral_mul_const'' _ (by fun_prop : Measurable fun r : ℝ ↦
        ENNReal.ofReal (r ^ 2)).aemeasurable]
  have hw2 : ∫⁻ x, G x ∂volume = c₂ * ∫⁻ ϕ in Ioo (0 : ℝ) (2 * Real.pi),
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin θ) * F (sphere3UnitVec θ ϕ) := by
    rw [← he3.lintegral_comp hG, volume_prod ℝ (ℝ × ℝ),
      lintegral_prod (fun a ↦ G (e3 a)) (hG.comp he3.measurable).aemeasurable]
    let cs : ℝ → ℝ × ℝ := fun ϕ ↦ (Real.cos ϕ, Real.sin ϕ)
    have hcs_m : Measurable cs :=
      Real.continuous_cos.measurable.prodMk Real.continuous_sin.measurable
    have hps_m : Measurable polarCoord.symm := by rw [funext polarCoord_symm_apply]; fun_prop
    have hcs_map := map_Ioo_neg_pi_pi_eq_zero_two_pi hcs_m fun ϕ ↦ by
      simp [cs, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hxy (z : ℝ) : ∫⁻ p : ℝ × ℝ, G (e3 (z, p)) =
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ *
          ∫⁻ ϕ in Ioo (0 : ℝ) (2 * Real.pi), G (e3 (z, (ρ * Real.cos ϕ, ρ * Real.sin ϕ))) := by
      rw [← lintegral_comp_polarCoord_symm, polarCoord_target, volume_prod ℝ ℝ,
        ← Measure.prod_restrict,
        lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 • G (e3 (z, polarCoord.symm p)))
          ((ENNReal.measurable_ofReal.comp measurable_fst).mul
            (hG.comp (he3.measurable.comp (measurable_const.prodMk hps_m)))).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
      simp only [smul_eq_mul, polarCoord_symm_apply]
      let gρ : ℝ × ℝ → ℝ≥0∞ := fun q ↦ G (e3 (z, (ρ * q.1, ρ * q.2)))
      have hgρ : Measurable gρ := hG.comp (he3.measurable.comp
        (measurable_const.prodMk
          ((measurable_fst.const_mul ρ).prodMk (measurable_snd.const_mul ρ))))
      rw [lintegral_const_mul'' (f := fun y ↦ G (e3 (z, ρ * Real.cos y, ρ * Real.sin y))) _
        (hgρ.comp hcs_m).aemeasurable]
      congr 1
      change ∫⁻ ϕ in Ioo (-Real.pi) Real.pi, gρ (cs ϕ) = ∫⁻ ϕ in Ioo 0 (2 * Real.pi), gρ (cs ϕ)
      rw [← lintegral_map hgρ hcs_m, hcs_map, lintegral_map hgρ hcs_m]
    simp_rw [hxy]
    let H : ℝ × ℝ → ℝ≥0∞ := fun q ↦ if 0 < q.2 then ENNReal.ofReal q.2 *
      ∫⁻ ϕ in Ioo (0 : ℝ) (2 * Real.pi), G (e3 (q.1, (q.2 * Real.cos ϕ, q.2 * Real.sin ϕ))) else 0
    have hH_m : Measurable H := Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((ENNReal.measurable_ofReal.comp measurable_snd).mul (Measurable.lintegral_prod_right' <|
        hG.comp (he3.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
          (((measurable_snd.comp measurable_fst).mul
            (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
            ((measurable_snd.comp measurable_fst).mul
              (Real.continuous_sin.measurable.comp measurable_snd))))))) measurable_const
    have hzρ : (∫⁻ z : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ *
        ∫⁻ ϕ in Ioo (0 : ℝ) (2 * Real.pi), G (e3 (z, (ρ * Real.cos ϕ, ρ * Real.sin ϕ)))) =
        ∫⁻ q : ℝ × ℝ, H q := by
      rw [volume_prod ℝ ℝ, lintegral_prod H hH_m.aemeasurable]; refine lintegral_congr fun z ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioi]
      exact lintegral_congr fun ρ ↦ by by_cases hρ : 0 < ρ <;> simp [H, hρ]
    rw [hzρ, ← lintegral_comp_polarCoord_symm, polarCoord_target]
    have hq_eq (p : ℝ × ℝ) (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :
        ENNReal.ofReal p.1 • H (polarCoord.symm p) =
          ((Iio (1 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ 2)) p.1) *
            ((Ioo (0 : ℝ) Real.pi).indicator (fun θ ↦ ENNReal.ofReal (Real.sin θ) *
              ∫⁻ ϕ in Ioo (0 : ℝ) (2 * Real.pi), F (sphere3UnitVec θ ϕ)) p.2) := by
      have hr : 0 < p.1 := hp.1
      have hsin_iff : 0 < p.1 * Real.sin p.2 ↔ p.2 ∈ Ioo (0 : ℝ) Real.pi := by
        rw [mul_pos_iff_of_pos_left hr]
        refine ⟨fun hs ↦ ⟨?_, hp.2.2⟩, fun hm ↦ Real.sin_pos_of_pos_of_lt_pi hm.1 hm.2⟩
        by_contra hle; push Not at hle; rcases hle.eq_or_lt with h0 | hneg
        · simp [h0] at hs
        · linarith [Real.sin_neg_of_neg_of_neg_pi_lt hneg hp.2.1]
      simp only [H, polarCoord_symm_apply, smul_eq_mul, hsin_iff]
      by_cases hθ : p.2 ∈ Ioo (0 : ℝ) Real.pi
      · have he3_eq (ϕ : ℝ) : e3 (p.1 * Real.cos p.2,
            (p.1 * Real.sin p.2 * Real.cos ϕ, p.1 * Real.sin p.2 * Real.sin ϕ)) =
            p.1 • (sphere3UnitVec p.2 ϕ : EFin 3) := by
          ext i; fin_cases i
          · simp [e3, Fin.insertNth_apply_below (by decide : (0 : Fin 3) < 2), mul_assoc]
          · simp [e3, Fin.insertNth_apply_below (by decide : (1 : Fin 3) < 2), mul_assoc]
          · simp [e3]
        simp only [hθ, ↓reduceIte, indicator_of_mem hθ, he3_eq]
        by_cases hr1 : p.1 < 1
        · have hG_eq (ϕ : ℝ) : G (p.1 • (sphere3UnitVec p.2 ϕ : EFin 3)) =
              F (sphere3UnitVec p.2 ϕ) := by
            have hu : ‖(sphere3UnitVec p.2 ϕ : EFin 3)‖ = 1 :=
              mem_sphere_zero_iff_norm.mp (sphere3UnitVec p.2 ϕ).2
            simp [G, norm_smul, abs_of_pos hr, hu, hr1,
              projSphere_smul hr (sphere3UnitVec p.2 ϕ)]
          simp_rw [hG_eq]
          rw [indicator_of_mem hr1, ← mul_assoc, ← ENNReal.ofReal_mul hr.le,
            show p.1 * (p.1 * Real.sin p.2) = p.1 ^ 2 * Real.sin p.2 by ring,
            ENNReal.ofReal_mul (sq_nonneg p.1), mul_assoc]
        · have hG0 (ϕ : ℝ) : G (p.1 • (sphere3UnitVec p.2 ϕ : EFin 3)) = 0 := by
            have hu : ‖(sphere3UnitVec p.2 ϕ : EFin 3)‖ = 1 :=
              mem_sphere_zero_iff_norm.mp (sphere3UnitVec p.2 ϕ).2
            simp [G, norm_smul, abs_of_pos hr, hu, hr1]
          simp [hr1, hG0]
      · simp [hθ]
    have hθ_m : Measurable (fun θ : ℝ ↦ ENNReal.ofReal (Real.sin θ) *
        ∫⁻ ϕ in Ioo (0 : ℝ) (2 * Real.pi), F (sphere3UnitVec θ ϕ)) :=
      (ENNReal.measurable_ofReal.comp Real.continuous_sin.measurable).mul
        (Measurable.lintegral_prod_right' (hF.comp continuous_sphere3UnitVec.measurable))
    rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hq_eq,
      volume_prod ℝ ℝ, ← Measure.prod_restrict, lintegral_prod_mul
        ((by fun_prop : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)).indicator
          measurableSet_Iio).aemeasurable (hθ_m.indicator measurableSet_Ioo).aemeasurable,
      setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi,
      setLIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl)]
    congr 1; simp_rw [← lintegral_const_mul'' (f := fun ϕ ↦ F (sphere3UnitVec _ ϕ)) _
      (hF.comp (continuous_sphere3UnitVec.comp (continuous_const.prodMk
        continuous_id)).measurable).aemeasurable]
    exact lintegral_lintegral_swap
      ((ENNReal.measurable_ofReal.comp (Real.continuous_sin.measurable.comp measurable_fst)).mul
        (hF.comp continuous_sphere3UnitVec.measurable)).aemeasurable
  have ⟨hpos, htop⟩ := lintegral_Ioo_pow_pos_lt_top 2
  exact (ENNReal.mul_right_inj hpos htop).mp (hw1.symm.trans hw2)

/-- Bochner integral on $S^2 \subset \mathbb{R}^3$ in spherical coordinates
$(\theta, \phi) \in [0, \pi] \times [0, 2\pi]$ with solid-angle weight $\sin\theta$. -/
theorem integral_toSphere_fin_three {f : SFin 3 → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂σFin 3 = ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..Real.pi, f (sphere3UnitVec θ ϕ) * Real.sin θ := by
  let μp := (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))).prod
    (volume.restrict (Ioo (0 : ℝ) Real.pi))
  let w : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.sin p.2)
  have hw_m : Measurable w :=
    ENNReal.measurable_ofReal.comp (Real.continuous_sin.measurable.comp measurable_snd)
  have hsp_c : Continuous (fun p : ℝ × ℝ ↦ sphere3UnitVec p.2 p.1) :=
    continuous_sphere3UnitVec.comp (continuous_snd.prodMk continuous_fst)
  have hmap : (μp.withDensity w).map (fun p : ℝ × ℝ ↦ sphere3UnitVec p.2 p.1) = σFin 3 := by
    ext s hs
    have hind : Measurable (((fun p : ℝ × ℝ ↦ sphere3UnitVec p.2 p.1) ⁻¹' s).indicator
        (1 : ℝ × ℝ → ℝ≥0∞)) := measurable_const.indicator (hsp_c.measurable hs)
    rw [Measure.map_apply hsp_c.measurable hs, ← lintegral_indicator_one (hsp_c.measurable hs),
      lintegral_withDensity_eq_lintegral_mul₀ hw_m.aemeasurable hind.aemeasurable,
      lintegral_prod _ (hw_m.mul hind).aemeasurable, ← lintegral_indicator_one hs,
      lintegral_toSphere_fin_three (F := s.indicator 1) (measurable_const.indicator hs)]
    rfl
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (w p).toReal • f (sphere3UnitVec p.2 p.1)) μp := by
    refine Integrable.mono' (integrable_const (max C 0))
      ((ENNReal.measurable_toReal.comp hw_m).aestronglyMeasurable.smul
        (hf.comp hsp_c).aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
    have hle : (w p).toReal ≤ 1 := by
      dsimp only [w]; by_cases h0 : 0 ≤ Real.sin p.2
      · rw [ENNReal.toReal_ofReal h0]; exact Real.sin_le_one p.2
      · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h0), ENNReal.toReal_zero]; exact zero_le_one
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (mul_le_mul hle ((hC _ (mem_univ _)).trans (le_max_left C 0))
      (norm_nonneg _) zero_le_one).trans (one_mul _).le
  rw [← hmap, integral_map hsp_c.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw_m (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_prod _ hprod_int, intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun ϕ _ ↦ ?_
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  simp [w, ENNReal.toReal_ofReal (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le, mul_comm]

/-- Average 1D chord thickness of a continuous radial profile $f : S^2 \to \mathbb{R}$ in 3D
spherical coordinates. -/
theorem starThickness_one_three {f : SFin 3 → ℝ} (hf : Continuous f) :
    starThickness 1 3 f = (1 / (2 * Real.pi)) * ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..Real.pi, f (sphere3UnitVec θ ϕ) * Real.sin θ := by
  rw [starThickness_def, EuclideanSpace.unitBallVolume_one, show (3 - 1 : ℕ) = 2 from rfl,
    roundSphereVolume_two]
  simp_rw [pow_one]; rw [integral_toSphere_fin_three hf]; field_simp; ring

/-- Average 2D cross-sectional area $\frac{1}{4} \int_{S^2} f(u)^2 \, d\sigma_2(u)$ of a radial
profile $f : S^2 \to \mathbb{R}$. -/
theorem starThickness_two_three (f : SFin 3 → ℝ) :
    starThickness 2 3 f = (1 / 4) * ∫ u, f u ^ 2 ∂σFin 3 := by
  rw [starThickness_def, EuclideanSpace.unitBallVolume_two, show (3 - 1 : ℕ) = 2 from rfl,
    roundSphereVolume_two]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

/-! ### 4. 3D axis-averaged cross-sections (Eqs. 3.5--3.11) and $(m-1)$-frame repair (Eq. 3.12) -/

/-- Planar meridian cross-sectional area of a 3D star-shaped profile $f : S^2 \to \mathbb{R}$ in
the plane containing the $z$-axis at azimuth $\phi$. -/
def meridianSectionArea3D (f : SFin 3 → ℝ) (ϕ : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi, (1 / 2) * f (sphere3UnitVec θ ϕ) ^ 2) +
    ∫ θ in (0 : ℝ)..Real.pi, (1 / 2) * f (sphere3UnitVec θ (ϕ + Real.pi)) ^ 2

theorem meridianSectionArea3D_def (f : SFin 3 → ℝ) (ϕ : ℝ) :
    meridianSectionArea3D f ϕ =
      (∫ θ in (0 : ℝ)..Real.pi, (1 / 2) * f (sphere3UnitVec θ ϕ) ^ 2) +
        ∫ θ in (0 : ℝ)..Real.pi, (1 / 2) * f (sphere3UnitVec θ (ϕ + Real.pi)) ^ 2 := by rfl

/-- Evaluation of `meridianSectionArea3D` at $\phi = 0$ for the coordinate meridian plane spanned
by $(0, 0, 1)$ and $(1, 0, 0)$. -/
theorem meridianSectionArea3D_zero (f : SFin 3 → ℝ) :
    meridianSectionArea3D f 0 =
      (∫ θ in (0 : ℝ)..Real.pi, (1 / 2) * f (sphere3UnitVec θ 0) ^ 2) +
        ∫ θ in (0 : ℝ)..Real.pi, (1 / 2) * f (sphere3UnitVec θ Real.pi) ^ 2 := by
  rw [meridianSectionArea3D_def, zero_add]

/-- Coordinate-independent average 2D cross-sectional area $T_e(f)$ of a radial profile
$f : S^2 \to \mathbb{R}$ over all planes containing a unit axis $e \in S^2$. -/
def axisAvgCrossSection3D (f : SFin 3 → ℝ) (e : SFin 3) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ u, f u ^ 2 / Real.sqrt (1 - ⟪(u : EFin 3), (e : EFin 3)⟫ ^ 2) ∂σFin 3

theorem axisAvgCrossSection3D_def (f : SFin 3 → ℝ) (e : SFin 3) :
    axisAvgCrossSection3D f e =
      (1 / (2 * Real.pi)) *
        ∫ u, f u ^ 2 / Real.sqrt (1 - ⟪(u : EFin 3), (e : EFin 3)⟫ ^ 2) ∂σFin 3 := by rfl

/-- Unit north-pole vector $e_1 = (0, 0, 1) \in S^2 \subset \mathbb{R}^3$. -/
def northPole3D : SFin 3 := ⟨EuclideanSpace.single 2 1, by simp⟩

@[simp] theorem coe_northPole3D : (northPole3D : EFin 3) = EuclideanSpace.single 2 1 := by rfl

private lemma continuous_azimuthalSqIntegral {f : SFin 3 → ℝ} (hf : Continuous f) :
    Continuous (fun ϕ : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, f (sphere3UnitVec θ ϕ) ^ 2) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hf.pow 2).continuousOn
  rw [funext fun ϕ ↦ intervalIntegral.integral_of_le Real.pi_pos.le]
  exact continuous_of_dominated (bound := fun _ ↦ max C 0)
    (fun ϕ ↦ ((hf.pow 2).comp (continuous_sphere3UnitVec.comp
      (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
    (fun ϕ ↦ ae_of_all _ fun θ ↦ (hC _ (mem_univ _)).trans (le_max_left C 0))
    (integrable_const (max C 0))
    (ae_of_all _ fun θ ↦ (hf.pow 2).comp (continuous_sphere3UnitVec.comp
      (continuous_const.prodMk continuous_id)))

/-- At the north-pole axis $e_1 = (0, 0, 1)$, `axisAvgCrossSection3D` reduces to the unweighted
spherical-coordinate double integral
$\frac{1}{2\pi} \int_0^{2\pi} \int_0^\pi f(\theta, \phi)^2 \, d\theta \, d\phi$. -/
theorem axisAvgCrossSection3D_northPole_eq_double_integral {f : SFin 3 → ℝ} (hf : Continuous f) :
    axisAvgCrossSection3D f northPole3D = (1 / (2 * Real.pi)) * ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..Real.pi, f (sphere3UnitVec θ ϕ) ^ 2 := by
  rw [axisAvgCrossSection3D_def]; congr 1
  have hg_m : Measurable (fun u : SFin 3 ↦
      f u ^ 2 / Real.sqrt (1 - ⟪(u : EFin 3), (northPole3D : EFin 3)⟫ ^ 2)) :=
    (hf.pow 2).measurable.div (Real.continuous_sqrt.measurable.comp (measurable_const.sub
      (((Continuous.inner continuous_subtype_val continuous_const).pow 2).measurable)))
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun u ↦ div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) hg_m.aestronglyMeasurable,
    lintegral_toSphere_fin_three (F := fun u ↦ ENNReal.ofReal
      (f u ^ 2 / Real.sqrt (1 - ⟪(u : EFin 3), (northPole3D : EFin 3)⟫ ^ 2)))
      (ENNReal.measurable_ofReal.comp hg_m)]
  have hinner (ϕ : ℝ) : ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin θ) *
      ENNReal.ofReal (f (sphere3UnitVec θ ϕ) ^ 2 /
        Real.sqrt (1 - ⟪(sphere3UnitVec θ ϕ : EFin 3), (northPole3D : EFin 3)⟫ ^ 2)) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..Real.pi, f (sphere3UnitVec θ ϕ) ^ 2) := by
    have hc_θ : Continuous (fun θ : ℝ ↦ f (sphere3UnitVec θ ϕ) ^ 2) :=
      (hf.pow 2).comp (continuous_sphere3UnitVec.comp (continuous_id.prodMk continuous_const))
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal
        (hc_θ.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hin : ⟪(sphere3UnitVec θ ϕ : EFin 3), (northPole3D : EFin 3)⟫ = Real.cos θ := by
      rw [coe_northPole3D, EuclideanSpace.inner_single_right]; simp
    have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by
        linarith [Real.sin_sq_add_cos_sq θ], Real.sqrt_sq hsin.le]
    rw [hin, hsq, ← ENNReal.ofReal_mul hsin.le, mul_div_cancel₀ _ hsin.ne']
  simp_rw [hinner]
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ϕ ↦ intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ sq_nonneg _)
      (continuous_azimuthalSqIntegral hf).aestronglyMeasurable]

/-- Averaging the meridian cross-sectional area `meridianSectionArea3D f ϕ` over
$\phi \in [0, 2\pi]$ yields `axisAvgCrossSection3D f northPole3D`. -/
theorem integral_meridianSectionArea3D_eq_axisAvgCrossSection3D {f : SFin 3 → ℝ}
    (hf : Continuous f) :
    (1 / (2 * Real.pi)) * ∫ ϕ in (0 : ℝ)..(2 * Real.pi), meridianSectionArea3D f ϕ =
      axisAvgCrossSection3D f northPole3D := by
  let g : ℝ → ℝ := fun ϕ ↦ ∫ θ in (0 : ℝ)..Real.pi, f (sphere3UnitVec θ ϕ) ^ 2
  have hg_c : Continuous g := continuous_azimuthalSqIntegral hf
  have hg_per : Function.Periodic g (2 * Real.pi) := fun ϕ ↦
    intervalIntegral.integral_congr fun θ _ ↦ congrArg (fun u ↦ f u ^ 2) <| by
      ext i; fin_cases i <;> simp [sphere3UnitVec, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hm (ϕ : ℝ) : meridianSectionArea3D f ϕ = (1 / 2) * g ϕ + (1 / 2) * g (ϕ + Real.pi) := by
    rw [meridianSectionArea3D_def, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  simp_rw [hm]
  have hg1 : IntervalIntegrable (fun ϕ ↦ (1 / 2) * g ϕ) volume 0 (2 * Real.pi) :=
    (hg_c.const_mul _).intervalIntegrable _ _
  have hg2 : IntervalIntegrable (fun ϕ ↦ (1 / 2) * g (ϕ + Real.pi)) volume 0 (2 * Real.pi) :=
    ((hg_c.comp (continuous_id.add continuous_const)).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hg1 hg2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right g Real.pi, zero_add,
    show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring,
    hg_per.intervalIntegral_add_eq Real.pi 0, zero_add,
    axisAvgCrossSection3D_northPole_eq_double_integral hf]; ring

/-! #### Repaired $(m-1)$-orthonormal-frame formula and unit-ball counterexample (Eq. 3.12) -/

/-- Average $m$-dimensional cross-sectional thickness of a radial profile $f : S^{n-1} \to
\mathbb{R}$ over all $m$-planes containing an $(m-1)$-frame $e_1, \dots, e_{m-1} \in \mathbb{R}^n$,
normalized by the prefactor $\frac{2}{m S_{n-m}}$. -/
def frameAvgCrossSection (m n : ℕ) (e : Fin (m - 1) → EFin n) (f : SFin n → ℝ) : ℝ :=
  (2 / ((m : ℝ) * TauCeti.roundSphereVolume (n - m))) *
    ∫ u, f u ^ m / (1 - ∑ j : Fin (m - 1), ⟪e j, (u : EFin n)⟫ ^ 2) ^ (((n : ℝ) - (m : ℝ)) / 2)
      ∂σFin n

theorem frameAvgCrossSection_def (m n : ℕ) (e : Fin (m - 1) → EFin n) (f : SFin n → ℝ) :
    frameAvgCrossSection m n e f =
      (2 / ((m : ℝ) * TauCeti.roundSphereVolume (n - m))) *
        ∫ u, f u ^ m /
          (1 - ∑ j : Fin (m - 1), ⟪e j, (u : EFin n)⟫ ^ 2) ^ (((n : ℝ) - (m : ℝ)) / 2)
          ∂σFin n := by rfl

/-- At $(m, n) = (2, 3)$, `frameAvgCrossSection` specializes to `axisAvgCrossSection3D`. -/
theorem frameAvgCrossSection_two_three (e₀ : SFin 3) (f : SFin 3 → ℝ) :
    frameAvgCrossSection 2 3 (fun _ : Fin 1 ↦ (e₀ : EFin 3)) f = axisAvgCrossSection3D f e₀ := by
  rw [frameAvgCrossSection_def, axisAvgCrossSection3D_def]
  push_cast
  rw [roundSphereVolume_one,
    show (2 : ℝ) / (2 * (2 * Real.pi)) = 1 / (2 * Real.pi) by field_simp]
  congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hsum : (∑ _ : Fin (2 - 1), ⟪(e₀ : EFin 3), (u : EFin 3)⟫ ^ 2) =
      ⟪(u : EFin 3), (e₀ : EFin 3)⟫ ^ 2 := by
    change (∑ _ : Fin 1, _) = _
    rw [Fin.sum_univ_one, real_inner_comm]
  rw [hsum, show ((3 : ℝ) - 2) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

private lemma integrable_and_integral_frameKernel {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {e : Fin (m - 1) → EFin n} (he : Orthonormal ℝ e) :
    Integrable (fun u : SFin n ↦
      1 / (1 - ∑ j : Fin (m - 1), ⟪e j, (u : EFin n)⟫ ^ 2) ^ (((n : ℝ) - (m : ℝ)) / 2)) (σFin n) ∧
    (∫ u : SFin n,
      1 / (1 - ∑ j : Fin (m - 1), ⟪e j, (u : EFin n)⟫ ^ 2) ^ (((n : ℝ) - (m : ℝ)) / 2) ∂σFin n) =
      (m : ℝ) * TauCeti.roundSphereVolume (n - m) * EuclideanSpace.unitBallVolume m / 2 := by
  have hn : 1 ≤ n := hm.trans hmn.le
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have : IsEmpty (Fin (1 - 1)) := by dsimp; infer_instance
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Real.one_rpow, div_one]
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    refine ⟨integrable_const 1, ?_⟩
    rw [integral_const, smul_eq_mul, mul_one, toSphere_real_univ_eq_roundSphereVolume d,
      Nat.add_sub_cancel, EuclideanSpace.unitBallVolume_one]; ring
  · have hk_pos : 1 ≤ m - 1 := by omega
    have hkn : m - 1 < n := by omega
    let emb : Fin (m - 1) ↪ Fin n := Fin.castLEEmb hkn.le
    let s : Finset (Fin n) := Finset.univ.map emb
    have hs_card : s.card = m - 1 := by simp [s]
    have hsc_card : sᶜ.card = n - (m - 1) := by rw [Finset.card_compl, Fintype.card_fin, hs_card]
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hsc_ne : sᶜ.Nonempty := Finset.card_pos.mp (by omega)
    let v : Fin n → EFin n := fun i ↦ if hi : (i : ℕ) < m - 1 then e ⟨i, hi⟩ else 0
    let eqS : (s : Set (Fin n)) ≃ Fin (m - 1) :=
      { toFun := fun i ↦ ⟨i.1.1, by rcases Finset.mem_map.mp i.2 with ⟨j, _, hj⟩; exact hj ▸ j.isLt⟩
        invFun := fun j ↦
          ⟨emb j, Finset.mem_coe.mpr (Finset.mem_map_of_mem emb (Finset.mem_univ j))⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl), right_inv := fun _ ↦ Fin.ext rfl }
    have hv_orth : Orthonormal ℝ ((s : Set (Fin n)).domRestrict v) := by
      have heq : (s : Set (Fin n)).domRestrict v = e ∘ eqS := by
        ext i : 1; have hi_lt : (i.1 : ℕ) < m - 1 := (eqS i).isLt
        simp only [Set.domRestrict, Function.comp_apply, v, hi_lt, ↓reduceDIte]; rfl
      rw [heq]; exact he.comp eqS eqS.injective
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n)) hv_orth
    have hbe (j : Fin (m - 1)) : b (emb j) = e j :=
      (hb (emb j) (Finset.mem_coe.mpr (Finset.mem_map_of_mem emb (Finset.mem_univ j)))).trans
        (by simp [v, emb, j.isLt])
    let μu := TauCeti.Probability.uniformSphereMeasure (EFin n)
    have hσ_smul : σFin n = ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1)) • μu := by
      dsimp only [μu]; rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul,
        σFin_univ_eq_ofReal hn, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr
          (TauCeti.roundSphereVolume_pos (n - 1))).ne' ENNReal.ofReal_ne_top, one_smul]
    let φ : SFin n → ℝ := fun u ↦ ∑ j : Fin (m - 1), ⟪e j, (u : EFin n)⟫ ^ 2
    have hφ_c : Continuous φ := by fun_prop
    have hlaw : μu.map φ = ProbabilityTheory.betaMeasure (((m - 1 : ℕ) : ℝ) / 2)
        (((n - (m - 1) : ℕ) : ℝ) / 2) := by
      have h1 : φ = (fun w : SFin n ↦ ∑ i ∈ s, (w.1 i) ^ 2) ∘ b.repr.unitSphereEquiv :=
        funext fun u ↦ by simp only [Function.comp_apply, φ, s, Finset.sum_map,
          LinearIsometryEquiv.coe_unitSphereEquiv_apply, b.repr_apply_apply, hbe]
      have hmap_repr : μu.map b.repr.unitSphereEquiv = μu := by
        convert b.repr.map_uniformSphereMeasure using 2; ext u : 1
        exact Subtype.ext (LinearIsometryEquiv.coe_unitSphereEquiv_apply b.repr u)
      rw [h1, ← Measure.map_map (by fun_prop) b.repr.isometry_unitSphereEquiv.continuous.measurable,
        hmap_repr, TauCeti.Probability.map_sum_sq_uniformSphereMeasure hs_ne hsc_ne,
        hs_card, hsc_card]
    set α := ((m - 1 : ℕ) : ℝ) / 2; set β := ((n - (m - 1) : ℕ) : ℝ) / 2
    set p := -(((n : ℝ) - (m : ℝ)) / 2)
    have hα : 0 < α := div_pos (Nat.cast_pos.mpr (by omega)) two_pos
    have hβ : 0 < β := div_pos (Nat.cast_pos.mpr (by omega)) two_pos
    have hβp : β + p = 1 / 2 := by
      dsimp only [β, p]; rw [Nat.cast_sub hkn.le, Nat.cast_sub hm, Nat.cast_one]; ring
    have hbeta_int := (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
      (q := 0) (s := p) hα hβ).mpr ⟨by linarith, by linarith⟩
    have hbeta_val := TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure
      (q := 0) (s := p) hα hβ (by linarith) (by linarith)
    simp only [Real.rpow_zero, one_mul, add_zero, hβp] at hbeta_int hbeta_val
    let g : ℝ → ℝ := fun x ↦ 1 / (1 - x) ^ (((n : ℝ) - (m : ℝ)) / 2)
    have hg_m : Measurable g :=
      measurable_const.div ((measurable_const.sub measurable_id).pow_const _)
    have hg_ae : g =ᶠ[ae (ProbabilityTheory.betaMeasure α β)] fun x ↦ (1 - x) ^ p := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with x hx
      dsimp only [g, p]; rw [Real.rpow_neg (by linarith [hx.2]), one_div]
    have hg_int_u : Integrable (g ∘ φ) μu := (integrable_map_measure hg_m.aestronglyMeasurable
      hφ_c.measurable.aemeasurable).mp (hlaw ▸ hbeta_int.congr hg_ae.symm)
    refine ⟨by rw [hσ_smul]; exact hg_int_u.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    change ∫ u, (g ∘ φ) u ∂σFin n = _
    rw [hσ_smul, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos (n - 1)).le,
      show ∫ u, (g ∘ φ) u ∂μu = ∫ x, g x ∂(μu.map φ) from
        (integral_map hφ_c.measurable.aemeasurable hg_m.aestronglyMeasurable).symm,
      hlaw, integral_congr_ae hg_ae, hbeta_val]
    have hα_half : α + 1 / 2 = (m : ℝ) / 2 := by
      dsimp only [α]; rw [Nat.cast_sub hm, Nat.cast_one]; ring
    have hαβ : α + β = (n : ℝ) / 2 := by dsimp only [α, β]; rw [Nat.cast_sub hkn.le]; ring
    have hβ_eq : β = (((n - m : ℕ) : ℝ) + 1) / 2 := by
      dsimp only [β]; rw [Nat.cast_sub hkn.le, Nat.cast_sub hmn.le, Nat.cast_sub hm, Nat.cast_one]
      ring
    rw [ProbabilityTheory.beta, ProbabilityTheory.beta, hα_half, hαβ, hβ_eq,
      Real.Gamma_one_half_eq, Real.sqrt_eq_rpow,
      TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (n - 1),
      show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one]; ring,
      mul_comm (m : ℝ), mul_assoc (TauCeti.roundSphereVolume (n - m)),
      ← roundSphereVolume_sub_one_eq_mul_unitBallVolume hm,
      TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (m - 1),
      show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one]; ring,
      TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (n - m)]
    have := Real.Gamma_pos_of_pos hα
    have := Real.Gamma_pos_of_pos (by positivity : 0 < (m : ℝ) / 2)
    have := Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) / 2)
    have := Real.Gamma_pos_of_pos (by positivity : 0 < (((n - m : ℕ) : ℝ) + 1) / 2)
    have hpi_pow : Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((1 : ℝ) / 2) =
        Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((((n - m : ℕ) : ℝ) + 1) / 2) := by
      rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos, Nat.cast_sub hmn.le]
      congr 1; ring
    field_simp; linarith [hpi_pow]

/-- Exact evaluation of the singular $(m-1)$-orthonormal-frame kernel on $S^{n-1}$. -/
theorem integral_frameKernel_toSphere {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {e : Fin (m - 1) → EFin n} (he : Orthonormal ℝ e) :
    ∫ u : SFin n,
      1 / (1 - ∑ j : Fin (m - 1), ⟪e j, (u : EFin n)⟫ ^ 2) ^ (((n : ℝ) - (m : ℝ)) / 2) ∂σFin n =
      (m : ℝ) * TauCeti.roundSphereVolume (n - m) * EuclideanSpace.unitBallVolume m / 2 :=
  (integrable_and_integral_frameKernel hm hmn he).2

/-- Unit-ball consistency of `frameAvgCrossSection`: `frameAvgCrossSection m n e 1 = V_m`. -/
theorem frameAvgCrossSection_const_one {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {e : Fin (m - 1) → EFin n} (he : Orthonormal ℝ e) :
    frameAvgCrossSection m n e (fun _ ↦ 1) = EuclideanSpace.unitBallVolume m := by
  rw [frameAvgCrossSection_def]; simp_rw [one_pow]; rw [integral_frameKernel_toSphere hm hmn he]
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have := (TauCeti.roundSphereVolume_pos (n - m)).ne'; field_simp

/-- Averaging `frameAvgCrossSection` over $O(n)$-rotations of an orthonormal $(m-1)$-frame $e$
recovers `starThickness m n f`. -/
theorem integral_frameAvgCrossSection_eq_starThickness {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {e : Fin (m - 1) → EFin n} (he : Orthonormal ℝ e) {f : SFin n → ℝ} (hf : Continuous f) :
    ((TauCeti.orthogonalGroupMeasure n).real univ)⁻¹ *
      ∫ g : OFin n, frameAvgCrossSection m n (fun j ↦ toLIE g (e j)) f
        ∂TauCeti.orthogonalGroupMeasure n = starThickness m n f := by
  have hn : 1 ≤ n := hm.trans hmn.le; have : NeZero n := ⟨by omega⟩
  let K : SFin n → ℝ := fun w ↦
    1 / (1 - ∑ j : Fin (m - 1), ⟪e j, (w : EFin n)⟫ ^ 2) ^ (((n : ℝ) - (m : ℝ)) / 2)
  have ⟨hK_int, hK_val⟩ := integrable_and_integral_frameKernel hm hmn he
  have hK_nonneg (w : SFin n) : 0 ≤ K w := by
    have hle : ∑ j : Fin (m - 1), ⟪e j, (w : EFin n)⟫ ^ 2 ≤ 1 := by
      have hw : ‖(w : EFin n)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      simpa [hw, Real.norm_eq_abs, sq_abs] using he.sum_inner_products_le w.1
    exact div_nonneg zero_le_one (Real.rpow_nonneg (by linarith) _)
  have hrot (g : OFin n) : frameAvgCrossSection m n (fun j ↦ toLIE g (e j)) f =
      (2 / ((m : ℝ) * TauCeti.roundSphereVolume (n - m))) * ∫ w,
        f ((toLIE g).unitSphereEquiv w) ^ m * K w ∂σFin n := by
    rw [frameAvgCrossSection_def]; congr 1
    have hinv :=
      Convex.toSphere_volume_isGroupInvariantMeasure (⊤ : Subgroup (EFin n ≃ₗᵢ[ℝ] EFin n))
    rw [← hinv.integral_comp_toHomeomorphSphere (Subgroup.mem_top (toLIE g))]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only [K]
    have hgw : Convex.toHomeomorphSphere (toLIE g) w = (toLIE g).unitSphereEquiv w :=
      Subtype.ext (by simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply])
    rw [hgw, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    simp only [LinearIsometryEquiv.inner_map_map, div_eq_mul_inv, one_mul]
  simp_rw [hrot]; rw [integral_const_mul]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hf.pow m).continuousOn
  have hprod_int : Integrable (fun p : OFin n × SFin n ↦
      f ((toLIE p.1).unitSphereEquiv p.2) ^ m * K p.2)
      ((TauCeti.orthogonalGroupMeasure n).prod (σFin n)) := by
    refine Integrable.mono' ((integrable_const (max C 0)).mul_prod hK_int)
      ((((hf.pow m).comp (continuous_orthoAction n)).aestronglyMeasurable).mul
        (hK_int.aestronglyMeasurable.comp_snd)) (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hK_nonneg p.2)]
    exact mul_le_mul_of_nonneg_right ((hC _ (mem_univ _)).trans (le_max_left C 0)) (hK_nonneg p.2)
  rw [integral_integral_swap hprod_int]
  have hμO_ne : (TauCeti.orthogonalGroupMeasure n).real univ ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos (orthoMeasure_univ_ne_zero n) (measure_ne_top _ _)).ne'
  have horbit (w : SFin n) : ∫ g, f ((toLIE g).unitSphereEquiv w) ^ m * K w
      ∂TauCeti.orthogonalGroupMeasure n = ((TauCeti.orthogonalGroupMeasure n).real univ /
        TauCeti.roundSphereVolume (n - 1)) * (∫ u, f u ^ m ∂σFin n) * K w := by
    rw [integral_mul_const]
    have hm_w : Measurable (fun g : OFin n ↦ (toLIE g).unitSphereEquiv w) :=
      ((continuous_orthoAction n).comp (continuous_id.prodMk continuous_const)).measurable
    have hs1 := integral_smul_measure (μ := TauCeti.orthogonalGroupMeasure n)
      (fun g : OFin n ↦ f ((toLIE g).unitSphereEquiv w) ^ m)
      (TauCeti.orthogonalGroupMeasure n univ)⁻¹
    have hs2 := integral_smul_measure (μ := σFin n) (fun u : SFin n ↦ f u ^ m) ((σFin n) univ)⁻¹
    rw [smul_eq_mul, ENNReal.toReal_inv, ← measureReal_def] at hs1 hs2
    have h1 : ((TauCeti.orthogonalGroupMeasure n).real univ)⁻¹ *
        ∫ g, f ((toLIE g).unitSphereEquiv w) ^ m ∂TauCeti.orthogonalGroupMeasure n =
        (TauCeti.roundSphereVolume (n - 1))⁻¹ * ∫ u, f u ^ m ∂σFin n := by
      rw [← hs1, ← integral_map (f := fun u : SFin n ↦ f u ^ m) hm_w.aemeasurable
          (hf.pow m).aestronglyMeasurable,
        map_smul_inv_orthogonalGroupMeasure_unitSphereEquiv w, hs2, measureReal_def,
        σFin_univ_eq_ofReal hn, ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos (n - 1)).le]
    have h2 := congrArg ((TauCeti.orthogonalGroupMeasure n).real univ * ·) h1
    rw [← mul_assoc, mul_inv_cancel₀ hμO_ne, one_mul] at h2; rw [h2]; ring
  rw [integral_congr_ae (ae_of_all _ horbit), integral_const_mul, hK_val, starThickness_def]
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have := (TauCeti.roundSphereVolume_pos (n - 1)).ne'
  have := (TauCeti.roundSphereVolume_pos (n - m)).ne'; field_simp

/-- Spherical singular kernel identity
$\int_{S^2} (1 - \langle u, e \rangle^2)^{-1/2} \, d\sigma_2(e) = 2\pi^2$ for any unit vector
$u \in S^2 \subset \mathbb{R}^3$. -/
theorem integral_inv_sqrt_one_sub_inner_sq_fin_three (u : SFin 3) :
    ∫ e : SFin 3, (1 / Real.sqrt (1 - ⟪(u : EFin 3), (e : EFin 3)⟫ ^ 2)) ∂σFin 3 =
      2 * Real.pi ^ 2 := by
  have horth : Orthonormal ℝ (fun _ : Fin 1 ↦ (u : EFin 3)) :=
    ⟨fun _ ↦ mem_sphere_zero_iff_norm.mp u.2, fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hk := integral_frameKernel_toSphere (m := 2) (n := 3) (by decide) (by decide) horth
  push_cast at hk
  rw [roundSphereVolume_one, EuclideanSpace.unitBallVolume_two] at hk
  have heq : (∫ e : SFin 3, (1 / Real.sqrt (1 - ⟪(u : EFin 3), (e : EFin 3)⟫ ^ 2)) ∂σFin 3) =
      ∫ e : SFin 3, 1 / (1 - ∑ _ : Fin 1, ⟪(u : EFin 3), (e : EFin 3)⟫ ^ 2) ^
        (((3 : ℝ) - 2) / 2) ∂σFin 3 :=
    integral_congr_ae (ae_of_all _ fun e ↦ by
      dsimp only
      have hs : (∑ _ : Fin 1, ⟪(u : EFin 3), (e : EFin 3)⟫ ^ 2) =
          ⟪(u : EFin 3), (e : EFin 3)⟫ ^ 2 := Fin.sum_univ_one _
      rw [hs, show ((3 : ℝ) - 2) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow])
  rw [heq, hk]; ring

/-- Averaging `axisAvgCrossSection3D f e` uniformly over all unit axes $e \in S^2$ recovers
`starThickness 2 3 f`. -/
theorem integral_axisAvgCrossSection3D_eq_starThickness {f : SFin 3 → ℝ} (hf : Continuous f) :
    (1 / (4 * Real.pi)) * ∫ e : SFin 3, axisAvgCrossSection3D f e ∂σFin 3 =
      starThickness 2 3 f := by
  have horth : Orthonormal ℝ (fun _ : Fin 1 ↦ (northPole3D : EFin 3)) :=
    ⟨fun _ ↦ mem_sphere_zero_iff_norm.mp northPole3D.2,
      fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hframe := integral_frameAvgCrossSection_eq_starThickness (m := 2) (n := 3)
    (by decide) (by decide) horth hf
  have h23 (g : OFin 3) :
      frameAvgCrossSection 2 3 (fun _ : Fin 1 ↦ toLIE g (northPole3D : EFin 3)) f =
        axisAvgCrossSection3D f ((toLIE g).unitSphereEquiv northPole3D) := by
    simpa only [LinearIsometryEquiv.coe_unitSphereEquiv_apply] using
      frameAvgCrossSection_two_three ((toLIE g).unitSphereEquiv northPole3D) f
  simp_rw [h23] at hframe
  have haxis_m : StronglyMeasurable (axisAvgCrossSection3D f) := by
    have hprod_m : Measurable (fun p : SFin 3 × SFin 3 ↦
        f p.2 ^ 2 / Real.sqrt (1 - ⟪p.2.1, p.1.1⟫ ^ 2)) :=
      ((hf.pow 2).comp continuous_snd).measurable.div
        (Real.continuous_sqrt.measurable.comp (measurable_const.sub
          (((Continuous.inner (continuous_subtype_val.comp continuous_snd)
            (continuous_subtype_val.comp continuous_fst)).pow 2).measurable)))
    exact (hprod_m.stronglyMeasurable.integral_prod_right').const_mul (1 / (2 * Real.pi))
  have hm_n : Measurable (fun g : OFin 3 ↦ (toLIE g).unitSphereEquiv northPole3D) :=
    ((continuous_orthoAction 3).comp (continuous_id.prodMk continuous_const)).measurable
  have hs1 := integral_smul_measure (μ := TauCeti.orthogonalGroupMeasure 3)
    (fun g : OFin 3 ↦ axisAvgCrossSection3D f ((toLIE g).unitSphereEquiv northPole3D))
    (TauCeti.orthogonalGroupMeasure 3 univ)⁻¹
  have hs2 := integral_smul_measure (μ := σFin 3) (axisAvgCrossSection3D f) ((σFin 3) univ)⁻¹
  rw [smul_eq_mul, ENNReal.toReal_inv, ← measureReal_def] at hs1 hs2
  rw [← hs1, ← integral_map hm_n.aemeasurable haxis_m.aestronglyMeasurable,
    map_smul_inv_orthogonalGroupMeasure_unitSphereEquiv northPole3D, hs2,
    measureReal_def, σFin_univ_eq_ofReal (by decide : 1 ≤ 3),
    show (3 - 1 : ℕ) = 2 from rfl, roundSphereVolume_two,
    ENNReal.toReal_ofReal (by positivity), ← one_div] at hframe
  exact hframe

/-- On the unit ball $\overline{B}(0, 1) \subset \mathbb{R}^3$ ($n = 3, m = 2$) with unit axis
$e_1 = (0, 0, 1)$, the unnormalized $(m-1)$-frame spherical integral evaluates to
$2\pi^2 \ne \pi$, whereas `frameAvgCrossSection` recovers the exact cross-sectional area $\pi$. -/
theorem erratum_eq312_unnormalized_counterexample :
    let e : Fin 1 → EFin 3 := fun _ ↦ EuclideanSpace.single 2 1
    let f : SFin 3 → ℝ := fun _ ↦ 1
    Orthonormal ℝ e ∧
      (∫ u : SFin 3, f u ^ 2 / (1 - ∑ j : Fin 1, ⟪e j, (u : EFin 3)⟫ ^ 2) ^
        (((3 : ℝ) - (2 : ℝ)) / 2) ∂σFin 3) = 2 * Real.pi ^ 2 ∧
      2 * Real.pi ^ 2 ≠ avgCrossSection 2 3 (by decide) (Convex.starSetOfSphereFun f) ∧
      frameAvgCrossSection 2 3 e f =
        avgCrossSection 2 3 (by decide) (Convex.starSetOfSphereFun f) := by
  intro e f
  have horth : Orthonormal ℝ e :=
    ⟨fun _ ↦ by simp [e], fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have havg : avgCrossSection 2 3 (by decide) (Convex.starSetOfSphereFun f) = Real.pi := by
    rw [starSetOfSphereFun_const zero_le_one, avgCrossSection_closedBall (by decide) zero_le_one,
      EuclideanSpace.unitBallVolume_two, one_pow, mul_one]
  have hunnorm : (∫ u : SFin 3, f u ^ 2 / (1 - ∑ j : Fin 1, ⟪e j, (u : EFin 3)⟫ ^ 2) ^
      (((3 : ℝ) - (2 : ℝ)) / 2) ∂σFin 3) = 2 * Real.pi ^ 2 := by
    simp only [f, one_pow]
    have hk := integral_frameKernel_toSphere (m := 2) (n := 3) (by decide) (by decide) horth
    push_cast at hk
    rw [roundSphereVolume_one, EuclideanSpace.unitBallVolume_two] at hk
    rw [hk]; ring
  refine ⟨horth, hunnorm, ?_, ?_⟩
  · rw [havg]; nlinarith [Real.pi_gt_three]
  · rw [havg, frameAvgCrossSection_const_one (by decide) (by decide) horth,
      EuclideanSpace.unitBallVolume_two]

end Papers.arxiv_2211_09704

end

end
