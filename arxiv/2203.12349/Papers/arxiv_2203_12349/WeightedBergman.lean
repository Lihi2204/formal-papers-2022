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

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import PaperLib.Geometry.Hyperbolic.PoincareIsoperimetric.Measure

import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Weighted Bergman Spaces $A^p_\alpha(\mathbb{D})$ ($0 < p < \infty$, $\alpha > 1$)

Formalizes the measure-theoretic and function-space foundations of Section 1 of Aleksei Kulikov,
*Functionals with extrema at reproducing kernels* (`arXiv:2203.12349`):

1. **Hyperbolic measure and Möbius invariance**: `hypMeasure`
   (`Complex.poincareAreaMeasure (4 * Real.pi)`), polar/radial Fubini formulas, `discMoebius`,
   `measurePreserving_discMoebius_hypMeasure`, and `integral_comp_discMoebius_hypMeasure`.
2. **Weighted Bergman measures**: `weightedBergmanMeasure` for $\alpha > 1$, identification with
   weighted `Complex.diskAreaMeasure`, `IsProbabilityMeasure`, and radial `circleAverage` formulas.
3. **Bundled space `WeightedBergman p α`**: holomorphic functions on `Metric.ball 0 1` (vanishing
   outside) in $L^p(\mathbb{D}, (\alpha - 1)(1 - |z|^2)^\alpha\,dm)$ for all $0 < p < \infty$ and
   $\alpha > 1$, with `FunLike`, `@[ext]`, `AddCommGroup`, `Module ℂ`, `Module ℝ`, `Norm`,
   `constOne`, `monomial`, `norm_constOne`, `norm_eq_zero_iff`, and `Nontrivial`.

Möbius actions, normalized reproducing kernels, the sharp point-evaluation bound, uniform boundary
decay, and $A^2_\alpha$ Parseval live in `Papers.«arxiv-2203.12349».WeightedBergmanKernel`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2203.12349»`:

* `hypMeasure`, `discMoebius`, `measurePreserving_discMoebius_hypMeasure`,
  `integral_comp_discMoebius_hypMeasure`
* `weightedBergmanMeasure`, `weightedBergmanMeasure_univ`,
  `isProbabilityMeasure_weightedBergmanMeasure`,
  `integral_weightedBergmanMeasure_eq_integral_circleAverage`
* `WeightedBergman`, `WeightedBergman.mkOfDifferentiableOn`, `WeightedBergman.constOne`,
  `WeightedBergman.monomial`, `WeightedBergman.norm_constOne`,
  `WeightedBergman.norm_constOne_eq_zero_of_le_one`,
  `WeightedBergman.norm_monomial_rpow_eq_integral`, `WeightedBergman.norm_eq_zero_iff`

## Source correspondence

* `main.tex` (`arXiv:2203.12349`):
  - Lines 197--205: `hypMeasure`, `weightedBergmanMeasure`, `WeightedBergman`, `constOne`,
    `norm_constOne`.
  - Lines 247--248: `discMoebius`, `measurePreserving_discMoebius_hypMeasure`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2203_12349

/-! ### 1. Hyperbolic Measure and Disc Möbius Automorphisms -/

section HyperbolicMeasure

/-- The Möbius-invariant hyperbolic area measure of constant negative curvature `-4π` on
`Metric.ball (0 : ℂ) 1`, given by `dm(z) = π⁻¹ (1 - ‖z‖ ^ 2) ^ (-2) dx dy`. -/
def hypMeasure : Measure ℂ :=
  Complex.poincareAreaMeasure (4 * Real.pi)

/-- Definitional expansion of `hypMeasure`. -/
theorem hypMeasure_def : hypMeasure = Complex.poincareAreaMeasure (4 * Real.pi) :=
  rfl

/-- `hypMeasure` as a Lebesgue density measure on `ℂ`. -/
theorem hypMeasure_eq_withDensity_volume :
    hypMeasure = volume.withDensity
      ((ball (0 : ℂ) 1).indicator fun z ↦ ENNReal.ofReal (1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2))) := by
  rw [hypMeasure_def, Complex.poincareAreaMeasure_def]
  congr 2; funext z; congr 1
  rw [mul_assoc, show (4 : ℝ) / (4 * (Real.pi * (1 - ‖z‖ ^ 2) ^ 2)) =
    1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2) by field_simp]

/-- Evaluation of `hypMeasure` on a measurable set as an integral over `s ∩ Metric.ball 0 1`. -/
theorem hypMeasure_apply {s : Set ℂ} (hs : MeasurableSet s) :
    hypMeasure s =
      ∫⁻ z in s ∩ ball (0 : ℂ) 1, ENNReal.ofReal (1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2)) := by
  rw [hypMeasure_def, Complex.poincareAreaMeasure_apply (4 * Real.pi) hs]
  refine setLIntegral_congr_fun (hs.inter isOpen_ball.measurableSet) fun z _ ↦ ?_
  congr 1; field_simp

/-- `hypMeasure` is absolutely continuous with respect to Lebesgue measure on `ℂ`. -/
theorem hypMeasure_absolutelyContinuous_volume : hypMeasure ≪ volume := by
  rw [hypMeasure_def]
  exact Complex.poincareAreaMeasure_absolutelyContinuous_volume (4 * Real.pi)

/-- `hypMeasure` is concentrated on `Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_hypMeasure : ∀ᵐ z ∂hypMeasure, z ∈ ball (0 : ℂ) 1 := by
  change hypMeasure (ball (0 : ℂ) 1)ᶜ = 0
  rw [hypMeasure_apply isOpen_ball.measurableSet.compl, compl_inter_self, setLIntegral_empty]

/-- Almost every point with respect to `hypMeasure` satisfies `‖z‖ < 1`. -/
theorem ae_norm_lt_one_hypMeasure : ∀ᵐ z ∂hypMeasure, ‖z‖ < 1 :=
  ae_mem_ball_hypMeasure.mono fun _ hz ↦ mem_ball_zero_iff.mp hz

/-- Every circle `Metric.sphere (0 : ℂ) r` has `hypMeasure` zero. -/
theorem hypMeasure_sphere (r : ℝ) : hypMeasure (sphere (0 : ℂ) r) = 0 :=
  hypMeasure_absolutelyContinuous_volume (Measure.addHaar_sphere volume 0 r)

/-- Exact hyperbolic area `r ^ 2 / (1 - r ^ 2)` of `Metric.ball (0 : ℂ) r` (`0 ≤ r < 1`). -/
theorem hypMeasure_ball_zero {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    hypMeasure (ball (0 : ℂ) r) = ENNReal.ofReal (r ^ 2 / (1 - r ^ 2)) := by
  rw [hypMeasure_def,
    Complex.poincareAreaMeasure_ball_zero (by positivity : (0 : ℝ) < 4 * Real.pi) hr₀ hr₁]
  congr 1; field_simp [Real.pi_ne_zero]

/-- Exact hyperbolic area `r ^ 2 / (1 - r ^ 2)` of `Metric.closedBall (0 : ℂ) r` (`0 ≤ r < 1`). -/
theorem hypMeasure_closedBall_zero {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    hypMeasure (closedBall (0 : ℂ) r) = ENNReal.ofReal (r ^ 2 / (1 - r ^ 2)) := by
  rw [hypMeasure_def,
    Complex.poincareAreaMeasure_closedBall_zero (by positivity : (0 : ℝ) < 4 * Real.pi) hr₀ hr₁]
  congr 1; field_simp [Real.pi_ne_zero]

/-- `hypMeasure` expressed as a density over `Complex.diskAreaMeasure`. -/
theorem hypMeasure_eq_withDensity_diskAreaMeasure :
    hypMeasure =
      Complex.diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2) ^ 2)) := by
  ext s hs
  rw [hypMeasure_apply hs, withDensity_apply _ hs, Complex.diskAreaMeasure_def,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    Measure.restrict_restrict hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (hs.inter isOpen_ball.measurableSet) fun z _ ↦ ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), one_div, one_div, mul_inv]

/-- `hypMeasure` is σ-finite. -/
instance instSigmaFiniteHypMeasure : SigmaFinite hypMeasure := by
  rw [hypMeasure_eq_withDensity_diskAreaMeasure]; infer_instance

/-- Polar-coordinate Tonelli formula for `hypMeasure`. -/
theorem lintegral_hypMeasure_eq_polar {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂hypMeasure =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r / (1 - r ^ 2) ^ 2) *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 r θ) := by
  have hw_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2) ^ 2)) := by fun_prop
  rw [hypMeasure_eq_withDensity_diskAreaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hw_meas hg,
    Complex.lintegral_diskAreaMeasure_eq_polar _ (hw_meas.mul hg)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hnorm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
    simp [norm_circleMap_zero, abs_of_pos hr.1]
  have hconst :
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (1 / (1 - ‖circleMap 0 r θ‖ ^ 2) ^ 2) * g (circleMap 0 r θ) =
        ENNReal.ofReal (1 / (1 - r ^ 2) ^ 2) *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 r θ) := by
    simp_rw [hnorm]
    exact lintegral_const_mul _ (hg.comp (continuous_circleMap 0 r).measurable)
  dsimp only [Pi.mul_apply]
  rw [hconst, ← mul_assoc, ← ENNReal.ofReal_mul hr.1.le, mul_one_div]

/-- Radial `circleAverage` Fubini formula for `hypMeasure` (vector-valued form). -/
theorem integral_hypMeasure_eq_integral_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℂ → E} (hg : Integrable g hypMeasure) :
    ∫ z, g z ∂hypMeasure =
      ∫ r in Ioo (0 : ℝ) 1, (2 * r / (1 - r ^ 2) ^ 2) • Real.circleAverage g 0 r := by
  have hw_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2) ^ 2)) := by fun_prop
  have hg' : Integrable g
      (Complex.diskAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2) ^ 2))) := by
    rwa [← hypMeasure_eq_withDensity_diskAreaMeasure]
  have hsmul : Integrable (fun z ↦ (1 / (1 - ‖z‖ ^ 2) ^ 2) • g z) Complex.diskAreaMeasure := by
    rw [integrable_withDensity_iff_integrable_smul' hw_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hg'
    exact hg'.congr (Eventually.of_forall fun z ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (div_nonneg zero_le_one (sq_nonneg _))])
  rw [hypMeasure_eq_withDensity_diskAreaMeasure,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr :
      (fun z ↦ (ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2) ^ 2)).toReal • g z) =
        fun z ↦ (1 / (1 - ‖z‖ ^ 2) ^ 2) • g z := by
    funext z; rw [ENNReal.toReal_ofReal (div_nonneg zero_le_one (sq_nonneg _))]
  rw [hcongr, Complex.integral_diskAreaMeasure_eq_integral_circleAverage hsmul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hsphere : Real.circleAverage (fun z ↦ (1 / (1 - ‖z‖ ^ 2) ^ 2) • g z) 0 r =
      Real.circleAverage (fun z ↦ (1 / (1 - r ^ 2) ^ 2) • g z) 0 r := by
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    rw [show ‖z‖ = r by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hz]
  rw [hsphere, Real.circleAverage_fun_smul, smul_smul]; congr 1; ring

end HyperbolicMeasure

section DiscMoebius

/-- The disc Möbius automorphism `discMoebius w z = (z - star w) / (1 - w * z)`. -/
def discMoebius (w z : ℂ) : ℂ := (z - star w) / (1 - w * z)

/-- Definitional expansion of `discMoebius`. -/
theorem discMoebius_def (w z : ℂ) : discMoebius w z = (z - star w) / (1 - w * z) := rfl

/-- Evaluation formula for `discMoebius`. -/
@[simp, grind =]
theorem discMoebius_apply (w z : ℂ) : discMoebius w z = (z - star w) / (1 - w * z) := rfl

/-- Identification of `discMoebius w z` with Tau Ceti's scalar Möbius formula at `star w`. -/
theorem discMoebius_eq_unitDiscMoebiusFormula (w z : ℂ) :
    discMoebius w z = (z - star w) / (1 - (starRingEnd ℂ) (star w) * z) := by
  simp [discMoebius_apply]

/-- `discMoebius (-star z)` evaluates at `w` to `(w + z) / (1 + star z * w)`. -/
theorem discMoebius_neg_star_apply (z w : ℂ) :
    discMoebius (-star z) w = (w + z) / (1 + star z * w) := by
  simp [discMoebius_apply, neg_mul, sub_eq_add_neg]

/-- `discMoebius w` maps `Metric.ball (0 : ℂ) 1` into itself when `‖w‖ < 1`. -/
theorem mapsTo_ball_discMoebius {w : ℂ} (hw : ‖w‖ < 1) :
    MapsTo (discMoebius w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hsw : ‖star w‖ < 1 := by simpa using hw
  simpa only [← discMoebius_eq_unitDiscMoebiusFormula] using
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hsw

/-- `discMoebius (-w)` is the inverse of `discMoebius w` on `Metric.ball (0 : ℂ) 1`. -/
theorem discMoebius_neg_comp {w : ℂ} (hw : ‖w‖ < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    discMoebius (-w) (discMoebius w z) = z := by
  have hsw : ‖star w‖ < 1 := by simpa using hw
  have h := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hsw hz
  simpa [discMoebius_apply, discMoebius_eq_unitDiscMoebiusFormula] using h

/-- `discMoebius w` is a bijection on `Metric.ball (0 : ℂ) 1` when `‖w‖ < 1`. -/
theorem bijOn_ball_discMoebius {w : ℂ} (hw : ‖w‖ < 1) :
    BijOn (discMoebius w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  refine ⟨mapsTo_ball_discMoebius hw, fun z₁ hz₁ z₂ hz₂ h ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← discMoebius_neg_comp hw hz₁, ← discMoebius_neg_comp hw hz₂, h]
  · refine ⟨discMoebius (-w) y, mapsTo_ball_discMoebius (by simpa using hw) hy, ?_⟩
    simpa using discMoebius_neg_comp (w := -w) (by simpa using hw) hy

/-- `discMoebius w` is holomorphic on `Metric.ball (0 : ℂ) 1` when `‖w‖ < 1`. -/
theorem differentiableOn_discMoebius {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableOn ℂ (discMoebius w) (ball (0 : ℂ) 1) := by
  have hsw : ‖star w‖ < 1 := by simpa using hw
  simpa only [← discMoebius_eq_unitDiscMoebiusFormula] using
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hsw

/-- Complex derivative of `discMoebius w` wherever `1 - w * z ≠ 0`. -/
theorem hasDerivAt_discMoebius (w z : ℂ) (hz : 1 - w * z ≠ 0) :
    HasDerivAt (discMoebius w) (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 - w * z) ^ 2) z := by
  have hz' : 1 - (starRingEnd ℂ) (star w) * z ≠ 0 := by simpa using hz
  have h := TauCeti.hasDerivAt_unitDiscMoebiusFormula (star w) z hz'
  have hnum : 1 - (starRingEnd ℂ) (star w) * star w = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hfun :
      (fun ξ : ℂ ↦ (ξ - star w) / (1 - (starRingEnd ℂ) (star w) * ξ)) = discMoebius w := by
    funext ξ; exact (discMoebius_eq_unitDiscMoebiusFormula w ξ).symm
  rw [hfun, hnum] at h; simpa using h

/-- Hyperbolic defect transformation law for `discMoebius w`. -/
theorem one_sub_norm_sq_discMoebius (w z : ℂ) (hz : 1 - w * z ≠ 0) :
    1 - ‖discMoebius w z‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - w * z‖ ^ 2 := by
  have hdef := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z (star w)
  simp only [Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Complex.norm_conj] at hdef
  rw [discMoebius_apply, norm_div, div_pow, sub_div' (sq_pos_of_pos (norm_pos_iff.mpr hz)).ne',
    one_mul]
  rw [show ‖(1 : ℂ) - w * z‖ ^ 2 - ‖z - star w‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) by
    rw [Complex.star_def]; rw [hdef]; ring]

/-- Derivative modulus of `discMoebius w` on `Metric.ball (0 : ℂ) 1` when `‖w‖ < 1`. -/
theorem norm_deriv_discMoebius {w : ℂ} (hw : ‖w‖ < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (discMoebius w) z‖ = (1 - ‖w‖ ^ 2) / ‖1 - w * z‖ ^ 2 := by
  have hsw : ‖star w‖ < 1 := by simpa using hw
  have hden : 1 - w * z ≠ 0 := by
    simpa using TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hz).le hsw
  have h1w : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [_root_.norm_nonneg w]
  rw [(hasDerivAt_discMoebius w z hden).deriv, norm_div, norm_pow, Complex.norm_of_nonneg h1w]

/-- **Möbius invariance of `hypMeasure`**: for `‖w‖ < 1`, `discMoebius w` preserves `hypMeasure`. -/
theorem measurePreserving_discMoebius_hypMeasure {w : ℂ} (hw : ‖w‖ < 1) :
    MeasurePreserving (discMoebius w) hypMeasure hypMeasure := by
  have hsw : ‖star w‖ < 1 := by simpa using hw
  have hmeas : Measurable (discMoebius w) :=
    (measurable_id.sub measurable_const).div
      (measurable_const.sub (measurable_const.mul measurable_id))
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, hypMeasure_apply hs, hypMeasure_apply (hmeas hs)]
  let t : Set ℂ := discMoebius w ⁻¹' s ∩ ball (0 : ℂ) 1
  have ht_meas : MeasurableSet t := (hmeas hs).inter isOpen_ball.measurableSet
  have hbij := bijOn_ball_discMoebius hw
  have himg : discMoebius w '' t = s ∩ ball (0 : ℂ) 1 := by
    ext y; simp only [mem_image, mem_inter_iff, mem_preimage, t]
    exact ⟨fun ⟨z, ⟨hzs, hzb⟩, hy⟩ ↦ hy ▸ ⟨hzs, hbij.mapsTo hzb⟩,
      fun ⟨hys, hyb⟩ ↦ let ⟨z, hzb, hy⟩ := hbij.surjOn hyb; ⟨z, ⟨hy ▸ hys, hzb⟩, hy⟩⟩
  have hdiff : ∀ z ∈ t, DifferentiableAt ℂ (discMoebius w) z := fun z hz ↦
    (differentiableOn_discMoebius hw).differentiableAt (isOpen_ball.mem_nhds hz.2)
  have hcov := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul hdiff ht_meas
    (hbij.injOn.mono inter_subset_right)
    (fun z ↦ ENNReal.ofReal (1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2)))
  rw [himg] at hcov
  rw [hcov]
  refine setLIntegral_congr_fun ht_meas fun z hz ↦ ?_
  have hisom := TauCeti.norm_deriv_div_one_sub_norm_sq_unitDiscMoebiusFormula_of_norm_lt_one hsw
    (mem_ball_zero_iff.mp hz.2)
  have hfun : (fun ξ : ℂ ↦ (ξ - star w) / (1 - (starRingEnd ℂ) (star w) * ξ)) = discMoebius w := by
    funext ξ; exact (discMoebius_eq_unitDiscMoebiusFormula w ξ).symm
  rw [hfun, ← discMoebius_eq_unitDiscMoebiusFormula w z] at hisom
  have hisom_sq :
      ‖deriv (discMoebius w) z‖ ^ 2 / (1 - ‖discMoebius w z‖ ^ 2) ^ 2 = 1 / (1 - ‖z‖ ^ 2) ^ 2 := by
    have hsq := congrArg (· ^ 2) hisom
    rwa [div_pow, div_pow, one_pow] at hsq
  rw [show ‖deriv (discMoebius w) z‖ₑ ^ 2 = ENNReal.ofReal (‖deriv (discMoebius w) z‖ ^ 2) by
        rw [← ofReal_norm, ENNReal.ofReal_pow (_root_.norm_nonneg _)],
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  have h1z : 1 - ‖z‖ ^ 2 ≠ 0 := by
    have hlt := mem_ball_zero_iff.mp hz.2
    nlinarith [_root_.norm_nonneg z]
  have h1wz : 1 - ‖discMoebius w z‖ ^ 2 ≠ 0 := by
    have hlt := mem_ball_zero_iff.mp (mapsTo_ball_discMoebius hw hz.2)
    nlinarith [_root_.norm_nonneg (discMoebius w z)]
  field_simp [Real.pi_ne_zero, h1z, h1wz] at hisom_sq ⊢
  linarith

/-- Change of variables under `discMoebius w` for Bochner integrals on `hypMeasure`. -/
theorem integral_comp_discMoebius_hypMeasure {w : ℂ} (hw : ‖w‖ < 1) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℂ → E}
    (hg : AEStronglyMeasurable g hypMeasure) :
    ∫ z, g (discMoebius w z) ∂hypMeasure = ∫ z, g z ∂hypMeasure := by
  have hmp := measurePreserving_discMoebius_hypMeasure hw
  have himp := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)
  rw [hmp.map_eq] at himp
  exact himp.symm

end DiscMoebius

/-! ### 2. Weighted Bergman Measures -/

section WeightedBergmanMeasure

/-- The weighted Bergman measure `(α - 1) * (1 - ‖z‖ ^ 2) ^ α dm(z)` on `Metric.ball (0 : ℂ) 1`. -/
def weightedBergmanMeasure (α : ℝ) : Measure ℂ :=
  hypMeasure.withDensity (fun z ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α))

/-- Definitional expansion of `weightedBergmanMeasure`. -/
theorem weightedBergmanMeasure_def (α : ℝ) :
    weightedBergmanMeasure α =
      hypMeasure.withDensity (fun z ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α)) :=
  rfl

/-- Evaluation of `weightedBergmanMeasure α` on a measurable set. -/
theorem weightedBergmanMeasure_apply (α : ℝ) {s : Set ℂ} (hs : MeasurableSet s) :
    weightedBergmanMeasure α s =
      ∫⁻ z in s, ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α) ∂hypMeasure := by
  rw [weightedBergmanMeasure_def, withDensity_apply _ hs]

/-- `weightedBergmanMeasure α` is concentrated on `Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_weightedBergmanMeasure (α : ℝ) :
    ∀ᵐ z ∂weightedBergmanMeasure α, z ∈ ball (0 : ℂ) 1 := by
  rw [weightedBergmanMeasure_def]
  exact withDensity_absolutelyContinuous hypMeasure _ ae_mem_ball_hypMeasure

/-- Almost every point with respect to `weightedBergmanMeasure α` satisfies `‖z‖ < 1`. -/
theorem ae_norm_lt_one_weightedBergmanMeasure (α : ℝ) :
    ∀ᵐ z ∂weightedBergmanMeasure α, ‖z‖ < 1 :=
  (ae_mem_ball_weightedBergmanMeasure α).mono fun _ hz ↦ mem_ball_zero_iff.mp hz

/-- `weightedBergmanMeasure α` is absolutely continuous with respect to Lebesgue measure. -/
theorem weightedBergmanMeasure_absolutelyContinuous_volume (α : ℝ) :
    weightedBergmanMeasure α ≪ volume := by
  rw [weightedBergmanMeasure_def]
  exact (withDensity_absolutelyContinuous hypMeasure _).trans hypMeasure_absolutelyContinuous_volume

/-- `weightedBergmanMeasure α` equals `(α - 1) (1 - ‖z‖ ^ 2) ^ (α - 2) dA(z)` as a density over
`Complex.diskAreaMeasure`. -/
theorem weightedBergmanMeasure_eq_withDensity_diskAreaMeasure (α : ℝ) :
    weightedBergmanMeasure α =
      Complex.diskAreaMeasure.withDensity
        (fun z ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2))) := by
  have hm1 : Measurable (fun z : ℂ ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2) ^ 2)) := by fun_prop
  have hm2 : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α)) := by fun_prop
  rw [weightedBergmanMeasure_def, hypMeasure_eq_withDensity_diskAreaMeasure,
    ← withDensity_mul _ hm1 hm2]
  refine withDensity_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (1 - ‖z‖ ^ 2) ^ 2)]
  congr 1
  rw [show (1 / (1 - ‖z‖ ^ 2) ^ 2) * ((α - 1) * (1 - ‖z‖ ^ 2) ^ α) =
      (α - 1) * ((1 - ‖z‖ ^ 2) ^ α / (1 - ‖z‖ ^ 2) ^ 2) by ring,
    ← Real.rpow_two (1 - ‖z‖ ^ 2), ← Real.rpow_sub h1z]

/-- Polar-coordinate Tonelli formula for `weightedBergmanMeasure α` (`α > 1`). -/
theorem lintegral_weightedBergmanMeasure_eq_polar (α : ℝ) {g : ℂ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z, g z ∂weightedBergmanMeasure α =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((α - 1) * r * (1 - r ^ 2) ^ (α - 2)) *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 r θ) := by
  have hw_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2))) := by
    fun_prop
  rw [weightedBergmanMeasure_eq_withDensity_diskAreaMeasure α,
    lintegral_withDensity_eq_lintegral_mul _ hw_meas hg,
    Complex.lintegral_diskAreaMeasure_eq_polar _ (hw_meas.mul hg)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hnorm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
    simp [norm_circleMap_zero, abs_of_pos hr.1]
  have hconst :
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ((α - 1) * (1 - ‖circleMap 0 r θ‖ ^ 2) ^ (α - 2)) *
            g (circleMap 0 r θ) =
        ENNReal.ofReal ((α - 1) * (1 - r ^ 2) ^ (α - 2)) *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 r θ) := by
    simp_rw [hnorm]
    exact lintegral_const_mul _ (hg.comp (continuous_circleMap 0 r).measurable)
  dsimp only [Pi.mul_apply]
  rw [hconst, ← mul_assoc, ← ENNReal.ofReal_mul hr.1.le]; congr 2; ring

private lemma hasDerivAt_one_sub_sq_rpow {β r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ β) (-2 * β * r * (1 - r ^ 2) ^ (β - 1)) r := by
  have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  convert ((hasDerivAt_pow 2 r).const_sub 1).rpow_const (Or.inl hpos.ne') using 1
  ring

/-- Integrability of the radial Bergman density `r ↦ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)` on
`Ioo 0 R` for `α > 1` and `R ≤ 1`. -/
theorem integrableOn_radial_bergmanWeight {α R : ℝ} (hα : 1 < α) (hR : R ≤ 1) :
    IntegrableOn (fun r : ℝ ↦ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) (Ioo (0 : ℝ) R) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let F : ℝ → ℝ := fun r ↦ -((1 - r ^ 2) ^ (α - 1))
  have hcont : ContinuousOn F (Icc 0 1) :=
    ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
      fun _ _ ↦ Or.inr hα1.le).neg
  have hder : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) r := fun r hr ↦ by
    refine (hasDerivAt_one_sub_sq_rpow (β := α - 1) hr).neg.congr_deriv ?_
    rw [show α - 1 - 1 = α - 2 by ring]; ring
  have hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    have h1r : 0 < (1 - r ^ 2) ^ (α - 2) := Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _
    positivity
  have hIoo1 :
      IntegrableOn (fun r : ℝ ↦ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) (Ioo (0 : ℝ) 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact intervalIntegral.integrableOn_deriv_of_nonneg hcont hder hpos
  exact hIoo1.mono_set (Ioo_subset_Ioo_right hR)

/-- Exact integral of the radial Bergman density on `Ioo 0 R` for `α > 1` and `0 ≤ R ≤ 1`. -/
theorem integral_Ioo_radial_bergmanWeight {α R : ℝ} (hα : 1 < α) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    ∫ r in Ioo (0 : ℝ) R, 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) =
      1 - (1 - R ^ 2) ^ (α - 1) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let F : ℝ → ℝ := fun r ↦ -((1 - r ^ 2) ^ (α - 1))
  have hcont : ContinuousOn F (Icc 0 R) :=
    ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
      fun _ _ ↦ Or.inr hα1.le).neg
  have hder : ∀ r ∈ Ioo (0 : ℝ) R,
      HasDerivAt F (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) r := fun r hr ↦ by
    refine (hasDerivAt_one_sub_sq_rpow (β := α - 1) ⟨hr.1, hr.2.trans_le hR1⟩).neg.congr_deriv ?_
    rw [show α - 1 - 1 = α - 2 by ring]; ring
  have hint :
      IntervalIntegrable (fun r : ℝ ↦ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hR0).mpr
      (integrableOn_radial_bergmanWeight hα hR1)
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR0 hcont hder hint]
  simp [F]; ring

/-- Total mass of `weightedBergmanMeasure α` is `1` for every `α > 1`. -/
theorem weightedBergmanMeasure_univ {α : ℝ} (hα : 1 < α) :
    weightedBergmanMeasure α univ = 1 := by
  rw [← lintegral_one, lintegral_weightedBergmanMeasure_eq_polar α measurable_const]
  have htheta : ∫⁻ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞) = ENNReal.ofReal (2 * Real.pi) := by
    rw [setLIntegral_one, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
  simp_rw [htheta]
  have hmul :
      ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((α - 1) * r * (1 - r ^ 2) ^ (α - 2)) * ENNReal.ofReal (2 * Real.pi) =
        ENNReal.ofReal Real.pi *
          ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    have h1r : 0 < (1 - r ^ 2) ^ (α - 2) := Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul Real.pi_pos.le]
    congr 1; ring
  have hrad_int :
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) = 1 := by
    have hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) := fun r hr ↦ by
      have hr0 : 0 < r := hr.1
      have h1r : 0 < (1 - r ^ 2) ^ (α - 2) := Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _
      have hα1 : 0 < α - 1 := sub_pos.mpr hα
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_radial_bergmanWeight hα le_rfl)
        (ae_restrict_of_forall_mem measurableSet_Ioo hpos),
      integral_Ioo_radial_bergmanWeight hα zero_le_one le_rfl]
    simp [Real.zero_rpow (sub_pos.mpr hα).ne']
  rw [hmul, hrad_int, mul_one, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    inv_mul_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one]

/-- `weightedBergmanMeasure α` is a probability measure for every `α > 1`. -/
theorem isProbabilityMeasure_weightedBergmanMeasure {α : ℝ} (hα : 1 < α) :
    IsProbabilityMeasure (weightedBergmanMeasure α) :=
  ⟨weightedBergmanMeasure_univ hα⟩

/-- Instance version of `isProbabilityMeasure_weightedBergmanMeasure` for `[Fact (1 < α)]`. -/
instance instIsProbabilityMeasureWeightedBergmanMeasure (α : ℝ) [Fact (1 < α)] :
    IsProbabilityMeasure (weightedBergmanMeasure α) :=
  isProbabilityMeasure_weightedBergmanMeasure Fact.out

/-- `weightedBergmanMeasure α` is zero when `α ≤ 1`. -/
theorem weightedBergmanMeasure_eq_zero_of_le_one {α : ℝ} (hα : α ≤ 1) :
    weightedBergmanMeasure α = 0 := by
  rw [weightedBergmanMeasure_def]
  have hzero : (fun z : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α)) =ᵐ[hypMeasure] 0 := by
    filter_upwards [ae_norm_lt_one_hypMeasure] with z hz
    have h1z : 0 ≤ (1 - ‖z‖ ^ 2) ^ α := Real.rpow_nonneg (by nlinarith [_root_.norm_nonneg z]) _
    have hle : (α - 1) * (1 - ‖z‖ ^ 2) ^ α ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα) h1z
    simp [ENNReal.ofReal_eq_zero.mpr hle]
  rw [withDensity_congr_ae hzero, withDensity_zero]

/-- `weightedBergmanMeasure α` is finite for all `α : ℝ`. -/
instance instIsFiniteMeasureWeightedBergmanMeasure (α : ℝ) :
    IsFiniteMeasure (weightedBergmanMeasure α) := by
  rcases le_or_gt α 1 with hα | hα
  · rw [weightedBergmanMeasure_eq_zero_of_le_one hα]; infer_instance
  · have := isProbabilityMeasure_weightedBergmanMeasure hα; infer_instance

/-- At `α = 2`, `weightedBergmanMeasure 2` equals `Complex.diskAreaMeasure`. -/
theorem weightedBergmanMeasure_two : weightedBergmanMeasure 2 = Complex.diskAreaMeasure := by
  rw [weightedBergmanMeasure_eq_withDensity_diskAreaMeasure 2]
  have hone : (fun z : ℂ ↦ ENNReal.ofReal ((2 - 1 : ℝ) * (1 - ‖z‖ ^ 2) ^ ((2 : ℝ) - 2))) =ᵐ[
      Complex.diskAreaMeasure] 1 := by
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with _ _
    norm_num
  rw [withDensity_congr_ae hone, withDensity_one]

private lemma integrable_weightedBergman_iff_integrable_diskAreaMeasure {α : ℝ} (hα : 1 < α)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℂ → E} :
    Integrable g (weightedBergmanMeasure α) ↔
      Integrable (fun z ↦ ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2)) • g z)
        Complex.diskAreaMeasure := by
  have hw_meas :
      Measurable (fun z : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2))) := by
    fun_prop
  rw [weightedBergmanMeasure_eq_withDensity_diskAreaMeasure α,
    integrable_withDensity_iff_integrable_smul' hw_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (sub_pos.mpr hα).le (Real.rpow_nonneg h1z.le _))]

/-- Radial `circleAverage` integrability for `weightedBergmanMeasure α` (`α > 1`). -/
theorem integrableOn_radial_circleAverage_weightedBergman {α : ℝ} (hα : 1 < α) {g : ℂ → ℝ}
    (hg : Integrable g (weightedBergmanMeasure α)) :
    IntegrableOn
      (fun r : ℝ ↦ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) * Real.circleAverage g 0 r)
      (Ioo (0 : ℝ) 1) volume := by
  have hrad := Complex.integrableOn_radial_circleAverage
    ((integrable_weightedBergman_iff_integrable_diskAreaMeasure hα).mp hg)
  refine hrad.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
  have hsphere : Real.circleAverage (fun z ↦ ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2)) • g z) 0 r =
      Real.circleAverage (fun z ↦ ((α - 1) * (1 - r ^ 2) ^ (α - 2)) • g z) 0 r := by
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    rw [show ‖z‖ = r by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hz]
  dsimp only
  rw [hsphere, Real.circleAverage_fun_smul, smul_eq_mul]; ring

/-- Radial `circleAverage` Fubini formula for `weightedBergmanMeasure α` (`α > 1`). -/
theorem integral_weightedBergmanMeasure_eq_integral_circleAverage {α : ℝ} (hα : 1 < α)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℂ → E}
    (hg : Integrable g (weightedBergmanMeasure α)) :
    ∫ z, g z ∂weightedBergmanMeasure α =
      ∫ r in Ioo (0 : ℝ) 1,
        (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) • Real.circleAverage g 0 r := by
  have hw_meas :
      Measurable (fun z : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2))) := by
    fun_prop
  have hsmul := (integrable_weightedBergman_iff_integrable_diskAreaMeasure hα).mp hg
  rw [weightedBergmanMeasure_eq_withDensity_diskAreaMeasure α,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr :
      (fun z ↦ (ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2))).toReal • g z) =ᵐ[
        Complex.diskAreaMeasure]
        fun z ↦ ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2)) • g z := by
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
    rw [ENNReal.toReal_ofReal (mul_nonneg (sub_pos.mpr hα).le (Real.rpow_nonneg h1z.le _))]
  rw [integral_congr_ae hcongr, Complex.integral_diskAreaMeasure_eq_integral_circleAverage hsmul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hsphere : Real.circleAverage (fun z ↦ ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2)) • g z) 0 r =
      Real.circleAverage (fun z ↦ ((α - 1) * (1 - r ^ 2) ^ (α - 2)) • g z) 0 r := by
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    rw [show ‖z‖ = r by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hz]
  rw [hsphere, Real.circleAverage_fun_smul, smul_smul]; congr 1; ring

/-- Radial `circleAverage` Fubini formula on `Metric.ball 0 R` (`R ≤ 1`) for
`weightedBergmanMeasure α` (`α > 1`). -/
theorem setIntegral_ball_weightedBergmanMeasure_eq_circleAverage {α : ℝ} (hα : 1 < α)
    {R : ℝ} (hR : R ≤ 1) {g : ℂ → ℝ} (hg : Integrable g (weightedBergmanMeasure α)) :
    ∫ z in ball (0 : ℂ) R, g z ∂weightedBergmanMeasure α =
      ∫ r in Ioo (0 : ℝ) R,
        2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) * Real.circleAverage g 0 r := by
  have hw_meas :
      Measurable (fun z : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2))) := by
    fun_prop
  have hsmul := (integrable_weightedBergman_iff_integrable_diskAreaMeasure hα).mp hg
  have hsmul_ball :
      IntegrableOn (fun z ↦ ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2)) * g z) (ball (0 : ℂ) R) volume :=
    ((Complex.integrable_diskAreaMeasure_iff.mp hsmul).mono_set (ball_subset_ball hR)).congr_fun
      (fun _ _ ↦ by simp [smul_eq_mul]) isOpen_ball.measurableSet
  rw [weightedBergmanMeasure_eq_withDensity_diskAreaMeasure α,
    restrict_withDensity isOpen_ball.measurableSet,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr :
      (fun z ↦ (ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2))).toReal • g z) =ᵐ[
        Complex.diskAreaMeasure.restrict (ball (0 : ℂ) R)]
        fun z ↦ ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2)) * g z := by
    filter_upwards [ae_restrict_of_ae Complex.ae_mem_ball_diskAreaMeasure] with z hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
    rw [ENNReal.toReal_ofReal (mul_nonneg (sub_pos.mpr hα).le (Real.rpow_nonneg h1z.le _)),
      smul_eq_mul]
  rw [integral_congr_ae hcongr,
    Complex.setIntegral_ball_diskAreaMeasure_eq_circleAverage hR hsmul_ball]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hsphere : Real.circleAverage (fun z ↦ ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2)) * g z) 0 r =
      Real.circleAverage (fun z ↦ ((α - 1) * (1 - r ^ 2) ^ (α - 2)) • g z) 0 r := by
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    rw [show ‖z‖ = r by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hz, smul_eq_mul]
  rw [hsphere, Real.circleAverage_fun_smul, smul_eq_mul, smul_eq_mul]; ring

end WeightedBergmanMeasure

/-! ### 3. The Weighted Bergman Space `WeightedBergman p α` -/

/-- The weighted Bergman space $A^p_\alpha(\mathbb{D})$ of holomorphic functions on
`Metric.ball (0 : ℂ) 1` (normalized to `0` outside `Metric.ball (0 : ℂ) 1`) such that
`z ↦ ‖f z‖ ^ p` is integrable against `weightedBergmanMeasure α`. -/
structure WeightedBergman (p α : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- `L^p` integrability against `weightedBergmanMeasure α`. -/
  integrable_norm_rpow' : Integrable (fun z ↦ ‖toFun z‖ ^ p) (weightedBergmanMeasure α)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace WeightedBergman

/-- Any function continuous on `Metric.ball (0 : ℂ) 1` is `AEStronglyMeasurable` with respect to
`weightedBergmanMeasure α`. -/
theorem aestronglyMeasurable_of_continuousOn_ball {α : ℝ} {E : Type*}
    [NormedAddCommGroup E] {h : ℂ → E} (hh : ContinuousOn h (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable h (weightedBergmanMeasure α) := by
  have hres : AEStronglyMeasurable h ((weightedBergmanMeasure α).restrict (ball (0 : ℂ) 1)) :=
    hh.aestronglyMeasurable isOpen_ball.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem_ball_weightedBergmanMeasure α)] at hres

section BasicAPI

variable {p α : ℝ}

/-- `FunLike` instance viewing an element of `WeightedBergman p α` as a function `ℂ → ℂ`. -/
instance instFunLike : FunLike (WeightedBergman p α) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hi : Integrable (fun z ↦ ‖f z‖ ^ p) (weightedBergmanMeasure α))
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hi, h0⟩ : WeightedBergman p α) z = f z :=
  rfl

/-- Every element of `WeightedBergman p α` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : WeightedBergman p α) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn'

/-- Every element of `WeightedBergman p α` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : WeightedBergman p α) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Every element of `WeightedBergman p α` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : WeightedBergman p α) : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn.analyticOnNhd isOpen_ball

/-- Every element of `WeightedBergman p α` satisfies `Integrable (‖f ·‖ ^ p)
(weightedBergmanMeasure α)`. -/
theorem integrable_norm_rpow (f : WeightedBergman p α) :
    Integrable (fun z ↦ ‖f z‖ ^ p) (weightedBergmanMeasure α) :=
  f.integrable_norm_rpow'

/-- Every element of `WeightedBergman p α` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem apply_of_notMem (f : WeightedBergman p α) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f z = 0 :=
  f.eq_zero_of_notMem' hz

/-- Two elements of `WeightedBergman p α` are equal iff they agree on `Metric.ball (0 : ℂ) 1`. -/
@[ext]
theorem ext {f g : WeightedBergman p α} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Construct an element of `WeightedBergman p α` from any holomorphic function on
`Metric.ball (0 : ℂ) 1` with `z ↦ ‖f z‖ ^ p` integrable against `weightedBergmanMeasure α`. -/
def mkOfDifferentiableOn (p α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hi : Integrable (fun z ↦ ‖f z‖ ^ p) (weightedBergmanMeasure α)) : WeightedBergman p α where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  integrable_norm_rpow' :=
    hi.congr ((ae_mem_ball_weightedBergmanMeasure α).mono fun _ hz ↦ by simp [indicator_of_mem hz])
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

/-- Definitional expansion of `WeightedBergman.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (p α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hi : Integrable (fun z ↦ ‖f z‖ ^ p) (weightedBergmanMeasure α)) (z : ℂ) :
    mkOfDifferentiableOn p α f hf hi z = (ball (0 : ℂ) 1).indicator f z :=
  rfl

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (p α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hi : Integrable (fun z ↦ ‖f z‖ ^ p) (weightedBergmanMeasure α))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p α f hf hi z = f z :=
  indicator_of_mem hz f

/-- Outside `Metric.ball (0 : ℂ) 1`, `mkOfDifferentiableOn` vanishes. -/
@[grind =]
theorem mkOfDifferentiableOn_apply_of_notMem (p α : ℝ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hi : Integrable (fun z ↦ ‖f z‖ ^ p) (weightedBergmanMeasure α))
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn p α f hf hi z = 0 :=
  indicator_of_notMem hz f

/-- Zero element of `WeightedBergman p α`. -/
instance instZero : Zero (WeightedBergman p α) where
  zero := ⟨0, differentiableOn_const 0, by simp, fun _ _ ↦ rfl⟩

/-- Negation on `WeightedBergman p α`. -/
instance instNeg : Neg (WeightedBergman p α) where
  neg f := ⟨-f, f.differentiableOn.neg, by simpa using f.integrable_norm_rpow,
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Complex scalar multiplication on `WeightedBergman p α`. -/
instance instSMulComplex : SMul ℂ (WeightedBergman p α) where
  smul c f := ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c, by
    simpa [smul_eq_mul, norm_mul, Real.mul_rpow (_root_.norm_nonneg c) (_root_.norm_nonneg _)] using
      f.integrable_norm_rpow.const_mul (‖c‖ ^ p),
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Real scalar multiplication on `WeightedBergman p α`. -/
instance instSMulReal : SMul ℝ (WeightedBergman p α) where
  smul c f := ⟨fun z ↦ (c : ℂ) * f z, (differentiableOn_const (c : ℂ)).mul f.differentiableOn, by
    have hcongr : (fun z ↦ ‖(c : ℂ) * f z‖ ^ p) = fun z ↦ |c| ^ p * ‖f z‖ ^ p := by
      funext z
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Real.mul_rpow (abs_nonneg c) (_root_.norm_nonneg _)]
    rw [hcongr]
    exact f.integrable_norm_rpow.const_mul (|c| ^ p),
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : WeightedBergman p α) z = 0 := rfl
@[simp, grind =] theorem neg_apply (f : WeightedBergman p α) (z : ℂ) : (-f) z = -f z := rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (f : WeightedBergman p α) (z : ℂ) :
    (c • f) z = c * f z := rfl
@[simp, grind =] theorem real_smul_apply (c : ℝ) (f : WeightedBergman p α) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := rfl

/-- The canonical $A^p_\alpha$ quasi-norm (norm for `1 ≤ p`) on `WeightedBergman p α`. -/
instance instNorm : Norm (WeightedBergman p α) where
  norm f := (∫ z, ‖f z‖ ^ p ∂weightedBergmanMeasure α) ^ (1 / p)

/-- Definitional expansion of `‖f‖` on `WeightedBergman p α`. -/
theorem norm_def (f : WeightedBergman p α) :
    ‖f‖ = (∫ z, ‖f z‖ ^ p ∂weightedBergmanMeasure α) ^ (1 / p) := rfl

/-- Nonnegativity of `‖f‖` on `WeightedBergman p α`. -/
theorem norm_nonneg (f : WeightedBergman p α) : 0 ≤ ‖f‖ :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p) _

/-- Negation invariance of `‖f‖` on `WeightedBergman p α`. -/
@[simp]
theorem norm_neg (f : WeightedBergman p α) : ‖-f‖ = ‖f‖ := by simp [norm_def]

/-- Formula `‖f‖ ^ p = ∫ z, ‖f z‖ ^ p ∂weightedBergmanMeasure α` for `0 < p`. -/
theorem norm_rpow_eq_integral {p α : ℝ} (hp : 0 < p) (f : WeightedBergman p α) :
    ‖f‖ ^ p = ∫ z, ‖f z‖ ^ p ∂weightedBergmanMeasure α := by
  have hint_nn : 0 ≤ ∫ z, ‖f z‖ ^ p ∂weightedBergmanMeasure α :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p
  rw [norm_def, ← Real.rpow_mul hint_nn, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The constant function `1` on `Metric.ball (0 : ℂ) 1`. -/
def constOne (p α : ℝ) : WeightedBergman p α :=
  mkOfDifferentiableOn p α (fun _ ↦ 1) (differentiableOn_const 1) (by simp)

/-- Definitional expansion of `WeightedBergman.constOne`. -/
theorem constOne_def (p α : ℝ) (z : ℂ) :
    constOne p α z = (ball (0 : ℂ) 1).indicator (fun _ ↦ (1 : ℂ)) z := rfl

@[simp, grind =]
theorem constOne_apply_of_mem (p α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    constOne p α z = 1 := mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `constOne p α` vanishes. -/
@[grind =]
theorem constOne_apply_of_notMem (p α : ℝ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    constOne p α z = 0 := mkOfDifferentiableOn_apply_of_notMem p α _ _ _ hz

/-- `WeightedBergman p α` is nontrivial for all `p α : ℝ` (witnessed by `constOne p α ≠ 0`). -/
instance instNontrivial : Nontrivial (WeightedBergman p α) :=
  ⟨⟨constOne p α, 0, fun h ↦ by
    have h0 := congrArg (fun f : WeightedBergman p α ↦ f 0) h
    simp [mem_ball_self zero_lt_one] at h0⟩⟩

/-- The analytic monomial `z ↦ z ^ n` in `WeightedBergman p α` for `0 ≤ p`. -/
def monomial (p α : ℝ) (hp : 0 ≤ p) (n : ℕ) : WeightedBergman p α :=
  mkOfDifferentiableOn p α (fun z ↦ z ^ n) (differentiableOn_pow n) <| by
    refine (integrable_const (1 : ℝ)).mono'
      (aestronglyMeasurable_of_continuousOn_ball
        ((continuous_pow n).continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp)) ?_
    filter_upwards [ae_mem_ball_weightedBergmanMeasure α] with z hz
    have hle : ‖z ^ n‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (_root_.norm_nonneg z) (mem_ball_zero_iff.mp hz).le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
    exact (Real.rpow_le_rpow (_root_.norm_nonneg _) hle hp).trans_eq (Real.one_rpow p)

/-- Definitional expansion of `WeightedBergman.monomial`. -/
theorem monomial_def (p α : ℝ) (hp : 0 ≤ p) (n : ℕ) (z : ℂ) :
    monomial p α hp n z = (ball (0 : ℂ) 1).indicator (fun w ↦ w ^ n) z := rfl

@[simp, grind =]
theorem monomial_apply_of_mem (p α : ℝ) (hp : 0 ≤ p) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    monomial p α hp n z = z ^ n := mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `monomial p α hp n` vanishes. -/
@[grind =]
theorem monomial_apply_of_notMem (p α : ℝ) (hp : 0 ≤ p) (n : ℕ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    monomial p α hp n z = 0 := mkOfDifferentiableOn_apply_of_notMem p α _ _ _ hz

/-- `constOne p α` has norm `1` for every `0 < p` and `α > 1`. -/
theorem norm_constOne {p α : ℝ} (hp : 0 < p) (hα : 1 < α) : ‖constOne p α‖ = 1 := by
  have h1 : ‖constOne p α‖ ^ p = 1 := by
    rw [norm_rpow_eq_integral hp]
    have hcongr : (fun z ↦ ‖constOne p α z‖ ^ p) =ᵐ[weightedBergmanMeasure α] fun _ ↦ 1 := by
      filter_upwards [ae_mem_ball_weightedBergmanMeasure α] with z hz; simp [hz]
    rw [integral_congr_ae hcongr, integral_const, Measure.real_def,
      weightedBergmanMeasure_univ hα, ENNReal.toReal_one, one_smul]
  exact Real.rpow_left_injOn hp.ne' (norm_nonneg _) zero_le_one (by simpa using h1)

/-- Sharpness witness for `1 < α`: when `α ≤ 1`, `weightedBergmanMeasure α = 0` so `‖constOne p α‖`
collapses to `0` even though `constOne p α ≠ 0`. -/
theorem norm_constOne_eq_zero_of_le_one {p α : ℝ} (hp : 0 < p) (hα : α ≤ 1) :
    ‖constOne p α‖ = 0 := by
  rw [norm_def, weightedBergmanMeasure_eq_zero_of_le_one hα, integral_zero_measure,
    Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- Explicit radial integral formula for `‖monomial p α hp.le n‖ ^ p` (`0 < p`, `1 < α`). -/
theorem norm_monomial_rpow_eq_integral {p α : ℝ} (hp : 0 < p) (hα : 1 < α) (n : ℕ) :
    ‖monomial p α hp.le n‖ ^ p =
      ∫ r in (0 : ℝ)..1, 2 * (α - 1) * r ^ ((n : ℝ) * p + 1) * (1 - r ^ 2) ^ (α - 2) := by
  rw [norm_rpow_eq_integral hp,
    integral_weightedBergmanMeasure_eq_integral_circleAverage hα
      (monomial p α hp.le n).integrable_norm_rpow]
  have hcongr :
      ∀ r ∈ Ioo (0 : ℝ) 1,
        (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) •
            Real.circleAverage (fun z ↦ ‖monomial p α hp.le n z‖ ^ p) 0 r =
          2 * (α - 1) * r ^ ((n : ℝ) * p + 1) * (1 - r ^ 2) ^ (α - 2) := by
    intro r ⟨hr0, hr1⟩
    have havg : Real.circleAverage (fun z ↦ ‖monomial p α hp.le n z‖ ^ p) 0 r =
        Real.circleAverage (fun _ ↦ r ^ ((n : ℝ) * p)) 0 r := by
      refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
      have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hz
      have hzb : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzn]; exact hr1
      rw [monomial_apply_of_mem _ _ _ _ hzb, norm_pow, hzn, ← Real.rpow_natCast,
        ← Real.rpow_mul hr0.le]
    rw [havg, Real.circleAverage_const, smul_eq_mul]
    have hpow : r ^ ((n : ℝ) * p + 1) = r * r ^ ((n : ℝ) * p) := by
      rw [Real.rpow_add hr0, Real.rpow_one, mul_comm]
    rw [hpow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Definite vanishing criterion for `WeightedBergman p α` (`0 < p`, `1 < α`). -/
theorem norm_eq_zero_iff {p α : ℝ} (hp : 0 < p) (hα : 1 < α) (f : WeightedBergman p α) :
    ‖f‖ = 0 ↔ f = 0 := by
  constructor
  · intro hf
    have hint0 : ∫ z, ‖f z‖ ^ p ∂weightedBergmanMeasure α = 0 := by
      rw [← norm_rpow_eq_integral hp f, hf, Real.zero_rpow hp.ne']
    have hae : (fun z ↦ ‖f z‖ ^ p) =ᵐ[weightedBergmanMeasure α] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)
        f.integrable_norm_rpow).mp hint0
    have hw_meas :
        Measurable (fun z : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2))) := by
      fun_prop
    have hw_ne_zero :
        ∀ᵐ z ∂Complex.diskAreaMeasure,
          ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 2)) ≠ 0 := by
      filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
      exact (ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hα) (Real.rpow_pos_of_pos h1z _))).ne'
    rw [weightedBergmanMeasure_eq_withDensity_diskAreaMeasure α,
      withDensity_ae_eq hw_meas.aemeasurable hw_ne_zero, Complex.diskAreaMeasure_def] at hae
    have hpi_ne : ENNReal.ofReal Real.pi⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
    have hae_vol := Measure.absolutelyContinuous_smul hpi_ne hae
    have hcont_rpow : ContinuousOn (fun z ↦ ‖f z‖ ^ p) (ball (0 : ℂ) 1) :=
      f.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le
    have heq_on := Measure.eqOn_open_of_ae_eq hae_vol isOpen_ball hcont_rpow continuousOn_const
    ext z hz
    have hzp := heq_on hz
    simp only [Pi.zero_apply] at hzp
    rw [zero_apply, ← _root_.norm_eq_zero]
    exact (Real.rpow_eq_zero (_root_.norm_nonneg _) hp.ne').mp hzp
  · rintro rfl
    have h0 : ∫ z, ‖(0 : WeightedBergman p α) z‖ ^ p ∂weightedBergmanMeasure α = 0 := by
      simp [Real.zero_rpow hp.ne']
    rw [norm_def, h0, Real.zero_rpow (one_div_ne_zero hp.ne')]

end BasicAPI

section Algebraic

private lemma rpow_add_le_mul_rpow_add_rpow {p a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc
    (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hmax hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
      · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]

variable {p α : ℝ} [Fact (0 < p)]

private lemma hp_pos : (0 : ℝ) < p := Fact.out

/-- Addition on `WeightedBergman p α` (`0 < p`). -/
instance instAdd : Add (WeightedBergman p α) where
  add f g :=
    ⟨f + g, f.differentiableOn.add g.differentiableOn, by
      refine ((f.integrable_norm_rpow.add g.integrable_norm_rpow).const_mul (2 ^ p)).mono'
        (aestronglyMeasurable_of_continuousOn_ball
          ((f.continuousOn.add g.continuousOn).norm.rpow_const fun _ _ ↦
            Or.inr (hp_pos (p := p)).le)) ?_
      filter_upwards [ae_mem_ball_weightedBergmanMeasure α] with z _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
      calc
        ‖f z + g z‖ ^ p ≤ (‖f z‖ + ‖g z‖) ^ p :=
          Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_add_le _ _) (hp_pos (p := p)).le
        _ ≤ 2 ^ p * (‖f z‖ ^ p + ‖g z‖ ^ p) :=
          rpow_add_le_mul_rpow_add_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _)
            (hp_pos (p := p)).le,
      fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Subtraction on `WeightedBergman p α` (`0 < p`). -/
instance instSub : Sub (WeightedBergman p α) where
  sub f g :=
    ⟨f - g, f.differentiableOn.sub g.differentiableOn, by
      refine ((f.integrable_norm_rpow.add g.integrable_norm_rpow).const_mul (2 ^ p)).mono'
        (aestronglyMeasurable_of_continuousOn_ball
          ((f.continuousOn.sub g.continuousOn).norm.rpow_const fun _ _ ↦
            Or.inr (hp_pos (p := p)).le)) ?_
      filter_upwards [ae_mem_ball_weightedBergmanMeasure α] with z _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
      calc
        ‖f z - g z‖ ^ p ≤ (‖f z‖ + ‖g z‖) ^ p :=
          Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_sub_le _ _) (hp_pos (p := p)).le
        _ ≤ 2 ^ p * (‖f z‖ ^ p + ‖g z‖ ^ p) :=
          rpow_add_le_mul_rpow_add_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _)
            (hp_pos (p := p)).le,
      fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

@[simp, grind =] theorem add_apply (f g : WeightedBergman p α) (z : ℂ) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] theorem sub_apply (f g : WeightedBergman p α) (z : ℂ) :
    (f - g) z = f z - g z := rfl

/-- `AddCommGroup` structure on `WeightedBergman p α` (`0 < p`). -/
instance instAddCommGroup : AddCommGroup (WeightedBergman p α) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex `Module` structure on `WeightedBergman p α` (`0 < p`). -/
instance instModuleComplex : Module ℂ (WeightedBergman p α) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real `Module` structure on `WeightedBergman p α` (`0 < p`). -/
instance instModuleReal : Module ℝ (WeightedBergman p α) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → WeightedBergman p α` (`0 < p`). -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (WeightedBergman p α) where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

/-- The zero element has norm `0` in `WeightedBergman p α` (`0 < p`). -/
@[simp]
theorem norm_zero : ‖(0 : WeightedBergman p α)‖ = 0 := by
  have hp : 0 < p := hp_pos
  have h0 : ∫ z, ‖(0 : WeightedBergman p α) z‖ ^ p ∂weightedBergmanMeasure α = 0 := by
    simp [Real.zero_rpow hp.ne']
  rw [norm_def, h0, Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- Absolute homogeneity of `‖·‖` under complex scalar multiplication (`0 < p`). -/
@[simp]
theorem norm_smul (c : ℂ) (f : WeightedBergman p α) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  have hp : 0 < p := hp_pos
  have hint_nn : 0 ≤ ∫ z, ‖f z‖ ^ p ∂weightedBergmanMeasure α :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p
  have hpow :
      ∫ z, ‖(c • f) z‖ ^ p ∂weightedBergmanMeasure α =
        ‖c‖ ^ p * ∫ z, ‖f z‖ ^ p ∂weightedBergmanMeasure α := by
    simp_rw [smul_apply, norm_mul, Real.mul_rpow (_root_.norm_nonneg c) (_root_.norm_nonneg _),
      integral_const_mul]
  rw [norm_def, hpow, Real.mul_rpow (Real.rpow_nonneg (_root_.norm_nonneg c) p) hint_nn,
    ← Real.rpow_mul (_root_.norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one, norm_def]

/-- Absolute homogeneity of `‖·‖` under real scalar multiplication (`0 < p`). -/
@[simp]
theorem norm_real_smul (c : ℝ) (f : WeightedBergman p α) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  have hsmul : c • f = (c : ℂ) • f := by ext z _; simp
  rw [hsmul, norm_smul, Complex.norm_real]

/-- Scoped `Fact (0 < (2 : ℝ))` instance for `WeightedBergman 2 α`. -/
scoped instance instFactZeroLtTwoReal : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

end Algebraic

end WeightedBergman

end Papers.arxiv_2203_12349
