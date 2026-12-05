module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Akhavan, Evgenii Chzhen, Massimiliano
   Pontil, Alexandre B. Tsybakov, "A gradient estimator via L1-randomization for online
   zero-order optimization with two point feedback", arXiv:2205.13910,
   https://arxiv.org/abs/2205.13910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2205_13910.Defs
public import Papers.arxiv_2205_13910.L1Geometry
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gamma.Pi

/-!
# $\ell_1$-Ball and $\ell_1$-Sphere Distributions, Factorizations, and Moment Bounds

Distributional representations and moment bounds for the uniform measures on the unit
$\ell_1$-ball $B_1^d$ and unit $\ell_1$-sphere $\partial B_1^d$ via i.i.d. centered unit-scale
Laplace random variables.

## Main declarations

- `laplaceProductMeasure`, `isProbabilityMeasure_laplaceProductMeasure`,
  `ae_coord_ne_zero_laplaceProductMeasure`, `ae_lpNorm_one_pos_laplaceProductMeasure`,
  `laplace_eq_rademacher_mul_gamma`: i.i.d. standard Laplace product measure and Rademacher–Gamma
  factorization.
- `laplaceInverseCDF_pushforward`, `laplaceLitSample`, `laplaceLitSample_nonneg_on_Ioo`,
  `laplaceLitSample_pushforward_ne_laplaceMeasure`: inverse transform sampling for the standard
  Laplace distribution and discrepancy witness for the literal formula in Section 2.
- `schechtmanZinn_joint`, `schechtmanZinn_sphere`, `schechtmanZinn_radius`,
  `schechtmanZinn_indepFun`: Schechtman–Zinn polar factorization of i.i.d. Laplace variables into
  the uniform distribution on $\partial B_1^d$ and an independent $\mathrm{Gamma}(d, 1)$ radius.
- `bartheGuedonMendelsonNaor_joint`, `bartheGuedonMendelsonNaor_ball`,
  `bartheGuedonMendelsonNaor_indepFun`: Barthe–Guédon–Mendelson–Naor representation of the
  uniform distribution on $B_1^d$ and independence from the normalizing $\ell_1$-radius.
- `gamma_add_one_le_rpow_self`, `integrable_lpNorm_uniformL1BallMeasure`,
  `integrable_lpNorm_rpow_laplaceProductMeasure`, `integral_lpNorm_uniformL1BallMeasure_le`,
  `integrable_norm_sq_uniformL1SphereMeasure`, `integral_norm_sq_uniformL1SphereMeasure`:
  Gamma bound $\Gamma(q + 1) \le q^q$ and uniform $\ell_q$/$\ell_2$ moment bounds on $B_1^d$ and
  $\partial B_1^d$.

## Source correspondence

- `neurips_submission.tex` (`arXiv:2205.13910`):
  Section 2 (Computational aspects: inverse transform sampling), Section 4 (Lemma 2
  `eq:moments_uniform_l1`), and Appendix (Schechtman–Zinn `eq:SZ90` and Lemma `lem:2ndmoment_l1`).

## Formalization Notes

See `README.md#formalization-notes` for the sign/indicator typo in the inverse transform
sampling formula of Section 2 (`laplaceLitSample`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Topology

namespace Papers.arxiv_2205_13910

public section

variable {d : ℕ}

/-! ### i.i.d. Laplace Product Measure and Rademacher–Gamma Factorization -/

/-- The law of a $d$-dimensional vector of i.i.d. centered unit-scale Laplace random variables
in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def laplaceProductMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.laplaceMeasure 0 1).map (WithLp.toLp 2)

theorem laplaceProductMeasure_def (d : ℕ) :
    laplaceProductMeasure d =
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.laplaceMeasure 0 1).map
        (WithLp.toLp 2) := by
  rfl

theorem isProbabilityMeasure_laplaceProductMeasure (d : ℕ) :
    IsProbabilityMeasure (laplaceProductMeasure d) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  rw [laplaceProductMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable).mpr inferInstance

theorem ae_coord_ne_zero_laplaceProductMeasure (d : ℕ) :
    ∀ᵐ w ∂laplaceProductMeasure d, ∀ i : Fin d, w i ≠ 0 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have hpi : ∀ᵐ x ∂Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.laplaceMeasure 0 1),
      ∀ i : Fin d, x i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    have h0 : ∀ᵐ y ∂TauCeti.Probability.laplaceMeasure 0 1, y ≠ 0 := by
      rw [ae_iff]
      have hset : {a : ℝ | ¬a ≠ 0} = {0} := by ext a; simp
      rw [hset, TauCeti.Probability.laplaceMeasure_eq_withDensity,
        withDensity_apply _ (MeasurableSet.singleton 0)]
      simp
    exact (measurePreserving_eval (fun _ : Fin d ↦ TauCeti.Probability.laplaceMeasure 0 1)
      i).quasiMeasurePreserving.ae h0
  have hms : MeasurableSet {w : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, w i ≠ 0} := by
    have hset : {w : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, w i ≠ 0} =
        ⋂ i : Fin d, {w : EuclideanSpace ℝ (Fin d) | w i ≠ 0} := by
      ext w; simp
    rw [hset]
    exact MeasurableSet.iInter fun i ↦
      (isOpen_ne.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)).measurableSet
  rw [laplaceProductMeasure_def,
    ae_map_iff (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable hms]
  simpa using hpi

theorem ae_lpNorm_one_pos_laplaceProductMeasure (hd : 0 < d) :
    ∀ᵐ w ∂laplaceProductMeasure d, 0 < Convex.lpNorm 1 w := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  filter_upwards [ae_coord_ne_zero_laplaceProductMeasure d] with w hw
  rw [Convex.lpNorm_one_eq]
  exact Finset.sum_pos (fun i _ ↦ abs_pos.mpr (hw i)) Finset.univ_nonempty

/-- Product factorization of the standard Laplace law as `ε * t` where `ε` is Rademacher and `t`
is $\mathrm{Gamma}(1, 1) = \mathrm{Exp}(1)$. -/
theorem laplace_eq_rademacher_mul_gamma :
    (TauCeti.Probability.rademacherMeasure.prod (gammaMeasure 1 1)).map
        (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      TauCeti.Probability.laplaceMeasure 0 1 := by
  ext s hs
  have hf : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := measurable_fst.mul measurable_snd
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
  have hrad : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ ε, g ε ∂TauCeti.Probability.rademacherMeasure =
        (1 / 2 : ℝ≥0∞) * g (-1) + (1 / 2 : ℝ≥0∞) * g 1 := by
    intro g hg
    rw [TauCeti.Probability.rademacherMeasure_eq, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hg,
      lintegral_dirac' _ hg]
    simp [ENNReal.smul_def]
  have hmeas_sec : Measurable fun ε : ℝ ↦
      (gammaMeasure 1 1) (Prod.mk ε ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)) :=
    measurable_measure_prodMk_left (hf hs)
  rw [hrad _ hmeas_sec]
  have hgam_eq : ∀ A : Set ℝ, MeasurableSet A →
      gammaMeasure 1 1 A =
        ∫⁻ t in Ioi (0 : ℝ), A.indicator (fun t ↦ ENNReal.ofReal (Real.exp (-t))) t := by
    intro A hA
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
      withDensity_apply _ hA, ← lintegral_indicator hA]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    by_cases htA : t ∈ A <;> simp [htA, gammaPDF_eq, le_of_lt ht]
  have hs1 : MeasurableSet (Prod.mk (-1 : ℝ) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)) :=
    (measurable_const.mul measurable_id) hs
  have hs2 : MeasurableSet (Prod.mk (1 : ℝ) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)) :=
    (measurable_const.mul measurable_id) hs
  rw [hgam_eq _ hs1, hgam_eq _ hs2]
  have hleft : ∫⁻ t in Ioi (0 : ℝ),
      (Prod.mk (-1 : ℝ) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)).indicator
        (fun t ↦ ENNReal.ofReal (Real.exp (-t))) t =
      ∫⁻ y in Iio (0 : ℝ), s.indicator (fun y ↦ ENNReal.ofReal (Real.exp y)) y := by
    have hmp : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (fun y : ℝ ↦ -y) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext y; simp
    have hmp_res : MeasurePreserving (fun y : ℝ ↦ -y)
        (volume.restrict (Iio (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) := by
      rw [← hpre]
      exact hmp.restrict_preimage measurableSet_Ioi
    rw [← hmp_res.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
    refine setLIntegral_congr_fun measurableSet_Iio fun y _ ↦ ?_
    by_cases hy : y ∈ s <;> simp [hy]
  have hright : ∫⁻ t in Ioi (0 : ℝ),
      (Prod.mk (1 : ℝ) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)).indicator
        (fun t ↦ ENNReal.ofReal (Real.exp (-t))) t =
      ∫⁻ t in Ioi (0 : ℝ), s.indicator (fun t ↦ ENNReal.ofReal (Real.exp (-t))) t := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    by_cases ht : t ∈ s <;> simp [ht]
  rw [hleft, hright]
  rw [TauCeti.Probability.laplaceMeasure_eq_withDensity, withDensity_apply _ hs]
  have hpdf : ∀ y : ℝ, TauCeti.Probability.laplacePDF 0 1 y =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-|y|)) := by
    intro y
    rw [TauCeti.Probability.laplacePDF_of_pos one_pos,
      ENNReal.ofReal_mul (by norm_num)]
    congr 1
    · rw [mul_one, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    · simp only [sub_zero, div_one]
  rw [← lintegral_indicator hs]
  have hfun : s.indicator (TauCeti.Probability.laplacePDF 0 1) =
      s.indicator (fun y ↦ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-|y|))) := by
    ext y
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hpdf y]
    · simp [hy]
  rw [hfun]
  have hneg : ∀ y ∈ Iio (0 : ℝ),
      s.indicator (fun y ↦ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-|y|))) y =
      (1 / 2 : ℝ≥0∞) * s.indicator (fun y ↦ ENNReal.ofReal (Real.exp y)) y := by
    intro y hy
    by_cases hys : y ∈ s <;> simp [hys, abs_of_neg hy]
  have hpos : ∀ y ∈ Ioi (0 : ℝ),
      s.indicator (fun y ↦ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-|y|))) y =
      (1 / 2 : ℝ≥0∞) * s.indicator (fun y ↦ ENNReal.ofReal (Real.exp (-y))) y := by
    intro y hy
    by_cases hys : y ∈ s <;> simp [hys, abs_of_pos hy]
  have hsplit : (volume : Measure ℝ) = volume.restrict (Iio 0) + volume.restrict (Ioi 0) := by
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
      Set.disjoint_left.mpr fun _ (h1 : _ < 0) (h2 : 0 < _) ↦ (h1.trans h2).false
    have hunion : Iio (0 : ℝ) ∪ Ioi 0 =ᵐ[volume] univ := by
      filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
      simpa using lt_or_gt_of_ne hx
    calc
      (volume : Measure ℝ) = volume.restrict univ := Measure.restrict_univ.symm
      _ = volume.restrict (Iio 0 ∪ Ioi 0) := Measure.restrict_congr_set hunion.symm
      _ = volume.restrict (Iio 0) + volume.restrict (Ioi 0) :=
        Measure.restrict_union hdisj measurableSet_Ioi
  conv_rhs => rw [hsplit, lintegral_add_measure]
  rw [setLIntegral_congr_fun measurableSet_Iio hneg,
    setLIntegral_congr_fun measurableSet_Ioi hpos,
    lintegral_const_mul _ (Measurable.indicator (by fun_prop) hs),
    lintegral_const_mul _ (Measurable.indicator (by fun_prop) hs)]

/-! ### Inverse Transform Sampling and Section 2 Discrepancy Witness -/

/-- Inverse transform sampling for the centered unit-scale Laplace distribution: pushing the uniform
distribution on `(0, 1)` forward by $u \mapsto \log(2u)\mathbf{1}_{u \le 1/2} -
\log(2 - 2u)\mathbf{1}_{u > 1/2}$ yields `laplaceMeasure 0 1`. -/
theorem laplaceInverseCDF_pushforward :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
        (fun u : ℝ ↦ if u ≤ 1 / 2 then Real.log (2 * u) else -Real.log (2 - 2 * u)) =
      TauCeti.Probability.laplaceMeasure 0 1 := by
  let f : ℝ → ℝ := fun u ↦ if u ≤ 1 / 2 then Real.log (2 * u) else -Real.log (2 - 2 * u)
  have hf : Measurable f := by
    refine Measurable.ite measurableSet_Iic
      (Real.measurable_log.comp (measurable_const.mul measurable_id))
      (Real.measurable_log.comp (measurable_const.sub (measurable_const.mul measurable_id))).neg
  have hunif : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hprob_lhs : IsProbabilityMeasure ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hunif
  have hprob_rhs : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply hf measurableSet_Iic, Measure.restrict_apply (hf measurableSet_Iic)]
  by_cases hx : x ≤ 0
  · have hpre : f ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) (Real.exp x / 2) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc, f]
      constructor
      · rintro ⟨hfu, hu0, hu1⟩
        split_ifs at hfu with hu
        · have h2u : 0 < 2 * u := by linarith
          refine ⟨hu0, ?_⟩
          have hle : 2 * u ≤ Real.exp x := (Real.log_le_iff_le_exp h2u).mp hfu
          linarith
        · have hgt : 1 / 2 < u := not_le.mp hu
          have h2u_pos : 0 < 2 - 2 * u := by linarith
          have h2u_lt : 2 - 2 * u < 1 := by linarith
          have hlog : Real.log (2 - 2 * u) < 0 := Real.log_neg h2u_pos h2u_lt
          linarith
      · rintro ⟨hu0, hu_exp⟩
        have hexp_le : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
        have hu_le : u ≤ 1 / 2 := by linarith
        have hu1 : u < 1 := by linarith
        refine ⟨?_, hu0, hu1⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hu_le).elim]
        exact (Real.log_le_iff_le_exp (by linarith)).mpr (by linarith)
    rw [hpre, Real.volume_Ioc, sub_zero]
    have hlap : TauCeti.Probability.laplaceMeasure 0 1 (Iic x) =
        ENNReal.ofReal (Real.exp x / 2) := by
      have hreal := TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le one_pos hx
      rw [Measure.real_def] at hreal
      have hne : TauCeti.Probability.laplaceMeasure 0 1 (Iic x) ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne, hreal]
      simp
    exact hlap.symm
  · have hx_pos : 0 < x := not_le.mp hx
    have hpre : f ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (1 - Real.exp (-x) / 2) ∪
        {1 - Real.exp (-x) / 2} := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_union, mem_singleton_iff, f]
      have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
      have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos)
      constructor
      · rintro ⟨hfu, hu0, hu1⟩
        split_ifs at hfu with hu
        · left
          refine ⟨hu0, ?_⟩
          linarith
        · have hgt : 1 / 2 < u := not_le.mp hu
          have h2u_pos : 0 < 2 - 2 * u := by linarith
          have hlog : -x ≤ Real.log (2 - 2 * u) := by linarith
          have hexp_le : Real.exp (-x) ≤ 2 - 2 * u := (Real.le_log_iff_exp_le h2u_pos).mp hlog
          exact lt_or_eq_of_le (by linarith) |>.imp (fun h ↦ ⟨hu0, h⟩) id
      · intro hmem
        have hu_le_bound : u ≤ 1 - Real.exp (-x) / 2 := by
          rcases hmem with ⟨_, hlt⟩ | rfl <;> linarith
        have hu0 : 0 < u := by
          rcases hmem with ⟨h0, _⟩ | rfl
          · exact h0
          · linarith
        have hu1 : u < 1 := by linarith
        refine ⟨?_, hu0, hu1⟩
        split_ifs with hu
        · have hlog : Real.log (2 * u) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
          linarith
        · have hgt : 1 / 2 < u := not_le.mp hu
          have h2u_pos : 0 < 2 - 2 * u := by linarith
          have hlog : -x ≤ Real.log (2 - 2 * u) :=
            (Real.le_log_iff_exp_le h2u_pos).mpr (by linarith)
          linarith
    have hIoc : Ioo (0 : ℝ) (1 - Real.exp (-x) / 2) ∪ {1 - Real.exp (-x) / 2} =
        Ioc (0 : ℝ) (1 - Real.exp (-x) / 2) := by
      have h0_lt : 0 < 1 - Real.exp (-x) / 2 := by
        have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos)
        linarith
      ext u
      simp only [mem_union, mem_Ioo, mem_singleton_iff, mem_Ioc]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨h1, h2.le⟩
        · exact ⟨h0_lt, le_rfl⟩
      · rintro ⟨h1, h2⟩
        exact (lt_or_eq_of_le h2).imp (fun h ↦ ⟨h1, h⟩) id
    rw [hpre, hIoc, Real.volume_Ioc, sub_zero]
    have hlap : TauCeti.Probability.laplaceMeasure 0 1 (Iic x) =
        ENNReal.ofReal (1 - Real.exp (-x) / 2) := by
      have hreal_ioi := TauCeti.Probability.measureReal_Ioi_laplaceMeasure one_pos hx_pos.le
      have hcompl : (TauCeti.Probability.laplaceMeasure 0 1).real (Iic x) =
          1 - (TauCeti.Probability.laplaceMeasure 0 1).real (Ioi x) := by
        rw [← compl_Ioi, measureReal_compl measurableSet_Ioi]
        simp [Measure.real_def]
      rw [hreal_ioi] at hcompl
      have hne : TauCeti.Probability.laplaceMeasure 0 1 (Iic x) ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne, ← Measure.real_def, hcompl]
      simp
    exact hlap.symm

/-- The literal inverse-transform expression written in Section 2 of the paper, which uses
$\mathbf{1}_{u > 1/2}$ instead of $\mathbf{1}_{u \le 1/2}$ in the first term. -/
noncomputable def laplaceLitSample (u : ℝ) : ℝ :=
  (if 1 / 2 < u then Real.log (2 * u) else 0) -
    (if 1 / 2 ≤ u then Real.log (2 - 2 * u) else 0)

theorem laplaceLitSample_def (u : ℝ) :
    laplaceLitSample u =
      (if 1 / 2 < u then Real.log (2 * u) else 0) -
        (if 1 / 2 ≤ u then Real.log (2 - 2 * u) else 0) := by
  rfl

theorem laplaceLitSample_nonneg_on_Ioo :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ laplaceLitSample u := by
  rintro u ⟨hu0, hu1⟩
  rw [laplaceLitSample_def]
  by_cases h1 : 1 / 2 < u
  · have h2 : 1 / 2 ≤ u := h1.le
    simp only [h1, h2, ↓reduceIte]
    have hlog1 : 0 ≤ Real.log (2 * u) := Real.log_nonneg (by linarith)
    have hlog2 : Real.log (2 - 2 * u) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    linarith
  · by_cases h2 : 1 / 2 ≤ u
    · have hu_eq : u = 1 / 2 := le_antisymm (not_lt.mp h1) h2
      subst hu_eq
      norm_num
    · simp only [h1, h2, ↓reduceIte]
      norm_num

theorem laplaceLitSample_pushforward_ne_laplaceMeasure :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map laplaceLitSample ≠
      TauCeti.Probability.laplaceMeasure 0 1 := by
  intro heq
  have hprob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have hmeas : Measurable laplaceLitSample := by
    refine Measurable.sub ?_ ?_
    · exact Measurable.ite measurableSet_Ioi
        (Real.measurable_log.comp (measurable_const.mul measurable_id)) measurable_const
    · exact Measurable.ite measurableSet_Ici
        (Real.measurable_log.comp (measurable_const.sub (measurable_const.mul measurable_id)))
        measurable_const
  have hlhs : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map laplaceLitSample) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeas measurableSet_Iio,
      Measure.restrict_apply (hmeas measurableSet_Iio)]
    have hempty : laplaceLitSample ⁻¹' Iio 0 ∩ Ioo (0 : ℝ) 1 = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_and]
      intro hlt hu
      exact not_lt.mpr (laplaceLitSample_nonneg_on_Ioo u hu) hlt
    rw [hempty, measure_empty]
  have hrhs_pos : 0 < TauCeti.Probability.laplaceMeasure 0 1 (Set.Iio 0) := by
    have hsub : Set.Iic (-1 : ℝ) ⊆ Set.Iio 0 := fun _ hx ↦ lt_of_le_of_lt hx (by norm_num)
    have hreal := TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le one_pos
      (by norm_num : (-1 : ℝ) ≤ 0)
    have hpos_iic : 0 < TauCeti.Probability.laplaceMeasure 0 1 (Set.Iic (-1 : ℝ)) := by
      have hne : TauCeti.Probability.laplaceMeasure 0 1 (Set.Iic (-1 : ℝ)) ≠ ⊤ :=
        measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne, ← Measure.real_def, hreal, ENNReal.ofReal_pos]
      positivity
    exact lt_of_lt_of_le hpos_iic (measure_mono hsub)
  have h0 : (0 : ℝ≥0∞) = TauCeti.Probability.laplaceMeasure 0 1 (Set.Iio 0) := by
    rw [← hlhs, heq]
  exact hrhs_pos.ne' h0.symm

/-! ### Schechtman–Zinn Factorization (`eq:SZ90`) -/

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private theorem lintegral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, lintegral_add_measure, ih]

private theorem pi_rademacherMeasure_eq_sum_dirac (d : ℕ) :
    Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) =
      ((2 : ℝ≥0∞) ^ d)⁻¹ •
        ∑ σ : Fin d → Bool, Measure.dirac (fun i ↦ if σ i then (1 : ℝ) else -1) := by
  let _ : IsProbabilityMeasure TauCeti.Probability.rademacherMeasure := inferInstance
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, finset_sum_measure_apply]
  have hterm : ∀ σ : Fin d → Bool,
      Measure.dirac (fun i ↦ if σ i then (1 : ℝ) else -1) (Set.univ.pi s) =
        ∏ i : Fin d, (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (if σ i then (1 : ℝ) else -1) := by
    intro σ
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    by_cases hx : ∀ i : Fin d, (if σ i then (1 : ℝ) else -1) ∈ s i
    · have hmem : (fun i ↦ if σ i then (1 : ℝ) else -1) ∈ Set.univ.pi s := fun i _ ↦ hx i
      rw [Set.indicator_of_mem hmem]
      exact (Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hx i) _).symm
    · have hnot : (fun i ↦ if σ i then (1 : ℝ) else -1) ∉ Set.univ.pi s := by
        intro h
        exact hx fun i ↦ h i (Set.mem_univ i)
      rw [Set.indicator_of_notMem hnot]
      obtain ⟨i₀, hi₀⟩ := not_forall.mp hx
      refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
      exact Set.indicator_of_notMem hi₀ _
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun (i : Fin d) (b : Bool) ↦
    (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) (if b then (1 : ℝ) else -1)]
  have htwo : ((2 : ℝ≥0∞) ^ d)⁻¹ = ∏ _i : Fin d, (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.inv_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div]
  rw [htwo, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (hs i), Measure.dirac_apply' _ (hs i)]
  rw [Fintype.sum_bool, ENNReal.smul_def, smul_eq_mul, ENNReal.smul_def, smul_eq_mul]
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by simp
  rw [hhalf, mul_add, add_comm]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rfl

private theorem map_prod_pi_rademacherMeasure {α γ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] (ν : Measure α) [SFinite ν]
    (F : (Fin d → ℝ) → α → γ) (hF : Measurable (Function.uncurry F)) :
    ((Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure).prod ν).map
        (fun p ↦ F p.1 p.2) =
      ((2 : ℝ≥0∞) ^ d)⁻¹ •
        ∑ σ : Fin d → Bool, ν.map (F fun i ↦ if σ i then (1 : ℝ) else -1) := by
  have hFm : Measurable (fun p : (Fin d → ℝ) × α ↦ F p.1 p.2) := hF
  ext s hs
  rw [Measure.map_apply hFm hs, Measure.prod_apply (hFm hs), pi_rademacherMeasure_eq_sum_dirac d,
    lintegral_smul_measure, lintegral_finset_sum_measure, smul_apply, smul_eq_mul,
    finset_sum_measure_apply]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [lintegral_dirac' _ (measurable_measure_prodMk_left (hFm hs))]
  have hmeas_sec : Measurable (F fun i ↦ if σ i then (1 : ℝ) else -1) :=
    hFm.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hmeas_sec hs]
  rfl

private theorem ae_pi_rademacherMeasure (d : ℕ) :
    ∀ᵐ ε ∂Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure),
      ∀ i : Fin d, ε i = 1 ∨ ε i = -1 := by
  let _ : IsProbabilityMeasure TauCeti.Probability.rademacherMeasure := inferInstance
  rw [ae_all_iff]
  intro i
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (measurePreserving_eval (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) i).map_eq

private theorem laplaceProductMeasure_eq_map_rademacher_prod_gamma (d : ℕ) :
    ((Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure).prod
        (Measure.pi fun _ : Fin d ↦ gammaMeasure (1 : ℝ) 1)).map
        (fun p ↦ WithLp.toLp 2 (fun i ↦ p.1 i * p.2 i)) =
      laplaceProductMeasure d := by
  let _ : IsProbabilityMeasure TauCeti.Probability.rademacherMeasure := inferInstance
  let e := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)).symm
  have hmp : ((Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure).prod
      (Measure.pi fun _ : Fin d ↦ gammaMeasure (1 : ℝ) 1)).map e =
      Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure.prod (gammaMeasure 1 1) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
      (fun _ ↦ TauCeti.Probability.rademacherMeasure) (fun _ ↦ gammaMeasure 1 1)).symm.map_eq
  have hmul : (Measure.pi fun _ : Fin d ↦
      TauCeti.Probability.rademacherMeasure.prod (gammaMeasure 1 1)).map
      (fun (z : Fin d → ℝ × ℝ) (i : Fin d) ↦ (z i).1 * (z i).2) =
      Measure.pi fun _ : Fin d ↦ TauCeti.Probability.laplaceMeasure 0 1 := by
    let _ : IsProbabilityMeasure
        (Measure.map (fun p : ℝ × ℝ ↦ p.1 * p.2)
          (TauCeti.Probability.rademacherMeasure.prod (gammaMeasure (1 : ℝ) 1))) := by
      rw [laplace_eq_rademacher_mul_gamma]
      exact TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
    have h1 := Measure.pi_map_pi (ι := Fin d)
      (μ := fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure.prod (gammaMeasure (1 : ℝ) 1))
      (f := fun (_ : Fin d) (p : ℝ × ℝ) ↦ p.1 * p.2)
      fun _ ↦ (measurable_fst.mul measurable_snd).aemeasurable
    simp_rw [laplace_eq_rademacher_mul_gamma] at h1
    exact h1
  have hm_prod : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ p.1 i * p.2 i) :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd)
  have hm1 : Measurable (fun (z : Fin d → ℝ × ℝ) (i : Fin d) ↦ (z i).1 * (z i).2) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_fst.comp (measurable_pi_apply i)).mul
        (measurable_snd.comp (measurable_pi_apply i))
  have hpi : ((Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure).prod
      (Measure.pi fun _ : Fin d ↦ gammaMeasure (1 : ℝ) 1)).map
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ p.1 i * p.2 i) =
      Measure.pi fun _ : Fin d ↦ TauCeti.Probability.laplaceMeasure 0 1 := by
    have hcomp : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ p.1 i * p.2 i) =
        (fun (z : Fin d → ℝ × ℝ) (i : Fin d) ↦ (z i).1 * (z i).2) ∘ e := rfl
    rw [hcomp, ← Measure.map_map hm1 e.measurable, hmp, hmul]
  have hcomp_fin : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      WithLp.toLp 2 (fun i ↦ p.1 i * p.2 i)) =
      WithLp.toLp 2 ∘ (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ fun i ↦ p.1 i * p.2 i) := rfl
  rw [hcomp_fin, ← Measure.map_map (WithLp.measurable_toLp 2 (Fin d → ℝ)) hm_prod, hpi,
    laplaceProductMeasure_def]

private theorem map_dirichletNormalize_prod_sum_gammaMeasure (hd : 0 < d) :
    (Measure.pi fun _ : Fin d ↦ gammaMeasure (1 : ℝ) 1).map
        (fun t ↦ (TauCeti.Probability.dirichletNormalize t, ∑ i, t i)) =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))).prod
        (gammaMeasure (d : ℝ) 1) := by
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ zero_lt_one
  let i₀ : Fin d := ⟨0, hd⟩
  have hsplit := TauCeti.measurePreserving_piSplitAt (fun _ : Fin d ↦ gammaMeasure (1 : ℝ) 1) i₀
  have hchart_meas : Measurable (fun z : ℝ × ({i : Fin d // i ≠ i₀} → ℝ) ↦
      (TauCeti.Probability.dirichletChart i₀ z.2, z.1)) :=
    (TauCeti.Probability.measurable_dirichletChart.comp measurable_snd).prodMk measurable_fst
  have hcoords_meas := TauCeti.Probability.measurable_dirichletChartCoords i₀
  have hae := TauCeti.Probability.ae_dirichletNormalize_sum_eq_dirichletChart
    (fun _ : Fin d ↦ (1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) i₀
  have hcomp_eq : (fun z ↦ (TauCeti.Probability.dirichletChart i₀ z.2, z.1)) ∘
      TauCeti.Probability.dirichletChartCoords i₀ ∘ ⇑(Equiv.piSplitAt i₀ fun _ : Fin d ↦ ℝ) =
      (fun z ↦ (TauCeti.Probability.dirichletChart i₀ z.2, z.1)) ∘
        (TauCeti.Probability.dirichletChartCoords i₀ ∘
          ⇑(Equiv.piSplitAt i₀ fun _ : Fin d ↦ ℝ)) := rfl
  rw [Measure.map_congr hae, hcomp_eq, ← Measure.map_map hchart_meas
      (hcoords_meas.comp hsplit.measurable),
    ← Measure.map_map hcoords_meas hsplit.measurable, hsplit.map_eq,
    TauCeti.Probability.map_dirichletChartCoords_prod_gammaMeasure
      (fun _ ↦ zero_lt_one) i₀]
  have hsum : ∑ _i : Fin d, (1 : ℝ) = (d : ℝ) := by simp
  rw [hsum]
  let ν : Measure ({i : Fin d // i ≠ i₀} → ℝ) :=
    (volume : Measure _).withDensity (TauCeti.Probability.dirichletChartPDF (fun _ ↦ 1) i₀)
  let _ : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact TauCeti.Probability.lintegral_dirichletChartPDF_eq_one (fun _ ↦ zero_lt_one) i₀⟩
  have hswap : (fun z : ℝ × ({i : Fin d // i ≠ i₀} → ℝ) ↦
      (TauCeti.Probability.dirichletChart i₀ z.2, z.1)) =
      Prod.swap ∘ Prod.map id (TauCeti.Probability.dirichletChart i₀) := rfl
  rw [hswap, ← Measure.map_map measurable_swap
      (measurable_id.prodMap TauCeti.Probability.measurable_dirichletChart),
    ← Measure.map_prod_map _ _ measurable_id TauCeti.Probability.measurable_dirichletChart,
    Measure.map_id,
    ← TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF
      (fun _ ↦ zero_lt_one) i₀,
    Measure.prod_swap]

/-- Schechtman–Zinn polar factorization: for `0 < d`, normalizing an i.i.d. standard Laplace
vector `W` by its $\ell_1$-norm produces a vector uniformly distributed on $\partial B_1^d$
which is independent of its $\mathrm{Gamma}(d, 1)$-distributed $\ell_1$-norm. -/
theorem schechtmanZinn_joint (hd : 0 < d) :
    (laplaceProductMeasure d).map (fun w ↦ ((Convex.lpNorm 1 w)⁻¹ • w, Convex.lpNorm 1 w)) =
      (uniformL1SphereMeasure d).prod (gammaMeasure (d : ℝ) 1) := by
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let _ : IsProbabilityMeasure TauCeti.Probability.rademacherMeasure := inferInstance
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ zero_lt_one
  let _ : IsProbabilityMeasure (gammaMeasure (d : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hd) one_pos
  let μRad := Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)
  let μGam := Measure.pi (fun _ : Fin d ↦ gammaMeasure (1 : ℝ) 1)
  let ψ : (Fin d → ℝ) × (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ WithLp.toLp 2 (fun i ↦ p.1 i * p.2 i)
  have hψ : Measurable ψ :=
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
      (measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).mul
          ((measurable_pi_apply i).comp measurable_snd))
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun w ↦ ((Convex.lpNorm 1 w)⁻¹ • w, Convex.lpNorm 1 w)
  have hG : Measurable G :=
    (continuous_smul.measurable.comp ((measurable_lpNorm 1).inv.prodMk measurable_id)).prodMk
      (measurable_lpNorm 1)
  rw [← laplaceProductMeasure_eq_map_rademacher_prod_gamma d, Measure.map_map hG hψ]
  have hae : (fun p ↦ G (ψ p)) =ᵐ[μRad.prod μGam]
      (fun p ↦ (WithLp.toLp 2 (fun i ↦ p.1 i * TauCeti.Probability.dirichletNormalize p.2 i),
        ∑ i, p.2 i)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pi_rademacherMeasure d),
      Measure.quasiMeasurePreserving_snd.ae
        (TauCeti.Probability.ae_pos_pi_gammaMeasure (fun _ : Fin d ↦ 1) (fun _ ↦ 1))] with p hε ht
    have hε' : ∀ i : Fin d, p.1 i = 1 ∨ p.1 i = -1 := hε
    have ht' : ∀ i : Fin d, 0 < p.2 i := ht
    have hnorm : Convex.lpNorm 1 (ψ p) = ∑ i, p.2 i := by
      rw [Convex.lpNorm_one_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have habs_eps : |p.1 i| = 1 := by rcases hε' i with h | h <;> simp [h]
      simp [ψ, abs_mul, habs_eps, abs_of_pos (ht' i)]
    refine Prod.ext ?_ hnorm
    ext i
    simp only [G, ψ, hnorm, PiLp.smul_apply, smul_eq_mul,
      TauCeti.Probability.dirichletNormalize_apply, div_eq_inv_mul]
    ring
  change (μRad.prod μGam).map (fun p ↦ G (ψ p)) = _
  rw [Measure.map_congr hae]
  let normSum : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun t ↦ (TauCeti.Probability.dirichletNormalize t, ∑ i, t i)
  have hnormSum : Measurable normSum :=
    TauCeti.Probability.measurable_dirichletNormalize.prodMk
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
  let combine : (Fin d → ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun q ↦ (WithLp.toLp 2 (fun i ↦ q.1 i * q.2.1 i), q.2.2)
  have hcombine : Measurable combine :=
    ((WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable.comp
          (measurable_fst.comp measurable_snd)))).prodMk
      (measurable_snd.comp measurable_snd)
  have hcomp1 : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (WithLp.toLp 2 (fun i ↦ p.1 i * TauCeti.Probability.dirichletNormalize p.2 i),
        ∑ i, p.2 i)) = combine ∘ Prod.map id normSum := rfl
  rw [hcomp1, ← Measure.map_map hcombine (measurable_id.prodMap hnormSum),
    ← Measure.map_prod_map _ _ measurable_id hnormSum, Measure.map_id,
    map_dirichletNormalize_prod_sum_gammaMeasure hd]
  let dirProd := TauCeti.Probability.dirichletMeasure (fun _ : Fin d ↦ (1 : ℝ))
  have hassoc : (μRad.prod (dirProd.prod (gammaMeasure (d : ℝ) 1))) =
      ((μRad.prod dirProd).prod (gammaMeasure (d : ℝ) 1)).map MeasurableEquiv.prodAssoc :=
    Measure.prodAssoc_prod.symm
  rw [hassoc, Measure.map_map hcombine MeasurableEquiv.prodAssoc.measurable]
  let mulVec : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ WithLp.toLp 2 (fun i ↦ q.1 i * q.2 i)
  have hmulVec : Measurable mulVec :=
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable.comp measurable_snd))
  have hcomp2 : combine ∘ MeasurableEquiv.prodAssoc = Prod.map mulVec id := rfl
  rw [hcomp2, ← Measure.map_prod_map _ _ hmulVec measurable_id, Measure.map_id]
  congr 1
  have hmap_rad := map_prod_pi_rademacherMeasure dirProd
    (fun (ε : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) ↦ WithLp.toLp 2 (fun i ↦ ε i * u i))
    hmulVec
  have horth : ∀ σ : Fin d → Bool,
      (fun u : EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 (fun i ↦ (if σ i then (1 : ℝ) else -1) * u i)) = orthantSign σ :=
    fun σ ↦ funext fun u ↦ (orthantSign_def σ u).symm
  simp_rw [horth] at hmap_rad
  rw [uniformL1SphereMeasure_eq_average_dirichlet hd]
  exact hmap_rad

private theorem measurable_sphereMap (d : ℕ) :
    Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ((Convex.lpNorm 1 w)⁻¹ • w, Convex.lpNorm 1 w)) :=
  (continuous_smul.measurable.comp ((measurable_lpNorm 1).inv.prodMk measurable_id)).prodMk
    (measurable_lpNorm 1)

theorem schechtmanZinn_sphere (hd : 0 < d) :
    (laplaceProductMeasure d).map (fun w ↦ (Convex.lpNorm 1 w)⁻¹ • w) =
      uniformL1SphereMeasure d := by
  let _ : IsProbabilityMeasure (gammaMeasure (d : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hd) one_pos
  have h := congrArg (Measure.map Prod.fst) (schechtmanZinn_joint hd)
  rw [Measure.map_map measurable_fst (measurable_sphereMap d), Measure.map_fst_prod,
    measure_univ, one_smul] at h
  exact h

theorem schechtmanZinn_radius (hd : 0 < d) :
    (laplaceProductMeasure d).map (fun w ↦ Convex.lpNorm 1 w) = gammaMeasure (d : ℝ) 1 := by
  let _ : IsProbabilityMeasure (uniformL1SphereMeasure d) :=
    isProbabilityMeasure_uniformL1SphereMeasure hd
  have h := congrArg (Measure.map Prod.snd) (schechtmanZinn_joint hd)
  rw [Measure.map_map measurable_snd (measurable_sphereMap d), Measure.map_snd_prod,
    measure_univ, one_smul] at h
  exact h

theorem schechtmanZinn_indepFun (hd : 0 < d) :
    IndepFun (fun w : EuclideanSpace ℝ (Fin d) ↦ (Convex.lpNorm 1 w)⁻¹ • w)
      (fun w ↦ Convex.lpNorm 1 w) (laplaceProductMeasure d) := by
  let _ : IsProbabilityMeasure (laplaceProductMeasure d) :=
    isProbabilityMeasure_laplaceProductMeasure d
  have hm1 : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ (Convex.lpNorm 1 w)⁻¹ • w) :=
    measurable_fst.comp (measurable_sphereMap d)
  have hm2 : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ Convex.lpNorm 1 w) :=
    measurable_lpNorm 1
  rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable,
    schechtmanZinn_joint hd, schechtmanZinn_sphere hd, schechtmanZinn_radius hd]

/-! ### Barthe–Guédon–Mendelson–Naor Representation (`Thm 1`) -/

private theorem abs_laplaceMeasure :
    (TauCeti.Probability.laplaceMeasure 0 1).map abs = gammaMeasure (1 : ℝ) 1 := by
  let _ : IsProbabilityMeasure TauCeti.Probability.rademacherMeasure := inferInstance
  let _ : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have hmul_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := measurable_fst.mul measurable_snd
  rw [← laplace_eq_rademacher_mul_gamma, Measure.map_map continuous_abs.measurable hmul_meas]
  have hae : (fun p : ℝ × ℝ ↦ |p.1 * p.2|) =ᵐ[
      TauCeti.Probability.rademacherMeasure.prod (gammaMeasure (1 : ℝ) 1)] Prod.snd := by
    have hrad : ∀ᵐ ε ∂TauCeti.Probability.rademacherMeasure, ε = 1 ∨ ε = -1 :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrad,
      Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_pos_gammaMeasure 1 1)]
      with p hε ht
    have habs : |p.1| = 1 := by rcases hε with h | h <;> simp [h]
    simp [abs_mul, habs, abs_of_pos ht]
  change ((TauCeti.Probability.rademacherMeasure.prod (gammaMeasure (1 : ℝ) 1)).map
    (fun p : ℝ × ℝ ↦ |p.1 * p.2|)) = _
  rw [Measure.map_congr hae, Measure.map_snd_prod, measure_univ, one_smul]

private noncomputable def orthantSignLinearIsometryEquiv (σ : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := orthantSign σ
  invFun := orthantSign σ
  left_inv := orthantSign_orthantSign σ
  right_inv := orthantSign_orthantSign σ
  map_add' x y := by ext i; simp only [orthantSign_apply, PiLp.add_apply]; ring
  map_smul' c x := by
    ext i; simp only [orthantSign_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]; cases h : σ i <;> simp [h]

private theorem map_restrict_orthantSign (σ : Fin d → Bool)
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : MeasurableSet s) :
    (volume.restrict s).map (orthantSign σ) = volume.restrict (orthantSign σ '' s) := by
  have hmp : MeasurePreserving (orthantSign σ) volume volume :=
    (orthantSignLinearIsometryEquiv σ).measurePreserving
  have himg : orthantSign σ '' s = orthantSign σ ⁻¹' s := by
    ext x; exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa using hy,
      fun hx ↦ ⟨orthantSign σ x, hx, orthantSign_orthantSign σ x⟩⟩
  have hs_img : MeasurableSet (orthantSign σ '' s) := himg ▸ measurable_orthantSign σ hs
  ext A hA
  rw [Measure.map_apply (measurable_orthantSign σ) hA,
    Measure.restrict_apply (measurable_orthantSign σ hA), Measure.restrict_apply hA]
  have hpre : orthantSign σ ⁻¹' (A ∩ orthantSign σ '' s) = (orthantSign σ ⁻¹' A) ∩ s := by
    ext x; simp [himg]
  rw [← hpre, hmp.measure_preimage (hA.inter hs_img).nullMeasurableSet]

private theorem sum_restrict_disjoint {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Finset ι) (A : ι → Set α) (hAm : ∀ i ∈ S, MeasurableSet (A i))
    (hAd : Set.Pairwise (S : Set ι) fun i j ↦ Disjoint (A i) (A j)) :
    ∑ i ∈ S, μ.restrict (A i) = μ.restrict (⋃ i ∈ S, A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by ext x; simp
    rw [Finset.sum_insert ha, hunion,
      ih (fun i hi ↦ hAm i (Finset.mem_insert_of_mem hi)) (hAd.mono (Finset.subset_insert a s))]
    have hdisj : Disjoint (A a) (⋃ i ∈ s, A i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hAd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) fun h ↦ ha (h ▸ hi)
    have hms : MeasurableSet (⋃ i ∈ s, A i) := MeasurableSet.biUnion (Finset.countable_toSet s)
      fun i hi ↦ hAm i (Finset.mem_insert_of_mem hi)
    exact (Measure.restrict_union hdisj hms).symm

private def posSimplex (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | (∀ j : Fin d, 0 < u j) ∧ ∑ j : Fin d, u j < 1}

private theorem measurableSet_posSimplex (d : ℕ) : MeasurableSet (posSimplex d) := by
  have heq : {u : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, 0 < u j} =
      ⋂ j : Fin d, {u : EuclideanSpace ℝ (Fin d) | 0 < u j} := by ext u; simp
  have h1 : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, 0 < u j} := heq ▸
    MeasurableSet.iInter fun j ↦
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)).measurableSet
  have h2 : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | ∑ j : Fin d, u j < 1} :=
    (isOpen_lt (continuous_finsetSum Finset.univ fun j _ ↦
      PiLp.continuous_apply 2 (fun _ ↦ ℝ) j) continuous_const).measurableSet
  exact h1.inter h2

private theorem sum_restrict_orthantSign_posSimplex (d : ℕ) :
    ∑ σ : Fin d → Bool, (volume.restrict (posSimplex d)).map (orthantSign σ) =
      volume.restrict (l1OpenBall d) := by
  have himg_meas : ∀ σ : Fin d → Bool, MeasurableSet (orthantSign σ '' posSimplex d) := fun σ ↦ by
    have himg : orthantSign σ '' posSimplex d = orthantSign σ ⁻¹' posSimplex d := by
      ext x; exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa using hy,
        fun hx ↦ ⟨orthantSign σ x, hx, orthantSign_orthantSign σ x⟩⟩
    exact himg ▸ measurable_orthantSign σ (measurableSet_posSimplex d)
  have hdisj : Set.Pairwise (Set.univ : Set (Fin d → Bool))
      (fun σ₁ σ₂ ↦ Disjoint (orthantSign σ₁ '' posSimplex d)
        (orthantSign σ₂ '' posSimplex d)) := by
    intro σ₁ _ σ₂ _ hne
    rw [Set.disjoint_left]
    rintro x ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hx⟩
    have hex : ∃ i : Fin d, σ₁ i ≠ σ₂ i := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨i, hi⟩ := hex
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hx
    simp only [orthantSign_apply] at hcoord
    have hp1 : 0 < u₁ i := hu₁.1 i
    have hp2 : 0 < u₂ i := hu₂.1 i
    cases h1 : σ₁ i <;> cases h2 : σ₂ i
    · exact hi (h1.trans h2.symm)
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hcoord; linarith
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hcoord; linarith
    · exact hi (h1.trans h2.symm)
  simp_rw [map_restrict_orthantSign _ (posSimplex d) (measurableSet_posSimplex d)]
  rw [sum_restrict_disjoint volume Finset.univ _ (fun σ _ ↦ himg_meas σ) (by simpa using hdisj)]
  have hunion : (⋃ σ ∈ (Finset.univ : Finset (Fin d → Bool)), orthantSign σ '' posSimplex d) =
      {x ∈ l1OpenBall d | ∀ j : Fin d, x j ≠ 0} := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_image,
      Set.mem_ofPred_eq, mem_l1OpenBall_iff]
    constructor
    · rintro ⟨σ, u, ⟨hu_pos, hu_sum⟩, rfl⟩
      refine ⟨?_, fun j ↦ by cases h : σ j <;> simp [orthantSign_apply, h, (hu_pos j).ne']⟩
      rw [lpNorm_orthantSign, Convex.lpNorm_one_eq]
      simpa [fun j ↦ abs_of_pos (hu_pos j)] using hu_sum
    · rintro ⟨hx_ball, hx_ne⟩
      let σ : Fin d → Bool := fun j ↦ decide (0 ≤ x j)
      have habs : ∀ j : Fin d, (orthantSign σ x) j = |x j| := fun j ↦ by
        by_cases h : 0 ≤ x j <;> simp [σ, orthantSign_apply, h, abs_of_nonneg, abs_of_neg,
          not_le.mp]
      refine ⟨σ, orthantSign σ x, ⟨⟨fun j ↦ ?_, ?_⟩, orthantSign_orthantSign σ x⟩⟩
      · rw [habs j]; exact abs_pos.mpr (hx_ne j)
      · simp_rw [habs]; simpa [Convex.lpNorm_one_eq] using hx_ball
  rw [hunion]
  refine Measure.restrict_congr_set ?_
  have hnull : volume {x : EuclideanSpace ℝ (Fin d) | ¬∀ j : Fin d, x j ≠ 0} = 0 := by
    have hsub : {x : EuclideanSpace ℝ (Fin d) | ¬∀ j : Fin d, x j ≠ 0} ⊆
        ⋃ j : Fin d, {x : EuclideanSpace ℝ (Fin d) | x j = 0} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, not_forall, not_not] at hx; simpa using hx
    refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
    let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ (𝕜 := ℝ) j
    have hne : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
      have h0 : L (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) = 0 :=
        (htop.symm ▸ Submodule.mem_top : _ ∈ LinearMap.ker L)
      simp [L] at h0
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hne
  filter_upwards [ae_iff.mpr hnull] with x hx; simp [hx]

private def finEquivNeLast (d : ℕ) : Fin d ≃ {i : Fin (d + 1) // i ≠ Fin.last d} where
  toFun j := ⟨j.castSucc, ne_of_lt (Fin.castSucc_lt_last j)⟩
  invFun x := ⟨x.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.1.isLt) fun h ↦ x.2 (Fin.ext h)⟩
  left_inv j := by ext; rfl
  right_inv x := by ext; rfl

private theorem map_dirichletChartCoords_last_gammaMeasure (d : ℕ) :
    (Measure.pi fun _ : Fin (d + 1) ↦ gammaMeasure (1 : ℝ) 1).map
        (fun t ↦ (WithLp.toLp 2 (fun j : Fin d ↦ t j.castSucc / ∑ i, t i), ∑ i, t i)) =
      (ENNReal.ofReal (d.factorial : ℝ) • volume.restrict (posSimplex d)).prod
        (gammaMeasure ((d : ℝ) + 1) 1) := by
  let i₀ : Fin (d + 1) := Fin.last d
  have hsplit := TauCeti.measurePreserving_piSplitAt
    (fun _ : Fin (d + 1) ↦ gammaMeasure (1 : ℝ) 1) i₀
  let eCongr : ({i : Fin (d + 1) // i ≠ i₀} → ℝ) ≃ᵐ (Fin d → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) (finEquivNeLast d).symm
  let φ : ({i : Fin (d + 1) // i ≠ i₀} → ℝ) → EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 ∘ ⇑eCongr
  have hφ_meas : Measurable φ := (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp eCongr.measurable
  have hφ_apply : ∀ (y : {i : Fin (d + 1) // i ≠ i₀} → ℝ) (j : Fin d),
      φ y j = y (finEquivNeLast d j) := fun y j ↦ by
    dsimp only [φ, Function.comp_def, eCongr, i₀]
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) (finEquivNeLast d).symm) y j = _
    conv_lhs => rw [((finEquivNeLast d).left_inv j).symm]
    exact MeasurableEquiv.piCongrLeft_apply_apply (e := (finEquivNeLast d).symm)
      (β := fun _ : Fin d ↦ ℝ) y (finEquivNeLast d j)
  have hmp_φ : MeasurePreserving φ volume volume :=
    (PiLp.volume_preserving_toLp (Fin d)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ) (finEquivNeLast d).symm)
  have hφ_pre : φ ⁻¹' posSimplex d = TauCeti.Probability.dirichletChartRegion i₀ := by
    ext y
    simp only [Set.mem_preimage, posSimplex, Set.mem_ofPred_eq,
      TauCeti.Probability.mem_dirichletChartRegion_iff, hφ_apply]
    rw [Equiv.sum_comp (finEquivNeLast d) y]
    exact ⟨fun ⟨hp, hl⟩ ↦ ⟨fun k ↦ by simpa using hp ((finEquivNeLast d).symm k), hl⟩,
      fun ⟨hp, hl⟩ ↦ ⟨fun j ↦ hp (finEquivNeLast d j), hl⟩⟩
  have hmap_res : (volume.restrict (TauCeti.Probability.dirichletChartRegion i₀)).map φ =
      volume.restrict (posSimplex d) := by
    ext A hA
    rw [Measure.map_apply hφ_meas hA, Measure.restrict_apply (hφ_meas hA),
      Measure.restrict_apply hA, ← hφ_pre, ← Set.preimage_inter,
      hmp_φ.measure_preimage (hA.inter (measurableSet_posSimplex d)).nullMeasurableSet]
  have hpdf_eq : ∀ y : {i : Fin (d + 1) // i ≠ i₀} → ℝ,
      TauCeti.Probability.dirichletChartPDF (fun _ : Fin (d + 1) ↦ (1 : ℝ)) i₀ y =
        (TauCeti.Probability.dirichletChartRegion i₀).indicator
          (fun _ ↦ ENNReal.ofReal (d.factorial : ℝ)) y := fun y ↦ by
    by_cases hy : y ∈ TauCeti.Probability.dirichletChartRegion i₀
    · rw [TauCeti.Probability.dirichletChartPDF_of_mem _ hy, Set.indicator_of_mem hy]
      have hsum : ∑ _i : Fin (d + 1), (1 : ℝ) = (d : ℝ) + 1 := by simp
      simp only [Real.Gamma_one, Finset.prod_const_one, div_one, sub_self, Real.rpow_zero,
        mul_one, hsum, Real.Gamma_nat_eq_factorial]
    · rw [TauCeti.Probability.dirichletChartPDF_of_notMem _ hy, Set.indicator_of_notMem hy]
  have hwd : (volume : Measure ({i : Fin (d + 1) // i ≠ i₀} → ℝ)).withDensity
      (TauCeti.Probability.dirichletChartPDF (fun _ : Fin (d + 1) ↦ (1 : ℝ)) i₀) =
      ENNReal.ofReal (d.factorial : ℝ) •
        volume.restrict (TauCeti.Probability.dirichletChartRegion i₀) := by
    ext s hs
    rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    simp_rw [hpdf_eq]
    rw [lintegral_indicator (TauCeti.Probability.measurableSet_dirichletChartRegion i₀),
      Measure.restrict_restrict (TauCeti.Probability.measurableSet_dirichletChartRegion i₀),
      lintegral_const, Measure.restrict_apply_univ, Set.inter_comm]
  let ν : Measure ({i : Fin (d + 1) // i ≠ i₀} → ℝ) :=
    (volume : Measure _).withDensity (TauCeti.Probability.dirichletChartPDF (fun _ ↦ 1) i₀)
  let _ : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact TauCeti.Probability.lintegral_dirichletChartPDF_eq_one (fun _ ↦ zero_lt_one) i₀⟩
  let _ : IsProbabilityMeasure (gammaMeasure ((d : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  have hcomp_map : (fun t : Fin (d + 1) → ℝ ↦
      (WithLp.toLp 2 (fun j : Fin d ↦ t j.castSucc / ∑ i, t i), ∑ i, t i)) =
      (Prod.swap ∘ Prod.map id φ) ∘
        TauCeti.Probability.dirichletChartCoords i₀ ∘ ⇑(Equiv.piSplitAt i₀ fun _ ↦ ℝ) := by
    funext t
    have htot : t i₀ + ∑ k : {i : Fin (d + 1) // i ≠ i₀}, t k = ∑ i, t i :=
      (Fintype.sum_eq_add_sum_subtype_ne t i₀).symm
    apply Prod.ext
    · ext j
      change t j.castSucc / ∑ i, t i =
        φ (TauCeti.Probability.dirichletChartCoords i₀ (t i₀, fun k ↦ t k)).2 j
      rw [hφ_apply, TauCeti.Probability.dirichletChartCoords_snd_apply, htot]; rfl
    · simpa [TauCeti.Probability.dirichletChartCoords_fst] using htot.symm
  have hcoords_meas := TauCeti.Probability.measurable_dirichletChartCoords i₀
  rw [hcomp_map, ← Measure.map_map (measurable_swap.comp (measurable_id.prodMap hφ_meas))
      (hcoords_meas.comp hsplit.measurable),
    ← Measure.map_map hcoords_meas hsplit.measurable, hsplit.map_eq,
    TauCeti.Probability.map_dirichletChartCoords_prod_gammaMeasure (fun _ ↦ zero_lt_one) i₀]
  have hsum : ∑ _i : Fin (d + 1), (1 : ℝ) = (d : ℝ) + 1 := by simp
  rw [hsum, ← Measure.map_map measurable_swap (measurable_id.prodMap hφ_meas),
    ← Measure.map_prod_map _ _ measurable_id hφ_meas, Measure.map_id]
  change ((gammaMeasure ((d : ℝ) + 1) 1).prod (ν.map φ)).map Prod.swap = _
  have hν_map : ν.map φ = ENNReal.ofReal (d.factorial : ℝ) • volume.restrict (posSimplex d) := by
    dsimp [ν]; rw [hwd, Measure.map_smul _ hφ_meas.aemeasurable, hmap_res]
  let _ : IsProbabilityMeasure (ν.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  rw [Measure.prod_swap, hν_map]

private theorem measurable_ballMap (d : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ((Convex.lpNorm 1 p.1 + |p.2|)⁻¹ • p.1, Convex.lpNorm 1 p.1 + |p.2|)) :=
  (continuous_smul.measurable.comp
    (((measurable_lpNorm 1).comp measurable_fst |>.add
      (continuous_abs.measurable.comp measurable_snd)).inv.prodMk measurable_fst)).prodMk
    ((measurable_lpNorm 1).comp measurable_fst |>.add
      (continuous_abs.measurable.comp measurable_snd))

/-- Barthe–Guédon–Mendelson–Naor representation (`Thm 1`): for $(W_1, \dots, W_d, W_{d+1})$
i.i.d. standard Laplace, $W_{1..d} / (\|W_{1..d}\|_1 + |W_{d+1}|)$ is uniformly distributed on
$B_1^d$ and independent of $\|W_{1..d}\|_1 + |W_{d+1}| \sim \mathrm{Gamma}(d+1, 1)$. -/
theorem bartheGuedonMendelsonNaor_joint (d : ℕ) :
    ((laplaceProductMeasure d).prod (TauCeti.Probability.laplaceMeasure 0 1)).map
        (fun p ↦ ((Convex.lpNorm 1 p.1 + |p.2|)⁻¹ • p.1, Convex.lpNorm 1 p.1 + |p.2|)) =
      (uniformL1BallMeasure d).prod (gammaMeasure ((d : ℝ) + 1) 1) := by
  let _ : IsProbabilityMeasure TauCeti.Probability.rademacherMeasure := inferInstance
  let _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  let _ : IsProbabilityMeasure (laplaceProductMeasure d) :=
    isProbabilityMeasure_laplaceProductMeasure d
  let _ : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  let _ : IsProbabilityMeasure (gammaMeasure ((d : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  let _ : IsProbabilityMeasure (uniformL1BallMeasure d) :=
    isProbabilityMeasure_uniformL1BallMeasure d
  let μRad := Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)
  let μGamD := Measure.pi (fun _ : Fin d ↦ gammaMeasure (1 : ℝ) 1)
  let μGamD1 := Measure.pi (fun _ : Fin (d + 1) ↦ gammaMeasure (1 : ℝ) 1)
  let Fabs : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun q ↦ ((Convex.lpNorm 1 q.1 + q.2)⁻¹ • q.1, Convex.lpNorm 1 q.1 + q.2)
  have hFabs : Measurable Fabs :=
    (continuous_smul.measurable.comp
      (((measurable_lpNorm 1).comp measurable_fst |>.add measurable_snd).inv.prodMk
        measurable_fst)).prodMk ((measurable_lpNorm 1).comp measurable_fst |>.add measurable_snd)
  have hstep1 : ((laplaceProductMeasure d).prod (TauCeti.Probability.laplaceMeasure 0 1)).map
      (fun p ↦ ((Convex.lpNorm 1 p.1 + |p.2|)⁻¹ • p.1, Convex.lpNorm 1 p.1 + |p.2|)) =
      ((laplaceProductMeasure d).prod (gammaMeasure (1 : ℝ) 1)).map Fabs := by
    have hcomp : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ((Convex.lpNorm 1 p.1 + |p.2|)⁻¹ • p.1, Convex.lpNorm 1 p.1 + |p.2|)) =
        Fabs ∘ Prod.map id abs := rfl
    rw [hcomp, ← Measure.map_map hFabs (measurable_id.prodMap continuous_abs.measurable),
      ← Measure.map_prod_map _ _ measurable_id continuous_abs.measurable, Measure.map_id,
      abs_laplaceMeasure]
  let ψ1 : (Fin d → ℝ) × (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun q ↦ (WithLp.toLp 2 (fun j : Fin d ↦ q.1 j * q.2 j.castSucc), q.2 (Fin.last d))
  have hψ1 : Measurable ψ1 :=
    ((WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun j ↦
      ((measurable_pi_apply j).comp measurable_fst).mul
        ((measurable_pi_apply j.castSucc).comp measurable_snd))).prodMk
      ((measurable_pi_apply (Fin.last d)).comp measurable_snd)
  have hstep2 : (μRad.prod μGamD1).map ψ1 =
      (laplaceProductMeasure d).prod (gammaMeasure (1 : ℝ) 1) := by
    let eSucc := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
    have hmp_succ : μGamD1.map eSucc = (gammaMeasure (1 : ℝ) 1).prod μGamD :=
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (d + 1) ↦ gammaMeasure (1 : ℝ) 1) (Fin.last d)).map_eq
    let splitLast : (Fin (d + 1) → ℝ) → (Fin d → ℝ) × ℝ :=
      fun t ↦ (fun j : Fin d ↦ t j.castSucc, t (Fin.last d))
    have hsplitLast : μGamD1.map splitLast = μGamD.prod (gammaMeasure (1 : ℝ) 1) := by
      have hcomp : splitLast = Prod.swap ∘ ⇑eSucc := by
        funext t; apply Prod.ext
        · ext j; simp [splitLast, eSucc]; rfl
        · simp [splitLast, eSucc]
      rw [hcomp, ← Measure.map_map measurable_swap eSucc.measurable, hmp_succ, Measure.prod_swap]
    have hsplitLast_meas : Measurable splitLast :=
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc).prodMk
        (measurable_pi_apply (Fin.last d))
    let mulCoord : (Fin d → ℝ) × (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ WithLp.toLp 2 (fun j ↦ p.1 j * p.2 j)
    have hmulCoord : Measurable mulCoord :=
      (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun j ↦
        ((measurable_pi_apply j).comp measurable_fst).mul
          ((measurable_pi_apply j).comp measurable_snd))
    have hcomp_ψ : ψ1 = (Prod.map mulCoord id ∘ ⇑MeasurableEquiv.prodAssoc.symm) ∘
        Prod.map id splitLast := rfl
    rw [hcomp_ψ, ← Measure.map_map
        ((hmulCoord.prodMap measurable_id).comp MeasurableEquiv.prodAssoc.symm.measurable)
        (measurable_id.prodMap hsplitLast_meas),
      ← Measure.map_prod_map _ _ measurable_id hsplitLast_meas, Measure.map_id, hsplitLast,
      ← Measure.map_map (hmulCoord.prodMap measurable_id)
        MeasurableEquiv.prodAssoc.symm.measurable,
      (measurePreserving_prodAssoc μRad μGamD (gammaMeasure (1 : ℝ) 1)).symm.map_eq]
    change (((μRad.prod μGamD).prod (gammaMeasure (1 : ℝ) 1)).map (Prod.map mulCoord id)) = _
    rw [← Measure.map_prod_map _ _ hmulCoord measurable_id, Measure.map_id,
      laplaceProductMeasure_eq_map_rademacher_prod_gamma d]
  rw [hstep1, ← hstep2, Measure.map_map hFabs hψ1]
  have hae : (fun q ↦ Fabs (ψ1 q)) =ᵐ[μRad.prod μGamD1]
      (fun q ↦ (WithLp.toLp 2 (fun j : Fin d ↦ q.1 j * (q.2 j.castSucc / ∑ i, q.2 i)),
        ∑ i, q.2 i)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pi_rademacherMeasure d),
      Measure.quasiMeasurePreserving_snd.ae
        (TauCeti.Probability.ae_pos_pi_gammaMeasure (fun _ : Fin (d + 1) ↦ 1) (fun _ ↦ 1))]
      with q hε ht
    have hnorm : Convex.lpNorm 1 (ψ1 q).1 + (ψ1 q).2 = ∑ i : Fin (d + 1), q.2 i := by
      rw [Fin.sum_univ_castSucc, Convex.lpNorm_one_eq]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have habs_eps : |q.1 j| = 1 := by rcases hε j with h | h <;> simp [h]
      simp [ψ1, abs_mul, habs_eps, abs_of_pos (ht j.castSucc)]
    refine Prod.ext ?_ hnorm
    ext j; simp only [Fabs, ψ1, hnorm, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]; ring
  change (μRad.prod μGamD1).map (fun q ↦ Fabs (ψ1 q)) = _
  rw [Measure.map_congr hae]
  let normSum : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun t ↦ (WithLp.toLp 2 (fun j : Fin d ↦ t j.castSucc / ∑ i, t i), ∑ i, t i)
  have hnormSum : Measurable normSum :=
    ((WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply j.castSucc).div
        (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i))).prodMk
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
  let combine : (Fin d → ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun q ↦ (WithLp.toLp 2 (fun j ↦ q.1 j * q.2.1 j), q.2.2)
  have hcombine : Measurable combine :=
    ((WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun j ↦
      ((measurable_pi_apply j).comp measurable_fst).mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp
          (measurable_fst.comp measurable_snd)))).prodMk (measurable_snd.comp measurable_snd)
  have hcomp1 : (fun q : (Fin d → ℝ) × (Fin (d + 1) → ℝ) ↦
      (WithLp.toLp 2 (fun j : Fin d ↦ q.1 j * (q.2 j.castSucc / ∑ i, q.2 i)), ∑ i, q.2 i)) =
      combine ∘ Prod.map id normSum := rfl
  rw [hcomp1, ← Measure.map_map hcombine (measurable_id.prodMap hnormSum),
    ← Measure.map_prod_map _ _ measurable_id hnormSum, Measure.map_id,
    map_dirichletChartCoords_last_gammaMeasure d]
  let νSimplex : Measure (EuclideanSpace ℝ (Fin d)) :=
    ENNReal.ofReal (d.factorial : ℝ) • volume.restrict (posSimplex d)
  have hν_fin : IsFiniteMeasure νSimplex := ⟨by
    dsimp [νSimplex]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    have hsub : posSimplex d ⊆ l1OpenBall d := fun u ⟨hp, hs⟩ ↦ by
      rw [mem_l1OpenBall_iff, Convex.lpNorm_one_eq]; simpa [fun j ↦ abs_of_pos (hp j)] using hs
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (measure_mono hsub)
      (by rw [volume_l1OpenBall]; exact ENNReal.ofReal_lt_top))⟩
  have hassoc : μRad.prod (νSimplex.prod (gammaMeasure ((d : ℝ) + 1) 1)) =
      ((μRad.prod νSimplex).prod (gammaMeasure ((d : ℝ) + 1) 1)).map MeasurableEquiv.prodAssoc :=
    Measure.prodAssoc_prod.symm
  rw [hassoc, Measure.map_map hcombine MeasurableEquiv.prodAssoc.measurable]
  let mulVec : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ WithLp.toLp 2 (fun i ↦ q.1 i * q.2 i)
  have hmulVec : Measurable mulVec :=
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable.comp measurable_snd))
  have hcomp2 : combine ∘ MeasurableEquiv.prodAssoc = Prod.map mulVec id := rfl
  rw [hcomp2, ← Measure.map_prod_map _ _ hmulVec measurable_id, Measure.map_id]
  congr 1
  have hmap_rad := map_prod_pi_rademacherMeasure νSimplex
    (fun (ε : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) ↦ WithLp.toLp 2 (fun i ↦ ε i * u i))
    hmulVec
  have horth : ∀ σ : Fin d → Bool,
      (fun u : EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 (fun i ↦ (if σ i then (1 : ℝ) else -1) * u i)) = orthantSign σ :=
    fun σ ↦ funext fun u ↦ (orthantSign_def σ u).symm
  simp_rw [horth] at hmap_rad
  dsimp [νSimplex] at hmap_rad
  have hmap_smul : ∀ σ : Fin d → Bool,
      (ENNReal.ofReal (d.factorial : ℝ) • volume.restrict (posSimplex d)).map (orthantSign σ) =
        ENNReal.ofReal (d.factorial : ℝ) •
          ((volume.restrict (posSimplex d)).map (orthantSign σ)) :=
    fun σ ↦ Measure.map_smul _ (measurable_orthantSign σ).aemeasurable
  simp_rw [hmap_smul, ← Finset.smul_sum, smul_smul] at hmap_rad
  rw [hmap_rad, sum_restrict_orthantSign_posSimplex d, uniformL1BallMeasure_def]
  congr 1
  rw [volume_l1OpenBall d]
  have h2pow : ((2 : ℝ≥0∞) ^ d)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ d)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
  rw [h2pow, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

theorem bartheGuedonMendelsonNaor_ball (d : ℕ) :
    ((laplaceProductMeasure d).prod (TauCeti.Probability.laplaceMeasure 0 1)).map
        (fun p ↦ (Convex.lpNorm 1 p.1 + |p.2|)⁻¹ • p.1) =
      uniformL1BallMeasure d := by
  let _ : IsProbabilityMeasure (gammaMeasure ((d : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  have h := congrArg (Measure.map Prod.fst) (bartheGuedonMendelsonNaor_joint d)
  rw [Measure.map_map measurable_fst (measurable_ballMap d), Measure.map_fst_prod,
    measure_univ, one_smul] at h
  exact h

theorem bartheGuedonMendelsonNaor_indepFun (d : ℕ) :
    IndepFun (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (Convex.lpNorm 1 p.1 + |p.2|)⁻¹ • p.1)
      (fun p ↦ Convex.lpNorm 1 p.1 + |p.2|)
      ((laplaceProductMeasure d).prod (TauCeti.Probability.laplaceMeasure 0 1)) := by
  let _ : IsProbabilityMeasure (laplaceProductMeasure d) :=
    isProbabilityMeasure_laplaceProductMeasure d
  let _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  let _ : IsProbabilityMeasure (uniformL1BallMeasure d) :=
    isProbabilityMeasure_uniformL1BallMeasure d
  let _ : IsProbabilityMeasure (gammaMeasure ((d : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (Convex.lpNorm 1 p.1 + |p.2|)⁻¹ • p.1) := measurable_fst.comp (measurable_ballMap d)
  have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Convex.lpNorm 1 p.1 + |p.2|) := measurable_snd.comp (measurable_ballMap d)
  have hrad : ((laplaceProductMeasure d).prod (TauCeti.Probability.laplaceMeasure 0 1)).map
      (fun p ↦ Convex.lpNorm 1 p.1 + |p.2|) = gammaMeasure ((d : ℝ) + 1) 1 := by
    have h := congrArg (Measure.map Prod.snd) (bartheGuedonMendelsonNaor_joint d)
    rw [Measure.map_map measurable_snd (measurable_ballMap d), Measure.map_snd_prod,
      measure_univ, one_smul] at h
    exact h
  rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable,
    bartheGuedonMendelsonNaor_joint d, bartheGuedonMendelsonNaor_ball d, hrad]

/-! ### Gamma Bound and Uniform $\ell_q$ / $\ell_2$ Moment Bounds -/

private theorem factorial_le_pow_pred {n : ℕ} (hn : 1 ≤ n) : n.factorial ≤ n ^ (n - 1) := by
  induction n with
  | zero => contradiction
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · have ih' := ih (Nat.succ_pos k)
      rw [Nat.factorial_succ, Nat.add_sub_cancel, Nat.pow_succ']
      exact Nat.mul_le_mul_left _ (le_trans ih' (Nat.pow_le_pow_left (Nat.le_succ _) _))

/-- For every $q \ge 1$, $\Gamma(q + 1) \le q^q$. -/
theorem gamma_add_one_le_rpow_self {q : ℝ} (hq : 1 ≤ q) : Real.Gamma (q + 1) ≤ q ^ q := by
  set n : ℕ := ⌊q⌋₊
  set θ : ℝ := q - n
  have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hq)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one q)
  have hq_eq : q = (n : ℝ) + θ := (add_sub_cancel _ _).symm
  rcases eq_or_lt_of_le hθ0 with hθz | hθ_pos
  · have hq_nat : q = n := by linarith
    rw [hq_nat, Real.Gamma_nat_eq_factorial, Real.rpow_natCast]
    exact_mod_cast le_trans (factorial_le_pow_pred hn1) (Nat.pow_le_pow_right hn1 (Nat.sub_le n 1))
  · have hgam_le : Real.Gamma (q + 1) ≤ (n.factorial : ℝ) * ((n : ℝ) + 1) ^ θ := by
      have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
        (s := (n : ℝ) + 1) (t := (n : ℝ) + 2) (a := 1 - θ) (b := θ)
        (by positivity) (by positivity) (sub_pos.mpr hθ1) hθ_pos (sub_add_cancel 1 θ)
      have harg : (1 - θ) * ((n : ℝ) + 1) + θ * ((n : ℝ) + 2) = q + 1 := by linarith
      have hg2 : Real.Gamma ((n : ℝ) + 2) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [show (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
          Real.Gamma_nat_eq_factorial, Nat.factorial_succ]
        push_cast; ring
      rw [harg, Real.Gamma_nat_eq_factorial, hg2,
        Real.mul_rpow (by positivity) (by positivity)] at hconv
      refine le_trans hconv (le_of_eq ?_)
      rw [mul_left_comm, ← Real.rpow_add (by positivity : (0 : ℝ) < n.factorial),
        sub_add_cancel, Real.rpow_one, mul_comm]
    rcases eq_or_lt_of_le hn1 with hn_one | hn2
    · have hn_eq1 : (n : ℝ) = 1 := by exact_mod_cast hn_one.symm
      have hfac1 : (n.factorial : ℝ) = 1 := by rw [← hn_one]; norm_num
      have hq1 : (0 : ℝ) < 1 + θ := by positivity
      have hq_eq1 : q = 1 + θ := by linarith
      rw [hfac1, one_mul, hn_eq1, show (1 : ℝ) + 1 = 2 by norm_num] at hgam_le
      refine le_trans hgam_le ?_
      rw [hq_eq1, Real.rpow_def_of_pos zero_lt_two, Real.rpow_def_of_pos hq1, Real.exp_le_exp]
      have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have hlog2 : Real.log 2 ≤ 1 := ((Real.log_lt_iff_lt_exp zero_lt_two).mpr hexp).le
      have hlog1 : θ ≤ (1 + θ) * Real.log (1 + θ) := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq1)
        rw [Real.log_inv] at h
        have h2 : θ / (1 + θ) ≤ Real.log (1 + θ) := by
          have h3 : 1 - (1 + θ)⁻¹ = θ / (1 + θ) := by field_simp [hq1.ne']; ring
          linarith
        calc θ = (1 + θ) * (θ / (1 + θ)) := by field_simp [hq1.ne']
          _ ≤ (1 + θ) * Real.log (1 + θ) := mul_le_mul_of_nonneg_left h2 hq1.le
      linarith [mul_le_mul_of_nonneg_left hlog2 hθ_pos.le]
    · have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ ((n - 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast factorial_le_pow_pred hn1
      have hsq : (n : ℝ) + 1 ≤ (n : ℝ) ^ (2 : ℝ) := by
        have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith
      have hpow_θ : ((n : ℝ) + 1) ^ θ ≤ (n : ℝ) ^ (2 * θ) :=
        le_trans (Real.rpow_le_rpow (by positivity) hsq hθ_pos.le)
          (by rw [← Real.rpow_mul hn_pos.le])
      have hexp_le : ((n - 1 : ℕ) : ℝ) + 2 * θ ≤ q := by
        have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn1]
        linarith
      calc Real.Gamma (q + 1) ≤ (n.factorial : ℝ) * ((n : ℝ) + 1) ^ θ := hgam_le
        _ ≤ (n : ℝ) ^ ((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 * θ) :=
          mul_le_mul hfac hpow_θ (by positivity) (by positivity)
        _ = (n : ℝ) ^ (((n - 1 : ℕ) : ℝ) + 2 * θ) := (Real.rpow_add hn_pos _ _).symm
        _ ≤ (n : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
        _ ≤ q ^ q := Real.rpow_le_rpow hn_pos.le (by linarith) (by positivity)

private theorem integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem map_coord_laplaceProductMeasure (d : ℕ) (i : Fin d) :
    (laplaceProductMeasure d).map (fun w ↦ w i) = TauCeti.Probability.laplaceMeasure 0 1 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  rw [laplaceProductMeasure_def, Measure.map_map (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
    (WithLp.measurable_toLp 2 (Fin d → ℝ))]
  change (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.laplaceMeasure 0 1).map
    (Function.eval i) = _
  exact (measurePreserving_eval (fun _ : Fin d ↦ TauCeti.Probability.laplaceMeasure 0 1) i).map_eq

private theorem map_abs_coord_laplaceProductMeasure (d : ℕ) (i : Fin d) :
    (laplaceProductMeasure d).map (fun w ↦ |w i|) = gammaMeasure (1 : ℝ) 1 := by
  have hm : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
  rw [← abs_laplaceMeasure, ← map_coord_laplaceProductMeasure d i,
    Measure.map_map continuous_abs.measurable hm]
  rfl

private theorem integrable_abs_coord_rpow_laplaceProductMeasure (d : ℕ) {r : ℝ} (hr : -1 < r)
    (i : Fin d) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ |w i| ^ r) (laplaceProductMeasure d) := by
  have hm : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ |w i|) :=
    continuous_abs.measurable.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
  have hint := (TauCeti.Probability.integrable_rpow_gammaMeasure_iff one_pos one_pos r).mpr hr
  rw [← map_abs_coord_laplaceProductMeasure d i] at hint
  exact hint.comp_measurable hm

private theorem integral_abs_coord_rpow_laplaceProductMeasure (d : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (i : Fin d) :
    ∫ w : EuclideanSpace ℝ (Fin d), |w i| ^ r ∂laplaceProductMeasure d = Real.Gamma (r + 1) := by
  have hm : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ |w i|) :=
    continuous_abs.measurable.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
  have hfm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ r)
      ((laplaceProductMeasure d).map fun w ↦ |w i|) :=
    (Real.continuous_rpow_const hr).aestronglyMeasurable
  rw [← integral_map hm.aemeasurable hfm, map_abs_coord_laplaceProductMeasure d i,
    TauCeti.Probability.integral_rpow_gammaMeasure one_pos one_pos (by linarith)]
  simp [add_comm]

theorem integrable_lpNorm_uniformL1BallMeasure (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Integrable (Convex.lpNorm (d := d) q) (uniformL1BallMeasure d) := by
  let _ : IsProbabilityMeasure (uniformL1BallMeasure d) :=
    isProbabilityMeasure_uniformL1BallMeasure d
  refine Integrable.of_bound (continuous_lpNorm q).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_l1OpenBall_uniformL1BallMeasure] with u hu
  rw [Real.norm_of_nonneg (Convex.lpNorm_nonneg q u)]
  exact le_trans (Convex.lpNorm_le_of_le le_rfl (Fact.out : (1 : ℝ≥0∞) ≤ q) u)
    (mem_l1OpenBall_iff.mp hu).le

theorem integrable_lpNorm_rpow_laplaceProductMeasure (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq_top : q ≠ ⊤) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ Convex.lpNorm q w ^ q.toReal)
      (laplaceProductMeasure d) := by
  have hq0 : (0 : ℝ≥0∞) < q := lt_of_lt_of_le zero_lt_one Fact.out
  have hq_ge1 : (1 : ℝ) ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hq_top (Fact.out : (1 : ℝ≥0∞) ≤ q)
  simp_rw [Convex.lpNorm_rpow_eq_sum hq0 hq_top]
  exact integrable_finset_sum_fun _ Finset.univ _ fun i _ ↦
    integrable_abs_coord_rpow_laplaceProductMeasure d (by linarith) i

/-- Lemma 2 (`eq:moments_uniform_l1`): for $q \in [1, \infty)$ and $U \sim \mathrm{Unif}(B_1^d)$,
$\mathbb{E}\|U\|_q \le \frac{q d^{1/q}}{d + 1}$. -/
theorem integral_lpNorm_uniformL1BallMeasure_le (hd : 0 < d) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq_top : q ≠ ⊤) :
    ∫ u, Convex.lpNorm q u ∂uniformL1BallMeasure d ≤
      q.toReal * (d : ℝ) ^ q⁻¹.toReal / ((d : ℝ) + 1) := by
  let _ : IsProbabilityMeasure (laplaceProductMeasure d) :=
    isProbabilityMeasure_laplaceProductMeasure d
  let _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  let _ : IsProbabilityMeasure (uniformL1BallMeasure d) :=
    isProbabilityMeasure_uniformL1BallMeasure d
  let _ : IsProbabilityMeasure (gammaMeasure ((d : ℝ) + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  have hq0 : (0 : ℝ≥0∞) < q := lt_of_lt_of_le zero_lt_one Fact.out
  have hq_ge1 : (1 : ℝ) ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hq_top (Fact.out : (1 : ℝ≥0∞) ≤ q)
  have hq_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hq_ge1
  have hInt_lp : Integrable (Convex.lpNorm (d := d) q) (laplaceProductMeasure d) := by
    have hInt1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, |w i|)
        (laplaceProductMeasure d) :=
      integrable_finset_sum_fun _ Finset.univ _ fun i _ ↦ by
        simpa using integrable_abs_coord_rpow_laplaceProductMeasure d (r := 1) (by norm_num) i
    refine hInt1.mono' (continuous_lpNorm q).aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (Convex.lpNorm_nonneg q w)]
    simpa [Convex.lpNorm_one_eq] using Convex.lpNorm_le_of_le le_rfl (Fact.out : (1 : ℝ≥0∞) ≤ q) w
  have hae_pos : ∀ᵐ y ∂TauCeti.Probability.laplaceMeasure 0 1, 0 < |y| :=
    (ae_map_iff continuous_abs.measurable.aemeasurable measurableSet_Ioi).mp
      (by rw [abs_laplaceMeasure]; exact TauCeti.Probability.ae_pos_gammaMeasure 1 1)
  have hae_eq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ Convex.lpNorm q p.1) =ᵐ[
      (laplaceProductMeasure d).prod (TauCeti.Probability.laplaceMeasure 0 1)]
      (fun p ↦ Convex.lpNorm q ((Convex.lpNorm 1 p.1 + |p.2|)⁻¹ • p.1) *
        (Convex.lpNorm 1 p.1 + |p.2|)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae_pos] with p hp
    have hs : 0 < Convex.lpNorm 1 p.1 + |p.2| :=
      add_pos_of_nonneg_of_pos (Convex.lpNorm_nonneg 1 p.1) hp
    rw [Convex.lpNorm_smul Fact.out, abs_of_pos (inv_pos.mpr hs)]; field_simp [hs.ne']
  have hrel : ∫ w, Convex.lpNorm q w ∂laplaceProductMeasure d =
      (∫ u, Convex.lpNorm q u ∂uniformL1BallMeasure d) * ((d : ℝ) + 1) := by
    have hlhs : ∫ p, Convex.lpNorm q p.1 ∂((laplaceProductMeasure d).prod
        (TauCeti.Probability.laplaceMeasure 0 1)) =
        ∫ w, Convex.lpNorm q w ∂laplaceProductMeasure d := by
      simpa using MeasureTheory.integral_prod_mul (μ := laplaceProductMeasure d)
        (ν := TauCeti.Probability.laplaceMeasure 0 1)
        (Convex.lpNorm (d := d) q) (fun _ : ℝ ↦ (1 : ℝ))
    have hfm : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ Convex.lpNorm q z.1 * z.2)
        (((laplaceProductMeasure d).prod (TauCeti.Probability.laplaceMeasure 0 1)).map
          (fun p ↦ ((Convex.lpNorm 1 p.1 + |p.2|)⁻¹ • p.1, Convex.lpNorm 1 p.1 + |p.2|))) :=
      (((continuous_lpNorm q).comp continuous_fst).mul continuous_snd).aestronglyMeasurable
    rw [← hlhs, integral_congr_ae hae_eq]
    rw [← integral_map (measurable_ballMap d).aemeasurable hfm, bartheGuedonMendelsonNaor_joint d,
      MeasureTheory.integral_prod_mul (Convex.lpNorm (d := d) q) (fun s : ℝ ↦ s),
      TauCeti.Probability.integral_id_gammaMeasure (by positivity) one_pos, div_one]
  have hjen : (∫ w, Convex.lpNorm q w ∂laplaceProductMeasure d) ^ q.toReal ≤
      ∫ w, Convex.lpNorm q w ^ q.toReal ∂laplaceProductMeasure d :=
    (convexOn_rpow hq_ge1).map_integral_le
      (Real.continuous_rpow_const hq_pos.le).continuousOn isClosed_Ici
      (Eventually.of_forall fun w ↦ Convex.lpNorm_nonneg q w) hInt_lp
      (integrable_lpNorm_rpow_laplaceProductMeasure d q hq_top)
  have hint_rpow : ∫ w, Convex.lpNorm q w ^ q.toReal ∂laplaceProductMeasure d =
      (d : ℝ) * Real.Gamma (q.toReal + 1) := by
    simp_rw [Convex.lpNorm_rpow_eq_sum hq0 hq_top]
    rw [integral_finset_sum_fun _ Finset.univ _ fun i _ ↦
      integrable_abs_coord_rpow_laplaceProductMeasure d (by linarith) i]
    simp_rw [integral_abs_coord_rpow_laplaceProductMeasure d hq_pos.le]
    simp
  have hbound : (∫ w, Convex.lpNorm q w ∂laplaceProductMeasure d) ^ q.toReal ≤
      (d : ℝ) * q.toReal ^ q.toReal := by
    refine le_trans hjen ?_
    rw [hint_rpow]
    exact mul_le_mul_of_nonneg_left (gamma_add_one_le_rpow_self hq_ge1) (Nat.cast_nonneg d)
  have hint_nonneg : 0 ≤ ∫ w, Convex.lpNorm q w ∂laplaceProductMeasure d :=
    integral_nonneg fun w ↦ Convex.lpNorm_nonneg q w
  have hle_exp := Real.rpow_le_rpow (Real.rpow_nonneg hint_nonneg _) hbound
    (one_div_nonneg.mpr hq_pos.le)
  have hlhs_exp : ((∫ w, Convex.lpNorm q w ∂laplaceProductMeasure d) ^ q.toReal) ^ (1 / q.toReal) =
      ∫ w, Convex.lpNorm q w ∂laplaceProductMeasure d := by
    rw [← Real.rpow_mul hint_nonneg, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  have hrhs_exp : ((d : ℝ) * q.toReal ^ q.toReal) ^ (1 / q.toReal) =
      q.toReal * (d : ℝ) ^ q⁻¹.toReal := by
    rw [Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hq_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      ENNReal.toReal_inv, one_div, mul_comm]
  rw [hlhs_exp, hrhs_exp, hrel] at hle_exp
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)).mpr hle_exp

theorem integrable_norm_sq_uniformL1SphereMeasure (hd : 0 < d) :
    Integrable (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ‖ζ‖ ^ 2) (uniformL1SphereMeasure d) := by
  let _ : IsProbabilityMeasure (uniformL1SphereMeasure d) :=
    isProbabilityMeasure_uniformL1SphereMeasure hd
  refine Integrable.of_bound (continuous_norm.pow 2).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_l1Sphere_uniformL1SphereMeasure hd] with ζ hζ
  have hnorm : ‖ζ‖ ≤ 1 := by
    rw [← Convex.lpNorm_two_eq]
    exact le_trans (Convex.lpNorm_le_of_le le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 2) ζ)
      (mem_l1Sphere_iff.mp hζ).le
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg ζ]

/-- Second moment of a uniformly distributed vector on $\partial B_1^d$ (`lem:2ndmoment_l1`):
for $d > 0$, $\mathbb{E}\|\zeta\|_2^2 = \frac{2}{d + 1}$. -/
theorem integral_norm_sq_uniformL1SphereMeasure (hd : 0 < d) :
    ∫ ζ : EuclideanSpace ℝ (Fin d), ‖ζ‖ ^ 2 ∂uniformL1SphereMeasure d = 2 / ((d : ℝ) + 1) := by
  let _ : IsProbabilityMeasure (laplaceProductMeasure d) :=
    isProbabilityMeasure_laplaceProductMeasure d
  let _ : IsProbabilityMeasure (uniformL1SphereMeasure d) :=
    isProbabilityMeasure_uniformL1SphereMeasure hd
  let _ : IsProbabilityMeasure (gammaMeasure (d : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hd) one_pos
  have hae_sq : (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2) =ᵐ[laplaceProductMeasure d]
      (fun w ↦ ‖(Convex.lpNorm 1 w)⁻¹ • w‖ ^ 2 * (Convex.lpNorm 1 w) ^ 2) := by
    filter_upwards [ae_lpNorm_one_pos_laplaceProductMeasure hd] with w hw
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), mul_pow, inv_pow]
    field_simp [hw.ne']
  have hrhs : ∫ w, ‖(Convex.lpNorm 1 w)⁻¹ • w‖ ^ 2 * (Convex.lpNorm 1 w) ^ 2
        ∂laplaceProductMeasure d =
      (∫ ζ, ‖ζ‖ ^ 2 ∂uniformL1SphereMeasure d) * ((d : ℝ) * ((d : ℝ) + 1)) := by
    have hfm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖z.1‖ ^ 2 * z.2 ^ 2)
        ((laplaceProductMeasure d).map
          fun w ↦ ((Convex.lpNorm 1 w)⁻¹ • w, Convex.lpNorm 1 w)) :=
      (((continuous_norm.pow 2).comp continuous_fst).mul
        (continuous_snd.pow 2)).aestronglyMeasurable
    rw [← integral_map (measurable_sphereMap d).aemeasurable hfm, schechtmanZinn_joint hd,
      MeasureTheory.integral_prod_mul (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ‖ζ‖ ^ 2)
        (fun r : ℝ ↦ r ^ 2),
      TauCeti.Probability.integral_sq_gammaMeasure (Nat.cast_pos.mpr hd) one_pos, one_pow, div_one]
  have hlhs : ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ 2 ∂laplaceProductMeasure d = 2 * (d : ℝ) := by
    have hsq_sum : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ 2 = ∑ i : Fin d, |w i| ^ 2 := fun w ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hInt : ∀ i : Fin d, Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ |w i| ^ 2)
        (laplaceProductMeasure d) := fun i ↦ by
      simpa [Real.rpow_two] using
        integrable_abs_coord_rpow_laplaceProductMeasure d (r := 2) (by norm_num) i
    have hval : ∀ i : Fin d, ∫ w : EuclideanSpace ℝ (Fin d), |w i| ^ 2 ∂laplaceProductMeasure d =
        2 := fun i ↦ by
      have hm : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) :=
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
      have hfm : AEStronglyMeasurable (fun y : ℝ ↦ |y| ^ 2)
          ((laplaceProductMeasure d).map fun w ↦ w i) :=
        (continuous_abs.pow 2).aestronglyMeasurable
      rw [← integral_map hm.aemeasurable hfm, map_coord_laplaceProductMeasure d i]
      simpa using TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure one_pos 0 2
    simp_rw [hsq_sum]; rw [integral_finset_sum_fun _ Finset.univ _ fun i _ ↦ hInt i]
    simp_rw [hval]; simp [mul_comm]
  have heq : 2 * (d : ℝ) =
      (∫ ζ, ‖ζ‖ ^ 2 ∂uniformL1SphereMeasure d) * ((d : ℝ) * ((d : ℝ) + 1)) := by
    rw [← hlhs, integral_congr_ae hae_sq, hrhs]
  have hd_eq : (∫ ζ, ‖ζ‖ ^ 2 ∂uniformL1SphereMeasure d) * ((d : ℝ) + 1) = 2 :=
    mul_left_cancel₀ (Nat.cast_pos.mpr hd).ne' (by linarith [heq])
  exact eq_div_of_mul_eq (by positivity) hd_eq

end

end Papers.arxiv_2205_13910
