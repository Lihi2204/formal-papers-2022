module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Lower bound for
   entropy production rate in stochastic systems far from equilibrium", arXiv:2204.00875 (v1),
   https://arxiv.org/abs/2204.00875v1, DOI: https://doi.org/10.1103/PhysRevE.106.L032101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00875.MeasurableInvolution

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Continuous Real-Line Involution KL–TV Inequality (Appendix, `S = ℝ`)

This module specializes the general measurable-space involution theorem from
`Papers.arxiv_2204_00875.MeasurableInvolution` to continuous probability densities $p : \mathbb{R}
\to \mathbb{R}_{\ge 0}$ under a differentiable involution $m : \mathbb{R} \to \mathbb{R}$
(`paper.tex`, Appendix, lines 294–328):

* Jacobian pushforward density $p'(s) = p(m(s)) |dm(s)/ds|$ (`transformedDensity`,
  `withDensity_ofReal_map_involutive`).
* Continuous normalized total variation
  $\Delta(p, p') = \frac{1}{2} \int_{-\infty}^{\infty} |p(s) - p'(s)|\,ds$
  (`tvDistHalf_withDensity_ofReal_eq_half_integral`) and Kullback–Leibler divergence
  $D(p \mid p') = \int_{-\infty}^{\infty} p(s) \ln(p(s) / p'(s))\,ds$
  (`toReal_klDiv_withDensity_ofReal_eq_integral`).
* Continuous real-line involution KL–TV inequality
  $B(\Delta(p, p')) \le D(p \mid p')$ (`involutionKLBound_half_integral_le_toReal_klDiv_real`,
  `eInvolutionKLBound_half_integral_le_klDiv_real`).
* Concrete non-degenerate smooth witness `sechTiltedDensity` on `ℝ` under reflection `s ↦ -s`,
  with exact normalization `∫ s, p(s) = 1`, exact total variation `Δ(p, p') = 1 / π`, and
  strictly positive lower bound `0 < B(1 / π) ≤ D(p ‖ p')` (`sechTiltedDensity_witness_bound`).

## Main declarations

* `Papers.arxiv_2204_00875.transformedDensity`,
  `Papers.arxiv_2204_00875.withDensity_ofReal_map_involutive`: Jacobian pushforward density.
* `Papers.arxiv_2204_00875.tvDistHalf_withDensity_ofReal_eq_half_integral`,
  `Papers.arxiv_2204_00875.toReal_klDiv_withDensity_ofReal_eq_integral`: continuous TV and KL.
* `Papers.arxiv_2204_00875.involutionKLBound_half_integral_le_toReal_klDiv_real`,
  `Papers.arxiv_2204_00875.eInvolutionKLBound_half_integral_le_klDiv_real`: continuous real-line
  KL–TV lower bound (Appendix, Eq. (38)).
* `Papers.arxiv_2204_00875.sechTiltedDensity`,
  `Papers.arxiv_2204_00875.tvDistHalf_sechTiltedDensity`,
  `Papers.arxiv_2204_00875.sechTiltedDensity_witness_bound`: concrete smooth real-line witness.

## Source correspondence

`paper.tex` (`arXiv:2204.00875v1`, Appendix):
* Lines 294–328 (`S = ℝ` specialization of Eqs. (32)–(38)).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2204_00875

open InformationTheory MeasureTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### Continuous real-line specialization `S = ℝ` (`paper.tex`, line 294) -/

section RealLineDensity

/-- Transformed probability density $p'(s) := p(m(s)) |dm(s)/ds|$ under a differentiable
involution `m : ℝ → ℝ` (`paper.tex`, line 294). -/
noncomputable def transformedDensity (p m : ℝ → ℝ) (s : ℝ) : ℝ :=
  p (m s) * |deriv m s|

/-- Definitional unfolding of `transformedDensity`. -/
theorem transformedDensity_def (p m : ℝ → ℝ) (s : ℝ) :
    transformedDensity p m s = p (m s) * |deriv m s| := by rfl

/-- Nonnegativity of `transformedDensity` when `p` is nonnegative. -/
theorem transformedDensity_nonneg {p : ℝ → ℝ} (hp : ∀ s, 0 ≤ p s) (m : ℝ → ℝ) (s : ℝ) :
    0 ≤ transformedDensity p m s :=
  mul_nonneg (hp (m s)) (abs_nonneg _)

/-- Integrability of `transformedDensity p m` when `p` is integrable and `m` is a differentiable
involution. -/
theorem integrable_transformedDensity {p : ℝ → ℝ} (hp_int : Integrable p volume) {m : ℝ → ℝ}
    (hm_inv : Function.Involutive m) (hm_diff : Differentiable ℝ m) :
    Integrable (transformedDensity p m) volume := by
  have himage : m '' Set.univ = Set.univ := by
    ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨m y, trivial, hm_inv y⟩⟩
  have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ (fun x _ ↦ (hm_diff x).hasDerivAt.hasDerivWithinAt)
    hm_inv.injective.injOn p
  rw [himage, integrableOn_univ, integrableOn_univ] at hiff
  refine (hiff.mp hp_int).congr (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, transformedDensity_def]

/-- **Jacobian pushforward density formula (`paper.tex`, line 294)**: for an integrable nonnegative
density `p : ℝ → ℝ` and a differentiable involution `m : ℝ → ℝ`, pushing forward
`volume.withDensity (ENNReal.ofReal ∘ p)` along `m` yields the measure with density
`transformedDensity p m`. -/
theorem withDensity_ofReal_map_involutive {p : ℝ → ℝ} (hp_nonneg : ∀ s, 0 ≤ p s)
    (hp_int : Integrable p volume) {m : ℝ → ℝ} (hm_inv : Function.Involutive m)
    (hm_diff : Differentiable ℝ m) :
    (volume.withDensity (fun s ↦ ENNReal.ofReal (p s))).map m =
      volume.withDensity (fun s ↦ ENNReal.ofReal (transformedDensity p m s)) := by
  let e : ℝ ≃ᵐ ℝ := involutiveMeasurableEquiv hm_inv hm_diff.continuous.measurable
  have hp'_int : Integrable (transformedDensity p m) volume :=
    integrable_transformedDensity hp_int hm_inv hm_diff
  ext A hA
  have hmap : (volume.withDensity (fun s ↦ ENNReal.ofReal (p s))).map m A =
      (volume.withDensity (fun s ↦ ENNReal.ofReal (p s))).map e.symm A := by
    have hsymm : (e.symm : ℝ → ℝ) = m :=
      funext (involutiveMeasurableEquiv_symm_apply hm_inv hm_diff.continuous.measurable)
    rw [hsymm]
  have he_deriv : ∀ x : ℝ, HasDerivAt e (deriv m x) x := fun x ↦ by
    have he_fun : (e : ℝ → ℝ) = m :=
      funext (involutiveMeasurableEquiv_apply hm_inv hm_diff.continuous.measurable)
    rw [he_fun]
    exact (hm_diff x).hasDerivAt
  rw [hmap, e.withDensity_ofReal_map_symm_apply_eq_integral_abs_deriv_mul' hA
    he_deriv (ae_of_all _ hp_nonneg) hp_int,
    withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hp'_int.integrableOn
      (ae_of_all _ (transformedDensity_nonneg hp_nonneg m))]
  congr 1
  refine setIntegral_congr_fun hA fun s _ ↦ ?_
  rw [transformedDensity_def, involutiveMeasurableEquiv_apply, mul_comm]

/-- A nonnegative integrable function `p : ℝ → ℝ` with `∫ s, p s = 1` defines a probability
measure `volume.withDensity (ENNReal.ofReal ∘ p)`. -/
theorem isProbabilityMeasure_withDensity_ofReal {p : ℝ → ℝ} (hp_nonneg : ∀ s, 0 ≤ p s)
    (hp_int : Integrable p volume) (hp_one : ∫ s, p s = 1) :
    IsProbabilityMeasure (volume.withDensity (fun s ↦ ENNReal.ofReal (p s))) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nonneg),
      hp_one, ENNReal.ofReal_one]

/-- **Continuous normalized total variation (`paper.tex`, line 294)**: for any two nonnegative
integrable densities `p q : ℝ → ℝ`, `Δ(p, q) = (1 / 2) * ∫ s, |p s - q s|`. -/
theorem tvDistHalf_withDensity_ofReal_eq_half_integral {p q : ℝ → ℝ}
    (hp_nonneg : ∀ s, 0 ≤ p s) (hp_int : Integrable p volume)
    (hq_nonneg : ∀ s, 0 ≤ q s) (hq_int : Integrable q volume) :
    tvDistHalf (volume.withDensity (fun s ↦ ENNReal.ofReal (p s)))
      (volume.withDensity (fun s ↦ ENNReal.ofReal (q s))) =
      (1 / 2 : ℝ) * ∫ s, |p s - q s| := by
  let p' := hp_int.aemeasurable.mk p
  let q' := hq_int.aemeasurable.mk q
  have hp_eq : p =ᵐ[volume] p' := hp_int.aemeasurable.ae_eq_mk
  have hq_eq : q =ᵐ[volume] q' := hq_int.aemeasurable.ae_eq_mk
  have hμ_eq : volume.withDensity (fun s ↦ ENNReal.ofReal (p s)) =
      volume.withDensity (fun s ↦ ENNReal.ofReal (p' s)) :=
    withDensity_congr_ae (hp_eq.mono fun s hs ↦ by dsimp only; rw [hs])
  have hν_eq : volume.withDensity (fun s ↦ ENNReal.ofReal (q s)) =
      volume.withDensity (fun s ↦ ENNReal.ofReal (q' s)) :=
    withDensity_congr_ae (hq_eq.mono fun s hs ↦ by dsimp only; rw [hs])
  have hp'_nn : ∀ᵐ s ∂volume, 0 ≤ p' s := hp_eq.mono fun s hs ↦ hs ▸ hp_nonneg s
  have hq'_nn : ∀ᵐ s ∂volume, 0 ≤ q' s := hq_eq.mono fun s hs ↦ hs ▸ hq_nonneg s
  have hp'_int : Integrable p' volume := hp_int.congr hp_eq
  have hq'_int : Integrable q' volume := hq_int.congr hq_eq
  rw [hμ_eq, hν_eq]
  let μ := volume.withDensity (fun s ↦ ENNReal.ofReal (p' s))
  let ν := volume.withDensity (fun s ↦ ENNReal.ofReal (q' s))
  have _ : IsFiniteMeasure μ := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hp'_int hp'_nn]; exact ENNReal.ofReal_ne_top)
  have _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hq'_int hq'_nn]; exact ENNReal.ofReal_ne_top)
  let s : Set ℝ := {x | p' x ≤ q' x}
  have hs : MeasurableSet s :=
    measurableSet_le hp_int.aemeasurable.measurable_mk hq_int.aemeasurable.measurable_mk
  have hle_on : μ.restrict s ≤ ν.restrict s := by
    rw [Measure.le_iff]
    intro t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
      withDensity_apply _ (ht.inter hs), withDensity_apply _ (ht.inter hs)]
    refine setLIntegral_mono' (ht.inter hs) fun x hx ↦ ENNReal.ofReal_le_ofReal hx.2
  have hge_on : ν.restrict sᶜ ≤ μ.restrict sᶜ := by
    rw [Measure.le_iff]
    intro t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
      withDensity_apply _ (ht.inter hs.compl), withDensity_apply _ (ht.inter hs.compl)]
    refine setLIntegral_mono' (ht.inter hs.compl) fun x hx ↦
      ENNReal.ofReal_le_ofReal (not_le.mp hx.2).le
  have hsplit := MeasureTheory.tvDist_restrict_add_compl (μ := μ) (ν := ν) hs
  rw [MeasureTheory.tvDist_of_le hle_on, MeasureTheory.tvDist_of_ge hge_on] at hsplit
  have hreal_restrict (f : ℝ → ℝ) (hf_int : Integrable f volume) (hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x)
      (A : Set ℝ) (hA : MeasurableSet A) :
      ((volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).restrict A).real Set.univ =
        ∫ x in A, f x := by
    have hnn : 0 ≤ ∫ x in A, f x := setIntegral_nonneg_of_ae hf_nn
    rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (hf_nn.filter_mono ae_restrict_le),
      ENNReal.toReal_ofReal hnn]
  rw [hreal_restrict q' hq'_int hq'_nn s hs, hreal_restrict p' hp'_int hp'_nn s hs,
    hreal_restrict p' hp'_int hp'_nn sᶜ hs.compl, hreal_restrict q' hq'_int hq'_nn sᶜ hs.compl,
    ← integral_sub hq'_int.integrableOn hp'_int.integrableOn,
    ← integral_sub hp'_int.integrableOn hq'_int.integrableOn] at hsplit
  have hcongr1 : ∫ x in s, (q' x - p' x) = ∫ x in s, |p' x - q' x| := by
    refine setIntegral_congr_fun hs fun x hx ↦ ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
  have hcongr2 : ∫ x in sᶜ, (p' x - q' x) = ∫ x in sᶜ, |p' x - q' x| := by
    refine setIntegral_congr_fun hs.compl fun x hx ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp hx).le)]
  rw [hcongr1, hcongr2] at hsplit
  have hadd := integral_add_compl hs (hp'_int.sub hq'_int).abs
  dsimp only [Pi.abs_apply, Pi.sub_apply] at hadd
  rw [tvDistHalf_def, ← hsplit, hadd, one_div, mul_comm, div_eq_mul_inv]
  congr 1
  exact (integral_congr_ae (hp_eq.mp (hq_eq.mono fun x hx2 hx1 ↦ by
    rw [hx1, hx2]))).symm

private lemma rnDeriv_withDensity_ofReal_div {p q : ℝ → ℝ}
    (hp_int : Integrable p volume) (hq_int : Integrable q volume) :
    ((volume.withDensity (fun s ↦ ENNReal.ofReal (p s))).rnDeriv
      (volume.withDensity (fun s ↦ ENNReal.ofReal (q s)))) =ᵐ[
      volume.withDensity (fun s ↦ ENNReal.ofReal (q s))]
      fun s ↦ ENNReal.ofReal (p s) / ENNReal.ofReal (q s) := by
  let μ := volume.withDensity (fun s ↦ ENNReal.ofReal (p s))
  let ν := volume.withDensity (fun s ↦ ENNReal.ofReal (q s))
  have hdiv := Measure.rnDeriv_eq_div (μ := μ) (ν := ν) (ξ := volume)
    (withDensity_absolutelyContinuous _ _) (withDensity_absolutelyContinuous _ _)
  have hl := Measure.rnDeriv_withDensity_left (μ := volume)
    (ENNReal.measurable_ofReal.comp_aemeasurable hp_int.aemeasurable)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hr := Measure.rnDeriv_withDensity_left (μ := volume)
    (ENNReal.measurable_ofReal.comp_aemeasurable hq_int.aemeasurable)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  filter_upwards [hdiv, withDensity_absolutelyContinuous volume _ hl,
    withDensity_absolutelyContinuous volume _ hr,
    withDensity_absolutelyContinuous volume _ (Measure.rnDeriv_self (μ := volume))] with
    s hs1 hs2 hs3 hself
  dsimp only [Function.comp_def, Pi.one_apply] at hs2 hs3 hself
  rw [hs1, hs2, hs3, hself, mul_one, mul_one]

/-- **Continuous Kullback–Leibler divergence integral (`paper.tex`, line 294)**: when `p` and `q`
are nonnegative integrable densities with equal total mass `∫ s, p s = ∫ s, q s` and finite KL
divergence, `(klDiv μ_p μ_q).toReal = ∫ s, p s * Real.log (p s / q s)`. -/
theorem toReal_klDiv_withDensity_ofReal_eq_integral {p q : ℝ → ℝ}
    (hp_nonneg : ∀ s, 0 ≤ p s) (hp_int : Integrable p volume)
    (hq_nonneg : ∀ s, 0 ≤ q s) (hq_int : Integrable q volume)
    (hmass : ∫ s, p s = ∫ s, q s)
    (hfin : klDiv (volume.withDensity (fun s ↦ ENNReal.ofReal (p s)))
      (volume.withDensity (fun s ↦ ENNReal.ofReal (q s))) ≠ ∞) :
    (klDiv (volume.withDensity (fun s ↦ ENNReal.ofReal (p s)))
      (volume.withDensity (fun s ↦ ENNReal.ofReal (q s)))).toReal =
      ∫ s, p s * Real.log (p s / q s) := by
  let μ := volume.withDensity (fun s ↦ ENNReal.ofReal (p s))
  let ν := volume.withDensity (fun s ↦ ENNReal.ofReal (q s))
  have _ : IsFiniteMeasure μ := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nonneg)]
    exact ENNReal.ofReal_ne_top)
  have _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hq_nonneg)]
    exact ENNReal.ofReal_ne_top)
  obtain ⟨h_ac, _⟩ := klDiv_ne_top_iff.mp hfin
  have huniv : μ Set.univ = ν Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nonneg),
      ← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hq_nonneg), hmass]
  have hrn_μ : (fun s ↦ (μ.rnDeriv volume s).toReal) =ᵐ[volume] p := by
    filter_upwards [Measure.rnDeriv_withDensity_left (μ := volume)
      (ENNReal.measurable_ofReal.comp_aemeasurable hp_int.aemeasurable)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top),
      Measure.rnDeriv_self (μ := volume)] with s hs hself
    dsimp only [Function.comp_def, Pi.one_apply] at hs hself
    rw [hs, hself, mul_one, ENNReal.toReal_ofReal (hp_nonneg s)]
  have hae_vol : ∀ᵐ s ∂volume, ENNReal.ofReal (p s) ≠ 0 →
      μ.rnDeriv ν s = ENNReal.ofReal (p s) / ENNReal.ofReal (q s) ∧ μ.rnDeriv ν s < ∞ :=
    (ae_withDensity_iff' (ENNReal.measurable_ofReal.comp_aemeasurable hp_int.aemeasurable)).mp
      (Filter.Eventually.and (h_ac.ae_le (rnDeriv_withDensity_ofReal_div hp_int hq_int))
        (h_ac.ae_le (Measure.rnDeriv_lt_top μ ν)))
  rw [toReal_klDiv_of_measure_eq h_ac huniv, ← MeasureTheory.integral_toReal_rnDeriv_mul
    (withDensity_absolutelyContinuous volume _)]
  refine integral_congr_ae ?_
  filter_upwards [hrn_μ, hae_vol] with s hsp hvol
  change (μ.rnDeriv volume s).toReal = p s at hsp
  rw [hsp]
  rcases eq_or_lt_of_le (hp_nonneg s) with hp0 | hp_pos
  · simp [← hp0]
  · obtain ⟨hs_div, hs_top⟩ := hvol (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hq_ne : ENNReal.ofReal (q s) ≠ 0 := by
      intro hq0
      exact hs_top.ne (by rw [hs_div, hq0, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hp_pos).ne'])
    rw [llr_def]
    dsimp only
    rw [hs_div, ENNReal.toReal_div, ENNReal.toReal_ofReal hp_pos.le,
      ENNReal.toReal_ofReal (hq_nonneg s)]

/-- **Continuous Real-Line Involution KL–TV Inequality — real finite-divergence form
(Appendix, Eq. (38))**: for any probability density `p : ℝ → ℝ` (`p ≥ 0`, `∫ p = 1`) and
differentiable involution `m : ℝ → ℝ` with finite KL divergence,
`B((1 / 2) * ∫ s, |p s - transformedDensity p m s|) ≤
  ∫ s, p s * log (p s / transformedDensity p m s)`. -/
theorem involutionKLBound_half_integral_le_toReal_klDiv_real {p : ℝ → ℝ}
    (hp_nonneg : ∀ s, 0 ≤ p s) (hp_int : Integrable p volume) (hp_one : ∫ s, p s = 1)
    {m : ℝ → ℝ} (hm_inv : Function.Involutive m) (hm_diff : Differentiable ℝ m)
    (hfin : klDiv (volume.withDensity (fun s ↦ ENNReal.ofReal (p s)))
      (volume.withDensity (fun s ↦ ENNReal.ofReal (transformedDensity p m s))) ≠ ∞) :
    involutionKLBound ((1 / 2 : ℝ) * ∫ s, |p s - transformedDensity p m s|) ≤
      ∫ s, p s * Real.log (p s / transformedDensity p m s) := by
  let μ := volume.withDensity (fun s ↦ ENNReal.ofReal (p s))
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_ofReal hp_nonneg hp_int hp_one
  have hmap := withDensity_ofReal_map_involutive hp_nonneg hp_int hm_inv hm_diff
  have hp'_int : Integrable (transformedDensity p m) volume :=
    integrable_transformedDensity hp_int hm_inv hm_diff
  have hmass : ∫ s, p s = ∫ s, transformedDensity p m s := by
    have huniv := congrArg (fun ν : Measure ℝ ↦ (ν Set.univ).toReal) hmap
    rw [Measure.map_apply hm_diff.continuous.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nonneg),
      ← ofReal_integral_eq_lintegral_ofReal hp'_int
        (ae_of_all _ (transformedDensity_nonneg hp_nonneg m)),
      ENNReal.toReal_ofReal (integral_nonneg hp_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg (transformedDensity_nonneg hp_nonneg m))] at huniv
    exact huniv
  have hfin' : klDiv μ (μ.map m) ≠ ∞ := by rwa [hmap]
  rw [← tvDistHalf_withDensity_ofReal_eq_half_integral hp_nonneg hp_int
      (transformedDensity_nonneg hp_nonneg m) hp'_int,
    ← toReal_klDiv_withDensity_ofReal_eq_integral hp_nonneg hp_int
      (transformedDensity_nonneg hp_nonneg m) hp'_int hmass hfin]
  change involutionKLBound (tvDistHalf μ (volume.withDensity
    (fun s ↦ ENNReal.ofReal (transformedDensity p m s)))) ≤
    (klDiv μ (volume.withDensity (fun s ↦ ENNReal.ofReal (transformedDensity p m s)))).toReal
  rw [← hmap]
  exact involutionKLBound_tvDistHalf_le_toReal_klDiv_of_involutive μ hm_inv
    hm_diff.continuous.measurable hfin'

/-- **Continuous Real-Line Involution KL–TV Inequality — unconditional `ℝ≥0∞` form
(Appendix, Eq. (38))**: for any probability density `p : ℝ → ℝ` (`p ≥ 0`, `∫ p = 1`) and
differentiable involution `m : ℝ → ℝ`,
`eInvolutionKLBound ((1 / 2) * ∫ s, |p s - transformedDensity p m s|) ≤ klDiv μ_p μ_{p'}`. -/
theorem eInvolutionKLBound_half_integral_le_klDiv_real {p : ℝ → ℝ}
    (hp_nonneg : ∀ s, 0 ≤ p s) (hp_int : Integrable p volume) (hp_one : ∫ s, p s = 1)
    {m : ℝ → ℝ} (hm_inv : Function.Involutive m) (hm_diff : Differentiable ℝ m) :
    eInvolutionKLBound ((1 / 2 : ℝ) * ∫ s, |p s - transformedDensity p m s|) ≤
      klDiv (volume.withDensity (fun s ↦ ENNReal.ofReal (p s)))
        (volume.withDensity (fun s ↦ ENNReal.ofReal (transformedDensity p m s))) := by
  let μ := volume.withDensity (fun s ↦ ENNReal.ofReal (p s))
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_ofReal hp_nonneg hp_int hp_one
  have hmap := withDensity_ofReal_map_involutive hp_nonneg hp_int hm_inv hm_diff
  have hp'_int : Integrable (transformedDensity p m) volume :=
    integrable_transformedDensity hp_int hm_inv hm_diff
  rw [← tvDistHalf_withDensity_ofReal_eq_half_integral hp_nonneg hp_int
    (transformedDensity_nonneg hp_nonneg m) hp'_int]
  change eInvolutionKLBound (tvDistHalf μ (volume.withDensity
    (fun s ↦ ENNReal.ofReal (transformedDensity p m s)))) ≤
    klDiv μ (volume.withDensity (fun s ↦ ENNReal.ofReal (transformedDensity p m s)))
  rw [← hmap]
  exact eInvolutionKLBound_tvDistHalf_le_klDiv_of_involutive μ hm_inv hm_diff.continuous.measurable

end RealLineDensity

/-! ### Concrete smooth real-line witness -/

section SmoothRealWitness

/-- Smooth asymmetric hyperbolic-secant probability density on `ℝ`:
`p(s) = (1 / π) * (1 / cosh s + sinh s / (2 * cosh² s))`. -/
noncomputable def sechTiltedDensity (s : ℝ) : ℝ :=
  (1 / Real.pi) * (1 / Real.cosh s + Real.sinh s / (2 * Real.cosh s ^ 2))

/-- Definitional unfolding of `sechTiltedDensity`. -/
theorem sechTiltedDensity_def (s : ℝ) :
    sechTiltedDensity s =
      (1 / Real.pi) * (1 / Real.cosh s + Real.sinh s / (2 * Real.cosh s ^ 2)) := by rfl

/-- Reflection involution `m(s) = -s` on `ℝ`. -/
def negInvolution (s : ℝ) : ℝ := -s

/-- Definitional unfolding of `negInvolution`. -/
theorem negInvolution_def (s : ℝ) : negInvolution s = -s := by rfl

private lemma abs_sinh_lt_cosh (s : ℝ) : |Real.sinh s| < Real.cosh s := by
  rw [abs_lt, Real.sinh_eq, Real.cosh_eq]
  have h1 : 0 < Real.exp s := Real.exp_pos s
  have h2 : 0 < Real.exp (-s) := Real.exp_pos (-s)
  constructor <;> linarith

private lemma deriv_negInvolution (s : ℝ) : deriv negInvolution s = -1 := by
  have h : negInvolution = fun x : ℝ ↦ -x := rfl
  rw [h, deriv_neg]

/-- Strict positivity of `sechTiltedDensity` on all of `ℝ`. -/
theorem sechTiltedDensity_pos (s : ℝ) : 0 < sechTiltedDensity s := by
  have hc : 0 < Real.cosh s := Real.cosh_pos s
  have hsinh : -Real.cosh s < Real.sinh s := (abs_lt.mp (abs_sinh_lt_cosh s)).1
  have hnum : 0 < 2 * Real.cosh s + Real.sinh s := by linarith
  have hfrac : 1 / Real.cosh s + Real.sinh s / (2 * Real.cosh s ^ 2) =
      (2 * Real.cosh s + Real.sinh s) / (2 * Real.cosh s ^ 2) := by
    field_simp [hc.ne']
  rw [sechTiltedDensity_def, hfrac]
  exact mul_pos (div_pos zero_lt_one Real.pi_pos) (div_pos hnum (by positivity))

private noncomputable def sechTiltedAntideriv (s : ℝ) : ℝ :=
  (1 / Real.pi) * (2 * Real.arctan (Real.exp s) - 1 / (2 * Real.cosh s))

private lemma hasDerivAt_sechTiltedAntideriv (s : ℝ) :
    HasDerivAt sechTiltedAntideriv (sechTiltedDensity s) s := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.arctan (Real.exp x))
      (2 * ((1 + (Real.exp s) ^ 2)⁻¹ * Real.exp s)) s :=
    ((Real.hasDerivAt_arctan' (Real.exp s)).comp s (Real.hasDerivAt_exp s)).const_mul 2
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 / (2 * Real.cosh x))
      (-(2 * Real.sinh s) / (2 * Real.cosh s) ^ 2) s := by
    have hd := ((Real.hasDerivAt_cosh s).const_mul 2).inv (by positivity : 2 * Real.cosh s ≠ 0)
    have heq : (fun y : ℝ ↦ 2 * Real.cosh y)⁻¹ = fun x : ℝ ↦ 1 / (2 * Real.cosh x) :=
      funext fun x ↦ (one_div _).symm
    rwa [heq] at hd
  have hsub := (h1.sub h2).const_mul (1 / Real.pi)
  have heq : (fun y : ℝ ↦ (1 / Real.pi) *
      ((fun x : ℝ ↦ 2 * Real.arctan (Real.exp x)) - fun x : ℝ ↦ 1 / (2 * Real.cosh x)) y) =
      sechTiltedAntideriv := rfl
  rw [heq] at hsub
  convert hsub using 1
  rw [sechTiltedDensity_def]
  have hsech : 2 * ((1 + (Real.exp s) ^ 2)⁻¹ * Real.exp s) = 1 / Real.cosh s := by
    rw [Real.cosh_eq, Real.exp_neg]
    have he : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    field_simp [he]
    ring
  rw [hsech]
  field_simp [hc]
  ring

private lemma tendsto_cosh_atTop : Tendsto Real.cosh atTop atTop := by
  refine tendsto_atTop_mono (fun s ↦ ?_) (Real.tendsto_exp_atTop.atTop_div_const zero_lt_two)
  rw [Real.cosh_eq]
  have hp : 0 < Real.exp (-s) := Real.exp_pos (-s)
  linarith

private lemma tendsto_sechTiltedAntideriv_atTop :
    Tendsto sechTiltedAntideriv atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ 2 * Real.arctan (Real.exp x)) atTop (𝓝 (2 * (Real.pi / 2))) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      Real.tendsto_exp_atTop |>.const_mul 2
  have h2 : Tendsto (fun x : ℝ ↦ 1 / (2 * Real.cosh x)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_cosh_atTop.const_mul_atTop zero_lt_two)
  have hlim := (h1.sub h2).const_mul (1 / Real.pi)
  have hval : (1 / Real.pi) * (2 * (Real.pi / 2) - 0) = 1 := by
    field_simp [Real.pi_ne_zero]
    ring
  rwa [hval] at hlim

private lemma tendsto_sechTiltedAntideriv_atBot :
    Tendsto sechTiltedAntideriv atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ 2 * Real.arctan (Real.exp x)) atBot (𝓝 (2 * Real.arctan 0)) :=
    ((Real.continuous_arctan.tendsto 0).comp Real.tendsto_exp_atBot).const_mul 2
  have hcosh_bot : Tendsto Real.cosh atBot atTop := by
    have heq : Real.cosh = fun x : ℝ ↦ Real.cosh (-x) := by ext x; rw [Real.cosh_neg]
    rw [heq]
    exact tendsto_cosh_atTop.comp tendsto_neg_atBot_atTop
  have h2 : Tendsto (fun x : ℝ ↦ 1 / (2 * Real.cosh x)) atBot (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (hcosh_bot.const_mul_atTop zero_lt_two)
  have hlim := (h1.sub h2).const_mul (1 / Real.pi)
  have hval : (1 / Real.pi) * (2 * Real.arctan 0 - 0) = 0 := by simp
  rwa [hval] at hlim

private lemma integrableOn_Ioi_sechTiltedDensity :
    IntegrableOn sechTiltedDensity (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_sechTiltedAntideriv 0).continuousAt.continuousWithinAt
    (fun x _ ↦ hasDerivAt_sechTiltedAntideriv x)
    (fun x _ ↦ (sechTiltedDensity_pos x).le)
    tendsto_sechTiltedAntideriv_atTop

private lemma integrableOn_Iio_sechTiltedDensity :
    IntegrableOn sechTiltedDensity (Iio 0) := by
  have hanti : ∀ x : ℝ, HasDerivAt (fun t ↦ -sechTiltedAntideriv (-t))
      (sechTiltedDensity (-x)) x := fun x ↦ by
    have hcomp : (-sechTiltedAntideriv ∘ Neg.neg) = fun t ↦ -sechTiltedAntideriv (-t) := rfl
    simpa [hcomp] using ((hasDerivAt_sechTiltedAntideriv (-x)).comp x (hasDerivAt_neg x)).neg
  have hlim : Tendsto (fun t ↦ -sechTiltedAntideriv (-t)) atTop (𝓝 (-0)) :=
    (tendsto_sechTiltedAntideriv_atBot.comp tendsto_neg_atTop_atBot).neg
  have hint_pos : IntegrableOn (fun x ↦ sechTiltedDensity (-x)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (hanti 0).continuousAt.continuousWithinAt
      (fun x _ ↦ hanti x) (fun x _ ↦ (sechTiltedDensity_pos (-x)).le) hlim
  have himage : Neg.neg '' Ioi (0 : ℝ) = Iio 0 := by
    rw [Set.image_neg_Ioi (a := (0 : ℝ)), neg_zero]
  rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
  simpa using hint_pos

/-- Integrability of `sechTiltedDensity` on `ℝ`. -/
theorem integrable_sechTiltedDensity : Integrable sechTiltedDensity volume := by
  rw [← integrableOn_univ]
  have huniv : (Set.univ : Set ℝ) = Iic 0 ∪ Ioi 0 := Set.Iic_union_Ioi.symm
  rw [huniv, integrableOn_union]
  exact ⟨integrableOn_Iio_sechTiltedDensity.congr_set_ae (Iio_ae_eq_Iic (a := (0 : ℝ))).symm,
    integrableOn_Ioi_sechTiltedDensity⟩

/-- Unit normalization `∫ s, sechTiltedDensity s = 1`. -/
theorem integral_sechTiltedDensity_eq_one : ∫ s, sechTiltedDensity s = 1 := by
  rw [integral_of_hasDerivAt_of_tendsto hasDerivAt_sechTiltedAntideriv integrable_sechTiltedDensity
    tendsto_sechTiltedAntideriv_atBot tendsto_sechTiltedAntideriv_atTop]
  ring

/-- Exact normalized total variation of `sechTiltedDensity` under `s ↦ -s`:
`Δ(p, p') = 1 / π`. -/
theorem tvDistHalf_sechTiltedDensity :
    tvDistHalf (volume.withDensity (fun s ↦ ENNReal.ofReal (sechTiltedDensity s)))
      (volume.withDensity (fun s ↦ ENNReal.ofReal
        (transformedDensity sechTiltedDensity negInvolution s))) = 1 / Real.pi := by
  have hp_nn : ∀ s, 0 ≤ sechTiltedDensity s := fun s ↦ (sechTiltedDensity_pos s).le
  have hm_inv : Function.Involutive negInvolution := fun s ↦ neg_neg s
  have hm_diff : Differentiable ℝ negInvolution := differentiable_neg
  have hderiv : ∀ s, transformedDensity sechTiltedDensity negInvolution s =
      sechTiltedDensity (-s) := fun s ↦ by
    rw [transformedDensity_def, deriv_negInvolution, abs_neg, abs_one, mul_one, negInvolution_def]
  rw [tvDistHalf_withDensity_ofReal_eq_half_integral hp_nn integrable_sechTiltedDensity
    (transformedDensity_nonneg hp_nn negInvolution)
    (integrable_transformedDensity integrable_sechTiltedDensity hm_inv hm_diff)]
  have hdiff_eq :
      ∀ s, |sechTiltedDensity s - transformedDensity sechTiltedDensity negInvolution s| =
        (1 / Real.pi) * (|Real.sinh s| / Real.cosh s ^ 2) := fun s ↦ by
    rw [hderiv s, sechTiltedDensity_def, sechTiltedDensity_def, Real.cosh_neg, Real.sinh_neg]
    have halg : (1 / Real.pi) * (1 / Real.cosh s + Real.sinh s / (2 * Real.cosh s ^ 2)) -
        (1 / Real.pi) * (1 / Real.cosh s + -Real.sinh s / (2 * Real.cosh s ^ 2)) =
        (1 / Real.pi) * (Real.sinh s / Real.cosh s ^ 2) := by ring
    rw [halg, abs_mul, abs_of_pos (div_pos zero_lt_one Real.pi_pos), abs_div,
      abs_of_pos (sq_pos_of_pos (Real.cosh_pos s))]
  have hanti : ∀ s, HasDerivAt (fun x : ℝ ↦ -(1 / Real.pi) * (1 / Real.cosh x))
      ((1 / Real.pi) * (Real.sinh s / Real.cosh s ^ 2)) s := fun s ↦ by
    have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
    have hd := ((Real.hasDerivAt_cosh s).inv hc).const_mul (-(1 / Real.pi))
    have heq : (fun y : ℝ ↦ -(1 / Real.pi) * Real.cosh⁻¹ y) =
        fun x : ℝ ↦ -(1 / Real.pi) * (1 / Real.cosh x) :=
      funext fun x ↦ congrArg (-(1 / Real.pi) * ·) (one_div (Real.cosh x)).symm
    rw [heq] at hd
    convert hd using 1
    field_simp [hc]
  have hlim : Tendsto (fun x : ℝ ↦ -(1 / Real.pi) * (1 / Real.cosh x)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_cosh_atTop).const_mul
      (-(1 / Real.pi))
  have hint_ioi : IntegrableOn (fun s ↦ (1 / Real.pi) * (Real.sinh s / Real.cosh s ^ 2)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (hanti 0).continuousAt.continuousWithinAt
      (fun x _ ↦ hanti x) (fun x hx ↦ mul_nonneg (by positivity)
        (div_nonneg (Real.sinh_nonneg_iff.mpr hx.out.le) (sq_nonneg _))) hlim
  have hval_ioi : ∫ s in Ioi (0 : ℝ), |sechTiltedDensity s -
      transformedDensity sechTiltedDensity negInvolution s| = 1 / Real.pi := by
    have hcongr : ∫ s in Ioi (0 : ℝ), |sechTiltedDensity s -
        transformedDensity sechTiltedDensity negInvolution s| =
        ∫ s in Ioi (0 : ℝ), (1 / Real.pi) * (Real.sinh s / Real.cosh s ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [hdiff_eq s, abs_of_pos (Real.sinh_pos_iff.mpr hs)]
    rw [hcongr, integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hanti x) hint_ioi hlim]
    simp
  have hval_iic : ∫ s in Iic (0 : ℝ), |sechTiltedDensity s -
      transformedDensity sechTiltedDensity negInvolution s| = 1 / Real.pi := by
    rw [← MeasureTheory.setIntegral_congr_set (Iio_ae_eq_Iic (a := (0 : ℝ))),
      ← neg_zero, ← Set.image_neg_Ioi (a := (0 : ℝ)),
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
    have hsym : ∀ x, |(-1 : ℝ)| • |sechTiltedDensity (-x) -
        transformedDensity sechTiltedDensity negInvolution (-x)| =
        |sechTiltedDensity x - transformedDensity sechTiltedDensity negInvolution x| := fun x ↦ by
      rw [hdiff_eq (-x), hdiff_eq x, Real.sinh_neg, abs_neg, Real.cosh_neg]
      simp
    simp_rw [hsym]
    exact hval_ioi
  have hint_abs : Integrable (fun s ↦ |sechTiltedDensity s -
      transformedDensity sechTiltedDensity negInvolution s|) volume :=
    (integrable_sechTiltedDensity.sub
      (integrable_transformedDensity integrable_sechTiltedDensity hm_inv hm_diff)).abs
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := 0),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_abs.integrableOn hint_abs.integrableOn,
    hval_iic, hval_ioi]
  ring

/-- Non-degenerate smooth real-line witness: `sechTiltedDensity` under reflection `s ↦ -s`
has `0 < B(1 / π) ≤ ∫ s, p(s) log(p(s) / p'(s))`. -/
theorem sechTiltedDensity_witness_bound :
    0 < involutionKLBound (1 / Real.pi) ∧
      involutionKLBound (1 / Real.pi) ≤
        ∫ s, sechTiltedDensity s *
          Real.log (sechTiltedDensity s /
            transformedDensity sechTiltedDensity negInvolution s) := by
  have hp_nn : ∀ s, 0 ≤ sechTiltedDensity s := fun s ↦ (sechTiltedDensity_pos s).le
  have hm_inv : Function.Involutive negInvolution := fun s ↦ neg_neg s
  have hm_diff : Differentiable ℝ negInvolution := differentiable_neg
  have hpi_gt : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have h1pi : (1 / Real.pi) ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [div_pos zero_lt_one Real.pi_pos], (div_lt_one Real.pi_pos).mpr (by linarith)⟩
  refine ⟨involutionKLBound_pos_of_mem_Ioo_ne_zero h1pi (by positivity), ?_⟩
  let μ := volume.withDensity (fun s ↦ ENNReal.ofReal (sechTiltedDensity s))
  let ν := volume.withDensity (fun s ↦ ENNReal.ofReal
    (transformedDensity sechTiltedDensity negInvolution s))
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_ofReal hp_nn integrable_sechTiltedDensity
      integral_sechTiltedDensity_eq_one
  have hmap : μ.map negInvolution = ν :=
    withDensity_ofReal_map_involutive hp_nn integrable_sechTiltedDensity hm_inv hm_diff
  have _ : IsProbabilityMeasure ν := by
    rw [← hmap]
    exact (Measure.isProbabilityMeasure_map_iff hm_diff.continuous.measurable.aemeasurable).mpr ‹_›
  have hp'_pos : ∀ s, 0 < transformedDensity sechTiltedDensity negInvolution s := fun s ↦ by
    rw [transformedDensity_def, deriv_negInvolution, abs_neg, abs_one, mul_one]
    exact sechTiltedDensity_pos _
  have hratio : ∀ s, sechTiltedDensity s / transformedDensity sechTiltedDensity negInvolution s ∈
      Icc (1 / 3 : ℝ) 3 := fun s ↦ by
    rw [transformedDensity_def, deriv_negInvolution, abs_neg, abs_one, mul_one, negInvolution_def,
      sechTiltedDensity_def, sechTiltedDensity_def, Real.cosh_neg, Real.sinh_neg]
    have hc : 0 < Real.cosh s := Real.cosh_pos s
    have hsinh := abs_lt.mp (abs_sinh_lt_cosh s)
    have hden_pos : 0 < 2 * Real.cosh s - Real.sinh s := by linarith [hsinh.2]
    have hsimp : (1 / Real.pi) * (1 / Real.cosh s + Real.sinh s / (2 * Real.cosh s ^ 2)) /
        ((1 / Real.pi) * (1 / Real.cosh s + -Real.sinh s / (2 * Real.cosh s ^ 2))) =
        (2 * Real.cosh s + Real.sinh s) / (2 * Real.cosh s - Real.sinh s) := by
      field_simp [Real.pi_ne_zero, hc.ne', hden_pos.ne']
      ring
    rw [hsimp]
    exact ⟨(le_div_iff₀ hden_pos).mpr (by linarith [hsinh.1, hsinh.2]),
      (div_le_iff₀ hden_pos).mpr (by linarith [hsinh.1, hsinh.2])⟩
  have h_ac : μ ≪ ν := by
    refine (withDensity_absolutelyContinuous volume _).trans ?_
    refine Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ ?_
    have haemeas : AEMeasurable
        (fun a ↦ ENNReal.ofReal (transformedDensity sechTiltedDensity negInvolution a))
        (volume.restrict A) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (integrable_transformedDensity
          integrable_sechTiltedDensity hm_inv hm_diff).aemeasurable).restrict
    rw [withDensity_apply _ hA, lintegral_eq_zero_iff' haemeas,
      Filter.EventuallyEq, ae_restrict_iff' hA] at hνA
    rw [ae_iff] at hνA
    have hset : {a | ¬ (a ∈ A → ENNReal.ofReal
        (transformedDensity sechTiltedDensity negInvolution a) = (0 : ℝ → ℝ≥0∞) a)} = A := by
      ext s; simp [ENNReal.ofReal_eq_zero, hp'_pos s]
    rwa [hset] at hνA
  have hfin : klDiv μ ν ≠ ∞ := by
    refine klDiv_ne_top h_ac ?_
    refine (integrable_const (Real.log 3)).mono' (measurable_llr μ ν).aestronglyMeasurable ?_
    filter_upwards [h_ac.ae_le (rnDeriv_withDensity_ofReal_div integrable_sechTiltedDensity
      (integrable_transformedDensity integrable_sechTiltedDensity hm_inv hm_diff))] with s hs
    rw [Real.norm_eq_abs, llr_def]
    dsimp only
    rw [hs, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (hp_nn s), ENNReal.toReal_ofReal (hp'_pos s).le]
    have hb := hratio s
    rw [abs_le]
    refine ⟨?_, Real.log_le_log (div_pos (sechTiltedDensity_pos s) (hp'_pos s)) hb.2⟩
    have hlog3 : -Real.log 3 = Real.log (1 / 3 : ℝ) := by
      rw [one_div, Real.log_inv]
    rw [hlog3]
    exact Real.log_le_log (by norm_num) hb.1
  have hbound := involutionKLBound_half_integral_le_toReal_klDiv_real hp_nn
    integrable_sechTiltedDensity integral_sechTiltedDensity_eq_one hm_inv hm_diff hfin
  have htv := tvDistHalf_sechTiltedDensity
  rw [tvDistHalf_withDensity_ofReal_eq_half_integral hp_nn integrable_sechTiltedDensity
    (transformedDensity_nonneg hp_nn negInvolution)
    (integrable_transformedDensity integrable_sechTiltedDensity hm_inv hm_diff)] at htv
  rwa [htv] at hbound

end SmoothRealWitness

end Papers.arxiv_2204_00875
