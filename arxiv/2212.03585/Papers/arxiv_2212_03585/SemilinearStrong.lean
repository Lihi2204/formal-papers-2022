module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Dos Santos, C. A. Raposo, L. G. R.
   Miranda, B. Feng, "Exponential stability for a nonlinear porous-elastic system with delay",
   arXiv:2212.03585, https://arxiv.org/abs/2212.03585, DOI: https://doi.org/10.46298/cm.10439.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.SemilinearGlobal

import PaperLib.Analysis.ODE.HilbertAsymptotics
import PaperLib.Analysis.Semigroups.Duhamel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Strong Solutions of Globally Lipschitz Semilinear Evolution Equations (Pazy Theorem 6.1.5)

This module proves Pazy's Theorem 6.1.5 on a real Hilbert space `H`: if `S` is a strongly
continuous contraction semigroup on `H`, `G : H → H` is globally Lipschitz, and `x₀ ∈ S.domain`,
then the mild solution `t ↦ semilinearMildFlow S G _ t x₀` is continuously differentiable on
`[0, ∞)`, takes values in `S.domain`, and satisfies `u'(t) = S.generator (u(t)) + G(u(t))` for
all `t ≥ 0`. This supports the strong-solution conclusion Theorem 3.1(iii) (`\label{T:3:1}`)
in `GlobalExistence.lean`.

## Main declarations

* `strongSolution_semilinearMildFlow_of_lipschitz`: Pazy Theorem 6.1.5 for globally Lipschitz
  perturbations of a contraction semigroup on a real Hilbert space.

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`:
  - Section 3: Theorem 3.1(iii) `\label{T:3:1}` (citing Pazy, Theorem 6.1.5).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

namespace Papers.arxiv_2212_03585

private lemma norm_realOperator_sub_self_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (S : ContractionSemigroup H) {x₀ : H}
    (hx₀ : x₀ ∈ S.toStronglyContinuousSemigroup.domain) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t x₀ - x₀‖ ≤
      ‖S.toStronglyContinuousSemigroup.generator
        ⟨x₀, by rw [S.toStronglyContinuousSemigroup.generator_domain]; exact hx₀⟩‖ * t := by
  let Ax₀ := S.toStronglyContinuousSemigroup.generator
    ⟨x₀, by rw [S.toStronglyContinuousSemigroup.generator_domain]; exact hx₀⟩
  have hcont : ContinuousOn (fun s => S.realOperator s x₀) (Icc 0 t) :=
    (S.toStronglyContinuousSemigroup.continuous_realOperator_apply x₀).continuousOn
  have hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivWithinAt (fun r => S.realOperator r x₀) (S.realOperator s Ax₀) (Ioi s) s := by
    intro s hs
    exact (S.toStronglyContinuousSemigroup.realOperator_hasDerivWithinAt_map_generator ⟨x₀, hx₀⟩
      hs.1.le).mono Ioi_subset_Ici_self
  have hint : IntervalIntegrable (fun s => S.realOperator s Ax₀) volume 0 t :=
    (S.toStronglyContinuousSemigroup.continuous_realOperator_apply Ax₀).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont hderiv hint
  rw [S.toStronglyContinuousSemigroup.realOperator_zero_apply] at hftc
  rw [← hftc]
  have hbd : ∀ s ∈ uIoc 0 t, ‖S.realOperator s Ax₀‖ ≤ ‖Ax₀‖ := by
    intro s _
    calc ‖S.realOperator s Ax₀‖ ≤ ‖S.realOperator s‖ * ‖Ax₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖Ax₀‖ := mul_le_mul_of_nonneg_right (S.contracting_real s) (norm_nonneg _)
      _ = ‖Ax₀‖ := one_mul _
  simpa [Real.norm_eq_abs, abs_of_nonneg ht] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbd

private lemma lipschitzOnWith_semilinearMildFlow {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (S : ContractionSemigroup H) {G : H → H} {L : ℝ}
    (hL : 0 ≤ L) (hG : ∀ x y : H, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hGex : ∃ L' ≥ 0, ∀ x y : H, ‖G x - G y‖ ≤ L' * ‖x - y‖) {x₀ : H}
    (hx₀ : x₀ ∈ S.toStronglyContinuousSemigroup.domain) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K
        (fun t => semilinearMildFlow S.toStronglyContinuousSemigroup G hGex t x₀) (Icc 0 T) := by
  let u : ℝ → H := fun t => semilinearMildFlow S.toStronglyContinuousSemigroup G hGex t x₀
  have hGcont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), div_pos hε (by positivity), fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    calc ‖G y - G x‖ ≤ L * ‖y - x‖ := hG y x
      _ ≤ (L + 1) * ‖y - x‖ := by gcongr; linarith
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    (continuousOn_semilinearMildFlow_time S.toStronglyContinuousSemigroup G hGex x₀).mono
      Icc_subset_Ici_self
  obtain ⟨r₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩
    (hGcont.norm.comp_continuousOn hu_cont)
  set B_G : ℝ := ‖G (u r₀)‖
  have hB_G : ∀ r ∈ Icc 0 T, ‖G (u r)‖ ≤ B_G := fun r hr => hmax hr
  let Ax₀ := S.toStronglyContinuousSemigroup.generator
    ⟨x₀, by rw [S.toStronglyContinuousSemigroup.generator_domain]; exact hx₀⟩
  have h0_bd : ∀ h ∈ Icc 0 T, ‖u h - x₀‖ ≤ (‖Ax₀‖ + B_G) * h := by
    intro h hh
    have hm := isSemilinearMildSolutionOn_semilinearMildFlow
      S.toStronglyContinuousSemigroup G hGex x₀ hT
    have heq := hm.eq_integral hh
    change u h = _ at heq
    have hsplit : u h - x₀ = (S.realOperator h x₀ - x₀) +
        ∫ r in (0 : ℝ)..h, S.realOperator (h - r) (G (u r)) := by
      rw [heq]; abel
    have h1 := norm_realOperator_sub_self_le S hx₀ hh.1
    have h2 : ‖∫ r in (0 : ℝ)..h, S.realOperator (h - r) (G (u r))‖ ≤ B_G * h := by
      have hpt : ∀ r ∈ uIoc 0 h, ‖S.realOperator (h - r) (G (u r))‖ ≤ B_G := by
        intro r hr
        rw [uIoc_of_le hh.1] at hr
        have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans hh.2⟩
        calc ‖S.realOperator (h - r) (G (u r))‖
            ≤ ‖S.realOperator (h - r)‖ * ‖G (u r)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖G (u r)‖ := mul_le_mul_of_nonneg_right (S.contracting_real _) (norm_nonneg _)
          _ = ‖G (u r)‖ := one_mul _
          _ ≤ B_G := hB_G r hrT
      simpa [abs_of_nonneg hh.1] using intervalIntegral.norm_integral_le_of_norm_le_const hpt
    calc ‖u h - x₀‖
        ≤ ‖S.realOperator h x₀ - x₀‖ +
          ‖∫ r in (0 : ℝ)..h, S.realOperator (h - r) (G (u r))‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖Ax₀‖ * h + B_G * h := add_le_add h1 h2
      _ = (‖Ax₀‖ + B_G) * h := by ring
  set K_val : ℝ := Real.exp (L * T) * (‖Ax₀‖ + B_G)
  have hB_G_nn : 0 ≤ B_G := norm_nonneg _
  have hK_val : 0 ≤ K_val := by positivity
  refine ⟨⟨K_val, hK_val⟩, LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  have hordered : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b →
      ‖u b - u a‖ ≤ K_val * (b - a) := by
    intro a ha b hb hab
    have hdiff : 0 ≤ b - a := sub_nonneg.mpr hab
    have hdiffT : b - a ∈ Icc 0 T := ⟨hdiff, by linarith [ha.1, hb.2]⟩
    have hadd : u b = semilinearMildFlow S.toStronglyContinuousSemigroup G hGex a (u (b - a)) := by
      have heq : b = a + (b - a) := by ring
      dsimp only [u]
      conv_lhs => rw [heq]
      exact semilinearMildFlow_add S.toStronglyContinuousSemigroup G hGex ha.1 hdiff x₀
    have hflow := norm_semilinearMildFlow_sub_le S.hasGrowthBound hL hG hGex ha.1 (u (b - a)) x₀
    simp only [max_self, zero_mul, Real.exp_zero, one_mul, zero_add] at hflow
    have hba : ‖u b - u a‖ ≤ Real.exp (L * a) * ‖u (b - a) - x₀‖ := by
      simpa [u, hadd] using hflow
    have hexp : Real.exp (L * a) ≤ Real.exp (L * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha.2 hL)
    calc ‖u b - u a‖
        ≤ Real.exp (L * a) * ‖u (b - a) - x₀‖ := hba
      _ ≤ Real.exp (L * T) * ((‖Ax₀‖ + B_G) * (b - a)) :=
          mul_le_mul hexp (h0_bd (b - a) hdiffT) (norm_nonneg _) (Real.exp_pos _).le
      _ = K_val * (b - a) := by dsimp only [K_val]; ring
  rw [dist_eq_norm, Real.dist_eq]
  rcases le_total s t with hst | hts
  · calc ‖u s - u t‖ = ‖u t - u s‖ := norm_sub_rev _ _
      _ ≤ K_val * (t - s) := hordered s hs t ht hst
      _ = K_val * |s - t| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  · calc ‖u s - u t‖ ≤ K_val * (s - t) := hordered t ht s hs hts
      _ = K_val * |s - t| := by rw [abs_of_nonneg (sub_nonneg.mpr hts)]

private lemma continuous_realOperator_pair {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (S : ContractionSemigroup H) :
    Continuous (fun p : ℝ × H => S.realOperator p.1 p.2) :=
  continuousOn_univ.mp
    (S.toStronglyContinuousSemigroup.continuousOn_realOperator_apply
      continuous_fst.continuousOn continuous_snd.continuousOn)

private lemma continuousOn_convolution_intervalIntegrable {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (S : ContractionSemigroup H) {v : ℝ → H} {T : ℝ}
    (hT : 0 ≤ T) (hv : IntervalIntegrable v volume 0 T) :
    ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, S.realOperator (s - r) (v r)) (Icc 0 T) := by
  have hv_ioc : IntegrableOn v (Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hv
  have hc_op := continuous_realOperator_pair S
  have heq_set : ∀ s ∈ Icc 0 T,
      (∫ r in (0 : ℝ)..s, S.realOperator (s - r) (v r)) =
        ∫ r in Ioc 0 T, (if r ≤ s then S.realOperator (s - r) (v r) else 0) := by
    intro s hs
    rw [intervalIntegral.integral_of_le hs.1]
    have hsub : Ioc 0 s ⊆ Ioc 0 T := Ioc_subset_Ioc_right hs.2
    have hind : (∫ r in Ioc 0 s, S.realOperator (s - r) (v r)) =
        ∫ r in Ioc 0 T, (Ioc 0 s).indicator (fun r => S.realOperator (s - r) (v r)) r := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub]
    rw [hind]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    by_cases hrs : r ≤ s
    · rw [Set.indicator_of_mem (⟨hr.1, hrs⟩ : r ∈ Ioc 0 s)]; simp only [hrs, ↓reduceIte]
    · rw [Set.indicator_of_notMem (fun (hm : r ∈ Ioc 0 s) => hrs hm.2)]
      simp only [hrs, ↓reduceIte]
  intro s₀ hs₀
  have htend : ContinuousWithinAt
      (fun s => ∫ r in Ioc 0 T, (if r ≤ s then S.realOperator (s - r) (v r) else 0))
      (Icc 0 T) s₀ := by
    change Tendsto
      (fun s => ∫ r in Ioc 0 T, (if r ≤ s then S.realOperator (s - r) (v r) else 0))
      (𝓝[Icc 0 T] s₀)
      (𝓝 (∫ r in Ioc 0 T, (if r ≤ s₀ then S.realOperator (s₀ - r) (v r) else 0)))
    refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖v r‖) ?_ ?_ hv_ioc.norm ?_
    · refine Eventually.of_forall fun s => ?_
      have hind_eq : (fun r => if r ≤ s then S.realOperator (s - r) (v r) else 0) =
          Set.indicator (Iic s) (fun r => S.realOperator (s - r) (v r)) := by
        ext r; by_cases hrs : r ≤ s <;> simp [hrs]
      rw [hind_eq]
      have hmeas : AEStronglyMeasurable (fun r => S.realOperator (s - r) (v r))
          (volume.restrict (Ioc 0 T)) :=
        hc_op.comp_aestronglyMeasurable
          ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
            hv_ioc.aestronglyMeasurable)
      exact hmeas.indicator measurableSet_Iic
    · refine Eventually.of_forall fun s => Eventually.of_forall fun r => ?_
      by_cases hrs : r ≤ s
      · simp only [hrs, ↓reduceIte]
        calc ‖S.realOperator (s - r) (v r)‖ ≤ ‖S.realOperator (s - r)‖ * ‖v r‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖v r‖ := mul_le_mul_of_nonneg_right (S.contracting_real _) (norm_nonneg _)
          _ = ‖v r‖ := one_mul _
      · simp [hrs]
    · have hae_ne : ∀ᵐ r ∂volume, r ≠ s₀ := by
        rw [ae_iff]
        have hset : {r : ℝ | ¬ r ≠ s₀} = {s₀} := by ext r; simp
        rw [hset, measure_singleton]
      filter_upwards [ae_restrict_of_ae hae_ne] with r hr
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · have hev : ∀ᶠ s in 𝓝[Icc 0 T] s₀,
            (if r ≤ s then S.realOperator (s - r) (v r) else 0) =
              S.realOperator (s - r) (v r) := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)] with s hs
          simp [hs.le]
        have hc : Tendsto (fun s => S.realOperator (s - r) (v r)) (𝓝[Icc 0 T] s₀)
            (𝓝 (S.realOperator (s₀ - r) (v r))) := by
          have hcont : ContinuousAt (fun s => S.realOperator (s - r) (v r)) s₀ :=
            ((S.toStronglyContinuousSemigroup.continuous_realOperator_apply (v r)).comp
              (continuous_id.sub continuous_const)).continuousAt
          exact hcont.tendsto.mono_left nhdsWithin_le_nhds
        simpa [hlt.le] using hc.congr' (hev.mono fun _ h => h.symm)
      · have hev : ∀ᶠ s in 𝓝[Icc 0 T] s₀,
            (if r ≤ s then S.realOperator (s - r) (v r) else 0) = (0 : H) := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hgt)] with s hs
          simp [not_le.mpr hs]
        have hlim : (if r ≤ s₀ then S.realOperator (s₀ - r) (v r) else 0) = (0 : H) := by
          simp [not_le.mpr hgt]
        rw [hlim]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  exact htend.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun s hs => heq_set s hs)
    (heq_set s₀ hs₀)

private lemma integrable_kernel_prod {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (S : ContractionSemigroup H) {v : ℝ → H} {t : ℝ}
    (hv : IntegrableOn v (Ioc 0 t) volume)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) :
    Integrable
      (Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => S.realOperator (φ p) (v p.2)))
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
  let ν := volume.restrict (Ioc 0 t)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hmeas : AEStronglyMeasurable
      (Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => S.realOperator (φ p) (v p.2)))
      (ν.prod ν) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => S.realOperator (φ p) (v p.2)) (ν.prod ν) :=
      (continuous_realOperator_pair S).comp_aestronglyMeasurable
        ((hφ.aestronglyMeasurable (μ := ν.prod ν)).prodMk
          (hv.aestronglyMeasurable.comp_snd (μ := ν)))
    exact hm.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  refine (hv.norm.comp_snd ν).mono' hmeas ?_
  filter_upwards with p
  by_cases hp : p.2 ≤ p.1
  · rw [Set.indicator_of_mem (hp : p ∈ {p : ℝ × ℝ | p.2 ≤ p.1})]
    calc ‖S.realOperator (φ p) (v p.2)‖ ≤ ‖S.realOperator (φ p)‖ * ‖v p.2‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖v p.2‖ := mul_le_mul_of_nonneg_right (S.contracting_real _) (norm_nonneg _)
      _ = ‖v p.2‖ := one_mul _
  · rw [Set.indicator_of_notMem (hp : p ∉ {p : ℝ × ℝ | p.2 ≤ p.1}), norm_zero]
    exact norm_nonneg _

private lemma fubini_duhamel_primitive {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (S : ContractionSemigroup H) {v : ℝ → H} {t : ℝ} (ht : 0 ≤ t)
    (hv : IntervalIntegrable v volume 0 t) :
    (∫ s in (0 : ℝ)..t, (∫ r in (0 : ℝ)..s, S.realOperator (s - r) (v r))) =
      ∫ r in (0 : ℝ)..t, S.realOperator (t - r) (∫ q in (0 : ℝ)..r, v q) := by
  have hv_ioc : IntegrableOn v (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hv
  let ν := volume.restrict (Ioc 0 t)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let K₁ : ℝ × ℝ → H :=
    Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => S.realOperator (p.1 - p.2) (v p.2))
  let K₂ : ℝ × ℝ → H :=
    Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => S.realOperator (t - p.1) (v p.2))
  have hK₁_int : Integrable K₁ (ν.prod ν) :=
    integrable_kernel_prod S hv_ioc (fun p => p.1 - p.2) (continuous_fst.sub continuous_snd)
  have hK₂_int : Integrable K₂ (ν.prod ν) :=
    integrable_kernel_prod S hv_ioc (fun p => t - p.1) (continuous_const.sub continuous_fst)
  have h_inner_K₁ : ∀ s ∈ Ioc 0 t,
      (∫ q in Ioc 0 t, K₁ (s, q)) = ∫ q in (0 : ℝ)..s, S.realOperator (s - q) (v q) := by
    intro s hs
    have hind : (fun q => K₁ (s, q)) =
        Set.indicator (Iic s) (fun q => S.realOperator (s - q) (v q)) := by
      ext q; by_cases hqs : q ≤ s <;> simp [K₁, hqs]
    have h_inter : Iic s ∩ Ioc 0 t = Ioc 0 s := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2.1, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Iic, inter_comm, h_inter,
      intervalIntegral.integral_of_le hs.1.le]
  have h_inner_K₂ : ∀ r ∈ Ioc 0 t,
      (∫ q in Ioc 0 t, K₂ (r, q)) = S.realOperator (t - r) (∫ q in (0 : ℝ)..r, v q) := by
    intro r hr
    have hind : (fun q => K₂ (r, q)) =
        Set.indicator (Iic r) (fun q => S.realOperator (t - r) (v q)) := by
      ext q; by_cases hqr : q ≤ r <;> simp [K₂, hqr]
    have h_inter : Iic r ∩ Ioc 0 t = Ioc 0 r := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2.1, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hr.2⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Iic, inter_comm, h_inter]
    have hvi : Integrable v (volume.restrict (Ioc 0 r)) :=
      hv_ioc.mono_set (Ioc_subset_Ioc_right hr.2)
    rw [ContinuousLinearMap.integral_comp_comm _ hvi, intervalIntegral.integral_of_le hr.1.le]
  have h_diag : (∫ z, K₁ z ∂ν.prod ν) = ∫ z, K₂ z ∂ν.prod ν := by
    rw [integral_prod_symm K₁ hK₁_int, integral_prod_symm K₂ hK₂_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
    have hK₁q : (fun s => K₁ (s, q)) =
        Set.indicator (Ici q) (fun s => S.realOperator (s - q) (v q)) := by
      ext s; by_cases hqs : q ≤ s <;> simp [K₁, hqs]
    have hK₂q : (fun r => K₂ (r, q)) =
        Set.indicator (Ici q) (fun r => S.realOperator (t - r) (v q)) := by
      ext r; by_cases hqr : q ≤ r <;> simp [K₂, hqr]
    have h_inter : Ici q ∩ Ioc 0 t = Icc q t := by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ => ⟨h1, hq.1.trans_le h1, h2⟩⟩
    rw [hK₁q, hK₂q, setIntegral_indicator measurableSet_Ici,
      setIntegral_indicator measurableSet_Ici, inter_comm (Ioc 0 t) (Ici q), h_inter,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le hq.2, ← intervalIntegral.integral_of_le hq.2]
    have hl := intervalIntegral.integral_comp_sub_right
      (fun σ => S.realOperator σ (v q)) q (a := q) (b := t)
    have hr := intervalIntegral.integral_comp_sub_left
      (fun σ => S.realOperator σ (v q)) t (a := q) (b := t)
    simp only [sub_self] at hl hr
    rw [hl, hr]
  calc (∫ s in (0 : ℝ)..t, (∫ r in (0 : ℝ)..s, S.realOperator (s - r) (v r)))
      = ∫ s in Ioc 0 t, (∫ r in (0 : ℝ)..s, S.realOperator (s - r) (v r)) :=
        intervalIntegral.integral_of_le ht
    _ = ∫ s in Ioc 0 t, ∫ q in Ioc 0 t, K₁ (s, q) :=
        (setIntegral_congr_fun measurableSet_Ioc h_inner_K₁).symm
    _ = ∫ z, K₁ z ∂ν.prod ν := (integral_prod K₁ hK₁_int).symm
    _ = ∫ z, K₂ z ∂ν.prod ν := h_diag
    _ = ∫ r in Ioc 0 t, ∫ q in Ioc 0 t, K₂ (r, q) := integral_prod K₂ hK₂_int
    _ = ∫ r in Ioc 0 t, S.realOperator (t - r) (∫ q in (0 : ℝ)..r, v q) :=
        setIntegral_congr_fun measurableSet_Ioc h_inner_K₂
    _ = ∫ r in (0 : ℝ)..t, S.realOperator (t - r) (∫ q in (0 : ℝ)..r, v q) :=
        (intervalIntegral.integral_of_le ht).symm

/-- **Pazy Theorem 6.1.5**: for a strongly continuous contraction semigroup `S` on a real Hilbert
space `H`, a globally Lipschitz nonlinearity `G : H → H`, and initial data `x₀ ∈ S.domain`, the
unique global mild solution `u(t) = semilinearMildFlow S G _ t x₀` is a strong (classical)
solution on `[0, ∞)` with continuous derivative `u'` and `u'(t) = S.generator (u(t)) + G(u(t))`
for all `t ≥ 0`. -/
theorem strongSolution_semilinearMildFlow_of_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (S : ContractionSemigroup H) {G : H → H} {L : ℝ}
    (hL : 0 ≤ L) (hG : ∀ x y : H, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hGex : ∃ L' ≥ 0, ∀ x y : H, ‖G x - G y‖ ≤ L' * ‖x - y‖) {x₀ : H}
    (hx₀ : x₀ ∈ S.toStronglyContinuousSemigroup.domain) :
    let u : ℝ → H := fun t => semilinearMildFlow S.toStronglyContinuousSemigroup G hGex t x₀
    ContinuousOn u (Ici 0) ∧
    u 0 = x₀ ∧
    ∃ u' : ℝ → H,
      ContinuousOn u' (Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t →
        ∃ ht : u t ∈ S.toStronglyContinuousSemigroup.domain,
          HasDerivWithinAt u (u' t) (Ici 0) t ∧
          u' t =
            S.toStronglyContinuousSemigroup.generator
              ⟨u t, by rw [S.toStronglyContinuousSemigroup.generator_domain]; exact ht⟩ +
            G (u t) := by
  intro u
  have hu_cont : ContinuousOn u (Ici 0) :=
    continuousOn_semilinearMildFlow_time S.toStronglyContinuousSemigroup G hGex x₀
  have hu0 : u 0 = x₀ := semilinearMildFlow_zero S.toStronglyContinuousSemigroup G hGex x₀
  have hGcont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), div_pos hε (by positivity), fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    calc ‖G y - G x‖ ≤ L * ‖y - x‖ := hG y x
      _ ≤ (L + 1) * ‖y - x‖ := by gcongr; linarith
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hg_cont : ContinuousOn (G ∘ u) (Ici 0) := hGcont.comp_continuousOn hu_cont
  let Ax₀ := S.toStronglyContinuousSemigroup.generator
    ⟨x₀, by rw [S.toStronglyContinuousSemigroup.generator_domain]; exact hx₀⟩
  have hlocal_deriv : ∀ T : ℝ, 0 ≤ T →
      ∃ w : ℝ → H, ContinuousOn w (Icc 0 (T + 1)) ∧
        ∀ s ∈ Ico 0 (T + 1), HasDerivWithinAt u (w s) (Ici 0) s := by
    intro T hT
    have hT1 : 0 ≤ T + 1 := by linarith
    obtain ⟨K, hKu⟩ := lipschitzOnWith_semilinearMildFlow S hL hG hGex hx₀ hT1
    have hKg : LipschitzOnWith (Real.toNNReal L * K) (G ∘ u) (Icc 0 (T + 1)) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      have h1 : dist (G (u s)) (G (u t)) ≤ L * dist (u s) (u t) := by
        simpa [dist_eq_norm] using hG (u s) (u t)
      have h2 := hKu.dist_le_mul s hs t ht
      calc dist ((G ∘ u) s) ((G ∘ u) t)
          ≤ L * dist (u s) (u t) := h1
        _ ≤ L * (K * dist s t) := mul_le_mul_of_nonneg_left h2 hL
        _ = (↑(Real.toNNReal L * K) : ℝ) * dist s t := by
            rw [NNReal.coe_mul, Real.coe_toNNReal L hL, mul_assoc]
    obtain ⟨v, hv_int, hg_rep, _⟩ :=
      ODE.exists_intervalIntegrable_ae_hasDerivAt_of_lipschitzOnWith hT1 hKg
    let w : ℝ → H := fun s =>
      S.realOperator s (Ax₀ + G x₀) + ∫ r in (0 : ℝ)..s, S.realOperator (s - r) (v r)
    have hw_cont : ContinuousOn w (Icc 0 (T + 1)) :=
      (S.toStronglyContinuousSemigroup.continuous_realOperator_apply
        (Ax₀ + G x₀)).continuousOn.add
        (continuousOn_convolution_intervalIntegrable S hT1 hv_int)
    have hu_rep : ∀ s ∈ Icc 0 (T + 1), u s = x₀ + ∫ r in (0 : ℝ)..s, w r := by
      intro s hs
      have hm := isSemilinearMildSolutionOn_semilinearMildFlow
        S.toStronglyContinuousSemigroup G hGex x₀ hT1
      have hs_eq := hm.eq_integral hs
      change u s = _ at hs_eq
      have hvi_s : IntervalIntegrable v volume 0 s :=
        hv_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT1]; exact hs))
      have hi_orb : IntervalIntegrable (fun r => S.realOperator r (Ax₀ + G x₀)) volume 0 s :=
        (S.toStronglyContinuousSemigroup.continuous_realOperator_apply
          (Ax₀ + G x₀)).intervalIntegrable 0 s
      have hi_conv : IntervalIntegrable
          (fun r => ∫ q in (0 : ℝ)..r, S.realOperator (r - q) (v q)) volume 0 s :=
        ((continuousOn_convolution_intervalIntegrable S hT1 hv_int).mono
          (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
      have hsplit : (∫ r in (0 : ℝ)..s, w r) =
          (∫ r in (0 : ℝ)..s, S.realOperator r (Ax₀ + G x₀)) +
            ∫ r in (0 : ℝ)..s, (∫ q in (0 : ℝ)..r, S.realOperator (r - q) (v q)) :=
        intervalIntegral.integral_add hi_orb hi_conv
      have horb_add : (∫ r in (0 : ℝ)..s, S.realOperator r (Ax₀ + G x₀)) =
          (∫ r in (0 : ℝ)..s, S.realOperator r Ax₀) +
            ∫ r in (0 : ℝ)..s, S.realOperator r (G x₀) := by
        have h1 : IntervalIntegrable (fun r => S.realOperator r Ax₀) volume 0 s :=
          (S.toStronglyContinuousSemigroup.continuous_realOperator_apply Ax₀).intervalIntegrable 0 s
        have h2 : IntervalIntegrable (fun r => S.realOperator r (G x₀)) volume 0 s :=
          (S.toStronglyContinuousSemigroup.continuous_realOperator_apply
            (G x₀)).intervalIntegrable 0 s
        rw [← intervalIntegral.integral_add h1 h2]
        exact intervalIntegral.integral_congr fun r _ => (S.realOperator r).map_add Ax₀ (G x₀)
      have horb_ftc : (∫ r in (0 : ℝ)..s, S.realOperator r Ax₀) = S.realOperator s x₀ - x₀ := by
        have hcont : ContinuousOn (fun r => S.realOperator r x₀) (Icc 0 s) :=
          (S.toStronglyContinuousSemigroup.continuous_realOperator_apply x₀).continuousOn
        have hder : ∀ r ∈ Ioo 0 s,
            HasDerivWithinAt (fun q => S.realOperator q x₀) (S.realOperator r Ax₀) (Ioi r) r :=
          fun r hr =>
            (S.toStronglyContinuousSemigroup.realOperator_hasDerivWithinAt_map_generator
              ⟨x₀, hx₀⟩ hr.1.le).mono Ioi_subset_Ici_self
        have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1 hcont hder
          ((S.toStronglyContinuousSemigroup.continuous_realOperator_apply Ax₀).intervalIntegrable
            0 s)
        rwa [S.toStronglyContinuousSemigroup.realOperator_zero_apply] at h1
      have hconv0 : (∫ r in (0 : ℝ)..s, S.realOperator r (G x₀)) =
          ∫ r in (0 : ℝ)..s, S.realOperator (s - r) (G x₀) := by
        have h := intervalIntegral.integral_comp_sub_left
          (fun σ => S.realOperator σ (G x₀)) s (a := 0) (b := s)
        simpa [sub_self] using h.symm
      have hfub : (∫ r in (0 : ℝ)..s, (∫ q in (0 : ℝ)..r, S.realOperator (r - q) (v q))) =
          ∫ r in (0 : ℝ)..s, S.realOperator (s - r) (∫ q in (0 : ℝ)..r, v q) :=
        fubini_duhamel_primitive S hs.1 hvi_s
      have hi_g0 : IntervalIntegrable (fun r => S.realOperator (s - r) (G x₀)) volume 0 s :=
        ((S.toStronglyContinuousSemigroup.continuousOn_realOperator_apply
          (continuous_const.sub continuous_id).continuousOn
          continuousOn_const).intervalIntegrable_of_Icc hs.1)
      have hi_gv : IntervalIntegrable
          (fun r => S.realOperator (s - r) (∫ q in (0 : ℝ)..r, v q)) volume 0 s := by
        have hg_diff : ContinuousOn (fun r => ∫ q in (0 : ℝ)..r, v q) (Icc 0 s) := by
          refine ((hg_cont.mono Icc_subset_Ici_self).sub
            (continuousOn_const (c := G x₀))).congr fun r hr => ?_
          have hrT : r ∈ Icc 0 (T + 1) := ⟨hr.1, hr.2.trans hs.2⟩
          have hgr := hg_rep r hrT
          dsimp only [Function.comp_def] at hgr ⊢
          rw [hu0] at hgr
          exact eq_sub_of_add_eq' hgr.symm
        have hc2 : ContinuousOn
            (fun r => S.realOperator (s - r) (∫ q in (0 : ℝ)..r, v q)) (Icc 0 s) :=
          S.toStronglyContinuousSemigroup.continuousOn_realOperator_apply
            (continuous_const.sub continuous_id).continuousOn hg_diff
        exact hc2.intervalIntegrable_of_Icc hs.1
      have hduh_sum : (∫ r in (0 : ℝ)..s, S.realOperator (s - r) (G x₀)) +
          (∫ r in (0 : ℝ)..s, S.realOperator (s - r) (∫ q in (0 : ℝ)..r, v q)) =
          ∫ r in (0 : ℝ)..s, S.realOperator (s - r) (G (u r)) := by
        rw [← intervalIntegral.integral_add hi_g0 hi_gv]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le hs.1] at hr
        have hrT : r ∈ Icc 0 (T + 1) := ⟨hr.1, hr.2.trans hs.2⟩
        have hgr := hg_rep r hrT
        dsimp only [Function.comp_def] at hgr
        rw [hu0] at hgr
        rw [← (S.realOperator (s - r)).map_add, ← hgr]
      calc u s = S.realOperator s x₀ +
            ∫ s_1 in (0 : ℝ)..s, S.realOperator (s - s_1) (G (u s_1)) := hs_eq
        _ = S.realOperator s x₀ +
            ((∫ r in (0 : ℝ)..s, S.realOperator (s - r) (G x₀)) +
              ∫ r in (0 : ℝ)..s, S.realOperator (s - r) (∫ q in (0 : ℝ)..r, v q)) := by
            rw [hduh_sum]
        _ = x₀ + ((S.realOperator s x₀ - x₀ +
              ∫ r in (0 : ℝ)..s, S.realOperator (s - r) (G x₀)) +
              ∫ r in (0 : ℝ)..s, S.realOperator (s - r) (∫ q in (0 : ℝ)..r, v q)) := by
            abel
        _ = x₀ + ∫ r in (0 : ℝ)..s, w r := by
            rw [hsplit, horb_add, horb_ftc, hconv0, hfub]
    refine ⟨w, hw_cont, fun s hs => ?_⟩
    have hIco_nhds : Ico 0 (T + 1) ∈ 𝓝[Ici 0] s := by
      have hmem : Iio (T + 1) ∈ 𝓝 s := Iio_mem_nhds hs.2
      filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with r hr1 hr2
      exact ⟨hr2, hr1⟩
    have hftc_s : HasDerivWithinAt (fun r => ∫ q in (0 : ℝ)..r, w q) (w s) (Ici 0) s := by
      have hsub_oo : Ioo 0 (T + 1) ∈ 𝓝[>] (0 : ℝ) :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith)))
      have hiiv : IntervalIntegrable w volume 0 s :=
        (hw_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2.le))
          |>.intervalIntegrable
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · have hw_ioi : ContinuousWithinAt w (Ioi 0) 0 :=
          (hw_cont 0 (left_mem_Icc.mpr hT1)).mono_left
            (nhdsWithin_le_of_mem (Filter.mem_of_superset hsub_oo fun _ hx => ⟨hx.1.le, hx.2.le⟩))
        have hm_ioi : StronglyMeasurableAtFilter w (𝓝[>] 0) volume :=
          ⟨Ioo 0 (T + 1), hsub_oo,
            (hw_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        exact intervalIntegral.integral_hasDerivWithinAt_right hiiv hm_ioi hw_ioi
      · have hm_s : StronglyMeasurableAtFilter w (𝓝 s) volume :=
          (hw_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s
            ⟨hs_pos, hs.2⟩
        have hw_s : ContinuousAt w s :=
          (hw_cont s ⟨hs_pos.le, hs.2.le⟩).continuousAt (Icc_mem_nhds hs_pos hs.2)
        exact (intervalIntegral.integral_hasDerivAt_right hiiv hm_s hw_s).hasDerivWithinAt
    exact (hftc_s.const_add x₀).congr_of_eventuallyEq
      (Filter.mem_of_superset hIco_nhds fun r hr => hu_rep r ⟨hr.1, hr.2.le⟩)
      (hu_rep s ⟨hs.1, hs.2.le⟩)
  let u' : ℝ → H := fun t => derivWithin u (Ici 0) t
  have hu'_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (u' t) (Ici 0) t := by
    intro t ht
    obtain ⟨w, _, hw⟩ := hlocal_deriv t ht
    have ht_mem : t ∈ Ico 0 (t + 1) := ⟨ht, by linarith⟩
    have hd := hw t ht_mem
    have heq : u' t = w t := hd.derivWithin (uniqueDiffOn_Ici 0 t ht)
    rwa [heq]
  have hu'_cont : ContinuousOn u' (Ici 0) := by
    intro t ht
    obtain ⟨w, hw_cont, hw_deriv⟩ := hlocal_deriv t ht
    have hIco_nhds : Ico 0 (t + 1) ∈ 𝓝[Ici 0] t := by
      have hmem : Iio (t + 1) ∈ 𝓝 t := Iio_mem_nhds (by linarith)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with r hr1 hr2
      exact ⟨hr2, hr1⟩
    have heq : ∀ r ∈ Ico 0 (t + 1), u' r = w r := fun r hr =>
      (hw_deriv r hr).derivWithin (uniqueDiffOn_Ici 0 r hr.1)
    have hw_at : ContinuousWithinAt w (Ici 0) t :=
      (hw_cont t ⟨ht, by linarith⟩).mono_left
        (nhdsWithin_le_of_mem (Filter.mem_of_superset hIco_nhds fun _ hx => ⟨hx.1, hx.2.le⟩))
    exact hw_at.congr_of_eventuallyEq (Filter.mem_of_superset hIco_nhds heq)
      (heq t ⟨ht, by linarith⟩)
  refine ⟨hu_cont, hu0, u', hu'_cont, fun t ht => ?_⟩
  have hm_t : u t = S.toStronglyContinuousSemigroup.duhamel (G ∘ u) x₀ t :=
    (isSemilinearMildSolutionOn_semilinearMildFlow
      S.toStronglyContinuousSemigroup G hGex x₀ ht).eqOn_duhamel (right_mem_Icc.mpr ht)
  have hq_u : Tendsto (fun h : ℝ => (1 / h) • (u (t + h) - u t)) (𝓝[>] (0 : ℝ)) (𝓝 (u' t)) := by
    have hslope : Tendsto (slope u t) (𝓝[Ici 0 \ {t}] t) (𝓝 (u' t)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp (hu'_deriv t ht)
    have hmap : Tendsto (fun h : ℝ => t + h) (𝓝[>] (0 : ℝ)) (𝓝[Ici 0 \ {t}] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun h : ℝ => t + h) 0 :=
          (continuous_const.add continuous_id).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact ⟨by simp only [mem_Ici]; linarith, by simp [hh.ne']⟩
    refine (hslope.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp only [Function.comp_def, slope_def_module, add_sub_cancel_left, one_div]
  have hq_int : Tendsto
      (fun h : ℝ => (1 / h) • ∫ s in Ioc 0 h, S.realOperator (h - s) (G (u (t + s))))
      (𝓝[>] (0 : ℝ)) (𝓝 (G (u t))) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hc_op : ContinuousAt (fun p : ℝ × H => S.realOperator p.1 p.2) (0, G (u t)) :=
      (continuous_realOperator_pair S).continuousAt
    rw [Metric.continuousAt_iff] at hc_op
    obtain ⟨δ₁, hδ₁, hop_bd⟩ := hc_op (ε / 2) (half_pos hε)
    have hgt_cont : ContinuousWithinAt (G ∘ u) (Ici 0) t := hg_cont t ht
    rw [Metric.continuousWithinAt_iff] at hgt_cont
    obtain ⟨δ₂, hδ₂, hg_bd⟩ := hgt_cont δ₁ hδ₁
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh_pos hh_dist => ?_⟩
    have hh : 0 < h := hh_pos
    have hh_lt1 : h < δ₁ := by
      have : |h| < δ₁ := by simpa [Real.dist_eq] using hh_dist.trans_le (min_le_left _ _)
      rwa [abs_of_pos hh] at this
    have hh_lt2 : h < δ₂ := by
      have : |h| < δ₂ := by simpa [Real.dist_eq] using hh_dist.trans_le (min_le_right _ _)
      rwa [abs_of_pos hh] at this
    have hint_f : IntegrableOn
        (fun s => S.realOperator (h - s) (G (u (t + s)))) (Ioc 0 h) volume := by
      have hc : ContinuousOn (fun s => S.realOperator (h - s) (G (u (t + s)))) (Icc 0 h) :=
        S.toStronglyContinuousSemigroup.continuousOn_realOperator_apply
          (continuous_const.sub continuous_id).continuousOn
          (hg_cont.comp (continuous_const.add continuous_id).continuousOn fun s hs =>
            add_nonneg ht hs.1)
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_c : IntegrableOn (fun _ : ℝ => G (u t)) (Ioc 0 h) volume :=
      integrableOn_const (by simp)
    have havg : (1 / h) • (∫ _ in Ioc (0 : ℝ) h, G (u t)) = G (u t) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hh.le, sub_zero, smul_smul, one_div,
        inv_mul_cancel₀ hh.ne', one_smul]
    have hdiff_eq :
        ((1 / h) • ∫ s in Ioc 0 h, S.realOperator (h - s) (G (u (t + s)))) - G (u t) =
          (1 / h) • ∫ s in Ioc 0 h, (S.realOperator (h - s) (G (u (t + s))) - G (u t)) := by
      conv_lhs => rw [← havg]
      rw [← smul_sub, ← integral_sub hint_f hint_c]
    rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_eq_abs, one_div, abs_inv, abs_of_pos hh]
    have hpt_bd : ∀ s ∈ Ioc (0 : ℝ) h,
        ‖S.realOperator (h - s) (G (u (t + s))) - G (u t)‖ ≤ ε / 2 := by
      intro s hs
      have hds1 : dist (h - s) 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        linarith [hs.1]
      have hds2 : dist (G (u (t + s))) (G (u t)) < δ₁ := by
        refine hg_bd (add_nonneg ht hs.1.le) ?_
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs.1]
        exact hs.2.trans_lt hh_lt2
      have hpair : dist (h - s, G (u (t + s))) (0, G (u t)) < δ₁ := max_lt hds1 hds2
      have hres := hop_bd hpair
      rw [S.toStronglyContinuousSemigroup.realOperator_zero_apply, dist_eq_norm] at hres
      exact hres.le
    have hnorm_int := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 h)
      (measure_Ioc_lt_top) hpt_bd
    rw [Real.volume_real_Ioc_of_le hh.le, sub_zero] at hnorm_int
    calc h⁻¹ * ‖∫ s in Ioc 0 h, (S.realOperator (h - s) (G (u (t + s))) - G (u t))‖
        ≤ h⁻¹ * ((ε / 2) * h) := mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = ε / 2 := by field_simp [hh.ne']
      _ < ε := half_lt_self hε
  have hgen_lim : Tendsto (fun h : ℝ => (1 / h) • (S.realOperator h (u t) - u t))
      (𝓝[>] (0 : ℝ)) (𝓝 (u' t - G (u t))) := by
    refine (hq_u.sub hq_int).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hdu_add : u (t + h) = S.realOperator h (u t) +
        ∫ s in Ioc 0 h, S.realOperator (h - s) (G (u (t + s))) := by
      have hm_th : u (t + h) = S.toStronglyContinuousSemigroup.duhamel (G ∘ u) x₀ (t + h) :=
        (isSemilinearMildSolutionOn_semilinearMildFlow
          S.toStronglyContinuousSemigroup G hGex x₀ (by linarith)).eqOn_duhamel
          (right_mem_Icc.mpr (by linarith))
      rw [hm_th, S.toStronglyContinuousSemigroup.duhamel_add_right hg_cont x₀ ht hh.le, ← hm_t]
      rfl
    have heq : S.realOperator h (u t) - u t =
        (u (t + h) - u t) - ∫ s in Ioc 0 h, S.realOperator (h - s) (G (u (t + s))) := by
      rw [hdu_add]; abel
    simp only [heq, smul_sub]
  have ht_dom : u t ∈ S.toStronglyContinuousSemigroup.domain :=
    (S.toStronglyContinuousSemigroup.mem_domain_iff_tendsto (u t)).mpr ⟨u' t - G (u t), hgen_lim⟩
  refine ⟨ht_dom, hu'_deriv t ht, ?_⟩
  have hgen_eq := S.toStronglyContinuousSemigroup.generator_eq_of_tendsto ht_dom hgen_lim
  rw [hgen_eq]
  abel

end Papers.arxiv_2212_03585

end
