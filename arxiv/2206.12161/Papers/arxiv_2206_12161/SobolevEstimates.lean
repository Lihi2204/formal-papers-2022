module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Xi Geng, "On the lack
   of Gaussian tail for rough line integrals along fractional Brownian paths", arXiv:2206.12161,
   https://arxiv.org/abs/2206.12161, DOI: https://doi.org/10.1007/s00440-023-01242-4. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2206_12161.SobolevFunctional
public import Papers.arxiv_2206_12161.WeierstrassGrowth

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reduction of the Fractional Sobolev Variance Functional to the Triangular Functional

This module formalizes Lemma `\label{lem:RedJ}` (Section 3.2.1 of Boedihardjo–Geng,
`arXiv:2206.12161`): the exact decomposition (`\label{eq:J+B}`) of the two-dimensional fractional
Sobolev functional `I(x)` into `H (1 - 2H) J(x)` plus the exterior boundary integrals over
`(0, 1) × ((-∞, 0) ∪ (1, ∞))`, yielding the uniform bound
`|I(x) - H (1 - 2H) J(x)| ≤ M₀ ^ 2` for all measurable paths `x` with integrable interior kernel
and bounded `|φ| ≤ M₀`.

## Main declarations

* `sobolevVarFunctional_sub_tri_bound`: Lemma `\label{lem:RedJ}` and decomposition `\label{eq:J+B}`.

## Source correspondence (`main.tex`)

* `\label{lem:RedJ}`, `\label{eq:J+B}`: `sobolevVarFunctional_sub_tri_bound`.

-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2206_12161

private lemma two_rpow_pos'' (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x :=
  Real.rpow_pos_of_pos two_pos x

/-! ### Lemma `lem:RedJ`: decomposition and uniform bound on `|I(x) - H(1 - 2H) J(x)|` -/

section ReductionToJ

/-- Double-triangle symmetry: on `(0, 1) × (0, 1)`, the integral of a symmetric integrable
nonnegative kernel `f(t, s) = f(s, t)` equals `2 * ∫_{t ∈ (0, 1)} ∫_{s ∈ (0, t)} f(t, s) ds dt`. -/
private lemma integral_Ioo_prod_Ioo_symm {f : ℝ × ℝ → ℝ}
    (hf_symm : ∀ s t, f (s, t) = f (t, s))
    (hf_int : IntegrableOn f (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :
    ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, f p =
      2 * ∫ t in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) t, f (t, s) := by
  let S₁ : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) p.1}
  let S₂ : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ∈ Ioo (0 : ℝ) p.2}
  let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hS₁_meas : MeasurableSet S₁ :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioi.preimage measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
  have hS₂_meas : MeasurableSet S₂ :=
    (measurableSet_Ioo.preimage measurable_snd).inter
      ((measurableSet_Ioi.preimage measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd))
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [h1.2.2, h2.2.2]
  have hD_null : volume (D : Set (ℝ × ℝ)) = 0 := by
    change (volume.prod volume) {p : ℝ × ℝ | p.1 = p.2} = 0
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
      have heq : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
        ext y; simp [eq_comm]
      rw [heq, volume_singleton]
    simp_rw [hslice]; simp
  have hae_eq : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume]
      (S₁ ∪ S₂ : Set (ℝ × ℝ)) := by
    have hsub : S₁ ∪ S₂ ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      rintro ⟨t, s⟩ (⟨ht, hs0, hst⟩ | ⟨hs, ht0, hts⟩)
      · exact ⟨ht, hs0, hst.trans ht.2⟩
      · exact ⟨⟨ht0, hts.trans hs.2⟩, hs⟩
    have hdiff : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) \ (S₁ ∪ S₂) ⊆ D := by
      rintro ⟨t, s⟩ ⟨⟨ht, hs⟩, hnot⟩
      change t = s
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · exact absurd (Or.inl ⟨ht, hs.1, hlt⟩) hnot
      · rfl
      · exact absurd (Or.inr ⟨hs, ht.1, hgt⟩) hnot
    refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
    · exact measure_mono_null hdiff hD_null
    · rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  have hS₁_sub : S₁ ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun p hp ↦
    ⟨hp.1, hp.2.1, hp.2.2.trans hp.1.2⟩
  have hS₂_sub : S₂ ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun p hp ↦
    ⟨⟨hp.2.1, hp.2.2.trans hp.1.2⟩, hp.1⟩
  have hS₁_int : IntegrableOn f S₁ := hf_int.mono_set hS₁_sub
  have hS₂_int : IntegrableOn f S₂ := hf_int.mono_set hS₂_sub
  have hint_ind : Integrable (S₁.indicator f) (volume.prod volume) :=
    (integrable_indicator_iff hS₁_meas).mpr hS₁_int
  have hS₂_eq_S₁ : ∫ p in S₂, f p = ∫ p in S₁, f p := by
    have hind : (fun p : ℝ × ℝ ↦ S₁.indicator f p.swap) = S₂.indicator f := by
      ext ⟨t, s⟩
      by_cases h : (t, s) ∈ S₂
      · have h' : (s, t) ∈ S₁ := h
        simp [Set.indicator_of_mem h, Set.indicator_of_mem h', hf_symm s t]
      · have h' : (s, t) ∉ S₁ := h
        simp [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    rw [← integral_indicator hS₂_meas, ← integral_indicator hS₁_meas, ← hind]
    change ∫ z : ℝ × ℝ, S₁.indicator f z.swap ∂(volume.prod volume) =
      ∫ z : ℝ × ℝ, S₁.indicator f z ∂(volume.prod volume)
    have hmap : Measure.map Prod.swap (volume.prod volume : Measure (ℝ × ℝ)) =
        volume.prod volume := Measure.prod_swap
    have haesm : AEStronglyMeasurable (S₁.indicator f)
        (Measure.map Prod.swap (volume.prod volume)) := by
      rw [hmap]; exact hint_ind.aestronglyMeasurable
    have h := MeasureTheory.integral_map measurable_swap.aemeasurable haesm
    rw [hmap] at h
    exact h.symm
  have hS₁_iter : ∫ p in S₁, f p = ∫ t in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) t, f (t, s) := by
    rw [← integral_indicator hS₁_meas]
    change ∫ z : ℝ × ℝ, S₁.indicator f z ∂(volume.prod volume) = _
    rw [MeasureTheory.integral_prod _ hint_ind]
    have hslice : ∀ t : ℝ,
        (∫ s : ℝ, S₁.indicator f (t, s)) =
          (Ioo (0 : ℝ) 1).indicator (fun t ↦ ∫ s in Ioo (0 : ℝ) t, f (t, s)) t := fun t ↦ by
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
        have hfun : (fun s : ℝ ↦ S₁.indicator f (t, s)) =
            (Ioo (0 : ℝ) t).indicator (fun s ↦ f (t, s)) := by
          ext s
          by_cases hs : s ∈ Ioo (0 : ℝ) t
          · have hmem : (t, s) ∈ S₁ := ⟨ht, hs⟩
            simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hs]
          · have hnot : (t, s) ∉ S₁ := fun h ↦ hs h.2
            simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hs]
        rw [hfun, integral_indicator measurableSet_Ioo]
      · rw [Set.indicator_of_notMem ht]
        have hfun : (fun s : ℝ ↦ S₁.indicator f (t, s)) = fun _ ↦ 0 := by
          ext s
          have hnot : (t, s) ∉ S₁ := fun h ↦ ht h.1
          simp [Set.indicator_of_notMem hnot]
        rw [hfun, integral_zero]
    simp_rw [hslice]
    rw [integral_indicator measurableSet_Ioo]
  rw [setIntegral_congr_set hae_eq, setIntegral_union hdisj hS₂_meas hS₁_int hS₂_int,
    hS₂_eq_S₁, hS₁_iter, two_mul]

/-- **Lemma `lem:RedJ` (decomposition `\label{eq:J+B}`)**: for `0 < H < 1/2`, bounded `φ` with
`|φ y| ≤ M₀`, and any measurable path `x : ℝ → ℝ` for which the interior kernel
`(φ(x t) - φ(x s))^2 / |t - s|^(2 - 2H)` is integrable on `(0, 1) × (0, 1)`, one has
$$I(x) = H(1 - 2H)\Bigl(J(x) + \int_0^1 |\phi(x_t)|^2
  \bigl(\int_{-\infty}^0 (t - s)^{2H - 2}\,ds + \int_1^\infty (s - t)^{2H - 2}\,ds\bigr)\,dt\Bigr)$$
and consequently `|I(x) - H (1 - 2H) J(x)| ≤ M₀^2` uniformly in `x`. -/
theorem sobolevVarFunctional_sub_tri_bound {H M₀ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {φ x : ℝ → ℝ} (hφ_bdd : ∀ y : ℝ, |φ y| ≤ M₀)
    (hmeas : AEStronglyMeasurable (fun t ↦ φ (x t)) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hint_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ (φ (x p.1) - φ (x p.2)) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :
    |sobolevVarFunctional H φ x - H * (1 - 2 * H) * sobolevTriFunctional H φ x| ≤ M₀ ^ 2 := by
  let g : ℝ × ℝ → ℝ := fun p ↦
    ((Set.indicator (Icc (0 : ℝ) 1) (φ ∘ x) p.1 -
        Set.indicator (Icc (0 : ℝ) 1) (φ ∘ x) p.2) ^ 2) /
      |p.1 - p.2| ^ (2 - 2 * H)
  let A : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let B₁ : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Iio (0 : ℝ)
  let B₂ : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioi (1 : ℝ)
  let C₁ : Set (ℝ × ℝ) := Iio (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1
  let C₂ : Set (ℝ × ℝ) := Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1
  have hA_meas : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hB₁_meas : MeasurableSet B₁ := measurableSet_Ioo.prod measurableSet_Iio
  have hB₂_meas : MeasurableSet B₂ := measurableSet_Ioo.prod measurableSet_Ioi
  have hC₁_meas : MeasurableSet C₁ := measurableSet_Iio.prod measurableSet_Ioo
  have hC₂_meas : MeasurableSet C₂ := measurableSet_Ioi.prod measurableSet_Ioo
  have hg_symm : ∀ p : ℝ × ℝ, g p.swap = g p := fun ⟨t, s⟩ ↦ by
    dsimp only [g, Prod.swap]
    rw [abs_sub_comm s t, show (Set.indicator (Icc (0 : ℝ) 1) (φ ∘ x) s -
      Set.indicator (Icc (0 : ℝ) 1) (φ ∘ x) t) ^ 2 =
      (Set.indicator (Icc (0 : ℝ) 1) (φ ∘ x) t -
      Set.indicator (Icc (0 : ℝ) 1) (φ ∘ x) s) ^ 2 by ring]
  -- On `A`, `g` agrees with the interior integrand.
  have hg_A : EqOn g (fun p : ℝ × ℝ ↦ (φ (x p.1) - φ (x p.2)) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) A :=
    fun ⟨t, s⟩ ⟨ht, hs⟩ ↦ by
      dsimp only [g]
      rw [Set.indicator_of_mem (Ioo_subset_Icc_self ht),
        Set.indicator_of_mem (Ioo_subset_Icc_self hs)]
      rfl
  have hint_A : IntegrableOn g A := hint_int.congr_fun (fun p hp ↦ (hg_A hp).symm) hA_meas
  -- On `B₁`, `g(t, s) = (φ(x t))^2 / (t - s)^(2 - 2H)`.
  have hg_B₁ : EqOn g (fun p : ℝ × ℝ ↦ (φ (x p.1)) ^ 2 * ((p.1 - p.2) ^ (2 - 2 * H))⁻¹) B₁ :=
    fun ⟨t, s⟩ ⟨ht, hs⟩ ↦ by
      dsimp only [g]
      have hs_not : s ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt.mpr h.1 hs
      rw [Set.indicator_of_mem (Ioo_subset_Icc_self ht), Set.indicator_of_notMem hs_not,
        sub_zero, abs_of_pos (by linarith [ht.1, mem_Iio.mp hs] : 0 < t - s), div_eq_mul_inv]
      rfl
  -- On `B₂`, `g(t, s) = (φ(x t))^2 / (s - t)^(2 - 2H)`.
  have hg_B₂ : EqOn g (fun p : ℝ × ℝ ↦ (φ (x p.1)) ^ 2 * ((p.2 - p.1) ^ (2 - 2 * H))⁻¹) B₂ :=
    fun ⟨t, s⟩ ⟨ht, hs⟩ ↦ by
      dsimp only [g]
      have hs_not : s ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt.mpr h.2 hs
      rw [Set.indicator_of_mem (Ioo_subset_Icc_self ht), Set.indicator_of_notMem hs_not,
        sub_zero, abs_sub_comm, abs_of_pos (by linarith [ht.2, mem_Ioi.mp hs] : 0 < s - t),
        div_eq_mul_inv]
      rfl
  -- Integrability on `B₁` and `B₂` by Tonelli / product integrability
  have hint_B₁_raw : IntegrableOn
      (fun p : ℝ × ℝ ↦ (φ (x p.1)) ^ 2 * ((p.1 - p.2) ^ (2 - 2 * H))⁻¹) B₁ := by
    have hμ_prod : (volume : Measure (ℝ × ℝ)).restrict B₁ =
        (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Iio (0 : ℝ))) :=
      (Measure.prod_restrict (Ioo (0 : ℝ) 1) (Iio (0 : ℝ))).symm
    rw [IntegrableOn, hμ_prod, integrable_prod_iff]
    · constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hdom : IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (2 - 2 * H))⁻¹) (Iio (0 : ℝ)) := by
          have h1 : EqOn (fun s : ℝ ↦ ((t - s) ^ (2 - 2 * H))⁻¹)
              (fun s : ℝ ↦ (t - s) ^ (2 * H - 2)) (Iio (0 : ℝ)) := fun s hs ↦ by
            dsimp only
            have hpos : 0 < t - s := by linarith [ht.1, mem_Iio.mp hs]
            rw [← Real.rpow_neg hpos.le]; congr 1; ring
          refine (IntegrableOn.congr_fun ?_ h1.symm measurableSet_Iio)
          rw [← integrable_indicator_iff measurableSet_Iio]
          have hbase : Integrable ((Ioi t).indicator (fun r : ℝ ↦ r ^ (2 * H - 2))) volume :=
            (integrable_indicator_iff measurableSet_Ioi).mpr
              (integrableOn_Ioi_rpow_of_lt (by linarith) ht.1)
          have hcomp := hbase.comp_sub_left t
          have hind : (fun s : ℝ ↦ (Ioi t).indicator (fun r : ℝ ↦ r ^ (2 * H - 2)) (t - s)) =
              (Iio (0 : ℝ)).indicator (fun s : ℝ ↦ (t - s) ^ (2 * H - 2)) := by
            ext s
            by_cases hs : s < 0
            · have : t < t - s := by linarith
              simp [Set.indicator_of_mem (mem_Ioi.mpr this), Set.indicator_of_mem (mem_Iio.mpr hs)]
            · have : ¬ t < t - s := by linarith
              simp [Set.indicator_of_notMem (show t - s ∉ Ioi t from this),
                Set.indicator_of_notMem (show s ∉ Iio (0 : ℝ) from hs)]
          rwa [hind] at hcomp
        exact hdom.const_mul ((φ (x t)) ^ 2)
      · have hnorm_eq : (fun t : ℝ ↦ ∫ s in Iio (0 : ℝ),
            ‖(φ (x t)) ^ 2 * ((t - s) ^ (2 - 2 * H))⁻¹‖) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
            (fun t : ℝ ↦ (φ (x t)) ^ 2 * (t ^ (2 * H - 1) / (1 - 2 * H))) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hnn : ∀ s ∈ Iio (0 : ℝ),
              ‖(φ (x t)) ^ 2 * ((t - s) ^ (2 - 2 * H))⁻¹‖ =
                (φ (x t)) ^ 2 * ((t - s) ^ (2 - 2 * H))⁻¹ := fun s hs ↦ by
            have hpos : 0 < t - s := by linarith [ht.1, mem_Iio.mp hs]
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
              (inv_nonneg.mpr (Real.rpow_nonneg hpos.le _)))]
          rw [setIntegral_congr_fun measurableSet_Iio hnn, integral_const_mul]
          have hval : ∫ s in Iio (0 : ℝ), ((t - s) ^ (2 - 2 * H))⁻¹ =
              t ^ (2 * H - 1) / (1 - 2 * H) := by
            have h1 : ∀ s ∈ Iio (0 : ℝ),
                ((t - s) ^ (2 - 2 * H))⁻¹ = (t - s) ^ (2 * H - 2) := fun s hs ↦ by
              have hpos : 0 < t - s := by linarith [ht.1, mem_Iio.mp hs]
              rw [← Real.rpow_neg hpos.le]; congr 1; ring
            rw [setIntegral_congr_fun measurableSet_Iio h1]
            have hsub := MeasureTheory.integral_sub_left_eq_self
              (fun u ↦ (Ioi t).indicator (fun r ↦ r ^ (2 * H - 2)) u) volume t
            have hind : (fun s : ℝ ↦ (Ioi t).indicator (fun r ↦ r ^ (2 * H - 2)) (t - s)) =
                (Iio (0 : ℝ)).indicator (fun s ↦ (t - s) ^ (2 * H - 2)) := by
              ext s
              by_cases hs : s < 0
              · have ht_lt : t < t - s := by linarith
                simp [Set.indicator_of_mem (mem_Ioi.mpr ht_lt),
                  Set.indicator_of_mem (mem_Iio.mpr hs)]
              · have hnot : ¬ t < t - s := by linarith
                simp [Set.indicator_of_notMem (show t - s ∉ Ioi t from hnot),
                  Set.indicator_of_notMem (show s ∉ Iio (0 : ℝ) from hs)]
            rw [← integral_indicator measurableSet_Iio, ← hind, hsub,
              integral_indicator measurableSet_Ioi,
              integral_Ioi_rpow_of_lt (by linarith : 2 * H - 2 < -1) ht.1]
            have h12 : 2 * H - 2 + 1 = 2 * H - 1 := by ring
            rw [h12]
            have hden : 2 * H - 1 = -(1 - 2 * H) := by ring
            rw [show -t ^ (2 * H - 1) / (2 * H - 1) =
                -t ^ (2 * H - 1) / -(1 - 2 * H) by rw [← hden], neg_div_neg_eq]
          rw [hval]
        refine Integrable.congr ?_ hnorm_eq.symm
        have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ (2 * H - 1)) (Ioo (0 : ℝ) 1) :=
          (intervalIntegral.integrableOn_Ioo_rpow_iff (s := 2 * H - 1) (t := 1) zero_lt_one).mpr
            (by linarith)
        have hdom : IntegrableOn
            (fun t : ℝ ↦ M₀ ^ 2 * (t ^ (2 * H - 1) / (1 - 2 * H))) (Ioo (0 : ℝ) 1) :=
          (hint_t.div_const (1 - 2 * H)).const_mul (M₀ ^ 2)
        refine hdom.mono'
          ((hmeas.pow 2).mul
            ((measurable_id.pow_const (2 * H - 1)).div_const _).aestronglyMeasurable)
          ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hnn : 0 ≤ t ^ (2 * H - 1) / (1 - 2 * H) :=
          div_nonneg (Real.rpow_nonneg ht.1.le _) (by linarith)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
        have hsq : (φ (x t)) ^ 2 ≤ M₀ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd (x t)) 2
        exact mul_le_mul_of_nonneg_right hsq hnn
    · exact ((hmeas.comp_fst).pow 2).mul
        (((measurable_fst.sub measurable_snd).pow_const (2 - 2 * H)).inv.aestronglyMeasurable)
  have hint_B₂_raw : IntegrableOn
      (fun p : ℝ × ℝ ↦ (φ (x p.1)) ^ 2 * ((p.2 - p.1) ^ (2 - 2 * H))⁻¹) B₂ := by
    have hμ_prod : (volume : Measure (ℝ × ℝ)).restrict B₂ =
        (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (1 : ℝ))) :=
      (Measure.prod_restrict (Ioo (0 : ℝ) 1) (Ioi (1 : ℝ))).symm
    rw [IntegrableOn, hμ_prod, integrable_prod_iff]
    · constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hdom : IntegrableOn (fun s : ℝ ↦ ((s - t) ^ (2 - 2 * H))⁻¹) (Ioi (1 : ℝ)) := by
          have h1 : EqOn (fun s : ℝ ↦ ((s - t) ^ (2 - 2 * H))⁻¹)
              (fun s : ℝ ↦ (s - t) ^ (2 * H - 2)) (Ioi (1 : ℝ)) := fun s hs ↦ by
            dsimp only
            have hpos : 0 < s - t := by linarith [ht.2, mem_Ioi.mp hs]
            rw [← Real.rpow_neg hpos.le]; congr 1; ring
          refine (IntegrableOn.congr_fun ?_ h1.symm measurableSet_Ioi)
          rw [← integrable_indicator_iff measurableSet_Ioi]
          have hbase : Integrable ((Ioi (1 - t)).indicator (fun r : ℝ ↦ r ^ (2 * H - 2))) volume :=
            (integrable_indicator_iff measurableSet_Ioi).mpr
              (integrableOn_Ioi_rpow_of_lt (by linarith) (sub_pos.mpr ht.2))
          have hcomp := hbase.comp_sub_right t
          have hind : (fun s : ℝ ↦ (Ioi (1 - t)).indicator (fun r : ℝ ↦ r ^ (2 * H - 2)) (s - t)) =
              (Ioi (1 : ℝ)).indicator (fun s : ℝ ↦ (s - t) ^ (2 * H - 2)) := by
            ext s
            by_cases hs : 1 < s
            · have : 1 - t < s - t := by linarith
              simp [Set.indicator_of_mem (mem_Ioi.mpr this), Set.indicator_of_mem (mem_Ioi.mpr hs)]
            · have : ¬ 1 - t < s - t := by linarith
              simp [Set.indicator_of_notMem (show s - t ∉ Ioi (1 - t) from this),
                Set.indicator_of_notMem (show s ∉ Ioi (1 : ℝ) from hs)]
          rwa [hind] at hcomp
        exact hdom.const_mul ((φ (x t)) ^ 2)
      · have hnorm_eq : (fun t : ℝ ↦ ∫ s in Ioi (1 : ℝ),
            ‖(φ (x t)) ^ 2 * ((s - t) ^ (2 - 2 * H))⁻¹‖) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
            (fun t : ℝ ↦ (φ (x t)) ^ 2 * ((1 - t) ^ (2 * H - 1) / (1 - 2 * H))) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hnn : ∀ s ∈ Ioi (1 : ℝ),
              ‖(φ (x t)) ^ 2 * ((s - t) ^ (2 - 2 * H))⁻¹‖ =
                (φ (x t)) ^ 2 * ((s - t) ^ (2 - 2 * H))⁻¹ := fun s hs ↦ by
            have hpos : 0 < s - t := by linarith [ht.2, mem_Ioi.mp hs]
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
              (inv_nonneg.mpr (Real.rpow_nonneg hpos.le _)))]
          rw [setIntegral_congr_fun measurableSet_Ioi hnn, integral_const_mul]
          have hval : ∫ s in Ioi (1 : ℝ), ((s - t) ^ (2 - 2 * H))⁻¹ =
              (1 - t) ^ (2 * H - 1) / (1 - 2 * H) := by
            have h1 : ∀ s ∈ Ioi (1 : ℝ),
                ((s - t) ^ (2 - 2 * H))⁻¹ = (s - t) ^ (2 * H - 2) := fun s hs ↦ by
              have hpos : 0 < s - t := by linarith [ht.2, mem_Ioi.mp hs]
              rw [← Real.rpow_neg hpos.le]; congr 1; ring
            rw [setIntegral_congr_fun measurableSet_Ioi h1]
            have hsub := MeasureTheory.integral_sub_right_eq_self
              (fun u ↦ (Ioi (1 - t)).indicator (fun r ↦ r ^ (2 * H - 2)) u) (μ := volume) t
            have hind : (fun s : ℝ ↦ (Ioi (1 - t)).indicator (fun r ↦ r ^ (2 * H - 2)) (s - t)) =
                (Ioi (1 : ℝ)).indicator (fun s ↦ (s - t) ^ (2 * H - 2)) := by
              ext s
              by_cases hs : 1 < s
              · have ht_lt : 1 - t < s - t := by linarith
                simp [Set.indicator_of_mem (mem_Ioi.mpr ht_lt),
                  Set.indicator_of_mem (mem_Ioi.mpr hs)]
              · have hnot : ¬ 1 - t < s - t := by linarith
                simp [Set.indicator_of_notMem (show s - t ∉ Ioi (1 - t) from hnot),
                  Set.indicator_of_notMem (show s ∉ Ioi (1 : ℝ) from hs)]
            rw [← integral_indicator measurableSet_Ioi, ← hind, hsub,
              integral_indicator measurableSet_Ioi,
              integral_Ioi_rpow_of_lt (by linarith : 2 * H - 2 < -1) (sub_pos.mpr ht.2)]
            have h12 : 2 * H - 2 + 1 = 2 * H - 1 := by ring
            rw [h12]
            have hden : 2 * H - 1 = -(1 - 2 * H) := by ring
            rw [show -(1 - t) ^ (2 * H - 1) / (2 * H - 1) =
                -(1 - t) ^ (2 * H - 1) / -(1 - 2 * H) by rw [← hden], neg_div_neg_eq]
          rw [hval]
        refine Integrable.congr ?_ hnorm_eq.symm
        have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (2 * H - 1)) (Ioo (0 : ℝ) 1) :=
          (intervalIntegral.integrableOn_Ioo_rpow_iff (s := 2 * H - 1) (t := 1) zero_lt_one).mpr
            (by linarith)
        have hint_t : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (2 * H - 1)) (Ioo (0 : ℝ) 1) := by
          rw [← integrable_indicator_iff measurableSet_Ioo]
          have hint1_ind :
              Integrable ((Ioo (0 : ℝ) 1).indicator (fun r ↦ r ^ (2 * H - 1))) volume :=
            (integrable_indicator_iff measurableSet_Ioo).mpr hint1
          have hcomp := hint1_ind.comp_sub_left 1
          have hind : (fun t : ℝ ↦ (Ioo (0 : ℝ) 1).indicator (fun r ↦ r ^ (2 * H - 1)) (1 - t)) =
              (Ioo (0 : ℝ) 1).indicator (fun t ↦ (1 - t) ^ (2 * H - 1)) := by
            ext t
            by_cases ht : t ∈ Ioo (0 : ℝ) 1
            · have h1t : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
              simp [Set.indicator_of_mem ht, Set.indicator_of_mem h1t]
            · have h1t : 1 - t ∉ Ioo (0 : ℝ) 1 := fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩
              simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem h1t]
          rwa [hind] at hcomp
        have hdom : IntegrableOn
            (fun t : ℝ ↦ M₀ ^ 2 * ((1 - t) ^ (2 * H - 1) / (1 - 2 * H))) (Ioo (0 : ℝ) 1) :=
          (hint_t.div_const (1 - 2 * H)).const_mul (M₀ ^ 2)
        refine hdom.mono'
          ((hmeas.pow 2).mul
            (((measurable_const.sub measurable_id).pow_const (2 * H - 1)).div_const
              _).aestronglyMeasurable)
          ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hnn : 0 ≤ (1 - t) ^ (2 * H - 1) / (1 - 2 * H) :=
          div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) (by linarith)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
        have hsq : (φ (x t)) ^ 2 ≤ M₀ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd (x t)) 2
        exact mul_le_mul_of_nonneg_right hsq hnn
    · exact ((hmeas.comp_fst).pow 2).mul
        (((measurable_snd.sub measurable_fst).pow_const (2 - 2 * H)).inv.aestronglyMeasurable)
  have hint_B₁ : IntegrableOn g B₁ := hint_B₁_raw.congr_fun (fun p hp ↦ (hg_B₁ hp).symm) hB₁_meas
  have hint_B₂ : IntegrableOn g B₂ := hint_B₂_raw.congr_fun (fun p hp ↦ (hg_B₂ hp).symm) hB₂_meas
  -- Symmetry gives `∫_{C₁} g = ∫_{B₁} g` and `∫_{C₂} g = ∫_{B₂} g`
  have hswap_int : ∀ (S T : Set (ℝ × ℝ)), MeasurableSet S → MeasurableSet T →
      (∀ p : ℝ × ℝ, p ∈ T ↔ p.swap ∈ S) → IntegrableOn g S →
      IntegrableOn g T ∧ ∫ p in T, g p = ∫ p in S, g p := by
    intro S T hSm hTm hST hS_int
    have hind : (fun p : ℝ × ℝ ↦ S.indicator g p.swap) = T.indicator g := by
      ext p
      by_cases hp : p ∈ T
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem ((hST p).mp hp), hg_symm]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt (hST p).mpr hp)]
    have hS_ind : Integrable (S.indicator g) (volume.prod volume) :=
      (integrable_indicator_iff hSm).mpr hS_int
    have hmap : Measure.map Prod.swap (volume.prod volume : Measure (ℝ × ℝ)) =
        volume.prod volume := Measure.prod_swap
    have haesm : AEStronglyMeasurable (S.indicator g)
        (Measure.map Prod.swap (volume.prod volume)) := by
      rw [hmap]; exact hS_ind.aestronglyMeasurable
    have hT_ind : Integrable (T.indicator g) (volume.prod volume) := by
      rw [← hind]
      exact (MeasureTheory.integrable_map_measure haesm measurable_swap.aemeasurable).mp
        (by rwa [hmap])
    refine ⟨(integrable_indicator_iff hTm).mp hT_ind, ?_⟩
    rw [← integral_indicator hTm, ← integral_indicator hSm, ← hind]
    change ∫ p : ℝ × ℝ, S.indicator g p.swap ∂(volume.prod volume) =
      ∫ p : ℝ × ℝ, S.indicator g p ∂(volume.prod volume)
    have h := MeasureTheory.integral_map measurable_swap.aemeasurable haesm
    rw [hmap] at h
    exact h.symm
  obtain ⟨hint_C₁, hC₁_eq⟩ := hswap_int B₁ C₁ hB₁_meas hC₁_meas
    (fun ⟨t, s⟩ ↦ ⟨fun ⟨ht, hs⟩ ↦ ⟨hs, ht⟩, fun ⟨hs, ht⟩ ↦ ⟨ht, hs⟩⟩) hint_B₁
  obtain ⟨hint_C₂, hC₂_eq⟩ := hswap_int B₂ C₂ hB₂_meas hC₂_meas
    (fun ⟨t, s⟩ ↦ ⟨fun ⟨ht, hs⟩ ↦ ⟨hs, ht⟩, fun ⟨hs, ht⟩ ↦ ⟨ht, hs⟩⟩) hint_B₂
  -- Outside `A ∪ B₁ ∪ B₂ ∪ C₁ ∪ C₂`, `g = 0` a.e. (since `{0, 1}` is null in `ℝ`)
  let U : Set (ℝ × ℝ) := A ∪ B₁ ∪ B₂ ∪ C₁ ∪ C₂
  have hg_zero_ae : ∀ᵐ p : ℝ × ℝ ∂volume, p ∉ U → g p = 0 := by
    have h01 : volume ({0, 1} : Set ℝ) = 0 := by
      have heq : ({0, 1} : Set ℝ) = ({0} : Set ℝ) ∪ {1} := rfl
      rw [heq]
      exact measure_union_null volume_singleton volume_singleton
    have hnull1 : volume ({p : ℝ × ℝ | p.1 = 0 ∨ p.1 = 1}) = 0 := by
      have hset : ({p : ℝ × ℝ | p.1 = 0 ∨ p.1 = 1} : Set (ℝ × ℝ)) =
          ({0, 1} : Set ℝ) ×ˢ (univ : Set ℝ) := by
        ext ⟨t, s⟩; simp
      rw [hset]
      change (volume.prod volume) (({0, 1} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0
      rw [Measure.prod_prod, h01, zero_mul]
    have hnull2 : volume ({p : ℝ × ℝ | p.2 = 0 ∨ p.2 = 1}) = 0 := by
      have hset : ({p : ℝ × ℝ | p.2 = 0 ∨ p.2 = 1} : Set (ℝ × ℝ)) =
          (univ : Set ℝ) ×ˢ ({0, 1} : Set ℝ) := by
        ext ⟨t, s⟩; simp
      rw [hset]
      change (volume.prod volume) ((univ : Set ℝ) ×ˢ ({0, 1} : Set ℝ)) = 0
      rw [Measure.prod_prod, h01, mul_zero]
    filter_upwards [compl_mem_ae_iff.mpr hnull1, compl_mem_ae_iff.mpr hnull2] with ⟨t, s⟩ ht01 hs01
    intro hnotU
    have ht_ne0 : t ≠ 0 := fun h ↦ ht01 (Or.inl h)
    have ht_ne1 : t ≠ 1 := fun h ↦ ht01 (Or.inr h)
    have hs_ne0 : s ≠ 0 := fun h ↦ hs01 (Or.inl h)
    have hs_ne1 : s ≠ 1 := fun h ↦ hs01 (Or.inr h)
    have ht_not : t ∉ Icc (0 : ℝ) 1 := by
      intro ht
      have ht_oo : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 ht_ne0.symm, lt_of_le_of_ne ht.2 ht_ne1⟩
      rcases lt_or_gt_of_ne hs_ne0 with hs0 | hs0
      · exact hnotU (Or.inl (Or.inl (Or.inl (Or.inr ⟨ht_oo, hs0⟩))))
      · rcases lt_or_gt_of_ne hs_ne1 with hs1 | hs1
        · exact hnotU (Or.inl (Or.inl (Or.inl (Or.inl ⟨ht_oo, hs0, hs1⟩))))
        · exact hnotU (Or.inl (Or.inl (Or.inr ⟨ht_oo, hs1⟩)))
    have hs_not : s ∉ Icc (0 : ℝ) 1 := by
      intro hs
      have hs_oo : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hs.1 hs_ne0.symm, lt_of_le_of_ne hs.2 hs_ne1⟩
      rcases lt_or_gt_of_ne ht_ne0 with ht0 | ht0
      · exact hnotU (Or.inl (Or.inr ⟨ht0, hs_oo⟩))
      · rcases lt_or_gt_of_ne ht_ne1 with ht1 | ht1
        · exact hnotU (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨ht0, ht1⟩, hs_oo⟩))))
        · exact hnotU (Or.inr ⟨ht1, hs_oo⟩)
    dsimp only [g]
    rw [Set.indicator_of_notMem ht_not, Set.indicator_of_notMem hs_not, sub_self, sq, zero_mul,
      zero_div]
  have hU_meas : MeasurableSet U :=
    (((hA_meas.union hB₁_meas).union hB₂_meas).union hC₁_meas).union hC₂_meas
  have htotal : ∫ p : ℝ × ℝ, g p = ∫ p in U, g p := by
    rw [← integral_indicator hU_meas]
    refine integral_congr_ae ?_
    filter_upwards [hg_zero_ae] with p hp
    by_cases hpU : p ∈ U
    · rw [Set.indicator_of_mem hpU]
    · rw [Set.indicator_of_notMem hpU, hp hpU]
  -- Pairwise disjointness of `A, B₁, B₂, C₁, C₂`
  have hd_AB₁ : Disjoint A B₁ := Set.disjoint_left.mpr fun p hA hB ↦ not_lt.mpr hA.2.1.le hB.2
  have hd_AB₂ : Disjoint (A ∪ B₁) B₂ := Set.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases h1 with hA | hB
    · exact not_lt.mpr hA.2.2.le h2.2
    · exact not_lt.mpr (hB.2.le.trans zero_le_one) h2.2
  have hd_C₁ : Disjoint (A ∪ B₁ ∪ B₂) C₁ := Set.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases h1 with (hA | hB₁) | hB₂
    · exact not_lt.mpr hA.1.1.le h2.1
    · exact not_lt.mpr hB₁.1.1.le h2.1
    · exact not_lt.mpr hB₂.1.1.le h2.1
  have hd_C₂ : Disjoint (A ∪ B₁ ∪ B₂ ∪ C₁) C₂ := Set.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases h1 with ((hA | hB₁) | hB₂) | hC₁
    · exact not_lt.mpr hA.1.2.le h2.1
    · exact not_lt.mpr hB₁.1.2.le h2.1
    · exact not_lt.mpr hB₂.1.2.le h2.1
    · exact not_lt.mpr (hC₁.1.le.trans zero_le_one) h2.1
  have hU_sum : ∫ p in U, g p =
      (∫ p in A, g p) + 2 * ((∫ p in B₁, g p) + (∫ p in B₂, g p)) := by
    dsimp only [U]
    rw [setIntegral_union hd_C₂ hC₂_meas
      (((hint_A.union hint_B₁).union hint_B₂).union hint_C₁) hint_C₂,
      setIntegral_union hd_C₁ hC₁_meas ((hint_A.union hint_B₁).union hint_B₂) hint_C₁,
      setIntegral_union hd_AB₂ hB₂_meas (hint_A.union hint_B₁) hint_B₂,
      setIntegral_union hd_AB₁ hB₁_meas hint_A hint_B₁,
      hC₁_eq, hC₂_eq]
    ring
  have hA_eq : ∫ p in A, g p = 2 * sobolevTriFunctional H φ x := by
    rw [setIntegral_congr_fun hA_meas hg_A]
    refine integral_Ioo_prod_Ioo_symm (fun s t ↦ ?_) hint_int
    dsimp only
    rw [abs_sub_comm s t, show (φ (x s) - φ (x t)) ^ 2 = (φ (x t) - φ (x s)) ^ 2 by ring]
  have hB₁_eq : ∫ p in B₁, g p =
      ∫ t in Ioo (0 : ℝ) 1, (φ (x t)) ^ 2 * ∫ s in Iio (0 : ℝ), ((t - s) ^ (2 - 2 * H))⁻¹ := by
    rw [setIntegral_congr_fun hB₁_meas hg_B₁]
    have hμ_prod : (volume : Measure (ℝ × ℝ)).restrict B₁ =
        (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Iio (0 : ℝ))) :=
      (Measure.prod_restrict (Ioo (0 : ℝ) 1) (Iio (0 : ℝ))).symm
    change ∫ p, (φ (x p.1)) ^ 2 * ((p.1 - p.2) ^ (2 - 2 * H))⁻¹ ∂(volume.restrict B₁) = _
    rw [hμ_prod, MeasureTheory.integral_prod _ (by rwa [← hμ_prod])]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only
    exact integral_const_mul _ _
  have hB₂_eq : ∫ p in B₂, g p =
      ∫ t in Ioo (0 : ℝ) 1, (φ (x t)) ^ 2 * ∫ s in Ioi (1 : ℝ), ((s - t) ^ (2 - 2 * H))⁻¹ := by
    rw [setIntegral_congr_fun hB₂_meas hg_B₂]
    have hμ_prod : (volume : Measure (ℝ × ℝ)).restrict B₂ =
        (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (1 : ℝ))) :=
      (Measure.prod_restrict (Ioo (0 : ℝ) 1) (Ioi (1 : ℝ))).symm
    change ∫ p, (φ (x p.1)) ^ 2 * ((p.2 - p.1) ^ (2 - 2 * H))⁻¹ ∂(volume.restrict B₂) = _
    rw [hμ_prod, MeasureTheory.integral_prod _ (by rwa [← hμ_prod])]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only
    exact integral_const_mul _ _
  have hB_sum_nonneg : 0 ≤ (∫ p in B₁, g p) + (∫ p in B₂, g p) := by
    refine add_nonneg ?_ ?_
    · exact setIntegral_nonneg hB₁_meas fun p _ ↦ by dsimp only [g]; positivity
    · exact setIntegral_nonneg hB₂_meas fun p _ ↦ by dsimp only [g]; positivity
  have hB_sum_le : (∫ p in B₁, g p) + (∫ p in B₂, g p) ≤ M₀ ^ 2 / (H * (1 - 2 * H)) := by
    rw [hB₁_eq, hB₂_eq]
    have hint1 : IntegrableOn
        (fun t : ℝ ↦ (φ (x t)) ^ 2 * ∫ s in Iio (0 : ℝ), ((t - s) ^ (2 - 2 * H))⁻¹)
        (Ioo (0 : ℝ) 1) := by
      have hμ_prod : (volume : Measure (ℝ × ℝ)).restrict B₁ =
          (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Iio (0 : ℝ))) :=
        (Measure.prod_restrict (Ioo (0 : ℝ) 1) (Iio (0 : ℝ))).symm
      have h := (MeasureTheory.Integrable.integral_prod_left
        (f := fun p : ℝ × ℝ ↦ (φ (x p.1)) ^ 2 * ((p.1 - p.2) ^ (2 - 2 * H))⁻¹)
        (by rwa [← hμ_prod]))
      refine h.congr (ae_of_all _ fun t ↦ ?_)
      dsimp only
      exact integral_const_mul _ _
    have hint2 : IntegrableOn
        (fun t : ℝ ↦ (φ (x t)) ^ 2 * ∫ s in Ioi (1 : ℝ), ((s - t) ^ (2 - 2 * H))⁻¹)
        (Ioo (0 : ℝ) 1) := by
      have hμ_prod : (volume : Measure (ℝ × ℝ)).restrict B₂ =
          (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (1 : ℝ))) :=
        (Measure.prod_restrict (Ioo (0 : ℝ) 1) (Ioi (1 : ℝ))).symm
      have h := (MeasureTheory.Integrable.integral_prod_left
        (f := fun p : ℝ × ℝ ↦ (φ (x p.1)) ^ 2 * ((p.2 - p.1) ^ (2 - 2 * H))⁻¹)
        (by rwa [← hμ_prod]))
      refine h.congr (ae_of_all _ fun t ↦ ?_)
      dsimp only
      exact integral_const_mul _ _
    rw [← integral_add hint1 hint2]
    have hadd_eq :
        (fun t : ℝ ↦ (φ (x t)) ^ 2 * (∫ s in Iio (0 : ℝ), ((t - s) ^ (2 - 2 * H))⁻¹) +
          (φ (x t)) ^ 2 * (∫ s in Ioi (1 : ℝ), ((s - t) ^ (2 - 2 * H))⁻¹)) =
        (fun t : ℝ ↦ (φ (x t)) ^ 2 *
          ((∫ s in Iio (0 : ℝ), ((t - s) ^ (2 - 2 * H))⁻¹) +
            (∫ s in Ioi (1 : ℝ), ((s - t) ^ (2 - 2 * H))⁻¹))) := funext fun t ↦ by ring
    rw [hadd_eq]
    exact exterior_boundary_integral_le hH0 hH1 hφ_bdd hmeas
  have hdiff : sobolevVarFunctional H φ x - H * (1 - 2 * H) * sobolevTriFunctional H φ x =
      H * (1 - 2 * H) * ((∫ p in B₁, g p) + (∫ p in B₂, g p)) := by
    rw [sobolevVarFunctional_def]
    change H * (1 - 2 * H) / 2 * (∫ p : ℝ × ℝ, g p) -
      H * (1 - 2 * H) * sobolevTriFunctional H φ x = _
    rw [htotal, hU_sum, hA_eq]
    ring
  rw [hdiff, abs_of_nonneg (mul_nonneg (mul_nonneg hH0.le (by linarith)) hB_sum_nonneg)]
  have hc_pos : 0 < H * (1 - 2 * H) := mul_pos hH0 (by linarith)
  calc H * (1 - 2 * H) * ((∫ p in B₁, g p) + (∫ p in B₂, g p))
      ≤ H * (1 - 2 * H) * (M₀ ^ 2 / (H * (1 - 2 * H))) :=
          mul_le_mul_of_nonneg_left hB_sum_le hc_pos.le
    _ = M₀ ^ 2 := mul_div_cancel₀ _ hc_pos.ne'

end ReductionToJ

end Papers.arxiv_2206_12161
