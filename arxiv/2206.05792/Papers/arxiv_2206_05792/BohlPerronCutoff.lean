module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Berezansky, Elena Braverman,
   "Exponential stability for a system of second and first order delay differential equations",
   arXiv:2206.05792, https://arxiv.org/abs/2206.05792, DOI:
   https://doi.org/10.1016/j.aml.2022.108127. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05792.Defs
public import Papers.arxiv_2206_05792.BohlPerronBound

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hermite Cutoff, Exponential Weight, and Zero-Initial Cutoff Solution (`arXiv:2206.05792`)

Smooth `C¹` Hermite cutoff perturbations, bounded exponential weight functions `expWeight`,
`expWeightDeriv`, `expWeightDeriv2`, and the zero-initial-data cutoff solution construction
(`exists_cutoffSol_of_ge`) used in the proof of Lemma 1.1 (`\label{lemma2.2}`,
`main.tex:216–225`).

## Main declarations & source correspondence
* `expWeight`, `expWeightDeriv`, `expWeightDeriv2`: smooth bounded exponential weight and its
  first two derivatives, with calculus, positivity, and delay-ratio bounds.
* `cutoffF1Const`, `cutoffF2Const`, `exists_cutoffSol_of_ge`: extends a homogeneous solution on
  `[t₁, ∞)` to a zero-initial-data forced solution on `[t₀, ∞)` agreeing on `[t₁ + Δ + 2, ∞)`
  with compactly supported `L^∞` forcing (`main.tex:216–225`).
-/

public section

namespace Papers.arxiv_2206_05792

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Private Algebra, Measure, and Continuity Helpers -/

section PrivateHelpers

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

private lemma abs_add5_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| :=
  (abs_add_le (a + b + c + d) e).trans
    (add_le_add ((abs_add_le (a + b + c) d).trans (add_le_add (abs_add3_le a b c) le_rfl))
      le_rfl)

private lemma ae_imp_of_restrict_Ioi {P Q : ℝ → Prop} {S : Set ℝ} {t₁ : ℝ}
    (hS : MeasurableSet S) (hQ : ∀ t, Q t → t₁ < t)
    (hP : ∀ᵐ t ∂volume.restrict (Ioi t₁), P t) : ∀ᵐ t ∂volume.restrict S, Q t → P t := by
  rw [ae_iff, Measure.restrict_apply' hS]
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi] at hP
  refine measure_mono_null (fun t ⟨hnt, _⟩ ↦ ?_) hP
  have hqt : Q t := by by_contra hq; exact hnt fun h ↦ absurd h hq
  exact ⟨fun hp ↦ hnt fun _ ↦ hp, hQ t hqt⟩

private lemma isLocallyACOnIci_congr {f g : ℝ → ℝ} {a : ℝ} (hf : ODE.IsLocallyACOnIci f a)
    (hfg : ∀ t ≥ a, f t = g t) : ODE.IsLocallyACOnIci g a :=
  fun _ _ hu huv ↦ (hf hu huv).congr fun t ht ↦ hfg t (hu.trans ((uIcc_of_le huv ▸ ht).1))

private lemma isLocallyACOnIci_zero_left {f : ℝ → ℝ} {t₀ a : ℝ} (ht₀a : t₀ ≤ a)
    (hzero : ∀ t ≤ a, f t = 0) (hac : ODE.IsLocallyACOnIci f a) :
    ODE.IsLocallyACOnIci f t₀ := by
  intro p q hp hpq
  let b := max a q; have htb : t₀ ≤ b := ht₀a.trans (le_max_left a q)
  have hab : a ≤ b := le_max_left a q
  let g : ℝ → ℝ := fun s ↦ if s ≤ a then 0 else deriv f s
  have hg_int : IntegrableOn g (Icc t₀ b) volume := by
    have hg2 : IntegrableOn (deriv f) (Icc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
        (hac.intervalIntegrable_deriv le_rfl hab)
    have hae : ∀ᵐ s ∂volume.restrict (Icc a b), s ≠ a := by rw [ae_iff]; simp [measure_singleton]
    rw [(Icc_union_Icc_eq_Icc ht₀a hab).symm]
    refine (integrableOn_zero.congr_fun (fun s hs ↦ by simp [g, hs.2]) measurableSet_Icc).union
      (hg2.congr_fun_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with s hs hne
    simp [g, not_le.mpr (lt_of_le_of_ne hs.1 hne.symm)]
  have hint_eq : ∀ t ∈ Icc t₀ b, f t = f t₀ + ∫ s in t₀..t, g s := fun t ht ↦ by
    rw [hzero t₀ ht₀a, zero_add]
    rcases le_or_gt t a with hta | hat
    · rw [hzero t hta]
      exact Eq.symm (intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs; simp [g, hs.2.trans hta]))
    · have hi_g : IntervalIntegrable g volume t₀ t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hg_int.mono_set (Icc_subset_Icc_right ht.2))
      have hi1 := hi_g.mono_set (by
        rw [uIcc_of_le ht₀a, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hat.le)
      have hi2 := hi_g.mono_set (by
        rw [uIcc_of_le hat.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_left ht₀a)
      have h1 : ∫ s in t₀..a, g s = 0 := intervalIntegral.integral_zero_ae
        (Eventually.of_forall fun s hs ↦ by rw [uIoc_of_le ht₀a] at hs; simp [g, hs.2])
      have hcongr : ∫ s in a..t, g s = ∫ s in a..t, deriv f s :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le hat.le] at hs; simp [g, not_le.mpr hs.1])
      have h2 : ∫ s in a..t, g s = f t - f a :=
        hcongr.trans (hac.integral_deriv_eq_sub le_rfl hat.le)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2, hzero a le_rfl,
        zero_add, sub_zero]
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    htb hg_int).mpr hint_eq).1.mono
    (by rw [uIcc_of_le hpq, uIcc_of_le htb]; exact Icc_subset_Icc hp (le_max_right a q))

private lemma aestronglyMeasurable_deriv_of_locallyAC {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ODE.IsLocallyACOnIci f t₀) :
    AEStronglyMeasurable (deriv f) (volume.restrict (Ici t₀)) := by
  have hunion : Ici t₀ = ⋃ n : ℕ, Icc t₀ (t₀ + n) := by
    ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_ge (t - t₀); ⟨n, ht, by linarith⟩,
      fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [hunion, aestronglyMeasurable_iUnion_iff]; intro n
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t₀ ≤ t₀ + n)).mp
    (hf.intervalIntegrable_deriv le_rfl (by linarith))).aestronglyMeasurable

private lemma aestronglyMeasurable_comp_of_continuous {f h : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf : Continuous f) (hh : AEMeasurable h (volume.restrict (Ici 0))) :
    AEStronglyMeasurable (fun t ↦ f (h t)) (volume.restrict (Ici t₀)) :=
  (hf.measurable.comp_aemeasurable (hh.mono_measure
    (Measure.restrict_mono (Ici_subset_Ici.mpr ht₀) le_rfl))).aestronglyMeasurable

private lemma continuous_open_cover_of_lt {f g : ℝ → ℝ} {a b : ℝ} (hab : b < a)
    (hf : ContinuousOn f (Iio a)) (hg : ContinuousOn g (Ioi b))
    (hmatch : ∀ t, t ∈ Ioo b a → f t = g t) :
    Continuous fun t ↦ if t < a then f t else g t := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  by_cases hta : t < a
  · refine (hf.continuousAt (Iio_mem_nhds hta)).congr ?_
    filter_upwards [Iio_mem_nhds hta] with s hs using by simp [mem_Iio.mp hs]
  · have hbt : b < t := lt_of_lt_of_le hab (not_lt.mp hta)
    refine (hg.continuousAt (Ioi_mem_nhds hbt)).congr ?_
    filter_upwards [Ioi_mem_nhds hbt] with s hs
    by_cases hsa : s < a
    · simp [hsa, hmatch s ⟨mem_Ioi.mp hs, hsa⟩]
    · simp [hsa]

end PrivateHelpers

/-! ### 2. `C¹` Hermite Cutoff and Cutoff Multiplication -/

section HermiteCutoff

private noncomputable def hermiteCutoff (a t : ℝ) : ℝ :=
  if t ≤ a then 0 else if a + 1 ≤ t then 1 else 3 * (t - a) ^ 2 - 2 * (t - a) ^ 3

private noncomputable def hermiteCutoffDeriv (a t : ℝ) : ℝ :=
  if t ≤ a then 0 else if a + 1 ≤ t then 0 else 6 * (t - a) * (1 - (t - a))

private noncomputable def hermiteCutoffDeriv2 (a t : ℝ) : ℝ :=
  if t ≤ a then 0 else if a + 1 ≤ t then 0 else 6 - 12 * (t - a)

private lemma hermiteCutoff_of_le {a t : ℝ} (ht : t ≤ a) : hermiteCutoff a t = 0 := by
  simp [hermiteCutoff, ht]

private lemma hermiteCutoff_of_ge {a t : ℝ} (ht : a + 1 ≤ t) : hermiteCutoff a t = 1 := by
  simp [hermiteCutoff, show ¬ t ≤ a by linarith, ht]

private lemma hermiteCutoffDeriv_of_le {a t : ℝ} (ht : t ≤ a) : hermiteCutoffDeriv a t = 0 := by
  simp [hermiteCutoffDeriv, ht]

private lemma hermiteCutoffDeriv_of_ge {a t : ℝ} (ht : a + 1 ≤ t) :
    hermiteCutoffDeriv a t = 0 := by
  simp [hermiteCutoffDeriv, show ¬ t ≤ a by linarith, ht]

private lemma hermiteCutoff_bounds (a t : ℝ) :
    0 ≤ hermiteCutoff a t ∧ hermiteCutoff a t ≤ 1 ∧
    |hermiteCutoffDeriv a t| ≤ 3 ∧ |hermiteCutoffDeriv2 a t| ≤ 6 := by
  by_cases h1 : t ≤ a
  · simp [hermiteCutoff, hermiteCutoffDeriv, hermiteCutoffDeriv2, h1]
  · by_cases h2 : a + 1 ≤ t
    · simp [hermiteCutoff, hermiteCutoffDeriv, hermiteCutoffDeriv2, h1, h2]
    · have hgt : 0 < t - a := by linarith
      have hlt : t - a < 1 := by linarith
      simp only [hermiteCutoff, hermiteCutoffDeriv, hermiteCutoffDeriv2, h1, h2, ↓reduceIte]
      refine ⟨by nlinarith [sq_nonneg (t - a), sq_nonneg (1 - (t - a))],
        by nlinarith [sq_nonneg (t - a), sq_nonneg (1 - (t - a))],
        abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma hasDerivAt_hermiteCutoff (a t : ℝ) :
    HasDerivAt (hermiteCutoff a) (hermiteCutoffDeriv a t) t := by
  let P : ℝ → ℝ := fun s ↦ 3 * (s - a) ^ 2 - 2 * (s - a) ^ 3
  have hP : ∀ s, HasDerivAt P (6 * (s - a) * (1 - (s - a))) s := fun s ↦ by
    have hs := (hasDerivAt_id s).sub_const a
    exact (((hs.pow 2).const_mul 3).sub ((hs.pow 3).const_mul 2)).congr_deriv (by dsimp; ring)
  rcases lt_trichotomy t a with hlt | rfl | hgt
  · rw [hermiteCutoffDeriv_of_le hlt.le]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs using hermiteCutoff_of_le (mem_Iio.mp hs).le
  · rw [hermiteCutoffDeriv_of_le le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici]
    refine HasDerivWithinAt.union
      ((hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr (fun _ hs ↦ hermiteCutoff_of_le hs)
        (hermiteCutoff_of_le le_rfl)) ?_
    refine (by simpa using (hP t).hasDerivWithinAt :
        HasDerivWithinAt P 0 (Ici t) t).congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.mpr ?_) (by simp [P, hermiteCutoff])
    filter_upwards [Iio_mem_nhds (by linarith : t < t + 1)] with s hs hge
    rcases eq_or_lt_of_le hge with rfl | hs_gt
    · simp [P, hermiteCutoff]
    · simp [hermiteCutoff, P, not_le.mpr hs_gt, not_le.mpr (mem_Iio.mp hs)]
  · rcases lt_trichotomy t (a + 1) with hlt1 | rfl | hgt1
    · simp only [hermiteCutoffDeriv, not_le.mpr hgt, not_le.mpr hlt1, ↓reduceIte]
      refine (hP t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt hlt1] with s hs
      simp [hermiteCutoff, P, not_le.mpr hs.1, not_le.mpr hs.2]
    · rw [hermiteCutoffDeriv_of_ge le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici]
      refine HasDerivWithinAt.union ?_
        ((hasDerivWithinAt_const (a + 1) (Ici (a + 1)) (1 : ℝ)).congr
          (fun _ hs ↦ hermiteCutoff_of_ge hs) (hermiteCutoff_of_ge le_rfl))
      refine (by simpa using (hP (a + 1)).hasDerivWithinAt :
        HasDerivWithinAt P 0 (Iic (a + 1)) (a + 1)).congr_of_eventuallyEq
        (eventually_nhdsWithin_iff.mpr ?_)
        (by simp [P, hermiteCutoff, show ¬ (a + 1 ≤ a) by linarith]; norm_num)
      filter_upwards [Ioi_mem_nhds (by linarith : a < a + 1)] with s hs hle
      rcases eq_or_lt_of_le hle with rfl | hs_lt
      · simp [P, hermiteCutoff, show ¬ (a + 1 ≤ a) by linarith]; norm_num
      · simp [hermiteCutoff, P, not_le.mpr (mem_Ioi.mp hs), not_le.mpr hs_lt]
    · rw [hermiteCutoffDeriv_of_ge hgt1.le]
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt1] with s hs using hermiteCutoff_of_ge (mem_Ioi.mp hs).le

private lemma continuous_hermiteCutoff (a : ℝ) : Continuous (hermiteCutoff a) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_hermiteCutoff a t).continuousAt

private lemma continuous_hermiteCutoffDeriv (a : ℝ) : Continuous (hermiteCutoffDeriv a) := by
  have h1 : Continuous fun t : ℝ ↦ if t ≤ a then (0 : ℝ) else 6 * (t - a) * (1 - (t - a)) :=
    Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const
      (fun _ h ↦ by simp [h])
  have h2 : Continuous fun t : ℝ ↦
      if a + 1 ≤ t then (0 : ℝ) else if t ≤ a then 0 else 6 * (t - a) * (1 - (t - a)) :=
    Continuous.if_le continuous_const h1 continuous_const continuous_id
      (fun _ h ↦ by split_ifs <;> [rfl; (rw [← h]; ring)])
  refine h2.congr fun t ↦ ?_
  by_cases hta : t ≤ a
  · simp [hermiteCutoffDeriv, hta, show ¬ a + 1 ≤ t by linarith]
  · by_cases hat : a + 1 ≤ t <;> simp [hermiteCutoffDeriv, hta, hat]

private lemma hasDerivAt_hermiteCutoffDeriv (a : ℝ) :
    ∀ t ∈ univ \ ({a, a + 1} : Set ℝ),
      HasDerivAt (hermiteCutoffDeriv a) (hermiteCutoffDeriv2 a t) t := by
  rintro t ⟨_, hne⟩
  have hne1 : t ≠ a := fun h ↦ hne (by simp [h])
  have hne2 : t ≠ a + 1 := fun h ↦ hne (by simp [h])
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · simp only [hermiteCutoffDeriv2, hlt.le, ↓reduceIte]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs using hermiteCutoffDeriv_of_le (mem_Iio.mp hs).le
  · rcases lt_or_gt_of_ne hne2 with hlt1 | hgt1
    · simp only [hermiteCutoffDeriv2, not_le.mpr hgt, not_le.mpr hlt1, ↓reduceIte]
      have hs := (hasDerivAt_id t).sub_const a
      refine (((hs.const_mul 6).mul (hs.const_sub 1)).congr_deriv
        (by dsimp; ring)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt hlt1] with s hs
      simp [hermiteCutoffDeriv, not_le.mpr hs.1, not_le.mpr hs.2]
    · simp only [hermiteCutoffDeriv2, not_le.mpr hgt, hgt1.le, ↓reduceIte]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt1] with s hs using hermiteCutoffDeriv_of_ge (mem_Ioi.mp hs).le

private lemma isLocallyACOnIci_hermiteCutoff (a b : ℝ) :
    ODE.IsLocallyACOnIci (hermiteCutoff a) b :=
  ODE.isLocallyACOnIci_of_hasDerivAt_off_countable (continuous_hermiteCutoff a).continuousOn
    Set.countable_empty (fun t _ ↦ hasDerivAt_hermiteCutoff a t)
    ((continuous_hermiteCutoffDeriv a).locallyIntegrable.locallyIntegrableOn (Ici b))

private lemma isLocallyACOnIci_hermiteCutoffDeriv (a b : ℝ) :
    ODE.IsLocallyACOnIci (hermiteCutoffDeriv a) b := by
  refine ODE.isLocallyACOnIci_of_hasDerivAt_off_countable
    (continuous_hermiteCutoffDeriv a).continuousOn ((Set.countable_singleton _).insert _)
    (fun t ⟨_, hts⟩ ↦ hasDerivAt_hermiteCutoffDeriv a t ⟨trivial, hts⟩) ?_
  have hm : Measurable (hermiteCutoffDeriv2 a) := Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Ici measurable_const (by fun_prop))
  exact (memLp_top_of_bound (μ := volume) hm.aestronglyMeasurable 6
    (Eventually.of_forall fun t ↦ (hermiteCutoff_bounds a t).2.2.2)).locallyIntegrable le_top
      |>.locallyIntegrableOn (Ici b)

private noncomputable def cutoffZeroMul (a : ℝ) (η f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < a then 0 else η t * f t

private lemma cutoffZeroMul_of_le {a : ℝ} {η f : ℝ → ℝ} (hη : ∀ s ≤ a, η s = 0)
    {t : ℝ} (ht : t ≤ a) : cutoffZeroMul a η f t = 0 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [cutoffZeroMul, hη t le_rfl]
  · simp [cutoffZeroMul, hlt]

private lemma cutoffZeroMul_of_ge {a : ℝ} {η f : ℝ → ℝ} {t : ℝ} (ht : a ≤ t) :
    cutoffZeroMul a η f t = η t * f t := by
  simp [cutoffZeroMul, not_lt.mpr ht]

private lemma cutoffZeroMul_eq {a : ℝ} {η f : ℝ → ℝ} (hη : ∀ s ≤ a, η s = 0) (t : ℝ) :
    cutoffZeroMul a η f t = η t * f t := by
  by_cases hta : t < a
  · simp [cutoffZeroMul, hta, hη t hta.le]
  · simp [cutoffZeroMul, hta]

private lemma continuous_cutoffZeroMul {a t₁ : ℝ} (ht₁a : t₁ < a) {η f : ℝ → ℝ}
    (hη_cont : Continuous η) (hη_le : ∀ s ≤ a, η s = 0) (hf_cont : ContinuousOn f (Ici t₁)) :
    Continuous (cutoffZeroMul a η f) :=
  continuous_open_cover_of_lt ht₁a continuousOn_const
    (hη_cont.continuousOn.mul (hf_cont.mono fun _ ht ↦ ht.le))
    (fun t ht ↦ by simp [hη_le t ht.2.le])

private lemma isLocallyACOnIci_cutoffZeroMul {t₀ t₁ a : ℝ} (ht₀a : t₀ ≤ a) (ht₁a : t₁ ≤ a)
    {η f : ℝ → ℝ} (hη_lac : ODE.IsLocallyACOnIci η a) (hη_le : ∀ s ≤ a, η s = 0)
    (hf_lac : ODE.IsLocallyACOnIci f t₁) :
    ODE.IsLocallyACOnIci (cutoffZeroMul a η f) t₀ :=
  isLocallyACOnIci_zero_left ht₀a (fun _ ht ↦ cutoffZeroMul_of_le hη_le ht)
    (isLocallyACOnIci_congr (hη_lac.mul (hf_lac.mono ht₁a))
      fun _ ht ↦ (cutoffZeroMul_of_ge ht).symm)

end HermiteCutoff

/-! ### 3. Bounded Exponential Weight Function -/

section ExponentialWeight

/-- Bounded exponential weight `exp(μ(t - t₁)) / (1 + ε exp(μ(t - t₁)))`. -/
noncomputable def expWeight (t₁ μ ε t : ℝ) : ℝ :=
  Real.exp (μ * (t - t₁)) / (1 + ε * Real.exp (μ * (t - t₁)))

/-- Definitional unfolding of `expWeight` as a function. -/
theorem expWeight_def (t₁ μ ε : ℝ) :
    expWeight t₁ μ ε =
      fun t ↦ Real.exp (μ * (t - t₁)) / (1 + ε * Real.exp (μ * (t - t₁))) := by rfl

/-- Pointwise evaluation of `expWeight`. -/
@[simp]
theorem expWeight_apply (t₁ μ ε t : ℝ) :
    expWeight t₁ μ ε t =
      Real.exp (μ * (t - t₁)) / (1 + ε * Real.exp (μ * (t - t₁))) := by rfl

/-- First derivative of `expWeight t₁ μ ε`. -/
noncomputable def expWeightDeriv (t₁ μ ε t : ℝ) : ℝ :=
  μ * Real.exp (μ * (t - t₁)) / (1 + ε * Real.exp (μ * (t - t₁))) ^ 2

/-- Definitional unfolding of `expWeightDeriv` as a function. -/
theorem expWeightDeriv_def (t₁ μ ε : ℝ) :
    expWeightDeriv t₁ μ ε =
      fun t ↦ μ * Real.exp (μ * (t - t₁)) / (1 + ε * Real.exp (μ * (t - t₁))) ^ 2 := by rfl

/-- Pointwise evaluation of `expWeightDeriv`. -/
@[simp]
theorem expWeightDeriv_apply (t₁ μ ε t : ℝ) :
    expWeightDeriv t₁ μ ε t =
      μ * Real.exp (μ * (t - t₁)) / (1 + ε * Real.exp (μ * (t - t₁))) ^ 2 := by rfl

/-- Second derivative of `expWeight t₁ μ ε`. -/
noncomputable def expWeightDeriv2 (t₁ μ ε t : ℝ) : ℝ :=
  μ ^ 2 * expWeight t₁ μ ε t * (1 - ε * Real.exp (μ * (t - t₁))) /
    (1 + ε * Real.exp (μ * (t - t₁))) ^ 2

/-- Definitional unfolding of `expWeightDeriv2` as a function. -/
theorem expWeightDeriv2_def (t₁ μ ε : ℝ) :
    expWeightDeriv2 t₁ μ ε = fun t ↦
      μ ^ 2 * expWeight t₁ μ ε t * (1 - ε * Real.exp (μ * (t - t₁))) /
        (1 + ε * Real.exp (μ * (t - t₁))) ^ 2 := by rfl

/-- Pointwise evaluation of `expWeightDeriv2`. -/
@[simp]
theorem expWeightDeriv2_apply (t₁ μ ε t : ℝ) :
    expWeightDeriv2 t₁ μ ε t =
      μ ^ 2 * (Real.exp (μ * (t - t₁)) / (1 + ε * Real.exp (μ * (t - t₁)))) *
        (1 - ε * Real.exp (μ * (t - t₁))) /
        (1 + ε * Real.exp (μ * (t - t₁))) ^ 2 := by rfl

private lemma hasDerivAt_exp_sub (t₁ μ t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (μ * (s - t₁))) (μ * Real.exp (μ * (t - t₁))) t := by
  simpa [mul_comm] using (((hasDerivAt_id t).sub_const t₁).const_mul μ).exp

/-- Strict positivity of `expWeight t₁ μ ε t` when `0 < ε`. -/
theorem expWeight_pos {ε : ℝ} (hε : 0 < ε) (t₁ μ t : ℝ) : 0 < expWeight t₁ μ ε t := by
  rw [expWeight_apply]; positivity

private lemma expWeight_denom_gt_one {ε : ℝ} (hε : 0 < ε) (t₁ μ t : ℝ) :
    1 < 1 + ε * Real.exp (μ * (t - t₁)) := by
  linarith [show 0 < ε * Real.exp (μ * (t - t₁)) by positivity]

/-- Global uniform upper bound `expWeight t₁ μ ε t ≤ 1 / ε`. -/
theorem expWeight_le_inv {ε : ℝ} (hε : 0 < ε) (t₁ μ t : ℝ) :
    expWeight t₁ μ ε t ≤ 1 / ε := by
  rw [expWeight_apply, div_le_div_iff₀ (by positivity) hε]
  nlinarith [Real.exp_pos (μ * (t - t₁))]

/-- Pointwise comparison `expWeight t₁ μ ε t ≤ exp(μ(t - t₁))`. -/
theorem expWeight_le_exp {ε : ℝ} (hε : 0 < ε) (t₁ μ t : ℝ) :
    expWeight t₁ μ ε t ≤ Real.exp (μ * (t - t₁)) := by
  rw [expWeight_apply]
  exact div_le_self (Real.exp_nonneg _) (expWeight_denom_gt_one hε t₁ μ t).le

/-- Differentiability of `expWeight t₁ μ ε` with derivative `expWeightDeriv t₁ μ ε`. -/
theorem hasDerivAt_expWeight {ε : ℝ} (hε : 0 < ε) (t₁ μ t : ℝ) :
    HasDerivAt (expWeight t₁ μ ε) (expWeightDeriv t₁ μ ε t) t := by
  have hE := hasDerivAt_exp_sub t₁ μ t
  have hne : 1 + ε * Real.exp (μ * (t - t₁)) ≠ 0 :=
    (zero_lt_one.trans (expWeight_denom_gt_one hε t₁ μ t)).ne'
  rw [expWeight_def]
  refine (hE.div ((hE.const_mul ε).const_add 1) hne).congr_deriv ?_
  rw [expWeightDeriv_apply]; field_simp [hne]; ring

/-- Differentiability of `expWeightDeriv t₁ μ ε` with derivative `expWeightDeriv2 t₁ μ ε`. -/
theorem hasDerivAt_expWeightDeriv {ε : ℝ} (hε : 0 < ε) (t₁ μ t : ℝ) :
    HasDerivAt (expWeightDeriv t₁ μ ε) (expWeightDeriv2 t₁ μ ε t) t := by
  have hE := hasDerivAt_exp_sub t₁ μ t
  have hne1 : 1 + ε * Real.exp (μ * (t - t₁)) ≠ 0 :=
    (zero_lt_one.trans (expWeight_denom_gt_one hε t₁ μ t)).ne'
  have hne : (1 + ε * Real.exp (μ * (t - t₁))) ^ 2 ≠ 0 := pow_ne_zero 2 hne1
  rw [expWeightDeriv_def]
  refine ((hE.const_mul μ).div (((hE.const_mul ε).const_add 1).pow 2) hne).congr_deriv ?_
  rw [expWeightDeriv2_apply]; dsimp; field_simp [hne1, hne]; ring

/-- Continuity of `expWeight t₁ μ ε`. -/
theorem continuous_expWeight {ε : ℝ} (hε : 0 < ε) (t₁ μ : ℝ) :
    Continuous (expWeight t₁ μ ε) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_expWeight hε t₁ μ t).continuousAt

/-- Continuity of `expWeightDeriv t₁ μ ε`. -/
theorem continuous_expWeightDeriv {ε : ℝ} (hε : 0 < ε) (t₁ μ : ℝ) :
    Continuous (expWeightDeriv t₁ μ ε) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_expWeightDeriv hε t₁ μ t).continuousAt

/-- Continuity of `expWeightDeriv2 t₁ μ ε`. -/
theorem continuous_expWeightDeriv2 {ε : ℝ} (hε : 0 < ε) (t₁ μ : ℝ) :
    Continuous (expWeightDeriv2 t₁ μ ε) := by
  rw [expWeightDeriv2_def]
  exact Continuous.div ((continuous_const.mul (continuous_expWeight hε t₁ μ)).mul (by fun_prop))
    (Continuous.pow (by fun_prop) 2)
    (fun t ↦ pow_ne_zero 2 (zero_lt_one.trans (expWeight_denom_gt_one hε t₁ μ t)).ne')

/-- Relative bounds `0 ≤ w' ≤ μ w` and `|w''| ≤ μ² w` for `expWeight`. -/
theorem expWeightDeriv_bounds {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (t₁ t : ℝ) :
    0 ≤ expWeightDeriv t₁ μ ε t ∧
    expWeightDeriv t₁ μ ε t ≤ μ * expWeight t₁ μ ε t ∧
    |expWeightDeriv2 t₁ μ ε t| ≤ μ ^ 2 * expWeight t₁ μ ε t := by
  have hD := expWeight_denom_gt_one hε t₁ μ t
  have hne : 1 + ε * Real.exp (μ * (t - t₁)) ≠ 0 := (zero_lt_one.trans hD).ne'
  have hE := Real.exp_pos (μ * (t - t₁)); have hw := expWeight_pos hε t₁ μ t
  refine ⟨by rw [expWeightDeriv_apply]; positivity, ?_, ?_⟩
  · rw [expWeightDeriv_apply, expWeight_apply]
    rw [show μ * Real.exp (μ * (t - t₁)) / (1 + ε * Real.exp (μ * (t - t₁))) ^ 2 =
        (μ * (Real.exp (μ * (t - t₁)) / (1 + ε * Real.exp (μ * (t - t₁))))) /
          (1 + ε * Real.exp (μ * (t - t₁))) by field_simp [hne]]
    exact div_le_self (by positivity) hD.le
  · dsimp [expWeightDeriv2]
    have hnum : |1 - ε * Real.exp (μ * (t - t₁))| ≤ (1 + ε * Real.exp (μ * (t - t₁))) ^ 2 := by
      rw [abs_le]; have h1 : 1 ≤ 1 + ε * Real.exp (μ * (t - t₁)) := hD.le
      constructor <;> nlinarith [mul_pos hε hE]
    rw [abs_div, abs_of_pos (show 0 < (1 + ε * Real.exp (μ * (t - t₁))) ^ 2 by positivity),
      abs_mul, abs_mul, abs_of_nonneg (sq_nonneg μ), abs_of_pos hw]
    exact div_le_of_le_mul₀ (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hnum (by positivity))

/-- Delay-ratio estimate `1 ≤ w(t) / w(h) ≤ exp(μ Δ)` whenever `0 ≤ t - h ≤ Δ`. -/
theorem expWeight_ratio_bounds {μ ε Δ h t : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hht : h ≤ t) (htΔ : t - h ≤ Δ) (t₁ : ℝ) :
    1 ≤ expWeight t₁ μ ε t / expWeight t₁ μ ε h ∧
    expWeight t₁ μ ε t / expWeight t₁ μ ε h ≤ Real.exp (μ * Δ) := by
  have hwh := expWeight_pos hε t₁ μ h
  have hE_le : Real.exp (μ * (h - t₁)) ≤ Real.exp (μ * (t - t₁)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hμ.le)
  constructor
  · rw [one_le_div hwh, expWeight_apply, expWeight_apply, div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [Real.exp_pos (μ * (h - t₁)), Real.exp_pos (μ * (t - t₁)),
      expWeight_denom_gt_one hε t₁ μ h, expWeight_denom_gt_one hε t₁ μ t]
  · rw [expWeight_apply, expWeight_apply]
    have hexp : Real.exp (μ * (t - t₁)) / Real.exp (μ * (h - t₁)) = Real.exp (μ * (t - h)) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hne_h := (zero_lt_one.trans (expWeight_denom_gt_one hε t₁ μ h)).ne'
    have hne_t := (zero_lt_one.trans (expWeight_denom_gt_one hε t₁ μ t)).ne'
    have hEh := (Real.exp_pos (μ * (h - t₁))).ne'
    rw [show Real.exp (μ * (t - t₁)) / (1 + ε * Real.exp (μ * (t - t₁))) /
        (Real.exp (μ * (h - t₁)) / (1 + ε * Real.exp (μ * (h - t₁)))) =
        Real.exp (μ * (t - h)) *
          ((1 + ε * Real.exp (μ * (h - t₁))) / (1 + ε * Real.exp (μ * (t - t₁)))) by
      field_simp [hne_h, hne_t, hEh]; rw [← hexp]; field_simp [hEh]]
    have hfrac : (1 + ε * Real.exp (μ * (h - t₁))) / (1 + ε * Real.exp (μ * (t - t₁))) ≤ 1 :=
      div_le_one_of_le₀ (by nlinarith [hE_le]) (by positivity)
    exact (mul_le_mul_of_nonneg_left hfrac (Real.exp_nonneg _)).trans
      (by rw [mul_one]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htΔ hμ.le))

/-- Local absolute continuity of `expWeight t₁ μ ε` on `[b, ∞)`. -/
theorem isLocallyACOnIci_expWeight {ε : ℝ} (hε : 0 < ε) (t₁ μ b : ℝ) :
    ODE.IsLocallyACOnIci (expWeight t₁ μ ε) b :=
  ODE.isLocallyACOnIci_of_hasDerivAt_off_countable (continuous_expWeight hε t₁ μ).continuousOn
    Set.countable_empty (fun t _ ↦ hasDerivAt_expWeight hε t₁ μ t)
    ((continuous_expWeightDeriv hε t₁ μ).locallyIntegrable.locallyIntegrableOn (Ici b))

/-- Local absolute continuity of `expWeightDeriv t₁ μ ε` on `[b, ∞)`. -/
theorem isLocallyACOnIci_expWeightDeriv {ε : ℝ} (hε : 0 < ε) (t₁ μ b : ℝ) :
    ODE.IsLocallyACOnIci (expWeightDeriv t₁ μ ε) b :=
  ODE.isLocallyACOnIci_of_hasDerivAt_off_countable
    (continuous_expWeightDeriv hε t₁ μ).continuousOn Set.countable_empty
    (fun t _ ↦ hasDerivAt_expWeightDeriv hε t₁ μ t)
    ((continuous_expWeightDeriv2 hε t₁ μ).locallyIntegrable.locallyIntegrableOn (Ici b))

end ExponentialWeight

/-! ### 4. Zero-Initial-Data Cutoff Solution for `t₁ ≥ t₀` -/

section CutoffSolution

/-- Uniform `L^∞` bound factor for the first forcing component `f₁₀` of the cutoff solution. -/
noncomputable def cutoffF1Const (eq : CoupledDelayEq) : ℝ :=
  (12 + 5 * essSupOn (Ici 0) eq.a₁ + 2 * essSupOn (Ici 0) eq.a₂ +
    2 * essSupOn (Ici 0) eq.a₃) * gronwallFactorBP eq (2 * eq.maxDelay + 2)

/-- Definitional unfolding of `cutoffF1Const`. -/
theorem cutoffF1Const_def (eq : CoupledDelayEq) :
    cutoffF1Const eq =
      (12 + 5 * essSupOn (Ici 0) eq.a₁ + 2 * essSupOn (Ici 0) eq.a₂ +
        2 * essSupOn (Ici 0) eq.a₃) * gronwallFactorBP eq (2 * eq.maxDelay + 2) := by rfl

/-- Uniform `L^∞` bound factor for the second forcing component `f₂₀` of the cutoff solution. -/
noncomputable def cutoffF2Const (eq : CoupledDelayEq) : ℝ :=
  (3 + 2 * essSupOn (Ici 0) eq.b₁ + 2 * essSupOn (Ici 0) eq.b₂) *
    gronwallFactorBP eq (2 * eq.maxDelay + 2)

/-- Definitional unfolding of `cutoffF2Const`. -/
theorem cutoffF2Const_def (eq : CoupledDelayEq) :
    cutoffF2Const eq =
      (3 + 2 * essSupOn (Ici 0) eq.b₁ + 2 * essSupOn (Ici 0) eq.b₂) *
        gronwallFactorBP eq (2 * eq.maxDelay + 2) := by rfl

/-- Nonnegativity of `cutoffF1Const eq` for any admissible system. -/
theorem cutoffF1Const_nonneg {eq : CoupledDelayEq} (heq : eq.IsAdmissible) :
    0 ≤ cutoffF1Const eq := by
  have hgr := gronwallFactorBP_nonneg eq
    (by linarith [heq.maxDelay_nonneg] : 0 ≤ 2 * eq.maxDelay + 2)
  have ha1 := essSupOn_nonneg (Ici 0) eq.a₁; have ha2 := essSupOn_nonneg (Ici 0) eq.a₂
  have ha3 := essSupOn_nonneg (Ici 0) eq.a₃
  rw [cutoffF1Const_def]; exact mul_nonneg (by linarith) hgr

/-- Nonnegativity of `cutoffF2Const eq` for any admissible system. -/
theorem cutoffF2Const_nonneg {eq : CoupledDelayEq} (heq : eq.IsAdmissible) :
    0 ≤ cutoffF2Const eq := by
  have hgr := gronwallFactorBP_nonneg eq
    (by linarith [heq.maxDelay_nonneg] : 0 ≤ 2 * eq.maxDelay + 2)
  have hb1 := essSupOn_nonneg (Ici 0) eq.b₁; have hb2 := essSupOn_nonneg (Ici 0) eq.b₂
  rw [cutoffF2Const_def]; exact mul_nonneg (by linarith) hgr

/-- Hermite cutoff construction extending a homogeneous solution `(x, u)` on `[t₁, ∞)` (`t₁ ≥ t₀`)
to a zero-initial-data forced solution `(x₀, u₀)` on `[t₀, ∞)` agreeing with `(x, u)` on
`[t₁ + Δ + 2, ∞)` and having forcing `(f₁₀, f₂₀)` supported in
`(t₁ + Δ + 1, t₁ + 2 * Δ + 2]`. -/
theorem exists_cutoffSol_of_ge {eq : CoupledDelayEq} (heq : eq.IsAdmissible)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀t₁ : t₀ ≤ t₁) {φ₁ φ₂ ψ x u : ℝ → ℝ}
    (hinit : IsAdmissibleInitial t₁ eq.maxDelay φ₁ φ₂ ψ)
    (hsol : IsCoupledDelaySol eq t₁ φ₁ φ₂ ψ 0 0 x u) :
    let Δ := eq.maxDelay
    ∃ x₀ v₀ u₀ f₁₀ f₂₀ : ℝ → ℝ,
      IsCoupledDelaySol eq t₀ 0 0 0 f₁₀ f₂₀ x₀ u₀ ∧
      IsAdmissibleForcing t₀ f₁₀ f₂₀ ∧ vel 0 t₀ x₀ = v₀ ∧
      (∀ t > t₀, HasDerivAt x₀ (v₀ t) t) ∧ Continuous x₀ ∧ Continuous v₀ ∧ Continuous u₀ ∧
      (∀ t ≥ t₁ + Δ + 2, x₀ t = x t ∧ u₀ t = u t) ∧
      (∀ t, t ∉ Ioc (t₁ + Δ + 1) (t₁ + 2 * Δ + 2) → f₁₀ t = 0 ∧ f₂₀ t = 0) ∧
      essSupOn (Ici t₀) f₁₀ ≤ cutoffF1Const eq * initSupNorm t₁ Δ φ₁ φ₂ ψ ∧
      essSupOn (Ici t₀) f₂₀ ≤ cutoffF2Const eq * initSupNorm t₁ Δ φ₁ φ₂ ψ := by
  intro Δ; have hΔ : 0 ≤ Δ := heq.maxDelay_nonneg
  let a : ℝ := t₁ + Δ + 1; have ht₁a : t₁ < a := by dsimp [a]; linarith
  have ht₀a : t₀ < a := ht₀t₁.trans_lt ht₁a
  let η := hermiteCutoff a; let η' := hermiteCutoffDeriv a; let η'' := hermiteCutoffDeriv2 a
  let v := vel φ₂ t₁ x
  have hη_le : ∀ s ≤ a, η s = 0 := fun _ hs ↦ hermiteCutoff_of_le hs
  have hη'_le : ∀ s ≤ a, η' s = 0 := fun _ hs ↦ hermiteCutoffDeriv_of_le hs
  let x₀ := cutoffZeroMul a η x; let u₀ := cutoffZeroMul a η u
  let v₀ : ℝ → ℝ := fun t ↦ cutoffZeroMul a η' x t + cutoffZeroMul a η v t
  have hx₀_le : ∀ t ≤ a, x₀ t = 0 := fun _ ht ↦ cutoffZeroMul_of_le hη_le ht
  have hu₀_le : ∀ t ≤ a, u₀ t = 0 := fun _ ht ↦ cutoffZeroMul_of_le hη_le ht
  have hv₀_le : ∀ t ≤ a, v₀ t = 0 := fun t ht ↦ by
    simp [v₀, cutoffZeroMul_of_le hη'_le ht, cutoffZeroMul_of_le hη_le ht]
  have hx₀_eq : ∀ t, x₀ t = η t * x t := cutoffZeroMul_eq hη_le
  have hv₀_eq : ∀ t, v₀ t = η' t * x t + η t * v t := fun t ↦ by
    simp [v₀, cutoffZeroMul_eq hη'_le, cutoffZeroMul_eq hη_le]
  have hu₀_eq : ∀ t, u₀ t = η t * u t := cutoffZeroMul_eq hη_le
  have hx₀_cont :=
    continuous_cutoffZeroMul ht₁a (continuous_hermiteCutoff a) hη_le hsol.continuousOn_x
  have hu₀_cont :=
    continuous_cutoffZeroMul ht₁a (continuous_hermiteCutoff a) hη_le hsol.continuousOn_u
  have hv₀_cont : Continuous v₀ :=
    (continuous_cutoffZeroMul ht₁a (continuous_hermiteCutoffDeriv a) hη'_le
      hsol.continuousOn_x).add
    (continuous_cutoffZeroMul ht₁a (continuous_hermiteCutoff a) hη_le hsol.continuousOn_vel)
  have hx₀_lac := isLocallyACOnIci_cutoffZeroMul ht₀a.le ht₁a.le
    (isLocallyACOnIci_hermiteCutoff a a) hη_le hsol.locallyAC_x
  have hu₀_lac := isLocallyACOnIci_cutoffZeroMul ht₀a.le ht₁a.le
    (isLocallyACOnIci_hermiteCutoff a a) hη_le hsol.locallyAC_u
  have hv₀_lac : ODE.IsLocallyACOnIci v₀ t₀ :=
    (isLocallyACOnIci_cutoffZeroMul ht₀a.le ht₁a.le (isLocallyACOnIci_hermiteCutoffDeriv a a)
      hη'_le hsol.locallyAC_x).add (isLocallyACOnIci_cutoffZeroMul ht₀a.le ht₁a.le
      (isLocallyACOnIci_hermiteCutoff a a) hη_le hsol.locallyAC_vel)
  have hx₀_deriv : ∀ t > t₀, HasDerivAt x₀ (v₀ t) t := fun t _ ↦ by
    rcases lt_or_ge t a with hta | hat
    · rw [hv₀_le t hta.le]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hta] with s hs using hx₀_le s (mem_Iio.mp hs).le
    · have hmul :=
        (hasDerivAt_hermiteCutoff a t).mul (hsol.hasDerivAt_x_of_gt (ht₁a.trans_le hat))
      exact (hmul.congr_of_eventuallyEq (Eventually.of_forall hx₀_eq)).congr_deriv
        (hv₀_eq t).symm
  have hvel₀ : vel 0 t₀ x₀ = v₀ := by
    ext t; rcases le_or_gt t t₀ with hle | hlt
    · simp [vel_apply_of_le _ _ hle, hv₀_le t (hle.trans ht₀a.le)]
    · rw [vel_eq_deriv_of_gt _ _ hlt, (hx₀_deriv t hlt).deriv]
  let J : Set ℝ := Ioc a (a + Δ + 1)
  let f₁₀ : ℝ → ℝ := J.indicator fun t ↦
    deriv v₀ t + eq.a₁ t * v₀ (eq.h₁ t) + eq.a₂ t * x₀ (eq.h₂ t) + eq.a₃ t * u₀ (eq.h₃ t)
  let f₂₀ : ℝ → ℝ := J.indicator fun t ↦
    deriv u₀ t + eq.b₁ t * u₀ (eq.g₁ t) + eq.b₂ t * x₀ (eq.g₂ t)
  have hnea_ioi : ∀ᵐ t ∂volume.restrict (Ioi t₀), t ≠ a := by rw [ae_iff]; simp [measure_singleton]
  have hmeas_sub : volume.restrict (Ioi t₀) ≤ volume.restrict (Ici t₀) :=
    Measure.restrict_mono Ioi_subset_Ici_self le_rfl
  have hsol₀ : IsCoupledDelaySol eq t₀ 0 0 0 f₁₀ f₂₀ x₀ u₀ := by
    refine (isCoupledDelaySol_iff ..).mpr
      ⟨fun t ht ↦ hx₀_le t (ht.trans ht₀a.le), fun t ht ↦ hu₀_le t (ht.trans ht₀a.le),
       hx₀_lac, by rw [hvel₀]; exact hv₀_lac, hu₀_lac, ?_, ?_, ?_⟩
    · intro t ht; rw [hvel₀]
      rcases eq_or_lt_of_le ht with rfl | hlt
      · refine ((hasDerivWithinAt_const t₀ (Ici t₀) (0 : ℝ)).congr_of_eventuallyEq
          (eventually_nhdsWithin_iff.mpr ?_) (hx₀_le t₀ ht₀a.le)).congr_deriv
          (hv₀_le t₀ ht₀a.le).symm
        filter_upwards [Iio_mem_nhds ht₀a] with s hs _ using hx₀_le s (mem_Iio.mp hs).le
      · exact (hx₀_deriv t hlt).hasDerivWithinAt
    · rw [hvel₀]
      have hv_orig := ae_imp_of_restrict_Ioi (S := Ioi t₀) measurableSet_Ioi
        (fun t (ht : a + Δ + 1 < t) ↦ by linarith [ht₁a]) hsol.ae_hasDerivAt_vel
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hnea_ioi,
        hv₀_lac.ae_differentiableAt.filter_mono (ae_mono hmeas_sub), hv_orig]
        with t ht0 hnea hdiff hvo
      have ht_nn : 0 ≤ t := ht₀.trans (mem_Ioi.mp ht0).le
      rcases lt_or_ge t a with hta | hat
      · simp only [f₁₀,
          Set.indicator_of_notMem (s := J) (show t ∉ J from fun h ↦ absurd h.1 (not_lt.mpr hta.le))]
        rw [hv₀_le _ ((heq.h₁_le_self ht_nn).trans hta.le),
          hx₀_le _ ((heq.h₂_le_self ht_nn).trans hta.le),
          hu₀_le _ ((heq.h₃_le_self ht_nn).trans hta.le)]
        refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv (by ring)
        filter_upwards [Iio_mem_nhds hta] with s hs using hv₀_le s (mem_Iio.mp hs).le
      · rcases le_or_gt t (a + Δ + 1) with hleJ | hgtJ
        · refine hdiff.hasDerivAt.congr_deriv ?_
          simp only [f₁₀, Set.indicator_of_mem (s := J) ⟨lt_of_le_of_ne hat hnea.symm, hleJ⟩]
          ring
        · have hh1 : a + 1 < eq.h₁ t := by linarith [heq.sub_τ₁_le_h₁ ht_nn, eq.τ₁_le_maxDelay]
          have hh2 : a + 1 < eq.h₂ t := by linarith [heq.sub_τ₂_le_h₂ ht_nn, eq.τ₂_le_maxDelay]
          have hh3 : a + 1 < eq.h₃ t := by linarith [heq.sub_τ₃_le_h₃ ht_nn, eq.τ₃_le_maxDelay]
          simp only [f₁₀,
            Set.indicator_of_notMem (s := J) (show t ∉ J from fun h ↦ absurd h.2 (not_le.mpr hgtJ))]
          rw [hv₀_eq, hx₀_eq, hu₀_eq]; dsimp [v, η, η']
          rw [hermiteCutoff_of_ge hh1.le, hermiteCutoffDeriv_of_ge hh1.le,
            hermiteCutoff_of_ge hh2.le, hermiteCutoff_of_ge hh3.le]
          simp only [zero_mul, one_mul, zero_add]
          refine ((hvo hgtJ).congr_deriv (by simp)).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds (by linarith : a + 1 < t)] with s hs
          rw [hv₀_eq s]; dsimp [v, η, η']
          rw [hermiteCutoff_of_ge (mem_Ioi.mp hs).le, hermiteCutoffDeriv_of_ge (mem_Ioi.mp hs).le]
          ring
    · have hu_orig := ae_imp_of_restrict_Ioi (S := Ioi t₀) measurableSet_Ioi
        (fun t (ht : a + Δ + 1 < t) ↦ by linarith [ht₁a]) hsol.ae_hasDerivAt_u
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hnea_ioi,
        hu₀_lac.ae_differentiableAt.filter_mono (ae_mono hmeas_sub), hu_orig]
        with t ht0 hnea hdiff huo
      have ht_nn : 0 ≤ t := ht₀.trans (mem_Ioi.mp ht0).le
      rcases lt_or_ge t a with hta | hat
      · simp only [f₂₀,
          Set.indicator_of_notMem (s := J) (show t ∉ J from fun h ↦ absurd h.1 (not_lt.mpr hta.le))]
        rw [hu₀_le _ ((heq.g₁_le_self ht_nn).trans hta.le),
          hx₀_le _ ((heq.g₂_le_self ht_nn).trans hta.le)]
        refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv (by ring)
        filter_upwards [Iio_mem_nhds hta] with s hs using hu₀_le s (mem_Iio.mp hs).le
      · rcases le_or_gt t (a + Δ + 1) with hleJ | hgtJ
        · refine hdiff.hasDerivAt.congr_deriv ?_
          simp only [f₂₀, Set.indicator_of_mem (s := J) ⟨lt_of_le_of_ne hat hnea.symm, hleJ⟩]
          ring
        · have hg1 : a + 1 < eq.g₁ t := by linarith [heq.sub_σ₁_le_g₁ ht_nn, eq.σ₁_le_maxDelay]
          have hg2 : a + 1 < eq.g₂ t := by linarith [heq.sub_σ₂_le_g₂ ht_nn, eq.σ₂_le_maxDelay]
          simp only [f₂₀,
            Set.indicator_of_notMem (s := J) (show t ∉ J from fun h ↦ absurd h.2 (not_le.mpr hgtJ))]
          rw [hu₀_eq, hx₀_eq]; dsimp [η]
          rw [hermiteCutoff_of_ge hg1.le, hermiteCutoff_of_ge hg2.le, one_mul, one_mul]
          refine ((huo hgtJ).congr_deriv (by simp)).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds (by linarith : a + 1 < t)] with s hs
          rw [hu₀_eq s]; dsimp [η]; rw [hermiteCutoff_of_ge (mem_Ioi.mp hs).le, one_mul]
  let C_gr := gronwallFactorBP eq (2 * Δ + 2); let M₀ := initSupNorm t₁ Δ φ₁ φ₂ ψ
  have hCgr_nn : 0 ≤ C_gr := gronwallFactorBP_nonneg eq (by linarith)
  have hM₀_nn : 0 ≤ M₀ := initSupNorm_nonneg _ _ _ _ _
  have hgr_sol : ∀ s ∈ Icc t₁ (t₁ + 2 * Δ + 2), |x s| + |v s| + |u s| ≤ C_gr * M₀ := by
    simpa [C_gr, M₀, show t₁ + 2 * Δ + 2 - t₁ = 2 * Δ + 2 by ring] using
      gronwall_zero_sol_bound heq (ht₀.trans ht₀t₁) (by linarith : t₁ ≤ t₁ + 2 * Δ + 2) hinit hsol
  have hpt_bnd : ∀ s ∈ Icc t₁ (t₁ + 2 * Δ + 2), |x s| ≤ C_gr * M₀ ∧ |v s| ≤ C_gr * M₀ ∧
      |u s| ≤ C_gr * M₀ ∧ |x₀ s| ≤ C_gr * M₀ ∧ |u₀ s| ≤ C_gr * M₀ ∧
      |v₀ s| ≤ 4 * C_gr * M₀ := fun s hs ↦ by
    have hg := hgr_sol s hs
    have hx : |x s| ≤ C_gr * M₀ := by linarith [abs_nonneg (v s), abs_nonneg (u s)]
    have hv : |v s| ≤ C_gr * M₀ := by linarith [abs_nonneg (x s), abs_nonneg (u s)]
    have hu : |u s| ≤ C_gr * M₀ := by linarith [abs_nonneg (x s), abs_nonneg (v s)]
    obtain ⟨hη0, hη1, hη'3, _⟩ := hermiteCutoff_bounds a s
    have hηa : |η s| ≤ 1 := abs_le.mpr ⟨by linarith, hη1⟩
    rw [hx₀_eq s, hu₀_eq s, hv₀_eq s, abs_mul, abs_mul]
    refine ⟨hx, hv, hu, (mul_le_mul hηa hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _),
      (mul_le_mul hηa hu (abs_nonneg _) zero_le_one).trans_eq (one_mul _),
      (abs_add_le _ _).trans ?_⟩
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul hη'3 hx (abs_nonneg _) (by norm_num),
      mul_le_mul hηa hv (abs_nonneg _) zero_le_one]
  have hae_bnd : ∀ᵐ t ∂volume.restrict (Ici t₀),
      |f₁₀ t| ≤ cutoffF1Const eq * M₀ ∧ |f₂₀ t| ≤ cutoffF2Const eq * M₀ := by
    have hne_a1 : ∀ᵐ t ∂volume.restrict (Ici t₀), t ≠ a + 1 := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_abs_le_essSupOn_Ici_sub ht₀ heq.memLp_a₁, ae_abs_le_essSupOn_Ici_sub ht₀ heq.memLp_a₂,
      ae_abs_le_essSupOn_Ici_sub ht₀ heq.memLp_a₃, ae_abs_le_essSupOn_Ici_sub ht₀ heq.memLp_b₁,
      ae_abs_le_essSupOn_Ici_sub ht₀ heq.memLp_b₂, hne_a1,
      ae_imp_of_restrict_Ioi measurableSet_Ici (fun _ (ht : _ ∈ J) ↦ ht₁a.trans ht.1)
        hsol.ae_hasDerivAt_vel,
      ae_imp_of_restrict_Ioi measurableSet_Ici (fun _ (ht : _ ∈ J) ↦ ht₁a.trans ht.1)
        hsol.ae_hasDerivAt_u]
      with t ht0 ha1 ha2 ha3 hb1 hb2 hnea1 hvo huo
    by_cases htJ : t ∈ J
    · have ht_t₁ : t₁ < t := ht₁a.trans htJ.1; have ht_nn : 0 ≤ t := ht₀.trans ht0
      have hmem : ∀ {d τ : ℝ}, t - τ ≤ d → d ≤ t → τ ≤ Δ → d ∈ Icc t₁ (t₁ + 2 * Δ + 2) :=
        fun hlo hhi hτ ↦ ⟨by linarith [htJ.1], by linarith [htJ.2]⟩
      have hh1_m := hmem (heq.sub_τ₁_le_h₁ ht_nn) (heq.h₁_le_self ht_nn) eq.τ₁_le_maxDelay
      have hh2_m := hmem (heq.sub_τ₂_le_h₂ ht_nn) (heq.h₂_le_self ht_nn) eq.τ₂_le_maxDelay
      have hh3_m := hmem (heq.sub_τ₃_le_h₃ ht_nn) (heq.h₃_le_self ht_nn) eq.τ₃_le_maxDelay
      have hg1_m := hmem (heq.sub_σ₁_le_g₁ ht_nn) (heq.g₁_le_self ht_nn) eq.σ₁_le_maxDelay
      have hg2_m := hmem (heq.sub_σ₂_le_g₂ ht_nn) (heq.g₂_le_self ht_nn) eq.σ₂_le_maxDelay
      have hv₀_deriv : HasDerivAt v₀ (η'' t * x t + 2 * η' t * v t +
          η t * (-eq.a₁ t * v (eq.h₁ t) - eq.a₂ t * x (eq.h₂ t) - eq.a₃ t * u (eq.h₃ t))) t := by
        have hη'_d := hasDerivAt_hermiteCutoffDeriv a t ⟨trivial, by simp [htJ.1.ne', hnea1]⟩
        exact (((hη'_d.mul (hsol.hasDerivAt_x_of_gt ht_t₁)).add
          ((hasDerivAt_hermiteCutoff a t).mul (hvo htJ))).congr_of_eventuallyEq
          (Eventually.of_forall hv₀_eq)).congr_deriv (by simp only [Pi.zero_apply, add_zero]; ring)
      have hu₀_deriv : HasDerivAt u₀ (η' t * u t +
          η t * (-eq.b₁ t * u (eq.g₁ t) - eq.b₂ t * x (eq.g₂ t))) t :=
        (((hasDerivAt_hermiteCutoff a t).mul (huo htJ)).congr_of_eventuallyEq
          (Eventually.of_forall hu₀_eq)).congr_deriv (by simp only [Pi.zero_apply, add_zero]; ring)
      obtain ⟨hxt, hvt, hut, _⟩ := hpt_bnd t ⟨ht_t₁.le, by linarith [htJ.2]⟩
      obtain ⟨hη0, hη1, hη'3, hη''6⟩ := hermiteCutoff_bounds a t
      have hη_abs : |η t| ≤ 1 := abs_le.mpr ⟨by linarith, hη1⟩
      have hdiff : ∀ {p q k : ℝ}, |p| ≤ k * (C_gr * M₀) → |q| ≤ C_gr * M₀ → 0 ≤ k →
          |p - η t * q| ≤ (k + 1) * C_gr * M₀ := fun {p q k} hp hq _ ↦
        (abs_sub p (η t * q)).trans (by rw [abs_mul]; nlinarith [abs_nonneg q])
      have hd1 := hdiff (by simpa [mul_assoc] using (hpt_bnd _ hh1_m).2.2.2.2.2)
        (hpt_bnd _ hh1_m).2.1 (by norm_num)
      have hd2 := hdiff (by simpa using (hpt_bnd _ hh2_m).2.2.2.1) (hpt_bnd _ hh2_m).1 zero_le_one
      have hd3 := hdiff (by simpa using (hpt_bnd _ hh3_m).2.2.2.2.1)
        (hpt_bnd _ hh3_m).2.2.1 zero_le_one
      have hg1d := hdiff (by simpa using (hpt_bnd _ hg1_m).2.2.2.2.1)
        (hpt_bnd _ hg1_m).2.2.1 zero_le_one
      have hg2d := hdiff (by simpa using (hpt_bnd _ hg2_m).2.2.2.1) (hpt_bnd _ hg2_m).1 zero_le_one
      constructor
      · have hf1_eq : f₁₀ t = η'' t * x t + 2 * η' t * v t +
            eq.a₁ t * (v₀ (eq.h₁ t) - η t * v (eq.h₁ t)) +
            eq.a₂ t * (x₀ (eq.h₂ t) - η t * x (eq.h₂ t)) +
            eq.a₃ t * (u₀ (eq.h₃ t) - η t * u (eq.h₃ t)) := by
          simp only [f₁₀, Set.indicator_of_mem htJ, hv₀_deriv.deriv]; ring
        rw [hf1_eq]; have htri := abs_add5_le (η'' t * x t) (2 * η' t * v t)
          (eq.a₁ t * (v₀ (eq.h₁ t) - η t * v (eq.h₁ t)))
          (eq.a₂ t * (x₀ (eq.h₂ t) - η t * x (eq.h₂ t)))
          (eq.a₃ t * (u₀ (eq.h₃ t) - η t * u (eq.h₃ t)))
        simp only [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at htri
        have he1 := mul_le_mul hη''6 hxt (abs_nonneg _) (by positivity)
        have ha_1 := mul_le_mul ha1 hd1 (abs_nonneg _) (essSupOn_nonneg _ _)
        have ha_2 := mul_le_mul ha2 hd2 (abs_nonneg _) (essSupOn_nonneg _ _)
        have ha_3 := mul_le_mul ha3 hd3 (abs_nonneg _) (essSupOn_nonneg _ _)
        have h2v : 2 * |η' t| * |v t| ≤ 6 * (C_gr * M₀) := by nlinarith [abs_nonneg (v t)]
        have hsum : 6 * (C_gr * M₀) + 6 * (C_gr * M₀) +
            essSupOn (Ici 0) eq.a₁ * ((4 + 1) * C_gr * M₀) +
            essSupOn (Ici 0) eq.a₂ * ((1 + 1) * C_gr * M₀) +
            essSupOn (Ici 0) eq.a₃ * ((1 + 1) * C_gr * M₀) = cutoffF1Const eq * M₀ := by
          dsimp [cutoffF1Const, C_gr, Δ]; ring
        linarith
      · have hf2_eq : f₂₀ t = η' t * u t + eq.b₁ t * (u₀ (eq.g₁ t) - η t * u (eq.g₁ t)) +
            eq.b₂ t * (x₀ (eq.g₂ t) - η t * x (eq.g₂ t)) := by
          simp only [f₂₀, Set.indicator_of_mem htJ, hu₀_deriv.deriv]; ring
        rw [hf2_eq]; have htri := abs_add3_le (η' t * u t)
          (eq.b₁ t * (u₀ (eq.g₁ t) - η t * u (eq.g₁ t)))
          (eq.b₂ t * (x₀ (eq.g₂ t) - η t * x (eq.g₂ t)))
        simp only [abs_mul] at htri
        have he1 := mul_le_mul hη'3 hut (abs_nonneg _) (by positivity)
        have hb_1 := mul_le_mul hb1 hg1d (abs_nonneg _) (essSupOn_nonneg _ _)
        have hb_2 := mul_le_mul hb2 hg2d (abs_nonneg _) (essSupOn_nonneg _ _)
        have hsum : 3 * (C_gr * M₀) +
            essSupOn (Ici 0) eq.b₁ * ((1 + 1) * C_gr * M₀) +
            essSupOn (Ici 0) eq.b₂ * ((1 + 1) * C_gr * M₀) = cutoffF2Const eq * M₀ := by
          dsimp [cutoffF2Const, C_gr, Δ]; ring
        linarith
    · simp only [f₁₀, f₂₀, Set.indicator_of_notMem htJ, abs_zero]
      exact ⟨mul_nonneg (cutoffF1Const_nonneg heq) hM₀_nn,
        mul_nonneg (cutoffF2Const_nonneg heq) hM₀_nn⟩
  have hfm1 : AEStronglyMeasurable f₁₀ (volume.restrict (Ici t₀)) := by
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
    exact (((aestronglyMeasurable_deriv_of_locallyAC hv₀_lac).add
      ((aestronglyMeasurable_Ici_sub ht₀ heq.memLp_a₁).mul
        (aestronglyMeasurable_comp_of_continuous ht₀ hv₀_cont heq.aemeasurable_h₁))).add
      ((aestronglyMeasurable_Ici_sub ht₀ heq.memLp_a₂).mul
        (aestronglyMeasurable_comp_of_continuous ht₀ hx₀_cont heq.aemeasurable_h₂))).add
      ((aestronglyMeasurable_Ici_sub ht₀ heq.memLp_a₃).mul
        (aestronglyMeasurable_comp_of_continuous ht₀ hu₀_cont heq.aemeasurable_h₃))
  have hfm2 : AEStronglyMeasurable f₂₀ (volume.restrict (Ici t₀)) := by
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
    exact ((aestronglyMeasurable_deriv_of_locallyAC hu₀_lac).add
      ((aestronglyMeasurable_Ici_sub ht₀ heq.memLp_b₁).mul
        (aestronglyMeasurable_comp_of_continuous ht₀ hu₀_cont heq.aemeasurable_g₁))).add
      ((aestronglyMeasurable_Ici_sub ht₀ heq.memLp_b₂).mul
        (aestronglyMeasurable_comp_of_continuous ht₀ hx₀_cont heq.aemeasurable_g₂))
  have hf_adm : IsAdmissibleForcing t₀ f₁₀ f₂₀ := (isAdmissibleForcing_iff ..).mpr
    ⟨memLp_top_of_bound (μ := volume.restrict (Ici t₀)) hfm1 (cutoffF1Const eq * M₀)
        (hae_bnd.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h.1),
     memLp_top_of_bound (μ := volume.restrict (Ici t₀)) hfm2 (cutoffF2Const eq * M₀)
        (hae_bnd.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h.2)⟩
  refine ⟨x₀, v₀, u₀, f₁₀, f₂₀, hsol₀, hf_adm, hvel₀, hx₀_deriv, hx₀_cont, hv₀_cont, hu₀_cont,
    fun t ht ↦ ?_, fun t ht ↦ ?_,
    essSupOn_le_of_ae_le (mul_nonneg (cutoffF1Const_nonneg heq) hM₀_nn)
      (hae_bnd.mono fun _ h ↦ h.1),
    essSupOn_le_of_ae_le (mul_nonneg (cutoffF2Const_nonneg heq) hM₀_nn)
      (hae_bnd.mono fun _ h ↦ h.2)⟩
  · rw [hx₀_eq t, hu₀_eq t]; dsimp [η]
    rw [hermiteCutoff_of_ge (by dsimp [a]; linarith), one_mul, one_mul]; exact ⟨rfl, rfl⟩
  · simp [f₁₀, f₂₀,
      Set.indicator_of_notMem (s := J) (show t ∉ J from fun htJ ↦ ht ⟨htJ.1, by linarith [htJ.2]⟩)]

end CutoffSolution

end Papers.arxiv_2206_05792
