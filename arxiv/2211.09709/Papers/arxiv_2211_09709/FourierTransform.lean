module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Toy model of particle
   scattering theory", arXiv:2211.09709 (v1), https://arxiv.org/abs/2211.09709. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09709.Model
public import Papers.arxiv_2211_09709.Hypercube
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypervolume Bridge, Exponential Coordinates, and $n$-Fold Convolution (Sections 3–4.1)

This module bridges the combinatorial scattering probability `scatteringWinProb` and the unit
hypercube volume `hypercubeWinVolume`, performs the exponential coordinate substitutions of
Section 4.1, and develops the physics-convention Fourier transform and $n$-fold convolution
theorem.

All results are proved under standard Lean axioms.

## Main declarations

- **Section 3–4.1 bridge**: `scatteringWinProb_ofFn_eq_hypercubeWinVolume` (Eq. 3.7),
  `scatteringWinProb_ofFn_perm` (particle-exchange invariance).
- **Exponential substitutions (Section 4.1)**: `expWinIntegral`,
  `hypercubeWinVolume_eq_expWinIntegral` (Eq. 4.1), `rescaledExpWinIntegral`,
  `expWinIntegral_eq_rescaledExpWinIntegral` (Eq. 4.4).
- **Fourier transform & $n$-fold convolution**: `fourierTransform`,
  `fourierTransform_eq_realFourierIntegral`, `iteratedConv`, `integrable_iteratedConv`,
  `fourierTransform_iteratedConv` (Eq. 4.2).

## Source correspondence

- Eq. (3.7) & particle-exchange symmetry: `scatteringWinProb_ofFn_eq_hypercubeWinVolume`,
  `scatteringWinProb_ofFn_perm`.
- Eqs. (4.1) & (4.4): `expWinIntegral`, `hypercubeWinVolume_eq_expWinIntegral`,
  `rescaledExpWinIntegral`, `expWinIntegral_eq_rescaledExpWinIntegral`.
- Eqs. (4.2)–(4.3): `fourierTransform`, `iteratedConv`, `fourierTransform_iteratedConv`.

## Formalization Notes

None in the formalized statements of Sections 3–4.1 covered here.
-/

public section

namespace Papers.arxiv_2211_09709

open Complex ENNReal Filter MeasureTheory Metric Set Topology
open scoped Convolution FourierTransform Interval Real

noncomputable section

/-! ### Section 1: Hypervolume Bridge and Particle-Exchange Invariance (Eq. 3.7) -/

/-- The recursive scattering probability `scatteringWinProb (List.ofFn a) (List.ofFn b)` equals
the unit hypercube winning volume `hypercubeWinVolume a b` whenever at least one particle is
present and all speeds are strictly positive. -/
theorem scatteringWinProb_ofFn_eq_hypercubeWinVolume {m n : ℕ} (hm : 0 < m ∨ 0 < n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    scatteringWinProb (List.ofFn a) (List.ofFn b) = hypercubeWinVolume a b := by
  induction hN : m + n using Nat.strong_induction_on generalizing m n with
  | ind N ih =>
      rcases m with _ | m'
      · have hn : 0 < n := hm.resolve_left (Nat.not_lt_zero 0)
        rw [Subsingleton.elim a finZeroElim, List.ofFn_zero, scatteringWinProb_nil_left,
          hypercubeWinVolume_empty_left b hb]
      · rcases n with _ | n'
        · rw [Subsingleton.elim b finZeroElim, List.ofFn_succ, List.ofFn_zero,
            scatteringWinProb_cons_nil, hypercubeWinVolume_empty_right (Nat.succ_pos m') a ha]
        · have ih1 := ih (m' + 1 + n') (by omega) (Or.inl (Nat.succ_pos m')) a (b ∘ Fin.succ)
            ha (fun j => hb (Fin.succ j)) rfl
          have ih2 := ih (m' + (n' + 1)) (by omega) (Or.inr (Nat.succ_pos n')) (a ∘ Fin.succ) b
            (fun i => ha (Fin.succ i)) hb rfl
          rw [List.ofFn_succ, List.ofFn_succ, scatteringWinProb_rec_repaired,
            ← List.ofFn_succ, ← List.ofFn_succ,
            show (fun i => b i.succ) = b ∘ Fin.succ from rfl,
            show (fun i => a i.succ) = a ∘ Fin.succ from rfl,
            ih1, ih2, ← hypercubeWinVolume_rec a b ha hb]

/-- Invariance of `scatteringWinProb` under arbitrary permutations of the speed tuples `a` and `b`,
proved via the unit hypercube representation. -/
theorem scatteringWinProb_ofFn_perm {m n : ℕ} (hm : 0 < m ∨ 0 < n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    scatteringWinProb (List.ofFn (a ∘ σ)) (List.ofFn (b ∘ τ)) =
      scatteringWinProb (List.ofFn a) (List.ofFn b) := by
  rw [scatteringWinProb_ofFn_eq_hypercubeWinVolume hm (a ∘ σ) (b ∘ τ)
      (fun i => ha (σ i)) (fun j => hb (τ j)),
    scatteringWinProb_ofFn_eq_hypercubeWinVolume hm a b ha hb, hypercubeWinVolume_perm]

/-! ### Section 2: Exponential Changes of Variables (Eqs. 4.1 & 4.4) -/

/-- Exponential-coordinate integral representation of the winning probability. -/
def expWinIntegral {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) : ℝ :=
  ∫ p : (Fin m → ℝ) × (Fin n → ℝ) in
      {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j) ∧ ∑ j, b j * p.2 j < ∑ i, a i * p.1 i},
    Real.exp (-∑ i, p.1 i - ∑ j, p.2 j)

theorem expWinIntegral_def {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    expWinIntegral a b =
      ∫ p : (Fin m → ℝ) × (Fin n → ℝ) in
          {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j) ∧ ∑ j, b j * p.2 j < ∑ i, a i * p.1 i},
        Real.exp (-∑ i, p.1 i - ∑ j, p.2 j) := by rfl

/-- Rescaled exponential-coordinate integral representation. -/
def rescaledExpWinIntegral {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) : ℝ :=
  (∏ i, a i)⁻¹ * (∏ j, b j)⁻¹ *
    ∫ p : (Fin m → ℝ) × (Fin n → ℝ) in
        {p | (∀ i, 0 < p.1 i) ∧ (∀ j, p.2 j < 0) ∧ 0 < ∑ i, p.1 i + ∑ j, p.2 j},
      Real.exp (-∑ i, p.1 i / a i + ∑ j, p.2 j / b j)

theorem rescaledExpWinIntegral_def {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    rescaledExpWinIntegral a b =
      (∏ i, a i)⁻¹ * (∏ j, b j)⁻¹ *
        ∫ p : (Fin m → ℝ) × (Fin n → ℝ) in
            {p | (∀ i, 0 < p.1 i) ∧ (∀ j, p.2 j < 0) ∧ 0 < ∑ i, p.1 i + ∑ j, p.2 j},
          Real.exp (-∑ i, p.1 i / a i + ∑ j, p.2 j / b j) := by rfl

private def expPullbackMeasure : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map (fun y : ℝ => -Real.log y)

private instance instIsProbabilityMeasureExpPullbackMeasure :
    IsProbabilityMeasure expPullbackMeasure :=
  ⟨by rw [expPullbackMeasure, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩

private lemma lintegral_expPullbackMeasure {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂expPullbackMeasure =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) * g x := by
  have him : Real.exp '' Iio (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext y; simp only [mem_image, mem_Iio, mem_Ioo]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ ⟨Real.exp_pos x, Real.exp_lt_one_iff.mpr hx⟩,
      fun ⟨hy0, hy1⟩ => ⟨Real.log y, Real.log_neg hy0 hy1, Real.exp_log hy0⟩⟩
  have heq : expPullbackMeasure =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (Real.exp (-x))) := by
    refine Measure.ext fun s hs => ?_
    rw [expPullbackMeasure, Measure.map_apply (by fun_prop) hs,
      withDensity_apply _ hs, Measure.restrict_apply (hs.preimage (by fun_prop))]
    have hint : IntegrableOn (fun x : ℝ => Real.exp (-x) * s.indicator 1 x) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).mono'
        ((Real.measurable_exp.comp measurable_neg).aestronglyMeasurable.mul
          (measurable_one.indicator hs).aestronglyMeasurable)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-x))]
          by_cases hx : x ∈ s <;> simp [hx, (Real.exp_pos (-x)).le])
    have hcov : ∫ x in Ioi (0 : ℝ), Real.exp (-x) * s.indicator 1 x =
        ∫ y in Ioo (0 : ℝ) 1, ((fun y : ℝ => -Real.log y) ⁻¹' s).indicator (1 : ℝ → ℝ) y := by
      have hfun : (fun x : ℝ => Real.exp (-x) * s.indicator 1 x) =
          fun x => (fun u => Real.exp u * s.indicator 1 (-u)) (-x) := by
        ext x; simp
      rw [hfun, integral_comp_neg_Ioi 0 (fun u => Real.exp u * s.indicator 1 (-u)),
        neg_zero, Measure.restrict_congr_set Iio_ae_eq_Iic.symm, ← him,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Iio
          (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
      refine setIntegral_congr_fun measurableSet_Iio fun u _ => ?_
      rw [smul_eq_mul, abs_of_pos (Real.exp_pos u)]
      by_cases hu : -u ∈ s <;> simp [hu, Real.log_exp]
    have hind : s.indicator (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) =
        fun x : ℝ => ENNReal.ofReal (Real.exp (-x) * s.indicator 1 x) := by
      ext x; by_cases hx : x ∈ s <;> simp [hx]
    have hfin : volume ((fun y : ℝ => -Real.log y) ⁻¹' s ∩ Ioo (0 : ℝ) 1) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt (by simp)).ne
    rw [← lintegral_indicator hs, hind,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x =>
        mul_nonneg (Real.exp_pos (-x)).le (Set.indicator_apply_nonneg fun _ => zero_le_one)),
      hcov, setIntegral_indicator (hs.preimage (by fun_prop))]
    simp only [Pi.one_apply]
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      inter_comm (Ioo (0 : ℝ) 1), ENNReal.ofReal_toReal hfin]
  rw [heq, lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hg.aemeasurable]
  rfl

private lemma lintegral_pi_expPullbackMeasure {k : ℕ} {F : (Fin k → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x ∂(Measure.pi fun _ : Fin k => expPullbackMeasure) =
      ∫⁻ x in Set.pi Set.univ fun _ : Fin k => Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-∑ i, x i)) * F x := by
  induction k with
  | zero =>
      have huniv : (Set.pi Set.univ fun _ : Fin 0 => Ioi (0 : ℝ)) = Set.univ := by ext x; simp
      rw [huniv, Measure.restrict_univ, lintegral_unique, lintegral_unique,
        Measure.pi_empty_univ, volume_pi, Measure.pi_empty_univ, mul_one, mul_one]
      simp
  | succ k ih =>
      have hmp :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => expPullbackMeasure) 0).symm
      have hF_symm : Measurable (fun z : ℝ × (Fin k → ℝ) =>
          F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm z)) :=
        hF.comp (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) F,
        lintegral_prod _ hF_symm.aemeasurable]
      have hmpV := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
      have hset : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm ⁻¹'
          (Set.pi Set.univ fun _ : Fin (k + 1) => Ioi (0 : ℝ)) =
          Ioi (0 : ℝ) ×ˢ Set.pi Set.univ fun _ : Fin k => Ioi (0 : ℝ) := by
        ext ⟨x₀, x'⟩
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.forall_iff_succAbove 0]
      have hrhs_meas : Measurable (fun z : ℝ × (Fin k → ℝ) =>
          ENNReal.ofReal (Real.exp (-∑ i,
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm z i)) *
            F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm z)) :=
        (((Real.measurable_exp.comp measurable_neg).ennreal_ofReal.comp
          (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)).mul
          hF).comp (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
      rw [← hmpV.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)
          (fun x => ENNReal.ofReal (Real.exp (-∑ i, x i)) * F x)
          (Set.pi Set.univ fun _ : Fin (k + 1) => Ioi (0 : ℝ)),
        hset, Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod _ hrhs_meas.aemeasurable]
      have houter : Measurable (fun x₀ : ℝ =>
          ∫⁻ x' : Fin k → ℝ,
            F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm (x₀, x'))
            ∂Measure.pi fun _ : Fin k => expPullbackMeasure) :=
        Measurable.lintegral_prod_right hF_symm
      rw [lintegral_expPullbackMeasure houter]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x₀ _ => ?_
      have hF_x₀ : Measurable (fun x' : Fin k → ℝ =>
          F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm (x₀, x'))) :=
        hF_symm.comp measurable_prodMk_left
      have hmeas_x' : Measurable (fun x' : Fin k → ℝ =>
          ENNReal.ofReal (Real.exp (-∑ i, x' i)) *
            F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm (x₀, x'))) :=
        ((Real.measurable_exp.comp measurable_neg).ennreal_ofReal.comp
          (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)).mul hF_x₀
      rw [ih hF_x₀, ← lintegral_const_mul _ hmeas_x']
      refine setLIntegral_congr_fun
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) fun x' _ => ?_
      have hsum : (∑ i : Fin (k + 1),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm (x₀, x') i) =
          x₀ + ∑ i : Fin k, x' i := by
        rw [Fin.sum_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      rw [hsum, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

private lemma lintegral_prod_pi_congr {m n : ℕ} {A₁ A₂ B₁ B₂ : Set ℝ}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hAd : A₂ \ A₁ ⊆ {0, 1}) (hBd : B₂ \ B₁ ⊆ {0, 1})
    (f : (Fin m → ℝ) × (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ p in (Set.pi Set.univ fun _ : Fin m => A₂) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => B₂), f p =
      ∫⁻ p in (Set.pi Set.univ fun _ : Fin m => A₁) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => B₁), f p := by
  have hpi0 : ∀ (k : ℕ) {U V : Set ℝ}, U \ V ⊆ ({0, 1} : Set ℝ) →
      volume ((Set.pi Set.univ fun _ : Fin k => U) \ (Set.pi Set.univ fun _ : Fin k => V)) = 0 :=
    fun k {U V} hUV => by
      refine measure_mono_null (fun x ⟨hxU, hxV⟩ => ?_) (measure_iUnion_null fun i₀ =>
        measure_union_null (Measure.pi_hyperplane (fun _ : Fin k => (volume : Measure ℝ)) i₀ 0)
          (Measure.pi_hyperplane (fun _ : Fin k => (volume : Measure ℝ)) i₀ 1))
      simp only [mem_univ_pi, not_forall] at hxU hxV; obtain ⟨i₀, hi₀⟩ := hxV
      rcases hUV ⟨hxU i₀, hi₀⟩ with h0 | h1
      · exact mem_iUnion.mpr ⟨i₀, Or.inl h0⟩
      · exact mem_iUnion.mpr ⟨i₀, Or.inr h1⟩
  set S₁ : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
    (Set.pi Set.univ fun _ : Fin m => A₁) ×ˢ (Set.pi Set.univ fun _ : Fin n => B₁)
  set S₂ : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
    (Set.pi Set.univ fun _ : Fin m => A₂) ×ˢ (Set.pi Set.univ fun _ : Fin n => B₂)
  have hsub : S₁ ⊆ S₂ := prod_mono (pi_mono fun _ _ => hA) (pi_mono fun _ _ => hB)
  have h1 : (volume.prod volume)
      (((Set.pi Set.univ fun _ : Fin m => A₂) \ (Set.pi Set.univ fun _ : Fin m => A₁)) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => B₂)) = 0 := by
    rw [Measure.prod_prod, hpi0 m hAd, zero_mul]
  have h2 : (volume.prod volume)
      ((Set.pi Set.univ fun _ : Fin m => A₂) ×ˢ
        ((Set.pi Set.univ fun _ : Fin n => B₂) \ (Set.pi Set.univ fun _ : Fin n => B₁))) = 0 := by
    rw [Measure.prod_prod, hpi0 n hBd, mul_zero]
  have hnull : volume (S₂ \ S₁) = 0 := by
    rw [Measure.volume_eq_prod]
    refine measure_mono_null (fun ⟨x, y⟩ ⟨⟨hx₂, hy₂⟩, hnot⟩ => ?_) (measure_union_null h1 h2)
    rw [mem_prod, not_and] at hnot
    exact by_cases (fun hx₁ : x ∈ Set.pi Set.univ fun _ : Fin m => A₁ =>
      Or.inr ⟨hx₂, ⟨hy₂, hnot hx₁⟩⟩) (fun hx₁ => Or.inl ⟨⟨hx₂, hx₁⟩, hy₂⟩)
  refine le_antisymm ?_ (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
  calc ∫⁻ p in S₂, f p
      = ∫⁻ p in S₁ ∪ (S₂ \ S₁), f p := by rw [union_sdiff_cancel hsub]
    _ ≤ (∫⁻ p in S₁, f p) + ∫⁻ p in S₂ \ S₁, f p := lintegral_union_le f S₁ (S₂ \ S₁)
    _ = ∫⁻ p in S₁, f p := by rw [setLIntegral_measure_zero _ f hnull, add_zero]

private lemma measurable_rpow_const_real' (c : ℝ) : Measurable (fun x : ℝ => x ^ c) :=
  measurable_of_measurable_on_compl_singleton 0 <|
    Continuous.measurable <| continuous_subtype_val.rpow_const fun x => Or.inl x.2

private lemma ici_sdiff_ioi_subset : Ici (0 : ℝ) \ Ioi (0 : ℝ) ⊆ {0, 1} := fun _ ⟨h0, hoi⟩ =>
  Or.inl (h0.eq_or_lt.resolve_right hoi).symm

/-- Exponential-coordinate representation of the unit hypercube winning volume. -/
theorem hypercubeWinVolume_eq_expWinIntegral {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    hypercubeWinVolume a b = expWinIntegral a b := by
  rw [hypercubeWinVolume_def, expWinIntegral_def]
  set W : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
    {p | (∏ i, (p.1 i) ^ (a i)) < (∏ j, (p.2 j) ^ (b j))}
  set W_exp : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
    {p | ∑ j, b j * p.2 j < ∑ i, a i * p.1 i}
  have hW_meas : MeasurableSet W := measurableSet_lt
    (Finset.measurable_prod Finset.univ fun i _ =>
      (measurable_rpow_const_real' (a i)).comp ((measurable_pi_apply i).comp measurable_fst))
    (Finset.measurable_prod Finset.univ fun j _ =>
      (measurable_rpow_const_real' (b j)).comp ((measurable_pi_apply j).comp measurable_snd))
  have hWexp_meas : MeasurableSet W_exp := measurableSet_lt
    (Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))
    (Finset.measurable_sum Finset.univ fun i _ =>
      measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))
  let Φ : (Fin m → ℝ) × (Fin n → ℝ) → (Fin m → ℝ) × (Fin n → ℝ) :=
    fun p => (fun i => -Real.log (p.1 i), fun j => -Real.log (p.2 j))
  have hmap_prod :
      ((Measure.pi fun _ : Fin m => expPullbackMeasure).prod
        (Measure.pi fun _ : Fin n => expPullbackMeasure)) =
      (volume.restrict ((Set.pi Set.univ fun _ : Fin m => Ioo (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => Ioo (0 : ℝ) 1))).map Φ := by
    have hexp_def : expPullbackMeasure =
        (volume.restrict (Ioo (0 : ℝ) 1)).map (fun y : ℝ => -Real.log y) := rfl
    have hm1 : Measure.pi (fun _ : Fin m => expPullbackMeasure) =
        (volume.restrict (Set.pi Set.univ fun _ : Fin m => Ioo (0 : ℝ) 1)).map
          (fun x i => -Real.log (x i)) := by
      rw [hexp_def, ← Measure.pi_map_pi (fun _ => (by fun_prop)), volume_pi,
        Measure.restrict_pi_pi]
    have hn1 : Measure.pi (fun _ : Fin n => expPullbackMeasure) =
        (volume.restrict (Set.pi Set.univ fun _ : Fin n => Ioo (0 : ℝ) 1)).map
          (fun y j => -Real.log (y j)) := by
      rw [hexp_def, ← Measure.pi_map_pi (fun _ => (by fun_prop)), volume_pi,
        Measure.restrict_pi_pi]
    have hΦ1 : Measurable (fun x : Fin m → ℝ => fun i => -Real.log (x i)) :=
      Measurable.of_eval fun i => by fun_prop
    have hΦ2 : Measurable (fun y : Fin n → ℝ => fun j => -Real.log (y j)) :=
      Measurable.of_eval fun j => by fun_prop
    rw [hm1, hn1, Measure.map_prod_map _ _ hΦ1 hΦ2, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hlint_map :
      (∫⁻ p in (Set.pi Set.univ fun _ : Fin m => Ioo (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => Ioo (0 : ℝ) 1),
        W.indicator (fun _ => (1 : ℝ≥0∞)) p) =
      ∫⁻ q, W_exp.indicator (fun _ => (1 : ℝ≥0∞)) q ∂
        ((Measure.pi fun _ : Fin m => expPullbackMeasure).prod
          (Measure.pi fun _ : Fin n => expPullbackMeasure)) := by
    have hΦ : Measurable Φ :=
      (Measurable.of_eval fun i => by fun_prop).prodMk
        (Measurable.of_eval fun j => by fun_prop)
    rw [hmap_prod, lintegral_map (measurable_const.indicator hWexp_meas) hΦ]
    refine setLIntegral_congr_fun
      ((MeasurableSet.univ_pi fun _ => measurableSet_Ioo).prod
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)) fun p hp => ?_
    have hiff : Φ p ∈ W_exp ↔ p ∈ W := by
      simp only [W_exp, W, Φ, mem_ofPred_eq]
      have hpow1 : ∏ i : Fin m, (p.1 i) ^ (a i) =
          Real.exp (-∑ i : Fin m, a i * (-Real.log (p.1 i))) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
        exact Finset.prod_congr rfl fun i _ => by
          rw [Real.rpow_def_of_pos (hp.1 i (mem_univ i)).1, mul_comm]
      have hpow2 : ∏ j : Fin n, (p.2 j) ^ (b j) =
          Real.exp (-∑ j : Fin n, b j * (-Real.log (p.2 j))) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
        exact Finset.prod_congr rfl fun j _ => by
          rw [Real.rpow_def_of_pos (hp.2 j (mem_univ j)).1, mul_comm]
      rw [hpow1, hpow2, Real.exp_lt_exp, neg_lt_neg_iff]
    by_cases h : p ∈ W
    · rw [indicator_of_mem h, indicator_of_mem (hiff.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.mp h)]
  have hlint_exp :
      (∫⁻ q, W_exp.indicator (fun _ => (1 : ℝ≥0∞)) q ∂
        ((Measure.pi fun _ : Fin m => expPullbackMeasure).prod
          (Measure.pi fun _ : Fin n => expPullbackMeasure))) =
      ∫⁻ q in (Set.pi Set.univ fun _ : Fin m => Ioi (0 : ℝ)) ×ˢ
          (Set.pi Set.univ fun _ : Fin n => Ioi (0 : ℝ)),
        W_exp.indicator (fun q => ENNReal.ofReal (Real.exp (-∑ i, q.1 i - ∑ j, q.2 j))) q := by
    rw [lintegral_prod _ (measurable_const.indicator hWexp_meas).aemeasurable]
    have hinner : (fun x : Fin m → ℝ =>
        ∫⁻ y : Fin n → ℝ, W_exp.indicator (fun _ => (1 : ℝ≥0∞)) (x, y)
          ∂(Measure.pi fun _ : Fin n => expPullbackMeasure)) =
      fun x : Fin m → ℝ =>
        ∫⁻ y in Set.pi Set.univ fun _ : Fin n => Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-∑ j, y j)) *
            W_exp.indicator (fun _ => (1 : ℝ≥0∞)) (x, y) := by
      ext x
      exact lintegral_pi_expPullbackMeasure
        ((measurable_const.indicator hWexp_meas).comp measurable_prodMk_left)
    rw [hinner]
    have houter : Measurable (fun x : Fin m → ℝ =>
        ∫⁻ y in Set.pi Set.univ fun _ : Fin n => Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-∑ j, y j)) *
            W_exp.indicator (fun _ => (1 : ℝ≥0∞)) (x, y)) := by fun_prop
    rw [lintegral_pi_expPullbackMeasure houter,
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    · refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)
        fun x _ => ?_
      have hmeas_y : Measurable (fun y : Fin n → ℝ =>
          ENNReal.ofReal (Real.exp (-∑ j, y j)) *
            W_exp.indicator (fun _ => (1 : ℝ≥0∞)) (x, y)) :=
        ((Real.measurable_exp.comp measurable_neg).ennreal_ofReal.comp
          (Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply j)).mul
          ((measurable_const.indicator hWexp_meas).comp measurable_prodMk_left)
      rw [← lintegral_const_mul _ hmeas_y]
      refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)
        fun y _ => ?_
      by_cases h : (x, y) ∈ W_exp
      · rw [indicator_of_mem h, indicator_of_mem h, mul_one,
          sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
      · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero, mul_zero]
    · exact (((Real.measurable_exp.comp
        ((Finset.measurable_sum Finset.univ fun i _ =>
          (measurable_pi_apply i).comp measurable_fst).neg.sub
          (Finset.measurable_sum Finset.univ fun j _ =>
            (measurable_pi_apply j).comp measurable_snd))).ennreal_ofReal).indicator
        hWexp_meas).aemeasurable
  have hreg : hypercubeWinRegion a b =
      ((Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => Icc (0 : ℝ) 1)) ∩ W := by
    rw [hypercubeWinRegion_def]
    ext ⟨x, y⟩
    simp only [W, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ_pi, Set.mem_Icc,
      Set.mem_ofPred_eq, and_assoc]
  have hreg2 : {p : (Fin m → ℝ) × (Fin n → ℝ) |
        (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j) ∧ ∑ j, b j * p.2 j < ∑ i, a i * p.1 i} =
      ((Set.pi Set.univ fun _ : Fin m => Ici (0 : ℝ)) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => Ici (0 : ℝ))) ∩ W_exp := by
    ext ⟨x, y⟩
    simp only [W_exp, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ_pi, Set.mem_Ici,
      Set.mem_ofPred_eq, and_assoc]
  have hcc_oo : Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1 ⊆ {0, 1} := fun _ ⟨⟨h0, h1⟩, hoo⟩ =>
    h0.eq_or_lt.elim (fun h => Or.inl h.symm) fun h0' =>
      Or.inr (h1.eq_or_lt.resolve_right fun h1' => hoo ⟨h0', h1'⟩)
  rw [hreg, ← one_mul (volume _), ← setLIntegral_const _ (1 : ℝ≥0∞), inter_comm _ W,
    ← Measure.restrict_restrict hW_meas,
    ← lintegral_indicator hW_meas,
    lintegral_prod_pi_congr Ioo_subset_Icc_self Ioo_subset_Icc_self hcc_oo hcc_oo,
    hlint_map, hlint_exp,
    ← lintegral_prod_pi_congr Ioi_subset_Ici_self Ioi_subset_Ici_self
      ici_sdiff_ioi_subset ici_sdiff_ioi_subset,
    lintegral_indicator hWexp_meas, Measure.restrict_restrict hWexp_meas, inter_comm W_exp,
    ← hreg2,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (by fun_prop)]

private lemma map_const_mul_Ioi {c : ℝ} (hc : 0 < c) :
    (volume.restrict (Ioi (0 : ℝ))).map (fun x : ℝ => c * x) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Ioi (0 : ℝ)) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (by fun_prop) hs, smul_apply, smul_eq_mul,
    Measure.restrict_apply ((measurable_const_mul c) hs), Measure.restrict_apply hs]
  have hpre : (fun x : ℝ => c * x) ⁻¹' s ∩ Ioi (0 : ℝ) =
      (fun x : ℝ => c * x) ⁻¹' (s ∩ Ioi (0 : ℝ)) := by
    ext x; exact and_congr_right fun _ => (mul_pos_iff_of_pos_left hc).symm
  rw [hpre, Real.volume_preimage_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc)]

private lemma pi_smul_measure {k : ℕ} (w : Fin k → ℝ≥0∞) (μ : Measure ℝ) [SigmaFinite μ]
    [∀ i, SigmaFinite (w i • μ)] :
    Measure.pi (fun i : Fin k => w i • μ) = (∏ i, w i) • Measure.pi (fun _ : Fin k => μ) := by
  refine Measure.pi_eq fun s hs => ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]

private lemma sigmaFinite_of_eq {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : μ = ν) [SigmaFinite ν] : SigmaFinite μ := h ▸ inferInstance

/-- Rescaling change of variables `p_i = a_i X_i, q_j = -b_j Y_j`. -/
theorem expWinIntegral_eq_rescaledExpWinIntegral {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    expWinIntegral a b = rescaledExpWinIntegral a b := by
  rw [expWinIntegral_def, rescaledExpWinIntegral_def]
  have hlt1_meas : MeasurableSet
      {p : (Fin m → ℝ) × (Fin n → ℝ) | ∑ j, b j * p.2 j < ∑ i, a i * p.1 i} :=
    measurableSet_lt
      (Finset.measurable_sum Finset.univ fun j _ =>
        measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))
      (Finset.measurable_sum Finset.univ fun i _ =>
        measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))
  have hlt2_meas : MeasurableSet
      {p : (Fin m → ℝ) × (Fin n → ℝ) | 0 < ∑ i, p.1 i + ∑ j, p.2 j} :=
    measurableSet_lt measurable_const
      ((Finset.measurable_sum Finset.univ fun i _ =>
        (measurable_pi_apply i).comp measurable_fst).add
        (Finset.measurable_sum Finset.univ fun j _ =>
          (measurable_pi_apply j).comp measurable_snd))
  have hSexp_eq : {p : (Fin m → ℝ) × (Fin n → ℝ) |
        (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j) ∧ ∑ j, b j * p.2 j < ∑ i, a i * p.1 i} =
      ((Set.pi Set.univ fun _ : Fin m => Ici (0 : ℝ)) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => Ici (0 : ℝ))) ∩
      {p : (Fin m → ℝ) × (Fin n → ℝ) | ∑ j, b j * p.2 j < ∑ i, a i * p.1 i} := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ_pi, Set.mem_Ici, Set.mem_ofPred_eq,
      and_assoc]
  have hSres_eq : {p : (Fin m → ℝ) × (Fin n → ℝ) |
        (∀ i, 0 < p.1 i) ∧ (∀ j, p.2 j < 0) ∧ 0 < ∑ i, p.1 i + ∑ j, p.2 j} =
      ((Set.pi Set.univ fun _ : Fin m => Ioi (0 : ℝ)) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => Iio (0 : ℝ))) ∩
      {p : (Fin m → ℝ) × (Fin n → ℝ) | 0 < ∑ i, p.1 i + ∑ j, p.2 j} := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ_pi, Set.mem_Ioi, Set.mem_Iio,
      Set.mem_ofPred_eq, and_assoc]
  let T : (Fin m → ℝ) × (Fin n → ℝ) → (Fin m → ℝ) × (Fin n → ℝ) :=
    fun p => (fun i => a i * p.1 i, fun j => -(b j * p.2 j))
  have hmap_T :
      ((volume.restrict ((Set.pi Set.univ fun _ : Fin m => Ioi (0 : ℝ)) ×ˢ
          (Set.pi Set.univ fun _ : Fin n => Ioi (0 : ℝ)))).map T) =
      ENNReal.ofReal ((∏ i, a i)⁻¹ * (∏ j, b j)⁻¹) •
        volume.restrict ((Set.pi Set.univ fun _ : Fin m => Ioi (0 : ℝ)) ×ˢ
          (Set.pi Set.univ fun _ : Fin n => Iio (0 : ℝ))) := by
    have hm_map :
        (volume.restrict (Set.pi Set.univ fun _ : Fin m => Ioi (0 : ℝ))).map
          (fun x i => a i * x i) =
        ENNReal.ofReal (∏ i, a i)⁻¹ •
          volume.restrict (Set.pi Set.univ fun _ : Fin m => Ioi (0 : ℝ)) := by
      have (i : Fin m) : SigmaFinite ((volume.restrict (Ioi (0 : ℝ))).map (fun x => a i * x)) :=
        (measurableEmbedding_mulLeft₀ (ha i).ne').sigmaFinite_map
      have (i : Fin m) : SigmaFinite (ENNReal.ofReal (a i)⁻¹ • volume.restrict (Ioi (0 : ℝ))) :=
        sigmaFinite_of_eq (map_const_mul_Ioi (ha i)).symm
      rw [volume_pi, Measure.restrict_pi_pi,
        Measure.pi_map_pi (fun i => (measurable_const_mul (a i)).aemeasurable)]
      simp_rw [map_const_mul_Ioi (ha _), pi_smul_measure,
        ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (inv_pos.mpr (ha i)).le),
        Finset.prod_inv_distrib]
    have hmap_neg_Ioi : ∀ {c : ℝ}, 0 < c →
        (volume.restrict (Ioi (0 : ℝ))).map (fun y : ℝ => -(c * y)) =
          ENNReal.ofReal c⁻¹ • volume.restrict (Iio (0 : ℝ)) := fun {c} hc => by
      have hcomp : (fun y : ℝ => -(c * y)) = Neg.neg ∘ (fun y : ℝ => c * y) := rfl
      rw [hcomp, ← Measure.map_map measurable_neg (measurable_const_mul c),
        map_const_mul_Ioi hc, Measure.map_smul _ measurable_neg.aemeasurable]
      congr 1; refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
        Measure.restrict_apply hs]
      have hpre : Neg.neg ⁻¹' s ∩ Ioi (0 : ℝ) = Neg.neg ⁻¹' (s ∩ Iio (0 : ℝ)) := by ext y; simp
      rw [hpre, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Iio),
        Measure.map_neg_eq_self]
    have hn_map :
        (volume.restrict (Set.pi Set.univ fun _ : Fin n => Ioi (0 : ℝ))).map
          (fun y j => -(b j * y j)) =
        ENNReal.ofReal (∏ j, b j)⁻¹ •
          volume.restrict (Set.pi Set.univ fun _ : Fin n => Iio (0 : ℝ)) := by
      have (j : Fin n) :
          SigmaFinite ((volume.restrict (Ioi (0 : ℝ))).map (fun y => -(b j * y))) :=
        (measurableEmbedding_neg.comp (measurableEmbedding_mulLeft₀ (hb j).ne')).sigmaFinite_map
      have (j : Fin n) : SigmaFinite (ENNReal.ofReal (b j)⁻¹ • volume.restrict (Iio (0 : ℝ))) :=
        sigmaFinite_of_eq (hmap_neg_Ioi (hb j)).symm
      have hmeas_j (j : Fin n) :
          AEMeasurable (fun y : ℝ => -(b j * y)) (volume.restrict (Ioi (0 : ℝ))) :=
        (measurable_neg.comp (measurable_const_mul (b j))).aemeasurable
      rw [volume_pi, Measure.restrict_pi_pi, Measure.pi_map_pi hmeas_j]
      simp_rw [hmap_neg_Ioi (hb _), pi_smul_measure,
        ← ENNReal.ofReal_prod_of_nonneg (fun j _ => (inv_pos.mpr (hb j)).le),
        Finset.prod_inv_distrib, Measure.restrict_pi_pi]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    change ((volume.restrict (Set.pi Set.univ fun _ : Fin m => Ioi (0 : ℝ))).prod
        (volume.restrict (Set.pi Set.univ fun _ : Fin n => Ioi (0 : ℝ)))).map
        (Prod.map (fun x i => a i * x i) (fun y j => -(b j * y j))) = _
    have hTa : Measurable (fun (x : Fin m → ℝ) i => a i * x i) :=
      Measurable.of_eval fun i => by fun_prop
    have hTb : Measurable (fun (y : Fin n → ℝ) j => -(b j * y j)) :=
      Measurable.of_eval fun j => by fun_prop
    rw [← Measure.map_prod_map _ _ hTa hTb, hm_map, hn_map,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Finset.prod_nonneg fun i _ => (ha i).le)),
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  let G : (Fin m → ℝ) × (Fin n → ℝ) → ℝ≥0∞ :=
    {p : (Fin m → ℝ) × (Fin n → ℝ) | 0 < ∑ i, p.1 i + ∑ j, p.2 j}.indicator
      (fun p => ENNReal.ofReal (Real.exp (-∑ i, p.1 i / a i + ∑ j, p.2 j / b j)))
  have hG_meas : Measurable G :=
    (Real.measurable_exp.comp (by fun_prop : Measurable fun p : (Fin m → ℝ) × (Fin n → ℝ) =>
      -∑ i, p.1 i / a i + ∑ j, p.2 j / b j)).ennreal_ofReal.indicator hlt2_meas
  have hcomp_eq : ∀ p,
      {p : (Fin m → ℝ) × (Fin n → ℝ) | ∑ j, b j * p.2 j < ∑ i, a i * p.1 i}.indicator
        (fun p => ENNReal.ofReal (Real.exp (-∑ i, p.1 i - ∑ j, p.2 j))) p = G (T p) := by
    intro ⟨x, y⟩; dsimp only [G, T]
    have hlt_iff : (0 < ∑ i, a i * x i + ∑ j, -(b j * y j)) ↔
        (∑ j, b j * y j < ∑ i, a i * x i) := by
      rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_pos]
    by_cases h : ∑ j, b j * y j < ∑ i, a i * x i
    · rw [indicator_of_mem h, indicator_of_mem (hlt_iff.mpr h)]
      refine congrArg (fun r => ENNReal.ofReal (Real.exp r)) ?_
      simp_rw [mul_div_cancel_left₀ _ (ha _).ne', neg_div, mul_div_cancel_left₀ _ (hb _).ne']
      rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hlt_iff.mp h)]
  have hT_meas : Measurable T :=
    (Measurable.of_eval fun i => by fun_prop).prodMk
      (Measurable.of_eval fun j => by fun_prop)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop),
    hSexp_eq, hSres_eq, inter_comm _ {p | ∑ j, _ < _}, inter_comm _ {p | 0 < _},
    ← Measure.restrict_restrict hlt1_meas, ← Measure.restrict_restrict hlt2_meas,
    ← lintegral_indicator hlt1_meas, ← lintegral_indicator hlt2_meas,
    lintegral_prod_pi_congr Ioi_subset_Ici_self Ioi_subset_Ici_self
      ici_sdiff_ioi_subset ici_sdiff_ioi_subset]
  simp_rw [hcomp_eq]
  rw [← lintegral_map hG_meas hT_meas, hmap_T,
    lintegral_smul_measure, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun i _ => (ha i).le))
      (inv_nonneg.mpr (Finset.prod_nonneg fun j _ => (hb j).le)))]

/-! ### Section 3: Physics Fourier Transform & $n$-Fold Convolution Theorem (Eqs. 4.2–4.3) -/

/-- Physics-convention Fourier transform `(ℱ f)(t) = ∫ x, f(x) e^{-itx} dx`. -/
def fourierTransform (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (-Complex.I * t * x)

theorem fourierTransform_def (f : ℝ → ℂ) (t : ℝ) :
    fourierTransform f t = ∫ x : ℝ, f x * Complex.exp (-Complex.I * t * x) := by rfl

/-- Relationship between the physics Fourier transform and Mathlib's `𝓕 f` (`2π`-normalized). -/
theorem fourierTransform_eq_realFourierIntegral (f : ℝ → ℂ) (t : ℝ) :
    fourierTransform f t = 𝓕 f (t / (2 * Real.pi)) := by
  rw [fourierTransform_def, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]; congr 2
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hreal : -2 * Real.pi * x * (t / (2 * Real.pi)) = -(t * x) := by field_simp
  rw [hreal]; push_cast; ring

/-- Iterated convolution of a list of functions `ℝ → ℂ` with respect to multiplication. -/
def iteratedConv : List (ℝ → ℂ) → (ℝ → ℂ)
  | [] => 0
  | [f] => f
  | f :: g :: rest => f ⋆[ContinuousLinearMap.mul ℂ ℂ] iteratedConv (g :: rest)

theorem iteratedConv_def (fs : List (ℝ → ℂ)) :
    iteratedConv fs =
      match fs with
      | [] => 0
      | [f] => f
      | f :: g :: rest => f ⋆[ContinuousLinearMap.mul ℂ ℂ] iteratedConv (g :: rest) := by
  rcases fs with _ | ⟨f, _ | ⟨g, rest⟩⟩ <;> rfl

@[simp] theorem iteratedConv_nil : iteratedConv [] = 0 := by rfl
@[simp] theorem iteratedConv_singleton (f : ℝ → ℂ) : iteratedConv [f] = f := by rfl
@[simp] theorem iteratedConv_cons_cons (f g : ℝ → ℂ) (fs : List (ℝ → ℂ)) :
    iteratedConv (f :: g :: fs) =
      f ⋆[ContinuousLinearMap.mul ℂ ℂ] iteratedConv (g :: fs) := by rfl

theorem iteratedConv_cons (f : ℝ → ℂ) {fs : List (ℝ → ℂ)} (hne : fs ≠ []) :
    iteratedConv (f :: fs) = f ⋆[ContinuousLinearMap.mul ℂ ℂ] iteratedConv fs := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons g gs => rfl

/-- Iterated convolution of `L¹` functions is `L¹`. -/
theorem integrable_iteratedConv (fs : List (ℝ → ℂ))
    (hL1 : ∀ f ∈ fs, MeasureTheory.Integrable f) :
    MeasureTheory.Integrable (iteratedConv fs) := by
  match fs with
  | [] => rw [iteratedConv_nil]; exact integrable_zero _ _ _
  | [f] => rw [iteratedConv_singleton]; exact hL1 f List.mem_cons_self
  | f :: g :: rest =>
      rw [iteratedConv_cons_cons]
      exact (hL1 f List.mem_cons_self).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
        (integrable_iteratedConv (g :: rest) fun h hh => hL1 h (List.mem_cons_of_mem f hh))

/-- The $n$-fold convolution theorem for the physics Fourier transform. -/
theorem fourierTransform_iteratedConv (fs : List (ℝ → ℂ)) (hne : fs ≠ [])
    (hL1 : ∀ f ∈ fs, MeasureTheory.Integrable f) (t : ℝ) :
    fourierTransform (iteratedConv fs) t = (fs.map fun f => fourierTransform f t).prod := by
  match fs with
  | [] => exact absurd rfl hne
  | [f] => simp
  | f :: g :: rest =>
      have hf : MeasureTheory.Integrable f := hL1 f List.mem_cons_self
      have hrest : ∀ h ∈ g :: rest, MeasureTheory.Integrable h :=
        fun h hh => hL1 h (List.mem_cons_of_mem f hh)
      have hconv : MeasureTheory.Integrable (iteratedConv (g :: rest)) :=
        integrable_iteratedConv (g :: rest) hrest
      rw [iteratedConv_cons_cons, fourierTransform_eq_realFourierIntegral,
        Real.fourier_mul_convolution_eq hf hconv,
        ← fourierTransform_eq_realFourierIntegral, ← fourierTransform_eq_realFourierIntegral,
        fourierTransform_iteratedConv (g :: rest) (List.cons_ne_nil g rest) hrest t]
      simp only [List.map_cons, List.prod_cons]

end

end Papers.arxiv_2211_09709
