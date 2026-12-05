module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.ModulationProperties

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Phase-Space Product Measures and Schwartz Modes on $\mathbb{Z}^n \times \mathbb{T}^n$

This module sets up the phase-space dual group
$(\mathbb{Z}^n \times \mathbb{T}^n)^{\wedge} \simeq \mathbb{T}^n \times \mathbb{Z}^n$,
the product measure on $(\mathbb{Z}^n \times \mathbb{T}^n) \times
(\mathbb{T}^n \times \mathbb{Z}^n)$,
the phase-space Schwartz basis modes $\delta_m \otimes e^{2\pi i r \cdot w}$, and unconditional
Fourier–lattice expansions in $\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$ needed for Section 4
of `arXiv:2202.10791`.

## Main declarations

* `Papers.arxiv_2202_10791.PhaseSpace`, `Papers.arxiv_2202_10791.PhaseDual`,
  `Papers.arxiv_2202_10791.PhasePhase`, `Papers.arxiv_2202_10791.phasePhaseMeas`,
  `Papers.arxiv_2202_10791.PhaseEllP`: product phase spaces and measures on
  $(\mathbb{Z}^n \times \mathbb{T}^n) \times (\mathbb{T}^n \times \mathbb{Z}^n)$.
* `Papers.arxiv_2202_10791.SchwartzPhase.single`,
  `Papers.arxiv_2202_10791.SchwartzPhase.hasSum_single`,
  `Papers.arxiv_2202_10791.SchwartzPhase.eq_tsum_single`: unconditional mode expansion of
  $\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$ and
  $\mathcal{S}'(\mathbb{Z}^n \times \mathbb{T}^n)$ in every Schwartz seminorm.

## Source correspondence

* `main.tex` (`arXiv:2202.10791`):
  * Section 4 (`main.tex:316-397, 418-592`): phase-space STFT and modulation spaces
    $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ for symbols $\varsigma$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

private lemma one_add_l1NormReal_pos {n : ℕ} (k : Lat n) : 0 < 1 + l1NormReal k := by
  linarith [l1NormReal_nonneg k]

/-! ### 1. Phase-Space Product Measures and Dual Phase Space -/

/-- The phase space $\mathbb{Z}^n \times \mathbb{T}^n$. -/
abbrev PhaseSpace (n : ℕ) : Type := Lat n × Torus n

/-- The Pontryagin dual phase space $(\mathbb{Z}^n \times \mathbb{T}^n)^{\wedge} \simeq
\mathbb{T}^n \times \mathbb{Z}^n$. -/
abbrev PhaseDual (n : ℕ) : Type := Torus n × Lat n

/-- The doubled phase space $(\mathbb{Z}^n \times \mathbb{T}^n) \times
(\mathbb{T}^n \times \mathbb{Z}^n)$. -/
abbrev PhasePhase (n : ℕ) : Type := PhaseSpace n × PhaseDual n

/-- Sequence space $\ell^p(\mathbb{Z}^n \times \mathbb{Z}^n)$ indexing phase-space Fourier modes. -/
abbrev PhaseEllP (n : ℕ) (p : ℝ≥0∞) : Type := lp (fun _ : Lat n × Lat n ↦ ℂ) p

/-- Product Haar measure on $\mathbb{T}^n \times \mathbb{Z}^n$. -/
def phaseDualMeas (n : ℕ) : Measure (PhaseDual n) :=
  (volume : Measure (Torus n)).prod (Measure.count : Measure (Lat n))

theorem phaseDualMeas_def (n : ℕ) :
    phaseDualMeas n = (volume : Measure (Torus n)).prod (Measure.count : Measure (Lat n)) := by
  rw [phaseDualMeas]

instance instSigmaFinite_phaseDualMeas (n : ℕ) : SigmaFinite (phaseDualMeas n) := by
  rw [phaseDualMeas_def]
  infer_instance

/-- Product Haar measure on $(\mathbb{Z}^n \times \mathbb{T}^n) \times
(\mathbb{T}^n \times \mathbb{Z}^n)$. -/
def phasePhaseMeas (n : ℕ) : Measure (PhasePhase n) :=
  (phaseMeas n).prod (phaseDualMeas n)

theorem phasePhaseMeas_def (n : ℕ) :
    phasePhaseMeas n = (phaseMeas n).prod (phaseDualMeas n) := by
  rw [phasePhaseMeas]

instance instSigmaFinite_phasePhaseMeas (n : ℕ) : SigmaFinite (phasePhaseMeas n) := by
  rw [phasePhaseMeas_def]
  infer_instance

theorem lintegral_phaseDualMeas {n : ℕ} {f : PhaseDual n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂phaseDualMeas n = ∑' l : Lat n, ∫⁻ ξ : Torus n, f (ξ, l) := by
  rw [phaseDualMeas_def, lintegral_prod _ hf.aemeasurable,
    lintegral_lintegral_swap (f := fun ξ l ↦ f (ξ, l)) hf.aemeasurable, lintegral_count]

theorem lintegral_phasePhaseMeas {n : ℕ} {f : PhasePhase n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Z, f Z ∂phasePhaseMeas n =
      ∑' p : Lat n × Lat n, ∫⁻ q : Torus n × Torus n, f ((p.1, q.1), (q.2, p.2)) := by
  rw [phasePhaseMeas_def, lintegral_prod _ hf.aemeasurable]
  have hm1 : Measurable fun a : PhaseSpace n ↦ ∫⁻ b : PhaseDual n, f (a, b) ∂phaseDualMeas n :=
    hf.lintegral_prod_right'
  rw [lintegral_phaseMeas hm1]
  have hinner : ∀ (m₀ : Lat n) (w₀ : Torus n),
      (∫⁻ b : PhaseDual n, f ((m₀, w₀), b) ∂phaseDualMeas n) =
        ∑' l : Lat n, ∫⁻ ξ : Torus n, f ((m₀, w₀), (ξ, l)) := fun m₀ w₀ ↦ by
    refine lintegral_phaseDualMeas (hf.comp (measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  have hcomm : ∀ m₀ : Lat n,
      (∫⁻ w₀ : Torus n, ∑' l : Lat n, ∫⁻ ξ : Torus n, f ((m₀, w₀), (ξ, l))) =
        ∑' l : Lat n, ∫⁻ w₀ : Torus n, ∫⁻ ξ : Torus n, f ((m₀, w₀), (ξ, l)) := fun m₀ ↦
    lintegral_tsum fun l ↦
      ((hf.comp ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_snd.prodMk measurable_const))).lintegral_prod_right').aemeasurable
  simp_rw [hcomm]
  rw [tsum_prod' (f := fun p : Lat n × Lat n ↦
    ∫⁻ q : Torus n × Torus n, f ((p.1, q.1), (q.2, p.2)))]
  refine tsum_congr fun m₀ ↦ tsum_congr fun l ↦ ?_
  symm
  refine lintegral_prod _ ?_
  exact (hf.comp ((measurable_const.prodMk measurable_fst).prodMk
    (measurable_snd.prodMk measurable_const))).aemeasurable

theorem eLpNorm_phasePhaseMeas_eq {n : ℕ} {f : PhasePhase n → ℂ} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f (phasePhaseMeas n)) (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm f p (phasePhaseMeas n) =
      (∑' q : Lat n × Lat n, ∫⁻ u : Torus n × Torus n,
        ‖f ((q.1, u.1), (u.2, q.2))‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  let g : PhasePhase n → ℂ := hf.mk f
  have hg : Measurable g := hf.stronglyMeasurable_mk.measurable
  have hae : f =ᵐ[phasePhaseMeas n] g := hf.ae_eq_mk
  have heLp : eLpNorm f p (phasePhaseMeas n) = eLpNorm g p (phasePhaseMeas n) :=
    eLpNorm_congr_ae hae
  let S : Set (PhasePhase n) := toMeasurable (phasePhaseMeas n) {Z | f Z ≠ g Z}
  have hS_meas : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS_zero : phasePhaseMeas n S = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp hae
  have hlin0 : ∫⁻ Z, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) Z ∂phasePhaseMeas n = 0 := by
    rw [lintegral_indicator hS_meas, setLIntegral_one, hS_zero]
  rw [lintegral_phasePhaseMeas (measurable_const.indicator hS_meas)] at hlin0
  have hae_slice : ∀ q : Lat n × Lat n,
      (fun u : Torus n × Torus n ↦ f ((q.1, u.1), (u.2, q.2))) =ᵐ[(volume : Measure (Torus n)).prod
        (volume : Measure (Torus n))]
      fun u : Torus n × Torus n ↦ g ((q.1, u.1), (u.2, q.2)) := fun q ↦ by
    have hq0 : ∫⁻ u : Torus n × Torus n,
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((q.1, u.1), (u.2, q.2)) = 0 :=
      (tsum_eq_zero_iff.mp hlin0) q
    have hslice_meas : MeasurableSet {u : Torus n × Torus n | ((q.1, u.1), (u.2, q.2)) ∈ S} :=
      hS_meas.preimage ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_snd.prodMk measurable_const))
    have hvol0 : (volume.prod volume)
        {u : Torus n × Torus n | ((q.1, u.1), (u.2, q.2)) ∈ S} = 0 := by
      rw [← setLIntegral_one, ← lintegral_indicator hslice_meas]
      convert hq0 using 1
      refine lintegral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : ((q.1, u.1), (u.2, q.2)) ∈ S <;> simp [Set.indicator, hu]
    have hsub : {u : Torus n × Torus n |
          f ((q.1, u.1), (u.2, q.2)) ≠ g ((q.1, u.1), (u.2, q.2))} ⊆
        {u : Torus n × Torus n | ((q.1, u.1), (u.2, q.2)) ∈ S} := fun u hu ↦
      subset_toMeasurable (phasePhaseMeas n) {Z | f Z ≠ g Z} hu
    filter_upwards [ae_iff.mpr (measure_mono_null hsub hvol0)] with u hu
    simpa only [Set.mem_ofPred_eq, not_not] using hu
  rw [heLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg.aestronglyMeasurable,
    lintegral_phasePhaseMeas (hg.eNorm.pow_const p.toReal)]
  congr 1
  refine tsum_congr fun q ↦ ?_
  refine lintegral_congr_ae ?_
  filter_upwards [hae_slice q] with u hu
  rw [hu]

/-! ### 2. Phase-Space Schwartz Modes and Expansions -/

theorem mFourier_neg_torus {n : ℕ} (r : Lat n) (w : Torus n) :
    UnitAddTorus.mFourier r (-w) = UnitAddTorus.mFourier (-r) w := by
  have h1 : UnitAddTorus.mFourier r (-w) * UnitAddTorus.mFourier r w = 1 := by
    rw [← UnitAddTorus.mFourier_apply_add, neg_add_cancel]
    simp [UnitAddTorus.mFourier]
  have h2 : UnitAddTorus.mFourier (-r) w * UnitAddTorus.mFourier r w = 1 := by
    rw [← UnitAddTorus.mFourier_add, neg_add_cancel]
    simp [UnitAddTorus.mFourier]
  have hne : UnitAddTorus.mFourier r w ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

theorem conj_mFourier {n : ℕ} (r : Lat n) (w : Torus n) :
    conj (UnitAddTorus.mFourier r w) = UnitAddTorus.mFourier (-r) w := by
  have h1 : conj (UnitAddTorus.mFourier r w) * UnitAddTorus.mFourier r w = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      UnitAddTorus.norm_mFourier_apply, one_pow, Complex.ofReal_one]
  have h2 : UnitAddTorus.mFourier (-r) w * UnitAddTorus.mFourier r w = 1 := by
    rw [← UnitAddTorus.mFourier_add, neg_add_cancel]
    simp [UnitAddTorus.mFourier]
  have hne : UnitAddTorus.mFourier r w ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- Phase-space Fourier–lattice mode $\delta_m \otimes e^{2\pi i r \cdot w}$ in
$\mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$. -/
def SchwartzPhase.single {n : ℕ} (m r : Lat n) : SchwartzPhase n where
  toFun k w := if k = m then UnitAddTorus.mFourier r w else 0
  contDiff' k := by
    by_cases hk : k = m
    · simp only [hk, ↓reduceIte]
      exact TauCeti.UnitAddTorus.contDiff_mFourier_coe r
    · simp only [hk, ↓reduceIte]
      exact contDiff_const
  decay' j d := by
    refine ⟨(1 + l1NormReal m) ^ j * (2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ d,
      fun k x ↦ ?_⟩
    by_cases hk : k = m
    · subst hk
      simp only [↓reduceIte]
      have hm0 : 0 ≤ (1 + l1NormReal k) ^ j := pow_nonneg (one_add_l1NormReal_pos k).le j
      exact mul_le_mul_of_nonneg_left (TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le
        r d x) hm0
    · simp only [hk, ↓reduceIte]
      have h0 : iteratedFDeriv ℝ d (fun _ : Fin n → ℝ ↦ (0 : ℂ)) x = 0 := by
        rcases d with _ | d
        · ext; simp
        · simp
      rw [h0, norm_zero, mul_zero]
      have hpi : 0 ≤ (2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ d := by positivity
      exact mul_nonneg (pow_nonneg (one_add_l1NormReal_pos m).le j) hpi

@[simp]
theorem SchwartzPhase.single_apply {n : ℕ} (m r k : Lat n) (w : Torus n) :
    SchwartzPhase.single m r k w = if k = m then UnitAddTorus.mFourier r w else 0 := by
  change (SchwartzPhase.single m r).toFun k w = _
  rw [SchwartzPhase.single]

private lemma schwartzPhase_single_seminorm_le {n : ℕ} (j k : ℕ) (m r : Lat n) :
    schwartzPhaseSeminorm n (j, k) (SchwartzPhase.single m r) ≤
      (1 + l1NormReal m) ^ j * (2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ k := by
  rw [schwartzPhaseSeminorm_apply]
  refine ciSup_le fun ⟨u, x⟩ ↦ ?_
  by_cases hu : u = m
  · subst hu
    have heq : (fun y : Fin n → ℝ ↦
          SchwartzPhase.single u r u fun i ↦ (y i : UnitAddCircle)) =
        fun y : Fin n → ℝ ↦ UnitAddTorus.mFourier r fun i ↦ (y i : UnitAddCircle) := by
      funext y; simp [SchwartzPhase.single_apply]
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le r k x)
      (pow_nonneg (one_add_l1NormReal_pos u).le j)
  · have heq : (fun y : Fin n → ℝ ↦
          SchwartzPhase.single m r u fun i ↦ (y i : UnitAddCircle)) = 0 := by
      funext y; simp [SchwartzPhase.single_apply, hu]
    rw [heq]
    have h0 : iteratedFDeriv ℝ k (0 : (Fin n → ℝ) → ℂ) x = 0 := by
      rcases k with _ | k
      · ext; simp
      · simp
    rw [h0, norm_zero, mul_zero]
    have hm := one_add_l1NormReal_pos m
    positivity

theorem SchwartzPhase.summable_mFourierCoeff_weighted {n : ℕ} (G : SchwartzPhase n) (j k : ℕ) :
    Summable fun p : Lat n × Lat n ↦
      ‖UnitAddTorus.mFourierCoeff (G p.1) p.2‖ *
        ((1 + l1NormReal p.1) ^ j * (2 * Real.pi * ∑ i : Fin n, |(p.2 i : ℝ)|) ^ k) := by
  obtain ⟨C, hC⟩ := G.decay (j + n + 1) (n + k + 1)
  obtain ⟨C₀, hC₀⟩ := G.decay (j + n + 1) 0
  have hC0 : 0 ≤ C := by
    have h0 := one_add_l1NormReal_pos (0 : Lat n)
    exact (mul_nonneg (by positivity) (norm_nonneg _)).trans (hC 0 0)
  have hC₀0 : 0 ≤ C₀ := by
    have h0 := one_add_l1NormReal_pos (0 : Lat n)
    exact (mul_nonneg (by positivity) (norm_nonneg _)).trans (hC₀ 0 0)
  let N : ℝ := max C₀ ((n : ℝ) ^ k * C / (2 * Real.pi) ^ (n + 1))
  let C' : ℝ := 2 ^ (n + 1) * N
  have hN0 : 0 ≤ N := le_max_of_le_left hC₀0
  let a : Lat n → ℝ := fun m ↦ ((1 + l1NormReal m) ^ (n + 1))⁻¹
  let b : Lat n → ℝ := fun r ↦ ((1 + ‖r‖) ^ (n + 1))⁻¹
  have ha : Summable fun m : Lat n ↦ C' * a m :=
    (summable_inv_one_add_l1NormReal_pow n).mul_left C'
  have hb : Summable b := by
    simpa [b] using TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin n)
  have hprod : Summable fun p : Lat n × Lat n ↦ (C' * a p.1) * b p.2 :=
    Summable.mul_of_nonneg ha hb
      (fun m ↦ by have hm := one_add_l1NormReal_pos m; positivity)
      (fun _ ↦ by positivity)
  refine Summable.of_nonneg_of_le (fun ⟨m, r⟩ ↦ by
    have hm := one_add_l1NormReal_pos m
    positivity) (fun ⟨m, r⟩ ↦ ?_) hprod
  have hm_pos := one_add_l1NormReal_pos m
  have ha_nonneg : 0 ≤ a m := by simp only [a]; positivity
  have hm_pow : (1 + l1NormReal m) ^ (j + n + 1) =
      (1 + l1NormReal m) ^ j * (1 + l1NormReal m) ^ (n + 1) := by ring
  by_cases hr : r = 0
  · subst hr
    have hb0 : b (0 : Lat n) = 1 := by simp [b]
    have hsup0 : ∀ w : Torus n, ‖G m w‖ ≤ C₀ / (1 + l1NormReal m) ^ (j + n + 1) := by
      intro w
      obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe w
      have h0 := hC₀ m x
      simp only [norm_iteratedFDeriv_zero] at h0
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact h0
    have h0 := TauCeti.UnitAddTorus.norm_mFourierCoeff_le hsup0 (0 : Lat n)
    rw [hb0, mul_one]
    have hfac : ‖UnitAddTorus.mFourierCoeff (G m) 0‖ * (1 + l1NormReal m) ^ j ≤ C₀ * a m := by
      rw [div_eq_mul_inv, hm_pow, mul_inv] at h0
      calc ‖UnitAddTorus.mFourierCoeff (G m) 0‖ * (1 + l1NormReal m) ^ j
          ≤ (C₀ * (((1 + l1NormReal m) ^ j)⁻¹ * a m)) * (1 + l1NormReal m) ^ j :=
            mul_le_mul_of_nonneg_right h0 (by positivity)
        _ = C₀ * a m := by field_simp [hm_pos.ne']
    rcases k with _ | k
    · simp only [pow_zero, mul_one]
      calc ‖UnitAddTorus.mFourierCoeff (G m) 0‖ * (1 + l1NormReal m) ^ j
          ≤ C₀ * a m := hfac
        _ ≤ N * a m := mul_le_mul_of_nonneg_right (le_max_left _ _) ha_nonneg
        _ ≤ (2 ^ (n + 1) * N) * a m :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hN0 (one_le_pow₀ (by norm_num)))
              ha_nonneg
    · simp only [Pi.zero_apply, Int.cast_zero, abs_zero, Finset.sum_const_zero, mul_zero,
        zero_pow (Nat.succ_ne_zero k), mul_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hN0) ha_nonneg
  · have hr1 : 1 ≤ ‖r‖ := by
      have hne : ∃ i : Fin n, r i ≠ 0 := by
        by_contra h
        push Not at h
        exact hr (funext h)
      obtain ⟨i, hi⟩ := hne
      have h1 : (1 : ℝ) ≤ |(r i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
      calc (1 : ℝ) ≤ |(r i : ℝ)| := h1
        _ = ‖r i‖ := (Int.norm_eq_abs _).symm
        _ ≤ ‖r‖ := norm_le_pi_norm r i
    have hrpos : 0 < ‖r‖ := by linarith
    have h2 : 1 + ‖r‖ ≤ 2 * ‖r‖ := by linarith
    have hkm : ∀ x : Fin n → ℝ,
        ‖iteratedFDeriv ℝ (n + k + 1)
          (fun y : Fin n → ℝ ↦ G m fun i ↦ (y i : UnitAddCircle)) x‖ ≤
          C / (1 + l1NormReal m) ^ (j + n + 1) := fun x ↦ by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hC m x
    have hdecay := TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le
      ((G.contDiff m).of_le (mod_cast le_top)) hkm r
    have hsum_abs : ∑ i : Fin n, |(r i : ℝ)| ≤ (n : ℝ) * ‖r‖ := by
      calc ∑ i : Fin n, |(r i : ℝ)|
          ≤ ∑ _i : Fin n, ‖r‖ := Finset.sum_le_sum fun i _ ↦ by
            simpa [Int.norm_eq_abs] using norm_le_pi_norm r i
        _ = (n : ℝ) * ‖r‖ := by simp
    have h1r : (2 ^ (n + 1) * ‖r‖ ^ (n + 1))⁻¹ ≤ b r := by
      refine inv_anti₀ (by positivity) ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h2 _
    have hmul_pow : (2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ k ≤
        (n : ℝ) ^ k * (2 * Real.pi * ‖r‖) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by
        calc 2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|
            ≤ 2 * Real.pi * ((n : ℝ) * ‖r‖) :=
              mul_le_mul_of_nonneg_left hsum_abs (by positivity)
          _ = (n : ℝ) * (2 * Real.pi * ‖r‖) := by ring) k
    have hnorm_le : ‖UnitAddTorus.mFourierCoeff (G m) r‖ *
          ((1 + l1NormReal m) ^ j * (2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ k) ≤
        ((n : ℝ) ^ k * C / (2 * Real.pi) ^ (n + 1)) * a m * (‖r‖ ^ (n + 1))⁻¹ := by
      have hppos : (0 : ℝ) < (2 * Real.pi * ‖r‖) ^ (n + k + 1) := by positivity
      have hpow_split : (2 * Real.pi * ‖r‖) ^ (n + k + 1) =
          (2 * Real.pi) ^ (n + 1) * ‖r‖ ^ (n + 1) * (2 * Real.pi * ‖r‖) ^ k := by ring
      calc ‖UnitAddTorus.mFourierCoeff (G m) r‖ *
              ((1 + l1NormReal m) ^ j * (2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ k)
          ≤ ‖UnitAddTorus.mFourierCoeff (G m) r‖ *
              ((1 + l1NormReal m) ^ j * ((n : ℝ) ^ k * (2 * Real.pi * ‖r‖) ^ k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul_pow (by positivity))
              (norm_nonneg _)
        _ = ((2 * Real.pi * ‖r‖) ^ (n + k + 1) * ‖UnitAddTorus.mFourierCoeff (G m) r‖) *
              ((1 + l1NormReal m) ^ j * (n : ℝ) ^ k *
                ((2 * Real.pi) ^ (n + 1) * ‖r‖ ^ (n + 1))⁻¹) := by
            rw [hpow_split]
            field_simp [Real.pi_pos.ne', hrpos.ne']
        _ ≤ (C / (1 + l1NormReal m) ^ (j + n + 1)) *
              ((1 + l1NormReal m) ^ j * (n : ℝ) ^ k *
                ((2 * Real.pi) ^ (n + 1) * ‖r‖ ^ (n + 1))⁻¹) :=
            mul_le_mul_of_nonneg_right hdecay (by positivity)
        _ = ((n : ℝ) ^ k * C / (2 * Real.pi) ^ (n + 1)) * a m * (‖r‖ ^ (n + 1))⁻¹ := by
            simp only [a, hm_pow]
            field_simp [hm_pos.ne', Real.pi_pos.ne', hrpos.ne']
    calc ‖UnitAddTorus.mFourierCoeff (G m) r‖ *
            ((1 + l1NormReal m) ^ j * (2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ k)
        ≤ ((n : ℝ) ^ k * C / (2 * Real.pi) ^ (n + 1)) * a m * (‖r‖ ^ (n + 1))⁻¹ := hnorm_le
      _ ≤ N * a m * (‖r‖ ^ (n + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) ha_nonneg) (by positivity)
      _ = (C' * a m) * (2 ^ (n + 1) * ‖r‖ ^ (n + 1))⁻¹ := by
          simp only [C']; field_simp [Real.pi_pos.ne', hrpos.ne']
      _ ≤ (C' * a m) * b r := mul_le_mul_of_nonneg_left h1r (by positivity)

theorem SchwartzPhaseDual.poly_bound {n : ℕ} (ς : SchwartzPhaseDual n) :
    ∃ (J K : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ m r : Lat n, ‖ς (SchwartzPhase.single m r)‖ ≤
        C * (1 + l1NormReal m) ^ J * (1 + 2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ K := by
  have hpre : ς ⁻¹' Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : SchwartzPhase n) := by
    have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (ς 0) := by
      rw [map_zero]; exact Metric.ball_mem_nhds 0 one_pos
    exact ς.continuous.continuousAt.preimage_mem_nhds hball
  rw [(withSeminorms_schwartzPhase n).mem_nhds_iff] at hpre
  obtain ⟨s, r₀, hr₀, hsub⟩ := hpre
  let J : ℕ := s.sup Prod.fst
  let K : ℕ := s.sup Prod.snd
  refine ⟨J, K, 2 / r₀, by positivity, fun m r ↦ ?_⟩
  let φ := SchwartzPhase.single m r
  set M : ℝ := s.sup (schwartzPhaseSeminormFamily n) φ
  have hM0 : 0 ≤ M := apply_nonneg _ _
  have hφ_bound : ∀ jk ∈ s, schwartzPhaseSeminormFamily n jk φ ≤
      (1 + l1NormReal m) ^ J * (1 + 2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ K := by
    intro jk hjk
    rw [schwartzPhaseSeminormFamily_apply]
    have h1 := schwartzPhase_single_seminorm_le jk.1 jk.2 m r
    have hJ : jk.1 ≤ J := Finset.le_sup (f := Prod.fst) hjk
    have hK : jk.2 ≤ K := Finset.le_sup (f := Prod.snd) hjk
    have hm1 : 1 ≤ 1 + l1NormReal m := by linarith [l1NormReal_nonneg m]
    have hp1 : (1 + l1NormReal m) ^ jk.1 ≤ (1 + l1NormReal m) ^ J :=
      pow_le_pow_right₀ hm1 hJ
    have ha : 0 ≤ 2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)| := by positivity
    have hp2 : (2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ jk.2 ≤
        (1 + 2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ K :=
      (pow_le_pow_left₀ ha (by linarith) jk.2).trans (pow_le_pow_right₀ (by linarith) hK)
    exact h1.trans (mul_le_mul hp1 hp2 (by positivity) (by positivity))
  have hM_le : M ≤ (1 + l1NormReal m) ^ J * (1 + 2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ K := by
    have hnn : ∀ t : Finset (ℕ × ℕ), t ⊆ s → t.sup (schwartzPhaseSeminormFamily n) φ ≤
        (1 + l1NormReal m) ^ J * (1 + 2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ K := by
      intro t ht
      classical
      induction t using Finset.induction_on with
      | empty =>
          simp only [Finset.sup_empty, Seminorm.coe_bot, Pi.zero_apply]
          have hm := one_add_l1NormReal_pos m
          positivity
      | @insert a t ha ih =>
        rw [Finset.sup_insert, Seminorm.sup_apply]
        exact sup_le (hφ_bound a (ht (Finset.mem_insert_self a t)))
          (ih fun b hb ↦ ht (Finset.mem_insert_of_mem hb))
    exact hnn s Set.Subset.rfl
  have hbound : ‖ς φ‖ ≤ (2 / r₀) * M := by
    rcases eq_or_lt_of_le hM0 with hM_zero | hM_pos
    · have hς0 : ‖ς φ‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖ς φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        let t : ℂ := ((2 / ‖ς φ‖ : ℝ) : ℂ)
        have hsmul : t • φ ∈ (s.sup (schwartzPhaseSeminormFamily n)).ball 0 r₀ := by
          change s.sup (schwartzPhaseSeminormFamily n) (t • φ - 0) < r₀
          rw [sub_zero, map_smul_eq_mul]
          change ‖t‖ * M < r₀
          rw [← hM_zero, mul_zero]
          exact hr₀
        have hmem := hsub hsmul
        simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, smul_eq_mul,
          norm_mul, t, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 / ‖ς φ‖)] at hmem
        have h2 : (2 / ‖ς φ‖) * ‖ς φ‖ = 2 := div_mul_cancel₀ 2 hpos.ne'
        linarith
      rw [hς0, mul_nonneg_iff]; left; exact ⟨by positivity, hM0⟩
    · let c : ℂ := ((r₀ / (2 * M) : ℝ) : ℂ)
      have hcpos : 0 < r₀ / (2 * M) := by positivity
      have hsmul : c • φ ∈ (s.sup (schwartzPhaseSeminormFamily n)).ball 0 r₀ := by
        change s.sup (schwartzPhaseSeminormFamily n) (c • φ - 0) < r₀
        rw [sub_zero, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
        change r₀ / (2 * M) * M < r₀
        have hmul : r₀ / (2 * M) * M = r₀ / 2 := by field_simp [hM_pos.ne']
        linarith
      have hmem := hsub hsmul
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, smul_eq_mul,
        norm_mul, c, Complex.norm_real, Real.norm_of_nonneg hcpos.le] at hmem
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)] at hmem
      have : r₀ * ‖ς φ‖ ≤ 2 * M := hmem.le
      calc ‖ς φ‖ = (r₀ * ‖ς φ‖) / r₀ := by field_simp [hr₀.ne']
        _ ≤ (2 * M) / r₀ := div_le_div_of_nonneg_right this hr₀.le
        _ = (2 / r₀) * M := by ring
  calc ‖ς φ‖ ≤ (2 / r₀) * M := hbound
    _ ≤ (2 / r₀) * ((1 + l1NormReal m) ^ J *
          (1 + 2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ K) :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
    _ = (2 / r₀) * (1 + l1NormReal m) ^ J *
          (1 + 2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ K := by ring

private lemma schwartzPhase_finset_sum_apply {α : Type*} {n : ℕ} (t : Finset α)
    (f : α → SchwartzPhase n) (m : Lat n) (w : Torus n) :
    (∑ a ∈ t, f a) m w = ∑ a ∈ t, f a m w := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem SchwartzPhase.tendsto_finset_sum_single {n : ℕ} (G : SchwartzPhase n) :
    Tendsto (fun s : Finset (Lat n × Lat n) ↦
      ∑ p ∈ s, UnitAddTorus.mFourierCoeff (G p.1) p.2 • SchwartzPhase.single p.1 p.2)
      atTop (𝓝 G) := by
  rw [(withSeminorms_schwartzPhase n).tendsto_nhds]
  intro ⟨j, k⟩ ε hε
  let w : Lat n × Lat n → ℝ := fun p ↦
    ‖UnitAddTorus.mFourierCoeff (G p.1) p.2‖ *
      ((1 + l1NormReal p.1) ^ j * (2 * Real.pi * ∑ i : Fin n, |(p.2 i : ℝ)|) ^ k)
  have hw0 : ∀ p : Lat n × Lat n, 0 ≤ w p := fun p ↦
    mul_nonneg (norm_nonneg _)
      (mul_nonneg (pow_nonneg (one_add_l1NormReal_pos p.1).le j) (by positivity))
  have hw_sum : Summable w := G.summable_mFourierCoeff_weighted j k
  have htail : Tendsto (fun s : Finset (Lat n × Lat n) ↦
      (∑' p : Lat n × Lat n, w p) - ∑ p ∈ s, w p) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∑' p, w p)).sub hw_sum.hasSum
  have hlt := htail.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_atTop] at hlt ⊢
  obtain ⟨s₀, hs₀⟩ := hlt
  refine ⟨s₀, fun s hs ↦ ?_⟩
  rw [schwartzPhaseSeminormFamily_apply, schwartzPhaseSeminorm_apply]
  have hbound : (⨆ q : Lat n × (Fin n → ℝ), (1 + l1NormReal q.1) ^ j *
      ‖iteratedFDeriv ℝ k (fun y : Fin n → ℝ ↦
        (∑ p ∈ s, UnitAddTorus.mFourierCoeff (G p.1) p.2 •
          SchwartzPhase.single p.1 p.2 - G) q.1 fun i ↦ (y i : UnitAddCircle)) q.2‖) ≤
      (∑' p : Lat n × Lat n, w p) - ∑ p ∈ s₀, w p := by
    refine ciSup_le fun ⟨m, x⟩ ↦ ?_
    let s_m : Finset (Lat n) := (s.filter fun p : Lat n × Lat n ↦ p.1 = m).image Prod.snd
    have hs_eq : ∀ y : Fin n → ℝ,
        (∑ p ∈ s, UnitAddTorus.mFourierCoeff (G p.1) p.2 •
          SchwartzPhase.single p.1 p.2) m (fun i ↦ (y i : UnitAddCircle)) =
        ∑ r ∈ s_m, UnitAddTorus.mFourierCoeff (G m) r •
          UnitAddTorus.mFourier r fun i ↦ (y i : UnitAddCircle) := by
      intro y
      rw [schwartzPhase_finset_sum_apply]
      have hmap : ∀ (t : Finset (Lat n × Lat n)),
          (∑ p ∈ t, (UnitAddTorus.mFourierCoeff (G p.1) p.2 •
            SchwartzPhase.single p.1 p.2) m fun i ↦ (y i : UnitAddCircle)) =
          ∑ p ∈ t with p.1 = m, UnitAddTorus.mFourierCoeff (G m) p.2 •
            UnitAddTorus.mFourier p.2 fun i ↦ (y i : UnitAddCircle) := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.filter_insert]
          split_ifs with ham
          · subst ham
            rw [Finset.sum_insert (by simp [ha]), ← ih]
            simp [SchwartzPhase.smul_apply, SchwartzPhase.single_apply]
          · rw [← ih]
            simp [SchwartzPhase.smul_apply, SchwartzPhase.single_apply, Ne.symm ham]
      rw [hmap s]
      refine (Finset.sum_image (f := fun r : Lat n ↦ UnitAddTorus.mFourierCoeff (G m) r •
          UnitAddTorus.mFourier r fun i ↦ (y i : UnitAddCircle)) ?_).symm
      intro p hp q hq hpq
      have hp1 : p.1 = m := (Finset.mem_filter.mp hp).2
      have hq1 : q.1 = m := (Finset.mem_filter.mp hq).2
      exact Prod.ext (hp1.trans hq1.symm) hpq
    have hK : Fintype.card (Fin n) + k < n + k + 1 := by simp
    have htsum_G := TauCeti.UnitAddTorus.iteratedFDeriv_eq_tsum_mFourier hK
      ((G.contDiff m).of_le (mod_cast le_top)) x
    let e : Lat n → (Fin n → ℝ) → ℂ := fun r y ↦
      UnitAddTorus.mFourierCoeff (G m) r • UnitAddTorus.mFourier r fun i ↦ (y i : UnitAddCircle)
    have he_diff : ∀ r : Lat n, ContDiff ℝ k (e r) := fun r ↦
      ((TauCeti.UnitAddTorus.contDiff_mFourier_coe r).const_smul _).of_le (mod_cast le_top)
    have hsum_e_norm : Summable fun r : Lat n ↦ ‖iteratedFDeriv ℝ k (e r) x‖ := by
      have hw_m : Summable fun r : Lat n ↦ w (m, r) :=
        hw_sum.comp_injective fun r₁ r₂ hr ↦ (Prod.mk.inj hr).2
      refine hw_m.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ ?_
      rw [iteratedFDeriv_const_smul_apply'
        ((TauCeti.UnitAddTorus.contDiff_mFourier_coe r).contDiffAt.of_le
          (mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))), norm_smul]
      have h1 : 1 ≤ (1 + l1NormReal m) ^ j :=
        one_le_pow₀ (by linarith [l1NormReal_nonneg m])
      calc ‖UnitAddTorus.mFourierCoeff (G m) r‖ *
              ‖iteratedFDeriv ℝ k
                (fun y ↦ UnitAddTorus.mFourier r fun i ↦ (y i : UnitAddCircle)) x‖
          ≤ ‖UnitAddTorus.mFourierCoeff (G m) r‖ *
              (2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ k :=
            mul_le_mul_of_nonneg_left
              (TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le r k x) (norm_nonneg _)
        _ ≤ ‖UnitAddTorus.mFourierCoeff (G m) r‖ *
              ((1 + l1NormReal m) ^ j * (2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ k) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1) (norm_nonneg _)
    have hsum_e : Summable fun r : Lat n ↦ iteratedFDeriv ℝ k (e r) x := hsum_e_norm.of_norm
    have hdiff_eval : iteratedFDeriv ℝ k (fun y : Fin n → ℝ ↦
          (∑ p ∈ s, UnitAddTorus.mFourierCoeff (G p.1) p.2 •
            SchwartzPhase.single p.1 p.2 - G) m fun i ↦ (y i : UnitAddCircle)) x =
        ∑ r ∈ s_m, iteratedFDeriv ℝ k (e r) x - ∑' r : Lat n, iteratedFDeriv ℝ k (e r) x := by
      have hfun_eq : (fun y : Fin n → ℝ ↦
            (∑ p ∈ s, UnitAddTorus.mFourierCoeff (G p.1) p.2 •
              SchwartzPhase.single p.1 p.2 - G) m fun i ↦ (y i : UnitAddCircle)) =
          (fun y ↦ ∑ r ∈ s_m, e r y) -
            (fun y ↦ G m fun i ↦ (y i : UnitAddCircle)) := by
        funext y
        rw [Pi.sub_apply, SchwartzPhase.sub_apply, hs_eq y]
      rw [hfun_eq, iteratedFDeriv_sub_apply
        (ContDiff.sum fun r _ ↦ he_diff r).contDiffAt
        ((G.contDiff m).contDiffAt.of_le (mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))),
        htsum_G]
      congr 1
      exact (congrFun (iteratedFDeriv_sum fun r _ ↦ he_diff r) x).trans
        (Finset.sum_apply _ _ _)
    have hsub_tsum :
        ∑ r ∈ s_m, iteratedFDeriv ℝ k (e r) x - ∑' r : Lat n, iteratedFDeriv ℝ k (e r) x =
        -(∑' r : Lat n, if r ∈ s_m then 0 else iteratedFDeriv ℝ k (e r) x) := by
      have hsum1 : Summable fun r : Lat n ↦ if r ∈ s_m then iteratedFDeriv ℝ k (e r) x else 0 :=
        summable_of_ne_finset_zero (s := s_m) fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hr
      have hsum2 : Summable fun r : Lat n ↦ if r ∈ s_m then 0 else iteratedFDeriv ℝ k (e r) x :=
        hsum_e_norm.of_norm_bounded fun r ↦ by
          by_cases hr : r ∈ s_m <;> simp [hr]
      have heq_f : (fun r : Lat n ↦ iteratedFDeriv ℝ k (e r) x) =
          fun r ↦ (if r ∈ s_m then iteratedFDeriv ℝ k (e r) x else 0) +
            (if r ∈ s_m then 0 else iteratedFDeriv ℝ k (e r) x) := by
        funext r; split_ifs <;> simp
      have hfin_eq : (∑' r : Lat n, if r ∈ s_m then iteratedFDeriv ℝ k (e r) x else 0) =
          ∑ r ∈ s_m, iteratedFDeriv ℝ k (e r) x := by
        rw [tsum_eq_sum (s := s_m) fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hr]
        exact Finset.sum_congr rfl fun r hr ↦ ite_eq_left_iff.mpr fun h ↦ absurd hr h
      have hadd := hsum1.tsum_add hsum2
      rw [← heq_f, hfin_eq] at hadd
      rw [hadd]
      abel
    have hnorm_sum : Summable fun r : Lat n ↦
        ‖if r ∈ s_m then 0 else iteratedFDeriv ℝ k (e r) x‖ := by
      have hsub_w : Summable fun r : Lat n ↦ w (m, r) :=
        hw_sum.comp_injective fun r₁ r₂ hr ↦ (Prod.mk.inj hr).2
      refine hsub_w.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ ?_
      split_ifs
      · rw [norm_zero]; exact hw0 (m, r)
      · rw [iteratedFDeriv_const_smul_apply'
          ((TauCeti.UnitAddTorus.contDiff_mFourier_coe r).contDiffAt.of_le
            (mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))), norm_smul]
        have h1 : 1 ≤ (1 + l1NormReal m) ^ j :=
          one_le_pow₀ (by linarith [l1NormReal_nonneg m])
        calc ‖UnitAddTorus.mFourierCoeff (G m) r‖ *
                ‖iteratedFDeriv ℝ k
                  (fun y ↦ UnitAddTorus.mFourier r fun i ↦ (y i : UnitAddCircle)) x‖
            ≤ ‖UnitAddTorus.mFourierCoeff (G m) r‖ *
                (2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ k :=
              mul_le_mul_of_nonneg_left
                (TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le r k x) (norm_nonneg _)
          _ ≤ ‖UnitAddTorus.mFourierCoeff (G m) r‖ *
                ((1 + l1NormReal m) ^ j * (2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ k) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1) (norm_nonneg _)
    have hm0 : 0 ≤ (1 + l1NormReal m) ^ j := pow_nonneg (one_add_l1NormReal_pos m).le j
    have hrow : (1 + l1NormReal m) ^ j *
          ‖iteratedFDeriv ℝ k (fun y : Fin n → ℝ ↦
            (∑ p ∈ s, UnitAddTorus.mFourierCoeff (G p.1) p.2 •
              SchwartzPhase.single p.1 p.2 - G) m fun i ↦ (y i : UnitAddCircle)) x‖ ≤
        ∑' r : Lat n, if (m, r) ∈ s₀ then 0 else w (m, r) := by
      rw [hdiff_eval, hsub_tsum, norm_neg]
      calc (1 + l1NormReal m) ^ j *
              ‖∑' r : Lat n, if r ∈ s_m then 0 else iteratedFDeriv ℝ k (e r) x‖
          ≤ (1 + l1NormReal m) ^ j *
              ∑' r : Lat n, ‖if r ∈ s_m then 0 else iteratedFDeriv ℝ k (e r) x‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm_sum) hm0
        _ = ∑' r : Lat n, (1 + l1NormReal m) ^ j *
              ‖if r ∈ s_m then 0 else iteratedFDeriv ℝ k (e r) x‖ := tsum_mul_left.symm
        _ ≤ ∑' r : Lat n, if (m, r) ∈ s₀ then 0 else w (m, r) := by
            have hsub_s₀ : Summable fun r : Lat n ↦ if (m, r) ∈ s₀ then (0 : ℝ) else w (m, r) := by
              have hsub_w : Summable fun r : Lat n ↦ w (m, r) :=
                hw_sum.comp_injective fun r₁ r₂ hr ↦ (Prod.mk.inj hr).2
              refine hsub_w.of_nonneg_of_le (fun r ↦ by
                split_ifs <;> [exact le_rfl; exact hw0 (m, r)]) fun r ↦ ?_
              split_ifs <;> [exact hw0 (m, r); exact le_rfl]
            refine Summable.tsum_le_tsum (fun r ↦ ?_) (hnorm_sum.mul_left _) hsub_s₀
            have hsm_iff : r ∈ s_m ↔ (m, r) ∈ s := by
              simp only [s_m, Finset.mem_image, Finset.mem_filter]
              exact ⟨fun ⟨p, ⟨hp, hp1⟩, hp2⟩ ↦
                  by rwa [show (m, r) = p from Prod.ext hp1.symm hp2.symm],
                fun hmr ↦ ⟨(m, r), ⟨hmr, rfl⟩, rfl⟩⟩
            by_cases hrs₀ : (m, r) ∈ s₀
            · have hrs : r ∈ s_m := hsm_iff.mpr (hs hrs₀)
              simp [hrs₀, hrs]
            · simp only [hrs₀, ↓reduceIte]
              split_ifs
              · rw [norm_zero, mul_zero]; exact hw0 (m, r)
              · rw [iteratedFDeriv_const_smul_apply'
                  ((TauCeti.UnitAddTorus.contDiff_mFourier_coe r).contDiffAt.of_le
                    (mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))), norm_smul]
                calc (1 + l1NormReal m) ^ j *
                      (‖UnitAddTorus.mFourierCoeff (G m) r‖ *
                        ‖iteratedFDeriv ℝ k (fun y ↦ UnitAddTorus.mFourier r
                          fun i ↦ (y i : UnitAddCircle)) x‖)
                    ≤ (1 + l1NormReal m) ^ j *
                        (‖UnitAddTorus.mFourierCoeff (G m) r‖ *
                          (2 * Real.pi * ∑ i : Fin n, |(r i : ℝ)|) ^ k) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                        (TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le r k x)
                        (norm_nonneg _)) hm0
                  _ = w (m, r) := by simp only [w]; ring
    have hrow_all : (∑' r : Lat n, if (m, r) ∈ s₀ then 0 else w (m, r)) ≤
        ∑' p : Lat n × Lat n, if p ∈ s₀ then 0 else w p := by
      have hsub_s₀ : Summable fun p : Lat n × Lat n ↦ if p ∈ s₀ then (0 : ℝ) else w p :=
        hw_sum.of_nonneg_of_le (fun p ↦ by split_ifs <;> [exact le_rfl; exact hw0 p])
          fun p ↦ by split_ifs <;> [exact hw0 p; exact le_rfl]
      have hrow_s₀ : Summable fun r : Lat n ↦ if (m, r) ∈ s₀ then (0 : ℝ) else w (m, r) :=
        hsub_s₀.comp_injective fun r₁ r₂ hr ↦ (Prod.mk.inj hr).2
      exact hrow_s₀.tsum_le_tsum_of_inj (fun r ↦ (m, r)) (fun r₁ r₂ hr ↦ (Prod.mk.inj hr).2)
        (fun p _ ↦ by split_ifs <;> [exact le_rfl; exact hw0 p]) (fun _ ↦ le_rfl) hsub_s₀
    have hsum_split : (∑' p : Lat n × Lat n, if p ∈ s₀ then (0 : ℝ) else w p) =
        (∑' p : Lat n × Lat n, w p) - ∑ p ∈ s₀, w p := by
      have hs1 : Summable fun p : Lat n × Lat n ↦ if p ∈ s₀ then w p else 0 :=
        summable_of_ne_finset_zero (s := s₀) fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp
      have hs2 : Summable fun p : Lat n × Lat n ↦ if p ∈ s₀ then (0 : ℝ) else w p :=
        hw_sum.of_nonneg_of_le (fun p ↦ by split_ifs <;> [exact le_rfl; exact hw0 p])
          fun p ↦ by split_ifs <;> [exact hw0 p; exact le_rfl]
      have hadd := hs1.tsum_add hs2
      have hsum_f : (∑' p : Lat n × Lat n,
          ((if p ∈ s₀ then w p else 0) + (if p ∈ s₀ then 0 else w p))) = ∑' p, w p :=
        tsum_congr fun p ↦ by split_ifs <;> simp
      have hfin_ite : (∑' p : Lat n × Lat n, if p ∈ s₀ then w p else 0) = ∑ p ∈ s₀, w p := by
        rw [tsum_eq_sum (s := s₀) fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp]
        exact Finset.sum_congr rfl fun p hp ↦ ite_eq_left_iff.mpr fun h ↦ absurd hp h
      rw [hsum_f, hfin_ite] at hadd
      linarith
    exact hrow.trans (hrow_all.trans_eq hsum_split)
  exact hbound.trans_lt (hs₀ s₀ le_rfl)

theorem SchwartzPhase.hasSum_single {n : ℕ} (G : SchwartzPhase n) :
    HasSum (fun p : Lat n × Lat n ↦
      UnitAddTorus.mFourierCoeff (G p.1) p.2 • SchwartzPhase.single p.1 p.2) G :=
  G.tendsto_finset_sum_single

theorem SchwartzPhase.eq_tsum_single {n : ℕ} (ς : SchwartzPhaseDual n) (G : SchwartzPhase n) :
    HasSum (fun p : Lat n × Lat n ↦
      UnitAddTorus.mFourierCoeff (G p.1) p.2 * ς (SchwartzPhase.single p.1 p.2)) (ς G) := by
  have ht := ς.continuous.continuousAt.tendsto.comp G.tendsto_finset_sum_single
  rw [HasSum]
  refine ht.congr fun s ↦ ?_
  simp only [Function.comp_apply, map_sum, map_smul, smul_eq_mul]

end Papers.arxiv_2202_10791

end
