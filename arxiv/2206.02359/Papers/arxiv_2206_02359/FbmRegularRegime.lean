module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Li, Hao Cheng, Xiaoxiao Geng, "An
   inverse random source problem for the Helium production-diffusion equation driven by a
   fractional Brownian motion", arXiv:2206.02359, https://arxiv.org/abs/2206.02359. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02359.SphericalBasis
public import Papers.arxiv_2206_02359.FbmIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regular Regime `H ∈ (1 / 2, 1)` for Fractional Brownian Wiener Integrals

This module formalizes the regular Hurst regime `H ∈ (1 / 2, 1)` of Jing Li, Hao Cheng, and
Xiaoxiao Geng, *"An inverse random source problem for the Helium production-diffusion equation
driven by a fractional Brownian motion"* (`arXiv:2206.02359v1`, Section 2, Equation (2.3)):

1. **Integration-by-parts helpers** (`continuousOn_of_ftc`, `ibp_primitives`): continuity and
   product-rule integration by parts for primitives of interval-integrable derivatives on `[a, b]`.
2. **Regular-regime double-integral covariance** (`hurstCoupling`, `hurstCoupling_pos`,
   `covariance_wienerIntegralFbm_gt_half`): for `H ∈ (1 / 2, 1)`,
   `Cov[I_t(ψ), I_t(φ); P] = H (2H - 1) ∫₀ᵗ ∫₀ᵗ ψ(r) φ(u) |r - u| ^ (2H - 2) du dr`.

## Main declarations

* `Papers.arxiv_2206_02359.continuousOn_of_ftc`,
  `Papers.arxiv_2206_02359.ibp_primitives`: 1D continuity and integration by parts for primitives.
* `Papers.arxiv_2206_02359.hurstCoupling`, `Papers.arxiv_2206_02359.hurstCoupling_pos`:
  regular-regime coupling constant `α_H = H (2H - 1)`.
* `Papers.arxiv_2206_02359.covariance_wienerIntegralFbm_gt_half`: Equation (2.3) covariance
  formula for `H ∈ (1 / 2, 1)`.

## Source correspondence

* Section 2, Equation (2.3), covariance of deterministic fractional Brownian integrals for
  `H ∈ (1 / 2, 1)`.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Real InnerProductSpace Topology

namespace Papers.arxiv_2206_02359

section Helpers

/-- Continuity on `[a, b]` of a function satisfying `φ u - φ a = ∫ s in a..u, φ' s` for an
interval-integrable derivative `φ'`. -/
public theorem continuousOn_of_ftc {a b : ℝ} (hab : a ≤ b) {φ φ' : ℝ → ℝ}
    (hftc : ∀ u ∈ Icc a b, φ u - φ a = ∫ s in a..u, φ' s)
    (hint : IntervalIntegrable φ' volume a b) : ContinuousOn φ (Icc a b) :=
  ((continuousOn_const (c := φ a)).add ((intervalIntegral.continuousOn_primitive_interval' hint
    Set.left_mem_uIcc).mono (by rw [uIcc_of_le hab]))).congr fun u hu ↦ by
      dsimp only [Pi.add_apply]; linarith [hftc u hu]

/-- Integration by parts on `[a, b]` for primitives `F, G` of interval-integrable derivatives
`F', G'`. -/
public theorem ibp_primitives {a b : ℝ} (hab : a ≤ b) {F F' G G' : ℝ → ℝ}
    (hF : ∀ u ∈ Icc a b, F u - F a = ∫ s in a..u, F' s)
    (hG : ∀ u ∈ Icc a b, G u - G a = ∫ s in a..u, G' s)
    (hF' : IntervalIntegrable F' volume a b) (hG' : IntervalIntegrable G' volume a b) :
    F b * G b - F a * G a = ∫ u in a..b, (F' u * G u + F u * G' u) := by
  have hF_cont : ContinuousOn F (uIcc a b) := uIcc_of_le hab ▸ continuousOn_of_ftc hab hF hF'
  have hG_cont : ContinuousOn G (uIcc a b) := uIcc_of_le hab ▸ continuousOn_of_ftc hab hG hG'
  have hF'_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hF'
  have hG'_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hG'
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hprod_int : Integrable (Function.uncurry fun r u ↦ F' r * G' u) (μ.prod μ) :=
    hF'_on.mul_prod hG'_on
  have hset_le : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hprod_le :
      Integrable (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then F' p.1 * G' p.2 else 0) (μ.prod μ) :=
    (hprod_int.indicator hset_le).congr (ae_of_all _ fun p ↦ by
      by_cases hp : p.1 ≤ p.2 <;> simp [Function.uncurry, Set.indicator, hp])
  have hprod_gt :
      Integrable (fun p : ℝ × ℝ ↦ if ¬p.1 ≤ p.2 then F' p.1 * G' p.2 else 0) (μ.prod μ) :=
    (hprod_int.indicator hset_le.compl).congr (ae_of_all _ fun p ↦ by
      by_cases hp : p.1 ≤ p.2 <;> simp [Function.uncurry, Set.indicator, hp])
  have hinner1 (r : ℝ) (hr : r ∈ Ioc a b) :
      (∫ u, (if r ≤ u then F' r * G' u else 0) ∂μ) = F' r * (G b - G r) := by
    have hsplit : (fun u ↦ if r ≤ u then F' r * G' u else 0) =ᵐ[μ]
        (Ioc r b).indicator (fun u ↦ F' r * G' u) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬u ≠ r} = 0)] with u hne hu
      by_cases hru : r ≤ u
      · simp [hru, show u ∈ Ioc r b from ⟨lt_of_le_of_ne hru hne.symm, hu.2⟩]
      · simp [hru, show u ∉ Ioc r b from fun h ↦ hru h.1.le]
    have hrb := hG'.mono_set (uIcc_subset_uIcc (Set.mem_uIcc_of_le hr.1.le hr.2) Set.right_mem_uIcc)
    have har := hG'.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hr.1.le hr.2))
    dsimp only [μ]
    rw [integral_congr_ae hsplit, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc_left hr.1.le),
      integral_const_mul, ← intervalIntegral.integral_of_le hr.2]
    have hGb := hG b ⟨hab, le_rfl⟩; have hGr := hG r ⟨hr.1.le, hr.2⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals har hrb
    rw [show ∫ x in r..b, G' x = G b - G r by linarith]
  have hinner2 (u : ℝ) (hu : u ∈ Ioc a b) :
      (∫ r, (if ¬r ≤ u then F' r * G' u else 0) ∂μ) = (F b - F u) * G' u := by
    have hsplit : EqOn (fun r ↦ if ¬r ≤ u then F' r * G' u else 0)
        ((Ioc u b).indicator (fun r ↦ F' r * G' u)) (Ioc a b) := by
      intro r hr; by_cases hru : r ≤ u
      · simp [hru, show r ∉ Ioc u b from fun h ↦ not_lt_of_ge hru h.1]
      · simp [hru, show r ∈ Ioc u b from ⟨lt_of_not_ge hru, hr.2⟩]
    have hub := hF'.mono_set (uIcc_subset_uIcc (Set.mem_uIcc_of_le hu.1.le hu.2) Set.right_mem_uIcc)
    have hau := hF'.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hu.1.le hu.2))
    dsimp only [μ]
    rw [setIntegral_congr_fun measurableSet_Ioc hsplit, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc_left hu.1.le),
      integral_mul_const, ← intervalIntegral.integral_of_le hu.2]
    have hFb := hF b ⟨hab, le_rfl⟩; have hFu := hF u ⟨hu.1.le, hu.2⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals hau hub
    rw [show ∫ x in u..b, F' x = F b - F u by linarith]
  have houter1 : (∫ r, (∫ u, (if r ≤ u then F' r * G' u else 0) ∂μ) ∂μ) =
      (F b - F a) * G b - ∫ r in a..b, F' r * G r := by
    have hae : (fun r ↦ ∫ u, (if r ≤ u then F' r * G' u else 0) ∂μ) =ᵐ[μ]
        fun r ↦ F' r * G b - F' r * G r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; rw [hinner1 r hr]; ring
    rw [integral_congr_ae hae, integral_sub (hF'_on.mul_const _)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hF'.mul_continuousOn hG_cont)),
      integral_mul_const, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le hab, ← hF b ⟨hab, le_rfl⟩]
  have houter2 : (∫ r, (∫ u, (if ¬r ≤ u then F' r * G' u else 0) ∂μ) ∂μ) =
      F b * (G b - G a) - ∫ u in a..b, F u * G' u := by
    rw [MeasureTheory.integral_integral_swap hprod_gt]
    have hae : (fun u ↦ ∫ r, (if ¬r ≤ u then F' r * G' u else 0) ∂μ) =ᵐ[μ]
        fun u ↦ F b * G' u - F u * G' u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; rw [hinner2 u hu]; ring
    rw [integral_congr_ae hae, integral_sub (hG'_on.const_mul _)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hG'.continuousOn_mul hF_cont)),
      integral_const_mul, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le hab, ← hG b ⟨hab, le_rfl⟩]
  have htot : (F b - F a) * (G b - G a) =
      (∫ r, (∫ u, (if r ≤ u then F' r * G' u else 0) ∂μ) ∂μ) +
        (∫ r, (∫ u, (if ¬r ≤ u then F' r * G' u else 0) ∂μ) ∂μ) := by
    rw [hF b ⟨hab, le_rfl⟩, hG b ⟨hab, le_rfl⟩, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab, ← integral_mul_const,
      ← show (∫ r, ∫ u, F' r * G' u ∂μ ∂μ) = ∫ r, (F' r * ∫ u, G' u ∂μ) ∂μ from
        integral_congr_ae (ae_of_all _ fun r ↦ integral_const_mul (F' r) G'),
      ← integral_add hprod_le.integral_prod_left hprod_gt.integral_prod_left]
    refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
    have h1 : Integrable (fun u ↦ if r ≤ u then F' r * G' u else 0) μ :=
      ((hG'_on.const_mul (F' r)).indicator (measurableSet_Ici : MeasurableSet (Set.Ici r))).congr
        (ae_of_all _ fun u ↦ by by_cases hru : r ≤ u <;> simp [Set.indicator, hru])
    have h2 : Integrable (fun u ↦ if ¬r ≤ u then F' r * G' u else 0) μ :=
      ((hG'_on.const_mul (F' r)).indicator
        (measurableSet_Ici : MeasurableSet (Set.Ici r)).compl).congr
        (ae_of_all _ fun u ↦ by by_cases hru : r ≤ u <;> simp [Set.indicator, hru])
    rw [← integral_add h1 h2]; congr 1; ext u; by_cases hru : r ≤ u <;> simp [hru]
  rw [houter1, houter2] at htot
  rw [intervalIntegral.integral_add (hF'.mul_continuousOn hG_cont) (hG'.continuousOn_mul hF_cont)]
  linarith

end Helpers

section RegularRegime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Coupling constant `α_H = H (2H - 1)` in Equation (2.3) for `H ∈ (1 / 2, 1)`. -/
public def hurstCoupling (H : ℝ) : ℝ := H * (2 * H - 1)

/-- Positivity of `hurstCoupling H` for `1 / 2 < H`. -/
public theorem hurstCoupling_pos {H : ℝ} (hH : 1 / 2 < H) : 0 < hurstCoupling H := by
  unfold hurstCoupling; nlinarith

private lemma intervalIntegrable_abs_sub_rpow {p : ℝ} (hp : -1 < p) (u a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ |u - v| ^ p) volume a b := by
  suffices h : ∀ c d : ℝ, c ≤ d → IntervalIntegrable (fun v : ℝ ↦ |u - v| ^ p) volume c d by
    rcases le_total a b with hab | hba
    · exact h a b hab
    · exact (h b a hba).symm
  intro c d hcd
  have hle (x y : ℝ) (hxy : x ≤ y) (hyu : y ≤ u) :
      IntervalIntegrable (fun v : ℝ ↦ |u - v| ^ p) volume x y := by
    have h1 :=
      (intervalIntegral.intervalIntegrable_rpow' hp (a := u - x) (b := u - y)).comp_sub_left u
    rw [sub_sub_cancel, sub_sub_cancel] at h1
    refine h1.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun v hv ↦ ?_
    rw [uIoc_of_le hxy] at hv; simp [abs_of_nonneg (sub_nonneg.mpr (hv.2.trans hyu))]
  have hge (x y : ℝ) (hxy : x ≤ y) (hux : u ≤ x) :
      IntervalIntegrable (fun v : ℝ ↦ |u - v| ^ p) volume x y := by
    have h1 :=
      (intervalIntegral.intervalIntegrable_rpow' hp (a := x - u) (b := y - u)).comp_sub_right u
    rw [sub_add_cancel, sub_add_cancel] at h1
    refine h1.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun v hv ↦ ?_
    rw [uIoc_of_le hxy] at hv
    simp [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr (hux.trans hv.1.le))]
  rcases le_total u c with huc | hcu
  · exact hge c d hcd huc
  · rcases le_total d u with hdu | hud
    · exact hle c d hcd hdu
    · exact (hle c u hcu le_rfl).trans (hge u d hud le_rfl)

private lemma integral_abs_sub_rpow_eq_fbmCov {H : ℝ} (hH0 : 1 / 2 < H)
    {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) :
    hurstCoupling H * (∫ v in (0 : ℝ)..r, |u - v| ^ (2 * H - 2)) =
      H * (u ^ (2 * H - 1) +
        if r ≤ u then -((u - r) ^ (2 * H - 1)) else (r - u) ^ (2 * H - 1)) := by
  have hp : -1 < 2 * H - 2 := by linarith
  have h2H1 : (2 : ℝ) * H - 1 ≠ 0 := by linarith
  let F : ℝ → ℝ := fun v ↦
    -(1 / (2 * H - 1)) * (if v ≤ u then (u - v) ^ (2 * H - 1) else -((v - u) ^ (2 * H - 1)))
  have hftc : ∫ v in (0 : ℝ)..r, |u - v| ^ (2 * H - 2) = F r - F 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_abs_sub_rpow hp u 0 (min r u))
      (intervalIntegrable_abs_sub_rpow hp u (min r u) r)]
    have hL : ∫ v in (0 : ℝ)..min r u, |u - v| ^ (2 * H - 2) = F (min r u) - F 0 := by
      have hrew : (∫ v in (0 : ℝ)..min r u, |u - v| ^ (2 * H - 2)) =
          ∫ v in (0 : ℝ)..min r u, (u - v) ^ (2 * H - 2) :=
        intervalIntegral.integral_congr fun v hv ↦ by
          rw [uIcc_of_le (le_min hr hu)] at hv
          rw [abs_of_nonneg (sub_nonneg.mpr (hv.2.trans (min_le_right r u)))]
      rw [hrew, intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ (2 * H - 2)) u,
        integral_rpow (Or.inl hp), show (2 : ℝ) * H - 2 + 1 = 2 * H - 1 by ring]
      simp only [F, hu, min_le_right r u, ↓reduceIte]; field_simp [h2H1]; ring
    have hR : ∫ v in min r u..r, |u - v| ^ (2 * H - 2) = F r - F (min r u) := by
      rcases le_total r u with hru | hur
      · rw [min_eq_left hru]; simp
      · rw [min_eq_right hur]
        rcases eq_or_lt_of_le hur with rfl | hlt
        · simp
        · have hrew : (∫ v in u..r, |u - v| ^ (2 * H - 2)) =
              ∫ v in u..r, (v - u) ^ (2 * H - 2) :=
            intervalIntegral.integral_congr fun v hv ↦ by
              rw [uIcc_of_le hur] at hv
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv.1)]
          rw [hrew, intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ (2 * H - 2)) u,
            integral_rpow (Or.inl hp), show (2 : ℝ) * H - 2 + 1 = 2 * H - 1 by ring,
            sub_self, Real.zero_rpow h2H1]
          simp only [F, le_rfl, not_le.mpr hlt, ↓reduceIte, sub_self, Real.zero_rpow h2H1]
          field_simp [h2H1]; ring
    rw [hL, hR]; ring
  rw [hftc]; simp only [F, hurstCoupling, hu, sub_zero, ↓reduceIte]
  have hinv : (2 * H - 1) * (2 * H - 1)⁻¹ = 1 := mul_inv_cancel₀ h2H1
  rcases le_total r u with hru | hur
  · simp only [hru, ↓reduceIte]
    calc H * (2 * H - 1) *
          (-(1 / (2 * H - 1)) * (u - r) ^ (2 * H - 1) - -(1 / (2 * H - 1)) * u ^ (2 * H - 1))
      _ = H * ((2 * H - 1) * (2 * H - 1)⁻¹) * (u ^ (2 * H - 1) - (u - r) ^ (2 * H - 1)) := by ring
      _ = H * (u ^ (2 * H - 1) + -((u - r) ^ (2 * H - 1))) := by rw [hinv, mul_one]; ring
  · rcases eq_or_lt_of_le hur with rfl | hlt
    · simp only [le_rfl, sub_self, Real.zero_rpow h2H1, ↓reduceIte]
      calc H * (2 * H - 1) * (-(1 / (2 * H - 1)) * 0 - -(1 / (2 * H - 1)) * u ^ (2 * H - 1))
        _ = H * ((2 * H - 1) * (2 * H - 1)⁻¹) * u ^ (2 * H - 1) := by ring
        _ = H * (u ^ (2 * H - 1) + -0) := by rw [hinv, mul_one]; ring
    · simp only [not_le.mpr hlt, ↓reduceIte]
      calc H * (2 * H - 1) *
            (-(1 / (2 * H - 1)) * -((r - u) ^ (2 * H - 1)) - -(1 / (2 * H - 1)) * u ^ (2 * H - 1))
        _ = H * ((2 * H - 1) * (2 * H - 1)⁻¹) * (u ^ (2 * H - 1) + (r - u) ^ (2 * H - 1)) := by ring
        _ = H * (u ^ (2 * H - 1) + (r - u) ^ (2 * H - 1)) := by rw [hinv, mul_one]

private lemma fbmCov_sub_integral_eq_double_integral_gt_half
    {H : ℝ} (hH0 : 1 / 2 < H) (t : ℝ≥0) {φ φ' : ℝ → ℝ}
    (hφ_ftc : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), φ u - φ 0 = ∫ s in (0 : ℝ)..u, φ' s)
    (hφ_int : IntervalIntegrable φ' volume 0 (t : ℝ))
    {r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ (t : ℝ)) :
    φ (t : ℝ) * fbmCov H r.toNNReal t -
      (∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H r.toNNReal u.toNNReal) =
      hurstCoupling H * ∫ v in (0 : ℝ)..r, ∫ u in (0 : ℝ)..(t : ℝ),
        φ u * |v - u| ^ (2 * H - 2) := by
  have h2H : (2 : ℝ) * H ≠ 0 := by linarith
  have h2H1 : (2 : ℝ) * H - 1 ≠ 0 := by linarith
  have hinv2 : (2 * H) * (2 * H)⁻¹ = 1 := mul_inv_cancel₀ h2H
  let K : ℝ → ℝ := fun u ↦ fbmCov H r.toNNReal u.toNNReal
  let K' : ℝ → ℝ := fun u ↦
    H * (u ^ (2 * H - 1) + if r ≤ u then -((u - r) ^ (2 * H - 1)) else (r - u) ^ (2 * H - 1))
  have hK'_ab : ∀ a b : ℝ, 0 ≤ a → a ≤ b → (b ≤ r ∨ r ≤ a) → IntervalIntegrable K' volume a b := by
    intro a b _ hab hside
    rcases hside with hbr | hra
    · have hcont : ContinuousOn K' (Icc a b) :=
        ContinuousOn.congr (f := fun s ↦ H * (s ^ (2 * H - 1) + (r - s) ^ (2 * H - 1)))
          (continuousOn_const.mul ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).add
            ((continuous_const.sub continuous_id).rpow_const
              fun _ ↦ Or.inr (by linarith))).continuousOn)
          fun s hs ↦ by
            rcases eq_or_lt_of_le (hs.2.trans hbr) with rfl | hlt
            · simp [K', Real.zero_rpow h2H1]
            · simp [K', not_le.mpr hlt]
      exact (uIcc_of_le hab ▸ hcont).intervalIntegrable
    · have hcont : ContinuousOn K' (Icc a b) :=
        ContinuousOn.congr (f := fun s ↦ H * (s ^ (2 * H - 1) - (s - r) ^ (2 * H - 1)))
          (continuousOn_const.mul ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).sub
            ((continuous_id.sub continuous_const).rpow_const
              fun _ ↦ Or.inr (by linarith))).continuousOn)
          fun s hs ↦ by simp [K', hra.trans hs.1, sub_eq_add_neg]
      exact (uIcc_of_le hab ▸ hcont).intervalIntegrable
  have hK_ftc : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), K u - K 0 = ∫ s in (0 : ℝ)..u, K' s := by
    intro u hu
    have hK0 : K 0 = 0 := by
      simp [K, fbmCov_apply, max_eq_left hr0, abs_of_nonneg hr0, Real.zero_rpow h2H]
    rw [hK0, sub_zero, ← intervalIntegral.integral_add_adjacent_intervals
      (hK'_ab 0 (min r u) le_rfl (le_min hr0 hu.1) (Or.inl (min_le_left _ _)))
      (hK'_ab (min r u) u (le_min hr0 hu.1) (min_le_right _ _) (by
        rcases le_total r u with hru | hur
        · exact Or.inr (min_eq_left hru).ge
        · exact Or.inl hur))]
    have hL_val : ∫ s in (0 : ℝ)..min r u, K' s =
        (1 / 2 : ℝ) * ((min r u) ^ (2 * H) + r ^ (2 * H) - (r - min r u) ^ (2 * H)) := by
      have hrew : (∫ s in (0 : ℝ)..min r u, K' s) =
          ∫ s in (0 : ℝ)..min r u, H * (s ^ (2 * H - 1) + (r - s) ^ (2 * H - 1)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le (le_min hr0 hu.1)] at hs
          rcases eq_or_lt_of_le (hs.2.trans (min_le_left r u)) with rfl | hlt
          · simp [K', Real.zero_rpow h2H1]
          · simp [K', not_le.mpr hlt]
      have hL_pow :=
        (intervalIntegral.intervalIntegrable_rpow' (r := 2 * H - 1) (by linarith)
          (a := r) (b := r - min r u)).comp_sub_left r
      rw [sub_self, sub_sub_cancel] at hL_pow
      rw [hrew, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          ((intervalIntegral.intervalIntegrable_rpow' (r := 2 * H - 1) (by linarith)).mono_set
            (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le (le_min hr0 hu.1) le_rfl)))
          hL_pow,
        integral_rpow (Or.inl (by linarith)),
        intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ (2 * H - 1)) r,
        integral_rpow (Or.inl (by linarith)),
        show (2 : ℝ) * H - 1 + 1 = 2 * H by ring, sub_zero, Real.zero_rpow h2H]
      calc H * (((min r u) ^ (2 * H) - 0) / (2 * H) +
            (r ^ (2 * H) - (r - min r u) ^ (2 * H)) / (2 * H))
        _ = (1 / 2) * ((2 * H) * (2 * H)⁻¹) *
              ((min r u) ^ (2 * H) + r ^ (2 * H) - (r - min r u) ^ (2 * H)) := by ring
        _ = (1 / 2) * ((min r u) ^ (2 * H) + r ^ (2 * H) - (r - min r u) ^ (2 * H)) := by
              rw [hinv2, mul_one]
    have hR_val : ∫ s in min r u..u, K' s =
        (1 / 2 : ℝ) * (u ^ (2 * H) - (min r u) ^ (2 * H) - (u - min r u) ^ (2 * H)) := by
      rcases le_total r u with hru | hur
      · rw [min_eq_left hru]
        have hrew : (∫ s in r..u, K' s) =
            ∫ s in r..u, H * (s ^ (2 * H - 1) - (s - r) ^ (2 * H - 1)) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hru] at hs; simp [K', hs.1, sub_eq_add_neg]
        have hp' : -1 < 2 * H - 1 := by linarith
        have hR_pow :=
          (intervalIntegral.intervalIntegrable_rpow' hp' (a := 0) (b := u - r)).comp_sub_right r
        rw [zero_add, sub_add_cancel] at hR_pow
        rw [hrew, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub
            ((intervalIntegral.intervalIntegrable_rpow' hp' (a := 0) (b := u)).mono_set
              (uIcc_subset_uIcc (Set.mem_uIcc_of_le hr0 hru) Set.right_mem_uIcc))
            hR_pow,
          integral_rpow (Or.inl hp'),
          intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ (2 * H - 1)) r,
          integral_rpow (Or.inl hp'),
          show (2 : ℝ) * H - 1 + 1 = 2 * H by ring, sub_self, Real.zero_rpow h2H]
        calc H * ((u ^ (2 * H) - r ^ (2 * H)) / (2 * H) - ((u - r) ^ (2 * H) - 0) / (2 * H))
          _ = (1 / 2) * ((2 * H) * (2 * H)⁻¹) *
                (u ^ (2 * H) - r ^ (2 * H) - (u - r) ^ (2 * H)) := by ring
          _ = (1 / 2) * (u ^ (2 * H) - r ^ (2 * H) - (u - r) ^ (2 * H)) := by rw [hinv2, mul_one]
      · rw [min_eq_right hur]; simp [sub_self, Real.zero_rpow h2H]
    rw [hL_val, hR_val]
    simp only [K, fbmCov_apply, Real.coe_toNNReal r hr0, Real.coe_toNNReal u hu.1]
    rcases le_total r u with hru | hur
    · rw [min_eq_left hru, sub_self, Real.zero_rpow h2H, abs_of_nonneg (sub_nonneg.mpr hru)]; ring
    · rw [min_eq_right hur, sub_self, sub_self, Real.zero_rpow h2H,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hur)]; ring
  have hK'_int : IntervalIntegrable K' volume 0 (t : ℝ) :=
    (hK'_ab 0 r le_rfl hr0 (Or.inl le_rfl)).trans (hK'_ab r (t : ℝ) hr0 hrt (Or.inr le_rfl))
  have hibp := ibp_primitives t.coe_nonneg hφ_ftc hK_ftc hφ_int hK'_int
  have hK0 : K 0 = 0 := by
    simp [K, fbmCov_apply, max_eq_left hr0, abs_of_nonneg hr0, Real.zero_rpow h2H]
  have hKt : K (t : ℝ) = fbmCov H r.toNNReal t := by simp [K, Real.toNNReal_coe]
  rw [hK0, hKt, mul_zero, sub_zero] at hibp
  have hφ_cont : ContinuousOn φ (uIcc 0 (t : ℝ)) :=
    uIcc_of_le t.coe_nonneg ▸ continuousOn_of_ftc t.coe_nonneg hφ_ftc hφ_int
  have hK_cont : ContinuousOn K (uIcc 0 (t : ℝ)) :=
    uIcc_of_le t.coe_nonneg ▸ continuousOn_of_ftc t.coe_nonneg hK_ftc hK'_int
  rw [intervalIntegral.integral_add (hφ_int.mul_continuousOn hK_cont)
    (hK'_int.continuousOn_mul hφ_cont)] at hibp
  have hrew : (∫ u in (0 : ℝ)..(t : ℝ), φ u * K' u) =
      hurstCoupling H * ∫ v in (0 : ℝ)..r, ∫ u in (0 : ℝ)..(t : ℝ),
        φ u * |v - u| ^ (2 * H - 2) := by
    have hinner : (∫ u in (0 : ℝ)..(t : ℝ), φ u * K' u) =
        hurstCoupling H * ∫ u in (0 : ℝ)..(t : ℝ),
          ∫ v in (0 : ℝ)..r, φ u * |u - v| ^ (2 * H - 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le t.coe_nonneg] at hu; dsimp only [K']
      rw [intervalIntegral.integral_const_mul, mul_left_comm (hurstCoupling H),
        integral_abs_sub_rpow_eq_fbmCov hH0 hr0 hu.1]
    rw [hinner]; congr 1
    let μt : Measure ℝ := volume.restrict (Ioc 0 (t : ℝ))
    let μr : Measure ℝ := volume.restrict (Ioc 0 r)
    have : SigmaFinite μt := inferInstance; have : SigmaFinite μr := inferInstance
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image ((uIcc_of_le t.coe_nonneg ▸ hφ_cont).norm)
    have hφ_bdd : ∀ u ∈ Ioc (0 : ℝ) (t : ℝ), |φ u| ≤ M := fun u hu ↦ hM ⟨u, ⟨hu.1.le, hu.2⟩, rfl⟩
    have hp : -1 < 2 * H - 2 := by linarith
    have hint_v (u : ℝ) : Integrable (fun v : ℝ ↦ |u - v| ^ (2 * H - 2)) μr :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr0).mp
        (intervalIntegrable_abs_sub_rpow hp u 0 r)
    have hbound_u : ∀ u ∈ Ioc (0 : ℝ) (t : ℝ),
        ∫ v, ‖|u - v| ^ (2 * H - 2)‖ ∂μr ≤ (t : ℝ) ^ (2 * H - 1) / (2 * H - 1) * 2 := by
      intro u hu; dsimp only [μr]; rw [← intervalIntegral.integral_of_le hr0]
      rw [show (∫ v in (0 : ℝ)..r, ‖|u - v| ^ (2 * H - 2)‖) =
          ∫ v in (0 : ℝ)..r, |u - v| ^ (2 * H - 2) from
        intervalIntegral.integral_congr fun v _ ↦
          Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hval := integral_abs_sub_rpow_eq_fbmCov hH0 hr0 hu.1.le
      have h1 : hurstCoupling H * (∫ v in (0 : ℝ)..r, |u - v| ^ (2 * H - 2)) ≤
          H * (2 * (t : ℝ) ^ (2 * H - 1)) := by
        rw [hval]
        have hu_le : u ^ (2 * H - 1) ≤ (t : ℝ) ^ (2 * H - 1) :=
          Real.rpow_le_rpow hu.1.le hu.2 (by linarith)
        have ht_nn : 0 ≤ (t : ℝ) ^ (2 * H - 1) := Real.rpow_nonneg t.coe_nonneg _
        split_ifs with hru
        · have hnn : 0 ≤ (u - r) ^ (2 * H - 1) := Real.rpow_nonneg (sub_nonneg.mpr hru) _
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        · have hru_le : (r - u) ^ (2 * H - 1) ≤ (t : ℝ) ^ (2 * H - 1) :=
            Real.rpow_le_rpow (sub_nonneg.mpr (le_of_not_ge hru))
              (by linarith [hu.1, hrt]) (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine ((le_div_iff₀' (hurstCoupling_pos hH0)).mpr h1).trans (le_of_eq ?_)
      unfold hurstCoupling; field_simp [h2H, h2H1]
    have hmeas_fn : Measurable (Function.uncurry fun u v : ℝ ↦ M * |u - v| ^ (2 * H - 2)) := by
      unfold Function.uncurry; fun_prop
    have hdom : Integrable (Function.uncurry fun u v : ℝ ↦ M * |u - v| ^ (2 * H - 2))
        (μt.prod μr) := by
      rw [MeasureTheory.integrable_prod_iff hmeas_fn.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _; exact (hint_v u).const_mul M
      · refine (integrable_const (|M| * ((t : ℝ) ^ (2 * H - 1) / (2 * H - 1) * 2))).mono'
          (hmeas_fn.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        simp_rw [Function.uncurry, norm_mul, Real.norm_eq_abs]
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hbound_u u hu) (abs_nonneg M)
    have hint_prod : Integrable (Function.uncurry fun u v : ℝ ↦ φ u * |u - v| ^ (2 * H - 2))
        (μt.prod μr) := by
      have haes_φ : AEStronglyMeasurable φ μt :=
        (hφ_cont.aestronglyMeasurable measurableSet_uIcc).mono_set
          (by rw [uIcc_of_le t.coe_nonneg]; exact Ioc_subset_Icc_self)
      refine hdom.mono' (haes_φ.comp_fst.mul
        (by fun_prop :
          Measurable fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ (2 * H - 2)).aestronglyMeasurable) ?_
      have hfst_ae : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μr), |φ p.1| ≤ M := by
        rw [ae_iff]
        have hnull1 : μt {u : ℝ | ¬|φ u| ≤ M} = 0 := by
          rw [← ae_iff]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hφ_bdd u hu
        rw [show {p : ℝ × ℝ | ¬|φ p.1| ≤ M} = {u : ℝ | ¬|φ u| ≤ M} ×ˢ univ by ext p; simp,
          MeasureTheory.Measure.prod_prod, hnull1, zero_mul]
      filter_upwards [hfst_ae] with p hu
      simp only [Function.uncurry, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg (abs_nonneg _) _)
    have hleft : (∫ u in (0 : ℝ)..(t : ℝ), ∫ v in (0 : ℝ)..r, φ u * |u - v| ^ (2 * H - 2)) =
        ∫ u, ∫ v, φ u * |u - v| ^ (2 * H - 2) ∂μr ∂μt := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ intervalIntegral.integral_of_le hr0
    have hright : (∫ v in (0 : ℝ)..r, ∫ u in (0 : ℝ)..(t : ℝ), φ u * |v - u| ^ (2 * H - 2)) =
        ∫ v, ∫ u, φ u * |u - v| ^ (2 * H - 2) ∂μt ∂μr := by
      rw [intervalIntegral.integral_of_le hr0]
      refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by rw [abs_sub_comm]
    rw [hleft, hright, MeasureTheory.integral_integral_swap hint_prod]
  linarith

/-- **Covariance formula for `H ∈ (1 / 2, 1)` (Equation (2.3))**:
`cov[wienerIntegralFbm hX _ t ψ ψ', wienerIntegralFbm hX _ t φ φ'; P] =
  α_H * ∫ r in 0..t, ∫ u in 0..t, ψ r * φ u * |r - u| ^ (2 * H - 2)`. -/
public theorem covariance_wienerIntegralFbm_gt_half
    {H : ℝ} (hX : IsFractionalBrownianMotion H X P) (hH0 : 1 / 2 < H) (t : ℝ≥0)
    {ψ ψ' φ φ' : ℝ → ℝ}
    (hψ_ftc : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), ψ u - ψ 0 = ∫ s in (0 : ℝ)..u, ψ' s)
    (hψ_int : IntervalIntegrable ψ' volume 0 (t : ℝ))
    (hφ_ftc : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), φ u - φ 0 = ∫ s in (0 : ℝ)..u, φ' s)
    (hφ_int : IntervalIntegrable φ' volume 0 (t : ℝ)) :
    cov[wienerIntegralFbm hX (by linarith) t ψ ψ',
      wienerIntegralFbm hX (by linarith) t φ φ'; P] =
      hurstCoupling H * ∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
        ψ r * φ u * |r - u| ^ (2 * H - 2) := by
  have hH_pos : 0 < H := by linarith
  have hφ_cont : ContinuousOn φ (Icc 0 (t : ℝ)) := continuousOn_of_ftc t.coe_nonneg hφ_ftc hφ_int
  have hψ_cont : ContinuousOn ψ (Icc 0 (t : ℝ)) := continuousOn_of_ftc t.coe_nonneg hψ_ftc hψ_int
  let G : ℝ → ℝ := fun r ↦
    hurstCoupling H * ∫ v in (0 : ℝ)..r, ∫ u in (0 : ℝ)..(t : ℝ), φ u * |v - u| ^ (2 * H - 2)
  let G' : ℝ → ℝ := fun v ↦
    hurstCoupling H * ∫ u in (0 : ℝ)..(t : ℝ), φ u * |v - u| ^ (2 * H - 2)
  have hG'_cont : ContinuousOn G' (Icc 0 (t : ℝ)) := by
    have hp : -1 < 2 * H - 2 := by linarith
    have h2H1 : 0 < 2 * H - 1 := by linarith
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hφ_cont.norm
    have hφ_bdd : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), |φ u| ≤ M := fun u hu ↦ hM ⟨u, hu, rfl⟩
    have hM_nonneg : 0 ≤ M := (abs_nonneg (φ 0)).trans (hφ_bdd 0 ⟨le_rfl, t.coe_nonneg⟩)
    let M' : ℝ := M + 1; have hM'_pos : 0 < M' := by linarith
    let q : ℝ := 2 * H - 1
    refine continuousOn_const.mul ?_
    rw [Metric.continuousOn_iff]; intro v₀ hv₀ ε hε
    let δ : ℝ := min 1 ((ε * q / (16 * M')) ^ (1 / q) / 2)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos (Real.rpow_pos_of_pos (by positivity) _))
    have hδ_pow : (2 * δ) ^ q ≤ ε * q / (16 * M') := by
      have h1 : 2 * δ ≤ (ε * q / (16 * M')) ^ (1 / q) := by
        have := min_le_right (1 : ℝ) ((ε * q / (16 * M')) ^ (1 / q) / 2); linarith
      calc (2 * δ) ^ q
        _ ≤ ((ε * q / (16 * M')) ^ (1 / q)) ^ q := Real.rpow_le_rpow (by positivity) h1 h2H1.le
        _ = ε * q / (16 * M') := by rw [one_div]; exact Real.rpow_inv_rpow (by positivity) h2H1.ne'
    have huc : UniformContinuousOn (fun s : ℝ ↦ s ^ (2 * H - 2)) (Icc (δ / 2) ((t : ℝ) + 2)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous fun s hs ↦
        (continuousAt_id.rpow_const
          (Or.inl (by dsimp only [id_eq]; linarith [hs.1, hδ_pos]))).continuousWithinAt
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp huc
      (ε / (2 * M' * ((t : ℝ) + 1))) (by positivity)
    have hint_v (w : ℝ) : IntervalIntegrable (fun u ↦ φ u * |w - u| ^ (2 * H - 2)) volume 0 t := by
      simpa only [mul_comm] using (intervalIntegrable_abs_sub_rpow hp w 0 t).continuousOn_mul
        (uIcc_of_le t.coe_nonneg ▸ hφ_cont)
    refine ⟨min (δ / 2) η₁, lt_min (half_pos hδ_pos) hη₁_pos, fun v hv hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hv_δ2 : |v - v₀| < δ / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
    have hv_η₁ : |v - v₀| < η₁ := lt_of_lt_of_le hdist (min_le_right _ _)
    let S : Set ℝ := {u : ℝ | |u - v₀| < δ}
    have hS_meas : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
    let dom : ℝ → ℝ := fun u ↦
      S.indicator (fun u ↦ |v - u| ^ (2 * H - 2) + |v₀ - u| ^ (2 * H - 2)) u +
        ε / (2 * M' * ((t : ℝ) + 1))
    have hdom_int : IntervalIntegrable dom volume 0 (t : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
      exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
        ((intervalIntegrable_abs_sub_rpow hp v 0 t).add
          (intervalIntegrable_abs_sub_rpow hp v₀ 0 t))).indicator hS_meas).add
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    have hptwise : ∀ u ∈ Icc (0 : ℝ) (t : ℝ),
        |φ u * |v - u| ^ (2 * H - 2) - φ u * |v₀ - u| ^ (2 * H - 2)| ≤ M' * dom u := by
      intro u hu
      rw [show φ u * |v - u| ^ (2 * H - 2) - φ u * |v₀ - u| ^ (2 * H - 2) =
          φ u * (|v - u| ^ (2 * H - 2) - |v₀ - u| ^ (2 * H - 2)) by ring, abs_mul]
      refine mul_le_mul ((hφ_bdd u hu).trans (by linarith)) ?_ (abs_nonneg _) hM'_pos.le
      by_cases huS : u ∈ S
      · dsimp only [dom]; rw [Set.indicator_of_mem huS]
        have habs_tri := abs_sub (|v - u| ^ (2 * H - 2)) (|v₀ - u| ^ (2 * H - 2))
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at habs_tri
        linarith [show (0 : ℝ) ≤ ε / (2 * M' * ((t : ℝ) + 1)) by positivity]
      · dsimp only [dom]; rw [Set.indicator_of_notMem huS, zero_add]
        have hfar : δ ≤ |u - v₀| := not_lt.mp huS
        have htri : |u - v₀| ≤ |v - u| + |v - v₀| := by
          calc |u - v₀| = |(u - v) + (v - v₀)| := by ring_nf
            _ ≤ |u - v| + |v - v₀| := abs_add_le _ _
            _ = |v - u| + |v - v₀| := by rw [abs_sub_comm]
        let dvu : ℝ := |v - u|; let dv₀u : ℝ := |v₀ - u|
        have hvu_lo : δ / 2 ≤ dvu := by dsimp [dvu]; linarith
        have hv₀u_lo : δ / 2 ≤ dv₀u := by dsimp [dv₀u]; rw [abs_sub_comm]; linarith
        have hdist_lt : dist dvu dv₀u < η₁ := by
          dsimp [dvu, dv₀u]; rw [Real.dist_eq]
          exact lt_of_le_of_lt (by simpa using abs_abs_sub_abs_le (v - u) (v₀ - u)) hv_η₁
        have hres := hη₁ dvu
          ⟨hvu_lo, by dsimp [dvu]; rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hu.1, hu.2]⟩
          dv₀u
          ⟨hv₀u_lo,
            by dsimp [dv₀u]; rw [abs_le]; constructor <;> linarith [hv₀.1, hv₀.2, hu.1, hu.2]⟩
          hdist_lt
        rw [Real.dist_eq] at hres; exact hres.le
    have hstrip_bound (w : ℝ) (hw_close : |w - v₀| < δ) :
        (∫ u in Ioc (0 : ℝ) (t : ℝ), S.indicator (fun u ↦ |w - u| ^ (2 * H - 2)) u) ≤
          2 * (2 * δ) ^ q / q := by
      have hsub : Ioc (0 : ℝ) (t : ℝ) ∩ S ⊆ Ioc (v₀ - δ) (v₀ + δ) := by
        intro u ⟨_, huS⟩; change |u - v₀| < δ at huS; rw [abs_lt] at huS
        exact ⟨by linarith, by linarith⟩
      have hvw_bounds : v₀ - δ ≤ w ∧ w ≤ v₀ + δ := by
        rw [abs_lt] at hw_close; exact ⟨by linarith, by linarith⟩
      rw [integral_indicator hS_meas, Measure.restrict_restrict hS_meas, inter_comm]
      refine (setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
          (intervalIntegrable_abs_sub_rpow hp w (v₀ - δ) (v₀ + δ)))
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall hsub)).trans ?_
      rw [← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_abs_sub_rpow hp w (v₀ - δ) w)
          (intervalIntegrable_abs_sub_rpow hp w w (v₀ + δ))]
      have hL_val : ∫ u in (v₀ - δ)..w, |w - u| ^ (2 * H - 2) = (w - (v₀ - δ)) ^ q / q := by
        have hrew : (∫ u in (v₀ - δ)..w, |w - u| ^ (2 * H - 2)) =
            ∫ u in (v₀ - δ)..w, (w - u) ^ (2 * H - 2) :=
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [uIcc_of_le hvw_bounds.1] at hu; rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
        rw [hrew, intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ (2 * H - 2)) w,
          integral_rpow (Or.inl hp), show (2 : ℝ) * H - 2 + 1 = q by dsimp only [q]; ring,
          sub_self, Real.zero_rpow h2H1.ne']; ring
      have hR_val : ∫ u in w..(v₀ + δ), |w - u| ^ (2 * H - 2) = (v₀ + δ - w) ^ q / q := by
        have hrew : (∫ u in w..(v₀ + δ), |w - u| ^ (2 * H - 2)) =
            ∫ u in w..(v₀ + δ), (u - w) ^ (2 * H - 2) :=
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [uIcc_of_le hvw_bounds.2] at hu
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        rw [hrew, intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ (2 * H - 2)) w,
          integral_rpow (Or.inl hp), show (2 : ℝ) * H - 2 + 1 = q by dsimp only [q]; ring,
          sub_self, Real.zero_rpow h2H1.ne']; ring
      rw [hL_val, hR_val]
      have hp1 :=
        Real.rpow_le_rpow (sub_nonneg.mpr hvw_bounds.1) (by linarith : w - (v₀ - δ) ≤ 2 * δ) h2H1.le
      have hp2 :=
        Real.rpow_le_rpow (sub_nonneg.mpr hvw_bounds.2) (by linarith : v₀ + δ - w ≤ 2 * δ) h2H1.le
      calc (w - (v₀ - δ)) ^ q / q + (v₀ + δ - w) ^ q / q
        _ = ((w - (v₀ - δ)) ^ q + (v₀ + δ - w) ^ q) / q := by ring
        _ ≤ ((2 * δ) ^ q + (2 * δ) ^ q) / q := div_le_div_of_nonneg_right (by linarith) h2H1.le
        _ = 2 * (2 * δ) ^ q / q := by ring
    have hint_diff :
        |(∫ u in (0 : ℝ)..(t : ℝ), φ u * |v - u| ^ (2 * H - 2)) -
          ∫ u in (0 : ℝ)..(t : ℝ), φ u * |v₀ - u| ^ (2 * H - 2)| ≤
          ∫ u in (0 : ℝ)..(t : ℝ), M' * dom u := by
      rw [← intervalIntegral.integral_sub (hint_v v) (hint_v v₀)]
      exact (intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg).trans
        (intervalIntegral.integral_mono_on t.coe_nonneg
          ((hint_v v).sub (hint_v v₀)).abs (hdom_int.const_mul M') hptwise)
    have hdom_eval : (∫ u in (0 : ℝ)..(t : ℝ), M' * dom u) ≤ 3 / 4 * ε := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le t.coe_nonneg]
      have hsum1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
        (intervalIntegrable_abs_sub_rpow hp v 0 t)
      have hsum2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
        (intervalIntegrable_abs_sub_rpow hp v₀ 0 t)
      have hsplit_ind :
          (fun u ↦ S.indicator (fun u ↦ |v - u| ^ (2 * H - 2) + |v₀ - u| ^ (2 * H - 2)) u) =
          fun u ↦ S.indicator (fun u ↦ |v - u| ^ (2 * H - 2)) u +
            S.indicator (fun u ↦ |v₀ - u| ^ (2 * H - 2)) u := by
        ext u; exact congr_fun (Set.indicator_add S _ _) u
      have hint1 : IntegrableOn
          (fun u ↦ S.indicator (fun u ↦ |v - u| ^ (2 * H - 2) + |v₀ - u| ^ (2 * H - 2)) u)
          (Ioc 0 (t : ℝ)) := (hsum1.add hsum2).indicator hS_meas
      have hint2 : IntegrableOn (fun _ : ℝ ↦ ε / (2 * M' * ((t : ℝ) + 1))) (Ioc 0 (t : ℝ)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      dsimp only [dom]; rw [MeasureTheory.integral_add hint1 hint2]; simp_rw [hsplit_ind]
      rw [MeasureTheory.integral_add (hsum1.indicator hS_meas) (hsum2.indicator hS_meas),
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal t.coe_nonneg]
      have hb1 := hstrip_bound v (lt_trans hv_δ2 (half_lt_self hδ_pos))
      have hb2 := hstrip_bound v₀ (by simpa using hδ_pos)
      have hterm1 : M' * (4 * (2 * δ) ^ q / q) ≤ ε / 4 := by
        have h1 : 4 * (2 * δ) ^ q / q ≤ 4 * (ε * q / (16 * M')) / q :=
          div_le_div_of_nonneg_right (by linarith) h2H1.le
        have h2 : M' * (4 * (ε * q / (16 * M')) / q) = ε / 4 := by
          field_simp [hM'_pos.ne', h2H1.ne']; rw [mul_div_cancel_right₀ _ h2H1.ne']; norm_num
        nlinarith
      have hterm2 : M' * ((t : ℝ) * (ε / (2 * M' * ((t : ℝ) + 1)))) ≤ ε / 2 := by
        have h1 : (t : ℝ) * (ε / (2 * M' * ((t : ℝ) + 1))) ≤
            ((t : ℝ) + 1) * (ε / (2 * M' * ((t : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h2 : M' * (((t : ℝ) + 1) * (ε / (2 * M' * ((t : ℝ) + 1)))) = ε / 2 := by
          field_simp [hM'_pos.ne', (by linarith [t.coe_nonneg] : (t : ℝ) + 1 ≠ 0)]
        nlinarith
      have h12 : M' * ((2 * (2 * δ) ^ q / q + 2 * (2 * δ) ^ q / q) +
          (t : ℝ) * (ε / (2 * M' * ((t : ℝ) + 1)))) ≤ ε / 4 + ε / 2 := by
        rw [show 2 * (2 * δ) ^ q / q + 2 * (2 * δ) ^ q / q = 4 * (2 * δ) ^ q / q by ring]; linarith
      nlinarith [hb1, hb2, h12, hM'_pos]
    linarith
  have hG_ftc : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), G r - G 0 = ∫ v in (0 : ℝ)..r, G' v := fun r _ ↦ by
    simp [G, G', ← intervalIntegral.integral_const_mul]
  have hG'_int : IntervalIntegrable G' volume 0 (t : ℝ) :=
    (uIcc_of_le t.coe_nonneg ▸ hG'_cont).intervalIntegrable
  have hibp := ibp_primitives t.coe_nonneg hψ_ftc hG_ftc hψ_int hG'_int
  rw [show G 0 = 0 by simp [G], mul_zero, sub_zero] at hibp
  have hG_cont : ContinuousOn G (uIcc 0 (t : ℝ)) :=
    uIcc_of_le t.coe_nonneg ▸ continuousOn_of_ftc t.coe_nonneg hG_ftc hG'_int
  rw [intervalIntegral.integral_add (hψ_int.mul_continuousOn hG_cont)
    (hG'_int.continuousOn_mul (uIcc_of_le t.coe_nonneg ▸ hψ_cont))] at hibp
  rw [covariance_wienerIntegralFbm_eq_inner hX hH_pos t hψ_int hφ_int,
    inner_wienerIntegralFbm_eq_double_integral hX hH_pos t hψ_int hφ_int]
  have houter : (∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
      ψ' r * φ' u * fbmCov H r.toNNReal u.toNNReal) =
      (∫ r in (0 : ℝ)..(t : ℝ), ψ' r * (φ (t : ℝ) * fbmCov H r.toNNReal t)) -
        ∫ r in (0 : ℝ)..(t : ℝ), ψ' r * G r := by
    rw [← intervalIntegral.integral_sub
      (hψ_int.mul_continuousOn ((uIcc_of_le t.coe_nonneg).symm ▸ by
        refine (continuousOn_const (c := φ (t : ℝ))).mul ?_
        have hcoe : Continuous fun r : ℝ ↦ (r.toNNReal : ℝ) :=
          NNReal.continuous_coe.comp continuous_real_toNNReal
        exact (continuous_const.mul (((hcoe.rpow_const (p := 2 * H)
          fun _ ↦ Or.inr (by positivity)).add continuous_const).sub
          ((continuous_const.sub hcoe).abs.rpow_const (p := 2 * H)
            fun _ ↦ Or.inr (by positivity)))).continuousOn))
      (hψ_int.mul_continuousOn hG_cont)]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    have hmul : (∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H r.toNNReal u.toNNReal) =
        ψ' r * ∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H r.toNNReal u.toNNReal := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hsub := fbmCov_sub_integral_eq_double_integral_gt_half hH0 t hφ_ftc hφ_int hr.1 hr.2
    rw [hmul, ← mul_sub]; congr 1; dsimp only [G]; linarith
  have hsymm : (∫ r in (0 : ℝ)..(t : ℝ), ψ' r * (φ (t : ℝ) * fbmCov H r.toNNReal t)) =
      φ (t : ℝ) * ∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov H r.toNNReal t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hG'_mul : (∫ r in (0 : ℝ)..(t : ℝ), ψ r * G' r) =
      hurstCoupling H * ∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
        ψ r * φ u * |r - u| ^ (2 * H - 2) := by
    dsimp only [G']; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← mul_assoc, mul_comm (ψ r) (hurstCoupling H), mul_assoc,
      ← intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have h1_t :=
    fbmCov_sub_integral_eq_double_integral_gt_half hH0 t hφ_ftc hφ_int t.coe_nonneg le_rfl
  rw [Real.toNNReal_coe] at h1_t
  have h1_t' : ψ (t : ℝ) * φ (t : ℝ) * fbmCov H t t -
      ψ (t : ℝ) * (∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H t u.toNNReal) =
      ψ (t : ℝ) * G (t : ℝ) := by dsimp only [G]; linear_combination ψ (t : ℝ) * h1_t
  rw [houter, hsymm,
    show ψ (t : ℝ) * φ (t : ℝ) * fbmCov H t t -
        ψ (t : ℝ) * (∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H t u.toNNReal) -
        φ (t : ℝ) * (∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov H r.toNNReal t) +
        ((φ (t : ℝ) * ∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov H r.toNNReal t) -
          ∫ r in (0 : ℝ)..(t : ℝ), ψ' r * G r) =
      (ψ (t : ℝ) * φ (t : ℝ) * fbmCov H t t -
        ψ (t : ℝ) * (∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H t u.toNNReal)) -
        ∫ r in (0 : ℝ)..(t : ℝ), ψ' r * G r by ring,
    h1_t', hibp, hG'_mul, add_sub_cancel_left]

end RegularRegime

end Papers.arxiv_2206_02359
