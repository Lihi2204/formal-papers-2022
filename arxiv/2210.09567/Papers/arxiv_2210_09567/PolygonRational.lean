module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2210_09567.Domains
public import Papers.arxiv_2210_09567.PolygonGeometry

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Papers.arxiv_2210_09567.ConvexNearBest
import Papers.arxiv_2210_09567.SectorRational

/-!
# Root-Exponential and Interior-Geometric Rational Approximation on Convex Polygons

Proof of Theorem 3 (`\label{polygon}`) of `arXiv:2210.09567v1` under standard Lean axioms, together
with a concrete non-vacuity witness on a convex triangle with a square-root corner singularity:
1. Scaling invariance of `rayCauchyIntegral` and per-vertex keyhole ray-Cauchy subtraction
   (`exists_corner_ray_decomposition`) built on `slitUnitDisc_cauchy_eq` and
   `exists_rational_approx_rayCauchyIntegral`.
2. Gluing the corner-subtracted remainder $f - \sum_i R_i$ to an open thickening of $K$ via
   `exists_holomorphic_thickening_extension` and approximating it exponentially on all of $K$ via
   `exists_nearBestPolySeq_convex`.
3. Degree budgeting to establish `exists_rational_approx_convexPolygon` and instantiation on
   `unitTrianglePolygon` with a square-root singularity at $0$
   (`exists_rational_approx_convexPolygon_witness`).

## Main declarations

* `Papers.«arxiv-2210.09567».exists_rational_approx_convexPolygon`,
  `Papers.«arxiv-2210.09567».exists_rational_approx_convexPolygon_witness`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`):
* Section 1, Theorem 3 (`\label{polygon}`, lines 107--118) and Section 5 (line 459):
  `exists_rational_approx_convexPolygon`.
-/

public section

namespace Papers.arxiv_2210_09567

open Asymptotics Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped Pointwise Real

/-! ### 1. Ray-Cauchy Rescaling and Per-Vertex Keyhole Subtraction -/

private lemma rayCauchyIntegral_div_scale {a lam : ℝ} (hlam : 0 < lam) (g : ℝ → ℂ) (w : ℂ) :
    rayCauchyIntegral a g (w / (lam : ℂ)) =
      rayCauchyIntegral (lam * a) (fun s ↦ g (s / lam)) w := by
  rw [rayCauchyIntegral_apply, rayCauchyIntegral_apply]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ g (s / lam) / (-(s : ℂ) - w)) hlam.ne' (a := 0) (b := a)
  rw [mul_zero] at hsub
  have hcomp : ∫ (s : ℝ) in (0 : ℝ)..(lam * a), g (s / lam) / (-(s : ℂ) - w) =
      lam • ∫ (t : ℝ) in (0 : ℝ)..a, g (lam * t / lam) / (-((lam * t : ℝ) : ℂ) - w) := by
    have := congrArg (lam • ·) hsub.symm
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul] at this
    exact this
  rw [hcomp, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Complex.real_smul, mul_div_cancel_left₀ t hlam.ne']
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  push_cast
  by_cases hden : -(t : ℂ) - w / (lam : ℂ) = 0
  · have hden' : -((lam : ℂ) * (t : ℂ)) - w = 0 := by
      have := congrArg ((lam : ℂ) * ·) hden
      rw [mul_zero, mul_sub, mul_neg, mul_div_cancel₀ _ hlamC] at this; exact this
    rw [hden, hden', div_zero, mul_zero]
  · have hden' : -((lam : ℂ) * (t : ℂ)) - w ≠ 0 := fun h0 ↦ hden (by
      apply mul_left_cancel₀ hlamC
      rw [mul_zero, mul_sub, mul_neg, mul_div_cancel₀ _ hlamC]; exact h0)
    field_simp [hlamC, hden, hden']

private lemma isRationalOfDegOn_finset_sum {ι : Type*} (s : Finset ι) {d : ℕ} {S : Set ℂ}
    {g : ι → ℂ → ℂ} (hg : ∀ i ∈ s, IsRationalOfDegOn d S (g i)) :
    IsRationalOfDegOn (s.card * d) S (fun z ↦ ∑ i ∈ s, g i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isRationalOfDegOn_of_polynomial (P := 0) S (Nat.zero_le 0)
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    have hadd := (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    rw [isRationalOfDegOn_iff] at hadd ⊢
    obtain ⟨p, q, hp, hq, hq0, heq⟩ := hadd
    exact ⟨p, q, hp, hq, hq0, fun z hz ↦ by rw [Finset.sum_insert ha]; exact heq z hz⟩

private lemma exists_corner_ray_decomposition {k : ℕ} [NeZero k] {poly : Polygon ℂ k}
    {K : Set ℂ} (hpoly : IsConvexPolygon poly K) {f : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (i : Fin k) {Rᵢ : ℝ} (hRᵢ : 0 < Rᵢ) {Fᵢ : ℂ → ℂ}
    (hFᵢ_diff : DifferentiableOn ℂ Fᵢ (ball (poly i) Rᵢ \ exteriorBisectorRay poly i))
    (hFᵢ_eq : EqOn Fᵢ f ((ball (poly i) Rᵢ \ exteriorBisectorRay poly i) ∩ K))
    (hFᵢ_O : (fun z ↦ Fᵢ z - f (poly i)) =O[𝓝[ball (poly i) Rᵢ \ exteriorBisectorRay poly i]
      (poly i)] (fun z ↦ ‖z - poly i‖ ^ δ)) :
    ∃ (I_pos I_neg : ℂ → ℂ) (r_pos r_neg : ℕ → ℂ → ℂ),
      ContinuousOn I_pos K ∧ ContinuousOn I_neg K ∧
      (∃ U_off : Set ℂ, IsOpen U_off ∧ K \ {poly i} ⊆ U_off ∧
        DifferentiableOn ℂ I_pos U_off ∧ DifferentiableOn ℂ I_neg U_off) ∧
      (∃ r_loc > (0 : ℝ), ∃ H_loc : ℂ → ℂ, DifferentiableOn ℂ H_loc (ball (poly i) r_loc) ∧
        EqOn H_loc (fun z ↦ f z - (I_pos z + I_neg z)) (ball (poly i) r_loc ∩ K)) ∧
      (∀ m ≥ 1, IsRationalOfDegOn m K (r_pos m) ∧ IsRationalOfDegOn m K (r_neg m)) ∧
      (∃ C > (0 : ℝ),
        (fun m : ℕ ↦ Complex.supNormOn K (fun z ↦ I_pos z - r_pos m z)) =O[atTop]
          (fun m : ℕ ↦ Real.exp (-C * Real.sqrt m)) ∧
        (fun m : ℕ ↦ Complex.supNormOn K (fun z ↦ I_neg z - r_neg m z)) =O[atTop]
          (fun m : ℕ ↦ Real.exp (-C * Real.sqrt m))) ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ interior K →
        ∃ c > (0 : ℝ),
          limsup (fun m : ℕ ↦ ((Complex.supNormOn E (fun z ↦ I_pos z - r_pos m z) *
            Real.exp (c * m) : ℝ) : EReal)) atTop = 0 ∧
          limsup (fun m : ℕ ↦ ((Complex.supNormOn E (fun z ↦ I_neg z - r_neg m z) *
            Real.exp (c * m) : ℝ) : EReal)) atTop = 0 := by
  obtain ⟨_, hnd, _, hfr_eq⟩ := isConvexPolygon_iff.mp hpoly
  set bᵢ : ℂ := inwardBisectorUnit poly i
  have hb_norm : ‖bᵢ‖ = 1 := norm_inwardBisectorUnit_eq_one hnd i
  have hstar_b_norm : ‖star bᵢ‖ = 1 := by simp [hb_norm]
  have hb_mul_star : bᵢ * star bᵢ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hb_norm]; norm_num
  obtain ⟨cᵢ, hcᵢ, hcone⟩ := vertex_cone_bound_of_isConvexPolygon hpoly i
  set Θᵢ : ℝ := Real.arccos cᵢ
  have hΘᵢ_pos : 0 < Θᵢ := Real.arccos_pos.mpr hcᵢ.2
  have hΘᵢ_lt : Θᵢ < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hcᵢ.1 hcᵢ.2.le
  have hcos_Θᵢ : Real.cos Θᵢ = cᵢ := Real.cos_arccos (by linarith [hcᵢ.1]) hcᵢ.2.le
  set ηᵢ : ℝ := (Real.pi / 2 - Θᵢ) / 2
  have hηᵢ_pos : 0 < ηᵢ := by dsimp [ηᵢ]; linarith
  have hsum_lt : Θᵢ + ηᵢ < Real.pi / 2 := by dsimp [ηᵢ]; linarith
  obtain ⟨C₀, hC₀_pos, hC₀_ev⟩ := hFᵢ_O.exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC₀_ev
  obtain ⟨r_O, hr_O, hnear⟩ := hC₀_ev
  set rᵢ : ℝ := min (Rᵢ / 2) (r_O / 2)
  have hrᵢ_pos : 0 < rᵢ := lt_min (half_pos hRᵢ) (half_pos hr_O)
  obtain ⟨M_K, hM_K⟩ :=
    Metric.isBounded_iff_subset_closedBall (poly i) |>.mp hpoly.isCompact.isBounded
  set Sᵢ : ℝ := max rᵢ (2 * max M_K 1)
  have hSᵢ_pos : 0 < Sᵢ := lt_of_lt_of_le hrᵢ_pos (le_max_left _ _)
  have hK_norm_le : ∀ z ∈ K, ‖z - poly i‖ ≤ Sᵢ / 2 := fun z hz ↦ by
    have h1 : ‖z - poly i‖ ≤ M_K := by simpa [mem_closedBall, dist_eq_norm] using hM_K hz
    have h2 : M_K ≤ max M_K 1 := le_max_left _ _
    have h3 : 2 * max M_K 1 ≤ Sᵢ := le_max_right _ _
    linarith
  set lam : ℝ := rᵢ / Sᵢ
  have hlam_pos : 0 < lam := div_pos hrᵢ_pos hSᵢ_pos
  have hlam_le1 : lam ≤ 1 := (div_le_one hSᵢ_pos).mpr (le_max_left _ _)
  let ftilde : ℂ → ℂ := fun u ↦ if u = 0 then 0 else Fᵢ (poly i + (rᵢ : ℂ) * bᵢ * u) - f (poly i)
  have hmap_slit : ∀ u ∈ slitUnitDisc,
      poly i + (rᵢ : ℂ) * bᵢ * u ∈ ball (poly i) Rᵢ \ exteriorBisectorRay poly i ∧
      dist (poly i + (rᵢ : ℂ) * bᵢ * u) (poly i) < r_O := by
    intro u hu
    have hu_norm : ‖u‖ < 1 := (mem_slitUnitDisc_iff.mp hu).2.1
    have hdist : dist (poly i + (rᵢ : ℂ) * bᵢ * u) (poly i) = rᵢ * ‖u‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hrᵢ_pos.le, hb_norm, mul_one]
    have hlt_r : rᵢ * ‖u‖ < rᵢ := by nlinarith
    refine ⟨⟨?_, ?_⟩, hdist.trans_lt
      (hlt_r.trans_le ((min_le_right _ _).trans (half_le_self hr_O.le)))⟩
    · rw [mem_ball, hdist]
      exact hlt_r.trans_le ((min_le_left _ _).trans (half_le_self hRᵢ.le))
    · intro hmem; obtain ⟨t, ht_nn, hray⟩ := mem_exteriorBisectorRay_iff.mp hmem
      have hmul0 : ((rᵢ : ℂ) * u + (t : ℂ)) * bᵢ = 0 := by linear_combination hray
      have hb_ne : bᵢ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hb_norm; norm_num at hb_norm
      have hu_eq : u = -((t / rᵢ : ℝ) : ℂ) := by
        have hsum0 := (mul_eq_zero.mp hmul0).resolve_right hb_ne
        have hrC : (rᵢ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrᵢ_pos.ne'
        push_cast; apply mul_left_cancel₀ hrC
        calc (rᵢ : ℂ) * u = -(t : ℂ) := by linear_combination hsum0
          _ = (rᵢ : ℂ) * -((t : ℂ) / (rᵢ : ℂ)) := by field_simp [hrC]
      rw [slitUnitDisc_eq_ball_diff] at hu
      exact hu.2 ⟨by rw [hu_eq]; simp [div_nonneg ht_nn hrᵢ_pos.le], by rw [hu_eq]; simp⟩
  have hft_diff : DifferentiableOn ℂ ftilde slitUnitDisc := by
    refine DifferentiableOn.congr
      (f := fun u : ℂ ↦ Fᵢ (poly i + (rᵢ : ℂ) * bᵢ * u) - f (poly i))
      ((hFᵢ_diff.comp ((differentiableOn_const _).add
        ((differentiableOn_const _).mul differentiableOn_id))
        fun u hu ↦ (hmap_slit u hu).1).sub (differentiableOn_const _))
      fun u hu ↦ by simp only [ftilde, (mem_slitUnitDisc_iff.mp hu).1, ↓reduceIte]
  have hft_rpow : ∀ u ∈ insert (0 : ℂ) slitUnitDisc, ‖ftilde u‖ ≤ (C₀ * rᵢ ^ δ) * ‖u‖ ^ δ := by
    intro u hu
    rcases mem_insert_iff.mp hu with rfl | hu_slit
    · simp [ftilde, Real.zero_rpow hδ.ne']
    · have hu_ne : u ≠ 0 := (mem_slitUnitDisc_iff.mp hu_slit).1
      have hms := hmap_slit u hu_slit
      have h1 := hnear hms.2 hms.1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) δ)] at h1
      have hdist : ‖poly i + (rᵢ : ℂ) * bᵢ * u - poly i‖ = rᵢ * ‖u‖ := by
        rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hrᵢ_pos.le, hb_norm, mul_one]
      rw [hdist, Real.mul_rpow hrᵢ_pos.le (norm_nonneg u)] at h1
      simp only [ftilde, hu_ne, ↓reduceIte]; linarith
  have hft_bdd : ∃ B : ℝ, ∀ u ∈ slitUnitDisc, ‖ftilde u‖ ≤ B :=
    ⟨C₀ * rᵢ ^ δ, fun u hu ↦ (hft_rpow u (mem_insert_of_mem 0 hu)).trans
      (mul_le_of_le_one_right (by positivity)
        ((Real.rpow_le_rpow (norm_nonneg u) (mem_slitUnitDisc_iff.mp hu).2.1.le hδ.le).trans_eq
          (Real.one_rpow δ)))⟩
  have hft_O : ftilde =O[𝓝[insert (0 : ℂ) slitUnitDisc] (0 : ℂ)] (fun u : ℂ ↦ ‖u‖ ^ δ) :=
    Asymptotics.IsBigO.of_bound (C₀ * rᵢ ^ δ) (eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.of_forall fun u hu ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) δ)]; exact hft_rpow u hu))
  set ψᵢ : ℝ := Real.pi - ηᵢ
  obtain ⟨⟨B₁, hB₁, hg_pos_cont, hg_neg_cont, hg_pos_bdd, hg_neg_bdd⟩, hft_cauchy⟩ :=
    slitUnitDisc_cauchy_eq hΘᵢ_pos.le hΘᵢ_lt (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
      hηᵢ_pos hsum_lt hδ hft_diff hft_bdd hft_O
  let g_pos : ℝ → ℂ := fun t ↦ ftilde (-(t : ℂ) * Complex.exp (-(ηᵢ : ℂ) * I))
  let g_neg : ℝ → ℂ := fun t ↦ -ftilde (-(t : ℂ) * Complex.exp ((ηᵢ : ℂ) * I))
  set aᵢ : ℝ := lam * (3 / 4)
  have haᵢ_pos : 0 < aᵢ := by dsimp [aᵢ]; positivity
  have haᵢ_le1 : aᵢ ≤ 1 := by dsimp [aᵢ]; linarith
  let g_pos_sc : ℝ → ℂ := fun s ↦ g_pos (s / lam)
  let g_neg_sc : ℝ → ℂ := fun s ↦ g_neg (s / lam)
  have hdiv_mem : ∀ s ∈ Ioc 0 aᵢ, s / lam ∈ Ioc 0 (3 / 4) := fun s hs ↦
    ⟨div_pos hs.1 hlam_pos, (div_le_iff₀ hlam_pos).mpr (by dsimp [aᵢ] at hs; linarith [hs.2])⟩
  have hg_pos_sc_cont : ContinuousOn g_pos_sc (Ioc 0 aᵢ) :=
    hg_pos_cont.comp (continuous_id.div_const lam).continuousOn hdiv_mem
  have hg_neg_sc_cont : ContinuousOn g_neg_sc (Ioc 0 aᵢ) :=
    hg_neg_cont.comp (continuous_id.div_const lam).continuousOn hdiv_mem
  set B_sc : ℝ := B₁ / lam ^ δ
  have hB_sc : 0 ≤ B_sc := div_nonneg hB₁ (Real.rpow_nonneg hlam_pos.le δ)
  have hg_pos_sc_bdd : ∀ s ∈ Ioc 0 aᵢ, ‖g_pos_sc s‖ ≤ B_sc * s ^ δ := fun s hs ↦
    (hg_pos_bdd (s / lam) (hdiv_mem s hs)).trans_eq (by
      rw [Real.div_rpow hs.1.le hlam_pos.le]; dsimp [B_sc]; ring)
  have hg_neg_sc_bdd : ∀ s ∈ Ioc 0 aᵢ, ‖g_neg_sc s‖ ≤ B_sc * s ^ δ := fun s hs ↦
    (hg_neg_bdd (s / lam) (hdiv_mem s hs)).trans_eq (by
      rw [Real.div_rpow hs.1.le hlam_pos.le]; dsimp [B_sc]; ring)
  let κ : ℂ := 1 / (2 * (Real.pi : ℂ) * I)
  let Tᵢ : ℂ → ℂ := fun z ↦ (star bᵢ / (Sᵢ : ℂ)) * (z - poly i)
  let φ_pos : ℂ → ℂ := fun z ↦ Complex.exp ((ηᵢ : ℂ) * I) * Tᵢ z
  let φ_neg : ℂ → ℂ := fun z ↦ Complex.exp (-(ηᵢ : ℂ) * I) * Tᵢ z
  have hTᵢ_sec : ∀ z ∈ K, Tᵢ z ∈ closedRightSector (1 / 2) Θᵢ := fun z hzK ↦ by
    rw [mem_closedRightSector_iff]
    have hnorm : ‖Tᵢ z‖ = ‖z - poly i‖ / Sᵢ := by
      dsimp [Tᵢ]
      rw [norm_mul, norm_div, Complex.norm_conj, hb_norm, Complex.norm_real,
        Real.norm_of_nonneg hSᵢ_pos.le, one_div, inv_mul_eq_div]
    have hre : (Tᵢ z).re = (star bᵢ * (z - poly i)).re / Sᵢ := by
      dsimp [Tᵢ]; rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
    refine ⟨by rw [hnorm]; exact (div_le_iff₀ hSᵢ_pos).mpr (by linarith [hK_norm_le z hzK]), ?_⟩
    rw [hnorm, hre, hcos_Θᵢ, div_mul_eq_mul_div, mul_comm ‖z - poly i‖ cᵢ]
    exact div_le_div_of_nonneg_right (hcone z hzK) hSᵢ_pos.le
  have hφ_pos_sec : ∀ z ∈ K, φ_pos z ∈ closedRightSector (1 / 2) (Θᵢ + ηᵢ) := fun z hzK ↦
    exp_mul_mem_closedRightSector hΘᵢ_pos.le hηᵢ_pos.le hsum_lt.le (hTᵢ_sec z hzK)
  have hφ_neg_sec : ∀ z ∈ K, φ_neg z ∈ closedRightSector (1 / 2) (Θᵢ + ηᵢ) := fun z hzK ↦
    exp_neg_mul_mem_closedRightSector hΘᵢ_pos.le hηᵢ_pos.le hsum_lt.le (hTᵢ_sec z hzK)
  have hTᵢ_ne_zero : ∀ {z : ℂ}, z ≠ poly i → Tᵢ z ≠ 0 := fun hz_ne h0 ↦ by
    dsimp [Tᵢ] at h0
    have hsb_ne : star bᵢ ≠ 0 := fun hs0 ↦ by
      rw [hs0, norm_zero] at hstar_b_norm; norm_num at hstar_b_norm
    exact hz_ne (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
      (div_ne_zero hsb_ne (Complex.ofReal_ne_zero.mpr hSᵢ_pos.ne'))))
  let I_pos : ℂ → ℂ := fun z ↦ κ * rayCauchyIntegral aᵢ g_pos_sc (φ_pos z)
  let I_neg : ℂ → ℂ := fun z ↦ κ * rayCauchyIntegral aᵢ g_neg_sc (φ_neg z)
  obtain ⟨q_pos, hq_pos_deg, ⟨C₁, hC₁_pos, hq_pos_O⟩, hq_pos_int⟩ :=
    exists_rational_approx_rayCauchyIntegral (ρ := 1 / 2) haᵢ_pos haᵢ_le1
      (by norm_num) (by norm_num) (by positivity) hsum_lt hδ hB_sc hg_pos_sc_cont hg_pos_sc_bdd
  obtain ⟨q_neg, hq_neg_deg, ⟨C₂, hC₂_pos, hq_neg_O⟩, hq_neg_int⟩ :=
    exists_rational_approx_rayCauchyIntegral (ρ := 1 / 2) haᵢ_pos haᵢ_le1
      (by norm_num) (by norm_num) (by positivity) hsum_lt hδ hB_sc hg_neg_sc_cont hg_neg_sc_bdd
  let r_pos : ℕ → ℂ → ℂ := fun m z ↦ κ * q_pos m (φ_pos z)
  let r_neg : ℕ → ℂ → ℂ := fun m z ↦ κ * q_neg m (φ_neg z)
  have hφ_pos_cont : Continuous φ_pos := by dsimp [φ_pos, Tᵢ]; fun_prop
  have hφ_neg_cont : Continuous φ_neg := by dsimp [φ_neg, Tᵢ]; fun_prop
  have hI_pos_cont : ContinuousOn I_pos K :=
    continuousOn_const.mul ((continuousOn_rayCauchyIntegral_re_nonneg haᵢ_pos hδ hB_sc
      hg_pos_sc_cont hg_pos_sc_bdd).comp hφ_pos_cont.continuousOn fun z hzK ↦
        re_nonneg_of_mem_closedRightSector (by positivity) hsum_lt.le (hφ_pos_sec z hzK))
  have hI_neg_cont : ContinuousOn I_neg K :=
    continuousOn_const.mul ((continuousOn_rayCauchyIntegral_re_nonneg haᵢ_pos hδ hB_sc
      hg_neg_sc_cont hg_neg_sc_bdd).comp hφ_neg_cont.continuousOn fun z hzK ↦
        re_nonneg_of_mem_closedRightSector (by positivity) hsum_lt.le (hφ_neg_sec z hzK))
  refine ⟨I_pos, I_neg, r_pos, r_neg, hI_pos_cont, hI_neg_cont, ?_, ?_, ?_, ?_, ?_⟩
  · let U_off : Set ℂ := {w : ℂ | 0 < (φ_pos w).re ∧ 0 < (φ_neg w).re}
    have hU_open : IsOpen U_off :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp hφ_pos_cont)).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp hφ_neg_cont))
    refine ⟨U_off, hU_open, fun z ⟨hzK, hz_ne⟩ ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · have hne : z ≠ poly i := hz_ne
      exact ⟨re_pos_of_mem_closedRightSector_of_ne_zero (by positivity) hsum_lt
          (hφ_pos_sec z hzK) (mul_ne_zero (Complex.exp_ne_zero _) (hTᵢ_ne_zero hne)),
        re_pos_of_mem_closedRightSector_of_ne_zero (by positivity) hsum_lt
          (hφ_neg_sec z hzK) (mul_ne_zero (Complex.exp_ne_zero _) (hTᵢ_ne_zero hne))⟩
    · have hdp : DifferentiableAt ℂ (rayCauchyIntegral aᵢ g_pos_sc) (φ_pos w) :=
        differentiableAt_rayCauchyIntegral_of_notMem haᵢ_pos hδ hB_sc hg_pos_sc_cont hg_pos_sc_bdd
          fun t ht h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith [ht.1, hw.1]
      have hφp_diff : DifferentiableAt ℂ φ_pos w := by
        dsimp [φ_pos, Tᵢ]
        exact (differentiableAt_const _).mul ((differentiableAt_const _).mul
          (differentiableAt_id.sub (differentiableAt_const _)))
      exact ((differentiableAt_const κ).mul (hdp.comp w hφp_diff)).differentiableWithinAt
    · have hdn : DifferentiableAt ℂ (rayCauchyIntegral aᵢ g_neg_sc) (φ_neg w) :=
        differentiableAt_rayCauchyIntegral_of_notMem haᵢ_pos hδ hB_sc hg_neg_sc_cont hg_neg_sc_bdd
          fun t ht h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith [ht.1, hw.2]
      have hφn_diff : DifferentiableAt ℂ φ_neg w := by
        dsimp [φ_neg, Tᵢ]
        exact (differentiableAt_const _).mul ((differentiableAt_const _).mul
          (differentiableAt_id.sub (differentiableAt_const _)))
      exact ((differentiableAt_const κ).mul (hdn.comp w hφn_diff)).differentiableWithinAt
  · let U_coord : ℂ → ℂ := fun z ↦ (star bᵢ / (rᵢ : ℂ)) * (z - poly i)
    let H_loc : ℂ → ℂ := fun z ↦ f (poly i) + slitArcIntegral (3 / 4) ψᵢ ftilde (U_coord z)
    refine ⟨rᵢ / 2, half_pos hrᵢ_pos, H_loc, ?_, ?_⟩
    · have hU_maps : MapsTo U_coord (ball (poly i) (rᵢ / 2)) (ball (0 : ℂ) (3 / 4)) := fun z hz ↦ by
        rw [mem_ball, dist_eq_norm] at hz
        rw [mem_ball_zero_iff]; dsimp [U_coord]
        rw [norm_mul, norm_div, Complex.norm_conj, hb_norm, Complex.norm_real,
          Real.norm_of_nonneg hrᵢ_pos.le, one_div, inv_mul_eq_div]
        have : ‖z - poly i‖ / rᵢ < 1 / 2 := (div_lt_iff₀ hrᵢ_pos).mpr (by linarith)
        linarith
      have harc := differentiableOn_slitArcIntegral (ψ := ψᵢ) (by norm_num : (0 : ℝ) < 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1) (by dsimp [ψᵢ]; linarith [Real.pi_pos])
        (by dsimp [ψᵢ]; linarith) hft_diff
      exact (differentiableOn_const _).add (harc.comp ((differentiableOn_const _).mul
        (differentiableOn_id.sub (differentiableOn_const _))) hU_maps)
    · intro z ⟨hz_ball, hzK⟩
      have hu_sec : U_coord z ∈ closedRightSector (1 / 2) Θᵢ := by
        rw [mem_ball, dist_eq_norm] at hz_ball
        rw [mem_closedRightSector_iff]
        have hnorm : ‖U_coord z‖ = ‖z - poly i‖ / rᵢ := by
          dsimp [U_coord]
          rw [norm_mul, norm_div, Complex.norm_conj, hb_norm, Complex.norm_real,
            Real.norm_of_nonneg hrᵢ_pos.le, one_div, inv_mul_eq_div]
        have hre : (U_coord z).re = (star bᵢ * (z - poly i)).re / rᵢ := by
          dsimp [U_coord]; rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
        refine ⟨by rw [hnorm]; exact (div_le_iff₀ hrᵢ_pos).mpr (by linarith), ?_⟩
        rw [hnorm, hre, hcos_Θᵢ, div_mul_eq_mul_div, mul_comm ‖z - poly i‖ cᵢ]
        exact div_le_div_of_nonneg_right (hcone z hzK) hrᵢ_pos.le
      have hU_eq_div : U_coord z = Tᵢ z / (lam : ℂ) := by
        dsimp [U_coord, Tᵢ, lam]; push_cast
        have hrC : (rᵢ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrᵢ_pos.ne'
        have hSC : (Sᵢ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hSᵢ_pos.ne'
        field_simp [hrC, hSC]
      have hray_p : rayCauchyIntegral (3 / 4) g_pos (Complex.exp ((ηᵢ : ℂ) * I) * U_coord z) =
          rayCauchyIntegral aᵢ g_pos_sc (φ_pos z) := by
        rw [hU_eq_div, ← mul_div_assoc]
        exact rayCauchyIntegral_div_scale hlam_pos g_pos (φ_pos z)
      have hray_n : rayCauchyIntegral (3 / 4) g_neg (Complex.exp (-(ηᵢ : ℂ) * I) * U_coord z) =
          rayCauchyIntegral aᵢ g_neg_sc (φ_neg z) := by
        rw [hU_eq_div, ← mul_div_assoc]
        exact rayCauchyIntegral_div_scale hlam_pos g_neg (φ_neg z)
      have hft_val : ftilde (U_coord z) = f z - f (poly i) := by
        by_cases hz_eq : z = poly i
        · subst hz_eq; simp [U_coord, ftilde]
        · have hu_ne : U_coord z ≠ 0 := by
            rw [hU_eq_div]; exact div_ne_zero (hTᵢ_ne_zero hz_eq)
              (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
          have hback : poly i + (rᵢ : ℂ) * bᵢ * U_coord z = z := by
            dsimp [U_coord]
            have hrC : (rᵢ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrᵢ_pos.ne'
            calc poly i + (rᵢ : ℂ) * bᵢ * (star bᵢ / (rᵢ : ℂ) * (z - poly i))
                = poly i + (bᵢ * star bᵢ) * ((rᵢ : ℂ) / (rᵢ : ℂ)) * (z - poly i) := by ring
              _ = poly i + 1 * 1 * (z - poly i) := by rw [hb_mul_star, div_self hrC]
              _ = z := by ring
          have hz_in_R : z ∈ ball (poly i) Rᵢ := by
            rw [mem_ball] at hz_ball ⊢
            have h1 : rᵢ / 2 < Rᵢ := by have := min_le_left (Rᵢ / 2) (r_O / 2); linarith
            exact hz_ball.trans h1
          have hz_off : z ∉ exteriorBisectorRay poly i :=
            notMem_exteriorBisectorRay_of_ne_vertex hpoly i hzK hz_eq
          simp only [ftilde, hu_ne, ↓reduceIte, hback, hFᵢ_eq ⟨⟨hz_in_R, hz_off⟩, hzK⟩]
      have hcauchy := hft_cauchy (U_coord z) hu_sec
      change ftilde (U_coord z) = slitArcIntegral (3 / 4) ψᵢ ftilde (U_coord z) +
        κ * rayCauchyIntegral (3 / 4) g_pos (Complex.exp ((ηᵢ : ℂ) * I) * U_coord z) +
        κ * rayCauchyIntegral (3 / 4) g_neg (Complex.exp (-(ηᵢ : ℂ) * I) * U_coord z) at hcauchy
      rw [hft_val, hray_p, hray_n] at hcauchy
      dsimp [H_loc, I_pos, I_neg]; linear_combination -hcauchy
  · intro m hm
    let a_p : ℂ := Complex.exp ((ηᵢ : ℂ) * I) * (star bᵢ / (Sᵢ : ℂ))
    let b_p : ℂ := -(a_p * poly i)
    let a_n : ℂ := Complex.exp (-(ηᵢ : ℂ) * I) * (star bᵢ / (Sᵢ : ℂ))
    let b_n : ℂ := -(a_n * poly i)
    have hφp_aff : ∀ z, a_p * z + b_p = φ_pos z := fun z ↦ by dsimp [a_p, b_p, φ_pos, Tᵢ]; ring
    have hφn_aff : ∀ z, a_n * z + b_n = φ_neg z := fun z ↦ by dsimp [a_n, b_n, φ_neg, Tᵢ]; ring
    have h1 := ((hq_pos_deg m hm).comp_affine a_p b_p fun z hz ↦ by
      dsimp only; rw [hφp_aff]; exact hφ_pos_sec z hz).const_mul κ
    have h2 := ((hq_neg_deg m hm).comp_affine a_n b_n fun z hz ↦ by
      dsimp only; rw [hφn_aff]; exact hφ_neg_sec z hz).const_mul κ
    refine ⟨?_, ?_⟩
    · rw [isRationalOfDegOn_iff] at h1 ⊢; obtain ⟨p, q, hp, hq, hq0, heq⟩ := h1
      exact ⟨p, q, hp, hq, hq0, fun z hz ↦ by simpa [r_pos, hφp_aff] using heq z hz⟩
    · rw [isRationalOfDegOn_iff] at h2 ⊢; obtain ⟨p, q, hp, hq, hq0, heq⟩ := h2
      exact ⟨p, q, hp, hq, hq0, fun z hz ↦ by simpa [r_neg, hφn_aff] using heq z hz⟩
  · set C : ℝ := min C₁ C₂
    have hC_pos : 0 < C := lt_min hC₁_pos hC₂_pos
    obtain ⟨K₁, hK₁_pos, hK₁_ev⟩ := hq_pos_O.exists_pos
    obtain ⟨K₂, hK₂_pos, hK₂_ev⟩ := hq_neg_O.exists_pos
    rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hK₁_ev hK₂_ev
    obtain ⟨N₁, hN₁⟩ := hK₁_ev; obtain ⟨N₂, hN₂⟩ := hK₂_ev
    refine ⟨C, hC_pos, ?_, ?_⟩
    · refine Asymptotics.IsBigO.of_bound (‖κ‖ * K₁)
        (Filter.eventually_atTop.mpr ⟨max 1 N₁, fun m hm ↦ ?_⟩)
      have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
      have hsup := hN₁ m ((le_max_right _ _).trans hm)
      rw [Real.norm_of_nonneg (Complex.supNormOn_nonneg _ _),
        Real.norm_of_nonneg (Real.exp_pos _).le] at hsup ⊢
      have hcont : ContinuousOn (fun w ↦ rayCauchyIntegral aᵢ g_pos_sc w - q_pos m w)
          (closedRightSector (1 / 2) (Θᵢ + ηᵢ)) :=
        ((continuousOn_rayCauchyIntegral_re_nonneg haᵢ_pos hδ hB_sc hg_pos_sc_cont
          hg_pos_sc_bdd).mono fun w hw ↦
            re_nonneg_of_mem_closedRightSector (by positivity) hsum_lt.le hw).sub
          (hq_pos_deg m hm1).continuousOn
      refine Complex.supNormOn_le (fun z hzK ↦ ?_) (by positivity)
      rw [show I_pos z - r_pos m z =
          κ * (rayCauchyIntegral aᵢ g_pos_sc (φ_pos z) - q_pos m (φ_pos z)) by
            dsimp [I_pos, r_pos]; ring, norm_mul]
      have h1 := Complex.norm_le_supNormOn (isCompact_closedRightSector (1 / 2) (Θᵢ + ηᵢ))
        hcont (hφ_pos_sec z hzK)
      have hexp : Real.exp (-C₁ * Real.sqrt m) ≤ Real.exp (-C * Real.sqrt m) :=
        Real.exp_le_exp.mpr (by have := min_le_left C₁ C₂; nlinarith [Real.sqrt_nonneg m])
      exact (mul_le_mul_of_nonneg_left ((h1.trans hsup).trans
        (mul_le_mul_of_nonneg_left hexp hK₁_pos.le)) (norm_nonneg κ)).trans_eq (by ring)
    · refine Asymptotics.IsBigO.of_bound (‖κ‖ * K₂)
        (Filter.eventually_atTop.mpr ⟨max 1 N₂, fun m hm ↦ ?_⟩)
      have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
      have hsup := hN₂ m ((le_max_right _ _).trans hm)
      rw [Real.norm_of_nonneg (Complex.supNormOn_nonneg _ _),
        Real.norm_of_nonneg (Real.exp_pos _).le] at hsup ⊢
      have hcont : ContinuousOn (fun w ↦ rayCauchyIntegral aᵢ g_neg_sc w - q_neg m w)
          (closedRightSector (1 / 2) (Θᵢ + ηᵢ)) :=
        ((continuousOn_rayCauchyIntegral_re_nonneg haᵢ_pos hδ hB_sc hg_neg_sc_cont
          hg_neg_sc_bdd).mono fun w hw ↦
            re_nonneg_of_mem_closedRightSector (by positivity) hsum_lt.le hw).sub
          (hq_neg_deg m hm1).continuousOn
      refine Complex.supNormOn_le (fun z hzK ↦ ?_) (by positivity)
      rw [show I_neg z - r_neg m z =
          κ * (rayCauchyIntegral aᵢ g_neg_sc (φ_neg z) - q_neg m (φ_neg z)) by
            dsimp [I_neg, r_neg]; ring, norm_mul]
      have h1 := Complex.norm_le_supNormOn (isCompact_closedRightSector (1 / 2) (Θᵢ + ηᵢ))
        hcont (hφ_neg_sec z hzK)
      have hexp : Real.exp (-C₂ * Real.sqrt m) ≤ Real.exp (-C * Real.sqrt m) :=
        Real.exp_le_exp.mpr (by have := min_le_right C₁ C₂; nlinarith [Real.sqrt_nonneg m])
      exact (mul_le_mul_of_nonneg_left ((h1.trans hsup).trans
        (mul_le_mul_of_nonneg_left hexp hK₂_pos.le)) (norm_nonneg κ)).trans_eq (by ring)
  · intro E hE_comp hE_int
    have hE_K : E ⊆ K := hE_int.trans interior_subset
    have hvi_not_int : poly i ∉ interior K :=
      (hfr_eq ▸ Polygon.apply_mem_boundary (R := ℝ) (poly := poly) (i := i)).2
    have h0_pos : (0 : ℂ) ∉ φ_pos '' E := by
      rintro ⟨z, hzE, h0⟩
      have hTz : Tᵢ z = 0 := (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
      have hz_eq : z = poly i := by by_contra hne; exact hTᵢ_ne_zero hne hTz
      exact hvi_not_int (hz_eq ▸ hE_int hzE)
    have h0_neg : (0 : ℂ) ∉ φ_neg '' E := by
      rintro ⟨z, hzE, h0⟩
      have hTz : Tᵢ z = 0 := (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
      have hz_eq : z = poly i := by by_contra hne; exact hTᵢ_ne_zero hne hTz
      exact hvi_not_int (hz_eq ▸ hE_int hzE)
    obtain ⟨c₁, hc₁, hlim₁⟩ := hq_pos_int (φ_pos '' E) (hE_comp.image hφ_pos_cont)
      (by rintro _ ⟨z, hz, rfl⟩; exact hφ_pos_sec z (hE_K hz)) h0_pos
    obtain ⟨c₂, hc₂, hlim₂⟩ := hq_neg_int (φ_neg '' E) (hE_comp.image hφ_neg_cont)
      (by rintro _ ⟨z, hz, rfl⟩; exact hφ_neg_sec z (hE_K hz)) h0_neg
    set c : ℝ := min c₁ c₂
    have hc_pos : 0 < c := lt_min hc₁ hc₂
    refine ⟨c, hc_pos, ?_, ?_⟩
    · rw [ereal_limsup_eq_zero_iff_tendsto_zero (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (Complex.supNormOn_nonneg _ _) (Real.exp_pos _).le)]
      have ht₁ := (ereal_limsup_eq_zero_iff_tendsto_zero (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (Complex.supNormOn_nonneg _ _) (Real.exp_pos _).le)).mp hlim₁
      refine squeeze_zero (fun m ↦ mul_nonneg (Complex.supNormOn_nonneg _ _) (Real.exp_pos _).le)
        (fun m ↦ ?_) (by simpa only [mul_zero] using ht₁.const_mul ‖κ‖)
      have hsup_eq : Complex.supNormOn E (fun z ↦ I_pos z - r_pos m z) =
          ‖κ‖ * Complex.supNormOn (φ_pos '' E)
            (fun w ↦ rayCauchyIntegral aᵢ g_pos_sc w - q_pos m w) := by
        rw [show (fun z ↦ I_pos z - r_pos m z) =
            κ • fun z ↦ rayCauchyIntegral aᵢ g_pos_sc (φ_pos z) - q_pos m (φ_pos z) by
              ext z; dsimp [I_pos, r_pos, Pi.smul_apply]; ring,
          Complex.supNormOn_smul, Complex.supNormOn_def, Complex.supNormOn_def, ← Set.image_comp]
        rfl
      rw [hsup_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg m)))
        (Complex.supNormOn_nonneg _ _)) (norm_nonneg κ)
    · rw [ereal_limsup_eq_zero_iff_tendsto_zero (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (Complex.supNormOn_nonneg _ _) (Real.exp_pos _).le)]
      have ht₂ := (ereal_limsup_eq_zero_iff_tendsto_zero (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (Complex.supNormOn_nonneg _ _) (Real.exp_pos _).le)).mp hlim₂
      refine squeeze_zero (fun m ↦ mul_nonneg (Complex.supNormOn_nonneg _ _) (Real.exp_pos _).le)
        (fun m ↦ ?_) (by simpa only [mul_zero] using ht₂.const_mul ‖κ‖)
      have hsup_eq : Complex.supNormOn E (fun z ↦ I_neg z - r_neg m z) =
          ‖κ‖ * Complex.supNormOn (φ_neg '' E)
            (fun w ↦ rayCauchyIntegral aᵢ g_neg_sc w - q_neg m w) := by
        rw [show (fun z ↦ I_neg z - r_neg m z) =
            κ • fun z ↦ rayCauchyIntegral aᵢ g_neg_sc (φ_neg z) - q_neg m (φ_neg z) by
              ext z; dsimp [I_neg, r_neg, Pi.smul_apply]; ring,
          Complex.supNormOn_smul, Complex.supNormOn_def, Complex.supNormOn_def, ← Set.image_comp]
        rfl
      rw [hsup_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg m)))
        (Complex.supNormOn_nonneg _ _)) (norm_nonneg κ)

/-! ### 2. Theorem 3 (`\label{polygon}`) on Convex Polygons -/

/-- **Theorem 3 (`\label{polygon}`)**: Root-exponential uniform rational approximation on a convex
polygon with simultaneous geometric convergence on every compact interior subset. -/
theorem exists_rational_approx_convexPolygon {k : ℕ} [NeZero k] {poly : Polygon ℂ k}
    {K : Set ℂ} (hpoly : IsConvexPolygon poly K) {f : ℂ → ℂ}
    (hf_int : DifferentiableOn ℂ f (interior K))
    (hf_side : ∀ i : Fin k, ∃ U : Set ℂ, IsOpen U ∧ openPolygonSide poly i ⊆ U ∧
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ EqOn F f (U ∩ K))
    {δ : ℝ} (hδ : 0 < δ)
    (hf_corner : ∀ i : Fin k, ∃ Rᵢ > (0 : ℝ), ∃ Fᵢ : ℂ → ℂ,
      DifferentiableOn ℂ Fᵢ (ball (poly i) Rᵢ \ exteriorBisectorRay poly i) ∧
      EqOn Fᵢ f ((ball (poly i) Rᵢ \ exteriorBisectorRay poly i) ∩ K) ∧
      (fun z ↦ Fᵢ z - f (poly i)) =O[𝓝[ball (poly i) Rᵢ \ exteriorBisectorRay poly i]
        (poly i)] (fun z ↦ ‖z - poly i‖ ^ δ)) :
    ∃ r : ℕ → (ℂ → ℂ),
      (∀ n ≥ 1, IsRationalOfDegOn n K (r n)) ∧
      (∃ C > (0 : ℝ),
        (fun n : ℕ ↦ Complex.supNormOn K (fun z ↦ f z - r n z)) =O[atTop]
          (fun n : ℕ ↦ Real.exp (-C * Real.sqrt n))) ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ interior K →
        ∃ c > (0 : ℝ),
          limsup (fun n : ℕ ↦ ((Complex.supNormOn E (fun z ↦ f z - r n z) *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  classical
  obtain ⟨hsimple, _, hK_eq, hfr_eq⟩ := isConvexPolygon_iff.mp hpoly
  have hK_int : (interior K).Nonempty := interior_nonempty_of_isConvexPolygon hpoly
  have hdecomp : ∀ i : Fin k,
      ∃ (I_pos I_neg : ℂ → ℂ) (r_pos r_neg : ℕ → ℂ → ℂ),
        ContinuousOn I_pos K ∧ ContinuousOn I_neg K ∧
        (∃ U_off : Set ℂ, IsOpen U_off ∧ K \ {poly i} ⊆ U_off ∧
          DifferentiableOn ℂ I_pos U_off ∧ DifferentiableOn ℂ I_neg U_off) ∧
        (∃ r_loc > (0 : ℝ), ∃ H_loc : ℂ → ℂ, DifferentiableOn ℂ H_loc (ball (poly i) r_loc) ∧
          EqOn H_loc (fun z ↦ f z - (I_pos z + I_neg z)) (ball (poly i) r_loc ∩ K)) ∧
        (∀ m ≥ 1, IsRationalOfDegOn m K (r_pos m) ∧ IsRationalOfDegOn m K (r_neg m)) ∧
        (∃ C > (0 : ℝ),
          (fun m : ℕ ↦ Complex.supNormOn K (fun z ↦ I_pos z - r_pos m z)) =O[atTop]
            (fun m : ℕ ↦ Real.exp (-C * Real.sqrt m)) ∧
          (fun m : ℕ ↦ Complex.supNormOn K (fun z ↦ I_neg z - r_neg m z)) =O[atTop]
            (fun m : ℕ ↦ Real.exp (-C * Real.sqrt m))) ∧
        ∀ E : Set ℂ, IsCompact E → E ⊆ interior K →
          ∃ c > (0 : ℝ),
            limsup (fun m : ℕ ↦ ((Complex.supNormOn E (fun z ↦ I_pos z - r_pos m z) *
              Real.exp (c * m) : ℝ) : EReal)) atTop = 0 ∧
            limsup (fun m : ℕ ↦ ((Complex.supNormOn E (fun z ↦ I_neg z - r_neg m z) *
              Real.exp (c * m) : ℝ) : EReal)) atTop = 0 := fun i ↦ by
    obtain ⟨Rᵢ, hRᵢ, Fᵢ, hFᵢ_diff, hFᵢ_eq, hFᵢ_O⟩ := hf_corner i
    exact exists_corner_ray_decomposition hpoly hδ i hRᵢ hFᵢ_diff hFᵢ_eq hFᵢ_O
  choose I_pos I_neg r_pos r_neg hI_pos_cont hI_neg_cont hI_off hI_loc hr_deg hr_O hr_int
    using hdecomp
  choose U_off hU_off_open hU_off_sub hI_pos_diff hI_neg_diff using hI_off
  choose r_loc hr_loc_pos H_loc hH_loc_diff hH_loc_eq using hI_loc
  let f_rem : ℂ → ℂ := fun z ↦ f z - ∑ i : Fin k, (I_pos i z + I_neg i z)
  have hsum_off : ∀ (s : Finset (Fin k)) {z : ℂ}, z ∈ K → (∀ i ∈ s, z ≠ poly i) →
      ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
        DifferentiableOn ℂ (fun w ↦ ∑ i ∈ s, (I_pos i w + I_neg i w)) U := by
    intro s z hzK hne
    let U : Set ℂ := ⋂ i ∈ s, U_off i
    refine ⟨U, isOpen_biInter_finset fun i _ ↦ hU_off_open i,
      mem_iInter₂.mpr fun i hi ↦ hU_off_sub i ⟨hzK, hne i hi⟩,
      DifferentiableOn.fun_sum fun i hi ↦
        ((hI_pos_diff i).mono (biInter_subset_of_mem hi)).add
          ((hI_neg_diff i).mono (biInter_subset_of_mem hi))⟩
  have hvertex_loc : ∀ j : Fin k, ∃ r > (0 : ℝ), ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (ball (poly j) r) ∧ EqOn H f_rem (ball (poly j) r ∩ K) := by
    intro j
    have hvj_K : poly j ∈ K := hK_eq ▸ subset_convexHull ℝ (range poly) ⟨j, rfl⟩
    let s : Finset (Fin k) := Finset.univ.erase j
    obtain ⟨U, hU_open, hvj_U, hU_diff⟩ := hsum_off s hvj_K fun i hi hEq ↦
      (Finset.mem_erase.mp hi).1 (vertex_injective_of_isSimple hsimple hEq.symm)
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter hU_open) (poly j)
      ⟨mem_ball_self (hr_loc_pos j), hvj_U⟩
    let H : ℂ → ℂ := fun w ↦ H_loc j w - ∑ i ∈ s, (I_pos i w + I_neg i w)
    refine ⟨ρ, hρ_pos, H, ((hH_loc_diff j).mono (hball.trans inter_subset_left)).sub
      (hU_diff.mono (hball.trans inter_subset_right)), fun w ⟨hw_ball, hwK⟩ ↦ ?_⟩
    have hw_loc := hH_loc_eq j ⟨(hball hw_ball).1, hwK⟩
    have hsplit : ∑ i : Fin k, (I_pos i w + I_neg i w) =
        (I_pos j w + I_neg j w) + ∑ i ∈ s, (I_pos i w + I_neg i w) :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ I_pos i w + I_neg i w) (Finset.mem_univ j)).symm
    dsimp [H, f_rem]; rw [hw_loc, hsplit]; ring
  have hf_rem_loc : ∀ z ∈ K, ∃ r > (0 : ℝ), ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (ball z r) ∧ EqOn H f_rem (ball z r ∩ K) := by
    intro z hzK
    by_cases hzi : z ∈ interior K
    · obtain ⟨U, hU_open, hzU, hU_diff⟩ := hsum_off Finset.univ hzK fun i _ hEq ↦
        (hfr_eq ▸ Polygon.apply_mem_boundary (R := ℝ) (poly := poly) (i := i)).2 (hEq ▸ hzi)
      obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter hU_open) z ⟨hzi, hzU⟩
      exact ⟨ρ, hρ_pos, f_rem, (hf_int.mono (hball.trans inter_subset_left)).sub
        (hU_diff.mono (hball.trans inter_subset_right)), fun _ _ ↦ rfl⟩
    · have hz_fr : z ∈ poly.boundary ℝ := hfr_eq ▸
        ⟨hpoly.isCompact.isClosed.closure_eq.symm ▸ hzK, hzi⟩
      obtain ⟨j, t, ⟨ht0, ht1⟩, rfl⟩ := Polygon.mem_boundary_iff.mp hz_fr
      rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
      · simpa [Polygon.edgePath] using hvertex_loc j
      · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
        · simpa [Polygon.edgePath] using hvertex_loc (finRotate k j)
        · have hz_side : poly.edgePath ℝ j t ∈ openPolygonSide poly j :=
            mem_openPolygonSide_iff.mpr ⟨t, ⟨ht0_pos, ht1_lt⟩, rfl⟩
          obtain ⟨U_s, hU_s_open, hU_s_sub, F, hF_diff, hF_eq⟩ := hf_side j
          obtain ⟨U, hU_open, hzU, hU_diff⟩ := hsum_off Finset.univ hzK fun i _ ↦
            openPolygonSide_disjoint_vertices hsimple j i hz_side
          obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp (hU_s_open.inter hU_open) _
            ⟨hU_s_sub hz_side, hzU⟩
          let H : ℂ → ℂ := fun w ↦ F w - ∑ i : Fin k, (I_pos i w + I_neg i w)
          refine ⟨ρ, hρ_pos, H, (hF_diff.mono (hball.trans inter_subset_left)).sub
            (hU_diff.mono (hball.trans inter_subset_right)), fun w ⟨hw_ball, hwK⟩ ↦ ?_⟩
          dsimp [H, f_rem]; rw [hF_eq ⟨(hball hw_ball).1, hwK⟩]
  obtain ⟨δ_u, hδ_u_pos, G, hG_diff, hG_eq⟩ :=
    exists_holomorphic_thickening_extension hpoly.isCompact hpoly.convex hK_int hf_rem_loc
  set K_c : Set ℂ := cthickening (δ_u / 2) K
  have hKc_comp : IsCompact K_c := hpoly.isCompact.cthickening
  have hKc_conv : Convex ℝ K_c := hpoly.convex.cthickening (δ_u / 2)
  have hK_sub_intKc : K ⊆ interior K_c :=
    subset_interior_iff_mem_nhdsSet.mpr (cthickening_mem_nhdsSet K (half_pos hδ_u_pos))
  have hKc_int : (interior K_c).Nonempty := hK_int.mono (interior_subset.trans hK_sub_intKc)
  have hKc_sub_th : K_c ⊆ thickening δ_u K :=
    cthickening_subset_thickening' hδ_u_pos (half_lt_self hδ_u_pos) K
  have hG_disk : MemDiskAlgebraOn K_c G :=
    memDiskAlgebraOn_iff.mpr
      ⟨hG_diff.continuousOn.mono hKc_sub_th, hG_diff.mono (interior_subset.trans hKc_sub_th)⟩
  obtain ⟨P, hP_near, hP_exp⟩ := exists_nearBestPolySeq_convex hKc_comp hKc_conv hKc_int hG_disk
  have hP_deg : ∀ m ≥ 1, (P m).natDegree ≤ m := (isNearBestPolySeq_iff.mp hP_near).1
  obtain ⟨c_rem, hc_rem_pos, hP_lim⟩ := hP_exp K hpoly.isCompact hK_sub_intKc
  have hP_lim_rem : limsup (fun m : ℕ ↦ ((Complex.supNormOn K (fun z ↦ f_rem z - (P m).eval z) *
      Real.exp (c_rem * m) : ℝ) : EReal)) atTop = 0 := by
    have hcongr : ∀ m, Complex.supNormOn K (fun z ↦ f_rem z - (P m).eval z) =
        Complex.supNormOn K (fun z ↦ G z - (P m).eval z) := fun m ↦
      Complex.supNormOn_congr fun z hzK ↦ by rw [hG_eq hzK]
    simpa only [hcongr] using hP_lim
  obtain ⟨N_rem, hN_rem⟩ := Metric.tendsto_atTop.mp ((ereal_limsup_eq_zero_iff_tendsto_zero
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Complex.supNormOn_nonneg _ _)
      (Real.exp_pos _).le)).mp hP_lim_rem) 1 zero_lt_one
  have hrem_exp : ∀ m ≥ N_rem,
      Complex.supNormOn K (fun z ↦ f_rem z - (P m).eval z) ≤ Real.exp (-c_rem * m) := fun m hm ↦ by
    have hd := (hN_rem m hm).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Complex.supNormOn_nonneg _ _)
      (Real.exp_pos _).le)] at hd
    exact ((le_div_iff₀ (Real.exp_pos (c_rem * m))).mpr hd).trans_eq
      (by rw [one_div, ← Real.exp_neg, neg_mul])
  have hf_rem_cont : ContinuousOn f_rem K := (hG_diff.continuousOn.mono
    (self_subset_thickening hδ_u_pos K)).congr fun z hzK ↦ (hG_eq hzK).symm
  set D : ℕ := 1 + 2 * k
  have hD_pos : 0 < D := by dsimp [D]; omega
  let r : ℕ → ℂ → ℂ := fun n z ↦
    if D ≤ n then
      (P (n / D)).eval z + ∑ i : Fin k, (r_pos i (n / D) z + r_neg i (n / D) z)
    else 0
  have hpt_err : ∀ {n : ℕ}, D ≤ n → ∀ z : ℂ,
      ‖f z - r n z‖ ≤ ‖f_rem z - (P (n / D)).eval z‖ +
        ∑ i : Fin k, (‖I_pos i z - r_pos i (n / D) z‖ + ‖I_neg i z - r_neg i (n / D) z‖) := by
    intro n hnD z
    have hEq : f z - r n z = (f_rem z - (P (n / D)).eval z) +
        ∑ i : Fin k, ((I_pos i z - r_pos i (n / D) z) + (I_neg i z - r_neg i (n / D) z)) := by
      simp only [r, hnD, ↓reduceIte, f_rem]
      have hsum : ∑ i : Fin k, (I_pos i z - r_pos i (n / D) z + (I_neg i z - r_neg i (n / D) z)) =
          (∑ i : Fin k, (I_pos i z + I_neg i z)) -
            ∑ i : Fin k, (r_pos i (n / D) z + r_neg i (n / D) z) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]; ring
    rw [hEq]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    exact Finset.sum_le_sum fun i _ ↦ norm_add_le _ _
  have hdiv_ge : ∀ {n : ℕ}, 2 * D ≤ n → (n : ℝ) / (2 * (D : ℝ)) ≤ ((n / D : ℕ) : ℝ) := by
    intro n hn
    have hnat : n ≤ 2 * D * (n / D) := by
      have hq1 : 1 ≤ n / D := Nat.div_pos (by omega) hD_pos
      have hmod : n % D < D := Nat.mod_lt n hD_pos
      have hdm : D * (n / D) + n % D = n := Nat.div_add_mod n D
      have hD_le : D ≤ D * (n / D) := Nat.le_mul_of_pos_right D hq1
      calc n = D * (n / D) + n % D := hdm.symm
        _ ≤ D * (n / D) + D := by omega
        _ ≤ D * (n / D) + D * (n / D) := Nat.add_le_add_left hD_le _
        _ = 2 * D * (n / D) := by ring
    have hcast : (n : ℝ) ≤ (2 * (D : ℝ)) * ((n / D : ℕ) : ℝ) := by exact_mod_cast hnat
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (D : ℝ))).mpr (by linarith)
  refine ⟨r, ?_, ?_, ?_⟩
  · intro n hn
    by_cases hnD : D ≤ n
    · have hm1 : 1 ≤ n / D := Nat.div_pos hnD hD_pos
      have hp := isRationalOfDegOn_of_polynomial K (hP_deg (n / D) hm1)
      have hsum := isRationalOfDegOn_finset_sum Finset.univ (d := n / D + n / D) (S := K)
        (g := fun i z ↦ r_pos i (n / D) z + r_neg i (n / D) z) fun i _ ↦
          (hr_deg i (n / D) hm1).1.add (hr_deg i (n / D) hm1).2
      have htot := hp.add hsum
      have hdeg_le : n / D + (Finset.univ : Finset (Fin k)).card * (n / D + n / D) ≤ n := by
        rw [Finset.card_univ, Fintype.card_fin]
        calc n / D + k * (n / D + n / D) = D * (n / D) := by dsimp [D]; ring
          _ ≤ n := Nat.mul_div_le n D
      have htot' := htot.mono_deg hdeg_le
      rw [isRationalOfDegOn_iff] at htot' ⊢
      obtain ⟨p, q, hp_d, hq_d, hq0, heq⟩ := htot'
      exact ⟨p, q, hp_d, hq_d, hq0, fun z hz ↦ by simpa [r, hnD] using heq z hz⟩
    · have heq : r n = fun z ↦ (0 : ℂ[X]).eval z := by ext z; simp [r, hnD]
      rw [heq]; exact isRationalOfDegOn_of_polynomial (P := 0) K (Nat.zero_le n)
  · choose C_v hC_v_pos hO_pos hO_neg using hr_O
    have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty
    have hK_pos_ex : ∀ i : Fin k, ∃ K₁ > (0 : ℝ), ∃ N₁ : ℕ, ∀ m ≥ N₁,
        Complex.supNormOn K (fun z ↦ I_pos i z - r_pos i m z) ≤
          K₁ * Real.exp (-C_v i * Real.sqrt m) := fun i ↦ by
      obtain ⟨K₁, hK₁, hev⟩ := (hO_pos i).exists_pos
      rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hev
      obtain ⟨N₁, hN₁⟩ := hev
      exact ⟨K₁, hK₁, N₁, fun m hm ↦ by
        have h := hN₁ m hm
        rwa [Real.norm_of_nonneg (Complex.supNormOn_nonneg _ _),
          Real.norm_of_nonneg (Real.exp_pos _).le] at h⟩
    have hK_neg_ex : ∀ i : Fin k, ∃ K₂ > (0 : ℝ), ∃ N₂ : ℕ, ∀ m ≥ N₂,
        Complex.supNormOn K (fun z ↦ I_neg i z - r_neg i m z) ≤
          K₂ * Real.exp (-C_v i * Real.sqrt m) := fun i ↦ by
      obtain ⟨K₂, hK₂, hev⟩ := (hO_neg i).exists_pos
      rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hev
      obtain ⟨N₂, hN₂⟩ := hev
      exact ⟨K₂, hK₂, N₂, fun m hm ↦ by
        have h := hN₂ m hm
        rwa [Real.norm_of_nonneg (Complex.supNormOn_nonneg _ _),
          Real.norm_of_nonneg (Real.exp_pos _).le] at h⟩
    choose K_p hK_p_pos N_p hN_p using hK_pos_ex
    choose K_n hK_n_pos N_n hN_n using hK_neg_ex
    set C_min : ℝ := Finset.univ.inf' huniv_ne C_v
    have hC_min_pos : 0 < C_min := (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ hC_v_pos i
    set C : ℝ := min (c_rem / (2 * (D : ℝ))) (C_min / (2 * (D : ℝ)))
    have hC_pos : 0 < C := lt_min (by positivity) (by positivity)
    set N_all : ℕ := max (max 1 N_rem) (max (Finset.univ.sup' huniv_ne N_p)
      (Finset.univ.sup' huniv_ne N_n))
    set M_tot : ℝ := 1 + ∑ i : Fin k, (K_p i + K_n i)
    have hM_tot_pos : 0 < M_tot := by
      dsimp [M_tot]
      have : 0 ≤ ∑ i : Fin k, (K_p i + K_n i) :=
        Finset.sum_nonneg fun i _ ↦ add_nonneg (hK_p_pos i).le (hK_n_pos i).le
      linarith
    refine ⟨C, hC_pos, Asymptotics.IsBigO.of_bound M_tot
      (Filter.eventually_atTop.mpr ⟨max (2 * D) (D * N_all), fun n hn ↦ ?_⟩)⟩
    have hn2D : 2 * D ≤ n := (le_max_left _ _).trans hn
    have hnD : D ≤ n := by omega
    have hm_ge_N : N_all ≤ n / D := (Nat.le_div_iff_mul_le hD_pos).mpr
      (by rw [mul_comm]; exact (le_max_right _ _).trans hn)
    have hm1 : 1 ≤ n / D := ((le_max_left 1 N_rem).trans (le_max_left _ _)).trans hm_ge_N
    have hsqrt_m : Real.sqrt n / (2 * (D : ℝ)) ≤ Real.sqrt ((n / D : ℕ) : ℝ) := by
      have hsq : (Real.sqrt n / (2 * (D : ℝ))) ^ 2 ≤ ((n / D : ℕ) : ℝ) := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have h1 := hdiv_ge hn2D
        have h2 : (2 * (D : ℝ)) ≤ (2 * (D : ℝ)) ^ 2 := by
          have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
          nlinarith
        exact (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) h2).trans h1
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hsqrt_le_m : Real.sqrt ((n / D : ℕ) : ℝ) ≤ ((n / D : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt ((n / D : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm1)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg ((n / D : ℕ) : ℝ))
      rwa [one_mul, Real.mul_self_sqrt (Nat.cast_nonneg (n / D))] at h2
    rw [Real.norm_of_nonneg (Complex.supNormOn_nonneg _ _),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Complex.supNormOn_le (fun z hzK ↦ ?_) (by positivity)
    have h0 : ‖f_rem z - (P (n / D)).eval z‖ ≤ Real.exp (-C * Real.sqrt n) := by
      have h1 := Complex.norm_le_supNormOn hpoly.isCompact
        (hf_rem_cont.sub (isRationalOfDegOn_of_polynomial K (hP_deg (n / D) hm1)).continuousOn) hzK
      have h2 := hrem_exp (n / D) (((le_max_right 1 N_rem).trans (le_max_left _ _)).trans hm_ge_N)
      refine (h1.trans h2).trans (Real.exp_le_exp.mpr ?_)
      have hC1 : C ≤ c_rem / (2 * (D : ℝ)) := min_le_left _ _
      have h3 : C * Real.sqrt n ≤ c_rem * Real.sqrt ((n / D : ℕ) : ℝ) := by
        calc C * Real.sqrt n ≤ (c_rem / (2 * (D : ℝ))) * Real.sqrt n :=
              mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg n)
          _ = c_rem * (Real.sqrt n / (2 * (D : ℝ))) := by ring
          _ ≤ c_rem * Real.sqrt ((n / D : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsqrt_m hc_rem_pos.le
      nlinarith [hc_rem_pos, hsqrt_le_m]
    have hsum_bd : ∑ i : Fin k, (‖I_pos i z - r_pos i (n / D) z‖ +
        ‖I_neg i z - r_neg i (n / D) z‖) ≤
        (∑ i : Fin k, (K_p i + K_n i)) * Real.exp (-C * Real.sqrt n) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hC_i : C_min ≤ C_v i := Finset.inf'_le C_v (Finset.mem_univ i)
      have hexp_i : Real.exp (-C_v i * Real.sqrt ((n / D : ℕ) : ℝ)) ≤
          Real.exp (-C * Real.sqrt n) := by
        refine Real.exp_le_exp.mpr ?_
        have hC2 : C ≤ C_min / (2 * (D : ℝ)) := min_le_right _ _
        have h3 : C * Real.sqrt n ≤ C_v i * Real.sqrt ((n / D : ℕ) : ℝ) := by
          calc C * Real.sqrt n ≤ (C_min / (2 * (D : ℝ))) * Real.sqrt n :=
                mul_le_mul_of_nonneg_right hC2 (Real.sqrt_nonneg n)
            _ = C_min * (Real.sqrt n / (2 * (D : ℝ))) := by ring
            _ ≤ C_v i * Real.sqrt ((n / D : ℕ) : ℝ) :=
                mul_le_mul hC_i hsqrt_m (by positivity) (hC_v_pos i).le
        linarith
      have hp_i : ‖I_pos i z - r_pos i (n / D) z‖ ≤ K_p i * Real.exp (-C * Real.sqrt n) := by
        have h1 := Complex.norm_le_supNormOn hpoly.isCompact
          ((hI_pos_cont i).sub (hr_deg i (n / D) hm1).1.continuousOn) hzK
        have h2 := hN_p i (n / D) (((Finset.le_sup' N_p (Finset.mem_univ i)).trans
          (le_max_left _ _)).trans ((le_max_right _ _).trans hm_ge_N))
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hexp_i (hK_p_pos i).le)
      have hn_i : ‖I_neg i z - r_neg i (n / D) z‖ ≤ K_n i * Real.exp (-C * Real.sqrt n) := by
        have h1 := Complex.norm_le_supNormOn hpoly.isCompact
          ((hI_neg_cont i).sub (hr_deg i (n / D) hm1).2.continuousOn) hzK
        have h2 := hN_n i (n / D) (((Finset.le_sup' N_n (Finset.mem_univ i)).trans
          (le_max_right _ _)).trans ((le_max_right _ _).trans hm_ge_N))
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hexp_i (hK_n_pos i).le)
      linarith
    exact (hpt_err hnD z).trans (by dsimp [M_tot]; linarith)
  · intro E hE_comp hE_int
    have hE_K : E ⊆ K := hE_int.trans interior_subset
    have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty
    have hE_each : ∀ i : Fin k, ∃ cᵢ > (0 : ℝ), ∃ Nᵢ : ℕ, ∀ m ≥ Nᵢ,
        Complex.supNormOn E (fun z ↦ I_pos i z - r_pos i m z) ≤ Real.exp (-cᵢ * m) ∧
        Complex.supNormOn E (fun z ↦ I_neg i z - r_neg i m z) ≤ Real.exp (-cᵢ * m) := fun i ↦ by
      obtain ⟨cᵢ, hcᵢ, hlp, hln⟩ := hr_int i E hE_comp hE_int
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ((ereal_limsup_eq_zero_iff_tendsto_zero
        (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Complex.supNormOn_nonneg _ _)
          (Real.exp_pos _).le)).mp hlp) 1 zero_lt_one
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ((ereal_limsup_eq_zero_iff_tendsto_zero
        (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Complex.supNormOn_nonneg _ _)
          (Real.exp_pos _).le)).mp hln) 1 zero_lt_one
      refine ⟨cᵢ, hcᵢ, max N₁ N₂, fun m hm ↦ ⟨?_, ?_⟩⟩
      · have hd := (hN₁ m ((le_max_left _ _).trans hm)).le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Complex.supNormOn_nonneg _ _)
          (Real.exp_pos _).le)] at hd
        exact ((le_div_iff₀ (Real.exp_pos (cᵢ * m))).mpr hd).trans_eq
          (by rw [one_div, ← Real.exp_neg, neg_mul])
      · have hd := (hN₂ m ((le_max_right _ _).trans hm)).le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Complex.supNormOn_nonneg _ _)
          (Real.exp_pos _).le)] at hd
        exact ((le_div_iff₀ (Real.exp_pos (cᵢ * m))).mpr hd).trans_eq
          (by rw [one_div, ← Real.exp_neg, neg_mul])
    choose c_v hc_v_pos N_v hN_v using hE_each
    set c_min : ℝ := Finset.univ.inf' huniv_ne c_v
    have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ hc_v_pos i
    set c₀ : ℝ := min (c_rem / (2 * (D : ℝ))) (c_min / (2 * (D : ℝ)))
    have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
    set N_all : ℕ := max (max 1 N_rem) (Finset.univ.sup' huniv_ne N_v)
    refine ⟨c₀ / 2, half_pos hc₀_pos, ereal_limsup_mul_exp_eq_zero_of_eventually_le
      (C := (D : ℝ)) (Filter.Eventually.of_forall fun _ ↦ Complex.supNormOn_nonneg _ _)
      (half_lt_self hc₀_pos)
      (Filter.eventually_atTop.mpr ⟨max (2 * D) (D * N_all), fun n hn ↦ ?_⟩)⟩
    have hn2D : 2 * D ≤ n := (le_max_left _ _).trans hn
    have hnD : D ≤ n := by omega
    have hm_ge_N : N_all ≤ n / D := (Nat.le_div_iff_mul_le hD_pos).mpr
      (by rw [mul_comm]; exact (le_max_right _ _).trans hn)
    have hm1 : 1 ≤ n / D := ((le_max_left 1 N_rem).trans (le_max_left _ _)).trans hm_ge_N
    have hm_lin : (n : ℝ) / (2 * (D : ℝ)) ≤ ((n / D : ℕ) : ℝ) := hdiv_ge hn2D
    refine Complex.supNormOn_le (fun z hzE ↦ ?_)
      (mul_nonneg (Nat.cast_nonneg D) (Real.exp_pos _).le)
    have hzK : z ∈ K := hE_K hzE
    have h0 : ‖f_rem z - (P (n / D)).eval z‖ ≤ Real.exp (-c₀ * n) := by
      have h1 := Complex.norm_le_supNormOn hpoly.isCompact
        (hf_rem_cont.sub (isRationalOfDegOn_of_polynomial K (hP_deg (n / D) hm1)).continuousOn) hzK
      have h2 := hrem_exp (n / D) (((le_max_right 1 N_rem).trans (le_max_left _ _)).trans hm_ge_N)
      refine (h1.trans h2).trans (Real.exp_le_exp.mpr ?_)
      have hc1 : c₀ ≤ c_rem / (2 * (D : ℝ)) := min_le_left _ _
      have h3 : c₀ * n ≤ c_rem * ((n / D : ℕ) : ℝ) := by
        calc c₀ * n ≤ (c_rem / (2 * (D : ℝ))) * n :=
              mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg n)
          _ = c_rem * ((n : ℝ) / (2 * (D : ℝ))) := by ring
          _ ≤ c_rem * ((n / D : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hm_lin hc_rem_pos.le
      linarith
    have hsum_bd : ∑ i : Fin k, (‖I_pos i z - r_pos i (n / D) z‖ +
        ‖I_neg i z - r_neg i (n / D) z‖) ≤ (2 * (k : ℝ)) * Real.exp (-c₀ * n) := by
      calc ∑ i : Fin k, (‖I_pos i z - r_pos i (n / D) z‖ + ‖I_neg i z - r_neg i (n / D) z‖)
          ≤ ∑ _i : Fin k, (2 * Real.exp (-c₀ * n)) := Finset.sum_le_sum fun i _ ↦ ?_
        _ = (2 * (k : ℝ)) * Real.exp (-c₀ * n) := by simp; ring
      have hc_i : c_min ≤ c_v i := Finset.inf'_le c_v (Finset.mem_univ i)
      have hexp_i : Real.exp (-c_v i * ((n / D : ℕ) : ℝ)) ≤ Real.exp (-c₀ * n) := by
        refine Real.exp_le_exp.mpr ?_
        have hc2 : c₀ ≤ c_min / (2 * (D : ℝ)) := min_le_right _ _
        have h3 : c₀ * n ≤ c_v i * ((n / D : ℕ) : ℝ) := by
          calc c₀ * n ≤ (c_min / (2 * (D : ℝ))) * n :=
                mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg n)
            _ = c_min * ((n : ℝ) / (2 * (D : ℝ))) := by ring
            _ ≤ c_v i * ((n / D : ℕ) : ℝ) :=
                mul_le_mul hc_i hm_lin (by positivity) (hc_v_pos i).le
        linarith
      have hpair := hN_v i (n / D) ((Finset.le_sup' N_v (Finset.mem_univ i)).trans
        ((le_max_right _ _).trans hm_ge_N))
      have hp_i : ‖I_pos i z - r_pos i (n / D) z‖ ≤ Real.exp (-c₀ * n) :=
        ((Complex.norm_le_supNormOn hE_comp
          (((hI_pos_cont i).mono hE_K).sub ((hr_deg i (n / D) hm1).1.mono_set hE_K).continuousOn)
          hzE).trans hpair.1).trans hexp_i
      have hn_i : ‖I_neg i z - r_neg i (n / D) z‖ ≤ Real.exp (-c₀ * n) :=
        ((Complex.norm_le_supNormOn hE_comp
          (((hI_neg_cont i).mono hE_K).sub ((hr_deg i (n / D) hm1).2.mono_set hE_K).continuousOn)
          hzE).trans hpair.2).trans hexp_i
      linarith
    have hD_cast : (D : ℝ) = 1 + 2 * (k : ℝ) := by dsimp [D]; push_cast; ring
    exact (hpt_err hnD z).trans (by rw [hD_cast]; linarith)

/-! ### 3. Concrete Non-Vacuity Witness on a Convex Right Triangle -/

/-- Non-vacuity witness instantiating `exists_rational_approx_convexPolygon` on the convex right
triangle `unitTrianglePolygon` ($0, 1, i$) with a square-root branch singularity at vertex $0$ along
`exteriorBisectorRay unitTrianglePolygon 0` ($\delta = 1 / 2$). -/
theorem exists_rational_approx_convexPolygon_witness :
    let b₀ : ℂ := inwardBisectorUnit unitTrianglePolygon 0
    let f : ℂ → ℂ := fun z ↦ if z = 0 then 0 else (star b₀ * z) ^ ((1 / 2 : ℝ) : ℂ)
    ∃ r : ℕ → (ℂ → ℂ),
      (∀ n ≥ 1, IsRationalOfDegOn n unitTriangleSet (r n)) ∧
      (∃ C > (0 : ℝ),
        (fun n : ℕ ↦ Complex.supNormOn unitTriangleSet (fun z ↦ f z - r n z)) =O[atTop]
          (fun n : ℕ ↦ Real.exp (-C * Real.sqrt n))) ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ interior unitTriangleSet →
        ∃ c > (0 : ℝ),
          limsup (fun n : ℕ ↦ ((Complex.supNormOn E (fun z ↦ f z - r n z) *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  intro b₀ f
  have hpoly : IsConvexPolygon unitTrianglePolygon unitTriangleSet :=
    isConvexPolygon_unitTrianglePolygon
  obtain ⟨hsimple, hnd, hK_eq, hfr_eq⟩ := isConvexPolygon_iff.mp hpoly
  have hb₀_norm : ‖b₀‖ = 1 := norm_inwardBisectorUnit_eq_one hnd 0
  have hsb₀_norm : ‖star b₀‖ = 1 := by simp [hb₀_norm]
  have hb₀_mul_star : b₀ * star b₀ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hb₀_norm]; norm_num
  have hstar_mul_b₀ : star b₀ * b₀ = 1 := by rw [mul_comm]; exact hb₀_mul_star
  have hray_iff : ∀ z : ℂ, z ∉ exteriorBisectorRay unitTrianglePolygon 0 ↔
      star b₀ * z ∈ Complex.slitPlane := by
    intro z; rw [Complex.mem_slitPlane_iff]
    constructor
    · intro hnot; by_contra! hcon
      apply hnot; rw [mem_exteriorBisectorRay_iff]
      refine ⟨-(star b₀ * z).re, neg_nonneg.mpr hcon.1, ?_⟩
      have hw : star b₀ * z = (((star b₀ * z).re : ℝ) : ℂ) :=
        Complex.ext rfl (by simpa only [Complex.ofReal_im] using hcon.2)
      have hz_eq : z = b₀ * (star b₀ * z) := by rw [← mul_assoc, hb₀_mul_star, one_mul]
      calc z = b₀ * (((star b₀ * z).re : ℝ) : ℂ) := by rw [← hw]; exact hz_eq
        _ = unitTrianglePolygon 0 - ((-(star b₀ * z).re : ℝ) : ℂ) * b₀ := by
            simp only [unitTrianglePolygon_zero, Complex.ofReal_neg]; ring
    · intro h_slit hmem
      obtain ⟨t, ht_nn, hz_eq⟩ := mem_exteriorBisectorRay_iff.mp hmem
      have hmul : star b₀ * z = -(t : ℂ) := by
        rw [hz_eq, unitTrianglePolygon_zero, zero_sub, mul_neg, mul_left_comm, hstar_mul_b₀,
          mul_one]
      rw [hmul] at h_slit; simp at h_slit; linarith
  let U₀ : Set ℂ := (exteriorBisectorRay unitTrianglePolygon 0)ᶜ
  have hU₀_eq : U₀ = (fun z : ℂ ↦ star b₀ * z) ⁻¹' Complex.slitPlane := Set.ext hray_iff
  have hU₀_open : IsOpen U₀ := by
    rw [hU₀_eq]; exact Complex.isOpen_slitPlane.preimage (continuous_const.mul continuous_id)
  have hf_diff_U₀ : DifferentiableOn ℂ f U₀ := by
    refine DifferentiableOn.congr (f := fun z : ℂ ↦ (star b₀ * z) ^ ((1 / 2 : ℝ) : ℂ))
      (fun z hz ↦ ?_) fun z hz ↦ ?_
    · have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ star b₀ * w) z :=
        (differentiableAt_const _).mul differentiableAt_id
      exact (hlin.cpow_const ((hray_iff z).mp hz)).differentiableWithinAt
    · have hz_ne : z ≠ 0 := fun h0 ↦ hz (by
        rw [h0, ← unitTrianglePolygon_zero]
        exact vertex_mem_exteriorBisectorRay unitTrianglePolygon 0)
      simp only [f, hz_ne, ↓reduceIte]
  have hf_norm : ∀ z : ℂ, ‖f z‖ = ‖z‖ ^ (1 / 2 : ℝ) := fun z ↦ by
    dsimp [f]; by_cases hz0 : z = 0
    · subst hz0; simp
    · simp only [hz0, ↓reduceIte]
      rw [Complex.norm_cpow_real, norm_mul, Complex.norm_conj, hb₀_norm, one_mul]
  have hK_diff0_sub : unitTriangleSet \ {0} ⊆ U₀ := fun z ⟨hzK, hz0⟩ ↦
    notMem_exteriorBisectorRay_of_ne_vertex hpoly 0 hzK
      (by rwa [unitTrianglePolygon_zero])
  refine exists_rational_approx_convexPolygon hpoly ?_ ?_ (by norm_num : (0 : ℝ) < 1 / 2) ?_
  · exact hf_diff_U₀.mono fun z hz ↦ hK_diff0_sub ⟨interior_subset hz, fun h0 ↦
      (hfr_eq ▸ Polygon.apply_mem_boundary (R := ℝ) (poly := unitTrianglePolygon) (i := 0)).2
        (by rwa [unitTrianglePolygon_zero, ← h0])⟩
  · intro i
    refine ⟨U₀, hU₀_open, fun z hz ↦ hK_diff0_sub ⟨?_, ?_⟩, f, hf_diff_U₀, fun _ _ ↦ rfl⟩
    · have hfr : z ∈ frontier unitTriangleSet :=
        hfr_eq ▸ openPolygonSide_subset_boundary unitTrianglePolygon i hz
      exact hpoly.isCompact.isClosed.closure_eq ▸ hfr.1
    · simpa only [Set.mem_singleton_iff, unitTrianglePolygon_zero] using
        openPolygonSide_disjoint_vertices hsimple i 0 hz
  · intro i
    fin_cases i
    · refine ⟨1, zero_lt_one, f, hf_diff_U₀.mono fun _ h ↦ h.2, fun _ _ ↦ rfl, ?_⟩
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun z ↦ ?_)
      have hf0 : f 0 = 0 := by simp [f]
      change ‖f z - f (unitTrianglePolygon 0)‖ ≤
        1 * ‖‖z - unitTrianglePolygon 0‖ ^ (1 / 2 : ℝ)‖
      rw [unitTrianglePolygon_zero, hf0, sub_zero, sub_zero, hf_norm z,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul]
    · have hv1_U₀ : unitTrianglePolygon 1 ∈ U₀ :=
        hK_diff0_sub ⟨hK_eq ▸ subset_convexHull ℝ _ ⟨(1 : Fin 3), rfl⟩, by simp⟩
      obtain ⟨R₁, hR₁, hball₁⟩ := Metric.isOpen_iff.mp hU₀_open _ hv1_U₀
      refine ⟨R₁, hR₁, f, hf_diff_U₀.mono (sdiff_subset.trans hball₁), fun _ _ ↦ rfl, ?_⟩
      have hda : DifferentiableAt ℂ f (unitTrianglePolygon 1) :=
        hf_diff_U₀.differentiableAt (hU₀_open.mem_nhds hv1_U₀)
      have hO2 : (fun z : ℂ ↦ z - unitTrianglePolygon 1) =O[𝓝[ball (unitTrianglePolygon 1) R₁ \
          exteriorBisectorRay unitTrianglePolygon 1] (unitTrianglePolygon 1)]
          (fun z : ℂ ↦ ‖z - unitTrianglePolygon 1‖ ^ (1 / 2 : ℝ)) := by
        refine Asymptotics.IsBigO.of_bound 1 (nhdsWithin_le_nhds
          (Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun z hz ↦ ?_⟩))
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
        rw [dist_eq_norm] at hz
        rcases eq_or_lt_of_le (norm_nonneg (z - unitTrianglePolygon 1)) with h0 | hpos
        · rw [← h0]; simp
        · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hz.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      exact (hda.isBigO_sub.mono nhdsWithin_le_nhds).trans hO2
    · have hv2_U₀ : unitTrianglePolygon 2 ∈ U₀ :=
        hK_diff0_sub ⟨hK_eq ▸ subset_convexHull ℝ _ ⟨(2 : Fin 3), rfl⟩, by simp⟩
      obtain ⟨R₂, hR₂, hball₂⟩ := Metric.isOpen_iff.mp hU₀_open _ hv2_U₀
      refine ⟨R₂, hR₂, f, hf_diff_U₀.mono (sdiff_subset.trans hball₂), fun _ _ ↦ rfl, ?_⟩
      have hda : DifferentiableAt ℂ f (unitTrianglePolygon 2) :=
        hf_diff_U₀.differentiableAt (hU₀_open.mem_nhds hv2_U₀)
      have hO2 : (fun z : ℂ ↦ z - unitTrianglePolygon 2) =O[𝓝[ball (unitTrianglePolygon 2) R₂ \
          exteriorBisectorRay unitTrianglePolygon 2] (unitTrianglePolygon 2)]
          (fun z : ℂ ↦ ‖z - unitTrianglePolygon 2‖ ^ (1 / 2 : ℝ)) := by
        refine Asymptotics.IsBigO.of_bound 1 (nhdsWithin_le_nhds
          (Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun z hz ↦ ?_⟩))
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
        rw [dist_eq_norm] at hz
        rcases eq_or_lt_of_le (norm_nonneg (z - unitTrianglePolygon 2)) with h0 | hpos
        · rw [← h0]; simp
        · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hz.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
      exact (hda.isBigO_sub.mono nhdsWithin_le_nhds).trans hO2

end Papers.arxiv_2210_09567
