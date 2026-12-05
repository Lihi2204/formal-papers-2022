module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Janin Jäger, Yuan Xu,
   "$$\ell ^1$$-summability and Fourier series of B-splines with respect to their knots",
   arXiv:2208.02167 (arXiv:2208.02167v1), https://arxiv.org/abs/2208.02167, DOI:
   https://doi.org/10.1007/s00209-024-03440-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02167.BSplineIntegrability

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Majorant and Continuity of Weighted Torus B-Spline Integrals

This module constructs a $u$-independent $L^1(\mathbb{T}^d)$ majorant for `torusBSpline d u` when
$d \ge 3$, establishing global continuity on $\mathbb{R}$ of weighted integrals
$u \mapsto \int_{\mathbb{T}^d} M_{d-1}(u \mid \cos\theta) \varphi(\theta)\,d\mu(\theta)$ for
continuous $\varphi$, and proves continuity on $(-1, 1)$ in the critical dimension $d = 2$.

## Main declarations

* `exists_uniform_majorant_torusBSpline`,
  `continuous_integral_torusBSpline_mul`: uniform $L^1(\mathbb{T}^d)$ majorant and
  continuity of weighted integrals on $\mathbb{R}$ for $d \ge 3$.
* `continuousOn_integral_torusBSpline_two_mul`: continuity of weighted $d = 2$
  B-spline integrals on $(-1, 1)$.

## Source correspondence

* `main.tex` (Section 3, lines 600–784):
  - Continuity of $m_{n,d}$ on $\mathbb{R}$ ($d \ge 3$) and on $(-1, 1)$ ($d = 2$):
    `continuous_integral_torusBSpline_mul`,
    `continuousOn_integral_torusBSpline_two_mul`.

-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise Real

namespace Papers.arxiv_2208_02167

private local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma sin_ge_two_div_pi_min {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    2 / Real.pi * min x (Real.pi - x) ≤ Real.sin x := by
  by_cases hhalf : x ≤ Real.pi / 2
  · rw [min_eq_left (by linarith)]
    exact Real.mul_le_sin hx0 hhalf
  · rw [min_eq_right (by linarith), ← Real.sin_pi_sub x]
    exact Real.mul_le_sin (by linarith) (by linarith)

private lemma cos_sub_cos_ge {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (hlt : t₁ ≤ t₂) (ht₂pi : t₂ ≤ Real.pi) :
    (4 / Real.pi ^ 2) * (t₂ - t₁) * min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2) ≤
      Real.cos t₁ - Real.cos t₂ := by
  have htrig : Real.cos t₁ - Real.cos t₂ =
      2 * Real.sin ((t₂ - t₁) / 2) * Real.sin ((t₂ + t₁) / 2) := by
    have h := Real.cos_sub_cos t₁ t₂
    rw [show (t₁ - t₂) / 2 = -((t₂ - t₁) / 2) by ring, show (t₁ + t₂) / 2 = (t₂ + t₁) / 2 by ring,
      Real.sin_neg] at h
    linarith
  have hs1 : 2 / Real.pi * ((t₂ - t₁) / 2) ≤ Real.sin ((t₂ - t₁) / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hs2 : 2 / Real.pi * min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2) ≤
      Real.sin ((t₂ + t₁) / 2) :=
    sin_ge_two_div_pi_min (by linarith) (by linarith)
  have hmin_nn : 0 ≤ min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2) :=
    le_min (by linarith) (by linarith)
  rw [htrig]
  calc (4 / Real.pi ^ 2) * (t₂ - t₁) * min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2)
      = 2 * (2 / Real.pi * ((t₂ - t₁) / 2)) *
          (2 / Real.pi * min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2)) := by ring
    _ ≤ 2 * Real.sin ((t₂ - t₁) / 2) * Real.sin ((t₂ + t₁) / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 zero_le_two) hs2 (by positivity)
          (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))

/-! ### 3. Uniform $L^1(\mathbb{T}^d)$ majorant and continuity for $d \ge 3$ -/

private noncomputable def bsplineMajorant3 (θ : Torus 3) : ℝ :=
  let x : Fin 3 → ℝ := fun i ↦ cosCircle (θ i)
  let y : Fin 3 → ℝ := x ∘ Tuple.sort x
  if y 0 < y 2 then (y 2 - y 0)⁻¹ else 0

private lemma bsplineMajorant3_nonneg (θ : Torus 3) : 0 ≤ bsplineMajorant3 θ := by
  dsimp only [bsplineMajorant3]
  split_ifs with h
  · exact inv_nonneg.mpr (sub_nonneg.mpr h.le)
  · exact le_rfl

private lemma torusBSpline_three_le_majorant (u : ℝ) (θ : Torus 3) :
    torusBSpline 3 u θ ≤ bsplineMajorant3 θ := by
  let x : Fin 3 → ℝ := fun i ↦ cosCircle (θ i)
  let σ := Tuple.sort x
  let y : Fin 3 → ℝ := x ∘ σ
  have hy_mono : Monotone y := Tuple.monotone_sort x
  rw [torusBSpline_succ, ← peanoBSpline_comp_equiv 2 u x σ]
  dsimp only [bsplineMajorant3]
  split_ifs with hlt
  · exact peanoBSpline_le_inv_sub_of_monotone (by omega) hy_mono hlt u
  · have heq : y 0 = y 2 := le_antisymm (hy_mono (by decide : (0 : Fin 3) ≤ 2)) (not_lt.mp hlt)
    have h0 : peanoBSpline 2 u y = 0 := by
      by_cases h1 : u < y 0
      · exact peanoBSpline_eq_zero_of_lt_of_monotone (by omega) hy_mono h1
      · have hle : y (Fin.last 2) ≤ u := by
          change y 2 ≤ u
          linarith
        exact peanoBSpline_eq_zero_of_le_right_of_monotone (by omega) hy_mono hle
    rw [h0]

private lemma measurable_bsplineMajorant3 : Measurable bsplineMajorant3 := by
  have hmax : Measurable fun θ : Torus 3 ↦
      max (cosCircle (θ 0)) (max (cosCircle (θ 1)) (cosCircle (θ 2))) :=
    (continuous_cosCircle.comp (continuous_apply 0)).measurable.max
      ((continuous_cosCircle.comp (continuous_apply 1)).measurable.max
        (continuous_cosCircle.comp (continuous_apply 2)).measurable)
  have hmin : Measurable fun θ : Torus 3 ↦
      min (cosCircle (θ 0)) (min (cosCircle (θ 1)) (cosCircle (θ 2))) :=
    (continuous_cosCircle.comp (continuous_apply 0)).measurable.min
      ((continuous_cosCircle.comp (continuous_apply 1)).measurable.min
        (continuous_cosCircle.comp (continuous_apply 2)).measurable)
  have heq : bsplineMajorant3 = fun θ : Torus 3 ↦
      let M := max (cosCircle (θ 0)) (max (cosCircle (θ 1)) (cosCircle (θ 2)))
      let m := min (cosCircle (θ 0)) (min (cosCircle (θ 1)) (cosCircle (θ 2)))
      if m < M then (M - m)⁻¹ else 0 := by
    funext θ
    dsimp only [bsplineMajorant3]
    set x : Fin 3 → ℝ := fun i ↦ cosCircle (θ i)
    set σ := Tuple.sort x
    set y : Fin 3 → ℝ := x ∘ σ
    have hy_mono : Monotone y := Tuple.monotone_sort x
    have hy0 : y 0 = min (x 0) (min (x 1) (x 2)) := by
      refine le_antisymm (le_min ?_ (le_min ?_ ?_)) ?_
      · simpa [y] using hy_mono (Fin.zero_le (σ.symm 0))
      · simpa [y] using hy_mono (Fin.zero_le (σ.symm 1))
      · simpa [y] using hy_mono (Fin.zero_le (σ.symm 2))
      · change min (x 0) (min (x 1) (x 2)) ≤ x (σ 0)
        generalize σ 0 = k
        fin_cases k
        · exact min_le_left (x 0) (min (x 1) (x 2))
        · exact (min_le_right (x 0) (min (x 1) (x 2))).trans (min_le_left (x 1) (x 2))
        · exact (min_le_right (x 0) (min (x 1) (x 2))).trans (min_le_right (x 1) (x 2))
    have hy2 : y 2 = max (x 0) (max (x 1) (x 2)) := by
      refine le_antisymm ?_ (max_le ?_ (max_le ?_ ?_))
      · change x (σ 2) ≤ max (x 0) (max (x 1) (x 2))
        generalize σ 2 = k
        fin_cases k
        · exact le_max_left (x 0) (max (x 1) (x 2))
        · exact (le_max_left (x 1) (x 2)).trans (le_max_right (x 0) (max (x 1) (x 2)))
        · exact (le_max_right (x 1) (x 2)).trans (le_max_right (x 0) (max (x 1) (x 2)))
      · simpa [y] using hy_mono (show σ.symm 0 ≤ (2 : Fin 3) by omega)
      · simpa [y] using hy_mono (show σ.symm 1 ≤ (2 : Fin 3) by omega)
      · simpa [y] using hy_mono (show σ.symm 2 ≤ (2 : Fin 3) by omega)
    rw [hy0, hy2]
  rw [heq]
  exact Measurable.ite (measurableSet_lt hmin hmax) (hmax.sub hmin).inv measurable_const

private lemma integrableOn_rpow_neg_half_zero_pi :
    IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 / 2 : ℝ)) + (Real.pi - |t|) ^ (-(1 / 2 : ℝ)))
      (Set.Ioc (-Real.pi) Real.pi) volume := by
  have h1 : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 / 2 : ℝ)))
      (Set.Ioc (-Real.pi) Real.pi) volume := by
    have hpos : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 Real.pi) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
        (a := 0) (b := Real.pi)).1
    have hsplit : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi :=
      (Set.Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ (hpos.congr_fun (fun t ht ↦ by rw [abs_of_nonneg ht.1.le])
      measurableSet_Ioc)
    have hneg := IntegrableOn.comp_neg hpos
    have hset : -Set.Ioc 0 Real.pi = Set.Ico (-Real.pi) 0 := by
      ext t; simp only [Set.mem_neg, Set.mem_Ioc, Set.mem_Ico]
      constructor <;> intro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hset] at hneg
    exact (hneg.congr_set_ae Ico_ae_eq_Ioc.symm).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht.2]) measurableSet_Ioc
  have h2 : IntegrableOn (fun t : ℝ ↦ (Real.pi - |t|) ^ (-(1 / 2 : ℝ)))
      (Set.Ioc (-Real.pi) Real.pi) volume := by
    have hpos : IntegrableOn (fun t : ℝ ↦ (Real.pi - t) ^ (-(1 / 2 : ℝ)))
        (Set.Ioc 0 Real.pi) volume := by
      have hi := (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
        (a := 0) (b := Real.pi)).comp_sub_left Real.pi
      rw [sub_zero, sub_self] at hi
      exact hi.symm.1
    have hsplit : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi :=
      (Set.Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ (hpos.congr_fun (fun t ht ↦ by rw [abs_of_nonneg ht.1.le])
      measurableSet_Ioc)
    have hneg := IntegrableOn.comp_neg hpos
    have hset : -Set.Ioc 0 Real.pi = Set.Ico (-Real.pi) 0 := by
      ext t; simp only [Set.mem_neg, Set.mem_Ioc, Set.mem_Ico]
      constructor <;> intro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hset] at hneg
    exact (hneg.congr_set_ae Ico_ae_eq_Ioc.symm).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht.2]) measurableSet_Ioc
  exact h1.add h2

private lemma integrable_bsplineMajorant3 : Integrable bsplineMajorant3 (torusMeasure 3) := by
  refine integrable_torusMeasure_of_box measurable_bsplineMajorant3 ?_
  let B : Set ℝ := Set.Ioc (-Real.pi) Real.pi
  let H : ℝ → ℝ → ℝ → ℝ := fun x₀ x₁ x₂ ↦
    if 0 < |x₀| ∧ |x₀| ≤ |x₁| ∧ |x₁| ≤ |x₂| ∧ |x₂| < Real.pi ∧ |x₀| < |x₂| then
      (Real.cos |x₀| - Real.cos |x₂|)⁻¹
    else 0
  have hH_nn (x₀ x₁ x₂ : ℝ) : 0 ≤ H x₀ x₁ x₂ := by
    dsimp only [H]; split_ifs with h
    · exact inv_nonneg.mpr (sub_nonneg.mpr
        (Real.strictAntiOn_cos ⟨h.1.le, (h.2.2.2.2.trans h.2.2.2.1).le⟩
          ⟨(h.1.trans h.2.2.2.2).le, h.2.2.2.1.le⟩ h.2.2.2.2).le)
    · exact le_rfl
  have hH_meas : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ H p.1.1 p.2 p.1.2) := by
    dsimp only [H]
    refine Measurable.ite ?_ ?_ measurable_const
    · have m0 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ |p.1.1| := by fun_prop
      have m1 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ |p.2| := by fun_prop
      have m2 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ |p.1.2| := by fun_prop
      exact (measurableSet_lt measurable_const m0).inter
        ((measurableSet_le m0 m1).inter
          ((measurableSet_le m1 m2).inter
            ((measurableSet_lt m2 measurable_const).inter (measurableSet_lt m0 m2))))
    · fun_prop
  have hH_int_prod : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ H p.1.1 p.2 p.1.2)
      (((volume.restrict B).prod (volume.restrict B)).prod (volume.restrict B)) := by
    refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun p ↦ hH_nn _ _ _),
      MeasureTheory.lintegral_prod _ hH_meas.ennreal_ofReal.aemeasurable]
    let φ : ℝ → ℝ := fun t ↦ if |t| ≤ Real.pi then
      |t| ^ (-(1 / 2 : ℝ)) + (Real.pi - |t|) ^ (-(1 / 2 : ℝ)) else 0
    have hφ_int : Integrable φ (volume.restrict B) := by
      refine integrableOn_rpow_neg_half_zero_pi.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
      have habs : |t| ≤ Real.pi := abs_le.mpr ⟨ht.1.le, ht.2⟩
      simp [φ, habs]
    have hφ_nn (t : ℝ) : 0 ≤ φ t := by
      dsimp only [φ]; split_ifs with h
      · exact add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (sub_nonneg.mpr h) _)
      · exact le_rfl
    have hinner (q : ℝ × ℝ) :
        ∫⁻ x₁, ENNReal.ofReal (H q.1 x₁ q.2) ∂(volume.restrict B) ≤
          ENNReal.ofReal (Real.pi ^ 2 / 2 * (φ q.1 * φ q.2)) := by
      by_cases hq : 0 < |q.1| ∧ |q.1| < |q.2| ∧ |q.2| < Real.pi
      · obtain ⟨h0, h12, hpi⟩ := hq
        have hcos_lb := cos_sub_cos_ge h0.le h12.le hpi.le
        have ham1 : Real.sqrt (|q.1| * |q.2|) ≤ (|q.2| + |q.1|) / 2 := by
          have hsq : 0 ≤ (Real.sqrt |q.2| - Real.sqrt |q.1|) ^ 2 := sq_nonneg _
          have hmul := Real.sqrt_mul (abs_nonneg q.2) |q.1|
          rw [sub_sq, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)] at hsq
          rw [mul_comm |q.1| |q.2|, hmul]
          linarith
        have ham2 : Real.sqrt ((Real.pi - |q.1|) * (Real.pi - |q.2|)) ≤
            Real.pi - (|q.2| + |q.1|) / 2 := by
          have hsq : 0 ≤ (Real.sqrt (Real.pi - |q.1|) - Real.sqrt (Real.pi - |q.2|)) ^ 2 :=
            sq_nonneg _
          have hp1 : 0 ≤ Real.pi - |q.1| := by linarith
          have hp2 : 0 ≤ Real.pi - |q.2| := by linarith
          have hmul := Real.sqrt_mul hp1 (Real.pi - |q.2|)
          rw [sub_sq, Real.sq_sqrt hp1, Real.sq_sqrt hp2] at hsq
          rw [hmul]; linarith
        have hmin_inv : (min ((|q.2| + |q.1|) / 2) (Real.pi - (|q.2| + |q.1|) / 2))⁻¹ ≤
            φ q.1 * φ q.2 := by
          have hinv_le (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (min a b)⁻¹ ≤ a⁻¹ + b⁻¹ := by
            rcases le_total a b with hab | hba
            · rw [min_eq_left hab]; linarith [inv_pos.mpr hb]
            · rw [min_eq_right hba]; linarith [inv_pos.mpr ha]
          have h1 : (min ((|q.2| + |q.1|) / 2) (Real.pi - (|q.2| + |q.1|) / 2))⁻¹ ≤
              ((|q.2| + |q.1|) / 2)⁻¹ + (Real.pi - (|q.2| + |q.1|) / 2)⁻¹ :=
            hinv_le _ _ (by linarith) (by linarith)
          have h2 : ((|q.2| + |q.1|) / 2)⁻¹ ≤ (Real.sqrt (|q.1| * |q.2|))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr (mul_pos h0 (h0.trans h12))) ham1
          have h3 : (Real.pi - (|q.2| + |q.1|) / 2)⁻¹ ≤
              (Real.sqrt ((Real.pi - |q.1|) * (Real.pi - |q.2|)))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))) ham2
          have h4 : (Real.sqrt (|q.1| * |q.2|))⁻¹ =
              |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_mul (abs_nonneg _), mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              Real.rpow_neg (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
          have h5 : (Real.sqrt ((Real.pi - |q.1|) * (Real.pi - |q.2|)))⁻¹ =
              (Real.pi - |q.1|) ^ (-(1 / 2 : ℝ)) * (Real.pi - |q.2|) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_mul (by linarith), mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
          have h6 : |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ)) +
              (Real.pi - |q.1|) ^ (-(1 / 2 : ℝ)) * (Real.pi - |q.2|) ^ (-(1 / 2 : ℝ)) ≤
              φ q.1 * φ q.2 := by
            have hq1 : |q.1| ≤ Real.pi := by linarith
            have hq2 : |q.2| ≤ Real.pi := hpi.le
            simp only [φ, hq1, hq2, ↓reduceIte]
            have ha1 : 0 ≤ |q.1| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
            have ha2 : 0 ≤ |q.2| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
            have hb1 : 0 ≤ (Real.pi - |q.1|) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
            have hb2 : 0 ≤ (Real.pi - |q.2|) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
            nlinarith
          linarith
        have hcos_inv : (Real.cos |q.1| - Real.cos |q.2|)⁻¹ ≤
            (Real.pi ^ 2 / 4) * (|q.2| - |q.1|)⁻¹ * (φ q.1 * φ q.2) := by
          have hmin_pos : 0 < min ((|q.2| + |q.1|) / 2) (Real.pi - (|q.2| + |q.1|) / 2) :=
            lt_min (by linarith) (by linarith)
          have hstep : (Real.cos |q.1| - Real.cos |q.2|)⁻¹ ≤
              ((4 / Real.pi ^ 2) * (|q.2| - |q.1|) *
                min ((|q.2| + |q.1|) / 2) (Real.pi - (|q.2| + |q.1|) / 2))⁻¹ :=
            inv_anti₀ (by positivity) hcos_lb
          rw [mul_inv, mul_inv, inv_div] at hstep
          have hmul : (Real.pi ^ 2 / 4) * (|q.2| - |q.1|)⁻¹ *
              (min ((|q.2| + |q.1|) / 2) (Real.pi - (|q.2| + |q.1|) / 2))⁻¹ ≤
              (Real.pi ^ 2 / 4) * (|q.2| - |q.1|)⁻¹ * (φ q.1 * φ q.2) :=
            mul_le_mul_of_nonneg_left hmin_inv (mul_nonneg (by positivity)
              (inv_nonneg.mpr (sub_nonneg.mpr h12.le)))
          linarith
        let S : Set ℝ := Set.Icc (-|q.2|) (-|q.1|) ∪ Set.Icc |q.1| |q.2|
        have hS_meas : MeasurableSet S := measurableSet_Icc.union measurableSet_Icc
        have hS_vol : volume S ≤ ENNReal.ofReal (2 * (|q.2| - |q.1|)) := by
          calc volume S ≤ volume (Set.Icc (-|q.2|) (-|q.1|)) + volume (Set.Icc |q.1| |q.2|) :=
                measure_union_le _ _
            _ = ENNReal.ofReal (-|q.1| - -|q.2|) + ENNReal.ofReal (|q.2| - |q.1|) := by
                rw [Real.volume_Icc, Real.volume_Icc]
            _ = ENNReal.ofReal (2 * (|q.2| - |q.1|)) := by
                rw [show -|q.1| - -|q.2| = |q.2| - |q.1| by ring,
                  ← ENNReal.ofReal_add (sub_nonneg.mpr h12.le) (sub_nonneg.mpr h12.le),
                  show (|q.2| - |q.1|) + (|q.2| - |q.1|) = 2 * (|q.2| - |q.1|) by ring]
        calc ∫⁻ x₁, ENNReal.ofReal (H q.1 x₁ q.2) ∂(volume.restrict B)
            ≤ ∫⁻ x₁, S.indicator (fun _ ↦ ENNReal.ofReal
                ((Real.pi ^ 2 / 4) * (|q.2| - |q.1|)⁻¹ * (φ q.1 * φ q.2))) x₁ ∂volume := by
              refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
              refine lintegral_mono fun x₁ ↦ ?_
              by_cases hx₁ : |q.1| ≤ |x₁| ∧ |x₁| ≤ |q.2|
              · have hx₁S : x₁ ∈ S := by
                  rcases le_or_gt 0 x₁ with hpos | hneg
                  · rw [abs_of_nonneg hpos] at hx₁; exact Or.inr hx₁
                  · rw [abs_of_neg hneg] at hx₁; exact Or.inl ⟨by linarith, by linarith⟩
                rw [Set.indicator_of_mem hx₁S]
                refine ENNReal.ofReal_le_ofReal ?_
                dsimp only [H]
                simp only [h0, hx₁.1, hx₁.2, hpi, h12, and_self, ↓reduceIte]
                exact hcos_inv
              · have hzero : H q.1 x₁ q.2 = 0 := by
                  dsimp only [H]; split_ifs with hc
                  · exact absurd ⟨hc.2.1, hc.2.2.1⟩ hx₁
                  · rfl
                rw [hzero, ENNReal.ofReal_zero]; exact zero_le
          _ = ENNReal.ofReal ((Real.pi ^ 2 / 4) * (|q.2| - |q.1|)⁻¹ * (φ q.1 * φ q.2)) *
                volume S := lintegral_indicator_const hS_meas _
          _ ≤ ENNReal.ofReal ((Real.pi ^ 2 / 4) * (|q.2| - |q.1|)⁻¹ * (φ q.1 * φ q.2)) *
                ENNReal.ofReal (2 * (|q.2| - |q.1|)) := by gcongr
          _ = ENNReal.ofReal (Real.pi ^ 2 / 2 * (φ q.1 * φ q.2)) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg
                (mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr h12.le)))
                (mul_nonneg (hφ_nn q.1) (hφ_nn q.2)))]
              congr 1; field_simp [(sub_pos.mpr h12).ne']; ring
      · have hzero : ∀ x₁, H q.1 x₁ q.2 = 0 := fun x₁ ↦ by
          dsimp only [H]; split_ifs with hc
          · exact absurd ⟨hc.1, hc.2.2.2.2, hc.2.2.2.1⟩ hq
          · rfl
        simp [hzero]
    calc ∫⁻ q, ∫⁻ x₁, ENNReal.ofReal (H q.1 x₁ q.2) ∂(volume.restrict B)
          ∂((volume.restrict B).prod (volume.restrict B))
        ≤ ∫⁻ q, ENNReal.ofReal (Real.pi ^ 2 / 2 * (φ q.1 * φ q.2))
            ∂((volume.restrict B).prod (volume.restrict B)) := lintegral_mono hinner
      _ < ⊤ := by
          have hi : Integrable (fun q : ℝ × ℝ ↦ Real.pi ^ 2 / 2 * (φ q.1 * φ q.2))
              ((volume.restrict B).prod (volume.restrict B)) :=
            (hφ_int.mul_prod hφ_int).const_mul (Real.pi ^ 2 / 2)
          exact (hasFiniteIntegral_iff_ofReal (.of_forall fun q : ℝ × ℝ ↦
            mul_nonneg (by positivity) (mul_nonneg (hφ_nn q.1) (hφ_nn q.2)))).mp hi.2
  -- Transfer `hH_int_prod` to `Fin 3 → ℝ` under every permutation `σ : Equiv.Perm (Fin 3)`
  let e3 : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℝ) × ℝ :=
    { toFun := fun x ↦ ((x 0, x 2), x 1)
      invFun := fun p ↦ ![p.1.1, p.2, p.1.2]
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨a, c⟩, b⟩ ↦ rfl
      measurable_toFun :=
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2)).prodMk (measurable_pi_apply 1)
      measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_fst.comp measurable_fst
        · exact measurable_snd
        · exact measurable_snd.comp measurable_fst }
  have hvol3 : (volume : Measure (Fin 3 → ℝ)).restrict (Set.univ.pi fun _ : Fin 3 ↦ B) =
      Measure.pi (fun _ : Fin 3 ↦ volume.restrict B) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hmp_e3 : MeasurePreserving e3
      (volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ B))
      (((volume.restrict B).prod (volume.restrict B)).prod (volume.restrict B)) := by
    rw [hvol3]
    have h1 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ volume.restrict B) 1
    have h2 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ volume.restrict B) 0
    have h3 := MeasureTheory.measurePreserving_piUnique (fun _ : Fin 1 ↦ volume.restrict B)
    have hswap := MeasureTheory.Measure.measurePreserving_swap
      (μ := volume.restrict B) (ν := (volume.restrict B).prod (volume.restrict B))
    have hcomp := (hswap.comp ((MeasurePreserving.id _).prod
      (((MeasurePreserving.id _).prod h3).comp h2))).comp h1
    have heq : ((Prod.swap ∘
        Prod.map id (Prod.map id ⇑(MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ) ∘
          ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0))) ∘
        ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 1)) = ⇑e3 := by
      funext x; ext <;> rfl
    rwa [heq] at hcomp
  have hH_perm (σ : Equiv.Perm (Fin 3)) :
      IntegrableOn (fun x : Fin 3 → ℝ ↦ H (x (σ 0)) (x (σ 1)) (x (σ 2)))
        (Set.univ.pi fun _ : Fin 3 ↦ B) volume := by
    have hperm_mp : MeasurePreserving (fun x : Fin 3 → ℝ ↦ x ∘ σ)
        (volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ B))
        (volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ B)) := by
      rw [hvol3]
      have h := MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin 3 ↦ volume.restrict B) σ.symm
      have heq : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) σ.symm) =
          fun x : Fin 3 → ℝ ↦ x ∘ σ := by
        funext x i
        simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 ↦ ℝ) σ.symm x (σ i)
      rwa [heq] at h
    have hbase : Integrable (fun x : Fin 3 → ℝ ↦ H (x 0) (x 1) (x 2))
        (volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ B)) :=
      hmp_e3.integrable_comp_of_integrable hH_int_prod
    exact hperm_mp.integrable_comp_of_integrable hbase
  have hsum_int : IntegrableOn
      (fun x : Fin 3 → ℝ ↦ ∑ σ : Equiv.Perm (Fin 3), H (x (σ 0)) (x (σ 1)) (x (σ 2)))
      (Set.univ.pi fun _ : Fin 3 ↦ B) volume :=
    integrable_finsetSum _ fun σ _ ↦ hH_perm σ
  have hmk_cont : Continuous (fun x : Fin 3 → ℝ ↦
      (fun i ↦ (x i : AddCircle (2 * Real.pi)) : Torus 3)) :=
    continuous_pi fun i ↦ continuous_quotient_mk'.comp (continuous_apply i)
  have hmeas_box : AEStronglyMeasurable
      (fun x : Fin 3 → ℝ ↦ bsplineMajorant3 (fun i ↦ (x i : AddCircle (2 * Real.pi))))
      (volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ B)) :=
    (measurable_bsplineMajorant3.comp hmk_cont.measurable).aestronglyMeasurable
  refine hsum_int.mono' hmeas_box ?_
  have hae_bdry : ∀ᵐ x : Fin 3 → ℝ ∂volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ B),
      ∀ i : Fin 3, x i ≠ 0 ∧ x i ≠ Real.pi := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hcoord (c : ℝ) : ∀ᵐ x : Fin 3 → ℝ ∂volume.restrict (Set.univ.pi fun _ : Fin 3 ↦ B),
        x i ≠ c := by
      rw [ae_iff, hvol3]
      have hset : {x : Fin 3 → ℝ | ¬x i ≠ c} =
          Set.univ.pi fun j : Fin 3 ↦ if j = i then {c} else Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, not_not, Set.mem_pi, Set.mem_univ, forall_true_left]
        exact ⟨fun h j ↦ by split_ifs with hji <;> simp [hji, h],
          fun h ↦ by simpa using h i⟩
      rw [hset, Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [ite_true]
      exact le_antisymm ((Measure.restrict_apply_le B {c}).trans (by simp)) zero_le
    exact (hcoord 0).and (hcoord Real.pi)
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc),
    hae_bdry] with x hx hbdry
  rw [Real.norm_eq_abs, abs_of_nonneg (bsplineMajorant3_nonneg _)]
  let a : Fin 3 → ℝ := fun i ↦ |x i|
  let σ : Equiv.Perm (Fin 3) := Tuple.sort a
  have ha_mono : Monotone (a ∘ σ) := Tuple.monotone_sort a
  have ha0 : 0 < |x (σ 0)| := abs_pos.mpr (hbdry (σ 0)).1
  have ha_pi : |x (σ 2)| < Real.pi := by
    have hmem := hx (σ 2) (Set.mem_univ _)
    have hne := (hbdry (σ 2)).2
    exact abs_lt.mpr ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
  have hle_single : bsplineMajorant3 (fun i ↦ (x i : AddCircle (2 * Real.pi))) ≤
      H (x (σ 0)) (x (σ 1)) (x (σ 2)) := by
    have hcos_eq (i : Fin 3) : cosCircle (x i : AddCircle (2 * Real.pi)) = Real.cos (a i) := by
      rw [cosCircle_coe, Real.cos_abs]
    have ha_mem (i : Fin 3) : a i ∈ Set.Icc 0 Real.pi :=
      ⟨abs_nonneg _, abs_le.mpr ⟨(hx i (Set.mem_univ _)).1.le, (hx i (Set.mem_univ _)).2⟩⟩
    have hM : ∀ i : Fin 3,
        cosCircle (x i : AddCircle (2 * Real.pi)) ≤ Real.cos (a (σ 0)) := fun i ↦ by
      rw [hcos_eq]
      exact Real.antitoneOn_cos (ha_mem (σ 0)) (ha_mem i)
        (by simpa [Function.comp_apply] using ha_mono (Fin.zero_le (σ.symm i)))
    have hm : ∀ i : Fin 3,
        Real.cos (a (σ 2)) ≤ cosCircle (x i : AddCircle (2 * Real.pi)) := fun i ↦ by
      rw [hcos_eq]
      exact Real.antitoneOn_cos (ha_mem i) (ha_mem (σ 2))
        (by simpa [Function.comp_apply] using ha_mono (show σ.symm i ≤ (2 : Fin 3) by omega))
    dsimp only [bsplineMajorant3]
    set z : Fin 3 → ℝ := fun i ↦ cosCircle (x i : AddCircle (2 * Real.pi))
    set τ := Tuple.sort z
    have hz_mono : Monotone (z ∘ τ) := Tuple.monotone_sort z
    have hmin_eq : (z ∘ τ) 0 = Real.cos (a (σ 2)) := le_antisymm
      (by simpa [Function.comp_apply, z, hcos_eq] using hz_mono (Fin.zero_le (τ.symm (σ 2))))
      (hm (τ 0))
    have hmax_eq : (z ∘ τ) 2 = Real.cos (a (σ 0)) := le_antisymm (hM (τ 2))
      (by simpa [Function.comp_apply, z, hcos_eq] using
        hz_mono (show τ.symm (σ 0) ≤ (2 : Fin 3) by omega))
    rw [hmin_eq, hmax_eq]
    split_ifs with hlt
    · have h02 : |x (σ 0)| < |x (σ 2)| := by
        by_contra hge
        have heq : a (σ 0) = a (σ 2) :=
          le_antisymm (ha_mono (by decide : (0 : Fin 3) ≤ 2)) (not_lt.mp hge)
        rw [heq] at hlt; exact lt_irrefl _ hlt
      have h01 : |x (σ 0)| ≤ |x (σ 1)| := ha_mono (by decide : (0 : Fin 3) ≤ 1)
      have h12 : |x (σ 1)| ≤ |x (σ 2)| := ha_mono (by decide : (1 : Fin 3) ≤ 2)
      dsimp only [H]; simp only [ha0, h01, h12, ha_pi, h02, and_self, ↓reduceIte]; rfl
    · exact hH_nn _ _ _
  exact hle_single.trans (Finset.single_le_sum
    (f := fun ρ : Equiv.Perm (Fin 3) ↦ H (x (ρ 0)) (x (ρ 1)) (x (ρ 2)))
    (fun ρ _ ↦ hH_nn (x (ρ 0)) (x (ρ 1)) (x (ρ 2))) (Finset.mem_univ σ))

/-- **Uniform $L^1(\mathbb{T}^d)$ majorant for $d \ge 3$:** there exists a `u`-independent
integrable function `G : Torus d → ℝ` dominating `torusBSpline d u` for every `u : ℝ`. -/
theorem exists_uniform_majorant_torusBSpline {d : ℕ} (hd : 3 ≤ d) :
    ∃ G : Torus d → ℝ, Integrable G (torusMeasure d) ∧
      ∀ (u : ℝ) (θ : Torus d), torusBSpline d u θ ≤ G θ := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  clear hd
  induction k with
  | zero => exact ⟨bsplineMajorant3, integrable_bsplineMajorant3, torusBSpline_three_le_majorant⟩
  | succ k ih =>
    obtain ⟨G, hG_int, hG_le⟩ := ih
    refine ⟨fun θ ↦ ∑ j : Fin (k + 4), G (θ ∘ j.succAbove), ?_, fun u θ ↦ ?_⟩
    · refine integrable_finsetSum _ fun j _ ↦ ?_
      exact (measurePreserving_proj_succAbove (k + 3) j).integrable_comp_of_integrable hG_int
    · exact (torusBSpline_succ_le_sum (by omega : 1 ≤ k + 2) u θ).trans
        (Finset.sum_le_sum fun j _ ↦ hG_le u (θ ∘ j.succAbove))

/-- **Global continuity of weighted B-spline integrals for $d \ge 3$:** for any continuous
`φ : Torus d → ℝ`, `u ↦ ∫ θ, torusBSpline d u θ * φ θ ∂torusMeasure d` is continuous on `ℝ`. -/
theorem continuous_integral_torusBSpline_mul {d : ℕ} (hd : 3 ≤ d) {φ : Torus d → ℝ}
    (hφ : Continuous φ) :
    Continuous fun u : ℝ ↦ ∫ θ, torusBSpline d u θ * φ θ ∂torusMeasure d := by
  obtain ⟨G, hG_int, hG_le⟩ := exists_uniform_majorant_torusBSpline hd
  obtain ⟨M, hM_nn, hM_le⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : Torus d, |φ θ| ≤ M := by
    obtain ⟨θ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_abs.comp hφ).continuousOn
    exact ⟨|φ θ₀|, abs_nonneg _, fun θ ↦ hmax (Set.mem_univ θ)⟩
  refine MeasureTheory.continuous_of_dominated (bound := fun θ ↦ M * G θ) ?_ ?_
    (hG_int.const_mul M) ?_
  · intro u
    exact (((measurable_torusBSpline d).comp (measurable_const.prodMk measurable_id)).mul
      hφ.measurable).aestronglyMeasurable
  · intro u
    refine .of_forall fun θ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (torusBSpline_nonneg d u θ), mul_comm]
    exact mul_le_mul (hM_le θ) (hG_le u θ) (torusBSpline_nonneg d u θ) hM_nn
  · filter_upwards [ae_injective_cosCircle d] with θ hinj
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hcont_bs : Continuous fun u : ℝ ↦ torusBSpline (m + 1) u θ :=
      continuous_peanoBSpline_left (by omega : 2 ≤ m) hinj
    exact hcont_bs.mul continuous_const

/-! ### 4. Continuity of weighted $d = 2$ B-spline integrals on $(-1, 1)$ -/

private lemma restrict_prod_eq (S T : Set ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (S ×ˢ T) =
      (volume.restrict S).prod (volume.restrict T) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

private lemma continuousOn_quadrant_bspline_two {ψ : ℝ → ℝ → ℝ}
    (hψ : Continuous (Function.uncurry ψ)) :
    ContinuousOn
      (fun α : ℝ ↦
        ∫ x in Set.Ioo (0 : ℝ) α, ∫ y in Set.Ioo α Real.pi,
          (Real.cos x - Real.cos y)⁻¹ * ψ x y)
      (Set.Ioo (0 : ℝ) Real.pi) := by
  intro α₀ hα₀
  set δ : ℝ := min (α₀ / 2) ((Real.pi - α₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hα₀.1) (half_pos (sub_pos.mpr hα₀.2))
  have hIcc_sub : Set.Icc δ (Real.pi - δ) ⊆ Set.Ioo (0 : ℝ) Real.pi := fun α hα ↦
    ⟨hδ_pos.trans_le hα.1, by linarith [hα.2]⟩
  have hα₀_mem : α₀ ∈ Set.Ioo δ (Real.pi - δ) :=
    ⟨(min_le_left _ _).trans_lt (half_lt_self hα₀.1),
      by linarith [min_le_right (α₀ / 2) ((Real.pi - α₀) / 2), sub_pos.mpr hα₀.2]⟩
  obtain ⟨M, _, hM_le⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (0 : ℝ) Real.pi,
      ∀ y ∈ Set.Icc (0 : ℝ) Real.pi, |ψ x y| ≤ M := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    have hne : (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) Real.pi).Nonempty :=
      ⟨(0, 0), ⟨le_rfl, Real.pi_pos.le⟩, ⟨le_rfl, Real.pi_pos.le⟩⟩
    obtain ⟨p₀, _, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_abs.comp hψ).continuousOn
    exact ⟨|ψ p₀.1 p₀.2|, abs_nonneg _,
      fun x hx y hy ↦ show |ψ x y| ≤ |ψ p₀.1 p₀.2| from
        hmax (show (x, y) ∈ Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) Real.pi from ⟨hx, hy⟩)⟩
  let Q : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  let F : ℝ → ℝ × ℝ → ℝ := fun α p ↦
    α * (Real.pi - α) * (Real.cos (α * (1 - p.1)) - Real.cos (α + (Real.pi - α) * p.2))⁻¹ *
      ψ (α * (1 - p.1)) (α + (Real.pi - α) * p.2)
  have hrew : ∀ α ∈ Set.Ioo (0 : ℝ) Real.pi,
      (∫ x in Set.Ioo (0 : ℝ) α, ∫ y in Set.Ioo α Real.pi,
        (Real.cos x - Real.cos y)⁻¹ * ψ x y) =
      ∫ p in Q, F α p := by
    intro α hα
    have hα_pos : 0 < α := hα.1
    have hπα_pos : 0 < Real.pi - α := sub_pos.mpr hα.2
    have hinner (x : ℝ) :
        (∫ y in Set.Ioo α Real.pi, (Real.cos x - Real.cos y)⁻¹ * ψ x y) =
        (Real.pi - α) * ∫ q in Set.Ioo (0 : ℝ) 1,
          (Real.cos x - Real.cos (α + (Real.pi - α) * q))⁻¹ *
            ψ x (α + (Real.pi - α) * q) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hα.2.le,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have h1 := intervalIntegral.integral_comp_mul_left
        (fun z ↦ (Real.cos x - Real.cos (α + z))⁻¹ * ψ x (α + z)) (a := 0) (b := 1) hπα_pos.ne'
      have h2 := intervalIntegral.integral_comp_add_left
        (fun y ↦ (Real.cos x - Real.cos y)⁻¹ * ψ x y) α (a := 0) (b := Real.pi - α)
      simp only [mul_zero, mul_one, add_zero, add_sub_cancel, smul_eq_mul] at h1 h2
      rw [h1, h2]; field_simp [hπα_pos.ne']
    have houter : (∫ x in Set.Ioo (0 : ℝ) α,
          (Real.pi - α) * ∫ q in Set.Ioo (0 : ℝ) 1,
            (Real.cos x - Real.cos (α + (Real.pi - α) * q))⁻¹ *
              ψ x (α + (Real.pi - α) * q)) =
        ∫ p in Set.Ioo (0 : ℝ) 1, ∫ q in Set.Ioo (0 : ℝ) 1, F α (p, q) := by
      rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hα_pos.le]
      let G : ℝ → ℝ := fun x ↦ ∫ q in Set.Ioo (0 : ℝ) 1,
        (Real.cos x - Real.cos (α + (Real.pi - α) * q))⁻¹ * ψ x (α + (Real.pi - α) * q)
      have h1 := intervalIntegral.integral_comp_mul_left G (a := 0) (b := 1) hα_pos.ne'
      have h2 := intervalIntegral.integral_comp_sub_left (fun r ↦ G (α * r)) 1 (a := 0) (b := 1)
      simp only [mul_zero, mul_one, sub_zero, sub_self, smul_eq_mul] at h1 h2
      have hG_eq : (Real.pi - α) * ∫ x in (0 : ℝ)..α, G x =
          α * (Real.pi - α) * ∫ p in (0 : ℝ)..1, G (α * (1 - p)) := by
        rw [h2, h1]; field_simp [hα_pos.ne']
      rw [hG_eq, intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun p _ ↦ ?_
      dsimp only [G, F]; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun q _ ↦ ?_; ring
    rw [setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ hinner x, houter]
    have hprod_F : IntegrableOn (F α) Q volume := by
      have hbd_α : IntegrableOn (fun p : ℝ × ℝ ↦
          (Real.pi ^ 4 * M / (8 * (min (α / 2) ((Real.pi - α) / 2)) ^ 2)) *
            (p.1 ^ (-(1 / 2 : ℝ)) * p.2 ^ (-(1 / 2 : ℝ)))) Q volume := by
        rw [IntegrableOn, restrict_prod_eq]
        have hi : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) volume :=
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num) (a := 0) (b := 1)).1.congr_set_ae
            Ioo_ae_eq_Ioc
        exact (hi.mul_prod hi).const_mul _
      have hmeas_F : AEStronglyMeasurable (F α) (volume.restrict Q) := by
        have hcont_F : ContinuousOn (F α) Q := by
          refine ContinuousOn.mul ?_ ?_
          · refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ ?_ fun p hp ↦ ?_)
            · fun_prop
            · have h1p : 0 ≤ 1 - p.1 := by linarith [hp.1.2]
              have ht1 : α * (1 - p.1) ∈ Set.Icc (0 : ℝ) Real.pi :=
                ⟨by nlinarith [h1p, hα.1], by nlinarith [hp.1.1, h1p, hα.1, hα.2]⟩
              have ht2 : α + (Real.pi - α) * p.2 ∈ Set.Icc (0 : ℝ) Real.pi :=
                ⟨by nlinarith [hp.2.1, hα.1, hα.2], by nlinarith [hp.2.2, hα.2]⟩
              have hlt : α * (1 - p.1) < α + (Real.pi - α) * p.2 := by
                nlinarith [hp.1.1, hp.2.1, hα.1, hα.2]
              exact (sub_pos.mpr (Real.strictAntiOn_cos ht1 ht2 hlt)).ne'
          · exact (hψ.comp (by fun_prop :
              Continuous fun p : ℝ × ℝ ↦ (α * (1 - p.1), α + (Real.pi - α) * p.2))).continuousOn
        exact hcont_F.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
      refine hbd_α.mono' hmeas_F ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      set cα : ℝ := min (α / 2) ((Real.pi - α) / 2)
      have hcα : 0 < cα := lt_min (half_pos hα.1) (half_pos (sub_pos.mpr hα.2))
      set t₁ : ℝ := α * (1 - p.1)
      set t₂ : ℝ := α + (Real.pi - α) * p.2
      have h1p : 0 ≤ 1 - p.1 := by linarith [hp.1.2]
      have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by nlinarith [h1p, hα.1], by nlinarith [hp.1.1, h1p, hα.1, hα.2]⟩
      have ht₂ : t₂ ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by nlinarith [hp.2.1, hα.1, hα.2], by nlinarith [hp.2.2, hα.2]⟩
      have hlt : t₁ < t₂ := by dsimp only [t₁, t₂]; nlinarith [hp.1.1, hp.2.1, hα.1, hα.2]
      have hcos_pos : 0 < Real.cos t₁ - Real.cos t₂ :=
        sub_pos.mpr (Real.strictAntiOn_cos ht₁ ht₂ hlt)
      have hdiff : 2 * (2 * cα) * Real.sqrt (p.1 * p.2) ≤ t₂ - t₁ := by
        have h1 : 2 * cα ≤ α := by linarith [min_le_left (α / 2) ((Real.pi - α) / 2)]
        have h2 : 2 * cα ≤ Real.pi - α := by linarith [min_le_right (α / 2) ((Real.pi - α) / 2)]
        have ham : 2 * Real.sqrt (p.1 * p.2) ≤ p.1 + p.2 := by
          have hsq : 0 ≤ (Real.sqrt p.1 - Real.sqrt p.2) ^ 2 := sq_nonneg _
          rw [sub_sq, Real.sq_sqrt hp.1.1.le, Real.sq_sqrt hp.2.1.le] at hsq
          rw [Real.sqrt_mul hp.1.1.le]; linarith
        have hlin : 2 * cα * (p.1 + p.2) ≤ t₂ - t₁ := by
          dsimp only [t₁, t₂]; nlinarith [hp.1.1, hp.2.1]
        nlinarith
      have hmin : cα ≤ min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2) := by
        refine le_min ?_ ?_
        · have : α / 2 ≤ (t₂ + t₁) / 2 := by dsimp only [t₁, t₂]; nlinarith [hp.1.2, hp.2.1]
          linarith [min_le_left (α / 2) ((Real.pi - α) / 2)]
        · have : (Real.pi - α) / 2 ≤ Real.pi - (t₂ + t₁) / 2 := by
            dsimp only [t₁, t₂]; nlinarith [hp.1.1, hp.2.2]
          linarith [min_le_right (α / 2) ((Real.pi - α) / 2)]
      have hcos_lb : (16 * cα ^ 2 / Real.pi ^ 2) * Real.sqrt (p.1 * p.2) ≤
          Real.cos t₁ - Real.cos t₂ := by
        have h1 := cos_sub_cos_ge ht₁.1 hlt.le ht₂.2
        have h2 : (4 / Real.pi ^ 2) * (2 * (2 * cα) * Real.sqrt (p.1 * p.2)) * cα ≤
            (4 / Real.pi ^ 2) * (t₂ - t₁) * min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiff (by positivity)) hmin hcα.le (by positivity)
        calc (16 * cα ^ 2 / Real.pi ^ 2) * Real.sqrt (p.1 * p.2)
            = (4 / Real.pi ^ 2) * (2 * (2 * cα) * Real.sqrt (p.1 * p.2)) * cα := by ring
          _ ≤ Real.cos t₁ - Real.cos t₂ := h2.trans h1
      have hinv : (Real.cos t₁ - Real.cos t₂)⁻¹ ≤
          (Real.pi ^ 2 / (16 * cα ^ 2)) * (p.1 ^ (-(1 / 2 : ℝ)) * p.2 ^ (-(1 / 2 : ℝ))) := by
        refine (inv_anti₀ (mul_pos (by positivity)
          (Real.sqrt_pos.mpr (mul_pos hp.1.1 hp.2.1))) hcos_lb).trans_eq ?_
        rw [mul_inv, inv_div, Real.sqrt_mul hp.1.1.le, mul_inv, Real.sqrt_eq_rpow,
          Real.sqrt_eq_rpow, Real.rpow_neg hp.1.1.le, Real.rpow_neg hp.2.1.le]
      have hα_prod : α * (Real.pi - α) ≤ Real.pi ^ 2 := by nlinarith [hα.1, hα.2]
      rw [Real.norm_eq_abs]
      dsimp only [F]
      rw [abs_mul, abs_mul, abs_of_pos (mul_pos hα_pos hπα_pos), abs_of_pos (inv_pos.mpr hcos_pos)]
      calc α * (Real.pi - α) * (Real.cos t₁ - Real.cos t₂)⁻¹ * |ψ t₁ t₂|
          ≤ Real.pi ^ 2 * ((Real.pi ^ 2 / (16 * cα ^ 2)) *
              (p.1 ^ (-(1 / 2 : ℝ)) * p.2 ^ (-(1 / 2 : ℝ)))) * M := by
            refine mul_le_mul (mul_le_mul hα_prod hinv (inv_nonneg.mpr hcos_pos.le) (by positivity))
              (hM_le t₁ ht₁ t₂ ht₂) (abs_nonneg _)
              (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
                (mul_nonneg (Real.rpow_nonneg hp.1.1.le _) (Real.rpow_nonneg hp.2.1.le _))))
        _ ≤ (Real.pi ^ 4 * M / (8 * cα ^ 2)) * (p.1 ^ (-(1 / 2 : ℝ)) * p.2 ^ (-(1 / 2 : ℝ))) := by
            have h1 : Real.pi ^ 2 * (Real.pi ^ 2 / (16 * cα ^ 2) *
                  (p.1 ^ (-(1 / 2 : ℝ)) * p.2 ^ (-(1 / 2 : ℝ)))) * M =
                (Real.pi ^ 4 * M / (16 * cα ^ 2)) *
                  (p.1 ^ (-(1 / 2 : ℝ)) * p.2 ^ (-(1 / 2 : ℝ))) := by
              ring
            rw [h1]
            have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM_le t₁ ht₁ t₂ ht₂)
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.rpow_nonneg hp.1.1.le _)
              (Real.rpow_nonneg hp.2.1.le _))
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    rw [IntegrableOn, restrict_prod_eq] at hprod_F
    rw [show ∫ p in Q, F α p = ∫ p, F α p ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ioo (0 : ℝ) 1))) by rw [← restrict_prod_eq]]
    exact (MeasureTheory.integral_prod (F α) hprod_F).symm
  have hcont_Icc : ContinuousOn (fun α : ℝ ↦ ∫ p in Q, F α p) (Set.Icc δ (Real.pi - δ)) := by
    let bound : ℝ × ℝ → ℝ := fun p ↦
      (Real.pi ^ 4 * M / (8 * (δ / 2) ^ 2)) * (p.1 ^ (-(1 / 2 : ℝ)) * p.2 ^ (-(1 / 2 : ℝ)))
    have hbound_int : IntegrableOn bound Q volume := by
      rw [IntegrableOn, restrict_prod_eq]
      have hi : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num) (a := 0) (b := 1)).1.congr_set_ae
          Ioo_ae_eq_Ioc
      exact (hi.mul_prod hi).const_mul _
    refine MeasureTheory.continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · intro α hα
      have hα_mem := hIcc_sub hα
      have hcont_F : ContinuousOn (F α) Q := by
        refine ContinuousOn.mul ?_ ?_
        · refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ ?_ fun p hp ↦ ?_)
          · fun_prop
          · have h1p : 0 ≤ 1 - p.1 := by linarith [hp.1.2]
            have ht1 : α * (1 - p.1) ∈ Set.Icc (0 : ℝ) Real.pi :=
              ⟨by nlinarith [h1p, hα_mem.1], by nlinarith [hp.1.1, h1p, hα_mem.1, hα_mem.2]⟩
            have ht2 : α + (Real.pi - α) * p.2 ∈ Set.Icc (0 : ℝ) Real.pi :=
              ⟨by nlinarith [hp.2.1, hα_mem.1, hα_mem.2], by nlinarith [hp.2.2, hα_mem.2]⟩
            have hlt : α * (1 - p.1) < α + (Real.pi - α) * p.2 := by
              nlinarith [hp.1.1, hp.2.1, hα_mem.1, hα_mem.2]
            exact (sub_pos.mpr (Real.strictAntiOn_cos ht1 ht2 hlt)).ne'
        · exact (hψ.comp (by fun_prop :
            Continuous fun p : ℝ × ℝ ↦ (α * (1 - p.1), α + (Real.pi - α) * p.2))).continuousOn
      exact hcont_F.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    · intro α hα
      have hα_mem := hIcc_sub hα
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      set t₁ : ℝ := α * (1 - p.1)
      set t₂ : ℝ := α + (Real.pi - α) * p.2
      have h1p : 0 ≤ 1 - p.1 := by linarith [hp.1.2]
      have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by nlinarith [h1p, hα_mem.1], by nlinarith [hp.1.1, h1p, hα_mem.1, hα_mem.2]⟩
      have ht₂ : t₂ ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by nlinarith [hp.2.1, hα_mem.1, hα_mem.2], by nlinarith [hp.2.2, hα_mem.2]⟩
      have hlt : t₁ < t₂ := by dsimp only [t₁, t₂]; nlinarith [hp.1.1, hp.2.1, hα_mem.1, hα_mem.2]
      have hcos_pos : 0 < Real.cos t₁ - Real.cos t₂ :=
        sub_pos.mpr (Real.strictAntiOn_cos ht₁ ht₂ hlt)
      have hdiff : 2 * δ * Real.sqrt (p.1 * p.2) ≤ t₂ - t₁ := by
        have ham : 2 * Real.sqrt (p.1 * p.2) ≤ p.1 + p.2 := by
          have hsq : 0 ≤ (Real.sqrt p.1 - Real.sqrt p.2) ^ 2 := sq_nonneg _
          rw [sub_sq, Real.sq_sqrt hp.1.1.le, Real.sq_sqrt hp.2.1.le] at hsq
          rw [Real.sqrt_mul hp.1.1.le]; linarith
        have hlin : δ * (p.1 + p.2) ≤ t₂ - t₁ := by
          dsimp only [t₁, t₂]; nlinarith [hα.1, hα.2, hp.1.1, hp.2.1]
        nlinarith
      have hmin : δ / 2 ≤ min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2) := by
        refine le_min ?_ ?_
        · dsimp only [t₁, t₂]; nlinarith [hα.1, hα.2, hp.1.2, hp.2.1]
        · dsimp only [t₁, t₂]; nlinarith [hα.1, hα.2, hp.1.1, hp.2.2]
      have hcos_lb : (16 * (δ / 2) ^ 2 / Real.pi ^ 2) * Real.sqrt (p.1 * p.2) ≤
          Real.cos t₁ - Real.cos t₂ := by
        have h1 := cos_sub_cos_ge ht₁.1 hlt.le ht₂.2
        have h2 : (4 / Real.pi ^ 2) * (2 * δ * Real.sqrt (p.1 * p.2)) * (δ / 2) ≤
            (4 / Real.pi ^ 2) * (t₂ - t₁) * min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiff (by positivity)) hmin (half_pos hδ_pos).le
            (by positivity)
        calc (16 * (δ / 2) ^ 2 / Real.pi ^ 2) * Real.sqrt (p.1 * p.2)
            = (4 / Real.pi ^ 2) * (2 * δ * Real.sqrt (p.1 * p.2)) * (δ / 2) := by ring
          _ ≤ Real.cos t₁ - Real.cos t₂ := h2.trans h1
      have hinv : (Real.cos t₁ - Real.cos t₂)⁻¹ ≤
          (Real.pi ^ 2 / (16 * (δ / 2) ^ 2)) * (p.1 ^ (-(1 / 2 : ℝ)) * p.2 ^ (-(1 / 2 : ℝ))) := by
        refine (inv_anti₀ (mul_pos (by positivity)
          (Real.sqrt_pos.mpr (mul_pos hp.1.1 hp.2.1))) hcos_lb).trans_eq ?_
        rw [mul_inv, inv_div, Real.sqrt_mul hp.1.1.le, mul_inv, Real.sqrt_eq_rpow,
          Real.sqrt_eq_rpow, Real.rpow_neg hp.1.1.le, Real.rpow_neg hp.2.1.le]
      have hα_prod : α * (Real.pi - α) ≤ Real.pi ^ 2 := by nlinarith [hα_mem.1, hα_mem.2]
      rw [Real.norm_eq_abs]; dsimp only [F, bound]
      rw [abs_mul, abs_mul, abs_of_pos (mul_pos hα_mem.1 (sub_pos.mpr hα_mem.2)),
        abs_of_pos (inv_pos.mpr hcos_pos)]
      calc α * (Real.pi - α) * (Real.cos t₁ - Real.cos t₂)⁻¹ * |ψ t₁ t₂|
          ≤ Real.pi ^ 2 * ((Real.pi ^ 2 / (16 * (δ / 2) ^ 2)) *
              (p.1 ^ (-(1 / 2 : ℝ)) * p.2 ^ (-(1 / 2 : ℝ)))) * M :=
            mul_le_mul (mul_le_mul hα_prod hinv (inv_nonneg.mpr hcos_pos.le) (by positivity))
              (hM_le t₁ ht₁ t₂ ht₂) (abs_nonneg _)
              (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
                (mul_nonneg (Real.rpow_nonneg hp.1.1.le _) (Real.rpow_nonneg hp.2.1.le _))))
        _ ≤ (Real.pi ^ 4 * M / (8 * (δ / 2) ^ 2)) *
              (p.1 ^ (-(1 / 2 : ℝ)) * p.2 ^ (-(1 / 2 : ℝ))) := by
            have h1 : Real.pi ^ 2 * (Real.pi ^ 2 / (16 * (δ / 2) ^ 2) *
                  (p.1 ^ (-(1 / 2 : ℝ)) * p.2 ^ (-(1 / 2 : ℝ)))) * M =
                (Real.pi ^ 4 * M / (16 * (δ / 2) ^ 2)) *
                  (p.1 ^ (-(1 / 2 : ℝ)) * p.2 ^ (-(1 / 2 : ℝ))) := by ring
            rw [h1]
            have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM_le t₁ ht₁ t₂ ht₂)
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
              (mul_nonneg (Real.rpow_nonneg hp.1.1.le _) (Real.rpow_nonneg hp.2.1.le _))
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) fun α hα ↦ ?_)
        have hα_mem := hIcc_sub hα
        have h1p : 0 ≤ 1 - p.1 := by linarith [hp.1.2]
        have ht1 : α * (1 - p.1) ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨by nlinarith [h1p, hα_mem.1], by nlinarith [hp.1.1, h1p, hα_mem.1, hα_mem.2]⟩
        have ht2 : α + (Real.pi - α) * p.2 ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨by nlinarith [hp.2.1, hα_mem.1, hα_mem.2], by nlinarith [hp.2.2, hα_mem.2]⟩
        have hlt : α * (1 - p.1) < α + (Real.pi - α) * p.2 := by
          nlinarith [hp.1.1, hp.2.1, hα_mem.1, hα_mem.2]
        exact (sub_pos.mpr (Real.strictAntiOn_cos ht1 ht2 hlt)).ne'
      · exact (hψ.comp (by fun_prop :
          Continuous fun α : ℝ ↦ (α * (1 - p.1), α + (Real.pi - α) * p.2))).continuousOn
  have hcont_at : ContinuousAt (fun α : ℝ ↦ ∫ p in Q, F α p) α₀ :=
    hcont_Icc.continuousAt (Icc_mem_nhds hα₀_mem.1 hα₀_mem.2)
  have hcongr : (fun α : ℝ ↦ ∫ x in Set.Ioo (0 : ℝ) α, ∫ y in Set.Ioo α Real.pi,
      (Real.cos x - Real.cos y)⁻¹ * ψ x y) =ᶠ[𝓝 α₀] (fun α : ℝ ↦ ∫ p in Q, F α p) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo 0 Real.pi, isOpen_Ioo.mem_nhds hα₀, hrew⟩
  exact (hcont_at.congr hcongr.symm).continuousWithinAt

/-- **Continuity of weighted $d = 2$ B-spline integrals on $(-1, 1)$:** for any continuous
`φ : Torus 2 → ℝ`, `u ↦ ∫ θ, torusBSpline 2 u θ * φ θ ∂torusMeasure 2` is continuous on
`(-1, 1)`. -/
theorem continuousOn_integral_torusBSpline_two_mul {φ : Torus 2 → ℝ} (hφ : Continuous φ) :
    ContinuousOn (fun u : ℝ ↦ ∫ θ, torusBSpline 2 u θ * φ θ ∂torusMeasure 2)
      (Set.Ioo (-1 : ℝ) 1) := by
  let ψsum : ℝ → ℝ → ℝ := fun x y ↦
    φ ![((x : ℝ) : AddCircle (2 * Real.pi)), ((y : ℝ) : AddCircle (2 * Real.pi))] +
    φ ![((x : ℝ) : AddCircle (2 * Real.pi)), ((-y : ℝ) : AddCircle (2 * Real.pi))] +
    φ ![((-x : ℝ) : AddCircle (2 * Real.pi)), ((y : ℝ) : AddCircle (2 * Real.pi))] +
    φ ![((-x : ℝ) : AddCircle (2 * Real.pi)), ((-y : ℝ) : AddCircle (2 * Real.pi))]
  have hψ_cont : Continuous (Function.uncurry ψsum) := by
    have hmk (s₁ s₂ : ℝ) : Continuous fun p : ℝ × ℝ ↦
        φ ![((s₁ * p.1 : ℝ) : AddCircle (2 * Real.pi)),
            ((s₂ * p.2 : ℝ) : AddCircle (2 * Real.pi))] := by
      refine hφ.comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_quot_mk.comp (continuous_const.mul continuous_fst)
      · exact continuous_quot_mk.comp (continuous_const.mul continuous_snd)
    have h1 := hmk 1 1; have h2 := hmk 1 (-1); have h3 := hmk (-1) 1; have h4 := hmk (-1) (-1)
    simp only [one_mul, neg_mul] at h1 h2 h3 h4
    exact ((h1.add h2).add h3).add h4
  have hψ_swap : Continuous (Function.uncurry fun x y ↦ ψsum y x) :=
    hψ_cont.comp continuous_swap
  have hcont_alpha : ContinuousOn
      (fun α : ℝ ↦ ((2 * Real.pi) ^ (-(2 : ℤ))) *
        ((∫ x in Set.Ioo (0 : ℝ) α, ∫ y in Set.Ioo α Real.pi,
            (Real.cos x - Real.cos y)⁻¹ * ψsum x y) +
         (∫ x in Set.Ioo (0 : ℝ) α, ∫ y in Set.Ioo α Real.pi,
            (Real.cos x - Real.cos y)⁻¹ * ψsum y x)))
      (Set.Ioo (0 : ℝ) Real.pi) :=
    continuousOn_const.mul ((continuousOn_quadrant_bspline_two hψ_cont).add
      (continuousOn_quadrant_bspline_two hψ_swap))
  have hcomp : ContinuousOn
      (fun u : ℝ ↦ ((2 * Real.pi) ^ (-(2 : ℤ))) *
        ((∫ x in Set.Ioo (0 : ℝ) (Real.arccos u), ∫ y in Set.Ioo (Real.arccos u) Real.pi,
            (Real.cos x - Real.cos y)⁻¹ * ψsum x y) +
         (∫ x in Set.Ioo (0 : ℝ) (Real.arccos u), ∫ y in Set.Ioo (Real.arccos u) Real.pi,
            (Real.cos x - Real.cos y)⁻¹ * ψsum y x)))
      (Set.Ioo (-1 : ℝ) 1) :=
    hcont_alpha.comp Real.continuous_arccos.continuousOn
      fun u hu ↦ ⟨Real.arccos_pos.mpr hu.2, Real.arccos_lt_pi.mpr hu.1⟩
  refine hcomp.congr fun u hu ↦ ?_
  set α : ℝ := Real.arccos u
  have hα0 : 0 < α := Real.arccos_pos.mpr hu.2
  have hαpi : α < Real.pi := Real.arccos_lt_pi.mpr hu.1
  have hu_eq : u = Real.cos α := (Real.cos_arccos hu.1.le hu.2.le).symm
  rw [integral_torusMeasure_eq_box _ (-Real.pi), smul_eq_mul,
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  congr 1
  let B : Set ℝ := Set.Ioc (-Real.pi) Real.pi
  let g2 : ℝ → ℝ → ℝ := fun x y ↦
    torusBSpline 2 u ![((x : ℝ) : AddCircle (2 * Real.pi)), ((y : ℝ) : AddCircle (2 * Real.pi))] *
      φ ![((x : ℝ) : AddCircle (2 * Real.pi)), ((y : ℝ) : AddCircle (2 * Real.pi))]
  have hbox_prod : ∫ x in Set.univ.pi (fun _ : Fin 2 ↦ B),
        torusBSpline 2 u (fun i ↦ (x i : AddCircle (2 * Real.pi))) *
          φ (fun i ↦ (x i : AddCircle (2 * Real.pi))) =
      ∫ x in B, ∫ y in B, g2 x y := by
    let e := MeasurableEquiv.finTwoArrow (α := ℝ)
    have hmp := MeasureTheory.volume_preserving_finTwoArrow ℝ
    have hpre : Set.univ.pi (fun _ : Fin 2 ↦ B) = e ⁻¹' (B ×ˢ B) := by
      ext x; simp only [Set.mem_univ_pi, Set.mem_preimage, Set.mem_prod, e]
      exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
    have hf_eq : (fun x : Fin 2 → ℝ ↦
        torusBSpline 2 u (fun i ↦ (x i : AddCircle (2 * Real.pi))) *
          φ (fun i ↦ (x i : AddCircle (2 * Real.pi)))) =
        (fun p : ℝ × ℝ ↦ g2 p.1 p.2) ∘ e := funext fun x ↦ by
      simp only [Function.comp_apply, g2, e, MeasurableEquiv.finTwoArrow]
      have hvec : (fun i : Fin 2 ↦ (x i : AddCircle (2 * Real.pi))) =
          ![((x 0 : ℝ) : AddCircle (2 * Real.pi)), ((x 1 : ℝ) : AddCircle (2 * Real.pi))] := by
        ext i; fin_cases i <;> rfl
      rw [hvec]; rfl
    rw [hpre, hf_eq]
    have hemb_eq : ∫ x in e ⁻¹' (B ×ˢ B), ((fun p : ℝ × ℝ ↦ g2 p.1 p.2) ∘ e) x =
        ∫ p in B ×ˢ B, g2 p.1 p.2 :=
      hmp.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
        (fun p : ℝ × ℝ ↦ g2 p.1 p.2) (B ×ˢ B)
    rw [hemb_eq]
    have hg_int : IntegrableOn (fun p : ℝ × ℝ ↦ g2 p.1 p.2) (B ×ˢ B) volume := by
      have hi_tor : Integrable (fun θ : Torus 2 ↦ torusBSpline 2 u θ * φ θ) (torusMeasure 2) := by
        obtain ⟨M, _, hM⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
          (continuous_abs.comp hφ).continuousOn
        refine ((integrable_torusBSpline le_rfl hu).mul_const |φ M|).mono' ?_
          (.of_forall fun θ ↦ ?_)
        · exact (((measurable_torusBSpline 2).comp (measurable_const.prodMk measurable_id)).mul
            hφ.measurable).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (torusBSpline_nonneg 2 u θ)]
          exact mul_le_mul_of_nonneg_left (hM (Set.mem_univ θ)) (torusBSpline_nonneg 2 u θ)
      have hmp_mk := measurePreserving_mkPi_box 2
      have hi_box : IntegrableOn
          (fun x : Fin 2 → ℝ ↦ torusBSpline 2 u (fun i ↦ (x i : AddCircle (2 * Real.pi))) *
            φ (fun i ↦ (x i : AddCircle (2 * Real.pi))))
          (Set.univ.pi fun _ : Fin 2 ↦ B) volume := by
        have hsmul := hi_tor.smul_measure (c := ENNReal.ofReal (2 * Real.pi) ^ 2)
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        exact hmp_mk.integrable_comp_of_integrable hsmul
      rw [hpre, hf_eq] at hi_box
      exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp hi_box
    rw [IntegrableOn, restrict_prod_eq] at hg_int
    rw [show ∫ p in B ×ˢ B, g2 p.1 p.2 = ∫ p, g2 p.1 p.2 ∂((volume.restrict B).prod
      (volume.restrict B)) by rw [← restrict_prod_eq]]
    exact MeasureTheory.integral_prod (fun p : ℝ × ℝ ↦ g2 p.1 p.2) hg_int
  rw [hbox_prod]
  have hfold_1d (F : ℝ → ℝ) (hF : IntegrableOn F B volume) :
      ∫ t in B, F t = ∫ t in Set.Ioo (0 : ℝ) Real.pi, (F t + F (-t)) := by
    have hsplit : B = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi :=
      (Set.Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le).symm
    have hdisj : Disjoint (Set.Ioc (-Real.pi) 0) (Set.Ioc 0 Real.pi) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h1.2 h2.1
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
      (hF.mono_set (Set.Ioc_subset_Ioc_right Real.pi_pos.le))
      (hF.mono_set (Set.Ioc_subset_Ioc_left (neg_nonpos.mpr Real.pi_pos.le)))]
    have hneg_eq : ∫ t in Set.Ioc (-Real.pi) 0, F t = ∫ t in Set.Ioo (0 : ℝ) Real.pi, F (-t) := by
      rw [setIntegral_congr_set Ico_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc]
      have hset : Set.Ico (-Real.pi) 0 = Neg.neg ⁻¹' Set.Ioc 0 Real.pi := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hneg_emb := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun y ↦ F (-y)) (Set.Ioc 0 Real.pi)
      simp only [neg_neg] at hneg_emb
      rw [hset, hneg_emb]
    have hi1 : IntegrableOn F (Set.Ioo (0 : ℝ) Real.pi) volume :=
      (hF.mono_set (Set.Ioc_subset_Ioc_left (neg_nonpos.mpr Real.pi_pos.le))).congr_set_ae
        Ioo_ae_eq_Ioc
    have hi2 : IntegrableOn (fun t ↦ F (-t)) (Set.Ioo (0 : ℝ) Real.pi) volume := by
      have h := (hF.mono_set (Set.Ioc_subset_Ioc_right Real.pi_pos.le)).comp_neg
      have hset : -Set.Ioc (-Real.pi) 0 = Set.Ico 0 Real.pi := by
        ext t; simp only [Set.mem_neg, Set.mem_Ioc, Set.mem_Ico]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hset] at h
      exact h.congr_set_ae Ioo_ae_eq_Ico
    rw [hneg_eq, setIntegral_congr_set Ioo_ae_eq_Ioc.symm, add_comm, integral_add hi1 hi2]
  have hg2_int : Integrable (fun p : ℝ × ℝ ↦ g2 p.1 p.2)
      ((volume.restrict B).prod (volume.restrict B)) := by
    have hi_tor : Integrable (fun θ : Torus 2 ↦ torusBSpline 2 u θ * φ θ) (torusMeasure 2) := by
      obtain ⟨M, _, hM⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (continuous_abs.comp hφ).continuousOn
      refine ((integrable_torusBSpline le_rfl hu).mul_const |φ M|).mono' ?_ (.of_forall fun θ ↦ ?_)
      · exact (((measurable_torusBSpline 2).comp (measurable_const.prodMk measurable_id)).mul
          hφ.measurable).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (torusBSpline_nonneg 2 u θ)]
        exact mul_le_mul_of_nonneg_left (hM (Set.mem_univ θ)) (torusBSpline_nonneg 2 u θ)
    have hmp_mk := measurePreserving_mkPi_box 2
    have hmp_e := MeasureTheory.volume_preserving_finTwoArrow ℝ
    have hpre : Set.univ.pi (fun _ : Fin 2 ↦ B) =
        (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹' (B ×ˢ B) := by
      ext x; simp only [Set.mem_univ_pi, Set.mem_preimage, Set.mem_prod]
      exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
    have hi_box : IntegrableOn
        (fun x : Fin 2 → ℝ ↦ torusBSpline 2 u (fun i ↦ (x i : AddCircle (2 * Real.pi))) *
          φ (fun i ↦ (x i : AddCircle (2 * Real.pi))))
        (Set.univ.pi fun _ : Fin 2 ↦ B) volume :=
      hmp_mk.integrable_comp_of_integrable
        (hi_tor.smul_measure (c := ENNReal.ofReal (2 * Real.pi) ^ 2)
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    rw [hpre] at hi_box
    have hcomp_eq : (fun x : Fin 2 → ℝ ↦
        torusBSpline 2 u (fun i ↦ (x i : AddCircle (2 * Real.pi))) *
          φ (fun i ↦ (x i : AddCircle (2 * Real.pi)))) =
        (fun p : ℝ × ℝ ↦ g2 p.1 p.2) ∘ MeasurableEquiv.finTwoArrow := funext fun x ↦ by
      simp only [Function.comp_apply, g2, MeasurableEquiv.finTwoArrow]
      have hvec : (fun i : Fin 2 ↦ (x i : AddCircle (2 * Real.pi))) =
          ![((x 0 : ℝ) : AddCircle (2 * Real.pi)), ((x 1 : ℝ) : AddCircle (2 * Real.pi))] := by
        ext i; fin_cases i <;> rfl
      rw [hvec]; rfl
    rw [hcomp_eq] at hi_box
    have h := (hmp_e.integrableOn_comp_preimage
      (MeasurableEquiv.finTwoArrow).measurableEmbedding).mp hi_box
    rwa [IntegrableOn, restrict_prod_eq] at h
  have houter_int : IntegrableOn (fun x ↦ ∫ y in B, g2 x y) B volume := hg2_int.integral_prod_left
  rw [hfold_1d _ houter_int]
  have hfold_inner : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
      (∫ y in B, g2 x y) + (∫ y in B, g2 (-x) y) =
        ∫ y in Set.Ioo (0 : ℝ) Real.pi,
          torusBSpline 2 u ![((x : ℝ) : AddCircle (2 * Real.pi)),
            ((y : ℝ) : AddCircle (2 * Real.pi))] * ψsum x y := by
    have hae_pos : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) Real.pi), IntegrableOn (g2 x) B volume :=
      ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_left (neg_nonpos.mpr Real.pi_pos.le)))
        hg2_int.prod_right_ae
    have hae_neg : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) Real.pi),
        IntegrableOn (g2 (-x)) B volume := by
      have h1 : ∀ᵐ t ∂volume.restrict (Set.Ioo (-Real.pi) 0), IntegrableOn (g2 t) B volume :=
        ae_restrict_of_ae_restrict_of_subset
          (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right Real.pi_pos.le))
          hg2_int.prod_right_ae
      rw [ae_restrict_iff' measurableSet_Ioo] at h1 ⊢
      filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h1]
        with x hx hxmem
      exact hx ⟨by linarith [hxmem.2], by linarith [hxmem.1]⟩
    filter_upwards [hae_pos, hae_neg] with x hx_pos hx_neg
    rw [hfold_1d _ hx_pos, hfold_1d _ hx_neg]
    have hsub_pos : Set.Ioc 0 Real.pi ⊆ B :=
      Set.Ioc_subset_Ioc_left (neg_nonpos.mpr Real.pi_pos.le)
    have hi_a : IntegrableOn (fun y ↦ g2 x y + g2 x (-y)) (Set.Ioo (0 : ℝ) Real.pi) volume := by
      have h1 := (hx_pos.mono_set hsub_pos).congr_set_ae Ioo_ae_eq_Ioc
      have h2 := (hx_pos.mono_set (Set.Ioc_subset_Ioc_right Real.pi_pos.le)).comp_neg
      have hset : -Set.Ioc (-Real.pi) 0 = Set.Ico 0 Real.pi := by
        ext t; simp only [Set.mem_neg, Set.mem_Ioc, Set.mem_Ico]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hset] at h2
      exact h1.add (h2.congr_set_ae Ioo_ae_eq_Ico)
    have hi_b : IntegrableOn (fun y ↦ g2 (-x) y + g2 (-x) (-y))
        (Set.Ioo (0 : ℝ) Real.pi) volume := by
      have h1 := (hx_neg.mono_set hsub_pos).congr_set_ae Ioo_ae_eq_Ioc
      have h2 := (hx_neg.mono_set (Set.Ioc_subset_Ioc_right Real.pi_pos.le)).comp_neg
      have hset : -Set.Ioc (-Real.pi) 0 = Set.Ico 0 Real.pi := by
        ext t; simp only [Set.mem_neg, Set.mem_Ioc, Set.mem_Ico]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hset] at h2
      exact h1.add (h2.congr_set_ae Ioo_ae_eq_Ico)
    rw [← integral_add hi_a hi_b]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    have hbs_sym (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
        torusBSpline 2 u ![((s₁ * x : ℝ) : AddCircle (2 * Real.pi)),
            ((s₂ * y : ℝ) : AddCircle (2 * Real.pi))] =
        torusBSpline 2 u ![((x : ℝ) : AddCircle (2 * Real.pi)),
            ((y : ℝ) : AddCircle (2 * Real.pi))] := by
      simp only [torusBSpline_succ]; congr 1; ext i; fin_cases i
      · rcases hs₁ with rfl | rfl <;> simp [cosCircle_coe]
      · rcases hs₂ with rfl | rfl <;> simp [cosCircle_coe]
    have h12 := hbs_sym 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have h21 := hbs_sym (-1) 1 (Or.inr rfl) (Or.inl rfl)
    have h22 := hbs_sym (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    simp only [one_mul, neg_one_mul] at h12 h21 h22
    dsimp only [g2, ψsum]
    rw [h12, h21, h22]; ring
  rw [integral_congr_ae hfold_inner]
  have hsplit_x (F : ℝ → ℝ) (hF : IntegrableOn F (Set.Ioo (0 : ℝ) Real.pi) volume) :
      ∫ t in Set.Ioo (0 : ℝ) Real.pi, F t =
        (∫ t in Set.Ioo (0 : ℝ) α, F t) + (∫ t in Set.Ioo α Real.pi, F t) := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) α) (Set.Ioc α Real.pi) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h1.2 h2.1
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      show Set.Ioc (0 : ℝ) Real.pi = Set.Ioc 0 α ∪ Set.Ioc α Real.pi from
        (Set.Ioc_union_Ioc_eq_Ioc hα0.le hαpi.le).symm,
      setIntegral_union hdisj measurableSet_Ioc
        ((hF.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Set.Ioc_subset_Ioc_right hαpi.le))
        ((hF.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Set.Ioc_subset_Ioc_left hα0.le)),
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hFxy_int : IntegrableOn (fun p : ℝ × ℝ ↦
      torusBSpline 2 u ![((p.1 : ℝ) : AddCircle (2 * Real.pi)),
        ((p.2 : ℝ) : AddCircle (2 * Real.pi))] * ψsum p.1 p.2)
      (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) Real.pi) volume := by
    have hcomp_sum : IntegrableOn (fun p : ℝ × ℝ ↦
        g2 p.1 p.2 + g2 p.1 (-p.2) + g2 (-p.1) p.2 + g2 (-p.1) (-p.2))
        (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) Real.pi) volume := by
      have hterm (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
          IntegrableOn (fun p : ℝ × ℝ ↦ g2 (s₁ * p.1) (s₂ * p.2))
            (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) Real.pi) volume := by
        let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (s₁ * p.1, s₂ * p.2)
        have hsub : T '' (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) Real.pi) ⊆ B ×ˢ B := by
          rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
          constructor
          · rcases hs₁ with rfl | rfl
            · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
            · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
          · rcases hs₂ with rfl | rfl
            · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
            · exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have hmpT : MeasurePreserving T volume volume := by
          have h1 : MeasurePreserving (fun t : ℝ ↦ s₁ * t) volume volume := by
            rcases hs₁ with rfl | rfl
            · rw [show (fun t : ℝ ↦ 1 * t) = id from funext one_mul]
              exact MeasurePreserving.id (volume : Measure ℝ)
            · rw [show (fun t : ℝ ↦ -1 * t) = Neg.neg from funext neg_one_mul]
              exact Measure.measurePreserving_neg (volume : Measure ℝ)
          have h2 : MeasurePreserving (fun t : ℝ ↦ s₂ * t) volume volume := by
            rcases hs₂ with rfl | rfl
            · rw [show (fun t : ℝ ↦ 1 * t) = id from funext one_mul]
              exact MeasurePreserving.id (volume : Measure ℝ)
            · rw [show (fun t : ℝ ↦ -1 * t) = Neg.neg from funext neg_one_mul]
              exact Measure.measurePreserving_neg (volume : Measure ℝ)
          exact h1.prod h2
        have hT_emb : MeasurableEmbedding T := by
          have he : T = (MeasurableEquiv.prodCongr
              (if s₁ = 1 then MeasurableEquiv.refl ℝ else MeasurableEquiv.neg ℝ)
              (if s₂ = 1 then MeasurableEquiv.refl ℝ else MeasurableEquiv.neg ℝ)) := by
            rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
              ext ⟨x, y⟩ <;> norm_num [T, MeasurableEquiv.prodCongr]
          rw [he]; exact MeasurableEquiv.measurableEmbedding _
        have hiB : IntegrableOn (fun p : ℝ × ℝ ↦ g2 p.1 p.2) (B ×ˢ B) volume := by
          rwa [IntegrableOn, restrict_prod_eq]
        have hi_img := hiB.mono_set hsub
        have hpre_sub : Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) Real.pi ⊆
            T ⁻¹' (T '' (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) Real.pi)) :=
          Set.subset_preimage_image T _
        exact ((hmpT.integrableOn_comp_preimage hT_emb).mpr hi_img).mono_set hpre_sub
      have h1 := hterm 1 1 (Or.inl rfl) (Or.inl rfl)
      have h2 := hterm 1 (-1) (Or.inl rfl) (Or.inr rfl)
      have h3 := hterm (-1) 1 (Or.inr rfl) (Or.inl rfl)
      have h4 := hterm (-1) (-1) (Or.inr rfl) (Or.inr rfl)
      simp only [one_mul, neg_one_mul] at h1 h2 h3 h4
      exact ((h1.add h2).add h3).add h4
    refine hcomp_sum.congr_fun (fun p _ ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
    have hbs_sym (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
        torusBSpline 2 u ![((s₁ * p.1 : ℝ) : AddCircle (2 * Real.pi)),
            ((s₂ * p.2 : ℝ) : AddCircle (2 * Real.pi))] =
        torusBSpline 2 u ![((p.1 : ℝ) : AddCircle (2 * Real.pi)),
            ((p.2 : ℝ) : AddCircle (2 * Real.pi))] := by
      simp only [torusBSpline_succ]; congr 1; ext i; fin_cases i
      · rcases hs₁ with rfl | rfl <;> simp [cosCircle_coe]
      · rcases hs₂ with rfl | rfl <;> simp [cosCircle_coe]
    have h12 := hbs_sym 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have h21 := hbs_sym (-1) 1 (Or.inr rfl) (Or.inl rfl)
    have h22 := hbs_sym (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    simp only [one_mul, neg_one_mul] at h12 h21 h22
    dsimp only [g2, ψsum]; rw [h12, h21, h22]; ring
  rw [IntegrableOn, restrict_prod_eq] at hFxy_int
  rw [hsplit_x _ hFxy_int.integral_prod_left]
  have hpart1 : (∫ x in Set.Ioo (0 : ℝ) α, ∫ y in Set.Ioo (0 : ℝ) Real.pi,
        torusBSpline 2 u ![((x : ℝ) : AddCircle (2 * Real.pi)),
          ((y : ℝ) : AddCircle (2 * Real.pi))] * ψsum x y) =
      ∫ x in Set.Ioo (0 : ℝ) α, ∫ y in Set.Ioo α Real.pi,
        (Real.cos x - Real.cos y)⁻¹ * ψsum x y := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo_right hαpi.le) hFxy_int.prod_right_ae)] with x hx_int hx
    rw [hsplit_x _ (hx_int hx)]
    have hzero : ∫ y in Set.Ioo (0 : ℝ) α,
        torusBSpline 2 u ![((x : ℝ) : AddCircle (2 * Real.pi)),
          ((y : ℝ) : AddCircle (2 * Real.pi))] * ψsum x y = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hcx : u < Real.cos x := hu_eq ▸ Real.strictAntiOn_cos ⟨hx.1.le, (hx.2.trans hαpi).le⟩
        ⟨hα0.le, hαpi.le⟩ hx.2
      have hcy : u < Real.cos y := hu_eq ▸ Real.strictAntiOn_cos ⟨hy.1.le, (hy.2.trans hαpi).le⟩
        ⟨hα0.le, hαpi.le⟩ hy.2
      have h0 : torusBSpline 2 u ![((x : ℝ) : AddCircle (2 * Real.pi)),
          ((y : ℝ) : AddCircle (2 * Real.pi))] = 0 := by
        rw [torusBSpline_succ]
        exact peanoBSpline_eq_zero_of_notMem_Icc le_rfl (a := min (Real.cos x) (Real.cos y))
          (b := max (Real.cos x) (Real.cos y))
          (fun i ↦ by fin_cases i <;> simp [cosCircle_coe]) (Or.inl (lt_min hcx hcy))
      rw [h0, zero_mul]
    rw [hzero, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hcx : u < Real.cos x := hu_eq ▸ Real.strictAntiOn_cos ⟨hx.1.le, (hx.2.trans hαpi).le⟩
      ⟨hα0.le, hαpi.le⟩ hx.2
    have hcy : Real.cos y < u := hu_eq ▸ Real.strictAntiOn_cos ⟨hα0.le, hαpi.le⟩
      ⟨(hα0.trans hy.1).le, hy.2.le⟩ hy.1
    rw [torusBSpline_succ, peanoBSpline_one_of_ne (by simp [cosCircle_coe]; linarith)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, cosCircle_coe,
      min_eq_right (hcy.trans hcx).le, max_eq_left (hcy.trans hcx).le, hcy.le, hcx, and_self,
      ↓reduceIte, abs_of_neg (sub_neg.mpr (hcy.trans hcx)), neg_sub]
  have hpart2 : (∫ x in Set.Ioo α Real.pi, ∫ y in Set.Ioo (0 : ℝ) Real.pi,
        torusBSpline 2 u ![((x : ℝ) : AddCircle (2 * Real.pi)),
          ((y : ℝ) : AddCircle (2 * Real.pi))] * ψsum x y) =
      ∫ y in Set.Ioo (0 : ℝ) α, ∫ x in Set.Ioo α Real.pi,
        (Real.cos y - Real.cos x)⁻¹ * ψsum x y := by
    have hinner : ∫ x in Set.Ioo α Real.pi, ∫ y in Set.Ioo (0 : ℝ) Real.pi,
          torusBSpline 2 u ![((x : ℝ) : AddCircle (2 * Real.pi)),
            ((y : ℝ) : AddCircle (2 * Real.pi))] * ψsum x y =
        ∫ x in Set.Ioo α Real.pi, ∫ y in Set.Ioo (0 : ℝ) α,
          (Real.cos y - Real.cos x)⁻¹ * ψsum x y := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrict_of_ae_restrict_of_subset
          (Set.Ioo_subset_Ioo_left hα0.le) hFxy_int.prod_right_ae)] with x hx_int hx
      rw [hsplit_x _ (hx_int hx)]
      have hzero : ∫ y in Set.Ioo α Real.pi,
          torusBSpline 2 u ![((x : ℝ) : AddCircle (2 * Real.pi)),
            ((y : ℝ) : AddCircle (2 * Real.pi))] * ψsum x y = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        have hcx : Real.cos x < u := hu_eq ▸ Real.strictAntiOn_cos ⟨hα0.le, hαpi.le⟩
          ⟨(hα0.trans hx.1).le, hx.2.le⟩ hx.1
        have hcy : Real.cos y < u := hu_eq ▸ Real.strictAntiOn_cos ⟨hα0.le, hαpi.le⟩
          ⟨(hα0.trans hy.1).le, hy.2.le⟩ hy.1
        have h0 : torusBSpline 2 u ![((x : ℝ) : AddCircle (2 * Real.pi)),
            ((y : ℝ) : AddCircle (2 * Real.pi))] = 0 := by
          rw [torusBSpline_succ]
          exact peanoBSpline_eq_zero_of_notMem_Icc le_rfl (a := min (Real.cos x) (Real.cos y))
            (b := max (Real.cos x) (Real.cos y))
            (fun i ↦ by fin_cases i <;> simp [cosCircle_coe]) (Or.inr (max_le hcx.le hcy.le))
        rw [h0, zero_mul]
      rw [hzero, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hcx : Real.cos x < u := hu_eq ▸ Real.strictAntiOn_cos ⟨hα0.le, hαpi.le⟩
        ⟨(hα0.trans hx.1).le, hx.2.le⟩ hx.1
      have hcy : u < Real.cos y := hu_eq ▸ Real.strictAntiOn_cos ⟨hy.1.le, (hy.2.trans hαpi).le⟩
        ⟨hα0.le, hαpi.le⟩ hy.2
      rw [torusBSpline_succ, peanoBSpline_one_of_ne (by simp [cosCircle_coe]; linarith)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, cosCircle_coe,
        min_eq_left (hcx.trans hcy).le, max_eq_right (hcx.trans hcy).le, hcx.le, hcy, and_self,
        ↓reduceIte, abs_of_pos (sub_pos.mpr (hcx.trans hcy))]
    rw [hinner]
    have hi_sub : Integrable (fun p : ℝ × ℝ ↦ (Real.cos p.2 - Real.cos p.1)⁻¹ * ψsum p.1 p.2)
        ((volume.restrict (Set.Ioo α Real.pi)).prod (volume.restrict (Set.Ioo (0 : ℝ) α))) := by
      have hsub : Set.Ioo α Real.pi ×ˢ Set.Ioo (0 : ℝ) α ⊆
          Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) Real.pi :=
        Set.prod_mono (Set.Ioo_subset_Ioo_left hα0.le) (Set.Ioo_subset_Ioo_right hαpi.le)
      rw [← restrict_prod_eq] at hFxy_int ⊢
      refine (IntegrableOn.mono_set hFxy_int hsub).congr_fun (fun p hp ↦ ?_)
        (measurableSet_Ioo.prod measurableSet_Ioo)
      have hcx : Real.cos p.1 < u := hu_eq ▸ Real.strictAntiOn_cos ⟨hα0.le, hαpi.le⟩
        ⟨(hα0.trans hp.1.1).le, hp.1.2.le⟩ hp.1.1
      have hcy : u < Real.cos p.2 := hu_eq ▸ Real.strictAntiOn_cos
        ⟨hp.2.1.le, (hp.2.2.trans hαpi).le⟩ ⟨hα0.le, hαpi.le⟩ hp.2.2
      dsimp only
      rw [torusBSpline_succ, peanoBSpline_one_of_ne (by simp [cosCircle_coe]; linarith)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, cosCircle_coe,
        min_eq_left (hcx.trans hcy).le, max_eq_right (hcx.trans hcy).le, hcx.le, hcy, and_self,
        ↓reduceIte, abs_of_pos (sub_pos.mpr (hcx.trans hcy))]
    exact MeasureTheory.integral_integral_swap hi_sub
  rw [hpart1, hpart2]

end Papers.arxiv_2208_02167

end
