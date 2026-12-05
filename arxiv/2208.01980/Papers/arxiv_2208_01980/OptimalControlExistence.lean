module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, Bishal Chhetri, D. K. K.
   Vamsi, Swapna Muthusamy, Vijay M. Bhagat, "A Comprehensive and Detailed Within-Host Modeling
   Study involving crucial Bio markers and Optimal Drug regimen for Lepra Type-I Reaction : A
   Deterministic Approach", arXiv:2208.01980, https://arxiv.org/abs/2208.01980. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01980.DrugRegimen
public import PaperLib.Optimization.Control.TrajectoryCompactness
public import PaperLib.Analysis.ODE.Caratheodory

import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Controlled State-Trajectory Well-Posedness, Positivity, and Uniform Bounds (`Sec 7.1 & 7.5`)

Carathéodory state-trajectory existence, uniqueness, orthant invariance, uniform box bounds, and
the burst-inhibition positivity sharpness counterexample for the MDT and delayed MDT plus
corticosteroid optimal control problems (`main.tex` Sections 7.1 and 7.5, L805–845, L1116–1156)
in Nayak et al. (`arXiv:2208.01980v1`).

## Main declarations

- `mdtStateBoxBound`, `mdtStateSolution_mem_nonnegOrthant`, `mdtStateSolution_mem_positiveOrthant`,
  `mdtStateSolution_uniform_bound`, `existsUnique_mdtStateSolution`: MDT state well-posedness and
  bounds under `(D₂_max 2) ^ 2 + D₃_max 1 ≤ α`.
- `steroidStateSolution_mem_nonnegOrthant`, `steroidStateSolution_mem_positiveOrthant`,
  `steroidStateSolution_uniform_bound`, `existsUnique_steroidStateSolution`: delayed MDT plus
  corticosteroid state well-posedness and bounds.
- `exists_mdtStateSolution_exit_nonnegOrthant_of_burst_violated`: sharpness counterexample showing
  nonnegative-orthant exit when `(D₂_max 2) ^ 2 + D₃_max 1 > α`.
-/

public section

namespace Papers.arxiv_2208_01980

open Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! ### Section 1: Analytic, Carathéodory, control-affine, and translation utilities -/

section Helpers

private lemma coord_abs_le_norm {x : EuclideanSpace ℝ (Fin 3)} (i : Fin 3) : |x i| ≤ ‖x‖ :=
  (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <| by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

private lemma norm_le_sum_abs_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ≤ |x 0| + |x 1| + |x 2| :=
  (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2),
      sq_abs (x 0), sq_abs (x 1), sq_abs (x 2)]

private lemma norm_le_sqrt_three_of_abs_le {x : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ i : Fin 3, |x i| ≤ R) : ‖x‖ ≤ Real.sqrt 3 * R :=
  (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h (i : Fin 3) : (x i) ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x i), hx i]
    linarith [h 0, h 1, h 2]

private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [min_eq_left hr.le]
    exact ((hasDerivAt_pow 2 r).congr_deriv (by ring)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le])
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [abs_zero] using
        (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ h0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin : |min h 0| ≤ |h| := by rcases le_total h 0 with h0 | h0 <;> simp [h0]
    calc |h|⁻¹ * (|min h 0| * |min h 0|) ≤ |h|⁻¹ * (|h| * |h|) := by gcongr
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le])

private lemma sq_min_zero_lipschitzOnWith {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (Real.toNNReal (2 * R)) (fun s : ℝ ↦ (min s 0) ^ 2) (Icc (-R) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hstep (x y : ℝ) : min x 0 - min y 0 ≤ |x - y| := by
    have : min x 0 ≤ min y 0 + |x - y| := by
      rw [min_add]; exact le_min ((min_le_left x 0).trans (by linarith [le_abs_self (x - y)]))
        ((min_le_right x 0).trans (by linarith [abs_nonneg (x - y)]))
    linarith
  have hma : |min a 0| ≤ R :=
    abs_le.mpr ⟨le_min (by linarith [ha.1]) (by linarith), (min_le_right a 0).trans hR⟩
  have hmb : |min b 0| ≤ R :=
    abs_le.mpr ⟨le_min (by linarith [hb.1]) (by linarith), (min_le_right b 0).trans hR⟩
  rw [show (min a 0) ^ 2 - (min b 0) ^ 2 = (min a 0 + min b 0) * (min a 0 - min b 0) by ring,
    abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith))
    (abs_le.mpr ⟨by linarith [hstep b a, abs_sub_comm a b], hstep a b⟩) (abs_nonneg _)
    (by positivity)

private lemma coord_ac {x : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ}
    (hx : AbsolutelyContinuousOnInterval x a b) (i : Fin 3) :
    AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).lipschitzWith.comp_absolutelyContinuousOnInterval
    hx

private lemma ac_exp_const_mul (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ Real.exp (c * t)) a b :=
  ((LipschitzWith.of_dist_le_mul (K := Real.toNNReal |c|) fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg _), ← mul_sub,
        abs_mul]).comp_absolutelyContinuousOnInterval
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
    fun _ _ ↦ Real.contDiff_exp.contDiffAt

private lemma ac_nonnegOrthant_of_inward
    {v : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T L R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hx_ac : AbsolutelyContinuousOnInterval x 0 T) (hx_bdd : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R)
    (hv_int : IntegrableOn (fun s ↦ v s (x s)) (Icc 0 T))
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, v s (x s))
    (hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 3))
    (hv_lip : ∀ t ∈ Icc 0 T, ∀ y z, ‖y‖ ≤ R → ‖z‖ ≤ R → ‖v t y - v t z‖ ≤ L * ‖y - z‖)
    (hv_inward : ∀ t ∈ Icc 0 T, ∀ y ∈ ODE.nonnegOrthant (Fin 3), ∀ i, y i = 0 → 0 ≤ v t y i) :
    ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 3) := by
  have hx_deriv :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hv_int).mpr hx_eq).2
  let E : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, (min (x t i) 0) ^ 2
  have hE_term (i : Fin 3) := (sq_min_zero_lipschitzOnWith hR).comp_absolutelyContinuousOnInterval
    (fun t ht ↦ by rw [uIcc_of_le hT] at ht; exact abs_le.mp ((coord_abs_le_norm i).trans
      (hx_bdd t ht))) (coord_ac hx_ac i)
  have hE_ac : AbsolutelyContinuousOnInterval E 0 T := by
    rw [show E = fun t ↦ ((min (x t 0) 0) ^ 2 + (min (x t 1) 0) ^ 2) + (min (x t 2) 0) ^ 2 by
      ext t; simp only [E, Fin.sum_univ_three]]
    exact ((hE_term 0).add (hE_term 1)).add (hE_term 2)
  let Ψ : ℝ → ℝ := fun t ↦ E t * Real.exp (-(2 * L) * t)
  have hΨ_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 T), deriv Ψ s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hx_deriv] with s hxs hs
    have hd_coord (i : Fin 3) : HasDerivAt (fun r ↦ x r i) (v s (x s) i) s := by
      change HasDerivAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i (v s (x s))) s
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s (hxs hs)
    have hdE : HasDerivAt E (2 * ∑ i : Fin 3, min (x s i) 0 * v s (x s) i) s := by
      simpa only [Finset.mul_sum, mul_assoc] using (HasDerivAt.fun_sum fun i _ ↦
        HasDerivAt.comp (h₂ := fun r : ℝ ↦ (min r 0) ^ 2) s
          (hasDerivAt_sq_min_zero (x s i)) (hd_coord i) :
        HasDerivAt E (∑ i : Fin 3, 2 * min (x s i) 0 * v s (x s) i) s)
    have hdExp := ((hasDerivAt_id' s).const_mul (-(2 * L))).exp.congr_deriv
      (by ring : Real.exp (-(2 * L) * s) * (-(2 * L) * 1) = -(2 * L) * Real.exp (-(2 * L) * s))
    change deriv Ψ s ≤ 0; rw [(hdE.fun_mul hdExp).deriv]
    let yPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ max (x s i) 0)
    have hyPos_norm : ‖yPos‖ ≤ R := ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_; change (max (x s i) 0) ^ 2 ≤ (x s i) ^ 2
      rcases le_total (x s i) 0 with h | h <;> simp [h, sq_nonneg]).trans (hx_bdd s hs)
    have hdiff (i : Fin 3) : (x s - yPos) i = min (x s i) 0 := by
      change x s i - max (x s i) 0 = min (x s i) 0
      rcases le_total (x s i) 0 with h | h <;> simp [h]
    have hnorm_sq : ‖x s - yPos‖ ^ 2 = E s := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiff i]
    have hsum_le : ∑ i : Fin 3, min (x s i) 0 * v s (x s) i ≤
        inner ℝ (x s - yPos) (v s (x s) - v s yPos) := by
      calc ∑ i : Fin 3, min (x s i) 0 * v s (x s) i
        _ ≤ ∑ i : Fin 3, min (x s i) 0 * (v s (x s) i - v s yPos i) :=
            Finset.sum_le_sum fun i _ ↦ by
              have hterm : min (x s i) 0 * v s yPos i ≤ 0 := by
                rcases lt_or_ge (x s i) 0 with hlt | hge
                · exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _)
                    (hv_inward s hs yPos (fun j ↦ le_max_right _ _) i (max_eq_right hlt.le))
                · rw [min_eq_right hge, zero_mul]
              linarith
        _ = inner ℝ (x s - yPos) (v s (x s) - v s yPos) := by
            rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
              rw [RCLike.inner_apply, conj_trivial, hdiff i, PiLp.sub_apply, mul_comm]
    have hcs : inner ℝ (x s - yPos) (v s (x s) - v s yPos) ≤ L * E s :=
      (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
        (hv_lip s hs (x s) yPos (hx_bdd s hs) hyPos_norm) (norm_nonneg _)).trans_eq
        (by rw [← hnorm_sq]; ring))
    rw [show (2 * ∑ i : Fin 3, min (x s i) 0 * v s (x s) i) * Real.exp (-(2 * L) * s) +
        E s * (-(2 * L) * Real.exp (-(2 * L) * s)) =
        (2 * ∑ i : Fin 3, min (x s i) 0 * v s (x s) i - 2 * L * E s) *
          Real.exp (-(2 * L) * s) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by linarith)) (Real.exp_nonneg _)
  intro t ht i
  have hΨ_t := (hE_ac.mul (ac_exp_const_mul (-(2 * L)) 0 T)).mono
    (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hint_le := intervalIntegral.integral_mono_ae_restrict ht.1 hΨ_t.intervalIntegrable_deriv
    intervalIntegrable_const
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hΨ_deriv)
  rw [intervalIntegral.integral_zero, hΨ_t.integral_deriv_eq_sub] at hint_le
  have hE0 : E 0 = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [min_eq_right (hx0 j)]
  have hEt_le : E t ≤ 0 := by
    have h1 : E t * Real.exp (-(2 * L) * t) ≤ 0 := by
      change E t * Real.exp (-(2 * L) * t) - E 0 * Real.exp (-(2 * L) * 0) ≤ 0 at hint_le
      rw [hE0, zero_mul, sub_zero] at hint_le; exact hint_le
    nlinarith [Real.exp_pos (-(2 * L) * t)]
  exact min_eq_right_iff.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ sq_nonneg _).mp (le_antisymm hEt_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    i (Finset.mem_univ i)))

private lemma pos_of_ac_lower_bound {y f : ℝ → ℝ} {T K : ℝ} (hT : 0 ≤ T)
    (hy_ac : AbsolutelyContinuousOnInterval y 0 T) (hf_int : IntegrableOn f (Icc 0 T))
    (hy_eq : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, f s)
    (hy0 : 0 < y 0) (hineq : ∀ t ∈ Icc 0 T, 0 ≤ f t + K * y t) :
    ∀ t ∈ Icc 0 T, 0 < y t := by
  have hy_deriv :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hf_int).mpr hy_eq).2
  let φ : ℝ → ℝ := fun t ↦ y t * Real.exp (K * t)
  have hφ_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ deriv φ s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_deriv] with s hys hs
    have hdExp := ((hasDerivAt_id' s).const_mul K).exp.congr_deriv
      (by ring : Real.exp (K * s) * (K * 1) = K * Real.exp (K * s))
    change 0 ≤ deriv φ s
    rw [((hys hs).fun_mul hdExp).deriv, show f s * Real.exp (K * s) +
      y s * (K * Real.exp (K * s)) = (f s + K * y s) * Real.exp (K * s) by ring]
    exact mul_nonneg (hineq s hs) (Real.exp_nonneg _)
  intro t ht
  have hφ_t := (hy_ac.mul (ac_exp_const_mul K 0 T)).mono
    (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hint_ge := intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const
    hφ_t.intervalIntegrable_deriv
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hφ_deriv)
  rw [intervalIntegral.integral_zero, hφ_t.integral_deriv_eq_sub] at hint_ge
  change 0 ≤ y t * Real.exp (K * t) - y 0 * Real.exp (K * 0) at hint_ge
  rw [mul_zero, Real.exp_zero, mul_one] at hint_ge
  exact pos_of_mul_pos_left (by linarith : 0 < y t * Real.exp (K * t)) (Real.exp_nonneg _)

private lemma qmp_add_Icc {a b c d t₀ : ℝ}
    (hmap : MapsTo (fun s : ℝ ↦ s + t₀) (Icc a b) (Icc c d)) :
    QuasiMeasurePreserving (fun s : ℝ ↦ s + t₀)
      (volume.restrict (Icc a b)) (volume.restrict (Icc c d)) := by
  have hm : Measurable (fun s : ℝ ↦ s + t₀) := measurable_id.add_const t₀
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA hzero ↦ ?_⟩
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA] at *
  exact measure_mono_null (t := (fun s : ℝ ↦ s + t₀) ⁻¹' (A ∩ Icc c d))
    (fun s (hs : s ∈ (fun s ↦ s + t₀) ⁻¹' A ∩ Icc a b) ↦ ⟨hs.1, hmap hs.2⟩)
    (((measurePreserving_add_right (volume : Measure ℝ) t₀).measure_preimage
      (hA.inter measurableSet_Icc).nullMeasurableSet).trans hzero)

private def IsBoxControlOn
    (D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)) (D₃_max : EuclideanSpace ℝ (Fin 2))
    (C_max T : ℝ) (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3))
    (D₃ : ℝ → EuclideanSpace ℝ (Fin 2)) (C : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable D₁ (volume.restrict (Icc 0 T)) ∧
    AEStronglyMeasurable D₂ (volume.restrict (Icc 0 T)) ∧
    AEStronglyMeasurable D₃ (volume.restrict (Icc 0 T)) ∧
    AEStronglyMeasurable C (volume.restrict (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, (∀ i, D₁ t i ∈ Icc 0 (D₁_max i)) ∧ (∀ i, D₂ t i ∈ Icc 0 (D₂_max i)) ∧
      (∀ j, D₃ t j ∈ Icc 0 (D₃_max j)) ∧ C t ∈ Icc 0 C_max

private lemma isBoxControlOn_of_mdt {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)}
    {D₃_max : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁ D₂ D₃) :
    IsBoxControlOn D₁_max D₂_max D₃_max 0 T D₁ D₂ D₃ (fun _ ↦ 0) :=
  let ⟨h1, h2, h3, h4⟩ := isAdmissibleMDTControl_iff.mp hD
  ⟨h1, h2, h3, aestronglyMeasurable_zero, fun t ht ↦
    ⟨(h4 t ht).1, (h4 t ht).2.1, (h4 t ht).2.2, ⟨le_rfl, le_rfl⟩⟩⟩

private lemma isBoxControlOn_of_steroid {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)}
    {D₃_max : EuclideanSpace ℝ (Fin 2)} {C_max τ T : ℝ} (hτ : 0 ≤ τ)
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ → ℝ}
    (hD : IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C) :
    IsBoxControlOn D₁_max D₂_max D₃_max C_max T
      (fun t ↦ D₁ (t - τ)) (fun t ↦ D₂ (t - τ)) (fun t ↦ D₃ (t - τ)) C := by
  rcases isAdmissibleSteroidMDTControl_iff.mp hD with ⟨h1, h2, h3, h4, h5, h6⟩
  have hq : QuasiMeasurePreserving (fun t : ℝ ↦ t - τ)
      (volume.restrict (Icc 0 T)) (volume.restrict (Icc (-τ) T)) := by
    simpa only [sub_eq_add_neg] using
      qmp_add_Icc (t₀ := -τ) fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨h1.comp_quasiMeasurePreserving hq, h2.comp_quasiMeasurePreserving hq,
    h3.comp_quasiMeasurePreserving hq, h4, fun t ht ↦ ?_⟩
  have hmem : t - τ ∈ Icc (-τ) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨(h5 _ hmem).1, (h5 _ hmem).2.1, (h5 _ hmem).2.2, h6 t ht⟩

private lemma steroidControlledField_zero_eq (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ 0 x =
      mdtControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x := by
  ext i; fin_cases i <;> simp

private noncomputable def affineField0 (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![ω - β * x 0 * x 2 - (γ + μ₁) * x 0,
      β * x 0 * x 2 - (δ + μ₁) * x 1,
      α * x 1 - (cytokineRemovalSum d + μ₂) * x 2]

private noncomputable def affineFieldK (k : Fin 9)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let e0 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e1 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let e2 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  match k with
  | 0 => (-x 0) • e0 | 1 => (-x 1) • e1 | 2 => (-x 2) • e2
  | 3 => (-x 0) • e0 | 4 => (-x 1) • e1 | 5 => (-x 1) • e2
  | 6 => (x 0) • e0  | 7 => (-x 1) • e2 | 8 => (x 0) • e0

private noncomputable def ctrlToAffine
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ) : Fin 9 → ℝ
  | 0 => d₁ 0 | 1 => d₁ 1 | 2 => (d₁ 2) ^ 2
  | 3 => d₂ 0 | 4 => d₂ 1 | 5 => (d₂ 2) ^ 2
  | 6 => d₃ 0 | 7 => d₃ 1 | 8 => c

private noncomputable def affineToD1 (u : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u 0, u 1, Real.sqrt (u 2)]

private noncomputable def affineToD2 (u : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u 3, u 4, Real.sqrt (u 5)]

private noncomputable def affineToD3 (u : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u 6, u 7]

private lemma continuous_affineField0 (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    Continuous (affineField0 ω β γ μ₁ δ α μ₂ d) := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hp (i : Fin 3) : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    (EuclideanSpace.proj i).continuous
  change Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ e ![ω - β * x 0 * x 2 - (γ + μ₁) * x 0,
    β * x 0 * x 2 - (δ + μ₁) * x 1, α * x 1 - (cytokineRemovalSum d + μ₂) * x 2])
  exact e.continuous.comp (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)

private lemma continuous_affineFieldK (k : Fin 9) : Continuous (affineFieldK k) := by
  have hn (i j : Fin 3) : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (-x i) • EuclideanSpace.single j (1 : ℝ)) :=
    (EuclideanSpace.proj i).continuous.neg.smul continuous_const
  have hp (i j : Fin 3) : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (x i) • EuclideanSpace.single j (1 : ℝ)) :=
    (EuclideanSpace.proj i).continuous.smul continuous_const
  fin_cases k <;> first | exact hn 0 0 | exact hn 1 1 | exact hn 2 2 | exact hn 1 2 | exact hp 0 0

private lemma norm_euclideanSingle_one (j : Fin 3) : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  fin_cases j <;> simp [PiLp.single_apply]

private lemma norm_affineFieldK_sub_le (k : Fin 9) (y z : EuclideanSpace ℝ (Fin 3)) :
    ‖affineFieldK k y - affineFieldK k z‖ ≤ ‖y - z‖ := by
  have hp (i j : Fin 3) :
      ‖y i • EuclideanSpace.single j (1 : ℝ) - z i • EuclideanSpace.single j (1 : ℝ)‖ ≤
        ‖y - z‖ := by
    rw [← sub_smul, norm_smul, norm_euclideanSingle_one, mul_one, Real.norm_eq_abs]
    simpa only [PiLp.sub_apply] using coord_abs_le_norm (x := y - z) i
  have hn (i j : Fin 3) :
      ‖(-y i) • EuclideanSpace.single j (1 : ℝ) - (-z i) • EuclideanSpace.single j (1 : ℝ)‖ ≤
        ‖y - z‖ := by
    simpa only [neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, norm_sub_rev] using hp i j
  fin_cases k <;> first | exact hn 0 0 | exact hn 1 1 | exact hn 2 2 | exact hn 1 2 | exact hp 0 0

private lemma steroidControlledField_eq_affine (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x =
      affineField0 ω β γ μ₁ δ α μ₂ d x +
        ∑ k : Fin 9, ctrlToAffine d₁ d₂ d₃ c k • affineFieldK k x := by
  ext i
  let p := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i
  change steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x i =
    p (affineField0 ω β γ μ₁ δ α μ₂ d x +
      ∑ k : Fin 9, ctrlToAffine d₁ d₂ d₃ c k • affineFieldK k x)
  rw [map_add, map_sum]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, map_smul,
    smul_eq_mul]
  fin_cases i <;> simp [p, affineField0, affineFieldK, ctrlToAffine] <;> ring

private lemma sum_ctrlToAffine (d₁ d₂ : EuclideanSpace ℝ (Fin 3))
    (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    ∑ k : Fin 9, ctrlToAffine d₁ d₂ d₃ c k =
      d₁ 0 + d₁ 1 + (d₁ 2) ^ 2 + d₂ 0 + d₂ 1 + (d₂ 2) ^ 2 + d₃ 0 + d₃ 1 + c := by
  simp [Fin.sum_univ_succ, ctrlToAffine]; ring

private lemma ctrlToAffine_aestronglyMeasurable {T : ℝ}
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ → ℝ}
    (hD₁ : AEStronglyMeasurable D₁ (volume.restrict (Icc 0 T)))
    (hD₂ : AEStronglyMeasurable D₂ (volume.restrict (Icc 0 T)))
    (hD₃ : AEStronglyMeasurable D₃ (volume.restrict (Icc 0 T)))
    (hC : AEStronglyMeasurable C (volume.restrict (Icc 0 T))) :
    AEStronglyMeasurable (fun s ↦ ctrlToAffine (D₁ s) (D₂ s) (D₃ s) (C s))
      (volume.restrict (Icc 0 T)) := by
  have p3 (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous
  have p2 (j : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).continuous
  have hk (k : Fin 9) : AEStronglyMeasurable (fun s ↦ ctrlToAffine (D₁ s) (D₂ s) (D₃ s) (C s) k)
      (volume.restrict (Icc 0 T)) := by
    fin_cases k <;> first
      | exact (p3 0).comp_aestronglyMeasurable hD₁ | exact (p3 1).comp_aestronglyMeasurable hD₁
      | exact ((p3 2).comp_aestronglyMeasurable hD₁).pow 2
      | exact (p3 0).comp_aestronglyMeasurable hD₂ | exact (p3 1).comp_aestronglyMeasurable hD₂
      | exact ((p3 2).comp_aestronglyMeasurable hD₂).pow 2
      | exact (p2 0).comp_aestronglyMeasurable hD₃ | exact (p2 1).comp_aestronglyMeasurable hD₃
      | exact hC
  rw [show (fun s ↦ ctrlToAffine (D₁ s) (D₂ s) (D₃ s) (C s)) = fun s ↦
      ∑ k : Fin 9, (ctrlToAffine (D₁ s) (D₂ s) (D₃ s) (C s) k) • Pi.single k (1 : ℝ) by
    ext s k; simp [Finset.sum_apply, Pi.single_apply]]
  exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hk k).smul aestronglyMeasurable_const

private lemma steroidControlledField_aestronglyMeasurable (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    {T : ℝ} {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hD₁ : AEStronglyMeasurable D₁ (volume.restrict (Icc 0 T)))
    (hD₂ : AEStronglyMeasurable D₂ (volume.restrict (Icc 0 T)))
    (hD₃ : AEStronglyMeasurable D₃ (volume.restrict (Icc 0 T)))
    (hC : AEStronglyMeasurable C (volume.restrict (Icc 0 T)))
    (hx : AEStronglyMeasurable x (volume.restrict (Icc 0 T))) :
    AEStronglyMeasurable
      (fun s ↦ steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s))
      (volume.restrict (Icc 0 T)) := by
  simp_rw [steroidControlledField_eq_affine]
  have hu := ctrlToAffine_aestronglyMeasurable hD₁ hD₂ hD₃ hC
  refine ((continuous_affineField0 ω β γ μ₁ δ α μ₂ d).comp_aestronglyMeasurable hx).add
    (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      ((continuous_apply k).comp_aestronglyMeasurable hu).smul
        ((continuous_affineFieldK k).comp_aestronglyMeasurable hx))

private noncomputable def steroidFieldLipBound (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)) (D₃_max : EuclideanSpace ℝ (Fin 2))
    (C_max R : ℝ) : ℝ :=
  (4 * |β| * R + |γ| + |μ₁| + D₁_max 0 + D₂_max 0 + D₃_max 0 + C_max) +
    (|δ| + |μ₁| + D₁_max 1 + D₂_max 1 + |α| + (D₂_max 2) ^ 2 + D₃_max 1) +
    (|cytokineRemovalSum d| + |μ₂| + (D₁_max 2) ^ 2)

private lemma steroidFieldLipBound_nonneg {β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {C_max R : ℝ} (hR : 0 ≤ R) (hD₁ : ∀ i, 0 ≤ D₁_max i)
    (hD₂ : ∀ i, 0 ≤ D₂_max i) (hD₃ : ∀ j, 0 ≤ D₃_max j) (hC : 0 ≤ C_max) :
    0 ≤ steroidFieldLipBound β γ μ₁ δ α μ₂ d D₁_max D₂_max D₃_max C_max R := by
  dsimp only [steroidFieldLipBound]
  have := hD₁ 0; have := hD₁ 1; have := hD₁ 2; have := hD₂ 0; have := hD₂ 1
  have := hD₃ 0; have := hD₃ 1; positivity

private lemma steroidControlledField_lipschitz_on_ball
    {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {C_max R : ℝ} (hR : 0 ≤ R)
    {d₁ d₂ : EuclideanSpace ℝ (Fin 3)} {d₃ : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hd₁ : ∀ i, d₁ i ∈ Icc 0 (D₁_max i)) (hd₂ : ∀ i, d₂ i ∈ Icc 0 (D₂_max i))
    (hd₃ : ∀ j, d₃ j ∈ Icc 0 (D₃_max j)) (hc : c ∈ Icc 0 C_max)
    {y z : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c y -
        steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c z‖ ≤
      steroidFieldLipBound β γ μ₁ δ α μ₂ d D₁_max D₂_max D₃_max C_max R * ‖y - z‖ := by
  simp_rw [steroidControlledField_eq_affine]
  set f0 := affineField0 ω β γ μ₁ δ α μ₂ d; set u := ctrlToAffine d₁ d₂ d₃ c
  have hΔ (i : Fin 3) : |y i - z i| ≤ ‖y - z‖ := by
    simpa only [PiLp.sub_apply] using coord_abs_le_norm (x := y - z) i
  have hprod : |y 0 * y 2 - z 0 * z 2| ≤ 2 * R * ‖y - z‖ := by
    rw [show y 0 * y 2 - z 0 * z 2 = (y 0 - z 0) * y 2 + z 0 * (y 2 - z 2) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul (hΔ 0) ((coord_abs_le_norm 2).trans hy) (abs_nonneg _) (norm_nonneg _),
      mul_le_mul ((coord_abs_le_norm 0).trans hz) (hΔ 2) (abs_nonneg _) hR]
  have hf0_bound : ‖f0 y - f0 z‖ ≤
      (4 * |β| * R + |γ| + |μ₁| + |δ| + |μ₁| + |α| + |cytokineRemovalSum d| + |μ₂|) *
        ‖y - z‖ := by
    have h0 : |(f0 y - f0 z) 0| ≤ (2 * |β| * R + |γ| + |μ₁|) * ‖y - z‖ := by
      rw [show (f0 y - f0 z) 0 = -(β * (y 0 * y 2 - z 0 * z 2)) - (γ + μ₁) * (y 0 - z 0) by
        simp [f0, affineField0]; ring]
      refine (abs_sub _ _).trans ?_; rw [abs_neg, abs_mul, abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left hprod (abs_nonneg β),
        mul_le_mul (abs_add_le γ μ₁) (hΔ 0) (abs_nonneg _) (by positivity)]
    have h1 : |(f0 y - f0 z) 1| ≤ (2 * |β| * R + |δ| + |μ₁|) * ‖y - z‖ := by
      rw [show (f0 y - f0 z) 1 = β * (y 0 * y 2 - z 0 * z 2) - (δ + μ₁) * (y 1 - z 1) by
        simp [f0, affineField0]; ring]
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left hprod (abs_nonneg β),
        mul_le_mul (abs_add_le δ μ₁) (hΔ 1) (abs_nonneg _) (by positivity)]
    have h2 : |(f0 y - f0 z) 2| ≤ (|α| + |cytokineRemovalSum d| + |μ₂|) * ‖y - z‖ := by
      rw [show (f0 y - f0 z) 2 =
          α * (y 1 - z 1) - (cytokineRemovalSum d + μ₂) * (y 2 - z 2) by
        simp [f0, affineField0]; ring]
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hΔ 1) (abs_nonneg α),
        mul_le_mul (abs_add_le (cytokineRemovalSum d) μ₂) (hΔ 2) (abs_nonneg _) (by positivity)]
    exact (norm_le_sum_abs_fin3 (f0 y - f0 z)).trans (by linarith)
  have hu_nn (k : Fin 9) : 0 ≤ u k := by
    fin_cases k <;> simp [u, ctrlToAffine, (hd₁ _).1, (hd₂ _).1, (hd₃ _).1, hc.1]
  have hu_sum : ∑ k : Fin 9, u k ≤
      D₁_max 0 + D₁_max 1 + (D₁_max 2) ^ 2 + D₂_max 0 + D₂_max 1 + (D₂_max 2) ^ 2 +
        D₃_max 0 + D₃_max 1 + C_max := by
    dsimp only [u]; rw [sum_ctrlToAffine]
    nlinarith [(hd₁ 2).1, (hd₁ 2).2, (hd₂ 2).1, (hd₂ 2).2, (hd₁ 0).2, (hd₁ 1).2, (hd₂ 0).2,
      (hd₂ 1).2, (hd₃ 0).2, (hd₃ 1).2, hc.2]
  have hsum_bound : ‖∑ k : Fin 9, u k • (affineFieldK k y - affineFieldK k z)‖ ≤
      (∑ k : Fin 9, u k) * ‖y - z‖ :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hu_nn k)]
      exact mul_le_mul_of_nonneg_left (norm_affineFieldK_sub_le k y z) (hu_nn k)).trans_eq
      (Finset.sum_mul _ _ _).symm
  rw [show (f0 y + ∑ k : Fin 9, u k • affineFieldK k y) -
      (f0 z + ∑ k : Fin 9, u k • affineFieldK k z) =
      (f0 y - f0 z) + ∑ k : Fin 9, u k • (affineFieldK k y - affineFieldK k z) by
    simp only [smul_sub, Finset.sum_sub_distrib]; abel]
  have htot := (norm_add_le _ _).trans (add_le_add hf0_bound hsum_bound)
  have hmul := mul_le_mul_of_nonneg_right hu_sum (norm_nonneg (y - z))
  dsimp only [steroidFieldLipBound]; linarith

private lemma steroidControlledField_norm_bound
    {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {C_max R : ℝ} (hR : 0 ≤ R)
    {d₁ d₂ : EuclideanSpace ℝ (Fin 3)} {d₃ : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hd₁ : ∀ i, d₁ i ∈ Icc 0 (D₁_max i)) (hd₂ : ∀ i, d₂ i ∈ Icc 0 (D₂_max i))
    (hd₃ : ∀ j, d₃ j ∈ Icc 0 (D₃_max j)) (hc : c ∈ Icc 0 C_max)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ R) :
    ‖steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c y‖ ≤
      |ω| + steroidFieldLipBound β γ μ₁ δ α μ₂ d D₁_max D₂_max D₃_max C_max R * R := by
  set F := steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c
  have h0 : ‖F 0‖ = |ω| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    simp [F, steroidControlledField_apply_zero, steroidControlledField_apply_one,
      steroidControlledField_apply_two]
  have hdiff := steroidControlledField_lipschitz_on_ball (ω := ω) (β := β) (γ := γ) (μ₁ := μ₁)
    (δ := δ) (α := α) (μ₂ := μ₂) (d := d) hR hd₁ hd₂ hd₃ hc hy (by rw [norm_zero]; exact hR)
  rw [sub_zero] at hdiff
  have hnn := steroidFieldLipBound_nonneg (β := β) (γ := γ) (μ₁ := μ₁) (δ := δ) (α := α)
    (μ₂ := μ₂) (d := d) hR (fun i ↦ (hd₁ i).1.trans (hd₁ i).2)
    (fun i ↦ (hd₂ i).1.trans (hd₂ i).2) (fun j ↦ (hd₃ j).1.trans (hd₃ j).2) (hc.1.trans hc.2)
  have htri : ‖F y‖ ≤ ‖F y - F 0‖ + ‖F 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (F y - F 0) (F 0)
  rw [h0] at htri
  exact (htri.trans (add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left hy hnn)) le_rfl)).trans_eq
    (add_comm _ _)

end Helpers

/-! ### Section 2: Controlled state well-posedness, positivity, and uniform box bounds -/

section StateWellPosedness

/-- Explicit uniform componentwise state bound on $[0, T]$ for MDT and steroid-MDT trajectories:
$R_{\mathrm{box}} = \max\{R_{SI}, B_0 + \alpha R_{SI} T\}$ where
$R_{SI} = (S_0 + I_0 + \omega T) e^{(D_{31,\max} + C_{\max}) T}$. -/
noncomputable def mdtStateBoxBound (ω α d₃₁_max c_max T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let rSI := (x₀ 0 + x₀ 1 + ω * T) * Real.exp ((d₃₁_max + c_max) * T)
  max rSI (x₀ 2 + α * rSI * T)

theorem mdtStateBoxBound_def (ω α d₃₁_max c_max T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    mdtStateBoxBound ω α d₃₁_max c_max T x₀ =
      max ((x₀ 0 + x₀ 1 + ω * T) * Real.exp ((d₃₁_max + c_max) * T))
        (x₀ 2 + α * ((x₀ 0 + x₀ 1 + ω * T) * Real.exp ((d₃₁_max + c_max) * T)) * T) := by rfl

private lemma mdtStateBoxBound_nonneg {ω α d₃₁_max c_max T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hω : 0 ≤ ω) (hT : 0 ≤ T)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) :
    0 ≤ mdtStateBoxBound ω α d₃₁_max c_max T x₀ :=
  le_max_of_le_left (mul_nonneg (add_nonneg (add_nonneg (hx₀ 0) (hx₀ 1)) (mul_nonneg hω hT))
    (Real.exp_nonneg _))

private lemma boxControl_integrableOn {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {C_max T R : ℝ} (hR : 0 ≤ R)
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hctrl : IsBoxControlOn D₁_max D₂_max D₃_max C_max T D₁ D₂ D₃ C)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx_bdd : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) :
    IntegrableOn
      (fun s ↦ steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s))
      (Icc 0 T) := by
  have hv_meas := steroidControlledField_aestronglyMeasurable ω β γ μ₁ δ α μ₂ d
    hctrl.1 hctrl.2.1 hctrl.2.2.1 hctrl.2.2.2.1 (hx_cont.aestronglyMeasurable measurableSet_Icc)
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
    (C := |ω| + steroidFieldLipBound β γ μ₁ δ α μ₂ d D₁_max D₂_max D₃_max C_max R * R)).mono'
    hv_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hc := hctrl.2.2.2.2 s hs
  exact steroidControlledField_norm_bound hR hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 (hx_bdd s hs)

private lemma boxControl_mem_nonnegOrthant {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)}
    {D₃_max : EuclideanSpace ℝ (Fin 2)} {C_max T : ℝ}
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hT : 0 ≤ T) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hctrl : IsBoxControlOn D₁_max D₂_max D₃_max C_max T D₁ D₂ D₃ C)
    (hx_ac : AbsolutelyContinuousOnInterval x 0 T)
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t,
      steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s)) :
    ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 3) := by
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    have h := hx_ac.continuousOn'; rwa [uIcc_of_le hT] at h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  set R := max M 0; have hR : 0 ≤ R := le_max_right M 0
  have hx_bdd : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R := fun t ht ↦ (hM t ht).trans (le_max_left M 0)
  have hv_int := boxControl_integrableOn (ω := ω) (β := β) (γ := γ) (μ₁ := μ₁) (δ := δ) (α := α)
    (μ₂ := μ₂) (d := d) hR hctrl hx_cont hx_bdd
  have hx_0 : x 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx_eq 0 (left_mem_Icc.mpr hT)
  rcases eq_or_lt_of_le hT with rfl | _
  · intro t ht; rw [le_antisymm ht.2 ht.1, hx_0]; exact hx₀
  refine ac_nonnegOrthant_of_inward (L := steroidFieldLipBound β γ μ₁ δ α μ₂ d
      D₁_max D₂_max D₃_max C_max R) hT hR hx_ac hx_bdd hv_int
    (fun t ht ↦ by rw [hx_0]; exact hx_eq t ht) (hx_0 ▸ hx₀)
    (fun t ht y z hy hz ↦ let hc := hctrl.2.2.2.2 t ht
      steroidControlledField_lipschitz_on_ball (ω := ω) (β := β) (γ := γ) (μ₁ := μ₁)
        (δ := δ) (α := α) (μ₂ := μ₂) (d := d) hR hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hy hz)
    (fun t ht y hy i hyi ↦ ?_)
  have hc := hctrl.2.2.2.2 t ht
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · simp [steroidControlledField_apply_zero, hyi, hω]
  · simp only [steroidControlledField_apply_one, hyi, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg hβ (hy 0)) (hy 2)
  · simp only [steroidControlledField_apply_two, hyi, mul_zero, sub_zero]
    have hsq2 : (D₂ t 2) ^ 2 ≤ (D₂_max 2) ^ 2 := by nlinarith [(hc.2.1 2).1, (hc.2.1 2).2]
    exact mul_nonneg (by linarith [hburst, (hc.2.2.1 1).2]) (hy 1)

private lemma clampCube_nonneg_le {R : ℝ} (hR : 0 ≤ R) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 3)) (i : Fin 3) :
    0 ≤ ODE.clampCube hR x i ∧ ODE.clampCube hR x i ≤ x i := by
  refine ⟨(ODE.clampCube_mem_boxCube hR x i).1, ?_⟩; rw [ODE.clampCube_apply]
  by_cases hxi : x i ≤ R
  · rw [Set.projIcc_of_mem hR ⟨hx i, hxi⟩]
  · rw [Set.projIcc_of_right_le hR (le_of_not_ge hxi)]; exact le_of_not_ge hxi

private lemma boxControl_si_bound_from_z {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)}
    {D₃_max : EuclideanSpace ℝ (Fin 2)} {C_max T : ℝ}
    (hω : 0 ≤ ω) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ₂ : 0 ≤ μ₂)
    (hd : ∀ k, 0 ≤ d k) (hT : 0 ≤ T) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : ℝ → ℝ} {x z : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hctrl : IsBoxControlOn D₁_max D₂_max D₃_max C_max T D₁ D₂ D₃ C)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx_nn : ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 3))
    (hz_le : ∀ t ∈ Icc 0 T, ∀ i : Fin 3, 0 ≤ z t i ∧ z t i ≤ x t i)
    (hz_int : IntegrableOn
      (fun s ↦ steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (z s))
      (Icc 0 T))
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t,
      steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (z s)) :
    ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin 3) 0 (mdtStateBoxBound ω α (D₃_max 0) C_max T x₀) := by
  let rSI : ℝ := (x₀ 0 + x₀ 1 + ω * T) * Real.exp ((D₃_max 0 + C_max) * T)
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
    steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (z s)
  have hmem0 := hctrl.2.2.2.2 0 (left_mem_Icc.mpr hT)
  have hD30_nn : 0 ≤ D₃_max 0 := (hmem0.2.2.1 0).1.trans (hmem0.2.2.1 0).2
  have hC_nn : 0 ≤ C_max := hmem0.2.2.2.1.trans hmem0.2.2.2.2
  let proj (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hg_coord (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 T) :
      x t i = x₀ i + ∫ s in (0 : ℝ)..t, g s i := by
    change (proj i) (x t) = (proj i) x₀ + ∫ s in (0 : ℝ)..t, (proj i) (g s)
    rw [hx_eq t ht, map_add, (proj i).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hz_int.mono_set (Icc_subset_Icc_right ht.2)))]
  have hii_k (k : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s ↦ g s k) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (IntegrableOn.mono_set ((proj k).integrable_comp hz_int) (Icc_subset_Icc_right ht.2))
  have hx01_cont : ContinuousOn (fun s ↦ x s 0 + x s 1) (Icc 0 T) :=
    ((proj 0).continuous.comp_continuousOn hx_cont).add
      ((proj 1).continuous.comp_continuousOn hx_cont)
  have hSI_gr : ∀ t ∈ Icc 0 T, x t 0 + x t 1 ≤ (x₀ 0 + x₀ 1 + ω * T) +
      ∫ s in (0 : ℝ)..t, (D₃_max 0 + C_max) * (x s 0 + x s 1) := fun t ht ↦ by
    have hi_rhs : IntervalIntegrable (fun s ↦ ω + (D₃_max 0 + C_max) * (x s 0 + x s 1))
        volume 0 t := ((continuousOn_const.add (continuousOn_const.mul hx01_cont)).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hle_pt : ∀ s ∈ Icc 0 t, g s 0 + g s 1 ≤ ω + (D₃_max 0 + C_max) * (x s 0 + x s 1) :=
      fun s hs ↦ by
        have hsT := Icc_subset_Icc_right ht.2 hs; have hc := hctrl.2.2.2.2 s hsT
        have hz0 := (hz_le s hsT 0).1; have hz1 := (hz_le s hsT 1).1
        dsimp only [g]; rw [steroidControlledField_apply_zero, steroidControlledField_apply_one]
        have hneg0 : 0 ≤ (γ + μ₁ + D₁ s 0 + D₂ s 0) * z s 0 :=
          mul_nonneg (by linarith [(hc.1 0).1, (hc.2.1 0).1]) hz0
        have hneg1 : 0 ≤ (δ + μ₁ + D₁ s 1 + D₂ s 1) * z s 1 :=
          mul_nonneg (by linarith [(hc.1 1).1, (hc.2.1 1).1]) hz1
        have hpos : (D₃ s 0 + C s) * z s 0 ≤ (D₃_max 0 + C_max) * (x s 0 + x s 1) :=
          mul_le_mul (add_le_add (hc.2.2.1 0).2 hc.2.2.2.2)
            (by linarith [(hz_le s hsT 0).2, hx_nn s hsT 1]) hz0 (add_nonneg hD30_nn hC_nn)
        linarith
    have hint_le := intervalIntegral.integral_mono_on ht.1
      ((hii_k 0 ht).add (hii_k 1 ht)) hi_rhs hle_pt
    have hx01_i : IntervalIntegrable (fun s ↦ (D₃_max 0 + C_max) * (x s 0 + x s 1)) volume 0 t :=
      ((continuousOn_const.mul hx01_cont).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    rw [intervalIntegral.integral_add intervalIntegrable_const hx01_i,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t ω] at hint_le
    have hwt : ω * t ≤ ω * T := mul_le_mul_of_nonneg_left ht.2 hω
    rw [hg_coord 0 ht, hg_coord 1 ht, add_add_add_comm,
      ← intervalIntegral.integral_add (hii_k 0 ht) (hii_k 1 ht)]; linarith
  have hSI_exp := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hx01_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ add_nonneg hD30_nn hC_nn) hSI_gr
  have hSI_le : ∀ t ∈ Icc 0 T, x t 0 + x t 1 ≤ rSI := fun t ht ↦ by
    have hbase := hSI_exp t ht
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t _] at hbase
    exact hbase.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ht.2 (add_nonneg hD30_nn hC_nn))) (add_nonneg (add_nonneg (hx₀ 0) (hx₀ 1))
      (mul_nonneg hω hT)))
  intro t ht i; refine ⟨hx_nn t ht i, ?_⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · exact le_trans (by linarith [hx_nn t ht 1, hSI_le t ht]) (le_max_left _ _)
  · exact le_trans (by linarith [hx_nn t ht 0, hSI_le t ht]) (le_max_left _ _)
  · have hpt2 : ∀ s ∈ Icc 0 t, g s 2 ≤ α * rSI := fun s hs ↦ by
      have hsT := Icc_subset_Icc_right ht.2 hs; have hc := hctrl.2.2.2.2 s hsT
      have hz1 := (hz_le s hsT 1).1; have hz2 := (hz_le s hsT 2).1
      dsimp only [g]; rw [steroidControlledField_apply_two]
      have hy_nn := cytokineRemovalSum_nonneg hd
      have hrem : 0 ≤ cytokineRemovalSum d * z s 2 + μ₂ * z s 2 + (D₁ s 2) ^ 2 * z s 2 := by
        positivity
      have h1 : (α - (D₂ s 2) ^ 2 - D₃ s 1) * z s 1 ≤ α * rSI :=
        mul_le_mul (by linarith [sq_nonneg (D₂ s 2), (hc.2.2.1 1).1])
          (by linarith [hSI_le s hsT, (hz_le s hsT 1).2, hx_nn s hsT 0]) hz1 hα
      linarith
    have hint2 := intervalIntegral.integral_mono_on ht.1 (hii_k 2 ht)
      intervalIntegrable_const hpt2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint2
    have hαrSI : 0 ≤ α * rSI := mul_nonneg hα (mul_nonneg
      (add_nonneg (add_nonneg (hx₀ 0) (hx₀ 1)) (mul_nonneg hω hT)) (Real.exp_nonneg _))
    have ht_le : t * (α * rSI) ≤ α * rSI * T := by
      rw [mul_comm t]; exact mul_le_mul_of_nonneg_left ht.2 hαrSI
    exact (by linarith [hg_coord 2 ht, hint2, ht_le] : x t 2 ≤ x₀ 2 + α * rSI * T).trans
      (le_max_right _ _)

private lemma boxControl_uniform_bound {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {C_max T : ℝ} {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k) (hT : 0 ≤ T) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hctrl : IsBoxControlOn D₁_max D₂_max D₃_max C_max T D₁ D₂ D₃ C)
    (hx_ac : AbsolutelyContinuousOnInterval x 0 T)
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t,
      steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s)) :
    ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin 3) 0 (mdtStateBoxBound ω α (D₃_max 0) C_max T x₀) := by
  have hx_nn := boxControl_mem_nonnegOrthant hω hβ hT hx₀ hburst hctrl hx_ac hx_eq
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    have h := hx_ac.continuousOn'; rwa [uIcc_of_le hT] at h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  have hx_int := boxControl_integrableOn (ω := ω) (β := β) (γ := γ) (μ₁ := μ₁) (δ := δ) (α := α)
    (μ₂ := μ₂) (d := d) (le_max_right M 0) hctrl hx_cont
    (fun t ht ↦ (hM t ht).trans (le_max_left M 0))
  exact boxControl_si_bound_from_z hω hγ hμ₁ hδ hα hμ₂ hd hT hx₀ hctrl hx_cont hx_nn
    (fun t ht i ↦ ⟨hx_nn t ht i, le_rfl⟩) hx_int hx_eq

private lemma existsUnique_boxControl_sol {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)}
    {D₃_max : EuclideanSpace ℝ (Fin 2)} {C_max T : ℝ}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k) (hT : 0 ≤ T) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ → ℝ}
    (hctrl : IsBoxControlOn D₁_max D₂_max D₃_max C_max T D₁ D₂ D₃ C) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      AbsolutelyContinuousOnInterval x 0 T ∧
      (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t,
        steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        AbsolutelyContinuousOnInterval y 0 T →
        (∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t,
          steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (y s)) →
        EqOn y x (Icc 0 T) := by
  set R_box := mdtStateBoxBound ω α (D₃_max 0) C_max T x₀
  have hR_box : 0 ≤ R_box := mdtStateBoxBound_nonneg hω hT hx₀
  set R_norm := Real.sqrt 3 * R_box; have hR_norm : 0 ≤ R_norm := by positivity
  set L := steroidFieldLipBound β γ μ₁ δ α μ₂ d D₁_max D₂_max D₃_max C_max R_norm
  have hmem0 := hctrl.2.2.2.2 0 (left_mem_Icc.mpr hT)
  have hL : 0 ≤ L := steroidFieldLipBound_nonneg hR_norm
    (fun i ↦ (hmem0.1 i).1.trans (hmem0.1 i).2) (fun i ↦ (hmem0.2.1 i).1.trans (hmem0.2.1 i).2)
    (fun j ↦ (hmem0.2.2.1 j).1.trans (hmem0.2.2.1 j).2) (hmem0.2.2.2.1.trans hmem0.2.2.2.2)
  let vClamp : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s y ↦
    steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (ODE.clampCube hR_box y)
  have hclamp_norm (y : EuclideanSpace ℝ (Fin 3)) : ‖ODE.clampCube hR_box y‖ ≤ R_norm :=
    norm_le_sqrt_three_of_abs_le hR_box fun i ↦ by
      have hc := ODE.clampCube_mem_boxCube hR_box y i; rw [abs_of_nonneg hc.1]; exact hc.2
  have hv_step {s : ℝ} (hs : s ∈ Icc 0 T) (y z : EuclideanSpace ℝ (Fin 3)) :
      ‖vClamp s y - vClamp s z‖ ≤ L * ‖y - z‖ := by
    have hc := hctrl.2.2.2.2 s hs
    have hlip := steroidControlledField_lipschitz_on_ball (ω := ω) (β := β) (γ := γ) (μ₁ := μ₁)
      (δ := δ) (α := α) (μ₂ := μ₂) (d := d) hR_norm hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      (hclamp_norm y) (hclamp_norm z)
    have hcl : ‖ODE.clampCube hR_box y - ODE.clampCube hR_box z‖ ≤ ‖y - z‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
        (ODE.lipschitzWith_one_clampCube hR_box).dist_le_mul y z
    exact hlip.trans (mul_le_mul_of_nonneg_left hcl hL)
  have hv_meas_c (y : EuclideanSpace ℝ (Fin 3)) := steroidControlledField_aestronglyMeasurable
    ω β γ μ₁ δ α μ₂ d hctrl.1 hctrl.2.1 hctrl.2.2.1 hctrl.2.2.2.1
    (x := fun _ ↦ ODE.clampCube hR_box y) aestronglyMeasurable_const
  have hv_lip : ODE.IsCaratheodoryLipschitzOn vClamp 0 T (fun _ ↦ L) := by
    refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hL, hv_meas_c, ?_, ?_⟩
    · refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := |ω| + L * R_norm)).mono'
        (hv_meas_c 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hc := hctrl.2.2.2.2 s hs
      exact steroidControlledField_norm_bound hR_norm hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 (hclamp_norm 0)
    · rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun s hs y z ↦ hv_step hs y z
  let x := hv_lip.forwardSol x₀; have hx_cont := hv_lip.continuousOn_forwardSol x₀
  have hx_ac := hv_lip.absolutelyContinuousOnInterval_forwardSol x₀
  have hx_eq := hv_lip.forwardSol_eq_add_intervalIntegral x₀
  have hx0 : x 0 = x₀ := hv_lip.forwardSol_initial x₀
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  have hx_nn : ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 3) := by
    refine ac_nonnegOrthant_of_inward (L := L) hT (le_max_right Mx 0) hx_ac
      (fun t ht ↦ (hMx t ht).trans (le_max_left _ _)) (hv_lip.integrableOn_comp hx_cont)
      (fun t ht ↦ by rw [hx0]; exact hx_eq t ht) (hx0 ▸ hx₀) (fun t ht y z _ _ ↦ hv_step ht y z)
      (fun t ht y hy i hyi ↦ ?_)
    have hc := hctrl.2.2.2.2 t ht; have hcm := ODE.clampCube_mem_boxCube hR_box y
    have hci0 := ODE.clampCube_apply_eq_left_of_le hR_box hyi.le
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · dsimp only [vClamp]; rw [steroidControlledField_apply_zero, hci0]; linarith
    · dsimp only [vClamp]; rw [steroidControlledField_apply_one, hci0]
      simp only [mul_zero, sub_zero]; exact mul_nonneg (mul_nonneg hβ (hcm 0).1) (hcm 2).1
    · dsimp only [vClamp]; rw [steroidControlledField_apply_two, hci0]
      simp only [mul_zero, sub_zero]
      have hsq2 : (D₂ t 2) ^ 2 ≤ (D₂_max 2) ^ 2 := by nlinarith [(hc.2.1 2).1, (hc.2.1 2).2]
      exact mul_nonneg (by linarith [hburst, (hc.2.2.1 1).2]) (hcm 1).1
  have hx_box := boxControl_si_bound_from_z hω hγ hμ₁ hδ hα hμ₂ hd hT hx₀ hctrl hx_cont
    hx_nn (fun t ht i ↦ clampCube_nonneg_le hR_box (hx_nn t ht) i)
    (hv_lip.integrableOn_comp hx_cont) hx_eq
  refine ⟨x, hx_ac, fun t ht ↦ ?_, fun y hy_ac hy_eq ↦ ?_⟩
  · dsimp only [x]; rw [hx_eq t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    dsimp only [vClamp]; rw [ODE.clampCube_eq_self hR_box (hx_box s (Icc_subset_Icc_right ht.2 hs))]
  · have hy_cont : ContinuousOn y (Icc 0 T) := by
      have h := hy_ac.continuousOn'; rwa [uIcc_of_le hT] at h
    have hy_box := boxControl_uniform_bound hω hβ hγ hμ₁ hδ hα hμ₂ hd hT hx₀ hburst hctrl
      hy_ac hy_eq
    refine hv_lip.eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont fun t ht ↦ ?_
    rw [hy_eq t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    dsimp only [vClamp]; rw [ODE.clampCube_eq_self hR_box (hy_box s (Icc_subset_Icc_right ht.2 hs))]

private lemma boxControl_mem_positiveOrthant {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)}
    {D₃_max : EuclideanSpace ℝ (Fin 2)} {C_max T : ℝ}
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hT : 0 ≤ T) (hx₀ : x₀ ∈ positiveOrthant)
    (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hctrl : IsBoxControlOn D₁_max D₂_max D₃_max C_max T D₁ D₂ D₃ C)
    (hx_ac : AbsolutelyContinuousOnInterval x 0 T)
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t,
      steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s)) :
    ∀ t ∈ Icc 0 T, x t ∈ positiveOrthant := by
  have hx_nn := boxControl_mem_nonnegOrthant hω hβ hT (positiveOrthant_subset_nonnegOrthant hx₀)
    hburst hctrl hx_ac hx_eq
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    have h := hx_ac.continuousOn'; rwa [uIcc_of_le hT] at h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  set R := max M 0
  have hx_bdd : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R := fun t ht ↦ (hM t ht).trans (le_max_left M 0)
  have hg_int := boxControl_integrableOn (ω := ω) (β := β) (γ := γ) (μ₁ := μ₁) (δ := δ) (α := α)
    (μ₂ := μ₂) (d := d) (le_max_right M 0) hctrl hx_cont hx_bdd
  have hx_0 : x 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx_eq 0 (left_mem_Icc.mpr hT)
  let proj (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcoord (i : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 T) : x t i = x 0 i + ∫ s in (0 : ℝ)..t,
      steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s) i := by
    change (proj i) (x t) = (proj i) (x 0) + ∫ s in (0 : ℝ)..t, (proj i) _
    rw [hx_eq t ht, hx_0, map_add, (proj i).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hg_int.mono_set (Icc_subset_Icc_right ht.2)))]
  have hx₀_pos := mem_positiveOrthant_iff.mp hx₀
  intro t ht; rw [mem_positiveOrthant_iff]; intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · refine pos_of_ac_lower_bound (K := |β| * R + |γ| + |μ₁| + D₁_max 0 + D₂_max 0)
      hT (coord_ac hx_ac 0) ((proj 0).integrable_comp hg_int)
      (hcoord 0) (hx_0 ▸ hx₀_pos 0) (fun s hs ↦ ?_) t ht
    have hc := hctrl.2.2.2.2 s hs
    have hneg : β * x s 2 ≤ |β| * R := (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((coord_abs_le_norm 2).trans (hx_bdd s hs))
        (abs_nonneg _)
    change 0 ≤ steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s) 0 +
      (|β| * R + |γ| + |μ₁| + D₁_max 0 + D₂_max 0) * x s 0
    rw [steroidControlledField_apply_zero,
      show ω - β * x s 0 * x s 2 - γ * x s 0 - μ₁ * x s 0 - D₁ s 0 * x s 0 -
        D₂ s 0 * x s 0 + D₃ s 0 * x s 0 + C s * x s 0 +
        (|β| * R + |γ| + |μ₁| + D₁_max 0 + D₂_max 0) * x s 0 =
        ω + (D₃ s 0 + C s) * x s 0 + (|β| * R - β * x s 2 + (|γ| - γ) + (|μ₁| - μ₁) +
          (D₁_max 0 - D₁ s 0) + (D₂_max 0 - D₂ s 0)) * x s 0 by ring]
    exact add_nonneg (add_nonneg hω (mul_nonneg (add_nonneg (hc.2.2.1 0).1 hc.2.2.2.1)
      (hx_nn s hs 0))) (mul_nonneg (by
        linarith [le_abs_self γ, le_abs_self μ₁, (hc.1 0).2, (hc.2.1 0).2, hneg]) (hx_nn s hs 0))
  · refine pos_of_ac_lower_bound (K := |δ| + |μ₁| + D₁_max 1 + D₂_max 1)
      hT (coord_ac hx_ac 1) ((proj 1).integrable_comp hg_int)
      (hcoord 1) (hx_0 ▸ hx₀_pos 1) (fun s hs ↦ ?_) t ht
    have hc := hctrl.2.2.2.2 s hs
    change 0 ≤ steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s) 1 +
      (|δ| + |μ₁| + D₁_max 1 + D₂_max 1) * x s 1
    rw [steroidControlledField_apply_one,
      show β * x s 0 * x s 2 - δ * x s 1 - μ₁ * x s 1 - D₁ s 1 * x s 1 -
        D₂ s 1 * x s 1 + (|δ| + |μ₁| + D₁_max 1 + D₂_max 1) * x s 1 =
        β * x s 0 * x s 2 + ((|δ| - δ) + (|μ₁| - μ₁) + (D₁_max 1 - D₁ s 1) +
          (D₂_max 1 - D₂ s 1)) * x s 1 by ring]
    exact add_nonneg (mul_nonneg (mul_nonneg hβ (hx_nn s hs 0)) (hx_nn s hs 2))
      (mul_nonneg (by linarith [le_abs_self δ, le_abs_self μ₁, (hc.1 1).2, (hc.2.1 1).2])
        (hx_nn s hs 1))
  · refine pos_of_ac_lower_bound (K := |cytokineRemovalSum d| + |μ₂| + (D₁_max 2) ^ 2)
      hT (coord_ac hx_ac 2) ((proj 2).integrable_comp hg_int)
      (hcoord 2) (hx_0 ▸ hx₀_pos 2) (fun s hs ↦ ?_) t ht
    have hc := hctrl.2.2.2.2 s hs
    change 0 ≤ steroidControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (C s) (x s) 2 +
      (|cytokineRemovalSum d| + |μ₂| + (D₁_max 2) ^ 2) * x s 2
    rw [steroidControlledField_apply_two]
    have hsq1 : (D₁ s 2) ^ 2 ≤ (D₁_max 2) ^ 2 := by nlinarith [(hc.1 2).1, (hc.1 2).2]
    have hsq2 : (D₂ s 2) ^ 2 ≤ (D₂_max 2) ^ 2 := by nlinarith [(hc.2.1 2).1, (hc.2.1 2).2]
    rw [show (α - (D₂ s 2) ^ 2 - D₃ s 1) * x s 1 - cytokineRemovalSum d * x s 2 -
        μ₂ * x s 2 - (D₁ s 2) ^ 2 * x s 2 +
        (|cytokineRemovalSum d| + |μ₂| + (D₁_max 2) ^ 2) * x s 2 =
        (α - (D₂ s 2) ^ 2 - D₃ s 1) * x s 1 + ((|cytokineRemovalSum d| - cytokineRemovalSum d) +
          (|μ₂| - μ₂) + ((D₁_max 2) ^ 2 - (D₁ s 2) ^ 2)) * x s 2 by ring]
    exact add_nonneg (mul_nonneg (by linarith [hburst, (hc.2.2.1 1).2]) (hx_nn s hs 1))
      (mul_nonneg (by linarith [le_abs_self (cytokineRemovalSum d), le_abs_self μ₂]) (hx_nn s hs 2))

/-- Nonnegative orthant invariance on $[0, T]$ for the controlled MDT system `(7)–(9)` under
`(D₂_max 2) ^ 2 + D₃_max 1 ≤ α`. -/
theorem mdtStateSolution_mem_nonnegOrthant {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hT : 0 ≤ T) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hctrl : IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁ D₂ D₃)
    (hsol : IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁ D₂ D₃ x) :
    ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 3) :=
  let ⟨hx_ac, hx_eq⟩ := isMDTStateSolution_iff.mp hsol
  boxControl_mem_nonnegOrthant (γ := γ) (μ₁ := μ₁) (δ := δ) (μ₂ := μ₂) (d := d)
    hω hβ hT hx₀ hburst (isBoxControlOn_of_mdt hctrl) hx_ac
    (fun t ht ↦ by simpa only [steroidControlledField_zero_eq] using hx_eq t ht)

/-- Strict positivity on $[0, T]$ for the controlled MDT system `(7)–(9)` starting in
`positiveOrthant` under `(D₂_max 2) ^ 2 + D₃_max 1 ≤ α`. -/
theorem mdtStateSolution_mem_positiveOrthant {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hT : 0 ≤ T) (hx₀ : x₀ ∈ positiveOrthant)
    (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hctrl : IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁ D₂ D₃)
    (hsol : IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁ D₂ D₃ x) :
    ∀ t ∈ Icc 0 T, x t ∈ positiveOrthant :=
  let ⟨hx_ac, hx_eq⟩ := isMDTStateSolution_iff.mp hsol
  boxControl_mem_positiveOrthant (γ := γ) (μ₁ := μ₁) (δ := δ) (μ₂ := μ₂) (d := d)
    hω hβ hT hx₀ hburst (isBoxControlOn_of_mdt hctrl) hx_ac
    (fun t ht ↦ by simpa only [steroidControlledField_zero_eq] using hx_eq t ht)

/-- Uniform componentwise box bound `[0, mdtStateBoxBound ω α (D₃_max 0) 0 T x₀]³` for every
admissible controlled MDT trajectory on $[0, T]$ under `(D₂_max 2) ^ 2 + D₃_max 1 ≤ α`. -/
theorem mdtStateSolution_uniform_bound {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k) (hT : 0 ≤ T) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hctrl : IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁ D₂ D₃)
    (hsol : IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁ D₂ D₃ x) :
    ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin 3) 0 (mdtStateBoxBound ω α (D₃_max 0) 0 T x₀) :=
  let ⟨hx_ac, hx_eq⟩ := isMDTStateSolution_iff.mp hsol
  boxControl_uniform_bound hω hβ hγ hμ₁ hδ hα hμ₂ hd hT hx₀ hburst
    (isBoxControlOn_of_mdt hctrl) hx_ac
    (fun t ht ↦ by simpa only [steroidControlledField_zero_eq] using hx_eq t ht)

/-- Existence and uniqueness of the Carathéodory state solution `(7)–(9)` on $[0, T]$ for every
admissible 8-tuple MDT control `(D₁, D₂, D₃)` under `(D₂_max 2) ^ 2 + D₃_max 1 ≤ α`. -/
theorem existsUnique_mdtStateSolution {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k) (hT : 0 ≤ T) (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hctrl : IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁ D₂ D₃) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁ D₂ D₃ x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁ D₂ D₃ y → EqOn y x (Icc 0 T) := by
  obtain ⟨x, hx_ac, hx_eq, huniq⟩ := existsUnique_boxControl_sol hω hβ hγ hμ₁ hδ hα hμ₂ hd hT
    hx₀ hburst (isBoxControlOn_of_mdt hctrl)
  exact ⟨x, isMDTStateSolution_iff.mpr
      ⟨hx_ac, fun t ht ↦ by simpa only [steroidControlledField_zero_eq] using hx_eq t ht⟩,
    fun y hy ↦ let ⟨hy_ac, hy_eq⟩ := isMDTStateSolution_iff.mp hy
      huniq y hy_ac (fun t ht ↦ by simpa only [steroidControlledField_zero_eq] using hy_eq t ht)⟩

/-- Nonnegative orthant invariance on $[0, T]$ for the delayed MDT plus corticosteroid system
`(15)–(17)` under `(D₂_max 2) ^ 2 + D₃_max 1 ≤ α`. -/
theorem steroidStateSolution_mem_nonnegOrthant {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {C_max τ T : ℝ} {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hctrl : IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C)
    (hsol : IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T D₁ D₂ D₃ C x) :
    ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 3) :=
  let ⟨hx_ac, hx_eq⟩ := isSteroidStateSolution_iff.mp hsol
  boxControl_mem_nonnegOrthant hω hβ hT hx₀ hburst
    (isBoxControlOn_of_steroid hτ hctrl) hx_ac hx_eq

/-- Strict positivity on $[0, T]$ for the delayed MDT plus corticosteroid system `(15)–(17)`
starting in `positiveOrthant` under `(D₂_max 2) ^ 2 + D₃_max 1 ≤ α`. -/
theorem steroidStateSolution_mem_positiveOrthant {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {C_max τ T : ℝ} {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hx₀ : x₀ ∈ positiveOrthant) (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hctrl : IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C)
    (hsol : IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T D₁ D₂ D₃ C x) :
    ∀ t ∈ Icc 0 T, x t ∈ positiveOrthant :=
  let ⟨hx_ac, hx_eq⟩ := isSteroidStateSolution_iff.mp hsol
  boxControl_mem_positiveOrthant hω hβ hT hx₀ hburst
    (isBoxControlOn_of_steroid hτ hctrl) hx_ac hx_eq

/-- Uniform componentwise box bound `[0, mdtStateBoxBound ω α (D₃_max 0) C_max T x₀]³` for the
delayed MDT plus corticosteroid system `(15)–(17)` on $[0, T]$. -/
theorem steroidStateSolution_uniform_bound {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {C_max τ T : ℝ} {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    (hctrl : IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C)
    (hsol : IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T D₁ D₂ D₃ C x) :
    ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin 3) 0 (mdtStateBoxBound ω α (D₃_max 0) C_max T x₀) :=
  let ⟨hx_ac, hx_eq⟩ := isSteroidStateSolution_iff.mp hsol
  boxControl_uniform_bound hω hβ hγ hμ₁ hδ hα hμ₂ hd hT hx₀ hburst
    (isBoxControlOn_of_steroid hτ hctrl) hx_ac hx_eq

/-- Existence and uniqueness of the Carathéodory state solution `(15)–(17)` on $[0, T]$ for every
admissible delayed MDT plus corticosteroid control (`main.tex` Section 7.5, L1140–1143). -/
theorem existsUnique_steroidStateSolution {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {C_max τ T : ℝ}
    (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ₁ : 0 ≤ μ₁) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hμ₂ : 0 ≤ μ₂) (hd : ∀ k, 0 ≤ d k) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 3)) (hburst : (D₂_max 2) ^ 2 + D₃_max 1 ≤ α)
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ → ℝ}
    (hctrl : IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T D₁ D₂ D₃ C x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T D₁ D₂ D₃ C y → EqOn y x (Icc 0 T) := by
  obtain ⟨x, hx_ac, hx_eq, huniq⟩ := existsUnique_boxControl_sol hω hβ hγ hμ₁ hδ hα hμ₂ hd hT
    hx₀ hburst (isBoxControlOn_of_steroid hτ hctrl)
  exact ⟨x, isSteroidStateSolution_iff.mpr ⟨hx_ac, hx_eq⟩,
    fun y hy ↦ let ⟨hy_ac, hy_eq⟩ := isSteroidStateSolution_iff.mp hy; huniq y hy_ac hy_eq⟩

/-- Counterexample showing that without `(D₂_max 2) ^ 2 + D₃_max 1 ≤ α`, even with strictly
positive parameters and initial state in `positiveOrthant`, an admissible MDT trajectory can exit
`ODE.nonnegOrthant (Fin 3)` via $B(T) < 0$. -/
theorem exists_mdtStateSolution_exit_nonnegOrthant_of_burst_violated :
    ∃ (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) (x₀ D₁_max D₂_max : EuclideanSpace ℝ (Fin 3))
      (D₃_max : EuclideanSpace ℝ (Fin 2)) (T : ℝ)
      (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2))
      (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < ω ∧ 0 < β ∧ 0 < γ ∧ 0 < μ₁ ∧ 0 < δ ∧ 0 < α ∧ 0 < μ₂ ∧ (∀ k, 0 < d k) ∧
      (∀ i, 0 < D₁_max i) ∧ (∀ i, 0 < D₂_max i) ∧ (∀ j, 0 < D₃_max j) ∧
      0 < T ∧ x₀ ∈ positiveOrthant ∧ α < (D₂_max 2) ^ 2 + D₃_max 1 ∧
      IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁ D₂ D₃ ∧
      IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁ D₂ D₃ x ∧ x T 2 < 0 := by
  let d : Fin 7 → ℝ := fun _ ↦ 1 / 7
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 100, 1]
  let D₁_max : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  let D₂_max : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 2]
  let D₃_max : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let d₂c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 2]
  have h200 : (-200 : ℝ) ≤ 200 := by norm_num
  have hclamp_abs (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
      |ODE.clampCube h200 y i| ≤ 200 := abs_le.mpr (ODE.clampCube_mem_boxCube h200 y i)
  have hclamp_norm (y : EuclideanSpace ℝ (Fin 3)) : ‖ODE.clampCube h200 y‖ ≤ 400 :=
    (norm_le_sqrt_three_of_abs_le (by norm_num) (hclamp_abs y)).trans <|
      (sq_le_sq₀ (by positivity) (by norm_num)).mp
        (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  let vClamp : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ y ↦
    steroidControlledField 1 (1 / 1000) 1 1 1 1 1 d 0 d₂c 0 0 (ODE.clampCube h200 y)
  set L := steroidFieldLipBound (1 / 1000) 1 1 1 1 1 d D₁_max D₂_max D₃_max 0 400
  have hd1 (i : Fin 3) : (0 : EuclideanSpace ℝ (Fin 3)) i ∈ Icc 0 (D₁_max i) := by
    fin_cases i <;> norm_num [D₁_max]
  have hd2 (i : Fin 3) : d₂c i ∈ Icc 0 (D₂_max i) := by fin_cases i <;> norm_num [d₂c, D₂_max]
  have hd3 (j : Fin 2) : (0 : EuclideanSpace ℝ (Fin 2)) j ∈ Icc 0 (D₃_max j) := by
    fin_cases j <;> norm_num [D₃_max]
  have hL : 0 ≤ L := steroidFieldLipBound_nonneg (by norm_num)
    (fun i ↦ (hd1 i).1.trans (hd1 i).2) (fun i ↦ (hd2 i).1.trans (hd2 i).2)
    (fun j ↦ (hd3 j).1.trans (hd3 j).2) le_rfl
  have hv_lip : ODE.IsCaratheodoryLipschitzOn vClamp 0 (1 / 200) (fun _ ↦ L) := by
    refine ⟨by norm_num, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hL, fun _ ↦ aestronglyMeasurable_const, ?_, ?_⟩
    · refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := |(1 : ℝ)| + L * 400)).mono'
        aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with _ _
      exact steroidControlledField_norm_bound (by norm_num) hd1 hd2 hd3 ⟨le_rfl, le_rfl⟩
        (hclamp_norm 0)
    · rw [ae_restrict_iff' measurableSet_Icc]; refine Eventually.of_forall fun _ _ y z ↦ ?_
      have hcl : ‖ODE.clampCube h200 y - ODE.clampCube h200 z‖ ≤ ‖y - z‖ := by
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
          (ODE.lipschitzWith_one_clampCube h200).dist_le_mul y z
      exact (steroidControlledField_lipschitz_on_ball (ω := 1) (β := 1 / 1000) (γ := 1)
        (μ₁ := 1) (δ := 1) (α := 1) (μ₂ := 1) (d := d) (by norm_num) hd1 hd2 hd3 ⟨le_rfl, le_rfl⟩
        (hclamp_norm y) (hclamp_norm z)).trans (mul_le_mul_of_nonneg_left hcl hL)
  let x := hv_lip.forwardSol x₀; have hx_cont := hv_lip.continuousOn_forwardSol x₀
  have hx_ac := hv_lip.absolutelyContinuousOnInterval_forwardSol x₀
  have hx_eq := hv_lip.forwardSol_eq_add_intervalIntegral x₀
  have hy_sum : cytokineRemovalSum d = 1 := by rw [cytokineRemovalSum_def]; simp [d]
  have hd20 : d₂c 0 = 0 := rfl; have hd21 : d₂c 1 = 0 := rfl; have hd22 : d₂c 2 = 2 := rfl
  have hv_norm (s : ℝ) : ‖vClamp s (x s)‖ ≤ 2000 := by
    let z := ODE.clampCube h200 (x s); have hz (i : Fin 3) := abs_le.mp (hclamp_abs (x s) i)
    have hp := abs_le.mp (show |1 / 1000 * z 0 * z 2| ≤ 40 by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      linarith [mul_le_mul (hclamp_abs (x s) 0) (hclamp_abs (x s) 2)
        (abs_nonneg _) (by norm_num)])
    have h0 : |vClamp s (x s) 0| ≤ 450 := by
      change |steroidControlledField 1 (1 / 1000) 1 1 1 1 1 d 0 d₂c 0 0 z 0| ≤ 450
      simp only [steroidControlledField_apply_zero, PiLp.zero_apply, hd20]
      exact abs_le.mpr ⟨by linarith [(hz 0).2, hp.2], by linarith [(hz 0).1, hp.1]⟩
    have h1 : |vClamp s (x s) 1| ≤ 450 := by
      change |steroidControlledField 1 (1 / 1000) 1 1 1 1 1 d 0 d₂c 0 0 z 1| ≤ 450
      simp only [steroidControlledField_apply_one, PiLp.zero_apply, hd21]
      exact abs_le.mpr ⟨by linarith [(hz 1).2, hp.1], by linarith [(hz 1).1, hp.2]⟩
    have h2 : |vClamp s (x s) 2| ≤ 1000 := by
      change |steroidControlledField 1 (1 / 1000) 1 1 1 1 1 d 0 d₂c 0 0 z 2| ≤ 1000
      simp only [steroidControlledField_apply_two, hy_sum, PiLp.zero_apply, hd22]
      exact abs_le.mpr ⟨by linarith [(hz 1).2, (hz 2).2], by linarith [(hz 1).1, (hz 2).1]⟩
    exact (norm_le_sum_abs_fin3 _).trans (by linarith)
  have hx_coord {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 200)) (i : Fin 3) : |x s i - x₀ i| ≤ 10 := by
    have hb : ‖x s - x₀‖ ≤ 10 := by
      dsimp only [x]; rw [hx_eq s hs, add_sub_cancel_left]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (f := fun r ↦ vClamp r (x r)) (C := 2000) fun r _ ↦ hv_norm r
      rw [sub_zero, abs_of_nonneg hs.1] at h1; exact h1.trans (by linarith [hs.2])
    simpa only [PiLp.sub_apply] using (coord_abs_le_norm (x := x s - x₀) i).trans hb
  have hx₀0 : x₀ 0 = 1 := rfl; have hx₀1 : x₀ 1 = 100 := rfl; have hx₀2 : x₀ 2 = 1 := rfl
  have hclamp_eq : ∀ s ∈ Icc (0 : ℝ) (1 / 200), ODE.clampCube h200 (x s) = x s := fun s hs ↦
    ODE.clampCube_eq_self h200 fun i ↦ by
      have h0 := abs_le.mp (hx_coord hs 0); have h1 := abs_le.mp (hx_coord hs 1)
      have h2 := abs_le.mp (hx_coord hs 2)
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl <;> constructor <;> linarith
  refine ⟨1, 1 / 1000, 1, 1, 1, 1, 1, d, x₀, D₁_max, D₂_max, D₃_max, 1 / 200,
    (fun _ ↦ 0), (fun _ ↦ d₂c), (fun _ ↦ 0), x,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, fun i ↦ by fin_cases i <;> norm_num [D₁_max],
    fun i ↦ by fin_cases i <;> norm_num [D₂_max], fun j ↦ by fin_cases j <;> norm_num [D₃_max],
    by norm_num, mem_positiveOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x₀],
    by norm_num [D₂_max, D₃_max],
    isAdmissibleMDTControl_iff.mpr ⟨aestronglyMeasurable_const, aestronglyMeasurable_const,
      aestronglyMeasurable_const, fun _ _ ↦ ⟨hd1, hd2, hd3⟩⟩, ?_, ?_⟩
  · refine isMDTStateSolution_iff.mpr ⟨hx_ac, fun t ht ↦ ?_⟩
    dsimp only [x]; rw [hx_eq t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsT : s ∈ Icc (0 : ℝ) (1 / 200) := by
      rw [uIcc_of_le ht.1] at hs; exact Icc_subset_Icc_right ht.2 hs
    dsimp only [vClamp]; rw [hclamp_eq s hsT, steroidControlledField_zero_eq]
  · have hT_mem : (1 / 200 : ℝ) ∈ Icc (0 : ℝ) (1 / 200) := ⟨by norm_num, le_rfl⟩
    let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
    have hii :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 200)).mpr
        (IntegrableOn.mono_set (proj2.integrable_comp (hv_lip.integrableOn_comp hx_cont))
          Subset.rfl)
    have hx2 : x (1 / 200) 2 = 1 + ∫ s in (0 : ℝ)..(1 / 200), proj2 (vClamp s (x s)) := by
      change proj2 (x (1 / 200)) = proj2 x₀ + _
      rw [show x (1 / 200) = x₀ + ∫ s in (0 : ℝ)..(1 / 200), vClamp s (x s) from hx_eq _ hT_mem,
        map_add, proj2.intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
            (hv_lip.integrableOn_comp hx_cont))]
    have hpt : ∀ s ∈ Icc (0 : ℝ) (1 / 200), proj2 (vClamp s (x s)) ≤ -248 := fun s hs ↦ by
      have h1 := abs_le.mp (hx_coord hs 1); have h2 := abs_le.mp (hx_coord hs 2)
      change vClamp s (x s) 2 ≤ -248; dsimp only [vClamp]
      simp only [hclamp_eq s hs, steroidControlledField_apply_two, hy_sum, PiLp.zero_apply, hd22]
      linarith
    have hint := intervalIntegral.integral_mono_on (by norm_num) hii intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint; linarith

end StateWellPosedness

end Papers.arxiv_2208_01980
