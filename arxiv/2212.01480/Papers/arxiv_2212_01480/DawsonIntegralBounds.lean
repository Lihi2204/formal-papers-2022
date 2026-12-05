module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Qi, "An efficient numerical algorithm
   for the moment neural activation", arXiv:2212.01480 (v1), https://arxiv.org/abs/2212.01480.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01480.DawsonFunctions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rigorous Lower Bound on `dawsonIntH 0` for Threshold Sensitivity Analysis

Proves the quantitative integral inequality
$$H(0) = \int_{-\infty}^0 h(t) \, dt > \frac{\pi \log 2}{16},$$
which determines the negative sign of the threshold-boundary divergence coefficient in
$\partial \chi / \partial \bar{\mu}$ (`algorithms/derivatives.tex` Eq. (10)).

## Main declarations

- `Papers.«arxiv-2212.01480».dawsonIntH_zero_gt_pi_mul_log_two_div_sixteen`:
  rigorous proof that $\frac{\pi \log 2}{16} < H(0)$ via Tonelli's theorem on $[0, 6]^2$,
  Taylor polynomial approximations on $[0, 4/3]$, and Komatsu's lower bound on $[4/3, 6]$.

## Source correspondence

- Supports `WeakFluctuationDerivThreshold` (`algorithms/derivatives.tex` Eq. (10), lines 64–70).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2212_01480

/-! ### Exact rational polynomial evaluation and integration -/

private def evalPoly : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalPoly cs x

private def evalRatPoly : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, q => c + q * evalRatPoly cs q

private theorem evalPoly_rat (cs : List ℚ) (q : ℚ) :
    evalPoly cs (q : ℝ) = (evalRatPoly cs q : ℝ) := by
  induction cs with
  | nil => simp [evalPoly, evalRatPoly]
  | cons c cs ih => simp [evalPoly, evalRatPoly, ih]

private def polyAdd : List ℚ → List ℚ → List ℚ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

private theorem evalPoly_polyAdd (as bs : List ℚ) (x : ℝ) :
    evalPoly (polyAdd as bs) x = evalPoly as x + evalPoly bs x := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [polyAdd, evalPoly]
  | cons a as ih =>
    cases bs with
    | nil => simp [polyAdd, evalPoly]
    | cons b bs => simp [polyAdd, evalPoly, ih]; ring

private def polyScale (q : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => (q * c) :: polyScale q cs

private theorem evalPoly_polyScale (q : ℚ) (cs : List ℚ) (x : ℝ) :
    evalPoly (polyScale q cs) x = (q : ℝ) * evalPoly cs x := by
  induction cs with
  | nil => simp [polyScale, evalPoly]
  | cons c cs ih => simp [polyScale, evalPoly, ih]; ring

private def polyMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: as, bs => polyAdd (polyScale a bs) (0 :: polyMul as bs)

private theorem evalPoly_polyMul (as bs : List ℚ) (x : ℝ) :
    evalPoly (polyMul as bs) x = evalPoly as x * evalPoly bs x := by
  induction as with
  | nil => simp [polyMul, evalPoly]
  | cons a as ih =>
    simp [polyMul, evalPoly_polyAdd, evalPoly_polyScale, evalPoly, ih]; ring

private def polyAntiderivAux (k : ℕ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => (c / (k + 1 : ℚ)) :: polyAntiderivAux (k + 1) cs

private theorem hasDerivAt_pow_mul_polyAntiderivAux (k : ℕ) (cs : List ℚ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) * evalPoly (polyAntiderivAux k cs) t)
      (x ^ k * evalPoly cs x) x := by
  induction cs generalizing k with
  | nil => simp [polyAntiderivAux, evalPoly, hasDerivAt_const]
  | cons c cs ih =>
    have hpow : HasDerivAt (fun t : ℝ ↦ ((c / (k + 1 : ℚ) : ℚ) : ℝ) * t ^ (k + 1))
        ((c : ℝ) * x ^ k) x := by
      refine ((hasDerivAt_pow (k + 1) x).const_mul ((c / (k + 1 : ℚ) : ℚ) : ℝ)).congr_deriv ?_
      push_cast
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk]
    have hsum := hpow.add (ih (k + 1))
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp [polyAntiderivAux, evalPoly, pow_succ]; ring
    · simp only [evalPoly, pow_succ]; ring

private def polyAntideriv (cs : List ℚ) : List ℚ :=
  0 :: polyAntiderivAux 0 cs

private theorem continuous_evalPoly (cs : List ℚ) : Continuous (evalPoly cs) := by
  induction cs with
  | nil => simpa [evalPoly] using continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)

private theorem integral_evalPoly (cs : List ℚ) (a b : ℝ) :
    ∫ x in a..b, evalPoly cs x = evalPoly (polyAntideriv cs) b - evalPoly (polyAntideriv cs) a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ ?_)
    ((continuous_evalPoly cs).intervalIntegrable a b)
  have h := hasDerivAt_pow_mul_polyAntiderivAux 0 cs x
  simpa [polyAntideriv, evalPoly] using h

/-! ### Exponential Taylor inequalities -/

private theorem exp_ge_cubic_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num [Nat.factorial] at h
  linarith

private theorem exp_ge_quintic_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num [Nat.factorial] at h
  linarith

private theorem exp_neg_le_quartic_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  have h1 : ∀ t : ℝ, 0 ≤ Real.exp (-t) - (1 - t) := fun t ↦ by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) := by
    have hm : MonotoneOn (fun t : ℝ ↦ (1 - t + t ^ 2 / 2) - Real.exp (-t)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        (by fun_prop : Continuous _).continuousOn
        (by fun_prop : Differentiable ℝ _).differentiableOn fun t _ ↦ ?_
      have hd : HasDerivAt (fun s : ℝ ↦ (1 - s + s ^ 2 / 2) - Real.exp (-s))
          (Real.exp (-t) - (1 - t)) t := by
        have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t := by
          have hpow := (hasDerivAt_pow 2 t).div_const 2
          exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add hpow
            |>.congr_deriv (by norm_num)
        exact (hpoly.sub (hasDerivAt_neg t).exp).congr_deriv (by simp; ring)
      rw [hd.deriv]; exact h1 t
    intro t ht
    have h0 := hm (Set.mem_Ici.mpr le_rfl) ht ht
    simpa using h0
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) := by
    have hm : MonotoneOn (fun t : ℝ ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
        (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        (by fun_prop : Continuous _).continuousOn
        (by fun_prop : Differentiable ℝ _).differentiableOn fun t ht ↦ ?_
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
          ((1 - t + t ^ 2 / 2) - Real.exp (-t)) t := by
        have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2 - s ^ 3 / 6)
            (-1 + t - t ^ 2 / 2) t := by
          have hp2 := (hasDerivAt_pow 2 t).div_const 2
          have hp3 := (hasDerivAt_pow 3 t).div_const 6
          exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add hp2).sub hp3
            |>.congr_deriv (by norm_num; ring)
        exact ((hasDerivAt_neg t).exp.sub hpoly).congr_deriv (by simp; ring)
      rw [hd.deriv]; exact h2 t (interior_subset ht)
    intro t ht
    have h0 := hm (Set.mem_Ici.mpr le_rfl) ht ht
    simpa using h0
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t) := by
    have hm : MonotoneOn
        (fun t : ℝ ↦ (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
        (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        (by fun_prop : Continuous _).continuousOn
        (by fun_prop : Differentiable ℝ _).differentiableOn fun t ht ↦ ?_
      have hd : HasDerivAt
          (fun s : ℝ ↦ (1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24) - Real.exp (-s))
          (Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) t := by
        have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24)
            (-1 + t - t ^ 2 / 2 + t ^ 3 / 6) t := by
          have hp2 := (hasDerivAt_pow 2 t).div_const 2
          have hp3 := (hasDerivAt_pow 3 t).div_const 6
          have hp4 := (hasDerivAt_pow 4 t).div_const 24
          exact ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add hp2).sub hp3).add hp4
            |>.congr_deriv (by norm_num; ring)
        exact (hpoly.sub (hasDerivAt_neg t).exp).congr_deriv (by simp; ring)
      rw [hd.deriv]; exact h3 t (interior_subset ht)
    intro t ht
    have h0 := hm (Set.mem_Ici.mpr le_rfl) ht ht
    simpa using h0
  linarith [h4 x hx]

/-! ### Tonelli reduction and lower bound on `dawsonIntH 0` -/

private theorem integrableOn_dawsonH_neg_Ioi :
    IntegrableOn (fun y : ℝ ↦ dawsonH (-y)) (Set.Ioi 0) := by
  have hmp : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun y : ℝ ↦ -y) ⁻¹' (Set.Iic (0 : ℝ)) = Set.Ici (0 : ℝ) := by
    ext y; simp
  have hci : IntegrableOn (fun y : ℝ ↦ dawsonH (-y)) (Set.Ici 0) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr
      (integrableOn_dawsonH_Iic 0)
  exact hci.mono_set Set.Ioi_subset_Ici_self

private theorem dawsonIntH_zero_ge_box_integral :
    ∫ y in (0 : ℝ)..6, (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) *
        (dawsonG (-y)) ^ 2 ≤ dawsonIntH 0 := by
  have hzero : dawsonIntH 0 = ∫ y in Set.Ioi (0 : ℝ), dawsonH (-y) := by
    rw [dawsonIntH_def]
    have h := integral_comp_neg_Iic (0 : ℝ) (fun y : ℝ ↦ dawsonH (-y))
    simp only [neg_zero, neg_neg] at h
    exact h
  have hIoc_le : ∫ y in Set.Ioc (0 : ℝ) 6, dawsonH (-y) ≤ dawsonIntH 0 := by
    rw [hzero]
    exact MeasureTheory.setIntegral_mono_set integrableOn_dawsonH_neg_Ioi
      (Filter.Eventually.of_forall fun _ ↦ (dawsonH_pos _).le)
      Set.Ioc_subset_Ioi_self.eventuallySubset
  let F : ℝ → ℝ → ℝ := fun z y ↦
    if z ≤ y then Real.exp (z ^ 2 - y ^ 2) * (dawsonG (-y)) ^ 2 else 0
  have hF_meas : Measurable F.uncurry := by
    refine Measurable.ite (measurableSet_le measurable_fst measurable_snd) ?_ measurable_const
    exact ((Real.continuous_exp.comp ((continuous_pow 2 |>.comp continuous_fst).sub
      (continuous_pow 2 |>.comp continuous_snd))).mul
      ((continuous_dawsonG.comp continuous_neg |>.comp continuous_snd).pow 2)).measurable
  have hF_bound : ∀ z ∈ Set.Ioc (0 : ℝ) 6, ∀ y ∈ Set.Ioc (0 : ℝ) 6,
      ‖F z y‖ ≤ Real.pi / 4 := by
    intro z hz y hy
    dsimp [F]
    split_ifs with hzy
    · rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have hexp1 : Real.exp (z ^ 2 - y ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have : z ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hz.1.le hzy 2
        linarith)
      have hg_le : (dawsonG (-y)) ^ 2 ≤ Real.pi / 4 := by
        have hg := dawsonG_le_sqrt_pi_div_two (by linarith [hy.1] : -y ≤ 0)
        calc (dawsonG (-y)) ^ 2 ≤ (Real.sqrt Real.pi / 2) ^ 2 := by
              nlinarith [dawsonG_pos (-y)]
          _ = Real.pi / 4 := by rw [div_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num
      calc Real.exp (z ^ 2 - y ^ 2) * (dawsonG (-y)) ^ 2
          ≤ 1 * (Real.pi / 4) := mul_le_mul hexp1 hg_le (sq_nonneg _) zero_le_one
        _ = Real.pi / 4 := one_mul _
    · rw [abs_zero]; exact div_nonneg Real.pi_pos.le (by norm_num)
  have hF_int : IntegrableOn F.uncurry (Set.uIoc (0 : ℝ) 6 ×ˢ Set.uIoc (0 : ℝ) 6) := by
    have hvol : volume (Set.uIoc (0 : ℝ) 6 ×ˢ Set.uIoc (0 : ℝ) 6) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Set.uIoc_of_le (by norm_num), Real.volume_Ioc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    refine (integrableOn_const (hs := hvol) (C := Real.pi / 4)).mono'
      hF_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)] with p hp
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at hp
    exact hF_bound p.1 hp.1 p.2 hp.2
  have hF_prod : Integrable F.uncurry
      ((volume.restrict (Set.Ioc (0 : ℝ) 6)).prod (volume.restrict (Set.Ioc (0 : ℝ) 6))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
      ← Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    exact hF_int
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int
  have hrhs_eq :
      ∫ y in (0 : ℝ)..6, ∫ z in (0 : ℝ)..6, F z y =
      ∫ y in (0 : ℝ)..6, (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) *
        (dawsonG (-y)) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    have hint_z : IntegrableOn (fun z ↦ F z y) (Set.Ioc (0 : ℝ) 6) := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Real.pi / 4)).mono'
        ((hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact hF_bound z hz y hy
    have hsplit : ∫ z in Set.Ioc (0 : ℝ) 6, F z y =
        (∫ z in Set.Ioc (0 : ℝ) y, F z y) + ∫ z in Set.Ioc y 6, F z y := by
      rw [← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_z.mono_set (Set.Ioc_subset_Ioc_right hy.2))
        (hint_z.mono_set (Set.Ioc_subset_Ioc_left hy.1.le)),
        Set.Ioc_union_Ioc_eq_Ioc hy.1.le hy.2]
    have hzero_tail : ∫ z in Set.Ioc y 6, F z y = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
      simp only [F, not_le.mpr hz.1, ↓reduceIte]
    have hhead : ∫ z in Set.Ioc (0 : ℝ) y, F z y =
        (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) * (dawsonG (-y)) ^ 2 := by
      rw [intervalIntegral.integral_of_le hy.1.le, ← MeasureTheory.integral_mul_const,
        ← MeasureTheory.integral_mul_const]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
      simp only [F, hz.2, ↓reduceIte, sub_eq_add_neg, Real.exp_add]
    linarith
  have hlhs_le :
      ∫ z in (0 : ℝ)..6, ∫ y in (0 : ℝ)..6, F z y ≤ ∫ z in Set.Ioc (0 : ℝ) 6, dawsonH (-z) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    have hint_lhs : IntegrableOn (fun z ↦ ∫ y in (0 : ℝ)..6, F z y) (Set.Ioc (0 : ℝ) 6) := by
      refine hF_prod.integral_prod_left.congr (ae_of_all _ fun z ↦ ?_)
      dsimp only [Function.uncurry]
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    refine MeasureTheory.setIntegral_mono_on hint_lhs
      (integrableOn_dawsonH_neg_Ioi.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc
      fun z hz ↦ ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    have hint_y : IntegrableOn (fun y ↦ F z y) (Set.Ioc (0 : ℝ) 6) := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Real.pi / 4)).mono'
        ((hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hF_bound z hz y hy
    have hsplit : ∫ y in Set.Ioc (0 : ℝ) 6, F z y =
        (∫ y in Set.Ioc (0 : ℝ) z, F z y) + ∫ y in Set.Ioc z 6, F z y := by
      rw [← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_y.mono_set (Set.Ioc_subset_Ioc_right hz.2))
        (hint_y.mono_set (Set.Ioc_subset_Ioc_left hz.1.le)),
        Set.Ioc_union_Ioc_eq_Ioc hz.1.le hz.2]
    have hzero_head : ∫ y in Set.Ioc (0 : ℝ) z, F z y = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      have hne : ∀ᵐ y : ℝ, y ≠ z := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with y hy hyz
      have hlt : y < z := lt_of_le_of_ne hy.2 hyz
      simp only [F, not_le.mpr hlt, ↓reduceIte, Pi.zero_apply]
    have hint_Ioi_g : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2) * (dawsonG (-y)) ^ 2)
        (Set.Ioi z) := by
      have hmp : MeasurePreserving (fun y : ℝ ↦ -y) volume volume :=
        Measure.measurePreserving_neg volume
      have hpre : (fun y : ℝ ↦ -y) ⁻¹' (Set.Iic (-z)) = Set.Ici z := by
        ext y
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
        constructor <;> intro h <;> linarith
      have hci : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2) * (dawsonG (-y)) ^ 2)
          (Set.Ici z) := by
        rw [← hpre]
        have h0 := (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr
          (integrableOn_exp_neg_sq_mul_dawsonG_sq_Iic (-z))
        simpa [Function.comp_def, neg_sq] using h0
      exact hci.mono_set Set.Ioi_subset_Ici_self
    have htail : ∫ y in Set.Ioc z 6, F z y =
        Real.exp (z ^ 2) * ∫ y in Set.Ioc z 6, Real.exp (-y ^ 2) * (dawsonG (-y)) ^ 2 := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      simp only [F, hy.1.le, ↓reduceIte, sub_eq_add_neg, Real.exp_add]
      ring
    have hsub_le : ∫ y in Set.Ioc z 6, Real.exp (-y ^ 2) * (dawsonG (-y)) ^ 2 ≤
        ∫ y in Set.Ioi z, Real.exp (-y ^ 2) * (dawsonG (-y)) ^ 2 :=
      MeasureTheory.setIntegral_mono_set hint_Ioi_g
        (Filter.Eventually.of_forall fun _ ↦ by positivity) Set.Ioc_subset_Ioi_self.eventuallySubset
    have hrefl : ∫ y in Set.Ioi z, Real.exp (-y ^ 2) * (dawsonG (-y)) ^ 2 =
        ∫ u in Set.Iic (-z), Real.exp (-u ^ 2) * (dawsonG u) ^ 2 := by
      have h := integral_comp_neg_Iic (-z) (fun y : ℝ ↦ Real.exp (-y ^ 2) * (dawsonG (-y)) ^ 2)
      simpa [neg_neg, neg_sq] using h.symm
    rw [hsplit, hzero_head, zero_add, htail, dawsonH_def, neg_sq, ← hrefl]
    exact mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos _).le
  linarith [hswap, hrhs_eq, hlhs_le, hIoc_le]

private theorem exp_neg_sq_mul_dawsonG_neg_eq {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y ^ 2) * dawsonG (-y) =
      Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2) := by
  have h1 : Real.exp (-y ^ 2) * dawsonG (-y) = ∫ t in Set.Ioi y, Real.exp (-t ^ 2) := by
    rw [dawsonG_def, neg_sq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have h := integral_comp_neg_Iic (-y) (fun t : ℝ ↦ Real.exp (-t ^ 2))
    simpa [neg_neg, neg_sq] using h
  have hfull : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    rw [TauCeti.Real.integral_Ioi_exp_neg_sq 0, TauCeti.Real.erfc_zero, mul_one]
  have hint_all : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn.congr_fun
      (fun t _ ↦ by simp) measurableSet_Ioi
  have hunion : (∫ t in Set.Ioc (0 : ℝ) y, Real.exp (-t ^ 2)) +
      ∫ t in Set.Ioi y, Real.exp (-t ^ 2) = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) := by
    rw [← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_all.mono_set (Set.Ioc_subset_Ioi_self)) (hint_all.mono_set (Set.Ioi_subset_Ioi hy)),
      Set.Ioc_union_Ioi_eq_Ioi hy]
  rw [h1, intervalIntegral.integral_of_le hy]
  linarith

/-- Rigorous lower bound $H(0) > \frac{\pi \log 2}{16}$, which forces the threshold derivative
coefficient of $\partial \chi / \partial \bar{\mu}$ (`derivatives.tex` Eq. (10)) to be strictly
negative. -/
theorem dawsonIntH_zero_gt_pi_mul_log_two_div_sixteen :
    Real.pi * Real.log 2 / 16 < dawsonIntH 0 := by
  let P1 : List ℚ := [0, 1, 0, 1 / 3, 0, 1 / 10, 0, 1 / 42]
  let P2 : List ℚ := [1, 0, 1, 0, 1 / 2, 0, 1 / 6]
  let D : List ℚ := [1, 0, -1, 0, 1 / 2, 0, -1 / 6, 0, 1 / 24]
  let Q : List ℚ := [8862 / 10000, -1, 0, 1 / 3, 0, -1 / 10, 0, 1 / 42, 0, -1 / 216]
  let Pprod : List ℚ := polyMul (polyMul P1 P2) (polyMul Q Q)
  let B : ℚ := 4 / 3
  let e_ub : ℚ := 1 / (1 + (16 / 9) + (16 / 9) ^ 2 / 2 + (16 / 9) ^ 3 / 6 +
    (16 / 9) ^ 4 / 24 + (16 / 9) ^ 5 / 120)
  have hsqrt_pi_lb : (8862 / 10000 : ℝ) < Real.sqrt Real.pi / 2 := by
    have hsq : ((8862 / 5000 : ℝ)) ^ 2 < Real.pi := by
      have := Real.pi_gt_d4
      norm_num at this ⊢; linarith
    have hlt : (8862 / 5000 : ℝ) < Real.sqrt Real.pi :=
      (Real.lt_sqrt (by norm_num)).mpr hsq
    linarith
  have hD_nonneg : ∀ t : ℝ, 0 ≤ evalPoly D t := fun t ↦ by
    have hId : evalPoly D t =
        (1 - t ^ 2 / 2) ^ 2 + (t ^ 4 / 24) * ((t ^ 2 - 2) ^ 2 + 2) := by
      simp only [D, evalPoly]; norm_num; ring
    rw [hId]; positivity
  have hQ_antideriv : ∀ y : ℝ,
      evalPoly Q y = 8862 / 10000 - ∫ t in (0 : ℝ)..y, evalPoly D t := fun y ↦ by
    rw [integral_evalPoly D 0 y]
    have h0 : evalPoly (polyAntideriv D) 0 = 0 := by simp [polyAntideriv, evalPoly]
    rw [h0, sub_zero]
    simp only [Q, D, polyAntideriv, polyAntiderivAux, evalPoly]
    norm_num; ring
  have hQ_pos : ∀ {y : ℝ}, y ≤ (B : ℝ) → 0 < evalPoly Q y := fun {y} hyB ↦ by
    have hdiff : evalPoly Q (B : ℝ) ≤ evalPoly Q y := by
      rw [hQ_antideriv (B : ℝ), hQ_antideriv y, sub_le_sub_iff_left]
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((continuous_evalPoly D).intervalIntegrable 0 y)
        ((continuous_evalPoly D).intervalIntegrable y (B : ℝ))
      have hint_nonneg : 0 ≤ ∫ t in y..(B : ℝ), evalPoly D t :=
        intervalIntegral.integral_nonneg hyB fun t _ ↦ hD_nonneg t
      linarith
    have hQB : (0 : ℝ) < evalPoly Q (B : ℝ) := by
      rw [evalPoly_rat]
      have : (0 : ℚ) < evalRatPoly Q B := by norm_num [evalRatPoly, Q, B]
      exact_mod_cast this
    linarith
  have hcont_int : Continuous fun y : ℝ ↦
      (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) * (dawsonG (-y)) ^ 2 := by
    have hc1 : Continuous fun y : ℝ ↦ ∫ z in (0 : ℝ)..y, Real.exp (z ^ 2) :=
      intervalIntegral.continuous_primitive
        (fun _ _ ↦ (by fun_prop : Continuous fun z : ℝ ↦ Real.exp (z ^ 2)).intervalIntegrable _ _)
        0
    exact (hc1.mul (by fun_prop)).mul ((continuous_dawsonG.comp continuous_neg).pow 2)
  have hsplit6 : ∫ y in (0 : ℝ)..6, (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) *
        (dawsonG (-y)) ^ 2 =
      (∫ y in (0 : ℝ)..(B : ℝ), (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) *
        (dawsonG (-y)) ^ 2) +
      (∫ y in (B : ℝ)..6, (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) *
        (dawsonG (-y)) ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_int.intervalIntegrable 0 (B : ℝ))
      (hcont_int.intervalIntegrable (B : ℝ) 6)).symm
  have hpart1 : (evalRatPoly (polyAntideriv Pprod) B : ℝ) ≤
      ∫ y in (0 : ℝ)..(B : ℝ), (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) *
        (dawsonG (-y)) ^ 2 := by
    have hint1 : ∫ y in (0 : ℝ)..(B : ℝ), evalPoly Pprod y =
        (evalRatPoly (polyAntideriv Pprod) B : ℝ) := by
      rw [integral_evalPoly Pprod 0 (B : ℝ), evalPoly_rat]
      have h0 : evalPoly (polyAntideriv Pprod) 0 = 0 := by simp [polyAntideriv, evalPoly]
      rw [h0, sub_zero]
    rw [← hint1]
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ (B : ℝ))
      ((continuous_evalPoly Pprod).intervalIntegrable 0 (B : ℝ))
      (hcont_int.intervalIntegrable 0 (B : ℝ)) fun y hy ↦ ?_
    have hy0 : 0 ≤ y := hy.1
    have hyB : y ≤ (B : ℝ) := hy.2
    have hP1_nn : 0 ≤ evalPoly P1 y := by
      simp only [P1, evalPoly]; norm_num; positivity
    have hP2_nn : 0 ≤ evalPoly P2 y := by
      simp only [P2, evalPoly]; norm_num; positivity
    have hP1_le : evalPoly P1 y ≤ ∫ z in (0 : ℝ)..y, Real.exp (z ^ 2) := by
      have hP2_int : ∫ z in (0 : ℝ)..y, evalPoly P2 z = evalPoly P1 y := by
        rw [integral_evalPoly P2 0 y]
        have h0 : evalPoly (polyAntideriv P2) 0 = 0 := by simp [polyAntideriv, evalPoly]
        rw [h0, sub_zero]
        simp only [P1, P2, polyAntideriv, polyAntiderivAux, evalPoly]
        norm_num
      rw [← hP2_int]
      refine intervalIntegral.integral_mono_on hy0
        ((continuous_evalPoly P2).intervalIntegrable 0 y)
        ((by fun_prop : Continuous fun z : ℝ ↦ Real.exp (z ^ 2)).intervalIntegrable 0 y)
        fun z _ ↦ ?_
      have hP2_eq : evalPoly P2 z = 1 + z ^ 2 + (z ^ 2) ^ 2 / 2 + (z ^ 2) ^ 3 / 6 := by
        simp only [P2, evalPoly]; norm_num; ring
      rw [hP2_eq]
      exact exp_ge_cubic_of_nonneg (sq_nonneg z)
    have hP2_le : evalPoly P2 y ≤ Real.exp (y ^ 2) := by
      have hP2_eq : evalPoly P2 y = 1 + y ^ 2 + (y ^ 2) ^ 2 / 2 + (y ^ 2) ^ 3 / 6 := by
        simp only [P2, evalPoly]; norm_num; ring
      rw [hP2_eq]
      exact exp_ge_cubic_of_nonneg (sq_nonneg y)
    have hQ_pos_y : 0 < evalPoly Q y := hQ_pos hyB
    have hQ_le : evalPoly Q y ≤ Real.exp (-y ^ 2) * dawsonG (-y) := by
      have hexp_le : ∫ t in (0 : ℝ)..y, Real.exp (-t ^ 2) ≤ ∫ t in (0 : ℝ)..y, evalPoly D t := by
        refine intervalIntegral.integral_mono_on hy0
          ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 y)
          ((continuous_evalPoly D).intervalIntegrable 0 y) fun t _ ↦ ?_
        have hD_eq : evalPoly D t =
            1 - t ^ 2 + (t ^ 2) ^ 2 / 2 - (t ^ 2) ^ 3 / 6 + (t ^ 2) ^ 4 / 24 := by
          simp only [D, evalPoly]; norm_num; ring
        rw [hD_eq]
        exact exp_neg_le_quartic_of_nonneg (sq_nonneg t)
      rw [exp_neg_sq_mul_dawsonG_neg_eq hy0, hQ_antideriv y]
      linarith
    have hQ_sq : (evalPoly Q y) ^ 2 ≤ Real.exp (-2 * y ^ 2) * (dawsonG (-y)) ^ 2 := by
      have hsq := pow_le_pow_left₀ hQ_pos_y.le hQ_le 2
      have hpow_exp : (Real.exp (-y ^ 2)) ^ 2 = Real.exp (-2 * y ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [mul_pow, hpow_exp] at hsq
      exact hsq
    have hP2Q_le : evalPoly P2 y * (evalPoly Q y) ^ 2 ≤ Real.exp (-y ^ 2) * (dawsonG (-y)) ^ 2 := by
      have hmul := mul_le_mul hP2_le hQ_sq (sq_nonneg _) (Real.exp_pos _).le
      have hexp_comb : Real.exp (y ^ 2) * (Real.exp (-2 * y ^ 2) * (dawsonG (-y)) ^ 2) =
          Real.exp (-y ^ 2) * (dawsonG (-y)) ^ 2 := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      exact hmul.trans_eq hexp_comb
    calc evalPoly Pprod y
        = evalPoly P1 y * (evalPoly P2 y * (evalPoly Q y) ^ 2) := by
          dsimp [Pprod]; rw [evalPoly_polyMul, evalPoly_polyMul, evalPoly_polyMul]; ring
      _ ≤ (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * (Real.exp (-y ^ 2) * (dawsonG (-y)) ^ 2) :=
          mul_le_mul hP1_le hP2Q_le (mul_nonneg hP2_nn (sq_nonneg _))
            (intervalIntegral.integral_nonneg hy0 fun _ _ ↦ (Real.exp_pos _).le)
      _ = (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) * (dawsonG (-y)) ^ 2 := by ring
  have hpart2 : (((1 - e_ub) / 8 * (1 / (2 * B ^ 2 + 1) - 1 / (2 * 6 ^ 2 + 1)) : ℚ) : ℝ) ≤
      ∫ y in (B : ℝ)..6, (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) *
        (dawsonG (-y)) ^ 2 := by
    have he_ub_nn : (0 : ℝ) ≤ 1 - (e_ub : ℝ) := by norm_num [e_ub]
    have hF_deriv : ∀ y : ℝ,
        HasDerivAt (fun t : ℝ ↦ -((1 - (e_ub : ℝ)) / 8) * (1 / (2 * t ^ 2 + 1)))
          (((1 - (e_ub : ℝ)) / 2) * (y / (2 * y ^ 2 + 1) ^ 2)) y := fun y ↦ by
      have hden : 2 * y ^ 2 + 1 ≠ 0 := by positivity
      have hinner : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 + 1) (4 * y) y := by
        refine (((hasDerivAt_pow 2 y).const_mul 2).add_const 1).congr_deriv ?_
        norm_num; ring
      have hinv := (hinner.inv hden).const_mul (-((1 - (e_ub : ℝ)) / 8))
      refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp [one_div])).congr_deriv ?_
      field_simp [hden]; ring
    have hint2 : ∫ y in (B : ℝ)..6, ((1 - (e_ub : ℝ)) / 2) * (y / (2 * y ^ 2 + 1) ^ 2) =
        (((1 - e_ub) / 8 * (1 / (2 * B ^ 2 + 1) - 1 / (2 * 6 ^ 2 + 1)) : ℚ) : ℝ) := by
      have hcont2 : Continuous fun y : ℝ ↦ ((1 - (e_ub : ℝ)) / 2) * (y / (2 * y ^ 2 + 1) ^ 2) :=
        continuous_const.mul (continuous_id.div (by fun_prop) fun t ↦ by positivity)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF_deriv y)
        (hcont2.intervalIntegrable (B : ℝ) 6)]
      push_cast; ring
    rw [← hint2]
    have hcont2' : Continuous fun y : ℝ ↦ ((1 - (e_ub : ℝ)) / 2) * (y / (2 * y ^ 2 + 1) ^ 2) :=
      continuous_const.mul (continuous_id.div (by fun_prop) fun t ↦ by positivity)
    refine intervalIntegral.integral_mono_on (by norm_num : (B : ℝ) ≤ 6)
      (hcont2'.intervalIntegrable (B : ℝ) 6)
      (hcont_int.intervalIntegrable (B : ℝ) 6) fun y hy ↦ ?_
    have hyB : (B : ℝ) ≤ y := hy.1
    have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num [B]) hyB
    have hint_z_lb : (Real.exp (y ^ 2) - 1) / (2 * y) ≤ ∫ z in (0 : ℝ)..y, Real.exp (z ^ 2) := by
      have hder : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2) / (2 * y))
          ((z / y) * Real.exp (z ^ 2)) z := fun z ↦ by
        refine ((hasDerivAt_pow 2 z).exp.div_const (2 * y)).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [hy_pos.ne']
      have hint_z' : ∫ z in (0 : ℝ)..y, (z / y) * Real.exp (z ^ 2) =
          (Real.exp (y ^ 2) - 1) / (2 * y) := by
        have hcont' : Continuous fun z : ℝ ↦ (z / y) * Real.exp (z ^ 2) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hder z)
          (hcont'.intervalIntegrable 0 y)]
        simp; ring
      rw [← hint_z']
      refine intervalIntegral.integral_mono_on hy_pos.le
        ((by fun_prop : Continuous fun z : ℝ ↦ (z / y) * Real.exp (z ^ 2)).intervalIntegrable 0 y)
        ((by fun_prop : Continuous fun z : ℝ ↦ Real.exp (z ^ 2)).intervalIntegrable 0 y)
        fun z hz ↦ ?_
      have hz_le : z / y ≤ 1 := (div_le_one hy_pos).mpr hz.2
      exact mul_le_of_le_one_left (Real.exp_pos _).le hz_le
    have hexp_neg_ub : Real.exp (-y ^ 2) ≤ (e_ub : ℝ) := by
      have hB2_le : (16 / 9 : ℝ) ≤ y ^ 2 := by
        have : (4 / 3 : ℝ) ≤ y := by simpa [B] using hyB
        nlinarith
      have hpoly_le : (1 : ℝ) + (16 / 9 : ℝ) + (16 / 9 : ℝ) ^ 2 / 2 + (16 / 9 : ℝ) ^ 3 / 6 +
          (16 / 9 : ℝ) ^ 4 / 24 + (16 / 9 : ℝ) ^ 5 / 120 ≤ Real.exp (y ^ 2) :=
        (exp_ge_quintic_of_nonneg (by norm_num)).trans (Real.exp_le_exp.mpr hB2_le)
      rw [Real.exp_neg, ← one_div]
      have hinv := one_div_le_one_div_of_le (by positivity) hpoly_le
      refine hinv.trans_eq ?_
      simp only [e_ub]; push_cast; ring
    have hf_lb : (1 - (e_ub : ℝ)) / (2 * y) ≤
        (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) := by
      have h1 : ((Real.exp (y ^ 2) - 1) / (2 * y)) * Real.exp (-y ^ 2) =
          (1 - Real.exp (-y ^ 2)) / (2 * y) := by
        have : Real.exp (y ^ 2) * Real.exp (-y ^ 2) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        field_simp [hy_pos.ne']; linarith
      have h2 : (1 - (e_ub : ℝ)) / (2 * y) ≤ (1 - Real.exp (-y ^ 2)) / (2 * y) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact h2.trans (h1 ▸ mul_le_mul_of_nonneg_right hint_z_lb (Real.exp_pos _).le)
    have hg_lb : y / (2 * y ^ 2 + 1) ≤ dawsonG (-y) := by
      have hk := Real.two_mul_div_two_mul_sq_add_one_lt_erfcx hy_pos
      have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      rw [dawsonG_eq_erfcx, neg_neg]
      have hmul := mul_lt_mul_of_pos_left hk (div_pos (Real.sqrt_pos.mpr Real.pi_pos) two_pos)
      refine hmul.le.trans_eq' ?_
      field_simp [hsqrt_ne]
    have hg_sq_lb : (y / (2 * y ^ 2 + 1)) ^ 2 ≤ (dawsonG (-y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hg_lb 2
    calc ((1 - (e_ub : ℝ)) / 2) * (y / (2 * y ^ 2 + 1) ^ 2)
        = ((1 - (e_ub : ℝ)) / (2 * y)) * (y / (2 * y ^ 2 + 1)) ^ 2 := by
          field_simp [hy_pos.ne']
      _ ≤ ((∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2)) * (dawsonG (-y)) ^ 2 :=
          mul_le_mul hf_lb hg_sq_lb (sq_nonneg _)
            (mul_nonneg (intervalIntegral.integral_nonneg hy_pos.le fun _ _ ↦ (Real.exp_pos _).le)
              (Real.exp_pos _).le)
      _ = (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) * (dawsonG (-y)) ^ 2 := by ring
  have hrat_sum : (138 / 1000 : ℚ) <
      evalRatPoly (polyAntideriv Pprod) B +
        (1 - e_ub) / 8 * (1 / (2 * B ^ 2 + 1) - 1 / (2 * 6 ^ 2 + 1)) := by
    norm_num [evalRatPoly, polyAntideriv, polyAntiderivAux, polyMul, polyAdd, polyScale,
      Pprod, P1, P2, Q, B, e_ub]
  have hreal_sum : (138 / 1000 : ℝ) < dawsonIntH 0 := by
    have h1 : (138 / 1000 : ℝ) <
        (evalRatPoly (polyAntideriv Pprod) B : ℝ) +
          (((1 - e_ub) / 8 * (1 / (2 * B ^ 2 + 1) - 1 / (2 * 6 ^ 2 + 1)) : ℚ) : ℝ) := by
      rw [← Rat.cast_add]
      have hcast : ((138 / 1000 : ℚ) : ℝ) <
          ((evalRatPoly (polyAntideriv Pprod) B +
            (1 - e_ub) / 8 * (1 / (2 * B ^ 2 + 1) - 1 / (2 * 6 ^ 2 + 1)) : ℚ) : ℝ) :=
        Rat.cast_lt.mpr hrat_sum
      simpa using hcast
    calc (138 / 1000 : ℝ)
        < (evalRatPoly (polyAntideriv Pprod) B : ℝ) +
            (((1 - e_ub) / 8 * (1 / (2 * B ^ 2 + 1) - 1 / (2 * 6 ^ 2 + 1)) : ℚ) : ℝ) := h1
      _ ≤ (∫ y in (0 : ℝ)..(B : ℝ), (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) *
              (dawsonG (-y)) ^ 2) +
            (∫ y in (B : ℝ)..6, (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) *
              (dawsonG (-y)) ^ 2) := add_le_add hpart1 hpart2
      _ = ∫ y in (0 : ℝ)..6, (∫ z in (0 : ℝ)..y, Real.exp (z ^ 2)) * Real.exp (-y ^ 2) *
            (dawsonG (-y)) ^ 2 := hsplit6.symm
      _ ≤ dawsonIntH 0 := dawsonIntH_zero_ge_box_integral
  have hrhs_ub : Real.pi * Real.log 2 / 16 < 138 / 1000 := by
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hprod : Real.pi * Real.log 2 < 3.1416 * 0.6931471808 :=
      mul_lt_mul hpi hlog.le (Real.log_pos one_lt_two) (by norm_num)
    linarith
  linarith

end Papers.arxiv_2212_01480
