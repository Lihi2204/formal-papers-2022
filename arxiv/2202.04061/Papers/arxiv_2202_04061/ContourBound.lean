module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Agterberg, Jeremias Sulam,
   "Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms",
   arXiv:2202.04061v1 (v1), https://arxiv.org/abs/2202.04061. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04061.PreliminaryBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Cauchy Contour Resolvent Bound for the Subspace Residual $T_3$

Cauchy vertical-line resolvent integral kernel estimates, spectral Sylvester perturbation bound for
$\|\Lambda^{1/2} U_J^\top (\tilde U_J \tilde U_J^\top - U_J U_J^\top)\|$, and high-probability
$2 \to \infty$ control of $T_3 = U_J U_J^\top \Sigma_{JJ} (\tilde U_J - U_J U_J^\top \tilde U_J)
\tilde\Lambda^{-1}$ for Joshua Agterberg and Jeremias Sulam, *Entrywise Recovery Guarantees for
Sparse PCA via Sparsistent Algorithms* (`arXiv:2202.04061v1`), formalized in Lean under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2202_04061.spectralNorm_diag_sqrt_mul_proj_sub_le`: deterministic spectral-norm
  bound $\|\Lambda^{1/2} U_J^\top (\tilde U_J \tilde U_J^\top - U_J U_J^\top)\| \le
  \frac{28 \sqrt{\lambda_1}}{\lambda_k - \lambda_{k+1}}
  \|U_J^\top (\hat\Sigma_{JJ} - \Sigma_{JJ})\|$ proved via Cauchy resolvent integration.
* `Papers.arxiv_2202_04061.lem_J1`: high-probability $2 \to \infty$ bound on $T_3$ at rate
  $336 C_K \mathcal{E}_3$ outside `spectralBadEvent K S Y J` of probability at most $2 p^{-4}$.
* `Papers.arxiv_2202_04061.lem_J1_inv_cube`: corollary recording the $2 p^{-3}$ failure
  probability upper bound and $1 - 2 p^{-3}$ complement probability lower bound for $2 \le p$.

## Source correspondence

* `main.tex`, Lemma 5 (, lines 775--782) and
  Section B.3 (, lines 1369--1540).

## Formalization Notes

* None in this module.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix MatrixOrder NNReal

namespace Papers.arxiv_2202_04061

/-! ### 1. Cauchy Vertical-Line Resolvent Integrals and Kernel Bounds -/

section ContourKernel

private lemma ofReal_sub_I_mul_ne_zero {u x : ℝ} (hu : u ≠ 0) :
    (u : ℂ) - Complex.I * x ≠ 0 := fun hx ↦ by
  have hre := congrArg Complex.re hx
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
  exact hu hre

private lemma ofReal_sub_ofReal_sub_I_mul_ne_zero {u a x : ℝ} (hua : u ≠ a) :
    (u : ℂ) - (a : ℂ) - Complex.I * x ≠ 0 := by
  rw [← Complex.ofReal_sub]; exact ofReal_sub_I_mul_ne_zero (sub_ne_zero.mpr hua)

private lemma continuous_inv_ofReal_sub_I_mul {u a : ℝ} (hua : u ≠ a) :
    Continuous (fun x : ℝ ↦ ((u : ℂ) - (a : ℂ) - Complex.I * x)⁻¹) :=
  Continuous.inv₀ (by fun_prop) fun _ ↦ ofReal_sub_ofReal_sub_I_mul_ne_zero hua

private lemma g_upper_bound {a η x : ℝ} (ha : 0 ≤ a) (hη : 0 < η) (hx : x ≠ 0) :
    ∀ u : ℝ, a + η ≤ u → u / Real.sqrt ((u - a) ^ 2 + x ^ 2) ≤
      if |x| ≤ Real.sqrt (a * η) then (a + η) / Real.sqrt (η ^ 2 + x ^ 2)
      else Real.sqrt ((a + η) / η) := by
  intro u hu
  have hden_pos : 0 < Real.sqrt ((u - a) ^ 2 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hu_pos : 0 ≤ u := by linarith
  have hsq_bound : u ^ 2 / ((u - a) ^ 2 + x ^ 2) ≤
      if |x| ≤ Real.sqrt (a * η) then (a + η) ^ 2 / (η ^ 2 + x ^ 2) else (a + η) / η := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, Real.sqrt_zero, zero_add]
      rw [ite_eq_right (fun h ↦ hx (abs_nonpos_iff.mp h)), div_le_div_iff₀ (by positivity) hη]
      simpa only [sub_zero] using show u ^ 2 * η ≤ η * (u ^ 2 + x ^ 2) by nlinarith [sq_nonneg x]
    · by_cases hax : |x| ≤ Real.sqrt (a * η)
      · rw [ite_eq_left hax, div_le_div_iff₀ (by positivity) (by positivity)]
        have hx2 : x ^ 2 ≤ a * η := by
          simpa only [sq_abs, Real.sq_sqrt (mul_nonneg ha hη.le)] using
            pow_le_pow_left₀ (abs_nonneg x) hax 2
        have hsub : 0 ≤ u - (a + η) := sub_nonneg.mpr hu
        have hpoly : (a + η) ^ 2 * ((u - a) ^ 2 + x ^ 2) - u ^ 2 * (η ^ 2 + x ^ 2) =
            (u - (a + η)) * ((u - (a + η)) * (a ^ 2 + 2 * a * η - x ^ 2) +
              2 * (a + η) * (a * η - x ^ 2)) := by ring
        rw [← sub_nonneg, hpoly]
        exact mul_nonneg hsub (add_nonneg (mul_nonneg hsub (by nlinarith [sub_nonneg.mpr hx2]))
          (mul_nonneg (by positivity) (sub_nonneg.mpr hx2)))
      · rw [ite_eq_right hax, div_le_div_iff₀ (by positivity) hη]
        have hx2 : a * η ≤ x ^ 2 := by
          by_contra! hlt
          exact hax ((Real.le_sqrt' (abs_pos.mpr hx)).mpr (by simpa only [sq_abs] using hlt.le))
        have hid : (a + η) * ((u - a) ^ 2 + x ^ 2) - u ^ 2 * η =
            a * (u - (a + η)) ^ 2 + (a + η) * (x ^ 2 - a * η) := by ring
        rw [← sub_nonneg, hid]
        exact add_nonneg (mul_nonneg ha (sq_nonneg _))
          (mul_nonneg (by positivity) (sub_nonneg.mpr hx2))
  split_ifs with hax
  · rw [ite_eq_left hax] at hsq_bound
    refine (sq_le_sq₀ (div_nonneg hu_pos hden_pos.le) (by positivity)).mp ?_
    rwa [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  · rw [ite_eq_right hax] at hsq_bound
    refine (sq_le_sq₀ (div_nonneg hu_pos hden_pos.le) (Real.sqrt_nonneg _)).mp ?_
    rwa [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

private lemma integral_sub_I_mul_inv_eq {u : ℝ} (hu : u ≠ 0) (R : ℝ) :
    ∫ x in (-R)..R, ((u : ℂ) - Complex.I * x)⁻¹ = ((2 * Real.arctan (R / u) : ℝ) : ℂ) := by
  have heq : ∀ x : ℝ, ((u : ℂ) - Complex.I * x)⁻¹ =
      ((u / (u ^ 2 + x ^ 2) : ℝ) : ℂ) + Complex.I * ((x / (u ^ 2 + x ^ 2) : ℝ) : ℂ) := fun x ↦ by
    have hmul : ((u : ℂ) - Complex.I * x) * ((u : ℂ) + Complex.I * x) = ((u ^ 2 + x ^ 2 : ℝ) : ℂ) :=
      by push_cast; linear_combination -(x : ℂ) ^ 2 * Complex.I_sq
    have hne : ((u ^ 2 + x ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : u ^ 2 + x ^ 2 ≠ 0)
    rw [eq_div_of_mul_eq hne ((inv_mul_eq_iff_eq_mul₀ (ofReal_sub_I_mul_ne_zero hu)).mpr hmul.symm)]
    push_cast; ring
  have hc1 : Continuous (fun x : ℝ ↦ ((u / (u ^ 2 + x ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add (continuous_pow 2)) fun _ ↦ by positivity)
  have hc2 : Continuous (fun x : ℝ ↦ Complex.I * ((x / (u ^ 2 + x ^ 2) : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.div (continuous_const.add (continuous_pow 2)) fun _ ↦ by positivity))
  simp_rw [heq]
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hint2 : ∫ x in (-R)..R, Complex.I * ((x / (u ^ 2 + x ^ 2) : ℝ) : ℂ) = 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hc := intervalIntegral.integral_comp_neg (a := -R) (b := R)
      (f := fun x : ℝ ↦ x / (u ^ 2 + x ^ 2))
    simp only [neg_neg] at hc
    rw [show (fun x : ℝ ↦ (-x) / (u ^ 2 + (-x) ^ 2)) = fun x ↦ -(x / (u ^ 2 + x ^ 2)) by
      ext x; simp [neg_div], intervalIntegral.integral_neg] at hc
    rw [show ∫ x in (-R)..R, x / (u ^ 2 + x ^ 2) = 0 by linarith, Complex.ofReal_zero, mul_zero]
  have hint1 : ∫ x in (-R)..R, ((u / (u ^ 2 + x ^ 2) : ℝ) : ℂ) =
      ((2 * Real.arctan (R / u) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal]; congr 1
    have hfn : (fun x : ℝ ↦ u / (u ^ 2 + x ^ 2)) = fun x ↦ u⁻¹ * (1 + (u⁻¹ * x) ^ 2)⁻¹ := by
      ext x
      rw [show u ^ 2 + x ^ 2 = u ^ 2 * (1 + (u⁻¹ * x) ^ 2) by field_simp [hu], div_mul_eq_div_div]
      field_simp [hu]
    rw [hfn, intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_mul_left (f := fun t : ℝ ↦ (1 + t ^ 2)⁻¹)
      (a := -R) (b := R) (c := u⁻¹) (inv_ne_zero hu)
    simp only [mul_neg, smul_eq_mul] at hsub
    rw [hsub, integral_inv_one_add_sq, Real.arctan_neg, sub_neg_eq_add, inv_mul_eq_div]
    field_simp [hu]; ring
  rw [hint1, hint2, add_zero]

private lemma integral_two_inv_sub_mul_eq {a α β : ℝ} (hα : a < α) (hβ : β < a) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ x in (-R)..R,
        (((α : ℂ) - (a : ℂ) - Complex.I * x)⁻¹ * ((β : ℂ) - (a : ℂ) - Complex.I * x)⁻¹))
      atTop (𝓝 (-(((α - β : ℝ)⁻¹ : ℂ)))) := by
  have hαβ : α - β ≠ 0 := by linarith
  have h1 : ∀ R : ℝ, (2 * Real.pi : ℂ)⁻¹ * ∫ x in (-R)..R,
        (((α : ℂ) - (a : ℂ) - Complex.I * x)⁻¹ * ((β : ℂ) - (a : ℂ) - Complex.I * x)⁻¹) =
      -(((α - β : ℝ)⁻¹ : ℂ)) * ((Real.pi : ℂ)⁻¹ *
        ((Real.arctan (R / (α - a)) + Real.arctan (R / (a - β)) : ℝ) : ℂ)) := fun R ↦ by
    let f1 : ℝ → ℂ := fun x ↦ ((α : ℂ) - (a : ℂ) - Complex.I * x)⁻¹
    let f2 : ℝ → ℂ := fun x ↦ ((β : ℂ) - (a : ℂ) - Complex.I * x)⁻¹
    have hf1_cont : Continuous f1 := continuous_inv_ofReal_sub_I_mul hα.ne'
    have hf2_cont : Continuous f2 := continuous_inv_ofReal_sub_I_mul hβ.ne
    have hpf : ∀ x : ℝ, f1 x * f2 x = (((α - β : ℝ)⁻¹ : ℂ)) * (f2 x - f1 x) := fun x ↦ by
      have hd1 := ofReal_sub_ofReal_sub_I_mul_ne_zero (x := x) hα.ne'
      have hd2 := ofReal_sub_ofReal_sub_I_mul_ne_zero (x := x) hβ.ne
      have hc : ((α - β : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hαβ
      dsimp only [f1, f2]; field_simp [hd1, hd2, hc]; push_cast; ring
    have hint_eq : ∫ x in (-R)..R, f1 x * f2 x =
        (((α - β : ℝ)⁻¹ : ℂ)) * ((∫ x in (-R)..R, f2 x) - ∫ x in (-R)..R, f1 x) := by
      rw [intervalIntegral.integral_congr fun x _ ↦ hpf x, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hf2_cont.intervalIntegrable _ _)
          (hf1_cont.intervalIntegrable _ _)]
    have hi1 := integral_sub_I_mul_inv_eq (u := α - a) (sub_ne_zero.mpr hα.ne') R
    have hi2 := integral_sub_I_mul_inv_eq (u := β - a) (sub_ne_zero.mpr hβ.ne) R
    have harg : R / (β - a) = -(R / (a - β)) := by rw [← div_neg]; congr 1; ring
    dsimp only [f1, f2] at hint_eq hi1 hi2 ⊢
    rw [hint_eq]; simp only [Complex.ofReal_sub] at hi1 hi2
    rw [hi2, hi1, harg, Real.arctan_neg]; push_cast; field_simp [Real.pi_ne_zero]; ring
  have ht1 : Tendsto (fun R : ℝ ↦ Real.arctan (R / (α - a))) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Filter.Tendsto.atTop_div_const (sub_pos.mpr hα) tendsto_id)
  have ht2 : Tendsto (fun R : ℝ ↦ Real.arctan (R / (a - β))) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Filter.Tendsto.atTop_div_const (sub_pos.mpr hβ) tendsto_id)
  have hsum : Tendsto (fun R : ℝ ↦ Real.arctan (R / (α - a)) + Real.arctan (R / (a - β)))
      atTop (𝓝 Real.pi) := by simpa [add_halves] using ht1.add ht2
  have hmul := tendsto_const_nhds (x := -(((α - β : ℝ)⁻¹ : ℂ))).mul
    (tendsto_const_nhds (x := (Real.pi : ℂ)⁻¹).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hsum))
  exact (show Tendsto _ atTop (𝓝 (-(((α - β : ℝ)⁻¹ : ℂ)))) by simpa [Real.pi_ne_zero] using hmul
    ).congr fun R ↦ (h1 R).symm

private noncomputable def contourKernel (a η x : ℝ) : ℝ :=
  (1 / Real.sqrt ((η / 2) ^ 2 + x ^ 2)) *
    ((if |x| ≤ Real.sqrt (a * η) then (a + η) / Real.sqrt (η ^ 2 + x ^ 2)
      else Real.sqrt ((a + η) / η)) ^ (1 / 2 : ℝ) / (η ^ 2 + x ^ 2) ^ (1 / 4 : ℝ))

private lemma intervalIntegrable_contourKernel {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (R : ℝ) :
    IntervalIntegrable (contourKernel a η) volume (-R) R := by
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  have hm1 : Measurable (fun x : ℝ ↦ if |x| ≤ Real.sqrt (a * η)
      then (a + η) / Real.sqrt (η ^ 2 + x ^ 2) else Real.sqrt ((a + η) / η)) :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (by fun_prop) measurable_const
  have hmK : AEStronglyMeasurable (contourKernel a η) (volume.restrict (Set.uIcc (-R) R)) :=
    ((by fun_prop : Measurable fun x : ℝ ↦ 1 / Real.sqrt ((η / 2) ^ 2 + x ^ 2)).mul
      ((hm1.pow_const (1 / 2 : ℝ)).div (by fun_prop))).aestronglyMeasurable
  refine MeasureTheory.IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hmK
    ((2 / η) * (((a + η) / η) ^ (1 / 2 : ℝ) / η ^ (1 / 2 : ℝ)))
    (ae_restrict_of_forall_mem measurableSet_uIcc fun x _ ↦ ?_)
  rw [Real.norm_of_nonneg (by dsimp only [contourKernel]; positivity)]
  have hden_a : η / 2 ≤ Real.sqrt ((η / 2) ^ 2 + x ^ 2) :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg x]))
  have hden_b : η ^ (1 / 2 : ℝ) ≤ (η ^ 2 + x ^ 2) ^ (1 / 4 : ℝ) := by
    rw [show (η : ℝ) ^ (1 / 2 : ℝ) = (η ^ 2) ^ (1 / 4 : ℝ) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]; norm_num]
    exact Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg x]) (by norm_num)
  have hnum_le : (if |x| ≤ Real.sqrt (a * η) then (a + η) / Real.sqrt (η ^ 2 + x ^ 2)
      else Real.sqrt ((a + η) / η)) ≤ (a + η) / η := by
    split_ifs
    · exact div_le_div_of_nonneg_left (by positivity) hη
        ((Real.sqrt_sq hη.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg x])))
    · refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [Real.sq_sqrt (by positivity), sq]
      exact le_mul_of_one_le_left (by positivity) ((le_div_iff₀ hη).mpr (by linarith))
  exact mul_le_mul ((div_le_div_of_nonneg_left zero_le_one (by positivity) hden_a).trans_eq
    (by ring)) (div_le_div₀ (by positivity) (Real.rpow_le_rpow (by split_ifs <;> positivity)
      hnum_le (by norm_num)) (by positivity) hden_b) (by positivity) (by positivity)

private lemma intervalIntegrable_outerMajorant {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (M : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ if |x| ≤ Real.sqrt (a * η) then 0
      else 2 * ((a + η) / η) ^ (1 / 4 : ℝ) / |x| ^ (3 / 2 : ℝ)) volume (-M) M := by
  have hs₀_pos : 0 < Real.sqrt (a * η) := Real.sqrt_pos.mpr (mul_pos ha hη)
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  have hs : AEStronglyMeasurable (fun x : ℝ ↦ if |x| ≤ Real.sqrt (a * η) then 0
      else 2 * ((a + η) / η) ^ (1 / 4 : ℝ) / |x| ^ (3 / 2 : ℝ))
      (volume.restrict (Set.uIcc (-M) M)) :=
    (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
      (measurable_const.div (continuous_abs.measurable.pow_const (3 / 2 : ℝ)))).aestronglyMeasurable
  exact MeasureTheory.IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hs
    (2 * ((a + η) / η) ^ (1 / 4 : ℝ) / Real.sqrt (a * η) ^ (3 / 2 : ℝ))
    (ae_restrict_of_forall_mem measurableSet_uIcc fun x _ ↦ by
      rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
      split_ifs with h
      · positivity
      · exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hs₀_pos _)
          (Real.rpow_le_rpow hs₀_pos.le (lt_of_not_ge h).le (by norm_num)))

private lemma integral_innerMajorant_le {a η : ℝ} (hη : 0 < η) (M : ℝ) :
    ∫ x in (-M)..M, 2 * Real.sqrt (a + η) / (η ^ 2 + x ^ 2) ≤ 12 * (Real.sqrt (a + η) / η) := by
  let g1 : ℝ → ℝ := fun x ↦ 2 * Real.sqrt (a + η) / (η ^ 2 + x ^ 2)
  have hg1_cont : Continuous g1 :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun _ ↦ by positivity
  have hg1_0M : ∫ x in (0 : ℝ)..M, g1 x =
      (2 * Real.sqrt (a + η) / η) * ∫ u in (0 : ℝ)..(M / η), (1 + u ^ 2)⁻¹ := by
    have hsub := intervalIntegral.integral_comp_mul_left (f := fun u : ℝ ↦ (1 + u ^ 2)⁻¹)
      (a := 0) (b := M) (c := η⁻¹) (inv_ne_zero hη.ne')
    simp only [mul_zero, inv_mul_eq_div, smul_eq_mul] at hsub
    have heq_fn : g1 = fun x ↦ (2 * Real.sqrt (a + η) / η ^ 2) * (1 + (x / η) ^ 2)⁻¹ := by
      ext x; dsimp only [g1]
      rw [show η ^ 2 + x ^ 2 = η ^ 2 * (1 + (x / η) ^ 2) by field_simp [hη.ne'],
        div_mul_eq_div_div, ← div_eq_mul_inv]
    change ∫ x in (0 : ℝ)..M, g1 x = _
    rw [heq_fn, intervalIntegral.integral_const_mul, hsub]; field_simp [hη.ne']
  have h0M_le : ∫ x in (0 : ℝ)..M, g1 x ≤ 2 * Real.sqrt (a + η) / η * (Real.pi / 2) := by
    rw [hg1_0M]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [integral_inv_one_add_sq, Real.arctan_zero, sub_zero]; exact (Real.arctan_lt_pi_div_two _).le
  have hneg : ∫ x in (-M)..0, g1 x = ∫ x in (0 : ℝ)..M, g1 x := by
    have hc := intervalIntegral.integral_comp_neg (f := g1) (a := -M) (b := 0)
    simp_rw [show ∀ x, g1 (-x) = g1 x by intro x; simp [g1]] at hc; simpa [neg_zero] using hc
  have hsplit : ∫ x in (-M)..M, g1 x = (∫ x in (-M)..0, g1 x) + ∫ x in (0 : ℝ)..M, g1 x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg1_cont.intervalIntegrable (-M) 0) (hg1_cont.intervalIntegrable 0 M)).symm
  calc ∫ x in (-M)..M, g1 x = 2 * ∫ x in (0 : ℝ)..M, g1 x := by rw [hsplit, hneg]; ring
    _ ≤ 2 * (2 * Real.sqrt (a + η) / η * (Real.pi / 2)) :=
        mul_le_mul_of_nonneg_left h0M_le zero_le_two
    _ = 2 * Real.pi * (Real.sqrt (a + η) / η) := by ring
    _ ≤ 12 * (Real.sqrt (a + η) / η) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)

private lemma integral_outerMajorant_le {a η : ℝ} (ha : 0 < a) (hη : 0 < η)
    (haη : 3 * η ≤ a) {M : ℝ} (hM : Real.sqrt (a * η) ≤ M) :
    ∫ x in (-M)..M, (if |x| ≤ Real.sqrt (a * η) then 0
        else 2 * ((a + η) / η) ^ (1 / 4 : ℝ) / |x| ^ (3 / 2 : ℝ)) ≤
      16 * (Real.sqrt (a + η) / η) := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  set s₀ : ℝ := Real.sqrt (a * η)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (mul_pos ha hη)
  let h2 : ℝ → ℝ := fun x ↦
    if |x| ≤ s₀ then 0 else 2 * ((a + η) / η) ^ (1 / 4 : ℝ) / |x| ^ (3 / 2 : ℝ)
  have hh2_int : IntervalIntegrable h2 volume (-M) M := intervalIntegrable_outerMajorant ha hη M
  have hsub_Icc : ∀ (u v : ℝ), -M ≤ u → u ≤ v → v ≤ M → Set.uIcc u v ⊆ Set.uIcc (-M) M :=
    fun u v h1 h2 h3 ↦ by
      rw [Set.uIcc_of_le h2, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc h1 h3
  have hint_h2_split : ∫ x in (-M)..M, h2 x =
      (∫ x in (-M)..(-s₀), h2 x) + (∫ x in (-s₀)..s₀, h2 x) + ∫ x in s₀..M, h2 x := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      (hh2_int.mono_set (hsub_Icc (-M) (-s₀) le_rfl (by linarith) (by linarith)))
      (hh2_int.mono_set (hsub_Icc (-s₀) s₀ (by linarith) (by linarith) (by linarith)))
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      (hh2_int.mono_set (hsub_Icc (-M) s₀ le_rfl (by linarith) hM))
      (hh2_int.mono_set (hsub_Icc s₀ M (by linarith) hM le_rfl))
    linarith
  have hint_mid : ∫ x in (-s₀)..s₀, h2 x = 0 := by
    have hcon : ∫ x in (-s₀)..s₀, h2 x = ∫ _ in (-s₀)..s₀, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hx; exact ite_eq_left (abs_le.mpr hx)
    rw [hcon, intervalIntegral.integral_zero]
  have hpow_int : ∫ x in s₀..M, (x ^ (3 / 2 : ℝ))⁻¹ ≤ 2 * s₀ ^ (-(1 / 2 : ℝ)) := by
    have hnot0 : (0 : ℝ) ∉ Set.uIcc s₀ M := by rw [Set.uIcc_of_le hM]; rintro ⟨h0, _⟩; linarith
    have hi := integral_rpow (a := s₀) (b := M) (r := -(3 / 2 : ℝ)) (Or.inr ⟨by norm_num, hnot0⟩)
    have hcon : ∫ x in s₀..M, (x ^ (3 / 2 : ℝ))⁻¹ = ∫ x in s₀..M, x ^ (-(3 / 2 : ℝ)) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hM] at hx; rw [Real.rpow_neg (by linarith [hx.1])]
    rw [hcon, hi, show (-(3 / 2 : ℝ)) + 1 = -(1 / 2 : ℝ) by norm_num]
    nlinarith [Real.rpow_nonneg hM0 (-(1 / 2 : ℝ))]
  have hint_pos_side : ∫ x in s₀..M, h2 x ≤ 8 * (Real.sqrt (a + η) / η) := by
    let c := 2 * ((a + η) / η) ^ (1 / 4 : ℝ)
    have hcon : ∫ x in s₀..M, h2 x = ∫ x in s₀..M, c * (x ^ (3 / 2 : ℝ))⁻¹ :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ by
        rcases eq_or_ne x s₀ with rfl | _
        · simp [Set.uIoc_of_le hM] at hx
        · rw [Set.uIoc_of_le hM] at hx
          dsimp only [h2, c]
          rw [ite_eq_right (fun hle ↦ by linarith [(abs_le.mp hle).2, hx.1]),
            abs_of_pos (by linarith [hx.1]), div_eq_mul_inv])
    rw [hcon, intervalIntegral.integral_const_mul]
    have hs0_eq : s₀ ^ (-(1 / 2 : ℝ)) = (a * η) ^ (-(1 / 4 : ℝ)) := by
      rw [show s₀ = (a * η) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _, ← Real.rpow_mul (by positivity)]
      norm_num
    have hprod_le : ((a + η) / η) ^ (1 / 4 : ℝ) * s₀ ^ (-(1 / 2 : ℝ)) ≤
        2 * (Real.sqrt (a + η) / η) := by
      have hη4 : η ^ (1 / 4 : ℝ) * η ^ (1 / 4 : ℝ) = Real.sqrt η := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hη]; norm_num
      have hinv_sqrt : (Real.sqrt η)⁻¹ = Real.sqrt η / η := by
        rw [eq_div_iff hη.ne', inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hη).ne']
        exact (Real.mul_self_sqrt hη.le).symm
      have h1 : ((a + η) / η) ^ (1 / 4 : ℝ) * (a * η) ^ (-(1 / 4 : ℝ)) =
          ((a + η) / a) ^ (1 / 4 : ℝ) * (Real.sqrt η / η) := by
        rw [Real.div_rpow (by positivity) hη.le, Real.div_rpow (by positivity) ha.le,
          Real.rpow_neg (by positivity), Real.mul_rpow ha.le hη.le, ← hinv_sqrt, ← hη4]
        simp only [div_eq_mul_inv, mul_inv]; ring
      rw [hs0_eq, h1]
      have hratio_le : ((a + η) / a) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc ((a + η) / a) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ ha]; linarith) (by norm_num)
          _ = 2 := by
              rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
      exact mul_le_mul hratio_le
        (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hη.le)
        (by positivity) (by positivity)
    calc c * ∫ x in s₀..M, (x ^ (3 / 2 : ℝ))⁻¹
        ≤ c * (2 * s₀ ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hpow_int (by positivity)
      _ = 4 * (((a + η) / η) ^ (1 / 4 : ℝ) * s₀ ^ (-(1 / 2 : ℝ))) := by dsimp only [c]; ring
      _ ≤ 4 * (2 * (Real.sqrt (a + η) / η)) := mul_le_mul_of_nonneg_left hprod_le (by norm_num)
      _ = 8 * (Real.sqrt (a + η) / η) := by ring
  have hint_neg_side : ∫ x in (-M)..(-s₀), h2 x = ∫ x in s₀..M, h2 x := by
    have hc := intervalIntegral.integral_comp_neg (f := h2) (a := -M) (b := -s₀)
    simp_rw [show ∀ x, h2 (-x) = h2 x from fun x ↦ by simp only [h2, abs_neg]] at hc; simpa using hc
  calc ∫ x in (-M)..M, h2 x
      = (∫ x in (-M)..(-s₀), h2 x) + (∫ x in (-s₀)..s₀, h2 x) + ∫ x in s₀..M, h2 x := hint_h2_split
    _ = 2 * ∫ x in s₀..M, h2 x := by rw [hint_neg_side, hint_mid]; ring
    _ ≤ 2 * (8 * (Real.sqrt (a + η) / η)) := mul_le_mul_of_nonneg_left hint_pos_side zero_le_two
    _ = 16 * (Real.sqrt (a + η) / η) := by ring

private lemma two_pi_line_integral_kernel_bound {a η : ℝ} (ha : 0 < a) (hη : 0 < η)
    (haη : 3 * η ≤ a) {M : ℝ} (hM : Real.sqrt (a * η) ≤ M) :
    ∫ x in (-M)..M, contourKernel a η x ≤ 28 * (Real.sqrt (a + η) / η) := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  let g1 : ℝ → ℝ := fun x ↦ 2 * Real.sqrt (a + η) / (η ^ 2 + x ^ 2)
  let h2 : ℝ → ℝ := fun x ↦
    if |x| ≤ Real.sqrt (a * η) then 0 else 2 * ((a + η) / η) ^ (1 / 4 : ℝ) / |x| ^ (3 / 2 : ℝ)
  have hsplit : ∀ x : ℝ, contourKernel a η x ≤ g1 x + h2 x := fun x ↦ by
    have hden4 : (1 : ℝ) / Real.sqrt ((η / 2) ^ 2 + x ^ 2) ≤ 2 / Real.sqrt (η ^ 2 + x ^ 2) := by
      have hsq : Real.sqrt (η ^ 2 + x ^ 2) / 2 ≤ Real.sqrt ((η / 2) ^ 2 + x ^ 2) := by
        rw [show Real.sqrt (η ^ 2 + x ^ 2) / 2 = Real.sqrt ((η ^ 2 + x ^ 2) / 4) by
          rw [Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))]
      linarith
    have hq_eq : Real.sqrt (η ^ 2 + x ^ 2) = (η ^ 2 + x ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hp4 : 0 < η ^ 2 + x ^ 2 := by positivity
    dsimp only [contourKernel, g1, h2]
    by_cases hax : |x| ≤ Real.sqrt (a * η)
    · rw [ite_eq_left hax, ite_eq_left hax, add_zero,
        show ((a + η) / Real.sqrt (η ^ 2 + x ^ 2)) ^ (1 / 2 : ℝ) =
          Real.sqrt (a + η) / (η ^ 2 + x ^ 2) ^ (1 / 4 : ℝ) by
            rw [Real.div_rpow (by positivity) (Real.sqrt_nonneg _), ← Real.sqrt_eq_rpow, hq_eq,
              ← Real.rpow_mul hp4.le]; norm_num]
      calc (1 / Real.sqrt ((η / 2) ^ 2 + x ^ 2)) *
            ((Real.sqrt (a + η) / (η ^ 2 + x ^ 2) ^ (1 / 4 : ℝ)) / (η ^ 2 + x ^ 2) ^ (1 / 4 : ℝ))
          ≤ (2 / Real.sqrt (η ^ 2 + x ^ 2)) * (Real.sqrt (a + η) / (η ^ 2 + x ^ 2) ^ (1 / 2 : ℝ)) :=
            mul_le_mul hden4 (le_of_eq (by rw [div_div, ← Real.rpow_add hp4]; norm_num))
              (by positivity) (by positivity)
        _ = 2 * Real.sqrt (a + η) / (η ^ 2 + x ^ 2) := by
            rw [← Real.sqrt_eq_rpow, div_mul_div_comm, Real.mul_self_sqrt hp4.le]
    · rw [ite_eq_right hax, ite_eq_right hax,
        show (Real.sqrt ((a + η) / η)) ^ (1 / 2 : ℝ) = ((a + η) / η) ^ (1 / 4 : ℝ) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num]
      have hx_pos : 0 < |x| := lt_of_le_of_lt (Real.sqrt_nonneg _) (lt_of_not_ge hax)
      have hle_abs : |x| ^ (3 / 2 : ℝ) ≤ (η ^ 2 + x ^ 2) ^ (3 / 4 : ℝ) := by
        rw [show |x| ^ (3 / 2 : ℝ) = (|x| ^ 2) ^ (3 / 4 : ℝ) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; norm_num]
        exact Real.rpow_le_rpow (by positivity) (by rw [sq_abs]; linarith [sq_nonneg η])
          (by norm_num)
      have hbd : (1 / Real.sqrt ((η / 2) ^ 2 + x ^ 2)) *
            (((a + η) / η) ^ (1 / 4 : ℝ) / (η ^ 2 + x ^ 2) ^ (1 / 4 : ℝ)) ≤
          2 * ((a + η) / η) ^ (1 / 4 : ℝ) / |x| ^ (3 / 2 : ℝ) := by
        calc (1 / Real.sqrt ((η / 2) ^ 2 + x ^ 2)) *
              (((a + η) / η) ^ (1 / 4 : ℝ) / (η ^ 2 + x ^ 2) ^ (1 / 4 : ℝ))
            ≤ (2 / Real.sqrt (η ^ 2 + x ^ 2)) *
                (((a + η) / η) ^ (1 / 4 : ℝ) / (η ^ 2 + x ^ 2) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right hden4 (by positivity)
          _ = 2 * ((a + η) / η) ^ (1 / 4 : ℝ) / (η ^ 2 + x ^ 2) ^ (3 / 4 : ℝ) := by
              rw [hq_eq, div_mul_div_comm, ← Real.rpow_add hp4]; norm_num
          _ ≤ 2 * ((a + η) / η) ^ (1 / 4 : ℝ) / |x| ^ (3 / 2 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx_pos _) hle_abs
      exact hbd.trans
        (le_add_of_nonneg_left (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hp4.le))
  have hg1_cont : Continuous g1 :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun _ ↦ by positivity
  have hg1_int : IntervalIntegrable g1 volume (-M) M := hg1_cont.intervalIntegrable (-M) M
  have hh2_int : IntervalIntegrable h2 volume (-M) M := intervalIntegrable_outerMajorant ha hη M
  calc ∫ x in (-M)..M, contourKernel a η x
      ≤ ∫ x in (-M)..M, (g1 x + h2 x) := intervalIntegral.integral_mono_on (by linarith)
          (intervalIntegrable_contourKernel ha hη M) (hg1_int.add hh2_int) fun x _ ↦ hsplit x
    _ = (∫ x in (-M)..M, g1 x) + ∫ x in (-M)..M, h2 x :=
        intervalIntegral.integral_add hg1_int hh2_int
    _ ≤ 12 * (Real.sqrt (a + η) / η) + 16 * (Real.sqrt (a + η) / η) :=
        add_le_add (integral_innerMajorant_le hη M) (integral_outerMajorant_le ha hη haη hM)
    _ = 28 * (Real.sqrt (a + η) / η) := by ring

end ContourKernel

/-! ### 2. Complex Resolvent Sylvester Perturbation Bound -/

section SylvesterContourPerturbation

private lemma tendsto_sum_finset {α ι : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℝ → α} {g : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun R ↦ ∑ i ∈ s, f i R) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma transpose_mul_eq_topEigenDiag_mul {m : Type*} [Fintype m] {k : ℕ}
    {A : Matrix m m ℝ} {V : Matrix m (Fin k) ℝ} {D : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) (hD : Dᵀ = D) (heig : A * V = V * D) : Vᵀ * A = D * Vᵀ := by
  have hAT : Aᵀ = A := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  simpa only [Matrix.transpose_mul, hAT, hD] using congrArg Matrix.transpose heig

open scoped Matrix.Norms.L2Operator in
private lemma spectralNorm_real_eq_complex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : Matrix.spectralNorm A = ‖A.map Complex.ofReal‖ := by
  have h1 : Matrix.spectralNorm A ≤ ‖A.map Complex.ofReal‖ :=
    (Matrix.spectralNorm_le_iff (norm_nonneg _)).mpr fun x ↦ by
      let z : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j ↦ (x.ofLp j : ℂ))
      have hz : ‖z‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [z, Complex.norm_real])
      have hAz : ‖(A.map Complex.ofReal).toEuclideanLin z‖ = ‖A.toEuclideanLin x‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show ((A.map Complex.ofReal).toEuclideanLin z).ofLp i =
              ((A.toEuclideanLin x).ofLp i : ℂ) by
            simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, z]
            push_cast; rfl, Complex.norm_real])
      exact hAz.symm.trans_le (((A.map Complex.ofReal).l2_opNorm_mulVec z).trans_eq (by rw [hz]))
  have h2 : ‖A.map Complex.ofReal‖ ≤ Matrix.spectralNorm A := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Matrix.spectralNorm_nonneg A) fun z ↦ ?_
    let xr : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (z.ofLp j).re)
    let xi : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (z.ofLp j).im)
    have hsplit_norm : ‖z‖ ^ 2 = ‖xr‖ ^ 2 + ‖xi‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
          Complex.normSq_apply, ← sq, ← sq]
    have hAz_norm : ‖(A.map Complex.ofReal).toEuclideanLin z‖ ^ 2 =
        ‖A.toEuclideanLin xr‖ ^ 2 + ‖A.toEuclideanLin xi‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← show (((A.map Complex.ofReal).toEuclideanLin z).ofLp i).re =
          (A.toEuclideanLin xr).ofLp i by
            simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
              Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero, xr],
        ← show (((A.map Complex.ofReal).toEuclideanLin z).ofLp i).im =
          (A.toEuclideanLin xi).ofLp i by
            simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
              Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              add_zero, xi],
        Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
        Complex.normSq_apply, ← sq, ← sq]
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Matrix.spectralNorm_nonneg A) (norm_nonneg z))).mp ?_
    change ‖(A.map Complex.ofReal).toEuclideanLin z‖ ^ 2 ≤ (Matrix.spectralNorm A * ‖z‖) ^ 2
    rw [hAz_norm, mul_pow, hsplit_norm, mul_add]
    exact add_le_add ((pow_le_pow_left₀ (norm_nonneg _)
        (Matrix.norm_toEuclideanLin_le_spectralNorm A xr) 2).trans_eq (mul_pow _ _ _))
      ((pow_le_pow_left₀ (norm_nonneg _)
        (Matrix.norm_toEuclideanLin_le_spectralNorm A xi) 2).trans_eq (mul_pow _ _ _))
  exact le_antisymm h1 h2

open scoped Matrix.Norms.L2Operator in
private lemma norm_diag_resolvent_mul_le {k d : ℕ} {μ : Fin k → ℝ} {ν : Fin d → ℝ}
    {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (hμ : ∀ r, a + η ≤ μ r)
    (hν : ∀ t, ν t ≤ a - η / 2) (HC : Matrix (Fin k) (Fin d) ℂ) (x : ℝ) :
    let DC : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun r ↦ ((Real.sqrt (μ r) : ℝ) : ℂ)
    let R1 : Matrix (Fin k) (Fin k) ℂ :=
      Matrix.diagonal fun r ↦ ((μ r : ℂ) - (a : ℂ) - Complex.I * x)⁻¹
    let R2 : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal fun t ↦ ((ν t : ℂ) - (a : ℂ) - Complex.I * x)⁻¹
    ‖DC * R1 * HC * R2‖ ≤ ‖HC‖ * contourKernel a η x := by
  intro DC R1 R2
  have h1 : ‖DC * R1 * HC * R2‖ ≤ ‖DC * R1‖ * ‖HC‖ * ‖R2‖ :=
    ((DC * R1 * HC).l2_opNorm_mul R2).trans
      (mul_le_mul_of_nonneg_right ((DC * R1).l2_opNorm_mul HC) (norm_nonneg R2))
  have hDC_R1 : ‖DC * R1‖ ≤
      (if |x| ≤ Real.sqrt (a * η) then (a + η) / Real.sqrt (η ^ 2 + x ^ 2)
        else Real.sqrt ((a + η) / η)) ^ (1 / 2 : ℝ) / (η ^ 2 + x ^ 2) ^ (1 / 4 : ℝ) := by
    rw [show DC * R1 = Matrix.diagonal fun r : Fin k ↦
        ((Real.sqrt (μ r) : ℝ) : ℂ) * ((μ r : ℂ) - (a : ℂ) - Complex.I * x)⁻¹ from
      Matrix.diagonal_mul_diagonal _ _, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (by positivity)]
    intro r
    have hlam_r : a + η ≤ μ r := hμ r
    have hlam_r_pos : 0 ≤ μ r := by linarith
    have hnorm_r : ‖((Real.sqrt (μ r) : ℝ) : ℂ) * ((μ r : ℂ) - (a : ℂ) - Complex.I * x)⁻¹‖ =
        Real.sqrt (μ r) / Real.sqrt ((μ r - a) ^ 2 + x ^ 2) := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_def, Complex.normSq_apply,
        show (((μ r : ℂ) - (a : ℂ) - Complex.I * x)).re = μ r - a by simp,
        show (((μ r : ℂ) - (a : ℂ) - Complex.I * x)).im = -x by simp,
        neg_mul_neg, ← sq, ← sq, div_eq_mul_inv]
    rw [hnorm_r]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, abs_zero]
      have hsub_pos : 0 < μ r - a := by linarith
      rw [ite_eq_left (Real.sqrt_nonneg (a * η)), Real.sqrt_sq hsub_pos.le, Real.sqrt_sq hη.le,
        Real.div_rpow (by positivity) hη.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        show (η ^ (2 : ℕ)) ^ (1 / 4 : ℝ) = Real.sqrt η by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le, Real.sqrt_eq_rpow]; norm_num,
        div_div, Real.mul_self_sqrt hη.le]
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, div_pow, Real.sq_sqrt hlam_r_pos, Real.sq_sqrt (by positivity),
        div_le_div_iff₀ (sq_pos_of_pos hsub_pos) (sq_pos_of_pos hη), ← sub_nonneg,
        show (a + η) * (μ r - a) ^ 2 - μ r * η ^ 2 =
          (μ r - (a + η)) * ((a + η) * (μ r - (a + η)) + (2 * a + η) * η) by ring]
      exact mul_nonneg (sub_nonneg.mpr hlam_r)
        (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hlam_r)) (by positivity))
    · have hg := g_upper_bound ha.le hη hx0 (μ r) hlam_r
      have hp4 : 0 < η ^ 2 + x ^ 2 := by positivity
      have hden_ge : Real.sqrt (η ^ 2 + x ^ 2) ≤ Real.sqrt ((μ r - a) ^ 2 + x ^ 2) :=
        Real.sqrt_le_sqrt (add_le_add
          ((sq_le_sq₀ hη.le (by linarith : 0 ≤ μ r - a)).mpr (by linarith : η ≤ μ r - a)) le_rfl)
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [show (Real.sqrt (μ r) / Real.sqrt ((μ r - a) ^ 2 + x ^ 2)) ^ 2 =
            (μ r / Real.sqrt ((μ r - a) ^ 2 + x ^ 2)) / Real.sqrt ((μ r - a) ^ 2 + x ^ 2) by
          rw [div_pow, Real.sq_sqrt hlam_r_pos, Real.sq_sqrt (by positivity), div_div,
            Real.mul_self_sqrt (by positivity)],
        div_pow, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by split_ifs <;> positivity),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_natCast ((η ^ 2 + x ^ 2) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hp4.le,
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      exact div_le_div₀ (by split_ifs <;> positivity) hg (Real.sqrt_pos.mpr hp4) hden_ge
  have hR2 : ‖R2‖ ≤ 1 / Real.sqrt ((η / 2) ^ 2 + x ^ 2) := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro t
    rw [norm_inv, Complex.norm_def, Complex.normSq_apply,
      show (((ν t : ℂ) - (a : ℂ) - Complex.I * x)).re = ν t - a by simp,
      show (((ν t : ℂ) - (a : ℂ) - Complex.I * x)).im = -x by simp,
      neg_mul_neg, ← sq, ← sq, one_div]
    refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
    nlinarith [hν t, sq_nonneg (a - ν t - η / 2)]
  calc ‖DC * R1 * HC * R2‖ ≤ ‖DC * R1‖ * ‖HC‖ * ‖R2‖ := h1
    _ = ‖HC‖ * (‖R2‖ * ‖DC * R1‖) := by ring
    _ ≤ ‖HC‖ * contourKernel a η x :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hR2 hDC_R1 (norm_nonneg _) (by positivity)) (norm_nonneg HC)

open scoped Matrix.Norms.L2Operator in
private lemma spectralNorm_diag_sqrt_sylvester_le {k d : ℕ} {μ : Fin k → ℝ} {ν : Fin d → ℝ}
    {X H : Matrix (Fin k) (Fin d) ℝ} {lam1 lamk lamkp1 : ℝ}
    (hlamkp1_nn : 0 ≤ lamkp1) (hlam1_ge : lamk ≤ lam1) (hgap : 0 < lamk - lamkp1)
    (hμ : ∀ r, lamk ≤ μ r) (hν : ∀ t, ν t ≤ lamkp1 + (lamk - lamkp1) / 8)
    (hSyl : ∀ r t, (μ r - ν t) * X r t = -H r t) :
    Matrix.spectralNorm (Matrix.diagonal (fun r ↦ Real.sqrt (μ r)) * X) ≤
      (20 * Real.sqrt lam1 / (lamk - lamkp1)) * Matrix.spectralNorm H := by
  let D_sqrt : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun r ↦ Real.sqrt (μ r)
  let η : ℝ := (lamk - lamkp1) / 4
  let a : ℝ := lamk - η
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have ha_ge : 3 * η ≤ a := by dsimp only [a, η]; linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  have ha_add_η : a + η = lamk := by dsimp only [a]; ring
  have htop_ge : ∀ r, a + η ≤ μ r := fun r ↦ ha_add_η.symm ▸ hμ r
  have hbot_le : ∀ t, ν t ≤ a - η / 2 := fun t ↦ (hν t).trans (by dsimp only [a, η]; linarith)
  let HC : Matrix (Fin k) (Fin d) ℂ := H.map Complex.ofReal
  let DC : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun r ↦ ((Real.sqrt (μ r) : ℝ) : ℂ)
  let R1 : ℝ → Matrix (Fin k) (Fin k) ℂ :=
    fun x ↦ Matrix.diagonal fun r ↦ ((μ r : ℂ) - (a : ℂ) - Complex.I * x)⁻¹
  let R2 : ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun x ↦ Matrix.diagonal fun t ↦ ((ν t : ℂ) - (a : ℂ) - Complex.I * x)⁻¹
  let G : ℝ → Matrix (Fin k) (Fin d) ℂ := fun x ↦ DC * R1 x * HC * R2 x
  have hG_entry : ∀ (x : ℝ) (r : Fin k) (t : Fin d), G x r t = (Real.sqrt (μ r) * H r t : ℂ) *
      (((μ r : ℂ) - (a : ℂ) - Complex.I * x)⁻¹ * ((ν t : ℂ) - (a : ℂ) - Complex.I * x)⁻¹) :=
    fun x r t ↦ by
      dsimp only [G]
      rw [show DC * R1 x = Matrix.diagonal fun q : Fin k ↦
        ((Real.sqrt (μ q) : ℝ) : ℂ) * ((μ q : ℂ) - (a : ℂ) - Complex.I * x)⁻¹ from
          Matrix.diagonal_mul_diagonal _ _]
      simp only [R2, HC, Matrix.mul_apply, Matrix.map_apply]
      rw [Finset.sum_eq_single t (fun l _ hl ↦ by simp [Matrix.diagonal_apply_ne _ hl])
          (fun h ↦ absurd (Finset.mem_univ t) h),
        Finset.sum_eq_single r (fun l _ hl ↦ by simp [Matrix.diagonal_apply_ne _ hl.symm])
          (fun h ↦ absurd (Finset.mem_univ r) h),
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      ring
  have hG_cont : Continuous G := by
    refine continuous_pi fun r ↦ continuous_pi fun t ↦ ?_
    rw [show (fun x : ℝ ↦ G x r t) = fun x : ℝ ↦ (Real.sqrt (μ r) * H r t : ℂ) *
      (((μ r : ℂ) - (a : ℂ) - Complex.I * (x : ℂ))⁻¹ *
        ((ν t : ℂ) - (a : ℂ) - Complex.I * (x : ℂ))⁻¹) from funext fun x ↦ hG_entry x r t]
    exact continuous_const.mul ((continuous_inv_ofReal_sub_I_mul (by linarith [htop_ge r])).mul
      (continuous_inv_ofReal_sub_I_mul (by linarith [hbot_le t])))
  have hEntry_tendsto : ∀ (r : Fin k) (t : Fin d),
      Tendsto (fun R : ℝ ↦ ((2 * Real.pi : ℂ)⁻¹ • ∫ x in (-R)..R, G x) r t) atTop
        (𝓝 ((D_sqrt * X).map Complex.ofReal r t)) := fun r t ↦ by
    have hcoord : ∀ R : ℝ, ((2 * Real.pi : ℂ)⁻¹ • ∫ x in (-R)..R, G x) r t =
        (Real.sqrt (μ r) * H r t : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * ∫ x in (-R)..R,
          (((μ r : ℂ) - (a : ℂ) - Complex.I * x)⁻¹ * ((ν t : ℂ) - (a : ℂ) - Complex.I * x)⁻¹)) :=
      fun R ↦ by
        let ev : Matrix (Fin k) (Fin d) ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ M r t, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hcomp :=
          (ev.intervalIntegral_comp_comm (hG_cont.intervalIntegrable (μ := volume) (-R) R)).symm
        change (2 * Real.pi : ℂ)⁻¹ * (∫ x in (-R)..R, G x) r t = _
        rw [show (∫ x in (-R)..R, G x) r t = ∫ x in (-R)..R, G x r t from hcomp]
        simp_rw [fun x ↦ hG_entry x r t, intervalIntegral.integral_const_mul]; ring
    simp_rw [hcoord]
    have hdiff_ne : μ r - ν t ≠ 0 := by linarith [htop_ge r, hbot_le t]
    have hDX_rt : (D_sqrt * X).map Complex.ofReal r t = ((Real.sqrt (μ r) * X r t : ℝ) : ℂ) := by
      simp only [D_sqrt, Matrix.map_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single r (fun l _ hl ↦ by simp [Matrix.diagonal_apply_ne _ hl.symm])
        (fun h ↦ absurd (Finset.mem_univ r) h), Matrix.diagonal_apply_eq]
    have hX_rt : X r t = -H r t / (μ r - ν t) :=
      eq_div_of_mul_eq hdiff_ne (by rw [mul_comm]; exact hSyl r t)
    have heq_lim : (D_sqrt * X).map Complex.ofReal r t =
        (Real.sqrt (μ r) * H r t : ℂ) * (-(((μ r - ν t : ℝ)⁻¹ : ℂ))) := by
      rw [hDX_rt, hX_rt]; push_cast; field_simp [hdiff_ne]
    rw [heq_lim]
    exact tendsto_const_nhds.mul (integral_two_inv_sub_mul_eq (a := a) (α := μ r) (β := ν t)
      (by linarith [htop_ge r]) (by linarith [hbot_le t]))
  rw [show Matrix.diagonal (fun r ↦ Real.sqrt (μ r)) = D_sqrt from rfl,
    spectralNorm_real_eq_complex, spectralNorm_real_eq_complex, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let T : ℝ → Matrix (Fin k) (Fin d) ℂ := fun R ↦ (2 * Real.pi : ℂ)⁻¹ • ∫ x in (-R)..R, G x
  have hT_vec_tendsto : Tendsto (fun R : ℝ ↦ ‖(T R).toEuclideanLin v‖) atTop
      (𝓝 ‖((D_sqrt * X).map Complex.ofReal).toEuclideanLin v‖) := by
    have hsq : Tendsto (fun R : ℝ ↦ ‖(T R).toEuclideanLin v‖ ^ 2) atTop
        (𝓝 (‖((D_sqrt * X).map Complex.ofReal).toEuclideanLin v‖ ^ 2)) := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      refine tendsto_sum_finset Finset.univ fun r _ ↦ ?_
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      exact ((tendsto_sum_finset Finset.univ fun t _ ↦
        (hEntry_tendsto r t).mul_const (v.ofLp t)).norm).pow 2
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  refine le_of_tendsto hT_vec_tendsto
    (Filter.eventually_atTop.mpr ⟨Real.sqrt (a * η), fun R hR ↦ ?_⟩)
  refine ((T R).l2_opNorm_mulVec v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  have hnorm_T : ‖T R‖ ≤ (2 * Real.pi)⁻¹ * ∫ x in (-R)..R, ‖G x‖ := by
    dsimp only [T]
    rw [norm_smul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm
      (by linarith [(Real.sqrt_nonneg _).trans hR])) (by positivity)
  have hint_norm_le : ∫ x in (-R)..R, ‖G x‖ ≤ ‖HC‖ * (28 * (Real.sqrt (a + η) / η)) := by
    have h1 : ∫ x in (-R)..R, ‖G x‖ ≤ ∫ x in (-R)..R, ‖HC‖ * contourKernel a η x :=
      intervalIntegral.integral_mono_on (by linarith [(Real.sqrt_nonneg _).trans hR])
        (hG_cont.norm.intervalIntegrable _ _)
        ((intervalIntegrable_contourKernel ha_pos hη_pos R).const_mul _)
        fun x _ ↦ norm_diag_resolvent_mul_le ha_pos hη_pos htop_ge hbot_le HC x
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (two_pi_line_integral_kernel_bound ha_pos hη_pos ha_ge hR) (norm_nonneg HC))
  have hconst_le : (2 * Real.pi)⁻¹ * (28 * (Real.sqrt (a + η) / η)) ≤
      20 * Real.sqrt lam1 / (lamk - lamkp1) := by
    have hlam_sq : Real.sqrt (a + η) ≤ Real.sqrt lam1 :=
      Real.sqrt_le_sqrt (ha_add_η.symm ▸ hlam1_ge)
    rw [show lamk - lamkp1 = 4 * η by dsimp only [η]; ring]
    have h1 : (2 * Real.pi)⁻¹ * (28 * (Real.sqrt (a + η) / η)) ≤
        (2 * 3)⁻¹ * (28 * (Real.sqrt lam1 / η)) :=
      mul_le_mul (inv_anti₀ (by norm_num) (by linarith [Real.pi_gt_three]))
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlam_sq hη_pos.le) (by norm_num))
        (by positivity) (by positivity)
    refine h1.trans ?_
    rw [show (2 * 3 : ℝ)⁻¹ = 1 / 6 by norm_num,
      show 20 * Real.sqrt lam1 / (4 * η) = 5 * (Real.sqrt lam1 / η) by
        rw [div_mul_eq_div_div]; ring]
    linarith [div_nonneg (Real.sqrt_nonneg lam1) hη_pos.le]
  calc ‖T R‖ ≤ (2 * Real.pi)⁻¹ * ∫ x in (-R)..R, ‖G x‖ := hnorm_T
    _ ≤ (2 * Real.pi)⁻¹ * (‖HC‖ * (28 * (Real.sqrt (a + η) / η))) :=
        mul_le_mul_of_nonneg_left hint_norm_le (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (28 * (Real.sqrt (a + η) / η))) * ‖HC‖ := by ring
    _ ≤ (20 * Real.sqrt lam1 / (lamk - lamkp1)) * ‖HC‖ :=
        mul_le_mul_of_nonneg_right hconst_le (norm_nonneg HC)

/-- Deterministic spectral-norm bound for weighted projector differences, proved under standard
Lean axioms via Cauchy vertical-line resolvent integration: if $U$ is a $J$-sparse leading
$k$-eigenframe of positive-semidefinite $\Sigma$ with positive eigengap
$\lambda_k(\Sigma) - \lambda_{k+1}(\Sigma) > 0$, and $\tilde U_J$ is a leading $k$-eigenframe of
positive-semidefinite $\hat S_{JJ}$ with
$\lambda_{k+1}(\hat S_{JJ}) \le \lambda_{k+1}(\Sigma) +
(\lambda_k(\Sigma) - \lambda_{k+1}(\Sigma)) / 8$, then
$\|\Lambda^{1/2} U_J^\top (\tilde U_J \tilde U_J^\top - U_J U_J^\top)\| \le
\frac{28 \sqrt{\lambda_1(\Sigma)}}{\lambda_k(\Sigma) - \lambda_{k+1}(\Sigma)}
\|U_J^\top (\hat S_{JJ} - \Sigma_{JJ})\|$. -/
theorem spectralNorm_diag_sqrt_mul_proj_sub_le {p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ} (hU : IsSparseLeadingEigenframe S J k U)
    {hatS_JJ : Matrix J J ℝ} (hhat_psd : hatS_JJ.PosSemidef)
    {Utilde_J : Matrix J (Fin k) ℝ} (hUt : IsLeadingEigenframe hatS_JJ k Utilde_J)
    (hgap : 0 < eigenval S (k - 1) - eigenval S k)
    (hhat_kp1 : eigenval hatS_JJ k ≤ eigenval S k + (eigenval S (k - 1) - eigenval S k) / 8) :
    let U_J := restrictRows J U
    let S_JJ := S.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)
    let D_sqrt := Matrix.diagonal fun r : Fin k ↦ Real.sqrt (eigenval S r.val)
    Matrix.spectralNorm (D_sqrt * U_Jᵀ * (Utilde_J * Utilde_Jᵀ - U_J * U_Jᵀ)) ≤
      (28 * Real.sqrt (eigenval S 0) / (eigenval S (k - 1) - eigenval S k)) *
        Matrix.spectralNorm (U_Jᵀ * (hatS_JJ - S_JJ)) := by
  intro U_J S_JJ D_sqrt
  have hUJ : IsLeadingEigenframe S_JJ k U_J := isLeadingEigenframe_restrictRows hU
  have hS : S_JJ.IsHermitian := (hU.1.submatrix Subtype.val).isHermitian
  obtain ⟨Utperp, hUtp_orth, hUt_Utp, hsum_Ut, hhat_decomp⟩ := hUt.exists_compl_spectral_decomp rfl
  let d : ℕ := Fintype.card J - k
  have hP_compl : U_Jᵀ * (Utilde_J * Utilde_Jᵀ - U_J * U_Jᵀ) = -(U_Jᵀ * Utperp) * Utperpᵀ := by
    have hP_proj : U_Jᵀ * (Utilde_J * Utilde_Jᵀ - U_J * U_Jᵀ) =
        U_Jᵀ * (Utilde_J * Utilde_Jᵀ) - U_Jᵀ := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc U_Jᵀ U_J U_Jᵀ,
        Matrix.isOrthonormalCols_iff.mp hUJ.2.1, Matrix.one_mul]
    calc U_Jᵀ * (Utilde_J * Utilde_Jᵀ - U_J * U_Jᵀ)
        = U_Jᵀ * (Utilde_J * Utilde_Jᵀ - 1) := by rw [hP_proj, Matrix.mul_sub, Matrix.mul_one]
      _ = -(U_Jᵀ * Utperp) * Utperpᵀ := by
          rw [show Utilde_J * Utilde_Jᵀ - 1 = -(Utperp * Utperpᵀ) by rw [← hsum_Ut]; abel,
            Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  let D_perp : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal fun t : Fin d ↦ eigenval hatS_JJ (k + t.val)
  have hUtp_eig : hatS_JJ * Utperp = Utperp * D_perp := by
    calc hatS_JJ * Utperp
        = (Utilde_J * topEigenDiag hatS_JJ k * Utilde_Jᵀ + Utperp * D_perp * Utperpᵀ) * Utperp := by
          rw [← hhat_decomp]
      _ = Utilde_J * topEigenDiag hatS_JJ k * (Utilde_Jᵀ * Utperp) +
            Utperp * D_perp * (Utperpᵀ * Utperp) := by simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = Utperp * D_perp := by
          rw [hUt_Utp, Matrix.isOrthonormalCols_iff.mp hUtp_orth, Matrix.mul_zero, zero_add,
            Matrix.mul_one]
  have hUJ_T : U_Jᵀ * S_JJ = topEigenDiag S k * U_Jᵀ :=
    transpose_mul_eq_topEigenDiag_mul hS (by rw [topEigenDiag_def, Matrix.diagonal_transpose])
      (submatrix_mul_restrictRows_eq hU)
  let X : Matrix (Fin k) (Fin d) ℝ := U_Jᵀ * Utperp
  let H : Matrix (Fin k) (Fin d) ℝ := U_Jᵀ * (hatS_JJ - S_JJ) * Utperp
  have hSyl : ∀ r : Fin k, ∀ t : Fin d,
      (eigenval S r.val - eigenval hatS_JJ (k + t.val)) * X r t = -H r t := fun r t ↦ by
    have hmat : topEigenDiag S k * X - X * D_perp = -H := by
      calc topEigenDiag S k * X - X * D_perp
          = (topEigenDiag S k * U_Jᵀ) * Utperp - U_Jᵀ * (Utperp * D_perp) := by
            simp only [X, Matrix.mul_assoc]
        _ = (U_Jᵀ * S_JJ) * Utperp - U_Jᵀ * (hatS_JJ * Utperp) := by rw [← hUJ_T, ← hUtp_eig]
        _ = -H := by simp only [H, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    have hentry := congrFun (congrFun hmat r) t
    simp only [topEigenDiag_def, D_perp, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.mul_apply] at hentry
    rw [Finset.sum_eq_single r (fun l _ hl ↦ by simp [Matrix.diagonal_apply_ne _ hl.symm])
        (fun h ↦ absurd (Finset.mem_univ r) h),
      Finset.sum_eq_single t (fun l _ hl ↦ by simp [Matrix.diagonal_apply_ne _ hl])
        (fun h ↦ absurd (Finset.mem_univ t) h),
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hentry
    linarith
  have hS_top_ge : ∀ r : Fin k, eigenval S (k - 1) ≤ eigenval S r.val :=
    fun r ↦ eigenval_antitone hU.1 (by have := r.isLt; omega)
  have hbot : ∀ t : Fin d, eigenval hatS_JJ (k + t.val) ≤
      eigenval S k + (eigenval S (k - 1) - eigenval S k) / 8 :=
    fun t ↦ (eigenval_antitone hhat_psd (Nat.le_add_right k t.val)).trans hhat_kp1
  have hDX28 : Matrix.spectralNorm (D_sqrt * X) ≤
      (28 * Real.sqrt (eigenval S 0) / (eigenval S (k - 1) - eigenval S k)) *
        Matrix.spectralNorm H :=
    (spectralNorm_diag_sqrt_sylvester_le (eigenval_nonneg_of_posSemidef hU.1 k)
      (eigenval_antitone hU.1 (Nat.zero_le _)) hgap hS_top_ge hbot hSyl).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg (eigenval S 0)]) hgap.le)
        (Matrix.spectralNorm_nonneg _))
  have hc_nn : 0 ≤ 28 * Real.sqrt (eigenval S 0) / (eigenval S (k - 1) - eigenval S k) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hgap.le
  calc Matrix.spectralNorm (D_sqrt * U_Jᵀ * (Utilde_J * Utilde_Jᵀ - U_J * U_Jᵀ))
      = Matrix.spectralNorm ((D_sqrt * X) * Utperpᵀ) := by
          rw [Matrix.mul_assoc D_sqrt, hP_compl, show D_sqrt * (-(U_Jᵀ * Utperp) * Utperpᵀ) =
            -((D_sqrt * X) * Utperpᵀ) by simp only [X, Matrix.mul_neg, Matrix.neg_mul,
              Matrix.mul_assoc], Matrix.spectralNorm_neg]
    _ ≤ Matrix.spectralNorm (D_sqrt * X) * Matrix.spectralNorm Utperpᵀ :=
          Matrix.spectralNorm_mul_le _ _
    _ ≤ ((28 * Real.sqrt (eigenval S 0) / (eigenval S (k - 1) - eigenval S k)) *
          Matrix.spectralNorm H) * 1 := by
          rw [Matrix.spectralNorm_transpose]
          exact mul_le_mul hDX28 hUtp_orth.spectralNorm_le_one (Matrix.spectralNorm_nonneg _)
            (mul_nonneg hc_nn (Matrix.spectralNorm_nonneg _))
    _ ≤ (28 * Real.sqrt (eigenval S 0) / (eigenval S (k - 1) - eigenval S k)) *
          (Matrix.spectralNorm (U_Jᵀ * (hatS_JJ - S_JJ)) * 1) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left ((Matrix.spectralNorm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left hUtp_orth.spectralNorm_le_one
              (Matrix.spectralNorm_nonneg _))) hc_nn
    _ = (28 * Real.sqrt (eigenval S 0) / (eigenval S (k - 1) - eigenval S k)) *
          Matrix.spectralNorm (U_Jᵀ * (hatS_JJ - S_JJ)) := by rw [mul_one]

end SylvesterContourPerturbation

/-! ### 3. High-Probability $2 \to \infty$ Bound on $T_3$ -/

section SubspaceResidualBound

variable {Ω : Type*} [MeasurableSpace Ω]

/-- High-probability $2 \to \infty$ bound on the subspace residual
$T_3 = U_J U_J^\top \Sigma_{JJ} (\tilde U_J - U_J U_J^\top \tilde U_J) \tilde\Lambda^{-1}$ under
`AssumptionDimensions`, `AssumptionRandomness`, and `AssumptionEigenvalues` at threshold
`spectralConcRadius K S J n`, proved under standard Lean axioms: `spectralBadEvent K S Y J` is
measurable with probability at most $2 p^{-4}$, and outside `spectralBadEvent K S Y J`,
$\|U_J U_J^\top \Sigma_{JJ} (\tilde U_J - U_J U_J^\top \tilde U_J) \tilde\Lambda^{-1}\|_{2 \to
\infty} \le 336 C_K\,\mathcal{E}_3$. -/
theorem lem_J1 {P : Measure Ω} {n p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ} {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card) (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε) :
    MeasurableSet (spectralBadEvent K S Y J) ∧
      P.real (spectralBadEvent K S Y J) ≤ 2 * ((p : ℝ) ^ 4)⁻¹ ∧
      ∀ ω ∉ spectralBadEvent K S Y J,
        let U_J := restrictRows J U
        let S_JJ := S.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)
        let hatS_JJ := (sampleCov S Y ω).submatrix (Subtype.val : J → Fin p)
          (Subtype.val : J → Fin p)
        let tildeLam := topEigenDiag hatS_JJ k
        (U_J * U_Jᵀ * S_JJ * (tildeUJ S Y J k ω - U_J * U_Jᵀ * tildeUJ S Y J k ω) *
            tildeLam⁻¹).maxRowEuclideanNorm ≤ 336 * specConcConst K * errTerm3 S J n k U := by
  obtain ⟨hn, hp, hk1, hks, hJn, hlogn⟩ := hdim
  have hspec := lem_spectral_bound hn hp hrand.2 hrand.1.1 hJn hlogn
  refine ⟨hspec.1, hspec.2, fun ω hω ↦ ?_⟩
  intro U_J S_JJ hatS_JJ tildeLam
  have hconc := notMem_spectralBadEvent_iff.mp hω
  have hhat_psd : (sampleCov S Y ω).PosSemidef := sampleCov_posSemidef S Y ω
  have hhatJJ_psd : hatS_JJ.PosSemidef := hhat_psd.submatrix Subtype.val
  have hSJJ_psd : S_JJ.PosSemidef := hrand.1.1.submatrix Subtype.val
  obtain ⟨hgap_pos, _, hlamk_pos, _, _, h3_gap, _, _, hweyl_k, _⟩ :=
    eigengaps_deterministic hk1 hrand.1 hhat_psd.isHermitian hconc heig.1 heig.2.1 heig.2.2
  have hhat_kp1 : eigenval hatS_JJ k ≤ eigenval S k + (eigenval S (k - 1) - eigenval S k) / 8 := by
    linarith [(abs_le.mp hweyl_k).2, eigenval_submatrix_le hrand.1.1 J k]
  have hUJ_lead := isLeadingEigenframe_restrictRows hrand.1
  have hUt_lead : IsLeadingEigenframe hatS_JJ k (tildeUJ S Y J k ω) := by
    rw [tildeUJ_def]
    exact isLeadingEigenframe_leadingEigenframe hhatJJ_psd.isHermitian
      (by rw [Fintype.card_coe]; exact hks)
  let D_sqrt : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.diagonal fun r : Fin k ↦ Real.sqrt (eigenval S r.val)
  have hbound_det := spectralNorm_diag_sqrt_mul_proj_sub_le hrand.1 hhatJJ_psd hUt_lead
    hgap_pos hhat_kp1
  have hhat_top_ge : ∀ j : Fin k, eigenval S (k - 1) / 4 ≤ eigenval hatS_JJ j.val :=
    fun j ↦ h3_gap.trans (eigenval_antitone hhatJJ_psd (by have := j.isLt; omega))
  have htildeInv_norm : Matrix.spectralNorm tildeLam⁻¹ ≤ (eigenval S (k - 1) / 4)⁻¹ :=
    (topEigenDiag_inv_props (div_pos hlamk_pos (by norm_num)) hhat_top_ge).2.1
  have hrow_bd := restrictRows_mul_sqrt_eigenval_maxRowEuclideanNorm_le hrand.1
  have hLam_fac : topEigenDiag S k = D_sqrt * D_sqrt := by
    dsimp only [D_sqrt]; rw [topEigenDiag_def, Matrix.diagonal_mul_diagonal]
    congr 1; funext j
    exact (Real.mul_self_sqrt (eigenval_nonneg_of_posSemidef hrand.1.1 j.val)).symm
  have hUJ_T_S : U_Jᵀ * S_JJ = topEigenDiag S k * U_Jᵀ :=
    transpose_mul_eq_topEigenDiag_mul hSJJ_psd.isHermitian
      (by rw [topEigenDiag_def, Matrix.diagonal_transpose]) (submatrix_mul_restrictRows_eq hrand.1)
  let Wt := tildeUJ S Y J k ω
  have hT3_eq : U_J * U_Jᵀ * S_JJ * (Wt - U_J * U_Jᵀ * Wt) * tildeLam⁻¹ =
      (U_J * D_sqrt) * (D_sqrt * U_Jᵀ * (Wt * Wtᵀ - U_J * U_Jᵀ) * Wt * tildeLam⁻¹) := by
    have hdiff_id : (Wt * Wtᵀ - U_J * U_Jᵀ) * Wt = Wt - U_J * U_Jᵀ * Wt := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hUt_lead.2.1,
        Matrix.mul_one]
    calc U_J * U_Jᵀ * S_JJ * (Wt - U_J * U_Jᵀ * Wt) * tildeLam⁻¹
        = U_J * (U_Jᵀ * S_JJ) * (Wt - U_J * U_Jᵀ * Wt) * tildeLam⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = U_J * (D_sqrt * D_sqrt * U_Jᵀ) * ((Wt * Wtᵀ - U_J * U_Jᵀ) * Wt) * tildeLam⁻¹ := by
          rw [hUJ_T_S, hLam_fac, hdiff_id]
      _ = (U_J * D_sqrt) * (D_sqrt * U_Jᵀ * (Wt * Wtᵀ - U_J * U_Jᵀ) * Wt * tildeLam⁻¹) := by
          simp only [Matrix.mul_assoc]
  have h1 : (U_J * U_Jᵀ * S_JJ * (Wt - U_J * U_Jᵀ * Wt) * tildeLam⁻¹).maxRowEuclideanNorm ≤
      (U_J * D_sqrt).maxRowEuclideanNorm *
        (Matrix.spectralNorm (D_sqrt * U_Jᵀ * (Wt * Wtᵀ - U_J * U_Jᵀ)) *
          Matrix.spectralNorm Wt * Matrix.spectralNorm tildeLam⁻¹) := by
    rw [hT3_eq]
    exact (maxRowEuclideanNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _)))
      (Matrix.maxRowEuclideanNorm_nonneg _))
  have hdiff_norm : Matrix.spectralNorm (U_Jᵀ * (hatS_JJ - S_JJ)) ≤ spectralConcRadius K S J n := by
    have hsub_eq : hatS_JJ - S_JJ =
        (sampleCov S Y ω - S).submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p) := by
      ext i j; simp [hatS_JJ, S_JJ]
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    rw [Matrix.spectralNorm_transpose]
    exact (mul_le_mul_of_nonneg_right hUJ_lead.2.1.spectralNorm_le_one
      (Matrix.spectralNorm_nonneg _)).trans (by rw [one_mul, hsub_eq]; exact hconc)
  have hK_nn : 0 ≤ specConcConst K := by rw [specConcConst_def]; positivity
  have hS0_nn : 0 ≤ eigenval S 0 := eigenval_nonneg_of_posSemidef hrand.1.1 0
  have hdet_prod : Matrix.spectralNorm (D_sqrt * U_Jᵀ * (Wt * Wtᵀ - U_J * U_Jᵀ)) ≤
      84 * specConcConst K *
        (Real.sqrt (eigenval S 0) * eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
        Real.sqrt ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
    have h3 := sqrt_div_add_sqrt_log_div_le_three_mul (hk1.trans hks) hp hn
    calc Matrix.spectralNorm (D_sqrt * U_Jᵀ * (Wt * Wtᵀ - U_J * U_Jᵀ))
        ≤ (28 * Real.sqrt (eigenval S 0) / (eigenval S (k - 1) - eigenval S k)) *
            spectralConcRadius K S J n :=
          hbound_det.trans (mul_le_mul_of_nonneg_left hdiff_norm (by positivity))
      _ ≤ (28 * Real.sqrt (eigenval S 0) / (eigenval S (k - 1) - eigenval S k)) *
            (specConcConst K * eigenval S 0 *
              (3 * Real.sqrt ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)))) := by
          rw [spectralConcRadius_def]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 (mul_nonneg hK_nn hS0_nn)) (by positivity)
      _ = 84 * specConcConst K *
            (Real.sqrt (eigenval S 0) * eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
            Real.sqrt ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by ring
  calc (U_J * U_Jᵀ * S_JJ * (Wt - U_J * U_Jᵀ * Wt) * tildeLam⁻¹).maxRowEuclideanNorm
      ≤ min (Real.sqrt (maxEntryNorm S)) (Real.sqrt (eigenval S 0) * U.maxRowEuclideanNorm) *
          (84 * specConcConst K *
            (Real.sqrt (eigenval S 0) * eigenval S 0 / (eigenval S (k - 1) - eigenval S k)) *
            Real.sqrt ((J.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) *
            1 * (eigenval S (k - 1) / 4)⁻¹) :=
        h1.trans (mul_le_mul hrow_bd (mul_le_mul (mul_le_mul hdet_prod
          hUt_lead.2.1.spectralNorm_le_one (Matrix.spectralNorm_nonneg _) (by positivity))
            htildeInv_norm (Matrix.spectralNorm_nonneg _) (by positivity))
          (mul_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))
            (Matrix.spectralNorm_nonneg _))
          (le_min (Real.sqrt_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) U.maxRowEuclideanNorm_nonneg)))
    _ = 336 * specConcConst K * errTerm3 S J n k U := by
        rw [errTerm3_def, reducedCondNum_def, inv_div]; ring

/-- Cubic-tail corollary of `lem_J1` under standard Lean axioms: under `AssumptionDimensions`,
`AssumptionRandomness`, and `AssumptionEigenvalues` at threshold `spectralConcRadius K S J n`,
`spectralBadEvent K S Y J` has probability at most $2 p^{-3}$ (since $2 p^{-4} \le 2 p^{-3}$ for
$2 \le p$), its complement has probability at least $1 - 2 p^{-3}$, and every outcome outside
`spectralBadEvent K S Y J` satisfies the $336 C_K\,\mathcal{E}_3$ row-norm bound on $T_3$. -/
theorem lem_J1_inv_cube {P : Measure Ω} {n p k : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {U : Matrix (Fin p) (Fin k) ℝ} {Y : Fin n → Fin p → Ω → ℝ} {K ε : ℝ}
    (hdim : AssumptionDimensions n p k J.card) (hrand : AssumptionRandomness P K S J k U Y)
    (heig : AssumptionEigenvalues S k (spectralConcRadius K S J n) ε) :
    MeasurableSet (spectralBadEvent K S Y J) ∧
      P.real (spectralBadEvent K S Y J) ≤ 2 * ((p : ℝ) ^ 3)⁻¹ ∧
      1 - 2 * ((p : ℝ) ^ 3)⁻¹ ≤ P.real (spectralBadEvent K S Y J)ᶜ ∧
      ∀ ω ∉ spectralBadEvent K S Y J,
        let U_J := restrictRows J U
        let S_JJ := S.submatrix (Subtype.val : J → Fin p) (Subtype.val : J → Fin p)
        let hatS_JJ := (sampleCov S Y ω).submatrix (Subtype.val : J → Fin p)
          (Subtype.val : J → Fin p)
        let tildeLam := topEigenDiag hatS_JJ k
        (U_J * U_Jᵀ * S_JJ * (tildeUJ S Y J k ω - U_J * U_Jᵀ * tildeUJ S Y J k ω) *
            tildeLam⁻¹).maxRowEuclideanNorm ≤ 336 * specConcConst K * errTerm3 S J n k U := by
  obtain ⟨hmeas, hprob4, hbd⟩ := lem_J1 hdim hrand heig
  have hp2 : 2 ≤ p := hdim.2.1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hprob3 : P.real (spectralBadEvent K S Y J) ≤ 2 * ((p : ℝ) ^ 3)⁻¹ :=
    hprob4.trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos (by positivity) 3) (pow_le_pow_right₀ hp1 (by omega))) zero_le_two)
  have : IsProbabilityMeasure P := hrand.2.isProbabilityMeasure
  have hc : P.real (spectralBadEvent K S Y J)ᶜ = 1 - P.real (spectralBadEvent K S Y J) := by
    rw [Measure.real, Measure.real, prob_compl_eq_one_sub hmeas,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  exact ⟨hmeas, hprob3, by linarith, hbd⟩

end SubspaceResidualBound

end Papers.arxiv_2202_04061

end
