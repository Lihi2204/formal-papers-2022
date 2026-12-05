module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_04858.TypeI

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Type I Multiple Orthogonal Polynomials: Mellin Convolution and Rodrigues Formula

Formalizes the Mellin convolution representation and Rodrigues formula of Section 2.1 of Walter Van
Assche and Thomas Wolfs, *"Multiple orthogonal polynomials associated with the exponential
integral"* (`arXiv:2211.04858`):

1. **Mellin convolution representation**: evaluates `realMellin` of `typeIConvFun` and
   `typeINormFun`, and identifies normalized (and general) type I functions with `typeINormFun` /
   `typeIConvFun`.
2. **Rodrigues formula**: proves the shared iterated-derivative building block
   `iteratedDeriv_pow_mul_exp_mul_expIntegral` and the Rodrigues formula `typeIConvFun_rodrigues`.

## Main declarations

* `typeIConvFun_eq_integral_Ioi_one`, `continuousOn_typeIConvFun`, `continuousOn_typeINormFun`,
  `integrableOn_typeIConvFun_mul_rpow`, `realMellin_typeIConvFun`,
  `integrableOn_typeINormFun_mul_rpow`, `realMellin_typeINormFun`,
  `typeIFun_eq_typeINormFun`, `typeIFun_eq_typeIConvFun`, `typeIFun_eq_const_mul_typeIConvFun`.
* `iteratedDeriv_pow_mul_exp_mul_expIntegral`, `typeIConvFun_rodrigues`.

## Source correspondence

Corresponds to `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
* Section 2.1, Theorem `\label{I_conv}`, `\eqref{F}` (lines 214–226): `realMellin_typeIConvFun`,
  `realMellin_typeINormFun`, `typeIFun_eq_typeINormFun`, `typeIFun_eq_typeIConvFun`,
  `typeIFun_eq_const_mul_typeIConvFun`.
* Section 2.1, Theorem `\eqref{I_Rodr}` (lines 234–260):
  `iteratedDeriv_pow_mul_exp_mul_expIntegral`, `typeIConvFun_rodrigues`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### Mellin Convolution Representation and Rodrigues Formula -/

section ConvolutionAndRodrigues

private lemma continuous_poly_eval (P : ℝ[X]) : Continuous (fun t : ℝ ↦ P.eval t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp_rw [eval_add]; exact hp.add hq
  | monomial n a => simp_rw [eval_monomial]; exact continuous_const.mul (continuous_pow n)

private lemma ascPochhammer_eval_prod_range (r : ℝ) (m : ℕ) :
    (ascPochhammer ℝ m).eval r = ∏ j ∈ range m, (r + (j : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma ascPochhammer_eval_add_one_ne_zero {ν : ℝ}
    (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ)) (k : ℕ) :
    (ascPochhammer ℝ k).eval (ν + 1) ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨r, -, hzero⟩; exact hν r (by push_cast; linarith)

/-- Change-of-variables representation of `typeIConvFun`: for `0 < x`,
`typeIConvFun α ν n m x = ∫ s in (1, ∞), L_{n+m-1}^{(α)}(x s) e^{-x s} (1 - 1/s)^{m-1} s^{-(ν+1)}`.
-/
theorem typeIConvFun_eq_integral_Ioi_one (α ν : ℝ) (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    typeIConvFun α ν n m x =
      ∫ s in Ioi (1 : ℝ), (genLaguerre ℝ α (n + m - 1)).eval (x * s) * Real.exp (-(x * s)) *
        (1 - 1 / s) ^ (m - 1) * s ^ (-(ν + 1)) := by
  rw [typeIConvFun_def]
  have hcomp := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ (genLaguerre ℝ α (n + m - 1)).eval t * Real.exp (-t) *
      (1 - x / t) ^ (m - 1) * (x / t) ^ ν / t) (1 : ℝ) hx
  rw [mul_one, smul_eq_mul] at hcomp
  have h1 := congrArg (x * ·) hcomp.symm
  rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul] at h1
  rw [h1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 1 < s) ↦ ?_
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [show x / (x * s) = 1 / s by field_simp [hx.ne', hs0.ne'], one_div, Real.inv_rpow hs0.le,
    ← Real.rpow_neg hs0.le]
  have hpow : s ^ (-ν) * s⁻¹ = s ^ (-(ν + 1)) := by
    rw [← Real.rpow_neg_one s, ← Real.rpow_add hs0]; congr 1; ring
  rw [← hpow]; field_simp [hx.ne', hs0.ne']

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi_one (p : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ s ^ p * Real.exp (-(c * s))) (Ioi 1) := by
  have hdom : IntegrableOn (fun s : ℝ ↦ s ^ ((max p 0 + 1) - 1) * Real.exp (-(c * s))) (Ioi 1) :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := max p 0 + 1) (c := c) (a := 1)
      (by positivity) hc zero_le_one
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ p * Real.exp (-(c * s))) (Ioi 1) :=
    (continuousOn_id.rpow_const fun s (hs : 1 < s) ↦ Or.inl (zero_lt_one.trans hs).ne').mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [Real.norm_of_nonneg (by positivity), add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hs.le (le_max_left p 0))
    (Real.exp_pos _).le

private lemma poly_eval_abs_le_const_mul_rpow (P : ℝ[X]) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ R → ∀ s : ℝ, 1 < s →
      |P.eval (t * s)| ≤ C * s ^ (P.natDegree : ℝ) := by
  refine ⟨∑ k ∈ range (P.natDegree + 1), |P.coeff k| * R ^ k,
    sum_nonneg fun k _ ↦ by positivity, fun t ht htR s hs ↦ ?_⟩
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [Polynomial.eval_eq_sum_range, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk ↦ ?_)
  have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [abs_mul, abs_pow, abs_of_pos (mul_pos ht hs0), mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ ht.le htR k)
      (by rw [← Real.rpow_natCast s k]
          exact Real.rpow_le_rpow_of_exponent_le hs.le (by exact_mod_cast hk_le))
      (pow_nonneg hs0.le k) (pow_nonneg (by linarith) k)) (abs_nonneg _)

private lemma continuousOn_rpow_poly_exp_beta (c ν : ℝ) (m : ℕ) (P : ℝ[X]) (t : ℝ) :
    ContinuousOn (fun s : ℝ ↦
      c * P.eval (t * s) * Real.exp (-(t * s)) * (1 - 1 / s) ^ m * s ^ (-(ν + 1))) (Ioi 1) :=
  (((continuousOn_const.mul
    ((continuous_poly_eval P).comp (continuous_const.mul continuous_id)).continuousOn).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul
    ((continuousOn_const.sub (continuousOn_const.div continuousOn_id
      fun s (hs : 1 < s) ↦ (zero_lt_one.trans hs).ne')).pow m)).mul
    (continuousOn_id.rpow_const fun s (hs : 1 < s) ↦ Or.inl (zero_lt_one.trans hs).ne')

private lemma norm_rpow_poly_exp_beta_le {a M C ε t s ν : ℝ} {m : ℕ} {P : ℝ[X]}
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hC0 : 0 ≤ C) (hεt : ε ≤ t) (hs : 1 < s)
    (hP : |P.eval (t * s)| ≤ C * s ^ (P.natDegree : ℝ)) :
    ‖a * P.eval (t * s) * Real.exp (-(t * s)) * (1 - 1 / s) ^ m * s ^ (-(ν + 1))‖ ≤
      (M * C) * (s ^ ((P.natDegree : ℝ) - (ν + 1)) * Real.exp (-(ε * s))) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hM0 : 0 ≤ M := ha0.trans haM
  have h1s0 : 0 ≤ 1 - 1 / s := sub_nonneg.mpr ((div_le_one hs0).mpr hs.le)
  have h1sm : (1 - 1 / s) ^ m ≤ 1 := pow_le_one₀ h1s0 (by linarith [div_pos one_pos hs0])
  have hexp : Real.exp (-(t * s)) ≤ Real.exp (-(ε * s)) := Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg ha0,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg h1s0 m),
    abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
  calc a * |P.eval (t * s)| * Real.exp (-(t * s)) * (1 - 1 / s) ^ m * s ^ (-(ν + 1))
      ≤ M * (C * s ^ (P.natDegree : ℝ)) * Real.exp (-(ε * s)) * 1 * s ^ (-(ν + 1)) := by gcongr
    _ = (M * C) * (s ^ ((P.natDegree : ℝ) - (ν + 1)) * Real.exp (-(ε * s))) := by
        rw [show (P.natDegree : ℝ) - (ν + 1) = (P.natDegree : ℝ) + -(ν + 1) by ring,
          Real.rpow_add hs0]; ring

private lemma integrableOn_rpow_poly_exp_beta {c : ℝ} (hc : 0 ≤ c) (ν : ℝ) (m : ℕ) (P : ℝ[X])
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ ↦
      c * P.eval (x * s) * Real.exp (-(x * s)) * (1 - 1 / s) ^ m * s ^ (-(ν + 1))) (Ioi 1) := by
  obtain ⟨CP, hCP0, hCP⟩ := poly_eval_abs_le_const_mul_rpow P (R := max x 1) (le_max_right _ _)
  refine ((integrableOn_rpow_mul_exp_neg_mul_Ioi_one ((P.natDegree : ℝ) - (ν + 1))
    hx).const_mul (c * CP)).mono'
    ((continuousOn_rpow_poly_exp_beta c ν m P x).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
  exact norm_rpow_poly_exp_beta_le hc le_rfl hCP0 le_rfl hs (hCP x hx (le_max_left x 1) s hs)

private lemma hasDerivAt_integral_rpow_poly_exp (γ ν : ℝ) (m : ℕ) (P : ℝ[X])
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ s in Ioi (1 : ℝ),
        t ^ γ * P.eval (t * s) * Real.exp (-(t * s)) * (1 - 1 / s) ^ m * s ^ (-(ν + 1)))
      (∫ s in Ioi (1 : ℝ),
        x ^ (γ - 1) * (laguerreStepOp γ P).eval (x * s) * Real.exp (-(x * s)) *
          (1 - 1 / s) ^ m * s ^ (-(ν + 1))) x := by
  set ε : ℝ := x / 2 with hε_def
  have hε : 0 < ε := half_pos hx
  set Q : ℝ[X] := laguerreStepOp γ P with hQ_def
  obtain ⟨C, hC0, hC⟩ := poly_eval_abs_le_const_mul_rpow Q (le_max_right (x + ε) 1)
  set M : ℝ := max (ε ^ (γ - 1)) ((x + ε) ^ (γ - 1))
  let F : ℝ → ℝ → ℝ := fun t s ↦
    t ^ γ * P.eval (t * s) * Real.exp (-(t * s)) * (1 - 1 / s) ^ m * s ^ (-(ν + 1))
  let F' : ℝ → ℝ → ℝ := fun t s ↦
    t ^ (γ - 1) * Q.eval (t * s) * Real.exp (-(t * s)) * (1 - 1 / s) ^ m * s ^ (-(ν + 1))
  have hle : ∀ᵐ s ∂(volume.restrict (Ioi (1 : ℝ))), ∀ t ∈ Metric.ball x ε,
      ‖F' t s‖ ≤ (M * C) * (s ^ ((Q.natDegree : ℝ) - (ν + 1)) * Real.exp (-(ε * s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s) t ht
    have habs : |t - x| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have ht_lo : ε < t := by linarith [(abs_lt.mp habs).1, hε_def]
    have ht_hi : t < x + ε := by linarith [(abs_lt.mp habs).2]
    have ht0 : 0 < t := hε.trans ht_lo
    have hpow_le : t ^ (γ - 1) ≤ M := by
      rcases le_or_gt 0 (γ - 1) with hγ | hγ
      · exact (Real.rpow_le_rpow ht0.le ht_hi.le hγ).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hε ht_lo.le hγ.le).trans (le_max_left _ _)
    exact norm_rpow_poly_exp_beta_le (Real.rpow_pos_of_pos ht0 _).le hpow_le hC0 ht_lo.le hs
      (hC t ht0 (ht_hi.le.trans (le_max_left _ _)) s hs)
  have hdiff : ∀ᵐ s ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ t ∈ Metric.ball x ε, HasDerivAt (F · s) (F' t s) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _ t ht
    have ht0 : 0 < t := hε.trans (by
      have habs : |t - x| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      linarith [(abs_lt.mp habs).1, hε_def])
    have hd_lin : HasDerivAt (fun u : ℝ ↦ u * s) s t := by
      simpa using (hasDerivAt_id t).mul_const s
    have hd := ((((Real.hasDerivAt_rpow_const (p := γ) (Or.inl ht0.ne')).mul
      (by simpa [Function.comp_def] using (P.hasDerivAt (t * s)).comp t hd_lin)).mul
      (by simpa using hd_lin.neg.exp)).mul_const ((1 - 1 / s) ^ m)).mul_const (s ^ (-(ν + 1)))
    refine hd.congr_deriv ?_
    have hpow : t ^ γ = t * t ^ (γ - 1) := by
      conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
      rw [Real.rpow_add ht0, Real.rpow_one]
    dsimp only [F']; rw [hQ_def]
    simp only [laguerreStepOp_def, Pi.mul_apply, eval_sub, eval_add, eval_mul, eval_C, eval_X, hpow]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x hε)
    (Eventually.of_forall fun t ↦
      (continuousOn_rpow_poly_exp_beta (t ^ γ) ν m P t).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_rpow_poly_exp_beta (Real.rpow_pos_of_pos hx γ).le ν m P hx)
    ((continuousOn_rpow_poly_exp_beta (x ^ (γ - 1)) ν m Q x).aestronglyMeasurable measurableSet_Ioi)
    hle
    ((integrableOn_rpow_mul_exp_neg_mul_Ioi_one ((Q.natDegree : ℝ) - (ν + 1)) hε).const_mul (M * C))
    hdiff).2

/-- Continuity of `typeIConvFun α ν n m` on `(0, ∞)`. -/
theorem continuousOn_typeIConvFun (α ν : ℝ) (n m : ℕ) :
    ContinuousOn (typeIConvFun α ν n m) (Ioi 0) := fun x hx ↦ by
  have hd := hasDerivAt_integral_rpow_poly_exp 0 ν (m - 1) (genLaguerre ℝ α (n + m - 1)) hx
  have heq : (fun t : ℝ ↦ ∫ s in Ioi (1 : ℝ),
        t ^ (0 : ℝ) * (genLaguerre ℝ α (n + m - 1)).eval (t * s) * Real.exp (-(t * s)) *
          (1 - 1 / s) ^ (m - 1) * s ^ (-(ν + 1))) =ᶠ[𝓝 x]
      typeIConvFun α ν n m := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [typeIConvFun_eq_integral_Ioi_one α ν n m ht]; simp only [Real.rpow_zero, one_mul]
  exact (hd.continuousAt.congr heq).continuousWithinAt

/-- Continuity of `typeINormFun α ν n m` on `(0, ∞)`. -/
theorem continuousOn_typeINormFun (α ν : ℝ) (n m : ℕ) :
    ContinuousOn (typeINormFun α ν n m) (Ioi 0) := by
  by_cases hm : m = 0
  · subst hm
    exact ((continuousOn_const.mul
        (continuous_poly_eval (genLaguerre ℝ α (n - 1))).continuousOn).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).congr fun x _ ↦
        typeINormFun_zero_right α ν n x
  · exact (((continuousOn_const.mul (continuousOn_typeIConvFun α ν n m)).div_const _)).congr
      fun x _ ↦ typeINormFun_of_one_le α ν n (Nat.pos_of_ne_zero hm) x

private def betaDensity (ν : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then (1 - u) ^ (m - 1) * u ^ ν else 0

private lemma betaDensity_mul_rpow_eqOn (ν : ℝ) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    EqOn (fun u : ℝ ↦ betaDensity ν m u * u ^ (s - 1))
      ((Ioo (0 : ℝ) 1).indicator (fun u : ℝ ↦ u ^ ((s + ν) - 1) * (1 - u) ^ ((m : ℝ) - 1)))
      (Ioi 0) := by
  intro u _
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · simp only [betaDensity, hu, ↓reduceIte, indicator_of_mem]
    rw [show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one],
      Real.rpow_natCast, mul_assoc, ← Real.rpow_add hu.1, mul_comm ((1 - u) ^ (m - 1))]
    congr 2; ring
  · simp [betaDensity, hu]

private lemma integrableOn_betaDensity_mul_rpow (ν : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {s : ℝ} (hsν : 0 < s + ν) :
    IntegrableOn (fun u : ℝ ↦ betaDensity ν m u * u ^ (s - 1)) (Ioi 0) := by
  have hint_Ioo : IntegrableOn (fun u : ℝ ↦ u ^ ((s + ν) - 1) * (1 - u) ^ ((m : ℝ) - 1))
      (Ioo 0 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := s + ν) (b := (m : ℝ))).mpr
      ⟨hsν, by exact_mod_cast hm⟩
  exact (((integrable_indicator_iff measurableSet_Ioo).mpr hint_Ioo).integrableOn).congr_fun
    (fun u hu ↦ (betaDensity_mul_rpow_eqOn ν hm s hu).symm) measurableSet_Ioi

private lemma realMellin_betaDensity (ν : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {s : ℝ} (hsν : 0 < s + ν) :
    realMellin (betaDensity ν m) s = ((m - 1)! : ℝ) / (ascPochhammer ℝ m).eval (s + ν) := by
  rw [realMellin_def, setIntegral_congr_fun measurableSet_Ioi (betaDensity_mul_rpow_eqOn ν hm s),
    setIntegral_indicator measurableSet_Ioo,
    show Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 from inter_eq_right.mpr Ioo_subset_Ioi_self,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hsν (by exact_mod_cast hm),
    ProbabilityTheory.beta_eq_betaIntegralReal _ _ hsν (by exact_mod_cast hm),
    show ((m : ℝ) : ℂ) = ((m - 1 : ℕ) : ℂ) + 1 by
      have : m - 1 + 1 = m := Nat.sub_add_cancel hm; exact_mod_cast this.symm,
    Complex.betaIntegral_eval_nat_add_one_right (by simpa using hsν) (m - 1), Nat.sub_add_cancel hm,
    show (((m - 1)! : ℂ) / ∏ j ∈ range m, (((s + ν : ℝ) : ℂ) + (j : ℂ))) =
        ((((m - 1)! : ℝ) / ∏ j ∈ range m, ((s + ν) + (j : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re, ascPochhammer_eval_prod_range]

private lemma mellinConv_beta_laguerre_eq (α ν : ℝ) (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), t⁻¹ *
      (betaDensity ν m (x / t) * ((genLaguerre ℝ α (n + m - 1)).eval t * Real.exp (-t)))) =
      typeIConvFun α ν n m x := by
  rw [typeIConvFun_def]
  have hEq : EqOn (fun t : ℝ ↦ t⁻¹ * (betaDensity ν m (x / t) *
        ((genLaguerre ℝ α (n + m - 1)).eval t * Real.exp (-t))))
      ((Ioi x).indicator (fun t : ℝ ↦ (genLaguerre ℝ α (n + m - 1)).eval t * Real.exp (-t) *
        (1 - x / t) ^ (m - 1) * (x / t) ^ ν / t)) (Ioi 0) := by
    intro t (ht : 0 < t)
    by_cases hxt : x < t
    · have hmem : x / t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hx ht, (div_lt_one ht).mpr hxt⟩
      simp only [betaDensity, hmem, ↓reduceIte, indicator_of_mem (Set.mem_Ioi.mpr hxt)]
      field_simp [ht.ne']
    · have hnot : x / t ∉ Ioo (0 : ℝ) 1 := fun h ↦ hxt ((div_lt_one ht).mp h.2)
      simp [betaDensity, hnot, Set.mem_Ioi, hxt]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, setIntegral_indicator measurableSet_Ioi,
    show Ioi (0 : ℝ) ∩ Ioi x = Ioi x from inter_eq_right.mpr (Ioi_subset_Ioi hx.le)]

/-- Integrability of `x ↦ typeIConvFun α ν n m x * x ^ (s - 1)` on `(0, ∞)` for `1 ≤ m` and
`max 0 (-ν) < s`. -/
theorem integrableOn_typeIConvFun_mul_rpow (α ν : ℝ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {s : ℝ} (hs : max 0 (-ν) < s) :
    IntegrableOn (fun x : ℝ ↦ typeIConvFun α ν n m x * x ^ (s - 1)) (Ioi 0) := by
  have hs0 : 0 < s := (le_max_left 0 (-ν)).trans_lt hs
  have hsν : 0 < s + ν := by linarith [(le_max_right 0 (-ν)).trans_lt hs]
  let f : ℝ → ℝ := betaDensity ν m
  let g : ℝ → ℝ := fun t ↦ (genLaguerre ℝ α (n + m - 1)).eval t * Real.exp (-t)
  have hmc : ∀ {h : ℝ → ℝ}, IntegrableOn (fun x : ℝ ↦ h x * x ^ (s - 1)) (Ioi 0) →
      MellinConvergent (fun x : ℝ ↦ (h x : ℂ)) (s : ℂ) := fun {h} hh ↦ by
    have hhm : AEStronglyMeasurable h (volume.restrict (Ioi 0)) := by
      refine (hh.aestronglyMeasurable.mul ((continuousOn_id.rpow_const (p := 1 - s)
        fun x (hx : 0 < x) ↦ Or.inl hx.ne').aestronglyMeasurable measurableSet_Ioi)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      change h x * x ^ (s - 1) * x ^ (1 - s) = h x
      rw [mul_assoc, ← Real.rpow_add hx, show s - 1 + (1 - s) = 0 by ring, Real.rpow_zero, mul_one]
    rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hhm)]
    exact IntegrableOn.congr_fun hh.norm (fun x (hx : 0 < x) ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _), Complex.norm_real,
        Real.norm_eq_abs, Complex.ofReal_re, mul_comm]) measurableSet_Ioi
  have hconv := MeasureTheory.hasMellin_mellinMulConv
    (hmc (integrableOn_betaDensity_mul_rpow ν hm hsν))
    (hmc (integrableOn_genLaguerre_mul_exp_neg_rpow α (n + m - 1) hs0))
  have hpt : ∀ x > 0,
      MeasureTheory.mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ)) x =
        (typeIConvFun α ν n m x : ℂ) := fun x hx ↦ by
    rw [MeasureTheory.mellinMulConv_eq_integral, ← mellinConv_beta_laguerre_eq α ν n m hx,
      show (fun t : ℝ ↦ t⁻¹ • ((f (x / t) : ℂ) * (g t : ℂ))) =
        fun t : ℝ ↦ ((t⁻¹ * (f (x / t) * g t) : ℝ) : ℂ) by
          funext t; simp only [f, g, Complex.real_smul, Complex.ofReal_mul]]
    exact integral_ofReal
  have h1 : IntegrableOn
      (fun x : ℝ ↦ ((typeIConvFun α ν n m x * x ^ (s - 1) : ℝ) : ℂ)) (Ioi 0) :=
    IntegrableOn.congr_fun hconv.1 (fun x (hx : 0 < x) ↦ by
      rw [hpt x hx, smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul, mul_comm]) measurableSet_Ioi
  exact IntegrableOn.congr_fun (Complex.reCLM.integrable_comp h1) (fun _ _ ↦ by simp)
    measurableSet_Ioi

/-- Mellin transform of `typeIConvFun α ν n m` for `1 ≤ m` and `max 0 (-ν) < s`. -/
theorem realMellin_typeIConvFun (α ν : ℝ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {s : ℝ} (hs : max 0 (-ν) < s) :
    realMellin (typeIConvFun α ν n m) s =
      ((m - 1)! : ℝ) / ((n + m - 1)! : ℝ) * typeIMellin α ν n m s := by
  have hs0 : 0 < s := (le_max_left 0 (-ν)).trans_lt hs
  have hsν : 0 < s + ν := by linarith [(le_max_right 0 (-ν)).trans_lt hs]
  rw [realMellin_congr_Ioi (fun _ hx ↦ (mellinConv_beta_laguerre_eq α ν n m hx).symm),
    realMellin_mellinMulConv (integrableOn_betaDensity_mul_rpow ν hm hsν)
      (integrableOn_genLaguerre_mul_exp_neg_rpow α (n + m - 1) hs0),
    realMellin_betaDensity ν hm hsν, realMellin_def,
    mellin_genLaguerre_mul_exp_neg α (n + m - 1) hs0, typeIMellin_def]; ring

/-- Integrability of `x ↦ typeINormFun α ν n m x * x ^ (s - 1)` on `(0, ∞)` for
`max 0 (-ν) < s`. -/
theorem integrableOn_typeINormFun_mul_rpow (α ν : ℝ) (n m : ℕ) {s : ℝ} (hs : max 0 (-ν) < s) :
    IntegrableOn (fun x : ℝ ↦ typeINormFun α ν n m x * x ^ (s - 1)) (Ioi 0) := by
  have hs0 : 0 < s := (le_max_left 0 (-ν)).trans_lt hs
  by_cases hm : m = 0
  · subst hm
    exact IntegrableOn.congr_fun
      ((integrableOn_genLaguerre_mul_exp_neg_rpow α (n - 1) hs0).const_mul
        (((n - 1)! : ℝ) * typeINormConst α ν n 0))
      (fun x _ ↦ by rw [typeINormFun_zero_right]; ring) measurableSet_Ioi
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    exact IntegrableOn.congr_fun
      ((integrableOn_typeIConvFun_mul_rpow α ν n hm1 hs).const_mul
        (((n + m - 1)! : ℝ) * typeINormConst α ν n m / ((m - 1)! : ℝ)))
      (fun x _ ↦ by rw [typeINormFun_of_one_le α ν n hm1]; ring) measurableSet_Ioi

/-- Real Mellin transform of `typeINormFun α ν n m` for `max 0 (-ν) < s`. -/
theorem realMellin_typeINormFun (α ν : ℝ) (n m : ℕ) {s : ℝ} (hs : max 0 (-ν) < s) :
    realMellin (typeINormFun α ν n m) s = typeINormConst α ν n m * typeIMellin α ν n m s := by
  have hs0 : 0 < s := (le_max_left 0 (-ν)).trans_lt hs
  by_cases hm : m = 0
  · subst hm
    rw [realMellin_congr_Ioi (g := fun x ↦ (((n - 1)! : ℝ) * typeINormConst α ν n 0) *
          ((genLaguerre ℝ α (n - 1)).eval x * Real.exp (-x)))
        (fun _ _ ↦ by rw [typeINormFun_zero_right]; ring),
      realMellin_const_mul, realMellin_def, mellin_genLaguerre_mul_exp_neg α (n - 1) hs0,
      typeIMellin_def]
    simp only [add_zero, ascPochhammer_zero, eval_one, div_one]
    field_simp [Nat.cast_ne_zero.mpr (n - 1).factorial_ne_zero]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    rw [realMellin_congr_Ioi (g := fun x ↦
          (((n + m - 1)! : ℝ) * typeINormConst α ν n m / ((m - 1)! : ℝ)) * typeIConvFun α ν n m x)
        (fun _ _ ↦ by rw [typeINormFun_of_one_le α ν n hm1]; ring),
      realMellin_const_mul, realMellin_typeIConvFun α ν n hm1 hs]
    field_simp [Nat.cast_ne_zero.mpr (m - 1).factorial_ne_zero,
      Nat.cast_ne_zero.mpr (n + m - 1).factorial_ne_zero]

/-- Convolution formula for normalized type I functions (covering all `m ≤ n + 1`, `1 ≤ n + m`,
including `m = 0`). -/
theorem typeIFun_eq_typeINormFun {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hmn : m ≤ n + 1) (hnm : 1 ≤ n + m) {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B) {x : ℝ} (hx : 0 < x) :
    typeIFun ν A B x = typeINormFun α ν n m x :=
  eqOn_Ioi_of_realMellin_eq (continuousOn_typeIFun ν A B) (continuousOn_typeINormFun α ν n m)
    (fun _ hs ↦ integrableOn_typeIFun_mul_rpow ν A B hs)
    (fun _ hs ↦ integrableOn_typeINormFun_mul_rpow α ν n m hs)
    (fun s hs ↦ by
      rw [realMellin_typeIFun_of_isNormalizedTypeIMOP hα hαν hmn hnm hAB hs,
        realMellin_typeINormFun α ν n m hs]) hx

/-- Mellin convolution representation of normalized type I functions for `1 ≤ m`, `m ≤ n + 1`. -/
theorem typeIFun_eq_typeIConvFun {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n + 1) {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B) {x : ℝ} (hx : 0 < x) :
    typeIFun ν A B x =
      ((n + m - 1)! : ℝ) * typeINormConst α ν n m * typeIConvFun α ν n m x / ((m - 1)! : ℝ) := by
  rw [typeIFun_eq_typeINormFun hα hαν hmn (by omega) hAB hx, typeINormFun_of_one_le α ν n hm]

/-- Proportionality of any type I function (not necessarily normalized) to `typeIConvFun` when
`1 ≤ m` and `m ≤ n + 1`. -/
theorem typeIFun_eq_const_mul_typeIConvFun {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n + 1) {A B : ℝ[X]}
    (hAB : IsTypeIMOP α ν n m A B) :
    ∃ c : ℝ, ∀ x : ℝ, 0 < x →
      typeIFun ν A B x =
        c * (((n + m - 1)! : ℝ) / ((m - 1)! : ℝ) * typeIConvFun α ν n m x) := by
  obtain ⟨c, hc⟩ := realMellin_typeIFun_of_isTypeIMOP hα hαν hmn (by omega) hAB
  refine ⟨c, fun x hx ↦ ?_⟩
  exact eqOn_Ioi_of_realMellin_eq (continuousOn_typeIFun ν A B)
    (g := fun t ↦ c * (((n + m - 1)! : ℝ) / ((m - 1)! : ℝ) * typeIConvFun α ν n m t))
    (continuousOn_const.mul (continuousOn_const.mul (continuousOn_typeIConvFun α ν n m)))
    (fun _ hs ↦ integrableOn_typeIFun_mul_rpow ν A B hs)
    (fun _ hs ↦ IntegrableOn.congr_fun
      ((integrableOn_typeIConvFun_mul_rpow α ν n hm hs).const_mul
        (c * (((n + m - 1)! : ℝ) / ((m - 1)! : ℝ))))
      (fun _ _ ↦ by ring) measurableSet_Ioi)
    (fun s hs ↦ by
      rw [hc s hs, realMellin_const_mul, realMellin_const_mul,
        realMellin_typeIConvFun α ν n hm hs]
      field_simp [Nat.cast_ne_zero.mpr (m - 1).factorial_ne_zero,
        Nat.cast_ne_zero.mpr (n + m - 1).factorial_ne_zero]) hx

private lemma hasDerivAt_exp_mul_betaInt (ν : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ ↦ Real.exp y *
        ∫ s in Ioi (1 : ℝ), Real.exp (-(y * s)) * (1 - 1 / s) ^ k * s ^ (-(ν + 1)))
      (-(Real.exp x *
        ∫ s in Ioi (1 : ℝ), Real.exp (-(x * s)) * (1 - 1 / s) ^ (k + 1) * s ^ (-ν))) x := by
  have hd0 := hasDerivAt_integral_rpow_poly_exp 0 ν k 1 hx
  have hd_int : HasDerivAt
      (fun y : ℝ ↦ ∫ s in Ioi (1 : ℝ), Real.exp (-(y * s)) * (1 - 1 / s) ^ k * s ^ (-(ν + 1)))
      (∫ s in Ioi (1 : ℝ), -(Real.exp (-(x * s)) * (1 - 1 / s) ^ k * s ^ (-ν))) x := by
    rw [show (fun y : ℝ ↦ ∫ s in Ioi (1 : ℝ),
          y ^ (0 : ℝ) * (1 : ℝ[X]).eval (y * s) * Real.exp (-(y * s)) * (1 - 1 / s) ^ k *
            s ^ (-(ν + 1))) =
        fun y : ℝ ↦ ∫ s in Ioi (1 : ℝ), Real.exp (-(y * s)) * (1 - 1 / s) ^ k * s ^ (-(ν + 1)) by
      funext y; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        simp only [Real.rpow_zero, eval_one, one_mul]] at hd0
    refine hd0.congr_deriv (setIntegral_congr_fun measurableSet_Ioi fun s (hs : 1 < s) ↦ ?_)
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hspow : s * s ^ (-(ν + 1)) = s ^ (-ν) := by
      rw [show s * s ^ (-(ν + 1)) = s ^ (1 : ℝ) * s ^ (-(ν + 1)) by rw [Real.rpow_one],
        ← Real.rpow_add hs0]; congr 1; ring
    rw [show (laguerreStepOp 0 1).eval (x * s) = -(x * s) by simp [laguerreStepOp_def],
      show x ^ ((0 : ℝ) - 1) * (-(x * s)) = -s by
        rw [zero_sub, Real.rpow_neg_one]; field_simp [hx.ne']]
    linear_combination -Real.exp (-(x * s)) * (1 - 1 / s) ^ k * hspow
  refine ((Real.hasDerivAt_exp x).mul hd_int).congr_deriv ?_
  have hint1 : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-(x * s)) * (1 - 1 / s) ^ k * s ^ (-(ν + 1))) (Ioi 1) :=
    IntegrableOn.congr_fun (integrableOn_rpow_poly_exp_beta zero_le_one ν k 1 hx)
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hint2 : IntegrableOn
      (fun s : ℝ ↦ -(Real.exp (-(x * s)) * (1 - 1 / s) ^ k * s ^ (-ν))) (Ioi 1) :=
    IntegrableOn.congr_fun (integrableOn_rpow_poly_exp_beta zero_le_one (ν - 1) k 1 hx).neg
      (fun _ _ ↦ by simp [Pi.neg_apply]) measurableSet_Ioi
  rw [← mul_add, ← integral_add hint1 hint2, ← mul_neg, ← integral_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 1 < s) ↦ ?_
  have hs_pow : s ^ (-(ν + 1)) = s⁻¹ * s ^ (-ν) := by
    rw [← Real.rpow_neg_one s, ← Real.rpow_add (zero_lt_one.trans hs)]; congr 1; ring
  rw [pow_succ, hs_pow, one_div]; ring

private lemma iteratedDeriv_pow_eq_zero_of_lt {k m : ℕ} (h : k < m) (x : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ k) x = 0 := by
  induction k generalizing m with
  | zero =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [pow_zero]; rw [iteratedDeriv_succ', show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from
      funext fun _ ↦ deriv_const _ _]; simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [iteratedDeriv_succ', show deriv (fun t : ℝ ↦ t ^ (k + 1)) =
        fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ k from
      funext fun t ↦ by simp [(hasDerivAt_pow (k + 1) t).deriv],
      iteratedDeriv_const_mul_field, ih (by omega), mul_zero]

/-- Shared Rodrigues building block: for every `ν : ℝ`, `k : ℕ`, and `0 < x`,
`d^k/dx^k [x^k e^x E_{ν + 1}(x)] = (ν + 1)_k * e^x * ∫_1^∞ e^{-x t} (1 - 1/t)^k t^{-(ν + 1)} dt`.
-/
theorem iteratedDeriv_pow_mul_exp_mul_expIntegral (ν : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun t ↦ t ^ k * (Real.exp t * expIntegral (ν + 1) t)) x =
      (ascPochhammer ℝ k).eval (ν + 1) * Real.exp x *
        ∫ t in Ioi (1 : ℝ), Real.exp (-(x * t)) * (1 - 1 / t) ^ k * t ^ (-(ν + 1)) := by
  induction k generalizing ν x with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, one_mul, ascPochhammer_zero, eval_one, expIntegral_def]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ by
      rw [Real.rpow_neg (zero_lt_one.trans ht).le, div_eq_mul_inv, mul_one]
  | succ k ih =>
    have hrec_ev : (fun t : ℝ ↦ t ^ (k + 1) * (Real.exp t * expIntegral (ν + 1) t)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ t ^ k - (ν + 1) * (t ^ k * (Real.exp t * expIntegral ((ν + 1) + 1) t)) := by
      filter_upwards [eventually_gt_nhds hx] with t ht
      have hmul := congrArg (fun u ↦ t ^ k * Real.exp t * u) (expIntegral_recurrence (ν + 1) ht)
      have hexp : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [mul_add] at hmul; rw [pow_succ]; linear_combination hmul + t ^ k * hexp
    have hcd1 : ContDiffAt ℝ (k + 1) (fun t : ℝ ↦ t ^ k) x := (contDiff_id.pow k).contDiffAt
    have hcd2 : ContDiffAt ℝ (k + 1)
        (fun t : ℝ ↦ (ν + 1) * (t ^ k * (Real.exp t * expIntegral ((ν + 1) + 1) t))) x :=
      contDiffAt_const.mul ((contDiffAt_id.pow k).mul
        (Real.contDiff_exp.contDiffAt.mul (contDiffAt_expIntegral ((ν + 1) + 1) (k + 1) hx)))
    rw [hrec_ev.iteratedDeriv_eq (k + 1), iteratedDeriv_fun_sub hcd1 hcd2]
    change iteratedDeriv (k + 1) (fun t : ℝ ↦ t ^ k) x -
        iteratedDeriv (k + 1)
          (fun t : ℝ ↦ (ν + 1) * (t ^ k * (Real.exp t * expIntegral ((ν + 1) + 1) t))) x = _
    rw [iteratedDeriv_pow_eq_zero_of_lt (Nat.lt_succ_self k) x, zero_sub,
      iteratedDeriv_const_mul_field, iteratedDeriv_succ]
    have hih_ev : iteratedDeriv k
          (fun t : ℝ ↦ t ^ k * (Real.exp t * expIntegral ((ν + 1) + 1) t)) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (ascPochhammer ℝ k).eval ((ν + 1) + 1) * (Real.exp t *
          ∫ s in Ioi (1 : ℝ), Real.exp (-(t * s)) * (1 - 1 / s) ^ k *
            s ^ (-((ν + 1) + 1))) := by
      filter_upwards [eventually_gt_nhds hx] with t ht; rw [ih (ν + 1) ht, mul_assoc]
    rw [hih_ev.deriv_eq, deriv_const_mul_field, (hasDerivAt_exp_mul_betaInt (ν + 1) k hx).deriv,
      ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]; ring

private lemma iteratedDeriv_integral_rpow_poly_exp (γ ν : ℝ) (m k : ℕ) (P : ℝ[X])
    {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k
      (fun t : ℝ ↦ ∫ s in Ioi (1 : ℝ),
        t ^ ((k : ℝ) + γ) * P.eval (t * s) * Real.exp (-(t * s)) *
          (1 - 1 / s) ^ m * s ^ (-(ν + 1))) x =
      ∫ s in Ioi (1 : ℝ),
        x ^ γ * (laguerreRodriguesOp γ k P).eval (x * s) * Real.exp (-(x * s)) *
          (1 - 1 / s) ^ m * s ^ (-(ν + 1)) := by
  induction k generalizing γ x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k
          (fun t : ℝ ↦ ∫ s in Ioi (1 : ℝ),
            t ^ (((k + 1 : ℕ) : ℝ) + γ) * P.eval (t * s) * Real.exp (-(t * s)) *
              (1 - 1 / s) ^ m * s ^ (-(ν + 1))) =ᶠ[𝓝 x]
        fun t : ℝ ↦ ∫ s in Ioi (1 : ℝ),
          t ^ (γ + 1) * (laguerreRodriguesOp (γ + 1) k P).eval (t * s) * Real.exp (-(t * s)) *
            (1 - 1 / s) ^ m * s ^ (-(ν + 1)) := by
      filter_upwards [eventually_gt_nhds hx] with t ht
      simpa only [show (((k + 1 : ℕ) : ℝ) + γ) = (k : ℝ) + (γ + 1) by push_cast; ring] using
        ih (γ + 1) ht
    rw [hev.deriv_eq, laguerreRodriguesOp_succ]
    have hd := hasDerivAt_integral_rpow_poly_exp (γ + 1) ν m (laguerreRodriguesOp (γ + 1) k P) hx
    rw [add_sub_cancel_right] at hd; exact hd.deriv

/-- **Rodrigues formula for type I functions**: for `ν ∉ ℤ_{≤ -1}` and `0 < x`,
$$F_{n,m}(x) = \frac{x^{-\alpha}}{(n + m - 1)! (\nu + 1)_{m - 1}}
  \frac{d^{n + m - 1}}{dx^{n + m - 1}} \left[ x^{n + m - 1} w_1(x)
    \frac{d^{m - 1}}{dx^{m - 1}} \left[ x^{m - 1} \frac{w_2(x)}{w_1(x)} \right] \right].$$ -/
theorem typeIConvFun_rodrigues (α ν : ℝ) (n m : ℕ)
    (hν : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ)) {x : ℝ} (hx : 0 < x) :
    typeIConvFun α ν n m x =
      x ^ (-α) / (((n + m - 1)! : ℝ) * (ascPochhammer ℝ (m - 1)).eval (ν + 1)) *
        iteratedDeriv (n + m - 1)
          (fun t ↦ t ^ (n + m - 1) * gammaWeight α t *
            iteratedDeriv (m - 1)
              (fun u ↦ u ^ (m - 1) * (expIntWeight α ν u / gammaWeight α u)) t) x := by
  set N : ℕ := n + m - 1
  have hinner_ev : (fun t : ℝ ↦ t ^ N * gammaWeight α t *
        iteratedDeriv (m - 1)
          (fun u ↦ u ^ (m - 1) * (expIntWeight α ν u / gammaWeight α u)) t) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (ascPochhammer ℝ (m - 1)).eval (ν + 1) *
        ∫ s in Ioi (1 : ℝ), t ^ ((N : ℝ) + α) * (1 : ℝ[X]).eval (t * s) * Real.exp (-(t * s)) *
          (1 - 1 / s) ^ (m - 1) * s ^ (-(ν + 1)) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    have hratio_ev : (fun u : ℝ ↦ u ^ (m - 1) * (expIntWeight α ν u / gammaWeight α u)) =ᶠ[𝓝 t]
        fun u : ℝ ↦ u ^ (m - 1) * (Real.exp u * expIntegral (ν + 1) u) := by
      filter_upwards [eventually_gt_nhds ht] with u hu
      rw [expIntWeight_def, gammaWeight_def, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hu α).ne',
        div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm (expIntegral (ν + 1) u)]
    rw [hratio_ev.iteratedDeriv_eq (m - 1),
      iteratedDeriv_pow_mul_exp_mul_expIntegral ν (m - 1) ht, gammaWeight_def]
    have hpow : t ^ N * t ^ α = t ^ ((N : ℝ) + α) := by
      rw [← Real.rpow_natCast t N, ← Real.rpow_add ht]
    have hexp : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show t ^ N * (t ^ α * Real.exp (-t)) * ((ascPochhammer ℝ (m - 1)).eval (ν + 1) *
          Real.exp t * ∫ s in Ioi (1 : ℝ),
            Real.exp (-(t * s)) * (1 - 1 / s) ^ (m - 1) * s ^ (-(ν + 1))) =
        (ascPochhammer ℝ (m - 1)).eval (ν + 1) * (t ^ ((N : ℝ) + α) *
          ∫ s in Ioi (1 : ℝ), Real.exp (-(t * s)) * (1 - 1 / s) ^ (m - 1) * s ^ (-(ν + 1))) by
      rw [← hpow]; linear_combination t ^ N * t ^ α * (ascPochhammer ℝ (m - 1)).eval (ν + 1) *
        (∫ s in Ioi (1 : ℝ), Real.exp (-(t * s)) * (1 - 1 / s) ^ (m - 1) * s ^ (-(ν + 1))) * hexp]
    congr 1; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [eval_one, mul_one]; ring
  rw [hinner_ev.iteratedDeriv_eq N, iteratedDeriv_const_mul_field,
    iteratedDeriv_integral_rpow_poly_exp α ν (m - 1) N 1 hx, laguerreRodriguesOp_one]
  have hpull : ∫ s in Ioi (1 : ℝ), x ^ α * (C (N ! : ℝ) * genLaguerre ℝ α N).eval (x * s) *
        Real.exp (-(x * s)) * (1 - 1 / s) ^ (m - 1) * s ^ (-(ν + 1)) =
      (x ^ α * (N ! : ℝ)) * typeIConvFun α ν n m x := by
    rw [typeIConvFun_eq_integral_Ioi_one α ν n m hx, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp only [eval_mul, eval_C]; ring
  rw [hpull]
  have hxa : x ^ (-α) * x ^ α = 1 := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  field_simp [Nat.cast_ne_zero.mpr N.factorial_ne_zero,
    ascPochhammer_eval_add_one_ne_zero hν (m - 1)]
  linear_combination -typeIConvFun α ν n m x * hxa

end ConvolutionAndRodrigues

end Papers.arxiv_2211_04858

end
