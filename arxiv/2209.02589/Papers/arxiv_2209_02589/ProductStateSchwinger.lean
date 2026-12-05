module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbie King, "An Improved Approximation
   Algorithm for Quantum Max-Cut", arXiv:2209.02589, https://arxiv.org/abs/2209.02589, DOI:
   https://doi.org/10.22331/q-2023-11-09-1180. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Probability.Gaussian.Correlated
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergeometric Series and 2D Schwinger-Gaussian Integrals (`arXiv:2209.02589`, Section 5)

This module defines the Gaussian hypergeometric series `hyp2F1` and establishes the exact 2D
correlated-Gaussian Laplace moments and the 2D Schwinger-parameter evaluation
`schwinger_double_integral_eq_hyp2F1` used to prove BOV12 Lemma 2.1 for $d = 3$ in
`ProductStateGaussian.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace Papers.arxiv_2209_02589

/-! ### Hypergeometric series `₂F₁(a, b; c; z)` and Pochhammer helpers -/

section Hypergeometric

/-- The `n`-th term `((a)_n (b)_n / ((c)_n n!)) z^n` of the Gaussian hypergeometric series. -/
noncomputable def hyp2F1Term (a b c z : ℝ) (n : ℕ) : ℝ :=
  ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
    ((ascPochhammer ℝ n).eval c * (n.factorial : ℝ))) * z ^ n

/-- The Gaussian hypergeometric series
`₂F₁(a, b; c; z) = ∑_{n=0}^∞ ((a)_n (b)_n / ((c)_n n!)) z^n` (`main.tex:359`). -/
noncomputable def hyp2F1 (a b c z : ℝ) : ℝ :=
  ∑' n : ℕ, hyp2F1Term a b c z n

/-- The `n`-th coefficient `c_n = ((1/2)_n)^2 / ((5/2)_n n!)` of `₂F₁(1/2, 1/2; 5/2; z)`. -/
noncomputable def hyp2F1HalfCoeff (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval (1 / 2) /
    ((ascPochhammer ℝ n).eval (5 / 2) * (n.factorial : ℝ))

theorem hyp2F1Term_half_eq (z : ℝ) (n : ℕ) :
    hyp2F1Term (1 / 2) (1 / 2) (5 / 2) z n = hyp2F1HalfCoeff n * z ^ n := by rfl

theorem hyp2F1_half_eq_tsum (z : ℝ) :
    hyp2F1 (1 / 2) (1 / 2) (5 / 2) z = ∑' n : ℕ, hyp2F1HalfCoeff n * z ^ n := by rfl

theorem ascPochhammer_eval_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast]
    exact mul_pos ih (by positivity)

theorem hyp2F1HalfCoeff_pos (n : ℕ) : 0 < hyp2F1HalfCoeff n := by
  unfold hyp2F1HalfCoeff
  have h1 := ascPochhammer_eval_pos (show (0 : ℝ) < 1 / 2 by norm_num) n
  have h2 := ascPochhammer_eval_pos (show (0 : ℝ) < 5 / 2 by norm_num) n
  have hf : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

theorem hyp2F1HalfCoeff_succ (n : ℕ) :
    hyp2F1HalfCoeff (n + 1) =
      hyp2F1HalfCoeff n * (((n : ℝ) + 1 / 2) ^ 2 / (((n : ℝ) + 5 / 2) * ((n : ℝ) + 1))) := by
  unfold hyp2F1HalfCoeff
  simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h5 : (ascPochhammer ℝ n).eval (5 / 2) ≠ 0 :=
    ne_of_gt (ascPochhammer_eval_pos (by norm_num) n)
  have hf : (n.factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have h5n : (n : ℝ) + 5 / 2 ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h5, hf, h5n, hn1]
  ring

theorem hyp2F1HalfCoeff_anti : Antitone hyp2F1HalfCoeff := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [hyp2F1HalfCoeff_succ]
  have hc := le_of_lt (hyp2F1HalfCoeff_pos n)
  have hfac : ((n : ℝ) + 1 / 2) ^ 2 / (((n : ℝ) + 5 / 2) * ((n : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  nlinarith

theorem hyp2F1HalfCoeff_zero : hyp2F1HalfCoeff 0 = 1 := by
  simp [hyp2F1HalfCoeff]

theorem hyp2F1HalfCoeff_one : hyp2F1HalfCoeff 1 = 1 / 10 := by
  rw [hyp2F1HalfCoeff_succ 0, hyp2F1HalfCoeff_zero]
  norm_num

theorem hyp2F1HalfCoeff_two : hyp2F1HalfCoeff 2 = 9 / 280 := by
  rw [hyp2F1HalfCoeff_succ 1, hyp2F1HalfCoeff_one]
  norm_num

theorem hyp2F1HalfCoeff_three : hyp2F1HalfCoeff 3 = 5 / 336 := by
  rw [hyp2F1HalfCoeff_succ 2, hyp2F1HalfCoeff_two]
  norm_num

theorem hyp2F1_half_zero : hyp2F1 (1 / 2) (1 / 2) (5 / 2) 0 = 1 := by
  rw [hyp2F1_half_eq_tsum]
  have h : (fun n : ℕ ↦ hyp2F1HalfCoeff n * (0 : ℝ) ^ n) = fun n ↦ if n = 0 then 1 else 0 := by
    funext n
    cases n with
    | zero => simp [hyp2F1HalfCoeff_zero]
    | succ k => simp
  rw [h, tsum_ite_eq]

/-- Key Pochhammer identity `(5/2)_n * (3/4) = (1/2)_n * (n + 1/2) * (n + 3/2)`. -/
private theorem ascPochhammer_five_halves_eq (n : ℕ) :
    (ascPochhammer ℝ n).eval (5 / 2) * (3 / 4 : ℝ) =
      (ascPochhammer ℝ n).eval (1 / 2) * ((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, Nat.cast_succ]
    linear_combination ((n : ℝ) + 5 / 2) * ih

/-- Relation between `(5/2)_n / (n! (n + 1/2)^2 (n + 3/2)^2)` and `hyp2F1HalfCoeff n`. -/
private theorem coeff_binomial_to_hyp2F1 (n : ℕ) :
    (ascPochhammer ℝ n).eval (5 / 2) /
      ((n.factorial : ℝ) * ((n : ℝ) + 1 / 2) ^ 2 * ((n : ℝ) + 3 / 2) ^ 2) =
    (16 / 9 : ℝ) * hyp2F1HalfCoeff n := by
  unfold hyp2F1HalfCoeff
  have hid := ascPochhammer_five_halves_eq n
  have h5 : (ascPochhammer ℝ n).eval (5 / 2) ≠ 0 :=
    ne_of_gt (ascPochhammer_eval_pos (by norm_num) n)
  have hf : (n.factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have h1 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
  have h4 : (ascPochhammer ℝ n).eval (5 / 2) * 3 =
      4 * (ascPochhammer ℝ n).eval (1 / 2) * ((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2) := by
    linarith
  field_simp [h5, hf, h1, h2]
  linear_combination 16 * (3 * (ascPochhammer ℝ n).eval (5 / 2) +
    4 * (ascPochhammer ℝ n).eval (1 / 2) * ((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2)) * h4

private theorem smeval_ascPochhammer_nat_eq_eval (x : ℝ) (n : ℕ) :
    (ascPochhammer ℕ n).smeval x = (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, ascPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_add, Polynomial.smeval_X,
      Polynomial.smeval_natCast, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    simp [pow_one, pow_zero]

private theorem ring_choose_five_halves (n : ℕ) :
    Ring.choose ((5 / 2 : ℝ) + (n : ℝ) - 1) n =
      (ascPochhammer ℝ n).eval (5 / 2) / (n.factorial : ℝ) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    show (5 / 2 : ℝ) + (n : ℝ) - 1 - (n : ℝ) + 1 = 5 / 2 by ring,
    smeval_ascPochhammer_nat_eq_eval]
  ring

/-- Binomial power series for `(1 - x)^(-5/2)` on `|x| < 1`. -/
private theorem hasSum_one_div_one_sub_rpow_five_halves {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval (5 / 2) / (n.factorial : ℝ)) * x ^ n)
      (1 / (1 - x) ^ (5 / 2 : ℝ)) := by
  have hfp := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (5 / 2 : ℝ)
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one]
    exact hx
  have hs := hfp.hasSum_sub hmem
  simp only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [ring_choose_five_halves n]

end Hypergeometric

/-! ### Exact 1D and 2D Gaussian integrals for the Schwinger representation -/

section SchwingerGaussian

/-- Helper: any function whose Bochner integral is nonzero is integrable. -/
theorem integrable_of_integral_ne_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hne : ∫ x, f x ∂μ ≠ 0) : Integrable f μ := by
  set c := ∫ x, f x ∂μ
  have h1 : Integrable (fun x ↦ c⁻¹ * f x) μ :=
    integrable_of_integral_eq_one (by rw [integral_const_mul, inv_mul_cancel₀ hne])
  have h2 := h1.const_mul c
  refine h2.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_inv_cancel_left₀ hne]

/-- `∫ x : ℝ, x ^ 2 * exp (-a * x ^ 2) = √(π / a) / (2 * a)` for `0 < a`. -/
private theorem integral_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = Real.sqrt (Real.pi / a) / (2 * a) := by
  have hIoi : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-a * x ^ 2) =
      Real.sqrt (Real.pi / a) / (4 * a) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := a)
      (by norm_num) (by norm_num) ha
    simp only [Real.rpow_two] at h
    rw [h]
    have hG : Real.Gamma (((2 : ℝ) + 1) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by ring,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    rw [hG, show -((2 : ℝ) + 1) / 2 = -1 - (1 / 2 : ℝ) by ring,
      Real.rpow_sub ha, Real.rpow_neg_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (le_of_lt Real.pi_pos)]
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hsa_ne : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
    field_simp [ha_ne, hsa_ne]
    ring
  have hmp_neg : MeasurePreserving Neg.neg (volume.restrict (Iio (0 : ℝ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
    rw [← hpre]
    exact h1.restrict_preimage measurableSet_Ioi
  have hIio : ∫ x in Iio (0 : ℝ), x ^ 2 * Real.exp (-a * x ^ 2) =
      ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-a * x ^ 2) := by
    have hcomp := hmp_neg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2))
    simpa [neg_sq] using hcomp
  have hint_pos : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) (Ioi 0) volume :=
    integrable_of_integral_ne_zero (by rw [hIoi]; positivity)
  have hint_neg : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) (Iio 0) volume := by
    have hcomp := (hmp_neg.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (g := fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2))).mpr hint_pos
    refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Function.comp]
  have hunion : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) = {0}ᶜ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff,
      lt_or_lt_iff_ne]
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ absurd (lt_trans hx1 hx2) (lt_irrefl x)
  have hcompl : ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) =
      ∫ x in ({0}ᶜ : Set ℝ), x ^ 2 * Real.exp (-a * x ^ 2) := by
    rw [← MeasureTheory.setIntegral_univ]
    refine setIntegral_congr_set ?_
    rw [MeasureTheory.ae_eq_set]
    simp [Set.sdiff_eq_empty.mpr (Set.subset_univ _)]
  rw [hcompl, ← hunion, setIntegral_union hdisj measurableSet_Ioi hint_neg hint_pos, hIio, hIoi]
  ring

/-- `∫ x : ℝ, x * exp (-a * x ^ 2) = 0` for any `a : ℝ` (odd integrand). -/
private theorem integral_id_mul_exp_neg_mul_sq (a : ℝ) :
    ∫ x : ℝ, x * Real.exp (-a * x ^ 2) = 0 := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ ↦ x * Real.exp (-a * x ^ 2))
  have hneg : (fun x : ℝ ↦ (-x) * Real.exp (-a * (-x) ^ 2)) =
      fun x ↦ -(x * Real.exp (-a * x ^ 2)) := by
    funext x; rw [neg_sq]; ring
  rw [hneg, integral_neg] at h
  linarith

/-- Helper: `∫ w : ℝ, exp (-b * (w + c) ^ 2) = √(π / b)`. -/
private theorem integral_exp_neg_mul_add_sq (b c : ℝ) :
    ∫ w : ℝ, Real.exp (-b * (w + c) ^ 2) = Real.sqrt (Real.pi / b) := by
  rw [MeasureTheory.integral_add_right_eq_self (fun w ↦ Real.exp (-b * w ^ 2)) c]
  exact integral_gaussian b

/-- Helper: `∫ w : ℝ, (w + c) * exp (-b * (w + c) ^ 2) = 0`. -/
private theorem integral_add_mul_exp_neg_mul_add_sq (b c : ℝ) :
    ∫ w : ℝ, (w + c) * Real.exp (-b * (w + c) ^ 2) = 0 := by
  rw [MeasureTheory.integral_add_right_eq_self (fun w ↦ w * Real.exp (-b * w ^ 2)) c]
  exact integral_id_mul_exp_neg_mul_sq b

/-- Exact 2D Gaussian moment `J_0(s, t) = 𝔼[exp(-(s X^2 + t Y^2))] = D(s, t)^{-1/2}` for
`(X, Y) ~ correlatedGaussian ρ` (`|ρ| < 1`, `s, t > 0`). -/
theorem integral_correlatedGaussian_exp_quad {ρ s t : ℝ}
    (hρ : |ρ| < 1) (hs : 0 < s) (ht : 0 < t) :
    ∫ p : ℝ × ℝ, Real.exp (-(p.1 ^ 2 * s + p.2 ^ 2 * t)) ∂correlatedGaussian ρ =
      (1 + 2 * s + 2 * t + 4 * s * t * (1 - ρ ^ 2)) ^ (-(1 / 2 : ℝ)) := by
  have h1mρ : 0 < 1 - ρ ^ 2 := by
    have := abs_lt.mp hρ; nlinarith
  let σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (le_of_lt h1mρ)
  let b : ℝ := 1 / 2 + t * (1 - ρ ^ 2)
  let D : ℝ := 1 + 2 * s + 2 * t + 4 * s * t * (1 - ρ ^ 2)
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hmap_cont : Continuous (fun g : ℝ × ℝ ↦ (g.1, ρ * g.1 + σ * g.2)) :=
    continuous_fst.prodMk ((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd))
  have hf_cont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-(p.1 ^ 2 * s + p.2 ^ 2 * t))) :=
    Real.continuous_exp.comp (((continuous_fst.pow 2).mul continuous_const).add
      ((continuous_snd.pow 2).mul continuous_const) |>.neg)
  rw [correlatedGaussian_def,
    MeasureTheory.integral_map hmap_cont.measurable.aemeasurable hf_cont.aestronglyMeasurable]
  have hint_prod : Integrable (fun g : ℝ × ℝ ↦
      Real.exp (-(g.1 ^ 2 * s + (ρ * g.1 + σ * g.2) ^ 2 * t)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound (hf_cont.comp hmap_cont).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun g ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg g.1, sq_nonneg (ρ * g.1 + σ * g.2)]))
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hgauss_one : (1 : NNReal) ≠ 0 := one_ne_zero
  simp_rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hgauss_one, smul_eq_mul,
    ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hexp_split (z w : ℝ) :
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2)) *
        Real.exp (-(z ^ 2 * s + (ρ * z + σ * w) ^ 2 * t)) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2) *
        Real.exp (-b * (w + (t * ρ * σ / b) * z) ^ 2) := by
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 1; congr 1
    have hb_ne : b ≠ 0 := ne_of_gt hb_pos
    field_simp [hb_ne]
    dsimp only [b, D]
    ring_nf
    rw [hσ2]
    ring
  have hinner (z : ℝ) :
      ∫ w : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) *
          Real.exp (-(z ^ 2 * s + (ρ * z + σ * w) ^ 2 * t)) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2) *
        Real.sqrt (Real.pi / b) := by
    simp_rw [hexp_split]
    rw [integral_const_mul, integral_exp_neg_mul_add_sq]
  simp_rw [hinner]
  have houter_eq (z : ℝ) :
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2) *
          Real.sqrt (Real.pi / b)) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / b)) *
        Real.exp (-(D / (4 * b)) * z ^ 2) := by
    have h1 : Real.exp (-z ^ 2 / 2) * Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2) =
        Real.exp (-(D / (4 * b)) * z ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2) *
            Real.sqrt (Real.pi / b)) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / b)) *
          (Real.exp (-z ^ 2 / 2) * Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2)) := by ring
      _ = _ := by rw [h1]
  simp_rw [houter_eq]
  rw [integral_const_mul, integral_gaussian]
  rw [Real.rpow_neg (le_of_lt hD_pos), ← Real.sqrt_eq_rpow]
  have hsq2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi :=
    Real.sq_sqrt (le_of_lt Real.two_pi_pos)
  have hprod_sqrt : Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / (D / (4 * b))) =
      2 * Real.pi / Real.sqrt D := by
    rw [← Real.sqrt_mul (by positivity),
      show Real.pi / b * (Real.pi / (D / (4 * b))) = (2 * Real.pi) ^ 2 / D by
        field_simp [ne_of_gt hb_pos, ne_of_gt hD_pos]; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt Real.two_pi_pos)]
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / b) *
        Real.sqrt (Real.pi / (D / (4 * b))) =
      (Real.sqrt (2 * Real.pi) ^ 2)⁻¹ *
        (Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / (D / (4 * b)))) := by ring
    _ = (2 * Real.pi)⁻¹ * (2 * Real.pi / Real.sqrt D) := by rw [hsq2pi, hprod_sqrt]
    _ = (Real.sqrt D)⁻¹ := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt Real.two_pi_pos
      field_simp [h2pi, ne_of_gt (Real.sqrt_pos.mpr hD_pos)]

/-- Exact 2D Gaussian moment `J_1(s, t) = 𝔼[X Y exp(-(s X^2 + t Y^2))] = ρ D(s, t)^{-3/2}` for
`(X, Y) ~ correlatedGaussian ρ` (`|ρ| < 1`, `s, t > 0`). -/
theorem integral_correlatedGaussian_mul_exp_quad {ρ s t : ℝ}
    (hρ : |ρ| < 1) (hs : 0 < s) (ht : 0 < t) :
    ∫ p : ℝ × ℝ, p.1 * p.2 * Real.exp (-(p.1 ^ 2 * s + p.2 ^ 2 * t)) ∂correlatedGaussian ρ =
      ρ * (1 + 2 * s + 2 * t + 4 * s * t * (1 - ρ ^ 2)) ^ (-(3 / 2 : ℝ)) := by
  have h1mρ : 0 < 1 - ρ ^ 2 := by
    have := abs_lt.mp hρ; nlinarith
  let σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ2 : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (le_of_lt h1mρ)
  let b : ℝ := 1 / 2 + t * (1 - ρ ^ 2)
  let D : ℝ := 1 + 2 * s + 2 * t + 4 * s * t * (1 - ρ ^ 2)
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hmap_cont : Continuous (fun g : ℝ × ℝ ↦ (g.1, ρ * g.1 + σ * g.2)) :=
    continuous_fst.prodMk ((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd))
  have hf_cont : Continuous (fun p : ℝ × ℝ ↦
      p.1 * p.2 * Real.exp (-(p.1 ^ 2 * s + p.2 ^ 2 * t))) :=
    (continuous_fst.mul continuous_snd).mul
      (Real.continuous_exp.comp (((continuous_fst.pow 2).mul continuous_const).add
        ((continuous_snd.pow 2).mul continuous_const) |>.neg))
  rw [correlatedGaussian_def,
    MeasureTheory.integral_map hmap_cont.measurable.aemeasurable hf_cont.aestronglyMeasurable]
  have hbound : ∀ x y : ℝ, |x * y * Real.exp (-(x ^ 2 * s + y ^ 2 * t))| ≤
      (2 * Real.sqrt (s * t))⁻¹ := by
    intro x y
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hst : 0 < Real.sqrt (s * t) := Real.sqrt_pos.mpr (mul_pos hs ht)
    have ham : 2 * Real.sqrt (s * t) * |x * y| ≤ x ^ 2 * s + y ^ 2 * t := by
      have hsq : 0 ≤ (Real.sqrt s * |x| - Real.sqrt t * |y|) ^ 2 := sq_nonneg _
      have hs' : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
      have ht' : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
      have hst' : Real.sqrt s * Real.sqrt t = Real.sqrt (s * t) :=
        (Real.sqrt_mul (le_of_lt hs) t).symm
      have hexp : (Real.sqrt s * |x| - Real.sqrt t * |y|) ^ 2 =
          x ^ 2 * s + y ^ 2 * t - 2 * Real.sqrt (s * t) * (|x| * |y|) := by
        rw [sub_sq, mul_pow, mul_pow, hs', ht', sq_abs, sq_abs]
        linear_combination (-2 * |x| * |y|) * hst'
      rw [abs_mul]
      linarith
    have hexp_le : (x ^ 2 * s + y ^ 2 * t) * Real.exp (-(x ^ 2 * s + y ^ 2 * t)) ≤ 1 := by
      have h1 : x ^ 2 * s + y ^ 2 * t ≤ Real.exp (x ^ 2 * s + y ^ 2 * t) := by
        linarith [Real.add_one_le_exp (x ^ 2 * s + y ^ 2 * t)]
      rw [Real.exp_neg]
      exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    have hnn : 0 ≤ Real.exp (-(x ^ 2 * s + y ^ 2 * t)) := le_of_lt (Real.exp_pos _)
    nlinarith [mul_le_mul_of_nonneg_right ham hnn]
  have hint_prod : Integrable (fun g : ℝ × ℝ ↦
      g.1 * (ρ * g.1 + σ * g.2) * Real.exp (-(g.1 ^ 2 * s + (ρ * g.1 + σ * g.2) ^ 2 * t)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound (hf_cont.comp hmap_cont).aestronglyMeasurable (2 * Real.sqrt (s * t))⁻¹
      (Filter.Eventually.of_forall fun g ↦ by
        rw [Real.norm_eq_abs]; exact hbound g.1 (ρ * g.1 + σ * g.2))
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hgauss_one : (1 : NNReal) ≠ 0 := one_ne_zero
  simp_rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hgauss_one, smul_eq_mul,
    ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hexp_split (z w : ℝ) :
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2)) *
        (z * (ρ * z + σ * w) * Real.exp (-(z ^ 2 * s + (ρ * z + σ * w) ^ 2 * t))) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * (ρ / (2 * b)) * z ^ 2 *
          Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2)) *
        Real.exp (-b * (w + (t * ρ * σ / b) * z) ^ 2) +
      ((Real.sqrt (2 * Real.pi))⁻¹ * σ * z * Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2)) *
        ((w + (t * ρ * σ / b) * z) * Real.exp (-b * (w + (t * ρ * σ / b) * z) ^ 2)) := by
    have hexp_eq : Real.exp (-w ^ 2 / 2) * Real.exp (-(z ^ 2 * s + (ρ * z + σ * w) ^ 2 * t)) =
        Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2) *
          Real.exp (-b * (w + (t * ρ * σ / b) * z) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hb_ne : b ≠ 0 := ne_of_gt hb_pos
      field_simp [hb_ne]
      dsimp only [b, D]
      ring_nf
      rw [hσ2]
      ring
    have hcoeff : z * (ρ * z + σ * w) =
        (ρ / (2 * b)) * z ^ 2 + σ * z * (w + (t * ρ * σ / b) * z) := by
      have hb_ne : b ≠ 0 := ne_of_gt hb_pos
      field_simp [hb_ne]
      dsimp only [b]
      linear_combination (-2 * t * ρ * z ^ 2) * hσ2
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) *
          (z * (ρ * z + σ * w) * Real.exp (-(z ^ 2 * s + (ρ * z + σ * w) ^ 2 * t))) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (z * (ρ * z + σ * w)) *
          (Real.exp (-w ^ 2 / 2) * Real.exp (-(z ^ 2 * s + (ρ * z + σ * w) ^ 2 * t))) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * ((ρ / (2 * b)) * z ^ 2 +
            σ * z * (w + (t * ρ * σ / b) * z)) *
          (Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2) *
            Real.exp (-b * (w + (t * ρ * σ / b) * z) ^ 2)) := by rw [hcoeff, hexp_eq]
      _ = _ := by ring
  have hinner (z : ℝ) :
      ∫ w : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) *
          (z * (ρ * z + σ * w) * Real.exp (-(z ^ 2 * s + (ρ * z + σ * w) ^ 2 * t))) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (ρ / (2 * b)) * z ^ 2 *
        Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2) * Real.sqrt (Real.pi / b) := by
    simp_rw [hexp_split]
    have hi1 : Integrable (fun w : ℝ ↦ Real.exp (-b * (w + (t * ρ * σ / b) * z) ^ 2)) :=
      (integrable_exp_neg_mul_sq hb_pos).comp_add_right ((t * ρ * σ / b) * z)
    have hi2 : Integrable (fun w : ℝ ↦
        (w + (t * ρ * σ / b) * z) * Real.exp (-b * (w + (t * ρ * σ / b) * z) ^ 2)) := by
      have h0 : Integrable (fun u : ℝ ↦ u * Real.exp (-b * u ^ 2)) := by
        have hdom : Integrable (fun u : ℝ ↦ Real.exp (-(b / 2) * u ^ 2)) :=
          integrable_exp_neg_mul_sq (by linarith)
        refine (hdom.const_mul (1 / Real.sqrt (b / 2))).mono'
          ((continuous_id.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hsb : 0 < Real.sqrt (b / 2) := Real.sqrt_pos.mpr (by linarith)
        have hle : Real.sqrt (b / 2) * |u| ≤ Real.exp ((b / 2) * u ^ 2) := by
          have h1 : (Real.sqrt (b / 2) * |u| - 1) ^ 2 ≥ 0 := sq_nonneg _
          have h2 : Real.sqrt (b / 2) ^ 2 * |u| ^ 2 = (b / 2) * u ^ 2 := by
            rw [Real.sq_sqrt (by linarith), sq_abs]
          have h3 : 1 + (b / 2) * u ^ 2 ≤ Real.exp ((b / 2) * u ^ 2) := by
            linarith [Real.add_one_le_exp ((b / 2) * u ^ 2)]
          nlinarith
        have hmul : Real.exp (-b * u ^ 2) =
            Real.exp (-(b / 2) * u ^ 2) * (Real.exp ((b / 2) * u ^ 2))⁻¹ := by
          rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        rw [hmul, one_div, inv_mul_eq_div, le_div_iff₀ hsb]
        have : |u| * Real.sqrt (b / 2) * (Real.exp ((b / 2) * u ^ 2))⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
        nlinarith [Real.exp_pos (-(b / 2) * u ^ 2)]
      exact h0.comp_add_right ((t * ρ * σ / b) * z)
    rw [integral_add (hi1.const_mul _) (hi2.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_exp_neg_mul_add_sq, integral_add_mul_exp_neg_mul_add_sq, mul_zero, add_zero]
  simp_rw [hinner]
  have houter_eq (z : ℝ) :
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * (ρ / (2 * b)) * z ^ 2 *
          Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2) * Real.sqrt (Real.pi / b)) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * (ρ / (2 * b)) *
          Real.sqrt (Real.pi / b)) *
        (z ^ 2 * Real.exp (-(D / (4 * b)) * z ^ 2)) := by
    have h1 : Real.exp (-z ^ 2 / 2) * Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2) =
        Real.exp (-(D / (4 * b)) * z ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * (ρ / (2 * b)) * z ^ 2 *
            Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2) * Real.sqrt (Real.pi / b)) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * (ρ / (2 * b)) *
            Real.sqrt (Real.pi / b)) *
          (z ^ 2 * (Real.exp (-z ^ 2 / 2) * Real.exp (-(D / (4 * b) - 1 / 2) * z ^ 2))) := by ring
      _ = _ := by rw [h1]
  simp_rw [houter_eq]
  rw [integral_const_mul, integral_sq_mul_exp_neg_mul_sq (by positivity)]
  have hsq2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi :=
    Real.sq_sqrt (le_of_lt Real.two_pi_pos)
  have hprod_sqrt : Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / (D / (4 * b))) =
      2 * Real.pi / Real.sqrt D := by
    rw [← Real.sqrt_mul (by positivity),
      show Real.pi / b * (Real.pi / (D / (4 * b))) = (2 * Real.pi) ^ 2 / D by
        field_simp [ne_of_gt hb_pos, ne_of_gt hD_pos]; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt Real.two_pi_pos)]
  have hD_pow : D ^ (-(3 / 2 : ℝ)) = (D * Real.sqrt D)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hD_pos), show (3 / 2 : ℝ) = 1 + 1 / 2 by ring,
      Real.rpow_add hD_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hD_pow]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt Real.two_pi_pos
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hsD_ne : Real.sqrt D ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD_pos)
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * (ρ / (2 * b)) *
        Real.sqrt (Real.pi / b) * (Real.sqrt (Real.pi / (D / (4 * b))) / (2 * (D / (4 * b)))) =
      (Real.sqrt (2 * Real.pi) ^ 2)⁻¹ * (ρ / (2 * b)) *
        (Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / (D / (4 * b)))) / (2 * (D / (4 * b))) := by
      ring
    _ = (2 * Real.pi)⁻¹ * (ρ / (2 * b)) * (2 * Real.pi / Real.sqrt D) / (2 * (D / (4 * b))) := by
      rw [hsq2pi, hprod_sqrt]
    _ = ρ * (D * Real.sqrt D)⁻¹ := by
      field_simp [h2pi, hb_ne, hD_ne, hsD_ne]
      ring

end SchwingerGaussian

/-! ### Exact evaluation of the 2D Schwinger integral via `s = u / (2 (1 - u))` -/

section SchwingerToHypergeometric

/-- Key 1D Beta-type integral `∫ u in Ioo 0 1, u^(n - 1/2) * (1 - u) = 1 / ((n + 1/2)(n + 3/2))`. -/
theorem integral_Ioo_rpow_mul_one_sub (n : ℕ) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ ((n : ℝ) - 1 / 2) * (1 - u) =
      1 / (((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2)) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hrew : ∀ u ∈ Ioo (0 : ℝ) 1,
      u ^ ((n : ℝ) - 1 / 2) * (1 - u) = u ^ ((n : ℝ) - 1 / 2) - u ^ ((n : ℝ) + 1 / 2) := by
    intro u hu
    have h1 : u ^ ((n : ℝ) - 1 / 2) * u = u ^ ((n : ℝ) + 1 / 2) := by
      rw [← Real.rpow_add_one (ne_of_gt hu.1)]
      congr 1; ring
    linarith [mul_sub (u ^ ((n : ℝ) - 1 / 2)) 1 u]
  have hcongr : ∫ u in (0 : ℝ)..1, u ^ ((n : ℝ) - 1 / 2) * (1 - u) =
      ∫ u in (0 : ℝ)..1, (u ^ ((n : ℝ) - 1 / 2) - u ^ ((n : ℝ) + 1 / 2)) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hrew
  rw [hcongr, intervalIntegral.integral_sub
    (intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) n])),
    integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) n])),
    integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) n]))]
  rw [Real.one_rpow, Real.one_rpow,
    Real.zero_rpow (ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) n])),
    Real.zero_rpow (ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) n]))]
  have h1 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
  rw [show (n : ℝ) - 1 / 2 + 1 = (n : ℝ) + 1 / 2 by ring,
    show (n : ℝ) + 1 / 2 + 1 = (n : ℝ) + 3 / 2 by ring]
  field_simp [h1, h2]
  ring

/-- 1D change of variables `s = u / (2 (1 - u))` from `Ioo 0 1` onto `Ioi 0`. -/
theorem integral_Ioi_change_var_half (g : ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2 : ℝ)) * g s =
      ∫ u in Ioo (0 : ℝ) 1,
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(3 / 2 : ℝ)) *
          g (u / (2 * (1 - u))) := by
  let φ : ℝ → ℝ := fun u ↦ u / (2 * (1 - u))
  have himage : φ '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_image, mem_Ioo, mem_Ioi, φ]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact div_pos hu0 (by linarith)
    · intro hs
      refine ⟨2 * s / (1 + 2 * s), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_one (by positivity)]; linarith
      · have hne : 1 + 2 * s ≠ 0 := by positivity
        field_simp [hne]; ring
  have hinj : Set.InjOn φ (Ioo 0 1) := by
    intro u hu v hv heq
    dsimp only [φ] at heq
    have hu1 : 2 * (1 - u) ≠ 0 := by linarith [hu.2]
    have hv1 : 2 * (1 - v) ≠ 0 := by linarith [hv.2]
    have hmul : u * (2 * (1 - v)) = v * (2 * (1 - u)) := (div_eq_div_iff hu1 hv1).mp heq
    linarith
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (1 / (2 * (1 - u) ^ 2)) (Ioo 0 1) u := by
    intro u hu
    have hne : 2 * (1 - u) ≠ 0 := by linarith [hu.2]
    have h1 : HasDerivAt φ ((1 * (2 * (1 - u)) - u * (-2)) / (2 * (1 - u)) ^ 2) u :=
      (hasDerivAt_id u).div
        (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul 2 |>.congr_deriv (by ring))
        hne
    have hsimp : (1 * (2 * (1 - u)) - u * (-2)) / (2 * (1 - u)) ^ 2 = 1 / (2 * (1 - u) ^ 2) := by
      have hne' : 1 - u ≠ 0 := by linarith [hu.2]
      field_simp [hne']
      ring
    rw [hsimp] at h1
    exact h1.hasDerivWithinAt
  rw [← himage, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [smul_eq_mul, abs_of_pos (by have := hu.2; positivity)]
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  dsimp only [φ]
  rw [Real.div_rpow (le_of_lt hu0) (by positivity),
    Real.mul_rpow (by norm_num) (le_of_lt hu1)]
  have h1u : ((1 - u) ^ 2)⁻¹ / (1 - u) ^ (-(1 / 2 : ℝ)) = (1 - u) ^ (-(3 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, show ((1 - u) ^ 2)⁻¹ = (1 - u) ^ (-(2 : ℝ)) by
        rw [Real.rpow_neg (le_of_lt hu1), Real.rpow_two],
      ← Real.rpow_neg (le_of_lt hu1), neg_neg, ← Real.rpow_add hu1]
    congr 1; norm_num
  have h2mul : (2 : ℝ)⁻¹ / (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg (by norm_num), neg_neg,
      ← Real.rpow_add (by norm_num)]
    congr 1; norm_num
  calc
    1 / (2 * (1 - u) ^ 2) * (u ^ (-(1 / 2 : ℝ)) / ((2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        (1 - u) ^ (-(1 / 2 : ℝ))) * g (u / (2 * (1 - u)))) =
      ((2 : ℝ)⁻¹ / (2 : ℝ) ^ (-(1 / 2 : ℝ))) * u ^ (-(1 / 2 : ℝ)) *
        (((1 - u) ^ 2)⁻¹ / (1 - u) ^ (-(1 / 2 : ℝ))) * g (u / (2 * (1 - u))) := by
      rw [one_div, mul_inv]; ring
    _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(3 / 2 : ℝ)) *
        g (u / (2 * (1 - u))) := by rw [h2mul, h1u]

/-- Exact evaluation of the 2D Schwinger integral for `|ρ| < 1`:
`∫_{s>0} ∫_{t>0} s^{-1/2} t^{-1/2} (1 + 2s + 2t + 4st(1-ρ²))^{-5/2} dt ds
  = (8 / 9) * ₂F₁(1/2, 1/2; 5/2; ρ²)`. -/
theorem schwinger_double_integral_eq_hyp2F1 {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
        s ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) *
          (1 + 2 * s + 2 * t + 4 * s * t * (1 - ρ ^ 2)) ^ (-(5 / 2 : ℝ)) =
      (8 / 9 : ℝ) * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (ρ ^ 2) := by
  have hρ2_lt : ρ ^ 2 < 1 := by
    have := abs_lt.mp hρ; nlinarith
  have hD_sub (u v : ℝ) (hu1 : u < 1) (hv1 : v < 1) :
      1 + 2 * (u / (2 * (1 - u))) + 2 * (v / (2 * (1 - v))) +
        4 * (u / (2 * (1 - u))) * (v / (2 * (1 - v))) * (1 - ρ ^ 2) =
      (1 - ρ ^ 2 * u * v) / ((1 - u) * (1 - v)) := by
    have h1u : 1 - u ≠ 0 := by linarith
    have h1v : 1 - v ≠ 0 := by linarith
    field_simp [h1u, h1v]
    ring
  have hcv : ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
        s ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) *
          (1 + 2 * s + 2 * t + 4 * s * t * (1 - ρ ^ 2)) ^ (-(5 / 2 : ℝ)) =
      (1 / 2 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioo (0 : ℝ) 1,
        u ^ (-(1 / 2 : ℝ)) * (1 - u) * (v ^ (-(1 / 2 : ℝ)) * (1 - v)) *
          (1 / (1 - ρ ^ 2 * u * v) ^ (5 / 2 : ℝ)) := by
    have hstep1 : ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
          s ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) *
            (1 + 2 * s + 2 * t + 4 * s * t * (1 - ρ ^ 2)) ^ (-(5 / 2 : ℝ)) =
        ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2 : ℝ)) *
          (∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) *
            (1 + 2 * s + 2 * t + 4 * s * t * (1 - ρ ^ 2)) ^ (-(5 / 2 : ℝ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hstep1, integral_Ioi_change_var_half]
    simp_rw [integral_Ioi_change_var_half]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have h1v : 0 < 1 - v := by linarith [hv.2]
    have huv_lt : u * v < 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
    have h1ruv : 0 < 1 - ρ ^ 2 * u * v := by
      have : ρ ^ 2 * (u * v) < 1 := by nlinarith [sq_nonneg ρ, hρ2_lt, mul_pos hu.1 hv.1]
      linarith
    have hrpow_frac :
        ((1 - ρ ^ 2 * u * v) / ((1 - u) * (1 - v))) ^ (-(5 / 2 : ℝ)) =
        (1 - u) ^ (5 / 2 : ℝ) * (1 - v) ^ (5 / 2 : ℝ) / (1 - ρ ^ 2 * u * v) ^ (5 / 2 : ℝ) := by
      rw [Real.div_rpow (le_of_lt h1ruv) (by positivity),
        Real.mul_rpow (le_of_lt h1u) (le_of_lt h1v),
        Real.rpow_neg (le_of_lt h1ruv), Real.rpow_neg (le_of_lt h1u), Real.rpow_neg (le_of_lt h1v)]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos h1ruv _),
        ne_of_gt (Real.rpow_pos_of_pos h1u _), ne_of_gt (Real.rpow_pos_of_pos h1v _)]
    rw [hD_sub u v hu.2 hv.2, hrpow_frac]
    have h2sq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    have hpow_u : (1 - u) ^ (-(3 / 2 : ℝ)) * (1 - u) ^ (5 / 2 : ℝ) = 1 - u := by
      rw [← Real.rpow_add h1u]; norm_num
    have hpow_v : (1 - v) ^ (-(3 / 2 : ℝ)) * (1 - v) ^ (5 / 2 : ℝ) = 1 - v := by
      rw [← Real.rpow_add h1v]; norm_num
    calc
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(3 / 2 : ℝ)) *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ)) * (1 - v) ^ (-(3 / 2 : ℝ)) *
            ((1 - u) ^ (5 / 2 : ℝ) * (1 - v) ^ (5 / 2 : ℝ) / (1 - ρ ^ 2 * u * v) ^ (5 / 2 : ℝ))) =
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
          (u ^ (-(1 / 2 : ℝ)) * ((1 - u) ^ (-(3 / 2 : ℝ)) * (1 - u) ^ (5 / 2 : ℝ))) *
          (v ^ (-(1 / 2 : ℝ)) * ((1 - v) ^ (-(3 / 2 : ℝ)) * (1 - v) ^ (5 / 2 : ℝ))) *
          (1 / (1 - ρ ^ 2 * u * v) ^ (5 / 2 : ℝ)) := by ring
      _ = (1 / 2 : ℝ) * (u ^ (-(1 / 2 : ℝ)) * (1 - u) * (v ^ (-(1 / 2 : ℝ)) * (1 - v)) *
          (1 / (1 - ρ ^ 2 * u * v) ^ (5 / 2 : ℝ))) := by
        rw [h2sq, hpow_u, hpow_v]; ring
  rw [hcv]
  let μ01 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hterm_val (n : ℕ) :
      ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioo (0 : ℝ) 1,
        ((ascPochhammer ℝ n).eval (5 / 2) / (n.factorial : ℝ)) * (ρ ^ 2) ^ n *
          (u ^ ((n : ℝ) - 1 / 2) * (1 - u)) * (v ^ ((n : ℝ) - 1 / 2) * (1 - v)) =
      (16 / 9 : ℝ) * (hyp2F1HalfCoeff n * (ρ ^ 2) ^ n) := by
    have hin (u : ℝ) :
        ∫ v in Ioo (0 : ℝ) 1,
          ((ascPochhammer ℝ n).eval (5 / 2) / (n.factorial : ℝ)) * (ρ ^ 2) ^ n *
            (u ^ ((n : ℝ) - 1 / 2) * (1 - u)) * (v ^ ((n : ℝ) - 1 / 2) * (1 - v)) =
        (((ascPochhammer ℝ n).eval (5 / 2) / (n.factorial : ℝ)) * (ρ ^ 2) ^ n *
          (1 / (((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2)))) * (u ^ ((n : ℝ) - 1 / 2) * (1 - u)) := by
      rw [integral_const_mul, integral_Ioo_rpow_mul_one_sub n]
      ring
    simp_rw [hin]
    rw [integral_const_mul, integral_Ioo_rpow_mul_one_sub n]
    have hcb := coeff_binomial_to_hyp2F1 n
    have h1 : ((ascPochhammer ℝ n).eval (5 / 2) / (n.factorial : ℝ)) * (ρ ^ 2) ^ n *
          (1 / (((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2))) *
          (1 / (((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2))) =
        ((ascPochhammer ℝ n).eval (5 / 2) /
          ((n.factorial : ℝ) * ((n : ℝ) + 1 / 2) ^ 2 * ((n : ℝ) + 3 / 2) ^ 2)) * (ρ ^ 2) ^ n := by
      field_simp [ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos n)),
        show (n : ℝ) + 1 / 2 ≠ 0 by positivity, show (n : ℝ) + 3 / 2 ≠ 0 by positivity]
    rw [h1, hcb]
    ring
  have hsum_terms : Summable (fun n : ℕ ↦ (16 / 9 : ℝ) * (hyp2F1HalfCoeff n * (ρ ^ 2) ^ n)) := by
    have hgeom : Summable (fun n : ℕ ↦ (16 / 9 : ℝ) * (ρ ^ 2) ^ n) :=
      (summable_geometric_of_lt_one (sq_nonneg ρ) hρ2_lt).mul_left (16 / 9 : ℝ)
    refine Summable.of_nonneg_of_le (fun n ↦ by
      have := le_of_lt (hyp2F1HalfCoeff_pos n); positivity) (fun n ↦ ?_) hgeom
    have hcle : hyp2F1HalfCoeff n ≤ 1 :=
      (hyp2F1HalfCoeff_anti (Nat.zero_le n)).trans_eq hyp2F1HalfCoeff_zero
    nlinarith [pow_nonneg (sq_nonneg ρ) n]
  let F : ℕ → ℝ × ℝ → ℝ := fun n q ↦
    ((ascPochhammer ℝ n).eval (5 / 2) / (n.factorial : ℝ)) * (ρ ^ 2) ^ n *
      (q.1 ^ ((n : ℝ) - 1 / 2) * (1 - q.1)) * (q.2 ^ ((n : ℝ) - 1 / 2) * (1 - q.2))
  have hF_nn (n : ℕ) (q : ℝ × ℝ) (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) : 0 ≤ F n q := by
    have h5 := le_of_lt (ascPochhammer_eval_pos (show (0 : ℝ) < 5 / 2 by norm_num) n)
    have h1u : 0 ≤ 1 - q.1 := by linarith [hq.1.2]
    have h1v : 0 ≤ 1 - q.2 := by linarith [hq.2.2]
    have hu : 0 ≤ q.1 ^ ((n : ℝ) - 1 / 2) := Real.rpow_nonneg (le_of_lt hq.1.1) _
    have hv : 0 ≤ q.2 ^ ((n : ℝ) - 1 / 2) := Real.rpow_nonneg (le_of_lt hq.2.1) _
    dsimp only [F]
    positivity
  have hF_int (n : ℕ) : Integrable (F n) (μ01.prod μ01) := by
    have h1d : Integrable (fun u : ℝ ↦ u ^ ((n : ℝ) - 1 / 2) * (1 - u)) μ01 := by
      have hi : IntervalIntegrable (fun u : ℝ ↦ u ^ ((n : ℝ) - 1 / 2) * (1 - u)) volume 0 1 := by
        have hsub : IntervalIntegrable
            (fun u : ℝ ↦ u ^ ((n : ℝ) - 1 / 2) - u ^ ((n : ℝ) + 1 / 2)) volume 0 1 :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) n])).sub
            (intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        refine hsub.congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        refine Filter.Eventually.of_forall fun u hu ↦ ?_
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        have h1 : u ^ ((n : ℝ) - 1 / 2) * u = u ^ ((n : ℝ) + 1 / 2) := by
          rw [← Real.rpow_add_one (ne_of_gt hu.1)]; congr 1; ring
        linarith [mul_sub (u ^ ((n : ℝ) - 1 / 2)) 1 u]
      have hIoc : IntegrableOn (fun u : ℝ ↦ u ^ ((n : ℝ) - 1 / 2) * (1 - u)) (Ioc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi
      exact hIoc.mono_set Ioo_subset_Ioc_self
    have hprod : Integrable (fun q : ℝ × ℝ ↦
        (q.1 ^ ((n : ℝ) - 1 / 2) * (1 - q.1)) * (q.2 ^ ((n : ℝ) - 1 / 2) * (1 - q.2)))
        (μ01.prod μ01) := h1d.mul_prod h1d
    have hF_eq : F n = fun q ↦
        (((ascPochhammer ℝ n).eval (5 / 2) / (n.factorial : ℝ)) * (ρ ^ 2) ^ n) *
          ((q.1 ^ ((n : ℝ) - 1 / 2) * (1 - q.1)) * (q.2 ^ ((n : ℝ) - 1 / 2) * (1 - q.2))) := by
      funext q; dsimp only [F]; ring
    rw [hF_eq]
    exact hprod.const_mul _
  have hF_int_eq (n : ℕ) :
      ∫ q, F n q ∂(μ01.prod μ01) = (16 / 9 : ℝ) * (hyp2F1HalfCoeff n * (ρ ^ 2) ^ n) := by
    rw [MeasureTheory.integral_prod (F n) (hF_int n)]
    exact hterm_val n
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ q, ‖F n q‖ ∂(μ01.prod μ01)) := by
    have heq : (fun n : ℕ ↦ ∫ q, ‖F n q‖ ∂(μ01.prod μ01)) =
        fun n ↦ (16 / 9 : ℝ) * (hyp2F1HalfCoeff n * (ρ ^ 2) ^ n) := by
      funext n
      rw [← hF_int_eq n]
      refine integral_congr_ae ?_
      have hae : ∀ᵐ q ∂(μ01.prod μ01), q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hae] with q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn n q hq)]
    rw [heq]
    exact hsum_terms
  have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hpoint_tsum : ∀ᵐ q ∂(μ01.prod μ01),
      ∑' n : ℕ, F n q =
        q.1 ^ (-(1 / 2 : ℝ)) * (1 - q.1) * (q.2 ^ (-(1 / 2 : ℝ)) * (1 - q.2)) *
          (1 / (1 - ρ ^ 2 * q.1 * q.2) ^ (5 / 2 : ℝ)) := by
    have hae : ∀ᵐ q ∂(μ01.prod μ01), q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hae] with q hq
    have hx_abs : |ρ ^ 2 * q.1 * q.2| < 1 := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ρ) (le_of_lt hq.1.1)) (le_of_lt hq.2.1))]
      have h1 : q.1 * q.2 < 1 := by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
      have h2 : ρ ^ 2 * (q.1 * q.2) < 1 := by nlinarith [sq_nonneg ρ, hρ2_lt, mul_pos hq.1.1 hq.2.1]
      linarith
    have hhs := (hasSum_one_div_one_sub_rpow_five_halves hx_abs).mul_left
      (q.1 ^ (-(1 / 2 : ℝ)) * (1 - q.1) * (q.2 ^ (-(1 / 2 : ℝ)) * (1 - q.2)))
    have hfn : (fun n : ℕ ↦ q.1 ^ (-(1 / 2 : ℝ)) * (1 - q.1) *
        (q.2 ^ (-(1 / 2 : ℝ)) * (1 - q.2)) *
        (((ascPochhammer ℝ n).eval (5 / 2) / (n.factorial : ℝ)) * (ρ ^ 2 * q.1 * q.2) ^ n)) =
        fun n ↦ F n q := by
      funext n
      dsimp only [F]
      rw [mul_pow, mul_pow,
        show q.1 ^ ((n : ℝ) - 1 / 2) = q.1 ^ (-(1 / 2 : ℝ)) * q.1 ^ n by
          rw [← Real.rpow_natCast q.1 n, ← Real.rpow_add hq.1.1]; congr 1; ring,
        show q.2 ^ ((n : ℝ) - 1 / 2) = q.2 ^ (-(1 / 2 : ℝ)) * q.2 ^ n by
          rw [← Real.rpow_natCast q.2 n, ← Real.rpow_add hq.2.1]; congr 1; ring]
      ring
    rw [hfn] at hhs
    exact hhs.tsum_eq
  have hprod_int_target : Integrable (fun q : ℝ × ℝ ↦
      q.1 ^ (-(1 / 2 : ℝ)) * (1 - q.1) * (q.2 ^ (-(1 / 2 : ℝ)) * (1 - q.2)) *
        (1 / (1 - ρ ^ 2 * q.1 * q.2) ^ (5 / 2 : ℝ))) (μ01.prod μ01) := by
    have hval_ne : ∫ q, (∑' n : ℕ, F n q) ∂(μ01.prod μ01) ≠ 0 := by
      rw [← htsum_eq]
      simp_rw [hF_int_eq]
      have h0 : 0 < (16 / 9 : ℝ) * (hyp2F1HalfCoeff 0 * (ρ ^ 2) ^ 0) := by
        rw [hyp2F1HalfCoeff_zero]; norm_num
      have hle : (16 / 9 : ℝ) * (hyp2F1HalfCoeff 0 * (ρ ^ 2) ^ 0) ≤
          ∑' n : ℕ, (16 / 9 : ℝ) * (hyp2F1HalfCoeff n * (ρ ^ 2) ^ n) :=
        hsum_terms.le_tsum 0 fun n _ ↦ by
          have := le_of_lt (hyp2F1HalfCoeff_pos n); positivity
      linarith
    exact (integrable_of_integral_ne_zero hval_ne).congr hpoint_tsum
  have hdouble :
      ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioo (0 : ℝ) 1,
        u ^ (-(1 / 2 : ℝ)) * (1 - u) * (v ^ (-(1 / 2 : ℝ)) * (1 - v)) *
          (1 / (1 - ρ ^ 2 * u * v) ^ (5 / 2 : ℝ)) =
      (16 / 9 : ℝ) * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (ρ ^ 2) := by
    rw [← MeasureTheory.integral_prod _ hprod_int_target,
      ← integral_congr_ae hpoint_tsum, ← htsum_eq]
    simp_rw [hF_int_eq]
    rw [tsum_mul_left, hyp2F1_half_eq_tsum]
  rw [hdouble]
  ring

end SchwingerToHypergeometric

end Papers.arxiv_2209_02589
