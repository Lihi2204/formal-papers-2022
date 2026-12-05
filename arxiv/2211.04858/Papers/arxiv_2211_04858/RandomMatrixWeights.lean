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
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2211_04858.Weights

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Random Matrix Weights, Binomial Expansion, and Real Mellin Transform

Formalizes the random matrix weights `rmtWeight` of Section 3.5 ("Connection to random matrix
theory") of Walter Van Assche and Thomas Wolfs, *"Multiple orthogonal polynomials associated with
the exponential integral"* (`arXiv:2211.04858`), proved under standard Lean axioms:

1. **RMT weights (`rmtWeight`)**: defines the Mellin-convolution weight
   $w_k(x) = \int_0^1 t^{a+b}(1-t)^{n_2-1}(x/t)^{a+k} e^{-x/t} \, dt / t$, proves continuity on
   `(0, ∞)` and `rpow`-weighted integrability.
2. **Binomial expansion and statement discrepancy**: proves the repaired exponential-integral
   binomial expansion `rmtWeight_eq_sum_expIntegral` and the counterexample
   `rmtWeight_literal_counterexample` to the literal formula printed in the source.
3. **Real Mellin transform**: computes `realMellin (rmtWeight a b n₂ k) s` via
   `realMellin_mellinMulConv`.

## Main declarations

* `rmtWeight`, `rmtWeight_def`, `rmtWeight_eq_integral_Ioi_one`, `continuousOn_rmtWeight`,
  `integrableOn_rmtWeight_mul_rpow`, `rmtWeight_eq_sum_expIntegral`,
  `rmtWeight_literal_counterexample`, `realMellin_rmtWeight`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`), Section 3.5:
  - Weight formula & binomial expansion (lines 777–780): `rmtWeight`,
    `rmtWeight_eq_sum_expIntegral`, `rmtWeight_literal_counterexample`.
  - Weight Mellin transform (line 809): `realMellin_rmtWeight`.

## Formalization notes

* In Section 3.5 (line 779 of `MOP_ExpInt_Rev.tex`), the exponential-integral expansion of
  `w_k(x)` literally prints `\binom{n_2 - 1}{k} E_{b + j - k}(x)` instead of
  `\binom{n_2 - 1}{j} E_{b + j + 1 - k}(x)`. Under all standing assumptions (`0 ≤ a`, `0 ≤ b`,
  `1 ≤ n₂`, `k < n₁ + n₂`, `0 < x`), `rmtWeight_literal_counterexample` refutes the literal
  formula at `a = 0`, `b = 1`, `n₁ = 1`, `n₂ = 1`, `k = 1`, `x = 1` (where the literal sum
  vanishes since `\binom{0}{1} = 0`, whereas `w_1(1) = E_1(1) > 0`), and
  `rmtWeight_eq_sum_expIntegral` proves the corrected identity.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter Finset MeasureTheory Set
open scoped Nat Topology

/-! ### 1. RMT Weights, Analytic Regularity, and Binomial Expansion -/

section RMTWeight

/-- The random matrix weight $w_k(x) = \int_0^1 t^{a+b}(1-t)^{n_2-1}(x/t)^{a+k} e^{-x/t} dt/t$
arising as the Mellin convolution of a beta density and a gamma density. -/
def rmtWeight (a b : ℝ) (n₂ k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1,
    t ^ (a + b) * (1 - t) ^ (n₂ - 1) * (x / t) ^ (a + (k : ℝ)) * Real.exp (-(x / t)) / t

/-- Definitional unfolding of `rmtWeight`. -/
theorem rmtWeight_def (a b : ℝ) (n₂ k : ℕ) (x : ℝ) :
    rmtWeight a b n₂ k x = ∫ t in Ioo (0 : ℝ) 1,
      t ^ (a + b) * (1 - t) ^ (n₂ - 1) * (x / t) ^ (a + (k : ℝ)) *
        Real.exp (-(x / t)) / t := by
  rfl

/-- Change-of-variables representation of `rmtWeight` on `(1, ∞)` via `t = u⁻¹` for `0 < x`. -/
theorem rmtWeight_eq_integral_Ioi_one (a b : ℝ) (n₂ k : ℕ) {x : ℝ} (hx : 0 < x) :
    rmtWeight a b n₂ k x = x ^ (a + (k : ℝ)) * ∫ u in Ioi (1 : ℝ),
      (1 - u⁻¹) ^ (n₂ - 1) * u ^ ((k : ℝ) - b - 1) * Real.exp (-(x * u)) := by
  have himg : (fun u : ℝ ↦ u⁻¹) '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨inv_pos.mpr (zero_lt_one.trans hu), inv_lt_one_of_one_lt₀ hu⟩
    · intro ht
      exact ⟨t⁻¹, (one_lt_inv₀ ht.1).mpr ht.2, inv_inv t⟩
  have hderiv : ∀ u ∈ Ioi (1 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ t⁻¹) (-(u ^ 2)⁻¹) (Ioi 1) u := fun u hu ↦
    (hasDerivAt_inv (zero_lt_one.trans hu).ne').hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ t⁻¹) (Ioi (1 : ℝ)) := fun _ _ _ _ h ↦ inv_inj.mp h
  rw [rmtWeight_def, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu
  rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0)), smul_eq_mul,
    div_inv_eq_mul, div_inv_eq_mul, Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le,
    Real.mul_rpow hx.le hu0.le]
  have hu2 : (u ^ 2)⁻¹ = u ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le]; norm_num
  have hpow : u ^ (-2 : ℝ) * u ^ (-(a + b)) * u ^ (a + (k : ℝ)) * u =
      u ^ ((k : ℝ) - b - 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one u]
    rw [← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
    congr 1; ring
  rw [hu2]
  linear_combination (x ^ (a + (k : ℝ)) * (1 - u⁻¹) ^ (n₂ - 1) * Real.exp (-(x * u))) * hpow

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi_one (p : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ u ^ p * Real.exp (-(c * u))) (Ioi 1) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ u ^ ((max p 0 + 1) - 1) * Real.exp (-(c * u))) (Ioi 1) :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := max p 0 + 1) (c := c) (a := 1)
      (by positivity) hc zero_le_one
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ p * Real.exp (-(c * u))) (Ioi 1) :=
    (continuousOn_id.rpow_const fun u (hu : 1 < u) ↦ Or.inl (zero_lt_one.trans hu).ne').mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
  rw [Real.norm_of_nonneg (by positivity), add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hu.le (le_max_left p 0))
    (Real.exp_pos _).le

/-- Continuity of `rmtWeight a b n₂ k` on `(0, ∞)`. -/
theorem continuousOn_rmtWeight (a b : ℝ) (n₂ k : ℕ) :
    ContinuousOn (rmtWeight a b n₂ k) (Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun x₀ (hx₀ : 0 < x₀) ↦ ?_
  set ε : ℝ := x₀ / 2 with hε_def
  have hε : 0 < ε := half_pos hx₀
  let F : ℝ → ℝ → ℝ := fun x u ↦
    (1 - u⁻¹) ^ (n₂ - 1) * u ^ ((k : ℝ) - b - 1) * Real.exp (-(x * u))
  have hcont_int : ContinuousAt (fun x : ℝ ↦ ∫ u in Ioi (1 : ℝ), F x u) x₀ := by
    refine continuousAt_of_dominated
      (bound := fun u ↦ u ^ ((k : ℝ) - b - 1) * Real.exp (-(ε * u))) ?_ ?_
      (integrableOn_rpow_mul_exp_neg_mul_Ioi_one ((k : ℝ) - b - 1) hε) ?_
    · refine Eventually.of_forall fun x ↦ ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (((continuousOn_const.sub (continuousOn_id.inv₀ fun u (hu : 1 < u) ↦
          (zero_lt_one.trans hu).ne')).pow _).mul
        (continuousOn_id.rpow_const fun u (hu : 1 < u) ↦
          Or.inl (zero_lt_one.trans hu).ne')).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
    · filter_upwards [Metric.ball_mem_nhds x₀ hε] with x hx
      have hεx : ε < x := by
        have habs : |x - x₀| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hx
        linarith [(abs_lt.mp habs).1, hε_def]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      have hu0 : 0 < u := zero_lt_one.trans hu
      have h1u0 : 0 ≤ 1 - u⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hu.le)
      have h1u1 : (1 - u⁻¹) ^ (n₂ - 1) ≤ 1 := pow_le_one₀ h1u0 (by linarith [inv_pos.mpr hu0])
      have hexp : Real.exp (-(x * u)) ≤ Real.exp (-(ε * u)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [Real.norm_of_nonneg (by positivity)]
      calc (1 - u⁻¹) ^ (n₂ - 1) * u ^ ((k : ℝ) - b - 1) * Real.exp (-(x * u))
        _ ≤ 1 * u ^ ((k : ℝ) - b - 1) * Real.exp (-(ε * u)) := by gcongr
        _ = u ^ ((k : ℝ) - b - 1) * Real.exp (-(ε * u)) := by ring
    · exact Eventually.of_forall fun u ↦ (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg)).continuousAt
  have hprod : ContinuousAt (fun x : ℝ ↦ x ^ (a + (k : ℝ)) * ∫ u in Ioi (1 : ℝ), F x u) x₀ :=
    (Real.continuousAt_rpow_const x₀ (a + (k : ℝ)) (Or.inl hx₀.ne')).mul hcont_int
  refine hprod.congr ?_
  filter_upwards [eventually_gt_nhds hx₀] with x hx
  exact (rmtWeight_eq_integral_Ioi_one a b n₂ k hx).symm

private def rmtGammaKernel (a : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  u ^ (a + (k : ℝ)) * Real.exp (-u)

private def rmtBetaKernel (a b : ℝ) (n₂ : ℕ) (t : ℝ) : ℝ :=
  (Ioo (0 : ℝ) 1).indicator (fun u ↦ u ^ (a + b) * (1 - u) ^ (n₂ - 1)) t

private lemma rmtWeight_eq_mellinConv (a b : ℝ) (n₂ k : ℕ) (x : ℝ) :
    rmtWeight a b n₂ k x =
      ∫ t in Ioi (0 : ℝ), t⁻¹ * (rmtGammaKernel a k (x / t) * rmtBetaKernel a b n₂ t) := by
  have heq : EqOn (fun t : ℝ ↦ t⁻¹ * (rmtGammaKernel a k (x / t) * rmtBetaKernel a b n₂ t))
      ((Ioo (0 : ℝ) 1).indicator fun t : ℝ ↦
        t ^ (a + b) * (1 - t) ^ (n₂ - 1) * (x / t) ^ (a + (k : ℝ)) * Real.exp (-(x / t)) / t)
      (Ioi 0) := by
    intro t _
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [rmtGammaKernel, rmtBetaKernel, indicator_of_mem ht]; ring
    · simp [rmtBetaKernel, ht]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
    show Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 from inter_eq_right.mpr Ioo_subset_Ioi_self,
    rmtWeight_def]

private lemma integrableOn_rmtGammaKernel_mul_rpow (a : ℝ) (k : ℕ) {s : ℝ}
    (hs : -a - (k : ℝ) < s) :
    IntegrableOn (fun x : ℝ ↦ rmtGammaKernel a k x * x ^ (s - 1)) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg (s := s + a + (k : ℝ)) (by linarith)).congr_fun
    (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only [rmtGammaKernel]
  have hpow : x ^ (s + a + (k : ℝ) - 1) = x ^ (a + (k : ℝ)) * x ^ (s - 1) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [hpow]; ring

private lemma realMellin_rmtGammaKernel (a : ℝ) (k : ℕ) {s : ℝ} (hs : -a - (k : ℝ) < s) :
    realMellin (rmtGammaKernel a k) s = Real.Gamma (s + a + (k : ℝ)) := by
  rw [realMellin_def, ← integral_rpow_mul_exp_neg (s := s + a + (k : ℝ)) (by linarith)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  dsimp only [rmtGammaKernel]
  have hpow : x ^ (s + a + (k : ℝ) - 1) = x ^ (a + (k : ℝ)) * x ^ (s - 1) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [hpow]; ring

private lemma rmtBetaKernel_mul_rpow_eqOn (a b : ℝ) (n₂ : ℕ) (s : ℝ) :
    EqOn (fun t : ℝ ↦ rmtBetaKernel a b n₂ t * t ^ (s - 1))
      ((Ioo (0 : ℝ) 1).indicator
        (fun t : ℝ ↦ t ^ ((s + a + b) - 1) * (1 - t) ^ (((max n₂ 1 : ℕ) : ℝ) - 1)))
      (Ioi 0) := by
  intro t _
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · simp only [rmtBetaKernel, indicator_of_mem ht]
    have hpow : (((max n₂ 1 : ℕ) : ℝ) - 1) = ((n₂ - 1 : ℕ) : ℝ) := by
      have h1 : 1 ≤ max n₂ 1 := le_max_right n₂ 1
      have h2 : max n₂ 1 - 1 = n₂ - 1 := by omega
      rw [← h2, Nat.cast_sub h1, Nat.cast_one]
    have hpow2 : t ^ ((s + a + b) - 1) = t ^ (a + b) * t ^ (s - 1) := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    rw [hpow, Real.rpow_natCast, hpow2]; ring
  · simp [rmtBetaKernel, ht]

private lemma integrableOn_rmtBetaKernel_mul_rpow (a b : ℝ) (n₂ : ℕ) {s : ℝ}
    (hs : -a - b < s) :
    IntegrableOn (fun t : ℝ ↦ rmtBetaKernel a b n₂ t * t ^ (s - 1)) (Ioi 0) := by
  have hm : (0 : ℝ) < (max n₂ 1 : ℕ) := by exact_mod_cast (le_max_right n₂ 1)
  have hint : IntegrableOn
      (fun t : ℝ ↦ t ^ ((s + a + b) - 1) * (1 - t) ^ (((max n₂ 1 : ℕ) : ℝ) - 1)) (Ioo 0 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := s + a + b)
      (b := (max n₂ 1 : ℕ))).mpr ⟨by linarith, hm⟩
  exact (((integrable_indicator_iff measurableSet_Ioo).mpr hint).integrableOn).congr_fun
    (fun t ht ↦ (rmtBetaKernel_mul_rpow_eqOn a b n₂ s ht).symm) measurableSet_Ioi

private lemma ascPochhammer_eval_prod_range (r : ℝ) (m : ℕ) :
    (ascPochhammer ℝ m).eval r = ∏ j ∈ range m, (r + (j : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma realMellin_rmtBetaKernel (a b : ℝ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂) {s : ℝ}
    (hs : -a - b < s) :
    realMellin (rmtBetaKernel a b n₂) s =
      ((n₂ - 1)! : ℝ) / (ascPochhammer ℝ n₂).eval (s + a + b) := by
  have hsab : 0 < s + a + b := by linarith
  have hn₂r : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast hn₂
  have hmax : max n₂ 1 = n₂ := max_eq_left hn₂
  rw [realMellin_def,
    setIntegral_congr_fun measurableSet_Ioi (rmtBetaKernel_mul_rpow_eqOn a b n₂ s),
    hmax, setIntegral_indicator measurableSet_Ioo,
    show Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 from inter_eq_right.mpr Ioo_subset_Ioi_self,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hsab hn₂r,
    ProbabilityTheory.beta_eq_betaIntegralReal _ _ hsab hn₂r,
    show ((n₂ : ℝ) : ℂ) = ((n₂ - 1 : ℕ) : ℂ) + 1 by
      have : n₂ - 1 + 1 = n₂ := Nat.sub_add_cancel hn₂
      exact_mod_cast this.symm,
    Complex.betaIntegral_eval_nat_add_one_right (by simpa using hsab) (n₂ - 1),
    Nat.sub_add_cancel hn₂,
    show (((n₂ - 1)! : ℂ) / ∏ j ∈ range n₂, (((s + a + b : ℝ) : ℂ) + (j : ℂ))) =
        ((((n₂ - 1)! : ℝ) / ∏ j ∈ range n₂, ((s + a + b) + (j : ℝ)) : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.ofReal_re, ascPochhammer_eval_prod_range]

/-- Integrability of `x ↦ rmtWeight a b n₂ k x * x ^ (s - 1)` on `(0, ∞)` whenever
`-a - k < s` and `-a - b < s`. -/
theorem integrableOn_rmtWeight_mul_rpow (a b : ℝ) (n₂ k : ℕ) {s : ℝ}
    (hsk : -a - (k : ℝ) < s) (hsb : -a - b < s) :
    IntegrableOn (fun x : ℝ ↦ rmtWeight a b n₂ k x * x ^ (s - 1)) (Ioi 0) := by
  let f : ℝ → ℝ := rmtGammaKernel a k
  let g : ℝ → ℝ := rmtBetaKernel a b n₂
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
    (hmc (integrableOn_rmtGammaKernel_mul_rpow a k hsk))
    (hmc (integrableOn_rmtBetaKernel_mul_rpow a b n₂ hsb))
  have hpt : ∀ x : ℝ,
      MeasureTheory.mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ)) x =
        (rmtWeight a b n₂ k x : ℂ) := fun x ↦ by
    rw [MeasureTheory.mellinMulConv_eq_integral, rmtWeight_eq_mellinConv,
      show (fun t : ℝ ↦ t⁻¹ • ((f (x / t) : ℂ) * (g t : ℂ))) =
        fun t : ℝ ↦ ((t⁻¹ * (f (x / t) * g t) : ℝ) : ℂ) by
          funext t; simp only [f, g, Complex.real_smul, Complex.ofReal_mul]]
    exact integral_ofReal
  have h1 : IntegrableOn
      (fun x : ℝ ↦ ((rmtWeight a b n₂ k x * x ^ (s - 1) : ℝ) : ℂ)) (Ioi 0) :=
    IntegrableOn.congr_fun hconv.1 (fun x (hx : 0 < x) ↦ by
      rw [hpt x, smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul, mul_comm]) measurableSet_Ioi
  exact IntegrableOn.congr_fun (Complex.reCLM.integrable_comp h1) (fun _ _ ↦ by simp)
    measurableSet_Ioi

/-- Repaired exponential-integral binomial expansion of `rmtWeight`: for `1 ≤ n₂` and `0 < x`,
$$w_k(x) = x^{a+k} \sum_{j=0}^{n_2 - 1} (-1)^j \binom{n_2 - 1}{j} E_{b + j + 1 - k}(x).$$ -/
theorem rmtWeight_eq_sum_expIntegral (a b : ℝ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (k : ℕ) {x : ℝ}
    (hx : 0 < x) :
    rmtWeight a b n₂ k x = x ^ (a + (k : ℝ)) * ∑ j ∈ Finset.range n₂,
      (-1 : ℝ) ^ j * ((n₂ - 1).choose j : ℝ) *
        expIntegral (b + (j : ℝ) + 1 - (k : ℝ)) x := by
  rw [rmtWeight_eq_integral_Ioi_one a b n₂ k hx]
  congr 1
  have hint : ∀ j ∈ Finset.range n₂, IntegrableOn
      (fun u : ℝ ↦ ((-1 : ℝ) ^ j * ((n₂ - 1).choose j : ℝ)) *
        (Real.exp (-(x * u)) / u ^ (b + (j : ℝ) + 1 - (k : ℝ)))) (Ioi 1) := fun j _ ↦
    IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_Ioi_one
      (-(b + (j : ℝ) + 1 - (k : ℝ))) hx).const_mul
      ((-1 : ℝ) ^ j * ((n₂ - 1).choose j : ℝ)))
      (fun u (hu : 1 < u) ↦ by
        rw [Real.rpow_neg (zero_lt_one.trans hu).le, div_eq_mul_inv, mul_comm (Real.exp _)])
      measurableSet_Ioi
  have hpt : EqOn
      (fun u : ℝ ↦ (1 - u⁻¹) ^ (n₂ - 1) * u ^ ((k : ℝ) - b - 1) * Real.exp (-(x * u)))
      (fun u : ℝ ↦ ∑ j ∈ Finset.range n₂,
        ((-1 : ℝ) ^ j * ((n₂ - 1).choose j : ℝ)) *
          (Real.exp (-(x * u)) / u ^ (b + (j : ℝ) + 1 - (k : ℝ)))) (Ioi 1) := by
    intro u (hu : 1 < u)
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hbin : (1 - u⁻¹) ^ (n₂ - 1) =
        ∑ j ∈ Finset.range n₂, (-1 : ℝ) ^ j * ((n₂ - 1).choose j : ℝ) * u ^ (-(j : ℝ)) := by
      rw [show (1 - u⁻¹ : ℝ) = -u⁻¹ + 1 by ring, add_pow, Nat.sub_add_cancel hn₂]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, neg_pow, inv_pow, ← Real.rpow_natCast u j, ← Real.rpow_neg hu0.le]
      ring
    dsimp only
    rw [hbin, sum_mul, sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiv : u ^ (-(j : ℝ)) * u ^ ((k : ℝ) - b - 1) =
        (u ^ (b + (j : ℝ) + 1 - (k : ℝ)))⁻¹ := by
      rw [← Real.rpow_add hu0, ← Real.rpow_neg hu0.le]
      congr 1; ring
    rw [div_eq_mul_inv, ← hdiv]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, expIntegral_def]

/-- Counterexample refuting the literal formula in line 779 of `MOP_ExpInt_Rev.tex` under all
standing assumptions (`0 ≤ a`, `0 ≤ b`, `1 ≤ n₂`, `k < n₁ + n₂`, `0 < x`): at
`a = 0, b = 1, n₁ = 1, n₂ = 1, k = 1, x = 1`, the literal RHS vanishes while `rmtWeight 0 1 1 1 1`
equals `expIntegral 1 1 > 0`. -/
theorem rmtWeight_literal_counterexample :
    ∃ a b x : ℝ, ∃ n₁ n₂ k : ℕ,
      0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ n₂ ∧ k < n₁ + n₂ ∧ 0 < x ∧
      rmtWeight a b n₂ k x ≠
        x ^ (a + (k : ℝ)) * ∑ j ∈ Finset.range n₂,
          (-1 : ℝ) ^ j * (((n₂ - 1).choose k : ℕ) : ℝ) *
            expIntegral (b + (j : ℝ) - (k : ℝ)) x := by
  refine ⟨0, 1, 1, 1, 1, 1, le_rfl, zero_le_one, le_rfl, by decide, zero_lt_one, ?_⟩
  rw [rmtWeight_eq_sum_expIntegral 0 1 le_rfl 1 zero_lt_one]
  simp only [Nat.sub_self, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_self,
    Nat.cast_one, mul_one, Nat.cast_zero, add_zero, one_mul, Real.one_rpow,
    Nat.choose_zero_succ, Nat.cast_zero, zero_mul]
  rw [show (1 : ℝ) + 1 - 1 = 1 by norm_num]
  exact (expIntegral_pos 1 zero_lt_one).ne'

/-- Real Mellin transform of `rmtWeight a b n₂ k`: for `1 ≤ n₂` and `max (-a - k) (-a - b) < s`,
$$\int_0^\infty w_k(x) x^{s-1} \, dx = (n_2 - 1)! \frac{\Gamma(s + a + k)}{(s + a + b)_{n_2}}.$$ -/
theorem realMellin_rmtWeight (a b : ℝ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (k : ℕ) {s : ℝ}
    (hs : max (-a - (k : ℝ)) (-a - b) < s) :
    realMellin (rmtWeight a b n₂ k) s =
      ((n₂ - 1)! : ℝ) * Real.Gamma (s + a + (k : ℝ)) /
        (ascPochhammer ℝ n₂).eval (s + a + b) := by
  have hsk : -a - (k : ℝ) < s := (le_max_left _ _).trans_lt hs
  have hsb : -a - b < s := (le_max_right _ _).trans_lt hs
  rw [realMellin_congr_Ioi (fun x _ ↦ rmtWeight_eq_mellinConv a b n₂ k x),
    realMellin_mellinMulConv (integrableOn_rmtGammaKernel_mul_rpow a k hsk)
      (integrableOn_rmtBetaKernel_mul_rpow a b n₂ hsb),
    realMellin_rmtGammaKernel a k hsk, realMellin_rmtBetaKernel a b hn₂ hsb]
  ring

end RMTWeight

end Papers.arxiv_2211_04858

end
