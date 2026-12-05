module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chouaib Bencheikh Lehocine, Erik G. Ström,
   Fredrik Brännström, "Antenna Combiner for Periodic Broadcast V2V Communication Under Relaxed
   Worst-Case Propagation", arXiv:2208.00851 (v1), https://arxiv.org/abs/2208.00851. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00851.PhaseSets

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Monotone.Basic

/-!
# Unified Affine Trigonometric Sum and Loss Analysis (Appendix B)

This module formalizes Appendix B (`appendix:main`) of Lehocine–Ström–Brännström
(`arXiv:2208.00851v1`) under standard Lean axioms. For $K > 1$, $T > 0$, and positive affine
weights $b + a k T > 0$ ($0 \le k \le K - 1$), we study
$$J(x, y) = \sum_{k=0}^{K-1} (b + a k T)\cos(y - 2 x k), \qquad
  L(x) = -\inf_{y \in [0, 2\pi)} \frac{J(x, y)}{c_1 K},$$
where $c_1 = b + a T (K - 1)/2$ and $c_2 = a T / 2$, proving all five claims of Appendix B used
for both `lemma:loss` (channel phase shift $\Omega$) and `lemma:PL` (pathloss).

## Main declarations

* `Papers.arxiv_2208_00851.affineCrossTerm`, `Papers.arxiv_2208_00851.affineMeanWeight`,
  `Papers.arxiv_2208_00851.affineSlopeHalf`, `Papers.arxiv_2208_00851.affineLoss`
* `Papers.arxiv_2208_00851.affineWeights_pos_iff`
* `Papers.arxiv_2208_00851.sum_exp_neg_two_mul_I`,
  `Papers.arxiv_2208_00851.sum_k_mul_exp_neg_two_mul_I`
* `Papers.arxiv_2208_00851.affineLoss_eq_one_of_mem_badPhaseSet`,
  `Papers.arxiv_2208_00851.affineLoss_eq_sqrt_of_not_mem_badPhaseSet`
* `Papers.arxiv_2208_00851.affineLoss_periodic_pi`,
  `Papers.arxiv_2208_00851.affineLoss_sym_pi_div_two`
* `Papers.arxiv_2208_00851.affineLoss_pos_of_ne_zero`,
  `Papers.arxiv_2208_00851.affineLoss_le_one`
* `Papers.arxiv_2208_00851.affineLoss_eq_of_mem_optimalPhaseSet`
* `Papers.arxiv_2208_00851.affineRatioFun_zero`,
  `Papers.arxiv_2208_00851.tendsto_affineRatioFun_neg_inv`,
  `Papers.arxiv_2208_00851.tendsto_affineRatioFun_atTop`,
  `Papers.arxiv_2208_00851.affineLoss_bounds_of_not_mem_badPhaseSet`,
  `Papers.arxiv_2208_00851.affineLoss_eq_lower_bound_of_slope_zero`

## Source correspondence

* `eq:appen:J`, `eq:appen:L`: `affineCrossTerm`, `affineLoss`, `affineMeanWeight`,
  `affineSlopeHalf`
* `eq:appen:J:series`, `eq:appen:J:cases`: `sum_exp_neg_two_mul_I`, `sum_k_mul_exp_neg_two_mul_I`,
  `affineCrossTerm_eq_of_mem_badPhaseSet`, `affineCrossTerm_eq_of_not_mem_badPhaseSet`
* `eq:appen:L:cases` (Claim 1): `affineLoss_eq_one_of_mem_badPhaseSet`,
  `affineLoss_eq_sqrt_of_not_mem_badPhaseSet`
* Claim 2: `affineLoss_periodic_pi`, `affineLoss_sym_pi_div_two`
* `eq:appen:claim:3` (Claim 3): `affineLoss_nonneg`, `affineLoss_pos_of_ne_zero`,
  `affineLoss_le_one`, `affineLoss_eq_zero_iff_of_slope_zero`
* Claim 4: `affineLoss_eq_of_mem_optimalPhaseSet`
* `eq:c2c1`, `eq:appen:L:Bounds` (Claim 5): `affineRatioFun_zero`,
  `tendsto_affineRatioFun_neg_inv`, `tendsto_affineRatioFun_atTop`,
  `hasDerivAt_affineRatioFun`, `affineRatioFun_antitoneOn`, `affineRatioFun_monotoneOn`,
  `affineLoss_bounds_of_not_mem_badPhaseSet`, `affineLoss_eq_lower_bound_of_slope_zero`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_00851

open Real Complex Finset Set

section Definitions

/-- Unified affine trigonometric sum $J(x, y) = \sum_{k=0}^{K-1} (b + a k T) \cos(y - 2 x k)$
(`eq:appen:J`). -/
noncomputable def affineCrossTerm (K : ℕ) (T b a x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, (b + a * (k : ℝ) * T) * Real.cos (y - 2 * x * (k : ℝ))

lemma affineCrossTerm_def (K : ℕ) (T b a x y : ℝ) :
    affineCrossTerm K T b a x y =
      ∑ k ∈ Finset.range K, (b + a * (k : ℝ) * T) * Real.cos (y - 2 * x * (k : ℝ)) := rfl

/-- Mean affine coefficient $c_1 = b + a T (K - 1) / 2$. -/
noncomputable def affineMeanWeight (K : ℕ) (T b a : ℝ) : ℝ :=
  b + a * T * ((K : ℝ) - 1) / 2

lemma affineMeanWeight_def (K : ℕ) (T b a : ℝ) :
    affineMeanWeight K T b a = b + a * T * ((K : ℝ) - 1) / 2 := rfl

/-- Half-step affine slope coefficient $c_2 = a T / 2$. -/
noncomputable def affineSlopeHalf (T a : ℝ) : ℝ := a * T / 2

lemma affineSlopeHalf_def (T a : ℝ) : affineSlopeHalf T a = a * T / 2 := rfl

/-- Unified normalized loss function
$L(x) = -\inf_{y \in [0, 2\pi)} \frac{J(x, y)}{c_1 K}$ (`eq:appen:L`). -/
noncomputable def affineLoss (K : ℕ) (T b a x : ℝ) : ℝ :=
  -sInf ((fun y ↦ affineCrossTerm K T b a x y / (affineMeanWeight K T b a * (K : ℝ))) ''
    Set.Ico 0 (2 * π))

lemma affineLoss_def (K : ℕ) (T b a x : ℝ) :
    affineLoss K T b a x =
      -sInf ((fun y ↦ affineCrossTerm K T b a x y / (affineMeanWeight K T b a * (K : ℝ))) ''
        Set.Ico 0 (2 * π)) := rfl

/-- Rational auxiliary function $g(w) = \left(\frac{w}{w + 2A}\right)^2$ with
$A = \frac{1}{(K - 1) T}$ used in the upper/lower loss-function bounds. -/
noncomputable def affineRatioFun (K : ℕ) (T w : ℝ) : ℝ :=
  (w / (w + 2 / (((K : ℝ) - 1) * T))) ^ 2

lemma affineRatioFun_def (K : ℕ) (T w : ℝ) :
    affineRatioFun K T w = (w / (w + 2 / (((K : ℝ) - 1) * T))) ^ 2 := rfl

end Definitions

section WeightLemmas

/-- Positivity of every affine weight $b + a k T > 0$ ($0 \le k < K$) is equivalent to
$b > 0$ and $a > -b / ((K - 1) T)$ when $K > 1$ and $T > 0$. -/
theorem affineWeights_pos_iff {K : ℕ} (hK : 1 < K) {T : ℝ} (hT : 0 < T) (b a : ℝ) :
    (∀ k < K, 0 < b + a * (k : ℝ) * T) ↔ 0 < b ∧ -b / (((K : ℝ) - 1) * T) < a := by
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hden : 0 < ((K : ℝ) - 1) * T := mul_pos hKm1 hT
  constructor
  · intro hpos
    have hb : 0 < b := by simpa using hpos 0 (lt_trans Nat.zero_lt_one hK)
    have hlast : 0 < b + a * ((K - 1 : ℕ) : ℝ) * T := hpos (K - 1) (Nat.sub_lt (by omega) one_pos)
    have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (le_of_lt hK), Nat.cast_one]
    rw [hcast] at hlast
    refine ⟨hb, ?_⟩
    rw [div_lt_iff₀ hden]
    nlinarith
  · rintro ⟨hb, ha⟩ k hk
    have hk_le : (k : ℝ) ≤ (K : ℝ) - 1 := by
      have : k ≤ K - 1 := Nat.le_pred_of_lt hk
      have h1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub (le_of_lt hK), Nat.cast_one]
      rw [← h1]
      exact_mod_cast this
    have hlast : 0 < b + a * ((K : ℝ) - 1) * T := by
      rw [div_lt_iff₀ hden] at ha
      nlinarith
    rcases le_or_gt 0 a with ha_nn | ha_neg
    · have : 0 ≤ a * (k : ℝ) * T := by positivity
      linarith
    · have hk_mul : a * ((K : ℝ) - 1) * T ≤ a * (k : ℝ) * T := by
        have h1 : a * T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha_neg.le hT.le
        have h2 : a * T * ((K : ℝ) - 1) ≤ a * T * (k : ℝ) :=
          mul_le_mul_of_nonpos_left hk_le h1
        linarith
      linarith

/-- Sum of affine weights $\sum_{k=0}^{K-1} (b + a k T) = c_1 K$. -/
theorem sum_affineWeights_eq {K : ℕ} (hK : 0 < K) (T b a : ℝ) :
    ∑ k ∈ Finset.range K, (b + a * (k : ℝ) * T) = affineMeanWeight K T b a * (K : ℝ) := by
  have hid : (∑ k ∈ Finset.range K, (k : ℝ)) = ((K : ℝ) - 1) * (K : ℝ) / 2 := by
    have hnat : ∑ k ∈ Finset.range K, k = K * (K - 1) / 2 := Finset.sum_range_id K
    have hdiv : 2 ∣ K * (K - 1) := by
      rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · refine ⟨(2 * m + 1) * m, ?_⟩
        have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        rw [hsub]
        ring
    have hmul : 2 * ∑ k ∈ Finset.range K, k = K * (K - 1) := by
      rw [hnat]
      exact Nat.mul_div_cancel' hdiv
    have hreal2 : ((2 * ∑ k ∈ Finset.range K, k : ℕ) : ℝ) = ((K * (K - 1) : ℕ) : ℝ) := by
      exact_mod_cast hmul
    push_cast [Nat.cast_sub hK] at hreal2
    linarith
  calc ∑ k ∈ Finset.range K, (b + a * (k : ℝ) * T)
      = ∑ _ ∈ Finset.range K, b + ∑ k ∈ Finset.range K, (a * T) * (k : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (K : ℝ) * b + (a * T) * ∑ k ∈ Finset.range K, (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    _ = (K : ℝ) * b + (a * T) * (((K : ℝ) - 1) * (K : ℝ) / 2) := by rw [hid]
    _ = (b + a * T * ((K : ℝ) - 1) / 2) * (K : ℝ) := by ring
    _ = affineMeanWeight K T b a * (K : ℝ) := rfl

/-- Under positive affine weights, $c_1 > 0$. -/
theorem affineMeanWeight_pos {K : ℕ} (hK : 0 < K) {T b a : ℝ}
    (hpos : ∀ k < K, 0 < b + a * (k : ℝ) * T) : 0 < affineMeanWeight K T b a := by
  have hsum : 0 < ∑ k ∈ Finset.range K, (b + a * (k : ℝ) * T) :=
    Finset.sum_pos (fun k hk ↦ hpos k (Finset.mem_range.mp hk)) ⟨0, Finset.mem_range.mpr hK⟩
  rw [sum_affineWeights_eq hK] at hsum
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  exact (mul_pos_iff_of_pos_right hKpos).mp hsum

end WeightLemmas

section TrigonometricSeries

private lemma exp_neg_two_mul_I_ne_one {x : ℝ} (hx : x ∉ badPhaseSet) :
    Complex.exp (-2 * Complex.I * (x : ℂ)) ≠ 1 := by
  have hsin1 : Real.sin x ≠ 0 := by simpa using hx
  intro h1
  have hexp : -2 * Complex.I * (x : ℂ) = (((-(2 * x) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp] at h1
  have him : Real.sin (-(2 * x)) = 0 := by
    have h := congrArg Complex.im h1
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at h
    exact h
  have hre : Real.cos (-(2 * x)) = 1 := by
    have h := congrArg Complex.re h1
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at h
    exact h
  rw [Real.cos_neg, Real.cos_two_mul'] at hre
  have hsin_sq : Real.sin x ^ 2 = 0 := by linarith [Real.sin_sq_add_cos_sq x]
  exact hsin1 (sq_eq_zero_iff.mp hsin_sq)

private lemma two_I_mul_ofReal_sin (r : ℝ) :
    2 * Complex.I * (Real.sin r : ℂ) =
      Complex.exp ((r : ℂ) * Complex.I) - Complex.exp (-(r : ℂ) * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin]
  calc 2 * Complex.I * ((Complex.exp (-(r : ℂ) * Complex.I) -
          Complex.exp ((r : ℂ) * Complex.I)) * Complex.I / 2)
      = (Complex.exp (-(r : ℂ) * Complex.I) -
          Complex.exp ((r : ℂ) * Complex.I)) * (Complex.I ^ 2) := by ring
    _ = Complex.exp ((r : ℂ) * Complex.I) - Complex.exp (-(r : ℂ) * Complex.I) := by
          rw [Complex.I_sq]; ring

/-- Complex geometric sum identity $\sum_{k=0}^{K-1} e^{-2 i x k} = e^{-i (K - 1) x} f_1(x)$
for $x \notin \mathcal{X}$ (`eq:appen:J:series`). -/
theorem sum_exp_neg_two_mul_I (K : ℕ) {x : ℝ} (hx : x ∉ badPhaseSet) :
    ∑ k ∈ Finset.range K, Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ)) =
      Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ))) * (dirichletQuotient K x : ℂ) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [dirichletQuotient]
  have hsin : Real.sin x ≠ 0 := by simpa using hx
  let z : ℂ := Complex.exp (-2 * Complex.I * (x : ℂ))
  have hz_ne : z ≠ 1 := exp_neg_two_mul_I_ne_one hx
  have hsub_ne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
  have hsum : (∑ k ∈ Finset.range K, Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))) =
      ∑ k ∈ Finset.range K, z ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum, geom_sum_eq hz_ne]
  have hgeom' : (z ^ K - 1) / (z - 1) = (1 - z ^ K) / (1 - z) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hgeom', div_eq_iff hsub_ne]
  have h1mz : 1 - z = Complex.exp (-Complex.I * (x : ℂ)) * (2 * Complex.I * (Real.sin x : ℂ)) := by
    rw [two_I_mul_ofReal_sin x, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have e1 : -Complex.I * (x : ℂ) + (x : ℂ) * Complex.I = 0 := by ring
    have e2 : -Complex.I * (x : ℂ) + -(x : ℂ) * Complex.I = -2 * Complex.I * (x : ℂ) := by ring
    rw [e1, e2, Complex.exp_zero]
  have h1mzK : 1 - z ^ K =
      Complex.exp (-((K : ℂ) * Complex.I * (x : ℂ))) *
        (2 * Complex.I * (Real.sin ((K : ℝ) * x) : ℂ)) := by
    rw [← Complex.exp_nat_mul, two_I_mul_ofReal_sin ((K : ℝ) * x), mul_sub,
      ← Complex.exp_add, ← Complex.exp_add]
    have e1 : -((K : ℂ) * Complex.I * (x : ℂ)) + (((K : ℝ) * x : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    have e2 : -((K : ℂ) * Complex.I * (x : ℂ)) + -(((K : ℝ) * x : ℝ) : ℂ) * Complex.I =
        (K : ℂ) * (-2 * Complex.I * (x : ℂ)) := by
      push_cast; ring
    rw [e1, e2, Complex.exp_zero]
  rw [h1mzK, h1mz, dirichletQuotient_def, Complex.ofReal_div]
  have hsin_c : (Real.sin x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hexp_prod : Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ))) *
      Complex.exp (-Complex.I * (x : ℂ)) =
      Complex.exp (-((K : ℂ) * Complex.I * (x : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  refine Eq.symm (calc Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ))) *
        ((Real.sin ((K : ℝ) * x) : ℂ) / (Real.sin x : ℂ)) *
        (Complex.exp (-Complex.I * (x : ℂ)) * (2 * Complex.I * (Real.sin x : ℂ)))
      = (Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ))) *
          Complex.exp (-Complex.I * (x : ℂ))) *
          (2 * Complex.I * (Real.sin ((K : ℝ) * x) : ℂ)) *
          ((Real.sin x : ℂ) / (Real.sin x : ℂ)) := by ring
    _ = Complex.exp (-((K : ℂ) * Complex.I * (x : ℂ))) *
          (2 * Complex.I * (Real.sin ((K : ℝ) * x) : ℂ)) := by
        rw [hexp_prod, div_self hsin_c, mul_one])

private lemma hasDerivAt_exp_const_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun w : ℂ ↦ c * w) c (x : ℂ) := by
    have h := (hasDerivAt_id (x : ℂ)).const_mul c
    simpa [mul_one] using h
  have hc := ((Complex.hasDerivAt_exp (c * (x : ℂ))).comp (x : ℂ) hlin).comp_ofReal
  simpa [Function.comp_def, mul_comm] using hc

/-- Derivative of the complex geometric sum (`eq:appen:J:series`):
$\sum_{k=0}^{K-1} k e^{-2 i x k} =
  e^{-i(K-1)x} \left(\frac{K-1}{2} f_1(x) + \frac{i}{2} f_2(x)\right)$
for $x \notin \mathcal{X}$. -/
theorem sum_k_mul_exp_neg_two_mul_I (K : ℕ) {x : ℝ} (hx : x ∉ badPhaseSet) :
    ∑ k ∈ Finset.range K, (k : ℂ) * Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ)) =
      Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ))) *
        ((((K : ℂ) - 1) / 2) * (dirichletQuotient K x : ℂ) +
          (Complex.I / 2) * (dirichletQuotientDeriv K x : ℂ)) := by
  have hsin : Real.sin x ≠ 0 := by simpa using hx
  let lhs : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.range K, Complex.exp (-2 * Complex.I * (t : ℂ) * (k : ℂ))
  let rhs : ℝ → ℂ := fun t ↦
    Complex.exp (-(((K : ℂ) - 1) * Complex.I * (t : ℂ))) * (dirichletQuotient K t : ℂ)
  have hev : lhs =ᶠ[nhds x] rhs := by
    have hne : ∀ᶠ t in nhds x, Real.sin t ≠ 0 := Real.continuous_sin.continuousAt.eventually_ne hsin
    filter_upwards [hne] with t ht
    have htn : t ∉ badPhaseSet := by simpa using ht
    exact sum_exp_neg_two_mul_I K htn
  have hlhs_deriv : HasDerivAt lhs
      (∑ k ∈ Finset.range K, (-2 * Complex.I * (k : ℂ)) *
        Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))) x := by
    have hterm : ∀ k ∈ Finset.range K,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (-2 * Complex.I * (t : ℂ) * (k : ℂ)))
          ((-2 * Complex.I * (k : ℂ)) * Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))) x := by
      intro k _
      have hfn : (fun t : ℝ ↦ Complex.exp (-2 * Complex.I * (t : ℂ) * (k : ℂ))) =
          fun t : ℝ ↦ Complex.exp ((-2 * Complex.I * (k : ℂ)) * (t : ℂ)) := by
        ext t; congr 1; ring
      have hderiv : (-2 * Complex.I * (k : ℂ)) *
          Complex.exp ((-2 * Complex.I * (k : ℂ)) * (x : ℂ)) =
          (-2 * Complex.I * (k : ℂ)) *
            Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ)) := by
        congr 2; ring
      rw [hfn, ← hderiv]
      exact hasDerivAt_exp_const_mul_ofReal (-2 * Complex.I * (k : ℂ)) x
    simpa [lhs] using HasDerivAt.fun_sum hterm
  have hrhs_deriv : HasDerivAt rhs
      ((-(((K : ℂ) - 1) * Complex.I) * Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ)))) *
          (dirichletQuotient K x : ℂ) +
        Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ))) *
          (dirichletQuotientDeriv K x : ℂ)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(((K : ℂ) - 1) * Complex.I * (t : ℂ))))
        (-(((K : ℂ) - 1) * Complex.I) *
          Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ)))) x := by
      have hfn : (fun t : ℝ ↦ Complex.exp (-(((K : ℂ) - 1) * Complex.I * (t : ℂ)))) =
          fun t : ℝ ↦ Complex.exp ((-(((K : ℂ) - 1) * Complex.I)) * (t : ℂ)) := by
        ext t; congr 1; ring
      have hderiv : (-(((K : ℂ) - 1) * Complex.I)) *
          Complex.exp ((-(((K : ℂ) - 1) * Complex.I)) * (x : ℂ)) =
          -(((K : ℂ) - 1) * Complex.I) *
            Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ))) := by
        congr 2; ring
      rw [hfn, ← hderiv]
      exact hasDerivAt_exp_const_mul_ofReal (-(((K : ℂ) - 1) * Complex.I)) x
    have h2 : HasDerivAt (fun t : ℝ ↦ (dirichletQuotient K t : ℂ))
        (dirichletQuotientDeriv K x : ℂ) x := (hasDerivAt_dirichletQuotient hx).ofReal_comp
    exact h1.mul h2
  have heq : ∑ k ∈ Finset.range K, (-2 * Complex.I * (k : ℂ)) *
        Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ)) =
      (-(((K : ℂ) - 1) * Complex.I) * Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ)))) *
          (dirichletQuotient K x : ℂ) +
        Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ))) *
          (dirichletQuotientDeriv K x : ℂ) :=
    (hlhs_deriv.congr_of_eventuallyEq hev.symm).unique hrhs_deriv
  have hmul := congrArg (fun w : ℂ ↦ (Complex.I / 2) * w) heq
  have hi2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  have hL : (Complex.I / 2) * ∑ k ∈ Finset.range K, (-2 * Complex.I * (k : ℂ)) *
        Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ)) =
      ∑ k ∈ Finset.range K, (k : ℂ) * Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc (Complex.I / 2) *
          ((-2 * Complex.I * (k : ℂ)) * Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ)))
        = -(Complex.I * Complex.I) *
            ((k : ℂ) * Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))) := by ring
      _ = (k : ℂ) * Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ)) := by rw [hi2]; ring
  have hR : (Complex.I / 2) *
      ((-(((K : ℂ) - 1) * Complex.I) * Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ)))) *
          (dirichletQuotient K x : ℂ) +
        Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ))) *
          (dirichletQuotientDeriv K x : ℂ)) =
      Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ))) *
        ((((K : ℂ) - 1) / 2) * (dirichletQuotient K x : ℂ) +
          (Complex.I / 2) * (dirichletQuotientDeriv K x : ℂ)) := by
    calc (Complex.I / 2) *
          ((-(((K : ℂ) - 1) * Complex.I) * Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ)))) *
              (dirichletQuotient K x : ℂ) +
            Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ))) *
              (dirichletQuotientDeriv K x : ℂ))
        = Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ))) *
            ((-(Complex.I * Complex.I)) * (((K : ℂ) - 1) / 2) * (dirichletQuotient K x : ℂ) +
              (Complex.I / 2) * (dirichletQuotientDeriv K x : ℂ)) := by ring
      _ = Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ))) *
            ((((K : ℂ) - 1) / 2) * (dirichletQuotient K x : ℂ) +
              (Complex.I / 2) * (dirichletQuotientDeriv K x : ℂ)) := by
          rw [hi2]; ring
  rw [hL, hR] at hmul
  exact hmul

end TrigonometricSeries

section ExactLossFormula

/-- Closed form of $J(x, y)$ when $x \in \mathcal{X}$ (`eq:appen:J:cases`). -/
theorem affineCrossTerm_eq_of_mem_badPhaseSet {K : ℕ} (hK : 0 < K) (T b a : ℝ)
    {x : ℝ} (hx : x ∈ badPhaseSet) (y : ℝ) :
    affineCrossTerm K T b a x y = affineMeanWeight K T b a * (K : ℝ) * Real.cos y := by
  rcases mem_badPhaseSet_iff.mp hx with ⟨q, rfl⟩
  rw [affineCrossTerm]
  have hcos : ∀ k ∈ Finset.range K, Real.cos (y - 2 * ((q : ℝ) * π) * (k : ℝ)) = Real.cos y := by
    intro k _
    have h2 : y - 2 * ((q : ℝ) * π) * (k : ℝ) = y - (((q * (k : ℤ)) : ℤ) : ℝ) * (2 * π) := by
      push_cast; ring
    rw [h2, Real.cos_sub_int_mul_two_pi]
  calc ∑ k ∈ Finset.range K, (b + a * (k : ℝ) * T) * Real.cos (y - 2 * ((q : ℝ) * π) * (k : ℝ))
      = ∑ k ∈ Finset.range K, (b + a * (k : ℝ) * T) * Real.cos y :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hcos k hk]
    _ = (∑ k ∈ Finset.range K, (b + a * (k : ℝ) * T)) * Real.cos y := by rw [Finset.sum_mul]
    _ = affineMeanWeight K T b a * (K : ℝ) * Real.cos y := by rw [sum_affineWeights_eq hK]

/-- Closed form of $J(x, y)$ when $x \notin \mathcal{X}$ (`eq:appen:J:cases`). -/
theorem affineCrossTerm_eq_of_not_mem_badPhaseSet {K : ℕ} (T b a : ℝ)
    {x : ℝ} (hx : x ∉ badPhaseSet) (y : ℝ) :
    affineCrossTerm K T b a x y =
      affineMeanWeight K T b a * dirichletQuotient K x * Real.cos (y - ((K : ℝ) - 1) * x) -
        affineSlopeHalf T a * dirichletQuotientDeriv K x * Real.sin (y - ((K : ℝ) - 1) * x) := by
  let θ : ℝ := y - ((K : ℝ) - 1) * x
  have h1 := sum_exp_neg_two_mul_I K hx
  have h2 := sum_k_mul_exp_neg_two_mul_I K hx
  have hre_sum : affineCrossTerm K T b a x y =
      b * (Complex.exp (Complex.I * (y : ℂ)) *
          ∑ k ∈ Finset.range K, Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))).re +
        (a * T) * (Complex.exp (Complex.I * (y : ℂ)) *
          ∑ k ∈ Finset.range K, (k : ℂ) * Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))).re := by
    have hr1 : (Complex.exp (Complex.I * (y : ℂ)) *
        ∑ k ∈ Finset.range K, Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))).re =
        ∑ k ∈ Finset.range K, Real.cos (y - 2 * x * (k : ℝ)) := by
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_add]
      have hexp : Complex.I * (y : ℂ) + -2 * Complex.I * (x : ℂ) * (k : ℂ) =
          (((y - 2 * x * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hexp, Complex.exp_ofReal_mul_I_re]
    have hr2 : (Complex.exp (Complex.I * (y : ℂ)) *
        ∑ k ∈ Finset.range K, (k : ℂ) * Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))).re =
        ∑ k ∈ Finset.range K, (k : ℝ) * Real.cos (y - 2 * x * (k : ℝ)) := by
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hswap : Complex.exp (Complex.I * (y : ℂ)) *
          ((k : ℂ) * Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))) =
          ((k : ℝ) : ℂ) * (Complex.exp (Complex.I * (y : ℂ)) *
            Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))) := by
        push_cast; ring
      rw [hswap, Complex.re_ofReal_mul, ← Complex.exp_add]
      have hexp : Complex.I * (y : ℂ) + -2 * Complex.I * (x : ℂ) * (k : ℂ) =
          (((y - 2 * x * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hexp, Complex.exp_ofReal_mul_I_re]
    rw [hr1, hr2, affineCrossTerm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hexp_θ : Complex.exp (Complex.I * (y : ℂ)) *
      Complex.exp (-(((K : ℂ) - 1) * Complex.I * (x : ℂ))) =
      Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [θ]
    push_cast
    ring
  have hpart1 : (Complex.exp (Complex.I * (y : ℂ)) *
      ∑ k ∈ Finset.range K, Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))).re =
      dirichletQuotient K x * Real.cos θ := by
    rw [h1, ← mul_assoc, hexp_θ, mul_comm _ (dirichletQuotient K x : ℂ), Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  have hpart2 : (Complex.exp (Complex.I * (y : ℂ)) *
      ∑ k ∈ Finset.range K, (k : ℂ) * Complex.exp (-2 * Complex.I * (x : ℂ) * (k : ℂ))).re =
      (((K : ℝ) - 1) / 2) * dirichletQuotient K x * Real.cos θ -
        (1 / 2) * dirichletQuotientDeriv K x * Real.sin θ := by
    rw [h2, ← mul_assoc, hexp_θ, mul_add, Complex.add_re]
    have ha : (Complex.exp (((θ : ℝ) : ℂ) * Complex.I) *
        ((((K : ℂ) - 1) / 2) * (dirichletQuotient K x : ℂ))).re =
        (((K : ℝ) - 1) / 2) * dirichletQuotient K x * Real.cos θ := by
      have hcast : (((((K : ℝ) - 1) / 2) * dirichletQuotient K x : ℝ) : ℂ) =
          (((K : ℂ) - 1) / 2) * (dirichletQuotient K x : ℂ) := by push_cast; ring
      rw [← hcast, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hb : (Complex.exp (((θ : ℝ) : ℂ) * Complex.I) *
        ((Complex.I / 2) * (dirichletQuotientDeriv K x : ℂ))).re =
        -((1 / 2) * dirichletQuotientDeriv K x * Real.sin θ) := by
      have hswap : Complex.exp (((θ : ℝ) : ℂ) * Complex.I) *
          ((Complex.I / 2) * (dirichletQuotientDeriv K x : ℂ)) =
          ((1 / 2 * dirichletQuotientDeriv K x : ℝ) : ℂ) *
            (Complex.exp (((θ : ℝ) : ℂ) * Complex.I) * Complex.I) := by
        push_cast; ring
      rw [hswap, Complex.re_ofReal_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.I_re, Complex.I_im]
      ring
    rw [ha, hb]
    ring
  rw [hre_sum, hpart1, hpart2, affineMeanWeight, affineSlopeHalf]
  dsimp [θ]
  ring

private lemma sInf_cos_Ico_eq_neg_one : sInf (Real.cos '' Set.Ico 0 (2 * π)) = -1 := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨-1, ?_⟩ ⟨π, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, Real.cos_pi⟩
    rintro _ ⟨y, _, rfl⟩
    exact Real.neg_one_le_cos y
  · refine le_csInf ⟨Real.cos 0, ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, rfl⟩⟩ ?_
    rintro _ ⟨y, _, rfl⟩
    exact Real.neg_one_le_cos y

/-- On the critical set $\mathcal{X}$ ($x \in \mathcal{X}$), $L(x) = 1$ (`eq:appen:L:cases`). -/
theorem affineLoss_eq_one_of_mem_badPhaseSet {K : ℕ} (hK : 0 < K) {T b a x : ℝ}
    (hpos : ∀ k < K, 0 < b + a * (k : ℝ) * T) (hx : x ∈ badPhaseSet) :
    affineLoss K T b a x = 1 := by
  have hc1 : 0 < affineMeanWeight K T b a * (K : ℝ) :=
    mul_pos (affineMeanWeight_pos hK hpos) (Nat.cast_pos.mpr hK)
  rw [affineLoss]
  have himg : ((fun y ↦ affineCrossTerm K T b a x y / (affineMeanWeight K T b a * (K : ℝ))) ''
      Set.Ico 0 (2 * π)) = Real.cos '' Set.Ico 0 (2 * π) := by
    ext z
    simp only [Set.mem_image]
    constructor <;> rintro ⟨y, hy, rfl⟩ <;> refine ⟨y, hy, ?_⟩
    · rw [affineCrossTerm_eq_of_mem_badPhaseSet hK T b a hx y, mul_div_cancel_left₀ _ hc1.ne']
    · rw [affineCrossTerm_eq_of_mem_badPhaseSet hK T b a hx y, mul_div_cancel_left₀ _ hc1.ne']
  rw [himg, sInf_cos_Ico_eq_neg_one, neg_neg]

private lemma sInf_harmonic_Ico_eq (u v shift : ℝ) :
    sInf ((fun y ↦ u * Real.cos (y - shift) + v * Real.sin (y - shift)) '' Set.Ico 0 (2 * π)) =
      -Real.sqrt (u ^ 2 + v ^ 2) := by
  let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  have hnorm : ‖z‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [z]
  have hrew : ∀ y : ℝ, u * Real.cos (y - shift) + v * Real.sin (y - shift) =
      ‖z‖ * Real.cos (y - shift - Complex.arg z) := by
    intro y
    have hre : z.re = u := by simp [z]
    have him : z.im = v := by simp [z]
    have h1 : u * Real.cos (y - shift) + v * Real.sin (y - shift) =
        (‖z‖ * Real.cos (Complex.arg z)) * Real.cos (y - shift) +
          (‖z‖ * Real.sin (Complex.arg z)) * Real.sin (y - shift) := by
      rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, hre, him]
    rw [h1, Real.cos_sub (y - shift) (Complex.arg z)]
    ring
  have hbdd : BddBelow ((fun y ↦ u * Real.cos (y - shift) + v * Real.sin (y - shift)) ''
      Set.Ico 0 (2 * π)) := by
    refine ⟨-‖z‖, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    dsimp only
    rw [hrew y]
    have hcos := Real.neg_one_le_cos (y - shift - Complex.arg z)
    nlinarith [norm_nonneg z]
  let t : ℝ := shift + Complex.arg z + π
  let n : ℤ := ⌊t / (2 * π)⌋
  let y₀ : ℝ := t - (n : ℝ) * (2 * π)
  have hy₀_mem : y₀ ∈ Set.Ico 0 (2 * π) := by
    have h2pi : 0 < 2 * π := Real.two_pi_pos
    have hfl : (n : ℝ) ≤ t / (2 * π) := Int.floor_le (t / (2 * π))
    have hlt : t / (2 * π) < (n : ℝ) + 1 := Int.lt_floor_add_one (t / (2 * π))
    rw [le_div_iff₀ h2pi] at hfl
    rw [div_lt_iff₀ h2pi] at hlt
    constructor <;> dsimp [y₀] <;> linarith
  have hy₀_val : u * Real.cos (y₀ - shift) + v * Real.sin (y₀ - shift) = -‖z‖ := by
    rw [hrew y₀]
    have harg : y₀ - shift - Complex.arg z = π - (n : ℝ) * (2 * π) := by
      dsimp [y₀, t]; ring
    rw [harg, Real.cos_sub_int_mul_two_pi, Real.cos_pi, mul_neg_one]
  rw [← hnorm]
  refine le_antisymm ?_ ?_
  · exact csInf_le hbdd ⟨y₀, hy₀_mem, hy₀_val⟩
  · refine le_csInf ⟨_, ⟨y₀, hy₀_mem, rfl⟩⟩ ?_
    rintro _ ⟨y, _, rfl⟩
    dsimp only
    rw [hrew y]
    have hcos := Real.neg_one_le_cos (y - shift - Complex.arg z)
    nlinarith [norm_nonneg z]

/-- Off the critical set $\mathcal{X}$ ($x \notin \mathcal{X}$),
$L(x) = \frac{\sqrt{c_1^2 f_1(x)^2 + c_2^2 f_2(x)^2}}{c_1 K}$ (`eq:appen:L:cases`). -/
theorem affineLoss_eq_sqrt_of_not_mem_badPhaseSet {K : ℕ} (hK : 0 < K) {T b a x : ℝ}
    (hpos : ∀ k < K, 0 < b + a * (k : ℝ) * T) (hx : x ∉ badPhaseSet) :
    affineLoss K T b a x =
      Real.sqrt (affineMeanWeight K T b a ^ 2 * dirichletQuotient K x ^ 2 +
          affineSlopeHalf T a ^ 2 * dirichletQuotientDeriv K x ^ 2) /
        (affineMeanWeight K T b a * (K : ℝ)) := by
  have hc1_pos : 0 < affineMeanWeight K T b a := affineMeanWeight_pos hK hpos
  have hcK_pos : 0 < affineMeanWeight K T b a * (K : ℝ) :=
    mul_pos hc1_pos (Nat.cast_pos.mpr hK)
  let cK : ℝ := affineMeanWeight K T b a * (K : ℝ)
  let u : ℝ := affineMeanWeight K T b a * dirichletQuotient K x / cK
  let v : ℝ := -(affineSlopeHalf T a * dirichletQuotientDeriv K x) / cK
  have heq : ∀ y : ℝ, affineCrossTerm K T b a x y / cK =
      u * Real.cos (y - ((K : ℝ) - 1) * x) + v * Real.sin (y - ((K : ℝ) - 1) * x) := by
    intro y
    rw [affineCrossTerm_eq_of_not_mem_badPhaseSet T b a hx y]
    dsimp [u, v]
    ring
  have himg : ((fun y ↦ affineCrossTerm K T b a x y / cK) '' Set.Ico 0 (2 * π)) =
      (fun y ↦ u * Real.cos (y - ((K : ℝ) - 1) * x) + v * Real.sin (y - ((K : ℝ) - 1) * x)) ''
        Set.Ico 0 (2 * π) := by
    ext z
    simp only [Set.mem_image]
    constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by rw [heq y]⟩
  rw [affineLoss]
  change -sInf ((fun y ↦ affineCrossTerm K T b a x y / cK) '' Set.Ico 0 (2 * π)) = _
  rw [himg, sInf_harmonic_Ico_eq, neg_neg]
  have hsq : u ^ 2 + v ^ 2 =
      (affineMeanWeight K T b a ^ 2 * dirichletQuotient K x ^ 2 +
        affineSlopeHalf T a ^ 2 * dirichletQuotientDeriv K x ^ 2) / cK ^ 2 := by
    dsimp [u, v]
    ring
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hcK_pos.le]

end ExactLossFormula

section Properties

/-- Periodicity of $L$: $L(x + \pi) = L(x)$ for all $x \in \mathbb{R}$. -/
theorem affineLoss_periodic_pi {K : ℕ} (hK : 0 < K) {T b a : ℝ}
    (hpos : ∀ k < K, 0 < b + a * (k : ℝ) * T) (x : ℝ) :
    affineLoss K T b a (x + π) = affineLoss K T b a x := by
  by_cases hx : x ∈ badPhaseSet
  · have hx' : x + π ∈ badPhaseSet := (badPhaseSet_add_pi_iff x).mp hx
    rw [affineLoss_eq_one_of_mem_badPhaseSet hK hpos hx',
      affineLoss_eq_one_of_mem_badPhaseSet hK hpos hx]
  · have hx' : x + π ∉ badPhaseSet := fun h ↦ hx ((badPhaseSet_add_pi_iff x).mpr h)
    rw [affineLoss_eq_sqrt_of_not_mem_badPhaseSet hK hpos hx',
      affineLoss_eq_sqrt_of_not_mem_badPhaseSet hK hpos hx,
      sq_dirichletQuotient_periodic_pi, sq_dirichletQuotientDeriv_periodic_pi]

/-- Reflection symmetry of $L$ around $\pi / 2$: $L(\pi/2 + x) = L(\pi/2 - x)$ for all
$x \in \mathbb{R}$. -/
theorem affineLoss_sym_pi_div_two {K : ℕ} (hK : 0 < K) {T b a : ℝ}
    (hpos : ∀ k < K, 0 < b + a * (k : ℝ) * T) (x : ℝ) :
    affineLoss K T b a (π / 2 + x) = affineLoss K T b a (π / 2 - x) := by
  by_cases hx : π / 2 - x ∈ badPhaseSet
  · have hx' : π / 2 + x ∈ badPhaseSet := (badPhaseSet_pi_div_two_sub_iff x).mp hx
    rw [affineLoss_eq_one_of_mem_badPhaseSet hK hpos hx',
      affineLoss_eq_one_of_mem_badPhaseSet hK hpos hx]
  · have hx' : π / 2 + x ∉ badPhaseSet := fun h ↦ hx ((badPhaseSet_pi_div_two_sub_iff x).mpr h)
    rw [affineLoss_eq_sqrt_of_not_mem_badPhaseSet hK hpos hx',
      affineLoss_eq_sqrt_of_not_mem_badPhaseSet hK hpos hx,
      sq_dirichletQuotient_sym_pi_div_two, sq_dirichletQuotientDeriv_sym_pi_div_two]

/-- Nonnegativity of $L$: $0 \le L(x)$ (`eq:appen:claim:3`). -/
theorem affineLoss_nonneg {K : ℕ} (hK : 0 < K) {T b a : ℝ}
    (hpos : ∀ k < K, 0 < b + a * (k : ℝ) * T) (x : ℝ) :
    0 ≤ affineLoss K T b a x := by
  by_cases hx : x ∈ badPhaseSet
  · rw [affineLoss_eq_one_of_mem_badPhaseSet hK hpos hx]; norm_num
  · rw [affineLoss_eq_sqrt_of_not_mem_badPhaseSet hK hpos hx]
    have hc1 : 0 < affineMeanWeight K T b a * (K : ℝ) :=
      mul_pos (affineMeanWeight_pos hK hpos) (Nat.cast_pos.mpr hK)
    positivity

/-- Upper bound on $L$: $L(x) \le 1$ (`eq:appen:claim:3`). -/
theorem affineLoss_le_one {K : ℕ} (hK : 0 < K) {T b a : ℝ}
    (hpos : ∀ k < K, 0 < b + a * (k : ℝ) * T) (x : ℝ) :
    affineLoss K T b a x ≤ 1 := by
  have hc1 : 0 < affineMeanWeight K T b a * (K : ℝ) :=
    mul_pos (affineMeanWeight_pos hK hpos) (Nat.cast_pos.mpr hK)
  have hsum : ∑ k ∈ Finset.range K, (b + a * (k : ℝ) * T) = affineMeanWeight K T b a * (K : ℝ) :=
    sum_affineWeights_eq hK T b a
  have hJ : ∀ y : ℝ, -(affineMeanWeight K T b a * (K : ℝ)) ≤ affineCrossTerm K T b a x y := by
    intro y
    rw [← hsum, ← Finset.sum_neg_distrib, affineCrossTerm]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_pos : 0 < b + a * (k : ℝ) * T := hpos k (Finset.mem_range.mp hk)
    have hcos := Real.neg_one_le_cos (y - 2 * x * (k : ℝ))
    nlinarith
  have hlow : ∀ z ∈ ((fun y ↦ affineCrossTerm K T b a x y / (affineMeanWeight K T b a * (K : ℝ))) ''
      Set.Ico 0 (2 * π)), -1 ≤ z := by
    rintro _ ⟨y, _, rfl⟩
    rw [le_div_iff₀ hc1]
    linarith [hJ y]
  have hne : ((fun y ↦ affineCrossTerm K T b a x y / (affineMeanWeight K T b a * (K : ℝ))) ''
      Set.Ico 0 (2 * π)).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, rfl⟩⟩
  rw [affineLoss]
  have hsle : -1 ≤ sInf ((fun y ↦ affineCrossTerm K T b a x y /
      (affineMeanWeight K T b a * (K : ℝ))) '' Set.Ico 0 (2 * π)) := le_csInf hne hlow
  linarith

/-- Explicit value on $\mathcal{X}^\star$: for $x \in \mathcal{X}^\star$,
$L(x) = \left|\frac{c_2}{c_1 \sin x}\right|$. -/
theorem affineLoss_eq_of_mem_optimalPhaseSet {K : ℕ} (hK : 0 < K) {T b a x : ℝ}
    (hpos : ∀ k < K, 0 < b + a * (k : ℝ) * T) (hx : x ∈ optimalPhaseSet K) :
    affineLoss K T b a x = |affineSlopeHalf T a / (affineMeanWeight K T b a * Real.sin x)| := by
  have hx_not : x ∉ badPhaseSet := (mem_optimalPhaseSet_iff.mp hx).2
  have hsin_pair := (mem_optimalPhaseSet_iff_sin_eq_zero hK).mp hx
  have hsinK : Real.sin ((K : ℝ) * x) = 0 := hsin_pair.1
  have hsin1 : Real.sin x ≠ 0 := hsin_pair.2
  have hc1_pos : 0 < affineMeanWeight K T b a := affineMeanWeight_pos hK hpos
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hf1 : dirichletQuotient K x = 0 := by rw [dirichletQuotient_def, hsinK, zero_div]
  have hcos_sq : Real.cos ((K : ℝ) * x) ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq ((K : ℝ) * x)
    rw [hsinK, zero_pow two_ne_zero, zero_add] at h
    exact h
  have hf2_sq : dirichletQuotientDeriv K x ^ 2 = (K : ℝ) ^ 2 / Real.sin x ^ 2 := by
    rw [dirichletQuotientDeriv_def, hsinK, zero_div, zero_mul, sub_zero, div_pow, mul_pow,
      hcos_sq, mul_one]
  rw [affineLoss_eq_sqrt_of_not_mem_badPhaseSet hK hpos hx_not, hf1, zero_pow two_ne_zero, mul_zero,
    zero_add, hf2_sq]
  have hsq : affineSlopeHalf T a ^ 2 * ((K : ℝ) ^ 2 / Real.sin x ^ 2) =
      (|affineSlopeHalf T a / Real.sin x| * (K : ℝ)) ^ 2 := by
    rw [mul_pow, sq_abs, div_pow]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  calc |affineSlopeHalf T a / Real.sin x| * (K : ℝ) / (affineMeanWeight K T b a * (K : ℝ))
      = |affineSlopeHalf T a / Real.sin x| / affineMeanWeight K T b a := by
        field_simp [hKpos.ne', hc1_pos.ne']
    _ = |affineSlopeHalf T a / (affineMeanWeight K T b a * Real.sin x)| := by
        rw [abs_div, abs_div, abs_mul, abs_of_pos hc1_pos]
        field_simp [hc1_pos.ne', abs_pos.mpr hsin1]

/-- Strict positivity when $a \neq 0$: $0 < L(x)$ for $a \neq 0$ and $T > 0$
(`eq:appen:claim:3`). -/
theorem affineLoss_pos_of_ne_zero {K : ℕ} (hK : 0 < K) {T b a : ℝ} (hT : 0 < T) (ha : a ≠ 0)
    (hpos : ∀ k < K, 0 < b + a * (k : ℝ) * T) (x : ℝ) :
    0 < affineLoss K T b a x := by
  by_cases hx : x ∈ badPhaseSet
  · rw [affineLoss_eq_one_of_mem_badPhaseSet hK hpos hx]; norm_num
  · have hc1 : 0 < affineMeanWeight K T b a := affineMeanWeight_pos hK hpos
    have hc2 : affineSlopeHalf T a ≠ 0 := by
      rw [affineSlopeHalf]
      exact div_ne_zero (mul_ne_zero ha hT.ne') two_ne_zero
    by_cases hopt : x ∈ optimalPhaseSet K
    · rw [affineLoss_eq_of_mem_optimalPhaseSet hK hpos hopt, abs_pos]
      have hsin : Real.sin x ≠ 0 := ((mem_optimalPhaseSet_iff_sin_eq_zero hK).mp hopt).2
      exact div_ne_zero hc2 (mul_ne_zero hc1.ne' hsin)
    · have hf1 : dirichletQuotient K x ≠ 0 := by
        intro h0
        apply hopt
        rw [mem_optimalPhaseSet_iff_sin_eq_zero hK]
        have hsin1 : Real.sin x ≠ 0 := by simpa using hx
        rw [dirichletQuotient_def, div_eq_zero_iff] at h0
        exact ⟨h0.resolve_right hsin1, hsin1⟩
      rw [affineLoss_eq_sqrt_of_not_mem_badPhaseSet hK hpos hx]
      refine div_pos ?_ (mul_pos hc1 (Nat.cast_pos.mpr hK))
      rw [Real.sqrt_pos]
      have hterm1 : 0 < affineMeanWeight K T b a ^ 2 * dirichletQuotient K x ^ 2 :=
        mul_pos (sq_pos_of_pos hc1) (sq_pos_of_ne_zero hf1)
      linarith [sq_nonneg (affineSlopeHalf T a * dirichletQuotientDeriv K x)]

/-- When $a = 0$, $L(x) = 0 \iff x \in \mathcal{X}^\star$. -/
theorem affineLoss_eq_zero_iff_of_slope_zero {K : ℕ} (hK : 0 < K) {T b : ℝ} (hb : 0 < b)
    (x : ℝ) :
    affineLoss K T b 0 x = 0 ↔ x ∈ optimalPhaseSet K := by
  have hpos : ∀ k < K, 0 < b + 0 * (k : ℝ) * T := fun k _ ↦ by simpa using hb
  by_cases hx : x ∈ badPhaseSet
  · rw [affineLoss_eq_one_of_mem_badPhaseSet hK hpos hx]
    constructor
    · intro h; norm_num at h
    · intro hopt; exact absurd hx hopt.2
  · have hc1 : affineMeanWeight K T b 0 = b := by simp [affineMeanWeight]
    have hc2 : affineSlopeHalf T 0 = 0 := by simp [affineSlopeHalf]
    rw [affineLoss_eq_sqrt_of_not_mem_badPhaseSet hK hpos hx, hc1, hc2, zero_pow two_ne_zero,
      zero_mul, add_zero, mul_comm (b ^ 2), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      Real.sqrt_sq hb.le, mul_comm b (K : ℝ), mul_div_mul_right _ _ hb.ne', div_eq_zero_iff,
      abs_eq_zero, Nat.cast_eq_zero]
    rw [mem_optimalPhaseSet_iff_sin_eq_zero hK, dirichletQuotient_def, div_eq_zero_iff]
    have hsin1 : Real.sin x ≠ 0 := by simpa using hx
    constructor
    · rintro (h | rfl)
      · exact ⟨h.resolve_right hsin1, hsin1⟩
      · exact absurd hK (lt_irrefl 0)
    · rintro ⟨hsinK, _⟩
      exact Or.inl (Or.inl hsinK)

end Properties

section RatioAndBounds

/-- Zero value of $g(w) = \left(\frac{w}{w + 2A}\right)^2$: $g(0) = 0$ (`appendix:main`). -/
theorem affineRatioFun_zero (K : ℕ) (T : ℝ) : affineRatioFun K T 0 = 0 := by
  simp [affineRatioFun]

/-- Boundary limit of $g(w)$ at $w = -A = -\frac{1}{(K - 1) T}$:
$\lim_{w \to -A} g(w) = 1$ (`appendix:main`). -/
theorem tendsto_affineRatioFun_neg_inv {K : ℕ} (hK : 1 < K) {T : ℝ} (hT : 0 < T) :
    Filter.Tendsto (affineRatioFun K T) (nhds (-1 / (((K : ℝ) - 1) * T))) (nhds 1) := by
  let A : ℝ := 1 / (((K : ℝ) - 1) * T)
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hA : 0 < A := one_div_pos.mpr (mul_pos hKm1 hT)
  have hnegA : -1 / (((K : ℝ) - 1) * T) = -A := by
    dsimp [A]
    rw [neg_div]
  have hden : -A + 2 / (((K : ℝ) - 1) * T) ≠ 0 := by
    have h2A : 2 / (((K : ℝ) - 1) * T) = 2 * A := by dsimp [A]; ring
    rw [h2A]
    linarith
  have hcont : ContinuousAt (affineRatioFun K T) (-A) := by
    unfold affineRatioFun
    exact (continuousAt_id.div (continuousAt_id.add continuousAt_const) hden).pow 2
  have hval : affineRatioFun K T (-A) = 1 := by
    rw [affineRatioFun_def]
    have h2A : 2 / (((K : ℝ) - 1) * T) = 2 * A := by dsimp [A]; ring
    rw [h2A]
    have hsum : -A + 2 * A = A := by ring
    rw [hsum, neg_div, div_self hA.ne']
    norm_num
  rw [hnegA, ← hval]
  exact hcont.tendsto

/-- Asymptotic limit of $g(w)$ as $w \to +\infty$:
$\lim_{w \to \infty} g(w) = 1$ (`appendix:main`). -/
theorem tendsto_affineRatioFun_atTop {K : ℕ} (hK : 1 < K) {T : ℝ} (hT : 0 < T) :
    Filter.Tendsto (affineRatioFun K T) Filter.atTop (nhds 1) := by
  let c : ℝ := 2 / (((K : ℝ) - 1) * T)
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hc : 0 < c := div_pos two_pos (mul_pos hKm1 hT)
  have hdiv : Filter.Tendsto (fun w : ℝ ↦ c / w) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hadd : Filter.Tendsto (fun w : ℝ ↦ 1 + c / w) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hdiv
  have hinv : Filter.Tendsto (fun w : ℝ ↦ (1 + c / w)⁻¹) Filter.atTop (nhds 1) := by
    simpa using hadd.inv₀ one_ne_zero
  have hsq : Filter.Tendsto (fun w : ℝ ↦ (1 + c / w)⁻¹ ^ 2) Filter.atTop (nhds 1) := by
    simpa using hinv.pow 2
  refine hsq.congr' (Filter.eventually_atTop.mpr ⟨1, fun w hw ↦ ?_⟩)
  have hw_pos : 0 < w := lt_of_lt_of_le one_pos hw
  have hden_pos : 0 < w + c := by linarith
  rw [affineRatioFun_def]
  change (1 + c / w)⁻¹ ^ 2 = (w / (w + c)) ^ 2
  congr 1
  field_simp [hw_pos.ne', hden_pos.ne']

/-- Derivative of $g(w) = \left(\frac{w}{w + 2A}\right)^2$ (`eq:c2c1`) for $w \neq -2A$:
$g'(w) = \frac{4 A w}{(w + 2 A)^3}$. -/
theorem hasDerivAt_affineRatioFun {K : ℕ} (hK : 1 < K) {T w : ℝ} (hT : 0 < T)
    (hw : -1 / (((K : ℝ) - 1) * T) < w) :
    HasDerivAt (affineRatioFun K T)
      (4 * (1 / (((K : ℝ) - 1) * T)) * w / (w + 2 / (((K : ℝ) - 1) * T)) ^ 3) w := by
  let A : ℝ := 1 / (((K : ℝ) - 1) * T)
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hA : 0 < A := one_div_pos.mpr (mul_pos hKm1 hT)
  have hwA : -A < w := by simpa [A, neg_div] using hw
  have hden : w + 2 * A ≠ 0 := by linarith
  have hq : HasDerivAt (fun t ↦ t / (t + 2 * A))
      ((1 * (w + 2 * A) - w * 1) / (w + 2 * A) ^ 2) w :=
    (hasDerivAt_id w).div ((hasDerivAt_id w).add_const (2 * A)) hden
  have hpow := hq.pow 2
  have heq : affineRatioFun K T = fun t ↦ (t / (t + 2 * A)) ^ 2 := by
    ext t
    rw [affineRatioFun_def]
    congr 2
    dsimp [A]
    ring
  have hA1 : 1 / (((K : ℝ) - 1) * T) = A := rfl
  have hA2 : 2 / (((K : ℝ) - 1) * T) = 2 * A := by dsimp [A]; ring
  rw [heq, hA1, hA2]
  convert hpow using 1
  norm_num
  field_simp [hden]
  ring

/-- $g(w)$ is antitone on $(-A, 0]$ (`appendix:main`). -/
theorem affineRatioFun_antitoneOn {K : ℕ} (hK : 1 < K) {T : ℝ} (hT : 0 < T) :
    AntitoneOn (affineRatioFun K T) (Set.Ioc (-1 / (((K : ℝ) - 1) * T)) 0) := by
  let A : ℝ := 1 / (((K : ℝ) - 1) * T)
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hA : 0 < A := one_div_pos.mpr (mul_pos hKm1 hT)
  have h1 : ∀ w ∈ Set.Ioc (-A) 0, HasDerivAt (affineRatioFun K T)
      (4 * A * w / (w + 2 * A) ^ 3) w := by
    intro w hw
    have hw' : -1 / (((K : ℝ) - 1) * T) < w := by simpa [A, neg_div] using hw.1
    convert hasDerivAt_affineRatioFun hK hT hw' using 1
    dsimp [A]
    ring
  have hderiv_nonpos : ∀ w ∈ Set.Ioc (-A) 0, 4 * A * w / (w + 2 * A) ^ 3 ≤ 0 := by
    intro w hw
    have hw_neg : w ≤ 0 := hw.2
    have hden : 0 < w + 2 * A := by linarith [hw.1]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hw_neg)
      (pow_nonneg hden.le 3)
  have hset : Set.Ioc (-1 / (((K : ℝ) - 1) * T)) 0 = Set.Ioc (-A) 0 := by
    simp [A, neg_div]
  rw [hset]
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (-A) 0)
    (fun w hw ↦ (h1 w hw).continuousAt.continuousWithinAt)
    (fun w hw ↦ (h1 w (interior_subset hw)).hasDerivWithinAt)
    (fun w hw ↦ hderiv_nonpos w (interior_subset hw))

/-- $g(w)$ is monotone on $[0, \infty)$ (`appendix:main`). -/
theorem affineRatioFun_monotoneOn {K : ℕ} (hK : 1 < K) {T : ℝ} (hT : 0 < T) :
    MonotoneOn (affineRatioFun K T) (Set.Ici 0) := by
  let A : ℝ := 1 / (((K : ℝ) - 1) * T)
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hA : 0 < A := one_div_pos.mpr (mul_pos hKm1 hT)
  have h1 : ∀ w ∈ Set.Ici (0 : ℝ), HasDerivAt (affineRatioFun K T)
      (4 * A * w / (w + 2 * A) ^ 3) w := by
    intro w hw
    have hw' : -1 / (((K : ℝ) - 1) * T) < w := by
      have : -A < (0 : ℝ) := neg_lt_zero.mpr hA
      have : -A < w := lt_of_lt_of_le this hw
      simpa [A, neg_div] using this
    convert hasDerivAt_affineRatioFun hK hT hw' using 1
    dsimp [A]
    ring
  have hderiv_nonneg : ∀ w ∈ Set.Ici (0 : ℝ), 0 ≤ 4 * A * w / (w + 2 * A) ^ 3 := by
    intro w hw
    have hw_nn : 0 ≤ w := hw
    have hden : 0 < w + 2 * A := by linarith
    positivity
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun w hw ↦ (h1 w hw).continuousAt.continuousWithinAt)
    (fun w hw ↦ (h1 w (interior_subset hw)).hasDerivWithinAt)
    (fun w hw ↦ hderiv_nonneg w (interior_subset hw))

/-- Strict upper bound $g(w) < 1$ on $w > -A$. -/
theorem affineRatioFun_lt_one {K : ℕ} (hK : 1 < K) {T w : ℝ} (hT : 0 < T)
    (hw : -1 / (((K : ℝ) - 1) * T) < w) :
    affineRatioFun K T w < 1 := by
  let A : ℝ := 1 / (((K : ℝ) - 1) * T)
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hA : 0 < A := one_div_pos.mpr (mul_pos hKm1 hT)
  have hwA : -A < w := by simpa [A, neg_div] using hw
  have hden : 0 < w + 2 * A := by linarith
  have heq : affineRatioFun K T w = (w / (w + 2 * A)) ^ 2 := by
    rw [affineRatioFun_def]
    congr 2
    dsimp [A]
    ring
  rw [heq, div_pow, div_lt_one (pow_pos hden 2)]
  nlinarith

/-- Upper and lower loss bounds off $\mathcal{X}$ (`eq:appen:L:Bounds`): for
$x \notin \mathcal{X}$, $K > 1$, $T > 0$, and positive affine weights,
$$\frac{|f_1(x)|}{K} \le L(x) \le
  \frac{\sqrt{(K - 1)^2 f_1(x)^2 + f_2(x)^2}}{(K - 1) K}.$$ -/
theorem affineLoss_bounds_of_not_mem_badPhaseSet {K : ℕ} (hK : 1 < K) {T b a x : ℝ}
    (hT : 0 < T) (hpos : ∀ k < K, 0 < b + a * (k : ℝ) * T) (hx : x ∉ badPhaseSet) :
    |dirichletQuotient K x| / (K : ℝ) ≤ affineLoss K T b a x ∧
      affineLoss K T b a x ≤
        Real.sqrt (((K : ℝ) - 1) ^ 2 * dirichletQuotient K x ^ 2 + dirichletQuotientDeriv K x ^ 2) /
          (((K : ℝ) - 1) * (K : ℝ)) := by
  have hKpos_nat : 0 < K := lt_trans Nat.zero_lt_one hK
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos_nat
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hc1_pos : 0 < affineMeanWeight K T b a := affineMeanWeight_pos hKpos_nat hpos
  obtain ⟨hb, ha⟩ := (affineWeights_pos_iff hK hT b a).mp hpos
  let w : ℝ := a / b
  have hw : -1 / (((K : ℝ) - 1) * T) < w := by
    dsimp [w]
    rw [div_lt_div_iff₀ (mul_pos hKm1_pos hT) hb]
    rw [div_lt_iff₀ (mul_pos hKm1_pos hT)] at ha
    linarith
  have hc_ratio : affineSlopeHalf T a / affineMeanWeight K T b a =
      (1 / ((K : ℝ) - 1)) * (w / (w + 2 / (((K : ℝ) - 1) * T))) := by
    rw [affineSlopeHalf, affineMeanWeight]
    dsimp [w]
    have hden1 : b + a * T * ((K : ℝ) - 1) / 2 ≠ 0 := by
      have : affineMeanWeight K T b a ≠ 0 := hc1_pos.ne'
      simpa [affineMeanWeight] using this
    have hden2 : a / b + 2 / (((K : ℝ) - 1) * T) ≠ 0 := by
      have hpos2 : 0 < a / b + 2 / (((K : ℝ) - 1) * T) := by
        have hneg : -1 / (((K : ℝ) - 1) * T) = -(1 / (((K : ℝ) - 1) * T)) := neg_div _ _
        have htwo : 2 / (((K : ℝ) - 1) * T) = 2 * (1 / (((K : ℝ) - 1) * T)) := by ring
        have h1 : 0 < 1 / (((K : ℝ) - 1) * T) := by positivity
        linarith
      exact hpos2.ne'
    field_simp [hb.ne', hKm1_pos.ne', hT.ne', hden1, hden2]
    ring
  have hc_sq_lt : (affineSlopeHalf T a / affineMeanWeight K T b a) ^ 2 <
      1 / ((K : ℝ) - 1) ^ 2 := by
    rw [hc_ratio, mul_pow, ← affineRatioFun_def]
    have hg := affineRatioFun_lt_one hK hT hw
    have hinv : 0 < (1 / ((K : ℝ) - 1)) ^ 2 := by positivity
    calc (1 / ((K : ℝ) - 1)) ^ 2 * affineRatioFun K T w
        < (1 / ((K : ℝ) - 1)) ^ 2 * 1 := mul_lt_mul_of_pos_left hg hinv
      _ = 1 / ((K : ℝ) - 1) ^ 2 := by simp [one_div, inv_pow]
  have hloss : affineLoss K T b a x =
      Real.sqrt (dirichletQuotient K x ^ 2 +
        (affineSlopeHalf T a / affineMeanWeight K T b a) ^ 2 *
          dirichletQuotientDeriv K x ^ 2) / (K : ℝ) := by
    rw [affineLoss_eq_sqrt_of_not_mem_badPhaseSet hKpos_nat hpos hx]
    have hfac : affineMeanWeight K T b a ^ 2 * dirichletQuotient K x ^ 2 +
          affineSlopeHalf T a ^ 2 * dirichletQuotientDeriv K x ^ 2 =
        affineMeanWeight K T b a ^ 2 *
          (dirichletQuotient K x ^ 2 +
            (affineSlopeHalf T a / affineMeanWeight K T b a) ^ 2 *
              dirichletQuotientDeriv K x ^ 2) := by
      field_simp [hc1_pos.ne']
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc1_pos.le]
    field_simp [hc1_pos.ne', hKpos.ne']
  rw [hloss]
  constructor
  · have hrad : dirichletQuotient K x ^ 2 ≤
        dirichletQuotient K x ^ 2 +
          (affineSlopeHalf T a / affineMeanWeight K T b a) ^ 2 *
            dirichletQuotientDeriv K x ^ 2 := by
      linarith [mul_nonneg (sq_nonneg (affineSlopeHalf T a / affineMeanWeight K T b a))
        (sq_nonneg (dirichletQuotientDeriv K x))]
    have hsqrt := Real.sqrt_le_sqrt hrad
    rw [Real.sqrt_sq_eq_abs] at hsqrt
    exact div_le_div_of_nonneg_right hsqrt hKpos.le
  · have hrad : dirichletQuotient K x ^ 2 +
        (affineSlopeHalf T a / affineMeanWeight K T b a) ^ 2 * dirichletQuotientDeriv K x ^ 2 ≤
        dirichletQuotient K x ^ 2 +
          (1 / ((K : ℝ) - 1) ^ 2) * dirichletQuotientDeriv K x ^ 2 := by
      have hterm := mul_le_mul_of_nonneg_right hc_sq_lt.le (sq_nonneg (dirichletQuotientDeriv K x))
      linarith
    have hsqrt := Real.sqrt_le_sqrt hrad
    have hscale : Real.sqrt (dirichletQuotient K x ^ 2 +
          (1 / ((K : ℝ) - 1) ^ 2) * dirichletQuotientDeriv K x ^ 2) / (K : ℝ) =
        Real.sqrt (((K : ℝ) - 1) ^ 2 * dirichletQuotient K x ^ 2 +
          dirichletQuotientDeriv K x ^ 2) / (((K : ℝ) - 1) * (K : ℝ)) := by
      have heq : dirichletQuotient K x ^ 2 +
            (1 / ((K : ℝ) - 1) ^ 2) * dirichletQuotientDeriv K x ^ 2 =
          (((K : ℝ) - 1) ^ 2 * dirichletQuotient K x ^ 2 + dirichletQuotientDeriv K x ^ 2) /
            ((K : ℝ) - 1) ^ 2 := by
        field_simp [hKm1_pos.ne']
      rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hKm1_pos.le]
      field_simp [hKm1_pos.ne', hKpos.ne']
    rw [← hscale]
    exact div_le_div_of_nonneg_right hsqrt hKpos.le

/-- Achievability of the lower bound in `eq:appen:L:Bounds` when $a = 0$: for $x \notin \mathcal{X}$
and $b > 0$, $L(x) = |f_1(x)| / K$. -/
theorem affineLoss_eq_lower_bound_of_slope_zero {K : ℕ} (hK : 0 < K) {T b x : ℝ}
    (hb : 0 < b) (hx : x ∉ badPhaseSet) :
    affineLoss K T b 0 x = |dirichletQuotient K x| / (K : ℝ) := by
  have hpos : ∀ k < K, 0 < b + 0 * (k : ℝ) * T := fun _ _ ↦ by simpa using hb
  have hc1 : affineMeanWeight K T b 0 = b := by simp [affineMeanWeight]
  have hc2 : affineSlopeHalf T 0 = 0 := by simp [affineSlopeHalf]
  rw [affineLoss_eq_sqrt_of_not_mem_badPhaseSet hK hpos hx, hc1, hc2, zero_pow two_ne_zero,
    zero_mul, add_zero, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le, Real.sqrt_sq_eq_abs,
    mul_div_mul_left _ _ hb.ne']

end RatioAndBounds

end Papers.arxiv_2208_00851
