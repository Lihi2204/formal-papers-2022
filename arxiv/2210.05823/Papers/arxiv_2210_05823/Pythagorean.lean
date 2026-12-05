module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2210_05823.BirkhoffJames

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Uniform
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cheng--Ross Pythagorean Inequalities and Nearest-Point Projections on $\ell^p_A$

Section 2 (`\label{MorePythProp}`, unique nearest-point property) of Raymond
Cheng and Christopher Felder, *On Interpolation by Functions in $\ell_A^p$* (`arXiv:2210.05823v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.exists_lower_pythagorean_lp`,
  `Papers.arxiv_2210_05823.exists_upper_pythagorean_lp`:
  Cheng--Ross lower and upper $r$-Pythagorean inequalities on $\ell^p(\mathbb{N}, \mathbb{C})$.
* `Papers.arxiv_2210_05823.LpAnalytic.exists_lower_pythagorean`,
  `Papers.arxiv_2210_05823.LpAnalytic.exists_upper_pythagorean`,
  `Papers.arxiv_2210_05823.LpAnalytic.pythagorean_two_eq`:
  Cheng--Ross lower and upper $r$-Pythagorean inequalities on $\ell^p_A$, and the Hilbert-space
  identity $\|f + g\|_2^2 = \|f\|_2^2 + \|g\|_2^2$ at $p = 2$.
* `Papers.arxiv_2210_05823.LpAnalytic.existsUnique_norm_eq_sInf_of_isClosed_convex`,
  `Papers.arxiv_2210_05823.LpAnalytic.existsUnique_metricProjection_submodule`:
  existence and uniqueness of minimum-norm elements of nonempty closed convex subsets and metric
  projections onto closed subspaces of $\ell^p_A$ ($1 < p < \infty$).

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 2:
  `exists_lower_pythagorean_lp`, `exists_upper_pythagorean_lp`,
  `LpAnalytic.exists_lower_pythagorean`, `LpAnalytic.exists_upper_pythagorean`,
  `LpAnalytic.pythagorean_two_eq`.
* `Cheng_Felder_Interpolation.tex`, Section 2 (`\label{prelim}`, lines 181, 258--262):
  `LpAnalytic.existsUnique_norm_eq_sInf_of_isClosed_convex`,
  `LpAnalytic.existsUnique_metricProjection_submodule`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

/-! ### Cheng--Ross $r$-Pythagorean Inequalities on $\ell^p(\mathbb{N}, \mathbb{C})$ -/

private noncomputable abbrev seqLp (p : ℝ) := lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)

private lemma summable_norm_rpow_of_one_lt {p : ℝ} (hp : 1 < p) (x : seqLp p) :
    Summable (fun k ↦ ‖x k‖ ^ p) := by
  have ht : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans hp).le
  have h := (lp.memℓp x).summable (ht.symm ▸ zero_lt_one.trans hp); rwa [ht] at h

private lemma norm_rpow_eq_tsum_of_one_lt {p : ℝ} (hp : 1 < p) (x : seqLp p) :
    ‖x‖ ^ p = ∑' k : ℕ, ‖x k‖ ^ p := by
  have ht : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans hp).le
  have h := lp.norm_rpow_eq_tsum (ht.symm ▸ zero_lt_one.trans hp) x; rwa [ht] at h

private lemma hasDerivAt_norm_sq_add_ofReal_mul (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖a + (s : ℂ) * b‖ ^ 2)
      (2 * (starRingEnd ℂ (a + (t : ℂ) * b) * b).re) t := by
  have hnorm (s : ℝ) : ‖a + (s : ℂ) * b‖ ^ 2 = (a.re + s * b.re) ^ 2 + (a.im + s * b.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, add_zero]; ring
  simp_rw [hnorm]
  have hsq (u v : ℝ) : HasDerivAt (fun s : ℝ ↦ (u + s * v) ^ 2) (2 * (u + t * v) * v) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ u + s * v) v t := by
      simpa using ((hasDerivAt_id t).mul_const v).const_add u
    simp_rw [sq]; exact (h1.mul h1).congr_deriv (by ring)
  refine ((hsq a.re b.re).add (hsq a.im b.im)).congr_deriv ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]; ring

private lemma rpow_lower_of_le {s r K a b c : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
    (hK : 0 < K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ^ s + K * b ^ s ≤ c ^ s) :
    a ^ r + K ^ (r / s) * b ^ r ≤ c ^ r := by
  have h1 := Real.add_rpow_le_rpow_add (Real.rpow_nonneg ha s)
    (mul_nonneg hK.le (Real.rpow_nonneg hb s)) ((one_le_div hs).mpr hsr)
  have h2 := Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg ha s)
    (mul_nonneg hK.le (Real.rpow_nonneg hb s))) h (div_nonneg hr.le hs.le)
  rw [← Real.rpow_mul ha, Real.mul_rpow hK.le (Real.rpow_nonneg hb s), ← Real.rpow_mul hb,
    mul_div_cancel₀ r hs.ne'] at h1
  rw [← Real.rpow_mul hc, mul_div_cancel₀ r hs.ne'] at h2; exact h1.trans h2

private lemma rpow_upper_of_le {r s K a b c : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hK : 0 < K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c ^ s ≤ a ^ s + K * b ^ s) :
    c ^ r ≤ a ^ r + K ^ (r / s) * b ^ r := by
  have hs : 0 < s := hr.trans_le hrs
  have hα0 : 0 ≤ r / s := div_nonneg hr.le hs.le
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hc s) h hα0
  have h2 := Real.rpow_add_le_add_rpow (Real.rpow_nonneg ha s)
    (mul_nonneg hK.le (Real.rpow_nonneg hb s)) hα0 ((div_le_one hs).mpr hrs)
  rw [← Real.rpow_mul hc, mul_div_cancel₀ r hs.ne'] at h1
  rw [← Real.rpow_mul ha, Real.mul_rpow hK.le (Real.rpow_nonneg hb s), ← Real.rpow_mul hb,
    mul_div_cancel₀ r hs.ne'] at h2; exact h1.trans h2

private lemma rpow_le_one_add_mul_sub {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    t ^ α ≤ 1 + α * (t - 1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hα0 (sub_nonneg.mpr hα1) ht zero_le_one
    (add_sub_cancel α 1)
  rw [Real.one_rpow, mul_one] at h; linarith

private lemma norm_one_add_sq (ξ : ℂ) : ‖(1 : ℂ) + ξ‖ ^ 2 = 1 + 2 * ξ.re + ‖ξ‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]; ring

private lemma birkhoffTerm_mul_self_re {p : ℝ} (hp : 1 < p) (z ξ : ℂ) :
    (birkhoffTerm p z (z * ξ)).re = ‖z‖ ^ p * ξ.re := by
  rw [birkhoffTerm_eq_signedPow_mul hp, ← mul_assoc, signedPow_mul_self (sub_pos.mpr hp),
    sub_add_cancel, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma tsum_linear_birkhoff_eq {p K : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {f g : seqLp p} (hfg : NormedSpace.IsBirkhoffOrthogonal ℂ f g) :
    (∑' k : ℕ, (‖f k‖ ^ p + p * (birkhoffTerm p (f k) (g k)).re + K * ‖g k‖ ^ p)) =
      ‖f‖ ^ p + K * ‖g‖ ^ p := by
  have htsum0 : (∑' k : ℕ, (birkhoffTerm p (f k) (g k)).re) = 0 := by
    rw [← Complex.re_tsum (summable_birkhoffTerm hp f g),
      (isBirkhoffOrthogonal_lp_iff_tsum_birkhoffTerm_eq_zero hp).mp hfg, Complex.zero_re]
  have hs_f := summable_norm_rpow_of_one_lt hp f
  have hs_b : Summable (fun k : ℕ ↦ p * (birkhoffTerm p (f k) (g k)).re) :=
    (Complex.reCLM.summable (summable_birkhoffTerm hp f g)).mul_left p
  have hs_g := (summable_norm_rpow_of_one_lt hp g).mul_left K
  refine ((hs_f.add hs_b).tsum_add hs_g).trans ?_
  rw [hs_f.tsum_add hs_b, tsum_mul_left, tsum_mul_left, htsum0, mul_zero, add_zero,
    (norm_rpow_eq_tsum_of_one_lt hp f).symm, (norm_rpow_eq_tsum_of_one_lt hp g).symm]

private lemma upper_pythagorean_self {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ f g : seqLp p,
      NormedSpace.IsBirkhoffOrthogonal ℂ f g → ‖f + g‖ ^ p ≤ ‖f‖ ^ p + K * ‖g‖ ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  let K : ℝ := (2 : ℝ) ^ p + p
  have hpoint (z w : ℂ) : ‖z + w‖ ^ p ≤ ‖z‖ ^ p + p * (birkhoffTerm p z w).re + K * ‖w‖ ^ p := by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [zero_add, _root_.norm_zero, Real.zero_rpow hp_pos.ne', birkhoffTerm_zero_left,
        Complex.zero_re, mul_zero, add_zero, zero_add]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ p by positivity, Real.rpow_nonneg (norm_nonneg w) p]
    · let ξ : ℂ := w / z
      have hw : w = z * ξ := (mul_div_cancel₀ w hz).symm
      have hsuff : ‖(1 : ℂ) + ξ‖ ^ p ≤ 1 + p * ξ.re + K * ‖ξ‖ ^ p := by
        rcases le_or_gt ‖ξ‖ 1 with hξ | hξ
        · have htan := rpow_le_one_add_mul_sub (div_nonneg hp_pos.le zero_le_two)
            ((div_le_one zero_lt_two).mpr hp2) (sq_nonneg ‖(1 : ℂ) + ξ‖)
          rw [show (‖(1 : ℂ) + ξ‖ ^ 2) ^ (p / 2) = ‖(1 : ℂ) + ξ‖ ^ p by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; ring_nf,
            norm_one_add_sq] at htan
          have hξ_pow : ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ p := (Real.rpow_two ‖ξ‖).symm ▸
            Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg ξ) hξ hp_pos.le hp2
          dsimp [K]
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ p by positivity, Real.rpow_nonneg (norm_nonneg ξ) p]
        · have htri : ‖(1 : ℂ) + ξ‖ ≤ 2 * ‖ξ‖ := by
            have h1 := norm_add_le (1 : ℂ) ξ; rw [NormOneClass.norm_one] at h1; linarith
          have hpow1 := (Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le).trans_eq
            (Real.mul_rpow zero_le_two (norm_nonneg ξ))
          have hre : -ξ.re ≤ ‖ξ‖ ^ p := (neg_le_abs ξ.re).trans <|
            (Complex.abs_re_le_norm ξ).trans
              (by simpa using Real.rpow_le_rpow_of_exponent_le hξ.le hp1.le)
          dsimp [K]; nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsuff (Real.rpow_nonneg (norm_nonneg z) p)
      rw [show ‖z + w‖ ^ p = ‖z‖ ^ p * ‖(1 : ℂ) + ξ‖ ^ p by
          rw [hw, ← mul_one_add, norm_mul, Real.mul_rpow (norm_nonneg z) (norm_nonneg _)],
        show ‖w‖ ^ p = ‖z‖ ^ p * ‖ξ‖ ^ p by
          rw [hw, norm_mul, Real.mul_rpow (norm_nonneg z) (norm_nonneg ξ)],
        show (birkhoffTerm p z w).re = ‖z‖ ^ p * ξ.re by rw [hw, birkhoffTerm_mul_self_re hp1 z ξ]]
      exact hmul.trans_eq (by ring)
  refine ⟨K, by positivity, fun f g hfg ↦ ?_⟩
  have hs_sum := ((summable_norm_rpow_of_one_lt hp1 f).add
    ((Complex.reCLM.summable (summable_birkhoffTerm hp1 f g)).mul_left p)).add
    ((summable_norm_rpow_of_one_lt hp1 g).mul_left K)
  exact (norm_rpow_eq_tsum_of_one_lt hp1 (f + g)).trans_le <|
    ((summable_norm_rpow_of_one_lt hp1 (f + g)).tsum_le_tsum
      (fun k ↦ hpoint (f k) (g k)) hs_sum).trans_eq (tsum_linear_birkhoff_eq hp1 hfg)

private lemma lower_pythagorean_self {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ f g : seqLp p,
      NormedSpace.IsBirkhoffOrthogonal ℂ f g → ‖f‖ ^ p + K * ‖g‖ ^ p ≤ ‖f + g‖ ^ p := by
  have hp1 : 1 < p := by linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hsq_rpow (z : ℂ) : (‖z‖ ^ 2) ^ (p / 2) = ‖z‖ ^ p := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg z)]; ring_nf
  have hclark (a b : ℂ) : ‖(a + b) / 2‖ ^ p + ‖(a - b) / 2‖ ^ p ≤ (‖a‖ ^ p + ‖b‖ ^ p) / 2 := by
    have hpar : ‖(a + b) / 2‖ ^ 2 + ‖(a - b) / 2‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
      simp only [div_eq_mul_inv, norm_mul, mul_pow, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; norm_num; ring
    have h1 := Real.add_rpow_le_rpow_add (sq_nonneg ‖(a + b) / 2‖) (sq_nonneg ‖(a - b) / 2‖)
      ((one_le_div zero_lt_two).mpr hp2)
    have hc := (convexOn_rpow ((one_le_div zero_lt_two).mpr hp2)).2 (sq_nonneg ‖a‖)
      (sq_nonneg ‖b‖) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, hsq_rpow] at hc
    rw [show (1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 by ring,
      show (1 / 2 : ℝ) * ‖a‖ ^ p + (1 / 2 : ℝ) * ‖b‖ ^ p = (‖a‖ ^ p + ‖b‖ ^ p) / 2 by ring] at hc
    rw [hsq_rpow, hsq_rpow, hpar] at h1; exact h1.trans hc
  refine ⟨2 / (2 : ℝ) ^ p, by positivity, fun f g hfg ↦ ?_⟩
  let u : seqLp p := f + (1 / 2 : ℂ) • g
  let v : seqLp p := (1 / 2 : ℂ) • g
  have hsum := ((summable_norm_rpow_of_one_lt hp1 u).add
    (summable_norm_rpow_of_one_lt hp1 v)).tsum_le_tsum
    (fun k ↦ by
      have ha : (f k + g k + f k) / 2 = u k := by change _ = f k + (1 / 2 : ℂ) * g k; ring
      have hb : (f k + g k - f k) / 2 = v k := by change _ = (1 / 2 : ℂ) * g k; ring
      have hc := hclark (f k + g k) (f k); rwa [ha, hb] at hc)
    (((summable_norm_rpow_of_one_lt hp1 (f + g)).add
      (summable_norm_rpow_of_one_lt hp1 f)).div_const 2)
  rw [(summable_norm_rpow_of_one_lt hp1 u).tsum_add (summable_norm_rpow_of_one_lt hp1 v),
    tsum_div_const, (summable_norm_rpow_of_one_lt hp1 (f + g)).tsum_add
      (summable_norm_rpow_of_one_lt hp1 f),
    (norm_rpow_eq_tsum_of_one_lt hp1 u).symm, (norm_rpow_eq_tsum_of_one_lt hp1 v).symm,
    (norm_rpow_eq_tsum_of_one_lt hp1 (f + g)).symm,
    (norm_rpow_eq_tsum_of_one_lt hp1 f).symm] at hsum
  have hv_norm : ‖v‖ ^ p = (1 / (2 : ℝ) ^ p) * ‖g‖ ^ p := by
    rw [show ‖v‖ = (1 / 2 : ℝ) * ‖g‖ by rw [norm_smul]; norm_num,
      Real.mul_rpow (by positivity) (lp.norm_nonneg' g),
      Real.div_rpow zero_le_one zero_le_two, Real.one_rpow]
  have hu_ge := Real.rpow_le_rpow (lp.norm_nonneg' f)
    (NormedSpace.isBirkhoffOrthogonal_def.mp hfg (1 / 2 : ℂ)) hp_pos.le
  rw [hv_norm] at hsum
  linarith [show 2 * ((1 / (2 : ℝ) ^ p) * ‖g‖ ^ p) = (2 / (2 : ℝ) ^ p) * ‖g‖ ^ p by ring]

private lemma second_deriv_lower_bound {Φ Φ' Φ'' : ℝ → ℝ} {C : ℝ}
    (hΦ : ∀ t, HasDerivAt Φ (Φ' t) t) (hΦ' : ∀ t, HasDerivAt Φ' (Φ'' t) t)
    (hbound : ∀ t, C ≤ Φ'' t) : Φ 0 + Φ' 0 + C / 2 ≤ Φ 1 := by
  let ψ' : ℝ → ℝ := fun t ↦ Φ' t - Φ' 0 - C * t
  have hψ'_mono : Monotone ψ' := monotone_of_hasDerivAt_nonneg
    (fun t ↦ ((hΦ' t).sub_const (Φ' 0)).sub (by simpa using (hasDerivAt_id t).const_mul C))
    fun t ↦ sub_nonneg.mpr (hbound t)
  let ψ : ℝ → ℝ := fun t ↦ Φ t - Φ 0 - Φ' 0 * t - (C / 2) * t ^ 2
  have hψ_deriv (t : ℝ) : HasDerivAt ψ (ψ' t) t := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simp_rw [sq]; exact ((hasDerivAt_id t).mul (hasDerivAt_id t)).congr_deriv (by dsimp; ring)
    exact (((hΦ t).sub_const (Φ 0)).sub (by simpa using (hasDerivAt_id t).const_mul (Φ' 0))).sub
      ((hsq.const_mul (C / 2)).congr_deriv (by ring))
  have hle : ψ 0 ≤ ψ 1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun t ↦ (hψ_deriv t).continuousAt).continuousOn
    (fun t _ ↦ (hψ_deriv t).hasDerivWithinAt)
    (fun t ht ↦ by simpa [ψ'] using hψ'_mono (interior_subset ht))
    (le_rfl : (0 : ℝ) ≤ 0) (zero_le_one : (0 : ℝ) ≤ 1) zero_le_one
  simp only [ψ] at hle; linarith

private lemma second_deriv_upper_bound {Φ Φ' Φ'' : ℝ → ℝ} {C : ℝ}
    (hΦ : ∀ t, HasDerivAt Φ (Φ' t) t) (hΦ' : ∀ t, HasDerivAt Φ' (Φ'' t) t)
    (hbound : ∀ t, Φ'' t ≤ C) : Φ 1 ≤ Φ 0 + Φ' 0 + C / 2 := by
  linarith [second_deriv_lower_bound (Φ := fun t ↦ -Φ t) (Φ' := fun t ↦ -Φ' t)
    (Φ'' := fun t ↦ -Φ'' t) (C := -C)
    (fun t ↦ (hΦ t).neg) (fun t ↦ (hΦ' t).neg) (fun t ↦ neg_le_neg (hbound t))]

private noncomputable def uT (f g : ℕ → ℂ) (ε : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ‖f k + (t : ℂ) * g k‖ ^ 2 + ε
private noncomputable def vT (f g : ℕ → ℂ) (k : ℕ) (t : ℝ) : ℝ :=
  (starRingEnd ℂ (f k + (t : ℂ) * g k) * g k).re
private noncomputable def sS (p : ℝ) (s : Finset ℕ) (f g : ℕ → ℂ) (ε t : ℝ) : ℝ :=
  ∑ k ∈ s, (uT f g ε k t) ^ (p / 2)
private noncomputable def sS1 (p : ℝ) (s : Finset ℕ) (f g : ℕ → ℂ) (ε t : ℝ) : ℝ :=
  ∑ k ∈ s, p * (uT f g ε k t) ^ (p / 2 - 1) * vT f g k t
private noncomputable def sS2 (p : ℝ) (s : Finset ℕ) (f g : ℕ → ℂ) (ε t : ℝ) : ℝ :=
  ∑ k ∈ s, (p * (p - 2) * (uT f g ε k t) ^ (p / 2 - 2) * (vT f g k t) ^ 2 +
    p * (uT f g ε k t) ^ (p / 2 - 1) * ‖g k‖ ^ 2)
private noncomputable def sP (p : ℝ) (s : Finset ℕ) (f g : ℕ → ℂ) (ε t : ℝ) : ℝ :=
  (sS p s f g ε t) ^ (2 / p)
private noncomputable def sP1 (p : ℝ) (s : Finset ℕ) (f g : ℕ → ℂ) (ε t : ℝ) : ℝ :=
  (2 / p) * (sS p s f g ε t) ^ (2 / p - 1) * sS1 p s f g ε t
private noncomputable def sP2 (p : ℝ) (s : Finset ℕ) (f g : ℕ → ℂ) (ε t : ℝ) : ℝ :=
  (2 / p) * (sS p s f g ε t) ^ (2 / p - 2) *
    ((2 / p - 1) * (sS1 p s f g ε t) ^ 2 + sS p s f g ε t * sS2 p s f g ε t)

private lemma sP2_eq_add {p : ℝ} (s : Finset ℕ) (f g : ℕ → ℂ) {ε t : ℝ}
    (hS : 0 < sS p s f g ε t) : sP2 p s f g ε t =
      (2 / p) * (sS p s f g ε t) ^ (2 / p - 2) * ((2 / p - 1) * (sS1 p s f g ε t) ^ 2) +
      (2 / p) * (sS p s f g ε t) ^ (2 / p - 1) * sS2 p s f g ε t := by
  have hpow : (sS p s f g ε t) ^ (2 / p - 2) * sS p s f g ε t = (sS p s f g ε t) ^ (2 / p - 1) := by
    rw [← Real.rpow_add_one hS.ne' (2 / p - 2)]; ring_nf
  dsimp [sP2]; rw [← hpow]; ring

private lemma sP_props {p ε : ℝ} (hε : 0 < ε) (s : Finset ℕ) (hs : s.Nonempty) (f g : ℕ → ℂ) :
    (∀ k t, 0 < uT f g ε k t) ∧ (∀ t, 0 < sS p s f g ε t) ∧
      (∀ k t, (vT f g k t) ^ 2 ≤ uT f g ε k t * ‖g k‖ ^ 2) ∧
      (∀ t, HasDerivAt (sP p s f g ε) (sP1 p s f g ε t) t) ∧
      (∀ t, HasDerivAt (sP1 p s f g ε) (sP2 p s f g ε t) t) := by
  have hu_pos (k : ℕ) (t : ℝ) : 0 < uT f g ε k t := by dsimp [uT]; positivity
  have hS_pos (t : ℝ) : 0 < sS p s f g ε t :=
    Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hu_pos k t) _) hs
  have hv_sq (k : ℕ) (t : ℝ) : (vT f g k t) ^ 2 ≤ uT f g ε k t * ‖g k‖ ^ 2 := by
    have hv_le : |vT f g k t| ≤ ‖f k + (t : ℂ) * g k‖ * ‖g k‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RingHomIsometric.norm_map])
    have h := sq_le_sq.mpr (hv_le.trans_eq (abs_of_nonneg (by positivity)).symm)
    dsimp [uT]; nlinarith [sq_nonneg ‖g k‖]
  have hu_d (k : ℕ) (t : ℝ) : HasDerivAt (uT f g ε k) (2 * vT f g k t) t :=
    (hasDerivAt_norm_sq_add_ofReal_mul (f k) (g k) t).add_const ε
  have hv_d (k : ℕ) (t : ℝ) : HasDerivAt (vT f g k) (‖g k‖ ^ 2) t := by
    let c0 : ℝ := (f k).re * (g k).re + (f k).im * (g k).im
    rw [show vT f g k = fun r : ℝ ↦ c0 + r * ‖g k‖ ^ 2 from funext fun r ↦ by
      simp only [vT, c0, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
        add_zero, Complex.sq_norm, Complex.normSq_apply]; ring]
    simpa using ((hasDerivAt_id t).mul_const (‖g k‖ ^ 2)).const_add c0
  have hS_d (t : ℝ) : HasDerivAt (sS p s f g ε) (sS1 p s f g ε t) t :=
    HasDerivAt.fun_sum fun k _ ↦ (HasDerivAt.comp t
      (Real.hasDerivAt_rpow_const (Or.inl (hu_pos k t).ne')) (hu_d k t)).congr_deriv (by ring)
  have hS'_d (t : ℝ) : HasDerivAt (sS1 p s f g ε) (sS2 p s f g ε t) t :=
    HasDerivAt.fun_sum fun k _ ↦ (((HasDerivAt.comp t
      (Real.hasDerivAt_rpow_const (p := p / 2 - 1) (Or.inl (hu_pos k t).ne'))
      (hu_d k t)).const_mul p).mul (hv_d k t)).congr_deriv (by
        dsimp only [Function.comp_def]; rw [show p / 2 - 1 - 1 = p / 2 - 2 by ring]; ring)
  have hΦ_d (t : ℝ) : HasDerivAt (sP p s f g ε) (sP1 p s f g ε t) t :=
    HasDerivAt.comp t (Real.hasDerivAt_rpow_const (Or.inl (hS_pos t).ne')) (hS_d t)
  have hΦ'_d (t : ℝ) : HasDerivAt (sP1 p s f g ε) (sP2 p s f g ε t) t :=
    (((HasDerivAt.comp t (Real.hasDerivAt_rpow_const (p := 2 / p - 1) (Or.inl (hS_pos t).ne'))
      (hS_d t)).const_mul (2 / p)).mul (hS'_d t)).congr_deriv (by
        dsimp only [Function.comp_def]
        rw [show 2 / p - 1 - 1 = 2 / p - 2 by ring, sP2_eq_add s f g (hS_pos t)]; ring)
  exact ⟨hu_pos, hS_pos, hv_sq, hΦ_d, hΦ'_d⟩

private lemma sS2_term_ident {p u g2 : ℝ} (hu : 0 < u) :
    p * (p - 2) * u ^ (p / 2 - 2) * (u * g2) + p * u ^ (p / 2 - 1) * g2 =
      p * (p - 1) * (u ^ (p / 2 - 1) * g2) := by
  have hu_pow : u ^ (p / 2 - 2) * u = u ^ (p / 2 - 1) := by
    rw [← Real.rpow_add_one hu.ne' (p / 2 - 2)]; ring_nf
  calc p * (p - 2) * u ^ (p / 2 - 2) * (u * g2) + p * u ^ (p / 2 - 1) * g2
      = p * (p - 2) * (u ^ (p / 2 - 2) * u) * g2 + p * u ^ (p / 2 - 1) * g2 := by ring
    _ = p * (p - 1) * (u ^ (p / 2 - 1) * g2) := by rw [hu_pow]; ring

private lemma pythagorean_two_limit {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {f g : seqLp p} (hf_ne : f ≠ 0) (hfg : NormedSpace.IsBirkhoffOrthogonal ℂ f g) :
    ((∀ s : Finset ℕ, s.Nonempty → ∀ ε : ℝ, 0 < ε → ∀ t : ℝ,
        sP2 p s f g ε t ≤ 2 * (p - 1) * (∑ k ∈ s, ‖(g : ℕ → ℂ) k‖ ^ p) ^ (2 / p)) →
      ‖f + g‖ ^ (2 : ℝ) ≤ ‖f‖ ^ (2 : ℝ) + (p - 1) * ‖g‖ ^ (2 : ℝ)) ∧
    ((∀ s : Finset ℕ, s.Nonempty → ∀ ε : ℝ, 0 < ε → ∀ t : ℝ,
        2 * (p - 1) * (∑ k ∈ s, ‖(g : ℕ → ℂ) k‖ ^ p) ^ (2 / p) ≤ sP2 p s f g ε t) →
      ‖f‖ ^ (2 : ℝ) + (p - 1) * ‖g‖ ^ (2 : ℝ) ≤ ‖f + g‖ ^ (2 : ℝ)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hsq_rpow (z : ℂ) : (‖z‖ ^ 2) ^ (p / 2) = ‖z‖ ^ p := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg z)]; ring_nf
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_eps (s : Finset ℕ) (hs_pos : 0 < ∑ k ∈ s, ‖(f : ℕ → ℂ) k‖ ^ p) :
      Tendsto (fun m : ℕ ↦ sP p s f g (ε m) 1) atTop
          (𝓝 ((∑ k ∈ s, ‖f k + g k‖ ^ p) ^ (2 / p))) ∧
        Tendsto (fun m : ℕ ↦ sP p s f g (ε m) 0 + sP1 p s f g (ε m) 0 +
            (p - 1) * (∑ k ∈ s, ‖g k‖ ^ p) ^ (2 / p)) atTop
          (𝓝 ((∑ k ∈ s, ‖f k‖ ^ p) ^ (2 / p) +
            2 * (∑ k ∈ s, ‖f k‖ ^ p) ^ (2 / p - 1) * ∑ k ∈ s, (birkhoffTerm p (f k) (g k)).re +
            (p - 1) * (∑ k ∈ s, ‖g k‖ ^ p) ^ (2 / p))) := by
    let f0 : ℕ → ℂ := f; let g0 : ℕ → ℂ := g
    have hSt (t : ℝ) : Tendsto (fun m ↦ sS p s f0 g0 (ε m) t) atTop
        (𝓝 (∑ k ∈ s, ‖f0 k + (t : ℂ) * g0 k‖ ^ p)) := by
      have h := tendsto_finsetSum s fun k _ ↦ ((tendsto_const_nhds
        (x := ‖f0 k + (t : ℂ) * g0 k‖ ^ 2)).add hε_lim).rpow_const
        (Or.inr (div_nonneg hp_pos.le zero_le_two))
      simpa [sS, uT, hsq_rpow] using h
    have hS1 : Tendsto (fun m ↦ sS p s f0 g0 (ε m) 1) atTop (𝓝 (∑ k ∈ s, ‖f0 k + g0 k‖ ^ p)) := by
      simpa using hSt 1
    have hS0 : Tendsto (fun m ↦ sS p s f0 g0 (ε m) 0) atTop (𝓝 (∑ k ∈ s, ‖f0 k‖ ^ p)) := by
      simpa using hSt 0
    have hS'0 : Tendsto (fun m ↦ sS1 p s f0 g0 (ε m) 0) atTop
        (𝓝 (∑ k ∈ s, p * (birkhoffTerm p (f0 k) (g0 k)).re)) := tendsto_finsetSum s fun k _ ↦ by
      rcases eq_or_ne (f0 k) 0 with hfk | hfk; · simp [uT, vT, hfk]
      have hfk_sq : ‖f0 k‖ ^ 2 + 0 ≠ 0 := by
        rw [add_zero]; exact (sq_pos_of_pos (norm_pos_iff.mpr hfk)).ne'
      have hterm : Tendsto (fun m ↦ p * (uT f0 g0 (ε m) k 0) ^ (p / 2 - 1) * vT f0 g0 k 0) atTop
          (𝓝 (p * (‖f0 k‖ ^ 2 + 0) ^ (p / 2 - 1) * (starRingEnd ℂ (f0 k) * g0 k).re)) := by
        simpa [uT, vT] using ((((tendsto_const_nhds (x := ‖f0 k‖ ^ 2)).add hε_lim).rpow_const
          (p := p / 2 - 1) (Or.inl hfk_sq)).const_mul p).mul_const (starRingEnd ℂ (f0 k) * g0 k).re
      rwa [show p * (‖f0 k‖ ^ 2 + 0) ^ (p / 2 - 1) * (starRingEnd ℂ (f0 k) * g0 k).re =
          p * (birkhoffTerm p (f0 k) (g0 k)).re by
        rw [add_zero, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
          show ((2 : ℕ) : ℝ) * (p / 2 - 1) = p - 2 by push_cast; ring,
          birkhoffTerm_def, ite_eq_right_iff.mpr (absurd · hfk)]
        simp only [mul_assoc, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]] at hterm
    have hL'0 : Tendsto (fun m ↦ sP1 p s f0 g0 (ε m) 0) atTop
        (𝓝 (2 * (∑ k ∈ s, ‖f0 k‖ ^ p) ^ (2 / p - 1) *
          ∑ k ∈ s, (birkhoffTerm p (f0 k) (g0 k)).re)) :=
      (show (2 / p) * (∑ k ∈ s, ‖f0 k‖ ^ p) ^ (2 / p - 1) *
          (∑ k ∈ s, p * (birkhoffTerm p (f0 k) (g0 k)).re) =
          2 * (∑ k ∈ s, ‖f0 k‖ ^ p) ^ (2 / p - 1) *
            ∑ k ∈ s, (birkhoffTerm p (f0 k) (g0 k)).re by
        rw [← Finset.mul_sum]; field_simp [hp_pos.ne']) ▸
        (((hS0.rpow_const (p := 2 / p - 1) (Or.inl hs_pos.ne')).const_mul (2 / p)).mul hS'0)
    exact ⟨hS1.rpow_const (Or.inr (by positivity)),
      ((hS0.rpow_const (Or.inr (by positivity))).add hL'0).add tendsto_const_nhds⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, f k₀ ≠ 0 := by by_contra! h; exact hf_ne (lp.ext (funext h))
  have hev : ∀ᶠ s : Finset ℕ in atTop, s.Nonempty ∧ 0 < ∑ k ∈ s, ‖f k‖ ^ p := by
    filter_upwards [Filter.eventually_atTop.mpr
      ⟨{k₀}, fun s hs ↦ hs (Finset.mem_singleton_self k₀)⟩] with s hks
    exact ⟨⟨k₀, hks⟩, lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.mpr hk₀) p)
      (Finset.single_le_sum (fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hks)⟩
  have hasSum_atTop {h : ℕ → ℝ} {a : ℝ} (hh : HasSum h a) :
      Tendsto (fun s : Finset ℕ ↦ ∑ k ∈ s, h k) atTop (𝓝 a) := by
    rwa [HasSum, SummationFilter.unconditional_filter] at hh
  have h_rpow2 (w : seqLp p) :
      Tendsto (fun s : Finset ℕ ↦ (∑ k ∈ s, ‖w k‖ ^ p) ^ (2 / p)) atTop (𝓝 (‖w‖ ^ (2 : ℝ))) := by
    have hr := (hasSum_atTop ((norm_rpow_eq_tsum_of_one_lt hp w).symm ▸
      (summable_norm_rpow_of_one_lt hp w).hasSum)).rpow_const (p := 2 / p) (Or.inr (by positivity))
    rwa [← Real.rpow_mul (lp.norm_nonneg' w), mul_div_cancel₀ 2 hp_pos.ne'] at hr
  have hf_sum := hasSum_atTop
    ((norm_rpow_eq_tsum_of_one_lt hp f).symm ▸ (summable_norm_rpow_of_one_lt hp f).hasSum)
  have hf_pos : 0 < ‖f‖ ^ p := Real.rpow_pos_of_pos
    (lt_of_le_of_ne (lp.norm_nonneg' f) (Ne.symm (lp.norm_eq_zero_iff.not.mpr hf_ne))) p
  have hb_sum : Tendsto (fun s : Finset ℕ ↦ ∑ k ∈ s, (birkhoffTerm p (f k) (g k)).re)
      atTop (𝓝 0) := by
    have htsum0 : (∑' k : ℕ, (birkhoffTerm p (f k) (g k)).re) = 0 := by
      rw [← Complex.re_tsum (summable_birkhoffTerm hp f g),
        (isBirkhoffOrthogonal_lp_iff_tsum_birkhoffTerm_eq_zero hp).mp hfg, Complex.zero_re]
    exact hasSum_atTop (htsum0 ▸ (Complex.reCLM.summable (summable_birkhoffTerm hp f g)).hasSum)
  have hr_lim : Tendsto (fun s : Finset ℕ ↦ (∑ k ∈ s, ‖f k‖ ^ p) ^ (2 / p) +
      2 * (∑ k ∈ s, ‖f k‖ ^ p) ^ (2 / p - 1) * ∑ k ∈ s, (birkhoffTerm p (f k) (g k)).re +
      (p - 1) * (∑ k ∈ s, ‖g k‖ ^ p) ^ (2 / p)) atTop
      (𝓝 (‖f‖ ^ (2 : ℝ) + (p - 1) * ‖g‖ ^ (2 : ℝ))) := by
    have hmid : Tendsto (fun s : Finset ℕ ↦ 2 * (∑ k ∈ s, ‖f k‖ ^ p) ^ (2 / p - 1) *
        ∑ k ∈ s, (birkhoffTerm p (f k) (g k)).re) atTop (𝓝 0) := by simpa using
      (((hf_sum.rpow_const (p := 2 / p - 1) (Or.inl hf_pos.ne')).const_mul 2).mul hb_sum)
    simpa using ((h_rpow2 f).add hmid).add ((h_rpow2 g).const_mul (p - 1))
  constructor
  · intro hbound
    refine le_of_tendsto_of_tendsto (h_rpow2 (f + g)) hr_lim (hev.mono fun s ⟨hs_ne, hs_pos⟩ ↦ ?_)
    obtain ⟨hL1, hL0⟩ := h_eps s hs_pos
    refine le_of_tendsto_of_tendsto hL1 hL0 (Filter.Eventually.of_forall fun m ↦ ?_)
    obtain ⟨_, _, _, hΦ_d, hΦ'_d⟩ := sP_props (by positivity : 0 < ε m) s hs_ne f g
    linarith [second_deriv_upper_bound hΦ_d hΦ'_d (hbound s hs_ne _ (by positivity))]
  · intro hbound
    refine le_of_tendsto_of_tendsto hr_lim (h_rpow2 (f + g)) (hev.mono fun s ⟨hs_ne, hs_pos⟩ ↦ ?_)
    obtain ⟨hL1, hL0⟩ := h_eps s hs_pos
    refine le_of_tendsto_of_tendsto hL0 hL1 (Filter.Eventually.of_forall fun m ↦ ?_)
    obtain ⟨_, _, _, hΦ_d, hΦ'_d⟩ := sP_props (by positivity : 0 < ε m) s hs_ne f g
    linarith [second_deriv_lower_bound hΦ_d hΦ'_d (hbound s hs_ne _ (by positivity))]

private lemma upper_pythagorean_two {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ f g : seqLp p, NormedSpace.IsBirkhoffOrthogonal ℂ f g →
      ‖f + g‖ ^ (2 : ℝ) ≤ ‖f‖ ^ (2 : ℝ) + K * ‖g‖ ^ (2 : ℝ) := by
  rcases eq_or_lt_of_le hp2 with hp_eq | hp2
  · simpa [← hp_eq] using upper_pythagorean_self (hp_eq ▸ one_lt_two) hp_eq.symm.le
  · have hp1 : 1 < p := by linarith
    have hp_pos : 0 < p := zero_lt_one.trans hp1
    refine ⟨p - 1, sub_pos.mpr hp1, fun f g hfg ↦ ?_⟩
    rcases eq_or_ne f 0 with rfl | hf_ne
    · rw [zero_add, lp.norm_zero, Real.zero_rpow two_ne_zero, zero_add]
      exact le_mul_of_one_le_left (Real.rpow_nonneg (lp.norm_nonneg' g) 2) (by linarith)
    · refine (pythagorean_two_limit hp1 hf_ne hfg).1 fun s hs_ne ε hε t ↦ ?_
      let f0 : ℕ → ℂ := f; let g0 : ℕ → ℂ := g
      change sP2 p s f0 g0 ε t ≤ 2 * (p - 1) * (∑ k ∈ s, ‖g0 k‖ ^ p) ^ (2 / p)
      obtain ⟨hu_pos, hS_pos, hv_sq, _, _⟩ := sP_props hε s hs_ne f0 g0
      have hS''_le : sS2 p s f0 g0 ε t ≤
          p * (p - 1) * ∑ k ∈ s, (uT f0 g0 ε k t) ^ (p / 2 - 1) * ‖g0 k‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        have hp_p2 := mul_nonneg (mul_nonneg hp_pos.le (sub_nonneg.mpr hp2.le))
          (Real.rpow_nonneg (hu_pos k t).le (p / 2 - 2))
        linarith [mul_le_mul_of_nonneg_left (hv_sq k t) hp_p2,
          sS2_term_ident (p := p) (g2 := ‖g0 k‖ ^ 2) (hu_pos k t)]
      have hholder : ∑ k ∈ s, (uT f0 g0 ε k t) ^ (p / 2 - 1) * ‖g0 k‖ ^ 2 ≤
          (sS p s f0 g0 ε t) ^ (1 - 2 / p) * (∑ k ∈ s, ‖g0 k‖ ^ p) ^ (2 / p) := by
        have hpq_conj : (p / (p - 2)).HolderConjugate (p / 2) :=
          Real.holderConjugate_iff.mpr ⟨(one_lt_div (sub_pos.mpr hp2)).mpr (by linarith),
            by field_simp [hp_pos.ne', (sub_pos.mpr hp2).ne']; ring⟩
        have hh := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq_conj
          (f := fun k ↦ (uT f0 g0 ε k t) ^ (p / 2 - 1)) (g := fun k ↦ ‖g0 k‖ ^ 2)
          (fun k _ ↦ Real.rpow_nonneg (hu_pos k t).le _) (fun k _ ↦ sq_nonneg ‖g0 k‖)
        rwa [show (∑ k ∈ s, ((uT f0 g0 ε k t) ^ (p / 2 - 1)) ^ (p / (p - 2))) ^
              (1 / (p / (p - 2))) = (sS p s f0 g0 ε t) ^ (1 - 2 / p) by
            rw [show (∑ k ∈ s, ((uT f0 g0 ε k t) ^ (p / 2 - 1)) ^ (p / (p - 2))) = sS p s f0 g0 ε t
              from Finset.sum_congr rfl fun k _ ↦ by
                rw [← Real.rpow_mul (hu_pos k t).le]; congr 1; field_simp [(sub_pos.mpr hp2).ne']]
            congr 1; field_simp [hp_pos.ne'],
          show (∑ k ∈ s, (‖g0 k‖ ^ 2) ^ (p / 2)) ^ (1 / (p / 2)) = (∑ k ∈ s, ‖g0 k‖ ^ p) ^ (2 / p)
            by rw [show (∑ k ∈ s, (‖g0 k‖ ^ 2) ^ (p / 2)) = ∑ k ∈ s, ‖g0 k‖ ^ p from
              Finset.sum_congr rfl fun k _ ↦ by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; ring_nf,
              one_div_div]] at hh
      have hSt_pos := hS_pos t
      have h1_nonpos : (2 / p) * (sS p s f0 g0 ε t) ^ (2 / p - 2) *
          ((2 / p - 1) * (sS1 p s f0 g0 ε t) ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (by positivity) (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr ((div_le_one hp_pos).mpr hp2.le)) (sq_nonneg _))
      have hcancel : (sS p s f0 g0 ε t) ^ (2 / p - 1) * (sS p s f0 g0 ε t) ^ (1 - 2 / p) = 1 := by
        rw [← Real.rpow_add hSt_pos]; norm_num
      rw [sP2_eq_add s f0 g0 hSt_pos]; refine (add_le_of_nonpos_left h1_nonpos).trans ?_
      calc (2 / p) * (sS p s f0 g0 ε t) ^ (2 / p - 1) * sS2 p s f0 g0 ε t
          ≤ (2 / p) * (sS p s f0 g0 ε t) ^ (2 / p - 1) *
              (p * (p - 1) * ∑ k ∈ s, (uT f0 g0 ε k t) ^ (p / 2 - 1) * ‖g0 k‖ ^ 2) := by gcongr
        _ = 2 * (p - 1) * (sS p s f0 g0 ε t) ^ (2 / p - 1) *
              ∑ k ∈ s, (uT f0 g0 ε k t) ^ (p / 2 - 1) * ‖g0 k‖ ^ 2 := by field_simp [hp_pos.ne']
        _ ≤ 2 * (p - 1) * (sS p s f0 g0 ε t) ^ (2 / p - 1) *
              ((sS p s f0 g0 ε t) ^ (1 - 2 / p) * (∑ k ∈ s, ‖g0 k‖ ^ p) ^ (2 / p)) :=
              mul_le_mul_of_nonneg_left hholder (by positivity)
        _ = 2 * (p - 1) * (∑ k ∈ s, ‖g0 k‖ ^ p) ^ (2 / p) := by
              rw [← mul_assoc, mul_assoc (2 * (p - 1)), hcancel, mul_one]

private lemma lower_pythagorean_two {p : ℝ} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ f g : seqLp p, NormedSpace.IsBirkhoffOrthogonal ℂ f g →
      ‖f‖ ^ (2 : ℝ) + K * ‖g‖ ^ (2 : ℝ) ≤ ‖f + g‖ ^ (2 : ℝ) := by
  rcases eq_or_lt_of_le hp2 with hp_eq | hp2
  · simpa [hp_eq] using lower_pythagorean_self hp_eq.symm.le
  · have hp_pos : 0 < p := zero_lt_one.trans hp1
    refine ⟨p - 1, sub_pos.mpr hp1, fun f g hfg ↦ ?_⟩
    rcases eq_or_ne f 0 with rfl | hf_ne
    · rw [zero_add, lp.norm_zero, Real.zero_rpow two_ne_zero, zero_add]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (lp.norm_nonneg' g) 2) (by linarith)
    · refine (pythagorean_two_limit hp1 hf_ne hfg).2 fun s hs_ne ε hε t ↦ ?_
      let f0 : ℕ → ℂ := f; let g0 : ℕ → ℂ := g
      change 2 * (p - 1) * (∑ k ∈ s, ‖g0 k‖ ^ p) ^ (2 / p) ≤ sP2 p s f0 g0 ε t
      obtain ⟨hu_pos, hS_pos, hv_sq, _, _⟩ := sP_props hε s hs_ne f0 g0
      have hS''_ge : p * (p - 1) * ∑ k ∈ s, (uT f0 g0 ε k t) ^ (p / 2 - 1) * ‖g0 k‖ ^ 2 ≤
          sS2 p s f0 g0 ε t := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        have hp_p2 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp_pos.le
          (sub_nonpos.mpr hp2.le)) (Real.rpow_nonneg (hu_pos k t).le (p / 2 - 2))
        linarith [mul_le_mul_of_nonpos_left (hv_sq k t) hp_p2,
          sS2_term_ident (p := p) (g2 := ‖g0 k‖ ^ 2) (hu_pos k t)]
      let T : ℝ := ∑ k ∈ s, (uT f0 g0 ε k t) ^ (p / 2 - 1) * ‖g0 k‖ ^ 2
      have hT_nn : 0 ≤ T := Finset.sum_nonneg fun k _ ↦
        mul_nonneg (Real.rpow_nonneg (hu_pos k t).le _) (sq_nonneg _)
      have hrev_holder :
          (∑ k ∈ s, ‖g0 k‖ ^ p) ^ (2 / p) ≤ (sS p s f0 g0 ε t) ^ (2 / p - 1) * T := by
        have hpq_conj : ((2 : ℝ) / p).HolderConjugate ((2 : ℝ) / (2 - p)) :=
          Real.holderConjugate_iff.mpr ⟨(one_lt_div hp_pos).mpr hp2,
            by field_simp [hp_pos.ne', (sub_pos.mpr hp2).ne']; ring⟩
        let A : ℕ → ℝ := fun k ↦ ((uT f0 g0 ε k t) ^ (p / 2 - 1) * ‖g0 k‖ ^ 2) ^ (p / 2)
        let B : ℕ → ℝ := fun k ↦ ((uT f0 g0 ε k t) ^ (p / 2)) ^ ((2 - p) / 2)
        have hh := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq_conj (f := A) (g := B)
          (fun k _ ↦
            Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hu_pos k t).le _) (sq_nonneg _)) _)
          (fun k _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (hu_pos k t).le _) _)
        rw [show ∑ k ∈ s, A k * B k = ∑ k ∈ s, ‖g0 k‖ ^ p from Finset.sum_congr rfl fun k _ ↦ by
            dsimp [A, B]; rw [Real.mul_rpow (Real.rpow_nonneg (hu_pos k t).le _) (sq_nonneg _),
              ← Real.rpow_mul (hu_pos k t).le, ← Real.rpow_mul (hu_pos k t).le,
              ← Real.rpow_natCast ‖g0 k‖ 2, ← Real.rpow_mul (norm_nonneg _),
              show ‖g0 k‖ ^ (((2 : ℕ) : ℝ) * (p / 2)) = ‖g0 k‖ ^ p by congr 1; push_cast; ring,
              mul_right_comm, ← Real.rpow_add (hu_pos k t),
              show (p / 2 - 1) * (p / 2) + p / 2 * ((2 - p) / 2) = 0 by ring,
              Real.rpow_zero, one_mul],
          show ∑ k ∈ s, A k ^ ((2 : ℝ) / p) = T from Finset.sum_congr rfl fun k _ ↦ by
            dsimp [A]
            rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (hu_pos k t).le _) (sq_nonneg _)),
              show p / 2 * (2 / p) = 1 by field_simp [hp_pos.ne'], Real.rpow_one],
          show ∑ k ∈ s, B k ^ ((2 : ℝ) / (2 - p)) = sS p s f0 g0 ε t from
            Finset.sum_congr rfl fun k _ ↦ by
              dsimp [B]; rw [← Real.rpow_mul (Real.rpow_nonneg (hu_pos k t).le _),
                show (2 - p) / 2 * (2 / (2 - p)) = 1 by field_simp [(sub_pos.mpr hp2).ne'],
                Real.rpow_one], one_div_div, one_div_div] at hh
        have hrpow := Real.rpow_le_rpow
          (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hh
          (div_nonneg zero_le_two hp_pos.le)
        rw [Real.mul_rpow (Real.rpow_nonneg hT_nn _) (Real.rpow_nonneg (hS_pos t).le _),
          ← Real.rpow_mul hT_nn, ← Real.rpow_mul (hS_pos t).le,
          show p / 2 * (2 / p) = 1 by field_simp [hp_pos.ne'], Real.rpow_one,
          show (2 - p) / 2 * (2 / p) = 2 / p - 1 by field_simp [hp_pos.ne'], mul_comm] at hrpow
        exact hrpow
      have hSt_pos := hS_pos t
      have h1_nn : 0 ≤ (2 / p) * (sS p s f0 g0 ε t) ^ (2 / p - 2) *
          ((2 / p - 1) * (sS1 p s f0 g0 ε t) ^ 2) := mul_nonneg (by positivity)
        (mul_nonneg (sub_nonneg.mpr ((one_le_div hp_pos).mpr hp2.le)) (sq_nonneg _))
      rw [sP2_eq_add s f0 g0 hSt_pos]; refine (le_add_of_nonneg_left h1_nn).trans' ?_
      calc 2 * (p - 1) * (∑ k ∈ s, ‖g0 k‖ ^ p) ^ (2 / p)
          ≤ 2 * (p - 1) * ((sS p s f0 g0 ε t) ^ (2 / p - 1) * T) :=
            mul_le_mul_of_nonneg_left hrev_holder (by positivity)
        _ = (2 / p) * (sS p s f0 g0 ε t) ^ (2 / p - 1) * (p * (p - 1) * T) := by
            field_simp [hp_pos.ne']
        _ ≤ (2 / p) * (sS p s f0 g0 ε t) ^ (2 / p - 1) * sS2 p s f0 g0 ε t := by gcongr

/-- **Cheng--Ross lower $r$-Pythagorean inequality on $\ell^p(\mathbb{N}, \mathbb{C})$**:
for $1 < p < \infty$ and $1 < r < \infty$ satisfying either $p \le 2 \le r$ or $2 \le p \le r$,
there exists $K > 0$ with $\|f\|_p^r + K \|g\|_p^r \le \|f + g\|_p^r$ whenever $f \perp_p g$. -/
theorem exists_lower_pythagorean_lp {p r : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (hr : 1 < r) (hpr : (p ≤ 2 ∧ 2 ≤ r) ∨ (2 ≤ p ∧ p ≤ r)) :
    ∃ K : ℝ, 0 < K ∧ ∀ f g : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p),
      NormedSpace.IsBirkhoffOrthogonal ℂ f g → ‖f‖ ^ r + K * ‖g‖ ^ r ≤ ‖f + g‖ ^ r := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  rcases hpr with ⟨hp2, h2r⟩ | ⟨hp2, hpr⟩
  · obtain ⟨K, hK, hbase⟩ := lower_pythagorean_two hp hp2
    exact ⟨K ^ (r / 2), Real.rpow_pos_of_pos hK _, fun f g hfg ↦
      rpow_lower_of_le hr_pos zero_lt_two h2r hK (lp.norm_nonneg' f) (lp.norm_nonneg' g)
        (lp.norm_nonneg' (f + g)) (hbase f g hfg)⟩
  · obtain ⟨K, hK, hbase⟩ := lower_pythagorean_self hp2
    exact ⟨K ^ (r / p), Real.rpow_pos_of_pos hK _, fun f g hfg ↦
      rpow_lower_of_le hr_pos (zero_lt_one.trans hp) hpr hK (lp.norm_nonneg' f)
        (lp.norm_nonneg' g) (lp.norm_nonneg' (f + g)) (hbase f g hfg)⟩

/-- **Cheng--Ross upper $r$-Pythagorean inequality on $\ell^p(\mathbb{N}, \mathbb{C})$**:
for $1 < p < \infty$ and $1 < r < \infty$ satisfying either $r \le p \le 2$ or $r \le 2 \le p$,
there exists $K > 0$ with $\|f + g\|_p^r \le \|f\|_p^r + K \|g\|_p^r$ whenever $f \perp_p g$. -/
theorem exists_upper_pythagorean_lp {p r : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (hr : 1 < r) (hpr : (r ≤ p ∧ p ≤ 2) ∨ (r ≤ 2 ∧ 2 ≤ p)) :
    ∃ K : ℝ, 0 < K ∧ ∀ f g : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p),
      NormedSpace.IsBirkhoffOrthogonal ℂ f g → ‖f + g‖ ^ r ≤ ‖f‖ ^ r + K * ‖g‖ ^ r := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  rcases hpr with ⟨hrp, hp2⟩ | ⟨hr2, hp2⟩
  · obtain ⟨K, hK, hbase⟩ := upper_pythagorean_self hp hp2
    exact ⟨K ^ (r / p), Real.rpow_pos_of_pos hK _, fun f g hfg ↦
      rpow_upper_of_le hr_pos hrp hK (lp.norm_nonneg' f) (lp.norm_nonneg' g)
        (lp.norm_nonneg' (f + g)) (hbase f g hfg)⟩
  · obtain ⟨K, hK, hbase⟩ := upper_pythagorean_two hp2
    exact ⟨K ^ (r / 2), Real.rpow_pos_of_pos hK _, fun f g hfg ↦
      rpow_upper_of_le hr_pos hr2 hK (lp.norm_nonneg' f) (lp.norm_nonneg' g)
        (lp.norm_nonneg' (f + g)) (hbase f g hfg)⟩

/-! ### $\ell^p_A$ Pythagorean Inequalities and Unique Nearest-Point Projections -/

namespace LpAnalytic
section PythagoreanAndProjection

/-- **Cheng--Ross lower $r$-Pythagorean inequality on $\ell^p_A$**: if $1 < p \le 2 \le r <
\infty$ or $2 \le p \le r < \infty$, there exists
$K > 0$ with $\|f\|_p^r + K \|g\|_p^r \le \|f + g\|_p^r$ whenever $f \perp_p g$ in $\ell^p_A$. -/
theorem exists_lower_pythagorean {p r : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (hr : 1 < r) (hpr : (p ≤ 2 ∧ 2 ≤ r) ∨ (2 ≤ p ∧ p ≤ r)) :
    ∃ K : ℝ, 0 < K ∧ ∀ f g : LpAnalytic p,
      NormedSpace.IsBirkhoffOrthogonal ℂ f g → ‖f‖ ^ r + K * ‖g‖ ^ r ≤ ‖f + g‖ ^ r := by
  obtain ⟨K, hK, hlp⟩ := exists_lower_pythagorean_lp hp hr hpr
  refine ⟨K, hK, fun f g hfg ↦ ?_⟩
  have h := hlp (coeffEquiv p f) (coeffEquiv p g) ((coeffEquiv p).isBirkhoffOrthogonal_iff.mpr hfg)
  rwa [← map_add, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map] at h

/-- **Cheng--Ross upper $r$-Pythagorean inequality on $\ell^p_A$**:
if $1 < r \le p \le 2$ or $1 < r \le 2 \le p < \infty$, there exists $K > 0$ such that
$\|f + g\|_p^r \le \|f\|_p^r + K \|g\|_p^r$ whenever $f \perp_p g$ in $\ell^p_A$. -/
theorem exists_upper_pythagorean {p r : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (hr : 1 < r) (hpr : (r ≤ p ∧ p ≤ 2) ∨ (r ≤ 2 ∧ 2 ≤ p)) :
    ∃ K : ℝ, 0 < K ∧ ∀ f g : LpAnalytic p,
      NormedSpace.IsBirkhoffOrthogonal ℂ f g → ‖f + g‖ ^ r ≤ ‖f‖ ^ r + K * ‖g‖ ^ r := by
  obtain ⟨K, hK, hlp⟩ := exists_upper_pythagorean_lp hp hr hpr
  refine ⟨K, hK, fun f g hfg ↦ ?_⟩
  have h := hlp (coeffEquiv p f) (coeffEquiv p g) ((coeffEquiv p).isBirkhoffOrthogonal_iff.mpr hfg)
  rwa [← map_add, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map] at h

/-- At $p = 2$, Birkhoff--James orthogonality in $\ell^2_A = H^2(\mathbb{D})$ satisfies the exact
Hilbert-space Pythagorean identity $\|f + g\|_2^2 = \|f\|_2^2 + \|g\|_2^2$ ($r = 2$, $K = 1$). -/
theorem pythagorean_two_eq {f g : LpAnalytic 2} (hfg : NormedSpace.IsBirkhoffOrthogonal ℂ f g) :
    ‖f + g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  have hb0 := (isBirkhoffOrthogonal_iff_tsum_eq_zero one_lt_two).mp hfg
  have hbt : Summable (fun k : ℕ ↦ birkhoffTerm 2 (f.coeff k) (g.coeff k)) := by
    simpa only [toLp_apply] using summable_birkhoffTerm (p := 2) one_lt_two f.toLp g.toLp
  have hre0 : (∑' k : ℕ, (birkhoffTerm 2 (f.coeff k) (g.coeff k)).re) = 0 := by
    rw [← Complex.re_tsum hbt, hb0, Complex.zero_re]
  have hterm (a b : ℂ) : ‖a + b‖ ^ (2 : ℝ) =
      ‖a‖ ^ (2 : ℝ) + 2 * (birkhoffTerm 2 a b).re + ‖b‖ ^ (2 : ℝ) := by
    simp only [Real.rpow_two, Complex.sq_norm, Complex.normSq_apply]
    rcases eq_or_ne a 0 with rfl | ha; · simp
    rw [birkhoffTerm_def, ite_eq_right_iff.mpr (absurd · ha), sub_self, Real.rpow_zero,
      ofReal_one, one_mul]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hsf : Summable (fun k : ℕ ↦ ‖f.coeff k‖ ^ (2 : ℝ)) := f.summable_norm_coeff_rpow
  have hsg : Summable (fun k : ℕ ↦ ‖g.coeff k‖ ^ (2 : ℝ)) := g.summable_norm_coeff_rpow
  have hsb : Summable (fun k : ℕ ↦ 2 * (birkhoffTerm 2 (f.coeff k) (g.coeff k)).re) :=
    (Complex.reCLM.summable hbt).mul_left 2
  rw [← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_two, (f + g).norm_rpow_eq_tsum,
    f.norm_rpow_eq_tsum, g.norm_rpow_eq_tsum]
  calc ∑' k : ℕ, ‖(f + g).coeff k‖ ^ (2 : ℝ)
      = ∑' k : ℕ, (‖f.coeff k‖ ^ (2 : ℝ) + 2 * (birkhoffTerm 2 (f.coeff k) (g.coeff k)).re +
          ‖g.coeff k‖ ^ (2 : ℝ)) := tsum_congr fun k ↦ by rw [coeff_add, hterm]
    _ = (∑' k : ℕ, ‖f.coeff k‖ ^ (2 : ℝ)) +
          2 * (∑' k : ℕ, (birkhoffTerm 2 (f.coeff k) (g.coeff k)).re) +
          (∑' k : ℕ, ‖g.coeff k‖ ^ (2 : ℝ)) := by
        rw [(hsf.add hsb).tsum_add hsg, hsf.tsum_add hsb, tsum_mul_left]
    _ = (∑' k : ℕ, ‖f.coeff k‖ ^ (2 : ℝ)) + (∑' k : ℕ, ‖g.coeff k‖ ^ (2 : ℝ)) := by
        rw [hre0, mul_zero, add_zero]

/-- **Unique minimum-norm element in a nonempty closed convex subset of $\ell^p_A$**
($1 < p < \infty$): every nonempty closed convex set $C \subseteq \ell^p_A$ has a unique element
attaining $\inf_{g \in C} \|g\|_p$. -/
theorem existsUnique_norm_eq_sInf_of_isClosed_convex {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {C : Set (LpAnalytic p)} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) :
    ∃! f₀ : LpAnalytic p, f₀ ∈ C ∧ ∀ g ∈ C, ‖f₀‖ ≤ ‖g‖ := by
  let d : ℝ := sInf (norm '' C)
  have hbdd : BddBelow (norm '' C) := ⟨0, fun _ ⟨g, _, hg⟩ ↦ hg ▸ norm_nonneg g⟩
  have hd_le : ∀ g ∈ C, d ≤ ‖g‖ := fun g hg ↦ csInf_le hbdd ⟨g, hg, rfl⟩
  have hd_nn : 0 ≤ d := Real.sInf_nonneg fun _ ⟨g, _, hg⟩ ↦ hg ▸ norm_nonneg g
  have hmid_ge : ∀ g₁ ∈ C, ∀ g₂ ∈ C, 2 * d ≤ ‖g₁ + g₂‖ := fun g₁ hg₁ g₂ hg₂ ↦ by
    have hm := hd_le _ (hC_conv hg₁ hg₂ (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num))
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by positivity)] at hm; linarith
  have : UniformConvexSpace (LpAnalytic p) := uniformConvexSpace (p := p) hp
  have hseq_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  rcases hd_nn.eq_or_lt with hd0 | hd_pos
  · choose u huC hu_lt using fun n : ℕ ↦
      let ⟨_, ⟨u, huC, rfl⟩, hlt⟩ := (csInf_lt_iff hbdd (hC_ne.image norm)).mp
        (by rw [← hd0]; positivity : d < ((n : ℝ) + 1)⁻¹)
      (⟨u, huC, hlt⟩ : ∃ u ∈ C, ‖u‖ < ((n : ℝ) + 1)⁻¹)
    have hu_lim : Tendsto u atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ by simp) (fun n ↦ by simpa using (hu_lt n).le) hseq_tendsto
    have h0C : (0 : LpAnalytic p) ∈ C := hC_closed.mem_of_tendsto hu_lim (Eventually.of_forall huC)
    exact ⟨0, ⟨h0C, fun _ _ ↦ by simp⟩, fun _ ⟨_, hf₁⟩ ↦
      norm_le_zero_iff.mp ((hf₁ 0 h0C).trans_eq norm_zero)⟩
  · choose u huC hu_lt using fun n : ℕ ↦
      let ⟨_, ⟨u, huC, rfl⟩, hlt⟩ := (csInf_lt_iff hbdd (hC_ne.image norm)).mp
        (lt_add_of_pos_right d (by positivity : 0 < ((n : ℝ) + 1)⁻¹))
      (⟨u, huC, hlt⟩ : ∃ u ∈ C, ‖u‖ < d + ((n : ℝ) + 1)⁻¹)
    have hcauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨δ, hδ, hball⟩ := exists_forall_closed_ball_dist_add_le_two_sub
        (E := LpAnalytic p) (ε := ε / (2 * d)) (by positivity)
      let δ' : ℝ := min δ 1
      have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
      have hδ'_le : δ' ≤ 1 := min_le_right δ 1
      let η : ℝ := d * δ' / 4
      have hη_pos : 0 < η := by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt η⁻¹
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hinv (k : ℕ) (hk : N ≤ k) : ((k : ℝ) + 1)⁻¹ ≤ η :=
        (inv_anti₀ (inv_pos.mpr hη_pos) ((lt_of_lt_of_le hN (Nat.cast_le.mpr hk)).trans
          (lt_add_one (k : ℝ))).le).trans_eq (inv_inv η)
      have hm_lt : ‖u m‖ < d + η := (hu_lt m).trans_le (add_le_add_right (hinv m hm) d)
      have hn_lt : ‖u n‖ < d + η := (hu_lt n).trans_le (add_le_add_right (hinv n hn) d)
      let s : ℝ := (d + η)⁻¹
      have hs_pos : 0 < s := inv_pos.mpr (by positivity)
      have hx_le : ‖s • u m‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        exact (inv_mul_le_iff₀' (by positivity)).mpr (by linarith)
      have hy_le : ‖s • u n‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        exact (inv_mul_le_iff₀' (by positivity)).mpr (by linarith)
      have hsum_gt : 2 - δ < ‖s • u m + s • u n‖ := by
        rw [← smul_add, norm_smul, Real.norm_of_nonneg hs_pos.le]
        have h1 : 2 - δ ≤ 2 - δ' := sub_le_sub_left (min_le_left δ 1) 2
        have h2 : (2 - δ') * (d + η) < 2 * d := by dsimp [η]; nlinarith [sq_nonneg δ']
        exact h1.trans_lt ((lt_inv_mul_iff₀' (by positivity)).mpr
          (h2.trans_le (hmid_ge _ (huC m) _ (huC n))))
      have hdiff_lt : ‖s • u m - s • u n‖ < ε / (2 * d) := by
        by_contra! hge; exact (hball hx_le hy_le hge).not_gt hsum_gt
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs_pos.le,
        inv_mul_lt_iff₀' (by positivity)] at hdiff_lt
      rw [dist_eq_norm]
      calc ‖u m - u n‖ < ε / (2 * d) * (d + η) := hdiff_lt
        _ ≤ ε / (2 * d) * (2 * d) := mul_le_mul_of_nonneg_left (by dsimp [η]; nlinarith)
            (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    obtain ⟨f₀, hf₀_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hf₀C : f₀ ∈ C := hC_closed.mem_of_tendsto hf₀_lim (Eventually.of_forall huC)
    have hf₀_norm : ‖f₀‖ = d := le_antisymm
      (le_of_tendsto_of_tendsto ((continuous_norm.tendsto f₀).comp hf₀_lim)
        (by simpa using (tendsto_const_nhds (x := d)).add hseq_tendsto)
        (Eventually.of_forall fun n ↦ (hu_lt n).le))
      (hd_le f₀ hf₀C)
    refine ⟨f₀, ⟨hf₀C, fun g hg ↦ hf₀_norm.trans_le (hd_le g hg)⟩, fun f₁ ⟨hf₁C, hf₁_min⟩ ↦ ?_⟩
    have hf₁_norm : ‖f₁‖ = d := le_antisymm ((hf₁_min f₀ hf₀C).trans_eq hf₀_norm) (hd_le f₁ hf₁C)
    by_contra hne
    have hdiff_pos : 0 < ‖d⁻¹ • f₁ - d⁻¹ • f₀‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)]
      exact mul_pos (inv_pos.mpr hd_pos) (norm_sub_pos_iff.mpr hne)
    obtain ⟨δ, hδ, hball⟩ :=
      exists_forall_closed_ball_dist_add_le_two_sub (E := LpAnalytic p) hdiff_pos
    have hx1 : ‖d⁻¹ • f₁‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), hf₁_norm,
        inv_mul_cancel₀ hd_pos.ne']
    have hx0 : ‖d⁻¹ • f₀‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), hf₀_norm,
        inv_mul_cancel₀ hd_pos.ne']
    have hle2 := hball hx1 hx0 le_rfl
    have hge2 : 2 ≤ ‖d⁻¹ • f₁ + d⁻¹ • f₀‖ := by
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
        le_inv_mul_iff₀' hd_pos]
      exact hmid_ge f₁ hf₁C f₀ hf₀C
    linarith

/-- **Unique metric projection onto a closed subspace of $\ell^p_A$** ($1 < p < \infty$):
for every closed submodule $M \le \ell^p_A$ and $x \in \ell^p_A$, there is a unique $m_0 \in M$
minimizing $\|x - m\|_p$ over $m \in M$. -/
theorem existsUnique_metricProjection_submodule {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {M : Submodule ℂ (LpAnalytic p)} (hM : IsClosed (M : Set (LpAnalytic p)))
    (x : LpAnalytic p) :
    ∃! m₀ : LpAnalytic p, m₀ ∈ M ∧ ∀ m ∈ M, ‖x - m₀‖ ≤ ‖x - m‖ := by
  let C : Set (LpAnalytic p) := {y : LpAnalytic p | x - y ∈ M}
  have hC_ne : C.Nonempty := ⟨x, by simp [C]⟩
  have hC_closed : IsClosed C := hM.preimage (continuous_const.sub continuous_id)
  have hC_conv : Convex ℝ C := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
    change x - (a • y₁ + b • y₂) ∈ M
    have heq : x - (a • y₁ + b • y₂) = (a : ℂ) • (x - y₁) + (b : ℂ) • (x - y₂) := by
      ext z; simp only [sub_apply, add_apply, real_smul_apply, smul_apply]
      calc x z - (↑a * y₁ z + ↑b * y₂ z)
          = (↑(a + b) : ℂ) * x z - (↑a * y₁ z + ↑b * y₂ z) := by rw [hab, ofReal_one, one_mul]
        _ = ↑a * (x z - y₁ z) + ↑b * (x z - y₂ z) := by push_cast; ring
    rw [heq]; exact M.add_mem (M.smul_mem _ hy₁) (M.smul_mem _ hy₂)
  obtain ⟨r₀, ⟨hr₀C, hr₀_min⟩, hr₀_uniq⟩ :=
    existsUnique_norm_eq_sInf_of_isClosed_convex hp hC_ne hC_closed hC_conv
  refine ⟨x - r₀, ⟨hr₀C, fun m hm ↦ ?_⟩, fun m₁ ⟨hm₁M, hm₁_min⟩ ↦ ?_⟩
  · rw [sub_sub_cancel]; exact hr₀_min (x - m) (by simpa [C] using hm)
  · have h := hr₀_uniq (x - m₁) ⟨by simpa [C] using hm₁M, fun y hy ↦ by
      simpa [sub_sub_cancel] using hm₁_min (x - y) hy⟩
    exact (sub_eq_iff_eq_add.mp h).symm ▸ by abel

/-- Characterization of the metric projection onto a subspace $M \le \ell^p_A$ via Birkhoff--James
orthogonality: for $m_0 \in M$, $\|x - m_0\|_p \le \|x - m\|_p$ for all $m \in M$ if and only if
$(x - m_0) \perp_p m$ for all $m \in M$. -/
theorem metricProjection_iff_forall_isBirkhoffOrthogonal {p : ℝ} [Fact (1 ≤ p)]
    {M : Submodule ℂ (LpAnalytic p)} {x m₀ : LpAnalytic p} (hm₀ : m₀ ∈ M) :
    (∀ m ∈ M, ‖x - m₀‖ ≤ ‖x - m‖) ↔
      ∀ m ∈ M, NormedSpace.IsBirkhoffOrthogonal ℂ (x - m₀) m := by
  rw [forall_isBirkhoffOrthogonal_submodule_iff]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · have h1 := h (m₀ - m) (M.sub_mem hm₀ hm)
    rwa [show x - (m₀ - m) = x - m₀ + m by abel] at h1
  · have h1 := h (m₀ - m) (M.sub_mem hm₀ hm)
    rwa [show x - m₀ + (m₀ - m) = x - m by abel] at h1

end PythagoreanAndProjection
end LpAnalytic
end Papers.arxiv_2210_05823
end
