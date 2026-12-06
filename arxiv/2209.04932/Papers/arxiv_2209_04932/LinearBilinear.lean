module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.TensorPartitionRank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2209_04932.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Linear and Bilinear Equidistribution on Restricted Alphabets

Quantitative bias decay for additive characters, linear forms of high support, and bilinear forms
of high matrix rank under anti-concentrated product distributions over $\mathbb{Z}/p\mathbb{Z}$,
formalizing Sections 2.1 and 2.2 of Gowers and Karam (`arXiv:2209.04932`) under standard Lean
axioms.

## Main declarations

- Single-coordinate character expectation bounds: `norm_expect_charOf_le_exp`,
  `norm_expect_charOf_le_sqrt`, `norm_expect_charOf_le_one_sub_half`,
  `norm_expect_charOf_le_of_two`.
- Linear forms: `linearFormRank`, `linearFormToMvPolynomial`,
  `linearFormRank_eq_polyRankDeg_one`, `norm_biasPMF_linearForm_le_exp`,
  `norm_biasPMF_linearForm_le`, `norm_biasPMF_linearForm_le_of_two`.
- Bilinear forms: `bilinMatrix`, `bilinRank`, `biasBilinPMF`, `norm_biasBilinPMF_le_one`,
  `norm_biasBilin_le`, `norm_biasMultilinearPMF_two_le`.
- Inverse rank bounds for biased bilinear forms: `bilinRankBound`, `bilinRank_le_of_bias_ge`,
  `multilinearRankTwo_le_of_bias_ge`.

## Source correspondence

Source file: `main.tex` (`arXiv:2209.04932`, Sections 2.1–2.2):
- Lemma `\label{average of roots of unity}` (and $p = 2$ remark): `norm_expect_charOf_le_exp`,
  `norm_expect_charOf_le_sqrt`, `norm_expect_charOf_le_one_sub_half`,
  `norm_expect_charOf_le_of_two`.
- Proposition `\label{Equidistribution of high support linear forms}` (and $p = 2$ remark):
  `linearFormRank`, `linearFormToMvPolynomial`, `linearFormRank_eq_polyRankDeg_one`,
  `norm_biasPMF_linearForm_le_exp`, `norm_biasPMF_linearForm_le`,
  `norm_biasPMF_linearForm_le_of_two`.
- Proposition `\label{Equidistribution of high rank bilinear forms}`: `bilinMatrix`, `bilinRank`,
  `biasBilinPMF`, `norm_biasBilin_le`, `norm_biasMultilinearPMF_two_le`.
- Corollary `\label{flipped bilinear case}`: `bilinRankBound`, `bilinRank_le_of_bias_ge`,
  `multilinearRankTwo_le_of_bias_ge`.

## Formalization notes

In Lemma `\label{average of roots of unity}`, the final step bounds $|\beta + (1-\beta)\omega_p|^2$
by $1 - c\pi^2/p^2$ without taking the square root; for $p \ge 3$, $c = 1/2$, and
$D = \mathrm{Unif}(\{0, 1\})$, $|\mathbb{E}_{x \sim D}\omega_p^x| = \cos(\pi/p) > 1 - \pi^2/(2p^2)$.
We prove both repaired bounds $\exp(-c\pi^2/p^2)$ (for all $c > 0$) and
$\sqrt{1 - c\pi^2/p^2} \le 1 - c\pi^2/(2p^2)$ (for $0 < c \le 1/2$), which propagate to
Proposition `\label{Equidistribution of high support linear forms}` while preserving the exact
constants in Proposition `\label{Equidistribution of high rank bilinear forms}` and Corollary
`\label{flipped bilinear case}` (with the standing non-trivial character condition $t \ne 0$).
-/

public section

open scoped BigOperators Matrix Real

namespace Papers.arxiv_2209_04932

/-! ### Trigonometric and exponential inequalities for root-of-unity expectations -/

section TrigEstimates

private lemma cos_le_exp_neg_sq_div_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ π / 2) :
    Real.cos u ≤ Real.exp (-u ^ 2 / 2) := by
  let h : ℝ → ℝ := fun x ↦ Real.exp (x ^ 2 / 2) * Real.cos x
  have hderiv : ∀ x : ℝ,
      HasDerivAt h (Real.exp (x ^ 2 / 2) * (x * Real.cos x - Real.sin x)) x := fun x ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
    refine (((Real.hasDerivAt_exp (x ^ 2 / 2)).comp x hd1).mul
      (Real.hasDerivAt_cos x)).congr_deriv ?_
    dsimp only [Function.comp_def]; ring
  have hanti : AntitoneOn h (Set.Icc 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2))
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hderiv x).deriv]
    have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩
    have htan : x * Real.cos x < Real.sin x := by
      have ht := Real.lt_tan hx.1 hx.2
      rwa [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at ht
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hle : h u ≤ 1 := (hanti ⟨le_rfl, by positivity⟩ ⟨hu0, hu1⟩ hu0).trans_eq (by simp [h])
  calc
    Real.cos u = Real.exp (-u ^ 2 / 2) * h u := by
      simp only [h, ← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ Real.exp (-u ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-u ^ 2 / 2) := mul_one _

private lemma sin_sq_ge_of_le_pi_div_three {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ π / 3) :
    (81 / 125 : ℝ) * u ^ 2 ≤ Real.sin u ^ 2 := by
  have hu_ub : u < 1.05 := by linarith [Real.pi_lt_d2]
  have hu2 : u ^ 2 < 1.05 ^ 2 := sq_lt_sq' (by linarith) hu_ub
  have hsin := Real.sin_gt_sub_cube hu0
  have hlow : (81 / 100 : ℝ) * u < Real.sin u := by nlinarith
  have hsq : ((81 / 100 : ℝ) * u) ^ 2 ≤ Real.sin u ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlow.le 2
  nlinarith

private lemma one_sub_four_sin_sq_le_exp {u c : ℝ} (hu0 : 0 < u) (hu1 : u ≤ π / 3)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
    1 - 4 * c * (1 - c) * Real.sin u ^ 2 ≤ Real.exp (-2 * c * u ^ 2) := by
  have hfhalf_aux : Real.cos u ^ 2 ≤ Real.exp (-u ^ 2) := by
    have hcos := cos_le_exp_neg_sq_div_two hu0.le (by linarith [Real.pi_pos])
    have hcos0 : 0 ≤ Real.cos u :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    refine (pow_le_pow_left₀ hcos0 hcos 2).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  rcases eq_or_lt_of_le hc0 with rfl | hcpos
  · simp
  rcases eq_or_lt_of_le hc1 with rfl | hclt
  · have htrig : 1 - 4 * (1 / 2 : ℝ) * (1 - 1 / 2) * Real.sin u ^ 2 = Real.cos u ^ 2 := by
      rw [Real.cos_sq']; ring
    rw [htrig]; exact hfhalf_aux.trans_eq (by congr 1; ring)
  · let f : ℝ → ℝ := fun t ↦ Real.exp (-2 * t * u ^ 2) - 1 + 4 * t * (1 - t) * Real.sin u ^ 2
    let f' : ℝ → ℝ := fun t ↦
      -2 * u ^ 2 * Real.exp (-2 * t * u ^ 2) + 4 * (1 - 2 * t) * Real.sin u ^ 2
    have hdf : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -2 * s * u ^ 2) (-2 * u ^ 2) t := by
        simpa [mul_assoc] using ((hasDerivAt_id t).const_mul (-2)).mul_const (u ^ 2)
      have hd2 := ((Real.hasDerivAt_exp (-2 * t * u ^ 2)).comp t hd1).sub_const 1
      have hd3 := ((((hasDerivAt_id t).const_mul 4).mul
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).mul_const (Real.sin u ^ 2))
      exact (hd2.add hd3).congr_deriv
        (by dsimp only [f', Function.comp_def, Pi.sub_apply, id_eq]; ring)
    have hdf' : ∀ t : ℝ, HasDerivAt f'
        (4 * u ^ 4 * Real.exp (-2 * t * u ^ 2) - 8 * Real.sin u ^ 2) t := fun t ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -2 * s * u ^ 2) (-2 * u ^ 2) t := by
        simpa [mul_assoc] using ((hasDerivAt_id t).const_mul (-2)).mul_const (u ^ 2)
      have hd2 := ((Real.hasDerivAt_exp (-2 * t * u ^ 2)).comp t hd1).const_mul (-2 * u ^ 2)
      have hd3 := ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).const_mul
        4).mul_const (Real.sin u ^ 2))
      exact (hd2.add hd3).congr_deriv (by ring)
    have hf'_anti : AntitoneOn f' (Set.Icc 0 (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
        (fun x _ ↦ (hdf' x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hdf' x).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht; rw [(hdf' t).deriv]
      have hexp : Real.exp (-2 * t * u ^ 2) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [ht.1]
      have hsin := sin_sq_ge_of_le_pi_div_three hu0 hu1
      have hu2 : u ^ 2 < 1.05 ^ 2 :=
        sq_lt_sq' (by linarith [Real.pi_lt_d2]) (by linarith [Real.pi_lt_d2])
      have h1 : 4 * u ^ 4 * Real.exp (-2 * t * u ^ 2) ≤ 4 * u ^ 4 := by
        nlinarith [pow_nonneg hu0.le 4]
      have h2 : u ^ 4 ≤ 1.05 ^ 2 * u ^ 2 := by nlinarith [sq_nonneg u]
      have h3 : 4 * u ^ 4 ≤ (441 / 100 : ℝ) * u ^ 2 := by nlinarith
      linarith [sq_nonneg u]
    obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_deriv_eq_slope f hcpos
      (fun x _ ↦ (hdf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdf x).differentiableAt.differentiableWithinAt)
    obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_deriv_eq_slope f hclt
      (fun x _ ↦ (hdf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdf x).differentiableAt.differentiableWithinAt)
    rw [(hdf ξ₁).deriv] at hslope₁; rw [(hdf ξ₂).deriv] at hslope₂
    have hle_slope : f' ξ₂ ≤ f' ξ₁ :=
      hf'_anti ⟨hξ₁.1.le, hξ₁.2.le.trans hclt.le⟩ ⟨hcpos.le.trans hξ₂.1.le, hξ₂.2.le⟩
        (hξ₁.2.le.trans hξ₂.1.le)
    have hf0 : f 0 = 0 := by simp [f]
    have hfhalf : 0 ≤ f (1 / 2) := by
      have htrig : f (1 / 2) = Real.exp (-u ^ 2) - Real.cos u ^ 2 := by
        simp only [f]; rw [Real.cos_sq']; ring_nf
      linarith
    rw [hslope₁, hslope₂, hf0, sub_zero, sub_zero, div_le_div_iff₀ (sub_pos.mpr hclt) hcpos]
      at hle_slope
    have hfc : 0 ≤ f c := by nlinarith
    linarith [show f c = Real.exp (-2 * c * u ^ 2) - (1 - 4 * c * (1 - c) * Real.sin u ^ 2) by
      simp only [f]; ring]

private lemma linear_cos_comb_le_exp {u a : ℝ} (hu0 : 0 < u) (hu1 : u ≤ π / 3)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    2 * a * Real.cos u + (1 - 2 * a) * Real.cos (2 * u) ≤ Real.exp (-(1 - a) * u ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(1 - t) * u ^ 2) - 2 * t * Real.cos u -
    (1 - 2 * t) * Real.cos (2 * u)
  have hdg : ∀ t : ℝ, HasDerivAt g
      (u ^ 2 * Real.exp (-(1 - t) * u ^ 2) - 2 * (Real.cos u - Real.cos (2 * u))) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(1 - s) * u ^ 2) (u ^ 2) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).neg.mul_const
        (u ^ 2)).congr_deriv (by ring)
    have hd2 := (Real.hasDerivAt_exp (-(1 - t) * u ^ 2)).comp t hd1
    have hd3 := ((hasDerivAt_id t).const_mul 2).mul_const (Real.cos u)
    have hd4 := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).mul_const
      (Real.cos (2 * u))
    exact ((hd2.sub hd3).sub hd4).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Icc 0 (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
      (fun x _ ↦ (hdg x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hdg x).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hdg t).deriv]
    have hexp : Real.exp (-(1 - t) * u ^ 2) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [ht.2]
    have hcos_half : 1 / 2 ≤ Real.cos u := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hu0.le (by linarith [Real.pi_pos]) hu1
    have hsin_half := sin_sq_ge_of_le_pi_div_three (show 0 < u / 2 by positivity) (by linarith)
    have h1sub : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
      have hc2 := Real.cos_two_mul' (u / 2)
      have hsc := Real.cos_sq_add_sin_sq (u / 2)
      rw [show 2 * (u / 2) = u by ring] at hc2
      linarith
    have hdiff : Real.cos u - Real.cos (2 * u) = (1 - Real.cos u) * (1 + 2 * Real.cos u) := by
      rw [Real.cos_two_mul]; ring
    nlinarith
  have hge : g (1 / 2) ≤ g a := hanti ⟨ha0, ha1⟩ ⟨by norm_num, le_rfl⟩ ha1
  have hghalf : 0 ≤ g (1 / 2) := by
    have hcos := cos_le_exp_neg_sq_div_two hu0.le (by linarith [Real.pi_pos])
    have heq : g (1 / 2) = Real.exp (-u ^ 2 / 2) - Real.cos u := by simp only [g]; ring_nf
    linarith
  linarith [show g a = Real.exp (-(1 - a) * u ^ 2) -
      (2 * a * Real.cos u + (1 - 2 * a) * Real.cos (2 * u)) by simp only [g]; ring]

private lemma cos_shifted_le_cos_two_pi_div {p : ℕ} [NeZero p] (hp : 3 ≤ p) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 2 * π / p) {y : ZMod p} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    Real.cos (2 * π * (y.val : ℝ) / p - δ) ≤ Real.cos (2 * π / p) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hyval0 : y.val ≠ 0 := fun h ↦ hy0 ((ZMod.val_eq_zero y).mp h)
  have hyval1 : y.val ≠ 1 := fun h ↦
    hy1 (ZMod.val_injective p (h.trans (ZMod.val_one'' (by omega)).symm))
  have hy2 : (2 : ℝ) ≤ y.val := by exact_mod_cast (show 2 ≤ y.val by omega)
  have hyp : (y.val : ℝ) ≤ (p : ℝ) - 1 := by
    have : (y.val : ℝ) + 1 ≤ p := by exact_mod_cast ZMod.val_lt y
    linarith
  have hα_lo : 2 * π / p ≤ 2 * π * (y.val : ℝ) / p - δ := by
    have hmul : 4 * π / p ≤ 2 * π * (y.val : ℝ) / p := by
      rw [div_le_div_iff_of_pos_right hp_pos]; nlinarith [Real.pi_pos]
    calc
      2 * π / (p : ℝ) = 4 * π / p - 2 * π / p := by ring
      _ ≤ 2 * π * (y.val : ℝ) / p - δ := sub_le_sub hmul hδ1
  have hα_hi : 2 * π * (y.val : ℝ) / p - δ ≤ 2 * π - 2 * π / p := by
    have hmul : 2 * π * (y.val : ℝ) / p ≤ 2 * π - 2 * π / p := by
      rw [show 2 * π - 2 * π / (p : ℝ) = 2 * π * ((p : ℝ) - 1) / p by field_simp,
        div_le_div_iff_of_pos_right hp_pos]
      nlinarith [Real.pi_pos]
    exact (sub_le_self _ hδ0).trans hmul
  rcases le_or_gt (2 * π * (y.val : ℝ) / p - δ) π with hle | hgt
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hle hα_lo
  · rw [← Real.cos_two_pi_sub (2 * π * (y.val : ℝ) / p - δ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

private lemma norm_expect_stdAddChar_sq_and_exp {p : ℕ} [NeZero p] (hp : 3 ≤ p) {c : ℝ}
    (hc : 0 < c) (D : PMF (ZMod p)) (hD : ∀ x : ZMod p, (D x).toReal ≤ 1 - c) :
    (c ≤ 1 / 2 →
      ‖∑ x : ZMod p, ((D x).toReal : ℂ) * ZMod.stdAddChar x‖ ^ 2 ≤
        1 - 4 * c * (1 - c) * Real.sin (π / p) ^ 2) ∧
      ‖∑ x : ZMod p, ((D x).toReal : ℂ) * ZMod.stdAddChar x‖ ≤
        Real.exp (-c * π ^ 2 / (p : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have _ : Fact (1 < p) := ⟨by omega⟩
  set z : ℂ := ∑ x : ZMod p, ((D x).toReal : ℂ) * ZMod.stdAddChar x
  set θ : ℝ := Complex.arg z
  have hnorm_re : ‖z‖ = (z * Complex.exp ((-θ : ℂ) * Complex.I)).re := by
    have hmul : z * Complex.exp ((-θ : ℂ) * Complex.I) = (‖z‖ : ℂ) := by
      calc
        z * Complex.exp ((-θ : ℂ) * Complex.I)
          = (‖z‖ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp ((-θ : ℂ) * Complex.I)) := by
            rw [← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
        _ = (‖z‖ : ℂ) * Complex.exp 0 := by rw [← Complex.exp_add]; ring_nf
        _ = (‖z‖ : ℂ) := by simp
    rw [hmul, Complex.ofReal_re]
  set period : ℝ := 2 * π / p
  have hper_pos : 0 < period := by positivity
  set k : ℤ := ⌊θ / period⌋
  set δ : ℝ := θ - k * period
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr ((le_div_iff₀ hper_pos).mp (Int.floor_le (θ / period)))
  have hδ1 : δ ≤ period := by
    have := (div_lt_iff₀ hper_pos).mp (Int.lt_floor_add_one (θ / period)); linarith
  let q : ZMod p → ℝ := fun y ↦ (D (y + (k : ZMod p))).toReal
  have hq0 : ∀ y, 0 ≤ q y := fun _ ↦ ENNReal.toReal_nonneg
  have hqa : ∀ y, q y ≤ 1 - c := fun _ ↦ hD _
  have hqsum : ∑ y : ZMod p, q y = 1 :=
    (Equiv.sum_comp (Equiv.addRight (k : ZMod p)) (fun x : ZMod p ↦ (D x).toReal)).trans
      (sum_pmf_toReal_eq_one D)
  have ha_nonneg : 0 ≤ 1 - c := (hq0 0).trans (hqa 0)
  let w : ZMod p → ℝ := fun y ↦ Real.cos (2 * π * (y.val : ℝ) / p - δ)
  have hnorm_sum : ‖z‖ = ∑ y : ZMod p, q y * w y := by
    rw [hnorm_re]
    have hshift : z * Complex.exp ((-θ : ℂ) * Complex.I) =
        ∑ y : ZMod p, ((q y : ℝ) : ℂ) *
          (ZMod.stdAddChar (y + (k : ZMod p)) * Complex.exp ((-θ : ℂ) * Complex.I)) := by
      rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight (k : ZMod p))]
      exact Finset.sum_congr rfl fun y _ ↦ by dsimp only [q]; rw [mul_assoc]; rfl
    rw [hshift, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hchar : ZMod.stdAddChar (y + (k : ZMod p)) * Complex.exp ((-θ : ℂ) * Complex.I) =
        Complex.exp (((2 * π * (y.val : ℝ) / p - δ : ℝ) : ℂ) * Complex.I) := by
      conv_lhs =>
        rw [AddChar.map_add_eq_mul, ← ZMod.natCast_zmod_val y, ← Int.cast_natCast y.val,
          ZMod.stdAddChar_coe (y.val : ℤ), ZMod.stdAddChar_coe k, mul_assoc, ← Complex.exp_add,
          ← Complex.exp_add]
      congr 1
      simp only [δ, period]; push_cast; field_simp [hp_pos.ne']; ring
    rw [hchar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have h01_ne : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hw0 : w 0 = Real.cos δ := by simp [w]
  have hw1 : w 1 = Real.cos (period - δ) := by
    dsimp only [w, period]; rw [ZMod.val_one p, Nat.cast_one, mul_one]
  have hper_le_pi : period ≤ π := by
    simp only [period]; rw [div_le_iff₀ hp_pos]
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith [Real.pi_pos]
  have hw0_ge : Real.cos period ≤ w 0 := by
    rw [hw0]; exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 hper_le_pi hδ1
  have hw1_ge : Real.cos period ≤ w 1 := by
    rw [hw1]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hδ1) hper_le_pi (sub_le_self _ hδ0)
  have hq01_le : q 0 + q 1 ≤ 1 := by
    rw [← hqsum, ← Finset.sum_pair h01_ne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hq0 _
  have hlp : ‖z‖ ≤ Real.cos period + q 0 * (w 0 - Real.cos period) +
      q 1 * (w 1 - Real.cos period) := by
    have hsplit : ∀ f : ZMod p → ℝ,
        ∑ y : ZMod p, f y = f 0 + f 1 + ∑ y ∈ (Finset.univ \ {0, 1}), f y := fun f ↦ by
      rw [← Finset.sum_sdiff (Finset.subset_univ ({0, 1} : Finset (ZMod p))),
        Finset.sum_pair h01_ne, add_comm]
    have h1 := hsplit (fun y ↦ q y * w y)
    have h2 : 1 = q 0 + q 1 + ∑ y ∈ Finset.univ \ {0, 1}, q y := hqsum.symm.trans (hsplit q)
    have hrest_le : ∑ y ∈ Finset.univ \ {0, 1}, q y * w y ≤
        (1 - q 0 - q 1) * Real.cos period := by
      rw [show 1 - q 0 - q 1 = ∑ y ∈ Finset.univ \ {0, 1}, q y by linarith, Finset.sum_mul]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hy
      exact mul_le_mul_of_nonneg_left (cos_shifted_le_cos_two_pi_div hp hδ0 hδ1 hy.1 hy.2) (hq0 y)
    rw [hnorm_sum, h1]
    linarith
  set u : ℝ := π / p
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ π / 3 := by
    simp only [u]; rw [div_le_div_iff_of_pos_left Real.pi_pos hp_pos (by norm_num)]
    exact_mod_cast hp
  have hper_eq : period = 2 * u := by simp [period, u]; ring
  have h2pt_sq : ∀ (a α : ℝ),
      (a * Real.cos α + (1 - a) * Real.cos (2 * u - α)) ^ 2 ≤
        1 - 4 * a * (1 - a) * Real.sin u ^ 2 := fun a α ↦ by
    let X : ℝ := a + (1 - a) * Real.cos (2 * u)
    let Y : ℝ := (1 - a) * Real.sin (2 * u)
    have hexpand : a * Real.cos α + (1 - a) * Real.cos (2 * u - α) =
        X * Real.cos α + Y * Real.sin α := by rw [Real.cos_sub]; simp only [X, Y]; ring
    have hcs : (X * Real.cos α + Y * Real.sin α) ^ 2 ≤ X ^ 2 + Y ^ 2 := by
      have hid : (X * Real.cos α + Y * Real.sin α) ^ 2 + (X * Real.sin α - Y * Real.cos α) ^ 2 =
          (X ^ 2 + Y ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
      rw [Real.cos_sq_add_sin_sq, mul_one] at hid
      nlinarith [sq_nonneg (X * Real.sin α - Y * Real.cos α)]
    have hnormXY : X ^ 2 + Y ^ 2 = 1 - 4 * a * (1 - a) * Real.sin u ^ 2 := by
      have hsc := Real.cos_sq_add_sin_sq (2 * u)
      have hdu : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
        rw [Real.cos_two_mul, Real.cos_sq']; ring
      calc
        X ^ 2 + Y ^ 2
          = a ^ 2 + 2 * a * (1 - a) * Real.cos (2 * u) +
              (1 - a) ^ 2 * (Real.cos (2 * u) ^ 2 + Real.sin (2 * u) ^ 2) := by
            simp only [X, Y]; ring
        _ = a ^ 2 + 2 * a * (1 - a) * (1 - 2 * Real.sin u ^ 2) + (1 - a) ^ 2 * 1 := by
          rw [hsc, hdu]
        _ = 1 - 4 * a * (1 - a) * Real.sin u ^ 2 := by ring
    rw [hexpand, ← hnormXY]; exact hcs
  have hcase_le_half : c ≤ 1 / 2 → ‖z‖ ^ 2 ≤ 1 - 4 * c * (1 - c) * Real.sin u ^ 2 := fun _ ↦ by
    set a : ℝ := 1 - c
    have hbound : ‖z‖ ≤ max (a * w 0 + (1 - a) * w 1) (a * w 1 + (1 - a) * w 0) := by
      rcases le_total (w 1) (w 0) with hw10 | hw01
      · refine le_trans ?_ (le_max_left _ _)
        have hstep1 := mul_le_mul_of_nonneg_right (show q 1 ≤ 1 - q 0 by linarith)
          (sub_nonneg.mpr hw1_ge)
        have hstep2 := mul_le_mul_of_nonneg_right (hqa 0) (sub_nonneg.mpr hw10)
        linarith
      · refine le_trans ?_ (le_max_right _ _)
        have hstep1 := mul_le_mul_of_nonneg_right (show q 0 ≤ 1 - q 1 by linarith)
          (sub_nonneg.mpr hw0_ge)
        have hstep2 := mul_le_mul_of_nonneg_right (hqa 1) (sub_nonneg.mpr hw01)
        linarith
    have hsq_bound : (max (a * w 0 + (1 - a) * w 1) (a * w 1 + (1 - a) * w 0)) ^ 2 ≤
        1 - 4 * c * (1 - c) * Real.sin u ^ 2 := by
      have heq_ac : 4 * a * (1 - a) = 4 * c * (1 - c) := by simp only [a]; ring
      rcases max_cases (a * w 0 + (1 - a) * w 1) (a * w 1 + (1 - a) * w 0) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, hw0, hw1, hper_eq, ← heq_ac]; exact h2pt_sq a δ
      · rw [hm, hw1, hw0, hper_eq, ← heq_ac]; simpa [sub_sub_cancel] using h2pt_sq a (2 * u - δ)
    exact (pow_le_pow_left₀ (norm_nonneg z) hbound 2).trans hsq_bound
  refine ⟨hcase_le_half, ?_⟩
  rcases le_or_gt c (1 / 2) with hc2 | hc2
  · have hsq := (hcase_le_half hc2).trans (one_sub_four_sin_sq_le_exp hu0 hu1 hc.le hc2)
    have hexp_sq : Real.exp (-2 * c * u ^ 2) = (Real.exp (-c * π ^ 2 / (p : ℝ) ^ 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; simp only [u]; ring
    rw [hexp_sq] at hsq
    exact nonneg_le_nonneg_of_sq_le_sq (Real.exp_pos _).le (by simpa [sq] using hsq)
  · set a : ℝ := 1 - c
    have ha1 : a ≤ 1 / 2 := by simp only [a]; linarith
    have hstep0 := mul_le_mul_of_nonneg_right (hqa 0) (sub_nonneg.mpr hw0_ge)
    have hstep1 := mul_le_mul_of_nonneg_right (hqa 1) (sub_nonneg.mpr hw1_ge)
    have hsum_w : w 0 + w 1 ≤ 2 * Real.cos u := by
      rw [hw0, hw1, hper_eq]
      have hadd : Real.cos δ + Real.cos (2 * u - δ) = 2 * Real.cos u * Real.cos (u - δ) := by
        have htr : Real.cos (u - (u - δ)) + Real.cos (u + (u - δ)) =
            2 * Real.cos u * Real.cos (u - δ) := by rw [Real.cos_sub, Real.cos_add]; ring
        rw [show u - (u - δ) = δ by ring, show u + (u - δ) = 2 * u - δ by ring] at htr
        exact htr
      rw [hadd]
      have hcos_u : 0 ≤ Real.cos u :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      nlinarith [Real.cos_le_one (u - δ)]
    have hlin : ‖z‖ ≤ 2 * a * Real.cos u + (1 - 2 * a) * Real.cos (2 * u) := by
      rw [hper_eq] at hlp hstep0 hstep1; nlinarith
    refine hlin.trans ((linear_cos_comb_le_exp hu0 hu1 ha_nonneg ha1).trans_eq ?_)
    congr 1; simp only [a, u]; ring

end TrigEstimates

/-! ### Average of roots of unity (`§2.1`) -/

section RootsOfUnity

private lemma pmf_reindexed_charOf {p : ℕ} [Fact p.Prime] {c : ℝ} (D : PMF (ZMod p))
    (hD : ∀ x : ZMod p, (D x).toReal ≤ 1 - c) {t : ZMod p} (ht : t ≠ 0) :
    ∃ D' : PMF (ZMod p), (∀ y : ZMod p, (D' y).toReal ≤ 1 - c) ∧
      ∑ x : ZMod p, ((D x).toReal : ℂ) * charOf p t x =
        ∑ y : ZMod p, ((D' y).toReal : ℂ) * ZMod.stdAddChar y := by
  let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ t ht
  let D' : PMF (ZMod p) := PMF.ofFintype (fun y ↦ D (e.symm y))
    ((Equiv.sum_comp e.symm (fun x ↦ D x)).trans ((tsum_fintype (fun x ↦ D x)).symm.trans
      D.tsum_coe))
  have hD'_apply : ∀ y : ZMod p, D' y = D (e.symm y) := fun y ↦ by simp [D']
  refine ⟨D', fun y ↦ by rw [hD'_apply]; exact hD _, ?_⟩
  simp_rw [hD'_apply, charOf_apply]
  exact (Equiv.sum_comp e (fun y : ZMod p ↦ ((D (e.symm y)).toReal : ℂ) *
    ZMod.stdAddChar y)).symm.trans (Finset.sum_congr rfl fun x _ ↦ by
      rw [e.symm_apply_apply]; rfl) |> Eq.symm

/-- For any prime $p \ge 3$, $c > 0$, probability distribution $D$ on $\mathbb{Z}/p\mathbb{Z}$
with $\max_x D(x) \le 1 - c$, and nonzero $t \in \mathbb{Z}/p\mathbb{Z}$, the expectation
$\mathbb{E}_{x \sim D} \chi_t(x)$ has modulus at most $\exp(-c \pi^2 / p^2)$. -/
theorem norm_expect_charOf_le_exp {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {c : ℝ} (hc : 0 < c)
    (D : PMF (ZMod p)) (hD : ∀ x : ZMod p, (D x).toReal ≤ 1 - c) {t : ZMod p} (ht : t ≠ 0) :
    ‖∑ x : ZMod p, ((D x).toReal : ℂ) * charOf p t x‖ ≤
      Real.exp (-c * Real.pi ^ 2 / (p : ℝ) ^ 2) := by
  obtain ⟨D', hD', hsum⟩ := pmf_reindexed_charOf D hD ht
  rw [hsum]
  exact (norm_expect_stdAddChar_sq_and_exp hp hc D' hD').2

/-- For any prime $p \ge 3$, $0 < c \le 1/2$, distribution $D$ on $\mathbb{Z}/p\mathbb{Z}$ with
$\max_x D(x) \le 1 - c$, and $t \ne 0$, $|\mathbb{E}_{x \sim D} \chi_t(x)| \le
\sqrt{1 - c \pi^2 / p^2}$. -/
theorem norm_expect_charOf_le_sqrt {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {c : ℝ} (hc : 0 < c)
    (hc2 : c ≤ 1 / 2) (D : PMF (ZMod p)) (hD : ∀ x : ZMod p, (D x).toReal ≤ 1 - c)
    {t : ZMod p} (ht : t ≠ 0) :
    ‖∑ x : ZMod p, ((D x).toReal : ℂ) * charOf p t x‖ ≤
      Real.sqrt (1 - c * Real.pi ^ 2 / (p : ℝ) ^ 2) := by
  obtain ⟨D', hD', hsum⟩ := pmf_reindexed_charOf D hD ht
  rw [hsum]
  have hsq := (norm_expect_stdAddChar_sq_and_exp hp hc D' hD').1 hc2
  have hp_pos : (0 : ℝ) < p := by positivity
  have hu1 : π / (p : ℝ) ≤ π / 3 := by
    rw [div_le_div_iff_of_pos_left Real.pi_pos hp_pos (by norm_num)]
    exact_mod_cast hp
  have hsin := sin_sq_ge_of_le_pi_div_three (by positivity) hu1
  have hge : c * π ^ 2 / (p : ℝ) ^ 2 ≤ 4 * c * (1 - c) * Real.sin (π / p) ^ 2 := by
    have hc_prod : 2 * c ≤ 4 * c * (1 - c) := by nlinarith
    have h2 : (1 / 2 : ℝ) * (π / p) ^ 2 ≤ Real.sin (π / p) ^ 2 := by nlinarith
    calc
      c * π ^ 2 / (p : ℝ) ^ 2 = (2 * c) * ((1 / 2 : ℝ) * (π / p) ^ 2) := by ring
      _ ≤ (4 * c * (1 - c)) * Real.sin (π / p) ^ 2 :=
        mul_le_mul hc_prod h2 (by positivity) (by nlinarith)
  exact Real.le_sqrt_of_sq_le (hsq.trans (by linarith))

/-- For any prime $p \ge 3$, $0 < c \le 1/2$, distribution $D$ on $\mathbb{Z}/p\mathbb{Z}$ with
$\max_x D(x) \le 1 - c$, and $t \ne 0$,
$|\mathbb{E}_{x \sim D} \chi_t(x)| \le 1 - c \pi^2 / (2 p^2)$. -/
theorem norm_expect_charOf_le_one_sub_half {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {c : ℝ}
    (hc : 0 < c) (hc2 : c ≤ 1 / 2) (D : PMF (ZMod p))
    (hD : ∀ x : ZMod p, (D x).toReal ≤ 1 - c) {t : ZMod p} (ht : t ≠ 0) :
    ‖∑ x : ZMod p, ((D x).toReal : ℂ) * charOf p t x‖ ≤
      1 - c * Real.pi ^ 2 / (2 * (p : ℝ) ^ 2) := by
  refine (norm_expect_charOf_le_sqrt hp hc hc2 D hD ht).trans ?_
  set x : ℝ := c * π ^ 2 / (p : ℝ) ^ 2
  have hx_le : x ≤ 1 := by
    have hp3 : (9 : ℝ) ≤ (p : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp
      nlinarith
    have hpi : π ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    rw [show x = c * π ^ 2 / (p : ℝ) ^ 2 from rfl, div_le_one (by positivity)]
    nlinarith
  have hrhs : 0 ≤ 1 - c * π ^ 2 / (2 * (p : ℝ) ^ 2) := by
    have : c * π ^ 2 / (2 * (p : ℝ) ^ 2) = x / 2 := by simp only [x]; ring
    linarith
  rw [Real.sqrt_le_left hrhs, show 1 - c * π ^ 2 / (2 * (p : ℝ) ^ 2) = 1 - x / 2 by
    simp only [x]; ring]
  nlinarith [sq_nonneg (x / 2)]

/-- Over $\mathbb{Z}/2\mathbb{Z}$, if $0 < c \le 1/2$, $\max_x D(x) \le 1 - c$, and $t \ne 0$,
then $|\mathbb{E}_{x \sim D} \chi_t(x)| \le 1 - 2c$. -/
theorem norm_expect_charOf_le_of_two {c : ℝ} (_hc : 0 < c) (hc2 : c ≤ 1 / 2)
    (D : PMF (ZMod 2)) (hD : ∀ x : ZMod 2, (D x).toReal ≤ 1 - c) {t : ZMod 2} (ht : t ≠ 0) :
    ‖∑ x : ZMod 2, ((D x).toReal : ℂ) * charOf 2 t x‖ ≤ 1 - 2 * c := by
  have ht1 : t = 1 := by
    rcases (show t = 0 ∨ t = 1 by decide +revert) with rfl | rfl
    · exact absurd rfl ht
    · rfl
  subst ht1
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum_zmod : ∀ f : ZMod 2 → ℂ, ∑ x : ZMod 2, f x = f 0 + f 1 := fun f ↦ by
    rw [huniv, Finset.sum_pair (by decide)]
  have hsum_real : (D 0).toReal + (D 1).toReal = 1 := by
    have h := sum_pmf_toReal_eq_one D
    rwa [huniv, Finset.sum_pair (by decide)] at h
  have hc0 : charOf 2 1 0 = 1 := by simp
  have hc1 : charOf 2 1 1 = -1 := by
    have h01 := sum_charOf_eq_zero (p := 2) (t := 1) (by decide)
    rw [hsum_zmod, hc0] at h01
    exact eq_neg_of_add_eq_zero_right h01
  rw [hsum_zmod, hc0, hc1, mul_one, mul_neg, mul_one, ← sub_eq_add_neg,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h0 := hD 0
  have h1 := hD 1
  have hpos : 0 ≤ 1 - 2 * c := by linarith [hc2]
  constructor <;> linarith

end RootsOfUnity

/-! ### Equidistribution of high-support linear forms (`§2.1`) -/

section LinearForms

/-- Support cardinality (order-$1$ rank) of a linear form `l : (Fin n → F) →ₗ[F] F`, counting
coordinates `i` with `l (Pi.single i 1) ≠ 0`. -/
noncomputable def linearFormRank {F : Type*} [Semiring F] {n : ℕ}
    (l : (Fin n → F) →ₗ[F] F) : ℕ := by
  classical exact (Finset.univ.filter (fun i : Fin n ↦ l (Pi.single i 1) ≠ 0)).card

lemma linearFormRank_def {F : Type*} [Semiring F] [DecidableEq F] {n : ℕ}
    (l : (Fin n → F) →ₗ[F] F) :
    linearFormRank l = (Finset.univ.filter (fun i : Fin n ↦ l (Pi.single i 1) ≠ 0)).card := by
  unfold linearFormRank; congr 1; ext i; simp

@[simp] lemma linearFormRank_zero {F : Type*} [Semiring F] {n : ℕ} :
    linearFormRank (0 : (Fin n → F) →ₗ[F] F) = 0 := by classical simp [linearFormRank_def]

/-- Homogeneous linear `MvPolynomial` $\sum_{i=1}^n l(e_i) X_i$ associated with a linear form `l`.
-/
noncomputable def linearFormToMvPolynomial {F : Type*} [CommSemiring F] {n : ℕ}
    (l : (Fin n → F) →ₗ[F] F) : MvPolynomial (Fin n) F :=
  ∑ i : Fin n, MvPolynomial.C (l (Pi.single i 1)) * MvPolynomial.X i

lemma linearFormToMvPolynomial_def {F : Type*} [CommSemiring F] {n : ℕ}
    (l : (Fin n → F) →ₗ[F] F) :
    linearFormToMvPolynomial l =
      ∑ i : Fin n, MvPolynomial.C (l (Pi.single i 1)) * MvPolynomial.X i := by rfl

private lemma linearForm_apply_eq_sum {F : Type*} [Semiring F] {n : ℕ}
    (l : (Fin n → F) →ₗ[F] F) (x : Fin n → F) :
    l x = ∑ i : Fin n, x i * l (Pi.single i 1) := by
  conv_lhs => rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : F) by ext j; simp [Pi.single_apply]]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]

@[simp] lemma eval_linearFormToMvPolynomial {F : Type*} [CommSemiring F] {n : ℕ}
    (l : (Fin n → F) →ₗ[F] F) (x : Fin n → F) :
    MvPolynomial.eval x (linearFormToMvPolynomial l) = l x := by
  rw [linearFormToMvPolynomial_def, map_sum, linearForm_apply_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

lemma totalDegree_linearFormToMvPolynomial_le {F : Type*} [CommSemiring F] {n : ℕ}
    (l : (Fin n → F) →ₗ[F] F) : (linearFormToMvPolynomial l).totalDegree ≤ 1 := by
  rw [linearFormToMvPolynomial_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  rw [MvPolynomial.C_mul_X_eq_monomial]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (Finsupp.sum_single_index rfl)

/-- The support cardinality `linearFormRank l` coincides with the degree-$1$ polynomial rank
`polyRankDeg 1` of the associated linear polynomial. -/
theorem linearFormRank_eq_polyRankDeg_one {F : Type*} [CommRing F] {n : ℕ}
    (l : (Fin n → F) →ₗ[F] F) :
    linearFormRank l = polyRankDeg 1 (linearFormToMvPolynomial l) := by
  classical
  rw [polyRankDeg_one_eq_card_support (totalDegree_linearFormToMvPolynomial_le l),
    linearFormRank_def]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcoeff : (linearFormToMvPolynomial l).coeff (Finsupp.single i 1) = l (Pi.single i 1) := by
    rw [linearFormToMvPolynomial_def, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [ite_eq_right_iff]; intro h
      exact absurd (Finsupp.single_left_injective one_ne_zero h) hji
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  rw [hcoeff]

private lemma norm_biasPMF_linearForm_le_pow_of_bound {p : ℕ} [Fact p.Prime] {n : ℕ} {B : ℝ}
    (D : PMF (ZMod p)) {t : ZMod p} (ht : t ≠ 0)
    (hchar : ∀ s : ZMod p, s ≠ 0 → ‖∑ u : ZMod p, ((D u).toReal : ℂ) * charOf p s u‖ ≤ B)
    (l : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    ‖biasPMF t D l‖ ≤ B ^ linearFormRank l := by
  have hl : (l : (Fin n → ZMod p) → ZMod p) = fun x ↦ ∑ i : Fin n, l (Pi.single i 1) * x i := by
    ext x; rw [linearForm_apply_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hl, biasPMF_sum, norm_prod]
  let p_nz : Fin n → Prop := fun i ↦ l (Pi.single i 1) ≠ 0
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p_nz]
  have hzero : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ p_nz i),
      ‖∑ u : ZMod p, ((D u).toReal : ℂ) * charOf p t (l (Pi.single i 1) * u)‖ = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p_nz, not_not] at hi
    simp_rw [hi, zero_mul, AddChar.map_zero_eq_one, mul_one]
    rw [← Complex.ofReal_sum, sum_pmf_toReal_eq_one D, Complex.ofReal_one, norm_one]
  rw [hzero, mul_one, linearFormRank_def]
  calc
    ∏ i ∈ Finset.univ.filter p_nz,
        ‖∑ u : ZMod p, ((D u).toReal : ℂ) * charOf p t (l (Pi.single i 1) * u)‖
      ≤ ∏ _ ∈ Finset.univ.filter p_nz, B := by
        refine Finset.prod_le_prod₀ ?_ ?_
        · intro _ _; exact norm_nonneg _
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, p_nz] at hi
          simp_rw [← charOf_mul_left]
          exact hchar (t * l (Pi.single i 1)) (mul_ne_zero ht hi)
    _ = B ^ (Finset.univ.filter p_nz).card := by simp

/-- Exponential equidistribution bound for linear forms: for any prime $p \ge 3$, $c > 0$,
distribution $D$ on $\mathbb{Z}/p\mathbb{Z}$ with $\max_x D(x) \le 1 - c$, linear form `l`, and
$t \ne 0$, $|\mathrm{bias}_{t, D}(l)| \le \exp(-c \pi^2 \mathrm{rk}_1(l) / p^2)$. -/
theorem norm_biasPMF_linearForm_le_exp {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {c : ℝ} (hc : 0 < c)
    (D : PMF (ZMod p)) (hD : ∀ x : ZMod p, (D x).toReal ≤ 1 - c) {n : ℕ}
    (l : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) {t : ZMod p} (ht : t ≠ 0) :
    ‖biasPMF t D l‖ ≤ Real.exp (-c * Real.pi ^ 2 * (linearFormRank l : ℝ) / (p : ℝ) ^ 2) := by
  refine (norm_biasPMF_linearForm_le_pow_of_bound D ht
    (fun s hs ↦ norm_expect_charOf_le_exp hp hc D hD hs) l).trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- Power-decay equidistribution bound for linear forms: for any prime $p \ge 3$, $0 < c \le 1/2$,
distribution $D$ on $\mathbb{Z}/p\mathbb{Z}$ with $\max_x D(x) \le 1 - c$, linear form `l`, and
$t \ne 0$, $|\mathrm{bias}_{t, D}(l)| \le (1 - c \pi^2 / (2 p^2))^{\mathrm{rk}_1(l)}$. -/
theorem norm_biasPMF_linearForm_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {c : ℝ} (hc : 0 < c)
    (hc2 : c ≤ 1 / 2) (D : PMF (ZMod p)) (hD : ∀ x : ZMod p, (D x).toReal ≤ 1 - c) {n : ℕ}
    (l : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) {t : ZMod p} (ht : t ≠ 0) :
    ‖biasPMF t D l‖ ≤ (1 - c * Real.pi ^ 2 / (2 * (p : ℝ) ^ 2)) ^ linearFormRank l :=
  norm_biasPMF_linearForm_le_pow_of_bound D ht
    (fun _ hs ↦ norm_expect_charOf_le_one_sub_half hp hc hc2 D hD hs) l

/-- Over $\mathbb{Z}/2\mathbb{Z}$, for $0 < c \le 1/2$, $\max_x D(x) \le 1 - c$, and $t \ne 0$,
$|\mathrm{bias}_{t, D}(l)| \le (1 - 2c)^{\mathrm{rk}_1(l)}$. -/
theorem norm_biasPMF_linearForm_le_of_two {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2)
    (D : PMF (ZMod 2)) (hD : ∀ x : ZMod 2, (D x).toReal ≤ 1 - c) {n : ℕ}
    (l : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) {t : ZMod 2} (ht : t ≠ 0) :
    ‖biasPMF t D l‖ ≤ (1 - 2 * c) ^ linearFormRank l :=
  norm_biasPMF_linearForm_le_pow_of_bound D ht
    (fun _ hs ↦ norm_expect_charOf_le_of_two hc hc2 D hD hs) l

end LinearForms

/-! ### Equidistribution of high-rank bilinear forms and inverse rank corollary (`§2.2`) -/

section BilinearForms

/-- The $n_1 \times n_2$ matrix $(b(e_i, e_j))_{i, j}$ representing a bilinear form `b`. -/
def bilinMatrix {F : Type*} [CommSemiring F] {n₁ n₂ : ℕ}
    (b : (Fin n₁ → F) →ₗ[F] (Fin n₂ → F) →ₗ[F] F) : Matrix (Fin n₁) (Fin n₂) F :=
  Matrix.of fun i j ↦ b (Pi.single i 1) (Pi.single j 1)

lemma bilinMatrix_def {F : Type*} [CommSemiring F] {n₁ n₂ : ℕ}
    (b : (Fin n₁ → F) →ₗ[F] (Fin n₂ → F) →ₗ[F] F) :
    bilinMatrix b = Matrix.of fun i j ↦ b (Pi.single i 1) (Pi.single j 1) := by rfl

@[simp] lemma bilinMatrix_apply {F : Type*} [CommSemiring F] {n₁ n₂ : ℕ}
    (b : (Fin n₁ → F) →ₗ[F] (Fin n₂ → F) →ₗ[F] F) (i : Fin n₁) (j : Fin n₂) :
    bilinMatrix b i j = b (Pi.single i 1) (Pi.single j 1) := by rfl

/-- The matrix rank of a bilinear form `b : (Fin n₁ → F) →ₗ[F] (Fin n₂ → F) →ₗ[F] F`. -/
noncomputable def bilinRank {F : Type*} [CommSemiring F] {n₁ n₂ : ℕ}
    (b : (Fin n₁ → F) →ₗ[F] (Fin n₂ → F) →ₗ[F] F) : ℕ :=
  (bilinMatrix b).rank

lemma bilinRank_def {F : Type*} [CommSemiring F] {n₁ n₂ : ℕ}
    (b : (Fin n₁ → F) →ₗ[F] (Fin n₂ → F) →ₗ[F] F) :
    bilinRank b = (bilinMatrix b).rank := by rfl

@[simp] lemma bilinRank_zero {F : Type*} [CommSemiring F] [Nontrivial F] {n₁ n₂ : ℕ} :
    bilinRank (0 : (Fin n₁ → F) →ₗ[F] (Fin n₂ → F) →ₗ[F] F) = 0 := by
  rw [bilinRank_def, show bilinMatrix (0 : (Fin n₁ → F) →ₗ[F] (Fin n₂ → F) →ₗ[F] F) = 0 by
    ext; simp, Matrix.rank_zero]

/-- The $t$-bias $\mathbb{E}_{x \sim D_1^{n_1}, y \sim D_2^{n_2}} \chi_t(b(x, y))$ of a bilinear
form `b` under $D_1^{n_1} \times D_2^{n_2}$. -/
noncomputable def biasBilinPMF {p : ℕ} [NeZero p] {n₁ n₂ : ℕ} (t : ZMod p)
    (D₁ D₂ : PMF (ZMod p))
    (b : (Fin n₁ → ZMod p) →ₗ[ZMod p] (Fin n₂ → ZMod p) →ₗ[ZMod p] ZMod p) : ℂ :=
  ∑ x : Fin n₁ → ZMod p, ∑ y : Fin n₂ → ZMod p,
    (∏ i : Fin n₁, ((D₁ (x i)).toReal : ℂ)) *
      (∏ j : Fin n₂, ((D₂ (y j)).toReal : ℂ)) * charOf p t (b x y)

lemma biasBilinPMF_def {p : ℕ} [NeZero p] {n₁ n₂ : ℕ} (t : ZMod p)
    (D₁ D₂ : PMF (ZMod p))
    (b : (Fin n₁ → ZMod p) →ₗ[ZMod p] (Fin n₂ → ZMod p) →ₗ[ZMod p] ZMod p) :
    biasBilinPMF t D₁ D₂ b =
      ∑ x : Fin n₁ → ZMod p, ∑ y : Fin n₂ → ZMod p,
        (∏ i : Fin n₁, ((D₁ (x i)).toReal : ℂ)) *
          (∏ j : Fin n₂, ((D₂ (y j)).toReal : ℂ)) * charOf p t (b x y) := by rfl

private lemma biasBilinPMF_eq_sum_biasPMF {p : ℕ} [NeZero p] {n₁ n₂ : ℕ} (t : ZMod p)
    (D₁ D₂ : PMF (ZMod p))
    (b : (Fin n₁ → ZMod p) →ₗ[ZMod p] (Fin n₂ → ZMod p) →ₗ[ZMod p] ZMod p) :
    biasBilinPMF t D₁ D₂ b =
      ∑ x : Fin n₁ → ZMod p, (∏ i : Fin n₁, ((D₁ (x i)).toReal : ℂ)) * biasPMF t D₂ (b x) := by
  rw [biasBilinPMF_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [biasPMF_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The modulus of `biasBilinPMF` is at most $1$. -/
theorem norm_biasBilinPMF_le_one {p : ℕ} [NeZero p] {n₁ n₂ : ℕ} (t : ZMod p)
    (D₁ D₂ : PMF (ZMod p))
    (b : (Fin n₁ → ZMod p) →ₗ[ZMod p] (Fin n₂ → ZMod p) →ₗ[ZMod p] ZMod p) :
    ‖biasBilinPMF t D₁ D₂ b‖ ≤ 1 := by
  rw [biasBilinPMF_eq_sum_biasPMF]
  calc
    ‖∑ x : Fin n₁ → ZMod p, (∏ i : Fin n₁, ((D₁ (x i)).toReal : ℂ)) * biasPMF t D₂ (b x)‖
      ≤ ∑ x : Fin n₁ → ZMod p, ∏ i : Fin n₁, (D₁ (x i)).toReal := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
        rw [norm_mul, norm_prod]
        have hprod : ∏ i : Fin n₁, ‖((D₁ (x i)).toReal : ℂ)‖ = ∏ i : Fin n₁, (D₁ (x i)).toReal :=
          Finset.prod_congr rfl fun _ _ ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        rw [hprod]
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          (norm_biasPMF_le_one t D₂ (b x))
    _ = ∏ _ : Fin n₁, ∑ u : ZMod p, (D₁ u).toReal :=
        (Fintype.prod_sum fun (_ : Fin n₁) (u : ZMod p) ↦ (D₁ u).toReal).symm
    _ = 1 := by simp [sum_pmf_toReal_eq_one]

private lemma exists_linIndep_fin_index {K : Type*} [Field K] {ι : Type*} [Finite ι]
    {V : Type*} [AddCommGroup V] [Module K V] (v : ι → V) :
    ∃ g : Fin (Module.finrank K (Submodule.span K (Set.range v))) → ι,
      Function.Injective g ∧ LinearIndependent K (v ∘ g) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨κ, g0, hg0_inj, hg0_span, hg0_li⟩ := exists_linearIndependent' K v
  let _ : Fintype κ := Fintype.ofInjective g0 hg0_inj
  let e := (Fintype.equivFinOfCardEq (by rw [← finrank_span_eq_card hg0_li, hg0_span])).symm
  exact ⟨g0 ∘ e, hg0_inj.comp e.injective, hg0_li.comp e e.injective⟩

private lemma exists_submatrix_isUnit {K : Type*} [Field K] {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n K) :
    ∃ (f : Fin A.rank → m) (g : Fin A.rank → n),
      Function.Injective f ∧ Function.Injective g ∧ IsUnit ((A.submatrix f g)ᵀ) := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  obtain ⟨g0, hg0_inj, hg0_li⟩ := exists_linIndep_fin_index (K := K) A.col
  let eg := finCongr (Matrix.rank_eq_finrank_span_cols A)
  let g : Fin A.rank → n := g0 ∘ eg
  let A1 : Matrix m (Fin A.rank) K := A.submatrix id g
  have hA1_li : LinearIndependent K A1.col :=
    (show A1.col = (A.col ∘ g0) ∘ eg from rfl) ▸ hg0_li.comp eg eg.injective
  have hA1_rk : A1.rank = A.rank := by
    rw [← Matrix.rank_transpose]
    have hrow : LinearIndependent K A1ᵀ.row := by simpa [Matrix.row_transpose] using hA1_li
    simpa using hrow.rank_matrix
  obtain ⟨f0, hf0_inj, hf0_li⟩ := exists_linIndep_fin_index (K := K) A1.row
  let ef := finCongr (hA1_rk.symm.trans (Matrix.rank_eq_finrank_span_row A1))
  let f : Fin A.rank → m := f0 ∘ ef
  let M : Matrix (Fin A.rank) (Fin A.rank) K := A.submatrix f g
  have hM_li : LinearIndependent K M.row :=
    (show M.row = (A1.row ∘ f0) ∘ ef from rfl) ▸ hf0_li.comp ef ef.injective
  refine ⟨f, g, hf0_inj.comp ef.injective, hg0_inj.comp eg.injective,
    (Matrix.mulVec_injective_iff_isUnit (A := Mᵀ)).mp fun v w hvw ↦
      Matrix.vecMul_injective_iff.mpr hM_li (by simpa [Matrix.mulVec_transpose] using hvw)⟩

private lemma card_support_le_eq_sum {p k u : ℕ} [NeZero p] :
    (Finset.univ.filter (fun v : Fin k → ZMod p ↦
      (Finset.univ.filter (fun i : Fin k ↦ v i ≠ 0)).card ≤ u)).card ≤
      ∑ j ∈ Finset.range (u + 1), k.choose j * (p - 1) ^ j := by
  classical
  have hfib : (Finset.univ.filter (fun v : Fin k → ZMod p ↦
      (Finset.univ.filter (fun i : Fin k ↦ v i ≠ 0)).card ≤ u)) =
      (Finset.range (u + 1)).biUnion (fun j ↦
        (Finset.univ.powersetCard j).biUnion (fun S ↦
          Finset.univ.filter (fun v : Fin k → ZMod p ↦
            Finset.univ.filter (fun i : Fin k ↦ v i ≠ 0) = S))) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Nat.lt_succ_iff, Finset.mem_powersetCard]
    refine ⟨fun h ↦ ⟨_, h, _, ⟨Finset.subset_univ _, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨j, hj, S, ⟨_, hS⟩, hv⟩; rw [hv, hS]; exact hj
  rw [hfib]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ Finset.card_biUnion_le.trans ?_)
  have hbound : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
      (Finset.univ.filter (fun v : Fin k → ZMod p ↦
        Finset.univ.filter (fun i : Fin k ↦ v i ≠ 0) = S)).card ≤ (p - 1) ^ j := by
    intro S hS
    have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    let T := Finset.univ.filter (fun v : Fin k → ZMod p ↦
      Finset.univ.filter (fun i : Fin k ↦ v i ≠ 0) = S)
    let φ : ↥T → (↥S → {x : ZMod p // x ≠ 0}) := fun ⟨v, hv⟩ ⟨i, hi⟩ ↦
      ⟨v i, by
        have hmem : i ∈ Finset.univ.filter (fun r : Fin k ↦ v r ≠ 0) := by
          rw [(Finset.mem_filter.mp hv).2]; exact hi
        exact (Finset.mem_filter.mp hmem).2⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
      refine Subtype.ext (funext fun i ↦ ?_)
      by_cases hi : i ∈ S
      · exact congrArg Subtype.val (congrFun h ⟨i, hi⟩)
      · have h1 : v₁ i = 0 := by
          by_contra hne
          exact hi ((Finset.mem_filter.mp hv₁).2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        have h2 : v₂ i = 0 := by
          by_contra hne
          exact hi ((Finset.mem_filter.mp hv₂).2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simpa using h1.trans h2.symm
    have hcard_le := Fintype.card_le_of_injective φ hφ_inj
    have hcod : Fintype.card (↥S → {x : ZMod p // x ≠ 0}) = (p - 1) ^ j := by
      rw [Fintype.card_fun, Fintype.card_coe, hScard, Fintype.card_subtype_compl,
        ZMod.card, Fintype.card_unique]
    rwa [Fintype.card_coe, hcod] at hcard_le
  exact (Finset.sum_le_sum hbound).trans_eq (by simp [Finset.card_powersetCard])

private lemma sum_choose_mul_pow_le {p k u : ℕ} (hp : 3 ≤ p) (hu : 3 * u ≤ k) :
    ∑ j ∈ Finset.range (u + 1), k.choose j * (p - 1) ^ j ≤ 2 * k.choose u * (p - 1) ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ]
    have hstep : 2 * (k.choose u * (p - 1) ^ u) ≤ k.choose (u + 1) * (p - 1) ^ (u + 1) := by
      have hid := Nat.choose_succ_right_eq k u
      have hmul : 2 * (u + 1) ≤ (k - u) * (p - 1) := by
        have hp2 : 2 ≤ p - 1 := by omega
        have hku : 2 * u + 3 ≤ k - u := by omega
        nlinarith
      calc
        2 * (k.choose u * (p - 1) ^ u)
          ≤ ((k - u) * (p - 1) * k.choose u * (p - 1) ^ u) / (u + 1) := by
            refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
            calc
              2 * (k.choose u * (p - 1) ^ u) * (u + 1)
                = 2 * (u + 1) * (k.choose u * (p - 1) ^ u) := by ring
              _ ≤ (k - u) * (p - 1) * (k.choose u * (p - 1) ^ u) := Nat.mul_le_mul_right _ hmul
              _ = (k - u) * (p - 1) * k.choose u * (p - 1) ^ u := by ring
        _ = (k.choose (u + 1) * (u + 1) * (p - 1) ^ (u + 1)) / (u + 1) := by
            congr 1
            calc
              (k - u) * (p - 1) * k.choose u * (p - 1) ^ u
                = k.choose u * (k - u) * ((p - 1) ^ u * (p - 1)) := by ring
              _ = k.choose (u + 1) * (u + 1) * (p - 1) ^ (u + 1) := by rw [← hid, pow_succ]
        _ = k.choose (u + 1) * (p - 1) ^ (u + 1) := by
            rw [show k.choose (u + 1) * (u + 1) * (p - 1) ^ (u + 1) =
              (u + 1) * (k.choose (u + 1) * (p - 1) ^ (u + 1)) by ring,
              Nat.mul_div_right _ (by positivity)]
    have hih := ih (by omega)
    linarith

private lemma choose_mul_pow_le_exp {p k u : ℕ} {θ : ℝ} (hp : 3 ≤ p) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hu : (u : ℝ) ≤ θ * k) :
    ((k.choose u : ℝ) * ((p - 1 : ℕ) : ℝ) ^ u) ≤
      Real.exp (θ * (k : ℝ) * Real.log (Real.exp 1 * p / θ)) := by
  have huk : u ≤ k := by
    have : (u : ℝ) ≤ k := hu.trans (by nlinarith)
    exact_mod_cast this
  have hbinom : (k.choose u : ℝ) * θ ^ u ≤ (1 + θ) ^ k := by
    rw [add_comm, add_pow]
    have hmem : u ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le huk)
    refine (show (k.choose u : ℝ) * θ ^ u =
        θ ^ u * (1 : ℝ) ^ (k - u) * (k.choose u : ℝ) by ring).trans_le ?_
    exact Finset.single_le_sum
      (f := fun m : ℕ ↦ θ ^ m * (1 : ℝ) ^ (k - m) * (k.choose m : ℝ))
      (fun _ _ ↦ by positivity) hmem
  have hexp1 : (1 + θ) ^ k ≤ Real.exp (θ * k) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp θ] :
      1 + θ ≤ Real.exp θ) k).trans_eq (by rw [← Real.exp_nat_mul, mul_comm])
  have hp_pos : (0 : ℝ) < p := by positivity
  have hpθ_ge_one : 1 ≤ (p : ℝ) / θ := by
    rw [one_le_div hθ0]; have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hrpow : ((p : ℝ) / θ) ^ u ≤ Real.exp (θ * k * Real.log ((p : ℝ) / θ)) := by
    calc
      ((p : ℝ) / θ) ^ u = ((p : ℝ) / θ) ^ (u : ℝ) := (Real.rpow_natCast _ u).symm
      _ ≤ ((p : ℝ) / θ) ^ (θ * k) := Real.rpow_le_rpow_of_exponent_le hpθ_ge_one hu
      _ = Real.exp (θ * k * Real.log ((p : ℝ) / θ)) := by
          rw [Real.rpow_def_of_pos (div_pos hp_pos hθ0), mul_comm]
  have hp_sub : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  calc
    (k.choose u : ℝ) * ((p - 1 : ℕ) : ℝ) ^ u
      ≤ (k.choose u : ℝ) * (p : ℝ) ^ u :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_sub u)
          (Nat.cast_nonneg _)
    _ = ((k.choose u : ℝ) * θ ^ u) * ((p : ℝ) / θ) ^ u := by
        rw [div_pow]; field_simp [pow_ne_zero u hθ0.ne']
    _ ≤ Real.exp (θ * k) * Real.exp (θ * k * Real.log ((p : ℝ) / θ)) :=
        mul_le_mul (hbinom.trans hexp1) hrpow (by positivity) (Real.exp_pos _).le
    _ = Real.exp (θ * k * Real.log (Real.exp 1 * p / θ)) := by
        rw [← Real.exp_add]; congr 1
        rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (div_pos hp_pos hθ0).ne',
          Real.log_exp]
        ring

private lemma log_le_half_self {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / 2 := by
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]; exact Real.log_le_log zero_lt_two Real.exp_one_gt_two.le
  have hsub := Real.log_le_sub_one_of_pos (half_pos hy)
  rw [div_eq_mul_inv, Real.log_mul hy.ne' (by norm_num), Real.log_inv] at hsub
  linarith

/-- Equidistribution of high-rank bilinear forms: if $p \ge 3$ is prime, $c_1, c_2 \in (0, 1/2]$,
$\max_x D_i(x) \le 1 - c_i$, and $t \ne 0$, then a bilinear form `b` of matrix rank $k$ satisfies
$|\mathrm{bias}_{t, (D_1, D_2)}(b)| \le 3 \exp(-c_1 c_2 \pi^2 k / (2 p^2 \log(2 e p / c_1)))$. -/
theorem norm_biasBilin_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁2 : c₁ ≤ 1 / 2) (hc₂ : 0 < c₂) (hc₂2 : c₂ ≤ 1 / 2)
    (D₁ D₂ : PMF (ZMod p)) (hD₁ : ∀ x : ZMod p, (D₁ x).toReal ≤ 1 - c₁)
    (hD₂ : ∀ x : ZMod p, (D₂ x).toReal ≤ 1 - c₂) {n₁ n₂ : ℕ}
    (b : (Fin n₁ → ZMod p) →ₗ[ZMod p] (Fin n₂ → ZMod p) →ₗ[ZMod p] ZMod p)
    {t : ZMod p} (ht : t ≠ 0) :
    ‖biasBilinPMF t D₁ D₂ b‖ ≤
      3 * Real.exp (-(c₁ * c₂ * Real.pi ^ 2 * (bilinRank b : ℝ)) /
        (2 * (p : ℝ) ^ 2 * Real.log (2 * Real.exp 1 * p / c₁))) := by
  set k : ℕ := bilinRank b
  rcases eq_or_ne k 0 with hk0 | hk_ne
  · rw [hk0, Nat.cast_zero, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact (norm_biasBilinPMF_le_one t D₁ D₂ b).trans (by norm_num)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
  have hp_pos : (0 : ℝ) < p := by positivity
  set A : ℝ := 2 * Real.exp 1 * p / c₁
  have hlogA_ge : 2 ≤ Real.log A := by
    have h2p : Real.exp 1 ≤ 2 * (p : ℝ) / c₁ := by
      rw [le_div_iff₀ hc₁]
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
      nlinarith [Real.exp_one_lt_three]
    have hexp2 : Real.exp 2 ≤ A := by
      rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      exact (mul_le_mul_of_nonneg_left h2p (Real.exp_pos 1).le).trans_eq (by simp only [A]; ring)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hexp2
  have hlogA_pos : 0 < Real.log A := by linarith
  set θ : ℝ := c₁ / (2 * Real.log A)
  have hθ_pos : 0 < θ := div_pos hc₁ (by positivity)
  have hθ_le : θ ≤ 1 / 8 := by simp only [θ]; rw [div_le_iff₀ (by positivity)]; linarith
  set u : ℕ := ⌊θ * (k : ℝ)⌋₊
  have hu_le_real : (u : ℝ) ≤ θ * k := Nat.floor_le (by positivity)
  have hu3 : 3 * u ≤ k := by
    have : 3 * (u : ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  have hlt_floor : ∀ m : ℕ, u < m → θ * (k : ℝ) ≤ m := fun m hm ↦ by
    have h1 : θ * (k : ℝ) < (u : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (u : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
    exact (h1.trans_le h2).le
  obtain ⟨f, g, hf_inj, hg_inj, hM_unit⟩ := exists_submatrix_isUnit (bilinMatrix b)
  let f' : Fin k → Fin n₁ := f
  let g' : Fin k → Fin n₂ := g
  have hf'_inj : Function.Injective f' := hf_inj
  have hg'_inj : Function.Injective g' := hg_inj
  classical
  let X : Finset (Fin n₁) := Finset.univ.image f'
  let eX : Fin k ≃ ↥X :=
    { toFun := fun r ↦ ⟨f' r, Finset.mem_image_of_mem f' (Finset.mem_univ r)⟩
      invFun := fun x ↦ (Finset.mem_image.mp x.2).choose
      left_inv := fun r ↦ hf'_inj (Finset.mem_image.mp
        (Finset.mem_image_of_mem f' (Finset.mem_univ r))).choose_spec.2
      right_inv := fun x ↦ Subtype.ext (Finset.mem_image.mp x.2).choose_spec.2 }
  let merge : (Fin k → ZMod p) × (↥Xᶜ → ZMod p) ≃ (Fin n₁ → ZMod p) :=
    { toFun := fun p i ↦
        if hi : i ∈ X then p.1 (eX.symm ⟨i, hi⟩) else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
      invFun := fun x ↦ (fun r ↦ x (f' r), fun s ↦ x s.1)
      left_inv := fun ⟨x₁, x₂⟩ ↦ Prod.ext
        (funext fun r ↦ by
          have hmem : f' r ∈ X := Finset.mem_image_of_mem f' (Finset.mem_univ r)
          dsimp only; rw [dite_eq_left hmem]; exact congrArg x₁ (eX.symm_apply_apply r))
        (funext fun ⟨i, hi⟩ ↦ by simp [Finset.mem_compl.mp hi])
      right_inv := fun x ↦ funext fun i ↦ by
        by_cases hi : i ∈ X
        · dsimp only; rw [dite_eq_left hi]
          exact congrArg x (congrArg Subtype.val (eX.apply_symm_apply ⟨i, hi⟩))
        · simp [hi] }
  have hprod_merge : ∀ (x₁ : Fin k → ZMod p) (x₂ : ↥Xᶜ → ZMod p),
      (∏ i : Fin n₁, ((D₁ (merge (x₁, x₂) i)).toReal : ℂ)) =
        (∏ r : Fin k, ((D₁ (x₁ r)).toReal : ℂ)) *
          (∏ s : ↥Xᶜ, ((D₁ (x₂ s)).toReal : ℂ)) := fun x₁ x₂ ↦ by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ X)]
    congr 1
    · rw [show Finset.univ.filter (· ∈ X) = X by ext; simp, ← Finset.prod_coe_sort X,
        ← eX.prod_comp]
      exact Finset.prod_congr rfl fun r _ ↦ by simp [merge, (eX r).2, eX.symm_apply_apply r]
    · rw [show Finset.univ.filter (fun i ↦ i ∉ X) = Xᶜ by ext; simp, ← Finset.prod_coe_sort Xᶜ]
      exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [merge, Finset.mem_compl.mp hi]
  have hinner_bound : ∀ x₂ : ↥Xᶜ → ZMod p,
      ‖∑ x₁ : Fin k → ZMod p,
          (∏ r : Fin k, ((D₁ (x₁ r)).toReal : ℂ)) * biasPMF t D₂ (b (merge (x₁, x₂)))‖ ≤
        3 * Real.exp (-(c₁ * c₂ * π ^ 2 * (k : ℝ)) / (2 * (p : ℝ) ^ 2 * Real.log A)) := by
    intro x₂
    let M₀ : Matrix (Fin k) (Fin k) (ZMod p) := (bilinMatrix b).submatrix f' g'
    let aMap : (Fin k → ZMod p) → (Fin k → ZMod p) := fun x₁ s ↦
      b (merge (x₁, x₂)) (Pi.single (g' s) 1)
    have haMap_eq : ∀ x₁ : Fin k → ZMod p, aMap x₁ = M₀ᵀ.mulVec x₁ + aMap 0 := fun x₁ ↦ by
      have hmerge_split : merge (x₁, x₂) = merge (x₁, 0) + merge (0, x₂) := by
        ext i; by_cases hi : i ∈ X <;> simp [merge, hi]
      have hmerge_x1 : merge (x₁, 0) = ∑ r : Fin k, x₁ r • Pi.single (f' r) 1 := by
        ext i; rw [Finset.sum_apply]; simp_rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hi : i ∈ X
        · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hi; subst hr
          have hmem : f' r ∈ X := Finset.mem_image_of_mem f' (Finset.mem_univ r)
          rw [Finset.sum_eq_single r]
          · dsimp only [merge, Equiv.coe_fn_mk]; rw [dite_eq_left hmem, ite_eq_left rfl, mul_one]
            exact congrArg x₁ (eX.symm_apply_apply r)
          · intro r' _ hr'; simp [show f' r ≠ f' r' from fun h ↦ hr' (hf'_inj h.symm)]
          · exact fun h ↦ (h (Finset.mem_univ r)).elim
        · dsimp only [merge, Equiv.coe_fn_mk]; rw [dite_eq_right hi]
          change (0 : ZMod p) = _
          exact (Finset.sum_eq_zero fun r _ ↦ by
            simp [show i ≠ f' r from fun h ↦ hi (h ▸ Finset.mem_image_of_mem f'
              (Finset.mem_univ r))]).symm
      ext s
      simp only [aMap, hmerge_split, map_add, LinearMap.add_apply, Pi.add_apply]
      congr 1
      rw [hmerge_x1, map_sum, LinearMap.sum_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun r _ ↦ by
        simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.transpose_apply]
        dsimp only [M₀]
        rw [Matrix.submatrix_apply, bilinMatrix_apply, mul_comm]
    have haMap_inj : Function.Injective aMap := fun v w hvw ↦ by
      rw [haMap_eq v, haMap_eq w] at hvw
      exact (Matrix.mulVec_injective_iff_isUnit (A := M₀ᵀ)).mpr hM_unit (add_right_cancel hvw)
    let isLow : (Fin k → ZMod p) → Prop := fun x₁ ↦
      (Finset.univ.filter (fun s : Fin k ↦ aMap x₁ s ≠ 0)).card ≤ u
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isLow]
    refine (norm_add_le _ _).trans ?_
    have hlow_term : ‖∑ x₁ ∈ Finset.univ.filter isLow,
        (∏ r : Fin k, ((D₁ (x₁ r)).toReal : ℂ)) * biasPMF t D₂ (b (merge (x₁, x₂)))‖ ≤
        2 * Real.exp (-c₁ * (k : ℝ) / 4) := by
      have hcard_low : (Finset.univ.filter isLow).card ≤
          ∑ j ∈ Finset.range (u + 1), k.choose j * (p - 1) ^ j := by
        rw [← Finset.card_image_of_injective _ haMap_inj]
        refine (Finset.card_le_card fun v hv ↦ ?_).trans card_support_le_eq_sum
        rcases Finset.mem_image.mp hv with ⟨x₁, hx₁, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx₁).2⟩
      have hcomb : ((Finset.univ.filter isLow).card : ℝ) ≤
          2 * Real.exp (θ * (k : ℝ) * Real.log (Real.exp 1 * p / θ)) := by
        have hnat := hcard_low.trans (sum_choose_mul_pow_le hp hu3)
        have hreal : ((Finset.univ.filter isLow).card : ℝ) ≤
            2 * ((k.choose u : ℝ) * ((p - 1 : ℕ) : ℝ) ^ u) :=
          (Nat.cast_le.mpr hnat).trans_eq (by push_cast; ring)
        exact hreal.trans (mul_le_mul_of_nonneg_left
          (choose_mul_pow_le_exp hp hθ_pos (by linarith) hu_le_real) zero_le_two)
      have hwt : ∀ x₁ : Fin k → ZMod p,
          ‖(∏ r : Fin k, ((D₁ (x₁ r)).toReal : ℂ)) * biasPMF t D₂ (b (merge (x₁, x₂)))‖ ≤
            Real.exp (-c₁ * (k : ℝ)) := fun x₁ ↦ by
        rw [norm_mul, norm_prod]
        have h1 : ∏ r : Fin k, ‖((D₁ (x₁ r)).toReal : ℂ)‖ ≤ (1 - c₁) ^ k := by
          calc
            ∏ r : Fin k, ‖((D₁ (x₁ r)).toReal : ℂ)‖
              = ∏ r : Fin k, (D₁ (x₁ r)).toReal := Finset.prod_congr rfl fun _ _ ↦ by
                  rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
            _ ≤ ∏ _ : Fin k, (1 - c₁) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun _ _ ↦ hD₁ _
            _ = (1 - c₁) ^ k := by simp
        have h2 : (1 - c₁) ^ k ≤ Real.exp (-c₁ * (k : ℝ)) :=
          (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c₁)] :
            1 - c₁ ≤ Real.exp (-c₁)) k).trans_eq (by rw [← Real.exp_nat_mul, mul_comm])
        exact (mul_le_of_le_one_right (by positivity)
          (norm_biasPMF_le_one t D₂ (b (merge (x₁, x₂))))).trans (h1.trans h2)
      have hexp_quarter : Real.exp (-c₁ * (k : ℝ)) *
          Real.exp (θ * (k : ℝ) * Real.log (Real.exp 1 * p / θ)) ≤
          Real.exp (-c₁ * (k : ℝ) / 4) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        rw [show Real.exp 1 * (p : ℝ) / θ = A * Real.log A by simp only [θ, A]; field_simp,
          Real.log_mul (by positivity) hlogA_pos.ne']
        have hll := log_le_half_self hlogA_pos
        have hθ_simp : θ * (k : ℝ) * (Real.log A + Real.log (Real.log A)) ≤
            3 / 4 * c₁ * (k : ℝ) := by
          calc
            θ * (k : ℝ) * (Real.log A + Real.log (Real.log A))
              ≤ θ * (k : ℝ) * (3 / 2 * Real.log A) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 3 / 4 * c₁ * (k : ℝ) := by simp only [θ]; field_simp; ring
        linarith
      calc
        ‖∑ x₁ ∈ Finset.univ.filter isLow,
            (∏ r : Fin k, ((D₁ (x₁ r)).toReal : ℂ)) * biasPMF t D₂ (b (merge (x₁, x₂)))‖
          ≤ ∑ _ ∈ Finset.univ.filter isLow, Real.exp (-c₁ * (k : ℝ)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun x₁ _ ↦ hwt x₁)
        _ = ((Finset.univ.filter isLow).card : ℝ) * Real.exp (-c₁ * (k : ℝ)) := by simp
        _ ≤ 2 * (Real.exp (-c₁ * (k : ℝ)) *
              Real.exp (θ * (k : ℝ) * Real.log (Real.exp 1 * p / θ))) := by
            nlinarith [Real.exp_pos (-c₁ * (k : ℝ))]
        _ ≤ 2 * Real.exp (-c₁ * (k : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hexp_quarter zero_le_two
    have hhigh_term : ‖∑ x₁ ∈ Finset.univ.filter (fun x₁ ↦ ¬ isLow x₁),
        (∏ r : Fin k, ((D₁ (x₁ r)).toReal : ℂ)) * biasPMF t D₂ (b (merge (x₁, x₂)))‖ ≤
        Real.exp (-(c₁ * c₂ * π ^ 2 * (k : ℝ)) / (2 * (p : ℝ) ^ 2 * Real.log A)) := by
      set B_hi : ℝ := Real.exp (-(c₁ * c₂ * π ^ 2 * (k : ℝ)) / (2 * (p : ℝ) ^ 2 * Real.log A))
      have hpt : ∀ x₁ ∈ Finset.univ.filter (fun x₁ ↦ ¬ isLow x₁),
          ‖biasPMF t D₂ (b (merge (x₁, x₂)))‖ ≤ B_hi := by
        intro x₁ hx₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isLow, not_le] at hx₁
        have hrk_ge : (Finset.univ.filter (fun s : Fin k ↦ aMap x₁ s ≠ 0)).card ≤
            linearFormRank (b (merge (x₁, x₂))) := by
          rw [linearFormRank_def, ← Finset.card_image_of_injective _ hg'_inj]
          refine Finset.card_le_card fun j hj ↦ ?_
          rcases Finset.mem_image.mp hj with ⟨s, hs, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
        have htheta_le : θ * (k : ℝ) ≤ (linearFormRank (b (merge (x₁, x₂))) : ℝ) :=
          hlt_floor _ (hx₁.trans_le hrk_ge)
        refine (norm_biasPMF_linearForm_le_exp hp hc₂ D₂ hD₂ (b (merge (x₁, x₂))) ht).trans ?_
        refine Real.exp_le_exp.mpr ?_
        rw [← show -c₂ * π ^ 2 * (θ * (k : ℝ)) / (p : ℝ) ^ 2 =
            -(c₁ * c₂ * π ^ 2 * (k : ℝ)) / (2 * (p : ℝ) ^ 2 * Real.log A) by
          simp only [θ]; field_simp]
        rw [div_le_div_iff_of_pos_right (by positivity)]
        exact mul_le_mul_of_nonpos_left htheta_le (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hc₂.le) (sq_nonneg Real.pi))
      calc
        ‖∑ x₁ ∈ Finset.univ.filter (fun x₁ ↦ ¬ isLow x₁),
            (∏ r : Fin k, ((D₁ (x₁ r)).toReal : ℂ)) * biasPMF t D₂ (b (merge (x₁, x₂)))‖
          ≤ ∑ x₁ ∈ Finset.univ.filter (fun x₁ ↦ ¬ isLow x₁),
              (∏ r : Fin k, (D₁ (x₁ r)).toReal) * B_hi := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x₁ hx₁ ↦ ?_)
            rw [norm_mul, norm_prod]
            have hp1 : ∏ r : Fin k, ‖((D₁ (x₁ r)).toReal : ℂ)‖ =
                ∏ r : Fin k, (D₁ (x₁ r)).toReal := Finset.prod_congr rfl fun _ _ ↦ by
              rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
            rw [hp1]
            exact mul_le_mul_of_nonneg_left (hpt x₁ hx₁)
              (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        _ ≤ (∑ x₁ : Fin k → ZMod p, ∏ r : Fin k, (D₁ (x₁ r)).toReal) * B_hi := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
                Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Real.exp_pos _).le
        _ = B_hi := by
            rw [← Fintype.prod_sum fun (_ : Fin k) (v : ZMod p) ↦ (D₁ v).toReal]
            simp [sum_pmf_toReal_eq_one]
    have hexp_cmp : Real.exp (-c₁ * (k : ℝ) / 4) ≤
        Real.exp (-(c₁ * c₂ * π ^ 2 * (k : ℝ)) / (2 * (p : ℝ) ^ 2 * Real.log A)) := by
      refine Real.exp_le_exp.mpr ?_
      have hp9 : (9 : ℝ) ≤ (p : ℝ) ^ 2 := by
        have : (3 : ℝ) ≤ p := by exact_mod_cast hp
        nlinarith
      have hpi16 : π ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
      have hc2pi : c₂ * π ^ 2 * 4 ≤ 32 := by nlinarith
      have hp_log : 36 ≤ 2 * (p : ℝ) ^ 2 * Real.log A := by nlinarith
      have hprod_le : c₁ * c₂ * π ^ 2 * (k : ℝ) * 4 ≤
          c₁ * (k : ℝ) * (2 * (p : ℝ) ^ 2 * Real.log A) := by
        calc
          c₁ * c₂ * π ^ 2 * (k : ℝ) * 4 = (c₁ * (k : ℝ)) * (c₂ * π ^ 2 * 4) := by ring
          _ ≤ (c₁ * (k : ℝ)) * (2 * (p : ℝ) ^ 2 * Real.log A) :=
              mul_le_mul_of_nonneg_left (hc2pi.trans (by linarith)) (by positivity)
      have hdiv : (c₁ * c₂ * π ^ 2 * (k : ℝ)) / (2 * (p : ℝ) ^ 2 * Real.log A) ≤
          c₁ * (k : ℝ) / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; exact hprod_le
      have hneg1 : -(c₁ * c₂ * π ^ 2 * (k : ℝ)) / (2 * (p : ℝ) ^ 2 * Real.log A) =
          -((c₁ * c₂ * π ^ 2 * (k : ℝ)) / (2 * (p : ℝ) ^ 2 * Real.log A)) := by ring
      have hneg2 : -c₁ * (k : ℝ) / 4 = -(c₁ * (k : ℝ) / 4) := by ring
      linarith
    linarith
  rw [biasBilinPMF_eq_sum_biasPMF, ← merge.sum_comp]
  simp_rw [Fintype.sum_prod_type_right, hprod_merge, mul_comm (∏ r : Fin k, _), mul_assoc,
    ← Finset.mul_sum]
  set B_tot : ℝ := 3 * Real.exp (-(c₁ * c₂ * π ^ 2 * (k : ℝ)) / (2 * (p : ℝ) ^ 2 * Real.log A))
  refine (calc
    ‖∑ x₂ : ↥Xᶜ → ZMod p, (∏ s : ↥Xᶜ, ((D₁ (x₂ s)).toReal : ℂ)) *
        ∑ x₁ : Fin k → ZMod p,
          (∏ r : Fin k, ((D₁ (x₁ r)).toReal : ℂ)) * biasPMF t D₂ (b (merge (x₁, x₂)))‖
      ≤ ∑ x₂ : ↥Xᶜ → ZMod p, (∏ s : ↥Xᶜ, (D₁ (x₂ s)).toReal) * B_tot := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x₂ _ ↦ ?_)
        rw [norm_mul, norm_prod]
        have hp2 : ∏ s : ↥Xᶜ, ‖((D₁ (x₂ s)).toReal : ℂ)‖ = ∏ s : ↥Xᶜ, (D₁ (x₂ s)).toReal :=
          Finset.prod_congr rfl fun _ _ ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        rw [hp2]
        exact mul_le_mul_of_nonneg_left (hinner_bound x₂)
          (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    _ = B_tot := by
        rw [← Finset.sum_mul, ← Fintype.prod_sum fun (_ : ↥Xᶜ) (v : ZMod p) ↦ (D₁ v).toReal]
        simp [sum_pmf_toReal_eq_one]).trans_eq ?_
  dsimp only [B_tot, A, k]; congr 2; ring

private lemma multilinearTwo_eq_bilin {p : ℕ} [Fact p.Prime] {X : Fin 2 → Type*}
    [∀ i, Fintype (X i)] (t : ZMod p) (D : Fin 2 → PMF (ZMod p))
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin 2 ↦ X i → ZMod p) (ZMod p)) :
    ∃ b : (Fin (Fintype.card (X 0)) → ZMod p) →ₗ[ZMod p]
        (Fin (Fintype.card (X 1)) → ZMod p) →ₗ[ZMod p] ZMod p,
      biasMultilinearPMF t D m = biasBilinPMF t (D 0) (D 1) b ∧
        PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap m) = bilinRank b := by
  classical
  let e₀ : Fin (Fintype.card (X 0)) ≃ X 0 := (Fintype.equivFin (X 0)).symm
  let e₁ : Fin (Fintype.card (X 1)) ≃ X 1 := (Fintype.equivFin (X 1)).symm
  let mkVec : (Fin (Fintype.card (X 0)) → ZMod p) → (Fin (Fintype.card (X 1)) → ZMod p) →
      (∀ i : Fin 2, X i → ZMod p) :=
    fun x y ↦ Fin.cons (x ∘ e₀.symm) (Fin.cons (y ∘ e₁.symm) finZeroElim)
  have hup0 : ∀ x z y, mkVec z y = Function.update (mkVec x y) 0 (z ∘ e₀.symm) := fun _ _ _ ↦ by
    ext i; fin_cases i <;> rfl
  have hup1 : ∀ x y z, mkVec x z = Function.update (mkVec x y) 1 (z ∘ e₁.symm) := fun _ _ _ ↦ by
    ext i; fin_cases i <;> rfl
  let b : (Fin (Fintype.card (X 0)) → ZMod p) →ₗ[ZMod p]
      (Fin (Fintype.card (X 1)) → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun x ↦
        { toFun := fun y ↦ m (mkVec x y)
          map_add' := fun y₁ y₂ ↦ by
            rw [hup1 x y₁ (y₁ + y₂), show (y₁ + y₂) ∘ e₁.symm = (y₁ ∘ e₁.symm) + (y₂ ∘ e₁.symm)
              from rfl, m.map_update_add, ← hup1 x y₁ y₁, ← hup1 x y₁ y₂]
          map_smul' := fun c y ↦ by
            rw [hup1 x y (c • y), show (c • y) ∘ e₁.symm = c • (y ∘ e₁.symm) from rfl,
              m.map_update_smul, RingHom.id_apply, ← hup1 x y y] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [hup0 x₁ (x₁ + x₂) y, show (x₁ + x₂) ∘ e₀.symm = (x₁ ∘ e₀.symm) + (x₂ ∘ e₀.symm)
          from rfl, m.map_update_add, ← hup0 x₁ x₁ y, ← hup0 x₁ x₂ y]
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [hup0 x (c • x) y, show (c • x) ∘ e₀.symm = c • (x ∘ e₀.symm) from rfl,
          m.map_update_smul, RingHom.id_apply, ← hup0 x x y] }
  refine ⟨b, ?_, ?_⟩
  · rw [biasMultilinearPMF_def, biasBilinPMF_def]
    let eAll : ((Fin (Fintype.card (X 0)) → ZMod p) × (Fin (Fintype.card (X 1)) → ZMod p)) ≃
        (∀ i : Fin 2, X i → ZMod p) :=
      { toFun := fun p ↦ mkVec p.1 p.2
        invFun := fun z ↦ (z 0 ∘ e₀, z 1 ∘ e₁)
        left_inv := fun ⟨x, y⟩ ↦ Prod.ext (funext fun i ↦ by simp [mkVec])
          (funext fun j ↦ by simp [mkVec])
        right_inv := fun z ↦ funext fun i ↦ by
          fin_cases i <;> exact funext fun u ↦ by simp [mkVec] }
    rw [← eAll.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1; rw [Fin.prod_univ_two]; congr 1
    · exact (e₀.prod_comp (fun u : X 0 ↦ ((D 0 (x (e₀.symm u))).toReal : ℂ))).symm.trans
        (Finset.prod_congr rfl fun _ _ ↦ by simp)
    · exact (e₁.prod_comp (fun v : X 1 ↦ ((D 1 (y (e₁.symm v))).toReal : ℂ))).symm.trans
        (Finset.prod_congr rfl fun _ _ ↦ by simp)
  · rw [TensorRank.partitionRank_two_eq_matrix_rank_pi, bilinRank_def]
    have hmat : (Matrix.of fun (i : X 0) (j : X 1) ↦
        TensorRank.ofMultilinearMap m (Fin.cons i (Fin.cons j finZeroElim))).submatrix e₀ e₁ =
        bilinMatrix b := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, TensorRank.ofMultilinearMap_apply,
        bilinMatrix_apply, b, LinearMap.coe_mk, AddHom.coe_mk, mkVec]
      congr 1; funext r; fin_cases r
      · ext u; simp [Pi.single_apply, e₀.symm_apply_eq]
      · ext v; simp [Pi.single_apply, e₁.symm_apply_eq]
    rw [← hmat, Matrix.rank_submatrix]

/-- Order-$2$ `MultilinearMap` version of `norm_biasBilin_le`, bounding `biasMultilinearPMF` in
terms of `PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap m)`. -/
theorem norm_biasMultilinearPMF_two_le {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁2 : c₁ ≤ 1 / 2) (hc₂ : 0 < c₂) (hc₂2 : c₂ ≤ 1 / 2)
    {X : Fin 2 → Type*} [∀ i, Fintype (X i)] (D : Fin 2 → PMF (ZMod p))
    (hD₁ : ∀ x : ZMod p, (D 0 x).toReal ≤ 1 - c₁)
    (hD₂ : ∀ x : ZMod p, (D 1 x).toReal ≤ 1 - c₂)
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin 2 ↦ X i → ZMod p) (ZMod p))
    {t : ZMod p} (ht : t ≠ 0) :
    ‖biasMultilinearPMF t D m‖ ≤
      3 * Real.exp (-(c₁ * c₂ * Real.pi ^ 2 *
        (PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap m) : ℝ)) /
        (2 * (p : ℝ) ^ 2 * Real.log (2 * Real.exp 1 * p / c₁))) := by
  obtain ⟨b, hb, hr⟩ := multilinearTwo_eq_bilin t D m
  rw [hb, hr]
  exact norm_biasBilin_le hp hc₁ hc₁2 hc₂ hc₂2 (D 0) (D 1) hD₁ hD₂ b ht

/-- Explicit bilinear rank upper bound $K_{p, c_1, c_2}(\varepsilon) =
2 c_1^{-1} c_2^{-1} \pi^{-2} p^2 \log(2 e p / c_1) \log(3 / \varepsilon)$. -/
noncomputable def bilinRankBound (p : ℕ) (c₁ c₂ ε : ℝ) : ℝ :=
  2 * c₁⁻¹ * c₂⁻¹ * Real.pi⁻¹ ^ 2 * (p : ℝ) ^ 2 *
    Real.log (2 * Real.exp 1 * p / c₁) * Real.log (3 / ε)

lemma bilinRankBound_def (p : ℕ) (c₁ c₂ ε : ℝ) :
    bilinRankBound p c₁ c₂ ε =
      2 * c₁⁻¹ * c₂⁻¹ * Real.pi⁻¹ ^ 2 * (p : ℝ) ^ 2 *
        Real.log (2 * Real.exp 1 * p / c₁) * Real.log (3 / ε) := by rfl

/-- Contrapositive bilinear rank bound: if $|\mathrm{bias}_{t, (D_1, D_2)}(b)| \ge \varepsilon > 0$
for some $t \ne 0$, then $\mathrm{rk}(b) \le K_{p, c_1, c_2}(\varepsilon)$. -/
theorem bilinRank_le_of_bias_ge {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁2 : c₁ ≤ 1 / 2) (hc₂ : 0 < c₂) (hc₂2 : c₂ ≤ 1 / 2)
    (D₁ D₂ : PMF (ZMod p)) (hD₁ : ∀ x : ZMod p, (D₁ x).toReal ≤ 1 - c₁)
    (hD₂ : ∀ x : ZMod p, (D₂ x).toReal ≤ 1 - c₂) {ε : ℝ} (hε : 0 < ε) {n₁ n₂ : ℕ}
    (b : (Fin n₁ → ZMod p) →ₗ[ZMod p] (Fin n₂ → ZMod p) →ₗ[ZMod p] ZMod p)
    {t : ZMod p} (ht : t ≠ 0) (hbias : ε ≤ ‖biasBilinPMF t D₁ D₂ b‖) :
    (bilinRank b : ℝ) ≤ bilinRankBound p c₁ c₂ ε := by
  have hle := hbias.trans (norm_biasBilin_le hp hc₁ hc₁2 hc₂ hc₂2 D₁ D₂ hD₁ hD₂ b ht)
  set A : ℝ := 2 * Real.exp 1 * p / c₁
  have hlogA_pos : 0 < Real.log A := by
    refine Real.log_pos ?_
    rw [one_lt_div hc₁]
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith [Real.exp_one_gt_two]
  set E : ℝ := (c₁ * c₂ * π ^ 2 * (bilinRank b : ℝ)) / (2 * (p : ℝ) ^ 2 * Real.log A)
  have hdiv : ε / 3 ≤ Real.exp (-E) := by
    rw [neg_div] at hle; linarith
  have hexp_inv : Real.exp E ≤ 3 / ε := by
    rw [Real.exp_neg] at hdiv
    have h1 := inv_anti₀ (div_pos hε zero_lt_three) hdiv
    rwa [inv_inv, inv_div] at h1
  have hE_le : E ≤ Real.log (3 / ε) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos E) hexp_inv
  have hp_pos : (0 : ℝ) < p := by positivity
  have hden_pos : 0 < 2 * (p : ℝ) ^ 2 * Real.log A := by positivity
  have hmul := (div_le_iff₀ hden_pos).mp hE_le
  have hnum_pos : 0 < c₁ * c₂ * π ^ 2 := by positivity
  rw [bilinRankBound_def]
  rw [show c₁ * c₂ * π ^ 2 * (bilinRank b : ℝ) = (bilinRank b : ℝ) * (c₁ * c₂ * π ^ 2) by ring]
    at hmul
  refine ((le_div_iff₀ hnum_pos).mpr hmul).trans_eq ?_
  simp only [A]
  field_simp [hc₁.ne', hc₂.ne', Real.pi_pos.ne']

/-- Order-$2$ `MultilinearMap` version of `bilinRank_le_of_bias_ge`. -/
theorem multilinearRankTwo_le_of_bias_ge {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁2 : c₁ ≤ 1 / 2) (hc₂ : 0 < c₂) (hc₂2 : c₂ ≤ 1 / 2)
    {X : Fin 2 → Type*} [∀ i, Fintype (X i)] (D : Fin 2 → PMF (ZMod p))
    (hD₁ : ∀ x : ZMod p, (D 0 x).toReal ≤ 1 - c₁)
    (hD₂ : ∀ x : ZMod p, (D 1 x).toReal ≤ 1 - c₂) {ε : ℝ} (hε : 0 < ε)
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin 2 ↦ X i → ZMod p) (ZMod p))
    {t : ZMod p} (ht : t ≠ 0) (hbias : ε ≤ ‖biasMultilinearPMF t D m‖) :
    (PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap m) : ℝ) ≤
      bilinRankBound p c₁ c₂ ε := by
  obtain ⟨b, hb, hr⟩ := multilinearTwo_eq_bilin t D m
  rw [hr]
  exact bilinRank_le_of_bias_ge hp hc₁ hc₁2 hc₂ hc₂2 (D 0) (D 1) hD₁ hD₂ hε b ht (hb ▸ hbias)

end BilinearForms

end Papers.arxiv_2209_04932
