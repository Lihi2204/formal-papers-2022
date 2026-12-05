module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Takanobu
   Taira, "Moduli spaces for PT-regularized solitons", arXiv:2208.03199 (v1),
   https://arxiv.org/abs/2208.03199, DOI: https://doi.org/10.1007/JHEP10(2022)109. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Contour.RectangularResidue
public import Papers.arxiv_2208_03199.OneSoliton

import PaperLib.Analysis.Contour.HigherOrderPole
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Type-I Bullough–Dodd One-Soliton Moduli Metrics, Reduced Lagrangian, Energy, and Expectations

Exact Section 3.1 moduli-space metric, reduced potential, reduced Euler–Lagrange solution,
2D complex-modulus metric degeneracy, finite real field energy, and exact position expectation
values for the `\mathcal{PT}`-regularized Type-I Bullough–Dodd one-soliton family of
`arXiv:2208.03199v1` under standard Lean axioms (`NHModuli.tex:144-178`).

## Formalization Notes

In `NHModuli.tex:174`, the printed expectation `-\frac{1}{k}(\sqrt{k^2 - 3}\,t - \beta)` omits the
`\mathcal{PT}`-shift `-2\pi i / 3` (`-\pi i / 3` for `\varphi_I^-`) and carries the opposite sign
on `\beta`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex Filter MeasureTheory Set
open scoped Real Interval Topology

/-! ### Strip Geometry, Periodicity, Decay, and Zero Locus -/

private def stripU : Set ℂ := {z : ℂ | 0 < z.im ∧ z.im < 3 * Real.pi}

private def polesOf (σ : ℂ) : Finset ℂ :=
  if σ = 1 then {2 * (Real.pi : ℂ) * I, (Real.arcosh 2 : ℂ) + (Real.pi : ℂ) * I,
      -(Real.arcosh 2 : ℂ) + (Real.pi : ℂ) * I}
  else {(Real.pi : ℂ) * I, (Real.arcosh 2 : ℂ) + 2 * (Real.pi : ℂ) * I,
      -(Real.arcosh 2 : ℂ) + 2 * (Real.pi : ℂ) * I}

private lemma isOpen_stripU : IsOpen stripU :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

private lemma stripIcc_subset_stripU {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    {z : ℂ | z.im ∈ Icc b₀ (b₀ + 2 * Real.pi)} ⊆ stripU := fun _ hz ↦
  ⟨lt_of_lt_of_le hb₀.1 hz.1, lt_of_le_of_lt hz.2 (by linarith [hb₀.2])⟩

private lemma polesOf_im_mem {σ : ℂ} {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    ∀ s ∈ polesOf σ, b₀ < s.im ∧ s.im < b₀ + 2 * Real.pi := fun s hs ↦ by
  have him : s.im = Real.pi ∨ s.im = 2 * Real.pi := by
    dsimp only [polesOf] at hs; split_ifs at hs <;> simp only [Finset.mem_insert,
      Finset.mem_singleton] at hs <;> rcases hs with rfl | rfl | rfl <;> simp
  rcases him with h | h <;> rw [h] <;>
    exact ⟨by linarith [hb₀.1, hb₀.2, Real.pi_pos], by linarith [hb₀.1, hb₀.2, Real.pi_pos]⟩

private lemma oneSolitonLogDeriv_sq_periodic (σ z : ℂ) :
    (oneSolitonLogDeriv σ (z + 2 * (Real.pi : ℂ) * I)) ^ 2 = (oneSolitonLogDeriv σ z) ^ 2 := by
  have hs : Complex.sinh (z + 2 * (Real.pi : ℂ) * I) = Complex.sinh z := by
    rw [show z + 2 * (Real.pi : ℂ) * I = z + ((2 * Real.pi : ℝ) : ℂ) * I by push_cast; ring,
      Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, Real.sin_two_pi, Real.cos_two_pi]; simp
  rw [oneSolitonLogDeriv_apply, oneSolitonLogDeriv_apply, hs,
    show z + 2 * (Real.pi : ℂ) * I = z + 2 * Real.pi * I from rfl, Complex.cosh_periodic]

private lemma norm_oneSolitonLogDeriv_sq_le {σ : ℂ} (hσ : σ ^ 2 = 1) {x y : ℝ} (hx : 4 ≤ |x|) :
    ‖(oneSolitonLogDeriv σ ((x : ℂ) + (y : ℂ) * I)) ^ 2‖ ≤ 36864 * Real.exp (-2 * |x|) := by
  have hσn : ‖σ‖ = 1 := by rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hzre : z.re = x := by simp [z]
  have hexp4 : 16 ≤ Real.exp |x| := by
    have hp := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 4
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp.trans (Real.exp_le_exp.mpr hx)
  have hsh : ‖Complex.sinh z‖ ≤ Real.exp |x| := by
    have h := norm_sub_le (Complex.exp z) (Complex.exp (-z))
    rw [← Complex.two_sinh, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_exp,
      Complex.norm_exp, neg_re, hzre] at h
    linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]
  have hch : Real.exp |x| / 4 ≤ ‖Complex.cosh z‖ := by
    have hinv : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
    have hdiff : Real.exp |x| - Real.exp (-|x|) ≤ 2 * ‖Complex.cosh z‖ := by
      have h2ch : 2 * ‖Complex.cosh z‖ = ‖Complex.exp z + Complex.exp (-z)‖ := by
        rw [← Complex.two_cosh, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      rw [h2ch]
      rcases le_total 0 x with h | h
      · have hn := norm_sub_norm_le (Complex.exp z) (-Complex.exp (-z))
        rw [sub_neg_eq_add, norm_neg, Complex.norm_exp, Complex.norm_exp, neg_re, hzre] at hn
        rwa [abs_of_nonneg h]
      · have hn := norm_sub_norm_le (Complex.exp (-z)) (-Complex.exp z)
        rw [sub_neg_eq_add, norm_neg, Complex.norm_exp, Complex.norm_exp, neg_re, hzre,
          add_comm] at hn; rwa [abs_of_nonpos h, neg_neg]
    linarith [hexp4, hinv, hdiff]
  have hclb : ∀ a : ℂ, ‖a‖ ≤ 2 → Real.exp |x| / 8 ≤ ‖Complex.cosh z + a‖ := fun a ha ↦ by
    have h := norm_sub_norm_le (Complex.cosh z) (-a); rw [sub_neg_eq_add, norm_neg] at h
    linarith [hexp4, hch, ha, h]
  have hnum : ‖-3 * σ * Complex.sinh z‖ ≤ 3 * Real.exp |x| := by
    rw [norm_mul, norm_mul, norm_neg, show ‖(3 : ℂ)‖ = 3 by norm_num, hσn, mul_one]
    exact mul_le_mul_of_nonneg_left hsh (by norm_num)
  have hden : (Real.exp |x| / 8) ^ 2 ≤ ‖(Complex.cosh z + 2 * σ) * (Complex.cosh z - σ)‖ := by
    rw [norm_mul, sq, sub_eq_add_neg]; exact mul_le_mul
      (hclb (2 * σ) (by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hσn]; norm_num))
      (hclb (-σ) (by rw [norm_neg, hσn]; norm_num)) (by positivity) (by positivity)
  have hlog : ‖oneSolitonLogDeriv σ z‖ ≤ 192 * Real.exp (-|x|) := by
    rw [oneSolitonLogDeriv_apply, norm_div]
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
      (by rw [Real.exp_neg]; field_simp [(Real.exp_pos |x|).ne']; ring)
  rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hlog 2).trans_eq
    (by rw [mul_pow, ← Real.exp_nat_mul]; norm_num)

private lemma strip_decay_on_Icc {σ : ℂ} (hσ : σ ^ 2 = 1) (k : ℕ) (y₁ y₂ : ℝ) (hy₁ : 0 ≤ y₁)
    (hy₂ : y₂ ≤ 3 * Real.pi) : ∃ R₀ C α : ℝ, 0 ≤ R₀ ∧ 0 ≤ C ∧ 0 < α ∧ ∀ x y : ℝ, R₀ ≤ |x| →
      y ∈ Icc y₁ y₂ → ‖((x : ℂ) + (y : ℂ) * I) ^ k *
        (oneSolitonLogDeriv σ ((x : ℂ) + (y : ℂ) * I)) ^ 2‖ ≤ C * Real.exp (-α * |x|) := by
  have hlim : Tendsto (fun r : ℝ ↦ (r + 3 * Real.pi) ^ k * Real.exp (-r)) atTop (𝓝 0) := by
    simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_atTop_add_const_right _ (3 * Real.pi) tendsto_id)).const_mul
        (Real.exp (3 * Real.pi))).congr (fun r ↦ by
      dsimp only [Function.comp_def, id_eq]; rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring : ∀ r : ℝ, _ = (r + 3 * Real.pi) ^ k * Real.exp (-r))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max 4 R₁, 36864, 1, by positivity, by positivity, zero_lt_one, fun x y hx hy ↦ ?_⟩
  have hy' : |y| ≤ 3 * Real.pi :=
    abs_le.mpr ⟨by linarith [hy₁.trans hy.1, Real.pi_pos], hy.2.trans hy₂⟩
  have hz : ‖(x : ℂ) + (y : ℂ) * I‖ ≤ |x| + 3 * Real.pi :=
    (norm_add_le _ _).trans (by simpa using add_le_add_right hy' |x|)
  have h1 := hR₁ |x| ((le_max_right 4 R₁).trans hx)
  rw [norm_mul, norm_pow, show (-1 * |x| : ℝ) = -|x| by ring]
  calc ‖(x : ℂ) + (y : ℂ) * I‖ ^ k * ‖(oneSolitonLogDeriv σ ((x : ℂ) + (y : ℂ) * I)) ^ 2‖
      ≤ (|x| + 3 * Real.pi) ^ k * (36864 * Real.exp (-2 * |x|)) := mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) hz k) (norm_oneSolitonLogDeriv_sq_le hσ
          ((le_max_left 4 R₁).trans hx)) (norm_nonneg _) (by positivity)
    _ = 36864 * ((|x| + 3 * Real.pi) ^ k * Real.exp (-|x|)) * Real.exp (-|x|) := by
        rw [show (-2 * |x| : ℝ) = -|x| + -|x| by ring, Real.exp_add]; ring
    _ ≤ 36864 * Real.exp (-|x|) := by nlinarith [Real.exp_pos (-|x|)]

private lemma cosh_arcosh_two : Complex.cosh (Real.arcosh 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_cosh, Real.cosh_arcosh (by norm_num)]; norm_num

private lemma cosh_eq_real_in_stripU {z : ℂ} (hz : z ∈ stripU) {c : ℝ} (hc1 : 1 ≤ |c|)
    (hc : Complex.cosh z = (c : ℂ)) :
    (z.im = Real.pi ∧ Real.cosh z.re = -c ∧ c < 0) ∨
      (z.im = 2 * Real.pi ∧ Real.cosh z.re = c ∧ 0 < c) := by
  have heq : Complex.cosh z = (Real.cosh z.re : ℂ) * (Real.cos z.im : ℂ) +
      (Real.sinh z.re : ℂ) * ((Real.sin z.im : ℂ) * I) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin]
  have hre0 : Real.cosh z.re * Real.cos z.im = c := by
    have h := congrArg re (heq.symm.trans hc)
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_im] at h; linarith
  have him0 : Real.sinh z.re * Real.sin z.im = 0 := by
    have h := congrArg im (heq.symm.trans hc)
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] at h; linarith
  have hsin0 : Real.sin z.im = 0 := by
    rcases eq_or_ne (Real.sinh z.re) 0 with hsh | hsh
    · have hch1 : Real.cosh z.re = 1 := by
        have := Real.cosh_sq_sub_sinh_sq z.re; rw [hsh] at this; nlinarith [Real.cosh_pos z.re]
      rw [hch1, one_mul] at hre0
      have hce : |c| = 1 := le_antisymm (by rw [← hre0]; exact Real.abs_cos_le_one _) hc1
      have hcos2 : Real.cos z.im ^ 2 = 1 := by rw [hre0, ← sq_abs c, hce]; norm_num
      exact sq_eq_zero_iff.mp (by linarith [Real.sin_sq_add_cos_sq z.im])
    · exact (mul_eq_zero.mp him0).resolve_left hsh
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
  have hk_int : k = 1 ∨ k = 2 := by
    have h0' : (0 : ℤ) < k := Int.cast_pos.mp (lt_of_mul_lt_mul_right
      (by linarith [hz.1, hk] : (0 : ℝ) * Real.pi < k * Real.pi) Real.pi_pos.le)
    have h3' : k < (3 : ℤ) := Int.cast_lt.mp (lt_of_mul_lt_mul_right
      (by push_cast; linarith [hz.2, hk] : (k : ℝ) * Real.pi < ((3 : ℤ) : ℝ) * Real.pi)
      Real.pi_pos.le)
    omega
  rcases hk_int with rfl | rfl <;> [left; right]
  · have him : z.im = Real.pi := by simp only [Int.cast_one, one_mul] at hk; exact hk.symm
    rw [him, Real.cos_pi] at hre0; exact ⟨him, by linarith, by linarith [Real.cosh_pos z.re]⟩
  · have him : z.im = 2 * Real.pi := by simp only [Int.cast_ofNat] at hk; linarith
    rw [him, Real.cos_two_pi] at hre0; exact ⟨him, by linarith, by linarith [Real.cosh_pos z.re]⟩

private lemma denom_eq_zero_iff {σ z : ℂ} (hσ : σ = 1 ∨ σ = -1) (hz : z ∈ stripU) :
    (Complex.cosh z + 2 * σ) * (Complex.cosh z - σ) = 0 ↔ z ∈ polesOf σ := by
  have h1 : ∀ x : ℝ, Real.cosh x = 1 → x = 0 := fun x h ↦ Real.sinh_eq_zero.mp
    (sq_eq_zero_iff.mp (by have := Real.cosh_sq_sub_sinh_sq x; rw [h] at this; linarith))
  have h2 : ∀ x : ℝ, Real.cosh x = 2 → x = Real.arcosh 2 ∨ x = -Real.arcosh 2 := fun x h ↦
    (abs_eq Real.arcosh_two_pos.le).mp (by rw [← Real.arcosh_cosh_eq_abs, h])
  rcases hσ with rfl | rfl
  · simp only [polesOf, ite_true, mul_one, mul_eq_zero, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.elim
      (fun hc ↦ (cosh_eq_real_in_stripU hz (c := -2) (by norm_num)
          (by push_cast; linear_combination hc)).elim
        (fun ⟨hi, ch, _⟩ ↦ (h2 z.re (by linarith)).elim
          (fun r ↦ Or.inr (Or.inl (Complex.ext (by simp [r]) (by simp [hi]))))
          (fun r ↦ Or.inr (Or.inr (Complex.ext (by simp [r]) (by simp [hi])))))
        (fun ⟨_, _, p⟩ ↦ by norm_num at p))
      (fun hc ↦ Or.inl ((cosh_eq_real_in_stripU hz (c := 1) (by norm_num)
          (by push_cast; linear_combination hc)).elim
        (fun ⟨_, _, n⟩ ↦ by norm_num at n)
        (fun ⟨hi, ch, _⟩ ↦ Complex.ext (by simp [h1 z.re ch]) (by simp [hi])))),
      fun h ↦ h.elim (fun r ↦ Or.inr (by subst r; simp [Complex.cosh_mul_I])) (fun h ↦ Or.inl
        (h.elim (fun r ↦ by subst r; rw [Complex.cosh_add_pi_mul_I, cosh_arcosh_two]; norm_num)
          (fun r ↦ by subst r; rw [Complex.cosh_add_pi_mul_I, Complex.cosh_neg,
            cosh_arcosh_two]; norm_num)))⟩
  · simp only [polesOf, show (-1 : ℂ) ≠ 1 by norm_num, ite_false, mul_neg_one, sub_neg_eq_add,
      mul_eq_zero, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.elim
      (fun hc ↦ (cosh_eq_real_in_stripU hz (c := 2) (by norm_num)
          (by push_cast; linear_combination hc)).elim
        (fun ⟨_, _, n⟩ ↦ by norm_num at n)
        (fun ⟨hi, ch, _⟩ ↦ (h2 z.re ch).elim
          (fun r ↦ Or.inr (Or.inl (Complex.ext (by simp [r]) (by simp [hi]))))
          (fun r ↦ Or.inr (Or.inr (Complex.ext (by simp [r]) (by simp [hi]))))))
      (fun hc ↦ Or.inl ((cosh_eq_real_in_stripU hz (c := -1) (by norm_num)
          (by push_cast; linear_combination hc)).elim
        (fun ⟨hi, ch, _⟩ ↦ Complex.ext (by simp [h1 z.re (by linarith)]) (by simp [hi]))
        (fun ⟨_, _, p⟩ ↦ by norm_num at p))),
      fun h ↦ h.elim (fun r ↦ Or.inr (by
          subst r; rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi]; norm_num))
        (fun h ↦ Or.inl (h.elim (fun r ↦ by
            subst r; rw [Complex.cosh_periodic, cosh_arcosh_two]; norm_num)
          (fun r ↦ by
            subst r; rw [Complex.cosh_periodic, Complex.cosh_neg, cosh_arcosh_two]; norm_num)))⟩

/-! ### Double-Pole Residues and Exact Strip Integrals -/

private lemma residue_arcosh_root {φ : ℂ → ℂ} {σ z₀ : ℂ} (hσ : σ ^ 2 = 1)
    (hφ : AnalyticAt ℂ φ z₀) (hc : Complex.cosh z₀ + 2 * σ = 0) :
    TauCeti.Contour.residue (fun z ↦ φ z * (oneSolitonLogDeriv σ z) ^ 2) z₀ = deriv φ z₀ := by
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0] at hσ; norm_num at hσ
  have hc_val : Complex.cosh z₀ = -2 * σ := by linear_combination hc
  have hden_val : Complex.cosh z₀ - σ = -3 * σ := by linear_combination hc_val
  have hden_ne : Complex.cosh z₀ - σ ≠ 0 := by
    rw [hden_val]; exact mul_ne_zero (by norm_num) hσ_ne
  have hsh_sq : Complex.sinh z₀ ^ 2 = 3 := by
    linear_combination -Complex.cosh_sq_sub_sinh_sq z₀ + (Complex.cosh z₀ - 2 * σ) * hc + 4 * hσ
  have hsh_ne : Complex.sinh z₀ ≠ 0 := fun h0 ↦ by rw [h0] at hsh_sq; norm_num at hsh_sq
  let q : ℂ → ℂ := fun z ↦ -3 * σ * Complex.sinh z / (Complex.cosh z - σ)
  let h : ℂ → ℂ := fun z ↦ Complex.cosh z + 2 * σ
  have hfn :
      (fun z ↦ φ z * (oneSolitonLogDeriv σ z) ^ 2) = fun z ↦ (φ z * q z ^ 2) / h z ^ 2 := by
    ext z; rw [oneSolitonLogDeriv_apply]; dsimp only [q, h]
    rw [div_pow, div_pow, mul_pow (Complex.cosh z + 2 * σ), mul_div_assoc', mul_div_assoc',
      div_div, mul_comm ((Complex.cosh z - σ) ^ 2) ((Complex.cosh z + 2 * σ) ^ 2)]
  have hq0 : q z₀ = Complex.sinh z₀ := by dsimp only [q]; rw [hden_val]; field_simp [hσ_ne]
  have hq1 : HasDerivAt q (-σ) z₀ := by
    refine (((Complex.hasDerivAt_sinh z₀).const_mul (-3 * σ)).fun_div
      ((Complex.hasDerivAt_cosh z₀).sub_const σ) hden_ne).congr_deriv ?_
    have hnum : (-3 * σ * Complex.cosh z₀) * (Complex.cosh z₀ - σ) -
        (-3 * σ * Complex.sinh z₀) * Complex.sinh z₀ = -9 * σ := by
      linear_combination -3 * σ * Complex.cosh_sq_sub_sinh_sq z₀ + 3 * σ ^ 2 * hc - 6 * σ * hσ
    have hden2 : (Complex.cosh z₀ - σ) ^ 2 = 9 := by rw [hden_val]; linear_combination 9 * hσ
    rw [hnum, hden2]; ring
  have hg_deriv : deriv (fun z ↦ φ z * q z ^ 2) z₀ =
      deriv φ z₀ * 3 + φ z₀ * (-2 * σ * Complex.sinh z₀) := by
    rw [(hφ.differentiableAt.hasDerivAt.fun_mul (hq1.fun_pow 2)).deriv, hq0, hsh_sq]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hd_h : deriv h = Complex.sinh :=
    funext fun w ↦ ((Complex.hasDerivAt_cosh w).add_const (2 * σ)).deriv
  have hh_an : AnalyticAt ℂ h z₀ := Complex.analyticAt_cosh.add analyticAt_const
  have hq_an : AnalyticAt ℂ q z₀ := (analyticAt_const.mul Complex.analyticAt_sinh).div
    (Complex.analyticAt_cosh.sub analyticAt_const) hden_ne
  rw [hfn, Complex.residue_div_sq_of_simple_zero (hφ.fun_mul (hq_an.fun_pow 2)) hh_an hc
    (by rw [hd_h]; exact hsh_ne), hg_deriv, hq0, hsh_sq, hd_h,
    show iteratedDeriv 2 h z₀ = -2 * σ by rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one, hd_h, Complex.deriv_sinh, hc_val],
    show (deriv φ z₀ * 3 + φ z₀ * (-2 * σ * Complex.sinh z₀)) * Complex.sinh z₀ -
      φ z₀ * 3 * (-2 * σ) = deriv φ z₀ * (3 * Complex.sinh z₀) by
      linear_combination -2 * σ * φ z₀ * hsh_sq,
    show Complex.sinh z₀ ^ 3 = 3 * Complex.sinh z₀ by linear_combination Complex.sinh z₀ * hsh_sq]
  exact mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) hsh_ne)

private lemma residue_cosh_pole {φ : ℂ → ℂ} {σ z₀ : ℂ} (hσ : σ ^ 2 = 1)
    (hφ : AnalyticAt ℂ φ z₀) (hc : Complex.cosh z₀ = σ) (hs : Complex.sinh z₀ = 0) :
    TauCeti.Contour.residue (fun z ↦ φ z * (oneSolitonLogDeriv σ z) ^ 2) z₀ = 4 * deriv φ z₀ := by
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0] at hσ; norm_num at hσ
  have hden_ne : Complex.cosh z₀ + 2 * σ ≠ 0 := by
    rw [show Complex.cosh z₀ + 2 * σ = 3 * σ by rw [hc]; ring]
    exact mul_ne_zero (by norm_num) hσ_ne
  let q : ℂ → ℂ := fun z ↦ 9 * (Complex.cosh z + σ) / (Complex.cosh z + 2 * σ) ^ 2
  let h : ℂ → ℂ := fun z ↦ Complex.cosh z - σ
  have hfn : (fun z ↦ φ z * (oneSolitonLogDeriv σ z) ^ 2) = fun z ↦ (φ z * q z) / h z := by
    ext z; rw [oneSolitonLogDeriv_apply]; dsimp only [q, h]
    by_cases h1 : Complex.cosh z + 2 * σ = 0; · simp [h1]
    by_cases h2 : Complex.cosh z - σ = 0; · simp [h2]
    rw [div_pow, mul_pow (Complex.cosh z + 2 * σ), mul_div_assoc', mul_div_assoc', div_div,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2))
        (mul_ne_zero (pow_ne_zero 2 h1) h2),
      show (-3 * σ * Complex.sinh z) ^ 2 = 9 * (Complex.cosh z + σ) * (Complex.cosh z - σ) by
        linear_combination -9 * σ ^ 2 * Complex.cosh_sq_sub_sinh_sq z +
          9 * Complex.cosh z ^ 2 * hσ]; ring
  have hq0 : q z₀ = 2 * σ := by
    dsimp only [q]; rw [hc]; rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> norm_num
  have hq1 : HasDerivAt q 0 z₀ :=
    ((by simpa [hs] using ((Complex.hasDerivAt_cosh z₀).add_const σ).const_mul (9 : ℂ) :
        HasDerivAt (fun z ↦ 9 * (Complex.cosh z + σ)) 0 z₀).fun_div
      (by simpa [hs] using ((Complex.hasDerivAt_cosh z₀).add_const (2 * σ)).fun_pow 2 :
        HasDerivAt (fun z ↦ (Complex.cosh z + 2 * σ) ^ 2) 0 z₀)
      (pow_ne_zero 2 hden_ne)).congr_deriv (by simp)
  have hd_h : deriv h = Complex.sinh :=
    funext fun w ↦ ((Complex.hasDerivAt_cosh w).sub_const σ).deriv
  have hd2_h : iteratedDeriv 2 h = Complex.cosh := funext fun w ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd_h,
      Complex.deriv_sinh]
  have hh3 : iteratedDeriv 3 h z₀ = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2_h, Complex.deriv_cosh, hs]
  have hq_an : AnalyticAt ℂ q z₀ := (analyticAt_const.mul (Complex.analyticAt_cosh.add
    analyticAt_const)).div ((Complex.analyticAt_cosh.add analyticAt_const).pow 2)
    (pow_ne_zero 2 hden_ne)
  have hh_an : AnalyticAt ℂ h z₀ := Complex.analyticAt_cosh.sub analyticAt_const
  rw [hfn, TauCeti.Contour.residue_div_of_double_zero (hφ.fun_mul hq_an) hh_an
    (by simp [h, hc]) (by rw [hd_h, hs]) (by rw [hd2_h, hc]; exact hσ_ne),
    (hφ.differentiableAt.hasDerivAt.fun_mul hq1).deriv, hq0, hd2_h, hc, hh3]
  simp only [mul_zero, sub_zero]
  rw [show 6 * (deriv φ z₀ * (2 * σ) + 0) * σ = 4 * deriv φ z₀ * (3 * σ ^ 2) by ring,
    mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hσ_ne))]

private lemma sum_residue_polesOf {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {φ : ℂ → ℂ}
    (hφ : ∀ z, AnalyticAt ℂ φ z) :
    ∑ s ∈ polesOf σ, TauCeti.Contour.residue (fun z ↦ φ z * (oneSolitonLogDeriv σ z) ^ 2) s =
      if σ = 1 then 4 * deriv φ (2 * (Real.pi : ℂ) * I) +
          deriv φ ((Real.arcosh 2 : ℂ) + (Real.pi : ℂ) * I) +
          deriv φ (-(Real.arcosh 2 : ℂ) + (Real.pi : ℂ) * I)
      else 4 * deriv φ ((Real.pi : ℂ) * I) +
          deriv φ ((Real.arcosh 2 : ℂ) + 2 * (Real.pi : ℂ) * I) +
          deriv φ (-(Real.arcosh 2 : ℂ) + 2 * (Real.pi : ℂ) * I) := by
  rcases hσ with rfl | rfl <;>
    simp only [polesOf, ite_true, show (-1 : ℂ) ≠ 1 by norm_num, ite_false]
  · rw [Finset.sum_insert (by simp [Complex.ext_iff, Real.pi_ne_zero]), Finset.sum_insert
        (by simp [Complex.ext_iff]; linarith [Real.arcosh_two_pos]), Finset.sum_singleton,
      residue_cosh_pole (σ := 1) (by norm_num) (hφ _) (by simp [Complex.cosh_mul_I])
        (by simp [Complex.sinh_mul_I]), residue_arcosh_root (σ := 1) (by norm_num) (hφ _)
        (by rw [mul_one, Complex.cosh_add_pi_mul_I, cosh_arcosh_two]; norm_num),
      residue_arcosh_root (σ := 1) (by norm_num) (hφ _)
        (by rw [mul_one, Complex.cosh_add_pi_mul_I, Complex.cosh_neg, cosh_arcosh_two]; norm_num)]
    ring
  · rw [Finset.sum_insert (by simp [Complex.ext_iff, Real.pi_ne_zero]), Finset.sum_insert
        (by simp [Complex.ext_iff]; linarith [Real.arcosh_two_pos]), Finset.sum_singleton,
      residue_cosh_pole (σ := -1) (by norm_num) (hφ _)
        (by rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi]; norm_num)
        (by rw [Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi]; simp),
      residue_arcosh_root (σ := -1) (by norm_num) (hφ _) (by
        rw [show 2 * (-1 : ℂ) = -2 by ring, Complex.cosh_periodic, cosh_arcosh_two]; norm_num),
      residue_arcosh_root (σ := -1) (by norm_num) (hφ _) (by
        rw [show 2 * (-1 : ℂ) = -2 by ring, Complex.cosh_periodic, Complex.cosh_neg,
          cosh_arcosh_two]; norm_num)]; ring

private lemma polesOf_one : polesOf 1 = {2 * (Real.pi : ℂ) * I,
    (Real.arcosh 2 : ℂ) + (Real.pi : ℂ) * I, -(Real.arcosh 2 : ℂ) + (Real.pi : ℂ) * I} := by
  simp [polesOf]

private lemma polesOf_neg_one : polesOf (-1) = {(Real.pi : ℂ) * I,
    (Real.arcosh 2 : ℂ) + 2 * (Real.pi : ℂ) * I,
    -(Real.arcosh 2 : ℂ) + 2 * (Real.pi : ℂ) * I} := by
  simp [polesOf, show (-1 : ℂ) ≠ 1 by norm_num]

/-- Residue sum for `z * (oneSolitonLogDeriv 1 z) ^ 2` over the strip `(0, 3π)`. -/
theorem sum_residue_mul_oneSolitonLogDeriv_plus_sq :
    ∑ s ∈ ({2 * (Real.pi : ℂ) * I, (Real.arcosh 2 : ℂ) + (Real.pi : ℂ) * I,
        -(Real.arcosh 2 : ℂ) + (Real.pi : ℂ) * I} : Finset ℂ),
      TauCeti.Contour.residue (fun z ↦ z * (oneSolitonLogDeriv 1 z) ^ 2) s = 6 := by
  rw [← polesOf_one, sum_residue_polesOf (Or.inl rfl) (φ := fun z ↦ z) (fun _ ↦ analyticAt_id),
    deriv_id'']; simp only [ite_true]; norm_num

/-- Residue sum for `z * (oneSolitonLogDeriv (-1) z) ^ 2` over the strip `(0, 3π)`. -/
theorem sum_residue_mul_oneSolitonLogDeriv_minus_sq :
    ∑ s ∈ ({(Real.pi : ℂ) * I, (Real.arcosh 2 : ℂ) + 2 * (Real.pi : ℂ) * I,
        -(Real.arcosh 2 : ℂ) + 2 * (Real.pi : ℂ) * I} : Finset ℂ),
      TauCeti.Contour.residue (fun z ↦ z * (oneSolitonLogDeriv (-1) z) ^ 2) s = 6 := by
  rw [← polesOf_neg_one, sum_residue_polesOf (Or.inr rfl) (φ := fun z ↦ z)
    (fun _ ↦ analyticAt_id), deriv_id'']; simp only [show (-1 : ℂ) ≠ 1 by norm_num, ite_false]
  norm_num

/-- Residue sum for `z ^ 2 * (oneSolitonLogDeriv 1 z) ^ 2` over the strip `(0, 3π)`. -/
theorem sum_residue_sq_mul_oneSolitonLogDeriv_plus_sq :
    ∑ s ∈ ({2 * (Real.pi : ℂ) * I, (Real.arcosh 2 : ℂ) + (Real.pi : ℂ) * I,
        -(Real.arcosh 2 : ℂ) + (Real.pi : ℂ) * I} : Finset ℂ),
      TauCeti.Contour.residue (fun z ↦ z ^ 2 * (oneSolitonLogDeriv 1 z) ^ 2) s =
        20 * (Real.pi : ℂ) * I := by
  rw [← polesOf_one, sum_residue_polesOf (Or.inl rfl) (φ := fun z ↦ z ^ 2)
    (fun _ ↦ analyticAt_id.pow 2)]; simp; ring

/-- Residue sum for `z ^ 2 * (oneSolitonLogDeriv (-1) z) ^ 2` over the strip `(0, 3π)`. -/
theorem sum_residue_sq_mul_oneSolitonLogDeriv_minus_sq :
    ∑ s ∈ ({(Real.pi : ℂ) * I, (Real.arcosh 2 : ℂ) + 2 * (Real.pi : ℂ) * I,
        -(Real.arcosh 2 : ℂ) + 2 * (Real.pi : ℂ) * I} : Finset ℂ),
      TauCeti.Contour.residue (fun z ↦ z ^ 2 * (oneSolitonLogDeriv (-1) z) ^ 2) s =
        16 * (Real.pi : ℂ) * I := by
  rw [← polesOf_neg_one, sum_residue_polesOf (Or.inr rfl) (φ := fun z ↦ z ^ 2)
    (fun _ ↦ analyticAt_id.pow 2)]; simp [show (-1 : ℂ) ≠ 1 by norm_num]; ring

private lemma oneSolitonLogDeriv_fn (σ : ℂ) : oneSolitonLogDeriv σ = fun w ↦
    -3 * σ * Complex.sinh w / ((Complex.cosh w + 2 * σ) * (Complex.cosh w - σ)) :=
  funext (oneSolitonLogDeriv_apply σ)

private lemma differentiableOn_pow_mul_oneSolitonLogDeriv_sq {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (k : ℕ) : DifferentiableOn ℂ (fun z ↦ z ^ k * (oneSolitonLogDeriv σ z) ^ 2)
      (stripU \ (polesOf σ : Set ℂ)) := fun z hz ↦ by
  have hd : DifferentiableAt ℂ (oneSolitonLogDeriv σ) z := by
    rw [oneSolitonLogDeriv_fn]
    exact ((Complex.differentiable_sinh.differentiableAt.const_mul (-3 * σ)).div
      ((Complex.differentiable_cosh.differentiableAt.add_const _).mul
        (Complex.differentiable_cosh.differentiableAt.sub_const _))
      (mt (denom_eq_zero_iff hσ hz.1).mp (by simpa using hz.2)))
  exact ((differentiableAt_id.pow k).mul (hd.pow 2)).differentiableWithinAt

private lemma meromorphicAt_pow_mul_oneSolitonLogDeriv_sq (σ : ℂ) (k : ℕ) (s : ℂ) :
    MeromorphicAt (fun z ↦ z ^ k * (oneSolitonLogDeriv σ z) ^ 2) s := by
  rw [oneSolitonLogDeriv_fn]
  exact (analyticAt_id.pow k).meromorphicAt.mul
    (((analyticAt_const.mul Complex.analyticAt_sinh).meromorphicAt.div
      ((Complex.analyticAt_cosh.add analyticAt_const).mul
        (Complex.analyticAt_cosh.sub analyticAt_const)).meromorphicAt).pow 2)

private lemma integrable_pow_mul_oneSolitonLogDeriv_sq_line {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (k : ℕ) {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    Integrable (fun x : ℝ ↦ ((x : ℂ) + (b₀ : ℂ) * I) ^ k *
      (oneSolitonLogDeriv σ ((x : ℂ) + I * (b₀ : ℂ))) ^ 2) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  exact (Complex.integrable_horizontalLine_of_strip_exp_decay (by positivity : 0 < 2 * Real.pi)
    isOpen_stripU (stripIcc_subset_stripU hb₀) (polesOf_im_mem hb₀)
    (differentiableOn_pow_mul_oneSolitonLogDeriv_sq hσ k) (strip_decay_on_Icc hσ2 k b₀
      (b₀ + 2 * Real.pi) hb₀.1.le (by linarith [hb₀.2]))).congr
    (Eventually.of_forall fun x ↦ by dsimp only; rw [mul_comm I])

private lemma integrable_std_sq_and_mul {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    Integrable (fun x : ℝ ↦ (oneSolitonLogDeriv σ ((x : ℂ) + I * (b₀ : ℂ))) ^ 2) ∧
      Integrable (fun x : ℝ ↦ (x : ℂ) * (oneSolitonLogDeriv σ ((x : ℂ) + I * (b₀ : ℂ))) ^ 2) := by
  have h0 : Integrable (fun x : ℝ ↦ (oneSolitonLogDeriv σ ((x : ℂ) + I * (b₀ : ℂ))) ^ 2) := by
    simpa only [pow_zero, one_mul] using integrable_pow_mul_oneSolitonLogDeriv_sq_line hσ 0 hb₀
  have hline := integrable_pow_mul_oneSolitonLogDeriv_sq_line hσ 1 hb₀; simp only [pow_one] at hline
  refine ⟨h0, ?_⟩
  rw [show (fun x : ℝ ↦ (x : ℂ) * (oneSolitonLogDeriv σ ((x : ℂ) + I * (b₀ : ℂ))) ^ 2) =
    fun x : ℝ ↦ ((x : ℂ) + (b₀ : ℂ) * I) * (oneSolitonLogDeriv σ ((x : ℂ) + I * (b₀ : ℂ))) ^ 2 -
      (b₀ : ℂ) * I * (oneSolitonLogDeriv σ ((x : ℂ) + I * (b₀ : ℂ))) ^ 2 from
    funext fun _ ↦ by ring]
  exact hline.sub (h0.const_mul _)

private lemma integral_oneSolitonLogDeriv_sq_std {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    ∫ x : ℝ, (oneSolitonLogDeriv σ ((x : ℂ) + I * (b₀ : ℂ))) ^ 2 = -6 := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsum : ∑ s ∈ polesOf σ,
      TauCeti.Contour.residue (fun z ↦ z * (oneSolitonLogDeriv σ z) ^ 2) s = 6 := by
    rw [sum_residue_polesOf hσ (φ := fun z ↦ z) (fun _ ↦ analyticAt_id), deriv_id'']
    split_ifs <;> norm_num
  have heval := Complex.integral_periodic_strip_eq_neg_div_mul_sum_residue
    (f := fun z ↦ (oneSolitonLogDeriv σ z) ^ 2) (U := stripU) (S := polesOf σ) (y₀ := b₀)
    (T := 2 * Real.pi) (by positivity) isOpen_stripU (stripIcc_subset_stripU hb₀)
    (polesOf_im_mem hb₀)
    (by simpa only [pow_zero, one_mul] using differentiableOn_pow_mul_oneSolitonLogDeriv_sq hσ 0)
    (fun s _ ↦ by simpa only [pow_zero, one_mul] using
      meromorphicAt_pow_mul_oneSolitonLogDeriv_sq σ 0 s)
    (fun z _ ↦ by push_cast; exact oneSolitonLogDeriv_sq_periodic σ z)
    (by simpa only [pow_zero, one_mul] using
      strip_decay_on_Icc hσ2 0 b₀ (b₀ + 2 * Real.pi) hb₀.1.le (by linarith [hb₀.2]))
  rw [hsum] at heval
  rw [show (fun x : ℝ ↦ (oneSolitonLogDeriv σ ((x : ℂ) + I * (b₀ : ℂ))) ^ 2) =
    fun x : ℝ ↦ (oneSolitonLogDeriv σ ((x : ℂ) + (b₀ : ℂ) * I)) ^ 2 from
    funext fun x ↦ by rw [mul_comm I], heval]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero; push_cast; field_simp [hpi]

private lemma integral_mul_oneSolitonLogDeriv_sq_std {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    ∫ x : ℝ, (x : ℂ) * (oneSolitonLogDeriv σ ((x : ℂ) + I * (b₀ : ℂ))) ^ 2 =
      I * ((6 * b₀ - (if σ = 1 then 4 else 2) * Real.pi : ℝ) : ℂ) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let c : ℝ := if σ = 1 then 20 else 16
  have hsum2 : ∑ s ∈ polesOf σ, TauCeti.Contour.residue
      (fun z ↦ z ^ 2 * (oneSolitonLogDeriv σ z) ^ 2) s = (c : ℂ) * (Real.pi : ℂ) * I := by
    rw [sum_residue_polesOf hσ (φ := fun z ↦ z ^ 2) (fun _ ↦ analyticAt_id.pow 2)]
    rcases hσ with rfl | rfl <;> simp [c, show (-1 : ℂ) ≠ 1 by norm_num] <;> ring
  let F : ℂ → ℂ := fun z ↦ z ^ 2 * (oneSolitonLogDeriv σ z) ^ 2
  let g : ℝ → ℂ := fun x ↦ (oneSolitonLogDeriv σ ((x : ℂ) + I * (b₀ : ℂ))) ^ 2
  let c₁ : ℂ := -4 * (Real.pi : ℂ) * I
  let c₀ : ℂ := 4 * (Real.pi : ℂ) * (b₀ : ℂ) + 4 * (Real.pi : ℂ) ^ 2
  obtain ⟨hint0, hint1⟩ := integrable_std_sq_and_mul hσ hb₀
  have hint₁ : Integrable (fun x : ℝ ↦ F ((x : ℂ) + (b₀ : ℂ) * I)) :=
    (integrable_pow_mul_oneSolitonLogDeriv_sq_line hσ 2 hb₀).congr
      (Eventually.of_forall fun x ↦ by dsimp only [F]; rw [mul_comm I])
  have hrew : ∀ x : ℝ, F ((x : ℂ) + (b₀ : ℂ) * I) -
      F ((x : ℂ) + ((b₀ + 2 * Real.pi : ℝ) : ℂ) * I) = c₁ * ((x : ℂ) * g x) + c₀ * g x := by
    intro x; dsimp only [F, g, c₁, c₀]
    rw [show (x : ℂ) + ((b₀ + 2 * Real.pi : ℝ) : ℂ) * I =
        ((x : ℂ) + I * (b₀ : ℂ)) + 2 * (Real.pi : ℂ) * I by push_cast; ring,
      oneSolitonLogDeriv_sq_periodic, show (x : ℂ) + (b₀ : ℂ) * I = (x : ℂ) + I * (b₀ : ℂ) by ring]
    ring_nf; simp only [I_sq]; ring
  have hint₂ : Integrable (fun x : ℝ ↦ F ((x : ℂ) + ((b₀ + 2 * Real.pi : ℝ) : ℂ) * I)) :=
    (hint₁.sub ((hint1.const_mul c₁).add (hint0.const_mul c₀))).congr
      (Eventually.of_forall fun x ↦ by
        change F ((x : ℂ) + (b₀ : ℂ) * I) - (c₁ * ((x : ℂ) * g x) + c₀ * g x) =
          F ((x : ℂ) + ((b₀ + 2 * Real.pi : ℝ) : ℂ) * I)
        rw [← hrew x]; ring)
  obtain ⟨R₀, C, α, _, _, hα, hdec⟩ :=
    strip_decay_on_Icc hσ2 2 b₀ (b₀ + 2 * Real.pi) hb₀.1.le (by linarith [hb₀.2])
  have hB : Tendsto (fun R : ℝ ↦ C * Real.exp (-α * R)) atTop (𝓝 0) := by
    have hm := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
      (Tendsto.const_mul_atTop hα tendsto_id)).const_mul C
    rw [mul_zero] at hm; exact hm.congr fun R ↦ by simp [neg_mul]
  have hright : Tendsto (fun R : ℝ ↦
      ∫ y : ℝ in b₀..(b₀ + 2 * Real.pi), F ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    refine Complex.tendsto_verticalSegment_atTop_zero_of_bound ?_ hB
    filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop (0 : ℝ)] with R _ hR0 y hy
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hy
    have hb := hdec R y (by rwa [abs_of_nonneg hR0]) hy; rwa [abs_of_nonneg hR0] at hb
  have hleft : Tendsto (fun R : ℝ ↦
      ∫ y : ℝ in b₀..(b₀ + 2 * Real.pi), F (-(R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    refine Complex.tendsto_verticalSegment_neg_atTop_zero_of_bound ?_ hB
    filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop (0 : ℝ)] with R _ hR0 y hy
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hy
    have hb := hdec (-R) y (by rwa [abs_neg, abs_of_nonneg hR0]) hy
    rwa [ofReal_neg, abs_neg, abs_of_nonneg hR0] at hb
  have hshift := Complex.integral_horizontal_shift_eq_two_pi_I_sum_residue
    (by linarith [Real.pi_pos] : b₀ ≤ b₀ + 2 * Real.pi) isOpen_stripU
    (stripIcc_subset_stripU hb₀) (polesOf_im_mem hb₀)
    (differentiableOn_pow_mul_oneSolitonLogDeriv_sq hσ 2)
    (fun s _ ↦ meromorphicAt_pow_mul_oneSolitonLogDeriv_sq σ 2 s) hint₁ hint₂ hright hleft
  rw [hsum2, ← integral_sub hint₁ hint₂, funext hrew, integral_add (hint1.const_mul _)
    (hint0.const_mul _), integral_const_mul, integral_const_mul,
    integral_oneSolitonLogDeriv_sq_std hσ hb₀] at hshift
  dsimp only [c₁, c₀, g] at hshift
  have hdiff : (c - 12) / 2 = if σ = 1 then (4 : ℝ) else 2 := by
    dsimp only [c]; split_ifs <;> norm_num
  rw [← hdiff]; apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (-4 : ℂ) ≠ 0)
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  calc (-4 * (Real.pi : ℂ) * I) *
        ∫ x : ℝ, (x : ℂ) * (oneSolitonLogDeriv σ ((x : ℂ) + I * (b₀ : ℂ))) ^ 2
      = 2 * (Real.pi : ℂ) * I * ((c : ℂ) * (Real.pi : ℂ) * I) -
          (4 * (Real.pi : ℂ) * (b₀ : ℂ) + 4 * (Real.pi : ℂ) ^ 2) * (-6) := by
          linear_combination hshift
    _ = (-4 * (Real.pi : ℂ) * I) * (I * ((6 * b₀ - (c - 12) / 2 * Real.pi : ℝ) : ℂ)) := by
          push_cast; ring_nf; simp only [I_sq]; ring

/-- Exact strip integral `\int_{-\infty}^\infty g_1^+(x + i b_0)\,dx = -6` for
`b_0 \in (0, \pi)`. -/
theorem integral_oneSolitonLogDeriv_plus_sq {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    ∫ x : ℝ, (oneSolitonLogDeriv 1 ((x : ℂ) + I * (b₀ : ℂ))) ^ 2 = -6 :=
  integral_oneSolitonLogDeriv_sq_std (Or.inl rfl) hb₀

/-- Exact strip integral `\int_{-\infty}^\infty g_1^-(x + i b_0)\,dx = -6` for
`b_0 \in (0, \pi)`. -/
theorem integral_oneSolitonLogDeriv_minus_sq {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    ∫ x : ℝ, (oneSolitonLogDeriv (-1) ((x : ℂ) + I * (b₀ : ℂ))) ^ 2 = -6 :=
  integral_oneSolitonLogDeriv_sq_std (Or.inr rfl) hb₀

/-- Exact linear-weighted strip integral `\int_{-\infty}^\infty x\,g_1^+(x + i b_0)\,dx =
i(6 b_0 - 4\pi)` for `b_0 \in (0, \pi)`. -/
theorem integral_mul_oneSolitonLogDeriv_plus_sq {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    ∫ x : ℝ, (x : ℂ) * (oneSolitonLogDeriv 1 ((x : ℂ) + I * (b₀ : ℂ))) ^ 2 =
      I * ((6 * b₀ - 4 * Real.pi : ℝ) : ℂ) := by
  simpa using integral_mul_oneSolitonLogDeriv_sq_std (Or.inl rfl) hb₀

/-- Exact linear-weighted strip integral `\int_{-\infty}^\infty x\,g_1^-(x + i b_0)\,dx =
i(6 b_0 - 2\pi)` for `b_0 \in (0, \pi)`. -/
theorem integral_mul_oneSolitonLogDeriv_minus_sq {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    ∫ x : ℝ, (x : ℂ) * (oneSolitonLogDeriv (-1) ((x : ℂ) + I * (b₀ : ℂ))) ^ 2 =
      I * ((6 * b₀ - 2 * Real.pi : ℝ) : ℂ) := by
  simpa [show (-1 : ℂ) ≠ 1 by norm_num] using
    integral_mul_oneSolitonLogDeriv_sq_std (Or.inr rfl) hb₀

/-! ### Bullough–Dodd Potential Identity and One-Soliton Moduli Metrics -/

/-- Pointwise Bullough–Dodd potential identity `V_{\mathrm{BD}}(\ln R_\sigma(z)) =
\frac{3}{2} g_1(\sigma, z)` for `\sigma^2 = 1` away from zeros and poles. -/
theorem bulloughDoddPotential_log_solRatio {σ z : ℂ} (hσ : σ ^ 2 = 1)
    (hnum : Complex.cosh z + 2 * σ ≠ 0) (hden : Complex.cosh z - σ ≠ 0) :
    bulloughDoddPotential (Complex.log ((Complex.cosh z + 2 * σ) / (Complex.cosh z - σ))) =
      (3 / 2 : ℂ) * (oneSolitonLogDeriv σ z) ^ 2 := by
  set R : ℂ := (Complex.cosh z + 2 * σ) / (Complex.cosh z - σ)
  have hR : R ≠ 0 := div_ne_zero hnum hden
  have hexp : Complex.exp (-2 * Complex.log R) = R⁻¹ ^ 2 := by
    rw [show -2 * Complex.log R = -(2 * Complex.log R) by ring, Complex.exp_neg,
      show (2 : ℂ) * Complex.log R = ((2 : ℕ) : ℂ) * Complex.log R by norm_num,
      Complex.exp_nat_mul, Complex.exp_log hR, inv_pow]
  rw [bulloughDoddPotential_apply, Complex.exp_log hR, hexp, oneSolitonLogDeriv_apply]
  dsimp only [R]; rw [inv_div, div_pow, div_pow]; field_simp [hnum, hden]
  linear_combination 27 * σ ^ 2 * Complex.cosh_sq_sub_sinh_sq z - 27 * σ ^ 2 * hσ

private def solRatio (σ z : ℂ) : ℂ := (Complex.cosh z + 2 * σ) / (Complex.cosh z - σ)

private lemma solRatio_mem_slitPlane {σ z : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hz : z.im ∈ Ioo 0 Real.pi) (hx : z.re ≠ 0) : solRatio σ z ∈ Complex.slitPlane := by
  rcases hσ with rfl | rfl
  · simpa [solRatio, phiOneRatioPlus_apply] using phiOneRatioPlus_mem_slitPlane hz hx
  · simpa [solRatio, phiOneRatioMinus_apply, sub_eq_add_neg] using
      phiOneRatioMinus_mem_slitPlane hz hx

private lemma hasDerivAt_log_solRatio {σ w : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hw : solRatio σ w ∈ Complex.slitPlane) :
    HasDerivAt (fun z : ℂ ↦ Complex.log (solRatio σ z)) (oneSolitonLogDeriv σ w) w := by
  rcases hσ with rfl | rfl
  · simpa [solRatio, phiOneRatioPlus_apply] using
      hasDerivAt_log_phiOneRatioPlus (by simpa [solRatio, phiOneRatioPlus_apply] using hw)
  · simpa [solRatio, phiOneRatioMinus_apply, sub_eq_add_neg] using hasDerivAt_log_phiOneRatioMinus
      (by simpa [solRatio, phiOneRatioMinus_apply, sub_eq_add_neg] using hw)

private lemma deriv_log_solRatio_eq {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (arg : ℝ → ℂ) (z₀ c : ℂ)
    (r₀ : ℝ) (harg : ∀ r, arg r = z₀ + c * (r : ℂ)) (him : (arg r₀).im ∈ Ioo 0 Real.pi)
    (hre : (arg r₀).re ≠ 0) :
    deriv (fun r : ℝ ↦ Complex.log (solRatio σ (arg r))) r₀ =
      c * oneSolitonLogDeriv σ (arg r₀) := by
  have hlin : HasDerivAt (fun r : ℝ ↦ z₀ + c * (r : ℂ)) c r₀ :=
    ((((hasDerivAt_id r₀).ofReal_comp).const_mul c).congr_deriv (mul_one c)).const_add z₀
  have hd := ((harg r₀ ▸ hasDerivAt_log_solRatio hσ
    (solRatio_mem_slitPlane hσ him hre)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r₀ hlin
  have hfn : (fun r : ℝ ↦ Complex.log (solRatio σ (arg r))) =
      fun r : ℝ ↦ Complex.log (solRatio σ (z₀ + c * (r : ℂ))) :=
    funext fun r ↦ by rw [harg r]
  rw [hfn]
  simpa [Function.comp_def, harg r₀, mul_comm] using hd.deriv

private lemma integral_oneSolitonLogDeriv_sq_affine {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {b₀ : ℝ} (a c : ℝ) (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    ∫ x : ℝ, (oneSolitonLogDeriv σ (((a * x + c : ℝ) : ℂ) + I * (b₀ : ℂ))) ^ 2 =
      -((6 / |a| : ℝ) : ℂ) := by
  let H : ℝ → ℂ := fun y ↦ (oneSolitonLogDeriv σ ((y : ℂ) + I * (b₀ : ℂ))) ^ 2
  change ∫ x : ℝ, (fun y : ℝ ↦ H (y + c)) (a * x) = -((6 / |a| : ℝ) : ℂ)
  rw [Measure.integral_comp_mul_left (fun y : ℝ ↦ H (y + c)) a, integral_add_right_eq_self H c,
    show ∫ y : ℝ, H y = -6 from integral_oneSolitonLogDeriv_sq_std hσ hb₀,
    Complex.real_smul, abs_inv]; push_cast; ring

private lemma six_div_sqrt_three : (6 / √3 : ℝ) = 2 * √3 := by
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  rw [Real.sq_sqrt (by norm_num)]; norm_num

private lemma ae_ne_neg_div {a : ℝ} (ha : a ≠ 0) (c : ℝ) : ∀ᵐ x : ℝ, a * x + c ≠ 0 := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-c / a))] with x hx h0
  exact hx (by change x = -c / a; rw [eq_div_iff ha]; linarith)

private lemma moduliMetric1D_solRatio_affine {σ c : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {x₀ y₀ u : ℝ} (hy₀ : y₀ ∈ Ioo 0 Real.pi) (arg : ℝ → ℝ → ℂ)
    (hlin : ∀ x v, arg x v = ((√3 * x + x₀ : ℝ) : ℂ) + I * (y₀ : ℂ) + c * ((v - u : ℝ) : ℂ))
    (hu : ∀ x, arg x u = ((√3 * x + x₀ : ℝ) : ℂ) + I * (y₀ : ℂ)) :
    moduliMetric1D (fun x v ↦ Complex.log (solRatio σ (arg x v))) u =
      c ^ 2 * -((2 * √3 : ℝ) : ℂ) := by
  have h3p : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hae : (fun x : ℝ ↦ (deriv (fun v ↦ Complex.log (solRatio σ (arg x v))) u) ^ 2) =ᵐ[volume]
      fun x ↦ c ^ 2 * (oneSolitonLogDeriv σ (((√3 * x + x₀ : ℝ) : ℂ) + I * (y₀ : ℂ))) ^ 2 := by
    filter_upwards [ae_ne_neg_div h3p.ne' x₀] with x hx
    rw [deriv_log_solRatio_eq hσ (arg x) (((√3 * x + x₀ : ℝ) : ℂ) + I * (y₀ : ℂ) - c * (u : ℂ))
        c u (fun v ↦ by rw [hlin x v]; push_cast; ring) (by rw [hu]; simpa using hy₀)
        (by rw [hu]; simpa using hx), hu, mul_pow]
  rw [moduliMetric1D_apply, integral_congr_ae hae, integral_const_mul,
    integral_oneSolitonLogDeriv_sq_affine hσ √3 x₀ hy₀, abs_of_pos h3p, six_div_sqrt_three]

/-- Exact 1D moduli-space metric `g^+ = -2\sqrt{3}` for real modulus `u` and
`b_0 \in (0, \pi)`. -/
theorem moduliMetric1D_phiOneStaticPlus {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) (u : ℝ) :
    moduliMetric1D (fun x v ↦ phiOneStaticPlus x (I * (b₀ : ℂ) + (v : ℂ))) u =
      -((2 * √3 : ℝ) : ℂ) := by
  simpa [phiOneStaticPlus_apply, solRatio, phiOneRatioPlus_apply] using
    moduliMetric1D_solRatio_affine (σ := 1) (c := 1) (Or.inl rfl) (x₀ := u) (y₀ := b₀) (u := u)
      hb₀ (fun x v ↦ (I * (b₀ : ℂ) + (v : ℂ)) + ((√3 * x : ℝ) : ℂ))
      (fun _ _ ↦ by push_cast; ring) (fun _ ↦ by push_cast; ring)

/-- Exact 1D moduli-space metric `g^- = -2\sqrt{3}` for real modulus `u` and
`b_0 \in (0, \pi)`. -/
theorem moduliMetric1D_phiOneStaticMinus {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) (u : ℝ) :
    moduliMetric1D (fun x v ↦ phiOneStaticMinus x (I * (b₀ : ℂ) + (v : ℂ))) u =
      -((2 * √3 : ℝ) : ℂ) := by
  simpa [phiOneStaticMinus_apply, solRatio, phiOneRatioMinus_apply, sub_eq_add_neg] using
    moduliMetric1D_solRatio_affine (σ := -1) (c := 1) (Or.inr rfl) (x₀ := u) (y₀ := b₀) (u := u)
      hb₀ (fun x v ↦ (I * (b₀ : ℂ) + (v : ℂ)) + ((√3 * x : ℝ) : ℂ))
      (fun _ _ ↦ by push_cast; ring) (fun _ ↦ by push_cast; ring)

private lemma integral_staticPotential_comb {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) (u s : ℝ) :
    ∫ x : ℝ, ((1 / 2 : ℂ) * (deriv (fun y : ℝ ↦ Complex.log (solRatio σ
        ((I * (b₀ : ℂ) + (u : ℂ)) + ((√3 * y : ℝ) : ℂ)))) x) ^ 2 +
      (s : ℂ) * bulloughDoddPotential (Complex.log (solRatio σ
        ((I * (b₀ : ℂ) + (u : ℂ)) + ((√3 * x : ℝ) : ℂ))))) =
      -(((3 * (1 + s) * √3 : ℝ) : ℂ)) := by
  have h3p : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : (√3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let arg : ℝ → ℂ := fun y ↦ (I * (b₀ : ℂ) + (u : ℂ)) + ((√3 * y : ℝ) : ℂ)
  have hae : (fun x : ℝ ↦ (1 / 2 : ℂ) * (deriv (fun y ↦ Complex.log (solRatio σ (arg y))) x) ^ 2 +
      (s : ℂ) * bulloughDoddPotential (Complex.log (solRatio σ (arg x)))) =ᵐ[volume]
      fun x : ℝ ↦ ((3 / 2 * (1 + s) : ℝ) : ℂ) *
        (oneSolitonLogDeriv σ (((√3 * x + u : ℝ) : ℂ) + I * (b₀ : ℂ))) ^ 2 := by
    filter_upwards [ae_ne_neg_div h3p.ne' u] with x hx
    have harg : arg x = ((√3 * x + u : ℝ) : ℂ) + I * (b₀ : ℂ) := by
      dsimp only [arg]; push_cast; ring
    have him : (arg x).im ∈ Ioo 0 Real.pi := by simpa [arg] using hb₀
    have hre : (arg x).re ≠ 0 := by simpa [arg, add_comm] using hx
    have hne := Complex.slitPlane_ne_zero (solRatio_mem_slitPlane hσ him hre)
    rw [deriv_log_solRatio_eq hσ arg (I * (b₀ : ℂ) + (u : ℂ)) (√3 : ℂ) x
        (fun y ↦ by dsimp only [arg]; push_cast; ring) him hre, mul_pow, h3sq, harg, solRatio,
      bulloughDoddPotential_log_solRatio hσ2 (fun h0 ↦ hne (by rw [harg, solRatio, h0, zero_div]))
        (fun h0 ↦ hne (by rw [harg, solRatio, h0, div_zero]))]; push_cast; ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_oneSolitonLogDeriv_sq_affine hσ √3 u hb₀, abs_of_pos h3p, six_div_sqrt_three]
  push_cast; ring

/-- Exact 1D reduced potential `V_{\mathrm{red}}^+ = -6\sqrt{3}` for `b_0 \in (0, \pi)`. -/
theorem reducedPotential1D_phiOneStaticPlus {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) (u : ℝ) :
    reducedPotential1D bulloughDoddPotential
      (fun x v ↦ phiOneStaticPlus x (I * (b₀ : ℂ) + (v : ℂ))) u = -((6 * √3 : ℝ) : ℂ) := by
  rw [reducedPotential1D_apply]; simpa [phiOneStaticPlus_apply, solRatio, phiOneRatioPlus_apply,
    show (3 * (1 + 1) * √3 : ℝ) = 6 * √3 by ring] using
    integral_staticPotential_comb (σ := 1) (Or.inl rfl) hb₀ u 1

/-- Exact 1D reduced potential `V_{\mathrm{red}}^- = -6\sqrt{3}` for `b_0 \in (0, \pi)`. -/
theorem reducedPotential1D_phiOneStaticMinus {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) (u : ℝ) :
    reducedPotential1D bulloughDoddPotential
      (fun x v ↦ phiOneStaticMinus x (I * (b₀ : ℂ) + (v : ℂ))) u = -((6 * √3 : ℝ) : ℂ) := by
  rw [reducedPotential1D_apply]; simpa [phiOneStaticMinus_apply, solRatio, phiOneRatioMinus_apply,
    sub_eq_add_neg, show (3 * (1 + 1) * √3 : ℝ) = 6 * √3 by ring] using
    integral_staticPotential_comb (σ := -1) (Or.inr rfl) hb₀ u 1

/-- Vanishing literally printed reduced potential `\int [\frac{1}{2}(\phi')^2 - V(\phi)]\,dx = 0`
for `\phi_I^+`. -/
theorem printedReducedPotential1D_phiOneStaticPlus {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) (u : ℝ) :
    printedReducedPotential1D bulloughDoddPotential
      (fun x v ↦ phiOneStaticPlus x (I * (b₀ : ℂ) + (v : ℂ))) u = 0 := by
  rw [printedReducedPotential1D_apply]; simpa [phiOneStaticPlus_apply, solRatio,
    phiOneRatioPlus_apply, sub_eq_add_neg] using
    integral_staticPotential_comb (σ := 1) (Or.inl rfl) hb₀ u (-1)

/-- Vanishing literally printed reduced potential `\int [\frac{1}{2}(\phi')^2 - V(\phi)]\,dx = 0`
for `\phi_I^-`. -/
theorem printedReducedPotential1D_phiOneStaticMinus {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo 0 Real.pi) (u : ℝ) :
    printedReducedPotential1D bulloughDoddPotential
      (fun x v ↦ phiOneStaticMinus x (I * (b₀ : ℂ) + (v : ℂ))) u = 0 := by
  rw [printedReducedPotential1D_apply]; simpa [phiOneStaticMinus_apply, solRatio,
    phiOneRatioMinus_apply, sub_eq_add_neg] using
    integral_staticPotential_comb (σ := -1) (Or.inr rfl) hb₀ u (-1)

/-- Exact 1D moduli-space metric `g^+ = 2\sqrt{3}` for purely imaginary modulus
`u \mapsto i u`. -/
theorem moduliMetric1D_phiOneStaticPlus_imag {b₀ u : ℝ} (hb₀u : b₀ + u ∈ Ioo 0 Real.pi) :
    moduliMetric1D (fun x v ↦ phiOneStaticPlus x (I * ((b₀ + v : ℝ) : ℂ))) u =
      ((2 * √3 : ℝ) : ℂ) := by
  simpa [phiOneStaticPlus_apply, solRatio, phiOneRatioPlus_apply] using
    moduliMetric1D_solRatio_affine (σ := 1) (c := I) (Or.inl rfl) (x₀ := 0) (y₀ := b₀ + u)
      (u := u) hb₀u (fun x v ↦ I * ((b₀ + v : ℝ) : ℂ) + ((√3 * x : ℝ) : ℂ))
      (fun _ _ ↦ by push_cast; ring) (fun _ ↦ by push_cast; ring)

/-- Exact 1D moduli-space metric `g^- = 2\sqrt{3}` for purely imaginary modulus
`u \mapsto i u`. -/
theorem moduliMetric1D_phiOneStaticMinus_imag {b₀ u : ℝ} (hb₀u : b₀ + u ∈ Ioo 0 Real.pi) :
    moduliMetric1D (fun x v ↦ phiOneStaticMinus x (I * ((b₀ + v : ℝ) : ℂ))) u =
      ((2 * √3 : ℝ) : ℂ) := by
  simpa [phiOneStaticMinus_apply, solRatio, phiOneRatioMinus_apply, sub_eq_add_neg] using
    moduliMetric1D_solRatio_affine (σ := -1) (c := I) (Or.inr rfl) (x₀ := 0) (y₀ := b₀ + u)
      (u := u) hb₀u (fun x v ↦ I * ((b₀ + v : ℝ) : ℂ) + ((√3 * x : ℝ) : ℂ))
      (fun _ _ ↦ by push_cast; ring) (fun _ ↦ by push_cast; ring)

/-! ### Reduced Lagrangian, Euler–Lagrange Equation, and 2D Metric Degeneracy -/

/-- Explicit evaluation `L_{\mathrm{red}}^\pm = -\sqrt{3}\,\dot{u}^2 + 6\sqrt{3}`. -/
theorem oneSolitonReducedLagrangian_eq (uDot u t : ℝ) :
    reducedLagrangian1D (fun _ ↦ -2 * √3) (fun _ ↦ -6 * √3) (uDot, u, t) =
      -√3 * uDot ^ 2 + 6 * √3 := by rw [reducedLagrangian1D_apply]; ring

/-- Characterization of all `C^2` solutions of the 1D reduced Euler–Lagrange equation:
`\mathrm{EL}(u) = 0 \iff u(t) = c_1 t + c_2`. -/
theorem oneSolitonReducedEL_iff {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    (∀ t : ℝ, TauCeti.eulerLagrange1D
      (reducedLagrangian1D (fun _ ↦ -2 * √3) (fun _ ↦ -6 * √3)) u t = 0) ↔
      ∃ c₁ c₂ : ℝ, ∀ t : ℝ, u t = c₁ * t + c₂ :=
  forall_eulerLagrange1D_reducedLagrangian1D_const_eq_zero_iff hu
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne')

/-- Exact trajectory `u(t) = \sqrt{k^2 - 3}\,t + \beta_r` solves the 1D reduced Euler–Lagrange
equation. -/
theorem oneSolitonReducedEL_exact_sol (k β_r t : ℝ) :
    TauCeti.eulerLagrange1D (reducedLagrangian1D (fun _ ↦ -2 * √3) (fun _ ↦ -6 * √3))
      (fun s ↦ √(k ^ 2 - 3) * s + β_r) t = 0 :=
  (oneSolitonReducedEL_iff ((contDiff_const.mul contDiff_id).add contDiff_const)).mpr
    ⟨√(k ^ 2 - 3), β_r, fun _ ↦ rfl⟩ t

/-- Characterization of all `C^2` solutions in the purely imaginary modulus normalization (`g_0 =
2\sqrt{3}`). -/
theorem oneSolitonReducedEL_imag_iff {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    (∀ t : ℝ, TauCeti.eulerLagrange1D
      (reducedLagrangian1D (fun _ ↦ 2 * √3) (fun _ ↦ -6 * √3)) u t = 0) ↔
      ∃ c₁ c₂ : ℝ, ∀ t : ℝ, u t = c₁ * t + c₂ :=
  forall_eulerLagrange1D_reducedLagrangian1D_const_eq_zero_iff hu
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne')

private lemma moduliMetric_solRatio_complex2D {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {b₀ : ℝ} {u : Fin 2 → ℝ} (hb₀u : b₀ + u 1 ∈ Ioo 0 Real.pi) :
    moduliMetric 2 (fun x v ↦ Complex.log (solRatio σ
      ((I * (b₀ : ℂ) + (v 0 : ℂ) + I * (v 1 : ℂ)) + ((√3 * x : ℝ) : ℂ)))) u =
      oneSolitonComplex2DMetric := by
  have h3p : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  let zpt : ℝ → ℂ := fun x ↦ ((√3 * x + u 0 : ℝ) : ℂ) + I * ((b₀ + u 1 : ℝ) : ℂ)
  let c : Fin 2 → ℂ := ![1, I]
  have hg1 : ∫ x : ℝ, (oneSolitonLogDeriv σ (zpt x)) ^ 2 = -((2 * √3 : ℝ) : ℂ) := by
    simpa [zpt, abs_of_pos h3p, six_div_sqrt_three] using
      integral_oneSolitonLogDeriv_sq_affine hσ √3 (u 0) hb₀u
  have hp : ∀ (i : Fin 2) (x : ℝ), √3 * x + u 0 ≠ 0 →
      moduliPartial 2 (fun y v ↦ Complex.log (solRatio σ
        ((I * (b₀ : ℂ) + (v 0 : ℂ) + I * (v 1 : ℂ)) + ((√3 * y : ℝ) : ℂ)))) i x u =
        c i * oneSolitonLogDeriv σ (zpt x) := fun i x hx ↦ by
    rw [moduliPartial_apply]
    let ψ : (Fin 2 → ℝ) → ℂ := fun v ↦
      (I * (b₀ : ℂ) + (v 0 : ℂ) + I * (v 1 : ℂ)) + ((√3 * x : ℝ) : ℂ)
    have hzpt : ψ u = zpt x := by dsimp only [ψ, zpt]; push_cast; ring
    fin_cases i
    · have h := deriv_log_solRatio_eq hσ (fun s ↦ ψ (Function.update u 0 s))
        (I * ((b₀ + u 1 : ℝ) : ℂ) + ((√3 * x : ℝ) : ℂ)) 1 (u 0)
        (fun s ↦ by dsimp only [ψ]; simp only [Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; push_cast; ring)
        (by simpa [ψ] using hb₀u) (by simpa [ψ, add_comm] using hx)
      rwa [Function.update_eq_self, hzpt] at h
    · have h := deriv_log_solRatio_eq hσ (fun s ↦ ψ (Function.update u 1 s))
        (I * (b₀ : ℂ) + (u 0 : ℂ) + ((√3 * x : ℝ) : ℂ)) I (u 1)
        (fun s ↦ by dsimp only [ψ]; simp only [Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring)
        (by simpa [ψ, add_assoc] using hb₀u) (by simpa [ψ, add_comm] using hx)
      rwa [Function.update_eq_self, hzpt] at h
  have hc_eq : ∀ i j : Fin 2,
      c i * c j * -((2 * √3 : ℝ) : ℂ) = oneSolitonComplex2DMetric i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [c, oneSolitonComplex2DMetric_00,
      oneSolitonComplex2DMetric_01, oneSolitonComplex2DMetric_10,
      oneSolitonComplex2DMetric_11] <;> ring_nf
  ext i j; rw [moduliMetric_apply, ← hc_eq i j, ← hg1, ← integral_const_mul]
  exact integral_congr_ae (by filter_upwards [ae_ne_neg_div h3p.ne' (u 0)] with x hx
                              rw [hp i x hx, hp j x hx]; ring)

/-- Exact degenerate 2×2 target metric `g^+` for `u = u_1 + i u_2` in `\phi_I^+`. -/
theorem moduliMetric_phiOneStaticPlus_complex2D {b₀ : ℝ} {u : Fin 2 → ℝ}
    (hb₀u : b₀ + u 1 ∈ Ioo 0 Real.pi) :
    moduliMetric 2 (fun x v ↦ phiOneStaticPlus x (I * (b₀ : ℂ) + (v 0 : ℂ) + I * (v 1 : ℂ))) u =
      oneSolitonComplex2DMetric := by
  simpa [phiOneStaticPlus_apply, solRatio, phiOneRatioPlus_apply] using
    moduliMetric_solRatio_complex2D (σ := 1) (Or.inl rfl) hb₀u

/-- Exact degenerate 2×2 target metric `g^-` for `u = u_1 + i u_2` in `\phi_I^-`. -/
theorem moduliMetric_phiOneStaticMinus_complex2D {b₀ : ℝ} {u : Fin 2 → ℝ}
    (hb₀u : b₀ + u 1 ∈ Ioo 0 Real.pi) :
    moduliMetric 2 (fun x v ↦ phiOneStaticMinus x (I * (b₀ : ℂ) + (v 0 : ℂ) + I * (v 1 : ℂ))) u =
      oneSolitonComplex2DMetric := by
  simpa [phiOneStaticMinus_apply, solRatio, phiOneRatioMinus_apply, sub_eq_add_neg] using
    moduliMetric_solRatio_complex2D (σ := -1) (Or.inr rfl) hb₀u

/-- Non-invertibility `\det g^\pm = 0` of the 2D complex-modulus target metric. -/
theorem det_oneSolitonComplex2DMetric : oneSolitonComplex2DMetric.det = 0 := by
  rw [Matrix.det_fin_two, oneSolitonComplex2DMetric_00, oneSolitonComplex2DMetric_01,
    oneSolitonComplex2DMetric_10, oneSolitonComplex2DMetric_11]
  linear_combination -((2 * √3 : ℝ) : ℂ) ^ 2 * Complex.I_sq

/-! ### Total Field Energy and Position Expectation Values -/

private lemma k_ne_and_three_lt_sq {k : ℝ} (hk : √3 < |k|) : k ≠ 0 ∧ 3 < k ^ 2 :=
  ⟨fun h0 ↦ by rw [h0, abs_zero] at hk; linarith [Real.sqrt_nonneg 3],
    by rw [← sq_abs k]; nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]⟩

private lemma travelling_densities_ae {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {b₀ k β_r t : ℝ} (hk : √3 < |k|) (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    let φ : ℝ → ℝ → ℂ := fun x s ↦
      Complex.log (solRatio σ (phiOneArg ((β_r : ℂ) + I * (b₀ : ℂ)) k x s))
    let c : ℝ := β_r + √(k ^ 2 - 3) * t
    ∀ᵐ x : ℝ,
      fieldEnergyDensity bulloughDoddPotential φ x t = ((k ^ 2 : ℝ) : ℂ) *
        (oneSolitonLogDeriv σ (((k * x + c : ℝ) : ℂ) + I * (b₀ : ℂ))) ^ 2 ∧
      fieldMomentumDensity φ x t = ((k * √(k ^ 2 - 3) : ℝ) : ℂ) *
        (oneSolitonLogDeriv σ (((k * x + c : ℝ) : ℂ) + I * (b₀ : ℂ))) ^ 2 := by
  obtain ⟨hk_ne, hk_sq⟩ := k_ne_and_three_lt_sq hk
  have hsqrt : √(k ^ 2 - 3) ^ 2 = k ^ 2 - 3 := Real.sq_sqrt (by linarith)
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  filter_upwards [ae_ne_neg_div hk_ne (β_r + √(k ^ 2 - 3) * t)] with x hx
  have harg : phiOneArg ((β_r : ℂ) + I * (b₀ : ℂ)) k x t =
      (((k * x + (β_r + √(k ^ 2 - 3) * t) : ℝ) : ℂ) + I * (b₀ : ℂ)) := by
    rw [phiOneArg_apply]; push_cast; ring
  have him : (phiOneArg ((β_r : ℂ) + I * (b₀ : ℂ)) k x t).im ∈ Ioo 0 Real.pi := by
    simpa [phiOneArg_apply] using hb₀
  have hre : (phiOneArg ((β_r : ℂ) + I * (b₀ : ℂ)) k x t).re ≠ 0 := by
    simpa [phiOneArg_apply, add_comm, add_left_comm, add_assoc] using hx
  have hdt := deriv_log_solRatio_eq hσ (fun s ↦ phiOneArg ((β_r : ℂ) + I * (b₀ : ℂ)) k x s)
    ((β_r : ℂ) + I * (b₀ : ℂ) + ((k * x : ℝ) : ℂ)) (√(k ^ 2 - 3) : ℂ) t
    (fun s ↦ by rw [phiOneArg_apply]; push_cast; ring) him hre
  have hdx := deriv_log_solRatio_eq hσ (fun y ↦ phiOneArg ((β_r : ℂ) + I * (b₀ : ℂ)) k y t)
    ((β_r : ℂ) + I * (b₀ : ℂ) + ((√(k ^ 2 - 3) * t : ℝ) : ℂ)) (k : ℂ) x
    (fun y ↦ by rw [phiOneArg_apply]; push_cast; ring) him hre
  have hne := Complex.slitPlane_ne_zero (solRatio_mem_slitPlane hσ him hre)
  refine ⟨?_, by rw [fieldMomentumDensity_apply, hdt, hdx, harg]; push_cast; ring⟩
  rw [fieldEnergyDensity_apply, hdt, hdx, harg]
  change (1 / 2 : ℂ) * ((√(k ^ 2 - 3) : ℂ) * _) ^ 2 + (1 / 2 : ℂ) * ((k : ℂ) * _) ^ 2 +
    bulloughDoddPotential (Complex.log ((Complex.cosh _ + 2 * σ) / (Complex.cosh _ - σ))) = _
  rw [bulloughDoddPotential_log_solRatio hσ2 (fun h0 ↦ hne (by rw [harg, solRatio, h0, zero_div]))
    (fun h0 ↦ hne (by rw [harg, solRatio, h0, div_zero])), mul_pow, mul_pow,
    show (√(k ^ 2 - 3) : ℂ) ^ 2 = ((k ^ 2 - 3 : ℝ) : ℂ) by exact_mod_cast hsqrt]; push_cast; ring

private lemma fieldEnergy_phiOne_general {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {b₀ k β_r t : ℝ} (hk : √3 < |k|) (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    fieldEnergy bulloughDoddPotential
      (fun x s ↦ Complex.log (solRatio σ (phiOneArg ((β_r : ℂ) + I * (b₀ : ℂ)) k x s))) t =
      -((6 * |k| : ℝ) : ℂ) := by
  obtain ⟨hk_ne, _⟩ := k_ne_and_three_lt_sq hk
  rw [fieldEnergy_apply,
    integral_congr_ae ((travelling_densities_ae hσ hk hb₀).mono fun _ h ↦ h.1),
    integral_const_mul, integral_oneSolitonLogDeriv_sq_affine hσ k (β_r + √(k ^ 2 - 3) * t) hb₀]
  exact_mod_cast (show (k ^ 2 : ℝ) * -(6 / |k|) = -(6 * |k|) by
    rw [← sq_abs k]; field_simp [abs_ne_zero.mpr hk_ne])

/-- Exact finite field energy `E[\varphi_I^+] = -6|k|` (, `NHModuli.tex:144`). -/
theorem fieldEnergy_phiOnePlus {b₀ k β_r t : ℝ} (hk : √3 < |k|) (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    fieldEnergy bulloughDoddPotential (phiOnePlus ((β_r : ℂ) + I * (b₀ : ℂ)) k) t =
      -((6 * |k| : ℝ) : ℂ) := by
  simpa [phiOnePlus_def, solRatio, phiOneRatioPlus_apply] using
    fieldEnergy_phiOne_general (σ := 1) (Or.inl rfl) hk hb₀

/-- Exact finite field energy `E[\varphi_I^-] = -6|k|` (, `NHModuli.tex:144`). -/
theorem fieldEnergy_phiOneMinus {b₀ k β_r t : ℝ} (hk : √3 < |k|) (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    fieldEnergy bulloughDoddPotential (phiOneMinus ((β_r : ℂ) + I * (b₀ : ℂ)) k) t =
      -((6 * |k| : ℝ) : ℂ) := by
  simpa [phiOneMinus_def, solRatio, phiOneRatioMinus_apply, sub_eq_add_neg] using
    fieldEnergy_phiOne_general (σ := -1) (Or.inr rfl) hk hb₀

private lemma positionExpectation_congr_ae {ρ₁ ρ₂ : ℝ → ℂ} (h : ρ₁ =ᵐ[volume] ρ₂) :
    positionExpectation ρ₁ = positionExpectation ρ₂ := by
  rw [positionExpectation_apply, positionExpectation_apply, integral_congr_ae h,
    integral_congr_ae (h.mono fun x hx ↦ congrArg ((x : ℂ) * ·) hx)]

private lemma positionExpectation_affine {H : ℝ → ℂ} (hH0 : Integrable H)
    (hH1 : Integrable fun y : ℝ ↦ (y : ℂ) * H y) (hHQ : ∫ y : ℝ, H y ≠ 0)
    {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    positionExpectation (fun x : ℝ ↦ H (a * x + c)) =
      ((∫ y : ℝ, (y : ℂ) * H y) / (∫ y : ℝ, H y) - (c : ℂ)) / (a : ℂ) := by
  let ρ₀ : ℝ → ℂ := fun x ↦ H (a * x)
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
  have hmul : (fun x : ℝ ↦ (x : ℂ) * ρ₀ x) =
      fun x : ℝ ↦ (a : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * H (a * x)) := funext fun x ↦ by
    dsimp only [ρ₀]; rw [ofReal_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ haC, one_mul]
  have hden : ∫ x : ℝ, ρ₀ x = ((|a|⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, H y := by
    dsimp only [ρ₀]; rw [Measure.integral_comp_mul_left H a, Complex.real_smul, abs_inv]
  have hne : ∫ x : ℝ, ρ₀ x ≠ 0 := by
    rw [hden]; exact mul_ne_zero (ofReal_ne_zero.mpr (inv_ne_zero (abs_ne_zero.mpr ha))) hHQ
  rw [show (fun x : ℝ ↦ H (a * x + c)) = fun x : ℝ ↦ ρ₀ (x - (-c / a)) from
      funext fun x ↦ by dsimp only [ρ₀]; congr 1; field_simp [ha]; ring,
    positionExpectation_sub_right (hH0.comp_mul_left' ha)
      (hmul ▸ (hH1.comp_mul_left' ha).const_mul (a : ℂ)⁻¹) hne (-c / a),
    positionExpectation_apply, hden, hmul, integral_const_mul,
    Measure.integral_comp_mul_left (fun y : ℝ ↦ (y : ℂ) * H y) a, Complex.real_smul, abs_inv]
  push_cast; field_simp [haC, ofReal_ne_zero.mpr (abs_ne_zero.mpr ha), hHQ]; ring

private lemma positionExpectation_energy_momentum_general {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    {b₀ k β_r t : ℝ} (hk : √3 < |k|) (hb₀ : b₀ ∈ Ioo 0 Real.pi) {I1 : ℂ}
    (hI1 : ∫ y : ℝ, (y : ℂ) * (oneSolitonLogDeriv σ ((y : ℂ) + I * (b₀ : ℂ))) ^ 2 = I1) :
    let φ : ℝ → ℝ → ℂ := fun x s ↦
      Complex.log (solRatio σ (phiOneArg ((β_r : ℂ) + I * (b₀ : ℂ)) k x s))
    positionExpectation (fun x ↦ fieldEnergyDensity bulloughDoddPotential φ x t) =
      (I1 / (-6) - ((β_r + √(k ^ 2 - 3) * t : ℝ) : ℂ)) / (k : ℂ) ∧
    positionExpectation (fun x ↦ fieldMomentumDensity φ x t) =
      (I1 / (-6) - ((β_r + √(k ^ 2 - 3) * t : ℝ) : ℂ)) / (k : ℂ) := by
  obtain ⟨hk_ne, hk_sq⟩ := k_ne_and_three_lt_sq hk
  obtain ⟨hH0, hH1⟩ := integrable_std_sq_and_mul hσ hb₀
  have hHQ := integral_oneSolitonLogDeriv_sq_std hσ hb₀
  have hstd := (positionExpectation_affine hH0 hH1 (by rw [hHQ]; norm_num) hk_ne
    (β_r + √(k ^ 2 - 3) * t)).trans (by rw [hHQ, hI1])
  have hae := travelling_densities_ae hσ (β_r := β_r) (t := t) hk hb₀
  exact ⟨by rwa [positionExpectation_congr_ae (hae.mono fun _ h ↦ h.1),
      positionExpectation_const_mul (ofReal_ne_zero.mpr (pow_ne_zero 2 hk_ne))],
    by rwa [positionExpectation_congr_ae (hae.mono fun _ h ↦ h.2), positionExpectation_const_mul
      (ofReal_ne_zero.mpr (mul_ne_zero hk_ne (Real.sqrt_pos.mpr (by linarith)).ne'))]⟩

private lemma phiOnePlus_eq_solRatio (β : ℂ) (k : ℝ) :
    phiOnePlus β k = fun x s ↦ Complex.log (solRatio 1 (phiOneArg β k x s)) :=
  funext₂ fun _ _ ↦ by simp [phiOnePlus_apply, solRatio, phiOneRatioPlus_apply]

private lemma phiOneMinus_eq_solRatio (β : ℂ) (k : ℝ) :
    phiOneMinus β k = fun x s ↦ Complex.log (solRatio (-1) (phiOneArg β k x s)) :=
  funext₂ fun _ _ ↦ by simp [phiOneMinus_apply, solRatio, phiOneRatioMinus_apply, sub_eq_add_neg]

/-- Exact centre-of-mass expectation `<x>_t` with respect to energy density for `\varphi_I^+`. -/
theorem positionExpectation_energy_phiOnePlus {b₀ k β_r t : ℝ}
    (hk : √3 < |k|) (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    positionExpectation (fun x ↦
      fieldEnergyDensity bulloughDoddPotential (phiOnePlus ((β_r : ℂ) + I * (b₀ : ℂ)) k) x t) =
      -((β_r : ℂ) + I * (b₀ : ℂ) + ((√(k ^ 2 - 3) * t : ℝ) : ℂ) -
        2 * Real.pi * I / 3) / (k : ℂ) := by
  rw [phiOnePlus_eq_solRatio, (positionExpectation_energy_momentum_general (σ := 1) (Or.inl rfl)
    (β_r := β_r) (t := t) hk hb₀
    (integral_mul_oneSolitonLogDeriv_plus_sq hb₀)).1]; push_cast; ring

/-- Exact centre-of-mass expectation `<x>_t` with respect to energy density for `\varphi_I^-`. -/
theorem positionExpectation_energy_phiOneMinus {b₀ k β_r t : ℝ}
    (hk : √3 < |k|) (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    positionExpectation (fun x ↦
      fieldEnergyDensity bulloughDoddPotential (phiOneMinus ((β_r : ℂ) + I * (b₀ : ℂ)) k) x t) =
      -((β_r : ℂ) + I * (b₀ : ℂ) + ((√(k ^ 2 - 3) * t : ℝ) : ℂ) -
        Real.pi * I / 3) / (k : ℂ) := by
  rw [phiOneMinus_eq_solRatio, (positionExpectation_energy_momentum_general (σ := -1) (Or.inr rfl)
    (β_r := β_r) (t := t) hk hb₀
    (integral_mul_oneSolitonLogDeriv_minus_sq hb₀)).1]; push_cast; ring

/-- Exact centre-of-mass expectation `<x>_t` with respect to momentum density for
`\varphi_I^+`. -/
theorem positionExpectation_momentum_phiOnePlus {b₀ k β_r t : ℝ}
    (hk : √3 < |k|) (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    positionExpectation (fun x ↦
      fieldMomentumDensity (phiOnePlus ((β_r : ℂ) + I * (b₀ : ℂ)) k) x t) =
      -((β_r : ℂ) + I * (b₀ : ℂ) + ((√(k ^ 2 - 3) * t : ℝ) : ℂ) -
        2 * Real.pi * I / 3) / (k : ℂ) := by
  rw [phiOnePlus_eq_solRatio, (positionExpectation_energy_momentum_general (σ := 1) (Or.inl rfl)
    (β_r := β_r) (t := t) hk hb₀
    (integral_mul_oneSolitonLogDeriv_plus_sq hb₀)).2]; push_cast; ring

/-- Exact centre-of-mass expectation `<x>_t` with respect to momentum density for
`\varphi_I^-`. -/
theorem positionExpectation_momentum_phiOneMinus {b₀ k β_r t : ℝ}
    (hk : √3 < |k|) (hb₀ : b₀ ∈ Ioo 0 Real.pi) :
    positionExpectation (fun x ↦
      fieldMomentumDensity (phiOneMinus ((β_r : ℂ) + I * (b₀ : ℂ)) k) x t) =
      -((β_r : ℂ) + I * (b₀ : ℂ) + ((√(k ^ 2 - 3) * t : ℝ) : ℂ) -
        Real.pi * I / 3) / (k : ℂ) := by
  rw [phiOneMinus_eq_solRatio, (positionExpectation_energy_momentum_general (σ := -1) (Or.inr rfl)
    (β_r := β_r) (t := t) hk hb₀
    (integral_mul_oneSolitonLogDeriv_minus_sq hb₀)).2]; push_cast; ring

/-! ### Joint Intended-Domain Benchmark Witness -/

/-- Joint non-vacuity sanity witness at `(b₀ = π/2, k = 2, β_r = 1, t = 0, u = 0)` verifying the
real 1D moduli metric, reduced potential, degenerate 2D metric, finite energy `E = -12`, and exact
`\mathcal{PT}`-shifted expectation values vs `printedOneSolitonExpectation`. -/
theorem oneSolitonModuli_benchmark_witness :
    let b₀ : ℝ := Real.pi / 2
    let k : ℝ := 2
    let β_r : ℝ := 1
    let t : ℝ := 0
    let u : ℝ := 0
    moduliMetric1D (fun x v ↦ phiOneStaticPlus x (I * (b₀ : ℂ) + (v : ℂ))) u =
        -((2 * √3 : ℝ) : ℂ) ∧
      reducedPotential1D bulloughDoddPotential
          (fun x v ↦ phiOneStaticPlus x (I * (b₀ : ℂ) + (v : ℂ))) u = -((6 * √3 : ℝ) : ℂ) ∧
      fieldEnergy bulloughDoddPotential (phiOnePlus ((β_r : ℂ) + I * (b₀ : ℂ)) k) t = -12 ∧
      fieldEnergy bulloughDoddPotential (phiOneMinus ((β_r : ℂ) + I * (b₀ : ℂ)) k) t = -12 ∧
      positionExpectation (fun x ↦ fieldEnergyDensity bulloughDoddPotential
          (phiOnePlus ((β_r : ℂ) + I * (b₀ : ℂ)) k) x t) = -1 / 2 + I * (Real.pi : ℂ) / 12 ∧
      positionExpectation (fun x ↦ fieldEnergyDensity bulloughDoddPotential
          (phiOneMinus ((β_r : ℂ) + I * (b₀ : ℂ)) k) x t) = -1 / 2 - I * (Real.pi : ℂ) / 12 ∧
      printedOneSolitonExpectation ((β_r : ℂ) + I * (b₀ : ℂ)) k t =
        1 / 2 + I * (Real.pi : ℂ) / 4 ∧
      oneSolitonComplex2DMetric.det = 0 := by
  have hb₀ : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hk : √3 < |(2 : ℝ)| := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨moduliMetric1D_phiOneStaticPlus hb₀ 0, reducedPotential1D_phiOneStaticPlus hb₀ 0,
    by rw [fieldEnergy_phiOnePlus hk hb₀, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num,
    by rw [fieldEnergy_phiOneMinus hk hb₀, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num,
    by rw [positionExpectation_energy_phiOnePlus hk hb₀]; push_cast; ring,
    by rw [positionExpectation_energy_phiOneMinus hk hb₀]; push_cast; ring,
    by rw [printedOneSolitonExpectation_apply]; push_cast; ring, det_oneSolitonComplex2DMetric⟩

end Papers.arxiv_2208_03199
