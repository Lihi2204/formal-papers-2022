module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Papers.arxiv_2210_02280.ThetaFunctions

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.ModularForms.Discriminant
import Papers.arxiv_2210_02280.UnitaryModularZero
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jacobi Derivative Identity and Shifted Theta Identities (Notes 2.1--2.3)

This module proves Jacobi's derivative identity
$\partial_z \vartheta_{11}(\tau, 0) = -2\pi \eta(\tau)^3$ under standard Lean axioms using
`eq_zero_of_sl2z_weighted_norm_invariant_tendsto_zero`, together with the shifted-theta
identities of Notes 2.1, 2.2, and 2.3 of Minoru Wakimoto, *Mock theta functions and indefinite
modular forms II* (`arXiv:2210.02280v2`).

## Main declarations

- `hasDerivAt_vartheta11_zero`, `deriv_vartheta11_zero_eq_mul_jacobiTheta₂'`,
  `deriv_vartheta11_zero`, `deriv_vartheta11_zero_ne_zero`: closed form and Jacobi's identity
  $\partial_z \vartheta_{11}(\tau, 0) = -2\pi \eta(\tau)^3$.
- `thetaMinus_shift_half_nat_sub_one`, `thetaMinus_shift_half_nat`: Note 2.1.
- `thetaMinus_neg_half_shift_add_sub_one`, `thetaMinus_half_shift_sub_sub_one`,
  `thetaMinus_neg_half_shift_add`, `thetaMinus_half_shift_sub`: Note 2.2.
- `vartheta11_half_add_sub_one`, `vartheta11_half_sub_sub_one`,
  `vartheta11_half_add_shift`, `vartheta11_half_sub_shift`: Note 2.3.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v2`):
- Section 2, Notes 2.1, 2.2, and 2.3, lines 350--443.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped Manifold ModularForm Real UpperHalfPlane

namespace Papers.arxiv_2210_02280

private lemma cexp_eq_cexp_of_add_int {a b : ℂ} (k : ℤ) (h : a = b + (k : ℂ) * (2 * π * I)) :
    cexp a = cexp b := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_pi_I_mul_int (n : ℤ) : cexp (2 * π * I * n * (1 / 2 : ℂ)) = (-1 : ℂ) ^ n := by
  rw [show (2 : ℂ) * π * I * n * (1 / 2 : ℂ) = n * (π * I) by ring, Complex.exp_int_mul,
    Complex.exp_pi_mul_I]

/-! ### Jacobi's derivative identity $\partial_z \vartheta_{11}(\tau, 0) = -2\pi\eta(\tau)^3$ -/

/-- Closed form for the $z$-derivative of `vartheta11` at $z = 0$:
$\partial_z \vartheta_{11}(\tau, 0) = i \, e^{\pi i \tau / 4} \theta'((1+\tau)/2, \tau)$. -/
theorem hasDerivAt_vartheta11_zero {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (vartheta11 τ) (I * cexp (π * I * τ / 4) * jacobiTheta₂' ((1 + τ) / 2) τ) 0 := by
  have heq : vartheta11 τ = fun z ↦
      I * cexp (π * I * τ / 4 + π * I * z) * jacobiTheta₂ (z + (1 + τ) / 2) τ :=
    funext (vartheta11_eq_mul_jacobiTheta₂ τ)
  rw [heq]
  have h1 : HasDerivAt (fun z ↦ I * cexp (π * I * τ / 4 + π * I * z))
      (I * (cexp (π * I * τ / 4 + π * I * 0) * (π * I))) 0 := by
    have hin : HasDerivAt (fun z : ℂ ↦ π * I * τ / 4 + π * I * z) (π * I) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (π * I)).const_add (π * I * τ / 4)
    exact hin.cexp.const_mul I
  have h2 : HasDerivAt (fun z ↦ jacobiTheta₂ (z + (1 + τ) / 2) τ)
      (jacobiTheta₂' ((1 + τ) / 2) τ) 0 := by
    have hcomp := (hasDerivAt_jacobiTheta₂_fst (0 + (1 + τ) / 2) hτ).comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).add_const ((1 + τ) / 2))
    simpa only [Function.comp_def, id_eq, zero_add, mul_one] using hcomp
  have hzero : jacobiTheta₂ ((1 + τ) / 2) τ = 0 := by
    rw [← jacobiTheta₂_neg_left, ← neg_div]
    exact jacobiTheta₂_neg_one_add_div_two_eq_zero hτ
  simpa only [Pi.mul_def, zero_add, hzero, mul_zero, add_zero] using h1.mul h2

theorem deriv_vartheta11_zero_eq_mul_jacobiTheta₂' {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (vartheta11 τ) 0 = I * cexp (π * I * τ / 4) * jacobiTheta₂' ((1 + τ) / 2) τ :=
  (hasDerivAt_vartheta11_zero hτ).deriv

private lemma summable_abs_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ ↦ |(n : ℝ)| * Real.exp (-c * (n : ℝ) ^ 2) := by
  have hr : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hbound : Summable fun n : ℤ ↦ (2 / c) * (Real.exp (-(c / 2))) ^ n.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨(summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (2 / c),
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (2 / c) |>.congr
        fun n ↦ by simp⟩
  refine hbound.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have hnat : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hsq : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
    rw [← hnat]
    have hpow : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
      rcases n.natAbs with _ | k
      · simp
      · have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by norm_cast; omega
        nlinarith
    calc
      (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := hpow
      _ = (n : ℝ) ^ 2 := by rw [hnat, sq_abs]
  have hexp1 : (c / 2) * |(n : ℝ)| ≤ Real.exp ((c / 2) * (n : ℝ) ^ 2) := by
    have h1 : (c / 2) * |(n : ℝ)| ≤ (c / 2) * (n : ℝ) ^ 2 := by gcongr
    have h2 : (c / 2) * (n : ℝ) ^ 2 + 1 ≤ Real.exp ((c / 2) * (n : ℝ) ^ 2) :=
      Real.add_one_le_exp _
    linarith
  have hexp2 : Real.exp (-(c / 2) * (n : ℝ) ^ 2) ≤ (Real.exp (-(c / 2))) ^ n.natAbs := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith [hnat, hsq]
  calc
    |(n : ℝ)| * Real.exp (-c * (n : ℝ) ^ 2)
      = (2 / c) * ((c / 2) * |(n : ℝ)|) * Real.exp (-c * (n : ℝ) ^ 2) := by field_simp [hc.ne']
    _ ≤ (2 / c) * Real.exp ((c / 2) * (n : ℝ) ^ 2) * Real.exp (-c * (n : ℝ) ^ 2) := by
        gcongr
    _ = (2 / c) * Real.exp (-(c / 2) * (n : ℝ) ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (2 / c) * (Real.exp (-(c / 2))) ^ n.natAbs := by gcongr

private lemma norm_jacobiTheta₂'_term_half_add (n : ℤ) (τ : ℂ) :
    ‖jacobiTheta₂'_term n ((1 + τ) / 2) τ‖ =
      2 * π * |(n : ℝ)| * Real.exp (-π * ((n : ℝ) ^ 2 + (n : ℝ)) * τ.im) := by
  simp only [jacobiTheta₂'_term, jacobiTheta₂_term, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_intCast,
    Complex.norm_exp, mul_one]
  have hre : (2 * π * I * (n : ℂ) * ((1 + τ) / 2) + π * I * (n : ℂ) ^ 2 * τ).re =
      -π * ((n : ℝ) ^ 2 + (n : ℝ)) * τ.im := by
    rw [show 2 * π * I * (n : ℂ) * ((1 + τ) / 2) + π * I * (n : ℂ) ^ 2 * τ =
        ((((π * ((n : ℝ) ^ 2 + (n : ℝ)) : ℝ) : ℂ) * τ + ((π * (n : ℝ) : ℝ) : ℂ)) * I) by
          push_cast; ring]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre]

private lemma differentiableOn_jacobiTheta₂'_half_add :
    DifferentiableOn ℂ (fun τ ↦ jacobiTheta₂' ((1 + τ) / 2) τ)
      UpperHalfPlane.upperHalfPlaneSet := by
  intro τ₀ hτ₀
  obtain ⟨T, hT0, hTτ₀⟩ := exists_between hτ₀
  let U : Set ℂ := {τ : ℂ | T < τ.im}
  have hU_open : IsOpen U := continuous_im.isOpen_preimage _ isOpen_Ioi
  have hU_diff :
      DifferentiableOn ℂ (fun τ ↦ ∑' n : ℤ, jacobiTheta₂'_term n ((1 + τ) / 2) τ) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun n : ℤ ↦
        (2 * π * Real.exp (π * T)) * (|(n : ℝ)| * Real.exp (-(π * T / 2) * (n : ℝ) ^ 2)))
      ((summable_abs_mul_exp_neg_sq (by positivity)).mul_left _) (fun n ↦ ?_) hU_open
      (fun n τ hτ ↦ ?_)
    · apply Differentiable.differentiableOn
      unfold jacobiTheta₂'_term jacobiTheta₂_term
      fun_prop
    · rw [norm_jacobiTheta₂'_term_half_add]
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 + (n : ℝ) := by
        have hZ : 0 ≤ n * (n + 1) := by
          rcases le_or_gt 0 n with hn | hn
          · exact mul_nonneg hn (by omega)
          · exact mul_nonneg_of_nonpos_of_nonpos hn.le (by omega)
        exact_mod_cast (by linarith : 0 ≤ n ^ 2 + n)
      have hτT : ((n : ℝ) ^ 2 / 2 - 1) * T ≤ ((n : ℝ) ^ 2 + (n : ℝ)) * τ.im := by
        have h1 : ((n : ℝ) ^ 2 / 2 - 1) ≤ (n : ℝ) ^ 2 + (n : ℝ) := by nlinarith
        exact (mul_le_mul_of_nonneg_right h1 hT0.le).trans
          (mul_le_mul_of_nonneg_left (le_of_lt hτ) hnn)
      have hexp : Real.exp (-π * ((n : ℝ) ^ 2 + (n : ℝ)) * τ.im) ≤
          Real.exp (π * T) * Real.exp (-(π * T / 2) * (n : ℝ) ^ 2) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left hτT Real.pi_pos.le]
      calc
        2 * π * |(n : ℝ)| * Real.exp (-π * ((n : ℝ) ^ 2 + (n : ℝ)) * τ.im)
          ≤ 2 * π * |(n : ℝ)| *
              (Real.exp (π * T) * Real.exp (-(π * T / 2) * (n : ℝ) ^ 2)) := by
              gcongr
        _ = 2 * π * Real.exp (π * T) *
              (|(n : ℝ)| * Real.exp (-(π * T / 2) * (n : ℝ) ^ 2)) := by
            ring
  have hmem : τ₀ ∈ U := hTτ₀
  exact ((hU_diff.differentiableAt (hU_open.mem_nhds hmem)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).differentiableWithinAt

private lemma eq_of_sq_eq_of_re_pos {w₁ w₂ : ℂ} (hsq : w₁ ^ 2 = w₂ ^ 2)
    (h₁ : 0 < w₁.re) (h₂ : 0 < w₂.re) : w₁ = w₂ := by
  have hprod : (w₁ - w₂) * (w₁ + w₂) = 0 := by linear_combination hsq
  have hne : w₁ + w₂ ≠ 0 := by
    intro h0
    have hre : (w₁ + w₂).re = 0 := by rw [h0, Complex.zero_re]
    rw [Complex.add_re] at hre
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)

private lemma csqrt_I_inv_mul_csqrt_eq_inv_cpow_I_div {τ : ℂ} (hτ : 0 < τ.im) :
    (Complex.sqrt I)⁻¹ * Complex.sqrt τ = ((I / τ) ^ (1 / 2 : ℂ))⁻¹ := by
  have hre_I_div : 0 < (I / τ).re := by
    rw [Complex.div_re, Complex.I_re, Complex.I_im]
    simp only [zero_mul, zero_div, one_mul, zero_add]
    exact div_pos hτ (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero ⟨τ, hτ⟩))
  have hcpow_sqrt : (I / τ) ^ (1 / 2 : ℂ) = Complex.sqrt (I / τ) := by rw [one_div]; rfl
  have hre_cpow : 0 < ((I / τ) ^ (1 / 2 : ℂ)).re := by
    rw [hcpow_sqrt]
    exact (Complex.sqrt_re_pos_iff (I / τ)).mpr (Or.inl hre_I_div)
  have hre_inv : 0 < (((I / τ) ^ (1 / 2 : ℂ))⁻¹).re := by
    rw [Complex.inv_re]
    have hne : ((I / τ) ^ (1 / 2 : ℂ)) ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hre_cpow; exact lt_irrefl _ hre_cpow
    exact div_pos hre_cpow (Complex.normSq_pos.mpr hne)
  have hre_sqrtI : (Complex.sqrt I).re = 1 / √2 := by
    rw [Complex.sqrt, Complex.cpow_inv_two_re]
    simp only [Complex.norm_I, Complex.I_re, add_zero]
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have him_sqrtI : (Complex.sqrt I).im = 1 / √2 := by
    rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt (by simp)]
    simp only [Complex.norm_I, Complex.I_re, sub_zero]
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hre_sqrtτ : 0 < (Complex.sqrt τ).re :=
    (Complex.sqrt_re_pos_iff τ).mpr (UpperHalfPlane.mem_slitPlane ⟨τ, hτ⟩)
  have him_sqrtτ : 0 ≤ (Complex.sqrt τ).im := by
    rw [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt hτ.le]
    exact Real.sqrt_nonneg _
  have hre_w₁ : 0 < ((Complex.sqrt I)⁻¹ * Complex.sqrt τ).re := by
    have hnormI : Complex.normSq (Complex.sqrt I) = 1 := by
      rw [Complex.normSq_apply, hre_sqrtI, him_sqrtI]; ring_nf; norm_num
    rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, hnormI, div_one, div_one,
      hre_sqrtI, him_sqrtI]
    have h2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    have ha : 0 < 1 / √2 * (Complex.sqrt τ).re := mul_pos (one_div_pos.mpr h2) hre_sqrtτ
    have hb : 0 ≤ 1 / √2 * (Complex.sqrt τ).im := mul_nonneg (one_div_pos.mpr h2).le him_sqrtτ
    linarith
  refine eq_of_sq_eq_of_re_pos ?_ hre_w₁ hre_inv
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  rw [mul_pow, inv_pow, inv_pow, Complex.sq_sqrt, Complex.sq_sqrt, hcpow_sqrt,
    Complex.sq_sqrt, inv_div, div_eq_mul_inv, inv_I]
  ring

private lemma eta_eq_mul_tprod {τ : ℂ} :
    ModularForm.eta τ =
      cexp (2 * π * I * τ / 24) * ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) :=
  TauCeti.ModularForm.eta_eq_exp_mul_tprod τ

/-- **Jacobi's derivative identity**: for every $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$,
$\partial_z \vartheta_{11}(\tau, 0) = -2 \pi \eta(\tau)^3$.
Proved under standard Lean axioms by applying `eq_zero_of_sl2z_weighted_norm_invariant_tendsto_zero`
to $\tau \mapsto \partial_z \vartheta_{11}(\tau, 0) / (-2 \pi \eta(\tau)^3) - 1$. -/
theorem deriv_vartheta11_zero {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (vartheta11 τ) 0 = -2 * π * ModularForm.eta τ ^ 3 := by
  let g : ℍ → ℂ := fun z ↦
    deriv (vartheta11 (z : ℂ)) 0 / (-2 * π * ModularForm.eta (z : ℂ) ^ 3) - 1
  let d : Fin 1 → ℍ → ℂ := fun _ z ↦ g z
  have hg_eq : ∀ z : ℍ, g z =
      (I * cexp (π * I * (z : ℂ) / 4) * jacobiTheta₂' ((1 + (z : ℂ)) / 2) (z : ℂ)) /
        (-2 * π * ModularForm.eta (z : ℂ) ^ 3) - 1 := fun z ↦ by
    simp only [g, deriv_vartheta11_zero_eq_mul_jacobiTheta₂' z.im_pos]
  have hd_mdiff : ∀ i : Fin 1, MDiff (d i) := by
    intro _
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro z hz
    have heq : (fun w : ℂ ↦ d 0 (UpperHalfPlane.ofComplex w)) =ᶠ[nhdsWithin z
        UpperHalfPlane.upperHalfPlaneSet]
        fun w ↦ (I * cexp (π * I * w / 4) * jacobiTheta₂' ((1 + w) / 2) w) /
          (-2 * π * ModularForm.eta w ^ 3) - 1 := by
      filter_upwards [nhdsWithin_le_nhds (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)]
        with w hw
      simp only [d, hg_eq, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    have hnum : DifferentiableWithinAt ℂ
        (fun w ↦ I * cexp (π * I * w / 4) * jacobiTheta₂' ((1 + w) / 2) w)
        UpperHalfPlane.upperHalfPlaneSet z :=
      ((DifferentiableAt.cexp (by fun_prop)).const_mul I).differentiableWithinAt.mul
        (differentiableOn_jacobiTheta₂'_half_add z hz)
    have hden : DifferentiableWithinAt ℂ (fun w ↦ -2 * π * ModularForm.eta w ^ 3)
        UpperHalfPlane.upperHalfPlaneSet z :=
      ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 3 |>.const_mul
        (-2 * π : ℂ)).differentiableWithinAt
    have hden_ne : (-2 * π * ModularForm.eta z ^ 3 : ℂ) ≠ 0 :=
      mul_ne_zero (by simp [Real.pi_ne_zero]) (pow_ne_zero 3 (ModularForm.eta_ne_zero hz))
    exact ((hnum.div hden hden_ne).sub_const 1).congr_of_eventuallyEq heq (by
      simp only [d, hg_eq, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
        UpperHalfPlane.coe_mk, Pi.div_apply])
  have hg_T : ∀ z : ℍ, g (ModularGroup.T • z) = g z := by
    intro z
    have hTcoe : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm]
    have hderT : deriv (vartheta11 ((ModularGroup.T • z : ℍ) : ℂ)) 0 =
        cexp (π * I / 4) * deriv (vartheta11 (z : ℂ)) 0 := by
      rw [hTcoe]
      have heq : vartheta11 ((z : ℂ) + 1) = fun w ↦ cexp (π * I / 4) * vartheta11 (z : ℂ) w :=
        funext (vartheta11_add_one_tau (z : ℂ))
      rw [heq, deriv_const_mul_field]
    have hetaT : ModularForm.eta ((ModularGroup.T • z : ℍ) : ℂ) ^ 3 =
        cexp (π * I / 4) * ModularForm.eta (z : ℂ) ^ 3 := by
      rw [hTcoe, eta_eq_mul_tprod, eta_eq_mul_tprod, mul_pow, mul_pow]
      have hq : cexp (2 * π * I * ((z : ℂ) + 1)) = cexp (2 * π * I * (z : ℂ)) := by
        rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hexp : cexp (2 * π * I * ((z : ℂ) + 1) / 24) ^ 3 =
          cexp (π * I / 4) * cexp (2 * π * I * (z : ℂ) / 24) ^ 3 := by
        simp only [← Complex.exp_nat_mul, Nat.cast_ofNat]
        rw [← Complex.exp_add]; congr 1; ring
      rw [hq, hexp, mul_assoc]
    simp only [g, hderT, hetaT]
    have hcexp : cexp (π * I / 4) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hcexp]
  have hg_S : ∀ z : ℍ, g (ModularGroup.S • z) = g z := by
    intro z
    have hScoe : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul]; simp [neg_div, one_div]
    let w : ℂ := (Complex.sqrt I)⁻¹ * Complex.sqrt (z : ℂ)
    have hderS : deriv (vartheta11 (-1 / (z : ℂ))) 0 =
        (-I * (z : ℂ)) * w * deriv (vartheta11 (z : ℂ)) 0 := by
      have hSz : 0 < (-1 / (z : ℂ)).im := hScoe ▸ (ModularGroup.S • z).im_pos
      rw [deriv_vartheta11_zero_eq_mul_jacobiTheta₂' hSz,
        deriv_vartheta11_zero_eq_mul_jacobiTheta₂' z.im_pos,
        jacobiTheta₂'_functional_equation ((1 + -1 / (z : ℂ)) / 2) (-1 / (z : ℂ))]
      have hz0 : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
      have hdiv : ((1 + -1 / (z : ℂ)) / 2) / (-1 / (z : ℂ)) = (1 - (z : ℂ)) / 2 := by
        field_simp [hz0]; ring
      have hτinv : -1 / (-1 / (z : ℂ)) = (z : ℂ) := by field_simp [hz0]
      have hj0 : jacobiTheta₂ ((1 - (z : ℂ)) / 2) (z : ℂ) = 0 := by
        rw [show (1 - (z : ℂ)) / 2 = -(1 + (z : ℂ)) / 2 + 1 by ring, jacobiTheta₂_add_left]
        exact jacobiTheta₂_neg_one_add_div_two_eq_zero z.im_pos
      have hj' : jacobiTheta₂' ((1 - (z : ℂ)) / 2) (z : ℂ) =
          -jacobiTheta₂' ((1 + (z : ℂ)) / 2) (z : ℂ) := by
        rw [show (1 - (z : ℂ)) / 2 = -((1 + (z : ℂ)) / 2 - 1) by ring, jacobiTheta₂'_neg_left,
          ← jacobiTheta₂'_add_left ((1 + (z : ℂ)) / 2 - 1) (z : ℂ), sub_add_cancel]
      have hsqrt : 1 / (-I * (-1 / (z : ℂ))) ^ (1 / 2 : ℂ) = w := by
        rw [one_div, show -I * (-1 / (z : ℂ)) = I / (z : ℂ) by ring]
        exact (csqrt_I_inv_mul_csqrt_eq_inv_cpow_I_div z.im_pos).symm
      have hexp : cexp (π * I * (-1 / (z : ℂ)) / 4) *
          cexp (-π * I * ((1 + -1 / (z : ℂ)) / 2) ^ 2 / (-1 / (z : ℂ))) =
          -I * cexp (π * I * (z : ℂ) / 4) := by
        rw [← Complex.exp_add, show π * I * (-1 / (z : ℂ)) / 4 +
            -π * I * ((1 + -1 / (z : ℂ)) / 2) ^ 2 / (-1 / (z : ℂ)) =
            -(π / 2 * I) + π * I * (z : ℂ) / 4 by field_simp [hz0]; ring,
          Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
      have hII : I * (-I * cexp (π * I * (z : ℂ) / 4)) = cexp (π * I * (z : ℂ) / 4) := by
        rw [← mul_assoc, mul_neg, I_mul_I]; ring
      rw [hdiv, hτinv, hj0, mul_zero, sub_zero, hj', hsqrt]
      calc
        I * cexp (π * I * (-1 / (z : ℂ)) / 4) *
            (w * cexp (-π * I * ((1 + -1 / (z : ℂ)) / 2) ^ 2 / (-1 / (z : ℂ))) /
              (-1 / (z : ℂ)) * -jacobiTheta₂' ((1 + (z : ℂ)) / 2) (z : ℂ))
          = I * (cexp (π * I * (-1 / (z : ℂ)) / 4) *
              cexp (-π * I * ((1 + -1 / (z : ℂ)) / 2) ^ 2 / (-1 / (z : ℂ)))) *
              w * (z : ℂ) * jacobiTheta₂' ((1 + (z : ℂ)) / 2) (z : ℂ) := by
              field_simp [hz0]
        _ = cexp (π * I * (z : ℂ) / 4) * w * (z : ℂ) *
              jacobiTheta₂' ((1 + (z : ℂ)) / 2) (z : ℂ) := by rw [hexp, hII]
        _ = (-I * (z : ℂ)) * w *
              (I * cexp (π * I * (z : ℂ) / 4) * jacobiTheta₂' ((1 + (z : ℂ)) / 2) (z : ℂ)) := by
              rw [show (-I * (z : ℂ)) * w * (I * cexp (π * I * (z : ℂ) / 4) *
                  jacobiTheta₂' ((1 + (z : ℂ)) / 2) (z : ℂ)) =
                  -(I * I) * cexp (π * I * (z : ℂ) / 4) * w * (z : ℂ) *
                    jacobiTheta₂' ((1 + (z : ℂ)) / 2) (z : ℂ) by ring,
                I_mul_I]
              ring
    have hetaS : ModularForm.eta (-1 / (z : ℂ)) ^ 3 = w ^ 3 * ModularForm.eta (z : ℂ) ^ 3 := by
      have h := ModularForm.eta_comp_eq_csqrt_I_inv z.im_pos
      change ModularForm.eta (-1 / (z : ℂ)) =
        (Complex.sqrt I)⁻¹ * (Complex.sqrt (z : ℂ) * ModularForm.eta (z : ℂ)) at h
      rw [h, ← mul_assoc]
      change (w * ModularForm.eta (z : ℂ)) ^ 3 = _
      ring
    have hwsq : w ^ 2 = -I * (z : ℂ) := by
      dsimp only [w]
      rw [mul_pow, inv_pow, Complex.sq_sqrt, Complex.sq_sqrt, inv_I]
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0, zero_pow (by norm_num)] at hwsq
      have him : (-I * (z : ℂ)).re = 0 := by rw [← hwsq, Complex.zero_re]
      rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at him
      exact z.im_pos.ne' him
    simp only [g, hScoe, hderS, hetaS]
    rw [← hwsq]
    have hpow : w ^ 2 * w * deriv (vartheta11 (z : ℂ)) 0 /
        (-2 * π * (w ^ 3 * ModularForm.eta (z : ℂ) ^ 3)) =
        deriv (vartheta11 (z : ℂ)) 0 / (-2 * π * ModularForm.eta (z : ℂ) ^ 3) := by
      field_simp [hw_ne]
    rw [hpow]
  have hg_cusp : Filter.Tendsto g UpperHalfPlane.atImInfty (nhds 0) := by
    have hquot : ∀ z : ℍ,
        g z = (I * jacobiTheta₂' ((1 + (z : ℂ)) / 2) (z : ℂ)) /
          (-2 * π * (∏' n : ℕ, (1 - cexp (2 * π * I * (z : ℂ)) ^ (n + 1))) ^ 3) - 1 := by
      intro z
      rw [hg_eq, eta_eq_mul_tprod, mul_pow]
      have hqpow : cexp (2 * π * I * (z : ℂ) / 24) ^ 3 = cexp (π * I * (z : ℂ) / 4) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hqpow]
      have hexp : cexp (π * I * (z : ℂ) / 4) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hexp]
    have htprod : Filter.Tendsto
        (fun z : ℍ ↦ (∏' n : ℕ, (1 - cexp (2 * π * I * (z : ℂ)) ^ (n + 1))) ^ 3)
        UpperHalfPlane.atImInfty (nhds 1) := by
      have hq0 := UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one
      have hq0' : Filter.Tendsto (fun z : ℍ ↦ cexp (2 * π * I * (z : ℂ)))
          UpperHalfPlane.atImInfty (nhds 0) := by
        simpa [Function.Periodic.qParam] using hq0
      have h1 := TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ ↦ (1 : ℂ)) hq0'
        (by simpa using hq0')
      simpa using (h1.pow 3)
    have hj'_lim : Filter.Tendsto
        (fun z : ℍ ↦ jacobiTheta₂' ((1 + (z : ℂ)) / 2) (z : ℂ))
        UpperHalfPlane.atImInfty (nhds (2 * π * I)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      let C : ℝ := 2 * π * ∑' n : ℤ, |(n : ℝ)| * Real.exp (-(π / 2) * (n : ℝ) ^ 2)
      have hdecay : Filter.Tendsto
          (fun z : ℍ ↦ C * Real.exp (-2 * π * (z.im - 1)))
          UpperHalfPlane.atImInfty (nhds 0) := by
        have him : Filter.Tendsto (fun z : ℍ ↦ z.im) UpperHalfPlane.atImInfty Filter.atTop :=
          Filter.tendsto_comap
        have harg : Filter.Tendsto (fun z : ℍ ↦ -2 * π * (z.im - 1))
            UpperHalfPlane.atImInfty Filter.atBot :=
          (him.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).const_mul_atTop_of_neg
            (by linarith [Real.pi_pos])
        simpa using (Real.tendsto_exp_atBot.comp harg).const_mul C
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdecay
      have hev : ∀ᶠ z : ℍ in UpperHalfPlane.atImInfty, 1 ≤ z.im :=
        (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun _ hz ↦ hz⟩
      filter_upwards [hev] with z hz1
      have hsum := (summable_jacobiTheta₂'_term_iff ((1 + (z : ℂ)) / 2) (z : ℂ)).mpr z.im_pos
      have hsplit : jacobiTheta₂' ((1 + (z : ℂ)) / 2) (z : ℂ) - 2 * π * I =
          ∑' n : ℤ,
            if (n = 0 ∨ n = -1) then 0 else jacobiTheta₂'_term n ((1 + (z : ℂ)) / 2) (z : ℂ) := by
        have h1 := hsum.tsum_eq_add_tsum_ite (0 : ℤ)
        have h0val : jacobiTheta₂'_term 0 ((1 + (z : ℂ)) / 2) (z : ℂ) = 0 := by
          simp [jacobiTheta₂'_term]
        have hsum1 : Summable fun n : ℤ ↦
            if n = 0 then (0 : ℂ) else jacobiTheta₂'_term n ((1 + (z : ℂ)) / 2) (z : ℂ) :=
          (hasSum_ite_sub_hasSum hsum.hasSum 0).summable
        have h2 := hsum1.tsum_eq_add_tsum_ite (-1 : ℤ)
        have hm1val : jacobiTheta₂'_term (-1) ((1 + (z : ℂ)) / 2) (z : ℂ) = 2 * π * I := by
          rw [jacobiTheta₂'_term, jacobiTheta₂_term]
          have harg : 2 * π * I * ((-1 : ℤ) : ℂ) * ((1 + (z : ℂ)) / 2) +
              π * I * ((-1 : ℤ) : ℂ) ^ 2 * (z : ℂ) = -(π * I) := by push_cast; ring
          rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
          push_cast
          ring
        have hcomb : (fun n : ℤ ↦ if n = (-1 : ℤ) then (0 : ℂ)
            else if n = 0 then 0 else jacobiTheta₂'_term n ((1 + (z : ℂ)) / 2) (z : ℂ)) =
            fun n : ℤ ↦ if (n = 0 ∨ n = -1) then 0
              else jacobiTheta₂'_term n ((1 + (z : ℂ)) / 2) (z : ℂ) := by
          ext n; by_cases h0 : n = 0 <;> by_cases h1' : n = -1 <;> simp [h0, h1']
        rw [jacobiTheta₂', h1, h0val, zero_add, h2, hcomb]
        simp only [show (-1 : ℤ) ≠ 0 by norm_num, ite_false, hm1val]
        ring
      rw [hsplit]
      have hterm_norm : ∀ n : ℤ,
          ‖if (n = 0 ∨ n = -1) then 0
            else jacobiTheta₂'_term n ((1 + (z : ℂ)) / 2) (z : ℂ)‖ ≤
            Real.exp (-2 * π * (z.im - 1)) *
              (2 * π * (|(n : ℝ)| * Real.exp (-(π / 2) * (n : ℝ) ^ 2))) := by
        intro n
        by_cases h01 : n = 0 ∨ n = -1
        · simp only [h01, ite_true, norm_zero]; positivity
        · simp only [h01, ite_false, norm_jacobiTheta₂'_term_half_add]
          have hne0 : n ≠ 0 := fun h ↦ h01 (Or.inl h)
          have hne1 : n ≠ -1 := fun h ↦ h01 (Or.inr h)
          have hge2 : (2 : ℤ) ≤ n ^ 2 + n := by
            rcases le_or_gt 1 n with hn | hn
            · nlinarith
            · have : n ≤ -2 := by omega
              nlinarith
          have hge2R : (2 : ℝ) ≤ (n : ℝ) ^ 2 + (n : ℝ) := by exact_mod_cast hge2
          have hhalf : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) ^ 2 + (n : ℝ) := by
            have hZ : n ^ 2 ≤ 2 * (n ^ 2 + n) := by
              rcases le_or_gt 1 n with hn | hn
              · nlinarith
              · have : n ≤ -2 := by omega
                nlinarith
            have hR : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) ^ 2 + (n : ℝ)) := by exact_mod_cast hZ
            linarith
          have him1 : 0 ≤ z.im - 1 := sub_nonneg.mpr hz1
          have hexp_le : -π * ((n : ℝ) ^ 2 + (n : ℝ)) * z.im ≤
              -2 * π * (z.im - 1) - (π / 2) * (n : ℝ) ^ 2 := by
            have h1 : 2 * (z.im - 1) ≤ ((n : ℝ) ^ 2 + (n : ℝ)) * (z.im - 1) :=
              mul_le_mul_of_nonneg_right hge2R him1
            nlinarith [Real.pi_pos]
          calc
            2 * π * |(n : ℝ)| * Real.exp (-π * ((n : ℝ) ^ 2 + (n : ℝ)) * z.im)
              ≤ 2 * π * |(n : ℝ)| *
                  Real.exp (-2 * π * (z.im - 1) - (π / 2) * (n : ℝ) ^ 2) := by
                  gcongr
            _ = Real.exp (-2 * π * (z.im - 1)) *
                  (2 * π * (|(n : ℝ)| * Real.exp (-(π / 2) * (n : ℝ) ^ 2))) := by
                  rw [show -2 * π * (z.im - 1) - π / 2 * (n : ℝ) ^ 2 =
                      -2 * π * (z.im - 1) + -(π / 2) * (n : ℝ) ^ 2 by ring, Real.exp_add]; ring
      have hsumm_rhs : Summable fun n : ℤ ↦
          Real.exp (-2 * π * (z.im - 1)) *
            (2 * π * (|(n : ℝ)| * Real.exp (-(π / 2) * (n : ℝ) ^ 2))) :=
        ((summable_abs_mul_exp_neg_sq (by positivity)).mul_left (2 * π)).mul_left _
      have hsumm_lhs : Summable fun n : ℤ ↦
          ‖if (n = 0 ∨ n = -1) then 0
            else jacobiTheta₂'_term n ((1 + (z : ℂ)) / 2) (z : ℂ)‖ :=
        hsumm_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm
      calc
        ‖∑' n : ℤ, if (n = 0 ∨ n = -1) then 0
            else jacobiTheta₂'_term n ((1 + (z : ℂ)) / 2) (z : ℂ)‖
          ≤ ∑' n : ℤ, ‖if (n = 0 ∨ n = -1) then 0
              else jacobiTheta₂'_term n ((1 + (z : ℂ)) / 2) (z : ℂ)‖ :=
            norm_tsum_le_tsum_norm hsumm_lhs
        _ ≤ ∑' n : ℤ, Real.exp (-2 * π * (z.im - 1)) *
              (2 * π * (|(n : ℝ)| * Real.exp (-(π / 2) * (n : ℝ) ^ 2))) :=
            Summable.tsum_le_tsum hterm_norm hsumm_lhs hsumm_rhs
        _ = C * Real.exp (-2 * π * (z.im - 1)) := by
            rw [tsum_mul_left, tsum_mul_left]; dsimp only [C]; ring
    have hdiv : Filter.Tendsto (fun z : ℍ ↦
        (I * jacobiTheta₂' ((1 + (z : ℂ)) / 2) (z : ℂ)) /
          (-2 * π * (∏' n : ℕ, (1 - cexp (2 * π * I * (z : ℂ)) ^ (n + 1))) ^ 3) - 1)
        UpperHalfPlane.atImInfty (nhds ((I * (2 * π * I)) / (-2 * π * 1) - 1)) :=
      ((hj'_lim.const_mul I).div (htprod.const_mul (-2 * π : ℂ))
        (by simp [Real.pi_ne_zero])).sub_const 1
    have htarget : (I * (2 * π * I)) / (-2 * π * (1 : ℂ)) - 1 = 0 := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
      ring_nf
      rw [I_sq]
      ring
    rw [htarget] at hdiv
    exact hdiv.congr (fun z ↦ (hquot z).symm)
  have hd_zero := eq_zero_of_sl2z_weighted_norm_invariant_tendsto_zero (n := 1) (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) d hd_mdiff
    (fun z ↦ by simp only [d, Fin.sum_univ_one, hg_T])
    (fun z ↦ by simp only [d, Fin.sum_univ_one, hg_S])
    (fun _ ↦ hg_cusp) 0 ⟨τ, hτ⟩
  have hden : (-2 * π * ModularForm.eta τ ^ 3 : ℂ) ≠ 0 :=
    mul_ne_zero (by simp [Real.pi_ne_zero]) (pow_ne_zero 3 (ModularForm.eta_ne_zero hτ))
  have h1 : deriv (vartheta11 τ) 0 / (-2 * π * ModularForm.eta τ ^ 3) = 1 :=
    sub_eq_zero.mp hd_zero
  exact (div_eq_one_iff_eq hden).mp h1

/-- Nonvanishing of $\partial_z \vartheta_{11}(\tau, 0)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem deriv_vartheta11_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : deriv (vartheta11 τ) 0 ≠ 0 := by
  rw [deriv_vartheta11_zero hτ]
  exact mul_ne_zero (by simp [Real.pi_ne_zero]) (pow_ne_zero 3 (ModularForm.eta_ne_zero hτ))

/-! ### Shifted-theta identities (Notes 2.1, 2.2, and 2.3) -/

/-- **Note 2.1, part 1**: for $m \in \mathbb{N}$ and
$p \in \mathbb{Z}$,
$$\theta_{\frac12, m + \frac12}^{(-)}\Big(\tau, \frac{m(2p+1)\tau - m}{m + \frac12}\Big)
= e^{-\frac{\pi i m}{2m+1}} q^{-\frac{m^2}{2(2m+1)}(2p+1)^2}
\theta_{2mp + (m+\frac12), m+\frac12}^{(-)}(\tau, 0).$$ -/
theorem thetaMinus_shift_half_nat_sub_one (m : ℕ) (p : ℤ) (τ : ℂ) :
    thetaMinus (1 / 2) ((m : ℝ) + 1 / 2) τ
        ((((m : ℝ) * (2 * p + 1) : ℝ) * τ - m) / ((m : ℝ) + 1 / 2)) =
      cexp (-(π * I * m / (2 * m + 1))) *
        cexp (2 * π * I * τ * (-((m : ℂ) ^ 2 / (2 * (2 * m + 1))) * (2 * p + 1) ^ 2)) *
        thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 := by
  have hmC : ((m : ℂ) + 1 / 2) ≠ 0 := by
    have : ((m : ℂ) + 1 / 2) = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have h2m1 : (2 * (m : ℂ) + 1) ≠ 0 := by
    have : 2 * (m : ℂ) + 1 = ((2 * (m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [thetaMinus_def, thetaMinus_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [thetaMinusTerm_def, thetaMinusTerm_def, thetaPlusTerm_def, thetaPlusTerm_def,
    mul_left_comm, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  refine cexp_eq_cexp_of_add_int (-(m * n)) ?_
  push_cast
  field_simp [hmC, h2m1]
  ring

/-- **Note 2.1, part 2**: for $m \in \mathbb{N}$ and
$p \in \mathbb{Z}$,
$$\theta_{\frac12, m + \frac12}^{(-)}\Big(\tau, \frac{m(2p+1)\tau}{m + \frac12}\Big)
= q^{-\frac{m^2}{2(2m+1)}(2p+1)^2} \theta_{2mp + (m+\frac12), m+\frac12}^{(-)}(\tau, 0).$$ -/
theorem thetaMinus_shift_half_nat (m : ℕ) (p : ℤ) (τ : ℂ) :
    thetaMinus (1 / 2) ((m : ℝ) + 1 / 2) τ
        ((((m : ℝ) * (2 * p + 1) : ℝ) * τ) / ((m : ℝ) + 1 / 2)) =
      cexp (2 * π * I * τ * (-((m : ℂ) ^ 2 / (2 * (2 * m + 1))) * (2 * p + 1) ^ 2)) *
        thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 := by
  have hm0 : ((m : ℝ) + 1 / 2) ≠ 0 := by positivity
  have hmC : ((m : ℂ) + 1 / 2) ≠ 0 := by
    have : ((m : ℂ) + 1 / 2) = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact Complex.ofReal_ne_zero.mpr hm0
  have h2m1 : (2 * (m : ℂ) + 1) ≠ 0 := by
    have : 2 * (m : ℂ) + 1 = ((2 * (m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have h1 := thetaMinus_add_real_mul_tau (1 / 2) hm0 (((m : ℝ) * (2 * p + 1)) / ((m : ℝ) + 1 / 2))
    τ 0
  rw [zero_add] at h1
  rw [show ((((m : ℝ) * (2 * p + 1) : ℝ) * τ) / ((m : ℝ) + 1 / 2)) =
      ((((m : ℝ) * (2 * p + 1)) / ((m : ℝ) + 1 / 2) : ℝ) : ℂ) * τ by push_cast; ring, h1]
  congr 1
  · congr 1
    push_cast
    field_simp [hmC, h2m1]
    ring
  · congr 1
    field_simp [hm0]
    ring

/-- **Note 2.2, 1(i)**: for $m \in \mathbb{R}$ with
$0 < m + \frac12$ and $p \in \mathbb{Z}$,
$$\theta_{-\frac12, m+\frac12}^{(-)}\Big(\tau, z + \frac{(2p+1)\tau - 1}{2m+1}\Big)
= e^{\frac{\pi i}{2(2m+1)}} q^{-\frac{(2p+1)^2}{16(m + \frac12)}}
e^{-\frac{\pi i}{2}(2p+1)z} \theta_{p, m+\frac12}(\tau, z).$$ -/
theorem thetaMinus_neg_half_shift_add_sub_one {m : ℝ} (hm : 0 < m + 1 / 2) (p : ℤ) (τ z : ℂ) :
    thetaMinus (-(1 / 2)) (m + 1 / 2) τ (z + ((2 * p + 1) * τ - 1) / (2 * m + 1)) =
      cexp (π * I / (2 * (2 * m + 1))) *
        cexp (2 * π * I * τ * (-((2 * p + 1 : ℂ) ^ 2 / (16 * (m + 1 / 2))))) *
        cexp (-(π * I / 2 * (2 * p + 1) * z)) * thetaPlus p (m + 1 / 2) τ z := by
  have hmC : ((m : ℂ) + 1 / 2) ≠ 0 := by
    have h : (((m + 1 / 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    push_cast at h
    exact h
  have h2m1C : (2 * (m : ℂ) + 1) ≠ 0 := by
    have h : (((2 * m + 1 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    push_cast at h
    exact h
  rw [thetaMinus_def, thetaPlus_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [thetaMinusTerm_def, thetaPlusTerm_def, thetaPlusTerm_def, ← exp_pi_I_mul_int n,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hmC, h2m1C]
  ring

/-- **Note 2.2, 1(ii)**: for $m \in \mathbb{R}$ with
$0 < m + \frac12$ and $p \in \mathbb{Z}$,
$$\theta_{\frac12, m+\frac12}^{(-)}\Big(\tau, z - \frac{(2p+1)\tau - 1}{2m+1}\Big)
= e^{\frac{\pi i}{2(2m+1)}} q^{-\frac{(2p+1)^2}{16(m + \frac12)}}
e^{\frac{\pi i}{2}(2p+1)z} \theta_{-p, m+\frac12}(\tau, z).$$ -/
theorem thetaMinus_half_shift_sub_sub_one {m : ℝ} (hm : 0 < m + 1 / 2) (p : ℤ) (τ z : ℂ) :
    thetaMinus (1 / 2) (m + 1 / 2) τ (z - ((2 * p + 1) * τ - 1) / (2 * m + 1)) =
      cexp (π * I / (2 * (2 * m + 1))) *
        cexp (2 * π * I * τ * (-((2 * p + 1 : ℂ) ^ 2 / (16 * (m + 1 / 2))))) *
        cexp (π * I / 2 * (2 * p + 1) * z) * thetaPlus (-p) (m + 1 / 2) τ z := by
  have h1 : thetaMinus (1 / 2) (m + 1 / 2) τ (z - ((2 * p + 1) * τ - 1) / (2 * m + 1)) =
      thetaMinus (-(1 / 2)) (m + 1 / 2) τ (-z + ((2 * p + 1) * τ - 1) / (2 * m + 1)) := by
    conv_rhs => rw [thetaMinus_neg_index]
    congr 1
    ring
  rw [h1, thetaMinus_neg_half_shift_add_sub_one hm p τ (-z), ← thetaPlus_neg_index]
  congr 2
  congr 1
  ring

/-- **Note 2.2, 2(i)**: for $m \in \mathbb{R}$ with
$0 < m + \frac12$ and $p \in \mathbb{Z}$,
$$\theta_{-\frac12, m+\frac12}^{(-)}\Big(\tau, z + \frac{(2p+1)\tau}{2m+1}\Big)
= q^{-\frac{(2p+1)^2}{16(m + \frac12)}} e^{-\frac{\pi i}{2}(2p+1)z}
\theta_{p, m+\frac12}^{(-)}(\tau, z).$$ -/
theorem thetaMinus_neg_half_shift_add {m : ℝ} (hm : 0 < m + 1 / 2) (p : ℤ) (τ z : ℂ) :
    thetaMinus (-(1 / 2)) (m + 1 / 2) τ (z + (2 * p + 1) * τ / (2 * m + 1)) =
      cexp (2 * π * I * τ * (-((2 * p + 1 : ℂ) ^ 2 / (16 * (m + 1 / 2))))) *
        cexp (-(π * I / 2 * (2 * p + 1) * z)) * thetaMinus p (m + 1 / 2) τ z := by
  have hmC : ((m : ℂ) + 1 / 2) ≠ 0 := by
    have h : (((m + 1 / 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    push_cast at h
    exact h
  have h2m1C : (2 * (m : ℂ) + 1) ≠ 0 := by
    have h : (((2 * m + 1 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    push_cast at h
    exact h
  rw [thetaMinus_def, thetaMinus_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [thetaMinusTerm_def, thetaMinusTerm_def, mul_left_comm, thetaPlusTerm_def, thetaPlusTerm_def,
    ← Complex.exp_add, ← Complex.exp_add]
  refine congrArg (fun u ↦ (-1 : ℂ) ^ n * cexp u) ?_
  push_cast
  field_simp [hmC, h2m1C]
  ring

/-- **Note 2.2, 2(ii)**: for $m \in \mathbb{R}$ with
$0 < m + \frac12$ and $p \in \mathbb{Z}$,
$$\theta_{\frac12, m+\frac12}^{(-)}\Big(\tau, z - \frac{(2p+1)\tau}{2m+1}\Big)
= q^{-\frac{(2p+1)^2}{16(m + \frac12)}} e^{\frac{\pi i}{2}(2p+1)z}
\theta_{-p, m+\frac12}^{(-)}(\tau, z).$$ -/
theorem thetaMinus_half_shift_sub {m : ℝ} (hm : 0 < m + 1 / 2) (p : ℤ) (τ z : ℂ) :
    thetaMinus (1 / 2) (m + 1 / 2) τ (z - (2 * p + 1) * τ / (2 * m + 1)) =
      cexp (2 * π * I * τ * (-((2 * p + 1 : ℂ) ^ 2 / (16 * (m + 1 / 2))))) *
        cexp (π * I / 2 * (2 * p + 1) * z) * thetaMinus (-p) (m + 1 / 2) τ z := by
  have h1 : thetaMinus (1 / 2) (m + 1 / 2) τ (z - (2 * p + 1) * τ / (2 * m + 1)) =
      thetaMinus (-(1 / 2)) (m + 1 / 2) τ (-z + (2 * p + 1) * τ / (2 * m + 1)) := by
    conv_rhs => rw [thetaMinus_neg_index]
    congr 1
    ring
  rw [h1, thetaMinus_neg_half_shift_add hm p τ (-z), ← thetaMinus_neg_index]
  congr 2
  congr 1
  ring

/-- **Note 2.3, 1(i)**: for $p \in \mathbb{Z}$,
$$\vartheta_{11}\Big(\tau, \frac{z}{2} + \frac{(2p+1)\tau - 1}{2}\Big)
= q^{-\frac18(2p+1)^2} e^{-\frac{\pi i}{2}(2p+1)z} \theta_{0, \frac12}(\tau, z).$$ -/
theorem vartheta11_half_add_sub_one (p : ℤ) (τ z : ℂ) :
    vartheta11 τ (z / 2 + ((2 * p + 1) * τ - 1) / 2) =
      cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2)) *
        cexp (-(π * I / 2 * (2 * p + 1) * z)) * thetaPlus 0 (1 / 2) τ z := by
  have hneg := thetaMinus_neg_half_shift_add_sub_one (m := (0 : ℝ)) (by norm_num) p τ z
  have hshift := thetaMinus_shift_index (-(1 / 2)) (m := (1 / 2 : ℝ)) (by norm_num) 1 τ
    (2 * (z / 2 + ((2 * (p : ℂ) + 1) * τ - 1) / 2))
  rw [show (-(1 / 2 : ℝ) + 2 * ((1 : ℤ) : ℝ) * (1 / 2 : ℝ)) = 1 / 2 by norm_num, zpow_one] at hshift
  rw [vartheta11_def, hshift]
  have hneg' : thetaMinus (-(1 / 2) : ℝ) (1 / 2 : ℝ) τ
      (2 * (z / 2 + ((2 * (p : ℂ) + 1) * τ - 1) / 2)) =
      cexp (π * I / (2 * (2 * (0 : ℝ) + 1))) *
        cexp (2 * π * I * τ * (-((2 * p + 1 : ℂ) ^ 2 / (16 * ((0 : ℝ) + 1 / 2))))) *
        cexp (-(π * I / 2 * (2 * p + 1) * z)) * thetaPlus p (1 / 2) τ z := by
    rw [show 2 * (z / 2 + ((2 * (p : ℂ) + 1) * τ - 1) / 2) =
        z + ((2 * (p : ℂ) + 1) * τ - 1) / (2 * (0 : ℝ) + 1) by push_cast; ring]
    simpa [zero_add] using hneg
  rw [hneg']
  have hp : thetaPlus (p : ℝ) (1 / 2 : ℝ) τ z = thetaPlus 0 (1 / 2) τ z := by
    rw [show (p : ℝ) = 0 + 2 * p * (1 / 2 : ℝ) by ring]
    exact thetaPlus_shift_index 0 (by norm_num) p τ z
  rw [hp]
  have hi : I * -cexp (π * I / 2) = 1 := by
    rw [show π * I / 2 = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I,
      show I * -(I) = -(I * I) by ring, I_mul_I, neg_neg]
  calc
    I * (-1 * (cexp (π * I / (2 * (2 * (0 : ℝ) + 1))) *
        cexp (2 * π * I * τ * (-((2 * (p : ℂ) + 1) ^ 2 / (16 * ((0 : ℝ) + 1 / 2))))) *
        cexp (-(π * I / 2 * (2 * p + 1) * z)) * thetaPlus 0 (1 / 2) τ z))
      = (I * -cexp (π * I / 2)) *
          cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2)) *
          cexp (-(π * I / 2 * (2 * p + 1) * z)) * thetaPlus 0 (1 / 2) τ z := by
        push_cast
        rw [show (2 : ℂ) * (2 * 0 + 1) = 2 by ring,
          show -((2 * (p : ℂ) + 1) ^ 2 / (16 * (0 + 1 / 2))) = -(1 / 8 : ℂ) * (2 * p + 1) ^ 2 by
            ring]
        ring
    _ = _ := by rw [hi, one_mul]

/-- **Note 2.3, 1(ii)**: for $p \in \mathbb{Z}$,
$$\vartheta_{11}\Big(\tau, \frac{z}{2} - \frac{(2p+1)\tau - 1}{2}\Big)
= - q^{-\frac18(2p+1)^2} e^{\frac{\pi i}{2}(2p+1)z} \theta_{0, \frac12}(\tau, z).$$ -/
theorem vartheta11_half_sub_sub_one (p : ℤ) (τ z : ℂ) :
    vartheta11 τ (z / 2 - ((2 * p + 1) * τ - 1) / 2) =
      -cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2)) *
        cexp (π * I / 2 * (2 * p + 1) * z) * thetaPlus 0 (1 / 2) τ z := by
  have h := vartheta11_half_add_sub_one p τ (-z)
  rw [show (-z) / 2 + ((2 * (p : ℂ) + 1) * τ - 1) / 2 =
      -(z / 2 - ((2 * p + 1) * τ - 1) / 2) by ring, vartheta11_neg, neg_eq_iff_eq_neg,
    ← thetaPlus_neg_index, neg_zero] at h
  rw [h, show -(π * I / 2 * (2 * (p : ℂ) + 1) * -z) = π * I / 2 * (2 * p + 1) * z by ring]
  ring

/-- **Note 2.3, 2(i)**: for $p \in \mathbb{Z}$,
$$\vartheta_{11}\Big(\tau, \frac{z}{2} + \Big(p + \frac12\Big)\tau\Big)
= -i (-1)^p q^{-\frac18(2p+1)^2} e^{-\frac{\pi i}{2}(2p+1)z}
\theta_{0, \frac12}^{(-)}(\tau, z).$$ -/
theorem vartheta11_half_add_shift (p : ℤ) (τ z : ℂ) :
    vartheta11 τ (z / 2 + ((p : ℂ) + 1 / 2) * τ) =
      -I * (-1 : ℂ) ^ p * cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2)) *
        cexp (-(π * I / 2 * (2 * p + 1) * z)) * thetaMinus 0 (1 / 2) τ z := by
  have hneg := thetaMinus_neg_half_shift_add (m := (0 : ℝ)) (by norm_num) p τ z
  have hshift := thetaMinus_shift_index (-(1 / 2)) (m := (1 / 2 : ℝ)) (by norm_num) 1 τ
    (2 * (z / 2 + ((p : ℂ) + 1 / 2) * τ))
  rw [show (-(1 / 2 : ℝ) + 2 * ((1 : ℤ) : ℝ) * (1 / 2 : ℝ)) = 1 / 2 by norm_num, zpow_one] at hshift
  rw [vartheta11_def, hshift,
    show 2 * (z / 2 + ((p : ℂ) + 1 / 2) * τ) =
      z + (2 * (p : ℂ) + 1) * τ / (2 * (0 : ℝ) + 1) by push_cast; ring]
  have hneg' : thetaMinus (-(1 / 2) : ℝ) (1 / 2 : ℝ) τ
      (z + (2 * (p : ℂ) + 1) * τ / (2 * (0 : ℝ) + 1)) =
      cexp (2 * π * I * τ * (-((2 * p + 1 : ℂ) ^ 2 / (16 * ((0 : ℝ) + 1 / 2))))) *
        cexp (-(π * I / 2 * (2 * p + 1) * z)) * thetaMinus p (1 / 2) τ z := by
    simpa [zero_add] using hneg
  rw [hneg']
  have hp : thetaMinus (p : ℝ) (1 / 2 : ℝ) τ z = (-1 : ℂ) ^ p * thetaMinus 0 (1 / 2) τ z := by
    rw [show (p : ℝ) = 0 + 2 * p * (1 / 2 : ℝ) by ring]
    exact thetaMinus_shift_index 0 (by norm_num) p τ z
  rw [hp]
  push_cast
  rw [show -((2 * (p : ℂ) + 1) ^ 2 / (16 * (0 + 1 / 2))) = -(1 / 8 : ℂ) * (2 * p + 1) ^ 2 by ring]
  ring

/-- **Note 2.3, 2(ii)**: for $p \in \mathbb{Z}$,
$$\vartheta_{11}\Big(\tau, \frac{z}{2} - \Big(p + \frac12\Big)\tau\Big)
= i (-1)^p q^{-\frac18(2p+1)^2} e^{\frac{\pi i}{2}(2p+1)z}
\theta_{0, \frac12}^{(-)}(\tau, z).$$ -/
theorem vartheta11_half_sub_shift (p : ℤ) (τ z : ℂ) :
    vartheta11 τ (z / 2 - ((p : ℂ) + 1 / 2) * τ) =
      I * (-1 : ℂ) ^ p * cexp (2 * π * I * τ * (-(1 / 8 : ℂ) * (2 * p + 1) ^ 2)) *
        cexp (π * I / 2 * (2 * p + 1) * z) * thetaMinus 0 (1 / 2) τ z := by
  have h := vartheta11_half_add_shift p τ (-z)
  rw [show (-z) / 2 + ((p : ℂ) + 1 / 2) * τ = -(z / 2 - ((p : ℂ) + 1 / 2) * τ) by ring,
    vartheta11_neg, neg_eq_iff_eq_neg, ← thetaMinus_neg_index, neg_zero] at h
  rw [h, show -(π * I / 2 * (2 * (p : ℂ) + 1) * -z) = π * I / 2 * (2 * p + 1) * z by ring]
  ring

end Papers.arxiv_2210_02280
