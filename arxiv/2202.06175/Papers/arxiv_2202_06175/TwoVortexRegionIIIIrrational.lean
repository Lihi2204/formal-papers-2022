module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2202_06175.TwoVortexRegionIIIGlobal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Irrational-Ratio Region III Non-Closed Klein Bottle Witness (Section 5)

Formalization of the unconditional irrational-strength non-closed Region III family and witness
with nonzero horizontal translational drift in Section 5 of
`main.tex` (`arXiv:2202.06175v1`, Theorem 5.3, lines 1028,
1038–1044):

- `twoVortexVelX₁_half_pi_imag`, `twoVortexVelX₁_half_pi_quarter_pi_pos`, and
  `twoVortexVelX₁_half_pi_quarter_pi_ne_zero`: exact formula and strict sign of the initial
  horizontal velocity $\dot{x}_1(\pi/2, i y_2)$ via the Jacobi cotangent series.
- `twoVortex_regionIII_global_irrational_family`: for $\Gamma_1 = 1$, $\Gamma_2 = \sqrt{2}$, and
  any momentum $C \in \mathbb{R}$, quantitative bounds on $\theta_1(2v, 2i)$ and $\theta_4(2v, 2i)$
  combine with the Jacobi imaginary transformation to give barriers at $\xi = \delta_L$ and
  $\xi = \pi - \delta_R$, producing a global forward Region III `TwoVortexODESolution`
  starting at $(\pi/2, 0, C/\sqrt{2})$ that is unbounded in $y_1, y_2$, alternates sign infinitely
  often in `kleinFundamentalY`, and is never periodic on
  `TauCeti.KleinBottle × TauCeti.KleinBottle`.
- `twoVortex_regionIII_global_irrational_witness`: instantiating $C = \sqrt{2}\,\pi/4$ exhibits a
  non-closed global Region III trajectory carrying both vertical divergence/sign-alternation and
  nonzero horizontal translational drift $x_1(t) \neq x_1(0)$ and
  $\int_0^t \dot{x}_1\,\mathrm{d}s \neq 0$.

## Main declarations

- `twoVortexVelX₁_half_pi_imag`, `twoVortexVelX₁_half_pi_quarter_pi_pos`,
  `twoVortexVelX₁_half_pi_quarter_pi_ne_zero`
- `twoVortex_regionIII_global_irrational_family`
- `twoVortex_regionIII_global_irrational_witness`

## Source correspondence

- `main.tex` (`arXiv:2202.06175v1`), Section 5, Theorem 5.3
  (lines 1028, 1038–1044).

## Source discrepancies

None beyond those documented in `TwoVortexClassification.lean` and `README.md`.
-/

public section

noncomputable section

open Complex Filter Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

private lemma int_shift_add_const'' (f : ℝ → ℝ) (c : ℝ) (hstep : ∀ u : ℝ, f (u + c) = f u)
    (v : ℝ) (m : ℤ) : f (v + (m : ℝ) * c) = f v := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show v + ((k + 1 : ℤ) : ℝ) * c = (v + (k : ℕ) * c) + c by push_cast; ring, hstep]
    simpa using ih
  | pred k ih =>
    have hs := hstep (v + ((-(k : ℤ) - 1 : ℤ) : ℝ) * c)
    rw [show v + ((-(k : ℤ) - 1 : ℤ) : ℝ) * c + c = v + ((-(k : ℤ) : ℤ) : ℝ) * c by
      push_cast; ring] at hs
    rw [← hs, ih]

private lemma mod_period_mem_Icc'' (v c : ℝ) (hc : 0 < c) :
    v - (⌊v / c⌋ : ℝ) * c ∈ Set.Icc 0 c := by
  have hle : (⌊v / c⌋ : ℝ) * c ≤ v := (le_div_iff₀ hc).mp (Int.floor_le (v / c))
  have hlt : v < ((⌊v / c⌋ : ℝ) + 1) * c := (div_lt_iff₀ hc).mp (Int.lt_floor_add_one (v / c))
  exact ⟨by linarith, by linarith⟩

private lemma exp_neg_half_pi_lt_quarter : Real.exp (-π / 2) < 1 / 4 := by
  have hpi : 3 < π := Real.pi_gt_three
  have he : 2.71 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he3 : (16 : ℝ) < Real.exp 3 := by
    have hpow : (2.71 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have heq : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [show (16 : ℝ) < 2.71 ^ 3 by norm_num]
  have he32 : (4 : ℝ) < Real.exp (3 / 2) := by
    have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (3 / 2)]
  have hle : Real.exp (3 / 2) < Real.exp (π / 2) := Real.exp_lt_exp.mpr (by linarith)
  have hgt : 4 < Real.exp (π / 2) := lt_trans he32 hle
  rw [show (-π / 2 : ℝ) = -(π / 2) by ring, Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; exact hgt)

private lemma norm_tauTwo_thetaOne_le (v : ℝ) : ‖tauTwo.thetaOne (2 * (v : ℂ))‖ ≤ 13 / 25 := by
  have hq : Real.exp (-π / 2) < 1 / 4 := exp_neg_half_pi_lt_quarter
  have hq2 : Real.exp (-2 * π) < 1 / 256 := by
    have heq : Real.exp (-2 * π) = (Real.exp (-π / 2)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq]
    calc (Real.exp (-π / 2)) ^ 4 < (1 / 4 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ hq (Real.exp_pos _).le (by norm_num)
      _ = 1 / 256 := by norm_num
  have hhas := UpperHalfPlane.hasSum_thetaOne_nat_sin tauTwo (2 * (v : ℂ))
  have hterm : ∀ n : ℕ,
      ‖2 * ((-1 : ℂ) ^ n *
          cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (tauTwo : ℂ)) *
          Complex.sin ((2 * (n : ℂ) + 1) * (2 * (v : ℂ))))‖ ≤
        (1 / 2 : ℝ) * (1 / 256 : ℝ) ^ n := fun n ↦ by
    have hsin : ‖Complex.sin ((2 * (n : ℂ) + 1) * (2 * (v : ℂ)))‖ ≤ 1 := by
      rw [show (2 * (n : ℂ) + 1) * (2 * (v : ℂ)) = (((2 * (n : ℝ) + 1) * (2 * v) : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    have hexp_re : ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (tauTwo : ℂ)).re =
        -2 * π * ((n : ℝ) + 1 / 2) ^ 2 := by
      rw [coe_tauTwo]
      have h1 : (π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (Complex.I * (2 : ℝ)) =
          ((-2 * π * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [h1, Complex.ofReal_re]
    have hbd_n : -2 * π * ((n : ℝ) + 1 / 2) ^ 2 ≤ -π / 2 + (n : ℝ) * (-2 * π) := by
      have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith [Real.pi_pos]
    have hexp_norm : ‖cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (tauTwo : ℂ))‖ ≤
        (1 / 4 : ℝ) * (1 / 256 : ℝ) ^ n := by
      rw [Complex.norm_exp, hexp_re]
      calc Real.exp (-2 * π * ((n : ℝ) + 1 / 2) ^ 2)
          ≤ Real.exp (-π / 2 + (n : ℝ) * (-2 * π)) := Real.exp_le_exp.mpr hbd_n
        _ = Real.exp (-π / 2) * (Real.exp (-2 * π)) ^ n := by
            rw [Real.exp_add, Real.exp_nat_mul]
        _ ≤ (1 / 4 : ℝ) * (1 / 256 : ℝ) ^ n := by gcongr
    calc ‖2 * ((-1 : ℂ) ^ n *
          cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (tauTwo : ℂ)) *
          Complex.sin ((2 * (n : ℂ) + 1) * (2 * (v : ℂ))))‖
        = 2 * (1 * ‖cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (tauTwo : ℂ))‖ *
            ‖Complex.sin ((2 * (n : ℂ) + 1) * (2 * (v : ℂ)))‖) := by
          simp
      _ ≤ 2 * (1 * ((1 / 4 : ℝ) * (1 / 256 : ℝ) ^ n) * 1) := by gcongr
      _ = (1 / 2 : ℝ) * (1 / 256 : ℝ) ^ n := by ring
  have hsum_geom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 256 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_norm : Summable fun n : ℕ ↦
      ‖2 * ((-1 : ℂ) ^ n *
        cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (tauTwo : ℂ)) *
        Complex.sin ((2 * (n : ℂ) + 1) * (2 * (v : ℂ))))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_geom
  calc ‖tauTwo.thetaOne (2 * (v : ℂ))‖
      ≤ ∑' n : ℕ, ‖2 * ((-1 : ℂ) ^ n *
          cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (tauTwo : ℂ)) *
          Complex.sin ((2 * (n : ℂ) + 1) * (2 * (v : ℂ))))‖ := by
        rw [← hhas.tsum_eq]; exact norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 256 : ℝ) ^ n := hsum_norm.tsum_le_tsum hterm hsum_geom
    _ = (1 / 2 : ℝ) * (1 - (1 / 256 : ℝ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ ≤ 13 / 25 := by norm_num

private lemma norm_tauTwo_thetaFour_bounds (v : ℝ) :
    99 / 100 ≤ ‖tauTwo.thetaFour (2 * (v : ℂ))‖ ∧
      ‖tauTwo.thetaFour (2 * (v : ℂ))‖ ≤ 101 / 100 := by
  have hq : Real.exp (-π / 2) < 1 / 4 := exp_neg_half_pi_lt_quarter
  have hq2 : Real.exp (-2 * π) < 1 / 256 := by
    have heq : Real.exp (-2 * π) = (Real.exp (-π / 2)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq]
    calc (Real.exp (-π / 2)) ^ 4 < (1 / 4 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ hq (Real.exp_pos _).le (by norm_num)
      _ = 1 / 256 := by norm_num
  let f : ℕ → ℂ := fun n ↦
    (-1 : ℂ) ^ (n + 1) * cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * (tauTwo : ℂ)) *
      Complex.cos (2 * ((n : ℂ) + 1) * (2 * (v : ℂ)))
  have hterm : ∀ n : ℕ, ‖f n‖ ≤ (1 / 256 : ℝ) * (1 / 256 : ℝ) ^ n := fun n ↦ by
    have hcos : ‖Complex.cos (2 * ((n : ℂ) + 1) * (2 * (v : ℂ)))‖ ≤ 1 := by
      rw [show 2 * ((n : ℂ) + 1) * (2 * (v : ℂ)) = (((4 * ((n : ℝ) + 1) * v : ℝ)) : ℂ) by
        push_cast; ring, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    have hexp_re : ((π : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * (tauTwo : ℂ)).re =
        -2 * π * ((n : ℝ) + 1) ^ 2 := by
      rw [coe_tauTwo]
      have h1 : (π : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * (Complex.I * (2 : ℝ)) =
          ((-2 * π * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [h1, Complex.ofReal_re]
    have hbd_n : -2 * π * ((n : ℝ) + 1) ^ 2 ≤ (-2 * π) + (n : ℝ) * (-2 * π) := by
      have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 + (n : ℝ) := by positivity
      nlinarith [Real.pi_pos]
    calc ‖f n‖ = 1 * ‖cexp ((π : ℂ) * Complex.I * ((n : ℂ) + 1) ^ 2 * (tauTwo : ℂ))‖ *
          ‖Complex.cos (2 * ((n : ℂ) + 1) * (2 * (v : ℂ)))‖ := by
          dsimp only [f]; simp
      _ ≤ 1 * (Real.exp (-2 * π) * (Real.exp (-2 * π)) ^ n) * 1 := by
          gcongr
          rw [Complex.norm_exp, hexp_re]
          calc Real.exp (-2 * π * ((n : ℝ) + 1) ^ 2)
              ≤ Real.exp ((-2 * π) + (n : ℝ) * (-2 * π)) := Real.exp_le_exp.mpr hbd_n
            _ = Real.exp (-2 * π) * (Real.exp (-2 * π)) ^ n := by
                rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ (1 / 256 : ℝ) * (1 / 256 : ℝ) ^ n := by
          rw [one_mul, mul_one]; gcongr
  have hsum_geom : Summable (fun n : ℕ ↦ (1 / 256 : ℝ) * (1 / 256 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_norm : Summable (fun n : ℕ ↦ ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_geom
  have htail : ‖2 * ∑' n : ℕ, f n‖ ≤ 1 / 100 := by
    calc ‖(2 : ℂ) * ∑' n : ℕ, f n‖ = 2 * ‖∑' n : ℕ, f n‖ := by simp
      _ ≤ 2 * ∑' n : ℕ, ‖f n‖ := by gcongr; exact norm_tsum_le_tsum_norm hsum_norm
      _ ≤ 2 * ∑' n : ℕ, (1 / 256 : ℝ) * (1 / 256 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (hsum_norm.tsum_le_tsum hterm hsum_geom) (by norm_num)
      _ = 2 * ((1 / 256 : ℝ) * (1 - (1 / 256 : ℝ))⁻¹) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ ≤ 1 / 100 := by norm_num
  have hth := UpperHalfPlane.thetaFour_eq_one_add_two_mul_tsum_cos tauTwo (2 * (v : ℂ))
  have hth' : tauTwo.thetaFour (2 * (v : ℂ)) = 1 + 2 * ∑' n : ℕ, f n := hth
  rw [hth']
  constructor
  · have h1 := norm_sub_norm_le (1 : ℂ) (-(2 * ∑' n : ℕ, f n))
    simp only [norm_one, norm_neg, sub_neg_eq_add] at h1
    linarith
  · calc ‖(1 : ℂ) + 2 * ∑' n : ℕ, f n‖
        ≤ ‖(1 : ℂ)‖ + ‖2 * ∑' n : ℕ, f n‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 100 := by rw [norm_one]; linarith
      _ = 101 / 100 := by norm_num

/-- Exact horizontal velocity $\dot{x}_1$ at $(\pi/2, i y_2)$ for any circulations
$\Gamma_1, \Gamma_2 \in \mathbb{R}$ and height $y_2 \in \mathbb{R}$:
$$\dot{x}_1(\pi/2, i y_2) = \frac{\Gamma_2}{2\pi}\left(\mathrm{Im}\,
\frac{\theta_1'(\pi/4 - i y_2 / 2, e^{-\pi/2})}{\theta_1(\pi/4 - i y_2 / 2, e^{-\pi/2})} -
\frac{2}{\pi} y_2\right).$$ -/
theorem twoVortexVelX₁_half_pi_imag (Γ₁ Γ₂ y₂ : ℝ) :
    twoVortexVelX₁ Γ₁ Γ₂ (π / 2 : ℂ) (Complex.I * (y₂ : ℂ)) =
      (Γ₂ / (2 * π)) *
        ((logDeriv tauHalf.thetaOne ((π / 4 : ℂ) - Complex.I * ((y₂ / 2 : ℝ) : ℂ))).im -
          (2 / π) * y₂) := by
  have h1v_0 : oneVortexVelX Γ₁ 0 = 0 := by
    have hodd := oneVortexVelX_odd Γ₁ 0
    rw [neg_zero] at hodd
    linarith
  have htheta2_shift : ∀ u : ℂ,
      logDeriv tauHalf.thetaTwo u = -logDeriv tauHalf.thetaOne ((π / 2 : ℂ) - u) := fun u ↦ by
    have hfun : tauHalf.thetaTwo = fun w : ℂ ↦ tauHalf.thetaOne ((π / 2 : ℂ) - w) := by
      ext w
      rw [UpperHalfPlane.thetaTwo_def,
        show w + (π : ℂ) / 2 = (π : ℂ) - ((π / 2 : ℂ) - w) by ring,
        UpperHalfPlane.thetaOne_pi_sub]
    have hd_sub : HasDerivAt (fun w : ℂ ↦ (π / 2 : ℂ) - w) (-1 : ℂ) u :=
      (((hasDerivAt_const u (π / 2 : ℂ)).sub (hasDerivAt_id' u)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hcomp := (UpperHalfPlane.differentiable_thetaOne tauHalf ((π / 2 : ℂ) - u)).hasDerivAt.comp
      u hd_sub
    have hcomp' : HasDerivAt tauHalf.thetaTwo
        (-deriv tauHalf.thetaOne ((π / 2 : ℂ) - u)) u :=
      (hcomp.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ congrFun hfun w)).congr_deriv (by ring)
    have hd_eq : deriv tauHalf.thetaTwo u = -deriv tauHalf.thetaOne ((π / 2 : ℂ) - u) :=
      hcomp'.deriv
    have hval_eq : tauHalf.thetaTwo u = tauHalf.thetaOne ((π / 2 : ℂ) - u) := by
      rw [hfun]
    rw [logDeriv_apply, logDeriv_apply, hd_eq, hval_eq, neg_div]
  rw [twoVortexVelX₁_def]
  have him1 : ((π / 2 : ℂ)).im = 0 := by simp
  have him2 : (Complex.I * (y₂ : ℂ)).im = y₂ := by simp
  have ha1 : ((π / 2 : ℂ) - Complex.I * (y₂ : ℂ)) / 2 =
      (π / 4 : ℂ) - Complex.I * ((y₂ / 2 : ℝ) : ℂ) := by push_cast; ring
  have ha2 : ((π / 2 : ℂ) - star (Complex.I * (y₂ : ℂ))) / 2 =
      (π / 4 : ℂ) + Complex.I * ((y₂ / 2 : ℝ) : ℂ) := by
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  have hpi2 : (π / 2 : ℂ) - ((π / 4 : ℂ) + Complex.I * ((y₂ / 2 : ℝ) : ℂ)) =
      (π / 4 : ℂ) - Complex.I * ((y₂ / 2 : ℝ) : ℂ) := by ring
  rw [him1, him2, h1v_0, add_zero, ha1, ha2, htheta2_shift, hpi2, Complex.neg_im]
  field_simp [Real.pi_ne_zero]
  ring

/-- Strict positivity of $\dot{x}_1(\pi/2, i\pi/4)$ when $\Gamma_2 > 0$. -/
theorem twoVortexVelX₁_half_pi_quarter_pi_pos {Γ₁ Γ₂ : ℝ} (hΓ₂ : 0 < Γ₂) :
    0 < twoVortexVelX₁ Γ₁ Γ₂ (π / 2 : ℂ) (Complex.I * ((π / 4 : ℝ) : ℂ)) := by
  let z : ℂ := (π / 4 : ℂ) - Complex.I * ((π / 8 : ℝ) : ℂ)
  have hhalf : UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf := rfl
  have hz_ne : tauHalf.thetaOne z ≠ 0 := by
    rw [← hhalf, show z = ((π / 4 : ℝ) : ℂ) + Complex.I * ((-(π / 8) : ℝ) : ℂ) by
      dsimp only [z]; push_cast; ring]
    exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num)
      (by positivity) (by linarith [Real.pi_pos])
  have hs := UpperHalfPlane.hasSum_logDeriv_thetaOne_sub_cot tauHalf hz_ne
  have hs_im := (Complex.imCLM.hasSum hs)
  have hz2 : 2 * z = (π / 2 : ℂ) - Complex.I * ((π / 4 : ℝ) : ℂ) := by
    dsimp only [z]; push_cast; ring
  have hsin_val : Complex.sin (2 * z) = ((Real.cosh (π / 4) : ℝ) : ℂ) := by
    rw [hz2, Complex.sin_sub, Complex.sin_pi_div_two, Complex.cos_pi_div_two, one_mul, zero_mul,
      sub_zero, mul_comm Complex.I ((π / 4 : ℝ) : ℂ), Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have hcos_val : Complex.cos (2 * z) = Complex.I * ((Real.sinh (π / 4) : ℝ) : ℂ) := by
    rw [hz2, Complex.cos_sub, Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_mul, one_mul,
      zero_add, mul_comm Complex.I ((π / 4 : ℝ) : ℂ), Complex.sin_mul_I, ← Complex.ofReal_sinh]
    ring
  have hterm_nn : ∀ n : ℕ, 0 ≤ (4 *
      (cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ)) * Complex.sin (2 * z) /
        (cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ)) -
          2 * cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ)) * Complex.cos (2 * z) +
          1))).im := fun n ↦ by
    let r : ℝ := Real.exp (-π * ((n : ℝ) + 1))
    have hr_pos : 0 < r := Real.exp_pos _
    have hq1 : cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ)) = (r : ℂ) := by
      have hexp : 2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ) =
          ((-π * ((n : ℝ) + 1) : ℝ) : ℂ) := by
        rw [coe_tauHalf]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hexp, Complex.ofReal_exp]
    have hq2 : cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ)) = (r ^ 2 : ℝ) := by
      have hexp : 4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ) =
          ((-2 * π * ((n : ℝ) + 1) : ℝ) : ℂ) := by
        rw [coe_tauHalf]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hexp, ← Complex.ofReal_exp]
      have hsq : Real.exp (-2 * π * ((n : ℝ) + 1)) = r ^ 2 := by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hsq]
    let c : ℝ := Real.cosh (π / 4)
    let s : ℝ := Real.sinh (π / 4)
    let A : ℝ := 4 * r * c
    let B : ℝ := r ^ 2 + 1
    let D : ℝ := 2 * r * s
    have hA_nn : 0 ≤ A := by
      have hc_nn : 0 ≤ c := (Real.cosh_pos _).le
      positivity
    have hD_nn : 0 ≤ D := by
      have hs_nn : 0 ≤ s := by
        dsimp only [s]; rw [Real.sinh_eq]
        have h1 : (1 : ℝ) ≤ Real.exp (π / 4) := Real.one_le_exp (by positivity)
        have h2 : Real.exp (-(π / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
        linarith
      positivity
    have hB_pos : 0 < B := by positivity
    have hden_ne : (B : ℂ) - Complex.I * (D : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.zero_re] at hre
      linarith
    have hconj_ne : (B : ℂ) + Complex.I * (D : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.zero_re] at hre
      linarith
    have heq_c :
        4 * (cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ)) * Complex.sin (2 * z) /
          (cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ)) -
            2 * cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ)) *
              Complex.cos (2 * z) + 1)) =
          ((A * B / (B ^ 2 + D ^ 2) : ℝ) : ℂ) +
            Complex.I * ((A * D / (B ^ 2 + D ^ 2) : ℝ) : ℂ) := by
      rw [hq1, hq2, hsin_val, hcos_val]
      have hLHS : 4 * ((r : ℂ) * ((Real.cosh (π / 4) : ℝ) : ℂ) /
          (((r ^ 2 : ℝ) : ℂ) - 2 * (r : ℂ) * (Complex.I * ((Real.sinh (π / 4) : ℝ) : ℂ)) + 1)) =
          (A : ℂ) / ((B : ℂ) - Complex.I * (D : ℂ)) := by
        dsimp only [A, B, D, c, s]; push_cast; ring
      rw [hLHS]
      have hbd2 : (B ^ 2 + D ^ 2 : ℝ) ≠ 0 := by positivity
      have hbd2_c : ((B ^ 2 + D ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbd2
      apply (div_eq_iff hden_ne).mpr
      calc (A : ℂ) = (A : ℂ) * ((B ^ 2 + D ^ 2 : ℝ) : ℂ) / ((B ^ 2 + D ^ 2 : ℝ) : ℂ) := by
            field_simp [hbd2_c]
        _ = (((A * B / (B ^ 2 + D ^ 2) : ℝ) : ℂ) +
              Complex.I * ((A * D / (B ^ 2 + D ^ 2) : ℝ) : ℂ)) *
              ((B : ℂ) - Complex.I * (D : ℂ)) := by
            push_cast; field_simp [hbd2_c]; ring_nf; rw [Complex.I_sq]; ring
    rw [heq_c]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    exact div_nonneg (mul_nonneg hA_nn hD_nn) (by positivity)
  have hdiff_nn : 0 ≤ (logDeriv tauHalf.thetaOne z - Complex.cot z).im := by
    have hlim : Filter.Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, (4 *
        (cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ)) * Complex.sin (2 * z) /
          (cexp (4 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ)) -
            2 * cexp (2 * (π : ℂ) * Complex.I * ((n : ℂ) + 1) * (tauHalf : ℂ)) *
              Complex.cos (2 * z) + 1))).im)
        Filter.atTop (𝓝 (logDeriv tauHalf.thetaOne z - Complex.cot z).im) := hs_im
    exact ge_of_tendsto hlim (Eventually.of_forall fun s ↦ Finset.sum_nonneg fun n _ ↦ hterm_nn n)
  have hcot_gt : 1 / 2 < (Complex.cot z).im := by
    let b : ℝ := π / 8
    let C : ℝ := Real.cosh b
    let S : ℝ := Real.sinh b
    have hcos_pi4 : Complex.cos ((π / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
    have hsin_pi4 : Complex.sin ((π / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
    have hcos_z : Complex.cos z =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((C : ℂ) + Complex.I * (S : ℂ)) := by
      rw [show z = ((π / 4 : ℝ) : ℂ) - ((b : ℝ) : ℂ) * Complex.I by
          dsimp only [z, b]; push_cast; ring,
        Complex.cos_sub, hcos_pi4, hsin_pi4, Complex.cos_mul_I, Complex.sin_mul_I,
        ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      dsimp only [C, S]; ring
    have hsin_z : Complex.sin z =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((C : ℂ) - Complex.I * (S : ℂ)) := by
      rw [show z = ((π / 4 : ℝ) : ℂ) - ((b : ℝ) : ℂ) * Complex.I by
          dsimp only [z, b]; push_cast; ring,
        Complex.sin_sub, hcos_pi4, hsin_pi4, Complex.cos_mul_I, Complex.sin_mul_I,
        ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      dsimp only [C, S]; ring
    have hC_pos : 0 < C := Real.cosh_pos b
    have hden_ne : (C : ℂ) - Complex.I * (S : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.zero_re] at hre
      linarith
    have hden_r : C ^ 2 + S ^ 2 ≠ 0 := by positivity
    have hden_c : ((C ^ 2 + S ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_r
    have hsq2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hcot_eq : Complex.cot z =
        (((C ^ 2 - S ^ 2) / (C ^ 2 + S ^ 2) : ℝ) : ℂ) +
          Complex.I * (((2 * C * S) / (C ^ 2 + S ^ 2) : ℝ) : ℂ) := by
      rw [Complex.cot, hcos_z, hsin_z, mul_div_mul_left _ _ hsq2]
      apply (div_eq_iff hden_ne).mpr
      calc (C : ℂ) + Complex.I * (S : ℂ) =
            ((C : ℂ) + Complex.I * (S : ℂ)) * ((C ^ 2 + S ^ 2 : ℝ) : ℂ) /
              ((C ^ 2 + S ^ 2 : ℝ) : ℂ) := by field_simp [hden_c]
        _ = ((((C ^ 2 - S ^ 2) / (C ^ 2 + S ^ 2) : ℝ) : ℂ) +
              Complex.I * (((2 * C * S) / (C ^ 2 + S ^ 2) : ℝ) : ℂ)) *
              ((C : ℂ) - Complex.I * (S : ℂ)) := by
            push_cast; field_simp [hden_c]; ring_nf; rw [Complex.I_sq]; ring
    have hcot_im : (Complex.cot z).im = (2 * C * S) / (C ^ 2 + S ^ 2) := by
      rw [hcot_eq]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
    have hexp_ratio :
        (2 * C * S) / (C ^ 2 + S ^ 2) =
          (1 - Real.exp (-π / 2)) / (1 + Real.exp (-π / 2)) := by
      have hC_def : C = (Real.exp b + Real.exp (-b)) / 2 := Real.cosh_eq b
      have hS_def : S = (Real.exp b - Real.exp (-b)) / 2 := Real.sinh_eq b
      have he4 : Real.exp (2 * b) ^ 2 = Real.exp (π / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp only [b]; ring
      have he_neg : Real.exp (-π / 2) = (Real.exp (π / 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have hexp_pos : 0 < Real.exp (π / 2) := Real.exp_pos _
      have hexp_pos2 : 0 < Real.exp (2 * b) := Real.exp_pos _
      have hb1 : Real.exp b ^ 2 = Real.exp (2 * b) := by
        rw [← Real.exp_nat_mul]; congr 1
      have hb2 : Real.exp (-b) ^ 2 = (Real.exp (2 * b))⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      have hnum : 2 * C * S = (Real.exp (2 * b) - (Real.exp (2 * b))⁻¹) / 2 := by
        rw [hC_def, hS_def]
        calc 2 * ((Real.exp b + Real.exp (-b)) / 2) * ((Real.exp b - Real.exp (-b)) / 2)
            = (Real.exp b ^ 2 - Real.exp (-b) ^ 2) / 2 := by ring
          _ = (Real.exp (2 * b) - (Real.exp (2 * b))⁻¹) / 2 := by rw [hb1, hb2]
      have hden_e : C ^ 2 + S ^ 2 = (Real.exp (2 * b) + (Real.exp (2 * b))⁻¹) / 2 := by
        rw [hC_def, hS_def]
        calc ((Real.exp b + Real.exp (-b)) / 2) ^ 2 + ((Real.exp b - Real.exp (-b)) / 2) ^ 2
            = (Real.exp b ^ 2 + Real.exp (-b) ^ 2) / 2 := by ring
          _ = (Real.exp (2 * b) + (Real.exp (2 * b))⁻¹) / 2 := by rw [hb1, hb2]
      rw [hnum, hden_e, he_neg]
      have hne_ep : Real.exp (π / 2) ≠ 0 := hexp_pos.ne'
      have hne_eb : Real.exp (2 * b) ≠ 0 := hexp_pos2.ne'
      have hne_sum : Real.exp (π / 2) + 1 ≠ 0 := by positivity
      have hne_den : (Real.exp (2 * b) + (Real.exp (2 * b))⁻¹) ≠ 0 := by positivity
      calc ((Real.exp (2 * b) - (Real.exp (2 * b))⁻¹) / 2) /
            ((Real.exp (2 * b) + (Real.exp (2 * b))⁻¹) / 2)
          = (Real.exp (2 * b) ^ 2 - 1) / (Real.exp (2 * b) ^ 2 + 1) := by
              field_simp [hne_eb]
        _ = (Real.exp (π / 2) - 1) / (Real.exp (π / 2) + 1) := by rw [he4]
        _ = (1 - (Real.exp (π / 2))⁻¹) / (1 + (Real.exp (π / 2))⁻¹) := by
              field_simp [hne_ep]
    rw [hcot_im, hexp_ratio]
    have hq : Real.exp (-π / 2) < 1 / 4 := exp_neg_half_pi_lt_quarter
    have hq_pos : 0 < Real.exp (-π / 2) := Real.exp_pos _
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have him_gt : 1 / 2 < (logDeriv tauHalf.thetaOne z).im := by
    have hre : (logDeriv tauHalf.thetaOne z - Complex.cot z).im =
        (logDeriv tauHalf.thetaOne z).im - (Complex.cot z).im := Complex.sub_im _ _
    linarith
  rw [twoVortexVelX₁_half_pi_imag Γ₁ Γ₂ (π / 4)]
  have harg : (π / 4 : ℂ) - Complex.I * (((π / 4) / 2 : ℝ) : ℂ) = z := by
    dsimp only [z]; push_cast; ring
  have h2pi : (2 / π) * (π / 4) = 1 / 2 := by
    field_simp [Real.pi_ne_zero]; ring
  rw [harg, h2pi]
  exact mul_pos (div_pos hΓ₂ (by positivity)) (by linarith)

/-- Nonvanishing of $\dot{x}_1(\pi/2, i\pi/4)$ whenever $\Gamma_2 \neq 0$. -/
theorem twoVortexVelX₁_half_pi_quarter_pi_ne_zero {Γ₁ Γ₂ : ℝ} (hΓ₂ : Γ₂ ≠ 0) :
    twoVortexVelX₁ Γ₁ Γ₂ (π / 2 : ℂ) (Complex.I * ((π / 4 : ℝ) : ℂ)) ≠ 0 := by
  have hpos := twoVortexVelX₁_half_pi_quarter_pi_pos (Γ₁ := Γ₁) (Γ₂ := 1) one_pos
  have hscale : twoVortexVelX₁ Γ₁ Γ₂ (π / 2 : ℂ) (Complex.I * ((π / 4 : ℝ) : ℂ)) =
      Γ₂ * twoVortexVelX₁ Γ₁ 1 (π / 2 : ℂ) (Complex.I * ((π / 4 : ℝ) : ℂ)) := by
    rw [twoVortexVelX₁_half_pi_imag, twoVortexVelX₁_half_pi_imag]
    ring
  rw [hscale]
  exact mul_ne_zero hΓ₂ hpos.ne'

/-- Unconditional global Region III irrational-ratio family over arbitrary momentum $C \in
\mathbb{R}$ (Theorem 5.3, lines 1038–1044): with $\Gamma_1 = 1$, $\Gamma_2 = \sqrt{2}$, and
any $C \in \mathbb{R}$, starting at $(\xi_0, y_1(0), y_2(0)) = (\pi/2, 0, C / \sqrt{2})$ traps
the trajectory inside a compact vertical strip $[\delta_L, \pi - \delta_R] \subset (0, \pi)$ for
all $t \ge 0$, with strictly monotone unbounded $y_1 \to +\infty$, $y_2 \to -\infty$, infinite
sign alternation of `kleinFundamentalY (S.y₁ t)`, and **non-closure** on
`TauCeti.KleinBottle × TauCeti.KleinBottle`. -/
theorem twoVortex_regionIII_global_irrational_family (C : ℝ) :
    ∃ (δ_L δ_R : ℝ) (S : TwoVortexODESolution 1 (Real.sqrt 2) (Set.Ici 0)),
      0 < δ_L ∧ δ_L < π / 2 ∧ π / 2 < π - δ_R ∧ 0 < δ_R ∧
      S.xi 0 = π / 2 ∧ S.y₁ 0 = 0 ∧ S.y₂ 0 = C / Real.sqrt 2 ∧
      (∀ t ∈ Set.Ici (0 : ℝ), S.xi t ∈ Set.Icc δ_L (π - δ_R)) ∧
      StrictMonoOn S.y₁ (Set.Ici 0) ∧ StrictAntiOn S.y₂ (Set.Ici 0) ∧
      Filter.Tendsto (fun t ↦ |S.y₁ t|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun t ↦ |S.y₂ t|) Filter.atTop Filter.atTop ∧
      (∀ T₀ : ℝ, ∃ t_pos ≥ T₀, ∃ t_neg ≥ T₀,
        0 < kleinFundamentalY (S.y₁ t_pos) ∧ kleinFundamentalY (S.y₁ t_neg) < 0) ∧
      ¬ ∃ T > 0, ∀ t ∈ Set.Ici (0 : ℝ),
        kleinDoubleCover (coordToTorus (S.z₁ (t + T))) =
          kleinDoubleCover (coordToTorus (S.z₁ t)) ∧
        kleinDoubleCover (coordToTorus (S.z₂ (t + T))) =
          kleinDoubleCover (coordToTorus (S.z₂ t)) := by
  let Γ₂ : ℝ := Real.sqrt 2
  have hΓ₂_pos : 0 < Γ₂ := by positivity
  have hΓ₂_ne : Γ₂ ≠ 0 := hΓ₂_pos.ne'
  have hirr : Irrational (1 / Γ₂) := by
    simpa [Γ₂, one_div] using irrational_sqrt_two.inv
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hpi2 : (0 : ℝ) < π / 2 := by positivity
  have hhalf : UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf := rfl
  let P₁ : ℝ → ℝ → ℝ := fun ξ v ↦
    ‖tauHalf.thetaOne ((ξ / 2 : ℂ) + Complex.I * (v : ℂ))‖ * Real.exp (-2 * v ^ 2 / π)
  let P₂ : ℝ → ℝ → ℝ := fun ξ v ↦
    ‖tauHalf.thetaTwo ((ξ / 2 : ℂ) + Complex.I * (v : ℂ))‖ * Real.exp (-2 * v ^ 2 / π)
  have hP₁_per : ∀ ξ v : ℝ, P₁ ξ (v + π / 2) = P₁ ξ v := fun ξ v ↦ by
    have harg : (ξ / 2 : ℂ) + Complex.I * ((v + π / 2 : ℝ) : ℂ) =
        ((ξ / 2 : ℂ) + Complex.I * (v : ℂ)) + (π : ℂ) * (tauHalf : ℂ) := by
      rw [coe_tauHalf]; push_cast; ring
    have hre : (-2 * Complex.I * ((ξ / 2 : ℂ) + Complex.I * (v : ℂ)) -
        (π : ℂ) * Complex.I * (tauHalf : ℂ)).re = 2 * v + π / 2 := by
      rw [coe_tauHalf]
      simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.I_re,
        Complex.I_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im]
      norm_num
      ring
    dsimp only [P₁]
    rw [harg, UpperHalfPlane.thetaOne_add_pi_mul_tau, norm_mul, norm_neg, Complex.norm_exp, hre,
      mul_comm (Real.exp (2 * v + π / 2)) _, mul_assoc, ← Real.exp_add]
    have hexp_eq : (2 * v + π / 2) + -2 * (v + π / 2) ^ 2 / π = -2 * v ^ 2 / π := by
      field_simp [hpi.ne']; ring
    rw [hexp_eq]
  have hP₂_per : ∀ ξ v : ℝ, P₂ ξ (v + π / 2) = P₂ ξ v := fun ξ v ↦ by
    have heq : ∀ u : ℝ, P₂ ξ u = P₁ (ξ + π) u := fun u ↦ by
      dsimp only [P₂, P₁]
      rw [UpperHalfPlane.thetaTwo_def]
      congr 3; push_cast; ring
    rw [heq, heq, hP₁_per]
  have hP₁_0_bd : ∀ v : ℝ, P₁ 0 v ≤ Real.sqrt 2 * (13 / 25) := fun v ↦ by
    dsimp only [P₁]
    have htr := thetaOne_imag_transform_half (v : ℂ)
    have hnorm := congrArg norm htr
    have hexp_re : (2 * (v : ℂ) ^ 2 / (π : ℂ)).re = 2 * v ^ 2 / π := by
      rw [show (2 * (v : ℂ) ^ 2 / (π : ℂ)) = ((2 * v ^ 2 / π : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have hrhs : ‖-Complex.I * tauHalf.thetaOne (Complex.I * (v : ℂ))‖ =
        ‖tauHalf.thetaOne (((0 : ℝ) / 2 : ℂ) + Complex.I * (v : ℂ))‖ := by
      simp
    have hsq2 : (Real.sqrt (1 / 2 : ℝ))⁻¹ = Real.sqrt 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, inv_inv]
    rw [norm_mul, norm_mul, Complex.norm_exp, hexp_re, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hsq2] at hnorm
    rw [← hrhs, ← hnorm,
      show Real.sqrt 2 * Real.exp (2 * v ^ 2 / π) *
          ‖tauTwo.thetaOne (2 * (v : ℂ))‖ * Real.exp (-2 * v ^ 2 / π) =
        Real.sqrt 2 * ‖tauTwo.thetaOne (2 * (v : ℂ))‖ *
          (Real.exp (2 * v ^ 2 / π) * Real.exp (-2 * v ^ 2 / π)) by ring,
      ← Real.exp_add, show 2 * v ^ 2 / π + -2 * v ^ 2 / π = 0 by ring,
      Real.exp_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_tauTwo_thetaOne_le v) (by positivity)
  have hsqrt2_13 : Real.sqrt 2 * (13 / 25) < 4 / 5 := by
    have hs : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  have hP₁_cont : Continuous (fun p : ℝ × ℝ ↦ P₁ p.1 p.2) := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 / 2 : ℂ) + Complex.I * (p.2 : ℂ)) :=
      ((Complex.continuous_ofReal.comp continuous_fst).div_const 2).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
    exact (((UpperHalfPlane.differentiable_thetaOne tauHalf).continuous.comp hmap).norm).mul
      (Real.continuous_exp.comp (((continuous_const.mul (continuous_snd.pow 2)).div_const π)))
  have hP₂_cont : Continuous (fun p : ℝ × ℝ ↦ P₂ p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ P₂ p.1 p.2) = fun p : ℝ × ℝ ↦ P₁ (p.1 + π) p.2 := by
      ext p; dsimp only [P₂, P₁]; rw [UpperHalfPlane.thetaTwo_def]; congr 3; push_cast; ring
    rw [heq]
    exact hP₁_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
  let Q₁ : ℝ → ℝ → ℝ := fun ξ v ↦
    Real.log ‖tauHalf.thetaOne ((ξ / 2 : ℂ) + Complex.I * (v : ℂ))‖ - 2 * v ^ 2 / π
  let Q₂ : ℝ → ℝ → ℝ := fun ξ v ↦
    Real.log ‖tauHalf.thetaTwo ((ξ / 2 : ℂ) + Complex.I * (v : ℂ))‖ - 2 * v ^ 2 / π
  have hQ₁_P₁ : ∀ ξ ∈ Set.Ioo 0 π, ∀ v : ℝ, Q₁ ξ v = Real.log (P₁ ξ v) := fun ξ hξ v ↦ by
    have hne : tauHalf.thetaOne ((ξ / 2 : ℂ) + Complex.I * (v : ℂ)) ≠ 0 := by
      rw [← hhalf, show (ξ / 2 : ℂ) + Complex.I * (v : ℂ) =
        ((ξ / 2 : ℝ) : ℂ) + Complex.I * (v : ℂ) by push_cast; rfl]
      exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num)
        (half_pos hξ.1) (by linarith [hξ.2])
    dsimp only [Q₁, P₁]
    rw [Real.log_mul (norm_ne_zero_iff.mpr hne) (Real.exp_ne_zero _), Real.log_exp]; ring
  have hQ₂_P₂ : ∀ ξ ∈ Set.Ioo 0 π, ∀ v : ℝ, Q₂ ξ v = Real.log (P₂ ξ v) := fun ξ hξ v ↦ by
    have hne : tauHalf.thetaTwo ((ξ / 2 : ℂ) + Complex.I * (v : ℂ)) ≠ 0 := by
      rw [UpperHalfPlane.thetaTwo_def, ← hhalf,
        show (ξ / 2 : ℂ) + Complex.I * (v : ℂ) + (π : ℂ) / 2 =
          ((ξ / 2 + π / 2 : ℝ) : ℂ) + Complex.I * (v : ℂ) by push_cast; ring]
      exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num)
        (by linarith [hξ.1]) (by linarith [hξ.2])
    dsimp only [Q₂, P₂]
    rw [Real.log_mul (norm_ne_zero_iff.mpr hne) (Real.exp_ne_zero _), Real.log_exp]; ring
  have hP₂_0_lb : ∀ v : ℝ, Real.sqrt 2 * (99 / 100) ≤ P₂ 0 v := fun v ↦ by
    have harg0 : (((0 : ℝ) : ℂ) / 2 + Complex.I * (v : ℂ)) + (π : ℂ) / 2 =
        (Complex.I * (v : ℂ) - (π : ℂ) / 2) + (π : ℂ) := by
      simp only [Complex.ofReal_zero, zero_div, zero_add]; ring
    have hne : tauHalf.thetaTwo (((0 : ℝ) : ℂ) / 2 + Complex.I * (v : ℂ)) ≠ 0 := by
      rw [UpperHalfPlane.thetaTwo_def, harg0, UpperHalfPlane.thetaOne_add_pi, neg_ne_zero]
      exact UpperHalfPlane.thetaOne_imag_sub_pi_div_two_ne_zero re_tauHalf v
    have heq_th : ‖tauHalf.thetaTwo (((0 : ℝ) : ℂ) / 2 + Complex.I * (v : ℂ))‖ =
        ‖tauHalf.thetaOne (Complex.I * (v : ℂ) - (π : ℂ) / 2)‖ := by
      rw [UpperHalfPlane.thetaTwo_def, harg0, UpperHalfPlane.thetaOne_add_pi, norm_neg]
    have hrob : Real.log (P₂ 0 v) = kleinRobinTerm v := by
      dsimp only [P₂]
      rw [Real.log_mul (norm_ne_zero_iff.mpr hne) (Real.exp_ne_zero _), Real.log_exp, heq_th,
        kleinRobinTerm_def]
      ring
    have hpos_P2 : 0 < P₂ 0 v := mul_pos (norm_pos_iff.mpr hne) (Real.exp_pos _)
    have hr := kleinRobinTerm_eq_thetaFour v
    have hb4 := (norm_tauTwo_thetaFour_bounds v).1
    have hlog_eq : Real.log (Real.sqrt 2 * (99 / 100)) ≤ Real.log (P₂ 0 v) := by
      rw [hrob, hr, Real.log_mul (by positivity) (by norm_num)]
      have hl2 : Real.log (Real.sqrt 2) = Real.log 2 / 2 := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring
      rw [hl2]
      have hll := Real.log_le_log (by norm_num) hb4
      linarith
    exact (Real.log_le_log_iff (by positivity) hpos_P2).mp hlog_eq
  have hP₁_π_lb : ∀ v : ℝ, Real.sqrt 2 * (99 / 100) ≤ P₁ π v := fun v ↦ by
    have heq : P₁ π v = P₂ 0 v := by
      dsimp only [P₁, P₂]; rw [UpperHalfPlane.thetaTwo_def]; congr 3; push_cast; ring
    rw [heq]; exact hP₂_0_lb v
  have hP₂_π_bd : ∀ v : ℝ, P₂ π v ≤ Real.sqrt 2 * (13 / 25) := fun v ↦ by
    have heq : P₂ π v = P₁ 0 v := by
      dsimp only [P₂, P₁]
      rw [UpperHalfPlane.thetaTwo_def,
        show ((π : ℂ) / 2) + Complex.I * (v : ℂ) + (π : ℂ) / 2 =
          ((((0 : ℝ) : ℂ) / 2) + Complex.I * (v : ℂ)) + (π : ℂ) by
          simp only [Complex.ofReal_zero]; ring,
        UpperHalfPlane.thetaOne_add_pi, norm_neg]
    rw [heq]; exact hP₁_0_bd v
  have hunif_L : ∃ δ_L ∈ Set.Ioo 0 (π / 2), ∀ ξ ∈ Set.Icc 0 δ_L, ∀ v : ℝ,
      P₁ ξ v ≤ 4 / 5 ∧ Real.sqrt 2 * (95 / 100) ≤ P₂ ξ v := by
    let B : Set (ℝ × ℝ) := Set.Icc 0 (π / 2) ×ˢ Set.Icc 0 (π / 2)
    have hB_c : IsCompact B := isCompact_Icc.prod isCompact_Icc
    have huc1 := hB_c.uniformContinuousOn_of_continuous hP₁_cont.continuousOn
    have huc2 := hB_c.uniformContinuousOn_of_continuous hP₂_cont.continuousOn
    let ε₁ : ℝ := 4 / 5 - Real.sqrt 2 * (13 / 25)
    let ε₂ : ℝ := Real.sqrt 2 * (4 / 100)
    have hε₁ : 0 < ε₁ := sub_pos.mpr hsqrt2_13
    have hε₂ : 0 < ε₂ := by positivity
    obtain ⟨d₁, hd₁, hd₁_uc⟩ := Metric.uniformContinuousOn_iff.mp huc1 ε₁ hε₁
    obtain ⟨d₂, hd₂, hd₂_uc⟩ := Metric.uniformContinuousOn_iff.mp huc2 ε₂ hε₂
    let δ_L : ℝ := min (d₁ / 2) (min (d₂ / 2) (π / 4))
    have hδL_pos : 0 < δ_L := lt_min (half_pos hd₁) (lt_min (half_pos hd₂) (by positivity))
    have hδL_lt : δ_L < π / 2 :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
    refine ⟨δ_L, ⟨hδL_pos, hδL_lt⟩, fun ξ hξ v ↦ ?_⟩
    let k : ℤ := ⌊v / (π / 2)⌋
    let v₀ : ℝ := v - (k : ℝ) * (π / 2)
    have hv₀ : v₀ ∈ Set.Icc (0 : ℝ) (π / 2) := mod_period_mem_Icc'' v (π / 2) hpi2
    have hper1 : P₁ ξ v = P₁ ξ v₀ := by
      have hp := int_shift_add_const'' (P₁ ξ) (π / 2) (hP₁_per ξ) v₀ k
      rw [show v = v₀ + (k : ℝ) * (π / 2) by dsimp only [v₀]; ring, hp]
    have hper2 : P₂ ξ v = P₂ ξ v₀ := by
      have hp := int_shift_add_const'' (P₂ ξ) (π / 2) (hP₂_per ξ) v₀ k
      rw [show v = v₀ + (k : ℝ) * (π / 2) by dsimp only [v₀]; ring, hp]
    have hpB1 : (ξ, v₀) ∈ B := ⟨⟨hξ.1, hξ.2.trans hδL_lt.le⟩, hv₀⟩
    have hpB0 : (0, v₀) ∈ B := ⟨⟨le_rfl, hpi2.le⟩, hv₀⟩
    have hdist1 : dist (ξ, v₀) (0, v₀) < d₁ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hξ.1]
      exact max_lt (lt_of_le_of_lt (hξ.2.trans (min_le_left _ _)) (half_lt_self hd₁)) hd₁
    have hdist2 : dist (ξ, v₀) (0, v₀) < d₂ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hξ.1]
      exact max_lt (lt_of_le_of_lt (hξ.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (half_lt_self hd₂)) hd₂
    have he1 := Real.dist_eq _ _ ▸ hd₁_uc (ξ, v₀) hpB1 (0, v₀) hpB0 hdist1
    have he2 := Real.dist_eq _ _ ▸ hd₂_uc (ξ, v₀) hpB1 (0, v₀) hpB0 hdist2
    change |P₁ ξ v₀ - P₁ 0 v₀| < 4 / 5 - Real.sqrt 2 * (13 / 25) at he1
    change |P₂ ξ v₀ - P₂ 0 v₀| < Real.sqrt 2 * (4 / 100) at he2
    rw [hper1, hper2]
    refine ⟨?_, ?_⟩
    · linarith [(abs_lt.mp he1).2, hP₁_0_bd v₀]
    · linarith [(abs_lt.mp he2).1, hP₂_0_lb v₀]
  have hunif_R : ∃ δ_R ∈ Set.Ioo 0 (π / 2), ∀ ξ ∈ Set.Icc (π - δ_R) π, ∀ v : ℝ,
      P₂ ξ v ≤ 4 / 5 ∧ Real.sqrt 2 * (95 / 100) ≤ P₁ ξ v := by
    let B : Set (ℝ × ℝ) := Set.Icc (π / 2) π ×ˢ Set.Icc 0 (π / 2)
    have hB_c : IsCompact B := isCompact_Icc.prod isCompact_Icc
    have huc1 := hB_c.uniformContinuousOn_of_continuous hP₁_cont.continuousOn
    have huc2 := hB_c.uniformContinuousOn_of_continuous hP₂_cont.continuousOn
    let ε₁ : ℝ := Real.sqrt 2 * (4 / 100)
    let ε₂ : ℝ := 4 / 5 - Real.sqrt 2 * (13 / 25)
    have hε₁ : 0 < ε₁ := by positivity
    have hε₂ : 0 < ε₂ := sub_pos.mpr hsqrt2_13
    obtain ⟨d₁, hd₁, hd₁_uc⟩ := Metric.uniformContinuousOn_iff.mp huc1 ε₁ hε₁
    obtain ⟨d₂, hd₂, hd₂_uc⟩ := Metric.uniformContinuousOn_iff.mp huc2 ε₂ hε₂
    let δ_R : ℝ := min (d₁ / 2) (min (d₂ / 2) (π / 4))
    have hδR_pos : 0 < δ_R := lt_min (half_pos hd₁) (lt_min (half_pos hd₂) (by positivity))
    have hδR_lt : δ_R < π / 2 :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
    refine ⟨δ_R, ⟨hδR_pos, hδR_lt⟩, fun ξ hξ v ↦ ?_⟩
    let k : ℤ := ⌊v / (π / 2)⌋
    let v₀ : ℝ := v - (k : ℝ) * (π / 2)
    have hv₀ : v₀ ∈ Set.Icc (0 : ℝ) (π / 2) := mod_period_mem_Icc'' v (π / 2) hpi2
    have hper1 : P₁ ξ v = P₁ ξ v₀ := by
      have hp := int_shift_add_const'' (P₁ ξ) (π / 2) (hP₁_per ξ) v₀ k
      rw [show v = v₀ + (k : ℝ) * (π / 2) by dsimp only [v₀]; ring, hp]
    have hper2 : P₂ ξ v = P₂ ξ v₀ := by
      have hp := int_shift_add_const'' (P₂ ξ) (π / 2) (hP₂_per ξ) v₀ k
      rw [show v = v₀ + (k : ℝ) * (π / 2) by dsimp only [v₀]; ring, hp]
    have hpB1 : (ξ, v₀) ∈ B := ⟨⟨by linarith [hξ.1, hδR_lt], hξ.2⟩, hv₀⟩
    have hpB0 : (π, v₀) ∈ B := ⟨⟨by linarith, le_rfl⟩, hv₀⟩
    have hdist1 : dist (ξ, v₀) (π, v₀) < d₁ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hξ.2)]
      exact max_lt (lt_of_le_of_lt
        (by linarith [hξ.1, min_le_left (d₁ / 2) (min (d₂ / 2) (π / 4))])
        (half_lt_self hd₁)) hd₁
    have hdist2 : dist (ξ, v₀) (π, v₀) < d₂ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hξ.2)]
      exact max_lt (lt_of_le_of_lt (by linarith [hξ.1,
        (min_le_right (d₁ / 2) (min (d₂ / 2) (π / 4))).trans (min_le_left _ _)])
        (half_lt_self hd₂)) hd₂
    have he1 := Real.dist_eq _ _ ▸ hd₁_uc (ξ, v₀) hpB1 (π, v₀) hpB0 hdist1
    have he2 := Real.dist_eq _ _ ▸ hd₂_uc (ξ, v₀) hpB1 (π, v₀) hpB0 hdist2
    change |P₁ ξ v₀ - P₁ π v₀| < Real.sqrt 2 * (4 / 100) at he1
    change |P₂ ξ v₀ - P₂ π v₀| < 4 / 5 - Real.sqrt 2 * (13 / 25) at he2
    rw [hper1, hper2]
    refine ⟨?_, ?_⟩
    · linarith [(abs_lt.mp he2).2, hP₂_π_bd v₀]
    · linarith [(abs_lt.mp he1).1, hP₁_π_lb v₀]
  obtain ⟨δ_L, ⟨hδL_pos, hδL_lt⟩, hL_bd⟩ := hunif_L
  obtain ⟨δ_R, ⟨hδR_pos, hδR_lt⟩, hR_bd⟩ := hunif_R
  have hH_decomp : ∀ ξ y₁ : ℝ,
      let y₂ : ℝ := (C - y₁) / Γ₂
      kleinTwoVortexReducedHamiltonian 1 Γ₂ C ξ y₁ =
        -(1 / (2 * π)) * Γ₂ * Q₁ ξ ((y₁ - y₂) / 2) +
          (1 / (2 * π)) * Γ₂ * Q₂ ξ ((y₁ + y₂) / 2) +
          (1 / (4 * π)) * (1 : ℝ) ^ 2 * kleinRobinTerm y₁ +
          (1 / (4 * π)) * Γ₂ ^ 2 * kleinRobinTerm y₂ := fun ξ y₁ ↦ by
    intro y₂
    rw [kleinTwoVortexReducedHamiltonian_def, kleinTwoVortexHamiltonian_def]
    simp only [Complex.ofReal_one, one_mul]
    have hsub1 : ((((ξ : ℂ) + Complex.I * (y₁ : ℂ)) -
        Complex.I * (((C : ℂ) - (y₁ : ℂ)) / (Γ₂ : ℂ))) / 2) =
        ((ξ / 2 : ℂ) + Complex.I * (((y₁ - y₂) / 2 : ℝ) : ℂ)) := by
      dsimp only [y₂]; push_cast; ring
    have hsub2 : ((((ξ : ℂ) + Complex.I * (y₁ : ℂ)) -
        star (Complex.I * (((C : ℂ) - (y₁ : ℂ)) / (Γ₂ : ℂ)))) / 2) =
        ((ξ / 2 : ℂ) + Complex.I * (((y₁ + y₂) / 2 : ℝ) : ℂ)) := by
      dsimp only [y₂]
      apply Complex.ext <;> simp
    have him1 : ((ξ : ℂ) + Complex.I * (y₁ : ℂ)).im = y₁ := by simp
    have him2 : (Complex.I * (((C : ℂ) - (y₁ : ℂ)) / (Γ₂ : ℂ))).im = y₂ := by
      have hz : Complex.I * (((C : ℂ) - (y₁ : ℂ)) / (Γ₂ : ℂ)) = Complex.I * (y₂ : ℂ) := by
        dsimp only [y₂]; push_cast; ring
      rw [hz]; simp
    rw [hsub1, hsub2, him1, him2]
    dsimp only [Q₁, Q₂]
    rw [← kleinRobinTerm_def y₁, ← kleinRobinTerm_def y₂]
    field_simp [Real.pi_ne_zero]
    ring
  have hE₀_eq : kleinTwoVortexReducedHamiltonian 1 Γ₂ C (π / 2) 0 =
      (1 / (4 * π)) * kleinRobinTerm 0 + (2 / (4 * π)) * kleinRobinTerm (C / Γ₂) := by
    rw [hH_decomp (π / 2) 0]
    have hy20 : (C - (0 : ℝ)) / Γ₂ = C / Γ₂ := by ring
    let v₀ : ℝ := (C / Γ₂) / 2
    have hv1 : ((0 : ℝ) - C / Γ₂) / 2 = -v₀ := by dsimp only [v₀]; ring
    have hv2 : ((0 : ℝ) + C / Γ₂) / 2 = v₀ := by dsimp only [v₀]; ring
    have hth_eq : tauHalf.thetaTwo (((π / 2 : ℝ) / 2 : ℂ) + Complex.I * (v₀ : ℂ)) =
        tauHalf.thetaOne (((π / 2 : ℝ) / 2 : ℂ) + Complex.I * ((-v₀ : ℝ) : ℂ)) := by
      rw [UpperHalfPlane.thetaTwo_def]
      have harg : (((π / 2 : ℝ) : ℂ) / 2 + Complex.I * (v₀ : ℂ) + (π : ℂ) / 2) =
          (π : ℂ) - (((π / 2 : ℝ) : ℂ) / 2 + Complex.I * ((-v₀ : ℝ) : ℂ)) := by
        push_cast; ring
      rw [harg, UpperHalfPlane.thetaOne_pi_sub]
    have hQ_eq : Q₂ (π / 2) v₀ = Q₁ (π / 2) (-v₀) := by
      dsimp only [Q₁, Q₂]
      rw [hth_eq]
      ring
    rw [hy20, hv1, hv2, hQ_eq]
    have hsq : Γ₂ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hsq]
    ring
  have hrob_bd : ∀ y : ℝ,
      Real.log (Real.sqrt 2 * (99 / 100)) ≤ kleinRobinTerm y ∧
        kleinRobinTerm y ≤ Real.log (Real.sqrt 2 * (101 / 100)) := fun y ↦ by
    rw [kleinRobinTerm_eq_thetaFour,
      Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by positivity) (by norm_num),
      show Real.log (Real.sqrt 2) = Real.log 2 / 2 by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring]
    have hb := norm_tauTwo_thetaFour_bounds y
    have hpos : 0 < ‖tauTwo.thetaFour (2 * (y : ℂ))‖ := by linarith [hb.1]
    exact ⟨by linarith [Real.log_le_log (by norm_num) hb.1],
      by linarith [Real.log_le_log hpos hb.2]⟩
  have hgap : (3 : ℝ) * (Real.log (Real.sqrt 2 * (101 / 100)) -
      Real.log (Real.sqrt 2 * (99 / 100))) <
      2 * Γ₂ * (Real.log (Real.sqrt 2 * (95 / 100)) - Real.log (4 / 5)) := by
    have hr1 : Real.log (Real.sqrt 2 * (101 / 100)) - Real.log (Real.sqrt 2 * (99 / 100)) =
        Real.log (101 / 99) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    have hr2 : Real.log (Real.sqrt 2 * (95 / 100)) - Real.log (4 / 5) ≥
        Real.log (3 / 2) := by
      have hgt : (3 / 2 : ℝ) * (4 / 5) ≤ Real.sqrt 2 * (95 / 100) := by
        have hs : 1.41 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        nlinarith
      have hll := Real.log_le_log (by positivity) hgt
      rw [Real.log_mul (by norm_num) (by norm_num)] at hll
      linarith
    have hgt1 : 1 < Γ₂ := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have h23 : 3 * Real.log (101 / 99) < 2 * Real.log (3 / 2) := by
      rw [← Real.log_rpow (by positivity), ← Real.log_rpow (by positivity), Real.log_lt_log_iff
        (by positivity) (by positivity)]
      norm_num
    nlinarith
  have hbarL : ∀ y₁ : ℝ, kleinTwoVortexReducedHamiltonian 1 Γ₂ C δ_L y₁ ≠
      kleinTwoVortexReducedHamiltonian 1 Γ₂ C (π / 2) 0 := fun y₁ heq ↦ by
    have hδL_Ioo : δ_L ∈ Set.Ioo 0 π := ⟨hδL_pos, lt_trans hδL_lt (half_lt_self hpi)⟩
    have h1 : Q₁ δ_L ((y₁ - (C - y₁) / Γ₂) / 2) ≤ Real.log (4 / 5) := by
      rw [hQ₁_P₁ δ_L hδL_Ioo]
      refine Real.log_le_log ?_ (hL_bd δ_L ⟨hδL_pos.le, le_rfl⟩ _).1
      dsimp only [P₁]
      have hne : tauHalf.thetaOne
          ((δ_L / 2 : ℂ) + Complex.I * (((y₁ - (C - y₁) / Γ₂) / 2 : ℝ) : ℂ)) ≠ 0 := by
        rw [← hhalf, show (δ_L / 2 : ℂ) + Complex.I * (((y₁ - (C - y₁) / Γ₂) / 2 : ℝ) : ℂ) =
          ((δ_L / 2 : ℝ) : ℂ) + Complex.I * (((y₁ - (C - y₁) / Γ₂) / 2 : ℝ) : ℂ) by
          push_cast; rfl]
        exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num)
          (half_pos hδL_pos) (by linarith [hδL_lt])
      exact mul_pos (norm_pos_iff.mpr hne) (Real.exp_pos _)
    have h2 : Real.log (Real.sqrt 2 * (95 / 100)) ≤ Q₂ δ_L ((y₁ + (C - y₁) / Γ₂) / 2) := by
      rw [hQ₂_P₂ δ_L hδL_Ioo]
      exact Real.log_le_log (by positivity) (hL_bd δ_L ⟨hδL_pos.le, le_rfl⟩ _).2
    rw [hH_decomp δ_L y₁, hE₀_eq] at heq
    have hsq : Γ₂ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hc : 0 < (1 / (2 * π)) * Γ₂ := by positivity
    have hpi4 : 0 < (1 / (4 * π)) := by positivity
    have hm1 : -(1 / (2 * π)) * Γ₂ * Real.log (4 / 5) ≤
        -(1 / (2 * π)) * Γ₂ * Q₁ δ_L ((y₁ - (C - y₁) / Γ₂) / 2) := by
      have h := mul_le_mul_of_nonneg_left h1 hc.le
      linarith
    have hm2 : (1 / (2 * π)) * Γ₂ * Real.log (Real.sqrt 2 * (95 / 100)) ≤
        (1 / (2 * π)) * Γ₂ * Q₂ δ_L ((y₁ + (C - y₁) / Γ₂) / 2) := by
      have h := mul_le_mul_of_nonneg_left h2 hc.le
      linarith
    have hr1 : (1 / (4 * π)) * (1 : ℝ) ^ 2 * Real.log (Real.sqrt 2 * (99 / 100)) ≤
        (1 / (4 * π)) * (1 : ℝ) ^ 2 * kleinRobinTerm y₁ :=
      mul_le_mul_of_nonneg_left (hrob_bd y₁).1 (by positivity)
    have hr2 : (1 / (4 * π)) * Γ₂ ^ 2 * Real.log (Real.sqrt 2 * (99 / 100)) ≤
        (1 / (4 * π)) * Γ₂ ^ 2 * kleinRobinTerm ((C - y₁) / Γ₂) :=
      mul_le_mul_of_nonneg_left (hrob_bd ((C - y₁) / Γ₂)).1 (by positivity)
    have hr0 : (1 / (4 * π)) * kleinRobinTerm 0 + (2 / (4 * π)) * kleinRobinTerm (C / Γ₂) ≤
        (3 / (4 * π)) * Real.log (Real.sqrt 2 * (101 / 100)) := by
      have h0a := mul_le_mul_of_nonneg_left (hrob_bd 0).2 (by positivity : 0 ≤ 1 / (4 * π))
      have h0b := mul_le_mul_of_nonneg_left (hrob_bd (C / Γ₂)).2 (by positivity : 0 ≤ 2 / (4 * π))
      linarith [show (1 / (4 * π)) * Real.log (Real.sqrt 2 * (101 / 100)) +
          (2 / (4 * π)) * Real.log (Real.sqrt 2 * (101 / 100)) =
        (3 / (4 * π)) * Real.log (Real.sqrt 2 * (101 / 100)) by ring]
    have hgt := mul_lt_mul_of_pos_left hgap hpi4
    have hgt' : (3 / (4 * π)) * Real.log (Real.sqrt 2 * (101 / 100)) <
        -(1 / (2 * π)) * Γ₂ * Real.log (4 / 5) +
          (1 / (2 * π)) * Γ₂ * Real.log (Real.sqrt 2 * (95 / 100)) +
          (1 / (4 * π)) * (1 : ℝ) ^ 2 * Real.log (Real.sqrt 2 * (99 / 100)) +
          (1 / (4 * π)) * (2 : ℝ) * Real.log (Real.sqrt 2 * (99 / 100)) := by
      have h_lhs : (1 / (4 * π)) * ((3 : ℝ) * (Real.log (Real.sqrt 2 * (101 / 100)) -
          Real.log (Real.sqrt 2 * (99 / 100)))) =
          (3 / (4 * π)) * Real.log (Real.sqrt 2 * (101 / 100)) -
          ((1 / (4 * π)) * (1 : ℝ) ^ 2 * Real.log (Real.sqrt 2 * (99 / 100)) +
            (1 / (4 * π)) * (2 : ℝ) * Real.log (Real.sqrt 2 * (99 / 100))) := by ring
      have h_rhs : (1 / (4 * π)) *
          (2 * Γ₂ * (Real.log (Real.sqrt 2 * (95 / 100)) - Real.log (4 / 5))) =
          -(1 / (2 * π)) * Γ₂ * Real.log (4 / 5) +
          (1 / (2 * π)) * Γ₂ * Real.log (Real.sqrt 2 * (95 / 100)) := by ring
      rw [h_lhs, h_rhs] at hgt
      linarith
    rw [hsq] at hr2 heq
    linarith
  have hbarR : ∀ y₁ : ℝ, kleinTwoVortexReducedHamiltonian 1 Γ₂ C (π - δ_R) y₁ ≠
      kleinTwoVortexReducedHamiltonian 1 Γ₂ C (π / 2) 0 := fun y₁ heq ↦ by
    have hδR_Ioo : π - δ_R ∈ Set.Ioo 0 π := ⟨by linarith [hδR_lt], by linarith [hδR_pos]⟩
    have h1 : Real.log (Real.sqrt 2 * (95 / 100)) ≤
        Q₁ (π - δ_R) ((y₁ - (C - y₁) / Γ₂) / 2) := by
      rw [hQ₁_P₁ (π - δ_R) hδR_Ioo]
      exact Real.log_le_log (by positivity)
        (hR_bd (π - δ_R) ⟨le_rfl, by linarith [hδR_pos]⟩ _).2
    have h2 : Q₂ (π - δ_R) ((y₁ + (C - y₁) / Γ₂) / 2) ≤ Real.log (4 / 5) := by
      rw [hQ₂_P₂ (π - δ_R) hδR_Ioo]
      refine Real.log_le_log ?_ (hR_bd (π - δ_R) ⟨le_rfl, by linarith [hδR_pos]⟩ _).1
      dsimp only [P₂]
      have hne : tauHalf.thetaTwo (((π - δ_R : ℝ) : ℂ) / 2 +
          Complex.I * (((y₁ + (C - y₁) / Γ₂) / 2 : ℝ) : ℂ)) ≠ 0 := by
        rw [UpperHalfPlane.thetaTwo_def, ← hhalf,
          show (((π - δ_R : ℝ) : ℂ) / 2) + Complex.I * (((y₁ + (C - y₁) / Γ₂) / 2 : ℝ) : ℂ) +
            (π : ℂ) / 2 = (((π - δ_R) / 2 + π / 2 : ℝ) : ℂ) +
            Complex.I * (((y₁ + (C - y₁) / Γ₂) / 2 : ℝ) : ℂ) by push_cast; ring]
        exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num)
          (by linarith [hδR_lt]) (by linarith [hδR_pos])
      exact mul_pos (norm_pos_iff.mpr hne) (Real.exp_pos _)
    rw [hH_decomp (π - δ_R) y₁, hE₀_eq] at heq
    have hsq : Γ₂ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hc : 0 < (1 / (2 * π)) * Γ₂ := by positivity
    have hpi4 : 0 < (1 / (4 * π)) := by positivity
    have hm1 : -(1 / (2 * π)) * Γ₂ * Q₁ (π - δ_R) ((y₁ - (C - y₁) / Γ₂) / 2) ≤
        -(1 / (2 * π)) * Γ₂ * Real.log (Real.sqrt 2 * (95 / 100)) := by
      have h := mul_le_mul_of_nonneg_left h1 hc.le
      linarith
    have hm2 : (1 / (2 * π)) * Γ₂ * Q₂ (π - δ_R) ((y₁ + (C - y₁) / Γ₂) / 2) ≤
        (1 / (2 * π)) * Γ₂ * Real.log (4 / 5) := by
      have h := mul_le_mul_of_nonneg_left h2 hc.le
      linarith
    have hr1 : (1 / (4 * π)) * (1 : ℝ) ^ 2 * kleinRobinTerm y₁ ≤
        (1 / (4 * π)) * (1 : ℝ) ^ 2 * Real.log (Real.sqrt 2 * (101 / 100)) :=
      mul_le_mul_of_nonneg_left (hrob_bd y₁).2 (by positivity)
    have hr2 : (1 / (4 * π)) * Γ₂ ^ 2 * kleinRobinTerm ((C - y₁) / Γ₂) ≤
        (1 / (4 * π)) * Γ₂ ^ 2 * Real.log (Real.sqrt 2 * (101 / 100)) :=
      mul_le_mul_of_nonneg_left (hrob_bd ((C - y₁) / Γ₂)).2 (by positivity)
    have hr0 : (3 / (4 * π)) * Real.log (Real.sqrt 2 * (99 / 100)) ≤
        (1 / (4 * π)) * kleinRobinTerm 0 + (2 / (4 * π)) * kleinRobinTerm (C / Γ₂) := by
      have h0a := mul_le_mul_of_nonneg_left (hrob_bd 0).1 (by positivity : 0 ≤ 1 / (4 * π))
      have h0b := mul_le_mul_of_nonneg_left (hrob_bd (C / Γ₂)).1 (by positivity : 0 ≤ 2 / (4 * π))
      linarith [show (1 / (4 * π)) * Real.log (Real.sqrt 2 * (99 / 100)) +
          (2 / (4 * π)) * Real.log (Real.sqrt 2 * (99 / 100)) =
        (3 / (4 * π)) * Real.log (Real.sqrt 2 * (99 / 100)) by ring]
    have hlt := mul_lt_mul_of_pos_left hgap hpi4
    have hlt' : -(1 / (2 * π)) * Γ₂ * Real.log (Real.sqrt 2 * (95 / 100)) +
          (1 / (2 * π)) * Γ₂ * Real.log (4 / 5) +
          (1 / (4 * π)) * (1 : ℝ) ^ 2 * Real.log (Real.sqrt 2 * (101 / 100)) +
          (1 / (4 * π)) * (2 : ℝ) * Real.log (Real.sqrt 2 * (101 / 100)) <
        (3 / (4 * π)) * Real.log (Real.sqrt 2 * (99 / 100)) := by
      have h_lhs : (1 / (4 * π)) * ((3 : ℝ) * (Real.log (Real.sqrt 2 * (101 / 100)) -
          Real.log (Real.sqrt 2 * (99 / 100)))) =
          (1 / (4 * π)) * (1 : ℝ) ^ 2 * Real.log (Real.sqrt 2 * (101 / 100)) +
          (1 / (4 * π)) * (2 : ℝ) * Real.log (Real.sqrt 2 * (101 / 100)) -
          (3 / (4 * π)) * Real.log (Real.sqrt 2 * (99 / 100)) := by ring
      have h_rhs : (1 / (4 * π)) *
          (2 * Γ₂ * (Real.log (Real.sqrt 2 * (95 / 100)) - Real.log (4 / 5))) =
          (1 / (2 * π)) * Γ₂ * Real.log (Real.sqrt 2 * (95 / 100)) -
          (1 / (2 * π)) * Γ₂ * Real.log (4 / 5) := by ring
      rw [h_lhs, h_rhs] at hlt
      linarith
    rw [hsq] at hr2 heq
    linarith
  obtain ⟨S, hxi0, hy1_0, hy2_0, hstrip, hy₁_m, hy₂_m, hy₁_abs, hy₂_abs, halt⟩ :=
    global_regionIII_of_strip_barrier (Γ₁ := 1) (Γ₂ := Γ₂) (C := C)
      one_ne_zero hΓ₂_ne hδL_pos hδL_lt (by linarith [hδR_lt]) hδR_pos hbarL hbarR
  have hy₁_mono : StrictMonoOn S.y₁ (Set.Ici 0) := by
    rcases hy₁_m with hm | ha
    · exact hm
    · exfalso
      have h1 := ha le_rfl (by norm_num : (1 : ℝ) ∈ Set.Ici 0) zero_lt_one
      have hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < twoVortexVelY₁ Γ₂ (S.z₁ t) (S.z₂ t) := fun t ht ↦ by
        rw [S.z₁_def, S.z₂_def, twoVortexVelY₁_eq_kernel_general, ← S.xi_def]
        have hk := singleVortexVerticalFlowKernel_pos_of_mem_Ioo
          (lt_of_lt_of_le hδL_pos (hstrip t ht).1)
          (lt_of_le_of_lt (hstrip t ht).2 (by linarith)) (S.y₁ t) (S.y₂ t)
        positivity
      have hinc := strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun t ht ↦ (S.hasDerivAt_y₁ t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          rw [(S.hasDerivAt_y₁ t ht.le).deriv]
          exact hpos t ht.le)
      have h2 := hinc le_rfl (by norm_num : (1 : ℝ) ∈ Set.Ici 0) zero_lt_one
      linarith
  have hy₂_anti : StrictAntiOn S.y₂ (Set.Ici 0) := by
    intro a ha b hb hab'
    have hC_a := S.kleinMomentum_const (convex_Ici 0) le_rfl ha
    have hC_b := S.kleinMomentum_const (convex_Ici 0) le_rfl hb
    have h1 := hy₁_mono ha hb hab'
    nlinarith [hΓ₂_pos]
  exact ⟨δ_L, δ_R, S, hδL_pos, hδL_lt, by linarith [hδR_lt], hδR_pos, hxi0, hy1_0, hy2_0,
    hstrip, hy₁_mono, hy₂_anti, hy₁_abs, hy₂_abs, halt,
    twoVortex_regionIII_not_closed_kleinBottle one_ne_zero hΓ₂_ne hirr S hy₁_abs⟩

/-- Unconditional global Region III non-closed witness on
`TauCeti.KleinBottle × TauCeti.KleinBottle` with nonzero horizontal translational drift
(Theorem 5.3, lines 1028, 1038–1044): with $\Gamma_1 = 1$, $\Gamma_2 = \sqrt{2}$ (irrational
ratio), and $C = \sqrt{2}\,\pi/4$, starting at $(\xi_0, y_1(0), y_2(0)) = (\pi/2, 0, \pi/4)$
keeps the trajectory in $[\delta_L, \pi - \delta_R] \subset (0, \pi)$, yields strictly monotone
unbounded $y_1 \to +\infty$, $y_2 \to -\infty$, infinite sign alternation of
`kleinFundamentalY (S.y₁ t)`, non-closure on `TauCeti.KleinBottle × TauCeti.KleinBottle`, and
nonzero horizontal drift $x_1(t) \neq x_1(0)$ and $\int_0^t \dot{x}_1\,\mathrm{d}s \neq 0$ for
small $t > 0$. -/
theorem twoVortex_regionIII_global_irrational_witness :
    ∃ (δ_L δ_R : ℝ) (S : TwoVortexODESolution 1 (Real.sqrt 2) (Set.Ici 0)),
      0 < δ_L ∧ δ_L < π / 2 ∧ π / 2 < π - δ_R ∧ 0 < δ_R ∧
      (∀ t ∈ Set.Ici (0 : ℝ), S.xi t ∈ Set.Icc δ_L (π - δ_R)) ∧
      StrictMonoOn S.y₁ (Set.Ici 0) ∧ StrictAntiOn S.y₂ (Set.Ici 0) ∧
      Filter.Tendsto (fun t ↦ |S.y₁ t|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun t ↦ |S.y₂ t|) Filter.atTop Filter.atTop ∧
      (∀ T₀ : ℝ, ∃ t_pos ≥ T₀, ∃ t_neg ≥ T₀,
        0 < kleinFundamentalY (S.y₁ t_pos) ∧ kleinFundamentalY (S.y₁ t_neg) < 0) ∧
      (¬ ∃ T > 0, ∀ t ∈ Set.Ici (0 : ℝ),
        kleinDoubleCover (coordToTorus (S.z₁ (t + T))) =
          kleinDoubleCover (coordToTorus (S.z₁ t)) ∧
        kleinDoubleCover (coordToTorus (S.z₂ (t + T))) =
          kleinDoubleCover (coordToTorus (S.z₂ t))) ∧
      ∃ T > 0, ∀ t ∈ Set.Ioc (0 : ℝ) T,
        S.x₁ t ≠ S.x₁ 0 ∧
        (∫ s in (0 : ℝ)..t, twoVortexVelX₁ 1 (Real.sqrt 2) (S.z₁ s) (S.z₂ s)) ≠ 0 := by
  let Γ₂ : ℝ := Real.sqrt 2
  have hΓ₂_pos : 0 < Γ₂ := by positivity
  obtain ⟨δ_L, δ_R, S, hL0, hL2, h2R, hR0, hxi0, hy1_0, hy2_0, hstrip, hy1, hy2, hy1_abs,
      hy2_abs, halt, hncl⟩ :=
    twoVortex_regionIII_global_irrational_family (Γ₂ * (π / 4))
  have hy2_eq : S.y₂ 0 = π / 4 := by
    rw [hy2_0]
    exact mul_div_cancel_left₀ _ hΓ₂_pos.ne'
  have hv₀ : twoVortexVelX₁ 1 Γ₂ (S.z₁ 0) (S.z₂ 0) ≠ 0 := by
    have hx1 : S.x₁ 0 = π / 2 + S.x₂ 0 := by
      have hx := hxi0
      rw [S.xi_def] at hx
      linarith
    have hz1 : S.z₁ 0 = (π / 2 : ℂ) + ((S.x₂ 0 : ℝ) : ℂ) := by
      rw [S.z₁_def, hx1, hy1_0]
      push_cast
      ring
    have hz2 : S.z₂ 0 = Complex.I * ((π / 4 : ℝ) : ℂ) + ((S.x₂ 0 : ℝ) : ℂ) := by
      rw [S.z₂_def, hy2_eq]
      push_cast
      ring
    rw [hz1, hz2, twoVortexVelX₁_add_real]
    exact (twoVortexVelX₁_half_pi_quarter_pi_pos (Γ₁ := 1) hΓ₂_pos).ne'
  exact ⟨δ_L, δ_R, S, hL0, hL2, h2R, hR0, hstrip, hy1, hy2, hy1_abs, hy2_abs, halt, hncl,
    twoVortex_nonzero_xDrift_of_velX₁_ne_zero S hv₀⟩

end Papers.arxiv_2202_06175

end
