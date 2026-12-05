module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maher Me'meh, Ali Saraeb, "A generalization
   of Iseki Formula and the transformation of $\theta_1(z, \tau)$", arXiv:2209.01131,
   https://arxiv.org/abs/2209.01131, DOI: https://doi.org/10.46298/hrj.2023.10912. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.DedekindEtaMultiplier
public import Papers.arxiv_2209_01131.GeneralizedIseki

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Jacobi's First Theta Function $\theta_1(z, \tau)$: Factorization, Quasi-Periodicity, and Entirety

Formalization of the Jacobi triple-product definition (Eq. 1), the Dedekind $\eta$-product
factorization (Eq. 15), the quasi-periodicity identities (Eqs. 28–29), and global complex
analyticity in $z \in \mathbb{C}$ from Maher Me'meh and Ali Saraeb, *"A generalization of Iseki
Formula and the transformation of $\theta_1(z, \tau)$"* (`arXiv:2209.01131v1`).
-/

@[expose] public section

namespace Papers.arxiv_2209_01131

open scoped Topology MatrixGroups
open Complex Filter Finset
open UpperHalfPlane hiding I

/-- Jacobi's first theta function $\theta_1(z, \tau)$ defined by the infinite triple product
$$\theta_1(z, \tau) = -i w q^{1/4} \prod_{n=1}^\infty (1 - q^{2n})(1 - w^2 q^{2n})
(1 - w^{-2} q^{2n-2}),$$
where $w = e^{\pi i z}$ and $q = e^{\pi i \tau}$ for $z \in \mathbb{C}$ and $\tau \in \mathbb{H}$
(Me'meh–Saraeb, Eq. 1). -/
noncomputable def jacobiThetaOne (z : ℂ) (τ : ℍ) : ℂ :=
  -Complex.I * Complex.exp (Real.pi * Complex.I * z) *
    Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
    ∏' n : ℕ, ((1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ))) *
      (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ))) *
      (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ))))

/-- Definitional unfolding of `jacobiThetaOne`. -/
theorem jacobiThetaOne_def (z : ℂ) (τ : ℍ) :
    jacobiThetaOne z τ = -Complex.I * Complex.exp (Real.pi * Complex.I * z) *
      Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
      ∏' n : ℕ, ((1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ))) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ))) *
        (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)))) :=
  rfl

/-- The modular multiplier $\epsilon_1(\gamma) := -i\,\epsilon(\gamma)^3$ appearing in the
transformation law of $\theta_1(z, \tau)$ under $\gamma \in \mathrm{SL}_2(\mathbb{Z})$
(Me'meh–Saraeb, Theorem 2, Eq. 13). -/
noncomputable def thetaOneMultiplier (γ : SL(2, ℤ)) : ℂ :=
  -Complex.I * ModularForm.dedekindEtaMultiplier γ ^ 3

/-- Definitional unfolding of `thetaOneMultiplier`. -/
theorem thetaOneMultiplier_def (γ : SL(2, ℤ)) :
    thetaOneMultiplier γ = -Complex.I * ModularForm.dedekindEtaMultiplier γ ^ 3 :=
  rfl

/-- Explicit Dedekind-sum formula for `thetaOneMultiplier` when $c = \gamma_{1,0} > 0$:
$\epsilon_1(\gamma) = -i\,\exp\!\bigl(3\pi i (\frac{a+d}{12c} + s(-d, c))\bigr)$
(Me'meh–Saraeb, Section 3). -/
theorem thetaOneMultiplier_of_pos {γ : SL(2, ℤ)} (hc : 0 < γ 1 0) :
    thetaOneMultiplier γ = -Complex.I * Complex.exp (3 * Real.pi * Complex.I *
      (((γ 0 0 + γ 1 1 : ℤ) : ℚ) / (12 * ((γ 1 0 : ℤ) : ℚ)) +
        GaussSum.dedekindSum (-γ 1 1) (γ 1 0))) := by
  rw [thetaOneMultiplier_def, ModularForm.dedekindEtaMultiplier_of_pos hc, ← Complex.exp_nat_mul]
  congr 2; push_cast; ring

lemma norm_exp_two_pi_I_upperHalfPlane (n : ℕ) (τ : ℍ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ))‖ =
      Real.exp (-2 * Real.pi * τ.im) ^ n := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul]; congr 1
  simp [mul_assoc]; ring

lemma summable_norm_exp_two_pi_I_upperHalfPlane (τ : ℍ) :
    Summable fun n : ℕ ↦ ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ))‖ := by
  have hr : Real.exp (-2 * Real.pi * τ.im) < 1 := by
    rw [Real.exp_lt_one_iff]; have := τ.im_pos; nlinarith [Real.pi_pos]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr).congr fun n ↦
    (norm_exp_two_pi_I_upperHalfPlane n τ).symm

lemma multipliable_thetaOne_factor1 (τ : ℍ) :
    Multipliable fun n : ℕ ↦
      1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) := by
  refine multipliable_one_sub_of_summable ?_
  have hs := (summable_norm_exp_two_pi_I_upperHalfPlane τ).mul_left (Real.exp (-2 * Real.pi * τ.im))
  refine hs.congr fun n ↦ ?_
  rw [norm_exp_two_pi_I_upperHalfPlane, ← pow_succ',
    show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, norm_exp_two_pi_I_upperHalfPlane]

lemma multipliable_thetaOne_factor2 (z : ℂ) (τ : ℍ) :
    Multipliable fun n : ℕ ↦ 1 - Complex.exp (2 * Real.pi * Complex.I * z) *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)) := by
  refine multipliable_one_sub_of_summable ?_
  have hs := ((summable_norm_exp_two_pi_I_upperHalfPlane τ).mul_left
    (Real.exp (-2 * Real.pi * τ.im))).mul_left ‖Complex.exp (2 * Real.pi * Complex.I * z)‖
  refine hs.congr fun n ↦ ?_
  rw [norm_mul, norm_exp_two_pi_I_upperHalfPlane, ← pow_succ',
    show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, norm_exp_two_pi_I_upperHalfPlane]

lemma multipliable_thetaOne_factor3 (z : ℂ) (τ : ℍ) :
    Multipliable fun n : ℕ ↦ 1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)) := by
  refine multipliable_one_sub_of_summable ?_
  simpa only [norm_mul] using (summable_norm_exp_two_pi_I_upperHalfPlane τ).mul_left
    ‖Complex.exp (-2 * Real.pi * Complex.I * z)‖

lemma tprod_thetaOne_factor1_eq_eta (τ : ℍ) :
    (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)))) =
      ModularForm.eta τ * Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12) := by
  rw [ModularForm.eta, Function.Periodic.qParam]
  calc (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ))))
      = (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / (24 : ℕ)) *
          Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12)) *
          ∏' n : ℕ, (1 - ModularForm.eta_q n τ) := by
        rw [← Complex.exp_add,
          show 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) / (24 : ℕ) +
            -Real.pi * Complex.I * (τ : ℂ) / 12 = 0 by norm_num; ring,
          Complex.exp_zero, one_mul]
        exact tprod_congr fun n ↦ by rw [ModularForm.eta_q_eq_cexp]
    _ = (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / (24 : ℕ)) *
          ∏' n : ℕ, (1 - ModularForm.eta_q n τ)) *
          Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12) := by
        rw [mul_assoc (Complex.exp _),
          mul_comm (Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12)), ← mul_assoc]

private lemma tprod_nat_zero_mul {f : ℕ → ℂ} (hf0 : Multipliable f)
    (hf1 : Multipliable fun n ↦ f (n + 1)) :
    (∏' n : ℕ, f n) = f 0 * ∏' n : ℕ, f (n + 1) := by
  have h0 : Tendsto (fun N : ℕ ↦ ∏ n ∈ range (N + 1), f n) atTop (𝓝 (∏' n : ℕ, f n)) :=
    (hf0.hasProd.tendsto_prod_nat).comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun N : ℕ ↦ f 0 * ∏ n ∈ range N, f (n + 1)) atTop
      (𝓝 (f 0 * ∏' n : ℕ, f (n + 1))) :=
    tendsto_const_nhds.mul hf1.hasProd.tendsto_prod_nat
  have heq : (fun N : ℕ ↦ ∏ n ∈ range (N + 1), f n) =
      (fun N : ℕ ↦ f 0 * ∏ n ∈ range N, f (n + 1)) := by
    ext N; exact (Finset.prod_range_succ' f N).trans (mul_comm _ _)
  rw [heq] at h0
  exact tendsto_nhds_unique h0 h1

private lemma tprod_thetaOne_factor2_zero_mul (z : ℂ) (τ : ℍ) :
    (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)))) =
      (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) + 1) * (τ : ℂ))) *
      ∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * (((n + 1 : ℕ) : ℂ) + 1) * (τ : ℂ))) := by
  refine tprod_nat_zero_mul (multipliable_thetaOne_factor2 z τ) ?_
  have hm := multipliable_thetaOne_factor2 (z + (τ : ℂ)) τ
  refine hm.congr fun n ↦ ?_
  congr 1; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
  simp only [Nat.cast_add_one]; ring

private lemma tprod_thetaOne_factor3_zero_mul (z : ℂ) (τ : ℍ) :
    (∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)))) =
      (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * (0 : ℕ) * (τ : ℂ))) *
      ∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * (((n + 1 : ℕ) : ℂ)) * (τ : ℂ))) := by
  refine tprod_nat_zero_mul (multipliable_thetaOne_factor3 z τ) ?_
  exact (multipliable_thetaOne_factor2 (-z) τ).congr fun n ↦ by
    congr 1; simp only [Nat.cast_add_one]; ring_nf

/-- Factorization of $\theta_1(z, \tau)$ in terms of Dedekind's $\eta(\tau)$
(Me'meh–Saraeb, Eq. 15). -/
theorem jacobiThetaOne_eq_eta_mul_tprod (z : ℂ) (τ : ℍ) :
    jacobiThetaOne z τ = -Complex.I * Complex.exp (Real.pi * Complex.I * z) *
      Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
      (ModularForm.eta τ * Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12)) *
      (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)))) *
      (∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)))) := by
  have hm1 := multipliable_thetaOne_factor1 τ
  have hm2 := multipliable_thetaOne_factor2 z τ
  have hm3 := multipliable_thetaOne_factor3 z τ
  rw [jacobiThetaOne_def, (hm1.mul hm2).tprod_mul hm3, hm1.tprod_mul hm2,
    tprod_thetaOne_factor1_eq_eta]
  ring

/-- Vanishing of $\theta_1(z, \tau)$ at $z = 0$: $\theta_1(0, \tau) = 0$. -/
@[simp] theorem jacobiThetaOne_zero (τ : ℍ) : jacobiThetaOne 0 τ = 0 := by
  have ht3 : (∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * Complex.I * 0) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)))) = 0 := by
    rw [tprod_thetaOne_factor3_zero_mul 0 τ]; simp
  rw [jacobiThetaOne_eq_eta_mul_tprod]
  exact mul_eq_zero_of_right _ ht3

/-- Oddness of $\theta_1(z, \tau)$ in $z$: $\theta_1(-z, \tau) = -\theta_1(z, \tau)$. -/
theorem jacobiThetaOne_neg (z : ℂ) (τ : ℍ) : jacobiThetaOne (-z) τ = -jacobiThetaOne z τ := by
  have ht3_neg := tprod_thetaOne_factor3_zero_mul (-z) τ
  have ht3_pos := tprod_thetaOne_factor3_zero_mul z τ
  simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at ht3_neg ht3_pos
  have h1 : (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (-z)) *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)))) =
      ∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * (((n + 1 : ℕ) : ℂ)) * (τ : ℂ))) :=
    tprod_congr fun n ↦ by
      congr 1; congr 1
      · congr 1; ring
      · congr 1; simp only [Nat.cast_add_one]
  have h2 : (∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * Complex.I * (-z)) *
      Complex.exp (2 * Real.pi * Complex.I * (((n + 1 : ℕ) : ℂ)) * (τ : ℂ)))) =
      ∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ))) :=
    tprod_congr fun n ↦ by
      congr 1; congr 1
      · congr 1; ring
      · congr 1; simp only [Nat.cast_add_one]
  have hexp_neg : Complex.exp (Real.pi * Complex.I * -z) =
      (Complex.exp (Real.pi * Complex.I * z))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hexp_neg_m2 : Complex.exp (-2 * Real.pi * Complex.I * -z) =
      Complex.exp (2 * Real.pi * Complex.I * z) := by
    congr 1; ring
  have hexp_2 : Complex.exp (2 * Real.pi * Complex.I * z) =
      Complex.exp (Real.pi * Complex.I * z) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hexp_m2 : Complex.exp (-2 * Real.pi * Complex.I * z) =
      (Complex.exp (Real.pi * Complex.I * z) ^ 2)⁻¹ := by
    rw [← hexp_2, ← Complex.exp_neg]; congr 1; ring
  have hw0 : Complex.exp (Real.pi * Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  have hscalar : -Complex.I * Complex.exp (Real.pi * Complex.I * -z) *
      (1 - Complex.exp (-2 * Real.pi * Complex.I * -z)) =
      -(-Complex.I * Complex.exp (Real.pi * Complex.I * z) *
        (1 - Complex.exp (-2 * Real.pi * Complex.I * z))) := by
    rw [hexp_neg_m2, hexp_neg, hexp_2, hexp_m2]
    field_simp [hw0]; ring
  calc jacobiThetaOne (-z) τ
      = (-Complex.I * Complex.exp (Real.pi * Complex.I * -z) *
          (1 - Complex.exp (-2 * Real.pi * Complex.I * -z))) *
          (Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
            (ModularForm.eta τ * Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12)) *
            ((∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (-z)) *
              Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)))) *
            ∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * Complex.I * (-z)) *
              Complex.exp (2 * Real.pi * Complex.I * (((n + 1 : ℕ) : ℂ)) * (τ : ℂ))))) := by
        rw [jacobiThetaOne_eq_eta_mul_tprod, ht3_neg]; ring
    _ = -((-Complex.I * Complex.exp (Real.pi * Complex.I * z) *
          (1 - Complex.exp (-2 * Real.pi * Complex.I * z))) *
          (Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
            (ModularForm.eta τ * Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12)) *
            ((∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
              Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)))) *
            ∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
              Complex.exp (2 * Real.pi * Complex.I * (((n + 1 : ℕ) : ℂ)) * (τ : ℂ)))))) := by
        rw [hscalar, h1, h2,
          mul_comm (∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * Complex.I * z) * _))]
        ring
    _ = -jacobiThetaOne z τ := by
        rw [jacobiThetaOne_eq_eta_mul_tprod z, ht3_pos]; ring

/-- Periodicity of $\theta_1(z, \tau)$ with period $2$ in $z$:
$\theta_1(z + 2, \tau) = \theta_1(z, \tau)$ (Me'meh–Saraeb, Eq. 27). -/
theorem jacobiThetaOne_add_two (z : ℂ) (τ : ℍ) : jacobiThetaOne (z + 2) τ = jacobiThetaOne z τ := by
  have he1 : Complex.exp (Real.pi * Complex.I * (z + 2)) =
      Complex.exp (Real.pi * Complex.I * z) := by
    rw [show (Real.pi : ℂ) * Complex.I * (z + 2) =
      Real.pi * Complex.I * z + (1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have he2 : Complex.exp (2 * Real.pi * Complex.I * (z + 2)) =
      Complex.exp (2 * Real.pi * Complex.I * z) := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (z + 2) =
      2 * Real.pi * Complex.I * z + (2 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have he3 : Complex.exp (-2 * Real.pi * Complex.I * (z + 2)) =
      Complex.exp (-2 * Real.pi * Complex.I * z) := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (z + 2) =
      -2 * Real.pi * Complex.I * z + (-2 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [jacobiThetaOne_def, he1, he2, he3]

/-- Quasi-periodicity of $\theta_1(z, \tau)$ under translation by $\tau$:
$\theta_1(z + \tau, \tau) = -e^{-\pi i (2z + \tau)} \theta_1(z, \tau)$
(Me'meh–Saraeb, Section 3). -/
theorem jacobiThetaOne_add_tau (z : ℂ) (τ : ℍ) :
    jacobiThetaOne (z + τ) τ =
      -Complex.exp (-Real.pi * Complex.I * (2 * z + τ)) * jacobiThetaOne z τ := by
  have ht2 := tprod_thetaOne_factor2_zero_mul z τ
  have ht3 := tprod_thetaOne_factor3_zero_mul (z + τ) τ
  have hp2 : (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (z + τ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)))) =
      ∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * (((n + 1 : ℕ) : ℂ) + 1) * (τ : ℂ))) :=
    tprod_congr fun n ↦ by
      congr 1; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hp3 : (∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * Complex.I * (z + τ)) *
      Complex.exp (2 * Real.pi * Complex.I * (((n + 1 : ℕ) : ℂ)) * (τ : ℂ)))) =
      ∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ))) :=
    tprod_congr fun n ↦ by
      congr 1; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hfac0 : (1 - Complex.exp (-2 * Real.pi * Complex.I * (z + τ)) *
      Complex.exp (2 * Real.pi * Complex.I * (0 : ℕ) * (τ : ℂ))) =
      -Complex.exp (-2 * Real.pi * Complex.I * (z + τ)) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
          Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) + 1) * (τ : ℂ))) := by
    simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_add]
    calc 1 - Complex.exp (-2 * Real.pi * Complex.I * (z + τ))
        = -Complex.exp (-2 * Real.pi * Complex.I * (z + τ)) +
            (Complex.exp (-2 * Real.pi * Complex.I * (z + τ)) *
              Complex.exp (2 * Real.pi * Complex.I * z + 2 * Real.pi * Complex.I * τ)) := by
          rw [← Complex.exp_add,
            show -2 * (Real.pi : ℂ) * Complex.I * (z + τ) +
              (2 * Real.pi * Complex.I * z + 2 * Real.pi * Complex.I * τ) = 0 by ring,
            Complex.exp_zero]
          ring
      _ = _ := by rw [Complex.exp_add]; ring
  have hexp_pref : -Complex.I * Complex.exp (Real.pi * Complex.I * (z + τ)) *
      (-Complex.exp (-2 * Real.pi * Complex.I * (z + τ))) =
      -Complex.exp (-Real.pi * Complex.I * (2 * z + τ)) *
        (-Complex.I * Complex.exp (Real.pi * Complex.I * z)) := by
    calc -Complex.I * Complex.exp (Real.pi * Complex.I * (z + τ)) *
          (-Complex.exp (-2 * Real.pi * Complex.I * (z + τ)))
        = Complex.I * (Complex.exp (Real.pi * Complex.I * (z + τ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (z + τ))) := by ring
      _ = Complex.I * Complex.exp (-Real.pi * Complex.I * (2 * z + τ) +
            Real.pi * Complex.I * z) := by
          rw [← Complex.exp_add]; congr 2; ring
      _ = _ := by rw [Complex.exp_add]; ring
  calc jacobiThetaOne (z + τ) τ
      = -Complex.I * Complex.exp (Real.pi * Complex.I * (z + τ)) *
          Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
          (ModularForm.eta τ * Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12)) *
          (∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (z + τ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ)))) *
          ((1 - Complex.exp (-2 * Real.pi * Complex.I * (z + τ)) *
              Complex.exp (2 * Real.pi * Complex.I * (0 : ℕ) * (τ : ℂ))) *
            ∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * Complex.I * (z + τ)) *
              Complex.exp (2 * Real.pi * Complex.I * (((n + 1 : ℕ) : ℂ)) * (τ : ℂ)))) := by
        rw [jacobiThetaOne_eq_eta_mul_tprod, ht3]
    _ = (-Complex.I * Complex.exp (Real.pi * Complex.I * (z + τ)) *
          (-Complex.exp (-2 * Real.pi * Complex.I * (z + τ)))) *
          (Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
            (ModularForm.eta τ * Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12)) *
            ((1 - Complex.exp (2 * Real.pi * Complex.I * z) *
                Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) + 1) * (τ : ℂ))) *
              ∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
                Complex.exp (2 * Real.pi * Complex.I * (((n + 1 : ℕ) : ℂ) + 1) * (τ : ℂ)))) *
            ∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
              Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)))) := by
        rw [hp2, hp3, hfac0]; ring
    _ = -Complex.exp (-Real.pi * Complex.I * (2 * z + τ)) *
          (-Complex.I * Complex.exp (Real.pi * Complex.I * z) *
            Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
            (ModularForm.eta τ * Complex.exp (-Real.pi * Complex.I * (τ : ℂ) / 12)) *
            ((1 - Complex.exp (2 * Real.pi * Complex.I * z) *
                Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) + 1) * (τ : ℂ))) *
              ∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
                Complex.exp (2 * Real.pi * Complex.I * (((n + 1 : ℕ) : ℂ) + 1) * (τ : ℂ)))) *
            ∏' n : ℕ, (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
              Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)))) := by
        rw [hexp_pref]; ring
    _ = -Complex.exp (-Real.pi * Complex.I * (2 * z + τ)) * jacobiThetaOne z τ := by
        rw [jacobiThetaOne_eq_eta_mul_tprod z, ht2]

/-- Iterated quasi-periodicity of $\theta_1(z, \tau)$ under translation by $m\tau$
($m \in \mathbb{N}$):
$\theta_1(z + m\tau, \tau) = (-1)^m e^{-\pi i (2mz + m^2\tau)} \theta_1(z, \tau)$
(Me'meh–Saraeb, Section 3). -/
theorem jacobiThetaOne_add_nat_mul_tau (m : ℕ) (z : ℂ) (τ : ℍ) :
    jacobiThetaOne (z + (m : ℂ) * (τ : ℂ)) τ =
      (-1 : ℂ) ^ m * Complex.exp (-Real.pi * Complex.I * (2 * (m : ℂ) * z + (m : ℂ) ^ 2 * τ)) *
        jacobiThetaOne z τ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show z + ((k + 1 : ℕ) : ℂ) * (τ : ℂ) = (z + (k : ℂ) * (τ : ℂ)) + (τ : ℂ) by
          push_cast; ring,
      jacobiThetaOne_add_tau, ih]
    have hexp : Complex.exp (-Real.pi * Complex.I * (2 * (z + (k : ℂ) * (τ : ℂ)) + (τ : ℂ))) *
        Complex.exp (-Real.pi * Complex.I * (2 * (k : ℂ) * z + (k : ℂ) ^ 2 * τ)) =
        Complex.exp (-Real.pi * Complex.I *
          (2 * ((k + 1 : ℕ) : ℂ) * z + ((k + 1 : ℕ) : ℂ) ^ 2 * τ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = (-1 : ℂ) ^ k * (-1) *
          (Complex.exp (-Real.pi * Complex.I * (2 * (z + (k : ℂ) * (τ : ℂ)) + (τ : ℂ))) *
            Complex.exp (-Real.pi * Complex.I * (2 * (k : ℂ) * z + (k : ℂ) ^ 2 * τ))) *
          jacobiThetaOne z τ := by ring
      _ = _ := by rw [hexp, ← pow_succ]

/-- Endpoint quasi-periodicity specialization at $z = 1/c$ and $m = 2c$
(Me'meh–Saraeb, Eq. 29):
$\theta_1(2c\tau + 1/c, \tau) = e^{-4\pi i c^2 \tau} \theta_1(1/c, \tau)$. -/
theorem jacobiThetaOne_two_mul_tau_add_inv_eq {c : ℕ} (hc : 0 < c) (τ : ℍ) :
    jacobiThetaOne (2 * (c : ℂ) * (τ : ℂ) + 1 / (c : ℂ)) τ =
      Complex.exp (-4 * Real.pi * Complex.I * (c : ℂ) ^ 2 * (τ : ℂ)) *
        jacobiThetaOne (1 / (c : ℂ)) τ := by
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [add_comm, show 2 * (c : ℂ) * (τ : ℂ) = ((2 * c : ℕ) : ℂ) * (τ : ℂ) by push_cast; ring,
    jacobiThetaOne_add_nat_mul_tau (2 * c) (1 / (c : ℂ)) τ, pow_mul, neg_one_sq,
    one_pow, one_mul]
  congr 1
  have harg : -Real.pi * Complex.I *
      (2 * ((2 * c : ℕ) : ℂ) * (1 / (c : ℂ)) + ((2 * c : ℕ) : ℂ) ^ 2 * (τ : ℂ)) =
      -4 * Real.pi * Complex.I * (c : ℂ) ^ 2 * (τ : ℂ) +
        (-2 : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hc0]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_finset_prod_sub_one_le {ι : Type*} (s : Finset ι) (g : ι → ℂ) (u : ι → ℝ)
    (hu_nn : ∀ i, 0 ≤ u i) (hg : ∀ i, ‖g i - 1‖ ≤ u i) :
    ‖∏ i ∈ s, g i - 1‖ ≤ Real.exp (∑ i ∈ s, u i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    have hid : g a * ∏ i ∈ s, g i - 1 =
        (g a - 1) * (∏ i ∈ s, g i - 1) + (g a - 1) + (∏ i ∈ s, g i - 1) := by ring
    rw [hid]
    have h1 : ‖(g a - 1) * (∏ i ∈ s, g i - 1) + (g a - 1) + (∏ i ∈ s, g i - 1)‖ ≤
        ‖g a - 1‖ * ‖∏ i ∈ s, g i - 1‖ + ‖g a - 1‖ + ‖∏ i ∈ s, g i - 1‖ := by
      have ha1 := norm_add_le ((g a - 1) * (∏ i ∈ s, g i - 1) + (g a - 1)) (∏ i ∈ s, g i - 1)
      have ha2 := norm_add_le ((g a - 1) * (∏ i ∈ s, g i - 1)) (g a - 1)
      have hm1 := norm_mul_le (g a - 1) (∏ i ∈ s, g i - 1)
      linarith
    have hua : u a ≤ Real.exp (u a) - 1 := by linarith [Real.add_one_le_exp (u a)]
    have hsum_nn : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg fun i _ ↦ hu_nn i
    have hexp_ge1 : 1 ≤ Real.exp (∑ i ∈ s, u i) := Real.one_le_exp hsum_nn
    have hprod_nn : 0 ≤ u a * (Real.exp (∑ i ∈ s, u i) - 1) :=
      mul_nonneg (hu_nn a) (by linarith)
    have hmul : ‖g a - 1‖ * ‖∏ i ∈ s, g i - 1‖ ≤
        (Real.exp (u a) - 1) * (Real.exp (∑ i ∈ s, u i) - 1) :=
      (mul_le_mul (hg a) ih (norm_nonneg _) (hu_nn a)).trans
        (mul_le_mul_of_nonneg_right hua (by linarith))
    have hexp_id : (Real.exp (u a) - 1) * (Real.exp (∑ i ∈ s, u i) - 1) +
        (Real.exp (u a) - 1) + (Real.exp (∑ i ∈ s, u i) - 1) =
        Real.exp (u a) * Real.exp (∑ i ∈ s, u i) - 1 := by ring
    calc ‖(g a - 1) * (∏ i ∈ s, g i - 1) + (g a - 1) + (∏ i ∈ s, g i - 1)‖
        ≤ ‖g a - 1‖ * ‖∏ i ∈ s, g i - 1‖ + ‖g a - 1‖ + ‖∏ i ∈ s, g i - 1‖ := h1
      _ ≤ (Real.exp (u a) - 1) * (Real.exp (∑ i ∈ s, u i) - 1) +
            (Real.exp (u a) - 1) + (Real.exp (∑ i ∈ s, u i) - 1) := by
          gcongr
          exact (hg a).trans hua
      _ = Real.exp (u a) * Real.exp (∑ i ∈ s, u i) - 1 := hexp_id

/-- Entirety of $z \mapsto \theta_1(z, \tau)$ on $\mathbb{C}$ for every $\tau \in \mathbb{H}$. -/
theorem differentiable_jacobiThetaOne (τ : ℍ) :
    Differentiable ℂ (fun z : ℂ ↦ jacobiThetaOne z τ) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; dsimp [R]; linarith
  suffices hball_diff : DifferentiableOn ℂ (fun z : ℂ ↦ jacobiThetaOne z τ) (Metric.ball 0 R) from
    hball_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀_mem)
  let f : ℕ → ℂ → ℂ := fun n z ↦
    (1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ))) *
    (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ))) *
    (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ)))
  let P : ℕ → ℂ → ℂ := fun N z ↦ ∏ n ∈ range N, f n z
  let Pinf : ℂ → ℂ := fun z ↦ ∏' n : ℕ, f n z
  have hf_diff : ∀ n : ℕ, Differentiable ℂ (f n) := fun n ↦ by dsimp [f]; fun_prop
  have hP_diff : ∀ N : ℕ, Differentiable ℂ (P N) := fun N ↦ by
    induction N with
    | zero => simp [P]
    | succ k ih => simp only [P, Finset.prod_range_succ]; exact ih.mul (hf_diff k)
  let r : ℝ := Real.exp (-2 * Real.pi * τ.im)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := by
    rw [Real.exp_lt_one_iff]; have := τ.im_pos; nlinarith [Real.pi_pos]
  let E : ℝ := Real.exp (2 * Real.pi * R)
  have hE_ge1 : 1 ≤ E := Real.one_le_exp (by positivity)
  let C : ℝ := 7 * E ^ 3
  have hf_bound : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) R →
      ‖f n z - 1‖ ≤ C * r ^ n := fun n z hz ↦ by
    have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
    have hq_n : ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ))‖ = r ^ n :=
      norm_exp_two_pi_I_upperHalfPlane n τ
    have hq_n1 : ‖Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ))‖ ≤ r ^ n := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
        norm_exp_two_pi_I_upperHalfPlane, pow_succ']
      nlinarith [pow_nonneg hr_pos.le n]
    have hw_p : ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ ≤ E := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have him : (2 * (Real.pi : ℂ) * Complex.I * z).re = -2 * Real.pi * z.im := by
        simp [mul_assoc]
      rw [him]; have := neg_le_abs z.im; have := (Complex.abs_im_le_norm z).trans hzR
      nlinarith [Real.pi_pos]
    have hw_m : ‖Complex.exp (-2 * Real.pi * Complex.I * z)‖ ≤ E := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have him : (-2 * (Real.pi : ℂ) * Complex.I * z).re = 2 * Real.pi * z.im := by
        simp [mul_assoc]
      rw [him]; have := le_abs_self z.im; have := (Complex.abs_im_le_norm z).trans hzR
      nlinarith [Real.pi_pos]
    set a := Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (τ : ℂ))
    set b := Complex.exp (2 * Real.pi * Complex.I * z) * a
    set c := Complex.exp (-2 * Real.pi * Complex.I * z) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ))
    have ha : ‖a‖ ≤ E * r ^ n := by nlinarith [pow_nonneg hr_pos.le n]
    have hb : ‖b‖ ≤ E * r ^ n := by
      rw [norm_mul]; exact mul_le_mul hw_p hq_n1 (norm_nonneg _) (by positivity)
    have hc : ‖c‖ ≤ E * r ^ n := by
      rw [norm_mul, hq_n]; exact mul_le_mul_of_nonneg_right hw_m (pow_nonneg hr_pos.le n)
    have hrn_le1 : r ^ n ≤ 1 := pow_le_one₀ hr_pos.le hr_lt.le
    have hid : (1 - a) * (1 - b) * (1 - c) - 1 =
        -a - b - c + a * b + a * c + b * c - a * b * c := by ring
    change ‖(1 - a) * (1 - b) * (1 - c) - 1‖ ≤ C * r ^ n
    rw [hid]
    have htri : ‖-a - b - c + a * b + a * c + b * c - a * b * c‖ ≤
        ‖a‖ + ‖b‖ + ‖c‖ + ‖a‖ * ‖b‖ + ‖a‖ * ‖c‖ + ‖b‖ * ‖c‖ + ‖a‖ * ‖b‖ * ‖c‖ := by
      calc _ ≤ ‖-a - b - c + a * b + a * c + b * c‖ + ‖a * b * c‖ := norm_sub_le _ _
        _ ≤ ‖-a - b - c + a * b + a * c‖ + ‖b * c‖ + ‖a * b * c‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖-a - b - c + a * b‖ + ‖a * c‖ + ‖b * c‖ + ‖a * b * c‖ := by
          gcongr; exact norm_add_le _ _
        _ ≤ ‖-a - b - c‖ + ‖a * b‖ + ‖a * c‖ + ‖b * c‖ + ‖a * b * c‖ := by
          gcongr; exact norm_add_le _ _
        _ ≤ ‖-a - b‖ + ‖c‖ + ‖a * b‖ + ‖a * c‖ + ‖b * c‖ + ‖a * b * c‖ := by
          gcongr; exact norm_sub_le _ _
        _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖a * b‖ + ‖a * c‖ + ‖b * c‖ + ‖a * b * c‖ := by
          gcongr; simpa using norm_sub_le (-a) b
        _ ≤ _ := by simp only [norm_mul]; linarith
    have hE13 : E ≤ E ^ 3 := by simpa using pow_le_pow_right₀ hE_ge1 (by norm_num : 1 ≤ 3)
    have hE23 : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE_ge1 (by norm_num : 2 ≤ 3)
    have h1 : E * r ^ n ≤ E ^ 3 * r ^ n :=
      mul_le_mul_of_nonneg_right hE13 (pow_nonneg hr_pos.le n)
    have h2 : (E * r ^ n) * (E * r ^ n) ≤ E ^ 3 * r ^ n := by
      calc (E * r ^ n) * (E * r ^ n) = (E ^ 2 * r ^ n) * r ^ n := by ring
        _ ≤ (E ^ 2 * r ^ n) * 1 := by gcongr
        _ = E ^ 2 * r ^ n := mul_one _
        _ ≤ E ^ 3 * r ^ n := mul_le_mul_of_nonneg_right hE23 (pow_nonneg hr_pos.le n)
    have h3 : (E * r ^ n) * (E * r ^ n) * (E * r ^ n) ≤ E ^ 3 * r ^ n := by
      calc (E * r ^ n) * (E * r ^ n) * (E * r ^ n)
          = (E ^ 3 * r ^ n) * (r ^ n) ^ 2 := by ring
        _ ≤ (E ^ 3 * r ^ n) * 1 ^ 2 := by gcongr
        _ = E ^ 3 * r ^ n := by ring
    have hab : ‖a‖ * ‖b‖ ≤ E ^ 3 * r ^ n :=
      (mul_le_mul ha hb (norm_nonneg _) (by positivity)).trans h2
    have hac : ‖a‖ * ‖c‖ ≤ E ^ 3 * r ^ n :=
      (mul_le_mul ha hc (norm_nonneg _) (by positivity)).trans h2
    have hbc : ‖b‖ * ‖c‖ ≤ E ^ 3 * r ^ n :=
      (mul_le_mul hb hc (norm_nonneg _) (by positivity)).trans h2
    have habc : ‖a‖ * ‖b‖ * ‖c‖ ≤ E ^ 3 * r ^ n :=
      (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) (by positivity)) hc (norm_nonneg _)
        (by positivity)).trans h3
    dsimp [C]; linarith
  have hmult : ∀ z : ℂ, Multipliable fun n : ℕ ↦ f n z := fun z ↦ by
    have hm1 := multipliable_thetaOne_factor1 τ
    have hm2 := multipliable_thetaOne_factor2 z τ
    have hm3 := multipliable_thetaOne_factor3 z τ
    exact (hm1.mul hm2).mul hm3
  let B : ℝ := Real.exp (C / (1 - r))
  have hP_bound : ∀ (N : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) R → ‖P N z‖ ≤ B := fun N z hz ↦ by
    have hsub := norm_finset_prod_sub_one_le (range N) (fun n ↦ f n z) (fun n ↦ C * r ^ n)
      (fun n ↦ by positivity) (fun n ↦ hf_bound n z hz)
    have hsum_le : (∑ n ∈ range N, C * r ^ n) ≤ C / (1 - r) := by
      rw [← Finset.mul_sum, div_eq_mul_inv, ← tsum_geometric_of_lt_one hr_pos.le hr_lt]
      exact mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hr_pos.le hr_lt).sum_le_tsum (range N)
          (fun n _ ↦ pow_nonneg hr_pos.le n)) (by positivity)
    have hnorm1 : ‖P N z‖ ≤ ‖P N z - 1‖ + 1 := by
      simpa using norm_add_le (P N z - 1) 1
    dsimp [P, B] at hnorm1 hsub ⊢
    linarith [Real.exp_le_exp.mpr hsum_le]
  let tail : ℕ → ℝ := fun M ↦ B * (Real.exp (C * r ^ M / (1 - r)) - 1)
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have hpow : Tendsto (fun M : ℕ ↦ C * r ^ M / (1 - r)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt)).div_const (1 - r)
    have h1 : Tendsto (fun M : ℕ ↦ B * (Real.exp (C * r ^ M / (1 - r)) - 1)) atTop
        (𝓝 (B * (Real.exp 0 - 1))) :=
      tendsto_const_nhds.mul ((Real.continuous_exp.tendsto 0).comp hpow |>.sub tendsto_const_nhds)
    simpa [tail] using h1
  have hunif : TendstoUniformlyOn P Pinf atTop (Metric.ball (0 : ℂ) R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds hε))
    refine eventually_atTop.mpr ⟨M, fun N hMN z hz ↦ ?_⟩
    rw [Complex.dist_eq, norm_sub_rev]
    have hN_le : ∀ K : ℕ, N ≤ K → ‖P K z - P N z‖ ≤ tail M := fun K hNK ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNK
      have hprod_split : P (N + d) z = P N z * ∏ i ∈ Ico N (N + d), f i z := by
        dsimp [P]; rw [← Finset.prod_range_mul_prod_Ico _ (Nat.le_add_right N d)]
      rw [hprod_split, show P N z * (∏ i ∈ Ico N (N + d), f i z) - P N z =
        P N z * ((∏ i ∈ Ico N (N + d), f i z) - 1) by ring, norm_mul]
      have hsub := norm_finset_prod_sub_one_le (Ico N (N + d)) (fun n ↦ f n z)
        (fun n ↦ C * r ^ n) (fun n ↦ by positivity) (fun n ↦ hf_bound n z hz)
      have hsum_ico : (∑ i ∈ Ico N (N + d), C * r ^ i) ≤ C * r ^ M / (1 - r) := by
        have hgeom : (∑ i ∈ Ico N (N + d), C * r ^ i) ≤ C * r ^ N / (1 - r) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          have hrew : (∑ k ∈ range d, C * r ^ (N + k)) = (C * r ^ N) * ∑ k ∈ range d, r ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_add]; ring
          rw [hrew, div_eq_mul_inv, ← tsum_geometric_of_lt_one hr_pos.le hr_lt]
          exact mul_le_mul_of_nonneg_left
            ((summable_geometric_of_lt_one hr_pos.le hr_lt).sum_le_tsum (range d)
              (fun k _ ↦ pow_nonneg hr_pos.le k)) (by positivity)
        have hrpow : r ^ N ≤ r ^ M := pow_le_pow_of_le_one hr_pos.le hr_lt.le hMN
        exact hgeom.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow (by positivity)) (by linarith))
      exact (mul_le_mul (hP_bound N z hz) (hsub.trans (by linarith [Real.exp_le_exp.mpr hsum_ico]))
        (norm_nonneg _) (by positivity))
    have hlim_P : Tendsto (fun K : ℕ ↦ ‖P K z - P N z‖) atTop (𝓝 ‖Pinf z - P N z‖) :=
      (continuous_norm.tendsto _).comp ((hmult z).hasProd.tendsto_prod_nat.sub tendsto_const_nhds)
    have hle_M : ‖Pinf z - P N z‖ ≤ tail M :=
      le_of_tendsto hlim_P (eventually_atTop.mpr ⟨N, hN_le⟩)
    linarith [norm_sub_rev (P N z) (Pinf z), hM M le_rfl]
  have hPinf_diff : DifferentiableOn ℂ Pinf (Metric.ball (0 : ℂ) R) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N ↦ (hP_diff N).differentiableOn) Metric.isOpen_ball
  have hpref_diff : Differentiable ℂ (fun z : ℂ ↦
      -Complex.I * Complex.exp (Real.pi * Complex.I * z) *
        Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4)) := by fun_prop
  exact (hpref_diff.differentiableOn.mul hPinf_diff).congr fun z _ ↦ jacobiThetaOne_def z τ

/-- Global complex analyticity of $z \mapsto \theta_1(z, \tau)$ on $\mathbb{C}$
for every $\tau \in \mathbb{H}$. -/
theorem analyticOnNhd_jacobiThetaOne (τ : ℍ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ jacobiThetaOne z τ) Set.univ :=
  (differentiable_jacobiThetaOne τ).differentiableOn.analyticOnNhd isOpen_univ

end Papers.arxiv_2209_01131
