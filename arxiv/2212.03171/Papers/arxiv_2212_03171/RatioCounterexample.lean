module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André Pedroso Kowacs, "Exponential Taylor Series", arXiv:2212.03171 (v1),
https://arxiv.org/abs/2212.03171. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_03171.Operators
public import Papers.arxiv_2212_03171.RatioTest
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Counterexample to the `limsup` Ratio-Test Radius and Non-Vacuity Witnesses (`arXiv:2212.03171v1`)

This module constructs the smooth $1$-periodic counterexample `ratioCounterexample` demonstrating
that the $\lambda$-exponential Taylor series can fail to converge inside the disk determined by
$\limsup_{j \to \infty} \frac{j \, \|D^{\lambda,(j)} a(x_0)\|}{\|D^{\lambda,(j+1)} a(x_0)\|}$,
thereby establishing the necessity of the $\liminf$ ratio radius `expTaylorRatioRadius` in
`Papers/arxiv-2212.03171/RatioTest.lean`. It also provides non-degenerate $1$-periodic $C^\infty$
witnesses for both branches ($r \le 2$ and $r > 2$) of the periodic ratio-test theorem
`summable_expTaylorTerm_two_pi_I_div`.

## Main declarations

- `ratioCounterexample`, `ratioCounterexample_def`, `contDiff_ratioCounterexample`,
  `periodic_ratioCounterexample`: the smooth $1$-periodic function
  $a(x) = \frac{e^{2\pi i x}}{1 + 4(e^{2\pi i x} - 1)^2}$.
- `iterExpDeriv_ratioCounterexample_zero`, `iterExpDeriv_ratioCounterexample_zero_ne_zero`,
  `limsup_ratio_ratioCounterexample_real`, `limsup_ratio_ratioCounterexample_ennreal`,
  `expTaylorRatioRadius_ratioCounterexample_zero`: exact coefficient evaluation
  $D^{2\pi i,(j)} a(0) = j! (-4)^{\lfloor j/2 \rfloor}$, showing $\limsup = 1$ while
  $\liminf = 1/4$.
- `not_summable_expTaylorTerm_ratioCounterexample`,
  `not_exists_tendsto_expTaylorPoly_ratioCounterexample`,
  `exists_contDiff_limsup_ratio_gt_divergent`: divergence at $x = 1/8$ despite
  $|e^{2\pi i (1/8)} - 1| < 1$ and $|1/8 - 0| < \frac{\arcsin(1/2)}{\pi}$.
- `exists_ratioRadius_le_two_witness`, `exists_ratioRadius_gt_two_witness`: non-vacuity
  witnesses for the $r \le 2$ and $r > 2$ regimes of `summable_expTaylorTerm_two_pi_I_div`.
-/

namespace Papers.arxiv_2212_03171

public section

open Filter Finset Function Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

/-! ### 1. Smooth $1$-periodic counterexample to the `limsup` ratio-test formulation -/

section Counterexample

private lemma ofReal_norm_eq_coe_nnnorm (z : ℂ) :
    ENNReal.ofReal ‖z‖ = (‖z‖₊ : ENNReal) := by
  rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

private lemma norm_expTaylorTerm (lam : ℂ) (a : ℝ → ℂ) (x₀ x : ℝ) (j : ℕ) :
    ‖expTaylorTerm lam a x₀ x j‖ =
      (1 / (j.factorial : ℝ)) * ‖iterExpDeriv lam j a x₀‖ *
        ‖Complex.exp (lam * (x - x₀)) - 1‖ ^ j := by
  rw [expTaylorTerm_def, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_pow]

/-- Concrete $1$-periodic smooth function
$a(x) = \frac{e^{2\pi i x}}{1 + 4(e^{2\pi i x} - 1)^2}$ whose $2\pi i$-exponential Taylor series at
$x_0 = 0$ has reciprocal-ratio $\limsup$ equal to $1$, ratio radius $\liminf$ equal to $1/4$, and
diverges at $x = 1/8$. -/
@[expose] def ratioCounterexample (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x) /
    (1 + 4 * (Complex.exp (2 * Real.pi * Complex.I * x) - 1) ^ 2)

/-- Defining formula for `ratioCounterexample`. -/
theorem ratioCounterexample_def (x : ℝ) :
    ratioCounterexample x =
      Complex.exp (2 * Real.pi * Complex.I * x) /
        (1 + 4 * (Complex.exp (2 * Real.pi * Complex.I * x) - 1) ^ 2) := rfl

private lemma one_sub_two_I_mul_exp_sub_one_ne_zero (x : ℝ) :
    1 - (2 * Complex.I) * (Complex.exp (2 * Real.pi * Complex.I * x) - 1) ≠ 0 := by
  intro h
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
  have hz_norm : ‖z‖ = 1 := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simpa [z, harg] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)
  have hz_eq : 2 * z = 2 - Complex.I := by
    have hI := congrArg (Complex.I * ·) h
    have hsimp : Complex.I * (1 - 2 * Complex.I * (z - 1)) = 2 * z - (2 - Complex.I) := by
      calc Complex.I * (1 - 2 * Complex.I * (z - 1))
          = Complex.I - 2 * Complex.I ^ 2 * (z - 1) := by ring
        _ = 2 * z - (2 - Complex.I) := by rw [Complex.I_sq]; ring
    rw [mul_zero, hsimp] at hI
    exact sub_eq_zero.mp hI
  have hsq1 : Complex.normSq (2 * z) = 4 := by
    rw [map_mul, Complex.normSq_eq_norm_sq z, hz_norm]; norm_num [Complex.normSq_apply]
  have hsq2 : Complex.normSq (2 - Complex.I) = 5 := by norm_num [Complex.normSq_apply]
  rw [hz_eq, hsq2] at hsq1; norm_num at hsq1

private lemma one_add_two_I_mul_exp_sub_one_ne_zero (x : ℝ) :
    1 - (-2 * Complex.I) * (Complex.exp (2 * Real.pi * Complex.I * x) - 1) ≠ 0 := by
  intro h
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
  have hz_norm : ‖z‖ = 1 := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simpa [z, harg] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)
  have hz_eq : 2 * z = 2 + Complex.I := by
    have hI := congrArg (Complex.I * ·) h
    have hsimp : Complex.I * (1 - (-2 * Complex.I) * (z - 1)) = (2 + Complex.I) - 2 * z := by
      calc Complex.I * (1 - (-2 * Complex.I) * (z - 1))
          = Complex.I + 2 * Complex.I ^ 2 * (z - 1) := by ring
        _ = (2 + Complex.I) - 2 * z := by rw [Complex.I_sq]; ring
    rw [mul_zero, hsimp] at hI
    exact (sub_eq_zero.mp hI).symm
  have hsq1 : Complex.normSq (2 * z) = 4 := by
    rw [map_mul, Complex.normSq_eq_norm_sq z, hz_norm]; norm_num [Complex.normSq_apply]
  have hsq2 : Complex.normSq (2 + Complex.I) = 5 := by norm_num [Complex.normSq_apply]
  rw [hz_eq, hsq2] at hsq1; norm_num at hsq1

private lemma ratioCounterexample_denom_ne_zero (x : ℝ) :
    1 + 4 * (Complex.exp (2 * Real.pi * Complex.I * x) - 1) ^ 2 ≠ 0 := by
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * x) - 1
  have hfac : 1 + 4 * w ^ 2 = (1 - (2 * Complex.I) * w) * (1 - (-2 * Complex.I) * w) := by
    calc 1 + 4 * w ^ 2 = 1 - 4 * Complex.I ^ 2 * w ^ 2 := by rw [Complex.I_sq]; ring
      _ = (1 - (2 * Complex.I) * w) * (1 - (-2 * Complex.I) * w) := by ring
  rw [hfac]
  exact mul_ne_zero (one_sub_two_I_mul_exp_sub_one_ne_zero x)
    (one_add_two_I_mul_exp_sub_one_ne_zero x)

private lemma contDiff_exp_const_mul_ofReal (α : ℂ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ Complex.exp (α * x)) :=
  ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff)

private lemma contDiff_inv_one_sub_mul_exp_sub_one {lam c : ℂ}
    (hc : ∀ x : ℝ, 1 - c * (Complex.exp (lam * x) - 1) ≠ 0) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (1 - c * (Complex.exp (lam * x) - 1))⁻¹) :=
  (contDiff_const.sub (contDiff_const.mul
    ((contDiff_exp_const_mul_ofReal lam).sub contDiff_const))).inv hc

/-- `ratioCounterexample` is globally $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_ratioCounterexample : ContDiff ℝ ∞ ratioCounterexample := by
  have hexp : ContDiff ℝ ∞ (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * x)) :=
    contDiff_exp_const_mul_ofReal (2 * Real.pi * Complex.I)
  have hden : ContDiff ℝ ∞
      (fun x : ℝ ↦ 1 + 4 * (Complex.exp (2 * Real.pi * Complex.I * x) - 1) ^ 2) :=
    contDiff_const.add (contDiff_const.mul ((hexp.sub contDiff_const).pow 2))
  have hfn : ratioCounterexample =
      fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * x) *
        (1 + 4 * (Complex.exp (2 * Real.pi * Complex.I * x) - 1) ^ 2)⁻¹ := by
    ext x; rw [ratioCounterexample_def, div_eq_mul_inv]
  rw [hfn]
  exact hexp.mul (hden.inv ratioCounterexample_denom_ne_zero)

/-- `ratioCounterexample` is $1$-periodic on $\mathbb{R}$. -/
theorem periodic_ratioCounterexample : Function.Periodic ratioCounterexample 1 := by
  intro x
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((x + 1 : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * x) := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((x + 1 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * x + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [ratioCounterexample_def, hexp]

private lemma deriv_exp_const_mul_ofReal (α : ℂ) (x : ℝ) :
    deriv (fun t : ℝ ↦ Complex.exp (α * t)) x = α * Complex.exp (α * x) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ α * (t : ℂ)) (α * (1 : ℝ)) x :=
    ((hasDerivAt_id x).ofReal_comp).const_mul α
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (α * t))
      (Complex.exp (α * x) * (α * (1 : ℝ))) x :=
    (Complex.hasDerivAt_exp (α * x)).comp x hlin
  rw [hexp.deriv]
  simp [mul_comm]

private lemma iterExpDeriv_inv_one_sub_mul_exp_sub_one {lam : ℂ} (hlam : lam ≠ 0) (c : ℂ)
    (hc : ∀ t : ℝ, 1 - c * (Complex.exp (lam * t) - 1) ≠ 0) (j : ℕ) (x : ℝ) :
    iterExpDeriv lam j (fun t : ℝ ↦ (1 - c * (Complex.exp (lam * t) - 1))⁻¹) x =
      (j.factorial : ℂ) * c ^ j * Complex.exp ((j : ℂ) * lam * x) *
        (1 - c * (Complex.exp (lam * x) - 1))⁻¹ ^ (j + 1) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    let q : ℝ → ℂ := fun t ↦ 1 - c * (Complex.exp (lam * t) - 1)
    let ej : ℝ → ℂ := fun t ↦ Complex.exp ((j : ℂ) * lam * t)
    have hfun : iterExpDeriv lam j (fun t ↦ (q t)⁻¹) =
        fun t ↦ ((j.factorial : ℂ) * c ^ j) * (ej t * (q t)⁻¹ ^ (j + 1)) := by
      ext t; rw [ih t]; dsimp only [ej, q]; ring
    have he_diff : DifferentiableAt ℝ (fun t : ℝ ↦ Complex.exp (lam * t)) x :=
      (contDiff_exp_const_mul_ofReal lam).differentiable (by simp) x
    have hej_diff : DifferentiableAt ℝ ej x :=
      (contDiff_exp_const_mul_ofReal ((j : ℂ) * lam)).differentiable (by simp) x
    have hq_diff : DifferentiableAt ℝ q x :=
      (differentiableAt_const (1 : ℂ)).sub ((he_diff.sub_const 1).const_mul c)
    have hq_inv_diff : DifferentiableAt ℝ (fun t ↦ (q t)⁻¹) x := hq_diff.inv (hc x)
    have hq_pow_diff : DifferentiableAt ℝ (fun t ↦ (q t)⁻¹ ^ (j + 1)) x :=
      hq_inv_diff.pow (j + 1)
    have hderiv_q : deriv q x = -(c * (lam * Complex.exp (lam * x))) := by
      dsimp only [q]
      rw [deriv_const_sub, deriv_const_mul_field, deriv_sub_const, deriv_exp_const_mul_ofReal]
    have hderiv_q_pow : deriv (fun t ↦ (q t)⁻¹ ^ (j + 1)) x =
        ((j + 1 : ℕ) : ℂ) * (q x)⁻¹ ^ j * (-deriv q x / (q x) ^ 2) := by
      rw [deriv_fun_pow hq_inv_diff (j + 1), Nat.add_sub_cancel, deriv_fun_inv'' hq_diff (hc x)]
    have hderiv_all :
        deriv (fun t ↦ ((j.factorial : ℂ) * c ^ j) * (ej t * (q t)⁻¹ ^ (j + 1))) x =
          ((j.factorial : ℂ) * c ^ j) *
            (deriv ej x * (q x)⁻¹ ^ (j + 1) + ej x * deriv (fun t ↦ (q t)⁻¹ ^ (j + 1)) x) := by
      rw [deriv_const_mul_field, deriv_fun_mul hej_diff hq_pow_diff]
    have hexp_succ : Complex.exp (((j + 1 : ℕ) : ℂ) * lam * x) =
        ej x * Complex.exp (lam * x) := by
      dsimp only [ej]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    change iterExpDeriv lam (j + 1) (fun t ↦ (q t)⁻¹) x =
      ((j + 1).factorial : ℂ) * c ^ (j + 1) *
        Complex.exp (((j + 1 : ℕ) : ℂ) * lam * x) * (q x)⁻¹ ^ (j + 2)
    rw [iterExpDeriv_succ_apply, hfun, hderiv_all, deriv_exp_const_mul_ofReal,
      hderiv_q_pow, hderiv_q, hexp_succ, Nat.factorial_succ, pow_succ]
    simp_rw [inv_pow, inv_eq_one_div]
    have hqx : q x ≠ 0 := hc x
    have hqxj : q x ^ j ≠ 0 := pow_ne_zero j hqx
    dsimp only [ej]
    push_cast; field_simp [hlam, hqx, hqxj]; ring

private lemma ratioCounterexample_eq_partial_fractions (x : ℝ) :
    ratioCounterexample x =
      ((1 - Complex.I / 2) / 2) *
          (1 - (2 * Complex.I) * (Complex.exp (2 * Real.pi * Complex.I * x) - 1))⁻¹ +
        ((1 + Complex.I / 2) / 2) *
          (1 - (-2 * Complex.I) * (Complex.exp (2 * Real.pi * Complex.I * x) - 1))⁻¹ := by
  rw [ratioCounterexample_def]
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
  set w : ℂ := z - 1
  have hwz : z = 1 + w := by simp [w]
  have h1 : 1 - (2 * Complex.I) * w ≠ 0 := one_sub_two_I_mul_exp_sub_one_ne_zero x
  have h2 : 1 - (-2 * Complex.I) * w ≠ 0 := one_add_two_I_mul_exp_sub_one_ne_zero x
  have hden : 1 + 4 * w ^ 2 = (1 - (2 * Complex.I) * w) * (1 - (-2 * Complex.I) * w) := by
    calc 1 + 4 * w ^ 2 = 1 - 4 * Complex.I ^ 2 * w ^ 2 := by rw [Complex.I_sq]; ring
      _ = (1 - (2 * Complex.I) * w) * (1 - (-2 * Complex.I) * w) := by ring
  rw [hwz, hden, ← div_eq_mul_inv ((1 - Complex.I / 2) / 2),
    ← div_eq_mul_inv ((1 + Complex.I / 2) / 2), div_add_div _ _ h1 h2,
    div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1 h2)]
  congr 1
  calc 1 + w = 1 - Complex.I ^ 2 * w := by rw [Complex.I_sq]; ring
    _ = (1 - Complex.I / 2) / 2 * (1 - (-2 * Complex.I) * w) +
          (1 - (2 * Complex.I) * w) * ((1 + Complex.I / 2) / 2) := by ring

/-- Exact closed-form evaluation of $D^{2\pi i,(j)} a(0)$ for `a = ratioCounterexample`:
$D^{2\pi i,(j)} a(0) = j! \, (-4)^{\lfloor j / 2 \rfloor}$ for every $j \in \mathbb{N}$. -/
theorem iterExpDeriv_ratioCounterexample_zero (j : ℕ) :
    iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0 =
      (j.factorial : ℂ) * (-4 : ℂ) ^ (j / 2) := by
  let lam : ℂ := 2 * Real.pi * Complex.I
  have hlam : lam ≠ 0 := by simp [lam, Real.pi_ne_zero, Complex.I_ne_zero]
  let A : ℂ := (1 - Complex.I / 2) / 2
  let B : ℂ := (1 + Complex.I / 2) / 2
  have hdecomp : ratioCounterexample =
      (fun x : ℝ ↦ A * (1 - (2 * Complex.I) * (Complex.exp (lam * x) - 1))⁻¹) +
        (fun x : ℝ ↦ B * (1 - (-2 * Complex.I) * (Complex.exp (lam * x) - 1))⁻¹) :=
    funext ratioCounterexample_eq_partial_fractions
  have hcd₁ : ContDiff ℝ ∞
      (fun x : ℝ ↦ A * (1 - (2 * Complex.I) * (Complex.exp (lam * x) - 1))⁻¹) :=
    contDiff_const.mul (contDiff_inv_one_sub_mul_exp_sub_one one_sub_two_I_mul_exp_sub_one_ne_zero)
  have hcd₂ : ContDiff ℝ ∞
      (fun x : ℝ ↦ B * (1 - (-2 * Complex.I) * (Complex.exp (lam * x) - 1))⁻¹) :=
    contDiff_const.mul (contDiff_inv_one_sub_mul_exp_sub_one one_add_two_I_mul_exp_sub_one_ne_zero)
  rw [hdecomp, iterExpDeriv_add_of_contDiff_infty lam j hcd₁ hcd₂ 0,
    iterExpDeriv_const_mul, iterExpDeriv_const_mul,
    iterExpDeriv_inv_one_sub_mul_exp_sub_one hlam (2 * Complex.I)
      one_sub_two_I_mul_exp_sub_one_ne_zero j 0,
    iterExpDeriv_inv_one_sub_mul_exp_sub_one hlam (-2 * Complex.I)
      one_add_two_I_mul_exp_sub_one_ne_zero j 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, sub_zero, inv_one,
    one_pow, mul_one]
  have hcomb : A * (2 * Complex.I) ^ j + B * (-2 * Complex.I) ^ j = (-4 : ℂ) ^ (j / 2) := by
    have hsq1 : (2 * Complex.I) ^ 2 = (-4 : ℂ) := by
      calc (2 * Complex.I) ^ 2 = 4 * Complex.I ^ 2 := by ring
        _ = -4 := by rw [Complex.I_sq]; ring
    have hsq2 : (-2 * Complex.I) ^ 2 = (-4 : ℂ) := by
      calc (-2 * Complex.I) ^ 2 = 4 * Complex.I ^ 2 := by ring
        _ = -4 := by rw [Complex.I_sq]; ring
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · rw [show (2 * m) / 2 = m by omega, pow_mul, pow_mul, hsq1, hsq2]; dsimp only [A, B]; ring
    · rw [show (2 * m + 1) / 2 = m by omega, pow_succ, pow_succ, pow_mul, pow_mul, hsq1, hsq2]
      dsimp only [A, B]
      calc (1 - Complex.I / 2) / 2 * ((-4 : ℂ) ^ m * (2 * Complex.I)) +
            (1 + Complex.I / 2) / 2 * ((-4 : ℂ) ^ m * (-2 * Complex.I))
          = (-4 : ℂ) ^ m * (-Complex.I ^ 2) := by ring
        _ = (-4 : ℂ) ^ m := by rw [Complex.I_sq]; ring
  calc A * ((j.factorial : ℂ) * (2 * Complex.I) ^ j) +
        B * ((j.factorial : ℂ) * (-2 * Complex.I) ^ j)
      = (j.factorial : ℂ) * (A * (2 * Complex.I) ^ j + B * (-2 * Complex.I) ^ j) := by ring
    _ = (j.factorial : ℂ) * (-4 : ℂ) ^ (j / 2) := by rw [hcomb]

/-- Every exponential Taylor coefficient derivative $D^{2\pi i,(j)} a(0)$ of
`ratioCounterexample` at $x_0 = 0$ is nonzero. -/
theorem iterExpDeriv_ratioCounterexample_zero_ne_zero (j : ℕ) :
    iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0 ≠ 0 := by
  rw [iterExpDeriv_ratioCounterexample_zero]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)) (pow_ne_zero _ (by norm_num))

private lemma norm_iterExpDeriv_ratioCounterexample_zero (j : ℕ) :
    ‖iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0‖ =
      (j.factorial : ℝ) * (4 : ℝ) ^ (j / 2) := by
  rw [iterExpDeriv_ratioCounterexample_zero, norm_mul, Complex.norm_natCast, norm_pow,
    show ‖(-4 : ℂ)‖ = (4 : ℝ) by norm_num]

private lemma ratio_ratioCounterexample_even (m : ℕ) :
    ((2 * m : ℕ) : ℝ) *
        ‖iterExpDeriv (2 * Real.pi * Complex.I) (2 * m) ratioCounterexample 0‖ /
        ‖iterExpDeriv (2 * Real.pi * Complex.I) (2 * m + 1) ratioCounterexample 0‖ =
      ((2 * m : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
  rw [norm_iterExpDeriv_ratioCounterexample_zero, norm_iterExpDeriv_ratioCounterexample_zero,
    show (2 * m) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega, Nat.factorial_succ]
  have hfac : (((2 * m).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hm1 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hfac, hpow, hm1]

private lemma ratio_ratioCounterexample_odd (m : ℕ) :
    ((2 * m + 1 : ℕ) : ℝ) *
        ‖iterExpDeriv (2 * Real.pi * Complex.I) (2 * m + 1) ratioCounterexample 0‖ /
        ‖iterExpDeriv (2 * Real.pi * Complex.I) (2 * m + 2) ratioCounterexample 0‖ =
      ((2 * m + 1 : ℕ) : ℝ) / (4 * ((2 * m + 2 : ℕ) : ℝ)) := by
  rw [norm_iterExpDeriv_ratioCounterexample_zero, norm_iterExpDeriv_ratioCounterexample_zero]
  have hfac_succ : (2 * m + 2).factorial = (2 * m + 2) * (2 * m + 1).factorial :=
    Nat.factorial_succ (2 * m + 1)
  rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 2) / 2 = m + 1 by omega,
    hfac_succ, pow_succ]
  have hfac : (((2 * m + 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hm2 : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hfac, hpow, hm2]

private lemma ratio_ratioCounterexample_bounds (j : ℕ) :
    (1 / 4 : ℝ) * ((j : ℝ) / ((j : ℝ) + 1)) ≤
        (j : ℝ) * ‖iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0‖ /
          ‖iterExpDeriv (2 * Real.pi * Complex.I) (j + 1) ratioCounterexample 0‖ ∧
      (j : ℝ) * ‖iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0‖ /
          ‖iterExpDeriv (2 * Real.pi * Complex.I) (j + 1) ratioCounterexample 0‖ ≤ 1 := by
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · rw [ratio_ratioCounterexample_even m]
    have hnonneg : 0 ≤ (2 * (m : ℝ)) / (2 * (m : ℝ) + 1) := by positivity
    refine ⟨by push_cast; linarith, ?_⟩
    rw [div_le_one (by positivity)]; push_cast; linarith
  · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, ratio_ratioCounterexample_odd m]
    refine ⟨le_of_eq ?_, ?_⟩
    · have hm2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      push_cast; field_simp [hm2]; ring
    · rw [div_le_one (by positivity)]; push_cast; linarith

private lemma ratio_ratioCounterexample_ennreal_eq_ofReal (j : ℕ) :
    (((j : ENNReal) *
        (‖iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0‖₊ : ENNReal)) /
        (‖iterExpDeriv (2 * Real.pi * Complex.I) (j + 1) ratioCounterexample 0‖₊ : ENNReal)) =
      ENNReal.ofReal
        ((j : ℝ) * ‖iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0‖ /
          ‖iterExpDeriv (2 * Real.pi * Complex.I) (j + 1) ratioCounterexample 0‖) := by
  have hpos : 0 < ‖iterExpDeriv (2 * Real.pi * Complex.I) (j + 1) ratioCounterexample 0‖ :=
    norm_pos_iff.mpr (iterExpDeriv_ratioCounterexample_zero_ne_zero (j + 1))
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_mul (Nat.cast_nonneg j),
    ENNReal.ofReal_natCast, ofReal_norm_eq_coe_nnnorm, ofReal_norm_eq_coe_nnnorm]

private lemma exists_gt_ratio_ratioCounterexample {y : ℝ} (hy : y < 1) (N : ℕ) :
    ∃ j ≥ N,
      y < (j : ℝ) * ‖iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0‖ /
        ‖iterExpDeriv (2 * Real.pi * Complex.I) (j + 1) ratioCounterexample 0‖ := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy
  obtain ⟨m, hm⟩ := exists_nat_gt (max (y / (1 - y)) (N : ℝ))
  have hmN : N ≤ 2 * m := by
    have h2 : N ≤ m := Nat.cast_le.mp (lt_of_le_of_lt (le_max_right _ _) hm).le
    omega
  refine ⟨2 * m, hmN, ?_⟩
  have hmul : y < (m : ℝ) * (1 - y) :=
    (div_lt_iff₀ h1y).mp (lt_of_le_of_lt (le_max_left _ _) hm)
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [ratio_ratioCounterexample_even m, lt_div_iff₀ (by positivity)]
  push_cast; nlinarith

/-- In $\mathbb{R}$, the reciprocal ratio sequence
$j \, \|D^{2\pi i,(j)} a(0)\| / \|D^{2\pi i,(j+1)} a(0)\|$ for `ratioCounterexample` has
$\limsup = 1$. -/
theorem limsup_ratio_ratioCounterexample_real :
    Filter.limsup
        (fun j : ℕ ↦
          (j : ℝ) * ‖iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0‖ /
            ‖iterExpDeriv (2 * Real.pi * Complex.I) (j + 1) ratioCounterexample 0‖)
        atTop = 1 := by
  let u : ℕ → ℝ := fun j ↦
    (j : ℝ) * ‖iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0‖ /
      ‖iterExpDeriv (2 * Real.pi * Complex.I) (j + 1) ratioCounterexample 0‖
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨1, eventually_map.mpr (Filter.Eventually.of_forall fun j ↦
      (ratio_ratioCounterexample_bounds j).2)⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun j ↦ by positivity)⟩
  have hcobdd_le : IsCoboundedUnder (· ≤ ·) atTop u := hbdd_ge.isCobounded_flip
  apply le_antisymm
  · exact limsup_le_of_le hcobdd_le
      (Filter.Eventually.of_forall fun j ↦ (ratio_ratioCounterexample_bounds j).2)
  · rw [le_limsup_iff hcobdd_le hbdd_le]
    intro y hy; rw [frequently_atTop]; exact exists_gt_ratio_ratioCounterexample hy

/-- In $\mathbb{R}_{\ge 0}^\infty$, the reciprocal ratio sequence for `ratioCounterexample` at
$x_0 = 0$ has $\limsup = 1$. -/
theorem limsup_ratio_ratioCounterexample_ennreal :
    Filter.limsup
        (fun j : ℕ ↦
          ((j : ENNReal) *
              (‖iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0‖₊ : ENNReal)) /
            (‖iterExpDeriv (2 * Real.pi * Complex.I) (j + 1) ratioCounterexample 0‖₊ : ENNReal))
        atTop = 1 := by
  let u : ℕ → ℝ := fun j ↦
    (j : ℝ) * ‖iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0‖ /
      ‖iterExpDeriv (2 * Real.pi * Complex.I) (j + 1) ratioCounterexample 0‖
  let uE : ℕ → ENNReal := fun j ↦
    ((j : ENNReal) *
        (‖iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0‖₊ : ENNReal)) /
      (‖iterExpDeriv (2 * Real.pi * Complex.I) (j + 1) ratioCounterexample 0‖₊ : ENNReal)
  have huE_eq : ∀ j, uE j = ENNReal.ofReal (u j) := ratio_ratioCounterexample_ennreal_eq_ofReal
  change Filter.limsup uE atTop = 1
  apply le_antisymm
  · refine limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun j ↦ ?_)
    rw [huE_eq j, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ratio_ratioCounterexample_bounds j).2
  · rw [le_limsup_iff]
    intro y hy
    have hy_top : y ≠ ⊤ := (lt_of_lt_of_le hy le_top).ne
    have hy_real : y.toReal < 1 := by
      simpa using ENNReal.toReal_strict_mono (by simp : (1 : ENNReal) ≠ ⊤) hy
    rw [frequently_atTop]; intro N
    obtain ⟨j, hjN, hu_gt⟩ := exists_gt_ratio_ratioCounterexample hy_real N
    refine ⟨j, hjN, ?_⟩
    have hu_pos : 0 < u j := lt_of_le_of_lt ENNReal.toReal_nonneg hu_gt
    rw [huE_eq j, ← ENNReal.ofReal_toReal hy_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hu_pos).mpr hu_gt

/-- The actual ratio-test radius `expTaylorRatioRadius` of `ratioCounterexample` at $x_0 = 0$ with
$\lambda = 2\pi i$ equals $1/4$. -/
theorem expTaylorRatioRadius_ratioCounterexample_zero :
    expTaylorRatioRadius (2 * Real.pi * Complex.I) ratioCounterexample 0 = 1 / 4 := by
  rw [expTaylorRatioRadius_def]
  let u : ℕ → ℝ := fun j ↦
    (j : ℝ) * ‖iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0‖ /
      ‖iterExpDeriv (2 * Real.pi * Complex.I) (j + 1) ratioCounterexample 0‖
  let uE : ℕ → ENNReal := fun j ↦
    ((j : ENNReal) *
        (‖iterExpDeriv (2 * Real.pi * Complex.I) j ratioCounterexample 0‖₊ : ENNReal)) /
      (‖iterExpDeriv (2 * Real.pi * Complex.I) (j + 1) ratioCounterexample 0‖₊ : ENNReal)
  have huE_eq : ∀ j, uE j = ENNReal.ofReal (u j) := ratio_ratioCounterexample_ennreal_eq_ofReal
  have hquarter : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  change Filter.liminf uE atTop = 1 / 4
  apply le_antisymm
  · rw [liminf_le_iff]; intro y hy; rw [frequently_atTop]; intro N
    refine ⟨2 * N + 1, by omega, ?_⟩
    have hu_odd : u (2 * N + 1) = ((2 * N + 1 : ℕ) : ℝ) / (4 * ((2 * N + 2 : ℕ) : ℝ)) := by
      change ((2 * N + 1 : ℕ) : ℝ) *
          ‖iterExpDeriv (2 * Real.pi * Complex.I) (2 * N + 1) ratioCounterexample 0‖ /
          ‖iterExpDeriv (2 * Real.pi * Complex.I) ((2 * N + 1) + 1) ratioCounterexample 0‖ = _
      rw [show (2 * N + 1) + 1 = 2 * N + 2 by omega]; exact ratio_ratioCounterexample_odd N
    have hodd_lt : u (2 * N + 1) < 1 / 4 := by
      rw [hu_odd, div_lt_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith
    have henn_lt : uE (2 * N + 1) < 1 / 4 := by
      rw [huE_eq (2 * N + 1), hquarter]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hodd_lt
    exact lt_trans henn_lt hy
  · rw [le_liminf_iff]; intro y hy
    have hy_top : y ≠ ⊤ := (lt_of_lt_of_le hy (by simp)).ne
    have hy_real : y.toReal < 1 / 4 := by
      have h1 := ENNReal.toReal_strict_mono (by simp : (1 / 4 : ENNReal) ≠ ⊤) hy
      rwa [hquarter, ENNReal.toReal_ofReal (by norm_num)] at h1
    rw [eventually_atTop]
    have hgap : 0 < 1 - 4 * y.toReal := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((4 * y.toReal) / (1 - 4 * y.toReal))
    refine ⟨N, fun j hj ↦ ?_⟩
    have hj_gt : (4 * y.toReal) / (1 - 4 * y.toReal) < (j : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr hj)
    have hmul : 4 * y.toReal < (j : ℝ) * (1 - 4 * y.toReal) := (div_lt_iff₀ hgap).mp hj_gt
    have hlow : y.toReal < (1 / 4 : ℝ) * ((j : ℝ) / ((j : ℝ) + 1)) := by
      rw [mul_div_assoc', lt_div_iff₀ (by positivity)]; linarith
    have hu_gt : y.toReal < u j := lt_of_lt_of_le hlow (ratio_ratioCounterexample_bounds j).1
    have hu_pos : 0 < u j := lt_of_le_of_lt ENNReal.toReal_nonneg hu_gt
    rw [huE_eq j, ← ENNReal.ofReal_toReal hy_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hu_pos).mpr hu_gt

private lemma norm_exp_pi_div_four_I_sub_one_bounds :
    (1 / 2 : ℝ) < ‖Complex.exp ((2 * Real.pi * Complex.I) * ((1 / 8 : ℝ) - (0 : ℝ))) - 1‖ ∧
      ‖Complex.exp ((2 * Real.pi * Complex.I) * ((1 / 8 : ℝ) - (0 : ℝ))) - 1‖ < 1 := by
  set w : ℂ := Complex.exp ((2 * Real.pi * Complex.I) * ((1 / 8 : ℝ) - (0 : ℝ))) - 1
  have harg : (2 * (Real.pi : ℂ) * Complex.I) * (((1 / 8 : ℝ) : ℂ) - 0) =
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hw_eq : w = ((Real.cos (Real.pi / 4) - 1 : ℝ) : ℂ) +
      ((Real.sin (Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
    change Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (((1 / 8 : ℝ) : ℂ) - ((0 : ℝ) : ℂ))) -
        1 = _
    rw [Complex.ofReal_zero, harg, Complex.exp_mul_I]; push_cast; ring
  have hre : w.re = Real.sqrt 2 / 2 - 1 := by rw [hw_eq]; simp [Real.cos_pi_div_four]
  have him : w.im = Real.sqrt 2 / 2 := by rw [hw_eq]; simp [Real.sin_pi_div_four]
  have hsq2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnormSq : ‖w‖ ^ 2 = 2 - Real.sqrt 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  refine ⟨?_, ?_⟩
  · have hgt : (1 / 2 : ℝ) ^ 2 < ‖w‖ ^ 2 := by linarith
    nlinarith [norm_nonneg w]
  · have hlt : ‖w‖ ^ 2 < 1 ^ 2 := by linarith
    nlinarith [norm_nonneg w]

/-- At $x = 1/8$ and $x_0 = 0$ with $\lambda = 2\pi i$, $|e^{\lambda(x - x_0)} - 1| < 1$ (the
`limsup` threshold for `ratioCounterexample`). -/
theorem norm_exp_sub_one_ratioCounterexample_lt_one :
    ‖Complex.exp ((2 * Real.pi * Complex.I) * ((1 / 8 : ℝ) - (0 : ℝ))) - 1‖ < 1 :=
  norm_exp_pi_div_four_I_sub_one_bounds.2

/-- At $x = 1/8$, $x_0 = 0$, and $T = 1$, $|x - x_0| < \frac{T \arcsin(1 / 2)}{\pi} = \frac{1}{6}$.
-/
theorem abs_one_div_eight_sub_zero_lt_arcsin :
    |(1 / 8 : ℝ) - 0| < 1 * Real.arcsin (1 / 2) / Real.pi := by
  have harcsin : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [harcsin, one_mul, div_div, mul_comm (6 : ℝ) Real.pi, ← div_div, div_self Real.pi_ne_zero]
  norm_num

private lemma not_tendsto_expTaylorTerm_ratioCounterexample :
    ¬ Tendsto (expTaylorTerm (2 * Real.pi * Complex.I) ratioCounterexample 0 (1 / 8))
        atTop (𝓝 0) := by
  intro htend
  let lam : ℂ := 2 * Real.pi * Complex.I
  let w : ℂ := Complex.exp (lam * ((1 / 8 : ℝ) - 0)) - 1
  have hw_gt : (1 / 2 : ℝ) < ‖w‖ := by simpa [lam, w] using norm_exp_pi_div_four_I_sub_one_bounds.1
  have h4w : 1 ≤ 4 * ‖w‖ ^ 2 := by nlinarith
  have hnorm_even : ∀ m : ℕ, 1 ≤ ‖expTaylorTerm lam ratioCounterexample 0 (1 / 8) (2 * m)‖ := by
    intro m
    rw [norm_expTaylorTerm, norm_iterExpDeriv_ratioCounterexample_zero,
      show (2 * m) / 2 = m by omega]
    have hfac : (((2 * m).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsimp :
        1 / ((2 * m).factorial : ℝ) * (((2 * m).factorial : ℝ) * (4 : ℝ) ^ m) * ‖w‖ ^ (2 * m) =
          (4 * ‖w‖ ^ 2) ^ m := by
      have hc : 1 / ((2 * m).factorial : ℝ) * (((2 * m).factorial : ℝ) * (4 : ℝ) ^ m) =
          (4 : ℝ) ^ m := by field_simp [hfac]
      rw [hc, pow_mul, ← mul_pow]
    change 1 ≤ 1 / ((2 * m).factorial : ℝ) *
        (((2 * m).factorial : ℝ) * (4 : ℝ) ^ m) * ‖w‖ ^ (2 * m)
    rw [hsimp]; exact one_le_pow₀ h4w
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp (by simpa using htend.norm : Tendsto
      (fun j ↦ ‖expTaylorTerm lam ratioCounterexample 0 (1 / 8) j‖) atTop (𝓝 0))).2 1 zero_lt_one)
  linarith [hnorm_even N, hN (2 * N) (by omega)]

/-- The $2\pi i$-exponential Taylor series of `ratioCounterexample` centered at $x_0 = 0$ is not
summable at $x = 1/8$. -/
theorem not_summable_expTaylorTerm_ratioCounterexample :
    ¬ Summable (expTaylorTerm (2 * Real.pi * Complex.I) ratioCounterexample 0 (1 / 8)) :=
  fun hs ↦ not_tendsto_expTaylorTerm_ratioCounterexample hs.tendsto_atTop_zero

/-- The partial sums `expTaylorPoly (2 * Real.pi * Complex.I) N ratioCounterexample 0 (1 / 8)` do
not converge to any limit in $\mathbb{C}$ as $N \to \infty$. -/
theorem not_exists_tendsto_expTaylorPoly_ratioCounterexample :
    ¬ ∃ L : ℂ,
      Tendsto
        (fun N ↦ expTaylorPoly (2 * Real.pi * Complex.I) N ratioCounterexample 0 (1 / 8))
        atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hdiff := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  simp only [Function.comp_apply, expTaylorPoly_succ, add_sub_cancel_left, sub_self] at hdiff
  exact not_tendsto_expTaylorTerm_ratioCounterexample hdiff

/-- There exists a $T$-periodic $C^\infty$ function $a : \mathbb{R} \to \mathbb{C}$ ($T = 1$,
$\lambda = \frac{2\pi i}{T} \neq 0$) with $D^{\lambda,(j)} a(x_0) \neq 0$ for all $j \in \mathbb{N}$
such that the reciprocal-ratio $\limsup$ equals $1$ (in both $\mathbb{R}$ and
$\mathbb{R}_{\ge 0}^\infty$), the actual ratio radius `expTaylorRatioRadius` equals $1/4$, and at
$x = 1/8$ both $\|e^{\lambda(x - x_0)} - 1\| < 1$ and $|x - x_0| < \frac{T \arcsin(1/2)}{\pi}$ hold
while the $\lambda$-exponential Taylor series diverges both unconditionally and in partial sums. -/
theorem exists_contDiff_limsup_ratio_gt_divergent :
    ∃ (a : ℝ → ℂ) (T : ℝ) (x₀ x : ℝ),
      let lam : ℂ := 2 * Real.pi * Complex.I / T
      0 < T ∧
      lam ≠ 0 ∧
      ContDiff ℝ ∞ a ∧
      Function.Periodic a T ∧
      (∀ j : ℕ, iterExpDeriv lam j a x₀ ≠ 0) ∧
      Filter.limsup
        (fun j : ℕ ↦
          (j : ℝ) * ‖iterExpDeriv lam j a x₀‖ / ‖iterExpDeriv lam (j + 1) a x₀‖)
        atTop = 1 ∧
      Filter.limsup
        (fun j : ℕ ↦
          ((j : ENNReal) * (‖iterExpDeriv lam j a x₀‖₊ : ENNReal)) /
            (‖iterExpDeriv lam (j + 1) a x₀‖₊ : ENNReal))
        atTop = 1 ∧
      expTaylorRatioRadius lam a x₀ = 1 / 4 ∧
      ‖Complex.exp (lam * (x - x₀)) - 1‖ < 1 ∧
      |x - x₀| < T * Real.arcsin (1 / 2) / Real.pi ∧
      ¬ Summable (expTaylorTerm lam a x₀ x) ∧
      ¬ ∃ L : ℂ, Tendsto (fun N ↦ expTaylorPoly lam N a x₀ x) atTop (𝓝 L) := by
  refine ⟨ratioCounterexample, 1, 0, 1 / 8, zero_lt_one, ?_⟩
  have hlam : (2 * Real.pi * Complex.I / ((1 : ℝ) : ℂ)) = 2 * Real.pi * Complex.I := by simp
  simp only [hlam]
  exact ⟨by simp [Real.pi_ne_zero, Complex.I_ne_zero], contDiff_ratioCounterexample,
    periodic_ratioCounterexample, iterExpDeriv_ratioCounterexample_zero_ne_zero,
    limsup_ratio_ratioCounterexample_real, limsup_ratio_ratioCounterexample_ennreal,
    expTaylorRatioRadius_ratioCounterexample_zero, norm_exp_sub_one_ratioCounterexample_lt_one,
    abs_one_div_eight_sub_zero_lt_arcsin, not_summable_expTaylorTerm_ratioCounterexample,
    not_exists_tendsto_expTaylorPoly_ratioCounterexample⟩

end Counterexample

/-! ### 2. Non-vacuity witnesses for both branches of `summable_expTaylorTerm_two_pi_I_div` -/

section NonVacuityWitnesses

/-- Non-vacuity witness for the $r \le 2$ branch of `summable_expTaylorTerm_two_pi_I_div`:
`ratioCounterexample` is $1$-periodic and $C^\infty$ with $r = 1/4 \le 2$ at $x_0 = 0$, and at
$x = \frac{\arcsin(1/8)}{2\pi} \neq 0$ both $|x - x_0| < \frac{T \arcsin(r / 2)}{\pi}$ and
summability hold. -/
theorem exists_ratioRadius_le_two_witness :
    ∃ (a : ℝ → ℂ) (T x₀ x : ℝ),
      0 < T ∧
      x ≠ x₀ ∧
      ContDiff ℝ ∞ a ∧
      Function.Periodic a T ∧
      expTaylorRatioRadius (2 * Real.pi * Complex.I / T) a x₀ ≤ 2 ∧
      |x - x₀| <
        T * Real.arcsin ((expTaylorRatioRadius (2 * Real.pi * Complex.I / T) a x₀).toReal / 2) /
          Real.pi ∧
      Summable (expTaylorTerm (2 * Real.pi * Complex.I / T) a x₀ x) := by
  have harcsin_pos : 0 < Real.arcsin (1 / 8) := by
    rw [← Real.arcsin_zero]
    exact Real.arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num)
  have hx_pos : 0 < Real.arcsin (1 / 8) / (2 * Real.pi) := div_pos harcsin_pos (by positivity)
  refine ⟨ratioCounterexample, 1, 0, Real.arcsin (1 / 8) / (2 * Real.pi), zero_lt_one,
    hx_pos.ne', contDiff_ratioCounterexample, periodic_ratioCounterexample, ?_⟩
  have hlam : (2 * Real.pi * Complex.I / ((1 : ℝ) : ℂ)) = 2 * Real.pi * Complex.I := by simp
  have hr : expTaylorRatioRadius (2 * Real.pi * Complex.I / ((1 : ℝ) : ℂ))
      ratioCounterexample 0 = 1 / 4 := by
    simpa [hlam] using expTaylorRatioRadius_ratioCounterexample_zero
  have hr_le : expTaylorRatioRadius (2 * Real.pi * Complex.I / ((1 : ℝ) : ℂ))
      ratioCounterexample 0 ≤ 2 := by
    rw [hr, ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num
  have hr_toReal :
      (expTaylorRatioRadius (2 * Real.pi * Complex.I / ((1 : ℝ) : ℂ))
        ratioCounterexample 0).toReal / 2 = 1 / 8 := by
    rw [hr, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]; norm_num
  have hx : |Real.arcsin (1 / 8) / (2 * Real.pi) - 0| <
      1 * Real.arcsin
        ((expTaylorRatioRadius (2 * Real.pi * Complex.I / ((1 : ℝ) : ℂ))
          ratioCounterexample 0).toReal / 2) / Real.pi := by
    rw [hr_toReal, sub_zero, abs_of_pos hx_pos, one_mul, lt_div_iff₀ Real.pi_pos]
    have hhalf : Real.arcsin (1 / 8) / (2 * Real.pi) * Real.pi = Real.arcsin (1 / 8) / 2 := by
      field_simp [Real.pi_ne_zero]
    linarith
  refine ⟨hr_le, hx, summable_expTaylorTerm_two_pi_I_div ratioCounterexample zero_lt_one 0 _ ?_⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_le h]
  exact hx

private lemma one_sub_quarter_mul_exp_sub_one_ne_zero (x : ℝ) :
    1 - (1 / 4 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * x) - 1) ≠ 0 := by
  intro h
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * x) - 1
  have hw_eq : w = 4 := by
    have h1 : 1 = (1 / 4 : ℂ) * w := sub_eq_zero.mp h
    calc w = 4 * ((1 / 4 : ℂ) * w) := by ring
      _ = 4 * 1 := by rw [← h1]
      _ = 4 := by ring
  have hz_norm : ‖Complex.exp (2 * Real.pi * Complex.I * x)‖ = 1 := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simpa [harg] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)
  have hw_le : ‖w‖ ≤ 2 := by
    calc ‖w‖ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * x)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hz_norm, norm_one]; norm_num
  rw [hw_eq] at hw_le; norm_num at hw_le

/-- Non-vacuity witness for the $r > 2$ branch of `summable_expTaylorTerm_two_pi_I_div`:
$a(x) = \left(1 - \frac{1}{4}(e^{2\pi i x} - 1)\right)^{-1}$ is a non-constant $1$-periodic
$C^\infty$ function with `expTaylorRatioRadius` equal to $4 > 2$ at $x_0 = 0$, so its
$2\pi i$-exponential Taylor series is summable for every $x \in \mathbb{R}$. -/
theorem exists_ratioRadius_gt_two_witness :
    ∃ (a : ℝ → ℂ) (T x₀ : ℝ),
      0 < T ∧
      (∃ x : ℝ, a x ≠ a x₀) ∧
      ContDiff ℝ ∞ a ∧
      Function.Periodic a T ∧
      (∀ j : ℕ, iterExpDeriv (2 * Real.pi * Complex.I / T) j a x₀ ≠ 0) ∧
      2 < expTaylorRatioRadius (2 * Real.pi * Complex.I / T) a x₀ ∧
      ∀ x : ℝ, Summable (expTaylorTerm (2 * Real.pi * Complex.I / T) a x₀ x) := by
  let a : ℝ → ℂ := fun x ↦ (1 - (1 / 4 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * x) - 1))⁻¹
  let lam : ℂ := 2 * Real.pi * Complex.I
  have hlam : (2 * Real.pi * Complex.I / ((1 : ℝ) : ℂ)) = lam := by simp [lam]
  have hlam_ne : lam ≠ 0 := by simp [lam, Real.pi_ne_zero, Complex.I_ne_zero]
  have hcd : ContDiff ℝ ∞ a :=
    contDiff_inv_one_sub_mul_exp_sub_one one_sub_quarter_mul_exp_sub_one_ne_zero
  have hper : Function.Periodic a 1 := by
    intro x
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((x + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * x) := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((x + 1 : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * x + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [a, hexp]
  have hnonconst : ∃ x : ℝ, a x ≠ a 0 := by
    refine ⟨1 / 2, ?_⟩
    have hexp_half : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    simp only [a, hexp_half, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self,
      sub_zero, inv_one]
    norm_num
  have hderiv : ∀ j : ℕ, iterExpDeriv lam j a 0 = (j.factorial : ℂ) * (1 / 4 : ℂ) ^ j := by
    intro j
    rw [iterExpDeriv_inv_one_sub_mul_exp_sub_one hlam_ne (1 / 4)
      one_sub_quarter_mul_exp_sub_one_ne_zero j 0]
    simp
  have hderiv_ne : ∀ j : ℕ, iterExpDeriv lam j a 0 ≠ 0 := fun j ↦ by
    rw [hderiv j]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)) (pow_ne_zero _ (by norm_num))
  have hratio_real : ∀ j : ℕ,
      (j : ℝ) * ‖iterExpDeriv lam j a 0‖ / ‖iterExpDeriv lam (j + 1) a 0‖ =
        4 * ((j : ℝ) / ((j : ℝ) + 1)) := by
    intro j
    rw [hderiv j, hderiv (j + 1), norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      norm_pow, norm_pow, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num,
      Nat.factorial_succ, pow_succ]
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hpow : (1 / 4 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hfac, hpow, hj1]
  have hradius : expTaylorRatioRadius lam a 0 = 4 := by
    rw [expTaylorRatioRadius_def]
    let uE : ℕ → ENNReal := fun j ↦
      ((j : ENNReal) * (‖iterExpDeriv lam j a 0‖₊ : ENNReal)) /
        (‖iterExpDeriv lam (j + 1) a 0‖₊ : ENNReal)
    have huE_eq : ∀ j, uE j = ENNReal.ofReal (4 * ((j : ℝ) / ((j : ℝ) + 1))) := by
      intro j
      have hpos : 0 < ‖iterExpDeriv lam (j + 1) a 0‖ := norm_pos_iff.mpr (hderiv_ne (j + 1))
      rw [← hratio_real j, ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_mul (Nat.cast_nonneg j),
        ENNReal.ofReal_natCast, ofReal_norm_eq_coe_nnnorm, ofReal_norm_eq_coe_nnnorm]
    have hfour : (4 : ENNReal) = ENNReal.ofReal 4 := by simp
    change Filter.liminf uE atTop = 4
    apply le_antisymm
    · refine le_trans liminf_le_limsup (limsup_le_of_le (by isBoundedDefault)
        (Filter.Eventually.of_forall fun j ↦ ?_))
      rw [huE_eq j, hfour]
      apply ENNReal.ofReal_le_ofReal
      have hj_le : (j : ℝ) / ((j : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    · rw [le_liminf_iff]; intro y hy
      have hy_top : y ≠ ⊤ := (lt_of_lt_of_le hy (by simp)).ne
      have hy_real : y.toReal < 4 := by
        have h1 := ENNReal.toReal_strict_mono (by simp : (4 : ENNReal) ≠ ⊤) hy
        rwa [hfour, ENNReal.toReal_ofReal (by norm_num)] at h1
      rw [eventually_atTop]
      have hgap : 0 < 4 - y.toReal := by linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (y.toReal / (4 - y.toReal))
      refine ⟨N, fun j hj ↦ ?_⟩
      have hj_gt : y.toReal / (4 - y.toReal) < (j : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hj)
      have hmul : y.toReal < (j : ℝ) * (4 - y.toReal) := (div_lt_iff₀ hgap).mp hj_gt
      have hu_gt : y.toReal < 4 * ((j : ℝ) / ((j : ℝ) + 1)) := by
        rw [mul_div_assoc', lt_div_iff₀ (by positivity)]; linarith
      have hu_pos : 0 < 4 * ((j : ℝ) / ((j : ℝ) + 1)) := lt_of_le_of_lt ENNReal.toReal_nonneg hu_gt
      rw [huE_eq j, ← ENNReal.ofReal_toReal hy_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hu_pos).mpr hu_gt
  have hgt_two : 2 < expTaylorRatioRadius (2 * Real.pi * Complex.I / ((1 : ℝ) : ℂ)) a 0 := by
    rw [hlam, hradius]; norm_num
  refine ⟨a, 1, 0, zero_lt_one, hnonconst, hcd, hper, ?_, hgt_two, fun x ↦ ?_⟩
  · simpa [hlam] using hderiv_ne
  · have hs := summable_expTaylorTerm_two_pi_I_div a zero_lt_one 0 x
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt_two)] at hs
    exact hs trivial

end NonVacuityWitnesses

end

end

end Papers.arxiv_2212_03171
