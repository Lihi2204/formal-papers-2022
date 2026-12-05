module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Functionals with extrema
   at reproducing kernels", arXiv:2203.12349, https://arxiv.org/abs/2203.12349, DOI:
   https://doi.org/10.1007/s00039-022-00608-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.Binomial

import PaperLib.NumberTheory.SelbergDelange.DivisorPower
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Generalized Binomial Weights, Zeta-Power Divisor Coefficients, and the Bohr Lift

This module formalizes the analytic-number-theoretic and harmonic-analytic infrastructure of
Section 5 of Kulikov, *Functionals with extrema at reproducing kernels* (`arXiv:2203.12349`),
connecting Dirichlet polynomials and their mean-value Hardy norms $\|f\|_{\mathcal{H}^p}$ on the
imaginary axis to the finite-dimensional polydisc Hardy spaces `PolydiscHardy p d`:

1. **Generalized binomial weights $c_\alpha(n) = \binom{n + \alpha - 1}{n}$ and radial Beta
   integrals**: `genBinom`, positivity and monotonicity bounds, the negative binomial power series
   $\sum_{n=0}^\infty c_\alpha(n) x^n = (1 - x)^{-\alpha}$ on $|x| < 1$
   (`hasSum_genBinom_mul_pow`), and the weighted radial Beta integral
   $\int_0^1 2(\alpha - 1) r^{2n+1} (1 - r^2)^{\alpha - 2}\,dr = c_\alpha(n)^{-1}$ for $\alpha > 1$
   (`integral_rpow_mul_one_sub_rpow_eq_inv_genBinom`).
2. **Multiplicative zeta-power divisor coefficients $d_\alpha(n)$**:
   `divisorCoeff`, prime-power and coprime multiplicativity laws, absolute summability on $s > 1$,
   and the generating Dirichlet series identity
   $\sum_{n=1}^\infty d_\alpha(n) n^{-s} = \zeta(s)^\alpha$ (`tsum_divisorCoeff_div_rpow`,
   `ofReal_tsum_divisorCoeff_div_rpow_eq_riemannZeta_cpow`).
3. **Dirichlet polynomials, mean-value Hardy norm $\|f\|_{\mathcal{H}^p}$, and Bohr--Kronecker
   ergodic correspondence**: `dirichletPoly`, `dirichletMeanIntegral`, `HasDirichletHardyNormPow`,
   `dirichletHardyNorm`, non-vacuity and non-tautology witnesses, poly-radial $L^p$ monotonicity
   for entire functions and the torus boundary norm identity for multivariate polynomials
   (`norm_polydiscPolyHardy_rpow`), the prime-exponent Bohr lift (`primesUpTo`, `primeExpVector`,
   `bohrPoly`, `bohrHardy`), $\mathbb{Z}$-linear independence of logarithms of distinct primes
   (`eq_zero_of_sum_intCast_mul_log_prime_eq_zero`), and Kronecker's mean ergodic theorem
   identifying $\|f\|_{\mathcal{H}^p}$ with the polydisc Hardy norm of its Bohr lift
   (`hasDirichletHardyNormPow_dirichletPoly`, `dirichletHardyNorm_dirichletPoly_eq_norm_bohrHardy`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2203.12349»`:

- `genBinom`, `genBinom_zero`, `genBinom_one`, `genBinom_succ`, `genBinom_one_left`,
  `genBinom_natCast`, `genBinom_pos`, `one_le_genBinom`, `summable_genBinom_mul_pow`,
  `hasSum_genBinom_mul_pow`, `tsum_genBinom_mul_pow`, `integrableOn_rpow_mul_one_sub_rpow`,
  `integral_rpow_mul_one_sub_rpow_eq_inv_genBinom`
- `divisorCoeff`, `divisorCoeff_zero`, `divisorCoeff_one`, `divisorCoeff_pos`,
  `divisorCoeff_prime_pow`, `divisorCoeff_mul_of_coprime`, `divisorCoeff_one_left`,
  `summable_divisorCoeff_div_rpow`, `tsum_divisorCoeff_div_rpow`,
  `ofReal_tsum_divisorCoeff_div_rpow_eq_riemannZeta_cpow`
- `dirichletPoly`, `dirichletMeanIntegral`, `HasDirichletHardyNormPow`, `dirichletHardyNorm`,
  `dirichletHardyNorm_eq_of_hasDirichletHardyNormPow`, `hasDirichletHardyNormPow_dirichletPoly_one`,
  `not_hasDirichletHardyNormPow_id_two`
- `polydiscPoly`, `polydiscPolyHardy`, `norm_polydiscPolyHardy_rpow`, `numPrimesUpTo`,
  `primesUpTo`, `primeExpVector`, `injOn_primeExpVector`, `divisorCoeff_eq_prod_primeExpVector`,
  `bohrPoly`, `bohrHardy`, `norm_bohrHardy_rpow`
- `eq_zero_of_sum_intCast_mul_log_prime_eq_zero`, `bohrFlow`, `dirichletPoly_mul_I_eq_bohrPoly`,
  `hasDirichletHardyNormPow_dirichletPoly`, `dirichletHardyNorm_dirichletPoly_eq_norm_bohrHardy`

## Source correspondence

- `main.tex` (`arXiv:2203.12349`), Section 5:
  - Line 419 (generalized binomial weights $c_\alpha(n) = \binom{n + \alpha - 1}{n}$ and weighted
    radial Bergman moment $c_\alpha(n)^{-1}$): `genBinom`, `genBinom_zero`, `genBinom_one`,
    `genBinom_succ`, `genBinom_one_left`, `genBinom_natCast`, `genBinom_pos`, `one_le_genBinom`,
    `hasSum_genBinom_mul_pow`, `integral_rpow_mul_one_sub_rpow_eq_inv_genBinom`.
  - Lines 426--431 (polydisc polynomials, boundary Hardy norm, and $c_{2/p}(0) = 1$ stabilization):
    `polydiscPoly`, `polydiscPolyHardy`, `norm_polydiscPolyHardy_rpow`, `primesUpTo`,
    `primeExpVector`, `injOn_primeExpVector`, `divisorCoeff_eq_prod_primeExpVector`, `bohrPoly`,
    `bohrHardy`, `norm_bohrHardy_rpow`.
  - Lines 432--437 (Dirichlet polynomials, zeta-power divisor coefficients $d_\alpha(n)$,
    mean-value Hardy norm $\|f\|_{\mathcal{H}^p}$, and Bohr correspondence): `divisorCoeff`,
    `summable_divisorCoeff_div_rpow`, `tsum_divisorCoeff_div_rpow`,
    `ofReal_tsum_divisorCoeff_div_rpow_eq_riemannZeta_cpow`, `dirichletPoly`,
    `dirichletMeanIntegral`, `HasDirichletHardyNormPow`, `dirichletHardyNorm`,
    `eq_zero_of_sum_intCast_mul_log_prime_eq_zero`, `hasDirichletHardyNormPow_dirichletPoly`,
    `dirichletHardyNorm_dirichletPoly_eq_norm_bohrHardy`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter Finset InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2203_12349

/-! ### 1. Generalized Binomial Weights $c_\alpha(n)$ and Radial Beta Integral -/

/-- Generalized binomial weight $c_\alpha(n) = \binom{n + \alpha - 1}{n} =
\prod_{j=0}^{n-1} \frac{\alpha + j}{j + 1}$. -/
def genBinom (α : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (α + (j : ℝ)) / ((j : ℝ) + 1)

theorem genBinom_def (α : ℝ) (n : ℕ) :
    genBinom α n = ∏ j ∈ Finset.range n, (α + (j : ℝ)) / ((j : ℝ) + 1) := rfl

@[simp, grind =] theorem genBinom_zero (α : ℝ) : genBinom α 0 = 1 := by simp [genBinom_def]

@[simp] theorem genBinom_one (α : ℝ) : genBinom α 1 = α := by simp [genBinom_def]

/-- Step recurrence $c_\alpha(n + 1) = c_\alpha(n) \frac{\alpha + n}{n + 1}$. -/
theorem genBinom_succ (α : ℝ) (n : ℕ) :
    genBinom α (n + 1) = genBinom α n * ((α + (n : ℝ)) / ((n : ℝ) + 1)) := by
  rw [genBinom_def, Finset.prod_range_succ, ← genBinom_def]

/-- Absorption identity $(n + 1) c_\alpha(n + 1) = (\alpha + n) c_\alpha(n)$. -/
theorem mul_genBinom_succ (α : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * genBinom α (n + 1) = (α + (n : ℝ)) * genBinom α n := by
  rw [genBinom_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]

@[simp] theorem genBinom_one_left (n : ℕ) : genBinom 1 n = 1 := by
  induction n with
  | zero => exact genBinom_zero 1
  | succ n ih =>
    rw [genBinom_succ, ih, one_mul, add_comm (1 : ℝ) (n : ℝ),
      div_self (by positivity : (n : ℝ) + 1 ≠ 0)]

/-- At any positive integer parameter $k \ge 1$, $c_k(n) = \binom{n + k - 1}{n}$. -/
theorem genBinom_natCast {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    genBinom (k : ℝ) n = (Nat.choose (n + k - 1) n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show n + (m + 1) - 1 = n + m by omega]
  induction n with
  | zero => simp
  | succ n ih =>
    apply mul_left_cancel₀ (show ((n : ℝ) + 1) ≠ 0 by positivity)
    rw [mul_genBinom_succ, ih]
    have hchoose := Nat.add_one_mul_choose_eq (n + m) n
    have hidx : n + m + 1 = n + 1 + m := by omega
    rw [hidx] at hchoose
    have hcast : (((n + 1 + m : ℕ) : ℝ) * (Nat.choose (n + m) n : ℝ)) =
        ((Nat.choose (n + 1 + m) (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by exact_mod_cast hchoose
    push_cast at hcast ⊢
    linarith

/-- Positivity of $c_\alpha(n)$ for $\alpha > 0$ and all $n \in \mathbb{N}$. -/
theorem genBinom_pos {α : ℝ} (hα : 0 < α) (n : ℕ) : 0 < genBinom α n := by
  rw [genBinom_def]; exact Finset.prod_pos fun _ _ ↦ by positivity

/-- Lower bound $1 \le c_\alpha(n)$ whenever $1 \le \alpha$. -/
theorem one_le_genBinom {α : ℝ} (hα : 1 ≤ α) (n : ℕ) : 1 ≤ genBinom α n := by
  induction n with
  | zero => exact (genBinom_zero α).ge
  | succ n ih =>
    rw [genBinom_succ]
    have hfac : 1 ≤ (α + (n : ℝ)) / ((n : ℝ) + 1) := (one_le_div (by positivity)).mpr (by linarith)
    nlinarith

/-- Relationship between `genBinom α n` and `Ring.multichoose α n`. -/
theorem genBinom_eq_multichoose (α : ℝ) (n : ℕ) :
    genBinom α n = Ring.multichoose α n := by
  have hpoch : (n.factorial : ℝ) * genBinom α n = (ascPochhammer ℝ n).eval α := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : ((n + 1).factorial : ℝ) * genBinom α (n + 1) =
          (n.factorial : ℝ) * (((n : ℝ) + 1) * genBinom α (n + 1)) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hstep, mul_genBinom_succ, ascPochhammer_succ_right, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, ← ih]; ring
  have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer α n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hmc
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero) (hpoch.trans hmc.symm)

/-- Exact unconditional summability domain of $\sum_{n=0}^\infty c_\alpha(n) x^n$ for
$\alpha > 0$. -/
theorem summable_genBinom_mul_pow_iff {α x : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ ↦ genBinom α n * x ^ n) ↔ |x| < 1 := by
  simp_rw [genBinom_eq_multichoose]
  simpa [Real.norm_eq_abs] using
    (TauCeti.summable_multichoose_mul_geometric_iff_norm_lt_one (𝕂 := ℝ) (q := x) hα)

/-- Summability of $\sum_{n=0}^\infty c_\alpha(n) x^n$ on $|x| < 1$ for $\alpha > 0$. -/
theorem summable_genBinom_mul_pow {α x : ℝ} (hα : 0 < α) (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ genBinom α n * x ^ n) :=
  (summable_genBinom_mul_pow_iff hα).mpr hx

/-- Negative-binomial power series expansion $\sum_{n=0}^\infty c_\alpha(n) x^n = (1 - x)^{-\alpha}$
for $\alpha > 0$ and $|x| < 1$. -/
theorem hasSum_genBinom_mul_pow {α x : ℝ} (hα : 0 < α) (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ genBinom α n * x ^ n) ((1 - x) ^ (-α)) := by
  have hsum := (summable_genBinom_mul_pow hα hx).hasSum
  have hmc : HasSum (fun n : ℕ ↦ genBinom α n * x ^ n) (1 / (1 - x) ^ α) := by
    simp_rw [genBinom_eq_multichoose]
    exact TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one hx
  have h1x : 0 ≤ 1 - x := by linarith [(abs_lt.mp hx).2]
  rw [Real.rpow_neg h1x, inv_eq_one_div]
  rwa [hsum.unique hmc] at hsum

/-- `tsum` form of $\sum_{n=0}^\infty c_\alpha(n) x^n = (1 - x)^{-\alpha}$ for $\alpha > 0$ and
$|x| < 1$. -/
theorem tsum_genBinom_mul_pow {α x : ℝ} (hα : 0 < α) (hx : |x| < 1) :
    (∑' n : ℕ, genBinom α n * x ^ n) = (1 - x) ^ (-α) :=
  (hasSum_genBinom_mul_pow hα hx).tsum_eq

private lemma hasDerivAt_one_sub_sq_rpow {β r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ β) (-2 * β * r * (1 - r ^ 2) ^ (β - 1)) r := by
  have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hd_inner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_sub 1
  convert hd_inner.rpow_const (Or.inl hpos.ne') using 1; ring

/-- Integrability of the weighted radial Bergman density
$r \mapsto 2(\alpha - 1) r^{2n+1} (1 - r^2)^{\alpha - 2}$ on $(0, 1)$ for $\alpha > 1$. -/
theorem integrableOn_rpow_mul_one_sub_rpow {α : ℝ} (hα : 1 < α) (n : ℕ) :
    IntegrableOn (fun r : ℝ ↦ 2 * (α - 1) * r ^ (2 * n + 1) * (1 - r ^ 2) ^ (α - 2))
      (Set.Ioo (0 : ℝ) 1) := by
  let w : ℕ → ℝ → ℝ := fun m r ↦ 2 * (α - 1) * r ^ (2 * m + 1) * (1 - r ^ 2) ^ (α - 2)
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hcont0 : ContinuousOn (fun r : ℝ ↦ -((1 - r ^ 2) ^ (α - 1))) (Set.Icc 0 1) :=
    ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
      fun _ _ ↦ Or.inr hα1.le).neg
  have hder0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -((1 - x ^ 2) ^ (α - 1))) (w 0 r) r := fun r hr ↦ by
    refine (hasDerivAt_one_sub_sq_rpow (β := α - 1) hr).neg.congr_deriv ?_
    dsimp [w]; rw [show α - 1 - 1 = α - 2 by ring, pow_one]; ring
  have hpos0 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w 0 r := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    have h1r : 0 < (1 - r ^ 2) ^ (α - 2) := Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _
    dsimp [w]; positivity
  have hint0 : IntegrableOn (w 0) (Set.Ioo 0 1) := by
    have hioc := intervalIntegral.integrableOn_deriv_of_nonneg hcont0 hder0 hpos0
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo] at hioc
  refine hint0.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ((continuous_const.mul (continuous_pow (2 * n + 1))).continuousOn).mul ?_
    exact ((continuous_const.sub (continuous_pow 2)).continuousOn).rpow_const fun r hr ↦
      Or.inl (by dsimp; nlinarith [hr.1, hr.2])
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 < r := hr.1
    have h1r : 0 < (1 - r ^ 2) ^ (α - 2) := Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _
    have hwn_nn : 0 ≤ w n r := by dsimp [w]; positivity
    rw [Real.norm_of_nonneg hwn_nn]
    dsimp [w]
    have hrpow : r ^ (2 * n + 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr.1.le hr.2.le (by omega)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by positivity)) h1r.le

/-- Radial Beta integral identity for $\alpha > 1$ and $n \in \mathbb{N}$:
$\int_0^1 2(\alpha - 1) r^{2n+1} (1 - r^2)^{\alpha - 2}\,dr = c_\alpha(n)^{-1}$. -/
theorem integral_rpow_mul_one_sub_rpow_eq_inv_genBinom {α : ℝ} (hα : 1 < α) (n : ℕ) :
    (∫ r in Set.Ioo (0 : ℝ) 1, 2 * (α - 1) * r ^ (2 * n + 1) * (1 - r ^ 2) ^ (α - 2)) =
      (genBinom α n)⁻¹ := by
  let w : ℕ → ℝ → ℝ := fun m r ↦ 2 * (α - 1) * r ^ (2 * m + 1) * (1 - r ^ 2) ^ (α - 2)
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hw_int : ∀ m : ℕ, IntervalIntegrable (w m) volume 0 1 := fun m ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_rpow_mul_one_sub_rpow hα m)
  have hrew : ∀ m : ℕ, (∫ r in Set.Ioo (0 : ℝ) 1, w m r) = ∫ r in (0 : ℝ)..1, w m r := fun m ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  change (∫ r in Set.Ioo (0 : ℝ) 1, w n r) = (genBinom α n)⁻¹
  simp_rw [hrew]
  induction n with
  | zero =>
    let F₀ : ℝ → ℝ := fun r ↦ -((1 - r ^ 2) ^ (α - 1))
    have hcont : ContinuousOn F₀ (Set.Icc 0 1) :=
      ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
        fun _ _ ↦ Or.inr hα1.le).neg
    have hder : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F₀ (w 0 r) r := fun r hr ↦ by
      refine (hasDerivAt_one_sub_sq_rpow (β := α - 1) hr).neg.congr_deriv ?_
      dsimp [w]; rw [show α - 1 - 1 = α - 2 by ring, pow_one]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hder (hw_int 0)]
    simp [F₀, Real.zero_rpow hα1.ne']
  | succ n ih =>
    let H : ℝ → ℝ := fun r ↦ (α - 1) * r ^ (2 * n + 2) * (1 - r ^ 2) ^ (α - 1)
    have hcontH : ContinuousOn H (Set.Icc 0 1) :=
      ((continuous_const.mul (continuous_pow (2 * n + 2))).continuousOn).mul
        ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun _ _ ↦ Or.inr hα1.le)
    have hderH : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt H (((n : ℝ) + 1) * w n r - (α + (n : ℝ)) * w (n + 1) r) r := fun r hr ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ (α - 1) * x ^ (2 * n + 2))
          ((α - 1) * ((2 * n + 2 : ℕ) * r ^ (2 * n + 1))) r := by
        simpa using (hasDerivAt_pow (2 * n + 2) r).const_mul (α - 1)
      refine (hd1.mul (hasDerivAt_one_sub_sq_rpow (β := α - 1) hr)).congr_deriv ?_
      have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hsplit : (1 - r ^ 2) ^ (α - 1) = (1 - r ^ 2) * (1 - r ^ 2) ^ (α - 2) := by
        rw [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add h1r, Real.rpow_one]
      have hpow : r ^ (2 * (n + 1) + 1) = r ^ (2 * n + 1) * r ^ 2 := by
        rw [← pow_add]; congr 1
      have hpow2 : r ^ (2 * n + 2) = r ^ (2 * n + 1) * r := pow_succ r (2 * n + 1)
      dsimp [w]; rw [hsplit, show α - 1 - 1 = α - 2 by ring, hpow, hpow2]; push_cast; ring
    have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcontH hderH
      (((hw_int n).const_mul _).sub ((hw_int (n + 1)).const_mul _))
    rw [show H 1 = 0 by simp [H, Real.zero_rpow hα1.ne'], show H 0 = 0 by simp [H], sub_self,
      intervalIntegral.integral_sub ((hw_int n).const_mul _) ((hw_int (n + 1)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih] at hev
    have hrel : (α + (n : ℝ)) * (∫ r in (0 : ℝ)..1, w (n + 1) r) =
        ((n : ℝ) + 1) * (genBinom α n)⁻¹ := by linarith
    have hgb : genBinom α n ≠ 0 := (genBinom_pos (zero_lt_one.trans hα) n).ne'
    have hgb1 : genBinom α (n + 1) ≠ 0 := (genBinom_pos (zero_lt_one.trans hα) (n + 1)).ne'
    apply mul_left_cancel₀ (mul_ne_zero (show ((n : ℝ) + 1) ≠ 0 by positivity) hgb1)
    calc
      ((n : ℝ) + 1) * genBinom α (n + 1) * ∫ r in (0 : ℝ)..1, w (n + 1) r
        = genBinom α n * ((α + (n : ℝ)) * ∫ r in (0 : ℝ)..1, w (n + 1) r) := by
          rw [mul_genBinom_succ]; ring
      _ = genBinom α n * (((n : ℝ) + 1) * (genBinom α n)⁻¹) := by rw [hrel]
      _ = ((n : ℝ) + 1) * (genBinom α (n + 1) * (genBinom α (n + 1))⁻¹) := by
          rw [mul_inv_cancel₀ hgb1]; field_simp [hgb]
      _ = ((n : ℝ) + 1) * genBinom α (n + 1) * (genBinom α (n + 1))⁻¹ := by ring

/-! ### 2. Multiplicative Zeta-Power Divisor Coefficients $d_\alpha(n)$ -/

/-- Multiplicative zeta-power divisor coefficient $d_\alpha(n) =
\prod_{p \mid n} c_\alpha(v_p(n))$ for $n \ge 1$ (normalized to $0$ at $n = 0$). -/
def divisorCoeff (α : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, genBinom α (n.factorization p)

theorem divisorCoeff_def (α : ℝ) (n : ℕ) :
    divisorCoeff α n =
      if n = 0 then 0 else ∏ p ∈ n.primeFactors, genBinom α (n.factorization p) := rfl

private lemma divisorCoeff_eq_divisorPow (α : ℝ) (n : ℕ) :
    divisorCoeff α n = ArithmeticFunction.divisorPow α n := by
  rw [divisorCoeff_def, ArithmeticFunction.divisorPow_def]
  split_ifs
  · rfl
  · exact Finset.prod_congr rfl fun _ _ ↦ genBinom_eq_multichoose α _

@[simp, grind =] theorem divisorCoeff_zero (α : ℝ) : divisorCoeff α 0 = 0 := rfl

@[simp, grind =] theorem divisorCoeff_one (α : ℝ) : divisorCoeff α 1 = 1 := by
  simp [divisorCoeff_def]

/-- Explicit prime-factor product formula for `divisorCoeff α n` when `n ≠ 0`. -/
theorem divisorCoeff_apply_of_ne_zero (α : ℝ) {n : ℕ} (hn : n ≠ 0) :
    divisorCoeff α n = ∏ p ∈ n.primeFactors, genBinom α (n.factorization p) :=
  ite_eq_right hn

/-- Positivity of $d_\alpha(n)$ for $\alpha > 0$ and $n \ne 0$. -/
theorem divisorCoeff_pos {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : n ≠ 0) :
    0 < divisorCoeff α n := by
  rw [divisorCoeff_apply_of_ne_zero α hn]
  exact Finset.prod_pos fun _ _ ↦ genBinom_pos hα _

/-- At any prime power $p^k$, $d_\alpha(p^k) = c_\alpha(k)$. -/
@[simp] theorem divisorCoeff_prime_pow (α : ℝ) {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    divisorCoeff α (p ^ k) = genBinom α k := by
  rw [divisorCoeff_eq_divisorPow, ArithmeticFunction.divisorPow_prime_pow α hp k,
    genBinom_eq_multichoose]

/-- Coprime multiplicativity $d_\alpha(m n) = d_\alpha(m) d_\alpha(n)$ for $\gcd(m, n) = 1$. -/
theorem divisorCoeff_mul_of_coprime (α : ℝ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    divisorCoeff α (m * n) = divisorCoeff α m * divisorCoeff α n := by
  simp_rw [divisorCoeff_eq_divisorPow]
  exact ArithmeticFunction.divisorPow_mul_of_coprime α hmn

@[simp] theorem divisorCoeff_one_left {n : ℕ} (hn : n ≠ 0) : divisorCoeff 1 n = 1 := by
  rw [divisorCoeff_apply_of_ne_zero 1 hn]; simp

private lemma norm_lseries_term_divisorPow {α s : ℝ} (hα : 0 < α) (n : ℕ) :
    ‖LSeries.term (ArithmeticFunction.divisorPow (α : ℂ) ·) (s : ℂ) n‖ =
      divisorCoeff α n / (n : ℝ) ^ s := by
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, ← ArithmeticFunction.ofReal_divisorPow, ← divisorCoeff_eq_divisorPow,
      Complex.norm_real, Real.norm_of_nonneg (divisorCoeff_pos hα hn).le, Complex.ofReal_re]

/-- Exact abscissa of summability for $\sum_{n=1}^\infty d_\alpha(n) n^{-s}$ when $\alpha > 0$. -/
theorem summable_divisorCoeff_div_rpow_iff {α s : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ ↦ divisorCoeff α n / (n : ℝ) ^ s) ↔ 1 < s := by
  have hiff := ArithmeticFunction.LSeriesSummable_divisorPow_iff hα (s := (s : ℂ))
  rw [LSeriesSummable, ← summable_norm_iff, Complex.ofReal_re] at hiff
  simpa only [norm_lseries_term_divisorPow hα] using hiff

/-- Summability of $\sum_{n=1}^\infty d_\alpha(n) n^{-s}$ for $\alpha > 0$ and $s > 1$. -/
theorem summable_divisorCoeff_div_rpow {α s : ℝ} (hα : 0 < α) (hs : 1 < s) :
    Summable (fun n : ℕ ↦ divisorCoeff α n / (n : ℝ) ^ s) :=
  (summable_divisorCoeff_div_rpow_iff hα).mpr hs

private lemma ofReal_tsum_one_div_rpow_eq_riemannZeta {s : ℝ} (hs : 1 < s) :
    (((∑' n : ℕ, if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ s) : ℝ) : ℂ) = riemannZeta (s : ℂ) := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  rw [zeta_eq_tsum_one_div_nat_cpow hsC, Complex.ofReal_tsum]
  congr 1 with n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (by linarith) : (s : ℂ) ≠ 0)]
  · simp [hn, Complex.ofReal_cpow (Nat.cast_nonneg n)]

/-- Real generating Dirichlet series identity
$\sum_{n=1}^\infty d_\alpha(n) n^{-s} = \left(\sum_{n=1}^\infty n^{-s}\right)^\alpha$
for $\alpha > 0$ and $s > 1$. -/
theorem tsum_divisorCoeff_div_rpow {α s : ℝ} (hα : 0 < α) (hs : 1 < s) :
    (∑' n : ℕ, divisorCoeff α n / (n : ℝ) ^ s) =
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ s) ^ α := by
  have hsum : HasSum (fun n : ℕ ↦ ((divisorCoeff α n / (n : ℝ) ^ s : ℝ) : ℂ))
      (((∑' n : ℕ, divisorCoeff α n / (n : ℝ) ^ s) : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr (summable_divisorCoeff_div_rpow hα hs).hasSum
  have hterm : (fun n : ℕ ↦ ((divisorCoeff α n / (n : ℝ) ^ s : ℝ) : ℂ)) =
      LSeries.term (ArithmeticFunction.divisorPow (α : ℂ) ·) (s : ℂ) := by
    ext n; rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, divisorCoeff_eq_divisorPow, Complex.ofReal_div,
        ArithmeticFunction.ofReal_divisorPow, Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_natCast]
  rw [hterm] at hsum
  have hre := congrArg Complex.re
    (hsum.tsum_eq.symm.trans (ArithmeticFunction.LSeries_divisorPow_ofReal_eq_rpow α hs))
  have hzeta := congrArg Complex.re (ofReal_tsum_one_div_rpow_eq_riemannZeta hs)
  simp only [Complex.ofReal_re] at hre hzeta
  rwa [← hzeta] at hre

/-- Complex `riemannZeta` generating series identity
$\sum_{n=1}^\infty d_\alpha(n) n^{-s} = \zeta(s)^\alpha$ for $\alpha > 0$ and real $s > 1$. -/
theorem ofReal_tsum_divisorCoeff_div_rpow_eq_riemannZeta_cpow {α s : ℝ} (hα : 0 < α)
    (hs : 1 < s) :
    (((∑' n : ℕ, divisorCoeff α n / (n : ℝ) ^ s) : ℝ) : ℂ) =
      (riemannZeta (s : ℂ)) ^ (α : ℂ) := by
  rw [tsum_divisorCoeff_div_rpow hα hs]
  have hnn : 0 ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ s :=
    tsum_nonneg fun n ↦ by split_ifs <;> positivity
  rw [Complex.ofReal_cpow hnn, ofReal_tsum_one_div_rpow_eq_riemannZeta hs]

/-! ### 3. Dirichlet Polynomials and Mean-Value Hardy Norm $\|f\|_{\mathcal{H}^p}$ -/

/-- Finite Dirichlet polynomial $f(s) = \sum_{n=1}^N a_n n^{-s}$ on $\mathbb{C}$. -/
def dirichletPoly (N : ℕ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ s

theorem dirichletPoly_def (N : ℕ) (a : ℕ → ℂ) (s : ℂ) :
    dirichletPoly N a s = ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ s := rfl

@[simp, grind =] theorem dirichletPoly_zero (a : ℕ → ℂ) (s : ℂ) : dirichletPoly 0 a s = 0 := by
  simp [dirichletPoly_def]

@[simp] theorem dirichletPoly_one (a : ℕ → ℂ) (s : ℂ) : dirichletPoly 1 a s = a 1 := by
  simp [dirichletPoly_def]

/-- Imaginary-axis evaluation $f(it) = \sum_{n=1}^N a_n e^{-i t \log n}$ of a Dirichlet
polynomial. -/
theorem dirichletPoly_mul_I (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    dirichletPoly N a (Complex.I * (t : ℂ)) =
      ∑ n ∈ Finset.Icc 1 N, a n * Complex.exp (-Complex.I * (t : ℂ) * (Real.log n : ℂ)) := by
  rw [dirichletPoly_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [Finset.mem_Icc.mp hn])
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n), div_eq_mul_inv, ← Complex.exp_neg]
  congr 2; ring

/-- Truncated vertical-line $p$-th power mean $\frac{1}{2T} \int_{-T}^T |f(it)|^p\,dt$. -/
def dirichletMeanIntegral (p : ℝ) (f : ℂ → ℂ) (T : ℝ) : ℝ :=
  (2 * T)⁻¹ * ∫ t in (-T)..T, ‖f (Complex.I * (t : ℂ))‖ ^ p

theorem dirichletMeanIntegral_def (p : ℝ) (f : ℂ → ℂ) (T : ℝ) :
    dirichletMeanIntegral p f T = (2 * T)⁻¹ * ∫ t in (-T)..T, ‖f (Complex.I * (t : ℂ))‖ ^ p := rfl

/-- Convergence predicate asserting $\lim_{T \to \infty} \frac{1}{2T} \int_{-T}^T |f(it)|^p\,dt =
L$. -/
def HasDirichletHardyNormPow (p : ℝ) (f : ℂ → ℂ) (L : ℝ) : Prop :=
  Filter.Tendsto (dirichletMeanIntegral p f) Filter.atTop (𝓝 L)

@[simp, grind =] theorem hasDirichletHardyNormPow_iff (p : ℝ) (f : ℂ → ℂ) (L : ℝ) :
    HasDirichletHardyNormPow p f L ↔
      Filter.Tendsto (dirichletMeanIntegral p f) Filter.atTop (𝓝 L) := Iff.rfl

/-- Mean-value Dirichlet Hardy norm
$\|f\|_{\mathcal{H}^p} = \left(\lim_{T \to \infty}
\frac{1}{2T} \int_{-T}^T |f(it)|^p\,dt\right)^{1/p}$. -/
def dirichletHardyNorm (p : ℝ) (f : ℂ → ℂ) : ℝ :=
  (limUnder Filter.atTop (dirichletMeanIntegral p f)) ^ (1 / p)

theorem dirichletHardyNorm_def (p : ℝ) (f : ℂ → ℂ) :
    dirichletHardyNorm p f = (limUnder Filter.atTop (dirichletMeanIntegral p f)) ^ (1 / p) := rfl

/-- Whenever `HasDirichletHardyNormPow p f L` holds, `dirichletHardyNorm p f = L ^ (1 / p)`. -/
theorem dirichletHardyNorm_eq_of_hasDirichletHardyNormPow {p : ℝ} {f : ℂ → ℂ} {L : ℝ}
    (h : HasDirichletHardyNormPow p f L) :
    dirichletHardyNorm p f = L ^ (1 / p) := by
  rw [dirichletHardyNorm_def, h.limUnder_eq]

/-- For $N = 1$, the constant Dirichlet polynomial $s \mapsto a_1$ has mean $p$-th power
$\|a_1\|^p$. -/
theorem hasDirichletHardyNormPow_dirichletPoly_one (p : ℝ) (a : ℕ → ℂ) :
    HasDirichletHardyNormPow p (dirichletPoly 1 a) (‖a 1‖ ^ p) := by
  rw [hasDirichletHardyNormPow_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  rw [dirichletMeanIntegral_def]
  simp only [dirichletPoly_one, intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]
  have h2T : 2 * T ≠ 0 := by linarith
  field_simp [h2T]; ring

/-- For $0 < p$ and $N = 1$, $\|a_1 \cdot 1^{-s}\|_{\mathcal{H}^p} = \|a_1\|$. -/
theorem dirichletHardyNorm_dirichletPoly_one {p : ℝ} (hp : 0 < p) (a : ℕ → ℂ) :
    dirichletHardyNorm p (dirichletPoly 1 a) = ‖a 1‖ := by
  rw [dirichletHardyNorm_eq_of_hasDirichletHardyNormPow
    (hasDirichletHardyNormPow_dirichletPoly_one p a),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Positive non-vacuity witness for `HasDirichletHardyNormPow` on `ℂ → ℂ`. -/
theorem exists_hasDirichletHardyNormPow (p : ℝ) :
    ∃ f : ℂ → ℂ, ∃ L : ℝ, HasDirichletHardyNormPow p f L :=
  ⟨dirichletPoly 1 (fun _ ↦ 1), ‖(1 : ℂ)‖ ^ p,
    hasDirichletHardyNormPow_dirichletPoly_one p (fun _ ↦ 1)⟩

/-- Negative witness: $f(s) = s$ has unbounded vertical quadratic mean $\frac{T^2}{3} \to \infty$
and therefore fails `HasDirichletHardyNormPow 2 (fun s ↦ s) L` for every $L \in \mathbb{R}$. -/
theorem not_hasDirichletHardyNormPow_id_two (L : ℝ) :
    ¬ HasDirichletHardyNormPow 2 (fun s : ℂ ↦ s) L := by
  rw [hasDirichletHardyNormPow_iff]
  have heq : (fun T : ℝ ↦ T ^ 2 / 3) =ᶠ[Filter.atTop]
      dirichletMeanIntegral 2 (fun s : ℂ ↦ s) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    rw [dirichletMeanIntegral_def]
    have hpt : (fun t : ℝ ↦ ‖Complex.I * (t : ℂ)‖ ^ (2 : ℝ)) = fun t : ℝ ↦ t ^ 2 := by
      ext t; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Real.rpow_two, sq_abs]
    rw [hpt, integral_pow]
    have h2T : 2 * T ≠ 0 := by linarith
    field_simp [h2T]; ring
  have htop : Filter.Tendsto (fun T : ℝ ↦ T ^ 2 / 3) Filter.atTop Filter.atTop :=
    ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const
      (by positivity : (0 : ℝ) < 3⁻¹)).congr fun T ↦ by ring
  exact not_tendsto_nhds_of_tendsto_atTop (htop.congr' heq) L

/-- Existential non-tautology witness on `ℂ → ℂ` for `HasDirichletHardyNormPow 2`. -/
theorem exists_not_hasDirichletHardyNormPow_two :
    ∃ f : ℂ → ℂ, ∀ L : ℝ, ¬ HasDirichletHardyNormPow 2 f L :=
  ⟨fun s ↦ s, not_hasDirichletHardyNormPow_id_two⟩

/-! ### 4. Polynomial Torus Boundary Norm Identity and Bohr Lift into `PolydiscHardy` -/

private lemma subharmonicOn_norm_rpow_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {p : ℝ} (hp : 0 < p) :
    TauCeti.SubharmonicOn (fun z : ℂ ↦ ‖f z‖ ^ p) Set.univ := by
  have huc : Continuous (fun z : ℂ ↦ ‖f z‖ ^ p) :=
    (hf.continuous.norm).rpow_const fun _ ↦ Or.inr hp.le
  refine ⟨huc.continuousOn, fun z₀ _ ↦ ?_⟩
  by_cases hfz : f z₀ = 0
  · refine Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    simp only [hfz, norm_zero, Real.zero_rpow hp.ne']
    exact average_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  · let V : Set ℂ := {z | f z ≠ 0}
    have hVo : IsOpen V := isOpen_ne_fun hf.continuous continuous_const
    let v : ℂ → ℝ := fun z ↦ p * Real.log ‖f z‖
    have hv_harm : HarmonicOnNhd v V := fun z hz ↦
      ((hf.analyticAt z).harmonicAt_log_norm hz).const_smul (c := p)
    obtain ⟨δ, hδ, hδV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hVo.mem_nhds hfz)
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hrV : closedBall z₀ r ⊆ V := (closedBall_subset_closedBall hr.2.le).trans hδV
    have hv_cont : ContinuousOn v (closedBall z₀ r) := (hv_harm.mono hrV).continuousOn
    have hv_int : IntegrableOn v (ball z₀ r) :=
      (hv_cont.integrableOn_compact (isCompact_closedBall z₀ r)).mono_set ball_subset_closedBall
    have hexp_int : IntegrableOn (fun y ↦ Real.exp (v y)) (ball z₀ r) :=
      ((Real.continuous_exp.comp_continuousOn hv_cont).integrableOn_compact
        (isCompact_closedBall z₀ r)).mono_set ball_subset_closedBall
    have hmean : ⨍ y in ball z₀ r, v y = v z₀ := (hv_harm.mono hrV).setAverage_ball_eq hr.1
    have hjensen := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn
      isClosed_univ (measure_ball_pos volume z₀ hr.1).ne' measure_ball_lt_top.ne
      (Eventually.of_forall fun _ ↦ mem_univ _) hv_int hexp_int
    have huv_eq : ∀ y ∈ closedBall z₀ r, Real.exp (v y) = ‖f y‖ ^ p := fun y hy ↦ by
      dsimp [v]; rw [Real.rpow_def_of_pos (norm_pos_iff.mpr (hrV hy)), mul_comm]
    rw [hmean, huv_eq z₀ (mem_closedBall_self hr.1.le)] at hjensen
    exact hjensen.trans_eq (setAverage_congr_fun measurableSet_ball
      (Eventually.of_forall fun y hy ↦ huv_eq y (ball_subset_closedBall hy)))

private lemma circleAverage_norm_rpow_mono {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {p : ℝ} (hp : 0 < p) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₁ ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₂ := by
  rcases hr.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hr₂ : 0 < r₂ := hr₁.trans_lt hlt
  let u : ℂ → ℝ := fun z ↦ ‖f z‖ ^ p
  have huc : Continuous u := (hf.continuous.norm).rpow_const fun _ ↦ Or.inr hp.le
  obtain ⟨H, hH_harm, hH_cont, hH_sph⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (c := (0 : ℂ)) (r := r₂) (huc.continuousOn.mono sphere_subset_closedBall)
  have hle_cb : ∀ w ∈ closedBall (0 : ℂ) r₂, u w ≤ H w :=
    ((subharmonicOn_norm_rpow_of_differentiable hf hp).mono (subset_univ _)).le_of_le_sphere
      huc.continuousOn hH_harm hH_cont fun w hw ↦ (hH_sph hw).ge
  have hcb_r₁ : closedBall (0 : ℂ) |r₁| ⊆ ball (0 : ℂ) r₂ := by
    rw [abs_of_nonneg hr₁]; exact closedBall_subset_ball hlt
  have hmono : Real.circleAverage u 0 r₁ ≤ Real.circleAverage H 0 r₁ :=
    Real.circleAverage_mono huc.continuousOn.circleIntegrable'
      (hH_cont.mono (sphere_subset_closedBall.trans (hcb_r₁.trans ball_subset_closedBall))
        |>.circleIntegrable')
      fun w hw ↦ hle_cb w (hcb_r₁ (sphere_subset_closedBall hw) |> ball_subset_closedBall)
  have hmvp₁ : Real.circleAverage H 0 r₁ = H 0 :=
    (hH_harm.mono hcb_r₁).circleAverage_eq
  have hHc_cl : HarmonicContOnCl H (ball (0 : ℂ) |r₂|) := by
    rw [abs_of_pos hr₂]
    exact ⟨hH_harm, hH_cont.mono closure_ball_subset_closedBall⟩
  have hmvp₂ : Real.circleAverage H 0 r₂ = H 0 := hHc_cl.circleAverage_eq
  have heq₂ : Real.circleAverage H 0 r₂ = Real.circleAverage u 0 r₂ := by
    refine Real.circleAverage_congr_sphere fun w hw ↦ hH_sph ?_
    rwa [abs_of_pos hr₂] at hw
  linarith

private lemma integral_haarAddCircle_eq_circleAverage (g : ℂ → ℝ) (r : ℝ) :
    (∫ a : AddCircle (1 : ℝ), g ((r : ℂ) * fourier (T := 1) (1 : ℤ) a)
      ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) = Real.circleAverage g 0 r := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  have hpre := (AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0
    (fun a : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * fourier (T := 1) (1 : ℤ) a))).symm
  rw [zero_add] at hpre
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun θ : ℝ ↦ g (circleMap 0 r θ)) (a := (0 : ℝ)) (b := (1 : ℝ)) h2pi
  rw [mul_zero, mul_one] at hsub
  have hcongr : (∫ t in (0 : ℝ)..1, g ((r : ℂ) * fourier (T := 1) (1 : ℤ) (t : AddCircle (1 : ℝ))))
      = ∫ t in (0 : ℝ)..1, g (circleMap 0 r (2 * Real.pi * t)) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      congr 1; rw [fourier_coe_apply, circleMap, zero_add]; congr 2; push_cast; ring
  rw [hpre, hcongr, hsub, Real.circleAverage_def, smul_eq_mul]

/-- Poly-radial $L^p$ monotonicity for entire functions $P : (\mathrm{Fin}\,d \to \mathbb{C}) \to
\mathbb{C}$ across all exponents $0 < p < \infty$. -/
theorem polydiscRadialMean_mono_of_differentiable {d : ℕ} {P : (Fin d → ℂ) → ℂ}
    (hP : Differentiable ℂ P) {p : ℝ} (hp : 0 < p) {r₁ r₂ : Fin d → ℝ}
    (hr₁ : ∀ i, 0 ≤ r₁ i) (hr : ∀ i, r₁ i ≤ r₂ i) :
    polydiscRadialMean p P r₁ ≤ polydiscRadialMean p P r₂ := by
  induction d with
  | zero =>
    rw [polydiscRadialMean_def, polydiscRadialMean_def]
    exact le_of_eq (congrArg _ (funext fun θ ↦ by
      rw [Subsingleton.elim (polydiscRadialPoint r₁ θ) (polydiscRadialPoint r₂ θ)]))
  | succ d ih =>
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let μ0 : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ AddCircle (1 : ℝ)) 0
    have hmp : MeasurePreserving e (polydiscTorusMeasure (d + 1))
        (μ0.prod (polydiscTorusMeasure d)) := by
      rw [polydiscTorusMeasure_def, polydiscTorusMeasure_def]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ0) 0
    have hcont : ∀ s : Fin (d + 1) → ℝ,
        Continuous fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦
          ‖P (polydiscRadialPoint s θ)‖ ^ p := fun s ↦
      ((hP.continuous.comp (continuous_polydiscRadialPoint s)).norm).rpow_const fun _ ↦ Or.inr hp.le
    have hprod_int : ∀ s : Fin (d + 1) → ℝ,
        Integrable (fun q : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
          ‖P (polydiscRadialPoint s (Fin.cons q.1 q.2))‖ ^ p)
          (μ0.prod (polydiscTorusMeasure d)) := fun s ↦ by
      have hcs : Continuous fun q : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
          Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) q.1 q.2 :=
        continuous_pi fun i ↦ Fin.cases continuous_fst
          (fun j ↦ (continuous_apply j).comp continuous_snd) i
      exact ((hcont s).comp hcs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hprod_eq : ∀ s : Fin (d + 1) → ℝ,
        polydiscRadialMean p P s =
          ∫ q, ‖P (polydiscRadialPoint s (Fin.cons q.1 q.2))‖ ^ p
            ∂(μ0.prod (polydiscTorusMeasure d)) := fun s ↦ by
      rw [polydiscRadialMean_def,
        ← hmp.integral_comp' (g := fun q ↦ ‖P (polydiscRadialPoint s (Fin.cons q.1 q.2))‖ ^ p)]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      have hcons : Fin.cons (e θ).1 (e θ).2 = θ := by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e, Fin.tail]
      rw [hcons]
    let r_mid : Fin (d + 1) → ℝ := Fin.cons (r₁ 0) (fun j ↦ r₂ j.succ)
    have hcons_pt : ∀ (s : Fin (d + 1) → ℝ) (a : AddCircle (1 : ℝ))
        (θ' : Fin d → AddCircle (1 : ℝ)),
        polydiscRadialPoint s (Fin.cons a θ') =
          Fin.cons ((s 0 : ℂ) * fourier (T := 1) (1 : ℤ) a)
            (polydiscRadialPoint (fun j ↦ s j.succ) θ') := fun s a θ' ↦ by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [polydiscRadialPoint_apply]
    have hstep1 : polydiscRadialMean p P r₁ ≤ polydiscRadialMean p P r_mid := by
      rw [hprod_eq r₁, integral_prod _ (hprod_int r₁),
        hprod_eq r_mid, integral_prod _ (hprod_int r_mid)]
      refine integral_mono (hprod_int r₁).integral_prod_left (hprod_int r_mid).integral_prod_left
        fun a ↦ ?_
      have hPa : Differentiable ℂ fun z' : Fin d → ℂ ↦
          P (Fin.cons ((r₁ 0 : ℂ) * fourier (T := 1) (1 : ℤ) a) z') :=
        hP.comp (differentiable_pi.mpr fun i ↦ Fin.cases (differentiable_const _)
          (fun j ↦ differentiable_apply j) i)
      have hih := ih hPa (fun j ↦ hr₁ j.succ) (fun j ↦ hr j.succ)
      rw [polydiscRadialMean_def, polydiscRadialMean_def] at hih
      simpa only [hcons_pt, r_mid, Fin.cons_zero, Fin.cons_succ] using hih
    have hstep2 : polydiscRadialMean p P r_mid ≤ polydiscRadialMean p P r₂ := by
      rw [hprod_eq r_mid, integral_prod_symm _ (hprod_int r_mid),
        hprod_eq r₂, integral_prod_symm _ (hprod_int r₂)]
      refine integral_mono (hprod_int r_mid).integral_prod_right (hprod_int r₂).integral_prod_right
        fun θ' ↦ ?_
      let g : ℂ → ℂ := fun w ↦ P (Fin.cons w (polydiscRadialPoint (fun j ↦ r₂ j.succ) θ'))
      have hg : Differentiable ℂ g :=
        hP.comp (differentiable_pi.mpr fun i ↦ Fin.cases differentiable_id
          (fun _ ↦ differentiable_const _) i)
      have h1 := integral_haarAddCircle_eq_circleAverage (fun w : ℂ ↦ ‖g w‖ ^ p) (r₁ 0)
      have h2 := integral_haarAddCircle_eq_circleAverage (fun w : ℂ ↦ ‖g w‖ ^ p) (r₂ 0)
      have hmono := circleAverage_norm_rpow_mono hg hp (hr₁ 0) (hr 0)
      simpa only [hcons_pt, r_mid, Fin.cons_zero, Fin.cons_succ, g, ← h1, ← h2] using hmono
    exact hstep1.trans hstep2

/-- Every entire function on `Fin d → ℂ` satisfies `SatisfiesPolydiscHardyBound p d` for $0 < p$. -/
theorem satisfiesPolydiscHardyBound_of_differentiable {p : ℝ} (hp : 0 < p) {d : ℕ}
    {P : (Fin d → ℂ) → ℂ} (hP : Differentiable ℂ P) :
    SatisfiesPolydiscHardyBound p d P :=
  (satisfiesPolydiscHardyBound_iff p d P).mpr
    ⟨polydiscRadialMean p P (fun _ ↦ 1), fun _ hr ↦
      polydiscRadialMean_mono_of_differentiable hP hp (fun i ↦ (hr i).1) (fun i ↦ (hr i).2.le)⟩

private lemma norm_mkOfDifferentiableOn_rpow_eq_polydiscRadialMean_one {p : ℝ} (hp : 0 < p)
    {d : ℕ} {P : (Fin d → ℂ) → ℂ} (hP : Differentiable ℂ P) :
    ‖PolydiscHardy.mkOfDifferentiableOn P hP.differentiableOn
        (satisfiesPolydiscHardyBound_of_differentiable hp hP)‖ ^ p =
      polydiscRadialMean p P (fun _ ↦ 1) := by
  let _ : Fact (0 < p) := ⟨hp⟩
  set F := PolydiscHardy.mkOfDifferentiableOn P hP.differentiableOn
    (satisfiesPolydiscHardyBound_of_differentiable hp hP)
  have hmean_eq : ∀ r : Fin d → ℝ, (∀ i, r i ∈ Set.Ico (0 : ℝ) 1) →
      polydiscRadialMean p F r = polydiscRadialMean p P r := fun r hr ↦ by
    rw [polydiscRadialMean_def, polydiscRadialMean_def]
    exact integral_congr_ae <| Eventually.of_forall fun θ ↦ by
      dsimp only
      rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _
        (polydiscRadialPoint_mem_unitPolydisc hr θ)]
  have hle : ‖F‖ ^ p ≤ polydiscRadialMean p P (fun _ ↦ 1) := by
    have : Nonempty {r : Fin d → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    rw [PolydiscHardy.norm_rpow_eq_iSup]
    refine ciSup_le fun r ↦ ?_
    rw [hmean_eq r.1 r.2]
    exact polydiscRadialMean_mono_of_differentiable hP hp
      (fun i ↦ (r.2 i).1) (fun i ↦ (r.2 i).2.le)
  have hge : polydiscRadialMean p P (fun _ ↦ 1) ≤ ‖F‖ ^ p := by
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hjoint : Continuous fun q : ℝ × (Fin d → AddCircle (1 : ℝ)) ↦
        ‖P (polydiscRadialPoint (fun _ ↦ q.1) q.2)‖ ^ p := by
      have hmap : Continuous fun q : ℝ × (Fin d → AddCircle (1 : ℝ)) ↦
          polydiscRadialPoint (fun _ ↦ q.1) q.2 :=
        continuous_pi fun i ↦ by
          simp_rw [polydiscRadialPoint_apply]
          exact (Complex.continuous_ofReal.comp continuous_fst).mul
            ((fourier (T := 1) (1 : ℤ)).continuous.comp ((continuous_apply i).comp continuous_snd))
      exact ((hP.continuous.comp hmap).norm).rpow_const fun _ ↦ Or.inr hp.le
    obtain ⟨C, hC⟩ := ((isCompact_Icc.prod (isCompact_univ :
      IsCompact (Set.univ : Set (Fin d → AddCircle (1 : ℝ))))).image
      hjoint.norm).isBounded.subset_closedBall 0
    have htend : Filter.Tendsto (fun t : ℝ ↦ polydiscRadialMean p P (fun _ ↦ t))
        (𝓝[<] (1 : ℝ)) (𝓝 (polydiscRadialMean p P (fun _ ↦ 1))) := by
      simp_rw [polydiscRadialMean_def]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
        (Eventually.of_forall fun _ ↦
          (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ?_ (integrable_const C) ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact Eventually.of_forall fun θ ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            hC ⟨(t, θ), ⟨⟨ht.1.le, ht.2.le⟩, mem_univ θ⟩, rfl⟩
      · exact Eventually.of_forall fun θ ↦
          ((hjoint.comp (continuous_id.prodMk (continuous_const (y := θ)))).tendsto
            (1 : ℝ)).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have hr : ∀ _ : Fin d, t ∈ Set.Ico (0 : ℝ) 1 := fun _ ↦ ⟨ht.1.le, ht.2⟩
    rw [← hmean_eq (fun _ ↦ t) hr]
    exact PolydiscHardy.polydiscRadialMean_le_norm_rpow F hr
  exact le_antisymm hle hge

private lemma differentiable_monomial_fun {d : ℕ} (m : Fin d → ℕ) :
    Differentiable ℂ (fun z : Fin d → ℂ ↦ ∏ i : Fin d, z i ^ m i) := by
  have haux : ∀ u : Finset (Fin d),
      Differentiable ℂ (fun z : Fin d → ℂ ↦ ∏ i ∈ u, z i ^ m i) := by
    intro u; classical
    induction u using Finset.induction_on with
    | empty => simp
    | insert i u hi ih =>
      simp_rw [Finset.prod_insert hi]; exact ((differentiable_apply i).pow (m i)).mul ih
  exact haux Finset.univ

/-- Multivariate analytic polynomial $P(z) = \sum_{m \in S} c_m \prod_{i=1}^d z_i^{m_i}$ on
$\mathbb{C}^d$. -/
def polydiscPoly {d : ℕ} (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  ∑ m ∈ S, c m * ∏ i : Fin d, z i ^ (m i)

theorem polydiscPoly_def {d : ℕ} (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ)
    (z : Fin d → ℂ) :
    polydiscPoly S c z = ∑ m ∈ S, c m * ∏ i : Fin d, z i ^ (m i) := rfl

/-- Every multivariate polynomial `polydiscPoly S c` is entire on `Fin d → ℂ`. -/
theorem differentiable_polydiscPoly {d : ℕ} (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) :
    Differentiable ℂ (polydiscPoly S c) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show polydiscPoly ∅ c = 0 from funext fun _ ↦ by simp [polydiscPoly_def]]
    exact differentiable_const 0
  | insert m S hm ih =>
    rw [show polydiscPoly (insert m S) c =
        fun z ↦ c m * (∏ i : Fin d, z i ^ m i) + polydiscPoly S c z from
      funext fun z ↦ by simp [polydiscPoly_def, Finset.sum_insert hm]]
    exact ((differentiable_const (c m)).mul (differentiable_monomial_fun m)).add ih

/-- Bundled element of `PolydiscHardy p d` associated with a multivariate polynomial
`polydiscPoly S c` for $0 < p$. -/
def polydiscPolyHardy (p : ℝ) (hp : 0 < p) {d : ℕ} (S : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℂ) : PolydiscHardy p d :=
  PolydiscHardy.mkOfDifferentiableOn (polydiscPoly S c)
    (differentiable_polydiscPoly S c).differentiableOn
    (satisfiesPolydiscHardyBound_of_differentiable hp (differentiable_polydiscPoly S c))

@[simp] theorem polydiscPolyHardy_apply_of_mem {p : ℝ} (hp : 0 < p) {d : ℕ}
    (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) {z : Fin d → ℂ} (hz : z ∈ unitPolydisc d) :
    polydiscPolyHardy p hp S c z = polydiscPoly S c z :=
  PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Expansion of `polydiscPolyHardy` as a finite linear combination of `PolydiscHardy.monomial`. -/
theorem polydiscPolyHardy_eq_sum_monomial (p : ℝ) [Fact (0 < p)] {d : ℕ}
    (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) :
    polydiscPolyHardy p Fact.out S c = ∑ m ∈ S, c m • PolydiscHardy.monomial p d m := by
  ext z hz
  rw [polydiscPolyHardy_apply_of_mem Fact.out S c hz, polydiscPoly_def]
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert m S hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm, PolydiscHardy.add_apply,
      PolydiscHardy.smul_apply, PolydiscHardy.monomial_apply_of_mem m hz, ih]

/-- **Polynomial Torus Boundary Norm Identity**: for $0 < p$ and any multivariate polynomial
$P(z) = \sum_{m \in S} c_m \prod_i z_i^{m_i}$, its `PolydiscHardy p d` quasi-norm satisfies
$\|P_{\mathrm{hardy}}\|^p = \int_{\mathbb{T}^d} |P(e^{2\pi i \theta})|^p\,d\theta$. -/
theorem norm_polydiscPolyHardy_rpow (p : ℝ) (hp : 0 < p) {d : ℕ}
    (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) :
    ‖polydiscPolyHardy p hp S c‖ ^ p =
      polydiscRadialMean p (polydiscPoly S c) (fun _ ↦ 1) :=
  norm_mkOfDifferentiableOn_rpow_eq_polydiscRadialMean_one hp (differentiable_polydiscPoly S c)

/-- Number $\pi(N)$ of primes in $\{1, \ldots, N\}$. -/
def numPrimesUpTo (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter Nat.Prime).card

theorem numPrimesUpTo_def (N : ℕ) :
    numPrimesUpTo N = ((Finset.Icc 1 N).filter Nat.Prime).card := rfl

@[simp] theorem numPrimesUpTo_zero : numPrimesUpTo 0 = 0 := by simp [numPrimesUpTo_def]

@[simp] theorem numPrimesUpTo_one : numPrimesUpTo 1 = 0 := by
  have h : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
    intro ⟨hk1, hk2⟩ hkp
    have hk_eq : k = 1 := by omega
    exact Nat.not_prime_one (hk_eq ▸ hkp)
  rw [numPrimesUpTo_def, h]; rfl

/-- Strictly increasing enumeration `Fin (numPrimesUpTo N) ↪ ℕ` of the primes $\le N$. -/
def primesUpTo (N : ℕ) : Fin (numPrimesUpTo N) ↪ ℕ :=
  (((Finset.Icc 1 N).filter Nat.Prime).orderEmbOfFin (numPrimesUpTo_def N).symm).toEmbedding

theorem primesUpTo_def (N : ℕ) :
    primesUpTo N =
      (((Finset.Icc 1 N).filter Nat.Prime).orderEmbOfFin (numPrimesUpTo_def N).symm).toEmbedding :=
  rfl

private lemma primesUpTo_mem_filter (N : ℕ) (i : Fin (numPrimesUpTo N)) :
    primesUpTo N i ∈ (Finset.Icc 1 N).filter Nat.Prime :=
  Finset.orderEmbOfFin_mem ((Finset.Icc 1 N).filter Nat.Prime) (numPrimesUpTo_def N).symm i

/-- Every entry of `primesUpTo N` is prime. -/
theorem prime_primesUpTo (N : ℕ) (i : Fin (numPrimesUpTo N)) : Nat.Prime (primesUpTo N i) :=
  (Finset.mem_filter.mp (primesUpTo_mem_filter N i)).2

/-- Every entry of `primesUpTo N` is at most $N$. -/
theorem primesUpTo_le (N : ℕ) (i : Fin (numPrimesUpTo N)) : primesUpTo N i ≤ N :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp (primesUpTo_mem_filter N i)).1).2

/-- Every prime $p \le N$ appears in the range of `primesUpTo N`. -/
theorem exists_primesUpTo_eq {N p : ℕ} (hp : Nat.Prime p) (hpN : p ≤ N) :
    ∃ i : Fin (numPrimesUpTo N), primesUpTo N i = p := by
  have hmem : p ∈ (((Finset.Icc 1 N).filter Nat.Prime) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpN⟩, hp⟩)
  rw [← Finset.range_orderEmbOfFin ((Finset.Icc 1 N).filter Nat.Prime)
    (numPrimesUpTo_def N).symm] at hmem
  rcases hmem with ⟨i, hi⟩
  exact ⟨i, hi⟩

/-- Prime-exponent multi-index $\alpha(n) = (v_{p_1}(n), \ldots, v_{p_{\pi(N)}}(n))$ of $n$ with
respect to the primes $\le N$. -/
def primeExpVector (N n : ℕ) : Fin (numPrimesUpTo N) → ℕ :=
  fun i ↦ n.factorization (primesUpTo N i)

theorem primeExpVector_def (N n : ℕ) :
    primeExpVector N n = fun i ↦ n.factorization (primesUpTo N i) := rfl

@[simp, grind =] theorem primeExpVector_apply (N n : ℕ) (i : Fin (numPrimesUpTo N)) :
    primeExpVector N n i = n.factorization (primesUpTo N i) := rfl

@[simp] theorem primeExpVector_one (N : ℕ) : primeExpVector N 1 = 0 := by
  ext i; simp [primeExpVector_apply]

/-- On `Finset.Icc 1 N`, every integer $n$ is uniquely determined by `primeExpVector N n`. -/
theorem eq_of_primeExpVector_eq {N m n : ℕ} (hm : m ∈ Finset.Icc 1 N)
    (hn : n ∈ Finset.Icc 1 N) (h : primeExpVector N m = primeExpVector N n) :
    m = n := by
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
  apply Nat.eq_of_factorization_eq (by omega) (by omega)
  intro p
  by_cases hp : Nat.Prime p
  · by_cases hpN : p ≤ N
    · obtain ⟨i, rfl⟩ := exists_primesUpTo_eq hp hpN
      exact congrFun h i
    · rw [Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hm1 (by omega)),
        Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hn1 (by omega))]
  · rw [Nat.factorization_eq_zero_of_not_prime m hp, Nat.factorization_eq_zero_of_not_prime n hp]

/-- Injectivity of `primeExpVector N` on `Finset.Icc 1 N`. -/
theorem injOn_primeExpVector (N : ℕ) : Set.InjOn (primeExpVector N) (Finset.Icc 1 N : Set ℕ) :=
  fun _ hm _ hn h ↦ eq_of_primeExpVector_eq hm hn h

private lemma map_primesUpTo_univ (N : ℕ) :
    Finset.univ.map (primesUpTo N) = (Finset.Icc 1 N).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ primesUpTo_mem_filter N i, fun hp ↦
    exists_primesUpTo_eq (Finset.mem_filter.mp hp).2
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩

/-- For every $n \in \{1, \ldots, N\}$, the zeta-power divisor coefficient factors across all
primes $\le N$ as $d_\alpha(n) = \prod_{i=1}^{\pi(N)} c_\alpha(v_{p_i}(n))$. -/
theorem divisorCoeff_eq_prod_primeExpVector (α : ℝ) {N n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    divisorCoeff α n = ∏ i : Fin (numPrimesUpTo N), genBinom α (primeExpVector N n i) := by
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
  rw [divisorCoeff_apply_of_ne_zero α (by omega)]
  have hsub : n.primeFactors ⊆ (Finset.Icc 1 N).filter Nat.Prime := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
      (Nat.le_of_mem_primeFactors hp).trans hnN⟩, Nat.prime_of_mem_primeFactors hp⟩
  have hexpand : (∏ p ∈ n.primeFactors, genBinom α (n.factorization p)) =
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, genBinom α (n.factorization p) :=
    Finset.prod_subset hsub fun p _ hpnot ↦ by
      rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), genBinom_zero]
  rw [hexpand, ← map_primesUpTo_univ N, Finset.prod_map]; rfl

private lemma prod_primesUpTo_pow_primeExpVector {N n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    ∏ i : Fin (numPrimesUpTo N), (primesUpTo N i) ^ (primeExpVector N n i) = n := by
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
  have hsub : n.primeFactors ⊆ (Finset.Icc 1 N).filter Nat.Prime := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
      (Nat.le_of_mem_primeFactors hp).trans hnN⟩, Nat.prime_of_mem_primeFactors hp⟩
  have hfac : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self (n := n) (by omega)
  have hexpand : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) =
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p ^ (n.factorization p) :=
    Finset.prod_subset hsub fun p _ hpnot ↦ by
      rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]
  have hmap : (∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p ^ (n.factorization p)) =
      ∏ i : Fin (numPrimesUpTo N), (primesUpTo N i) ^ (primeExpVector N n i) := by
    rw [← map_primesUpTo_univ N, Finset.prod_map]; rfl
  exact hmap.symm.trans (hexpand.symm.trans hfac)

/-- Multivariate Bohr polynomial $B_N(a)(z) = \sum_{n=1}^N a_n \prod_{i=1}^{\pi(N)}
z_i^{v_{p_i}(n)}$ on $\mathbb{C}^{\pi(N)}$. -/
def bohrPoly (N : ℕ) (a : ℕ → ℂ) (z : Fin (numPrimesUpTo N) → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * ∏ i : Fin (numPrimesUpTo N), z i ^ (primeExpVector N n i)

theorem bohrPoly_def (N : ℕ) (a : ℕ → ℂ) (z : Fin (numPrimesUpTo N) → ℂ) :
    bohrPoly N a z =
      ∑ n ∈ Finset.Icc 1 N, a n * ∏ i : Fin (numPrimesUpTo N), z i ^ (primeExpVector N n i) := rfl

@[simp] theorem bohrPoly_zero (a : ℕ → ℂ) (z : Fin (numPrimesUpTo 0) → ℂ) : bohrPoly 0 a z = 0 := by
  simp [bohrPoly_def]

/-- Every Bohr polynomial `bohrPoly N a` is entire on `Fin (numPrimesUpTo N) → ℂ`. -/
theorem differentiable_bohrPoly (N : ℕ) (a : ℕ → ℂ) : Differentiable ℂ (bohrPoly N a) := by
  have haux : ∀ s : Finset ℕ, Differentiable ℂ fun z : Fin (numPrimesUpTo N) → ℂ ↦
      ∑ n ∈ s, a n * ∏ i : Fin (numPrimesUpTo N), z i ^ (primeExpVector N n i) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert n s hn ih =>
      simp_rw [Finset.sum_insert hn]
      exact ((differentiable_const (a n)).mul
        (differentiable_monomial_fun (primeExpVector N n))).add ih
  exact haux (Finset.Icc 1 N)

/-- Bundled Bohr lift `bohrHardy p hp N a : PolydiscHardy p (numPrimesUpTo N)` of a Dirichlet
polynomial $\sum_{n=1}^N a_n n^{-s}$ for $0 < p$. -/
def bohrHardy (p : ℝ) (hp : 0 < p) (N : ℕ) (a : ℕ → ℂ) : PolydiscHardy p (numPrimesUpTo N) :=
  PolydiscHardy.mkOfDifferentiableOn (bohrPoly N a)
    (differentiable_bohrPoly N a).differentiableOn
    (satisfiesPolydiscHardyBound_of_differentiable hp (differentiable_bohrPoly N a))

theorem bohrHardy_def (p : ℝ) (hp : 0 < p) (N : ℕ) (a : ℕ → ℂ) :
    bohrHardy p hp N a =
      PolydiscHardy.mkOfDifferentiableOn (bohrPoly N a)
        (differentiable_bohrPoly N a).differentiableOn
        (satisfiesPolydiscHardyBound_of_differentiable hp (differentiable_bohrPoly N a)) := rfl

@[simp] theorem bohrHardy_apply_of_mem {p : ℝ} (hp : 0 < p) (N : ℕ) (a : ℕ → ℂ)
    {z : Fin (numPrimesUpTo N) → ℂ} (hz : z ∈ unitPolydisc (numPrimesUpTo N)) :
    bohrHardy p hp N a z = bohrPoly N a z :=
  PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp] theorem bohrHardy_apply_of_notMem {p : ℝ} (hp : 0 < p) (N : ℕ) (a : ℕ → ℂ)
    {z : Fin (numPrimesUpTo N) → ℂ} (hz : z ∉ unitPolydisc (numPrimesUpTo N)) :
    bohrHardy p hp N a z = 0 :=
  PolydiscHardy.mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- Expansion of `bohrHardy` as a linear combination of `PolydiscHardy.monomial` along
`primeExpVector N`. -/
theorem bohrHardy_eq_sum_monomial (p : ℝ) [Fact (0 < p)] (N : ℕ) (a : ℕ → ℂ) :
    bohrHardy p Fact.out N a =
      ∑ n ∈ Finset.Icc 1 N,
        a n • PolydiscHardy.monomial p (numPrimesUpTo N) (primeExpVector N n) := by
  ext z hz
  rw [bohrHardy_apply_of_mem Fact.out N a hz, bohrPoly_def]
  have hsum : ∀ s : Finset ℕ,
      (∑ n ∈ s, a n • PolydiscHardy.monomial p (numPrimesUpTo N) (primeExpVector N n)) z =
        ∑ n ∈ s, a n * ∏ i : Fin (numPrimesUpTo N), z i ^ (primeExpVector N n i) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert n s hn ih =>
      rw [Finset.sum_insert hn, Finset.sum_insert hn, PolydiscHardy.add_apply,
        PolydiscHardy.smul_apply, PolydiscHardy.monomial_apply_of_mem _ hz, ih]
  exact (hsum (Finset.Icc 1 N)).symm

/-- Torus boundary norm identity for `bohrHardy`:
$\|\mathrm{bohrHardy}\,p\,N\,a\|^p =
\int_{\mathbb{T}^{\pi(N)}} |B_N(a)(e^{2\pi i\theta})|^p\,d\theta$. -/
theorem norm_bohrHardy_rpow (p : ℝ) (hp : 0 < p) (N : ℕ) (a : ℕ → ℂ) :
    ‖bohrHardy p hp N a‖ ^ p = polydiscRadialMean p (bohrPoly N a) (fun _ ↦ 1) :=
  norm_mkOfDifferentiableOn_rpow_eq_polydiscRadialMean_one hp (differentiable_bohrPoly N a)

/-! ### 5. Prime-Log $\mathbb{Z}$-Linear Independence and Bohr--Kronecker Mean Ergodic Theorem -/

/-- **$\mathbb{Z}$-linear independence of logarithms of distinct primes**: if $q : \mathrm{Fin}\,d
\hookrightarrow \mathbb{N}$ consists of prime numbers and $\sum_{i=1}^d k_i \log(q_i) = 0$ for
$k : \mathrm{Fin}\,d \to \mathbb{Z}$, then $k = 0$. -/
theorem eq_zero_of_sum_intCast_mul_log_prime_eq_zero {d : ℕ} (q : Fin d ↪ ℕ)
    (hq : ∀ i, Nat.Prime (q i)) {k : Fin d → ℤ}
    (hsum : ∑ i : Fin d, (k i : ℝ) * Real.log (q i : ℝ) = 0) :
    k = 0 := by
  let a : Fin d → ℕ := fun i ↦ (k i).toNat
  let b : Fin d → ℕ := fun i ↦ (-k i).toNat
  have hab : ∀ i : Fin d, (a i : ℤ) - (b i : ℤ) = k i := fun i ↦ by dsimp [a, b]; omega
  have hlog_prod : ∀ e : Fin d → ℕ,
      Real.log ((∏ i : Fin d, q i ^ e i : ℕ) : ℝ) =
        ∑ i : Fin d, (e i : ℝ) * Real.log (q i : ℝ) := fun e ↦ by
    rw [Nat.cast_prod, Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr (pow_ne_zero _ (hq i).ne_zero)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_pow, Real.log_pow]
  have hlog_eq : Real.log ((∏ i : Fin d, q i ^ a i : ℕ) : ℝ) =
      Real.log ((∏ i : Fin d, q i ^ b i : ℕ) : ℝ) := by
    rw [hlog_prod a, hlog_prod b]
    have hdiff : (∑ i : Fin d, (a i : ℝ) * Real.log (q i : ℝ)) -
        (∑ i : Fin d, (b i : ℝ) * Real.log (q i : ℝ)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      convert hsum using 2 with i
      rw [← sub_mul]; congr 1; exact_mod_cast hab i
    linarith
  have hpos : ∀ e : Fin d → ℕ, 0 < ((∏ i : Fin d, q i ^ e i : ℕ) : ℝ) := fun e ↦ by
    exact_mod_cast Finset.prod_pos fun i _ ↦ pow_pos (hq i).pos (e i)
  have hexp := congrArg Real.exp hlog_eq
  rw [Real.exp_log (hpos a), Real.exp_log (hpos b)] at hexp
  have hprod_eq : (∏ i : Fin d, q i ^ a i) = ∏ i : Fin d, q i ^ b i := Nat.cast_injective hexp
  have hfac_eval : ∀ (e : Fin d → ℕ) (j : Fin d),
      (∏ i : Fin d, q i ^ e i).factorization (q j) = e j := fun e j ↦ by
    rw [Nat.factorization_prod fun i _ ↦ pow_ne_zero (e i) (hq i).ne_zero]
    have hsum_ap : ∀ (s : Finset (Fin d)),
        (∑ i ∈ s, (q i ^ e i).factorization) (q j) =
          ∑ i ∈ s, (q i ^ e i).factorization (q j) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi _ => simp [Finset.sum_insert hi]
    rw [hsum_ap Finset.univ, Finset.sum_eq_single j]
    · rw [(hq j).factorization_pow, Finsupp.single_eq_same]
    · intro i _ hij
      rw [(hq i).factorization_pow, Finsupp.single_eq_of_ne' (q.injective.ne hij)]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  ext j
  have hajbj : a j = b j := by rw [← hfac_eval a j, hprod_eq, hfac_eval b j]
  have hkj := hab j; rw [hajbj, sub_self] at hkj; exact hkj.symm

/-- Linear Kronecker flow $t \mapsto \left(-\frac{t \log p_i}{2\pi}\right)_{i=1}^{\pi(N)}$ on the
torus `Fin (numPrimesUpTo N) → AddCircle (1 : ℝ)`. -/
def bohrFlow (N : ℕ) (t : ℝ) : Fin (numPrimesUpTo N) → AddCircle (1 : ℝ) :=
  fun i ↦ ((-t * Real.log (primesUpTo N i : ℝ) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))

theorem bohrFlow_def (N : ℕ) (t : ℝ) :
    bohrFlow N t =
      fun i ↦ ((-t * Real.log (primesUpTo N i : ℝ) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := rfl

@[simp, grind =] theorem bohrFlow_apply (N : ℕ) (t : ℝ) (i : Fin (numPrimesUpTo N)) :
    bohrFlow N t i =
      ((-t * Real.log (primesUpTo N i : ℝ) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := rfl

private lemma continuous_bohrFlow (N : ℕ) : Continuous (bohrFlow N) :=
  continuous_pi fun i ↦ QuotientAddGroup.continuous_mk.comp
    ((continuous_id.neg.mul (continuous_const (y := Real.log (primesUpTo N i : ℝ)))).div_const
      (2 * Real.pi))

/-- Exact Bohr evaluation identity: restricting `bohrPoly N a` to the torus along `bohrFlow N t`
recovers `dirichletPoly N a (Complex.I * t)`. -/
theorem dirichletPoly_mul_I_eq_bohrPoly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    dirichletPoly N a (Complex.I * (t : ℂ)) =
      bohrPoly N a (polydiscRadialPoint (fun _ ↦ 1) (bohrFlow N t)) := by
  rw [dirichletPoly_mul_I, bohrPoly_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  congr 1
  have hcoord : ∀ i : Fin (numPrimesUpTo N),
      (polydiscRadialPoint (fun _ ↦ 1) (bohrFlow N t) i) ^ (primeExpVector N n i) =
        Complex.exp (-Complex.I * (t : ℂ) *
          ((primeExpVector N n i : ℝ) * Real.log (primesUpTo N i : ℝ) : ℂ)) := fun i ↦ by
    rw [polydiscRadialPoint_apply, Complex.ofReal_one, one_mul, bohrFlow_apply,
      fourier_coe_apply, ← Complex.exp_nat_mul]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
  simp_rw [hcoord, ← Complex.exp_sum]
  congr 1
  have hlog : Real.log (n : ℝ) =
      ∑ i : Fin (numPrimesUpTo N),
        (primeExpVector N n i : ℝ) * Real.log (primesUpTo N i : ℝ) := by
    conv_lhs => rw [← prod_primesUpTo_pow_primeExpVector hn]
    rw [Nat.cast_prod, Real.log_prod fun i _ ↦
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (prime_primesUpTo N i).ne_zero)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_pow, Real.log_pow]
  rw [hlog]; push_cast; rw [Finset.mul_sum]

private lemma integral_mFourier_polydiscTorusMeasure {d : ℕ} (m : Fin d → ℤ) :
    ∫ θ, UnitAddTorus.mFourier m θ ∂(polydiscTorusMeasure d) = if m = 0 then 1 else 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  by_cases hm : m = 0
  · subst hm; simp [UnitAddTorus.mFourier_zero]
  · rw [ite_eq_right hm]
    have hexp : (fun θ : Fin d → AddCircle (1 : ℝ) ↦ UnitAddTorus.mFourier m θ) =
        fun θ ↦ ∏ i : Fin d, fourier (T := 1) (m i) (θ i) := rfl
    rw [hexp, polydiscTorusMeasure_def, MeasureTheory.integral_fin_nat_prod_eq_prod]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    dsimp at hi
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have horth := (orthonormal_iff_ite.mp (orthonormal_fourier (T := 1))) 0 (m i)
    rw [ContinuousMap.inner_toLp, ite_eq_right (Ne.symm hi)] at horth
    simpa [fourier_zero] using horth

private lemma tendsto_mean_exp_imag {ω : ℝ} (hω : ω ≠ 0) :
    Filter.Tendsto
      (fun T : ℝ ↦ (((2 * T)⁻¹ : ℝ) : ℂ) *
        ∫ t in (-T)..T, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)))
      Filter.atTop (𝓝 0) := by
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  let F : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) / (-Complex.I * (ω : ℂ))
  have hder : ∀ t : ℝ, HasDerivAt F (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) t := fun t ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ -Complex.I * (ω : ℂ) * (x : ℂ))
        (-Complex.I * (ω : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (ω : ℂ))
    refine (hd1.cexp.div_const (-Complex.I * (ω : ℂ))).congr_deriv ?_
    field_simp [Complex.I_ne_zero, hωC]
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by fun_prop
  have hnormF : ∀ t : ℝ, ‖F t‖ = |ω|⁻¹ := fun t ↦ by
    dsimp [F]
    have hre : (-Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 := by simp
    rw [norm_div, Complex.norm_exp, hre, Real.exp_zero, norm_mul, norm_neg, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, one_div]
  have hbound : ∀ᶠ T : ℝ in Filter.atTop,
      ‖(((2 * T)⁻¹ : ℝ) : ℂ) * ∫ t in (-T)..T, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))‖ ≤
        (|ω| * T)⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hder t)
      (hcont.intervalIntegrable (-T) T), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by linarith))]
    calc
      (2 * T)⁻¹ * ‖F T - F (-T)‖
        ≤ (2 * T)⁻¹ * (‖F T‖ + ‖F (-T)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = (2 * T)⁻¹ * (|ω|⁻¹ + |ω|⁻¹) := by rw [hnormF T, hnormF (-T)]
      _ = (|ω| * T)⁻¹ := by
          have hωa : |ω| ≠ 0 := abs_ne_zero.mpr hω
          field_simp [hT.ne', hωa]; ring
  exact squeeze_zero_norm' hbound (tendsto_inv_atTop_zero.comp
    (Filter.Tendsto.const_mul_atTop (abs_pos.mpr hω) Filter.tendsto_id))

private lemma tendsto_mean_mFourier_bohrFlow (N : ℕ) (m : Fin (numPrimesUpTo N) → ℤ) :
    Filter.Tendsto
      (fun T : ℝ ↦ (((2 * T)⁻¹ : ℝ) : ℂ) * ∫ t in (-T)..T, UnitAddTorus.mFourier m (bohrFlow N t))
      Filter.atTop
      (𝓝 (∫ θ, UnitAddTorus.mFourier m θ ∂(polydiscTorusMeasure (numPrimesUpTo N)))) := by
  rw [integral_mFourier_polydiscTorusMeasure]
  by_cases hm : m = 0
  · subst hm
    rw [ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, sub_neg_eq_add,
      ← Complex.ofReal_mul]
    rw [show (2 * T)⁻¹ * (T + T) = (1 : ℝ) by
      have h2T : 2 * T ≠ 0 := by linarith
      field_simp [h2T]; ring, Complex.ofReal_one]
  · rw [ite_eq_right hm]
    set ω : ℝ := ∑ i : Fin (numPrimesUpTo N), (m i : ℝ) * Real.log (primesUpTo N i : ℝ)
    have hω : ω ≠ 0 := fun h0 ↦
      hm (eq_zero_of_sum_intCast_mul_log_prime_eq_zero (primesUpTo N) (prime_primesUpTo N) h0)
    have hpt : ∀ t : ℝ, UnitAddTorus.mFourier m (bohrFlow N t) =
        Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := fun t ↦ by
      change (∏ i : Fin (numPrimesUpTo N), fourier (T := 1) (m i) (bohrFlow N t i)) = _
      have hfac : ∀ i : Fin (numPrimesUpTo N),
          fourier (T := 1) (m i) (bohrFlow N t i) =
            Complex.exp (-Complex.I * ((m i : ℝ) * Real.log (primesUpTo N i : ℝ) : ℂ) * (t : ℂ)) :=
          fun i ↦ by
        rw [bohrFlow_apply, fourier_coe_apply]; congr 1
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi]
      simp_rw [hfac, ← Complex.exp_sum]; congr 1
      dsimp [ω]; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hpt]; exact tendsto_mean_exp_imag hω

/-- **Bohr--Kronecker Mean Ergodic Theorem (continuous complex observables)**: for every continuous
function $G$ on the torus `Fin (numPrimesUpTo N) → AddCircle (1 : ℝ)`, the vertical time average
along `bohrFlow N` converges to the Haar torus integral of $G$. -/
theorem tendsto_mean_bohrFlow_continuous (N : ℕ)
    {G : (Fin (numPrimesUpTo N) → AddCircle (1 : ℝ)) → ℂ} (hG : Continuous G) :
    Filter.Tendsto
      (fun T : ℝ ↦ (((2 * T)⁻¹ : ℝ) : ℂ) * ∫ t in (-T)..T, G (bohrFlow N t))
      Filter.atTop
      (𝓝 (∫ θ, G θ ∂(polydiscTorusMeasure (numPrimesUpTo N)))) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let μ := polydiscTorusMeasure (numPrimesUpTo N)
  let Gc : C(UnitAddTorus (Fin (numPrimesUpTo N)), ℂ) := ⟨G, hG⟩
  let S := Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin (numPrimesUpTo N))))
  have hspan_lim : ∀ g ∈ S,
      Filter.Tendsto
        (fun T : ℝ ↦ (((2 * T)⁻¹ : ℝ) : ℂ) * ∫ t in (-T)..T, g (bohrFlow N t))
        Filter.atTop (𝓝 (∫ θ, g θ ∂μ)) := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨m, rfl⟩; exact tendsto_mean_mFourier_bohrFlow N m
    · simp only [ContinuousMap.zero_apply, intervalIntegral.integral_zero, mul_zero,
        MeasureTheory.integral_zero]
      exact tendsto_const_nhds
    · intro f₁ f₂ _ _ ih₁ ih₂
      have hadd := ih₁.add ih₂
      have hf₁_int : Integrable (fun θ ↦ f₁ θ) μ :=
        f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hf₂_int : Integrable (fun θ ↦ f₂ θ) μ :=
        f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← MeasureTheory.integral_add hf₁_int hf₂_int] at hadd
      refine hadd.congr fun T ↦ ?_
      simp_rw [ContinuousMap.add_apply]
      rw [intervalIntegral.integral_add
        (f := fun t ↦ f₁ (bohrFlow N t)) (g := fun t ↦ f₂ (bohrFlow N t))
        ((f₁.continuous.comp (continuous_bohrFlow N)).intervalIntegrable (-T) T)
        ((f₂.continuous.comp (continuous_bohrFlow N)).intervalIntegrable (-T) T), mul_add]
    · intro c f _ ih
      have hsmul := ih.const_mul c
      rw [← MeasureTheory.integral_const_mul] at hsmul
      refine hsmul.congr fun T ↦ ?_
      simp_rw [ContinuousMap.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
      ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem_cl : Gc ∈ closure (S : Set C(UnitAddTorus (Fin (numPrimesUpTo N)), ℂ)) := by
    have htop := UnitAddTorus.span_mFourier_closure_eq_top (d := Fin (numPrimesUpTo N))
    change Gc ∈ (S.topologicalClosure : Set C(UnitAddTorus (Fin (numPrimesUpTo N)), ℂ))
    rw [htop]; trivial
  obtain ⟨g, hgS, hg_dist⟩ := Metric.mem_closure_iff.mp hmem_cl (ε / 3) (by positivity)
  rw [dist_eq_norm] at hg_dist
  have hpt_le : ∀ θ : UnitAddTorus (Fin (numPrimesUpTo N)), ‖G θ - g θ‖ ≤ ε / 3 := fun θ ↦
    (ContinuousMap.norm_coe_le_norm (Gc - g) θ).trans hg_dist.le
  have hlim_g := Metric.tendsto_nhds.mp (hspan_lim g hgS) (ε / 3) (by positivity)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hlim_g] with T hT hgT
  rw [dist_eq_norm] at hgT ⊢
  have hG_ci : IntervalIntegrable (fun t ↦ G (bohrFlow N t)) volume (-T) T :=
    (hG.comp (continuous_bohrFlow N)).intervalIntegrable (-T) T
  have hg_ci : IntervalIntegrable (fun t ↦ g (bohrFlow N t)) volume (-T) T :=
    (g.continuous.comp (continuous_bohrFlow N)).intervalIntegrable (-T) T
  have hG_mi : Integrable G μ :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_mi : Integrable (fun θ ↦ g θ) μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff1 : ‖(((2 * T)⁻¹ : ℝ) : ℂ) * (∫ t in (-T)..T, G (bohrFlow N t)) -
      (((2 * T)⁻¹ : ℝ) : ℂ) * (∫ t in (-T)..T, g (bohrFlow N t))‖ ≤ ε / 3 := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hG_ci hg_ci, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
    have hint_le : ‖∫ t in (-T)..T, (G (bohrFlow N t) - g (bohrFlow N t))‖ ≤
        ∫ _t in (-T)..T, (ε / 3) :=
      intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Eventually.of_forall fun t _ ↦ hpt_le (bohrFlow N t)) intervalIntegrable_const
    calc
      (2 * T)⁻¹ * ‖∫ t in (-T)..T, (G (bohrFlow N t) - g (bohrFlow N t))‖
        ≤ (2 * T)⁻¹ * ∫ _t in (-T)..T, (ε / 3) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ε / 3 := by
          simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]
          have h2T : 2 * T ≠ 0 := by linarith
          field_simp [h2T]; ring
  have hdiff3 : ‖(∫ θ, g θ ∂μ) - (∫ θ, G θ ∂μ)‖ ≤ ε / 3 := by
    rw [← MeasureTheory.integral_sub hg_mi hG_mi]
    calc
      ‖∫ θ, (g θ - G θ) ∂μ‖ ≤ ∫ _θ, (ε / 3) ∂μ :=
        norm_integral_le_of_norm_le (integrable_const _)
          (Eventually.of_forall fun θ ↦ by rw [norm_sub_rev]; exact hpt_le θ)
      _ = ε / 3 := by rw [integral_const, probReal_univ, one_smul]
  set A := (((2 * T)⁻¹ : ℝ) : ℂ) * ∫ t in (-T)..T, G (bohrFlow N t)
  set B := (((2 * T)⁻¹ : ℝ) : ℂ) * ∫ t in (-T)..T, g (bohrFlow N t)
  set C := ∫ θ, g θ ∂μ
  set D := ∫ θ, G θ ∂μ
  have hsplit : A - D = (A - B) + (B - C) + (C - D) := by abel
  rw [hsplit]
  calc
    ‖(A - B) + (B - C) + (C - D)‖ ≤ ‖A - B‖ + ‖B - C‖ + ‖C - D‖ := by
      linarith [norm_add_le ((A - B) + (B - C)) (C - D), norm_add_le (A - B) (B - C)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma tendsto_mean_bohrFlow_continuous_real (N : ℕ)
    {Φ : (Fin (numPrimesUpTo N) → AddCircle (1 : ℝ)) → ℝ} (hΦ : Continuous Φ) :
    Filter.Tendsto
      (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, Φ (bohrFlow N t))
      Filter.atTop
      (𝓝 (∫ θ, Φ θ ∂(polydiscTorusMeasure (numPrimesUpTo N)))) := by
  have hc := (Complex.continuous_re.tendsto _).comp
    (tendsto_mean_bohrFlow_continuous N (G := fun θ ↦ (Φ θ : ℂ))
      (Complex.continuous_ofReal.comp hΦ))
  have hre_int : (∫ θ, ((Φ θ : ℝ) : ℂ) ∂(polydiscTorusMeasure (numPrimesUpTo N))).re =
      ∫ θ, Φ θ ∂(polydiscTorusMeasure (numPrimesUpTo N)) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM]
    · rfl
    · have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
      exact (Complex.continuous_ofReal.comp hΦ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  dsimp only [Function.comp_def] at hc
  rw [hre_int] at hc
  refine hc.congr fun T ↦ ?_
  have hiv : (∫ t in (-T)..T, ((Φ (bohrFlow N t) : ℝ) : ℂ)) =
      (((∫ t in (-T)..T, Φ (bohrFlow N t)) : ℝ) : ℂ) := by
    simpa using (Complex.ofRealCLM.intervalIntegral_comp_comm
      ((hΦ.comp (continuous_bohrFlow N)).intervalIntegrable (-T) T))
  rw [hiv, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Bohr--Kronecker Mean Ergodic Theorem (`HasDirichletHardyNormPow` form)**: for every $0 < p$,
$N \in \mathbb{N}$, and $a : \mathbb{N} \to \mathbb{C}$, the vertical mean $p$-th power of the
Dirichlet polynomial $\sum_{n=1}^N a_n n^{-s}$ converges to $\|\mathrm{bohrHardy}\,p\,N\,a\|^p$. -/
theorem hasDirichletHardyNormPow_dirichletPoly {p : ℝ} (hp : 0 < p) (N : ℕ) (a : ℕ → ℂ) :
    HasDirichletHardyNormPow p (dirichletPoly N a) (‖bohrHardy p hp N a‖ ^ p) := by
  rw [hasDirichletHardyNormPow_iff, norm_bohrHardy_rpow, polydiscRadialMean_def]
  let Φ : (Fin (numPrimesUpTo N) → AddCircle (1 : ℝ)) → ℝ :=
    fun θ ↦ ‖bohrPoly N a (polydiscRadialPoint (fun _ ↦ 1) θ)‖ ^ p
  have hΦ : Continuous Φ :=
    (((differentiable_bohrPoly N a).continuous.comp
      (continuous_polydiscRadialPoint (fun _ ↦ 1))).norm).rpow_const fun _ ↦ Or.inr hp.le
  refine (tendsto_mean_bohrFlow_continuous_real N hΦ).congr fun T ↦ ?_
  rw [dirichletMeanIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp [Φ]; rw [dirichletPoly_mul_I_eq_bohrPoly]

/-- **Bohr--Kronecker Norm Identity**: for every $0 < p$, $N \in \mathbb{N}$, and
$a : \mathbb{N} \to \mathbb{C}$, the mean-value Dirichlet Hardy norm of $\sum_{n=1}^N a_n n^{-s}$
equals the `PolydiscHardy` norm of its Bohr lift:
$\|\sum_{n=1}^N a_n n^{-s}\|_{\mathcal{H}^p} = \|\mathrm{bohrHardy}\,p\,N\,a\|$. -/
theorem dirichletHardyNorm_dirichletPoly_eq_norm_bohrHardy {p : ℝ} (hp : 0 < p) (N : ℕ)
    (a : ℕ → ℂ) :
    dirichletHardyNorm p (dirichletPoly N a) = ‖bohrHardy p hp N a‖ := by
  rw [dirichletHardyNorm_eq_of_hasDirichletHardyNormPow
    (hasDirichletHardyNormPow_dirichletPoly hp N a),
    ← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

end Papers.arxiv_2203_12349
