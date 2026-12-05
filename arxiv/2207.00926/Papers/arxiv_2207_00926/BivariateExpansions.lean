module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.AuxiliaryH
public import Papers.arxiv_2207_00926.HermiteDerivatives
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.CovarianceSigns

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fourth-Order Bivariate Gaussian Covariance Expansions for `arXiv:2207.00926v1`

This module formalizes Lemma 2 (`\label{lem-4}`, parts `(P1)`, `(P2)`, and `(P3)`) of Mei, Yu, and
Jiang (*Asymptotic Uncertainty of False Discovery Proportion*, `arXiv:2207.00926v1`,
`Supp.tex:232-401`), establishing uniform fourth-order Taylor expansions of
`bivariateRejectCov` and `covTest t μ Sigma i j` in $\sigma_{ij} \in [-1, 1]$ with universal
constants independent of $(t, \mu, \Sigma, p)$.

## Main declarations

- `Papers.arxiv_2207_00926.bivariateCovApprox`: the cubic Hermite–correlation Taylor polynomial
  in $\rho$ for `bivariateRejectCov μ₁ μ₂ t ρ`.
- `Papers.arxiv_2207_00926.bivariateExpandConst`: the explicit universal remainder constant
  bounding `|bivariateRejectCov μ₁ μ₂ t ρ - bivariateCovApprox μ₁ μ₂ t ρ| / ρ ^ 4`.
- `Papers.arxiv_2207_00926.bivariateRejectCov_taylor_bound`: uniform fourth-order Taylor
  remainder bound for all $t \in (0, 1)$, $\mu_1, \mu_2 \in \mathbb{R}$, and $|\rho| \le 1$.
- `Papers.arxiv_2207_00926.lem4_P1`: fourth-order expansion (`P1`) for alternative pairs
  $i \neq j \in \mathcal{H}_1$.
- `Papers.arxiv_2207_00926.lem4_P2_eq`, `lem4_P2_in_Icc`, `lem4_P2_outside_Ioo`: fourth-order
  expansion and `Hfun` / `Cmax` upper and lower enclosures (`P2`) for cross pairs
  $i \in \mathcal{H}_1, j \in \mathcal{H}_0$.
- `Papers.arxiv_2207_00926.lem4_P3`: fourth-order expansion (`P3`) for true null pairs
  $i \neq j \in \mathcal{H}_0$.

## Source correspondence

- `Supp.tex` Section 2, Lemma `\label{lem-4}` (lines 232–259) and proof (lines 262–401).
- In `Supp.tex:241-253`, `(P2)` prints `C_{t/2}^j(2) - C_{1-t/2}^j(2)` and `\mu_j` with the null
  and alternative indices `(i, j)` transposed relative to its proof (`Supp.tex:384-393`); here
  `i ∈ H1 μ` carries the nonzero signal `μ i` while `j ∈ H0 μ` has `μ j = 0`, matching the
  proof text (`Supp.tex:384-393`) and `(Cond-1)` (`FDP-JASA.tex:194`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2207_00926

/-! ### Cubic Taylor Polynomial and Kernel Factorization Infrastructure -/

section BivariateKernelTaylor

/-- Cubic Hermite–correlation Taylor polynomial in `ρ` for `bivariateRejectCov μ₁ μ₂ t ρ`. -/
def bivariateCovApprox (μ₁ μ₂ t ρ : ℝ) : ℝ :=
  (Ccoef t μ₁ 1 - Ccoef (2 - t) μ₁ 1) * (Ccoef t μ₂ 1 - Ccoef (2 - t) μ₂ 1) * ρ +
    (1 / 2 : ℝ) * (Ccoef t μ₁ 2 - Ccoef (2 - t) μ₁ 2) *
      (Ccoef t μ₂ 2 - Ccoef (2 - t) μ₂ 2) * ρ ^ 2 +
    (1 / 6 : ℝ) * (Ccoef t μ₁ 3 - Ccoef (2 - t) μ₁ 3) *
      (Ccoef t μ₂ 3 - Ccoef (2 - t) μ₂ 3) * ρ ^ 3

/-- Definitional equality for `bivariateCovApprox`. -/
theorem bivariateCovApprox_def (μ₁ μ₂ t ρ : ℝ) :
    bivariateCovApprox μ₁ μ₂ t ρ =
      (Ccoef t μ₁ 1 - Ccoef (2 - t) μ₁ 1) * (Ccoef t μ₂ 1 - Ccoef (2 - t) μ₂ 1) * ρ +
        (1 / 2 : ℝ) * (Ccoef t μ₁ 2 - Ccoef (2 - t) μ₁ 2) *
          (Ccoef t μ₂ 2 - Ccoef (2 - t) μ₂ 2) * ρ ^ 2 +
        (1 / 6 : ℝ) * (Ccoef t μ₁ 3 - Ccoef (2 - t) μ₁ 3) *
          (Ccoef t μ₂ 3 - Ccoef (2 - t) μ₂ 3) * ρ ^ 3 :=
  rfl

/-- Elementary exponential kernel `K(c, r) = (1 + r)^(-1/2) * exp(-c / (1 + r))`. -/
private def kernF0 (c r : ℝ) : ℝ :=
  (Real.sqrt (1 + r))⁻¹ * Real.exp (-c / (1 + r))

private def kernF1 (c r : ℝ) : ℝ :=
  kernF0 c r * (c * (1 + r)⁻¹ ^ 2 - (1 / 2 : ℝ) * (1 + r)⁻¹)

private def kernF2 (c r : ℝ) : ℝ :=
  kernF0 c r * (c ^ 2 * (1 + r)⁻¹ ^ 4 - 3 * c * (1 + r)⁻¹ ^ 3 +
    (3 / 4 : ℝ) * (1 + r)⁻¹ ^ 2)

private def kernF3 (c r : ℝ) : ℝ :=
  kernF0 c r * (c ^ 3 * (1 + r)⁻¹ ^ 6 - (15 / 2 : ℝ) * c ^ 2 * (1 + r)⁻¹ ^ 5 +
    (45 / 4 : ℝ) * c * (1 + r)⁻¹ ^ 4 - (15 / 8 : ℝ) * (1 + r)⁻¹ ^ 3)

private lemma hasDerivAt_inv_one_add {r : ℝ} (hr : -1 < r) :
    HasDerivAt (fun x : ℝ => (1 + x)⁻¹) (-((1 + r)⁻¹ ^ 2)) r := by
  have h1 : 1 + r ≠ 0 := by linarith
  have hw : HasDerivAt (fun x : ℝ => 1 + x) 1 r := (hasDerivAt_id r).const_add 1
  refine (hw.inv h1).congr_deriv ?_
  field_simp [h1]

private lemma hasDerivAt_inv_one_add_pow {r : ℝ} (hr : -1 < r) (k : ℕ) :
    HasDerivAt (fun x : ℝ => (1 + x)⁻¹ ^ k)
      (-(k : ℝ) * (1 + r)⁻¹ ^ (k + 1)) r := by
  refine ((hasDerivAt_inv_one_add hr).pow k).congr_deriv ?_
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    ring

private lemma hasDerivAt_kernF0 (c : ℝ) {r : ℝ} (hr : -1 < r) :
    HasDerivAt (kernF0 c) (kernF1 c r) r := by
  have hpos : 0 < 1 + r := by linarith
  have hsq_ne : Real.sqrt (1 + r) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hw : HasDerivAt (fun x : ℝ => 1 + x) 1 r := (hasDerivAt_id r).const_add 1
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x)) (1 / (2 * Real.sqrt (1 + r))) r :=
    hw.sqrt hpos.ne'
  have hinv_sqrt : HasDerivAt (fun x : ℝ => (Real.sqrt (1 + x))⁻¹)
      (-((1 / 2 : ℝ) * (Real.sqrt (1 + r))⁻¹ * (1 + r)⁻¹)) r := by
    refine (hsqrt.inv hsq_ne).congr_deriv ?_
    have hsq2 : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt hpos.le
    field_simp [hpos.ne', hsq_ne]
    rw [hsq2]
  have hexp_arg : HasDerivAt (fun x : ℝ => -c / (1 + x)) (c * (1 + r)⁻¹ ^ 2) r := by
    have h := (hasDerivAt_inv_one_add hr).const_mul (-c)
    refine h.congr_deriv ?_
    ring
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-c / (1 + x)))
      (Real.exp (-c / (1 + r)) * (c * (1 + r)⁻¹ ^ 2)) r :=
    hexp_arg.exp
  refine (hinv_sqrt.mul hexp).congr_deriv ?_
  simp only [kernF1, kernF0]
  ring

private lemma hasDerivAt_kernF1 (c : ℝ) {r : ℝ} (hr : -1 < r) :
    HasDerivAt (kernF1 c) (kernF2 c r) r := by
  have h0 := hasDerivAt_kernF0 c hr
  have hp2 := hasDerivAt_inv_one_add_pow hr 2
  have hp1 := hasDerivAt_inv_one_add hr
  have hpoly : HasDerivAt (fun x : ℝ => c * (1 + x)⁻¹ ^ 2 - (1 / 2 : ℝ) * (1 + x)⁻¹)
      (-2 * c * (1 + r)⁻¹ ^ 3 + (1 / 2 : ℝ) * (1 + r)⁻¹ ^ 2) r := by
    have h1 := hp2.const_mul c
    have h2 := hp1.const_mul (1 / 2 : ℝ)
    refine (h1.sub h2).congr_deriv ?_
    push_cast
    ring
  refine (h0.mul hpoly).congr_deriv ?_
  simp only [kernF2, kernF1]
  ring

private lemma hasDerivAt_kernF2 (c : ℝ) {r : ℝ} (hr : -1 < r) :
    HasDerivAt (kernF2 c) (kernF3 c r) r := by
  have h0 := hasDerivAt_kernF0 c hr
  have hp4 := hasDerivAt_inv_one_add_pow hr 4
  have hp3 := hasDerivAt_inv_one_add_pow hr 3
  have hp2 := hasDerivAt_inv_one_add_pow hr 2
  have hpoly : HasDerivAt
      (fun x : ℝ => c ^ 2 * (1 + x)⁻¹ ^ 4 - 3 * c * (1 + x)⁻¹ ^ 3 +
        (3 / 4 : ℝ) * (1 + x)⁻¹ ^ 2)
      (-4 * c ^ 2 * (1 + r)⁻¹ ^ 5 + 9 * c * (1 + r)⁻¹ ^ 4 -
        (3 / 2 : ℝ) * (1 + r)⁻¹ ^ 3) r := by
    have h1 := hp4.const_mul (c ^ 2)
    have h2 := hp3.const_mul (3 * c)
    have h3 := hp2.const_mul (3 / 4 : ℝ)
    refine ((h1.sub h2).add h3).congr_deriv ?_
    push_cast
    ring
  refine (h0.mul hpoly).congr_deriv ?_
  simp only [kernF3, kernF1]
  ring

private lemma contDiffAt_kernF0 (c : ℝ) {r : ℝ} (hr : -1 < r) :
    ContDiffAt ℝ ⊤ (kernF0 c) r := by
  have hpos : 0 < 1 + r := by linarith
  have hadd : ContDiffAt ℝ ⊤ (fun x : ℝ => 1 + x) r := contDiffAt_const.add contDiffAt_id
  have hsqrt : ContDiffAt ℝ ⊤ (fun x : ℝ => Real.sqrt (1 + x)) r := hadd.sqrt hpos.ne'
  have hinv_sqrt : ContDiffAt ℝ ⊤ (fun x : ℝ => (Real.sqrt (1 + x))⁻¹) r :=
    hsqrt.inv (Real.sqrt_pos.mpr hpos).ne'
  have hexp : ContDiffAt ℝ ⊤ (fun x : ℝ => Real.exp (-c / (1 + x))) r :=
    ((contDiffAt_const.div hadd hpos.ne')).exp
  exact hinv_sqrt.mul hexp

private lemma iteratedDeriv_kernF0_zero (c r : ℝ) :
    iteratedDeriv 0 (kernF0 c) r = kernF0 c r := by
  rw [iteratedDeriv_zero]

private lemma iteratedDeriv_kernF0_one (c : ℝ) {r : ℝ} (hr : -1 < r) :
    iteratedDeriv 1 (kernF0 c) r = kernF1 c r := by
  rw [iteratedDeriv_one, (hasDerivAt_kernF0 c hr).deriv]

private lemma iteratedDeriv_kernF0_two (c : ℝ) {r : ℝ} (hr : -1 < r) :
    iteratedDeriv 2 (kernF0 c) r = kernF2 c r := by
  have hnhds : Ioi (-1 : ℝ) ∈ 𝓝 r := isOpen_Ioi.mem_nhds hr
  have hev : deriv (kernF0 c) =ᶠ[𝓝 r] kernF1 c := by
    filter_upwards [hnhds] with x hx
    exact (hasDerivAt_kernF0 c hx).deriv
  rw [iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq, (hasDerivAt_kernF1 c hr).deriv]

private lemma iteratedDeriv_kernF0_three (c : ℝ) {r : ℝ} (hr : -1 < r) :
    iteratedDeriv 3 (kernF0 c) r = kernF3 c r := by
  have hnhds : Ioi (-1 : ℝ) ∈ 𝓝 r := isOpen_Ioi.mem_nhds hr
  have hev1 : deriv (kernF0 c) =ᶠ[𝓝 r] kernF1 c := by
    filter_upwards [hnhds] with x hx
    exact (hasDerivAt_kernF0 c hx).deriv
  have hev2 : deriv (deriv (kernF0 c)) =ᶠ[𝓝 r] kernF2 c := by
    filter_upwards [hnhds] with x hx
    have hsub : deriv (kernF0 c) =ᶠ[𝓝 x] kernF1 c := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact (hasDerivAt_kernF0 c hy).deriv
    rw [hsub.deriv_eq, (hasDerivAt_kernF1 c hx).deriv]
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, hev2.deriv_eq,
    (hasDerivAt_kernF2 c hr).deriv]

private lemma pow_mul_exp_neg_two_thirds_le (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    c ^ m * Real.exp (-(2 / 3 : ℝ) * c) ≤ (3 / 2 : ℝ) ^ m * (m.factorial : ℝ) := by
  have hexp := Real.pow_div_factorial_le_exp (x := (2 / 3 : ℝ) * c) (by positivity) m
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have hmul : ((2 / 3 : ℝ) * c) ^ m * Real.exp (-(2 / 3 : ℝ) * c) ≤ (m.factorial : ℝ) := by
    rw [show -(2 / 3 : ℝ) * c = -((2 / 3 : ℝ) * c) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    have h1 := mul_le_mul_of_nonneg_right hexp hfac_pos.le
    rw [div_mul_cancel₀ _ hfac_pos.ne'] at h1
    linarith
  have hcoef : (3 / 2 : ℝ) ^ m * (2 / 3 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  calc c ^ m * Real.exp (-(2 / 3 : ℝ) * c)
      = ((3 / 2 : ℝ) ^ m * (2 / 3 : ℝ) ^ m) * c ^ m * Real.exp (-(2 / 3 : ℝ) * c) := by
          rw [hcoef, one_mul]
    _ = (3 / 2 : ℝ) ^ m * (((2 / 3 : ℝ) * c) ^ m * Real.exp (-(2 / 3 : ℝ) * c)) := by
          rw [mul_pow]; ring
    _ ≤ (3 / 2 : ℝ) ^ m * (m.factorial : ℝ) := mul_le_mul_of_nonneg_left hmul (by positivity)

private lemma abs_kernF0_le {c r : ℝ} (hc : 0 ≤ c) (hr : r ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    |kernF0 c r| ≤ 2 * Real.exp (-(2 / 3 : ℝ) * c) := by
  have hpos : 0 < 1 + r := by linarith [hr.1]
  have hge : (1 / 2 : ℝ) ≤ 1 + r := by linarith [hr.1]
  have hle : 1 + r ≤ (3 / 2 : ℝ) := by linarith [hr.2]
  have hsq_inv : (Real.sqrt (1 + r))⁻¹ ≤ 2 := by
    have h14 : (1 / 4 : ℝ) ≤ 1 + r := by linarith
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 + r) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf).trans (by norm_num)
  have hexp_le : Real.exp (-c / (1 + r)) ≤ Real.exp (-(2 / 3 : ℝ) * c) := by
    rw [Real.exp_le_exp]
    have hinv : (2 / 3 : ℝ) ≤ (1 + r)⁻¹ := by
      exact le_inv_of_le_inv₀ (by positivity) (by linarith)
    have hmul : (2 / 3 : ℝ) * c ≤ (1 + r)⁻¹ * c := mul_le_mul_of_nonneg_right hinv hc
    linarith [show -c / (1 + r) = -((1 + r)⁻¹ * c) by ring]
  have hnonneg : 0 ≤ kernF0 c r := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.exp_pos _).le
  rw [abs_of_nonneg hnonneg, kernF0]
  exact mul_le_mul hsq_inv hexp_le (Real.exp_pos _).le (by norm_num)

private lemma abs_kernF_pow_le {c r : ℝ} (hc : 0 ≤ c) (hr : r ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (m k : ℕ) :
    |kernF0 c r * (c ^ m * (1 + r)⁻¹ ^ k)| ≤
      2 * (2 : ℝ) ^ k * ((3 / 2 : ℝ) ^ m * (m.factorial : ℝ)) := by
  have hpos : 0 < 1 + r := by linarith [hr.1]
  have hinv_le : (1 + r)⁻¹ ≤ 2 :=
    (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith [hr.1])).trans (by norm_num)
  have h0 := abs_kernF0_le hc hr
  have hexp : c ^ m * Real.exp (-(2 / 3 : ℝ) * c) ≤ (3 / 2 : ℝ) ^ m * (m.factorial : ℝ) :=
    pow_mul_exp_neg_two_thirds_le m hc
  have hnonneg : 0 ≤ kernF0 c r := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.exp_pos _).le
  rw [abs_of_nonneg hnonneg] at h0
  rw [abs_mul, abs_of_nonneg hnonneg, abs_mul, abs_pow, abs_pow, abs_of_nonneg hc,
    abs_of_pos (inv_pos.mpr hpos)]
  calc kernF0 c r * (c ^ m * (1 + r)⁻¹ ^ k)
      ≤ (2 * Real.exp (-(2 / 3 : ℝ) * c)) * (c ^ m * (2 : ℝ) ^ k) := by gcongr
    _ = 2 * (2 : ℝ) ^ k * (c ^ m * Real.exp (-(2 / 3 : ℝ) * c)) := by ring
    _ ≤ 2 * (2 : ℝ) ^ k * ((3 / 2 : ℝ) ^ m * (m.factorial : ℝ)) := by gcongr

private lemma abs_kernF_le_universal {c r : ℝ} (hc : 0 ≤ c) (hr : r ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    |kernF0 c r| ≤ 2 ∧ |kernF1 c r| ≤ 16 ∧ |kernF2 c r| ≤ 250 ∧ |kernF3 c r| ≤ 6000 := by
  have hbnd : ∀ m k : ℕ, |kernF0 c r * (c ^ m * (1 + r)⁻¹ ^ k)| ≤
      2 * (2 : ℝ) ^ k * ((3 / 2 : ℝ) ^ m * (m.factorial : ℝ)) :=
    fun m k => abs_kernF_pow_le hc hr m k
  have h0 : |kernF0 c r| ≤ 2 := by
    have h := hbnd 0 0
    simpa using h
  have h1 : |kernF1 c r| ≤ 16 := by
    have ha : |kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 2)| ≤ 12 :=
      (hbnd 1 2).trans (by norm_num [Nat.factorial])
    have hb : |kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 1)| ≤ 4 :=
      (hbnd 0 1).trans (by norm_num [Nat.factorial])
    have hsplit : kernF1 c r = kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 2) -
        (1 / 2 : ℝ) * (kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 1)) := by
      simp only [kernF1, pow_one, pow_zero, one_mul]; ring
    calc |kernF1 c r|
        = |kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 2) -
            (1 / 2 : ℝ) * (kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 1))| := by rw [hsplit]
      _ ≤ |kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 2)| +
            |(1 / 2 : ℝ) * (kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 1))| := abs_sub _ _
      _ = |kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 2)| +
            (1 / 2 : ℝ) * |kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 1)| := by
          rw [abs_mul (1 / 2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 12 + (1 / 2 : ℝ) * 4 := by gcongr
      _ ≤ 16 := by norm_num
  have h2 : |kernF2 c r| ≤ 250 := by
    have ha : |kernF0 c r * (c ^ 2 * (1 + r)⁻¹ ^ 4)| ≤ 144 :=
      (hbnd 2 4).trans (by norm_num [Nat.factorial])
    have hb : |kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 3)| ≤ 24 :=
      (hbnd 1 3).trans (by norm_num [Nat.factorial])
    have hc0 : |kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 2)| ≤ 8 :=
      (hbnd 0 2).trans (by norm_num [Nat.factorial])
    have hsplit : kernF2 c r = kernF0 c r * (c ^ 2 * (1 + r)⁻¹ ^ 4) -
        3 * (kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 3)) +
        (3 / 4 : ℝ) * (kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 2)) := by
      simp only [kernF2, pow_one, pow_zero, one_mul]; ring
    calc |kernF2 c r|
        = |kernF0 c r * (c ^ 2 * (1 + r)⁻¹ ^ 4) -
            3 * (kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 3)) +
            (3 / 4 : ℝ) * (kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 2))| := by rw [hsplit]
      _ ≤ |kernF0 c r * (c ^ 2 * (1 + r)⁻¹ ^ 4) -
            3 * (kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 3))| +
            |(3 / 4 : ℝ) * (kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 2))| := abs_add_le _ _
      _ ≤ (|kernF0 c r * (c ^ 2 * (1 + r)⁻¹ ^ 4)| +
            |3 * (kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 3))|) +
            |(3 / 4 : ℝ) * (kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 2))| :=
          add_le_add (abs_sub _ _) le_rfl
      _ = |kernF0 c r * (c ^ 2 * (1 + r)⁻¹ ^ 4)| +
            3 * |kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 3)| +
            (3 / 4 : ℝ) * |kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 2)| := by
          rw [abs_mul (3 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_mul (3 / 4 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      _ ≤ 144 + 3 * 24 + (3 / 4 : ℝ) * 8 := by gcongr
      _ ≤ 250 := by norm_num
  have h3 : |kernF3 c r| ≤ 6000 := by
    have ha : |kernF0 c r * (c ^ 3 * (1 + r)⁻¹ ^ 6)| ≤ 2592 :=
      (hbnd 3 6).trans (by norm_num [Nat.factorial])
    have hb : |kernF0 c r * (c ^ 2 * (1 + r)⁻¹ ^ 5)| ≤ 288 :=
      (hbnd 2 5).trans (by norm_num [Nat.factorial])
    have hc1 : |kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 4)| ≤ 48 :=
      (hbnd 1 4).trans (by norm_num [Nat.factorial])
    have hd : |kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 3)| ≤ 16 :=
      (hbnd 0 3).trans (by norm_num [Nat.factorial])
    have hsplit : kernF3 c r = kernF0 c r * (c ^ 3 * (1 + r)⁻¹ ^ 6) -
        (15 / 2 : ℝ) * (kernF0 c r * (c ^ 2 * (1 + r)⁻¹ ^ 5)) +
        (45 / 4 : ℝ) * (kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 4)) -
        (15 / 8 : ℝ) * (kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 3)) := by
      simp only [kernF3, pow_one, pow_zero, one_mul]; ring
    calc |kernF3 c r|
        = |kernF0 c r * (c ^ 3 * (1 + r)⁻¹ ^ 6) -
            (15 / 2 : ℝ) * (kernF0 c r * (c ^ 2 * (1 + r)⁻¹ ^ 5)) +
            (45 / 4 : ℝ) * (kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 4)) -
            (15 / 8 : ℝ) * (kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 3))| := by rw [hsplit]
      _ ≤ |kernF0 c r * (c ^ 3 * (1 + r)⁻¹ ^ 6) -
            (15 / 2 : ℝ) * (kernF0 c r * (c ^ 2 * (1 + r)⁻¹ ^ 5)) +
            (45 / 4 : ℝ) * (kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 4))| +
            |(15 / 8 : ℝ) * (kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 3))| := abs_sub _ _
      _ ≤ (|kernF0 c r * (c ^ 3 * (1 + r)⁻¹ ^ 6) -
            (15 / 2 : ℝ) * (kernF0 c r * (c ^ 2 * (1 + r)⁻¹ ^ 5))| +
            |(45 / 4 : ℝ) * (kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 4))|) +
            |(15 / 8 : ℝ) * (kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 3))| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((|kernF0 c r * (c ^ 3 * (1 + r)⁻¹ ^ 6)| +
            |(15 / 2 : ℝ) * (kernF0 c r * (c ^ 2 * (1 + r)⁻¹ ^ 5))|) +
            |(45 / 4 : ℝ) * (kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 4))|) +
            |(15 / 8 : ℝ) * (kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 3))| :=
          add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
      _ = |kernF0 c r * (c ^ 3 * (1 + r)⁻¹ ^ 6)| +
            (15 / 2 : ℝ) * |kernF0 c r * (c ^ 2 * (1 + r)⁻¹ ^ 5)| +
            (45 / 4 : ℝ) * |kernF0 c r * (c ^ 1 * (1 + r)⁻¹ ^ 4)| +
            (15 / 8 : ℝ) * |kernF0 c r * (c ^ 0 * (1 + r)⁻¹ ^ 3)| := by
          rw [abs_mul (15 / 2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 15 / 2),
            abs_mul (45 / 4 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 45 / 4),
            abs_mul (15 / 8 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)]
      _ ≤ 2592 + (15 / 2 : ℝ) * 288 + (45 / 4 : ℝ) * 48 + (15 / 8 : ℝ) * 16 := by gcongr
      _ ≤ 6000 := by norm_num
  exact ⟨h0, h1, h2, h3⟩

/-- Factored Gaussian-derivative kernel `kernF0 ((a+b)^2/4) r * kernF0 ((a-b)^2/4) (-r)`. -/
private def pairKernel (a b r : ℝ) : ℝ :=
  kernF0 ((a + b) ^ 2 / 4) r * kernF0 ((a - b) ^ 2 / 4) (-r)

private lemma pairKernel_eq {a b r : ℝ} (hr : |r| < 1) :
    pairKernel a b r =
      (Real.sqrt (1 - r ^ 2))⁻¹ *
        Real.exp (-((a ^ 2 + b ^ 2 - 2 * r * a * b) / (2 * (1 - r ^ 2)))) := by
  have h1p : 0 ≤ 1 + r := by linarith [(abs_lt.mp hr).1]
  have h1m : 0 ≤ 1 - r := by linarith [(abs_lt.mp hr).2]
  have hsq : Real.sqrt (1 + r) * Real.sqrt (1 - r) = Real.sqrt (1 - r ^ 2) := by
    rw [← Real.sqrt_mul h1p]
    congr 1
    ring
  have h1pr : 1 + r ≠ 0 := by linarith [(abs_lt.mp hr).1]
  have h1mr : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr).2]
  have h1r2 : 1 - r ^ 2 ≠ 0 := by
    rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring]
    exact mul_ne_zero h1pr h1mr
  rw [pairKernel, kernF0, kernF0]
  have hexp : -((a + b) ^ 2 / 4) / (1 + r) + -((a - b) ^ 2 / 4) / (1 + -r) =
      -((a ^ 2 + b ^ 2 - 2 * r * a * b) / (2 * (1 - r ^ 2))) := by
    rw [show (1 : ℝ) + -r = 1 - r by ring]
    field_simp [h1pr, h1mr, h1r2]
    ring
  calc (Real.sqrt (1 + r))⁻¹ * Real.exp (-((a + b) ^ 2 / 4) / (1 + r)) *
        ((Real.sqrt (1 + -r))⁻¹ * Real.exp (-((a - b) ^ 2 / 4) / (1 + -r)))
      = ((Real.sqrt (1 + r))⁻¹ * (Real.sqrt (1 - r))⁻¹) *
          (Real.exp (-((a + b) ^ 2 / 4) / (1 + r)) *
            Real.exp (-((a - b) ^ 2 / 4) / (1 + -r))) := by
          rw [show (1 : ℝ) + -r = 1 - r by ring]; ring
    _ = (Real.sqrt (1 + r) * Real.sqrt (1 - r))⁻¹ *
          Real.exp (-((a + b) ^ 2 / 4) / (1 + r) + -((a - b) ^ 2 / 4) / (1 + -r)) := by
          rw [mul_inv, Real.exp_add]
    _ = (Real.sqrt (1 - r ^ 2))⁻¹ *
          Real.exp (-((a ^ 2 + b ^ 2 - 2 * r * a * b) / (2 * (1 - r ^ 2)))) := by
          rw [hsq, hexp]

private lemma contDiffAt_pairKernel (a b : ℝ) {r : ℝ} (hr : |r| < 1) :
    ContDiffAt ℝ ⊤ (pairKernel a b) r := by
  have h1 : ContDiffAt ℝ ⊤ (kernF0 ((a + b) ^ 2 / 4)) r :=
    contDiffAt_kernF0 ((a + b) ^ 2 / 4) (by linarith [(abs_lt.mp hr).1])
  have h2_inner : ContDiffAt ℝ ⊤ (kernF0 ((a - b) ^ 2 / 4)) (-r) :=
    contDiffAt_kernF0 ((a - b) ^ 2 / 4) (by linarith [(abs_lt.mp hr).2])
  have h2 : ContDiffAt ℝ ⊤ (fun x : ℝ => kernF0 ((a - b) ^ 2 / 4) (-x)) r :=
    h2_inner.comp r contDiffAt_id.neg
  exact h1.mul h2

private lemma iteratedDeriv_pairKernel_zero_eval (a b : ℝ) :
    iteratedDeriv 0 (pairKernel a b) 0 = Real.exp (-(a ^ 2 + b ^ 2) / 2) ∧
      iteratedDeriv 1 (pairKernel a b) 0 = a * b * Real.exp (-(a ^ 2 + b ^ 2) / 2) ∧
      iteratedDeriv 2 (pairKernel a b) 0 =
        (a ^ 2 - 1) * (b ^ 2 - 1) * Real.exp (-(a ^ 2 + b ^ 2) / 2) := by
  set c1 : ℝ := (a + b) ^ 2 / 4
  set c2 : ℝ := (a - b) ^ 2 / 4
  have hc1_cd : ContDiffAt ℝ 2 (kernF0 c1) 0 :=
    (contDiffAt_kernF0 c1 (by norm_num)).of_le (by simp)
  have hc2_cd : ContDiffAt ℝ 2 (fun x : ℝ => kernF0 c2 (-x)) 0 :=
    ((contDiffAt_kernF0 c2 (r := -0) (by norm_num)).comp 0 contDiffAt_id.neg).of_le (by simp)
  have hk0 : ∀ c : ℝ, kernF0 c 0 = Real.exp (-c) := fun c => by
    simp [kernF0]
  have hk1 : ∀ c : ℝ, kernF1 c 0 = Real.exp (-c) * (c - 1 / 2) := fun c => by
    simp [kernF1, hk0]
  have hk2 : ∀ c : ℝ, kernF2 c 0 = Real.exp (-c) * (c ^ 2 - 3 * c + 3 / 4) := fun c => by
    simp [kernF2, hk0]
  have hsum_c : -c1 + -c2 = -(a ^ 2 + b ^ 2) / 2 := by
    dsimp [c1, c2]; ring
  have hexp_mul : Real.exp (-c1) * Real.exp (-c2) = Real.exp (-(a ^ 2 + b ^ 2) / 2) := by
    rw [← Real.exp_add, hsum_c]
  have h0 : iteratedDeriv 0 (pairKernel a b) 0 = Real.exp (-(a ^ 2 + b ^ 2) / 2) := by
    rw [iteratedDeriv_zero, pairKernel_eq (by norm_num)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one,
      inv_one, mul_zero, zero_mul, one_mul]
    congr 1; ring
  have h1 : iteratedDeriv 1 (pairKernel a b) 0 = a * b * Real.exp (-(a ^ 2 + b ^ 2) / 2) := by
    change iteratedDeriv 1 (kernF0 c1 * fun x => kernF0 c2 (-x)) 0 = _
    rw [iteratedDeriv_mul (hc1_cd.of_le (by norm_num)) (hc2_cd.of_le (by norm_num))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero, tsub_self]
    rw [iteratedDeriv_comp_neg, iteratedDeriv_comp_neg,
      iteratedDeriv_kernF0_zero, iteratedDeriv_kernF0_zero,
      iteratedDeriv_kernF0_one c1 (by norm_num), iteratedDeriv_kernF0_one c2 (by norm_num)]
    simp only [pow_zero, pow_one, neg_zero, smul_eq_mul, one_mul, hk0, hk1]
    have hid : Real.exp (-c1) * (-1 * (Real.exp (-c2) * (c2 - 1 / 2))) +
        Real.exp (-c1) * (c1 - 1 / 2) * Real.exp (-c2) =
        (c1 - c2) * (Real.exp (-c1) * Real.exp (-c2)) := by ring
    rw [hid, hexp_mul]
    have hdiff : c1 - c2 = a * b := by dsimp [c1, c2]; ring
    rw [hdiff]
  have h2 : iteratedDeriv 2 (pairKernel a b) 0 =
      (a ^ 2 - 1) * (b ^ 2 - 1) * Real.exp (-(a ^ 2 + b ^ 2) / 2) := by
    change iteratedDeriv 2 (kernF0 c1 * fun x => kernF0 c2 (-x)) 0 = _
    rw [iteratedDeriv_mul hc1_cd hc2_cd]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero, tsub_self,
      show Nat.choose 2 1 = 2 by decide, Nat.cast_ofNat, show 2 - 1 = 1 by decide]
    rw [iteratedDeriv_comp_neg, iteratedDeriv_comp_neg, iteratedDeriv_comp_neg,
      iteratedDeriv_kernF0_zero, iteratedDeriv_kernF0_zero,
      iteratedDeriv_kernF0_one c1 (by norm_num), iteratedDeriv_kernF0_one c2 (by norm_num),
      iteratedDeriv_kernF0_two c1 (by norm_num), iteratedDeriv_kernF0_two c2 (by norm_num)]
    simp only [pow_zero, pow_one, show (-1 : ℝ) ^ 2 = 1 by norm_num, neg_zero,
      smul_eq_mul, one_mul, hk0, hk1, hk2]
    have hid :
        Real.exp (-c1) * (Real.exp (-c2) * (c2 ^ 2 - 3 * c2 + 3 / 4)) +
          2 * (Real.exp (-c1) * (c1 - 1 / 2)) * (-1 * (Real.exp (-c2) * (c2 - 1 / 2))) +
          Real.exp (-c1) * (c1 ^ 2 - 3 * c1 + 3 / 4) * Real.exp (-c2) =
        ((c1 - c2) ^ 2 - 2 * (c1 + c2) + 1) * (Real.exp (-c1) * Real.exp (-c2)) := by ring
    rw [hid, hexp_mul]
    have halg : (c1 - c2) ^ 2 - 2 * (c1 + c2) + 1 = (a ^ 2 - 1) * (b ^ 2 - 1) := by
      dsimp [c1, c2]; ring
    rw [halg]
  exact ⟨h0, h1, h2⟩

private lemma abs_iteratedDeriv_three_pairKernel_le (a b : ℝ) {r : ℝ}
    (hr : r ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    |iteratedDeriv 3 (pairKernel a b) r| ≤ 100000 := by
  set c1 : ℝ := (a + b) ^ 2 / 4
  set c2 : ℝ := (a - b) ^ 2 / 4
  have hc1_nn : 0 ≤ c1 := by positivity
  have hc2_nn : 0 ≤ c2 := by positivity
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmr : -r ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have h1p : -1 < r := by linarith [hr.1]
  have h1m : -1 < -r := by linarith [hr.2]
  have hc1_cd : ContDiffAt ℝ 3 (kernF0 c1) r :=
    (contDiffAt_kernF0 c1 h1p).of_le (by simp)
  have hc2_cd : ContDiffAt ℝ 3 (fun x : ℝ => kernF0 c2 (-x)) r :=
    ((contDiffAt_kernF0 c2 h1m).comp r contDiffAt_id.neg).of_le (by simp)
  change |iteratedDeriv 3 (kernF0 c1 * fun x => kernF0 c2 (-x)) r| ≤ 100000
  rw [iteratedDeriv_mul hc1_cd hc2_cd]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero, tsub_self,
    show Nat.choose 3 1 = 3 by decide, show Nat.choose 3 2 = 3 by decide, Nat.cast_ofNat,
    show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide]
  rw [iteratedDeriv_comp_neg, iteratedDeriv_comp_neg, iteratedDeriv_comp_neg,
    iteratedDeriv_comp_neg, iteratedDeriv_kernF0_zero, iteratedDeriv_kernF0_zero,
    iteratedDeriv_kernF0_one c1 h1p, iteratedDeriv_kernF0_one c2 h1m,
    iteratedDeriv_kernF0_two c1 h1p, iteratedDeriv_kernF0_two c2 h1m,
    iteratedDeriv_kernF0_three c1 h1p, iteratedDeriv_kernF0_three c2 h1m]
  simp only [pow_zero, pow_one, smul_eq_mul, one_mul,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, show (-1 : ℝ) ^ 3 = -1 by norm_num]
  obtain ⟨hA0, hA1, hA2, hA3⟩ := abs_kernF_le_universal hc1_nn hr
  obtain ⟨hB0, hB1, hB2, hB3⟩ := abs_kernF_le_universal hc2_nn hmr
  have t0 : |kernF0 c1 r * (-1 * kernF3 c2 (-r))| = |kernF0 c1 r| * |kernF3 c2 (-r)| := by
    rw [abs_mul, abs_mul, abs_neg, abs_one, one_mul]
  have t1 : |3 * kernF1 c1 r * kernF2 c2 (-r)| = 3 * (|kernF1 c1 r| * |kernF2 c2 (-r)|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), mul_assoc]
  have t2 : |3 * kernF2 c1 r * (-1 * kernF1 c2 (-r))| =
      3 * (|kernF2 c1 r| * |kernF1 c2 (-r)|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_neg, abs_one,
      one_mul, mul_assoc]
  have t3 : |kernF3 c1 r * kernF0 c2 (-r)| = |kernF3 c1 r| * |kernF0 c2 (-r)| :=
    abs_mul (kernF3 c1 r) (kernF0 c2 (-r))
  have m0 : |kernF0 c1 r| * |kernF3 c2 (-r)| ≤ 2 * 6000 :=
    mul_le_mul hA0 hB3 (abs_nonneg _) (by norm_num)
  have m1 : |kernF1 c1 r| * |kernF2 c2 (-r)| ≤ 16 * 250 :=
    mul_le_mul hA1 hB2 (abs_nonneg _) (by norm_num)
  have m2 : |kernF2 c1 r| * |kernF1 c2 (-r)| ≤ 250 * 16 :=
    mul_le_mul hA2 hB1 (abs_nonneg _) (by norm_num)
  have m3 : |kernF3 c1 r| * |kernF0 c2 (-r)| ≤ 6000 * 2 :=
    mul_le_mul hA3 hB0 (abs_nonneg _) (by norm_num)
  have hsum := abs_add_le
    (kernF0 c1 r * (-1 * kernF3 c2 (-r)) + 3 * kernF1 c1 r * kernF2 c2 (-r) +
      3 * kernF2 c1 r * (-1 * kernF1 c2 (-r)))
    (kernF3 c1 r * kernF0 c2 (-r))
  have hsum2 := abs_add_le
    (kernF0 c1 r * (-1 * kernF3 c2 (-r)) + 3 * kernF1 c1 r * kernF2 c2 (-r))
    (3 * kernF2 c1 r * (-1 * kernF1 c2 (-r)))
  have hsum3 := abs_add_le
    (kernF0 c1 r * (-1 * kernF3 c2 (-r)))
    (3 * kernF1 c1 r * kernF2 c2 (-r))
  linarith

private lemma bivariateRejectDeriv_eq_pairKernel {μ₁ μ₂ t r : ℝ} (hr : |r| < 1) :
    bivariateRejectDeriv μ₁ μ₂ t r =
      (2 * Real.pi)⁻¹ *
        (pairKernel (μ₁ + zQuantile t) (μ₂ + zQuantile t) r +
          pairKernel (μ₁ - zQuantile t) (μ₂ - zQuantile t) r -
          pairKernel (μ₁ + zQuantile t) (μ₂ - zQuantile t) r -
          pairKernel (μ₁ - zQuantile t) (μ₂ + zQuantile t) r) := by
  rw [bivariateRejectDeriv_def, ← zQuantile_def]
  rw [pairKernel_eq hr, pairKernel_eq hr, pairKernel_eq hr, pairKernel_eq hr]
  set z : ℝ := zQuantile t
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.mp hr]
  have hsq_ne : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r).ne'
  rw [one_div, mul_inv, mul_assoc (2 * Real.pi)⁻¹]
  congr 1
  have ha : ∀ a b : ℝ, -((a ^ 2 + b ^ 2 - 2 * r * a * b) / (2 * (1 - r ^ 2))) =
      -((a ^ 2 + b ^ 2 - 2 * r * a * b) / (2 * (1 - r ^ 2))) := fun _ _ => rfl
  ring

private lemma contDiffAt_bivariateRejectDeriv (μ₁ μ₂ t : ℝ) {r : ℝ} (hr : |r| < 1) :
    ContDiffAt ℝ ⊤ (bivariateRejectDeriv μ₁ μ₂ t) r := by
  have hev : bivariateRejectDeriv μ₁ μ₂ t =ᶠ[𝓝 r] fun x =>
      (2 * Real.pi)⁻¹ *
        (pairKernel (μ₁ + zQuantile t) (μ₂ + zQuantile t) x +
          pairKernel (μ₁ - zQuantile t) (μ₂ - zQuantile t) x -
          pairKernel (μ₁ + zQuantile t) (μ₂ - zQuantile t) x -
          pairKernel (μ₁ - zQuantile t) (μ₂ + zQuantile t) x) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hr] with x hx
    exact bivariateRejectDeriv_eq_pairKernel hx
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact contDiffAt_const.mul
    ((((contDiffAt_pairKernel _ _ hr).add (contDiffAt_pairKernel _ _ hr)).sub
      (contDiffAt_pairKernel _ _ hr)).sub (contDiffAt_pairKernel _ _ hr))

private lemma contDiffAt_bivariateRejectCov {μ₁ μ₂ t : ℝ} (ht : t ∈ Set.Ioo 0 1) {r : ℝ}
    (hr : |r| < 1) :
    ContDiffAt ℝ 4 (bivariateRejectCov μ₁ μ₂ t) r := by
  have hu : Ioo (-1 : ℝ) 1 ∈ 𝓝 r :=
    isOpen_Ioo.mem_nhds (abs_lt.mp hr)
  let L : ℝ → (ℝ →L[ℝ] ℝ) := fun x =>
    (ContinuousLinearMap.id ℝ ℝ).smulRight (bivariateRejectDeriv μ₁ μ₂ t x)
  have hfd : ∀ x ∈ Ioo (-1 : ℝ) 1, HasFDerivAt (bivariateRejectCov μ₁ μ₂ t) (L x) x := fun x hx =>
    (hasDerivAt_bivariateRejectCov ht (abs_lt.mpr hx)).hasFDerivAt
  have hLcd : ContDiffAt ℝ 3 L r := by
    have hcd3 : ContDiffAt ℝ 3 (bivariateRejectDeriv μ₁ μ₂ t) r :=
      (contDiffAt_bivariateRejectDeriv μ₁ μ₂ t hr).of_le (by simp)
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ
      (ContinuousLinearMap.id ℝ ℝ)).contDiff.contDiffAt).comp r hcd3
  rw [show (4 : WithTop ℕ∞) = ((3 : ℕ) + 1 : ℕ) by rfl]
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨L, ⟨Ioo (-1 : ℝ) 1, hu, hfd⟩, hLcd⟩

private lemma iteratedDeriv_succ_bivariateRejectCov {μ₁ μ₂ t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {r : ℝ} (hr : |r| < 1) (k : ℕ) :
    iteratedDeriv (k + 1) (bivariateRejectCov μ₁ μ₂ t) r =
      iteratedDeriv k (bivariateRejectDeriv μ₁ μ₂ t) r := by
  have hev : deriv (bivariateRejectCov μ₁ μ₂ t) =ᶠ[𝓝 r] bivariateRejectDeriv μ₁ μ₂ t := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hr] with x hx
    exact (hasDerivAt_bivariateRejectCov ht hx).deriv
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k]

private lemma iteratedDeriv_bivariateRejectDeriv_eq {μ₁ μ₂ t : ℝ} {r : ℝ} (hr : |r| < 1)
    (k : ℕ) :
    iteratedDeriv k (bivariateRejectDeriv μ₁ μ₂ t) r =
      (2 * Real.pi)⁻¹ *
        (iteratedDeriv k (pairKernel (μ₁ + zQuantile t) (μ₂ + zQuantile t)) r +
          iteratedDeriv k (pairKernel (μ₁ - zQuantile t) (μ₂ - zQuantile t)) r -
          iteratedDeriv k (pairKernel (μ₁ + zQuantile t) (μ₂ - zQuantile t)) r -
          iteratedDeriv k (pairKernel (μ₁ - zQuantile t) (μ₂ + zQuantile t)) r) := by
  have hev : bivariateRejectDeriv μ₁ μ₂ t =ᶠ[𝓝 r] fun x =>
      (2 * Real.pi)⁻¹ *
        (pairKernel (μ₁ + zQuantile t) (μ₂ + zQuantile t) x +
          pairKernel (μ₁ - zQuantile t) (μ₂ - zQuantile t) x -
          pairKernel (μ₁ + zQuantile t) (μ₂ - zQuantile t) x -
          pairKernel (μ₁ - zQuantile t) (μ₂ + zQuantile t) x) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hr] with x hx
    exact bivariateRejectDeriv_eq_pairKernel hx
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field]
  have hp1 : ContDiffAt ℝ k (pairKernel (μ₁ + zQuantile t) (μ₂ + zQuantile t)) r :=
    (contDiffAt_pairKernel _ _ hr).of_le (by simp)
  have hp2 : ContDiffAt ℝ k (pairKernel (μ₁ - zQuantile t) (μ₂ - zQuantile t)) r :=
    (contDiffAt_pairKernel _ _ hr).of_le (by simp)
  have hp3 : ContDiffAt ℝ k (pairKernel (μ₁ + zQuantile t) (μ₂ - zQuantile t)) r :=
    (contDiffAt_pairKernel _ _ hr).of_le (by simp)
  have hp4 : ContDiffAt ℝ k (pairKernel (μ₁ - zQuantile t) (μ₂ + zQuantile t)) r :=
    (contDiffAt_pairKernel _ _ hr).of_le (by simp)
  rw [iteratedDeriv_fun_sub ((hp1.add hp2).sub hp3) hp4,
    iteratedDeriv_fun_sub (hp1.add hp2) hp3,
    iteratedDeriv_fun_add hp1 hp2]

private lemma prod_phiPdf_eq (a b : ℝ) :
    (2 * Real.pi)⁻¹ * Real.exp (-(a ^ 2 + b ^ 2) / 2) = phiPdf a * phiPdf b := by
  rw [phiPdf_eq, phiPdf_eq]
  have hpi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  calc (2 * Real.pi)⁻¹ * Real.exp (-(a ^ 2 + b ^ 2) / 2)
      = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
          Real.exp (-(a ^ 2 / 2) + -(b ^ 2 / 2)) := by
          rw [hpi]; congr 2; ring
    _ = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2 / 2))) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(b ^ 2 / 2))) := by
          rw [Real.exp_add]; ring

private lemma cdiff_one_eq (μa t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    Ccoef t μa 1 - Ccoef (2 - t) μa 1 =
      phiPdf (μa + zQuantile t) - phiPdf (μa - zQuantile t) := by
  rw [Ccoef_diff_one ht μa]
  simp_rw [← zQuantile_def, ← phiPdf_def]
  rw [abs_zQuantile_eq_neg ht, ← phiPdf_neg (μa + zQuantile t)]
  have hpos : -zQuantile t + μa = μa - zQuantile t := by ring
  have hneg : -(μa + zQuantile t) = -zQuantile t - μa := by ring
  rw [hpos, hneg]
  ring

private lemma cdiff_two_eq (μa t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    Ccoef t μa 2 - Ccoef (2 - t) μa 2 =
      phiPdf (μa - zQuantile t) * (μa - zQuantile t) -
        phiPdf (μa + zQuantile t) * (μa + zQuantile t) := by
  rw [Ccoef_diff_two ht μa]
  simp_rw [← zQuantile_def, ← phiPdf_def]
  rw [abs_zQuantile_eq_neg ht, ← phiPdf_neg (μa + zQuantile t)]
  have h1 : -zQuantile t + μa = μa - zQuantile t := by ring
  have h2 : -(μa + zQuantile t) = -zQuantile t - μa := by ring
  rw [h1, h2]
  ring

private lemma cdiff_three_eq (μa t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    Ccoef t μa 3 - Ccoef (2 - t) μa 3 =
      phiPdf (μa + zQuantile t) * ((μa + zQuantile t) ^ 2 - 1) -
        phiPdf (μa - zQuantile t) * ((μa - zQuantile t) ^ 2 - 1) := by
  rw [Ccoef_diff_three ht μa]
  simp_rw [← zQuantile_def, ← phiPdf_def]
  rw [abs_zQuantile_eq_neg ht, ← phiPdf_neg (μa + zQuantile t)]
  have h1 : -zQuantile t + μa = μa - zQuantile t := by ring
  have h2 : -(μa + zQuantile t) = -zQuantile t - μa := by ring
  rw [h1, h2]
  ring

private lemma iteratedDeriv_bivariateRejectCov_zero_eval {μ₁ μ₂ t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    iteratedDeriv 1 (bivariateRejectCov μ₁ μ₂ t) 0 =
        (Ccoef t μ₁ 1 - Ccoef (2 - t) μ₁ 1) * (Ccoef t μ₂ 1 - Ccoef (2 - t) μ₂ 1) ∧
      iteratedDeriv 2 (bivariateRejectCov μ₁ μ₂ t) 0 =
        (Ccoef t μ₁ 2 - Ccoef (2 - t) μ₁ 2) * (Ccoef t μ₂ 2 - Ccoef (2 - t) μ₂ 2) ∧
      iteratedDeriv 3 (bivariateRejectCov μ₁ μ₂ t) 0 =
        (Ccoef t μ₁ 3 - Ccoef (2 - t) μ₁ 3) * (Ccoef t μ₂ 3 - Ccoef (2 - t) μ₂ 3) := by
  have hr0 : |(0 : ℝ)| < 1 := by norm_num
  have h1m := iteratedDeriv_pairKernel_zero_eval (μ₁ + zQuantile t) (μ₂ + zQuantile t)
  have h2p := iteratedDeriv_pairKernel_zero_eval (μ₁ - zQuantile t) (μ₂ - zQuantile t)
  have h3mp := iteratedDeriv_pairKernel_zero_eval (μ₁ + zQuantile t) (μ₂ - zQuantile t)
  have h4pm := iteratedDeriv_pairKernel_zero_eval (μ₁ - zQuantile t) (μ₂ + zQuantile t)
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDeriv_succ_bivariateRejectCov ht hr0 0,
      iteratedDeriv_bivariateRejectDeriv_eq hr0 0,
      h1m.1, h2p.1, h3mp.1, h4pm.1, cdiff_one_eq μ₁ t ht, cdiff_one_eq μ₂ t ht]
    simp only [mul_add, mul_sub, sub_mul]
    rw [← prod_phiPdf_eq (μ₁ + zQuantile t) (μ₂ + zQuantile t),
      ← prod_phiPdf_eq (μ₁ - zQuantile t) (μ₂ - zQuantile t),
      ← prod_phiPdf_eq (μ₁ + zQuantile t) (μ₂ - zQuantile t),
      ← prod_phiPdf_eq (μ₁ - zQuantile t) (μ₂ + zQuantile t)]
    ring
  · rw [iteratedDeriv_succ_bivariateRejectCov ht hr0 1,
      iteratedDeriv_bivariateRejectDeriv_eq hr0 1,
      h1m.2.1, h2p.2.1, h3mp.2.1, h4pm.2.1, cdiff_two_eq μ₁ t ht, cdiff_two_eq μ₂ t ht]
    simp only [mul_add, add_mul, mul_sub, sub_mul]
    have e1 := prod_phiPdf_eq (μ₁ + zQuantile t) (μ₂ + zQuantile t)
    have e2 := prod_phiPdf_eq (μ₁ - zQuantile t) (μ₂ - zQuantile t)
    have e3 := prod_phiPdf_eq (μ₁ + zQuantile t) (μ₂ - zQuantile t)
    have e4 := prod_phiPdf_eq (μ₁ - zQuantile t) (μ₂ + zQuantile t)
    linear_combination
      (μ₁ + zQuantile t) * (μ₂ + zQuantile t) * e1 +
      (μ₁ - zQuantile t) * (μ₂ - zQuantile t) * e2 -
      (μ₁ + zQuantile t) * (μ₂ - zQuantile t) * e3 -
      (μ₁ - zQuantile t) * (μ₂ + zQuantile t) * e4
  · rw [iteratedDeriv_succ_bivariateRejectCov ht hr0 2,
      iteratedDeriv_bivariateRejectDeriv_eq hr0 2,
      h1m.2.2, h2p.2.2, h3mp.2.2, h4pm.2.2, cdiff_three_eq μ₁ t ht, cdiff_three_eq μ₂ t ht]
    have e1 := prod_phiPdf_eq (μ₁ + zQuantile t) (μ₂ + zQuantile t)
    have e2 := prod_phiPdf_eq (μ₁ - zQuantile t) (μ₂ - zQuantile t)
    have e3 := prod_phiPdf_eq (μ₁ + zQuantile t) (μ₂ - zQuantile t)
    have e4 := prod_phiPdf_eq (μ₁ - zQuantile t) (μ₂ + zQuantile t)
    linear_combination
      ((μ₁ + zQuantile t) ^ 2 - 1) * ((μ₂ + zQuantile t) ^ 2 - 1) * e1 +
      ((μ₁ - zQuantile t) ^ 2 - 1) * ((μ₂ - zQuantile t) ^ 2 - 1) * e2 -
      ((μ₁ + zQuantile t) ^ 2 - 1) * ((μ₂ - zQuantile t) ^ 2 - 1) * e3 -
      ((μ₁ - zQuantile t) ^ 2 - 1) * ((μ₂ + zQuantile t) ^ 2 - 1) * e4

private lemma abs_iteratedDeriv_four_bivariateRejectCov_le {μ₁ μ₂ t r : ℝ}
    (ht : t ∈ Set.Ioo 0 1) (hr : r ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    |iteratedDeriv 4 (bivariateRejectCov μ₁ μ₂ t) r| ≤ 400000 := by
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [iteratedDeriv_succ_bivariateRejectCov ht hr_abs 3,
    iteratedDeriv_bivariateRejectDeriv_eq hr_abs 3, abs_mul,
    abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))]
  have h1 := abs_iteratedDeriv_three_pairKernel_le (μ₁ + zQuantile t) (μ₂ + zQuantile t) hr
  have h2 := abs_iteratedDeriv_three_pairKernel_le (μ₁ - zQuantile t) (μ₂ - zQuantile t) hr
  have h3 := abs_iteratedDeriv_three_pairKernel_le (μ₁ + zQuantile t) (μ₂ - zQuantile t) hr
  have h4 := abs_iteratedDeriv_three_pairKernel_le (μ₁ - zQuantile t) (μ₂ + zQuantile t) hr
  have hsum :
      |iteratedDeriv 3 (pairKernel (μ₁ + zQuantile t) (μ₂ + zQuantile t)) r +
          iteratedDeriv 3 (pairKernel (μ₁ - zQuantile t) (μ₂ - zQuantile t)) r -
          iteratedDeriv 3 (pairKernel (μ₁ + zQuantile t) (μ₂ - zQuantile t)) r -
          iteratedDeriv 3 (pairKernel (μ₁ - zQuantile t) (μ₂ + zQuantile t)) r| ≤
        400000 := by
    have t1 := abs_sub
      (iteratedDeriv 3 (pairKernel (μ₁ + zQuantile t) (μ₂ + zQuantile t)) r +
        iteratedDeriv 3 (pairKernel (μ₁ - zQuantile t) (μ₂ - zQuantile t)) r -
        iteratedDeriv 3 (pairKernel (μ₁ + zQuantile t) (μ₂ - zQuantile t)) r)
      (iteratedDeriv 3 (pairKernel (μ₁ - zQuantile t) (μ₂ + zQuantile t)) r)
    have t2 := abs_sub
      (iteratedDeriv 3 (pairKernel (μ₁ + zQuantile t) (μ₂ + zQuantile t)) r +
        iteratedDeriv 3 (pairKernel (μ₁ - zQuantile t) (μ₂ - zQuantile t)) r)
      (iteratedDeriv 3 (pairKernel (μ₁ + zQuantile t) (μ₂ - zQuantile t)) r)
    have t3 := abs_add_le
      (iteratedDeriv 3 (pairKernel (μ₁ + zQuantile t) (μ₂ + zQuantile t)) r)
      (iteratedDeriv 3 (pairKernel (μ₁ - zQuantile t) (μ₂ - zQuantile t)) r)
    linarith
  have hpi_inv : (2 * Real.pi)⁻¹ ≤ 1 := by
    refine (inv_le_one_of_one_le₀ ?_)
    linarith [Real.two_le_pi]
  exact (mul_le_mul hpi_inv hsum (abs_nonneg _) zero_le_one).trans (by norm_num)

private lemma abs_bivariateRejectCov_le_one (μ₁ μ₂ t : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    |bivariateRejectCov μ₁ μ₂ t ρ| ≤ 1 := by
  have hS : (corr2x2 ρ).PosSemidef := corr2x2_posSemidef hρ
  have h1 : ∀ z : EuclideanSpace ℝ (Fin 2),
      0 ≤ (if |(gaussianReal 0 1).quantile (t / 2)| < |z 0| then (1 : ℝ) else 0) ∧
        (if |(gaussianReal 0 1).quantile (t / 2)| < |z 0| then (1 : ℝ) else 0) ≤ 1 := fun z => by
    split_ifs <;> constructor <;> norm_num
  have h2 : ∀ z : EuclideanSpace ℝ (Fin 2),
      0 ≤ (if |(gaussianReal 0 1).quantile (t / 2)| < |z 1| then (1 : ℝ) else 0) ∧
        (if |(gaussianReal 0 1).quantile (t / 2)| < |z 1| then (1 : ℝ) else 0) ≤ 1 := fun z => by
    split_ifs <;> constructor <;> norm_num
  let m : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂]) (corr2x2 ρ)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z => if |(gaussianReal 0 1).quantile (t / 2)| < |z 0| then 1 else 0
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z => if |(gaussianReal 0 1).quantile (t / 2)| < |z 1| then 1 else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      measurable_const measurable_const
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      measurable_const measurable_const
  have hf_mem : MemLp f 2 m := MemLp.of_bound hf_meas.aestronglyMeasurable 1
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (h1 z).1]
      exact (h1 z).2)
  have hg_mem : MemLp g 2 m := MemLp.of_bound hg_meas.aestronglyMeasurable 1
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (h2 z).1]
      exact (h2 z).2)
  have hint_prod : 0 ≤ ∫ z, f z * g z ∂m ∧ ∫ z, f z * g z ∂m ≤ 1 := by
    have hnn : 0 ≤ ∫ z, f z * g z ∂m := integral_nonneg fun z => mul_nonneg (h1 z).1 (h2 z).1
    have hle1 : ∫ z, f z * g z ∂m ≤ ∫ _z : EuclideanSpace ℝ (Fin 2), (1 : ℝ) ∂m :=
      integral_mono ((hf_mem.integrable (by norm_num)).mul_of_top_left
        (MemLp.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (h2 z).1]; exact (h2 z).2)))
        (integrable_const 1) fun z => by
          change f z * g z ≤ 1
          exact (mul_le_mul (h1 z).2 (h2 z).2 (h2 z).1 zero_le_one).trans_eq (mul_one 1)
    rw [integral_const, probReal_univ, one_smul] at hle1
    exact ⟨hnn, hle1⟩
  have hint_f : 0 ≤ ∫ z, f z ∂m ∧ ∫ z, f z ∂m ≤ 1 := by
    have hnn : 0 ≤ ∫ z, f z ∂m := integral_nonneg fun z => (h1 z).1
    have hle1 : ∫ z, f z ∂m ≤ ∫ _z : EuclideanSpace ℝ (Fin 2), (1 : ℝ) ∂m :=
      integral_mono (hf_mem.integrable (by norm_num)) (integrable_const 1) fun z => (h1 z).2
    rw [integral_const, probReal_univ, one_smul] at hle1
    exact ⟨hnn, hle1⟩
  have hint_g : 0 ≤ ∫ z, g z ∂m ∧ ∫ z, g z ∂m ≤ 1 := by
    have hnn : 0 ≤ ∫ z, g z ∂m := integral_nonneg fun z => (h2 z).1
    have hle1 : ∫ z, g z ∂m ≤ ∫ _z : EuclideanSpace ℝ (Fin 2), (1 : ℝ) ∂m :=
      integral_mono (hg_mem.integrable (by norm_num)) (integrable_const 1) fun z => (h2 z).2
    rw [integral_const, probReal_univ, one_smul] at hle1
    exact ⟨hnn, hle1⟩
  rw [bivariateRejectCov_def]
  change |cov[f, g; m]| ≤ 1
  rw [covariance_eq_sub hf_mem hg_mem, abs_le]
  have hfg : (∫ x, (f * g) x ∂m) = ∫ z, f z * g z ∂m := rfl
  rw [hfg]
  have hprod_mul : 0 ≤ (∫ z, f z ∂m) * (∫ z, g z ∂m) ∧
      (∫ z, f z ∂m) * (∫ z, g z ∂m) ≤ 1 :=
    ⟨mul_nonneg hint_f.1 hint_g.1,
      (mul_le_mul hint_f.2 hint_g.2 hint_g.1 zero_le_one).trans (by norm_num)⟩
  constructor <;> linarith

/-- Explicit universal bound constant for the fourth-order Taylor remainder of `bivariateRejectCov`
in Lemma 2. -/
def bivariateExpandConst : ℝ :=
  let M1 := (abs_Ccoef_succ_le (k := 1) le_rfl).choose
  let M2 := (abs_Ccoef_succ_le (k := 2) (by decide)).choose
  let M3 := (abs_Ccoef_succ_le (k := 3) (by decide)).choose
  max (20000 : ℝ)
    (16 * (1 + 4 * M1 ^ 2 + 2 * M2 ^ 2 + (2 / 3 : ℝ) * M3 ^ 2))

/-- Definitional equality for `bivariateExpandConst`. -/
theorem bivariateExpandConst_def :
    bivariateExpandConst =
      let M1 := (abs_Ccoef_succ_le (k := 1) le_rfl).choose
      let M2 := (abs_Ccoef_succ_le (k := 2) (by decide)).choose
      let M3 := (abs_Ccoef_succ_le (k := 3) (by decide)).choose
      max (20000 : ℝ)
        (16 * (1 + 4 * M1 ^ 2 + 2 * M2 ^ 2 + (2 / 3 : ℝ) * M3 ^ 2)) :=
  rfl

/-- `bivariateExpandConst` is strictly positive. -/
theorem bivariateExpandConst_pos : 0 < bivariateExpandConst := by
  rw [bivariateExpandConst_def]
  exact lt_max_iff.mpr (Or.inl (by norm_num))

/-- Uniform fourth-order Taylor remainder bound for `bivariateRejectCov` valid for all
`t ∈ (0, 1)`, `μ₁, μ₂ ∈ ℝ`, and `|ρ| ≤ 1`. -/
theorem bivariateRejectCov_taylor_bound {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (μ₁ μ₂ ρ : ℝ)
    (hρ : |ρ| ≤ 1) :
    |bivariateRejectCov μ₁ μ₂ t ρ - bivariateCovApprox μ₁ μ₂ t ρ| ≤
      bivariateExpandConst * ρ ^ 4 := by
  by_cases h0 : ρ = 0
  · subst h0
    simp [bivariateRejectCov_zero, bivariateCovApprox_def]
  rcases le_or_gt |ρ| (1 / 2 : ℝ) with hsmall | hlarge
  · have hsub : uIcc (0 : ℝ) ρ ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
      intro x hx
      rcases hx with ⟨hx1, hx2⟩
      have hmin : (-1 / 2 : ℝ) ≤ min 0 ρ :=
        le_min (by norm_num) (by linarith [(abs_le.mp hsmall).1])
      have hmax : max 0 ρ ≤ (1 / 2 : ℝ) := max_le (by norm_num) (abs_le.mp hsmall).2
      exact ⟨hmin.trans hx1, hx2.trans hmax⟩
    have hcd : ContDiffOn ℝ 4 (bivariateRejectCov μ₁ μ₂ t) (uIcc (0 : ℝ) ρ) := by
      intro x hx
      have hx' := hsub hx
      have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      exact (contDiffAt_bivariateRejectCov ht hx_abs).contDiffWithinAt
    obtain ⟨x', hx'_Ioo, hx'_eq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := bivariateRejectCov μ₁ μ₂ t)
        (x := ρ) (x₀ := 0) (n := 3) (Ne.symm h0) hcd
    have htay : taylorWithinEval (bivariateRejectCov μ₁ μ₂ t) 3 (uIcc 0 ρ) 0 ρ =
        bivariateCovApprox μ₁ μ₂ t ρ := by
      rw [taylor_within_apply]
      have hu : UniqueDiffOn ℝ (uIcc (0 : ℝ) ρ) := uniqueDiffOn_uIcc (Ne.symm h0)
      have h0_mem : (0 : ℝ) ∈ uIcc (0 : ℝ) ρ := left_mem_uIcc
      have hcd0 : ContDiffAt ℝ 4 (bivariateRejectCov μ₁ μ₂ t) 0 :=
        contDiffAt_bivariateRejectCov ht (by norm_num)
      have hev0 : iteratedDerivWithin 0 (bivariateRejectCov μ₁ μ₂ t) (uIcc 0 ρ) 0 =
          iteratedDeriv 0 (bivariateRejectCov μ₁ μ₂ t) 0 :=
        iteratedDerivWithin_eq_iteratedDeriv hu (hcd0.of_le (by norm_num)) h0_mem
      have hev1 : iteratedDerivWithin 1 (bivariateRejectCov μ₁ μ₂ t) (uIcc 0 ρ) 0 =
          iteratedDeriv 1 (bivariateRejectCov μ₁ μ₂ t) 0 :=
        iteratedDerivWithin_eq_iteratedDeriv hu (hcd0.of_le (by norm_num)) h0_mem
      have hev2 : iteratedDerivWithin 2 (bivariateRejectCov μ₁ μ₂ t) (uIcc 0 ρ) 0 =
          iteratedDeriv 2 (bivariateRejectCov μ₁ μ₂ t) 0 :=
        iteratedDerivWithin_eq_iteratedDeriv hu (hcd0.of_le (by norm_num)) h0_mem
      have hev3 : iteratedDerivWithin 3 (bivariateRejectCov μ₁ μ₂ t) (uIcc 0 ρ) 0 =
          iteratedDeriv 3 (bivariateRejectCov μ₁ μ₂ t) 0 :=
        iteratedDerivWithin_eq_iteratedDeriv hu (hcd0.of_le (by norm_num)) h0_mem
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        sub_zero, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
        show Nat.factorial 2 = 2 by decide, show Nat.factorial 3 = 6 by decide,
        Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, mul_one, smul_eq_mul]
      rw [hev0, hev1, hev2, hev3, iteratedDeriv_zero, bivariateRejectCov_zero]
      obtain ⟨hd1, hd2, hd3⟩ := iteratedDeriv_bivariateRejectCov_zero_eval ht
      rw [hd1, hd2, hd3, bivariateCovApprox_def]
      ring
    rw [htay, sub_zero, show (3 + 1 : ℕ) = 4 by rfl, show Nat.factorial 4 = 24 by decide,
      Nat.cast_ofNat] at hx'_eq
    have hx'_Icc : x' ∈ Icc (-1 / 2 : ℝ) (1 / 2) := hsub (uIoo_subset_uIcc_self hx'_Ioo)
    have hrem : |iteratedDeriv 4 (bivariateRejectCov μ₁ μ₂ t) x'| ≤ 400000 :=
      abs_iteratedDeriv_four_bivariateRejectCov_le ht hx'_Icc
    have hexp_le : (20000 : ℝ) ≤ bivariateExpandConst := by
      rw [bivariateExpandConst_def]
      exact le_max_left _ _
    rw [hx'_eq, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    have h4 : |ρ| ^ 4 = ρ ^ 4 := by
      calc |ρ| ^ 4 = (|ρ| ^ 2) ^ 2 := by ring
        _ = (ρ ^ 2) ^ 2 := by rw [sq_abs]
        _ = ρ ^ 4 := by ring
    rw [h4]
    calc |iteratedDeriv 4 (bivariateRejectCov μ₁ μ₂ t) x'| * ρ ^ 4 / 24
        ≤ 400000 * ρ ^ 4 / 24 := by gcongr
      _ ≤ 20000 * ρ ^ 4 := by nlinarith [sq_nonneg (ρ ^ 2)]
      _ ≤ bivariateExpandConst * ρ ^ 4 := mul_le_mul_of_nonneg_right hexp_le (by positivity)
  · set M1 := (abs_Ccoef_succ_le (k := 1) le_rfl).choose
    set M2 := (abs_Ccoef_succ_le (k := 2) (by decide)).choose
    set M3 := (abs_Ccoef_succ_le (k := 3) (by decide)).choose
    have hM1 : ∀ t μa : ℝ, |Ccoef t μa 1| ≤ M1 :=
      (abs_Ccoef_succ_le (k := 1) le_rfl).choose_spec.2
    have hM2 : ∀ t μa : ℝ, |Ccoef t μa 2| ≤ M2 :=
      (abs_Ccoef_succ_le (k := 2) (by decide)).choose_spec.2
    have hM3 : ∀ t μa : ℝ, |Ccoef t μa 3| ≤ M3 :=
      (abs_Ccoef_succ_le (k := 3) (by decide)).choose_spec.2
    have hM1_nn : 0 ≤ M1 := (abs_Ccoef_succ_le (k := 1) le_rfl).choose_spec.1
    have hM2_nn : 0 ≤ M2 := (abs_Ccoef_succ_le (k := 2) (by decide)).choose_spec.1
    have hM3_nn : 0 ≤ M3 := (abs_Ccoef_succ_le (k := 3) (by decide)).choose_spec.1
    have hd1 : ∀ a : ℝ, |Ccoef t a 1 - Ccoef (2 - t) a 1| ≤ 2 * M1 := fun a =>
      (abs_sub _ _).trans ((add_le_add (hM1 t a) (hM1 (2 - t) a)).trans_eq (two_mul M1).symm)
    have hd2 : ∀ a : ℝ, |Ccoef t a 2 - Ccoef (2 - t) a 2| ≤ 2 * M2 := fun a =>
      (abs_sub _ _).trans ((add_le_add (hM2 t a) (hM2 (2 - t) a)).trans_eq (two_mul M2).symm)
    have hd3 : ∀ a : ℝ, |Ccoef t a 3 - Ccoef (2 - t) a 3| ≤ 2 * M3 := fun a =>
      (abs_sub _ _).trans ((add_le_add (hM3 t a) (hM3 (2 - t) a)).trans_eq (two_mul M3).symm)
    have hpow1 : |ρ| ≤ 1 := hρ
    have hpow2 : |ρ ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hρ
    have hpow3 : |ρ ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hρ
    have happrox : |bivariateCovApprox μ₁ μ₂ t ρ| ≤
        4 * M1 ^ 2 + 2 * M2 ^ 2 + (2 / 3 : ℝ) * M3 ^ 2 := by
      rw [bivariateCovApprox_def]
      have hb1 : |(Ccoef t μ₁ 1 - Ccoef (2 - t) μ₁ 1) *
          (Ccoef t μ₂ 1 - Ccoef (2 - t) μ₂ 1) * ρ| ≤ 4 * M1 ^ 2 := by
        rw [abs_mul, abs_mul]
        calc |Ccoef t μ₁ 1 - Ccoef (2 - t) μ₁ 1| * |Ccoef t μ₂ 1 - Ccoef (2 - t) μ₂ 1| * |ρ|
            ≤ (2 * M1) * (2 * M1) * 1 := by
              gcongr
              · exact hd1 μ₁
              · exact hd1 μ₂
          _ = 4 * M1 ^ 2 := by ring
      have hb2 : |(1 / 2 : ℝ) * (Ccoef t μ₁ 2 - Ccoef (2 - t) μ₁ 2) *
          (Ccoef t μ₂ 2 - Ccoef (2 - t) μ₂ 2) * ρ ^ 2| ≤ 2 * M2 ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        calc (1 / 2 : ℝ) * |Ccoef t μ₁ 2 - Ccoef (2 - t) μ₁ 2| *
              |Ccoef t μ₂ 2 - Ccoef (2 - t) μ₂ 2| * |ρ ^ 2|
            ≤ (1 / 2 : ℝ) * (2 * M2) * (2 * M2) * 1 := by
              gcongr
              · exact hd2 μ₁
              · exact hd2 μ₂
          _ = 2 * M2 ^ 2 := by ring
      have hb3 : |(1 / 6 : ℝ) * (Ccoef t μ₁ 3 - Ccoef (2 - t) μ₁ 3) *
          (Ccoef t μ₂ 3 - Ccoef (2 - t) μ₂ 3) * ρ ^ 3| ≤ (2 / 3 : ℝ) * M3 ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
        calc (1 / 6 : ℝ) * |Ccoef t μ₁ 3 - Ccoef (2 - t) μ₁ 3| *
              |Ccoef t μ₂ 3 - Ccoef (2 - t) μ₂ 3| * |ρ ^ 3|
            ≤ (1 / 6 : ℝ) * (2 * M3) * (2 * M3) * 1 := by
              gcongr
              · exact hd3 μ₁
              · exact hd3 μ₂
          _ = (2 / 3 : ℝ) * M3 ^ 2 := by ring
      have t12 := abs_add_le
        ((Ccoef t μ₁ 1 - Ccoef (2 - t) μ₁ 1) * (Ccoef t μ₂ 1 - Ccoef (2 - t) μ₂ 1) * ρ +
          (1 / 2 : ℝ) * (Ccoef t μ₁ 2 - Ccoef (2 - t) μ₁ 2) *
            (Ccoef t μ₂ 2 - Ccoef (2 - t) μ₂ 2) * ρ ^ 2)
        ((1 / 6 : ℝ) * (Ccoef t μ₁ 3 - Ccoef (2 - t) μ₁ 3) *
          (Ccoef t μ₂ 3 - Ccoef (2 - t) μ₂ 3) * ρ ^ 3)
      have t1 := abs_add_le
        ((Ccoef t μ₁ 1 - Ccoef (2 - t) μ₁ 1) * (Ccoef t μ₂ 1 - Ccoef (2 - t) μ₂ 1) * ρ)
        ((1 / 2 : ℝ) * (Ccoef t μ₁ 2 - Ccoef (2 - t) μ₁ 2) *
          (Ccoef t μ₂ 2 - Ccoef (2 - t) μ₂ 2) * ρ ^ 2)
      linarith
    have hcov := abs_bivariateRejectCov_le_one μ₁ μ₂ t hρ
    have htot := (abs_sub _ _).trans (add_le_add hcov happrox)
    have h16 : (1 : ℝ) ≤ 16 * ρ ^ 4 := by
      have hsq : (1 / 4 : ℝ) ≤ ρ ^ 2 := by
        rw [← sq_abs]
        nlinarith [hlarge]
      nlinarith [sq_nonneg (ρ ^ 2 - 1 / 4)]
    have hconst : 16 * (1 + 4 * M1 ^ 2 + 2 * M2 ^ 2 + (2 / 3 : ℝ) * M3 ^ 2) ≤
        bivariateExpandConst := by
      rw [bivariateExpandConst_def]
      exact le_max_right _ _
    have hnn_sum : 0 ≤ 1 + 4 * M1 ^ 2 + 2 * M2 ^ 2 + (2 / 3 : ℝ) * M3 ^ 2 := by positivity
    calc |bivariateRejectCov μ₁ μ₂ t ρ - bivariateCovApprox μ₁ μ₂ t ρ|
        ≤ 1 + (4 * M1 ^ 2 + 2 * M2 ^ 2 + (2 / 3 : ℝ) * M3 ^ 2) := htot
      _ = (1 + 4 * M1 ^ 2 + 2 * M2 ^ 2 + (2 / 3 : ℝ) * M3 ^ 2) * 1 := by ring
      _ ≤ (1 + 4 * M1 ^ 2 + 2 * M2 ^ 2 + (2 / 3 : ℝ) * M3 ^ 2) * (16 * ρ ^ 4) :=
          mul_le_mul_of_nonneg_left h16 hnn_sum
      _ = 16 * (1 + 4 * M1 ^ 2 + 2 * M2 ^ 2 + (2 / 3 : ℝ) * M3 ^ 2) * ρ ^ 4 := by ring
      _ ≤ bivariateExpandConst * ρ ^ 4 :=
          mul_le_mul_of_nonneg_right hconst (by positivity)

end BivariateKernelTaylor

/-! ### Lemma 2 (`lem-4`): Fourth-Order Covariance Expansions `(P1)`, `(P2)`, and `(P3)` -/

section Lemma4

/-- General fourth-order expansion of `covTest t μ Sigma i j` for any `t ∈ (0, 1)` and arbitrary
index pair `(i, j)`. -/
theorem lem4_general {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) (i j : Fin p) :
    |covTest t μ Sigma i j - bivariateCovApprox (μ i) (μ j) t (Sigma i j)| ≤
      bivariateExpandConst * (Sigma i j) ^ 4 := by
  rw [covTest_eq_bivariateRejectCov t μ hSigma hdiag i j]
  exact bivariateRejectCov_taylor_bound ht (μ i) (μ j) (Sigma i j)
    (abs_sigma_le_one hSigma hdiag i j)

/-- **Lemma 2 `(P1)`** (`Supp.tex:235-239`): for `i ≠ j` in `H1 μ`, `covTest t μ Sigma i j`
equals the cubic correlation expansion with universal remainder `≤ bivariateExpandConst * σ_{ij}^4`.
Note that `(∫ x, gHermite 3 x ^ 2 ∂gaussianReal 0 1) / (Nat.factorial 3 : ℝ) ^ 2 = 1 / 6`. -/
theorem lem4_P1 {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1)
    {i j : Fin p} (_hi : i ∈ H1 μ) (_hj : j ∈ H1 μ) (_hij : i ≠ j) :
    |covTest t μ Sigma i j -
        ((Ccoef t (μ i) 1 - Ccoef (2 - t) (μ i) 1) *
            (Ccoef t (μ j) 1 - Ccoef (2 - t) (μ j) 1) * Sigma i j +
          (1 / 2 : ℝ) * (Ccoef t (μ i) 2 - Ccoef (2 - t) (μ i) 2) *
            (Ccoef t (μ j) 2 - Ccoef (2 - t) (μ j) 2) * (Sigma i j) ^ 2 +
          ((∫ x, gHermite 3 x ^ 2 ∂gaussianReal 0 1) / (Nat.factorial 3 : ℝ) ^ 2) *
            (Ccoef t (μ i) 3 - Ccoef (2 - t) (μ i) 3) *
            (Ccoef t (μ j) 3 - Ccoef (2 - t) (μ j) 3) * (Sigma i j) ^ 3)| ≤
      bivariateExpandConst * (Sigma i j) ^ 4 := by
  have hg3 : (∫ x, gHermite 3 x ^ 2 ∂gaussianReal 0 1) / (Nat.factorial 3 : ℝ) ^ 2 = 1 / 6 := by
    have h := integral_gHermite_mul_gaussianReal 3 3
    simp only [↓reduceIte, show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat] at h
    have hsq : (fun x : ℝ => gHermite 3 x ^ 2) = fun x => gHermite 3 x * gHermite 3 x := by
      ext x; ring
    rw [hsq, h]
    norm_num
  rw [hg3]
  simpa only [bivariateCovApprox_def] using lem4_general ht (μ := μ) hSigma hdiag i j

/-- Exact `bivariateCovApprox` reduction for a cross pair `i ∈ H1 μ`, `j ∈ H0 μ` (`μ j = 0`):
the odd-order terms vanish and the quadratic coefficient is
`-phiPdf (zQuantile t) * zQuantile t * (Ccoef t (μ i) 2 - Ccoef (2 - t) (μ i) 2) =
phiPdf (zQuantile t) * |zQuantile t| * Hfun t (μ i)`. -/
theorem bivariateCovApprox_cross_eq {t μi : ℝ} (ht : t ∈ Set.Ioo 0 1) (ρ : ℝ) :
    bivariateCovApprox μi 0 t ρ =
      phiPdf (zQuantile t) * |zQuantile t| * Hfun t μi * ρ ^ 2 := by
  rw [bivariateCovApprox_def,
    Ccoef_diff_zero_odd ht (by decide : Odd 1),
    Ccoef_diff_zero_odd ht (by decide : Odd 3),
    Ccoef_diff_two_zero ht,
    Ccoef_diff_two ht μi,
    Hfun_def]
  simp_rw [← zQuantile_def, ← phiPdf_def]
  rw [abs_zQuantile_eq_neg ht]
  ring

/-- **Lemma 2 `(P2)` (exact expansion)** (`Supp.tex:243`): for `i ∈ H1 μ` and `j ∈ H0 μ`,
`covTest t μ Sigma i j` equals `phiPdf (zQuantile t) * |zQuantile t| * Hfun t (μ i) * σ_{ij}^2`
(equivalently `-(Sigma i j)^2 * φ(z_{t/2}) * z_{t/2} * (C^i_{t/2}(2) - C^i_{1-t/2}(2))`) up to
`bivariateExpandConst * (Sigma i j)^4`. -/
theorem lem4_P2_eq {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1)
    {i j : Fin p} (_hi : i ∈ H1 μ) (hj : j ∈ H0 μ) :
    |covTest t μ Sigma i j -
        phiPdf (zQuantile t) * |zQuantile t| * Hfun t (μ i) * (Sigma i j) ^ 2| ≤
      bivariateExpandConst * (Sigma i j) ^ 4 := by
  have h := lem4_general ht (μ := μ) hSigma hdiag i j
  rwa [(mem_H0_iff μ j).mp hj, bivariateCovApprox_cross_eq ht (Sigma i j)] at h

/-- **Lemma 2 `(P2)` (band enclosure)** (`Supp.tex:243-244`): for `i ∈ H1 μ`, `j ∈ H0 μ`, and
`μ i ∈ [-muRoot t, muRoot t]`, `covTest t μ Sigma i j` is sandwiched between
`-bivariateExpandConst * (Sigma i j)^4` and
`phiPdf (zQuantile t) * |zQuantile t| * Cmax t * (Sigma i j)^2 +
bivariateExpandConst * (Sigma i j)^4`. -/
theorem lem4_P2_in_Icc {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1)
    {i j : Fin p} (hi : i ∈ H1 μ) (hj : j ∈ H0 μ)
    (hμ : μ i ∈ Set.Icc (-muRoot t) (muRoot t)) :
    -bivariateExpandConst * (Sigma i j) ^ 4 ≤ covTest t μ Sigma i j ∧
      covTest t μ Sigma i j ≤
        phiPdf (zQuantile t) * |zQuantile t| * Cmax t * (Sigma i j) ^ 2 +
          bivariateExpandConst * (Sigma i j) ^ 4 := by
  have heq := abs_le.mp (lem4_P2_eq ht hSigma hdiag hi hj)
  have hH_nn : 0 ≤ Hfun t (μ i) := (Hfun_nonneg_iff ht).mpr hμ
  have hH_le : Hfun t (μ i) ≤ Cmax t := Hfun_le_Cmax ht hμ
  have hφ_nn : 0 ≤ phiPdf (zQuantile t) * |zQuantile t| :=
    mul_nonneg (phiPdf_pos _).le (abs_nonneg _)
  have hterm_nn : 0 ≤ phiPdf (zQuantile t) * |zQuantile t| * Hfun t (μ i) * (Sigma i j) ^ 2 :=
    mul_nonneg (mul_nonneg hφ_nn hH_nn) (sq_nonneg _)
  have hterm_le : phiPdf (zQuantile t) * |zQuantile t| * Hfun t (μ i) * (Sigma i j) ^ 2 ≤
      phiPdf (zQuantile t) * |zQuantile t| * Cmax t * (Sigma i j) ^ 2 := by
    gcongr
  constructor <;> linarith

/-- **Lemma 2 `(P2)` (large-signal upper bound)** (`Supp.tex:250-253`): for `i ∈ H1 μ`,
`j ∈ H0 μ`, and `muRoot t ≤ |μ i|`, `covTest t μ Sigma i j ≤ bivariateExpandConst * (Sigma i j)^4`.
-/
theorem lem4_P2_outside_Ioo {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1)
    {i j : Fin p} (hi : i ∈ H1 μ) (hj : j ∈ H0 μ) (hμ : muRoot t ≤ |μ i|) :
    covTest t μ Sigma i j ≤ bivariateExpandConst * (Sigma i j) ^ 4 := by
  have heq := (abs_le.mp (lem4_P2_eq ht hSigma hdiag hi hj)).2
  have hH_np : Hfun t (μ i) ≤ 0 := by
    by_cases heq_abs : |μ i| = muRoot t
    · have hmu_eq : μ i = muRoot t ∨ μ i = -muRoot t := abs_eq (muRoot_pos ht).le |>.mp heq_abs
      rcases hmu_eq with h1 | h1
      · rw [h1, Hfun_muRoot ht]
      · rw [h1, Hfun_neg, Hfun_muRoot ht]
    · have hlt : muRoot t < |μ i| := lt_of_le_of_ne hμ (Ne.symm heq_abs)
      have hnot : μ i ∉ Set.Icc (-muRoot t) (muRoot t) := fun hmem =>
        hlt.not_ge (abs_le.mpr hmem)
      exact le_of_not_ge fun hge => hnot ((Hfun_nonneg_iff ht).mp hge)
  have hφ_nn : 0 ≤ phiPdf (zQuantile t) * |zQuantile t| :=
    mul_nonneg (phiPdf_pos _).le (abs_nonneg _)
  have hterm_np : phiPdf (zQuantile t) * |zQuantile t| * Hfun t (μ i) * (Sigma i j) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hφ_nn hH_np) (sq_nonneg _)
  linarith

/-- **Lemma 2 `(P3)`** (`Supp.tex:255-258`): for `i ≠ j` in `H0 μ`, `covTest t μ Sigma i j`
equals `2 * phiPdf (zQuantile t)^2 * zQuantile t^2 * (Sigma i j)^2` up to
`bivariateExpandConst * (Sigma i j)^4`. -/
theorem lem4_P3 {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1)
    {i j : Fin p} (hi : i ∈ H0 μ) (hj : j ∈ H0 μ) (_hij : i ≠ j) :
    |covTest t μ Sigma i j -
        2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 * (Sigma i j) ^ 2| ≤
      bivariateExpandConst * (Sigma i j) ^ 4 := by
  have h := lem4_general ht (μ := μ) hSigma hdiag i j
  have happrox : bivariateCovApprox (μ i) (μ j) t (Sigma i j) =
      2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2 * (Sigma i j) ^ 2 := by
    rw [(mem_H0_iff μ i).mp hi, (mem_H0_iff μ j).mp hj, bivariateCovApprox_def,
      Ccoef_diff_zero_odd ht (by decide : Odd 1),
      Ccoef_diff_zero_odd ht (by decide : Odd 3),
      Ccoef_diff_two_zero ht, ← zQuantile_def, ← phiPdf_def]
    ring
  rwa [happrox] at h

end Lemma4

end Papers.arxiv_2207_00926

end
