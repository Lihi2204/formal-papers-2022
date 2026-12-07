module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luana L. Silva Ribeiro, Alagacone Sri
   Ranga, Yen Chi Lun, "Complementary Romanovski-Routh polynomials and their zeros",
   arXiv:2212.02260, https://arxiv.org/abs/2212.02260. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
public import Papers.arxiv_2212_02260.Defs
public import Papers.arxiv_2212_02260.ZerosAndSturm

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial

/-!
# Complementary Romanovski–Routh Polynomials: Asymptotics as `λ → ∞` and `η → ∞`

This module formalizes Section 4 of Ribeiro, Sri Ranga, and Lun (`arXiv:2212.02260`), establishing
the rescaled Hermite and Laguerre polynomial limits and the corresponding zero asymptotics as
$\lambda \to \infty$ and $\eta \to \infty$:

1. **Rescaled CRR polynomials and three-term recurrences**:
   - Hermite rescaling
     $\widehat{U}_n(b; x) =
     \frac{2^n (\lambda)_n}{\lambda^{n/2}} \mathcal{P}_n(b; x/\sqrt{\lambda})$
     and its perturbed Hermite recurrence.
   - Laguerre rescaling
     $\widetilde{U}_n(b; x) = \frac{(\lambda)_n}{\eta^n n!} x^n \mathcal{P}_n(b; 2\eta/x)$
     and its perturbed Laguerre recurrence.
2. **Theorem 4.1 (Polynomial asymptotics)**:
   - Exact $1/\sqrt{\lambda}$ remainder decomposition, uniform compact-set error bounds, and
     `Filter.atTop` $O(1/\lambda)$ asymptotics of $\widehat{U}_n(b; x)$ toward
     $H_n(x) - \frac{2\eta n}{\sqrt{\lambda}} H_{n-1}(x)$.
   - Exact $1/\eta^2$ remainder decomposition, uniform compact-set error bounds, and
     `Filter.atTop` $O(1/\eta^2)$ asymptotics of $\widetilde{U}_n(b; x)$ toward
     $L_n^{(2\lambda - 1)}(x)$.

## Main declarations

* `crrHermitePoly`, `crrHermitePoly_def`, `crrHermiteRescaled`, `crrHermiteRescaled_def`,
  `eval_crrHermitePoly`, `crrHermitePoly_zero`, `crrHermitePoly_one`, `crrHermitePoly_succ_succ`,
  `crrHermiteRescaled_succ_succ`.
* `crrLaguerrePoly`, `crrLaguerrePoly_def`, `crrLaguerreRescaled`, `crrLaguerreRescaled_def`,
  `eval_crrLaguerrePoly`, `crrLaguerrePoly_eval_of_ne_zero`, `crrLaguerrePoly_zero`,
  `crrLaguerrePoly_one`, `crrLaguerrePoly_succ_succ`, `crrLaguerreRescaled_succ_succ`.
* `crrHermitePoly_expansion`, `crrHermiteRescaled_uniform_bound`, `crrHermiteRescaled_isBigO`,
  `crrLaguerrePoly_expansion`, `crrLaguerreRescaled_uniform_bound`, `crrLaguerreRescaled_isBigO`.

## Source correspondence

* `OnZerosOfRomanovski_correcao_DEPOIS.tex` (`arXiv:2212.02260v3`):
  - Section 4, Eq. (4.1) and Theorem 4.1:
    `crrHermitePoly`, `crrLaguerrePoly`, `crrHermitePoly_succ_succ`, `crrLaguerrePoly_succ_succ`,
    `crrHermitePoly_expansion`, `crrHermiteRescaled_isBigO`, `crrLaguerrePoly_expansion`,
    `crrLaguerreRescaled_isBigO`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02260

open Asymptotics Filter Finset Polynomial
open scoped Nat Topology

/-! ### 1. Rescaled CRR Polynomials and Three-Term Recurrences -/

section RescaledDefinitions

private lemma natDegree_assocCrrPoly_le (k : ℕ) (lam eta : ℝ) (n : ℕ) :
    (assocCrrPoly k lam eta n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [assocCrrPoly_one]
    exact (natDegree_sub_le _ _).trans (by simp)
  | more m ih0 ih1 =>
    rw [assocCrrPoly_succ_succ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)
    · refine natDegree_mul_le.trans ?_
      have hquad : (C (crrCoeffD lam (k + m + 1)) * (X ^ 2 + 1 : ℝ[X])).natDegree ≤ 2 :=
        natDegree_mul_le.trans (by
          rw [natDegree_C, zero_add]
          exact (natDegree_add_le _ _).trans (by simp))
      omega

private lemma natDegree_crrPoly_le (lam eta : ℝ) (n : ℕ) :
    (crrPoly lam eta n).natDegree ≤ n :=
  natDegree_assocCrrPoly_le 0 lam eta n

/-- Hermite-rescaled complementary Romanovski–Routh polynomial
$\widehat{U}_n(b; x) = \frac{2^n (\lambda)_n}{\lambda^{n/2}} \mathcal{P}_n(b; x/\sqrt{\lambda})$
in `ℝ[X]`. -/
def crrHermitePoly (lam eta : ℝ) (n : ℕ) : ℝ[X] :=
  C ((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam / (Real.sqrt lam) ^ n) *
    (crrPoly lam eta n).comp (C (Real.sqrt lam)⁻¹ * X)

/-- Definitional unfolding of `crrHermitePoly`. -/
theorem crrHermitePoly_def (lam eta : ℝ) (n : ℕ) :
    crrHermitePoly lam eta n =
      C ((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam / (Real.sqrt lam) ^ n) *
        (crrPoly lam eta n).comp (C (Real.sqrt lam)⁻¹ * X) := rfl

/-- Pointwise evaluation of the Hermite-rescaled CRR polynomial
$\widehat{U}_n(b; x) = \frac{2^n (\lambda)_n}{\lambda^{n/2}} \mathcal{P}_n(b; x/\sqrt{\lambda})$.
-/
def crrHermiteRescaled (lam eta : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam / (Real.sqrt lam) ^ n) *
    (crrPoly lam eta n).eval (x / Real.sqrt lam)

/-- Definitional unfolding of `crrHermiteRescaled`. -/
theorem crrHermiteRescaled_def (lam eta : ℝ) (n : ℕ) (x : ℝ) :
    crrHermiteRescaled lam eta n x =
      ((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam / (Real.sqrt lam) ^ n) *
        (crrPoly lam eta n).eval (x / Real.sqrt lam) := rfl

/-- Pointwise evaluation of `crrHermitePoly lam eta n` coincides with `crrHermiteRescaled`. -/
@[simp]
theorem eval_crrHermitePoly (lam eta : ℝ) (n : ℕ) (x : ℝ) :
    (crrHermitePoly lam eta n).eval x = crrHermiteRescaled lam eta n x := by
  simp [crrHermitePoly_def, crrHermiteRescaled_def, eval_comp, inv_mul_eq_div]

private lemma natDegree_crrHermitePoly_le (lam eta : ℝ) (n : ℕ) :
    (crrHermitePoly lam eta n).natDegree ≤ n := by
  rw [crrHermitePoly_def]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine natDegree_comp_le.trans ?_
  have hlin : (C (Real.sqrt lam)⁻¹ * X).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp)
  exact (Nat.mul_le_mul_left _ hlin).trans (by simpa using natDegree_crrPoly_le lam eta n)

/-- Zeroth Hermite-rescaled CRR polynomial: $\widehat{U}_0(b; x) = 1$. -/
@[simp]
theorem crrHermitePoly_zero (lam eta : ℝ) : crrHermitePoly lam eta 0 = 1 := by
  simp [crrHermitePoly_def]

/-- First Hermite-rescaled CRR polynomial for $\lambda > 0$:
$\widehat{U}_1(b; x) = 2x - \frac{2\eta}{\sqrt{\lambda}}$. -/
theorem crrHermitePoly_one {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) :
    crrHermitePoly lam eta 1 = 2 * X - C (2 * eta / Real.sqrt lam) := by
  have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  apply Polynomial.funext; intro x
  simp only [crrHermitePoly_def, pow_one, ascPochhammer_one, eval_X, eval_mul, eval_C,
    eval_comp, eval_sub, eval_ofNat, crrPoly_one, crrCoeffC_succ, Nat.cast_zero, add_zero]
  set s : ℝ := Real.sqrt lam
  have hs' : s ≠ 0 := hs
  have hlam_s : lam = s ^ 2 := hsq.symm
  rw [hlam_s]
  field_simp [hs']

/-- Three-term recurrence (Eq. (4.1)) for `crrHermitePoly` in `ℝ[X]` when $\lambda > 0$:
$\widehat{U}_{n+2}(b; x) = 2(x - \alpha_{n+2}(x))\widehat{U}_{n+1}(b; x) -
(2(n + 1) + \beta_{n+2}(x))\widehat{U}_n(b; x)$. -/
theorem crrHermitePoly_succ_succ {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    crrHermitePoly lam eta (n + 2) =
      2 * (X - (C (eta / Real.sqrt lam) - C (((n : ℝ) + 1) / lam) * X)) *
        crrHermitePoly lam eta (n + 1) -
      (C (2 * ((n : ℝ) + 1)) +
        (C (((n : ℝ) + 1) / lam) * (2 * X ^ 2 + C (n : ℝ)) +
          C (((n : ℝ) + 1) * (n : ℝ) / lam ^ 2) * X ^ 2)) *
        crrHermitePoly lam eta n := by
  have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  apply Polynomial.funext; intro x
  simp only [eval_crrHermitePoly, crrHermiteRescaled_def, eval_sub, eval_mul, eval_add,
    eval_pow, eval_X, eval_C, eval_ofNat, crrPoly_succ_succ, crrCoeffC_succ, crrCoeffD_succ]
  rw [ascPochhammer_succ_eval (n + 1) lam, ascPochhammer_succ_eval n lam,
    pow_succ _ (n + 1), pow_succ _ n, pow_succ (Real.sqrt lam) (n + 1),
    pow_succ (Real.sqrt lam) n]
  push_cast
  simp only [eval_one]
  generalize (crrPoly lam eta n).eval (x / Real.sqrt lam) = p₀
  generalize (crrPoly lam eta (n + 1)).eval (x / Real.sqrt lam) = p₁
  generalize (ascPochhammer ℝ n).eval lam = ap
  have hsq' : Real.sqrt lam ^ 2 = lam := hsq
  generalize Real.sqrt lam = s at hs hsq' ⊢
  rw [← hsq']
  have hn1 : s ^ 2 + (n : ℝ) ≠ 0 := by positivity
  have hn2 : s ^ 2 + ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn3 : (n : ℝ) + s ^ 2 ≠ 0 := by positivity
  have hn4 : (n : ℝ) + s ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hs, hn1, hn2, hn3, hn4]
  ring

/-- Pointwise three-term recurrence (Eq. (4.1)) for `crrHermiteRescaled` when $\lambda > 0$. -/
theorem crrHermiteRescaled_succ_succ {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) (x : ℝ) :
    crrHermiteRescaled lam eta (n + 2) x =
      2 * (x - (eta / Real.sqrt lam - ((n : ℝ) + 1) / lam * x)) *
        crrHermiteRescaled lam eta (n + 1) x -
      (2 * ((n : ℝ) + 1) +
        (((n : ℝ) + 1) * (2 * x ^ 2 + n) / lam + ((n : ℝ) + 1) * n * x ^ 2 / lam ^ 2)) *
        crrHermiteRescaled lam eta n x := by
  have h := congrArg (fun p : ℝ[X] ↦ p.eval x) (crrHermitePoly_succ_succ hlam eta n)
  simp only [eval_crrHermitePoly, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C,
    eval_ofNat] at h
  rw [h]
  ring

/-- Laguerre-rescaled complementary Romanovski–Routh polynomial
$\widetilde{U}_n(b; x) = \frac{(\lambda)_n}{\eta^n n!} x^n \mathcal{P}_n(b; 2\eta/x)$
in `ℝ[X]`. -/
def crrLaguerrePoly (lam eta : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C ((ascPochhammer ℝ n).eval lam / (n ! : ℝ) * (2 : ℝ) ^ k / eta ^ (n - k) *
      (crrPoly lam eta n).coeff k) * X ^ (n - k)

/-- Definitional unfolding of `crrLaguerrePoly`. -/
theorem crrLaguerrePoly_def (lam eta : ℝ) (n : ℕ) :
    crrLaguerrePoly lam eta n =
      ∑ k ∈ Finset.range (n + 1),
        C ((ascPochhammer ℝ n).eval lam / (n ! : ℝ) * (2 : ℝ) ^ k / eta ^ (n - k) *
          (crrPoly lam eta n).coeff k) * X ^ (n - k) := rfl

/-- Pointwise evaluation of the Laguerre-rescaled CRR polynomial $\widetilde{U}_n(b; x)$. -/
def crrLaguerreRescaled (lam eta : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (crrLaguerrePoly lam eta n).eval x

/-- Definitional unfolding of `crrLaguerreRescaled`. -/
theorem crrLaguerreRescaled_def (lam eta : ℝ) (n : ℕ) (x : ℝ) :
    crrLaguerreRescaled lam eta n x = (crrLaguerrePoly lam eta n).eval x := rfl

/-- Pointwise evaluation of `crrLaguerrePoly lam eta n` coincides with `crrLaguerreRescaled`. -/
@[simp]
theorem eval_crrLaguerrePoly (lam eta : ℝ) (n : ℕ) (x : ℝ) :
    (crrLaguerrePoly lam eta n).eval x = crrLaguerreRescaled lam eta n x := rfl

private lemma natDegree_crrLaguerrePoly_le (lam eta : ℝ) (n : ℕ) :
    (crrLaguerrePoly lam eta n).natDegree ≤ n := by
  rw [crrLaguerrePoly_def]
  refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add, natDegree_X_pow]
  exact Nat.sub_le n k

/-- For $\eta \neq 0$ and $x \neq 0$, `crrLaguerrePoly lam eta n` evaluates to
$\frac{(\lambda)_n}{\eta^n n!} x^n \mathcal{P}_n(b; 2\eta/x)$. -/
theorem crrLaguerrePoly_eval_of_ne_zero (lam : ℝ) {eta : ℝ} (heta : eta ≠ 0) (n : ℕ) {x : ℝ}
    (hx : x ≠ 0) :
    (crrLaguerrePoly lam eta n).eval x =
      ((ascPochhammer ℝ n).eval lam / (eta ^ n * (n ! : ℝ))) * x ^ n *
        (crrPoly lam eta n).eval (2 * eta / x) := by
  rw [crrLaguerrePoly_def, eval_finsetSum,
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_crrPoly_le lam eta n)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have heta_pow : eta ^ n = eta ^ k * eta ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have hx_pow : x ^ n = x ^ k * x ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have heta_k : eta ^ k ≠ 0 := pow_ne_zero k heta
  have heta_nk : eta ^ (n - k) ≠ 0 := pow_ne_zero (n - k) heta
  have hx_k : x ^ k ≠ 0 := pow_ne_zero k hx
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [div_pow, mul_pow, heta_pow, hx_pow]
  field_simp [heta_k, heta_nk, hx_k, hfac]

/-- Zeroth Laguerre-rescaled CRR polynomial: $\widetilde{U}_0(b; x) = 1$. -/
@[simp]
theorem crrLaguerrePoly_zero (lam eta : ℝ) : crrLaguerrePoly lam eta 0 = 1 := by
  simp [crrLaguerrePoly_def]

/-- First Laguerre-rescaled CRR polynomial for $\lambda > 0$ and $\eta \neq 0$:
$\widetilde{U}_1(b; x) = 2\lambda - x = L_1^{(2\lambda - 1)}(x)$. -/
theorem crrLaguerrePoly_one {lam eta : ℝ} (hlam : 0 < lam) (heta : eta ≠ 0) :
    crrLaguerrePoly lam eta 1 = C (2 * lam) - X := by
  rw [crrLaguerrePoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one,
    Nat.factorial_one, Nat.cast_one, div_one, ascPochhammer_one, crrPoly_one,
    coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, coeff_X_one, coeff_C_succ, sub_zero,
    crrCoeffC_succ, Nat.cast_zero, add_zero, eval_X]
  have h1 : lam / eta * -(eta / lam) = -1 := by field_simp [hlam.ne', heta]
  rw [h1]
  ext n
  rcases n with _ | _ | _ <;> simp
  ring

private lemma eq_of_eval_ne_zero_eq {P Q : ℝ[X]} (h : ∀ x : ℝ, x ≠ 0 → P.eval x = Q.eval x) :
    P = Q := by
  apply Polynomial.funext; intro x
  by_cases hx : x = 0
  · subst hx
    have hcont : ContinuousWithinAt (fun t : ℝ ↦ P.eval t - Q.eval t) (Set.Ioi 0) 0 :=
      (P.continuous.sub Q.continuous).continuousWithinAt
    have hev : (fun t : ℝ ↦ P.eval t - Q.eval t) =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [h t ht.ne']
    have hlim0 : Tendsto (fun t : ℝ ↦ P.eval t - Q.eval t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' hev.symm
    exact sub_eq_zero.mp (tendsto_nhds_unique hcont hlim0)
  · exact h x hx

/-- Three-term recurrence for `crrLaguerrePoly` in `ℝ[X]` when $\lambda > 0$ and $\eta \neq 0$:
$\widetilde{U}_{n+2}(b; x) = \left(2 + \frac{2\lambda - 2 - x}{n + 2}\right)
\widetilde{U}_{n+1}(b; x) - \left(1 + \frac{2\lambda - 2}{n + 2}\right)
\left(1 + \left(\frac{x}{2\eta}\right)^2\right) \widetilde{U}_n(b; x)$. -/
theorem crrLaguerrePoly_succ_succ {lam eta : ℝ} (hlam : 0 < lam) (heta : eta ≠ 0) (n : ℕ) :
    crrLaguerrePoly lam eta (n + 2) =
      (C (2 + (2 * lam - 2) / ((n : ℝ) + 2)) - C (((n : ℝ) + 2)⁻¹) * X) *
        crrLaguerrePoly lam eta (n + 1) -
      C (1 + (2 * lam - 2) / ((n : ℝ) + 2)) * (1 + C ((2 * eta)⁻¹ ^ 2) * X ^ 2) *
        crrLaguerrePoly lam eta n := by
  refine eq_of_eval_ne_zero_eq fun x hx ↦ ?_
  simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one]
  rw [crrLaguerrePoly_eval_of_ne_zero lam heta (n + 2) hx,
    crrLaguerrePoly_eval_of_ne_zero lam heta (n + 1) hx,
    crrLaguerrePoly_eval_of_ne_zero lam heta n hx,
    crrPoly_succ_succ]
  simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one,
    crrCoeffC_succ, crrCoeffD_succ]
  rw [ascPochhammer_succ_eval (n + 1) lam, ascPochhammer_succ_eval n lam,
    Nat.factorial_succ (n + 1), Nat.factorial_succ n, pow_succ _ (n + 1), pow_succ _ n,
    pow_succ x (n + 1), pow_succ x n]
  have hlam_n : lam + n ≠ 0 := by positivity
  have hlam_n1 : lam + n + 1 ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  push_cast
  field_simp [heta, hx, hlam_n, hlam_n1, hn1, hn2, hfac]
  ring

/-- Pointwise three-term recurrence for `crrLaguerreRescaled` when $\lambda > 0$ and
$\eta \neq 0$. -/
theorem crrLaguerreRescaled_succ_succ {lam eta : ℝ} (hlam : 0 < lam) (heta : eta ≠ 0) (n : ℕ)
    (x : ℝ) :
    crrLaguerreRescaled lam eta (n + 2) x =
      (2 + (2 * lam - 2 - x) / ((n : ℝ) + 2)) * crrLaguerreRescaled lam eta (n + 1) x -
      (1 + (2 * lam - 2) / ((n : ℝ) + 2)) * (1 + (x / (2 * eta)) ^ 2) *
        crrLaguerreRescaled lam eta n x := by
  have h := congrArg (fun p : ℝ[X] ↦ p.eval x) (crrLaguerrePoly_succ_succ hlam heta n)
  simp only [eval_crrLaguerrePoly, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C,
    eval_one] at h
  rw [h]
  ring

end RescaledDefinitions

/-! ### 2. Theorem 4.1: Polynomial Asymptotics in `1/√λ` and `1/η` -/

section Theorem41

private lemma abs_eval_le_sum_abs_coeff (P : ℝ[X]) {r x : ℝ} (hx : |x| ≤ r) :
    |P.eval x| ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * r ^ i := by
  rw [eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx i) (abs_nonneg _)

private lemma exists_abs_eval_le_on_ball (P : ℝ[X]) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ℝ}, |x| ≤ r → |P.eval x| ≤ C :=
  ⟨∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * r ^ i,
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr _),
    fun hx ↦ abs_eval_le_sum_abs_coeff P hx⟩

private lemma sq_le_one_of_abs_le_one {eps : ℝ} (heps : |eps| ≤ 1) : eps ^ 2 ≤ 1 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg eps]

private lemma sq_le_sq_of_abs_le {x r : ℝ} (hx : |x| ≤ r) : x ^ 2 ≤ r ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg x) hx 2

private lemma physicistsHermiteR_add_two (n : ℕ) :
    physicistsHermiteR (n + 2) =
      2 * X * physicistsHermiteR (n + 1) - C (2 * ((n : ℝ) + 1)) * physicistsHermiteR n := by
  have hode := physicistsHermiteR_ode (n + 2)
  rw [derivative_physicistsHermiteR_succ (n + 1), derivative_C_mul,
    derivative_physicistsHermiteR_succ n] at hode
  rw [show (2 : ℝ) * ((n + 2 : ℕ) : ℝ) = 2 * (((n + 1 : ℕ) : ℝ) + 1) by push_cast; ring] at hode
  have hne : C (2 * (((n + 1 : ℕ) : ℝ) + 1)) ≠ 0 := C_ne_zero.mpr (by positivity)
  refine mul_left_cancel₀ hne ?_
  linear_combination hode

private lemma physicistsHermiteR_succ_eq (n : ℕ) :
    physicistsHermiteR (n + 1) =
      2 * X * physicistsHermiteR n -
        C (2 * (n : ℝ)) * (if n = 0 then 0 else physicistsHermiteR (n - 1)) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one]
    simpa [Nat.cast_add, Nat.cast_one] using physicistsHermiteR_add_two m

private def crrHermiteEpsPoly (eps eta : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 2 * X - C (2 * eta * eps)
  | n + 2 =>
      2 * (X - (C (eta * eps) - C (((n : ℝ) + 1) * eps ^ 2) * X)) *
        crrHermiteEpsPoly eps eta (n + 1) -
      (C (2 * ((n : ℝ) + 1)) +
        (C (((n : ℝ) + 1) * eps ^ 2) * (2 * X ^ 2 + C (n : ℝ)) +
          C (((n : ℝ) + 1) * (n : ℝ) * eps ^ 4) * X ^ 2)) *
        crrHermiteEpsPoly eps eta n

private def crrHermiteRemPoly (eps eta : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 0
  | n + 2 =>
      (2 * X - C (2 * eta * eps)) * crrHermiteRemPoly eps eta (n + 1) -
      C (2 * ((n : ℝ) + 1)) * crrHermiteRemPoly eps eta n +
      C (2 * ((n : ℝ) + 1)) * X * crrHermiteEpsPoly eps eta (n + 1) -
      (C ((n : ℝ) + 1) * (2 * X ^ 2 + C (n : ℝ)) +
        C (((n : ℝ) + 1) * (n : ℝ) * eps ^ 2) * X ^ 2) *
        crrHermiteEpsPoly eps eta n +
      C (4 * eta ^ 2 * ((n : ℝ) + 1)) * physicistsHermiteR n

private lemma crrHermitePoly_eq_epsPoly {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    crrHermitePoly lam eta n = crrHermiteEpsPoly (1 / Real.sqrt lam) eta n := by
  have hsq : (1 / Real.sqrt lam) ^ 2 = 1 / lam := by
    rw [div_pow, one_pow, Real.sq_sqrt hlam.le]
  have hfour : (1 / Real.sqrt lam) ^ 4 = 1 / lam ^ 2 := by
    rw [show (1 / Real.sqrt lam) ^ 4 = ((1 / Real.sqrt lam) ^ 2) ^ 2 by ring, hsq, one_div,
      inv_pow, one_div]
  induction n using Nat.twoStepInduction with
  | zero => simp [crrHermiteEpsPoly]
  | one =>
    rw [crrHermitePoly_one hlam eta, crrHermiteEpsPoly, mul_one_div]
  | more m ih0 ih1 =>
    apply Polynomial.funext; intro x
    rw [crrHermitePoly_succ_succ hlam eta m, crrHermiteEpsPoly, ih1, ih0]
    simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_ofNat]
    rw [hsq, hfour]
    ring

private lemma crrHermiteEpsPoly_eq_main_add_rem (eps eta : ℝ) (n : ℕ) :
    crrHermiteEpsPoly eps eta n =
      physicistsHermiteR n -
        C (2 * eta * (n : ℝ) * eps) * (if n = 0 then 0 else physicistsHermiteR (n - 1)) +
      C (eps ^ 2) * crrHermiteRemPoly eps eta n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [crrHermiteEpsPoly, crrHermiteRemPoly]
  | one =>
    apply Polynomial.funext; intro x
    simp [crrHermiteEpsPoly, crrHermiteRemPoly]
  | more m ih0 ih1 =>
    have hrec1 := congrArg (fun p : ℝ[X] ↦ p.eval) (physicistsHermiteR_succ_eq m)
    have hrec2 := congrArg (fun p : ℝ[X] ↦ p.eval) (physicistsHermiteR_add_two m)
    apply Polynomial.funext; intro x
    have h1 := congrFun hrec1 x
    have h2 := congrFun hrec2 x
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_C] at h1 h2
    rw [crrHermiteEpsPoly, crrHermiteRemPoly, ih1, ih0]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_sub, eval_add, eval_mul,
      eval_pow, eval_C, eval_X, eval_ofNat]
    push_cast
    linear_combination 2 * eta * eps * ((m : ℝ) + 1) * h1 - h2

private lemma abs_two_mul_sub_eta_le {eta eps x r : ℝ} (heps : |eps| ≤ 1) (hx : |x| ≤ r) :
    |2 * x - 2 * eta * eps| ≤ 2 * r + 2 * |eta| := by
  calc
    |2 * x - 2 * eta * eps|
      ≤ |2 * x| + |2 * eta * eps| := abs_sub _ _
    _ = 2 * |x| + 2 * |eta| * |eps| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    _ ≤ 2 * r + 2 * |eta| * 1 := by gcongr
    _ = 2 * r + 2 * |eta| := by ring

private lemma crrHermiteEpsPoly_uniform_bound (eta : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {eps x : ℝ}, |eps| ≤ 1 → |x| ≤ r →
      |(crrHermiteEpsPoly eps eta n).eval x| ≤ C := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨1, zero_le_one, fun _ _ ↦ ?_⟩
    simp [crrHermiteEpsPoly]
  | one =>
    refine ⟨2 * r + 2 * |eta|, by positivity, fun {eps x} heps hx ↦ ?_⟩
    simp only [crrHermiteEpsPoly, eval_sub, eval_mul, eval_ofNat, eval_X, eval_C]
    exact abs_two_mul_sub_eta_le heps hx
  | more m ih0 ih1 =>
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := ih0
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := ih1
    set A : ℝ := 2 * (r + |eta| + ((m : ℝ) + 1) * r)
    set B : ℝ := 2 * ((m : ℝ) + 1) + (((m : ℝ) + 1) * (2 * r ^ 2 + m) +
      ((m : ℝ) + 1) * m * r ^ 2)
    refine ⟨A * C₁ + B * C₀, by positivity, fun {eps x} heps hx ↦ ?_⟩
    have heps2 : eps ^ 2 ≤ 1 := sq_le_one_of_abs_le_one heps
    have heps4 : eps ^ 4 ≤ 1 := by
      rw [show eps ^ 4 = (eps ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg eps]
    have hx2 : x ^ 2 ≤ r ^ 2 := sq_le_sq_of_abs_le hx
    have hA : |2 * (x - (eta * eps - ((m : ℝ) + 1) * eps ^ 2 * x))| ≤ A := by
      have hid : 2 * (x - (eta * eps - ((m : ℝ) + 1) * eps ^ 2 * x)) =
          2 * x - 2 * eta * eps + 2 * ((m : ℝ) + 1) * eps ^ 2 * x := by ring
      have hterm1 : |2 * x - 2 * eta * eps| ≤ 2 * r + 2 * |eta| :=
        abs_two_mul_sub_eta_le heps hx
      have hterm2 : |2 * ((m : ℝ) + 1) * eps ^ 2 * x| ≤ 2 * ((m : ℝ) + 1) * 1 * r := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ((m : ℝ) + 1) * eps ^ 2)]
        gcongr
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      calc
        |2 * x - 2 * eta * eps| + |2 * ((m : ℝ) + 1) * eps ^ 2 * x|
          ≤ (2 * r + 2 * |eta|) + 2 * ((m : ℝ) + 1) * 1 * r := add_le_add hterm1 hterm2
        _ = A := by simp [A]; ring
    have hB :
        |2 * ((m : ℝ) + 1) + (((m : ℝ) + 1) * eps ^ 2 * (2 * x ^ 2 + m) +
          ((m : ℝ) + 1) * m * eps ^ 4 * x ^ 2)| ≤ B := by
      rw [abs_of_nonneg (by positivity)]
      calc
        2 * ((m : ℝ) + 1) + (((m : ℝ) + 1) * eps ^ 2 * (2 * x ^ 2 + m) +
            ((m : ℝ) + 1) * m * eps ^ 4 * x ^ 2)
          ≤ 2 * ((m : ℝ) + 1) + (((m : ℝ) + 1) * 1 * (2 * r ^ 2 + m) +
              ((m : ℝ) + 1) * m * 1 * r ^ 2) := by gcongr
        _ = B := by simp [B]
    rw [crrHermiteEpsPoly]
    simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_ofNat]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hA (hC₁ heps hx) (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul hB (hC₀ heps hx) (abs_nonneg _) (by positivity)

private lemma crrHermiteRemPoly_uniform_bound (eta : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {eps x : ℝ}, |eps| ≤ 1 → |x| ≤ r →
      |(crrHermiteRemPoly eps eta n).eval x| ≤ C := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, le_rfl, fun _ _ ↦ by simp [crrHermiteRemPoly]⟩
  | one => exact ⟨0, le_rfl, fun _ _ ↦ by simp [crrHermiteRemPoly]⟩
  | more m ih0 ih1 =>
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := ih0
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := ih1
    obtain ⟨E₀, hE₀_nn, hE₀⟩ := crrHermiteEpsPoly_uniform_bound eta m hr
    obtain ⟨E₁, hE₁_nn, hE₁⟩ := crrHermiteEpsPoly_uniform_bound eta (m + 1) hr
    obtain ⟨H₀, hH₀_nn, hH₀⟩ := exists_abs_eval_le_on_ball (physicistsHermiteR m) hr
    set K₁ : ℝ := 2 * r + 2 * |eta|
    set K₂ : ℝ := 2 * ((m : ℝ) + 1)
    set K₃ : ℝ := 2 * ((m : ℝ) + 1) * r
    set K₄ : ℝ := ((m : ℝ) + 1) * (2 * r ^ 2 + m) + ((m : ℝ) + 1) * m * r ^ 2
    set K₅ : ℝ := 4 * eta ^ 2 * ((m : ℝ) + 1)
    refine ⟨K₁ * C₁ + K₂ * C₀ + K₃ * E₁ + K₄ * E₀ + K₅ * H₀, by positivity,
      fun {eps x} heps hx ↦ ?_⟩
    have heps2 : eps ^ 2 ≤ 1 := sq_le_one_of_abs_le_one heps
    have hx2 : x ^ 2 ≤ r ^ 2 := sq_le_sq_of_abs_le hx
    have hK₁ : |2 * x - 2 * eta * eps| ≤ K₁ := abs_two_mul_sub_eta_le heps hx
    have hK₃ : |2 * ((m : ℝ) + 1) * x| ≤ K₃ := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    have hK₄ : |((m : ℝ) + 1) * (2 * x ^ 2 + m) + ((m : ℝ) + 1) * m * eps ^ 2 * x ^ 2| ≤ K₄ := by
      rw [abs_of_nonneg (by positivity)]
      calc
        ((m : ℝ) + 1) * (2 * x ^ 2 + m) + ((m : ℝ) + 1) * m * eps ^ 2 * x ^ 2
          ≤ ((m : ℝ) + 1) * (2 * r ^ 2 + m) + ((m : ℝ) + 1) * m * 1 * r ^ 2 := by gcongr
        _ = K₄ := by simp [K₄]
    rw [crrHermiteRemPoly]
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul hK₁ (hC₁ heps hx) (abs_nonneg _) (by positivity)
          · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))]
            exact mul_le_mul_of_nonneg_left (hC₀ heps hx) (by positivity)
        · rw [abs_mul]
          exact mul_le_mul hK₃ (hE₁ heps hx) (abs_nonneg _) (by positivity)
      · rw [abs_mul]
        exact mul_le_mul hK₄ (hE₀ heps hx) (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * eta ^ 2 * ((m : ℝ) + 1))]
      exact mul_le_mul_of_nonneg_left (hH₀ hx) (by positivity)

/-- **Theorem 4.1 (Part 1, exact $1/\sqrt{\lambda}$ polynomial remainder form)**:
For each $n \in \mathbb{N}$ and $\eta \in \mathbb{R}$, there exists a remainder polynomial family
$R_\varepsilon \in \mathbb{R}[X]$ (uniformly bounded on every compact ball $|x| \le r$ for
$|\varepsilon| \le 1$) such that for all $\lambda > 0$,
$\widehat{U}_n(b; x) = H_n(x) - \frac{2\eta n}{\sqrt{\lambda}} H_{n-1}(x) +
\frac{1}{\lambda} R_{1/\sqrt{\lambda}}(x)$. -/
theorem crrHermitePoly_expansion (eta : ℝ) (n : ℕ) :
    ∃ R : ℝ → ℝ[X],
      (∀ {lam : ℝ}, 0 < lam →
        crrHermitePoly lam eta n =
          physicistsHermiteR n -
            C (2 * eta * (n : ℝ) / Real.sqrt lam) *
              (if n = 0 then 0 else physicistsHermiteR (n - 1)) +
            C (1 / lam) * R (1 / Real.sqrt lam)) ∧
      (∀ r : ℝ, 0 ≤ r → ∃ C : ℝ, 0 ≤ C ∧ ∀ {eps x : ℝ}, |eps| ≤ 1 → |x| ≤ r →
        |(R eps).eval x| ≤ C) := by
  refine ⟨fun eps ↦ crrHermiteRemPoly eps eta n, fun {lam} hlam ↦ ?_,
    fun r hr ↦ crrHermiteRemPoly_uniform_bound eta n hr⟩
  rw [crrHermitePoly_eq_epsPoly hlam eta n, crrHermiteEpsPoly_eq_main_add_rem,
    div_pow, one_pow, Real.sq_sqrt hlam.le, mul_one_div]

/-- **Theorem 4.1 (Part 1, uniform compact-set bound)**:
For each $n \in \mathbb{N}$, $\eta \in \mathbb{R}$, and $r \ge 0$, there exists $C \ge 0$ such
that for all $\lambda \ge 1$ and $|x| \le r$,
$\left|\widehat{U}_n(b; x) - \left(H_n(x) - \frac{2\eta n}{\sqrt{\lambda}} H_{n-1}(x)\right)\right|
\le \frac{C}{\lambda}$. -/
theorem crrHermiteRescaled_uniform_bound (eta : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {lam x : ℝ}, 1 ≤ lam → |x| ≤ r →
      |crrHermiteRescaled lam eta n x -
        ((physicistsHermiteR n).eval x -
          2 * eta * n * (if n = 0 then 0 else (physicistsHermiteR (n - 1)).eval x) /
            Real.sqrt lam)| ≤ C / lam := by
  obtain ⟨R, hExp, hBnd⟩ := crrHermitePoly_expansion eta n
  obtain ⟨C, hC_nn, hC⟩ := hBnd r hr
  refine ⟨C, hC_nn, fun {lam x} hlam hx ↦ ?_⟩
  have hlam_pos : 0 < lam := by linarith
  have hs_ge : 1 ≤ Real.sqrt lam := by simpa using Real.sqrt_le_sqrt hlam
  have heps_le : |1 / Real.sqrt lam| ≤ 1 := by
    rw [abs_of_pos (by positivity), one_div]
    exact inv_le_one_of_one_le₀ hs_ge
  have hev := congrArg (Polynomial.eval x) (hExp hlam_pos)
  simp only [eval_crrHermitePoly, eval_add, eval_sub, eval_mul, eval_C] at hev
  have hdiff :
      crrHermiteRescaled lam eta n x -
        ((physicistsHermiteR n).eval x -
          2 * eta * n * (if n = 0 then 0 else (physicistsHermiteR (n - 1)).eval x) /
            Real.sqrt lam) =
      (1 / lam) * (R (1 / Real.sqrt lam)).eval x := by
    rw [hev]
    split_ifs <;> simp
    ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (hC heps_le hx) hlam_pos.le

/-- **Theorem 4.1 (Part 1, `Filter.atTop` asymptotic form)**:
For each $n \in \mathbb{N}$ and $\eta, x \in \mathbb{R}$,
$\widehat{U}_n(b; x) = H_n(x) - \frac{2\eta n}{\sqrt{\lambda}} H_{n-1}(x) + O(1/\lambda)$ as
$\lambda \to \infty$. -/
theorem crrHermiteRescaled_isBigO (eta : ℝ) (n : ℕ) (x : ℝ) :
    (fun lam : ℝ ↦ crrHermiteRescaled lam eta n x -
      ((physicistsHermiteR n).eval x -
        2 * eta * n * (if n = 0 then 0 else (physicistsHermiteR (n - 1)).eval x) /
          Real.sqrt lam)) =O[Filter.atTop] (fun lam : ℝ ↦ 1 / lam) := by
  obtain ⟨C, _, hC⟩ := crrHermiteRescaled_uniform_bound eta n (r := |x|) (abs_nonneg x)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
  have hlam_pos : 0 < lam := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / lam),
    mul_one_div]
  exact hC hlam le_rfl

private def crrLaguerreEpsPoly (lam eps : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (2 * lam) - X
  | n + 2 =>
      (C (2 + (2 * lam - 2) / ((n : ℝ) + 2)) - C (((n : ℝ) + 2)⁻¹) * X) *
        crrLaguerreEpsPoly lam eps (n + 1) -
      C (1 + (2 * lam - 2) / ((n : ℝ) + 2)) * (1 + C (eps ^ 2 / 4) * X ^ 2) *
        crrLaguerreEpsPoly lam eps n

private def crrLaguerreRemPoly (lam eps : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 0
  | n + 2 =>
      (C (2 + (2 * lam - 2) / ((n : ℝ) + 2)) - C (((n : ℝ) + 2)⁻¹) * X) *
        crrLaguerreRemPoly lam eps (n + 1) -
      C (1 + (2 * lam - 2) / ((n : ℝ) + 2)) * (1 + C (eps ^ 2 / 4) * X ^ 2) *
        crrLaguerreRemPoly lam eps n -
      C ((1 + (2 * lam - 2) / ((n : ℝ) + 2)) / 4) * X ^ 2 *
        genLaguerre ℝ (2 * lam - 1) n

private lemma crrLaguerrePoly_eq_epsPoly {lam eta : ℝ} (hlam : 0 < lam) (heta : eta ≠ 0) (n : ℕ) :
    crrLaguerrePoly lam eta n = crrLaguerreEpsPoly lam (1 / eta) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [crrLaguerreEpsPoly]
  | one => rw [crrLaguerrePoly_one hlam heta, crrLaguerreEpsPoly]
  | more m ih0 ih1 =>
    apply Polynomial.funext; intro x
    rw [crrLaguerrePoly_succ_succ hlam heta m, crrLaguerreEpsPoly, ih1, ih0]
    simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one]
    ring

private lemma genLaguerre_add_two_div (lam : ℝ) (n : ℕ) :
    genLaguerre ℝ (2 * lam - 1) (n + 2) =
      (C (2 + (2 * lam - 2) / ((n : ℝ) + 2)) - C (((n : ℝ) + 2)⁻¹) * X) *
        genLaguerre ℝ (2 * lam - 1) (n + 1) -
      C (1 + (2 * lam - 2) / ((n : ℝ) + 2)) * genLaguerre ℝ (2 * lam - 1) n := by
  have h := congrArg (fun p : ℝ[X] ↦ p.eval) (genLaguerre_mul_add_two ℝ (2 * lam - 1) n)
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  apply Polynomial.funext; intro x
  have hx := congrFun h x
  simp only [eval_mul, eval_C, eval_sub, eval_X] at hx ⊢
  field_simp [hn2]
  linear_combination hx

private lemma crrLaguerreEpsPoly_eq_main_add_rem (lam eps : ℝ) (n : ℕ) :
    crrLaguerreEpsPoly lam eps n =
      genLaguerre ℝ (2 * lam - 1) n + C (eps ^ 2) * crrLaguerreRemPoly lam eps n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [crrLaguerreEpsPoly, crrLaguerreRemPoly]
  | one =>
    rw [crrLaguerreEpsPoly, crrLaguerreRemPoly, genLaguerre_one]
    simp only [sub_add_cancel, mul_zero, add_zero]
  | more m ih0 ih1 =>
    have hrec := congrArg (fun p : ℝ[X] ↦ p.eval) (genLaguerre_add_two_div lam m)
    apply Polynomial.funext; intro x
    have hx := congrFun hrec x
    simp only [eval_sub, eval_mul, eval_C, eval_X] at hx
    rw [crrLaguerreEpsPoly, crrLaguerreRemPoly, ih1, ih0]
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    linear_combination -hx

private lemma laguerre_step_coeff_bounds {lam eps x r : ℝ} (m : ℕ) (heps : |eps| ≤ 1)
    (hx : |x| ≤ r) :
    |2 + (2 * lam - 2) / ((m : ℝ) + 2) - ((m : ℝ) + 2)⁻¹ * x| ≤
        |2 + (2 * lam - 2) / ((m : ℝ) + 2)| + ((m : ℝ) + 2)⁻¹ * r ∧
      |1 + (2 * lam - 2) / ((m : ℝ) + 2)| * |1 + eps ^ 2 / 4 * x ^ 2| ≤
        |1 + (2 * lam - 2) / ((m : ℝ) + 2)| * (1 + 1 / 4 * r ^ 2) := by
  have heps2 : eps ^ 2 ≤ 1 := sq_le_one_of_abs_le_one heps
  have hx2 : x ^ 2 ≤ r ^ 2 := sq_le_sq_of_abs_le hx
  refine ⟨?_, ?_⟩
  · refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 2)⁻¹)]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  · rw [abs_of_nonneg (by positivity : 0 ≤ 1 + eps ^ 2 / 4 * x ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hmul : eps ^ 2 / 4 * x ^ 2 ≤ 1 / 4 * r ^ 2 := by gcongr
    linarith

private lemma crrLaguerreEpsPoly_uniform_bound (lam : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {eps x : ℝ}, |eps| ≤ 1 → |x| ≤ r →
      |(crrLaguerreEpsPoly lam eps n).eval x| ≤ C := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, zero_le_one, fun _ _ ↦ by simp [crrLaguerreEpsPoly]⟩
  | one =>
    refine ⟨|2 * lam| + r, by positivity, fun _ hx ↦ ?_⟩
    simp only [crrLaguerreEpsPoly, eval_sub, eval_C, eval_X]
    exact (abs_sub _ _).trans (add_le_add le_rfl hx)
  | more m ih0 ih1 =>
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := ih0
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := ih1
    set A : ℝ := |2 + (2 * lam - 2) / ((m : ℝ) + 2)| + ((m : ℝ) + 2)⁻¹ * r
    set B : ℝ := |1 + (2 * lam - 2) / ((m : ℝ) + 2)| * (1 + 1 / 4 * r ^ 2)
    refine ⟨A * C₁ + B * C₀, by positivity, fun {eps x} heps hx ↦ ?_⟩
    obtain ⟨hA, hB⟩ := laguerre_step_coeff_bounds (lam := lam) m heps hx
    rw [crrLaguerreEpsPoly]
    simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hA (hC₁ heps hx) (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul]
      exact mul_le_mul hB (hC₀ heps hx) (abs_nonneg _) (by positivity)

private lemma crrLaguerreRemPoly_uniform_bound (lam : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {eps x : ℝ}, |eps| ≤ 1 → |x| ≤ r →
      |(crrLaguerreRemPoly lam eps n).eval x| ≤ C := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, le_rfl, fun _ _ ↦ by simp [crrLaguerreRemPoly]⟩
  | one => exact ⟨0, le_rfl, fun _ _ ↦ by simp [crrLaguerreRemPoly]⟩
  | more m ih0 ih1 =>
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := ih0
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := ih1
    obtain ⟨L₀, hL₀_nn, hL₀⟩ := exists_abs_eval_le_on_ball (genLaguerre ℝ (2 * lam - 1) m) hr
    set A : ℝ := |2 + (2 * lam - 2) / ((m : ℝ) + 2)| + ((m : ℝ) + 2)⁻¹ * r
    set B : ℝ := |1 + (2 * lam - 2) / ((m : ℝ) + 2)| * (1 + 1 / 4 * r ^ 2)
    set D : ℝ := |(1 + (2 * lam - 2) / ((m : ℝ) + 2)) / 4| * r ^ 2
    refine ⟨A * C₁ + B * C₀ + D * L₀, by positivity, fun {eps x} heps hx ↦ ?_⟩
    obtain ⟨hA, hB⟩ := laguerre_step_coeff_bounds (lam := lam) m heps hx
    have hD : |(1 + (2 * lam - 2) / ((m : ℝ) + 2)) / 4 * x ^ 2| ≤ D := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx 2) (abs_nonneg _)
    rw [crrLaguerreRemPoly]
    simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul hA (hC₁ heps hx) (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_mul]
        exact mul_le_mul hB (hC₀ heps hx) (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul hD (hL₀ hx) (abs_nonneg _) (by positivity)

/-- **Theorem 4.1 (Part 2, exact $1/\eta^2$ polynomial remainder form)**:
For each $n \in \mathbb{N}$ and $\lambda > 0$, there exists a remainder polynomial family
$R_\varepsilon \in \mathbb{R}[X]$ (uniformly bounded on every compact ball $|x| \le r$ for
$|\varepsilon| \le 1$) such that for all $\eta \neq 0$,
$\widetilde{U}_n(b; x) = L_n^{(2\lambda - 1)}(x) + \frac{1}{\eta^2} R_{1/\eta}(x)$. -/
theorem crrLaguerrePoly_expansion {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ∃ R : ℝ → ℝ[X],
      (∀ {eta : ℝ}, eta ≠ 0 →
        crrLaguerrePoly lam eta n =
          genLaguerre ℝ (2 * lam - 1) n + C (1 / eta ^ 2) * R (1 / eta)) ∧
      (∀ r : ℝ, 0 ≤ r → ∃ C : ℝ, 0 ≤ C ∧ ∀ {eps x : ℝ}, |eps| ≤ 1 → |x| ≤ r →
        |(R eps).eval x| ≤ C) := by
  refine ⟨fun eps ↦ crrLaguerreRemPoly lam eps n, fun {eta} heta ↦ ?_,
    fun r hr ↦ crrLaguerreRemPoly_uniform_bound lam n hr⟩
  rw [crrLaguerrePoly_eq_epsPoly hlam heta n, crrLaguerreEpsPoly_eq_main_add_rem,
    div_pow, one_pow]

/-- **Theorem 4.1 (Part 2, uniform compact-set bound)**:
For each $n \in \mathbb{N}$, $\lambda > 0$, and $r \ge 0$, there exists $C \ge 0$ such that for
all $|\eta| \ge 1$ and $|x| \le r$,
$\left|\widetilde{U}_n(b; x) - L_n^{(2\lambda - 1)}(x)\right| \le \frac{C}{\eta^2}$. -/
theorem crrLaguerreRescaled_uniform_bound {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {r : ℝ}
    (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {eta x : ℝ}, 1 ≤ |eta| → |x| ≤ r →
      |crrLaguerreRescaled lam eta n x - (genLaguerre ℝ (2 * lam - 1) n).eval x| ≤ C / eta ^ 2 := by
  obtain ⟨R, hExp, hBnd⟩ := crrLaguerrePoly_expansion hlam n
  obtain ⟨C, hC_nn, hC⟩ := hBnd r hr
  refine ⟨C, hC_nn, fun {eta x} heta hx ↦ ?_⟩
  have heta_pos : 0 < |eta| := by linarith
  have heta_ne : eta ≠ 0 := abs_pos.mp heta_pos
  have heps_le : |1 / eta| ≤ 1 := by
    rw [abs_div, abs_one, one_div]
    exact inv_le_one_of_one_le₀ heta
  have hev := congrArg (Polynomial.eval x) (hExp heta_ne)
  simp only [eval_crrLaguerrePoly, eval_add, eval_mul, eval_C] at hev
  rw [hev, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 1 / eta ^ 2),
    one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (hC heps_le hx) (sq_nonneg eta)

/-- **Theorem 4.1 (Part 2, `Filter.atTop` asymptotic form)**:
For each $n \in \mathbb{N}$ and $\lambda > 0$, $x \in \mathbb{R}$,
$\widetilde{U}_n(b; x) = L_n^{(2\lambda - 1)}(x) + O(1/\eta^2)$ as $\eta \to \infty$. -/
theorem crrLaguerreRescaled_isBigO {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (x : ℝ) :
    (fun eta : ℝ ↦ crrLaguerreRescaled lam eta n x - (genLaguerre ℝ (2 * lam - 1) n).eval x)
      =O[Filter.atTop] (fun eta : ℝ ↦ 1 / eta ^ 2) := by
  obtain ⟨C, _, hC⟩ := crrLaguerreRescaled_uniform_bound hlam n (r := |x|) (abs_nonneg x)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with eta heta
  have heta_abs : 1 ≤ |eta| := heta.trans (le_abs_self eta)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / eta ^ 2),
    mul_one_div]
  exact hC heta_abs le_rfl

end Theorem41

end Papers.arxiv_2212_02260

end
