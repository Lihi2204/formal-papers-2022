module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zikang Dong, Bin Wei, "A note on the large
   values of $|\zeta^{(\ell)}(1+{\rm i}t)|$", arXiv:2203.16086,
   https://arxiv.org/abs/2203.16086. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dirichlet Polynomial Approximation for Derivatives of the Riemann Zeta Function

This module defines the Dirichlet polynomial `zetaDirichletApprox` approximating
$(-1)^\ell \zeta^{(\ell)}(1 + \mathrm{i} t)$ and proves the uniform approximation bound
`iteratedDeriv_riemannZeta_one_add_I_mul_asymp` (`\ref{lm521}`) unconditionally under standard Lean
axioms via Euler--Maclaurin analytic continuation, the discrete Kusmin--Landau exponential sum
estimate, and Cauchy's derivative bound.

## Main declarations

- `Papers.arxiv_2203_16086.zetaDirichletApprox`,
  `Papers.arxiv_2203_16086.zetaDirichletApprox_def`,
  `Papers.arxiv_2203_16086.zetaDirichletApprox_zero_left`: the Dirichlet polynomial
  $\sum_{1 \le n \le N} (\log n)^\ell n^{-s}$ and its basic unfolding API.
- `Papers.arxiv_2203_16086.norm_neg_one_pow_mul_iteratedDeriv_riemannZeta_sub_sum_le_of_le_half`:
  uniform $O(1)$ approximation bound in the subcritical regime
  $\ell \le (\log T) / (2 \log_2 T)$.
- `Papers.arxiv_2203_16086.iteratedDeriv_riemannZeta_one_add_I_mul_asymp`: the uniform
  approximation $(-1)^\ell \zeta^{(\ell)}(1 + \mathrm{i} t) = \sum_{n \le T} (\log n)^\ell
  n^{-1 - \mathrm{i} t} + O((\log_2 T)^\ell)$ for $T \le t \le 2T$ and
  $\ell \le (\log T) / (\log_2 T)$ (`\ref{lm521}`).

## Source correspondence

- `main.tex`:
  - Lemma `\ref{lm521}` (lines 367–374):
    `Papers.arxiv_2203_16086.iteratedDeriv_riemannZeta_one_add_I_mul_asymp`.

## Formalization Notes

None.
-/

public section

open Complex Filter Finset MeasureTheory Set
open scoped BigOperators Topology Interval

namespace Papers.arxiv_2203_16086

/-! ### Dirichlet Polynomial Definition and Termwise Derivatives -/

section DirichletPoly

/-- The Dirichlet polynomial $\sum_{1 \le n \le N} (\log n)^\ell n^{-s}$ approximating
$(-1)^\ell \zeta^{(\ell)}(s)$. -/
@[expose] noncomputable def zetaDirichletApprox (N ℓ : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((Real.log (n : ℝ)) ^ ℓ : ℂ) / (n : ℂ) ^ s

/-- Definitional equality for `zetaDirichletApprox`. -/
lemma zetaDirichletApprox_def (N ℓ : ℕ) (s : ℂ) :
    zetaDirichletApprox N ℓ s =
      ∑ n ∈ Finset.Icc 1 N, ((Real.log (n : ℝ)) ^ ℓ : ℂ) / (n : ℂ) ^ s :=
  rfl

/-- At `N = 0`, `zetaDirichletApprox` vanishes. -/
@[simp, grind =]
lemma zetaDirichletApprox_zero_left (ℓ : ℕ) (s : ℂ) :
    zetaDirichletApprox 0 ℓ s = 0 := by
  simp [zetaDirichletApprox_def]

private lemma cpow_neg_natCast_eq_exp {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (n : ℂ) ^ (-z) = Complex.exp ((-(Real.log (n : ℝ) : ℂ)) * z) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n)]
  ring_nf

private lemma iteratedDeriv_exp_const_mul (c : ℂ) :
    ∀ (ℓ : ℕ) (z : ℂ),
      iteratedDeriv ℓ (fun w : ℂ ↦ Complex.exp (c * w)) z = c ^ ℓ * Complex.exp (c * z)
  | 0, z => by simp
  | ℓ + 1, z => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv ℓ (fun w : ℂ ↦ Complex.exp (c * w)) =
        fun w : ℂ ↦ c ^ ℓ * Complex.exp (c * w) :=
      funext (iteratedDeriv_exp_const_mul c ℓ)
    have hd : HasDerivAt (fun w : ℂ ↦ c ^ ℓ * Complex.exp (c * w))
        (c ^ ℓ * (Complex.exp (c * z) * c)) z := by
      simpa using (((Complex.hasDerivAt_exp (c * z)).comp z
        ((hasDerivAt_id z).const_mul c)).const_mul (c ^ ℓ))
    rw [hfun, hd.deriv, pow_succ']
    ring

private lemma iteratedDeriv_natCast_cpow_neg {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) (s : ℂ) :
    iteratedDeriv ℓ (fun z : ℂ ↦ (n : ℂ) ^ (-z)) s =
      (-1 : ℂ) ^ ℓ * ((Real.log (n : ℝ)) ^ ℓ : ℂ) / (n : ℂ) ^ s := by
  have hfun : (fun z : ℂ ↦ (n : ℂ) ^ (-z)) =
      fun z : ℂ ↦ Complex.exp ((-(Real.log (n : ℝ) : ℂ)) * z) :=
    funext (cpow_neg_natCast_eq_exp hn)
  rw [hfun, iteratedDeriv_exp_const_mul, ← cpow_neg_natCast_eq_exp hn,
    Complex.cpow_neg, div_eq_mul_inv, neg_pow]

private lemma iteratedDeriv_sum_natCast_cpow_neg (M ℓ : ℕ) (s : ℂ) :
    iteratedDeriv ℓ (fun z : ℂ ↦ ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-z)) s =
      (-1 : ℂ) ^ ℓ * zetaDirichletApprox M ℓ s := by
  have hd : ∀ n ∈ Finset.Icc 1 M, ContDiffAt ℂ ℓ (fun z : ℂ ↦ (n : ℂ) ^ (-z)) s := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hfun : (fun z : ℂ ↦ (n : ℂ) ^ (-z)) =
        fun z : ℂ ↦ Complex.exp ((-(Real.log (n : ℝ) : ℂ)) * z) :=
      funext (cpow_neg_natCast_eq_exp hn.1)
    rw [hfun]
    fun_prop
  rw [iteratedDeriv_fun_sum hd, zetaDirichletApprox_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  simpa only [Complex.ofReal_pow, mul_div_assoc] using iteratedDeriv_natCast_cpow_neg hn.1 ℓ s

end DirichletPoly

/-! ### Abel Summation, Dyadic Kusmin--Landau Tail, and Cauchy Estimates -/

section AbelKusminLandau

private lemma factorial_le_pow_self : ∀ n : ℕ, n.factorial ≤ n ^ n
  | 0 => by simp
  | k + 1 => by
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (k + 1)
      ((factorial_le_pow_self k).trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

private lemma sum_Ioc_abel_eq (M : ℕ) (a : ℕ → ℝ) (b : ℕ → ℂ) :
    ∀ d : ℕ, 1 ≤ d →
      (∑ n ∈ Finset.Ioc M (M + d), (a n : ℂ) * b n) =
        (a (M + d) : ℂ) * (∑ n ∈ Finset.Ioc M (M + d), b n) +
          ∑ n ∈ Finset.Ico (M + 1) (M + d),
            ((a n - a (n + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ioc M n, b j)
  | 0, hd => by omega
  | 1, _ => by
    have hIoc : Finset.Ioc M (M + 1) = {M + 1} := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    have hIco : Finset.Ico (M + 1) (M + 1) = ∅ := Finset.Ico_self _
    rw [hIco]
    simp [hIoc]
  | k + 2, _ => by
    have ih := sum_Ioc_abel_eq M a b (k + 1) (by omega)
    have hIoc_ins : Finset.Ioc M (M + (k + 2)) =
        insert (M + k + 2) (Finset.Ioc M (M + (k + 1))) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hIoc_notMem : M + k + 2 ∉ Finset.Ioc M (M + (k + 1)) := by
      simp only [Finset.mem_Ioc]
      omega
    have hIco_ins : Finset.Ico (M + 1) (M + (k + 2)) =
        insert (M + k + 1) (Finset.Ico (M + 1) (M + (k + 1))) := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hIco_notMem : M + k + 1 ∉ Finset.Ico (M + 1) (M + (k + 1)) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hIoc_ins, Finset.sum_insert hIoc_notMem, Finset.sum_insert hIoc_notMem,
      hIco_ins, Finset.sum_insert hIco_notMem, ih]
    simp only [show M + k + 2 = M + (k + 1) + 1 by omega,
      show M + (k + 2) = M + (k + 1) + 1 by omega,
      show M + k + 1 = M + (k + 1) by omega]
    push_cast
    ring

private lemma abel_coeff_sum_eq (M : ℕ) (a : ℕ → ℝ) :
    ∀ d : ℕ, 1 ≤ d →
      a (M + d) + ∑ n ∈ Finset.Ico (M + 1) (M + d), (a n - a (n + 1)) = a (M + 1)
  | 0, hd => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := abel_coeff_sum_eq M a (k + 1) (by omega)
    have hIco_ins : Finset.Ico (M + 1) (M + (k + 2)) =
        insert (M + k + 1) (Finset.Ico (M + 1) (M + (k + 1))) := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hIco_notMem : M + k + 1 ∉ Finset.Ico (M + 1) (M + (k + 1)) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hIco_ins, Finset.sum_insert hIco_notMem]
    simp only [show M + k + 1 = M + (k + 1) by omega,
      show M + (k + 2) = M + (k + 1) + 1 by omega] at ih ⊢
    linarith

private lemma sum_Ioc_abel_norm_le {M M' : ℕ} {a : ℕ → ℝ} {b : ℕ → ℂ} {B : ℝ}
    (hB : 0 ≤ B)
    (ha_nn : ∀ n, 0 ≤ a n)
    (ha_anti : ∀ n ∈ Finset.Ico (M + 1) M', a (n + 1) ≤ a n)
    (hS : ∀ k ∈ Finset.Icc M M', ‖∑ n ∈ Finset.Ioc M k, b n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc M M', (a n : ℂ) * b n‖ ≤ a (M + 1) * B := by
  by_cases hMM' : M' ≤ M
  · have hEmpty : Finset.Ioc M M' = ∅ := by
      ext n
      simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and, not_le]
      intro hn
      omega
    rw [hEmpty, Finset.sum_empty, norm_zero]
    exact mul_nonneg (ha_nn (M + 1)) hB
  · push Not at hMM'
    obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_lt hMM'
    have hM'_eq : M' = M + (d + 1) := by omega
    subst hM'_eq
    have heq := sum_Ioc_abel_eq M a b (d + 1) (by omega)
    have hcoef := abel_coeff_sum_eq M a (d + 1) (by omega)
    rw [heq]
    calc ‖(a (M + (d + 1)) : ℂ) * (∑ n ∈ Finset.Ioc M (M + (d + 1)), b n) +
            ∑ n ∈ Finset.Ico (M + 1) (M + (d + 1)),
              ((a n - a (n + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ioc M n, b j)‖
        ≤ ‖(a (M + (d + 1)) : ℂ) * (∑ n ∈ Finset.Ioc M (M + (d + 1)), b n)‖ +
            ‖∑ n ∈ Finset.Ico (M + 1) (M + (d + 1)),
              ((a n - a (n + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ioc M n, b j)‖ :=
          norm_add_le _ _
      _ ≤ a (M + (d + 1)) * B +
            ∑ n ∈ Finset.Ico (M + 1) (M + (d + 1)), (a n - a (n + 1)) * B := by
          gcongr
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn _)]
            exact mul_le_mul_of_nonneg_left
              (hS _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) (ha_nn _)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
            have hdiff_nn : 0 ≤ a n - a (n + 1) := sub_nonneg.mpr (ha_anti n hn)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
            rw [Finset.mem_Ico] at hn
            exact mul_le_mul_of_nonneg_left
              (hS n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hdiff_nn
      _ = (a (M + (d + 1)) + ∑ n ∈ Finset.Ico (M + 1) (M + (d + 1)), (a n - a (n + 1))) * B := by
          rw [← Finset.sum_mul]
          ring
      _ = a (M + 1) * B := by rw [hcoef]

private lemma natCast_cpow_neg_eq_rpow_mul_stdExp {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (n : ℂ) ^ (-z) =
      (((n : ℝ) ^ (-z.re) : ℝ) : ℂ) *
        CircleMethod.stdExp (-(z.im / (2 * Real.pi)) * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [cpow_neg_natCast_eq_exp hn, CircleMethod.stdExp_def,
    Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hleft : -(Real.log (n : ℝ) : ℂ) * z =
      -(Real.log (n : ℝ) : ℂ) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
    rw [Complex.re_add_im z]
  rw [hleft]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [Real.pi_ne_zero]
  ring

private lemma log_one_add_div_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ≤ Real.log (((n : ℝ) + 1) / (n : ℝ)) ∧
      Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hup : Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    have heq : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    linarith
  have hlo : 1 / ((n : ℝ) + 1) ≤ Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
    have hinv : Real.log ((n : ℝ) / ((n : ℝ) + 1)) = -Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
      rw [Real.log_div hn_pos.ne' hn1_pos.ne', Real.log_div hn1_pos.ne' hn_pos.ne']
      ring
    have heq : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
      field_simp [hn1_pos.ne']
      ring
    linarith
  exact ⟨hlo, hup⟩

private lemma norm_sum_Ioc_cpow_neg_le_of_dyadic {M M' : ℕ} {T : ℝ} {z : ℂ}
    (hT : 100 ≤ T) (hMT : T < (M : ℝ) + 1) (hM' : M' ≤ 2 * M)
    (hz_re : 0 ≤ z.re) (hz_im_lo : T / 2 ≤ z.im) (hz_im_hi : z.im ≤ 3 * T) :
    ‖∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-z)‖ ≤ (M : ℝ) ^ (-z.re) * (42 * (M : ℝ) / T) := by
  have hT_pos : 0 < T := by linarith
  have hM1 : 1 ≤ M := by
    have hM_gt : (99 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (M : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hM_half : T / 2 ≤ (M : ℝ) := by linarith
  let φ : ℕ → ℝ := fun n ↦ -(z.im / (2 * Real.pi)) * Real.log (n : ℝ)
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-z.re)
  have heq : (∑ n ∈ Finset.Ioc M M', (n : ℂ) ^ (-z)) =
      ∑ n ∈ Finset.Ioc M M', (a n : ℂ) * CircleMethod.stdExp (φ n) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Ioc] at hn
    exact natCast_cpow_neg_eq_rpow_mul_stdExp (by omega) z
  have hS : ∀ k ∈ Finset.Icc M M',
      ‖∑ n ∈ Finset.Ioc M k, CircleMethod.stdExp (φ n)‖ ≤ 42 * (M : ℝ) / T := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    let θ : ℝ := T / (40 * (M : ℝ))
    have hθ0 : 0 < θ := by positivity
    have hθ_half : θ ≤ 1 / 2 := by
      dsimp only [θ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hdiff_eq : ∀ n : ℕ, 1 ≤ n →
        φ (n + 1) - φ n = -(z.im / (2 * Real.pi)) * Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      dsimp only [φ]
      rw [Nat.cast_add, Nat.cast_one, ← mul_sub, ← Real.log_div (by positivity) hn_pos.ne']
    have hrange : ∀ n ∈ Finset.Ico (M + 1) k,
        ((-1 : ℤ) : ℝ) + θ ≤ φ (n + 1) - φ n ∧
          φ (n + 1) - φ n ≤ ((-1 : ℤ) : ℝ) + 1 - θ := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hn_gt_T : T < (n : ℝ) := by
        have hMn : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
        linarith
      have hn1_le : (n : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * M)
      obtain ⟨hlog_lo, hlog_hi⟩ := log_one_add_div_bounds hn1
      have hzim_nn : 0 ≤ z.im / (2 * Real.pi) := div_nonneg (by linarith) (by positivity)
      have hneg_lo : z.im / (2 * Real.pi) * Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / 2 := by
        have h1 : z.im / (2 * Real.pi) ≤ (3 * T) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hz_im_hi (by positivity)
        have h2 : (3 * T) / (2 * Real.pi) * (1 / (n : ℝ)) ≤ 1 / 2 := by
          have hpi3 : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
          have hT_le_n : T ≤ (n : ℝ) := hn_gt_T.le
          calc (3 * T) / (2 * Real.pi) * (1 / (n : ℝ))
              ≤ (3 * (n : ℝ)) / (2 * 3) * (1 / (n : ℝ)) := by gcongr
            _ = 1 / 2 := by field_simp [hn_pos.ne']
        calc z.im / (2 * Real.pi) * Real.log (((n : ℝ) + 1) / (n : ℝ))
            ≤ (3 * T) / (2 * Real.pi) * (1 / (n : ℝ)) :=
              mul_le_mul h1 hlog_hi (Real.log_nonneg ((one_le_div hn_pos).mpr (by linarith)))
                (by positivity)
          _ ≤ 1 / 2 := h2
      have hneg_hi : θ ≤ z.im / (2 * Real.pi) * Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
        have h1 : (T / 2) / (2 * Real.pi) ≤ z.im / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hz_im_lo (by positivity)
        have h2 : θ ≤ (T / 2) / (2 * Real.pi) * (1 / ((n : ℝ) + 1)) := by
          have hpi_le : Real.pi ≤ 4 := Real.pi_lt_four.le
          calc θ = T / (40 * (M : ℝ)) := rfl
            _ ≤ T / (4 * Real.pi * (2 * (M : ℝ))) := by
                refine div_le_div_of_nonneg_left hT_pos.le (by positivity) ?_
                nlinarith
            _ ≤ (T / 2) / (2 * Real.pi) * (1 / ((n : ℝ) + 1)) := by
                rw [show (T / 2) / (2 * Real.pi) * (1 / ((n : ℝ) + 1)) =
                    T / (4 * Real.pi * ((n : ℝ) + 1)) by
                  field_simp [Real.pi_ne_zero, (by positivity : (n : ℝ) + 1 ≠ 0)]; ring]
                refine div_le_div_of_nonneg_left hT_pos.le (by positivity) ?_
                nlinarith [Real.pi_pos]
        calc θ ≤ (T / 2) / (2 * Real.pi) * (1 / ((n : ℝ) + 1)) := h2
          _ ≤ z.im / (2 * Real.pi) * Real.log (((n : ℝ) + 1) / (n : ℝ)) :=
              mul_le_mul h1 hlog_lo (by positivity) (by positivity)
      rw [hdiff_eq n hn1]
      simp only [Int.cast_neg, Int.cast_one]
      constructor <;> linarith
    have hmono : ∀ n₁ ∈ Finset.Ico (M + 1) k, ∀ n₂ ∈ Finset.Ico (M + 1) k,
        n₁ ≤ n₂ → φ (n₁ + 1) - φ n₁ ≤ φ (n₂ + 1) - φ n₂ := by
      intro n₁ hn₁ n₂ hn₂ h12
      rw [Finset.mem_Ico] at hn₁ hn₂
      have hn1_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn2_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hdiff_eq n₁ (by omega), hdiff_eq n₂ (by omega)]
      have hdiv_le : ((n₂ : ℝ) + 1) / (n₂ : ℝ) ≤ ((n₁ : ℝ) + 1) / (n₁ : ℝ) := by
        rw [add_div, div_self hn2_pos.ne', add_div, div_self hn1_pos.ne']
        gcongr
      have hlog_le : Real.log (((n₂ : ℝ) + 1) / (n₂ : ℝ)) ≤
          Real.log (((n₁ : ℝ) + 1) / (n₁ : ℝ)) :=
        Real.log_le_log (by positivity) hdiv_le
      have hzim_nn : 0 ≤ z.im / (2 * Real.pi) := div_nonneg (by linarith) (by positivity)
      linarith [mul_le_mul_of_nonneg_left hlog_le hzim_nn]
    have hkl := CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := (-1 : ℤ))
      hθ0 hθ_half hrange (Or.inl hmono)
    have h1_le : 1 ≤ 2 * (M : ℝ) / T := (one_le_div hT_pos).mpr (by linarith)
    have hinv_θ : 1 / θ = 40 * (M : ℝ) / T := by
      dsimp only [θ]
      field_simp [hT_pos.ne', hM_pos.ne']
    rw [hinv_θ] at hkl
    calc ‖∑ n ∈ Finset.Ioc M k, CircleMethod.stdExp (φ n)‖
        ≤ 1 + 40 * (M : ℝ) / T := hkl
      _ ≤ 2 * (M : ℝ) / T + 40 * (M : ℝ) / T := add_le_add h1_le le_rfl
      _ = 42 * (M : ℝ) / T := by ring
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  have ha_anti : ∀ n ∈ Finset.Ico (M + 1) M', a (n + 1) ≤ a n := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Real.rpow_le_rpow_of_nonpos hn_pos (by push_cast; linarith) (by linarith)
  have habel := sum_Ioc_abel_norm_le (by positivity) ha_nn ha_anti hS
  have haM1 : a (M + 1) ≤ (M : ℝ) ^ (-z.re) :=
    Real.rpow_le_rpow_of_nonpos hM_pos (by push_cast; linarith) (by linarith)
  rw [heq]
  exact habel.trans (mul_le_mul_of_nonneg_right haM1 (by positivity))

private lemma sum_Ioc_dyadic_split (N N₁ : ℕ) (hNN1 : N ≤ N₁) (f : ℕ → ℂ) :
    ∀ K : ℕ,
      ∑ n ∈ Finset.Ioc N (min (2 ^ K * N) N₁), f n =
        ∑ j ∈ Finset.range K,
          ∑ n ∈ Finset.Ioc (min (2 ^ j * N) N₁) (min (2 ^ (j + 1) * N) N₁), f n
  | 0 => by
    have hmin : min (2 ^ 0 * N) N₁ = N := by simpa using hNN1
    rw [hmin]
    simp
  | K + 1 => by
    have ih := sum_Ioc_dyadic_split N N₁ hNN1 f K
    have hle1 : N ≤ min (2 ^ K * N) N₁ := by
      refine le_min ?_ hNN1
      exact Nat.le_mul_of_pos_left N (pow_pos (by norm_num) K)
    have hle2 : min (2 ^ K * N) N₁ ≤ min (2 ^ (K + 1) * N) N₁ := by
      refine min_le_min ?_ le_rfl
      have hpow : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)
      exact Nat.mul_le_mul_right N hpow
    have hsplit : Finset.Ioc N (min (2 ^ (K + 1) * N) N₁) =
        Finset.Ioc N (min (2 ^ K * N) N₁) ∪
          Finset.Ioc (min (2 ^ K * N) N₁) (min (2 ^ (K + 1) * N) N₁) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ioc N (min (2 ^ K * N) N₁))
        (Finset.Ioc (min (2 ^ K * N) N₁) (min (2 ^ (K + 1) * N) N₁)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Ioc] at hn1 hn2
      omega
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ]

private lemma norm_riemannZeta_sub_sum_le_of_near_one {T δ : ℝ} {z : ℂ}
    (hT : 100 ≤ T) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 4)
    (hz_re_lo : 1 - δ ≤ z.re) (hz_re_hi : z.re ≤ 1 + δ)
    (hz_im_lo : T / 2 ≤ z.im) (hz_im_hi : z.im ≤ 3 * T) :
    ‖riemannZeta z - ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, (n : ℂ) ^ (-z)‖ ≤
      300 * Real.log T * T ^ (3 * δ) / T := by
  have hT_pos : 0 < T := by linarith
  have hT_ge1 : 1 ≤ T := by linarith
  have hlogT_ge3 : 3 ≤ Real.log T := by
    have he3 : Real.exp 3 < 100 := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have he3_eq : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one]
      have hpow3 : (Real.exp 1) ^ 3 < 27 := by
        calc (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 := pow_lt_pow_left₀ h3 (Real.exp_pos 1).le (by norm_num)
          _ = 27 := by norm_num
      rw [he3_eq]
      linarith
    exact (Real.le_log_iff_exp_le hT_pos).mpr (he3.le.trans hT)
  have hlogT_pos : 0 < Real.log T := by linarith
  let N : ℕ := ⌊T⌋₊
  let N₁ : ℕ := ⌊T ^ 3⌋₊
  have hN_ge1 : 1 ≤ N := Nat.floor_pos.mpr hT_ge1
  have hT3_le : T ≤ T ^ 3 := by
    have hT2 : T ≤ T * T := by nlinarith
    nlinarith
  have hNN1 : N ≤ N₁ := Nat.floor_mono hT3_le
  have hN1_ge1 : 1 ≤ N₁ := hN_ge1.trans hNN1
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN1_ge1
  have hN1_le : (N₁ : ℝ) ≤ T ^ 3 := Nat.floor_le (by positivity)
  have hN1_ge_half : T ^ 3 / 2 ≤ (N₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (T ^ 3)
    have hT3_big : 2 ≤ T ^ 3 := by nlinarith
    linarith
  have hsplit_sum :
      (∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-z)) =
        (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) + ∑ n ∈ Finset.Ioc N N₁, (n : ℂ) ^ (-z) := by
    have hunion : Finset.Icc 1 N₁ = Finset.Icc 1 N ∪ Finset.Ioc N N₁ := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Ioc N N₁) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn1 hn2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hz_re_pos : 0 < z.re := by linarith
  have hz_im_ne : z.im ≠ 0 := by linarith
  have hEM_raw := RiemannZeta.norm_riemannZeta_sub_sum_le hN1_ge1 hz_re_pos hz_im_ne
  have hN1_ge1R : (1 : ℝ) ≤ (N₁ : ℝ) := Nat.one_le_cast.mpr hN1_ge1
  have hT3_rpow : (T ^ 3) ^ δ = T ^ (3 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le, Nat.cast_ofNat]
  have hEM_term1 : (N₁ : ℝ) ^ (1 - z.re) / |z.im| ≤ 2 * T ^ (3 * δ) / T := by
    have hpow1 : (N₁ : ℝ) ^ (1 - z.re) ≤ (N₁ : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hN1_ge1R (by linarith)
    have hpow2 : (N₁ : ℝ) ^ δ ≤ (T ^ 3) ^ δ := Real.rpow_le_rpow hN1_pos.le hN1_le hδ0
    have him : T / 2 ≤ |z.im| := by rwa [abs_of_pos (by linarith)]
    calc (N₁ : ℝ) ^ (1 - z.re) / |z.im|
        ≤ T ^ (3 * δ) / (T / 2) :=
          div_le_div₀ (by positivity) (hpow1.trans (hpow2.trans_eq hT3_rpow)) (by positivity) him
      _ = 2 * T ^ (3 * δ) / T := by ring
  have hEM_term2 : ‖z‖ / z.re * (N₁ : ℝ) ^ (-z.re) ≤ T ^ (3 * δ) / T := by
    have hz_norm : ‖z‖ ≤ 4 * T := by
      have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos hz_re_pos, abs_of_pos (by linarith)] at h1
      linarith
    have hre_ge : (1 / 2 : ℝ) ≤ z.re := by linarith
    have hz_div : ‖z‖ / z.re ≤ 8 * T := by
      calc ‖z‖ / z.re ≤ (4 * T) / (1 / 2) :=
            div_le_div₀ (by positivity) hz_norm (by norm_num) hre_ge
        _ = 8 * T := by ring
    have hN1_neg : (N₁ : ℝ) ^ (-z.re) ≤ 2 * T ^ (3 * δ) / T ^ 3 := by
      have h1 : (N₁ : ℝ) ^ (-z.re) ≤ (N₁ : ℝ) ^ (δ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hN1_ge1R (by linarith)
      have h2 : (N₁ : ℝ) ^ (δ - 1) ≤ (T ^ 3 / 2) ^ (δ - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hN1_ge_half (by linarith)
      have hsplit_half : (T ^ 3 / 2) ^ (δ - 1) =
          (2 : ℝ) ^ (1 - δ) * (T ^ 3) ^ (δ - 1) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub, mul_comm]
      have h2_le : (2 : ℝ) ^ (1 - δ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
      have hT3_neg : (T ^ 3) ^ (δ - 1) = T ^ (3 * δ) / T ^ 3 := by
        rw [← Real.rpow_natCast T 3, ← Real.rpow_mul hT_pos.le, Nat.cast_ofNat,
          show 3 * (δ - 1) = 3 * δ - 3 by ring, Real.rpow_sub hT_pos,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc (N₁ : ℝ) ^ (-z.re) ≤ (T ^ 3 / 2) ^ (δ - 1) := h1.trans h2
        _ = (2 : ℝ) ^ (1 - δ) * (T ^ 3) ^ (δ - 1) := hsplit_half
        _ ≤ 2 * (T ^ (3 * δ) / T ^ 3) := by rw [← hT3_neg]; gcongr
        _ = 2 * T ^ (3 * δ) / T ^ 3 := by ring
    calc ‖z‖ / z.re * (N₁ : ℝ) ^ (-z.re)
        ≤ (8 * T) * (2 * T ^ (3 * δ) / T ^ 3) := by gcongr
      _ = (16 / T) * (T ^ (3 * δ) / T) := by field_simp [hT_pos.ne']; ring
      _ ≤ 1 * (T ^ (3 * δ) / T) := by gcongr; exact (div_le_one hT_pos).mpr (by linarith)
      _ = T ^ (3 * δ) / T := one_mul _
  have hEM_bound : ‖riemannZeta z - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-z)‖ ≤
      3 * T ^ (3 * δ) / T :=
    (hEM_raw.trans (add_le_add hEM_term1 hEM_term2)).trans_eq (by ring)
  let K : ℕ := 3 * (⌊2 * Real.log T⌋₊ + 1)
  have hN1_le_2K : N₁ ≤ 2 ^ K * N := by
    have hexp2_lt8 : Real.exp 2 < 8 := by
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have he1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      rw [he2]
      nlinarith [Real.exp_pos 1]
    have hT4_lt : T ^ 4 < ((2 ^ K : ℕ) : ℝ) := by
      have hfloor_lt : 2 * Real.log T < ((⌊2 * Real.log T⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one _
      have h4_eq : T ^ 4 = Real.exp (4 * Real.log T) := by
        rw [← Real.rpow_natCast T 4, Real.rpow_def_of_pos hT_pos]
        congr 1; norm_num; ring
      have hexp_lt : Real.exp (4 * Real.log T) <
          (Real.exp 2) ^ (⌊2 * Real.log T⌋₊ + 1) := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_lt_exp.mpr (by linarith)
      have hpow_lt : (Real.exp 2) ^ (⌊2 * Real.log T⌋₊ + 1) <
          (8 : ℝ) ^ (⌊2 * Real.log T⌋₊ + 1) :=
        pow_lt_pow_left₀ hexp2_lt8 (Real.exp_pos 2).le (Nat.succ_ne_zero _)
      have h2K_eq : ((2 ^ K : ℕ) : ℝ) = (8 : ℝ) ^ (⌊2 * Real.log T⌋₊ + 1) := by
        dsimp only [K]
        push_cast
        rw [pow_mul]
        norm_num
      linarith
    have hN1_lt : (N₁ : ℝ) < ((2 ^ K * N : ℕ) : ℝ) := by
      have h1 : (N₁ : ℝ) ≤ T ^ 4 := hN1_le.trans (by nlinarith)
      have h2 : ((2 ^ K : ℕ) : ℝ) ≤ ((2 ^ K * N : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right (2 ^ K) hN_ge1
      linarith
    exact_mod_cast hN1_lt.le
  have hdyad_split := sum_Ioc_dyadic_split N N₁ hNN1 (fun n ↦ (n : ℂ) ^ (-z)) K
  rw [min_eq_right hN1_le_2K] at hdyad_split
  have hdyad_block : ∀ j ∈ Finset.range K,
      ‖∑ n ∈ Finset.Ioc (min (2 ^ j * N) N₁) (min (2 ^ (j + 1) * N) N₁), (n : ℂ) ^ (-z)‖ ≤
        42 * T ^ (3 * δ) / T := by
    intro j _
    set A : ℕ := min (2 ^ j * N) N₁
    set B : ℕ := min (2 ^ (j + 1) * N) N₁
    by_cases hAB : B ≤ A
    · have hEmpty : Finset.Ioc A B = ∅ := by
        ext n
        simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and, not_le]
        intro hn; omega
      rw [hEmpty, Finset.sum_empty, norm_zero]
      positivity
    · push Not at hAB
      have hA_eq : A = 2 ^ j * N := by
        have h1 : A < N₁ := hAB.trans_le (min_le_right _ _)
        by_contra hne
        exact h1.ne (le_antisymm (min_le_right _ _) (by omega))
      have hB_le_2A : B ≤ 2 * A := by
        calc B ≤ 2 ^ (j + 1) * N := min_le_left _ _
          _ = 2 * (2 ^ j * N) := by ring
          _ = 2 * A := by rw [hA_eq]
      have hA_ge_N : N ≤ A := by
        rw [hA_eq]
        exact Nat.le_mul_of_pos_left N (pow_pos (by norm_num) j)
      have hAT : T < (A : ℝ) + 1 := by
        have hNT : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
        have hNA : (N : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hA_ge_N
        linarith
      have hdy := norm_sum_Ioc_cpow_neg_le_of_dyadic hT hAT hB_le_2A hz_re_pos.le hz_im_lo hz_im_hi
      have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := Nat.one_le_cast.mpr (hN_ge1.trans hA_ge_N)
      have hA_le_T3 : (A : ℝ) ≤ T ^ 3 := (Nat.cast_le.mpr (min_le_right _ _)).trans hN1_le
      have hA_pow : (A : ℝ) ^ (-z.re) * (A : ℝ) ≤ T ^ (3 * δ) := by
        have hmul : (A : ℝ) ^ (-z.re) * (A : ℝ) = (A : ℝ) ^ (1 - z.re) := by
          conv_lhs => rhs; rw [← Real.rpow_one (A : ℝ)]
          rw [← Real.rpow_add (by linarith)]
          congr 1; ring
        rw [hmul]
        calc (A : ℝ) ^ (1 - z.re) ≤ (A : ℝ) ^ δ :=
              Real.rpow_le_rpow_of_exponent_le hA_ge1 (by linarith)
          _ ≤ (T ^ 3) ^ δ := Real.rpow_le_rpow (by positivity) hA_le_T3 hδ0
          _ = T ^ (3 * δ) := hT3_rpow
      calc ‖∑ n ∈ Finset.Ioc A B, (n : ℂ) ^ (-z)‖
          ≤ (A : ℝ) ^ (-z.re) * (42 * (A : ℝ) / T) := hdy
        _ = 42 * ((A : ℝ) ^ (-z.re) * (A : ℝ)) / T := by ring
        _ ≤ 42 * T ^ (3 * δ) / T := by gcongr
  have hK_le : (K : ℝ) ≤ 7 * Real.log T := by
    have hfl : (⌊2 * Real.log T⌋₊ : ℝ) ≤ 2 * Real.log T := Nat.floor_le (by positivity)
    have hK_cast : (K : ℝ) = 3 * ((⌊2 * Real.log T⌋₊ : ℝ) + 1) := by
      dsimp only [K]; push_cast; ring
    linarith
  have hdyad_bound : ‖∑ n ∈ Finset.Ioc N N₁, (n : ℂ) ^ (-z)‖ ≤
      294 * Real.log T * T ^ (3 * δ) / T := by
    rw [hdyad_split]
    calc ‖∑ j ∈ Finset.range K,
            ∑ n ∈ Finset.Ioc (min (2 ^ j * N) N₁) (min (2 ^ (j + 1) * N) N₁), (n : ℂ) ^ (-z)‖
        ≤ ∑ j ∈ Finset.range K,
            ‖∑ n ∈ Finset.Ioc (min (2 ^ j * N) N₁) (min (2 ^ (j + 1) * N) N₁), (n : ℂ) ^ (-z)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range K, (42 * T ^ (3 * δ) / T) := Finset.sum_le_sum hdyad_block
      _ = (K : ℝ) * (42 * T ^ (3 * δ) / T) := by simp [nsmul_eq_mul]
      _ ≤ (7 * Real.log T) * (42 * T ^ (3 * δ) / T) := by gcongr
      _ = 294 * Real.log T * T ^ (3 * δ) / T := by ring
  have hdiff_split : riemannZeta z - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z) =
      (riemannZeta z - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-z)) +
        ∑ n ∈ Finset.Ioc N N₁, (n : ℂ) ^ (-z) := by
    rw [hsplit_sum]; ring
  calc ‖riemannZeta z - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)‖
      ≤ ‖riemannZeta z - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-z)‖ +
          ‖∑ n ∈ Finset.Ioc N N₁, (n : ℂ) ^ (-z)‖ := hdiff_split ▸ norm_add_le _ _
    _ ≤ 3 * T ^ (3 * δ) / T + 294 * Real.log T * T ^ (3 * δ) / T := add_le_add hEM_bound hdyad_bound
    _ ≤ 3 * Real.log T * T ^ (3 * δ) / T + 294 * Real.log T * T ^ (3 * δ) / T := by
        gcongr; linarith
    _ = 297 * (Real.log T * T ^ (3 * δ) / T) := by ring
    _ ≤ 300 * (Real.log T * T ^ (3 * δ) / T) := by
        have hnn : 0 ≤ Real.log T * T ^ (3 * δ) / T := by positivity
        gcongr
        norm_num
    _ = 300 * Real.log T * T ^ (3 * δ) / T := by ring

private lemma zeta_tail_large_T_bounds {T : ℝ} (hT : Real.exp (Real.exp 60) ≤ T) :
    100 ≤ T ∧ 10000 ≤ Real.log T ∧ 60 ≤ Real.log (Real.log T) ∧
      2 * (Real.log (Real.log T)) ^ 2 ≤ Real.log T ∧
      Real.exp 4 ≤ Real.log (Real.log T) ∧
      300 * Real.log T ≤ T ^ (1 / 4 : ℝ) := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL_ge_exp60 : Real.exp 60 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT
  have hL_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 60) hL_ge_exp60
  have hL2_ge60 : 60 ≤ Real.log (Real.log T) := (Real.le_log_iff_exp_le hL_pos).mpr hL_ge_exp60
  have he10_ge : (20000 : ℝ) ≤ Real.exp 10 := by
    have h1 : (2.71 : ℝ) ^ (10 : ℕ) ≤ Real.exp 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10
    norm_num at h1
    linarith
  have he60_ge : Real.exp 10 ≤ Real.exp 60 := Real.exp_le_exp.mpr (by norm_num)
  have hL_ge10000 : 10000 ≤ Real.log T := by linarith
  have hT_ge100 : 100 ≤ T := by
    have h := Real.add_one_le_exp (Real.log T)
    rw [Real.exp_log hT_pos] at h
    linarith
  set L : ℝ := Real.log T
  set u : ℝ := Real.sqrt (Real.sqrt L)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL_pos)
  have hu2 : u ^ 2 = Real.sqrt L := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = L := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = L := by rw [hu2, Real.sq_sqrt hL_pos.le]
  have hL2_le_4u : Real.log L ≤ 4 * u := by
    have hlog_u : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    have hLeq : Real.log L = 4 * Real.log u := by
      rw [← hu4, Real.log_pow]; norm_num
    linarith
  have hL2_sq : 2 * (Real.log L) ^ 2 ≤ L := by
    have hsq1 : (Real.log L) ^ 2 ≤ (4 * u) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hL2_le_4u 2
    have h32 : 32 ≤ Real.sqrt L := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc 2 * (Real.log L) ^ 2 ≤ 2 * (4 * u) ^ 2 := by gcongr
      _ = 32 * Real.sqrt L := by rw [show (4 * u) ^ 2 = 16 * u ^ 2 by ring, hu2]; ring
      _ ≤ Real.sqrt L * Real.sqrt L := by gcongr
      _ = L := Real.mul_self_sqrt hL_pos.le
  have hexp4_le : Real.exp 4 ≤ Real.log L := by
    have he4_eq : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one]
    have he1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have h4 : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    norm_num at h4
    linarith
  have h300_le : 300 * L ≤ T ^ (1 / 4 : ℝ) := by
    have hpow := Real.pow_div_factorial_le_exp (L / 4) (by linarith) 2
    have hfact2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfact2] at hpow
    have h300 : 300 * L ≤ (L / 4) ^ 2 / 2 := by nlinarith
    have hexp_eq : Real.exp (L / 4) = T ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hT_pos]; congr 1; ring
    linarith
  exact ⟨hT_ge100, hL_ge10000, hL2_ge60, hL2_sq, hexp4_le, h300_le⟩

private lemma norm_zeta_sub_dirichletApprox_cauchy_bound {T : ℝ}
    (hT : Real.exp (Real.exp 60) ≤ T) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓ_hi : (ℓ : ℝ) ≤ Real.log T / Real.log (Real.log T)) {t : ℝ} (ht : t ∈ Set.Icc T (2 * T)) :
    ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I) -
        zetaDirichletApprox ⌊T⌋₊ ℓ (1 + (t : ℂ) * Complex.I)‖ ≤
      300 * Real.log T * Real.exp (3 * (ℓ : ℝ)) * (Real.log T) ^ ℓ / T := by
  obtain ⟨hT_100, hL_10000, hL2_60, _, _, _⟩ := zeta_tail_large_T_bounds hT
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < Real.log T := by linarith
  have hL2_pos : 0 < Real.log (Real.log T) := by linarith
  let s : ℂ := 1 + (t : ℂ) * Complex.I
  let r : ℝ := (ℓ : ℝ) / Real.log T
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
  have hr_pos : 0 < r := div_pos hℓ_pos hL_pos
  have hr_le : r ≤ 1 / 60 := by
    dsimp only [r]
    calc (ℓ : ℝ) / Real.log T
        ≤ (Real.log T / Real.log (Real.log T)) / Real.log T :=
          div_le_div_of_nonneg_right hℓ_hi hL_pos.le
      _ = 1 / Real.log (Real.log T) := by field_simp [hL_pos.ne']
      _ ≤ 1 / 60 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hL2_60
  have hr_le_quarter : r ≤ 1 / 4 := by linarith
  let N : ℕ := ⌊T⌋₊
  let f : ℂ → ℂ := fun z ↦ riemannZeta z - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)
  have hsub_ne1 : Metric.closedBall s r ⊆ ({1}ᶜ : Set ℂ) := by
    intro z hz h1
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have him_diff : |z.im - s.im| ≤ r := by
      have h := Complex.abs_im_le_norm (z - s)
      simpa only [Complex.sub_im] using h.trans hz
    have hs_im : s.im = t := by simp [s]
    have hz_im : z.im ≥ T - r := by linarith [(abs_le.mp him_diff).1, ht.1]
    have h1_im : z.im = 0 := by simpa using congrArg Complex.im h1
    linarith
  have hf_diff : DifferentiableOn ℂ f ({1}ᶜ) := by
    intro z hz
    have hζ : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hz
    have hsum : DifferentiableAt ℂ (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) z := by
      refine DifferentiableAt.fun_sum fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (differentiableAt_id.neg).const_cpow (Or.inl hn_ne)
    exact (hζ.sub hsum).differentiableWithinAt
  have hf_dc : DiffContOnCl ℂ f (Metric.ball s r) :=
    ⟨hf_diff.mono (Metric.ball_subset_closedBall.trans hsub_ne1),
      hf_diff.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub_ne1)⟩
  have hM_bound : ∀ z ∈ Metric.sphere s r,
      ‖f z‖ ≤ 300 * Real.log T * Real.exp (3 * (ℓ : ℝ)) / T := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hre_diff : |z.re - s.re| ≤ r := by
      have h := Complex.abs_re_le_norm (z - s)
      simpa only [Complex.sub_re] using h.trans hz.le
    have him_diff : |z.im - s.im| ≤ r := by
      have h := Complex.abs_im_le_norm (z - s)
      simpa only [Complex.sub_im] using h.trans hz.le
    have hs_re : s.re = 1 := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hre_lo : 1 - r ≤ z.re := by linarith [(abs_le.mp hre_diff).1]
    have hre_hi : z.re ≤ 1 + r := by linarith [(abs_le.mp hre_diff).2]
    have him_lo : T / 2 ≤ z.im := by linarith [(abs_le.mp him_diff).1, ht.1]
    have him_hi : z.im ≤ 3 * T := by linarith [(abs_le.mp him_diff).2, ht.2]
    have hnear := norm_riemannZeta_sub_sum_le_of_near_one hT_100 hr_pos.le hr_le_quarter
      hre_lo hre_hi him_lo him_hi
    have hT3r : T ^ (3 * r) = Real.exp (3 * (ℓ : ℝ)) := by
      rw [Real.rpow_def_of_pos hT_pos]
      congr 1
      dsimp only [r]
      field_simp [hL_pos.ne']
    rwa [hT3r] at hnear
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le ℓ hr_pos hf_dc hM_bound
  have hs_ne1 : s ∈ ({1}ᶜ : Set ℂ) := hsub_ne1 (Metric.mem_closedBall_self hr_pos.le)
  have hζ_cd : ContDiffAt ℂ ℓ riemannZeta s :=
    (analyticOn_riemannZeta s hs_ne1).contDiffAt.of_le le_top
  have hsum_cd : ContDiffAt ℂ ℓ (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) s := by
    have hdiff : Differentiable ℂ (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) := by
      intro w
      refine DifferentiableAt.fun_sum fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      exact (differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
    exact (hdiff.contDiff (n := ⊤) |>.of_le le_top).contDiffAt
  have hderiv_eq : iteratedDeriv ℓ f s =
      (-1 : ℂ) ^ ℓ * ((-1 : ℂ) ^ ℓ * iteratedDeriv ℓ riemannZeta s -
        zetaDirichletApprox N ℓ s) := by
    change iteratedDeriv ℓ
      (fun w : ℂ ↦ riemannZeta w - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) s = _
    rw [iteratedDeriv_fun_sub hζ_cd hsum_cd, iteratedDeriv_sum_natCast_cpow_neg]
    have hneg1_sq : (-1 : ℂ) ^ ℓ * (-1 : ℂ) ^ ℓ = 1 := by
      rw [← mul_pow]
      simp
    linear_combination -hneg1_sq * iteratedDeriv ℓ riemannZeta s
  have hnorm_eq : ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ riemannZeta s - zetaDirichletApprox N ℓ s‖ =
      ‖iteratedDeriv ℓ f s‖ := by
    rw [hderiv_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hfac_le : (ℓ.factorial : ℝ) / r ^ ℓ ≤ (Real.log T) ^ ℓ := by
    have h1 : (ℓ.factorial : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by exact_mod_cast factorial_le_pow_self ℓ
    have hpow_eq : r ^ ℓ = (ℓ : ℝ) ^ ℓ / (Real.log T) ^ ℓ := by dsimp only [r]; rw [div_pow]
    rw [hpow_eq, div_div_eq_mul_div]
    calc (ℓ.factorial : ℝ) * (Real.log T) ^ ℓ / (ℓ : ℝ) ^ ℓ
        ≤ (ℓ : ℝ) ^ ℓ * (Real.log T) ^ ℓ / (ℓ : ℝ) ^ ℓ := by gcongr
      _ = (Real.log T) ^ ℓ := by
          have hne : (ℓ : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ hℓ_pos.ne'
          field_simp [hne]
  rw [hnorm_eq]
  calc ‖iteratedDeriv ℓ f s‖
      ≤ (ℓ.factorial : ℝ) * (300 * Real.log T * Real.exp (3 * (ℓ : ℝ)) / T) / r ^ ℓ := hcauchy
    _ = ((ℓ.factorial : ℝ) / r ^ ℓ) * (300 * Real.log T * Real.exp (3 * (ℓ : ℝ)) / T) := by ring
    _ ≤ (Real.log T) ^ ℓ * (300 * Real.log T * Real.exp (3 * (ℓ : ℝ)) / T) := by gcongr
    _ = 300 * Real.log T * Real.exp (3 * (ℓ : ℝ)) * (Real.log T) ^ ℓ / T := by ring

end AbelKusminLandau

/-! ### Subcritical $O(1)$ Bound and Lemma `\ref{lm521}` -/

section MainApproximation

/-- Subcritical uniform $O(1)$ approximation of $(-1)^\ell \zeta^{(\ell)}(1 + \mathrm{i} t)$ by the
length-$T$ Dirichlet polynomial when $\ell \le (\log T) / (2 \log_2 T)$. -/
theorem norm_neg_one_pow_mul_iteratedDeriv_riemannZeta_sub_sum_le_of_le_half :
    ∃ C > (0 : ℝ), ∀ᶠ T in atTop, ∀ (ℓ : ℕ) (t : ℝ),
      (ℓ : ℝ) ≤ Real.log T / (2 * Real.log (Real.log T)) → t ∈ Set.Icc T (2 * T) →
      ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I) -
        zetaDirichletApprox ⌊T⌋₊ ℓ (1 + (t : ℂ) * Complex.I)‖ ≤ C := by
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 60))] with T hT ℓ t hℓ ht
  obtain ⟨hT_100, hL_10000, hL2_60, _, _, h300_le⟩ := zeta_tail_large_T_bounds hT
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < Real.log T := by linarith
  have hL2_pos : 0 < Real.log (Real.log T) := by linarith
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · have hsum_eq : zetaDirichletApprox ⌊T⌋₊ 0 (1 + (t : ℂ) * Complex.I) =
        ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) := by
      rw [zetaDirichletApprox_def]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [pow_zero, one_div, ← Complex.cpow_neg]
    rw [pow_zero, one_mul, iteratedDeriv_zero, hsum_eq]
    have hre : (1 + (t : ℂ) * Complex.I).re = 1 := by simp
    have him : (1 + (t : ℂ) * Complex.I).im = t := by simp
    have hnear := norm_riemannZeta_sub_sum_le_of_near_one (z := 1 + (t : ℂ) * Complex.I)
      hT_100 le_rfl (by norm_num) (by linarith) (by linarith) (by linarith [ht.1])
      (by linarith [ht.2])
    rw [mul_zero, Real.rpow_zero, mul_one] at hnear
    have hT_rpow : T ^ (1 / 4 : ℝ) ≤ T := by
      calc T ^ (1 / 4 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by norm_num)
        _ = T := Real.rpow_one T
    exact hnear.trans ((div_le_one hT_pos).mpr (h300_le.trans hT_rpow))
  · have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr hℓ0
    have hℓ_hi : (ℓ : ℝ) ≤ Real.log T / Real.log (Real.log T) :=
      hℓ.trans (div_le_div_of_nonneg_left hL_pos.le hL2_pos (by linarith))
    have hc := norm_zeta_sub_dirichletApprox_cauchy_bound hT hℓ1 hℓ_hi ht
    have hpow_le : Real.exp (3 * (ℓ : ℝ)) * (Real.log T) ^ ℓ ≤ T ^ (3 / 4 : ℝ) := by
      have hlog_eq : Real.exp (3 * (ℓ : ℝ)) * (Real.log T) ^ ℓ =
          Real.exp ((ℓ : ℝ) * (Real.log (Real.log T) + 3)) := by
        rw [← Real.rpow_natCast (Real.log T) ℓ, Real.rpow_def_of_pos hL_pos, ← Real.exp_add]
        congr 1; ring
      have hdiv : (Real.log (Real.log T) + 3) / (2 * Real.log (Real.log T)) ≤ 3 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hexp_le : (ℓ : ℝ) * (Real.log (Real.log T) + 3) ≤ 3 / 4 * Real.log T := by
        calc (ℓ : ℝ) * (Real.log (Real.log T) + 3)
            ≤ (Real.log T / (2 * Real.log (Real.log T))) * (Real.log (Real.log T) + 3) :=
              mul_le_mul_of_nonneg_right hℓ (by positivity)
          _ = ((Real.log (Real.log T) + 3) / (2 * Real.log (Real.log T))) * Real.log T := by ring
          _ ≤ (3 / 4 : ℝ) * Real.log T := mul_le_mul_of_nonneg_right hdiv hL_pos.le
      calc Real.exp (3 * (ℓ : ℝ)) * (Real.log T) ^ ℓ
          = Real.exp ((ℓ : ℝ) * (Real.log (Real.log T) + 3)) := hlog_eq
        _ ≤ Real.exp (3 / 4 * Real.log T) := Real.exp_le_exp.mpr hexp_le
        _ = T ^ (3 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hT_pos]; ring_nf
    have hprod_le : (300 * Real.log T) * (Real.exp (3 * (ℓ : ℝ)) * (Real.log T) ^ ℓ) ≤ T := by
      calc (300 * Real.log T) * (Real.exp (3 * (ℓ : ℝ)) * (Real.log T) ^ ℓ)
          ≤ T ^ (1 / 4 : ℝ) * T ^ (3 / 4 : ℝ) := mul_le_mul h300_le hpow_le (by positivity)
            (by positivity)
        _ = T := by
            rw [← Real.rpow_add hT_pos]
            norm_num
    have hc' : 300 * Real.log T * Real.exp (3 * (ℓ : ℝ)) * (Real.log T) ^ ℓ / T ≤ 1 :=
      (div_le_one hT_pos).mpr (by linarith)
    exact hc.trans hc'

/-- Uniform Dirichlet polynomial approximation: there exists an absolute constant $C > 0$ such
that for all sufficiently large $T$, all $\ell \in \mathbb{N}$ with
$\ell \le (\log T) / (\log_2 T)$, and all $t \in [T, 2T]$,
$$\|(-1)^\ell \zeta^{(\ell)}(1 + \mathrm{i} t) - \sum_{1 \le n \le \lfloor T \rfloor}
\frac{(\log n)^\ell}{n^{1 + \mathrm{i} t}}\| \le C (\log_2 T)^\ell.$$ -/
theorem iteratedDeriv_riemannZeta_one_add_I_mul_asymp :
    ∃ C > (0 : ℝ), ∀ᶠ T in atTop, ∀ (ℓ : ℕ) (t : ℝ),
      (ℓ : ℝ) ≤ Real.log T / Real.log (Real.log T) → t ∈ Set.Icc T (2 * T) →
      ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I) -
        zetaDirichletApprox ⌊T⌋₊ ℓ (1 + (t : ℂ) * Complex.I)‖ ≤
          C * (Real.log (Real.log T)) ^ ℓ := by
  obtain ⟨C₀, hC₀_pos, hhalf⟩ :=
    norm_neg_one_pow_mul_iteratedDeriv_riemannZeta_sub_sum_le_of_le_half
  refine ⟨max C₀ 300, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 60)), hhalf] with T hT hhalfT ℓ t hℓ ht
  obtain ⟨_, _, hL2_60, hL2_sq, hexp4_le, _⟩ := zeta_tail_large_T_bounds hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 60)
    ((Real.le_log_iff_exp_le hT_pos).mpr hT)
  have hL2_1 : 1 ≤ Real.log (Real.log T) := by linarith
  by_cases hlow : (ℓ : ℝ) ≤ Real.log T / (2 * Real.log (Real.log T))
  · calc ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I) -
            zetaDirichletApprox ⌊T⌋₊ ℓ (1 + (t : ℂ) * Complex.I)‖
        ≤ C₀ := hhalfT ℓ t hlow ht
      _ = C₀ * 1 := (mul_one C₀).symm
      _ ≤ max C₀ 300 * (Real.log (Real.log T)) ^ ℓ :=
          mul_le_mul (le_max_left _ _) (one_le_pow₀ hL2_1) zero_le_one (by positivity)
  · push Not at hlow
    have hℓ1 : 1 ≤ ℓ := by
      by_contra h0
      have hℓ0 : ℓ = 0 := by omega
      rw [hℓ0, Nat.cast_zero] at hlow
      have : 0 ≤ Real.log T / (2 * Real.log (Real.log T)) := by positivity
      linarith
    have hc := norm_zeta_sub_dirichletApprox_cauchy_bound hT hℓ1 hℓ ht
    have hlogT_pow_le_T : (Real.log T) ^ ℓ ≤ T := by
      rw [← Real.rpow_natCast (Real.log T) ℓ, Real.rpow_def_of_pos hL_pos]
      have hmul : (ℓ : ℝ) * Real.log (Real.log T) ≤ Real.log T :=
        (le_div_iff₀ (by linarith)).mp hℓ
      calc Real.exp (Real.log (Real.log T) * (ℓ : ℝ))
          ≤ Real.exp (Real.log T) := Real.exp_le_exp.mpr (by linarith)
        _ = T := Real.exp_log hT_pos
    have hlogT_le_exp_ell : Real.log T ≤ Real.exp (ℓ : ℝ) := by
      have h1 : Real.log (Real.log T) ≤ (ℓ : ℝ) := by
        have h2 : Real.log (Real.log T) ≤ Real.log T / (2 * Real.log (Real.log T)) :=
          (le_div_iff₀ (by linarith)).mpr (by linarith)
        linarith
      calc Real.log T = Real.exp (Real.log (Real.log T)) := (Real.exp_log hL_pos).symm
        _ ≤ Real.exp (ℓ : ℝ) := Real.exp_le_exp.mpr h1
    have hexp4_pow : Real.log T * Real.exp (3 * (ℓ : ℝ)) ≤ (Real.log (Real.log T)) ^ ℓ := by
      calc Real.log T * Real.exp (3 * (ℓ : ℝ))
          ≤ Real.exp (ℓ : ℝ) * Real.exp (3 * (ℓ : ℝ)) := by gcongr
        _ = (Real.exp 4) ^ ℓ := by
            rw [← Real.exp_add, ← Real.exp_nat_mul]
            congr 1; ring
        _ ≤ (Real.log (Real.log T)) ^ ℓ := pow_le_pow_left₀ (Real.exp_pos 4).le hexp4_le ℓ
    calc ‖(-1 : ℂ) ^ ℓ * iteratedDeriv ℓ riemannZeta (1 + (t : ℂ) * Complex.I) -
            zetaDirichletApprox ⌊T⌋₊ ℓ (1 + (t : ℂ) * Complex.I)‖
        ≤ 300 * Real.log T * Real.exp (3 * (ℓ : ℝ)) * (Real.log T) ^ ℓ / T := hc
      _ = 300 * (Real.log T * Real.exp (3 * (ℓ : ℝ))) * ((Real.log T) ^ ℓ / T) := by ring
      _ ≤ 300 * (Real.log (Real.log T)) ^ ℓ * 1 := by
          gcongr
          exact (div_le_one hT_pos).mpr hlogT_pow_le_T
      _ ≤ max C₀ 300 * (Real.log (Real.log T)) ^ ℓ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end MainApproximation

end Papers.arxiv_2203_16086
