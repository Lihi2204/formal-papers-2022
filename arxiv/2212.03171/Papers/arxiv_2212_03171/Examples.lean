module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André Pedroso Kowacs, "Exponential Taylor Series", arXiv:2212.03171 (v5),
https://arxiv.org/abs/2212.03171. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_03171.OneDimConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Worked One-Dimensional Exponential Taylor Series Examples (`arXiv:2212.03171v5`)

This module formalizes the worked one-dimensional exponential Taylor series expansions from
Example 1, Example 2, and the linear/logarithmic part of Example 3 in `arXiv:2212.03171v5`:
1. The $1$-periodic exponential Taylor expansion of $\cos(2\pi x)$ for $\lambda = 2\pi i$ centered
   at $x_0 = 0$ on $|x| < 1 / 6$ (Example 1).
2. The exponential Taylor expansion of $\log(1 - e^{ix})$ for $\lambda = i$ centered at
   $x_0 = \pi$ on $|x - \pi| < 1 / 3$ (Example 2).
3. The exponential Taylor expansions of the linear function $a(x) = x$ for $\lambda = 2\pi i$ on
   $|x| \le 1 / 6$ (ordered partial sums) and $|x| < 1 / 6$ (unconditional `HasSum`), and for
   $\lambda = \log k$ ($1 < k \in \mathbb{N}$) on $k^x - 1 < 1$, together with the specialization
   at $x = -1$ yielding $\sum_{j=1}^{\infty} \frac{1}{j}\left(\frac{k-1}{k}\right)^j = \log k$
   (Example 3, first half).

The Stirling-number infinite series identities from the second half of Example 3 and the disproof of
the alternating-sign formula on line 194 live in `Papers.arxiv_2212_03171.StirlingSeries`.

## Main declarations

- `iterExpDeriv_cos_two_pi`, `hasSum_cos_two_pi_exp_series`, `cos_two_pi_eq_one_add_tsum`,
  `hasSum_expTaylorTerm_cos_two_pi`: iterated $(2\pi i)$-exponential derivatives of
  $t \mapsto \cos(2\pi t)$ and convergence of the $1$-periodic cosine expansion for $|x| < 1 / 6$.
- `iterExpDeriv_log_one_sub_exp`, `iterExpDeriv_log_one_sub_exp_pi`,
  `hasSum_log_one_sub_exp_series`, `log_one_sub_exp_eq_log_two_add_tsum`,
  `hasSum_expTaylorTerm_log_one_sub_exp`: iterated $i$-exponential derivatives of
  $t \mapsto \log(1 - e^{it})$ on $(0, 2\pi)$ and convergence of the $\log(1 - e^{ix})$ expansion
  around $x_0 = \pi$ for $|x - \pi| < 1 / 3$.
- `iterExpDeriv_ofReal_id`, `iterExpDeriv_ofReal_id_two_pi_I`, `iterExpDeriv_ofReal_id_log_nat`:
  iterated $\lambda$-exponential derivatives of $t \mapsto t$ for general $\lambda \in \mathbb{C}$,
  $\lambda = 2\pi i$, and $\lambda = \log k$.
- `tendsto_sum_id_two_pi_I_of_abs_le_div_six`, `hasSum_id_two_pi_I_of_abs_lt_div_six`,
  `hasSum_expTaylorTerm_id_two_pi_I_of_abs_lt_div_six`: convergence of
  $\sum_{j=1}^{\infty} \frac{(-1)^{j-1}}{j \, 2\pi i} (e^{2\pi i x} - 1)^j = x$ for $|x| \le 1 / 6$
  (ordered partial sums) and $|x| < 1 / 6$ (`HasSum`).
- `hasSum_id_log_nat`, `tsum_id_log_nat`, `hasSum_expTaylorTerm_id_log_nat`,
  `hasSum_div_mul_sub_one_div_pow_eq_log`, `tsum_div_mul_sub_one_div_pow_eq_log`: expansion of $x$
  in powers of $k^x - 1$ for $1 < k \in \mathbb{N}$ and $k^x - 1 < 1$, its `expTaylorTerm` form,
  and its $x = -1$ specialization to $\log k$.

## Source correspondence

- `main.tex` (`arXiv:2212.03171v5`):
  - Example 1 (lines 117–136): `iterExpDeriv_cos_two_pi`, `hasSum_cos_two_pi_exp_series`,
    `cos_two_pi_eq_one_add_tsum`, `hasSum_expTaylorTerm_cos_two_pi`.
  - Example 2 (lines 138–150): `iterExpDeriv_log_one_sub_exp`,
    `iterExpDeriv_log_one_sub_exp_pi`, `hasSum_log_one_sub_exp_series`,
    `log_one_sub_exp_eq_log_two_add_tsum`, `hasSum_expTaylorTerm_log_one_sub_exp`.
  - Example 3, linear function with $\lambda = 2\pi i$ (lines 171–179): `iterExpDeriv_ofReal_id`,
    `iterExpDeriv_ofReal_id_two_pi_I`, `tendsto_sum_id_two_pi_I_of_abs_le_div_six`,
    `hasSum_id_two_pi_I_of_abs_lt_div_six`, `hasSum_expTaylorTerm_id_two_pi_I_of_abs_lt_div_six`.
  - Example 3, linear function with $\lambda = \log k$ (lines 180–189):
    `iterExpDeriv_ofReal_id_log_nat`, `hasSum_id_log_nat`, `tsum_id_log_nat`,
    `hasSum_expTaylorTerm_id_log_nat`, `hasSum_div_mul_sub_one_div_pow_eq_log`,
    `tsum_div_mul_sub_one_div_pow_eq_log`.
-/

namespace Papers.arxiv_2212_03171

public section

open Filter Finset Function Set
open scoped ContDiff Topology

noncomputable section

/-! ### 1. 1-periodic exponential Taylor series for cosine -/

section CosineSeries

private lemma two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma norm_exp_two_pi_I_mul_sub_one (z : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z) - 1‖ = 2 * |Real.sin (Real.pi * z)| := by
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * z) - 1 =
        ((Real.cos (2 * Real.pi * z) - 1 : ℝ) : ℂ) +
          ((Real.sin (2 * Real.pi * z) : ℝ) : ℂ) * Complex.I := by
    have harg : (2 * Real.pi * Complex.I * (z : ℂ)) = ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I]
    push_cast
    ring
  rw [hexp, Complex.norm_add_mul_I]
  have hpyth := Real.cos_sq_add_sin_sq (2 * Real.pi * z)
  have hcos2 : Real.cos (2 * Real.pi * z) = 1 - 2 * Real.sin (Real.pi * z) ^ 2 := by
    have h1 : 2 * Real.pi * z = 2 * (Real.pi * z) := by ring
    rw [h1, Real.cos_two_mul, Real.cos_sq']
    ring
  have hsq :
      (Real.cos (2 * Real.pi * z) - 1) ^ 2 + Real.sin (2 * Real.pi * z) ^ 2 =
        (2 * |Real.sin (Real.pi * z)|) ^ 2 := by
    rw [mul_pow, sq_abs]
    linarith
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma abs_sin_pi_mul_eq_sin_pi_mul_abs {z : ℝ} (hz : |z| ≤ 1 / 6) :
    |Real.sin (Real.pi * z)| = Real.sin (Real.pi * |z|) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs_sin : |Real.sin (Real.pi * z)| = |Real.sin (Real.pi * |z|)| := by
    rcases le_or_gt 0 z with hz0 | hz0
    · rw [abs_of_nonneg hz0]
    · rw [abs_of_neg hz0, mul_neg, Real.sin_neg, abs_neg]
  rw [habs_sin, abs_of_nonneg]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [abs_nonneg z])

private lemma norm_exp_two_pi_I_mul_sub_one_lt_one {z : ℝ} (hz : |z| < 1 / 6) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z) - 1‖ < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [norm_exp_two_pi_I_mul_sub_one, abs_sin_pi_mul_eq_sin_pi_mul_abs hz.le]
  have hsin : Real.sin (Real.pi * |z|) < Real.sin (Real.pi / 6) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [abs_nonneg z]) (by linarith)
      (by nlinarith)
  rw [Real.sin_pi_div_six] at hsin
  linarith

private lemma norm_exp_two_pi_I_mul_sub_one_le_one {z : ℝ} (hz : |z| ≤ 1 / 6) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z) - 1‖ ≤ 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [norm_exp_two_pi_I_mul_sub_one, abs_sin_pi_mul_eq_sin_pi_mul_abs hz]
  have hsin : Real.sin (Real.pi * |z|) ≤ Real.sin (Real.pi / 6) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [abs_nonneg z]) (by linarith)
      (by nlinarith)
  rw [Real.sin_pi_div_six] at hsin
  linarith

private lemma prod_range_one_sub (j : ℕ) :
    (∏ m ∈ Finset.range j, ((1 : ℂ) - (m : ℂ))) = if j = 0 ∨ j = 1 then 1 else 0 := by
  rcases j with _ | _ | k
  · simp
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_eq_right, false_or, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < k + 2)) (by norm_num)

private lemma prod_range_neg_one_sub (j : ℕ) :
    (∏ m ∈ Finset.range j, ((-1 : ℂ) - (m : ℂ))) = (-1 : ℂ) ^ j * (j.factorial : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- Explicit closed form for the iterated $(2\pi i)$-exponential derivatives of
$t \mapsto \cos(2\pi t)$ for all $j \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem iterExpDeriv_cos_two_pi (j : ℕ) (x : ℝ) :
    iterExpDeriv (2 * Real.pi * Complex.I) j (fun t : ℝ ↦ Complex.cos (2 * Real.pi * t)) x =
      if j = 0 then Complex.cos (2 * Real.pi * x)
      else if j = 1 then Complex.I * Complex.sin (2 * Real.pi * x)
      else ((-1 : ℂ) ^ j / 2) * (j.factorial : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * x) := by
  set lam : ℂ := 2 * Real.pi * Complex.I
  have hlam : lam ≠ 0 := two_pi_I_ne_zero
  let fpos : ℝ → ℂ := fun t ↦ Complex.exp ((1 : ℂ) * lam * t)
  let fneg : ℝ → ℂ := fun t ↦ Complex.exp ((-1 : ℂ) * lam * t)
  have hcos_fun :
      (fun t : ℝ ↦ Complex.cos (2 * Real.pi * t)) =
        fun t : ℝ ↦ (1 / 2 : ℂ) * (fpos + fneg) t := by
    ext t
    simp only [Pi.add_apply, fpos, fneg, lam, Complex.cos]
    have h1 : (1 : ℂ) * (2 * ↑Real.pi * Complex.I) * ↑t = 2 * ↑Real.pi * ↑t * Complex.I := by ring
    have h2 : (-1 : ℂ) * (2 * ↑Real.pi * Complex.I) * ↑t = -(2 * ↑Real.pi * ↑t * Complex.I) := by
      ring
    have h3 : -(2 * ↑Real.pi * ↑t) * Complex.I = -(2 * ↑Real.pi * ↑t * Complex.I) := by ring
    rw [h1, h2, h3]
    ring
  have hfpos : ContDiff ℝ ∞ fpos :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hfneg : ContDiff ℝ ∞ fneg :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  rw [hcos_fun, iterExpDeriv_const_mul, iterExpDeriv_add_of_contDiff_infty lam j hfpos hfneg]
  dsimp [fpos, fneg]
  rw [iterExpDeriv_exp_mul hlam 1 j x, iterExpDeriv_exp_mul hlam (-1) j x,
    prod_range_one_sub, prod_range_neg_one_sub]
  rcases j with _ | _ | k
  · simp only [true_or, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul,
      Complex.cos, lam]
    have h1 : 2 * ↑Real.pi * Complex.I * ↑x = 2 * ↑Real.pi * ↑x * Complex.I := by ring
    have h2 : (-1 : ℂ) * (2 * ↑Real.pi * Complex.I) * ↑x = -(2 * ↑Real.pi * ↑x * Complex.I) := by
      ring
    have h3 : -(2 * ↑Real.pi * ↑x) * Complex.I = -(2 * ↑Real.pi * ↑x * Complex.I) := by ring
    rw [h1, h2, h3]
    ring
  · simp only [Nat.zero_add, one_ne_zero, or_true, ↓reduceIte, pow_one, Nat.factorial_one,
      Nat.cast_one, mul_one, one_mul, Complex.sin, lam]
    have h1 : 2 * ↑Real.pi * Complex.I * ↑x = 2 * ↑Real.pi * ↑x * Complex.I := by ring
    have h2 : (-1 : ℂ) * (2 * ↑Real.pi * Complex.I) * ↑x = -(2 * ↑Real.pi * ↑x * Complex.I) := by
      ring
    have h3 : -(2 * ↑Real.pi * ↑x) * Complex.I = -(2 * ↑Real.pi * ↑x * Complex.I) := by ring
    rw [h1, h2, h3]
    calc
      (1 / 2 : ℂ) * (Complex.exp (2 * ↑Real.pi * ↑x * Complex.I) +
          -1 * Complex.exp (-(2 * ↑Real.pi * ↑x * Complex.I))) =
        (Complex.I * Complex.I) * (1 / 2 : ℂ) *
          (Complex.exp (-(2 * ↑Real.pi * ↑x * Complex.I)) -
            Complex.exp (2 * ↑Real.pi * ↑x * Complex.I)) := by
        rw [Complex.I_mul_I]
        ring
      _ = Complex.I * ((Complex.exp (-(2 * ↑Real.pi * ↑x * Complex.I)) -
            Complex.exp (2 * ↑Real.pi * ↑x * Complex.I)) * Complex.I / 2) := by
        ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_eq_right, or_self, ↓reduceIte,
      zero_mul, zero_add, lam]
    have hneg : (-1 : ℂ) * (2 * ↑Real.pi * Complex.I) * ↑x = -2 * ↑Real.pi * Complex.I * ↑x := by
      ring
    rw [hneg]
    ring

/-- For $|x| < 1 / 6$, the geometric-type $(2\pi i)$-exponential series
$\sum_{m=0}^{\infty} \frac{(-1)^{m+2}}{2} (e^{2\pi i x} - 1)^{m+2}$ sums to $\cos(2\pi x) - 1$. -/
theorem hasSum_cos_two_pi_exp_series {x : ℝ} (hx : |x| < 1 / 6) :
    HasSum
      (fun m : ℕ ↦
        ((-1 : ℂ) ^ (m + 2) / 2) * (Complex.exp (2 * Real.pi * Complex.I * x) - 1) ^ (m + 2))
      (Complex.cos (2 * Real.pi * x) - 1) := by
  set u : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
  set w : ℂ := u - 1
  have hw : ‖-w‖ < 1 := by
    rw [norm_neg]
    exact norm_exp_two_pi_I_mul_sub_one_lt_one hx
  have hgeom : HasSum (fun m : ℕ ↦ (-w) ^ m) (1 - (-w))⁻¹ := hasSum_geometric_of_norm_lt_one hw
  have hmul := hgeom.mul_left (((1 / 2 : ℂ) * w ^ 2))
  have hterm :
      (fun m : ℕ ↦ (((1 / 2 : ℂ) * w ^ 2)) * (-w) ^ m) =
        fun m : ℕ ↦ ((-1 : ℂ) ^ (m + 2) / 2) * w ^ (m + 2) := by
    ext m
    have hneg_pow : (-w) ^ m = (-1 : ℂ) ^ m * w ^ m := neg_eq_neg_one_mul w ▸ mul_pow (-1) w m
    rw [hneg_pow, pow_add, pow_add]
    ring
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hcos : Complex.cos (2 * Real.pi * x) = (u + u⁻¹) / 2 := by
    simp only [Complex.cos, u, ← Complex.exp_neg]
    have h1 : 2 * ↑Real.pi * ↑x * Complex.I = 2 * ↑Real.pi * Complex.I * ↑x := by ring
    have h2 : -(2 * ↑Real.pi * ↑x) * Complex.I = -(2 * ↑Real.pi * Complex.I * ↑x) := by ring
    rw [h1, h2]
  have hval : ((1 / 2 : ℂ) * w ^ 2) * (1 - (-w))⁻¹ = Complex.cos (2 * Real.pi * x) - 1 := by
    have h1w : 1 - (-w) = u := by dsimp [w]; ring
    rw [h1w, hcos]
    dsimp [w]
    field_simp [hu_ne]
    ring
  rwa [hterm, hval] at hmul

/-- For $|x| < 1 / 6$, $\cos(2\pi x) = 1 + \sum_{m=0}^{\infty} \frac{(-1)^{m+2}}{2}
(e^{2\pi i x} - 1)^{m+2}$. -/
theorem cos_two_pi_eq_one_add_tsum {x : ℝ} (hx : |x| < 1 / 6) :
    Complex.cos (2 * Real.pi * x) =
      1 + ∑' m : ℕ,
        ((-1 : ℂ) ^ (m + 2) / 2) * (Complex.exp (2 * Real.pi * Complex.I * x) - 1) ^ (m + 2) := by
  rw [(hasSum_cos_two_pi_exp_series hx).tsum_eq]
  ring

/-- For $|x| < 1 / 6$, the full $(2\pi i)$-exponential Taylor series of $t \mapsto \cos(2\pi t)$
centered at $x_0 = 0$ sums to $\cos(2\pi x)$. -/
theorem hasSum_expTaylorTerm_cos_two_pi {x : ℝ} (hx : |x| < 1 / 6) :
    HasSum (expTaylorTerm (2 * Real.pi * Complex.I) (fun t : ℝ ↦ Complex.cos (2 * Real.pi * t)) 0 x)
      (Complex.cos (2 * Real.pi * x)) := by
  rw [← hasSum_nat_add_iff' 2]
  have hinit :
      (∑ i ∈ Finset.range 2,
        expTaylorTerm (2 * Real.pi * Complex.I)
          (fun t : ℝ ↦ Complex.cos (2 * Real.pi * t)) 0 x i) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, expTaylorTerm_zero,
      expTaylorTerm_def, iterExpDeriv_cos_two_pi]
    simp
  rw [hinit]
  refine (hasSum_cos_two_pi_exp_series hx).congr_fun fun m ↦ ?_
  have hm0 : m + 2 ≠ 0 := by omega
  have hm1 : m + 2 ≠ 1 := by omega
  rw [expTaylorTerm_def, iterExpDeriv_cos_two_pi]
  simp only [hm0, hm1, ↓reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    sub_zero]
  have hfac : (((m + 2).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2))
  field_simp [hfac]

end CosineSeries

/-! ### 2. Linear function expansions for $\lambda = 2\pi i$ and $\lambda = \log k$ -/

section LinearFunctionSeries

/-- Iterated $\lambda$-exponential derivatives of the canonical inclusion
$t \mapsto (t : \mathbb{C})$ for arbitrary $\lambda \in \mathbb{C}$, $j \in \mathbb{N}$, and
$x \in \mathbb{R}$. -/
theorem iterExpDeriv_ofReal_id (lam : ℂ) (j : ℕ) (x : ℝ) :
    iterExpDeriv lam j (fun t : ℝ ↦ (t : ℂ)) x =
      if j = 0 then (x : ℂ)
      else (1 / lam) * (-1 : ℂ) ^ (j - 1) * ((j - 1).factorial : ℂ) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rcases j with _ | m
    · rw [iterExpDeriv_succ_apply]
      have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) x := by
        simpa using (hasDerivAt_id x).ofReal_comp
      simp [hd.deriv]
    · have hconst :
          iterExpDeriv lam (m + 1) (fun t : ℝ ↦ (t : ℂ)) =
            fun _ ↦ (1 / lam) * (-1 : ℂ) ^ m * (m.factorial : ℂ) := by
        ext t
        simpa using ih t
      rw [iterExpDeriv_succ_apply, hconst, deriv_const]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, mul_zero, zero_sub, Nat.factorial_succ, pow_succ]
      push_cast
      ring

/-- Specialization of `iterExpDeriv_ofReal_id` to $\lambda = 2\pi i$. -/
theorem iterExpDeriv_ofReal_id_two_pi_I (j : ℕ) (x : ℝ) :
    iterExpDeriv (2 * Real.pi * Complex.I) j (fun t : ℝ ↦ (t : ℂ)) x =
      if j = 0 then (x : ℂ)
      else (1 / (2 * Real.pi * Complex.I)) * (-1 : ℂ) ^ (j - 1) * ((j - 1).factorial : ℂ) :=
  iterExpDeriv_ofReal_id (2 * Real.pi * Complex.I) j x

/-- Specialization of `iterExpDeriv_ofReal_id` to $\lambda = \log k$ for $k \in \mathbb{N}$. -/
theorem iterExpDeriv_ofReal_id_log_nat (k j : ℕ) (x : ℝ) :
    iterExpDeriv (Real.log k) j (fun t : ℝ ↦ (t : ℂ)) x =
      if j = 0 then (x : ℂ)
      else (1 / (Real.log k : ℂ)) * (-1 : ℂ) ^ (j - 1) * ((j - 1).factorial : ℂ) :=
  iterExpDeriv_ofReal_id (Real.log k) j x

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc 1 N, f j = ∑ m ∈ Finset.range N, f (m + 1) := by
  have hIcc : Finset.Icc 1 N = (Finset.range N).map ⟨fun m ↦ m + 1, add_left_injective 1⟩ := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun _ ↦ ⟨j - 1, by omega, by omega⟩, by rintro ⟨m, hm, rfl⟩; omega⟩
  rw [hIcc, Finset.sum_map]
  rfl

private lemma hasDerivAt_linear_remainder_two_pi_I (N : ℕ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        (s : ℂ) -
          ∑ j ∈ Finset.Icc 1 N,
            ((-1 : ℂ) ^ (j - 1) / ((j : ℂ) * (2 * Real.pi * Complex.I))) *
              (Complex.exp (2 * Real.pi * Complex.I * s) - 1) ^ j)
      ((-1 : ℂ) ^ N * (Complex.exp (2 * Real.pi * Complex.I * t) - 1) ^ N) t := by
  set lam : ℂ := 2 * Real.pi * Complex.I
  have hlam : lam ≠ 0 := two_pi_I_ne_zero
  have hrew :
      (fun s : ℝ ↦
        (s : ℂ) -
          ∑ j ∈ Finset.Icc 1 N,
            ((-1 : ℂ) ^ (j - 1) / ((j : ℂ) * lam)) * (Complex.exp (lam * s) - 1) ^ j) =
      (fun s : ℝ ↦
        (s : ℂ) -
          ∑ m ∈ Finset.range N,
            ((-1 : ℂ) ^ m / (((m + 1 : ℕ) : ℂ) * lam)) *
              (Complex.exp (lam * s) - 1) ^ (m + 1)) := by
    ext s
    rw [sum_Icc_one_eq_sum_range]
    simp
  rw [hrew]
  have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hexp :
      HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * s) - 1) (lam * Complex.exp (lam * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) (lam * 1) t := hid.const_mul lam
    simpa [mul_comm] using ((Complex.hasDerivAt_exp (lam * t)).comp t hlin).sub_const 1
  have hsum :
      HasDerivAt
        (fun s : ℝ ↦
          ∑ m ∈ Finset.range N,
            ((-1 : ℂ) ^ m / (((m + 1 : ℕ) : ℂ) * lam)) *
              (Complex.exp (lam * s) - 1) ^ (m + 1))
        (∑ m ∈ Finset.range N,
          ((-1 : ℂ) ^ m * (Complex.exp (lam * t) - 1) ^ m -
            (-1 : ℂ) ^ (m + 1) * (Complex.exp (lam * t) - 1) ^ (m + 1))) t := by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    have hpow := (hexp.pow (m + 1)).const_mul ((-1 : ℂ) ^ m / (((m + 1 : ℕ) : ℂ) * lam))
    refine hpow.congr_deriv ?_
    have hm1 : (((m + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    set w : ℂ := Complex.exp (lam * t) - 1
    have hexp_w : Complex.exp (lam * t) = w + 1 := by dsimp [w]; ring
    rw [Nat.add_sub_cancel, hexp_w, pow_succ]
    field_simp [hm1, hlam]
    ring
  have htel :
      (∑ m ∈ Finset.range N,
        ((-1 : ℂ) ^ m * (Complex.exp (lam * t) - 1) ^ m -
          (-1 : ℂ) ^ (m + 1) * (Complex.exp (lam * t) - 1) ^ (m + 1))) =
        1 - (-1 : ℂ) ^ N * (Complex.exp (lam * t) - 1) ^ N := by
    simpa using
      (Finset.sum_range_sub' (fun m : ℕ ↦ (-1 : ℂ) ^ m * (Complex.exp (lam * t) - 1) ^ m) N)
  rw [htel] at hsum
  exact (hid.sub hsum).congr_deriv (by ring)

/-- Ordered partial sums of $\sum_{j=1}^{\infty} \frac{(-1)^{j-1}}{j \, 2\pi i}
(e^{2\pi i x} - 1)^j$ converge to $x$ on the full closed interval $|x| \le 1 / 6$ (including the
endpoints $x = \pm 1 / 6$ where $|e^{2\pi i x} - 1| = 1$). -/
theorem tendsto_sum_id_two_pi_I_of_abs_le_div_six {x : ℝ} (hx : |x| ≤ 1 / 6) :
    Tendsto
      (fun N : ℕ ↦
        ∑ j ∈ Finset.Icc 1 N,
          ((-1 : ℂ) ^ (j - 1) / ((j : ℂ) * (2 * Real.pi * Complex.I))) *
            (Complex.exp (2 * Real.pi * Complex.I * x) - 1) ^ j)
      atTop (𝓝 (x : ℂ)) := by
  set lam : ℂ := 2 * Real.pi * Complex.I
  let S : ℕ → ℝ → ℂ := fun N s ↦
    ∑ j ∈ Finset.Icc 1 N, ((-1 : ℂ) ^ (j - 1) / ((j : ℂ) * lam)) * (Complex.exp (lam * s) - 1) ^ j
  have hrem : ∀ N : ℕ,
      (x : ℂ) - S N x =
        ∫ θ in (0 : ℝ)..1,
          (x : ℂ) * ((-1 : ℂ) ^ N * (Complex.exp (lam * ↑(θ * x)) - 1) ^ N) := by
    intro N
    let H : ℝ → ℂ := fun θ ↦ (↑(θ * x) : ℂ) - S N (θ * x)
    have hH_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt H ((x : ℂ) * ((-1 : ℂ) ^ N * (Complex.exp (lam * ↑(θ * x)) - 1) ^ N)) θ := by
      intro θ _
      have hlin : HasDerivAt (fun u : ℝ ↦ u * x) x θ := by
        simpa using (hasDerivAt_id θ).mul_const x
      have hcomp := (hasDerivAt_linear_remainder_two_pi_I N (θ * x)).scomp θ hlin
      exact hcomp.congr_deriv (by simp [lam])
    have hH_int : IntervalIntegrable
        (fun θ : ℝ ↦ (x : ℂ) * ((-1 : ℂ) ^ N * (Complex.exp (lam * ↑(θ * x)) - 1) ^ N))
        MeasureTheory.volume (0 : ℝ) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hH_int
    have hH0 : H 0 = 0 := by
      simp only [H, S, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
      rw [sub_eq_zero, eq_comm]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [zero_pow (by linarith [(Finset.mem_Icc.mp hj).1] : j ≠ 0), mul_zero]
    have hH1 : H 1 = (x : ℂ) - S N x := by simp [H]
    rw [hftc, hH1, hH0, sub_zero]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 2 := min_le_right _ _
  set r : ℝ := 2 * Real.sin (Real.pi * ((1 - δ) / 6))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    exact mul_nonneg zero_le_two
      (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))
  have hr_lt_one : r < 1 := by
    dsimp [r]
    have hlt : Real.sin (Real.pi * ((1 - δ) / 6)) < Real.sin (Real.pi / 6) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
    rw [Real.sin_pi_div_six] at hlt
    linarith
  have hpow_tendsto : Tendsto (fun N : ℕ ↦ r ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpow_tendsto (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  change dist (S N x) (x : ℂ) < ε
  rw [dist_comm, dist_eq_norm, hrem N]
  let g : ℝ → ℂ := fun θ ↦ (x : ℂ) * ((-1 : ℂ) ^ N * (Complex.exp (lam * ↑(θ * x)) - 1) ^ N)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hsplit : (∫ θ in (0 : ℝ)..(1 - δ), g θ) + (∫ θ in (1 - δ)..1, g θ) =
      ∫ θ in (0 : ℝ)..1, g θ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (0 : ℝ) (1 - δ)) (hg_cont.intervalIntegrable (1 - δ) 1)
  change ‖∫ θ in (0 : ℝ)..1, g θ‖ < ε
  rw [← hsplit]
  have hb1 : ‖∫ θ in (0 : ℝ)..(1 - δ), g θ‖ ≤ r ^ N := by
    have hle : ∀ θ ∈ Set.uIoc (0 : ℝ) (1 - δ), ‖g θ‖ ≤ r ^ N := by
      intro θ hθ
      rw [Set.uIoc_of_le (by linarith : (0 : ℝ) ≤ 1 - δ)] at hθ
      have hθx : |θ * x| ≤ (1 - δ) / 6 := by
        rw [abs_mul, abs_of_pos hθ.1]
        nlinarith [hθ.2, abs_nonneg x]
      have hθx6 : |θ * x| ≤ 1 / 6 := by linarith
      have hw_le : ‖Complex.exp (lam * ↑(θ * x)) - 1‖ ≤ r := by
        dsimp [lam, r]
        rw [norm_exp_two_pi_I_mul_sub_one, abs_sin_pi_mul_eq_sin_pi_mul_abs hθx6]
        have hsin :
            Real.sin (Real.pi * |θ * x|) ≤ Real.sin (Real.pi * ((1 - δ) / 6)) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [mul_nonneg hpi.le (abs_nonneg (θ * x))])
            (by nlinarith)
            (mul_le_mul_of_nonneg_left hθx hpi.le)
        linarith
      calc
        ‖g θ‖ = |x| * ‖Complex.exp (lam * ↑(θ * x)) - 1‖ ^ N := by
          simp [g]
        _ ≤ 1 * r ^ N := by
          gcongr
          linarith
        _ = r ^ N := one_mul _
    calc
      ‖∫ θ in (0 : ℝ)..(1 - δ), g θ‖ ≤ r ^ N * |(1 - δ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = r ^ N * (1 - δ) := by rw [sub_zero, abs_of_pos (by linarith)]
      _ ≤ r ^ N * 1 := by gcongr; linarith
      _ = r ^ N := mul_one _
  have hb2 : ‖∫ θ in (1 - δ)..1, g θ‖ ≤ δ := by
    have hle : ∀ θ ∈ Set.uIoc (1 - δ) 1, ‖g θ‖ ≤ 1 := by
      intro θ hθ
      rw [Set.uIoc_of_le (by linarith : 1 - δ ≤ 1)] at hθ
      have hθ_pos : 0 < θ := by linarith [hθ.1]
      have hθx : |θ * x| ≤ 1 / 6 := by
        rw [abs_mul, abs_of_pos hθ_pos]
        nlinarith [hθ.2, abs_nonneg x]
      have hw_le : ‖Complex.exp (lam * ↑(θ * x)) - 1‖ ≤ 1 :=
        norm_exp_two_pi_I_mul_sub_one_le_one hθx
      calc
        ‖g θ‖ = |x| * ‖Complex.exp (lam * ↑(θ * x)) - 1‖ ^ N := by simp [g]
        _ ≤ 1 * 1 ^ N := by
          gcongr
          linarith
        _ = 1 := by simp
    calc
      ‖∫ θ in (1 - δ)..1, g θ‖ ≤ 1 * |1 - (1 - δ)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = δ := by
        have hsub : (1 : ℝ) - (1 - δ) = δ := by ring
        rw [one_mul, hsub, abs_of_pos hδ_pos]
  have hrN_lt : r ^ N < ε / 2 := by
    have h := hN₀ N hN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_nonneg N)] at h
  calc
    ‖(∫ θ in (0 : ℝ)..(1 - δ), g θ) + ∫ θ in (1 - δ)..1, g θ‖
        ≤ ‖∫ θ in (0 : ℝ)..(1 - δ), g θ‖ + ‖∫ θ in (1 - δ)..1, g θ‖ := norm_add_le _ _
    _ ≤ r ^ N + δ := add_le_add hb1 hb2
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- For $|x| < 1 / 6$, the series $\sum_{m=0}^{\infty} \frac{(-1)^m}{(m + 1) 2\pi i}
(e^{2\pi i x} - 1)^{m+1}$ unconditionally sums (`HasSum`) to $x$. -/
theorem hasSum_id_two_pi_I_of_abs_lt_div_six {x : ℝ} (hx : |x| < 1 / 6) :
    HasSum
      (fun m : ℕ ↦
        ((-1 : ℂ) ^ m / (((m + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I))) *
          (Complex.exp (2 * Real.pi * Complex.I * x) - 1) ^ (m + 1))
      (x : ℂ) := by
  set lam : ℂ := 2 * Real.pi * Complex.I
  set w : ℂ := Complex.exp (lam * x) - 1
  let f : ℕ → ℂ := fun m ↦ ((-1 : ℂ) ^ m / (((m + 1 : ℕ) : ℂ) * lam)) * w ^ (m + 1)
  have hw : ‖w‖ < 1 := norm_exp_two_pi_I_mul_sub_one_lt_one hx
  have hsum : Summable f := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg w) hw) fun m ↦ ?_
    have hpi : 1 ≤ ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos m)
      nlinarith [Real.two_le_pi]
    have hdenom : 1 ≤ ‖(((m + 1 : ℕ) : ℂ) * lam)‖ := by
      dsimp [lam]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast]
      exact hpi
    calc
      ‖f m‖ = ‖w‖ ^ (m + 1) / ‖(((m + 1 : ℕ) : ℂ) * lam)‖ := by
        simp [f, div_mul_eq_mul_div]
      _ ≤ ‖w‖ ^ (m + 1) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hdenom
      _ = (‖w‖ * ‖w‖ ^ m) := by rw [div_one, pow_succ']
      _ ≤ 1 * ‖w‖ ^ m := mul_le_mul_of_nonneg_right hw.le (by positivity)
      _ = ‖w‖ ^ m := one_mul _
  rw [hsum.hasSum_iff_tendsto_nat]
  refine (tendsto_sum_id_two_pi_I_of_abs_le_div_six hx.le).congr fun N ↦ ?_
  rw [sum_Icc_one_eq_sum_range]
  simp [f, lam, w]

/-- For $|x| < 1 / 6$, the $(2\pi i)$-exponential Taylor series of $t \mapsto (t : \mathbb{C})$
centered at $x_0 = 0$ sums (`HasSum`) to $(x : \mathbb{C})$. -/
theorem hasSum_expTaylorTerm_id_two_pi_I_of_abs_lt_div_six {x : ℝ} (hx : |x| < 1 / 6) :
    HasSum (expTaylorTerm (2 * Real.pi * Complex.I) (fun t : ℝ ↦ (t : ℂ)) 0 x) (x : ℂ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, expTaylorTerm_zero, Complex.ofReal_zero, sub_zero]
  refine (hasSum_id_two_pi_I_of_abs_lt_div_six hx).congr_fun fun m ↦ ?_
  rw [expTaylorTerm_def, iterExpDeriv_ofReal_id_two_pi_I]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    Complex.ofReal_zero, sub_zero, Nat.factorial_succ]
  have hm_fac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : (((m + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hlam : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero
  push_cast
  field_simp [hm_fac, hm1, hlam]

/-- For every integer $k > 1$ and $x \in \mathbb{R}$ satisfying $k^x - 1 < 1$, the $(\log k)$-series
$\sum_{m=0}^{\infty} \frac{(-1)^m}{(m + 1) \log k} (k^x - 1)^{m+1}$ sums (`HasSum`) to $x$. -/
theorem hasSum_id_log_nat {k : ℕ} (hk : 1 < k) {x : ℝ} (hx : (k : ℝ) ^ x - 1 < 1) :
    HasSum
      (fun m : ℕ ↦
        ((-1 : ℝ) ^ m / (((m + 1 : ℕ) : ℝ) * Real.log k)) * ((k : ℝ) ^ x - 1) ^ (m + 1))
      x := by
  have hk_one : (1 : ℝ) < k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hlog_ne : Real.log k ≠ 0 := (Real.log_pos hk_one).ne'
  have hrpow_pos : 0 < (k : ℝ) ^ x := Real.rpow_pos_of_pos hk_pos x
  set y : ℝ := 1 - (k : ℝ) ^ x
  have hy_abs : |y| < 1 := abs_lt.mpr ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hlog_sum := (Real.hasSum_pow_div_log_of_abs_lt_one hy_abs).mul_left (-1 / Real.log k)
  have hval : (-1 / Real.log k) * (-Real.log (1 - y)) = x := by
    have h1y : 1 - y = (k : ℝ) ^ x := by dsimp [y]; ring
    rw [h1y, Real.log_rpow hk_pos]
    field_simp [hlog_ne]
  rw [hval] at hlog_sum
  refine hlog_sum.congr_fun fun m ↦ ?_
  have hy_neg : y = (-1 : ℝ) * ((k : ℝ) ^ x - 1) := by dsimp [y]; ring
  have hm1 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [hy_neg, mul_pow, pow_succ (-1 : ℝ) m]
  push_cast
  field_simp [hlog_ne, hm1]

/-- `tsum` formulation of `hasSum_id_log_nat` for $1 < k \in \mathbb{N}$ and $k^x - 1 < 1$. -/
theorem tsum_id_log_nat {k : ℕ} (hk : 1 < k) {x : ℝ} (hx : (k : ℝ) ^ x - 1 < 1) :
    (∑' m : ℕ,
      ((-1 : ℝ) ^ m / (((m + 1 : ℕ) : ℝ) * Real.log k)) * ((k : ℝ) ^ x - 1) ^ (m + 1)) = x :=
  (hasSum_id_log_nat hk hx).tsum_eq

/-- For every integer $k > 1$ and $x \in \mathbb{R}$ satisfying $k^x - 1 < 1$, the
$(\log k)$-exponential Taylor series of $t \mapsto (t : \mathbb{C})$ centered at $x_0 = 0$
sums (`HasSum`) to $(x : \mathbb{C})$. -/
theorem hasSum_expTaylorTerm_id_log_nat {k : ℕ} (hk : 1 < k) {x : ℝ} (hx : (k : ℝ) ^ x - 1 < 1) :
    HasSum (expTaylorTerm (Real.log k) (fun t : ℝ ↦ (t : ℂ)) 0 x) (x : ℂ) := by
  have hk_one : (1 : ℝ) < k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hlog_ne : (Real.log k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos hk_one).ne'
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, expTaylorTerm_zero, Complex.ofReal_zero, sub_zero]
  have hreal :
      HasSum
        (fun m : ℕ ↦
          ((((-1 : ℝ) ^ m / (((m + 1 : ℕ) : ℝ) * Real.log k)) *
            ((k : ℝ) ^ x - 1) ^ (m + 1) : ℝ) : ℂ))
        (x : ℂ) :=
    Complex.ofRealCLM.hasSum (hasSum_id_log_nat hk hx)
  refine hreal.congr_fun fun m ↦ ?_
  rw [expTaylorTerm_def, iterExpDeriv_ofReal_id_log_nat]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    Complex.ofReal_zero, sub_zero, Nat.factorial_succ]
  have hexp : Complex.exp ((Real.log k : ℂ) * (x : ℂ)) = (((k : ℝ) ^ x : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hk_pos, Complex.ofReal_exp, Complex.ofReal_mul]
  rw [hexp]
  have hm_fac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : (((m + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  push_cast
  field_simp [hm_fac, hm1, hlog_ne]

/-- Specializing `hasSum_id_log_nat` at $x = -1$ gives
$\sum_{m=0}^{\infty} \frac{1}{m + 1} \left(\frac{k - 1}{k}\right)^{m + 1} = \log k$ for every
integer $k > 1$. -/
theorem hasSum_div_mul_sub_one_div_pow_eq_log {k : ℕ} (hk : 1 < k) :
    HasSum (fun m : ℕ ↦ (1 / ((m + 1 : ℕ) : ℝ)) * (((k : ℝ) - 1) / (k : ℝ)) ^ (m + 1))
      (Real.log k) := by
  have hk_one : (1 : ℝ) < k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hlog_ne : Real.log k ≠ 0 := (Real.log_pos hk_one).ne'
  have hx : (k : ℝ) ^ (-1 : ℝ) - 1 < 1 := by
    rw [Real.rpow_neg_one]
    have hinv_lt : (k : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk_one
    linarith
  have hmul := (hasSum_id_log_nat hk hx).mul_left (-Real.log k)
  have hval : -Real.log k * (-1 : ℝ) = Real.log k := by ring
  rw [hval] at hmul
  refine hmul.congr_fun fun m ↦ ?_
  have hbase : (k : ℝ) ^ (-1 : ℝ) - 1 = (-1 : ℝ) * (((k : ℝ) - 1) / (k : ℝ)) := by
    rw [Real.rpow_neg_one]
    field_simp [hk_ne]
    ring
  have hm1 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hneg_sq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hbase, mul_pow, pow_succ (-1 : ℝ) m]
  have hsign :
      -Real.log k *
          ((-1 : ℝ) ^ m / (((m + 1 : ℕ) : ℝ) * Real.log k) *
            (((-1 : ℝ) ^ m * -1) * (((k : ℝ) - 1) / (k : ℝ)) ^ (m + 1))) =
        ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
          ((1 / ((m + 1 : ℕ) : ℝ)) * (((k : ℝ) - 1) / (k : ℝ)) ^ (m + 1)) := by
    field_simp [hlog_ne, hm1]
  rw [hsign, hneg_sq, one_mul]

/-- `tsum` formulation of `hasSum_div_mul_sub_one_div_pow_eq_log` for $1 < k \in \mathbb{N}$. -/
theorem tsum_div_mul_sub_one_div_pow_eq_log {k : ℕ} (hk : 1 < k) :
    (∑' m : ℕ, (1 / ((m + 1 : ℕ) : ℝ)) * (((k : ℝ) - 1) / (k : ℝ)) ^ (m + 1)) = Real.log k :=
  (hasSum_div_mul_sub_one_div_pow_eq_log hk).tsum_eq

end LinearFunctionSeries

/-! ### 3. Exponential Taylor series for $\log(1 - e^{i x})$ (Example 2) -/

section LogOneMinusExpSeries

private lemma one_sub_exp_I_mul_re_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < (1 - Complex.exp (Complex.I * x)).re := by
  have hre : (1 - Complex.exp (Complex.I * x)).re = 1 - Real.cos x := by
    have harg : Complex.I * (x : ℂ) = ((x : ℂ) * Complex.I) := mul_comm _ _
    rw [Complex.sub_re, Complex.one_re, harg, Complex.exp_ofReal_mul_I_re]
  rw [hre]
  rcases le_or_gt x Real.pi with hxp | hpx
  · have hcos : Real.cos x < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.1.le, hxp⟩ hx.1
    rw [Real.cos_zero] at hcos
    linarith
  · have hcos : Real.cos (2 * Real.pi - x) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith [hx.2], by linarith⟩
        (sub_pos.mpr hx.2)
    rw [Real.cos_two_pi_sub, Real.cos_zero] at hcos
    linarith

private lemma one_sub_exp_I_mul_mem_slitPlane {x : ℝ} (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    1 - Complex.exp (Complex.I * x) ∈ Complex.slitPlane :=
  Or.inl (one_sub_exp_I_mul_re_pos hx)

private lemma one_sub_exp_I_mul_ne_zero {x : ℝ} (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    1 - Complex.exp (Complex.I * x) ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_exp_I_mul_mem_slitPlane hx)

private lemma hasDerivAt_log_one_sub_exp {x : ℝ} (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt (fun t : ℝ ↦ Complex.log (1 - Complex.exp (Complex.I * t)))
      (-Complex.I * Complex.exp (Complex.I * x) / (1 - Complex.exp (Complex.I * x))) x := by
  have hexp : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (Complex.I * z))
      (-Complex.I * Complex.exp (Complex.I * (x : ℂ))) (x : ℂ) := by
    have hmul : HasDerivAt (fun z : ℂ ↦ Complex.I * z) Complex.I (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).const_mul Complex.I
    have h := hmul.cexp.const_sub (1 : ℂ)
    convert h using 1
    ring
  have hlog := Complex.hasDerivAt_log (one_sub_exp_I_mul_mem_slitPlane hx)
  have hcomp := (hlog.comp (x : ℂ) hexp).comp_ofReal
  refine hcomp.congr_deriv ?_
  ring

private lemma contDiffOn_log_one_sub_exp :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ Complex.log (1 - Complex.exp (Complex.I * t)))
      (Set.Ioo 0 (2 * Real.pi)) := by
  intro x hx
  have hexp : ContDiffAt ℝ ∞ (fun t : ℝ ↦ 1 - Complex.exp (Complex.I * t)) x :=
    ((contDiff_const (c := (1 : ℂ))).sub
      ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ |>.comp
        ((contDiff_const (c := Complex.I)).mul Complex.ofRealCLM.contDiff))).contDiffAt
  have hlog : ContDiffAt ℝ ∞ Complex.log (1 - Complex.exp (Complex.I * x)) :=
    (Complex.contDiffAt_log (one_sub_exp_I_mul_mem_slitPlane hx)).restrict_scalars ℝ
  exact (hlog.comp x hexp).contDiffWithinAt

private def logOneSubExpDerivFormula (j : ℕ) (x : ℝ) : ℂ :=
  if j = 0 then Complex.log (1 - Complex.exp (Complex.I * x))
  else -(((j - 1).factorial : ℂ) * Complex.exp (Complex.I * (j : ℂ) * x) /
    (1 - Complex.exp (Complex.I * x)) ^ j)

private lemma hasDerivAt_logOneSubExpDerivFormula (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt (logOneSubExpDerivFormula (m + 1))
      (-(((m.factorial : ℂ) * Complex.I * (((m + 1 : ℕ) : ℂ)) *
        Complex.exp (Complex.I * (((m + 1 : ℕ) : ℂ)) * x)) /
        (1 - Complex.exp (Complex.I * x)) ^ (m + 2))) x := by
  have hne : 1 - Complex.exp (Complex.I * x) ≠ 0 := one_sub_exp_I_mul_ne_zero hx
  have hnum : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (((m + 1 : ℕ) : ℂ)) * t))
      (Complex.I * (((m + 1 : ℕ) : ℂ)) * Complex.exp (Complex.I * (((m + 1 : ℕ) : ℂ)) * x)) x := by
    have hmul : HasDerivAt (fun z : ℂ ↦ Complex.I * (((m + 1 : ℕ) : ℂ)) * z)
        (Complex.I * (((m + 1 : ℕ) : ℂ))) (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).const_mul (Complex.I * (((m + 1 : ℕ) : ℂ)))
    have h := (hmul.cexp).comp_ofReal
    convert h using 1
    ring
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 - Complex.exp (Complex.I * t))
      (-Complex.I * Complex.exp (Complex.I * x)) x := by
    have hmul : HasDerivAt (fun z : ℂ ↦ Complex.I * z) Complex.I (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).const_mul Complex.I
    have h := (hmul.cexp.const_sub (1 : ℂ)).comp_ofReal
    convert h using 1
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ (1 - Complex.exp (Complex.I * t)) ^ (m + 1))
      ((((m + 1 : ℕ) : ℂ) * (1 - Complex.exp (Complex.I * x)) ^ m) *
        (-Complex.I * Complex.exp (Complex.I * x))) x :=
    hbase.pow (m + 1)
  have hdiv : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (Complex.I * (((m + 1 : ℕ) : ℂ)) * t) /
        (1 - Complex.exp (Complex.I * t)) ^ (m + 1))
      ((Complex.I * (((m + 1 : ℕ) : ℂ)) * Complex.exp (Complex.I * (((m + 1 : ℕ) : ℂ)) * x) *
        (1 - Complex.exp (Complex.I * x)) ^ (m + 1) -
        Complex.exp (Complex.I * (((m + 1 : ℕ) : ℂ)) * x) *
          ((((m + 1 : ℕ) : ℂ) * (1 - Complex.exp (Complex.I * x)) ^ m) *
            (-Complex.I * Complex.exp (Complex.I * x)))) /
        ((1 - Complex.exp (Complex.I * x)) ^ (m + 1)) ^ 2) x :=
    hnum.div hden (pow_ne_zero (m + 1) hne)
  have hscaled := (hdiv.const_mul (m.factorial : ℂ)).neg
  have hfun : (-fun t : ℝ ↦
      (m.factorial : ℂ) * (Complex.exp (Complex.I * (((m + 1 : ℕ) : ℂ)) * t) /
        (1 - Complex.exp (Complex.I * t)) ^ (m + 1))) =
      logOneSubExpDerivFormula (m + 1) := by
    ext t
    simp only [Pi.neg_apply, logOneSubExpDerivFormula, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring
  rw [hfun] at hscaled
  convert hscaled using 1
  have hpow_ne : (1 - Complex.exp (Complex.I * x)) ^ m ≠ 0 := pow_ne_zero m hne
  have hpow2_ne : (1 - Complex.exp (Complex.I * x)) ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) hne
  have hpow1_ne : (1 - Complex.exp (Complex.I * x)) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hne
  field_simp [hne, hpow_ne, hpow1_ne, hpow2_ne]
  ring

/-- Explicit closed form for the iterated $i$-exponential derivatives of
$t \mapsto \log(1 - e^{i t})$ on $(0, 2\pi)$ (Example 2, Eq. (5)):
$D^{i,(0)}_x \log(1 - e^{ix}) = \log(1 - e^{ix})$ and
$D^{i,(j)}_x \log(1 - e^{ix}) = -(j - 1)! \frac{e^{ijx}}{(1 - e^{ix})^j}$ for $j \ge 1$. -/
theorem iterExpDeriv_log_one_sub_exp (j : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    iterExpDeriv Complex.I j (fun t : ℝ ↦ Complex.log (1 - Complex.exp (Complex.I * t))) x =
      if j = 0 then Complex.log (1 - Complex.exp (Complex.I * x))
      else -(((j - 1).factorial : ℂ) * Complex.exp (Complex.I * (j : ℂ) * x) /
        (1 - Complex.exp (Complex.I * x)) ^ j) := by
  change iterExpDeriv Complex.I j (fun t : ℝ ↦ Complex.log (1 - Complex.exp (Complex.I * t))) x =
    logOneSubExpDerivFormula j x
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rcases j with _ | m
    · rw [iterExpDeriv_succ_apply, iterExpDeriv_zero, (hasDerivAt_log_one_sub_exp hx).deriv]
      simp only [logOneSubExpDerivFormula, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.sub_self, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero,
        one_mul]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hne : 1 - Complex.exp (Complex.I * x) ≠ 0 := one_sub_exp_I_mul_ne_zero hx
      have hexp1 :
          Complex.exp (Complex.I * (((0 + 1 : ℕ) : ℂ)) * x) = Complex.exp (Complex.I * x) := by
        simp
      have hpow1 :
          (1 - Complex.exp (Complex.I * x)) ^ (0 + 1) = 1 - Complex.exp (Complex.I * x) := by
        simp
      rw [hexp1, hpow1]
      field_simp [hI, hne]
    · have hev : iterExpDeriv Complex.I (m + 1)
          (fun t : ℝ ↦ Complex.log (1 - Complex.exp (Complex.I * t))) =ᶠ[𝓝 x]
          logOneSubExpDerivFormula (m + 1) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        exact ih ht
      rw [iterExpDeriv_succ_apply, hev.deriv_eq,
        (hasDerivAt_logOneSubExpDerivFormula m hx).deriv, ih hx]
      simp only [logOneSubExpDerivFormula, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.factorial_succ]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hne : 1 - Complex.exp (Complex.I * x) ≠ 0 := one_sub_exp_I_mul_ne_zero hx
      have hpow1_ne : (1 - Complex.exp (Complex.I * x)) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hne
      have hpow2_ne : (1 - Complex.exp (Complex.I * x)) ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) hne
      have hexp_succ :
          Complex.exp (Complex.I * (((m + 2 : ℕ) : ℂ)) * x) =
            Complex.exp (Complex.I * (((m + 1 : ℕ) : ℂ)) * x) * Complex.exp (Complex.I * x) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp_succ]
      push_cast
      field_simp [hI, hne, hpow1_ne, hpow2_ne]
      ring

/-- Specialization of `iterExpDeriv_log_one_sub_exp` at the center $x_0 = \pi$. -/
theorem iterExpDeriv_log_one_sub_exp_pi (j : ℕ) :
    iterExpDeriv Complex.I j (fun t : ℝ ↦ Complex.log (1 - Complex.exp (Complex.I * t)))
        Real.pi =
      if j = 0 then (Real.log 2 : ℂ)
      else ((j - 1).factorial : ℂ) * (-1 : ℂ) ^ (j + 1) / (2 : ℂ) ^ j := by
  have hpi_mem : Real.pi ∈ Set.Ioo 0 (2 * Real.pi) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  rw [iterExpDeriv_log_one_sub_exp j hpi_mem]
  have h1e : 1 - Complex.exp (Complex.I * Real.pi) = 2 := by
    rw [mul_comm, Complex.exp_pi_mul_I]; norm_num
  have hexp_j : Complex.exp (Complex.I * (j : ℂ) * Real.pi) = (-1 : ℂ) ^ j := by
    have harg : Complex.I * (j : ℂ) * Real.pi = (j : ℂ) * (Real.pi * Complex.I) := by ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rcases eq_or_ne j 0 with rfl | hj
  · simp [h1e, Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  · simp only [hj, ↓reduceIte, h1e, hexp_j, pow_succ]
    ring

private lemma norm_exp_I_mul_sub_one_le (z : ℝ) :
    ‖Complex.exp (Complex.I * z) - 1‖ ≤ |z| := by
  have hexp :
      Complex.exp (Complex.I * z) - 1 =
        ((Real.cos z - 1 : ℝ) : ℂ) + ((Real.sin z : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
    push_cast
    ring
  rw [hexp, Complex.norm_add_mul_I]
  have hpyth := Real.cos_sq_add_sin_sq z
  have hcos2 : Real.cos z = 1 - 2 * Real.sin (z / 2) ^ 2 := by
    have h1 : z = 2 * (z / 2) := by ring
    conv_lhs => rw [h1]
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  have hsq : (Real.cos z - 1) ^ 2 + Real.sin z ^ 2 = (2 * |Real.sin (z / 2)|) ^ 2 := by
    rw [mul_pow, sq_abs]
    linarith
  rw [hsq, Real.sqrt_sq (by positivity)]
  have hsin : |Real.sin (z / 2)| ≤ |z / 2| := Real.abs_sin_le_abs
  have hhalf : 2 * |z / 2| = |z| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  linarith

private lemma abs_sub_lt_of_mem_openSegment {a b ξ : ℝ} (hξ : ξ ∈ openSegment ℝ a b) :
    |ξ - a| ≤ |b - a| ∧ |b - ξ| ≤ |b - a| := by
  obtain ⟨t, ht, rfl⟩ := mem_openSegment_iff_Ioo.mp hξ
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have h1 : (1 - t) • a + t • b - a = t * (b - a) := by simp [smul_eq_mul]; ring
  have h2 : b - ((1 - t) • a + t • b) = (1 - t) * (b - a) := by simp [smul_eq_mul]; ring
  rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg ht1]
  exact ⟨mul_le_of_le_one_left (abs_nonneg _) ht.2.le,
    mul_le_of_le_one_left (abs_nonneg _) (by linarith)⟩

/-- For $|x - \pi| < 1 / 3$, the $i$-exponential Taylor series of $t \mapsto \log(1 - e^{it})$
centered at $x_0 = \pi$ converges (`HasSum`) to $\log(1 - e^{ix})$. -/
theorem hasSum_expTaylorTerm_log_one_sub_exp {x : ℝ} (hx : |x - Real.pi| < 1 / 3) :
    HasSum
      (expTaylorTerm Complex.I (fun t : ℝ ↦ Complex.log (1 - Complex.exp (Complex.I * t)))
        Real.pi x)
      (Complex.log (1 - Complex.exp (Complex.I * x))) := by
  let a : ℝ → ℂ := fun t ↦ Complex.log (1 - Complex.exp (Complex.I * t))
  have hpi2 : (2 : ℝ) < Real.pi := by
    have hsin : |Real.sin (Real.pi / 6)| ≤ |Real.pi / 6| := Real.abs_sin_le_abs
    rw [Real.sin_pi_div_six, abs_of_pos (by norm_num), abs_of_pos (by positivity)] at hsin
    linarith
  have hx_mem : x ∈ Set.Ioo 0 (2 * Real.pi) := by
    rcases abs_lt.mp hx with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  have hpi_mem : Real.pi ∈ Set.Ioo 0 (2 * Real.pi) := ⟨Real.pi_pos, by linarith⟩
  have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have htendsto_poly :
      Tendsto (fun N ↦ expTaylorPoly Complex.I N a Real.pi x) atTop (𝓝 (a x)) := by
    refine tendsto_expTaylorPoly_of_tendsto_sSup_openSegment_on isOpen_Ioo ordConnected_Ioo hI_ne
      hpi_mem hx_mem contDiffOn_log_one_sub_exp ?_
    have hbound : ∀ N : ℕ, 1 ≤ N →
        |(1 / ((N - 1).factorial : ℝ)) *
          sSup ((fun ξ : ℝ ↦
            ‖iterExpDeriv Complex.I N a ξ *
              (Complex.exp (Complex.I * (x - ξ)) - 1) ^ (N - 1)‖) ''
            openSegment ℝ Real.pi x)| ≤ (1 / 3 : ℝ) ^ (N - 1) := by
      intro N hN1
      have hne_seg : ((fun ξ : ℝ ↦
          ‖iterExpDeriv Complex.I N a ξ *
            (Complex.exp (Complex.I * (x - ξ)) - 1) ^ (N - 1)‖) ''
          openSegment ℝ Real.pi x).Nonempty :=
        (openSegment_nonempty Real.pi x).image _
      have hnonneg : 0 ≤ (1 / ((N - 1).factorial : ℝ)) *
          sSup ((fun ξ : ℝ ↦
            ‖iterExpDeriv Complex.I N a ξ *
              (Complex.exp (Complex.I * (x - ξ)) - 1) ^ (N - 1)‖) ''
            openSegment ℝ Real.pi x) :=
        mul_nonneg (by positivity) (Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _)
      rw [abs_of_nonneg hnonneg, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      refine le_trans (csSup_le hne_seg ?_) (le_of_eq (mul_comm _ _))
      rintro _ ⟨ξ, hξ, rfl⟩
      have hξ_uIcc : ξ ∈ Set.uIcc Real.pi x :=
        segment_eq_uIcc Real.pi x ▸ openSegment_subset_segment ℝ Real.pi x hξ
      have hξ_mem : ξ ∈ Set.Ioo 0 (2 * Real.pi) :=
        ordConnected_Ioo.uIcc_subset hpi_mem hx_mem hξ_uIcc
      obtain ⟨hξ_pi, hx_ξ⟩ := abs_sub_lt_of_mem_openSegment hξ
      have hx_ξ_le : |x - ξ| ≤ 1 / 3 := by linarith
      have hξ_pi_le : |ξ - Real.pi| ≤ 1 / 3 := by linarith
      have hnum_le : ‖Complex.exp (Complex.I * (x - ξ)) - 1‖ ≤ 1 / 3 := by
        simpa [Complex.ofReal_sub] using (norm_exp_I_mul_sub_one_le (x - ξ)).trans hx_ξ_le
      have hden_ge : (1 : ℝ) ≤ ‖1 - Complex.exp (Complex.I * ξ)‖ := by
        have hsplit : 1 - Complex.exp (Complex.I * ξ) =
            2 - (1 - Complex.exp (Complex.I * (ξ - Real.pi))) := by
          have hexp : Complex.exp (Complex.I * ξ) =
              -Complex.exp (Complex.I * (ξ - Real.pi)) := by
            have harg : Complex.I * (ξ : ℂ) = Complex.I * (ξ - Real.pi) + Real.pi * Complex.I := by
              ring
            rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
            ring
          rw [hexp]; ring
        have hsmall : ‖1 - Complex.exp (Complex.I * (ξ - Real.pi))‖ ≤ 1 / 3 := by
          rw [norm_sub_rev]
          simpa [Complex.ofReal_sub] using (norm_exp_I_mul_sub_one_le (ξ - Real.pi)).trans hξ_pi_le
        have htri := norm_sub_norm_le (2 : ℂ) (1 - Complex.exp (Complex.I * (ξ - Real.pi)))
        rw [← hsplit] at htri
        have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
        linarith
      have hN0 : N ≠ 0 := by omega
      dsimp only [a]
      rw [iterExpDeriv_log_one_sub_exp N hξ_mem]
      simp only [hN0, ↓reduceIte, norm_mul, norm_neg, norm_div, Complex.norm_natCast, norm_pow]
      have hexp_norm : ‖Complex.exp (Complex.I * (N : ℂ) * ξ)‖ = 1 := by
        have harg : Complex.I * (N : ℂ) * (ξ : ℂ) = ((N * ξ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hexp_norm, mul_one]
      have hden_pow : (1 : ℝ) ≤ ‖1 - Complex.exp (Complex.I * ξ)‖ ^ N :=
        one_le_pow₀ hden_ge
      have hdiv_le : ((N - 1).factorial : ℝ) / ‖1 - Complex.exp (Complex.I * ξ)‖ ^ N ≤
          ((N - 1).factorial : ℝ) :=
        div_le_self (by positivity) hden_pow
      have hpow_le : ‖Complex.exp (Complex.I * (x - ξ)) - 1‖ ^ (N - 1) ≤ (1 / 3 : ℝ) ^ (N - 1) :=
        pow_le_pow_left₀ (norm_nonneg _) hnum_le (N - 1)
      nlinarith [pow_nonneg (norm_nonneg (Complex.exp (Complex.I * (x - ξ)) - 1)) (N - 1),
        div_nonneg (Nat.cast_nonneg ((N - 1).factorial) : (0 : ℝ) ≤ ((N - 1).factorial : ℝ))
          (pow_nonneg (norm_nonneg (1 - Complex.exp (Complex.I * ξ))) N)]
    have hpow0 : Tendsto (fun N : ℕ ↦ (1 / 3 : ℝ) ^ (N - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_sub_atTop_nat 1)
    refine squeeze_zero_norm' ?_ hpow0
    filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hN⟩] with N hN1
    exact hbound N hN1
  have hsummable : Summable (expTaylorTerm Complex.I a Real.pi x) := by
    have hnorm_le : ∀ j : ℕ, ‖expTaylorTerm Complex.I a Real.pi x j‖ ≤
        (if j = 0 then ‖(Real.log 2 : ℂ)‖ else (1 / 3 : ℝ) ^ j) := by
      intro j
      rcases eq_or_ne j 0 with rfl | hj
      · dsimp only [a]
        rw [expTaylorTerm_zero]
        have h1e : 1 - Complex.exp (Complex.I * Real.pi) = 2 := by
          rw [mul_comm, Complex.exp_pi_mul_I]; norm_num
        have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) :=
          (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
        rw [h1e, hlog2]
        simp
      · dsimp only [a]
        simp only [hj, ↓reduceIte, expTaylorTerm_def, iterExpDeriv_log_one_sub_exp_pi j]
        rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_div, norm_mul,
          Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow, mul_one, norm_pow,
          norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
        have hnum_le : ‖Complex.exp (Complex.I * (x - Real.pi)) - 1‖ ≤ 1 / 3 := by
          simpa [Complex.ofReal_sub] using (norm_exp_I_mul_sub_one_le (x - Real.pi)).trans hx.le
        have hpow_le : ‖Complex.exp (Complex.I * (x - Real.pi)) - 1‖ ^ j ≤ (1 / 3 : ℝ) ^ j :=
          pow_le_pow_left₀ (norm_nonneg _) hnum_le j
        have hfac_le : ((j - 1).factorial : ℝ) ≤ (j.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.sub_le j 1)
        have hcoeff_le : (1 / (j.factorial : ℝ)) * (((j - 1).factorial : ℝ) / (2 : ℝ) ^ j) ≤ 1 := by
          have h1 : ((j - 1).factorial : ℝ) / (j.factorial : ℝ) ≤ 1 :=
            (div_le_one (by positivity)).mpr hfac_le
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          calc (1 / (j.factorial : ℝ)) * (((j - 1).factorial : ℝ) / (2 : ℝ) ^ j)
              = (((j - 1).factorial : ℝ) / (j.factorial : ℝ)) / (2 : ℝ) ^ j := by ring
            _ ≤ 1 / 1 := div_le_div₀ (by positivity) h1 (by norm_num) h2
            _ = 1 := by norm_num
        nlinarith [pow_nonneg (norm_nonneg (Complex.exp (Complex.I * (x - Real.pi)) - 1)) j]
    have hdom : Summable (fun j : ℕ ↦ if j = 0 then ‖(Real.log 2 : ℂ)‖ else (1 / 3 : ℝ) ^ j) := by
      rw [← summable_nat_add_iff 1]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        Nat.succ_injective
    exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hdom).of_norm
  have hsum_eq : (∑' j : ℕ, expTaylorTerm Complex.I a Real.pi x j) = a x :=
    tendsto_nhds_unique (by simpa [expTaylorPoly_def] using hsummable.hasSum.tendsto_sum_nat)
      htendsto_poly
  have hres : HasSum (expTaylorTerm Complex.I a Real.pi x) (a x) := hsum_eq ▸ hsummable.hasSum
  exact hres

/-- For $|x - \pi| < 1 / 3$, the series
$\sum_{j=1}^{\infty} \frac{(-1)^{j+1}}{j \cdot 2^j} (e^{i(x - \pi)} - 1)^j$ sums (`HasSum`) to
$\log(1 - e^{ix}) - \log 2$ (Example 2, Eq. (7)). -/
theorem hasSum_log_one_sub_exp_series {x : ℝ} (hx : |x - Real.pi| < 1 / 3) :
    HasSum
      (fun m : ℕ ↦
        ((-1 : ℂ) ^ ((m + 1) + 1) / (((m + 1 : ℕ) : ℂ) * (2 : ℂ) ^ (m + 1))) *
          (Complex.exp (Complex.I * (x - Real.pi)) - 1) ^ (m + 1))
      (Complex.log (1 - Complex.exp (Complex.I * x)) - (Real.log 2 : ℂ)) := by
  have hfull := (hasSum_nat_add_iff' 1).mpr (hasSum_expTaylorTerm_log_one_sub_exp hx)
  simp only [Finset.sum_range_one, expTaylorTerm_zero] at hfull
  have ha_pi : Complex.log (1 - Complex.exp (Complex.I * Real.pi)) = (Real.log 2 : ℂ) := by
    have h1e : 1 - Complex.exp (Complex.I * Real.pi) = 2 := by
      rw [mul_comm, Complex.exp_pi_mul_I]; norm_num
    rw [h1e]
    simp [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  rw [ha_pi] at hfull
  refine hfull.congr_fun fun m ↦ ?_
  rw [expTaylorTerm_def, iterExpDeriv_log_one_sub_exp_pi (m + 1)]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    Nat.factorial_succ]
  have hm_fac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : (((m + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have h2 : (2 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  field_simp [hm_fac, hm1, h2]

/-- `tsum` formulation of `hasSum_log_one_sub_exp_series` for $|x - \pi| < 1 / 3$:
$\log(1 - e^{ix}) = \log 2 +
\sum_{m=0}^{\infty} \frac{(-1)^{(m+1)+1}}{(m + 1) \cdot 2^{m+1}} (e^{i(x - \pi)} - 1)^{m+1}$. -/
theorem log_one_sub_exp_eq_log_two_add_tsum {x : ℝ} (hx : |x - Real.pi| < 1 / 3) :
    Complex.log (1 - Complex.exp (Complex.I * x)) =
      (Real.log 2 : ℂ) +
        ∑' m : ℕ,
          ((-1 : ℂ) ^ ((m + 1) + 1) / (((m + 1 : ℕ) : ℂ) * (2 : ℂ) ^ (m + 1))) *
            (Complex.exp (Complex.I * (x - Real.pi)) - 1) ^ (m + 1) := by
  rw [(hasSum_log_one_sub_exp_series hx).tsum_eq]
  ring

end LogOneMinusExpSeries

end

end

end Papers.arxiv_2212_03171
