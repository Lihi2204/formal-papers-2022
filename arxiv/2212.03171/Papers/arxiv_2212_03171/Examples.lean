module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André Pedroso Kowacs, "Exponential Taylor Series", arXiv:2212.03171 (v1),
https://arxiv.org/abs/2212.03171. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_03171.Operators
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Worked One-Dimensional Exponential Taylor Series Examples (`arXiv:2212.03171v1`)

This module formalizes the worked one-dimensional exponential Taylor series expansions from
Example 1 and the linear/logarithmic part of Example 2 in `arXiv:2212.03171v1`:
1. The $1$-periodic exponential Taylor expansion of $\cos(2\pi x)$ for $\lambda = 2\pi i$ centered
   at $x_0 = 0$ on $|x| < 1 / 6$.
2. The exponential Taylor expansions of the linear function $a(x) = x$ for $\lambda = 2\pi i$ on
   $|x| \le 1 / 6$ (ordered partial sums) and $|x| < 1 / 6$ (unconditional `HasSum`), and for
   $\lambda = \log k$ ($1 < k \in \mathbb{N}$) on $k^x - 1 < 1$, together with the specialization
   at $x = -1$ yielding $\sum_{j=1}^{\infty} \frac{1}{j}\left(\frac{k-1}{k}\right)^j = \log k$.

The Stirling-number infinite series identities from the second half of Example 2 and the disproof of
the alternating-sign formula on line 151 live in `Papers.«arxiv-2212.03171».StirlingSeries`.

## Main declarations

- `iterExpDeriv_cos_two_pi`, `hasSum_cos_two_pi_exp_series`, `cos_two_pi_eq_one_add_tsum`,
  `hasSum_expTaylorTerm_cos_two_pi`: iterated $(2\pi i)$-exponential derivatives of
  $t \mapsto \cos(2\pi t)$ and convergence of the $1$-periodic cosine expansion for $|x| < 1 / 6$.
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

- `main.tex` (`arXiv:2212.03171v1`):
  - Example 1 (lines 107–117): `iterExpDeriv_cos_two_pi`, `hasSum_cos_two_pi_exp_series`,
    `cos_two_pi_eq_one_add_tsum`, `hasSum_expTaylorTerm_cos_two_pi`.
  - Example 2, linear function with $\lambda = 2\pi i$ (lines 127–135): `iterExpDeriv_ofReal_id`,
    `iterExpDeriv_ofReal_id_two_pi_I`, `tendsto_sum_id_two_pi_I_of_abs_le_div_six`,
    `hasSum_id_two_pi_I_of_abs_lt_div_six`, `hasSum_expTaylorTerm_id_two_pi_I_of_abs_lt_div_six`.
  - Example 2, linear function with $\lambda = \log k$ (lines 137–146):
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

end

end

end Papers.arxiv_2212_03171
