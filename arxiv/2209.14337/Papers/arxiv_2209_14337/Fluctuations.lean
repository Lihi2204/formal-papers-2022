module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Qian, "Internal Energy, Fundamental
   Thermodynamic Relation, and Gibbs' Ensemble Theory as Laws of Statistical Counting",
   arXiv:2209.14337 (v1), https://arxiv.org/abs/2209.14337, DOI:
   https://doi.org/10.3390/e26121091. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14337.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Second-Order Neg-Entropy Fluctuations and Multinomial Frequency Covariances

This module formalizes the second-order Taylor approximation of the simplex neg-entropy
$\Phi(\hat{\nu}; \pi)$ around an interior prior $\pi$ and the exact multinomial frequency
expectations, variances, and covariances (`arXiv:2209.14337v1`, Eq. `\label{equation17}` and
lines 279–293):

* `klFun_one_add_sub_half_sq_abs_le`: local cubic remainder bound
  $|\mathrm{klFun}(1 + u) - u^2 / 2| \le |u|^3$ for $|u| \le 1/2$.
* `simplexNegEntropy_second_order_bound`: second-order Taylor bound for $\Phi(\hat{\nu}; p)$
  around an interior prior $p$ when $|\hat{\nu}_i - p_i| \le p_i / 2$ for every state $i$.
* `exp_neg_mul_simplexNegEntropy_second_order_bound`: quantitative Gaussian approximation bound
  for $e^{-N \Phi(\hat{\nu}; p)}$ on nonpositive exponents.
* `simplex_cross_quadratic_eq`: algebraic equivalence between the multinomial inverse-covariance
  quadratic form and the diagonal Pearson $\chi^2$ quadratic form on $\mathscr{M}_n$.
* `sum_countingSimplex_multinomialProb`, `multinomial_freq_expectation`,
  `multinomial_freq_variance`, and `multinomial_freq_covariance`: normalization on $\Delta_N$ and
  the exact moments $\mathbb{E}[\hat{\nu}_i] = p_i$, $\mathrm{Var}[\hat{\nu}_i] = p_i(1 - p_i)/N$,
  and $\mathrm{Cov}[\hat{\nu}_i, \hat{\nu}_j] = -p_i p_j / N$ ($i \ne j$) for $N \ge 1$.

## Source correspondence

* `main.tex`: Eq. `\label{equation17}` and Discussion lines 279–293.

## Formalization notes

* Line 287 of `arXiv:2209.14337v1` omits the factor $\frac{1}{2}$ in the quadratic Taylor
  approximation $\Phi(\hat{\nu}; \pi) \approx \frac{1}{2} \sum_i (\hat{\nu}_i - \pi_i)^2 / \pi_i$;
  `simplexNegEntropy_second_order_bound` and `exp_neg_mul_simplexNegEntropy_second_order_bound`
  establish the exact second-order bounds with $\frac{1}{2}$.
-/

public section

open Finset InformationTheory Real
open scoped BigOperators

namespace Papers.arxiv_2209_14337

/-! ### Second-order Taylor expansion around an interior prior -/

private lemma hasDerivAt_klFun_one_add_sub_half_sq {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s ↦ klFun (1 + s) - s ^ 2 / 2) (Real.log (1 + t) - t) t := by
  have hkl : HasDerivAt (fun s ↦ klFun (1 + s)) (Real.log (1 + t)) t := by
    simpa [Function.comp_def] using
      (hasDerivAt_klFun (by linarith : 1 + t ≠ 0)).comp t ((hasDerivAt_id t).const_add 1)
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
  exact hkl.sub hsq

private lemma log_one_add_bounds {t : ℝ} (ht : -1 < t) :
    -t ^ 2 / (1 + t) ≤ Real.log (1 + t) - t ∧ Real.log (1 + t) - t ≤ 0 := by
  have h1t : 0 < 1 + t := by linarith
  have hup := Real.log_le_sub_one_of_pos h1t
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
  rw [Real.log_inv] at hinv
  have hid : 1 - (1 + t)⁻¹ - t = -t ^ 2 / (1 + t) := by field_simp [h1t.ne']; ring
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_klFun_cubic_upper {c t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s ↦ klFun (1 + s) - s ^ 2 / 2 + c * s ^ 3 / 3)
      (Real.log (1 + t) - t + c * t ^ 2) t := by
  refine (hasDerivAt_klFun_one_add_sub_half_sq ht).add ?_
  convert ((hasDerivAt_pow 3 t).const_mul c).div_const 3 using 1; ring

/-- Second-order Taylor remainder bound for `klFun (1 + u)` near `u = 0`:
for $|u| \le 1/2$, $|\mathrm{klFun}(1 + u) - u^2 / 2| \le |u|^3$. -/
theorem klFun_one_add_sub_half_sq_abs_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |klFun (1 + u) - u ^ 2 / 2| ≤ |u| ^ 3 := by
  let f : ℝ → ℝ := fun t ↦ klFun (1 + t) - t ^ 2 / 2
  have hf0 : f 0 = 0 := by simp [f, klFun_one]
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hf_anti : AntitoneOn f (Set.Ioo (-1) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo (-1) 1) hf_cont.continuousOn
      (fun x hx ↦ (hasDerivAt_klFun_one_add_sub_half_sq (interior_subset hx).1
        ).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_)
    have hx' := (interior_subset hx).1
    rw [(hasDerivAt_klFun_one_add_sub_half_sq hx').deriv]
    exact (log_one_add_bounds hx').2
  rcases abs_le.mp hu with ⟨hu_low, hu_high⟩
  rcases le_total 0 u with hu_nn | hu_np
  · have hup : f u ≤ 0 := hf0 ▸ hf_anti ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hu_nn
    let g : ℝ → ℝ := fun t ↦ klFun (1 + t) - t ^ 2 / 2 + 1 * t ^ 3 / 3
    have hg0 : g 0 = 0 := by simp [g, klFun_one]
    have hg_cont : Continuous g := by unfold g; fun_prop
    have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hg_cont.continuousOn
        (fun x hx ↦ (hasDerivAt_klFun_cubic_upper (by have := (interior_subset hx).1; linarith)
          ).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_)
      have hx_mem := interior_subset hx
      have hx' : -1 < x := by have := hx_mem.1; linarith
      rw [(hasDerivAt_klFun_cubic_upper hx').deriv]
      have hlow := (log_one_add_bounds hx').1
      have h1x : 0 < 1 + x := by linarith
      have hsq_le : -x ^ 2 ≤ -x ^ 2 / (1 + x) := by
        rw [le_div_iff₀ h1x]; nlinarith [hx_mem.1, sq_nonneg x]
      linarith
    have hlow : -(u ^ 3 / 3) ≤ f u := by
      have : g 0 ≤ g u := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hu_nn, hu_high⟩ hu_nn
      simp only [g, hg0] at this; dsimp only [f]; linarith
    rw [abs_of_nonpos hup, abs_of_nonneg hu_nn]
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu_nn 3
    linarith
  · have hlow : 0 ≤ f u := hf0 ▸ hf_anti ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hu_np
    let g : ℝ → ℝ := fun t ↦ klFun (1 + t) - t ^ 2 / 2 + 2 * t ^ 3 / 3
    have hg0 : g 0 = 0 := by simp [g, klFun_one]
    have hg_cont : Continuous g := by unfold g; fun_prop
    have hg_mono : MonotoneOn g (Set.Icc (-1 / 2) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2) 0) hg_cont.continuousOn
        (fun x hx ↦ (hasDerivAt_klFun_cubic_upper (by have := (interior_subset hx).1; linarith)
          ).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_)
      have hx_mem := interior_subset hx
      have hx' : -1 < x := by have := hx_mem.1; linarith
      rw [(hasDerivAt_klFun_cubic_upper hx').deriv]
      have hlow := (log_one_add_bounds hx').1
      have h1x : 0 < 1 + x := by linarith
      have hhalf : 1 / 2 ≤ 1 + x := by have := hx_mem.1; linarith
      have hsq_le : -2 * x ^ 2 ≤ -x ^ 2 / (1 + x) := by
        rw [le_div_iff₀ h1x]; nlinarith [sq_nonneg x]
      linarith
    have hup : f u ≤ -(2 * u ^ 3 / 3) := by
      have : g u ≤ g 0 := hg_mono ⟨by linarith, hu_np⟩ ⟨by norm_num, le_rfl⟩ hu_np
      simp only [g, hg0] at this; dsimp only [f]; linarith
    rw [abs_of_nonneg hlow, abs_of_nonpos hu_np]
    have hu3 : 0 ≤ (-u) ^ 3 := pow_nonneg (neg_nonneg.mpr hu_np) 3
    have hneg_cube : (-u) ^ 3 = -u ^ 3 := by ring
    linarith

/-- Second-order Taylor approximation bound for $\Phi(\hat{\nu}; p)$ around $p$:
when $|\hat{\nu}_i - p_i| \le p_i / 2$ for every state $i$,
$\left|\Phi(\hat{\nu}; p) - \frac{1}{2}\sum_{i=0}^n \frac{(\hat{\nu}_i - p_i)^2}{p_i}\right|
\le \sum_{i=0}^n \frac{|\hat{\nu}_i - p_i|^3}{p_i^2}$. -/
theorem simplexNegEntropy_second_order_bound {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (ν : ProbSimplex n)
    (hclose : ∀ i : Fin (n + 1), |ν.weights i - p.weights i| ≤ p.weights i / 2) :
    |simplexNegEntropy p ν -
        (1 / 2) * ∑ i : Fin (n + 1), (ν.weights i - p.weights i) ^ 2 / p.weights i| ≤
      ∑ i : Fin (n + 1), |ν.weights i - p.weights i| ^ 3 / p.weights i ^ 2 := by
  rw [simplexNegEntropy_eq_sum_klFun hp ν, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hpi : 0 < p.weights i := hp i
  let u : ℝ := (ν.weights i - p.weights i) / p.weights i
  have hu_one : 1 + u = ν.weights i / p.weights i := by
    simp only [u]; field_simp [hpi.ne']; ring
  have hu_abs : |u| ≤ 1 / 2 := by
    simp only [u, abs_div, abs_of_pos hpi]; rw [div_le_iff₀ hpi]; linarith [hclose i]
  have hquad : (1 / 2) * ((ν.weights i - p.weights i) ^ 2 / p.weights i) =
      p.weights i * (u ^ 2 / 2) := by
    simp only [u]; field_simp [hpi.ne']
  have hcub : |ν.weights i - p.weights i| ^ 3 / p.weights i ^ 2 = p.weights i * |u| ^ 3 := by
    simp only [u, abs_div, abs_of_pos hpi, div_pow]; field_simp [hpi.ne']
  rw [← hu_one, hquad, ← mul_sub, abs_mul, abs_of_pos hpi, hcub]
  exact mul_le_mul_of_nonneg_left (klFun_one_add_sub_half_sq_abs_le hu_abs) hpi.le

private lemma abs_exp_sub_exp_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have hstep : ∀ {x y : ℝ}, y ≤ x → x ≤ 0 → Real.exp x - Real.exp y ≤ x - y := by
    intro x y hyx hx0
    have h1 : 1 - (x - y) ≤ Real.exp (-(x - y)) := Real.one_sub_le_exp_neg (x - y)
    have h2 : Real.exp y = Real.exp x * Real.exp (-(x - y)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp x * (1 - (x - y)) ≤ Real.exp x * Real.exp (-(x - y)) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    have h4 : Real.exp x * (x - y) ≤ 1 * (x - y) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hx0) (sub_nonneg.mpr hyx)
    linarith
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hstep hba ha
  · rw [abs_sub_comm, abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hstep hab hb

/-- Quantitative Gaussian approximation bound for $e^{-N \Phi(\hat{\nu}; p)}$ near an interior
prior $p$ (Eq. `\label{equation17}` and lines 285–290 of `main.tex`): when
$|\hat{\nu}_i - p_i| \le p_i / 2$ for every state $i$,
$\left|e^{-N \Phi(\hat{\nu}; p)} -
  \exp\!\left(-\frac{N}{2}\sum_{i=0}^n \frac{(\hat{\nu}_i - p_i)^2}{p_i}\right)\right|
\le N \sum_{i=0}^n \frac{|\hat{\nu}_i - p_i|^3}{p_i^2}$. -/
theorem exp_neg_mul_simplexNegEntropy_second_order_bound {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (N : ℕ) (ν : ProbSimplex n)
    (hclose : ∀ i : Fin (n + 1), |ν.weights i - p.weights i| ≤ p.weights i / 2) :
    |Real.exp (-(N : ℝ) * simplexNegEntropy p ν) -
        Real.exp
          (-(N : ℝ) * ((1 / 2) * ∑ i : Fin (n + 1),
            (ν.weights i - p.weights i) ^ 2 / p.weights i))| ≤
      (N : ℝ) * ∑ i : Fin (n + 1), |ν.weights i - p.weights i| ^ 3 / p.weights i ^ 2 := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hexp1 : -(N : ℝ) * simplexNegEntropy p ν ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hN) (simplexNegEntropy_nonneg hp ν)
  let quad : ℝ := (1 / 2) * ∑ i : Fin (n + 1), (ν.weights i - p.weights i) ^ 2 / p.weights i
  have hquad_nonneg : 0 ≤ quad :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hp i).le)
  have hexp2 : -(N : ℝ) * quad ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hN) hquad_nonneg
  have hdiff :
      -(N : ℝ) * simplexNegEntropy p ν - -(N : ℝ) * quad =
        -(N : ℝ) * (simplexNegEntropy p ν - quad) := by
    ring
  calc
    |Real.exp (-(N : ℝ) * simplexNegEntropy p ν) - Real.exp (-(N : ℝ) * quad)|
      ≤ |-(N : ℝ) * simplexNegEntropy p ν - -(N : ℝ) * quad| :=
        abs_exp_sub_exp_le_of_nonpos hexp1 hexp2
    _ = (N : ℝ) * |simplexNegEntropy p ν - quad| := by
        rw [hdiff, abs_mul, abs_neg, abs_of_nonneg hN]
    _ ≤ (N : ℝ) * ∑ i : Fin (n + 1), |ν.weights i - p.weights i| ^ 3 / p.weights i ^ 2 :=
        mul_le_mul_of_nonneg_left (simplexNegEntropy_second_order_bound hp ν hclose) hN

/-- Algebraic equivalence between the multinomial inverse-covariance quadratic form and the
diagonal Pearson $\chi^2$ quadratic form on the probability simplex $\mathscr{M}_n$. -/
theorem simplex_cross_quadratic_eq {n : ℕ} {p : ProbSimplex n}
    (hp : IsInteriorPrior p) (ν : ProbSimplex n) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ((ν.weights i - p.weights i) * ((if i = j then (1 : ℝ) else 0) - p.weights i) *
        (ν.weights j - p.weights j)) / p.weights i =
      ∑ i : Fin (n + 1), (ν.weights i - p.weights i) ^ 2 / p.weights i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : p.weights i ≠ 0 := (hp i).ne'
  rw [← Finset.sum_div, div_eq_div_iff hpi hpi]
  have hinner :
      ∑ j : Fin (n + 1),
        (ν.weights i - p.weights i) * ((if i = j then (1 : ℝ) else 0) - p.weights i) *
          (ν.weights j - p.weights j) =
        (ν.weights i - p.weights i) ^ 2 := by
    have hmul : ∀ j : Fin (n + 1),
        (ν.weights i - p.weights i) * ((if i = j then (1 : ℝ) else 0) - p.weights i) *
          (ν.weights j - p.weights j) =
        (ν.weights i - p.weights i) *
          (((if i = j then (1 : ℝ) else 0) - p.weights i) * (ν.weights j - p.weights j)) :=
      fun j ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ν.total_of_fintype, p.total_of_fintype, sub_self, mul_zero, sub_zero]
    ring
  rw [hinner]

/-! ### Multinomial frequency expectations, variances, and covariances -/

/-- Normalization of the multinomial distribution on the counting simplex $\Delta_N$:
$\sum_{\nu \in \Delta_N} P^{(N)}(\nu) = 1$. -/
theorem sum_countingSimplex_multinomialProb {n : ℕ} (p : ProbSimplex n) (N : ℕ) :
    ∑ ν ∈ countingSimplex n N, multinomialProb p N ν = 1 := by
  have hpi_eq : Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) N = countingSimplex n N := by
    ext ν; simp [Finset.mem_piAntidiag, mem_countingSimplex_iff]
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin (n + 1)))
    (fun i ↦ p.weights i) N
  rw [p.total_of_fintype, one_pow, hpi_eq] at hpow
  rw [hpow]
  exact Finset.sum_congr rfl fun ν hν ↦
    multinomialProb_of_sum_eq p (mem_countingSimplex_iff.mp hν)

private lemma sum_countingSimplex_zero_of_coord_zero {n : ℕ} (i : Fin (n + 1))
    (f : (Fin (n + 1) → ℕ) → ℝ) (hf0 : ∀ ν, ν i = 0 → f ν = 0) :
    ∑ ν ∈ countingSimplex n 0, f ν = 0 := by
  refine Finset.sum_eq_zero fun ν hν ↦ hf0 ν ?_
  have hsum0 : ∑ k : Fin (n + 1), ν k = 0 := mem_countingSimplex_iff.mp hν
  exact Nat.eq_zero_of_le_zero
    (hsum0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

private lemma sum_update_nat {n : ℕ} (μ : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (c : ℕ) :
    ∑ k : Fin (n + 1), Function.update μ i c k =
      c + (∑ k : Fin (n + 1), μ k - μ i) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  have herase : ∑ k ∈ Finset.univ.erase i, Function.update μ i c k =
      ∑ k ∈ Finset.univ.erase i, μ k :=
    Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ μ
  have hsplit := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i)
  rw [herase]; omega

private lemma multinomialProb_shift_mul {n : ℕ} (p : ProbSimplex n) (M : ℕ)
    (i : Fin (n + 1)) {μ : Fin (n + 1) → ℕ} (hμ : μ ∈ countingSimplex n M) :
    multinomialProb p (M + 1) (Function.update μ i (μ i + 1)) *
        ((Function.update μ i (μ i + 1) i : ℕ) : ℝ) =
      ((M + 1 : ℝ) * p.weights i) * multinomialProb p M μ := by
  have hsum_μ : ∑ k : Fin (n + 1), μ k = M := mem_countingSimplex_iff.mp hμ
  have hle : μ i ≤ M := hsum_μ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hsum_upd : ∑ k : Fin (n + 1), Function.update μ i (μ i + 1) k = M + 1 := by
    rw [sum_update_nat, hsum_μ]; omega
  rw [multinomialProb_of_sum_eq p hsum_upd, multinomialProb_of_sum_eq p hsum_μ,
    Function.update_self]
  have hcoeff : Nat.multinomial Finset.univ (Function.update μ i (μ i + 1)) * (μ i + 1) =
      (M + 1) * Nat.multinomial Finset.univ μ := by
    have hpos :
        0 < Nat.factorial (μ i) * ∏ k ∈ Finset.univ.erase i, Nat.factorial (μ k) :=
      Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun k _ ↦ Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_left hpos
    have hspec1 := Nat.multinomial_spec Finset.univ (Function.update μ i (μ i + 1))
    have hspec2 := Nat.multinomial_spec Finset.univ μ
    rw [hsum_upd] at hspec1; rw [hsum_μ] at hspec2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self] at hspec1
    have herase : ∏ k ∈ Finset.univ.erase i, Nat.factorial (Function.update μ i (μ i + 1) k) =
        ∏ k ∈ Finset.univ.erase i, Nat.factorial (μ k) :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk) _ μ]
    rw [herase, Nat.factorial_succ] at hspec1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at hspec2
    calc
      (Nat.factorial (μ i) * ∏ k ∈ Finset.univ.erase i, Nat.factorial (μ k)) *
          (Nat.multinomial Finset.univ (Function.update μ i (μ i + 1)) * (μ i + 1))
        = ((μ i + 1) * Nat.factorial (μ i) * ∏ k ∈ Finset.univ.erase i, Nat.factorial (μ k)) *
            Nat.multinomial Finset.univ (Function.update μ i (μ i + 1)) := by ring
      _ = Nat.factorial (M + 1) := hspec1
      _ = (M + 1) * Nat.factorial M := Nat.factorial_succ M
      _ = (M + 1) * ((Nat.factorial (μ i) * ∏ k ∈ Finset.univ.erase i, Nat.factorial (μ k)) *
            Nat.multinomial Finset.univ μ) := by rw [hspec2]
      _ = (Nat.factorial (μ i) * ∏ k ∈ Finset.univ.erase i, Nat.factorial (μ k)) *
            ((M + 1) * Nat.multinomial Finset.univ μ) := by ring
  have hprod : ∏ k : Fin (n + 1), p.weights k ^ Function.update μ i (μ i + 1) k =
      p.weights i * ∏ k : Fin (n + 1), p.weights k ^ μ k := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      pow_succ',
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ p.weights k ^ μ k) (Finset.mem_univ i)]
    have herase : ∏ k ∈ Finset.univ.erase i, p.weights k ^ Function.update μ i (μ i + 1) k =
        ∏ k ∈ Finset.univ.erase i, p.weights k ^ μ k :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk) _ μ]
    rw [herase]; ring
  have hcoeff_real : (Nat.multinomial Finset.univ (Function.update μ i (μ i + 1)) : ℝ) *
      ((μ i + 1 : ℕ) : ℝ) = (M + 1 : ℝ) * (Nat.multinomial Finset.univ μ : ℝ) := by
    exact_mod_cast hcoeff
  rw [mul_right_comm _ _ ((μ i + 1 : ℕ) : ℝ), hcoeff_real, hprod]; ring

private lemma sum_countingSimplex_shift {n : ℕ} (M : ℕ) (i : Fin (n + 1))
    (f : (Fin (n + 1) → ℕ) → ℝ) (hf0 : ∀ ν, ν i = 0 → f ν = 0) :
    ∑ ν ∈ countingSimplex n (M + 1), f ν =
      ∑ μ ∈ countingSimplex n M, f (Function.update μ i (μ i + 1)) := by
  let S_pos := (countingSimplex n (M + 1)).filter fun ν ↦ ν i ≠ 0
  have hfilt : ∑ ν ∈ countingSimplex n (M + 1), f ν = ∑ ν ∈ S_pos, f ν := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ν _ hnot ↦ ?_
    simp only [S_pos, Finset.mem_filter, not_and, Classical.not_not] at hnot
    exact hf0 ν (hnot ‹_›)
  rw [hfilt]; symm
  refine Finset.sum_nbij (fun μ ↦ Function.update μ i (μ i + 1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro μ hμ
    have hsum_μ : ∑ k : Fin (n + 1), μ k = M := mem_countingSimplex_iff.mp hμ
    have hle : μ i ≤ M :=
      hsum_μ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simp only [S_pos, Finset.mem_filter, mem_countingSimplex_iff, Function.update_self, ne_eq,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, and_true, sum_update_nat,
      hsum_μ]
    omega
  · intro μ₁ _ μ₂ _ heq
    ext k
    have hk := congrFun heq k
    by_cases hki : k = i
    · subst hki; simp only [Function.update_self] at hk; omega
    · simpa [Function.update_of_ne hki] using hk
  · intro ν hν
    rw [Finset.mem_coe] at hν
    simp only [S_pos, Finset.mem_filter, mem_countingSimplex_iff] at hν
    have hνi : 1 ≤ ν i := Nat.one_le_iff_ne_zero.mpr hν.2
    refine ⟨Function.update ν i (ν i - 1), ?_, ?_⟩
    · have hle : ν i ≤ M + 1 :=
        hν.1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [Finset.mem_coe, mem_countingSimplex_iff, sum_update_nat, hν.1]
      omega
    · ext k
      by_cases hki : k = i
      · subst hki; simp only [Function.update_self]; omega
      · simp [Function.update_of_ne hki]

private lemma multinomial_count_expectation {n : ℕ} (p : ProbSimplex n) (N : ℕ)
    (i : Fin (n + 1)) :
    ∑ ν ∈ countingSimplex n N, multinomialProb p N ν * (ν i : ℝ) = (N : ℝ) * p.weights i := by
  rcases N with _ | M
  · simpa using sum_countingSimplex_zero_of_coord_zero i _ (fun ν h0 ↦ by simp [h0])
  · rw [sum_countingSimplex_shift M i _ (fun ν h0 ↦ by simp [h0]),
      Finset.sum_congr rfl fun μ hμ ↦ multinomialProb_shift_mul p M i hμ,
      ← Finset.mul_sum, sum_countingSimplex_multinomialProb p M, mul_one]
    push_cast; rfl

private lemma multinomial_count_falling_sq {n : ℕ} (p : ProbSimplex n) (N : ℕ)
    (i : Fin (n + 1)) :
    ∑ ν ∈ countingSimplex n N, multinomialProb p N ν * ((ν i : ℝ) * ((ν i : ℝ) - 1)) =
      (N : ℝ) * ((N : ℝ) - 1) * p.weights i ^ 2 := by
  rcases N with _ | M
  · simpa using sum_countingSimplex_zero_of_coord_zero i _ (fun ν h0 ↦ by simp [h0])
  · rw [sum_countingSimplex_shift M i _ (fun ν h0 ↦ by simp [h0])]
    have hterm : ∀ μ ∈ countingSimplex n M,
        multinomialProb p (M + 1) (Function.update μ i (μ i + 1)) *
            ((Function.update μ i (μ i + 1) i : ℝ) *
              ((Function.update μ i (μ i + 1) i : ℝ) - 1)) =
          ((M + 1 : ℝ) * p.weights i) * (multinomialProb p M μ * (μ i : ℝ)) := by
      intro μ hμ
      have h1 := multinomialProb_shift_mul p M i hμ
      have hupd : (Function.update μ i (μ i + 1) i : ℝ) = (μ i : ℝ) + 1 := by simp
      rw [← mul_assoc _ ((Function.update μ i (μ i + 1) i : ℕ) : ℝ), h1, hupd]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, multinomial_count_expectation p M i]
    push_cast; ring

private lemma multinomial_count_mul_of_ne {n : ℕ} (p : ProbSimplex n) (N : ℕ)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∑ ν ∈ countingSimplex n N, multinomialProb p N ν * ((ν i : ℝ) * (ν j : ℝ)) =
      (N : ℝ) * ((N : ℝ) - 1) * p.weights i * p.weights j := by
  rcases N with _ | M
  · simpa using sum_countingSimplex_zero_of_coord_zero i _ (fun ν h0 ↦ by simp [h0])
  · rw [sum_countingSimplex_shift M i _ (fun ν h0 ↦ by simp [h0])]
    have hterm : ∀ μ ∈ countingSimplex n M,
        multinomialProb p (M + 1) (Function.update μ i (μ i + 1)) *
            ((Function.update μ i (μ i + 1) i : ℝ) *
              (Function.update μ i (μ i + 1) j : ℝ)) =
          ((M + 1 : ℝ) * p.weights i) * (multinomialProb p M μ * (μ j : ℝ)) := by
      intro μ hμ
      have h1 := multinomialProb_shift_mul p M i hμ
      have hupdj : (Function.update μ i (μ i + 1) j : ℝ) = (μ j : ℝ) := by
        simp [Function.update_of_ne hij.symm]
      rw [← mul_assoc _ ((Function.update μ i (μ i + 1) i : ℕ) : ℝ), h1, hupdj]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, multinomial_count_expectation p M j]
    push_cast; ring

/-- Expectation of the empirical frequency $\hat{\nu}_i = \nu_i / N$ under the multinomial
distribution $P^{(N)}$: $\mathbb{E}[\hat{\nu}_i] = p_i$. -/
theorem multinomial_freq_expectation {n : ℕ} (p : ProbSimplex n) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin (n + 1)) :
    ∑ ν ∈ countingSimplex n N, multinomialProb p N ν * ((ν i : ℝ) / (N : ℝ)) = p.weights i := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ∀ ν : Fin (n + 1) → ℕ,
      multinomialProb p N ν * ((ν i : ℝ) / (N : ℝ)) =
        (multinomialProb p N ν * (ν i : ℝ)) / (N : ℝ) := fun ν ↦ by ring
  simp_rw [hrew, ← Finset.sum_div, multinomial_count_expectation p N i]
  exact mul_div_cancel_left₀ _ hN_ne

/-- Variance of the empirical frequency $\hat{\nu}_i = \nu_i / N$ under the multinomial
distribution $P^{(N)}$: $\mathrm{Var}[\hat{\nu}_i] = p_i(1 - p_i)/N$. -/
theorem multinomial_freq_variance {n : ℕ} (p : ProbSimplex n) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin (n + 1)) :
    ∑ ν ∈ countingSimplex n N, multinomialProb p N ν * ((ν i : ℝ) / (N : ℝ) - p.weights i) ^ 2 =
      p.weights i * (1 - p.weights i) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ ν : Fin (n + 1) → ℕ,
      multinomialProb p N ν * ((ν i : ℝ) / (N : ℝ) - p.weights i) ^ 2 =
        (multinomialProb p N ν * ((ν i : ℝ) * ((ν i : ℝ) - 1))) / (N : ℝ) ^ 2 +
          ((1 - 2 * (N : ℝ) * p.weights i) / (N : ℝ) ^ 2) *
            (multinomialProb p N ν * (ν i : ℝ)) +
          p.weights i ^ 2 * multinomialProb p N ν := fun ν ↦ by field_simp [hN_ne]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  rw [multinomial_count_falling_sq p N i, multinomial_count_expectation p N i,
    sum_countingSimplex_multinomialProb p N]
  field_simp [hN_ne]; ring

/-- Off-diagonal covariance of the empirical frequencies $\hat{\nu}_i, \hat{\nu}_j$ ($i \ne j$)
under the multinomial distribution $P^{(N)}$:
$\mathrm{Cov}[\hat{\nu}_i, \hat{\nu}_j] = -p_i p_j / N$. -/
theorem multinomial_freq_covariance {n : ℕ} (p : ProbSimplex n) {N : ℕ} (hN : 1 ≤ N)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∑ ν ∈ countingSimplex n N,
      multinomialProb p N ν * (((ν i : ℝ) / (N : ℝ) - p.weights i) *
        ((ν j : ℝ) / (N : ℝ) - p.weights j)) =
      -(p.weights i * p.weights j) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ ν : Fin (n + 1) → ℕ,
      multinomialProb p N ν * (((ν i : ℝ) / (N : ℝ) - p.weights i) *
        ((ν j : ℝ) / (N : ℝ) - p.weights j)) =
        (multinomialProb p N ν * ((ν i : ℝ) * (ν j : ℝ))) / (N : ℝ) ^ 2 -
          (p.weights j / (N : ℝ)) * (multinomialProb p N ν * (ν i : ℝ)) -
          (p.weights i / (N : ℝ)) * (multinomialProb p N ν * (ν j : ℝ)) +
          (p.weights i * p.weights j) * multinomialProb p N ν := fun ν ↦ by field_simp [hN_ne]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  rw [multinomial_count_mul_of_ne p N hij, multinomial_count_expectation p N i,
    multinomial_count_expectation p N j, sum_countingSimplex_multinomialProb p N]
  field_simp [hN_ne]; ring

end Papers.arxiv_2209_14337
