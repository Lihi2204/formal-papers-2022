module

public import Papers.arxiv_2211_06585.BaseDistributions
public import Papers.arxiv_2211_06585.HypoexponentialG

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Counterexamples for Source Statement Discrepancies

Provides compiling Lean counterexamples on genuine canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers for the typographical and parameter-convention discrepancies between
printed source formulas in `Amina.tex` (`arXiv:2211.06585v1`)
and the repaired mathematical statements documented in `Papers/arxiv-2211.06585/README.md`
(`## Formalization Notes`):

1. `weibull_mgf_table_counterexample`: Section 2.2, Definition 1 (`Amina.tex:184`) prints
   $\Phi(t) = \sum_{n=0}^\infty \frac{t^n k^n}{n!} \Gamma(\frac{1+n}{\lambda})$ instead of
   $\Gamma(1 + \frac{n}{\lambda})$.
2. `weibull_moment_table_counterexample`: Section 2.2, Definition 1 (`Amina.tex:186`) prints
   $E[X^n] = k^n \Gamma(1 + k/\lambda)$ instead of $k^n \Gamma(1 + n/\lambda)$.
3. `frechet_reliability_counterexample`: Section 2.2, Definition 2 (`Amina.tex:216-217`) prints
   $R(t) = \exp(-k (\exp((k/t)^\lambda - 1))^{-\lambda})$ instead of $1 - \exp(-(t/\lambda)^{-k})$.
4. `frechet_mgf_table_counterexample`: Section 2.2, Definition 2 (`Amina.tex:218`) prints a
   finite power-series MGF $\sum_{m=0}^\infty \frac{k^m t^m}{m!} \Gamma(\lambda_i - m/\lambda_i)$
   despite non-integrability of $e^{t x}$ for $t > 0$ (and mismatch at $t = 0$).
5. `frechet_moment_scale_counterexample`: Section 2.2, Definition 2 (`Amina.tex:219`) prints
   $E[X^n] = \Gamma(1 - n/k)$ omitting the scale factor $\lambda^n$.
6. `power_cdf_and_reliability_counterexample`: Section 2.2, Definition 4 (`Amina.tex:266, 272`)
   prints $F(t) = (t/k)^\lambda$ and $R(t) = k^\lambda t^\lambda$ instead of $(k t)^\lambda$
   and $1 - (k t)^\lambda$.
7. `minGumbel_cdf_and_reliability_counterexample`: Section 2.2, Definition 5 (`Amina.tex:302`)
   swaps $F(t)$ and $R(t)$ (with a minus sign in $R(t)$).
8. `minGumbel_mgf_sign_counterexample`: Section 2.2, Definition 5 (`Amina.tex:304`) prints
   $\Phi(t) = \Gamma(1 - \lambda t) e^{k t}$ instead of $\Gamma(1 + \lambda t) e^{k t}$.
9. `hazard_corollary_numerator_counterexample`: Section 3.1, Corollary 1 (`\label{hazard}`,
   `Amina.tex:465`) prints $F_{X_i}(t)$ instead of $f_{X_i}(t)$ in the numerator.
10. `mhw_theorem_moment_exponent_counterexample`: Section 5.1, Theorem (`\label{propw}`,
    `Amina.tex:942`) prints $E[Z^h] = \sum_{i=1}^n \frac{1}{PW_i} E[Y_i^k]$ with exponent $k$
    instead of $h$.
11. `mhw_corollary_shape_scale_swap_counterexample`: Section 5.1, Corollary (`Amina.tex:959`)
    swaps shape $k$ and scale $\lambda_i$ in $1 - e^{-(t/\lambda_i)^k}$ (single-component
    witness).
12. `mhw_corollary_two_comp_swap_counterexample`: Section 5.1, Corollary (`Amina.tex:959`)
    swaps shape $k$ and scale $\lambda_i$ in the full two-component MHW CDF sum.
13. `mht_corollary_shape_scale_swap_counterexample`: Section 5.3, Corollary (`Amina.tex:1084-1086`)
    swaps fixed scale $k$ and varying shapes $\lambda_i$ in $F_Z(t)$ (yielding $> 1$) and induces a
    signed density that takes negative values.
14. `mhg_corollary_cdf_counterexample`: Section 5.5, Corollary (`Amina.tex:1205-1208`) inherits
    the Gumbel CDF/reliability swap and prints $R_Z(t)$ in place of $F_Z(t)$.

## Source correspondence

* `Amina.tex` (`arXiv:2211.06585v1`), lines 184, 186, 216–219,
  266, 272, 302, 304, 465, 942, 959, 1084–1086, and 1205–1208; see
  `Papers/arxiv-2211.06585/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2211_06585

/-- **Erratum 1 (Section 2.2, Definition 1, line 186)**: For `weibullMeasure 1 1` (shape
$\lambda = 1$, scale $k = 1$) and moment order $n = 2$, the true $2$-nd moment is
$1^2 \Gamma(1 + 2/1) = 2$, whereas the printed expression $k^n \Gamma(1 + k/\lambda)$ evaluates
to $1^2 \Gamma(1 + 1/1) = 1 \neq 2$. -/
theorem weibull_moment_table_counterexample :
    (∫ x, x ^ 2 ∂TauCeti.Probability.weibullMeasure 1 1) ≠
      (1 : ℝ) ^ 2 * Real.Gamma (1 + 1 / 1) := by
  rw [moment_weibull_eq zero_lt_one zero_lt_one 2]
  have h2 : (1 : ℝ) + (2 : ℕ) / 1 = (2 : ℕ) + 1 := by norm_num
  have h1 : (1 : ℝ) + 1 / 1 = (1 : ℕ) + 1 := by norm_num
  rw [h2, h1, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  norm_num

/-- **Erratum 2 (Section 2.2, Definition 2, line 219)**: For `frechetScaleMeasure 2 2` (shape
$k = 2$, scale $\lambda = 2$) and $n = 1$, the true first moment is
$2^1 \Gamma(1 - 1/2) = 2\Gamma(1/2)$, whereas the printed formula $\Gamma(1 - n/k)$ omits the
scale factor $\lambda^n = 2$ and evaluates to $\Gamma(1/2) \neq 2\Gamma(1/2)$. -/
theorem frechet_moment_scale_counterexample :
    (∫ x, x ^ 1 ∂frechetScaleMeasure 2 2) ≠ Real.Gamma (1 - (1 : ℝ) / 2) := by
  rw [moment_frechet_eq (by norm_num) (by norm_num) (by norm_num)]
  have hpos : 0 < Real.Gamma (1 - (1 : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by norm_num)
  linarith

/-- **Erratum 3 (Section 2.2, Definition 4, lines 266 & 272)**: For `powerMeasure 2 1`
($k = 2$, $\lambda = 1$) at $t = 1/4 \in (0, 1/2)$, the true CDF is $(2 \cdot (1/4))^1 = 1/2$,
whereas the printed formula $(t/k)^\lambda$ gives $(1/4)/2 = 1/8 \neq 1/2$. -/
theorem power_cdf_and_reliability_counterexample :
    cdf (powerMeasure 2 1) (1 / 4) ≠ ((1 / 4 : ℝ) / 2) ^ (1 : ℝ) ∧
      survivalFun (powerMeasure 2 1) (1 / 8) ≠ (2 : ℝ) ^ (1 : ℝ) * (1 / 8 : ℝ) ^ (1 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [cdf_powerMeasure_eq (by norm_num) one_pos (1 / 4)]
    norm_num
  · rw [survivalFun_powerMeasure_eq (by norm_num) one_pos (by norm_num) (by norm_num)]
    norm_num

/-- **Erratum 4 (Section 2.2, Definition 5, line 302)**: For `minGumbelMeasure 0 1` ($k = 0$,
$\lambda = 1$) at $t = 0$, the true CDF is $1 - e^{-1}$ and the true reliability is $e^{-1}$,
whereas the printed formulas give $e^{-1} \neq 1 - e^{-1}$ and $-e^{-1} \neq e^{-1}$. -/
theorem minGumbel_cdf_and_reliability_counterexample :
    cdf (minGumbelMeasure 0 1) 0 ≠ Real.exp (-Real.exp ((0 - 0) / 1)) ∧
      survivalFun (minGumbelMeasure 0 1) 0 ≠ -Real.exp (-Real.exp ((0 - 0) / 1)) := by
  rw [cdf_minGumbel_eq one_pos 0 0, survivalFun_minGumbel_eq one_pos 0 0]
  have hexp_pos : 0 < Real.exp (-Real.exp ((0 - 0) / 1)) := Real.exp_pos _
  have hexp_lt : Real.exp (-Real.exp ((0 - 0) / 1)) < 1 / 2 := by
    have h1 : -Real.exp ((0 - 0) / 1) = -1 := by norm_num
    rw [h1, Real.exp_neg, one_div]
    have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    exact inv_strictAnti₀ (by norm_num) he
  refine ⟨by linarith, by linarith⟩

/-- **Erratum 5 (Section 3.1, Corollary `\label{hazard}`, line 465)**: For a single exponential
component `expMeasure 2` ($A_0 = 1$) at $t = 1$, the true hazard rate is
$f(1) / R(1) = 2$, whereas the printed numerator ratio $F(1) / R(1)$ equals $e^2 - 1 \neq 2$. -/
theorem hazard_corollary_numerator_counterexample :
    exponentialPDFReal 2 1 / survivalFun (expMeasure 2) 1 ≠
      cdf (expMeasure 2) 1 / survivalFun (expMeasure 2) 1 := by
  have hpdf : exponentialPDFReal 2 1 = 2 * Real.exp (-2) := by
    unfold exponentialPDFReal
    rw [gammaPDFReal, ite_eq_left zero_le_one]
    simp [mul_comm]
  have hcdf : cdf (expMeasure 2) 1 = 1 - Real.exp (-2) := by
    rw [cdf_expMeasure_eq (by norm_num) 1, ite_eq_left zero_le_one]
    norm_num
  have hsurv : survivalFun (expMeasure 2) 1 = Real.exp (-2) := by
    rw [survivalFun_def, hcdf]
    ring
  rw [hpdf, hcdf, hsurv]
  have hne : Real.exp (-2) ≠ 0 := Real.exp_ne_zero _
  intro heq
  have hmul := (div_left_inj₀ hne).mp heq
  have he2 : (4 : ℝ) < Real.exp 2 := by
    have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ < (Real.exp 1) ^ 2 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hlt : Real.exp (-2) < 1 / 4 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) he2
  linarith

/-- **Erratum 6 (Section 5.1, Corollary, line 959)**: For `weibullMeasure 2 1` (shape $k = 2$,
scale $\lambda_0 = 1$) at $t = 2$, the true CDF is $1 - e^{-(2/1)^2} = 1 - e^{-4}$, whereas the
shape/scale-swapped expression $1 - e^{-(2/2)^1} = 1 - e^{-1} \neq 1 - e^{-4}$. -/
theorem mhw_corollary_shape_scale_swap_counterexample :
    cdf (TauCeti.Probability.weibullMeasure 2 1) 2 ≠
      1 - Real.exp (-((2 / 2 : ℝ) ^ (1 : ℝ))) := by
  rw [cdf_weibull_eq (by norm_num) one_pos (by norm_num)]
  intro heq
  have h1 : Real.exp (-((2 / 1 : ℝ) ^ (2 : ℝ))) = Real.exp (-((2 / 2 : ℝ) ^ (1 : ℝ))) := by
    linarith
  have h2 := Real.exp_injective h1
  norm_num at h2

/-- **Section 2.2, Definition 1 (`Amina.tex:184`)**: For `weibullMeasure 2 1` ($\lambda = 2$,
$k = 1$) at $t = 0$, the true MGF evaluates to $1$, whereas the printed series
$\sum_{n=0}^\infty \frac{t^n k^n}{n!} \Gamma(\frac{1+n}{\lambda})$ reduces at $t = 0$ to
$\Gamma(1/2) = \sqrt{\pi} > 1$. -/
theorem weibull_mgf_table_counterexample :
    mgf id (TauCeti.Probability.weibullMeasure 2 1) 0 ≠
      ∑' n : ℕ, ((0 : ℝ) ^ n * (1 : ℝ) ^ n / (n.factorial : ℝ)) *
        Real.Gamma ((1 + (n : ℝ)) / 2) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 2 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by norm_num) one_pos
  rw [mgf_zero, tsum_eq_single 0]
  · have hpi : (1 : ℝ) < √Real.pi := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
    norm_num [Real.Gamma_one_half_eq]
    linarith
  · intro n hn
    simp [hn]

/-- **Section 2.2, Definition 2 (`Amina.tex:216-217`)**: For `frechetScaleMeasure 1 1`
($k = 1$, $\lambda = 1$) at $t = 1$, the true reliability is $1 - e^{-1}$, whereas the printed
formula $\exp(-k (\exp((k/t)^\lambda - 1))^{-\lambda})$ evaluates to $e^{-1} \neq 1 - e^{-1}$. -/
theorem frechet_reliability_counterexample :
    survivalFun (frechetScaleMeasure 1 1) 1 ≠
      Real.exp (-1 * (Real.exp ((1 / 1 : ℝ) ^ (1 : ℝ) - 1)) ^ (-(1 : ℝ))) := by
  rw [survivalFun_frechet_eq one_pos one_pos one_pos]
  have h1 : (-(1 / 1 : ℝ) ^ (-(1 : ℝ))) = -1 := by norm_num
  have h2 : (-1 * (Real.exp ((1 / 1 : ℝ) ^ (1 : ℝ) - 1)) ^ (-(1 : ℝ))) = -1 := by norm_num
  rw [h1, h2]
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
  linarith

/-- **Section 2.2, Definition 2 (`Amina.tex:218`)**: For `frechetScaleMeasure`, $e^{t x}$ is not
integrable for $t > 0$ (here $k = 2$, $\lambda = 1$, $t = 1$), and even at $t = 0$ the printed
MGF formula evaluates on `(k = 2, \lambda = 3)` to $\Gamma(3) = 2 \neq 1$. -/
theorem frechet_mgf_table_counterexample :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (1 * x)) (frechetScaleMeasure 2 1) ∧
      mgf id (frechetScaleMeasure 2 3) 0 ≠
        ∑' m : ℕ, ((2 : ℝ) ^ m * (0 : ℝ) ^ m / (m.factorial : ℝ)) *
          Real.Gamma (3 - (m : ℝ) / 3) := by
  refine ⟨not_integrable_exp_mul_frechet_of_pos (by norm_num) one_pos one_pos, ?_⟩
  have _ : IsProbabilityMeasure (frechetScaleMeasure 2 3) :=
    isProbabilityMeasure_frechetScaleMeasure (by norm_num) (by norm_num)
  rw [mgf_zero, tsum_eq_single 0]
  · have h3 : (3 : ℝ) = (2 : ℕ) + 1 := by norm_num
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero,
      zero_div, sub_zero, one_mul]
    rw [h3, Real.Gamma_nat_eq_factorial]
    norm_num
  · intro m hm
    simp [hm]

/-- **Section 2.2, Definition 5 (`Amina.tex:304`)**: For `minGumbelMeasure 0 1` ($k = 0$,
$\lambda = 1$) at $t = 1/2$, the true MGF is $\Gamma(1 + \lambda t) e^{k t} = \Gamma(3/2) =
\frac{1}{2}\Gamma(1/2)$, whereas the printed formula $\Gamma(1 - \lambda t) e^{k t}$ gives
$\Gamma(1/2)$. -/
theorem minGumbel_mgf_sign_counterexample :
    mgf id (minGumbelMeasure 0 1) (1 / 2) ≠
      Real.Gamma (1 - 1 * (1 / 2)) * Real.exp (0 * (1 / 2)) := by
  rw [mgf_minGumbel_eq one_pos 0 (1 / 2) (by norm_num)]
  have harg1 : (1 : ℝ) + 1 * (1 / 2) = 1 / 2 + 1 := by norm_num
  have harg2 : (1 : ℝ) - 1 * (1 / 2) = 1 / 2 := by norm_num
  rw [harg1, harg2, Real.Gamma_add_one (by norm_num)]
  simp only [zero_mul, Real.exp_zero, mul_one]
  have hpos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  linarith

private lemma vec12_pos (i : Fin 2) : 0 < (![1, 2] : Fin 2 → ℝ) i := by
  fin_cases i <;> norm_num

private lemma vec12_injective : Function.Injective (![1, 2] : Fin 2 → ℝ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma fin2_erase_zero : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide

private lemma fin2_erase_one : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

/-- **Section 5.1, Theorem `\label{propw}` (`Amina.tex:942`)**: For `mhwMeasure 1 ![1, 2]`
($k = 1$, $\lambda = (1, 2)$) and moment order $h = 2$, the true second moment is $14$, whereas
the printed expression $\sum_i E[Y_i^k] / PW_i$ with exponent $k = 1$ evaluates to $3$. -/
theorem mhw_theorem_moment_exponent_counterexample :
    ∫ z, z ^ 2 ∂mhwMeasure 1 ![1, 2] ≠
      ∑ i : Fin 2,
        (∫ y, y ^ 1 ∂TauCeti.Probability.weibullMeasure 1 (![1, 2] i)) /
          mhwWeight 1 ![1, 2] i := by
  rw [moment_mhwMeasure one_pos vec12_pos vec12_injective 2, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [moment_weibull_eq one_pos (vec12_pos 0) 1, moment_weibull_eq one_pos (vec12_pos 1) 1]
  have hw0 : mhwWeight 1 ![1, 2] 0 = -1 := by
    change ∏ j ∈ Finset.univ.erase 0, (1 - (![1, 2] j / ![1, 2] 0) ^ (1 : ℝ)) = -1
    rw [fin2_erase_zero, Finset.prod_singleton]; norm_num
  have hw1 : mhwWeight 1 ![1, 2] 1 = 1 / 2 := by
    change ∏ j ∈ Finset.univ.erase 1, (1 - (![1, 2] j / ![1, 2] 1) ^ (1 : ℝ)) = 1 / 2
    rw [fin2_erase_one, Finset.prod_singleton]; norm_num
  have hg2 : Real.Gamma (1 + ((2 : ℕ) : ℝ) / 1) = 2 := by
    rw [show (1 : ℝ) + ((2 : ℕ) : ℝ) / 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hg1 : Real.Gamma (1 + ((1 : ℕ) : ℝ) / 1) = 1 := by
    rw [show (1 : ℝ) + ((1 : ℕ) : ℝ) / 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw1, hg2, hg1]
  norm_num

/-- **Section 5.1, Corollary (`Amina.tex:959`)**: For `mhwMeasure 2 ![1, 2]` ($k = 2$,
$\lambda = (1, 2)$) at $t = 2$, the true two-component MHW CDF differs from the printed
shape/scale-swapped sum $\sum_{i=1}^2 (1 - e^{-(t/k)^{\lambda_i}}) / PW_i$. -/
theorem mhw_corollary_two_comp_swap_counterexample :
    cdf (mhwMeasure 2 ![1, 2]) 2 ≠
      ∑ i : Fin 2, (1 - Real.exp (-((2 / 2 : ℝ) ^ (![1, 2] i)))) / mhwWeight 2 ![1, 2] i := by
  rw [cdf_mhwMeasure (by norm_num) vec12_pos vec12_injective (by norm_num),
    Fin.sum_univ_two, Fin.sum_univ_two]
  have hw0 : mhwWeight 2 ![1, 2] 0 = -3 := by
    change ∏ j ∈ Finset.univ.erase 0, (1 - (![1, 2] j / ![1, 2] 0) ^ (2 : ℝ)) = -3
    rw [fin2_erase_zero, Finset.prod_singleton]; norm_num
  have hw1 : mhwWeight 2 ![1, 2] 1 = 3 / 4 := by
    change ∏ j ∈ Finset.univ.erase 1, (1 - (![1, 2] j / ![1, 2] 1) ^ (2 : ℝ)) = 3 / 4
    rw [fin2_erase_one, Finset.prod_singleton]; norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw1]
  have hlt : Real.exp (-((2 / 1 : ℝ) ^ (2 : ℝ))) < Real.exp (-((2 / 2 : ℝ) ^ (1 : ℝ))) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have heq : (2 / 2 : ℝ) ^ (2 : ℝ) = (2 / 2 : ℝ) ^ (1 : ℝ) := by norm_num
  rw [heq]
  intro h
  linarith

/-- **Section 5.3, Corollary (`Amina.tex:1084-1086`)**: For `mhtMeasure 2 ![1, 2]` (fixed scale
$k = 2$, shapes $\lambda = (1, 2)$) at $t = 4$, the true CDF is $1/4$ whereas the printed swapped
formula gives $9/8 > 1$; moreover, the corresponding swapped signed Pareto mixture density takes
the negative value $-4/27 < 0$ at $t = 3$. -/
theorem mht_corollary_shape_scale_swap_counterexample :
    cdf (mhtMeasure 2 ![1, 2]) 4 ≠
        ∑ i : Fin 2, (1 - ((![1, 2] i) / 4) ^ (2 : ℝ)) / mhtWeight ![1, 2] i ∧
      signedMixedDensity Finset.univ (fun i ↦ (mhtWeight ![1, 2] i)⁻¹)
        (fun i ↦ paretoPDFReal (![1, 2] i) 2) 3 < 0 := by
  have hw0 : mhtWeight ![1, 2] 0 = 1 / 2 := by
    change ∏ j ∈ Finset.univ.erase 0, (1 - ![1, 2] 0 / ![1, 2] j) = 1 / 2
    rw [fin2_erase_zero, Finset.prod_singleton]; norm_num
  have hw1 : mhtWeight ![1, 2] 1 = -1 := by
    change ∏ j ∈ Finset.univ.erase 1, (1 - ![1, 2] 1 / ![1, 2] j) = -1
    rw [fin2_erase_one, Finset.prod_singleton]; norm_num
  refine ⟨?_, ?_⟩
  · rw [cdf_mhtMeasure (by norm_num) vec12_pos vec12_injective (by norm_num),
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw1]
    norm_num
  · rw [signedMixedDensity_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw1, paretoPDFReal]
    split_ifs <;> norm_num

/-- **Section 5.5, Corollary (`Amina.tex:1205-1208`)**: For `mhgMeasure ![0, -Real.log 2] 1` at
$t = 0$, the true MHG CDF equals $1 - 2e^{-1} + e^{-2}$, whereas the printed formula evaluates to
$R_Z(0) = 2e^{-1} - e^{-2} \neq 1 - 2e^{-1} + e^{-2}$. -/
theorem mhg_corollary_cdf_counterexample :
    cdf (mhgMeasure ![0, -Real.log 2] 1) 0 ≠
      ∑ i : Fin 2, (1 / mhgWeight ![0, -Real.log 2] 1 i) *
        Real.exp (-Real.exp ((0 - ![0, -Real.log 2] i) / 1)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hinj : Function.Injective (![0, -Real.log 2] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  have hw0 : mhgWeight ![0, -Real.log 2] 1 0 = 1 / 2 := by
    change ∏ j ∈ Finset.univ.erase 0,
      (1 - Real.exp ((-![0, -Real.log 2] 0 + ![0, -Real.log 2] j) / 1)) = 1 / 2
    rw [fin2_erase_zero, Finset.prod_singleton]
    simp [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hw1 : mhgWeight ![0, -Real.log 2] 1 1 = -1 := by
    change ∏ j ∈ Finset.univ.erase 1,
      (1 - Real.exp ((-![0, -Real.log 2] 1 + ![0, -Real.log 2] j) / 1)) = -1
    rw [fin2_erase_one, Finset.prod_singleton]
    simp [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [cdf_mhgMeasure one_pos hinj 0, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw1,
    sub_zero, neg_neg, zero_sub, div_one, Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hexp2 : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by
    rw [show (-2 : ℝ) = (2 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
  have hu_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hu_gt : 1 / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  rw [hexp2]
  intro h
  nlinarith

end Papers.arxiv_2211_06585
