module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. A. Penson, K. Górska, A. Horzela, G. H.
   E. Duchamp, "Hausdorff moment problem for combinatorial numbers of Brown and Tutte: exact
   solution", arXiv:2209.06574, https://arxiv.org/abs/2209.06574, DOI:
   https://doi.org/10.54550/ECA2023V3S2R15. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06574.GeneratingFunction
public import Papers.arxiv_2209_06574.HypergeometricForms

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Compiling Counterexamples and Sharpness Witnesses for Source Typographical Slips

Formal counterexamples on genuine carriers satisfying every standing assumption of
Penson, Górska, Horzela, and Duchamp (`arXiv:2209.06574`,
*Enumerative Combinatorics and Applications* 3:2 (2023) #S2R15, `Tutte-arXiv-cor.tex`) for the
five minor typographical slips documented in `Papers/arxiv_2209_06574/README.md`
(`## Formalization Notes`):

1. **Eq. `\label{26/06-1}` (`Tutte-arXiv-cor.tex`, line 220)**: the printed exponent
   $(1 - x)^{1 - a + b}$ disagrees with $(1 - x)^{b - a - 1}$ and fails the Mellin transform
   identity $\mathcal{M}[f; s] = \Gamma(s + a) / \Gamma(s + b)$ at $(a, b, s) = (0, 2, 1)$.
2. **Eqs. `\label{28/06-1}` and `\label{28/06-1a}` (`Tutte-arXiv-cor.tex`, lines 211--213)**:
   the printed lower strip bound $\frac{1}{4} - \frac{M}{2} \le s$ includes $s = \frac{1}{2}$ at
   $M = 0$, where $\Gamma(s - \frac{1}{2} + \frac{M}{2}) = \Gamma(0)$ hits a simple pole and the
   Mellin integral of $W_0$ literally diverges; the sharp strip bound is
   $\frac{1}{2} - \frac{M}{2} < \mathrm{Re}(s)$.
3. **Eqs. `\label{26/06-4}` and `\label{26/06-5}` (`Tutte-arXiv-cor.tex`, lines 234 & 238)**:
   for $M = 1$, the printed lower shift list and first Gamma ratio use $-\frac{1}{4}$ instead of
   $+\frac{1}{4}$, disagreeing with the actual $M = 1$ Meijer G Mellin kernel at $s = \frac{5}{4}$.
4. **Eq. `\label{30/06-4a}` (`Tutte-arXiv-cor.tex`, line 320)**: the printed convergence
   condition $z < R$ includes $z = 1 < 256 / 27$, where $\sum_{n=0}^\infty A(0, n) z^n$ diverges
   because $A(0, n) \ge 1$ for every $n \in \mathbb{N}$; the sharp convergence disk is
   $\|z\| < R^{-1} = 27 / 256$.
5. **Eqs. `\label{2/07-2}` and `\label{2/07-3}` (`Tutte-arXiv-cor.tex`, lines 340 & 346)**:
   in the intermediate inverted $G^{4, 1}_{4, 4}$ kernel, the lower parameter entry
   $\frac{3}{2} + \frac{M}{2}$ replaces $\frac{1}{2} + \frac{M}{2}$; at $M = 0$ and
   $s = \frac{1}{4}$, the printed kernel equals $\frac{3}{4}$ times the true inverted kernel.

## Main declarations

* `Papers.arxiv_2209_06574.erratum_26_06_1_counterexample`
* `Papers.arxiv_2209_06574.erratum_28_06_1_counterexample`
* `Papers.arxiv_2209_06574.not_mellinConvergent_tutteWeight_zero_one_half`
* `Papers.arxiv_2209_06574.erratum_26_06_4_counterexample`
* `Papers.arxiv_2209_06574.erratum_30_06_4a_counterexample`
* `Papers.arxiv_2209_06574.erratum_2_07_2_counterexample`
-/

@[expose] public section

namespace Papers.arxiv_2209_06574

open Complex Filter MeasureTheory Real Set
open scoped Topology

/-- **Counterexample for Eq. `\label{26/06-1}` (`Tutte-arXiv-cor.tex`, line 220)**:
with $a = 0 < b = 2$ and $s = 1$, the function
$f_{\mathrm{printed}}(x) = \frac{(1 - x)^{1 - a + b} x^a}{\Gamma(b - a)} \mathbf{1}_{(0, 1)}(x)
= (1 - x)^3 \mathbf{1}_{(0, 1)}(x)$ has Mellin transform $\int_0^1 (1 - x)^3\,dx = 1/4$,
whereas $\Gamma(1 + 0) / \Gamma(1 + 2) = 1/2$.
(The sharp repaired identity with exponent $b - a - 1$ is `hasMellin_eulerBetaKernel`.) -/
theorem erratum_26_06_1_counterexample :
    let a : ℝ := 0
    let b : ℝ := 2
    let fPrinted : ℝ → ℝ := fun x ↦
      if x ∈ Set.Ioo (0 : ℝ) 1 then (1 - x) ^ (1 - a + b) * x ^ a / Real.Gamma (b - a) else 0
    a < b ∧
      (∫ x : ℝ in Set.Ioo (0 : ℝ) 1, fPrinted x) ≠ Real.Gamma (1 + a) / Real.Gamma (1 + b) := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  have hgam : Real.Gamma (1 + (0 : ℝ)) / Real.Gamma (1 + (2 : ℝ)) = 1 / 2 := by
    rw [show 1 + (0 : ℝ) = ((0 : ℕ) : ℝ) + 1 by norm_num,
      show 1 + (2 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
    norm_num
  have hint : (∫ x : ℝ in Set.Ioo (0 : ℝ) 1,
      if x ∈ Set.Ioo (0 : ℝ) 1 then
        (1 - x) ^ (1 - (0 : ℝ) + 2) * x ^ (0 : ℝ) / Real.Gamma (2 - 0)
      else 0) = 1 / 4 := by
    have hcongr :
        Set.EqOn
          (fun x : ℝ ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then
            (1 - x) ^ (1 - (0 : ℝ) + 2) * x ^ (0 : ℝ) / Real.Gamma (2 - 0)
          else 0)
          (fun x : ℝ ↦ (1 - x) ^ (3 : ℕ))
          (Set.Ioo (0 : ℝ) 1) := by
      intro x hx
      dsimp only
      simp only [hx, ↓reduceIte]
      rw [show (2 : ℝ) - 0 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      have hexp : (1 - (0 : ℝ) + 2) = ((3 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast, Real.rpow_zero]
      norm_num
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ 4 / 4)) ((1 - x) ^ (3 : ℕ)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 4) (4 * (1 - x) ^ 3 * (-1)) x :=
        (h1.pow 4)
      convert (h2.div_const 4).neg using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by continuity) 0 1)]
    norm_num
  rw [hint, hgam]
  norm_num

/-- **Counterexample for Eq. `\label{28/06-1}` (`Tutte-arXiv-cor.tex`, line 211)**:
at $M = 0$ and $s = 1 / 2$, the printed lower strip inequality $\frac{1}{4} - \frac{M}{2} \le s$
holds ($1/4 \le 1/2$), yet the numerator factor $\Gamma(s - \frac{1}{2} + \frac{M}{2})$ in
Eq. `\label{23/06-1}` evaluates at the simple pole $\Gamma(0)$ (and at $s = 3/8 > 1/4$ it is
strictly negative).
(The sharp lower strip bound $\frac{1}{2} - \frac{M}{2} < \mathrm{Re}(s)$ is established in
`hasMellin_tutteWeight` and `mellin_tutteWeight_eq`.) -/
theorem erratum_28_06_1_counterexample :
    let M : ℕ := 0
    let s : ℂ := 1 / 2
    (1 : ℝ) / 4 - (M : ℝ) / 2 ≤ s.re ∧
      s - 1 / 2 + (M : ℂ) / 2 = 0 := by
  dsimp only
  refine ⟨by norm_num, by norm_num⟩

private lemma one_le_brownTutte_zero (n : ℕ) : (1 : ℚ) ≤ brownTutte 0 n := by
  induction n with
  | zero =>
    rw [brownTutte_def, tuttePrefactor_def]
    norm_num [Nat.factorial]
  | succ n ih =>
    have hstep : brownTutte 0 (n + 1) =
        brownTutte 0 n *
          ((((4 * n + 5) * (4 * n + 4) * (4 * n + 3) * (4 * n + 2) : ℕ) : ℚ) /
            (((n + 1) * (3 * n + 6) * (3 * n + 5) * (3 * n + 4) : ℕ) : ℚ)) := by
      rw [brownTutte_def, brownTutte_def]
      have hnum : (4 * (n + 1) + 2 * 0 + 1).factorial =
          ((4 * n + 5) * (4 * n + 4) * (4 * n + 3) * (4 * n + 2)) *
            (4 * n + 2 * 0 + 1).factorial := by
        rw [show 4 * (n + 1) + 2 * 0 + 1 = (4 * n + 4) + 1 by omega, Nat.factorial_succ,
          show 4 * n + 4 = (4 * n + 3) + 1 by omega, Nat.factorial_succ,
          show 4 * n + 3 = (4 * n + 2) + 1 by omega, Nat.factorial_succ,
          show 4 * n + 2 = (4 * n + 1) + 1 by omega, Nat.factorial_succ,
          show 4 * n + 2 * 0 + 1 = 4 * n + 1 by omega]
        ring
      have hden : (3 * (n + 1) + 2 * 0 + 3).factorial =
          ((3 * n + 6) * (3 * n + 5) * (3 * n + 4)) * (3 * n + 2 * 0 + 3).factorial := by
        rw [show 3 * (n + 1) + 2 * 0 + 3 = (3 * n + 5) + 1 by omega, Nat.factorial_succ,
          show 3 * n + 5 = (3 * n + 4) + 1 by omega, Nat.factorial_succ,
          show 3 * n + 4 = (3 * n + 3) + 1 by omega, Nat.factorial_succ,
          show 3 * n + 2 * 0 + 3 = 3 * n + 3 by omega]
        ring
      rw [hnum, hden, Nat.factorial_succ n]
      push_cast
      have hP : tuttePrefactor 0 ≠ 0 := (tuttePrefactor_pos 0).ne'
      have hf1 : ((4 * n + 2 * 0 + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((3 * n + 2 * 0 + 3).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      have hd1 : (3 * (n : ℚ) + 6) ≠ 0 := by positivity
      have hd2 : (3 * (n : ℚ) + 5) ≠ 0 := by positivity
      have hd3 : (3 * (n : ℚ) + 4) ≠ 0 := by positivity
      field_simp [hP, hf1, hf2, hfn, hn1, hd1, hd2, hd3]
    have hratio_ge :
        (1 : ℚ) ≤ (((4 * n + 5) * (4 * n + 4) * (4 * n + 3) * (4 * n + 2) : ℕ) : ℚ) /
          (((n + 1) * (3 * n + 6) * (3 * n + 5) * (3 * n + 4) : ℕ) : ℚ) := by
      rw [one_le_div (by positivity)]
      exact_mod_cast (calc
        (n + 1) * (3 * n + 6) * (3 * n + 5) * (3 * n + 4)
          = (3 * n + 6) * (3 * n + 5) * (3 * n + 4) * (n + 1) := by ring
        _ ≤ (4 * n + 5) * (4 * n + 4) * (4 * n + 3) * (4 * n + 2) := by
          rcases n with _ | n
          · norm_num
          · exact Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega))
    rw [hstep]
    nlinarith [brownTutte_pos 0 n]

/-- **Counterexample for Eq. `\label{30/06-4a}` (`Tutte-arXiv-cor.tex`, line 320)**:
at $M = 0$ and $z = 1$, the printed convergence condition $z < R = 256 / 27$ holds, yet
$\sum_{n=0}^\infty A(0, n) z^n$ is not summable because $A(0, n) \ge 1$ for every
$n \in \mathbb{N}$.
(The sharp convergence disk $\|z\| < R^{-1} = 27 / 256$ is proved in
`summable_brownTutte_mul_pow` and `tutteOGF_eq_hypergeometric`.) -/
theorem erratum_30_06_4a_counterexample :
    let M : ℕ := 0
    let z : ℂ := 1
    z.re < tutteRadius ∧ ¬ Summable (fun n : ℕ ↦ (brownTutte M n : ℂ) * z ^ n) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [tutteRadius_eq]; norm_num
  · intro hsum
    have htend : Tendsto (fun n : ℕ ↦ (brownTutte 0 n : ℂ) * (1 : ℂ) ^ n) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    have hge1 : ∀ n : ℕ, 1 ≤ ‖(brownTutte 0 n : ℂ) * (1 : ℂ) ^ n‖ := by
      intro n
      have hpos : 0 < (brownTutte 0 n : ℝ) := by exact_mod_cast brownTutte_pos 0 n
      simp only [one_pow, mul_one, Complex.norm_ratCast, abs_of_pos hpos]
      exact_mod_cast one_le_brownTutte_zero n
    have hlim_norm := htend.norm
    simp only [norm_zero] at hlim_norm
    have hge_lim : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim_norm (Eventually.of_forall hge1)
    linarith

private lemma nonResonantLower_of_pos_errata {q : ℕ} (b : Fin q → ℝ) (hb : ∀ j : Fin q, 0 < b j) :
    Hypergeometric.NonResonantLower (fun j : Fin q ↦ (b j : ℂ)) := by
  rw [Hypergeometric.nonResonantLower_iff]
  intro j m h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [hb j, Nat.cast_nonneg (α := ℝ) m]

private lemma generalizedCoeff_ofReal_re_eq_errata {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (u : ℝ) (k : ℕ) :
    (Hypergeometric.generalizedCoeff (fun i : Fin p ↦ (a i : ℂ))
      (fun j : Fin q ↦ (b j : ℂ)) (u : ℂ) k).re =
      Hypergeometric.generalizedCoeff a b u k := by
  simp only [Hypergeometric.generalizedCoeff_def]
  have heval_cast : ∀ x : ℝ, (ascPochhammer ℂ k).eval (x : ℂ) =
      (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) := by
    intro x
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [ascPochhammer_succ_eval, ih, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_natCast]
  have hup :
      (∏ i : Fin p, (ascPochhammer ℂ k).eval (a i : ℂ)) =
        (((∏ i : Fin p, (ascPochhammer ℝ k).eval (a i)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ heval_cast (a i)
  have hlo :
      (∏ j : Fin q, (ascPochhammer ℂ k).eval (b j : ℂ)) =
        (((∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ heval_cast (b j)
  rw [hup, hlo, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma tendsto_generalized_div_radius_zero_errata {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℝ) (b : Fin q → ℝ) (hb : ∀ j : Fin q, 0 < b j) :
    Tendsto (fun x : ℝ ↦ Hypergeometric.generalized a b (x / tutteRadius)) (𝓝[>] 0) (𝓝 1) := by
  let aC : Fin p → ℂ := fun i ↦ (a i : ℂ)
  let bC : Fin q → ℂ := fun j ↦ (b j : ℂ)
  have hbC : Hypergeometric.NonResonantLower bC := nonResonantLower_of_pos_errata b hb
  have hana : AnalyticOnNhd ℂ (Hypergeometric.generalized aC bC) (Metric.ball 0 1) :=
    Hypergeometric.analyticOnNhd_generalized_ball_of_le hpq aC hbC
  have hcontC : ContinuousAt (Hypergeometric.generalized aC bC) ((0 : ℝ) : ℂ) := by
    simpa using (hana 0 (by simp)).continuousAt
  have hcontR : ContinuousAt (fun u : ℝ ↦ (Hypergeometric.generalized aC bC (u : ℂ)).re) 0 :=
    Complex.continuous_re.continuousAt.comp (hcontC.comp Complex.continuous_ofReal.continuousAt)
  have hcont0 : ContinuousAt (fun u : ℝ ↦ Hypergeometric.generalized a b u) 0 := by
    refine hcontR.congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have huC : ‖(u : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hu
    have hsumC := Hypergeometric.summable_generalizedCoeff_of_norm_lt_one hpq aC hbC huC
    rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def,
      ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumC]
    exact tsum_congr fun k ↦ generalizedCoeff_ofReal_re_eq_errata a b u k
  have hcont : ContinuousAt (fun x : ℝ ↦ Hypergeometric.generalized a b (x / tutteRadius)) 0 :=
    hcont0.comp_of_eq (continuous_id.div_const tutteRadius).continuousAt (zero_div tutteRadius)
  have hval : Hypergeometric.generalized a b ((0 : ℝ) / tutteRadius) = 1 := by
    rw [zero_div, Hypergeometric.generalized_zero]
  simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Mellin divergence sharpness witness for Eq. `\label{28/06-1}`
(`Tutte-arXiv-cor.tex`, lines 211--213)**: at $M = 0$ and $s = 1 / 2$ (which satisfies the printed
lower strip bound $\frac{1}{4} - \frac{M}{2} \le s$), the Mellin integral of $W_0$ literally
diverges because $\sqrt{x}\, W_0(x) \to 2 / \pi > 1 / \pi$ as $x \to 0^+$, so
$|x^{1/2 - 1} W_0(x)| \ge \pi^{-1} x^{-1}$ on a neighborhood $(0, \delta)$. -/
theorem not_mellinConvergent_tutteWeight_zero_one_half :
    ¬ MellinConvergent (fun x : ℝ ↦ (tutteWeight 0 x : ℂ)) (1 / 2) := by
  let F₀ : ℝ → ℝ := fun x ↦
    Hypergeometric.generalized ![-1 / 2, -1 / 6, 1 / 6] ![1 / 4, 3 / 4] (x / tutteRadius)
  let F₁ : ℝ → ℝ := fun x ↦
    Hypergeometric.generalized ![-1 / 4, 1 / 12, 5 / 12] ![1 / 2, 5 / 4] (x / tutteRadius)
  let F₂ : ℝ → ℝ := fun x ↦
    Hypergeometric.generalized ![1 / 4, 7 / 12, 11 / 12] ![3 / 2, 7 / 4] (x / tutteRadius)
  have hF₀ : Tendsto F₀ (𝓝[>] 0) (𝓝 1) :=
    tendsto_generalized_div_radius_zero_errata (by omega) _ _ fun j ↦ by
      fin_cases j <;> norm_num
  have hF₁ : Tendsto F₁ (𝓝[>] 0) (𝓝 1) :=
    tendsto_generalized_div_radius_zero_errata (by omega) _ _ fun j ↦ by
      fin_cases j <;> norm_num
  have hF₂ : Tendsto F₂ (𝓝[>] 0) (𝓝 1) :=
    tendsto_generalized_div_radius_zero_errata (by omega) _ _ fun j ↦ by
      fin_cases j <;> norm_num
  have hx14 : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4)) 0 :=
      Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))
    simpa [Real.zero_rpow (show ((1 : ℝ) / 4) ≠ 0 by norm_num)] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hx34 : Tendsto (fun x : ℝ ↦ x ^ ((3 : ℝ) / 4)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((3 : ℝ) / 4)) 0 :=
      Real.continuousAt_rpow_const 0 (3 / 4) (Or.inr (by norm_num))
    simpa [Real.zero_rpow (show ((3 : ℝ) / 4) ≠ 0 by norm_num)] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto
      (fun x : ℝ ↦
        (2 / Real.pi) * F₀ x - (Real.sqrt 2 / Real.pi) * x ^ ((1 : ℝ) / 4) * F₁ x +
          (Real.sqrt 2 / (32 * Real.pi)) * x ^ ((3 : ℝ) / 4) * F₂ x)
      (𝓝[>] 0) (𝓝 (2 / Real.pi)) := by
    have h1 := hF₀.const_mul (2 / Real.pi)
    have h2 := (hx14.const_mul (Real.sqrt 2 / Real.pi)).mul hF₁
    have h3 := (hx34.const_mul (Real.sqrt 2 / (32 * Real.pi))).mul hF₂
    simpa using (h1.sub h2).add h3
  have hmemR : Set.Ioo (0 : ℝ) tutteRadius ∈ 𝓝[>] (0 : ℝ) := by
    rw [← Set.Ioi_inter_Iio]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds tutteRadius_pos))
  have hb0 : (brownTutte 0 0 : ℝ) = 1 := by
    rw [brownTutte_def]; norm_num [tuttePrefactor_def, Nat.factorial]
  have hlim : Tendsto (fun x : ℝ ↦ Real.sqrt x * tutteWeight 0 x) (𝓝[>] 0) (𝓝 (2 / Real.pi)) := by
    refine hlim_rhs.congr' (eventually_of_mem hmemR fun x hx ↦ ?_)
    dsimp only
    have hw : tutteWeight 0 x = tutteNormWeight 0 x := by
      rw [tutteNormWeight_def, hb0, div_one]
    have hhg0 : tutteNormWeightHG0 x =
        (2 / (Real.pi * Real.sqrt x)) * F₀ x -
        (Real.sqrt 2 / (Real.pi * x ^ ((1 : ℝ) / 4))) * F₁ x +
        (Real.sqrt 2 * x ^ ((1 : ℝ) / 4) / (32 * Real.pi)) * F₂ x := rfl
    rw [hw, tutteNormWeight_zero_eq_hg0 hx, hhg0]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hxq_ne : x ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hx.1 _).ne'
    have hsq : Real.sqrt x = x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx.1]; congr 1; norm_num
    have h34 : x ^ ((3 : ℝ) / 4) = x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hx.1, ← Real.rpow_add hx.1]; congr 1; norm_num
    rw [hsq, h34]
    field_simp [hpi_ne, hxq_ne]
  have hlt : (1 : ℝ) / Real.pi < 2 / Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    exact div_lt_div_of_pos_right (by norm_num) hpi
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), (1 : ℝ) / Real.pi < Real.sqrt x * tutteWeight 0 x :=
    hlim.eventually (Ioi_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hbound⟩
  intro hconv
  have hconv_Ioo :
      IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (((1 : ℂ) / 2) - 1) • (tutteWeight 0 x : ℂ))
        (Set.Ioo 0 ε) volume :=
    hconv.mono_set (fun x hx ↦ hx.1)
  have hdom : IntegrableOn (fun x : ℝ ↦ Real.pi *
      ‖(x : ℂ) ^ (((1 : ℂ) / 2) - 1) • (tutteWeight 0 x : ℂ)‖) (Set.Ioo 0 ε) volume :=
    hconv_Ioo.norm.const_mul Real.pi
  have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo 0 ε) volume := by
    refine hdom.mono' (measurable_inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hdist : dist x 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2
    have hlow : (1 : ℝ) / Real.pi < Real.sqrt x * tutteWeight 0 x := hbound hdist hx.1
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have hw_pos : 0 < tutteWeight 0 x := by
      have h1 : 0 < (1 : ℝ) / Real.pi := by positivity
      nlinarith
    have hnorm_cpow : ‖(x : ℂ) ^ (((1 : ℂ) / 2) - 1)‖ = (Real.sqrt x)⁻¹ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
      have hre : (((1 : ℂ) / 2) - 1).re = -((1 : ℝ) / 2) := by norm_num
      rw [hre, Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow]
    have hnorm_eq :
        ‖(x : ℂ) ^ (((1 : ℂ) / 2) - 1) • (tutteWeight 0 x : ℂ)‖ =
          (Real.sqrt x)⁻¹ * tutteWeight 0 x := by
      rw [smul_eq_mul, norm_mul, hnorm_cpow, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hx.1.le), hnorm_eq]
    have hsq_inv : x⁻¹ = (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hx.1.le]
    have h1le : (Real.sqrt x)⁻¹ ≤ Real.pi * tutteWeight 0 x := by
      have hmul : 1 < Real.pi * (Real.sqrt x * tutteWeight 0 x) := by
        rwa [div_lt_iff₀ Real.pi_pos, mul_comm] at hlow
      rw [inv_le_iff_one_le_mul₀ hsqrt_pos]
      nlinarith
    calc x⁻¹ = (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ := hsq_inv
      _ ≤ (Real.sqrt x)⁻¹ * (Real.pi * tutteWeight 0 x) :=
        mul_le_mul_of_nonneg_left h1le (inv_nonneg.mpr hsqrt_pos.le)
      _ = Real.pi * ((Real.sqrt x)⁻¹ * tutteWeight 0 x) := by ring
  have hint_iv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 ε :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hε.le).mpr hinv_int
  rw [intervalIntegrable_inv_iff] at hint_iv
  rcases hint_iv with h0 | hnotmem
  · linarith
  · exact hnotmem (Set.left_mem_uIcc)

/-- **Counterexample for Eqs. `\label{26/06-4}` and `\label{26/06-5}`
(`Tutte-arXiv-cor.tex`, lines 234 & 238)**: for $M = 1$ and $s = 5 / 4$, the printed Gamma-ratio
product with shift $-1/4$ in place of $+1/4$ disagrees with the actual $M = 1$ Meijer G Mellin
kernel `Complex.meijerGKernel 4 0 (tutteUpperParam 1) (tutteLowerParam 1) (5 / 4)` because
$\Gamma(1) = 1 \neq \frac{\sqrt{\pi}}{2} = \Gamma(3 / 2)$.
(The repaired Beta factorization for $M = 1$ is used in `tutteWeight_one_nonneg`.) -/
theorem erratum_26_06_4_counterexample :
    let s : ℂ := 5 / 4
    (Complex.Gamma (s - 1 / 4) / Complex.Gamma s) *
      (Complex.Gamma s / Complex.Gamma (s + 1)) *
      (Complex.Gamma (s + 1 / 2) / Complex.Gamma (s + 4 / 3)) *
      (Complex.Gamma (s + 3 / 4) / Complex.Gamma (s + 5 / 3)) ≠
    Complex.meijerGKernel 4 0 (tutteUpperParam 1) (tutteLowerParam 1) s := by
  dsimp only
  intro hEq
  rw [Complex.meijerGKernel_def, tutteUpperParam_def, tutteLowerParam_def,
    Fin.prod_univ_four, Fin.prod_univ_four] at hEq
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_one, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    show (0 : ℕ) < 4 by omega, show (1 : ℕ) < 4 by omega, show (2 : ℕ) < 4 by omega,
    show (3 : ℕ) < 4 by omega, not_lt_zero, ↓reduceIte] at hEq
  have hNorm :
      ((5 / 4 : ℂ) - 1 / 4 = 1) ∧
      ((1 - 1) / 2 + (5 / 4 : ℂ) = 5 / 4) ∧
      ((2 * 1 - 1) / 4 + (5 / 4 : ℂ) = 3 / 2) ∧
      (1 / 2 + (5 / 4 : ℂ) = 7 / 4) ∧
      ((2 * 1 + 1) / 4 + (5 / 4 : ℂ) = 2) ∧
      ((0 : ℂ) + 5 / 4 = 5 / 4) ∧
      ((2 * 1 + 1) / 3 + (5 / 4 : ℂ) = 9 / 4) ∧
      ((2 * 1 + 2) / 3 + (5 / 4 : ℂ) = 31 / 12) ∧
      ((2 * 1 + 3) / 3 + (5 / 4 : ℂ) = 35 / 12) ∧
      ((5 / 4 : ℂ) + 1 = 9 / 4) ∧
      ((5 / 4 : ℂ) + 1 / 2 = 7 / 4) ∧
      ((5 / 4 : ℂ) + 4 / 3 = 31 / 12) ∧
      ((5 / 4 : ℂ) + 3 / 4 = 2) ∧
      ((5 / 4 : ℂ) + 5 / 3 = 35 / 12) := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  rcases hNorm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] at hEq
  have hg54 : Complex.Gamma (5 / 4 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hg74 : Complex.Gamma (7 / 4 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hg2 : Complex.Gamma (2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hg94 : Complex.Gamma (9 / 4 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hg31 : Complex.Gamma (31 / 12 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hg35 : Complex.Gamma (35 / 12 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hFactor :
      Complex.Gamma (1 : ℂ) *
        ((Complex.Gamma (5 / 4 : ℂ) * Complex.Gamma (7 / 4 : ℂ) * Complex.Gamma (2 : ℂ)) *
          ((Complex.Gamma (5 / 4 : ℂ))⁻¹ * (Complex.Gamma (9 / 4 : ℂ))⁻¹ *
            (Complex.Gamma (31 / 12 : ℂ))⁻¹ * (Complex.Gamma (35 / 12 : ℂ))⁻¹)) =
      Complex.Gamma (3 / 2 : ℂ) *
        ((Complex.Gamma (5 / 4 : ℂ) * Complex.Gamma (7 / 4 : ℂ) * Complex.Gamma (2 : ℂ)) *
          ((Complex.Gamma (5 / 4 : ℂ))⁻¹ * (Complex.Gamma (9 / 4 : ℂ))⁻¹ *
            (Complex.Gamma (31 / 12 : ℂ))⁻¹ * (Complex.Gamma (35 / 12 : ℂ))⁻¹)) := by
    calc _ =
          (Complex.Gamma (1 : ℂ) / Complex.Gamma (5 / 4 : ℂ)) *
            (Complex.Gamma (5 / 4 : ℂ) / Complex.Gamma (9 / 4 : ℂ)) *
            (Complex.Gamma (7 / 4 : ℂ) / Complex.Gamma (31 / 12 : ℂ)) *
            (Complex.Gamma (2 : ℂ) / Complex.Gamma (35 / 12 : ℂ)) := by
          simp only [div_eq_mul_inv]; ring
      _ = _ := by
          rw [hEq]; ring
  have hCommon_ne :
      (Complex.Gamma (5 / 4 : ℂ) * Complex.Gamma (7 / 4 : ℂ) * Complex.Gamma (2 : ℂ)) *
        ((Complex.Gamma (5 / 4 : ℂ))⁻¹ * (Complex.Gamma (9 / 4 : ℂ))⁻¹ *
          (Complex.Gamma (31 / 12 : ℂ))⁻¹ * (Complex.Gamma (35 / 12 : ℂ))⁻¹) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hg54 hg74) hg2)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hg54) (inv_ne_zero hg94))
        (inv_ne_zero hg31)) (inv_ne_zero hg35))
  have hGam : Complex.Gamma (1 : ℂ) = Complex.Gamma (3 / 2 : ℂ) :=
    mul_right_cancel₀ hCommon_ne hFactor
  have h32 : Complex.Gamma (3 / 2 : ℂ) = ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) := by
    rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num),
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
    push_cast
    ring
  rw [Complex.Gamma_one, h32] at hGam
  have hre : (1 : ℝ) = Real.sqrt Real.pi / 2 := by
    simpa using congrArg Complex.re hGam
  have hsq : Real.sqrt Real.pi = 2 := by linarith
  have hpi : Real.pi = 4 := by
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  linarith [Real.pi_lt_four]

/-- **Counterexample for Eqs. `\label{2/07-2}` and `\label{2/07-3}`
(`Tutte-arXiv-cor.tex`, lines 340 & 346)**: for $M = 0$ and $s = 1 / 4$, the printed intermediate
$G^{4, 1}_{4, 4}$ kernel with lower parameter list $(3/4, 1, 5/4, 3/2)$ equals $3/4$ times (and
hence disagrees with) the true inverted $G^{4, 1}_{4, 4}$ kernel with lower parameter list
$(1/2, 3/4, 1, 5/4)$ obtained via Eq. `\label{2/07-1}` from Eq. `\label{1/07-1}`.
(The exact inverted tuple is used in `ogf_meijerG_one_four_to_four_one` and
`inv_mul_tutteOGF_inv_eq_meijerG_four_one`.) -/
theorem erratum_2_07_2_counterexample :
    let aPrinted : Fin 4 → ℂ := ![1, 4 / 3, 5 / 3, 2]
    let bPrinted : Fin 4 → ℂ := ![3 / 4, 1, 5 / 4, 3 / 2]
    let bInverted : Fin 4 → ℂ := ![1 / 2, 3 / 4, 1, 5 / 4]
    let s : ℂ := 1 / 4
    Complex.meijerGKernel 4 1 aPrinted bPrinted s =
      (3 / 4 : ℂ) * Complex.meijerGKernel 4 1 aPrinted bInverted s ∧
    Complex.meijerGKernel 4 1 aPrinted bPrinted s ≠
      Complex.meijerGKernel 4 1 aPrinted bInverted s := by
  dsimp only
  have hratio :
      Complex.meijerGKernel 4 1 ![1, 4 / 3, 5 / 3, 2] ![3 / 4, 1, 5 / 4, 3 / 2] (1 / 4) =
        (3 / 4 : ℂ) *
          Complex.meijerGKernel 4 1 ![1, 4 / 3, 5 / 3, 2] ![1 / 2, 3 / 4, 1, 5 / 4] (1 / 4) := by
    rw [Complex.meijerGKernel_def, Complex.meijerGKernel_def]
    simp only [Fin.prod_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      show (0 : ℕ) < 4 by omega, show (1 : ℕ) < 4 by omega, show (2 : ℕ) < 4 by omega,
      show (3 : ℕ) < 4 by omega, ↓reduceIte]
    have h74 : Complex.Gamma ((3 / 2 : ℂ) + 1 / 4) =
        (3 / 4 : ℂ) * Complex.Gamma ((1 / 2 : ℂ) + 1 / 4) := by
      rw [show (3 / 2 : ℂ) + 1 / 4 = ((1 / 2 : ℂ) + 1 / 4) + 1 by norm_num,
        Complex.Gamma_add_one _ (by norm_num)]
      ring
    rw [h74]
    ring
  refine ⟨hratio, ?_⟩
  rw [hratio]
  intro hEq
  have hK_ne :
      Complex.meijerGKernel 4 1 ![1, 4 / 3, 5 / 3, 2] ![1 / 2, 3 / 4, 1, 5 / 4] (1 / 4) ≠ 0 := by
    rw [Complex.meijerGKernel_def, Fin.prod_univ_four, Fin.prod_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      show (0 : ℕ) < 4 by omega, show (1 : ℕ) < 4 by omega, show (2 : ℕ) < 4 by omega,
      show (3 : ℕ) < 4 by omega, show (0 : ℕ) < 1 by omega, show ¬((1 : ℕ) < 1) by omega,
      show ¬((2 : ℕ) < 1) by omega, show ¬((3 : ℕ) < 1) by omega, ↓reduceIte]
    have hg1 : Complex.Gamma ((1 / 2 : ℂ) + 1 / 4) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    have hg2 : Complex.Gamma ((3 / 4 : ℂ) + 1 / 4) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    have hg3 : Complex.Gamma ((1 : ℂ) + 1 / 4) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    have hg4 : Complex.Gamma ((5 / 4 : ℂ) + 1 / 4) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    have hg5 : Complex.Gamma ((1 : ℂ) - 1 - 1 / 4) ≠ 0 := by
      intro h0
      have hstep := Complex.Gamma_add_one ((1 : ℂ) - 1 - 1 / 4) (by norm_num)
      rw [h0, mul_zero] at hstep
      exact Complex.Gamma_ne_zero_of_re_pos (by norm_num) hstep
    have hg6 : Complex.Gamma ((4 / 3 : ℂ) + 1 / 4) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    have hg7 : Complex.Gamma ((5 / 3 : ℂ) + 1 / 4) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    have hg8 : Complex.Gamma ((2 : ℂ) + 1 / 4) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hg1 hg2) hg3) hg4)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hg5 (inv_ne_zero hg6)) (inv_ne_zero hg7))
        (inv_ne_zero hg8))
  have h1 : ((3 / 4 : ℂ) - 1) *
      Complex.meijerGKernel 4 1 ![1, 4 / 3, 5 / 3, 2] ![1 / 2, 3 / 4, 1, 5 / 4] (1 / 4) = 0 := by
    linear_combination hEq
  rcases mul_eq_zero.mp h1 with h34 | h0
  · norm_num at h34
  · exact hK_ne h0

end Papers.arxiv_2209_06574

