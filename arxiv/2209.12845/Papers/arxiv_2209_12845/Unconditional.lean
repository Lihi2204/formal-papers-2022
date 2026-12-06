module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Washington, "Sums of Powers of
   Primes II", arXiv:2209.12845, https://arxiv.org/abs/2209.12845, DOI:
   https://doi.org/10.1007/s11139-024-00917-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import Papers.arxiv_2209_12845.Defs
public import Papers.arxiv_2209_12845.ExplicitFormula
public import TauCeti.Analysis.SpecialFunctions.LogIntegral

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Papers.arxiv_2209_12845.ExplicitFormulaAsymptotics
import Papers.arxiv_2209_12845.LittlewoodAverage
import Papers.arxiv_2209_12845.LittlewoodOscillation
import Papers.arxiv_2209_12845.PrimePowerOscillation
import Papers.arxiv_2209_12845.RiemannHypothesisReduction
import Papers.arxiv_2209_12845.SignEquivalence

/-!
# Headline Corollaries via the Riemann Hypothesis Megatheorem (`arXiv:2209.12845v1`)

This module derives the 13 headline corollaries of the Riemann-Hypothesis-dependent results in
Lawrence C. Washington, *"Sums of Powers of Primes II"* (`arXiv:2209.12845v1`, *The Ramanujan
Journal*, 2024) by applying the registered Riemann Hypothesis megatheorem
`PaperLib.RiemannZeta.riemannHypothesis` (`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`, formally
proved in Lean 4 by Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`) to each zero-axiom
`*_of_rh` companion theorem.

## Main declarations

- `Papers.arxiv_2209_12845.RH.tsum_two_inv_norm_zetaZero_shift_lt_bpt`:
  `RH`-instantiated shifted zeta-zero reciprocal bound `< 0.04620999` for `k > 0`.
- `Papers.arxiv_2209_12845.RH.lemma7_integral_psiPow_sub_div_log`:
  `RH`-instantiated `Lemma \ref{Lemma7}` bound for `k > 0`.
- `Papers.arxiv_2209_12845.RH.lemma3_explicit_formula_integral_psiPow`:
  `RH`-instantiated `Lemma \ref{Lemma3}` explicit formula for $\int_2^x \psi_k(t)\,dt$ ($k > -1$).
- `Papers.arxiv_2209_12845.RH.lemma4_asymptotic`:
  `RH`-instantiated `Lemma \ref{Lemma4}` asymptotic for $\int_2^x \psi_k(t)\,dt$ ($k > -1$).
- `Papers.arxiv_2209_12845.RH.psi_sub_self_isBigO`:
  `RH`-instantiated bound $\psi(x) - x = O(x^{1/2} \log^2 x)$.
- `Papers.arxiv_2209_12845.RH.schoenfeld_primeCounting_sub_logIntegral`:
  `RH`-instantiated bound $\pi(\lfloor y \rfloor_+) - \mathrm{Li}(y) = O(y^{1/2} \log y)$.
- `Papers.arxiv_2209_12845.RH.lemma5_piPow_sub_pi_rpow`:
  `RH`-instantiated `Lemma \ref{Lemma5}` asymptotic for $\pi_k(x) - \pi(\lfloor x^{k+1} \rfloor_+)$.
- `Papers.arxiv_2209_12845.RH.lemma6_smoothed_psiPow_general` and
  `Papers.arxiv_2209_12845.RH.lemma6_smoothed_psiPow`:
  `RH`-instantiated `Lemma \ref{Lemma6}` smoothed average formulas for $\psi_k$.
- `Papers.arxiv_2209_12845.RH.littlewood_psiPow_sub`:
  `RH`-instantiated Littlewood $\Omega_{\pm}$ oscillation for $\psi_k(x) - x^{k+1}/(k+1)$.
- `Papers.arxiv_2209_12845.RH.theorem1_pos`,
  `Papers.arxiv_2209_12845.RH.theorem1_neg`, and
  `Papers.arxiv_2209_12845.RH.theorem1`:
  `RH`-instantiated `Theorem 1` oscillation bounds for $\pi_k(x) - \pi(\lfloor x^{k+1} \rfloor_+)$.
-/

namespace Papers.arxiv_2209_12845.RH

open Papers.arxiv_2209_12845 Asymptotics Filter MeasureTheory

public section

/-- Upper bound $\sum_{\rho} |(\rho + k)(\rho + k + 1)|^{-1} < 0.04620999$ for every $k > 0$.
Obtained by applying `tsum_two_inv_norm_zetaZero_shift_lt_bpt_of_rh` to the formal Lean 4 proof
of the Riemann Hypothesis by Levent Alpöge (Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem tsum_two_inv_norm_zetaZero_shift_lt_bpt {k : ℝ} (hk : 0 < k) :
    (∑' i : Complex.UpperHalfZetaZeroIdx,
      2 * ‖(Complex.zetaZeroVal i.1 + (k : ℂ)) *
        (Complex.zetaZeroVal i.1 + (k : ℂ) + 1)‖⁻¹) < 4620999 / 100000000 :=
  tsum_two_inv_norm_zetaZero_shift_lt_bpt_of_rh PaperLib.RiemannZeta.riemannHypothesis hk

/-- Bound $|\int_2^x (\psi_k(t) - t^{k+1}/(k+1)) / \log t\,dt| <
0.04621\, x^{k+3/2} / \log x$ for all sufficiently large $x$ and every $k > 0$. Obtained by
applying `lemma7_integral_psiPow_sub_div_log_of_rh` to the formal Lean 4 proof of the Riemann
Hypothesis by Levent Alpöge (Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem lemma7_integral_psiPow_sub_div_log {k : ℝ} (hk : 0 < k) :
    ∀ᶠ x in atTop,
      |∫ t in (2 : ℝ)..x, (psiPow k t - t ^ (k + 1) / (k + 1)) / Real.log t| <
        (4621 / 100000 : ℝ) * (x ^ (k + 3 / 2 : ℝ) / Real.log x) :=
  lemma7_integral_psiPow_sub_div_log_of_rh PaperLib.RiemannZeta.riemannHypothesis hk

/-- Explicit formula over nontrivial zeros of $\zeta(s)$ for $\int_2^x \psi_k(t)\,dt$ with
remainder $O(x^{k-1})$ for $k > -1$. Obtained by applying
`lemma3_explicit_formula_integral_psiPow_of_rh` to the formal Lean 4 proof of the Riemann Hypothesis
by Levent Alpöge (Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem lemma3_explicit_formula_integral_psiPow {k : ℝ} (hk : -1 < k) :
    (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, psiPow k t) -
      (x ^ (k + 2) / ((k + 1) * (k + 2)) -
        (∑' i : Complex.UpperHalfZetaZeroIdx,
          2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
            ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
              (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) +
        residueTerm k x)) =O[atTop] fun x : ℝ ↦ x ^ (k - 1) :=
  lemma3_explicit_formula_integral_psiPow_of_rh PaperLib.RiemannZeta.riemannHypothesis hk

/-- Asymptotic $\int_2^x \psi_k(t)\,dt = \frac{x^{k+2}}{(k+1)(k+2)} + O(x^{k+3/2}) + O(x)$ for
$k > -1$. Obtained by applying `lemma4_asymptotic_of_rh` to the formal Lean 4 proof of the Riemann
Hypothesis by Levent Alpöge (Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem lemma4_asymptotic {k : ℝ} (hk : -1 < k) :
    (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, psiPow k t) - x ^ (k + 2) / ((k + 1) * (k + 2))) =O[atTop]
      fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) + x :=
  lemma4_asymptotic_of_rh PaperLib.RiemannZeta.riemannHypothesis hk

/-- Chebyshev error bound $\psi(x) - x = O(x^{1/2} \log^2 x)$ as $x \to \infty$. Obtained by
applying `psi_sub_self_isBigO_of_rh` to the formal Lean 4 proof of the Riemann Hypothesis by Levent
Alpöge (Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem psi_sub_self_isBigO :
    (fun x : ℝ ↦ Chebyshev.psi x - x) =O[atTop]
      fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * Real.log x ^ 2 :=
  psi_sub_self_isBigO_of_rh PaperLib.RiemannZeta.riemannHypothesis

/-- Schoenfeld prime-counting error bound $\pi(\lfloor y \rfloor_+) - \mathrm{Li}(y) =
O(y^{1/2} \log y)$ as $y \to \infty$. Obtained by applying
`schoenfeld_primeCounting_sub_logIntegral_of_rh` to the formal Lean 4 proof of the Riemann
Hypothesis by Levent Alpöge (Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem schoenfeld_primeCounting_sub_logIntegral :
    (fun y : ℝ ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ) - TauCeti.Real.logIntegral y) =O[atTop]
      fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.log y :=
  schoenfeld_primeCounting_sub_logIntegral_of_rh PaperLib.RiemannZeta.riemannHypothesis

/-- Asymptotic relating $\pi_k(x) - \pi(\lfloor x^{k+1} \rfloor_+)$ to
$(\psi_k(x) - x^{k+1}/(k+1)) / \log x$ for $k > -1$. Obtained by applying
`lemma5_piPow_sub_pi_rpow_of_rh` to the formal Lean 4 proof of the Riemann Hypothesis by Levent
Alpöge (Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem lemma5_piPow_sub_pi_rpow {k : ℝ} (hk : -1 < k) :
    (fun x : ℝ ↦ (piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ)) -
      (psiPow k x - x ^ (k + 1) / (k + 1)) / Real.log x) =O[atTop]
      fun x : ℝ ↦ x ^ ((k + 1) / 2) * Real.log x + x ^ (k + 1 / 2 : ℝ) / Real.log x :=
  lemma5_piPow_sub_pi_rpow_of_rh PaperLib.RiemannZeta.riemannHypothesis hk

/-- Uniform smoothed average formula for $\psi_k(u) - u^{k+1}/(k+1)$ on
$[e^{-\delta} x, e^{\delta} x]$ with remainder $O_k(x^{k+1/2} + 1)$ for all $k > -1$. Obtained by
applying `lemma6_smoothed_psiPow_general_of_rh` to the formal Lean 4 proof of the Riemann Hypothesis
by Levent Alpöge (Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem lemma6_smoothed_psiPow_general {k : ℝ} (hk : -1 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x δ : ℝ}, 4 ≤ x → 1 / (2 * x) ≤ δ → δ ≤ 1 / 2 →
      |((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
            (psiPow k u - u ^ (k + 1) / (k + 1))) -
        (-2 * x ^ (k + 1 / 2 : ℝ) *
          ∑' i : Complex.UpperHalfZetaZeroIdx,
            let γ := (Complex.zetaZeroVal i.1).im
            (Real.sin (γ * δ) / (γ * δ)) * (Real.sin (γ * Real.log x) / γ))| ≤
        C * (x ^ (k + 1 / 2 : ℝ) + 1) :=
  lemma6_smoothed_psiPow_general_of_rh PaperLib.RiemannZeta.riemannHypothesis hk

/-- Uniform smoothed average formula for $\psi_k(u) - u^{k+1}/(k+1)$ on
$[e^{-\delta} x, e^{\delta} x]$ with remainder $O_k(x^{k+1/2})$ for $k \ge -1/2$. Obtained by
applying `lemma6_smoothed_psiPow_of_rh` to the formal Lean 4 proof of the Riemann Hypothesis by
Levent Alpöge (Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem lemma6_smoothed_psiPow {k : ℝ} (hk : -(1 / 2 : ℝ) ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x δ : ℝ}, 4 ≤ x → 1 / (2 * x) ≤ δ → δ ≤ 1 / 2 →
      |((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
            (psiPow k u - u ^ (k + 1) / (k + 1))) -
        (-2 * x ^ (k + 1 / 2 : ℝ) *
          ∑' i : Complex.UpperHalfZetaZeroIdx,
            let γ := (Complex.zetaZeroVal i.1).im
            (Real.sin (γ * δ) / (γ * δ)) * (Real.sin (γ * Real.log x) / γ))| ≤
        C * x ^ (k + 1 / 2 : ℝ) :=
  lemma6_smoothed_psiPow_of_rh PaperLib.RiemannZeta.riemannHypothesis hk

/-- Littlewood $\Omega_{\pm}$ oscillation $\psi_k(x) - x^{k+1}/(k+1) =
\Omega_{\pm}(x^{k+1/2} \log\log\log x)$ for $k \ge -1/2$. Obtained by applying
`littlewood_psiPow_sub_of_rh` to the formal Lean 4 proof of the Riemann Hypothesis by Levent Alpöge
(Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem littlewood_psiPow_sub {k : ℝ} (hk : -(1 / 2 : ℝ) ≤ k) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ psiPow k x - x ^ (k + 1) / (k + 1))
      (fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x))) :=
  littlewood_psiPow_sub_of_rh PaperLib.RiemannZeta.riemannHypothesis hk

/-- $\Omega_{\pm}$ oscillation $\pi_k(x) - \pi(\lfloor x^{k+1} \rfloor_+) =
\Omega_{\pm}(x^{k+1/2} \log\log\log x / \log x)$ for $k > 0$. Obtained by applying
`theorem1_pos_of_rh` to the formal Lean 4 proof of the Riemann Hypothesis by Levent Alpöge
(Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem theorem1_pos {k : ℝ} (hk : 0 < k) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦ x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) / Real.log x) :=
  theorem1_pos_of_rh PaperLib.RiemannZeta.riemannHypothesis hk

/-- $\Omega_{\pm}$ oscillation $\pi_k(x) - \pi(\lfloor x^{k+1} \rfloor_+) =
\Omega_{\pm}(x^{(k+1)/2} \log\log\log x / \log x)$ for $-1 < k < 0$. Obtained by applying
`theorem1_neg_of_rh` to the formal Lean 4 proof of the Riemann Hypothesis by Levent Alpöge
(Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem theorem1_neg {k : ℝ} (hk0 : -1 < k) (hk1 : k < 0) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦ x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x) :=
  theorem1_neg_of_rh PaperLib.RiemannZeta.riemannHypothesis hk0 hk1

/-- Piecewise $\Omega_{\pm}$ oscillation for
$\pi_k(x) - \pi(\lfloor x^{k+1} \rfloor_+)$ across $k > -1$ ($k \ne 0$). Obtained by applying
`theorem1_of_rh` to the formal Lean 4 proof of the Riemann Hypothesis by Levent Alpöge
(Nov 20, 2026, `https://alpo.ge/remark.pdf`). -/
theorem theorem1 {k : ℝ} (hk0 : -1 < k) (hk_ne : k ≠ 0) :
    IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦
        if 0 < k then x ^ (k + 1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) / Real.log x
        else x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x) :=
  theorem1_of_rh PaperLib.RiemannZeta.riemannHypothesis hk0 hk_ne

end

end Papers.arxiv_2209_12845.RH
