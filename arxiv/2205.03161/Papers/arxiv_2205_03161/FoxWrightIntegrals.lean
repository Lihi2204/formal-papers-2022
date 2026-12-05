module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. A. Dar, M. Kamarujjama, and R. B. Paris,
"A note on a generalisation of a definite integral involving the Bessel function of the first kind",
arXiv:2205.03161 (v1), https://arxiv.org/abs/2205.03161v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_03161.SeriesIntegrals

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.CotangentIntegral
import PaperLib.Analysis.SpecialFunctions.GammaRatio
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Fox--Wright Integral $F_3$, Hypergeometric Integral $F_4$, and Special Cases

This module formalizes Corollary 1 (`besselFoxWrightIntegral3_eq_tsum_pochhammer_of_one_lt`,
`besselFoxWrightIntegral3_eq_tsum_pochhammer_one`) for $F_3$, Corollary 2
(`besselFoxWrightIntegral4_eq_tsum_pochhammer_of_one_lt`,
`besselFoxWrightIntegral4_eq_tsum_pochhammer_one`) for $F_4$, the specializations to
Wright's function $\Phi$, the Wright--Maitland generalized Bessel function $J_\gamma^{\mu_0}$, and
the Mittag-Leffler function $E_{B_1, \beta_1}$, and divergence/sign counterexamples from
Section 3 of S. A. Dar, M. Kamarujjama, and R. B. Paris, `arXiv:2205.03161v1`.

## Main declarations

* `summable_foxWrightCoeff_div_factorial_rpow`,
  `besselFoxWrightIntegral3_eq_tsum_pochhammer_of_one_lt`,
  `besselFoxWrightIntegral3_eq_tsum_pochhammer_one`,
  `realBesselFoxWrightIntegral3_eq_tsum_pochhammer_of_one_lt`,
  `realBesselFoxWrightIntegral3_eq_tsum_pochhammer_one`: Corollary 1 ($F_3$).
* `summable_hypergeometricCoeff_div_factorial_rpow`,
  `besselFoxWrightIntegral4_eq_tsum_pochhammer_of_one_lt`,
  `besselFoxWrightIntegral4_eq_tsum_pochhammer_one`,
  `realBesselFoxWrightIntegral4_eq_tsum_pochhammer_of_one_lt`,
  `realBesselFoxWrightIntegral4_eq_tsum_pochhammer_one`: Corollary 2 ($F_4$).
* `besselFoxWrightIntegral3_wrightPhi_of_one_lt`,
  `besselFoxWrightIntegral3_wrightPhi_one`,
  `realBesselFoxWrightIntegral3_wrightPhi_of_one_lt`,
  `besselFoxWrightIntegral3_wrightBessel_neg_of_one_lt`,
  `besselFoxWrightIntegral3_wrightBessel_neg_one`,
  `besselFoxWrightIntegral3_wrightBessel_negArg_of_one_lt`,
  `besselFoxWrightIntegral3_wrightBessel_negArg_one`,
  `besselFoxWrightIntegral3_mittagLeffler_of_one_lt`,
  `besselFoxWrightIntegral3_mittagLeffler_one`: Section 3.1 special cases `(3.4)`--`(3.6)`.
* `counterexample_besselFoxWrightIntegral3_divergent`,
  `counterexample_besselFoxWrightIntegral4_critical`,
  `counterexample_besselFoxWrightIntegral3_wrightBessel_sign`,
  `counterexample_besselFoxWrightIntegral3_mittagLeffler_extra_factorial`: boundary and
  formula-discrepancy counterexamples.

## Source correspondence

* `main.tex` (`arXiv:2205.03161v1`, Section 1 & Section 3):
  `\label{e13}` (lines 79--81); `\label{e32}` (lines 197--205); `\label{e33}` (lines 207--214);
  Section 3.1 `\label{e34}`--`\label{e36}` (lines 220--240).

## Formalization Notes

* `arXiv:2205.03161v1`, Section 3, `\label{e32}` (lines 197--205): stated for all $A_j \ge 0$,
  $B_j \ge 0$, $\xi > 0$, $\mathrm{Re}(b) > 0$, $\mathrm{Re}(c) > 0$, the outer Fox--Wright
  series diverges when $\Delta < -1$ (`counterexample_besselFoxWrightIntegral3_divergent`).
* `arXiv:2205.03161v1`, Section 3, `\label{e33}` (lines 207--214): for $r = s + 1$, convergence
  requires $\mathrm{Re}(\sum \beta_j - \sum \alpha_i + \sigma) > 0$
  (`counterexample_besselFoxWrightIntegral4_critical`).
* `arXiv:2205.03161v1`, Section 3.1, `\label{e35}` (lines 228--233) and `\label{e13}` (line 80):
  line 80 literally prints $J_\nu^\mu(-z) = \Phi(\mu, \nu+1, -z) =
  \mathrm{Complex.wrightBessel}\;\nu\;\mu\;z$, whereas the cited reference `[K2, p. 438(1.3)]`
  defines $J_\nu^\mu(z) = \Phi(\mu, \nu+1, -z)$. Under line 228's stated substitution replacing
  $e^{-c x^\xi}$ by $-e^{-c x^\xi}$ in `(3.2)`, i.e., $\Phi(\mu_0, \gamma+1, -e^{-c x^\xi}) =
  \mathrm{Complex.wrightBessel}\;\gamma\;\mu_0\;(e^{-c x^\xi})$, the $k$-th numerator acquires
  $(-1)^k$, omitted in `(3.5)` (`besselFoxWrightIntegral3_wrightBessel_neg_of_one_lt`, `_one`,
  and `counterexample_besselFoxWrightIntegral3_wrightBessel_sign`); under standard `[K2]`
  $J_\gamma^{\mu_0}(-e^{-c x^\xi}) = \Phi(\mu_0, \gamma+1, e^{-c x^\xi})$, the unsigned `(3.4)`
  RHS holds (`besselFoxWrightIntegral3_wrightBessel_negArg_of_one_lt`, `_one`). The preprint
  also reuses $\mu$ for both the $x^\mu$ exponent and the Wright--Maitland index $\mu_0 > 0$.
* `arXiv:2205.03161v1`, Section 3.1, `\label{e36}` (lines 235--240): setting $r = s = 1$ and
  $\alpha_1 = A_1 = 1$ in `(3.2)` cancels $\Gamma(1 + k) = k!$ against $k!$ in the denominator,
  leaving $1 / \Gamma(\beta_1 + k B_1)$, whereas `(3.6)` prints $1 / (k!\,\Gamma(\beta_1 + k B_1))$
  (`counterexample_besselFoxWrightIntegral3_mittagLeffler_extra_factorial`). Moreover, each of
  `(3.4)`--`(3.6)` splits into $\xi > 1$ ($y > 0$) and $\xi = 1$ ($0 < y < \mathrm{Re}(b)$).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2205_03161

/-! ### Part 4: Fox--Wright Integral $F_3$, Hypergeometric Integral $F_4$, and Sharpness -/

section FoxWrightHypergeometricIntegrals

/-- Weighted summability of the Fox--Wright Gamma ratio divided by
$k!\,\mathrm{Re}(b + k c)^{\sigma_R}$ across the three convergence regimes ($\Delta > -1$;
$\Delta = -1$ with $\rho > 1$; or $\Delta = -1$, $\rho \ge 1$, $A_i > 0$, $B_j > 0$, and
$\mathrm{Re}(\mu^*) + \sigma_R > 1/2$). -/
theorem summable_foxWrightCoeff_div_factorial_rpow {r s : ℕ} (α : Fin r → ℂ) {A : Fin r → ℝ}
    (β : Fin s → ℂ) {B : Fin s → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j)
    {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re) {σR : ℝ} (hσR : 0 < σR)
    (hconv : -1 < Complex.genWrightDelta A B ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 < Complex.genWrightRadius A B) ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 ≤ Complex.genWrightRadius A B ∧
        (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧ 1 / 2 < (Complex.genWrightExcess α β).re + σR)) :
    Summable fun k : ℕ ↦
      ‖(∏ i, Complex.Gamma (α i + (k : ℂ) * (A i : ℂ))) /
        (∏ j, Complex.Gamma (β j + (k : ℂ) * (B j : ℂ)))‖ /
        ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ σR) := by
  let α' : Fin (r + 1) → ℂ := Fin.snoc α 1
  let A' : Fin (r + 1) → ℝ := Fin.snoc A 1
  let β' : Fin (s + 1) → ℂ := Fin.snoc β (1 + (σR : ℂ))
  let B' : Fin (s + 1) → ℝ := Fin.snoc B 1
  have hA' : ∀ i, 0 ≤ A' i :=
    fun i ↦ Fin.lastCases (by simp [A']) (fun j ↦ by simpa [A'] using hA j) i
  have hB' : ∀ j, 0 ≤ B' j :=
    fun j ↦ Fin.lastCases (by simp [B']) (fun l ↦ by simpa [B'] using hB l) j
  have hΔ' : Complex.genWrightDelta A' B' = Complex.genWrightDelta A B := by
    rw [Complex.genWrightDelta_def, Complex.genWrightDelta_def, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]; simp [A', B']
  have hρ' : Complex.genWrightRadius A' B' = Complex.genWrightRadius A B := by
    rw [Complex.genWrightRadius_def, Complex.genWrightRadius_def, Fin.prod_univ_castSucc,
      Fin.prod_univ_castSucc]; simp [A', B']
  have hμ' : (Complex.genWrightExcess α' β').re = (Complex.genWrightExcess α β).re + σR := by
    rw [Complex.genWrightExcess_def, Complex.genWrightExcess_def, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]; simp [α', β']; ring
  have hsum_fw : Summable fun k : ℕ ↦ ‖Complex.genWrightTerm α' A' β' B' 1 k‖ := by
    rcases hconv with h1 | ⟨h1, h2⟩ | ⟨h1, h2, hApos, hBpos, h3⟩
    · refine (Complex.summable_norm_genWright_term α' hA' β' (β := B')
        (by rw [← Complex.genWrightDelta_def, hΔ']; exact h1) 1).congr fun k ↦ ?_
      rw [Complex.genWrightTerm_def]
    · exact Complex.summable_norm_genWrightTerm_of_delta_eq_neg_one α' β' hA' hB' (hΔ' ▸ h1)
        (by simpa [hρ'] using h2)
    · exact Complex.summable_norm_genWrightTerm_of_delta_eq_neg_one_le
        (fun i ↦ Fin.lastCases (by simp [A']) (fun j ↦ by simpa [A'] using hApos j) i)
        (fun j ↦ Fin.lastCases (by simp [B']) (fun l ↦ by simpa [B'] using hBpos l) j)
        (hΔ' ▸ h1) (by simpa [hρ'] using h2) (hμ' ▸ h3)
  obtain ⟨R, _, C, hC, hG_le⟩ := Complex.exists_norm_Gamma_add_div_Gamma_le (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) (σR : ℂ)
  let N : ℕ := Nat.ceil R
  let m : ℝ := min b.re c.re
  have hm : 0 < m := lt_min hb hc
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((hsum_fw.comp_injective (add_left_injective N)).mul_left (m ^ (-σR) * C))
  let k := n + N
  have hkR : R ≤ (k : ℝ) + 1 :=
    (Nat.le_ceil R).trans (by exact_mod_cast (Nat.le_add_left N n).trans (Nat.le_succ k))
  let sk : ℂ := (((k : ℝ) + 1 : ℝ) : ℂ)
  have hsk_norm : ‖sk‖ = (k : ℝ) + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsk_arg : |sk.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg (by positivity), abs_zero]; linarith [Real.pi_pos]
  have hrat := hG_le sk hsk_arg (hsk_norm ▸ hkR)
  rw [Complex.ofReal_re, hsk_norm, norm_div] at hrat
  have hg1 : 0 < ‖Complex.Gamma sk‖ := norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by simp only [sk, Complex.ofReal_re]; positivity))
  have hg2 : 0 < ‖Complex.Gamma (sk + (σR : ℂ))‖ := norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos
      (by simp only [sk, Complex.add_re, Complex.ofReal_re]; positivity))
  have hk_rpow_pos : 0 < ((k : ℝ) + 1) ^ σR := Real.rpow_pos_of_pos (by positivity) σR
  have hinv_le : (((k : ℝ) + 1) ^ σR)⁻¹ ≤
      C * (‖Complex.Gamma sk‖ / ‖Complex.Gamma (sk + (σR : ℂ))‖) := by
    rw [inv_eq_one_div, div_le_iff₀ hk_rpow_pos,
      show C * (‖Complex.Gamma sk‖ / ‖Complex.Gamma (sk + (σR : ℂ))‖) * ((k : ℝ) + 1) ^ σR =
        (C * ((k : ℝ) + 1) ^ σR * ‖Complex.Gamma sk‖) / ‖Complex.Gamma (sk + (σR : ℂ))‖ by ring,
      one_le_div hg2]
    exact (div_le_iff₀ hg1).mp hrat
  have hbk_ge : m * ((k : ℝ) + 1) ≤ b.re + (k : ℝ) * c.re := by
    nlinarith [min_le_left b.re c.re, min_le_right b.re c.re, Nat.cast_nonneg (α := ℝ) k]
  have hrpow_inv : ((b.re + (k : ℝ) * c.re) ^ σR)⁻¹ ≤
      (m ^ (-σR) * C) * (‖Complex.Gamma sk‖ / ‖Complex.Gamma (sk + (σR : ℂ))‖) := by
    calc ((b.re + (k : ℝ) * c.re) ^ σR)⁻¹
        ≤ ((m * ((k : ℝ) + 1)) ^ σR)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos (by positivity) σR)
            (Real.rpow_le_rpow (by positivity) hbk_ge hσR.le)
      _ = m ^ (-σR) * (((k : ℝ) + 1) ^ σR)⁻¹ := by
          rw [Real.mul_rpow hm.le (by positivity), mul_inv, Real.rpow_neg hm.le]
      _ ≤ m ^ (-σR) * (C * (‖Complex.Gamma sk‖ / ‖Complex.Gamma (sk + (σR : ℂ))‖)) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (m ^ (-σR) * C) * (‖Complex.Gamma sk‖ / ‖Complex.Gamma (sk + (σR : ℂ))‖) := by ring
  have hterm_fw : ‖Complex.genWrightTerm α' A' β' B' 1 k‖ =
      (‖(∏ i, Complex.Gamma (α i + (k : ℂ) * (A i : ℂ))) /
        (∏ j, Complex.Gamma (β j + (k : ℂ) * (B j : ℂ)))‖ / (k.factorial : ℝ)) *
        (‖Complex.Gamma sk‖ / ‖Complex.Gamma (sk + (σR : ℂ))‖) := by
    rw [Complex.genWrightTerm_def, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [α', A', β', B', Fin.snoc_castSucc, Fin.snoc_last, Complex.ofReal_one, one_mul,
      one_pow]
    simp_rw [fun i ↦ mul_comm (A i : ℂ) (k : ℂ), fun j ↦ mul_comm (B j : ℂ) (k : ℂ)]
    rw [show (1 : ℂ) + (k : ℂ) = sk by dsimp [sk]; push_cast; ring,
      show 1 + (σR : ℂ) + (k : ℂ) = sk + (σR : ℂ) by dsimp [sk]; push_cast; ring,
      norm_mul, norm_div, norm_div, norm_mul, norm_mul, norm_one, Complex.norm_natCast, norm_div]
    ring
  dsimp only [Function.comp_apply]
  change _ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ σR) ≤
    (m ^ (-σR) * C) * ‖Complex.genWrightTerm α' A' β' B' 1 k‖
  rw [hterm_fw, div_mul_eq_div_div, div_eq_mul_inv _ ((b.re + (k : ℝ) * c.re) ^ σR),
    ← mul_assoc (m ^ (-σR) * C), mul_comm (m ^ (-σR) * C), mul_assoc]
  exact mul_le_mul_of_nonneg_left hrpow_inv (by positivity)

private lemma foxWright_exp_eq_tsum {r s : ℕ} (α : Fin r → ℂ) (A : Fin r → ℝ)
    (β : Fin s → ℂ) (B : Fin s → ℝ) (c : ℂ) (ξ x : ℝ) :
    Complex.genWright r s α A β B (Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) =
      ∑' k : ℕ, (((∏ i, Complex.Gamma (α i + (k : ℂ) * (A i : ℂ))) /
        (∏ j, Complex.Gamma (β j + (k : ℂ) * (B j : ℂ)))) / (k.factorial : ℂ)) *
        Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ)) := by
  rw [Complex.genWright_def]; refine tsum_congr fun k ↦ ?_
  have hexp : (Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) ^ k =
      Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [fun i ↦ mul_comm (A i : ℂ) (k : ℂ), fun j ↦ mul_comm (B j : ℂ) (k : ℂ)]
  rw [hexp]; ring

private lemma fubini_specialize_cpow_of_one_lt {Θ : ℕ → ℂ} {f : ℝ → ℂ} {μ b c ν : ℂ} {ξ y : ℝ}
    (hξ : 1 < ξ) (hb : 0 < b.re) (hc : 0 ≤ c.re) (hy : 0 < y) (hμν : -3 / 2 < (μ + ν).re)
    (hΘ : Summable fun k : ℕ ↦
      ‖Θ k‖ / ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ (foxWrightSigma μ ξ ν).re))
    (hf : ∀ x : ℝ, f x =
      ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ))) :
    let σ := foxWrightSigma μ ξ ν
    Summable (fun k : ℕ ↦ ‖(Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
      Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
        (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ)))‖) ∧
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
      f x * (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) ∧
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
      f x * (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * (ξ : ℂ))) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ))) := by
  obtain ⟨hsum, hint, hfub, heval⟩ :=
    besselFoxWrightIntegral2_eq_tsum_cpow_of_one_lt hξ hb hc hy hμν hΘ
  refine ⟨hsum, hint.congr_fun (fun x _ ↦ by rw [hf x]) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [hf x], hfub, heval]

private lemma foxWrightSigma_re_pos_of_one_lt {μ ν : ℂ} {ξ : ℝ} (hξ : 1 < ξ)
    (hμν : -3 / 2 < (μ + ν).re) : 0 < (foxWrightSigma μ ξ ν).re := by
  rw [foxWrightSigma_re]
  exact div_pos (by rw [Complex.add_re] at hμν; linarith)
    (mul_pos two_pos (zero_lt_one.trans hξ))

private lemma foxWrightSigma_re_pos_one {μ ν : ℂ} (hμν : -3 / 2 < (μ + ν).re) :
    0 < (foxWrightSigma μ 1 ν).re := by
  rw [foxWrightSigma_re]
  exact div_pos (by rw [Complex.add_re] at hμν; linarith) (by positivity)

/-- Shifted-power series evaluation and integrability of $F_3$ in $\xi > 1$ across the three
Fox--Wright convergence regimes. -/
theorem besselFoxWrightIntegral3_eq_tsum_cpow_of_one_lt {r s : ℕ} (α : Fin r → ℂ) {A : Fin r → ℝ}
    (β : Fin s → ℂ) {B : Fin s → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j)
    {μ b c ν : ℂ} {ξ y : ℝ} (hξ : 1 < ξ) (hb : 0 < b.re) (hc : 0 < c.re) (hy : 0 < y)
    (hμν : -3 / 2 < (μ + ν).re)
    (hconv : -1 < Complex.genWrightDelta A B ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 < Complex.genWrightRadius A B) ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 ≤ Complex.genWrightRadius A B ∧
        (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
        1 / 2 < (Complex.genWrightExcess α β + foxWrightSigma μ ξ ν).re)) :
    let σ := foxWrightSigma μ ξ ν
    let Θ : ℕ → ℂ := fun k ↦ (∏ i, Complex.Gamma (α i + (k : ℂ) * (A i : ℂ))) /
      (∏ j, Complex.Gamma (β j + (k : ℂ) * (B j : ℂ)))
    Summable (fun k : ℕ ↦ ‖(Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
      Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
        (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ)))‖) ∧
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
      Complex.genWright r s α A β B (Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) ∧
    besselFoxWrightIntegral3 α A β B μ ξ b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * (ξ : ℂ))) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ))) := by
  intro σ Θ
  have hΘ := summable_foxWrightCoeff_div_factorial_rpow α β hA hB hb hc
    (foxWrightSigma_re_pos_of_one_lt hξ hμν) (by
    rcases hconv with h1 | ⟨h1, h2⟩ | ⟨h1, h2, hApos, hBpos, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · refine Or.inr (Or.inr ⟨h1, h2, hApos, hBpos, ?_⟩)
      rw [Complex.add_re] at h3; exact h3)
  rw [besselFoxWrightIntegral3_def]
  exact fubini_specialize_cpow_of_one_lt hξ hb hc.le hy hμν hΘ (foxWright_exp_eq_tsum α A β B c ξ)

/-- Shifted-power series evaluation and integrability of $F_3$ at $\xi = 1$ inside
$0 < y < \mathrm{Re}(b)$ across the three Fox--Wright convergence regimes. -/
theorem besselFoxWrightIntegral3_eq_tsum_cpow_one {r s : ℕ} (α : Fin r → ℂ) {A : Fin r → ℝ}
    (β : Fin s → ℂ) {B : Fin s → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j)
    {μ b c ν : ℂ} {y : ℝ} (hy : 0 < y) (hyb : y < b.re) (hc : 0 < c.re)
    (hμν : -3 / 2 < (μ + ν).re)
    (hconv : -1 < Complex.genWrightDelta A B ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 < Complex.genWrightRadius A B) ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 ≤ Complex.genWrightRadius A B ∧
        (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
        1 / 2 < (Complex.genWrightExcess α β + foxWrightSigma μ 1 ν).re)) :
    let σ := foxWrightSigma μ 1 ν
    let Θ : ℕ → ℂ := fun k ↦ (∏ i, Complex.Gamma (α i + (k : ℂ) * (A i : ℂ))) /
      (∏ j, Complex.Gamma (β j + (k : ℂ) * (B j : ℂ)))
    Summable (fun k : ℕ ↦ ‖(Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
      Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
        (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2))‖) ∧
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ)) *
      Complex.genWright r s α A β B (Complex.exp (-c * (x : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) ∧
    besselFoxWrightIntegral3 α A β B μ 1 b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / (2 : ℂ) ^ ν) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
          Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)) := by
  intro σ Θ
  have hΘ := summable_foxWrightCoeff_div_factorial_rpow α β hA hB (hy.trans hyb) hc
    (foxWrightSigma_re_pos_one hμν) (by
    rcases hconv with h1 | ⟨h1, h2⟩ | ⟨h1, h2, hApos, hBpos, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · refine Or.inr (Or.inr ⟨h1, h2, hApos, hBpos, ?_⟩)
      rw [Complex.add_re] at h3; exact h3)
  obtain ⟨hsum, hint, hfub, heval⟩ :=
    besselFoxWrightIntegral2_eq_tsum_cpow_one hy hyb hc.le hμν hΘ
  have hpt (x : ℝ) : Complex.genWright r s α A β B (Complex.exp (-c * (x : ℂ))) =
      ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ)) := by
    simpa only [Complex.ofReal_one, Complex.cpow_one] using foxWright_exp_eq_tsum α A β B c 1 x
  refine ⟨hsum, hint.congr_fun (fun x _ ↦ by rw [hpt x]) measurableSet_Ioi, ?_⟩
  rw [besselFoxWrightIntegral3_def, setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
    simp only [Complex.ofReal_one, Complex.cpow_one]; rw [hpt x], hfub, heval]

/-- Pochhammer-ratio series evaluation of $F_3$ in $\xi > 1$ across the three Fox--Wright
convergence regimes. -/
theorem besselFoxWrightIntegral3_eq_tsum_pochhammer_of_one_lt {r s : ℕ} (α : Fin r → ℂ)
    {A : Fin r → ℝ} (β : Fin s → ℂ) {B : Fin s → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j)
    {μ b c ν : ℂ} {ξ y : ℝ} (hξ : 1 < ξ) (hb : 0 < b.re) (hc : 0 < c.re) (hy : 0 < y)
    (hμν : -3 / 2 < (μ + ν).re)
    (hconv : -1 < Complex.genWrightDelta A B ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 < Complex.genWrightRadius A B) ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 ≤ Complex.genWrightRadius A B ∧
        (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
        1 / 2 < (Complex.genWrightExcess α β + foxWrightSigma μ ξ ν).re)) :
    let σ := foxWrightSigma μ ξ ν
    besselFoxWrightIntegral3 α A β B μ ξ b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ * (ξ : ℂ))) *
        ∑' k : ℕ, (((∏ i, Complex.Gamma (α i + (k : ℂ) * (A i : ℂ))) /
            ((k.factorial : ℂ) * ∏ j, Complex.Gamma (β j + (k : ℂ) * (B j : ℂ)))) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ)))) := by
  intro σ
  rw [(besselFoxWrightIntegral3_eq_tsum_cpow_of_one_lt α β hA hB hξ hb hc hy hμν hconv).2.2,
    cpow_tsum_eq_pochhammer_tsum _ hb (fun h ↦ by simp [h] at hc) hc.le
      (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hξ).ne')]
  congr 1; exact tsum_congr fun _ ↦ by rw [div_div, mul_comm (∏ j, _)]

/-- Pochhammer-ratio series evaluation of $F_3$ at $\xi = 1$ inside $0 < y < \mathrm{Re}(b)$ across
the three Fox--Wright convergence regimes. -/
theorem besselFoxWrightIntegral3_eq_tsum_pochhammer_one {r s : ℕ} (α : Fin r → ℂ)
    {A : Fin r → ℝ} (β : Fin s → ℂ) {B : Fin s → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j)
    {μ b c ν : ℂ} {y : ℝ} (hy : 0 < y) (hyb : y < b.re) (hc : 0 < c.re)
    (hμν : -3 / 2 < (μ + ν).re)
    (hconv : -1 < Complex.genWrightDelta A B ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 < Complex.genWrightRadius A B) ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 ≤ Complex.genWrightRadius A B ∧
        (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
        1 / 2 < (Complex.genWrightExcess α β + foxWrightSigma μ 1 ν).re)) :
    let σ := foxWrightSigma μ 1 ν
    besselFoxWrightIntegral3 α A β B μ 1 b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ)) *
        ∑' k : ℕ, (((∏ i, Complex.Gamma (α i + (k : ℂ) * (A i : ℂ))) /
            ((k.factorial : ℂ) * ∏ j, Complex.Gamma (β j + (k : ℂ) * (B j : ℂ)))) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2))) := by
  intro σ
  have h := cpow_tsum_eq_pochhammer_tsum
    (Θ := fun k ↦ (∏ i, Complex.Gamma (α i + (k : ℂ) * (A i : ℂ))) /
      (∏ j, Complex.Gamma (β j + (k : ℂ) * (B j : ℂ))))
    (ν := ν) (σ := σ) (d := 1) (y := y)
    (fun k ↦ Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
      (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)))
    (hy.trans hyb) (fun h0 ↦ by simp [h0] at hc) hc.le one_ne_zero
  simp only [mul_one] at h
  rw [(besselFoxWrightIntegral3_eq_tsum_cpow_one α β hA hB hy hyb hc hμν hconv).2.2, h]
  congr 1; exact tsum_congr fun _ ↦ by rw [div_div, mul_comm (∏ j, _)]

/-- Real Pochhammer-ratio series evaluation of $F_3$ in $\xi > 1$. -/
theorem realBesselFoxWrightIntegral3_eq_tsum_pochhammer_of_one_lt {r s : ℕ} (α : Fin r → ℝ)
    {A : Fin r → ℝ} (β : Fin s → ℝ) {B : Fin s → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j)
    {μ ξ b c ν y : ℝ} (hξ : 1 < ξ) (hb : 0 < b) (hc : 0 < c) (hy : 0 < y)
    (hμν : -3 / 2 < μ + ν)
    (hconv : -1 < Complex.genWrightDelta A B ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 < Complex.genWrightRadius A B) ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 ≤ Complex.genWrightRadius A B ∧
        (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
        1 / 2 < (∑ j, β j) - (∑ i, α i) + ((r : ℝ) - (s : ℝ)) / 2 +
          (2 * μ + 2 * ν + 3) / (2 * ξ))) :
    let σ := (2 * μ + 2 * ν + 3) / (2 * ξ)
    realBesselFoxWrightIntegral3 α A β B μ ξ b c ν y =
      (y ^ (ν + 1 / 2) / (2 ^ ν * b ^ σ * ξ)) *
        ∑' k : ℕ, (((∏ i, Real.Gamma (α i + (k : ℝ) * A i)) /
            ((k.factorial : ℝ) * ∏ j, Real.Gamma (β j + (k : ℝ) * B j))) *
          (((ascPochhammer ℝ k).eval (b / c) / (ascPochhammer ℝ k).eval (1 + b / c)) ^ σ) *
          Real.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-y ^ 2 / (4 * (b + (k : ℝ) * c) ^ (2 / ξ)))) := by
  intro σ; apply Complex.ofReal_injective
  have hex : (Complex.genWrightExcess (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) +
      foxWrightSigma (μ : ℂ) ξ (ν : ℂ)).re =
      (∑ j, β j) - (∑ i, α i) + ((r : ℝ) - (s : ℝ)) / 2 + σ := by
    rw [foxWrightSigma_ofReal, Complex.genWrightExcess_def]
    simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re,
      Complex.re_sum, Complex.natCast_re]; rfl
  have hcast := ofReal_pochhammer_series_of_one_lt
    (fun k ↦ (∏ i, Real.Gamma (α i + (k : ℝ) * A i)) / ∏ j, Real.Gamma (β j + (k : ℝ) * B j))
    (fun k ↦ (∏ i, Complex.Gamma ((α i : ℂ) + (k : ℂ) * (A i : ℂ))) /
      ((k.factorial : ℂ) * ∏ j, Complex.Gamma ((β j : ℂ) + (k : ℂ) * (B j : ℂ))))
    (fun k ↦ by
      rw [Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_prod, div_div,
        mul_comm (∏ j, _) (k.factorial : ℂ)]
      congr 1; · exact prod_congr rfl fun i _ ↦ by rw [← Complex.Gamma_ofReal]; push_cast; rfl
      · congr 1; exact prod_congr rfl fun j _ ↦ by rw [← Complex.Gamma_ofReal]; push_cast; rfl)
    (μ := μ) (ξ := ξ) (ν := ν) (y := y) hb hc hy
  simp_rw [div_div, mul_comm (∏ j, _) (Nat.factorial _ : ℝ)] at hcast
  rw [ofReal_realBesselFoxWrightIntegral3 α A β B μ ξ b c ν hy.le, hcast,
    besselFoxWrightIntegral3_eq_tsum_pochhammer_of_one_lt _ _ hA hB hξ (by simpa using hb)
      (by simpa using hc) hy (by simpa [Complex.add_re] using hμν) (by
        rcases hconv with h1 | ⟨h1, h2⟩ | ⟨h1, h2, hApos, hBpos, h3⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, hApos, hBpos, hex.symm ▸ h3⟩))]

/-- Real Pochhammer-ratio series evaluation of $F_3$ at $\xi = 1$ inside $0 < y < b$. -/
theorem realBesselFoxWrightIntegral3_eq_tsum_pochhammer_one {r s : ℕ} (α : Fin r → ℝ)
    {A : Fin r → ℝ} (β : Fin s → ℝ) {B : Fin s → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j)
    {μ b c ν y : ℝ} (hy : 0 < y) (hyb : y < b) (hc : 0 < c) (hμν : -3 / 2 < μ + ν)
    (hconv : -1 < Complex.genWrightDelta A B ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 < Complex.genWrightRadius A B) ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 ≤ Complex.genWrightRadius A B ∧
        (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
        1 / 2 < (∑ j, β j) - (∑ i, α i) + ((r : ℝ) - (s : ℝ)) / 2 + (μ + ν + 3 / 2))) :
    let σ := μ + ν + 3 / 2
    realBesselFoxWrightIntegral3 α A β B μ 1 b c ν y =
      (y ^ (ν + 1 / 2) / (2 ^ ν * b ^ σ)) *
        ∑' k : ℕ, (((∏ i, Real.Gamma (α i + (k : ℝ) * A i)) /
            ((k.factorial : ℝ) * ∏ j, Real.Gamma (β j + (k : ℝ) * B j))) *
          (((ascPochhammer ℝ k).eval (b / c) / (ascPochhammer ℝ k).eval (1 + b / c)) ^ σ) *
          Real.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-y ^ 2 / (4 * (b + (k : ℝ) * c) ^ 2))) := by
  intro σ; have hb : 0 < b := hy.trans hyb; apply Complex.ofReal_injective
  have hex : (Complex.genWrightExcess (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ)) +
      foxWrightSigma (μ : ℂ) 1 (ν : ℂ)).re =
      (∑ j, β j) - (∑ i, α i) + ((r : ℝ) - (s : ℝ)) / 2 + σ := by
    rw [foxWrightSigma_ofReal, Complex.genWrightExcess_def]
    simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re,
      Complex.re_sum, Complex.natCast_re]
    dsimp [σ]; ring
  have hcast := ofReal_pochhammer_series_one
    (fun k ↦ (∏ i, Real.Gamma (α i + (k : ℝ) * A i)) / ∏ j, Real.Gamma (β j + (k : ℝ) * B j))
    (fun k ↦ (∏ i, Complex.Gamma ((α i : ℂ) + (k : ℂ) * (A i : ℂ))) /
      ((k.factorial : ℂ) * ∏ j, Complex.Gamma ((β j : ℂ) + (k : ℂ) * (B j : ℂ))))
    (fun k ↦ by
      rw [Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_prod, div_div,
        mul_comm (∏ j, _) (k.factorial : ℂ)]
      congr 1; · exact prod_congr rfl fun i _ ↦ by rw [← Complex.Gamma_ofReal]; push_cast; rfl
      · congr 1; exact prod_congr rfl fun j _ ↦ by rw [← Complex.Gamma_ofReal]; push_cast; rfl)
    (μ := μ) (ν := ν) (y := y) hb hc hy
  simp_rw [div_div, mul_comm (∏ j, _) (Nat.factorial _ : ℝ)] at hcast
  rw [ofReal_realBesselFoxWrightIntegral3 α A β B μ 1 b c ν hy.le, hcast,
    besselFoxWrightIntegral3_eq_tsum_pochhammer_one _ _ hA hB hy (by simpa using hyb)
      (by simpa using hc) (by simpa [Complex.add_re] using hμν) (by
        rcases hconv with h1 | ⟨h1, h2⟩ | ⟨h1, h2, hApos, hBpos, h3⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, hApos, hBpos, hex.symm ▸ h3⟩))]

private lemma ascPochhammer_eval_neg_nat_eq_zero {m k : ℕ} (hmk : m < k) :
    (ascPochhammer ℂ k).eval (-(m : ℂ)) = 0 := by
  induction k with
  | zero => omega
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmk) with hlt | rfl
    · rw [ih hlt, zero_mul]
    · simp

private lemma gamma_add_nat_eq_mul_pochhammer {w : ℂ} (hw : ∀ m : ℕ, w ≠ -(m : ℂ)) (k : ℕ) :
    Complex.Gamma (w + (k : ℂ)) = Complex.Gamma w * (ascPochhammer ℂ k).eval w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk : w + (k : ℂ) ≠ 0 := fun h ↦ hw k (eq_neg_of_add_eq_zero_left h)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one (w + k) hwk, ih,
      ascPochhammer_succ_eval]; ring

/-- Weighted summability of the generalized hypergeometric Pochhammer ratio divided by
$k!\,\mathrm{Re}(b + k c)^{\sigma_R}$ for $r \le s$, or $r = s + 1$ with
$\mathrm{Re}(\sum \beta_j - \sum \alpha_i) + \sigma_R > 0$ (including polynomial cases where some
$\alpha_i \in -\mathbb{N}$). -/
theorem summable_hypergeometricCoeff_div_factorial_rpow {r s : ℕ} (α : Fin r → ℂ) {β : Fin s → ℂ}
    (hβ : ∀ j (m : ℕ), β j ≠ -(m : ℂ)) {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re)
    {σR : ℝ} (hσR : 0 < σR)
    (hconv : r ≤ s ∨ (r = s + 1 ∧ 0 < ((∑ j, β j) - (∑ i, α i)).re + σR)) :
    Summable fun k : ℕ ↦
      ‖(∏ i, (ascPochhammer ℂ k).eval (α i)) / (∏ j, (ascPochhammer ℂ k).eval (β j))‖ /
        ((Nat.factorial k : ℝ) * (b.re + (k : ℝ) * c.re) ^ σR) := by
  by_cases hpole : ∃ i, ∃ m : ℕ, α i = -(m : ℂ)
  · obtain ⟨i₀, m, hi₀⟩ := hpole
    refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun k hk ↦ ?_
    have hmk : m < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (hi₀ ▸ ascPochhammer_eval_neg_nat_eq_zero hmk),
      zero_div, norm_zero, zero_div]
  · push Not at hpole
    let C₀ : ℂ := (∏ i, Complex.Gamma (α i)) / (∏ j, Complex.Gamma (β j))
    have hC₀_ne : C₀ ≠ 0 := div_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.Gamma_ne_zero (hpole i))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.Gamma_ne_zero (hβ j))
    have hfw := summable_foxWrightCoeff_div_factorial_rpow α (A := fun _ ↦ 1) β (B := fun _ ↦ 1)
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) hb hc hσR ?_
    · refine ((hfw.mul_left ‖C₀‖⁻¹).congr fun k ↦ ?_)
      have h1 : (∏ i, Complex.Gamma (α i + (k : ℂ) * ((1 : ℝ) : ℂ))) =
          (∏ i, Complex.Gamma (α i)) * ∏ i, (ascPochhammer ℂ k).eval (α i) :=
        (Finset.prod_congr rfl fun i _ ↦ by
          rw [Complex.ofReal_one, mul_one]; exact gamma_add_nat_eq_mul_pochhammer (hpole i) k).trans
          Finset.prod_mul_distrib
      have h2 : (∏ j, Complex.Gamma (β j + (k : ℂ) * ((1 : ℝ) : ℂ))) =
          (∏ j, Complex.Gamma (β j)) * ∏ j, (ascPochhammer ℂ k).eval (β j) :=
        (Finset.prod_congr rfl fun j _ ↦ by
          rw [Complex.ofReal_one, mul_one]; exact gamma_add_nat_eq_mul_pochhammer (hβ j) k).trans
          Finset.prod_mul_distrib
      have hid : (∏ i, Complex.Gamma (α i + (k : ℂ) * ((1 : ℝ) : ℂ))) /
          (∏ j, Complex.Gamma (β j + (k : ℂ) * ((1 : ℝ) : ℂ))) =
          C₀ * ((∏ i, (ascPochhammer ℂ k).eval (α i)) /
            (∏ j, (ascPochhammer ℂ k).eval (β j))) := by rw [h1, h2]; dsimp [C₀]; ring
      rw [hid, norm_mul, ← mul_div_assoc, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hC₀_ne)]
    · rcases hconv with hrs | ⟨hrs, hex⟩
      · left; rw [Complex.genWrightDelta_def]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hrs' : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
        linarith
      · right; right
        refine ⟨by rw [Complex.genWrightDelta_def]; simp [hrs],
          by rw [Complex.genWrightRadius_def]; simp, fun _ ↦ one_pos, fun _ ↦ one_pos, ?_⟩
        rw [Complex.genWrightExcess_def]
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.natCast_re]
        rw [Complex.sub_re] at hex
        subst hrs; push_cast; linarith

private lemma generalized_exp_eq_tsum {r s : ℕ} (α : Fin r → ℂ) (β : Fin s → ℂ) (c : ℂ) (ξ x : ℝ) :
    Hypergeometric.generalized α β (Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) =
      ∑' k : ℕ, (((∏ i, (ascPochhammer ℂ k).eval (α i)) /
        (∏ j, (ascPochhammer ℂ k).eval (β j))) / (k.factorial : ℂ)) *
        Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ)) := by
  rw [Hypergeometric.generalized_def]; refine tsum_congr fun k ↦ ?_
  have hexp : (Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) ^ k =
      Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [Hypergeometric.generalizedCoeff_def, hexp]; ring

/-- Shifted-power series evaluation and integrability of $F_4$ in $\xi > 1$ for $r \le s$, or
$r = s + 1$ with $\mathrm{Re}(\sum \beta_j - \sum \alpha_i + \sigma) > 0$. -/
theorem besselFoxWrightIntegral4_eq_tsum_cpow_of_one_lt {r s : ℕ} (α : Fin r → ℂ) {β : Fin s → ℂ}
    (hβ : ∀ j (m : ℕ), β j ≠ -(m : ℂ)) {μ b c ν : ℂ} {ξ y : ℝ}
    (hξ : 1 < ξ) (hb : 0 < b.re) (hc : 0 < c.re) (hy : 0 < y) (hμν : -3 / 2 < (μ + ν).re)
    (hconv : r ≤ s ∨ (r = s + 1 ∧ 0 < ((∑ j, β j) - (∑ i, α i) + foxWrightSigma μ ξ ν).re)) :
    let σ := foxWrightSigma μ ξ ν
    let Θ : ℕ → ℂ := fun k ↦
      (∏ i, (ascPochhammer ℂ k).eval (α i)) / (∏ j, (ascPochhammer ℂ k).eval (β j))
    Summable (fun k : ℕ ↦ ‖(Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
      Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
        (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ)))‖) ∧
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
      Hypergeometric.generalized α β (Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) ∧
    besselFoxWrightIntegral4 α β μ ξ b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * (ξ : ℂ))) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ))) := by
  intro σ Θ
  have hΘ := summable_hypergeometricCoeff_div_factorial_rpow α hβ hb hc
    (foxWrightSigma_re_pos_of_one_lt hξ hμν)
    (by
      rcases hconv with hrs | ⟨hrs, h3⟩
      · exact Or.inl hrs
      · refine Or.inr ⟨hrs, ?_⟩
        rw [Complex.add_re] at h3; exact h3)
  rw [besselFoxWrightIntegral4_def]
  exact fubini_specialize_cpow_of_one_lt hξ hb hc.le hy hμν hΘ (generalized_exp_eq_tsum α β c ξ)

/-- Shifted-power series evaluation and integrability of $F_4$ at $\xi = 1$ inside
$0 < y < \mathrm{Re}(b)$ for $r \le s$, or $r = s + 1$ with
$\mathrm{Re}(\sum \beta_j - \sum \alpha_i + \sigma) > 0$. -/
theorem besselFoxWrightIntegral4_eq_tsum_cpow_one {r s : ℕ} (α : Fin r → ℂ) {β : Fin s → ℂ}
    (hβ : ∀ j (m : ℕ), β j ≠ -(m : ℂ)) {μ b c ν : ℂ} {y : ℝ}
    (hy : 0 < y) (hyb : y < b.re) (hc : 0 < c.re) (hμν : -3 / 2 < (μ + ν).re)
    (hconv : r ≤ s ∨ (r = s + 1 ∧ 0 < ((∑ j, β j) - (∑ i, α i) + foxWrightSigma μ 1 ν).re)) :
    let σ := foxWrightSigma μ 1 ν
    let Θ : ℕ → ℂ := fun k ↦
      (∏ i, (ascPochhammer ℂ k).eval (α i)) / (∏ j, (ascPochhammer ℂ k).eval (β j))
    Summable (fun k : ℕ ↦ ‖(Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
      Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
        (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2))‖) ∧
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ)) *
      Hypergeometric.generalized α β (Complex.exp (-c * (x : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) ∧
    besselFoxWrightIntegral4 α β μ 1 b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / (2 : ℂ) ^ ν) *
        ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * (b + (k : ℂ) * c) ^ (-σ) *
          Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)) := by
  intro σ Θ
  have hΘ := summable_hypergeometricCoeff_div_factorial_rpow α hβ (hy.trans hyb) hc
    (foxWrightSigma_re_pos_one hμν) (by
      rcases hconv with hrs | ⟨hrs, h3⟩
      · exact Or.inl hrs
      · refine Or.inr ⟨hrs, ?_⟩
        rw [Complex.add_re] at h3; exact h3)
  obtain ⟨hsum, hint, hfub, heval⟩ :=
    besselFoxWrightIntegral2_eq_tsum_cpow_one hy hyb hc.le hμν hΘ
  have hpt (x : ℝ) : Hypergeometric.generalized α β (Complex.exp (-c * (x : ℂ))) =
      ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ)) := by
    simpa only [Complex.ofReal_one, Complex.cpow_one] using generalized_exp_eq_tsum α β c 1 x
  refine ⟨hsum, hint.congr_fun (fun x _ ↦ by rw [hpt x]) measurableSet_Ioi, ?_⟩
  rw [besselFoxWrightIntegral4_def,
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      simp only [Complex.ofReal_one, Complex.cpow_one]; rw [hpt x], hfub, heval]

/-- Pochhammer-ratio series evaluation of $F_4$ in $\xi > 1$ for $r \le s$, or $r = s + 1$ with
$\mathrm{Re}(\sum \beta_j - \sum \alpha_i + \sigma) > 0$. -/
theorem besselFoxWrightIntegral4_eq_tsum_pochhammer_of_one_lt {r s : ℕ} (α : Fin r → ℂ)
    {β : Fin s → ℂ} (hβ : ∀ j (m : ℕ), β j ≠ -(m : ℂ)) {μ b c ν : ℂ} {ξ y : ℝ}
    (hξ : 1 < ξ) (hb : 0 < b.re) (hc : 0 < c.re) (hy : 0 < y) (hμν : -3 / 2 < (μ + ν).re)
    (hconv : r ≤ s ∨ (r = s + 1 ∧ 0 < ((∑ j, β j) - (∑ i, α i) + foxWrightSigma μ ξ ν).re)) :
    let σ := foxWrightSigma μ ξ ν
    besselFoxWrightIntegral4 α β μ ξ b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ * (ξ : ℂ))) *
        ∑' k : ℕ, (((∏ i, (ascPochhammer ℂ k).eval (α i)) /
            ((k.factorial : ℂ) * ∏ j, (ascPochhammer ℂ k).eval (β j))) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ)))) := by
  intro σ
  rw [(besselFoxWrightIntegral4_eq_tsum_cpow_of_one_lt α hβ hξ hb hc hy hμν hconv).2.2,
    cpow_tsum_eq_pochhammer_tsum _ hb (fun h ↦ by simp [h] at hc) hc.le
      (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hξ).ne')]
  congr 1; exact tsum_congr fun _ ↦ by rw [div_div, mul_comm (∏ j, _)]

/-- Pochhammer-ratio series evaluation of $F_4$ at $\xi = 1$ inside $0 < y < \mathrm{Re}(b)$ for
$r \le s$, or $r = s + 1$ with $\mathrm{Re}(\sum \beta_j - \sum \alpha_i + \sigma) > 0$. -/
theorem besselFoxWrightIntegral4_eq_tsum_pochhammer_one {r s : ℕ} (α : Fin r → ℂ)
    {β : Fin s → ℂ} (hβ : ∀ j (m : ℕ), β j ≠ -(m : ℂ)) {μ b c ν : ℂ} {y : ℝ}
    (hy : 0 < y) (hyb : y < b.re) (hc : 0 < c.re) (hμν : -3 / 2 < (μ + ν).re)
    (hconv : r ≤ s ∨ (r = s + 1 ∧ 0 < ((∑ j, β j) - (∑ i, α i) + foxWrightSigma μ 1 ν).re)) :
    let σ := foxWrightSigma μ 1 ν
    besselFoxWrightIntegral4 α β μ 1 b c ν y =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ)) *
        ∑' k : ℕ, (((∏ i, (ascPochhammer ℂ k).eval (α i)) /
            ((k.factorial : ℂ) * ∏ j, (ascPochhammer ℂ k).eval (β j))) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2))) := by
  intro σ
  have h := cpow_tsum_eq_pochhammer_tsum
    (Θ := fun k ↦ (∏ i, (ascPochhammer ℂ k).eval (α i)) / (∏ j, (ascPochhammer ℂ k).eval (β j)))
    (ν := ν) (σ := σ) (d := 1) (y := y)
    (fun k ↦ Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
      (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)))
    (hy.trans hyb) (fun h0 ↦ by simp [h0] at hc) hc.le one_ne_zero
  simp only [mul_one] at h
  rw [(besselFoxWrightIntegral4_eq_tsum_cpow_one α hβ hy hyb hc hμν hconv).2.2, h]
  congr 1; exact tsum_congr fun _ ↦ by rw [div_div, mul_comm (∏ j, _)]

/-- Real Pochhammer-ratio series evaluation of $F_4$ in $\xi > 1$. -/
theorem realBesselFoxWrightIntegral4_eq_tsum_pochhammer_of_one_lt {r s : ℕ} (α : Fin r → ℝ)
    {β : Fin s → ℝ} (hβ : ∀ j (m : ℕ), β j ≠ -(m : ℝ)) {μ ξ b c ν y : ℝ}
    (hξ : 1 < ξ) (hb : 0 < b) (hc : 0 < c) (hy : 0 < y) (hμν : -3 / 2 < μ + ν)
    (hconv : r ≤ s ∨ (r = s + 1 ∧ 0 < (∑ j, β j) - (∑ i, α i) + (2 * μ + 2 * ν + 3) / (2 * ξ))) :
    let σ := (2 * μ + 2 * ν + 3) / (2 * ξ)
    realBesselFoxWrightIntegral4 α β μ ξ b c ν y =
      (y ^ (ν + 1 / 2) / (2 ^ ν * b ^ σ * ξ)) *
        ∑' k : ℕ, (((∏ i, (ascPochhammer ℝ k).eval (α i)) /
            ((k.factorial : ℝ) * ∏ j, (ascPochhammer ℝ k).eval (β j))) *
          (((ascPochhammer ℝ k).eval (b / c) / (ascPochhammer ℝ k).eval (1 + b / c)) ^ σ) *
          Real.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-y ^ 2 / (4 * (b + (k : ℝ) * c) ^ (2 / ξ)))) := by
  intro σ; apply Complex.ofReal_injective
  have hβC : ∀ j (m : ℕ), (β j : ℂ) ≠ -(m : ℂ) := fun j m h ↦
    hβ j m (Complex.ofReal_injective (by simpa using h))
  have hcast := ofReal_pochhammer_series_of_one_lt
    (fun k ↦ (∏ i, (ascPochhammer ℝ k).eval (α i)) / ∏ j, (ascPochhammer ℝ k).eval (β j))
    (fun k ↦ (∏ i, (ascPochhammer ℂ k).eval (α i : ℂ)) /
      ((k.factorial : ℂ) * ∏ j, (ascPochhammer ℂ k).eval (β j : ℂ)))
    (fun k ↦ by
      rw [Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_prod, div_div,
        mul_comm (∏ j, _) (k.factorial : ℂ)]
      congr 1; · exact prod_congr rfl fun i _ ↦ real_pochhammer_cast (α i) k
      · congr 1; exact prod_congr rfl fun j _ ↦ real_pochhammer_cast (β j) k)
    (μ := μ) (ξ := ξ) (ν := ν) (y := y) hb hc hy
  simp_rw [div_div, mul_comm (∏ j, _) (Nat.factorial _ : ℝ)] at hcast
  rw [ofReal_realBesselFoxWrightIntegral4 α β μ ξ b c ν hy.le, hcast,
    besselFoxWrightIntegral4_eq_tsum_pochhammer_of_one_lt _ hβC hξ (by simpa using hb)
      (by simpa using hc) hy (by simpa [Complex.add_re] using hμν)
      (by
        rcases hconv with hrs | ⟨hrs, h3⟩
        · exact Or.inl hrs
        · refine Or.inr ⟨hrs, ?_⟩
          have hre : ((∑ j, (β j : ℂ)) - (∑ i, (α i : ℂ)) + foxWrightSigma (μ : ℂ) ξ (ν : ℂ)).re =
              (∑ j, β j) - (∑ i, α i) + (2 * μ + 2 * ν + 3) / (2 * ξ) := by
            rw [foxWrightSigma_ofReal]
            simp only [Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.ofReal_re]
          exact hre.symm ▸ h3)]

/-- Real Pochhammer-ratio series evaluation of $F_4$ at $\xi = 1$ inside $0 < y < b$. -/
theorem realBesselFoxWrightIntegral4_eq_tsum_pochhammer_one {r s : ℕ} (α : Fin r → ℝ)
    {β : Fin s → ℝ} (hβ : ∀ j (m : ℕ), β j ≠ -(m : ℝ)) {μ b c ν y : ℝ}
    (hy : 0 < y) (hyb : y < b) (hc : 0 < c) (hμν : -3 / 2 < μ + ν)
    (hconv : r ≤ s ∨ (r = s + 1 ∧ 0 < (∑ j, β j) - (∑ i, α i) + (μ + ν + 3 / 2))) :
    let σ := μ + ν + 3 / 2
    realBesselFoxWrightIntegral4 α β μ 1 b c ν y =
      (y ^ (ν + 1 / 2) / (2 ^ ν * b ^ σ)) *
        ∑' k : ℕ, (((∏ i, (ascPochhammer ℝ k).eval (α i)) /
            ((k.factorial : ℝ) * ∏ j, (ascPochhammer ℝ k).eval (β j))) *
          (((ascPochhammer ℝ k).eval (b / c) / (ascPochhammer ℝ k).eval (1 + b / c)) ^ σ) *
          Real.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-y ^ 2 / (4 * (b + (k : ℝ) * c) ^ 2))) := by
  intro σ; have hb : 0 < b := hy.trans hyb; apply Complex.ofReal_injective
  have hβC : ∀ j (m : ℕ), (β j : ℂ) ≠ -(m : ℂ) := fun j m h ↦
    hβ j m (Complex.ofReal_injective (by simpa using h))
  have hsig : foxWrightSigma (μ : ℂ) 1 (ν : ℂ) = (σ : ℂ) := by
    rw [foxWrightSigma_ofReal]; dsimp [σ]; congr 1; ring
  have hcast := ofReal_pochhammer_series_one
    (fun k ↦ (∏ i, (ascPochhammer ℝ k).eval (α i)) / ∏ j, (ascPochhammer ℝ k).eval (β j))
    (fun k ↦ (∏ i, (ascPochhammer ℂ k).eval (α i : ℂ)) /
      ((k.factorial : ℂ) * ∏ j, (ascPochhammer ℂ k).eval (β j : ℂ)))
    (fun k ↦ by
      rw [Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_prod, div_div,
        mul_comm (∏ j, _) (k.factorial : ℂ)]
      congr 1; · exact prod_congr rfl fun i _ ↦ real_pochhammer_cast (α i) k
      · congr 1; exact prod_congr rfl fun j _ ↦ real_pochhammer_cast (β j) k)
    (μ := μ) (ν := ν) (y := y) hb hc hy
  simp_rw [div_div, mul_comm (∏ j, _) (Nat.factorial _ : ℝ)] at hcast
  rw [ofReal_realBesselFoxWrightIntegral4 α β μ 1 b c ν hy.le, hcast,
    besselFoxWrightIntegral4_eq_tsum_pochhammer_one _ hβC hy (by simpa using hyb)
      (by simpa using hc) (by simpa [Complex.add_re] using hμν) (by
        rcases hconv with hrs | ⟨hrs, h3⟩
        · exact Or.inl hrs
        · refine Or.inr ⟨hrs, ?_⟩
          have hre : ((∑ j, (β j : ℂ)) - (∑ i, (α i : ℂ)) + foxWrightSigma (μ : ℂ) 1 (ν : ℂ)).re =
              (∑ j, β j) - (∑ i, α i) + (μ + ν + 3 / 2) := by
            rw [hsig]
            simp only [Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.ofReal_re]; rfl
          exact hre.symm ▸ h3)]

private lemma real_foxWright_three_halves_eq_exp (w : ℝ) :
    Real.genWright 1 1 ![3 / 2] ![1] ![3 / 2] ![1] w = Real.exp w := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_genWright 1 1, Complex.genWright_eq_tsum_genWrightTerm]
  have hts : (∑' ℓ : ℕ, Complex.genWrightTerm (fun i : Fin 1 ↦ ((![3 / 2] i : ℝ) : ℂ)) ![1]
      (fun j : Fin 1 ↦ ((![3 / 2] j : ℝ) : ℂ)) ![1] (w : ℂ) ℓ) =
      ∑' ℓ : ℕ, (w : ℂ) ^ ℓ / (ℓ.factorial : ℂ) := tsum_congr fun ℓ ↦ by
    rw [Complex.genWrightTerm_def, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Complex.ofReal_one, one_mul]
    have hre : 0 < (((3 / 2 : ℝ) : ℂ) + (ℓ : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re]; positivity
    rw [div_self (Complex.Gamma_ne_zero_of_re_pos hre), one_mul]
  rw [hts, ← congrFun NormedSpace.exp_eq_tsum_div (w : ℂ), ← Complex.exp_eq_exp_ℂ,
    ← Complex.ofReal_exp]

private lemma ascPochhammer_eval_one (k : ℕ) : (ascPochhammer ℝ k).eval 1 = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

private lemma ascPochhammer_eval_two (k : ℕ) :
    (ascPochhammer ℝ k).eval 2 = ((k + 1).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]; push_cast; ring

/-- Divergence counterexample for $F_3$ ($r = s = 1$, $\alpha = [1]$, $A = [2]$, $\beta = [1]$,
$B = [1]$, $\xi = 2$, $b = c = \mu = y = 1$, $\nu = 1/2$): $A_i \ge 0$, $B_j \ge 0$, $\xi > 1$,
$b > 0$, $c > 0$, $y > 0$, and $\mu + \nu = 3/2 > -1/2$ hold, yet $\Delta = -1 < 0$ with
$\rho = 1/4 < 1$ and the outer Fox--Wright series is not summable. -/
theorem counterexample_besselFoxWrightIntegral3_divergent :
    let α : Fin 1 → ℝ := ![1]; let A : Fin 1 → ℝ := ![2]
    let β : Fin 1 → ℝ := ![1]; let B : Fin 1 → ℝ := ![1]
    let μ : ℝ := 1; let ξ : ℝ := 2; let b : ℝ := 1; let c : ℝ := 1; let ν : ℝ := 1 / 2
    let y : ℝ := 1; let σ : ℝ := (2 * μ + 2 * ν + 3) / (2 * ξ)
    (∀ i, 0 ≤ A i) ∧ (∀ j, 0 ≤ B j) ∧ 1 < ξ ∧ 0 < b ∧ 0 < c ∧ 0 < y ∧ -1 / 2 < μ + ν ∧
      ¬ Summable fun k : ℕ ↦
        ((∏ i, Real.Gamma (α i + (k : ℝ) * A i)) /
            ((k.factorial : ℝ) * ∏ j, Real.Gamma (β j + (k : ℝ) * B j))) *
          (((ascPochhammer ℝ k).eval (b / c) / (ascPochhammer ℝ k).eval (1 + b / c)) ^ σ) *
          Real.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-y ^ 2 / (4 * (b + (k : ℝ) * c) ^ (2 / ξ))) := by
  dsimp only
  refine ⟨fun i ↦ by fin_cases i; norm_num, fun j ↦ by fin_cases j; norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, fun hsum ↦ ?_⟩
  have h4k : ∀ k : ℕ, 4 ≤ k → (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ k := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ (4 : ℝ) k]; push_cast
      nlinarith [ih, show (4 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have hlow : ∀ k : ℕ, 4 ≤ k → Real.exp (-1 / 4) ≤
      ((∏ i : Fin 1, Real.Gamma ((![1] i : ℝ) + (k : ℝ) * (![2] i : ℝ))) /
        ((k.factorial : ℝ) * ∏ j : Fin 1, Real.Gamma ((![1] j : ℝ) + (k : ℝ) * (![1] j : ℝ)))) *
      (((ascPochhammer ℝ k).eval ((1 : ℝ) / 1) /
        (ascPochhammer ℝ k).eval (1 + (1 : ℝ) / 1)) ^
          ((2 * (1 : ℝ) + 2 * (1 / 2 : ℝ) + 3) / (2 * (2 : ℝ)))) *
      Real.genWright 1 1 ![(2 * (1 : ℝ) + 2 * (1 / 2 : ℝ) + 3) / (2 * (2 : ℝ))] ![2 / (2 : ℝ)]
        ![(1 / 2 : ℝ) + 1] ![1]
        (-(1 : ℝ) ^ 2 / (4 * ((1 : ℝ) + (k : ℝ) * 1) ^ (2 / (2 : ℝ)))) := by
    intro k hk
    have hch_nat : 4 ^ k ≤ (2 * k + 1) * (2 * k).choose k := by
      have h := Finset.sum_le_card_nsmul (Finset.range (2 * k + 1)) (fun j ↦ (2 * k).choose j)
        ((2 * k).choose k) (fun j _ ↦ by simpa using Nat.choose_le_middle j (2 * k))
      rw [Nat.sum_range_choose, Finset.card_range, smul_eq_mul, pow_mul] at h; simpa using h
    have hch : (4 : ℝ) ^ k ≤
        (2 * (k : ℝ) + 1) * (((2 * k).factorial : ℝ) / (k.factorial : ℝ) ^ 2) := by
      have h1 : ((2 * k).choose k : ℝ) = ((2 * k).factorial : ℝ) / (k.factorial : ℝ) ^ 2 := by
        have hdvd : k.factorial ^ 2 ∣ (2 * k).factorial := by
          rw [sq, show 2 * k = k + k by omega]
          exact Nat.factorial_mul_factorial_dvd_factorial_add k k
        rw [Nat.choose_eq_factorial_div_factorial (Nat.le_mul_of_pos_left k two_pos),
          show 2 * k - k = k by omega, ← sq, Nat.cast_div hdvd (by positivity), Nat.cast_pow]
      rw [← h1]; exact_mod_cast hch_nat
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero]
    rw [show (1 : ℝ) + (k : ℝ) * 2 = ((2 * k : ℕ) : ℝ) + 1 by push_cast; ring,
      show (1 : ℝ) + (k : ℝ) * 1 = (k : ℝ) + 1 by ring,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, ← sq,
      show (1 : ℝ) / 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
      ascPochhammer_eval_one, ascPochhammer_eval_two, Nat.factorial_succ, Nat.cast_mul,
      div_mul_cancel_right₀ hfac_ne, Nat.cast_add, Nat.cast_one,
      show (2 * (1 : ℝ) + 2 * (1 / 2 : ℝ) + 3) / (2 * (2 : ℝ)) = 3 / 2 by norm_num,
      show (2 : ℝ) / (2 : ℝ) = 1 by norm_num, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      real_foxWright_three_halves_eq_exp]
    have hcoef_ge_one : 1 ≤ (((2 * k).factorial : ℝ) / (k.factorial : ℝ) ^ 2) *
        (((k : ℝ) + 1)⁻¹) ^ (3 / 2 : ℝ) := by
      rw [Real.inv_rpow (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
      have hrp : ((k : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ ((k : ℝ) + 1) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
      rw [Real.rpow_two] at hrp
      nlinarith [(h4k k hk).trans hch, show 0 < 2 * (k : ℝ) + 1 by positivity]
    have hexp_ge : Real.exp (-1 / 4) ≤
        Real.exp (-(1 : ℝ) ^ 2 / (4 * ((k : ℝ) + 1) ^ (1 : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [Real.rpow_one, neg_div, neg_div, neg_le_neg_iff, one_pow]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc Real.exp (-1 / 4) = 1 * Real.exp (-1 / 4) := (one_mul _).symm
      _ ≤ _ := mul_le_mul hcoef_ge_one hexp_ge (by positivity) (by positivity)
  have ht0 := hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht0.eventually (gt_mem_nhds (Real.exp_pos (-1 / 4))))
  linarith [hN (max N 4) (le_max_left N 4), hlow (max N 4) (le_max_right N 4)]

/-- Critical boundary counterexample for $F_4$ ($r = 1$, $s = 0$, $\alpha = [2]$, $\beta = []$,
$\xi = 2$, $b = c = \mu = y = 1$, $\nu = 1/2$): $r \le s + 1$, $\beta_j \notin -\mathbb{N}$,
$\xi > 1$, $b > 0$, $c > 0$, $y > 0$, and $\mu + \nu = 3/2 > -1/2$ hold, yet
$\sum \beta_j - \sum \alpha_i + \sigma = -1/2 \le 0$ and the outer series diverges as
$\Theta((k + 1)^{-1/2})$. -/
theorem counterexample_besselFoxWrightIntegral4_critical :
    let α : Fin 1 → ℝ := ![2]; let β : Fin 0 → ℝ := ![]
    let μ : ℝ := 1; let ξ : ℝ := 2; let b : ℝ := 1; let c : ℝ := 1; let ν : ℝ := 1 / 2
    let y : ℝ := 1; let σ : ℝ := (2 * μ + 2 * ν + 3) / (2 * ξ)
    (1 ≤ 0 + 1) ∧ (∀ j (m : ℕ), β j ≠ -(m : ℝ)) ∧ 1 < ξ ∧ 0 < b ∧ 0 < c ∧ 0 < y ∧
      -1 / 2 < μ + ν ∧
      ¬ Summable fun k : ℕ ↦
        ((∏ i, (ascPochhammer ℝ k).eval (α i)) /
            ((k.factorial : ℝ) * ∏ j, (ascPochhammer ℝ k).eval (β j))) *
          (((ascPochhammer ℝ k).eval (b / c) / (ascPochhammer ℝ k).eval (1 + b / c)) ^ σ) *
          Real.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-y ^ 2 / (4 * (b + (k : ℝ) * c) ^ (2 / ξ))) := by
  dsimp only
  refine ⟨by omega, fun j ↦ Fin.elim0 j, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun hsum ↦ ?_⟩
  have hp_div : ¬ Summable fun k : ℕ ↦ Real.exp (-1 / 4) * ((k : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
    intro hp
    have hp1 : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
      simpa [inv_mul_cancel_left₀ (Real.exp_pos (-1 / 4)).ne'] using
        hp.mul_left (Real.exp (-1 / 4))⁻¹
    have hp0 : Summable fun k : ℕ ↦ (k : ℝ) ^ (-1 / 2 : ℝ) :=
      (summable_nat_add_iff 1).mp (hp1.congr fun k ↦ by push_cast; rfl)
    have hlt := Real.summable_nat_rpow.mp hp0
    norm_num at hlt
  refine hp_div (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum)
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [Fin.prod_univ_one, Fin.prod_univ_zero, Matrix.cons_val_zero, mul_one,
    show (1 : ℝ) / 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
    ascPochhammer_eval_one, ascPochhammer_eval_two, Nat.factorial_succ, Nat.cast_mul,
    mul_div_cancel_right₀ _ hfac_ne, div_mul_cancel_right₀ hfac_ne, Nat.cast_add, Nat.cast_one,
    show (2 * (1 : ℝ) + 2 * (1 / 2 : ℝ) + 3) / (2 * (2 : ℝ)) = 3 / 2 by norm_num,
    show (2 : ℝ) / (2 : ℝ) = 1 by norm_num, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    real_foxWright_three_halves_eq_exp]
  have hk_pos : 0 < (k : ℝ) + 1 := by positivity
  have hrpow_eq : ((k : ℝ) + 1) * (((k : ℝ) + 1)⁻¹) ^ (3 / 2 : ℝ) =
      ((k : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one ((k : ℝ) + 1), ← Real.rpow_mul hk_pos.le,
      mul_comm ((k : ℝ) + 1), ← Real.rpow_add_one hk_pos.ne']
    congr 1; norm_num
  rw [hrpow_eq, mul_comm (((k : ℝ) + 1) ^ (-1 / 2 : ℝ))]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [Real.rpow_one, neg_div, neg_div, neg_le_neg_iff, one_pow]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) k])

end FoxWrightHypergeometricIntegrals

/-! ### Part 5: Section 3.1 Specializations ($\Phi$, $J_\gamma^{\mu_0}$, $E_{B_1, \beta_1}$) -/

section SpecialFunctionIntegrals31

/-- Special case `(3.4)` in $\xi > 1$ for Wright's function $\Phi(B_1, \beta_1, z)$:
$\int_0^\infty x^\mu e^{-b x^\xi} \Phi(B_1, \beta_1, e^{-c x^\xi}) \sqrt{x y}\,J_\nu(x y)\,dx$. -/
theorem besselFoxWrightIntegral3_wrightPhi_of_one_lt {B₁ : ℝ} (hB₁ : 0 < B₁) (β₁ : ℂ)
    {μ b c ν : ℂ} {ξ y : ℝ} (hξ : 1 < ξ) (hb : 0 < b.re) (hc : 0 < c.re) (hy : 0 < y)
    (hμν : -3 / 2 < (μ + ν).re) :
    let σ := foxWrightSigma μ ξ ν
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
      Complex.wright B₁ β₁ (Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ * (ξ : ℂ))) *
        ∑' k : ℕ, (1 / ((k.factorial : ℂ) * Complex.Gamma (β₁ + (k : ℂ) * (B₁ : ℂ)))) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ))) := by
  intro σ
  have hΔ : -1 < Complex.genWrightDelta (![] : Fin 0 → ℝ) ![B₁] := by
    rw [Complex.genWrightDelta_def, Fin.sum_univ_zero, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]; linarith
  have heq := besselFoxWrightIntegral3_eq_tsum_pochhammer_of_one_lt
    (![] : Fin 0 → ℂ) (A := ![]) ![β₁] (B := ![B₁]) (fun i ↦ Fin.elim0 i)
    (fun j ↦ by fin_cases j; exact hB₁.le) hξ hb hc hy hμν (Or.inl hΔ)
  rw [besselFoxWrightIntegral3_def] at heq
  simp_rw [← Complex.genWright_zero_one_eq_wright]
  rw [heq]; congr 1; refine tsum_congr fun k ↦ ?_
  rw [Fin.prod_univ_zero, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero]; ring

/-- Special case `(3.4)` at $\xi = 1$ inside $0 < y < \mathrm{Re}(b)$ for Wright's
function $\Phi(B_1, \beta_1, z)$. -/
theorem besselFoxWrightIntegral3_wrightPhi_one {B₁ : ℝ} (hB₁ : 0 < B₁) (β₁ : ℂ)
    {μ b c ν : ℂ} {y : ℝ} (hy : 0 < y) (hyb : y < b.re) (hc : 0 < c.re)
    (hμν : -3 / 2 < (μ + ν).re) :
    let σ := foxWrightSigma μ 1 ν
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ)) *
      Complex.wright B₁ β₁ (Complex.exp (-c * (x : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ)) *
        ∑' k : ℕ, (1 / ((k.factorial : ℂ) * Complex.Gamma (β₁ + (k : ℂ) * (B₁ : ℂ)))) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)) := by
  intro σ
  have hΔ : -1 < Complex.genWrightDelta (![] : Fin 0 → ℝ) ![B₁] := by
    rw [Complex.genWrightDelta_def, Fin.sum_univ_zero, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]; linarith
  have heq := besselFoxWrightIntegral3_eq_tsum_pochhammer_one
    (![] : Fin 0 → ℂ) (A := ![]) ![β₁] (B := ![B₁]) (fun i ↦ Fin.elim0 i)
    (fun j ↦ by fin_cases j; exact hB₁.le) hy hyb hc hμν (Or.inl hΔ)
  rw [besselFoxWrightIntegral3_def] at heq
  simp only [Complex.ofReal_one, Complex.cpow_one] at heq
  simp_rw [← Complex.genWright_zero_one_eq_wright]
  rw [heq]; congr 1; refine tsum_congr fun k ↦ ?_
  rw [Fin.prod_univ_zero, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero]; ring

/-- Real special case `(3.4)` in $\xi > 1$ for `Real.wright`. -/
theorem realBesselFoxWrightIntegral3_wrightPhi_of_one_lt {B₁ : ℝ} (hB₁ : 0 < B₁)
    (β₁ μ ξ b c ν y : ℝ) (hξ : 1 < ξ) (hb : 0 < b) (hc : 0 < c) (hy : 0 < y)
    (hμν : -3 / 2 < μ + ν) :
    let σ := (2 * μ + 2 * ν + 3) / (2 * ξ)
    (∫ x in Set.Ioi (0 : ℝ), x ^ μ * Real.exp (-b * x ^ ξ) *
      Real.wright B₁ β₁ (Real.exp (-c * x ^ ξ)) *
      Real.sqrt (x * y) * Real.besselJ ν (x * y)) =
      (y ^ (ν + 1 / 2) / (2 ^ ν * b ^ σ * ξ)) *
        ∑' k : ℕ, (1 / ((k.factorial : ℝ) * Real.Gamma (β₁ + (k : ℝ) * B₁))) *
          (((ascPochhammer ℝ k).eval (b / c) / (ascPochhammer ℝ k).eval (1 + b / c)) ^ σ) *
          Real.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-y ^ 2 / (4 * (b + (k : ℝ) * c) ^ (2 / ξ))) := by
  intro σ
  have hΔ : -1 < Complex.genWrightDelta (![] : Fin 0 → ℝ) ![B₁] := by
    rw [Complex.genWrightDelta_def, Fin.sum_univ_zero, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]; linarith
  have heq := realBesselFoxWrightIntegral3_eq_tsum_pochhammer_of_one_lt
    (![] : Fin 0 → ℝ) (A := ![]) ![β₁] (B := ![B₁]) (fun i ↦ Fin.elim0 i)
    (fun j ↦ by fin_cases j; exact hB₁.le) hξ hb hc hy hμν (Or.inl hΔ)
  rw [realBesselFoxWrightIntegral3_def] at heq
  have hφ : ∀ x : ℝ, Real.wright B₁ β₁ (Real.exp (-c * x ^ ξ)) =
      Real.genWright 0 1 ![] ![] ![β₁] ![B₁] (Real.exp (-c * x ^ ξ)) :=
    fun x ↦ (Real.genWright_zero_one_eq_wright B₁ β₁ _).symm
  simp_rw [hφ]
  rw [heq]; congr 1; refine tsum_congr fun k ↦ ?_
  rw [Fin.prod_univ_zero, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero]; ring

private lemma wrightBessel_exp_eq_tsum (γ : ℂ) (μ₀ : ℝ) (c : ℂ) (ξ x : ℝ) :
    Complex.wrightBessel γ μ₀ (Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) =
      ∑' k : ℕ, (((-1 : ℂ) ^ k / Complex.Gamma (γ + 1 + (k : ℂ) * (μ₀ : ℂ))) /
        (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ)) := by
  rw [Complex.wrightBessel_def]; refine tsum_congr fun k ↦ ?_
  have hexp : (-Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) ^ k =
      (-1 : ℂ) ^ k * Complex.exp (-(k : ℂ) * c * (x : ℂ) ^ (ξ : ℂ)) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
  have hγ : γ + 1 + (μ₀ : ℂ) * (k : ℂ) = γ + 1 + (k : ℂ) * (μ₀ : ℂ) := by ring
  rw [hexp, hγ]; ring

private lemma summable_wrightBessel_neg_coeff {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (γ : ℂ)
    {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re) {σR : ℝ} (hσR : 0 < σR) :
    Summable fun k : ℕ ↦
      ‖(-1 : ℂ) ^ k / Complex.Gamma (γ + 1 + (k : ℂ) * (μ₀ : ℂ))‖ /
        ((k.factorial : ℝ) * (b.re + (k : ℝ) * c.re) ^ σR) := by
  have hΔ : -1 < Complex.genWrightDelta (![] : Fin 0 → ℝ) ![μ₀] := by
    rw [Complex.genWrightDelta_def, Fin.sum_univ_zero, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]; linarith
  have hfw := summable_foxWrightCoeff_div_factorial_rpow
    (![] : Fin 0 → ℂ) (A := ![]) ![γ + 1] (B := ![μ₀])
    (fun i ↦ Fin.elim0 i) (fun j ↦ by fin_cases j; exact hμ₀.le) hb hc hσR (Or.inl hΔ)
  refine hfw.congr fun k ↦ ?_
  simp only [Fin.prod_univ_zero, Fin.prod_univ_one, Matrix.cons_val_zero, norm_div, norm_pow,
    norm_neg, norm_one, one_pow]

/-- Special case `(3.5)` in $\xi > 1$ under `(1.3)`'s convention
$J_\gamma^{\mu_0}(-z) = \Phi(\mu_0, \gamma + 1, -z) =
\mathrm{Complex.wrightBessel}\;\gamma\;\mu_0\;z$ (replacing $e^{-c x^\xi}$ by $-e^{-c x^\xi}$
in `(3.2)`), including the alternating sign $(-1)^k$:
$\int_0^\infty x^\mu e^{-b x^\xi} \Phi(\mu_0, \gamma + 1, -e^{-c x^\xi})
\sqrt{x y}\,J_\nu(x y)\,dx$. -/
theorem besselFoxWrightIntegral3_wrightBessel_neg_of_one_lt {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (γ : ℂ)
    {μ b c ν : ℂ} {ξ y : ℝ} (hξ : 1 < ξ) (hb : 0 < b.re) (hc : 0 < c.re) (hy : 0 < y)
    (hμν : -3 / 2 < (μ + ν).re) :
    let σ := foxWrightSigma μ ξ ν
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
      Complex.wrightBessel γ μ₀ (Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ * (ξ : ℂ))) *
        ∑' k : ℕ, (((-1 : ℂ) ^ k) /
            ((k.factorial : ℂ) * Complex.Gamma (γ + 1 + (k : ℂ) * (μ₀ : ℂ)))) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ))) := by
  intro σ
  let Θ : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k / Complex.Gamma (γ + 1 + (k : ℂ) * (μ₀ : ℂ))
  have hΘ := summable_wrightBessel_neg_coeff hμ₀ γ hb hc (foxWrightSigma_re_pos_of_one_lt hξ hμν)
  obtain ⟨_, _, hfub, heval⟩ :=
    besselFoxWrightIntegral2_eq_tsum_cpow_of_one_lt hξ hb hc.le hy hμν hΘ
  rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [wrightBessel_exp_eq_tsum γ μ₀ c ξ x],
    hfub, heval, cpow_tsum_eq_pochhammer_tsum _ hb (fun h0 ↦ by simp [h0] at hc) hc.le
      (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hξ).ne')]
  congr 1; refine tsum_congr fun k ↦ ?_; ring

/-- Special case `(3.5)` at $\xi = 1$ on $0 < y < \mathrm{Re}(b)$ under `(1.3)`'s
convention $J_\gamma^{\mu_0}(-z) = \Phi(\mu_0, \gamma + 1, -z) =
\mathrm{Complex.wrightBessel}\;\gamma\;\mu_0\;z$, including the alternating sign $(-1)^k$. -/
theorem besselFoxWrightIntegral3_wrightBessel_neg_one {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (γ : ℂ)
    {μ b c ν : ℂ} {y : ℝ} (hy : 0 < y) (hyb : y < b.re) (hc : 0 < c.re)
    (hμν : -3 / 2 < (μ + ν).re) :
    let σ := foxWrightSigma μ 1 ν
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ)) *
      Complex.wrightBessel γ μ₀ (Complex.exp (-c * (x : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ)) *
        ∑' k : ℕ, (((-1 : ℂ) ^ k) /
            ((k.factorial : ℂ) * Complex.Gamma (γ + 1 + (k : ℂ) * (μ₀ : ℂ)))) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)) := by
  intro σ
  let Θ : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k / Complex.Gamma (γ + 1 + (k : ℂ) * (μ₀ : ℂ))
  have hΘ := summable_wrightBessel_neg_coeff hμ₀ γ (hy.trans hyb) hc (foxWrightSigma_re_pos_one hμν)
  obtain ⟨_, _, hfub, heval⟩ := besselFoxWrightIntegral2_eq_tsum_cpow_one hy hyb hc.le hμν hΘ
  have hpt (x : ℝ) : Complex.wrightBessel γ μ₀ (Complex.exp (-c * (x : ℂ))) =
      ∑' k : ℕ, (Θ k / (k.factorial : ℂ)) * Complex.exp (-(k : ℂ) * c * (x : ℂ)) := by
    simpa only [Complex.ofReal_one, Complex.cpow_one] using wrightBessel_exp_eq_tsum γ μ₀ c 1 x
  have hcp := cpow_tsum_eq_pochhammer_tsum
    (Θ := Θ) (ν := ν) (σ := σ) (d := 1) (y := y)
    (fun k ↦ Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
      (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)))
    (hy.trans hyb) (fun h0 ↦ by simp [h0] at hc) hc.le one_ne_zero
  simp only [mul_one] at hcp
  rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [hpt x], hfub, heval, hcp]
  congr 1; refine tsum_congr fun k ↦ ?_; dsimp only [Θ]; ring

/-- Companion to `(3.5)` in $\xi > 1$ under the standard `[K2, p. 438(1.3)]`
convention `Complex.wrightBessel γ μ₀ (-z) = Φ(μ₀, γ + 1, z)`, where the double negation yields
the unsigned `(3.4)` RHS. -/
theorem besselFoxWrightIntegral3_wrightBessel_negArg_of_one_lt {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (γ : ℂ)
    {μ b c ν : ℂ} {ξ y : ℝ} (hξ : 1 < ξ) (hb : 0 < b.re) (hc : 0 < c.re) (hy : 0 < y)
    (hμν : -3 / 2 < (μ + ν).re) :
    let σ := foxWrightSigma μ ξ ν
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
      Complex.wrightBessel γ μ₀ (-Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ * (ξ : ℂ))) *
        ∑' k : ℕ, (1 / ((k.factorial : ℂ) * Complex.Gamma (γ + 1 + (k : ℂ) * (μ₀ : ℂ)))) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ))) := by
  simp_rw [Complex.wrightBessel_eq_wright, neg_neg]
  exact besselFoxWrightIntegral3_wrightPhi_of_one_lt hμ₀ (γ + 1) hξ hb hc hy hμν

/-- Companion to `(3.5)` at $\xi = 1$ inside $0 < y < \mathrm{Re}(b)$ under the
standard `[K2, p. 438(1.3)]` convention `Complex.wrightBessel γ μ₀ (-z) = Φ(μ₀, γ + 1, z)`. -/
theorem besselFoxWrightIntegral3_wrightBessel_negArg_one {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (γ : ℂ)
    {μ b c ν : ℂ} {y : ℝ} (hy : 0 < y) (hyb : y < b.re) (hc : 0 < c.re)
    (hμν : -3 / 2 < (μ + ν).re) :
    let σ := foxWrightSigma μ 1 ν
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ)) *
      Complex.wrightBessel γ μ₀ (-Complex.exp (-c * (x : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ)) *
        ∑' k : ℕ, (1 / ((k.factorial : ℂ) * Complex.Gamma (γ + 1 + (k : ℂ) * (μ₀ : ℂ)))) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)) := by
  simp_rw [Complex.wrightBessel_eq_wright, neg_neg]
  exact besselFoxWrightIntegral3_wrightPhi_one hμ₀ (γ + 1) hy hyb hc hμν

/-- Special case `(3.6)` in $\xi > 1$ for the Mittag-Leffler function
$E_{B_1, \beta_1}(e^{-c x^\xi})$:
$\int_0^\infty x^\mu e^{-b x^\xi} E_{B_1, \beta_1}(e^{-c x^\xi}) \sqrt{x y}\,J_\nu(x y)\,dx$. -/
theorem besselFoxWrightIntegral3_mittagLeffler_of_one_lt {B₁ : ℝ} (hB₁ : 0 < B₁) (β₁ : ℂ)
    {μ b c ν : ℂ} {ξ y : ℝ} (hξ : 1 < ξ) (hb : 0 < b.re) (hc : 0 < c.re) (hy : 0 < y)
    (hμν : -3 / 2 < (μ + ν).re) :
    let σ := foxWrightSigma μ ξ ν
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ) ^ (ξ : ℂ)) *
      Complex.mittagLeffler (B₁ : ℂ) β₁ (Complex.exp (-c * (x : ℂ) ^ (ξ : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ * (ξ : ℂ))) *
        ∑' k : ℕ, (1 / Complex.Gamma (β₁ + (k : ℂ) * (B₁ : ℂ))) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2 / ξ] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ ((2 / ξ : ℝ) : ℂ))) := by
  intro σ
  have hΔ : -1 < Complex.genWrightDelta (![1] : Fin 1 → ℝ) ![B₁] := by
    rw [Complex.genWrightDelta_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]; linarith
  have heq := besselFoxWrightIntegral3_eq_tsum_pochhammer_of_one_lt
    (![1] : Fin 1 → ℂ) (A := ![1]) ![β₁] (B := ![B₁])
    (fun i ↦ by fin_cases i; exact zero_le_one)
    (fun j ↦ by fin_cases j; exact hB₁.le) hξ hb hc hy hμν (Or.inl hΔ)
  rw [besselFoxWrightIntegral3_def] at heq
  simp_rw [← Complex.genWright_one_one_one_eq_mittagLeffler]
  dsimp only [σ] at heq ⊢; rw [heq]; congr 1; refine tsum_congr fun k ↦ ?_
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Complex.ofReal_one, mul_one]
  rw [show (1 : ℂ) + (k : ℂ) = (k : ℂ) + 1 by ring, Complex.Gamma_nat_eq_factorial,
    div_mul_eq_div_div, div_self hfac]

/-- Special case `(3.6)` at $\xi = 1$ inside $0 < y < \mathrm{Re}(b)$ for the
Mittag-Leffler function $E_{B_1, \beta_1}(e^{-c x})$. -/
theorem besselFoxWrightIntegral3_mittagLeffler_one {B₁ : ℝ} (hB₁ : 0 < B₁) (β₁ : ℂ)
    {μ b c ν : ℂ} {y : ℝ} (hy : 0 < y) (hyb : y < b.re) (hc : 0 < c.re)
    (hμν : -3 / 2 < (μ + ν).re) :
    let σ := foxWrightSigma μ 1 ν
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ μ * Complex.exp (-b * (x : ℂ)) *
      Complex.mittagLeffler (B₁ : ℂ) β₁ (Complex.exp (-c * (x : ℂ))) *
      (Real.sqrt (x * y) : ℂ) * Complex.besselJ ν ((x * y : ℝ) : ℂ)) =
      ((y : ℂ) ^ (ν + 1 / 2) / ((2 : ℂ) ^ ν * b ^ σ)) *
        ∑' k : ℕ, (1 / Complex.Gamma (β₁ + (k : ℂ) * (B₁ : ℂ))) *
          (((ascPochhammer ℂ k).eval (b / c) / (ascPochhammer ℂ k).eval (1 + b / c)) ^ σ) *
          Complex.genWright 1 1 ![σ] ![2] ![ν + 1] ![1]
            (-((y : ℂ) ^ 2) / (4 * (b + (k : ℂ) * c) ^ 2)) := by
  intro σ
  have hΔ : -1 < Complex.genWrightDelta (![1] : Fin 1 → ℝ) ![B₁] := by
    rw [Complex.genWrightDelta_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]; linarith
  have heq := besselFoxWrightIntegral3_eq_tsum_pochhammer_one
    (![1] : Fin 1 → ℂ) (A := ![1]) ![β₁] (B := ![B₁])
    (fun i ↦ by fin_cases i; exact zero_le_one)
    (fun j ↦ by fin_cases j; exact hB₁.le) hy hyb hc hμν (Or.inl hΔ)
  rw [besselFoxWrightIntegral3_def] at heq
  simp only [Complex.ofReal_one, Complex.cpow_one] at heq
  simp_rw [← Complex.genWright_one_one_one_eq_mittagLeffler]
  dsimp only [σ] at heq ⊢; rw [heq]; congr 1; refine tsum_congr fun k ↦ ?_
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Complex.ofReal_one, mul_one]
  rw [show (1 : ℂ) + (k : ℂ) = (k : ℂ) + 1 by ring, Complex.Gamma_nat_eq_factorial,
    div_mul_eq_div_div, div_self hfac]

/-- Sign counterexample for `(3.5)`: at $\gamma = 0, \mu_0 = 1, \mu = 1, \xi = 2,
b = c = y = 1, \nu = 1/2$, the integral $\int_0^\infty x e^{-x^2} J_0^1(-e^{-x^2})
\sqrt{x}\,J_{1/2}(x)\,dx$ is strictly less than (hence unequal to) the unsigned printed RHS
without $(-1)^k$. -/
theorem counterexample_besselFoxWrightIntegral3_wrightBessel_sign :
    let σ := (2 * (1 : ℝ) + 2 * (1 / 2 : ℝ) + 3) / (2 * (2 : ℝ))
    (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (1 : ℂ) * Complex.exp (-1 * (x : ℂ) ^ (2 : ℂ)) *
      Complex.wrightBessel 0 1 (Complex.exp (-1 * (x : ℂ) ^ (2 : ℂ))) *
      (Real.sqrt (x * 1) : ℂ) * Complex.besselJ (1 / 2) ((x * 1 : ℝ) : ℂ)).re <
      ((1 : ℝ) ^ (1 / 2 + 1 / 2) / (2 ^ (1 / 2 : ℝ) * (1 : ℝ) ^ σ * 2)) *
        ∑' k : ℕ, (1 / ((k.factorial : ℝ) * Real.Gamma (0 + 1 + (k : ℝ) * 1))) *
          (((ascPochhammer ℝ k).eval (1 / 1) / (ascPochhammer ℝ k).eval (1 + 1 / 1)) ^ σ) *
          Real.genWright 1 1 ![σ] ![2 / 2] ![1 / 2 + 1] ![1]
            (-1 ^ 2 / (4 * (1 + (k : ℝ) * 1) ^ (2 / 2))) := by
  intro σ
  have hval := besselFoxWrightIntegral3_wrightBessel_neg_of_one_lt
    (μ₀ := 1) one_pos (0 : ℂ) (μ := 1) (b := 1) (c := 1) (ν := 1 / 2) (ξ := 2) (y := 1)
    one_lt_two (by simp) (by simp) zero_lt_one (by simp; norm_num)
  have hsig : foxWrightSigma (1 : ℂ) 2 (1 / 2 : ℂ) = (σ : ℂ) := by
    rw [foxWrightSigma_def]; dsimp [σ]; push_cast; rfl
  simp_rw [hsig] at hval
  have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  have hcast_rhs : (((1 : ℝ) ^ (1 / 2 + 1 / 2) / (2 ^ (1 / 2 : ℝ) * (1 : ℝ) ^ σ * 2)) *
      ∑' k : ℕ, (1 / ((k.factorial : ℝ) * Real.Gamma (0 + 1 + (k : ℝ) * 1))) *
        (((ascPochhammer ℝ k).eval (1 / 1) / (ascPochhammer ℝ k).eval (1 + 1 / 1)) ^ σ) *
        Real.genWright 1 1 ![σ] ![2 / 2] ![1 / 2 + 1] ![1]
          (-1 ^ 2 / (4 * (1 + (k : ℝ) * 1) ^ (2 / 2))) : ℝ) =
      (((1 : ℝ) ^ (1 / 2 + 1 / 2) / (2 ^ (1 / 2 : ℝ) * (1 : ℝ) ^ σ * 2)) *
        ∑' k : ℕ, (1 / ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) ^ (3 / 2 : ℝ))) *
          Real.exp (-1 / (4 * ((k : ℝ) + 1)))) := by
    congr 1; refine tsum_congr fun k ↦ ?_
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [show (0 : ℝ) + 1 + (k : ℝ) * 1 = (k : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial,
      show (1 : ℝ) / 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
      ascPochhammer_eval_one, ascPochhammer_eval_two, Nat.factorial_succ, Nat.cast_mul,
      div_mul_cancel_right₀ hfac_ne, Nat.cast_add, Nat.cast_one,
      show σ = 3 / 2 by dsimp [σ]; norm_num,
      show (2 : ℝ) / 2 = 1 by norm_num, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      real_foxWright_three_halves_eq_exp, Real.inv_rpow (by positivity)]
    have hpow1 : (1 + (k : ℝ) * 1) ^ (2 / 2 : ℕ) = (k : ℝ) + 1 := by
      rw [show (2 : ℕ) / 2 = 1 by norm_num, pow_one]; ring
    rw [hpow1]; ring_nf
  have hfw32 (w : ℝ) :
      Complex.genWright 1 1 ![((3 / 2 : ℝ) : ℂ)] ![1] ![((3 / 2 : ℝ) : ℂ)] ![1] (w : ℂ) =
        ((Real.genWright 1 1 ![3 / 2] ![1] ![3 / 2] ![1] w : ℝ) : ℂ) := by
    rw [Complex.ofReal_genWright 1 1]
    congr 1 <;> (funext i; fin_cases i; rfl)
  have hcast_lhs :
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (1 : ℂ) * Complex.exp (-1 * (x : ℂ) ^ (2 : ℂ)) *
        Complex.wrightBessel 0 1 (Complex.exp (-1 * (x : ℂ) ^ (2 : ℂ))) *
        (Real.sqrt (x * 1) : ℂ) * Complex.besselJ (1 / 2) ((x * 1 : ℝ) : ℂ)).re =
      (((1 : ℝ) ^ (1 / 2 + 1 / 2) / (2 ^ (1 / 2 : ℝ) * (1 : ℝ) ^ σ * 2)) *
        ∑' k : ℕ, ((-1 : ℝ) ^ k / ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) ^ (3 / 2 : ℝ))) *
          Real.exp (-1 / (4 * ((k : ℝ) + 1)))) := by
    rw [show (∫ x in Set.Ioi (0 : ℝ), _) = _ from by convert hval using 3]
    have hpref_cast : (((1 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + 1 / 2) /
        ((2 : ℂ) ^ (1 / 2 : ℂ) * (1 : ℂ) ^ (σ : ℂ) * ((2 : ℝ) : ℂ))) =
        ((((1 : ℝ) ^ (1 / 2 + 1 / 2) / (2 ^ (1 / 2 : ℝ) * (1 : ℝ) ^ σ * 2)) : ℝ) : ℂ) := by
      have h12 : ((1 / 2 : ℂ) + 1 / 2) = (((1 / 2 + 1 / 2 : ℝ)) : ℂ) := by push_cast; rfl
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h12, hhalf,
        show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow zero_le_one, ← Complex.ofReal_cpow zero_le_two,
        ← Complex.ofReal_cpow zero_le_one]
      push_cast; norm_num
    rw [hpref_cast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    rw [← Complex.ofReal_re (∑' k : ℕ, (((-1 : ℝ) ^ k /
        ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) ^ (3 / 2 : ℝ))) *
        Real.exp (-1 / (4 * ((k : ℝ) + 1))) : ℝ)), Complex.ofReal_tsum]
    congr 1; refine tsum_congr fun k ↦ ?_
    have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hrpow : ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) ^ ((3 / 2 : ℝ) : ℂ) =
        (((((k : ℝ) + 1)⁻¹) ^ (3 / 2 : ℝ) : ℝ) : ℂ) :=
      (Complex.ofReal_cpow (by positivity) (3 / 2)).symm
    rw [show (0 : ℂ) + 1 + (k : ℂ) * ((1 : ℝ) : ℂ) = (k : ℂ) + 1 by norm_num; ring,
      Complex.Gamma_nat_eq_factorial,
      show (1 : ℂ) / 1 = ((1 : ℝ) : ℂ) by norm_num,
      show (1 : ℂ) + ((1 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← real_pochhammer_cast 1 k, ← real_pochhammer_cast 2 k,
      ascPochhammer_eval_one, ascPochhammer_eval_two, Nat.factorial_succ, Nat.cast_mul,
      Complex.ofReal_mul, Complex.ofReal_natCast, div_mul_cancel_right₀ hfac_ne,
      Nat.cast_add, Nat.cast_one,
      show σ = 3 / 2 by dsimp [σ]; norm_num,
      show (2 : ℝ) / 2 = 1 by norm_num, show (1 / 2 : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) by norm_num,
      show (-((1 : ℝ) : ℂ) ^ 2) / (4 * ((1 : ℂ) + (k : ℂ) * 1) ^ ((1 : ℝ) : ℂ)) =
        ((-1 / (4 * ((k : ℝ) + 1)) : ℝ) : ℂ) by
          rw [Complex.ofReal_one, Complex.cpow_one]; push_cast; ring,
      hfw32, real_foxWright_three_halves_eq_exp,
      ← Complex.ofReal_inv, hrpow, Real.inv_rpow (by positivity)]
    push_cast [Complex.ofReal_exp]; ring
  rw [hcast_lhs, hcast_rhs]
  have hpref : 0 < (1 : ℝ) ^ (1 / 2 + 1 / 2) / (2 ^ (1 / 2 : ℝ) * (1 : ℝ) ^ σ * 2) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hpref
  let c : ℕ → ℝ := fun k ↦ (1 / ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) ^ (3 / 2 : ℝ))) *
    Real.exp (-1 / (4 * ((k : ℝ) + 1)))
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ by dsimp [c]; positivity
  have hc_sum : Summable c := by
    refine Summable.of_nonneg_of_le (fun k ↦ (hc_pos k).le) (fun k ↦ ?_)
      (Real.summable_pow_div_factorial 1)
    dsimp [c]; rw [one_pow]
    have hge1 : 1 ≤ ((k.factorial : ℝ) * ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
      have hf1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
      have hr1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (3 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
      nlinarith
    have hexp1 : Real.exp (-1 / (4 * ((k : ℝ) + 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    calc (1 / ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) ^ (3 / 2 : ℝ))) *
          Real.exp (-1 / (4 * ((k : ℝ) + 1)))
        ≤ (1 / ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) ^ (3 / 2 : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ ≤ 1 / (k.factorial : ℝ) := by
          rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [show (0 : ℝ) < (k.factorial : ℝ) by positivity]
  have halt_sum : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * c k :=
    (hc_sum.norm.congr fun k ↦ by simp [abs_of_pos (hc_pos k)]).of_abs
  have htsum_eq :
      (∑' k : ℕ, ((-1 : ℝ) ^ k / ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) ^ (3 / 2 : ℝ))) *
        Real.exp (-1 / (4 * ((k : ℝ) + 1)))) = ∑' k : ℕ, (-1 : ℝ) ^ k * c k :=
    tsum_congr fun k ↦ by dsimp [c]; ring
  rw [htsum_eq]
  exact halt_sum.tsum_lt_tsum (i := 1) (fun k ↦ by
    rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> linarith [hc_pos k])
    (by have h1 := hc_pos 1; dsimp [c] at h1 ⊢; linarith) hc_sum

/-- Spurious-factorial counterexample for `(3.6)`: at $B_1 = 1, \beta_1 = 1,
\mu = 1, \xi = 2, b = c = y = 1, \nu = 1/2$, the printed RHS containing the extra $k!$
denominator is strictly less than (hence unequal to) the true integral
$\int_0^\infty x e^{-x^2} E_{1, 1}(e^{-x^2}) \sqrt{x}\,J_{1/2}(x)\,dx$. -/
theorem counterexample_besselFoxWrightIntegral3_mittagLeffler_extra_factorial :
    let σ := (2 * (1 : ℝ) + 2 * (1 / 2 : ℝ) + 3) / (2 * (2 : ℝ))
    ((1 : ℝ) ^ (1 / 2 + 1 / 2) / (2 ^ (1 / 2 : ℝ) * (1 : ℝ) ^ σ * 2)) *
        ∑' k : ℕ, (1 / ((k.factorial : ℝ) * Real.Gamma (1 + (k : ℝ) * 1))) *
          (((ascPochhammer ℝ k).eval (1 / 1) / (ascPochhammer ℝ k).eval (1 + 1 / 1)) ^ σ) *
          Real.genWright 1 1 ![σ] ![2 / 2] ![1 / 2 + 1] ![1]
            (-1 ^ 2 / (4 * (1 + (k : ℝ) * 1) ^ (2 / 2))) <
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (1 : ℂ) * Complex.exp (-1 * (x : ℂ) ^ (2 : ℂ)) *
        Complex.mittagLeffler 1 1 (Complex.exp (-1 * (x : ℂ) ^ (2 : ℂ))) *
        (Real.sqrt (x * 1) : ℂ) * Complex.besselJ (1 / 2) ((x * 1 : ℝ) : ℂ)).re := by
  intro σ
  have hval := besselFoxWrightIntegral3_mittagLeffler_of_one_lt
    (B₁ := 1) one_pos (1 : ℂ) (μ := 1) (b := 1) (c := 1) (ν := 1 / 2) (ξ := 2) (y := 1)
    one_lt_two (by simp) (by simp) zero_lt_one (by simp; norm_num)
  have hsig : foxWrightSigma (1 : ℂ) 2 (1 / 2 : ℂ) = (σ : ℂ) := by
    rw [foxWrightSigma_def]; dsimp [σ]; push_cast; rfl
  simp_rw [hsig] at hval
  let d : ℕ → ℝ := fun k ↦ (1 / ((k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) ^ (3 / 2 : ℝ))) *
    Real.exp (-1 / (4 * ((k : ℝ) + 1)))
  let t : ℕ → ℝ := fun k ↦ (1 / ((k.factorial : ℝ) * ((k : ℝ) + 1) ^ (3 / 2 : ℝ))) *
    Real.exp (-1 / (4 * ((k : ℝ) + 1)))
  have hcast_rhs : (((1 : ℝ) ^ (1 / 2 + 1 / 2) / (2 ^ (1 / 2 : ℝ) * (1 : ℝ) ^ σ * 2)) *
      ∑' k : ℕ, (1 / ((k.factorial : ℝ) * Real.Gamma (1 + (k : ℝ) * 1))) *
        (((ascPochhammer ℝ k).eval (1 / 1) / (ascPochhammer ℝ k).eval (1 + 1 / 1)) ^ σ) *
        Real.genWright 1 1 ![σ] ![2 / 2] ![1 / 2 + 1] ![1]
          (-1 ^ 2 / (4 * (1 + (k : ℝ) * 1) ^ (2 / 2))) : ℝ) =
      ((1 : ℝ) ^ (1 / 2 + 1 / 2) / (2 ^ (1 / 2 : ℝ) * (1 : ℝ) ^ σ * 2)) * ∑' k : ℕ, d k := by
    congr 1; refine tsum_congr fun k ↦ ?_
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [show (1 : ℝ) + (k : ℝ) * 1 = (k : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial,
      show (1 : ℝ) / 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
      ascPochhammer_eval_one, ascPochhammer_eval_two, Nat.factorial_succ, Nat.cast_mul,
      div_mul_cancel_right₀ hfac_ne, Nat.cast_add, Nat.cast_one,
      show σ = 3 / 2 by dsimp [σ]; norm_num,
      show (2 : ℝ) / 2 = 1 by norm_num, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      real_foxWright_three_halves_eq_exp, Real.inv_rpow (by positivity)]
    have hpow1 : ((k : ℝ) + 1) ^ (2 / 2 : ℕ) = (k : ℝ) + 1 := by
      rw [show (2 : ℕ) / 2 = 1 by norm_num, pow_one]
    rw [hpow1]; dsimp only [d]; ring_nf
  have hfw32 (w : ℝ) :
      Complex.genWright 1 1 ![((3 / 2 : ℝ) : ℂ)] ![1] ![((3 / 2 : ℝ) : ℂ)] ![1] (w : ℂ) =
        ((Real.genWright 1 1 ![3 / 2] ![1] ![3 / 2] ![1] w : ℝ) : ℂ) := by
    rw [Complex.ofReal_genWright 1 1]
    congr 1 <;> (funext i; fin_cases i; rfl)
  have hcast_lhs :
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (1 : ℂ) * Complex.exp (-1 * (x : ℂ) ^ (2 : ℂ)) *
        Complex.mittagLeffler 1 1 (Complex.exp (-1 * (x : ℂ) ^ (2 : ℂ))) *
        (Real.sqrt (x * 1) : ℂ) * Complex.besselJ (1 / 2) ((x * 1 : ℝ) : ℂ)).re =
      ((1 : ℝ) ^ (1 / 2 + 1 / 2) / (2 ^ (1 / 2 : ℝ) * (1 : ℝ) ^ σ * 2)) * ∑' k : ℕ, t k := by
    rw [show (∫ x in Set.Ioi (0 : ℝ), _) = _ from by convert hval using 3]
    have hpref_cast : (((1 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + 1 / 2) /
        ((2 : ℂ) ^ (1 / 2 : ℂ) * (1 : ℂ) ^ (σ : ℂ) * ((2 : ℝ) : ℂ))) =
        ((((1 : ℝ) ^ (1 / 2 + 1 / 2) / (2 ^ (1 / 2 : ℝ) * (1 : ℝ) ^ σ * 2)) : ℝ) : ℂ) := by
      have h12 : ((1 / 2 : ℂ) + 1 / 2) = (((1 / 2 + 1 / 2 : ℝ)) : ℂ) := by push_cast; rfl
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h12, hhalf,
        show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow zero_le_one, ← Complex.ofReal_cpow zero_le_two,
        ← Complex.ofReal_cpow zero_le_one]
      push_cast; norm_num
    rw [hpref_cast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    rw [← Complex.ofReal_re (∑' k : ℕ, t k), Complex.ofReal_tsum]
    congr 1; refine tsum_congr fun k ↦ ?_
    have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hrpow : ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) ^ ((3 / 2 : ℝ) : ℂ) =
        (((((k : ℝ) + 1)⁻¹) ^ (3 / 2 : ℝ) : ℝ) : ℂ) :=
      (Complex.ofReal_cpow (by positivity) (3 / 2)).symm
    rw [show (1 : ℂ) + (k : ℂ) * ((1 : ℝ) : ℂ) = (k : ℂ) + 1 by norm_num; ring,
      Complex.Gamma_nat_eq_factorial,
      show (1 : ℂ) / 1 = ((1 : ℝ) : ℂ) by norm_num,
      show (1 : ℂ) + ((1 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← real_pochhammer_cast 1 k, ← real_pochhammer_cast 2 k,
      ascPochhammer_eval_one, ascPochhammer_eval_two, Nat.factorial_succ, Nat.cast_mul,
      Complex.ofReal_mul, Complex.ofReal_natCast, div_mul_cancel_right₀ hfac_ne,
      Nat.cast_add, Nat.cast_one,
      show σ = 3 / 2 by dsimp [σ]; norm_num,
      show (2 : ℝ) / 2 = 1 by norm_num, show (1 / 2 : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) by norm_num,
      show (-((1 : ℝ) : ℂ) ^ 2) / (4 * ((1 : ℂ) + (k : ℂ) * 1) ^ ((1 : ℝ) : ℂ)) =
        ((-1 / (4 * ((k : ℝ) + 1)) : ℝ) : ℂ) by
          rw [Complex.ofReal_one, Complex.cpow_one]; push_cast; ring,
      hfw32, real_foxWright_three_halves_eq_exp,
      ← Complex.ofReal_inv, hrpow, Real.inv_rpow (by positivity)]
    dsimp only [t]; push_cast [Complex.ofReal_exp]; ring
  rw [hcast_lhs, hcast_rhs]
  have hpref : 0 < (1 : ℝ) ^ (1 / 2 + 1 / 2) / (2 ^ (1 / 2 : ℝ) * (1 : ℝ) ^ σ * 2) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hpref
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have hd_pos : ∀ k : ℕ, 0 < d k := fun k ↦ by dsimp [d]; positivity
  have ht_sum : Summable t := by
    refine Summable.of_nonneg_of_le (fun k ↦ (ht_pos k).le) (fun k ↦ ?_)
      (Real.summable_pow_div_factorial 1)
    dsimp [t]; rw [one_pow]
    have hge1 : 1 ≤ ((k : ℝ) + 1) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
    have hexp1 : Real.exp (-1 / (4 * ((k : ℝ) + 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    calc (1 / ((k.factorial : ℝ) * ((k : ℝ) + 1) ^ (3 / 2 : ℝ))) *
          Real.exp (-1 / (4 * ((k : ℝ) + 1)))
        ≤ (1 / ((k.factorial : ℝ) * ((k : ℝ) + 1) ^ (3 / 2 : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ ≤ 1 / (k.factorial : ℝ) := by
          rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [show (0 : ℝ) < (k.factorial : ℝ) by positivity]
  have hd_le_t : ∀ k : ℕ, d k ≤ t k := fun k ↦ by
    dsimp [d, t]
    have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < (k.factorial : ℝ) * ((k : ℝ) + 1) ^ (3 / 2 : ℝ) by positivity]
  have hd_sum : Summable d := Summable.of_nonneg_of_le (fun k ↦ (hd_pos k).le) hd_le_t ht_sum
  have h2_lt : d 2 < t 2 := by
    dsimp [d, t]
    refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    norm_num [Nat.factorial]
    nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) + 1) (3 / 2 : ℝ)]
  exact hd_sum.tsum_lt_tsum (i := 2) hd_le_t h2_lt ht_sum

end SpecialFunctionIntegrals31

end Papers.arxiv_2205_03161

end
