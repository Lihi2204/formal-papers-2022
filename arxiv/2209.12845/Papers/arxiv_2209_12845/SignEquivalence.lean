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
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_12845.Defs

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2209_12845.ExplicitFormula
import Papers.arxiv_2209_12845.ExplicitFormulaAsymptotics
import Papers.arxiv_2209_12845.LandauOscillation
import Papers.arxiv_2209_12845.PrimePowerDecomposition
import Papers.arxiv_2209_12845.RiemannHypothesisReduction
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.LogDeriv

/-!
# Sign Equivalence for $\int_1^x (\pi_k(t) - \pi(\lfloor t^{k+1}\rfloor_+))\,dt$
(`arXiv:2209.12845`)

This module formalizes Section 3 of Lawrence C. Washington, *"Sums of Powers of Primes II"*
(`arXiv:2209.12845`), establishing the Hadamard--Brent--Platt--Trudgian zero-sum bound,
`Lemma \ref{Lemma7}`, and `Theorem 3` (`theorem3_forward_of_rh` and `theorem3_sign_equivalence`).

## Main declarations

- `Papers.arxiv_2209_12845.ramanujanTau_lt_bpt`:
  $\tau = 2 + \gamma - \log(4\pi) < 0.04620999$.
- `Papers.arxiv_2209_12845.tsum_two_inv_norm_zetaZero_shift_lt_bpt` and
  `Papers.arxiv_2209_12845.tsum_two_inv_norm_zetaZero_shift_lt_bpt_of_rh`:
  $\sum_{\rho} |(\rho + k)(\rho + k + 1)|^{-1} < 0.04620999$ for $k > 0$ under RH.
- `Papers.arxiv_2209_12845.lemma7_integral_psiPow_sub_div_log` and
  `Papers.arxiv_2209_12845.lemma7_integral_psiPow_sub_div_log_of_rh`:
  `Lemma \ref{Lemma7}` (`main.tex:308–313`).
- `Papers.arxiv_2209_12845.piPow_sub_primeCounting_isLittleO`:
  Pointwise RH asymptotic for $\pi_k(t) - \pi(\lfloor t^{k+1}\rfloor_+)$.
- `Papers.arxiv_2209_12845.theorem3_forward_of_rh` and
  `Papers.arxiv_2209_12845.theorem3_sign_equivalence`:
  `Theorem 3` (`main.tex:70–80, 304–348`) for $0 < k \le 2.327$.

## Source correspondence

- `main.tex` (lines 308–327, `Lemma \ref{Lemma7}`):
  `lemma7_integral_psiPow_sub_div_log`, `lemma7_integral_psiPow_sub_div_log_of_rh`.
- `main.tex` (lines 244–245, 329–332, `(\ref{PiandPsi})` and
  $\Pi_k - \pi_k$): `piPow_sub_primeCounting_isLittleO`.
- `main.tex` (lines 70–80, 304–348, `Theorem 3`):
  `theorem3_forward_of_rh`, `theorem3_sign_equivalence`.

## Formalization notes

See `Papers/arxiv_2209_12845/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2209_12845/Errata.lean` for why the upper threshold in Theorem 3 is
$k \le 2.327$ (`2327 / 1000`) rather than $k \le 10.32$.
-/

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped BigOperators ArithmeticFunction

namespace Papers.arxiv_2209_12845

@[expose] public section

/-! ### 1. Hadamard--BPT Zero-Sum Bound -/

/-- Certified upper bound $\tau = 2 + \gamma - \log(4\pi) < 0.04620999$ (`4620999 / 100000000`)
from DeTemple's accelerated harmonic-logarithmic approximation (`k = 62`) and certified bounds
on $\log 2$, $\log 5$, and $\log(2\pi)$. -/
theorem ramanujanTau_lt_bpt : Complex.ramanujanTau < 4620999 / 100000000 := by
  have hlog4pi : Real.log (4 * Real.pi) = Real.log 2 + Real.log (2 * Real.pi) := by
    rw [show 4 * Real.pi = 2 * (2 * Real.pi) by ring,
      Real.log_mul two_ne_zero (by positivity)]
  rw [Complex.ramanujanTau_def, hlog4pi]
  linarith [Real.eulerMascheroniConstant_lt_d6, Real.log_two_gt_d9,
    ExplicitPrimeAbundancy.log_two_pi_gt]

/-- Under the Riemann Hypothesis, for every $k > 0$, the conjugate-paired zero sum satisfies
$$\sum_{\rho} \left|\frac{1}{(\rho + k)(\rho + k + 1)}\right| < \tau < 0.04620999.$$ -/
theorem tsum_two_inv_norm_zetaZero_shift_lt_bpt (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    (∑' i : Complex.UpperHalfZetaZeroIdx,
      2 * ‖(Complex.zetaZeroVal i.1 + (k : ℂ)) *
        (Complex.zetaZeroVal i.1 + (k : ℂ) + 1)‖⁻¹) < 4620999 / 100000000 := by
  have hreindex :
      (∑' i : Complex.UpperHalfZetaZeroIdx,
        2 * ‖(Complex.zetaZeroVal i.1 + (k : ℂ)) *
          (Complex.zetaZeroVal i.1 + (k : ℂ) + 1)‖⁻¹) =
      ∑' n : ℕ,
        2 * ‖(Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1 + (k : ℂ)) *
          (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1 + (k : ℂ) + 1)‖⁻¹ :=
    (Complex.upperHalfZetaZeroEquivNat.tsum_eq _).symm
  have hsum_tau : Summable (fun n : ℕ ↦ 2 / (1 / 4 + (Complex.zetaZeroPosOrd n) ^ 2)) := by
    refine ((Complex.summable_zetaZeroVal_inv_norm_sq.comp_injective
      (fun _ _ h ↦ Complex.upperHalfZetaZeroEquivNat.injective (Subtype.ext h))).mul_left
      8).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    dsimp only [Function.comp_def]
    set z := Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1
    have hz_strip := Complex.zetaZeroVal_mem_criticalStrip (Complex.upperHalfZetaZeroEquivNat n).1
    have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hle : ‖z‖ ^ 2 ≤ 4 * (1 / 4 + z.im ^ 2) := by
      rw [hns]; nlinarith [hz_strip.1, hz_strip.2.1]
    have hpos1 : 0 < 1 / 4 + z.im ^ 2 := by positivity
    have hpos2 : 0 < ‖z‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero _))
    rw [Complex.zetaZeroPosOrd_def, show 8 * (‖z‖ ^ 2)⁻¹ = 8 / ‖z‖ ^ 2 by ring,
      div_le_div_iff₀ hpos1 hpos2]
    linarith
  have hpt : ∀ n : ℕ,
      2 * ‖(Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1 + (k : ℂ)) *
        (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1 + (k : ℂ) + 1)‖⁻¹ ≤
      2 / (1 / 4 + (Complex.zetaZeroPosOrd n) ^ 2) := by
    intro n
    set z := Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1
    set t := Complex.zetaZeroPosOrd n
    have hre : z.re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH _
    have him : z.im = t := rfl
    have hsq1 : 1 / 4 + t ^ 2 < ‖z + (k : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero, hre, him]
      nlinarith
    have hsq2 : 1 / 4 + t ^ 2 < ‖z + (k : ℂ) + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, ofReal_re, one_re, add_im, ofReal_im, one_im, add_zero, hre, him]
      nlinarith
    have hden_gt : 1 / 4 + t ^ 2 < ‖(z + (k : ℂ)) * (z + (k : ℂ) + 1)‖ := by
      rw [norm_mul]
      have hprod : (1 / 4 + t ^ 2) ^ 2 < (‖z + (k : ℂ)‖ * ‖z + (k : ℂ) + 1‖) ^ 2 := by
        calc (1 / 4 + t ^ 2) ^ 2 = (1 / 4 + t ^ 2) * (1 / 4 + t ^ 2) := sq _
          _ < ‖z + (k : ℂ)‖ ^ 2 * ‖z + (k : ℂ) + 1‖ ^ 2 :=
              mul_lt_mul'' hsq1 hsq2 (by positivity) (by positivity)
          _ = (‖z + (k : ℂ)‖ * ‖z + (k : ℂ) + 1‖) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hprod
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden_gt.le) two_pos.le
  have hsum_lhs : Summable (fun n : ℕ ↦
      2 * ‖(Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1 + (k : ℂ)) *
        (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1 + (k : ℂ) + 1)‖⁻¹) :=
    hsum_tau.of_nonneg_of_le (fun _ ↦ by positivity) hpt
  rw [hreindex]
  calc (∑' n : ℕ,
        2 * ‖(Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1 + (k : ℂ)) *
          (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1 + (k : ℂ) + 1)‖⁻¹)
      ≤ ∑' n : ℕ, 2 / (1 / 4 + (Complex.zetaZeroPosOrd n) ^ 2) :=
        hsum_lhs.tsum_le_tsum hpt hsum_tau
    _ = Complex.ramanujanTau := Complex.tsum_two_div_quarter_add_zetaZeroPosOrd_sq_eq_tau hRH
    _ < 4620999 / 100000000 := ramanujanTau_lt_bpt

/-- Conditional Riemann Hypothesis bound on the shifted zeta-zero reciprocal sum for $k > 0$,
aliasing `tsum_two_inv_norm_zetaZero_shift_lt_bpt`. -/
theorem tsum_two_inv_norm_zetaZero_shift_lt_bpt_of_rh (hRH : RiemannHypothesis) {k : ℝ}
    (hk : 0 < k) :
    (∑' i : Complex.UpperHalfZetaZeroIdx,
      2 * ‖(Complex.zetaZeroVal i.1 + (k : ℂ)) *
        (Complex.zetaZeroVal i.1 + (k : ℂ) + 1)‖⁻¹) < 4620999 / 100000000 :=
  tsum_two_inv_norm_zetaZero_shift_lt_bpt hRH hk

/-! ### 2. Lemma 7 (`main.tex:308–313`) -/

private lemma measurable_psiPow (k : ℝ) : Measurable (psiPow k) := by
  have heq : psiPow k = fun x : ℝ ↦
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ k :=
    funext (psiPow_def k)
  rw [heq]
  exact (measurable_of_countable (fun N : ℕ ↦
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ k)).comp
    Nat.measurable_floor

/-- **`Lemma \ref{Lemma7}` (`main.tex:308–313`)**: assuming the Riemann Hypothesis and $k > 0$,
$$\left|\int_2^x \frac{\psi_k(t) - t^{k+1}/(k+1)}{\log t}\,dt\right| <
  0.04621\,\frac{x^{k+3/2}}{\log x}$$
for all sufficiently large $x$. -/
theorem lemma7_integral_psiPow_sub_div_log (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ x in atTop,
      |∫ t in (2 : ℝ)..x, (psiPow k t - t ^ (k + 1) / (k + 1)) / Real.log t| <
        (4621 / 100000 : ℝ) * (x ^ (k + 3 / 2 : ℝ) / Real.log x) := by
  have hk1 : 0 < k + 1 := by linarith
  have hk2 : 0 < k + 2 := by linarith
  let D : ℝ → ℝ := fun t ↦ psiPow k t - t ^ (k + 1) / (k + 1)
  let J : ℝ → ℝ := fun t ↦ ∫ u in (2 : ℝ)..t, D u
  let C_bpt : ℝ := ∑' i : Complex.UpperHalfZetaZeroIdx,
    2 * ‖(Complex.zetaZeroVal i.1 + (k : ℂ)) *
      (Complex.zetaZeroVal i.1 + (k : ℂ) + 1)‖⁻¹
  have hC_bpt_lt : C_bpt < 4620999 / 100000000 :=
    tsum_two_inv_norm_zetaZero_shift_lt_bpt hRH hk
  have hC_bpt_nn : 0 ≤ C_bpt := tsum_nonneg fun _ ↦ by positivity
  have hsum_bpt : Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
      2 * ‖(Complex.zetaZeroVal i.1 + (k : ℂ)) *
        (Complex.zetaZeroVal i.1 + (k : ℂ) + 1)‖⁻¹) := by
    refine ((Complex.summable_zetaZeroVal_inv_norm_sq.comp_injective
      (fun _ _ h ↦ Subtype.ext h : Function.Injective
        (fun i : Complex.UpperHalfZetaZeroIdx ↦ i.1))).mul_left 8).of_nonneg_of_le
      (fun _ ↦ by positivity) fun i ↦ ?_
    dsimp only [Function.comp_def]
    set z := Complex.zetaZeroVal i.1
    have hz_strip := Complex.zetaZeroVal_mem_criticalStrip i.1
    have hre : z.re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH i.1
    have hns : ‖z‖ ^ 2 = 1 / 4 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]; ring
    have hsq1 : 1 / 4 + z.im ^ 2 ≤ ‖z + (k : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero, hre]; nlinarith
    have hsq2 : 1 / 4 + z.im ^ 2 ≤ ‖z + (k : ℂ) + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, ofReal_re, one_re, add_im, ofReal_im, one_im, add_zero, hre]; nlinarith
    have hden_ge : ‖z‖ ^ 2 ≤ ‖(z + (k : ℂ)) * (z + (k : ℂ) + 1)‖ := by
      rw [norm_mul, hns]
      have hprod : (1 / 4 + z.im ^ 2) ^ 2 ≤ (‖z + (k : ℂ)‖ * ‖z + (k : ℂ) + 1‖) ^ 2 := by
        calc (1 / 4 + z.im ^ 2) ^ 2 = (1 / 4 + z.im ^ 2) * (1 / 4 + z.im ^ 2) := sq _
          _ ≤ ‖z + (k : ℂ)‖ ^ 2 * ‖z + (k : ℂ) + 1‖ ^ 2 :=
              mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
          _ = (‖z + (k : ℂ)‖ * ‖z + (k : ℂ) + 1‖) ^ 2 := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hprod
    have hpos_z : 0 < ‖z‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero _))
    rw [show 2 * ‖(z + (k : ℂ)) * (z + (k : ℂ) + 1)‖⁻¹ =
          2 / ‖(z + (k : ℂ)) * (z + (k : ℂ) + 1)‖ by ring,
      show 8 * (‖z‖ ^ 2)⁻¹ = 8 / ‖z‖ ^ 2 by ring,
      div_le_div_iff₀ (lt_of_lt_of_le hpos_z hden_ge) hpos_z]
    linarith
  obtain ⟨C₃, hC₃⟩ := (lemma3_explicit_formula_integral_psiPow hRH (by linarith : -1 < k)).bound
  obtain ⟨X₃, hX₃⟩ := Filter.eventually_atTop.mp hC₃
  obtain ⟨C_res, hC_res_nn, hC_res⟩ := abs_residueTerm_le_of_pos hk
  let T₀ : ℝ := max 2 X₃
  let C_init : ℝ := ∫ t in (2 : ℝ)..T₀, |D t|
  let M_rem : ℝ := max C₃ 0 + C_res + (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) + C_init
  have hJ_bd : ∀ t : ℝ, 2 ≤ t → |J t| ≤ C_bpt * t ^ (k + 3 / 2 : ℝ) + M_rem * t ^ (k + 1) := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hint_psi : IntervalIntegrable (psiPow k) volume 2 t :=
      (psiPow_mono_right k).intervalIntegrable
    have hint_pow : IntervalIntegrable (fun u : ℝ ↦ u ^ (k + 1) / (k + 1)) volume 2 t := by
      have hc : ContinuousOn (fun u : ℝ ↦ u ^ (k + 1) / (k + 1)) (Set.uIcc 2 t) := fun u hu ↦ by
        rw [Set.uIcc_of_le ht] at hu
        exact ((Real.continuousAt_rpow_const u (k + 1)
          (Or.inl (by linarith [hu.1]))).div_const _).continuousWithinAt
      exact hc.intervalIntegrable
    have hpow_ftc : (∫ u in (2 : ℝ)..t, u ^ (k + 1) / (k + 1)) =
        t ^ (k + 2) / ((k + 1) * (k + 2)) - (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) := by
      have hd : ∀ u ∈ Set.uIcc (2 : ℝ) t,
          HasDerivAt (fun s : ℝ ↦ s ^ (k + 2) / ((k + 1) * (k + 2)))
            (u ^ (k + 1) / (k + 1)) u := fun u hu ↦ by
        rw [Set.uIcc_of_le ht] at hu
        have hu_pos : 0 < u := by linarith [hu.1]
        refine ((Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne') (p := k + 2)).div_const
          ((k + 1) * (k + 2))).congr_deriv ?_
        rw [show (k + 2) - 1 = k + 1 by ring]
        field_simp [hk1.ne', hk2.ne']
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_pow
    have hJ_eq : J t = (∫ u in (2 : ℝ)..t, psiPow k u) -
        (t ^ (k + 2) / ((k + 1) * (k + 2)) - (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2))) := by
      dsimp only [J, D]; rw [intervalIntegral.integral_sub hint_psi hint_pow, hpow_ftc]
    have hS_bd : |∑' i : Complex.UpperHalfZetaZeroIdx,
        2 * ((t : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
          ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
            (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re| ≤
        C_bpt * t ^ (k + 3 / 2 : ℝ) := by
      have hterm_le : ∀ i : Complex.UpperHalfZetaZeroIdx,
          ‖2 * ((t : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
            ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
              (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re‖ ≤
          2 * ‖(Complex.zetaZeroVal i.1 + (k : ℂ)) *
            (Complex.zetaZeroVal i.1 + (k : ℂ) + 1)‖⁻¹ * t ^ (k + 3 / 2 : ℝ) := by
        intro i
        set z := Complex.zetaZeroVal i.1
        have hre : z.re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH i.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
        calc 2 * |((t : ℂ) ^ (z + (k : ℂ) + 1) / ((z + (k : ℂ)) * (z + (k : ℂ) + 1))).re|
            ≤ 2 * ‖(t : ℂ) ^ (z + (k : ℂ) + 1) / ((z + (k : ℂ)) * (z + (k : ℂ) + 1))‖ :=
              mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) two_pos.le
          _ = 2 * ‖(z + (k : ℂ)) * (z + (k : ℂ) + 1)‖⁻¹ * t ^ (k + 3 / 2 : ℝ) := by
              rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, div_eq_mul_inv]
              have hexp : (z + (k : ℂ) + 1).re = k + 3 / 2 := by simp [hre]; ring
              rw [hexp]; ring
      have hnorm_sum : Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
          ‖2 * ((t : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
            ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
              (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re‖) :=
        (hsum_bpt.mul_right (t ^ (k + 3 / 2 : ℝ))).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) hterm_le
      rw [← Real.norm_eq_abs, ← tsum_mul_right]
      exact (norm_tsum_le_tsum_norm hnorm_sum).trans
        (hnorm_sum.tsum_le_tsum hterm_le (hsum_bpt.mul_right (t ^ (k + 3 / 2 : ℝ))))
    have h1_le : 1 ≤ t ^ (k + 1) := Real.one_le_rpow (by linarith) hk1.le
    have htk1_le : t ^ (k - 1) ≤ t ^ (k + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rcases le_or_gt T₀ t with ht_T₀ | ht_lt_T₀
    · have h3 := hX₃ t ((le_max_right 2 X₃).trans ht_T₀)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h3
      have hsplit : J t = ((∫ u in (2 : ℝ)..t, psiPow k u) -
          (t ^ (k + 2) / ((k + 1) * (k + 2)) -
            (∑' i : Complex.UpperHalfZetaZeroIdx,
              2 * ((t : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
                ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
                  (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) +
            residueTerm k t)) -
          (∑' i : Complex.UpperHalfZetaZeroIdx,
            2 * ((t : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
              ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
                (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) +
          residueTerm k t + (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) := by
        rw [hJ_eq]; ring
      have habs : |J t| ≤ C₃ * t ^ (k - 1) + C_bpt * t ^ (k + 3 / 2 : ℝ) +
          C_res * t ^ (k + 1) + (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) := by
        rw [hsplit]
        let E_int := (∫ u in (2 : ℝ)..t, psiPow k u) -
          (t ^ (k + 2) / ((k + 1) * (k + 2)) -
            (∑' i : Complex.UpperHalfZetaZeroIdx,
              2 * ((t : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
                ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
                  (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) +
            residueTerm k t)
        let S_zero := ∑' i : Complex.UpperHalfZetaZeroIdx,
          2 * ((t : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
            ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
              (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re
        have htri1 := abs_add_le (E_int - S_zero + residueTerm k t)
          ((2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)))
        have htri2 := abs_add_le (E_int - S_zero) (residueTerm k t)
        have htri3 := abs_sub E_int S_zero
        rw [abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)))] at htri1
        have hE_le : |E_int| ≤ C₃ * t ^ (k - 1) := h3
        have hS_le : |S_zero| ≤ C_bpt * t ^ (k + 3 / 2 : ℝ) := hS_bd
        linarith [hE_le, hS_le, hC_res t ht, htri1, htri2, htri3]
      have hrem1 : C₃ * t ^ (k - 1) ≤ max C₃ 0 * t ^ (k + 1) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left htk1_le (le_max_right _ _))
      have hrem2 : (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) ≤
          ((2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2))) * t ^ (k + 1) := by
        nlinarith [show 0 ≤ (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) by positivity]
      have hC_init_nn : 0 ≤ C_init := by
        dsimp only [C_init]; rw [intervalIntegral.integral_of_le (le_max_left 2 X₃)]
        exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
      dsimp only [M_rem]
      nlinarith [show 0 ≤ t ^ (k + 1) by positivity]
    · have hint_psi_T₀ : IntervalIntegrable (psiPow k) volume 2 T₀ :=
        (psiPow_mono_right k).intervalIntegrable
      have hint_pow_T₀ : IntervalIntegrable (fun u : ℝ ↦ u ^ (k + 1) / (k + 1)) volume 2 T₀ := by
        have hc : ContinuousOn (fun u : ℝ ↦ u ^ (k + 1) / (k + 1)) (Set.uIcc 2 T₀) := fun u hu ↦ by
          rw [Set.uIcc_of_le (le_max_left 2 X₃)] at hu
          exact ((Real.continuousAt_rpow_const u (k + 1)
            (Or.inl (by linarith [hu.1]))).div_const _).continuousWithinAt
        exact hc.intervalIntegrable
      have hint_abs : IntervalIntegrable (fun u : ℝ ↦ |D u|) volume 2 T₀ := by
        simpa only [Real.norm_eq_abs] using (hint_psi_T₀.sub hint_pow_T₀).norm
      have hJ_le_init : |J t| ≤ C_init := by
        calc |J t| ≤ ∫ u in (2 : ℝ)..t, |D u| :=
              intervalIntegral.abs_integral_le_integral_abs ht
          _ ≤ ∫ u in (2 : ℝ)..T₀, |D u| :=
              intervalIntegral.integral_mono_interval le_rfl ht ht_lt_T₀.le
                (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint_abs
      have hM_nn : 0 ≤ M_rem := by
        have hC_init_nn : 0 ≤ C_init := (abs_nonneg _).trans hJ_le_init
        dsimp only [M_rem]; positivity
      have hinit_le : C_init ≤ M_rem * t ^ (k + 1) := by
        have : C_init ≤ M_rem := by
          have : 0 ≤ max C₃ 0 + C_res + (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) := by positivity
          dsimp only [M_rem]; linarith
        nlinarith
      nlinarith [show 0 ≤ C_bpt * t ^ (k + 3 / 2 : ℝ) by positivity]
  have hd_meas : Measurable D :=
    (measurable_psiPow k).sub ((measurable_id.pow_const (k + 1)).div_const (k + 1))
  have ho_I1 :
      (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) =o[atTop]
      fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) / Real.log x := by
    have h1 := isBigO_integral_rpow_mul_log_rpow_sub (-2) (by linarith : -1 < k + 1 / 2)
    have hmain : (fun x : ℝ ↦ (1 / (k + 1 / 2 + 1)) * x ^ (k + 1 / 2 + 1) *
        Real.log x ^ (-2 : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) / Real.log x := by
      rw [isLittleO_iff]
      intro c hc
      obtain ⟨T, hT⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop
        (|1 / (k + 1 / 2 + 1)| / c))
      filter_upwards [eventually_ge_atTop (max 2 T)] with x hx
      have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
      have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < x) _),
        abs_of_pos (Real.rpow_pos_of_pos hlogx _), Real.norm_of_nonneg (by positivity),
        show k + 1 / 2 + 1 = k + 3 / 2 by ring,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogx.le,
        Real.rpow_natCast, sq, mul_inv,
        show |1 / (k + 3 / 2)| * x ^ (k + 3 / 2 : ℝ) * ((Real.log x)⁻¹ * (Real.log x)⁻¹) =
          (|1 / (k + 3 / 2)| * (Real.log x)⁻¹) * (x ^ (k + 3 / 2 : ℝ) / Real.log x) by
          rw [div_eq_mul_inv]; ring]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h1' : |1 / (k + 3 / 2)| ≤ Real.log x * c := by
        rw [show k + 3 / 2 = k + 1 / 2 + 1 by ring]
        exact (div_le_iff₀ hc).mp (hT x ((le_max_right _ _).trans hx))
      calc |1 / (k + 3 / 2)| * (Real.log x)⁻¹
          ≤ (Real.log x * c) * (Real.log x)⁻¹ := by gcongr
        _ = c := by field_simp [hlogx.ne']
    have hrem : (fun x : ℝ ↦ x ^ (k + 1 / 2 + 1) * Real.log x ^ (-2 - 1 : ℝ)) =o[atTop]
        fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) / Real.log x := by
      rw [isLittleO_iff]
      intro c hc
      obtain ⟨T, hT⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop (1 / c))
      filter_upwards [eventually_ge_atTop (max (Real.exp 1) T)] with x hx
      have hx_e : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_e
      have hlogx1 : 1 ≤ Real.log x :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx_e)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        show k + 1 / 2 + 1 = k + 3 / 2 by ring,
        show (-2 - 1 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
        Real.rpow_natCast,
        show x ^ (k + 3 / 2 : ℝ) * (Real.log x ^ 3)⁻¹ =
          ((x ^ (k + 3 / 2 : ℝ) / Real.log x) / Real.log x) / Real.log x by
          rw [div_div, div_div, div_eq_mul_inv]; ring,
        div_le_iff₀ (by positivity)]
      have h1' : 1 ≤ Real.log x * c := (div_le_iff₀ hc).mp (hT x ((le_max_right _ _).trans hx))
      calc (x ^ (k + 3 / 2 : ℝ) / Real.log x) / Real.log x
          ≤ (x ^ (k + 3 / 2 : ℝ) / Real.log x) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hlogx1
        _ = 1 * (x ^ (k + 3 / 2 : ℝ) / Real.log x) := by ring
        _ ≤ (Real.log x * c) * (x ^ (k + 3 / 2 : ℝ) / Real.log x) := by gcongr
        _ = c * (x ^ (k + 3 / 2 : ℝ) / Real.log x) * Real.log x := by
            field_simp [(by linarith : Real.log x ≠ 0)]
    exact ((h1.trans_isLittleO hrem).add hmain).congr'
      (.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have ho_I2 : (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, t ^ k * Real.log t ^ (-2 : ℝ)) =o[atTop]
      fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) / Real.log x := by
    have h1 := isBigO_integral_rpow_mul_log_rpow_sub (-2) (by linarith : -1 < k)
    have hdom : (fun x : ℝ ↦ x ^ (k + 1) * Real.log x ^ (-2 : ℝ)) =o[atTop]
        fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) / Real.log x := by
      rw [isLittleO_iff]
      intro c hc
      obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_rpow_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (1 / c))
      filter_upwards [eventually_ge_atTop (max (Real.exp 1) T)] with x hx
      have hx_e : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_e
      have hlogx1 : 1 ≤ Real.log x :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx_e)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
        Real.rpow_natCast, sq, ← div_eq_mul_inv, ← div_div]
      have h1' : 1 ≤ x ^ (1 / 2 : ℝ) * c :=
        (div_le_iff₀ hc).mp (hT x ((le_max_right _ _).trans hx))
      have hpow_split : x ^ (k + 3 / 2 : ℝ) = x ^ (k + 1) * x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      calc (x ^ (k + 1) / Real.log x) / Real.log x
          ≤ (x ^ (k + 1) / Real.log x) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hlogx1
        _ = (1 * x ^ (k + 1)) / Real.log x := by ring
        _ ≤ ((x ^ (1 / 2 : ℝ) * c) * x ^ (k + 1)) / Real.log x := by gcongr
        _ = c * (x ^ (k + 3 / 2 : ℝ) / Real.log x) := by rw [hpow_split]; ring
    have hrem : (fun x : ℝ ↦ x ^ (k + 1) * Real.log x ^ (-2 - 1 : ℝ)) =o[atTop]
        fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) / Real.log x := by
      refine (IsBigO.of_bound 1 ?_).trans_isLittleO hdom
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
      have hlogx1 : 1 ≤ Real.log x :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx)
      have hlogx_pos : 0 < Real.log x := by linarith
      have he_eq : (-2 - 1 : ℝ) = -3 := by norm_num
      rw [he_eq, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), one_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hlogx1 (by norm_num))
        (Real.rpow_nonneg (by positivity) _)
    exact ((h1.trans_isLittleO hrem).add (hdom.const_mul_left (1 / (k + 1)))).congr'
      (.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have ho_pow : (fun x : ℝ ↦ M_rem * x ^ (k + 1) / Real.log x) =o[atTop]
      fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) / Real.log x := by
    rw [isLittleO_iff]
    intro c hc
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_rpow_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (|M_rem| / c))
    filter_upwards [eventually_ge_atTop (max 2 T)] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
      abs_of_pos hlogx, Real.norm_of_nonneg (by positivity),
      ← mul_div_assoc, div_le_div_iff_of_pos_right hlogx]
    have h1' : |M_rem| ≤ x ^ (1 / 2 : ℝ) * c :=
      (div_le_iff₀ hc).mp (hT x ((le_max_right _ _).trans hx))
    have hpow_split : x ^ (k + 3 / 2 : ℝ) = x ^ (k + 1) * x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    calc |M_rem| * x ^ (k + 1) ≤ (x ^ (1 / 2 : ℝ) * c) * x ^ (k + 1) := by gcongr
      _ = c * x ^ (k + 3 / 2 : ℝ) := by rw [hpow_split]; ring
  let δ : ℝ := ((4621 / 100000 : ℝ) - C_bpt) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  filter_upwards [eventually_ge_atTop (2 : ℝ), ho_pow.bound hδ,
    (ho_I1.const_mul_left C_bpt).bound hδ,
    (ho_I2.const_mul_left M_rem).bound hδ] with x hx h1 h2 h3
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hD_bd : ∀ u ∈ Set.Icc (2 : ℝ) x, |D u| ≤ psiPow k x + x ^ (k + 1) / (k + 1) := fun u hu ↦ by
    dsimp only [D]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (psiPow_nonneg _ _)]; exact psiPow_mono_right k hu.2
    · rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _) hk1.le)]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by linarith [hu.1]) hu.2 hk1.le) hk1.le
  have hibp := integral_div_log_eq_ibp hd_meas hx hD_bd
  have hint_D_2x : IntervalIntegrable D volume 2 x :=
    (psiPow_mono_right k).intervalIntegrable.sub
      (ContinuousOn.intervalIntegrable fun u hu ↦ by
        rw [Set.uIcc_of_le hx] at hu
        exact ((Real.continuousAt_rpow_const u (k + 1)
          (Or.inl (by linarith [hu.1]))).div_const _).continuousWithinAt)
  have hJ_cont_2x : ContinuousOn J (Set.uIcc 2 x) :=
    intervalIntegral.continuousOn_primitive_interval
      (by rw [Set.uIcc_of_le hx]; exact hint_D_2x.1.congr_set_ae Ioc_ae_eq_Icc.symm)
  have hint_J : IntervalIntegrable (fun t : ℝ ↦ J t / (t * Real.log t ^ 2)) volume 2 x :=
    ContinuousOn.intervalIntegrable fun t ht ↦ by
      have ht' : t ∈ Set.Icc (2 : ℝ) x := by rwa [Set.uIcc_of_le hx] at ht
      have ht_pos : 0 < t := by linarith [ht'.1]
      have hlogt_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht'.1])).ne'
      have hden_ne : t * Real.log t ^ 2 ≠ 0 := by positivity
      exact (hJ_cont_2x t ht).div
        (continuousWithinAt_id.mul
          ((Real.continuousAt_log ht_pos.ne').continuousWithinAt.pow 2)) hden_ne
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ C_bpt * (t ^ (k + 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) +
        M_rem * (t ^ k * Real.log t ^ (-2 : ℝ))) volume 2 x := by
    have hi_a : IntervalIntegrable (fun t : ℝ ↦ t ^ (k + 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ))
        volume 2 x := by
      refine (ContinuousOn.intervalIntegrable fun t ht ↦ ?_)
      rw [Set.uIcc_of_le hx] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ((Real.continuousAt_rpow_const t (k + 1 / 2) (Or.inl ht_pos.ne')).mul
        ((Real.continuousAt_rpow_const (Real.log t) (-2) (Or.inl hlogt)).comp
          (Real.continuousAt_log ht_pos.ne'))).continuousWithinAt
    have hi_b : IntervalIntegrable (fun t : ℝ ↦ t ^ k * Real.log t ^ (-2 : ℝ)) volume 2 x := by
      refine (ContinuousOn.intervalIntegrable fun t ht ↦ ?_)
      rw [Set.uIcc_of_le hx] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ((Real.continuousAt_rpow_const t k (Or.inl ht_pos.ne')).mul
        ((Real.continuousAt_rpow_const (Real.log t) (-2) (Or.inl hlogt)).comp
          (Real.continuousAt_log ht_pos.ne'))).continuousWithinAt
    exact (hi_a.const_mul C_bpt).add (hi_b.const_mul M_rem)
  have hsec : |∫ t in (2 : ℝ)..x, J t / (t * Real.log t ^ 2)| ≤
      C_bpt * (∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) +
        M_rem * (∫ t in (2 : ℝ)..x, t ^ k * Real.log t ^ (-2 : ℝ)) := by
    calc |∫ t in (2 : ℝ)..x, J t / (t * Real.log t ^ 2)|
        ≤ ∫ t in (2 : ℝ)..x, |J t / (t * Real.log t ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs hx
      _ ≤ ∫ t in (2 : ℝ)..x, (C_bpt * (t ^ (k + 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) +
            M_rem * (t ^ k * Real.log t ^ (-2 : ℝ))) := by
          refine intervalIntegral.integral_mono_on hx hint_J.norm hint_rhs fun t ht ↦ ?_
          have ht_pos : 0 < t := by linarith [ht.1]
          have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          rw [abs_div, abs_of_pos (by positivity : 0 < t * Real.log t ^ 2)]
          have hdiv_le : |J t| / (t * Real.log t ^ 2) ≤
              (C_bpt * t ^ (k + 3 / 2 : ℝ) + M_rem * t ^ (k + 1)) / (t * Real.log t ^ 2) :=
            div_le_div_of_nonneg_right (hJ_bd t ht.1) (by positivity)
          have hrew : (C_bpt * t ^ (k + 3 / 2 : ℝ) + M_rem * t ^ (k + 1)) / (t * Real.log t ^ 2) =
              C_bpt * (t ^ (k + 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) +
                M_rem * (t ^ k * Real.log t ^ (-2 : ℝ)) := by
            have hp1 : t ^ (k + 3 / 2 : ℝ) = t ^ (k + 1 / 2 : ℝ) * t := by
              rw [show k + 3 / 2 = (k + 1 / 2) + 1 by ring, Real.rpow_add_one ht_pos.ne']
            have hp2 : t ^ (k + 1) = t ^ k * t := Real.rpow_add_one ht_pos.ne' k
            rw [hp1, hp2, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogt.le,
              Real.rpow_natCast]
            field_simp [ht_pos.ne', hlogt.ne']
          linarith
      _ = C_bpt * (∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) +
            M_rem * (∫ t in (2 : ℝ)..x, t ^ k * Real.log t ^ (-2 : ℝ)) := by
          rw [intervalIntegral.integral_add
            (ContinuousOn.intervalIntegrable fun t ht ↦ by
              rw [Set.uIcc_of_le hx] at ht
              have ht_pos : 0 < t := by linarith [ht.1]
              have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
              exact continuousWithinAt_const.mul
                (((Real.continuousAt_rpow_const t (k + 1 / 2) (Or.inl ht_pos.ne')).mul
                  ((Real.continuousAt_rpow_const (Real.log t) (-2) (Or.inl hlogt)).comp
                    (Real.continuousAt_log ht_pos.ne'))).continuousWithinAt))
            (ContinuousOn.intervalIntegrable fun t ht ↦ by
              rw [Set.uIcc_of_le hx] at ht
              have ht_pos : 0 < t := by linarith [ht.1]
              have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
              exact continuousWithinAt_const.mul
                (((Real.continuousAt_rpow_const t k (Or.inl ht_pos.ne')).mul
                  ((Real.continuousAt_rpow_const (Real.log t) (-2) (Or.inl hlogt)).comp
                    (Real.continuousAt_log ht_pos.ne'))).continuousWithinAt)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hfirst : |J x / Real.log x| ≤
      C_bpt * (x ^ (k + 3 / 2 : ℝ) / Real.log x) + M_rem * x ^ (k + 1) / Real.log x := by
    rw [abs_div, abs_of_pos hlogx]
    calc |J x| / Real.log x ≤ (C_bpt * x ^ (k + 3 / 2 : ℝ) + M_rem * x ^ (k + 1)) / Real.log x :=
          div_le_div_of_nonneg_right (hJ_bd x hx) hlogx.le
      _ = C_bpt * (x ^ (k + 3 / 2 : ℝ) / Real.log x) + M_rem * x ^ (k + 1) / Real.log x := by ring
  have hM_nn : 0 ≤ M_rem := by
    have hC_init_nn : 0 ≤ C_init := by
      dsimp only [C_init]; rw [intervalIntegral.integral_of_le (le_max_left 2 X₃)]
      exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
    dsimp only [M_rem]; positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1 h2 h3
  have h1' := (le_abs_self _).trans h1
  have h2' := (le_abs_self _).trans h2
  have h3' := (le_abs_self _).trans h3
  have htot_le : |∫ t in (2 : ℝ)..x, D t / Real.log t| ≤
      (C_bpt + 3 * δ) * (x ^ (k + 3 / 2 : ℝ) / Real.log x) := by
    calc |∫ t in (2 : ℝ)..x, D t / Real.log t|
        ≤ |J x / Real.log x| + |∫ t in (2 : ℝ)..x, J t / (t * Real.log t ^ 2)| := by
          rw [hibp]; exact abs_add_le _ _
      _ ≤ C_bpt * (x ^ (k + 3 / 2 : ℝ) / Real.log x) + M_rem * x ^ (k + 1) / Real.log x +
            (C_bpt * (∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) +
              M_rem * (∫ t in (2 : ℝ)..x, t ^ k * Real.log t ^ (-2 : ℝ))) :=
          add_le_add hfirst hsec
      _ ≤ C_bpt * (x ^ (k + 3 / 2 : ℝ) / Real.log x) + δ * (x ^ (k + 3 / 2 : ℝ) / Real.log x) +
            (δ * (x ^ (k + 3 / 2 : ℝ) / Real.log x) + δ * (x ^ (k + 3 / 2 : ℝ) / Real.log x)) := by
          gcongr
      _ = (C_bpt + 3 * δ) * (x ^ (k + 3 / 2 : ℝ) / Real.log x) := by ring
  have hcoeff : C_bpt + 3 * δ < 4621 / 100000 := by dsimp only [δ]; linarith
  exact htot_le.trans_lt (mul_lt_mul_of_pos_right hcoeff (by positivity))

/-- Conditional Riemann Hypothesis bound on $\int_2^x (\psi_k(t) - t^{k+1}/(k+1)) / \log t\,dt$
for $k > 0$, aliasing `lemma7_integral_psiPow_sub_div_log`. -/
theorem lemma7_integral_psiPow_sub_div_log_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ x in atTop,
      |∫ t in (2 : ℝ)..x, (psiPow k t - t ^ (k + 1) / (k + 1)) / Real.log t| <
        (4621 / 100000 : ℝ) * (x ^ (k + 3 / 2 : ℝ) / Real.log x) :=
  lemma7_integral_psiPow_sub_div_log hRH hk

/-! ### 3. Theorem 3: Sign Equivalence (`main.tex:70–80, 304–348`) -/

private lemma hasDerivAt_logIntegral_self {u : ℝ} (hu1 : 1 < u) :
    HasDerivAt TauCeti.Real.logIntegral ((Real.log u)⁻¹) u := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (Real.log t)⁻¹) u :=
    (Real.continuousAt_log (by linarith)).inv₀ (Real.log_pos hu1).ne'
  have hcont_on : ContinuousOn (fun t : ℝ ↦ (Real.log t)⁻¹) (Set.Ioi 1) := by
    simpa using TauCeti.Real.continuousOn_inv_log_pow 1
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume 2 u := by
    simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two hu1
  have heq : TauCeti.Real.logIntegral = fun t : ℝ ↦ ∫ s in (2 : ℝ)..t, (Real.log s)⁻¹ :=
    funext TauCeti.Real.logIntegral_def
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont_on.stronglyMeasurableAtFilter isOpen_Ioi u hu1) hcont

private lemma integral_div_mul_log_sq_eq_ibp {f : ℝ → ℝ} (hf_meas : Measurable f)
    {x : ℝ} (hx : 2 ≤ x) {M : ℝ} (hM : ∀ u ∈ Set.Icc (2 : ℝ) x, |f u| ≤ M) :
    (∫ u in (2 : ℝ)..x, f u / (u * Real.log u ^ 2)) =
      (∫ u in (2 : ℝ)..x, f u) / (x * Real.log x ^ 2) +
        ∫ t in (2 : ℝ)..x,
          (∫ u in (2 : ℝ)..t, f u) * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hM_nn : 0 ≤ M := (abs_nonneg (f 2)).trans (hM 2 ⟨le_rfl, hx⟩)
  let w₂ : ℝ → ℝ := fun t ↦ (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)
  have hw₂_cont : ContinuousOn w₂ (Set.Icc 2 x) := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact ((continuousAt_const.add (continuousAt_const.div
      (Real.continuousAt_log ht0) hlogt)).div
      ((continuousAt_id.pow 2).mul ((Real.continuousAt_log ht0).pow 2))
      (mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hlogt))).continuousWithinAt
  have hw₂_bd : ∀ t ∈ Set.Icc (2 : ℝ) x, |w₂ t| ≤ 5 / (4 * Real.log 2 ^ 2) := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hlogt_ge : (1 / 2 : ℝ) ≤ Real.log t := by
      have := Real.log_two_gt_d9
      linarith [Real.log_le_log two_pos ht.1]
    have h12 : 1 + 2 / Real.log t ≤ 5 := by
      have : 2 / Real.log t ≤ 4 := by rw [div_le_iff₀ hlogt_pos]; linarith
      linarith
    have hden : 4 * Real.log 2 ^ 2 ≤ t ^ 2 * Real.log t ^ 2 := by
      have hlog_le : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht.1
      have hsq_t : 4 ≤ t ^ 2 := by nlinarith [ht.1]
      have hsq_l : Real.log 2 ^ 2 ≤ Real.log t ^ 2 := by nlinarith [hlog2, hlog_le]
      nlinarith [sq_nonneg (Real.log 2)]
    dsimp only [w₂]
    rw [abs_of_pos (by positivity)]
    exact div_le_div₀ (by positivity) h12 (by positivity) hden
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := isClosed_le continuous_snd continuous_fst |>.measurableSet
  let G₂ : ℝ × ℝ → ℝ := S.indicator (fun p : ℝ × ℝ ↦ f p.2 * w₂ p.1)
  have hw₂_meas : Measurable w₂ :=
    (measurable_const.add (measurable_const.div Real.measurable_log)).div
      ((measurable_id.pow_const 2).mul (Real.measurable_log.pow_const 2))
  have hG₂_meas : Measurable G₂ :=
    ((hf_meas.comp measurable_snd).mul (hw₂_meas.comp measurable_fst)).indicator hS_meas
  let μ : Measure ℝ := volume.restrict (Set.Ioc 2 x)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hG₂_int : Integrable G₂ (μ.prod μ) := by
    refine Integrable.of_bound hG₂_meas.aestronglyMeasurable
      (M * (5 / (4 * Real.log 2 ^ 2))) ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    filter_upwards with p hp
    rw [Real.norm_eq_abs]
    by_cases hpS : p ∈ S
    · simp only [G₂, Set.indicator_of_mem hpS, abs_mul]
      exact mul_le_mul (hM p.2 (Set.Ioc_subset_Icc_self hp.2))
        (hw₂_bd p.1 (Set.Ioc_subset_Icc_self hp.1)) (abs_nonneg _) hM_nn
    · simp only [G₂, Set.indicator_of_notMem hpS, abs_zero]
      positivity
  have hswap := MeasureTheory.integral_integral_swap (f := fun t u ↦ G₂ (t, u)) hG₂_int
  have hLHS : (∫ t in (2 : ℝ)..x,
      (∫ u in (2 : ℝ)..t, f u) * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)) =
      ∫ t : ℝ, (∫ u : ℝ, G₂ (t, u) ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht2 : 2 ≤ t := ht.1.le
    have h_inner : (∫ u : ℝ, G₂ (t, u) ∂μ) = (∫ u in (2 : ℝ)..t, f u) * w₂ t := by
      have heq_ind : (fun u : ℝ ↦ G₂ (t, u)) =
          (Set.Iic t).indicator (fun u : ℝ ↦ f u * w₂ t) := by
        ext u; by_cases hu : u ≤ t <;> simp [G₂, S, hu]
      rw [heq_ind, MeasureTheory.integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioc_of_le ht.2,
        ← intervalIntegral.integral_of_le ht2, intervalIntegral.integral_mul_const]
    rw [h_inner]; dsimp only [w₂]; ring
  have hw₂_ftc : ∀ u ∈ Set.Ioc (2 : ℝ) x,
      (∫ t in u..x, w₂ t) = (u * Real.log u ^ 2)⁻¹ - (x * Real.log x ^ 2)⁻¹ := by
    intro u hu
    have hu_le_x : u ≤ x := hu.2
    have hd : ∀ t ∈ Set.uIcc u x,
        HasDerivAt (fun s : ℝ ↦ -(s * Real.log s ^ 2)⁻¹) (w₂ t) t := by
      intro t ht
      rw [Set.uIcc_of_le hu_le_x] at ht
      have ht0 : t ≠ 0 := by linarith [hu.1, ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [hu.1, ht.1])).ne'
      have hd_den : HasDerivAt (fun s : ℝ ↦ s * Real.log s ^ 2)
          (Real.log t ^ 2 + 2 * Real.log t) t := by
        have h1 := (hasDerivAt_id' t).mul ((Real.hasDerivAt_log ht0).pow 2)
        refine h1.congr_deriv ?_
        simp only [Pi.pow_apply]; field_simp [ht0]; ring
      refine (hd_den.inv (mul_ne_zero ht0 (pow_ne_zero 2 hlogt))).neg.congr_deriv ?_
      dsimp only [w₂]; field_simp [ht0, hlogt]
    have hc : ContinuousOn w₂ (Set.uIcc u x) :=
      hw₂_cont.mono (Set.uIcc_of_le hu_le_x ▸ Set.Icc_subset_Icc_left hu.1.le)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    ring
  have hRHS : (∫ u in (2 : ℝ)..x, f u / (u * Real.log u ^ 2)) -
      (∫ u in (2 : ℝ)..x, f u) / (x * Real.log x ^ 2) =
      ∫ u : ℝ, (∫ t : ℝ, G₂ (t, u) ∂μ) ∂μ := by
    have hf_int : IntervalIntegrable f volume 2 x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
      exact (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono'
        hf_meas.aestronglyMeasurable
        (by rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards with u hu; exact hM u hu)
    have hf_div_int : IntervalIntegrable (fun u : ℝ ↦ f u / (u * Real.log u ^ 2)) volume 2 x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
      exact (integrableOn_const (C := M / (2 * Real.log 2 ^ 2))
        (hs := measure_Icc_lt_top.ne)).mono'
        ((hf_meas.div (measurable_id.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable)
        (by
          rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards with u hu
          have hu_pos : 0 < u := by linarith [hu.1]
          have hlogu : Real.log 2 ≤ Real.log u := Real.log_le_log two_pos hu.1
          rw [Real.norm_eq_abs, abs_div,
            abs_of_pos (mul_pos hu_pos (sq_pos_of_pos (by linarith [hlog2, hlogu])))]
          exact div_le_div₀ hM_nn (hM u hu) (by positivity) (by gcongr; exact hu.1))
    rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub hf_div_int (hf_int.mul_const _),
      intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have heq_ind : (fun t : ℝ ↦ G₂ (t, u)) =
        (Set.Ici u).indicator (fun t : ℝ ↦ f u * w₂ t) := by
      ext t; by_cases ht : u ≤ t <;> simp [G₂, S, ht]
    have hIci_inter : Set.Ici u ∩ Set.Ioc 2 x = Set.Icc u x := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hu.1.trans_le h1, h2⟩⟩
    have h_inner : (∫ t : ℝ, G₂ (t, u) ∂μ) =
        f u * ((u * Real.log u ^ 2)⁻¹ - (x * Real.log x ^ 2)⁻¹) := by
      rw [heq_ind, MeasureTheory.integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, hIci_inter,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hu.2,
        intervalIntegral.integral_const_mul, hw₂_ftc u hu]
    rw [h_inner, div_eq_mul_inv]
    ring
  linarith

/-- Pointwise RH asymptotic for $\pi_k(t) - \pi(\lfloor t^{k+1}\rfloor_+)$
(`main.tex:244–245, 329–332`):
$$\pi_k(t) - \pi(\lfloor t^{k+1}\rfloor_+) = \frac{\psi_k(t) - t^{k+1}/(k+1)}{\log t} -
  \frac{t^{k+1/2}}{(2k+1)\log t} + o\!\left(\frac{t^{k+1/2}}{\log t}\right).$$ -/
theorem piPow_sub_primeCounting_isLittleO (hRH : RiemannHypothesis) {k : ℝ} (hk0 : 0 < k) :
    (fun t : ℝ ↦ (piPow k t - (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ)) -
      ((psiPow k t - t ^ (k + 1) / (k + 1)) / Real.log t -
        t ^ (k + 1 / 2 : ℝ) / ((2 * k + 1) * Real.log t))) =o[atTop]
    fun t : ℝ ↦ t ^ (k + 1 / 2 : ℝ) / Real.log t := by
  have hk1 : 0 < k + 1 := by linarith
  have hk2 : 0 < k + 2 := by linarith
  have hk_ne : k ≠ -1 := by linarith
  let D : ℝ → ℝ := fun t ↦ psiPow k t - t ^ (k + 1) / (k + 1)
  let J : ℝ → ℝ := fun u ↦ ∫ s in (2 : ℝ)..u, D s
  have hd_meas : Measurable D :=
    (measurable_psiPow k).sub ((measurable_id.pow_const (k + 1)).div_const (k + 1))
  obtain ⟨C₄, hC₄⟩ := (lemma4_asymptotic hRH (by linarith : -1 < k)).bound
  obtain ⟨X₄, hX₄⟩ := Filter.eventually_atTop.mp hC₄
  let T₄ : ℝ := max 2 X₄
  let C_init : ℝ := ∫ s in (2 : ℝ)..T₄, |D s|
  let M₄ : ℝ := 2 * max C₄ 0 + (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) + C_init
  have hJ_bd : ∀ u : ℝ, 2 ≤ u → |J u| ≤ M₄ * u ^ (k + 3 / 2 : ℝ) := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    have hint_psi : IntervalIntegrable (psiPow k) volume 2 u :=
      (psiPow_mono_right k).intervalIntegrable
    have hint_pow : IntervalIntegrable (fun s : ℝ ↦ s ^ (k + 1) / (k + 1)) volume 2 u :=
      ContinuousOn.intervalIntegrable fun s hs ↦ by
        rw [Set.uIcc_of_le hu] at hs
        exact ((Real.continuousAt_rpow_const s (k + 1)
          (Or.inl (by linarith [hs.1]))).div_const _).continuousWithinAt
    have hpow_ftc : (∫ s in (2 : ℝ)..u, s ^ (k + 1) / (k + 1)) =
        u ^ (k + 2) / ((k + 1) * (k + 2)) - (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) := by
      have hd : ∀ s ∈ Set.uIcc (2 : ℝ) u,
          HasDerivAt (fun r : ℝ ↦ r ^ (k + 2) / ((k + 1) * (k + 2)))
            (s ^ (k + 1) / (k + 1)) s := fun s hs ↦ by
        rw [Set.uIcc_of_le hu] at hs
        have hs_pos : 0 < s := by linarith [hs.1]
        refine ((Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne') (p := k + 2)).div_const
          ((k + 1) * (k + 2))).congr_deriv ?_
        rw [show (k + 2) - 1 = k + 1 by ring]; field_simp [hk1.ne', hk2.ne']
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_pow
    have hJ_eq : J u = ((∫ s in (2 : ℝ)..u, psiPow k s) - u ^ (k + 2) / ((k + 1) * (k + 2))) +
        (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) := by
      dsimp only [J, D]; rw [intervalIntegral.integral_sub hint_psi hint_pow, hpow_ftc]; ring
    have h1_le : 1 ≤ u ^ (k + 3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by positivity)
    have hu_le : u ≤ u ^ (k + 3 / 2 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ u)
        (by linarith : (1 : ℝ) ≤ k + 3 / 2)
    rcases le_or_gt T₄ u with hu_T₄ | hu_lt_T₄
    · have h4 := hX₄ u ((le_max_right 2 X₄).trans hu_T₄)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h4
      have habs : |J u| ≤ C₄ * (u ^ (k + 3 / 2 : ℝ) + u) +
          (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) := by
        rw [hJ_eq]
        refine (abs_add_le _ _).trans (add_le_add h4 ?_)
        rw [abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)))]
      have hC_init_nn : 0 ≤ C_init := by
        dsimp only [C_init]; rw [intervalIntegral.integral_of_le (le_max_left 2 X₄)]
        exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
      have hC₄_le : C₄ ≤ max C₄ 0 := le_max_left C₄ 0
      have hmax_nn : 0 ≤ max C₄ 0 := le_max_right C₄ 0
      have hterm1 : C₄ * (u ^ (k + 3 / 2 : ℝ) + u) ≤ (2 * max C₄ 0) * u ^ (k + 3 / 2 : ℝ) := by
        calc C₄ * (u ^ (k + 3 / 2 : ℝ) + u)
            ≤ max C₄ 0 * (u ^ (k + 3 / 2 : ℝ) + u) :=
              mul_le_mul_of_nonneg_right hC₄_le (by positivity)
          _ ≤ max C₄ 0 * (2 * u ^ (k + 3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) hmax_nn
          _ = (2 * max C₄ 0) * u ^ (k + 3 / 2 : ℝ) := by ring
      have hconst_nn : 0 ≤ (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) := by positivity
      calc |J u| ≤ C₄ * (u ^ (k + 3 / 2 : ℝ) + u) + (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) := habs
        _ ≤ (2 * max C₄ 0) * u ^ (k + 3 / 2 : ℝ) +
              ((2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2))) * u ^ (k + 3 / 2 : ℝ) +
              C_init * u ^ (k + 3 / 2 : ℝ) := by
            have h2 : (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) ≤
                ((2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2))) * u ^ (k + 3 / 2 : ℝ) := by
              simpa using mul_le_mul_of_nonneg_left h1_le hconst_nn
            have h3 : 0 ≤ C_init * u ^ (k + 3 / 2 : ℝ) := mul_nonneg hC_init_nn (by positivity)
            linarith
        _ = M₄ * u ^ (k + 3 / 2 : ℝ) := by dsimp only [M₄]; ring
    · have hint_psi_T₄ : IntervalIntegrable (psiPow k) volume 2 T₄ :=
        (psiPow_mono_right k).intervalIntegrable
      have hint_pow_T₄ : IntervalIntegrable (fun s : ℝ ↦ s ^ (k + 1) / (k + 1)) volume 2 T₄ :=
        ContinuousOn.intervalIntegrable fun s hs ↦ by
          rw [Set.uIcc_of_le (le_max_left 2 X₄)] at hs
          exact ((Real.continuousAt_rpow_const s (k + 1)
            (Or.inl (by linarith [hs.1]))).div_const _).continuousWithinAt
      have hint_abs : IntervalIntegrable (fun u : ℝ ↦ |D u|) volume 2 T₄ := by
        simpa only [Real.norm_eq_abs] using (hint_psi_T₄.sub hint_pow_T₄).norm
      have hJ_le_init : |J u| ≤ C_init :=
        (intervalIntegral.abs_integral_le_integral_abs hu).trans
          (intervalIntegral.integral_mono_interval le_rfl hu hu_lt_T₄.le
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint_abs)
      have hM_nn : 0 ≤ M₄ := by
        have : 0 ≤ C_init := (abs_nonneg _).trans hJ_le_init
        dsimp only [M₄]; positivity
      have : C_init ≤ M₄ := by dsimp only [M₄]; linarith [le_max_right C₄ 0,
        show 0 ≤ (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) by positivity]
      nlinarith
  have hM₄_nn : 0 ≤ M₄ := by
    have := (abs_nonneg (J 2)).trans (hJ_bd 2 le_rfl)
    nlinarith [show 0 < (2 : ℝ) ^ (k + 3 / 2 : ℝ) by positivity]
  have hpow_int_o :
      (fun t : ℝ ↦ ∫ u in (2 : ℝ)..t, u ^ (k - 1 / 2 : ℝ) * Real.log u ^ (-2 : ℝ)) =o[atTop]
      fun t : ℝ ↦ t ^ (k + 1 / 2 : ℝ) / Real.log t := by
    have h1 := isBigO_integral_rpow_mul_log_rpow_sub (-2) (by linarith : -1 < k - 1 / 2)
    have hdom : (fun t : ℝ ↦ t ^ (k + 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) =o[atTop]
        fun t : ℝ ↦ t ^ (k + 1 / 2 : ℝ) / Real.log t := by
      rw [isLittleO_iff]
      intro c hc
      obtain ⟨T, hT⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop (1 / c))
      filter_upwards [eventually_ge_atTop (max (Real.exp 1) T)] with t ht
      have ht_e : Real.exp 1 ≤ t := (le_max_left _ _).trans ht
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht_e
      have hlogt1 : 1 ≤ Real.log t :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) ht_e)
      have hlogt : 0 < Real.log t := by linarith
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogt.le,
        Real.rpow_natCast, sq, ← div_eq_mul_inv, ← div_div]
      have h1' : 1 ≤ Real.log t * c := (div_le_iff₀ hc).mp (hT t ((le_max_right _ _).trans ht))
      calc (t ^ (k + 1 / 2 : ℝ) / Real.log t) / Real.log t
          = (1 * (t ^ (k + 1 / 2 : ℝ) / Real.log t)) / Real.log t := by ring
        _ ≤ ((Real.log t * c) * (t ^ (k + 1 / 2 : ℝ) / Real.log t)) / Real.log t :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1' (by positivity)) hlogt.le
        _ = c * (t ^ (k + 1 / 2 : ℝ) / Real.log t) := by
            rw [mul_comm (Real.log t) c, mul_assoc, mul_div_assoc,
              mul_div_cancel_left₀ _ hlogt.ne']
    have hrem : (fun t : ℝ ↦ t ^ (k - 1 / 2 + 1) * Real.log t ^ (-2 - 1 : ℝ)) =o[atTop]
        fun t : ℝ ↦ t ^ (k + 1 / 2 : ℝ) / Real.log t := by
      refine (IsBigO.of_bound 1 ?_).trans_isLittleO hdom
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
      have hlogt1 : 1 ≤ Real.log t :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) ht)
      have hlogt_pos : 0 < Real.log t := by linarith
      have hk_eq : k - 1 / 2 + 1 = k + 1 / 2 := by ring
      have he_eq : (-2 - 1 : ℝ) = -3 := by norm_num
      rw [hk_eq, he_eq, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), one_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hlogt1 (by norm_num))
        (Real.rpow_nonneg (by positivity) _)
    exact ((h1.trans_isLittleO hrem).add (hdom.const_mul_left (1 / (k - 1 / 2 + 1)))).congr'
      (.of_forall fun x ↦ by
        have hk_eq : x ^ (k - 1 / 2 + 1) = x ^ (k + 1 / 2) := by congr 1; ring
        simp only [hk_eq]; ring)
      EventuallyEq.rfl
  have hI_abel_o : (fun t : ℝ ↦ ∫ u in (2 : ℝ)..t, D u / (u * Real.log u ^ 2)) =o[atTop]
      fun t : ℝ ↦ t ^ (k + 1 / 2 : ℝ) / Real.log t := by
    have hJ_term : (fun t : ℝ ↦ J t / (t * Real.log t ^ 2)) =o[atTop]
        fun t : ℝ ↦ t ^ (k + 1 / 2 : ℝ) / Real.log t := by
      rw [isLittleO_iff]
      intro c hc
      obtain ⟨T, hT⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop (M₄ / c))
      filter_upwards [eventually_ge_atTop (max 2 T)] with t ht
      have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
      have ht_pos : 0 < t := by linarith
      have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t * Real.log t ^ 2),
        Real.norm_of_nonneg (by positivity), ← mul_div_assoc, sq, ← div_div, ← div_div,
        div_le_iff₀ hlogt]
      have h1' : M₄ ≤ Real.log t * c := (div_le_iff₀ hc).mp (hT t ((le_max_right _ _).trans ht))
      have hp : t ^ (k + 3 / 2 : ℝ) = t ^ (k + 1 / 2 : ℝ) * t := by
        rw [show k + 3 / 2 = (k + 1 / 2) + 1 by ring, Real.rpow_add_one ht_pos.ne']
      calc |J t| / t / Real.log t
          ≤ (M₄ * t ^ (k + 3 / 2 : ℝ)) / t / Real.log t :=
            div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right (hJ_bd t ht2) ht_pos.le) hlogt.le
        _ = (M₄ * t ^ (k + 1 / 2 : ℝ)) / Real.log t := by rw [hp]; field_simp [ht_pos.ne']
        _ ≤ ((Real.log t * c) * t ^ (k + 1 / 2 : ℝ)) / Real.log t := by gcongr
        _ = c * t ^ (k + 1 / 2 : ℝ) / Real.log t * Real.log t := by
            field_simp [hlogt.ne']
    have hsec_term : (fun t : ℝ ↦
        ∫ u in (2 : ℝ)..t, J u * (1 + 2 / Real.log u) / (u ^ 2 * Real.log u ^ 2)) =o[atTop]
        fun t : ℝ ↦ t ^ (k + 1 / 2 : ℝ) / Real.log t := by
      refine IsBigO.trans_isLittleO ?_ (hpow_int_o.const_mul_left (5 * M₄))
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hint_nn : 0 ≤ ∫ u in (2 : ℝ)..t, u ^ (k - 1 / 2 : ℝ) * Real.log u ^ (-2 : ℝ) :=
        intervalIntegral.integral_nonneg ht fun u hu ↦ by
          have hu_pos : 0 < u := by linarith [hu.1]
          have hlogu : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
          positivity
      have hint_D_2t : IntervalIntegrable D volume 2 t :=
        (psiPow_mono_right k).intervalIntegrable.sub
          (ContinuousOn.intervalIntegrable fun u hu ↦ by
            rw [Set.uIcc_of_le ht] at hu
            exact ((Real.continuousAt_rpow_const u (k + 1)
              (Or.inl (by linarith [hu.1]))).div_const _).continuousWithinAt)
      have hJ_cont : ContinuousOn J (Set.uIcc 2 t) :=
        intervalIntegral.continuousOn_primitive_interval
          (by rw [Set.uIcc_of_le ht]; exact hint_D_2t.1.congr_set_ae Ioc_ae_eq_Icc.symm)
      have hi_lhs : IntervalIntegrable
          (fun u : ℝ ↦ J u * (1 + 2 / Real.log u) / (u ^ 2 * Real.log u ^ 2)) volume 2 t :=
        ContinuousOn.intervalIntegrable fun u hu ↦ by
          have hu' : u ∈ Set.Icc (2 : ℝ) t := by rwa [Set.uIcc_of_le ht] at hu
          have hu_pos : 0 < u := by linarith [hu'.1]
          have hlogu_ne : Real.log u ≠ 0 := (Real.log_pos (by linarith [hu'.1])).ne'
          have hden_ne : u ^ 2 * Real.log u ^ 2 ≠ 0 := by positivity
          exact ((hJ_cont u hu).mul (continuousWithinAt_const.add
            (continuousWithinAt_const.div (Real.continuousAt_log hu_pos.ne').continuousWithinAt
              hlogu_ne))).div
            ((continuousWithinAt_id.pow 2).mul
              ((Real.continuousAt_log hu_pos.ne').continuousWithinAt.pow 2)) hden_ne
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (by positivity) hint_nn),
        one_mul, ← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.abs_integral_le_integral_abs ht).trans
        (intervalIntegral.integral_mono_on ht hi_lhs.norm
          (ContinuousOn.intervalIntegrable fun u hu ↦ by
            rw [Set.uIcc_of_le ht] at hu
            have hu_pos : 0 < u := by linarith [hu.1]
            have hlogu : Real.log u ≠ 0 := (Real.log_pos (by linarith [hu.1])).ne'
            exact continuousWithinAt_const.mul
              (((Real.continuousAt_rpow_const u (k - 1 / 2) (Or.inl hu_pos.ne')).mul
                ((Real.continuousAt_rpow_const (Real.log u) (-2) (Or.inl hlogu)).comp
                  (Real.continuousAt_log hu_pos.ne'))).continuousWithinAt))
          fun u hu ↦ ?_)
      have hu_pos : 0 < u := by linarith [hu.1]
      have hlogu : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
      have hlogu_ge : (1 / 2 : ℝ) ≤ Real.log u := by
        have := Real.log_two_gt_d9; linarith [Real.log_le_log two_pos hu.1]
      have h12 : 1 + 2 / Real.log u ≤ 5 := by
        have : 2 / Real.log u ≤ 4 := by rw [div_le_iff₀ hlogu]; linarith
        linarith
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 1 + 2 / Real.log u),
        abs_of_pos (by positivity : 0 < u ^ 2 * Real.log u ^ 2)]
      have hp : u ^ (k + 3 / 2 : ℝ) / u ^ 2 = u ^ (k - 1 / 2 : ℝ) := by
        rw [← Real.rpow_two u, ← Real.rpow_sub hu_pos]; congr 1; ring
      calc |J u| * (1 + 2 / Real.log u) / (u ^ 2 * Real.log u ^ 2)
          ≤ (M₄ * u ^ (k + 3 / 2 : ℝ)) * 5 / (u ^ 2 * Real.log u ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul (hJ_bd u hu.1) h12 (by positivity) (by positivity)) (by positivity)
        _ = 5 * M₄ * ((u ^ (k + 3 / 2 : ℝ) / u ^ 2) * (Real.log u ^ 2)⁻¹) := by ring
        _ = 5 * M₄ * (u ^ (k - 1 / 2 : ℝ) * Real.log u ^ (-2 : ℝ)) := by
            rw [hp, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogu.le,
              Real.rpow_natCast]
    refine (hJ_term.add hsec_term).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    have hD_bd : ∀ u ∈ Set.Icc (2 : ℝ) t, |D u| ≤ psiPow k t + t ^ (k + 1) / (k + 1) :=
      fun u hu ↦ (abs_sub _ _).trans (add_le_add
        (by rw [abs_of_nonneg (psiPow_nonneg _ _)]; exact psiPow_mono_right k hu.2)
        (by rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _) hk1.le)]
            exact div_le_div_of_nonneg_right
              (Real.rpow_le_rpow (by linarith [hu.1]) hu.2 hk1.le) hk1.le))
    exact (integral_div_mul_log_sq_eq_ibp hd_meas ht hD_bd).symm
  let C_li : ℝ := (2 : ℝ) ^ (k + 1) / ((k + 1) * Real.log 2) -
    TauCeti.Real.logIntegral ((2 : ℝ) ^ (k + 1))
  have hconst_o : (fun _ : ℝ ↦ C_li) =o[atTop] fun t : ℝ ↦ t ^ (k + 1 / 2 : ℝ) / Real.log t := by
    rw [isLittleO_iff]
    intro c hc
    have hlog_o := isLittleO_log_rpow_rpow_atTop 1 (by linarith : 0 < k + 1 / 2)
    filter_upwards [hlog_o.bound (show 0 < c / (|C_li| + 1) by positivity),
      eventually_ge_atTop (2 : ℝ)] with t ht ht2
    have ht_pos : 0 < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    rw [Real.rpow_one, Real.norm_of_nonneg hlogt.le, Real.norm_of_nonneg (by positivity)] at ht
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_div_assoc', le_div_iff₀ hlogt]
    calc |C_li| * Real.log t ≤ (|C_li| + 1) * Real.log t := by nlinarith [hlogt]
      _ ≤ (|C_li| + 1) * ((c / (|C_li| + 1)) * t ^ (k + 1 / 2 : ℝ)) := by gcongr
      _ = c * t ^ (k + 1 / 2 : ℝ) := by field_simp [(by positivity : |C_li| + 1 ≠ 0)]
  have hE_o : (fun t : ℝ ↦
      -((Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ) - TauCeti.Real.logIntegral (t ^ (k + 1)))) =o[atTop]
      fun t : ℝ ↦ t ^ (k + 1 / 2 : ℝ) / Real.log t := by
    have hcomp := (schoenfeld_primeCounting_sub_logIntegral hRH).neg_left.comp_tendsto
      (tendsto_rpow_atTop hk1)
    have hlog_o := isLittleO_log_rpow_rpow_atTop 2 (by linarith : 0 < k / 2)
    refine hcomp.trans_isLittleO ?_
    rw [isLittleO_iff] at hlog_o ⊢
    intro c hc
    filter_upwards [hlog_o (show 0 < c / (k + 1) by positivity),
      eventually_ge_atTop (2 : ℝ)] with t ht ht2
    have ht_pos : 0 < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)] at ht
    dsimp only [Function.comp_def]
    have hpow : (t ^ (k + 1)) ^ (1 / 2 : ℝ) = t ^ ((k + 1) / 2) := by
      rw [← Real.rpow_mul ht_pos.le]; congr 1; ring
    have hlog_pow : Real.log (t ^ (k + 1)) = (k + 1) * Real.log t := Real.log_rpow ht_pos _
    rw [hpow, hlog_pow, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      mul_div_assoc', le_div_iff₀ hlogt]
    have hpow2 : t ^ (k + 1 / 2 : ℝ) = t ^ ((k + 1) / 2) * t ^ (k / 2) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    calc t ^ ((k + 1) / 2) * ((k + 1) * Real.log t) * Real.log t
        = (k + 1) * t ^ ((k + 1) / 2) * (Real.log t ^ 2) := by ring
      _ ≤ (k + 1) * t ^ ((k + 1) / 2) * ((c / (k + 1)) * t ^ (k / 2)) := by gcongr
      _ = c * t ^ (k + 1 / 2 : ℝ) := by rw [hpow2]; field_simp [hk1.ne']
  have h1 := (primePowerCountingPow_sub_piPow_asymptotic hk0).neg_left
  refine ((h1.add hI_abel_o).add (hconst_o.add hE_o)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  have ht_pos : 0 < t := by linarith
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hli_ftc : (1 / (k + 1)) * (∫ u in (2 : ℝ)..t, u ^ k / Real.log u ^ 2) +
      t ^ (k + 1) / ((k + 1) * Real.log t) - TauCeti.Real.logIntegral (t ^ (k + 1)) = C_li := by
    let Φ : ℝ → ℝ := fun s ↦ s ^ (k + 1) / ((k + 1) * Real.log s) -
      TauCeti.Real.logIntegral (s ^ (k + 1))
    have hd : ∀ u ∈ Set.uIcc (2 : ℝ) t,
        HasDerivAt Φ (-(u ^ k / ((k + 1) * Real.log u ^ 2))) u := fun u hu ↦ by
      rw [Set.uIcc_of_le ht] at hu
      have hu_pos : 0 < u := by linarith [hu.1]
      have hlogu : Real.log u ≠ 0 := (Real.log_pos (by linarith [hu.1])).ne'
      have hpow_gt1 : 1 < u ^ (k + 1) := Real.one_lt_rpow (by linarith [hu.1]) hk1
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) / ((k + 1) * Real.log s))
          (u ^ k / Real.log u - u ^ k / ((k + 1) * Real.log u ^ 2)) u := by
        have hnum := Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne') (p := k + 1)
        have hden := (Real.hasDerivAt_log hu_pos.ne').const_mul (k + 1)
        refine (hnum.div hden (mul_ne_zero hk1.ne' hlogu)).congr_deriv ?_
        rw [show (k + 1) - 1 = k by ring]
        have hu_eq : u ^ (k + 1) = u ^ k * u := Real.rpow_add_one hu_pos.ne' k
        rw [hu_eq]; field_simp [hk1.ne', hlogu, hu_pos.ne']
      have hd2 : HasDerivAt (fun s : ℝ ↦ TauCeti.Real.logIntegral (s ^ (k + 1)))
          (u ^ k / Real.log u) u := by
        have hcomp := (hasDerivAt_logIntegral_self hpow_gt1).comp u
          (Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne') (p := k + 1))
        refine hcomp.congr_deriv ?_
        rw [Real.log_rpow hu_pos, show (k + 1) - 1 = k by ring]; field_simp [hk1.ne', hlogu]
      refine (hd1.sub hd2).congr_deriv ?_; ring
    have hi : IntervalIntegrable (fun u : ℝ ↦ -(u ^ k / ((k + 1) * Real.log u ^ 2))) volume 2 t :=
      (ContinuousOn.intervalIntegrable fun u hu ↦ by
        rw [Set.uIcc_of_le ht] at hu
        have hu_pos : 0 < u := by linarith [hu.1]
        have hlogu : Real.log u ≠ 0 := (Real.log_pos (by linarith [hu.1])).ne'
        exact ((Real.continuousAt_rpow_const u k (Or.inl hu_pos.ne')).div
          (continuousAt_const.mul ((Real.continuousAt_log hu_pos.ne').pow 2))
          (mul_ne_zero hk1.ne' (pow_ne_zero 2 hlogu))).neg.continuousWithinAt)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    have hint_div : (∫ u in (2 : ℝ)..t, -(u ^ k / ((k + 1) * Real.log u ^ 2))) =
        -((1 / (k + 1)) * ∫ u in (2 : ℝ)..t, u ^ k / Real.log u ^ 2) := by
      rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le ht] at hu
      have hlogu : Real.log u ≠ 0 := (Real.log_pos (by linarith [hu.1])).ne'
      field_simp [hk1.ne', hlogu]
    rw [hint_div] at hftc; dsimp only [Φ, C_li] at hftc ⊢; linarith
  rw [primePowerCountingPow_eq_abel_psiPow hk_ne ht]
  have hden_eq : t ^ (k + 1) / ((k + 1) * Real.log t) = t ^ (k + 1) / (k + 1) / Real.log t := by
    rw [div_div, mul_comm]
  dsimp only [D]; rw [← hli_ftc, sub_div]; linarith [hden_eq]

/-- **Forward direction `(1) → (2)` of Theorem 3** (`main.tex:70–80, 304–348`): assuming the
Riemann Hypothesis and $0 < k \le 2.327$, we have
$$\int_1^x \left(\pi_k(t) - \pi(\lfloor t^{k+1}\rfloor_+)\right)\,dt < 0$$
for all sufficiently large $x$. -/
theorem theorem3_forward_of_rh (hRH : RiemannHypothesis) {k : ℝ}
    (hk0 : 0 < k) (hkle : k ≤ 2327 / 1000) :
    ∀ᶠ x in atTop,
      (∫ t in (1 : ℝ)..x, (piPow k t - (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ))) < 0 := by
  have hk1 : 0 < k + 1 := by linarith
  have h2k1 : 0 < 2 * k + 1 := by linarith
  have hk32 : 0 < k + 3 / 2 := by linarith
  let D : ℝ → ℝ := fun t ↦ psiPow k t - t ^ (k + 1) / (k + 1)
  let g_main : ℝ → ℝ := fun x ↦ x ^ (k + 3 / 2 : ℝ) / ((k + 3 / 2) * Real.log x)
  have hd_meas : Measurable D :=
    (measurable_psiPow k).sub ((measurable_id.pow_const (k + 1)).div_const (k + 1))
  have hpi_diff_o := piPow_sub_primeCounting_isLittleO hRH hk0
  have hmain_int : (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) =
      (fun x : ℝ ↦ g_main x +
        ((∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) * Real.log t ^ (-1 : ℝ)) -
          (1 / (k + 3 / 2)) * x ^ (k + 3 / 2 : ℝ) * Real.log x ^ (-1 : ℝ))) := by
    ext x; dsimp only [g_main]; by_cases hx2 : 2 ≤ x
    · have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
      have hint_eq : (∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) =
          ∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) * Real.log t ^ (-1 : ℝ) :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [Real.rpow_neg_one, div_eq_mul_inv]
      have hterm_eq : (1 / (k + 3 / 2)) * x ^ (k + 3 / 2 : ℝ) * Real.log x ^ (-1 : ℝ) =
          x ^ (k + 3 / 2 : ℝ) / ((k + 3 / 2) * Real.log x) := by
        rw [Real.rpow_neg_one]; field_simp [hk32.ne', hlogx.ne']
      rw [hint_eq, hterm_eq]; ring
    · push Not at hx2
      have hint_eq : (∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) =
          ∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) * Real.log t ^ (-1 : ℝ) :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [Real.rpow_neg_one, div_eq_mul_inv]
      have hterm_eq : (1 / (k + 3 / 2)) * x ^ (k + 3 / 2 : ℝ) * Real.log x ^ (-1 : ℝ) =
          x ^ (k + 3 / 2 : ℝ) / ((k + 3 / 2) * Real.log x) := by
        rw [Real.rpow_neg_one,
          show x ^ (k + 3 / 2 : ℝ) / ((k + 3 / 2) * Real.log x) =
            x ^ (k + 3 / 2 : ℝ) * (k + 3 / 2)⁻¹ * (Real.log x)⁻¹ by
            rw [div_eq_mul_inv, mul_inv, mul_assoc]]
        ring
      rw [hint_eq, hterm_eq]; ring
  have hmain_int_o : (fun x : ℝ ↦
      (∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) - g_main x) =o[atTop] g_main := by
    have h1 := isBigO_integral_rpow_mul_log_rpow_sub (-1) (by linarith : -1 < k + 1 / 2)
    have hdom : (fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) * Real.log x ^ (-2 : ℝ)) =o[atTop] g_main := by
      rw [isLittleO_iff]
      intro c hc
      obtain ⟨T, hT⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop
        ((k + 3 / 2) / c))
      filter_upwards [eventually_ge_atTop (max 2 T)] with x hx
      have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
      have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
      dsimp only [g_main]
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogx.le,
        Real.rpow_natCast, sq, ← div_eq_mul_inv, ← div_div, div_le_iff₀ hlogx]
      have h1' : k + 3 / 2 ≤ Real.log x * c :=
        (div_le_iff₀ hc).mp (hT x ((le_max_right _ _).trans hx))
      have hratio : 1 ≤ Real.log x * c / (k + 3 / 2) := (le_div_iff₀ hk32).mpr (by linarith)
      calc x ^ (k + 3 / 2 : ℝ) / Real.log x
          ≤ ((Real.log x * c / (k + 3 / 2)) * x ^ (k + 3 / 2 : ℝ)) / Real.log x := by
            gcongr; nlinarith [show 0 ≤ x ^ (k + 3 / 2 : ℝ) by positivity]
        _ = (c * (x ^ (k + 3 / 2 : ℝ) / ((k + 3 / 2) * Real.log x))) * Real.log x := by
            field_simp [hk32.ne', hlogx.ne']
    have h1' : (fun x : ℝ ↦
        (∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) * Real.log t ^ (-1 : ℝ)) -
          (1 / (k + 3 / 2)) * x ^ (k + 3 / 2 : ℝ) * Real.log x ^ (-1 : ℝ)) =O[atTop]
        fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) * Real.log x ^ (-2 : ℝ) := by
      have hk_eq : k + 1 / 2 + 1 = k + 3 / 2 := by ring
      have he_eq : (-1 : ℝ) - 1 = -2 := by ring
      refine h1.congr' ?_ ?_
      · filter_upwards with x; simp only [hk_eq]; ring
      · filter_upwards with x; simp only [hk_eq, he_eq]
    refine (h1'.trans_isLittleO hdom).congr' ?_ EventuallyEq.rfl
    filter_upwards with x
    rw [congrFun hmain_int x]; ring
  have hthresh : (4621 / 100000 : ℝ) * (k + 3 / 2) - 1 / (2 * k + 1) < 0 := by
    rw [sub_lt_zero, lt_div_iff₀ h2k1]
    nlinarith
  let η : ℝ := (1 / (2 * k + 1) - (4621 / 100000 : ℝ) * (k + 3 / 2)) / (k + 5)
  have hη : 0 < η := by dsimp only [η]; exact div_pos (by linarith) (by linarith)
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (hpi_diff_o.bound hη)
  let T₂ : ℝ := max 2 T₁
  let f_pi : ℝ → ℝ := fun t ↦ piPow k t - (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ)
  let C_head : ℝ := |∫ t in (1 : ℝ)..T₂, f_pi t| +
    |∫ t in (2 : ℝ)..T₂, D t / Real.log t| +
    (1 / (2 * k + 1)) * |∫ t in (2 : ℝ)..T₂, t ^ (k + 1 / 2 : ℝ) / Real.log t| +
    η * |∫ t in (2 : ℝ)..T₂, t ^ (k + 1 / 2 : ℝ) / Real.log t|
  have hC_head_nn : 0 ≤ C_head := by dsimp only [C_head]; positivity
  have hhead_o : (fun _ : ℝ ↦ C_head) =o[atTop] g_main := by
    rw [isLittleO_iff]
    intro c hc
    have hlog_o := isLittleO_log_rpow_rpow_atTop 1 hk32
    filter_upwards [hlog_o.bound (show 0 < c / ((C_head + 1) * (k + 3 / 2)) by positivity),
      eventually_ge_atTop (2 : ℝ)] with x hx hx2
    have hx_pos : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    dsimp only [g_main]
    rw [Real.rpow_one, Real.norm_of_nonneg hlogx.le, Real.norm_of_nonneg (by positivity)] at hx
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_of_nonneg hC_head_nn,
      mul_div_assoc', le_div_iff₀ (mul_pos hk32 hlogx)]
    calc C_head * ((k + 3 / 2) * Real.log x)
        ≤ (C_head + 1) * (k + 3 / 2) * Real.log x := by nlinarith [hlogx]
      _ ≤ (C_head + 1) * (k + 3 / 2) *
            ((c / ((C_head + 1) * (k + 3 / 2))) * x ^ (k + 3 / 2 : ℝ)) := by gcongr
      _ = c * x ^ (k + 3 / 2 : ℝ) := by
          have hne : (C_head + 1) * (k + 3 / 2) ≠ 0 := by positivity
          field_simp [hne]
  filter_upwards [eventually_ge_atTop T₂,
    lemma7_integral_psiPow_sub_div_log hRH hk0,
    hmain_int_o.bound hη, hhead_o.bound hη] with x hx hlem7 hmint hhead
  have hx2 : 2 ≤ x := (le_max_left 2 T₁).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hg_pos : 0 < g_main x := by dsimp only [g_main]; positivity
  have hf_meas : Measurable f_pi :=
    (piPow_mono_right k).measurable.sub
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        ((Nat.monotone_primeCounting.comp Nat.floor_mono).measurable.comp
          (measurable_id.pow_const (k + 1))))
  have hint_f : IntervalIntegrable f_pi volume 1 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    refine (integrableOn_const (C := piPow k x + (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (hs := measure_Icc_lt_top.ne)).mono' hf_meas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards with t ht
    rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (piPow_nonneg _ _)]; exact piPow_mono_right k ht.2
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.monotone_primeCounting
        (Nat.floor_mono (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 hk1.le))
  have hint_D : IntervalIntegrable (fun t : ℝ ↦ D t / Real.log t) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx2]
    refine (integrableOn_const (C := (psiPow k x + x ^ (k + 1) / (k + 1)) / Real.log 2)
      (hs := measure_Icc_lt_top.ne)).mono'
      ((hd_meas.div Real.measurable_log).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards with t ht
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht.1
    have hnum_nn : 0 ≤ psiPow k x + x ^ (k + 1) / (k + 1) :=
      add_nonneg (psiPow_nonneg _ _) (div_nonneg (Real.rpow_nonneg hx_pos.le _) hk1.le)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hlog2 hlogt)]
    refine div_le_div₀ hnum_nn ((abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (psiPow_nonneg _ _)]; exact psiPow_mono_right k ht.2)
      (by rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) hk1.le)]
          exact div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 hk1.le) hk1.le)))
      hlog2 hlogt
  have hint_m : IntervalIntegrable (fun t : ℝ ↦ t ^ (k + 1 / 2 : ℝ) / Real.log t) volume 2 x :=
    ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [Set.uIcc_of_le hx2] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ((Real.continuousAt_rpow_const t (k + 1 / 2) (Or.inl ht_pos.ne')).div
        (Real.continuousAt_log ht_pos.ne') hlogt).continuousWithinAt
  have hmem_T₂_1x : T₂ ∈ Set.uIcc (1 : ℝ) x := by
    rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [le_max_left 2 T₁], hx⟩
  have hmem_T₂_2x : T₂ ∈ Set.uIcc (2 : ℝ) x := by
    rw [Set.uIcc_of_le hx2]; exact ⟨le_max_left 2 T₁, hx⟩
  have hsplit_1x : (∫ t in (1 : ℝ)..x, f_pi t) =
      (∫ t in (1 : ℝ)..T₂, f_pi t) + ∫ t in T₂..x, f_pi t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_f.mono_set (Set.uIcc_subset_uIcc_left hmem_T₂_1x))
      (hint_f.mono_set (Set.uIcc_subset_uIcc_right hmem_T₂_1x))).symm
  have htail_le : (∫ t in T₂..x, f_pi t) ≤
      (∫ t in T₂..x, D t / Real.log t) -
        (1 / (2 * k + 1)) * (∫ t in T₂..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) +
        η * (∫ t in T₂..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) := by
    have hpt : ∀ t ∈ Set.Icc T₂ x,
        f_pi t ≤ D t / Real.log t - t ^ (k + 1 / 2 : ℝ) / ((2 * k + 1) * Real.log t) +
          η * (t ^ (k + 1 / 2 : ℝ) / Real.log t) := by
      intro t ht
      have ht_T₁ : T₁ ≤ t := (le_max_right 2 T₁).trans ht.1
      have ht_pos : 0 < t := by linarith [le_max_left 2 T₁, ht.1]
      have hlogt : 0 < Real.log t := Real.log_pos (by linarith [le_max_left 2 T₁, ht.1])
      have hbd := hT₁ t ht_T₁
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hbd
      have h1 := (abs_le.mp hbd).2
      dsimp only [f_pi]; linarith
    have hi2 := (hint_m.mono_set (Set.uIcc_subset_uIcc_right hmem_T₂_2x)).div_const (2 * k + 1)
    have hi3 := (hint_m.mono_set (Set.uIcc_subset_uIcc_right hmem_T₂_2x)).const_mul η
    have hi2' : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (k + 1 / 2 : ℝ) / ((2 * k + 1) * Real.log t)) volume T₂ x :=
      hi2.congr fun _ _ ↦ by rw [div_div, mul_comm]
    have hi_rhs : IntervalIntegrable
        (fun t : ℝ ↦ D t / Real.log t - t ^ (k + 1 / 2 : ℝ) / ((2 * k + 1) * Real.log t) +
          η * (t ^ (k + 1 / 2 : ℝ) / Real.log t)) volume T₂ x :=
      ((hint_D.mono_set (Set.uIcc_subset_uIcc_right hmem_T₂_2x)).sub hi2').add hi3
    have hmono := intervalIntegral.integral_mono_on hx
      (hint_f.mono_set (Set.uIcc_subset_uIcc_right hmem_T₂_1x)) hi_rhs hpt
    rw [intervalIntegral.integral_add
        ((hint_D.mono_set (Set.uIcc_subset_uIcc_right hmem_T₂_2x)).sub hi2') hi3,
      intervalIntegral.integral_sub
        (hint_D.mono_set (Set.uIcc_subset_uIcc_right hmem_T₂_2x)) hi2',
      intervalIntegral.integral_const_mul] at hmono
    have hdiv_eq : (∫ t in T₂..x, t ^ (k + 1 / 2 : ℝ) / ((2 * k + 1) * Real.log t)) =
        (1 / (2 * k + 1)) * ∫ t in T₂..x, t ^ (k + 1 / 2 : ℝ) / Real.log t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by rw [div_eq_mul_inv, mul_inv]; ring
    linarith
  have hsplit_D : (∫ t in (2 : ℝ)..x, D t / Real.log t) =
      (∫ t in (2 : ℝ)..T₂, D t / Real.log t) + ∫ t in T₂..x, D t / Real.log t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_D.mono_set (Set.uIcc_subset_uIcc_left hmem_T₂_2x))
      (hint_D.mono_set (Set.uIcc_subset_uIcc_right hmem_T₂_2x))).symm
  have hsplit_m : (∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) =
      (∫ t in (2 : ℝ)..T₂, t ^ (k + 1 / 2 : ℝ) / Real.log t) +
        ∫ t in T₂..x, t ^ (k + 1 / 2 : ℝ) / Real.log t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_m.mono_set (Set.uIcc_subset_uIcc_left hmem_T₂_2x))
      (hint_m.mono_set (Set.uIcc_subset_uIcc_right hmem_T₂_2x))).symm
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hg_pos.le] at hmint hhead
  have hD_hi : (∫ t in (2 : ℝ)..x, D t / Real.log t) ≤
      ((4621 / 100000 : ℝ) * (k + 3 / 2)) * g_main x := by
    have h1 := (abs_lt.mp hlem7).2.le
    dsimp only [g_main] at h1 ⊢
    calc (∫ t in (2 : ℝ)..x, D t / Real.log t)
        ≤ (4621 / 100000 : ℝ) * (x ^ (k + 3 / 2 : ℝ) / Real.log x) := h1
      _ = ((4621 / 100000 : ℝ) * (k + 3 / 2)) *
            (x ^ (k + 3 / 2 : ℝ) / ((k + 3 / 2) * Real.log x)) := by
          field_simp [hk32.ne', hlogx.ne']
  have hm_lo : (1 - η) * g_main x ≤ ∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) / Real.log t := by
    have h1 := (abs_le.mp hmint).1; linarith
  have hm_hi : ∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) / Real.log t ≤ (1 + η) * g_main x := by
    have h1 := (abs_le.mp hmint).2; linarith
  have hhead_le : C_head ≤ η * g_main x := (le_abs_self _).trans hhead
  have h1_abs := (abs_le.mp (le_rfl : |∫ t in (1 : ℝ)..T₂, f_pi t| ≤ _)).2
  have h2_abs := (abs_le.mp (le_rfl : |∫ t in (2 : ℝ)..T₂, D t / Real.log t| ≤ _)).1
  have h3_abs := (abs_le.mp (le_rfl : |∫ t in (2 : ℝ)..T₂, t ^ (k + 1 / 2 : ℝ) / Real.log t| ≤ _)).2
  have h4_abs := (abs_le.mp (le_rfl : |∫ t in (2 : ℝ)..T₂, t ^ (k + 1 / 2 : ℝ) / Real.log t| ≤ _)).1
  have htot_bound : (∫ t in (1 : ℝ)..x, f_pi t) ≤
      ((4621 / 100000 : ℝ) * (k + 3 / 2) - 1 / (2 * k + 1) +
        (1 / (2 * k + 1) + 2 + η) * η) * g_main x := by
    have h1_step : (∫ t in (1 : ℝ)..x, f_pi t) ≤
        (∫ t in (2 : ℝ)..x, D t / Real.log t) -
          (1 / (2 * k + 1)) * (∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) +
          η * (∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) + C_head := by
      rw [hsplit_1x, hsplit_D, hsplit_m]
      have h3_scaled : (1 / (2 * k + 1)) * (∫ t in (2 : ℝ)..T₂, t ^ (k + 1 / 2 : ℝ) / Real.log t) ≤
          (1 / (2 * k + 1)) * |∫ t in (2 : ℝ)..T₂, t ^ (k + 1 / 2 : ℝ) / Real.log t| :=
        mul_le_mul_of_nonneg_left h3_abs (by positivity)
      have h4_scaled : -(η * |∫ t in (2 : ℝ)..T₂, t ^ (k + 1 / 2 : ℝ) / Real.log t|) ≤
          η * (∫ t in (2 : ℝ)..T₂, t ^ (k + 1 / 2 : ℝ) / Real.log t) := by
        have := mul_le_mul_of_nonneg_left h4_abs hη.le
        linarith
      have h_lin :
          (∫ t in T₂..x, D t / Real.log t) -
            (1 / (2 * k + 1)) * ((∫ t in (2 : ℝ)..T₂, t ^ (k + 1 / 2 : ℝ) / Real.log t) +
              ∫ t in T₂..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) +
            η * ((∫ t in (2 : ℝ)..T₂, t ^ (k + 1 / 2 : ℝ) / Real.log t) +
              ∫ t in T₂..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) =
          (∫ t in T₂..x, D t / Real.log t) -
            (1 / (2 * k + 1)) * (∫ t in T₂..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) +
            η * (∫ t in T₂..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) -
            (1 / (2 * k + 1)) * (∫ t in (2 : ℝ)..T₂, t ^ (k + 1 / 2 : ℝ) / Real.log t) +
            η * (∫ t in (2 : ℝ)..T₂, t ^ (k + 1 / 2 : ℝ) / Real.log t) := by ring
      dsimp only [C_head]
      linarith [htail_le, h1_abs, h2_abs, h3_scaled, h4_scaled, h_lin]
    have h2_step : -(1 / (2 * k + 1)) * (∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) ≤
        -(1 / (2 * k + 1)) * ((1 - η) * g_main x) :=
      mul_le_mul_of_nonpos_left hm_lo (by linarith [show 0 < 1 / (2 * k + 1) by positivity])
    have h3_step : η * (∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) ≤
        η * ((1 + η) * g_main x) :=
      mul_le_mul_of_nonneg_left hm_hi hη.le
    calc (∫ t in (1 : ℝ)..x, f_pi t)
        ≤ (∫ t in (2 : ℝ)..x, D t / Real.log t) -
            (1 / (2 * k + 1)) * (∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) +
            η * (∫ t in (2 : ℝ)..x, t ^ (k + 1 / 2 : ℝ) / Real.log t) + C_head := h1_step
      _ ≤ ((4621 / 100000 : ℝ) * (k + 3 / 2)) * g_main x -
            (1 / (2 * k + 1)) * ((1 - η) * g_main x) +
            η * ((1 + η) * g_main x) + η * g_main x := by linarith
      _ = ((4621 / 100000 : ℝ) * (k + 3 / 2) - 1 / (2 * k + 1) +
            (1 / (2 * k + 1) + 2 + η) * η) * g_main x := by ring
  have hη_lt1 : η < 1 := by
    dsimp only [η]; rw [div_lt_one (by linarith)]
    have : 1 / (2 * k + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hpos_prod : 0 ≤ (4621 / 100000 : ℝ) * (k + 3 / 2) := by positivity
    linarith
  have h1_2k1 : 1 / (2 * k + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hcoeff_neg : (4621 / 100000 : ℝ) * (k + 3 / 2) - 1 / (2 * k + 1) +
      (1 / (2 * k + 1) + 2 + η) * η < 0 := by
    have hprod : (1 / (2 * k + 1) + 2 + η) * η ≤ 4 * η :=
      mul_le_mul_of_nonneg_right (by linarith) hη.le
    have h4η : 4 * η < 1 / (2 * k + 1) - (4621 / 100000 : ℝ) * (k + 3 / 2) := by
      have hA : 0 < 1 / (2 * k + 1) - (4621 / 100000 : ℝ) * (k + 3 / 2) := by linarith
      dsimp only [η]; rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      have h4k5 : (4 : ℝ) < k + 5 := by linarith
      have hm := mul_lt_mul_of_pos_right h4k5 hA
      linarith
    linarith
  exact htot_bound.trans_lt (mul_neg_of_neg_of_pos hcoeff_neg hg_pos)

/-- **Theorem 3** (`main.tex:70–80, 304–348`): for $0 < k \le 2.327$ (`2327 / 1000`), the Riemann
Hypothesis is equivalent to $\int_1^x (\pi_k(t) - \pi(\lfloor t^{k+1}\rfloor_+))\,dt < 0$ for all
sufficiently large $x$. -/
theorem theorem3_sign_equivalence {k : ℝ} (hk0 : 0 < k) (hkle : k ≤ 2327 / 1000) :
    RiemannHypothesis ↔
      ∀ᶠ x in atTop,
        (∫ t in (1 : ℝ)..x, (piPow k t - (Nat.primeCounting ⌊t ^ (k + 1)⌋₊ : ℝ))) < 0 :=
  ⟨fun hRH ↦ theorem3_forward_of_rh hRH hk0 hkle, theorem3_converse hk0⟩

end

end Papers.arxiv_2209_12845
