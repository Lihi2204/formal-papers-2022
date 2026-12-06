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
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_12845.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFiniteHeight
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Papers.arxiv_2209_12845.ExplicitFormula
import Papers.arxiv_2209_12845.ExplicitFormulaAsymptotics
import Papers.arxiv_2209_12845.LandauOscillation
import Papers.arxiv_2209_12845.LittlewoodAverage
import Papers.arxiv_2209_12845.PerronFormula
import Papers.arxiv_2209_12845.RiemannHypothesisReduction
import Papers.arxiv_2209_12845.SignEquivalence
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Source Discrepancy Counterexamples for `arXiv:2209.12845`

This module formalizes concrete counterexamples and threshold verifications for four statement
discrepancies in Lawrence C. Washington, *"Sums of Powers of Primes II"* (`arXiv:2209.12845`),
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 1 (`main.tex`, line 50)**: in the abstract (line 27)
   and first half of Theorem 1 (line 43), the negative-$k$ hypothesis is $-1 < k < 0$, whereas
   line 50 writes $k < 0$. When $k \le -1$, $\pi(\lfloor x^{k+1}\rfloor_+) = 0$ while
   $\pi_k(x) \ge 2^k > 0$ for all $x \ge 2$, refuting $\Omega_{\pm}$.
2. **Theorem 3 (`main.tex`, lines 71, 341–348)**: passing from
   Lemma 7 (`main.tex:310`, bound $0.04621\, x^{k+3/2}/\log x$) to line 341 inadvertently divided
   $0.04621$ by $k + 3/2$. The un-divided bound yields $0.04621(k + 3/2) - 1/(2k + 1) < 0$, which
   holds for $0 < k \le 2.327$ (`2327 / 1000`) rather than $0 < k \le 10.32$. Moreover, at
   $k = 5 \in (2.327, 10.32]$, simultaneous Diophantine approximation on the Riemann zeta zeros
   yields arbitrarily large $x$ with $\int_1^x (\pi_5(t) - \pi(\lfloor t^6\rfloor_+))\,dt > 0$,
   unconditionally refuting the forward claim of Theorem 3 at $k = 5$ and refuting the stated
   equivalence under RH.
3. **Lemma 2 (`main.tex`, lines 179–183)**: the Perron formula is
   stated for arbitrary $k \in \mathbb{R}$ and $c > k + 1$ without requiring $c > 0$. When
   $-1 < c < 0$ and $k + 1 < c$ (e.g. $k = -2$, $c = -1/2$, $x = 1$), shifting past the pole at
   $s = 0$ introduces the nonzero residue $x\,\zeta'(-k)/\zeta(-k)$.
4. **Lemma 6 (`main.tex`, lines 258–264)**: for $-1 < k < -1/2$,
   the $s = 0$ residue in the smoothed average contributes the constant $-(\zeta'/\zeta)(-k)$,
   which is $O(1)$ rather than $O(x^{k + 1/2})$ whenever $\mathrm{Re}((\zeta'/\zeta)(-k)) \ne 0$
   (for instance at $k = -3/4$, where $-(\zeta'/\zeta)(3/4) \le -8/3 < 0$).

## Main declarations

- `Papers.arxiv_2209_12845.piPow_sub_primeCounting_rpow_ge_two_rpow`:
  for all $k \le -1$ and $x \ge 2$, $2^k \le \pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+)$.
- `Papers.arxiv_2209_12845.not_isOmegaPlusMinus_of_le_neg_one`:
  refutation of the $\Omega_{\pm}$ statement in Theorem 1 for all $k \le -1$.
- `Papers.arxiv_2209_12845.counterexample_theorem1_rh_neg_one` and
  `Papers.arxiv_2209_12845.counterexample_theorem1_rh_neg_two`:
  explicit specializations at $k = -1 < 0$ and $k = -2 < 0$.
- `Papers.arxiv_2209_12845.erratum_theorem3_threshold`:
  polynomial threshold verification for $0.04621(k + 3/2) - 1/(2k + 1)$ at $k \le 2.327$,
  $k = 3$, and $k = 10.32$.
- `Papers.arxiv_2209_12845.not_eventually_integral_piPow_sub_five_of_rh`,
  `Papers.arxiv_2209_12845.not_theorem3_forward_five`, and
  `Papers.arxiv_2209_12845.counterexample_theorem3_five`:
  genuine disproof of Theorem 3 at $k = 5 \in (2.327, 10.32]$ (conditional sign refutation under RH,
  unconditional refutation of eventual negativity, and refutation of the stated RH equivalence).
- `Papers.arxiv_2209_12845.counterexample_lemma2_neg_two_half`:
  explicit counterexample to the unshifted Lemma 2 identity at $k = -2$, $c = -1/2$, $x = 1$.
- `Papers.arxiv_2209_12845.not_lemma6_bound_of_logDeriv_ne_zero`:
  refutation of the $O(x^{k + 1/2})$ remainder in Lemma 6 whenever $-1 < k < -1/2$ and
  $\mathrm{Re}((\zeta'/\zeta)(-k)) \ne 0$.
- `Papers.arxiv_2209_12845.re_neg_logDeriv_riemannZeta_three_quarters_le`:
  explicit Hadamard upper bound $\mathrm{Re}(-(\zeta'/\zeta)(3/4)) \le -8/3$.
- `Papers.arxiv_2209_12845.counterexample_lemma6_neg_three_quarters`:
  explicit counterexample to the $O(x^{k + 1/2})$ remainder in Lemma 6 at $k = -3/4$.

## Source correspondence

- `main.tex` (line 50, Theorem 1, second display):
  `not_isOmegaPlusMinus_of_le_neg_one`, `counterexample_theorem1_rh_neg_one`,
  `counterexample_theorem1_rh_neg_two`.
- `main.tex` (lines 71, 341–348, Theorem 3):
  `erratum_theorem3_threshold`, `not_eventually_integral_piPow_sub_five_of_rh`,
  `not_theorem3_forward_five`, `counterexample_theorem3_five`.
- `main.tex` (lines 179–183, `Lemma \ref{Lemma2}`):
  `counterexample_lemma2_neg_two_half`.
- `main.tex` (lines 258–264, `Lemma \ref{Lemma6}`):
  `not_lemma6_bound_of_logDeriv_ne_zero`, `re_neg_logDeriv_riemannZeta_three_quarters_le`,
  `counterexample_lemma6_neg_three_quarters`.
-/

open Asymptotics Filter MeasureTheory Real Topology
open scoped BigOperators

namespace Papers.arxiv_2209_12845

@[expose] public section

/-- For all $k \le -1$ and all $x \ge 2$, $x^{k+1} \le 1$ so $\pi(\lfloor x^{k+1}\rfloor_+) = 0$,
while $2 \le x$ contributes $2^k$ to $\pi_k(x)$; hence
$2^k \le \pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+)$. -/
theorem piPow_sub_primeCounting_rpow_ge_two_rpow {k x : ℝ} (hk : k ≤ -1) (hx : 2 ≤ x) :
    (2 : ℝ) ^ k ≤ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ) := by
  have hx1 : 1 ≤ x := by linarith
  have hk1 : k + 1 ≤ 0 := by linarith
  have hpow_le : x ^ (k + 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 hk1
  have hfl_le : ⌊x ^ (k + 1)⌋₊ ≤ 1 := Nat.floor_le_one_of_le_one hpow_le
  have hpi_zero : Nat.primeCounting ⌊x ^ (k + 1)⌋₊ = 0 := by
    have hmono : Nat.primeCounting ⌊x ^ (k + 1)⌋₊ ≤ Nat.primeCounting 1 :=
      Nat.monotone_primeCounting hfl_le
    rw [Nat.primeCounting_one] at hmono
    exact Nat.eq_zero_of_le_zero hmono
  have h2_mem : 2 ∈ Nat.primesLE ⌊x⌋₊ :=
    Nat.mem_primesLE.mpr ⟨Nat.le_floor hx, Nat.prime_two⟩
  have hpiPow_ge : (2 : ℝ) ^ k ≤ piPow k x := by
    rw [piPow_def]
    exact Finset.single_le_sum (fun p _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) k) h2_mem
  rw [hpi_zero, Nat.cast_zero, sub_zero]
  exact hpiPow_ge

/-- For every $k \le -1$, $\pi_k(x) - \pi(\lfloor x^{k+1}\rfloor_+)$ is strictly positive for all
$x \ge 2$, and therefore fails to be $\Omega_{\pm}(x^{(k+1)/2}\log\log\log x / \log x)$. -/
theorem not_isOmegaPlusMinus_of_le_neg_one {k : ℝ} (hk : k ≤ -1) :
    ¬ IsOmegaPlusMinus
      (fun x : ℝ ↦ piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ))
      (fun x : ℝ ↦ x ^ ((k + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x) := by
  rintro h
  obtain ⟨_, hneg⟩ := h.frequently_pos_and_neg
  obtain ⟨x, hx_lt, hx_ge2⟩ := (hneg.and_eventually (eventually_ge_atTop (2 : ℝ))).exists
  have hpos := (Real.rpow_pos_of_pos zero_lt_two k).trans_le
    (piPow_sub_primeCounting_rpow_ge_two_rpow hk hx_ge2)
  linarith

/-- Explicit counterexample at $k = -1 < 0$ to the $k < 0$ bound in Theorem 1 (`main.tex:50`). -/
theorem counterexample_theorem1_rh_neg_one :
    (-1 : ℝ) < 0 ∧
      ¬ IsOmegaPlusMinus
        (fun x : ℝ ↦ piPow (-1) x - (Nat.primeCounting ⌊x ^ ((-1 : ℝ) + 1)⌋₊ : ℝ))
        (fun x : ℝ ↦ x ^ (((-1 : ℝ) + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x) :=
  ⟨by norm_num, not_isOmegaPlusMinus_of_le_neg_one le_rfl⟩

/-- Explicit counterexample at $k = -2 < 0$ to the $k < 0$ bound in Theorem 1 (`main.tex:50`). -/
theorem counterexample_theorem1_rh_neg_two :
    (-2 : ℝ) < 0 ∧
      ¬ IsOmegaPlusMinus
        (fun x : ℝ ↦ piPow (-2) x - (Nat.primeCounting ⌊x ^ ((-2 : ℝ) + 1)⌋₊ : ℝ))
        (fun x : ℝ ↦ x ^ (((-2 : ℝ) + 1) / 2) * Real.log (Real.log (Real.log x)) / Real.log x) :=
  ⟨by norm_num, not_isOmegaPlusMinus_of_le_neg_one (by norm_num)⟩

/-- **Threshold discrepancy in Theorem 3 (`main.tex:71, 341–348`)**: Lemma 7 (`main.tex:310`)
bounds $|\int_2^x (\psi_k(t) - t^{k+1}/(k+1)) / \log t\,dt| < 0.04621\, x^{k+3/2}/\log x$,
which equals $0.04621(k + 3/2)\, x^{k+3/2}/((k + 3/2)\log x)$. Thus the Section 3 inequality
$0.04621(k + 3/2) - 1/(2k + 1) < 0$ holds for $0 < k \le 2.327$ (`2327 / 1000`), whereas at
$k = 10.32$ (`1032 / 100`) and $k = 3$ the leading coefficient $0.04621(k + 3/2) - 1/(2k + 1)$ is
strictly positive. -/
theorem erratum_theorem3_threshold :
    (∀ k : ℝ, 0 < k → k ≤ 2327 / 1000 →
      (4621 / 100000 : ℝ) * (k + 3 / 2) - 1 / (2 * k + 1) < 0) ∧
    (0 < (4621 / 100000 : ℝ) * ((1032 / 100 : ℝ) + 3 / 2) - 1 / (2 * (1032 / 100 : ℝ) + 1)) ∧
    (0 < (4621 / 100000 : ℝ) * ((3 : ℝ) + 3 / 2) - 1 / (2 * (3 : ℝ) + 1)) := by
  refine ⟨fun k hk0 hkle ↦ ?_, by norm_num, by norm_num⟩
  have h2k1 : 0 < 2 * k + 1 := by linarith
  rw [sub_lt_zero, lt_div_iff₀ h2k1]
  nlinarith

/-- Explicit counterexample at $k = -2$, $c = -1/2 > k + 1$, $x = 1 > 0$ to the unshifted
`Lemma \ref{Lemma2}` identity (`main.tex:179–183`) when the hypothesis $c > 0$ is omitted. -/
theorem counterexample_lemma2_neg_two_half :
    ¬ Tendsto (fun T : ℝ ↦
        -((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T,
            logDeriv riemannZeta
                (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - ((-2 : ℝ) : ℂ)) *
              ((1 : ℝ) : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I + 1) /
              ((((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
                (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I + 1)))
      atTop (𝓝 ((∫ t in (2 : ℝ)..(1 : ℝ), psiPow (-2) t : ℝ) : ℂ)) :=
  not_lemma2_perron_integral_psiPow_of_neg_one_lt_neg
    (k := -2) (c := -1 / 2) (x := 1) (by norm_num) (by norm_num) (by norm_num) one_pos

/-- **Refutation of the $O(x^{k + 1/2})$ remainder in `Lemma \ref{Lemma6}` (`main.tex:258–264`)
for $-1 < k < -1/2$**: whenever $\mathrm{Re}((\zeta'/\zeta)(-k)) \ne 0$, the constant $s = 0$
residue term $-(\zeta'/\zeta)(-k)$ cannot be absorbed into $O(x^{k + 1/2})$ as $x \to \infty$
because $x^{k + 1/2} \to 0$. -/
theorem not_lemma6_bound_of_logDeriv_ne_zero (hRH : RiemannHypothesis) {k : ℝ}
    (hk0 : -1 < k) (hk1 : k < -(1 / 2 : ℝ))
    (hlog_ne : (logDeriv riemannZeta ((-k : ℝ) : ℂ)).re ≠ 0) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ {x δ : ℝ}, 4 ≤ x → 1 / (2 * x) ≤ δ → δ ≤ 1 / 2 →
      |((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
            (psiPow k u - u ^ (k + 1) / (k + 1))) -
        (-2 * x ^ (k + 1 / 2 : ℝ) *
          ∑' i : Complex.UpperHalfZetaZeroIdx,
            let γ := (Complex.zetaZeroVal i.1).im
            (Real.sin (γ * δ) / (γ * δ)) * (Real.sin (γ * Real.log x) / γ))| ≤
        C * x ^ (k + 1 / 2 : ℝ) := by
  rintro ⟨C, hC_pos, hbd⟩
  obtain ⟨C_res, hC_res_pos, hbd_res⟩ :=
    exists_bound_smoothed_psiPow_sub_residue_const hRH hk0 (by linarith : k < 0)
  have hle_ev : ∀ᶠ x : ℝ in atTop,
      |(logDeriv riemannZeta ((-k : ℝ) : ℂ)).re| ≤ (C + C_res) * x ^ (k + 1 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hδ_lo : 1 / (2 * x) ≤ (1 / 2 : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) two_pos]
      linarith
    have h1 := hbd hx hδ_lo le_rfl
    have h2 := hbd_res hx hδ_lo le_rfl
    set A : ℝ := ((Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ))) * x)⁻¹ *
        (∫ u in (Real.exp (-(1 / 2 : ℝ)) * x)..(Real.exp (1 / 2 : ℝ) * x),
          (psiPow k u - u ^ (k + 1) / (k + 1))) -
      (-2 * x ^ (k + 1 / 2 : ℝ) *
        ∑' i : Complex.UpperHalfZetaZeroIdx,
          let γ := (Complex.zetaZeroVal i.1).im
          (Real.sin (γ * (1 / 2 : ℝ)) / (γ * (1 / 2 : ℝ))) * (Real.sin (γ * Real.log x) / γ))
    set B : ℝ := (-logDeriv riemannZeta ((-k : ℝ) : ℂ)).re
    have hB_abs : |(logDeriv riemannZeta ((-k : ℝ) : ℂ)).re| = |B| := by
      simp [B]
    have htri : |B| ≤ |A| + |A - B| := by
      simpa only [sub_sub_cancel] using abs_sub A (A - B)
    rw [hB_abs]
    calc |B| ≤ |A| + |A - B| := htri
      _ ≤ C * x ^ (k + 1 / 2 : ℝ) + C_res * x ^ (k + 1 / 2 : ℝ) := add_le_add h1 h2
      _ = (C + C_res) * x ^ (k + 1 / 2 : ℝ) := by ring
  have hpos_exp : 0 < -(k + 1 / 2 : ℝ) := by linarith
  have htend : Tendsto (fun x : ℝ ↦ (C + C_res) * x ^ (k + 1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ (C + C_res) * x ^ (-(-(k + 1 / 2 : ℝ)))) atTop
        (𝓝 ((C + C_res) * 0)) :=
      (tendsto_rpow_neg_atTop hpos_exp).const_mul (C + C_res)
    simpa [neg_neg, mul_zero] using h0
  have hle_zero : |(logDeriv riemannZeta ((-k : ℝ) : ℂ)).re| ≤ 0 :=
    ge_of_tendsto htend hle_ev
  have habs_zero : |(logDeriv riemannZeta ((-k : ℝ) : ℂ)).re| = 0 :=
    le_antisymm hle_zero (abs_nonneg _)
  exact hlog_ne (abs_eq_zero.mp habs_zero)

/-- Helper: every paired nontrivial-zero term in the Hadamard expansion of
$-\frac{\zeta'}{\zeta}(3/4)$ has strictly positive real part. -/
private lemma re_inv_three_quarters_sub_zetaZero_pair_pos (i : Complex.ZetaZeroIdx) :
    0 < (((((3 / 4 : ℝ) : ℂ) - Complex.zetaZeroVal i)⁻¹ +
      (((3 / 4 : ℝ) : ℂ) - (1 - Complex.zetaZeroVal i))⁻¹)).re := by
  set ρ := Complex.zetaZeroVal i
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have hξ := Complex.zetaEntireCompletion_zetaZeroVal i
  have hρ_ne1 : ρ ≠ 1 := by
    intro h
    have : ρ.re = 1 := by simp [h]
    linarith [hstrip.2.1]
  have hζρ : riemannZeta ρ = 0 :=
    (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hstrip.1 hρ_ne1).mp hξ
  have him_gt1 : 1 < |ρ.im| := by
    by_cases hle : |ρ.im| ≤ 9019
    · have h13 := (ExplicitPrimeAbundancy.riemannHypothesis_9019 hζρ hstrip.1 hle).2
      linarith
    · linarith
  have him_sq : 1 < ρ.im ^ 2 := by
    have hsq : (1 : ℝ) ^ 2 < |ρ.im| ^ 2 :=
      pow_lt_pow_left₀ him_gt1 (by norm_num) (by norm_num)
    simpa [sq_abs] using hsq
  set a : ℝ := (3 / 4 : ℝ) - ρ.re
  set b : ℝ := ρ.re - (1 / 4 : ℝ)
  have hre1 : ((((3 / 4 : ℝ) : ℂ) - ρ)⁻¹).re = a / (a ^ 2 + ρ.im ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply]
    simp [a]
    ring
  have hre2 : ((((3 / 4 : ℝ) : ℂ) - (1 - ρ))⁻¹).re = b / (b ^ 2 + ρ.im ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply]
    simp [b]
    ring
  have hd1 : 0 < a ^ 2 + ρ.im ^ 2 := by positivity
  have hd2 : 0 < b ^ 2 + ρ.im ^ 2 := by positivity
  rw [Complex.add_re, hre1, hre2, div_add_div _ _ hd1.ne' hd2.ne']
  refine div_pos ?_ (mul_pos hd1 hd2)
  have hab : a + b = 1 / 2 := by simp [a, b]; ring
  have hprod_ge : -(3 / 16 : ℝ) ≤ a * b := by
    have ha_lo : -(1 / 4 : ℝ) < a := by simp [a]; linarith [hstrip.2.1]
    have ha_hi : a < 3 / 4 := by simp [a]; linarith [hstrip.1]
    have hb_lo : -(1 / 4 : ℝ) < b := by simp [b]; linarith [hstrip.1]
    have hb_hi : b < 3 / 4 := by simp [b]; linarith [hstrip.2.1]
    nlinarith
  have hnum : a * (b ^ 2 + ρ.im ^ 2) + (a ^ 2 + ρ.im ^ 2) * b =
      (a + b) * (a * b + ρ.im ^ 2) := by ring
  rw [hnum, hab]
  nlinarith

/-- Explicit Hadamard upper bound $\mathrm{Re}(-(\zeta'/\zeta)(3/4)) \le -8/3 < 0$, proved under
standard Lean axioms using the symmetric Hadamard expansion and the height-$9019$ zero
verification. -/
theorem re_neg_logDeriv_riemannZeta_three_quarters_le :
    (-logDeriv riemannZeta ((3 / 4 : ℝ) : ℂ)).re ≤ -(8 / 3 : ℝ) := by
  have hs : ∀ n : ℕ, ((3 / 4 : ℝ) : ℂ) ≠ -(2 * n) := by
    intro n h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs1 : ((3 / 4 : ℝ) : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have hζ : riemannZeta ((3 / 4 : ℝ) : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_real_mem_Ioo (by norm_num) (by norm_num)
  have hξ : TauCeti.LFunctions.zetaEntireCompletion ((3 / 4 : ℝ) : ℂ) ≠ 0 :=
    Complex.zetaEntireCompletion_ne_zero_of_real (3 / 4 : ℝ)
  have hhad := Complex.neg_logDeriv_riemannZeta_eq_hadamard hs hs1 hζ
  have hsum := Complex.summable_zetaZero_pair hξ
  have hre_eq := congrArg Complex.re hhad
  have hre_inv1 : ((((3 / 4 : ℝ) : ℂ) - 1)⁻¹).re = -4 := by
    rw [show (((3 / 4 : ℝ) : ℂ) - 1) = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_inv, Complex.ofReal_re]
    norm_num
  have hre_inv2 : ((((3 / 4 : ℝ) : ℂ))⁻¹).re = 4 / 3 := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
    norm_num
  have hre_digamma : (Complex.digamma (((3 / 4 : ℝ) : ℂ) / 2)).re = Real.digamma (3 / 8 : ℝ) := by
    rw [show ((3 / 4 : ℝ) : ℂ) / 2 = ((3 / 8 : ℝ) : ℂ) by push_cast; ring,
      Complex.digamma_ofReal, Complex.ofReal_re]
  have hdigamma_le : Real.digamma (3 / 8 : ℝ) ≤ 0 := by
    have h1 := (Real.digamma_le_log_le (by norm_num : (0 : ℝ) < 3 / 8)).1
    have h2 : Real.log (3 / 8 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    linarith
  have hlogpi_pos : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have htsum_nonneg : 0 ≤
      (∑' i : Complex.ZetaZeroIdx,
        ((((3 / 4 : ℝ) : ℂ) - Complex.zetaZeroVal i)⁻¹ +
          (((3 / 4 : ℝ) : ℂ) - (1 - Complex.zetaZeroVal i))⁻¹)).re := by
    rw [Complex.re_tsum hsum]
    exact tsum_nonneg fun i ↦ (re_inv_three_quarters_sub_zetaZero_pair_pos i).le
  have hre_half_mul : ((1 / 2 : ℂ) * ∑' i : Complex.ZetaZeroIdx,
        ((((3 / 4 : ℝ) : ℂ) - Complex.zetaZeroVal i)⁻¹ +
          (((3 / 4 : ℝ) : ℂ) - (1 - Complex.zetaZeroVal i))⁻¹)).re =
      (1 / 2 : ℝ) * (∑' i : Complex.ZetaZeroIdx,
        ((((3 / 4 : ℝ) : ℂ) - Complex.zetaZeroVal i)⁻¹ +
          (((3 / 4 : ℝ) : ℂ) - (1 - Complex.zetaZeroVal i))⁻¹)).re := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  have hre_simp : (-logDeriv riemannZeta ((3 / 4 : ℝ) : ℂ)).re =
      ((((3 / 4 : ℝ) : ℂ) - 1)⁻¹).re + ((((3 / 4 : ℝ) : ℂ))⁻¹).re -
        Real.log Real.pi / 2 + (Complex.digamma (((3 / 4 : ℝ) : ℂ) / 2)).re / 2 -
        (1 / 2 : ℝ) * (∑' i : Complex.ZetaZeroIdx,
          ((((3 / 4 : ℝ) : ℂ) - Complex.zetaZeroVal i)⁻¹ +
            (((3 / 4 : ℝ) : ℂ) - (1 - Complex.zetaZeroVal i))⁻¹)).re := by
    rw [hre_eq]
    simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re]
    rw [hre_half_mul]
  rw [hre_simp, hre_inv1, hre_inv2, hre_digamma]
  linarith

/-- Explicit counterexample at $k = -3/4 \in (-1, -1/2)$ to the $O(x^{k + 1/2})$ remainder in
`Lemma \ref{Lemma6}` (`main.tex:258–264`). -/
theorem counterexample_lemma6_neg_three_quarters (hRH : RiemannHypothesis) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ {x δ : ℝ}, 4 ≤ x → 1 / (2 * x) ≤ δ → δ ≤ 1 / 2 →
      |((Real.exp δ - Real.exp (-δ)) * x)⁻¹ *
          (∫ u in (Real.exp (-δ) * x)..(Real.exp δ * x),
            (psiPow (-3 / 4 : ℝ) u - u ^ ((-3 / 4 : ℝ) + 1) / ((-3 / 4 : ℝ) + 1))) -
        (-2 * x ^ ((-3 / 4 : ℝ) + 1 / 2 : ℝ) *
          ∑' i : Complex.UpperHalfZetaZeroIdx,
            let γ := (Complex.zetaZeroVal i.1).im
            (Real.sin (γ * δ) / (γ * δ)) * (Real.sin (γ * Real.log x) / γ))| ≤
        C * x ^ ((-3 / 4 : ℝ) + 1 / 2 : ℝ) := by
  have hlog_ne : (logDeriv riemannZeta ((-(-3 / 4 : ℝ) : ℝ) : ℂ)).re ≠ 0 := by
    have hle := re_neg_logDeriv_riemannZeta_three_quarters_le
    rw [Complex.neg_re] at hle
    have heq : (-(-3 / 4 : ℝ) : ℝ) = (3 / 4 : ℝ) := by norm_num
    rw [heq]
    linarith
  exact not_lemma6_bound_of_logDeriv_ne_zero hRH (by norm_num) (by norm_num) hlog_ne

/-! ### 5. Disproof of Theorem 3 at `k = 5` (`main.tex:71, 341–348`) -/

private lemma measurable_psiPow_five : Measurable (psiPow 5) := by
  have heq : psiPow 5 = fun x : ℝ ↦
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (5 : ℝ) :=
    funext (psiPow_def 5)
  rw [heq]
  exact (measurable_of_countable (fun N : ℕ ↦
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (5 : ℝ))).comp
    Nat.measurable_floor

private lemma isLittleO_const_div_log_rpow (C : ℝ) :
    (fun _ : ℝ ↦ C) =o[atTop] fun x : ℝ ↦ x ^ (13 / 2 : ℝ) / Real.log x := by
  rw [isLittleO_iff]
  intro c hc
  have hlog_o := isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 13 / 2)
  filter_upwards [hlog_o.bound (show 0 < c / (|C| + 1) by positivity),
    eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.rpow_one, Real.norm_of_nonneg hlogx.le, Real.norm_of_nonneg (by positivity)] at hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_div_assoc', le_div_iff₀ hlogx]
  calc |C| * Real.log x ≤ (|C| + 1) * Real.log x := by nlinarith [hlogx]
    _ ≤ (|C| + 1) * ((c / (|C| + 1)) * x ^ (13 / 2 : ℝ)) := by gcongr
    _ = c * x ^ (13 / 2 : ℝ) := by field_simp [(by positivity : |C| + 1 ≠ 0)]

private lemma isLittleO_integral_ibp_rem_five (M₄ : ℝ) :
    (fun x : ℝ ↦ M₄ * ∫ t in (2 : ℝ)..x, t ^ (11 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) =o[atTop]
      fun x : ℝ ↦ x ^ (13 / 2 : ℝ) / Real.log x := by
  have h1 := isBigO_integral_rpow_mul_log_rpow_sub (-2) (by norm_num : (-1 : ℝ) < 11 / 2)
  have hmain : (fun x : ℝ ↦ (2 / 13 : ℝ) * x ^ (13 / 2 : ℝ) * Real.log x ^ (-2 : ℝ)) =o[atTop]
      fun x : ℝ ↦ x ^ (13 / 2 : ℝ) / Real.log x := by
    rw [isLittleO_iff]
    intro c hc
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (Real.tendsto_log_atTop.eventually_ge_atTop ((2 / 13 : ℝ) / c))
    filter_upwards [eventually_ge_atTop (max 2 T)] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogx.le,
      Real.rpow_natCast, sq,
      show (2 / 13 : ℝ) * x ^ (13 / 2 : ℝ) * (Real.log x * Real.log x)⁻¹ =
        ((2 / 13 : ℝ) * (Real.log x)⁻¹) * (x ^ (13 / 2 : ℝ) / Real.log x) by
        rw [div_eq_mul_inv, mul_inv]; ring]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1' : (2 / 13 : ℝ) ≤ Real.log x * c :=
      (div_le_iff₀ hc).mp (hT x ((le_max_right _ _).trans hx))
    calc (2 / 13 : ℝ) * (Real.log x)⁻¹ ≤ (Real.log x * c) * (Real.log x)⁻¹ := by gcongr
      _ = c := by field_simp [hlogx.ne']
  have hrem : (fun x : ℝ ↦ x ^ (13 / 2 : ℝ) * Real.log x ^ (-3 : ℝ)) =o[atTop]
      fun x : ℝ ↦ x ^ (13 / 2 : ℝ) / Real.log x := by
    rw [isLittleO_iff]
    intro c hc
    obtain ⟨T, hT⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop (1 / c))
    filter_upwards [eventually_ge_atTop (max (Real.exp 1) T)] with x hx
    have hx_e : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_e
    have hlogx1 : 1 ≤ Real.log x :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx_e)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
      Real.rpow_natCast,
      show x ^ (13 / 2 : ℝ) * (Real.log x ^ 3)⁻¹ =
        ((x ^ (13 / 2 : ℝ) / Real.log x) / Real.log x) / Real.log x by
        rw [div_div, div_div, div_eq_mul_inv]; ring,
      div_le_iff₀ (by positivity)]
    have h1' : 1 ≤ Real.log x * c := (div_le_iff₀ hc).mp (hT x ((le_max_right _ _).trans hx))
    calc (x ^ (13 / 2 : ℝ) / Real.log x) / Real.log x
        ≤ (x ^ (13 / 2 : ℝ) / Real.log x) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hlogx1
      _ = 1 * (x ^ (13 / 2 : ℝ) / Real.log x) := by ring
      _ ≤ (Real.log x * c) * (x ^ (13 / 2 : ℝ) / Real.log x) := by gcongr
      _ = c * (x ^ (13 / 2 : ℝ) / Real.log x) * Real.log x := by
          field_simp [(by linarith : Real.log x ≠ 0)]
  have ho_int : (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, t ^ (11 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) =o[atTop]
      fun x : ℝ ↦ x ^ (13 / 2 : ℝ) / Real.log x := by
    have h1' : (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, t ^ (11 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) -
        (2 / 13 : ℝ) * x ^ (13 / 2 : ℝ) * Real.log x ^ (-2 : ℝ)) =O[atTop]
        fun x : ℝ ↦ x ^ (13 / 2 : ℝ) * Real.log x ^ (-3 : ℝ) := by
      refine h1.congr' ?_ ?_ <;> filter_upwards with x
      · norm_num; ring
      · norm_num
    exact ((h1'.trans_isLittleO hrem).add hmain).congr'
      (.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  exact ho_int.const_mul_left M₄

private lemma isLittleO_integral_main_five :
    (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, t ^ (11 / 2 : ℝ) / Real.log t) -
      (2 / 13 : ℝ) * (x ^ (13 / 2 : ℝ) / Real.log x)) =o[atTop]
      fun x : ℝ ↦ x ^ (13 / 2 : ℝ) / Real.log x := by
  have h1 := isBigO_integral_rpow_mul_log_rpow_sub (-1) (by norm_num : (-1 : ℝ) < 11 / 2)
  have hdom : (fun x : ℝ ↦ x ^ (13 / 2 : ℝ) * Real.log x ^ (-2 : ℝ)) =o[atTop]
      fun x : ℝ ↦ x ^ (13 / 2 : ℝ) / Real.log x := by
    rw [isLittleO_iff]
    intro c hc
    obtain ⟨T, hT⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop (1 / c))
    filter_upwards [eventually_ge_atTop (max (Real.exp 1) T)] with x hx
    have hx_e : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_e
    have hlogx1 : 1 ≤ Real.log x :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx_e)
    have hlogx : 0 < Real.log x := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogx.le,
      Real.rpow_natCast, sq, ← div_eq_mul_inv, ← div_div, div_le_iff₀ hlogx]
    have h1' : 1 ≤ Real.log x * c := (div_le_iff₀ hc).mp (hT x ((le_max_right _ _).trans hx))
    calc x ^ (13 / 2 : ℝ) / Real.log x
        = 1 * (x ^ (13 / 2 : ℝ) / Real.log x) := by ring
      _ ≤ (Real.log x * c) * (x ^ (13 / 2 : ℝ) / Real.log x) := by gcongr
      _ = c * (x ^ (13 / 2 : ℝ) / Real.log x) * Real.log x := by field_simp [hlogx.ne']
  have h1' : (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, t ^ (11 / 2 : ℝ) / Real.log t) -
      (2 / 13 : ℝ) * (x ^ (13 / 2 : ℝ) / Real.log x)) =O[atTop]
      fun x : ℝ ↦ x ^ (13 / 2 : ℝ) * Real.log x ^ (-2 : ℝ) := by
    refine h1.congr' ?_ ?_
    · filter_upwards with x
      have hint_eq : (∫ t in (2 : ℝ)..x, t ^ (11 / 2 : ℝ) / Real.log t) =
          ∫ t in (2 : ℝ)..x, t ^ (11 / 2 : ℝ) * Real.log t ^ (-1 : ℝ) :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [Real.rpow_neg_one, div_eq_mul_inv]
      rw [hint_eq, Real.rpow_neg_one, show (11 / 2 : ℝ) + 1 = 13 / 2 by norm_num]
      ring
    · filter_upwards with x; norm_num
  exact h1'.trans_isLittleO hdom

private lemma exists_abs_integral_D_five_le (hRH : RiemannHypothesis) :
    ∃ M₄ : ℝ, 0 ≤ M₄ ∧ ∀ u : ℝ, 2 ≤ u →
      |∫ s in (2 : ℝ)..u, (psiPow 5 s - s ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1))| ≤
        M₄ * u ^ (13 / 2 : ℝ) := by
  let D : ℝ → ℝ := fun t ↦ psiPow 5 t - t ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1)
  let J : ℝ → ℝ := fun u ↦ ∫ s in (2 : ℝ)..u, D s
  obtain ⟨C₄, hC₄⟩ := (lemma4_asymptotic hRH (by norm_num : (-1 : ℝ) < 5)).bound
  obtain ⟨X₄, hX₄⟩ := Filter.eventually_atTop.mp hC₄
  let T₄ : ℝ := max 2 X₄
  let C_init : ℝ := ∫ s in (2 : ℝ)..T₄, |D s|
  let M₄ : ℝ := 2 * max C₄ 0 + (2 : ℝ) ^ 7 / 42 + C_init
  have hC_init_nn : 0 ≤ C_init := by
    dsimp only [C_init]; rw [intervalIntegral.integral_of_le (le_max_left 2 X₄)]
    exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
  refine ⟨M₄, by dsimp only [M₄]; positivity, fun u hu ↦ ?_⟩
  have h1_le : 1 ≤ u ^ (13 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hu_le : u ≤ u ^ (13 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ u) (by norm_num : (1 : ℝ) ≤
      13 / 2)
  rcases le_or_gt T₄ u with hu_T₄ | hu_lt_T₄
  · have h4 := hX₄ u ((le_max_right 2 X₄).trans hu_T₄)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h4
    have hint_psi : IntervalIntegrable (psiPow 5) volume 2 u :=
      (psiPow_mono_right 5).intervalIntegrable
    have hint_pow : IntervalIntegrable (fun s : ℝ ↦ s ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1))
        volume 2 u :=
      ContinuousOn.intervalIntegrable fun s hs ↦ by
        rw [Set.uIcc_of_le hu] at hs
        exact ((Real.continuousAt_rpow_const s ((5 : ℝ) + 1)
          (Or.inl (by linarith [hs.1]))).div_const _).continuousWithinAt
    have hpow_ftc : (∫ s in (2 : ℝ)..u, s ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1)) =
        u ^ ((5 : ℝ) + 2) / (((5 : ℝ) + 1) * ((5 : ℝ) + 2)) - (2 : ℝ) ^ 7 / 42 := by
      rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 5 + 1))]
      norm_num; ring
    have hJ_eq : J u = ((∫ s in (2 : ℝ)..u, psiPow 5 s) -
        u ^ ((5 : ℝ) + 2) / (((5 : ℝ) + 1) * ((5 : ℝ) + 2))) + (2 : ℝ) ^ 7 / 42 := by
      dsimp only [J, D]; rw [intervalIntegral.integral_sub hint_psi hint_pow, hpow_ftc]; ring
    have hterm1 : C₄ * (u ^ (13 / 2 : ℝ) + u) ≤ (2 * max C₄ 0) * u ^ (13 / 2 : ℝ) := by
      calc C₄ * (u ^ (13 / 2 : ℝ) + u)
          ≤ max C₄ 0 * (u ^ (13 / 2 : ℝ) + u) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max C₄ 0 * (2 * u ^ (13 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
        _ = (2 * max C₄ 0) * u ^ (13 / 2 : ℝ) := by ring
    have hJ_le : |J u| ≤ C₄ * (u ^ (13 / 2 : ℝ) + u) + (2 : ℝ) ^ 7 / 42 := by
      rw [hJ_eq]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa [show (5 : ℝ) + 3 / 2 = 13 / 2 by norm_num] using h4
      · rw [abs_of_pos (by norm_num)]
    calc |J u| ≤ C₄ * (u ^ (13 / 2 : ℝ) + u) + (2 : ℝ) ^ 7 / 42 := hJ_le
      _ ≤ (2 * max C₄ 0) * u ^ (13 / 2 : ℝ) + ((2 : ℝ) ^ 7 / 42) * u ^ (13 / 2 : ℝ) +
            C_init * u ^ (13 / 2 : ℝ) := by
          have h2 : (2 : ℝ) ^ 7 / 42 ≤ ((2 : ℝ) ^ 7 / 42) * u ^ (13 / 2 : ℝ) := by nlinarith
          have h3 : 0 ≤ C_init * u ^ (13 / 2 : ℝ) := mul_nonneg hC_init_nn (by positivity)
          linarith
      _ = M₄ * u ^ (13 / 2 : ℝ) := by dsimp only [M₄]; ring
  · have hint_psi_T₄ : IntervalIntegrable (psiPow 5) volume 2 T₄ :=
      (psiPow_mono_right 5).intervalIntegrable
    have hint_pow_T₄ : IntervalIntegrable (fun s : ℝ ↦ s ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1))
        volume 2 T₄ :=
      ContinuousOn.intervalIntegrable fun s hs ↦ by
        rw [Set.uIcc_of_le (le_max_left 2 X₄)] at hs
        exact ((Real.continuousAt_rpow_const s ((5 : ℝ) + 1)
          (Or.inl (by linarith [hs.1]))).div_const _).continuousWithinAt
    have hint_abs : IntervalIntegrable (fun u : ℝ ↦ |D u|) volume 2 T₄ := by
      simpa only [Real.norm_eq_abs] using (hint_psi_T₄.sub hint_pow_T₄).norm
    have hJ_le_init : |J u| ≤ C_init :=
      (intervalIntegral.abs_integral_le_integral_abs hu).trans
        (intervalIntegral.integral_mono_interval le_rfl hu hu_lt_T₄.le
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint_abs)
    have hM₄_ge : C_init ≤ M₄ := by dsimp only [M₄]; linarith [le_max_right C₄ 0]
    dsimp only [J, D] at hJ_le_init
    calc |∫ s in (2 : ℝ)..u, (psiPow 5 s - s ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1))|
        ≤ C_init := hJ_le_init
      _ ≤ M₄ * 1 := by linarith
      _ ≤ M₄ * u ^ (13 / 2 : ℝ) := mul_le_mul_of_nonneg_left h1_le (by linarith)

private lemma integral_fpi_sub_approx_of_rh (hRH : RiemannHypothesis) :
    ∀ᶠ x : ℝ in atTop,
      |(∫ t in (1 : ℝ)..x, (piPow 5 t - (Nat.primeCounting ⌊t ^ ((5 : ℝ) + 1)⌋₊ : ℝ))) -
        ((∫ u in (2 : ℝ)..x, (psiPow 5 u - u ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1))) / Real.log x -
          (2 / 143 : ℝ) * (x ^ (13 / 2 : ℝ) / Real.log x))| ≤
        (1 / 1000 : ℝ) * (x ^ (13 / 2 : ℝ) / Real.log x) := by
  let f_pi : ℝ → ℝ := fun t ↦ piPow 5 t - (Nat.primeCounting ⌊t ^ ((5 : ℝ) + 1)⌋₊ : ℝ)
  let D : ℝ → ℝ := fun t ↦ psiPow 5 t - t ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1)
  let J : ℝ → ℝ := fun t ↦ ∫ u in (2 : ℝ)..t, D u
  let g_main : ℝ → ℝ := fun x ↦ x ^ (13 / 2 : ℝ) / Real.log x
  have hd_meas : Measurable D :=
    measurable_psiPow_five.sub ((measurable_id.pow_const ((5 : ℝ) + 1)).div_const ((5 : ℝ) + 1))
  have hf_meas : Measurable f_pi :=
    (piPow_mono_right 5).measurable.sub
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        ((Nat.monotone_primeCounting.comp Nat.floor_mono).measurable.comp
          (measurable_id.pow_const ((5 : ℝ) + 1))))
  have hpi_diff_o : (fun t : ℝ ↦
      f_pi t - (D t / Real.log t - t ^ (11 / 2 : ℝ) / (11 * Real.log t))) =o[atTop]
      fun t : ℝ ↦ t ^ (11 / 2 : ℝ) / Real.log t := by
    refine (piPow_sub_primeCounting_isLittleO hRH (by norm_num : (0 : ℝ) < 5)).congr' ?_ ?_
    · filter_upwards with t; dsimp only [f_pi, D]; norm_num
    · filter_upwards with t; norm_num
  obtain ⟨T₁, hT₁⟩ :=
    Filter.eventually_atTop.mp (hpi_diff_o.bound (by norm_num : (0 : ℝ) < 1 / 2000))
  let T₂ : ℝ := max 2 T₁
  let C_head : ℝ := |∫ t in (1 : ℝ)..T₂, f_pi t| + |∫ t in (2 : ℝ)..T₂, D t / Real.log t| +
    (1 / 11 : ℝ) * |∫ t in (2 : ℝ)..T₂, t ^ (11 / 2 : ℝ) / Real.log t|
  obtain ⟨M₄, hM₄_nn, hJ_bd⟩ := exists_abs_integral_D_five_le hRH
  filter_upwards [eventually_ge_atTop T₂,
    (isLittleO_const_div_log_rpow C_head).bound (by norm_num : (0 : ℝ) < 1 / 4000),
    (isLittleO_integral_ibp_rem_five M₄).bound (by norm_num : (0 : ℝ) < 1 / 4000),
    isLittleO_integral_main_five.bound (by norm_num : (0 : ℝ) < 11 / 4000)]
    with x hx hhead hibp_rem hmain_o
  have hx2 : 2 ≤ x := (le_max_left 2 T₁).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hg_pos : 0 < g_main x := by dsimp only [g_main]; positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hg_pos.le] at hhead hibp_rem hmain_o
  have hint_f : IntervalIntegrable f_pi volume 1 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    refine (integrableOn_const (C := piPow 5 x + (Nat.primeCounting ⌊x ^ ((5 : ℝ) + 1)⌋₊ : ℝ))
      (hs := measure_Icc_lt_top.ne)).mono' hf_meas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards with t ht
    rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (piPow_nonneg _ _)]; exact piPow_mono_right 5 ht.2
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.monotone_primeCounting
        (Nat.floor_mono (Real.rpow_le_rpow (by linarith [ht.1]) ht.2
          (by norm_num : (0 : ℝ) ≤ (5 : ℝ) + 1)))
  have hint_D : IntervalIntegrable (fun t : ℝ ↦ D t / Real.log t) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx2]
    refine (integrableOn_const
      (C := (psiPow 5 x + x ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1)) / Real.log 2)
      (hs := measure_Icc_lt_top.ne)).mono'
      ((hd_meas.div Real.measurable_log).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards with t ht
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht.1
    have hnum_nn : 0 ≤ psiPow 5 x + x ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1) :=
      add_nonneg (psiPow_nonneg _ _) (div_nonneg (Real.rpow_nonneg hx_pos.le _) (by norm_num))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hlog2 hlogt)]
    refine div_le_div₀ hnum_nn ((abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (psiPow_nonneg _ _)]; exact psiPow_mono_right 5 ht.2)
      (by rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) (by norm_num))]
          exact div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 (by norm_num)) (by norm_num)))) hlog2 hlogt
  have hint_m : IntervalIntegrable (fun t : ℝ ↦ t ^ (11 / 2 : ℝ) / Real.log t) volume 2 x :=
    ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [Set.uIcc_of_le hx2] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ((Real.continuousAt_rpow_const t (11 / 2) (Or.inl ht_pos.ne')).div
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
  have hsplit_D : (∫ t in (2 : ℝ)..x, D t / Real.log t) =
      (∫ t in (2 : ℝ)..T₂, D t / Real.log t) + ∫ t in T₂..x, D t / Real.log t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_D.mono_set (Set.uIcc_subset_uIcc_left hmem_T₂_2x))
      (hint_D.mono_set (Set.uIcc_subset_uIcc_right hmem_T₂_2x))).symm
  have hsplit_m : (∫ t in (2 : ℝ)..x, t ^ (11 / 2 : ℝ) / Real.log t) =
      (∫ t in (2 : ℝ)..T₂, t ^ (11 / 2 : ℝ) / Real.log t) +
        ∫ t in T₂..x, t ^ (11 / 2 : ℝ) / Real.log t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_m.mono_set (Set.uIcc_subset_uIcc_left hmem_T₂_2x))
      (hint_m.mono_set (Set.uIcc_subset_uIcc_right hmem_T₂_2x))).symm
  have hD_bd : ∀ u ∈ Set.Icc (2 : ℝ) x, |D u| ≤ psiPow 5 x + x ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1) :=
    fun u hu ↦ (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (psiPow_nonneg _ _)]; exact psiPow_mono_right 5 hu.2)
      (by rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _) (by norm_num))]
          exact div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (by linarith [hu.1]) hu.2 (by norm_num)) (by norm_num)))
  have hibp := integral_div_log_eq_ibp hd_meas hx2 hD_bd
  have hint_D_2x : IntervalIntegrable D volume 2 x :=
    (psiPow_mono_right 5).intervalIntegrable.sub
      (ContinuousOn.intervalIntegrable fun u hu ↦ by
        rw [Set.uIcc_of_le hx2] at hu
        exact ((Real.continuousAt_rpow_const u ((5 : ℝ) + 1)
          (Or.inl (by linarith [hu.1]))).div_const _).continuousWithinAt)
  have hJ_cont_2x : ContinuousOn J (Set.uIcc 2 x) :=
    intervalIntegral.continuousOn_primitive_interval
      (by rw [Set.uIcc_of_le hx2]; exact hint_D_2x.1.congr_set_ae Ioc_ae_eq_Icc.symm)
  have hint_J : IntervalIntegrable (fun t : ℝ ↦ J t / (t * Real.log t ^ 2)) volume 2 x :=
    ContinuousOn.intervalIntegrable fun t ht ↦ by
      have ht' : t ∈ Set.Icc (2 : ℝ) x := by rwa [Set.uIcc_of_le hx2] at ht
      have ht_pos : 0 < t := by linarith [ht'.1]
      have hlogt_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht'.1])).ne'
      have hden_ne : t * Real.log t ^ 2 ≠ 0 := by positivity
      exact (hJ_cont_2x t ht).div
        (continuousWithinAt_id.mul
          ((Real.continuousAt_log ht_pos.ne').continuousWithinAt.pow 2)) hden_ne
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ M₄ * (t ^ (11 / 2 : ℝ) * Real.log t ^ (-2 : ℝ))) volume 2 x :=
    (ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [Set.uIcc_of_le hx2] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ((Real.continuousAt_rpow_const t (11 / 2) (Or.inl ht_pos.ne')).mul
        ((Real.continuousAt_rpow_const (Real.log t) (-2) (Or.inl hlogt)).comp
          (Real.continuousAt_log ht_pos.ne'))).continuousWithinAt).const_mul M₄
  have hibp_bd : |∫ t in (2 : ℝ)..x, J t / (t * Real.log t ^ 2)| ≤ (1 / 4000 : ℝ) * g_main x := by
    have hle1 : |∫ t in (2 : ℝ)..x, J t / (t * Real.log t ^ 2)| ≤
        M₄ * ∫ t in (2 : ℝ)..x, t ^ (11 / 2 : ℝ) * Real.log t ^ (-2 : ℝ) := by
      calc |∫ t in (2 : ℝ)..x, J t / (t * Real.log t ^ 2)|
          ≤ ∫ t in (2 : ℝ)..x, |J t / (t * Real.log t ^ 2)| :=
            intervalIntegral.abs_integral_le_integral_abs hx2
        _ ≤ ∫ t in (2 : ℝ)..x, M₄ * (t ^ (11 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) := by
            refine intervalIntegral.integral_mono_on hx2 hint_J.norm hint_rhs fun t ht ↦ ?_
            have ht_pos : 0 < t := by linarith [ht.1]
            have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
            rw [abs_div, abs_of_pos (by positivity : 0 < t * Real.log t ^ 2)]
            have hdiv_le : |J t| / (t * Real.log t ^ 2) ≤
                (M₄ * t ^ (13 / 2 : ℝ)) / (t * Real.log t ^ 2) :=
              div_le_div_of_nonneg_right (hJ_bd t ht.1) (by positivity)
            have hp : t ^ (13 / 2 : ℝ) = t ^ (11 / 2 : ℝ) * t := by
              rw [show (13 / 2 : ℝ) = (11 / 2 : ℝ) + 1 by norm_num, Real.rpow_add_one ht_pos.ne']
            rw [hp] at hdiv_le
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogt.le,
              Real.rpow_natCast]
            refine hdiv_le.trans_eq ?_
            field_simp [ht_pos.ne', hlogt.ne']
        _ = M₄ * ∫ t in (2 : ℝ)..x, t ^ (11 / 2 : ℝ) * Real.log t ^ (-2 : ℝ) :=
            intervalIntegral.integral_const_mul _ _
    exact hle1.trans ((le_abs_self _).trans hibp_rem)
  have hm_tail_bd :
      |(∫ t in T₂..x, f_pi t) -
        ((∫ t in T₂..x, D t / Real.log t) -
          (1 / 11 : ℝ) * ∫ t in T₂..x, t ^ (11 / 2 : ℝ) / Real.log t)| ≤
        (1 / 4000 : ℝ) * g_main x := by
    have hi_f_tail := hint_f.mono_set (Set.uIcc_subset_uIcc_right hmem_T₂_1x)
    have hi_D_tail := hint_D.mono_set (Set.uIcc_subset_uIcc_right hmem_T₂_2x)
    have hi_m_tail := hint_m.mono_set (Set.uIcc_subset_uIcc_right hmem_T₂_2x)
    have hi_11_tail :
        IntervalIntegrable (fun t : ℝ ↦ t ^ (11 / 2 : ℝ) / (11 * Real.log t)) volume T₂ x :=
      (hi_m_tail.div_const 11).congr fun _ _ ↦ by rw [div_div, mul_comm]
    have hdiff_eq :
        (∫ t in T₂..x, f_pi t - (D t / Real.log t - t ^ (11 / 2 : ℝ) / (11 * Real.log t))) =
        (∫ t in T₂..x, f_pi t) - ((∫ t in T₂..x, D t / Real.log t) -
          (1 / 11 : ℝ) * ∫ t in T₂..x, t ^ (11 / 2 : ℝ) / Real.log t) := by
      rw [intervalIntegral.integral_sub hi_f_tail (hi_D_tail.sub hi_11_tail),
        intervalIntegral.integral_sub hi_D_tail hi_11_tail, ← intervalIntegral.integral_const_mul]
      congr 2; refine intervalIntegral.integral_congr fun _ _ ↦ ?_
      rw [div_eq_mul_inv, mul_inv]; ring
    have hnorm_bd := intervalIntegral.norm_integral_le_of_norm_le hx
      (f := fun t : ℝ ↦ f_pi t - (D t / Real.log t - t ^ (11 / 2 : ℝ) / (11 * Real.log t)))
      (g := fun t : ℝ ↦ (1 / 2000 : ℝ) * (t ^ (11 / 2 : ℝ) / Real.log t))
      (Filter.Eventually.of_forall fun t ht ↦ by
        rw [Set.mem_Ioc] at ht
        have ht_pos : 0 < t := by linarith [le_max_left 2 T₁, ht.1]
        have hlogt : 0 < Real.log t := Real.log_pos (by linarith [le_max_left 2 T₁, ht.1])
        have hbd := hT₁ t ((le_max_right 2 T₁).trans ht.1.le)
        rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg ht_pos.le _) hlogt.le)] at hbd
        exact hbd)
      (hi_m_tail.const_mul _)
    rw [Real.norm_eq_abs, hdiff_eq, intervalIntegral.integral_const_mul] at hnorm_bd
    have hm_head_nn : 0 ≤ ∫ t in (2 : ℝ)..T₂, t ^ (11 / 2 : ℝ) / Real.log t :=
      intervalIntegral.integral_nonneg (le_max_left 2 T₁) fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1]
        have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        positivity
    have hm_tail_le : (∫ t in T₂..x, t ^ (11 / 2 : ℝ) / Real.log t) ≤
        ∫ t in (2 : ℝ)..x, t ^ (11 / 2 : ℝ) / Real.log t := by linarith [hsplit_m]
    have hm_ub : (∫ t in (2 : ℝ)..x, t ^ (11 / 2 : ℝ) / Real.log t) ≤ (1 / 2 : ℝ) * g_main x := by
      have h1 := (abs_le.mp hmain_o).2
      linarith
    calc |(∫ t in T₂..x, f_pi t) - ((∫ t in T₂..x, D t / Real.log t) -
            (1 / 11 : ℝ) * ∫ t in T₂..x, t ^ (11 / 2 : ℝ) / Real.log t)|
        ≤ (1 / 2000 : ℝ) * ∫ t in T₂..x, t ^ (11 / 2 : ℝ) / Real.log t := hnorm_bd
      _ ≤ (1 / 2000 : ℝ) * ((1 / 2 : ℝ) * g_main x) :=
          mul_le_mul_of_nonneg_left (hm_tail_le.trans hm_ub) (by norm_num)
      _ = (1 / 4000 : ℝ) * g_main x := by ring
  have hhead_le : C_head ≤ (1 / 4000 : ℝ) * g_main x := (le_abs_self _).trans hhead
  let a₁ : ℝ := (∫ t in (1 : ℝ)..T₂, f_pi t) - (∫ t in (2 : ℝ)..T₂, D t / Real.log t) +
    (1 / 11 : ℝ) * ∫ t in (2 : ℝ)..T₂, t ^ (11 / 2 : ℝ) / Real.log t
  let a₂ : ℝ := (∫ t in T₂..x, f_pi t) - ((∫ t in T₂..x, D t / Real.log t) -
    (1 / 11 : ℝ) * ∫ t in T₂..x, t ^ (11 / 2 : ℝ) / Real.log t)
  let a₃ : ℝ := ∫ t in (2 : ℝ)..x, J t / (t * Real.log t ^ 2)
  let a₄ : ℝ := (1 / 11 : ℝ) *
    ((∫ t in (2 : ℝ)..x, t ^ (11 / 2 : ℝ) / Real.log t) - (2 / 13 : ℝ) * g_main x)
  have hC_head_bd : |a₁| ≤ C_head := by
    have t1 := abs_add_le ((∫ t in (1 : ℝ)..T₂, f_pi t) - ∫ t in (2 : ℝ)..T₂, D t / Real.log t)
      ((1 / 11 : ℝ) * ∫ t in (2 : ℝ)..T₂, t ^ (11 / 2 : ℝ) / Real.log t)
    have t2 := abs_sub (∫ t in (1 : ℝ)..T₂, f_pi t) (∫ t in (2 : ℝ)..T₂, D t / Real.log t)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 11)] at t1
    dsimp only [a₁, C_head]; linarith
  have hdecomp : (∫ t in (1 : ℝ)..x, f_pi t) - (J x / Real.log x - (2 / 143 : ℝ) * g_main x) =
      a₁ + a₂ + a₃ - a₄ := by
    dsimp only [a₁, a₂, a₃, a₄]
    rw [hsplit_1x, hsplit_D, hsplit_m] at *
    have hibp' : (∫ t in (2 : ℝ)..T₂, D t / Real.log t) + (∫ t in T₂..x, D t / Real.log t) =
        J x / Real.log x + ∫ t in (2 : ℝ)..x, J t / (t * Real.log t ^ 2) := by
      dsimp only [J]; linarith [hibp, hsplit_D]
    linarith
  have hmain_scaled : |a₄| ≤ (1 / 4000 : ℝ) * g_main x := by
    dsimp only [a₄]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 11)]
    calc (1 / 11 : ℝ) * |(∫ t in (2 : ℝ)..x, t ^ (11 / 2 : ℝ) / Real.log t) -
          (2 / 13 : ℝ) * g_main x|
        ≤ (1 / 11 : ℝ) * ((11 / 4000 : ℝ) * g_main x) := by gcongr
      _ = (1 / 4000 : ℝ) * g_main x := by ring
  rw [hdecomp]
  linarith [abs_sub (a₁ + a₂ + a₃) a₄, abs_add_le (a₁ + a₂) a₃, abs_add_le a₁ a₂]

private lemma abs_integral_D_sub_zeroSum_le_of_rh (hRH : RiemannHypothesis) :
    ∀ᶠ x : ℝ in atTop,
      |(∫ u in (2 : ℝ)..x, (psiPow 5 u - u ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1))) -
        (- ∑' i : Complex.UpperHalfZetaZeroIdx,
          2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (5 : ℂ) + 1) /
            ((Complex.zetaZeroVal i.1 + 5) * (Complex.zetaZeroVal i.1 + 6))).re)| ≤
        (1 / 1000 : ℝ) * x ^ (13 / 2 : ℝ) := by
  let S_zero : ℝ → ℝ := fun x ↦ ∑' i : Complex.UpperHalfZetaZeroIdx,
    2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (5 : ℂ) + 1) /
      ((Complex.zetaZeroVal i.1 + 5) * (Complex.zetaZeroVal i.1 + 6))).re
  have hlem3 : (fun x : ℝ ↦ (∫ u in (2 : ℝ)..x, psiPow 5 u) -
      (x ^ ((5 : ℝ) + 2) / (((5 : ℝ) + 1) * ((5 : ℝ) + 2)) - S_zero x + residueTerm 5 x)) =O[atTop]
      fun x : ℝ ↦ x ^ (4 : ℝ) := by
    refine (lemma3_explicit_formula_integral_psiPow hRH (by norm_num : (-1 : ℝ) < 5)).congr'
      ?_ ?_ <;> filter_upwards with x
    · dsimp only [S_zero]
      congr 3
      refine tsum_congr fun i ↦ ?_
      simp only [Complex.ofReal_ofNat]
      rw [show (Complex.zetaZeroVal i.1 + 5) * (Complex.zetaZeroVal i.1 + 5 + 1) =
        (Complex.zetaZeroVal i.1 + 5) * (Complex.zetaZeroVal i.1 + 6) by ring]
    · norm_num
  have hlem3_o : (fun x : ℝ ↦ (∫ u in (2 : ℝ)..x, psiPow 5 u) -
      (x ^ ((5 : ℝ) + 2) / (((5 : ℝ) + 1) * ((5 : ℝ) + 2)) - S_zero x + residueTerm 5 x)) =o[atTop]
      fun x : ℝ ↦ x ^ (13 / 2 : ℝ) :=
    hlem3.trans_isLittleO (isLittleO_rpow_atTop_of_lt (by norm_num : (4 : ℝ) < 13 / 2))
  obtain ⟨C_res, hC_res_nn, hC_res⟩ := abs_residueTerm_le_of_pos (by norm_num : (0 : ℝ) < 5)
  have hres_o : (fun x : ℝ ↦ residueTerm 5 x) =o[atTop] fun x : ℝ ↦ x ^ (13 / 2 : ℝ) := by
    have hbig : (fun x : ℝ ↦ residueTerm 5 x) =O[atTop] fun x : ℝ ↦ x ^ (6 : ℝ) := by
      refine IsBigO.of_bound C_res ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      simpa [show (5 : ℝ) + 1 = 6 by norm_num] using hC_res x hx
    exact hbig.trans_isLittleO (isLittleO_rpow_atTop_of_lt (by norm_num : (6 : ℝ) < 13 / 2))
  have hconst_o : (fun _ : ℝ ↦ (2 : ℝ) ^ 7 / 42) =o[atTop] fun x : ℝ ↦ x ^ (13 / 2 : ℝ) :=
    ((isLittleO_rpow_atTop_of_lt (by norm_num : (0 : ℝ) < 13 / 2)).const_mul_left
      ((2 : ℝ) ^ 7 / 42)).congr' (.of_forall fun _ ↦ by simp) EventuallyEq.rfl
  have htot_o := (hlem3_o.add hres_o).add hconst_o
  filter_upwards [eventually_ge_atTop (2 : ℝ), htot_o.bound (by norm_num : (0 : ℝ) < 1 / 1000)]
    with x hx hbd
  have hint_psi : IntervalIntegrable (psiPow 5) volume 2 x :=
    (psiPow_mono_right 5).intervalIntegrable
  have hint_pow : IntervalIntegrable (fun u : ℝ ↦ u ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1))
      volume 2 x :=
    ContinuousOn.intervalIntegrable fun u hu ↦ by
      rw [Set.uIcc_of_le hx] at hu
      exact ((Real.continuousAt_rpow_const u ((5 : ℝ) + 1)
        (Or.inl (by linarith [hu.1]))).div_const _).continuousWithinAt
  have hpow_ftc : (∫ u in (2 : ℝ)..x, u ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1)) =
      x ^ ((5 : ℝ) + 2) / (((5 : ℝ) + 1) * ((5 : ℝ) + 2)) - (2 : ℝ) ^ 7 / 42 := by
    rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 5 + 1))]
    norm_num; ring
  have hrew : (∫ u in (2 : ℝ)..x, (psiPow 5 u - u ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1))) - (-S_zero x) =
      ((∫ u in (2 : ℝ)..x, psiPow 5 u) -
        (x ^ ((5 : ℝ) + 2) / (((5 : ℝ) + 1) * ((5 : ℝ) + 2)) - S_zero x + residueTerm 5 x)) +
      residueTerm 5 x + (2 : ℝ) ^ 7 / 42 := by
    rw [intervalIntegral.integral_sub hint_psi hint_pow, hpow_ftc]; ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hbd
  rwa [hrew]

private lemma zetaZeroPosOrd_ge_thirteen (n : ℕ) : (13 : ℝ) ≤ Complex.zetaZeroPosOrd n := by
  rw [Complex.zetaZeroPosOrd_def]
  set i := (Complex.upperHalfZetaZeroEquivNat n).1
  set ρ := Complex.zetaZeroVal i
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have him_pos : 0 < ρ.im := (Complex.upperHalfZetaZeroEquivNat n).2
  by_cases hle : |ρ.im| ≤ 9019
  · have hρ1 : ρ ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h
      rw [Complex.one_re] at hre
      linarith [hstrip.1, hstrip.2.1]
    have hζ : riemannZeta ρ = 0 :=
      (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hstrip.1 hρ1).mp
        (Complex.zetaEntireCompletion_zetaZeroVal i)
    have h13 := (ExplicitPrimeAbundancy.riemannHypothesis_9019 hζ hstrip.1 hle).2
    rw [abs_of_pos him_pos] at h13
    exact h13.le
  · push Not at hle
    rw [abs_of_pos him_pos] at hle
    linarith

private lemma neg_two_re_exp_div_ge_half {γ θ : ℝ} (hγ : 13 ≤ γ) (hθ : |θ| ≤ 1 / 100) :
    (1 / 2 : ℝ) * (2 / (1 / 4 + γ ^ 2)) ≤
      -2 * (Complex.exp (Complex.I * (θ : ℂ)) /
        (((11 / 2 : ℂ) + (γ : ℂ) * Complex.I) * ((13 / 2 : ℂ) + (γ : ℂ) * Complex.I))).re := by
  set Dc : ℂ := ((11 / 2 : ℂ) + (γ : ℂ) * Complex.I) * ((13 / 2 : ℂ) + (γ : ℂ) * Complex.I)
  have hDc_re : Dc.re = 143 / 4 - γ ^ 2 := by
    dsimp only [Dc]
    simp only [Complex.mul_re, Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re,
      Complex.mul_im, Complex.add_im, Complex.div_ofNat_im, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hDc_im : Dc.im = 12 * γ := by
    dsimp only [Dc]
    simp only [Complex.mul_re, Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re,
      Complex.mul_im, Complex.add_im, Complex.div_ofNat_im, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hDc_ns : Complex.normSq Dc = (121 / 4 + γ ^ 2) * (169 / 4 + γ ^ 2) := by
    dsimp only [Dc]
    rw [Complex.normSq_mul, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.div_ofNat_im, Complex.ofReal_im,
      Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hexp_eq : Complex.exp (Complex.I * (θ : ℂ)) =
      ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hre_div : (Complex.exp (Complex.I * (θ : ℂ)) / Dc).re =
      (Real.cos θ * (143 / 4 - γ ^ 2) + Real.sin θ * (12 * γ)) /
        ((121 / 4 + γ ^ 2) * (169 / 4 + γ ^ 2)) := by
    rw [hexp_eq, Complex.div_re, hDc_re, hDc_im, hDc_ns]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, mul_zero, sub_zero, zero_add, mul_one]
    ring
  have hcos_eq : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.sin_sq_eq_half_sub (x := θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  have hsin_half_sq : Real.sin (θ / 2) ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by
    have h1 : |θ / 2| ≤ 1 / 200 := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
    have h2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := Real.sin_sq_le_sq
    have h3 : (θ / 2) ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by
      rw [← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact h2.trans h3
  have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos θ := by linarith
  have hsin_le : Real.sin θ ≤ 1 / 100 :=
    (abs_le.mp (Real.abs_sin_le_abs.trans hθ)).2
  have hnum_ge : (γ ^ 2 - 143 / 4) * (99 / 100) - 12 * γ * (1 / 100) ≤
      (γ ^ 2 - 143 / 4) * Real.cos θ - 12 * γ * Real.sin θ := by
    have h1 : 0 ≤ γ ^ 2 - 143 / 4 := by nlinarith
    have h2 : 0 ≤ 12 * γ := by linarith
    nlinarith
  have hpoly_nonneg : 0 ≤
      2 * ((γ ^ 2 - 143 / 4) * (99 / 100) - 12 * γ * (1 / 100)) * (1 / 4 + γ ^ 2) -
        (121 / 4 + γ ^ 2) * (169 / 4 + γ ^ 2) := by
    set u : ℝ := γ - 13
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hγ_eq : γ = u + 13 := by dsimp only [u]; ring
    have hpoly :
        2 * ((γ ^ 2 - 143 / 4) * (99 / 100) - 12 * γ * (1 / 100)) * (1 / 4 + γ ^ 2) -
          (121 / 4 + γ ^ 2) * (169 / 4 + γ ^ 2) =
        49 * u ^ 4 / 50 + 1268 * u ^ 3 / 25 + 84157 * u ^ 2 / 100 +
          119449 * u / 25 + 1627561 / 800 := by
      rw [hγ_eq]; ring
    rw [hpoly]
    positivity
  rw [hre_div]
  have hden_pos : 0 < (121 / 4 + γ ^ 2) * (169 / 4 + γ ^ 2) := by positivity
  have hq_pos : 0 < 1 / 4 + γ ^ 2 := by positivity
  calc (1 / 2 : ℝ) * (2 / (1 / 4 + γ ^ 2)) = 1 / (1 / 4 + γ ^ 2) := by ring
    _ ≤ (2 * ((γ ^ 2 - 143 / 4) * (99 / 100) - 12 * γ * (1 / 100))) /
          ((121 / 4 + γ ^ 2) * (169 / 4 + γ ^ 2)) := by
        rw [div_le_div_iff₀ hq_pos hden_pos]; linarith
    _ ≤ (2 * ((γ ^ 2 - 143 / 4) * Real.cos θ - 12 * γ * Real.sin θ)) /
          ((121 / 4 + γ ^ 2) * (169 / 4 + γ ^ 2)) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le
    _ = -2 * ((Real.cos θ * (143 / 4 - γ ^ 2) + Real.sin θ * (12 * γ)) /
          ((121 / 4 + γ ^ 2) * (169 / 4 + γ ^ 2))) := by ring

private lemma neg_two_re_exp_div_abs_le (γ y : ℝ) :
    |-2 * (Complex.exp (Complex.I * ((γ * y : ℝ) : ℂ)) /
      (((11 / 2 : ℂ) + (γ : ℂ) * Complex.I) * ((13 / 2 : ℂ) + (γ : ℂ) * Complex.I))).re| ≤
      2 / (1 / 4 + γ ^ 2) := by
  have hexp_norm : ‖Complex.exp (Complex.I * ((γ * y : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hden_ge : 1 / 4 + γ ^ 2 ≤
      ‖((11 / 2 : ℂ) + (γ : ℂ) * Complex.I) * ((13 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ := by
    have hns :
        ‖((11 / 2 : ℂ) + (γ : ℂ) * Complex.I) * ((13 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ ^ 2 =
        (121 / 4 + γ ^ 2) * (169 / 4 + γ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mul, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.add_im, Complex.div_ofNat_im, Complex.ofReal_im,
        Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have hsq : (1 / 4 + γ ^ 2) ^ 2 ≤
        ‖((11 / 2 : ℂ) + (γ : ℂ) * Complex.I) * ((13 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ ^ 2 := by
      rw [hns]; nlinarith [sq_nonneg γ]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) hsq
  have hre_le : |(Complex.exp (Complex.I * ((γ * y : ℝ) : ℂ)) /
      (((11 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
        ((13 / 2 : ℂ) + (γ : ℂ) * Complex.I))).re| ≤ 1 / (1 / 4 + γ ^ 2) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, hexp_norm]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge
  rw [abs_mul, abs_neg, abs_of_pos two_pos]
  calc 2 * |(Complex.exp (Complex.I * ((γ * y : ℝ) : ℂ)) /
        (((11 / 2 : ℂ) + (γ : ℂ) * Complex.I) *
          ((13 / 2 : ℂ) + (γ : ℂ) * Complex.I))).re|
      ≤ 2 * (1 / (1 / 4 + γ ^ 2)) := mul_le_mul_of_nonneg_left hre_le two_pos.le
    _ = 2 / (1 / 4 + γ ^ 2) := by ring

private lemma exists_large_x_neg_zeroSum_ge (hRH : RiemannHypothesis) (B : ℝ) :
    ∃ x : ℝ, max B 4 ≤ x ∧
      (21 / 1000 : ℝ) * x ^ (13 / 2 : ℝ) ≤
        - ∑' i : Complex.UpperHalfZetaZeroIdx,
          2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (5 : ℂ) + 1) /
            ((Complex.zetaZeroVal i.1 + 5) * (Complex.zetaZeroVal i.1 + 6))).re := by
  obtain ⟨K, hK_lt⟩ := (Complex.tendsto_zetaZeroTail_zero.eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 1000))).exists
  have hK_tail : Complex.zetaZeroTail K ≤ 1 / 1000 := hK_lt.le
  let M : ℕ := Nat.ceil (max (Real.log (max B 4)) 1)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hM_log : Real.log (max B 4) ≤ (M : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  obtain ⟨m, q, hq_pos, _, hm_bd⟩ := TauCeti.simultaneous_dirichlet
    (fun n : Fin K ↦ (M : ℝ) * Complex.zetaZeroPosOrd n.1 / (2 * Real.pi))
    (Q := 1000) (by norm_num)
  let y : ℝ := (M : ℝ) * (q : ℝ)
  let x : ℝ := Real.exp y
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
  have hy_ge : Real.log (max B 4) ≤ y := by
    calc Real.log (max B 4) ≤ (M : ℝ) := hM_log
      _ = (M : ℝ) * 1 := (mul_one _).symm
      _ ≤ (M : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_left hq_ge1 (by linarith)
  have hx_ge : max B 4 ≤ x := by
    have hmax_pos : 0 < max B 4 := lt_of_lt_of_le (by norm_num) (le_max_right B 4)
    calc max B 4 = Real.exp (Real.log (max B 4)) := (Real.exp_log hmax_pos).symm
      _ ≤ Real.exp y := Real.exp_le_exp.mpr hy_ge
  have hx_pos : 0 < x := Real.exp_pos y
  let g : ℕ → ℝ := fun n ↦
    -2 * (Complex.exp (Complex.I * ((Complex.zetaZeroPosOrd n * y : ℝ) : ℂ)) /
      (((11 / 2 : ℂ) + (Complex.zetaZeroPosOrd n : ℂ) * Complex.I) *
        ((13 / 2 : ℂ) + (Complex.zetaZeroPosOrd n : ℂ) * Complex.I))).re
  have hterm_eq : ∀ n : ℕ,
      -(2 * ((x : ℂ) ^ (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1 +
        (5 : ℂ) + 1) /
        ((Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1 + 5) *
          (Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1 + 6))).re) =
      x ^ (13 / 2 : ℝ) * g n := by
    intro n
    set z := Complex.zetaZeroVal (Complex.upperHalfZetaZeroEquivNat n).1
    set γ := Complex.zetaZeroPosOrd n
    have hre : z.re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH _
    have him : z.im = γ := (Complex.zetaZeroPosOrd_def n).symm
    have hz : z = (1 / 2 : ℂ) + (γ : ℂ) * Complex.I :=
      Complex.ext (by simp [hre]) (by simp [him])
    have hz5 : z + 5 = (11 / 2 : ℂ) + (γ : ℂ) * Complex.I := by rw [hz]; ring
    have hz6 : z + 6 = (13 / 2 : ℂ) + (γ : ℂ) * Complex.I := by rw [hz]; ring
    have hz51 : z + (5 : ℂ) + 1 = (13 / 2 : ℂ) + (γ : ℂ) * Complex.I := by rw [hz]; ring
    have hcpow : (x : ℂ) ^ (z + (5 : ℂ) + 1) =
        ((x ^ (13 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((γ * y : ℝ) : ℂ)) := by
      rw [hz51, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
        ← Complex.ofReal_log hx_pos.le]
      have hlogx : Real.log x = y := Real.log_exp y
      rw [hlogx, show (y : ℂ) * ((13 / 2 : ℂ) + (γ : ℂ) * Complex.I) =
          (((13 / 2 : ℝ) * y : ℝ) : ℂ) + Complex.I * ((γ * y : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp]
      congr 2
      rw [Real.rpow_def_of_pos hx_pos, hlogx, mul_comm]
    rw [hcpow, hz5, hz6, mul_div_assoc, Complex.re_ofReal_mul]
    dsimp only [g]; ring
  have hsum_dom : Summable (fun n : ℕ ↦ 2 / (1 / 4 + (Complex.zetaZeroPosOrd n) ^ 2)) :=
    (Complex.summable_inv_quarter_add_zetaZeroPosOrd_sq.mul_left 2).congr fun _ ↦ by ring
  have hg_sum : Summable g :=
    hsum_dom.of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs]; exact neg_two_re_exp_div_abs_le (Complex.zetaZeroPosOrd n) y
  have hsum_split : (∑' n : ℕ, g n) = (∑ n ∈ Finset.range K, g n) + ∑' n : ℕ, g (n + K) :=
    (hg_sum.sum_add_tsum_nat_add K).symm
  have hhead_ge : (22 / 1000 : ℝ) ≤ ∑ n ∈ Finset.range K, g n := by
    have hpt : ∀ n ∈ Finset.range K,
        (1 / 2 : ℝ) * (2 / (1 / 4 + (Complex.zetaZeroPosOrd n) ^ 2)) ≤ g n := by
      intro n hn
      have hn' : n < K := Finset.mem_range.mp hn
      set γ := Complex.zetaZeroPosOrd n
      set θ : ℝ := γ * y - 2 * Real.pi * (m ⟨n, hn'⟩ : ℝ)
      have hθ_bd : |θ| ≤ 1 / 100 := by
        have hdir := hm_bd ⟨n, hn'⟩
        have h2pi_pos : 0 < 2 * Real.pi := by positivity
        have hmul : (2 * Real.pi) * |(m ⟨n, hn'⟩ : ℝ) -
            ((M : ℝ) * γ / (2 * Real.pi)) * (q : ℝ)| ≤ (2 * Real.pi) * (1000 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hdir h2pi_pos.le
        have hdiff : (2 * Real.pi) * |(m ⟨n, hn'⟩ : ℝ) -
            ((M : ℝ) * γ / (2 * Real.pi)) * (q : ℝ)| = |θ| := by
          calc (2 * Real.pi) * |(m ⟨n, hn'⟩ : ℝ) -
                ((M : ℝ) * γ / (2 * Real.pi)) * (q : ℝ)|
              = |2 * Real.pi| * |(m ⟨n, hn'⟩ : ℝ) -
                  ((M : ℝ) * γ / (2 * Real.pi)) * (q : ℝ)| :=
                congrArg (· * _) (abs_of_pos h2pi_pos).symm
            _ = |(2 * Real.pi) * ((m ⟨n, hn'⟩ : ℝ) -
                  ((M : ℝ) * γ / (2 * Real.pi)) * (q : ℝ))| := (abs_mul _ _).symm
            _ = |θ| := by
                rw [abs_sub_comm]; congr 1; dsimp only [θ, y]; field_simp [Real.pi_ne_zero]
        rw [hdiff] at hmul
        exact hmul.trans (by linarith [Real.pi_lt_four])
      have hexp_shift : Complex.exp (Complex.I * ((γ * y : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) := by
        have heq : Complex.I * ((γ * y : ℝ) : ℂ) =
            Complex.I * (θ : ℂ) + (m ⟨n, hn'⟩ : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          dsimp only [θ]; push_cast; ring
        rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      dsimp only [g]
      rw [hexp_shift]
      exact neg_two_re_exp_div_ge_half (zetaZeroPosOrd_ge_thirteen n) hθ_bd
    have hsum_le := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum,
      show (∑ n ∈ Finset.range K, 2 / (1 / 4 + (Complex.zetaZeroPosOrd n) ^ 2)) =
        Complex.ramanujanTau - Complex.zetaZeroTail K by
        linarith [Complex.zetaZeroTail_eq_tau_sub_of_rh hRH K]] at hsum_le
    linarith [Complex.ramanujanTau_gt, hK_tail]
  have htail_ge : -(1 / 1000 : ℝ) ≤ ∑' n : ℕ, g (n + K) := by
    have hg_shift : Summable (fun n : ℕ ↦ g (n + K)) := (summable_nat_add_iff K).mpr hg_sum
    have hdom_shift : Summable (fun n : ℕ ↦ 2 / (1 / 4 + (Complex.zetaZeroPosOrd (n + K)) ^ 2)) :=
      (summable_nat_add_iff K).mpr hsum_dom
    have habs_tail : |∑' n : ℕ, g (n + K)| ≤ Complex.zetaZeroTail K := by
      rw [Complex.zetaZeroTail_def, ← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hg_shift.norm).trans ?_
      exact hg_shift.norm.tsum_le_tsum (fun n ↦ by
        rw [Real.norm_eq_abs]; exact neg_two_re_exp_div_abs_le _ y) hdom_shift
    linarith [(abs_le.mp habs_tail).1, hK_tail]
  have hg_tsum_ge : (21 / 1000 : ℝ) ≤ ∑' n : ℕ, g n := by linarith
  have hreindex :
      (- ∑' i : Complex.UpperHalfZetaZeroIdx,
        2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (5 : ℂ) + 1) /
          ((Complex.zetaZeroVal i.1 + 5) * (Complex.zetaZeroVal i.1 + 6))).re) =
      x ^ (13 / 2 : ℝ) * ∑' n : ℕ, g n := by
    rw [← Complex.upperHalfZetaZeroEquivNat.tsum_eq, ← tsum_neg, ← tsum_mul_left]
    exact tsum_congr hterm_eq
  refine ⟨x, hx_ge, ?_⟩
  rw [hreindex]
  exact (mul_le_mul_of_nonneg_right hg_tsum_ge (Real.rpow_nonneg hx_pos.le _)).trans_eq
    (mul_comm _ _)

/-- **Conditional RH refutation of Theorem 3 at $k = 5 \in (2.327, 10.32]$**
(`main.tex:71, 341–348`): assuming the Riemann Hypothesis, $\int_1^x (\pi_5(t) -
\pi(\lfloor t^6\rfloor_+))\,dt$ is positive for arbitrarily large $x$, refuting the forward claim
of Theorem 3 at $k = 5$. -/
theorem not_eventually_integral_piPow_sub_five_of_rh (hRH : RiemannHypothesis) :
    ¬ ∀ᶠ x : ℝ in atTop,
      (∫ t in (1 : ℝ)..x, (piPow 5 t - (Nat.primeCounting ⌊t ^ ((5 : ℝ) + 1)⌋₊ : ℝ))) < 0 := by
  intro hneg
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    (hneg.and ((integral_fpi_sub_approx_of_rh hRH).and (abs_integral_D_sub_zeroSum_le_of_rh hRH)))
  obtain ⟨x, hx_ge, hx_zero⟩ := exists_large_x_neg_zeroSum_ge hRH B
  have hxB : B ≤ x := (le_max_left B 4).trans hx_ge
  have hx4 : 4 ≤ x := (le_max_right B 4).trans hx_ge
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hx_pos : 0 < x := by linarith
  obtain ⟨hx_neg, h_fpi, h_J⟩ := hB x hxB
  have h_J_div : (∫ u in (2 : ℝ)..x, (psiPow 5 u - u ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1))) /
      Real.log x ≥ (20 / 1000 : ℝ) * (x ^ (13 / 2 : ℝ) / Real.log x) := by
    have h1 := (abs_le.mp h_J).1
    have h2 : (20 / 1000 : ℝ) * x ^ (13 / 2 : ℝ) ≤
        ∫ u in (2 : ℝ)..x, (psiPow 5 u - u ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1)) := by linarith
    calc (20 / 1000 : ℝ) * (x ^ (13 / 2 : ℝ) / Real.log x)
        = ((20 / 1000 : ℝ) * x ^ (13 / 2 : ℝ)) / Real.log x := by ring
      _ ≤ (∫ u in (2 : ℝ)..x, (psiPow 5 u - u ^ ((5 : ℝ) + 1) / ((5 : ℝ) + 1))) /
            Real.log x := div_le_div_of_nonneg_right h2 hlogx.le
  have h_fpi_lo : (19 / 1000 - 2 / 143 : ℝ) * (x ^ (13 / 2 : ℝ) / Real.log x) ≤
      ∫ t in (1 : ℝ)..x, (piPow 5 t - (Nat.primeCounting ⌊t ^ ((5 : ℝ) + 1)⌋₊ : ℝ)) := by
    have h1 := (abs_le.mp h_fpi).1
    linarith
  have hg_pos : 0 < x ^ (13 / 2 : ℝ) / Real.log x := by positivity
  have hcoeff_pos : (0 : ℝ) < 19 / 1000 - 2 / 143 := by norm_num
  have hpos : 0 < ∫ t in (1 : ℝ)..x,
      (piPow 5 t - (Nat.primeCounting ⌊t ^ ((5 : ℝ) + 1)⌋₊ : ℝ)) :=
    (mul_pos hcoeff_pos hg_pos).trans_le h_fpi_lo
  linarith

/-- **Unconditional refutation of Theorem 3's conclusion at $k = 5$** (`main.tex:71, 341–348`):
proved strictly under standard Lean axioms (`0` RH axioms, `0` RH hypotheses) by combining
`theorem3_converse` (eventual negativity implies RH) with
`not_eventually_integral_piPow_sub_five_of_rh`. -/
theorem not_theorem3_forward_five :
    ¬ ∀ᶠ x : ℝ in atTop,
      (∫ t in (1 : ℝ)..x, (piPow 5 t - (Nat.primeCounting ⌊t ^ ((5 : ℝ) + 1)⌋₊ : ℝ))) < 0 :=
  fun h ↦ not_eventually_integral_piPow_sub_five_of_rh (theorem3_converse (by norm_num) h) h

/-- **Explicit counterexample at $k = 5 \in (0, 10.32]$ to Theorem 3 (`main.tex:71`)**:
under the Riemann Hypothesis, the stated equivalence fails at $k = 5$. -/
theorem counterexample_theorem3_five (hRH : RiemannHypothesis) :
    ((0 : ℝ) < 5 ∧ (5 : ℝ) ≤ 1032 / 100) ∧
      ¬ (RiemannHypothesis ↔ ∀ᶠ x : ℝ in atTop,
        (∫ t in (1 : ℝ)..x, (piPow 5 t - (Nat.primeCounting ⌊t ^ ((5 : ℝ) + 1)⌋₊ : ℝ))) < 0) :=
  ⟨⟨by norm_num, by norm_num⟩, fun h ↦ not_theorem3_forward_five (h.mp hRH)⟩

end

end Papers.arxiv_2209_12845
