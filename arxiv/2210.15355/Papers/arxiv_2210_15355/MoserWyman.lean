module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheryl E. Praeger, Enoch Suleiman, "On the
   proportion of elements of prime order in finite symmetric groups", arXiv:2210.15355,
   https://arxiv.org/abs/2210.15355. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.Hayman
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2210_15355.Asymptotics

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Moser--Wyman Asymptotic Formula and Repaired $p = 2$ Correction

This module establishes the full Moser--Wyman asymptotic formula for the proportion $\rho_p(n)$
of elements of prime order $p$ in the finite symmetric group $S_n$
(`main.tex`, Section 1.1, lines 92--96, citing Moser and Wyman
`[MW, (3.41)]`) for all primes $p$:
- For every odd prime $p \ge 3$, $\rho_p^*(n) \sim \mathrm{moserWymanRHS}(p, n)$ and
  $\rho_p(n) \sim \mathrm{moserWymanRHS}(p, n)$, confirming the line-94 formula verbatim.
- For $p = 2$, $\rho_2^*(n) \sim e^{-1/4}\,\mathrm{moserWymanRHS}(2, n)$ and
  $\rho_2(n) \sim e^{-1/4}\,\mathrm{moserWymanRHS}(2, n)$, supplying the exact $e^{-1/4}$
  correction factor missing from line 94.
- Unified asymptotic for all primes $p$ and the exact Stirling-substituted forms.

## Main declarations

- `Papers.arxiv_2210_15355.isEquivalent_divPrimeOrderProp_moserWymanRHS_of_three_le`,
  `Papers.arxiv_2210_15355.isEquivalent_primeOrderProp_moserWymanRHS`:
  the Moser--Wyman asymptotic for $\rho_p^*(n)$ and $\rho_p(n)$ when $p \ge 3$.
- `Papers.arxiv_2210_15355.isEquivalent_divPrimeOrderProp_two_repaired`,
  `Papers.arxiv_2210_15355.isEquivalent_primeOrderProp_two_repaired`:
  the repaired Moser--Wyman asymptotic with factor $e^{-1/4}$ at $p = 2$.
- `Papers.arxiv_2210_15355.isEquivalent_primeOrderProp_moserWyman`:
  unified Moser--Wyman asymptotic for all primes $p$.
- `Papers.arxiv_2210_15355.isEquivalent_moserWymanRHS_stirling`,
  `Papers.arxiv_2210_15355.isEquivalent_primeOrderProp_stirling_of_three_le`,
  `Papers.arxiv_2210_15355.isEquivalent_primeOrderProp_two_stirling`:
  exact Stirling-substituted asymptotic formulas.

## Source correspondence

References `main.tex` (`arXiv:2210.15355v1`), Section 1.1
(`\label{sec:review}`, lines 92--96); see `Papers/arxiv_2210_15355/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2210_15355

open Filter Topology
open scoped Asymptotics PowerSeries

section AnalyticSetup

private noncomputable def divSeries (p : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun k ↦ (divPrimeOrderProp p k : ℝ)

private noncomputable def phi (p : ℕ) (z : ℂ) : ℂ :=
  z + z ^ p / (p : ℂ)

private lemma divSeries_onOpenDisc {p : ℕ} (hp : p.Prime) (R₀ : ℝ) :
    (divSeries p).OnOpenDisc R₀ := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr0 _
  rw [PowerSeries.isRestricted_iff']
  refine ((hasSum_divPrimeOrderProp_mul_pow hp r).summable.congr fun k ↦ ?_).tendsto_atTop_zero
  have hnn : 0 ≤ (divPrimeOrderProp p k : ℝ) := by exact_mod_cast divPrimeOrderProp_nonneg p k
  rw [divSeries, PowerSeries.coeff_mk, Real.norm_of_nonneg hnn]

private lemma divSeries_evalAt {p : ℕ} (hp : p.Prime) (z : ℂ) :
    (divSeries p).evalAt z = Complex.exp (phi p z) := by
  rw [PowerSeries.evalAt_def, phi, Complex.exp_add,
    ← (hasSum_divPrimeOrderProp_mul_pow_complex hp z).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp [divSeries, Algebra.smul_def]

private lemma analyticOnNhd_phi (p : ℕ) (s : Set ℂ) : AnalyticOnNhd ℂ (phi p) s := by
  have h : phi p = fun z : ℂ ↦ z + z ^ p * (p : ℂ)⁻¹ := by
    ext z; simp [phi, div_eq_mul_inv]
  rw [h]
  exact analyticOnNhd_id.add ((analyticOnNhd_id.pow p).mul analyticOnNhd_const)

private lemma phi_ofReal_im (p : ℕ) (x : ℝ) : (phi p x).im = 0 := by
  have h : phi p x = ((x + x ^ p / (p : ℝ) : ℝ) : ℂ) := by simp [phi]
  rw [h, Complex.ofReal_im]

private lemma phi_ofReal_re (p : ℕ) (x : ℝ) : (phi p x).re = x + x ^ p / (p : ℝ) := by
  have h : phi p x = ((x + x ^ p / (p : ℝ) : ℝ) : ℂ) := by simp [phi]
  rw [h, Complex.ofReal_re]

private lemma hasDerivAt_phi {p : ℕ} (hp : p.Prime) (z : ℂ) :
    HasDerivAt (phi p) (1 + z ^ (p - 1)) z := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow : HasDerivAt (fun w : ℂ ↦ w ^ p / (p : ℂ)) (z ^ (p - 1)) z := by
    convert (hasDerivAt_pow p z).div_const (p : ℂ) using 1
    field_simp [hp0]
  exact (hasDerivAt_id' z).add hpow

private lemma deriv_phi_eq {p : ℕ} (hp : p.Prime) :
    deriv (phi p) = fun z : ℂ ↦ 1 + z ^ (p - 1) :=
  funext fun z ↦ (hasDerivAt_phi hp z).deriv

private lemma hasDerivAt_deriv_phi {p : ℕ} (hp : p.Prime) (z : ℂ) :
    HasDerivAt (deriv (phi p)) (((p - 1 : ℕ) : ℂ) * z ^ (p - 2)) z := by
  rw [deriv_phi_eq hp]
  convert (hasDerivAt_const z (1 : ℂ)).add (hasDerivAt_pow (p - 1) z) using 1
  simp [Nat.sub_sub]

private lemma deriv_deriv_phi_eq {p : ℕ} (hp : p.Prime) :
    deriv (deriv (phi p)) = fun z : ℂ ↦ ((p - 1 : ℕ) : ℂ) * z ^ (p - 2) :=
  funext fun z ↦ (hasDerivAt_deriv_phi hp z).deriv

private lemma iteratedDeriv_three_phi_eq {p : ℕ} (hp : p.Prime) :
    iteratedDeriv 3 (phi p) =
      fun z : ℂ ↦ ((p - 1 : ℕ) : ℂ) * ((p - 2 : ℕ) : ℂ) * z ^ (p - 3) := by
  ext z
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_phi_eq hp]
  have hd : HasDerivAt (fun w : ℂ ↦ ((p - 1 : ℕ) : ℂ) * w ^ (p - 2))
      (((p - 1 : ℕ) : ℂ) * ((p - 2 : ℕ) : ℂ) * z ^ (p - 3)) z := by
    convert (hasDerivAt_pow (p - 2) z).const_mul ((p - 1 : ℕ) : ℂ) using 1
    simp [Nat.sub_sub, mul_assoc]
  exact hd.deriv

private lemma tiltedMean_phi_re {p : ℕ} (hp : p.Prime) (r : ℝ) :
    r * (deriv (phi p) r).re = r + r ^ p := by
  have hp1 : p - 1 + 1 = p := by have := hp.two_le; omega
  rw [deriv_phi_eq hp, Complex.add_re, Complex.one_re, ← Complex.ofReal_pow, Complex.ofReal_re,
    mul_add, mul_one, ← pow_succ', hp1]

private lemma tiltedVar_phi_re {p : ℕ} (hp : p.Prime) (r : ℝ) :
    r * (deriv (phi p) r).re + r ^ 2 * (deriv (deriv (phi p)) r).re = r + (p : ℝ) * r ^ p := by
  have hp2 := hp.two_le
  have hp_sub : 2 + (p - 2) = p := by omega
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    simp only [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [tiltedMean_phi_re hp, deriv_deriv_phi_eq hp]
  dsimp only
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
    hcast]
  calc r + r ^ p + r ^ 2 * (((p : ℝ) - 1) * r ^ (p - 2))
    _ = r + r ^ p + ((p : ℝ) - 1) * (r ^ 2 * r ^ (p - 2)) := by ring
    _ = r + r ^ p + ((p : ℝ) - 1) * r ^ p := by rw [← pow_add, hp_sub]
    _ = r + (p : ℝ) * r ^ p := by ring

private lemma norm_iteratedDeriv_three_phi_circle_le {p : ℕ} (hp : p.Prime) {r : ℝ}
    (hr1 : 1 ≤ r) (θ : ℝ) :
    ‖iteratedDeriv 3 (fun t : ℝ ↦ phi p ((r : ℂ) * Complex.exp (Complex.I * t))) θ‖ ≤
      ((p : ℝ) ^ 2 + 1) * r ^ p := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hp2 := hp.two_le
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hznorm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_I_mul_ofReal,
      mul_one]
  have hd1 : ‖deriv (phi p) z‖ ≤ 2 * r ^ (p - 1) := by
    rw [deriv_phi_eq hp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow, hznorm]
    have h1 : 1 ≤ r ^ (p - 1) := one_le_pow₀ hr1
    linarith
  have hd2 : ‖deriv (deriv (phi p)) z‖ = ((p - 1 : ℕ) : ℝ) * r ^ (p - 2) := by
    rw [deriv_deriv_phi_eq hp, norm_mul, Complex.norm_natCast, norm_pow, hznorm]
  have hd3 : r ^ 3 * ‖iteratedDeriv 3 (phi p) z‖ ≤
      ((p - 1 : ℕ) : ℝ) * ((p - 2 : ℕ) : ℝ) * r ^ p := by
    rw [iteratedDeriv_three_phi_eq hp, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_natCast, norm_pow, hznorm]
    rcases eq_or_lt_of_le hp2 with rfl | hp3
    · simp
    · have hp_sub : 3 + (p - 3) = p := by omega
      calc r ^ 3 * (((p - 1 : ℕ) : ℝ) * ((p - 2 : ℕ) : ℝ) * r ^ (p - 3))
        _ = ((p - 1 : ℕ) : ℝ) * ((p - 2 : ℕ) : ℝ) * (r ^ 3 * r ^ (p - 3)) := by ring
        _ = ((p - 1 : ℕ) : ℝ) * ((p - 2 : ℕ) : ℝ) * r ^ p := by rw [← pow_add, hp_sub]
        _ ≤ ((p - 1 : ℕ) : ℝ) * ((p - 2 : ℕ) : ℝ) * r ^ p := le_rfl
  have hb := PowerSeries.norm_iteratedDeriv_three_comp_circle_le
    (analyticOnNhd_phi p _) hr0 (lt_add_one r) θ
  have hp_sub1 : p - 1 + 1 = p := by omega
  have hp_sub2 : 2 + (p - 2) = p := by omega
  have hc1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    simp only [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hc2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub hp2
  calc ‖iteratedDeriv 3 (fun t : ℝ ↦ phi p ((r : ℂ) * Complex.exp (Complex.I * t))) θ‖
    _ ≤ r * ‖deriv (phi p) z‖ + 3 * r ^ 2 * ‖deriv (deriv (phi p)) z‖ +
          r ^ 3 * ‖iteratedDeriv 3 (phi p) z‖ := hb
    _ ≤ r * (2 * r ^ (p - 1)) + 3 * r ^ 2 * (((p - 1 : ℕ) : ℝ) * r ^ (p - 2)) +
          ((p - 1 : ℕ) : ℝ) * ((p - 2 : ℕ) : ℝ) * r ^ p := by rw [hd2]; gcongr
    _ = 2 * (r * r ^ (p - 1)) + 3 * ((p - 1 : ℕ) : ℝ) * (r ^ 2 * r ^ (p - 2)) +
          ((p - 1 : ℕ) : ℝ) * ((p - 2 : ℕ) : ℝ) * r ^ p := by ring
    _ = (2 + 3 * ((p - 1 : ℕ) : ℝ) + ((p - 1 : ℕ) : ℝ) * ((p - 2 : ℕ) : ℝ)) * r ^ p := by
          rw [← pow_succ', hp_sub1, ← pow_add, hp_sub2]; ring
    _ = ((p : ℝ) ^ 2 + 1) * r ^ p := by rw [hc1, hc2]; ring

private lemma phi_circle_re_sub_re {p : ℕ} (hp : p.Prime) (r θ : ℝ) :
    (phi p ((r : ℂ) * Complex.exp (Complex.I * θ))).re - (phi p r).re =
      -(r * (1 - Real.cos θ) + (r ^ p / (p : ℝ)) * (1 - Real.cos ((p : ℝ) * θ))) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 : ((r : ℂ) * Complex.exp (Complex.I * θ)).re = r * Real.cos θ := by
    rw [Complex.re_ofReal_mul, mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_re]
  have h2 : (((r : ℂ) * Complex.exp (Complex.I * θ)) ^ p).re = r ^ p * Real.cos ((p : ℝ) * θ) := by
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      show (p : ℂ) * (Complex.I * (θ : ℂ)) = (((p : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [phi, Complex.add_re, h1, ← Complex.ofReal_natCast, div_eq_mul_inv,
    ← Complex.ofReal_inv, Complex.re_mul_ofReal, h2, phi_ofReal_re]
  field_simp [hp0]
  ring

private lemma one_sub_cos_ge_mul_sq {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ := by
  have hsin_sq : (2 / Real.pi * (|θ| / 2)) ^ 2 ≤ Real.sin (|θ| / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (Real.mul_le_sin (by positivity : 0 ≤ |θ| / 2) (by linarith)) 2
  have hcos_eq : 1 - Real.cos θ = 2 * Real.sin (|θ| / 2) ^ 2 := by
    rw [← Real.cos_abs θ]
    have h2 := Real.cos_two_mul' (|θ| / 2)
    rw [show 2 * (|θ| / 2) = |θ| by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (|θ| / 2)]
  have heq : (2 / Real.pi ^ 2) * θ ^ 2 = 2 * (2 / Real.pi * (|θ| / 2)) ^ 2 := by
    rw [mul_pow, div_pow, div_pow, sq_abs]
    field_simp [Real.pi_ne_zero]
  linarith

end AnalyticSetup

section StirlingAndPrimeReduction

private lemma isEquivalent_factorial_stirling :
    (fun n : ℕ ↦ (n.factorial : ℝ)) ~[atTop] fun n : ℕ ↦
      Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have ht := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)
  rw [div_self hpi] at ht
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr (ht.congr' ?_)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [Pi.div_apply, Stirling.stirlingSeq]
    rw [show 2 * Real.pi * (n : ℝ) = Real.pi * (2 * (n : ℝ)) by ring,
      Real.sqrt_mul Real.pi_pos.le]
    field_simp [hpi, (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (n : ℝ))).ne',
      (div_pos hn0 (Real.exp_pos 1)).ne']

/-- **Stirling-substituted form of the Moser--Wyman right-hand side** (`main.tex`, Section 1.1,
line 96): for every prime $p$,
$$\mathrm{moserWymanRHS}(p, n) \sim
\frac{\exp(n/p + n^{1/p})}{\sqrt{2\pi p n}}\, n^{-n/p}.$$ -/
theorem isEquivalent_moserWymanRHS_stirling {p : ℕ} (hp : p.Prime) :
    moserWymanRHS p ~[atTop] fun n : ℕ ↦
      Real.exp ((n : ℝ) / p + (n : ℝ) ^ ((p : ℝ)⁻¹)) /
        Real.sqrt (2 * Real.pi * p * n) * (n : ℝ) ^ (-(n : ℝ) / p) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hfac := isEquivalent_factorial_stirling.inv
  have hconst : (fun _ : ℕ ↦ (Real.sqrt p)⁻¹) ~[atTop] fun _ : ℕ ↦ (Real.sqrt p)⁻¹ :=
    Asymptotics.IsEquivalent.refl
  have hrest : (fun n : ℕ ↦ ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * (1 - (p : ℝ)⁻¹)) *
        Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * (1 - (p : ℝ)⁻¹)) *
        Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹) := Asymptotics.IsEquivalent.refl
  have h0 : moserWymanRHS p =ᶠ[atTop] fun n : ℕ ↦
      (Real.sqrt p)⁻¹ * ((n.factorial : ℝ))⁻¹ *
        (((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * (1 - (p : ℝ)⁻¹)) *
          Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹)) :=
    Eventually.of_forall fun n ↦ by simp only [moserWymanRHS_def, mul_inv, mul_assoc]
  refine (h0.isEquivalent.trans ((hconst.mul hfac).mul hrest)).trans
    (EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt : Real.sqrt p * Real.sqrt (2 * Real.pi * n) = Real.sqrt (2 * Real.pi * p * n) := by
    rw [← Real.sqrt_mul hp_pos.le]
    congr 1; ring
  have hpow : (((n : ℝ) / Real.exp 1) ^ n)⁻¹ *
      ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * (1 - (p : ℝ)⁻¹)) =
      Real.exp ((n : ℝ) / p) * (n : ℝ) ^ (-(n : ℝ) / p) := by
    rw [show (n : ℝ) * (1 - (p : ℝ)⁻¹) = (n : ℝ) - (n : ℝ) / p by ring,
      Real.rpow_sub (div_pos hn0 (Real.exp_pos 1)), Real.rpow_natCast,
      Real.div_rpow hn0.le (Real.exp_pos 1).le, neg_div, Real.rpow_neg hn0.le,
      ← Real.exp_mul 1 ((n : ℝ) / p), one_mul]
    field_simp [((div_pos hn0 (Real.exp_pos 1)).ne'),
      (Real.rpow_pos_of_pos hn0 _).ne', (Real.exp_pos _).ne']
  simp only [Pi.mul_apply, Pi.inv_apply]
  calc (Real.sqrt p)⁻¹ * (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n)⁻¹ *
        (((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * (1 - (p : ℝ)⁻¹)) * Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹))
    _ = ((Real.sqrt p * Real.sqrt (2 * Real.pi * n))⁻¹) *
          ((((n : ℝ) / Real.exp 1) ^ n)⁻¹ *
            ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * (1 - (p : ℝ)⁻¹))) *
          Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹) := by rw [mul_inv]; ring
    _ = (Real.sqrt (2 * Real.pi * p * n))⁻¹ * (Real.exp ((n : ℝ) / p) * (n : ℝ) ^ (-(n : ℝ) / p)) *
          Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹) := by rw [hsqrt, hpow]
    _ = (Real.exp ((n : ℝ) / p) * Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹)) /
          Real.sqrt (2 * Real.pi * p * n) * (n : ℝ) ^ (-(n : ℝ) / p) := by ring
    _ = Real.exp ((n : ℝ) / p + (n : ℝ) ^ ((p : ℝ)⁻¹)) /
          Real.sqrt (2 * Real.pi * p * n) * (n : ℝ) ^ (-(n : ℝ) / p) := by rw [← Real.exp_add]

private lemma tendsto_inv_factorial_div_moserWymanRHS {p : ℕ} (hp : p.Prime) :
    Tendsto (fun n : ℕ ↦ ((n.factorial : ℝ))⁻¹ / moserWymanRHS p n) atTop (𝓝 0) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have htop : Tendsto (fun n : ℕ ↦ Real.sqrt p * Real.exp 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.sqrt p * Real.exp 1)).div_atTop
      tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [moserWymanRHS_def]
    positivity
  · filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil (Real.exp 1) + 1))] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hceil : Nat.ceil (Real.exp 1) ≤ n := by
      have h1 := le_trans (le_max_right 2 (Nat.ceil (Real.exp 1) + 1)) hn
      omega
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hne1 : (1 : ℝ) ≤ (n : ℝ) / Real.exp 1 := by
      rw [one_le_div (Real.exp_pos 1)]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hexp1 : (1 : ℝ) ≤ (n : ℝ) * (1 - (p : ℝ)⁻¹) := by
      have hp_inv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
      have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      nlinarith
    have hpow_ge : (n : ℝ) / Real.exp 1 ≤ ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * (1 - (p : ℝ)⁻¹)) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hne1 hexp1
    have hexp_ge : 1 ≤ Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹) := Real.one_le_exp (by positivity)
    have hprod_ge : (n : ℝ) / Real.exp 1 ≤
        ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * (1 - (p : ℝ)⁻¹)) * Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹) := by
      nlinarith [div_pos hn0 (Real.exp_pos 1)]
    rw [moserWymanRHS_def, mul_inv]
    have hsimp : ((n.factorial : ℝ))⁻¹ /
        ((Real.sqrt p)⁻¹ * ((n.factorial : ℝ))⁻¹ *
          ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * (1 - (p : ℝ)⁻¹)) * Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹)) =
        Real.sqrt p / (((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * (1 - (p : ℝ)⁻¹)) *
          Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹)) := by
      field_simp [(Real.sqrt_pos.mpr hp_pos).ne', hfac_ne,
        (Real.rpow_pos_of_pos (div_pos hn0 (Real.exp_pos 1)) _).ne', (Real.exp_pos _).ne']
    rw [hsimp, div_le_div_iff₀ (by positivity) hn0]
    have hmul_ge : (n : ℝ) ≤ Real.exp 1 *
        (((n : ℝ) / Real.exp 1) ^ ((n : ℝ) * (1 -
          (p : ℝ)⁻¹)) * Real.exp ((n : ℝ) ^ (p : ℝ)⁻¹)) := by
      have h1 := mul_le_mul_of_nonneg_left hprod_ge (Real.exp_pos 1).le
      rwa [mul_div_cancel₀ _ (Real.exp_pos 1).ne'] at h1
    nlinarith [Real.sqrt_pos.mpr hp_pos]

private lemma isEquivalent_primeOrderProp_of_divPrimeOrderProp {p : ℕ} (hp : p.Prime) {c : ℝ}
    (hc : 0 < c)
    (hdiv : (fun n : ℕ ↦ (divPrimeOrderProp p n : ℝ)) ~[atTop]
      fun n : ℕ ↦ c * moserWymanRHS p n) :
    (fun n : ℕ ↦ (primeOrderProp p n : ℝ)) ~[atTop]
      fun n : ℕ ↦ c * moserWymanRHS p n := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hz : ∀ᶠ n : ℕ in atTop, c * moserWymanRHS p n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [moserWymanRHS_def]
    positivity
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp hdiv
  have h2 := (tendsto_inv_factorial_div_moserWymanRHS hp).const_mul c⁻¹
  rw [mul_zero] at h2
  refine (Asymptotics.isEquivalent_iff_tendsto_one hz).mpr ?_
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  simp only [Pi.div_apply]
  have hcast : (divPrimeOrderProp p n : ℝ) = ((n.factorial : ℝ))⁻¹ + (primeOrderProp p n : ℝ) := by
    have hq := congrArg (Rat.cast (K := ℝ))
      (divPrimeOrderProp_eq_inv_factorial_add_primeOrderProp hp n)
    simpa using hq
  rw [hcast]
  field_simp [hc.ne']
  ring

end StirlingAndPrimeReduction

section OddPrimesMoserWyman

private lemma oddPrime_minor_arc_decay {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ, (n : ℝ) ^ (-(2 / 5 : ℝ)) ≤ |θ| → |θ| ≤ Real.pi →
      Real.sqrt ((n : ℝ) ^ ((p : ℝ)⁻¹) + (p : ℝ) * n) *
        Real.exp ((phi p ((((n : ℝ) ^ ((p : ℝ)⁻¹) : ℝ) : ℂ) *
            Complex.exp (Complex.I * θ))).re -
          (phi p (((n : ℝ) ^ ((p : ℝ)⁻¹) : ℝ) : ℂ)).re) ≤ ε := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  let c₁ : ℝ := 2 * (p : ℝ) / Real.pi ^ 2
  let c₂ : ℝ := 2 / (p : ℝ) ^ 2
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have ht1 : Tendsto (fun u : ℝ ↦ Real.sqrt ((p : ℝ) + 1) * u ^ 3 * Real.exp (-c₁ * u))
      atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (tendsto_id.const_mul_atTop hc₁)).const_mul (Real.sqrt ((p : ℝ) + 1) * (c₁⁻¹) ^ 3)
    rw [mul_zero] at h
    refine h.congr fun u ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [mul_pow, neg_mul]
    field_simp [hc₁.ne']
  have ht2 : Tendsto (fun u : ℝ ↦ Real.sqrt ((p : ℝ) + 1) * u ^ p * Real.exp (-c₂ * u))
      atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp
      (tendsto_id.const_mul_atTop hc₂)).const_mul (Real.sqrt ((p : ℝ) + 1) * (c₂⁻¹) ^ p)
    rw [mul_zero] at h
    refine h.congr fun u ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [mul_pow, neg_mul, inv_pow]
    have hcancel : (c₂ ^ p)⁻¹ * c₂ ^ p = 1 := inv_mul_cancel₀ (pow_ne_zero p hc₂.ne')
    calc Real.sqrt ((p : ℝ) + 1) * (c₂ ^ p)⁻¹ * (c₂ ^ p * u ^ p * Real.exp (-(c₂ * u)))
      _ = Real.sqrt ((p : ℝ) + 1) * ((c₂ ^ p)⁻¹ * c₂ ^ p) * u ^ p * Real.exp (-(c₂ * u)) := by ring
      _ = Real.sqrt ((p : ℝ) + 1) * u ^ p * Real.exp (-(c₂ * u)) := by rw [hcancel, mul_one]
  filter_upwards [eventually_ge_atTop 1,
    ((ht1.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5))).comp
      tendsto_natCast_atTop_atTop).eventually (Metric.ball_mem_nhds 0 hε),
    ((ht2.comp (tendsto_rpow_atTop (inv_pos.mpr hp_pos))).comp
      tendsto_natCast_atTop_atTop).eventually (Metric.ball_mem_nhds 0 hε)] with
    n hn hball1 hball2 θ hθ₀ hθpi
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  set r : ℝ := (n : ℝ) ^ ((p : ℝ)⁻¹)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0 _
  have hrp : r ^ p = n := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  have hr_le_n : r ≤ n := by
    dsimp only [r]
    nth_rw 2 [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1
      (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le))
  have hsqrt_b : Real.sqrt (r + (p : ℝ) * n) ≤ Real.sqrt ((p : ℝ) + 1) * Real.sqrt n := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [phi_circle_re_sub_re hp r θ]
  by_cases hsplit : |θ| ≤ Real.pi / (p : ℝ)
  · have hpθ : |(p : ℝ) * θ| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos hp_pos]
      exact (mul_le_mul_of_nonneg_left hsplit hp_pos.le).trans_eq (mul_div_cancel₀ _ hp_pos.ne')
    have hcos_p : (2 / Real.pi ^ 2) * ((p : ℝ) * θ) ^ 2 ≤ 1 - Real.cos ((p : ℝ) * θ) :=
      one_sub_cos_ge_mul_sq hpθ
    have hθ_sq : ((n : ℝ) ^ (-(2 / 5 : ℝ))) ^ 2 ≤ θ ^ 2 := by
      rw [← sq_abs θ]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) hθ₀ 2
    have hcos_nonneg : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
    have hexp_arg : -(r * (1 - Real.cos θ) + (r ^ p / (p : ℝ)) * (1 - Real.cos ((p : ℝ) * θ))) ≤
        -c₁ * (n : ℝ) ^ (1 / 5 : ℝ) := by
      have hterm1 : 0 ≤ r * (1 - Real.cos θ) := mul_nonneg hr0.le hcos_nonneg
      have hterm2 : c₁ * (n : ℝ) ^ (1 / 5 : ℝ) ≤
        (r ^ p / (p : ℝ)) * (1 - Real.cos ((p : ℝ) * θ)) := by
        calc c₁ * (n : ℝ) ^ (1 / 5 : ℝ)
          _ = ((n : ℝ) / (p : ℝ)) * ((2 / Real.pi ^ 2) * ((p : ℝ) * (n : ℝ) ^ (-(2 / 5 : ℝ))) ^ 2)
            := by
                dsimp only [c₁]
                rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(2 / 5 : ℝ))) 2,
                  ← Real.rpow_mul hn0.le]
                have hpow_eq : (n : ℝ) * (n : ℝ) ^ (-(2 / 5 : ℝ) * (2 : ℕ)) =
                  (n : ℝ) ^ (1 / 5 : ℝ) := by
                  nth_rw 1 [← Real.rpow_one (n : ℝ)]
                  rw [← Real.rpow_add hn0]
                  norm_num
                calc 2 * (p : ℝ) / Real.pi ^ 2 * (n : ℝ) ^ (1 / 5 : ℝ)
                  _ = 2 * (p : ℝ) / Real.pi ^ 2 * ((n : ℝ) * (n : ℝ) ^ (-(2 / 5 : ℝ) * (2 : ℕ)))
                    := by
                        rw [hpow_eq]
                  _ = (n : ℝ) / (p : ℝ) * (2 / Real.pi ^ 2 * ((p : ℝ) ^ 2 *
                        (n : ℝ) ^ (-(2 / 5 : ℝ) * (2 : ℕ)))) := by field_simp [hp_pos.ne']
          _ ≤ (r ^ p / (p : ℝ)) * ((2 / Real.pi ^ 2) * ((p : ℝ) * θ) ^ 2) := by
                rw [hrp, show ((p : ℝ) * θ) ^ 2 = ((p : ℝ) * |θ|) ^ 2 by
                  rw [mul_pow, ← sq_abs θ, ← mul_pow]]
                gcongr
          _ ≤ (r ^ p / (p : ℝ)) * (1 - Real.cos ((p : ℝ) * θ)) := by gcongr
      linarith
    have hsqrt_le : Real.sqrt (r + (p : ℝ) * n) ≤
        Real.sqrt ((p : ℝ) + 1) * ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 3 := by
      refine hsqrt_b.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 5 : ℝ)) 3,
        ← Real.rpow_mul hn0.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    simp only [Function.comp_apply, Real.dist_eq, sub_zero] at hball1
    rw [abs_of_pos (by positivity)] at hball1
    exact (mul_le_mul hsqrt_le (Real.exp_le_exp.mpr hexp_arg)
      (Real.exp_pos _).le (by positivity)).trans hball1.le
  · push Not at hsplit
    have hcos_1 : c₂ ≤ 1 - Real.cos θ := by
      have hsq : (Real.pi / (p : ℝ)) ^ 2 ≤ θ ^ 2 := by
        rw [← sq_abs θ]
        exact pow_le_pow_left₀ (by positivity) hsplit.le 2
      have h2 := (mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 / Real.pi ^ 2)).trans
        (one_sub_cos_ge_mul_sq hθpi)
      have heq : (2 / Real.pi ^ 2) * (Real.pi / (p : ℝ)) ^ 2 = c₂ := by
        dsimp only [c₂]; field_simp [Real.pi_ne_zero, hp_pos.ne']
      linarith
    have hcos_p_nonneg : 0 ≤ 1 - Real.cos ((p : ℝ) * θ) := sub_nonneg.mpr (Real.cos_le_one _)
    have hexp_arg : -(r * (1 - Real.cos θ) + (r ^ p / (p : ℝ)) * (1 - Real.cos ((p : ℝ) * θ))) ≤
        -c₂ * r := by
      have hterm1 : c₂ * r ≤ r * (1 - Real.cos θ) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcos_1 hr0.le
      have hterm2 : 0 ≤ (r ^ p / (p : ℝ)) * (1 - Real.cos ((p : ℝ) * θ)) := by
        rw [hrp]; positivity
      linarith
    have hsqrt_le : Real.sqrt (r + (p : ℝ) * n) ≤ Real.sqrt ((p : ℝ) + 1) * r ^ p := by
      refine hsqrt_b.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      rw [hrp]
      exact Real.sqrt_le_iff.mpr ⟨hn0.le, by nlinarith⟩
    simp only [Function.comp_apply, Real.dist_eq, sub_zero] at hball2
    rw [abs_of_pos (by positivity)] at hball2
    exact (mul_le_mul hsqrt_le (Real.exp_le_exp.mpr hexp_arg)
      (Real.exp_pos _).le (by positivity)).trans hball2.le

private lemma isEquivalent_divPrimeOrderProp_saddle_of_three_le {p : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) :
    (fun n : ℕ ↦ (divPrimeOrderProp p n : ℝ)) ~[atTop] fun n : ℕ ↦
      Real.exp ((n : ℝ) ^ ((p : ℝ)⁻¹) + (n : ℝ) / p) /
        Real.sqrt (2 * Real.pi * ((n : ℝ) ^ ((p : ℝ)⁻¹) + p * n)) *
        (((n : ℝ) ^ ((p : ℝ)⁻¹)) ^ n)⁻¹ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((p : ℝ)⁻¹)
  let θ₀ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 / 5 : ℝ))
  let M₃ : ℕ → ℝ := fun n ↦ ((p : ℝ) ^ 2 + 1) * (n : ℝ)
  have hr_pos : ∀ᶠ n : ℕ in atTop, 0 < r n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hrp : ∀ᶠ n : ℕ in atTop, r n ^ p = n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  have hba : ∀ᶠ n : ℕ in atTop,
      r n * (deriv (phi p) (r n)).re = r n + (n : ℝ) ∧
      r n * (deriv (phi p) (r n)).re + r n ^ 2 * (deriv (deriv (phi p)) (r n)).re =
        r n + (p : ℝ) * n := by
    filter_upwards [hrp] with n hrpn
    exact ⟨by rw [tiltedMean_phi_re hp, hrpn], by rw [tiltedVar_phi_re hp, hrpn]⟩
  have hmain := PowerSeries.isEquivalent_coeff_seq_of_exp_analytic
    (f := fun _ ↦ divSeries p) (φ := fun _ ↦ phi p)
    (R₀ := fun n ↦ r n + 1) (r := r) (θ₀ := θ₀) (M₃ := M₃)
    (Eventually.of_forall fun n ↦ divSeries_onOpenDisc hp (r n + 1))
    hr_pos
    (Eventually.of_forall fun _ ↦ lt_add_one _)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)).trans_lt
        (by linarith [Real.two_le_pi]))
    (Eventually.of_forall fun _ ↦ analyticOnNhd_phi p _)
    (Eventually.of_forall fun _ z _ ↦ divSeries_evalAt hp z)
    (Eventually.of_forall fun _ x _ ↦ phi_ofReal_im p x)
    (by
      filter_upwards [eventually_ge_atTop 1, hr_pos, hba] with n hn hrn ⟨_, hb⟩
      rw [hb]; positivity)
    (by
      have htop : Tendsto (fun n : ℕ ↦ (p : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
          tendsto_natCast_atTop_atTop).const_mul (p : ℝ)⁻¹
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
      · filter_upwards [eventually_ge_atTop 1, hr_pos, hba] with n hn hrn ⟨_, hb⟩
        rw [hb]; positivity
      · filter_upwards [eventually_ge_atTop 1, hr_pos, hba] with n hn hrn ⟨ha, hb⟩
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
        rw [hb, ha, add_sub_cancel_right]
        have hnum : (r n) ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
          dsimp only [r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          rw [Nat.cast_ofNat, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp3r
        have hden : (p : ℝ) * (n : ℝ) ≤ r n + (p : ℝ) * n := by linarith
        calc (r n) ^ 2 / (r n + (p : ℝ) * n)
          _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) / ((p : ℝ) * (n : ℝ)) :=
                div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = (p : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
                have hpow : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
                  nth_rw 2 [← Real.rpow_one (n : ℝ)]
                  rw [← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
                  norm_num
                calc (n : ℝ) ^ (2 / 3 : ℝ) / ((p : ℝ) * (n : ℝ))
                  _ = (p : ℝ)⁻¹ * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ)⁻¹) := by
                    field_simp [hp_pos.ne', hn0.ne']
                  _ = (p : ℝ)⁻¹ * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hpow])
    (by
      have htop : Tendsto (fun n : ℕ ↦ Real.sqrt p * (n : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
          tendsto_natCast_atTop_atTop).const_mul_atTop (Real.sqrt_pos.mpr hp_pos)
      refine tendsto_atTop_mono' atTop ?_ htop
      filter_upwards [eventually_ge_atTop 1, hr_pos, hba] with n hn hrn ⟨_, hb⟩
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
      rw [hb]
      have hsb : Real.sqrt p * Real.sqrt n ≤ Real.sqrt (r n + (p : ℝ) * n) := by
        rw [← Real.sqrt_mul hp_pos.le]
        exact Real.sqrt_le_sqrt (by linarith)
      calc Real.sqrt p * (n : ℝ) ^ (1 / 10 : ℝ)
        _ = θ₀ n * (Real.sqrt p * Real.sqrt n) := by
              dsimp only [θ₀]
              rw [Real.sqrt_eq_rpow (n : ℝ)]
              have hpow : (n : ℝ) ^ (-(2 / 5 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 2) =
                  (n : ℝ) ^ (1 / 10 : ℝ) := by
                rw [← Real.rpow_add hn0]; norm_num
              calc Real.sqrt p * (n : ℝ) ^ (1 / 10 : ℝ)
                _ = Real.sqrt p * ((n : ℝ) ^ (-(2 / 5 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
                      rw [hpow]
                _ = (n : ℝ) ^ (-(2 / 5 : ℝ)) * (Real.sqrt p * (n : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ θ₀ n * Real.sqrt (r n + (p : ℝ) * n) :=
              mul_le_mul_of_nonneg_left hsb (Real.rpow_nonneg hn0.le _))
    (by
      filter_upwards [eventually_ge_atTop 1, hrp] with n hn hrpn θ _
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hr1 : 1 ≤ r n := Real.one_le_rpow hn1 (by positivity)
      calc ‖iteratedDeriv 3 (fun t : ℝ ↦ phi p ((r n : ℂ) * Complex.exp (Complex.I * t))) θ‖
        _ ≤ ((p : ℝ) ^ 2 + 1) * r n ^ p := norm_iteratedDeriv_three_phi_circle_le hp hr1 θ
        _ = M₃ n := by dsimp only [M₃]; rw [hrpn])
    (by
      have htop : Tendsto (fun n : ℕ ↦ ((p : ℝ) ^ 2 + 1) * (n : ℝ) ^ (-(1 / 5 : ℝ)))
          atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
          tendsto_natCast_atTop_atTop).const_mul ((p : ℝ) ^ 2 + 1)
      refine htop.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp only [θ₀, M₃]
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(2 / 5 : ℝ))) 3, ← Real.rpow_mul hn0.le]
      have hpow : (n : ℝ) ^ (-(2 / 5 : ℝ) * (3 : ℕ)) * (n : ℝ) = (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
        nth_rw 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn0]
        norm_num
      calc ((p : ℝ) ^ 2 + 1) * (n : ℝ) ^ (-(1 / 5 : ℝ))
        _ = ((p : ℝ) ^ 2 + 1) * ((n : ℝ) ^ (-(2 / 5 : ℝ) * (3 : ℕ)) * (n : ℝ)) := by rw [hpow]
        _ = (n : ℝ) ^ (-(2 / 5 : ℝ) * (3 : ℕ)) * (((p : ℝ) ^ 2 + 1) * (n : ℝ)) := by ring)
    (fun ε hε ↦ by
      filter_upwards [oddPrime_minor_arc_decay hp hp3 hε, hba] with n hn ⟨_, hb⟩ θ hθ₀ hθpi
      rw [hb]
      exact hn θ hθ₀ hθpi)
  simp only [divSeries, PowerSeries.coeff_mk] at hmain
  refine hmain.trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [hrp, hba] with n hrpn ⟨_, hb⟩
  simp only [hb, phi_ofReal_re, hrpn, r]

/-- **Moser--Wyman asymptotic for $\rho_p^*(n)$ when $p \ge 3$**
(`main.tex`, Section 1.1, line 94): for every odd prime $p \ge 3$,
$$\rho_p^*(n) \sim \frac{1}{\sqrt{p}\, n!} \left(\frac{n}{e}\right)^{n(1 - 1/p)} e^{n^{1/p}}.$$ -/
theorem isEquivalent_divPrimeOrderProp_moserWymanRHS_of_three_le {p : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) :
    (fun n : ℕ ↦ (divPrimeOrderProp p n : ℝ)) ~[atTop] moserWymanRHS p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hsqrt_eq : (fun n : ℕ ↦ Real.sqrt (2 * Real.pi * ((n : ℝ) ^ ((p : ℝ)⁻¹) + p * n))) ~[atTop]
      fun n : ℕ ↦ Real.sqrt (2 * Real.pi * p * n) := by
    have hratio : Tendsto (fun n : ℕ ↦
        ((n : ℝ) ^ ((p : ℝ)⁻¹) + (p : ℝ) * n) / ((p : ℝ) * n)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (p : ℝ)⁻¹ * (n : ℝ) ^ ((p : ℝ)⁻¹ - 1) + 1) atTop (𝓝 1) := by
        have hneg : 0 < 1 - (p : ℝ)⁻¹ := by
          have : (p : ℝ)⁻¹ ≤ 1 / 3 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp3r
          linarith
        simpa using (((tendsto_rpow_neg_atTop hneg).comp tendsto_natCast_atTop_atTop).const_mul
          (p : ℝ)⁻¹).add (tendsto_const_nhds (x := (1 : ℝ)))
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [show (p : ℝ)⁻¹ - 1 = -(1 - (p : ℝ)⁻¹) by ring, Real.rpow_neg hn0.le,
        Real.rpow_sub hn0, Real.rpow_one]
      field_simp [hp_pos.ne', hn0.ne', (Real.rpow_pos_of_pos hn0 _).ne']
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity
    · have hcont := (Real.continuous_sqrt.tendsto 1).comp hratio
      rw [Real.sqrt_one] at hcont
      refine hcont.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      simp only [Function.comp_apply, Pi.div_apply]
      rw [← Real.sqrt_div (by positivity),
        show 2 * Real.pi * ((n : ℝ) ^ ((p : ℝ)⁻¹) + (p : ℝ) * n) / (2 * Real.pi * p * n) =
          ((n : ℝ) ^ ((p : ℝ)⁻¹) + (p : ℝ) * n) / ((p : ℝ) * n) by
          field_simp [Real.pi_ne_zero, hp_pos.ne', hn0.ne']]
  have hsaddle : (fun n : ℕ ↦ (divPrimeOrderProp p n : ℝ)) ~[atTop] fun n : ℕ ↦
      Real.exp ((n : ℝ) / p + (n : ℝ) ^ ((p : ℝ)⁻¹)) /
        Real.sqrt (2 * Real.pi * p * n) * (n : ℝ) ^ (-(n : ℝ) / p) := by
    refine (isEquivalent_divPrimeOrderProp_saddle_of_three_le hp hp3).trans ?_
    have hexp_eq : (fun n : ℕ ↦ Real.exp ((n : ℝ) ^ ((p : ℝ)⁻¹) + (n : ℝ) / p)) ~[atTop]
        fun n : ℕ ↦ Real.exp ((n : ℝ) / p + (n : ℝ) ^ ((p : ℝ)⁻¹)) :=
      EventuallyEq.isEquivalent (Eventually.of_forall fun n ↦ congrArg Real.exp (add_comm _ _))
    have hpow_eq : (fun n : ℕ ↦ (((n : ℝ) ^ ((p : ℝ)⁻¹)) ^ n)⁻¹) ~[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(n : ℝ) / p) := by
      refine EventuallyEq.isEquivalent ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((p : ℝ)⁻¹)) n, ← Real.rpow_mul hn0.le,
        ← Real.rpow_neg hn0.le]
      congr 1; ring
    have hprod := (hexp_eq.mul hsqrt_eq.inv).mul hpow_eq
    refine hprod.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun n ↦ ?_))
    simp only [Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]
  exact hsaddle.trans (isEquivalent_moserWymanRHS_stirling hp).symm

/-- **Moser--Wyman asymptotic for $\rho_p(n)$ when $p \ge 3$**
(`main.tex`, Section 1.1, line 94): for every odd prime $p \ge 3$,
$$\rho_p(n) \sim \frac{1}{\sqrt{p}\, n!} \left(\frac{n}{e}\right)^{n(1 - 1/p)} e^{n^{1/p}}.$$ -/
theorem isEquivalent_primeOrderProp_moserWymanRHS {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (fun n : ℕ ↦ (primeOrderProp p n : ℝ)) ~[atTop] moserWymanRHS p := by
  simpa using isEquivalent_primeOrderProp_of_divPrimeOrderProp hp zero_lt_one
    (by simpa using isEquivalent_divPrimeOrderProp_moserWymanRHS_of_three_le hp hp3)

/-- **Stirling-substituted Moser--Wyman asymptotic for $\rho_p(n)$ when $p \ge 3$**
(`main.tex`, Section 1.1, lines 94--96): for every odd prime
$p \ge 3$,
$$\rho_p(n) \sim \frac{\exp(n/p + n^{1/p})}{\sqrt{2\pi p n}}\, n^{-n/p}.$$ -/
theorem isEquivalent_primeOrderProp_stirling_of_three_le {p : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) :
    (fun n : ℕ ↦ (primeOrderProp p n : ℝ)) ~[atTop] fun n : ℕ ↦
      Real.exp ((n : ℝ) / p + (n : ℝ) ^ ((p : ℝ)⁻¹)) /
        Real.sqrt (2 * Real.pi * p * n) * (n : ℝ) ^ (-(n : ℝ) / p) :=
  (isEquivalent_primeOrderProp_moserWymanRHS hp hp3).trans (isEquivalent_moserWymanRHS_stirling hp)

end OddPrimesMoserWyman

section PrimeTwoMoserWyman

private lemma two_minor_arc_decay {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ, (n : ℝ) ^ (-(2 / 5 : ℝ)) ≤ |θ| → |θ| ≤ Real.pi →
      Real.sqrt ((Real.sqrt n - 1 / 2) + 2 * (Real.sqrt n - 1 / 2) ^ 2) *
        Real.exp ((phi 2 (((Real.sqrt n - 1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * θ))).re -
          (phi 2 (((Real.sqrt n - 1 / 2 : ℝ) : ℂ))).re) ≤ ε := by
  let c₁ : ℝ := 1 / Real.pi ^ 2
  have hc₁ : 0 < c₁ := by positivity
  have ht1 : Tendsto (fun u : ℝ ↦ Real.sqrt 2 * u ^ 3 * Real.exp (-c₁ * u)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (tendsto_id.const_mul_atTop hc₁)).const_mul (Real.sqrt 2 * (c₁⁻¹) ^ 3)
    rw [mul_zero] at h
    refine h.congr fun u ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [mul_pow, neg_mul]
    field_simp [hc₁.ne']
  have ht2 : Tendsto (fun u : ℝ ↦ 2 * Real.sqrt 2 * u * Real.exp (-(1 / 2 : ℝ) * u))
      atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).const_mul (4 * Real.sqrt 2)
    rw [mul_zero] at h
    refine h.congr fun u ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [pow_one, neg_mul]
    ring
  have hr_tend : Tendsto (fun n : ℕ ↦ Real.sqrt n - 1 / 2) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop 16,
    ((ht1.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5))).comp
      tendsto_natCast_atTop_atTop).eventually (Metric.ball_mem_nhds 0 hε),
    (ht2.comp hr_tend).eventually (Metric.ball_mem_nhds 0 hε)] with n hn hball1 hball2 θ hθ₀ hθpi
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsn_ge4 : (4 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]; linarith
  set r : ℝ := Real.sqrt n - 1 / 2
  have hr_ge : Real.sqrt n / 2 ≤ r := by dsimp only [r]; linarith
  have hr0 : 0 < r := by linarith
  have hbn_le : r + 2 * r ^ 2 ≤ 2 * (n : ℝ) := by
    have h1 : r + 2 * r ^ 2 = 2 * (n : ℝ) - Real.sqrt n := by
      dsimp only [r]; nlinarith [Real.sq_sqrt hn0.le]
    linarith
  have hsqrt_b : Real.sqrt (r + 2 * r ^ 2) ≤ Real.sqrt 2 * Real.sqrt n := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hbn_le
  rw [phi_circle_re_sub_re Nat.prime_two r θ]
  by_cases hsplit : |θ| ≤ Real.pi / 2
  · have h2θ : |(2 : ℝ) * θ| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hcos_2 : (2 / Real.pi ^ 2) * ((2 : ℝ) * θ) ^ 2 ≤ 1 - Real.cos ((2 : ℝ) * θ) :=
      one_sub_cos_ge_mul_sq h2θ
    have hθ_sq : ((n : ℝ) ^ (-(2 / 5 : ℝ))) ^ 2 ≤ θ ^ 2 := by
      rw [← sq_abs θ]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) hθ₀ 2
    have hr_sq : (n : ℝ) / 4 ≤ r ^ 2 := by
      nlinarith [Real.sq_sqrt hn0.le]
    have hcos_nonneg : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
    have hexp_arg : -(r * (1 - Real.cos θ) + (r ^ 2 / ((2 : ℕ) : ℝ)) *
          (1 - Real.cos (((2 : ℕ) : ℝ) * θ))) ≤ -c₁ * (n : ℝ) ^ (1 / 5 : ℝ) := by
      have hterm1 : 0 ≤ r * (1 - Real.cos θ) := mul_nonneg hr0.le hcos_nonneg
      have hterm2 : c₁ * (n : ℝ) ^ (1 / 5 : ℝ) ≤
          (r ^ 2 / ((2 : ℕ) : ℝ)) * (1 - Real.cos (((2 : ℕ) : ℝ) * θ)) := by
        norm_num
        calc c₁ * (n : ℝ) ^ (1 / 5 : ℝ)
          _ = ((n : ℝ) / 4 / 2) * ((2 / Real.pi ^ 2) * ((2 : ℝ) * (n : ℝ) ^ (-(2 / 5 : ℝ))) ^ 2)
            := by
                dsimp only [c₁]
                rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(2 / 5 : ℝ))) 2,
                  ← Real.rpow_mul hn0.le]
                have hpow_eq : (n : ℝ) * (n : ℝ) ^ (-(2 / 5 : ℝ) * (2 : ℕ)) =
                  (n : ℝ) ^ (1 / 5 : ℝ) := by
                  nth_rw 1 [← Real.rpow_one (n : ℝ)]
                  rw [← Real.rpow_add hn0]
                  norm_num
                calc 1 / Real.pi ^ 2 * (n : ℝ) ^ (1 / 5 : ℝ)
                  _ = 1 / Real.pi ^ 2 * ((n : ℝ) * (n : ℝ) ^ (-(2 / 5 : ℝ) * (2 : ℕ))) := by
                        rw [hpow_eq]
                  _ = (n : ℝ) / 4 / 2 * (2 / Real.pi ^ 2 * ((2 : ℝ) ^ 2 *
                        (n : ℝ) ^ (-(2 / 5 : ℝ) * (2 : ℕ)))) := by
                        field_simp [Real.pi_ne_zero]; norm_num
          _ ≤ (r ^ 2 / 2) * ((2 / Real.pi ^ 2) * ((2 : ℝ) * θ) ^ 2) := by
                rw [show ((2 : ℝ) * θ) ^ 2 = ((2 : ℝ) * |θ|) ^ 2 by
                  rw [mul_pow, ← sq_abs θ, ← mul_pow]]
                gcongr
          _ ≤ (r ^ 2 / 2) * (1 - Real.cos (2 * θ)) := by gcongr
      linarith
    have hsqrt_le : Real.sqrt (r + 2 * r ^ 2) ≤ Real.sqrt 2 * ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 3 := by
      refine hsqrt_b.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 5 : ℝ)) 3,
        ← Real.rpow_mul hn0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    simp only [Function.comp_apply, Real.dist_eq, sub_zero] at hball1
    rw [abs_of_pos (by positivity)] at hball1
    exact (mul_le_mul hsqrt_le (Real.exp_le_exp.mpr hexp_arg)
      (Real.exp_pos _).le (by positivity)).trans hball1.le
  · push Not at hsplit
    have hcos_1 : (1 / 2 : ℝ) ≤ 1 - Real.cos θ := by
      have hsq : (Real.pi / 2) ^ 2 ≤ θ ^ 2 := by
        rw [← sq_abs θ]
        exact pow_le_pow_left₀ (by positivity) hsplit.le 2
      have h2 := (mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 / Real.pi ^ 2)).trans
        (one_sub_cos_ge_mul_sq hθpi)
      have heq : (2 / Real.pi ^ 2) * (Real.pi / 2) ^ 2 = 1 / 2 := by field_simp [Real.pi_ne_zero]
      linarith
    have hcos_2_nonneg : 0 ≤ 1 - Real.cos (((2 : ℕ) : ℝ) * θ) :=
      sub_nonneg.mpr (Real.cos_le_one _)
    have hexp_arg : -(r * (1 - Real.cos θ) + (r ^ 2 / ((2 : ℕ) : ℝ)) *
          (1 - Real.cos (((2 : ℕ) : ℝ) * θ))) ≤ -(1 / 2 : ℝ) * r := by
      have hterm1 : (1 / 2 : ℝ) * r ≤ r * (1 - Real.cos θ) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcos_1 hr0.le
      have hterm2 : 0 ≤ (r ^ 2 / ((2 : ℕ) : ℝ)) * (1 - Real.cos (((2 : ℕ) : ℝ) * θ)) := by
        positivity
      linarith
    have hsqrt_le : Real.sqrt (r + 2 * r ^ 2) ≤ 2 * Real.sqrt 2 * r := by
      calc Real.sqrt (r + 2 * r ^ 2)
        _ ≤ Real.sqrt 2 * Real.sqrt n := hsqrt_b
        _ ≤ Real.sqrt 2 * (2 * r) := by gcongr; linarith
        _ = 2 * Real.sqrt 2 * r := by ring
    simp only [Function.comp_apply, Real.dist_eq, sub_zero] at hball2
    rw [abs_of_pos (by positivity)] at hball2
    exact (mul_le_mul hsqrt_le (Real.exp_le_exp.mpr hexp_arg)
      (Real.exp_pos _).le (by positivity)).trans hball2.le

private lemma log_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 1 / 4) :
    -t - t ^ 2 / 2 - 4 * t ^ 3 / 9 ≤ Real.log (1 - t) ∧
      Real.log (1 - t) ≤ -t - t ^ 2 / 2 := by
  have ht1 : t < 1 := by linarith
  have hsum := (hasSum_nat_add_iff' 2).mpr
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg ht0]))
  have hsum_val : -Real.log (1 - t) - ∑ i ∈ Finset.range 2, t ^ (i + 1) / ((i : ℝ) + 1) =
      -Real.log (1 - t) - (t + t ^ 2 / 2) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  rw [hsum_val] at hsum
  have hnonneg : 0 ≤ -Real.log (1 - t) - (t + t ^ 2 / 2) := by
    rw [← hsum.tsum_eq]
    exact tsum_nonneg fun _ ↦ by positivity
  have hgeom : HasSum (fun j : ℕ ↦ (t ^ 3 / 3) * t ^ j) ((t ^ 3 / 3) * (1 - t)⁻¹) :=
    (hasSum_geometric_of_lt_one ht0 ht1).mul_left (t ^ 3 / 3)
  have htail : -Real.log (1 - t) - (t + t ^ 2 / 2) ≤ 4 * t ^ 3 / 9 := by
    have hle : -Real.log (1 - t) - (t + t ^ 2 / 2) ≤ (t ^ 3 / 3) * (1 - t)⁻¹ := by
      rw [← hsum.tsum_eq, ← hgeom.tsum_eq]
      refine hsum.summable.tsum_le_tsum (fun j ↦ ?_) hgeom.summable
      have hj : (3 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      calc t ^ (j + 2 + 1) / (((j + 2 : ℕ) : ℝ) + 1)
        _ ≤ t ^ (j + 2 + 1) / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hj
        _ = (t ^ 3 / 3) * t ^ j := by rw [show j + 2 + 1 = 3 + j by omega, pow_add]; ring
    have h1t : (1 - t)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    have hmul := mul_le_mul_of_nonneg_left h1t (by positivity : 0 ≤ t ^ 3 / 3)
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_one_sub_inv_two_sqrt_rpow :
    Tendsto (fun n : ℕ ↦ ((1 - (2 * Real.sqrt n)⁻¹) ^ n)⁻¹ /
      Real.exp (Real.sqrt n / 2 + 1 / 8)) atTop (𝓝 1) := by
  have herr : Tendsto (fun n : ℕ ↦ (1 / 18 : ℝ) * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (1 / 18 : ℝ)
  have harg : Tendsto (fun n : ℕ ↦
      -(n : ℝ) * Real.log (1 - (2 * Real.sqrt n)⁻¹) - (Real.sqrt n / 2 + 1 / 8))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr ?_ ?_
    · filter_upwards [eventually_ge_atTop 4] with n hn
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hsn_ge2 : (2 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) hn0.le]; linarith
      set u : ℝ := (2 * Real.sqrt n)⁻¹
      have hu0 : 0 ≤ u := by positivity
      have hu4 : u ≤ 1 / 4 := by
        dsimp only [u]; rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
      have hnu : (n : ℝ) * u = Real.sqrt n / 2 := by
        dsimp only [u]
        have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
        calc (n : ℝ) * (2 * Real.sqrt n)⁻¹
          _ = (Real.sqrt n * Real.sqrt n) * (2 * Real.sqrt n)⁻¹ := by rw [Real.mul_self_sqrt hn0.le]
          _ = Real.sqrt n / 2 := by field_simp [hsn_ne]
      have hnu2 : (n : ℝ) * (u ^ 2 / 2) = 1 / 8 := by
        dsimp only [u]
        rw [inv_pow, mul_pow, Real.sq_sqrt hn0.le]
        field_simp [hn0.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left (log_one_sub_bounds hu0 hu4).2 hn0.le
      linarith
    · filter_upwards [eventually_ge_atTop 4] with n hn
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hsn_ge2 : (2 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) hn0.le]; linarith
      set u : ℝ := (2 * Real.sqrt n)⁻¹
      have hu0 : 0 ≤ u := by positivity
      have hu4 : u ≤ 1 / 4 := by
        dsimp only [u]; rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
      have hnu : (n : ℝ) * u = Real.sqrt n / 2 := by
        dsimp only [u]
        have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
        calc (n : ℝ) * (2 * Real.sqrt n)⁻¹
          _ = (Real.sqrt n * Real.sqrt n) * (2 * Real.sqrt n)⁻¹ := by rw [Real.mul_self_sqrt hn0.le]
          _ = Real.sqrt n / 2 := by field_simp [hsn_ne]
      have hnu2 : (n : ℝ) * (u ^ 2 / 2) = 1 / 8 := by
        dsimp only [u]
        rw [inv_pow, mul_pow, Real.sq_sqrt hn0.le]
        field_simp [hn0.ne']; ring
      have hnu3 : (n : ℝ) * (4 * u ^ 3 / 9) = (1 / 18 : ℝ) * (Real.sqrt n)⁻¹ := by
        dsimp only [u]
        rw [inv_pow, mul_pow, show Real.sqrt n ^ 3 =
          (Real.sqrt n * Real.sqrt n) * Real.sqrt n by ring, Real.mul_self_sqrt hn0.le]
        field_simp [hn0.ne', (Real.sqrt_pos.mpr hn0).ne']; ring
      have hmul := mul_le_mul_of_nonneg_left (log_one_sub_bounds hu0 hu4).1 hn0.le
      linarith
  have hexp := (Real.continuous_exp.tendsto 0).comp harg
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsn_ge2 : (2 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn0.le]; linarith
  have hpos : 0 < 1 - (2 * Real.sqrt n)⁻¹ := by
    rw [sub_pos, inv_lt_one_iff₀]; right; linarith
  simp only [Function.comp_apply]
  rw [Real.exp_sub, neg_mul, Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]

/-- **Repaired Moser--Wyman asymptotic for $\rho_2^*(n)$**
(`main.tex`, Section 1.1, line 94):
$$\rho_2^*(n) \sim e^{-1/4}\, \mathrm{moserWymanRHS}(2, n) =
\frac{e^{-1/4}}{\sqrt{2}\, n!} \left(\frac{n}{e}\right)^{n/2} e^{\sqrt{n}}.$$ -/
theorem isEquivalent_divPrimeOrderProp_two_repaired :
    (fun n : ℕ ↦ (divPrimeOrderProp 2 n : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.exp (-1 / 4) * moserWymanRHS 2 n := by
  let r : ℕ → ℝ := fun n ↦ Real.sqrt n - 1 / 2
  let θ₀ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 / 5 : ℝ))
  let M₃ : ℕ → ℝ := fun n ↦ 10 * (n : ℝ)
  have hr_ge : ∀ᶠ n : ℕ in atTop, 1 ≤ r n ∧ Real.sqrt n / 2 ≤ r n := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hsn : (2 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    dsimp only [r]
    exact ⟨by linarith, by linarith⟩
  have hr_pos : ∀ᶠ n : ℕ in atTop, 0 < r n :=
    hr_ge.mono fun _ ⟨h1, _⟩ ↦ zero_lt_one.trans_le h1
  have hba : ∀ᶠ n : ℕ in atTop,
      r n * (deriv (phi 2) (r n)).re = (n : ℝ) - 1 / 4 ∧
      r n * (deriv (phi 2) (r n)).re + r n ^ 2 * (deriv (deriv (phi 2)) (r n)).re =
        2 * (n : ℝ) - Real.sqrt n := by
    filter_upwards [eventually_ge_atTop 4, hr_pos] with n hn hrn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hquad : r n + r n ^ 2 = (n : ℝ) - 1 / 4 := by
      dsimp only [r]; nlinarith [Real.sq_sqrt hn0]
    refine ⟨?_, ?_⟩
    · rw [tiltedMean_phi_re Nat.prime_two, hquad]
    · rw [tiltedVar_phi_re Nat.prime_two]
      norm_num
      dsimp only [r] at hquad ⊢
      nlinarith [Real.sq_sqrt hn0]
  have hsaddle := PowerSeries.isEquivalent_coeff_seq_of_exp_analytic
    (f := fun _ ↦ divSeries 2) (φ := fun _ ↦ phi 2)
    (R₀ := fun n ↦ r n + 1) (r := r) (θ₀ := θ₀) (M₃ := M₃)
    (Eventually.of_forall fun n ↦ divSeries_onOpenDisc Nat.prime_two (r n + 1))
    hr_pos
    (Eventually.of_forall fun _ ↦ lt_add_one _)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)).trans_lt
        (by linarith [Real.two_le_pi]))
    (Eventually.of_forall fun _ ↦ analyticOnNhd_phi 2 _)
    (Eventually.of_forall fun _ z _ ↦ divSeries_evalAt Nat.prime_two z)
    (Eventually.of_forall fun _ x _ ↦ phi_ofReal_im 2 x)
    (by
      filter_upwards [eventually_ge_atTop 4, hba] with n hn ⟨_, hb⟩
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hsn_le : Real.sqrt n ≤ (n : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      rw [hb]; linarith)
    (by
      have htop : Tendsto (fun n : ℕ ↦ (1 / 16 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 16 : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
      · filter_upwards [eventually_ge_atTop 4, hba] with n hn ⟨_, hb⟩
        have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
        have hsn_le : Real.sqrt n ≤ (n : ℝ) := by
          rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
        have hb_pos : 0 < 2 * (n : ℝ) - Real.sqrt n := by linarith
        rw [hb]; positivity
      · filter_upwards [eventually_ge_atTop 4, hba] with n hn ⟨ha, hb⟩
        have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
        have hsn_le : Real.sqrt n ≤ (n : ℝ) := by
          rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
        rw [hb, ha]
        calc (((n : ℝ) - 1 / 4 - (n : ℝ)) ^ 2) / (2 * (n : ℝ) - Real.sqrt n)
          _ = (1 / 16 : ℝ) / (2 * (n : ℝ) - Real.sqrt n) := by ring
          _ ≤ (1 / 16 : ℝ) / (n : ℝ) := by gcongr; linarith
          _ = (1 / 16 : ℝ) * (n : ℝ)⁻¹ := div_eq_mul_inv _ _)
    (by
      have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
      refine tendsto_atTop_mono' atTop ?_ htop
      filter_upwards [eventually_ge_atTop 4, hba] with n hn ⟨_, hb⟩
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hsn_le : Real.sqrt n ≤ (n : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      rw [hb]
      have hsb : Real.sqrt n ≤ Real.sqrt (2 * (n : ℝ) - Real.sqrt n) :=
        Real.sqrt_le_sqrt (by linarith)
      calc (n : ℝ) ^ (1 / 10 : ℝ)
        _ = θ₀ n * Real.sqrt n := by
              dsimp only [θ₀]
              rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
              congr 1; norm_num
        _ ≤ θ₀ n * Real.sqrt (2 * (n : ℝ) - Real.sqrt n) :=
              mul_le_mul_of_nonneg_left hsb (Real.rpow_nonneg hn0.le _))
    (by
      filter_upwards [eventually_ge_atTop 4, hr_ge] with n hn ⟨hr1, _⟩ θ _
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hr_sq : r n ^ 2 ≤ 2 * (n : ℝ) := by
        dsimp only [r]; nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n)]
      calc ‖iteratedDeriv 3 (fun t : ℝ ↦ phi 2 ((r n : ℂ) * Complex.exp (Complex.I * t))) θ‖
        _ ≤ (((2 : ℕ) : ℝ) ^ 2 + 1) * r n ^ 2 :=
              norm_iteratedDeriv_three_phi_circle_le Nat.prime_two hr1 θ
        _ ≤ M₃ n := by dsimp only [M₃]; norm_num; linarith)
    (by
      have htop : Tendsto (fun n : ℕ ↦ 10 * (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
          tendsto_natCast_atTop_atTop).const_mul (10 : ℝ)
      refine htop.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp only [θ₀, M₃]
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(2 / 5 : ℝ))) 3, ← Real.rpow_mul hn0.le]
      have hpow : (n : ℝ) ^ (-(2 / 5 : ℝ) * (3 : ℕ)) * (n : ℝ) = (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
        nth_rw 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn0]
        norm_num
      calc (10 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ))
        _ = (10 : ℝ) * ((n : ℝ) ^ (-(2 / 5 : ℝ) * (3 : ℕ)) * (n : ℝ)) := by rw [hpow]
        _ = (n : ℝ) ^ (-(2 / 5 : ℝ) * (3 : ℕ)) * (10 * (n : ℝ)) := by ring)
    (fun ε hε ↦ by
      filter_upwards [eventually_ge_atTop 4, two_minor_arc_decay hε, hba] with n hn hdec ⟨_,
        hb⟩ θ hθ₀ hθpi
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hvar : r n + 2 * r n ^ 2 = 2 * (n : ℝ) - Real.sqrt n := by
        dsimp only [r]; nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n)]
      rw [hb, ← hvar]
      exact hdec θ hθ₀ hθpi)
  simp only [divSeries, PowerSeries.coeff_mk] at hsaddle
  have hsqrt_eq : (fun n : ℕ ↦ Real.sqrt (2 * Real.pi * (2 * (n : ℝ) - Real.sqrt n))) ~[atTop]
      fun n : ℕ ↦ Real.sqrt (2 * Real.pi * 2 * n) := by
    have hratio : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) -
      Real.sqrt n) / (2 * (n : ℝ))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 - (2 * Real.sqrt n)⁻¹) atTop (𝓝 1) := by
        simpa [mul_comm] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
            tendsto_natCast_atTop_atTop)).const_mul (2 : ℝ)⁻¹)
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
      calc 1 - (2 * Real.sqrt n)⁻¹
        _ = (2 * Real.sqrt n * Real.sqrt n - Real.sqrt n) / (2 * Real.sqrt n * Real.sqrt n) := by
              field_simp [hsn_ne]
        _ = (2 * (n : ℝ) - Real.sqrt n) / (2 * (n : ℝ)) := by
              rw [mul_assoc, Real.mul_self_sqrt hn0.le]
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity
    · have hcont := (Real.continuous_sqrt.tendsto 1).comp hratio
      rw [Real.sqrt_one] at hcont
      refine hcont.congr' ?_
      filter_upwards [eventually_ge_atTop 4] with n hn
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hsn_le : Real.sqrt n ≤ (n : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      have hb_pos : 0 < 2 * (n : ℝ) - Real.sqrt n := by linarith
      simp only [Function.comp_apply, Pi.div_apply]
      rw [← Real.sqrt_div (by positivity),
        show 2 * Real.pi * (2 * (n : ℝ) - Real.sqrt n) / (2 * Real.pi * 2 * n) =
          (2 * (n : ℝ) - Real.sqrt n) / (2 * (n : ℝ)) by
          field_simp [Real.pi_ne_zero, hn0.ne']]
  have hrpow_eq : (fun n : ℕ ↦ ((r n) ^ n)⁻¹) ~[atTop]
      fun n : ℕ ↦ Real.exp (Real.sqrt n / 2 + 1 / 8) * (n : ℝ) ^ (-(n : ℝ) / 2) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity
    · refine tendsto_one_sub_inv_two_sqrt_rpow.congr' ?_
      filter_upwards [eventually_ge_atTop 4] with n hn
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
      have hr_fac : r n = Real.sqrt n * (1 - (2 * Real.sqrt n)⁻¹) := by
        dsimp only [r]; field_simp [hsn_pos.ne']
      have hsn_pow : ((Real.sqrt n) ^ n)⁻¹ = (n : ℝ) ^ (-(n : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg hn0.le]
        congr 1; ring
      simp only [Pi.div_apply]
      rw [hr_fac, mul_pow, mul_inv, ← hsn_pow]
      field_simp [(pow_ne_zero n hsn_pos.ne'), (Real.exp_pos _).ne']
  have hsaddle' : (fun n : ℕ ↦ (divPrimeOrderProp 2 n : ℝ)) ~[atTop] fun n : ℕ ↦
      Real.exp (-1 / 4) * (Real.exp ((n : ℝ) / (2 : ℕ) + (n : ℝ) ^ (((2 : ℕ) : ℝ)⁻¹)) /
        Real.sqrt (2 * Real.pi * (2 : ℕ) * n) * (n : ℝ) ^ (-(n : ℝ) / (2 : ℕ))) := by
    have hs1 : (fun n : ℕ ↦ (divPrimeOrderProp 2 n : ℝ)) ~[atTop] fun n : ℕ ↦
        Real.exp ((n : ℝ) / 2 + Real.sqrt n / 2 - 3 / 8) /
          Real.sqrt (2 * Real.pi * (2 * (n : ℝ) - Real.sqrt n)) * ((r n) ^ n)⁻¹ := by
      refine hsaddle.trans (EventuallyEq.isEquivalent ?_)
      filter_upwards [eventually_ge_atTop 4, hba] with n hn ⟨_, hb⟩
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hre : (phi 2 (r n)).re = (n : ℝ) / 2 + Real.sqrt n / 2 - 3 / 8 := by
        rw [phi_ofReal_re]
        dsimp only [r]
        norm_num
        nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n)]
      simp only [hb, hre]
    have hexp_refl : (fun n : ℕ ↦ Real.exp ((n : ℝ) / 2 + Real.sqrt n / 2 - 3 / 8)) ~[atTop]
        fun n : ℕ ↦ Real.exp ((n : ℝ) / 2 + Real.sqrt n / 2 - 3 / 8) :=
      Asymptotics.IsEquivalent.refl
    have hs2 := hs1.trans ((hexp_refl.mul hsqrt_eq.inv).mul hrpow_eq)
    refine hs2.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_n : (n : ℝ) ^ (2 : ℝ)⁻¹ = Real.sqrt n := by
      rw [Real.sqrt_eq_rpow]; norm_num
    simp only [Pi.mul_apply, Pi.inv_apply, Nat.cast_ofNat, hsqrt_n]
    calc Real.exp ((n : ℝ) / 2 + Real.sqrt n / 2 - 3 / 8) *
          (Real.sqrt (2 * Real.pi * 2 * n))⁻¹ *
          (Real.exp (Real.sqrt n / 2 + 1 / 8) * (n : ℝ) ^ (-(n : ℝ) / 2))
      _ = (Real.exp ((n : ℝ) / 2 + Real.sqrt n / 2 - 3 / 8) *
            Real.exp (Real.sqrt n / 2 + 1 / 8)) /
            Real.sqrt (2 * Real.pi * 2 * n) * (n : ℝ) ^ (-(n : ℝ) / 2) := by ring
      _ = (Real.exp (-1 / 4) * Real.exp ((n : ℝ) / 2 + Real.sqrt n)) /
            Real.sqrt (2 * Real.pi * 2 * n) * (n : ℝ) ^ (-(n : ℝ) / 2) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 3; ring
      _ = Real.exp (-1 / 4) * (Real.exp ((n : ℝ) / 2 + Real.sqrt n) /
            Real.sqrt (2 * Real.pi * 2 * n) * (n : ℝ) ^ (-(n : ℝ) / 2)) := by ring
  have hconst : (fun _ : ℕ ↦ Real.exp (-1 / 4)) ~[atTop] fun _ : ℕ ↦ Real.exp (-1 / 4) :=
    Asymptotics.IsEquivalent.refl
  exact hsaddle'.trans (hconst.mul (isEquivalent_moserWymanRHS_stirling Nat.prime_two)).symm

/-- **Repaired Moser--Wyman asymptotic for $\rho_2(n)$**
(`main.tex`, Section 1.1, line 94):
$$\rho_2(n) \sim e^{-1/4}\, \mathrm{moserWymanRHS}(2, n) =
\frac{e^{-1/4}}{\sqrt{2}\, n!} \left(\frac{n}{e}\right)^{n/2} e^{\sqrt{n}}.$$ -/
theorem isEquivalent_primeOrderProp_two_repaired :
    (fun n : ℕ ↦ (primeOrderProp 2 n : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.exp (-1 / 4) * moserWymanRHS 2 n :=
  isEquivalent_primeOrderProp_of_divPrimeOrderProp Nat.prime_two (Real.exp_pos _)
    isEquivalent_divPrimeOrderProp_two_repaired

/-- **Stirling-substituted repaired Moser--Wyman asymptotic for $\rho_2(n)$**
(`main.tex`, Section 1.1, lines 94--96):
$$\rho_2(n) \sim \frac{\exp(-1/4 + n/2 + \sqrt{n})}{\sqrt{4\pi n}}\, n^{-n/2}.$$ -/
theorem isEquivalent_primeOrderProp_two_stirling :
    (fun n : ℕ ↦ (primeOrderProp 2 n : ℝ)) ~[atTop] fun n : ℕ ↦
      Real.exp (-1 / 4 + (n : ℝ) / 2 + Real.sqrt n) /
        Real.sqrt (4 * Real.pi * n) * (n : ℝ) ^ (-(n : ℝ) / 2) := by
  have hconst : (fun _ : ℕ ↦ Real.exp (-1 / 4)) ~[atTop] fun _ : ℕ ↦ Real.exp (-1 / 4) :=
    Asymptotics.IsEquivalent.refl
  refine (isEquivalent_primeOrderProp_two_repaired.trans
    (hconst.mul (isEquivalent_moserWymanRHS_stirling Nat.prime_two))).trans
    (EventuallyEq.isEquivalent (Eventually.of_forall fun n ↦ ?_))
  have hsqrt_n : (n : ℝ) ^ (2 : ℝ)⁻¹ = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]; norm_num
  simp only [Pi.mul_apply, Nat.cast_ofNat, hsqrt_n]
  rw [show 2 * Real.pi * 2 * (n : ℝ) = 4 * Real.pi * n by ring,
    ← mul_assoc, mul_div_assoc', ← Real.exp_add, ← add_assoc]

/-- **Unified Moser--Wyman asymptotic for $\rho_p(n)$ across all primes $p$**
(`main.tex`, Section 1.1, line 94, repaired at $p = 2$):
$$\rho_p(n) \sim \begin{cases}
e^{-1/4}\, \mathrm{moserWymanRHS}(2, n) & \text{if } p = 2, \\
\mathrm{moserWymanRHS}(p, n) & \text{if } p \ge 3.
\end{cases}$$ -/
theorem isEquivalent_primeOrderProp_moserWyman {p : ℕ} (hp : p.Prime) :
    (fun n : ℕ ↦ (primeOrderProp p n : ℝ)) ~[atTop]
      fun n : ℕ ↦ (if p = 2 then Real.exp (-1 / 4) else 1) * moserWymanRHS p n := by
  rcases eq_or_lt_of_le hp.two_le with rfl | hp3
  · simp only [ite_true]
    exact isEquivalent_primeOrderProp_two_repaired
  · simp only [show p ≠ 2 by omega, ite_false, one_mul]
    exact isEquivalent_primeOrderProp_moserWymanRHS hp (by omega)

end PrimeTwoMoserWyman
end Papers.arxiv_2210_15355
