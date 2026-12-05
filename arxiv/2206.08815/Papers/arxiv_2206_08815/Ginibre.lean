module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.CorrelationKernels
public import Papers.arxiv_2206_08815.FiniteN
public import Papers.arxiv_2206_08815.SpecialAsymptotics
public import Papers.arxiv_2206_08815.SuitablePotential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Ginibre Ensembles Revisited: Exact Moments, Expected Counts, and Asymptotics

This module formalizes under standard Lean axioms the solvable complex ($\beta = 2$) and
symplectic ($\beta = 4$) Ginibre ensemble identities, all-orders bulk asymptotic expansions,
microscopic origin scaling limits, and finite-$N$ number-variance representations:

1. **Exact moments, truncated moments, correlation kernel, and number variance**:
   closed-form evaluation of `planarMoment`, `lowerTruncMoment`, and `upperTruncMoment` for the
   Gaussian Ginibre potential `ginibrePotential β` ($\beta > 0$) in terms of factorials and the
   regularized incomplete Gamma functions `TauCeti.regularizedGamma` and
   `Real.regularizedUpperGamma`, explicit complex Ginibre correlation kernel and diagonal density,
   symplectic Ginibre even skew-orthogonal polynomials, and the finite-$N$ number-variance sums
   `ginibre_complexNumberVariance_eq_sum` and `ginibre_symplecticNumberVariance_eq_sum`.
2. **Expected disc count at finite $N$**:
   exact regularized incomplete Gamma sum, interval-integral, and closed-form identities for
   `complexExpectedCount N (ginibrePotential 2) a` and
   `symplecticExpectedCount N (ginibrePotential 4) a`.
3. **All-orders large-$N$ asymptotic expansions and prefactor erratum**:
   all-orders Poincaré expansions `ginibre_complexExpectedCount_isBigO` and
   `ginibre_symplecticExpectedCount_isBigO` for fixed $a \in (0, 1)$ in terms of `ginibrePolyB`,
   Stirling asymptotic equivalence and exponential decay rate for the Gaussian prefactor, and the
   concrete counterexample `erratum_ginibre_symplectic_prefactor` at $a = 1 / \sqrt{2}$ refuting
   the literal exponent $(2 N a^2)^N$ in the symplectic expansion.
4. **Microscopic origin rescaling**:
   $N \to \infty$ limits `tendsto_ginibre_complexExpectedCount_micro` ($T^2$) and
   `tendsto_ginibre_symplecticExpectedCount_micro` ($T^2 - (1 - e^{-4 T^2}) / 4$) at radius
   $a = T / \sqrt{N}$, together with the quartic small-$T$ expansion $2 T^4 + O(T^6)$ at
   $\beta = 4$.

## Main declarations

* `Papers.arxiv_2206_08815.hasFiniteMoments_ginibre`,
  `Papers.arxiv_2206_08815.planarMoment_ginibre`,
  `Papers.arxiv_2206_08815.upperTruncMoment_ginibre`,
  `Papers.arxiv_2206_08815.lowerTruncMoment_ginibre`,
  `Papers.arxiv_2206_08815.lowerTruncMoment_div_planarMoment_ginibre`,
  `Papers.arxiv_2206_08815.upperTruncMoment_div_planarMoment_ginibre`.
* `Papers.arxiv_2206_08815.planarKernel_ginibre`,
  `Papers.arxiv_2206_08815.planarKernel_diag_ginibre`,
  `Papers.arxiv_2206_08815.skewPoly_two_mul_ginibre`,
  `Papers.arxiv_2206_08815.skewCoeff_two_mul_ginibre`,
  `Papers.arxiv_2206_08815.skewCoeff_two_mul_add_one_ginibre`,
  `Papers.arxiv_2206_08815.skewPreKernelG_ginibre`,
  `Papers.arxiv_2206_08815.ginibre_complexNumberVariance_eq_sum`,
  `Papers.arxiv_2206_08815.ginibre_symplecticNumberVariance_eq_sum`.
* `Papers.arxiv_2206_08815.ginibre_complexExpectedCount_eq`,
  `Papers.arxiv_2206_08815.ginibre_complexExpectedCount_eq_integral_upperGamma`,
  `Papers.arxiv_2206_08815.ginibre_symplecticExpectedCount_eq`.
* `Papers.arxiv_2206_08815.ginibre_complexExpectedCount_isBigO`,
  `Papers.arxiv_2206_08815.ginibre_symplecticExpectedCount_isBigO`,
  `Papers.arxiv_2206_08815.erratum_ginibre_symplectic_prefactor`,
  `Papers.arxiv_2206_08815.two_mul_log_add_one_sub_sq_neg`,
  `Papers.arxiv_2206_08815.isEquivalent_ginibre_complex_prefactor`.
* `Papers.arxiv_2206_08815.tendsto_ginibre_complexExpectedCount_micro`,
  `Papers.arxiv_2206_08815.tendsto_ginibre_symplecticExpectedCount_micro`,
  `Papers.arxiv_2206_08815.isBigO_ginibre_symplectic_micro_limit_sub_quartic`.

## Source correspondence

* `ABEv2.tex`:
  - Section 2.1 Ginibre kernel and skew-polynomial examples (`\eqref{KN Ginibre}`, line 900, and
    lines 953–960): `planarKernel_ginibre`, `skewPoly_two_mul_ginibre`,
    `skewPreKernelG_ginibre`.
  - Section 3 (`\label{sec:Gin}`, lines 1168–1381), Proposition 3.1 (`\label{Prop_Ginibre EN}`,
    `\eqref{E_N cplx Ginibre}`, `\eqref{EN symplectic Ginibre}`, `\eqref{E_N cplx Ginibre asym}`,
    `\eqref{E_N symp Ginibre asym}`, `\eqref{EN beta Ginibre micro}`, `\eqref{RN Ginibre}`,
    `\eqref{VN Ginibre}`, and lines 1225–1231).

## Formalization Notes

* Proposition 3.1, Eq. `\eqref{E_N symp Ginibre asym}` (`ABEv2.tex`,
  line 1209 of `arXiv:2206.08815v2`) displays the prefactor $(2 N a^2)^N$ instead of
  $(2 N a^2)^{2N}$ (compare the exact finite-$N$ formula in Eq. `\eqref{EN symplectic Ginibre}`,
  line 1196). At $a = 1 / \sqrt{2} \in (0, 1)$ we have $2 N a^2 = N$, so $(2 N a^2)^N = N^N$
  differs from $(2 N a^2)^{2N} = N^{2N}$ by a factor of $N^N$, causing the literal asymptotic
  formula to fail at every truncation order (`erratum_ginibre_symplectic_prefactor`). The repaired
  all-orders expansion with $(2 N a^2)^{2N}$ is proved in `ginibre_symplecticExpectedCount_isBigO`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Nat Real Topology ComplexConjugate

namespace Papers.arxiv_2206_08815

/-! ### 1. Exact moments, truncated moments, kernel, and variance sums of `ginibrePotential` -/

private lemma radialWeight_ginibre (N : ℕ) (β r : ℝ) :
    radialWeight N (ginibrePotential β) r = Real.exp (-(β / 2 * (N : ℝ) * r ^ 2)) := by
  rw [radialWeight_coe (ginibrePotential_def β r), ginibreRadialProfile_def]; congr 1; ring

private lemma two_mul_integral_Ioi_pow_exp_neg_sq {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (j : ℕ) :
    2 * ∫ r in Ioi a, r ^ (2 * j + 1) * Real.exp (-(c * r ^ 2)) =
      (j.factorial : ℝ) / c ^ (j + 1) * Real.regularizedUpperGamma (j + 1) (c * a ^ 2) := by
  have himg : Real.sqrt '' Ioi (a ^ 2) = Ioi a := by
    ext r; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨t, ht, htr⟩ ↦ htr ▸ Real.sqrt_sq ha ▸ Real.sqrt_lt_sqrt (sq_nonneg a) ht,
      fun hr ↦ ⟨r ^ 2, pow_lt_pow_left₀ hr ha two_ne_zero, Real.sqrt_sq (ha.trans hr.le)⟩⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t ht ↦ (Real.hasDerivAt_sqrt ((sq_nonneg a).trans_lt ht).ne').hasDerivWithinAt)
    (fun _ ht₁ _ ht₂ h ↦
      (Real.sqrt_inj ((sq_nonneg a).trans ht₁.le) ((sq_nonneg a).trans ht₂.le)).mp h),
    ← integral_const_mul]
  have hcongr : EqOn
      (fun t : ℝ ↦ 2 * (|1 / (2 * Real.sqrt t)| •
        (Real.sqrt t ^ (2 * j + 1) * Real.exp (-(c * Real.sqrt t ^ 2)))))
      (fun t : ℝ ↦ t ^ (((j + 1 : ℕ) : ℝ) - 1) * Real.exp (-(c * t)))
      (Ioi (a ^ 2)) := fun t ht ↦ by
    have ht_pos : 0 < t := (sq_nonneg a).trans_lt ht
    have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    change 2 * (|1 / (2 * Real.sqrt t)| *
        (Real.sqrt t ^ (2 * j + 1) * Real.exp (-(c * Real.sqrt t ^ 2)))) =
      t ^ (((j + 1 : ℕ) : ℝ) - 1) * Real.exp (-(c * t))
    rw [abs_of_pos (by positivity), pow_add, pow_one, pow_mul, Real.sq_sqrt ht_pos.le,
      Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]
    field_simp [hrt_pos.ne']
  have hs_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hG_ne : Real.Gamma ((j + 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    Real.integral_Ioi_rpow_mul_exp_neg_mul ((j + 1 : ℕ) : ℝ) hc (sq_nonneg a),
    Real.rpow_neg hc.le, Real.rpow_natCast,
    show Real.upperIncompleteGamma ((j + 1 : ℕ) : ℝ) (c * a ^ 2) =
      Real.Gamma ((j + 1 : ℕ) : ℝ) *
        Real.regularizedUpperGamma ((j + 1 : ℕ) : ℝ) (c * a ^ 2) by
      rw [Real.regularizedUpperGamma_of_pos_left hs_pos]; field_simp [hG_ne],
    show Real.Gamma ((j + 1 : ℕ) : ℝ) = (j.factorial : ℝ) by
      rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]]
  push_cast; ring

/-- The Gaussian Ginibre potential `ginibrePotential β` ($\beta > 0$) has finite and strictly
positive radial moments of all orders for every $N \ge 1$. -/
theorem hasFiniteMoments_ginibre {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    HasFiniteMoments N M (ginibrePotential β) := by
  rw [hasFiniteMoments_iff]
  have hc : 0 < β / 2 * (N : ℝ) := mul_pos (half_pos hβ) (Nat.cast_pos.mpr (by omega))
  have hcont : Continuous (ginibreRadialProfile β) := by
    rw [funext (ginibreRadialProfile_def β)]; fun_prop
  have hmeas : Measurable (ginibrePotential β) := by
    rw [funext (ginibrePotential_def β)]; exact measurable_coe_real_ereal.comp hcont.measurable
  refine ⟨hmeas, fun j _ ↦ ?_⟩
  simp_rw [radialWeight_ginibre]
  have hint_low : IntegrableOn
      (fun r : ℝ ↦ r ^ (2 * j + 1) * Real.exp (-(β / 2 * (N : ℝ) * r ^ 2))) (Ioc 0 1) volume :=
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint_high : IntegrableOn
      (fun r : ℝ ↦ r ^ (2 * j + 1) * Real.exp (-(β / 2 * (N : ℝ) * r ^ 2))) (Ioi 1) volume := by
    refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (s := ((2 * j + 2 : ℕ) : ℝ)) (by positivity) hc zero_le_one).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r (hr : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0.le _) (Real.exp_pos _).le),
      Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (r - 1)])) (pow_nonneg hr0.le _)
  refine ⟨by rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hint_low.union hint_high, ?_⟩
  have hval := two_mul_integral_Ioi_pow_exp_neg_sq hc le_rfl j
  rw [zero_pow two_ne_zero, mul_zero,
    Real.regularizedUpperGamma_zero_right (by positivity), mul_one] at hval
  linarith [div_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)) (pow_pos hc (j + 1))]

/-- Exact full planar moment of `ginibrePotential β` ($\beta > 0$, $N \ge 1$):
$h_j = j! / (\frac{\beta}{2} N)^{j+1}$. -/
theorem planarMoment_ginibre {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    planarMoment N (ginibrePotential β) j =
      (j.factorial : ℝ) / (β / 2 * (N : ℝ)) ^ (j + 1) := by
  have hc : 0 < β / 2 * (N : ℝ) := mul_pos (half_pos hβ) (Nat.cast_pos.mpr (by omega))
  rw [planarMoment_eq_radial]
  simp_rw [radialWeight_ginibre]
  rw [two_mul_integral_Ioi_pow_exp_neg_sq hc le_rfl j, zero_pow two_ne_zero, mul_zero,
    Real.regularizedUpperGamma_zero_right (by positivity), mul_one]

/-- Exact upper truncated moment of `ginibrePotential β` ($\beta > 0$, $N \ge 1$, $a \ge 0$). -/
theorem upperTruncMoment_ginibre {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) (j : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    upperTruncMoment N (ginibrePotential β) j a =
      planarMoment N (ginibrePotential β) j *
        Real.regularizedUpperGamma (j + 1) (β / 2 * N * a ^ 2) := by
  have hc : 0 < β / 2 * (N : ℝ) := mul_pos (half_pos hβ) (Nat.cast_pos.mpr (by omega))
  rw [upperTruncMoment_eq_radial N (ginibrePotential β) j ha, planarMoment_ginibre hN hβ j]
  simp_rw [radialWeight_ginibre]
  exact two_mul_integral_Ioi_pow_exp_neg_sq hc ha j

/-- Ratio of the upper truncated moment to the full planar moment for `ginibrePotential β`:
$h_{j,2}(a) / h_j = Q(j + 1, \frac{\beta}{2} N a^2)$. -/
theorem upperTruncMoment_div_planarMoment_ginibre {N : ℕ} (hN : 1 ≤ N) {β : ℝ}
    (hβ : 0 < β) (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    upperTruncMoment N (ginibrePotential β) j a / planarMoment N (ginibrePotential β) j =
      Real.regularizedUpperGamma (j + 1) (β / 2 * N * a ^ 2) := by
  have hpos := (hasFiniteMoments_ginibre hβ hN (j + 1)).planarMoment_pos (Nat.lt_succ_self j)
  rw [upperTruncMoment_ginibre hN hβ j ha, mul_div_cancel_left₀ _ hpos.ne']

/-- Exact lower truncated moment of `ginibrePotential β` ($\beta > 0$, $N \ge 1$, $a \ge 0$). -/
theorem lowerTruncMoment_ginibre {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) (j : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    lowerTruncMoment N (ginibrePotential β) j a =
      planarMoment N (ginibrePotential β) j *
        TauCeti.regularizedGamma (j + 1) (β / 2 * N * a ^ 2) := by
  have hmom := ((hasFiniteMoments_iff N (j + 1) _).mp
    (hasFiniteMoments_ginibre hβ hN (j + 1))).2 j (Nat.lt_succ_self j)
  have hsum := planarMoment_eq_lowerTruncMoment_add_upperTruncMoment ha hmom.1
  have hpart := Real.regularizedGamma_add_regularizedUpperGamma
    (s := (j : ℝ) + 1) (by positivity) (β / 2 * (N : ℝ) * a ^ 2)
  rw [upperTruncMoment_ginibre hN hβ j ha] at hsum
  linear_combination -hsum - planarMoment N (ginibrePotential β) j * hpart

/-- Ratio of the lower truncated moment to the full planar moment for `ginibrePotential β`:
$h_{j,1}(a) / h_j = P(j + 1, \frac{\beta}{2} N a^2)$. -/
theorem lowerTruncMoment_div_planarMoment_ginibre {N : ℕ} (hN : 1 ≤ N) {β : ℝ}
    (hβ : 0 < β) (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    lowerTruncMoment N (ginibrePotential β) j a / planarMoment N (ginibrePotential β) j =
      TauCeti.regularizedGamma (j + 1) (β / 2 * N * a ^ 2) := by
  have hpos := (hasFiniteMoments_ginibre hβ hN (j + 1)).planarMoment_pos (Nat.lt_succ_self j)
  rw [lowerTruncMoment_ginibre hN hβ j ha, mul_div_cancel_left₀ _ hpos.ne']

/-- Explicit correlation kernel of the complex Ginibre ensemble ($\beta = 2$, $N \ge 1$):
$K_N(z, w) = N e^{-\frac{N}{2}(|z|^2 + |w|^2)} \sum_{j=0}^{N-1} \frac{(N z \bar{w})^j}{j!}$. -/
theorem planarKernel_ginibre {N : ℕ} (hN : 1 ≤ N) (z w : ℂ) :
    planarKernel N (ginibrePotential 2) z w =
      (N : ℂ) * (Real.exp (-(N : ℝ) / 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2)) : ℂ) *
        ∑ j ∈ Finset.range N, ((N : ℂ) * z * starRingEnd ℂ w) ^ j / (j.factorial : ℂ) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbw (u : ℂ) : halfBoltzmannWeight N (ginibrePotential 2) u =
      Real.exp (-(N : ℝ) / 2 * ‖u‖ ^ 2) := by
    rw [halfBoltzmannWeight_coe (ginibrePotential_def 2 ‖u‖), ginibreRadialProfile_def]
    congr 1; ring
  rw [planarKernel_def, hbw z, hbw w, ← Real.exp_add,
    show -(N : ℝ) / 2 * ‖z‖ ^ 2 + -(N : ℝ) / 2 * ‖w‖ ^ 2 =
      -(N : ℝ) / 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) by ring,
    mul_comm (N : ℂ), mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [planarMoment_ginibre hN two_pos j, show (2 : ℝ) / 2 * (N : ℝ) = (N : ℝ) by ring]
  push_cast
  rw [pow_succ (N : ℂ) j, mul_assoc (N : ℂ) z, mul_pow (N : ℂ) (z * starRingEnd ℂ w) j]
  field_simp [hN_ne, hfac_ne]

/-- Diagonal correlation kernel of the complex Ginibre ensemble in terms of the regularized upper
incomplete Gamma function: $K_N(z, z) = N \, Q(N, N |z|^2)$. -/
theorem planarKernel_diag_ginibre {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    planarKernel N (ginibrePotential 2) z z =
      ((N : ℝ) * Real.regularizedUpperGamma N (N * ‖z‖ ^ 2) : ℂ) := by
  rw [planarKernel_ginibre hN z z, Real.regularizedUpperGamma_natCast (by omega) (by positivity),
    show -(N : ℝ) / 2 * (‖z‖ ^ 2 + ‖z‖ ^ 2) = -((N : ℝ) * ‖z‖ ^ 2) by ring]
  have hsum : (∑ j ∈ Finset.range N, ((N : ℂ) * z * starRingEnd ℂ z) ^ j / (j.factorial : ℂ)) =
      ((∑ j ∈ Finset.range N, ((N : ℝ) * ‖z‖ ^ 2) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, Complex.mul_conj']
  rw [hsum]; push_cast; ring

/-- Explicit even skew-orthogonal polynomials for the symplectic Ginibre ensemble ($\beta = 4$):
$q_{2k}(z) = \frac{k!}{N^k} \sum_{l=0}^k \frac{N^l z^{2l}}{l!}$. -/
theorem skewPoly_two_mul_ginibre {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (z : ℂ) :
    skewPoly N (ginibrePotential 4) (2 * k) z =
      ((k.factorial : ℂ) / (N : ℂ) ^ k) *
        ∑ l ∈ Finset.range (k + 1), (N : ℂ) ^ l * z ^ (2 * l) / (l.factorial : ℂ) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne_R : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod_fac : ∀ l d : ℕ,
      (∏ j ∈ Finset.range d, ((l + j + 1 : ℕ) : ℂ)) =
        ((l + d).factorial : ℂ) / (l.factorial : ℂ) := fun l d ↦ by
    have hl : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    induction d with
    | zero => simp [hl]
    | succ d ih =>
      rw [Finset.prod_range_succ, ih, show l + (d + 1) = l + d + 1 by omega, Nat.factorial_succ]
      push_cast; field_simp [hl]
  rw [skewPoly_two_mul, Finset.mul_sum, Finset.sum_range_succ]
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [show (k.factorial : ℂ) / (N : ℂ) ^ k * ((N : ℂ) ^ k * z ^ (2 * k) / (k.factorial : ℂ)) =
    z ^ (2 * k) by field_simp [hN_ne, hfk], add_comm]
  congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k := Nat.le_of_lt (Finset.mem_range.mp hl)
  have hratio : ∀ j : ℕ,
      (planarMoment N (ginibrePotential 4) (2 * l + 2 * j + 2) : ℂ) /
        (planarMoment N (ginibrePotential 4) (2 * l + 2 * j + 1) : ℂ) =
      ((l + j + 1 : ℕ) : ℂ) / (N : ℂ) := fun j ↦ by
    have h1 := planarMoment_ginibre hN (by norm_num : (0 : ℝ) < 4) (2 * l + 2 * j + 2)
    have h2 := planarMoment_ginibre hN (by norm_num : (0 : ℝ) < 4) (2 * l + 2 * j + 1)
    have hf1 : ((2 * l + 2 * j + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hreal : planarMoment N (ginibrePotential 4) (2 * l + 2 * j + 2) /
        planarMoment N (ginibrePotential 4) (2 * l + 2 * j + 1) =
        ((l + j + 1 : ℕ) : ℝ) / (N : ℝ) := by
      rw [h1, h2, show (4 : ℝ) / 2 * (N : ℝ) = 2 * (N : ℝ) by ring,
        show 2 * l + 2 * j + 2 = (2 * l + 2 * j + 1) + 1 by omega,
        Nat.factorial_succ, pow_succ (2 * (N : ℝ)) (2 * l + 2 * j + 1 + 1)]
      push_cast; field_simp [hN_ne_R, hf1]; ring
    exact_mod_cast hreal
  simp_rw [hratio]
  have hp := hprod_fac l (k - l); rw [Nat.add_sub_of_le hlk] at hp
  have hfl : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, hp,
    show (N : ℂ) ^ k = (N : ℂ) ^ l * (N : ℂ) ^ (k - l) by rw [← pow_add, Nat.add_sub_of_le hlk]]
  field_simp [hN_ne, hfl]

private lemma prod_even_eq_doubleFactorial_nat :
    ∀ l : ℕ, ∏ j ∈ Finset.range l, (2 * j + 2) = (2 * l)‼
  | 0 => by simp
  | l + 1 => by
    rw [Finset.prod_range_succ, prod_even_eq_doubleFactorial_nat l]
    symm
    rw [show 2 * (l + 1) = (2 * l + 1) + 1 by omega, Nat.doubleFactorial_add_one]
    simp [mul_comm]

private lemma prod_odd_eq_doubleFactorial_nat :
    ∀ k : ℕ, ∏ j ∈ Finset.range (k + 1), (2 * j + 1) = (2 * k + 1)‼
  | 0 => by simp
  | k + 1 => by
    rw [Finset.prod_range_succ, prod_odd_eq_doubleFactorial_nat k]
    symm
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.doubleFactorial_add_one]
    simp [mul_comm]

/-- Exact even-index skew-coefficient of the symplectic Ginibre ensemble ($\beta = 4$):
$a_{2l} = \sqrt{2}\, N \, \frac{(2 N)^l}{(2 l)!!}$. -/
theorem skewCoeff_two_mul_ginibre {N : ℕ} (hN : 1 ≤ N) (l : ℕ) :
    skewCoeff N (ginibrePotential 4) (2 * l) =
      Real.sqrt 2 * (N : ℝ) * (2 * (N : ℝ)) ^ l / ((2 * l)‼ : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h4 : (4 : ℝ) / 2 * (N : ℝ) = 2 * (N : ℝ) := by ring
  have h0 : planarMoment N (ginibrePotential 4) 0 = 1 / (2 * (N : ℝ)) := by
    rw [planarMoment_ginibre hN (by norm_num) 0, h4]; simp
  have hratio : ∀ j : ℕ,
      planarMoment N (ginibrePotential 4) (2 * j + 1) /
        planarMoment N (ginibrePotential 4) (2 * j + 2) =
      2 * (N : ℝ) / ((2 * j + 2 : ℕ) : ℝ) := fun j ↦ by
    rw [planarMoment_ginibre hN (by norm_num) (2 * j + 1),
      planarMoment_ginibre hN (by norm_num) (2 * j + 2), h4,
      show 2 * j + 2 = (2 * j + 1) + 1 by omega, Nat.factorial_succ (2 * j + 1),
      pow_succ (2 * (N : ℝ)) (2 * j + 1 + 1)]
    have hf : ((2 * j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hN_ne, hf]
  have hprod_df : (∏ j ∈ Finset.range l, ((2 * j + 2 : ℕ) : ℝ)) = ((2 * l)‼ : ℝ) := by
    exact_mod_cast prod_even_eq_doubleFactorial_nat l
  rw [skewCoeff_two_mul, h0, Finset.prod_congr rfl fun j _ ↦ hratio j, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_range, hprod_df]
  have hdf : ((2 * l)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  field_simp [hN_ne, (Real.sqrt_pos.mpr two_pos).ne', hdf]
  rw [Real.sq_sqrt zero_le_two]

/-- Exact odd-index skew-coefficient of the symplectic Ginibre ensemble ($\beta = 4$):
$a_{2k+1} = \frac{1}{\sqrt{2}} \frac{(2 N)^{k+1}}{(2 k + 1)!!}$. -/
theorem skewCoeff_two_mul_add_one_ginibre {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    skewCoeff N (ginibrePotential 4) (2 * k + 1) =
      1 / Real.sqrt 2 * (2 * (N : ℝ)) ^ (k + 1) / ((2 * k + 1)‼ : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h4 : (4 : ℝ) / 2 * (N : ℝ) = 2 * (N : ℝ) := by ring
  have hratio : ∀ j : ℕ,
      planarMoment N (ginibrePotential 4) (2 * j) /
        planarMoment N (ginibrePotential 4) (2 * j + 1) =
      2 * (N : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := fun j ↦ by
    rw [planarMoment_ginibre hN (by norm_num) (2 * j),
      planarMoment_ginibre hN (by norm_num) (2 * j + 1), h4,
      Nat.factorial_succ (2 * j), pow_succ (2 * (N : ℝ)) (2 * j + 1)]
    have hf : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hN_ne, hf]
  have hprod_df : (∏ j ∈ Finset.range (k + 1), ((2 * j + 1 : ℕ) : ℝ)) =
      ((2 * k + 1)‼ : ℝ) := by
    exact_mod_cast prod_odd_eq_doubleFactorial_nat k
  rw [skewCoeff_two_mul_add_one, Finset.prod_congr rfl fun j _ ↦ hratio j, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_range, hprod_df]
  ring

/-- Symplectic Ginibre ($\beta = 4$) skew pre-kernel $G_N(z, w)$ with the symmetric double-factorial
coefficients $a_k = (2 N^3)^{1/4} \frac{(2 N)^{k/2}}{k!!}$ (`ABEv2.tex`, line 960). -/
theorem skewPreKernelG_ginibre {N : ℕ} (hN : 1 ≤ N) (z w : ℂ) :
    let a : ℕ → ℝ := fun k ↦
      (2 * (N : ℝ) ^ 3) ^ ((1 : ℝ) / 4) * (2 * (N : ℝ)) ^ ((k : ℝ) / 2) / (k‼ : ℝ)
    skewPreKernelG N (ginibrePotential 4) z w =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
        ((a (2 * k + 1) * a (2 * l) : ℝ) : ℂ) * z ^ (2 * k + 1) * w ^ (2 * l) := by
  intro a
  have hpos : ∀ j < 2 * N, 0 < planarMoment N (ginibrePotential 4) j := fun j _ ↦
    (hasFiniteMoments_ginibre (by norm_num) hN (2 * N)).planarMoment_pos (by omega)
  rw [skewPreKernelG_eq_double_sum hpos z w]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 2; congr 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2N_pos : 0 < 2 * (N : ℝ) := by positivity
  have hpre : (2 * (N : ℝ) ^ 3) ^ ((1 : ℝ) / 4) * (2 * (N : ℝ) ^ 3) ^ ((1 : ℝ) / 4) =
      Real.sqrt (2 * (N : ℝ) ^ 3) := by
    rw [← Real.rpow_add (by positivity), show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
  have hpow_odd : (2 * (N : ℝ)) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) =
      (2 * (N : ℝ)) ^ k * Real.sqrt (2 * (N : ℝ)) := by
    rw [show (((2 * k + 1 : ℕ) : ℝ) / 2) = (k : ℝ) + 1 / 2 by push_cast; ring,
      Real.rpow_add h2N_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hpow_even : (2 * (N : ℝ)) ^ (((2 * l : ℕ) : ℝ) / 2) = (2 * (N : ℝ)) ^ l := by
    rw [show (((2 * l : ℕ) : ℝ) / 2) = (l : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hsqrt_prod : Real.sqrt (2 * (N : ℝ) ^ 3) * Real.sqrt (2 * (N : ℝ)) = 2 * (N : ℝ) ^ 2 := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * (N : ℝ) ^ 3 * (2 * (N : ℝ)) = (2 * (N : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [skewCoeff_two_mul_add_one_ginibre hN k, skewCoeff_two_mul_ginibre hN l]
  dsimp only [a]
  rw [show (2 * (N : ℝ) ^ 3) ^ ((1 : ℝ) / 4) * (2 * (N : ℝ)) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) /
      ((2 * k + 1)‼ : ℝ) *
      ((2 * (N : ℝ) ^ 3) ^ ((1 : ℝ) / 4) * (2 * (N : ℝ)) ^ (((2 * l : ℕ) : ℝ) / 2) /
        ((2 * l)‼ : ℝ)) =
      ((2 * (N : ℝ) ^ 3) ^ ((1 : ℝ) / 4) * (2 * (N : ℝ) ^ 3) ^ ((1 : ℝ) / 4)) *
        (2 * (N : ℝ)) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) *
        (2 * (N : ℝ)) ^ (((2 * l : ℕ) : ℝ) / 2) /
        (((2 * k + 1)‼ : ℝ) * ((2 * l)‼ : ℝ)) by ring,
    hpre, hpow_odd, hpow_even,
    show Real.sqrt (2 * (N : ℝ) ^ 3) * ((2 * (N : ℝ)) ^ k * Real.sqrt (2 * (N : ℝ))) *
        (2 * (N : ℝ)) ^ l =
      (Real.sqrt (2 * (N : ℝ) ^ 3) * Real.sqrt (2 * (N : ℝ))) *
        (2 * (N : ℝ)) ^ k * (2 * (N : ℝ)) ^ l by ring,
    hsqrt_prod, pow_succ (2 * (N : ℝ)) k]
  have hr2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hdf1 : ((2 * k + 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hdf2 : ((2 * l)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  field_simp [hr2, hdf1, hdf2]

/-- Finite-$N$ number variance of the complex Ginibre ensemble ($\beta = 2$) as a sum of
incomplete Gamma products:
$V_N^{(2)}(a) = \sum_{j=0}^{N-1} P(j + 1, N a^2)\, Q(j + 1, N a^2)$. -/
theorem ginibre_complexNumberVariance_eq_sum {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    complexNumberVariance N (ginibrePotential 2) a =
      ∑ j ∈ Finset.range N,
        TauCeti.regularizedGamma (j + 1) (N * a ^ 2) *
          Real.regularizedUpperGamma (j + 1) (N * a ^ 2) := by
  rw [complexNumberVariance_eq_sum (hasFiniteMoments_ginibre two_pos hN N) a]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq, mul_div_mul_comm, lowerTruncMoment_div_planarMoment_ginibre hN two_pos j ha,
    upperTruncMoment_div_planarMoment_ginibre hN two_pos j ha,
    show (2 : ℝ) / 2 * (N : ℝ) * a ^ 2 = (N : ℝ) * a ^ 2 by ring]

/-- Finite-$N$ number variance of the symplectic Ginibre ensemble ($\beta = 4$) as a sum of
incomplete Gamma products:
$V_N^{(4)}(a) = \sum_{j=0}^{N-1} P(2 j + 2, 2 N a^2)\, Q(2 j + 2, 2 N a^2)$. -/
theorem ginibre_symplecticNumberVariance_eq_sum {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    symplecticNumberVariance N (ginibrePotential 4) a =
      ∑ j ∈ Finset.range N,
        TauCeti.regularizedGamma (2 * j + 2) (2 * N * a ^ 2) *
          Real.regularizedUpperGamma (2 * j + 2) (2 * N * a ^ 2) := by
  rw [symplecticNumberVariance_eq_sum (hasFiniteMoments_ginibre (by norm_num) hN (2 * N)) a]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq, mul_div_mul_comm,
    lowerTruncMoment_div_planarMoment_ginibre hN (by norm_num) (2 * j + 1) ha,
    upperTruncMoment_div_planarMoment_ginibre hN (by norm_num) (2 * j + 1) ha,
    show (4 : ℝ) / 2 * (N : ℝ) * a ^ 2 = 2 * (N : ℝ) * a ^ 2 by ring]
  push_cast; ring_nf

/-! ### 2. Expected disc count at finite $N$ -/

/-- Exact finite-$N$ expected disc count for the complex Ginibre ensemble ($\beta = 2$):
both the regularized incomplete Gamma sum representation and the closed formula. -/
theorem ginibre_complexExpectedCount_eq {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    complexExpectedCount N (ginibrePotential 2) a =
      ∑ k ∈ Finset.range N, TauCeti.regularizedGamma (k + 1) (N * a ^ 2) ∧
    complexExpectedCount N (ginibrePotential 2) a =
      N * a ^ 2 + N * (1 - a ^ 2) * TauCeti.regularizedGamma N (N * a ^ 2) -
        (N * a ^ 2) ^ N * Real.exp (-N * a ^ 2) / ((N - 1).factorial : ℝ) := by
  have hsum : complexExpectedCount N (ginibrePotential 2) a =
      ∑ k ∈ Finset.range N, TauCeti.regularizedGamma (k + 1) (N * a ^ 2) := by
    rw [complexExpectedCount_eq_sum (hasFiniteMoments_ginibre two_pos hN N) a]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lowerTruncMoment_div_planarMoment_ginibre hN two_pos k ha,
      show (2 : ℝ) / 2 * (N : ℝ) * a ^ 2 = (N : ℝ) * a ^ 2 by ring]
  refine ⟨hsum, ?_⟩
  have hclosed := sum_range_regularizedGamma_add_one hN (b := (N : ℝ) * a ^ 2) (by positivity)
  have hcast : (∑ k ∈ Finset.range N, TauCeti.regularizedGamma ((k : ℝ) + 1) ((N : ℝ) * a ^ 2)) =
      ∑ k ∈ Finset.range N, TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) ((N : ℝ) * a ^ 2) :=
    Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
  rw [hsum, hcast, hclosed, show -((N : ℝ) * a ^ 2) = -(N : ℝ) * a ^ 2 by ring]; ring

/-- Interval-integral representation of the complex Ginibre expected disc count in terms of
`Real.regularizedUpperGamma`: $E_N^{(2)}(a) = \int_0^{N a^2} Q(N, x)\,dx$. -/
theorem ginibre_complexExpectedCount_eq_integral_upperGamma {N : ℕ} (hN : 1 ≤ N) {a : ℝ}
    (ha : 0 ≤ a) :
    complexExpectedCount N (ginibrePotential 2) a =
      ∫ x in (0 : ℝ)..(N * a ^ 2), Real.regularizedUpperGamma N x := by
  rw [(ginibre_complexExpectedCount_eq hN ha).1,
    integral_regularizedUpperGamma_eq_sum hN (by positivity)]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl

/-- Exact finite-$N$ expected disc count for the symplectic Ginibre ensemble ($\beta = 4$):
the even-order incomplete Gamma sum, the reduction to $E_{2N}^{(2)}(a)$, and the closed formula. -/
theorem ginibre_symplecticExpectedCount_eq {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    symplecticExpectedCount N (ginibrePotential 4) a =
      ∑ k ∈ Finset.range N, TauCeti.regularizedGamma (2 * k + 2) (2 * N * a ^ 2) ∧
    symplecticExpectedCount N (ginibrePotential 4) a =
      1 / 2 * complexExpectedCount (2 * N) (ginibrePotential 2) a -
        1 / 2 * ∑ k ∈ Finset.range N,
          (2 * N * a ^ 2) ^ (2 * k + 1) * Real.exp (-2 * N * a ^ 2) /
            ((2 * k + 1).factorial : ℝ) ∧
    symplecticExpectedCount N (ginibrePotential 4) a =
      N * a ^ 2 + N * (1 - a ^ 2) * TauCeti.regularizedGamma (2 * N) (2 * N * a ^ 2) -
        1 / 2 * ((2 * N * a ^ 2) ^ (2 * N) * Real.exp (-2 * N * a ^ 2) /
          ((2 * N - 1).factorial : ℝ)) -
        1 / 2 * ∑ k ∈ Finset.range N,
          (2 * N * a ^ 2) ^ (2 * k + 1) * Real.exp (-2 * N * a ^ 2) /
            ((2 * k + 1).factorial : ℝ) := by
  let y : ℝ := 2 * (N : ℝ) * a ^ 2
  have hy : 0 ≤ y := by positivity
  have hsum : symplecticExpectedCount N (ginibrePotential 4) a =
      ∑ k ∈ Finset.range N, TauCeti.regularizedGamma (2 * k + 2) (2 * N * a ^ 2) := by
    rw [symplecticExpectedCount_eq_sum (hasFiniteMoments_ginibre (by norm_num) hN (2 * N)) a]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lowerTruncMoment_div_planarMoment_ginibre hN (by norm_num) (2 * k + 1) ha,
      show (4 : ℝ) / 2 * (N : ℝ) * a ^ 2 = 2 * (N : ℝ) * a ^ 2 by ring]
    push_cast; ring_nf
  have h2N : 1 ≤ 2 * N := by omega
  have hpair : ∀ n : ℕ,
      ∑ j ∈ Finset.range (2 * n), TauCeti.regularizedGamma ((j : ℝ) + 1) y =
        ∑ k ∈ Finset.range n,
          (TauCeti.regularizedGamma (2 * (k : ℝ) + 1) y +
            TauCeti.regularizedGamma (2 * (k : ℝ) + 2) y) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ]
      push_cast; ring
  have hrel : symplecticExpectedCount N (ginibrePotential 4) a =
      1 / 2 * complexExpectedCount (2 * N) (ginibrePotential 2) a -
        1 / 2 * ∑ k ∈ Finset.range N,
          (2 * N * a ^ 2) ^ (2 * k + 1) * Real.exp (-2 * N * a ^ 2) /
            ((2 * k + 1).factorial : ℝ) := by
    rw [hsum, (ginibre_complexExpectedCount_eq h2N ha).1,
      show ((2 * N : ℕ) : ℝ) * a ^ 2 = y by dsimp [y]; push_cast; ring, hpair N]
    have hterm : ∀ k : ℕ,
        TauCeti.regularizedGamma (2 * (k : ℝ) + 2) y =
          1 / 2 * (TauCeti.regularizedGamma (2 * (k : ℝ) + 1) y +
            TauCeti.regularizedGamma (2 * (k : ℝ) + 2) y) -
          1 / 2 * (y ^ (2 * k + 1) * Real.exp (-y) / ((2 * k + 1).factorial : ℝ)) := fun k ↦ by
      have hrec := TauCeti.regularizedGamma_add_one (s := ((2 * k + 1 : ℕ) : ℝ)) (by positivity) hy
      rw [Real.rpow_natCast, Real.Gamma_nat_eq_factorial,
        show ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 2 by push_cast; ring,
        show ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 by push_cast; ring] at hrec
      linear_combination (1 / 2 : ℝ) * hrec
    change ∑ k ∈ Finset.range N, TauCeti.regularizedGamma (2 * (k : ℝ) + 2) y = _
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, show -y = -2 * (N : ℝ) * a ^ 2 by dsimp [y]; ring]
  refine ⟨hsum, hrel, ?_⟩
  rw [hrel, (ginibre_complexExpectedCount_eq h2N ha).2]
  push_cast; rw [show -(2 * (N : ℝ)) * a ^ 2 = -2 * (N : ℝ) * a ^ 2 by ring]; ring

/-! ### 3. Large-$N$ asymptotic expansions, Stirling rate, and prefactor erratum -/

/-- All-orders large-$N$ asymptotic expansion of the complex Ginibre expected disc count
$E_N^{(2)}(a)$ for fixed $a \in (0, 1)$ and arbitrary truncation order $K \in \mathbb{N}$. -/
theorem ginibre_complexExpectedCount_isBigO {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (K : ℕ) :
    (fun N : ℕ ↦
      complexExpectedCount N (ginibrePotential 2) a -
        (N * a ^ 2 +
          (N * a ^ 2) ^ N * Real.exp (-N * a ^ 2) / ((N - 1).factorial : ℝ) *
            ∑ k ∈ Finset.Icc 1 K,
              (-1 : ℝ) ^ k * ginibrePolyB k (a ^ 2) / (1 - a ^ 2) ^ (2 * k) / (N : ℝ) ^ k))
      =O[atTop]
    fun N : ℕ ↦
      (N * a ^ 2) ^ N * Real.exp (-N * a ^ 2) / ((N - 1).factorial : ℝ) / (N : ℝ) ^ (K + 1) := by
  have ha2 : a ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos ha.1, by nlinarith [ha.1, ha.2]⟩
  have h1a2_ne : 1 - a ^ 2 ≠ 0 := (sub_pos.mpr ha2.2).ne'
  have hbase := (isBigO_refl (fun N : ℕ ↦ (N : ℝ) * (1 - a ^ 2)) atTop).mul
    (isBigO_regularizedGamma_mul_natCast_sub_sum ha2 K)
  have hlhs : (fun N : ℕ ↦
      complexExpectedCount N (ginibrePotential 2) a -
        (N * a ^ 2 +
          (N * a ^ 2) ^ N * Real.exp (-N * a ^ 2) / ((N - 1).factorial : ℝ) *
            ∑ k ∈ Finset.Icc 1 K,
              (-1 : ℝ) ^ k * ginibrePolyB k (a ^ 2) / (1 - a ^ 2) ^ (2 * k) / (N : ℝ) ^ k))
      =ᶠ[atTop]
      fun N : ℕ ↦ ((N : ℝ) * (1 - a ^ 2)) *
        (TauCeti.regularizedGamma (N : ℝ) (a ^ 2 * (N : ℝ)) -
          (a ^ 2 * (N : ℝ)) ^ N * Real.exp (-(a ^ 2 * (N : ℝ))) / (N.factorial : ℝ) *
            ∑ k ∈ Finset.range (K + 1),
              (-1 : ℝ) ^ k * ginibrePolyB k (a ^ 2) /
                ((1 - a ^ 2) ^ (2 * k + 1) * (N : ℝ) ^ k)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have hN_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [(ginibre_complexExpectedCount_eq (by omega : 1 ≤ m + 1) ha.1.le).2, Nat.add_sub_cancel,
      hrange, Finset.sum_insert (by simp), Nat.factorial_succ, Nat.cast_mul,
      show a ^ 2 * ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * a ^ 2 by ring,
      show -(((m + 1 : ℕ) : ℝ) * a ^ 2) = -((m + 1 : ℕ) : ℝ) * a ^ 2 by ring]
    simp only [pow_zero, ginibrePolyB_zero, Nat.mul_zero, zero_add, pow_one, mul_one]
    have hsum_scale : (1 - a ^ 2) *
        (∑ k ∈ Finset.Icc 1 K,
          (-1 : ℝ) ^ k * ginibrePolyB k (a ^ 2) /
            ((1 - a ^ 2) ^ (2 * k + 1) * ((m + 1 : ℕ) : ℝ) ^ k)) =
        ∑ k ∈ Finset.Icc 1 K,
          (-1 : ℝ) ^ k * ginibrePolyB k (a ^ 2) /
            (1 - a ^ 2) ^ (2 * k) / ((m + 1 : ℕ) : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ (1 - a ^ 2) (2 * k)]; field_simp [h1a2_ne, pow_ne_zero k hN_ne]
    rw [← hsum_scale]; field_simp [hN_ne, hfac_ne, h1a2_ne]; ring
  have hrhs : (fun N : ℕ ↦ ((N : ℝ) * (1 - a ^ 2)) *
      ((a ^ 2 * (N : ℝ)) ^ N * Real.exp (-(a ^ 2 * (N : ℝ))) / (N.factorial : ℝ) /
        (N : ℝ) ^ (K + 1)))
      =ᶠ[atTop]
      fun N : ℕ ↦ (1 - a ^ 2) *
        ((N * a ^ 2) ^ N * Real.exp (-N * a ^ 2) / ((N - 1).factorial : ℝ) /
          (N : ℝ) ^ (K + 1)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have hN_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
      show a ^ 2 * ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * a ^ 2 by ring,
      show -(((m + 1 : ℕ) : ℝ) * a ^ 2) = -((m + 1 : ℕ) : ℝ) * a ^ 2 by ring]
    field_simp [hN_ne, hfac_ne]
  exact (hbase.congr' hlhs.symm hrhs).trans ((isBigO_refl _ atTop).const_mul_left (1 - a ^ 2))

/-- Repaired all-orders large-$N$ asymptotic expansion of the symplectic Ginibre expected disc
count $E_N^{(4)}(a)$ for fixed $a \in (0, 1)$ and arbitrary truncation order $K \in \mathbb{N}$,
with the corrected prefactor $(2 N a^2)^{2N}$. -/
theorem ginibre_symplecticExpectedCount_isBigO {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (K : ℕ) :
    (fun N : ℕ ↦
      symplecticExpectedCount N (ginibrePotential 4) a -
        (N * a ^ 2 +
          1 / 2 * ((2 * N * a ^ 2) ^ (2 * N) * Real.exp (-2 * N * a ^ 2) /
            ((2 * N - 1).factorial : ℝ)) *
            ∑ k ∈ Finset.Icc 1 K,
              (-1 : ℝ) ^ k * ginibrePolyB k (a ^ 2) /
                (1 - a ^ 2) ^ (2 * k) / (2 * (N : ℝ)) ^ k -
          1 / 2 * ∑ k ∈ Finset.range N,
            (2 * N * a ^ 2) ^ (2 * k + 1) * Real.exp (-2 * N * a ^ 2) /
              ((2 * k + 1).factorial : ℝ)))
      =O[atTop]
    fun N : ℕ ↦
      (2 * N * a ^ 2) ^ (2 * N) * Real.exp (-2 * N * a ^ 2) /
        ((2 * N - 1).factorial : ℝ) / (2 * (N : ℝ)) ^ (K + 1) := by
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    StrictMono.tendsto_atTop fun _ _ h ↦ by omega
  refine (((ginibre_complexExpectedCount_isBigO ha K).comp_tendsto h2N).const_mul_left
    (1 / 2 : ℝ)).congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp only [Function.comp_def]
    rw [(ginibre_symplecticExpectedCount_eq hN ha.1.le).2.1]
    push_cast; rw [show -(2 * (N : ℝ)) * a ^ 2 = -2 * (N : ℝ) * a ^ 2 by ring]; ring
  · filter_upwards [eventually_ge_atTop 1] with N _
    dsimp only [Function.comp_def]
    push_cast; rw [show -(2 * (N : ℝ)) * a ^ 2 = -2 * (N : ℝ) * a ^ 2 by ring]

/-- Concrete counterexample at $a = 1 / \sqrt{2} \in (0, 1)$ refuting the literal printed
prefactor $(2 N a^2)^N$ in the symplectic Ginibre expansion for every truncation order
$K \in \mathbb{N}$. -/
theorem erratum_ginibre_symplectic_prefactor :
    let a : ℝ := 1 / Real.sqrt 2
    a ∈ Set.Ioo 0 1 ∧
    ∀ K : ℕ, ¬ ((fun N : ℕ ↦
      symplecticExpectedCount N (ginibrePotential 4) a -
        (N * a ^ 2 +
          1 / 2 * ((2 * N * a ^ 2) ^ N * Real.exp (-2 * N * a ^ 2) /
            ((2 * N - 1).factorial : ℝ)) *
            ∑ k ∈ Finset.Icc 1 K,
              (-1 : ℝ) ^ k * ginibrePolyB k (a ^ 2) /
                (1 - a ^ 2) ^ (2 * k) / (2 * (N : ℝ)) ^ k -
          1 / 2 * ∑ k ∈ Finset.range N,
            (2 * N * a ^ 2) ^ (2 * k + 1) * Real.exp (-2 * N * a ^ 2) /
              ((2 * k + 1).factorial : ℝ)))
      =O[atTop]
    fun N : ℕ ↦
      (2 * N * a ^ 2) ^ N * Real.exp (-2 * N * a ^ 2) /
        ((2 * N - 1).factorial : ℝ) / (2 * (N : ℝ)) ^ (K + 1)) := by
  intro a
  have hr2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have ha : a ∈ Set.Ioo 0 1 :=
    ⟨div_pos zero_lt_one (zero_lt_one.trans hr2_gt1),
      (div_lt_one (zero_lt_one.trans hr2_gt1)).mpr hr2_gt1⟩
  have ha2 : a ^ 2 = 1 / 2 := by change (1 / Real.sqrt 2) ^ 2 = 1 / 2; simp
  refine ⟨ha, fun K h_lit ↦ ?_⟩
  let W : ℕ → ℝ := fun N ↦ (N : ℝ) ^ N * Real.exp (-(N : ℝ)) / ((2 * N - 1).factorial : ℝ)
  let scale : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (N - 1) * W N
  let D : ℕ → ℝ := fun N ↦
    symplecticExpectedCount N (ginibrePotential 4) a -
      (N * a ^ 2 - 1 / 2 * ∑ k ∈ Finset.range N,
        (2 * N * a ^ 2) ^ (2 * k + 1) * Real.exp (-2 * N * a ^ 2) /
          ((2 * k + 1).factorial : ℝ))
  let S (M N : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 M,
    (-1 : ℝ) ^ k * ginibrePolyB k (a ^ 2) / (1 - a ^ 2) ^ (2 * k) / (2 * (N : ℝ)) ^ k
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp (ginibre_symplecticExpectedCount_isBigO ha 1)
  have hlim_true : Tendsto (fun N : ℕ ↦ D N / scale N) atTop (𝓝 (-1 / 2 : ℝ)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)) :
        Tendsto (fun N : ℕ ↦ |C₁| / (4 * (N : ℝ))) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 1, hC₁] with N hN hbound
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hW_pos : 0 < W N :=
      div_pos (mul_pos (pow_pos hN_pos _) (Real.exp_pos _))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hsc_pos : 0 < scale N := mul_pos (pow_pos hN_pos _) hW_pos
    have h2Na2 : 2 * (N : ℝ) * a ^ 2 = (N : ℝ) := by rw [ha2]; ring
    have hneg2Na2 : -2 * (N : ℝ) * a ^ 2 = -(N : ℝ) := by rw [ha2]; ring
    have hpow2N : (2 * (N : ℝ) * a ^ 2) ^ (2 * N) = (N : ℝ) ^ N * (N : ℝ) ^ N := by
      rw [h2Na2, two_mul, pow_add]
    have hsum1 : S 1 N = -(1 / (N : ℝ)) := by
      dsimp [S]; simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, ginibrePolyB_one, ha2]
      field_simp [hN_pos.ne']; ring
    have hpowN : (N : ℝ) ^ N = (N : ℝ) * (N : ℝ) ^ (N - 1) := by
      cases N with | zero => omega | succ m => simp [pow_succ']
    let rem₁ : ℝ := D N - 1 / 2 * ((2 * N * a ^ 2) ^ (2 * N) * Real.exp (-2 * N * a ^ 2) /
      ((2 * N - 1).factorial : ℝ)) * S 1 N
    have hdiff_eq : D N / scale N - (-1 / 2) = rem₁ / scale N := by
      dsimp [rem₁, scale, W]; rw [hsum1, hpow2N, hneg2Na2, hpowN]
      field_simp [hN_pos.ne', hW_pos.ne',
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * N - 1)) :
          ((2 * N - 1).factorial : ℝ) ≠ 0)]
    have hrhs_eq : ‖(2 * (N : ℝ) * a ^ 2) ^ (2 * N) * Real.exp (-2 * (N : ℝ) * a ^ 2) /
        ((2 * N - 1).factorial : ℝ) / (2 * (N : ℝ)) ^ 2‖ = scale N / (4 * (N : ℝ)) := by
      rw [Real.norm_eq_abs, hpow2N, hneg2Na2, abs_of_pos (by positivity)]
      dsimp [scale, W]; rw [hpowN]; field_simp [hN_pos.ne']; ring
    have hrem₁_eq : symplecticExpectedCount N (ginibrePotential 4) a -
        (N * a ^ 2 + 1 / 2 * ((2 * N * a ^ 2) ^ (2 * N) * Real.exp (-2 * N * a ^ 2) /
          ((2 * N - 1).factorial : ℝ)) * S 1 N -
          1 / 2 * ∑ k ∈ Finset.range N, (2 * N * a ^ 2) ^ (2 * k + 1) *
            Real.exp (-2 * N * a ^ 2) / ((2 * k + 1).factorial : ℝ)) = rem₁ := by
      dsimp [rem₁, D]; ring
    rw [Real.norm_eq_abs, hrem₁_eq, hrhs_eq] at hbound
    rw [hdiff_eq, Real.norm_eq_abs, abs_div, abs_of_pos hsc_pos, div_le_iff₀ hsc_pos]
    exact (hbound.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))).trans_eq
      (by ring)
  obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp h_lit
  let B : ℝ := ∑ k ∈ Finset.Icc 1 K, |ginibrePolyB k (1 / 2)| / (1 / 2 : ℝ) ^ (2 * k)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hlim_lit : Tendsto (fun N : ℕ ↦ D N / scale N) atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun N : ℕ ↦ (|C₂| + B) / (N : ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 2, hC₂] with N hN hbound
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
    have hW_pos : 0 < W N :=
      div_pos (mul_pos (pow_pos hN_pos _) (Real.exp_pos _))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have h2Na2 : 2 * (N : ℝ) * a ^ 2 = (N : ℝ) := by rw [ha2]; ring
    have hneg2Na2 : -2 * (N : ℝ) * a ^ 2 = -(N : ℝ) := by rw [ha2]; ring
    have hpow_ge : (N : ℝ) ≤ (N : ℝ) ^ (N - 1) := by
      simpa using pow_le_pow_right₀ hN1 (by omega : 1 ≤ N - 1)
    have hsc_ge : (N : ℝ) * W N ≤ scale N := mul_le_mul_of_nonneg_right hpow_ge hW_pos.le
    have hsc_pos : 0 < scale N := lt_of_lt_of_le (mul_pos hN_pos hW_pos) hsc_ge
    have hS_bound : |S K N| ≤ B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [ha2, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, abs_div, abs_div, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * k)),
        abs_of_pos (by positivity : (0 : ℝ) < (2 * (N : ℝ)) ^ k)]
      exact div_le_self (by positivity) (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * (N : ℝ)))
    have hrem_eq : symplecticExpectedCount N (ginibrePotential 4) a -
        (N * a ^ 2 + 1 / 2 * ((2 * N * a ^ 2) ^ N * Real.exp (-2 * N * a ^ 2) /
          ((2 * N - 1).factorial : ℝ)) * S K N -
          1 / 2 * ∑ k ∈ Finset.range N, (2 * N * a ^ 2) ^ (2 * k + 1) *
            Real.exp (-2 * N * a ^ 2) / ((2 * k + 1).factorial : ℝ)) =
        D N - 1 / 2 * W N * S K N := by
      dsimp [D, W]; rw [h2Na2, hneg2Na2]; ring
    have hrhs_lit : ‖(2 * (N : ℝ) * a ^ 2) ^ N * Real.exp (-2 * (N : ℝ) * a ^ 2) /
        ((2 * N - 1).factorial : ℝ) / (2 * (N : ℝ)) ^ (K + 1)‖ =
        W N / (2 * (N : ℝ)) ^ (K + 1) := by
      rw [Real.norm_eq_abs, h2Na2, hneg2Na2, abs_of_pos (div_pos hW_pos (by positivity))]
    change ‖symplecticExpectedCount N (ginibrePotential 4) a -
      (N * a ^ 2 + 1 / 2 * ((2 * N * a ^ 2) ^ N * Real.exp (-2 * N * a ^ 2) /
        ((2 * N - 1).factorial : ℝ)) * S K N -
        1 / 2 * ∑ k ∈ Finset.range N, (2 * N * a ^ 2) ^ (2 * k + 1) *
          Real.exp (-2 * N * a ^ 2) / ((2 * k + 1).factorial : ℝ))‖ ≤ _ at hbound
    rw [Real.norm_eq_abs, hrem_eq, hrhs_lit] at hbound
    have hrem_bound : |D N - 1 / 2 * W N * S K N| ≤ |C₂| * W N :=
      (hbound.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))).trans
        (mul_le_mul_of_nonneg_left
          (div_le_self hW_pos.le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * (N : ℝ))))
          (abs_nonneg C₂))
    have hD_bound : |D N| ≤ (|C₂| + B) * W N := by
      have htri : |D N| ≤ |D N - 1 / 2 * W N * S K N| + |1 / 2 * W N * S K N| := by
        simpa using abs_add_le (D N - 1 / 2 * W N * S K N) (1 / 2 * W N * S K N)
      have hterm2 : |1 / 2 * W N * S K N| ≤ B * W N := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hW_pos]
        linarith [mul_le_mul_of_nonneg_left hS_bound (by positivity : 0 ≤ 1 / 2 * W N),
          mul_nonneg hB_nonneg hW_pos.le]
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hsc_pos, div_le_iff₀ hsc_pos]
    calc
      |D N| ≤ (|C₂| + B) * W N := hD_bound
      _ = (|C₂| + B) / (N : ℝ) * ((N : ℝ) * W N) := by field_simp [hN_pos.ne']
      _ ≤ (|C₂| + B) / (N : ℝ) * scale N := mul_le_mul_of_nonneg_left hsc_ge (by positivity)
  have hcontra : (-1 / 2 : ℝ) = 0 := tendsto_nhds_unique hlim_true hlim_lit
  norm_num at hcontra

/-- Strict negativity of the exponential decay rate $2 \log a + 1 - a^2$ for $a \in (0, 1)$. -/
theorem two_mul_log_add_one_sub_sq_neg {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    2 * Real.log a + 1 - a ^ 2 < 0 := by
  have ha2_ne : a ^ 2 ≠ 1 := (by nlinarith [ha.1, ha.2] : a ^ 2 < 1).ne
  have hlog := Real.log_lt_sub_one_of_pos (sq_pos_of_pos ha.1) ha2_ne
  rw [Real.log_pow, Nat.cast_two] at hlog; linarith

/-- Stirling asymptotic equivalence for the complex Ginibre bulk prefactor ($a > 0$):
$\frac{(N a^2)^N e^{-N a^2}}{(N - 1)!} \sim \sqrt{\frac{N}{2\pi}}\, e^{N(2\log a + 1 - a^2)}$. -/
theorem isEquivalent_ginibre_complex_prefactor {a : ℝ} (ha : 0 < a) :
    (fun N : ℕ ↦ (N * a ^ 2) ^ N * Real.exp (-N * a ^ 2) / ((N - 1).factorial : ℝ)) ~[atTop]
      fun N : ℕ ↦ Real.sqrt (N / (2 * Real.pi)) * Real.exp (N * (2 * Real.log a + 1 - a ^ 2)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hstir_inv : Tendsto
      (fun N : ℕ ↦ (Real.sqrt (2 * (N : ℝ) * Real.pi) * ((N : ℝ) / Real.exp 1) ^ N) /
        (N.factorial : ℝ)) atTop (𝓝 1) := by
    have h1 := (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity)).mp Stirling.factorial_isEquivalent_stirling
    simpa [Pi.div_apply, inv_div] using h1.inv₀ one_ne_zero
  refine hstir_inv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp only [Pi.div_apply]
  let x : ℝ := ((m + 1 : ℕ) : ℝ)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hexp_split : Real.exp (x * (2 * Real.log a + 1 - a ^ 2)) =
      (a ^ 2) ^ (m + 1) * Real.exp 1 ^ (m + 1) * Real.exp (-x * a ^ 2) := by
    have h1 : x * (2 * Real.log a + 1 - a ^ 2) =
        ((m + 1 : ℕ) : ℝ) * Real.log (a ^ 2) + ((m + 1 : ℕ) : ℝ) * 1 + (-x * a ^ 2) := by
      dsimp [x]; rw [Real.log_pow, Nat.cast_two]; ring
    rw [h1, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log (sq_pos_of_pos ha),
      Real.exp_nat_mul]
  have hsqrt_mul : Real.sqrt (2 * x * Real.pi) * Real.sqrt (x / (2 * Real.pi)) = x := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * x * Real.pi * (x / (2 * Real.pi)) = x ^ 2 by field_simp [Real.pi_pos.ne'],
      Real.sqrt_sq hx_pos.le]
  have hsqrt_pos : 0 < Real.sqrt (x / (2 * Real.pi)) := by positivity
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  change (Real.sqrt (2 * x * Real.pi) * (x / Real.exp 1) ^ (m + 1)) / (x * (m.factorial : ℝ)) =
    ((x * a ^ 2) ^ (m + 1) * Real.exp (-x * a ^ 2) / (m.factorial : ℝ)) /
      (Real.sqrt (x / (2 * Real.pi)) * Real.exp (x * (2 * Real.log a + 1 - a ^ 2)))
  rw [hexp_split, mul_pow x (a ^ 2) (m + 1), div_pow x (Real.exp 1) (m + 1)]
  have hexp1_ne : Real.exp 1 ^ (m + 1) ≠ 0 := by positivity
  have ha2_pow_ne : (a ^ 2) ^ (m + 1) ≠ 0 := by positivity
  field_simp [hx_pos.ne', hfac_ne, hsqrt_pos.ne', hexp1_ne, ha2_pow_ne, (Real.exp_pos _).ne']
  rw [hsqrt_mul]

/-! ### 4. Microscopic origin rescaling and quartic small-$T$ asymptotics -/

/-- Microscopic origin limit of the complex Ginibre expected disc count ($\beta = 2$):
for fixed $T \ge 0$, $\lim_{N \to \infty} E_N^{(2)}(T / \sqrt{N}) = T^2$. -/
theorem tendsto_ginibre_complexExpectedCount_micro {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ ↦ complexExpectedCount N (ginibrePotential 2) (T / Real.sqrt N))
      atTop (𝓝 (T ^ 2)) := by
  refine (hasSum_regularizedGamma_add_one (sq_nonneg T)).tendsto_sum_nat.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [(ginibre_complexExpectedCount_eq hN (div_nonneg hT (Real.sqrt_nonneg _))).1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_pow, Real.sq_sqrt hN_pos.le, mul_div_cancel₀ _ hN_pos.ne']; push_cast; rfl

/-- Microscopic origin limit of the symplectic Ginibre expected disc count ($\beta = 4$):
for fixed $T \ge 0$,
$\lim_{N \to \infty} E_N^{(4)}(T / \sqrt{N}) = T^2 - \frac{1}{4}(1 - e^{-4 T^2})$. -/
theorem tendsto_ginibre_symplecticExpectedCount_micro {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ ↦ symplecticExpectedCount N (ginibrePotential 4) (T / Real.sqrt N))
      atTop (𝓝 (T ^ 2 - (1 - Real.exp (-4 * T ^ 2)) / 4)) := by
  refine (hasSum_regularizedGamma_two_mul_add_two (sq_nonneg T)).tendsto_sum_nat.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [(ginibre_symplecticExpectedCount_eq hN (div_nonneg hT (Real.sqrt_nonneg _))).1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_pow, Real.sq_sqrt hN_pos.le, mul_assoc 2 (N : ℝ), mul_div_cancel₀ _ hN_pos.ne']
  push_cast; rfl

/-- Quartic small-$T$ asymptotic behavior of the symplectic Ginibre microscopic expected count
limit: $T^2 - \frac{1}{4}(1 - e^{-4 T^2}) = 2 T^4 + O(T^6)$ as $T \to 0$. -/
theorem isBigO_ginibre_symplectic_micro_limit_sub_quartic :
    (fun T : ℝ ↦ T ^ 2 - (1 - Real.exp (-4 * T ^ 2)) / 4 - 2 * T ^ 4) =O[𝓝 0]
      fun T : ℝ ↦ T ^ 6 := by
  have hg2 : ∀ u : ℝ, 0 ≤ u → 0 ≤ 1 - u + u ^ 2 / 2 - Real.exp (-u) := by
    let g₂ : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
    have hderiv₂ : ∀ u : ℝ, HasDerivAt g₂ (u - 1 + Real.exp (-u)) u := fun u ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (0 - 1 + 2 * u / 2) u :=
        (((hasDerivAt_id u).const_sub 1).add ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv
          (by ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      exact (h1.sub h2).congr_deriv (by ring)
    have hmono₂ : MonotoneOn g₂ (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Differentiable.continuous fun u ↦ (hderiv₂ u).differentiableAt).continuousOn
        (fun u _ ↦ (hderiv₂ u).differentiableAt.differentiableWithinAt)
        fun u _ ↦ by rw [(hderiv₂ u).deriv]; linarith [Real.add_one_le_exp (-u)]
    intro u hu; simpa [g₂] using hmono₂ (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  have hg3 : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6) := by
    let g₃ : ℝ → ℝ := fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
    have hderiv₃ : ∀ u : ℝ, HasDerivAt g₃ (1 - u + u ^ 2 / 2 - Real.exp (-u)) u := fun u ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-u) * (-1)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
          (0 - 1 + 2 * u / 2 - 3 * u ^ 2 / 6) u :=
        ((((hasDerivAt_id u).const_sub 1).add ((hasDerivAt_pow 2 u).div_const 2)).sub
          ((hasDerivAt_pow 3 u).div_const 6)).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hmono₃ : MonotoneOn g₃ (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Differentiable.continuous fun u ↦ (hderiv₃ u).differentiableAt).continuousOn
        (fun u _ ↦ (hderiv₃ u).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by rw [(hderiv₃ u).deriv]; exact hg2 u (interior_subset hu)
    intro u hu; simpa [g₃] using hmono₃ (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  refine Asymptotics.isBigO_iff.mpr ⟨8 / 3, Eventually.of_forall fun T ↦ ?_⟩
  have hu : 0 ≤ 4 * T ^ 2 := by positivity
  have hhi := hg2 (4 * T ^ 2) hu
  have hlo := hg3 (4 * T ^ 2) hu
  have hid : T ^ 2 - (1 - Real.exp (-4 * T ^ 2)) / 4 - 2 * T ^ 4 =
      (Real.exp (-(4 * T ^ 2)) - (1 - (4 * T ^ 2) + (4 * T ^ 2) ^ 2 / 2)) / 4 := by
    rw [show -(4 * T ^ 2) = -4 * T ^ 2 by ring]; ring
  have ht6 : 0 ≤ T ^ 6 := by rw [show 6 = 2 * 3 by rfl, pow_mul]; positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg ht6, hid, abs_le]
  constructor <;> linarith

end Papers.arxiv_2206_08815
