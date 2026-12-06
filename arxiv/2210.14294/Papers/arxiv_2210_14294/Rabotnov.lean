module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basem Aref Frasin, "Partial sums of
   generalized Rabotnov function", arXiv:2210.14294, https://arxiv.org/abs/2210.14294. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.UnivalentFunctions.PartialSums
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Generalized and Normalized Rabotnov Functions

Defines the classical Rabotnov fractional exponential function $R_{\alpha, \beta}(z)$, the
three-parameter generalized Rabotnov function $R_{\alpha, \beta, \gamma}(z)$, and the normalized
generalized Rabotnov function
$$\mathbb{R}_{\alpha, \beta, \gamma}(z) = z + \sum_{n=1}^{\infty}
  \frac{\beta^n \Gamma(\gamma + \alpha)}{\Gamma((\gamma + \alpha)(n + 1))} z^{n+1}$$
of Frasin (`arXiv:2210.14294`, Section 1), together with their Mittag-Leffler representations,
entireness and membership in the normalized analytic class $\mathcal{A}$ when
$\mathrm{Re}(\gamma + \alpha) > 0$, Taylor partial sums $(\mathbb{R}_{\alpha, \beta, \gamma})_m$,
and the five classical exponential, hyperbolic, and trigonometric special cases.

## Main declarations

- `Papers.arxiv_2210_14294.rabotnov`: classical Rabotnov function $R_{\alpha, \beta}(z)$.
- `Papers.arxiv_2210_14294.genRabotnov`: generalized Rabotnov function
  $R_{\alpha, \beta, \gamma}(z)$, with specialization `genRabotnov_one_eq_rabotnov` and
  Mittag-Leffler identity `genRabotnov_eq_mul_mittagLeffler`.
- `Papers.arxiv_2210_14294.normGenRabotnovCoeff` and
  `Papers.arxiv_2210_14294.normGenRabotnov`: Maclaurin coefficients $A_n$ and normalized
  generalized Rabotnov function $\mathbb{R}_{\alpha, \beta, \gamma}(z)$, with entireness
  `differentiable_normGenRabotnov`, membership in $\mathcal{A}$
  `isNormalizedAnalytic_normGenRabotnov`, partial-sum formula
  `taylorPartialSum_normGenRabotnov`, and branch-power normalization relation
  `normGenRabotnov_eq_rpow_mul_genRabotnov`.
- `Papers.arxiv_2210_14294.normGenRabotnov_zero_neg_one_third_one`,
  `Papers.arxiv_2210_14294.normGenRabotnov_one_half_one_sq`,
  `Papers.arxiv_2210_14294.normGenRabotnov_one_neg_quarter_one_sq`,
  `Papers.arxiv_2210_14294.normGenRabotnov_one_one_one_sq`,
  `Papers.arxiv_2210_14294.normGenRabotnov_one_two_one_sq`: the five special cases of Remark 1.1.

## Source correspondence

In `main.tex` (`arXiv:2210.14294`, Section 1):

- Eq. (1): `rabotnov`, `rabotnov_eq_mul_mittagLeffler`.
- Eq. (2): `genRabotnov`, `genRabotnov_one_eq_rabotnov`,
  `genRabotnov_eq_mul_mittagLeffler`.
- Eq. (4) and partial sums $(\mathbb{R}_{\alpha, \beta, \gamma})_m$:
  `normGenRabotnovCoeff`, `normGenRabotnov`, `normGenRabotnov_eq_mul_mittagLeffler`,
  `normGenRabotnov_eq_rpow_mul_genRabotnov`, `isNormalizedAnalytic_normGenRabotnov`,
  `taylorPartialSum_normGenRabotnov`.
- Remark 1.1: `normGenRabotnov_zero_neg_one_third_one`,
  `normGenRabotnov_one_half_one_sq`, `normGenRabotnov_one_half_one_cpow`,
  `normGenRabotnov_one_neg_quarter_one_sq`, `normGenRabotnov_one_neg_quarter_one_cpow`,
  `normGenRabotnov_one_one_one_sq`, `normGenRabotnov_one_one_one_cpow`,
  `normGenRabotnov_one_two_one_sq`, `normGenRabotnov_one_two_one_cpow`.

## Formalization Notes

None in Section 1.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Nat Real

namespace Papers.arxiv_2210_14294

/-! ### Private Helpers -/

private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz
    rw [Complex.zero_cpow (by norm_num), sq, mul_zero]
  · rw [Complex.cpow_def_of_ne_zero hz, sq, ← Complex.exp_add]
    have hexp : Complex.log z * ((1 : ℂ) / 2) + Complex.log z * ((1 : ℂ) / 2) = Complex.log z := by
      ring
    rw [hexp, Complex.exp_log hz]

private lemma ofReal_mul_cpow_half {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ((r : ℂ) * z) ^ ((1 : ℂ) / 2) = (Real.sqrt r : ℂ) * z ^ ((1 : ℂ) / 2) := by
  by_cases hz : z = 0
  · subst hz
    rw [mul_zero, Complex.zero_cpow (by norm_num), mul_zero]
  · have hrz : (r : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz
    rw [Complex.cpow_def_of_ne_zero hrz, Complex.cpow_def_of_ne_zero hz,
      Complex.log_ofReal_mul hr hz, add_mul, Complex.exp_add]
    congr 1
    have hsqrt : (Real.sqrt r : ℂ) = ((r ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow]
    rw [hsqrt, Complex.ofReal_cpow hr.le, Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr hr.ne')]
    simp [Complex.ofReal_log hr.le]

/-! ### Classical, Generalized, and Normalized Rabotnov Functions -/

/-- The classical Rabotnov fractional exponential function
$R_{\alpha, \beta}(z) = z^\alpha \sum_{n=0}^{\infty}
\frac{\beta^n z^{n(1+\alpha)}}{\Gamma((n+1)(1+\alpha))}$ (Eq. (1)). -/
noncomputable def rabotnov (α β z : ℂ) : ℂ :=
  z ^ α * ∑' n : ℕ, β ^ n * z ^ ((n : ℂ) * (1 + α)) /
    Complex.Gamma (((n + 1 : ℕ) : ℂ) * (1 + α))

/-- Definitional unfolding of `rabotnov`. -/
lemma rabotnov_def (α β z : ℂ) :
    rabotnov α β z = z ^ α * ∑' n : ℕ, β ^ n * z ^ ((n : ℂ) * (1 + α)) /
      Complex.Gamma (((n + 1 : ℕ) : ℂ) * (1 + α)) := by rw [rabotnov]

/-- The three-parameter generalized Rabotnov function
$R_{\alpha, \beta, \gamma}(z) = z^\alpha \sum_{n=0}^{\infty}
\frac{\beta^n z^{n(\gamma+\alpha)}}{\Gamma((n+1)(\gamma+\alpha))}$ (Eq. (2)). -/
noncomputable def genRabotnov (α β γ z : ℂ) : ℂ :=
  z ^ α * ∑' n : ℕ, β ^ n * z ^ ((n : ℂ) * (γ + α)) /
    Complex.Gamma (((n + 1 : ℕ) : ℂ) * (γ + α))

/-- Definitional unfolding of `genRabotnov`. -/
lemma genRabotnov_def (α β γ z : ℂ) :
    genRabotnov α β γ z = z ^ α * ∑' n : ℕ, β ^ n * z ^ ((n : ℂ) * (γ + α)) /
      Complex.Gamma (((n + 1 : ℕ) : ℂ) * (γ + α)) := by rw [genRabotnov]

/-- Setting $\gamma = 1$ in $R_{\alpha, \beta, \gamma}(z)$ recovers the classical Rabotnov
function $R_{\alpha, \beta}(z)$. -/
@[simp, grind =]
theorem genRabotnov_one_eq_rabotnov (α β z : ℂ) : genRabotnov α β 1 z = rabotnov α β z := by
  rw [genRabotnov_def, rabotnov_def]

/-- Mittag-Leffler identity for `genRabotnov`:
$R_{\alpha, \beta, \gamma}(z) = z^\alpha E_{\gamma + \alpha, \gamma + \alpha}
(\beta z^{\gamma + \alpha})$. -/
theorem genRabotnov_eq_mul_mittagLeffler (α β γ z : ℂ) :
    genRabotnov α β γ z =
      z ^ α * Complex.mittagLeffler (γ + α) (γ + α) (β * z ^ (γ + α)) := by
  rw [genRabotnov_def, Complex.mittagLeffler_def]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [mul_pow, ← Complex.cpow_nat_mul z n (γ + α),
    show (γ + α) * (n : ℂ) + (γ + α) = ((n + 1 : ℕ) : ℂ) * (γ + α) by push_cast; ring]

/-- Mittag-Leffler identity for `rabotnov`:
$R_{\alpha, \beta}(z) = z^\alpha E_{1 + \alpha, 1 + \alpha}(\beta z^{1 + \alpha})$. -/
theorem rabotnov_eq_mul_mittagLeffler (α β z : ℂ) :
    rabotnov α β z =
      z ^ α * Complex.mittagLeffler (1 + α) (1 + α) (β * z ^ (1 + α)) := by
  rw [← genRabotnov_one_eq_rabotnov]
  exact genRabotnov_eq_mul_mittagLeffler α β 1 z

/-- Maclaurin coefficients of the normalized generalized Rabotnov function:
$c_0 = 0$, $c_1 = 1$, and
$c_{n+2} = A_{n+1} =
\frac{\beta^{n+1} \Gamma(\gamma + \alpha)}{\Gamma((\gamma + \alpha)(n + 2))}$. -/
noncomputable def normGenRabotnovCoeff (α β γ : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n + 2 => β ^ (n + 1) * Complex.Gamma (γ + α) / Complex.Gamma ((γ + α) * ((n + 2 : ℕ) : ℂ))

/-- Value of `normGenRabotnovCoeff` at $0$. -/
@[simp, grind =]
theorem normGenRabotnovCoeff_zero (α β γ : ℂ) : normGenRabotnovCoeff α β γ 0 = 0 := by
  rw [normGenRabotnovCoeff]

/-- Value of `normGenRabotnovCoeff` at $1$. -/
@[simp, grind =]
theorem normGenRabotnovCoeff_one (α β γ : ℂ) : normGenRabotnovCoeff α β γ 1 = 1 := by
  rw [normGenRabotnovCoeff]

/-- Value of `normGenRabotnovCoeff` at $n + 2$. -/
@[simp, grind =]
theorem normGenRabotnovCoeff_add_two (α β γ : ℂ) (n : ℕ) :
    normGenRabotnovCoeff α β γ (n + 2) =
      β ^ (n + 1) * Complex.Gamma (γ + α) / Complex.Gamma ((γ + α) * ((n + 2 : ℕ) : ℂ)) := by
  rw [normGenRabotnovCoeff]

/-- Unified formula `normGenRabotnovCoeff α β γ (n + 1)` whenever
`Complex.Gamma (γ + α) ≠ 0`. -/
theorem normGenRabotnovCoeff_succ_of_Gamma_ne_zero {α β γ : ℂ}
    (hG : Complex.Gamma (γ + α) ≠ 0) (n : ℕ) :
    normGenRabotnovCoeff α β γ (n + 1) =
      β ^ n * Complex.Gamma (γ + α) / Complex.Gamma ((γ + α) * ((n + 1 : ℕ) : ℂ)) := by
  cases n with
  | zero =>
    simp [normGenRabotnovCoeff_one, div_self hG]
  | succ m =>
    rw [normGenRabotnovCoeff_add_two]

/-- The normalized generalized Rabotnov function (Eq. (4)):
$$\mathbb{R}_{\alpha, \beta, \gamma}(z) = z + \sum_{n=1}^{\infty}
  \frac{\beta^n \Gamma(\gamma + \alpha)}{\Gamma((\gamma + \alpha)(n + 1))} z^{n+1}.$$ -/
noncomputable def normGenRabotnov (α β γ z : ℂ) : ℂ :=
  z + ∑' n : ℕ, normGenRabotnovCoeff α β γ (n + 2) * z ^ (n + 2)

/-- Definitional unfolding of `normGenRabotnov`. -/
lemma normGenRabotnov_def (α β γ z : ℂ) :
    normGenRabotnov α β γ z =
      z + ∑' n : ℕ, normGenRabotnovCoeff α β γ (n + 2) * z ^ (n + 2) := by
  rw [normGenRabotnov]

/-- `normGenRabotnov` vanishes at $z = 0$. -/
@[simp, grind =]
theorem normGenRabotnov_zero (α β γ : ℂ) : normGenRabotnov α β γ 0 = 0 := by
  simp [normGenRabotnov_def, zero_pow (Nat.succ_ne_zero _)]

/-- Power-series summability of `normGenRabotnovCoeff α β γ n * z ^ n` for
$\mathrm{Re}(\gamma + \alpha) > 0$. -/
theorem summable_norm_normGenRabotnovCoeff_mul_pow {α β γ : ℂ}
    (hγα : 0 < (γ + α).re) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖normGenRabotnovCoeff α β γ n * z ^ n‖ := by
  rw [← summable_nat_add_iff 2]
  have hml := ((Complex.summable_norm_mittagLeffler_term hγα (γ + α) (β * z)).comp_injective
    (add_left_injective 1)).mul_left (‖Complex.Gamma (γ + α)‖ * ‖z‖)
  refine hml.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  dsimp only [Function.comp_apply]
  simp only [normGenRabotnovCoeff_add_two, norm_mul, norm_div, norm_pow]
  have harg : (γ + α) * ((n + 1 : ℕ) : ℂ) + (γ + α) = (γ + α) * ((n + 2 : ℕ) : ℂ) := by
    push_cast; ring
  rw [harg]
  have hpow : ‖z‖ ^ (n + 2) = ‖z‖ ^ (n + 1) * ‖z‖ := by ring
  rw [hpow]
  have heq :
      ‖β‖ ^ (n + 1) * ‖Complex.Gamma (γ + α)‖ /
        ‖Complex.Gamma ((γ + α) * ((n + 2 : ℕ) : ℂ))‖ * (‖z‖ ^ (n + 1) * ‖z‖) =
      ‖Complex.Gamma (γ + α)‖ * ‖z‖ *
        ((‖β‖ * ‖z‖) ^ (n + 1) / ‖Complex.Gamma ((γ + α) * ((n + 2 : ℕ) : ℂ))‖) := by
    rw [mul_pow]; ring
  exact heq.le

/-- Power-series expansion
`HasSum (fun n ↦ normGenRabotnovCoeff α β γ n * z ^ n) (normGenRabotnov α β γ z)`
for $\mathrm{Re}(\gamma + \alpha) > 0$. -/
theorem hasSum_normGenRabotnov {α β γ : ℂ} (hγα : 0 < (γ + α).re) (z : ℂ) :
    HasSum (fun n : ℕ ↦ normGenRabotnovCoeff α β γ n * z ^ n) (normGenRabotnov α β γ z) := by
  have hsum : Summable fun n : ℕ ↦ normGenRabotnovCoeff α β γ n * z ^ n :=
    (summable_norm_normGenRabotnovCoeff_mul_pow hγα z).of_norm
  rw [← hasSum_nat_add_iff' 2]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [normGenRabotnovCoeff_zero, zero_mul, normGenRabotnovCoeff_one, pow_one, one_mul,
    zero_add]
  rw [normGenRabotnov_def, add_comm z, add_sub_cancel_right]
  exact (hsum.comp_injective (add_left_injective 2)).hasSum

/-- Mittag-Leffler identity for the normalized generalized Rabotnov function (when
$\mathrm{Re}(\gamma + \alpha) > 0$):
$$\mathbb{R}_{\alpha, \beta, \gamma}(z) =
  z\,\Gamma(\gamma + \alpha)\,E_{\gamma + \alpha, \gamma + \alpha}(\beta z).$$ -/
theorem normGenRabotnov_eq_mul_mittagLeffler {α β γ : ℂ}
    (hγα : 0 < (γ + α).re) (z : ℂ) :
    normGenRabotnov α β γ z =
      z * Complex.Gamma (γ + α) * Complex.mittagLeffler (γ + α) (γ + α) (β * z) := by
  have hG : Complex.Gamma (γ + α) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hγα
  have hml := (Complex.hasSum_mittagLeffler hγα (γ + α) (β * z)).mul_left
    (z * Complex.Gamma (γ + α))
  rw [← hasSum_nat_add_iff' 1] at hml
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, mul_zero, zero_add, one_div] at hml
  have h0 : z * Complex.Gamma (γ + α) * (Complex.Gamma (γ + α))⁻¹ = z := by
    field_simp [hG]
  rw [h0] at hml
  have hsum : Summable fun n : ℕ ↦ normGenRabotnovCoeff α β γ n * z ^ n :=
    (summable_norm_normGenRabotnovCoeff_mul_pow hγα z).of_norm
  have htail : HasSum (fun n : ℕ ↦ normGenRabotnovCoeff α β γ (n + 2) * z ^ (n + 2))
      (∑' n : ℕ, normGenRabotnovCoeff α β γ (n + 2) * z ^ (n + 2)) :=
    (hsum.comp_injective (add_left_injective 2)).hasSum
  have hcongr : (fun n : ℕ ↦ z * Complex.Gamma (γ + α) *
      ((β * z) ^ (n + 1) / Complex.Gamma ((γ + α) * ((n + 1 : ℕ) : ℂ) + (γ + α)))) =
      fun n : ℕ ↦ normGenRabotnovCoeff α β γ (n + 2) * z ^ (n + 2) := by
    ext n
    simp only [normGenRabotnovCoeff_add_two]
    have harg : (γ + α) * ((n + 1 : ℕ) : ℂ) + (γ + α) = (γ + α) * ((n + 2 : ℕ) : ℂ) := by
      push_cast; ring
    rw [harg, mul_pow, show z ^ (n + 2) = z * z ^ (n + 1) by ring]
    ring
  rw [hcongr] at hml
  have huniq := hml.unique htail
  rw [normGenRabotnov_def]
  linear_combination -huniq

/-- Complex branch-power normalization relation from Eq. (4): for real
$\alpha \ge 0$, $\gamma \ge 1$, $\beta \in \mathbb{C}$, and any $z \in \mathbb{C}$,
$$z^{\frac{\gamma}{\gamma + \alpha}} \Gamma(\gamma + \alpha)
  R_{\alpha, \beta, \gamma}\!\left(z^{\frac{1}{\gamma + \alpha}}\right) =
  \mathbb{R}_{\alpha, \beta, \gamma}(z).$$ -/
theorem normGenRabotnov_eq_rpow_mul_genRabotnov {α γ : ℝ} (hα : 0 ≤ α) (hγ : 1 ≤ γ)
    (β z : ℂ) :
    (z ^ ((γ : ℂ) / ((γ : ℂ) + (α : ℂ)))) * Complex.Gamma ((γ : ℂ) + (α : ℂ)) *
        genRabotnov (α : ℂ) β (γ : ℂ) (z ^ ((1 : ℂ) / ((γ : ℂ) + (α : ℂ)))) =
      normGenRabotnov (α : ℂ) β (γ : ℂ) z := by
  have hs_ge : 1 ≤ γ + α := by linarith
  have hs_pos : 0 < γ + α := by linarith
  have hs_ne : ((γ : ℂ) + (α : ℂ)) ≠ 0 := by exact_mod_cast hs_pos.ne'
  by_cases hz : z = 0
  · subst hz
    have hγ_pos : 0 < γ := by linarith
    have hexp : ((γ : ℂ) / ((γ : ℂ) + (α : ℂ))) ≠ 0 :=
      div_ne_zero (by exact_mod_cast hγ_pos.ne') hs_ne
    rw [Complex.zero_cpow hexp, zero_mul, zero_mul, normGenRabotnov_zero]
  · have hγα_re : 0 < ((γ : ℂ) + (α : ℂ)).re := by simpa using hs_pos
    rw [genRabotnov_eq_mul_mittagLeffler, normGenRabotnov_eq_mul_mittagLeffler hγα_re]
    set s : ℝ := γ + α
    have hs_eq : ((γ : ℂ) + (α : ℂ)) = (s : ℂ) := by push_cast [s]; rfl
    set ζ : ℂ := Complex.log z * ((1 : ℂ) / (s : ℂ))
    have him : ζ.im = z.arg / s := by
      have h1 : ((1 : ℂ) / (s : ℂ)) = ((s⁻¹ : ℝ) : ℂ) := by push_cast; rw [one_div]
      rw [show ζ = Complex.log z * ((s⁻¹ : ℝ) : ℂ) by rw [← h1],
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.log_im, div_eq_mul_inv]
    have him_gt : -Real.pi < ζ.im := by
      rw [him, lt_div_iff₀ hs_pos]
      have hpi : Real.pi ≤ Real.pi * s := le_mul_of_one_le_right Real.pi_pos.le hs_ge
      linarith [Complex.neg_pi_lt_arg z]
    have him_le : ζ.im ≤ Real.pi := by
      rw [him, div_le_iff₀ hs_pos]
      have hpi : Real.pi ≤ Real.pi * s := le_mul_of_one_le_right Real.pi_pos.le hs_ge
      linarith [Complex.arg_le_pi z]
    set w : ℂ := z ^ ((1 : ℂ) / ((γ : ℂ) + (α : ℂ)))
    have hw_exp : w = Complex.exp ζ := by
      dsimp only [w, ζ]
      rw [Complex.cpow_def_of_ne_zero hz, hs_eq]
    have hw_ne : w ≠ 0 := by rw [hw_exp]; exact Complex.exp_ne_zero _
    have hlog_w : Complex.log w = ζ := by
      rw [hw_exp]
      exact Complex.log_exp him_gt him_le
    have hinner : w ^ ((γ : ℂ) + (α : ℂ)) = z := by
      rw [Complex.cpow_def_of_ne_zero hw_ne, hlog_w, hs_eq]
      dsimp only [ζ]
      rw [mul_assoc, one_div_mul_cancel (by exact_mod_cast hs_pos.ne'), mul_one,
        Complex.exp_log hz]
    have houter : z ^ ((γ : ℂ) / ((γ : ℂ) + (α : ℂ))) * w ^ (α : ℂ) = z := by
      rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hw_ne, hlog_w,
        ← Complex.exp_add, hs_eq]
      dsimp only [ζ]
      have hexp : Complex.log z * ((γ : ℂ) / (s : ℂ)) +
          Complex.log z * ((1 : ℂ) / (s : ℂ)) * (α : ℂ) = Complex.log z := by
        have hsum : (γ : ℂ) / (s : ℂ) + (1 : ℂ) / (s : ℂ) * (α : ℂ) = 1 := by
          have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
          field_simp [hs0]
          exact hs_eq
        calc Complex.log z * ((γ : ℂ) / (s : ℂ)) +
              Complex.log z * ((1 : ℂ) / (s : ℂ)) * (α : ℂ)
            = Complex.log z * ((γ : ℂ) / (s : ℂ) + (1 : ℂ) / (s : ℂ) * (α : ℂ)) := by ring
          _ = Complex.log z * 1 := by rw [hsum]
          _ = Complex.log z := mul_one _
      rw [hexp, Complex.exp_log hz]
    rw [hinner]
    linear_combination Complex.Gamma ((γ : ℂ) + (α : ℂ)) *
      Complex.mittagLeffler ((γ : ℂ) + (α : ℂ)) ((γ : ℂ) + (α : ℂ)) (β * z) * houter

/-- `normGenRabotnov α β γ` is entire complex differentiable on $\mathbb{C}$ when
$\mathrm{Re}(\gamma + \alpha) > 0$. -/
theorem differentiable_normGenRabotnov {α β γ : ℂ} (hγα : 0 < (γ + α).re) :
    Differentiable ℂ (normGenRabotnov α β γ) := by
  have heq : normGenRabotnov α β γ =
      fun z ↦ z * Complex.Gamma (γ + α) * Complex.mittagLeffler (γ + α) (γ + α) (β * z) :=
    funext (normGenRabotnov_eq_mul_mittagLeffler hγα)
  rw [heq]
  exact (differentiable_id.mul_const _).mul
    ((Complex.differentiable_mittagLeffler hγα (γ + α)).comp
      ((differentiable_const β).mul differentiable_id))

/-- `normGenRabotnov α β γ` is complex differentiable on `Metric.ball (0 : ℂ) 1` when
$\mathrm{Re}(\gamma + \alpha) > 0$. -/
theorem differentiableOn_normGenRabotnov_ball {α β γ : ℂ} (hγα : 0 < (γ + α).re) :
    DifferentiableOn ℂ (normGenRabotnov α β γ) (Metric.ball 0 1) :=
  (differentiable_normGenRabotnov hγα).differentiableOn

/-- Derivative at $0$: `(normGenRabotnov α β γ)' 0 = 1` when $\mathrm{Re}(\gamma + \alpha) > 0$. -/
theorem deriv_normGenRabotnov_zero {α β γ : ℂ} (hγα : 0 < (γ + α).re) :
    deriv (normGenRabotnov α β γ) 0 = 1 := by
  have heq : normGenRabotnov α β γ =
      fun z ↦ z * (Complex.Gamma (γ + α) * Complex.mittagLeffler (γ + α) (γ + α) (β * z)) :=
    funext fun z ↦ by rw [normGenRabotnov_eq_mul_mittagLeffler hγα z]; ring
  rw [heq]
  have hd : HasDerivAt
      (fun z ↦ z * (Complex.Gamma (γ + α) * Complex.mittagLeffler (γ + α) (γ + α) (β * z)))
      (1 * (Complex.Gamma (γ + α) * Complex.mittagLeffler (γ + α) (γ + α) (β * 0)) +
        0 * deriv
          (fun z ↦ Complex.Gamma (γ + α) * Complex.mittagLeffler (γ + α) (γ + α) (β * z)) 0) 0 :=
    (hasDerivAt_id 0).mul
      (((Complex.differentiable_mittagLeffler hγα (γ + α)).comp
        ((differentiable_const β).mul differentiable_id)).const_mul _).differentiableAt.hasDerivAt
  rw [hd.deriv, mul_zero, zero_mul, add_zero, one_mul, Complex.mittagLeffler_zero,
    mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hγα)]

/-- The normalized generalized Rabotnov function belongs to the normalized analytic class
$\mathcal{A}$ (`Complex.IsNormalizedAnalytic`) whenever $\mathrm{Re}(\gamma + \alpha) > 0$. -/
theorem isNormalizedAnalytic_normGenRabotnov {α β γ : ℂ} (hγα : 0 < (γ + α).re) :
    Complex.IsNormalizedAnalytic (normGenRabotnov α β γ) := by
  rw [Complex.isNormalizedAnalytic_iff]
  exact ⟨differentiableOn_normGenRabotnov_ball hγα, normGenRabotnov_zero α β γ,
    deriv_normGenRabotnov_zero hγα⟩

/-- Taylor coefficients of `normGenRabotnov α β γ` at $0$ agree with
`normGenRabotnovCoeff α β γ`. -/
theorem iteratedDeriv_normGenRabotnov_zero_div_factorial {α β γ : ℂ}
    (hγα : 0 < (γ + α).re) (n : ℕ) :
    iteratedDeriv n (normGenRabotnov α β γ) 0 / (n.factorial : ℂ) =
      normGenRabotnovCoeff α β γ n := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (normGenRabotnovCoeff α β γ)
  have hp : HasFPowerSeriesOnBall (normGenRabotnov α β γ) p 0 1 := by
    have hrad : (1 : ENNReal) ≤ FormalMultilinearSeries.radius p := by
      refine ENNReal.le_of_forall_nnreal_lt fun ρ _ ↦ ?_
      have hlim : Tendsto (fun k : ℕ ↦
          ‖normGenRabotnovCoeff α β γ k * ((ρ : ℝ) : ℂ) ^ k‖) atTop (𝓝 0) := by
        simpa [Nat.cofinite_eq_atTop] using
          (summable_norm_normGenRabotnovCoeff_mul_pow (β := β) hγα
            ((ρ : ℝ) : ℂ)).tendsto_cofinite_zero.norm
      obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
      exact FormalMultilinearSeries.le_radius_of_bound p C fun k ↦ by
        simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
          Real.norm_of_nonneg ρ.2, Real.norm_of_nonneg (norm_nonneg _)] using
          mem_closedBall_zero_iff.mp (hC ⟨k, rfl⟩)
    exact
      { r_le := hrad
        r_pos := zero_lt_one
        hasSum := fun {y} _ ↦ by
          rw [zero_add]
          exact (hasSum_normGenRabotnov hγα y).congr_fun fun k ↦ by
            rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  have hrad_pos : (0 : ENNReal) < FormalMultilinearSeries.radius p :=
    zero_lt_one.trans_le hp.r_le
  have hev : normGenRabotnov α β γ =ᶠ[𝓝 (0 : ℂ)]
      FormalMultilinearSeries.ofScalarsSum (E := ℂ) (normGenRabotnovCoeff α β γ) :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz ↦ by
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      exact (hasSum_normGenRabotnov hγα z).tsum_eq.symm
  rw [hev.iteratedDeriv_eq,
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero (normGenRabotnovCoeff α β γ) hrad_pos n,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- The $m$-th partial sum $(\mathbb{R}_{\alpha, \beta, \gamma})_m(z) =
z + \sum_{n=1}^{m} A_n z^{n+1}$, realized as
`Complex.maclaurinPartialSum (normGenRabotnov α β γ) (m + 2) z`. -/
theorem taylorPartialSum_normGenRabotnov {α β γ : ℂ} (hγα : 0 < (γ + α).re) (m : ℕ) (z : ℂ) :
    Complex.maclaurinPartialSum (normGenRabotnov α β γ) (m + 2) z =
      z + ∑ n ∈ Finset.range m, normGenRabotnovCoeff α β γ (n + 2) * z ^ (n + 2) := by
  rw [Complex.maclaurinPartialSum_apply, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [iteratedDeriv_normGenRabotnov_zero_div_factorial hγα, normGenRabotnovCoeff_zero,
    zero_mul, add_zero]
  rw [normGenRabotnovCoeff_one, pow_one, one_mul, add_comm]

/-- For $m = 0$, the zeroth partial sum satisfies
$(\mathbb{R}_{\alpha, \beta, \gamma})_0(z) = z$. -/
theorem taylorPartialSum_normGenRabotnov_zero {α β γ : ℂ} (hγα : 0 < (γ + α).re) (z : ℂ) :
    Complex.maclaurinPartialSum (normGenRabotnov α β γ) 2 z = z := by
  simpa using taylorPartialSum_normGenRabotnov hγα 0 z

/-! ### Five Special Cases (Remark 1.1) -/

/-- Special case (1) of Remark 1.1: $\mathbb{R}_{0, -1/3, 1}(z) = z \exp(-z / 3)$. -/
theorem normGenRabotnov_zero_neg_one_third_one (z : ℂ) :
    normGenRabotnov 0 (-1 / 3) 1 z = z * Complex.exp (-z / 3) := by
  rw [normGenRabotnov_eq_mul_mittagLeffler (by simp)]
  have h1 : (1 : ℂ) + 0 = 1 := add_zero 1
  rw [h1, Complex.Gamma_one, mul_one, Complex.mittagLeffler_one_one]
  congr 2; ring

/-- Special case (2) of Remark 1.1 in square-root coordinates $z = 2 w^2$:
$\mathbb{R}_{1, 1/2, 1}(2 w^2) = 2 w \sinh w$. -/
theorem normGenRabotnov_one_half_one_sq (w : ℂ) :
    normGenRabotnov 1 (1 / 2) 1 (2 * w ^ 2) = 2 * w * Complex.sinh w := by
  rw [normGenRabotnov_eq_mul_mittagLeffler (by norm_num)]
  have h2 : (1 : ℂ) + 1 = 2 := one_add_one_eq_two
  have hG2 : Complex.Gamma 2 = 1 := by simp [Nat.factorial_one]
  rw [h2, hG2, mul_one]
  have harg : (1 / 2 : ℂ) * (2 * w ^ 2) = w ^ 2 := by ring
  rw [harg,
    show 2 * w ^ 2 * Complex.mittagLeffler 2 2 (w ^ 2) =
      2 * w * (w * Complex.mittagLeffler 2 2 (w ^ 2)) by ring,
    Complex.mul_mittagLeffler_two_two_sq]

/-- Special case (2) of Remark 1.1 in principal square-root form $z^{1/2}$:
$\mathbb{R}_{1, 1/2, 1}(z) = (2 z)^{1/2}\,\sinh((z / 2)^{1/2})$. -/
theorem normGenRabotnov_one_half_one_cpow (z : ℂ) :
    normGenRabotnov 1 (1 / 2) 1 z =
      (2 * z) ^ ((1 : ℂ) / 2) * Complex.sinh ((z / 2) ^ ((1 : ℂ) / 2)) := by
  set w : ℂ := (z / 2) ^ ((1 : ℂ) / 2)
  have hz_eq : z = 2 * w ^ 2 := by
    dsimp only [w]
    rw [cpow_half_sq]
    ring
  have h2z : (2 * z) ^ ((1 : ℂ) / 2) = 2 * w := by
    have h4 : (2 * z : ℂ) = ((4 : ℝ) : ℂ) * (z / 2) := by push_cast; ring
    rw [h4, ofReal_mul_cpow_half (by norm_num : (0 : ℝ) < 4)]
    have hsqrt4 : (Real.sqrt 4 : ℂ) = 2 := by
      have h4r : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4r, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hsqrt4]
  calc normGenRabotnov 1 (1 / 2) 1 z
      = normGenRabotnov 1 (1 / 2) 1 (2 * w ^ 2) := by rw [← hz_eq]
    _ = 2 * w * Complex.sinh w := normGenRabotnov_one_half_one_sq w
    _ = (2 * z) ^ ((1 : ℂ) / 2) * Complex.sinh w := by rw [← h2z]

/-- Special case (3) of Remark 1.1 in square-root coordinates $z = 4 w^2$:
$\mathbb{R}_{1, -1/4, 1}(4 w^2) = 4 w \sin w$. -/
theorem normGenRabotnov_one_neg_quarter_one_sq (w : ℂ) :
    normGenRabotnov 1 (-1 / 4) 1 (4 * w ^ 2) = 4 * w * Complex.sin w := by
  rw [normGenRabotnov_eq_mul_mittagLeffler (by norm_num)]
  have h2 : (1 : ℂ) + 1 = 2 := one_add_one_eq_two
  have hG2 : Complex.Gamma 2 = 1 := by simp [Nat.factorial_one]
  rw [h2, hG2, mul_one]
  have harg : (-1 / 4 : ℂ) * (4 * w ^ 2) = -w ^ 2 := by ring
  rw [harg,
    show 4 * w ^ 2 * Complex.mittagLeffler 2 2 (-w ^ 2) =
      4 * w * (w * Complex.mittagLeffler 2 2 (-w ^ 2)) by ring,
    Complex.mul_mittagLeffler_two_two_neg_sq]

/-- Special case (3) of Remark 1.1 in principal square-root form $z^{1/2}$:
$\mathbb{R}_{1, -1/4, 1}(z) = 2 z^{1/2}\,\sin(z^{1/2} / 2)$. -/
theorem normGenRabotnov_one_neg_quarter_one_cpow (z : ℂ) :
    normGenRabotnov 1 (-1 / 4) 1 z =
      2 * z ^ ((1 : ℂ) / 2) * Complex.sin (z ^ ((1 : ℂ) / 2) / 2) := by
  set w : ℂ := z ^ ((1 : ℂ) / 2) / 2
  have hz_eq : z = 4 * w ^ 2 := by
    dsimp only [w]
    have hsq : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := cpow_half_sq z
    linear_combination -hsq
  calc normGenRabotnov 1 (-1 / 4) 1 z
      = normGenRabotnov 1 (-1 / 4) 1 (4 * w ^ 2) := by rw [← hz_eq]
    _ = 4 * w * Complex.sin w := normGenRabotnov_one_neg_quarter_one_sq w
    _ = 2 * z ^ ((1 : ℂ) / 2) * Complex.sin (z ^ ((1 : ℂ) / 2) / 2) := by
        dsimp only [w]; ring

/-- Special case (4) of Remark 1.1 in square-root coordinates $z = w^2$:
$\mathbb{R}_{1, 1, 1}(w^2) = w \sinh w$. -/
theorem normGenRabotnov_one_one_one_sq (w : ℂ) :
    normGenRabotnov 1 1 1 (w ^ 2) = w * Complex.sinh w := by
  rw [normGenRabotnov_eq_mul_mittagLeffler (by norm_num)]
  have h2 : (1 : ℂ) + 1 = 2 := one_add_one_eq_two
  have hG2 : Complex.Gamma 2 = 1 := by simp [Nat.factorial_one]
  rw [h2, hG2, mul_one, one_mul,
    show w ^ 2 * Complex.mittagLeffler 2 2 (w ^ 2) =
      w * (w * Complex.mittagLeffler 2 2 (w ^ 2)) by ring,
    Complex.mul_mittagLeffler_two_two_sq]

/-- Special case (4) of Remark 1.1 in principal square-root form $z^{1/2}$:
$\mathbb{R}_{1, 1, 1}(z) = z^{1/2}\,\sinh(z^{1/2})$. -/
theorem normGenRabotnov_one_one_one_cpow (z : ℂ) :
    normGenRabotnov 1 1 1 z = z ^ ((1 : ℂ) / 2) * Complex.sinh (z ^ ((1 : ℂ) / 2)) := by
  calc normGenRabotnov 1 1 1 z
      = normGenRabotnov 1 1 1 ((z ^ ((1 : ℂ) / 2)) ^ 2) := by rw [cpow_half_sq]
    _ = z ^ ((1 : ℂ) / 2) * Complex.sinh (z ^ ((1 : ℂ) / 2)) := normGenRabotnov_one_one_one_sq _

/-- Special case (5) of Remark 1.1 in square-root coordinates $z = w^2 / 2$:
$\mathbb{R}_{1, 2, 1}(w^2 / 2) = \frac{1}{2} w \sinh w$. -/
theorem normGenRabotnov_one_two_one_sq (w : ℂ) :
    normGenRabotnov 1 2 1 (w ^ 2 / 2) = (1 / 2 : ℂ) * w * Complex.sinh w := by
  rw [normGenRabotnov_eq_mul_mittagLeffler (by norm_num)]
  have h2 : (1 : ℂ) + 1 = 2 := one_add_one_eq_two
  have hG2 : Complex.Gamma 2 = 1 := by simp [Nat.factorial_one]
  rw [h2, hG2, mul_one]
  have harg : (2 : ℂ) * (w ^ 2 / 2) = w ^ 2 := by ring
  rw [harg,
    show w ^ 2 / 2 * Complex.mittagLeffler 2 2 (w ^ 2) =
      (1 / 2 : ℂ) * w * (w * Complex.mittagLeffler 2 2 (w ^ 2)) by ring,
    Complex.mul_mittagLeffler_two_two_sq]

/-- Special case (5) of Remark 1.1 in principal square-root form $z^{1/2}$:
$\mathbb{R}_{1, 2, 1}(z) = \frac{1}{2} (2 z)^{1/2}\,\sinh((2 z)^{1/2})$. -/
theorem normGenRabotnov_one_two_one_cpow (z : ℂ) :
    normGenRabotnov 1 2 1 z =
      (1 / 2 : ℂ) * (2 * z) ^ ((1 : ℂ) / 2) * Complex.sinh ((2 * z) ^ ((1 : ℂ) / 2)) := by
  set w : ℂ := (2 * z) ^ ((1 : ℂ) / 2)
  have hz_eq : z = w ^ 2 / 2 := by
    dsimp only [w]
    have hsq : ((2 * z) ^ ((1 : ℂ) / 2)) ^ 2 = 2 * z := cpow_half_sq (2 * z)
    linear_combination -hsq / 2
  calc normGenRabotnov 1 2 1 z
      = normGenRabotnov 1 2 1 (w ^ 2 / 2) := by rw [← hz_eq]
    _ = (1 / 2 : ℂ) * w * Complex.sinh w := normGenRabotnov_one_two_one_sq w

end Papers.arxiv_2210_14294
