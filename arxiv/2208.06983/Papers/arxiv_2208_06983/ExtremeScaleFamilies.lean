module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Cole Thierrin, Fady Alajaji, Tamás
   Linder, "R\'{e}nyi Cross-Entropy Measures for Common Distributions and Processes with
   Memory", arXiv:2208.06983 (v2), https://arxiv.org/abs/2208.06983v2, DOI:
   https://doi.org/10.3390/e24101417. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06983.Defs
public import Papers.arxiv_2208_06983.GammaChiFamilies
public import TauCeti.Probability.Distributions.Gumbel.PDF
public import TauCeti.Probability.Distributions.Laplace.Basic
public import Mathlib.Probability.Distributions.Pareto
public import PaperLib.Probability.Distributions.Rayleigh

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Rényi and Natural Rényi Differential Cross-Entropies for Gumbel, Laplace, and Scale Families

Closed-form expressions for the Rényi differential cross-entropy `h_α(f₁; f₂)` and Natural Rényi
differential cross-entropy `h̃_α(f₁; f₂)` (`0 < α`, `α ≠ 1`) for the remaining five non-Gaussian
distribution families in Section 3 (Tables 1 and 2) of Thierrin, Alajaji, and Linder
(`arXiv:2208.06983v2`): Gumbel, Laplace, Maxwell–Boltzmann, Pareto, and Rayleigh.

## Main declarations

- `gumbel_diffRenyiCrossEntropy`, `gumbel_diffNaturalRenyiCrossEntropy`: Gumbel family
  (`μ₁, μ₂, β`).
- `laplace_diffRenyiCrossEntropy`, `laplace_diffNaturalRenyiCrossEntropy`: zero-mean Laplace
  family (`b₁, b₂`).
- `maxwellBoltzmannPDFReal_eq`, `maxwellBoltzmann_diffRenyiCrossEntropy`,
  `maxwellBoltzmann_diffRenyiCrossEntropy_table1`, `maxwellBoltzmann_diffNaturalRenyiCrossEntropy`:
  normalized Maxwell–Boltzmann family (`chiPDFReal 3 σ`, parameters `σ₁, σ₂`).
- `pareto_diffRenyiCrossEntropy`, `pareto_diffNaturalRenyiCrossEntropy`: Pareto family
  (`m, λ₁, λ₂`).
- `rayleigh_diffRenyiCrossEntropy`, `rayleigh_diffNaturalRenyiCrossEntropy`: Rayleigh family
  (`σ₁, σ₂`).

## Source correspondence

- `conference_101719.tex`, Section 3, Table 1, Table 2, and Appendix A.

## Formalization Notes

- **Gumbel**: Table 1 prints `ln(Γ(2 - α) / β)` instead of
  `ln Γ(α) + (1 - α) ln β`, uses `exp(-μᵢ / β)` instead of `exp(μᵢ / β)` in `η_h`, and reverses
  the signs of `μ₁` and `μ₂`; Table 2 similarly prints `Γ(2 - α)` instead
  of `Γ(α)`, uses `exp(-μᵢ / β)` instead of `exp(μᵢ / β)` in `η_α`, prints `-ln(α β)` instead of
  `-α ln α + (1 - α) ln β`, and reverses signs on the `μ₁, μ₂` terms.
- **Laplace**: Table 1 prints `ln(b₂ / (2 b_h))` with `b_h := b₂ + (1 - α) b₁` instead of
  `ln(b₂ / (b₂ + (α - 1) b₁))`; Table 2 prints `(ln b_α + ln(α b₁)) / (1 - α)` instead of
  `ln(b_α b₁ / α) / (1 - α)`.
- **Maxwell–Boltzmann**: Appendix A prints the unnormalized density
  `2 x² / √(π σ⁶) exp(-x² / (2 σ²))` (which integrates to `√2`); the normalized Maxwell–Boltzmann
  density is `√(2 / π) (x² / σ³) exp(-x² / (2 σ²)) = chiPDFReal 3 σ x`. Table 1 is exact for
  `0 < α` via Legendre's Gamma duplication formula; Table 2 differs in the signs of `ln α` and
  `ln(σ₁²)`, omits `3 / 2 * ln(σ_α²)` outside `(1 - α)⁻¹`, writes `3 / 2` for `3 α / 2` and
  `σ_α` for `σ_α²`, and prints `-α ln(√π / 2)` instead of `-ln(√π / 2)`.
- **Pareto**: Appendix A prints `a m^a x^{-(1+m)}` and `\mathbb{S}+(m,\infty)` instead of
  `a m^a x^{-(1+a)}` and `\mathbb{S} = (m, \infty)`. Table 1 prints `-ln m` instead of `+ln m`;
  Table 2 prints `-ln(λ₂ m)` instead of `+ln m - ln λ₂`, prints `ln(1 - α (λ₁ - 1))` instead of
  `ln(α (λ₁ + 1) - 1)`, and omits `0 < α * (λ₁ + 1) - 1`.
- **Rayleigh**: Table 1 prints `(ln(σ₁²) - α ln(σ_h²) + ln Γ((1 - α) / 2)) / (1 - α) + ln(2 σ₂²)`
  instead of `ln(σ₂²) + ln(σ_h² / 2) / 2 + (1 - α)⁻¹ (ln Γ((α + 1) / 2) - ln(σ₁² σ_h²))` (and
  omits `0 < α + 1`); Table 2 prints `ln(2 σ₁²)` instead of `(-ln(2 α) + ln(σ₁²)) / 2 +
  ln(σ₂² σ_α²)`, inserts a logarithm into the definition of `(σ²)_\alpha`, omits the factor `α`
  on `ln(σ_α² σ₁² / α)`, and prints `Γ((1 - α) / 2)` instead of `Γ((α + 1) / 2)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

noncomputable section

namespace Papers.arxiv_2208_06983

section Helpers

private lemma diffNaturalRenyiCrossEntropy_eq_of_ne_one {α : ℝ} (hα : α ≠ 1) (f₁ f₂ : ℝ → ℝ) :
    diffNaturalRenyiCrossEntropy α f₁ f₂ =
      (1 - α)⁻¹ * (Real.log (∫ x : ℝ, (f₁ x) ^ α) -
        Real.log (∫ x : ℝ, (f₁ x) ^ α * (f₂ x) ^ (1 - α))) := by
  rw [diffNaturalRenyiCrossEntropy_def, diffRenyiDiv_of_ne_one hα,
    InformationTheory.renyiDiffEntropy_of_ne_one hα]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  field_simp [h1α, hα1]
  ring

private lemma integral_of_eq_zero_of_lt {a : ℝ} {f : ℝ → ℝ} (hf : ∀ x < a, f x = 0) :
    ∫ x : ℝ, f x = ∫ x in Ioi a, f x := by
  have hind : (Ici a).indicator f = f := funext fun x ↦ by
    by_cases hx : a ≤ x
    · simp [hx]
    · simp [hx, hf x (lt_of_not_ge hx)]
  conv_lhs => rw [← hind]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

private lemma integral_rpow_gumbelPDFReal_mul {μ₁ μ₂ β p q : ℝ}
    (hβ : 0 < β) (hpq : 0 < p + q)
    (hη : 0 < p * Real.exp (μ₁ / β) + q * Real.exp (μ₂ / β)) :
    ∫ x : ℝ, (gumbelPDFReal μ₁ β x) ^ p * (gumbelPDFReal μ₂ β x) ^ q =
      β ^ (1 - p - q) * Real.exp ((p * μ₁ + q * μ₂) / β) *
        (p * Real.exp (μ₁ / β) + q * Real.exp (μ₂ / β)) ^ (-(p + q)) *
        Real.Gamma (p + q) := by
  let g : ℝ → ℝ := fun x ↦ (gumbelPDFReal μ₁ β x) ^ (p - 1) * (gumbelPDFReal μ₂ β x) ^ q
  have hsplit : (fun x : ℝ ↦ (gumbelPDFReal μ₁ β x) ^ p * (gumbelPDFReal μ₂ β x) ^ q) =
      fun x : ℝ ↦ gumbelPDFReal μ₁ β x • g x := funext fun x ↦ by
    have hpos : 0 < gumbelPDFReal μ₁ β x := gumbelPDFReal_pos hβ μ₁ x
    have hp1 : (gumbelPDFReal μ₁ β x) ^ p =
        gumbelPDFReal μ₁ β x * (gumbelPDFReal μ₁ β x) ^ (p - 1) := by
      calc (gumbelPDFReal μ₁ β x) ^ p
          = (gumbelPDFReal μ₁ β x) ^ ((1 : ℝ) + (p - 1)) := by ring_nf
        _ = (gumbelPDFReal μ₁ β x) ^ (1 : ℝ) * (gumbelPDFReal μ₁ β x) ^ (p - 1) :=
            Real.rpow_add hpos 1 (p - 1)
        _ = gumbelPDFReal μ₁ β x * (gumbelPDFReal μ₁ β x) ^ (p - 1) := by rw [Real.rpow_one]
    simp only [g, smul_eq_mul, hp1, mul_assoc]
  have hφ : Measurable (fun e : ℝ ↦ μ₁ - β * Real.log e) :=
    measurable_const.sub (measurable_const.mul Real.measurable_log)
  have hg : StronglyMeasurable g :=
    (((measurable_gumbelPDFReal μ₁ β).pow_const _).mul
      ((measurable_gumbelPDFReal μ₂ β).pow_const _)).stronglyMeasurable
  rw [hsplit, ← integral_gumbelMeasure_eq, gumbelMeasure_of_pos hβ μ₁,
    integral_map_of_stronglyMeasurable hφ hg, integral_expMeasure_eq_integral_Ioi zero_lt_one]
  set r := Real.exp ((μ₂ - μ₁) / β)
  set η := p * Real.exp (μ₁ / β) + q * Real.exp (μ₂ / β)
  set b := p + q * r
  have hb_eq : b = Real.exp (-μ₁ / β) * η := by
    dsimp only [b, r, η]
    rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-μ₁ / β)) p, mul_assoc, ← Real.exp_add,
      ← mul_assoc, mul_comm (Real.exp (-μ₁ / β)) q, mul_assoc, ← Real.exp_add]
    have h0 : -μ₁ / β + μ₁ / β = 0 := by ring
    have h1 : -μ₁ / β + μ₂ / β = (μ₂ - μ₁) / β := by ring
    rw [h0, Real.exp_zero, mul_one, h1]
  have hb : 0 < b := by
    rw [hb_eq]
    exact mul_pos (Real.exp_pos _) hη
  have hcongr : Set.EqOn (fun e : ℝ ↦ (1 * Real.exp (-(1 * e))) • g (μ₁ - β * Real.log e))
      (fun e : ℝ ↦ (β ^ (1 - p - q) * r ^ q) * (e ^ (p + q - 1) * Real.exp (-b * e ^ (1 : ℝ))))
      (Ioi 0) := by
    intro e he
    rw [mem_Ioi] at he
    have hex1 : -((μ₁ - β * Real.log e - μ₁) / β) = Real.log e := by
      field_simp [hβ.ne']
      ring
    have hex2 : -((μ₁ - β * Real.log e - μ₂) / β) = Real.log e + (μ₂ - μ₁) / β := by
      field_simp [hβ.ne']
      ring
    have hg1 : gumbelPDFReal μ₁ β (μ₁ - β * Real.log e) = β⁻¹ * e * Real.exp (-e) := by
      rw [gumbelPDFReal_of_pos hβ, hex1, Real.exp_log he]
      ring
    have hg2 : gumbelPDFReal μ₂ β (μ₁ - β * Real.log e) =
        (β⁻¹ * r) * e * Real.exp (-(r * e)) := by
      rw [gumbelPDFReal_of_pos hβ, hex2, Real.exp_add, Real.exp_log he]
      dsimp only [r]
      simp_rw [mul_comm e (Real.exp ((μ₂ - μ₁) / β))]
      ring
    have hr_pos : 0 < r := Real.exp_pos _
    have hβ_inv : 0 < β⁻¹ := inv_pos.mpr hβ
    have hβpow : (β⁻¹) ^ (p - 1) * (β⁻¹) ^ q = β ^ (1 - p - q) := by
      rw [← Real.rpow_add hβ_inv, Real.inv_rpow hβ.le, ← Real.rpow_neg hβ.le]
      congr 1
      ring
    have hepow : e ^ (p - 1) * e ^ q = e ^ (p + q - 1) := by
      rw [← Real.rpow_add he]
      congr 1
      ring
    have hexp : Real.exp (-e) * Real.exp (-e * (p - 1)) * Real.exp (-(r * e) * q) =
        Real.exp (-b * e ^ (1 : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.rpow_one]
      congr 1
      dsimp only [b]
      ring
    dsimp only [g]
    rw [smul_eq_mul, one_mul, one_mul, hg1, hg2,
      Real.mul_rpow (mul_nonneg hβ_inv.le he.le) (Real.exp_pos _).le,
      Real.mul_rpow hβ_inv.le he.le,
      Real.mul_rpow (mul_nonneg (mul_pos hβ_inv hr_pos).le he.le) (Real.exp_pos _).le,
      Real.mul_rpow (mul_pos hβ_inv hr_pos).le he.le,
      Real.mul_rpow hβ_inv.le hr_pos.le,
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul]
    calc Real.exp (-e) *
            ((β⁻¹) ^ (p - 1) * e ^ (p - 1) * Real.exp (-e * (p - 1)) *
              ((β⁻¹) ^ q * Real.exp ((μ₂ - μ₁) / β * q) * e ^ q * Real.exp (-(r * e) * q)))
        = ((β⁻¹) ^ (p - 1) * (β⁻¹) ^ q) * Real.exp ((μ₂ - μ₁) / β * q) *
            (e ^ (p - 1) * e ^ q) *
            (Real.exp (-e) * Real.exp (-e * (p - 1)) * Real.exp (-(r * e) * q)) := by ring
      _ = (β ^ (1 - p - q) * Real.exp ((μ₂ - μ₁) / β * q)) *
            (e ^ (p + q - 1) * Real.exp (-b * e ^ (1 : ℝ))) := by
          rw [hβpow, hepow, hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hint := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := p + q - 1) (b := b)
    zero_lt_one (by linarith) hb
  have hq1 : p + q - 1 + 1 = p + q := sub_add_cancel (p + q) 1
  simp only [hq1, div_one, mul_one] at hint
  rw [hint]
  have hr_b : r ^ q * b ^ (-(p + q)) =
      Real.exp ((p * μ₁ + q * μ₂) / β) * η ^ (-(p + q)) := by
    dsimp only [r]
    rw [hb_eq, Real.mul_rpow (Real.exp_pos _).le hη.le, ← Real.exp_mul, ← Real.exp_mul,
      ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  calc β ^ (1 - p - q) * r ^ q * (b ^ (-(p + q)) * Real.Gamma (p + q))
      = β ^ (1 - p - q) * (r ^ q * b ^ (-(p + q))) * Real.Gamma (p + q) := by ring
    _ = β ^ (1 - p - q) * Real.exp ((p * μ₁ + q * μ₂) / β) * η ^ (-(p + q)) *
          Real.Gamma (p + q) := by rw [hr_b]; ring

private lemma integral_rpow_laplacePDFReal_mul {b₁ b₂ p q : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hr : 0 < p * b₁⁻¹ + q * b₂⁻¹) :
    ∫ x : ℝ, (laplacePDFReal 0 b₁ x) ^ p * (laplacePDFReal 0 b₂ x) ^ q =
      2 * (2 * b₁) ^ (-p) * (2 * b₂) ^ (-q) * (p * b₁⁻¹ + q * b₂⁻¹)⁻¹ := by
  set r := p * b₁⁻¹ + q * b₂⁻¹
  set c := (2 * b₁) ^ (-p) * (2 * b₂) ^ (-q)
  have h2b1 : 0 < 2 * b₁ := by linarith
  have h2b2 : 0 < 2 * b₂ := by linarith
  have hc1 : ((2 * b₁)⁻¹) ^ p = (2 * b₁) ^ (-p) := by
    rw [Real.inv_rpow h2b1.le, Real.rpow_neg h2b1.le]
  have hc2 : ((2 * b₂)⁻¹) ^ q = (2 * b₂) ^ (-q) := by
    rw [Real.inv_rpow h2b2.le, Real.rpow_neg h2b2.le]
  have hIic_eq : Set.EqOn
      (fun x : ℝ ↦ (laplacePDFReal 0 b₁ x) ^ p * (laplacePDFReal 0 b₂ x) ^ q)
      (fun x : ℝ ↦ c * Real.exp (r * x)) (Iic 0) := by
    intro x hx
    rw [mem_Iic] at hx
    have habs : |x| = -x := abs_of_nonpos hx
    dsimp only
    rw [laplacePDFReal_of_pos hb₁, laplacePDFReal_of_pos hb₂, sub_zero, habs, neg_neg,
      Real.mul_rpow (inv_pos.mpr h2b1).le (Real.exp_pos _).le,
      Real.mul_rpow (inv_pos.mpr h2b2).le (Real.exp_pos _).le,
      hc1, hc2, ← Real.exp_mul, ← Real.exp_mul]
    have hexp : Real.exp (x / b₁ * p) * Real.exp (x / b₂ * q) = Real.exp (r * x) := by
      rw [← Real.exp_add]; congr 1; dsimp only [r]; ring
    calc (2 * b₁) ^ (-p) * Real.exp (x / b₁ * p) * ((2 * b₂) ^ (-q) * Real.exp (x / b₂ * q))
        = c * (Real.exp (x / b₁ * p) * Real.exp (x / b₂ * q)) := by dsimp only [c]; ring
      _ = c * Real.exp (r * x) := by rw [hexp]
  have hIoi_eq : Set.EqOn
      (fun x : ℝ ↦ (laplacePDFReal 0 b₁ x) ^ p * (laplacePDFReal 0 b₂ x) ^ q)
      (fun x : ℝ ↦ c * Real.exp (-r * x)) (Ioi 0) := by
    intro x hx
    rw [mem_Ioi] at hx
    have habs : |x| = x := abs_of_pos hx
    dsimp only
    rw [laplacePDFReal_of_pos hb₁, laplacePDFReal_of_pos hb₂, sub_zero, habs,
      Real.mul_rpow (inv_pos.mpr h2b1).le (Real.exp_pos _).le,
      Real.mul_rpow (inv_pos.mpr h2b2).le (Real.exp_pos _).le,
      hc1, hc2, ← Real.exp_mul, ← Real.exp_mul]
    have hexp : Real.exp (-x / b₁ * p) * Real.exp (-x / b₂ * q) = Real.exp (-r * x) := by
      rw [← Real.exp_add]; congr 1; dsimp only [r]; ring
    calc (2 * b₁) ^ (-p) * Real.exp (-x / b₁ * p) * ((2 * b₂) ^ (-q) * Real.exp (-x / b₂ * q))
        = c * (Real.exp (-x / b₁ * p) * Real.exp (-x / b₂ * q)) := by dsimp only [c]; ring
      _ = c * Real.exp (-r * x) := by rw [hexp]
  have hIic_int : IntegrableOn
      (fun x : ℝ ↦ (laplacePDFReal 0 b₁ x) ^ p * (laplacePDFReal 0 b₂ x) ^ q) (Iic 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hr 0).const_mul c)
      (fun x hx ↦ (hIic_eq hx).symm) measurableSet_Iic
  have hIoi_int : IntegrableOn
      (fun x : ℝ ↦ (laplacePDFReal 0 b₁ x) ^ p * (laplacePDFReal 0 b₂ x) ^ q) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).const_mul c)
      (fun x hx ↦ (hIoi_eq hx).symm) measurableSet_Ioi
  have hint : Integrable
      (fun x : ℝ ↦ (laplacePDFReal 0 b₁ x) ^ p * (laplacePDFReal 0 b₂ x) ^ q) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic_int.union hIoi_int
  rw [← integral_add_compl measurableSet_Iic hint, compl_Iic,
    setIntegral_congr_fun measurableSet_Iic hIic_eq,
    setIntegral_congr_fun measurableSet_Ioi hIoi_eq,
    integral_const_mul, integral_const_mul,
    integral_exp_mul_Iic hr 0, integral_exp_mul_Ioi (neg_lt_zero.mpr hr) 0]
  simp only [mul_zero, Real.exp_zero]
  dsimp only [c]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp [hr0]
  ring

private lemma integral_rpow_paretoPDFReal_mul {m lam₁ lam₂ p q : ℝ}
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hp : 0 < p)
    (hlam' : 0 < p * (lam₁ + 1) + q * (lam₂ + 1) - 1) :
    ∫ x : ℝ, (paretoPDFReal m lam₁ x) ^ p * (paretoPDFReal m lam₂ x) ^ q =
      lam₁ ^ p * lam₂ ^ q * m ^ (1 - p - q) / (p * (lam₁ + 1) + q * (lam₂ + 1) - 1) := by
  rw [integral_of_eq_zero_of_lt (a := m) fun x hx ↦ by
    simp [paretoPDFReal, not_le.mpr hx, Real.zero_rpow hp.ne']]
  set lam' := p * (lam₁ + 1) + q * (lam₂ + 1) - 1
  set c := (lam₁ * m ^ lam₁) ^ p * (lam₂ * m ^ lam₂) ^ q
  have hcongr : Set.EqOn (fun x : ℝ ↦ (paretoPDFReal m lam₁ x) ^ p * (paretoPDFReal m lam₂ x) ^ q)
      (fun x : ℝ ↦ c * x ^ (-(lam' + 1))) (Ioi m) := by
    intro x hx
    rw [mem_Ioi] at hx
    have hx_pos : 0 < x := hm.trans hx
    have hm1 : 0 ≤ lam₁ * m ^ lam₁ := mul_nonneg hlam₁.le (Real.rpow_nonneg hm.le _)
    have hm2 : 0 ≤ lam₂ * m ^ lam₂ := mul_nonneg hlam₂.le (Real.rpow_nonneg hm.le _)
    dsimp only
    rw [paretoPDFReal, paretoPDFReal, ite_eq_left hx.le, ite_eq_left hx.le,
      Real.mul_rpow hm1 (Real.rpow_nonneg hx_pos.le _),
      Real.mul_rpow hm2 (Real.rpow_nonneg hx_pos.le _),
      ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hx_pos.le]
    have hxp : x ^ (-(lam₁ + 1) * p) * x ^ (-(lam₂ + 1) * q) = x ^ (-(lam' + 1)) := by
      rw [← Real.rpow_add hx_pos]; congr 1; dsimp only [lam']; ring
    calc (lam₁ * m ^ lam₁) ^ p * x ^ (-(lam₁ + 1) * p) *
            ((lam₂ * m ^ lam₂) ^ q * x ^ (-(lam₂ + 1) * q))
        = c * (x ^ (-(lam₁ + 1) * p) * x ^ (-(lam₂ + 1) * q)) := by dsimp only [c]; ring
      _ = c * x ^ (-(lam' + 1)) := by rw [hxp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_rpow_of_lt (a := -(lam' + 1)) (by linarith) hm]
  have hden : -(lam' + 1) + 1 = -lam' := by ring
  rw [hden, div_neg, neg_div, neg_neg]
  dsimp only [c]
  rw [Real.mul_rpow hlam₁.le (Real.rpow_nonneg hm.le _),
    Real.mul_rpow hlam₂.le (Real.rpow_nonneg hm.le _),
    ← Real.rpow_mul hm.le, ← Real.rpow_mul hm.le]
  have hmp : m ^ (lam₁ * p) * m ^ (lam₂ * q) * m ^ (-lam') = m ^ (1 - p - q) := by
    rw [← Real.rpow_add hm, ← Real.rpow_add hm]
    congr 1
    dsimp only [lam']
    ring
  calc lam₁ ^ p * m ^ (lam₁ * p) * (lam₂ ^ q * m ^ (lam₂ * q)) * (m ^ (-lam') / lam')
      = lam₁ ^ p * lam₂ ^ q * (m ^ (lam₁ * p) * m ^ (lam₂ * q) * m ^ (-lam')) / lam' := by ring
    _ = lam₁ ^ p * lam₂ ^ q * m ^ (1 - p - q) / lam' := by rw [hmp]

end Helpers

section GumbelFamily

/-- Rényi differential cross-entropy `h_α(f₁; f₂)` between two Gumbel distributions
`Gumbel(μ₁, β)` and `Gumbel(μ₂, β)` with common scale `β > 0` (`\label{RenDivTable}`, Row 9). -/
theorem gumbel_diffRenyiCrossEntropy {α μ₁ μ₂ β : ℝ} (hα0 : 0 < α) (hα : α ≠ 1) (hβ : 0 < β)
    (hηh : 0 < Real.exp (μ₁ / β) + (α - 1) * Real.exp (μ₂ / β)) :
    diffRenyiCrossEntropy α (gumbelPDFReal μ₁ β) (gumbelPDFReal μ₂ β) =
      Real.log β + (Real.log (Real.Gamma α) + (μ₁ + (α - 1) * μ₂) / β -
        α * Real.log (Real.exp (μ₁ / β) + (α - 1) * Real.exp (μ₂ / β))) / (1 - α) := by
  rw [diffRenyiCrossEntropy_of_ne_one hα]
  have hα_eq : 1 + (α - 1) = α := by ring
  have hint : (∫ x : ℝ, gumbelPDFReal μ₁ β x * (gumbelPDFReal μ₂ β x) ^ (α - 1)) =
      β ^ (1 - α) * Real.exp ((μ₁ + (α - 1) * μ₂) / β) *
        (Real.exp (μ₁ / β) + (α - 1) * Real.exp (μ₂ / β)) ^ (-α) * Real.Gamma α := by
    have h := integral_rpow_gumbelPDFReal_mul (p := 1) (q := α - 1) hβ
      (by linarith) (by simpa using hηh)
    simpa [hα_eq, show (1 - 1 - (α - 1) : ℝ) = 1 - α by ring] using h
  set ηh := Real.exp (μ₁ / β) + (α - 1) * Real.exp (μ₂ / β)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  rw [hint,
    Real.log_mul (mul_pos (mul_pos (Real.rpow_pos_of_pos hβ _) (Real.exp_pos _))
      (Real.rpow_pos_of_pos hηh _)).ne' hG.ne',
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos hβ _) (Real.exp_pos _)).ne'
      (Real.rpow_pos_of_pos hηh _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hβ _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hβ, Real.log_exp, Real.log_rpow hηh]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two Gumbel distributions
`Gumbel(μ₁, β)` and `Gumbel(μ₂, β)` with common scale `β > 0`
(`\label{RenNatTable}`, Row 9). -/
theorem gumbel_diffNaturalRenyiCrossEntropy {α μ₁ μ₂ β : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (hβ : 0 < β) (hηα : 0 < α * Real.exp (μ₁ / β) + (1 - α) * Real.exp (μ₂ / β)) :
    diffNaturalRenyiCrossEntropy α (gumbelPDFReal μ₁ β) (gumbelPDFReal μ₂ β) =
      Real.log β + (Real.log (Real.Gamma α) - α * Real.log α +
        Real.log (α * Real.exp (μ₁ / β) + (1 - α) * Real.exp (μ₂ / β)) -
        (α * μ₁ + (1 - α) * μ₂) / β) / (1 - α) := by
  rw [diffNaturalRenyiCrossEntropy_eq_of_ne_one hα]
  have hη0 : 0 < α * Real.exp (μ₁ / β) + 0 * Real.exp (μ₂ / β) := by
    simpa using mul_pos hα0 (Real.exp_pos (μ₁ / β))
  have hint1 : (∫ x : ℝ, (gumbelPDFReal μ₁ β x) ^ α * (gumbelPDFReal μ₂ β x) ^ (1 - α)) =
      Real.exp ((α * μ₁ + (1 - α) * μ₂) / β) *
        (α * Real.exp (μ₁ / β) + (1 - α) * Real.exp (μ₂ / β)) ^ (-1 : ℝ) := by
    have h := integral_rpow_gumbelPDFReal_mul (p := α) (q := 1 - α) hβ (by linarith) hηα
    have h1 : α + (1 - α) = 1 := by ring
    have h2 : 1 - α - (1 - α) = 0 := by ring
    rw [h1, h2, Real.rpow_zero, one_mul, Real.Gamma_one, mul_one] at h
    exact h
  have hint2 : (∫ x : ℝ, (gumbelPDFReal μ₁ β x) ^ α) =
      β ^ (1 - α) * Real.exp (α * μ₁ / β) *
        (α * Real.exp (μ₁ / β)) ^ (-α) * Real.Gamma α := by
    have h := integral_rpow_gumbelPDFReal_mul (μ₁ := μ₁) (μ₂ := μ₂) (p := α) (q := 0) hβ
      (by linarith) hη0
    simpa [Real.rpow_zero, mul_one, zero_mul, add_zero, sub_zero] using h
  set ηα := α * Real.exp (μ₁ / β) + (1 - α) * Real.exp (μ₂ / β)
  have hαe : 0 < α * Real.exp (μ₁ / β) := mul_pos hα0 (Real.exp_pos _)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  rw [hint1, hint2,
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hηα _).ne',
    Real.log_exp, Real.log_rpow hηα,
    Real.log_mul (mul_pos (mul_pos (Real.rpow_pos_of_pos hβ _) (Real.exp_pos _))
      (Real.rpow_pos_of_pos hαe _)).ne' hG.ne',
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos hβ _) (Real.exp_pos _)).ne'
      (Real.rpow_pos_of_pos hαe _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hβ _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hβ, Real.log_exp, Real.log_rpow hαe,
    Real.log_mul hα0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

end GumbelFamily

section LaplaceFamily

/-- Rényi differential cross-entropy `h_α(f₁; f₂)` between two zero-mean Laplace distributions
`Laplace(0, b₁)` and `Laplace(0, b₂)` (`\label{RenDivTable}`, Row 11). -/
theorem laplace_diffRenyiCrossEntropy {α b₁ b₂ : ℝ} (hα : α ≠ 1) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hbh : 0 < b₁⁻¹ + (α - 1) * b₂⁻¹) :
    diffRenyiCrossEntropy α (laplacePDFReal 0 b₁) (laplacePDFReal 0 b₂) =
      Real.log (2 * b₂) + (1 - α)⁻¹ * Real.log (1 / (b₁ * (b₁⁻¹ + (α - 1) * b₂⁻¹))) := by
  rw [diffRenyiCrossEntropy_of_ne_one hα]
  have hint : (∫ x : ℝ, laplacePDFReal 0 b₁ x * (laplacePDFReal 0 b₂ x) ^ (α - 1)) =
      2 * (2 * b₁) ^ (-1 : ℝ) * (2 * b₂) ^ (-(α - 1)) * (b₁⁻¹ + (α - 1) * b₂⁻¹)⁻¹ := by
    have h := integral_rpow_laplacePDFReal_mul (p := 1) (q := α - 1) hb₁ hb₂ (by simpa using hbh)
    simpa only [Real.rpow_one, one_mul] using h
  set r := b₁⁻¹ + (α - 1) * b₂⁻¹
  have h2b1 : 0 < 2 * b₁ := by linarith
  have h2b2 : 0 < 2 * b₂ := by linarith
  rw [hint,
    Real.log_mul (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos h2b1 _))
      (Real.rpow_pos_of_pos h2b2 _)).ne' (inv_pos.mpr hbh).ne',
    Real.log_mul (mul_pos two_pos (Real.rpow_pos_of_pos h2b1 _)).ne'
      (Real.rpow_pos_of_pos h2b2 _).ne',
    Real.log_mul two_ne_zero (Real.rpow_pos_of_pos h2b1 _).ne',
    Real.log_rpow h2b1, Real.log_rpow h2b2, Real.log_inv,
    Real.log_mul two_ne_zero hb₁.ne', Real.log_mul two_ne_zero hb₂.ne',
    one_div, Real.log_inv, Real.log_mul hb₁.ne' hbh.ne']
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two zero-mean Laplace
distributions `Laplace(0, b₁)` and `Laplace(0, b₂)` (`\label{RenNatTable}`, Row 11). -/
theorem laplace_diffNaturalRenyiCrossEntropy {α b₁ b₂ : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hbα : 0 < α / b₁ + (1 - α) / b₂) :
    diffNaturalRenyiCrossEntropy α (laplacePDFReal 0 b₁) (laplacePDFReal 0 b₂) =
      Real.log (2 * b₂) + (1 - α)⁻¹ * Real.log ((α / b₁ + (1 - α) / b₂) * b₁ / α) := by
  rw [diffNaturalRenyiCrossEntropy_eq_of_ne_one hα]
  have hr1 : 0 < α * b₁⁻¹ + (1 - α) * b₂⁻¹ := by simpa [div_eq_mul_inv] using hbα
  have hr2 : 0 < α * b₁⁻¹ + 0 * b₂⁻¹ := by simpa using mul_pos hα0 (inv_pos.mpr hb₁)
  have hint1 : (∫ x : ℝ, (laplacePDFReal 0 b₁ x) ^ α * (laplacePDFReal 0 b₂ x) ^ (1 - α)) =
      2 * (2 * b₁) ^ (-α) * (2 * b₂) ^ (-(1 - α)) * (α / b₁ + (1 - α) / b₂)⁻¹ := by
    have h := integral_rpow_laplacePDFReal_mul (p := α) (q := 1 - α) hb₁ hb₂ hr1
    simpa only [div_eq_mul_inv] using h
  have hint2 : (∫ x : ℝ, (laplacePDFReal 0 b₁ x) ^ α) =
      2 * (2 * b₁) ^ (-α) * (α / b₁)⁻¹ := by
    have h := integral_rpow_laplacePDFReal_mul (b₂ := b₂) (p := α) (q := 0) hb₁ hb₂ hr2
    simpa [div_eq_mul_inv, Real.rpow_zero, mul_one] using h
  set bα := α / b₁ + (1 - α) / b₂
  have h2b1 : 0 < 2 * b₁ := by linarith
  have h2b2 : 0 < 2 * b₂ := by linarith
  have hαb1 : 0 < α / b₁ := div_pos hα0 hb₁
  rw [hint1, hint2,
    Real.log_mul (mul_pos two_pos (Real.rpow_pos_of_pos h2b1 _)).ne' (inv_pos.mpr hαb1).ne',
    Real.log_mul two_ne_zero (Real.rpow_pos_of_pos h2b1 _).ne',
    Real.log_mul (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos h2b1 _))
      (Real.rpow_pos_of_pos h2b2 _)).ne' (inv_pos.mpr hbα).ne',
    Real.log_mul (mul_pos two_pos (Real.rpow_pos_of_pos h2b1 _)).ne'
      (Real.rpow_pos_of_pos h2b2 _).ne',
    Real.log_mul two_ne_zero (Real.rpow_pos_of_pos h2b1 _).ne',
    Real.log_rpow h2b1, Real.log_rpow h2b2, Real.log_inv, Real.log_inv,
    Real.log_div hα0.ne' hb₁.ne', Real.log_mul two_ne_zero hb₂.ne',
    Real.log_div (mul_pos hbα hb₁).ne' hα0.ne', Real.log_mul hbα.ne' hb₁.ne']
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

end LaplaceFamily

section MaxwellBoltzmannFamily

private lemma gamma_three_halves : Real.Gamma ((3 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

/-- The canonical normalized Maxwell–Boltzmann speed density coincides on `(0, ∞)` with the
scaled Chi density `chiPDFReal 3 σ`. -/
theorem maxwellBoltzmannPDFReal_eq {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    chiPDFReal 3 σ x =
      Real.sqrt (2 / Real.pi) * (x ^ 2 / σ ^ 3) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  rw [chiPDFReal_of_pos (by norm_num) hσ hx, gamma_three_halves, Real.sqrt_div zero_le_two]
  have h2pow : (2 : ℝ) ^ (1 - (3 : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
    rw [show (1 - (3 : ℝ) / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg zero_le_two,
      Real.sqrt_eq_rpow]
  have hxσ : (x / σ) ^ ((3 : ℝ) - 1) = x ^ 2 / σ ^ 2 := by
    rw [show ((3 : ℝ) - 1) = 2 by norm_num, Real.rpow_two, div_pow]
  have hexp : -(x / σ) ^ 2 / 2 = -x ^ 2 / (2 * σ ^ 2) := by
    rw [div_pow]
    ring
  rw [h2pow, hxσ, hexp]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_s2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff hs2, Real.mul_self_sqrt zero_le_two]
  calc (Real.sqrt 2)⁻¹ / (Real.sqrt Real.pi / 2) * (x ^ 2 / σ ^ 2) *
          Real.exp (-x ^ 2 / (2 * σ ^ 2)) / σ
      = ((2 / Real.sqrt 2) / Real.sqrt Real.pi) * (x ^ 2 / σ ^ 3) *
          Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
        field_simp [hσ.ne', hs2, hsπ]
    _ = (Real.sqrt 2 / Real.sqrt Real.pi) * (x ^ 2 / σ ^ 3) *
          Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by rw [h2_s2]

/-- Rényi differential cross-entropy `h_α(f₁; f₂)` between two Maxwell–Boltzmann distributions
`χ(3, σ₁)` and `χ(3, σ₂)` (`\label{RenDivTable}`, Row 12). -/
theorem maxwellBoltzmann_diffRenyiCrossEntropy {α σ₁ σ₂ : ℝ} (hα : α ≠ 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hkh : 0 < 2 * α + 1)
    (hσh : 0 < σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)) :
    diffRenyiCrossEntropy α (chiPDFReal 3 σ₁) (chiPDFReal 3 σ₂) =
      (Real.log (Real.pi / 8) + 3 * Real.log (σ₂ ^ 2)) / 2 +
        Real.log (σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)) +
        (1 - α)⁻¹ * (Real.log (Real.Gamma (α + 1 / 2)) - Real.log (Real.sqrt Real.pi / 2) -
          3 / 2 * Real.log (σ₁ ^ 2 * (σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)))) := by
  have h := chi_diffRenyiCrossEntropy hα (k₁ := 3) (k₂ := 3) (by norm_num) hσ₁
    (by norm_num) hσ₂ (by linarith) hσh
  have hk_eq : (3 + (α - 1) * (3 - 1)) / 2 = α + 1 / 2 := by ring
  set σhSq := σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)
  have hlogG : Real.log (Real.sqrt Real.pi / 2) = Real.log Real.pi / 2 - Real.log 2 := by
    rw [Real.log_div (Real.sqrt_pos.mpr Real.pi_pos).ne' two_ne_zero,
      Real.log_sqrt Real.pi_pos.le]
  have hlog8 : Real.log (Real.pi / 8) = Real.log Real.pi - 3 * Real.log 2 := by
    rw [Real.log_div Real.pi_pos.ne' (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow]
    norm_num
  rw [h, hk_eq, gamma_three_halves,
    Real.log_mul (sq_pos_of_pos hσ₂).ne' hσh.ne',
    Real.log_mul two_ne_zero hσh.ne', hlogG, hlog8]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

/-- Exact Table 1 (`\label{RenDivTable}`, Row 12) representation of Maxwell–Boltzmann Rényi
differential cross-entropy for `0 < α`, `α ≠ 1`, deduced from
`maxwellBoltzmann_diffRenyiCrossEntropy` via Legendre's Gamma duplication formula. -/
theorem maxwellBoltzmann_diffRenyiCrossEntropy_table1 {α σ₁ σ₂ : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hσh : 0 < σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)) :
    diffRenyiCrossEntropy α (chiPDFReal 3 σ₁) (chiPDFReal 3 σ₂) =
      (Real.log (2 * Real.pi) + 3 * Real.log (σ₂ ^ 2)) / 2 +
        Real.log (σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)) +
        (1 - α)⁻¹ * (Real.log (Real.Gamma (2 * α) / Real.Gamma α) -
          3 / 2 * Real.log (σ₁ ^ 2 * (σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)))) := by
  rw [maxwellBoltzmann_diffRenyiCrossEntropy hα hσ₁ hσ₂ (by linarith) hσh]
  have hdup := Real.Gamma_mul_Gamma_add_half α
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG2α : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos (by linarith)
  have hGhalf : 0 < Real.Gamma (α + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hratio : Real.Gamma (2 * α) / Real.Gamma α =
      Real.Gamma (α + 1 / 2) / ((2 : ℝ) ^ (1 - 2 * α) * Real.sqrt Real.pi) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 - 2 * α) * Real.sqrt Real.pi :=
      mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.sqrt_pos.mpr Real.pi_pos)
    rw [div_eq_div_iff hGα.ne' h2pos.ne']
    calc Real.Gamma (2 * α) * ((2 : ℝ) ^ (1 - 2 * α) * Real.sqrt Real.pi)
        = Real.Gamma (2 * α) * (2 : ℝ) ^ (1 - 2 * α) * Real.sqrt Real.pi := by ring
      _ = Real.Gamma α * Real.Gamma (α + 1 / 2) := hdup.symm
      _ = Real.Gamma (α + 1 / 2) * Real.Gamma α := mul_comm _ _
  have h2pow : (2 : ℝ) ^ (1 - 2 * α) * Real.sqrt Real.pi =
      (2 : ℝ) ^ (2 - 2 * α) * (Real.sqrt Real.pi / 2) := by
    have hpow : (2 : ℝ) ^ (1 - 2 * α) * 2 = (2 : ℝ) ^ (2 - 2 * α) := by
      calc (2 : ℝ) ^ (1 - 2 * α) * 2 = (2 : ℝ) ^ (1 - 2 * α) * (2 : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 - 2 * α + 1) := (Real.rpow_add zero_lt_two (1 - 2 * α) 1).symm
        _ = (2 : ℝ) ^ (2 - 2 * α) := by ring_nf
    calc (2 : ℝ) ^ (1 - 2 * α) * Real.sqrt Real.pi
        = ((2 : ℝ) ^ (1 - 2 * α) * 2) * (Real.sqrt Real.pi / 2) := by ring
      _ = (2 : ℝ) ^ (2 - 2 * α) * (Real.sqrt Real.pi / 2) := by rw [hpow]
  have hsπ2 : 0 < Real.sqrt Real.pi / 2 := half_pos (Real.sqrt_pos.mpr Real.pi_pos)
  have hlog_ratio : Real.log (Real.Gamma (2 * α) / Real.Gamma α) =
      Real.log (Real.Gamma (α + 1 / 2)) - Real.log (Real.sqrt Real.pi / 2) -
        (2 - 2 * α) * Real.log 2 := by
    rw [hratio, h2pow, Real.log_div hGhalf.ne' (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
        hsπ2).ne', Real.log_mul (Real.rpow_pos_of_pos zero_lt_two _).ne' hsπ2.ne',
      Real.log_rpow zero_lt_two]
    ring
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_pos.ne'
  have hlog8 : Real.log (Real.pi / 8) = Real.log Real.pi - 3 * Real.log 2 := by
    rw [Real.log_div Real.pi_pos.ne' (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  rw [hlog_ratio, hlog2pi, hlog8]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two Maxwell–Boltzmann
distributions `χ(3, σ₁)` and `χ(3, σ₂)` (`\label{RenNatTable}`, Row 12). -/
theorem maxwellBoltzmann_diffNaturalRenyiCrossEntropy {α σ₁ σ₂ : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hσα : 0 < α * σ₁ ^ (-2 : ℝ) + (1 - α) * σ₂ ^ (-2 : ℝ)) :
    diffNaturalRenyiCrossEntropy α (chiPDFReal 3 σ₁) (chiPDFReal 3 σ₂) =
      (-Real.log (2 * α) + Real.log (σ₁ ^ 2) +
        3 * Real.log (σ₂ ^ 2 * (α * σ₁ ^ (-2 : ℝ) + (1 - α) * σ₂ ^ (-2 : ℝ)))) / 2 +
        Real.log (Real.sqrt Real.pi / 2) +
        (1 - α)⁻¹ * (3 * α / 2 *
          Real.log ((α * σ₁ ^ (-2 : ℝ) + (1 - α) * σ₂ ^ (-2 : ℝ)) * σ₁ ^ 2 / α) -
          Real.log (Real.sqrt Real.pi / 2) + Real.log (Real.Gamma (α + 1 / 2))) := by
  have hkα : 0 < α * 3 + (1 - α) * 3 := by linarith
  have hk1 : 0 < α * (3 - 1) + 1 := by linarith
  have h := chi_diffNaturalRenyiCrossEntropy hα0 hα (k₁ := 3) (k₂ := 3) (by norm_num) hσ₁
    (by norm_num) hσ₂ hkα hσα hk1
  have hkα_eq : (α * 3 + (1 - α) * 3) / 2 = 3 / 2 := by ring
  have hk1_eq : (α * (3 - 1) + 1) / 2 = α + 1 / 2 := by ring
  rw [h, hkα_eq, hk1_eq, gamma_three_halves]
  ring_nf

end MaxwellBoltzmannFamily

section ParetoFamily

/-- Rényi differential cross-entropy `h_α(f₁; f₂)` between two Pareto distributions
`Pareto(m, λ₁)` and `Pareto(m, λ₂)` with common lower bound `m > 0`
(`\label{RenDivTable}`, Row 13). -/
theorem pareto_diffRenyiCrossEntropy {α m lam₁ lam₂ : ℝ} (hα : α ≠ 1)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hlamh : 0 < lam₁ + (α - 1) * (lam₂ + 1)) :
    diffRenyiCrossEntropy α (paretoPDFReal m lam₁) (paretoPDFReal m lam₂) =
      Real.log m - Real.log lam₂ +
        (1 - α)⁻¹ * Real.log (lam₁ / (lam₁ + (α - 1) * (lam₂ + 1))) := by
  rw [diffRenyiCrossEntropy_of_ne_one hα]
  have hlam'_eq : 1 * (lam₁ + 1) + (α - 1) * (lam₂ + 1) - 1 = lam₁ + (α - 1) * (lam₂ + 1) := by
    ring
  have hint : (∫ x : ℝ, paretoPDFReal m lam₁ x * (paretoPDFReal m lam₂ x) ^ (α - 1)) =
      lam₁ * lam₂ ^ (α - 1) * m ^ (1 - α) / (lam₁ + (α - 1) * (lam₂ + 1)) := by
    have h := integral_rpow_paretoPDFReal_mul (p := 1) (q := α - 1) hm hlam₁ hlam₂ zero_lt_one
      (hlam'_eq ▸ hlamh)
    simpa only [Real.rpow_one, hlam'_eq, show 1 - 1 - (α - 1) = 1 - α by ring] using h
  rw [hint,
    Real.log_div (mul_pos (mul_pos hlam₁ (Real.rpow_pos_of_pos hlam₂ _))
      (Real.rpow_pos_of_pos hm _)).ne' hlamh.ne',
    Real.log_mul (mul_pos hlam₁ (Real.rpow_pos_of_pos hlam₂ _)).ne'
      (Real.rpow_pos_of_pos hm _).ne',
    Real.log_mul hlam₁.ne' (Real.rpow_pos_of_pos hlam₂ _).ne',
    Real.log_rpow hlam₂, Real.log_rpow hm, Real.log_div hlam₁.ne' hlamh.ne']
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two Pareto distributions
`Pareto(m, λ₁)` and `Pareto(m, λ₂)` with common lower bound `m > 0`
(`\label{RenNatTable}`, Row 13). -/
theorem pareto_diffNaturalRenyiCrossEntropy {α m lam₁ lam₂ : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hlamα : 0 < α * lam₁ + (1 - α) * lam₂) (hlam1 : 0 < α * (lam₁ + 1) - 1) :
    diffNaturalRenyiCrossEntropy α (paretoPDFReal m lam₁) (paretoPDFReal m lam₂) =
      Real.log m - Real.log lam₂ +
        (1 - α)⁻¹ * (Real.log (α * lam₁ + (1 - α) * lam₂) - Real.log (α * (lam₁ + 1) - 1)) := by
  rw [diffNaturalRenyiCrossEntropy_eq_of_ne_one hα]
  have hlam_eq : α * (lam₁ + 1) + (1 - α) * (lam₂ + 1) - 1 = α * lam₁ + (1 - α) * lam₂ := by
    ring
  have hlam0_eq : α * (lam₁ + 1) + 0 * (lam₂ + 1) - 1 = α * (lam₁ + 1) - 1 := by ring
  have hint1 : (∫ x : ℝ, (paretoPDFReal m lam₁ x) ^ α * (paretoPDFReal m lam₂ x) ^ (1 - α)) =
      lam₁ ^ α * lam₂ ^ (1 - α) / (α * lam₁ + (1 - α) * lam₂) := by
    have h := integral_rpow_paretoPDFReal_mul (p := α) (q := 1 - α) hm hlam₁ hlam₂ hα0
      (hlam_eq ▸ hlamα)
    rw [hlam_eq, show 1 - α - (1 - α) = 0 by ring, Real.rpow_zero, mul_one] at h
    exact h
  have hint2 : (∫ x : ℝ, (paretoPDFReal m lam₁ x) ^ α) =
      lam₁ ^ α * m ^ (1 - α) / (α * (lam₁ + 1) - 1) := by
    have h := integral_rpow_paretoPDFReal_mul (lam₂ := lam₂) (p := α) (q := 0) hm hlam₁ hlam₂ hα0
      (hlam0_eq ▸ hlam1)
    simpa [hlam0_eq, Real.rpow_zero, mul_one, sub_zero] using h
  set lamα := α * lam₁ + (1 - α) * lam₂
  rw [hint1, hint2,
    Real.log_div (mul_pos (Real.rpow_pos_of_pos hlam₁ _) (Real.rpow_pos_of_pos hm _)).ne'
      hlam1.ne',
    Real.log_mul (Real.rpow_pos_of_pos hlam₁ _).ne' (Real.rpow_pos_of_pos hm _).ne',
    Real.log_rpow hm,
    Real.log_div (mul_pos (Real.rpow_pos_of_pos hlam₁ _) (Real.rpow_pos_of_pos hlam₂ _)).ne'
      hlamα.ne',
    Real.log_mul (Real.rpow_pos_of_pos hlam₁ _).ne' (Real.rpow_pos_of_pos hlam₂ _).ne',
    Real.log_rpow hlam₂]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

end ParetoFamily

section RayleighFamily

/-- Rényi differential cross-entropy `h_α(f₁; f₂)` between two Rayleigh distributions
`Rayleigh(σ₁)` and `Rayleigh(σ₂)` (`\label{RenDivTable}`, Row 14). -/
theorem rayleigh_diffRenyiCrossEntropy {α σ₁ σ₂ : ℝ} (hα : α ≠ 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hkh : 0 < α + 1)
    (hσh : 0 < σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)) :
    diffRenyiCrossEntropy α (rayleighPDFReal σ₁) (rayleighPDFReal σ₂) =
      Real.log (σ₂ ^ 2) + Real.log ((σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)) / 2) / 2 +
        (1 - α)⁻¹ * (Real.log (Real.Gamma ((α + 1) / 2)) -
          Real.log (σ₁ ^ 2 * (σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)))) := by
  have h1 : rayleighPDFReal σ₁ = chiPDFReal 2 σ₁ := funext (rayleighPDFReal_eq_chiPDFReal σ₁)
  have h2 : rayleighPDFReal σ₂ = chiPDFReal 2 σ₂ := funext (rayleighPDFReal_eq_chiPDFReal σ₂)
  have hchi := chi_diffRenyiCrossEntropy hα (k₁ := 2) (k₂ := 2) zero_lt_two hσ₁ zero_lt_two hσ₂
    (by linarith) hσh
  have h22 : (2 : ℝ) / 2 = 1 := by norm_num
  have hk_eq : (2 + (α - 1) * (2 - 1)) / 2 = (α + 1) / 2 := by ring
  set σhSq := σ₁ ^ (-2 : ℝ) + (α - 1) * σ₂ ^ (-2 : ℝ)
  rw [h1, h2, hchi, h22, hk_eq]
  simp only [Real.Gamma_one, Real.log_one, add_zero, sub_zero, one_mul]
  rw [Real.log_mul (sq_pos_of_pos hσ₂).ne' hσh.ne',
    Real.log_mul two_ne_zero hσh.ne',
    Real.log_div hσh.ne' two_ne_zero]
  ring

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂)` between two Rayleigh distributions
`Rayleigh(σ₁)` and `Rayleigh(σ₂)` (`\label{RenNatTable}`, Row 14). -/
theorem rayleigh_diffNaturalRenyiCrossEntropy {α σ₁ σ₂ : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hσα : 0 < α * σ₁ ^ (-2 : ℝ) + (1 - α) * σ₂ ^ (-2 : ℝ)) :
    diffNaturalRenyiCrossEntropy α (rayleighPDFReal σ₁) (rayleighPDFReal σ₂) =
      (-Real.log (2 * α) + Real.log (σ₁ ^ 2)) / 2 +
        Real.log (σ₂ ^ 2 * (α * σ₁ ^ (-2 : ℝ) + (1 - α) * σ₂ ^ (-2 : ℝ))) +
        (1 - α)⁻¹ * (Real.log (Real.Gamma ((α + 1) / 2)) +
          α * Real.log ((α * σ₁ ^ (-2 : ℝ) + (1 - α) * σ₂ ^ (-2 : ℝ)) * σ₁ ^ 2 / α)) := by
  have h1 : rayleighPDFReal σ₁ = chiPDFReal 2 σ₁ := funext (rayleighPDFReal_eq_chiPDFReal σ₁)
  have h2 : rayleighPDFReal σ₂ = chiPDFReal 2 σ₂ := funext (rayleighPDFReal_eq_chiPDFReal σ₂)
  have hkα : 0 < α * 2 + (1 - α) * 2 := by linarith
  have hk1 : 0 < α * (2 - 1) + 1 := by linarith
  have hchi := chi_diffNaturalRenyiCrossEntropy hα0 hα (k₁ := 2) (k₂ := 2) zero_lt_two hσ₁
    zero_lt_two hσ₂ hkα hσα hk1
  have h22 : (2 : ℝ) / 2 = 1 := by norm_num
  have hkα_eq : (α * 2 + (1 - α) * 2) / 2 = 1 := by ring
  have hk1_eq : (α * (2 - 1) + 1) / 2 = (α + 1) / 2 := by ring
  rw [h1, h2, hchi, h22, hkα_eq, hk1_eq]
  simp only [Real.Gamma_one, Real.log_one, add_zero, sub_zero]
  ring

end RayleighFamily

end Papers.arxiv_2208_06983
