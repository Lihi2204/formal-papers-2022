module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Aramini, Nicolò Brizio, Stefano
   Negro, Roberto Tateo, "Deforming the ODE/IM correspondence with
   $\mathrm{T}\bar{\mathrm{T}}$", arXiv:2212.13957 (v1), https://arxiv.org/abs/2212.13957, DOI:
   https://doi.org/10.1007/JHEP03(2023)084. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13957.ConformalLimitLiouville

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# WKB Riccati Recursion and Second-Order Expansion

Formalization of the WKB Riccati recursion in Appendix A.1 of `arXiv:2212.13957v1`
(Eqs. `(A.11)`, `(A.13)`, `(A.14)`): the phase derivatives `wkbS0Deriv`, `wkbS1Deriv`, and
`wkbS2Deriv`, order-by-order Riccati identities (`wkb_riccati_order0`, `wkb_riccati_order1`,
`wkb_riccati_order2`), the exponential ansatz expansion (`wkb_riccati_from_exp_ansatz`,
`wkb_riccati_from_exp_ansatz_order2`), and the printed discrepancy witness
`erratum_eqA14_wkbS2_counterexample`.

## Main declarations

* `Papers.arxiv_2212_13957.wkbS0Deriv`, `wkbS1Deriv`, `wkbS2Deriv`, `wkbS2DerivPrinted`:
  leading and subleading WKB phase derivatives.
* `Papers.arxiv_2212_13957.wkb_riccati_order0`, `wkb_riccati_order1`, `wkb_riccati_order2`:
  order-by-order WKB Riccati equations through `O(ε²)`.
* `Papers.arxiv_2212_13957.wkb_riccati_from_exp_ansatz`,
  `wkb_riccati_from_exp_ansatz_order2`: exact WKB Riccati expansion of the exponential ansatz.
* `Papers.arxiv_2212_13957.erratum_eqA14_wkbS2_counterexample`: counterexample to the printed
  `q''` second term in `(A.14)`.

## Source correspondence

`main.tex` (`arXiv:2212.13957v1`), Appendix A.1, equations
`(A.11)`, `(A.13)`, and `(A.14)`.

## Formalization Notes

In `(A.14)` (the recursion for `{S_2^{(L)}}'`), the second term inside the parentheses is printed as
`5 d/d\hat{y} (q'' / q^{3/2})` instead of `5 d/d\hat{y} (q' / q^{3/2})`.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2212_13957

/-! ### WKB recursion and discrepancy in (A.14) (Appendix A.1) -/

section WKBRecursion

/-- Leading WKB phase derivative `S_0'(\hat{y}) = -\sqrt{q(\hat{y})}`. -/
noncomputable def wkbS0Deriv (q : ℝ → ℝ) (yHat : ℝ) : ℝ :=
  -Real.sqrt (q yHat)

/-- Next-to-leading WKB phase derivative `S_1'(\hat{y}) = -q'(\hat{y}) / (4 q(\hat{y}))`. -/
noncomputable def wkbS1Deriv (q : ℝ → ℝ) (yHat : ℝ) : ℝ :=
  -deriv q yHat / (4 * q yHat)

/-- Corrected second-order WKB phase derivative `{S_2^{(L)}}'(\hat{y})`. -/
noncomputable def wkbS2Deriv (q xi0 : ℝ → ℝ) (yHat : ℝ) : ℝ :=
  -(1 / 48) * (deriv (deriv q) yHat / (q yHat) ^ (3 / 2 : ℝ) +
      5 * deriv (fun u ↦ deriv q u / (q u) ^ (3 / 2 : ℝ)) yHat) -
    xi0 yHat / (2 * Real.sqrt (q yHat))

/-- Literal printed second-order WKB phase derivative with `q''` in both terms. -/
noncomputable def wkbS2DerivPrinted (q xi0 : ℝ → ℝ) (yHat : ℝ) : ℝ :=
  -(1 / 48) * (deriv (deriv q) yHat / (q yHat) ^ (3 / 2 : ℝ) +
      5 * deriv (fun u ↦ deriv (deriv q) u / (q u) ^ (3 / 2 : ℝ)) yHat) -
    xi0 yHat / (2 * Real.sqrt (q yHat))

lemma wkbS0Deriv_def (q : ℝ → ℝ) (yHat : ℝ) : wkbS0Deriv q yHat = -Real.sqrt (q yHat) := by rfl

lemma wkbS1Deriv_def (q : ℝ → ℝ) (yHat : ℝ) :
    wkbS1Deriv q yHat = -deriv q yHat / (4 * q yHat) := by rfl

lemma wkbS2Deriv_def (q xi0 : ℝ → ℝ) (yHat : ℝ) :
    wkbS2Deriv q xi0 yHat =
      -(1 / 48) * (deriv (deriv q) yHat / (q yHat) ^ (3 / 2 : ℝ) +
          5 * deriv (fun u ↦ deriv q u / (q u) ^ (3 / 2 : ℝ)) yHat) -
        xi0 yHat / (2 * Real.sqrt (q yHat)) := by rfl

lemma wkbS2DerivPrinted_def (q xi0 : ℝ → ℝ) (yHat : ℝ) :
    wkbS2DerivPrinted q xi0 yHat =
      -(1 / 48) * (deriv (deriv q) yHat / (q yHat) ^ (3 / 2 : ℝ) +
          5 * deriv (fun u ↦ deriv (deriv q) u / (q u) ^ (3 / 2 : ℝ)) yHat) -
        xi0 yHat / (2 * Real.sqrt (q yHat)) := by rfl

/-- Leading `O(1)` WKB Riccati equation `-(S_0')^2 + q = 0`. -/
theorem wkb_riccati_order0 {q : ℝ → ℝ} {yHat : ℝ} (hq : 0 ≤ q yHat) :
    -(wkbS0Deriv q yHat) ^ 2 + q yHat = 0 := by
  rw [wkbS0Deriv_def, neg_sq, Real.sq_sqrt hq]; ring

/-- Next-to-leading `O(ε)` WKB Riccati equation `-2 S_0' S_1' - S_0'' = 0`. -/
theorem wkb_riccati_order1 {q : ℝ → ℝ} {yHat : ℝ} (hq_diff : DifferentiableAt ℝ q yHat)
    (hq : 0 < q yHat) :
    -2 * wkbS0Deriv q yHat * wkbS1Deriv q yHat - deriv (wkbS0Deriv q) yHat = 0 := by
  have hd : HasDerivAt (wkbS0Deriv q) (-(deriv q yHat / (2 * Real.sqrt (q yHat)))) yHat :=
    (hq_diff.hasDerivAt.sqrt hq.ne').neg
  rw [hd.deriv, wkbS0Deriv_def, wkbS1Deriv_def]
  have hs0 : Real.sqrt (q yHat) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  field_simp [hs0, hq.ne']
  rw [Real.sq_sqrt hq.le]; ring

/-- Second-order `O(ε²)` WKB Riccati equation `-2 S_0' S_2' - (S_1')² - S_1'' + \xi_0 = 0`. -/
theorem wkb_riccati_order2 {q xi0 : ℝ → ℝ} {yHat : ℝ} (hq_cont : ContDiffAt ℝ 2 q yHat)
    (hq : 0 < q yHat) :
    -2 * wkbS0Deriv q yHat * wkbS2Deriv q xi0 yHat -
      (wkbS1Deriv q yHat) ^ 2 - deriv (wkbS1Deriv q) yHat + xi0 yHat = 0 := by
  have hq_diff : DifferentiableAt ℝ q yHat := hq_cont.differentiableAt (by norm_num)
  have hq'_diff : DifferentiableAt ℝ (deriv q) yHat := by
    have h1 : ContDiffAt ℝ 1 (deriv q) yHat := by
      change ContDiffAt ℝ 1 (fun u ↦ fderiv ℝ q u 1) yHat
      exact (hq_cont.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact h1.differentiableAt (by norm_num)
  have hq0 : q yHat ≠ 0 := hq.ne'
  have hs0 : Real.sqrt (q yHat) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hq32 : (q yHat) ^ (3 / 2 : ℝ) = q yHat * Real.sqrt (q yHat) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hq32_ne : (q yHat) ^ (3 / 2 : ℝ) ≠ 0 := by rw [hq32]; exact mul_ne_zero hq0 hs0
  have hd_S1 : deriv (wkbS1Deriv q) yHat =
      -(deriv (deriv q) yHat * q yHat - (deriv q yHat) ^ 2) / (4 * (q yHat) ^ 2) := by
    have hd := (show HasDerivAt (fun u ↦ -deriv q u) (-deriv (deriv q) yHat) yHat from
      hq'_diff.hasDerivAt.neg).fun_div (hq_diff.hasDerivAt.const_mul 4)
      (mul_ne_zero (by norm_num) hq0)
    rw [show wkbS1Deriv q = fun u ↦ -deriv q u / (4 * q u) from rfl, hd.deriv]
    field_simp [hq0]; ring
  have hd_ratio : deriv (fun u ↦ deriv q u / (q u) ^ (3 / 2 : ℝ)) yHat =
      (deriv (deriv q) yHat * q yHat - (3 / 2) * (deriv q yHat) ^ 2) /
        ((q yHat) ^ 2 * Real.sqrt (q yHat)) := by
    have hpow : HasDerivAt (fun u : ℝ ↦ (q u) ^ (3 / 2 : ℝ))
        (deriv q yHat * (3 / 2 : ℝ) * (q yHat) ^ ((3 / 2 : ℝ) - 1)) yHat :=
      hq_diff.hasDerivAt.rpow_const (Or.inl hq0)
    have hsq : (q yHat * Real.sqrt (q yHat)) ^ 2 = (q yHat) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hq.le]; ring
    rw [(hq'_diff.hasDerivAt.fun_div hpow hq32_ne).deriv, hq32,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hsq]
    field_simp [hq0, hs0]; rw [Real.sq_sqrt hq.le]
  rw [wkbS0Deriv_def, wkbS2Deriv_def, wkbS1Deriv_def, hd_S1, hd_ratio, hq32]
  field_simp [hq0, hs0]; ring

/-- Counterexample witnessing that literal `wkbS2DerivPrinted` (`q''` in both terms) violates
the `O(ε²)` WKB Riccati equation for `q = wkbPotQ 2 (1/2)` (`α = 2, l = 0`) at `yHat = 2`. -/
theorem erratum_eqA14_wkbS2_counterexample :
    -2 * wkbS0Deriv (wkbPotQ 2 (1 / 2)) 2 *
        wkbS2DerivPrinted (wkbPotQ 2 (1 / 2)) (fun _ ↦ 0) 2 -
      (wkbS1Deriv (wkbPotQ 2 (1 / 2)) 2) ^ 2 -
      deriv (wkbS1Deriv (wkbPotQ 2 (1 / 2))) 2 ≠ 0 := by
  have hq_eq : wkbPotQ 2 (1 / 2) = fun u : ℝ ↦ u ^ 4 - 1 := by
    ext u; simp only [wkbPotQ_def]; norm_num
  have hq2 : 0 < wkbPotQ 2 (1 / 2) 2 := by rw [hq_eq]; norm_num
  have hq_cont : ContDiffAt ℝ 2 (wkbPotQ 2 (1 / 2)) 2 := by rw [hq_eq]; fun_prop
  have hok := wkb_riccati_order2 (xi0 := fun _ ↦ 0) hq_cont hq2
  simp only [add_zero] at hok; intro hbad
  have hdiff : deriv (fun u ↦ deriv (deriv (wkbPotQ 2 (1 / 2))) u /
        (wkbPotQ 2 (1 / 2) u) ^ (3 / 2 : ℝ)) 2 -
      deriv (fun u ↦ deriv (wkbPotQ 2 (1 / 2)) u /
        (wkbPotQ 2 (1 / 2) u) ^ (3 / 2 : ℝ)) 2 = 0 := by
    have hsub : (-2 * wkbS0Deriv (wkbPotQ 2 (1 / 2)) 2 *
          wkbS2DerivPrinted (wkbPotQ 2 (1 / 2)) (fun _ ↦ 0) 2 -
        (wkbS1Deriv (wkbPotQ 2 (1 / 2)) 2) ^ 2 - deriv (wkbS1Deriv (wkbPotQ 2 (1 / 2))) 2) -
        (-2 * wkbS0Deriv (wkbPotQ 2 (1 / 2)) 2 *
          wkbS2Deriv (wkbPotQ 2 (1 / 2)) (fun _ ↦ 0) 2 -
        (wkbS1Deriv (wkbPotQ 2 (1 / 2)) 2) ^ 2 - deriv (wkbS1Deriv (wkbPotQ 2 (1 / 2))) 2) = 0 := by
      rw [hbad, hok, sub_self]
    simp only [wkbS0Deriv_def, wkbS2DerivPrinted_def, wkbS2Deriv_def, zero_div, sub_zero] at hsub
    have hcoeff : -((5 / 24 : ℝ) * Real.sqrt (wkbPotQ 2 (1 / 2) 2)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hq2).ne')
    exact mul_left_cancel₀ hcoeff (by linear_combination hsub)
  have hd1 : deriv (wkbPotQ 2 (1 / 2)) = fun u : ℝ ↦ 4 * u ^ 3 := by
    ext u; rw [hq_eq]; simp [((hasDerivAt_pow 4 u).sub_const (1 : ℝ)).deriv]
  have hd2 : deriv (deriv (wkbPotQ 2 (1 / 2))) = fun u : ℝ ↦ 12 * u ^ 2 := by
    ext u; rw [hd1]
    exact (by convert (hasDerivAt_pow 3 u).const_mul (4 : ℝ) using 1; ring :
      HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3) (12 * u ^ 2) u).deriv
  have hd_ratio : ∀ {f : ℝ → ℝ}, DifferentiableAt ℝ f 2 →
      deriv (fun u ↦ f u / (wkbPotQ 2 (1 / 2) u) ^ (3 / 2 : ℝ)) 2 =
        (deriv f 2 * 15 - (3 / 2) * f 2 * 32) / (15 ^ 2 * Real.sqrt 15) := fun {f} hf ↦ by
    have hval : wkbPotQ 2 (1 / 2) 2 = 15 := by rw [hq_eq]; norm_num
    have hpow := (hq_cont.differentiableAt (by norm_num)).hasDerivAt.rpow_const (p := 3 / 2)
      (Or.inl (by rw [hval]; norm_num))
    have hq32 : (wkbPotQ 2 (1 / 2) 2) ^ (3 / 2 : ℝ) = 15 * Real.sqrt 15 := by
      rw [hval, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [(hf.hasDerivAt.fun_div hpow (by rw [hq32]; positivity)).deriv, hq32,
      show deriv (wkbPotQ 2 (1 / 2)) 2 = 32 by rw [hd1]; norm_num, hval,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (15 * Real.sqrt 15) ^ 2 = 15 ^ 3 by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring]
    field_simp [show Real.sqrt 15 ≠ 0 by positivity]; rw [Real.sq_sqrt (by norm_num)]
  have hd3_2 : deriv (deriv (deriv (wkbPotQ 2 (1 / 2)))) 2 = 48 := by
    rw [hd2]
    exact (by convert (hasDerivAt_pow 2 (2 : ℝ)).const_mul (12 : ℝ) using 1; norm_num :
      HasDerivAt (fun t : ℝ ↦ 12 * t ^ 2) 48 2).deriv
  rw [hd_ratio (by rw [hd2]; fun_prop), hd_ratio (by rw [hd1]; fun_prop), hd3_2,
    show deriv (deriv (wkbPotQ 2 (1 / 2))) 2 = 48 by rw [hd2]; norm_num,
    show deriv (wkbPotQ 2 (1 / 2)) 2 = 32 by rw [hd1]; norm_num] at hdiff
  field_simp [show Real.sqrt 15 ≠ 0 by positivity] at hdiff; norm_num at hdiff

/-- Exact WKB Riccati expansion of `-ε^2 (\hat{\psi}'' / \hat{\psi}) + q + ε^2 (ξ_0 + ε ξ_1)`
for the exponential ansatz `\hat{\psi} = \exp((S_0 + ε S_1 + ε^2 S_2) / ε)`. -/
theorem wkb_riccati_from_exp_ansatz {S₀ S₁ S₂ ξ₀ ξ₁ q : ℝ → ℝ} {yHat eps : ℝ}
    (heps : eps ≠ 0) (hS₀ : ContDiffAt ℝ 2 S₀ yHat) (hS₁ : ContDiffAt ℝ 2 S₁ yHat)
    (hS₂ : ContDiffAt ℝ 2 S₂ yHat) :
    let ψHat := fun u : ℝ ↦ Real.exp ((S₀ u + eps * S₁ u + eps ^ 2 * S₂ u) / eps);
    -eps ^ 2 * (deriv (deriv ψHat) yHat / ψHat yHat) +
        q yHat + eps ^ 2 * (ξ₀ yHat + eps * ξ₁ yHat) =
      (-(deriv S₀ yHat) ^ 2 + q yHat) +
        (-2 * deriv S₀ yHat * deriv S₁ yHat - deriv (deriv S₀) yHat) * eps +
        (-2 * deriv S₀ yHat * deriv S₂ yHat - (deriv S₁ yHat) ^ 2 -
          deriv (deriv S₁) yHat + ξ₀ yHat) * eps ^ 2 +
        (-2 * deriv S₁ yHat * deriv S₂ yHat - deriv (deriv S₂) yHat + ξ₁ yHat) * eps ^ 3 -
        (deriv S₂ yHat) ^ 2 * eps ^ 4 := by
  intro ψHat
  set φ : ℝ → ℝ := fun u ↦ (S₀ u + eps * S₁ u + eps ^ 2 * S₂ u) / eps
  have hd_diff : ∀ {f : ℝ → ℝ}, ContDiffAt ℝ 2 f yHat → DifferentiableAt ℝ (deriv f) yHat :=
    fun hf ↦ ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hφ_deriv : ∀ {u : ℝ}, ContDiffAt ℝ 2 S₀ u → ContDiffAt ℝ 2 S₁ u →
      ContDiffAt ℝ 2 S₂ u →
      HasDerivAt φ ((deriv S₀ u + eps * deriv S₁ u + eps ^ 2 * deriv S₂ u) / eps) u :=
    fun hu0 hu1 hu2 ↦ (((hu0.differentiableAt (by norm_num)).hasDerivAt.add
      ((hu1.differentiableAt (by norm_num)).hasDerivAt.const_mul eps)).add
      ((hu2.differentiableAt (by norm_num)).hasDerivAt.const_mul (eps ^ 2))).div_const eps
  have hev : deriv ψHat =ᶠ[𝓝 yHat]
      fun u : ℝ ↦
        Real.exp (φ u) * ((deriv S₀ u + eps * deriv S₁ u + eps ^ 2 * deriv S₂ u) / eps) := by
    filter_upwards [hS₀.eventually (by norm_num), hS₁.eventually (by norm_num),
      hS₂.eventually (by norm_num)] with u hu0 hu1 hu2
    exact (hφ_deriv hu0 hu1 hu2).exp.deriv
  have hd_poly : HasDerivAt
      (fun u ↦ (deriv S₀ u + eps * deriv S₁ u + eps ^ 2 * deriv S₂ u) / eps)
      ((deriv (deriv S₀) yHat + eps * deriv (deriv S₁) yHat +
        eps ^ 2 * deriv (deriv S₂) yHat) / eps) yHat :=
    (((hd_diff hS₀).hasDerivAt.add ((hd_diff hS₁).hasDerivAt.const_mul eps)).add
      ((hd_diff hS₂).hasDerivAt.const_mul (eps ^ 2))).div_const eps
  have hdd : deriv (deriv ψHat) yHat = Real.exp (φ yHat) *
      (((deriv S₀ yHat + eps * deriv S₁ yHat + eps ^ 2 * deriv S₂ yHat) / eps) ^ 2 +
        (deriv (deriv S₀) yHat + eps * deriv (deriv S₁) yHat +
          eps ^ 2 * deriv (deriv S₂) yHat) / eps) := by
    rw [hev.deriv_eq, ((hφ_deriv hS₀ hS₁ hS₂).exp.fun_mul hd_poly).deriv]; ring
  rw [hdd, show ψHat yHat = Real.exp (φ yHat) from rfl,
    mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
  field_simp [heps]; ring

/-- Cancellation of orders `O(1)`, `O(ε)`, and `O(ε^2)` in `wkb_riccati_from_exp_ansatz`
when `S₀'`, `S₁'`, `S₂'` satisfy `wkbS0Deriv`, `wkbS1Deriv`, and `wkbS2Deriv`. -/
theorem wkb_riccati_from_exp_ansatz_order2 {S₀ S₁ S₂ ξ₀ ξ₁ q : ℝ → ℝ} {yHat eps : ℝ}
    (heps : eps ≠ 0) (hq_cont : ContDiffAt ℝ 2 q yHat) (hq : 0 < q yHat)
    (hS₀ : ContDiffAt ℝ 2 S₀ yHat) (hS₁ : ContDiffAt ℝ 2 S₁ yHat)
    (hS₂ : ContDiffAt ℝ 2 S₂ yHat)
    (hd0 : deriv S₀ =ᶠ[𝓝 yHat] wkbS0Deriv q)
    (hd1 : deriv S₁ =ᶠ[𝓝 yHat] wkbS1Deriv q)
    (hd2 : deriv S₂ =ᶠ[𝓝 yHat] wkbS2Deriv q ξ₀) :
    let ψHat := fun u : ℝ ↦ Real.exp ((S₀ u + eps * S₁ u + eps ^ 2 * S₂ u) / eps);
    -eps ^ 2 * (deriv (deriv ψHat) yHat / ψHat yHat) +
        q yHat + eps ^ 2 * (ξ₀ yHat + eps * ξ₁ yHat) =
      (-2 * wkbS1Deriv q yHat * wkbS2Deriv q ξ₀ yHat -
          deriv (wkbS2Deriv q ξ₀) yHat + ξ₁ yHat) * eps ^ 3 -
        (wkbS2Deriv q ξ₀ yHat) ^ 2 * eps ^ 4 := by
  intro ψHat
  have hexp := wkb_riccati_from_exp_ansatz (ξ₀ := ξ₀) (ξ₁ := ξ₁) (q := q) heps hS₀ hS₁ hS₂
  rw [hd0.eq_of_nhds, hd0.deriv_eq, hd1.eq_of_nhds, hd1.deriv_eq,
    hd2.eq_of_nhds, hd2.deriv_eq] at hexp
  rw [hexp, wkb_riccati_order0 hq.le,
    wkb_riccati_order1 (hq_cont.differentiableAt (by norm_num)) hq,
    wkb_riccati_order2 (xi0 := ξ₀) hq_cont hq]
  ring

end WKBRecursion

end Papers.arxiv_2212_13957
