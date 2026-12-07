module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v5),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_00265.TravellingWaveExamples

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Section 2 (Example 2.3): The Degasperis–Procesi Equation ($b = 3$)

This module formalizes Example 2.3 of Section 2 (lines 610–681) of Lucy E. Barnes and
Andrew N. W. Hone, *"Similarity reductions of peakon equations: the $b$-family"*
(`arXiv:2201.00265v5`), constructing the Degasperis–Procesi travelling wave profile $P(Z)$, the
parametric coordinate $z(Z)$, the Schrödinger wavefunctions $\psi_\pm(Z)$, the quartic hodograph
ODE, the unit Wronskian, both Schrödinger equations $(\partial_Z^2 + V(Z))\psi_\pm(Z) = 0$, the
$Z \to 0$ potential matching identity, and a joint non-vacuity witness on `PeriodPair.lemniscatic`.

## Main declarations

* Definitions and constants:
  `dpWeierstrassP`, `dpAlpha`, `dpParamE`, `dpParamD`, `dpParamCDivD`, `dpParamZ`,
  `dpWavefunctionPos`, `dpWavefunctionNeg`, `dpPotential`.
* Hodograph ODE and quadrature:
  `hasDerivAt_dpWeierstrassP`, `deriv_dpWeierstrassP_sq_eq`, `inv_dpWeierstrassP_eq`,
  `hasDerivAt_dpParamZ`, `deriv_dpParamZ_eq_inv`.
* Product, Wronskian, and Schrödinger equations:
  `dpWavefunctionPos_mul_dpWavefunctionNeg`, `dpWavefunction_wronskian`,
  `dpWavefunctionPos_schrodinger_eq`, `dpWavefunctionNeg_schrodinger_eq`,
  `dpPotential_eq_three_div_four_d_mul_sq`, `dpPotential_zero_matching`.
* Joint lemniscatic non-vacuity witness:
  `dpWeierstrassP_lemniscatic_witness`.

## Source correspondence

* `main.tex` (`arXiv:2201.00265v5`, Section 2, Example 2.3,
  lines 610–681):
  - Eq.  (line 613) and  (line 619): `dpWeierstrassP`,
    `deriv_dpWeierstrassP_sq_eq`.
  - Eq.  (line 624) and  (lines 628–634): `dpAlpha`, `dpParamE`,
    `dpParamD`, `dpParamCDivD`.
  - Line 639 and eq.  (line 643): `inv_dpWeierstrassP_eq`, `dpParamZ`,
    `hasDerivAt_dpParamZ`, `deriv_dpParamZ_eq_inv`.
  - Eq.  (line 650) and lines 654–662: `dpWavefunctionPos`,
    `dpWavefunctionNeg`, `dpPotential`, `dpWavefunctionPos_mul_dpWavefunctionNeg`,
    `dpWavefunction_wronskian`, `dpWavefunctionPos_schrodinger_eq`,
    `dpWavefunctionNeg_schrodinger_eq`, `dpPotential_eq_three_div_four_d_mul_sq`.
  - Line 677: `dpPotential_zero_matching`.

## Formalization Notes

None in Section 2 (Example 2.3).
-/

public section

noncomputable section

open Complex PeriodPair Set
open scoped Topology

namespace Papers.arxiv_2201_00265

/-! ### Degasperis–Procesi ($b = 3$) Definitions -/

/-- Degasperis–Procesi ($b = 3$) elliptic travelling wave profile
$P(Z) = \frac{1}{\alpha \wp'(W_1)} \frac{\wp(Z) - \wp(W_1)}{\wp(Z) - \wp(W_2)}$. -/
def dpWeierstrassP (L : PeriodPair) (W₁ W₂ α Z : ℂ) : ℂ :=
  (1 / (α * ℘'[L] W₁)) * ((℘[L] Z - ℘[L] W₁) / (℘[L] Z - ℘[L] W₂))

/-- Definitional formula for `dpWeierstrassP`. -/
theorem dpWeierstrassP_def (L : PeriodPair) (W₁ W₂ α Z : ℂ) :
    dpWeierstrassP L W₁ W₂ α Z =
      (1 / (α * ℘'[L] W₁)) * ((℘[L] Z - ℘[L] W₁) / (℘[L] Z - ℘[L] W₂)) := by rfl

/-- Simp evaluation lemma for `dpWeierstrassP`. -/
@[simp, grind =]
theorem dpWeierstrassP_apply (L : PeriodPair) (W₁ W₂ α Z : ℂ) :
    dpWeierstrassP L W₁ W₂ α Z =
      (1 / (α * ℘'[L] W₁)) * ((℘[L] Z - ℘[L] W₁) / (℘[L] Z - ℘[L] W₂)) := by rfl

/-- Degasperis–Procesi birational parameter
$\alpha = -\frac{1}{2} \frac{\wp''(W_2)}{\wp'(W_2)^2}$. -/
def dpAlpha (L : PeriodPair) (W₂ : ℂ) : ℂ :=
  -(1 / 2) * (deriv ℘'[L] W₂ / ℘'[L] W₂ ^ 2)

/-- Definitional formula for `dpAlpha`. -/
theorem dpAlpha_def (L : PeriodPair) (W₂ : ℂ) :
    dpAlpha L W₂ = -(1 / 2) * (deriv ℘'[L] W₂ / ℘'[L] W₂ ^ 2) := by rfl

/-- Degasperis–Procesi energy parameter
$e = 12 \wp(W_2) - \frac{3}{2} \bigl(\frac{\wp''(W_2)}{\wp'(W_2)}\bigr)^2$. -/
def dpParamE (L : PeriodPair) (W₂ : ℂ) : ℂ :=
  12 * ℘[L] W₂ - (3 / 2) * (deriv ℘'[L] W₂ / ℘'[L] W₂) ^ 2

/-- Definitional formula for `dpParamE`. -/
theorem dpParamE_def (L : PeriodPair) (W₂ : ℂ) :
    dpParamE L W₂ = 12 * ℘[L] W₂ - (3 / 2) * (deriv ℘'[L] W₂ / ℘'[L] W₂) ^ 2 := by rfl

/-- Degasperis–Procesi integration constant
$d = -\frac{16 \wp'(W_2)^6}{\wp'(W_1)^2 \wp''(W_2)^4}$. -/
def dpParamD (L : PeriodPair) (W₁ W₂ : ℂ) : ℂ :=
  -(16 * ℘'[L] W₂ ^ 6 / (℘'[L] W₁ ^ 2 * deriv ℘'[L] W₂ ^ 4))

/-- Definitional formula for `dpParamD`. -/
theorem dpParamD_def (L : PeriodPair) (W₁ W₂ : ℂ) :
    dpParamD L W₁ W₂ = -(16 * ℘'[L] W₂ ^ 6 / (℘'[L] W₁ ^ 2 * deriv ℘'[L] W₂ ^ 4)) := by rfl

/-- Degasperis–Procesi velocity ratio
$\frac{c}{d} = \frac{8}{\wp'(W_1)} \bigl(\frac{\wp'(W_2)^4}{\wp''(W_2)^2} -
3 \frac{\wp(W_2)\wp'(W_2)^2}{\wp''(W_2)} + \frac{1}{4}\wp''(W_2)\bigr)$ (line 633). -/
def dpParamCDivD (L : PeriodPair) (W₁ W₂ : ℂ) : ℂ :=
  (8 / ℘'[L] W₁) *
    (℘'[L] W₂ ^ 4 / deriv ℘'[L] W₂ ^ 2 -
      3 * (℘[L] W₂ * ℘'[L] W₂ ^ 2 / deriv ℘'[L] W₂) + (1 / 4) * deriv ℘'[L] W₂)

/-- Definitional formula for `dpParamCDivD`. -/
theorem dpParamCDivD_def (L : PeriodPair) (W₁ W₂ : ℂ) :
    dpParamCDivD L W₁ W₂ =
      (8 / ℘'[L] W₁) *
        (℘'[L] W₂ ^ 4 / deriv ℘'[L] W₂ ^ 2 -
          3 * (℘[L] W₂ * ℘'[L] W₂ ^ 2 / deriv ℘'[L] W₂) + (1 / 4) * deriv ℘'[L] W₂) := by rfl

/-- Parametric travelling wave coordinate
$z(Z) = (\alpha \wp'(W_1) + 2\zeta(W_1)) Z +
\log\bigl(\frac{\sigma(W_1 - Z)}{\sigma(W_1 + Z)}\bigr)$ for Degasperis–Procesi. -/
def dpParamZ (L : PeriodPair) (W₁ α Z : ℂ) : ℂ :=
  (α * ℘'[L] W₁ + 2 * L.weierstrassZeta W₁) * Z +
    Complex.log (L.weierstrassSigma (W₁ - Z) / L.weierstrassSigma (W₁ + Z))

/-- Definitional formula for `dpParamZ`. -/
theorem dpParamZ_def (L : PeriodPair) (W₁ α Z : ℂ) :
    dpParamZ L W₁ α Z =
      (α * ℘'[L] W₁ + 2 * L.weierstrassZeta W₁) * Z +
        Complex.log (L.weierstrassSigma (W₁ - Z) / L.weierstrassSigma (W₁ + Z)) := by rfl

/-- First Degasperis–Procesi Schrödinger wavefunction
$\psi_+(Z) = \frac{1}{\beta} \frac{\sigma(W_1 - Z)}{\sigma(W_1)\sigma(Z)}
(\wp(Z) - \wp(W_2))^{-1/2} \exp((\zeta(W_1) + \frac{1}{2}\beta^2) Z)$ with
$\beta^2 = \alpha \wp'(W_1)$. -/
def dpWavefunctionPos (L : PeriodPair) (W₁ W₂ β Z : ℂ) : ℂ :=
  (1 / β) * (L.weierstrassSigma (W₁ - Z) / (L.weierstrassSigma W₁ * L.weierstrassSigma Z)) *
    (℘[L] Z - ℘[L] W₂) ^ (-(1 / 2 : ℂ)) *
    cexp ((L.weierstrassZeta W₁ + (1 / 2) * β ^ 2) * Z)

/-- Definitional formula for `dpWavefunctionPos`. -/
theorem dpWavefunctionPos_def (L : PeriodPair) (W₁ W₂ β Z : ℂ) :
    dpWavefunctionPos L W₁ W₂ β Z =
      (1 / β) * (L.weierstrassSigma (W₁ - Z) / (L.weierstrassSigma W₁ * L.weierstrassSigma Z)) *
        (℘[L] Z - ℘[L] W₂) ^ (-(1 / 2 : ℂ)) *
        cexp ((L.weierstrassZeta W₁ + (1 / 2) * β ^ 2) * Z) := by rfl

/-- Second Degasperis–Procesi Schrödinger wavefunction
$\psi_-(Z) = \frac{1}{\beta} \frac{\sigma(W_1 + Z)}{\sigma(W_1)\sigma(Z)}
(\wp(Z) - \wp(W_2))^{-1/2} \exp(-(\zeta(W_1) + \frac{1}{2}\beta^2) Z)$ with
$\beta^2 = \alpha \wp'(W_1)$. -/
def dpWavefunctionNeg (L : PeriodPair) (W₁ W₂ β Z : ℂ) : ℂ :=
  (1 / β) * (L.weierstrassSigma (W₁ + Z) / (L.weierstrassSigma W₁ * L.weierstrassSigma Z)) *
    (℘[L] Z - ℘[L] W₂) ^ (-(1 / 2 : ℂ)) *
    cexp (-(L.weierstrassZeta W₁ + (1 / 2) * β ^ 2) * Z)

/-- Definitional formula for `dpWavefunctionNeg`. -/
theorem dpWavefunctionNeg_def (L : PeriodPair) (W₁ W₂ β Z : ℂ) :
    dpWavefunctionNeg L W₁ W₂ β Z =
      (1 / β) * (L.weierstrassSigma (W₁ + Z) / (L.weierstrassSigma W₁ * L.weierstrassSigma Z)) *
        (℘[L] Z - ℘[L] W₂) ^ (-(1 / 2 : ℂ)) *
        cexp (-(L.weierstrassZeta W₁ + (1 / 2) * β ^ 2) * Z) := by rfl

/-- Schrödinger potential
$V(Z) = \frac{3}{4 d \alpha^2 \wp'(W_1)^2} \bigl(\frac{\wp(Z) - \wp(W_1)}{\wp(Z) - \wp(W_2)}\bigr)^2
- \frac{e}{4}$ for Degasperis–Procesi. -/
def dpPotential (L : PeriodPair) (W₁ W₂ α Z : ℂ) : ℂ :=
  (3 / (4 * dpParamD L W₁ W₂ * α ^ 2 * ℘'[L] W₁ ^ 2)) *
    ((℘[L] Z - ℘[L] W₁) / (℘[L] Z - ℘[L] W₂)) ^ 2 - dpParamE L W₂ / 4

/-- Definitional formula for `dpPotential`. -/
theorem dpPotential_def (L : PeriodPair) (W₁ W₂ α Z : ℂ) :
    dpPotential L W₁ W₂ α Z =
      (3 / (4 * dpParamD L W₁ W₂ * α ^ 2 * ℘'[L] W₁ ^ 2)) *
        ((℘[L] Z - ℘[L] W₁) / (℘[L] Z - ℘[L] W₂)) ^ 2 - dpParamE L W₂ / 4 := by rfl

/-- Simp evaluation lemma for `dpPotential`. -/
@[simp, grind =]
theorem dpPotential_apply (L : PeriodPair) (W₁ W₂ α Z : ℂ) :
    dpPotential L W₁ W₂ α Z =
      (3 / (4 * dpParamD L W₁ W₂ * α ^ 2 * ℘'[L] W₁ ^ 2)) *
        ((℘[L] Z - ℘[L] W₁) / (℘[L] Z - ℘[L] W₂)) ^ 2 - dpParamE L W₂ / 4 := by rfl

/-! ### Quartic Hodograph ODE and Quadrature -/

/-- Complex derivative of `dpWeierstrassP` away from the period lattice and $\wp(Z) = \wp(W_2)$. -/
theorem hasDerivAt_dpWeierstrassP (L : PeriodPair) (W₁ W₂ α : ℂ) {Z : ℂ}
    (hZ : Z ∉ L.lattice) (hZW₂ : ℘[L] Z ≠ ℘[L] W₂) :
    HasDerivAt (dpWeierstrassP L W₁ W₂ α)
      ((1 / (α * ℘'[L] W₁)) * ((℘[L] W₁ - ℘[L] W₂) * ℘'[L] Z / (℘[L] Z - ℘[L] W₂) ^ 2)) Z := by
  have hsub : ℘[L] Z - ℘[L] W₂ ≠ 0 := sub_ne_zero.mpr hZW₂
  have h1 := (L.hasDerivAt_weierstrassP hZ).sub_const (℘[L] W₁)
  have h2 := (L.hasDerivAt_weierstrassP hZ).sub_const (℘[L] W₂)
  refine ((h1.fun_div h2 hsub).const_mul (1 / (α * ℘'[L] W₁))).congr_deriv ?_
  field_simp [hsub]
  ring

private lemma dp_weierstrassP_W₁_eq (L : PeriodPair) (W₁ W₂ : ℂ)
    (hW₂'' : deriv ℘'[L] W₂ ≠ 0)
    (hα_rel : dpAlpha L W₂ = (℘[L] W₁ - ℘[L] W₂)⁻¹) :
    ℘[L] W₁ = ℘[L] W₂ - 2 * ℘'[L] W₂ ^ 2 / deriv ℘'[L] W₂ := by
  rw [dpAlpha_def] at hα_rel
  have hp1_rel : (℘[L] W₁ - ℘[L] W₂) * deriv ℘'[L] W₂ = -2 * ℘'[L] W₂ ^ 2 := by
    have hinv := inv_eq_iff_eq_inv.mp hα_rel.symm
    field_simp [hW₂''] at hinv
    linear_combination hinv
  rw [eq_sub_iff_add_eq]
  field_simp [hW₂'']
  linear_combination hp1_rel

/-- **Degasperis–Procesi quartic hodograph ODE (, line 613)**: under the birational
relation $\alpha = (\wp(W_1) - \wp(W_2))^{-1}$, $P(Z)$ satisfies
$(P_Z)^2 = 1 - 2 (c/d) P + e P^2 - d^{-1} P^4$. -/
theorem deriv_dpWeierstrassP_sq_eq (L : PeriodPair) (W₁ W₂ : ℂ) {Z : ℂ}
    (hZ : Z ∉ L.lattice) (hW₁ : W₁ ∉ L.lattice) (hW₂ : W₂ ∉ L.lattice)
    (hW₁' : ℘'[L] W₁ ≠ 0) (hW₂' : ℘'[L] W₂ ≠ 0) (hW₂'' : deriv ℘'[L] W₂ ≠ 0)
    (hZW₂ : ℘[L] Z ≠ ℘[L] W₂) (hα_rel : dpAlpha L W₂ = (℘[L] W₁ - ℘[L] W₂)⁻¹) :
    (deriv (dpWeierstrassP L W₁ W₂ (dpAlpha L W₂)) Z) ^ 2 =
      1 - 2 * dpParamCDivD L W₁ W₂ * dpWeierstrassP L W₁ W₂ (dpAlpha L W₂) Z +
        dpParamE L W₂ * (dpWeierstrassP L W₁ W₂ (dpAlpha L W₂) Z) ^ 2 -
        (dpParamD L W₁ W₂)⁻¹ * (dpWeierstrassP L W₁ W₂ (dpAlpha L W₂) Z) ^ 4 := by
  have hsub : ℘[L] Z - ℘[L] W₂ ≠ 0 := sub_ne_zero.mpr hZW₂
  rw [(hasDerivAt_dpWeierstrassP L W₁ W₂ (dpAlpha L W₂) hZ hZW₂).deriv,
    dpWeierstrassP_def, dpAlpha_def, dpParamCDivD_def, dpParamE_def, dpParamD_def]
  have hZ_sq := L.derivWeierstrassP_sq Z hZ
  have hW₁_sq := L.derivWeierstrassP_sq W₁ hW₁
  have hW₂_sq := L.derivWeierstrassP_sq W₂ hW₂
  have hW₂_dd := L.deriv_derivWeierstrassP hW₂
  have hp1 := dp_weierstrassP_W₁_eq L W₁ W₂ hW₂'' hα_rel
  have hW₂_4 : ℘'[L] W₂ ^ 4 = (4 * ℘[L] W₂ ^ 3 - L.g₂ * ℘[L] W₂ - L.g₃) ^ 2 := by
    calc ℘'[L] W₂ ^ 4 = (℘'[L] W₂ ^ 2) ^ 2 := by ring
      _ = _ := by rw [hW₂_sq]
  field_simp [hW₁', hW₂', hW₂'', hsub]
  rw [hZ_sq, hW₁_sq, hp1]
  field_simp [hW₂'']
  rw [hW₂_4, hW₂_sq, hW₂_dd]
  ring

/-- **Partial fraction decomposition of $P(Z)^{-1}$ for Degasperis–Procesi (line 639)**:
$P(Z)^{-1} = \alpha \wp'(W_1) + \frac{\wp'(W_1)}{\wp(Z) - \wp(W_1)}$. -/
theorem inv_dpWeierstrassP_eq (L : PeriodPair) (W₁ W₂ α Z : ℂ)
    (hα : α ≠ 0) (hW₁' : ℘'[L] W₁ ≠ 0)
    (hZW₁ : ℘[L] Z ≠ ℘[L] W₁) (hZW₂ : ℘[L] Z ≠ ℘[L] W₂)
    (hα_rel : α = (℘[L] W₁ - ℘[L] W₂)⁻¹) :
    (dpWeierstrassP L W₁ W₂ α Z)⁻¹ = α * ℘'[L] W₁ + ℘'[L] W₁ / (℘[L] Z - ℘[L] W₁) := by
  have hsub₁ : ℘[L] Z - ℘[L] W₁ ≠ 0 := sub_ne_zero.mpr hZW₁
  have hsub₂ : ℘[L] Z - ℘[L] W₂ ≠ 0 := sub_ne_zero.mpr hZW₂
  have h12 : α * (℘[L] W₁ - ℘[L] W₂) = 1 := by
    rw [hα_rel, inv_mul_cancel₀]
    intro h0
    rw [h0, inv_zero] at hα_rel
    exact hα hα_rel
  rw [dpWeierstrassP_def]
  field_simp [hα, hW₁', hsub₁, hsub₂]
  linear_combination h12

/-- Complex derivative of the Degasperis–Procesi parametric coordinate $z(Z)$ (,
line 643): $\frac{\mathrm{d}z}{\mathrm{d}Z} = \frac{1}{P(Z)}$. -/
theorem hasDerivAt_dpParamZ (L : PeriodPair) (W₁ W₂ α Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW₁ : W₁ ∉ L.lattice)
    (hW₁mZ : W₁ - Z ∉ L.lattice) (hW₁pZ : W₁ + Z ∉ L.lattice)
    (hα : α ≠ 0) (hW₁' : ℘'[L] W₁ ≠ 0)
    (hZW₁ : ℘[L] Z ≠ ℘[L] W₁) (hZW₂ : ℘[L] Z ≠ ℘[L] W₂)
    (hα_rel : α = (℘[L] W₁ - ℘[L] W₂)⁻¹)
    (hslit : L.weierstrassSigma (W₁ - Z) / L.weierstrassSigma (W₁ + Z) ∈ Complex.slitPlane) :
    HasDerivAt (dpParamZ L W₁ α) (1 / dpWeierstrassP L W₁ W₂ α Z) Z := by
  have hlin : HasDerivAt (fun z : ℂ ↦ α * ℘'[L] W₁ * z) (α * ℘'[L] W₁) Z := by
    simpa using (hasDerivAt_id' Z).const_mul (α * ℘'[L] W₁)
  have hch := hasDerivAt_chParamZ L W₁ Z hZ hW₁ hW₁mZ hW₁pZ hW₁' hslit
  refine ((hlin.fun_add hch).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
  · dsimp only
    rw [dpParamZ_def, chParamZ_def]
    ring
  · rw [one_div (dpWeierstrassP L W₁ W₂ α Z),
      inv_dpWeierstrassP_eq L W₁ W₂ α Z hα hW₁' hZW₁ hZW₂ hα_rel, chWeierstrassP_def]
    have hsub₁ : ℘[L] Z - ℘[L] W₁ ≠ 0 := sub_ne_zero.mpr hZW₁
    field_simp [hW₁', hsub₁]

/-- `deriv` form of `hasDerivAt_dpParamZ`: $\mathrm{deriv}\,(z(Z)) = 1 / P(Z)$. -/
theorem deriv_dpParamZ_eq_inv (L : PeriodPair) (W₁ W₂ α Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW₁ : W₁ ∉ L.lattice)
    (hW₁mZ : W₁ - Z ∉ L.lattice) (hW₁pZ : W₁ + Z ∉ L.lattice)
    (hα : α ≠ 0) (hW₁' : ℘'[L] W₁ ≠ 0)
    (hZW₁ : ℘[L] Z ≠ ℘[L] W₁) (hZW₂ : ℘[L] Z ≠ ℘[L] W₂)
    (hα_rel : α = (℘[L] W₁ - ℘[L] W₂)⁻¹)
    (hslit : L.weierstrassSigma (W₁ - Z) / L.weierstrassSigma (W₁ + Z) ∈ Complex.slitPlane) :
    deriv (dpParamZ L W₁ α) Z = 1 / dpWeierstrassP L W₁ W₂ α Z :=
  (hasDerivAt_dpParamZ L W₁ W₂ α Z hZ hW₁ hW₁mZ hW₁pZ hα hW₁' hZW₁ hZW₂ hα_rel hslit).deriv

/-! ### Wavefunction Product, Wronskian, and Schrödinger Equations -/

private lemma cpow_neg_half_sq_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    (w ^ (-(1 / 2 : ℂ))) ^ 2 = w⁻¹ := by
  have h1 : ((2 : ℕ) : ℂ) * (Complex.log w * -(1 / 2 : ℂ)) = -Complex.log w := by
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul, h1, Complex.exp_neg,
    Complex.exp_log hw]

/-- **Product identity $P = \psi_+ \psi_-$ for Degasperis–Procesi (, line 647)**:
for $\beta^2 = \alpha \wp'(W_1)$ and $\wp(Z) \ne \wp(W_2)$, $\psi_+(Z)\,\psi_-(Z) = P(Z)$. -/
theorem dpWavefunctionPos_mul_dpWavefunctionNeg
    (L : PeriodPair) (W₁ W₂ α β Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW₁ : W₁ ∉ L.lattice)
    (hβ : β ^ 2 = α * ℘'[L] W₁) (hα : α ≠ 0) (hW₁' : ℘'[L] W₁ ≠ 0)
    (hZW₂ : ℘[L] Z ≠ ℘[L] W₂) :
    dpWavefunctionPos L W₁ W₂ β Z * dpWavefunctionNeg L W₁ W₂ β Z =
      dpWeierstrassP L W₁ W₂ α Z := by
  have hZW₂_ne : ℘[L] Z - ℘[L] W₂ ≠ 0 := sub_ne_zero.mpr hZW₂
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hβ
    exact mul_ne_zero hα hW₁' hβ.symm
  have hch := chWavefunction_prod_of_ne_zero L W₁ β Z hZ hW₁ hβ_ne
  have hexp :
      cexp ((L.weierstrassZeta W₁ + (1 / 2) * β ^ 2) * Z) *
        cexp (-(L.weierstrassZeta W₁ + (1 / 2) * β ^ 2) * Z) =
      cexp (L.weierstrassZeta W₁ * Z) * cexp (-L.weierstrassZeta W₁ * Z) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hprod :
      dpWavefunctionPos L W₁ W₂ β Z * dpWavefunctionNeg L W₁ W₂ β Z =
        (chWavefunctionPos L W₁ β Z * chWavefunctionNeg L W₁ β Z) *
          ((℘[L] Z - ℘[L] W₂) ^ (-(1 / 2 : ℂ))) ^ 2 := by
    rw [dpWavefunctionPos_def, dpWavefunctionNeg_def, chWavefunctionPos_def, chWavefunctionNeg_def]
    calc
      _ = ((1 / β) *
              (L.weierstrassSigma (W₁ - Z) / (L.weierstrassSigma W₁ * L.weierstrassSigma Z)) *
            ((1 / β) *
              (L.weierstrassSigma (W₁ + Z) / (L.weierstrassSigma W₁ * L.weierstrassSigma Z)))) *
          (cexp ((L.weierstrassZeta W₁ + (1 / 2) * β ^ 2) * Z) *
            cexp (-(L.weierstrassZeta W₁ + (1 / 2) * β ^ 2) * Z)) *
          ((℘[L] Z - ℘[L] W₂) ^ (-(1 / 2 : ℂ))) ^ 2 := by ring
      _ = _ := by rw [hexp]; ring
  rw [hprod, hch, hβ, dpWeierstrassP_def, cpow_neg_half_sq_of_ne_zero hZW₂_ne]
  field_simp [hα, hW₁', hZW₂_ne]

/-- **Unit Wronskian of the Degasperis–Procesi wavefunctions (, line 654)**:
away from the lattice poles and branch cuts,
$\psi_{+, Z}(Z)\,\psi_-(Z) - \psi_{-, Z}(Z)\,\psi_+(Z) = 1$. -/
theorem dpWavefunction_wronskian (L : PeriodPair) (W₁ W₂ α β Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW₁ : W₁ ∉ L.lattice)
    (hW₁mZ : W₁ - Z ∉ L.lattice) (hW₁pZ : W₁ + Z ∉ L.lattice)
    (hW₁' : ℘'[L] W₁ ≠ 0) (hα : α ≠ 0) (hβ : β ^ 2 = α * ℘'[L] W₁)
    (hα_rel : α = (℘[L] W₁ - ℘[L] W₂)⁻¹)
    (hslit : ℘[L] Z - ℘[L] W₂ ∈ Complex.slitPlane) :
    deriv (dpWavefunctionPos L W₁ W₂ β) Z * dpWavefunctionNeg L W₁ W₂ β Z -
      deriv (dpWavefunctionNeg L W₁ W₂ β) Z * dpWavefunctionPos L W₁ W₂ β Z = 1 := by
  have hZW₂_ne : ℘[L] Z - ℘[L] W₂ ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hβ
    exact mul_ne_zero hα hW₁' hβ.symm
  have h12 : α * (℘[L] W₁ - ℘[L] W₂) = 1 := by
    rw [hα_rel, inv_mul_cancel₀]
    intro h0
    rw [h0, inv_zero] at hα_rel
    exact hα hα_rel
  let h : ℂ → ℂ := fun z ↦ (℘[L] z - ℘[L] W₂) ^ (-(1 / 2 : ℂ))
  let c : ℂ := (1 / 2) * β ^ 2
  have hh_diff : DifferentiableAt ℂ h Z := by
    have hbase : HasDerivAt (fun z ↦ ℘[L] z - ℘[L] W₂) (℘'[L] Z) Z :=
      (L.hasDerivAt_weierstrassP hZ).sub_const (℘[L] W₂)
    exact (hbase.cpow_const hslit).differentiableAt
  have hf_deriv : HasDerivAt (fun z ↦ h z * cexp (c * z))
      ((deriv h Z + c * h Z) * cexp (c * Z)) Z := by
    have hexp : HasDerivAt (fun z ↦ cexp (c * z)) (cexp (c * Z) * c) Z := by
      simpa using ((hasDerivAt_id' Z).const_mul c).cexp
    refine (hh_diff.hasDerivAt.fun_mul hexp).congr_deriv ?_
    ring
  have hg_deriv : HasDerivAt (fun z ↦ h z * cexp (-c * z))
      ((deriv h Z - c * h Z) * cexp (-c * Z)) Z := by
    have hexp : HasDerivAt (fun z ↦ cexp (-c * z)) (cexp (-c * Z) * (-c)) Z := by
      simpa using ((hasDerivAt_id' Z).const_mul (-c)).cexp
    refine (hh_diff.hasDerivAt.fun_mul hexp).congr_deriv ?_
    ring
  have hpos_eq : dpWavefunctionPos L W₁ W₂ β =
      fun z ↦ chWavefunctionPos L W₁ β z * (h z * cexp (c * z)) := by
    ext z
    dsimp only [h, c]
    rw [dpWavefunctionPos_def, chWavefunctionPos_def]
    rw [show (L.weierstrassZeta W₁ + (1 / 2) * β ^ 2) * z =
      L.weierstrassZeta W₁ * z + (1 / 2) * β ^ 2 * z by ring, Complex.exp_add]
    ring
  have hneg_eq : dpWavefunctionNeg L W₁ W₂ β =
      fun z ↦ chWavefunctionNeg L W₁ β z * (h z * cexp (-c * z)) := by
    ext z
    dsimp only [h, c]
    rw [dpWavefunctionNeg_def, chWavefunctionNeg_def]
    rw [show -(L.weierstrassZeta W₁ + (1 / 2) * β ^ 2) * z =
      -L.weierstrassZeta W₁ * z + -((1 / 2) * β ^ 2) * z by ring, Complex.exp_add]
    ring
  have hφ_pos := hasDerivAt_chWavefunctionPos L W₁ β Z hZ hW₁ hW₁mZ
  have hφ_neg := hasDerivAt_chWavefunctionNeg L W₁ β Z hZ hW₁ hW₁pZ
  rw [hpos_eq, hneg_eq, (hφ_pos.fun_mul hf_deriv).deriv, (hφ_neg.fun_mul hg_deriv).deriv]
  dsimp only
  rw [← hφ_pos.deriv, ← hφ_neg.deriv]
  have hexp_c : cexp (c * Z) * cexp (-c * Z) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hsplit :
      (deriv (chWavefunctionPos L W₁ β) Z * (h Z * cexp (c * Z)) +
          chWavefunctionPos L W₁ β Z * ((deriv h Z + c * h Z) * cexp (c * Z))) *
        (chWavefunctionNeg L W₁ β Z * (h Z * cexp (-c * Z))) -
      (deriv (chWavefunctionNeg L W₁ β) Z * (h Z * cexp (-c * Z)) +
          chWavefunctionNeg L W₁ β Z * ((deriv h Z - c * h Z) * cexp (-c * Z))) *
        (chWavefunctionPos L W₁ β Z * (h Z * cexp (c * Z))) =
      ((deriv (chWavefunctionPos L W₁ β) Z * chWavefunctionNeg L W₁ β Z -
          deriv (chWavefunctionNeg L W₁ β) Z * chWavefunctionPos L W₁ β Z) +
        2 * c * (chWavefunctionPos L W₁ β Z * chWavefunctionNeg L W₁ β Z)) *
        h Z ^ 2 * (cexp (c * Z) * cexp (-c * Z)) := by ring
  rw [hsplit, hexp_c, mul_one,
    chWavefunction_wronskian_of_ne_zero L W₁ β Z hZ hW₁ hW₁mZ hW₁pZ hβ_ne,
    chWavefunction_prod_of_ne_zero L W₁ β Z hZ hW₁ hβ_ne]
  have hh_sq : h Z ^ 2 = (℘[L] Z - ℘[L] W₂)⁻¹ := cpow_neg_half_sq_of_ne_zero hZW₂_ne
  rw [hh_sq]
  dsimp only [c]
  rw [hβ]
  field_simp [hα, hW₁', hZW₂_ne]
  linear_combination -h12

private lemma differentiableAt_dpWavefunctionPos (L : PeriodPair) (W₁ W₂ β Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW₁ : W₁ ∉ L.lattice) (hW₁mZ : W₁ - Z ∉ L.lattice)
    (hslit : ℘[L] Z - ℘[L] W₂ ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (dpWavefunctionPos L W₁ W₂ β) Z := by
  let h : ℂ → ℂ := fun z ↦ (℘[L] z - ℘[L] W₂) ^ (-(1 / 2 : ℂ))
  let c : ℂ := (1 / 2) * β ^ 2
  have hh_diff : DifferentiableAt ℂ h Z :=
    (((L.hasDerivAt_weierstrassP hZ).sub_const (℘[L] W₂)).cpow_const hslit).differentiableAt
  have hexp_diff : DifferentiableAt ℂ (fun z ↦ cexp (c * z)) Z :=
    ((differentiableAt_id).const_mul c).cexp
  have hpos_eq : dpWavefunctionPos L W₁ W₂ β =
      fun z ↦ chWavefunctionPos L W₁ β z * (h z * cexp (c * z)) := by
    ext z
    dsimp only [h, c]
    rw [dpWavefunctionPos_def, chWavefunctionPos_def]
    rw [show (L.weierstrassZeta W₁ + (1 / 2) * β ^ 2) * z =
      L.weierstrassZeta W₁ * z + (1 / 2) * β ^ 2 * z by ring, Complex.exp_add]
    ring
  rw [hpos_eq]
  exact (hasDerivAt_chWavefunctionPos L W₁ β Z hZ hW₁ hW₁mZ).differentiableAt.mul
    (hh_diff.mul hexp_diff)

private lemma differentiableAt_dpWavefunctionNeg (L : PeriodPair) (W₁ W₂ β Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW₁ : W₁ ∉ L.lattice) (hW₁pZ : W₁ + Z ∉ L.lattice)
    (hslit : ℘[L] Z - ℘[L] W₂ ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (dpWavefunctionNeg L W₁ W₂ β) Z := by
  let h : ℂ → ℂ := fun z ↦ (℘[L] z - ℘[L] W₂) ^ (-(1 / 2 : ℂ))
  let c : ℂ := (1 / 2) * β ^ 2
  have hh_diff : DifferentiableAt ℂ h Z :=
    (((L.hasDerivAt_weierstrassP hZ).sub_const (℘[L] W₂)).cpow_const hslit).differentiableAt
  have hexp_diff : DifferentiableAt ℂ (fun z ↦ cexp (-c * z)) Z :=
    ((differentiableAt_id).const_mul (-c)).cexp
  have hneg_eq : dpWavefunctionNeg L W₁ W₂ β =
      fun z ↦ chWavefunctionNeg L W₁ β z * (h z * cexp (-c * z)) := by
    ext z
    dsimp only [h, c]
    rw [dpWavefunctionNeg_def, chWavefunctionNeg_def]
    rw [show -(L.weierstrassZeta W₁ + (1 / 2) * β ^ 2) * z =
      -L.weierstrassZeta W₁ * z + -((1 / 2) * β ^ 2) * z by ring, Complex.exp_add]
    ring
  rw [hneg_eq]
  exact (hasDerivAt_chWavefunctionNeg L W₁ β Z hZ hW₁ hW₁pZ).differentiableAt.mul
    (hh_diff.mul hexp_diff)

private lemma dpPotential_ermakov_identity (L : PeriodPair) (W₁ W₂ Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW₁ : W₁ ∉ L.lattice) (hW₂ : W₂ ∉ L.lattice)
    (hW₁' : ℘'[L] W₁ ≠ 0) (hW₂' : ℘'[L] W₂ ≠ 0) (hW₂'' : deriv ℘'[L] W₂ ≠ 0)
    (hZW₂ : ℘[L] Z ≠ ℘[L] W₂) (hα_rel : dpAlpha L W₂ = (℘[L] W₁ - ℘[L] W₂)⁻¹) :
    let α := dpAlpha L W₂
    let P := dpWeierstrassP L W₁ W₂ α Z
    let P' := (1 / (α * ℘'[L] W₁)) * ((℘[L] W₁ - ℘[L] W₂) * ℘'[L] Z / (℘[L] Z - ℘[L] W₂) ^ 2)
    let P'' := (1 / (α * ℘'[L] W₁)) *
      ((℘[L] W₁ - ℘[L] W₂) *
        (deriv ℘'[L] Z * (℘[L] Z - ℘[L] W₂) - 2 * ℘'[L] Z ^ 2) / (℘[L] Z - ℘[L] W₂) ^ 3)
    2 * P * P'' - P' ^ 2 + 1 + 4 * P ^ 2 * dpPotential L W₁ W₂ α Z = 0 := by
  intro α P P' P''
  have hsub₂ : ℘[L] Z - ℘[L] W₂ ≠ 0 := sub_ne_zero.mpr hZW₂
  have hZ_sq := L.derivWeierstrassP_sq Z hZ
  have hZ_dd := L.deriv_derivWeierstrassP hZ
  have hW₁_sq := L.derivWeierstrassP_sq W₁ hW₁
  have hW₂_sq := L.derivWeierstrassP_sq W₂ hW₂
  have hW₂_dd := L.deriv_derivWeierstrassP hW₂
  have hp1 := dp_weierstrassP_W₁_eq L W₁ W₂ hW₂'' hα_rel
  dsimp only [α, P, P', P'']
  rw [dpWeierstrassP_def, dpPotential_def, dpParamD_def, dpParamE_def, dpAlpha_def]
  field_simp [hW₁', hW₂', hW₂'', hsub₂]
  rw [hZ_sq, hZ_dd, hW₁_sq, hp1]
  field_simp [hW₂'']
  have hW₂_4 : ℘'[L] W₂ ^ 4 = (4 * ℘[L] W₂ ^ 3 - L.g₂ * ℘[L] W₂ - L.g₃) ^ 2 := by
    calc ℘'[L] W₂ ^ 4 = (℘'[L] W₂ ^ 2) ^ 2 := by ring
      _ = _ := by rw [hW₂_sq]
  rw [hW₂_4, hW₂_sq, hW₂_dd]
  ring

private lemma dpWavefunction_schrodinger_aux (L : PeriodPair) (W₁ W₂ Z s : ℂ) (ψ : ℂ → ℂ)
    (hZ : Z ∉ L.lattice) (hW₁ : W₁ ∉ L.lattice) (hW₂ : W₂ ∉ L.lattice)
    (hW₁' : ℘'[L] W₁ ≠ 0) (hW₂' : ℘'[L] W₂ ≠ 0) (hW₂'' : deriv ℘'[L] W₂ ≠ 0)
    (hZW₁ : ℘[L] Z ≠ ℘[L] W₁) (hZW₂ : ℘[L] Z ≠ ℘[L] W₂)
    (hα_rel : dpAlpha L W₂ = (℘[L] W₁ - ℘[L] W₂)⁻¹) (hs : s ^ 2 = 1)
    (hψ_diff : DifferentiableAt ℂ ψ Z)
    (hψ_ev : deriv ψ =ᶠ[𝓝 Z]
      fun z ↦ ((deriv (dpWeierstrassP L W₁ W₂ (dpAlpha L W₂)) z + s) /
        (2 * dpWeierstrassP L W₁ W₂ (dpAlpha L W₂) z)) * ψ z) :
    deriv (deriv ψ) Z + dpPotential L W₁ W₂ (dpAlpha L W₂) Z * ψ Z = 0 := by
  let α : ℂ := dpAlpha L W₂
  let P : ℂ → ℂ := dpWeierstrassP L W₁ W₂ α
  have hα_ne : α ≠ 0 := by
    dsimp only [α]
    rw [dpAlpha_def]
    exact mul_ne_zero (by norm_num) (div_ne_zero hW₂'' (pow_ne_zero 2 hW₂'))
  have hsub₂ : ℘[L] Z - ℘[L] W₂ ≠ 0 := sub_ne_zero.mpr hZW₂
  have hP_ne : P Z ≠ 0 := by
    dsimp only [P]
    rw [dpWeierstrassP_def]
    exact mul_ne_zero (one_div_ne_zero (mul_ne_zero hα_ne hW₁'))
      (div_ne_zero (sub_ne_zero.mpr hZW₁) hsub₂)
  have hV_mem : {z : ℂ | z ∉ L.lattice ∧ ℘[L] z ≠ ℘[L] W₂} ∈ 𝓝 Z := by
    have h1 : {z : ℂ | z ∉ L.lattice} ∈ 𝓝 Z := L.isClosed_lattice.isOpen_compl.mem_nhds hZ
    have h2 : {z : ℂ | ℘[L] z ≠ ℘[L] W₂} ∈ 𝓝 Z := by
      have hcont : ContinuousAt (fun z ↦ ℘[L] z - ℘[L] W₂) Z :=
        ((L.analyticOnNhd_weierstrassP Z hZ).continuousAt).sub continuousAt_const
      filter_upwards [hcont.eventually_ne hsub₂] with z hz
      exact sub_ne_zero.mp hz
    exact Filter.inter_mem h1 h2
  let C : ℂ := (1 / (α * ℘'[L] W₁)) * (℘[L] W₁ - ℘[L] W₂)
  let P' : ℂ := C * (℘'[L] Z / (℘[L] Z - ℘[L] W₂) ^ 2)
  let P'' : ℂ :=
    C * ((deriv ℘'[L] Z * (℘[L] Z - ℘[L] W₂) - 2 * ℘'[L] Z ^ 2) / (℘[L] Z - ℘[L] W₂) ^ 3)
  have hP_d1 : HasDerivAt P P' Z := by
    refine (hasDerivAt_dpWeierstrassP L W₁ W₂ α hZ hZW₂).congr_deriv ?_
    dsimp only [P', C]
    ring
  have hdP_ev : deriv P =ᶠ[𝓝 Z] fun z ↦ C * (℘'[L] z / (℘[L] z - ℘[L] W₂) ^ 2) := by
    filter_upwards [hV_mem] with z hz
    rw [(hasDerivAt_dpWeierstrassP L W₁ W₂ α hz.1 hz.2).deriv]
    dsimp only [C]
    ring
  have hP_d2 : HasDerivAt (deriv P) P'' Z := by
    have hnum : HasDerivAt ℘'[L] (deriv ℘'[L] Z) Z :=
      (L.hasDerivAt_derivWeierstrassP hZ).congr_deriv (L.deriv_derivWeierstrassP hZ).symm
    have hden : HasDerivAt (fun z ↦ (℘[L] z - ℘[L] W₂) ^ 2)
        (2 * (℘[L] Z - ℘[L] W₂) * ℘'[L] Z) Z := by
      refine (((L.hasDerivAt_weierstrassP hZ).sub_const (℘[L] W₂)).pow 2).congr_deriv ?_
      ring
    have hq := (hnum.fun_div hden (pow_ne_zero 2 hsub₂)).const_mul C
    refine (hq.congr_of_eventuallyEq hdP_ev).congr_deriv ?_
    dsimp only [P'']
    field_simp [hsub₂]
  have hA_d : HasDerivAt (fun z ↦ (deriv P z + s) / (2 * P z))
      ((P'' * (2 * P Z) - (deriv P Z + s) * (2 * P')) / (2 * P Z) ^ 2) Z :=
    (hP_d2.add_const s).fun_div (hP_d1.const_mul 2) (mul_ne_zero two_ne_zero hP_ne)
  have hψ2_d := (hA_d.fun_mul hψ_diff.hasDerivAt).congr_of_eventuallyEq hψ_ev
  have hψ1_val : deriv ψ Z = ((deriv P Z + s) / (2 * P Z)) * ψ Z := hψ_ev.self_of_nhds
  rw [hψ2_d.deriv, hψ1_val, hP_d1.deriv]
  have hid := dpPotential_ermakov_identity L W₁ W₂ Z hZ hW₁ hW₂ hW₁' hW₂' hW₂'' hZW₂ hα_rel
  dsimp only [α, P, P', P'', C] at hid ⊢
  have hfac :
      ((P'' * (2 * P Z) - (P' + s) * (2 * P')) / (2 * P Z) ^ 2 * ψ Z +
          (P' + s) / (2 * P Z) * ((P' + s) / (2 * P Z) * ψ Z)) +
        dpPotential L W₁ W₂ α Z * ψ Z =
      ((2 * P Z * P'' - P' ^ 2 + s ^ 2 + 4 * P Z ^ 2 * dpPotential L W₁ W₂ α Z) /
        (4 * P Z ^ 2)) * ψ Z := by
    field_simp [hP_ne]
    ring
  rw [hfac, hs]
  have hnum0 : 2 * P Z * P'' - P' ^ 2 + 1 + 4 * P Z ^ 2 * dpPotential L W₁ W₂ α Z = 0 := by
    dsimp only [α, P, P', P'', C] at hid ⊢
    linear_combination hid
  rw [hnum0, zero_div, zero_mul]

private lemma dp_weierstrassP_ne_of_W₁ (L : PeriodPair) {W₁ z : ℂ}
    (hz : z ∉ L.lattice) (hW₁ : W₁ ∉ L.lattice)
    (hW₁mz : W₁ - z ∉ L.lattice) (hW₁pz : W₁ + z ∉ L.lattice) :
    ℘[L] z ≠ ℘[L] W₁ := by
  have hzW₁_add : z + W₁ ∉ L.lattice := by rwa [add_comm]
  have hzW₁_sub : z - W₁ ∉ L.lattice := by
    intro hmem
    have : W₁ - z ∈ L.lattice := by
      simpa [sub_eq_add_neg, add_comm] using L.lattice.neg_mem hmem
    exact hW₁mz this
  exact weierstrassP_ne_of_add_sub_notMem_lattice L hz hW₁ hzW₁_add hzW₁_sub

private lemma dpWavefunction_logDeriv_eventuallyEq (L : PeriodPair) (W₁ W₂ β Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW₁ : W₁ ∉ L.lattice)
    (hW₁mZ : W₁ - Z ∉ L.lattice) (hW₁pZ : W₁ + Z ∉ L.lattice)
    (hW₁' : ℘'[L] W₁ ≠ 0) (hW₂' : ℘'[L] W₂ ≠ 0) (hW₂'' : deriv ℘'[L] W₂ ≠ 0)
    (hα_rel : dpAlpha L W₂ = (℘[L] W₁ - ℘[L] W₂)⁻¹)
    (hβ : β ^ 2 = dpAlpha L W₂ * ℘'[L] W₁)
    (hslit : ℘[L] Z - ℘[L] W₂ ∈ Complex.slitPlane) :
    (deriv (dpWavefunctionPos L W₁ W₂ β) =ᶠ[𝓝 Z]
      fun z ↦ ((deriv (dpWeierstrassP L W₁ W₂ (dpAlpha L W₂)) z + 1) /
        (2 * dpWeierstrassP L W₁ W₂ (dpAlpha L W₂) z)) * dpWavefunctionPos L W₁ W₂ β z) ∧
    (deriv (dpWavefunctionNeg L W₁ W₂ β) =ᶠ[𝓝 Z]
      fun z ↦ ((deriv (dpWeierstrassP L W₁ W₂ (dpAlpha L W₂)) z - 1) /
        (2 * dpWeierstrassP L W₁ W₂ (dpAlpha L W₂) z)) * dpWavefunctionNeg L W₁ W₂ β z) := by
  let α : ℂ := dpAlpha L W₂
  let P : ℂ → ℂ := dpWeierstrassP L W₁ W₂ α
  let ψ₁ : ℂ → ℂ := dpWavefunctionPos L W₁ W₂ β
  let ψ₂ : ℂ → ℂ := dpWavefunctionNeg L W₁ W₂ β
  have hα_ne : α ≠ 0 := by
    dsimp only [α]
    rw [dpAlpha_def]
    exact mul_ne_zero (by norm_num) (div_ne_zero hW₂'' (pow_ne_zero 2 hW₂'))
  let U : Set ℂ :=
    {z : ℂ | z ∉ L.lattice ∧ W₁ - z ∉ L.lattice ∧ W₁ + z ∉ L.lattice ∧
      ℘[L] z - ℘[L] W₂ ∈ Complex.slitPlane}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have h1 : {w : ℂ | w ∉ L.lattice} ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz.1
    have h2 : {w : ℂ | W₁ - w ∉ L.lattice} ∈ 𝓝 z :=
      (L.isClosed_lattice.isOpen_compl.preimage (continuous_const.sub continuous_id)).mem_nhds
        hz.2.1
    have h3 : {w : ℂ | W₁ + w ∉ L.lattice} ∈ 𝓝 z :=
      (L.isClosed_lattice.isOpen_compl.preimage (continuous_const.add continuous_id)).mem_nhds
        hz.2.2.1
    have h4 : {w : ℂ | ℘[L] w - ℘[L] W₂ ∈ Complex.slitPlane} ∈ 𝓝 z := by
      have hcont : ContinuousAt (fun w ↦ ℘[L] w - ℘[L] W₂) z :=
        ((L.analyticOnNhd_weierstrassP z hz.1).continuousAt).sub continuousAt_const
      exact hcont.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hz.2.2.2)
    exact Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 h4))
  have hZU : Z ∈ U := ⟨hZ, hW₁mZ, hW₁pZ, hslit⟩
  have hU_mem : U ∈ 𝓝 Z := hU_open.mem_nhds hZU
  have hrel : ∀ z ∈ U,
      deriv ψ₁ z = ((deriv P z + 1) / (2 * P z)) * ψ₁ z ∧
      deriv ψ₂ z = ((deriv P z - 1) / (2 * P z)) * ψ₂ z := by
    intro z hz
    have hzw₁ : ℘[L] z ≠ ℘[L] W₁ := dp_weierstrassP_ne_of_W₁ L hz.1 hW₁ hz.2.1 hz.2.2.1
    have hzw₂ : ℘[L] z ≠ ℘[L] W₂ := sub_ne_zero.mp (Complex.slitPlane_ne_zero hz.2.2.2)
    have hP_ne : P z ≠ 0 := by
      dsimp only [P]
      rw [dpWeierstrassP_def]
      exact mul_ne_zero (one_div_ne_zero (mul_ne_zero hα_ne hW₁'))
        (div_ne_zero (sub_ne_zero.mpr hzw₁) (sub_ne_zero.mpr hzw₂))
    have hprod_z : ψ₁ z * ψ₂ z = P z :=
      dpWavefunctionPos_mul_dpWavefunctionNeg L W₁ W₂ α β z hz.1 hW₁ hβ hα_ne hW₁' hzw₂
    have hψ₁_ne : ψ₁ z ≠ 0 := fun h0 ↦ hP_ne (by rw [← hprod_z, h0, zero_mul])
    have hψ₂_ne : ψ₂ z ≠ 0 := fun h0 ↦ hP_ne (by rw [← hprod_z, h0, mul_zero])
    have hWron : deriv ψ₁ z * ψ₂ z - deriv ψ₂ z * ψ₁ z = 1 :=
      dpWavefunction_wronskian L W₁ W₂ α β z hz.1 hW₁ hz.2.1 hz.2.2.1 hW₁' hα_ne hβ hα_rel
        hz.2.2.2
    have hψ₁_d := differentiableAt_dpWavefunctionPos L W₁ W₂ β z hz.1 hW₁ hz.2.1 hz.2.2.2
    have hψ₂_d := differentiableAt_dpWavefunctionNeg L W₁ W₂ β z hz.1 hW₁ hz.2.2.1 hz.2.2.2
    have hprod_ev : (fun w ↦ ψ₁ w * ψ₂ w) =ᶠ[𝓝 z] P := by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      have hw₂ : ℘[L] w ≠ ℘[L] W₂ := sub_ne_zero.mp (Complex.slitPlane_ne_zero hw.2.2.2)
      exact dpWavefunctionPos_mul_dpWavefunctionNeg L W₁ W₂ α β w hw.1 hW₁ hβ hα_ne hW₁' hw₂
    have hsum : deriv ψ₁ z * ψ₂ z + ψ₁ z * deriv ψ₂ z = deriv P z := by
      rw [← hprod_ev.deriv_eq, (hψ₁_d.hasDerivAt.fun_mul hψ₂_d.hasDerivAt).deriv]
    refine ⟨?_, ?_⟩
    · field_simp [hP_ne]
      rw [← hprod_z]
      linear_combination ψ₁ z * hsum + ψ₁ z * hWron
    · field_simp [hP_ne]
      rw [← hprod_z]
      linear_combination ψ₂ z * hsum - ψ₂ z * hWron
  exact ⟨Filter.eventually_of_mem hU_mem fun z hz ↦ (hrel z hz).1,
    Filter.eventually_of_mem hU_mem fun z hz ↦ (hrel z hz).2⟩

/-- **Degasperis–Procesi Schrödinger equation for $\psi_+$ (Example 2.3, lines 654–667)**:
away from lattice poles and branch cuts, $\psi_{+, ZZ}(Z) + V(Z)\,\psi_+(Z) = 0$. -/
theorem dpWavefunctionPos_schrodinger_eq (L : PeriodPair) (W₁ W₂ β Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW₁ : W₁ ∉ L.lattice) (hW₂ : W₂ ∉ L.lattice)
    (hW₁mZ : W₁ - Z ∉ L.lattice) (hW₁pZ : W₁ + Z ∉ L.lattice)
    (hW₁' : ℘'[L] W₁ ≠ 0) (hW₂' : ℘'[L] W₂ ≠ 0) (hW₂'' : deriv ℘'[L] W₂ ≠ 0)
    (hα_rel : dpAlpha L W₂ = (℘[L] W₁ - ℘[L] W₂)⁻¹)
    (hβ : β ^ 2 = dpAlpha L W₂ * ℘'[L] W₁)
    (hslit : ℘[L] Z - ℘[L] W₂ ∈ Complex.slitPlane) :
    deriv (deriv (dpWavefunctionPos L W₁ W₂ β)) Z +
      dpPotential L W₁ W₂ (dpAlpha L W₂) Z * dpWavefunctionPos L W₁ W₂ β Z = 0 := by
  have hZW₁ : ℘[L] Z ≠ ℘[L] W₁ := dp_weierstrassP_ne_of_W₁ L hZ hW₁ hW₁mZ hW₁pZ
  have hZW₂ : ℘[L] Z ≠ ℘[L] W₂ := sub_ne_zero.mp (Complex.slitPlane_ne_zero hslit)
  have hψ₁_d := differentiableAt_dpWavefunctionPos L W₁ W₂ β Z hZ hW₁ hW₁mZ hslit
  have hev := (dpWavefunction_logDeriv_eventuallyEq L W₁ W₂ β Z hZ hW₁ hW₁mZ hW₁pZ
    hW₁' hW₂' hW₂'' hα_rel hβ hslit).1
  exact dpWavefunction_schrodinger_aux L W₁ W₂ Z 1 (dpWavefunctionPos L W₁ W₂ β)
    hZ hW₁ hW₂ hW₁' hW₂' hW₂'' hZW₁ hZW₂ hα_rel (one_pow 2) hψ₁_d hev

/-- **Degasperis–Procesi Schrödinger equation for $\psi_-$ (Example 2.3, lines 654–667)**:
away from lattice poles and branch cuts, $\psi_{-, ZZ}(Z) + V(Z)\,\psi_-(Z) = 0$. -/
theorem dpWavefunctionNeg_schrodinger_eq (L : PeriodPair) (W₁ W₂ β Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW₁ : W₁ ∉ L.lattice) (hW₂ : W₂ ∉ L.lattice)
    (hW₁mZ : W₁ - Z ∉ L.lattice) (hW₁pZ : W₁ + Z ∉ L.lattice)
    (hW₁' : ℘'[L] W₁ ≠ 0) (hW₂' : ℘'[L] W₂ ≠ 0) (hW₂'' : deriv ℘'[L] W₂ ≠ 0)
    (hα_rel : dpAlpha L W₂ = (℘[L] W₁ - ℘[L] W₂)⁻¹)
    (hβ : β ^ 2 = dpAlpha L W₂ * ℘'[L] W₁)
    (hslit : ℘[L] Z - ℘[L] W₂ ∈ Complex.slitPlane) :
    deriv (deriv (dpWavefunctionNeg L W₁ W₂ β)) Z +
      dpPotential L W₁ W₂ (dpAlpha L W₂) Z * dpWavefunctionNeg L W₁ W₂ β Z = 0 := by
  have hZW₁ : ℘[L] Z ≠ ℘[L] W₁ := dp_weierstrassP_ne_of_W₁ L hZ hW₁ hW₁mZ hW₁pZ
  have hZW₂ : ℘[L] Z ≠ ℘[L] W₂ := sub_ne_zero.mp (Complex.slitPlane_ne_zero hslit)
  have hψ₂_d := differentiableAt_dpWavefunctionNeg L W₁ W₂ β Z hZ hW₁ hW₁pZ hslit
  have hev := (dpWavefunction_logDeriv_eventuallyEq L W₁ W₂ β Z hZ hW₁ hW₁mZ hW₁pZ
    hW₁' hW₂' hW₂'' hα_rel hβ hslit).2
  refine dpWavefunction_schrodinger_aux L W₁ W₂ Z (-1) (dpWavefunctionNeg L W₁ W₂ β)
    hZ hW₁ hW₂ hW₁' hW₂' hW₂'' hZW₁ hZW₂ hα_rel (by ring) hψ₂_d ?_
  filter_upwards [hev] with z hz
  rw [hz, sub_eq_add_neg]

/-- **Degasperis–Procesi potential relation (line 658)**:
$V(Z) = \frac{3}{4 d} P(Z)^2 - \frac{e}{4}$. -/
theorem dpPotential_eq_three_div_four_d_mul_sq (L : PeriodPair) (W₁ W₂ α Z : ℂ)
    (hα : α ≠ 0) (hW₁' : ℘'[L] W₁ ≠ 0) :
    dpPotential L W₁ W₂ α Z =
      (3 / (4 * dpParamD L W₁ W₂)) * (dpWeierstrassP L W₁ W₂ α Z) ^ 2 - dpParamE L W₂ / 4 := by
  rw [dpPotential_def, dpWeierstrassP_def]
  field_simp [hα, hW₁']

/-- **$Z = 0$ potential matching identity for Degasperis–Procesi (line 677)**:
$\frac{3}{4 d \alpha^2 \wp'(W_1)^2} - \frac{e}{4} =
\frac{1}{\alpha} - \frac{1}{4} \alpha^2 \wp'(W_1)^2$. -/
theorem dpPotential_zero_matching (L : PeriodPair) (W₁ W₂ : ℂ)
    (hW₁ : W₁ ∉ L.lattice) (hW₂ : W₂ ∉ L.lattice)
    (hW₁' : ℘'[L] W₁ ≠ 0) (hW₂' : ℘'[L] W₂ ≠ 0) (hW₂'' : deriv ℘'[L] W₂ ≠ 0)
    (hα_rel : dpAlpha L W₂ = (℘[L] W₁ - ℘[L] W₂)⁻¹) :
    3 / (4 * dpParamD L W₁ W₂ * (dpAlpha L W₂) ^ 2 * ℘'[L] W₁ ^ 2) - dpParamE L W₂ / 4 =
      1 / dpAlpha L W₂ - (1 / 4) * (dpAlpha L W₂) ^ 2 * ℘'[L] W₁ ^ 2 := by
  rw [dpParamD_def, dpParamE_def, dpAlpha_def]
  have hW₁_sq := L.derivWeierstrassP_sq W₁ hW₁
  have hW₂_sq := L.derivWeierstrassP_sq W₂ hW₂
  have hW₂_dd := L.deriv_derivWeierstrassP hW₂
  have hp1 := dp_weierstrassP_W₁_eq L W₁ W₂ hW₂'' hα_rel
  have hW₂_6 : ℘'[L] W₂ ^ 6 = (4 * ℘[L] W₂ ^ 3 - L.g₂ * ℘[L] W₂ - L.g₃) ^ 3 := by
    calc ℘'[L] W₂ ^ 6 = (℘'[L] W₂ ^ 2) ^ 3 := by ring
      _ = _ := by rw [hW₂_sq]
  field_simp [hW₁', hW₂', hW₂'']
  rw [hW₁_sq, hp1]
  field_simp [hW₂'']
  rw [hW₂_6, hW₂_sq, hW₂_dd]
  ring

/-! ### Joint Non-Vacuity Witness on `PeriodPair.lemniscatic` -/

/-- **Joint non-vacuity witness on `PeriodPair.lemniscatic` for Example 2.3 (Degasperis–Procesi)**:
there exist parameters $W_1, W_2, Z, \beta \in \mathbb{C}$ avoiding the Gaussian-integer lattice
and all zeros/branch cuts, with $\alpha = (\wp(W_1) - \wp(W_2))^{-1} \ne 0$,
$\beta^2 = \alpha \wp'(W_1) \ne 0$, nonvanishing wavefunctions $\psi_\pm(Z)$ and profile $P(Z)$,
and simultaneously satisfying the quartic hodograph ODE, partial fraction identity, quadrature
$z'(Z) = 1 / P(Z)$, product identity, unit Wronskian, both Schrödinger equations, potential
relation, and $Z = 0$ potential matching. -/
theorem dpWeierstrassP_lemniscatic_witness :
    ∃ W₁ W₂ Z β : ℂ,
      W₁ ∉ PeriodPair.lemniscatic.lattice ∧
      W₂ ∉ PeriodPair.lemniscatic.lattice ∧
      Z ∉ PeriodPair.lemniscatic.lattice ∧
      W₁ - Z ∉ PeriodPair.lemniscatic.lattice ∧
      W₁ + Z ∉ PeriodPair.lemniscatic.lattice ∧
      ℘'[PeriodPair.lemniscatic] W₁ ≠ 0 ∧
      ℘'[PeriodPair.lemniscatic] W₂ ≠ 0 ∧
      deriv ℘'[PeriodPair.lemniscatic] W₂ ≠ 0 ∧
      dpAlpha PeriodPair.lemniscatic W₂ ≠ 0 ∧
      dpAlpha PeriodPair.lemniscatic W₂ =
        (℘[PeriodPair.lemniscatic] W₁ - ℘[PeriodPair.lemniscatic] W₂)⁻¹ ∧
      β ^ 2 = dpAlpha PeriodPair.lemniscatic W₂ * ℘'[PeriodPair.lemniscatic] W₁ ∧
      PeriodPair.lemniscatic.weierstrassSigma (W₁ - Z) /
        PeriodPair.lemniscatic.weierstrassSigma (W₁ + Z) ∈ Complex.slitPlane ∧
      ℘[PeriodPair.lemniscatic] Z - ℘[PeriodPair.lemniscatic] W₂ ∈ Complex.slitPlane ∧
      dpWavefunctionPos PeriodPair.lemniscatic W₁ W₂ β Z ≠ 0 ∧
      dpWavefunctionNeg PeriodPair.lemniscatic W₁ W₂ β Z ≠ 0 ∧
      dpWeierstrassP PeriodPair.lemniscatic W₁ W₂ (dpAlpha PeriodPair.lemniscatic W₂) Z ≠ 0 ∧
      (deriv (dpWeierstrassP PeriodPair.lemniscatic W₁ W₂
        (dpAlpha PeriodPair.lemniscatic W₂)) Z) ^ 2 =
        1 - 2 * dpParamCDivD PeriodPair.lemniscatic W₁ W₂ *
          dpWeierstrassP PeriodPair.lemniscatic W₁ W₂ (dpAlpha PeriodPair.lemniscatic W₂) Z +
          dpParamE PeriodPair.lemniscatic W₂ *
            (dpWeierstrassP PeriodPair.lemniscatic W₁ W₂
              (dpAlpha PeriodPair.lemniscatic W₂) Z) ^ 2 -
          (dpParamD PeriodPair.lemniscatic W₁ W₂)⁻¹ *
            (dpWeierstrassP PeriodPair.lemniscatic W₁ W₂
              (dpAlpha PeriodPair.lemniscatic W₂) Z) ^ 4 ∧
      HasDerivAt (dpParamZ PeriodPair.lemniscatic W₁ (dpAlpha PeriodPair.lemniscatic W₂))
        (1 / dpWeierstrassP PeriodPair.lemniscatic W₁ W₂ (dpAlpha PeriodPair.lemniscatic W₂) Z)
        Z ∧
      dpWavefunctionPos PeriodPair.lemniscatic W₁ W₂ β Z *
        dpWavefunctionNeg PeriodPair.lemniscatic W₁ W₂ β Z =
        dpWeierstrassP PeriodPair.lemniscatic W₁ W₂ (dpAlpha PeriodPair.lemniscatic W₂) Z ∧
      deriv (dpWavefunctionPos PeriodPair.lemniscatic W₁ W₂ β) Z *
          dpWavefunctionNeg PeriodPair.lemniscatic W₁ W₂ β Z -
        deriv (dpWavefunctionNeg PeriodPair.lemniscatic W₁ W₂ β) Z *
          dpWavefunctionPos PeriodPair.lemniscatic W₁ W₂ β Z = 1 ∧
      deriv (deriv (dpWavefunctionPos PeriodPair.lemniscatic W₁ W₂ β)) Z +
        dpPotential PeriodPair.lemniscatic W₁ W₂ (dpAlpha PeriodPair.lemniscatic W₂) Z *
          dpWavefunctionPos PeriodPair.lemniscatic W₁ W₂ β Z = 0 ∧
      deriv (deriv (dpWavefunctionNeg PeriodPair.lemniscatic W₁ W₂ β)) Z +
        dpPotential PeriodPair.lemniscatic W₁ W₂ (dpAlpha PeriodPair.lemniscatic W₂) Z *
          dpWavefunctionNeg PeriodPair.lemniscatic W₁ W₂ β Z = 0 ∧
      3 / (4 * dpParamD PeriodPair.lemniscatic W₁ W₂ *
          (dpAlpha PeriodPair.lemniscatic W₂) ^ 2 * ℘'[PeriodPair.lemniscatic] W₁ ^ 2) -
        dpParamE PeriodPair.lemniscatic W₂ / 4 =
        1 / dpAlpha PeriodPair.lemniscatic W₂ -
          (1 / 4) * (dpAlpha PeriodPair.lemniscatic W₂) ^ 2 *
            ℘'[PeriodPair.lemniscatic] W₁ ^ 2 := by
  let L := PeriodPair.lemniscatic
  have hg₃ : L.g₃ = 0 := PeriodPair.lemniscatic_g₃
  have hg₂ : L.g₂ = 4 * L.e₁ ^ 2 := PeriodPair.lemniscatic_g₂_eq_four_mul_e₁_sq
  have he₁ : L.e₁ ≠ 0 := PeriodPair.lemniscatic_e₁_ne_zero
  obtain ⟨W₂, hW₂, hpW₂⟩ := L.exists_weierstrassP_eq (2 * L.e₁)
  have hW₂'_sq : ℘'[L] W₂ ^ 2 = 24 * L.e₁ ^ 3 := by
    rw [L.derivWeierstrassP_sq W₂ hW₂, hpW₂, hg₂, hg₃]
    ring
  have hW₂' : ℘'[L] W₂ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hW₂'_sq
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 he₁) hW₂'_sq.symm
  have hW₂''_eq : deriv ℘'[L] W₂ = 22 * L.e₁ ^ 2 := by
    rw [L.deriv_derivWeierstrassP hW₂, hpW₂, hg₂]
    ring
  have hW₂'' : deriv ℘'[L] W₂ ≠ 0 := by
    rw [hW₂''_eq]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 he₁)
  have hα_val : dpAlpha L W₂ = -(11 / (24 * L.e₁)) := by
    rw [dpAlpha_def, hW₂''_eq, hW₂'_sq]
    field_simp [he₁]
    ring
  have hα_ne : dpAlpha L W₂ ≠ 0 := by
    rw [hα_val]
    exact neg_ne_zero.mpr (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) he₁))
  obtain ⟨W₁, hW₁, hpW₁⟩ := L.exists_weierstrassP_eq (-(2 / 11 : ℂ) * L.e₁)
  have hα_rel : dpAlpha L W₂ = (℘[L] W₁ - ℘[L] W₂)⁻¹ := by
    rw [hα_val, hpW₁, hpW₂]
    field_simp [he₁]
    ring
  have hW₁'_sq : ℘'[L] W₁ ^ 2 = (936 / 1331 : ℂ) * L.e₁ ^ 3 := by
    rw [L.derivWeierstrassP_sq W₁ hW₁, hpW₁, hg₂, hg₃]
    ring
  have hW₁' : ℘'[L] W₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hW₁'_sq
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 he₁) hW₁'_sq.symm
  have hβ_prod_ne : dpAlpha L W₂ * ℘'[L] W₁ ≠ 0 := mul_ne_zero hα_ne hW₁'
  let β : ℂ := (dpAlpha L W₂ * ℘'[L] W₁) ^ (1 / 2 : ℂ)
  have hβ : β ^ 2 = dpAlpha L W₂ * ℘'[L] W₁ := by
    have hlog : ((2 : ℕ) : ℂ) * (Complex.log (dpAlpha L W₂ * ℘'[L] W₁) * (1 / 2 : ℂ)) =
        Complex.log (dpAlpha L W₂ * ℘'[L] W₁) := by
      push_cast
      ring
    dsimp only [β]
    rw [Complex.cpow_def_of_ne_zero hβ_prod_ne, ← Complex.exp_nat_mul, hlog,
      Complex.exp_log hβ_prod_ne]
  have hσW₁ : L.weierstrassSigma W₁ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff W₁).mp hW₁
  have hσW₂ : L.weierstrassSigma W₂ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff W₂).mp hW₂
  let f : ℂ → ℂ := fun z ↦ L.weierstrassSigma (W₁ - z) / L.weierstrassSigma (W₁ + z)
  have hf_cont : ContinuousAt f 0 := by
    have h1 : Continuous (fun z ↦ L.weierstrassSigma (W₁ - z)) :=
      L.continuous_weierstrassSigma.comp (continuous_const.sub continuous_id)
    have h2 : Continuous (fun z ↦ L.weierstrassSigma (W₁ + z)) :=
      L.continuous_weierstrassSigma.comp (continuous_const.add continuous_id)
    have h20 : L.weierstrassSigma (W₁ + 0) ≠ 0 := by simpa using hσW₁
    exact h1.continuousAt.div h2.continuousAt h20
  have hf0 : f 0 = 1 := by simp [f, div_self hσW₁]
  have hnhds₁ : f ⁻¹' Complex.slitPlane ∈ 𝓝 (0 : ℂ) := by
    refine hf_cont.preimage_mem_nhds ?_
    rw [hf0]
    exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hnhds₁
  let q : ℂ → ℂ := fun z ↦ if z = 0 then 1 else L.weierstrassSigma z / z
  have hq_tend : Filter.Tendsto q (𝓝[{0}ᶜ] (0 : ℂ)) (𝓝 (q 0)) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp L.hasDerivAt_weierstrassSigma_zero
    have hq0 : q 0 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [hq0]
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_ne : z ≠ 0 := hz
    have hqz : q z = L.weierstrassSigma z / z := ite_eq_right_iff.mpr fun h ↦ absurd h hz_ne
    simp only [hqz, slope_def_field, sub_zero, L.weierstrassSigma_zero]
  have hq_cont : ContinuousAt q 0 := continuousWithinAt_compl_self.mp hq_tend
  let g : ℂ → ℂ := fun z ↦
    -(L.weierstrassSigma (z + W₂) * L.weierstrassSigma (z - W₂)) /
      (L.weierstrassSigma W₂ ^ 2 * q z ^ 2)
  have hg_cont : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun z ↦ L.weierstrassSigma (z + W₂)) 0 :=
      (L.continuous_weierstrassSigma.comp (continuous_id.add continuous_const)).continuousAt
    have h2 : ContinuousAt (fun z ↦ L.weierstrassSigma (z - W₂)) 0 :=
      (L.continuous_weierstrassSigma.comp (continuous_id.sub continuous_const)).continuousAt
    have hden0 : L.weierstrassSigma W₂ ^ 2 * q 0 ^ 2 ≠ 0 := by
      simp [q, pow_ne_zero 2 hσW₂]
    exact ((h1.mul h2).neg).div (continuousAt_const.mul (hq_cont.pow 2)) hden0
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    have hneg : L.weierstrassSigma (0 - W₂) = -L.weierstrassSigma W₂ := by
      rw [zero_sub, L.weierstrassSigma_neg]
    have hq0 : q 0 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [zero_add, hneg, hq0]
    field_simp [hσW₂]
  have hnhds₂ : g ⁻¹' Complex.slitPlane ∈ 𝓝 (0 : ℂ) := by
    refine hg_cont.preimage_mem_nhds ?_
    rw [hg0]
    exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hnhds₂
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let S : Set ℝ :=
    (fun r : ℝ ↦ (r : ℂ)) ⁻¹' (L.lattice : Set ℂ) ∪
    (fun r : ℝ ↦ W₁ - (r : ℂ)) ⁻¹' (L.lattice : Set ℂ) ∪
    (fun r : ℝ ↦ W₁ + (r : ℂ)) ⁻¹' (L.lattice : Set ℂ)
  have hS_cnt : S.Countable :=
    ((L.countable_lattice.preimage Complex.ofReal_injective).union
      (L.countable_lattice.preimage fun a b hab ↦
        Complex.ofReal_injective (by linear_combination -hab))).union
      (L.countable_lattice.preimage fun a b hab ↦
        Complex.ofReal_injective (by linear_combination hab))
  obtain ⟨r, hr_compl, hr_ball⟩ :=
    Metric.mem_closure_iff.mp ((hS_cnt.dense_compl ℝ).closure_eq ▸ Set.mem_univ (δ / 2))
      (δ / 2) (half_pos hδ_pos)
  have hr_pos : 0 < r := by
    rw [Real.dist_eq, abs_sub_lt_iff] at hr_ball
    linarith
  have hr_lt : r < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff] at hr_ball
    linarith
  let Z : ℂ := (r : ℂ)
  have hZ : Z ∉ L.lattice := fun h ↦ hr_compl (Or.inl (Or.inl h))
  have hW₁mZ : W₁ - Z ∉ L.lattice := fun h ↦ hr_compl (Or.inl (Or.inr h))
  have hW₁pZ : W₁ + Z ∉ L.lattice := fun h ↦ hr_compl (Or.inr h)
  have hZ_norm : dist Z (0 : ℂ) < δ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact hr_lt
  have hslit_σ : L.weierstrassSigma (W₁ - Z) / L.weierstrassSigma (W₁ + Z) ∈ Complex.slitPlane :=
    hδ₁_sub (Metric.mem_ball.mpr (lt_of_lt_of_le hZ_norm (min_le_left _ _)))
  have hgZ_slit : g Z ∈ Complex.slitPlane :=
    hδ₂_sub (Metric.mem_ball.mpr (lt_of_lt_of_le hZ_norm (min_le_right _ _)))
  have hZ_ne : Z ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hgZ_eq : g Z = Z ^ 2 * (℘[L] Z - ℘[L] W₂) := by
    dsimp only [g]
    have hqZ : q Z = L.weierstrassSigma Z / Z := ite_eq_right_iff.mpr fun h ↦ absurd h hZ_ne
    rw [hqZ, L.weierstrassP_sub_eq_weierstrassSigma hZ hW₂]
    field_simp [hZ_ne, hσW₂]
  have hslit_℘ : ℘[L] Z - ℘[L] W₂ ∈ Complex.slitPlane := by
    rw [hgZ_eq] at hgZ_slit
    have hr2_pos : 0 < r ^ 2 := pow_pos hr_pos 2
    have hZ2_eq : Z ^ 2 = ((r ^ 2 : ℝ) : ℂ) := by
      dsimp only [Z]
      push_cast
      ring
    rw [hZ2_eq] at hgZ_slit
    rw [Complex.mem_slitPlane_iff] at hgZ_slit ⊢
    rcases hgZ_slit with hre | him
    · left
      have : (((r ^ 2 : ℝ) : ℂ) * (℘[L] Z - ℘[L] W₂)).re = r ^ 2 * (℘[L] Z - ℘[L] W₂).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [this] at hre
      exact pos_of_mul_pos_right hre hr2_pos.le
    · right
      have : (((r ^ 2 : ℝ) : ℂ) * (℘[L] Z - ℘[L] W₂)).im = r ^ 2 * (℘[L] Z - ℘[L] W₂).im := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [this] at him
      exact right_ne_zero_of_mul him
  have hZW₁ : ℘[L] Z ≠ ℘[L] W₁ := dp_weierstrassP_ne_of_W₁ L hZ hW₁ hW₁mZ hW₁pZ
  have hZW₂ : ℘[L] Z ≠ ℘[L] W₂ := sub_ne_zero.mp (Complex.slitPlane_ne_zero hslit_℘)
  have hP_ne : dpWeierstrassP L W₁ W₂ (dpAlpha L W₂) Z ≠ 0 := by
    rw [dpWeierstrassP_def]
    exact mul_ne_zero (one_div_ne_zero (mul_ne_zero hα_ne hW₁'))
      (div_ne_zero (sub_ne_zero.mpr hZW₁) (sub_ne_zero.mpr hZW₂))
  have hprod :=
    dpWavefunctionPos_mul_dpWavefunctionNeg L W₁ W₂ (dpAlpha L W₂) β Z hZ hW₁ hβ hα_ne hW₁' hZW₂
  have hψ₁_ne : dpWavefunctionPos L W₁ W₂ β Z ≠ 0 := fun h0 ↦
    hP_ne (by rw [← hprod, h0, zero_mul])
  have hψ₂_ne : dpWavefunctionNeg L W₁ W₂ β Z ≠ 0 := fun h0 ↦
    hP_ne (by rw [← hprod, h0, mul_zero])
  exact ⟨W₁, W₂, Z, β, hW₁, hW₂, hZ, hW₁mZ, hW₁pZ, hW₁', hW₂', hW₂'', hα_ne, hα_rel, hβ,
    hslit_σ, hslit_℘, hψ₁_ne, hψ₂_ne, hP_ne,
    deriv_dpWeierstrassP_sq_eq L W₁ W₂ hZ hW₁ hW₂ hW₁' hW₂' hW₂'' hZW₂ hα_rel,
    hasDerivAt_dpParamZ L W₁ W₂ (dpAlpha L W₂) Z hZ hW₁ hW₁mZ hW₁pZ hα_ne hW₁' hZW₁ hZW₂
      hα_rel hslit_σ,
    hprod,
    dpWavefunction_wronskian L W₁ W₂ (dpAlpha L W₂) β Z hZ hW₁ hW₁mZ hW₁pZ hW₁' hα_ne hβ
      hα_rel hslit_℘,
    dpWavefunctionPos_schrodinger_eq L W₁ W₂ β Z hZ hW₁ hW₂ hW₁mZ hW₁pZ hW₁' hW₂' hW₂''
      hα_rel hβ hslit_℘,
    dpWavefunctionNeg_schrodinger_eq L W₁ W₂ β Z hZ hW₁ hW₂ hW₁mZ hW₁pZ hW₁' hW₂' hW₂''
      hα_rel hβ hslit_℘,
    dpPotential_zero_matching L W₁ W₂ hW₁ hW₂ hW₁' hW₂' hW₂'' hα_rel⟩

end Papers.arxiv_2201_00265

end
