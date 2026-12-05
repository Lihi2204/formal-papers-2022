module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. E. Barnes, A. N. W. Hone, M.
   Senthilvelan, S. Stalin, "Similarity reductions of peakon equations: integrable cubic
   equations", arXiv:2205.14767 (v1), https://arxiv.org/abs/2205.14767v1, DOI:
   https://doi.org/10.1088/1751-8121/ac9653. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2205_14767.MCHTravellingWaves

/-!
# Travelling Wave Reductions of Novikov's and the Degasperis–Procesi Equations

This module formalizes the travelling-wave reductions of Novikov's equation and the
Degasperis–Procesi equation (Section 3.2, Theorem 3.2, Example 3.3, and Remark 3.4) from
L. E. Barnes, A. N. W. Hone, M. Senthilvelan, and S. Stalin, *Similarity reductions of peakon
equations: integrable cubic equations* (`arXiv:2205.14767v1`), in Lean under standard Lean axioms.

## Main declarations

* **Section 3.2 & Theorem 3.2**: `dpTravAlpha`, `dpTravVelocityD`, `dpTravProfileP`,
  `dpTravParamRel`, `novikovTravQRRel`, `novikovTravSecondOrderRODE`, `novikovTravFirstOrderRODE`,
  `novikovTravSecondOrderRODE_of_firstOrderRODE`, `novikovTravQRode_iff_secondOrderRODE`,
  `novikovTravCtilde`, `novikovTravConstE`, `novikovTravVelocityCSq`, `novikovTravProfileR`,
  `novikovTravProfileQ`, `novikovTravProfileUSq`, `novikovTravRecipQ`, `novikovTravExpTwoZ`,
  `novikovTravCoordZ`, `novikovTravProfileR_solves_firstOrderRODE`, `novikovTravRecipQ_eq`,
  `hasDerivAt_novikovTravCoordZ_eq_inv_Q`, `novikovTrav_parametric_solution`.
* **Example 3.3 & Remark 3.4**: `novikovTravExample_params`, `novikovTravExpTwoZ_add_period₁`,
  `novikovTravExpTwoZ_add_diag_period`, `novikovTravCoordZ_period_shift`, `dpTravKKFieldV`,
  `novikovTravModifiedVPlus`, `novikovTravModifiedVMinus`, `novikovTravSKFieldVHat`,
  `novikovTravKKFieldVPlus`, `novikovTravKKFieldVMinus`, `novikovTravModifiedVPlus_miura_SK`,
  `novikovTravModifiedVMinus_miura_SK`, `novikovTravModifiedVPlus_miura_KK`,
  `novikovTravModifiedVMinus_miura_KK`, `dpNovikovTrav_weierstrassP_W_eq`,
  `dpNovikovTrav_ctilde_inv_eq`, `dpNovikovTrav_velocityD_inv_eq`,
  `dpNovikovTrav_velocityD_inv_eq_ctilde_inv`, `dpNovikovTrav_params_nonvacuous`.

## Source correspondence

* `cubicpeakonreduction.tex`: Section 3.2 eqs. (3.14)–(3.39),
  Theorem 3.2, Example 3.3, and Remark 3.4
  (`\label{dpvn}`, lines 1424–1769).
-/
@[expose] public noncomputable section
open Complex Filter PeriodPair Set Topology WeierstrassCurve
namespace Papers.arxiv_2205_14767
/-! ### Section 3.2: Travelling Waves of Novikov's Equation and Negative KK/SK Reductions -/
/-- Parameter $\alpha = -\frac{\wp''_L(W_2)}{2\wp'_L(W_2)^2}$ appearing in the negative
Kaup–Kupershmidt travelling-wave reduction of the Degasperis–Procesi equation. -/
def dpTravAlpha (L : PeriodPair) (W₂ : ℂ) : ℂ := -deriv ℘'[L] W₂ / (2 * ℘'[L] W₂ ^ 2)
@[simp, grind =]
theorem dpTravAlpha_def (L : PeriodPair) (W₂ : ℂ) : dpTravAlpha L W₂ = -deriv ℘'[L] W₂ / (2 * ℘'[L]
  W₂ ^ 2) := rfl
/-- Wave velocity $d = -\frac{16\wp'_L(W_2)^6}{\wp'_L(W_1)^2 \wp''_L(W_2)^4}$ of the negative
Kaup–Kupershmidt travelling wave. -/
def dpTravVelocityD (L : PeriodPair) (W₁ W₂ : ℂ) : ℂ := -16 * ℘'[L] W₂ ^ 6 / (℘'[L] W₁ ^ 2 * deriv
  ℘'[L] W₂ ^ 4)
@[simp, grind =]
theorem dpTravVelocityD_def (L : PeriodPair) (W₁ W₂ : ℂ) : dpTravVelocityD L W₁ W₂ = -16 * ℘'[L] W₂
  ^ 6 / (℘'[L] W₁ ^ 2 * deriv ℘'[L] W₂ ^ 4) := rfl
/-- Travelling-wave profile $P(Z) = \frac{1}{\alpha \wp'_L(W_1)}\frac{\wp_L(Z) -
\wp_L(W_1)}{\wp_L(Z) - \wp_L(W_2)}$ of the negative Kaup–Kupershmidt flow. -/
def dpTravProfileP (L : PeriodPair) (W₁ W₂ Z : ℂ) : ℂ := 1 / (dpTravAlpha L W₂ * ℘'[L] W₁) * ((℘[L]
  Z - ℘[L] W₁) / (℘[L] Z - ℘[L] W₂))
@[simp, grind =]
theorem dpTravProfileP_def (L : PeriodPair) (W₁ W₂ Z : ℂ) : dpTravProfileP L W₁ W₂ Z = 1 /
  (dpTravAlpha L W₂ * ℘'[L] W₁) * ((℘[L] Z - ℘[L] W₁) / (℘[L] Z - ℘[L] W₂)) := rfl
/-- Parameter constraint $\alpha = (\wp_L(W_1) - \wp_L(W_2))^{-1}$ relating $W_1$ and $W_2$ in the
negative Kaup–Kupershmidt travelling-wave reduction. -/
def dpTravParamRel (L : PeriodPair) (W₁ W₂ : ℂ) : Prop := dpTravAlpha L W₂ = (℘[L] W₁ - ℘[L] W₂)⁻¹
@[simp, grind =]
theorem dpTravParamRel_def (L : PeriodPair) (W₁ W₂ : ℂ) : dpTravParamRel L W₁ W₂ ↔ dpTravAlpha L W₂
  = (℘[L] W₁ - ℘[L] W₂)⁻¹ := Iff.rfl
/-- First-integrated conservation relation $c Q(Z) = R(Z)^2 + \tilde{c}$ connecting the travelling
waves of Novikov's equation and the negative Sawada–Kotera system. -/
def novikovTravQRRel (c ctilde : ℂ) (Q R : ℂ → ℂ) (Z : ℂ) : Prop := c * Q Z = R Z ^ 2 + ctilde
@[simp, grind =]
theorem novikovTravQRRel_def (c ctilde : ℂ) (Q R : ℂ → ℂ) (Z : ℂ) : novikovTravQRRel c ctilde Q R Z
  ↔ c * Q Z = R Z ^ 2 + ctilde := Iff.rfl
/-- Second-order travelling-wave ODE for $R(Z)$ in the negative Sawada–Kotera reduction:
$\tilde{c}\left(\frac{R''(Z)}{R(Z)^2 + \tilde{c}} - \frac{R(Z) R'(Z)^2}{(R(Z)^2 +
\tilde{c})^2}\right) = \frac{c^2 R(Z)}{(R(Z)^2 + \tilde{c})^2} - 1$. -/
def novikovTravSecondOrderRODE (c ctilde : ℂ) (R : ℂ → ℂ) (Z : ℂ) : Prop := ctilde * (deriv (deriv
  R) Z / (R Z ^ 2 + ctilde) - R Z * deriv R Z ^ 2 / (R Z ^ 2 + ctilde) ^ 2) = c ^ 2 * R Z / (R Z ^ 2
  + ctilde) ^ 2 - 1
@[simp, grind =]
theorem novikovTravSecondOrderRODE_def (c ctilde : ℂ) (R : ℂ → ℂ) (Z : ℂ) :
  novikovTravSecondOrderRODE c ctilde R Z ↔ ctilde * (deriv (deriv R) Z / (R Z ^ 2 + ctilde) - R Z *
  deriv R Z ^ 2 / (R Z ^ 2 + ctilde) ^ 2) = c ^ 2 * R Z / (R Z ^ 2 + ctilde) ^ 2 - 1 := Iff.rfl
/-- First-order integrated travelling-wave ODE for $R(Z)$ in the negative Sawada–Kotera reduction:
$\tilde{c} R'(Z)^2 + 2(R(Z) - e)(R(Z)^2 + \tilde{c}) + c^2 = 0$. -/
def novikovTravFirstOrderRODE (c ctilde e : ℂ) (R : ℂ → ℂ) (Z : ℂ) : Prop := ctilde * deriv R Z ^ 2
  + 2 * (R Z - e) * (R Z ^ 2 + ctilde) + c ^ 2 = 0
@[simp, grind =]
theorem novikovTravFirstOrderRODE_def (c ctilde e : ℂ) (R : ℂ → ℂ) (Z : ℂ) :
  novikovTravFirstOrderRODE c ctilde e R Z ↔ ctilde * deriv R Z ^ 2 + 2 * (R Z - e) * (R Z ^ 2 +
  ctilde) + c ^ 2 = 0 := Iff.rfl
/-- Differentiating the first-order ODE `novikovTravFirstOrderRODE c ctilde e R` yields the
second-order ODE `novikovTravSecondOrderRODE c ctilde R Z` whenever $R'(Z) \neq 0$ and $R(Z)^2 +
\tilde{c} \neq 0$. -/
theorem novikovTravSecondOrderRODE_of_firstOrderRODE {c ctilde e : ℂ} {R : ℂ → ℂ} {Z : ℂ} (hR :
  HasDerivAt R (deriv R Z) Z) (hR' : HasDerivAt (deriv R) (deriv (deriv R) Z) Z) (heq : ∀ᶠ u in 𝓝 Z,
  novikovTravFirstOrderRODE c ctilde e R u) (hdR : deriv R Z ≠ 0) (hden : R Z ^ 2 + ctilde ≠ 0) :
  novikovTravSecondOrderRODE c ctilde R Z := by
  have hZ : ctilde * deriv R Z ^ 2 + 2 * (R Z - e) * (R Z ^ 2 + ctilde) + c ^ 2 = 0 :=
    heq.self_of_nhds
  have hlhs : HasDerivAt (fun u ↦ ctilde * deriv R u ^ 2 + 2 * (R u - e) * (R u ^ 2 + ctilde) + c ^
    2) (2 * deriv R Z * (ctilde * deriv (deriv R) Z + (R Z ^ 2 + ctilde) + 2 * R Z * (R Z - e))) Z
    := by
    refine ((((hR'.pow 2).const_mul ctilde).add (((hR.sub_const e).const_mul 2).mul ((hR.pow
      2).add_const ctilde))).add_const (c ^ 2)).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hev0 : (fun u ↦ ctilde * deriv R u ^ 2 + 2 * (R u - e) * (R u ^ 2 + ctilde) + c ^ 2) =ᶠ[𝓝 Z]
    fun _ ↦ (0 : ℂ) := heq.mono fun _ hu ↦ hu
  have hrhs : HasDerivAt (fun u ↦ ctilde * deriv R u ^ 2 + 2 * (R u - e) * (R u ^ 2 + ctilde) + c ^
    2) 0 Z := (hasDerivAt_const Z (0 : ℂ)).congr_of_eventuallyEq hev0
  have hd0 := hlhs.unique hrhs
  have hcomb : (R Z ^ 2 + ctilde) * (ctilde * deriv (deriv R) Z + (R Z ^ 2 + ctilde)) - R Z *
    (ctilde * deriv R Z ^ 2 + c ^ 2) = 0 := by
    have h1 : ctilde * deriv (deriv R) Z + (R Z ^ 2 + ctilde) + 2 * R Z * (R Z - e) = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hdR); linear_combination hd0
    linear_combination (R Z ^ 2 + ctilde) * h1 - R Z * hZ
  rw [novikovTravSecondOrderRODE_def]; field_simp [hden]; linear_combination hcomb
/-- Equivalence between the negative Sawada–Kotera coupled equation $\frac{R''(Z) + 1}{R(Z)} =
\frac{1}{2}\frac{Q''(Z)}{Q(Z)} - \frac{1}{4}\frac{Q'(Z)^2}{Q(Z)^2} + \frac{1}{Q(Z)^2}$ and the
second-order ODE `novikovTravSecondOrderRODE c ctilde R Z` under $c Q(Z) = R(Z)^2 + \tilde{c}$. -/
theorem novikovTravQRode_iff_secondOrderRODE {c ctilde : ℂ} {Q R : ℂ → ℂ} {Z : ℂ} (hc : c ≠ 0) (hR0
  : R Z ≠ 0) (hQ0 : Q Z ≠ 0) (hQR : c * Q Z = R Z ^ 2 + ctilde) (hQR' : c * deriv Q Z = 2 * R Z *
  deriv R Z) (hQR'' : c * deriv (deriv Q) Z = 2 * R Z * deriv (deriv R) Z + 2 * deriv R Z ^ 2) :
  ((deriv (deriv R) Z + 1) / R Z = 1 / 2 * (deriv (deriv Q) Z / Q Z) - 1 / 4 * (deriv Q Z / Q Z) ^ 2
  + 1 / Q Z ^ 2) ↔ novikovTravSecondOrderRODE c ctilde R Z := by
  have hden : R Z ^ 2 + ctilde ≠ 0 := by rw [← hQR]; exact mul_ne_zero hc hQ0
  have hQ_eq : Q Z = (R Z ^ 2 + ctilde) / c := eq_div_of_mul_eq hc (by linear_combination hQR)
  have hQ'_eq : deriv Q Z = 2 * R Z * deriv R Z / c :=
    eq_div_of_mul_eq hc (by linear_combination hQR')
  have hQ''_eq : deriv (deriv Q) Z = (2 * R Z * deriv (deriv R) Z + 2 * deriv R Z ^ 2) / c :=
    eq_div_of_mul_eq hc (by linear_combination hQR'')
  rw [novikovTravSecondOrderRODE_def, hQ_eq, hQ'_eq, hQ''_eq]
  constructor <;> intro h
  · field_simp [hc, hR0, hden] at h ⊢; linear_combination h / 4
  · field_simp [hc, hR0, hden] at h ⊢; linear_combination 4 * h
/-! ### Weierstrass Elliptic Solution of the Novikov Travelling-Wave Reduction and Theorem 3.2 -/
/-- The reciprocally transformed wave velocity parameter $\tilde{c} = \frac{1}{2\wp''_L(W)}$ for
Novikov travelling waves. -/
def novikovTravCtilde (L : PeriodPair) (W : ℂ) : ℂ := 1 / (2 * deriv ℘'[L] W)
@[simp, grind =]
theorem novikovTravCtilde_def (L : PeriodPair) (W : ℂ) : novikovTravCtilde L W = 1 / (2 * deriv
  ℘'[L] W) := rfl
/-- The integration constant $e = 6\tilde{c}\wp_L(W)$ in the first-order elliptic ODE for Novikov
travelling waves. -/
def novikovTravConstE (L : PeriodPair) (W : ℂ) : ℂ := 6 * novikovTravCtilde L W * ℘[L] W
@[simp, grind =]
theorem novikovTravConstE_def (L : PeriodPair) (W : ℂ) : novikovTravConstE L W = 6 *
  novikovTravCtilde L W * ℘[L] W := rfl
/-- The squared wave velocity $c^2 = 4\tilde{c}^3\big(6\wp_L(W)\wp''_L(W) - \wp'_L(W)^2\big)$ for
Novikov travelling waves. -/
def novikovTravVelocityCSq (L : PeriodPair) (W : ℂ) : ℂ := 4 * novikovTravCtilde L W ^ 3 * (6 * ℘[L]
  W * deriv ℘'[L] W - ℘'[L] W ^ 2)
@[simp, grind =]
theorem novikovTravVelocityCSq_def (L : PeriodPair) (W : ℂ) : novikovTravVelocityCSq L W = 4 *
  novikovTravCtilde L W ^ 3 * (6 * ℘[L] W * deriv ℘'[L] W - ℘'[L] W ^ 2) := rfl
/-- The elliptic travelling-wave profile $R(Z) = -2\tilde{c}\big(\wp_L(Z) - \wp_L(W)\big)$ solving
the first-order negative Sawada–Kotera ODE. -/
def novikovTravProfileR (L : PeriodPair) (W Z : ℂ) : ℂ := -2 * novikovTravCtilde L W * (℘[L] Z -
  ℘[L] W)
@[simp, grind =]
theorem novikovTravProfileR_def (L : PeriodPair) (W Z : ℂ) : novikovTravProfileR L W Z = -2 *
  novikovTravCtilde L W * (℘[L] Z - ℘[L] W) := rfl
/-- The elliptic travelling-wave profile $Q(Z) = (R(Z)^2 + \tilde{c}) / c$ for Novikov travelling
waves. -/
def novikovTravProfileQ (L : PeriodPair) (c W Z : ℂ) : ℂ := (novikovTravProfileR L W Z ^ 2 +
  novikovTravCtilde L W) / c
@[simp, grind =]
theorem novikovTravProfileQ_def (L : PeriodPair) (c W Z : ℂ) : novikovTravProfileQ L c W Z =
  (novikovTravProfileR L W Z ^ 2 + novikovTravCtilde L W) / c := rfl
/-- The squared parametric Novikov travelling-wave amplitude profile $U(Z)^2 =
\frac{c\,R(Z)^2}{R(Z)^2 + \tilde{c}}$. -/
def novikovTravProfileUSq (L : PeriodPair) (c W Z : ℂ) : ℂ := c * novikovTravProfileR L W Z ^ 2 /
  (novikovTravProfileR L W Z ^ 2 + novikovTravCtilde L W)
@[simp, grind =]
theorem novikovTravProfileUSq_def (L : PeriodPair) (c W Z : ℂ) : novikovTravProfileUSq L c W Z = c *
  novikovTravProfileR L W Z ^ 2 / (novikovTravProfileR L W Z ^ 2 + novikovTravCtilde L W) := rfl
/-- Partial-fraction representation of $1 / Q(Z)$ in terms of the pole parameters $W_+, W_-$:
$\frac{1}{2}\left(\frac{\wp'_L(W_+)}{\wp_L(Z) - \wp_L(W_+)} + \frac{\wp'_L(W_-)}{\wp_L(Z) -
\wp_L(W_-)}\right)$. -/
def novikovTravRecipQ (L : PeriodPair) (Wplus Wminus Z : ℂ) : ℂ := 1 / 2 * (℘'[L] Wplus / (℘[L] Z -
  ℘[L] Wplus) + ℘'[L] Wminus / (℘[L] Z - ℘[L] Wminus))
@[simp, grind =]
theorem novikovTravRecipQ_def (L : PeriodPair) (Wplus Wminus Z : ℂ) : novikovTravRecipQ L Wplus
  Wminus Z = 1 / 2 * (℘'[L] Wplus / (℘[L] Z - ℘[L] Wplus) + ℘'[L] Wminus / (℘[L] Z - ℘[L] Wminus))
  := rfl
/-- Exponential of $2 z(Z)$ for the parametric Novikov travelling-wave coordinate: $\exp(2 z(Z)) =
\frac{\sigma_L(Z - W_+)\,\sigma_L(Z - W_-)}{\sigma_L(Z + W_+)\,\sigma_L(Z + W_-)}
\exp\big(2(\zeta_L(W_+) + \zeta_L(W_-))Z + 2 c_0\big)$. -/
def novikovTravExpTwoZ (L : PeriodPair) (Wplus Wminus c₀ Z : ℂ) : ℂ := (L.weierstrassSigma (Z -
  Wplus) * L.weierstrassSigma (Z - Wminus)) / (L.weierstrassSigma (Z + Wplus) * L.weierstrassSigma
  (Z + Wminus)) * Complex.exp (2 * (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) * Z + 2 *
  c₀)
@[simp, grind =]
theorem novikovTravExpTwoZ_def (L : PeriodPair) (Wplus Wminus c₀ Z : ℂ) : novikovTravExpTwoZ L Wplus
  Wminus c₀ Z = (L.weierstrassSigma (Z - Wplus) * L.weierstrassSigma (Z - Wminus)) /
  (L.weierstrassSigma (Z + Wplus) * L.weierstrassSigma (Z + Wminus)) * Complex.exp (2 *
  (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) * Z + 2 * c₀) := rfl
/-- Parametric travelling-wave coordinate $z(Z) = \frac{1}{2}\big(\log\sigma_L(Z - W_+) +
\log\sigma_L(Z - W_-) - \log\sigma_L(Z + W_+) - \log\sigma_L(Z + W_-)\big) + (\zeta_L(W_+) +
\zeta_L(W_-))Z + c_0$ for Novikov's equation. -/
def novikovTravCoordZ (L : PeriodPair) (Wplus Wminus c₀ Z : ℂ) : ℂ := 1 / 2 * (Complex.log
  (L.weierstrassSigma (Z - Wplus)) + Complex.log (L.weierstrassSigma (Z - Wminus)) - Complex.log
  (L.weierstrassSigma (Z + Wplus)) - Complex.log (L.weierstrassSigma (Z + Wminus))) +
  (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) * Z + c₀
@[simp, grind =]
theorem novikovTravCoordZ_def (L : PeriodPair) (Wplus Wminus c₀ Z : ℂ) : novikovTravCoordZ L Wplus
  Wminus c₀ Z = 1 / 2 * (Complex.log (L.weierstrassSigma (Z - Wplus)) + Complex.log
  (L.weierstrassSigma (Z - Wminus)) - Complex.log (L.weierstrassSigma (Z + Wplus)) - Complex.log
  (L.weierstrassSigma (Z + Wminus))) + (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) * Z + c₀
  := rfl
/-- Derivative of `novikovTravProfileR`: $R'(Z) = -2\tilde{c}\wp'_L(Z)$. -/
theorem hasDerivAt_novikovTravProfileR (L : PeriodPair) (W : ℂ) {Z : ℂ} (hZ : Z ∉ L.lattice) :
  HasDerivAt (novikovTravProfileR L W) (-2 * novikovTravCtilde L W * ℘'[L] Z) Z :=
  ((L.hasDerivAt_weierstrassP hZ).sub_const (℘[L] W)).const_mul (-2 * novikovTravCtilde L W)
/-- **Elliptic solution of the first-order negative Sawada–Kotera travelling-wave ODE**: for $Z, W
\notin \Lambda_L$ with $\wp''_L(W) \neq 0$ and $c^2 = \mathrm{novikovTravVelocityCSq}(L, W)$, the
profile $R(Z) = \mathrm{novikovTravProfileR}(L, W, Z)$ satisfies $\tilde{c} R'(Z)^2 + 2(R(Z) -
e)(R(Z)^2 + \tilde{c}) + c^2 = 0$. -/
theorem novikovTravProfileR_solves_firstOrderRODE (L : PeriodPair) {c W Z : ℂ} (hZ : Z ∉ L.lattice)
  (hW : W ∉ L.lattice) (hW'' : deriv ℘'[L] W ≠ 0) (hc : c ^ 2 = novikovTravVelocityCSq L W) :
  novikovTravFirstOrderRODE c (novikovTravCtilde L W) (novikovTravConstE L W) (novikovTravProfileR L
  W) Z := by
  have hct_mul : 2 * novikovTravCtilde L W * deriv ℘'[L] W = 1 := by
    rw [novikovTravCtilde_def]; field_simp [hW'']
  rw [novikovTravFirstOrderRODE_def, (hasDerivAt_novikovTravProfileR L W hZ).deriv, hc,
    novikovTravProfileR_def, novikovTravConstE_def, novikovTravVelocityCSq_def]
  have hsqZ := L.derivWeierstrassP_sq Z hZ; have hsqW := L.derivWeierstrassP_sq W hW
  have h2W := L.deriv_derivWeierstrassP hW
  linear_combination 4 * novikovTravCtilde L W ^ 3 * (hsqZ - hsqW) - 8 * novikovTravCtilde L W ^ 3 *
    (℘[L] Z - ℘[L] W) * h2W + 4 * novikovTravCtilde L W ^ 2 * (℘[L] Z + 2 * ℘[L] W) * hct_mul
/-- Under the Vieta pole relations $\wp_L(W_+) + \wp_L(W_-) = 2\wp_L(W)$ and $\wp_L(W_+)\wp_L(W_-) =
\wp_L(W)^2 + \frac{1}{4\tilde{c}}$, the difference of the pole values satisfies $(\wp_L(W_+) -
\wp_L(W_-))^2 = -\frac{1}{\tilde{c}}$. -/
theorem novikovTrav_weierstrassP_sub_sq (L : PeriodPair) {W Wplus Wminus ctilde : ℂ} (hsum : ℘[L]
  Wplus + ℘[L] Wminus = 2 * ℘[L] W) (hprod : ℘[L] Wplus * ℘[L] Wminus = ℘[L] W ^ 2 + 1 / (4 *
  ctilde)) (hct : ctilde ≠ 0) : (℘[L] Wplus - ℘[L] Wminus) ^ 2 = -1 / ctilde := by
  have halg : (℘[L] Wplus - ℘[L] Wminus) ^ 2 = (℘[L] Wplus + ℘[L] Wminus) ^ 2 - 4 * (℘[L] Wplus *
    ℘[L] Wminus) := by ring
  rw [halg, hsum, hprod]; field_simp [hct]; ring
/-- Factorization of `novikovTravProfileR L W u ^ 2 + novikovTravCtilde L W` at poles
`Wplus`, `Wminus`. -/
theorem novikovTravProfileR_sq_add_ctilde_eq (L : PeriodPair) {W Wplus Wminus : ℂ} (u : ℂ)
  (hW'' : deriv ℘'[L] W ≠ 0) (hsum : ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W) (hprod : ℘[L] Wplus *
  ℘[L] Wminus = ℘[L] W ^ 2 + 1 / (4 * novikovTravCtilde L W)) : novikovTravProfileR L W u ^ 2 +
  novikovTravCtilde L W = 4 * novikovTravCtilde L W ^ 2 * (℘[L] u - ℘[L] Wplus) * (℘[L] u - ℘[L]
  Wminus) := by
  have hct : novikovTravCtilde L W ≠ 0 := by
    rw [novikovTravCtilde_def]; exact div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hW'')
  have hprod' : 4 * novikovTravCtilde L W * (℘[L] Wplus * ℘[L] Wminus) = 4 * novikovTravCtilde L W *
    ℘[L] W ^ 2 + 1 := by rw [hprod]; field_simp [hct]
  rw [novikovTravProfileR_def]
  linear_combination 4 * novikovTravCtilde L W ^ 2 * ℘[L] u * hsum - novikovTravCtilde L W * hprod'
/-- At the pole parameters $W_\pm \notin \Lambda_L$ satisfying $\wp_L(W_+) + \wp_L(W_-) = 2\wp_L(W)$
and $\wp_L(W_+)\wp_L(W_-) = \wp_L(W)^2 + \frac{1}{4\tilde{c}}$, the derivatives $\wp'_L(W_\pm)$
satisfy $\wp'_L(W_+)^2 = -c^2 / (4\tilde{c}^3)$ and $\wp'_L(W_-)^2 = -c^2 / (4\tilde{c}^3)$. -/
theorem novikovTrav_derivWeierstrassP_Wpm_sq (L : PeriodPair) {c W Wplus Wminus : ℂ} (hW : W ∉
  L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice) (hW'' : deriv ℘'[L] W ≠ 0) (hc : c
  ^ 2 = novikovTravVelocityCSq L W) (hsum : ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W) (hprod : ℘[L]
  Wplus * ℘[L] Wminus = ℘[L] W ^ 2 + 1 / (4 * novikovTravCtilde L W)) : ℘'[L] Wplus ^ 2 = -c ^ 2 /
  (4 * novikovTravCtilde L W ^ 3) ∧ ℘'[L] Wminus ^ 2 = -c ^ 2 / (4 * novikovTravCtilde L W ^ 3) :=
  by
  have hct : novikovTravCtilde L W ≠ 0 := by
    rw [novikovTravCtilde_def]; exact div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hW'')
  have hRp : novikovTravProfileR L W Wplus ^ 2 + novikovTravCtilde L W = 0 := by
    rw [novikovTravProfileR_sq_add_ctilde_eq L Wplus hW'' hsum hprod]; ring
  have hRm : novikovTravProfileR L W Wminus ^ 2 + novikovTravCtilde L W = 0 := by
    rw [novikovTravProfileR_sq_add_ctilde_eq L Wminus hW'' hsum hprod]; ring
  have hode_p : novikovTravCtilde L W * deriv (novikovTravProfileR L W) Wplus ^ 2 + 2 *
    (novikovTravProfileR L W Wplus - novikovTravConstE L W) * (novikovTravProfileR L W Wplus ^ 2 +
    novikovTravCtilde L W) + c ^ 2 = 0 := novikovTravProfileR_solves_firstOrderRODE L hWp hW hW'' hc
  have hode_m : novikovTravCtilde L W * deriv (novikovTravProfileR L W) Wminus ^ 2 + 2 *
    (novikovTravProfileR L W Wminus - novikovTravConstE L W) * (novikovTravProfileR L W Wminus ^ 2 +
    novikovTravCtilde L W) + c ^ 2 = 0 := novikovTravProfileR_solves_firstOrderRODE L hWm hW hW'' hc
  rw [(hasDerivAt_novikovTravProfileR L W hWp).deriv, hRp, mul_zero, add_zero] at hode_p
  rw [(hasDerivAt_novikovTravProfileR L W hWm).deriv, hRm, mul_zero, add_zero] at hode_m
  constructor
  · field_simp [hct]; linear_combination hode_p
  · field_simp [hct]; linear_combination hode_m
/-- **Partial-fraction decomposition of $1 / Q(Z)$**: under the pole parameter relations for $W_+$
and $W_-$, $\frac{1}{2}\left(\frac{\wp'_L(W_+)}{\wp_L(Z) - \wp_L(W_+)} + \frac{\wp'_L(W_-)}{\wp_L(Z)
- \wp_L(W_-)}\right) = \frac{c}{R(Z)^2 + \tilde{c}} = \frac{1}{Q(Z)}$. -/
theorem novikovTravRecipQ_eq (L : PeriodPair) {c W Wplus Wminus Z : ℂ} (hW'' : deriv ℘'[L] W ≠ 0)
  (hsum : ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W) (hprod : ℘[L] Wplus * ℘[L] Wminus = ℘[L] W ^ 2 + 1
  / (4 * novikovTravCtilde L W)) (hWp_ne_Wm : ℘[L] Wplus ≠ ℘[L] Wminus) (hWp' : ℘'[L] Wplus = c / (2
  * novikovTravCtilde L W ^ 2 * (℘[L] Wplus - ℘[L] Wminus))) (hWm' : ℘'[L] Wminus = -℘'[L] Wplus)
  (hZp : ℘[L] Z ≠ ℘[L] Wplus) (hZm : ℘[L] Z ≠ ℘[L] Wminus) : novikovTravRecipQ L Wplus Wminus Z = c
  / (novikovTravProfileR L W Z ^ 2 + novikovTravCtilde L W) := by
  have hct : novikovTravCtilde L W ≠ 0 := by
    rw [novikovTravCtilde_def]; exact div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hW'')
  have hZp' : ℘[L] Z - ℘[L] Wplus ≠ 0 := sub_ne_zero.mpr hZp
  have hZm' : ℘[L] Z - ℘[L] Wminus ≠ 0 := sub_ne_zero.mpr hZm
  have hpm : ℘[L] Wplus - ℘[L] Wminus ≠ 0 := sub_ne_zero.mpr hWp_ne_Wm
  have hfac := novikovTravProfileR_sq_add_ctilde_eq L Z hW'' hsum hprod
  rw [novikovTravRecipQ_def, hWm', hWp', hfac]; field_simp [hct, hZp', hZm', hpm]; ring
/-- The squared Novikov amplitude profile satisfies $U(Z)^2 = R(Z)^2 / Q(Z)$ whenever $c \neq 0$. -/
theorem novikovTravProfileUSq_eq_div_Q (L : PeriodPair) {c W Z : ℂ} (hc : c ≠ 0) :
  novikovTravProfileUSq L c W Z = novikovTravProfileR L W Z ^ 2 / novikovTravProfileQ L c W Z := by
  rw [novikovTravProfileUSq_def, novikovTravProfileQ_def]; field_simp [hc]
/-- Away from $\Lambda_L \pm W_+$ and $\Lambda_L \pm W_-$, `novikovTravExpTwoZ L Wplus Wminus c₀ Z`
is nonzero. -/
theorem novikovTravExpTwoZ_ne_zero (L : PeriodPair) (c₀ : ℂ) {Wplus Wminus Z : ℂ} (hsub_p : Z -
  Wplus ∉ L.lattice) (hsub_m : Z - Wminus ∉ L.lattice) (hadd_p : Z + Wplus ∉ L.lattice) (hadd_m : Z
  + Wminus ∉ L.lattice) : novikovTravExpTwoZ L Wplus Wminus c₀ Z ≠ 0 :=
  mul_ne_zero (div_ne_zero
    (mul_ne_zero (weierstrassSigma_ne_zero_of_notMem_lattice L hsub_p)
      (weierstrassSigma_ne_zero_of_notMem_lattice L hsub_m))
    (mul_ne_zero (weierstrassSigma_ne_zero_of_notMem_lattice L hadd_p)
      (weierstrassSigma_ne_zero_of_notMem_lattice L hadd_m))) (Complex.exp_ne_zero _)
/-- Derivative of `novikovTravExpTwoZ`: for $Z, W_\pm, Z \pm W_\pm \notin \Lambda_L$,
$\frac{\mathrm{d}}{\mathrm{d}Z}\exp(2 z(Z)) = 2\,\mathrm{novikovTravRecipQ}(L, W_+, W_-, Z)\,\exp(2
z(Z))$. -/
theorem hasDerivAt_novikovTravExpTwoZ (L : PeriodPair) (c₀ : ℂ) {Wplus Wminus Z : ℂ} (hZ : Z ∉
  L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice) (hsub_p : Z - Wplus ∉ L.lattice)
  (hsub_m : Z - Wminus ∉ L.lattice) (hadd_p : Z + Wplus ∉ L.lattice) (hadd_m : Z + Wminus ∉
  L.lattice) : HasDerivAt (novikovTravExpTwoZ L Wplus Wminus c₀) (2 * novikovTravRecipQ L Wplus
  Wminus Z * novikovTravExpTwoZ L Wplus Wminus c₀ Z) Z := by
  have hσap := weierstrassSigma_ne_zero_of_notMem_lattice L hadd_p
  have hσam := weierstrassSigma_ne_zero_of_notMem_lattice L hadd_m
  have hlin : HasDerivAt (fun u ↦ 2 * (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) * u + 2 *
    c₀) (2 * (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus)) Z := by
    simpa using ((hasDerivAt_id Z).const_mul (2 * (L.weierstrassZeta Wplus + L.weierstrassZeta
      Wminus))).add_const (2 * c₀)
  refine ((((hasDerivAt_weierstrassSigma_sub L hsub_p).mul (hasDerivAt_weierstrassSigma_sub L
    hsub_m)).div ((hasDerivAt_weierstrassSigma_add L hadd_p).mul (hasDerivAt_weierstrassSigma_add L
    hadd_m)) (mul_ne_zero hσap hσam)).mul hlin.cexp).congr_deriv ?_
  rw [novikovTravRecipQ_def, novikovTravExpTwoZ_def, derivWeierstrassP_right_div_weierstrassP_sub L
    hZ hWp hadd_p hsub_p, derivWeierstrassP_right_div_weierstrassP_sub L hZ hWm hadd_m hsub_m]
  simp only [Pi.div_apply, Pi.mul_apply]; field_simp [hσap, hσam]; ring
/-- Half the logarithmic derivative of `novikovTravExpTwoZ` equals `novikovTravRecipQ L Wplus Wminus
Z`. -/
theorem deriv_novikovTravExpTwoZ_div (L : PeriodPair) (c₀ : ℂ) {Wplus Wminus Z : ℂ} (hZ : Z ∉
  L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice) (hsub_p : Z - Wplus ∉ L.lattice)
  (hsub_m : Z - Wminus ∉ L.lattice) (hadd_p : Z + Wplus ∉ L.lattice) (hadd_m : Z + Wminus ∉
  L.lattice) : 1 / 2 * (deriv (novikovTravExpTwoZ L Wplus Wminus c₀) Z / novikovTravExpTwoZ L Wplus
  Wminus c₀ Z) = novikovTravRecipQ L Wplus Wminus Z := by
  have hne := novikovTravExpTwoZ_ne_zero L c₀ hsub_p hsub_m hadd_p hadd_m
  rw [(hasDerivAt_novikovTravExpTwoZ L c₀ hZ hWp hWm hsub_p hsub_m hadd_p hadd_m).deriv]
  field_simp [hne]
/-- **Derivative of the parametric Novikov travelling-wave coordinate $z(Z)$**: when $\sigma_L(Z \pm
W_+), \sigma_L(Z \pm W_-) \in \mathrm{slitPlane}$ and $Z, W_+, W_- \notin \Lambda_L$,
$\frac{\mathrm{d}z}{\mathrm{d}Z} = \mathrm{novikovTravRecipQ}(L, W_+, W_-, Z)$. -/
theorem hasDerivAt_novikovTravCoordZ (L : PeriodPair) (c₀ : ℂ) {Wplus Wminus Z : ℂ} (hZ : Z ∉
  L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice) (hσ_sp : L.weierstrassSigma (Z -
  Wplus) ∈ Complex.slitPlane) (hσ_sm : L.weierstrassSigma (Z - Wminus) ∈ Complex.slitPlane) (hσ_ap :
  L.weierstrassSigma (Z + Wplus) ∈ Complex.slitPlane) (hσ_am : L.weierstrassSigma (Z + Wminus) ∈
  Complex.slitPlane) : HasDerivAt (novikovTravCoordZ L Wplus Wminus c₀) (novikovTravRecipQ L Wplus
  Wminus Z) Z := by
  have h5 : HasDerivAt (fun u ↦ (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) * u)
    (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) Z := by
    simpa using (hasDerivAt_id Z).const_mul (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus)
  refine (((((((hasDerivAt_log_weierstrassSigma_sub L hσ_sp).add
    (hasDerivAt_log_weierstrassSigma_sub L hσ_sm)).sub (hasDerivAt_log_weierstrassSigma_add L
    hσ_ap)).sub (hasDerivAt_log_weierstrassSigma_add L hσ_am)).const_mul (1 / 2 : ℂ)).add
    h5).add_const c₀).congr_deriv ?_
  rw [novikovTravRecipQ_def, derivWeierstrassP_right_div_weierstrassP_sub L hZ hWp
    (notMem_lattice_of_weierstrassSigma_mem_slitPlane L hσ_ap)
    (notMem_lattice_of_weierstrassSigma_mem_slitPlane L hσ_sp),
    derivWeierstrassP_right_div_weierstrassP_sub L hZ hWm
    (notMem_lattice_of_weierstrassSigma_mem_slitPlane L hσ_am)
    (notMem_lattice_of_weierstrassSigma_mem_slitPlane L hσ_sm)]; ring
/-- **Parametric Novikov travelling-wave hodograph theorem**: under the pole parameter relations for
$W_+$ and $W_-$, the parametric coordinate $z(Z) = \mathrm{novikovTravCoordZ}(L, W_+, W_-, c_0, Z)$
satisfies $\frac{\mathrm{d}z}{\mathrm{d}Z} = \frac{1}{Q(Z)}$. -/
theorem hasDerivAt_novikovTravCoordZ_eq_inv_Q (L : PeriodPair) (c₀ : ℂ) {c W Wplus Wminus Z : ℂ} (hZ
  : Z ∉ L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice) (hc : c ≠ 0) (hσ_sp :
  L.weierstrassSigma (Z - Wplus) ∈ Complex.slitPlane) (hσ_sm : L.weierstrassSigma (Z - Wminus) ∈
  Complex.slitPlane) (hσ_ap : L.weierstrassSigma (Z + Wplus) ∈ Complex.slitPlane) (hσ_am :
  L.weierstrassSigma (Z + Wminus) ∈ Complex.slitPlane) (hW'' : deriv ℘'[L] W ≠ 0) (hsum : ℘[L]
  Wplus + ℘[L] Wminus = 2 * ℘[L] W) (hprod : ℘[L] Wplus * ℘[L] Wminus = ℘[L] W ^ 2 + 1 / (4 *
  novikovTravCtilde L W)) (hWp_ne_Wm : ℘[L] Wplus ≠ ℘[L] Wminus) (hWp' : ℘'[L] Wplus = c / (2 *
  novikovTravCtilde L W ^ 2 * (℘[L] Wplus - ℘[L] Wminus))) (hWm' : ℘'[L] Wminus = -℘'[L] Wplus) :
  HasDerivAt (novikovTravCoordZ L Wplus Wminus c₀) (1 / novikovTravProfileQ L c W Z) Z := by
  have hZp := weierstrassP_ne_of_add_sub_notMem_lattice L hZ hWp
    (notMem_lattice_of_weierstrassSigma_mem_slitPlane L hσ_ap)
    (notMem_lattice_of_weierstrassSigma_mem_slitPlane L hσ_sp)
  have hZm := weierstrassP_ne_of_add_sub_notMem_lattice L hZ hWm
    (notMem_lattice_of_weierstrassSigma_mem_slitPlane L hσ_am)
    (notMem_lattice_of_weierstrassSigma_mem_slitPlane L hσ_sm)
  have hd := hasDerivAt_novikovTravCoordZ L c₀ hZ hWp hWm hσ_sp hσ_sm hσ_ap hσ_am
  have hq_inv : c / (novikovTravProfileR L W Z ^ 2 + novikovTravCtilde L W) =
      1 / novikovTravProfileQ L c W Z := by
    rw [novikovTravProfileQ_def]; field_simp [hc]
  rwa [novikovTravRecipQ_eq L hW'' hsum hprod hWp_ne_Wm hWp' hWm' hZp hZm, hq_inv] at hd
/-- **Parametric Novikov travelling-wave theorem (Theorem 3.2)**: for any local square root $S$ of
$Q = \mathrm{novikovTravProfileQ}(L, c, W)$ ($S(u)^2 = Q(u)$ near $Z$, $Q(Z) \neq 0$) and parametric
amplitude $U(u) = R(u) / S(u)$ with $R = \mathrm{novikovTravProfileR}(L, W)$, the parametric
$z$-derivatives $U_z(u) = Q(u) U'(u)$ and $U_{zz} = Q(Z) (U_z)'(Z)$ and momentum $M = U(Z) - U_{zz}$
satisfy $U_z(Z) = R'(Z) S(Z) - R(Z) S'(Z)$, $M = S(Z)^3$, $M^2 = Q(Z)^3$, and the Novikov first
integral $M^2 (U(Z)^2 - c)^3 = -\tilde{c}^3$. -/
theorem novikovTrav_parametric_solution (L : PeriodPair) {c W Z : ℂ} {S : ℂ → ℂ} (hZ : Z ∉
  L.lattice) (hW : W ∉ L.lattice) (hW'' : deriv ℘'[L] W ≠ 0) (hc : c ≠ 0) (hc2 : c ^ 2 =
  novikovTravVelocityCSq L W) (h℘'Z : ℘'[L] Z ≠ 0) (hRZ : novikovTravProfileR L W Z ≠ 0) (hQZ :
  novikovTravProfileQ L c W Z ≠ 0) (hS_sq : ∀ᶠ u in 𝓝 Z, S u ^ 2 = novikovTravProfileQ L c W u)
  (hS_diff : ∀ᶠ u in 𝓝 Z, DifferentiableAt ℂ S u) (hS2 : DifferentiableAt ℂ (deriv S) Z) :
  let U : ℂ → ℂ := fun u ↦ novikovTravProfileR L W u / S u
  let Uz : ℂ → ℂ := fun u ↦ novikovTravProfileQ L c W u * deriv U u
  let M : ℂ := U Z - novikovTravProfileQ L c W Z * deriv Uz Z
  Uz Z = deriv (novikovTravProfileR L W) Z * S Z - novikovTravProfileR L W Z * deriv S Z ∧
    M = S Z ^ 3 ∧ M ^ 2 = novikovTravProfileQ L c W Z ^ 3 ∧
    M ^ 2 * (U Z ^ 2 - c) ^ 3 = -novikovTravCtilde L W ^ 3 := by
  intro U Uz M
  set R := novikovTravProfileR L W; set Q := novikovTravProfileQ L c W
  set ctilde := novikovTravCtilde L W
  have hct : ctilde ≠ 0 := by
    dsimp only [ctilde]; rw [novikovTravCtilde_def]
    exact div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hW'')
  have hSZ_sq : S Z ^ 2 = Q Z := hS_sq.self_of_nhds
  have hSZ : S Z ≠ 0 := fun h0 ↦ hQZ (by rw [← hSZ_sq, h0, zero_pow two_ne_zero])
  have hlat_ev : ∀ᶠ u in 𝓝 Z, u ∉ L.lattice := L.isClosed_lattice.isOpen_compl.mem_nhds hZ
  have hS_ne_ev : ∀ᶠ u in 𝓝 Z, S u ≠ 0 := hS_diff.self_of_nhds.continuousAt.eventually_ne hSZ
  have hUz_ev : Uz =ᶠ[𝓝 Z] fun u ↦ deriv R u * S u - R u * deriv S u := by
    filter_upwards [hlat_ev, hS_sq, hS_diff, hS_ne_ev] with u hu hSu_sq hSu_d hSu_ne
    have hdR : HasDerivAt R (deriv R u) u := by
      have h := hasDerivAt_novikovTravProfileR L W hu; exact h.congr_deriv h.deriv.symm
    have hdU : HasDerivAt U ((deriv R u * S u - R u * deriv S u) / S u ^ 2) u :=
      hdR.div hSu_d.hasDerivAt hSu_ne
    change Q u * deriv U u = deriv R u * S u - R u * deriv S u
    rw [hdU.deriv, ← hSu_sq]; field_simp [hSu_ne]
  have hUzZ : Uz Z = deriv R Z * S Z - R Z * deriv S Z := hUz_ev.self_of_nhds
  have hdR_Z : HasDerivAt R (deriv R Z) Z :=
    (hasDerivAt_novikovTravProfileR L W hZ).congr_deriv
      (hasDerivAt_novikovTravProfileR L W hZ).deriv.symm
  have hdR'_Z : HasDerivAt (deriv R) (-2 * ctilde * deriv ℘'[L] Z) Z := by
    have hev : deriv R =ᶠ[𝓝 Z] fun u ↦ -2 * ctilde * ℘'[L] u := by
      filter_upwards [hlat_ev] with u hu using (hasDerivAt_novikovTravProfileR L W hu).deriv
    exact (((L.hasDerivAt_derivWeierstrassP hZ).differentiableAt.hasDerivAt).const_mul
      (-2 * ctilde)).congr_of_eventuallyEq hev
  have hdR''_Z : HasDerivAt (deriv R) (deriv (deriv R) Z) Z := hdR'_Z.congr_deriv hdR'_Z.deriv.symm
  have hdUz : deriv Uz Z = deriv (deriv R) Z * S Z - R Z * deriv (deriv S) Z := by
    have hd1 := hdR''_Z.mul hS_diff.self_of_nhds.hasDerivAt
    have hd2 := hdR_Z.mul hS2.hasDerivAt
    have hd := ((hd1.sub hd2).congr_of_eventuallyEq hUz_ev).deriv
    rw [hd]; ring
  have hdQ_ev : deriv Q =ᶠ[𝓝 Z] fun u ↦ 2 * S u * deriv S u := by
    filter_upwards [hS_sq.eventually_nhds, hS_diff] with u hSu_ev hSu_d
    have hSu_eq : Q =ᶠ[𝓝 u] fun x ↦ S x ^ 2 := hSu_ev.mono fun _ hx ↦ hx.symm
    have hd := ((hSu_d.hasDerivAt.pow 2).congr_of_eventuallyEq hSu_eq).deriv
    rw [hd]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hQ'_Z : deriv Q Z = 2 * S Z * deriv S Z := hdQ_ev.self_of_nhds
  have hQ''_Z : deriv (deriv Q) Z = 2 * deriv S Z ^ 2 + 2 * S Z * deriv (deriv S) Z := by
    have hd := (((hS_diff.self_of_nhds.hasDerivAt.const_mul 2).mul
      hS2.hasDerivAt).congr_of_eventuallyEq hdQ_ev).deriv
    rw [hd]; ring
  have hQR_Z : c * Q Z = R Z ^ 2 + ctilde := by
    dsimp only [Q, R, ctilde]; rw [novikovTravProfileQ_def, mul_div_cancel₀ _ hc]
  have hQR'_ev : deriv Q =ᶠ[𝓝 Z] fun u ↦ 2 * R u * deriv R u / c := by
    filter_upwards [hlat_ev] with u hu
    have hRu := (hasDerivAt_novikovTravProfileR L W hu)
    have hd : HasDerivAt Q (2 * R u * (-2 * ctilde * ℘'[L] u) / c) u := by
      dsimp only [Q]; refine (((hRu.pow 2).add_const ctilde).div_const c).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    rw [hd.deriv, hRu.deriv]
  have hQR'_Z : c * deriv Q Z = 2 * R Z * deriv R Z := by
    rw [hQR'_ev.self_of_nhds, mul_div_cancel₀ _ hc]
  have hQR''_Z : c * deriv (deriv Q) Z = 2 * R Z * deriv (deriv R) Z + 2 * deriv R Z ^ 2 := by
    have hd := ((((hdR_Z.const_mul 2).mul hdR''_Z).div_const c).congr_of_eventuallyEq hQR'_ev).deriv
    rw [hd, mul_div_cancel₀ _ hc]; ring
  have hdR_ne : deriv R Z ≠ 0 := by
    rw [(hasDerivAt_novikovTravProfileR L W hZ).deriv]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hct) h℘'Z
  have hden_ne : R Z ^ 2 + ctilde ≠ 0 := by rw [← hQR_Z]; exact mul_ne_zero hc hQZ
  have hode1_ev : ∀ᶠ u in 𝓝 Z, novikovTravFirstOrderRODE c ctilde (novikovTravConstE L W) R u := by
    filter_upwards [hlat_ev] with u hu
    exact novikovTravProfileR_solves_firstOrderRODE L hu hW hW'' hc2
  have hode2 := novikovTravSecondOrderRODE_of_firstOrderRODE hdR_Z hdR''_Z hode1_ev hdR_ne hden_ne
  have hQRode := (novikovTravQRode_iff_secondOrderRODE hc hRZ hQZ hQR_Z hQR'_Z hQR''_Z).mpr hode2
  have hM_eq : M = S Z ^ 3 := by
    change R Z / S Z - Q Z * deriv Uz Z = S Z ^ 3
    rw [hdUz, ← hSZ_sq]
    rw [hQ''_Z, hQ'_Z, ← hSZ_sq] at hQRode
    field_simp [hRZ, hSZ] at hQRode ⊢; linear_combination -hQRode / 4
  have hM_sq : M ^ 2 = Q Z ^ 3 := by rw [hM_eq, ← hSZ_sq]; ring
  refine ⟨hUzZ, hM_eq, hM_sq, ?_⟩
  rw [hM_sq]; dsimp only [U]
  have hU_sq : (R Z / S Z) ^ 2 = R Z ^ 2 / Q Z := by rw [div_pow, hSZ_sq]
  rw [hU_sq]
  have hQ_sub : Q Z * (R Z ^ 2 / Q Z - c) = -ctilde := by
    field_simp [hQZ]; linear_combination -hQR_Z
  calc Q Z ^ 3 * (R Z ^ 2 / Q Z - c) ^ 3 = (Q Z * (R Z ^ 2 / Q Z - c)) ^ 3 := by ring
    _ = (-ctilde) ^ 3 := by rw [hQ_sub]
    _ = -ctilde ^ 3 := by ring
/-! ### Example 3.3: Parameter Values and Quasi-Periodicity of Novikov Travelling Waves -/
/-- Exact verification of the Example 3.3 parameter values: when $L.g_2 = 4$, $L.g_3 = -1$,
$\wp_L(W) = 1$, and $\wp'_L(W) = -1$ (for $W \notin \Lambda_L$), one has $\wp''_L(W) = 4$,
$\tilde{c} = 1 / 8$, $e = 3 / 4$, $c^2 = 23 / 128$, and the pole values $p_\pm = 1 \pm
\sqrt{2}\,\mathrm{i}$ satisfy $p_+ + p_- = 2\wp_L(W)$, $p_+ p_- = \wp_L(W)^2 + \frac{1}{4\tilde{c}}
= 3$, and $4 p_\pm^3 - g_2 p_\pm - g_3 = -23$. -/
theorem novikovTravExample_params (L : PeriodPair) {W : ℂ} (hW : W ∉ L.lattice) (hg₂ : L.g₂ = 4)
  (hg₃ : L.g₃ = -1) (h℘W : ℘[L] W = 1) (h℘'W : ℘'[L] W = -1) : deriv ℘'[L] W = 4 ∧ novikovTravCtilde
  L W = 1 / 8 ∧ novikovTravConstE L W = 3 / 4 ∧ novikovTravVelocityCSq L W = 23 / 128 ∧
  let pPlus : ℂ := 1 + Real.sqrt 2 * Complex.I
  let pMinus : ℂ := 1 - Real.sqrt 2 * Complex.I
  pPlus + pMinus = 2 * ℘[L] W ∧ pPlus * pMinus = ℘[L] W ^ 2 + 1 / (4 * novikovTravCtilde L W) ∧
  4 * pPlus ^ 3 - L.g₂ * pPlus - L.g₃ = -23 ∧ 4 * pMinus ^ 3 - L.g₂ * pMinus - L.g₃ = -23 := by
  have hW'' : deriv ℘'[L] W = 4 := by rw [L.deriv_derivWeierstrassP hW, h℘W, hg₂]; norm_num
  have hct : novikovTravCtilde L W = 1 / 8 := by rw [novikovTravCtilde_def, hW'']; norm_num
  have he : novikovTravConstE L W = 3 / 4 := by rw [novikovTravConstE_def, hct, h℘W]; norm_num
  have hc2 : novikovTravVelocityCSq L W = 23 / 128 := by
    rw [novikovTravVelocityCSq_def, hct, h℘W, hW'', h℘'W]; norm_num
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  refine ⟨hW'', hct, he, hc2, ?_⟩; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h℘W]; ring
  · rw [h℘W, hct]; linear_combination -Complex.I ^ 2 * hsq2 - 2 * Complex.I_sq
  · rw [hg₂, hg₃]; linear_combination
      12 * Complex.I ^ 2 * hsq2 + 4 * (Real.sqrt 2 : ℂ) * Complex.I ^ 3 * hsq2 +
        (24 + 8 * (Real.sqrt 2 : ℂ) * Complex.I) * Complex.I_sq
  · rw [hg₂, hg₃]; linear_combination
      12 * Complex.I ^ 2 * hsq2 - 4 * (Real.sqrt 2 : ℂ) * Complex.I ^ 3 * hsq2 +
        (24 - 8 * (Real.sqrt 2 : ℂ) * Complex.I) * Complex.I_sq
/-- Periodicity of `novikovTravProfileR`, `novikovTravProfileQ`, and `novikovTravProfileUSq` under
every lattice period $l \in \Lambda_L$. -/
theorem novikovTravProfiles_add_coe (L : PeriodPair) (c W Z : ℂ) (l : L.lattice) :
  novikovTravProfileR L W (Z + l) = novikovTravProfileR L W Z ∧
    novikovTravProfileQ L c W (Z + l) = novikovTravProfileQ L c W Z ∧
    novikovTravProfileUSq L c W (Z + l) = novikovTravProfileUSq L c W Z :=
  ⟨by simp [novikovTravProfileR_def], by simp [novikovTravProfileQ_def],
    by simp [novikovTravProfileUSq_def]⟩
private lemma novikovTravExpTwoZ_add_of_sigma (L : PeriodPair) (Wplus Wminus c₀ Z ω η : ℂ)
  (hσ : ∀ u : ℂ, L.weierstrassSigma (u + ω) = -Complex.exp (η * (u + ω / 2)) * L.weierstrassSigma u)
  : novikovTravExpTwoZ L Wplus Wminus c₀ (Z + ω) = Complex.exp (2 * (ω * (L.weierstrassZeta Wplus +
    L.weierstrassZeta Wminus) - (Wplus + Wminus) * η)) * novikovTravExpTwoZ L Wplus Wminus c₀ Z :=
  by
  rw [novikovTravExpTwoZ_def, novikovTravExpTwoZ_def,
    show Z + ω - Wplus = (Z - Wplus) + ω by ring, hσ (Z - Wplus),
    show Z + ω - Wminus = (Z - Wminus) + ω by ring, hσ (Z - Wminus),
    show Z + ω + Wplus = (Z + Wplus) + ω by ring, hσ (Z + Wplus),
    show Z + ω + Wminus = (Z + Wminus) + ω by ring, hσ (Z + Wminus)]
  have hnum : (-Complex.exp (η * (Z - Wplus + ω / 2)) * L.weierstrassSigma (Z - Wplus)) *
    (-Complex.exp (η * (Z - Wminus + ω / 2)) * L.weierstrassSigma (Z - Wminus)) = (Complex.exp
    (η * (Z - Wplus + ω / 2)) * Complex.exp (η * (Z - Wminus + ω / 2))) *
    (L.weierstrassSigma (Z - Wplus) * L.weierstrassSigma (Z - Wminus)) := by ring
  have hden : (-Complex.exp (η * (Z + Wplus + ω / 2)) * L.weierstrassSigma (Z + Wplus)) *
    (-Complex.exp (η * (Z + Wminus + ω / 2)) * L.weierstrassSigma (Z + Wminus)) = (Complex.exp
    (η * (Z + Wplus + ω / 2)) * Complex.exp (η * (Z + Wminus + ω / 2))) *
    (L.weierstrassSigma (Z + Wplus) * L.weierstrassSigma (Z + Wminus)) := by ring
  rw [hnum, hden, mul_div_mul_comm]
  have hexp : (Complex.exp (η * (Z - Wplus + ω / 2)) * Complex.exp (η * (Z - Wminus + ω / 2))) /
    (Complex.exp (η * (Z + Wplus + ω / 2)) * Complex.exp (η * (Z + Wminus + ω / 2))) * Complex.exp
    (2 * (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) * (Z + ω) + 2 * c₀) = Complex.exp (2 *
    (ω * (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) - (Wplus + Wminus) * η)) * Complex.exp
    (2 * (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) * Z + 2 * c₀) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_add, ←
      Complex.exp_add]; congr 1; ring
  linear_combination ((L.weierstrassSigma (Z - Wplus) * L.weierstrassSigma (Z - Wminus)) /
    (L.weierstrassSigma (Z + Wplus) * L.weierstrassSigma (Z + Wminus))) * hexp
/-- Quasi-periodicity of `novikovTravExpTwoZ` under translation by the first period $L.\omega_1$:
$\exp(2 z(Z + L.\omega_1)) = \exp\Big(2\big(L.\omega_1(\zeta_L(W_+) + \zeta_L(W_-)) - (W_+ +
W_-)\eta_L(L.\omega_1)\big)\Big)\exp(2 z(Z))$. -/
theorem novikovTravExpTwoZ_add_period₁ (L : PeriodPair) (Wplus Wminus c₀ Z : ℂ) : novikovTravExpTwoZ
  L Wplus Wminus c₀ (Z + L.ω₁) = Complex.exp (2 * (L.ω₁ * (L.weierstrassZeta Wplus +
  L.weierstrassZeta Wminus) - (Wplus + Wminus) * L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩)) *
  novikovTravExpTwoZ L Wplus Wminus c₀ Z :=
  novikovTravExpTwoZ_add_of_sigma L Wplus Wminus c₀ Z L.ω₁ _ L.weierstrassSigma_add_period₁
/-- Quasi-periodicity of `novikovTravExpTwoZ` under translation by the diagonal period
$L.\omega_1 + L.\omega_2$. -/
theorem novikovTravExpTwoZ_add_diag_period (L : PeriodPair) (Wplus Wminus c₀ Z : ℂ) :
  novikovTravExpTwoZ L Wplus Wminus c₀ (Z + (L.ω₁ + L.ω₂)) = Complex.exp (2 * ((L.ω₁ + L.ω₂) *
    (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) - (Wplus + Wminus) * (L.quasiPeriod ⟨L.ω₁,
    L.ω₁_mem_lattice⟩ + L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩))) * novikovTravExpTwoZ L Wplus
    Wminus c₀ Z :=
  novikovTravExpTwoZ_add_of_sigma L Wplus Wminus c₀ Z (L.ω₁ + L.ω₂) _
    (weierstrassSigma_add_diag_period L)
/-- Equivalence between the Novikov period shift of $z(Z)$ in period notation $L.\omega_1$ and
half-period notation $\omega_1 = L.\mathrm{halfPeriod}_1 = L.\omega_1 / 2$. -/
theorem novikovTravCoordZ_period_shift (L : PeriodPair) (Wplus Wminus : ℂ) : L.ω₁ *
  (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) - (Wplus + Wminus) * L.quasiPeriod ⟨L.ω₁,
  L.ω₁_mem_lattice⟩ = 2 * (L.halfPeriod₁ * (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) -
  (Wplus + Wminus) * L.weierstrassZeta L.halfPeriod₁) := by
  rw [L.quasiPeriod_eq_two_mul_weierstrassZeta ⟨L.ω₁, L.ω₁_mem_lattice⟩, L.halfPeriod₁_def]
  dsimp only; ring
/-! ### Remark 3.4: Connection Between Degasperis–Procesi and Novikov Travelling Waves -/
/-- Reduced Kaup–Kupershmidt field $V(Z)$ arising from the Degasperis–Procesi travelling-wave
reduction: $V(Z) = -\frac{3}{4}\wp_L(Z + W_2) - \frac{3}{4}\wp_L(Z - W_2) - \frac{3}{2}\wp_L(W_2) +
\frac{3}{4}\alpha^2 \wp'_L(W_2)^2$. -/
def dpTravKKFieldV (L : PeriodPair) (W₂ Z : ℂ) : ℂ := -3 / 4 * ℘[L] (Z + W₂) - 3 / 4 * ℘[L] (Z - W₂)
  - 3 / 2 * ℘[L] W₂ + 3 / 4 * dpTravAlpha L W₂ ^ 2 * ℘'[L] W₂ ^ 2
@[simp, grind =]
theorem dpTravKKFieldV_def (L : PeriodPair) (W₂ Z : ℂ) : dpTravKKFieldV L W₂ Z = -3 / 4 * ℘[L] (Z +
  W₂) - 3 / 4 * ℘[L] (Z - W₂) - 3 / 2 * ℘[L] W₂ + 3 / 4 * dpTravAlpha L W₂ ^ 2 * ℘'[L] W₂ ^ 2 := rfl
/-- Positive-branch reduced modified Sawada–Kotera / Kaup–Kupershmidt variable $v_+(Z) =
\mathrm{mchTravVtilde}(L, W_+, Z) + \mathrm{mchTravVtilde}(L, W_-, Z)$. -/
def novikovTravModifiedVPlus (L : PeriodPair) (Wplus Wminus Z : ℂ) : ℂ := mchTravVtilde L Wplus Z +
  mchTravVtilde L Wminus Z
@[simp, grind =]
theorem novikovTravModifiedVPlus_def (L : PeriodPair) (Wplus Wminus Z : ℂ) :
  novikovTravModifiedVPlus L Wplus Wminus Z = mchTravVtilde L Wplus Z + mchTravVtilde L Wminus Z :=
  rfl
/-- Negative-branch reduced modified Sawada–Kotera / Kaup–Kupershmidt variable $v_-(Z)$, obtained
from $v_+(Z)$ by replacing $(W_+, W_-) \mapsto (-W_+, -W_-)$. -/
def novikovTravModifiedVMinus (L : PeriodPair) (Wplus Wminus Z : ℂ) : ℂ := mchTravVtilde L (-Wplus)
  Z + mchTravVtilde L (-Wminus) Z
@[simp, grind =]
theorem novikovTravModifiedVMinus_def (L : PeriodPair) (Wplus Wminus Z : ℂ) :
  novikovTravModifiedVMinus L Wplus Wminus Z = mchTravVtilde L (-Wplus) Z + mchTravVtilde L
  (-Wminus) Z := rfl
/-- Reduced Sawada–Kotera field $\hat{V}(Z) = -6\wp_L(Z) - 6\wp_L(W)$ associated with the Novikov
travelling-wave reduction. -/
def novikovTravSKFieldVHat (L : PeriodPair) (W Z : ℂ) : ℂ := -6 * ℘[L] Z - 6 * ℘[L] W
@[simp, grind =]
theorem novikovTravSKFieldVHat_def (L : PeriodPair) (W Z : ℂ) : novikovTravSKFieldVHat L W Z = -6 *
  ℘[L] Z - 6 * ℘[L] W := rfl
/-- Positive-branch reduced Kaup–Kupershmidt field $V_+(Z) = -\frac{3}{4}\wp_L(Z + W_+) -
\frac{3}{4}\wp_L(Z + W_-) - \frac{3}{2}\wp_L(W)$ associated with $v_+(Z)$. -/
def novikovTravKKFieldVPlus (L : PeriodPair) (W Wplus Wminus Z : ℂ) : ℂ := -3 / 4 * ℘[L] (Z + Wplus)
  - 3 / 4 * ℘[L] (Z + Wminus) - 3 / 2 * ℘[L] W
@[simp, grind =]
theorem novikovTravKKFieldVPlus_def (L : PeriodPair) (W Wplus Wminus Z : ℂ) :
  novikovTravKKFieldVPlus L W Wplus Wminus Z = -3 / 4 * ℘[L] (Z + Wplus) - 3 / 4 * ℘[L] (Z + Wminus)
  - 3 / 2 * ℘[L] W := rfl
/-- Negative-branch reduced Kaup–Kupershmidt field $V_-(Z) = -\frac{3}{4}\wp_L(Z - W_+) -
\frac{3}{4}\wp_L(Z - W_-) - \frac{3}{2}\wp_L(W)$ associated with $v_-(Z)$. -/
def novikovTravKKFieldVMinus (L : PeriodPair) (W Wplus Wminus Z : ℂ) : ℂ := -3 / 4 * ℘[L] (Z -
  Wplus) - 3 / 4 * ℘[L] (Z - Wminus) - 3 / 2 * ℘[L] W
@[simp, grind =]
theorem novikovTravKKFieldVMinus_def (L : PeriodPair) (W Wplus Wminus Z : ℂ) :
  novikovTravKKFieldVMinus L W Wplus Wminus Z = -3 / 4 * ℘[L] (Z - Wplus) - 3 / 4 * ℘[L] (Z -
  Wminus) - 3 / 2 * ℘[L] W := rfl
/-- Weierstrass $\zeta$-function representation of $v_+(Z)$: $v_+(Z) = 2\zeta_L(Z) - \zeta_L(Z +
W_+) + \zeta_L(W_+) - \zeta_L(Z + W_-) + \zeta_L(W_-)$. -/
theorem novikovTravModifiedVPlus_eq_zeta (L : PeriodPair) {Wplus Wminus Z : ℂ} (hZ : Z ∉ L.lattice)
  (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice) (hadd_p : Z + Wplus ∉ L.lattice) (hsub_p : Z
  - Wplus ∉ L.lattice) (hadd_m : Z + Wminus ∉ L.lattice) (hsub_m : Z - Wminus ∉ L.lattice) :
  novikovTravModifiedVPlus L Wplus Wminus Z = 2 * L.weierstrassZeta Z - L.weierstrassZeta (Z +
  Wplus) + L.weierstrassZeta Wplus - L.weierstrassZeta (Z + Wminus) + L.weierstrassZeta Wminus := by
  rw [novikovTravModifiedVPlus_def, mchTravVtilde_eq_zeta L hZ hWp hadd_p hsub_p,
    mchTravVtilde_eq_zeta L hZ hWm hadd_m hsub_m]; ring
/-- Logarithmic-derivative representation of $v_+(Z)$ in terms of $Q(Z)$: $v_+(Z) =
-\frac{1}{2}\frac{Q'(Z)}{Q(Z)} + \frac{1}{Q(Z)}$. -/
theorem novikovTravModifiedVPlus_eq_logDeriv_Q (L : PeriodPair) {c W Wplus Wminus Z : ℂ} (hZ : Z ∉
  L.lattice) (hc : c ≠ 0) (hW'' : deriv ℘'[L] W ≠ 0) (hsum : ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W)
  (hprod : ℘[L] Wplus * ℘[L] Wminus = ℘[L] W ^ 2 + 1 / (4 * novikovTravCtilde L W)) (hWp_ne_Wm :
  ℘[L] Wplus ≠ ℘[L] Wminus) (hWp' : ℘'[L] Wplus = c / (2 * novikovTravCtilde L W ^ 2 * (℘[L] Wplus -
  ℘[L] Wminus))) (hWm' : ℘'[L] Wminus = -℘'[L] Wplus) (hZp : ℘[L] Z ≠ ℘[L] Wplus) (hZm : ℘[L] Z ≠
  ℘[L] Wminus) : novikovTravModifiedVPlus L Wplus Wminus Z = -1 / 2 * (deriv (novikovTravProfileQ L
  c W) Z / novikovTravProfileQ L c W Z) + 1 / novikovTravProfileQ L c W Z := by
  have hct : novikovTravCtilde L W ≠ 0 := by
    rw [novikovTravCtilde_def]; exact div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hW'')
  have hZp' : ℘[L] Z - ℘[L] Wplus ≠ 0 := sub_ne_zero.mpr hZp
  have hZm' : ℘[L] Z - ℘[L] Wminus ≠ 0 := sub_ne_zero.mpr hZm
  have hQ_fac : ∀ u : ℂ, novikovTravProfileQ L c W u = 4 * novikovTravCtilde L W ^ 2 / c * ((℘[L] u
    - ℘[L] Wplus) * (℘[L] u - ℘[L] Wminus)) := fun u ↦ by
    rw [novikovTravProfileQ_def, novikovTravProfileR_sq_add_ctilde_eq L u hW'' hsum hprod]; ring
  have hdQ : HasDerivAt (novikovTravProfileQ L c W) (4 * novikovTravCtilde L W ^ 2 / c * (℘'[L] Z *
    (℘[L] Z - ℘[L] Wminus) + (℘[L] Z - ℘[L] Wplus) * ℘'[L] Z)) Z := by
    have h℘ := L.hasDerivAt_weierstrassP hZ
    have hprod_d := ((h℘.sub_const (℘[L] Wplus)).mul (h℘.sub_const (℘[L] Wminus))).const_mul (4 *
      novikovTravCtilde L W ^ 2 / c)
    exact hprod_d.congr_of_eventuallyEq (Eventually.of_forall hQ_fac)
  have hrec : 1 / novikovTravProfileQ L c W Z = novikovTravRecipQ L Wplus Wminus Z := by
    rw [novikovTravRecipQ_eq L hW'' hsum hprod hWp_ne_Wm hWp' hWm' hZp hZm, novikovTravProfileQ_def,
      one_div_div]
  rw [hdQ.deriv, hrec, hQ_fac Z, novikovTravRecipQ_def, novikovTravModifiedVPlus_def,
    mchTravVtilde_def, mchTravVtilde_def]; field_simp [hc, hct, hZp', hZm']; ring
/-- Logarithmic-derivative representation of $v_-(Z)$ in terms of $Q(Z)$: $v_-(Z) =
-\frac{1}{2}\frac{Q'(Z)}{Q(Z)} - \frac{1}{Q(Z)}$. -/
theorem novikovTravModifiedVMinus_eq_logDeriv_Q (L : PeriodPair) {c W Wplus Wminus Z : ℂ} (hZ : Z ∉
  L.lattice) (hc : c ≠ 0) (hW'' : deriv ℘'[L] W ≠ 0) (hsum : ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W)
  (hprod : ℘[L] Wplus * ℘[L] Wminus = ℘[L] W ^ 2 + 1 / (4 * novikovTravCtilde L W)) (hWp_ne_Wm :
  ℘[L] Wplus ≠ ℘[L] Wminus) (hWp' : ℘'[L] Wplus = c / (2 * novikovTravCtilde L W ^ 2 * (℘[L] Wplus -
  ℘[L] Wminus))) (hWm' : ℘'[L] Wminus = -℘'[L] Wplus) (hZp : ℘[L] Z ≠ ℘[L] Wplus) (hZm : ℘[L] Z ≠
  ℘[L] Wminus) : novikovTravModifiedVMinus L Wplus Wminus Z = -1 / 2 * (deriv (novikovTravProfileQ L
  c W) Z / novikovTravProfileQ L c W Z) - 1 / novikovTravProfileQ L c W Z := by
  have hv_plus := novikovTravModifiedVPlus_eq_logDeriv_Q L hZ hc hW'' hsum hprod hWp_ne_Wm hWp' hWm'
    hZp hZm
  have hrec : novikovTravRecipQ L Wplus Wminus Z = 1 / novikovTravProfileQ L c W Z := by
    rw [novikovTravRecipQ_eq L hW'' hsum hprod hWp_ne_Wm hWp' hWm' hZp hZm, novikovTravProfileQ_def,
      one_div_div]
  have hdiff : novikovTravModifiedVMinus L Wplus Wminus Z = novikovTravModifiedVPlus L Wplus Wminus
    Z - 2 * novikovTravRecipQ L Wplus Wminus Z := by
    rw [novikovTravModifiedVMinus_def, novikovTravModifiedVPlus_def, novikovTravRecipQ_def,
      mchTravVtilde_def, mchTravVtilde_def, mchTravVtilde_def, mchTravVtilde_def,
      L.weierstrassP_neg, L.weierstrassP_neg, L.derivWeierstrassP_neg, L.derivWeierstrassP_neg]
    ring
  rw [hdiff, hv_plus, hrec]; ring
private lemma mchTravVtilde_mul_Wpm_eq (L : PeriodPair) {c W Wplus Wminus Z : ℂ} (hZ : Z ∉
  L.lattice) (hW : W ∉ L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice) (hadd_p : Z +
  Wplus ∉ L.lattice) (hsub_p : Z - Wplus ∉ L.lattice) (hadd_m : Z + Wminus ∉ L.lattice) (hsub_m : Z
  - Wminus ∉ L.lattice) (hW'' : deriv ℘'[L] W ≠ 0) (hc : c ^ 2 = novikovTravVelocityCSq L W) (hsum :
  ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W) (hprod : ℘[L] Wplus * ℘[L] Wminus = ℘[L] W ^ 2 + 1 / (4 *
  novikovTravCtilde L W)) (hWm' : ℘'[L] Wminus = -℘'[L] Wplus) : 2 * mchTravVtilde L Wplus Z *
  mchTravVtilde L Wminus Z = 2 * ℘[L] Z + 4 * ℘[L] W := by
  have hct : novikovTravCtilde L W ≠ 0 := by
    rw [novikovTravCtilde_def]; exact div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hW'')
  have hZp : ℘[L] Z - ℘[L] Wplus ≠ 0 := weierstrassP_sub_ne_zero L hZ hWp hadd_p hsub_p
  have hZm : ℘[L] Z - ℘[L] Wminus ≠ 0 := weierstrassP_sub_ne_zero L hZ hWm hadd_m hsub_m
  have hodeZ : novikovTravCtilde L W * deriv (novikovTravProfileR L W) Z ^ 2 + 2 *
    (novikovTravProfileR L W Z - novikovTravConstE L W) * (novikovTravProfileR L W Z ^ 2 +
    novikovTravCtilde L W) + c ^ 2 = 0 := novikovTravProfileR_solves_firstOrderRODE L hZ hW hW'' hc
  rw [(hasDerivAt_novikovTravProfileR L W hZ).deriv] at hodeZ
  have hWp_sq := (novikovTrav_derivWeierstrassP_Wpm_sq L hW hWp hWm hW'' hc hsum hprod).1
  have hfac := novikovTravProfileR_sq_add_ctilde_eq L Z hW'' hsum hprod
  have hRe : novikovTravProfileR L W Z - novikovTravConstE L W = -2 * novikovTravCtilde L W * (℘[L]
    Z + 2 * ℘[L] W) := by rw [novikovTravProfileR_def, novikovTravConstE_def]; ring
  rw [hfac, hRe] at hodeZ
  have hWp_sq' : 4 * novikovTravCtilde L W ^ 3 * ℘'[L] Wplus ^ 2 + c ^ 2 = 0 := by
    rw [hWp_sq]; field_simp [hct]; ring
  have hdiff_sq : ℘'[L] Z ^ 2 - ℘'[L] Wplus ^ 2 = 4 * (℘[L] Z + 2 * ℘[L] W) * (℘[L] Z - ℘[L] Wplus)
    * (℘[L] Z - ℘[L] Wminus) := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 3 hct))
    linear_combination hodeZ - hWp_sq'
  rw [mchTravVtilde_def, mchTravVtilde_def, hWm']; field_simp [hZp, hZm]
  linear_combination hdiff_sq
/-- Derivative of $v_+(Z)$: $v_+'(Z) = \wp_L(Z + W_+) + \wp_L(Z + W_-) - 2\wp_L(Z)$. -/
theorem hasDerivAt_novikovTravModifiedVPlus (L : PeriodPair) {Wplus Wminus Z : ℂ} (hZ : Z ∉
  L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice) (hadd_p : Z + Wplus ∉ L.lattice)
  (hsub_p : Z - Wplus ∉ L.lattice) (hadd_m : Z + Wminus ∉ L.lattice) (hsub_m : Z - Wminus ∉
  L.lattice) : HasDerivAt (novikovTravModifiedVPlus L Wplus Wminus) (℘[L] (Z + Wplus) + ℘[L] (Z +
  Wminus) - 2 * ℘[L] Z) Z := by
  refine ((hasDerivAt_mchTravVtilde L hZ hWp hadd_p hsub_p).add (hasDerivAt_mchTravVtilde L hZ hWm
    hadd_m hsub_m)).congr_deriv ?_
  ring
/-- Derivative of $v_-(Z)$: $v_-'(Z) = \wp_L(Z - W_+) + \wp_L(Z - W_-) - 2\wp_L(Z)$. -/
theorem hasDerivAt_novikovTravModifiedVMinus (L : PeriodPair) {Wplus Wminus Z : ℂ} (hZ : Z ∉
  L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice) (hadd_p : Z + Wplus ∉ L.lattice)
  (hsub_p : Z - Wplus ∉ L.lattice) (hadd_m : Z + Wminus ∉ L.lattice) (hsub_m : Z - Wminus ∉
  L.lattice) : HasDerivAt (novikovTravModifiedVMinus L Wplus Wminus) (℘[L] (Z - Wplus) + ℘[L] (Z -
  Wminus) - 2 * ℘[L] Z) Z := by
  have hWp' : -Wplus ∉ L.lattice := by rwa [L.lattice.neg_mem_iff]
  have hWm' : -Wminus ∉ L.lattice := by rwa [L.lattice.neg_mem_iff]
  have hadd_p' : Z + -Wplus ∉ L.lattice := by simpa [sub_eq_add_neg] using hsub_p
  have hsub_p' : Z - -Wplus ∉ L.lattice := by simpa [sub_eq_add_neg] using hadd_p
  have hadd_m' : Z + -Wminus ∉ L.lattice := by simpa [sub_eq_add_neg] using hsub_m
  have hsub_m' : Z - -Wminus ∉ L.lattice := by simpa [sub_eq_add_neg] using hadd_m
  refine ((hasDerivAt_mchTravVtilde L hZ hWp' hadd_p' hsub_p').add (hasDerivAt_mchTravVtilde L hZ
    hWm' hadd_m' hsub_m')).congr_deriv ?_
  rw [← sub_eq_add_neg, ← sub_eq_add_neg]; ring
/-- **Sawada–Kotera Miura identity for $v_+(Z)$**: $\frac{\mathrm{d}v_+}{\mathrm{d}Z} - v_+(Z)^2 =
-6\wp_L(Z) - 6\wp_L(W) = \hat{V}(Z)$. -/
theorem novikovTravModifiedVPlus_miura_SK (L : PeriodPair) {c W Wplus Wminus Z : ℂ} (hZ : Z ∉
  L.lattice) (hW : W ∉ L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice) (hadd_p : Z +
  Wplus ∉ L.lattice) (hsub_p : Z - Wplus ∉ L.lattice) (hadd_m : Z + Wminus ∉ L.lattice) (hsub_m : Z
  - Wminus ∉ L.lattice) (hW'' : deriv ℘'[L] W ≠ 0) (hc : c ^ 2 = novikovTravVelocityCSq L W) (hsum :
  ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W) (hprod : ℘[L] Wplus * ℘[L] Wminus = ℘[L] W ^ 2 + 1 / (4 *
  novikovTravCtilde L W)) (hWm' : ℘'[L] Wminus = -℘'[L] Wplus) : deriv (novikovTravModifiedVPlus L
  Wplus Wminus) Z - novikovTravModifiedVPlus L Wplus Wminus Z ^ 2 = novikovTravSKFieldVHat L W Z :=
  by
  have hd := (hasDerivAt_novikovTravModifiedVPlus L hZ hWp hWm hadd_p hsub_p hadd_m hsub_m).deriv
  have h1 := mchTravVtilde_sq_eq L hZ hWp hadd_p hsub_p
  have h2 := mchTravVtilde_sq_eq L hZ hWm hadd_m hsub_m
  have h12 := mchTravVtilde_mul_Wpm_eq L hZ hW hWp hWm hadd_p hsub_p hadd_m hsub_m hW'' hc hsum
    hprod hWm'; rw [hd, novikovTravModifiedVPlus_def, novikovTravSKFieldVHat_def]
  linear_combination -h1 - h2 - h12 - hsum
/-- **Sawada–Kotera Miura identity for $v_-(Z)$**: $\frac{\mathrm{d}v_-}{\mathrm{d}Z} - v_-(Z)^2 =
-6\wp_L(Z) - 6\wp_L(W) = \hat{V}(Z)$. -/
theorem novikovTravModifiedVMinus_miura_SK (L : PeriodPair) {c W Wplus Wminus Z : ℂ} (hZ : Z ∉
  L.lattice) (hW : W ∉ L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice) (hadd_p : Z +
  Wplus ∉ L.lattice) (hsub_p : Z - Wplus ∉ L.lattice) (hadd_m : Z + Wminus ∉ L.lattice) (hsub_m : Z
  - Wminus ∉ L.lattice) (hW'' : deriv ℘'[L] W ≠ 0) (hc : c ^ 2 = novikovTravVelocityCSq L W) (hsum :
  ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W) (hprod : ℘[L] Wplus * ℘[L] Wminus = ℘[L] W ^ 2 + 1 / (4 *
  novikovTravCtilde L W)) (hWm' : ℘'[L] Wminus = -℘'[L] Wplus) : deriv (novikovTravModifiedVMinus L
  Wplus Wminus) Z - novikovTravModifiedVMinus L Wplus Wminus Z ^ 2 = novikovTravSKFieldVHat L W Z :=
  by
  have hWp' : -Wplus ∉ L.lattice := by rwa [L.lattice.neg_mem_iff]
  have hWm_lat : -Wminus ∉ L.lattice := by rwa [L.lattice.neg_mem_iff]
  have hadd_p' : Z + -Wplus ∉ L.lattice := by simpa [sub_eq_add_neg] using hsub_p
  have hsub_p' : Z - -Wplus ∉ L.lattice := by simpa [sub_eq_add_neg] using hadd_p
  have hadd_m' : Z + -Wminus ∉ L.lattice := by simpa [sub_eq_add_neg] using hsub_m
  have hsub_m' : Z - -Wminus ∉ L.lattice := by simpa [sub_eq_add_neg] using hadd_m
  have hsum' : ℘[L] (-Wplus) + ℘[L] (-Wminus) = 2 * ℘[L] W := by
    simpa [L.weierstrassP_neg] using hsum
  have hprod' : ℘[L] (-Wplus) * ℘[L] (-Wminus) = ℘[L] W ^ 2 + 1 / (4 * novikovTravCtilde L W) := by
    simpa [L.weierstrassP_neg] using hprod
  have hWm'' : ℘'[L] (-Wminus) = -℘'[L] (-Wplus) := by simp [L.derivWeierstrassP_neg, hWm']
  exact novikovTravModifiedVPlus_miura_SK L hZ hW hWp' hWm_lat hadd_p' hsub_p' hadd_m' hsub_m' hW''
    hc hsum' hprod' hWm''
/-- **Kaup–Kupershmidt Miura identity for $v_+(Z)$**: $-\frac{1}{2}\frac{\mathrm{d}v_+}{\mathrm{d}Z}
- \frac{1}{4}v_+(Z)^2 = -\frac{3}{4}\wp_L(Z + W_+) - \frac{3}{4}\wp_L(Z + W_-) - \frac{3}{2}\wp_L(W)
= V_+(Z)$. -/
theorem novikovTravModifiedVPlus_miura_KK (L : PeriodPair) {c W Wplus Wminus Z : ℂ} (hZ : Z ∉
  L.lattice) (hW : W ∉ L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice) (hadd_p : Z +
  Wplus ∉ L.lattice) (hsub_p : Z - Wplus ∉ L.lattice) (hadd_m : Z + Wminus ∉ L.lattice) (hsub_m : Z
  - Wminus ∉ L.lattice) (hW'' : deriv ℘'[L] W ≠ 0) (hc : c ^ 2 = novikovTravVelocityCSq L W) (hsum :
  ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W) (hprod : ℘[L] Wplus * ℘[L] Wminus = ℘[L] W ^ 2 + 1 / (4 *
  novikovTravCtilde L W)) (hWm' : ℘'[L] Wminus = -℘'[L] Wplus) : -1 / 2 * deriv
  (novikovTravModifiedVPlus L Wplus Wminus) Z - 1 / 4 * novikovTravModifiedVPlus L Wplus Wminus Z ^
  2 = novikovTravKKFieldVPlus L W Wplus Wminus Z := by
  have hsk := novikovTravModifiedVPlus_miura_SK L hZ hW hWp hWm hadd_p hsub_p hadd_m hsub_m hW'' hc
    hsum hprod hWm'
  have hd := (hasDerivAt_novikovTravModifiedVPlus L hZ hWp hWm hadd_p hsub_p hadd_m hsub_m).deriv
  rw [novikovTravSKFieldVHat_def] at hsk; rw [novikovTravKKFieldVPlus_def]
  linear_combination (1 / 4 : ℂ) * hsk - (3 / 4 : ℂ) * hd
/-- **Kaup–Kupershmidt Miura identity for $v_-(Z)$**: $-\frac{1}{2}\frac{\mathrm{d}v_-}{\mathrm{d}Z}
- \frac{1}{4}v_-(Z)^2 = -\frac{3}{4}\wp_L(Z - W_+) - \frac{3}{4}\wp_L(Z - W_-) - \frac{3}{2}\wp_L(W)
= V_-(Z)$. -/
theorem novikovTravModifiedVMinus_miura_KK (L : PeriodPair) {c W Wplus Wminus Z : ℂ} (hZ : Z ∉
  L.lattice) (hW : W ∉ L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice) (hadd_p : Z +
  Wplus ∉ L.lattice) (hsub_p : Z - Wplus ∉ L.lattice) (hadd_m : Z + Wminus ∉ L.lattice) (hsub_m : Z
  - Wminus ∉ L.lattice) (hW'' : deriv ℘'[L] W ≠ 0) (hc : c ^ 2 = novikovTravVelocityCSq L W) (hsum :
  ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W) (hprod : ℘[L] Wplus * ℘[L] Wminus = ℘[L] W ^ 2 + 1 / (4 *
  novikovTravCtilde L W)) (hWm' : ℘'[L] Wminus = -℘'[L] Wplus) : -1 / 2 * deriv
  (novikovTravModifiedVMinus L Wplus Wminus) Z - 1 / 4 * novikovTravModifiedVMinus L Wplus Wminus Z
  ^ 2 = novikovTravKKFieldVMinus L W Wplus Wminus Z := by
  have hsk := novikovTravModifiedVMinus_miura_SK L hZ hW hWp hWm hadd_p hsub_p hadd_m hsub_m hW'' hc
    hsum hprod hWm'
  have hd := (hasDerivAt_novikovTravModifiedVMinus L hZ hWp hWm hadd_p hsub_p hadd_m hsub_m).deriv
  rw [novikovTravSKFieldVHat_def] at hsk; rw [novikovTravKKFieldVMinus_def]
  linear_combination (1 / 4 : ℂ) * hsk - (3 / 4 : ℂ) * hd
/-- **Degasperis–Procesi / Novikov parameter matching identity for $\wp_L(W)$**: when $W, W_\pm,
W_2 \notin \Lambda_L$, $\wp'_L(W_2) \neq 0$, and $W_2 = \frac{1}{2}(W_+ - W_-)$, $\wp_L(W_+ -
W_-) = -2\wp_L(W)$ and $\wp_L(W) = \wp_L(W_2) - \frac{1}{2}\alpha^2 \wp'_L(W_2)^2$. -/
theorem dpNovikovTrav_weierstrassP_W_eq (L : PeriodPair) {W Wplus Wminus W₂ : ℂ} (_hW : W ∉
  L.lattice) (hWp : Wplus ∉ L.lattice) (hWm : Wminus ∉ L.lattice) (hW₂ : W₂ ∉ L.lattice) (hW₂' :
  ℘'[L] W₂ ≠ 0) (hW₂_eq : W₂ = 1 / 2 * (Wplus - Wminus)) (hWp_ne_Wm : ℘[L] Wplus ≠ ℘[L] Wminus)
  (hsum : ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W) (hWm' : ℘'[L] Wminus = -℘'[L] Wplus) : ℘[L]
  (Wplus - Wminus) = -2 * ℘[L] W ∧ ℘[L] W = ℘[L] W₂ - 1 / 2 * dpTravAlpha L W₂ ^ 2 * ℘'[L] W₂ ^
  2 := by
  have hWm_neg : -Wminus ∉ L.lattice := by rwa [L.lattice.neg_mem_iff]
  have hne_neg : ℘[L] Wplus ≠ ℘[L] (-Wminus) := by rwa [L.weierstrassP_neg]
  have hadd := L.weierstrassP_add hWp hWm_neg hne_neg
  rw [← sub_eq_add_neg, L.weierstrassP_neg, L.derivWeierstrassP_neg, hWm', neg_neg, sub_self,
    zero_div, zero_pow two_ne_zero, zero_div, zero_sub] at hadd
  have hdiff_W : ℘[L] (Wplus - Wminus) = -2 * ℘[L] W := by linear_combination hadd - hsum
  refine ⟨hdiff_W, ?_⟩
  have hdup := weierstrassP_two_mul L hW₂ hW₂'
  have h2W₂ : 2 * W₂ = Wplus - Wminus := by rw [hW₂_eq]; ring
  rw [h2W₂, hdiff_W] at hdup; rw [dpTravAlpha_def]
  field_simp [hW₂'] at hdup ⊢; linear_combination -hdup
/-- **Expansion of $\tilde{c}^{-1}$ in terms of $W_2$ and $\alpha$**: for $W, W_2 \notin
\Lambda_L$ with $\wp''_L(W) \neq 0$ and $\wp'_L(W_2) \neq 0$, $\tilde{c}^{-1} =
2\wp''_L(W_2) - 12\alpha^2 \wp_L(W_2)\wp'_L(W_2)^2 + 3\alpha^4 \wp'_L(W_2)^4$. -/
theorem dpNovikovTrav_ctilde_inv_eq (L : PeriodPair) {W W₂ : ℂ} (hW : W ∉ L.lattice) (hW₂ : W₂ ∉
  L.lattice) (hW'' : deriv ℘'[L] W ≠ 0) (hW₂' : ℘'[L] W₂ ≠ 0) (hPW : ℘[L] W = ℘[L] W₂ - 1 / 2 *
  dpTravAlpha L W₂ ^ 2 * ℘'[L] W₂ ^ 2) : (novikovTravCtilde L W)⁻¹ = 2 * deriv ℘'[L] W₂ - 12 *
  dpTravAlpha L W₂ ^ 2 * ℘[L] W₂ * ℘'[L] W₂ ^ 2 + 3 * dpTravAlpha L W₂ ^ 4 * ℘'[L] W₂ ^ 4 := by
  have hct_inv : (novikovTravCtilde L W)⁻¹ = 2 * deriv ℘'[L] W := by
    apply inv_eq_of_mul_eq_one_right
    rw [novikovTravCtilde_def]; field_simp [hW'']
  have hW_rel : ℘[L] W = ℘[L] W₂ - deriv ℘'[L] W₂ ^ 2 / (8 * ℘'[L] W₂ ^ 2) := by
    rw [hPW, dpTravAlpha_def]; field_simp [hW₂']; ring
  have hg₂ : L.g₂ = 12 * ℘[L] W₂ ^ 2 - 2 * deriv ℘'[L] W₂ := by
    linear_combination 2 * L.deriv_derivWeierstrassP hW₂
  rw [hct_inv, L.deriv_derivWeierstrassP hW, hW_rel, hg₂, dpTravAlpha_def]
  field_simp [hW₂']; ring
/-- **Expansion of $d^{-1}$ in terms of $W_1, W_2$, and $\alpha$**: for $W_1, W_2 \notin
\Lambda_L$ with $\wp'_L(W_1) \neq 0$, $\wp'_L(W_2) \neq 0$, and $\wp''_L(W_2) \neq 0$,
$d^{-1} = -\alpha^4 \wp'_L(W_2)^2 \wp'_L(W_1)^2 = -\alpha^4 \wp'_L(W_2)^2\Big(\wp'_L(W_2)^2 +
4\big(\wp_L(W_1)^3 - \wp_L(W_2)^3\big) - g_2\big(\wp_L(W_1) - \wp_L(W_2)\big)\Big)$. -/
theorem dpNovikovTrav_velocityD_inv_eq (L : PeriodPair) {W₁ W₂ : ℂ} (hW₁ : W₁ ∉ L.lattice) (hW₂ : W₂
  ∉ L.lattice) (hW₁' : ℘'[L] W₁ ≠ 0) (hW₂' : ℘'[L] W₂ ≠ 0) (hW₂'' : deriv ℘'[L] W₂ ≠ 0) :
  (dpTravVelocityD L W₁ W₂)⁻¹ = -dpTravAlpha L W₂ ^ 4 * ℘'[L] W₂ ^ 2 * ℘'[L] W₁ ^ 2 ∧
  (dpTravVelocityD L W₁ W₂)⁻¹ = -dpTravAlpha L W₂ ^ 4 * ℘'[L] W₂ ^ 2 * (℘'[L] W₂ ^ 2 + 4 * (℘[L] W₁
  ^ 3 - ℘[L] W₂ ^ 3) - L.g₂ * (℘[L] W₁ - ℘[L] W₂)) := by
  have h1 : (dpTravVelocityD L W₁ W₂)⁻¹ = -dpTravAlpha L W₂ ^ 4 * ℘'[L] W₂ ^ 2 * ℘'[L] W₁ ^ 2 := by
    rw [dpTravVelocityD_def, dpTravAlpha_def, inv_div]; field_simp [hW₁', hW₂', hW₂'']; ring
  refine ⟨h1, ?_⟩
  rw [h1]; have hsq1 := L.derivWeierstrassP_sq W₁ hW₁; have hsq2 := L.derivWeierstrassP_sq W₂ hW₂
  linear_combination -dpTravAlpha L W₂ ^ 4 * ℘'[L] W₂ ^ 2 * (hsq1 - hsq2)
/-- **Equality of the Degasperis–Procesi and Novikov reciprocally transformed wave velocities**:
for $W, W_1, W_2 \notin \Lambda_L$ with $\wp'_L(W_1), \wp'_L(W_2), \wp''_L(W_2), \wp''_L(W) \neq
0$, $d^{-1} = -4\alpha \wp'_L(W_2)^2 - 12\alpha^2 \wp_L(W_2)\wp'_L(W_2)^2 + 3\alpha^4
\wp'_L(W_2)^4 = \tilde{c}^{-1}$ and $V_+\big(Z - \frac{1}{2}(W_+ + W_-)\big) = V(Z)$. -/
theorem dpNovikovTrav_velocityD_inv_eq_ctilde_inv (L : PeriodPair) {W Wplus Wminus W₁ W₂ Z : ℂ} (hW
  : W ∉ L.lattice) (hW₁ : W₁ ∉ L.lattice) (hW₂ : W₂ ∉ L.lattice) (hW₁' : ℘'[L] W₁ ≠ 0) (hW₂' :
  ℘'[L] W₂ ≠ 0) (hW₂'' : deriv ℘'[L] W₂ ≠ 0) (hW'' : deriv ℘'[L] W ≠ 0) (hparam : dpTravParamRel
  L W₁ W₂) (hW₂_eq : W₂ = 1 / 2 * (Wplus - Wminus)) (hPW : ℘[L] W = ℘[L] W₂ - 1 / 2 * dpTravAlpha
  L W₂ ^ 2 * ℘'[L] W₂ ^ 2) : (dpTravVelocityD L W₁ W₂)⁻¹ = -4 * dpTravAlpha L W₂ * ℘'[L] W₂ ^ 2 -
  12 * dpTravAlpha L W₂ ^ 2 * ℘[L] W₂ * ℘'[L] W₂ ^ 2 + 3 * dpTravAlpha L W₂ ^ 4 * ℘'[L] W₂ ^ 4 ∧
  (dpTravVelocityD L W₁ W₂)⁻¹ = (novikovTravCtilde L W)⁻¹ ∧ novikovTravKKFieldVPlus L W Wplus
  Wminus (Z - 1 / 2 * (Wplus + Wminus)) = dpTravKKFieldV L W₂ Z := by
  set α := dpTravAlpha L W₂
  have hα : α ≠ 0 := by
    dsimp only [α]; rw [dpTravAlpha_def]
    exact div_ne_zero (neg_ne_zero.mpr hW₂'') (mul_ne_zero two_ne_zero (pow_ne_zero 2 hW₂'))
  have hp : α = (℘[L] W₁ - ℘[L] W₂)⁻¹ := hparam
  have hW₁_eq : ℘[L] W₁ = ℘[L] W₂ + α⁻¹ := by
    have hinv := congrArg Inv.inv hp; rw [inv_inv] at hinv; linear_combination -hinv
  have hW₂''_eq : deriv ℘'[L] W₂ = -2 * α * ℘'[L] W₂ ^ 2 := by
    dsimp only [α]; rw [dpTravAlpha_def]; field_simp [hW₂']
  have hg₂_eq : L.g₂ = 12 * ℘[L] W₂ ^ 2 - 2 * deriv ℘'[L] W₂ := by
    linear_combination 2 * L.deriv_derivWeierstrassP hW₂
  have hd_inv := (dpNovikovTrav_velocityD_inv_eq L hW₁ hW₂ hW₁' hW₂' hW₂'').2
  have hd1 : (dpTravVelocityD L W₁ W₂)⁻¹ = -4 * α * ℘'[L] W₂ ^ 2 - 12 * α ^ 2 * ℘[L] W₂ * ℘'[L] W₂ ^
    2 + 3 * α ^ 4 * ℘'[L] W₂ ^ 4 := by rw [hd_inv, hW₁_eq, hg₂_eq, hW₂''_eq]; field_simp [hα]; ring
  have hct_inv := dpNovikovTrav_ctilde_inv_eq L hW hW₂ hW'' hW₂' hPW
  have hd2 : (dpTravVelocityD L W₁ W₂)⁻¹ = (novikovTravCtilde L W)⁻¹ := by
    rw [hd1, hct_inv, hW₂''_eq]; ring
  refine ⟨hd1, hd2, ?_⟩
  rw [novikovTravKKFieldVPlus_def, dpTravKKFieldV_def, hPW]
  have harg1 : Z - 1 / 2 * (Wplus + Wminus) + Wplus = Z + W₂ := by rw [hW₂_eq]; ring
  have harg2 : Z - 1 / 2 * (Wplus + Wminus) + Wminus = Z - W₂ := by rw [hW₂_eq]; ring
  rw [harg1, harg2]; ring
/-- **Non-vacuity witness for Remark 3.4 (`dpTravParamRel` and the DP/Novikov velocity-matching
theorems)**: on the lemniscatic lattice $L = \mathrm{lemniscatic}$ ($g_3 = 0, g_2 = 4 e_1^2 \neq
0$), choosing $\wp_L(W_+) = \frac{3}{7}e_1$, $\wp_L(W_-) = \frac{5}{7}e_1$, $\wp_L(W) =
\frac{4}{7}e_1$, $W_2 = \frac{1}{2}(W_+ - W_-)$, and $\wp_L(W_1) = \wp_L(W_2) + \alpha^{-1}$
jointly satisfies all hypotheses of `dpNovikovTrav_weierstrassP_W_eq`,
`dpNovikovTrav_ctilde_inv_eq`, `dpNovikovTrav_velocityD_inv_eq`, and
`dpNovikovTrav_velocityD_inv_eq_ctilde_inv`, with $\tilde{c}, \alpha, d \neq 0$. -/
theorem dpNovikovTrav_params_nonvacuous :
    ∃ (L : PeriodPair) (W Wplus Wminus W₁ W₂ : ℂ),
      W ∉ L.lattice ∧ Wplus ∉ L.lattice ∧ Wminus ∉ L.lattice ∧ W₁ ∉ L.lattice ∧ W₂ ∉ L.lattice ∧
      ℘'[L] W₁ ≠ 0 ∧ ℘'[L] W₂ ≠ 0 ∧ deriv ℘'[L] W₂ ≠ 0 ∧ deriv ℘'[L] W ≠ 0 ∧
      dpTravParamRel L W₁ W₂ ∧ W₂ = 1 / 2 * (Wplus - Wminus) ∧ ℘[L] Wplus ≠ ℘[L] Wminus ∧
      ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W ∧ ℘'[L] Wminus = -℘'[L] Wplus ∧
      ℘[L] W = ℘[L] W₂ - 1 / 2 * dpTravAlpha L W₂ ^ 2 * ℘'[L] W₂ ^ 2 ∧
      novikovTravCtilde L W ≠ 0 ∧ dpTravAlpha L W₂ ≠ 0 ∧ dpTravVelocityD L W₁ W₂ ≠ 0 := by
  let L := PeriodPair.lemniscatic
  have he₁ : L.e₁ ≠ 0 := PeriodPair.lemniscatic_e₁_ne_zero
  have hg₂ : L.g₂ = 4 * L.e₁ ^ 2 := PeriodPair.lemniscatic_g₂_eq_four_mul_e₁_sq
  have hg₃ : L.g₃ = 0 := PeriodPair.lemniscatic_g₃
  obtain ⟨Wplus, hWp, h℘Wp⟩ := L.exists_weierstrassP_eq (3 / 7 * L.e₁)
  obtain ⟨Wminus₀, hWm₀, h℘Wm₀⟩ := L.exists_weierstrassP_eq (5 / 7 * L.e₁)
  have hsq_eq : ℘'[L] Wminus₀ ^ 2 = (-℘'[L] Wplus) ^ 2 := by
    rw [neg_sq, L.derivWeierstrassP_sq Wminus₀ hWm₀, L.derivWeierstrassP_sq Wplus hWp,
      h℘Wm₀, h℘Wp, hg₂, hg₃]
    ring
  let Wminus : ℂ := if ℘'[L] Wminus₀ = -℘'[L] Wplus then Wminus₀ else -Wminus₀
  have hWm : Wminus ∉ L.lattice := by
    dsimp only [Wminus]; split_ifs
    · exact hWm₀
    · rwa [L.lattice.neg_mem_iff]
  have h℘Wm : ℘[L] Wminus = 5 / 7 * L.e₁ := by
    dsimp only [Wminus]; split_ifs
    · exact h℘Wm₀
    · rw [L.weierstrassP_neg, h℘Wm₀]
  have hWm' : ℘'[L] Wminus = -℘'[L] Wplus := by
    dsimp only [Wminus]; split_ifs with h
    · exact h
    · rw [L.derivWeierstrassP_neg]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h1 | h2
      · exact False.elim (h h1)
      · rw [h2]; ring
  have hWp_ne_Wm : ℘[L] Wplus ≠ ℘[L] Wminus := by
    rw [h℘Wp, h℘Wm]; intro h
    apply he₁; linear_combination -7 / 2 * h
  let W₂ : ℂ := 1 / 2 * (Wplus - Wminus)
  have h2W₂ : 2 * W₂ = Wplus - Wminus := by dsimp only [W₂]; ring
  have h2W₂_not : 2 * W₂ ∉ L.lattice := by
    intro hmem
    have hmem' : Wplus - Wminus ∈ L.lattice := by rwa [← h2W₂]
    have hadd : Wplus = Wminus + (⟨Wplus - Wminus, hmem'⟩ : L.lattice) := by ring
    apply hWp_ne_Wm
    rw [hadd, L.weierstrassP_add_coe]
  have hW₂ : W₂ ∉ L.lattice := fun hmem ↦ h2W₂_not (by
    rw [show (2 * W₂ : ℂ) = W₂ + W₂ by ring]; exact L.lattice.add_mem hmem hmem)
  have hW₂' : ℘'[L] W₂ ≠ 0 :=
    (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hW₂).not.mpr h2W₂_not
  obtain ⟨W, hW, h℘W⟩ := L.exists_weierstrassP_eq (4 / 7 * L.e₁)
  have hsum : ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] W := by rw [h℘Wp, h℘Wm, h℘W]; ring
  have hW'' : deriv ℘'[L] W ≠ 0 := by
    rw [L.deriv_derivWeierstrassP hW, h℘W, hg₂]
    rw [show 6 * (4 / 7 * L.e₁) ^ 2 - 4 * L.e₁ ^ 2 / 2 = (-2 / 49 : ℂ) * L.e₁ ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 he₁)
  obtain ⟨hdiff_W, hPW⟩ :=
    dpNovikovTrav_weierstrassP_W_eq L hW hWp hWm hW₂ hW₂' rfl hWp_ne_Wm hsum hWm'
  have hW₂'' : deriv ℘'[L] W₂ ≠ 0 := by
    intro h0
    have hα0 : dpTravAlpha L W₂ = 0 := by rw [dpTravAlpha_def, h0, neg_zero, zero_div]
    have hP_eq : ℘[L] W = ℘[L] W₂ := by rw [hPW, hα0]; ring
    apply hW''
    rw [L.deriv_derivWeierstrassP hW, hP_eq, ← L.deriv_derivWeierstrassP hW₂, h0]
  have hα : dpTravAlpha L W₂ ≠ 0 := by
    rw [dpTravAlpha_def]
    exact div_ne_zero (neg_ne_zero.mpr hW₂'') (mul_ne_zero two_ne_zero (pow_ne_zero 2 hW₂'))
  obtain ⟨W₁, hW₁, h℘W₁⟩ := L.exists_weierstrassP_eq (℘[L] W₂ + (dpTravAlpha L W₂)⁻¹)
  have hparam : dpTravParamRel L W₁ W₂ := by
    rw [dpTravParamRel_def, h℘W₁, add_sub_cancel_left, inv_inv]
  have hW₁' : ℘'[L] W₁ ≠ 0 := by
    obtain ⟨u, hu⟩ : ∃ u : ℂ, ℘[L] W₂ = u * L.e₁ := ⟨℘[L] W₂ / L.e₁, (div_mul_cancel₀ _ he₁).symm⟩
    obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℂ, ℘[L] W₁ = u₁ * L.e₁ :=
      ⟨℘[L] W₁ / L.e₁, (div_mul_cancel₀ _ he₁).symm⟩
    have hdup := weierstrassP_two_mul L hW₂ hW₂'
    rw [h2W₂, hdiff_W, h℘W] at hdup
    have h2W₂_alg :
        7 * deriv ℘'[L] W₂ ^ 2 - 4 * ℘'[L] W₂ ^ 2 * (14 * ℘[L] W₂ - 8 * L.e₁) = 0 := by
      field_simp [hW₂'] at hdup; linear_combination -hdup
    rw [L.derivWeierstrassP_sq W₂ hW₂, L.deriv_derivWeierstrassP hW₂, hg₂, hg₃, hu] at h2W₂_alg
    have hP_e : (7 * u ^ 4 + 32 * u ^ 3 + 14 * u ^ 2 - 32 * u + 7) * L.e₁ ^ 4 = 0 := by
      linear_combination 1 / 4 * h2W₂_alg
    have hP : 7 * u ^ 4 + 32 * u ^ 3 + 14 * u ^ 2 - 32 * u + 7 = 0 :=
      (mul_eq_zero.mp hP_e).resolve_right (pow_ne_zero 4 he₁)
    have hW₁_alg : deriv ℘'[L] W₂ * (℘[L] W₁ - ℘[L] W₂) = -2 * ℘'[L] W₂ ^ 2 := by
      have h1 : ℘[L] W₁ - ℘[L] W₂ = (dpTravAlpha L W₂)⁻¹ := by rw [h℘W₁, add_sub_cancel_left]
      rw [h1, dpTravAlpha_def, inv_div]; field_simp [hW₂', hW₂'']
    rw [L.deriv_derivWeierstrassP hW₂, L.derivWeierstrassP_sq W₂ hW₂, hg₂, hg₃, hu, hu₁] at hW₁_alg
    have hQ_e : (u * (3 - u ^ 2) - (3 * u ^ 2 - 1) * u₁) * L.e₁ ^ 3 = 0 := by
      linear_combination -1 / 2 * hW₁_alg
    have hQ : u * (3 - u ^ 2) - (3 * u ^ 2 - 1) * u₁ = 0 :=
      (mul_eq_zero.mp hQ_e).resolve_right (pow_ne_zero 3 he₁)
    intro h0
    rcases (L.derivWeierstrassP_eq_zero_iff_weierstrassP_eq hW₁).mp h0 with h1 | h2 | h3
    · have hu₁_eq : u₁ = 1 := by
        have h' : u₁ * L.e₁ = 1 * L.e₁ := by rw [← hu₁, h1, one_mul]
        exact (mul_right_cancel₀ he₁ h')
      rw [hu₁_eq] at hQ
      have hC : (224 : ℂ) = 0 := by
        linear_combination (-u ^ 2 - 4 * u + 13) * hP +
          (-7 * u ^ 3 - 39 * u ^ 2 + 45 * u + 133) * hQ
      norm_num at hC
    · have hu₁_eq : u₁ = -1 := by
        have h' : u₁ * L.e₁ = -1 * L.e₁ := by rw [← hu₁, h2, PeriodPair.lemniscatic_e₂]; ring
        exact (mul_right_cancel₀ he₁ h')
      rw [hu₁_eq] at hQ
      have hC : (224 : ℂ) = 0 := by
        linear_combination (-617 * u ^ 2 + 1684 * u + 2309) * hP +
          (-4319 * u ^ 3 - 20913 * u ^ 2 - 14283 * u + 15939) * hQ
      norm_num at hC
    · have hu₁_eq : u₁ = 0 := by
        have h' : u₁ * L.e₁ = 0 * L.e₁ := by rw [← hu₁, h3, PeriodPair.lemniscatic_e₃, zero_mul]
        exact (mul_right_cancel₀ he₁ h')
      rw [hu₁_eq] at hQ
      have hC : (112 : ℂ) = 0 := by
        linear_combination (11 * u ^ 2 - 28 * u + 16) * hP +
          (77 * u ^ 3 + 156 * u ^ 2 - 399 * u + 236) * hQ
      norm_num at hC
  have hct : novikovTravCtilde L W ≠ 0 := by
    rw [novikovTravCtilde_def]; exact div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hW'')
  have hd : dpTravVelocityD L W₁ W₂ ≠ 0 := by
    rw [dpTravVelocityD_def]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hW₂'))
      (mul_ne_zero (pow_ne_zero 2 hW₁') (pow_ne_zero 4 hW₂''))
  exact ⟨L, W, Wplus, Wminus, W₁, W₂, hW, hWp, hWm, hW₁, hW₂, hW₁', hW₂', hW₂'', hW'',
    hparam, rfl, hWp_ne_Wm, hsum, hWm', hPW, hct, hα, hd⟩
end Papers.arxiv_2205_14767
end
