module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v1),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.WeierstrassHalfPeriod
public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import Papers.arxiv_2201_00265.ReciprocalTransform

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Section 2 (Examples 2.2 and 2.4): Camassa–Holm and $b = -1$ Travelling Waves

This module formalizes Examples 2.2 and 2.4 of Section 2 (lines 572–608 and 683–707) of
Lucy E. Barnes and Andrew N. W. Hone, *"Similarity reductions of peakon equations: the $b$-family"*
(`arXiv:2201.00265v1`), together with shared Weierstrass $\wp$, $\zeta$, and $\sigma$ identities
reused by the Degasperis–Procesi formalization in
`Papers.arxiv_2201_00265.DegasperisProcesiTravelling`.

## Main declarations

* Shared Weierstrass $\wp$, $\zeta$, $\sigma$, and analytic continuation helpers:
  `weierstrassP_ne_of_add_sub_notMem_lattice`, `weierstrassZeta_sub_add_weierstrassZeta_add`,
  `chWavefunction_prod_of_ne_zero`, `hasDerivAt_chWavefunctionPos`,
  `hasDerivAt_chWavefunctionNeg`, `chWavefunction_wronskian_of_ne_zero`,
  `eq_zero_of_continuousOn_of_countable_sdiff`.
* Example 2.2 — Camassa–Holm ($b = 2$):
  `chWeierstrassP`, `chParamC`, `chParamD`, `chParamE`, `chLamePotential`,
  `chWavefunctionPos`, `chWavefunctionNeg`, `chParamZ`, `hasDerivAt_chWeierstrassP`,
  `deriv_chWeierstrassP_sq_eq`, `chLamePotential_eq_inv_d_mul_sub`,
  `chWavefunctionPos_mul_chWavefunctionNeg`, `chWavefunction_wronskian`,
  `chWavefunctionPos_lame_eq`, `chWavefunctionNeg_lame_eq`, `cexp_chParamZ`,
  `hasDerivAt_chParamZ`, `deriv_chParamZ_eq_inv`, and the joint lemniscatic non-vacuity witness
  `chWeierstrassP_lemniscatic_witness`.
* Example 2.4 — Genus-zero conic and $b = -1$ solutions:
  `bm1ConicPolynomial`, `bm1ConicDiscriminant`, `bm1ConicDiscriminant_eq_zero_iff`,
  `bm1ConicDiscriminant_neg_iff`, `bm1ConicDiscriminant_pos_iff`, `bm1Conic_bounded_of_neg`,
  `bm1Conic_isBounded_of_neg`, `bm1Conic_unbounded_of_pos`, `bm1Conic_not_isBounded_of_pos`,
  `bm1PeriodicP`, `bm1ParamE`, `bm1ParamD`, `bm1ParamC`, `bm1ParamZ`, `bm1Potential`,
  `bm1PeriodicP_pos`, `bm1PeriodicP_nonneg`, `hasDerivAt_bm1PeriodicP`,
  `deriv_bm1PeriodicP_sq_eq`, `bm1ConicPolynomial_bm1PeriodicP_eq_zero`, `hasDerivAt_bm1ParamZ`,
  `ermakovPotential_bm1PeriodicP_eq`, `bm1Periodic_schrodinger_witness`, `bm1HyperbolicP`,
  `bm1HyperbolicParamE`, `bm1HyperbolicParamD`, `bm1HyperbolicParamC`,
  `hasDerivAt_bm1HyperbolicP`, `deriv_bm1HyperbolicP_sq_eq`,
  `bm1ConicPolynomial_bm1HyperbolicP_eq_zero`, `bm1HyperbolicP_unbounded`, and
  `bm1HyperbolicP_not_isBounded`.

## Source correspondence

* `main.tex` (`arXiv:2201.00265v1`, Section 2):
  - Example 2.2 (lines 572–608, ): `chWeierstrassP`, `chParamC`, `chParamD`,
    `chParamE`, `chLamePotential`, `chWavefunctionPos`, `chWavefunctionNeg`, `chParamZ`,
    `deriv_chWeierstrassP_sq_eq`, `chLamePotential_eq_inv_d_mul_sub`,
    `chWavefunctionPos_mul_chWavefunctionNeg`, `chWavefunction_wronskian`,
    `chWavefunctionPos_lame_eq`, `chWavefunctionNeg_lame_eq`, `cexp_chParamZ`,
    `hasDerivAt_chParamZ`, `deriv_chParamZ_eq_inv`, `chWeierstrassP_lemniscatic_witness`.
  - Example 2.4 (lines 683–707, , ): `bm1ConicPolynomial`,
    `bm1ConicDiscriminant`, `bm1Conic_bounded_of_neg`, `bm1Conic_unbounded_of_pos`,
    `bm1PeriodicP`, `bm1ParamE`, `bm1ParamD`, `bm1ParamC`, `bm1ParamZ`, `bm1Potential`,
    `bm1PeriodicP_pos`, `bm1PeriodicP_nonneg`, `deriv_bm1PeriodicP_sq_eq`,
    `hasDerivAt_bm1ParamZ`, `ermakovPotential_bm1PeriodicP_eq`, `bm1Periodic_schrodinger_witness`,
    `bm1HyperbolicP`, `deriv_bm1HyperbolicP_sq_eq`, `bm1HyperbolicP_unbounded`.

## Formalization Notes

None in Section 2 (Examples 2.2 and 2.4).
-/

public section

noncomputable section

open Complex PeriodPair Set
open scoped Topology

namespace Papers.arxiv_2201_00265

/-! ### Auxiliary Weierstrass $\zeta$ Identities -/

/-- Two points $u, v \notin \Lambda_L$ with $u \pm v \notin \Lambda_L$ have distinct
Weierstrass $\wp$-values: $\wp_L(u) \ne \wp_L(v)$. -/
theorem weierstrassP_ne_of_add_sub_notMem_lattice (L : PeriodPair) {u v : ℂ}
    (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (huv_add : u + v ∉ L.lattice) (huv_sub : u - v ∉ L.lattice) :
    ℘[L] u ≠ ℘[L] v := by
  intro heq
  have hdiff := L.weierstrassP_sub_eq_weierstrassSigma hu hv
  rw [heq, sub_self] at hdiff
  have hσ_add : L.weierstrassSigma (u + v) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff (u + v)).mp huv_add
  have hσ_sub : L.weierstrassSigma (u - v) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff (u - v)).mp huv_sub
  have hσu : L.weierstrassSigma u ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff u).mp hu
  have hσv : L.weierstrassSigma v ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff v).mp hv
  have hden : L.weierstrassSigma u ^ 2 * L.weierstrassSigma v ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hσu) (pow_ne_zero 2 hσv)
  have hnum : -(L.weierstrassSigma (u + v) * L.weierstrassSigma (u - v)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hσ_add hσ_sub)
  exact div_ne_zero hnum hden hdiff.symm

private lemma lattice_notMem_sub_swap {L : PeriodPair} {u v : ℂ} (h : u - v ∉ L.lattice) :
    v - u ∉ L.lattice := by
  intro hmem
  have : u - v ∈ L.lattice := by
    simpa [sub_eq_add_neg, add_comm] using L.lattice.neg_mem hmem
  exact h this

/-- Weierstrass $\zeta$ addition-subtraction identity: for $u, v, u + v, u - v \notin \Lambda_L$,
$\zeta_L(v - u) + \zeta_L(v + u) - 2\zeta_L(v) = \frac{\wp'_L(v)}{\wp_L(v) - \wp_L(u)}$. -/
theorem weierstrassZeta_sub_add_weierstrassZeta_add (L : PeriodPair) {u v : ℂ}
    (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (huv_add : u + v ∉ L.lattice) (huv_sub : u - v ∉ L.lattice) :
    L.weierstrassZeta (v - u) + L.weierstrassZeta (v + u) - 2 * L.weierstrassZeta v =
      ℘'[L] v / (℘[L] v - ℘[L] u) := by
  have h℘_ne : ℘[L] u ≠ ℘[L] v :=
    weierstrassP_ne_of_add_sub_notMem_lattice L hu hv huv_add huv_sub
  have hσu : L.weierstrassSigma u ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff u).mp hu
  have hσv : L.weierstrassSigma v ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff v).mp hv
  let f : ℂ → ℂ := fun w ↦ ℘[L] u - ℘[L] w
  let g : ℂ → ℂ := fun w ↦
    -(L.weierstrassSigma (u + w) * L.weierstrassSigma (u - w)) /
      (L.weierstrassSigma u ^ 2 * L.weierstrassSigma w ^ 2)
  have hf_deriv : HasDerivAt f (-℘'[L] v) v := by
    simpa [f] using (hasDerivAt_const v (℘[L] u)).fun_sub (L.hasDerivAt_weierstrassP hv)
  have h1 : HasDerivAt (fun w ↦ L.weierstrassSigma (u + w))
      (L.weierstrassZeta (u + v) * L.weierstrassSigma (u + v)) v :=
    ((L.hasDerivAt_weierstrassSigma_of_notMem_lattice huv_add).comp v
      ((hasDerivAt_id' v).const_add u)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun w ↦ L.weierstrassSigma (u - w))
      (-(L.weierstrassZeta (u - v) * L.weierstrassSigma (u - v))) v :=
    ((L.hasDerivAt_weierstrassSigma_of_notMem_lattice huv_sub).comp v
      ((hasDerivAt_const v u).fun_sub (hasDerivAt_id' v))).congr_deriv (by ring)
  have hnum : HasDerivAt (fun w ↦ -(L.weierstrassSigma (u + w) * L.weierstrassSigma (u - w)))
      (-(L.weierstrassZeta (u + v) * L.weierstrassSigma (u + v) * L.weierstrassSigma (u - v) +
        L.weierstrassSigma (u + v) *
          (-(L.weierstrassZeta (u - v) * L.weierstrassSigma (u - v))))) v :=
    (h1.fun_mul h2).neg
  have hden_v : L.weierstrassSigma u ^ 2 * L.weierstrassSigma v ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hσu) (pow_ne_zero 2 hσv)
  have hden : HasDerivAt (fun w ↦ L.weierstrassSigma u ^ 2 * L.weierstrassSigma w ^ 2)
      (L.weierstrassSigma u ^ 2 *
        (2 * L.weierstrassSigma v * (L.weierstrassZeta v * L.weierstrassSigma v))) v :=
    (((L.hasDerivAt_weierstrassSigma_of_notMem_lattice hv).pow 2).const_mul
      (L.weierstrassSigma u ^ 2)).congr_deriv (by ring)
  have hg_deriv := hnum.fun_div hden hden_v
  have hev : f =ᶠ[𝓝 v] g := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hv] with w hw
    exact L.weierstrassP_sub_eq_weierstrassSigma hu hw
  have hderiv_eq : -℘'[L] v = deriv g v := by
    rw [← hf_deriv.deriv, hev.deriv_eq]
  rw [hg_deriv.deriv] at hderiv_eq
  have hgv : g v = ℘[L] u - ℘[L] v :=
    (L.weierstrassP_sub_eq_weierstrassSigma hu hv).symm
  have halg :
      (-(L.weierstrassZeta (u + v) * L.weierstrassSigma (u + v) * L.weierstrassSigma (u - v) +
        L.weierstrassSigma (u + v) *
          (-(L.weierstrassZeta (u - v) * L.weierstrassSigma (u - v)))) *
        (L.weierstrassSigma u ^ 2 * L.weierstrassSigma v ^ 2) -
      -(L.weierstrassSigma (u + v) * L.weierstrassSigma (u - v)) *
        (L.weierstrassSigma u ^ 2 *
          (2 * L.weierstrassSigma v * (L.weierstrassZeta v * L.weierstrassSigma v)))) /
      (L.weierstrassSigma u ^ 2 * L.weierstrassSigma v ^ 2) ^ 2 =
      (L.weierstrassZeta (u + v) - L.weierstrassZeta (u - v) - 2 * L.weierstrassZeta v) *
        g v := by
    dsimp only [g]
    field_simp [hσu, hσv]
    ring
  rw [halg, hgv] at hderiv_eq
  have hζ_neg : L.weierstrassZeta (v - u) = -L.weierstrassZeta (u - v) := by
    rw [show v - u = -(u - v) by ring, L.weierstrassZeta_neg]
  rw [hζ_neg, add_comm v u]
  have hsub_ne : ℘[L] v - ℘[L] u ≠ 0 := sub_ne_zero.mpr h℘_ne.symm
  rw [eq_div_iff hsub_ne]
  linear_combination hderiv_eq

private lemma frobenius_stickelberger_weierstrassZeta (L : PeriodPair) {u v : ℂ}
    (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (huv_add : u + v ∉ L.lattice) (huv_sub : u - v ∉ L.lattice) :
    (L.weierstrassZeta u + L.weierstrassZeta v - L.weierstrassZeta (u + v)) ^ 2 =
      ℘[L] u + ℘[L] v + ℘[L] (u + v) := by
  have hvu_sub : v - u ∉ L.lattice := by
    intro hmem
    have : u - v ∈ L.lattice := by
      simpa [sub_eq_add_neg, add_comm] using L.lattice.neg_mem hmem
    exact huv_sub this
  have h℘_ne : ℘[L] u ≠ ℘[L] v :=
    weierstrassP_ne_of_add_sub_notMem_lattice L hu hv huv_add huv_sub
  have hid1 := weierstrassZeta_sub_add_weierstrassZeta_add L hu hv huv_add huv_sub
  have hid2 := weierstrassZeta_sub_add_weierstrassZeta_add L hv hu
    (by rwa [add_comm]) hvu_sub
  have hζ_neg : L.weierstrassZeta (v - u) = -L.weierstrassZeta (u - v) := by
    rw [show v - u = -(u - v) by ring, L.weierstrassZeta_neg]
  rw [hζ_neg, add_comm v u] at hid1
  have hsum :
      2 * L.weierstrassZeta (u + v) - 2 * L.weierstrassZeta u - 2 * L.weierstrassZeta v =
        (℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v) := by
    calc 2 * L.weierstrassZeta (u + v) - 2 * L.weierstrassZeta u - 2 * L.weierstrassZeta v
        = (L.weierstrassZeta (u - v) + L.weierstrassZeta (u + v) - 2 * L.weierstrassZeta u) +
            (-L.weierstrassZeta (u - v) + L.weierstrassZeta (u + v) - 2 * L.weierstrassZeta v) := by
            ring
      _ = ℘'[L] u / (℘[L] u - ℘[L] v) + ℘'[L] v / (℘[L] v - ℘[L] u) := by
            rw [hid2, hid1]
      _ = (℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v) := by
            have h1 : ℘[L] u - ℘[L] v ≠ 0 := sub_ne_zero.mpr h℘_ne
            have h2 : ℘[L] v - ℘[L] u ≠ 0 := sub_ne_zero.mpr h℘_ne.symm
            field_simp [h1, h2]
            ring
  have hlin : L.weierstrassZeta u + L.weierstrassZeta v - L.weierstrassZeta (u + v) =
      -((℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)) / 2 := by
    linear_combination -hsum / 2
  rw [hlin, L.weierstrassP_add hu hv h℘_ne]
  ring

/-! ### Example 2.2: The Camassa–Holm Equation ($b = 2$) -/

/-- Camassa–Holm ($b = 2$) elliptic travelling wave profile
$P(Z) = \frac{\wp(Z) - \wp(W)}{\wp'(W)}$. -/
def chWeierstrassP (L : PeriodPair) (W Z : ℂ) : ℂ :=
  (℘[L] Z - ℘[L] W) / ℘'[L] W

/-- Definitional formula for `chWeierstrassP`. -/
theorem chWeierstrassP_def (L : PeriodPair) (W Z : ℂ) :
    chWeierstrassP L W Z = (℘[L] Z - ℘[L] W) / ℘'[L] W := by rfl

/-- Simp evaluation lemma for `chWeierstrassP`. -/
@[simp, grind =]
theorem chWeierstrassP_apply (L : PeriodPair) (W Z : ℂ) :
    chWeierstrassP L W Z = (℘[L] Z - ℘[L] W) / ℘'[L] W := by rfl

/-- Camassa–Holm velocity parameter $c = \frac{\wp''(W)}{2 \wp'(W)^2}$ (line 588). -/
def chParamC (L : PeriodPair) (W : ℂ) : ℂ :=
  deriv ℘'[L] W / (2 * ℘'[L] W ^ 2)

/-- Definitional formula for `chParamC`. -/
theorem chParamC_def (L : PeriodPair) (W : ℂ) :
    chParamC L W = deriv ℘'[L] W / (2 * ℘'[L] W ^ 2) := by rfl

/-- Camassa–Holm integration constant $d = -\frac{1}{2 \wp'(W)}$ (line 588). -/
def chParamD (L : PeriodPair) (W : ℂ) : ℂ :=
  -(1 / (2 * ℘'[L] W))

/-- Definitional formula for `chParamD`. -/
theorem chParamD_def (L : PeriodPair) (W : ℂ) :
    chParamD L W = -(1 / (2 * ℘'[L] W)) := by rfl

/-- Camassa–Holm energy parameter $e = 12 \wp(W)$ (line 588). -/
def chParamE (L : PeriodPair) (W : ℂ) : ℂ :=
  12 * ℘[L] W

/-- Definitional formula for `chParamE`. -/
theorem chParamE_def (L : PeriodPair) (W : ℂ) :
    chParamE L W = 12 * ℘[L] W := by rfl

/-- Lamé Schrödinger potential $V(Z) = -2\wp(Z) - \wp(W)$ for Camassa–Holm (line 593). -/
def chLamePotential (L : PeriodPair) (W Z : ℂ) : ℂ :=
  -2 * ℘[L] Z - ℘[L] W

/-- Definitional formula for `chLamePotential`. -/
theorem chLamePotential_def (L : PeriodPair) (W Z : ℂ) :
    chLamePotential L W Z = -2 * ℘[L] Z - ℘[L] W := by rfl

/-- Simp evaluation lemma for `chLamePotential`. -/
@[simp, grind =]
theorem chLamePotential_apply (L : PeriodPair) (W Z : ℂ) :
    chLamePotential L W Z = -2 * ℘[L] Z - ℘[L] W := by rfl

/-- First Lamé wavefunction
$\psi_+(Z) = \frac{1}{\alpha_W} \frac{\sigma(W - Z)}{\sigma(W)\sigma(Z)} e^{\zeta(W) Z}$
with $\alpha_W^2 = \wp'(W)$ (line 598). -/
def chWavefunctionPos (L : PeriodPair) (W αW Z : ℂ) : ℂ :=
  (1 / αW) * (L.weierstrassSigma (W - Z) / (L.weierstrassSigma W * L.weierstrassSigma Z)) *
    cexp (L.weierstrassZeta W * Z)

/-- Definitional formula for `chWavefunctionPos`. -/
theorem chWavefunctionPos_def (L : PeriodPair) (W αW Z : ℂ) :
    chWavefunctionPos L W αW Z =
      (1 / αW) * (L.weierstrassSigma (W - Z) / (L.weierstrassSigma W * L.weierstrassSigma Z)) *
        cexp (L.weierstrassZeta W * Z) := by rfl

/-- Second Lamé wavefunction
$\psi_-(Z) = \frac{1}{\alpha_W} \frac{\sigma(W + Z)}{\sigma(W)\sigma(Z)} e^{-\zeta(W) Z}$
with $\alpha_W^2 = \wp'(W)$ (line 598). -/
def chWavefunctionNeg (L : PeriodPair) (W αW Z : ℂ) : ℂ :=
  (1 / αW) * (L.weierstrassSigma (W + Z) / (L.weierstrassSigma W * L.weierstrassSigma Z)) *
    cexp (-L.weierstrassZeta W * Z)

/-- Definitional formula for `chWavefunctionNeg`. -/
theorem chWavefunctionNeg_def (L : PeriodPair) (W αW Z : ℂ) :
    chWavefunctionNeg L W αW Z =
      (1 / αW) * (L.weierstrassSigma (W + Z) / (L.weierstrassSigma W * L.weierstrassSigma Z)) *
        cexp (-L.weierstrassZeta W * Z) := by rfl

/-- Parametric travelling wave coordinate
$z(Z) = \log\bigl(\frac{\sigma(W - Z)}{\sigma(W + Z)}\bigr) + 2\zeta(W) Z$ for Camassa–Holm
(line 603). -/
def chParamZ (L : PeriodPair) (W Z : ℂ) : ℂ :=
  Complex.log (L.weierstrassSigma (W - Z) / L.weierstrassSigma (W + Z)) +
    2 * L.weierstrassZeta W * Z

/-- Definitional formula for `chParamZ`. -/
theorem chParamZ_def (L : PeriodPair) (W Z : ℂ) :
    chParamZ L W Z =
      Complex.log (L.weierstrassSigma (W - Z) / L.weierstrassSigma (W + Z)) +
        2 * L.weierstrassZeta W * Z := by rfl

/-- Complex derivative of `chWeierstrassP` away from the period lattice:
$\frac{\mathrm{d}}{\mathrm{d}Z}\bigl(\frac{\wp(Z) - \wp(W)}{\wp'(W)}\bigr) =
\frac{\wp'(Z)}{\wp'(W)}$. -/
theorem hasDerivAt_chWeierstrassP (L : PeriodPair) (W : ℂ) {Z : ℂ} (hZ : Z ∉ L.lattice) :
    HasDerivAt (chWeierstrassP L W) (℘'[L] Z / ℘'[L] W) Z := by
  exact ((L.hasDerivAt_weierstrassP hZ).sub_const (℘[L] W)).div_const _

/-- **Camassa–Holm hodograph ODE (Example 2.2, line 575)**: away from the period lattice and when
$\wp'(W) \ne 0$, $P(Z) = \frac{\wp(Z) - \wp(W)}{\wp'(W)}$ satisfies
$(P_Z)^2 = 1 - 2 c d^{-1} P + e P^2 - 2 d^{-1} P^3$. -/
theorem deriv_chWeierstrassP_sq_eq (L : PeriodPair) (W : ℂ) {Z : ℂ}
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice) (hW' : ℘'[L] W ≠ 0) :
    (deriv (chWeierstrassP L W) Z) ^ 2 =
      1 - 2 * chParamC L W * (chParamD L W)⁻¹ * chWeierstrassP L W Z +
        chParamE L W * (chWeierstrassP L W Z) ^ 2 -
        2 * (chParamD L W)⁻¹ * (chWeierstrassP L W Z) ^ 3 := by
  rw [(hasDerivAt_chWeierstrassP L W hZ).deriv, chWeierstrassP_def, chParamC_def, chParamD_def,
    chParamE_def, L.deriv_derivWeierstrassP hW]
  have hZ_sq := L.derivWeierstrassP_sq Z hZ
  have hW_sq := L.derivWeierstrassP_sq W hW
  field_simp [hW']
  linear_combination hZ_sq - hW_sq

/-- **Camassa–Holm potential identity (line 593)**: when $\wp'(W) \ne 0$,
$V(Z) = -2\wp(Z) - \wp(W) = d^{-1} P(Z) - e / 4$. -/
theorem chLamePotential_eq_inv_d_mul_sub
    (L : PeriodPair) (W Z : ℂ) (hW' : ℘'[L] W ≠ 0) :
    chLamePotential L W Z =
      (chParamD L W)⁻¹ * chWeierstrassP L W Z - chParamE L W / 4 := by
  rw [chLamePotential_def, chParamD_def, chWeierstrassP_def, chParamE_def]
  field_simp [hW']
  ring

/-- Product of the Camassa–Holm wavefunctions with arbitrary nonzero normalization $\beta$:
$\psi_+(Z)\,\psi_-(Z) = (\wp_L(Z) - \wp_L(W)) / \beta^2$ for $Z, W \notin \Lambda_L$. -/
theorem chWavefunction_prod_of_ne_zero (L : PeriodPair) (W β Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice) (hβ : β ≠ 0) :
    chWavefunctionPos L W β Z * chWavefunctionNeg L W β Z =
      (℘[L] Z - ℘[L] W) / β ^ 2 := by
  have hσZ : L.weierstrassSigma Z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff Z).mp hZ
  have hσW : L.weierstrassSigma W ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff W).mp hW
  rw [chWavefunctionPos_def, chWavefunctionNeg_def,
    L.weierstrassP_sub_eq_weierstrassSigma hZ hW]
  have hsig : L.weierstrassSigma (W - Z) = -L.weierstrassSigma (Z - W) := by
    rw [show W - Z = -(Z - W) by ring, L.weierstrassSigma_neg]
  rw [hsig, add_comm W Z]
  have hexp : cexp (L.weierstrassZeta W * Z) * cexp (-L.weierstrassZeta W * Z) = 1 := by
    rw [← Complex.exp_add]
    simp
  calc
    (1 / β) * (-L.weierstrassSigma (Z - W) / (L.weierstrassSigma W * L.weierstrassSigma Z)) *
        cexp (L.weierstrassZeta W * Z) *
      ((1 / β) * (L.weierstrassSigma (Z + W) / (L.weierstrassSigma W * L.weierstrassSigma Z)) *
        cexp (-L.weierstrassZeta W * Z))
      = (1 / β ^ 2) *
          (-(L.weierstrassSigma (Z + W) * L.weierstrassSigma (Z - W)) /
            (L.weierstrassSigma Z ^ 2 * L.weierstrassSigma W ^ 2)) *
          (cexp (L.weierstrassZeta W * Z) * cexp (-L.weierstrassZeta W * Z)) := by
          field_simp [hβ, hσW, hσZ]
    _ = (-(L.weierstrassSigma (Z + W) * L.weierstrassSigma (Z - W)) /
          (L.weierstrassSigma Z ^ 2 * L.weierstrassSigma W ^ 2)) / β ^ 2 := by
          rw [hexp, mul_one]
          ring

/-- **Product identity $P = \psi_+ \psi_-$ for Camassa–Holm (line 600)**: for $Z, W \notin
\Lambda_L$ and $\alpha_W^2 = \wp'(W) \ne 0$, $\psi_+(Z)\,\psi_-(Z) = P(Z)$. -/
theorem chWavefunctionPos_mul_chWavefunctionNeg
    (L : PeriodPair) (W αW Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice) (hα : αW ^ 2 = ℘'[L] W) (hW' : ℘'[L] W ≠ 0) :
    chWavefunctionPos L W αW Z * chWavefunctionNeg L W αW Z = chWeierstrassP L W Z := by
  have hα_ne : αW ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hα
    exact hW' hα.symm
  rw [chWavefunction_prod_of_ne_zero L W αW Z hZ hW hα_ne, hα, chWeierstrassP_def]

private lemma hasDerivAt_weierstrassSigma_sub_const_sub_id (L : PeriodPair) (W Z : ℂ)
    (hWmZ : W - Z ∉ L.lattice) :
    HasDerivAt (fun z ↦ L.weierstrassSigma (W - z))
      (-L.weierstrassZeta (W - Z) * L.weierstrassSigma (W - Z)) Z :=
  ((L.hasDerivAt_weierstrassSigma_of_notMem_lattice hWmZ).comp Z
    ((hasDerivAt_const Z W).fun_sub (hasDerivAt_id' Z))).congr_deriv (by ring)

private lemma hasDerivAt_weierstrassSigma_const_add_id (L : PeriodPair) (W Z : ℂ)
    (hWpZ : W + Z ∉ L.lattice) :
    HasDerivAt (fun z ↦ L.weierstrassSigma (W + z))
      (L.weierstrassZeta (W + Z) * L.weierstrassSigma (W + Z)) Z :=
  ((L.hasDerivAt_weierstrassSigma_of_notMem_lattice hWpZ).comp Z
    ((hasDerivAt_id' Z).const_add W)).congr_deriv (by ring)

/-- Complex derivative of `chWavefunctionPos` away from $Z, W, W - Z \in \Lambda_L$:
$\psi_{+, Z}(Z) = (-\zeta_L(W - Z) - \zeta_L(Z) + \zeta_L(W))\,\psi_+(Z)$. -/
theorem hasDerivAt_chWavefunctionPos (L : PeriodPair) (W αW Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice) (hWmZ : W - Z ∉ L.lattice) :
    HasDerivAt (chWavefunctionPos L W αW)
      ((-L.weierstrassZeta (W - Z) - L.weierstrassZeta Z + L.weierstrassZeta W) *
        chWavefunctionPos L W αW Z) Z := by
  have hσZ : L.weierstrassSigma Z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff Z).mp hZ
  have hσW : L.weierstrassSigma W ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff W).mp hW
  have hnum := hasDerivAt_weierstrassSigma_sub_const_sub_id L W Z hWmZ
  have hden : HasDerivAt (fun z ↦ L.weierstrassSigma W * L.weierstrassSigma z)
      (L.weierstrassSigma W * (L.weierstrassZeta Z * L.weierstrassSigma Z)) Z :=
    (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hZ).const_mul _
  have hquot := (hnum.fun_div hden (mul_ne_zero hσW hσZ)).const_mul (1 / αW)
  have hexp : HasDerivAt (fun z ↦ cexp (L.weierstrassZeta W * z))
      (cexp (L.weierstrassZeta W * Z) * L.weierstrassZeta W) Z := by
    simpa using ((hasDerivAt_id' Z).const_mul (L.weierstrassZeta W)).cexp
  refine (hquot.fun_mul hexp).congr_deriv ?_
  dsimp only [chWavefunctionPos]
  field_simp [hσW, hσZ]

/-- Complex derivative of `chWavefunctionNeg` away from $Z, W, W + Z \in \Lambda_L$:
$\psi_{-, Z}(Z) = (\zeta_L(W + Z) - \zeta_L(Z) - \zeta_L(W))\,\psi_-(Z)$. -/
theorem hasDerivAt_chWavefunctionNeg (L : PeriodPair) (W αW Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice) (hWpZ : W + Z ∉ L.lattice) :
    HasDerivAt (chWavefunctionNeg L W αW)
      ((L.weierstrassZeta (W + Z) - L.weierstrassZeta Z - L.weierstrassZeta W) *
        chWavefunctionNeg L W αW Z) Z := by
  have hσZ : L.weierstrassSigma Z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff Z).mp hZ
  have hσW : L.weierstrassSigma W ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff W).mp hW
  have hnum := hasDerivAt_weierstrassSigma_const_add_id L W Z hWpZ
  have hden : HasDerivAt (fun z ↦ L.weierstrassSigma W * L.weierstrassSigma z)
      (L.weierstrassSigma W * (L.weierstrassZeta Z * L.weierstrassSigma Z)) Z :=
    (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hZ).const_mul _
  have hquot := (hnum.fun_div hden (mul_ne_zero hσW hσZ)).const_mul (1 / αW)
  have hexp : HasDerivAt (fun z ↦ cexp (-L.weierstrassZeta W * z))
      (cexp (-L.weierstrassZeta W * Z) * (-L.weierstrassZeta W)) Z := by
    simpa using ((hasDerivAt_id' Z).const_mul (-L.weierstrassZeta W)).cexp
  refine (hquot.fun_mul hexp).congr_deriv ?_
  dsimp only [chWavefunctionNeg]
  field_simp [hσW, hσZ]
  ring

/-- Wronskian of the Camassa–Holm wavefunctions with arbitrary nonzero normalization $\beta$:
$\psi_{+, Z}(Z)\,\psi_-(Z) - \psi_{-, Z}(Z)\,\psi_+(Z) = \wp'_L(W) / \beta^2$. -/
theorem chWavefunction_wronskian_of_ne_zero (L : PeriodPair) (W β Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice)
    (hWmZ : W - Z ∉ L.lattice) (hWpZ : W + Z ∉ L.lattice) (hβ : β ≠ 0) :
    deriv (chWavefunctionPos L W β) Z * chWavefunctionNeg L W β Z -
      deriv (chWavefunctionNeg L W β) Z * chWavefunctionPos L W β Z =
      ℘'[L] W / β ^ 2 := by
  have hZW_add : Z + W ∉ L.lattice := by rwa [add_comm]
  have hZW_sub : Z - W ∉ L.lattice := lattice_notMem_sub_swap hWmZ
  rw [(hasDerivAt_chWavefunctionPos L W β Z hZ hW hWmZ).deriv,
    (hasDerivAt_chWavefunctionNeg L W β Z hZ hW hWpZ).deriv]
  have hfac :
      (-L.weierstrassZeta (W - Z) - L.weierstrassZeta Z + L.weierstrassZeta W) *
          chWavefunctionPos L W β Z * chWavefunctionNeg L W β Z -
        (L.weierstrassZeta (W + Z) - L.weierstrassZeta Z - L.weierstrassZeta W) *
          chWavefunctionNeg L W β Z * chWavefunctionPos L W β Z =
      -(L.weierstrassZeta (W - Z) + L.weierstrassZeta (W + Z) - 2 * L.weierstrassZeta W) *
        (chWavefunctionPos L W β Z * chWavefunctionNeg L W β Z) := by ring
  rw [hfac, chWavefunction_prod_of_ne_zero L W β Z hZ hW hβ,
    weierstrassZeta_sub_add_weierstrassZeta_add L hZ hW hZW_add hZW_sub]
  have h℘_ne : ℘[L] W - ℘[L] Z ≠ 0 :=
    sub_ne_zero.mpr (weierstrassP_ne_of_add_sub_notMem_lattice L hZ hW hZW_add hZW_sub).symm
  have h℘_ne' : ℘[L] Z - ℘[L] W ≠ 0 :=
    sub_ne_zero.mpr (weierstrassP_ne_of_add_sub_notMem_lattice L hZ hW hZW_add hZW_sub)
  field_simp [hβ, h℘_ne, h℘_ne']
  ring

/-- **Unit Wronskian of the Camassa–Holm Lamé wavefunctions (line 596)**: away from the poles
$Z \in \Lambda_L$, $W \in \Lambda_L$, and zeros $W \pm Z \in \Lambda_L$,
$\psi_{+, Z}(Z)\,\psi_-(Z) - \psi_{-, Z}(Z)\,\psi_+(Z) = 1$. -/
theorem chWavefunction_wronskian (L : PeriodPair) (W αW Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice)
    (hWmZ : W - Z ∉ L.lattice) (hWpZ : W + Z ∉ L.lattice)
    (hα : αW ^ 2 = ℘'[L] W) (hW' : ℘'[L] W ≠ 0) :
    deriv (chWavefunctionPos L W αW) Z * chWavefunctionNeg L W αW Z -
      deriv (chWavefunctionNeg L W αW) Z * chWavefunctionPos L W αW Z = 1 := by
  have hα_ne : αW ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hα
    exact hW' hα.symm
  rw [chWavefunction_wronskian_of_ne_zero L W αW Z hZ hW hWmZ hWpZ hα_ne, hα, div_self hW']

/-- Density extension on an open subset of $\mathbb{C}$: a function continuous on an open set
$U \subseteq \mathbb{C}$ that vanishes outside a countable set $S$ vanishes everywhere on $U$. -/
theorem eq_zero_of_continuousOn_of_countable_sdiff {U S : Set ℂ} {F : ℂ → ℂ} {Z : ℂ}
    (hU_open : IsOpen U) (hS_cnt : S.Countable) (hF_cont : ContinuousOn F U)
    (hZ : Z ∈ U) (hzero : ∀ w ∈ U \ S, F w = 0) : F Z = 0 := by
  have hcl : Z ∈ closure (U \ S) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open Z hZ
    let r := min ε δ
    have hr : 0 < r := lt_min hε hδ_pos
    obtain ⟨w, hw_compl, hw_ball⟩ :=
      Metric.mem_closure_iff.mp ((hS_cnt.dense_compl ℂ).closure_eq ▸ Set.mem_univ Z) r hr
    rw [dist_comm] at hw_ball
    refine ⟨w, ⟨hδ_sub (Metric.mem_ball.mpr (lt_of_lt_of_le hw_ball (min_le_right _ _))),
      hw_compl⟩, ?_⟩
    rw [dist_comm]
    exact lt_of_lt_of_le hw_ball (min_le_left _ _)
  have ht1 : Filter.Tendsto F (𝓝[U \ S] Z) (𝓝 (F Z)) :=
    (hF_cont Z hZ).mono_left (nhdsWithin_mono Z Set.sdiff_subset)
  have ht2 : Filter.Tendsto F (𝓝[U \ S] Z) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with w hw using (hzero w hw).symm)
  have : (𝓝[U \ S] Z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique ht1 ht2

private lemma chWavefunctionPos_lame_eq_of_notMem (L : PeriodPair) (W αW Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice)
    (hWmZ : W - Z ∉ L.lattice) (hW2Z : W - 2 * Z ∉ L.lattice) :
    deriv (deriv (chWavefunctionPos L W αW)) Z +
      chLamePotential L W Z * chWavefunctionPos L W αW Z = 0 := by
  let A : ℂ → ℂ := fun z ↦
    -L.weierstrassZeta (W - z) - L.weierstrassZeta z + L.weierstrassZeta W
  have hU_open : IsOpen ({z : ℂ | z ∉ L.lattice} ∩ {z : ℂ | W - z ∉ L.lattice}) :=
    L.isClosed_lattice.isOpen_compl.inter
      (L.isClosed_lattice.isOpen_compl.preimage (continuous_const.sub continuous_id))
  have hev : deriv (chWavefunctionPos L W αW) =ᶠ[𝓝 Z]
      fun z ↦ A z * chWavefunctionPos L W αW z := by
    filter_upwards [hU_open.mem_nhds ⟨hZ, hWmZ⟩] with z hz
    exact (hasDerivAt_chWavefunctionPos L W αW z hz.1 hW hz.2).deriv
  have hA_deriv : HasDerivAt A (-℘[L] (W - Z) + ℘[L] Z) Z := by
    have h1 : HasDerivAt (fun z ↦ L.weierstrassZeta (W - z)) (℘[L] (W - Z)) Z :=
      ((L.hasDerivAt_weierstrassZeta hWmZ).comp Z
        ((hasDerivAt_const Z W).fun_sub (hasDerivAt_id' Z))).congr_deriv (by ring)
    have h2 := L.hasDerivAt_weierstrassZeta hZ
    exact ((h1.neg.fun_sub h2).add_const (L.weierstrassZeta W)).congr_deriv (by ring)
  have hψ_deriv := hasDerivAt_chWavefunctionPos L W αW Z hZ hW hWmZ
  have hψ2 : deriv (deriv (chWavefunctionPos L W αW)) Z =
      ((-℘[L] (W - Z) + ℘[L] Z) + A Z ^ 2) * chWavefunctionPos L W αW Z := by
    rw [hev.deriv_eq, (hA_deriv.fun_mul hψ_deriv).deriv]
    dsimp only [A]
    ring
  have hFS := frobenius_stickelberger_weierstrassZeta L hWmZ hZ
    (by simpa [sub_add_cancel] using hW) (by intro hmem; apply hW2Z; convert hmem using 1; ring)
  rw [sub_add_cancel] at hFS
  have hA_sq :
      A Z ^ 2 = (L.weierstrassZeta (W - Z) + L.weierstrassZeta Z - L.weierstrassZeta W) ^ 2 := by
    dsimp only [A]
    ring
  rw [hψ2, hA_sq, hFS, chLamePotential_def]
  ring

/-- **Lamé Schrödinger equation for $\psi_+$ (Example 2.2, line 595)**: for $Z, W, W - Z \notin
\Lambda_L$, $\psi_{+, ZZ}(Z) + (-2\wp(Z) - \wp(W))\,\psi_+(Z) = 0$. -/
theorem chWavefunctionPos_lame_eq (L : PeriodPair) (W αW Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice) (hWmZ : W - Z ∉ L.lattice) :
    deriv (deriv (chWavefunctionPos L W αW)) Z +
      chLamePotential L W Z * chWavefunctionPos L W αW Z = 0 := by
  let U : Set ℂ := {z : ℂ | z ∉ L.lattice} ∩ {z : ℂ | W - z ∉ L.lattice}
  have hU_open : IsOpen U :=
    L.isClosed_lattice.isOpen_compl.inter
      (L.isClosed_lattice.isOpen_compl.preimage (continuous_const.sub continuous_id))
  let S : Set ℂ := (fun z : ℂ ↦ W - 2 * z) ⁻¹' (L.lattice : Set ℂ)
  have hS_cnt : S.Countable := L.countable_lattice.preimage fun a b hab ↦ by
    have : (2 : ℂ) * a = 2 * b := by linear_combination -hab
    exact mul_left_cancel₀ two_ne_zero this
  let F : ℂ → ℂ := fun z ↦
    (-℘[L] (W - z) + ℘[L] z +
      (-L.weierstrassZeta (W - z) - L.weierstrassZeta z + L.weierstrassZeta W) ^ 2 +
      chLamePotential L W z) * chWavefunctionPos L W αW z
  have hF_eq : ∀ z ∈ U,
      deriv (deriv (chWavefunctionPos L W αW)) z +
        chLamePotential L W z * chWavefunctionPos L W αW z = F z := by
    intro z hz
    let A : ℂ → ℂ := fun w ↦
      -L.weierstrassZeta (W - w) - L.weierstrassZeta w + L.weierstrassZeta W
    have hev : deriv (chWavefunctionPos L W αW) =ᶠ[𝓝 z]
        fun w ↦ A w * chWavefunctionPos L W αW w := by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      exact (hasDerivAt_chWavefunctionPos L W αW w hw.1 hW hw.2).deriv
    have hA_deriv : HasDerivAt A (-℘[L] (W - z) + ℘[L] z) z := by
      have h1 : HasDerivAt (fun w ↦ L.weierstrassZeta (W - w)) (℘[L] (W - z)) z :=
        ((L.hasDerivAt_weierstrassZeta hz.2).comp z
          ((hasDerivAt_const z W).fun_sub (hasDerivAt_id' z))).congr_deriv (by ring)
      have h2 := L.hasDerivAt_weierstrassZeta hz.1
      exact ((h1.neg.fun_sub h2).add_const (L.weierstrassZeta W)).congr_deriv (by ring)
    rw [hev.deriv_eq, (hA_deriv.fun_mul (hasDerivAt_chWavefunctionPos L W αW z hz.1 hW hz.2)).deriv]
    dsimp only [A, F]
    ring
  have hF_cont : ContinuousOn F U := by
    intro z hz
    have h1 : ContinuousAt (fun w ↦ ℘[L] (W - w)) z :=
      ((L.analyticOnNhd_weierstrassP (W - z) hz.2).continuousAt).comp
        (continuous_const.sub continuous_id).continuousAt
    have h2 : ContinuousAt (fun w ↦ ℘[L] w) z :=
      (L.analyticOnNhd_weierstrassP z hz.1).continuousAt
    have h3 : ContinuousAt (fun w ↦ L.weierstrassZeta (W - w)) z :=
      (L.differentiableOn_weierstrassZeta.continuousOn.continuousAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hz.2)).comp
        (continuous_const.sub continuous_id).continuousAt
    have h4 : ContinuousAt (fun w ↦ L.weierstrassZeta w) z :=
      L.differentiableOn_weierstrassZeta.continuousOn.continuousAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hz.1)
    have h5 : ContinuousAt (chWavefunctionPos L W αW) z :=
      (hasDerivAt_chWavefunctionPos L W αW z hz.1 hW hz.2).continuousAt
    have hF_at : ContinuousAt F z := by
      dsimp only [F, chLamePotential]
      fun_prop
    exact hF_at.continuousWithinAt
  rw [hF_eq Z ⟨hZ, hWmZ⟩]
  exact eq_zero_of_continuousOn_of_countable_sdiff hU_open hS_cnt hF_cont ⟨hZ, hWmZ⟩ fun w hw ↦ by
    rw [← hF_eq w hw.1]
    exact chWavefunctionPos_lame_eq_of_notMem L W αW w hw.1.1 hW hw.1.2 hw.2

private lemma chWavefunctionNeg_lame_eq_of_notMem (L : PeriodPair) (W αW Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice)
    (hWmZ : W - Z ∉ L.lattice) (hWpZ : W + Z ∉ L.lattice) :
    deriv (deriv (chWavefunctionNeg L W αW)) Z +
      chLamePotential L W Z * chWavefunctionNeg L W αW Z = 0 := by
  let A : ℂ → ℂ := fun z ↦
    L.weierstrassZeta (W + z) - L.weierstrassZeta z - L.weierstrassZeta W
  have hU_open : IsOpen ({z : ℂ | z ∉ L.lattice} ∩ {z : ℂ | W + z ∉ L.lattice}) :=
    L.isClosed_lattice.isOpen_compl.inter
      (L.isClosed_lattice.isOpen_compl.preimage (continuous_const.add continuous_id))
  have hev : deriv (chWavefunctionNeg L W αW) =ᶠ[𝓝 Z]
      fun z ↦ A z * chWavefunctionNeg L W αW z := by
    filter_upwards [hU_open.mem_nhds ⟨hZ, hWpZ⟩] with z hz
    exact (hasDerivAt_chWavefunctionNeg L W αW z hz.1 hW hz.2).deriv
  have hA_deriv : HasDerivAt A (-℘[L] (W + Z) + ℘[L] Z) Z := by
    have h1 : HasDerivAt (fun z ↦ L.weierstrassZeta (W + z)) (-℘[L] (W + Z)) Z :=
      ((L.hasDerivAt_weierstrassZeta hWpZ).comp Z
        ((hasDerivAt_id' Z).const_add W)).congr_deriv (by ring)
    have h2 := L.hasDerivAt_weierstrassZeta hZ
    exact ((h1.fun_sub h2).sub_const (L.weierstrassZeta W)).congr_deriv (by ring)
  have hψ_deriv := hasDerivAt_chWavefunctionNeg L W αW Z hZ hW hWpZ
  have hψ2 : deriv (deriv (chWavefunctionNeg L W αW)) Z =
      ((-℘[L] (W + Z) + ℘[L] Z) + A Z ^ 2) * chWavefunctionNeg L W αW Z := by
    rw [hev.deriv_eq, (hA_deriv.fun_mul hψ_deriv).deriv]
    dsimp only [A]
    ring
  have hFS := frobenius_stickelberger_weierstrassZeta L hW hZ hWpZ hWmZ
  have hA_sq :
      A Z ^ 2 = (L.weierstrassZeta W + L.weierstrassZeta Z - L.weierstrassZeta (W + Z)) ^ 2 := by
    dsimp only [A]
    ring
  rw [hψ2, hA_sq, hFS, chLamePotential_def]
  ring

/-- **Lamé Schrödinger equation for $\psi_-$ (Example 2.2, line 595)**: for $Z, W, W - Z, W + Z
\notin \Lambda_L$, $\psi_{-, ZZ}(Z) + (-2\wp(Z) - \wp(W))\,\psi_-(Z) = 0$. -/
theorem chWavefunctionNeg_lame_eq (L : PeriodPair) (W αW Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice)
    (hWmZ : W - Z ∉ L.lattice) (hWpZ : W + Z ∉ L.lattice) :
    deriv (deriv (chWavefunctionNeg L W αW)) Z +
      chLamePotential L W Z * chWavefunctionNeg L W αW Z = 0 :=
  chWavefunctionNeg_lame_eq_of_notMem L W αW Z hZ hW hWmZ hWpZ

/-- Exponential of the Camassa–Holm parametric coordinate $z(Z)$ equals the wavefunction ratio
$\psi_+(Z) / \psi_-(Z)$ (lines 547 and 603). -/
theorem cexp_chParamZ (L : PeriodPair) (W αW Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice)
    (hWmZ : W - Z ∉ L.lattice) (hWpZ : W + Z ∉ L.lattice) (hα : αW ≠ 0) :
    cexp (chParamZ L W Z) = chWavefunctionPos L W αW Z / chWavefunctionNeg L W αW Z := by
  have hσZ : L.weierstrassSigma Z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff Z).mp hZ
  have hσW : L.weierstrassSigma W ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff W).mp hW
  have hσ_sub : L.weierstrassSigma (W - Z) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff (W - Z)).mp hWmZ
  have hσ_add : L.weierstrassSigma (W + Z) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff (W + Z)).mp hWpZ
  rw [chParamZ_def, Complex.exp_add, Complex.exp_log (div_ne_zero hσ_sub hσ_add),
    chWavefunctionPos_def, chWavefunctionNeg_def]
  have hexp_ratio :
      cexp (L.weierstrassZeta W * Z) / cexp (-L.weierstrassZeta W * Z) =
        cexp (2 * L.weierstrassZeta W * Z) := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  calc
    L.weierstrassSigma (W - Z) / L.weierstrassSigma (W + Z) * cexp (2 * L.weierstrassZeta W * Z)
      = (L.weierstrassSigma (W - Z) / L.weierstrassSigma (W + Z)) *
          (cexp (L.weierstrassZeta W * Z) / cexp (-L.weierstrassZeta W * Z)) := by
          rw [hexp_ratio]
    _ = (1 / αW) * (L.weierstrassSigma (W - Z) / (L.weierstrassSigma W * L.weierstrassSigma Z)) *
          cexp (L.weierstrassZeta W * Z) /
        ((1 / αW) * (L.weierstrassSigma (W + Z) / (L.weierstrassSigma W * L.weierstrassSigma Z)) *
          cexp (-L.weierstrassZeta W * Z)) := by
          field_simp [hα, hσW, hσZ, hσ_add]

/-- Complex derivative of the Camassa–Holm parametric coordinate $z(Z)$ on the slit plane:
$\frac{\mathrm{d}z}{\mathrm{d}Z} = \frac{1}{P(Z)}$ (line 603). -/
theorem hasDerivAt_chParamZ (L : PeriodPair) (W Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice)
    (hWmZ : W - Z ∉ L.lattice) (hWpZ : W + Z ∉ L.lattice) (hW' : ℘'[L] W ≠ 0)
    (hslit : L.weierstrassSigma (W - Z) / L.weierstrassSigma (W + Z) ∈ Complex.slitPlane) :
    HasDerivAt (chParamZ L W) (1 / chWeierstrassP L W Z) Z := by
  have hZW_add : Z + W ∉ L.lattice := by rwa [add_comm]
  have hZW_sub : Z - W ∉ L.lattice := lattice_notMem_sub_swap hWmZ
  have hσ_sub : L.weierstrassSigma (W - Z) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff (W - Z)).mp hWmZ
  have hσ_add : L.weierstrassSigma (W + Z) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff (W + Z)).mp hWpZ
  have h1 := hasDerivAt_weierstrassSigma_sub_const_sub_id L W Z hWmZ
  have h2 := hasDerivAt_weierstrassSigma_const_add_id L W Z hWpZ
  have hq := h1.fun_div h2 hσ_add
  have hlog := (Complex.hasDerivAt_log hslit).comp Z hq
  have hlin : HasDerivAt (fun z : ℂ ↦ 2 * L.weierstrassZeta W * z) (2 * L.weierstrassZeta W) Z := by
    convert (hasDerivAt_id' Z).const_mul (2 * L.weierstrassZeta W) using 1
    ring
  refine (hlog.fun_add hlin).congr_deriv ?_
  have hlog_val :
      (L.weierstrassSigma (W - Z) / L.weierstrassSigma (W + Z))⁻¹ *
        ((-L.weierstrassZeta (W - Z) * L.weierstrassSigma (W - Z) * L.weierstrassSigma (W + Z) -
          L.weierstrassSigma (W - Z) *
            (L.weierstrassZeta (W + Z) * L.weierstrassSigma (W + Z))) /
          L.weierstrassSigma (W + Z) ^ 2) +
        2 * L.weierstrassZeta W =
      -(L.weierstrassZeta (W - Z) + L.weierstrassZeta (W + Z) - 2 * L.weierstrassZeta W) := by
    field_simp [hσ_sub, hσ_add]
    ring
  rw [hlog_val, weierstrassZeta_sub_add_weierstrassZeta_add L hZ hW hZW_add hZW_sub,
    chWeierstrassP_def]
  have h℘_ne : ℘[L] W - ℘[L] Z ≠ 0 :=
    sub_ne_zero.mpr (weierstrassP_ne_of_add_sub_notMem_lattice L hZ hW hZW_add hZW_sub).symm
  have h℘_ne' : ℘[L] Z - ℘[L] W ≠ 0 :=
    sub_ne_zero.mpr (weierstrassP_ne_of_add_sub_notMem_lattice L hZ hW hZW_add hZW_sub)
  field_simp [hW', h℘_ne, h℘_ne']
  ring

/-- `deriv` form of `hasDerivAt_chParamZ`: $\mathrm{deriv}\,(z(Z)) = 1 / P(Z)$. -/
theorem deriv_chParamZ_eq_inv (L : PeriodPair) (W Z : ℂ)
    (hZ : Z ∉ L.lattice) (hW : W ∉ L.lattice)
    (hWmZ : W - Z ∉ L.lattice) (hWpZ : W + Z ∉ L.lattice) (hW' : ℘'[L] W ≠ 0)
    (hslit : L.weierstrassSigma (W - Z) / L.weierstrassSigma (W + Z) ∈ Complex.slitPlane) :
    deriv (chParamZ L W) Z = 1 / chWeierstrassP L W Z :=
  (hasDerivAt_chParamZ L W Z hZ hW hWmZ hWpZ hW' hslit).deriv

/-- **Joint non-vacuity witness on `PeriodPair.lemniscatic` for Example 2.2 (Camassa–Holm)**:
there exist parameters $W, Z, \alpha_W \in \mathbb{C}$ avoiding the Gaussian-integer lattice
and all zeros/branch cuts, with $\alpha_W^2 = \wp'(W) \ne 0$, nonvanishing wavefunctions
$\psi_\pm(Z)$ and profile $P(Z)$, and simultaneously satisfying the hodograph ODE, product
identity, unit Wronskian, both Lamé Schrödinger equations, and $z'(Z) = 1/P(Z)$. -/
theorem chWeierstrassP_lemniscatic_witness :
    ∃ W Z αW : ℂ,
      W ∉ PeriodPair.lemniscatic.lattice ∧
      Z ∉ PeriodPair.lemniscatic.lattice ∧
      W - Z ∉ PeriodPair.lemniscatic.lattice ∧
      W + Z ∉ PeriodPair.lemniscatic.lattice ∧
      ℘'[PeriodPair.lemniscatic] W ≠ 0 ∧
      αW ^ 2 = ℘'[PeriodPair.lemniscatic] W ∧
      PeriodPair.lemniscatic.weierstrassSigma (W - Z) /
        PeriodPair.lemniscatic.weierstrassSigma (W + Z) ∈ Complex.slitPlane ∧
      chWavefunctionPos PeriodPair.lemniscatic W αW Z ≠ 0 ∧
      chWavefunctionNeg PeriodPair.lemniscatic W αW Z ≠ 0 ∧
      chWeierstrassP PeriodPair.lemniscatic W Z ≠ 0 ∧
      (deriv (chWeierstrassP PeriodPair.lemniscatic W) Z) ^ 2 =
        1 - 2 * chParamC PeriodPair.lemniscatic W * (chParamD PeriodPair.lemniscatic W)⁻¹ *
          chWeierstrassP PeriodPair.lemniscatic W Z +
          chParamE PeriodPair.lemniscatic W * (chWeierstrassP PeriodPair.lemniscatic W Z) ^ 2 -
          2 * (chParamD PeriodPair.lemniscatic W)⁻¹ *
            (chWeierstrassP PeriodPair.lemniscatic W Z) ^ 3 ∧
      chWavefunctionPos PeriodPair.lemniscatic W αW Z *
        chWavefunctionNeg PeriodPair.lemniscatic W αW Z =
        chWeierstrassP PeriodPair.lemniscatic W Z ∧
      deriv (chWavefunctionPos PeriodPair.lemniscatic W αW) Z *
          chWavefunctionNeg PeriodPair.lemniscatic W αW Z -
        deriv (chWavefunctionNeg PeriodPair.lemniscatic W αW) Z *
          chWavefunctionPos PeriodPair.lemniscatic W αW Z = 1 ∧
      deriv (deriv (chWavefunctionPos PeriodPair.lemniscatic W αW)) Z +
        chLamePotential PeriodPair.lemniscatic W Z *
          chWavefunctionPos PeriodPair.lemniscatic W αW Z = 0 ∧
      deriv (deriv (chWavefunctionNeg PeriodPair.lemniscatic W αW)) Z +
        chLamePotential PeriodPair.lemniscatic W Z *
          chWavefunctionNeg PeriodPair.lemniscatic W αW Z = 0 ∧
      HasDerivAt (chParamZ PeriodPair.lemniscatic W)
        (1 / chWeierstrassP PeriodPair.lemniscatic W Z) Z := by
  let L := PeriodPair.lemniscatic
  have hg₃ : L.g₃ = 0 := PeriodPair.lemniscatic_g₃
  have hg₂ : L.g₂ = 4 * L.e₁ ^ 2 := PeriodPair.lemniscatic_g₂_eq_four_mul_e₁_sq
  have he₁ : L.e₁ ≠ 0 := PeriodPair.lemniscatic_e₁_ne_zero
  obtain ⟨W, hW, hpW⟩ := L.exists_weierstrassP_eq (2 * L.e₁)
  have hW'_sq : ℘'[L] W ^ 2 = 24 * L.e₁ ^ 3 := by
    rw [L.derivWeierstrassP_sq W hW, hpW, hg₂, hg₃]
    ring
  have hW' : ℘'[L] W ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hW'_sq
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 he₁) hW'_sq.symm
  let αW : ℂ := (℘'[L] W) ^ (1 / 2 : ℂ)
  have hαW : αW ^ 2 = ℘'[L] W := by
    have hlog : ((2 : ℕ) : ℂ) * (Complex.log (℘'[L] W) * (1 / 2 : ℂ)) =
        Complex.log (℘'[L] W) := by
      push_cast
      ring
    dsimp only [αW]
    rw [Complex.cpow_def_of_ne_zero hW', ← Complex.exp_nat_mul, hlog, Complex.exp_log hW']
  have hσW : L.weierstrassSigma W ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff W).mp hW
  let f : ℂ → ℂ := fun z ↦ L.weierstrassSigma (W - z) / L.weierstrassSigma (W + z)
  have hf_cont : ContinuousAt f 0 := by
    have h1 : Continuous (fun z ↦ L.weierstrassSigma (W - z)) :=
      L.continuous_weierstrassSigma.comp (continuous_const.sub continuous_id)
    have h2 : Continuous (fun z ↦ L.weierstrassSigma (W + z)) :=
      L.continuous_weierstrassSigma.comp (continuous_const.add continuous_id)
    have h20 : L.weierstrassSigma (W + 0) ≠ 0 := by simpa using hσW
    exact h1.continuousAt.div h2.continuousAt h20
  have hf0 : f 0 = 1 := by simp [f, div_self hσW]
  have hnhds : f ⁻¹' Complex.slitPlane ∈ 𝓝 (0 : ℂ) := by
    refine hf_cont.preimage_mem_nhds ?_
    rw [hf0]
    exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let S : Set ℂ :=
    (L.lattice : Set ℂ) ∪ (fun z ↦ W - z) ⁻¹' L.lattice ∪ (fun z ↦ W + z) ⁻¹' L.lattice
  have hS_cnt : S.Countable :=
    (L.countable_lattice.union
      (L.countable_lattice.preimage fun a b hab ↦ by linear_combination -hab)).union
      (L.countable_lattice.preimage fun a b hab ↦ by linear_combination hab)
  obtain ⟨Z, hZ_compl, hZ_ball⟩ :=
    Metric.mem_closure_iff.mp ((hS_cnt.dense_compl ℂ).closure_eq ▸ Set.mem_univ (0 : ℂ)) δ hδ_pos
  have hZ : Z ∉ L.lattice := fun h ↦ hZ_compl (Or.inl (Or.inl h))
  have hWmZ : W - Z ∉ L.lattice := fun h ↦ hZ_compl (Or.inl (Or.inr h))
  have hWpZ : W + Z ∉ L.lattice := fun h ↦ hZ_compl (Or.inr h)
  have hslit : L.weierstrassSigma (W - Z) / L.weierstrassSigma (W + Z) ∈ Complex.slitPlane :=
    hδ_sub (Metric.mem_ball.mpr (dist_comm (0 : ℂ) Z ▸ hZ_ball))
  have hZW_add : Z + W ∉ L.lattice := by rwa [add_comm]
  have hZW_sub : Z - W ∉ L.lattice := lattice_notMem_sub_swap hWmZ
  have h℘_ne : ℘[L] Z ≠ ℘[L] W :=
    weierstrassP_ne_of_add_sub_notMem_lattice L hZ hW hZW_add hZW_sub
  have hP_ne : chWeierstrassP L W Z ≠ 0 := by
    rw [chWeierstrassP_def]
    exact div_ne_zero (sub_ne_zero.mpr h℘_ne) hW'
  have hprod := chWavefunctionPos_mul_chWavefunctionNeg L W αW Z hZ hW hαW hW'
  have hψ₁_ne : chWavefunctionPos L W αW Z ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact hP_ne hprod.symm
  have hψ₂_ne : chWavefunctionNeg L W αW Z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact hP_ne hprod.symm
  exact ⟨W, Z, αW, hW, hZ, hWmZ, hWpZ, hW', hαW, hslit, hψ₁_ne, hψ₂_ne, hP_ne,
    deriv_chWeierstrassP_sq_eq L W hZ hW hW', hprod,
    chWavefunction_wronskian L W αW Z hZ hW hWmZ hWpZ hαW hW',
    chWavefunctionPos_lame_eq L W αW Z hZ hW hWmZ,
    chWavefunctionNeg_lame_eq L W αW Z hZ hW hWmZ hWpZ,
    hasDerivAt_chParamZ L W Z hZ hW hWmZ hWpZ hW' hslit⟩

/-! ### Example 2.4: Genus Zero Solutions for $b = -1$ -/

/-- Conic polynomial $P_Z^2 - (1 + d^{-1} - 2 c d^{-1} P + e P^2)$ defining the genus-zero phase
curve (, line 685) in the $(P, P_Z)$ plane. -/
def bm1ConicPolynomial (c d e P Pz : ℝ) : ℝ :=
  Pz ^ 2 - (1 + d⁻¹ - 2 * c * d⁻¹ * P + e * P ^ 2)

/-- Definitional formula for `bm1ConicPolynomial`. -/
theorem bm1ConicPolynomial_def (c d e P Pz : ℝ) :
    bm1ConicPolynomial c d e P Pz = Pz ^ 2 - (1 + d⁻¹ - 2 * c * d⁻¹ * P + e * P ^ 2) := by rfl

/-- Simp evaluation lemma for `bm1ConicPolynomial`. -/
@[simp, grind =]
theorem bm1ConicPolynomial_apply (c d e P Pz : ℝ) :
    bm1ConicPolynomial c d e P Pz = Pz ^ 2 - (1 + d⁻¹ - 2 * c * d⁻¹ * P + e * P ^ 2) := by rfl

/-- Conic quadratic-part discriminant $B^2 - 4 A C = 4 e$ of $(-e) P^2 + P_Z^2 = 1 + d^{-1} -
2 c d^{-1} P$ (lines 687–689). -/
def bm1ConicDiscriminant (e : ℝ) : ℝ :=
  4 * e

/-- Definitional formula for `bm1ConicDiscriminant`. -/
theorem bm1ConicDiscriminant_def (e : ℝ) :
    bm1ConicDiscriminant e = 4 * e := by rfl

/-- Simp evaluation lemma for `bm1ConicDiscriminant`. -/
@[simp, grind =]
theorem bm1ConicDiscriminant_apply (e : ℝ) :
    bm1ConicDiscriminant e = 4 * e := by rfl

/-- Parabolic case of the $b = -1$ conic (, line 688): the conic discriminant vanishes
if and only if $e = 0$. -/
theorem bm1ConicDiscriminant_eq_zero_iff (e : ℝ) :
    bm1ConicDiscriminant e = 0 ↔ e = 0 := by
  rw [bm1ConicDiscriminant_def]
  norm_num

/-- Elliptic case of the $b = -1$ conic (, line 689): the conic discriminant is
negative if and only if $e < 0$. -/
theorem bm1ConicDiscriminant_neg_iff (e : ℝ) :
    bm1ConicDiscriminant e < 0 ↔ e < 0 := by
  rw [bm1ConicDiscriminant_def]
  constructor <;> intro h <;> linarith

/-- Hyperbolic case of the $b = -1$ conic (, line 688): the conic discriminant is
positive if and only if $0 < e$. -/
theorem bm1ConicDiscriminant_pos_iff (e : ℝ) :
    0 < bm1ConicDiscriminant e ↔ 0 < e := by
  rw [bm1ConicDiscriminant_def]
  constructor <;> intro h <;> linarith

/-- **Boundedness in the elliptic regime $e < 0$ (lines 688–689)**: every real point $(P, P_Z)$ on
the conic `bm1ConicPolynomial c d e P Pz = 0` with $e < 0$ lies inside an explicit compact box
$|P|, |P_Z| \le R$. -/
theorem bm1Conic_bounded_of_neg (c d e : ℝ) (he : e < 0) :
    ∃ R : ℝ, ∀ P Pz : ℝ, bm1ConicPolynomial c d e P Pz = 0 → |P| ≤ R ∧ |Pz| ≤ R := by
  let m : ℝ := -e
  have hm_pos : 0 < m := neg_pos.mpr he
  let K : ℝ := 1 + d⁻¹ + (c * d⁻¹) ^ 2 / m
  let R : ℝ := max (Real.sqrt K) (Real.sqrt (K / m) + |c * d⁻¹ / m|)
  refine ⟨R, fun P Pz h ↦ ?_⟩
  rw [bm1ConicPolynomial_def] at h
  have hsq : Pz ^ 2 + m * (P + c * d⁻¹ / m) ^ 2 = K := by
    have h0 : Pz ^ 2 = 1 + d⁻¹ - 2 * c * d⁻¹ * P + e * P ^ 2 := sub_eq_zero.mp h
    dsimp only [m, K]
    rw [h0]
    field_simp [he.ne]
    ring
  have hm_term_nonneg : 0 ≤ m * (P + c * d⁻¹ / m) ^ 2 := mul_nonneg hm_pos.le (sq_nonneg _)
  have hPz_sq : Pz ^ 2 ≤ K := by linarith
  have hPz_abs : |Pz| ≤ Real.sqrt K := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hPz_sq
  have hP_shift_sq : (P + c * d⁻¹ / m) ^ 2 ≤ K / m := by
    rw [le_div_iff₀ hm_pos]
    linarith [sq_nonneg Pz]
  have hP_shift_abs : |P + c * d⁻¹ / m| ≤ Real.sqrt (K / m) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hP_shift_sq
  have hP_abs : |P| ≤ Real.sqrt (K / m) + |c * d⁻¹ / m| := by
    have htri : |P| = |(P + c * d⁻¹ / m) - c * d⁻¹ / m| := by ring_nf
    rw [htri]
    linarith [abs_sub (P + c * d⁻¹ / m) (c * d⁻¹ / m)]
  exact ⟨hP_abs.trans (le_max_right _ _), hPz_abs.trans (le_max_left _ _)⟩

/-- Bornological boundedness of the elliptic level set $\{ (P, P_Z) \mid
P_Z^2 = 1 + d^{-1} - 2 c d^{-1} P + e P^2 \}$ for $e < 0$ (lines 688–689). -/
theorem bm1Conic_isBounded_of_neg (c d e : ℝ) (he : e < 0) :
    Bornology.IsBounded {q : ℝ × ℝ | bm1ConicPolynomial c d e q.1 q.2 = 0} := by
  obtain ⟨R, hR⟩ := bm1Conic_bounded_of_neg c d e he
  refine isBounded_iff_forall_norm_le.mpr ⟨R, fun q hq ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hR q.1 q.2 hq
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le h1 h2

/-- **Unboundedness in the hyperbolic regime $0 < e$ (lines 688–689)**: for every bound $R \in
\mathbb{R}$, the real conic `bm1ConicPolynomial c d e P Pz = 0` contains points with $|P| > R$
and $|P_Z| > R$. -/
theorem bm1Conic_unbounded_of_pos (c d e : ℝ) (he : 0 < e) (R : ℝ) :
    ∃ P Pz : ℝ, bm1ConicPolynomial c d e P Pz = 0 ∧ R < |P| ∧ R < |Pz| := by
  let C : ℝ := 2 * |c * d⁻¹| + |1 + d⁻¹| + R ^ 2 + 1
  let P : ℝ := max (|R| + 1) (C / e + 1)
  have hP_ge1 : 1 ≤ P := by
    calc (1 : ℝ) ≤ |R| + 1 := le_add_of_nonneg_left (abs_nonneg R)
      _ ≤ P := le_max_left _ _
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP_ge1
  have hR_lt_P : |R| < P := lt_of_lt_of_le (lt_add_one |R|) (le_max_left _ _)
  have hCe_lt_P : C / e < P := lt_of_lt_of_le (lt_add_one (C / e)) (le_max_right _ _)
  have hC_lt_eP : C < e * P := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp hCe_lt_P
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hC_le_eP2 : C < e * P ^ 2 := by
    calc C ≤ C * P := le_mul_of_one_le_right hC_nonneg hP_ge1
      _ < (e * P) * P := mul_lt_mul_of_pos_right hC_lt_eP hP_pos
      _ = e * P ^ 2 := by ring
  have hlin_bound : 2 * c * d⁻¹ * P - (1 + d⁻¹) ≤ 2 * |c * d⁻¹| * P + |1 + d⁻¹| := by
    have h1 : c * d⁻¹ ≤ |c * d⁻¹| := le_abs_self _
    have h2 : -(1 + d⁻¹) ≤ |1 + d⁻¹| := neg_le_abs _
    nlinarith
  have hC_sub : 2 * |c * d⁻¹| * P + |1 + d⁻¹| + R ^ 2 + 1 ≤ e * P ^ 2 := by
    have h0 : |1 + d⁻¹| + R ^ 2 + 1 ≤ (|1 + d⁻¹| + R ^ 2 + 1) * P :=
      le_mul_of_one_le_right (by positivity) hP_ge1
    have h1 : 2 * |c * d⁻¹| * P + (|1 + d⁻¹| + R ^ 2 + 1) ≤ C * P := by
      dsimp only [C]
      linarith
    have h2 : C * P ≤ e * P ^ 2 := by
      have : C * P ≤ (e * P) * P := mul_le_mul_of_nonneg_right hC_lt_eP.le hP_pos.le
      linarith
    linarith
  let D : ℝ := 1 + d⁻¹ - 2 * c * d⁻¹ * P + e * P ^ 2
  have hD_ge : R ^ 2 + 1 ≤ D := by
    dsimp only [D]
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  let Pz : ℝ := Real.sqrt D
  have hPz_sq : Pz ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hP_abs : R < |P| :=
    lt_of_le_of_lt (le_abs_self R) (lt_of_lt_of_le hR_lt_P (le_abs_self P))
  have hPz_abs : R < |Pz| := by
    have hR2 : R ^ 2 < |Pz| ^ 2 := by
      rw [sq_abs, hPz_sq]
      linarith
    have hR_lt_abs : |R| < |Pz| := by
      nlinarith [abs_nonneg Pz, sq_abs R, sq_abs Pz]
    exact lt_of_le_of_lt (le_abs_self R) hR_lt_abs
  refine ⟨P, Pz, ?_, hP_abs, hPz_abs⟩
  rw [bm1ConicPolynomial_def]
  dsimp only [D] at hPz_sq
  linarith

/-- Non-boundedness of the hyperbolic level set $\{ (P, P_Z) \mid
P_Z^2 = 1 + d^{-1} - 2 c d^{-1} P + e P^2 \}$ for $0 < e$ (lines 688–689). -/
theorem bm1Conic_not_isBounded_of_pos (c d e : ℝ) (he : 0 < e) :
    ¬ Bornology.IsBounded {q : ℝ × ℝ | bm1ConicPolynomial c d e q.1 q.2 = 0} := by
  intro hb
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨P, Pz, hpoly, hP_gt, _⟩ := bm1Conic_unbounded_of_pos c d e he R
  have hle : ‖(P, Pz)‖ ≤ R := hR (P, Pz) hpoly
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hle
  linarith [le_max_left |P| |Pz|]

/-- Periodic genus-zero travelling wave profile $P(Z) = A + B \sin(\gamma Z)$ for $b = -1$
(, line 691). -/
def bm1PeriodicP (A B γ Z : ℝ) : ℝ :=
  A + B * Real.sin (γ * Z)

/-- Definitional formula for `bm1PeriodicP`. -/
theorem bm1PeriodicP_def (A B γ Z : ℝ) :
    bm1PeriodicP A B γ Z = A + B * Real.sin (γ * Z) := by rfl

/-- Simp evaluation lemma for `bm1PeriodicP`. -/
@[simp, grind =]
theorem bm1PeriodicP_apply (A B γ Z : ℝ) :
    bm1PeriodicP A B γ Z = A + B * Real.sin (γ * Z) := by rfl

/-- Genus-zero $b = -1$ energy parameter $e = -\gamma^2$ (line 695). -/
def bm1ParamE (γ : ℝ) : ℝ :=
  -(γ ^ 2)

/-- Definitional formula for `bm1ParamE`. -/
theorem bm1ParamE_def (γ : ℝ) :
    bm1ParamE γ = -(γ ^ 2) := by rfl

/-- Genus-zero $b = -1$ integration constant $d = -\bigl(1 + \gamma^2 (A^2 - B^2)\bigr)^{-1}$
(line 695). -/
def bm1ParamD (A B γ : ℝ) : ℝ :=
  -(1 + γ ^ 2 * (A ^ 2 - B ^ 2))⁻¹

/-- Definitional formula for `bm1ParamD`. -/
theorem bm1ParamD_def (A B γ : ℝ) :
    bm1ParamD A B γ = -(1 + γ ^ 2 * (A ^ 2 - B ^ 2))⁻¹ := by rfl

/-- Genus-zero $b = -1$ velocity parameter $c = A d e$ (line 695). -/
def bm1ParamC (A B γ : ℝ) : ℝ :=
  A * bm1ParamD A B γ * bm1ParamE γ

/-- Definitional formula for `bm1ParamC`. -/
theorem bm1ParamC_def (A B γ : ℝ) :
    bm1ParamC A B γ = A * bm1ParamD A B γ * bm1ParamE γ := by rfl

/-- Genus-zero $b = -1$ parametric travelling wave coordinate
$z(Z) = \frac{2}{\gamma \sqrt{A^2 - B^2}}
\arctan\bigl(\frac{A \tan(\frac{1}{2}\gamma Z) + B}{\sqrt{A^2 - B^2}}\bigr)$ (line 699). -/
def bm1ParamZ (A B γ Z : ℝ) : ℝ :=
  (2 / (γ * Real.sqrt (A ^ 2 - B ^ 2))) *
    Real.arctan ((A * Real.tan (γ * Z / 2) + B) / Real.sqrt (A ^ 2 - B ^ 2))

/-- Definitional formula for `bm1ParamZ`. -/
theorem bm1ParamZ_def (A B γ Z : ℝ) :
    bm1ParamZ A B γ Z =
      (2 / (γ * Real.sqrt (A ^ 2 - B ^ 2))) *
        Real.arctan ((A * Real.tan (γ * Z / 2) + B) / Real.sqrt (A ^ 2 - B ^ 2)) := by rfl

/-- Genus-zero $b = -1$ Schrödinger potential
$V(Z) = -\frac{1 + \gamma^2 (A^2 - B^2)}{4 (A + B \sin(\gamma Z))^2} + \frac{\gamma^2}{4}$
(line 704). -/
def bm1Potential (A B γ Z : ℝ) : ℝ :=
  -(1 + γ ^ 2 * (A ^ 2 - B ^ 2)) / (4 * (A + B * Real.sin (γ * Z)) ^ 2) + γ ^ 2 / 4

/-- Definitional formula for `bm1Potential`. -/
theorem bm1Potential_def (A B γ Z : ℝ) :
    bm1Potential A B γ Z =
      -(1 + γ ^ 2 * (A ^ 2 - B ^ 2)) / (4 * (A + B * Real.sin (γ * Z)) ^ 2) + γ ^ 2 / 4 := by
  rfl

/-- Simp evaluation lemma for `bm1Potential`. -/
@[simp, grind =]
theorem bm1Potential_apply (A B γ Z : ℝ) :
    bm1Potential A B γ Z =
      -(1 + γ ^ 2 * (A ^ 2 - B ^ 2)) / (4 * (A + B * Real.sin (γ * Z)) ^ 2) + γ ^ 2 / 4 := by
  rfl

/-- Strict positivity $P(Z) = A + B \sin(\gamma Z) > 0$ when $|B| < A$ (line 693). -/
theorem bm1PeriodicP_pos {A B : ℝ} (hAB : |B| < A) (γ Z : ℝ) :
    0 < bm1PeriodicP A B γ Z := by
  have h1 : -(B * Real.sin (γ * Z)) ≤ |B| := by
    calc -(B * Real.sin (γ * Z)) ≤ |-(B * Real.sin (γ * Z))| := le_abs_self _
      _ = |B| * |Real.sin (γ * Z)| := by rw [abs_neg, abs_mul]
      _ ≤ |B| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg B)
      _ = |B| := mul_one _
  dsimp only [bm1PeriodicP]
  linarith

/-- Nonnegativity $P(Z) = A + B \sin(\gamma Z) \ge 0$ under $A \ge |B|$ (line 693). -/
theorem bm1PeriodicP_nonneg {A B : ℝ} (hAB : |B| ≤ A) (γ Z : ℝ) :
    0 ≤ bm1PeriodicP A B γ Z := by
  have h1 : -(B * Real.sin (γ * Z)) ≤ |B| := by
    calc -(B * Real.sin (γ * Z)) ≤ |-(B * Real.sin (γ * Z))| := le_abs_self _
      _ = |B| * |Real.sin (γ * Z)| := by rw [abs_neg, abs_mul]
      _ ≤ |B| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg B)
      _ = |B| := mul_one _
  dsimp only [bm1PeriodicP]
  linarith

/-- First derivative of `bm1PeriodicP`: $\frac{\mathrm{d}}{\mathrm{d}Z}(A + B\sin(\gamma Z)) =
B \gamma \cos(\gamma Z)$. -/
theorem hasDerivAt_bm1PeriodicP (A B γ Z : ℝ) :
    HasDerivAt (bm1PeriodicP A B γ) (B * γ * Real.cos (γ * Z)) Z := by
  have hlin : HasDerivAt (fun z : ℝ ↦ γ * z) γ Z := by
    simpa using (hasDerivAt_id' Z).const_mul γ
  have hsin : HasDerivAt (fun z : ℝ ↦ B * Real.sin (γ * z)) (B * (Real.cos (γ * Z) * γ)) Z :=
    ((Real.hasDerivAt_sin (γ * Z)).comp Z hlin).const_mul B
  refine (hsin.const_add A).congr_deriv ?_
  ring

/-- **Genus-zero $b = -1$ conic hodograph ODE (, line 685)**: when
$1 + \gamma^2 (A^2 - B^2) \ne 0$, $P(Z) = A + B \sin(\gamma Z)$ satisfies
$(P_Z)^2 = 1 + d^{-1} - 2 c d^{-1} P + e P^2$. -/
theorem deriv_bm1PeriodicP_sq_eq (A B γ Z : ℝ)
    (hne : 1 + γ ^ 2 * (A ^ 2 - B ^ 2) ≠ 0) :
    (deriv (bm1PeriodicP A B γ) Z) ^ 2 =
      1 + (bm1ParamD A B γ)⁻¹ -
        2 * bm1ParamC A B γ * (bm1ParamD A B γ)⁻¹ * bm1PeriodicP A B γ Z +
        bm1ParamE γ * (bm1PeriodicP A B γ Z) ^ 2 := by
  rw [(hasDerivAt_bm1PeriodicP A B γ Z).deriv, bm1ParamC_def, bm1ParamD_def, bm1ParamE_def,
    bm1PeriodicP_def]
  have hd_inv : (-(1 + γ ^ 2 * (A ^ 2 - B ^ 2))⁻¹)⁻¹ = -(1 + γ ^ 2 * (A ^ 2 - B ^ 2)) := by
    rw [inv_neg, inv_inv]
  rw [hd_inv]
  have hsc := Real.sin_sq_add_cos_sq (γ * Z)
  calc
    (B * γ * Real.cos (γ * Z)) ^ 2 = B ^ 2 * γ ^ 2 * (1 - Real.sin (γ * Z) ^ 2) := by
      linear_combination B ^ 2 * γ ^ 2 * hsc
    _ = 1 + -(1 + γ ^ 2 * (A ^ 2 - B ^ 2)) -
          2 * (A * -(1 + γ ^ 2 * (A ^ 2 - B ^ 2))⁻¹ * -γ ^ 2) *
            -(1 + γ ^ 2 * (A ^ 2 - B ^ 2)) * (A + B * Real.sin (γ * Z)) +
          -γ ^ 2 * (A + B * Real.sin (γ * Z)) ^ 2 := by
      field_simp [hne]
      ring

/-- Conic level-set equation for `bm1PeriodicP`: $(P, P_Z)$ lies on the elliptic conic
`bm1ConicPolynomial` with $e = -\gamma^2$. -/
theorem bm1ConicPolynomial_bm1PeriodicP_eq_zero (A B γ Z : ℝ)
    (hne : 1 + γ ^ 2 * (A ^ 2 - B ^ 2) ≠ 0) :
    bm1ConicPolynomial (bm1ParamC A B γ) (bm1ParamD A B γ) (bm1ParamE γ)
      (bm1PeriodicP A B γ Z) (deriv (bm1PeriodicP A B γ) Z) = 0 := by
  rw [bm1ConicPolynomial_def]
  exact sub_eq_zero.mpr (deriv_bm1PeriodicP_sq_eq A B γ Z hne)

/-- **Quadrature derivative of $z(Z)$ for $b = -1$ (line 699)**: for $A > |B|$, $\gamma > 0$,
and $\cos(\gamma Z / 2) \ne 0$, $\frac{\mathrm{d}z}{\mathrm{d}Z} = \frac{1}{P(Z)}$. -/
theorem hasDerivAt_bm1ParamZ {A B γ Z : ℝ}
    (hAB : |B| < A) (hγ : 0 < γ) (hcos : Real.cos (γ * Z / 2) ≠ 0) :
    HasDerivAt (bm1ParamZ A B γ) (1 / bm1PeriodicP A B γ Z) Z := by
  have hA_pos : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  have hB_sq : B ^ 2 < A ^ 2 := by
    nlinarith [sq_abs B, abs_nonneg B]
  have hdisc_pos : 0 < A ^ 2 - B ^ 2 := sub_pos.mpr hB_sq
  have hs_pos : 0 < Real.sqrt (A ^ 2 - B ^ 2) := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : Real.sqrt (A ^ 2 - B ^ 2) ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt hdisc_pos.le
  have hP_ne : bm1PeriodicP A B γ Z ≠ 0 := (bm1PeriodicP_pos hAB γ Z).ne'
  have hlin : HasDerivAt (fun z : ℝ ↦ γ * z / 2) (γ / 2) Z := by
    simpa using ((hasDerivAt_id' Z).const_mul γ).div_const 2
  have htan : HasDerivAt (fun z : ℝ ↦ Real.tan (γ * z / 2))
      (1 / Real.cos (γ * Z / 2) ^ 2 * (γ / 2)) Z := by
    refine ((Real.hasDerivAt_tan hcos).comp Z hlin).congr_deriv ?_
    ring
  have harg : HasDerivAt (fun z : ℝ ↦ (A * Real.tan (γ * z / 2) + B) / Real.sqrt (A ^ 2 - B ^ 2))
      ((A * (1 / Real.cos (γ * Z / 2) ^ 2 * (γ / 2))) / Real.sqrt (A ^ 2 - B ^ 2)) Z :=
    ((htan.const_mul A).add_const B).div_const _
  have harc := ((Real.hasDerivAt_arctan _).comp Z harg).const_mul
    (2 / (γ * Real.sqrt (A ^ 2 - B ^ 2)))
  refine harc.congr_deriv ?_
  have htan_def : Real.tan (γ * Z / 2) = Real.sin (γ * Z / 2) / Real.cos (γ * Z / 2) :=
    Real.tan_eq_sin_div_cos _
  have hsin2 : Real.sin (γ * Z) = 2 * Real.sin (γ * Z / 2) * Real.cos (γ * Z / 2) := by
    have h := Real.sin_two_mul (γ * Z / 2)
    rwa [show 2 * (γ * Z / 2) = γ * Z by ring] at h
  have hsc := Real.sin_sq_add_cos_sq (γ * Z / 2)
  rw [bm1PeriodicP_def, hsin2] at hP_ne ⊢
  have hden_ne :
      (A ^ 2 - B ^ 2) * Real.cos (γ * Z / 2) ^ 2 +
        (A * Real.sin (γ * Z / 2) + B * Real.cos (γ * Z / 2)) ^ 2 ≠ 0 := by
    have heq :
        (A ^ 2 - B ^ 2) * Real.cos (γ * Z / 2) ^ 2 +
          (A * Real.sin (γ * Z / 2) + B * Real.cos (γ * Z / 2)) ^ 2 =
        A * (A + B * (2 * Real.sin (γ * Z / 2) * Real.cos (γ * Z / 2))) := by
      linear_combination A ^ 2 * hsc
    rw [heq]
    exact mul_ne_zero hA_pos.ne' hP_ne
  rw [htan_def]
  have hlhs :
      (2 / (γ * Real.sqrt (A ^ 2 - B ^ 2))) *
        (1 / (1 + ((A * (Real.sin (γ * Z / 2) / Real.cos (γ * Z / 2)) + B) /
          Real.sqrt (A ^ 2 - B ^ 2)) ^ 2) *
          (A * (1 / Real.cos (γ * Z / 2) ^ 2 * (γ / 2)) / Real.sqrt (A ^ 2 - B ^ 2))) =
      A / ((A ^ 2 - B ^ 2) * Real.cos (γ * Z / 2) ^ 2 +
        (A * Real.sin (γ * Z / 2) + B * Real.cos (γ * Z / 2)) ^ 2) := by
    field_simp [hγ.ne', hs_pos.ne', hcos, hden_ne]
    rw [hs_sq]
  rw [hlhs, div_eq_div_iff hden_ne hP_ne]
  linear_combination -A ^ 2 * hsc

/-- **Ermakov–Pinney potential identity for $b = -1$ (line 704)**: whenever
$P(Z) = A + B\sin(\gamma Z) \ne 0$,
`ermakovPotential (bm1PeriodicP A B γ) Z = bm1Potential A B γ Z`. -/
theorem ermakovPotential_bm1PeriodicP_eq (A B γ Z : ℝ)
    (hP : bm1PeriodicP A B γ Z ≠ 0) :
    ermakovPotential (bm1PeriodicP A B γ) Z = bm1Potential A B γ Z := by
  have hd1 : deriv (bm1PeriodicP A B γ) = fun z ↦ B * γ * Real.cos (γ * z) := by
    ext z
    exact (hasDerivAt_bm1PeriodicP A B γ z).deriv
  have hd2 : deriv (deriv (bm1PeriodicP A B γ)) Z = -(B * γ ^ 2 * Real.sin (γ * Z)) := by
    rw [hd1]
    have hlin : HasDerivAt (fun z : ℝ ↦ γ * z) γ Z := by
      simpa using (hasDerivAt_id' Z).const_mul γ
    have hcos : HasDerivAt (fun z : ℝ ↦ B * γ * Real.cos (γ * z))
        (B * γ * (-Real.sin (γ * Z) * γ)) Z :=
      ((Real.hasDerivAt_cos (γ * Z)).comp Z hlin).const_mul (B * γ)
    refine hcos.deriv.trans ?_
    ring
  rw [ermakovPotential_def, hd2, hd1, bm1PeriodicP_def, bm1Potential_def]
  rw [bm1PeriodicP_def] at hP
  have hsc := Real.sin_sq_add_cos_sq (γ * Z)
  field_simp [hP]
  linear_combination 2 * B ^ 2 * γ ^ 2 * hsc

/-- **Schrödinger representation and Ermakov–Pinney witness for periodic $b = -1$ waves (lines
699–706)**: for $|B| < A$ and $\gamma > 0$, on $(-\pi/\gamma, \pi/\gamma)$ there exist positive
twice-differentiable wavefunctions $\psi_+, \psi_-$ with $\psi_+ \psi_- = P$, unit Wronskian,
$(\partial_Z^2 + V)\psi_\pm = 0$ for $V = \mathrm{bm1Potential}\,A\,B\,\gamma$,
$z'(Z) = (\log(\psi_+ / \psi_-))'(Z) = 1 / P(Z)$, and
`IsErmakovPinneySol (bm1Potential A B γ) (bm1PeriodicP A B γ) (Ioo (-Real.pi / γ) (Real.pi / γ))`.
-/
theorem bm1Periodic_schrodinger_witness {A B γ : ℝ} (hAB : |B| < A) (hγ : 0 < γ) :
    ∃ ψ₁ ψ₂ : ℝ → ℝ,
      (∀ Z ∈ Ioo (-Real.pi / γ) (Real.pi / γ),
        0 < ψ₁ Z ∧ 0 < ψ₂ Z ∧
          ψ₁ Z * ψ₂ Z = bm1PeriodicP A B γ Z ∧
          schrodingerWronskian ψ₁ ψ₂ Z = 1 ∧
          DifferentiableAt ℝ ψ₁ Z ∧ DifferentiableAt ℝ (deriv ψ₁) Z ∧
          DifferentiableAt ℝ ψ₂ Z ∧ DifferentiableAt ℝ (deriv ψ₂) Z ∧
          deriv (deriv ψ₁) Z + bm1Potential A B γ Z * ψ₁ Z = 0 ∧
          deriv (deriv ψ₂) Z + bm1Potential A B γ Z * ψ₂ Z = 0 ∧
          HasDerivAt (bm1ParamZ A B γ) (1 / bm1PeriodicP A B γ Z) Z ∧
          HasDerivAt (fun z ↦ Real.log (ψ₁ z / ψ₂ z)) (1 / bm1PeriodicP A B γ Z) Z) ∧
      IsErmakovPinneySol (bm1Potential A B γ) (bm1PeriodicP A B γ)
        (Ioo (-Real.pi / γ) (Real.pi / γ)) := by
  have h0 : (0 : ℝ) ∈ Ioo (-Real.pi / γ) (Real.pi / γ) :=
    ⟨div_neg_of_neg_of_pos (neg_neg_iff_pos.mpr Real.pi_pos) hγ, div_pos Real.pi_pos hγ⟩
  have hd1 : deriv (bm1PeriodicP A B γ) = fun z ↦ B * γ * Real.cos (γ * z) := by
    ext z
    exact (hasDerivAt_bm1PeriodicP A B γ z).deriv
  have hp : ∀ Z ∈ Ioo (-Real.pi / γ) (Real.pi / γ),
      0 < bm1PeriodicP A B γ Z ∧ DifferentiableAt ℝ (bm1PeriodicP A B γ) Z ∧
        DifferentiableAt ℝ (deriv (bm1PeriodicP A B γ)) Z := by
    intro Z _
    refine ⟨bm1PeriodicP_pos hAB γ Z, (hasDerivAt_bm1PeriodicP A B γ Z).differentiableAt, ?_⟩
    rw [hd1]
    exact (Real.differentiableAt_cos.comp Z (differentiableAt_id.const_mul γ)).const_mul (B * γ)
  obtain ⟨ψ₁, ψ₂, hψ, hEP⟩ := exists_schrodinger_product_of_pos h0 (bm1PeriodicP A B γ) hp
  refine ⟨ψ₁, ψ₂, fun Z hZ ↦ ?_, isErmakovPinneySol_iff.mpr fun Z hZ ↦ ?_⟩
  · obtain ⟨hψ₁_pos, hψ₂_pos, hprod, hW, hψ₁, hdψ₁, hψ₂, hdψ₂, heq₁, heq₂, _⟩ := hψ Z hZ
    have hV : ermakovPotential (bm1PeriodicP A B γ) Z = bm1Potential A B γ Z :=
      ermakovPotential_bm1PeriodicP_eq A B γ Z (bm1PeriodicP_pos hAB γ Z).ne'
    have hcos : Real.cos (γ * Z / 2) ≠ 0 := by
      have hlo : -Real.pi < γ * Z := by
        have := (div_lt_iff₀ hγ).mp hZ.1
        linarith
      have hhi : γ * Z < Real.pi := by
        have := (lt_div_iff₀ hγ).mp hZ.2
        linarith
      have hmem : γ * Z / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
      exact (Real.cos_pos_of_mem_Ioo hmem).ne'
    have hz_d := hasDerivAt_bm1ParamZ hAB hγ hcos
    have hlog_d := hasDerivAt_log_div_psi_eq_inv hψ₁ hψ₂ hψ₁_pos.ne' hψ₂_pos.ne' hW
    rw [hprod] at hlog_d
    rw [hV] at heq₁ heq₂
    exact ⟨hψ₁_pos, hψ₂_pos, hprod, hW, hψ₁, hdψ₁, hψ₂, hdψ₂, heq₁, heq₂, hz_d, hlog_d⟩
  · obtain ⟨hp1, hp2, _⟩ := isErmakovPinneySol_iff.mp hEP Z hZ
    have hV := ermakovPotential_bm1PeriodicP_eq A B γ Z (bm1PeriodicP_pos hAB γ Z).ne'
    exact ⟨hp1, hp2,
      (ermakovPinneyResidual_eq_zero_iff_ermakovPotential (bm1PeriodicP_pos hAB γ Z).ne').mpr
        hV.symm⟩

/-- Hyperbolic genus-zero travelling wave profile $P(Z) = A + B \sinh(\gamma Z)$ for $b = -1$
(line 688). -/
def bm1HyperbolicP (A B γ Z : ℝ) : ℝ :=
  A + B * Real.sinh (γ * Z)

/-- Definitional formula for `bm1HyperbolicP`. -/
theorem bm1HyperbolicP_def (A B γ Z : ℝ) :
    bm1HyperbolicP A B γ Z = A + B * Real.sinh (γ * Z) := by rfl

/-- Simp evaluation lemma for `bm1HyperbolicP`. -/
@[simp, grind =]
theorem bm1HyperbolicP_apply (A B γ Z : ℝ) :
    bm1HyperbolicP A B γ Z = A + B * Real.sinh (γ * Z) := by rfl

/-- Hyperbolic $b = -1$ energy parameter $e = \gamma^2$ (lines 685–688). -/
def bm1HyperbolicParamE (γ : ℝ) : ℝ :=
  γ ^ 2

/-- Definitional formula for `bm1HyperbolicParamE`. -/
theorem bm1HyperbolicParamE_def (γ : ℝ) :
    bm1HyperbolicParamE γ = γ ^ 2 := by rfl

/-- Hyperbolic $b = -1$ integration constant $d = -\bigl(1 - \gamma^2 (A^2 + B^2)\bigr)^{-1}$
(lines 685–688). -/
def bm1HyperbolicParamD (A B γ : ℝ) : ℝ :=
  -(1 - γ ^ 2 * (A ^ 2 + B ^ 2))⁻¹

/-- Definitional formula for `bm1HyperbolicParamD`. -/
theorem bm1HyperbolicParamD_def (A B γ : ℝ) :
    bm1HyperbolicParamD A B γ = -(1 - γ ^ 2 * (A ^ 2 + B ^ 2))⁻¹ := by rfl

/-- Hyperbolic $b = -1$ velocity parameter $c = A d e$ (lines 685–688). -/
def bm1HyperbolicParamC (A B γ : ℝ) : ℝ :=
  A * bm1HyperbolicParamD A B γ * bm1HyperbolicParamE γ

/-- Definitional formula for `bm1HyperbolicParamC`. -/
theorem bm1HyperbolicParamC_def (A B γ : ℝ) :
    bm1HyperbolicParamC A B γ = A * bm1HyperbolicParamD A B γ * bm1HyperbolicParamE γ := by rfl

/-- First derivative of `bm1HyperbolicP`:
$\frac{\mathrm{d}}{\mathrm{d}Z}(A + B\sinh(\gamma Z)) = B \gamma \cosh(\gamma Z)$. -/
theorem hasDerivAt_bm1HyperbolicP (A B γ Z : ℝ) :
    HasDerivAt (bm1HyperbolicP A B γ) (B * γ * Real.cosh (γ * Z)) Z := by
  have hlin : HasDerivAt (fun z : ℝ ↦ γ * z) γ Z := by
    simpa using (hasDerivAt_id' Z).const_mul γ
  have hsinh : HasDerivAt (fun z : ℝ ↦ B * Real.sinh (γ * z)) (B * (Real.cosh (γ * Z) * γ)) Z :=
    ((Real.hasDerivAt_sinh (γ * Z)).comp Z hlin).const_mul B
  refine (hsinh.const_add A).congr_deriv ?_
  ring

/-- **Hyperbolic $b = -1$ conic hodograph ODE (, lines 685–688)**: when
$1 - \gamma^2 (A^2 + B^2) \ne 0$, $P(Z) = A + B \sinh(\gamma Z)$ satisfies
$(P_Z)^2 = 1 + d^{-1} - 2 c d^{-1} P + e P^2$ with $e = \gamma^2 > 0$. -/
theorem deriv_bm1HyperbolicP_sq_eq (A B γ Z : ℝ)
    (hne : 1 - γ ^ 2 * (A ^ 2 + B ^ 2) ≠ 0) :
    (deriv (bm1HyperbolicP A B γ) Z) ^ 2 =
      1 + (bm1HyperbolicParamD A B γ)⁻¹ -
        2 * bm1HyperbolicParamC A B γ * (bm1HyperbolicParamD A B γ)⁻¹ * bm1HyperbolicP A B γ Z +
        bm1HyperbolicParamE γ * (bm1HyperbolicP A B γ Z) ^ 2 := by
  rw [(hasDerivAt_bm1HyperbolicP A B γ Z).deriv, bm1HyperbolicParamC_def,
    bm1HyperbolicParamD_def, bm1HyperbolicParamE_def, bm1HyperbolicP_def]
  have hd_inv : (-(1 - γ ^ 2 * (A ^ 2 + B ^ 2))⁻¹)⁻¹ = -(1 - γ ^ 2 * (A ^ 2 + B ^ 2)) := by
    rw [inv_neg, inv_inv]
  rw [hd_inv]
  have hsc := Real.cosh_sq_sub_sinh_sq (γ * Z)
  calc
    (B * γ * Real.cosh (γ * Z)) ^ 2 = B ^ 2 * γ ^ 2 * (1 + Real.sinh (γ * Z) ^ 2) := by
      linear_combination B ^ 2 * γ ^ 2 * hsc
    _ = 1 + -(1 - γ ^ 2 * (A ^ 2 + B ^ 2)) -
          2 * (A * -(1 - γ ^ 2 * (A ^ 2 + B ^ 2))⁻¹ * γ ^ 2) *
            -(1 - γ ^ 2 * (A ^ 2 + B ^ 2)) * (A + B * Real.sinh (γ * Z)) +
          γ ^ 2 * (A + B * Real.sinh (γ * Z)) ^ 2 := by
      field_simp [hne]
      ring

/-- Conic level-set equation for `bm1HyperbolicP`: $(P, P_Z)$ lies on the hyperbolic conic
`bm1ConicPolynomial` with $e = \gamma^2$. -/
theorem bm1ConicPolynomial_bm1HyperbolicP_eq_zero (A B γ Z : ℝ)
    (hne : 1 - γ ^ 2 * (A ^ 2 + B ^ 2) ≠ 0) :
    bm1ConicPolynomial (bm1HyperbolicParamC A B γ) (bm1HyperbolicParamD A B γ)
      (bm1HyperbolicParamE γ) (bm1HyperbolicP A B γ Z) (deriv (bm1HyperbolicP A B γ) Z) = 0 := by
  rw [bm1ConicPolynomial_def]
  exact sub_eq_zero.mpr (deriv_bm1HyperbolicP_sq_eq A B γ Z hne)

/-- **Unboundedness of the hyperbolic $b = -1$ family (line 688)**: for $B \ne 0$ and
$\gamma \ne 0$, $|A + B \sinh(\gamma Z)|$ exceeds every bound $R \in \mathbb{R}$. -/
theorem bm1HyperbolicP_unbounded (A : ℝ) {B γ : ℝ} (hB : B ≠ 0) (hγ : γ ≠ 0) (R : ℝ) :
    ∃ Z : ℝ, R < |bm1HyperbolicP A B γ Z| := by
  let x : ℝ := 2 * ((|R| + |A| + 1) / |B|)
  have hx_nonneg : 0 ≤ x := by
    dsimp only [x]
    positivity
  have hexp_ge : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have hexp_neg_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_nonneg)
  have hsinh_ge : x / 2 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    linarith
  have hB_abs_pos : 0 < |B| := abs_pos.mpr hB
  have hB_sinh : |R| + |A| + 1 ≤ |B * Real.sinh x| := by
    have hx_div : |B| * (x / 2) = |R| + |A| + 1 := by
      dsimp only [x]
      field_simp [hB_abs_pos.ne']
    have hmul : |B| * (x / 2) ≤ |B| * Real.sinh x :=
      mul_le_mul_of_nonneg_left hsinh_ge hB_abs_pos.le
    have hsinh_abs : |Real.sinh x| = Real.sinh x :=
      abs_of_nonneg (le_trans (by positivity) hsinh_ge)
    rw [abs_mul, hsinh_abs]
    linarith
  refine ⟨x / γ, ?_⟩
  rw [bm1HyperbolicP_def, mul_div_cancel₀ x hγ]
  have htri : |B * Real.sinh x| ≤ |A + B * Real.sinh x| + |A| := by
    have hsub := abs_sub (A + B * Real.sinh x) A
    rwa [show A + B * Real.sinh x - A = B * Real.sinh x by ring] at hsub
  have hR_le : R ≤ |R| := le_abs_self R
  linarith

/-- Non-boundedness of the image of `bm1HyperbolicP A B γ` when $B \ne 0$ and $\gamma \ne 0$
(line 688). -/
theorem bm1HyperbolicP_not_isBounded (A : ℝ) {B γ : ℝ} (hB : B ≠ 0) (hγ : γ ≠ 0) :
    ¬ Bornology.IsBounded (Set.range (bm1HyperbolicP A B γ)) := by
  intro hb
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨Z, hZ⟩ := bm1HyperbolicP_unbounded A hB hγ R
  have hle : ‖bm1HyperbolicP A B γ Z‖ ≤ R := hR (bm1HyperbolicP A B γ Z) ⟨Z, rfl⟩
  rw [Real.norm_eq_abs] at hle
  linarith

end Papers.arxiv_2201_00265

end
