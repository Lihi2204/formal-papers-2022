module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Conte, Liangwen Liao, Chengfa Wu,
   "Equivalence of two canonical lists of elliptic functions", arXiv:2208.04470,
   https://arxiv.org/abs/2208.04470. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Analysis.Complex.Conformal.Schwarzian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Foundational Definitions and Reductions for Elliptic Binomial and Schwarzian ODEs

This module formalizes the foundational differential-equation structures and invariance laws from
Robert Conte, Liangwen Liao, and Chengfa Wu, *"Equivalence of two canonical lists of elliptic
functions"* (`arXiv:2208.04470v1`):

1. **First-order Briot–Bouquet binomial ODEs** (, ,
   `main.tex:170-175`): $(u')^k = R(u)$ for positive integer $k$ and rational function $R$, together
   with their form-invariance under homographic (Möbius) transformations
   $v = \frac{\alpha u + \beta}{\gamma u + \delta}$ ($\alpha \delta - \beta \gamma \ne 0$).
2. **Autonomous Schwarzian differential equations**
   (, `main.tex:190-198`):
   $\{u; z\}^p = R(u)$ where $\{u; z\} = \frac{u'''}{u'} - \frac{3}{2}\left(\frac{u''}{u'}\right)^2$
   is the canonical Schwarzian derivative `TauCeti.schwarzian`, together with form-invariance under
   homographic transformations in the dependent variable.
3. **General reduction from Briot–Bouquet binomial ODEs to autonomous Schwarzian ODEs**
   (`main.tex:249-256`): every analytic solution $u$ of $(u')^k = R(u)$ with $u'(z) \ne 0$ satisfies
   $$ \{u; z\} = \frac{2 k R(u(z)) R''(u(z)) - (2 k - 1) R'(u(z))^2}{2 k^2 R(u(z))^2} (u'(z))^2, $$
   and hence satisfies an autonomous Schwarzian equation $\{u; z\}^p = \widetilde{R}(u)$ of degree
   $p = k / 2$ when $k = 2p$ is even and degree $p = k$ in general.
4. **Canonical rational right-hand sides** for Ishizaki's six canonical autonomous Schwarzian
   equations (, `main.tex:205-230`), the four elliptic Briot–Bouquet binomial
   equations (, `main.tex:170-179`), and the second canonical list of six
   autonomous Schwarzian equations (, `main.tex:295-326`).

## Main declarations

* `Papers.arxiv_2208_04470.homography`: homographic (Möbius) transformation
  $u \mapsto \frac{a u + b}{c u + d}$ on $\mathbb{C}$.
* `Papers.arxiv_2208_04470.invHomography`: inverse homographic transformation
  $v \mapsto \frac{d v - b}{-c v + a}$ on $\mathbb{C}$.
* `Papers.arxiv_2208_04470.SatisfiesBinomialODEAt`,
  `Papers.arxiv_2208_04470.SatisfiesBinomialODEOnNhd`: pointwise and local-neighborhood predicates
  for the Briot–Bouquet binomial equation $(u')^k = R(u)$.
* `Papers.arxiv_2208_04470.SatisfiesSchwarzianODEAt`: pointwise predicate for the autonomous
  Schwarzian equation $\{u; z\}^p = R(u)$.
* `Papers.arxiv_2208_04470.satisfiesBinomialODEAt_homography`: form-invariance of Briot–Bouquet
  binomial equations under homographic transformations (`main.tex:175`).
* `Papers.arxiv_2208_04470.satisfiesSchwarzianODEAt_homography`: form-invariance of autonomous
  Schwarzian equations under homographic transformations (`main.tex:187-198`).
* `Papers.arxiv_2208_04470.schwarzian_of_binomial_ode`: explicit formula for `TauCeti.schwarzian`
  along any analytic solution of $(u')^k = R(u)$.
* `Papers.arxiv_2208_04470.schwarzian_pow_of_binomial_ode_even`,
  `Papers.arxiv_2208_04470.schwarzian_pow_of_binomial_ode`: autonomous Schwarzian equations
  $\{u; z\}^p = \widetilde{R}(u)$ deduced from $(u')^{2p} = R(u)$ and $(u')^k = R(u)$.
* `Papers.arxiv_2208_04470.ishizakiCanonicalRHS1` ..
  `Papers.arxiv_2208_04470.ishizakiCanonicalRHS6`: the six canonical rational functions of list
   (`main.tex:209-226`).
* `Papers.arxiv_2208_04470.briotBouquetBinomialRHS1` ..
  `Papers.arxiv_2208_04470.briotBouquetBinomialRHS4`: the four elliptic Briot–Bouquet binomial
  right-hand sides (`main.tex:170-179`).
* `Papers.arxiv_2208_04470.secondCanonicalRHS1` ..
  `Papers.arxiv_2208_04470.secondCanonicalRHS6` (plus literal compiled variants
  `secondCanonicalRHS3Compiled` and `secondCanonicalRHS5Compiled`): the second canonical list
   (`main.tex:299-323`).

## Source correspondence

* ,  (`main.tex:170-175`) ↔
  `SatisfiesBinomialODEAt`, `SatisfiesBinomialODEOnNhd`, `satisfiesBinomialODEAt_homography`
*  (`main.tex:190-198`) ↔
  `SatisfiesSchwarzianODEAt`, `schwarzian_eq_order3_formula`,
  `satisfiesSchwarzianODEAt_homography`
*  (`main.tex:205-230`) ↔
  `ishizakiCanonicalRHS1` .. `ishizakiCanonicalRHS6`
*  (`main.tex:295-326`) ↔
  `secondCanonicalRHS1` .. `secondCanonicalRHS6`, `secondCanonicalRHS3Compiled`,
  `secondCanonicalRHS5Compiled`

## Formalization Notes

In  (`main.tex:307` and `main.tex:315`), the compiled LaTeX equations
for $u = \wp^2(z, g_2, 0)$ and $u = a / \sinh(a z)$ omit the exponent $2$ on the numerator factor
$(80 u^2 - 24 g_2 u + 5 g_2^2)$ and the factor $2$ in the denominator $2(u^2 + a^2)$, respectively.
Both the repaired right-hand sides (`secondCanonicalRHS3`, `secondCanonicalRHS5`)
and the literal compiled right-hand sides (`secondCanonicalRHS3Compiled`,
`secondCanonicalRHS5Compiled`) are defined here; see `CanonicalSchwarzianLists.lean` and
`README.md#formalization-notes` for the formal proofs and counterexamples.
-/

public section

namespace Papers.arxiv_2208_04470

open Filter Topology

/-! ### Homographic (Möbius) transformations -/

/-- A homographic (Möbius) transformation $u \mapsto \frac{a u + b}{c u + d}$ on $\mathbb{C}$. -/
noncomputable def homography (a b c d u : ℂ) : ℂ :=
  (a * u + b) / (c * u + d)

theorem homography_def (a b c d u : ℂ) :
    homography a b c d u = (a * u + b) / (c * u + d) := by rfl

@[simp]
theorem homography_apply (a b c d u : ℂ) :
    homography a b c d u = (a * u + b) / (c * u + d) := by rfl

/-- The inverse homographic transformation $v \mapsto \frac{d v - b}{-c v + a}$ associated with
`homography a b c d`. -/
noncomputable def invHomography (a b c d v : ℂ) : ℂ :=
  (d * v - b) / (-c * v + a)

theorem invHomography_def (a b c d v : ℂ) :
    invHomography a b c d v = (d * v - b) / (-c * v + a) := by rfl

@[simp]
theorem invHomography_apply (a b c d v : ℂ) :
    invHomography a b c d v = (d * v - b) / (-c * v + a) := by rfl

/-- Evaluating `invHomography a b c d` at `v = homography a b c d u` recovers `u` whenever
`a * d - b * c ≠ 0` and `c * u + d ≠ 0`. -/
theorem invHomography_homography {a b c d u : ℂ} (hdet : a * d - b * c ≠ 0)
    (hden : c * u + d ≠ 0) :
    invHomography a b c d (homography a b c d u) = u := by
  have h1 : d * ((a * u + b) / (c * u + d)) - b = u * (a * d - b * c) / (c * u + d) := by
    rw [eq_div_iff hden]
    linear_combination d * div_mul_cancel₀ (a * u + b) hden
  have h2 : -c * ((a * u + b) / (c * u + d)) + a = (a * d - b * c) / (c * u + d) := by
    rw [eq_div_iff hden]
    linear_combination -c * div_mul_cancel₀ (a * u + b) hden
  rw [invHomography_apply, homography_apply, h1, h2, div_div_div_cancel_right₀ hden,
    mul_div_cancel_right₀ u hdet]

/-- Evaluating `homography a b c d` at `u = invHomography a b c d v` recovers `v` whenever
`a * d - b * c ≠ 0` and `-c * v + a ≠ 0`. -/
theorem homography_invHomography {a b c d v : ℂ} (hdet : a * d - b * c ≠ 0)
    (hden : -c * v + a ≠ 0) :
    homography a b c d (invHomography a b c d v) = v := by
  have h1 : a * ((d * v - b) / (-c * v + a)) + b = v * (a * d - b * c) / (-c * v + a) := by
    rw [eq_div_iff hden]
    linear_combination a * div_mul_cancel₀ (d * v - b) hden
  have h2 : c * ((d * v - b) / (-c * v + a)) + d = (a * d - b * c) / (-c * v + a) := by
    rw [eq_div_iff hden]
    linear_combination c * div_mul_cancel₀ (d * v - b) hden
  rw [homography_apply, invHomography_apply, h1, h2, div_div_div_cancel_right₀ hden,
    mul_div_cancel_right₀ v hdet]

/-- If `v = homography a b c d u` with `c * u + d ≠ 0`, then
`-c * v + a = (a * d - b * c) / (c * u + d)`. -/
theorem neg_mul_homography_add {a b c d u : ℂ} (hden : c * u + d ≠ 0) :
    -c * homography a b c d u + a = (a * d - b * c) / (c * u + d) := by
  rw [homography_apply, eq_div_iff hden]
  linear_combination -c * div_mul_cancel₀ (a * u + b) hden

/-- Derivative of a homographic composition `z ↦ homography a b c d (u z)` at a point `z` where
`u` is differentiable and `c * u z + d ≠ 0`. -/
theorem hasDerivAt_homography_comp {a b c d : ℂ} {u : ℂ → ℂ} {z u' : ℂ}
    (hu : HasDerivAt u u' z) (hden : c * u z + d ≠ 0) :
    HasDerivAt (fun w ↦ homography a b c d (u w))
      ((a * d - b * c) * u' / (c * u z + d) ^ 2) z := by
  have hnum : HasDerivAt (fun w ↦ a * u w + b) (a * u') z := by
    simpa using (hu.const_mul a).add_const b
  have hden' : HasDerivAt (fun w ↦ c * u w + d) (c * u') z := by
    simpa using (hu.const_mul c).add_const d
  have hdiv : HasDerivAt (fun w ↦ (a * u w + b) / (c * u w + d))
      ((a * u' * (c * u z + d) - (a * u z + b) * (c * u')) / (c * u z + d) ^ 2) z :=
    hnum.div hden' hden
  have hval : (a * u' * (c * u z + d) - (a * u z + b) * (c * u')) / (c * u z + d) ^ 2 =
      (a * d - b * c) * u' / (c * u z + d) ^ 2 := by ring
  rw [hval] at hdiv
  simpa only [homography_def] using hdiv

/-- Pointwise `deriv` formula for `z ↦ homography a b c d (u z)`. -/
theorem deriv_homography_comp {a b c d : ℂ} {u : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℂ u z) (hden : c * u z + d ≠ 0) :
    deriv (fun w ↦ homography a b c d (u w)) z =
      (a * d - b * c) * deriv u z / (c * u z + d) ^ 2 :=
  (hasDerivAt_homography_comp hu.hasDerivAt hden).deriv

/-! ### First-order Briot–Bouquet binomial ODEs and homographic form-invariance -/

/-- Pointwise predicate for the first-order Briot–Bouquet binomial differential equation
$(u'(z))^k = R(u(z))$ (, , `main.tex:170-174`). -/
def SatisfiesBinomialODEAt (k : ℕ) (R : ℂ → ℂ) (u : ℂ → ℂ) (z : ℂ) : Prop :=
  deriv u z ^ k = R (u z)

theorem satisfiesBinomialODEAt_def (k : ℕ) (R : ℂ → ℂ) (u : ℂ → ℂ) (z : ℂ) :
    SatisfiesBinomialODEAt k R u z ↔ deriv u z ^ k = R (u z) := by rfl

@[simp]
theorem satisfiesBinomialODEAt_iff (k : ℕ) (R : ℂ → ℂ) (u : ℂ → ℂ) (z : ℂ) :
    SatisfiesBinomialODEAt k R u z ↔ deriv u z ^ k = R (u z) := by rfl

/-- Local-neighborhood predicate for the first-order Briot–Bouquet binomial differential equation
$(u'(w))^k = R(u(w))$ near $z$. -/
def SatisfiesBinomialODEOnNhd (k : ℕ) (R : ℂ → ℂ) (u : ℂ → ℂ) (z : ℂ) : Prop :=
  ∀ᶠ w in 𝓝 z, deriv u w ^ k = R (u w)

theorem satisfiesBinomialODEOnNhd_def (k : ℕ) (R : ℂ → ℂ) (u : ℂ → ℂ) (z : ℂ) :
    SatisfiesBinomialODEOnNhd k R u z ↔ ∀ᶠ w in 𝓝 z, deriv u w ^ k = R (u w) := by rfl

@[simp]
theorem satisfiesBinomialODEOnNhd_iff (k : ℕ) (R : ℂ → ℂ) (u : ℂ → ℂ) (z : ℂ) :
    SatisfiesBinomialODEOnNhd k R u z ↔ ∀ᶠ w in 𝓝 z, deriv u w ^ k = R (u w) := by rfl

theorem SatisfiesBinomialODEOnNhd.self_of_nhds {k : ℕ} {R u : ℂ → ℂ} {z : ℂ}
    (h : SatisfiesBinomialODEOnNhd k R u z) :
    SatisfiesBinomialODEAt k R u z :=
  Filter.Eventually.self_of_nhds h

/-- Transformed right-hand side of a first-order Briot–Bouquet binomial equation $(u')^k = R(u)$
under the homographic change of dependent variable $v = \frac{a u + b}{c u + d}$:
$\widetilde{R}(v) = \frac{(-c v + a)^{2k}}{(a d - b c)^k}
  R\left(\frac{d v - b}{-c v + a}\right)$. -/
noncomputable def transformedBinomialRHS (a b c d : ℂ) (k : ℕ) (R : ℂ → ℂ) (v : ℂ) : ℂ :=
  ((-c * v + a) ^ 2 / (a * d - b * c)) ^ k * R (invHomography a b c d v)

theorem transformedBinomialRHS_def (a b c d : ℂ) (k : ℕ) (R : ℂ → ℂ) (v : ℂ) :
    transformedBinomialRHS a b c d k R v =
      ((-c * v + a) ^ 2 / (a * d - b * c)) ^ k * R (invHomography a b c d v) := by rfl

@[simp]
theorem transformedBinomialRHS_apply (a b c d : ℂ) (k : ℕ) (R : ℂ → ℂ) (v : ℂ) :
    transformedBinomialRHS a b c d k R v =
      ((-c * v + a) ^ 2 / (a * d - b * c)) ^ k * R (invHomography a b c d v) := by rfl

/-- **Form-invariance of first-order Briot–Bouquet binomial ODEs under homographies**
(`main.tex:175`): if $u$ is differentiable at $z$ with $c u(z) + d \ne 0$ and $a d - b c \ne 0$,
then $u$ satisfies $(u'(z))^k = R(u(z))$ if and only if its homographic transform
$v(w) = \frac{a u(w) + b}{c u(w) + d}$ satisfies $(v'(z))^k = \widetilde{R}(v(z))$ with
$\widetilde{R} = \text{transformedBinomialRHS } a\ b\ c\ d\ k\ R$. -/
theorem satisfiesBinomialODEAt_homography {a b c d : ℂ} {k : ℕ} {R u : ℂ → ℂ} {z : ℂ}
    (hdet : a * d - b * c ≠ 0) (hu : DifferentiableAt ℂ u z) (hden : c * u z + d ≠ 0) :
    SatisfiesBinomialODEAt k (transformedBinomialRHS a b c d k R)
        (fun w ↦ homography a b c d (u w)) z ↔
      SatisfiesBinomialODEAt k R u z := by
  simp only [satisfiesBinomialODEAt_iff, transformedBinomialRHS_apply]
  rw [deriv_homography_comp hu hden, invHomography_homography hdet hden,
    neg_mul_homography_add hden]
  have hfac : (((a * d - b * c) / (c * u z + d)) ^ 2 / (a * d - b * c)) ≠ 0 := by
    have h1 : (a * d - b * c) / (c * u z + d) ≠ 0 := div_ne_zero hdet hden
    exact div_ne_zero (pow_ne_zero 2 h1) hdet
  have hpow :
      ((a * d - b * c) * deriv u z / (c * u z + d) ^ 2) ^ k =
        (((a * d - b * c) / (c * u z + d)) ^ 2 / (a * d - b * c)) ^ k * deriv u z ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp [hdet, hden]
  rw [hpow]
  exact mul_right_inj' (pow_ne_zero k hfac)

/-! ### Autonomous Schwarzian ODEs and homographic form-invariance -/

/-- Pointwise predicate for the autonomous Schwarzian differential equation
$\{u; z\}^p = R(u(z))$ (, `main.tex:190-198`),
stated in terms of the canonical Schwarzian derivative `TauCeti.schwarzian`. -/
def SatisfiesSchwarzianODEAt (p : ℕ) (R : ℂ → ℂ) (u : ℂ → ℂ) (z : ℂ) : Prop :=
  TauCeti.schwarzian u z ^ p = R (u z)

theorem satisfiesSchwarzianODEAt_def (p : ℕ) (R : ℂ → ℂ) (u : ℂ → ℂ) (z : ℂ) :
    SatisfiesSchwarzianODEAt p R u z ↔ TauCeti.schwarzian u z ^ p = R (u z) := by rfl

@[simp]
theorem satisfiesSchwarzianODEAt_iff (p : ℕ) (R : ℂ → ℂ) (u : ℂ → ℂ) (z : ℂ) :
    SatisfiesSchwarzianODEAt p R u z ↔ TauCeti.schwarzian u z ^ p = R (u z) := by rfl

/-- Compatibility of `TauCeti.schwarzian` with the paper's third-order formula
$\{u; z\} = \frac{u'''}{u'} - \frac{3}{2}\left(\frac{u''}{u'}\right)^2$
(, `main.tex:195`). -/
theorem schwarzian_eq_order3_formula (u : ℂ → ℂ) (z : ℂ) :
    TauCeti.schwarzian u z =
      iteratedDeriv 3 u z / deriv u z - 3 / 2 * (iteratedDeriv 2 u z / deriv u z) ^ 2 :=
  TauCeti.schwarzian_eq_div_sub_sq u z

/-- **Form-invariance of autonomous Schwarzian ODEs under homographies** (`main.tex:187-198`):
if $u$ is analytic at $z$ with $c u(z) + d \ne 0$ and $a d - b c \ne 0$, then $u$ satisfies
$\{u; z\}^p = R(u(z))$ if and only if its homographic transform
$v(w) = \frac{a u(w) + b}{c u(w) + d}$ satisfies
$\{v; z\}^p = R(\text{invHomography } a\ b\ c\ d\ (v(z)))$. -/
theorem satisfiesSchwarzianODEAt_homography {a b c d : ℂ} {p : ℕ} {R u : ℂ → ℂ} {z : ℂ}
    (hdet : a * d - b * c ≠ 0) (hu : AnalyticAt ℂ u z) (hden : c * u z + d ≠ 0) :
    SatisfiesSchwarzianODEAt p (fun v ↦ R (invHomography a b c d v))
        (fun w ↦ homography a b c d (u w)) z ↔
      SatisfiesSchwarzianODEAt p R u z := by
  simp only [satisfiesSchwarzianODEAt_iff]
  have hmoeb : TauCeti.schwarzian (fun w ↦ homography a b c d (u w)) z =
      TauCeti.schwarzian u z :=
    TauCeti.schwarzian_moebius hdet hu hden
  rw [hmoeb, invHomography_homography hdet hden]

/-! ### General reduction from Briot–Bouquet binomial ODEs to autonomous Schwarzian ODEs -/

/-- **General reduction from first-order Briot–Bouquet binomial ODEs to the Schwarzian derivative**
(`main.tex:249-256`): if $u$ is analytic at $z$ with $u'(z) \ne 0$, $R$ is analytic at $u(z)$, and
$u$ satisfies $(u'(w))^k = R(u(w))$ ($k \ge 1$) on a neighborhood of $z$, then
$$ \{u; z\} = \frac{2 k R(u(z)) R''(u(z)) - (2 k - 1) R'(u(z))^2}{2 k^2 R(u(z))^2} (u'(z))^2. $$ -/
theorem schwarzian_of_binomial_ode {u R : ℂ → ℂ} {k : ℕ} {z : ℂ} (hk : k ≠ 0)
    (hu : AnalyticAt ℂ u z) (hdu : deriv u z ≠ 0) (hR : AnalyticAt ℂ R (u z))
    (hode : SatisfiesBinomialODEOnNhd k R u z) :
    TauCeti.schwarzian u z =
      (2 * (k : ℂ) * R (u z) * deriv (deriv R) (u z) -
          (2 * (k : ℂ) - 1) * deriv R (u z) ^ 2) /
        (2 * (k : ℂ) ^ 2 * R (u z) ^ 2) * deriv u z ^ 2 := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hode_ev : (fun w ↦ deriv u w ^ k) =ᶠ[𝓝 z] (fun w ↦ R (u w)) := hode
  have h1 : deriv u z ^ k = R (u z) := hode_ev.self_of_nhds
  have hR_ne : R (u z) ≠ 0 := h1 ▸ pow_ne_zero k hdu
  have hd2_ev : (fun w ↦ (k : ℂ) * R (u w) * deriv (deriv u) w) =ᶠ[𝓝 z]
      (fun w ↦ deriv R (u w) * deriv u w ^ 2) := by
    filter_upwards [hode_ev, hode_ev.deriv, hu.eventually_analyticAt,
      hu.continuousAt.eventually hR.eventually_analyticAt] with w hw hdw huw hRw
    have hlhs : deriv (fun y ↦ deriv u y ^ k) w =
        (k : ℂ) * deriv u w ^ (k - 1) * deriv (deriv u) w := by
      have h := huw.deriv.differentiableAt.hasDerivAt.pow k
      simpa [Pi.pow_def] using h.deriv
    have hrhs : deriv (fun y ↦ R (u y)) w = deriv R (u w) * deriv u w :=
      (hRw.differentiableAt.hasDerivAt.comp w huw.differentiableAt.hasDerivAt).deriv
    rw [hlhs, hrhs] at hdw
    have hmul : ((k : ℂ) * deriv u w ^ (k - 1) * deriv (deriv u) w) * deriv u w =
        (deriv R (u w) * deriv u w) * deriv u w :=
      congrArg (fun t ↦ t * deriv u w) hdw
    have hpow : deriv u w ^ (k - 1) * deriv u w = R (u w) := by
      rw [pow_sub_one_mul hk, hw]
    linear_combination (deriv (deriv u) w * (k : ℂ)) * (-hpow) + hmul
  have hd2 : (k : ℂ) * R (u z) * deriv (deriv u) z = deriv R (u z) * deriv u z ^ 2 :=
    hd2_ev.self_of_nhds
  have hd3_raw : deriv (fun w ↦ (k : ℂ) * R (u w) * deriv (deriv u) w) z =
      deriv (fun w ↦ deriv R (u w) * deriv u w ^ 2) z :=
    hd2_ev.deriv.self_of_nhds
  have hlhs3 : deriv (fun w ↦ (k : ℂ) * R (u w) * deriv (deriv u) w) z =
      (k : ℂ) * (deriv R (u z) * deriv u z) * deriv (deriv u) z +
        (k : ℂ) * R (u z) * deriv (deriv (deriv u)) z := by
    have hA : HasDerivAt (fun w ↦ (k : ℂ) * R (u w))
        ((k : ℂ) * (deriv R (u z) * deriv u z)) z :=
      (hR.differentiableAt.hasDerivAt.comp z hu.differentiableAt.hasDerivAt).const_mul (k : ℂ)
    have hB : HasDerivAt (deriv (deriv u)) (deriv (deriv (deriv u)) z) z :=
      hu.deriv.deriv.differentiableAt.hasDerivAt
    exact (hA.mul hB).deriv
  have hrhs3 : deriv (fun w ↦ deriv R (u w) * deriv u w ^ 2) z =
      (deriv (deriv R) (u z) * deriv u z) * deriv u z ^ 2 +
        deriv R (u z) * (2 * deriv u z * deriv (deriv u) z) := by
    have hA : HasDerivAt (fun w ↦ deriv R (u w))
        (deriv (deriv R) (u z) * deriv u z) z :=
      hR.deriv.differentiableAt.hasDerivAt.comp z hu.differentiableAt.hasDerivAt
    have hdu_hd : HasDerivAt (deriv u) (deriv (deriv u) z) z :=
      hu.deriv.differentiableAt.hasDerivAt
    have hB : HasDerivAt (fun w ↦ deriv u w ^ 2)
        (2 * deriv u z * deriv (deriv u) z) z := by
      have hB0 : HasDerivAt (fun w ↦ deriv u w * deriv u w)
          (deriv (deriv u) z * deriv u z + deriv u z * deriv (deriv u) z) z :=
        hdu_hd.mul hdu_hd
      have hsq : (fun w ↦ deriv u w ^ 2) = (fun w ↦ deriv u w * deriv u w) := by
        ext w
        ring
      have hval : deriv (deriv u) z * deriv u z + deriv u z * deriv (deriv u) z =
          2 * deriv u z * deriv (deriv u) z := by ring
      rw [hsq, ← hval]
      exact hB0
    exact (hA.mul hB).deriv
  rw [hlhs3, hrhs3] at hd3_raw
  have hu2 : deriv (deriv u) z =
      deriv R (u z) * deriv u z ^ 2 / ((k : ℂ) * R (u z)) := by
    rw [eq_div_iff (mul_ne_zero hkC hR_ne)]
    linear_combination hd2
  have hu3 : deriv (deriv (deriv u)) z =
      ((k : ℂ) * R (u z) * deriv (deriv R) (u z) +
          (2 - (k : ℂ)) * deriv R (u z) ^ 2) * deriv u z ^ 3 /
        ((k : ℂ) ^ 2 * R (u z) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hkC) (pow_ne_zero 2 hR_ne))]
    linear_combination (k : ℂ) * R (u z) * hd3_raw -
      ((k : ℂ) - 2) * deriv R (u z) * deriv u z * hd2
  rw [TauCeti.schwarzian_eq_div_sub_sq,
    show iteratedDeriv 3 u z = deriv (deriv (deriv u)) z by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one],
    show iteratedDeriv 2 u z = deriv (deriv u) z by
      rw [iteratedDeriv_succ, iteratedDeriv_one],
    hu3, hu2]
  field_simp [hkC, hR_ne, hdu]
  ring

/-- **Even-exponent autonomous Schwarzian reduction**: if $u$ is analytic at $z$ with $u'(z) \ne 0$,
$R$ is analytic at $u(z)$, and $u$ satisfies $(u'(w))^{2p} = R(u(w))$ ($p \ge 1$) on a
neighborhood of $z$, then
$$ \{u; z\}^p = \left(\frac{4 p R(u(z)) R''(u(z)) - (4 p - 1) R'(u(z))^2}{8 p^2}\right)^p
  R(u(z))^{1 - 2p}. $$ -/
theorem schwarzian_pow_of_binomial_ode_even {u R : ℂ → ℂ} {p : ℕ} {z : ℂ} (hp : p ≠ 0)
    (hu : AnalyticAt ℂ u z) (hdu : deriv u z ≠ 0) (hR : AnalyticAt ℂ R (u z))
    (hode : SatisfiesBinomialODEOnNhd (2 * p) R u z) :
    TauCeti.schwarzian u z ^ p =
      ((4 * (p : ℂ) * R (u z) * deriv (deriv R) (u z) -
          (4 * (p : ℂ) - 1) * deriv R (u z) ^ 2) ^ p) /
        ((8 * (p : ℂ) ^ 2) ^ p * R (u z) ^ (2 * p - 1)) := by
  have hk : 2 * p ≠ 0 := mul_ne_zero two_ne_zero hp
  have hode_ev : (fun w ↦ deriv u w ^ (2 * p)) =ᶠ[𝓝 z] (fun w ↦ R (u w)) := hode
  have h1 : (deriv u z ^ 2) ^ p = R (u z) := by
    rw [← pow_mul]
    exact hode_ev.self_of_nhds
  have hR_ne : R (u z) ≠ 0 := by
    rw [← h1]
    exact pow_ne_zero p (pow_ne_zero 2 hdu)
  have hS := schwarzian_of_binomial_ode hk hu hdu hR hode
  have hpow : TauCeti.schwarzian u z ^ p =
      ((2 * ((2 * p : ℕ) : ℂ) * R (u z) * deriv (deriv R) (u z) -
          (2 * ((2 * p : ℕ) : ℂ) - 1) * deriv R (u z) ^ 2) /
        (2 * ((2 * p : ℕ) : ℂ) ^ 2 * R (u z) ^ 2) * deriv u z ^ 2) ^ p :=
    congrArg (fun t : ℂ ↦ t ^ p) hS
  rw [mul_pow, div_pow, h1] at hpow
  rw [hpow]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hpow_split : (R (u z) ^ 2) ^ p = R (u z) ^ (2 * p - 1) * R (u z) := by
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have h8 : (2 * ((2 * p : ℕ) : ℂ) ^ 2) = 8 * (p : ℂ) ^ 2 := by
    push_cast
    ring
  have h4 : (2 * ((2 * p : ℕ) : ℂ)) = 4 * (p : ℂ) := by
    push_cast
    ring
  rw [h4, h8, mul_pow, hpow_split]
  field_simp [hpC, hR_ne]

/-- **General-exponent autonomous Schwarzian reduction**: if $u$ is analytic at $z$ with
$u'(z) \ne 0$, $R$ is analytic at $u(z)$, and $u$ satisfies $(u'(w))^k = R(u(w))$ ($k \ge 1$) on a
neighborhood of $z$, then
$$ \{u; z\}^k = \left(\frac{2 k R(u(z)) R''(u(z)) - (2 k - 1) R'(u(z))^2}{2 k^2}\right)^k
  \frac{1}{R(u(z))^{2k - 2}}. $$ -/
theorem schwarzian_pow_of_binomial_ode {u R : ℂ → ℂ} {k : ℕ} {z : ℂ} (hk : k ≠ 0)
    (hu : AnalyticAt ℂ u z) (hdu : deriv u z ≠ 0) (hR : AnalyticAt ℂ R (u z))
    (hode : SatisfiesBinomialODEOnNhd k R u z) :
    TauCeti.schwarzian u z ^ k =
      ((2 * (k : ℂ) * R (u z) * deriv (deriv R) (u z) -
          (2 * (k : ℂ) - 1) * deriv R (u z) ^ 2) ^ k) /
        ((2 * (k : ℂ) ^ 2) ^ k * R (u z) ^ (2 * k - 2)) := by
  have hode_ev : (fun w ↦ deriv u w ^ k) =ᶠ[𝓝 z] (fun w ↦ R (u w)) := hode
  have h0 : deriv u z ^ k = R (u z) := hode_ev.self_of_nhds
  have h1 : (deriv u z ^ 2) ^ k = R (u z) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, h0]
  have hR_ne : R (u z) ≠ 0 := by
    rw [← h0]
    exact pow_ne_zero k hdu
  have hS := schwarzian_of_binomial_ode hk hu hdu hR hode
  have hpow : TauCeti.schwarzian u z ^ k =
      ((2 * (k : ℂ) * R (u z) * deriv (deriv R) (u z) -
          (2 * (k : ℂ) - 1) * deriv R (u z) ^ 2) /
        (2 * (k : ℂ) ^ 2 * R (u z) ^ 2) * deriv u z ^ 2) ^ k :=
    congrArg (fun t : ℂ ↦ t ^ k) hS
  rw [mul_pow, div_pow, h1] at hpow
  rw [hpow]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hpow_split : (R (u z) ^ 2) ^ k = R (u z) ^ (2 * k - 2) * R (u z) ^ 2 := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [mul_pow, hpow_split]
  field_simp [hkC, hR_ne]

/-! ### First canonical list of six autonomous Schwarzian equations -/

/-- Right-hand side of equation (3)$_1$ in  (`main.tex:210-211`, type $\wp$):
$$ c \frac{(u - \sigma_1)(u - \sigma_2)(u - \sigma_3)(u - \sigma_4)}
         {(u - \tau_1)(u - \tau_2)(u - \tau_3)(u - \tau_4)}. $$ -/
noncomputable def ishizakiCanonicalRHS1 (c σ₁ σ₂ σ₃ σ₄ τ₁ τ₂ τ₃ τ₄ u : ℂ) : ℂ :=
  c * ((u - σ₁) * (u - σ₂) * (u - σ₃) * (u - σ₄)) /
    ((u - τ₁) * (u - τ₂) * (u - τ₃) * (u - τ₄))

@[simp]
theorem ishizakiCanonicalRHS1_apply (c σ₁ σ₂ σ₃ σ₄ τ₁ τ₂ τ₃ τ₄ u : ℂ) :
    ishizakiCanonicalRHS1 c σ₁ σ₂ σ₃ σ₄ τ₁ τ₂ τ₃ τ₄ u =
      c * ((u - σ₁) * (u - σ₂) * (u - σ₃) * (u - σ₄)) /
        ((u - τ₁) * (u - τ₂) * (u - τ₃) * (u - τ₄)) := by rfl

/-- Right-hand side of equation (3)$_2$ in  (`main.tex:213-214`, type $\wp'$):
$$ c \frac{(u - \sigma_1)^3 (u - \sigma_2)^3}{(u - \tau_1)^2 (u - \tau_2)^2 (u - \tau_3)^2}. $$ -/
noncomputable def ishizakiCanonicalRHS2 (c σ₁ σ₂ τ₁ τ₂ τ₃ u : ℂ) : ℂ :=
  c * ((u - σ₁) ^ 3 * (u - σ₂) ^ 3) /
    ((u - τ₁) ^ 2 * (u - τ₂) ^ 2 * (u - τ₃) ^ 2)

@[simp]
theorem ishizakiCanonicalRHS2_apply (c σ₁ σ₂ τ₁ τ₂ τ₃ u : ℂ) :
    ishizakiCanonicalRHS2 c σ₁ σ₂ τ₁ τ₂ τ₃ u =
      c * ((u - σ₁) ^ 3 * (u - σ₂) ^ 3) /
        ((u - τ₁) ^ 2 * (u - τ₂) ^ 2 * (u - τ₃) ^ 2) := by rfl

/-- Right-hand side of equation (3)$_3$ in  (`main.tex:216-217`, type $\wp^2$):
$$ c \frac{(u - \sigma_1)^2 (u - \sigma_2)^2}{(u - \tau_1)^2 (u - \tau_2) (u - \tau_3)}. $$ -/
noncomputable def ishizakiCanonicalRHS3 (c σ₁ σ₂ τ₁ τ₂ τ₃ u : ℂ) : ℂ :=
  c * ((u - σ₁) ^ 2 * (u - σ₂) ^ 2) /
    ((u - τ₁) ^ 2 * (u - τ₂) * (u - τ₃))

@[simp]
theorem ishizakiCanonicalRHS3_apply (c σ₁ σ₂ τ₁ τ₂ τ₃ u : ℂ) :
    ishizakiCanonicalRHS3 c σ₁ σ₂ τ₁ τ₂ τ₃ u =
      c * ((u - σ₁) ^ 2 * (u - σ₂) ^ 2) /
        ((u - τ₁) ^ 2 * (u - τ₂) * (u - τ₃)) := by rfl

/-- Right-hand side of equation (3)$_4$ in  (`main.tex:219-220`, type $\wp^3$):
$$ c \frac{(u - \sigma_1)^3 (u - \sigma_2)^3}{(u - \tau_1)^3 (u - \tau_2)^2 (u - \tau_3)}. $$ -/
noncomputable def ishizakiCanonicalRHS4 (c σ₁ σ₂ τ₁ τ₂ τ₃ u : ℂ) : ℂ :=
  c * ((u - σ₁) ^ 3 * (u - σ₂) ^ 3) /
    ((u - τ₁) ^ 3 * (u - τ₂) ^ 2 * (u - τ₃))

@[simp]
theorem ishizakiCanonicalRHS4_apply (c σ₁ σ₂ τ₁ τ₂ τ₃ u : ℂ) :
    ishizakiCanonicalRHS4 c σ₁ σ₂ τ₁ τ₂ τ₃ u =
      c * ((u - σ₁) ^ 3 * (u - σ₂) ^ 3) /
        ((u - τ₁) ^ 3 * (u - τ₂) ^ 2 * (u - τ₃)) := by rfl

/-- Right-hand side of equation (3)$_5$ in  (`main.tex:222-223`, type
$a / \sinh(a z)$):
$$ c \frac{(u - \sigma_1)(u - \sigma_2)}{(u - \tau_1)(u - \tau_2)}. $$ -/
noncomputable def ishizakiCanonicalRHS5 (c σ₁ σ₂ τ₁ τ₂ u : ℂ) : ℂ :=
  c * ((u - σ₁) * (u - σ₂)) / ((u - τ₁) * (u - τ₂))

@[simp]
theorem ishizakiCanonicalRHS5_apply (c σ₁ σ₂ τ₁ τ₂ u : ℂ) :
    ishizakiCanonicalRHS5 c σ₁ σ₂ τ₁ τ₂ u =
      c * ((u - σ₁) * (u - σ₂)) / ((u - τ₁) * (u - τ₂)) := by rfl

/-- Right-hand side of equation (3)$_6$ in  (`main.tex:225`, type $e^{a z}$):
the constant function $u \mapsto c$. -/
def ishizakiCanonicalRHS6 (c _u : ℂ) : ℂ := c

@[simp]
theorem ishizakiCanonicalRHS6_apply (c u : ℂ) :
    ishizakiCanonicalRHS6 c u = c := by rfl

/-! ### Four canonical elliptic Briot–Bouquet binomial ODE right-hand sides -/

/-- Right-hand side of the first elliptic Briot–Bouquet binomial ODE ($k = 2$,
$u = \wp(z, g_2, g_3)$, `main.tex:170-179`): $R_1(u) = 4 u^3 - g_2 u - g_3$. -/
def briotBouquetBinomialRHS1 (g₂ g₃ u : ℂ) : ℂ :=
  4 * u ^ 3 - g₂ * u - g₃

@[simp]
theorem briotBouquetBinomialRHS1_apply (g₂ g₃ u : ℂ) :
    briotBouquetBinomialRHS1 g₂ g₃ u = 4 * u ^ 3 - g₂ * u - g₃ := by rfl

/-- Right-hand side of the second elliptic Briot–Bouquet binomial ODE ($k = 3$,
$u = \wp'(z, 0, g_3)$, `main.tex:170-179`): $R_2(u) = \frac{27}{2} (u^2 + g_3)^2$. -/
noncomputable def briotBouquetBinomialRHS2 (g₃ u : ℂ) : ℂ :=
  27 / 2 * (u ^ 2 + g₃) ^ 2

@[simp]
theorem briotBouquetBinomialRHS2_apply (g₃ u : ℂ) :
    briotBouquetBinomialRHS2 g₃ u = 27 / 2 * (u ^ 2 + g₃) ^ 2 := by rfl

/-- Right-hand side of the third elliptic Briot–Bouquet binomial ODE ($k = 4$,
$u = \wp^2(z, g_2, 0)$, `main.tex:170-179`):
$R_3(u) = 256 (u - g_2 / 4)^2 u^3 = 16 u^3 (4 u - g_2)^2$. -/
def briotBouquetBinomialRHS3 (g₂ u : ℂ) : ℂ :=
  16 * u ^ 3 * (4 * u - g₂) ^ 2

@[simp]
theorem briotBouquetBinomialRHS3_apply (g₂ u : ℂ) :
    briotBouquetBinomialRHS3 g₂ u = 16 * u ^ 3 * (4 * u - g₂) ^ 2 := by rfl

/-- Right-hand side of the fourth elliptic Briot–Bouquet binomial ODE ($k = 6$,
$u = \wp^3(z, 0, g_3)$, `main.tex:170-179`):
$R_4(u) = 46656 (u - g_3 / 4)^3 u^4 = 729 u^4 (4 u - g_3)^3$. -/
def briotBouquetBinomialRHS4 (g₃ u : ℂ) : ℂ :=
  729 * u ^ 4 * (4 * u - g₃) ^ 3

@[simp]
theorem briotBouquetBinomialRHS4_apply (g₃ u : ℂ) :
    briotBouquetBinomialRHS4 g₃ u = 729 * u ^ 4 * (4 * u - g₃) ^ 3 := by rfl

/-! ### Second canonical list of six autonomous Schwarzian equations -/

/-- Right-hand side of equation (8)$_1$ in  (`main.tex:299`,
$u = \wp(z, g_2, g_3)$, $p = 1$):
$$ -\frac{3}{8} \frac{(4 u^2 + g_2)^2 + 32 g_3 u}{4 u^3 - g_2 u - g_3}. $$ -/
noncomputable def secondCanonicalRHS1 (g₂ g₃ u : ℂ) : ℂ :=
  -(3 / 8) * ((4 * u ^ 2 + g₂) ^ 2 + 32 * g₃ * u) / (4 * u ^ 3 - g₂ * u - g₃)

@[simp]
theorem secondCanonicalRHS1_apply (g₂ g₃ u : ℂ) :
    secondCanonicalRHS1 g₂ g₃ u =
      -(3 / 8) * ((4 * u ^ 2 + g₂) ^ 2 + 32 * g₃ * u) / (4 * u ^ 3 - g₂ * u - g₃) := by rfl

/-- Right-hand side of equation (8)$_2$ in  (`main.tex:303`,
$u = \wp'(z, 0, g_3)$, $p = 3$):
$$ -16 \frac{(u^2 - 3 g_3)^3}{(u^2 + g_3)^2}. $$ -/
noncomputable def secondCanonicalRHS2 (g₃ u : ℂ) : ℂ :=
  -16 * (u ^ 2 - 3 * g₃) ^ 3 / (u ^ 2 + g₃) ^ 2

@[simp]
theorem secondCanonicalRHS2_apply (g₃ u : ℂ) :
    secondCanonicalRHS2 g₃ u = -16 * (u ^ 2 - 3 * g₃) ^ 3 / (u ^ 2 + g₃) ^ 2 := by rfl

/-- Repaired right-hand side of equation (8)$_3$ in  (`main.tex:307`,
$u = \wp^2(z, g_2, 0)$, $p = 2$), restoring the missing square on $(80 u^2 - 24 g_2 u + 5 g_2^2)$:
$$ \frac{9 (80 u^2 - 24 g_2 u + 5 g_2^2)^2}{64 u (4 u - g_2)^2}. $$ -/
noncomputable def secondCanonicalRHS3 (g₂ u : ℂ) : ℂ :=
  9 * (80 * u ^ 2 - 24 * g₂ * u + 5 * g₂ ^ 2) ^ 2 / (64 * u * (4 * u - g₂) ^ 2)

@[simp]
theorem secondCanonicalRHS3_apply (g₂ u : ℂ) :
    secondCanonicalRHS3 g₂ u =
      9 * (80 * u ^ 2 - 24 * g₂ * u + 5 * g₂ ^ 2) ^ 2 / (64 * u * (4 * u - g₂) ^ 2) := by rfl

/-- Literal compiled right-hand side of equation (8)$_3$ in  (`main.tex:307`),
where the exponent $2$ on $(80 u^2 - 24 g_2 u + 5 g_2^2)$ was omitted in transcription:
$$ \frac{9 (80 u^2 - 24 g_2 u + 5 g_2^2)}{64 u (4 u - g_2)^2}. $$ -/
noncomputable def secondCanonicalRHS3Compiled (g₂ u : ℂ) : ℂ :=
  9 * (80 * u ^ 2 - 24 * g₂ * u + 5 * g₂ ^ 2) / (64 * u * (4 * u - g₂) ^ 2)

@[simp]
theorem secondCanonicalRHS3Compiled_apply (g₂ u : ℂ) :
    secondCanonicalRHS3Compiled g₂ u =
      9 * (80 * u ^ 2 - 24 * g₂ * u + 5 * g₂ ^ 2) / (64 * u * (4 * u - g₂) ^ 2) := by rfl

/-- Right-hand side of equation (8)$_4$ in  (`main.tex:311`,
$u = \wp^3(z, 0, g_3)$, $p = 3$):
$$ -8 \frac{(35 u^2 - 10 g_3 u + 2 g_3^2)^3}{u^2 (4 u - g_3)^3}. $$ -/
noncomputable def secondCanonicalRHS4 (g₃ u : ℂ) : ℂ :=
  -8 * (35 * u ^ 2 - 10 * g₃ * u + 2 * g₃ ^ 2) ^ 3 / (u ^ 2 * (4 * u - g₃) ^ 3)

@[simp]
theorem secondCanonicalRHS4_apply (g₃ u : ℂ) :
    secondCanonicalRHS4 g₃ u =
      -8 * (35 * u ^ 2 - 10 * g₃ * u + 2 * g₃ ^ 2) ^ 3 / (u ^ 2 * (4 * u - g₃) ^ 3) := by rfl

/-- Repaired right-hand side of equation (8)$_5$ in  (`main.tex:315`,
$u = a / \sinh(a z)$, $p = 1$), restoring the missing factor $2$ in the denominator:
$$ \frac{a^2 (2 u^2 - a^2)}{2 (u^2 + a^2)}. $$ -/
noncomputable def secondCanonicalRHS5 (a u : ℂ) : ℂ :=
  a ^ 2 * (2 * u ^ 2 - a ^ 2) / (2 * (u ^ 2 + a ^ 2))

@[simp]
theorem secondCanonicalRHS5_apply (a u : ℂ) :
    secondCanonicalRHS5 a u = a ^ 2 * (2 * u ^ 2 - a ^ 2) / (2 * (u ^ 2 + a ^ 2)) := by rfl

/-- Literal compiled right-hand side of equation (8)$_5$ in  (`main.tex:315`),
where the factor $2$ in the denominator was omitted in transcription:
$$ \frac{a^2 (2 u^2 - a^2)}{u^2 + a^2}. $$ -/
noncomputable def secondCanonicalRHS5Compiled (a u : ℂ) : ℂ :=
  a ^ 2 * (2 * u ^ 2 - a ^ 2) / (u ^ 2 + a ^ 2)

@[simp]
theorem secondCanonicalRHS5Compiled_apply (a u : ℂ) :
    secondCanonicalRHS5Compiled a u = a ^ 2 * (2 * u ^ 2 - a ^ 2) / (u ^ 2 + a ^ 2) := by rfl

/-- Right-hand side of equation (8)$_6$ in  (`main.tex:323`,
$u = \frac{c_1 e^{a z} + c_2}{c_3 e^{a z} + c_4}$, $p = 1$): the constant $-a^2 / 2$. -/
noncomputable def secondCanonicalRHS6 (a _u : ℂ) : ℂ :=
  -(a ^ 2 / 2)

@[simp]
theorem secondCanonicalRHS6_apply (a u : ℂ) :
    secondCanonicalRHS6 a u = -(a ^ 2 / 2) := by rfl

end Papers.arxiv_2208_04470

end
