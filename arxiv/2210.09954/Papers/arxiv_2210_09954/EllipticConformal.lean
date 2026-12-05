module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Mitchell, Abbie Natkin, Paige
   Robertson, Marika Sullivan, Xuechen Yu, Chenxin Zhu, "Decomposition and conformal mapping
   techniques for the quadrature of nearly singular integrals", arXiv:2210.09954,
   https://arxiv.org/abs/2210.09954, DOI: https://doi.org/10.1007/s10543-023-00984-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Parameter-Convention Jacobi Elliptic Functions and Schwarz's Ellipse-to-Disk Map

Formalization in Lean with standard Lean axioms of the parameter-convention complete elliptic
integral $K(m)$, the parameter-convention Jacobi elliptic functions $\mathrm{am}(u, m)$,
$\mathrm{sn}(u, m)$, $\mathrm{cn}(u, m)$, $\mathrm{dn}(u, m)$, and Schwarz's conformal mapping
$h(t) = m^{1/4} \mathrm{sn}\!\left(\frac{2K(m)}{\pi}\arcsin t, m\right)$ in Sections 3.2.1, 4.2.2,
and 5.2.3 of William Mitchell, Abbie Natkin, Paige Robertson, Marika Sullivan, Xuechen Yu, and
Chenxin Zhu, *Decomposition and conformal mapping techniques for the quadrature of nearly singular
integrals* (`arXiv:2210.09954`).

## Main declarations

* `Papers.arxiv_2210_09954.ellipticKParam`,
  `Papers.arxiv_2210_09954.ellipticKParam_eq_integral`: complete elliptic integral
  $K(m) = \int_0^{\pi/2} (1 - m \sin^2\theta)^{-1/2}\,d\theta$ for $m < 1$.
* `Papers.arxiv_2210_09954.jacobiAmParam`, `Papers.arxiv_2210_09954.jacobiSnParam`,
  `Papers.arxiv_2210_09954.jacobiCnParam`, `Papers.arxiv_2210_09954.jacobiDnParam`:
  Jacobi amplitude and elliptic functions parameterized by $m = k^2$.
* `Papers.arxiv_2210_09954.complexArcsin`,
  `Papers.arxiv_2210_09954.complexArcsin_ofReal_eq_arcsin`: principal complex arcsine
  $-i \log(i z + (1 - z^2)^{1/2})$ and its agreement with `Real.arcsin` on $[-1, 1]$.
* `Papers.arxiv_2210_09954.schwarzMapReal`, `Papers.arxiv_2210_09954.schwarzMapDerivReal`,
  `Papers.arxiv_2210_09954.schwarzRho`: Schwarz's map $h(t)$ on $[-1, 1]$, its derivative
  $h'(t)$, and the enlarged Bernstein ellipse parameter
  $\rho = \exp\!\left(\frac{\pi K(1 - m)}{4 K(m)}\right)$.

## Source correspondence

`template.tex`:
* Section 3.2.1 (`\label{sec:permaps}`, Eqs. (8)–(12), lines 229–249): `ellipticKParam`,
  `ellipticKParam_eq_integral`, `jacobiAmParam`, `jacobiSnParam`, `jacobiCnParam`, `jacobiDnParam`,
  `hasDerivAt_jacobiAmParam`, `jacobiDnParam_sq`.
* Section 4.2.2 (Eqs. (30)–(33), lines 348–359) & Section 5.2.3 (Eqs. (46)–(48), lines 451–455):
  `complexArcsin`, `schwarzMapReal`, `schwarzMapDerivReal`, `schwarzRho`,
  `hasDerivAt_schwarzMapReal`, `one_lt_schwarzRho`.

## Formalization Notes

None in the definitions or identities of $K(m)$, $\mathrm{am}(u, m)$, $\mathrm{sn}(u, m)$,
$\mathrm{cn}(u, m)$, $\mathrm{dn}(u, m)$, or $h(t)$.
-/

public section

namespace Papers.arxiv_2210_09954

/-! ### 1. Parameter-convention complete elliptic integral $K(m)$ -/

/-- Complete elliptic integral of the first kind in parameter convention,
$K(m) = \int_0^{\pi/2} (1 - m \sin^2\theta)^{-1/2}\,d\theta$ for $m < 1$. -/
noncomputable def ellipticKParam (m : ℝ) : ℝ :=
  TauCeti.Real.ellipticKParam m

/-- Definitional unfolding of `ellipticKParam`. -/
theorem ellipticKParam_def (m : ℝ) :
    ellipticKParam m = TauCeti.Real.ellipticKParam m := by rfl

/-- At zero parameter, $K(0) = \pi / 2$. -/
@[simp]
theorem ellipticKParam_zero : ellipticKParam 0 = Real.pi / 2 := by
  rw [ellipticKParam_def, TauCeti.Real.ellipticKParam_zero]

/-- For $m \ge 0$, $K(m)$ equals Legendre's complete elliptic integral at modulus $k = \sqrt{m}$. -/
theorem ellipticKParam_eq_legendreK {m : ℝ} (hm : 0 ≤ m) :
    ellipticKParam m = TauCeti.Real.legendreK (Real.sqrt m) := by
  rw [ellipticKParam_def, TauCeti.Real.ellipticKParam_eq_legendreK hm]

/-- Quarter-period trigonometric integral representation of $K(m)$ for $m < 1$. -/
theorem ellipticKParam_eq_integral {m : ℝ} (hm : m < 1) :
    ellipticKParam m = ∫ θ in (0 : ℝ)..Real.pi / 2, 1 / Real.sqrt (1 - m * Real.sin θ ^ 2) := by
  rw [ellipticKParam_def, TauCeti.Real.ellipticKParam_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hpos : 0 < 1 - m * Real.sin θ ^ 2 := by
    have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    rcases le_or_gt m 0 with hm0 | hm0
    · have : 0 ≤ (-m) * Real.sin θ ^ 2 := mul_nonneg (neg_nonneg.mpr hm0) (sq_nonneg _)
      linarith
    · nlinarith
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hpos.le]
  norm_num

/-- For $m < 1$, $K(m) > 0$. -/
theorem ellipticKParam_pos {m : ℝ} (hm : m < 1) : 0 < ellipticKParam m := by
  rw [ellipticKParam_def]
  exact TauCeti.Real.ellipticKParam_pos hm

/-- For $0 < m < 1$, $\pi / 2 < K(m)$. -/
theorem pi_div_two_lt_ellipticKParam {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) :
    Real.pi / 2 < ellipticKParam m := by
  rw [ellipticKParam_def]
  exact TauCeti.Real.pi_div_two_lt_ellipticKParam_of_pos hm₀ hm₁

/-- $K(m)$ is strictly increasing on $(-\infty, 1)$. -/
theorem strictMonoOn_ellipticKParam : StrictMonoOn ellipticKParam (Set.Iio 1) := by
  intro a ha b hb hab
  rw [ellipticKParam_def, ellipticKParam_def]
  exact TauCeti.Real.strictMonoOn_ellipticKParam ha hb hab

/-- $K(m)$ is continuous on $(-\infty, 1)$. -/
theorem continuousOn_ellipticKParam : ContinuousOn ellipticKParam (Set.Iio 1) := by
  rw [show ellipticKParam = TauCeti.Real.ellipticKParam from funext ellipticKParam_def]
  exact TauCeti.Real.continuousOn_ellipticKParam

/-! ### 2. Parameter-convention real Jacobi functions $\mathrm{am}, \mathrm{sn}, \mathrm{cn},
$\mathrm{dn}$ -/

/-- Jacobi amplitude function $\mathrm{am}(u, m)$ in parameter convention ($m = k^2$). -/
noncomputable def jacobiAmParam (m u : ℝ) : ℝ :=
  TauCeti.Real.jacobiAm (Real.sqrt m) u

/-- Jacobi elliptic sine $\mathrm{sn}(u, m) = \sin(\mathrm{am}(u, m))$ in parameter convention. -/
noncomputable def jacobiSnParam (m u : ℝ) : ℝ :=
  TauCeti.Real.jacobiSn (Real.sqrt m) u

/-- Jacobi elliptic cosine $\mathrm{cn}(u, m) = \cos(\mathrm{am}(u, m))$ in parameter convention. -/
noncomputable def jacobiCnParam (m u : ℝ) : ℝ :=
  TauCeti.Real.jacobiCn (Real.sqrt m) u

/-- Jacobi delta amplitude $\mathrm{dn}(u, m) = \sqrt{1 - m\,\mathrm{sn}^2(u, m)}$ in parameter
convention. -/
noncomputable def jacobiDnParam (m u : ℝ) : ℝ :=
  TauCeti.Real.jacobiDn (Real.sqrt m) u

/-- Definitional unfolding of `jacobiAmParam`. -/
theorem jacobiAmParam_def (m u : ℝ) :
    jacobiAmParam m u = TauCeti.Real.jacobiAm (Real.sqrt m) u := by rfl

/-- Definitional unfolding of `jacobiSnParam`. -/
theorem jacobiSnParam_def (m u : ℝ) :
    jacobiSnParam m u = TauCeti.Real.jacobiSn (Real.sqrt m) u := by rfl

/-- Definitional unfolding of `jacobiCnParam`. -/
theorem jacobiCnParam_def (m u : ℝ) :
    jacobiCnParam m u = TauCeti.Real.jacobiCn (Real.sqrt m) u := by rfl

/-- Definitional unfolding of `jacobiDnParam`. -/
theorem jacobiDnParam_def (m u : ℝ) :
    jacobiDnParam m u = TauCeti.Real.jacobiDn (Real.sqrt m) u := by rfl

private lemma sqrt_sq_lt_one_of_mem {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    (Real.sqrt m) ^ 2 < 1 := by
  rwa [Real.sq_sqrt hm₀]

/-- $\mathrm{sn}(u, m) = \sin(\mathrm{am}(u, m))$. -/
theorem jacobiSnParam_eq_sin_jacobiAmParam (m u : ℝ) :
    jacobiSnParam m u = Real.sin (jacobiAmParam m u) := by
  rw [jacobiSnParam_def, jacobiAmParam_def, TauCeti.Real.jacobiSn_def]

/-- $\mathrm{cn}(u, m) = \cos(\mathrm{am}(u, m))$. -/
theorem jacobiCnParam_eq_cos_jacobiAmParam (m u : ℝ) :
    jacobiCnParam m u = Real.cos (jacobiAmParam m u) := by
  rw [jacobiCnParam_def, jacobiAmParam_def, TauCeti.Real.jacobiCn_def]

/-- For $0 \le m$, $\mathrm{dn}(u, m) = \sqrt{1 - m \sin^2(\mathrm{am}(u, m))}$. -/
theorem jacobiDnParam_eq_sqrt_of_nonneg {m : ℝ} (hm : 0 ≤ m) (u : ℝ) :
    jacobiDnParam m u = Real.sqrt (1 - m * Real.sin (jacobiAmParam m u) ^ 2) := by
  rw [jacobiDnParam_def, TauCeti.Real.jacobiDn_def, Real.sq_sqrt hm,
    TauCeti.Real.jacobiSn_def, jacobiAmParam_def]

/-- Inverse characterization $\mathrm{am}(u, m) = \varphi \iff F(\varphi, \sqrt{m}) = u$ for
$0 \le m < 1$. -/
theorem jacobiAmParam_eq_iff {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) {u φ : ℝ} :
    jacobiAmParam m u = φ ↔ TauCeti.Real.legendreF φ (Real.sqrt m) = u := by
  rw [jacobiAmParam_def]
  exact TauCeti.Real.jacobiAm_eq_iff (sqrt_sq_lt_one_of_mem hm₀ hm₁)

/-- $\mathrm{am}(0, m) = 0$. -/
@[simp]
theorem jacobiAmParam_zero (m : ℝ) : jacobiAmParam m 0 = 0 := by
  rw [jacobiAmParam_def, TauCeti.Real.jacobiAm_zero]

/-- $\mathrm{am}(-u, m) = -\mathrm{am}(u, m)$. -/
theorem jacobiAmParam_neg (m u : ℝ) : jacobiAmParam m (-u) = -jacobiAmParam m u := by
  rw [jacobiAmParam_def, jacobiAmParam_def, TauCeti.Real.jacobiAm_neg]

/-- Quarter-period value $\mathrm{am}(K(m), m) = \pi / 2$ for $0 \le m < 1$. -/
theorem jacobiAmParam_ellipticKParam {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    jacobiAmParam m (ellipticKParam m) = Real.pi / 2 := by
  rw [jacobiAmParam_def, ellipticKParam_eq_legendreK hm₀]
  exact TauCeti.Real.jacobiAm_legendreK (sqrt_sq_lt_one_of_mem hm₀ hm₁)

/-- Quasi-periodicity $\mathrm{am}(u + 2 K(m), m) = \mathrm{am}(u, m) + \pi$ for $0 \le m < 1$. -/
theorem jacobiAmParam_add_two_mul_ellipticKParam {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) (u : ℝ) :
    jacobiAmParam m (u + 2 * ellipticKParam m) = jacobiAmParam m u + Real.pi := by
  rw [jacobiAmParam_def, jacobiAmParam_def, ellipticKParam_eq_legendreK hm₀]
  exact TauCeti.Real.jacobiAm_add_two_mul_legendreK (sqrt_sq_lt_one_of_mem hm₀ hm₁) u

/-- Half-period value $\mathrm{am}(2 K(m), m) = \pi$ for $0 \le m < 1$. -/
theorem jacobiAmParam_two_mul_ellipticKParam {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    jacobiAmParam m (2 * ellipticKParam m) = Real.pi := by
  have h := jacobiAmParam_add_two_mul_ellipticKParam hm₀ hm₁ 0
  simpa using h

/-- For every $m$, $u \mapsto \mathrm{am}(u, m)$ is strictly increasing. -/
theorem strictMono_jacobiAmParam (m : ℝ) : StrictMono (jacobiAmParam m) := by
  intro a b hab
  rw [jacobiAmParam_def, jacobiAmParam_def]
  exact TauCeti.Real.strictMono_jacobiAm (Real.sqrt m) hab

/-- For every $m$, $u \mapsto \mathrm{am}(u, m)$ is continuous. -/
theorem continuous_jacobiAmParam (m : ℝ) : Continuous (jacobiAmParam m) := by
  have hfun : jacobiAmParam m = TauCeti.Real.jacobiAm (Real.sqrt m) :=
    funext (jacobiAmParam_def m)
  rw [hfun]
  exact TauCeti.Real.continuous_jacobiAm (Real.sqrt m)

/-- Derivative $\frac{d}{du}\mathrm{am}(u, m) = \mathrm{dn}(u, m)$ for $0 \le m < 1$. -/
theorem hasDerivAt_jacobiAmParam {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) (u : ℝ) :
    HasDerivAt (jacobiAmParam m) (jacobiDnParam m u) u := by
  have hfun : jacobiAmParam m = TauCeti.Real.jacobiAm (Real.sqrt m) :=
    funext (jacobiAmParam_def m)
  rw [hfun, jacobiDnParam_def]
  exact TauCeti.Real.hasDerivAt_jacobiAm (sqrt_sq_lt_one_of_mem hm₀ hm₁) u

/-- $\mathrm{sn}(0, m) = 0$. -/
@[simp]
theorem jacobiSnParam_zero (m : ℝ) : jacobiSnParam m 0 = 0 := by
  rw [jacobiSnParam_def, TauCeti.Real.jacobiSn_zero]

/-- $\mathrm{sn}(-u, m) = -\mathrm{sn}(u, m)$. -/
theorem jacobiSnParam_neg (m u : ℝ) : jacobiSnParam m (-u) = -jacobiSnParam m u := by
  rw [jacobiSnParam_def, jacobiSnParam_def, TauCeti.Real.jacobiSn_neg]

/-- Quarter-period value $\mathrm{sn}(K(m), m) = 1$ for $0 \le m < 1$. -/
theorem jacobiSnParam_ellipticKParam {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    jacobiSnParam m (ellipticKParam m) = 1 := by
  rw [jacobiSnParam_def, ellipticKParam_eq_legendreK hm₀]
  exact TauCeti.Real.jacobiSn_legendreK (sqrt_sq_lt_one_of_mem hm₀ hm₁)

/-- Negative quarter-period value $\mathrm{sn}(-K(m), m) = -1$ for $0 \le m < 1$. -/
theorem jacobiSnParam_neg_ellipticKParam {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    jacobiSnParam m (-ellipticKParam m) = -1 := by
  rw [jacobiSnParam_neg, jacobiSnParam_ellipticKParam hm₀ hm₁]

/-- Antiperiodicity $\mathrm{sn}(u + 2 K(m), m) = -\mathrm{sn}(u, m)$ for $0 \le m < 1$. -/
theorem jacobiSnParam_antiperiodic {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    Function.Antiperiodic (jacobiSnParam m) (2 * ellipticKParam m) := by
  intro u
  rw [jacobiSnParam_def, jacobiSnParam_def, ellipticKParam_eq_legendreK hm₀]
  exact TauCeti.Real.jacobiSn_antiperiodic (sqrt_sq_lt_one_of_mem hm₀ hm₁) u

/-- Periodicity $\mathrm{sn}(u + 4 K(m), m) = \mathrm{sn}(u, m)$ for $0 \le m < 1$. -/
theorem jacobiSnParam_periodic {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    Function.Periodic (jacobiSnParam m) (4 * ellipticKParam m) := by
  intro u
  rw [jacobiSnParam_def, jacobiSnParam_def, ellipticKParam_eq_legendreK hm₀]
  exact TauCeti.Real.jacobiSn_periodic (sqrt_sq_lt_one_of_mem hm₀ hm₁) u

/-- Derivative $\frac{d}{du}\mathrm{sn}(u, m) = \mathrm{cn}(u, m)\,\mathrm{dn}(u, m)$ for
$0 \le m < 1$. -/
theorem hasDerivAt_jacobiSnParam {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) (u : ℝ) :
    HasDerivAt (jacobiSnParam m) (jacobiCnParam m u * jacobiDnParam m u) u := by
  have hfun : jacobiSnParam m = TauCeti.Real.jacobiSn (Real.sqrt m) :=
    funext (jacobiSnParam_def m)
  rw [hfun, jacobiCnParam_def, jacobiDnParam_def]
  exact TauCeti.Real.hasDerivAt_jacobiSn (sqrt_sq_lt_one_of_mem hm₀ hm₁) u

/-- $|\mathrm{sn}(u, m)| \le 1$ for all $m, u \in \mathbb{R}$. -/
theorem abs_jacobiSnParam_le_one (m u : ℝ) : |jacobiSnParam m u| ≤ 1 := by
  rw [jacobiSnParam_eq_sin_jacobiAmParam]
  exact Real.abs_sin_le_one _

/-- Pythagorean identity $\mathrm{sn}^2(u, m) + \mathrm{cn}^2(u, m) = 1$. -/
theorem jacobiSnParam_sq_add_jacobiCnParam_sq (m u : ℝ) :
    jacobiSnParam m u ^ 2 + jacobiCnParam m u ^ 2 = 1 := by
  rw [jacobiSnParam_def, jacobiCnParam_def]
  exact TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq (Real.sqrt m) u

/-- $\mathrm{cn}(0, m) = 1$. -/
@[simp]
theorem jacobiCnParam_zero (m : ℝ) : jacobiCnParam m 0 = 1 := by
  rw [jacobiCnParam_def, TauCeti.Real.jacobiCn_zero]

/-- $\mathrm{cn}(-u, m) = \mathrm{cn}(u, m)$. -/
theorem jacobiCnParam_neg (m u : ℝ) : jacobiCnParam m (-u) = jacobiCnParam m u := by
  rw [jacobiCnParam_def, jacobiCnParam_def, TauCeti.Real.jacobiCn_neg]

/-- Quarter-period value $\mathrm{cn}(K(m), m) = 0$ for $0 \le m < 1$. -/
theorem jacobiCnParam_ellipticKParam {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    jacobiCnParam m (ellipticKParam m) = 0 := by
  rw [jacobiCnParam_def, ellipticKParam_eq_legendreK hm₀]
  exact TauCeti.Real.jacobiCn_legendreK (sqrt_sq_lt_one_of_mem hm₀ hm₁)

/-- Periodicity $\mathrm{cn}(u + 4 K(m), m) = \mathrm{cn}(u, m)$ for $0 \le m < 1$. -/
theorem jacobiCnParam_periodic {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    Function.Periodic (jacobiCnParam m) (4 * ellipticKParam m) := by
  intro u
  rw [jacobiCnParam_def, jacobiCnParam_def, ellipticKParam_eq_legendreK hm₀]
  exact TauCeti.Real.jacobiCn_periodic (sqrt_sq_lt_one_of_mem hm₀ hm₁) u

/-- Derivative $\frac{d}{du}\mathrm{cn}(u, m) = -\mathrm{sn}(u, m)\,\mathrm{dn}(u, m)$ for
$0 \le m < 1$. -/
theorem hasDerivAt_jacobiCnParam {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) (u : ℝ) :
    HasDerivAt (jacobiCnParam m) (-jacobiSnParam m u * jacobiDnParam m u) u := by
  have hfun : jacobiCnParam m = TauCeti.Real.jacobiCn (Real.sqrt m) :=
    funext (jacobiCnParam_def m)
  rw [hfun, jacobiSnParam_def, jacobiDnParam_def]
  exact TauCeti.Real.hasDerivAt_jacobiCn (sqrt_sq_lt_one_of_mem hm₀ hm₁) u

/-- $\mathrm{dn}(0, m) = 1$. -/
@[simp]
theorem jacobiDnParam_zero (m : ℝ) : jacobiDnParam m 0 = 1 := by
  rw [jacobiDnParam_def, TauCeti.Real.jacobiDn_zero]

/-- $\mathrm{dn}(-u, m) = \mathrm{dn}(u, m)$. -/
theorem jacobiDnParam_neg (m u : ℝ) : jacobiDnParam m (-u) = jacobiDnParam m u := by
  rw [jacobiDnParam_def, jacobiDnParam_def, TauCeti.Real.jacobiDn_neg]

/-- For $0 \le m < 1$, $\mathrm{dn}(u, m) > 0$ for all $u \in \mathbb{R}$. -/
theorem jacobiDnParam_pos {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) (u : ℝ) :
    0 < jacobiDnParam m u := by
  rw [jacobiDnParam_def]
  exact TauCeti.Real.jacobiDn_pos (sqrt_sq_lt_one_of_mem hm₀ hm₁) u

/-- For $0 \le m \le 1$, $\mathrm{dn}^2(u, m) = 1 - m\,\mathrm{sn}^2(u, m)$. -/
theorem jacobiDnParam_sq {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1) (u : ℝ) :
    jacobiDnParam m u ^ 2 = 1 - m * jacobiSnParam m u ^ 2 := by
  have hk : (Real.sqrt m) ^ 2 ≤ 1 := by rwa [Real.sq_sqrt hm₀]
  rw [jacobiDnParam_def, jacobiSnParam_def, TauCeti.Real.jacobiDn_sq hk u, Real.sq_sqrt hm₀]

/-- Quarter-period value $\mathrm{dn}(K(m), m) = \sqrt{1 - m}$ for $0 \le m < 1$. -/
theorem jacobiDnParam_ellipticKParam {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    jacobiDnParam m (ellipticKParam m) = Real.sqrt (1 - m) := by
  rw [jacobiDnParam_def, ellipticKParam_eq_legendreK hm₀,
    TauCeti.Real.jacobiDn_legendreK (sqrt_sq_lt_one_of_mem hm₀ hm₁), Real.sq_sqrt hm₀]

/-- Periodicity $\mathrm{dn}(u + 2 K(m), m) = \mathrm{dn}(u, m)$ for $0 \le m < 1$. -/
theorem jacobiDnParam_periodic {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    Function.Periodic (jacobiDnParam m) (2 * ellipticKParam m) := by
  intro u
  rw [jacobiDnParam_def, jacobiDnParam_def, ellipticKParam_eq_legendreK hm₀]
  exact TauCeti.Real.jacobiDn_periodic (sqrt_sq_lt_one_of_mem hm₀ hm₁) u

/-- Derivative $\frac{d}{du}\mathrm{dn}(u, m) = -m\,\mathrm{sn}(u, m)\,\mathrm{cn}(u, m)$ for
$0 \le m < 1$. -/
theorem hasDerivAt_jacobiDnParam {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) (u : ℝ) :
    HasDerivAt (jacobiDnParam m) (-m * jacobiSnParam m u * jacobiCnParam m u) u := by
  have hfun : jacobiDnParam m = TauCeti.Real.jacobiDn (Real.sqrt m) :=
    funext (jacobiDnParam_def m)
  rw [hfun, jacobiSnParam_def, jacobiCnParam_def]
  convert TauCeti.Real.hasDerivAt_jacobiDn (sqrt_sq_lt_one_of_mem hm₀ hm₁) u using 2
  rw [Real.sq_sqrt hm₀]

/-! ### 3. Complex arcsine and Schwarz's ellipse-to-disk map $h(t)$ -/

/-- Principal complex arcsine $\arcsin(z) = -i \log(i z + (1 - z^2)^{1/2})$. -/
noncomputable def complexArcsin (z : ℂ) : ℂ :=
  -Complex.I * Complex.log (Complex.I * z + (1 - z ^ 2) ^ (1 / 2 : ℂ))

/-- Definitional unfolding of `complexArcsin`. -/
theorem complexArcsin_def (z : ℂ) :
    complexArcsin z = -Complex.I * Complex.log (Complex.I * z + (1 - z ^ 2) ^ (1 / 2 : ℂ)) := by
  rfl

/-- On $[-1, 1]$, `complexArcsin` agrees with `Real.arcsin`. -/
theorem complexArcsin_ofReal_eq_arcsin {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    complexArcsin (t : ℂ) = (Real.arcsin t : ℂ) := by
  have hnonneg : 0 ≤ 1 - t ^ 2 := by
    have ht1 : -1 ≤ t := ht.1
    have ht2 : t ≤ 1 := ht.2
    nlinarith
  have hcpow : (1 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ) = (Real.sqrt (1 - t ^ 2) : ℂ) := by
    have h1 : ((1 - t ^ 2 : ℝ) : ℂ) = 1 - (t : ℂ) ^ 2 := by push_cast; ring
    have h2 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    rw [← h1, ← h2, ← Complex.ofReal_cpow hnonneg (1 / 2 : ℝ), ← Real.sqrt_eq_rpow]
  have hexp : Complex.I * (t : ℂ) + (Real.sqrt (1 - t ^ 2) : ℂ) =
      Complex.exp ((Real.arcsin t : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arcsin, Real.sin_arcsin ht.1 ht.2]
    ring
  have him := Real.arcsin_mem_Icc t
  have him_gt : -Real.pi < ((Real.arcsin t : ℂ) * Complex.I).im := by
    simpa using lt_of_lt_of_le (by linarith [Real.pi_pos]) him.1
  have him_le : ((Real.arcsin t : ℂ) * Complex.I).im ≤ Real.pi := by
    simpa using le_trans him.2 (by linarith [Real.pi_pos])
  rw [complexArcsin_def, hcpow, hexp, Complex.log_exp him_gt him_le]
  calc
    -Complex.I * ((Real.arcsin t : ℂ) * Complex.I)
        = (Real.arcsin t : ℂ) * (-Complex.I * Complex.I) := by ring
    _ = (Real.arcsin t : ℂ) * 1 := by simp
    _ = (Real.arcsin t : ℂ) := mul_one _

/-- $\arcsin(0) = 0$. -/
@[simp]
theorem complexArcsin_zero : complexArcsin 0 = 0 := by
  have h := complexArcsin_ofReal_eq_arcsin (t := 0) ⟨by norm_num, by norm_num⟩
  simpa using h

/-- $\arcsin(1) = \pi / 2$. -/
@[simp]
theorem complexArcsin_one : complexArcsin 1 = Real.pi / 2 := by
  have h := complexArcsin_ofReal_eq_arcsin (t := 1) ⟨by norm_num, by norm_num⟩
  simpa using h

/-- $\arcsin(-1) = -\pi / 2$. -/
@[simp]
theorem complexArcsin_neg_one : complexArcsin (-1) = -(Real.pi / 2) := by
  have h := complexArcsin_ofReal_eq_arcsin (t := -1) ⟨by norm_num, by norm_num⟩
  simpa using h

/-- Real restriction of Schwarz's ellipse-to-disk conformal mapping,
$h(t) = m^{1/4} \mathrm{sn}\!\left(\frac{2 K(m)}{\pi} \arcsin t, m\right)$. -/
noncomputable def schwarzMapReal (m t : ℝ) : ℝ :=
  m ^ (1 / 4 : ℝ) * jacobiSnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin t)

/-- Definitional unfolding of `schwarzMapReal`. -/
theorem schwarzMapReal_def (m t : ℝ) :
    schwarzMapReal m t =
      m ^ (1 / 4 : ℝ) * jacobiSnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin t) := by
  rfl

/-- Derivative formula for Schwarz's map $h'(t)$ on $(-1, 1)$:
$h'(t) = \frac{2 m^{1/4} K(m)}{\pi\sqrt{1 - t^2}} \mathrm{cn}(u, m)\,\mathrm{dn}(u, m)$ with
$u = \frac{2K(m)}{\pi}\arcsin t$. -/
noncomputable def schwarzMapDerivReal (m t : ℝ) : ℝ :=
  (2 * m ^ (1 / 4 : ℝ) * ellipticKParam m / (Real.pi * Real.sqrt (1 - t ^ 2))) *
    jacobiCnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin t) *
    jacobiDnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin t)

/-- Definitional unfolding of `schwarzMapDerivReal`. -/
theorem schwarzMapDerivReal_def (m t : ℝ) :
    schwarzMapDerivReal m t =
      (2 * m ^ (1 / 4 : ℝ) * ellipticKParam m / (Real.pi * Real.sqrt (1 - t ^ 2))) *
        jacobiCnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin t) *
        jacobiDnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin t) := by
  rfl

/-- Enlarged Bernstein ellipse parameter $\rho = \exp\!\left(\frac{\pi K(1 - m)}{4 K(m)}\right)$
associated with parameter $m \in (0, 1)$. -/
noncomputable def schwarzRho (m : ℝ) : ℝ :=
  Real.exp (Real.pi * ellipticKParam (1 - m) / (4 * ellipticKParam m))

/-- Definitional unfolding of `schwarzRho`. -/
theorem schwarzRho_def (m : ℝ) :
    schwarzRho m = Real.exp (Real.pi * ellipticKParam (1 - m) / (4 * ellipticKParam m)) := by
  rfl

/-- $h(0) = 0$. -/
@[simp]
theorem schwarzMapReal_zero (m : ℝ) : schwarzMapReal m 0 = 0 := by
  simp [schwarzMapReal_def]

/-- $h(1) = m^{1/4}$ for $0 \le m < 1$. -/
theorem schwarzMapReal_one {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    schwarzMapReal m 1 = m ^ (1 / 4 : ℝ) := by
  have hu : (2 * ellipticKParam m / Real.pi) * Real.arcsin 1 = ellipticKParam m := by
    rw [Real.arcsin_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  rw [schwarzMapReal_def, hu, jacobiSnParam_ellipticKParam hm₀ hm₁, mul_one]

/-- $h(-1) = -m^{1/4}$ for $0 \le m < 1$. -/
theorem schwarzMapReal_neg_one {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    schwarzMapReal m (-1) = -(m ^ (1 / 4 : ℝ)) := by
  have hu : (2 * ellipticKParam m / Real.pi) * Real.arcsin (-1) = -ellipticKParam m := by
    rw [Real.arcsin_neg_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  rw [schwarzMapReal_def, hu, jacobiSnParam_neg_ellipticKParam hm₀ hm₁, mul_neg, mul_one]

/-- For $0 \le m$, $h(t) \in [-m^{1/4}, m^{1/4}]$ for every $t \in [-1, 1]$. -/
theorem schwarzMapReal_mem_Icc {m : ℝ} (hm₀ : 0 ≤ m) {t : ℝ} (_ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    schwarzMapReal m t ∈ Set.Icc (-(m ^ (1 / 4 : ℝ))) (m ^ (1 / 4 : ℝ)) := by
  rw [schwarzMapReal_def]
  have hnonneg : 0 ≤ m ^ (1 / 4 : ℝ) := Real.rpow_nonneg hm₀ _
  have habs := abs_le.mp (abs_jacobiSnParam_le_one m
    ((2 * ellipticKParam m / Real.pi) * Real.arcsin t))
  constructor
  · nlinarith
  · nlinarith

/-- For $0 \le m < 1$ and $t \in [-1, 1]$, $|h(t)| < 1$. -/
theorem abs_schwarzMapReal_lt_one {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |schwarzMapReal m t| < 1 := by
  have hmem := schwarzMapReal_mem_Icc hm₀ ht
  have hrpow : m ^ (1 / 4 : ℝ) < 1 := Real.rpow_lt_one hm₀ hm₁ (by norm_num)
  exact abs_lt.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Derivative of Schwarz's map $h(t)$ on $(-1, 1)$ for $0 \le m < 1$. -/
theorem hasDerivAt_schwarzMapReal {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (schwarzMapReal m) (schwarzMapDerivReal m t) t := by
  have harcsin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t :=
    Real.hasDerivAt_arcsin (ne_of_gt ht.1) (ne_of_lt ht.2)
  have hu : HasDerivAt (fun x : ℝ ↦ (2 * ellipticKParam m / Real.pi) * Real.arcsin x)
      ((2 * ellipticKParam m / Real.pi) * (1 / Real.sqrt (1 - t ^ 2))) t :=
    harcsin.const_mul (2 * ellipticKParam m / Real.pi)
  have hsn : HasDerivAt (jacobiSnParam m)
      (jacobiCnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin t) *
        jacobiDnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin t))
      ((2 * ellipticKParam m / Real.pi) * Real.arcsin t) :=
    hasDerivAt_jacobiSnParam hm₀ hm₁ _
  have hcomp : HasDerivAt
      (fun x : ℝ ↦ m ^ (1 / 4 : ℝ) *
        jacobiSnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin x))
      (m ^ (1 / 4 : ℝ) *
        ((jacobiCnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin t) *
            jacobiDnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin t)) *
          ((2 * ellipticKParam m / Real.pi) * (1 / Real.sqrt (1 - t ^ 2))))) t :=
    (hsn.comp t hu).const_mul (m ^ (1 / 4 : ℝ))
  have hfun : schwarzMapReal m = fun x : ℝ ↦ m ^ (1 / 4 : ℝ) *
      jacobiSnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin x) :=
    funext (schwarzMapReal_def m)
  rw [hfun, schwarzMapDerivReal_def]
  convert hcomp using 1
  ring

/-- On $(-1, 1)$, the derivative $h'(t)$ is strictly positive for $0 < m < 1$. -/
theorem schwarzMapDerivReal_pos {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < schwarzMapDerivReal m t := by
  have harcsin_lt : Real.arcsin t < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith [ht.1]) ht.2 (le_refl 1)
  have harcsin_gt : -(Real.pi / 2) < Real.arcsin t := by
    rw [← Real.arcsin_neg_one]
    exact Real.arcsin_lt_arcsin (le_refl (-1)) ht.1 (by linarith [ht.2])
  have hK : 0 < ellipticKParam m := ellipticKParam_pos hm₁
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu_lt : (2 * ellipticKParam m / Real.pi) * Real.arcsin t < ellipticKParam m := by
    have hmul : 0 < 2 * ellipticKParam m / Real.pi := by positivity
    calc
      (2 * ellipticKParam m / Real.pi) * Real.arcsin t
          < (2 * ellipticKParam m / Real.pi) * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left harcsin_lt hmul
      _ = ellipticKParam m := by field_simp [hpi.ne']
  have hu_gt : -ellipticKParam m < (2 * ellipticKParam m / Real.pi) * Real.arcsin t := by
    have hmul : 0 < 2 * ellipticKParam m / Real.pi := by positivity
    calc
      -ellipticKParam m
          = (2 * ellipticKParam m / Real.pi) * (-(Real.pi / 2)) := by field_simp [hpi.ne']
      _ < (2 * ellipticKParam m / Real.pi) * Real.arcsin t :=
        mul_lt_mul_of_pos_left harcsin_gt hmul
  have ham_lt :
      jacobiAmParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin t) < Real.pi / 2 := by
    rw [← jacobiAmParam_ellipticKParam hm₀.le hm₁]
    exact strictMono_jacobiAmParam m hu_lt
  have ham_gt :
      -(Real.pi / 2) < jacobiAmParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin t) := by
    have hneg : jacobiAmParam m (-ellipticKParam m) = -(Real.pi / 2) := by
      rw [jacobiAmParam_neg, jacobiAmParam_ellipticKParam hm₀.le hm₁]
    rw [← hneg]
    exact strictMono_jacobiAmParam m hu_gt
  have hcn : 0 < jacobiCnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin t) := by
    rw [jacobiCnParam_eq_cos_jacobiAmParam]
    exact Real.cos_pos_of_mem_Ioo ⟨ham_gt, ham_lt⟩
  have hdn : 0 < jacobiDnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin t) :=
    jacobiDnParam_pos hm₀.le hm₁ _
  have hsq : 0 < Real.sqrt (1 - t ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    have ht1 : -1 < t := ht.1
    have ht2 : t < 1 := ht.2
    nlinarith
  have hm4 : 0 < m ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hm₀ _
  rw [schwarzMapDerivReal_def]
  positivity

/-- For $0 < m < 1$, Schwarz's map $h(t)$ is strictly increasing on $[-1, 1]$. -/
theorem strictMonoOn_schwarzMapReal {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) :
    StrictMonoOn (schwarzMapReal m) (Set.Icc (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1) ?_ ?_
  · rw [show schwarzMapReal m = fun x : ℝ ↦ m ^ (1 / 4 : ℝ) *
        jacobiSnParam m ((2 * ellipticKParam m / Real.pi) * Real.arcsin x) from
      funext (schwarzMapReal_def m)]
    have hsn_cont : Continuous (jacobiSnParam m) := by
      rw [show jacobiSnParam m = fun u ↦ Real.sin (jacobiAmParam m u) from
        funext (jacobiSnParam_eq_sin_jacobiAmParam m)]
      exact Real.continuous_sin.comp (continuous_jacobiAmParam m)
    exact (continuous_const.mul (hsn_cont.comp
      (continuous_const.mul Real.continuous_arcsin))).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_schwarzMapReal hm₀.le hm₁ hx).deriv]
    exact schwarzMapDerivReal_pos hm₀ hm₁ hx

/-- For $0 < m < 1$, the enlarged Bernstein ellipse parameter $\rho > 1$. -/
theorem one_lt_schwarzRho {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) : 1 < schwarzRho m := by
  rw [schwarzRho_def, Real.one_lt_exp_iff]
  have hK1 : 0 < ellipticKParam (1 - m) := ellipticKParam_pos (by linarith)
  have hK2 : 0 < ellipticKParam m := ellipticKParam_pos hm₁
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

end Papers.arxiv_2210_09954

end
