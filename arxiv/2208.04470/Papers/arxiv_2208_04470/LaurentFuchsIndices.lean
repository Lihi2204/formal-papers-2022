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

public import PaperLib.Analysis.Nevanlinna.Schwarzian
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2208_04470.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Laurent Series Expansions and Fuchs Indices of the Canonical Schwarzian Equations

This module formalizes the Remark (`main.tex:328-353`) and Equation (9) (,
`main.tex:335-350`) of Robert Conte, Liangwen Liao, and Chengfa Wu, *"Equivalence of two canonical
lists of elliptic functions"* (`arXiv:2208.04470v1`), on the Laurent series expansions and Fuchs
indices of the first five autonomous Schwarzian differential equations in :

$$
\left\{
\begin{array}{lll}
u = z^{-2} + \dots & \text{indices } (j + 1)(j^2 - j - 3) = 0 & (\wp), \\
u = -2 z^{-3} + \dots & \text{indices } (j + 1)(j^2 - j - 8) = 0 & (\wp'), \\
u = z^{-4} + \dots & \text{indices } (j + 1)(j^2 - j - 15) = 0 & (\wp^2), \\
u = z^{-6} + \dots & \text{indices } (j + 1)(j^2 - j - 35) = 0 & (\wp^3), \\
\dfrac{1}{u - i a} = \dfrac{2 i}{a^3} z^{-2} + \dots &
  \text{indices } (j + 1)(j^2 - j - 3) = 0 & \left(\dfrac{a}{\sinh(a z)}\right).
\end{array}
\right.
$$

## Main declarations

* `Papers.arxiv_2208_04470.weierstrassP_laurent_at_zero`,
  `Papers.arxiv_2208_04470.meromorphicOrderAt_weierstrassP_zero`,
  `Papers.arxiv_2208_04470.meromorphicTrailingCoeffAt_weierstrassP_zero`,
  `Papers.arxiv_2208_04470.tendsto_mul_sq_weierstrassP_zero`:
  Laurent decomposition, pole order $-2$, and leading coefficient $1$ of $\wp(z)$ at $z = 0$
  (`main.tex:343`).
* `Papers.arxiv_2208_04470.derivWeierstrassP_laurent_at_zero`,
  `Papers.arxiv_2208_04470.meromorphicOrderAt_derivWeierstrassP_zero`,
  `Papers.arxiv_2208_04470.meromorphicTrailingCoeffAt_derivWeierstrassP_zero`,
  `Papers.arxiv_2208_04470.tendsto_mul_cube_derivWeierstrassP_zero`:
  Laurent decomposition, pole order $-3$, and leading coefficient $-2$ of $\wp'(z)$ at $z = 0$
  (`main.tex:344`).
* `Papers.arxiv_2208_04470.meromorphicOrderAt_weierstrassP_sq_zero`,
  `Papers.arxiv_2208_04470.tendsto_mul_pow_four_weierstrassP_sq_zero`:
  pole order $-4$ and leading coefficient $1$ of $\wp(z)^2$ at $z = 0$ (`main.tex:345`).
* `Papers.arxiv_2208_04470.meromorphicOrderAt_weierstrassP_cube_zero`,
  `Papers.arxiv_2208_04470.tendsto_mul_pow_six_weierstrassP_cube_zero`:
  pole order $-6$ and leading coefficient $1$ of $\wp(z)^3$ at $z = 0$ (`main.tex:346`).
* `Papers.arxiv_2208_04470.sinh_add_pole_shift`,
  `Papers.arxiv_2208_04470.inv_divSinh_sub_ia_eq`,
  `Papers.arxiv_2208_04470.tendsto_mul_sq_inv_divSinh_sub_ia`:
  trigonometric shift identity and leading Laurent asymptotics
  $\frac{1}{u - i a} = \frac{2 i}{a^3} (z - z_0)^{-2} + \dots$ for $u(z) = \frac{a}{\sinh(a z)}$
  around $z_0 = -\frac{i \pi}{2 a}$ (`main.tex:347`).
* `Papers.arxiv_2208_04470.fuchsPoly`, `Papers.arxiv_2208_04470.fuchsPoly_factor`,
  `Papers.arxiv_2208_04470.schwarzianPerturbCoeff`,
  `Papers.arxiv_2208_04470.fuchsIndexBalance_eq_fuchsPoly`:
  first-order Schwarzian perturbation formula and universal Fuchs characteristic polynomial
  $P_q(j) = j^3 - q^2 j + 1 - q^2 = (j + 1)(j^2 - j - (q^2 - 1))$ around a pole of order $-q$.
* `Papers.arxiv_2208_04470.schwarzian_const_mul_zpow`,
  `Papers.arxiv_2208_04470.hasDerivAt_schwarzian_perturbed_pole`,
  `Papers.arxiv_2208_04470.deriv_schwarzian_perturbed_pole`:
  exact evaluation and first-order $\varepsilon$-variation of `TauCeti.schwarzian` on perturbed pole
  expansions $u_\varepsilon(w) = c_0 w^q (1 + \varepsilon w^j)$, directly realizing
  `schwarzianLeadingPole` and `schwarzianPerturbCoeff`.
* `Papers.arxiv_2208_04470.tendsto_mul_sq_secondCanonicalRHS1` ..
  `Papers.arxiv_2208_04470.tendsto_mul_sq_secondCanonicalRHS5` and
  `Papers.arxiv_2208_04470.deriv_fuchsBalance_secondCanonicalRHS1_eq_zero_iff` ..
  `Papers.arxiv_2208_04470.deriv_fuchsBalance_secondCanonicalRHS5_eq_zero_iff`:
  dominant pole asymptotics of the five canonical Schwarzian right-hand sides
  `secondCanonicalRHS1`..`5` of  and direct derivation of `fuchsPoly` from
  linearizing `TauCeti.schwarzian` against each dominant term.
* `Papers.arxiv_2208_04470.fuchsPoly_neg_two_eq_zero_iff`,
  `Papers.arxiv_2208_04470.fuchsPoly_neg_three_eq_zero_iff`,
  `Papers.arxiv_2208_04470.fuchsPoly_neg_four_eq_zero_iff`,
  `Papers.arxiv_2208_04470.fuchsPoly_neg_six_eq_zero_iff`:
  explicit root characterizations of the Fuchs index equations in
  (`main.tex:343-347`).
* `Papers.arxiv_2208_04470.irrational_fuchsIndex_wp_pos` ..
  `Papers.arxiv_2208_04470.irrational_fuchsIndex_wpCube_neg`:
  irrationality of the two non-$-1$ Fuchs indices $\frac{1 \pm \sqrt{1 + 4c}}{2}$ for
  $c \in \{3, 8, 15, 35\}$ (`main.tex:333-352`).

## Source correspondence

* Remark and  (`main.tex:328-353`) ↔ all declarations in this module.
-/

public section

namespace Papers.arxiv_2208_04470

open Filter PeriodPair Topology

/-! ### Row 1 of : Laurent behavior of $\wp(z)$ at $z = 0$ (`main.tex:343`) -/

/-- At $z \ne 0$, the Weierstrass elliptic function $\wp(z)$ decomposes into its principal part
$z^{-2}$ and the remainder $\wp[L - 0](z)$, which is analytic at $0$ and vanishes at $0$
(`main.tex:343`). -/
theorem weierstrassP_laurent_at_zero (L : PeriodPair) {z : ℂ} (hz : z ≠ 0) :
    ℘[L] z = z ^ (-2 : ℤ) + ℘[L - (0 : ℂ)] z := by
  have hsq : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hite := L.ite_eq_one_sub_sq_mul_weierstrassP 0 L.lattice.zero_mem z
  rw [ite_eq_right_iff.mpr fun h ↦ (hz h).elim] at hite
  have hmul : z ^ 2 * ℘[L] z = 1 + z ^ 2 * ℘[L - (0 : ℂ)] z := by
    linear_combination hite
  change ℘[L] z = (z ^ 2)⁻¹ + ℘[L - (0 : ℂ)] z
  rw [← mul_right_inj' hsq, mul_add, mul_inv_cancel₀ hsq, hmul]

/-- The analytic remainder $\wp[L - 0]$ in the Laurent expansion of $\wp(z)$ at $z = 0$ is
analytic at $0$ and vanishes at $0$. -/
theorem analyticAt_weierstrassP_remainder_zero (L : PeriodPair) :
    AnalyticAt ℂ ℘[L - (0 : ℂ)] 0 ∧ ℘[L - (0 : ℂ)] 0 = 0 :=
  ⟨L.analyticAt_weierstrassPExcept 0, L.weierstrassPExcept_zero 0⟩

/-- The Weierstrass elliptic function $\wp(z)$ has a double pole (`meromorphicOrderAt = -2`) at
$z = 0$ (`main.tex:343`). -/
theorem meromorphicOrderAt_weierstrassP_zero (L : PeriodPair) :
    meromorphicOrderAt ℘[L] 0 = (-2 : ℤ) :=
  L.order_weierstrassP 0 L.lattice.zero_mem

/-- The leading Laurent coefficient (`meromorphicTrailingCoeffAt`) of $\wp(z)$ at $z = 0$ is $1$
(`main.tex:343`). -/
theorem meromorphicTrailingCoeffAt_weierstrassP_zero (L : PeriodPair) :
    meromorphicTrailingCoeffAt ℘[L] 0 = 1 := by
  have hga : AnalyticAt ℂ (fun z : ℂ ↦ 1 + z ^ 2 * ℘[L - (0 : ℂ)] z) 0 := by
    have := L.analyticAt_weierstrassPExcept 0
    fun_prop
  have hg0 : (fun z : ℂ ↦ 1 + z ^ 2 * ℘[L - (0 : ℂ)] z) 0 ≠ 0 := by simp
  have hgeq : ℘[L] =ᶠ[𝓝[≠] (0 : ℂ)]
      fun z : ℂ ↦ (z - 0) ^ (-2 : ℤ) • (1 + z ^ 2 * ℘[L - (0 : ℂ)] z) := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    have hsq : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
    rw [weierstrassP_laurent_at_zero L hz, sub_zero, smul_eq_mul]
    change (z ^ 2)⁻¹ + ℘[L - (0 : ℂ)] z = (z ^ 2)⁻¹ * (1 + z ^ 2 * ℘[L - (0 : ℂ)] z)
    rw [mul_add, mul_one, inv_mul_cancel_left₀ hsq]
  simpa using hga.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg0 hgeq

/-- Near $z = 0$, $z^2 \wp(z) \to 1$, encoding $u = z^{-2} + \dots$ in
(`main.tex:343`). -/
theorem tendsto_mul_sq_weierstrassP_zero (L : PeriodPair) :
    Tendsto (fun z : ℂ ↦ z ^ 2 * ℘[L] z) (𝓝[≠] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun z : ℂ ↦ 1 + z ^ 2 * ℘[L - (0 : ℂ)] z) 0 := by
    have := (L.analyticAt_weierstrassPExcept 0).continuousAt
    fun_prop
  have hlim : Tendsto (fun z : ℂ ↦ 1 + z ^ 2 * ℘[L - (0 : ℂ)] z) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  have hsq : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  rw [weierstrassP_laurent_at_zero L hz]
  change 1 + z ^ 2 * ℘[L - (0 : ℂ)] z = z ^ 2 * ((z ^ 2)⁻¹ + ℘[L - (0 : ℂ)] z)
  rw [mul_add, mul_inv_cancel₀ hsq]

/-! ### Row 2 of : Laurent behavior of $\wp'(z)$ at $z = 0$ (`main.tex:344`) -/

/-- At $z \ne 0$, the derivative $\wp'(z)$ decomposes into its principal part $-2 z^{-3}$ and the
remainder $\wp'[L - 0](z)$, which is analytic at $0$ and vanishes at $0$ (`main.tex:344`). -/
theorem derivWeierstrassP_laurent_at_zero (L : PeriodPair) {z : ℂ} (hz : z ≠ 0) :
    ℘'[L] z = -2 * z ^ (-3 : ℤ) + ℘'[L - (0 : ℂ)] z := by
  have hcube : z ^ 3 ≠ 0 := pow_ne_zero 3 hz
  have hsub := L.derivWeierstrassPExcept_sub ⟨0, L.lattice.zero_mem⟩ z
  change ℘'[L - (0 : ℂ)] z - 2 / (z - 0) ^ 3 = ℘'[L] z at hsub
  rw [sub_zero] at hsub
  change ℘'[L] z = -2 * (z ^ 3)⁻¹ + ℘'[L - (0 : ℂ)] z
  rw [← mul_right_inj' hcube, ← hsub, div_eq_mul_inv]
  ring

/-- The analytic remainder $\wp'[L - 0]$ in the Laurent expansion of $\wp'(z)$ at $z = 0$ is
analytic at $0$ and vanishes at $0$. -/
theorem analyticAt_derivWeierstrassP_remainder_zero (L : PeriodPair) :
    AnalyticAt ℂ ℘'[L - (0 : ℂ)] 0 ∧ ℘'[L - (0 : ℂ)] 0 = 0 :=
  ⟨L.analyticAt_derivWeierstrassPExcept 0, L.derivWeierstrassPExcept_zero_zero⟩

/-- The derivative $\wp'(z)$ has a triple pole (`meromorphicOrderAt = -3`) at $z = 0$
(`main.tex:344`). -/
theorem meromorphicOrderAt_derivWeierstrassP_zero (L : PeriodPair) :
    meromorphicOrderAt ℘'[L] 0 = (-3 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (L.meromorphic_derivWeierstrassP 0)]
  refine ⟨fun z : ℂ ↦ -2 + z ^ 3 * ℘'[L - (0 : ℂ)] z, ?_, by simp, ?_⟩
  · have := L.analyticAt_derivWeierstrassPExcept 0
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    have hcube : z ^ 3 ≠ 0 := pow_ne_zero 3 hz
    rw [derivWeierstrassP_laurent_at_zero L hz, sub_zero, smul_eq_mul]
    change -2 * (z ^ 3)⁻¹ + ℘'[L - (0 : ℂ)] z = (z ^ 3)⁻¹ * (-2 + z ^ 3 * ℘'[L - (0 : ℂ)] z)
    rw [mul_add, inv_mul_cancel_left₀ hcube]
    ring

/-- The leading Laurent coefficient (`meromorphicTrailingCoeffAt`) of $\wp'(z)$ at $z = 0$ is $-2$
(`main.tex:344`). -/
theorem meromorphicTrailingCoeffAt_derivWeierstrassP_zero (L : PeriodPair) :
    meromorphicTrailingCoeffAt ℘'[L] 0 = -2 := by
  have hga : AnalyticAt ℂ (fun z : ℂ ↦ -2 + z ^ 3 * ℘'[L - (0 : ℂ)] z) 0 := by
    have := L.analyticAt_derivWeierstrassPExcept 0
    fun_prop
  have hg0 : (fun z : ℂ ↦ -2 + z ^ 3 * ℘'[L - (0 : ℂ)] z) 0 ≠ 0 := by simp
  have hgeq : ℘'[L] =ᶠ[𝓝[≠] (0 : ℂ)]
      fun z : ℂ ↦ (z - 0) ^ (-3 : ℤ) • (-2 + z ^ 3 * ℘'[L - (0 : ℂ)] z) := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    have hcube : z ^ 3 ≠ 0 := pow_ne_zero 3 hz
    rw [derivWeierstrassP_laurent_at_zero L hz, sub_zero, smul_eq_mul]
    change -2 * (z ^ 3)⁻¹ + ℘'[L - (0 : ℂ)] z = (z ^ 3)⁻¹ * (-2 + z ^ 3 * ℘'[L - (0 : ℂ)] z)
    rw [mul_add, inv_mul_cancel_left₀ hcube]
    ring
  simpa using hga.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg0 hgeq

/-- Near $z = 0$, $z^3 \wp'(z) \to -2$, encoding $u = -2 z^{-3} + \dots$ in
(`main.tex:344`). -/
theorem tendsto_mul_cube_derivWeierstrassP_zero (L : PeriodPair) :
    Tendsto (fun z : ℂ ↦ z ^ 3 * ℘'[L] z) (𝓝[≠] 0) (𝓝 (-2)) := by
  have hcont : ContinuousAt (fun z : ℂ ↦ -2 + z ^ 3 * ℘'[L - (0 : ℂ)] z) 0 := by
    have := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
    fun_prop
  have hlim : Tendsto (fun z : ℂ ↦ -2 + z ^ 3 * ℘'[L - (0 : ℂ)] z) (𝓝[≠] 0) (𝓝 (-2)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  have hcube : z ^ 3 ≠ 0 := pow_ne_zero 3 hz
  rw [derivWeierstrassP_laurent_at_zero L hz]
  change -2 + z ^ 3 * ℘'[L - (0 : ℂ)] z = z ^ 3 * (-2 * (z ^ 3)⁻¹ + ℘'[L - (0 : ℂ)] z)
  rw [mul_add, ← mul_assoc, mul_comm (z ^ 3) (-2), mul_assoc, mul_inv_cancel₀ hcube, mul_one]

/-! ### Rows 3 and 4 of : Laurent behavior of $\wp^2$ and $\wp^3$ at $z = 0$ -/

/-- The square $\wp(z)^2$ has a pole of order $4$ (`meromorphicOrderAt = -4`) at $z = 0$
(`main.tex:345`). -/
theorem meromorphicOrderAt_weierstrassP_sq_zero (L : PeriodPair) :
    meromorphicOrderAt (fun z ↦ ℘[L] z ^ 2) 0 = (-4 : ℤ) := by
  change meromorphicOrderAt (℘[L] ^ 2) 0 = (-4 : ℤ)
  rw [meromorphicOrderAt_pow (L.meromorphic_weierstrassP 0),
    meromorphicOrderAt_weierstrassP_zero]
  rfl

/-- Near $z = 0$, $z^4 \wp(z)^2 \to 1$, encoding $u = z^{-4} + \dots$ in
(`main.tex:345`). -/
theorem tendsto_mul_pow_four_weierstrassP_sq_zero (L : PeriodPair) :
    Tendsto (fun z : ℂ ↦ z ^ 4 * ℘[L] z ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  have hsq : (fun z : ℂ ↦ z ^ 4 * ℘[L] z ^ 2) = fun z : ℂ ↦ (z ^ 2 * ℘[L] z) ^ 2 := by
    ext z
    ring
  rw [hsq, show (1 : ℂ) = 1 ^ 2 by ring]
  exact (tendsto_mul_sq_weierstrassP_zero L).pow 2

/-- The cube $\wp(z)^3$ has a pole of order $6$ (`meromorphicOrderAt = -6`) at $z = 0$
(`main.tex:346`). -/
theorem meromorphicOrderAt_weierstrassP_cube_zero (L : PeriodPair) :
    meromorphicOrderAt (fun z ↦ ℘[L] z ^ 3) 0 = (-6 : ℤ) := by
  change meromorphicOrderAt (℘[L] ^ 3) 0 = (-6 : ℤ)
  rw [meromorphicOrderAt_pow (L.meromorphic_weierstrassP 0),
    meromorphicOrderAt_weierstrassP_zero]
  rfl

/-- Near $z = 0$, $z^6 \wp(z)^3 \to 1$, encoding $u = z^{-6} + \dots$ in
(`main.tex:346`). -/
theorem tendsto_mul_pow_six_weierstrassP_cube_zero (L : PeriodPair) :
    Tendsto (fun z : ℂ ↦ z ^ 6 * ℘[L] z ^ 3) (𝓝[≠] 0) (𝓝 1) := by
  have hcube : (fun z : ℂ ↦ z ^ 6 * ℘[L] z ^ 3) = fun z : ℂ ↦ (z ^ 2 * ℘[L] z) ^ 3 := by
    ext z
    ring
  rw [hcube, show (1 : ℂ) = 1 ^ 3 by ring]
  exact (tendsto_mul_sq_weierstrassP_zero L).pow 3

/-! ### Row 5 of : Laurent behavior of $\frac{1}{u - i a}$ for
$u(z) = \frac{a}{\sinh(a z)}$ (`main.tex:347`) -/

/-- Shifting the argument of $\sinh(a z)$ around $z_0 = -\frac{i \pi}{2 a}$ ($a \ne 0$) transforms
$\sinh(a (z_0 + w))$ into $-i \cosh(a w)$ (`main.tex:347`). -/
theorem sinh_add_pole_shift {a : ℂ} (ha : a ≠ 0) (w : ℂ) :
    Complex.sinh (a * (-(Complex.I * Real.pi) / (2 * a) + w)) =
      -Complex.I * Complex.cosh (a * w) := by
  have harg : a * (-(Complex.I * Real.pi) / (2 * a) + w) =
      a * w - (↑(Real.pi / 2) : ℂ) * Complex.I := by
    push_cast
    field_simp [ha]
    ring
  rw [harg, Complex.sinh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [mul_comm]

/-- For $u(z) = \frac{a}{\sinh(a z)}$ ($a \ne 0$) and $z = z_0 + w$ with
$z_0 = -\frac{i \pi}{2 a}$, $\frac{1}{u(z_0 + w) - i a}$ simplifies to
$\frac{i}{a} \frac{\cosh(a w)}{\cosh(a w) - 1}$ whenever $\cosh(a w) \ne 0$ and
$\cosh(a w) \ne 1$ (`main.tex:347`). -/
theorem inv_divSinh_sub_ia_eq {a w : ℂ} (ha : a ≠ 0) (hcosh0 : Complex.cosh (a * w) ≠ 0)
    (hcosh1 : Complex.cosh (a * w) ≠ 1) :
    (a / Complex.sinh (a * (-(Complex.I * Real.pi) / (2 * a) + w)) - Complex.I * a)⁻¹ =
      (Complex.I / a) * Complex.cosh (a * w) / (Complex.cosh (a * w) - 1) := by
  rw [sinh_add_pole_shift ha w]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hsub : Complex.cosh (a * w) - 1 ≠ 0 := sub_ne_zero.mpr hcosh1
  have h1 : a / (-Complex.I * Complex.cosh (a * w)) - Complex.I * a =
      a * (Complex.cosh (a * w) - 1) / (Complex.I * Complex.cosh (a * w)) := by
    field_simp [hI, hcosh0]
    rw [Complex.I_sq]
    ring
  rw [h1, inv_div]
  field_simp [ha, hsub]

private lemma cosh_sub_one_eq_two_mul_sinh_half_sq (z : ℂ) :
    Complex.cosh z - 1 = 2 * Complex.sinh (z / 2) ^ 2 := by
  rw [Complex.cosh, Complex.sinh]
  have hpos : Complex.exp z = Complex.exp (z / 2) ^ 2 := by
    rw [sq, ← Complex.exp_add, add_halves]
  have hneg : Complex.exp (-z) = Complex.exp (-(z / 2)) ^ 2 := by
    rw [sq, ← Complex.exp_add]
    ring_nf
  have hmid : Complex.exp (z / 2) * Complex.exp (-(z / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [hpos, hneg]
  linear_combination hmid

private lemma tendsto_cosh_sub_one_div_sq (a : ℂ) :
    Tendsto (fun w : ℂ ↦ (Complex.cosh (a * w) - 1) / w ^ 2) (𝓝[≠] 0) (𝓝 (a ^ 2 / 2)) := by
  have hlin : HasDerivAt (fun w : ℂ ↦ a * w / 2) (a / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a).div_const 2
  have hcomp := (Complex.hasDerivAt_sinh (a * (0 : ℂ) / 2)).comp (0 : ℂ) hlin
  have hslope : Tendsto (fun w : ℂ ↦ w⁻¹ • (Complex.sinh (a * w / 2) - Complex.sinh 0))
      (𝓝[≠] 0) (𝓝 (Complex.cosh (a * (0 : ℂ) / 2) * (a / 2))) := by
    simpa [Function.comp_def] using hcomp.tendsto_slope_zero
  simp only [mul_zero, zero_div, Complex.cosh_zero, one_mul] at hslope
  have hsq : Tendsto (fun w : ℂ ↦ 2 * (w⁻¹ • (Complex.sinh (a * w / 2) - Complex.sinh 0)) ^ 2)
      (𝓝[≠] 0) (𝓝 (2 * (a / 2) ^ 2)) :=
    tendsto_const_nhds.mul (hslope.pow 2)
  rw [show 2 * (a / 2) ^ 2 = a ^ 2 / 2 by ring] at hsq
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (_hw : w ≠ 0)
  simp only [Complex.sinh_zero, sub_zero, smul_eq_mul,
    cosh_sub_one_eq_two_mul_sinh_half_sq (a * w)]
  ring

/-- **Row 5 of  (`main.tex:347`)**: for $u(z) = \frac{a}{\sinh(a z)}$ ($a \ne 0$)
around the pole $z_0 = -\frac{i \pi}{2 a}$ of $\frac{1}{u(z) - i a}$, as $w = z - z_0 \to 0$ with
$w \ne 0$,
$$ w^2 \frac{1}{u(z_0 + w) - i a} \longrightarrow \frac{2 i}{a^3}, $$
establishing the leading Laurent term $\frac{1}{u - i a} = \frac{2 i}{a^3} (z - z_0)^{-2} + \dots$.
-/
theorem tendsto_mul_sq_inv_divSinh_sub_ia {a : ℂ} (ha : a ≠ 0) :
    Tendsto
      (fun w : ℂ ↦
        w ^ 2 * (a / Complex.sinh (a * (-(Complex.I * Real.pi) / (2 * a) + w)) -
          Complex.I * a)⁻¹)
      (𝓝[≠] 0) (𝓝 (2 * Complex.I / a ^ 3)) := by
  have ha2 : a ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 ha) two_ne_zero
  have hcosh_lim : Tendsto (fun w : ℂ ↦ (Complex.I / a) * Complex.cosh (a * w))
      (𝓝[≠] 0) (𝓝 (Complex.I / a)) := by
    have hcont : ContinuousAt (fun w : ℂ ↦ (Complex.I / a) * Complex.cosh (a * w)) 0 := by
      fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hratio_inv : Tendsto (fun w : ℂ ↦ ((Complex.cosh (a * w) - 1) / w ^ 2)⁻¹)
      (𝓝[≠] 0) (𝓝 (a ^ 2 / 2)⁻¹) :=
    (tendsto_cosh_sub_one_div_sq a).inv₀ ha2
  have hprod := hcosh_lim.mul hratio_inv
  have htarget : (Complex.I / a) * (a ^ 2 / 2)⁻¹ = 2 * Complex.I / a ^ 3 := by
    field_simp [ha]
  rw [htarget] at hprod
  have hev_cosh0 : ∀ᶠ w : ℂ in 𝓝[≠] 0, Complex.cosh (a * w) ≠ 0 := by
    have hcont : ContinuousAt (fun w : ℂ ↦ Complex.cosh (a * w)) 0 := by fun_prop
    have h0 : Complex.cosh (a * (0 : ℂ)) ≠ 0 := by simp
    exact (hcont.eventually_ne h0).filter_mono nhdsWithin_le_nhds
  have hev_ratio : ∀ᶠ w : ℂ in 𝓝[≠] 0, (Complex.cosh (a * w) - 1) / w ^ 2 ≠ 0 :=
    (tendsto_cosh_sub_one_div_sq a).eventually_ne ha2
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hev_cosh0, hev_ratio] with w (_hw : w ≠ 0) hcosh0 hrat
  have hcosh1 : Complex.cosh (a * w) ≠ 1 := by
    intro h1
    apply hrat
    simp [h1]
  rw [inv_divSinh_sub_ia_eq ha hcosh0 hcosh1, inv_div]
  ring

/-! ### Fuchs index perturbation polynomial and universal factorization (`main.tex:331-353`) -/

/-- Zeroth-order Schwarzian derivative $S_0(q, z) = \frac{1 - q^2}{2 z^2}$ of a leading pole term
$u_0(z) = c_0 z^q$. -/
noncomputable def schwarzianLeadingPole (q z : ℝ) : ℝ :=
  (1 - q ^ 2) / (2 * z ^ 2)

theorem schwarzianLeadingPole_def (q z : ℝ) :
    schwarzianLeadingPole q z = (1 - q ^ 2) / (2 * z ^ 2) := by rfl

@[simp]
theorem schwarzianLeadingPole_apply (q z : ℝ) :
    schwarzianLeadingPole q z = (1 - q ^ 2) / (2 * z ^ 2) := by rfl

/-- First-order linear perturbation coefficient $S_1(q, j) = \frac{j (j^2 - q^2)}{q}$ of the
Schwarzian derivative $\{u_\varepsilon; z\} = L_\varepsilon'(z) - \frac{1}{2} L_\varepsilon(z)^2$
for $u_\varepsilon(z) = c_0 z^q (1 + \varepsilon z^j)$, where
$L_\varepsilon(z) = \frac{u_\varepsilon''(z)}{u_\varepsilon'(z)} =
  \frac{q - 1}{z} + \varepsilon \frac{j (q + j)}{q} z^{j - 1} + O(\varepsilon^2)$. -/
noncomputable def schwarzianPerturbCoeff (q j : ℝ) : ℝ :=
  j * (j ^ 2 - q ^ 2) / q

theorem schwarzianPerturbCoeff_def (q j : ℝ) :
    schwarzianPerturbCoeff q j = j * (j ^ 2 - q ^ 2) / q := by rfl

@[simp]
theorem schwarzianPerturbCoeff_apply (q j : ℝ) :
    schwarzianPerturbCoeff q j = j * (j ^ 2 - q ^ 2) / q := by rfl

/-- Derivation of `schwarzianPerturbCoeff` from the linearized operator
$L_1 \mapsto L_1' - L_0 L_1$ of $\{u; z\} = L' - \frac{1}{2} L^2$ around $L_0 = \frac{q - 1}{z}$
applied to $L_1 = \frac{j (q + j)}{q} z^{j - 1}$:
$\frac{j (j - 1) (q + j)}{q} - (q - 1) \frac{j (q + j)}{q} = \frac{j (j^2 - q^2)}{q}$. -/
theorem schwarzianPerturbCoeff_eq_linearized_logDeriv (q j : ℝ) :
    j * (j - 1) * (q + j) / q - (q - 1) * (j * (q + j) / q) =
      schwarzianPerturbCoeff q j := by
  rw [schwarzianPerturbCoeff_apply]
  ring

/-- The **Fuchs characteristic polynomial** $P_q(j) = j^3 - q^2 j + 1 - q^2$ governing the Fuchs
indices $j$ of the autonomous Schwarzian differential equations in  around a
movable pole of order $-q$ (`main.tex:333-350`, ). -/
def fuchsPoly (q j : ℝ) : ℝ :=
  j ^ 3 - q ^ 2 * j + 1 - q ^ 2

theorem fuchsPoly_def (q j : ℝ) :
    fuchsPoly q j = j ^ 3 - q ^ 2 * j + 1 - q ^ 2 := by rfl

@[simp]
theorem fuchsPoly_apply (q j : ℝ) :
    fuchsPoly q j = j ^ 3 - q ^ 2 * j + 1 - q ^ 2 := by rfl

/-- The normalized Fuchs index balance
$\frac{q (1 - q^2)}{2} \left(\frac{S_1(q, j)}{(1 - q^2) / 2} + \frac{2}{q}\right)$
for a pole $u_0(z) = c_0 z^q$ ($q \ne 0$, $1 - q^2 \ne 0$) equals `fuchsPoly q j`. -/
theorem fuchsIndexBalance_eq_fuchsPoly {q : ℝ} (hq : q ≠ 0) (hq1 : 1 - q ^ 2 ≠ 0) (j : ℝ) :
    q * (1 - q ^ 2) / 2 * (schwarzianPerturbCoeff q j / ((1 - q ^ 2) / 2) + 2 / q) =
      fuchsPoly q j := by
  rw [schwarzianPerturbCoeff_apply, fuchsPoly_apply]
  field_simp [hq, hq1]
  ring

/-- **Universal factorization of the Fuchs characteristic polynomial** (,
`main.tex:333-348`): for every $q$, $j = -1$ is a root of `fuchsPoly q`, and
$$ P_q(j) = (j + 1)\bigl(j^2 - j - (q^2 - 1)\bigr). $$ -/
theorem fuchsPoly_factor (q j : ℝ) :
    fuchsPoly q j = (j + 1) * (j ^ 2 - j - (q ^ 2 - 1)) := by
  rw [fuchsPoly_apply]
  ring

private lemma quadratic_fuchs_eq_zero_iff {c d j : ℝ} (hd : 0 ≤ d) (hdc : d = 1 + 4 * c) :
    j ^ 2 - j - c = 0 ↔ j = (1 + Real.sqrt d) / 2 ∨ j = (1 - Real.sqrt d) / 2 := by
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd
  have hfac : j ^ 2 - j - c =
      (j - (1 + Real.sqrt d) / 2) * (j - (1 - Real.sqrt d) / 2) := by
    linear_combination (hsq + hdc) / 4
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### Specialization of `fuchsPoly` to the five rows of  (`main.tex:343-347`) -/

/-- **Row 1 & Row 5 of  (`main.tex:343, 347`, $\wp$ and $\frac{1}{u - i a}$,
pole order $2$, $q = -2$)**:
$P_{-2}(j) = (j + 1)(j^2 - j - 3)$. -/
theorem fuchsPoly_neg_two (j : ℝ) :
    fuchsPoly (-2) j = (j + 1) * (j ^ 2 - j - 3) := by
  rw [fuchsPoly_factor]
  ring

/-- The Fuchs indices for $q = -2$ (Rows 1 and 5 of , `main.tex:343, 347`) are
$j = -1$ and $j = \frac{1 \pm \sqrt{13}}{2}$. -/
theorem fuchsPoly_neg_two_eq_zero_iff (j : ℝ) :
    fuchsPoly (-2) j = 0 ↔
      j = -1 ∨ j = (1 + Real.sqrt 13) / 2 ∨ j = (1 - Real.sqrt 13) / 2 := by
  rw [fuchsPoly_neg_two, mul_eq_zero, add_eq_zero_iff_eq_neg,
    quadratic_fuchs_eq_zero_iff (d := 13) (by norm_num) (by norm_num)]

/-- **Row 2 of  (`main.tex:344`, $\wp'$, pole order $3$, $q = -3$)**:
$P_{-3}(j) = (j + 1)(j^2 - j - 8)$. -/
theorem fuchsPoly_neg_three (j : ℝ) :
    fuchsPoly (-3) j = (j + 1) * (j ^ 2 - j - 8) := by
  rw [fuchsPoly_factor]
  ring

/-- The Fuchs indices for $q = -3$ (Row 2 of , `main.tex:344`) are $j = -1$ and
$j = \frac{1 \pm \sqrt{33}}{2}$. -/
theorem fuchsPoly_neg_three_eq_zero_iff (j : ℝ) :
    fuchsPoly (-3) j = 0 ↔
      j = -1 ∨ j = (1 + Real.sqrt 33) / 2 ∨ j = (1 - Real.sqrt 33) / 2 := by
  rw [fuchsPoly_neg_three, mul_eq_zero, add_eq_zero_iff_eq_neg,
    quadratic_fuchs_eq_zero_iff (d := 33) (by norm_num) (by norm_num)]

/-- **Row 3 of  (`main.tex:345`, $\wp^2$, pole order $4$, $q = -4$)**:
$P_{-4}(j) = (j + 1)(j^2 - j - 15)$. -/
theorem fuchsPoly_neg_four (j : ℝ) :
    fuchsPoly (-4) j = (j + 1) * (j ^ 2 - j - 15) := by
  rw [fuchsPoly_factor]
  ring

/-- The Fuchs indices for $q = -4$ (Row 3 of , `main.tex:345`) are $j = -1$ and
$j = \frac{1 \pm \sqrt{61}}{2}$. -/
theorem fuchsPoly_neg_four_eq_zero_iff (j : ℝ) :
    fuchsPoly (-4) j = 0 ↔
      j = -1 ∨ j = (1 + Real.sqrt 61) / 2 ∨ j = (1 - Real.sqrt 61) / 2 := by
  rw [fuchsPoly_neg_four, mul_eq_zero, add_eq_zero_iff_eq_neg,
    quadratic_fuchs_eq_zero_iff (d := 61) (by norm_num) (by norm_num)]

/-- **Row 4 of  (`main.tex:346`, $\wp^3$, pole order $6$, $q = -6$)**:
$P_{-6}(j) = (j + 1)(j^2 - j - 35)$. -/
theorem fuchsPoly_neg_six (j : ℝ) :
    fuchsPoly (-6) j = (j + 1) * (j ^ 2 - j - 35) := by
  rw [fuchsPoly_factor]
  ring

/-- The Fuchs indices for $q = -6$ (Row 4 of , `main.tex:346`) are $j = -1$ and
$j = \frac{1 \pm \sqrt{141}}{2}$. -/
theorem fuchsPoly_neg_six_eq_zero_iff (j : ℝ) :
    fuchsPoly (-6) j = 0 ↔
      j = -1 ∨ j = (1 + Real.sqrt 141) / 2 ∨ j = (1 - Real.sqrt 141) / 2 := by
  rw [fuchsPoly_neg_six, mul_eq_zero, add_eq_zero_iff_eq_neg,
    quadratic_fuchs_eq_zero_iff (d := 141) (by norm_num) (by norm_num)]

/-! ### Irrationality of the non-$-1$ Fuchs indices (`main.tex:333-352`) -/

private lemma irrational_sqrt_of_sq_lt_lt {d k : ℤ} (hk : 0 ≤ k) (h1 : k ^ 2 < d)
    (h2 : d < (k + 1) ^ 2) : Irrational (Real.sqrt d) := by
  have hd0 : (0 : ℝ) ≤ d := by
    have : (0 : ℤ) ≤ d := by nlinarith
    exact_mod_cast this
  refine irrational_nrt_of_notint_nrt 2 d (by simpa using Real.sq_sqrt hd0) ?_ (by omega)
  rintro ⟨y, hy⟩
  have hy0 : 0 ≤ y := by
    have : (0 : ℝ) ≤ y := hy ▸ Real.sqrt_nonneg d
    exact_mod_cast this
  have hysq : y ^ 2 = d := by
    have : (y : ℝ) ^ 2 = d := by rw [← hy, Real.sq_sqrt hd0]
    exact_mod_cast this
  rcases le_or_gt y k with hle | hgt
  · nlinarith
  · have hge : k + 1 ≤ y := by omega
    nlinarith

private lemma irrational_sqrt_13 : Irrational (Real.sqrt 13) := by
  simpa using irrational_sqrt_of_sq_lt_lt (d := 13) (k := 3)
    (by norm_num) (by norm_num) (by norm_num)

private lemma irrational_sqrt_33 : Irrational (Real.sqrt 33) := by
  simpa using irrational_sqrt_of_sq_lt_lt (d := 33) (k := 5)
    (by norm_num) (by norm_num) (by norm_num)

private lemma irrational_sqrt_61 : Irrational (Real.sqrt 61) := by
  simpa using irrational_sqrt_of_sq_lt_lt (d := 61) (k := 7)
    (by norm_num) (by norm_num) (by norm_num)

private lemma irrational_sqrt_141 : Irrational (Real.sqrt 141) := by
  simpa using irrational_sqrt_of_sq_lt_lt (d := 141) (k := 11)
    (by norm_num) (by norm_num) (by norm_num)

private lemma irrational_one_add_div_two {x : ℝ} (hx : Irrational x) :
    Irrational ((1 + x) / 2) := by
  have h1 : Irrational ((1 : ℚ) + x) := hx.ratCast_add 1
  have h2 : Irrational (((1 : ℚ) + x) / (2 : ℚ)) := h1.div_ratCast (by norm_num)
  simpa using h2

private lemma irrational_one_sub_div_two {x : ℝ} (hx : Irrational x) :
    Irrational ((1 - x) / 2) := by
  have h1 : Irrational ((1 : ℚ) - x) := hx.ratCast_sub 1
  have h2 : Irrational (((1 : ℚ) - x) / (2 : ℚ)) := h1.div_ratCast (by norm_num)
  simpa using h2

/-- The positive non-$-1$ Fuchs index $\frac{1 + \sqrt{13}}{2}$ of $(j + 1)(j^2 - j - 3) = 0$
(Rows 1 and 5 of , `main.tex:343, 347`) is irrational. -/
theorem irrational_fuchsIndex_wp_pos : Irrational ((1 + Real.sqrt 13) / 2) :=
  irrational_one_add_div_two irrational_sqrt_13

/-- The negative non-$-1$ Fuchs index $\frac{1 - \sqrt{13}}{2}$ of $(j + 1)(j^2 - j - 3) = 0$
(Rows 1 and 5 of , `main.tex:343, 347`) is irrational. -/
theorem irrational_fuchsIndex_wp_neg : Irrational ((1 - Real.sqrt 13) / 2) :=
  irrational_one_sub_div_two irrational_sqrt_13

/-- The positive non-$-1$ Fuchs index $\frac{1 + \sqrt{33}}{2}$ of $(j + 1)(j^2 - j - 8) = 0$
(Row 2 of , `main.tex:344`) is irrational. -/
theorem irrational_fuchsIndex_derivWp_pos : Irrational ((1 + Real.sqrt 33) / 2) :=
  irrational_one_add_div_two irrational_sqrt_33

/-- The negative non-$-1$ Fuchs index $\frac{1 - \sqrt{33}}{2}$ of $(j + 1)(j^2 - j - 8) = 0$
(Row 2 of , `main.tex:344`) is irrational. -/
theorem irrational_fuchsIndex_derivWp_neg : Irrational ((1 - Real.sqrt 33) / 2) :=
  irrational_one_sub_div_two irrational_sqrt_33

/-- The positive non-$-1$ Fuchs index $\frac{1 + \sqrt{61}}{2}$ of $(j + 1)(j^2 - j - 15) = 0$
(Row 3 of , `main.tex:345`) is irrational. -/
theorem irrational_fuchsIndex_wpSq_pos : Irrational ((1 + Real.sqrt 61) / 2) :=
  irrational_one_add_div_two irrational_sqrt_61

/-- The negative non-$-1$ Fuchs index $\frac{1 - \sqrt{61}}{2}$ of $(j + 1)(j^2 - j - 15) = 0$
(Row 3 of , `main.tex:345`) is irrational. -/
theorem irrational_fuchsIndex_wpSq_neg : Irrational ((1 - Real.sqrt 61) / 2) :=
  irrational_one_sub_div_two irrational_sqrt_61

/-- The positive non-$-1$ Fuchs index $\frac{1 + \sqrt{141}}{2}$ of $(j + 1)(j^2 - j - 35) = 0$
(Row 4 of , `main.tex:346`) is irrational. -/
theorem irrational_fuchsIndex_wpCube_pos : Irrational ((1 + Real.sqrt 141) / 2) :=
  irrational_one_add_div_two irrational_sqrt_141

/-- The negative non-$-1$ Fuchs index $\frac{1 - \sqrt{141}}{2}$ of $(j + 1)(j^2 - j - 35) = 0$
(Row 4 of , `main.tex:346`) is irrational. -/
theorem irrational_fuchsIndex_wpCube_neg : Irrational ((1 - Real.sqrt 141) / 2) :=
  irrational_one_sub_div_two irrational_sqrt_141

/-- No rational number is a root of the quadratic factor $j^2 - j - 3 = 0$ (Rows 1 and 5 of
, `main.tex:343, 347`). -/
theorem not_rat_root_fuchsQuadratic_three (r : ℚ) : (r : ℝ) ^ 2 - (r : ℝ) - 3 ≠ 0 := by
  rw [Ne, quadratic_fuchs_eq_zero_iff (d := 13) (by norm_num) (by norm_num)]
  rintro (h | h)
  · exact irrational_fuchsIndex_wp_pos.ne_rat r h.symm
  · exact irrational_fuchsIndex_wp_neg.ne_rat r h.symm

/-- No rational number is a root of the quadratic factor $j^2 - j - 8 = 0$ (Row 2 of
, `main.tex:344`). -/
theorem not_rat_root_fuchsQuadratic_eight (r : ℚ) : (r : ℝ) ^ 2 - (r : ℝ) - 8 ≠ 0 := by
  rw [Ne, quadratic_fuchs_eq_zero_iff (d := 33) (by norm_num) (by norm_num)]
  rintro (h | h)
  · exact irrational_fuchsIndex_derivWp_pos.ne_rat r h.symm
  · exact irrational_fuchsIndex_derivWp_neg.ne_rat r h.symm

/-- No rational number is a root of the quadratic factor $j^2 - j - 15 = 0$ (Row 3 of
, `main.tex:345`). -/
theorem not_rat_root_fuchsQuadratic_fifteen (r : ℚ) : (r : ℝ) ^ 2 - (r : ℝ) - 15 ≠ 0 := by
  rw [Ne, quadratic_fuchs_eq_zero_iff (d := 61) (by norm_num) (by norm_num)]
  rintro (h | h)
  · exact irrational_fuchsIndex_wpSq_pos.ne_rat r h.symm
  · exact irrational_fuchsIndex_wpSq_neg.ne_rat r h.symm

/-- No rational number is a root of the quadratic factor $j^2 - j - 35 = 0$ (Row 4 of
, `main.tex:346`). -/
theorem not_rat_root_fuchsQuadratic_thirtyFive (r : ℚ) : (r : ℝ) ^ 2 - (r : ℝ) - 35 ≠ 0 := by
  rw [Ne, quadratic_fuchs_eq_zero_iff (d := 141) (by norm_num) (by norm_num)]
  rintro (h | h)
  · exact irrational_fuchsIndex_wpCube_pos.ne_rat r h.symm
  · exact irrational_fuchsIndex_wpCube_neg.ne_rat r h.symm

/-! ### Exact Schwarzian variation of perturbed poles and connection to  -/

/-- Exact Schwarzian derivative of a leading pole term $u_0(w) = c_0 w^q$ ($c_0 \ne 0$,
$q \ne 0$), matching `schwarzianLeadingPole`. -/
theorem schwarzian_const_mul_zpow {c₀ z : ℂ} {q : ℤ} (hc₀ : c₀ ≠ 0) (hq : q ≠ 0) :
    TauCeti.schwarzian (fun w : ℂ ↦ c₀ * w ^ q) z = (1 - (q : ℂ) ^ 2) / (2 * z ^ 2) := by
  have h := TauCeti.schwarzian_const_mul_add (f := fun w : ℂ ↦ w ^ q) (x := z) hc₀ 0
  simpa [TauCeti.schwarzian_zpow hq z] using h

private lemma deriv_zpow_combo_eq {z : ℂ} (hz : z ≠ 0) (a b : ℂ) (m n : ℤ) :
    deriv (fun w : ℂ ↦ a * w ^ m + b * w ^ n) z =
      a * (m : ℂ) * z ^ (m - 1) + b * (n : ℂ) * z ^ (n - 1) := by
  have hm := (hasDerivAt_zpow m z (Or.inl hz)).const_mul a
  have hn := (hasDerivAt_zpow n z (Or.inl hz)).const_mul b
  simpa [Pi.add_def, mul_assoc] using (hm.add hn).deriv

/-- Exact first-order variation of `TauCeti.schwarzian` for a perturbed pole expansion
$u_\varepsilon(w) = c_0 w^q (1 + \varepsilon w^j)$ at $z \ne 0$ ($c_0 \ne 0$, $q \ne 0$). -/
theorem hasDerivAt_schwarzian_perturbed_pole {c₀ z : ℂ} {q j : ℤ}
    (hc₀ : c₀ ≠ 0) (hz : z ≠ 0) (hq : q ≠ 0) :
    HasDerivAt
      (fun ε : ℂ ↦ TauCeti.schwarzian (fun w : ℂ ↦ c₀ * w ^ q * (1 + ε * w ^ j)) z)
      (((j : ℂ) * ((j : ℂ) ^ 2 - (q : ℂ) ^ 2) / (q : ℂ)) * z ^ (j - 2)) 0 := by
  set A₁ : ℂ := (q : ℂ) * z ^ (q - 1)
  set B₁ : ℂ := ((q : ℂ) + j) * z ^ (q + j - 1)
  set A₂ : ℂ := (q : ℂ) * ((q : ℂ) - 1) * z ^ (q - 2)
  set B₂ : ℂ := ((q : ℂ) + j) * ((q : ℂ) + j - 1) * z ^ (q + j - 2)
  set A₃ : ℂ := (q : ℂ) * ((q : ℂ) - 1) * ((q : ℂ) - 2) * z ^ (q - 3)
  set B₃ : ℂ := ((q : ℂ) + j) * ((q : ℂ) + j - 1) * ((q : ℂ) + j - 2) * z ^ (q + j - 3)
  have hfun : (fun ε : ℂ ↦ TauCeti.schwarzian (fun w : ℂ ↦ c₀ * w ^ q * (1 + ε * w ^ j)) z) =
      fun ε : ℂ ↦ (A₃ + ε * B₃) / (A₁ + ε * B₁) - 3 / 2 * ((A₂ + ε * B₂) / (A₁ + ε * B₁)) ^ 2 := by
    ext ε
    have hev : (fun w : ℂ ↦ c₀ * w ^ q * (1 + ε * w ^ j)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ c₀ * (1 * w ^ q + ε * w ^ (q + j)) + 0 := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      rw [one_mul, add_zero, zpow_add₀ hw]
      ring
    rw [hev.schwarzian_eq, TauCeti.schwarzian_const_mul_add hc₀ 0, TauCeti.schwarzian_eq_div_sub_sq]
    have hd1 : deriv (fun w : ℂ ↦ 1 * w ^ q + ε * w ^ (q + j)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (1 * (q : ℂ)) * w ^ (q - 1) + (ε * ((q : ℂ) + j)) * w ^ (q + j - 1) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simpa [Int.cast_add] using deriv_zpow_combo_eq hw 1 ε q (q + j)
    have hd2 : iteratedDeriv 2 (fun w : ℂ ↦ 1 * w ^ q + ε * w ^ (q + j)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (1 * (q : ℂ) * ((q : ℂ) - 1)) * w ^ (q - 2) +
          (ε * ((q : ℂ) + j) * ((q : ℂ) + j - 1)) * w ^ (q + j - 2) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      filter_upwards [hd1.deriv, isOpen_ne.mem_nhds hz] with w hdw hw
      rw [hdw, deriv_zpow_combo_eq hw]
      simp [Int.cast_add, Int.cast_sub, sub_sub]
    have hd3 : iteratedDeriv 3 (fun w : ℂ ↦ 1 * w ^ q + ε * w ^ (q + j)) z = A₃ + ε * B₃ := by
      rw [iteratedDeriv_succ, hd2.deriv.self_of_nhds, deriv_zpow_combo_eq hz]
      simp only [A₃, B₃, Int.cast_add, Int.cast_sub, Int.cast_ofNat, one_mul]
      have hsub1 : q - 2 - 1 = q - 3 := by ring
      have hsub2 : q + j - 2 - 1 = q + j - 3 := by ring
      rw [hsub1, hsub2]
      ring
    have hd1z : deriv (fun w : ℂ ↦ 1 * w ^ q + ε * w ^ (q + j)) z = A₁ + ε * B₁ := by
      rw [hd1.self_of_nhds]
      simp only [A₁, B₁, one_mul]
      ring
    have hd2z : iteratedDeriv 2 (fun w : ℂ ↦ 1 * w ^ q + ε * w ^ (q + j)) z = A₂ + ε * B₂ := by
      rw [hd2.self_of_nhds]
      simp only [A₂, B₂, one_mul]
      ring
    rw [hd1z, hd2z, hd3]
  rw [hfun]
  have hlin : ∀ A B : ℂ, HasDerivAt (fun ε : ℂ ↦ A + ε * B) B 0 := fun A B ↦ by
    have h1 : HasDerivAt (fun ε : ℂ ↦ ε * B) B 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const B
    exact h1.const_add A
  have hqC : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hA₁ : A₁ ≠ 0 := mul_ne_zero hqC (zpow_ne_zero (q - 1) hz)
  have hdiv3 := (hlin A₃ B₃).div (hlin A₁ B₁) (by simpa using hA₁)
  have hdiv2 := (hlin A₂ B₂).div (hlin A₁ B₁) (by simpa using hA₁)
  have htot := hdiv3.sub ((hdiv2.pow 2).const_mul (3 / 2 : ℂ))
  have htot' : HasDerivAt
      (fun ε : ℂ ↦ (A₃ + ε * B₃) / (A₁ + ε * B₁) - 3 / 2 * ((A₂ + ε * B₂) / (A₁ + ε * B₁)) ^ 2)
      ((B₃ * A₁ - A₃ * B₁) / A₁ ^ 2 -
        3 / 2 * (2 * (A₂ / A₁) * ((B₂ * A₁ - A₂ * B₁) / A₁ ^ 2))) 0 := by
    simpa [Pi.sub_def, Pi.div_def, Pi.pow_def, zero_mul, add_zero, Nat.cast_ofNat] using htot
  have hz2 : z ^ (q - 2) = z ^ (q - 1) / z := by
    rw [show q - 2 = (q - 1) - 1 by ring, zpow_sub_one₀ hz, div_eq_mul_inv]
  have hz3 : z ^ (q - 3) = z ^ (q - 1) / z ^ 2 := by
    rw [show q - 3 = (q - 1) - 2 by ring, zpow_sub₀ hz, zpow_two, sq]
  have hzj1 : z ^ (q + j - 1) = z ^ (q - 1) * z ^ (j - 2) * z ^ 2 := by
    rw [show q + j - 1 = (q - 1) + (j - 2) + 2 by ring, zpow_add₀ hz, zpow_add₀ hz, zpow_two, sq]
  have hzj2 : z ^ (q + j - 2) = z ^ (q - 1) * z ^ (j - 2) * z := by
    rw [show q + j - 2 = (q - 1) + (j - 2) + 1 by ring, zpow_add₀ hz, zpow_add₀ hz, zpow_one]
  have hzj3 : z ^ (q + j - 3) = z ^ (q - 1) * z ^ (j - 2) := by
    rw [show q + j - 3 = (q - 1) + (j - 2) by ring, zpow_add₀ hz]
  have hval : (B₃ * A₁ - A₃ * B₁) / A₁ ^ 2 -
        3 / 2 * (2 * (A₂ / A₁) * ((B₂ * A₁ - A₂ * B₁) / A₁ ^ 2)) =
      ((j : ℂ) * ((j : ℂ) ^ 2 - (q : ℂ) ^ 2) / (q : ℂ)) * z ^ (j - 2) := by
    simp only [A₁, B₁, A₂, B₂, A₃, B₃, hz2, hz3, hzj1, hzj2, hzj3]
    have hzq1 : z ^ (q - 1) ≠ 0 := zpow_ne_zero (q - 1) hz
    field_simp [hqC, hz, hzq1]
    ring
  rwa [hval] at htot'

/-- Derivative form of `hasDerivAt_schwarzian_perturbed_pole`, matching `schwarzianPerturbCoeff`. -/
theorem deriv_schwarzian_perturbed_pole {c₀ z : ℂ} {q j : ℤ}
    (hc₀ : c₀ ≠ 0) (hz : z ≠ 0) (hq : q ≠ 0) :
    deriv (fun ε : ℂ ↦ TauCeti.schwarzian (fun w : ℂ ↦ c₀ * w ^ q * (1 + ε * w ^ j)) z) 0 =
      (schwarzianPerturbCoeff q j : ℂ) * z ^ (j - 2) := by
  rw [(hasDerivAt_schwarzian_perturbed_pole hc₀ hz hq).deriv, schwarzianPerturbCoeff_apply]
  push_cast
  rfl

private lemma deriv_fuchsBalance_eq_zero_iff {c₀ α z : ℂ} {p r : ℕ} {q j : ℤ}
    (hp : p ≠ 0) (hc₀ : c₀ ≠ 0) (hz : z ≠ 0) (hq : q ≠ 0) (hq1 : 1 - (q : ℂ) ^ 2 ≠ 0)
    (hbal_exp : (r : ℤ) * q = -2 * (p : ℤ))
    (hbal_coeff : α * c₀ ^ r = ((1 - (q : ℂ) ^ 2) / 2) ^ p) :
    deriv (fun ε : ℂ ↦
      TauCeti.schwarzian (fun w : ℂ ↦ c₀ * w ^ q * (1 + ε * w ^ j)) z ^ p -
        α * (c₀ * z ^ q * (1 + ε * z ^ j)) ^ r) 0 = 0 ↔
      fuchsPoly (q : ℝ) (j : ℝ) = 0 := by
  have hS := hasDerivAt_schwarzian_perturbed_pole (c₀ := c₀) (z := z) (q := q) (j := j) hc₀ hz hq
  have hS0 : TauCeti.schwarzian (fun w : ℂ ↦ c₀ * w ^ q * (1 + (0 : ℂ) * w ^ j)) z =
      (1 - (q : ℂ) ^ 2) / (2 * z ^ 2) := by
    simpa using schwarzian_const_mul_zpow (c₀ := c₀) (z := z) (q := q) hc₀ hq
  have hu : HasDerivAt (fun ε : ℂ ↦ c₀ * z ^ q * (1 + ε * z ^ j)) (c₀ * z ^ q * z ^ j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (z ^ j) |>.const_add 1).const_mul (c₀ * z ^ q)
  have htot := (hS.pow p).sub ((hu.pow r).const_mul α)
  have htot_deriv : deriv (fun ε : ℂ ↦
      TauCeti.schwarzian (fun w : ℂ ↦ c₀ * w ^ q * (1 + ε * w ^ j)) z ^ p -
        α * (c₀ * z ^ q * (1 + ε * z ^ j)) ^ r) 0 =
      (p : ℂ) * TauCeti.schwarzian (fun w : ℂ ↦ c₀ * w ^ q * (1 + (0 : ℂ) * w ^ j)) z ^ (p - 1) *
        ((j : ℂ) * ((j : ℂ) ^ 2 - (q : ℂ) ^ 2) / (q : ℂ) * z ^ (j - 2)) -
      α * ((r : ℂ) * (c₀ * z ^ q * (1 + (0 : ℂ) * z ^ j)) ^ (r - 1) * (c₀ * z ^ q * z ^ j)) := by
    simpa [Pi.sub_def, Pi.pow_def] using htot.deriv
  rw [htot_deriv, hS0]
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0, Nat.cast_zero, zero_mul] at hbal_exp
    omega
  have hrC : (r : ℂ) * (q : ℂ) = -2 * (p : ℂ) := by exact_mod_cast hbal_exp
  have hzq : (z ^ q) ^ r = ((z ^ 2) ^ p)⁻¹ := by
    rw [← zpow_natCast (z ^ q) r, ← zpow_mul, mul_comm q (r : ℤ), hbal_exp,
      show (-2 * (p : ℤ) : ℤ) = -((2 * p : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      pow_mul]
  have hpowr : (c₀ * z ^ q * (1 + (0 : ℂ) * z ^ j)) ^ (r - 1) * (c₀ * z ^ q * z ^ j) =
      c₀ ^ r * ((z ^ 2) ^ p)⁻¹ * z ^ j := by
    rw [zero_mul, add_zero, mul_one, ← mul_assoc, pow_sub_one_mul hr, mul_pow, hzq]
  have hpowp : ((1 - (q : ℂ) ^ 2) / (2 * z ^ 2)) ^ (p - 1) * z ^ (j - 2) =
      ((1 - (q : ℂ) ^ 2) / 2) ^ (p - 1) * ((z ^ 2) ^ p)⁻¹ * z ^ j := by
    rw [show (1 - (q : ℂ) ^ 2) / (2 * z ^ 2) = ((1 - (q : ℂ) ^ 2) / 2) / z ^ 2 by ring,
      div_pow, show j - 2 = j - (2 : ℕ) by ring, zpow_sub₀ hz, zpow_natCast,
      ← pow_sub_one_mul hp (z ^ 2), mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hval : (p : ℂ) * ((1 - (q : ℂ) ^ 2) / (2 * z ^ 2)) ^ (p - 1) *
        ((j : ℂ) * ((j : ℂ) ^ 2 - (q : ℂ) ^ 2) / (q : ℂ) * z ^ (j - 2)) -
      α * ((r : ℂ) * (c₀ * z ^ q * (1 + (0 : ℂ) * z ^ j)) ^ (r - 1) * (c₀ * z ^ q * z ^ j)) =
      ((p : ℂ) * ((1 - (q : ℂ) ^ 2) / 2) ^ (p - 1) * ((z ^ 2) ^ p)⁻¹ * z ^ j / (q : ℂ)) *
        ((fuchsPoly (q : ℝ) (j : ℝ) : ℝ) : ℂ) := by
    have hqC : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have h1 : (p : ℂ) * ((1 - (q : ℂ) ^ 2) / (2 * z ^ 2)) ^ (p - 1) *
        ((j : ℂ) * ((j : ℂ) ^ 2 - (q : ℂ) ^ 2) / (q : ℂ) * z ^ (j - 2)) =
        (p : ℂ) * (((1 - (q : ℂ) ^ 2) / (2 * z ^ 2)) ^ (p - 1) * z ^ (j - 2)) *
          ((j : ℂ) * ((j : ℂ) ^ 2 - (q : ℂ) ^ 2) / (q : ℂ)) := by ring
    have h2 : α * ((r : ℂ) * (c₀ * z ^ q * (1 + (0 : ℂ) * z ^ j)) ^ (r - 1) *
        (c₀ * z ^ q * z ^ j)) =
        (r : ℂ) * (α * c₀ ^ r) * ((z ^ 2) ^ p)⁻¹ * z ^ j := by
      rw [mul_assoc (r : ℂ), hpowr]
      ring
    have hp_split : ((1 - (q : ℂ) ^ 2) / 2) ^ p =
        ((1 - (q : ℂ) ^ 2) / 2) ^ (p - 1) * ((1 - (q : ℂ) ^ 2) / 2) :=
      (pow_sub_one_mul hp _).symm
    rw [h1, hpowp, h2, hbal_coeff, hp_split, fuchsPoly_apply]
    push_cast
    have hcore :
        (p : ℂ) * ((j : ℂ) * ((j : ℂ) ^ 2 - (q : ℂ) ^ 2) / (q : ℂ)) -
          (r : ℂ) * ((1 - (q : ℂ) ^ 2) / 2) =
        (p : ℂ) / (q : ℂ) * ((j : ℂ) ^ 3 - (q : ℂ) ^ 2 * (j : ℂ) + 1 - (q : ℂ) ^ 2) := by
      field_simp [hqC]
      linear_combination -(1 - (q : ℂ) ^ 2) * hrC
    linear_combination (((1 - (q : ℂ) ^ 2) / 2) ^ (p - 1) * ((z ^ 2) ^ p)⁻¹ * z ^ j) * hcore
  rw [hval, mul_eq_zero]
  have hpre : (p : ℂ) * ((1 - (q : ℂ) ^ 2) / 2) ^ (p - 1) * ((z ^ 2) ^ p)⁻¹ * z ^ j / (q : ℂ) ≠
      0 := by
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
    · exact Nat.cast_ne_zero.mpr hp
    · exact pow_ne_zero _ (div_ne_zero hq1 two_ne_zero)
    · exact inv_ne_zero (pow_ne_zero p (pow_ne_zero 2 hz))
    · exact zpow_ne_zero j hz
    · exact Int.cast_ne_zero.mpr hq
  rw [or_iff_right hpre, Complex.ofReal_eq_zero]

private lemma tendsto_of_continuousAt_zero {f g : ℂ → ℂ} {L : ℂ}
    (hg : ContinuousAt g 0) (hg0 : g 0 = L) (heq : ∀ z : ℂ, z ≠ 0 → g z = f z) :
    Tendsto f (𝓝[≠] 0) (𝓝 L) :=
  ((hg0 ▸ hg.tendsto).mono_left nhdsWithin_le_nhds).congr'
    (by filter_upwards [self_mem_nhdsWithin] with z hz; exact heq z hz)

/-- Dominant pole limit of `secondCanonicalRHS1` for $u(z) = z^{-2}$ ($p = 1, q = -2$), matching
$S_0(-2, z) = -\frac{3}{2 z^2}$. -/
theorem tendsto_mul_sq_secondCanonicalRHS1 (g₂ g₃ : ℂ) :
    Tendsto (fun z : ℂ ↦ z ^ 2 * secondCanonicalRHS1 g₂ g₃ (z ^ (-2 : ℤ)))
      (𝓝[≠] 0) (𝓝 (-3 / 2)) := by
  refine tendsto_of_continuousAt_zero
    (g := fun z ↦ -(3 / 8) * ((4 + g₂ * z ^ 4) ^ 2 + 32 * g₃ * z ^ 6) /
      (4 - g₂ * z ^ 4 - g₃ * z ^ 6))
    (by fun_prop (disch := norm_num)) (by norm_num) fun z hz ↦ ?_
  rw [secondCanonicalRHS1_apply, show z ^ (-2 : ℤ) = (z ^ 2)⁻¹ by simp, mul_div_assoc',
    ← mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 6 hz))]
  congr 1 <;> field_simp [hz]

/-- Exact Fuchs linearization for Row 1 ($\wp$, $p = 1, q = -2$) from `TauCeti.schwarzian` and
the dominant term of `secondCanonicalRHS1`. -/
theorem deriv_fuchsBalance_secondCanonicalRHS1_eq_zero_iff {z : ℂ} (hz : z ≠ 0) (j : ℤ) :
    deriv (fun ε : ℂ ↦
      TauCeti.schwarzian (fun w : ℂ ↦ w ^ (-2 : ℤ) * (1 + ε * w ^ j)) z -
        (-(3 / 2 : ℂ)) * (z ^ (-2 : ℤ) * (1 + ε * z ^ j))) 0 = 0 ↔
      fuchsPoly (-2) j = 0 := by
  have h := deriv_fuchsBalance_eq_zero_iff (c₀ := 1) (α := -(3 / 2 : ℂ)) (z := z) (p := 1)
    (r := 1) (q := -2) (j := j) one_ne_zero one_ne_zero hz (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  simpa using h

/-- Dominant pole limit of `secondCanonicalRHS2` for $u(z) = -2 z^{-3}$ ($p = 3, q = -3$),
matching $S_0(-3, z)^3 = (-4 z^{-2})^3 = -64 z^{-6}$. -/
theorem tendsto_mul_pow_six_secondCanonicalRHS2 (g₃ : ℂ) :
    Tendsto (fun z : ℂ ↦ z ^ 6 * secondCanonicalRHS2 g₃ (-2 * z ^ (-3 : ℤ)))
      (𝓝[≠] 0) (𝓝 (-64)) := by
  refine tendsto_of_continuousAt_zero
    (g := fun z ↦ -16 * (4 - 3 * g₃ * z ^ 6) ^ 3 / (4 + g₃ * z ^ 6) ^ 2)
    (by fun_prop (disch := norm_num)) (by norm_num) fun z hz ↦ ?_
  rw [secondCanonicalRHS2_apply, show z ^ (-3 : ℤ) = (z ^ 3)⁻¹ by simp, mul_div_assoc',
    ← mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 12 hz))]
  congr 1 <;> (field_simp [hz]; ring)

/-- Exact Fuchs linearization for Row 2 ($\wp'$, $p = 3, q = -3$) from `TauCeti.schwarzian` and
the dominant term of `secondCanonicalRHS2`. -/
theorem deriv_fuchsBalance_secondCanonicalRHS2_eq_zero_iff {z : ℂ} (hz : z ≠ 0) (j : ℤ) :
    deriv (fun ε : ℂ ↦
      TauCeti.schwarzian (fun w : ℂ ↦ (-2) * w ^ (-3 : ℤ) * (1 + ε * w ^ j)) z ^ 3 -
        (-16 : ℂ) * ((-2) * z ^ (-3 : ℤ) * (1 + ε * z ^ j)) ^ 2) 0 = 0 ↔
      fuchsPoly (-3) j = 0 := by
  have h := deriv_fuchsBalance_eq_zero_iff (c₀ := -2) (α := -16) (z := z) (p := 3) (r := 2)
    (q := -3) (j := j) (by norm_num) (by norm_num) hz (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  simpa using h

/-- Dominant pole limit of `secondCanonicalRHS3` for $u(z) = z^{-4}$ ($p = 2, q = -4$), matching
$S_0(-4, z)^2 = (-\frac{15}{2} z^{-2})^2 = \frac{225}{4} z^{-4}$. -/
theorem tendsto_mul_pow_four_secondCanonicalRHS3 (g₂ : ℂ) :
    Tendsto (fun z : ℂ ↦ z ^ 4 * secondCanonicalRHS3 g₂ (z ^ (-4 : ℤ)))
      (𝓝[≠] 0) (𝓝 (225 / 4)) := by
  refine tendsto_of_continuousAt_zero
    (g := fun z ↦ 9 * (80 - 24 * g₂ * z ^ 4 + 5 * g₂ ^ 2 * z ^ 8) ^ 2 /
      (64 * (4 - g₂ * z ^ 4) ^ 2))
    (by fun_prop (disch := norm_num)) (by norm_num) fun z hz ↦ ?_
  rw [secondCanonicalRHS3_apply, show z ^ (-4 : ℤ) = (z ^ 4)⁻¹ by simp, mul_div_assoc',
    ← mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 12 hz))]
  congr 1 <;> field_simp [hz]

/-- Exact Fuchs linearization for Row 3 ($\wp^2$, $p = 2, q = -4$) from `TauCeti.schwarzian` and
the dominant term of `secondCanonicalRHS3`. -/
theorem deriv_fuchsBalance_secondCanonicalRHS3_eq_zero_iff {z : ℂ} (hz : z ≠ 0) (j : ℤ) :
    deriv (fun ε : ℂ ↦
      TauCeti.schwarzian (fun w : ℂ ↦ w ^ (-4 : ℤ) * (1 + ε * w ^ j)) z ^ 2 -
        (225 / 4 : ℂ) * (z ^ (-4 : ℤ) * (1 + ε * z ^ j))) 0 = 0 ↔
      fuchsPoly (-4) j = 0 := by
  have h := deriv_fuchsBalance_eq_zero_iff (c₀ := 1) (α := 225 / 4) (z := z) (p := 2) (r := 1)
    (q := -4) (j := j) (by norm_num) one_ne_zero hz (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  simpa using h

/-- Dominant pole limit of `secondCanonicalRHS4` for $u(z) = z^{-6}$ ($p = 3, q = -6$), matching
$S_0(-6, z)^3 = (-\frac{35}{2} z^{-2})^3 = -\frac{42875}{8} z^{-6}$. -/
theorem tendsto_mul_pow_six_secondCanonicalRHS4 (g₃ : ℂ) :
    Tendsto (fun z : ℂ ↦ z ^ 6 * secondCanonicalRHS4 g₃ (z ^ (-6 : ℤ)))
      (𝓝[≠] 0) (𝓝 (-42875 / 8)) := by
  refine tendsto_of_continuousAt_zero
    (g := fun z ↦ -8 * (35 - 10 * g₃ * z ^ 6 + 2 * g₃ ^ 2 * z ^ 12) ^ 3 / (4 - g₃ * z ^ 6) ^ 3)
    (by fun_prop (disch := norm_num)) (by norm_num) fun z hz ↦ ?_
  rw [secondCanonicalRHS4_apply, show z ^ (-6 : ℤ) = (z ^ 6)⁻¹ by simp, mul_div_assoc',
    ← mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 30 hz))]
  congr 1 <;> field_simp [hz]

/-- Exact Fuchs linearization for Row 4 ($\wp^3$, $p = 3, q = -6$) from `TauCeti.schwarzian` and
the dominant term of `secondCanonicalRHS4`. -/
theorem deriv_fuchsBalance_secondCanonicalRHS4_eq_zero_iff {z : ℂ} (hz : z ≠ 0) (j : ℤ) :
    deriv (fun ε : ℂ ↦
      TauCeti.schwarzian (fun w : ℂ ↦ w ^ (-6 : ℤ) * (1 + ε * w ^ j)) z ^ 3 -
        (-42875 / 8 : ℂ) * (z ^ (-6 : ℤ) * (1 + ε * z ^ j))) 0 = 0 ↔
      fuchsPoly (-6) j = 0 := by
  have h := deriv_fuchsBalance_eq_zero_iff (c₀ := 1) (α := -42875 / 8) (z := z) (p := 3) (r := 1)
    (q := -6) (j := j) (by norm_num) one_ne_zero hz (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  simpa using h

/-- Dominant pole limit of `secondCanonicalRHS5` under $u = i a + v^{-1}$ with
$v(z) = \frac{2 i}{a^3} z^{-2}$ ($a \ne 0$, $p = 1, q = -2$), matching
$S_0(-2, z) = -\frac{3}{2 z^2}$. -/
theorem tendsto_mul_sq_secondCanonicalRHS5 {a : ℂ} (ha : a ≠ 0) :
    Tendsto
      (fun z : ℂ ↦
        z ^ 2 * secondCanonicalRHS5 a (Complex.I * a + ((2 * Complex.I / a ^ 3) * z ^ (-2 : ℤ))⁻¹))
      (𝓝[≠] 0) (𝓝 (-3 / 2)) := by
  refine tendsto_of_continuousAt_zero
    (g := fun z ↦ (-3 + 2 * a ^ 2 * z ^ 2 - a ^ 4 * z ^ 4 / 2) / (2 * (1 - a ^ 2 * z ^ 2 / 4)))
    (by fun_prop (disch := norm_num)) (by norm_num) fun z hz ↦ ?_
  rw [secondCanonicalRHS5_apply, show z ^ (-2 : ℤ) = (z ^ 2)⁻¹ by simp, mul_div_assoc',
    ← mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 4 ha) (pow_ne_zero 2 hz))]
  congr 1 <;> (field_simp [ha, hz, Complex.I_ne_zero]; rw [Complex.I_sq]; ring)

/-- Exact Fuchs linearization for Row 5 ($a / \sinh(a z)$, $v = (u - i a)^{-1}$, $p = 1, q = -2$)
from `TauCeti.schwarzian` and the dominant term of `secondCanonicalRHS5`. -/
theorem deriv_fuchsBalance_secondCanonicalRHS5_eq_zero_iff {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0)
    (j : ℤ) :
    deriv (fun ε : ℂ ↦
      TauCeti.schwarzian (fun w : ℂ ↦ (2 * Complex.I / a ^ 3) * w ^ (-2 : ℤ) * (1 + ε * w ^ j)) z -
        (3 * Complex.I * a ^ 3 / 4 : ℂ) *
          ((2 * Complex.I / a ^ 3) * z ^ (-2 : ℤ) * (1 + ε * z ^ j))) 0 = 0 ↔
      fuchsPoly (-2) j = 0 := by
  have hc₀ : 2 * Complex.I / a ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (pow_ne_zero 3 ha)
  have hbal : (3 * Complex.I * a ^ 3 / 4 : ℂ) * (2 * Complex.I / a ^ 3) ^ 1 =
      ((1 - ((-2 : ℤ) : ℂ) ^ 2) / 2) ^ 1 := by
    field_simp [ha]
    rw [Complex.I_sq]
    norm_num
  have h := deriv_fuchsBalance_eq_zero_iff (c₀ := 2 * Complex.I / a ^ 3)
    (α := 3 * Complex.I * a ^ 3 / 4) (z := z) (p := 1) (r := 1) (q := -2) (j := j)
    one_ne_zero hc₀ hz (by norm_num) (by norm_num) (by norm_num) hbal
  simpa using h

end Papers.arxiv_2208_04470

end
