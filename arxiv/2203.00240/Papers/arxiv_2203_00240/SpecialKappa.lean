module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akanksha Saxena, J. P. Jaiswal, K. R.
   Pardasani, "Convergence Criteria of a Three Step Scheme under generalized Lipschitz Condition
   in Banach Spaces", arXiv:2203.00240 (v1), https://arxiv.org/abs/2203.00240. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2203_00240.Defs
public import Papers.arxiv_2203_00240.RayAverage
public import Papers.arxiv_2203_00240.Uniqueness
public import Papers.arxiv_2203_00240.WeakAverage

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Special $\kappa$-Functions and Restricted-Ball Refinements

This module formalizes Section 5's special-$\kappa$ corollaries and the restricted-ball
refinement in Remark 5.4(b) from
`arXiv:2203.00240v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_00240.holderKappa`, `Papers.arxiv_2203_00240.integral_holderKappa`,
  `Papers.arxiv_2203_00240.crossRayIntegral_holderKappa_diag`: power-law Hölder kernel
  $\kappa(u) = c a u^{a-1}$ ($u > 0$) and its exact single-ray and diagonal cross-ray integrals.
* `Papers.arxiv_2203_00240.corollary_5_1_repaired`: repaired Hölder weak-average local
  convergence (Corollary 5.1, Eqs. (5.34)–(5.37)).
* `Papers.arxiv_2203_00240.corollary_5_2`: center-only Hölder local convergence
  (Corollary 5.2, Eqs. (5.38)–(5.40)).
* `Papers.arxiv_2203_00240.corollary_5_3`: center-only Wang-type rational kernel local
  convergence (Corollary 5.3, Eqs. (5.41)–(5.43)).
* `Papers.arxiv_2203_00240.remark_5_4_b`, `Papers.arxiv_2203_00240.remark_5_4_b_const`:
  restricted-ball refinement on $B(x^*, \delta) \cap B(x^*, \overline{\delta})$ for general
  integrable kernels and constant Lipschitz constants (Remark 5.4(b), Eq. (5.44)).

## Source correspondence

* Hölder weak-average specialization (Corollary 5.1) $\leftrightarrow$
  `corollary_5_1_repaired`.
* Center-only Hölder specialization (Corollary 5.2) $\leftrightarrow$ `corollary_5_2`.
* Center-only Wang rational-kernel specialization (Corollary 5.3) $\leftrightarrow$
  `corollary_5_3`.
* Remark 5.4(b) restricted-ball extension $\leftrightarrow$ `remark_5_4_b`,
  `remark_5_4_b_const`.

## Formalization Notes

* **Cross-ray radius and rate constant in Corollary 5.1**: Inherited from Theorem 5.1,
  replacing the literal cross-point bound Eq. (2.3) by single-ray and cross-ray Hölder
  conditions yields the diagonal cross-ray integral
  $\frac{c (2\delta)^a (2^{a+1} - 1)}{a + 1}$ and repaired radius
  $\delta = \left(\frac{a + 1}{2^a (c_0 (a + 1) + c (2^{a+1} - 1))}\right)^{1/a}$ in
  `corollary_5_1_repaired`. Also, Eq. (5.37) prints $q_1$ with the first-moment factor
  $ca/(a+1)$, whereas the linear weak-average ratio uses $\int_0^{2\rho(x_0)} \kappa(u)\,du$
  giving numerator $c 2^a \rho(x_0)^a$.
* **Restricted-ball condition in Remark 5.4(b) (Eq. (5.44))**: Eq. (5.44) in the source prints
  $\|G(x) - G(y^\tau)\|$ without $[G'(x^*)]^{-1}$ or derivatives and repeats the unguarded
  $\tau = 1$ cross-point range from Eq. (2.3); `remark_5_4_b` uses the repaired
  `IsRayAverageLipschitz` and `IsCrossRayAverageLipschitz` conditions on $\widetilde{B}$ for
  general integrable kernels $\kappa_0, \kappa, \overline{\kappa}$, with `remark_5_4_b_const`
  specializing to constant Lipschitz parameters.
* **Guarded order-factor bounds and genuine contractions**: Whenever $y_0, z_0 \ne x^*$, the
  explicit factors `crossRayOrderFactor` and `centerOrderFactor` satisfy $\ge 1$ and diverge;
  `corollary_5_1_repaired`, `corollary_5_2`, and `remark_5_4_b` guard those divisions with
  $x_0, y_0, z_0 \ne x^*$, include the exact finite-step branch $y_0 = x^* \lor z_0 = x^*$,
  and additionally prove genuine contracting order-$(1 + 3a + a^2)$ bounds with $0 \le E < 1$.
-/

public section

open MeasureTheory Set Filter

namespace Papers.arxiv_2203_00240

/-! ### Power-Law Hölder Kernel and Closed-Form Integrals -/

section HolderKernel

/-- Power-law Hölder generalized Lipschitz kernel $\kappa(u) = c a u^{a-1}$ for $u > 0$ (and $0$
for $u \le 0$). -/
@[expose] noncomputable def holderKappa (c a u : ℝ) : ℝ :=
  if 0 < u then c * a * u ^ (a - 1) else 0

theorem holderKappa_def (c a u : ℝ) :
    holderKappa c a u = if 0 < u then c * a * u ^ (a - 1) else 0 := rfl

private lemma holderKappa_of_pos (c a : ℝ) {u : ℝ} (hu : 0 < u) :
    holderKappa c a u = c * a * u ^ (a - 1) := by
  rw [holderKappa_def]
  split_ifs
  rfl

private lemma intervalIntegrable_holderKappa {c a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    IntervalIntegrable (holderKappa c a) volume 0 r := by
  have hBase : IntervalIntegrable (fun u : ℝ ↦ (c * a) * u ^ (a - 1)) volume 0 r :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).const_mul (c * a)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr] at hBase ⊢
  exact hBase.congr_fun (fun _ hu ↦ (holderKappa_of_pos c a hu.1).symm) measurableSet_Ioc

/-- Exact interval integral of `holderKappa` on $[0, r]$ for $a > 0$ and $r \ge 0$:
$\int_0^r c a u^{a-1}\,du = c r^a$. -/
theorem integral_holderKappa {c a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ u in (0 : ℝ)..r, holderKappa c a u) = c * r ^ a := by
  have hCongr :
      (∫ u in (0 : ℝ)..r, holderKappa c a u) = ∫ u in (0 : ℝ)..r, (c * a) * u ^ (a - 1) := by
    rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le hr]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hu ↦ holderKappa_of_pos c a hu.1
  rw [hCongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < a - 1))]
  have hexp : a - 1 + 1 = a := by ring
  rw [hexp, Real.zero_rpow ha.ne', sub_zero]
  field_simp [ha.ne']

/-- Closed-form diagonal cross-ray integral for `holderKappa` when $a > 0$ and $\delta \ge 0$:
$\mathrm{crossRayIntegral}(\kappa_{c,a}, \delta, \delta) =
\frac{c (2\delta)^a (2^{a+1} - 1)}{a + 1}$. -/
theorem crossRayIntegral_holderKappa_diag {c a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    crossRayIntegral (holderKappa c a) δ δ =
      c * (2 * δ) ^ a * (2 ^ (a + 1) - 1) / (a + 1) := by
  rw [crossRayIntegral_def]
  have hInner : EqOn
      (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..(2 * (δ + τ * δ)), holderKappa c a u)
      (fun τ : ℝ ↦ (c * (2 * δ) ^ a) * (τ + 1) ^ a) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro τ hτ
    dsimp only
    have h2 : 0 ≤ 2 * (δ + τ * δ) := by nlinarith [hτ.1]
    rw [integral_holderKappa ha h2]
    have hsplit : 2 * (δ + τ * δ) = (2 * δ) * (τ + 1) := by ring
    rw [hsplit, Real.mul_rpow (by positivity) (by linarith [hτ.1])]
    ring
  rw [intervalIntegral.integral_congr hInner, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ x ^ a) 1,
    zero_add, integral_rpow (Or.inl (by linarith : -1 < a)), Real.one_rpow]
  have h12 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h12]
  ring

private lemma holderKappa_nonneg {c a R : ℝ} (hc : 0 ≤ c) (ha : 0 < a) :
    ∀ u ∈ Icc 0 R, 0 ≤ holderKappa c a u := by
  intro u _
  rw [holderKappa_def]
  split_ifs with hu
  · exact mul_nonneg (mul_nonneg hc ha.le) (Real.rpow_nonneg hu.le _)
  · exact le_rfl

private lemma holderKappa_pos_on_Ioo {c a R : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∀ u ∈ Ioo 0 R, 0 < holderKappa c a u := by
  intro u hu
  rw [holderKappa_of_pos c a hu.1]
  exact mul_pos (mul_pos hc ha) (Real.rpow_pos_of_pos hu.1 _)

private lemma monotoneOn_weakAverageFn_holderKappa {c a R : ℝ} :
    MonotoneOn (weakAverageFn a (holderKappa c a)) (Ioc 0 R) := by
  intro u hu v hv _
  have hEval : ∀ w : ℝ, 0 < w → weakAverageFn a (holderKappa c a) w = c * a := by
    intro w hw
    rw [weakAverageFn_def, holderKappa_of_pos c a hw]
    have hmul : w ^ (1 - a) * (c * a * w ^ (a - 1)) = c * a * (w ^ (1 - a) * w ^ (a - 1)) := by
      ring
    rw [hmul, ← Real.rpow_add hw]
    have hz : 1 - a + (a - 1) = 0 := by ring
    rw [hz, Real.rpow_zero, mul_one]
  rw [hEval u hu.1, hEval v hv.1]

end HolderKernel

/-! ### Repaired Hölder Weak-Average Convergence -/

section SpecialKappaCorollaries

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Repaired Hölder specialization of weak $\kappa$-average convergence for
$\kappa(u) = c a u^{a-1}$ and $\kappa_0(u) = c_0 a u^{a-1}$ ($0 < a < 1$, $c, c_0 > 0$) with
radius $\delta = \left(\frac{a+1}{2^a (c_0 (a+1) + c (2^{a+1} - 1))}\right)^{1/a}$, including
per-substep bounds, exact one-step convergence when $y_0 = x^* \lor z_0 = x^*$, guarded
`crossRayOrderFactor` ($\ge 1$) bounds, and a genuine contracting order-$(1 + 3a + a^2)$ bound. -/
theorem corollary_5_1_repaired [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar x₀ : X} {δ a c c₀ : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (hc : 0 < c) (hc₀ : 0 < c₀)
    (hδ_eq : δ = ((a + 1) / (2 ^ a * (c₀ * (a + 1) + c * (2 ^ (a + 1) - 1)))) ^ (1 / a))
    (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip₀ : IsAverageCenterLipschitz G xStar δ (holderKappa c₀ a))
    (hLipRay : IsRayAverageLipschitz G xStar δ (holderKappa c a))
    (hLipCross : IsCrossRayAverageLipschitz G xStar δ (holderKappa c a))
    (hx₀ : x₀ ∈ Metric.ball xStar δ) :
    0 < δ ∧
      crossRayIntegral (holderKappa c a) δ δ +
          (∫ u in (0 : ℝ)..(2 * δ), holderKappa c₀ a u) = 1 ∧
      weakRateQ1 xStar (holderKappa c a) (holderKappa c₀ a) x₀ =
        c * 2 ^ a * (radialDist xStar x₀) ^ a /
          (1 - c₀ * 2 ^ a * (radialDist xStar x₀) ^ a) ∧
      weakRateQ1 xStar (holderKappa c a) (holderKappa c₀ a) x₀ < 1 ∧
      crossRayRateC2 G xStar (holderKappa c a) (holderKappa c₀ a) x₀ < 1 ∧
      crossRayRateC3 G xStar (holderKappa c a) (holderKappa c₀ a) x₀ < 1 ∧
      (∀ t : ℕ, newtonTraubIter G x₀ t ∈ Metric.ball xStar δ) ∧
      (∀ t : ℕ,
        let xt := newtonTraubIter G x₀ t
        let yt := newtonTraubY G xt
        let zt := newtonTraubZ G xt
        radialDist xStar yt ≤
          (∫ u in (0 : ℝ)..(2 * radialDist xStar xt), holderKappa c a u * u) /
            (2 * (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar xt), holderKappa c₀ a u)) ∧
          radialDist xStar yt ≤
            weakRateQ1 xStar (holderKappa c a) (holderKappa c₀ a) x₀ * radialDist xStar xt ∧
          radialDist xStar zt ≤
            (crossRayIntegral (holderKappa c a) (radialDist xStar xt) (radialDist xStar yt) /
              (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar xt), holderKappa c₀ a u)) *
              radialDist xStar yt ∧
          radialDist xStar zt ≤
            crossRayRateC2 G xStar (holderKappa c a) (holderKappa c₀ a) x₀ *
              weakRateQ1 xStar (holderKappa c a) (holderKappa c₀ a) x₀ * radialDist xStar xt ∧
          radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
            (crossRayIntegral (holderKappa c a) (radialDist xStar yt) (radialDist xStar zt) /
              (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar yt), holderKappa c₀ a u)) *
              radialDist xStar zt ∧
          radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
            crossRayRateC3 G xStar (holderKappa c a) (holderKappa c₀ a) x₀ *
              crossRayRateC2 G xStar (holderKappa c a) (holderKappa c₀ a) x₀ *
              weakRateQ1 xStar (holderKappa c a) (holderKappa c₀ a) x₀ * radialDist xStar xt) ∧
      (∀ t : ℕ,
        radialDist xStar (newtonTraubIter G x₀ t) ≤
          (weakRateQ1 xStar (holderKappa c a) (holderKappa c₀ a) x₀ *
            crossRayRateC2 G xStar (holderKappa c a) (holderKappa c₀ a) x₀ *
            crossRayRateC3 G xStar (holderKappa c a) (holderKappa c₀ a) x₀) ^ t *
            radialDist xStar x₀) ∧
      Tendsto (newtonTraubIter G x₀) atTop (nhds xStar) ∧
      (newtonTraubY G x₀ = xStar ∨ newtonTraubZ G x₀ = xStar →
        ∀ t : ℕ, 1 ≤ t → newtonTraubIter G x₀ t = xStar) ∧
      (x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar → ∀ t : ℕ,
        radialDist xStar (newtonTraubIter G x₀ t) ≤
          (crossRayOrderFactor G xStar (holderKappa c a) (holderKappa c₀ a) x₀) ^
              ((1 + 3 * a + a ^ 2) ^ t - 1) *
            radialDist xStar x₀) ∧
      (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
        ∀ t : ℕ,
          radialDist xStar (newtonTraubIter G x₀ t) ≤
            E ^ ((1 + 3 * a + a ^ 2) ^ t - 1) * radialDist xStar x₀) := by
  have h2pow_gt : 1 < (2 : ℝ) ^ (a + 1) := Real.one_lt_rpow one_lt_two (by linarith)
  have h2pow_sub_pos : 0 < (2 : ℝ) ^ (a + 1) - 1 := sub_pos.mpr h2pow_gt
  have h2a_pos : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos two_pos a
  have hDen_pos : 0 < c₀ * (a + 1) + c * (2 ^ (a + 1) - 1) := by positivity
  have hBase_pos : 0 < (a + 1) / (2 ^ a * (c₀ * (a + 1) + c * (2 ^ (a + 1) - 1))) := by positivity
  have hδ_pos : 0 < δ := by rw [hδ_eq]; exact Real.rpow_pos_of_pos hBase_pos _
  have hδ_pow : δ ^ a = (a + 1) / (2 ^ a * (c₀ * (a + 1) + c * (2 ^ (a + 1) - 1))) := by
    rw [hδ_eq, ← Real.rpow_mul hBase_pos.le, one_div_mul_cancel ha₀.ne', Real.rpow_one]
  have h2δ_pow : (2 * δ) ^ a = (a + 1) / (c₀ * (a + 1) + c * (2 ^ (a + 1) - 1)) := by
    rw [Real.mul_rpow two_pos.le hδ_pos.le, hδ_pow]
    field_simp [h2a_pos.ne', hDen_pos.ne']
  have hBudget :
      crossRayIntegral (holderKappa c a) δ δ +
        (∫ u in (0 : ℝ)..(2 * δ), holderKappa c₀ a u) = 1 := by
    rw [crossRayIntegral_holderKappa_diag ha₀ hδ_pos.le,
      integral_holderKappa ha₀ (by positivity), h2δ_pow]
    have ha1_ne : a + 1 ≠ 0 := by linarith
    field_simp [ha1_ne, hDen_pos.ne']
    ring
  have hQ1_eq :
      weakRateQ1 xStar (holderKappa c a) (holderKappa c₀ a) x₀ =
        c * 2 ^ a * (radialDist xStar x₀) ^ a /
          (1 - c₀ * 2 ^ a * (radialDist xStar x₀) ^ a) := by
    have hrx₀_nn := radialDist_nonneg xStar x₀
    rw [weakRateQ1_def, integral_holderKappa ha₀ (by positivity),
      integral_holderKappa ha₀ (by positivity),
      Real.mul_rpow two_pos.le hrx₀_nn]
    ring
  have hInt₀ := intervalIntegrable_holderKappa (c := c₀) ha₀ (by positivity : 0 ≤ 2 * δ)
  have hInt := intervalIntegrable_holderKappa (c := c) ha₀ (by positivity : 0 ≤ 4 * δ)
  have hNonneg₀ := holderKappa_nonneg (R := 2 * δ) hc₀.le ha₀
  have hNonneg := holderKappa_nonneg (R := 4 * δ) hc.le ha₀
  have hPos := holderKappa_pos_on_Ioo (R := 4 * δ) hc ha₀
  obtain ⟨⟨_, hq₁_lt⟩, ⟨_, hC₂_lt⟩, ⟨_, hC₃_lt⟩, hMem, hSubs, hGeom, hTendsto⟩ :=
    theorem_5_1_linear_repaired hδ_pos hRoot hDiff hCont hInv hLip₀ hLipRay hLipCross
      hInt₀ hNonneg₀ hInt hNonneg hPos hBudget.le hx₀
  obtain ⟨_, hFinite, _, _, _, hOrd, hContract⟩ :=
    theorem_5_1_order_repaired hδ_pos ha₀.le ha₁.le hRoot hDiff hCont hInv hLip₀
      hLipRay hLipCross hInt₀ hNonneg₀ hInt hNonneg hPos
      monotoneOn_weakAverageFn_holderKappa hBudget.le hx₀
  exact ⟨hδ_pos, hBudget, hQ1_eq, hq₁_lt, hC₂_lt, hC₃_lt, hMem, hSubs, hGeom, hTendsto,
    hFinite, hOrd, hContract⟩

/-! ### Center-Only Hölder Convergence -/

/-- Center-only Hölder local convergence when
$\|[G'(x^*)]^{-1}(G'(x) - G'(x^*))\| \le c_0 2^a \rho(x)^a$ on $B(x^*, \delta)$ ($0 < a < 1$,
$c_0 > 0$) with $\delta = \left(\frac{1}{3 c_0 2^a}\right)^{1/a}$, including exact finite-step
convergence when $y_0 = x^* \lor z_0 = x^*$, guarded `centerOrderFactor` ($\ge 1$) bounds, and a
genuine contracting order-$(1 + 3a + a^2)$ bound. -/
theorem corollary_5_2 [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar x₀ : X} {δ a c₀ : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (hc₀ : 0 < c₀)
    (hδ_eq : δ = (1 / (3 * c₀ * 2 ^ a)) ^ (1 / a))
    (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hCenterBound : ∀ x ∈ Metric.ball xStar δ,
      ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G xStar)‖ ≤
        c₀ * 2 ^ a * (radialDist xStar x) ^ a)
    (hx₀ : x₀ ∈ Metric.ball xStar δ) :
    let κ₀ := holderKappa c₀ a
    0 < δ ∧
      centerRateQ1 xStar κ₀ x₀ =
        c₀ * 2 ^ (a + 1) * (radialDist xStar x₀) ^ a /
          (1 - c₀ * 2 ^ a * (radialDist xStar x₀) ^ a) ∧
      centerRateQ2 G xStar κ₀ x₀ =
        c₀ * 2 ^ a * ((radialDist xStar x₀) ^ a +
            (radialDist xStar (newtonTraubY G x₀)) ^ a) /
          (1 - c₀ * 2 ^ a * (radialDist xStar x₀) ^ a) ∧
      centerRateQ3 G xStar κ₀ x₀ =
        c₀ * 2 ^ a * ((radialDist xStar (newtonTraubY G x₀)) ^ a +
            (radialDist xStar (newtonTraubZ G x₀)) ^ a) /
          (1 - c₀ * 2 ^ a * (radialDist xStar (newtonTraubY G x₀)) ^ a) ∧
      centerRateQ1 xStar κ₀ x₀ < 1 ∧
      centerRateQ2 G xStar κ₀ x₀ < 1 ∧
      centerRateQ3 G xStar κ₀ x₀ < 1 ∧
      (∀ t : ℕ, newtonTraubIter G x₀ t ∈ Metric.ball xStar δ) ∧
      (∀ t : ℕ,
        let xt := newtonTraubIter G x₀ t
        let yt := newtonTraubY G xt
        let zt := newtonTraubZ G xt
        radialDist xStar yt ≤
          ((2 * ∫ u in (0 : ℝ)..(2 * radialDist xStar xt), κ₀ u) /
            (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar xt), κ₀ u)) * radialDist xStar xt ∧
          radialDist xStar yt ≤ centerRateQ1 xStar κ₀ x₀ * radialDist xStar xt ∧
          radialDist xStar zt ≤
            (((∫ u in (0 : ℝ)..(2 * radialDist xStar xt), κ₀ u) +
                ∫ u in (0 : ℝ)..(2 * radialDist xStar yt), κ₀ u) /
              (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar xt), κ₀ u)) * radialDist xStar yt ∧
          radialDist xStar zt ≤
            centerRateQ2 G xStar κ₀ x₀ * centerRateQ1 xStar κ₀ x₀ * radialDist xStar xt ∧
          radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
            (((∫ u in (0 : ℝ)..(2 * radialDist xStar yt), κ₀ u) +
                ∫ u in (0 : ℝ)..(2 * radialDist xStar zt), κ₀ u) /
              (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar yt), κ₀ u)) * radialDist xStar zt ∧
          radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
            centerRateQ3 G xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
              centerRateQ1 xStar κ₀ x₀ * radialDist xStar xt) ∧
      (∀ t : ℕ,
        radialDist xStar (newtonTraubIter G x₀ t) ≤
          (centerRateQ1 xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
            centerRateQ3 G xStar κ₀ x₀) ^ t * radialDist xStar x₀) ∧
      Tendsto (newtonTraubIter G x₀) atTop (nhds xStar) ∧
      (newtonTraubY G x₀ = xStar ∨ newtonTraubZ G x₀ = xStar →
        ∀ t : ℕ, 1 ≤ t → newtonTraubIter G x₀ t = xStar) ∧
      (x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar → ∀ t : ℕ,
        radialDist xStar (newtonTraubIter G x₀ t) ≤
          (centerOrderFactor G xStar κ₀ x₀) ^ ((1 + 3 * a + a ^ 2) ^ t - 1) *
            radialDist xStar x₀) ∧
      (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
        ∀ t : ℕ,
          radialDist xStar (newtonTraubIter G x₀ t) ≤
            E ^ ((1 + 3 * a + a ^ 2) ^ t - 1) * radialDist xStar x₀) := by
  dsimp only
  have h2a_pos : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos two_pos a
  have hBase_pos : 0 < 1 / (3 * c₀ * 2 ^ a) := by positivity
  have hδ_pos : 0 < δ := by rw [hδ_eq]; exact Real.rpow_pos_of_pos hBase_pos _
  have hLip₀ : IsAverageCenterLipschitz G xStar δ (holderKappa c₀ a) := by
    rw [isAverageCenterLipschitz_iff]
    intro x hx
    rw [integral_holderKappa ha₀ (mul_nonneg two_pos.le (radialDist_nonneg _ _)),
      Real.mul_rpow two_pos.le (radialDist_nonneg _ _), ← mul_assoc]
    exact hCenterBound x hx
  have hRadius : (∫ u in (0 : ℝ)..(2 * δ), holderKappa c₀ a u) ≤ 1 / 3 := by
    rw [integral_holderKappa ha₀ (by positivity), Real.mul_rpow two_pos.le hδ_pos.le,
      hδ_eq, ← Real.rpow_mul hBase_pos.le, one_div_mul_cancel ha₀.ne', Real.rpow_one]
    field_simp [hc₀.ne', h2a_pos.ne']
    exact le_rfl
  have hInt₀ := intervalIntegrable_holderKappa (c := c₀) ha₀ (by positivity : 0 ≤ 2 * δ)
  have hNonneg₀ := holderKappa_nonneg (R := 2 * δ) hc₀.le ha₀
  have hPos₀ := holderKappa_pos_on_Ioo (R := 2 * δ) hc₀ ha₀
  obtain ⟨⟨_, hq₁_lt⟩, ⟨_, hq₂_lt⟩, ⟨_, hq₃_lt⟩, hMem, hSubs, hGeom, hTendsto⟩ :=
    theorem_5_2_linear hδ_pos hRoot hDiff hCont hInv hLip₀ hInt₀ hNonneg₀ hPos₀ hRadius hx₀
  have hEval2 : ∀ p : X,
      (∫ u in (0 : ℝ)..(2 * radialDist xStar p), holderKappa c₀ a u) =
        c₀ * 2 ^ a * (radialDist xStar p) ^ a := fun p ↦ by
    rw [integral_holderKappa ha₀ (mul_nonneg two_pos.le (radialDist_nonneg _ _)),
      Real.mul_rpow two_pos.le (radialDist_nonneg _ _), mul_assoc]
  have hQ1_eq : centerRateQ1 xStar (holderKappa c₀ a) x₀ =
      c₀ * 2 ^ (a + 1) * (radialDist xStar x₀) ^ a /
        (1 - c₀ * 2 ^ a * (radialDist xStar x₀) ^ a) := by
    rw [centerRateQ1_def, hEval2 x₀, Real.rpow_add two_pos, Real.rpow_one]
    ring
  have hQ2_eq : centerRateQ2 G xStar (holderKappa c₀ a) x₀ =
      c₀ * 2 ^ a * ((radialDist xStar x₀) ^ a +
          (radialDist xStar (newtonTraubY G x₀)) ^ a) /
        (1 - c₀ * 2 ^ a * (radialDist xStar x₀) ^ a) := by
    rw [centerRateQ2_def, hEval2 x₀, hEval2 (newtonTraubY G x₀)]
    ring
  have hQ3_eq : centerRateQ3 G xStar (holderKappa c₀ a) x₀ =
      c₀ * 2 ^ a * ((radialDist xStar (newtonTraubY G x₀)) ^ a +
          (radialDist xStar (newtonTraubZ G x₀)) ^ a) /
        (1 - c₀ * 2 ^ a * (radialDist xStar (newtonTraubY G x₀)) ^ a) := by
    rw [centerRateQ3_def, hEval2 (newtonTraubY G x₀), hEval2 (newtonTraubZ G x₀)]
    ring
  refine ⟨hδ_pos, hQ1_eq, hQ2_eq, hQ3_eq, hq₁_lt, hq₂_lt, hq₃_lt, hMem, hSubs, hGeom, hTendsto,
    ?_⟩
  exact theorem_5_2_order hδ_pos ha₀.le ha₁.le hRoot hDiff hCont hInv hLip₀ hInt₀ hNonneg₀
    hPos₀ monotoneOn_weakAverageFn_holderKappa hRadius hx₀

/-! ### Center-Only Rational Wang-Type Kernel Convergence -/

private lemma integral_wang_kernel {γ c₀ r : ℝ} (hγ : 0 < γ) (hr₀ : 0 ≤ r) (hγr : γ * r < 1) :
    (∫ u in (0 : ℝ)..r, 2 * γ * c₀ / (1 - γ * u) ^ 3) = c₀ / (1 - γ * r) ^ 2 - c₀ := by
  have hPos_on : ∀ u ∈ uIcc 0 r, 0 < 1 - γ * u := by
    rw [uIcc_of_le hr₀]
    intro u hu
    have : γ * u ≤ γ * r := mul_le_mul_of_nonneg_left hu.2 hγ.le
    linarith
  have hDeriv : ∀ u ∈ uIcc 0 r,
      HasDerivAt (fun t : ℝ ↦ c₀ / (1 - γ * t) ^ 2) (2 * γ * c₀ / (1 - γ * u) ^ 3) u := by
    intro u hu
    have hgu_pos := hPos_on u hu
    have hg : HasDerivAt (fun t : ℝ ↦ 1 - γ * t) (-γ) u :=
      (((hasDerivAt_id u).const_mul γ).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hinv := (hg.pow 2).inv (pow_ne_zero 2 hgu_pos.ne')
    have hmul := (hinv.const_mul c₀).congr_deriv (by
      change c₀ * (-(2 * (1 - γ * u) ^ 1 * -γ) / ((1 - γ * u) ^ 2) ^ 2) =
        2 * γ * c₀ / (1 - γ * u) ^ 3
      field_simp [hgu_pos.ne'])
    have hfun : (fun y : ℝ ↦ c₀ * ((fun t : ℝ ↦ 1 - γ * t) ^ 2)⁻¹ y) =
        fun t ↦ c₀ / (1 - γ * t) ^ 2 := by
      ext t; simp [div_eq_mul_inv]
    rwa [hfun] at hmul
  have hCont_int : ContinuousOn (fun u : ℝ ↦ 2 * γ * c₀ / (1 - γ * u) ^ 3) (uIcc 0 r) := by
    refine continuousOn_const.div ?_ (fun u hu ↦ pow_ne_zero 3 (hPos_on u hu).ne')
    exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hCont_int.intervalIntegrable)]
  simp

/-- Center-only rational Wang-type local convergence when
$\|[G'(x^*)]^{-1}(G'(x) - G'(x^*))\| \le \frac{c_0}{(1 - 2\gamma\rho(x))^2} - c_0$ on
$B(x^*, \delta)$ ($\gamma > 0$, $c_0 > 0$) with
$\delta = \frac{3 c_0 + 1 - \sqrt{3 c_0 (3 c_0 + 1)}}{2 \gamma (3 c_0 + 1)}$. -/
theorem corollary_5_3 [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar x₀ : X} {δ γ c₀ : ℝ}
    (hγ : 0 < γ) (hc₀ : 0 < c₀)
    (hδ_eq : δ = (3 * c₀ + 1 - Real.sqrt (3 * c₀ * (3 * c₀ + 1))) / (2 * γ * (3 * c₀ + 1)))
    (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hCenterBound : ∀ x ∈ Metric.ball xStar δ,
      ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G xStar)‖ ≤
        c₀ / (1 - 2 * γ * radialDist xStar x) ^ 2 - c₀)
    (hx₀ : x₀ ∈ Metric.ball xStar δ) :
    let κ₀ : ℝ → ℝ := fun u ↦ 2 * γ * c₀ / (1 - γ * u) ^ 3
    let rx₀ := radialDist xStar x₀
    let ry₀ := radialDist xStar (newtonTraubY G x₀)
    let rz₀ := radialDist xStar (newtonTraubZ G x₀)
    0 < δ ∧ 2 * γ * δ < 1 ∧
      centerRateQ1 xStar κ₀ x₀ =
        (2 * c₀ - 2 * c₀ * (1 - 2 * γ * rx₀) ^ 2) /
          ((1 - 2 * γ * rx₀) ^ 2 * (1 + c₀) - c₀) ∧
      centerRateQ2 G xStar κ₀ x₀ =
        ((c₀ - c₀ * (1 - 2 * γ * rx₀) ^ 2) * (1 - 2 * γ * ry₀) ^ 2 +
            (c₀ - c₀ * (1 - 2 * γ * ry₀) ^ 2) * (1 - 2 * γ * rx₀) ^ 2) /
          (((1 - 2 * γ * rx₀) ^ 2 * (1 + c₀) - c₀) * (1 - 2 * γ * ry₀) ^ 2) ∧
      centerRateQ3 G xStar κ₀ x₀ =
        ((c₀ - c₀ * (1 - 2 * γ * ry₀) ^ 2) * (1 - 2 * γ * rz₀) ^ 2 +
            (c₀ - c₀ * (1 - 2 * γ * rz₀) ^ 2) * (1 - 2 * γ * ry₀) ^ 2) /
          (((1 - 2 * γ * ry₀) ^ 2 * (1 + c₀) - c₀) * (1 - 2 * γ * rz₀) ^ 2) ∧
      centerRateQ1 xStar κ₀ x₀ < 1 ∧
      centerRateQ2 G xStar κ₀ x₀ < 1 ∧
      centerRateQ3 G xStar κ₀ x₀ < 1 ∧
      (∀ t : ℕ, newtonTraubIter G x₀ t ∈ Metric.ball xStar δ) ∧
      (∀ t : ℕ,
        let xt := newtonTraubIter G x₀ t
        let yt := newtonTraubY G xt
        let zt := newtonTraubZ G xt
        radialDist xStar yt ≤
          ((2 * ∫ u in (0 : ℝ)..(2 * radialDist xStar xt), κ₀ u) /
            (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar xt), κ₀ u)) * radialDist xStar xt ∧
          radialDist xStar yt ≤ centerRateQ1 xStar κ₀ x₀ * radialDist xStar xt ∧
          radialDist xStar zt ≤
            (((∫ u in (0 : ℝ)..(2 * radialDist xStar xt), κ₀ u) +
                ∫ u in (0 : ℝ)..(2 * radialDist xStar yt), κ₀ u) /
              (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar xt), κ₀ u)) * radialDist xStar yt ∧
          radialDist xStar zt ≤
            centerRateQ2 G xStar κ₀ x₀ * centerRateQ1 xStar κ₀ x₀ * radialDist xStar xt ∧
          radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
            (((∫ u in (0 : ℝ)..(2 * radialDist xStar yt), κ₀ u) +
                ∫ u in (0 : ℝ)..(2 * radialDist xStar zt), κ₀ u) /
              (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar yt), κ₀ u)) * radialDist xStar zt ∧
          radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
            centerRateQ3 G xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
              centerRateQ1 xStar κ₀ x₀ * radialDist xStar xt) ∧
      (∀ t : ℕ,
        radialDist xStar (newtonTraubIter G x₀ t) ≤
          (centerRateQ1 xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
            centerRateQ3 G xStar κ₀ x₀) ^ t * radialDist xStar x₀) ∧
      Tendsto (newtonTraubIter G x₀) atTop (nhds xStar) := by
  dsimp only
  let κ₀ : ℝ → ℝ := fun u ↦ 2 * γ * c₀ / (1 - γ * u) ^ 3
  have h3c_pos : 0 < 3 * c₀ + 1 := by positivity
  have hProd_pos : 0 < 3 * c₀ * (3 * c₀ + 1) := by positivity
  have hSqrt_pos : 0 < Real.sqrt (3 * c₀ * (3 * c₀ + 1)) := Real.sqrt_pos.mpr hProd_pos
  have hSqrt_lt : Real.sqrt (3 * c₀ * (3 * c₀ + 1)) < 3 * c₀ + 1 := by
    have hlt : 3 * c₀ * (3 * c₀ + 1) < (3 * c₀ + 1) ^ 2 := by nlinarith
    calc
      Real.sqrt (3 * c₀ * (3 * c₀ + 1)) < Real.sqrt ((3 * c₀ + 1) ^ 2) :=
        Real.sqrt_lt_sqrt hProd_pos.le hlt
      _ = 3 * c₀ + 1 := Real.sqrt_sq h3c_pos.le
  have hNum_pos : 0 < 3 * c₀ + 1 - Real.sqrt (3 * c₀ * (3 * c₀ + 1)) := sub_pos.mpr hSqrt_lt
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have h2γδ_eq : 2 * γ * δ = (3 * c₀ + 1 - Real.sqrt (3 * c₀ * (3 * c₀ + 1))) / (3 * c₀ + 1) := by
    rw [hδ_eq]; field_simp [hγ.ne', h3c_pos.ne']
  have h2γδ_lt : 2 * γ * δ < 1 := by
    rw [h2γδ_eq, div_lt_one h3c_pos]
    linarith
  have hOneSubSq : (1 - 2 * γ * δ) ^ 2 = 3 * c₀ / (3 * c₀ + 1) := by
    have hsub : 1 - 2 * γ * δ = Real.sqrt (3 * c₀ * (3 * c₀ + 1)) / (3 * c₀ + 1) := by
      rw [h2γδ_eq]; field_simp [h3c_pos.ne']; ring
    rw [hsub, div_pow, Real.sq_sqrt hProd_pos.le]
    field_simp [h3c_pos.ne']
  have hEval_r : ∀ r : ℝ, 0 ≤ r → r ≤ δ →
      (∫ u in (0 : ℝ)..(2 * r), κ₀ u) = c₀ / (1 - 2 * γ * r) ^ 2 - c₀ := by
    intro r hr₀ hrδ
    have hγ2r : γ * (2 * r) < 1 := by
      have : γ * (2 * r) ≤ 2 * γ * δ := by nlinarith
      linarith
    simpa only [κ₀, mul_left_comm γ 2 r, mul_assoc] using
      integral_wang_kernel hγ (mul_nonneg two_pos.le hr₀) hγ2r
  have hLip₀ : IsAverageCenterLipschitz G xStar δ κ₀ := by
    rw [isAverageCenterLipschitz_iff]
    intro x hx
    rw [hEval_r (radialDist xStar x) (radialDist_nonneg _ _)
      (mem_ball_iff_radialDist_lt.mp hx).le]
    exact hCenterBound x hx
  have hRadius : (∫ u in (0 : ℝ)..(2 * δ), κ₀ u) ≤ 1 / 3 := by
    rw [hEval_r δ hδ_pos.le le_rfl, hOneSubSq]
    have hEq : c₀ / (3 * c₀ / (3 * c₀ + 1)) - c₀ = 1 / 3 := by
      field_simp [hc₀.ne', h3c_pos.ne']; ring
    exact hEq.le
  have hPos_den : ∀ u ∈ Icc 0 (2 * δ), 0 < 1 - γ * u := fun u hu ↦ by
    have : γ * u ≤ 2 * γ * δ := by nlinarith [hu.2]
    linarith
  have hInt₀ : IntervalIntegrable κ₀ volume 0 (2 * δ) := by
    refine (continuousOn_const.div ?_ ?_).intervalIntegrable_of_Icc (by positivity)
    · exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 3
    · exact fun u hu ↦ pow_ne_zero 3 (hPos_den u hu).ne'
  have hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u := fun u hu ↦ by
    dsimp only [κ₀]
    exact div_nonneg (by positivity) (pow_nonneg (hPos_den u hu).le 3)
  have hPos₀ : ∀ u ∈ Ioo 0 (2 * δ), 0 < κ₀ u := fun u hu ↦ by
    dsimp only [κ₀]
    exact div_pos (by positivity) (pow_pos (hPos_den u ⟨hu.1.le, hu.2.le⟩) 3)
  obtain ⟨⟨hq₁_nn, hq₁_lt⟩, ⟨_, hq₂_lt⟩, ⟨_, hq₃_lt⟩, hMem, hSubs, hGeom, hTendsto⟩ :=
    theorem_5_2_linear hδ_pos hRoot hDiff hCont hInv hLip₀ hInt₀ hNonneg₀ hPos₀ hRadius hx₀
  have hrx₀_lt : radialDist xStar x₀ < δ := mem_ball_iff_radialDist_lt.mp hx₀
  have hry₀_le_rx₀ : radialDist xStar (newtonTraubY G x₀) ≤ radialDist xStar x₀ := by
    have h0 := (hSubs 0).2.1
    simp only [newtonTraubIter_zero] at h0
    exact h0.trans (mul_le_of_le_one_left (radialDist_nonneg _ _) hq₁_lt.le)
  have hrz₀_le_rx₀ : radialDist xStar (newtonTraubZ G x₀) ≤ radialDist xStar x₀ := by
    have h0 := (hSubs 0).2.2.2.1
    simp only [newtonTraubIter_zero] at h0
    have hprod_le : centerRateQ2 G xStar κ₀ x₀ * centerRateQ1 xStar κ₀ x₀ ≤ 1 :=
      (mul_le_of_le_one_left hq₁_nn hq₂_lt.le).trans hq₁_lt.le
    exact h0.trans (mul_le_of_le_one_left (radialDist_nonneg _ _) hprod_le)
  let rx₀ := radialDist xStar x₀
  let ry₀ := radialDist xStar (newtonTraubY G x₀)
  let rz₀ := radialDist xStar (newtonTraubZ G x₀)
  have hDenNe : ∀ r : ℝ, 0 ≤ r → r ≤ δ →
      (1 - 2 * γ * r) ^ 2 ≠ 0 ∧
        1 - (c₀ / (1 - 2 * γ * r) ^ 2 - c₀) ≠ 0 ∧
        (1 - 2 * γ * r) ^ 2 * (1 + c₀) - c₀ ≠ 0 := by
    intro r hr₀ hrδ
    have hsr_pos : 0 < (1 - 2 * γ * r) ^ 2 := by
      have : 2 * γ * r < 1 := by nlinarith
      exact sq_pos_of_pos (by linarith)
    have hIr_le : (∫ u in (0 : ℝ)..(2 * r), κ₀ u) ≤ ∫ u in (0 : ℝ)..(2 * δ), κ₀ u := by
      have hae : 0 ≤ᵐ[volume.restrict (Ioc 0 (2 * δ))] κ₀ := by
        change ∀ᵐ u ∂volume.restrict (Ioc 0 (2 * δ)), 0 ≤ κ₀ u
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun u hu ↦ hNonneg₀ u ⟨hu.1.le, hu.2⟩
      exact intervalIntegral.integral_mono_interval le_rfl
        (mul_nonneg two_pos.le hr₀) (by linarith) hae hInt₀
    rw [hEval_r r hr₀ hrδ] at hIr_le
    have h1_pos : 0 < 1 - (c₀ / (1 - 2 * γ * r) ^ 2 - c₀) := by linarith
    have h2_alg : ∀ s : ℝ, s ≠ 0 → s * (1 + c₀) - c₀ = s * (1 - (c₀ / s - c₀)) := by
      intro s hs; field_simp [hs]; ring
    have h2_pos : 0 < (1 - 2 * γ * r) ^ 2 * (1 + c₀) - c₀ := by
      rw [h2_alg _ hsr_pos.ne']; exact mul_pos hsr_pos h1_pos
    exact ⟨hsr_pos.ne', h1_pos.ne', h2_pos.ne'⟩
  obtain ⟨hsx_ne, hdx1_ne, hdx2_ne⟩ := hDenNe rx₀ (radialDist_nonneg _ _) hrx₀_lt.le
  obtain ⟨hsy_ne, hdy1_ne, hdy2_ne⟩ := hDenNe ry₀ (radialDist_nonneg _ _)
    (hry₀_le_rx₀.trans hrx₀_lt.le)
  obtain ⟨hsz_ne, _, _⟩ := hDenNe rz₀ (radialDist_nonneg _ _) (hrz₀_le_rx₀.trans hrx₀_lt.le)
  have hIx₀ := hEval_r rx₀ (radialDist_nonneg _ _) hrx₀_lt.le
  have hIy₀ := hEval_r ry₀ (radialDist_nonneg _ _) (hry₀_le_rx₀.trans hrx₀_lt.le)
  have hIz₀ := hEval_r rz₀ (radialDist_nonneg _ _) (hrz₀_le_rx₀.trans hrx₀_lt.le)
  have hQ1_eq : centerRateQ1 xStar κ₀ x₀ =
      (2 * c₀ - 2 * c₀ * (1 - 2 * γ * rx₀) ^ 2) /
        ((1 - 2 * γ * rx₀) ^ 2 * (1 + c₀) - c₀) := by
    have hAlg : ∀ s : ℝ, s ≠ 0 → 1 - (c₀ / s - c₀) ≠ 0 → s * (1 + c₀) - c₀ ≠ 0 →
        2 * (c₀ / s - c₀) / (1 - (c₀ / s - c₀)) = (2 * c₀ - 2 * c₀ * s) / (s * (1 + c₀) - c₀) := by
      intro s hs hd1 hd2
      rw [div_eq_div_iff hd1 hd2]; field_simp [hs]; ring
    rw [centerRateQ1_def, hIx₀]
    exact hAlg _ hsx_ne hdx1_ne hdx2_ne
  have hCrossAlg : ∀ s₁ s₂ : ℝ, s₁ ≠ 0 → s₂ ≠ 0 →
      1 - (c₀ / s₁ - c₀) ≠ 0 → s₁ * (1 + c₀) - c₀ ≠ 0 →
      ((c₀ / s₁ - c₀) + (c₀ / s₂ - c₀)) / (1 - (c₀ / s₁ - c₀)) =
        ((c₀ - c₀ * s₁) * s₂ + (c₀ - c₀ * s₂) * s₁) / ((s₁ * (1 + c₀) - c₀) * s₂) := by
    intro s₁ s₂ hs₁ hs₂ hd1 hd2
    rw [div_eq_div_iff hd1 (mul_ne_zero hd2 hs₂)]; field_simp [hs₁, hs₂]; ring
  have hQ2_eq : centerRateQ2 G xStar κ₀ x₀ =
      ((c₀ - c₀ * (1 - 2 * γ * rx₀) ^ 2) * (1 - 2 * γ * ry₀) ^ 2 +
          (c₀ - c₀ * (1 - 2 * γ * ry₀) ^ 2) * (1 - 2 * γ * rx₀) ^ 2) /
        (((1 - 2 * γ * rx₀) ^ 2 * (1 + c₀) - c₀) * (1 - 2 * γ * ry₀) ^ 2) := by
    rw [centerRateQ2_def, hIx₀, hIy₀]
    exact hCrossAlg _ _ hsx_ne hsy_ne hdx1_ne hdx2_ne
  have hQ3_eq : centerRateQ3 G xStar κ₀ x₀ =
      ((c₀ - c₀ * (1 - 2 * γ * ry₀) ^ 2) * (1 - 2 * γ * rz₀) ^ 2 +
          (c₀ - c₀ * (1 - 2 * γ * rz₀) ^ 2) * (1 - 2 * γ * ry₀) ^ 2) /
        (((1 - 2 * γ * ry₀) ^ 2 * (1 + c₀) - c₀) * (1 - 2 * γ * rz₀) ^ 2) := by
    rw [centerRateQ3_def, hIy₀, hIz₀]
    exact hCrossAlg _ _ hsy_ne hsz_ne hdy1_ne hdy2_ne
  exact ⟨hδ_pos, h2γδ_lt, hQ1_eq, hQ2_eq, hQ3_eq, hq₁_lt, hq₂_lt, hq₃_lt, hMem, hSubs, hGeom,
    hTendsto⟩

/-! ### Restricted-Ball Refinement -/

private lemma continuousOn_integral_crossRay {f : ℝ → ℝ} {r R : ℝ}
    (hr : 0 ≤ r) (hR : 4 * r ≤ R) (hInt : IntervalIntegrable f volume 0 R) :
    ContinuousOn (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..(2 * (r + τ * r)), f u) (Icc 0 1) := by
  have hPrim : ContinuousOn (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, f u) (Icc 0 R) := by
    simpa [uIcc_of_le (by linarith : (0 : ℝ) ≤ R)] using
      intervalIntegral.continuousOn_primitive_interval' hInt left_mem_uIcc
  refine hPrim.comp (by fun_prop) (fun τ hτ ↦ ?_)
  exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩

private lemma crossRayIntegral_le_of_pointwise_le {κBar κ : ℝ → ℝ} {r R : ℝ}
    (hr : 0 ≤ r) (hR : 4 * r ≤ R)
    (hIntBar : IntervalIntegrable κBar volume 0 R)
    (hInt : IntervalIntegrable κ volume 0 R)
    (hle : ∀ u ∈ Icc 0 R, κBar u ≤ κ u) :
    crossRayIntegral κBar r r ≤ crossRayIntegral κ r r := by
  have hContBar := continuousOn_integral_crossRay hr hR hIntBar
  have hCont := continuousOn_integral_crossRay hr hR hInt
  refine intervalIntegral.integral_mono_on zero_le_one
    (hContBar.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    (hCont.intervalIntegrable_of_Icc (μ := volume) zero_le_one) (fun τ hτ ↦ ?_)
  have h2τr_le : 2 * (r + τ * r) ≤ R := by nlinarith [hτ.2]
  have h2τr_nn : 0 ≤ 2 * (r + τ * r) := by nlinarith [hτ.1]
  refine intervalIntegral.integral_mono_on h2τr_nn
    (hIntBar.mono_set (by
      rw [uIcc_of_le h2τr_nn, uIcc_of_le (by linarith : (0 : ℝ) ≤ R)]
      exact Icc_subset_Icc_right h2τr_le))
    (hInt.mono_set (by
      rw [uIcc_of_le h2τr_nn, uIcc_of_le (by linarith : (0 : ℝ) ≤ R)]
      exact Icc_subset_Icc_right h2τr_le))
    (fun u hu ↦ hle u ⟨hu.1, hu.2.trans h2τr_le⟩)

private lemma crossRayIntegral_lt_of_pointwise_lt {κBar κ : ℝ → ℝ} {r R : ℝ}
    (hr : 0 < r) (hR : 4 * r ≤ R)
    (hIntBar : IntervalIntegrable κBar volume 0 R)
    (hInt : IntervalIntegrable κ volume 0 R)
    (hlt : ∀ u ∈ Ioo 0 (4 * r), κBar u < κ u) :
    crossRayIntegral κBar r r < crossRayIntegral κ r r := by
  have hContBar := continuousOn_integral_crossRay hr.le hR hIntBar
  have hCont := continuousOn_integral_crossRay hr.le hR hInt
  have hI1 := hContBar.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hI2 := hCont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [crossRayIntegral_def, crossRayIntegral_def, ← sub_pos,
    ← intervalIntegral.integral_sub hI2 hI1]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hI2.sub hI1) (fun τ hτ ↦ ?_) zero_lt_one
  have h2τr_pos : 0 < 2 * (r + τ * r) := by nlinarith [hτ.1]
  have h2τr_lt : 2 * (r + τ * r) < 4 * r := by nlinarith [hτ.2]
  have hSubInt : IntervalIntegrable (fun u ↦ κ u - κBar u) volume 0 (2 * (r + τ * r)) :=
    (hInt.sub hIntBar).mono_set (by
      rw [uIcc_of_le h2τr_pos.le, uIcc_of_le (by linarith : (0 : ℝ) ≤ R)]
      exact Icc_subset_Icc_right (by linarith))
  have hPosDiff : 0 < ∫ u in (0 : ℝ)..(2 * (r + τ * r)), (κ u - κBar u) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hSubInt (fun u hu ↦ ?_) h2τr_pos
    exact sub_pos.mpr (hlt u ⟨hu.1, hu.2.trans h2τr_lt⟩)
  have hInt1 : IntervalIntegrable κ volume 0 (2 * (r + τ * r)) :=
    hInt.mono_set (by
      rw [uIcc_of_le h2τr_pos.le, uIcc_of_le (by linarith : (0 : ℝ) ≤ R)]
      exact Icc_subset_Icc_right (by linarith))
  have hInt2 : IntervalIntegrable κBar volume 0 (2 * (r + τ * r)) :=
    hIntBar.mono_set (by
      rw [uIcc_of_le h2τr_pos.le, uIcc_of_le (by linarith : (0 : ℝ) ≤ R)]
      exact Icc_subset_Icc_right (by linarith))
  rwa [intervalIntegral.integral_sub hInt1 hInt2] at hPosDiff

/-- Restricted-ball refinement (Remark 5.4(b)) for general integrable kernels
$\kappa_0, \kappa, \overline{\kappa}$: on the intersection ball
$\widetilde{B} = B(x^*, \delta) \cap B(x^*, \overline{\delta}) =
B(x^*, \min(\delta, \overline{\delta}))$,
if $\overline{\kappa} \le \kappa$ on $[0, 4\min(\delta, \overline{\delta})]$, then
$\overline{\kappa}$ dominates $\kappa$ in the convergence-radius budget (strictly whenever
$\overline{\kappa} < \kappa$ on $(0, 4r)$) and replaces $\kappa$ in both the linear and
order-$(1 + 3a + a^2)$ convergence theorems throughout $B(x^*, \delta_2)$ for any
$\delta_2 \le \min(\delta, \overline{\delta})$ satisfying the $\overline{\kappa}$-budget. -/
theorem remark_5_4_b [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar : X} {δ δBar δ₂ a : ℝ} {κ₀ κ κBar : ℝ → ℝ}
    (hδ : 0 < δ) (hδBar : 0 < δBar) (hδ₂ : 0 < δ₂) (hδ₂_le : δ₂ ≤ min δ δBar)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip₀ : IsAverageCenterLipschitz G xStar δ κ₀)
    (hLipRayBar : IsRayAverageLipschitz G xStar (min δ δBar) κBar)
    (hLipCrossBar : IsCrossRayAverageLipschitz G xStar (min δ δBar) κBar)
    (hInt₀ : IntervalIntegrable κ₀ volume 0 (2 * δ))
    (hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u)
    (hIntBar : IntervalIntegrable κBar volume 0 (4 * min δ δBar))
    (hNonnegBar : ∀ u ∈ Icc 0 (4 * min δ δBar), 0 ≤ κBar u)
    (hPosBar : ∀ u ∈ Ioo 0 (4 * min δ δBar), 0 < κBar u)
    (hMonoBar : MonotoneOn (weakAverageFn a κBar) (Ioc 0 (4 * min δ δBar)))
    (hInt : IntervalIntegrable κ volume 0 (4 * min δ δBar))
    (hBar_le : ∀ u ∈ Icc 0 (4 * min δ δBar), κBar u ≤ κ u)
    (hRadiusBar : crossRayIntegral κBar δ₂ δ₂ + (∫ u in (0 : ℝ)..(2 * δ₂), κ₀ u) ≤ 1) :
    Metric.ball xStar δ₂ ⊆ Metric.ball xStar δ ∩ Metric.ball xStar δBar ∧
      (∀ r : ℝ, 0 < r → r ≤ min δ δBar →
        crossRayIntegral κBar r r + (∫ u in (0 : ℝ)..(2 * r), κ₀ u) ≤
          crossRayIntegral κ r r + (∫ u in (0 : ℝ)..(2 * r), κ₀ u)) ∧
      (∀ r : ℝ, 0 < r → r ≤ min δ δBar → (∀ u ∈ Ioo 0 (4 * r), κBar u < κ u) →
        crossRayIntegral κBar r r + (∫ u in (0 : ℝ)..(2 * r), κ₀ u) <
          crossRayIntegral κ r r + (∫ u in (0 : ℝ)..(2 * r), κ₀ u)) ∧
      (∀ x₀ ∈ Metric.ball xStar δ₂,
        (0 ≤ weakRateQ1 xStar κBar κ₀ x₀ ∧ weakRateQ1 xStar κBar κ₀ x₀ < 1) ∧
          (0 ≤ crossRayRateC2 G xStar κBar κ₀ x₀ ∧
            crossRayRateC2 G xStar κBar κ₀ x₀ < 1) ∧
          (0 ≤ crossRayRateC3 G xStar κBar κ₀ x₀ ∧
            crossRayRateC3 G xStar κBar κ₀ x₀ < 1) ∧
          (∀ t : ℕ, newtonTraubIter G x₀ t ∈ Metric.ball xStar δ₂) ∧
          (∀ t : ℕ,
            radialDist xStar (newtonTraubIter G x₀ t) ≤
              (weakRateQ1 xStar κBar κ₀ x₀ * crossRayRateC2 G xStar κBar κ₀ x₀ *
                crossRayRateC3 G xStar κBar κ₀ x₀) ^ t * radialDist xStar x₀) ∧
          (newtonTraubY G x₀ = xStar ∨ newtonTraubZ G x₀ = xStar →
            ∀ t : ℕ, 1 ≤ t → newtonTraubIter G x₀ t = xStar) ∧
          (x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar → ∀ t : ℕ,
            radialDist xStar (newtonTraubIter G x₀ t) ≤
              (crossRayOrderFactor G xStar κBar κ₀ x₀) ^ ((1 + 3 * a + a ^ 2) ^ t - 1) *
                radialDist xStar x₀) ∧
          (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
            ∀ t : ℕ, radialDist xStar (newtonTraubIter G x₀ t) ≤
              E ^ ((1 + 3 * a + a ^ 2) ^ t - 1) * radialDist xStar x₀) ∧
          Tendsto (newtonTraubIter G x₀) atTop (nhds xStar)) := by
  have hδ₂_le_δ : δ₂ ≤ δ := hδ₂_le.trans (min_le_left _ _)
  have hδ₂_le_δBar : δ₂ ≤ δBar := hδ₂_le.trans (min_le_right _ _)
  have hSub_δ : Metric.ball xStar δ₂ ⊆ Metric.ball xStar δ := Metric.ball_subset_ball hδ₂_le_δ
  have hSub_int : Metric.ball xStar δ₂ ⊆ Metric.ball xStar δ ∩ Metric.ball xStar δBar :=
    fun _ hx ↦ ⟨hSub_δ hx, Metric.ball_subset_ball hδ₂_le_δBar hx⟩
  have hInt₀' : IntervalIntegrable κ₀ volume 0 (2 * δ₂) :=
    hInt₀.mono_set (by
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * δ₂),
        uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * δ)]
      exact Icc_subset_Icc_right (by linarith))
  have hNonneg₀' : ∀ u ∈ Icc 0 (2 * δ₂), 0 ≤ κ₀ u :=
    fun u hu ↦ hNonneg₀ u ⟨hu.1, hu.2.trans (by linarith)⟩
  have hIntBar' : IntervalIntegrable κBar volume 0 (4 * δ₂) :=
    hIntBar.mono_set (by
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 4 * δ₂),
        uIcc_of_le (by positivity : (0 : ℝ) ≤ 4 * min δ δBar)]
      exact Icc_subset_Icc_right (by linarith))
  have hNonnegBar' : ∀ u ∈ Icc 0 (4 * δ₂), 0 ≤ κBar u :=
    fun u hu ↦ hNonnegBar u ⟨hu.1, hu.2.trans (by linarith)⟩
  have hPosBar' : ∀ u ∈ Ioo 0 (4 * δ₂), 0 < κBar u :=
    fun u hu ↦ hPosBar u ⟨hu.1, hu.2.trans_le (by linarith)⟩
  have hMonoBar' : MonotoneOn (weakAverageFn a κBar) (Ioc 0 (4 * δ₂)) :=
    hMonoBar.mono (Ioc_subset_Ioc_right (by linarith))
  have hBudLe : ∀ r : ℝ, 0 < r → r ≤ min δ δBar →
      crossRayIntegral κBar r r + (∫ u in (0 : ℝ)..(2 * r), κ₀ u) ≤
        crossRayIntegral κ r r + (∫ u in (0 : ℝ)..(2 * r), κ₀ u) := fun r hr₀ hr_le ↦ by
    have hcr := crossRayIntegral_le_of_pointwise_le hr₀.le (by linarith) hIntBar hInt hBar_le
    linarith
  have hBudLt : ∀ r : ℝ, 0 < r → r ≤ min δ δBar → (∀ u ∈ Ioo 0 (4 * r), κBar u < κ u) →
      crossRayIntegral κBar r r + (∫ u in (0 : ℝ)..(2 * r), κ₀ u) <
        crossRayIntegral κ r r + (∫ u in (0 : ℝ)..(2 * r), κ₀ u) := fun r hr₀ hr_le hlt ↦ by
    have hcr := crossRayIntegral_lt_of_pointwise_lt hr₀ (by linarith) hIntBar hInt hlt
    linarith
  refine ⟨hSub_int, hBudLe, hBudLt, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hq₁, hC₂, hC₃, hMem, _, hGeom, hTendsto⟩ :=
    theorem_5_1_linear_repaired hδ₂ hRoot (fun x hx ↦ hDiff x (hSub_δ hx)) (hCont.mono hSub_δ)
      hInv (hLip₀.mono hδ₂_le_δ) (hLipRayBar.mono hδ₂_le) (hLipCrossBar.mono hδ₂_le)
      hInt₀' hNonneg₀' hIntBar' hNonnegBar' hPosBar' hRadiusBar hx₀
  obtain ⟨_, hFinite, _, _, _, hOrd, hContract⟩ :=
    theorem_5_1_order_repaired hδ₂ ha₀ ha₁ hRoot (fun x hx ↦ hDiff x (hSub_δ hx))
      (hCont.mono hSub_δ) hInv (hLip₀.mono hδ₂_le_δ) (hLipRayBar.mono hδ₂_le)
      (hLipCrossBar.mono hδ₂_le) hInt₀' hNonneg₀' hIntBar' hNonnegBar' hPosBar'
      hMonoBar' hRadiusBar hx₀
  exact ⟨hq₁, hC₂, hC₃, hMem, hGeom, hFinite, hOrd, hContract, hTendsto⟩

/-- Constant-Lipschitz specialization of `remark_5_4_b` on
$\widetilde{B} = B(x^*, \min(\delta, \frac{1}{2\kappa_0}))$:
replacing a global Lipschitz constant $\kappa$ by a strictly smaller constant
$\overline{\kappa} < \kappa$ on $\widetilde{B}$ enlarges both the repaired three-step convergence
radius $\delta_2 = \frac{1}{2\kappa_0 + 3\overline{\kappa}} > \frac{1}{2\kappa_0 + 3\kappa}$ and
the classical Newton radius
$\frac{1}{2\kappa_0 + \overline{\kappa}} > \frac{1}{2\kappa_0 + \kappa}$, establishing fifth-order
local convergence throughout $B(x^*, \delta_2)$. -/
theorem remark_5_4_b_const [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar : X} {δ δ₂ κ₀ κ κBar : ℝ}
    (hκ₀ : 0 < κ₀) (hκBar : 0 < κBar) (hκBar_lt : κBar < κ)
    (hδ₂_eq : δ₂ = 1 / (2 * κ₀ + 3 * κBar))
    (hδ₂_le : δ₂ ≤ δ)
    (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hCenter : IsCenterLipschitz G xStar δ κ₀)
    (hLipBar : IsPairwiseLipschitz G xStar (min δ (1 / (2 * κ₀))) κBar) :
    1 / (2 * κ₀ + 3 * κ) < δ₂ ∧
      δ₂ < 1 / (2 * κ₀) ∧
      1 / (2 * κ₀ + κ) < 1 / (2 * κ₀ + κBar) ∧
      0 < δ₂ ∧
      (∀ x₀ ∈ Metric.ball xStar δ₂,
        (∀ t : ℕ, newtonTraubIter G x₀ t ∈ Metric.ball xStar δ₂) ∧
          (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
            ∀ t : ℕ, radialDist xStar (newtonTraubIter G x₀ t) ≤
              E ^ (5 ^ t - 1) * radialDist xStar x₀) ∧
          Tendsto (newtonTraubIter G x₀) atTop (nhds xStar)) := by
  have h1 : 1 / (2 * κ₀ + 3 * κ) < δ₂ := by
    rw [hδ₂_eq]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h2 : δ₂ < 1 / (2 * κ₀) := by
    rw [hδ₂_eq]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h3 : 1 / (2 * κ₀ + κ) < 1 / (2 * κ₀ + κBar) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hδ₂_pos : 0 < δ₂ := by rw [hδ₂_eq]; positivity
  have hδ_pos : 0 < δ := hδ₂_pos.trans_le hδ₂_le
  have hδBar_pos : 0 < 1 / (2 * κ₀) := by positivity
  have hδ₂_le_min : δ₂ ≤ min δ (1 / (2 * κ₀)) := le_min hδ₂_le h2.le
  have hSub_δ : Metric.ball xStar δ₂ ⊆ Metric.ball xStar δ := Metric.ball_subset_ball hδ₂_le
  have hSub_min : Metric.ball xStar δ₂ ⊆ Metric.ball xStar (min δ (1 / (2 * κ₀))) :=
    Metric.ball_subset_ball hδ₂_le_min
  have hCenter₂ : IsCenterLipschitz G xStar δ₂ κ₀ := hCenter.mono hδ₂_le
  have hLip₂ : IsPairwiseLipschitz G xStar δ₂ κBar := hLipBar.mono hδ₂_le_min
  have hBudget : crossRayIntegral (fun _ ↦ κBar) δ₂ δ₂ +
      (∫ _ in (0 : ℝ)..(2 * δ₂), κ₀) ≤ 1 := by
    rw [crossRayIntegral_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, hδ₂_eq]
    have hden : 2 * κ₀ + 3 * κBar ≠ 0 := by positivity
    field_simp [hden]
    linarith
  have hMonoBar : MonotoneOn (weakAverageFn 1 (fun _ ↦ κBar)) (Ioc 0 (4 * min δ (1 / (2 * κ₀)))) :=
    fun u _ v _ _ ↦ by simp [weakAverageFn_def]
  have hGen := remark_5_4_b hδ_pos hδBar_pos hδ₂_pos hδ₂_le_min zero_le_one le_rfl hRoot hDiff
    hCont hInv hCenter.isAverageCenterLipschitz hLipBar.isRayAverageLipschitz
    (hLipBar.isCrossRayAverageLipschitz hκBar.le) intervalIntegrable_const
    (fun _ _ ↦ hκ₀.le) intervalIntegrable_const (fun _ _ ↦ hκBar.le)
    (fun _ _ ↦ hκBar) hMonoBar intervalIntegrable_const (fun _ _ ↦ hκBar_lt.le) hBudget
  obtain ⟨_, _, hConv⟩ := corollary_4_1_repaired hκBar hκ₀.le hδ₂_eq hRoot
    (fun x hx ↦ hDiff x (hSub_δ hx)) (hCont.mono hSub_δ) hInv hLip₂ hCenter₂
  refine ⟨h1, h2, h3, hδ₂_pos, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, hT⟩ := hGen.2.2.2 x₀ hx₀
  obtain ⟨_, _, _, hMem, _, _, _, _, hE, _⟩ := hConv x₀ hx₀
  exact ⟨hMem, hE, hT⟩

end SpecialKappaCorollaries

end Papers.arxiv_2203_00240
