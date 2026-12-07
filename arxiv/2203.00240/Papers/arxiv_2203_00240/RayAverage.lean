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

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2203_00240.Defs
public import Papers.arxiv_2203_00240.WeakAverage

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Convergence under Weak and Monotone $\kappa$-Average Conditions

This module formalizes Theorems 3.1 and 5.1 from
`arXiv:2203.00240v1` under standard Lean axioms, covering both the repaired single-ray /
cross-ray formulations and the literal one-step collapse under Eq. (2.3).

## Main declarations

* `Papers.arxiv_2203_00240.rayRateC1`, `Papers.arxiv_2203_00240.crossRayRateC2`,
  `Papers.arxiv_2203_00240.crossRayRateC3`, `Papers.arxiv_2203_00240.crossRayOrderFactor`,
  `Papers.arxiv_2203_00240.theorem3OrderFactor`: repaired single-ray and cross-ray substep
  ratios and order factors $E$.
* `Papers.arxiv_2203_00240.literalRateC2`, `Papers.arxiv_2203_00240.literalRateC3`,
  `Papers.arxiv_2203_00240.literalOrderFactorE`, `Papers.arxiv_2203_00240.weakRateQ1`,
  `Papers.arxiv_2203_00240.weakRateQ2`, `Papers.arxiv_2203_00240.weakRateQ3`: literal
  contraction ratios.
* `Papers.arxiv_2203_00240.theorem_5_1_linear_repaired`,
  `Papers.arxiv_2203_00240.theorem_5_1_order_repaired`: repaired local convergence under weak
  $\kappa$-average (Theorem 5.1, Eqs. (5.1)–(5.9)).
* `Papers.arxiv_2203_00240.theorem_3_1_repaired`: repaired local convergence under monotone
  $\kappa$-average (Theorem 3.1, Eqs. (3.1)–(3.6)).
* `Papers.arxiv_2203_00240.literal_eq_2_3_exact_one_step`: exact one-step convergence
  consequence of the literal cross-point hypothesis Eq. (2.3).

## Source correspondence

* Monotone $\kappa$-average local convergence (Theorem 3.1, Eqs. (3.1)–(3.6))
  $\leftrightarrow$ `theorem_3_1_repaired`.
* Weak $\kappa$-average local convergence (Theorem 5.1, Eqs. (5.1)–(5.9))
  $\leftrightarrow$ `theorem_5_1_linear_repaired`, `theorem_5_1_order_repaired`.
* Literal cross-point condition Eq. (2.3) $\leftrightarrow$
  `literal_eq_2_3_exact_one_step`.

## Formalization Notes

* **Cross-point bound vs. single-ray / cross-ray bounds**: The literal
  cross-point inequality Eq. (2.3) forces $G'$ to be constant on $B(x^*, \delta)$ when
  $\tau = 1$ (recorded in `literal_eq_2_3_exact_one_step`, where $y_0 = z_0 = x_1 = x^*$).
  Under the genuine single-ray and cross-ray hypotheses (`IsRayAverageLipschitz` and
  `IsCrossRayAverageLipschitz`), the cross-substep averages use `crossRayIntegral`, giving the
  repaired radius inequality
  $\mathrm{crossRayIntegral}(\kappa, \delta, \delta) + \int_0^{2\delta} \kappa_0(u)\,du \le 1$ in
  `theorem_5_1_linear_repaired` and `theorem_5_1_order_repaired`, and the paired sufficient
  condition in `theorem_3_1_repaired`.
* **Squared $C_1$ factor and non-contraction ($\ge 1$) of explicit order factors**: The display
  in Eq. (3.6) prints $E = C_1 C_2 \frac{\rho(x_0)^2}{\rho(y_0)\rho(z_0)}$ while the paper's
  induction step in Theorem 3.1 and Eq. (5.8) uses
  $C_1^2 C_2 \frac{\rho(x_0)^2}{\rho(y_0)\rho(z_0)}$.
  Whenever $y_0, z_0 \ne x^*$, $\rho(y_0) \le C_1 \rho(x_0)$ and $\rho(z_0) \le C_1 C_2 \rho(x_0)$
  force $1 \le \mathrm{crossRayOrderFactor} \le \mathrm{theorem3OrderFactor}$, so those closed-form
  source factors diverge rather than contract; `theorem_5_1_order_repaired` and
  `theorem_3_1_repaired` guard all pole divisions, include the exact one-step branch
  $y_0 = x^* \lor z_0 = x^*$, and additionally prove a genuine contracting bound with $0 \le E < 1$.
-/

public section

open MeasureTheory Set Filter

namespace Papers.arxiv_2203_00240

section PureHelpers

private lemma integral_pos_of_pos_on_Ioo {f : ℝ → ℝ} {a b R : ℝ}
    (hInt : IntervalIntegrable f volume 0 R)
    (hPos : ∀ u ∈ Ioo 0 R, 0 < f u)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ R) :
    0 < ∫ u in a..b, f u := by
  have hSub : IntervalIntegrable f volume a b :=
    hInt.mono_set (by
      rw [uIcc_of_le hab.le, uIcc_of_le (ha.trans (hab.le.trans hb))]
      exact Icc_subset_Icc ha hb)
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hSub (fun u hu ↦ ?_) hab
  exact hPos u ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩

private lemma integral_sub_lt_of_pos_on_Ioo {f : ℝ → ℝ} {r R : ℝ}
    (hInt : IntervalIntegrable f volume 0 R)
    (hPos : ∀ u ∈ Ioo 0 R, 0 < f u)
    (hr₀ : 0 ≤ r) (hrR : r < R) :
    (∫ u in (0 : ℝ)..r, f u) < ∫ u in (0 : ℝ)..R, f u := by
  have h0R : 0 ≤ R := hr₀.trans hrR.le
  have hInt1 : IntervalIntegrable f volume 0 r :=
    hInt.mono_set (by rw [uIcc_of_le hr₀, uIcc_of_le h0R]; exact Icc_subset_Icc_right hrR.le)
  have hInt2 : IntervalIntegrable f volume r R :=
    hInt.mono_set (by rw [uIcc_of_le hrR.le, uIcc_of_le h0R]; exact Icc_subset_Icc_left hr₀)
  have hSplit := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
  have hTail : 0 < ∫ u in r..R, f u := integral_pos_of_pos_on_Ioo hInt hPos hr₀ hrR le_rfl
  linarith

private lemma integral_le_of_le_on {f : ℝ → ℝ} {a b R : ℝ}
    (hInt : IntervalIntegrable f volume 0 R)
    (hNonneg : ∀ u ∈ Icc 0 R, 0 ≤ f u)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
    (∫ u in (0 : ℝ)..a, f u) ≤ ∫ u in (0 : ℝ)..b, f u := by
  have h0b : 0 ≤ b := ha.trans hab
  have hInt_b : IntervalIntegrable f volume 0 b :=
    hInt.mono_set (by rw [uIcc_of_le h0b, uIcc_of_le (h0b.trans hb)]; exact Icc_subset_Icc_right hb)
  have hae : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] f := by
    change ∀ᵐ u ∂volume.restrict (Ioc 0 b), 0 ≤ f u
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun u hu ↦ hNonneg u ⟨hu.1.le, hu.2.trans hb⟩
  exact intervalIntegral.integral_mono_interval (le_refl 0) ha hab hae hInt_b

private lemma integral_mul_id_le_const_mul_integral {f : ℝ → ℝ} {a b : ℝ}
    (hab : 0 ≤ a) (hb : a ≤ b) (hInt : IntervalIntegrable f volume 0 b)
    (hNonneg : ∀ u ∈ Icc 0 b, 0 ≤ f u) :
    (∫ u in (0 : ℝ)..a, f u * u) ≤ a * ∫ u in (0 : ℝ)..a, f u := by
  have hIntA : IntervalIntegrable f volume 0 a :=
    hInt.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (hab.trans hb)]; exact Icc_subset_Icc_right hb)
  have hIntMul : IntervalIntegrable (fun u ↦ f u * u) volume 0 a :=
    hIntA.mul_continuousOn continuousOn_id
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab hIntMul (hIntA.const_mul a) fun u hu ↦ ?_
  have hf_nn : 0 ≤ f u := hNonneg u ⟨hu.1, hu.2.trans hb⟩
  calc
    f u * u ≤ f u * a := mul_le_mul_of_nonneg_left hu.2 hf_nn
    _ = a * f u := mul_comm _ _

private lemma intervalIntegrable_of_monotoneOn_Ioc {f : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hNonneg : ∀ u ∈ Icc 0 R, 0 ≤ f u) (hMono : MonotoneOn f (Ioc 0 R)) :
    IntervalIntegrable f volume 0 R := by
  let g : ℝ → ℝ := fun u ↦ if u = 0 then 0 else f u
  have hg_mono : MonotoneOn g (uIcc 0 R) := by
    rw [uIcc_of_le hR]
    intro u hu v hv huv
    dsimp only [g]
    split_ifs with hu0 hv0 hv0'
    · exact le_rfl
    · exact hNonneg v hv
    · exact absurd (le_antisymm (huv.trans_eq hv0') hu.1) hu0
    · exact hMono ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), hu.2⟩
        ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0'), hv.2⟩ huv
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
    hg_mono.intervalIntegrable).congr_fun
    (fun u hu ↦ by simp [g, hu.1.ne']) measurableSet_Ioc

end PureHelpers

section RayRateQ1

variable {X : Type*} [NormedAddCommGroup X]

/-- First-substep single-ray contraction ratio
$C_1 = \frac{\int_0^{2\rho(x_0)} \kappa(u)\,u\,du}
{2\rho(x_0)(1 - \int_0^{2\rho(x_0)} \kappa_0(u)\,du)}$. -/
@[expose] noncomputable def rayRateC1 (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) : ℝ :=
  (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ u * u) /
    (2 * radialDist xStar x₀ * (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u))

theorem rayRateC1_def (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) :
    rayRateC1 xStar κ κ₀ x₀ =
      (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ u * u) /
        (2 * radialDist xStar x₀ * (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u)) := rfl

/-- Weak-average first-substep linear contraction ratio
$q_1 = \frac{\int_0^{2\rho(x_0)} \kappa(u)\,du}{1 - \int_0^{2\rho(x_0)} \kappa_0(u)\,du}$. -/
@[expose] noncomputable def weakRateQ1 (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) : ℝ :=
  (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ u) /
    (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u)

theorem weakRateQ1_def (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) :
    weakRateQ1 xStar κ κ₀ x₀ =
      (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ u) /
        (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) := rfl

private lemma rayRateC1_nonneg_and_lt_one {xStar x₀ : X} {δ : ℝ} {κ κ₀ : ℝ → ℝ}
    (hInt : IntervalIntegrable κ volume 0 (2 * δ))
    (hNonneg : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ u)
    (hx₀ : x₀ ∈ Metric.ball xStar δ)
    (hIx₀₀_lt_one : (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) < 1)
    (hq₁_lt : weakRateQ1 xStar κ κ₀ x₀ < 1) :
    0 ≤ rayRateC1 xStar κ κ₀ x₀ ∧
      rayRateC1 xStar κ κ₀ x₀ ≤ weakRateQ1 xStar κ κ₀ x₀ ∧
      rayRateC1 xStar κ κ₀ x₀ < 1 := by
  let rx₀ := radialDist xStar x₀
  have hrx₀_nn : 0 ≤ rx₀ := radialDist_nonneg xStar x₀
  have hrx₀_lt : rx₀ < δ := mem_ball_iff_radialDist_lt.mp hx₀
  have hq₁_nn : 0 ≤ weakRateQ1 xStar κ κ₀ x₀ := by
    rw [weakRateQ1_def]
    refine div_nonneg (intervalIntegral.integral_nonneg (by positivity) fun u hu ↦
      hNonneg u ⟨hu.1, hu.2.trans (by linarith)⟩) (by linarith)
  rcases hrx₀_nn.eq_or_lt with h0 | hrx₀_pos
  · have hC₁_zero : rayRateC1 xStar κ κ₀ x₀ = 0 := by
      rw [rayRateC1_def]; change (∫ u in (0 : ℝ)..(2 * rx₀), κ u * u) / _ = 0; rw [← h0]; simp
    rw [hC₁_zero]; exact ⟨le_rfl, hq₁_nn, zero_lt_one⟩
  · have hInt_mul_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * rx₀), κ u * u :=
      intervalIntegral.integral_nonneg (by positivity) fun u hu ↦
        mul_nonneg (hNonneg u ⟨hu.1, hu.2.trans (by linarith)⟩) hu.1
    have hMul := integral_mul_id_le_const_mul_integral (mul_nonneg two_pos.le hrx₀_pos.le)
      (by linarith) hInt hNonneg
    have hC₁_nn : 0 ≤ rayRateC1 xStar κ κ₀ x₀ := by
      rw [rayRateC1_def]; exact div_nonneg hInt_mul_nn (mul_nonneg (by positivity) (by linarith))
    have hC₁_le : rayRateC1 xStar κ κ₀ x₀ ≤ weakRateQ1 xStar κ κ₀ x₀ := by
      rw [rayRateC1_def, weakRateQ1_def]
      have hden : 1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u ≠ 0 := by linarith
      refine (div_le_div_of_nonneg_right hMul
        (mul_nonneg (by positivity) (by linarith))).trans_eq ?_
      change ((2 * rx₀) * ∫ u in (0 : ℝ)..(2 * rx₀), κ u) /
          (2 * rx₀ * (1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u)) = _
      dsimp only [rx₀]; field_simp [hrx₀_pos.ne', hden]
      rw [mul_div_cancel_left₀ _ (show radialDist xStar x₀ ≠ 0 from hrx₀_pos.ne')]
    exact ⟨hC₁_nn, hC₁_le, hC₁_le.trans_lt hq₁_lt⟩

end RayRateQ1

section RayWeakAverage

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Second-substep cross-ray contraction ratio
$C_2^{\mathrm{cross}} = \frac{\mathrm{crossRayIntegral}(\kappa, \rho(x_0), \rho(y_0))}
{1 - \int_0^{2\rho(x_0)} \kappa_0(u)\,du}$. -/
@[expose] noncomputable def crossRayRateC2 (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) : ℝ :=
  crossRayIntegral κ (radialDist xStar x₀) (radialDist xStar (newtonTraubY G x₀)) /
    (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u)

theorem crossRayRateC2_def (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) :
    crossRayRateC2 G xStar κ κ₀ x₀ =
      crossRayIntegral κ (radialDist xStar x₀) (radialDist xStar (newtonTraubY G x₀)) /
        (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) := rfl

/-- Third-substep cross-ray contraction ratio
$C_3^{\mathrm{cross}} = \frac{\mathrm{crossRayIntegral}(\kappa, \rho(y_0), \rho(z_0))}
{1 - \int_0^{2\rho(y_0)} \kappa_0(u)\,du}$. -/
@[expose] noncomputable def crossRayRateC3 (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) : ℝ :=
  crossRayIntegral κ (radialDist xStar (newtonTraubY G x₀))
      (radialDist xStar (newtonTraubZ G x₀)) /
    (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u)

theorem crossRayRateC3_def (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) :
    crossRayRateC3 G xStar κ κ₀ x₀ =
      crossRayIntegral κ (radialDist xStar (newtonTraubY G x₀))
          (radialDist xStar (newtonTraubZ G x₀)) /
        (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u) := rfl

/-- Repaired cross-ray order factor
$E^{\mathrm{cross}} = C_1^2 C_2^{\mathrm{cross}} \frac{\rho(x_0)^2}{\rho(y_0)\rho(z_0)}$. -/
@[expose] noncomputable def crossRayOrderFactor (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) :
    ℝ :=
  (rayRateC1 xStar κ κ₀ x₀) ^ 2 * crossRayRateC2 G xStar κ κ₀ x₀ * (radialDist xStar x₀) ^ 2 /
    (radialDist xStar (newtonTraubY G x₀) * radialDist xStar (newtonTraubZ G x₀))

theorem crossRayOrderFactor_def (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) :
    crossRayOrderFactor G xStar κ κ₀ x₀ =
      (rayRateC1 xStar κ κ₀ x₀) ^ 2 * crossRayRateC2 G xStar κ κ₀ x₀ *
          (radialDist xStar x₀) ^ 2 /
        (radialDist xStar (newtonTraubY G x₀) * radialDist xStar (newtonTraubZ G x₀)) := rfl

/-- Unsquared cross-ray order factor
$E = C_1 C_2^{\mathrm{cross}} \frac{\rho(x_0)^2}{\rho(y_0)\rho(z_0)}$. -/
@[expose] noncomputable def theorem3OrderFactor (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) :
    ℝ :=
  rayRateC1 xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ * (radialDist xStar x₀) ^ 2 /
    (radialDist xStar (newtonTraubY G x₀) * radialDist xStar (newtonTraubZ G x₀))

theorem theorem3OrderFactor_def (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) :
    theorem3OrderFactor G xStar κ κ₀ x₀ =
      rayRateC1 xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ *
          (radialDist xStar x₀) ^ 2 /
        (radialDist xStar (newtonTraubY G x₀) * radialDist xStar (newtonTraubZ G x₀)) := rfl

/-- Second-substep contraction ratio using the summed-radius integral
$\frac{\int_0^{\rho(x_0)+\rho(y_0)} \kappa(u)\,u\,du}
{(\rho(x_0)+\rho(y_0))(1 - \int_0^{2\rho(x_0)} \kappa_0(u)\,du)}$. -/
@[expose] noncomputable def literalRateC2 (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) : ℝ :=
  (∫ u in (0 : ℝ)..(radialDist xStar x₀ + radialDist xStar (newtonTraubY G x₀)), κ u * u) /
    ((radialDist xStar x₀ + radialDist xStar (newtonTraubY G x₀)) *
      (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u))

theorem literalRateC2_def (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) :
    literalRateC2 G xStar κ κ₀ x₀ =
      (∫ u in (0 : ℝ)..(radialDist xStar x₀ + radialDist xStar (newtonTraubY G x₀)), κ u * u) /
        ((radialDist xStar x₀ + radialDist xStar (newtonTraubY G x₀)) *
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u)) := rfl

/-- Third-substep contraction ratio using the summed-radius integral
$\frac{\int_0^{\rho(y_0)+\rho(z_0)} \kappa(u)\,u\,du}
{(\rho(y_0)+\rho(z_0))(1 - \int_0^{2\rho(y_0)} \kappa_0(u)\,du)}$. -/
@[expose] noncomputable def literalRateC3 (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) : ℝ :=
  (∫ u in (0 : ℝ)..(radialDist xStar (newtonTraubY G x₀) +
      radialDist xStar (newtonTraubZ G x₀)), κ u * u) /
    ((radialDist xStar (newtonTraubY G x₀) + radialDist xStar (newtonTraubZ G x₀)) *
      (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u))

theorem literalRateC3_def (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) :
    literalRateC3 G xStar κ κ₀ x₀ =
      (∫ u in (0 : ℝ)..(radialDist xStar (newtonTraubY G x₀) +
          radialDist xStar (newtonTraubZ G x₀)), κ u * u) /
        ((radialDist xStar (newtonTraubY G x₀) + radialDist xStar (newtonTraubZ G x₀)) *
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u)) := rfl

/-- Order factor $E = C_1^2 C_2 \frac{\rho(x_0)^2}{\rho(y_0)\rho(z_0)}$ using the summed-radius
ratio `literalRateC2`. -/
@[expose] noncomputable def literalOrderFactorE (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) :
    ℝ :=
  (rayRateC1 xStar κ κ₀ x₀) ^ 2 * literalRateC2 G xStar κ κ₀ x₀ * (radialDist xStar x₀) ^ 2 /
    (radialDist xStar (newtonTraubY G x₀) * radialDist xStar (newtonTraubZ G x₀))

theorem literalOrderFactorE_def (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) :
    literalOrderFactorE G xStar κ κ₀ x₀ =
      (rayRateC1 xStar κ κ₀ x₀) ^ 2 * literalRateC2 G xStar κ κ₀ x₀ * (radialDist xStar x₀) ^ 2 /
        (radialDist xStar (newtonTraubY G x₀) * radialDist xStar (newtonTraubZ G x₀)) := rfl

/-- Weak-average second-substep linear contraction ratio
$q_2 = \frac{\int_0^{\rho(x_0)+\rho(y_0)} \kappa(u)\,du}
{1 - \int_0^{2\rho(x_0)} \kappa_0(u)\,du}$. -/
@[expose] noncomputable def weakRateQ2 (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) : ℝ :=
  (∫ u in (0 : ℝ)..(radialDist xStar x₀ + radialDist xStar (newtonTraubY G x₀)), κ u) /
    (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u)

theorem weakRateQ2_def (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) :
    weakRateQ2 G xStar κ κ₀ x₀ =
      (∫ u in (0 : ℝ)..(radialDist xStar x₀ + radialDist xStar (newtonTraubY G x₀)), κ u) /
        (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) := rfl

/-- Weak-average third-substep linear contraction ratio
$q_3 = \frac{\int_0^{\rho(y_0)+\rho(z_0)} \kappa(u)\,du}
{1 - \int_0^{2\rho(y_0)} \kappa_0(u)\,du}$. -/
@[expose] noncomputable def weakRateQ3 (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) : ℝ :=
  (∫ u in (0 : ℝ)..(radialDist xStar (newtonTraubY G x₀) +
      radialDist xStar (newtonTraubZ G x₀)), κ u) /
    (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u)

theorem weakRateQ3_def (G : X → Y) (xStar : X) (κ κ₀ : ℝ → ℝ) (x₀ : X) :
    weakRateQ3 G xStar κ κ₀ x₀ =
      (∫ u in (0 : ℝ)..(radialDist xStar (newtonTraubY G x₀) +
          radialDist xStar (newtonTraubZ G x₀)), κ u) /
        (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u) := rfl

/-! ### Single-Ray and Cross-Ray Substep Bounds -/

private lemma ray_substep_y_le [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar x : X} {δ : ℝ} {κ κ₀ : ℝ → ℝ}
    (hRoot : G xStar = 0)
    (hDiff : ∀ u ∈ Metric.ball xStar δ, DifferentiableAt ℝ G u)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip₀ : IsAverageCenterLipschitz G xStar δ κ₀)
    (hLip : IsRayAverageLipschitz G xStar δ κ)
    (hInt : IntervalIntegrable κ volume 0 (2 * δ))
    (hx : x ∈ Metric.ball xStar δ)
    (hI_lt : (∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u) < 1) :
    radialDist xStar (newtonTraubY G x) ≤
      ((∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ u * u) /
        (2 * (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u))) := by
  let rx := radialDist xStar x
  have hrx_nn : 0 ≤ rx := radialDist_nonneg xStar x
  have hrx_lt : rx < δ := mem_ball_iff_radialDist_lt.mp hx
  have hBanach := isInvertible_and_norm_inverse_comp_le hInv
    ((isAverageCenterLipschitz_iff.mp hLip₀) x hx) hI_lt
  have hMaster := norm_sub_inverse_apply_sub_root_le hRoot hDiff hCont hInv hx hBanach.1
  rw [← newtonTraubY_eq_sub] at hMaster
  have hInt_x : IntervalIntegrable κ volume 0 (2 * rx) :=
    hInt.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right (by linarith))
  have hRay := lemma_2_1_i_ray hCont hLip hx hInt_x
  have hInt_nn :
      0 ≤ ∫ τ in (0 : ℝ)..1,
        ‖(fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))‖ * rx :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (norm_nonneg _) hrx_nn
  calc
    radialDist xStar (newtonTraubY G x)
      ≤ ‖(fderiv ℝ G x).inverse.comp (fderiv ℝ G xStar)‖ *
          ∫ τ in (0 : ℝ)..1,
            ‖(fderiv ℝ G xStar).inverse.comp
              (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))‖ * rx := hMaster
    _ ≤ (1 / (1 - ∫ u in (0 : ℝ)..(2 * rx), κ₀ u)) *
          ((∫ u in (0 : ℝ)..(2 * rx), κ u * u) / 2) :=
      mul_le_mul hBanach.2 hRay hInt_nn (by positivity)
    _ = (∫ u in (0 : ℝ)..(2 * rx), κ u * u) /
          (2 * (1 - ∫ u in (0 : ℝ)..(2 * rx), κ₀ u)) := by
        dsimp only [rx]; rw [div_mul_div_comm, one_mul, mul_comm (1 - _)]

private lemma cross_ray_substep_le [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar w z : X} {δ R : ℝ} {κ κ₀ : ℝ → ℝ}
    (hRoot : G xStar = 0)
    (hDiff : ∀ u ∈ Metric.ball xStar δ, DifferentiableAt ℝ G u)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip₀ : IsAverageCenterLipschitz G xStar δ κ₀)
    (hLipCross : IsCrossRayAverageLipschitz G xStar δ κ)
    (hInt : IntervalIntegrable κ volume 0 R)
    (hw : w ∈ Metric.ball xStar δ) (hz : z ∈ Metric.ball xStar δ)
    (hWR : 2 * (radialDist xStar w + radialDist xStar z) ≤ R)
    (hIw_lt : (∫ u in (0 : ℝ)..(2 * radialDist xStar w), κ₀ u) < 1) :
    radialDist xStar (z - (fderiv ℝ G w).inverse (G z)) ≤
      (crossRayIntegral κ (radialDist xStar w) (radialDist xStar z) /
        (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar w), κ₀ u)) * radialDist xStar z := by
  let rz := radialDist xStar z
  have hrw_nn : 0 ≤ radialDist xStar w := radialDist_nonneg xStar w
  have hrz_nn : 0 ≤ rz := radialDist_nonneg xStar z
  have hBanach := isInvertible_and_norm_inverse_comp_le hInv
    ((isAverageCenterLipschitz_iff.mp hLip₀) w hw) hIw_lt
  have hMaster := norm_sub_inverse_apply_sub_root_le hRoot hDiff hCont hInv hz hBanach.1
  have hInt_wz : IntervalIntegrable κ volume 0 (2 * (radialDist xStar w + rz)) :=
    hInt.mono_set (by
      rw [uIcc_of_le (by positivity), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right hWR)
  have hCross := lemma_2_1_i_crossRay hCont hLipCross hw hz hInt_wz
  have hInt_nn :
      0 ≤ ∫ τ in (0 : ℝ)..1,
        ‖(fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ))‖ * rz :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (norm_nonneg _) hrz_nn
  calc
    radialDist xStar (z - (fderiv ℝ G w).inverse (G z))
      ≤ ‖(fderiv ℝ G w).inverse.comp (fderiv ℝ G xStar)‖ *
          ∫ τ in (0 : ℝ)..1,
            ‖(fderiv ℝ G xStar).inverse.comp
              (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ))‖ * rz := hMaster
    _ ≤ (1 / (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar w), κ₀ u)) *
          (crossRayIntegral κ (radialDist xStar w) rz * rz) :=
      mul_le_mul hBanach.2 hCross hInt_nn (by positivity)
    _ = (crossRayIntegral κ (radialDist xStar w) rz /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar w), κ₀ u)) * rz := by ring

private lemma intervalIntegrable_crossRay_inner_aux {κ : ℝ → ℝ} {R rx ry : ℝ}
    (hInt : IntervalIntegrable κ volume 0 R)
    (hrx : 0 ≤ rx) (hry : 0 ≤ ry) (hBound : 2 * (rx + ry) ≤ R) :
    IntervalIntegrable (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..(2 * (rx + τ * ry)), κ u) volume 0 1 := by
  have hR : 0 ≤ R := by linarith
  have hprim : ContinuousOn (fun x ↦ ∫ u in (0 : ℝ)..x, κ u) (Icc 0 R) := by
    simpa [uIcc_of_le hR] using
      intervalIntegral.continuousOn_primitive_interval' hInt left_mem_uIcc
  have hlin : ContinuousOn (fun τ : ℝ ↦ 2 * (rx + τ * ry)) (Icc 0 1) :=
    (by fun_prop : Continuous fun τ : ℝ ↦ 2 * (rx + τ * ry)).continuousOn
  have hmaps : MapsTo (fun τ : ℝ ↦ 2 * (rx + τ * ry)) (Icc 0 1) (Icc 0 R) :=
    fun τ hτ ↦ ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  exact (hprim.comp hlin hmaps).intervalIntegrable_of_Icc zero_le_one

private lemma crossRayIntegral_lt_of_pos_on_Ioo {κ : ℝ → ℝ} {rx ry δ : ℝ}
    (hδ : 0 < δ) (hrx₀ : 0 ≤ rx) (hrxδ : rx < δ) (hry₀ : 0 ≤ ry) (hryδ : ry < δ)
    (hInt : IntervalIntegrable κ volume 0 (4 * δ))
    (hPos : ∀ u ∈ Ioo 0 (4 * δ), 0 < κ u) :
    crossRayIntegral κ rx ry < crossRayIntegral κ δ δ := by
  have hInt1 := intervalIntegrable_crossRay_inner_aux hInt hrx₀ hry₀ (by linarith)
  have hInt2 := intervalIntegrable_crossRay_inner_aux hInt hδ.le hδ.le (by linarith)
  rw [crossRayIntegral_def, crossRayIntegral_def]
  have hDiff_pos : 0 < ∫ τ in (0 : ℝ)..1,
      ((∫ u in (0 : ℝ)..(2 * (δ + τ * δ)), κ u) -
        ∫ u in (0 : ℝ)..(2 * (rx + τ * ry)), κ u) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hInt2.sub hInt1) (fun τ hτ ↦ ?_)
      zero_lt_one
    have hlo : 0 ≤ 2 * (rx + τ * ry) := by nlinarith [hτ.1]
    have hlt : 2 * (rx + τ * ry) < 2 * (δ + τ * δ) := by nlinarith [hτ.1]
    have hhi : 2 * (δ + τ * δ) ≤ 4 * δ := by nlinarith [hτ.2]
    have hSub : IntervalIntegrable κ volume 0 (2 * (δ + τ * δ)) :=
      hInt.mono_set (by
        rw [uIcc_of_le (hlo.trans hlt.le), uIcc_of_le (by positivity)]
        exact Icc_subset_Icc_right hhi)
    have hStrict := integral_sub_lt_of_pos_on_Ioo hSub
      (fun u hu ↦ hPos u ⟨hu.1, hu.2.trans_le hhi⟩) hlo hlt
    linarith
  rw [intervalIntegral.integral_sub hInt2 hInt1] at hDiff_pos
  linarith

private lemma crossRayIntegral_pos_of_pos_on_Ioo {κ : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hInt : IntervalIntegrable κ volume 0 (4 * δ))
    (hPos : ∀ u ∈ Ioo 0 (4 * δ), 0 < κ u) :
    0 < crossRayIntegral κ δ δ := by
  simpa only [crossRayIntegral_zero_zero] using
    crossRayIntegral_lt_of_pos_on_Ioo hδ le_rfl hδ le_rfl hδ hInt hPos

/-! ### Repaired Weak $\kappa$-Average Linear Convergence -/

/-- Linear geometric convergence and substep error bounds for the three-step Newton–Traub
method under center $\kappa_0$-average, single-ray $\kappa$-average, and cross-ray
$\kappa$-average conditions on $B(x^*, \delta)$ with
$\mathrm{crossRayIntegral}(\kappa, \delta, \delta) + \int_0^{2\delta} \kappa_0(u)\,du \le 1$
and strict positivity of $\kappa$ on $(0, 4\delta)$: every $x_0 \in B(x^*, \delta)$ yields
contraction factors $q_1, q_2^{\mathrm{cross}}, q_3^{\mathrm{cross}} < 1$ and geometric
convergence to $x^*$. -/
theorem theorem_5_1_linear_repaired [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar x₀ : X} {δ : ℝ} {κ κ₀ : ℝ → ℝ}
    (hδ : 0 < δ)
    (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip₀ : IsAverageCenterLipschitz G xStar δ κ₀)
    (hLipRay : IsRayAverageLipschitz G xStar δ κ)
    (hLipCross : IsCrossRayAverageLipschitz G xStar δ κ)
    (hInt₀ : IntervalIntegrable κ₀ volume 0 (2 * δ))
    (hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u)
    (hInt : IntervalIntegrable κ volume 0 (4 * δ))
    (hNonneg : ∀ u ∈ Icc 0 (4 * δ), 0 ≤ κ u)
    (hPos : ∀ u ∈ Ioo 0 (4 * δ), 0 < κ u)
    (hRadius : crossRayIntegral κ δ δ + (∫ u in (0 : ℝ)..(2 * δ), κ₀ u) ≤ 1)
    (hx₀ : x₀ ∈ Metric.ball xStar δ) :
    (0 ≤ weakRateQ1 xStar κ κ₀ x₀ ∧ weakRateQ1 xStar κ κ₀ x₀ < 1) ∧
      (0 ≤ crossRayRateC2 G xStar κ κ₀ x₀ ∧ crossRayRateC2 G xStar κ κ₀ x₀ < 1) ∧
      (0 ≤ crossRayRateC3 G xStar κ κ₀ x₀ ∧ crossRayRateC3 G xStar κ κ₀ x₀ < 1) ∧
      (∀ t : ℕ, newtonTraubIter G x₀ t ∈ Metric.ball xStar δ) ∧
      (∀ t : ℕ,
        let xt := newtonTraubIter G x₀ t
        let yt := newtonTraubY G xt
        let zt := newtonTraubZ G xt
        radialDist xStar yt ≤
          (∫ u in (0 : ℝ)..(2 * radialDist xStar xt), κ u * u) /
            (2 * (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar xt), κ₀ u)) ∧
          radialDist xStar yt ≤ weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar xt ∧
          radialDist xStar zt ≤
            (crossRayIntegral κ (radialDist xStar xt) (radialDist xStar yt) /
              (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar xt), κ₀ u)) * radialDist xStar yt ∧
          radialDist xStar zt ≤
            crossRayRateC2 G xStar κ κ₀ x₀ * weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar xt ∧
          radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
            (crossRayIntegral κ (radialDist xStar yt) (radialDist xStar zt) /
              (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar yt), κ₀ u)) * radialDist xStar zt ∧
          radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
            crossRayRateC3 G xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ *
              weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar xt) ∧
      (∀ t : ℕ,
        radialDist xStar (newtonTraubIter G x₀ t) ≤
          (weakRateQ1 xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ *
            crossRayRateC3 G xStar κ κ₀ x₀) ^ t * radialDist xStar x₀) ∧
      Tendsto (newtonTraubIter G x₀) atTop (nhds xStar) := by
  have hrx₀_nn : 0 ≤ radialDist xStar x₀ := radialDist_nonneg xStar x₀
  have hrx₀_lt : radialDist xStar x₀ < δ := mem_ball_iff_radialDist_lt.mp hx₀
  have h2δ_pos : 0 < 2 * δ := by positivity
  have h4δ_pos : 0 < 4 * δ := by positivity
  have hInt2δ : IntervalIntegrable κ volume 0 (2 * δ) :=
    hInt.mono_set (by
      rw [uIcc_of_le h2δ_pos.le, uIcc_of_le h4δ_pos.le]; exact Icc_subset_Icc_right (by linarith))
  have hNonneg2δ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ u :=
    fun u hu ↦ hNonneg u ⟨hu.1, hu.2.trans (by linarith)⟩
  have hCrossδ_pos : 0 < crossRayIntegral κ δ δ :=
    crossRayIntegral_pos_of_pos_on_Ioo hδ hInt hPos
  have hI2δ_le_cross : (∫ u in (0 : ℝ)..(2 * δ), κ u) ≤ crossRayIntegral κ δ δ := by
    have hIntInner := intervalIntegrable_crossRay_inner_aux hInt hδ.le hδ.le (by linarith)
    rw [crossRayIntegral_def]
    have hc :
        (∫ u in (0 : ℝ)..(2 * δ), κ u) = ∫ _ in (0 : ℝ)..1, ∫ u in (0 : ℝ)..(2 * δ), κ u := by
      simp
    rw [hc]
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hIntInner
      fun τ hτ ↦ ?_
    exact integral_le_of_le_on hInt hNonneg h2δ_pos.le (by nlinarith [hτ.1]) (by nlinarith [hτ.2])
  have hIx₀_lt_Iδ :
      (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ u) < ∫ u in (0 : ℝ)..(2 * δ), κ u :=
    integral_sub_lt_of_pos_on_Ioo hInt2δ (fun u hu ↦ hPos u ⟨hu.1, hu.2.trans (by linarith)⟩)
      (mul_nonneg two_pos.le hrx₀_nn) (by linarith)
  have hIx₀₀_le_Iδ₀ :
      (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) ≤ ∫ u in (0 : ℝ)..(2 * δ), κ₀ u :=
    integral_le_of_le_on hInt₀ hNonneg₀ (mul_nonneg two_pos.le hrx₀_nn) (by linarith) le_rfl
  have hIx₀₀_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u :=
    intervalIntegral.integral_nonneg (mul_nonneg two_pos.le hrx₀_nn) fun u hu ↦
      hNonneg₀ u ⟨hu.1, hu.2.trans (by linarith)⟩
  have hIx₀_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ u :=
    intervalIntegral.integral_nonneg (mul_nonneg two_pos.le hrx₀_nn) fun u hu ↦
      hNonneg u ⟨hu.1, hu.2.trans (by linarith)⟩
  have hIδ₀_lt_one : (∫ u in (0 : ℝ)..(2 * δ), κ₀ u) < 1 := by linarith
  have hIx₀₀_lt_one : (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) < 1 := by linarith
  have hq₁_nn : 0 ≤ weakRateQ1 xStar κ κ₀ x₀ := by
    rw [weakRateQ1_def]
    exact div_nonneg hIx₀_nn (by linarith)
  have hq₁_lt : weakRateQ1 xStar κ κ₀ x₀ < 1 := by
    rw [weakRateQ1_def, div_lt_one (by linarith)]
    linarith [hRadius, hI2δ_le_cross]
  have hy₀_raw : radialDist xStar (newtonTraubY G x₀) ≤
      (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ u * u) /
        (2 * (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u)) :=
    ray_substep_y_le hRoot hDiff hCont hInv hLip₀ hLipRay hInt2δ hx₀ hIx₀₀_lt_one
  have hy₀_le_q1 : radialDist xStar (newtonTraubY G x₀) ≤
      weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar x₀ := by
    have hMul := integral_mul_id_le_const_mul_integral (mul_nonneg two_pos.le hrx₀_nn)
      (by linarith) hInt2δ hNonneg2δ
    have hdiv :
        (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ u * u) /
            (2 * (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u)) ≤
          ((2 * radialDist xStar x₀) * ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ u) /
            (2 * (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u)) :=
      div_le_div_of_nonneg_right hMul (by linarith)
    refine hy₀_raw.trans (hdiv.trans_eq ?_)
    have hden : 1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u ≠ 0 := by linarith
    rw [weakRateQ1_def]; field_simp [hden]
  have hy₀_le_rx₀ : radialDist xStar (newtonTraubY G x₀) ≤ radialDist xStar x₀ :=
    hy₀_le_q1.trans (mul_le_of_le_one_left hrx₀_nn hq₁_lt.le)
  have hy₀_lt_δ : radialDist xStar (newtonTraubY G x₀) < δ := hy₀_le_rx₀.trans_lt hrx₀_lt
  have hy₀_mem : newtonTraubY G x₀ ∈ Metric.ball xStar δ := mem_ball_iff_radialDist_lt.mpr hy₀_lt_δ
  have hIy₀₀_le_Ix₀₀ :
      (∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u) ≤
        ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u :=
    integral_le_of_le_on hInt₀ hNonneg₀ (mul_nonneg two_pos.le (radialDist_nonneg _ _))
      (by linarith) (by linarith)
  have hIy₀₀_lt_one :
      (∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u) < 1 := by linarith
  have hCross0_lt_δ : crossRayIntegral κ (radialDist xStar x₀)
      (radialDist xStar (newtonTraubY G x₀)) < crossRayIntegral κ δ δ :=
    crossRayIntegral_lt_of_pos_on_Ioo hδ hrx₀_nn hrx₀_lt (radialDist_nonneg _ _) hy₀_lt_δ hInt hPos
  have hCross0_nn : 0 ≤ crossRayIntegral κ (radialDist xStar x₀)
      (radialDist xStar (newtonTraubY G x₀)) :=
    crossRayIntegral_nonneg hrx₀_nn (radialDist_nonneg _ _) fun u hu ↦
      hNonneg u ⟨hu.1, hu.2.trans (by linarith)⟩
  have hq₂_nn : 0 ≤ crossRayRateC2 G xStar κ κ₀ x₀ := by
    rw [crossRayRateC2_def]
    exact div_nonneg hCross0_nn (by linarith)
  have hq₂_lt : crossRayRateC2 G xStar κ κ₀ x₀ < 1 := by
    rw [crossRayRateC2_def, div_lt_one (by linarith)]
    linarith [hRadius]
  have hz₀_raw : radialDist xStar (newtonTraubZ G x₀) ≤
      (crossRayIntegral κ (radialDist xStar x₀) (radialDist xStar (newtonTraubY G x₀)) /
        (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u)) *
        radialDist xStar (newtonTraubY G x₀) := by
    simpa only [newtonTraubZ_def] using
      cross_ray_substep_le hRoot hDiff hCont hInv hLip₀ hLipCross hInt hx₀ hy₀_mem
        (by linarith) hIx₀₀_lt_one
  have hz₀_le_ry₀ : radialDist xStar (newtonTraubZ G x₀) ≤
      radialDist xStar (newtonTraubY G x₀) :=
    hz₀_raw.trans (mul_le_of_le_one_left (radialDist_nonneg _ _)
      (by simpa only [crossRayRateC2_def] using hq₂_lt.le))
  have hz₀_lt_δ : radialDist xStar (newtonTraubZ G x₀) < δ := hz₀_le_ry₀.trans_lt hy₀_lt_δ
  have hCross1_lt_δ : crossRayIntegral κ (radialDist xStar (newtonTraubY G x₀))
      (radialDist xStar (newtonTraubZ G x₀)) < crossRayIntegral κ δ δ :=
    crossRayIntegral_lt_of_pos_on_Ioo hδ (radialDist_nonneg _ _) hy₀_lt_δ
      (radialDist_nonneg _ _) hz₀_lt_δ hInt hPos
  have hCross1_nn : 0 ≤ crossRayIntegral κ (radialDist xStar (newtonTraubY G x₀))
      (radialDist xStar (newtonTraubZ G x₀)) :=
    crossRayIntegral_nonneg (radialDist_nonneg _ _) (radialDist_nonneg _ _) fun u hu ↦
      hNonneg u ⟨hu.1, hu.2.trans (by linarith)⟩
  have hq₃_nn : 0 ≤ crossRayRateC3 G xStar κ κ₀ x₀ := by
    rw [crossRayRateC3_def]
    exact div_nonneg hCross1_nn (by linarith)
  have hq₃_lt : crossRayRateC3 G xStar κ κ₀ x₀ < 1 := by
    rw [crossRayRateC3_def, div_lt_one (by linarith)]
    linarith [hRadius]
  have hSub_x : ∀ x : X,
      radialDist xStar x ≤ radialDist xStar x₀ →
      (x = x₀ ∨ radialDist xStar x ≤ radialDist xStar (newtonTraubZ G x₀)) →
      radialDist xStar (newtonTraubY G x) ≤
        (∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ u * u) /
          (2 * (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) ∧
      radialDist xStar (newtonTraubY G x) ≤ weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar x ∧
      radialDist xStar (newtonTraubZ G x) ≤
        (crossRayIntegral κ (radialDist xStar x) (radialDist xStar (newtonTraubY G x)) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) *
          radialDist xStar (newtonTraubY G x) ∧
      radialDist xStar (newtonTraubZ G x) ≤
        crossRayRateC2 G xStar κ κ₀ x₀ * weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar x ∧
      radialDist xStar (newtonTraubStep G x) ≤
        (crossRayIntegral κ (radialDist xStar (newtonTraubY G x))
            (radialDist xStar (newtonTraubZ G x)) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u)) *
          radialDist xStar (newtonTraubZ G x) ∧
      radialDist xStar (newtonTraubStep G x) ≤
        crossRayRateC3 G xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ *
          weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar x ∧
      radialDist xStar (newtonTraubStep G x) ≤ radialDist xStar (newtonTraubZ G x₀) := by
    intro x hx_le_x₀ hBranch
    have hx_nn : 0 ≤ radialDist xStar x := radialDist_nonneg _ _
    have hx_mem : x ∈ Metric.ball xStar δ :=
      mem_ball_iff_radialDist_lt.mpr (hx_le_x₀.trans_lt hrx₀_lt)
    have hIx₀_le : (∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u) ≤
        ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u :=
      integral_le_of_le_on hInt₀ hNonneg₀ (mul_nonneg two_pos.le hx_nn) (by linarith) (by linarith)
    have hIx_le : (∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ u) ≤
        ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ u :=
      integral_le_of_le_on hInt hNonneg (mul_nonneg two_pos.le hx_nn) (by linarith) (by linarith)
    have hIx_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ u :=
      intervalIntegral.integral_nonneg (mul_nonneg two_pos.le hx_nn) fun u hu ↦
        hNonneg u ⟨hu.1, hu.2.trans (by linarith)⟩
    have hy_raw : radialDist xStar (newtonTraubY G x) ≤
        (∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ u * u) /
          (2 * (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) :=
      ray_substep_y_le hRoot hDiff hCont hInv hLip₀ hLipRay hInt2δ hx_mem (by linarith)
    have hy_q1 : radialDist xStar (newtonTraubY G x) ≤
        weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar x := by
      have hMul := integral_mul_id_le_const_mul_integral (mul_nonneg two_pos.le hx_nn)
        (by linarith) hInt2δ hNonneg2δ
      have hdiv :
          (∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ u * u) /
              (2 * (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) ≤
            ((2 * radialDist xStar x) * ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ u) /
              (2 * (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) :=
        div_le_div_of_nonneg_right hMul (by linarith)
      have hq1_bound : (∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ u) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u) ≤ weakRateQ1 xStar κ κ₀ x₀ := by
        rw [weakRateQ1_def]
        exact div_le_div₀ hIx₀_nn hIx_le (by linarith) (by linarith)
      have hden : 1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u ≠ 0 := by linarith
      calc
        radialDist xStar (newtonTraubY G x)
          ≤ ((2 * radialDist xStar x) * ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ u) /
              (2 * (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) :=
            hy_raw.trans hdiv
        _ = ((∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ u) /
              (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) * radialDist xStar x := by
            field_simp [hden]
        _ ≤ weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar x :=
            mul_le_mul_of_nonneg_right hq1_bound hx_nn
    have hy_le_x : radialDist xStar (newtonTraubY G x) ≤ radialDist xStar x :=
      hy_q1.trans (mul_le_of_le_one_left hx_nn hq₁_lt.le)
    have hy_mem : newtonTraubY G x ∈ Metric.ball xStar δ :=
      mem_ball_iff_radialDist_lt.mpr ((hy_le_x.trans hx_le_x₀).trans_lt hrx₀_lt)
    have hy_le_y₀ : radialDist xStar (newtonTraubY G x) ≤
        radialDist xStar (newtonTraubY G x₀) := by
      rcases hBranch with rfl | hx_le_z₀
      · rfl
      · exact hy_le_x.trans (hx_le_z₀.trans hz₀_le_ry₀)
    have hIy₀_le_Ix₀ :
        (∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u) ≤
          ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u :=
      integral_le_of_le_on hInt₀ hNonneg₀ (mul_nonneg two_pos.le (radialDist_nonneg _ _))
        (by linarith) (by linarith)
    have hz_raw : radialDist xStar (newtonTraubZ G x) ≤
        (crossRayIntegral κ (radialDist xStar x) (radialDist xStar (newtonTraubY G x)) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) *
          radialDist xStar (newtonTraubY G x) := by
      rw [newtonTraubZ_def]
      exact cross_ray_substep_le hRoot hDiff hCont hInv hLip₀ hLipCross hInt hx_mem hy_mem
        (by linarith [mem_ball_iff_radialDist_lt.mp hy_mem]) (by linarith)
    have hRatio2_le_one :
        crossRayIntegral κ (radialDist xStar x) (radialDist xStar (newtonTraubY G x)) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have hC_le : crossRayIntegral κ (radialDist xStar x) (radialDist xStar (newtonTraubY G x)) ≤
          crossRayIntegral κ δ δ :=
        crossRayIntegral_mono hx_nn (hx_le_x₀.trans hrx₀_lt.le) (radialDist_nonneg _ _)
          (mem_ball_iff_radialDist_lt.mp hy_mem).le (by linarith : 2 * (δ + δ) ≤ 4 * δ)
          hNonneg hInt
      linarith [hRadius]
    have hz_le_y : radialDist xStar (newtonTraubZ G x) ≤ radialDist xStar (newtonTraubY G x) :=
      hz_raw.trans (mul_le_of_le_one_left (radialDist_nonneg _ _) hRatio2_le_one)
    have hz_mem : newtonTraubZ G x ∈ Metric.ball xStar δ :=
      mem_ball_iff_radialDist_lt.mpr ((hz_le_y.trans (hy_le_x.trans hx_le_x₀)).trans_lt hrx₀_lt)
    have hz_le_z₀ : radialDist xStar (newtonTraubZ G x) ≤
        radialDist xStar (newtonTraubZ G x₀) := by
      rcases hBranch with rfl | hx_le_z₀
      · rfl
      · exact hz_le_y.trans (hy_le_x.trans hx_le_z₀)
    have hx1_raw : radialDist xStar (newtonTraubStep G x) ≤
        (crossRayIntegral κ (radialDist xStar (newtonTraubY G x))
            (radialDist xStar (newtonTraubZ G x)) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u)) *
          radialDist xStar (newtonTraubZ G x) := by
      rw [newtonTraubStep_def]
      exact cross_ray_substep_le hRoot hDiff hCont hInv hLip₀ hLipCross hInt hy_mem hz_mem
        (by linarith [mem_ball_iff_radialDist_lt.mp hy_mem, mem_ball_iff_radialDist_lt.mp hz_mem])
        (by linarith)
    have hRatio3_le_one :
        crossRayIntegral κ (radialDist xStar (newtonTraubY G x))
            (radialDist xStar (newtonTraubZ G x)) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have hC_le : crossRayIntegral κ (radialDist xStar (newtonTraubY G x))
            (radialDist xStar (newtonTraubZ G x)) ≤ crossRayIntegral κ δ δ :=
        crossRayIntegral_mono (radialDist_nonneg _ _) (mem_ball_iff_radialDist_lt.mp hy_mem).le
          (radialDist_nonneg _ _) (mem_ball_iff_radialDist_lt.mp hz_mem).le
          (by linarith : 2 * (δ + δ) ≤ 4 * δ) hNonneg hInt
      linarith [hRadius]
    have hx1_le_z : radialDist xStar (newtonTraubStep G x) ≤ radialDist xStar (newtonTraubZ G x) :=
      hx1_raw.trans (mul_le_of_le_one_left (radialDist_nonneg _ _) hRatio3_le_one)
    have hRatio2_q2 :
        crossRayIntegral κ (radialDist xStar x) (radialDist xStar (newtonTraubY G x)) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u) ≤
            crossRayRateC2 G xStar κ κ₀ x₀ := by
      rw [crossRayRateC2_def]
      have hCross_le := crossRayIntegral_mono hx_nn hx_le_x₀ (radialDist_nonneg _ _) hy_le_y₀
        (by linarith) hNonneg hInt
      exact div_le_div₀ hCross0_nn hCross_le (by linarith) (by linarith)
    have hRatio3_q3 :
        crossRayIntegral κ (radialDist xStar (newtonTraubY G x))
            (radialDist xStar (newtonTraubZ G x)) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u) ≤
            crossRayRateC3 G xStar κ κ₀ x₀ := by
      rw [crossRayRateC3_def]
      have hCross_le := crossRayIntegral_mono (radialDist_nonneg _ _) hy_le_y₀
        (radialDist_nonneg _ _) hz_le_z₀ (by linarith) hNonneg hInt
      have hIy₀_le : (∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u) ≤
          ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u :=
        integral_le_of_le_on hInt₀ hNonneg₀ (mul_nonneg two_pos.le (radialDist_nonneg _ _))
          (by linarith) (by linarith)
      exact div_le_div₀ hCross1_nn hCross_le (by linarith) (by linarith)
    have hz_q21 : radialDist xStar (newtonTraubZ G x) ≤
        crossRayRateC2 G xStar κ κ₀ x₀ * weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar x := by
      calc
        radialDist xStar (newtonTraubZ G x)
          ≤ crossRayRateC2 G xStar κ κ₀ x₀ * radialDist xStar (newtonTraubY G x) :=
            hz_raw.trans (mul_le_mul_of_nonneg_right hRatio2_q2 (radialDist_nonneg _ _))
        _ ≤ crossRayRateC2 G xStar κ κ₀ x₀ * (weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar x) :=
            mul_le_mul_of_nonneg_left hy_q1 hq₂_nn
        _ = crossRayRateC2 G xStar κ κ₀ x₀ * weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar x := by
            ring
    have hx1_q321 : radialDist xStar (newtonTraubStep G x) ≤
        crossRayRateC3 G xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ *
          weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar x := by
      calc
        radialDist xStar (newtonTraubStep G x)
          ≤ crossRayRateC3 G xStar κ κ₀ x₀ * radialDist xStar (newtonTraubZ G x) :=
            hx1_raw.trans (mul_le_mul_of_nonneg_right hRatio3_q3 (radialDist_nonneg _ _))
        _ ≤ crossRayRateC3 G xStar κ κ₀ x₀ *
            (crossRayRateC2 G xStar κ κ₀ x₀ * weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar x) :=
            mul_le_mul_of_nonneg_left hz_q21 hq₃_nn
        _ = crossRayRateC3 G xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ *
              weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar x := by ring
    exact ⟨hy_raw, hy_q1, hz_raw, hz_q21, hx1_raw, hx1_q321, hx1_le_z.trans hz_le_z₀⟩
  have hIter_inv : ∀ t : ℕ,
      radialDist xStar (newtonTraubIter G x₀ t) ≤ radialDist xStar x₀ ∧
        (newtonTraubIter G x₀ t = x₀ ∨
          radialDist xStar (newtonTraubIter G x₀ t) ≤ radialDist xStar (newtonTraubZ G x₀)) := by
    intro t
    induction t with
    | zero => exact ⟨le_rfl, Or.inl rfl⟩
    | succ t ih =>
      have hst := hSub_x (newtonTraubIter G x₀ t) ih.1 ih.2
      rw [newtonTraubIter_succ]
      exact ⟨hst.2.2.2.2.2.2.trans (hz₀_le_ry₀.trans hy₀_le_rx₀), Or.inr hst.2.2.2.2.2.2⟩
  have hGeom : ∀ t : ℕ,
      radialDist xStar (newtonTraubIter G x₀ t) ≤
        (weakRateQ1 xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ *
          crossRayRateC3 G xStar κ κ₀ x₀) ^ t * radialDist xStar x₀ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hst := (hSub_x (newtonTraubIter G x₀ t) (hIter_inv t).1 (hIter_inv t).2).2.2.2.2.2.1
      rw [← newtonTraubIter_succ] at hst
      calc
        radialDist xStar (newtonTraubIter G x₀ (t + 1))
          ≤ crossRayRateC3 G xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ *
              weakRateQ1 xStar κ κ₀ x₀ * radialDist xStar (newtonTraubIter G x₀ t) := hst
        _ ≤ (crossRayRateC3 G xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ *
              weakRateQ1 xStar κ κ₀ x₀) *
              ((weakRateQ1 xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ *
                crossRayRateC3 G xStar κ κ₀ x₀) ^ t * radialDist xStar x₀) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (weakRateQ1 xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ *
              crossRayRateC3 G xStar κ κ₀ x₀) ^ (t + 1) * radialDist xStar x₀ := by
            rw [pow_succ']; ring
  have hProd_lt : weakRateQ1 xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ *
      crossRayRateC3 G xStar κ κ₀ x₀ < 1 := by
    have h12 : weakRateQ1 xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ ≤ 1 :=
      (mul_le_of_le_one_left hq₂_nn hq₁_lt.le).trans hq₂_lt.le
    calc
      weakRateQ1 xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ *
          crossRayRateC3 G xStar κ κ₀ x₀
        ≤ 1 * crossRayRateC3 G xStar κ κ₀ x₀ := mul_le_mul_of_nonneg_right h12 hq₃_nn
      _ < 1 := by linarith
  refine ⟨⟨hq₁_nn, hq₁_lt⟩, ⟨hq₂_nn, hq₂_lt⟩, ⟨hq₃_nn, hq₃_lt⟩,
    fun t ↦ mem_ball_iff_radialDist_lt.mpr ((hIter_inv t).1.trans_lt hrx₀_lt),
    fun t ↦ ?_, hGeom, ?_⟩
  · have hst := hSub_x (newtonTraubIter G x₀ t) (hIter_inv t).1 (hIter_inv t).2
    simpa only [newtonTraubIter_succ] using
      ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1⟩
  · exact tendsto_zero_of_geometric_radialDist (by positivity) hProd_lt hGeom

/-! ### Repaired Weak $\kappa$-Average Order-$(1 + 3a + a^2)$ Convergence -/

private lemma cross_ray_order_step_y {a rx₀ C₁ rxt ryt δ : ℝ} {κ κ₀ : ℝ → ℝ}
    (ha₀ : 0 ≤ a) (hInt : IntervalIntegrable κ volume 0 (2 * δ))
    (hNonneg : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ u)
    (hMono : MonotoneOn (weakAverageFn a κ) (Ioc 0 (2 * δ)))
    (hrx₀_pos : 0 < rx₀) (h2rx₀_le_2δ : 2 * rx₀ ≤ 2 * δ)
    (hIx₀₀_lt_one : (∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) < 1)
    (hIxt₀_le_Ix₀₀ : (∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) ≤ ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u)
    (hC₁_eq : C₁ = (∫ u in (0 : ℝ)..(2 * rx₀), κ u * u) /
      (2 * rx₀ * (1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u)))
    (hrxt_nn : 0 ≤ rxt) (hrxt_le_rx₀ : rxt ≤ rx₀) (hryt_nn : 0 ≤ ryt)
    (hryt_raw : ryt ≤ (∫ u in (0 : ℝ)..(2 * rxt), κ u * u) /
      (2 * (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u)))
    (hryt_le_rxt : ryt ≤ rxt) : ryt ≤ (C₁ / rx₀ ^ a) * rxt ^ (a + 1) := by
  have hC₁_nn : 0 ≤ C₁ := by
    rw [hC₁_eq]
    refine div_nonneg (intervalIntegral.integral_nonneg (by positivity) fun u hu ↦
      mul_nonneg (hNonneg u ⟨hu.1, hu.2.trans h2rx₀_le_2δ⟩) hu.1) ?_
    exact mul_nonneg (by positivity) (by linarith)
  rcases eq_or_lt_of_le hrxt_nn with h0 | hrxt_pos
  · have : ryt = 0 := le_antisymm (by simpa [← h0] using hryt_le_rxt) hryt_nn
    rw [this, ← h0, Real.zero_rpow (by linarith), mul_zero]
  · have hratio := single_ray_integral_le_of_mono hInt hNonneg hMono (by positivity : 0 < 2 * rxt)
      (by linarith) h2rx₀_le_2δ
    rw [show (2 * rxt) / (2 * rx₀) = rxt / rx₀ by field_simp] at hratio
    have hInt₀_mul_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * rx₀), κ u * u :=
      intervalIntegral.integral_nonneg (by positivity) fun u hu ↦
        mul_nonneg (hNonneg u ⟨hu.1, hu.2.trans h2rx₀_le_2δ⟩) hu.1
    have hAvg_le : ((∫ u in (0 : ℝ)..(2 * rxt), κ u * u) / (2 * rxt)) /
        (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) ≤ (rxt / rx₀) ^ a * C₁ := by
      have h1 : ((∫ u in (0 : ℝ)..(2 * rxt), κ u * u) / (2 * rxt)) /
            (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) ≤
          ((rxt / rx₀) ^ a * ((∫ u in (0 : ℝ)..(2 * rx₀), κ u * u) / (2 * rx₀))) /
            (1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) :=
        div_le_div₀ (mul_nonneg (Real.rpow_nonneg (div_nonneg hrxt_pos.le hrx₀_pos.le) _)
          (div_nonneg hInt₀_mul_nn (by positivity))) hratio (by linarith) (by linarith)
      refine h1.trans_eq ?_; rw [hC₁_eq]
      have hden : 1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u ≠ 0 := by linarith
      field_simp [hrx₀_pos.ne', hden]
    have hRaw_eq : (∫ u in (0 : ℝ)..(2 * rxt), κ u * u) /
          (2 * (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u)) =
        (((∫ u in (0 : ℝ)..(2 * rxt), κ u * u) / (2 * rxt)) /
          (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u)) * rxt := by
      have hden : 1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u ≠ 0 := by linarith
      field_simp [hrxt_pos.ne', hden]
    refine (hryt_raw.trans_eq hRaw_eq).trans
      ((mul_le_mul_of_nonneg_right hAvg_le hrxt_pos.le).trans_eq ?_)
    rw [Real.div_rpow hrxt_pos.le hrx₀_pos.le, Real.rpow_add hrxt_pos, Real.rpow_one]; ring

private lemma cross_ray_order_step_z {a rx₀ ry₀ C₁ C₂ rxt ryt rzt δ : ℝ} {κ κ₀ : ℝ → ℝ}
    (ha₀ : 0 ≤ a) (hInt : IntervalIntegrable κ volume 0 (4 * δ))
    (hNonneg : ∀ u ∈ Icc 0 (4 * δ), 0 ≤ κ u)
    (hMono : MonotoneOn (weakAverageFn a κ) (Ioc 0 (4 * δ)))
    (hrx₀_pos : 0 < rx₀) (hry₀_pos : 0 < ry₀) (hry₀_le_rx₀ : ry₀ ≤ rx₀) (hrx₀_lt_δ : rx₀ < δ)
    (hIx₀₀_lt_one : (∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) < 1)
    (hIxt₀_le_Ix₀₀ : (∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) ≤ ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u)
    (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂)
    (hC₂_eq : C₂ = crossRayIntegral κ rx₀ ry₀ / (1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u))
    (hrxt_nn : 0 ≤ rxt) (hrxt_le_rx₀ : rxt ≤ rx₀) (hryt_nn : 0 ≤ ryt) (hryt_le_rxt : ryt ≤ rxt)
    (hryt_le_ry₀ : ryt ≤ ry₀) (hrzt_nn : 0 ≤ rzt)
    (hyt_a : ryt ≤ (C₁ / rx₀ ^ a) * rxt ^ (a + 1))
    (hrzt_raw : rzt ≤ (crossRayIntegral κ rxt ryt / (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u)) * ryt)
    (hrzt_le_ryt : rzt ≤ ryt) : rzt ≤ (C₁ * C₂ / (rx₀ ^ a * ry₀ ^ a)) * rxt ^ (2 * a + 1) := by
  rcases eq_or_lt_of_le hryt_nn with h0 | hryt_pos
  · have : rzt = 0 := le_antisymm (by simpa [← h0] using hrzt_le_ryt) hrzt_nn
    rw [this]; positivity
  · have hrxt_pos : 0 < rxt := hryt_pos.trans_le hryt_le_rxt
    have hCross_le := crossRayIntegral_le_rpow_mul ha₀ hInt hNonneg hMono hrxt_nn hrxt_le_rx₀
      hryt_nn hryt_le_ry₀ hryt_le_rxt hry₀_pos hry₀_le_rx₀ (by linarith)
    have hCross₀_nn : 0 ≤ crossRayIntegral κ rx₀ ry₀ := crossRayIntegral_nonneg
      hrx₀_pos.le hry₀_pos.le fun u hu ↦ hNonneg u ⟨hu.1, hu.2.trans (by linarith)⟩
    have hRatio : crossRayIntegral κ rxt ryt / (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) ≤
        (rxt / ry₀) ^ a * C₂ := by
      have h1 : crossRayIntegral κ rxt ryt / (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) ≤
          ((rxt / ry₀) ^ a * crossRayIntegral κ rx₀ ry₀) /
            (1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) := div_le_div₀ (mul_nonneg
        (Real.rpow_nonneg (div_nonneg hrxt_pos.le hry₀_pos.le) _) hCross₀_nn)
        hCross_le (by linarith) (by linarith)
      refine h1.trans_eq ?_; rw [hC₂_eq]; ring
    have hre : rxt ^ a * rxt ^ (a + 1) = rxt ^ (2 * a + 1) := by
      rw [← Real.rpow_add hrxt_pos]; congr 1; ring
    refine (hrzt_raw.trans (mul_le_mul hRatio hyt_a hryt_nn (by positivity))).trans_eq ?_
    rw [Real.div_rpow hrxt_pos.le hry₀_pos.le, ← hre]; ring

private lemma cross_ray_order_step_x {a rx₀ ry₀ rz₀ C₁ C₂ C₃ rxt ryt rzt rx1 δ : ℝ}
    {κ κ₀ : ℝ → ℝ} (ha₀ : 0 ≤ a) (hInt : IntervalIntegrable κ volume 0 (4 * δ))
    (hNonneg : ∀ u ∈ Icc 0 (4 * δ), 0 ≤ κ u)
    (hMono : MonotoneOn (weakAverageFn a κ) (Ioc 0 (4 * δ)))
    (hrx₀_pos : 0 < rx₀) (hry₀_pos : 0 < ry₀) (hrz₀_pos : 0 < rz₀)
    (hrz₀_le_ry₀ : rz₀ ≤ ry₀) (hry₀_lt_δ : ry₀ < δ)
    (hIy₀₀_lt_one : (∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u) < 1)
    (hIyt₀_le_Iy₀₀ : (∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) ≤ ∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u)
    (hC₁_pos : 0 < C₁) (hC₂_nn : 0 ≤ C₂) (hC₃_nn : 0 ≤ C₃)
    (hC₃_eq : C₃ = crossRayIntegral κ ry₀ rz₀ / (1 - ∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u))
    (hrxt_nn : 0 ≤ rxt) (hryt_nn : 0 ≤ ryt) (hryt_le_ry₀ : ryt ≤ ry₀) (hrzt_nn : 0 ≤ rzt)
    (hrzt_le_ryt : rzt ≤ ryt) (hrzt_le_rz₀ : rzt ≤ rz₀) (hrx1_nn : 0 ≤ rx1)
    (hyt_a : ryt ≤ (C₁ / rx₀ ^ a) * rxt ^ (a + 1))
    (hzt_a : rzt ≤ (C₁ * C₂ / (rx₀ ^ a * ry₀ ^ a)) * rxt ^ (2 * a + 1))
    (hrx1_raw : rx1 ≤ (crossRayIntegral κ ryt rzt / (1 - ∫ u in (0 : ℝ)..(2 * ryt), κ₀ u)) * rzt)
    (hrx1_le_rzt : rx1 ≤ rzt) :
    rx1 ≤ (C₁ ^ (a + 1) * C₂ * C₃ / (rx₀ ^ (a + a ^ 2) * ry₀ ^ a * rz₀ ^ a)) *
      rxt ^ ((a + 1) ^ 2 + a) := by
  rcases eq_or_lt_of_le hrzt_nn with h0 | hrzt_pos
  · have : rx1 = 0 := le_antisymm (by simpa [← h0] using hrx1_le_rzt) hrx1_nn
    rw [this]; positivity
  · have hryt_pos : 0 < ryt := hrzt_pos.trans_le hrzt_le_ryt
    have hrxt_pos : 0 < rxt := by
      by_contra hle
      have h0 : rxt = 0 := le_antisymm (not_lt.mp hle) hrxt_nn
      have : ryt ≤ 0 := by simpa [h0, Real.zero_rpow (by linarith : a + 1 ≠ 0)] using hyt_a
      linarith
    have hCross_le := crossRayIntegral_le_rpow_mul ha₀ hInt hNonneg hMono hryt_nn hryt_le_ry₀
      hrzt_nn hrzt_le_rz₀ hrzt_le_ryt hrz₀_pos hrz₀_le_ry₀ (by linarith)
    have hCross₁_nn : 0 ≤ crossRayIntegral κ ry₀ rz₀ := crossRayIntegral_nonneg
      hry₀_pos.le hrz₀_pos.le fun u hu ↦ hNonneg u ⟨hu.1, hu.2.trans (by linarith)⟩
    have hRatio : crossRayIntegral κ ryt rzt / (1 - ∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) ≤
        (ryt / rz₀) ^ a * C₃ := by
      have h1 : crossRayIntegral κ ryt rzt / (1 - ∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) ≤
          ((ryt / rz₀) ^ a * crossRayIntegral κ ry₀ rz₀) /
            (1 - ∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u) := div_le_div₀ (mul_nonneg
        (Real.rpow_nonneg (div_nonneg hryt_pos.le hrz₀_pos.le) _) hCross₁_nn)
        hCross_le (by linarith) (by linarith)
      refine h1.trans_eq ?_; rw [hC₃_eq]; ring
    have hryt_a : ryt ^ a ≤ (C₁ ^ a / rx₀ ^ (a ^ 2)) * rxt ^ (a ^ 2 + a) := by
      refine (Real.rpow_le_rpow hryt_nn hyt_a ha₀).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hC₁_pos.le (by positivity),
        ← Real.rpow_mul hrx₀_pos.le, ← Real.rpow_mul hrxt_pos.le,
        show a * a = a ^ 2 by ring, show (a + 1) * a = a ^ 2 + a by ring]
    have hRatio_a : crossRayIntegral κ ryt rzt / (1 - ∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) ≤
        (C₁ ^ a / (rx₀ ^ (a ^ 2) * rz₀ ^ a)) * rxt ^ (a ^ 2 + a) * C₃ := by
      refine hRatio.trans (mul_le_mul_of_nonneg_right ?_ hC₃_nn)
      rw [Real.div_rpow hryt_pos.le hrz₀_pos.le]
      exact (div_le_div_of_nonneg_right hryt_a (by positivity)).trans_eq (by ring)
    have hC_exp : C₁ ^ a * C₁ = C₁ ^ (a + 1) := by rw [Real.rpow_add hC₁_pos, Real.rpow_one]
    have hrx_exp : rx₀ ^ (a ^ 2) * rx₀ ^ a = rx₀ ^ (a + a ^ 2) := by
      rw [← Real.rpow_add hrx₀_pos, add_comm]
    have hrxt_exp : rxt ^ (a ^ 2 + a) * rxt ^ (2 * a + 1) = rxt ^ ((a + 1) ^ 2 + a) := by
      rw [← Real.rpow_add hrxt_pos]; congr 1; ring
    refine (hrx1_raw.trans (mul_le_mul hRatio_a hzt_a hrzt_nn (by positivity))).trans_eq ?_
    calc ((C₁ ^ a / (rx₀ ^ (a ^ 2) * rz₀ ^ a)) * rxt ^ (a ^ 2 + a) * C₃) *
          ((C₁ * C₂ / (rx₀ ^ a * ry₀ ^ a)) * rxt ^ (2 * a + 1))
        = ((C₁ ^ a * C₁) * C₂ * C₃ / ((rx₀ ^ (a ^ 2) * rx₀ ^ a) * ry₀ ^ a * rz₀ ^ a)) *
            (rxt ^ (a ^ 2 + a) * rxt ^ (2 * a + 1)) := by ring
      _ = _ := by rw [hC_exp, hrx_exp, hrxt_exp]

/-- Order-$(1 + 3a + a^2)$ convergence under the weak $\kappa$-average conditions: if in addition
$P \mapsto P^{1-a} \kappa(P)$ is non-decreasing on $(0, 4\delta]$ for some $a \in [0, 1]$, then for
every $x_0 \in B(x^*, \delta)$:
1. $0 \le C_1 < 1$ when $x_0 \ne x^*$;
2. $y_0 = x^* \lor z_0 = x^*$ yields exact convergence $x_t = x^*$ for all $t \ge 1$;
3. guarded order-$(1 + 3a + a^2)$ substep bounds and the explicit `crossRayOrderFactor` bound
   hold whenever the denominator distances are nonzero (noting `crossRayOrderFactor ≥ 1`); and
4. a genuine contracting bound $\rho(x_t) \le E^{(1 + 3a + a^2)^t - 1} \rho(x_0)$ holds with
   $0 \le E < 1$. -/
theorem theorem_5_1_order_repaired [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar x₀ : X} {δ a : ℝ} {κ κ₀ : ℝ → ℝ}
    (hδ : 0 < δ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible) (hLip₀ : IsAverageCenterLipschitz G xStar δ κ₀)
    (hLipRay : IsRayAverageLipschitz G xStar δ κ)
    (hLipCross : IsCrossRayAverageLipschitz G xStar δ κ)
    (hInt₀ : IntervalIntegrable κ₀ volume 0 (2 * δ)) (hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u)
    (hInt : IntervalIntegrable κ volume 0 (4 * δ)) (hNonneg : ∀ u ∈ Icc 0 (4 * δ), 0 ≤ κ u)
    (hPos : ∀ u ∈ Ioo 0 (4 * δ), 0 < κ u) (hMono : MonotoneOn (weakAverageFn a κ) (Ioc 0 (4 * δ)))
    (hRadius : crossRayIntegral κ δ δ + (∫ u in (0 : ℝ)..(2 * δ), κ₀ u) ≤ 1)
    (hx₀ : x₀ ∈ Metric.ball xStar δ) :
    (x₀ ≠ xStar → 0 ≤ rayRateC1 xStar κ κ₀ x₀ ∧ rayRateC1 xStar κ κ₀ x₀ < 1) ∧
      (newtonTraubY G x₀ = xStar ∨ newtonTraubZ G x₀ = xStar →
        ∀ t : ℕ, 1 ≤ t → newtonTraubIter G x₀ t = xStar) ∧
      (x₀ ≠ xStar → ∀ t : ℕ,
        radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)) ≤
          (rayRateC1 xStar κ κ₀ x₀ / radialDist xStar x₀ ^ a) *
            radialDist xStar (newtonTraubIter G x₀ t) ^ (a + 1)) ∧
      (x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → ∀ t : ℕ,
        radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)) ≤
          (rayRateC1 xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ /
            (radialDist xStar x₀ ^ a * radialDist xStar (newtonTraubY G x₀) ^ a)) *
            radialDist xStar (newtonTraubIter G x₀ t) ^ (2 * a + 1)) ∧
      (x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar → ∀ t : ℕ,
        radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
          (rayRateC1 xStar κ κ₀ x₀ ^ (a + 1) * crossRayRateC2 G xStar κ κ₀ x₀ *
              crossRayRateC3 G xStar κ κ₀ x₀ /
            (radialDist xStar x₀ ^ (a + a ^ 2) *
              radialDist xStar (newtonTraubY G x₀) ^ a *
              radialDist xStar (newtonTraubZ G x₀) ^ a)) *
            radialDist xStar (newtonTraubIter G x₀ t) ^ ((a + 1) ^ 2 + a)) ∧
      (x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar → ∀ t : ℕ,
        radialDist xStar (newtonTraubIter G x₀ t) ≤
          (crossRayOrderFactor G xStar κ κ₀ x₀) ^ ((1 + 3 * a + a ^ 2) ^ t - 1) *
            radialDist xStar x₀) ∧
      (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
        ∀ t : ℕ,
          radialDist xStar (newtonTraubIter G x₀ t) ≤
            E ^ ((1 + 3 * a + a ^ 2) ^ t - 1) * radialDist xStar x₀) := by
  obtain ⟨⟨hq₁_nn, hq₁_lt⟩, ⟨hC₂_nn, hC₂_lt⟩, ⟨hC₃_nn, hC₃_lt⟩, _, hSubs, _, _⟩ :=
    theorem_5_1_linear_repaired hδ hRoot hDiff hCont hInv hLip₀ hLipRay hLipCross
      hInt₀ hNonneg₀ hInt hNonneg hPos hRadius hx₀
  have h2δ_pos : 0 < 2 * δ := by positivity
  have h4δ_pos : 0 < 4 * δ := by positivity
  have hInt2δ : IntervalIntegrable κ volume 0 (2 * δ) := hInt.mono_set (by
    rw [uIcc_of_le h2δ_pos.le, uIcc_of_le h4δ_pos.le]; exact Icc_subset_Icc_right (by linarith))
  have hNonneg2δ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ u :=
    fun u hu ↦ hNonneg u ⟨hu.1, hu.2.trans (by linarith)⟩
  have hMono2δ : MonotoneOn (weakAverageFn a κ) (Ioc 0 (2 * δ)) :=
    hMono.mono (Ioc_subset_Ioc_right (by linarith))
  have hrx₀_lt : radialDist xStar x₀ < δ := mem_ball_iff_radialDist_lt.mp hx₀
  have hrx₀_nn : 0 ≤ radialDist xStar x₀ := radialDist_nonneg _ _
  have hIδ₀_lt_one : (∫ u in (0 : ℝ)..(2 * δ), κ₀ u) < 1 := by
    have hCrossδ_pos := crossRayIntegral_pos_of_pos_on_Ioo hδ hInt hPos; linarith [hRadius]
  have hIx₀₀_lt_one : (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) < 1 := by
    have hle := integral_le_of_le_on hInt₀ hNonneg₀
      (mul_nonneg two_pos.le hrx₀_nn) (by linarith) le_rfl
    linarith
  have hC₁_bds := rayRateC1_nonneg_and_lt_one hInt2δ hNonneg2δ hx₀ hIx₀₀_lt_one hq₁_lt
  have hFinite : newtonTraubY G x₀ = xStar ∨ newtonTraubZ G x₀ = xStar →
      ∀ t : ℕ, 1 ≤ t → newtonTraubIter G x₀ t = xStar := fun hDeg t ht ↦
    newtonTraubIter_eq_root_of_ge hRoot (by
      rw [newtonTraubIter_succ, newtonTraubIter_zero]
      exact newtonTraubStep_eq_of_newtonTraubZ_eq_root hRoot
        (hDeg.elim (newtonTraubZ_eq_of_newtonTraubY_eq_root hRoot) id)) ht
  have hy₀_le_rx₀ : radialDist xStar (newtonTraubY G x₀) ≤ radialDist xStar x₀ := by
    have h0 := (hSubs 0).2.1
    simp only [newtonTraubIter_zero] at h0
    exact h0.trans (mul_le_of_le_one_left hrx₀_nn hq₁_lt.le)
  have hy₀_lt_δ : radialDist xStar (newtonTraubY G x₀) < δ := hy₀_le_rx₀.trans_lt hrx₀_lt
  have hz₀_le : radialDist xStar (newtonTraubZ G x₀) ≤
      crossRayRateC2 G xStar κ κ₀ x₀ * radialDist xStar (newtonTraubY G x₀) := by
    simpa only [newtonTraubIter_zero, crossRayRateC2_def] using (hSubs 0).2.2.1
  have hz₀_le_ry₀ : radialDist xStar (newtonTraubZ G x₀) ≤
      radialDist xStar (newtonTraubY G x₀) :=
    hz₀_le.trans (mul_le_of_le_one_left (radialDist_nonneg _ _) hC₂_lt.le)
  have hIy₀₀_lt_one : (∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u) < 1 := by
    have hle := integral_le_of_le_on (a := 2 * radialDist xStar (newtonTraubY G x₀)) (b := 2 * δ)
      hInt₀ hNonneg₀ (mul_nonneg two_pos.le (radialDist_nonneg _ _)) (by linarith) le_rfl
    linarith
  have hCrossRatioLeOne : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ < δ → 0 ≤ r₂ → r₂ < δ →
      crossRayIntegral κ r₁ r₂ / (1 - ∫ u in (0 : ℝ)..(2 * r₁), κ₀ u) ≤ 1 :=
    fun r₁ r₂ hr₁₀ hr₁δ hr₂₀ hr₂δ ↦ by
    have hI_le := integral_le_of_le_on (a := 2 * r₁) (b := 2 * δ) hInt₀ hNonneg₀ (by positivity)
      (by linarith) le_rfl
    have hC_le := crossRayIntegral_mono hr₁₀ hr₁δ.le hr₂₀ hr₂δ.le (by linarith) hNonneg hInt
    rw [div_le_one (by linarith)]; linarith [hRadius]
  have hSubDecay : ∀ t : ℕ,
      radialDist xStar (newtonTraubIter G x₀ t) ≤ radialDist xStar x₀ ∧
      radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)) ≤
        radialDist xStar (newtonTraubY G x₀) ∧
      radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)) ≤
        radialDist xStar (newtonTraubZ G x₀) ∧
      radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)) ≤
        radialDist xStar (newtonTraubIter G x₀ t) ∧
      radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)) ≤
        radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)) ∧
      radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
        radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)) := by
    have hMonoStep : ∀ s : ℕ, radialDist xStar (newtonTraubIter G x₀ s) < δ →
        radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ s)) ≤
          radialDist xStar (newtonTraubIter G x₀ s) ∧
        radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ s)) ≤
          radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ s)) ∧
        radialDist xStar (newtonTraubIter G x₀ (s + 1)) ≤
          radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ s)) := by
      intro s hs_lt
      have hSubs_s := hSubs s; dsimp only at hSubs_s
      have hys_le := hSubs_s.2.1.trans (mul_le_of_le_one_left (radialDist_nonneg _ _) hq₁_lt.le)
      have hzs_le := hSubs_s.2.2.1.trans (mul_le_of_le_one_left (radialDist_nonneg _ _)
        (hCrossRatioLeOne _ _ (radialDist_nonneg _ _) hs_lt
          (radialDist_nonneg _ _) (hys_le.trans_lt hs_lt)))
      have hx1_le := hSubs_s.2.2.2.2.1.trans (mul_le_of_le_one_left (radialDist_nonneg _ _)
        (hCrossRatioLeOne _ _ (radialDist_nonneg _ _) (hys_le.trans_lt hs_lt)
          (radialDist_nonneg _ _) (hzs_le.trans_lt (hys_le.trans_lt hs_lt))))
      exact ⟨hys_le, hzs_le, hx1_le⟩
    intro t; induction t with
    | zero =>
      obtain ⟨hy0s, hz0s, hx1s⟩ := hMonoStep 0 (by simpa using hrx₀_lt)
      exact ⟨le_rfl, le_rfl, le_rfl, hy0s, hz0s, hx1s⟩
    | succ t ih =>
      rcases ih with ⟨_, _, hzt_le, _, _, hx1_le_zt⟩
      have hx1_le_z₀ := hx1_le_zt.trans hzt_le
      have hx1_le_x₀ := hx1_le_z₀.trans (hz₀_le_ry₀.trans hy₀_le_rx₀)
      obtain ⟨hy1s, hz1s, hx2s⟩ := hMonoStep (t + 1) (hx1_le_x₀.trans_lt hrx₀_lt)
      exact ⟨hx1_le_x₀, hy1s.trans (hx1_le_z₀.trans hz₀_le_ry₀),
        hz1s.trans (hy1s.trans hx1_le_z₀), hy1s, hz1s, hx2s⟩
  have hIxt₀_le : ∀ t : ℕ, (∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubIter G x₀ t)), κ₀ u) ≤
      ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u := fun t ↦
    integral_le_of_le_on hInt₀ hNonneg₀ (mul_nonneg two_pos.le (radialDist_nonneg _ _))
      (by linarith [(hSubDecay t).1]) (by linarith)
  have hStepY : x₀ ≠ xStar → ∀ t : ℕ,
      radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)) ≤
        (rayRateC1 xStar κ κ₀ x₀ / radialDist xStar x₀ ^ a) *
          radialDist xStar (newtonTraubIter G x₀ t) ^ (a + 1) :=
    fun hx₀_ne t ↦ cross_ray_order_step_y ha₀ hInt2δ hNonneg2δ hMono2δ
      (radialDist_pos_iff.mpr hx₀_ne) (by linarith) hIx₀₀_lt_one (hIxt₀_le t)
      (rayRateC1_def xStar κ κ₀ x₀) (radialDist_nonneg _ _) (hSubDecay t).1
      (radialDist_nonneg _ _) (hSubs t).1 (hSubDecay t).2.2.2.1
  have hStepZ : x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → ∀ t : ℕ,
      radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)) ≤
        (rayRateC1 xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ /
          (radialDist xStar x₀ ^ a * radialDist xStar (newtonTraubY G x₀) ^ a)) *
          radialDist xStar (newtonTraubIter G x₀ t) ^ (2 * a + 1) := fun hx₀_ne hy₀_ne t ↦ by
    rcases hSubDecay t with ⟨hxt_le_x₀, hyt_le_y₀, _, hyt_le_xt, hzt_le_yt, _⟩
    exact cross_ray_order_step_z ha₀ hInt hNonneg hMono (radialDist_pos_iff.mpr hx₀_ne)
      (radialDist_pos_iff.mpr hy₀_ne) hy₀_le_rx₀ hrx₀_lt hIx₀₀_lt_one (hIxt₀_le t)
      hC₁_bds.1 hC₂_nn (crossRayRateC2_def G xStar κ κ₀ x₀) (radialDist_nonneg _ _) hxt_le_x₀
      (radialDist_nonneg _ _) hyt_le_xt hyt_le_y₀ (radialDist_nonneg _ _)
      (hStepY hx₀_ne t) (hSubs t).2.2.1 hzt_le_yt
  have hy₀_raw : x₀ ≠ xStar →
      radialDist xStar (newtonTraubY G x₀) ≤ rayRateC1 xStar κ κ₀ x₀ * radialDist xStar x₀ :=
    fun hx₀_ne ↦ by
    have hraw := (hSubs 0).1; simp only [newtonTraubIter_zero] at hraw
    have hden : 1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u ≠ 0 := by linarith
    refine hraw.trans_eq ?_
    rw [rayRateC1_def]; field_simp [(radialDist_pos_iff.mpr hx₀_ne).ne', hden]
  have hStepX : x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar → ∀ t : ℕ,
      radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
        (rayRateC1 xStar κ κ₀ x₀ ^ (a + 1) * crossRayRateC2 G xStar κ κ₀ x₀ *
            crossRayRateC3 G xStar κ κ₀ x₀ /
          (radialDist xStar x₀ ^ (a + a ^ 2) * radialDist xStar (newtonTraubY G x₀) ^ a *
            radialDist xStar (newtonTraubZ G x₀) ^ a)) *
          radialDist xStar (newtonTraubIter G x₀ t) ^ ((a + 1) ^ 2 + a) :=
    fun hx₀_ne hy₀_ne hz₀_ne t ↦ by
    have hrx₀_pos : 0 < radialDist xStar x₀ := radialDist_pos_iff.mpr hx₀_ne
    have hry₀_pos : 0 < radialDist xStar (newtonTraubY G x₀) := radialDist_pos_iff.mpr hy₀_ne
    have hC₁_pos : 0 < rayRateC1 xStar κ κ₀ x₀ := by
      by_contra hle
      have h0 : rayRateC1 xStar κ κ₀ x₀ = 0 := le_antisymm (not_lt.mp hle) hC₁_bds.1
      have := hy₀_raw hx₀_ne; rw [h0, zero_mul] at this; linarith
    rcases hSubDecay t with ⟨_, hyt_le_y₀, hzt_le_z₀, _, hzt_le_yt, hx1_le_zt⟩
    have hIyt₀_le := integral_le_of_le_on
      (a := 2 * radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)))
      (b := 2 * radialDist xStar (newtonTraubY G x₀)) hInt₀ hNonneg₀
      (mul_nonneg two_pos.le (radialDist_nonneg _ _)) (by linarith) (by linarith)
    exact cross_ray_order_step_x ha₀ hInt hNonneg hMono hrx₀_pos hry₀_pos
      (radialDist_pos_iff.mpr hz₀_ne) hz₀_le_ry₀ hy₀_lt_δ hIy₀₀_lt_one hIyt₀_le hC₁_pos hC₂_nn
      hC₃_nn (crossRayRateC3_def G xStar κ κ₀ x₀) (radialDist_nonneg _ _)
      (radialDist_nonneg _ _) hyt_le_y₀ (radialDist_nonneg _ _) hzt_le_yt
      hzt_le_z₀ (radialDist_nonneg _ _) (hStepY hx₀_ne t) (hStepZ hx₀_ne hy₀_ne t)
      (hSubs t).2.2.2.2.1 hx1_le_zt
  have hFactor : x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar → ∀ t : ℕ,
      radialDist xStar (newtonTraubIter G x₀ t) ≤
        (crossRayOrderFactor G xStar κ κ₀ x₀) ^ ((1 + 3 * a + a ^ 2) ^ t - 1) *
          radialDist xStar x₀ := fun hx₀_ne hy₀_ne hz₀_ne ↦ by
    have hMaster := master_order_recurrence
      (rx := fun t ↦ radialDist xStar (newtonTraubIter G x₀ t))
      (ry := fun t ↦ radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)))
      (rz := fun t ↦ radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)))
      ha₀ ha₁ hC₁_bds.1 hC₁_bds.2.2.le hC₂_nn hC₂_lt.le hC₃_nn hC₃_lt.le
      (fun _ ↦ radialDist_nonneg _ _) (radialDist_pos_iff.mpr hy₀_ne)
      (radialDist_pos_iff.mpr hz₀_ne) (by simpa only [newtonTraubIter_zero] using hy₀_raw hx₀_ne)
      (by simpa only [newtonTraubIter_zero] using hz₀_le)
      (by simpa only [newtonTraubIter_zero] using hStepX hx₀_ne hy₀_ne hz₀_ne)
    intro t; simpa only [crossRayOrderFactor_def, newtonTraubIter_zero] using hMaster t
  have hContract : ∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧ ∀ t : ℕ,
      radialDist xStar (newtonTraubIter G x₀ t) ≤
        E ^ ((1 + 3 * a + a ^ 2) ^ t - 1) * radialDist xStar x₀ := by
    by_cases hx₀_eq : x₀ = xStar
    · refine ⟨1 / 2, by norm_num, by norm_num, fun t ↦ ?_⟩
      rw [hx₀_eq, newtonTraubIter_of_root hRoot, radialDist_self, mul_zero]
    · have hrx₀_pos : 0 < radialDist xStar x₀ := radialDist_pos_iff.mpr hx₀_eq
      set rx₀ := radialDist xStar x₀; set C₁ := rayRateC1 xStar κ κ₀ x₀
      set D := crossRayIntegral κ rx₀ rx₀ / (1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u)
      have hCross_pos : 0 < crossRayIntegral κ rx₀ rx₀ := crossRayIntegral_pos_of_pos_on_Ioo
        hrx₀_pos (hInt.mono_set (by
          rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 4 * rx₀), uIcc_of_le h4δ_pos.le]
          exact Icc_subset_Icc_right (by linarith)))
        fun u hu ↦ hPos u ⟨hu.1, hu.2.trans_le (by linarith)⟩
      have hCross_lt := crossRayIntegral_lt_of_pos_on_Ioo hδ
        hrx₀_pos.le hrx₀_lt hrx₀_pos.le hrx₀_lt hInt hPos
      have hI₀_le := integral_le_of_le_on (a := 2 * rx₀) (b := 2 * δ) hInt₀ hNonneg₀ (by positivity)
        (by linarith) le_rfl
      have hD_pos : 0 < D := div_pos hCross_pos (by linarith)
      have hD_lt : D < 1 := (div_lt_one (by linarith)).mpr (by linarith [hRadius])
      set E := max C₁ D; have hE_pos : 0 < E := hD_pos.trans_le (le_max_right _ _)
      refine ⟨E, hE_pos.le, max_lt hC₁_bds.2.2 hD_lt, order_contracting_of_step ha₀ hE_pos hrx₀_pos
        (fun _ ↦ radialDist_nonneg _ _) (fun t ↦ ?_)⟩
      simp only [newtonTraubIter_zero]
      set rxt := radialDist xStar (newtonTraubIter G x₀ t)
      set ryt := radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t))
      set rzt := radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t))
      set rx1 := radialDist xStar (newtonTraubIter G x₀ (t + 1))
      rcases hSubDecay t with ⟨hrxt_le_rx₀, _, _, hryt_le_rxt, hrzt_le_ryt, hrx1_le_rzt⟩
      by_cases hrzt_zero : rzt = 0
      · have hrx1_zero : rx1 = 0 :=
          le_antisymm (hrx1_le_rzt.trans_eq hrzt_zero) (radialDist_nonneg _ _)
        rw [hrx1_zero]
        exact mul_nonneg
          (div_nonneg (Real.rpow_nonneg hE_pos.le _) (Real.rpow_nonneg hrx₀_pos.le _))
          (Real.rpow_nonneg (radialDist_nonneg _ _) _)
      have hrzt_pos : 0 < rzt := lt_of_le_of_ne (radialDist_nonneg _ _) (Ne.symm hrzt_zero)
      have hryt_pos : 0 < ryt := hrzt_pos.trans_le hrzt_le_ryt
      have hrxt_pos : 0 < rxt := hryt_pos.trans_le hryt_le_rxt
      have hyt_E : ryt ≤ (E / rx₀ ^ a) * rxt ^ (a + 1) := (hStepY hx₀_eq t).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
          (by positivity))
      have hrzt_a : rzt ≤ (E ^ 2 / rx₀ ^ (2 * a)) * rxt ^ (2 * a + 1) := by
        have hCr := crossRayIntegral_le_rpow_mul ha₀ hInt hNonneg hMono hrxt_pos.le hrxt_le_rx₀
          hryt_pos.le (hryt_le_rxt.trans hrxt_le_rx₀) hryt_le_rxt hrx₀_pos le_rfl (by linarith)
        have hRat : crossRayIntegral κ rxt ryt / (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) ≤
            (rxt / rx₀) ^ a * E := by
          have h1 : crossRayIntegral κ rxt ryt / (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) ≤
              ((rxt / rx₀) ^ a * crossRayIntegral κ rx₀ rx₀) /
                (1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) :=
            div_le_div₀ (by positivity) hCr (by linarith) (by linarith [hIxt₀_le t])
          exact (h1.trans_eq (by rw [show D = _ from rfl]; ring)).trans
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
        refine ((hSubs t).2.2.1.trans
          (mul_le_mul hRat hyt_E hryt_pos.le (by positivity))).trans_eq ?_
        rw [Real.div_rpow hrxt_pos.le hrx₀_pos.le,
          show rx₀ ^ (2 * a) = rx₀ ^ a * rx₀ ^ a by
            rw [show (2 : ℝ) * a = a + a by ring, Real.rpow_add hrx₀_pos],
          show rxt ^ (2 * a + 1) = rxt ^ a * rxt ^ (a + 1) by
            rw [show (2 : ℝ) * a + 1 = a + (a + 1) by ring, Real.rpow_add hrxt_pos]]; ring
      have hryt_a : (ryt / rx₀) ^ a ≤ (E ^ a / rx₀ ^ (a + a ^ 2)) * rxt ^ (a ^ 2 + a) := by
        refine (Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right hyt_E hrx₀_pos.le) ha₀).trans_eq ?_
        rw [Real.div_rpow (by positivity) hrx₀_pos.le,
          Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hE_pos.le (by positivity),
          ← Real.rpow_mul hrx₀_pos.le, ← Real.rpow_mul hrxt_pos.le,
          show a * a = a ^ 2 by ring, show (a + 1) * a = a ^ 2 + a by ring,
          Real.rpow_add hrx₀_pos]; ring
      have hRatX : crossRayIntegral κ ryt rzt / (1 - ∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) ≤
          (ryt / rx₀) ^ a * E := by
        have hryt_le_rx₀ := hryt_le_rxt.trans hrxt_le_rx₀
        have hCr := crossRayIntegral_le_rpow_mul ha₀ hInt hNonneg hMono hryt_pos.le hryt_le_rx₀
          hrzt_pos.le (hrzt_le_ryt.trans hryt_le_rx₀) hrzt_le_ryt hrx₀_pos le_rfl (by linarith)
        have hIyt₀_le := integral_le_of_le_on (a := 2 * ryt) (b := 2 * rx₀) hInt₀ hNonneg₀
          (mul_nonneg two_pos.le hryt_pos.le) (by linarith) (by linarith)
        have h1 : crossRayIntegral κ ryt rzt / (1 - ∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) ≤
            ((ryt / rx₀) ^ a * crossRayIntegral κ rx₀ rx₀) /
              (1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) :=
          div_le_div₀ (by positivity) hCr (by linarith) (by linarith)
        exact (h1.trans_eq (by rw [show D = _ from rfl]; ring)).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      have hE_exp : E ^ (a + 3) ≤ E ^ (3 * a + a ^ 2) :=
        Real.rpow_le_rpow_of_exponent_ge hE_pos (max_lt hC₁_bds.2.2 hD_lt).le (by nlinarith)
      have hStep := (hSubs t).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right
        (hRatX.trans (mul_le_mul_of_nonneg_right hryt_a hE_pos.le)) hrzt_pos.le)
      refine (hStep.trans (mul_le_mul_of_nonneg_left hrzt_a (by positivity))).trans ?_
      rw [show rx₀ ^ (3 * a + a ^ 2) = rx₀ ^ (a + a ^ 2) * rx₀ ^ (2 * a) by
            rw [← Real.rpow_add hrx₀_pos]; congr 1; ring,
          show rxt ^ (1 + 3 * a + a ^ 2) = rxt ^ (a ^ 2 + a) * rxt ^ (2 * a + 1) by
            rw [← Real.rpow_add hrxt_pos]; congr 1; ring]
      have hE_id : E ^ a * E * E ^ 2 = E ^ (a + 3) := by
        rw [show a + 3 = a + (1 + 2) by ring, Real.rpow_add hE_pos, Real.rpow_add hE_pos,
          Real.rpow_one, show (E ^ (2 : ℝ)) = E ^ (2 : ℕ) by norm_cast]; ring
      calc ((E ^ a / rx₀ ^ (a + a ^ 2)) * rxt ^ (a ^ 2 + a) * E) *
            ((E ^ 2 / rx₀ ^ (2 * a)) * rxt ^ (2 * a + 1))
          = ((E ^ a * E * E ^ 2) / (rx₀ ^ (a + a ^ 2) * rx₀ ^ (2 * a))) *
              (rxt ^ (a ^ 2 + a) * rxt ^ (2 * a + 1)) := by ring
        _ = (E ^ (a + 3) / (rx₀ ^ (a + a ^ 2) * rx₀ ^ (2 * a))) *
              (rxt ^ (a ^ 2 + a) * rxt ^ (2 * a + 1)) := by rw [hE_id]
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hE_exp (by positivity)) (by positivity)
  exact ⟨fun _ ↦ ⟨hC₁_bds.1, hC₁_bds.2.2⟩, hFinite, hStepY, hStepZ, hStepX, hFactor, hContract⟩

/-! ### Repaired Monotone $\kappa$-Average Fifth-Order Convergence -/

/-- Fifth-order local convergence of the three-step Newton–Traub method under monotone
$\kappa_0$-average and monotone single-ray / cross-ray $\kappa$-average conditions on
$B(x^*, \delta)$ with
$\mathrm{crossRayIntegral}(\kappa, \delta, \delta) + \int_0^{2\delta} \kappa_0(u)\,du \le 1$:
for every $x_0 \in B(x^*, \delta)$, $x_t$ remains in $B(x^*, \delta)$ and converges to $x^*$,
$y_0 = x^* \lor z_0 = x^*$ gives exact one-step convergence, guarded fifth-order substep and
explicit order-factor bounds (`crossRayOrderFactor` and `theorem3OrderFactor`, both $\ge 1$ when
$y_0, z_0 \ne x^*$) hold, and a genuine contracting bound $\rho(x_t) \le E^{5^t - 1} \rho(x_0)$
holds with $0 \le E < 1$. -/
theorem theorem_3_1_repaired [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar x₀ : X} {δ : ℝ} {κ κ₀ : ℝ → ℝ}
    (hδ : 0 < δ) (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible) (hLip₀ : IsAverageCenterLipschitz G xStar δ κ₀)
    (hLipRay : IsRayAverageLipschitz G xStar δ κ)
    (hLipCross : IsCrossRayAverageLipschitz G xStar δ κ)
    (hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u) (hMono₀ : MonotoneOn κ₀ (Ioc 0 (2 * δ)))
    (hNonneg : ∀ u ∈ Icc 0 (4 * δ), 0 ≤ κ u) (hPos : ∀ u ∈ Ioo 0 (4 * δ), 0 < κ u)
    (hMono : MonotoneOn κ (Ioc 0 (4 * δ)))
    (hRadius : crossRayIntegral κ δ δ + (∫ u in (0 : ℝ)..(2 * δ), κ₀ u) ≤ 1)
    (hx₀ : x₀ ∈ Metric.ball xStar δ) :
    (x₀ ≠ xStar → 0 ≤ rayRateC1 xStar κ κ₀ x₀ ∧ rayRateC1 xStar κ κ₀ x₀ < 1) ∧
      (0 ≤ crossRayRateC2 G xStar κ κ₀ x₀ ∧ crossRayRateC2 G xStar κ κ₀ x₀ < 1) ∧
      (0 ≤ crossRayRateC3 G xStar κ κ₀ x₀ ∧ crossRayRateC3 G xStar κ κ₀ x₀ < 1) ∧
      (∀ t : ℕ, newtonTraubIter G x₀ t ∈ Metric.ball xStar δ) ∧
      (newtonTraubY G x₀ = xStar ∨ newtonTraubZ G x₀ = xStar →
        ∀ t : ℕ, 1 ≤ t → newtonTraubIter G x₀ t = xStar) ∧
      (x₀ ≠ xStar → ∀ t : ℕ,
        radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)) ≤
          (rayRateC1 xStar κ κ₀ x₀ / radialDist xStar x₀) *
            (radialDist xStar (newtonTraubIter G x₀ t)) ^ 2) ∧
      (x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → ∀ t : ℕ,
        radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)) ≤
          (rayRateC1 xStar κ κ₀ x₀ * crossRayRateC2 G xStar κ κ₀ x₀ /
            (radialDist xStar x₀ * radialDist xStar (newtonTraubY G x₀))) *
            (radialDist xStar (newtonTraubIter G x₀ t)) ^ 3) ∧
      (x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar → ∀ t : ℕ,
        radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
          ((rayRateC1 xStar κ κ₀ x₀) ^ 2 * crossRayRateC2 G xStar κ κ₀ x₀ *
              crossRayRateC3 G xStar κ κ₀ x₀ /
            ((radialDist xStar x₀) ^ 2 * radialDist xStar (newtonTraubY G x₀) *
              radialDist xStar (newtonTraubZ G x₀))) *
            (radialDist xStar (newtonTraubIter G x₀ t)) ^ 5) ∧
      (x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar → ∀ t : ℕ,
        radialDist xStar (newtonTraubIter G x₀ t) ≤
          (crossRayOrderFactor G xStar κ κ₀ x₀) ^ ((5 : ℝ) ^ t - 1) *
            radialDist xStar x₀) ∧
      (x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar → ∀ t : ℕ,
        radialDist xStar (newtonTraubIter G x₀ t) ≤
          (theorem3OrderFactor G xStar κ κ₀ x₀) ^ ((5 : ℝ) ^ t - 1) *
            radialDist xStar x₀) ∧
      (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
        ∀ t : ℕ,
          radialDist xStar (newtonTraubIter G x₀ t) ≤
            E ^ ((5 : ℝ) ^ t - 1) * radialDist xStar x₀) ∧
      Tendsto (newtonTraubIter G x₀) atTop (nhds xStar) := by
  have hInt₀ := intervalIntegrable_of_monotoneOn_Ioc (by positivity : 0 ≤ 2 * δ) hNonneg₀ hMono₀
  have hInt := intervalIntegrable_of_monotoneOn_Ioc (by positivity : 0 ≤ 4 * δ) hNonneg hMono
  have hMonoWeak : MonotoneOn (weakAverageFn 1 κ) (Ioc 0 (4 * δ)) := fun u hu v hv huv ↦ by
    rw [weakAverageFn_def, weakAverageFn_def]; simpa using hMono hu hv huv
  obtain ⟨_, hC₂_bds, hC₃_bds, hMem, _, _, hTendsto⟩ :=
    theorem_5_1_linear_repaired hδ hRoot hDiff hCont hInv hLip₀ hLipRay hLipCross
      hInt₀ hNonneg₀ hInt hNonneg hPos hRadius hx₀
  obtain ⟨hC₁_bds, hFinite, hStepY, hStepZ, hStepX, hOrd1, hContract1⟩ :=
    theorem_5_1_order_repaired hδ zero_le_one le_rfl hRoot hDiff hCont hInv hLip₀ hLipRay
      hLipCross hInt₀ hNonneg₀ hInt hNonneg hPos hMonoWeak hRadius hx₀
  have h5 : (1 : ℝ) + 3 * 1 + 1 ^ 2 = 5 := by norm_num
  have hOrdCross : x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar → ∀ t : ℕ,
      radialDist xStar (newtonTraubIter G x₀ t) ≤
        (crossRayOrderFactor G xStar κ κ₀ x₀) ^ ((5 : ℝ) ^ t - 1) * radialDist xStar x₀ :=
    fun hx hy hz t ↦ by simpa only [h5] using hOrd1 hx hy hz t
  have hOrdUnsq : x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar → ∀ t : ℕ,
      radialDist xStar (newtonTraubIter G x₀ t) ≤
        (theorem3OrderFactor G xStar κ κ₀ x₀) ^ ((5 : ℝ) ^ t - 1) * radialDist xStar x₀ :=
    fun hx hy hz t ↦ by
    have h1 := (hC₁_bds hx).1; have h2 := hC₂_bds.1
    have hrx₀ := radialDist_nonneg xStar x₀
    have hry₀ := radialDist_nonneg xStar (newtonTraubY G x₀)
    have hrz₀ := radialDist_nonneg xStar (newtonTraubZ G x₀)
    have hTh3_nn : 0 ≤ theorem3OrderFactor G xStar κ κ₀ x₀ := by
      rw [theorem3OrderFactor_def]; positivity
    have hCross_nn : 0 ≤ crossRayOrderFactor G xStar κ κ₀ x₀ := by
      rw [crossRayOrderFactor_def]; positivity
    have hCross_le_Th3 : crossRayOrderFactor G xStar κ κ₀ x₀ ≤
        theorem3OrderFactor G xStar κ κ₀ x₀ := by
      rw [show crossRayOrderFactor G xStar κ κ₀ x₀ =
        rayRateC1 xStar κ κ₀ x₀ * theorem3OrderFactor G xStar κ κ₀ x₀ by
        rw [crossRayOrderFactor_def, theorem3OrderFactor_def]; ring]
      exact mul_le_of_le_one_left hTh3_nn (hC₁_bds hx).2.le
    exact (hOrdCross hx hy hz t).trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hCross_nn
      hCross_le_Th3 (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5))))
      (radialDist_nonneg _ _))
  have hContract : ∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧ ∀ t : ℕ,
      radialDist xStar (newtonTraubIter G x₀ t) ≤ E ^ ((5 : ℝ) ^ t - 1) * radialDist xStar x₀ := by
    rcases hContract1 with ⟨E, hE₀, hE₁, hEt⟩
    exact ⟨E, hE₀, hE₁, fun t ↦ by simpa only [h5] using hEt t⟩
  refine ⟨hC₁_bds, hC₂_bds, hC₃_bds, hMem, hFinite,
    fun hx t ↦ by
      simpa only [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_one,
        pow_one] using hStepY hx t,
    fun hx hy t ↦ by
      simpa only [show 2 * (1 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_one,
        pow_one] using hStepZ hx hy t,
    fun hx hy hz t ↦ by
      have hst := hStepX hx hy hz t
      rw [show ((1 : ℝ) + 1) ^ 2 + 1 = (5 : ℕ) by norm_num] at hst
      simpa only [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num,
        show (1 : ℝ) + 1 ^ 2 = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_one,
        pow_one] using hst,
    hOrdCross, hOrdUnsq, hContract, hTendsto⟩

/-! ### Exact One-Step Consequence of the Literal Cross-Point Hypothesis -/

/-- Under the literal cross-point condition `IsLiteralAverageRadiusLipschitz`, the normalized
derivative increment vanishes on $B(x^*, \delta)$ and every starting point $x_0 \in B(x^*, \delta)$
reaches the root in the very first substep ($y_0 = z_0 = x_{t+1} = x^*$). -/
theorem literal_eq_2_3_exact_one_step [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar x₀ : X} {δ : ℝ} {κ : ℝ → ℝ}
    (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLipLit : IsLiteralAverageRadiusLipschitz G xStar δ κ)
    (hx₀ : x₀ ∈ Metric.ball xStar δ) :
    newtonTraubY G x₀ = xStar ∧
      newtonTraubZ G x₀ = xStar ∧
      (∀ t : ℕ, newtonTraubIter G x₀ (t + 1) = xStar) ∧
      Tendsto (newtonTraubIter G x₀) atTop (nhds xStar) := by
  have hδ : 0 < δ := (radialDist_nonneg xStar x₀).trans_lt (mem_ball_iff_radialDist_lt.mp hx₀)
  have hxStar_mem : xStar ∈ Metric.ball xStar δ := Metric.mem_ball_self hδ
  have hZero : ∀ u ∈ Metric.ball xStar δ, ∀ v ∈ Metric.ball xStar δ,
      ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G u - fderiv ℝ G v)‖ = 0 := fun u hu v hv ↦ by
    have h1 := (isLiteralAverageRadiusLipschitz_iff.mp hLipLit) u hu v hv 1 ⟨zero_le_one, le_rfl⟩
    rw [rayPoint_one, one_mul, intervalIntegral.integral_same] at h1
    exact le_antisymm h1 (norm_nonneg _)
  have hBanach := isInvertible_and_norm_inverse_comp_le hInv
    (hZero x₀ hx₀ xStar hxStar_mem).le zero_lt_one
  have hMaster := norm_sub_inverse_apply_sub_root_le hRoot hDiff hCont hInv hx₀ hBanach.1
  rw [← newtonTraubY_eq_sub] at hMaster
  have hIntZero : (∫ τ in (0 : ℝ)..1, ‖(fderiv ℝ G xStar).inverse.comp
      (fderiv ℝ G x₀ - fderiv ℝ G (rayPoint xStar x₀ τ))‖ * radialDist xStar x₀) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at hτ
    exact mul_eq_zero_of_left
      (hZero x₀ hx₀ (rayPoint xStar x₀ τ) (rayPoint_mem_ball hx₀ hτ.1 hτ.2)) _
  rw [hIntZero, mul_zero] at hMaster
  have hy₀ : newtonTraubY G x₀ = xStar :=
    radialDist_eq_zero_iff.mp (le_antisymm hMaster (radialDist_nonneg _ _))
  have hz₀ := newtonTraubZ_eq_of_newtonTraubY_eq_root hRoot hy₀
  have hIter : ∀ t : ℕ, newtonTraubIter G x₀ (t + 1) = xStar := fun t ↦
    newtonTraubIter_eq_root_of_ge hRoot (by
      rw [newtonTraubIter_succ, newtonTraubIter_zero]
      exact newtonTraubStep_eq_of_newtonTraubZ_eq_root hRoot hz₀) (Nat.succ_pos t)
  refine ⟨hy₀, hz₀, hIter, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [hIter] using tendsto_const_nhds

end RayWeakAverage

end Papers.arxiv_2203_00240
