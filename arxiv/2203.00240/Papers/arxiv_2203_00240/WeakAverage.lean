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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Center Weak $\kappa_0$-Average Convergence and Master Recurrence

This module formalizes Section 5's center $\kappa_0$-average local convergence theorem from
`arXiv:2203.00240v1` under standard Lean axioms, together with the
shared order-$(1 + 3a + a^2)$ master recurrence and weak-average ratio lemmas used across
Sections 3 and 5. Strict positivity of $\kappa_0$ on $(0, 2\delta)$
models the "positive integrable" hypothesis so $\int_0^r \kappa_0(u)\,du$ is strictly increasing
on $[0, 2\delta]$.

## Main declarations

* `Papers.arxiv_2203_00240.master_order_recurrence`: shared order-$(1 + 3a + a^2)$ recurrence
  used for both center-average and cross-ray weak-average convergence.
* `Papers.arxiv_2203_00240.centerRateQ1`, `Papers.arxiv_2203_00240.centerRateQ2`,
  `Papers.arxiv_2203_00240.centerRateQ3`, `Papers.arxiv_2203_00240.centerOrderFactor`:
  contraction ratios and order factor $F$ for center
  weak $\kappa_0$-average convergence.
* `Papers.arxiv_2203_00240.theorem_5_2_linear`,
  `Papers.arxiv_2203_00240.theorem_5_2_order`: linear geometric and order $(1 + 3a + a^2)$
  convergence under the center $\kappa_0$-average condition alone.

## Source correspondence

* Center $\kappa_0$-average local convergence (Theorem 5.2, Eqs. (5.23)–(5.27))
  $\leftrightarrow$ `theorem_5_2_linear`, `theorem_5_2_order`.

## Formalization Notes

* **Vacuity of the explicit factor $F$ when $y_0, z_0 \ne x^*$**: Whenever $y_0 \ne x^*$ and
  $z_0 \ne x^*$, the bounds $\rho(y_0) \le q_1 \rho(x_0)$ and $\rho(z_0) \le q_2 \rho(y_0) \le
  q_1 q_2 \rho(x_0)$ force $F = q_1^2 q_2 \frac{\rho(x_0)^2}{\rho(y_0)\rho(z_0)} \ge 1$.
  `theorem_5_2_order` guards the $F$-bound by $x_0 \ne x^*$, $y_0 \ne x^*$, and $z_0 \ne x^*$
  (paired with exact finite-step convergence when $y_0 = x^*$ or $z_0 = x^*$) and additionally
  establishes a genuine contracting order-$(1 + 3a + a^2)$ bound with $0 \le E < 1$ avoiding
  $\rho(y_0), \rho(z_0)$ denominators.
-/

public section

open MeasureTheory Set Filter

namespace Papers.arxiv_2203_00240

/-! ### Master Order-$(1 + 3a + a^2)$ Recurrence & Integral Helpers -/

section Helpers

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

/-- Master $(1 + 3a + a^2)$-order recurrence inequality for positive sequences $(r_x, r_y, r_z)$
satisfying $r_y(0) \le q_1 r_x(0)$, $r_z(0) \le q_2 r_y(0)$, and the single-step bound
$r_x(t+1) \le \frac{q_1^{a+1} q_2 q_3}{r_x(0)^{a+a^2} r_y(0)^a r_z(0)^a} r_x(t)^{(a+1)^2+a}$. -/
lemma master_order_recurrence {a q₁ q₂ q₃ : ℝ} {rx ry rz : ℕ → ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hq₁₀ : 0 ≤ q₁) (hq₁₁ : q₁ ≤ 1)
    (hq₂₀ : 0 ≤ q₂) (hq₂₁ : q₂ ≤ 1)
    (hq₃₀ : 0 ≤ q₃) (hq₃₁ : q₃ ≤ 1)
    (hrx_nn : ∀ t, 0 ≤ rx t)
    (hry_pos : 0 < ry 0) (hrz_pos : 0 < rz 0)
    (hry₀_le : ry 0 ≤ q₁ * rx 0) (hrz₀_le : rz 0 ≤ q₂ * ry 0)
    (hStepX : ∀ t, rx (t + 1) ≤
      (q₁ ^ (a + 1) * q₂ * q₃ / ((rx 0) ^ (a + a ^ 2) * (ry 0) ^ a * (rz 0) ^ a)) *
        (rx t) ^ ((a + 1) ^ 2 + a)) :
    ∀ t : ℕ, rx t ≤
      (q₁ ^ 2 * q₂ * (rx 0) ^ 2 / (ry 0 * rz 0)) ^ ((1 + 3 * a + a ^ 2) ^ t - 1) * rx 0 := by
  have hrx₀_pos : 0 < rx 0 := by
    by_contra hle
    have h0 : rx 0 = 0 := le_antisymm (not_lt.mp hle) (hrx_nn 0)
    rw [h0, mul_zero] at hry₀_le
    linarith
  have hq₁_pos : 0 < q₁ := by
    by_contra hle
    have h0 : q₁ = 0 := le_antisymm (not_lt.mp hle) hq₁₀
    rw [h0, zero_mul] at hry₀_le
    linarith
  have hq₂_pos : 0 < q₂ := by
    by_contra hle
    have h0 : q₂ = 0 := le_antisymm (not_lt.mp hle) hq₂₀
    rw [h0, zero_mul] at hrz₀_le
    linarith
  let F : ℝ := q₁ ^ 2 * q₂ * (rx 0) ^ 2 / (ry 0 * rz 0)
  have hprod_le : ry 0 * rz 0 ≤ q₁ ^ 2 * q₂ * (rx 0) ^ 2 := by
    have h1 : rz 0 ≤ q₁ * q₂ * rx 0 := by
      calc
        rz 0 ≤ q₂ * ry 0 := hrz₀_le
        _ ≤ q₂ * (q₁ * rx 0) := mul_le_mul_of_nonneg_left hry₀_le hq₂₀
        _ = q₁ * q₂ * rx 0 := by ring
    calc
      ry 0 * rz 0 ≤ (q₁ * rx 0) * (q₁ * q₂ * rx 0) :=
        mul_le_mul hry₀_le h1 hrz_pos.le (mul_nonneg hq₁₀ hrx₀_pos.le)
      _ = q₁ ^ 2 * q₂ * (rx 0) ^ 2 := by ring
  have hF_ge_one : 1 ≤ F := (one_le_div (mul_pos hry_pos hrz_pos)).mpr hprod_le
  have hF_pos : 0 < F := lt_of_lt_of_le zero_lt_one hF_ge_one
  let K : ℝ := q₁ ^ (a + 1) * q₂ * q₃ / ((rx 0) ^ (a + a ^ 2) * (ry 0) ^ a * (rz 0) ^ a)
  have hK_nonneg : 0 ≤ K := by positivity
  let p : ℝ := 1 + 3 * a + a ^ 2
  have hp_ge_one : 1 ≤ p := by dsimp only [p]; nlinarith
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp_ge_one
  have hp_exp : (a + 1) ^ 2 + a = p := by dsimp only [p]; ring
  have hBase_bound : K * (rx 0) ^ (3 * a + a ^ 2) ≤ F ^ (3 * a + a ^ 2) := by
    have hK_eq : K * (rx 0) ^ (3 * a + a ^ 2) =
        q₁ ^ (a + 1) * q₂ * q₃ * (rx 0) ^ (2 * a) / (ry 0 * rz 0) ^ a := by
      have hsplit : (rx 0) ^ (3 * a + a ^ 2) = (rx 0) ^ (a + a ^ 2) * (rx 0) ^ (2 * a) := by
        rw [← Real.rpow_add hrx₀_pos]
        congr 1; ring
      have hrprod : (ry 0) ^ a * (rz 0) ^ a = (ry 0 * rz 0) ^ a :=
        (Real.mul_rpow hry_pos.le hrz_pos.le).symm
      dsimp only [K]
      rw [hsplit, mul_assoc ((rx 0) ^ (a + a ^ 2)) ((ry 0) ^ a) ((rz 0) ^ a), hrprod]
      have hden_ne : (rx 0) ^ (a + a ^ 2) ≠ 0 := (Real.rpow_pos_of_pos hrx₀_pos _).ne'
      have hyz_ne : (ry 0 * rz 0) ^ a ≠ 0 :=
        (Real.rpow_pos_of_pos (mul_pos hry_pos hrz_pos) _).ne'
      field_simp [hden_ne, hyz_ne]
    have hFa_eq : F ^ a = q₁ ^ (2 * a) * q₂ ^ a * (rx 0) ^ (2 * a) / (ry 0 * rz 0) ^ a := by
      dsimp only [F]
      rw [Real.div_rpow (by positivity) (mul_pos hry_pos hrz_pos).le,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hq₂₀,
        ← Real.rpow_natCast q₁ 2, ← Real.rpow_mul hq₁₀,
        ← Real.rpow_natCast (rx 0) 2, ← Real.rpow_mul hrx₀_pos.le]
      norm_cast
    have hq₁_le : q₁ ^ (a + 1) ≤ q₁ ^ (2 * a) :=
      Real.rpow_le_rpow_of_exponent_ge hq₁_pos hq₁₁ (by linarith)
    have hq₂_le : q₂ ≤ q₂ ^ a := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq₂_pos hq₂₁ ha₁
    have hnum_le : q₁ ^ (a + 1) * q₂ * q₃ * (rx 0) ^ (2 * a) ≤
        q₁ ^ (2 * a) * q₂ ^ a * (rx 0) ^ (2 * a) := by
      have h12 : q₁ ^ (a + 1) * q₂ ≤ q₁ ^ (2 * a) * q₂ ^ a :=
        mul_le_mul hq₁_le hq₂_le hq₂₀ (by positivity)
      have h123 : q₁ ^ (a + 1) * q₂ * q₃ ≤ q₁ ^ (2 * a) * q₂ ^ a * 1 :=
        mul_le_mul h12 hq₃₁ hq₃₀ (by positivity)
      rw [mul_one] at h123
      exact mul_le_mul_of_nonneg_right h123 (by positivity)
    have hKa_le : K * (rx 0) ^ (3 * a + a ^ 2) ≤ F ^ a := by
      rw [hK_eq, hFa_eq]
      exact div_le_div_of_nonneg_right hnum_le (by positivity)
    have hFa_le : F ^ a ≤ F ^ (3 * a + a ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le hF_ge_one (by nlinarith)
    exact hKa_le.trans hFa_le
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hPow_le : (rx t) ^ p ≤ (F ^ (p ^ t - 1) * rx 0) ^ p :=
      Real.rpow_le_rpow (hrx_nn t) ih hp_pos.le
    have hPow_eq : (F ^ (p ^ t - 1) * rx 0) ^ p =
        F ^ (p ^ (t + 1) - p) * ((rx 0) ^ (3 * a + a ^ 2) * rx 0) := by
      rw [Real.mul_rpow (by positivity) hrx₀_pos.le, ← Real.rpow_mul hF_pos.le]
      have h1 : (p ^ t - 1) * p = p ^ (t + 1) - p := by rw [pow_succ]; ring
      have h2 : (rx 0) ^ p = (rx 0) ^ (3 * a + a ^ 2) * rx 0 := by
        have hp_split : p = 3 * a + a ^ 2 + 1 := by dsimp only [p]; ring
        rw [hp_split, Real.rpow_add hrx₀_pos, Real.rpow_one]
      rw [h1, h2]
    have hF_merge : F ^ (p ^ (t + 1) - p) * F ^ (3 * a + a ^ 2) = F ^ (p ^ (t + 1) - 1) := by
      rw [← Real.rpow_add hF_pos]
      congr 1
      dsimp only [p]
      ring
    calc
      rx (t + 1) ≤ K * (rx t) ^ p := by simpa only [K, hp_exp] using hStepX t
      _ ≤ K * (F ^ (p ^ t - 1) * rx 0) ^ p := mul_le_mul_of_nonneg_left hPow_le hK_nonneg
      _ = F ^ (p ^ (t + 1) - p) * (K * (rx 0) ^ (3 * a + a ^ 2)) * rx 0 := by
        rw [hPow_eq]; ring
      _ ≤ F ^ (p ^ (t + 1) - p) * F ^ (3 * a + a ^ 2) * rx 0 := by
        refine mul_le_mul_of_nonneg_right ?_ hrx₀_pos.le
        exact mul_le_mul_of_nonneg_left hBase_bound (by positivity)
      _ = F ^ (p ^ (t + 1) - 1) * rx 0 := by rw [← hF_merge]

/-- Contracting order-$(1 + 3a + a^2)$ recurrence: if $r_x(t+1) \le
(E^{3a + a^2} / r_x(0)^{3a + a^2}) r_x(t)^{1 + 3a + a^2}$ with $E > 0$, $r_x(0) > 0$, and
$a \ge 0$, then $r_x(t) \le E^{(1 + 3a + a^2)^t - 1} r_x(0)$ for all $t \in \mathbb{N}$. -/
lemma order_contracting_of_step {a E : ℝ} {rx : ℕ → ℝ}
    (ha₀ : 0 ≤ a) (hE_pos : 0 < E) (hrx₀_pos : 0 < rx 0) (hrx_nn : ∀ t, 0 ≤ rx t)
    (hStep : ∀ t, rx (t + 1) ≤
      (E ^ (3 * a + a ^ 2) / (rx 0) ^ (3 * a + a ^ 2)) * (rx t) ^ (1 + 3 * a + a ^ 2)) :
    ∀ t : ℕ, rx t ≤ E ^ ((1 + 3 * a + a ^ 2) ^ t - 1) * rx 0 := by
  let p : ℝ := 1 + 3 * a + a ^ 2
  have hp_ge_one : 1 ≤ p := by dsimp only [p]; nlinarith
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp_ge_one
  let K : ℝ := E ^ (3 * a + a ^ 2) / (rx 0) ^ (3 * a + a ^ 2)
  have hK_nonneg : 0 ≤ K := by positivity
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hPow_le : (rx t) ^ p ≤ (E ^ (p ^ t - 1) * rx 0) ^ p :=
      Real.rpow_le_rpow (hrx_nn t) ih hp_pos.le
    have hPow_eq : (E ^ (p ^ t - 1) * rx 0) ^ p =
        E ^ (p ^ (t + 1) - p) * ((rx 0) ^ (3 * a + a ^ 2) * rx 0) := by
      rw [Real.mul_rpow (by positivity) hrx₀_pos.le, ← Real.rpow_mul hE_pos.le]
      have h1 : (p ^ t - 1) * p = p ^ (t + 1) - p := by rw [pow_succ]; ring
      have h2 : (rx 0) ^ p = (rx 0) ^ (3 * a + a ^ 2) * rx 0 := by
        have hp_split : p = 3 * a + a ^ 2 + 1 := by dsimp only [p]; ring
        rw [hp_split, Real.rpow_add hrx₀_pos, Real.rpow_one]
      rw [h1, h2]
    have hK_eq : K * (rx 0) ^ (3 * a + a ^ 2) = E ^ (3 * a + a ^ 2) := by
      dsimp only [K]
      have hden_ne : (rx 0) ^ (3 * a + a ^ 2) ≠ 0 := (Real.rpow_pos_of_pos hrx₀_pos _).ne'
      field_simp [hden_ne]
    have hE_merge : E ^ (p ^ (t + 1) - p) * E ^ (3 * a + a ^ 2) = E ^ (p ^ (t + 1) - 1) := by
      rw [← Real.rpow_add hE_pos]
      congr 1
      dsimp only [p]
      ring
    calc
      rx (t + 1) ≤ K * (rx t) ^ p := hStep t
      _ ≤ K * (E ^ (p ^ t - 1) * rx 0) ^ p := mul_le_mul_of_nonneg_left hPow_le hK_nonneg
      _ = E ^ (p ^ (t + 1) - p) * (K * (rx 0) ^ (3 * a + a ^ 2)) * rx 0 := by
        rw [hPow_eq]; ring
      _ = E ^ (p ^ (t + 1) - 1) * rx 0 := by rw [hK_eq, ← hE_merge]

/-- Geometric radial decay $\rho(s_t) \le q^t \rho(s_0)$ with $0 \le q < 1$ implies convergence
$s_t \to x^*$. -/
lemma tendsto_zero_of_geometric_radialDist {X : Type*}
    [NormedAddCommGroup X] {xStar : X} {seq : ℕ → X} {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hBound : ∀ t : ℕ, radialDist xStar (seq t) ≤ q ^ t * radialDist xStar (seq 0)) :
    Tendsto seq atTop (nhds xStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun t : ℕ ↦ q ^ t * radialDist xStar (seq 0))
    (fun t ↦ norm_nonneg _) (fun t ↦ ?_) ?_
  · simpa only [radialDist_def] using hBound t
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const (radialDist xStar (seq 0))

/-- Monotonicity ratio bound for weak-average center integrals: when $\kappa \ge 0$ is
interval integrable on $[0, R]$ and $P \mapsto P^{1-a} \kappa(P)$ is non-decreasing on $(0, R]$,
$\int_0^r \kappa(u)\,du \le (r / r_0)^a \int_0^{r_0} \kappa(u)\,du$ for $0 < r \le r_0 \le R$. -/
lemma substep_ratio_le_of_mono {a R r₀ r : ℝ} {κ : ℝ → ℝ}
    (hInt : IntervalIntegrable κ volume 0 R)
    (hNonneg : ∀ u ∈ Icc 0 R, 0 ≤ κ u)
    (hMono : MonotoneOn (weakAverageFn a κ) (Ioc 0 R))
    (hr₀ : 0 < r) (hr_le : r ≤ r₀) (hr₀_le : r₀ ≤ R) :
    (∫ u in (0 : ℝ)..r, κ u) ≤ (r / r₀) ^ a * ∫ u in (0 : ℝ)..r₀, κ u := by
  have hr₀_pos : 0 < r₀ := hr₀.trans_le hr_le
  have hφ := lemma_2_2 (le_rfl : (0 : ℝ) ≤ 0) hInt hMono
  have hle : varphi 0 a κ r ≤ varphi 0 a κ r₀ :=
    hφ ⟨hr₀, hr_le.trans hr₀_le⟩ ⟨hr₀_pos, hr₀_le⟩ hr_le
  have hEq : ∫ u in (0 : ℝ)..r, κ u = r ^ a * varphi 0 a κ r := by
    simpa using (varphi_mul_rpow 0 a κ hr₀).symm
  have hEq₀ : ∫ u in (0 : ℝ)..r₀, κ u = r₀ ^ a * varphi 0 a κ r₀ := by
    simpa using (varphi_mul_rpow 0 a κ hr₀_pos).symm
  have hφ₀_nn : 0 ≤ varphi 0 a κ r₀ := by
    rw [varphi_def]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr₀_pos.le fun u hu ↦ ?_)
    simpa using hNonneg u ⟨hu.1, hu.2.trans hr₀_le⟩
  have hr_rpow : r ^ a = (r / r₀) ^ a * r₀ ^ a := by
    rw [← Real.mul_rpow (div_nonneg hr₀.le hr₀_pos.le) hr₀_pos.le,
      div_mul_cancel₀ _ hr₀_pos.ne']
  calc
    ∫ u in (0 : ℝ)..r, κ u = r ^ a * varphi 0 a κ r := hEq
    _ ≤ r ^ a * varphi 0 a κ r₀ := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (r / r₀) ^ a * (r₀ ^ a * varphi 0 a κ r₀) := by rw [hr_rpow, mul_assoc]
    _ = (r / r₀) ^ a * ∫ u in (0 : ℝ)..r₀, κ u := by rw [hEq₀]

/-- Monotonicity ratio bound for first-moment single-ray integrals: when $\kappa \ge 0$ is
interval integrable on $[0, R]$ and $P \mapsto P^{1-a} \kappa(P)$ is non-decreasing on $(0, R]$,
$\frac{1}{r} \int_0^r \kappa(u) u\,du \le (r / r_0)^a \frac{1}{r_0} \int_0^{r_0} \kappa(u) u\,du$
for $0 < r \le r_0 \le R$. -/
lemma single_ray_integral_le_of_mono {a R r₀ r : ℝ} {κ : ℝ → ℝ}
    (hInt : IntervalIntegrable κ volume 0 R)
    (hNonneg : ∀ u ∈ Icc 0 R, 0 ≤ κ u)
    (hMono : MonotoneOn (weakAverageFn a κ) (Ioc 0 R))
    (hr₀ : 0 < r) (hr_le : r ≤ r₀) (hr₀_le : r₀ ≤ R) :
    (∫ u in (0 : ℝ)..r, κ u * u) / r ≤ (r / r₀) ^ a * ((∫ u in (0 : ℝ)..r₀, κ u * u) / r₀) := by
  have hr₀_pos : 0 < r₀ := hr₀.trans_le hr_le
  have hφ := lemma_2_2 (zero_le_one : (0 : ℝ) ≤ 1) hInt hMono
  have hle : varphi 1 a κ r ≤ varphi 1 a κ r₀ :=
    hφ ⟨hr₀, hr_le.trans hr₀_le⟩ ⟨hr₀_pos, hr₀_le⟩ hr_le
  have hIntEq : ∫ u in (0 : ℝ)..r, κ u * u = r ^ (a + 1) * varphi 1 a κ r := by
    simpa [mul_comm] using (varphi_mul_rpow 1 a κ hr₀).symm
  have hIntEq₀ : ∫ u in (0 : ℝ)..r₀, κ u * u = r₀ ^ (a + 1) * varphi 1 a κ r₀ := by
    simpa [mul_comm] using (varphi_mul_rpow 1 a κ hr₀_pos).symm
  have hr_pow : r ^ (a + 1) / r = r ^ a := by
    rw [Real.rpow_add hr₀, Real.rpow_one, mul_div_cancel_right₀ _ hr₀.ne']
  have hr₀_pow : r₀ ^ (a + 1) / r₀ = r₀ ^ a := by
    rw [Real.rpow_add hr₀_pos, Real.rpow_one, mul_div_cancel_right₀ _ hr₀_pos.ne']
  have hL : (∫ u in (0 : ℝ)..r, κ u * u) / r = r ^ a * varphi 1 a κ r := by
    rw [hIntEq, mul_div_right_comm, hr_pow]
  have hR : (∫ u in (0 : ℝ)..r₀, κ u * u) / r₀ = r₀ ^ a * varphi 1 a κ r₀ := by
    rw [hIntEq₀, mul_div_right_comm, hr₀_pow]
  have hr_div : r ^ a = (r / r₀) ^ a * r₀ ^ a := by
    rw [← Real.mul_rpow (div_nonneg hr₀.le hr₀_pos.le) hr₀_pos.le, div_mul_cancel₀ _ hr₀_pos.ne']
  have hφ₀_nn : 0 ≤ varphi 1 a κ r₀ := by
    rw [varphi_def]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr₀_pos.le fun u hu ↦ ?_)
    exact mul_nonneg (by simpa using hu.1) (hNonneg u ⟨hu.1, hu.2.trans hr₀_le⟩)
  calc
    (∫ u in (0 : ℝ)..r, κ u * u) / r = r ^ a * varphi 1 a κ r := hL
    _ ≤ r ^ a * varphi 1 a κ r₀ := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (r / r₀) ^ a * (r₀ ^ a * varphi 1 a κ r₀) := by rw [hr_div, mul_assoc]
    _ = (r / r₀) ^ a * ((∫ u in (0 : ℝ)..r₀, κ u * u) / r₀) := by rw [hR]

end Helpers

/-! ### Center Weak $\kappa_0$-Average Convergence -/

section CenterWeakQ1

variable {X : Type*} [NormedAddCommGroup X]

/-- First-substep center weak-average contraction ratio
$q_1 = \frac{2 \int_0^{2\rho(x_0)} \kappa_0(u)\,du}{1 - \int_0^{2\rho(x_0)} \kappa_0(u)\,du}$. -/
@[expose] noncomputable def centerRateQ1 (xStar : X) (κ₀ : ℝ → ℝ) (x₀ : X) : ℝ :=
  (2 * ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) /
    (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u)

theorem centerRateQ1_def (xStar : X) (κ₀ : ℝ → ℝ) (x₀ : X) :
    centerRateQ1 xStar κ₀ x₀ =
      (2 * ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) /
        (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) := rfl

end CenterWeakQ1

section CenterWeakAverage

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Second-substep center weak-average contraction ratio
$q_2 = \frac{\int_0^{2\rho(x_0)} \kappa_0(u)\,du + \int_0^{2\rho(y_0)} \kappa_0(u)\,du}
{1 - \int_0^{2\rho(x_0)} \kappa_0(u)\,du}$. -/
@[expose] noncomputable def centerRateQ2 (G : X → Y) (xStar : X) (κ₀ : ℝ → ℝ) (x₀ : X) : ℝ :=
  ((∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) +
      ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u) /
    (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u)

theorem centerRateQ2_def (G : X → Y) (xStar : X) (κ₀ : ℝ → ℝ) (x₀ : X) :
    centerRateQ2 G xStar κ₀ x₀ =
      ((∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) +
          ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u) /
        (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) := rfl

/-- Third-substep center weak-average contraction ratio
$q_3 = \frac{\int_0^{2\rho(y_0)} \kappa_0(u)\,du + \int_0^{2\rho(z_0)} \kappa_0(u)\,du}
{1 - \int_0^{2\rho(y_0)} \kappa_0(u)\,du}$. -/
@[expose] noncomputable def centerRateQ3 (G : X → Y) (xStar : X) (κ₀ : ℝ → ℝ) (x₀ : X) : ℝ :=
  ((∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u) +
      ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubZ G x₀)), κ₀ u) /
    (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u)

theorem centerRateQ3_def (G : X → Y) (xStar : X) (κ₀ : ℝ → ℝ) (x₀ : X) :
    centerRateQ3 G xStar κ₀ x₀ =
      ((∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u) +
          ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubZ G x₀)), κ₀ u) /
        (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u) := rfl

/-- Order-rate factor $F = q_1^2 q_2 \frac{\rho(x_0)^2}{\rho(y_0)\rho(z_0)}$ for center
weak $\kappa_0$-average convergence. -/
@[expose] noncomputable def centerOrderFactor (G : X → Y) (xStar : X) (κ₀ : ℝ → ℝ) (x₀ : X) : ℝ :=
  (centerRateQ1 xStar κ₀ x₀) ^ 2 * centerRateQ2 G xStar κ₀ x₀ * (radialDist xStar x₀) ^ 2 /
    (radialDist xStar (newtonTraubY G x₀) * radialDist xStar (newtonTraubZ G x₀))

theorem centerOrderFactor_def (G : X → Y) (xStar : X) (κ₀ : ℝ → ℝ) (x₀ : X) :
    centerOrderFactor G xStar κ₀ x₀ =
      (centerRateQ1 xStar κ₀ x₀) ^ 2 * centerRateQ2 G xStar κ₀ x₀ * (radialDist xStar x₀) ^ 2 /
        (radialDist xStar (newtonTraubY G x₀) * radialDist xStar (newtonTraubZ G x₀)) := rfl

private lemma center_substep_y_le [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar x : X} {δ : ℝ} {κ₀ : ℝ → ℝ}
    (hRoot : G xStar = 0)
    (hDiff : ∀ u ∈ Metric.ball xStar δ, DifferentiableAt ℝ G u)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip₀ : IsAverageCenterLipschitz G xStar δ κ₀)
    (hInt₀ : IntervalIntegrable κ₀ volume 0 (2 * δ))
    (hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u)
    (hx : x ∈ Metric.ball xStar δ)
    (hI_lt : (∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u) < 1) :
    radialDist xStar (newtonTraubY G x) ≤
      ((2 * ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u) /
        (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) * radialDist xStar x := by
  let rx := radialDist xStar x
  let Ix := ∫ u in (0 : ℝ)..(2 * rx), κ₀ u
  have hrx_nn : 0 ≤ rx := radialDist_nonneg xStar x
  have hrx_lt : rx < δ := mem_ball_iff_radialDist_lt.mp hx
  have hIx_nn : 0 ≤ Ix :=
    intervalIntegral.integral_nonneg (mul_nonneg two_pos.le hrx_nn) fun u hu ↦
      hNonneg₀ u ⟨hu.1, hu.2.trans (by linarith)⟩
  have hBanach := isInvertible_and_norm_inverse_comp_le hInv
    ((isAverageCenterLipschitz_iff.mp hLip₀) x hx) hI_lt
  have hMaster := norm_sub_inverse_apply_sub_root_le hRoot hDiff hCont hInv hx hBanach.1
  rw [← newtonTraubY_eq_sub] at hMaster
  have hIntInner : IntervalIntegrable
      (fun τ : ℝ ↦
        ‖(fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))‖ * rx) volume 0 1 := by
    have hray_cont : ContinuousOn (fun τ : ℝ ↦ rayPoint xStar x τ) (Icc 0 1) :=
      (by fun_prop : Continuous fun τ : ℝ ↦ xStar + τ • (x - xStar)).continuousOn
    have hray_maps : MapsTo (fun τ : ℝ ↦ rayPoint xStar x τ) (Icc 0 1) (Metric.ball xStar δ) :=
      fun τ hτ ↦ rayPoint_mem_ball hx hτ.1 hτ.2
    have hcomp : ContinuousOn
        (fun τ : ℝ ↦
          (fderiv ℝ G xStar).inverse.comp
            (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))) (Icc 0 1) :=
      continuousOn_const.clm_comp (continuousOn_const.sub (hCont.comp hray_cont hray_maps))
    exact (hcomp.norm.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hInner_le :
      (∫ τ in (0 : ℝ)..1,
        ‖(fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))‖ * rx) ≤ (2 * Ix) * rx := by
    calc
      (∫ τ in (0 : ℝ)..1,
          ‖(fderiv ℝ G xStar).inverse.comp
            (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))‖ * rx)
        ≤ ∫ τ in (0 : ℝ)..1, (2 * Ix) * rx := by
          refine intervalIntegral.integral_mono_on zero_le_one hIntInner intervalIntegrable_const
            fun τ hτ ↦ mul_le_mul_of_nonneg_right ?_ hrx_nn
          have h1 := (isAverageCenterLipschitz_iff.mp hLip₀) x hx
          have h2 := hLip₀.rayPoint_bound hx hτ
          have hSplit : fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ) =
              (fderiv ℝ G x - fderiv ℝ G xStar) -
                (fderiv ℝ G (rayPoint xStar x τ) - fderiv ℝ G xStar) := by
            abel
          have htri : ‖(fderiv ℝ G xStar).inverse.comp
                (fderiv ℝ G x - fderiv ℝ G (rayPoint xStar x τ))‖ ≤
              ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G x - fderiv ℝ G xStar)‖ +
                ‖(fderiv ℝ G xStar).inverse.comp
                  (fderiv ℝ G (rayPoint xStar x τ) - fderiv ℝ G xStar)‖ := by
            rw [hSplit, ContinuousLinearMap.comp_sub]
            exact norm_sub_le _ _
          have hle_I : (∫ u in (0 : ℝ)..(2 * τ * rx), κ₀ u) ≤ Ix :=
            integral_le_of_le_on hInt₀ hNonneg₀ (by nlinarith [hτ.1])
              (by nlinarith [hτ.2]) (by linarith)
          linarith
      _ = (2 * Ix) * rx := by simp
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
    _ ≤ (1 / (1 - Ix)) * ((2 * Ix) * rx) :=
      mul_le_mul hBanach.2 hInner_le hInt_nn (by positivity)
    _ = ((2 * Ix) / (1 - Ix)) * rx := by ring

private lemma center_substep_cross_le [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar w z : X} {δ : ℝ} {κ₀ : ℝ → ℝ}
    (hRoot : G xStar = 0)
    (hDiff : ∀ u ∈ Metric.ball xStar δ, DifferentiableAt ℝ G u)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip₀ : IsAverageCenterLipschitz G xStar δ κ₀)
    (hInt₀ : IntervalIntegrable κ₀ volume 0 (2 * δ))
    (hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u)
    (hw : w ∈ Metric.ball xStar δ) (hz : z ∈ Metric.ball xStar δ)
    (hIw_lt : (∫ u in (0 : ℝ)..(2 * radialDist xStar w), κ₀ u) < 1) :
    radialDist xStar (z - (fderiv ℝ G w).inverse (G z)) ≤
      (((∫ u in (0 : ℝ)..(2 * radialDist xStar w), κ₀ u) +
          ∫ u in (0 : ℝ)..(2 * radialDist xStar z), κ₀ u) /
        (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar w), κ₀ u)) * radialDist xStar z := by
  let rw_ := radialDist xStar w
  let rz := radialDist xStar z
  let Iw := ∫ u in (0 : ℝ)..(2 * rw_), κ₀ u
  let Iz := ∫ u in (0 : ℝ)..(2 * rz), κ₀ u
  have hrw_nn : 0 ≤ rw_ := radialDist_nonneg xStar w
  have hrz_nn : 0 ≤ rz := radialDist_nonneg xStar z
  have hrw_lt : rw_ < δ := mem_ball_iff_radialDist_lt.mp hw
  have hrz_lt : rz < δ := mem_ball_iff_radialDist_lt.mp hz
  have hIw_nn : 0 ≤ Iw :=
    intervalIntegral.integral_nonneg (mul_nonneg two_pos.le hrw_nn) fun u hu ↦
      hNonneg₀ u ⟨hu.1, hu.2.trans (by linarith)⟩
  have hBanach := isInvertible_and_norm_inverse_comp_le hInv
    ((isAverageCenterLipschitz_iff.mp hLip₀) w hw) hIw_lt
  have hMaster := norm_sub_inverse_apply_sub_root_le hRoot hDiff hCont hInv hz hBanach.1
  have hIntInner : IntervalIntegrable
      (fun τ : ℝ ↦
        ‖(fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ))‖ * rz) volume 0 1 := by
    have hray_cont : ContinuousOn (fun τ : ℝ ↦ rayPoint xStar z τ) (Icc 0 1) :=
      (by fun_prop : Continuous fun τ : ℝ ↦ xStar + τ • (z - xStar)).continuousOn
    have hray_maps : MapsTo (fun τ : ℝ ↦ rayPoint xStar z τ) (Icc 0 1) (Metric.ball xStar δ) :=
      fun τ hτ ↦ rayPoint_mem_ball hz hτ.1 hτ.2
    have hcomp : ContinuousOn
        (fun τ : ℝ ↦
          (fderiv ℝ G xStar).inverse.comp
            (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ))) (Icc 0 1) :=
      continuousOn_const.clm_comp (continuousOn_const.sub (hCont.comp hray_cont hray_maps))
    exact (hcomp.norm.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hInner_le :
      (∫ τ in (0 : ℝ)..1,
        ‖(fderiv ℝ G xStar).inverse.comp
          (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ))‖ * rz) ≤ (Iw + Iz) * rz := by
    calc
      (∫ τ in (0 : ℝ)..1,
          ‖(fderiv ℝ G xStar).inverse.comp
            (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ))‖ * rz)
        ≤ ∫ τ in (0 : ℝ)..1, (Iw + Iz) * rz := by
          refine intervalIntegral.integral_mono_on zero_le_one hIntInner intervalIntegrable_const
            fun τ hτ ↦ mul_le_mul_of_nonneg_right ?_ hrz_nn
          have h1 := (isAverageCenterLipschitz_iff.mp hLip₀) w hw
          have h2 := hLip₀.rayPoint_bound hz hτ
          have hSplit : fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ) =
              (fderiv ℝ G w - fderiv ℝ G xStar) -
                (fderiv ℝ G (rayPoint xStar z τ) - fderiv ℝ G xStar) := by
            abel
          have htri : ‖(fderiv ℝ G xStar).inverse.comp
                (fderiv ℝ G w - fderiv ℝ G (rayPoint xStar z τ))‖ ≤
              ‖(fderiv ℝ G xStar).inverse.comp (fderiv ℝ G w - fderiv ℝ G xStar)‖ +
                ‖(fderiv ℝ G xStar).inverse.comp
                  (fderiv ℝ G (rayPoint xStar z τ) - fderiv ℝ G xStar)‖ := by
            rw [hSplit, ContinuousLinearMap.comp_sub]
            exact norm_sub_le _ _
          have hle_Iz : (∫ u in (0 : ℝ)..(2 * τ * rz), κ₀ u) ≤ Iz :=
            integral_le_of_le_on hInt₀ hNonneg₀ (by nlinarith [hτ.1])
              (by nlinarith [hτ.2]) (by linarith)
          linarith
      _ = (Iw + Iz) * rz := by simp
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
    _ ≤ (1 / (1 - Iw)) * ((Iw + Iz) * rz) :=
      mul_le_mul hBanach.2 hInner_le hInt_nn (by positivity)
    _ = ((Iw + Iz) / (1 - Iw)) * rz := by ring

/-- Linear geometric convergence and substep error bounds for the three-step Newton–Traub
method under the center $\kappa_0$-average condition on $B(x^*, \delta)$ with
$\int_0^{2\delta} \kappa_0(u)\,du \le 1/3$ and strict positivity of $\kappa_0$ on $(0, 2\delta)$:
for every $x_0 \in B(x^*, \delta)$, the iteration remains in $B(x^*, \delta)$ and satisfies the
substep and geometric bounds with $q_1, q_2, q_3 < 1$. -/
theorem theorem_5_2_linear [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar x₀ : X} {δ : ℝ} {κ₀ : ℝ → ℝ}
    (hδ : 0 < δ)
    (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip₀ : IsAverageCenterLipschitz G xStar δ κ₀)
    (hInt₀ : IntervalIntegrable κ₀ volume 0 (2 * δ))
    (hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u)
    (hPos₀ : ∀ u ∈ Ioo 0 (2 * δ), 0 < κ₀ u)
    (hRadius : (∫ u in (0 : ℝ)..(2 * δ), κ₀ u) ≤ 1 / 3)
    (hx₀ : x₀ ∈ Metric.ball xStar δ) :
    (0 ≤ centerRateQ1 xStar κ₀ x₀ ∧ centerRateQ1 xStar κ₀ x₀ < 1) ∧
      (0 ≤ centerRateQ2 G xStar κ₀ x₀ ∧ centerRateQ2 G xStar κ₀ x₀ < 1) ∧
      (0 ≤ centerRateQ3 G xStar κ₀ x₀ ∧ centerRateQ3 G xStar κ₀ x₀ < 1) ∧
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
  have hrx₀_nn : 0 ≤ radialDist xStar x₀ := radialDist_nonneg xStar x₀
  have hrx₀_lt : radialDist xStar x₀ < δ := mem_ball_iff_radialDist_lt.mp hx₀
  have h2δ_pos : 0 < 2 * δ := by positivity
  have hIx₀_lt_third : (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) < 1 / 3 :=
    (integral_sub_lt_of_pos_on_Ioo hInt₀ hPos₀ (mul_nonneg two_pos.le hrx₀_nn)
      (by linarith)).trans_le hRadius
  have hIx₀_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u :=
    intervalIntegral.integral_nonneg (mul_nonneg two_pos.le hrx₀_nn) fun u hu ↦
      hNonneg₀ u ⟨hu.1, hu.2.trans (by linarith [h2δ_pos])⟩
  have hIx₀_lt_one : (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) < 1 := by linarith
  have hq₁_nn : 0 ≤ centerRateQ1 xStar κ₀ x₀ := by
    rw [centerRateQ1_def]
    exact div_nonneg (by positivity) (by linarith)
  have hq₁_lt : centerRateQ1 xStar κ₀ x₀ < 1 := by
    rw [centerRateQ1_def, div_lt_one (by linarith)]
    linarith
  have hy₀_le : radialDist xStar (newtonTraubY G x₀) ≤
      centerRateQ1 xStar κ₀ x₀ * radialDist xStar x₀ := by
    rw [centerRateQ1_def]
    exact center_substep_y_le hRoot hDiff hCont hInv hLip₀ hInt₀ hNonneg₀ hx₀ hIx₀_lt_one
  have hy₀_lt_rx₀ : radialDist xStar (newtonTraubY G x₀) ≤ radialDist xStar x₀ :=
    hy₀_le.trans (mul_le_of_le_one_left hrx₀_nn hq₁_lt.le)
  have hy₀_mem : newtonTraubY G x₀ ∈ Metric.ball xStar δ :=
    mem_ball_iff_radialDist_lt.mpr (hy₀_lt_rx₀.trans_lt hrx₀_lt)
  have hIy₀_le_Ix₀ :
      (∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u) ≤
        ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u :=
    integral_le_of_le_on hInt₀ hNonneg₀ (mul_nonneg two_pos.le (radialDist_nonneg _ _))
      (by linarith) (by linarith)
  have hIy₀_nn :
      0 ≤ ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u :=
    intervalIntegral.integral_nonneg (mul_nonneg two_pos.le (radialDist_nonneg _ _)) fun u hu ↦
      hNonneg₀ u ⟨hu.1, hu.2.trans (by linarith [hy₀_lt_rx₀])⟩
  have hq₂_nn : 0 ≤ centerRateQ2 G xStar κ₀ x₀ := by
    rw [centerRateQ2_def]
    exact div_nonneg (add_nonneg hIx₀_nn hIy₀_nn) (by linarith)
  have hq₂_lt : centerRateQ2 G xStar κ₀ x₀ < 1 := by
    rw [centerRateQ2_def, div_lt_one (by linarith)]
    linarith
  have hz₀_le : radialDist xStar (newtonTraubZ G x₀) ≤
      centerRateQ2 G xStar κ₀ x₀ * radialDist xStar (newtonTraubY G x₀) := by
    rw [centerRateQ2_def, newtonTraubZ_def]
    exact center_substep_cross_le hRoot hDiff hCont hInv hLip₀ hInt₀ hNonneg₀ hx₀ hy₀_mem
      hIx₀_lt_one
  have hz₀_lt_ry₀ :
      radialDist xStar (newtonTraubZ G x₀) ≤ radialDist xStar (newtonTraubY G x₀) :=
    hz₀_le.trans (mul_le_of_le_one_left (radialDist_nonneg _ _) hq₂_lt.le)
  have hz₀_mem : newtonTraubZ G x₀ ∈ Metric.ball xStar δ :=
    mem_ball_iff_radialDist_lt.mpr (hz₀_lt_ry₀.trans_lt (hy₀_lt_rx₀.trans_lt hrx₀_lt))
  have hIz₀_le_Iy₀ :
      (∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubZ G x₀)), κ₀ u) ≤
        ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u :=
    integral_le_of_le_on hInt₀ hNonneg₀ (mul_nonneg two_pos.le (radialDist_nonneg _ _))
      (by linarith) (by linarith [hy₀_lt_rx₀])
  have hIz₀_nn :
      0 ≤ ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubZ G x₀)), κ₀ u :=
    intervalIntegral.integral_nonneg (mul_nonneg two_pos.le (radialDist_nonneg _ _)) fun u hu ↦
      hNonneg₀ u ⟨hu.1, hu.2.trans (by linarith [hz₀_lt_ry₀, hy₀_lt_rx₀])⟩
  have hq₃_nn : 0 ≤ centerRateQ3 G xStar κ₀ x₀ := by
    rw [centerRateQ3_def]
    exact div_nonneg (add_nonneg hIy₀_nn hIz₀_nn) (by linarith)
  have hq₃_lt : centerRateQ3 G xStar κ₀ x₀ < 1 := by
    rw [centerRateQ3_def, div_lt_one (by linarith)]
    linarith
  have hSub_x : ∀ x : X,
      radialDist xStar x ≤ radialDist xStar x₀ →
      (x = x₀ ∨ radialDist xStar x ≤ radialDist xStar (newtonTraubZ G x₀)) →
      radialDist xStar (newtonTraubY G x) ≤
        ((2 * ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) * radialDist xStar x ∧
      radialDist xStar (newtonTraubY G x) ≤ centerRateQ1 xStar κ₀ x₀ * radialDist xStar x ∧
      radialDist xStar (newtonTraubZ G x) ≤
        (((∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u) +
            ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) *
          radialDist xStar (newtonTraubY G x) ∧
      radialDist xStar (newtonTraubZ G x) ≤
        centerRateQ2 G xStar κ₀ x₀ * centerRateQ1 xStar κ₀ x₀ * radialDist xStar x ∧
      radialDist xStar (newtonTraubStep G x) ≤
        (((∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u) +
            ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubZ G x)), κ₀ u) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u)) *
          radialDist xStar (newtonTraubZ G x) ∧
      radialDist xStar (newtonTraubStep G x) ≤
        centerRateQ3 G xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
          centerRateQ1 xStar κ₀ x₀ * radialDist xStar x ∧
      radialDist xStar (newtonTraubStep G x) ≤ radialDist xStar (newtonTraubZ G x₀) := by
    intro x hx_le_x₀ hBranch
    have h2rx_nn : 0 ≤ 2 * radialDist xStar x := mul_nonneg two_pos.le (radialDist_nonneg _ _)
    have hx_mem : x ∈ Metric.ball xStar δ :=
      mem_ball_iff_radialDist_lt.mpr (hx_le_x₀.trans_lt hrx₀_lt)
    have hIx_le_x₀ : (∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u) ≤
        ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u :=
      integral_le_of_le_on hInt₀ hNonneg₀ h2rx_nn (by linarith) (by linarith)
    have hIx_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u :=
      intervalIntegral.integral_nonneg h2rx_nn fun u hu ↦
        hNonneg₀ u ⟨hu.1, hu.2.trans (by linarith)⟩
    have hy_raw := center_substep_y_le hRoot hDiff hCont hInv hLip₀ hInt₀ hNonneg₀
      hx_mem (hIx_le_x₀.trans_lt hIx₀_lt_one)
    have hRatio1 :
        ((2 * ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) ≤
            centerRateQ1 xStar κ₀ x₀ := by
      rw [centerRateQ1_def]
      exact div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith)
    have hy_q1 : radialDist xStar (newtonTraubY G x) ≤
        centerRateQ1 xStar κ₀ x₀ * radialDist xStar x :=
      hy_raw.trans (mul_le_mul_of_nonneg_right hRatio1 (radialDist_nonneg _ _))
    have hy_le_x : radialDist xStar (newtonTraubY G x) ≤ radialDist xStar x :=
      hy_q1.trans (mul_le_of_le_one_left (radialDist_nonneg _ _) hq₁_lt.le)
    have hy_mem : newtonTraubY G x ∈ Metric.ball xStar δ :=
      mem_ball_iff_radialDist_lt.mpr ((hy_le_x.trans hx_le_x₀).trans_lt hrx₀_lt)
    have h2ry_nn : 0 ≤ 2 * radialDist xStar (newtonTraubY G x) :=
      mul_nonneg two_pos.le (radialDist_nonneg _ _)
    have hIy_le_Ix :
        (∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u) ≤
          ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u :=
      integral_le_of_le_on hInt₀ hNonneg₀ h2ry_nn (by linarith) (by linarith)
    have hIy_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u :=
      intervalIntegral.integral_nonneg h2ry_nn fun u hu ↦
        hNonneg₀ u ⟨hu.1, hu.2.trans (by linarith)⟩
    have hz_raw : radialDist xStar (newtonTraubZ G x) ≤
        (((∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u) +
            ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) *
          radialDist xStar (newtonTraubY G x) := by
      rw [newtonTraubZ_def]
      exact center_substep_cross_le hRoot hDiff hCont hInv hLip₀ hInt₀ hNonneg₀
        hx_mem hy_mem (hIx_le_x₀.trans_lt hIx₀_lt_one)
    have hRatio2_le_one :
        (((∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u) +
            ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith [hIx_le_x₀.trans_lt hIx₀_lt_third]
    have hz_le_y : radialDist xStar (newtonTraubZ G x) ≤ radialDist xStar (newtonTraubY G x) :=
      hz_raw.trans (mul_le_of_le_one_left (radialDist_nonneg _ _) hRatio2_le_one)
    have hz_mem : newtonTraubZ G x ∈ Metric.ball xStar δ :=
      mem_ball_iff_radialDist_lt.mpr ((hz_le_y.trans (hy_le_x.trans hx_le_x₀)).trans_lt hrx₀_lt)
    have h2rz_nn : 0 ≤ 2 * radialDist xStar (newtonTraubZ G x) :=
      mul_nonneg two_pos.le (radialDist_nonneg _ _)
    have hIz_le_Iy :
        (∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubZ G x)), κ₀ u) ≤
          ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u :=
      integral_le_of_le_on hInt₀ hNonneg₀ h2rz_nn (by linarith) (by linarith)
    have hIz_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubZ G x)), κ₀ u :=
      intervalIntegral.integral_nonneg h2rz_nn fun u hu ↦
        hNonneg₀ u ⟨hu.1, hu.2.trans (by linarith)⟩
    have hx1_raw : radialDist xStar (newtonTraubStep G x) ≤
        (((∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u) +
            ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubZ G x)), κ₀ u) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u)) *
          radialDist xStar (newtonTraubZ G x) := by
      rw [newtonTraubStep_def]
      exact center_substep_cross_le hRoot hDiff hCont hInv hLip₀ hInt₀ hNonneg₀
        hy_mem hz_mem ((hIy_le_Ix.trans hIx_le_x₀).trans_lt hIx₀_lt_one)
    have hRatio3_le_one :
        (((∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u) +
            ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubZ G x)), κ₀ u) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith [(hIy_le_Ix.trans hIx_le_x₀).trans_lt hIx₀_lt_third]
    have hx1_le_z : radialDist xStar (newtonTraubStep G x) ≤ radialDist xStar (newtonTraubZ G x) :=
      hx1_raw.trans (mul_le_of_le_one_left (radialDist_nonneg _ _) hRatio3_le_one)
    have hIy_le_y₀ :
        (∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u) ≤
          ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u := by
      rcases hBranch with rfl | hx_le_z₀
      · rfl
      · exact integral_le_of_le_on hInt₀ hNonneg₀ h2ry_nn
          (by linarith [hy_le_x, hx_le_z₀, hz₀_lt_ry₀]) (by linarith [hy₀_lt_rx₀])
    have hIz_le_z₀ :
        (∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubZ G x)), κ₀ u) ≤
          ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubZ G x₀)), κ₀ u := by
      rcases hBranch with rfl | hx_le_z₀
      · rfl
      · exact integral_le_of_le_on hInt₀ hNonneg₀ h2rz_nn
          (by linarith [hz_le_y, hy_le_x, hx_le_z₀]) (by linarith [hz₀_lt_ry₀, hy₀_lt_rx₀])
    have hRatio2_q2 :
        (((∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u) +
            ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar x), κ₀ u)) ≤
            centerRateQ2 G xStar κ₀ x₀ := by
      rw [centerRateQ2_def]
      exact div_le_div₀ (add_nonneg hIx₀_nn hIy₀_nn) (add_le_add hIx_le_x₀ hIy_le_y₀)
        (by linarith) (by linarith)
    have hRatio3_q3 :
        (((∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u) +
            ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubZ G x)), κ₀ u) /
          (1 - ∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x)), κ₀ u)) ≤
            centerRateQ3 G xStar κ₀ x₀ := by
      rw [centerRateQ3_def]
      exact div_le_div₀ (add_nonneg hIy₀_nn hIz₀_nn) (add_le_add hIy_le_y₀ hIz_le_z₀)
        (by linarith) (by linarith)
    have hz_q21 : radialDist xStar (newtonTraubZ G x) ≤
        centerRateQ2 G xStar κ₀ x₀ * centerRateQ1 xStar κ₀ x₀ * radialDist xStar x := by
      calc
        radialDist xStar (newtonTraubZ G x)
          ≤ centerRateQ2 G xStar κ₀ x₀ * radialDist xStar (newtonTraubY G x) :=
            hz_raw.trans (mul_le_mul_of_nonneg_right hRatio2_q2 (radialDist_nonneg _ _))
        _ ≤ centerRateQ2 G xStar κ₀ x₀ * (centerRateQ1 xStar κ₀ x₀ * radialDist xStar x) :=
            mul_le_mul_of_nonneg_left hy_q1 hq₂_nn
        _ = centerRateQ2 G xStar κ₀ x₀ * centerRateQ1 xStar κ₀ x₀ * radialDist xStar x := by ring
    have hx1_q321 : radialDist xStar (newtonTraubStep G x) ≤
        centerRateQ3 G xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
          centerRateQ1 xStar κ₀ x₀ * radialDist xStar x := by
      calc
        radialDist xStar (newtonTraubStep G x)
          ≤ centerRateQ3 G xStar κ₀ x₀ * radialDist xStar (newtonTraubZ G x) :=
            hx1_raw.trans (mul_le_mul_of_nonneg_right hRatio3_q3 (radialDist_nonneg _ _))
        _ ≤ centerRateQ3 G xStar κ₀ x₀ *
            (centerRateQ2 G xStar κ₀ x₀ * centerRateQ1 xStar κ₀ x₀ * radialDist xStar x) :=
            mul_le_mul_of_nonneg_left hz_q21 hq₃_nn
        _ = centerRateQ3 G xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
            centerRateQ1 xStar κ₀ x₀ * radialDist xStar x := by ring
    have hx1_le_z₀ : radialDist xStar (newtonTraubStep G x) ≤
        radialDist xStar (newtonTraubZ G x₀) := by
      rcases hBranch with rfl | hx_le_z₀
      · exact hx1_le_z
      · exact hx1_le_z.trans (hz_le_y.trans (hy_le_x.trans hx_le_z₀))
    exact ⟨hy_raw, hy_q1, hz_raw, hz_q21, hx1_raw, hx1_q321, hx1_le_z₀⟩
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
      exact ⟨hst.2.2.2.2.2.2.trans (hz₀_lt_ry₀.trans hy₀_lt_rx₀), Or.inr hst.2.2.2.2.2.2⟩
  have hSubs : ∀ t : ℕ,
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
            centerRateQ1 xStar κ₀ x₀ * radialDist xStar xt := by
    intro t
    have hst := hSub_x (newtonTraubIter G x₀ t) (hIter_inv t).1 (hIter_inv t).2
    simpa only [newtonTraubIter_succ] using
      ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1⟩
  have hGeom : ∀ t : ℕ,
      radialDist xStar (newtonTraubIter G x₀ t) ≤
        (centerRateQ1 xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
          centerRateQ3 G xStar κ₀ x₀) ^ t * radialDist xStar x₀ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hst := (hSubs t).2.2.2.2.2
      calc
        radialDist xStar (newtonTraubIter G x₀ (t + 1))
          ≤ centerRateQ3 G xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
              centerRateQ1 xStar κ₀ x₀ * radialDist xStar (newtonTraubIter G x₀ t) := hst
        _ ≤ (centerRateQ3 G xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
              centerRateQ1 xStar κ₀ x₀) *
              ((centerRateQ1 xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
                centerRateQ3 G xStar κ₀ x₀) ^ t * radialDist xStar x₀) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (centerRateQ1 xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
              centerRateQ3 G xStar κ₀ x₀) ^ (t + 1) * radialDist xStar x₀ := by
          rw [pow_succ']; ring
  have hProd_lt : centerRateQ1 xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
      centerRateQ3 G xStar κ₀ x₀ < 1 := by
    have h12 : centerRateQ1 xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ ≤ 1 :=
      (mul_le_of_le_one_left hq₂_nn hq₁_lt.le).trans hq₂_lt.le
    calc
      centerRateQ1 xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ * centerRateQ3 G xStar κ₀ x₀
        ≤ 1 * centerRateQ3 G xStar κ₀ x₀ := mul_le_mul_of_nonneg_right h12 hq₃_nn
      _ < 1 := by linarith
  refine ⟨⟨hq₁_nn, hq₁_lt⟩, ⟨hq₂_nn, hq₂_lt⟩, ⟨hq₃_nn, hq₃_lt⟩,
    fun t ↦ mem_ball_iff_radialDist_lt.mpr ((hIter_inv t).1.trans_lt hrx₀_lt),
    hSubs, hGeom, ?_⟩
  exact tendsto_zero_of_geometric_radialDist (by positivity) hProd_lt hGeom

private lemma center_order_step_y {a rx₀ q₁ rxt ryt δ : ℝ} {κ₀ : ℝ → ℝ}
    (ha₀ : 0 ≤ a)
    (hInt₀ : IntervalIntegrable κ₀ volume 0 (2 * δ))
    (hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u)
    (hMono₀ : MonotoneOn (weakAverageFn a κ₀) (Ioc 0 (2 * δ)))
    (hrx₀_pos : 0 < rx₀) (h2rx₀_le_2δ : 2 * rx₀ ≤ 2 * δ)
    (hIx₀_lt_one : (∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) < 1)
    (hq₁_eq : q₁ = (2 * ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) / (1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u))
    (hrxt_nn : 0 ≤ rxt) (hrxt_le_rx₀ : rxt ≤ rx₀)
    (hryt_nn : 0 ≤ ryt)
    (hryt_raw : ryt ≤
      ((2 * ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) / (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u)) * rxt)
    (hryt_q1 : ryt ≤ q₁ * rxt) :
    ryt ≤ (q₁ / rx₀ ^ a) * rxt ^ (a + 1) := by
  rcases eq_or_lt_of_le hrxt_nn with h0 | hrxt_pos
  · have : ryt = 0 := le_antisymm (by simpa [← h0] using hryt_q1) hryt_nn
    rw [this, ← h0, Real.zero_rpow (by linarith), mul_zero]
  · have hratio := substep_ratio_le_of_mono hInt₀ hNonneg₀ hMono₀ (by positivity : 0 < 2 * rxt)
      (by linarith) h2rx₀_le_2δ
    rw [show (2 * rxt) / (2 * rx₀) = rxt / rx₀ by field_simp] at hratio
    have hIxt_le_Ix₀ := integral_le_of_le_on hInt₀ hNonneg₀
      (mul_nonneg two_pos.le hrxt_pos.le) (by linarith) h2rx₀_le_2δ
    have hIx₀_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u :=
      intervalIntegral.integral_nonneg (mul_nonneg two_pos.le hrx₀_pos.le) fun u hu ↦
        hNonneg₀ u ⟨hu.1, hu.2.trans h2rx₀_le_2δ⟩
    have hNum : (2 * ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) / (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) ≤
        (rxt / rx₀) ^ a * q₁ := by
      have h1 : (2 * ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) / (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) ≤
          (2 * ((rxt / rx₀) ^ a * ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u)) /
            (1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) :=
        div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith)
      rw [hq₁_eq]
      exact h1.trans_eq (by ring)
    refine (hryt_raw.trans (mul_le_mul_of_nonneg_right hNum hrxt_pos.le)).trans_eq ?_
    rw [Real.div_rpow hrxt_pos.le hrx₀_pos.le, Real.rpow_add hrxt_pos, Real.rpow_one]; ring

private lemma center_order_step_z {a rx₀ ry₀ q₁ q₂ rxt ryt rzt δ : ℝ} {κ₀ : ℝ → ℝ}
    (ha₀ : 0 ≤ a)
    (hInt₀ : IntervalIntegrable κ₀ volume 0 (2 * δ))
    (hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u)
    (hMono₀ : MonotoneOn (weakAverageFn a κ₀) (Ioc 0 (2 * δ)))
    (hrx₀_pos : 0 < rx₀) (hry₀_pos : 0 < ry₀)
    (hry₀_le_rx₀ : ry₀ ≤ rx₀) (h2rx₀_le_2δ : 2 * rx₀ ≤ 2 * δ)
    (hIx₀_lt_one : (∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) < 1)
    (hq₁_nn : 0 ≤ q₁) (hq₂_nn : 0 ≤ q₂)
    (hq₂_eq : q₂ = ((∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) + ∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u) /
      (1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u))
    (hrxt_nn : 0 ≤ rxt) (hrxt_le_rx₀ : rxt ≤ rx₀)
    (hryt_nn : 0 ≤ ryt) (hryt_le_rxt : ryt ≤ rxt) (hryt_le_ry₀ : ryt ≤ ry₀)
    (hrzt_nn : 0 ≤ rzt)
    (hyt_a : ryt ≤ (q₁ / rx₀ ^ a) * rxt ^ (a + 1))
    (hrzt_raw : rzt ≤
      (((∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) + ∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) /
        (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u)) * ryt)
    (hrzt_le_ryt : rzt ≤ ryt) :
    rzt ≤ (q₁ * q₂ / (rx₀ ^ a * ry₀ ^ a)) * rxt ^ (2 * a + 1) := by
  rcases eq_or_lt_of_le hryt_nn with h0 | hryt_pos
  · have : rzt = 0 := le_antisymm (by simpa [← h0] using hrzt_le_ryt) hrzt_nn
    rw [this]; positivity
  · have hrxt_pos : 0 < rxt := hryt_pos.trans_le hryt_le_rxt
    have h2ry₀_le_2δ : 2 * ry₀ ≤ 2 * δ := by linarith
    have hrx_rat := substep_ratio_le_of_mono hInt₀ hNonneg₀ hMono₀
      (by positivity : 0 < 2 * rxt) (by linarith) h2rx₀_le_2δ
    rw [show (2 * rxt) / (2 * rx₀) = rxt / rx₀ by field_simp] at hrx_rat
    have hry_rat := substep_ratio_le_of_mono hInt₀ hNonneg₀ hMono₀
      (by positivity : 0 < 2 * ryt) (by linarith) h2ry₀_le_2δ
    rw [show (2 * ryt) / (2 * ry₀) = ryt / ry₀ by field_simp] at hry_rat
    have hIxt_le_Ix₀ := integral_le_of_le_on hInt₀ hNonneg₀
      (mul_nonneg two_pos.le hrxt_pos.le) (by linarith) h2rx₀_le_2δ
    have hIx₀_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u :=
      intervalIntegral.integral_nonneg (by positivity) fun u hu ↦
        hNonneg₀ u ⟨hu.1, hu.2.trans h2rx₀_le_2δ⟩
    have hIy₀_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u :=
      intervalIntegral.integral_nonneg (by positivity) fun u hu ↦
        hNonneg₀ u ⟨hu.1, hu.2.trans h2ry₀_le_2δ⟩
    have hre : rxt ^ a * rxt ^ (a + 1) = rxt ^ (2 * a + 1) := by
      rw [← Real.rpow_add hrxt_pos]; congr 1; ring
    have hrx_le_ry : q₁ / rx₀ ^ a ≤ q₁ / ry₀ ^ a :=
      div_le_div_of_nonneg_left hq₁_nn (Real.rpow_pos_of_pos hry₀_pos a)
        (Real.rpow_le_rpow hry₀_pos.le hry₀_le_rx₀ ha₀)
    have hIxt_bound : (∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) * ryt ≤
        ((q₁ / (rx₀ ^ a * ry₀ ^ a)) * rxt ^ (2 * a + 1)) * ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u := by
      refine (mul_le_mul hrx_rat (hyt_a.trans (mul_le_mul_of_nonneg_right hrx_le_ry
        (by positivity))) hryt_pos.le (by positivity)).trans_eq ?_
      rw [Real.div_rpow hrxt_pos.le hrx₀_pos.le, ← hre]; ring
    have hIyt_bound : (∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) * ryt ≤
        ((q₁ / (rx₀ ^ a * ry₀ ^ a)) * rxt ^ (2 * a + 1)) * ∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u := by
      have hry_rxt : (ryt / ry₀) ^ a ≤ (rxt / ry₀) ^ a :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hryt_le_rxt hry₀_pos.le) ha₀
      refine (mul_le_mul (hry_rat.trans (mul_le_mul_of_nonneg_right hry_rxt hIy₀_nn))
        hyt_a hryt_pos.le (by positivity)).trans_eq ?_
      rw [Real.div_rpow hrxt_pos.le hry₀_pos.le, ← hre]; ring
    have hNum_sum :
        ((∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) + ∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) * ryt ≤
          ((q₁ / (rx₀ ^ a * ry₀ ^ a)) * rxt ^ (2 * a + 1)) *
            ((∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) + ∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u) := by
      rw [add_mul, mul_add]; exact add_le_add hIxt_bound hIyt_bound
    have hDiv_le :
        (((∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) + ∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) * ryt) /
            (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) ≤
          (((q₁ / (rx₀ ^ a * ry₀ ^ a)) * rxt ^ (2 * a + 1)) *
              ((∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) + ∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u)) /
            (1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) :=
      div_le_div₀ (by positivity) hNum_sum (by linarith) (by linarith)
    have hzt_raw' : rzt ≤
        (((∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) + ∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) * ryt) /
          (1 - ∫ u in (0 : ℝ)..(2 * rxt), κ₀ u) := by
      simpa only [div_mul_eq_mul_div] using hrzt_raw
    refine (hzt_raw'.trans hDiv_le).trans_eq ?_
    rw [hq₂_eq]; ring

private lemma center_order_step_x {a rx₀ ry₀ rz₀ q₁ q₂ q₃ rxt ryt rzt rx1 δ : ℝ}
    {κ₀ : ℝ → ℝ}
    (ha₀ : 0 ≤ a)
    (hInt₀ : IntervalIntegrable κ₀ volume 0 (2 * δ))
    (hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u)
    (hMono₀ : MonotoneOn (weakAverageFn a κ₀) (Ioc 0 (2 * δ)))
    (hrx₀_pos : 0 < rx₀) (hry₀_pos : 0 < ry₀) (hrz₀_pos : 0 < rz₀)
    (hrz₀_le_ry₀ : rz₀ ≤ ry₀) (h2ry₀_le_2δ : 2 * ry₀ ≤ 2 * δ)
    (hIy₀_lt_one : (∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u) < 1)
    (hq₁_pos : 0 < q₁) (hq₂_nn : 0 ≤ q₂) (hq₃_nn : 0 ≤ q₃)
    (hq₃_eq : q₃ = ((∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u) + ∫ u in (0 : ℝ)..(2 * rz₀), κ₀ u) /
      (1 - ∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u))
    (hrxt_nn : 0 ≤ rxt) (_hryt_nn : 0 ≤ ryt) (hryt_le_ry₀ : ryt ≤ ry₀)
    (hrzt_nn : 0 ≤ rzt) (hrzt_le_ryt : rzt ≤ ryt) (hrzt_le_rz₀ : rzt ≤ rz₀)
    (hrx1_nn : 0 ≤ rx1)
    (hyt_a : ryt ≤ (q₁ / rx₀ ^ a) * rxt ^ (a + 1))
    (hzt_a : rzt ≤ (q₁ * q₂ / (rx₀ ^ a * ry₀ ^ a)) * rxt ^ (2 * a + 1))
    (hrx1_raw : rx1 ≤
      (((∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) + ∫ u in (0 : ℝ)..(2 * rzt), κ₀ u) /
        (1 - ∫ u in (0 : ℝ)..(2 * ryt), κ₀ u)) * rzt)
    (hrx1_le_rzt : rx1 ≤ rzt) :
    rx1 ≤ (q₁ ^ (a + 1) * q₂ * q₃ / (rx₀ ^ (a + a ^ 2) * ry₀ ^ a * rz₀ ^ a)) *
      rxt ^ ((a + 1) ^ 2 + a) := by
  rcases eq_or_lt_of_le hrzt_nn with h0 | hrzt_pos
  · have : rx1 = 0 := le_antisymm (by simpa [← h0] using hrx1_le_rzt) hrx1_nn
    rw [this]; positivity
  · have hryt_pos : 0 < ryt := hrzt_pos.trans_le hrzt_le_ryt
    have hrxt_pos : 0 < rxt := by
      by_contra hle
      have h0 : rxt = 0 := le_antisymm (not_lt.mp hle) hrxt_nn
      linarith [show ryt ≤ 0 by simpa [h0, Real.zero_rpow (by linarith : a + 1 ≠ 0)] using hyt_a]
    have h2rz₀_le_2δ : 2 * rz₀ ≤ 2 * δ := by linarith
    have hry_rat := substep_ratio_le_of_mono hInt₀ hNonneg₀ hMono₀
      (by positivity : 0 < 2 * ryt) (by linarith) h2ry₀_le_2δ
    rw [show (2 * ryt) / (2 * ry₀) = ryt / ry₀ by field_simp] at hry_rat
    have hrz_rat := substep_ratio_le_of_mono hInt₀ hNonneg₀ hMono₀
      (by positivity : 0 < 2 * rzt) (by linarith) h2rz₀_le_2δ
    rw [show (2 * rzt) / (2 * rz₀) = rzt / rz₀ by field_simp] at hrz_rat
    have hryt_a : ryt ^ a ≤ (q₁ ^ a / rx₀ ^ (a ^ 2)) * rxt ^ (a ^ 2 + a) := by
      refine (Real.rpow_le_rpow hryt_pos.le hyt_a ha₀).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hq₁_pos.le (by positivity),
        ← Real.rpow_mul hrx₀_pos.le, ← Real.rpow_mul hrxt_pos.le,
        show a * a = a ^ 2 by ring, show (a + 1) * a = a ^ 2 + a by ring]
    have hcommon : (ryt / ry₀) ^ a ≤ (q₁ ^ a / (rx₀ ^ (a ^ 2) * rz₀ ^ a)) * rxt ^ (a ^ 2 + a) := by
      rw [Real.div_rpow hryt_pos.le hry₀_pos.le, div_eq_mul_one_div]
      refine (mul_le_mul hryt_a (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hrz₀_pos a)
        (Real.rpow_le_rpow hrz₀_pos.le hrz₀_le_ry₀ ha₀)) (by positivity) (by positivity)).trans_eq
        (by ring)
    have hcommon_z :
        (rzt / rz₀) ^ a ≤ (q₁ ^ a / (rx₀ ^ (a ^ 2) * rz₀ ^ a)) * rxt ^ (a ^ 2 + a) := by
      rw [Real.div_rpow hrzt_pos.le hrz₀_pos.le]
      exact (div_le_div_of_nonneg_right ((Real.rpow_le_rpow hrzt_pos.le hrzt_le_ryt ha₀).trans
        hryt_a) (by positivity)).trans_eq (by ring)
    have hIy₀_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u :=
      intervalIntegral.integral_nonneg (by positivity) fun u hu ↦
        hNonneg₀ u ⟨hu.1, hu.2.trans h2ry₀_le_2δ⟩
    have hIz₀_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * rz₀), κ₀ u :=
      intervalIntegral.integral_nonneg (by positivity) fun u hu ↦
        hNonneg₀ u ⟨hu.1, hu.2.trans h2rz₀_le_2δ⟩
    have hIyt_le_Iy₀ := integral_le_of_le_on hInt₀ hNonneg₀
      (mul_nonneg two_pos.le hryt_pos.le) (by linarith) h2ry₀_le_2δ
    have hNum3 : ((∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) + ∫ u in (0 : ℝ)..(2 * rzt), κ₀ u) /
          (1 - ∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) ≤
        ((q₁ ^ a / (rx₀ ^ (a ^ 2) * rz₀ ^ a)) * rxt ^ (a ^ 2 + a)) * q₃ := by
      have hSum : (∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) + ∫ u in (0 : ℝ)..(2 * rzt), κ₀ u ≤
          ((q₁ ^ a / (rx₀ ^ (a ^ 2) * rz₀ ^ a)) * rxt ^ (a ^ 2 + a)) *
            ((∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u) + ∫ u in (0 : ℝ)..(2 * rz₀), κ₀ u) := by
        rw [mul_add]
        exact add_le_add (hry_rat.trans (mul_le_mul_of_nonneg_right hcommon hIy₀_nn))
          (hrz_rat.trans (mul_le_mul_of_nonneg_right hcommon_z hIz₀_nn))
      have hDiv : ((∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) + ∫ u in (0 : ℝ)..(2 * rzt), κ₀ u) /
            (1 - ∫ u in (0 : ℝ)..(2 * ryt), κ₀ u) ≤
          ((q₁ ^ a / (rx₀ ^ (a ^ 2) * rz₀ ^ a)) * rxt ^ (a ^ 2 + a) *
              ((∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u) + ∫ u in (0 : ℝ)..(2 * rz₀), κ₀ u)) /
            (1 - ∫ u in (0 : ℝ)..(2 * ry₀), κ₀ u) :=
        div_le_div₀ (by positivity) hSum (by linarith) (by linarith)
      refine hDiv.trans_eq ?_; rw [hq₃_eq]; ring
    refine (hrx1_raw.trans (mul_le_mul hNum3 hzt_a hrzt_pos.le (by positivity))).trans_eq ?_
    rw [show q₁ ^ (a + 1) = q₁ ^ a * q₁ by rw [Real.rpow_add hq₁_pos, Real.rpow_one],
      show rx₀ ^ (a + a ^ 2) = rx₀ ^ (a ^ 2) * rx₀ ^ a by rw [← Real.rpow_add hrx₀_pos, add_comm],
      show rxt ^ ((a + 1) ^ 2 + a) = rxt ^ (a ^ 2 + a) * rxt ^ (2 * a + 1) by
        rw [← Real.rpow_add hrxt_pos]; congr 1; ring]
    ring

/-- Order-$(1 + 3a + a^2)$ convergence under the center $\kappa_0$-average condition: if in
addition $P \mapsto P^{1-a} \kappa_0(P)$ is non-decreasing on $(0, 2\delta]$ for some
$a \in [0, 1]$, then:
1. hitting $x^*$ at $y_0$ or $z_0$ yields exact convergence $x_t = x^*$ for all $t \ge 1$,
2. when $x_0, y_0, z_0 \ne x^*$, $\rho(x_t) \le F^{(1 + 3a + a^2)^t - 1} \rho(x_0)$ holds
   for $F = q_1^2 q_2 \frac{\rho(x_0)^2}{\rho(y_0)\rho(z_0)}$ (which satisfies $F \ge 1$), and
3. a genuine contracting bound $\rho(x_t) \le E^{(1 + 3a + a^2)^t - 1} \rho(x_0)$ holds with
   $0 \le E < 1$ avoiding $\rho(y_0), \rho(z_0)$ denominators. -/
theorem theorem_5_2_order [CompleteSpace X] [CompleteSpace Y]
    {G : X → Y} {xStar x₀ : X} {δ a : ℝ} {κ₀ : ℝ → ℝ}
    (hδ : 0 < δ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hRoot : G xStar = 0)
    (hDiff : ∀ x ∈ Metric.ball xStar δ, DifferentiableAt ℝ G x)
    (hCont : ContinuousOn (fderiv ℝ G) (Metric.ball xStar δ))
    (hInv : (fderiv ℝ G xStar).IsInvertible)
    (hLip₀ : IsAverageCenterLipschitz G xStar δ κ₀)
    (hInt₀ : IntervalIntegrable κ₀ volume 0 (2 * δ))
    (hNonneg₀ : ∀ u ∈ Icc 0 (2 * δ), 0 ≤ κ₀ u)
    (hPos₀ : ∀ u ∈ Ioo 0 (2 * δ), 0 < κ₀ u)
    (hMono₀ : MonotoneOn (weakAverageFn a κ₀) (Ioc 0 (2 * δ)))
    (hRadius : (∫ u in (0 : ℝ)..(2 * δ), κ₀ u) ≤ 1 / 3)
    (hx₀ : x₀ ∈ Metric.ball xStar δ) :
    (newtonTraubY G x₀ = xStar ∨ newtonTraubZ G x₀ = xStar →
        ∀ t : ℕ, 1 ≤ t → newtonTraubIter G x₀ t = xStar) ∧
      (x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar →
        ∀ t : ℕ,
          radialDist xStar (newtonTraubIter G x₀ t) ≤
            (centerOrderFactor G xStar κ₀ x₀) ^ ((1 + 3 * a + a ^ 2) ^ t - 1) *
              radialDist xStar x₀) ∧
      (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
        ∀ t : ℕ,
          radialDist xStar (newtonTraubIter G x₀ t) ≤
            E ^ ((1 + 3 * a + a ^ 2) ^ t - 1) * radialDist xStar x₀) := by
  have hLin := theorem_5_2_linear hδ hRoot hDiff hCont hInv hLip₀ hInt₀ hNonneg₀ hPos₀
    hRadius hx₀
  obtain ⟨⟨hq₁_nn, hq₁_lt⟩, ⟨hq₂_nn, hq₂_lt⟩, ⟨hq₃_nn, hq₃_lt⟩, _, hSubs, hGeom, _⟩ := hLin
  have hFinite : newtonTraubY G x₀ = xStar ∨ newtonTraubZ G x₀ = xStar →
      ∀ t : ℕ, 1 ≤ t → newtonTraubIter G x₀ t = xStar := by
    intro hDeg t ht_pos
    have hx1_eq : newtonTraubIter G x₀ 1 = xStar := by
      rw [newtonTraubIter_succ, newtonTraubIter_zero]
      rcases hDeg with hy0 | hz0
      · exact newtonTraubStep_eq_of_newtonTraubZ_eq_root hRoot
          (newtonTraubZ_eq_of_newtonTraubY_eq_root hRoot hy0)
      · exact newtonTraubStep_eq_of_newtonTraubZ_eq_root hRoot hz0
    exact newtonTraubIter_eq_root_of_ge hRoot hx1_eq ht_pos
  have h12 : centerRateQ1 xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ ≤ 1 :=
    (mul_le_of_le_one_left hq₂_nn hq₁_lt.le).trans hq₂_lt.le
  have h123 : centerRateQ1 xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
      centerRateQ3 G xStar κ₀ x₀ ≤ 1 :=
    (mul_le_of_le_one_left hq₃_nn h12).trans hq₃_lt.le
  have h2rx₀_le_2δ : 2 * radialDist xStar x₀ ≤ 2 * δ := by
    linarith [mem_ball_iff_radialDist_lt.mp hx₀]
  have hIx₀_lt_third : (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) < 1 / 3 :=
    (integral_sub_lt_of_pos_on_Ioo hInt₀ hPos₀
      (mul_nonneg two_pos.le (radialDist_nonneg _ _))
      (by linarith [mem_ball_iff_radialDist_lt.mp hx₀])).trans_le hRadius
  have hIx₀_lt_one : (∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u) < 1 := by linarith
  have hI_le_rx₀ : ∀ {r : ℝ}, 0 ≤ r → r ≤ radialDist xStar x₀ →
      (∫ u in (0 : ℝ)..(2 * r), κ₀ u) ≤ ∫ u in (0 : ℝ)..(2 * radialDist xStar x₀), κ₀ u :=
    fun hr₀ hr_le ↦
      integral_le_of_le_on hInt₀ hNonneg₀ (mul_nonneg two_pos.le hr₀) (by linarith) h2rx₀_le_2δ
  have hDiv_le_one : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ radialDist xStar x₀ →
      0 ≤ r₂ → r₂ ≤ radialDist xStar x₀ →
      ((∫ u in (0 : ℝ)..(2 * r₁), κ₀ u) + ∫ u in (0 : ℝ)..(2 * r₂), κ₀ u) /
        (1 - ∫ u in (0 : ℝ)..(2 * r₁), κ₀ u) ≤ 1 := fun hr₁ hr₁x hr₂ hr₂x ↦ by
    have h1 := hI_le_rx₀ hr₁ hr₁x; have h2 := hI_le_rx₀ hr₂ hr₂x
    rw [div_le_one (by linarith)]; linarith
  have hSubChain : ∀ t : ℕ,
      let rxt := radialDist xStar (newtonTraubIter G x₀ t)
      let ryt := radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t))
      let rzt := radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t))
      rxt ≤ radialDist xStar x₀ ∧ ryt ≤ rxt ∧ rzt ≤ ryt ∧
        radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤ rzt := fun t ↦ by
    have hrxt_le : radialDist xStar (newtonTraubIter G x₀ t) ≤ radialDist xStar x₀ :=
      (hGeom t).trans (mul_le_of_le_one_left (radialDist_nonneg _ _)
        (pow_le_one₀ (by positivity) h123))
    have hryt_le : radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)) ≤
        radialDist xStar (newtonTraubIter G x₀ t) :=
      (hSubs t).2.1.trans (mul_le_of_le_one_left (radialDist_nonneg _ _) hq₁_lt.le)
    have hrzt_le : radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)) ≤
        radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)) :=
      (hSubs t).2.2.1.trans (mul_le_of_le_one_left (radialDist_nonneg _ _)
        (hDiv_le_one (radialDist_nonneg _ _) hrxt_le (radialDist_nonneg _ _)
          (hryt_le.trans hrxt_le)))
    exact ⟨hrxt_le, hryt_le, hrzt_le, (hSubs t).2.2.2.2.1.trans
      (mul_le_of_le_one_left (radialDist_nonneg _ _) (hDiv_le_one (radialDist_nonneg _ _)
        (hryt_le.trans hrxt_le) (radialDist_nonneg _ _) (hrzt_le.trans (hryt_le.trans hrxt_le))))⟩
  have hFactor : x₀ ≠ xStar → newtonTraubY G x₀ ≠ xStar → newtonTraubZ G x₀ ≠ xStar →
      ∀ t : ℕ, radialDist xStar (newtonTraubIter G x₀ t) ≤
        (centerOrderFactor G xStar κ₀ x₀) ^ ((1 + 3 * a + a ^ 2) ^ t - 1) *
          radialDist xStar x₀ := by
    intro hx₀_ne hy₀_ne hz₀_ne
    have hrx₀_pos : 0 < radialDist xStar x₀ := radialDist_pos_iff.mpr hx₀_ne
    have hry₀_pos : 0 < radialDist xStar (newtonTraubY G x₀) := radialDist_pos_iff.mpr hy₀_ne
    have hrz₀_pos : 0 < radialDist xStar (newtonTraubZ G x₀) := radialDist_pos_iff.mpr hz₀_ne
    have hy₀_le : radialDist xStar (newtonTraubY G x₀) ≤
        centerRateQ1 xStar κ₀ x₀ * radialDist xStar x₀ := by
      simpa only [newtonTraubIter_zero] using (hSubs 0).2.1
    have hz₀_le : radialDist xStar (newtonTraubZ G x₀) ≤
        centerRateQ2 G xStar κ₀ x₀ * radialDist xStar (newtonTraubY G x₀) := by
      rw [centerRateQ2_def, newtonTraubZ_def]
      exact center_substep_cross_le hRoot hDiff hCont hInv hLip₀ hInt₀ hNonneg₀ hx₀
        (mem_ball_iff_radialDist_lt.mpr
          ((hSubChain 0).2.1.trans_lt (mem_ball_iff_radialDist_lt.mp hx₀)))
        hIx₀_lt_one
    have hq₁_pos : 0 < centerRateQ1 xStar κ₀ x₀ := by
      by_contra hle
      have h0 : centerRateQ1 xStar κ₀ x₀ = 0 := le_antisymm (not_lt.mp hle) hq₁_nn
      rw [h0, zero_mul] at hy₀_le; linarith
    obtain ⟨_, hry₀_le_rx₀, hrz₀_le_ry₀, hrx₁_le_rz₀⟩ := by
      simpa only [newtonTraubIter_zero] using hSubChain 0
    have hIy₀_lt_one : (∫ u in (0 : ℝ)..(2 * radialDist xStar (newtonTraubY G x₀)), κ₀ u) < 1 :=
      (hI_le_rx₀ hry₀_pos.le hry₀_le_rx₀).trans_lt hIx₀_lt_one
    have hStepX : ∀ t : ℕ,
        radialDist xStar (newtonTraubIter G x₀ (t + 1)) ≤
          (centerRateQ1 xStar κ₀ x₀ ^ (a + 1) * centerRateQ2 G xStar κ₀ x₀ *
              centerRateQ3 G xStar κ₀ x₀ /
            (radialDist xStar x₀ ^ (a + a ^ 2) *
              radialDist xStar (newtonTraubY G x₀) ^ a *
              radialDist xStar (newtonTraubZ G x₀) ^ a)) *
            radialDist xStar (newtonTraubIter G x₀ t) ^ ((a + 1) ^ 2 + a) := fun t ↦ by
      obtain ⟨hrxt_le_rx₀, hryt_le_rxt, hrzt_le_ryt, hrx1_le_rzt⟩ := hSubChain t
      have hBranch : radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)) ≤
            radialDist xStar (newtonTraubY G x₀) ∧
          radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)) ≤
            radialDist xStar (newtonTraubZ G x₀) := by
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · exact ⟨le_rfl, le_rfl⟩
        · have h1 : ∀ k : ℕ, radialDist xStar (newtonTraubIter G x₀ (k + 1)) ≤
              radialDist xStar (newtonTraubIter G x₀ 1) := fun k ↦ by
            induction k with
            | zero => rfl
            | succ k ihk =>
              have hq321 : centerRateQ3 G xStar κ₀ x₀ * centerRateQ2 G xStar κ₀ x₀ *
                  centerRateQ1 xStar κ₀ x₀ ≤ 1 := by nlinarith [h123]
              exact ((hSubs (k + 1)).2.2.2.2.2.trans
                (mul_le_mul_of_nonneg_right hq321 (radialDist_nonneg _ _))).trans (by linarith)
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
          have hxt_le_x₁ : radialDist xStar (newtonTraubIter G x₀ t) ≤
              radialDist xStar (newtonTraubIter G x₀ 1) := by rw [hk]; exact h1 k
          exact ⟨hryt_le_rxt.trans (hxt_le_x₁.trans (hrx₁_le_rz₀.trans hrz₀_le_ry₀)),
            hrzt_le_ryt.trans (hryt_le_rxt.trans (hxt_le_x₁.trans hrx₁_le_rz₀))⟩
      have hyt_a := center_order_step_y ha₀ hInt₀ hNonneg₀ hMono₀ hrx₀_pos h2rx₀_le_2δ
        hIx₀_lt_one (centerRateQ1_def xStar κ₀ x₀) (radialDist_nonneg _ _) hrxt_le_rx₀
        (radialDist_nonneg _ _) (hSubs t).1 (hSubs t).2.1
      have hzt_a := center_order_step_z ha₀ hInt₀ hNonneg₀ hMono₀ hrx₀_pos hry₀_pos
        hry₀_le_rx₀ h2rx₀_le_2δ hIx₀_lt_one hq₁_nn hq₂_nn (centerRateQ2_def G xStar κ₀ x₀)
        (radialDist_nonneg _ _) hrxt_le_rx₀ (radialDist_nonneg _ _) hryt_le_rxt hBranch.1
        (radialDist_nonneg _ _) hyt_a (hSubs t).2.2.1 hrzt_le_ryt
      exact center_order_step_x ha₀ hInt₀ hNonneg₀ hMono₀ hrx₀_pos hry₀_pos hrz₀_pos
        hrz₀_le_ry₀ (by linarith) hIy₀_lt_one hq₁_pos hq₂_nn hq₃_nn (centerRateQ3_def G xStar κ₀ x₀)
        (radialDist_nonneg _ _) (radialDist_nonneg _ _) hBranch.1 (radialDist_nonneg _ _)
        hrzt_le_ryt hBranch.2 (radialDist_nonneg _ _) hyt_a hzt_a (hSubs t).2.2.2.2.1 hrx1_le_rzt
    have hMaster := master_order_recurrence
      (rx := fun t ↦ radialDist xStar (newtonTraubIter G x₀ t))
      (ry := fun t ↦ radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t)))
      (rz := fun t ↦ radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t)))
      ha₀ ha₁ hq₁_nn hq₁_lt.le hq₂_nn hq₂_lt.le hq₃_nn hq₃_lt.le
      (fun t ↦ radialDist_nonneg _ _) hry₀_pos hrz₀_pos
      (by simpa only [newtonTraubIter_zero] using hy₀_le)
      (by simpa only [newtonTraubIter_zero] using hz₀_le)
      (by simpa only [newtonTraubIter_zero] using hStepX)
    simpa only [newtonTraubIter_zero, ← centerOrderFactor_def] using hMaster
  have hContract : ∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
      ∀ t : ℕ, radialDist xStar (newtonTraubIter G x₀ t) ≤
        E ^ ((1 + 3 * a + a ^ 2) ^ t - 1) * radialDist xStar x₀ := by
    by_cases hx₀_eq : x₀ = xStar
    · refine ⟨1 / 2, by norm_num, by norm_num, fun t ↦ ?_⟩
      rw [hx₀_eq, newtonTraubIter_of_root hRoot, radialDist_self, mul_zero]
    · have hrx₀_pos : 0 < radialDist xStar x₀ := radialDist_pos_iff.mpr hx₀_eq
      set rx₀ := radialDist xStar x₀
      set q₁ := centerRateQ1 xStar κ₀ x₀
      have hIx₀_pos : 0 < ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u :=
        integral_pos_of_pos_on_Ioo hInt₀ hPos₀ le_rfl (by linarith) h2rx₀_le_2δ
      have hIx₀_nn : 0 ≤ ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u := hIx₀_pos.le
      have hq₁_pos : 0 < q₁ := by
        rw [show q₁ = centerRateQ1 xStar κ₀ x₀ from rfl, centerRateQ1_def]
        exact div_pos (by linarith) (by linarith)
      refine ⟨q₁, hq₁_pos.le, hq₁_lt, order_contracting_of_step ha₀ hq₁_pos hrx₀_pos
        (fun t ↦ radialDist_nonneg _ _) (fun t ↦ ?_)⟩
      simp only [newtonTraubIter_zero]
      set rxt := radialDist xStar (newtonTraubIter G x₀ t)
      set ryt := radialDist xStar (newtonTraubY G (newtonTraubIter G x₀ t))
      set rzt := radialDist xStar (newtonTraubZ G (newtonTraubIter G x₀ t))
      set rx1 := radialDist xStar (newtonTraubIter G x₀ (t + 1))
      obtain ⟨hrxt_le_rx₀, hryt_le_rxt, hrzt_le_ryt, hrx1_le_rzt⟩ := hSubChain t
      by_cases hrzt_zero : rzt = 0
      · have hrx1_zero : rx1 = 0 :=
          le_antisymm (hrx1_le_rzt.trans_eq hrzt_zero) (radialDist_nonneg _ _)
        rw [hrx1_zero]
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg hq₁_pos.le _)
          (Real.rpow_nonneg hrx₀_pos.le _)) (Real.rpow_nonneg (radialDist_nonneg _ _) _)
      have hrzt_pos : 0 < rzt := lt_of_le_of_ne (radialDist_nonneg _ _) (Ne.symm hrzt_zero)
      have hryt_pos : 0 < ryt := hrzt_pos.trans_le hrzt_le_ryt
      have hrxt_pos : 0 < rxt := hryt_pos.trans_le hryt_le_rxt
      have hyt_a : ryt ≤ (q₁ / rx₀ ^ a) * rxt ^ (a + 1) :=
        center_order_step_y ha₀ hInt₀ hNonneg₀ hMono₀ hrx₀_pos h2rx₀_le_2δ
          hIx₀_lt_one (centerRateQ1_def xStar κ₀ x₀) hrxt_pos.le hrxt_le_rx₀
          hryt_pos.le (hSubs t).1 (hSubs t).2.1
      have hq_ratio : ∀ {r₁ r₂ b : ℝ}, 0 < r₁ → 0 < r₂ → r₁ ≤ b → r₂ ≤ b → b ≤ rx₀ →
          ((∫ u in (0 : ℝ)..(2 * r₁), κ₀ u) + ∫ u in (0 : ℝ)..(2 * r₂), κ₀ u) /
            (1 - ∫ u in (0 : ℝ)..(2 * r₁), κ₀ u) ≤ (b / rx₀) ^ a * q₁ := by
        intro r₁ r₂ b hr₁ hr₂ hr₁b hr₂b hb
        have hrat : ∀ {r : ℝ}, 0 < r → r ≤ b →
            (∫ u in (0 : ℝ)..(2 * r), κ₀ u) ≤ (b / rx₀) ^ a * ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u :=
          fun {r} hr hrb ↦ by
          have h1 := substep_ratio_le_of_mono hInt₀ hNonneg₀ hMono₀
            (mul_pos two_pos hr) (by linarith [hrb.trans hb]) h2rx₀_le_2δ
          rw [show (2 * r) / (2 * rx₀) = r / rx₀ by field_simp] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (div_nonneg hr.le hrx₀_pos.le)
              (div_le_div_of_nonneg_right hrb hrx₀_pos.le) ha₀) hIx₀_nn)
        have hI1 := hI_le_rx₀ hr₁.le (hr₁b.trans hb)
        have h1 : (∫ u in (0 : ℝ)..(2 * r₁), κ₀ u) + ∫ u in (0 : ℝ)..(2 * r₂), κ₀ u ≤
            (b / rx₀) ^ a * (2 * ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) := by
          linarith [hrat hr₁ hr₁b, hrat hr₂ hr₂b]
        calc ((∫ u in (0 : ℝ)..(2 * r₁), κ₀ u) + ∫ u in (0 : ℝ)..(2 * r₂), κ₀ u) /
              (1 - ∫ u in (0 : ℝ)..(2 * r₁), κ₀ u)
            ≤ ((b / rx₀) ^ a * (2 * ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u)) /
                (1 - ∫ u in (0 : ℝ)..(2 * rx₀), κ₀ u) :=
              div_le_div₀ (mul_nonneg (Real.rpow_nonneg
                (div_nonneg (hr₁.le.trans hr₁b) hrx₀_pos.le) _) (mul_nonneg two_pos.le hIx₀_nn))
                h1 (by linarith) (by linarith)
          _ = (b / rx₀) ^ a * q₁ := by
              rw [show q₁ = centerRateQ1 xStar κ₀ x₀ from rfl, centerRateQ1_def]; ring
      have hrzt_a : rzt ≤ (q₁ ^ 2 / rx₀ ^ (2 * a)) * rxt ^ (2 * a + 1) := by
        refine ((hSubs t).2.2.1.trans (mul_le_mul
          (hq_ratio hrxt_pos hryt_pos le_rfl hryt_le_rxt hrxt_le_rx₀)
          hyt_a hryt_pos.le (by positivity))).trans_eq ?_
        rw [Real.div_rpow hrxt_pos.le hrx₀_pos.le,
          show rx₀ ^ (2 * a) = rx₀ ^ a * rx₀ ^ a by
            rw [show (2 : ℝ) * a = a + a by ring, Real.rpow_add hrx₀_pos],
          show rxt ^ (2 * a + 1) = rxt ^ a * rxt ^ (a + 1) by
            rw [show (2 : ℝ) * a + 1 = a + (a + 1) by ring, Real.rpow_add hrxt_pos]]
        ring
      have hryt_a : (ryt / rx₀) ^ a ≤ (q₁ ^ a / rx₀ ^ (a + a ^ 2)) * rxt ^ (a ^ 2 + a) := by
        refine (Real.rpow_le_rpow (div_nonneg hryt_pos.le hrx₀_pos.le)
          (div_le_div_of_nonneg_right hyt_a hrx₀_pos.le) ha₀).trans_eq ?_
        rw [Real.div_rpow (by positivity) hrx₀_pos.le,
          Real.mul_rpow (by positivity) (by positivity),
          Real.div_rpow hq₁_pos.le (by positivity), ← Real.rpow_mul hrx₀_pos.le,
          ← Real.rpow_mul hrxt_pos.le, show a * a = a ^ 2 by ring,
          show (a + 1) * a = a ^ 2 + a by ring, Real.rpow_add hrx₀_pos]; ring
      have hq1_exp : q₁ ^ (a + 3) ≤ q₁ ^ (3 * a + a ^ 2) :=
        Real.rpow_le_rpow_of_exponent_ge hq₁_pos hq₁_lt.le (by nlinarith)
      have hStep := (hSubs t).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right
        (hq_ratio hryt_pos hrzt_pos le_rfl hrzt_le_ryt (hryt_le_rxt.trans hrxt_le_rx₀)) hrzt_pos.le)
      refine (hStep.trans (mul_le_mul (mul_le_mul_of_nonneg_right hryt_a hq₁_pos.le)
        hrzt_a hrzt_pos.le (by positivity))).trans ?_
      rw [show rx₀ ^ (3 * a + a ^ 2) = rx₀ ^ (a + a ^ 2) * rx₀ ^ (2 * a) by
          rw [← Real.rpow_add hrx₀_pos]; congr 1; ring,
        show rxt ^ (1 + 3 * a + a ^ 2) = rxt ^ (a ^ 2 + a) * rxt ^ (2 * a + 1) by
          rw [← Real.rpow_add hrxt_pos]; congr 1; ring]
      have hq_id : q₁ ^ a * q₁ * q₁ ^ 2 = q₁ ^ (a + 3) := by
        rw [show a + 3 = a + (1 + 2) by ring, Real.rpow_add hq₁_pos, Real.rpow_add hq₁_pos,
          Real.rpow_one, show (q₁ ^ (2 : ℝ)) = q₁ ^ (2 : ℕ) by norm_cast]; ring
      calc (((q₁ ^ a / rx₀ ^ (a + a ^ 2)) * rxt ^ (a ^ 2 + a)) * q₁) *
            ((q₁ ^ 2 / rx₀ ^ (2 * a)) * rxt ^ (2 * a + 1))
          = ((q₁ ^ a * q₁ * q₁ ^ 2) / (rx₀ ^ (a + a ^ 2) * rx₀ ^ (2 * a))) *
              (rxt ^ (a ^ 2 + a) * rxt ^ (2 * a + 1)) := by ring
        _ = (q₁ ^ (a + 3) / (rx₀ ^ (a + a ^ 2) * rx₀ ^ (2 * a))) *
              (rxt ^ (a ^ 2 + a) * rxt ^ (2 * a + 1)) := by rw [hq_id]
        _ ≤ (q₁ ^ (3 * a + a ^ 2) / (rx₀ ^ (a + a ^ 2) * rx₀ ^ (2 * a))) *
              (rxt ^ (a ^ 2 + a) * rxt ^ (2 * a + 1)) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq1_exp (by positivity))
              (by positivity)
  exact ⟨hFinite, hFactor, hContract⟩

end CenterWeakAverage

end Papers.arxiv_2203_00240
