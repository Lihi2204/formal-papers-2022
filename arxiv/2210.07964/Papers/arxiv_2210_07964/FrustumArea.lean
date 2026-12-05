module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expression for the exact curved surface area of a frustum of hemiellipsoid,
   through hypergeometric function approach", arXiv:2210.07964 (v1),
   https://arxiv.org/abs/2210.07964. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07964.DefiniteIntegrals
public import Papers.arxiv_2210_07964.Geometry
public import Papers.arxiv_2210_07964.SeriesSplitting

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Curved Surface Area of a Hemiellipsoid Frustum

This module proves the closed-form evaluation of the curved surface area of a frustum of a
triaxial hemiellipsoid $z = c \sqrt{1 - x^2 / a^2 - y^2 / b^2}$ ($a > b > c > 0$) bounded between
horizontal planes $z = h$ and $z = H$ ($0 < h < H < c$) in terms of Appell's $F_2$ and
Srivastava's $F^{(3)}$ hypergeometric functions, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_07964.frustum_convergence_iff`, `frustum_convergence_beta_le_gamma`,
  `frustum_stated_bounds`: convergence-region equivalence, monotonicity across frustum levels, and
  verification of the radial/argument inequalities stated in Theorem 3.1.
* `Papers.arxiv_2210_07964.theorem_3_1_frustumDiff`, `theorem_3_1`,
  `theorem_3_1_of_quartic_bound`: exact closed-form surface area identity on the closed
  convergence region `c^2 γ^2 ≤ b^2 (1 - γ^2)` (equivalently `c^4 ≤ (b^2 + c^2) h^2`).
* `Papers.arxiv_2210_07964.exists_intended_frustum_witness`: non-degenerate intended-domain
  witness jointly inhabiting all hypotheses of `theorem_3_1` with strictly positive area.

## Source correspondence

* Section `\label{T20.3}` of `Frustum.tex` (`arXiv:2210.07964v1`):
  - Convergence domain and parameter bounds (`\label{TH4}`, L360–373):
    `frustum_convergence_iff`, `frustum_convergence_beta_le_gamma`, `frustum_stated_bounds`.
  - Main theorem (`\label{TH4}` / `\label{H12.10}`, L360–373, repaired with the closed
    convergence hypothesis `c^2 γ^2 ≤ b^2 (1 - γ^2)`):
    `theorem_3_1`, `theorem_3_1_frustumDiff`, `theorem_3_1_of_quartic_bound`.
  - Intended-domain non-vacuity and positivity witness (Problem 2 parameters, L556–560):
    `exists_intended_frustum_witness`.

## Formalization Notes

In Theorem 3.1 (`\label{TH4}` / `\label{H12.10}`), the stated inequalities `0 < h < H < c` and
`a > b > c > 0` alone do not guarantee `c^2 γ^2 ≤ b^2 (1 - γ^2)` (equivalently
`c^4 ≤ (b^2 + c^2) h^2`), which is needed for the binomial expansion and Srivastava $F^{(3)}$
convergence on the full frustum; `theorem_3_1` includes this convergence bound explicitly.
-/

public section

namespace Papers.arxiv_2210_07964

open MeasureTheory
open scoped Interval Real Topology

/-! ### 1. Convergence Region Equivalences and Parameter Bounds -/

/-- Equivalence between the radial convergence condition `c ^ 2 * γ ^ 2 ≤ b ^ 2 * (1 - γ ^ 2)`
and the quartic height inequality `c ^ 4 ≤ (b ^ 2 + c ^ 2) * h ^ 2` for `γ = frustumGamma c h`. -/
theorem frustum_convergence_iff {b c h : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hh : 0 ≤ h) (hhc : h ≤ c) :
    c ^ 2 * frustumGamma c h ^ 2 ≤ b ^ 2 * (1 - frustumGamma c h ^ 2) ↔
      c ^ 4 ≤ (b ^ 2 + c ^ 2) * h ^ 2 := by
  have hc2 : (0 : ℝ) < c ^ 2 := sq_pos_of_pos hc
  have hsq : h ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith) hhc
  rw [frustumGamma_sq hc.ne' hsq]
  have h1 : c ^ 2 * (1 - h ^ 2 / c ^ 2) = (c ^ 4 - c ^ 2 * h ^ 2) / c ^ 2 := by
    field_simp [hc.ne']
  have h2 : b ^ 2 * (1 - (1 - h ^ 2 / c ^ 2)) = (b ^ 2 * h ^ 2) / c ^ 2 := by
    field_simp [hc.ne']
    ring
  rw [h1, h2, div_le_div_iff_of_pos_right hc2]
  constructor <;> intro h_ineq <;> linarith

/-- Monotonicity of the closed convergence condition from the outer level `γ = frustumGamma c h`
to the inner level `β = frustumBeta c H` when `0 < h < H < c`. -/
theorem frustum_convergence_beta_le_gamma {b c h H : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < h) (hhH : h < H) (hHc : H < c)
    (hconv : c ^ 2 * frustumGamma c h ^ 2 ≤ b ^ 2 * (1 - frustumGamma c h ^ 2)) :
    c ^ 2 * frustumBeta c H ^ 2 ≤ b ^ 2 * (1 - frustumBeta c H ^ 2) := by
  have hβ_nn : 0 ≤ frustumBeta c H := frustumBeta_nonneg c H
  have hβγ : frustumBeta c H < frustumGamma c h :=
    frustumBeta_lt_frustumGamma hh.le hhH hHc.le
  have hsq_le : frustumBeta c H ^ 2 ≤ frustumGamma c h ^ 2 :=
    pow_le_pow_left₀ hβ_nn hβγ.le 2
  have h1 : c ^ 2 * frustumBeta c H ^ 2 ≤ c ^ 2 * frustumGamma c h ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_le (sq_pos_of_pos hc).le
  have h2 : b ^ 2 * (1 - frustumGamma c h ^ 2) ≤ b ^ 2 * (1 - frustumBeta c H ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_pos_of_pos hb).le
  exact h1.trans (hconv.trans h2)

/-- Verification of the radial ordering and unit-disk argument bounds from the semi-axis and
height inequalities `0 < c < b < a` and `0 < h < H < c` (`Frustum.tex:372`). -/
theorem frustum_stated_bounds {a b c h H : ℝ}
    (hc : 0 < c) (hcb : c < b) (hba : b < a) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    0 < frustumBeta c H ∧ frustumBeta c H < frustumGamma c h ∧ frustumGamma c h < 1 ∧
      |1 - b ^ 2 / a ^ 2| < 1 ∧
      |-c ^ 2 * frustumBeta c H ^ 2 / a ^ 2| < 1 ∧
      |-c ^ 2 * frustumGamma c h ^ 2 / a ^ 2| < 1 := by
  have hb : 0 < b := hc.trans hcb
  have ha : 0 < a := hb.trans hba
  have hH : 0 < H := hh.trans hhH
  have hβ_pos : 0 < frustumBeta c H := frustumBeta_pos hH.le hHc
  have hβγ : frustumBeta c H < frustumGamma c h :=
    frustumBeta_lt_frustumGamma hh.le hhH hHc.le
  have hγ_lt : frustumGamma c h < 1 := frustumGamma_lt_one hc.ne' hh.ne'
  have hβ_lt : frustumBeta c H < 1 := hβγ.trans hγ_lt
  have hx_lt : |1 - b ^ 2 / a ^ 2| < 1 := by
    have h0 : 0 < b ^ 2 / a ^ 2 := div_pos (sq_pos_of_pos hb) (sq_pos_of_pos ha)
    have h1 : b ^ 2 / a ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos ha)).mpr (sq_lt_sq' (by linarith) hba)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hca : c ^ 2 / a ^ 2 < 1 :=
    (div_lt_one (sq_pos_of_pos ha)).mpr (sq_lt_sq' (by linarith) (hcb.trans hba))
  have hβ_arg : |-c ^ 2 * frustumBeta c H ^ 2 / a ^ 2| < 1 := by
    have hnn : 0 ≤ c ^ 2 * frustumBeta c H ^ 2 / a ^ 2 := by positivity
    have hle : c ^ 2 * frustumBeta c H ^ 2 / a ^ 2 ≤ c ^ 2 / a ^ 2 := by
      have hsq : frustumBeta c H ^ 2 ≤ 1 := by nlinarith
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg c) hsq)
        (sq_pos_of_pos ha).le
    rw [show -c ^ 2 * frustumBeta c H ^ 2 / a ^ 2 =
        -(c ^ 2 * frustumBeta c H ^ 2 / a ^ 2) by ring, abs_neg, abs_of_nonneg hnn]
    exact hle.trans_lt hca
  have hγ_arg : |-c ^ 2 * frustumGamma c h ^ 2 / a ^ 2| < 1 := by
    have hnn : 0 ≤ c ^ 2 * frustumGamma c h ^ 2 / a ^ 2 := by positivity
    have hle : c ^ 2 * frustumGamma c h ^ 2 / a ^ 2 ≤ c ^ 2 / a ^ 2 := by
      have hsq : frustumGamma c h ^ 2 ≤ 1 := by nlinarith
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg c) hsq)
        (sq_pos_of_pos ha).le
    rw [show -c ^ 2 * frustumGamma c h ^ 2 / a ^ 2 =
        -(c ^ 2 * frustumGamma c h ^ 2 / a ^ 2) by ring, abs_neg, abs_of_nonneg hnn]
    exact hle.trans_lt hca
  exact ⟨hβ_pos, hβγ, hγ_lt, hx_lt, hβ_arg, hγ_arg⟩

/-! ### 2. Main Theorem: Exact Curved Surface Area of a Hemiellipsoid Frustum -/

private noncomputable def frustumRatio (a b c r θ : ℝ) : ℝ :=
  c ^ 2 * r ^ 2 / (1 - r ^ 2) * (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2)

private noncomputable def frustumSeriesTerm (a b c : ℝ) (k : ℕ) (r θ : ℝ) : ℝ :=
  Ring.choose (1 / 2 : ℝ) k * r * frustumRatio a b c r θ ^ k

private lemma frustumRatio_abs_le_one {a b c β γ r θ : ℝ}
    (hb : 0 < b) (hba : b < a) (hβ_pos : 0 < β) (hγ_lt : γ < 1) (hr : r ∈ Set.Icc β γ)
    (hconv : c ^ 2 * γ ^ 2 ≤ b ^ 2 * (1 - γ ^ 2)) :
    |frustumRatio a b c r θ| ≤ 1 := by
  have ha : 0 < a := hb.trans hba
  have hr_pos : 0 < r := hβ_pos.trans_le hr.1
  have hr_lt : r < 1 := hr.2.trans_lt hγ_lt
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have h1γ : 0 < 1 - γ ^ 2 := by nlinarith [hβ_pos.trans_le (hr.1.trans hr.2)]
  have hnn : 0 ≤ frustumRatio a b c r θ := by
    rw [frustumRatio]
    positivity
  have htrig : Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2 ≤ 1 / b ^ 2 := by
    have ha2 : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hba.le
    have hcos : Real.cos θ ^ 2 / a ^ 2 ≤ Real.cos θ ^ 2 / b ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hb) ha2
    calc
      Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2
          ≤ Real.cos θ ^ 2 / b ^ 2 + Real.sin θ ^ 2 / b ^ 2 := add_le_add hcos le_rfl
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) / b ^ 2 := (add_div _ _ _).symm
      _ = 1 / b ^ 2 := by rw [Real.cos_sq_add_sin_sq]
  have hrad : r ^ 2 / (1 - r ^ 2) ≤ γ ^ 2 / (1 - γ ^ 2) := by
    have hrγ : r ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ hr_pos.le hr.2 2
    have hden : 1 - γ ^ 2 ≤ 1 - r ^ 2 := by linarith
    calc
      r ^ 2 / (1 - r ^ 2) ≤ γ ^ 2 / (1 - r ^ 2) := div_le_div_of_nonneg_right hrγ h1r.le
      _ ≤ γ ^ 2 / (1 - γ ^ 2) := div_le_div_of_nonneg_left (sq_nonneg γ) h1γ hden
  have hmul : c ^ 2 * r ^ 2 / (1 - r ^ 2) ≤ c ^ 2 * γ ^ 2 / (1 - γ ^ 2) := by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hrad (sq_nonneg c)
  have hle : frustumRatio a b c r θ ≤ 1 := by
    rw [frustumRatio]
    calc
      c ^ 2 * r ^ 2 / (1 - r ^ 2) * (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2)
          ≤ (c ^ 2 * γ ^ 2 / (1 - γ ^ 2)) * (1 / b ^ 2) :=
        mul_le_mul hmul htrig (by positivity) (by positivity)
      _ = c ^ 2 * γ ^ 2 / (b ^ 2 * (1 - γ ^ 2)) := by
        rw [div_mul_div_comm, mul_one, mul_comm (1 - γ ^ 2) (b ^ 2)]
      _ ≤ 1 := (div_le_one (mul_pos (sq_pos_of_pos hb) h1γ)).mpr hconv
  exact abs_le.mpr ⟨by linarith, hle⟩

private lemma frustumSeriesTerm_eq_factor (a b c : ℝ) (k : ℕ) (r θ : ℝ) :
    frustumSeriesTerm a b c k r θ =
      (Ring.choose (1 / 2 : ℝ) k * c ^ (2 * k) * (r ^ (2 * k + 1) / (1 - r ^ 2) ^ k)) *
        (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2) ^ k := by
  rw [frustumSeriesTerm, frustumRatio, mul_pow, div_pow, mul_pow,
    ← pow_mul c 2 k, ← pow_mul r 2 k, pow_succ r (2 * k)]
  ring

private lemma frustumSeriesTerm_theta_integral (a b c : ℝ) (hb : 0 < b) (hba : b < a)
    (k : ℕ) (r : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, frustumSeriesTerm a b c k r θ) =
      (Ring.choose (1 / 2 : ℝ) k *
        ((2 * Real.pi * b / a ^ (1 + 2 * k)) *
          ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 (1 - b ^ 2 / a ^ 2)) *
        c ^ (2 * k)) * (r ^ (2 * k + 1) / (1 - r ^ 2) ^ k) := by
  simp_rw [frustumSeriesTerm_eq_factor]
  rw [intervalIntegral.integral_const_mul]
  have hθ := theorem_2_1_real (k : ℝ) hb hba.le
  simp_rw [Real.rpow_natCast] at hθ
  have ha_pow : a ^ (1 + 2 * (k : ℝ)) = a ^ (1 + 2 * k) := by
    rw [show (1 + 2 * (k : ℝ)) = ((1 + 2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [ha_pow] at hθ
  rw [hθ]
  ring

/-- Exact closed-form curved surface area of a hemiellipsoid frustum written via `frustumDiff`
and `frustumAreaTerm` under the closed convergence condition `c^2 γ^2 ≤ b^2 (1 - γ^2)`
(Theorem 3.1, Eq. `H12.10`, `Frustum.tex:360–373`). -/
theorem theorem_3_1_frustumDiff {a b c h H : ℝ}
    (hc : 0 < c) (hcb : c < b) (hba : b < a) (hh : 0 < h) (hhH : h < H) (hHc : H < c)
    (hconv : c ^ 2 * frustumGamma c h ^ 2 ≤ b ^ 2 * (1 - frustumGamma c h ^ 2)) :
    frustumCurvedSurfaceArea a b c h H =
      frustumDiff (frustumAreaTerm a b c) (frustumBeta c H) (frustumGamma c h) := by
  have hb : 0 < b := hc.trans hcb
  have ha : 0 < a := hb.trans hba
  have hH : 0 < H := hh.trans hhH
  let β := frustumBeta c H
  let γ := frustumGamma c h
  have hβ_pos : 0 < β := frustumBeta_pos hH.le hHc
  have hβγ : β < γ := frustumBeta_lt_frustumGamma hh.le hhH hHc.le
  have hγ_pos : 0 < γ := hβ_pos.trans hβγ
  have hγ_lt : γ < 1 := frustumGamma_lt_one hc.ne' hh.ne'
  have hβ_lt : β < 1 := hβγ.trans hγ_lt
  have hconv_β : c ^ 2 * β ^ 2 ≤ b ^ 2 * (1 - β ^ 2) :=
    frustum_convergence_beta_le_gamma hb hc hh hhH hHc hconv
  have h_bound_pt : ∀ (k : ℕ) (r : ℝ), r ∈ Set.Icc β γ → ∀ θ : ℝ,
      ‖frustumSeriesTerm a b c k r θ‖ ≤ γ * |Ring.choose (1 / 2 : ℝ) k| := by
    intro k r hr θ
    have hr_nn : 0 ≤ r := hβ_pos.le.trans hr.1
    have hu : |frustumRatio a b c r θ| ≤ 1 := frustumRatio_abs_le_one hb hba hβ_pos hγ_lt hr hconv
    rw [frustumSeriesTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hr_nn]
    calc
      |Ring.choose (1 / 2 : ℝ) k| * r * |frustumRatio a b c r θ| ^ k
          ≤ |Ring.choose (1 / 2 : ℝ) k| * γ * 1 ^ k := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _))
          (pow_le_pow_left₀ (abs_nonneg _) hu k) (by positivity) (by positivity)
      _ = γ * |Ring.choose (1 / 2 : ℝ) k| := by ring
  have h_sum_inner : ∀ r ∈ Set.Icc β γ,
      HasSum (fun k : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, frustumSeriesTerm a b c k r θ)
        (∫ θ in (-Real.pi)..Real.pi, frustumIntegrand a b c r θ) := by
    intro r hr
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ γ * |Ring.choose (1 / 2 : ℝ) k|) ?_ ?_ ?_ intervalIntegrable_const ?_
    · intro k
      have hcont : Continuous (fun θ : ℝ ↦ frustumSeriesTerm a b c k r θ) := by
        simp only [frustumSeriesTerm, frustumRatio]
        fun_prop
      exact hcont.aestronglyMeasurable
    · intro k
      exact Filter.Eventually.of_forall fun θ _ ↦ h_bound_pt k r hr θ
    · exact Filter.Eventually.of_forall fun _ _ ↦
        Real.summable_abs_ringChoose_one_half.mul_left γ
    · refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      have hu : |frustumRatio a b c r θ| ≤ 1 :=
        frustumRatio_abs_le_one hb hba hβ_pos hγ_lt hr hconv
      have hs := (hasSum_ringChoose_one_half_mul_pow_of_abs_le_one hu).mul_right r
      rw [frustumIntegrand_apply, ← frustumRatio]
      refine hs.congr_fun fun k ↦ ?_
      rw [frustumSeriesTerm]
      ring
  have h_sum_outer :
      HasSum (fun k : ℕ ↦ ∫ r in β..γ, ∫ θ in (-Real.pi)..Real.pi, frustumSeriesTerm a b c k r θ)
        (∫ r in β..γ, ∫ θ in (-Real.pi)..Real.pi, frustumIntegrand a b c r θ) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ (2 * Real.pi * γ) * |Ring.choose (1 / 2 : ℝ) k|) ?_ ?_ ?_
      intervalIntegrable_const ?_
    · intro k
      have hcont : ContinuousOn
          (fun r : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi, frustumSeriesTerm a b c k r θ)
          (Set.Icc β γ) := by
        have hfn : (fun r : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi, frustumSeriesTerm a b c k r θ) =
            fun r : ℝ ↦ (Ring.choose (1 / 2 : ℝ) k *
              ((2 * Real.pi * b / a ^ (1 + 2 * k)) *
                ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 (1 - b ^ 2 / a ^ 2)) *
              c ^ (2 * k)) * (r ^ (2 * k + 1) / (1 - r ^ 2) ^ k) :=
          funext (frustumSeriesTerm_theta_integral a b c hb hba k)
        rw [hfn]
        refine ContinuousOn.mul continuousOn_const
          (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
        intro r hr
        have hr_pos : 0 < r := hβ_pos.trans_le hr.1
        have hr_lt : r < 1 := hr.2.trans_lt hγ_lt
        exact pow_ne_zero k (by nlinarith)
      rw [Set.uIoc_of_le hβγ.le]
      exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro k
      refine Filter.Eventually.of_forall fun r hr ↦ ?_
      rw [Set.uIoc_of_le hβγ.le] at hr
      have hr_icc : r ∈ Set.Icc β γ := Set.Ioc_subset_Icc_self hr
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -Real.pi) (b := Real.pi) (C := γ * |Ring.choose (1 / 2 : ℝ) k|)
        (f := fun θ ↦ frustumSeriesTerm a b c k r θ)
        (fun θ _ ↦ h_bound_pt k r hr_icc θ)
      have hpi : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
        rw [show Real.pi - (-Real.pi) = 2 * Real.pi by ring, abs_of_pos (by positivity)]
      rw [hpi] at hle
      exact hle.trans_eq (by ring)
    · exact Filter.Eventually.of_forall fun _ _ ↦
        Real.summable_abs_ringChoose_one_half.mul_left (2 * Real.pi * γ)
    · refine Filter.Eventually.of_forall fun r hr ↦ ?_
      rw [Set.uIoc_of_le hβγ.le] at hr
      exact h_sum_inner r (Set.Ioc_subset_Icc_self hr)
  let T : ℝ → ℕ → ℝ := fun r k ↦ (a * b) * Ring.choose (1 / 2 : ℝ) k *
    ((2 * Real.pi * b / a ^ (1 + 2 * k)) *
      ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 (1 - b ^ 2 / a ^ 2)) *
    (c ^ (2 * k) * (r ^ (2 + 2 * k) / (2 * (1 + (k : ℝ))) *
      ordinaryHypergeometric (k : ℝ) (1 + (k : ℝ)) (2 + (k : ℝ)) (r ^ 2)))
  have h_area_sum : HasSum (fun k : ℕ ↦ T γ k - T β k) (frustumCurvedSurfaceArea a b c h H) := by
    have hmul := h_sum_outer.mul_left (a * b)
    rw [← frustumCurvedSurfaceArea_eq_polar_integral_swap ha hb hc hh hhH hHc] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    have h_inner_fn : (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, frustumSeriesTerm a b c k r θ) =
        fun r ↦ (Ring.choose (1 / 2 : ℝ) k *
          ((2 * Real.pi * b / a ^ (1 + 2 * k)) *
            ordinaryHypergeometric (1 / 2 : ℝ) (1 + (k : ℝ)) 1 (1 - b ^ 2 / a ^ 2)) *
          c ^ (2 * k)) * (r ^ (2 * k + 1) / (1 - r ^ 2) ^ k) :=
      funext (frustumSeriesTerm_theta_integral a b c hb hba k)
    rw [h_inner_fn, intervalIntegral.integral_const_mul]
    have hr_int := theorem_2_3_real (k : ℝ) hβ_pos hβγ hγ_lt (fun n ↦ by positivity)
    have hpow_num : (fun r : ℝ ↦ r ^ (2 * (k : ℝ) + 1) / (1 - r ^ 2) ^ (k : ℝ)) =
        fun r : ℝ ↦ r ^ (2 * k + 1) / (1 - r ^ 2) ^ k := by
      funext r
      rw [show 2 * (k : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, Real.rpow_natCast]
    have hpow_γ : γ ^ (2 + 2 * (k : ℝ)) = γ ^ (2 + 2 * k) := by
      rw [show 2 + 2 * (k : ℝ) = ((2 + 2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hpow_β : β ^ (2 + 2 * (k : ℝ)) = β ^ (2 + 2 * k) := by
      rw [show 2 + 2 * (k : ℝ) = ((2 + 2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hpow_num, hpow_γ, hpow_β] at hr_int
    rw [hr_int]
    dsimp only [T]
    ring
  have hγ_summable : Summable (T γ) :=
    summable_frustum_binom_term a b c γ ha hb hba hc hγ_pos hγ_lt hconv
  have hβ_summable : Summable (T β) :=
    summable_frustum_binom_term a b c β ha hb hba hc hβ_pos hβ_lt hconv_β
  have h_diff_sum := hγ_summable.hasSum.sub hβ_summable.hasSum
  have h_eq_tsum : frustumCurvedSurfaceArea a b c h H = (∑' k : ℕ, T γ k) - ∑' k : ℕ, T β k := by
    rw [← h_area_sum.tsum_eq, h_diff_sum.tsum_eq]
  have hγ_eval : ∑' k : ℕ, T γ k = frustumAreaTerm a b c γ := by
    rw [frustumAreaTerm_apply]
    exact appell_add_srivastava_frustum_eval a b c γ ha hb hba hc hγ_pos hγ_lt hconv
  have hβ_eval : ∑' k : ℕ, T β k = frustumAreaTerm a b c β := by
    rw [frustumAreaTerm_apply]
    exact appell_add_srivastava_frustum_eval a b c β ha hb hba hc hβ_pos hβ_lt hconv_β
  rw [h_eq_tsum, hγ_eval, hβ_eval, frustumDiff_apply]

/-- Exact closed-form curved surface area of a hemiellipsoid frustum in terms of Appell's $F_2$
and Srivastava's $F^{(3)}$ under the closed convergence condition `c^2 γ^2 ≤ b^2 (1 - γ^2)`
(Theorem 3.1, Eq. `H12.10`, `Frustum.tex:360–373`). -/
theorem theorem_3_1 {a b c h H : ℝ}
    (hc : 0 < c) (hcb : c < b) (hba : b < a) (hh : 0 < h) (hhH : h < H) (hHc : H < c)
    (hconv : c ^ 2 * frustumGamma c h ^ 2 ≤ b ^ 2 * (1 - frustumGamma c h ^ 2)) :
    let β := frustumBeta c H
    let γ := frustumGamma c h
    frustumCurvedSurfaceArea a b c h H =
      (b ^ 2 * γ ^ 2 * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2
            (1 - b ^ 2 / a ^ 2) (-c ^ 2 * γ ^ 2 / a ^ 2) +
        b ^ 2 * c ^ 2 * γ ^ 6 * Real.pi / (6 * a ^ 2) *
          Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2]
            (1 - b ^ 2 / a ^ 2) (γ ^ 2) (-c ^ 2 * γ ^ 2 / a ^ 2)) -
      (b ^ 2 * β ^ 2 * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2
            (1 - b ^ 2 / a ^ 2) (-c ^ 2 * β ^ 2 / a ^ 2) +
        b ^ 2 * c ^ 2 * β ^ 6 * Real.pi / (6 * a ^ 2) *
          Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2]
            (1 - b ^ 2 / a ^ 2) (β ^ 2) (-c ^ 2 * β ^ 2 / a ^ 2)) := by
  dsimp only
  rw [theorem_3_1_frustumDiff hc hcb hba hh hhH hHc hconv, frustumDiff_apply,
    frustumAreaTerm_apply, frustumAreaTerm_apply,
    frustumSrivastavaF3_apply, frustumSrivastavaF3_apply]

/-- Closed-form curved surface area of a hemiellipsoid frustum assuming the equivalent quartic
height convergence bound `c ^ 4 ≤ (b ^ 2 + c ^ 2) * h ^ 2`. -/
theorem theorem_3_1_of_quartic_bound {a b c h H : ℝ}
    (hc : 0 < c) (hcb : c < b) (hba : b < a) (hh : 0 < h) (hhH : h < H) (hHc : H < c)
    (hconv : c ^ 4 ≤ (b ^ 2 + c ^ 2) * h ^ 2) :
    let β := frustumBeta c H
    let γ := frustumGamma c h
    frustumCurvedSurfaceArea a b c h H =
      (b ^ 2 * γ ^ 2 * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2
            (1 - b ^ 2 / a ^ 2) (-c ^ 2 * γ ^ 2 / a ^ 2) +
        b ^ 2 * c ^ 2 * γ ^ 6 * Real.pi / (6 * a ^ 2) *
          Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2]
            (1 - b ^ 2 / a ^ 2) (γ ^ 2) (-c ^ 2 * γ ^ 2 / a ^ 2)) -
      (b ^ 2 * β ^ 2 * Real.pi *
          Hypergeometric.appellF2 1 (1 / 2) (-1 / 2) 1 2
            (1 - b ^ 2 / a ^ 2) (-c ^ 2 * β ^ 2 / a ^ 2) +
        b ^ 2 * c ^ 2 * β ^ 6 * Real.pi / (6 * a ^ 2) *
          Hypergeometric.srivastavaF3 (![] : Fin 0 → ℝ) ![] ![2, 3] ![2] ![1 / 2] ![1]
            ![1 / 2] ![] ![] ![4] ![] ![1] ![2] ![2, 2]
            (1 - b ^ 2 / a ^ 2) (β ^ 2) (-c ^ 2 * β ^ 2 / a ^ 2)) :=
  theorem_3_1 hc hcb hba hh hhH hHc
    ((frustum_convergence_iff (hc.trans hcb) hc hh.le (hhH.le.trans hHc.le)).mpr hconv)

/-! ### 3. Joint Non-Vacuity and Positivity Witness -/

/-- Explicit non-degenerate triaxial hemiellipsoid frustum (`a = 5`, `b = 3`, `c = 2`, `h = 6 / 5`,
`H = √(91 / 25)`) simultaneously satisfying all hypotheses of `theorem_3_1` together with strict
positivity of `frustumCurvedSurfaceArea`. -/
theorem exists_intended_frustum_witness :
    ∃ a b c h H : ℝ,
      0 < c ∧ c < b ∧ b < a ∧ 0 < h ∧ h < H ∧ H < c ∧
      c ^ 2 * frustumGamma c h ^ 2 ≤ b ^ 2 * (1 - frustumGamma c h ^ 2) ∧
      0 < frustumCurvedSurfaceArea a b c h H := by
  refine ⟨5, 3, 2, 6 / 5, Real.sqrt (91 / 25), by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · rw [frustum_convergence_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · exact frustumCurvedSurfaceArea_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
      (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)

end Papers.arxiv_2210_07964
