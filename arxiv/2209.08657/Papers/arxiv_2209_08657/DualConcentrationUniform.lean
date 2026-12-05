module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v1), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2209_08657.DualConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Uniform Quadratic Lower Bound, Non-Vacuity Witness, and Source Counterexamples

Uniform quadratic lower bound over `omegaP d_under rbar` with logarithmic grid-depth estimate
(Proposition Q4 / 4.8 and Lemma A.9), Matrix Chernoff specialization for `IsRegenerativeOLP`, a
jointly satisfiable `Uniform[-1, 1]` non-vacuity instance, and counterexamples refuting the
verbatim paper concentration bounds for Owen Shen, *Online Regenerative Learning*
(`arXiv:2209.08657v1`).

## Main declarations
- Grid & uniform lower bound: `dualConcGridRatio`, `dualConcGridDepth`, `dualConcDepthCoeff`,
  `dualConcGridRatio_bounds`, `one_le_dualConcGridDepth`, `four_le_dualConcDepthCoeff`,
  `two_mul_dualConcGridDepth_le`, `prop_Q4_uniform_quadratic_lower_bad`,
  `prop_Q4_uniform_quadratic_lower`, `isRegenerativeOLP_matrixChernoff`.
- Non-vacuity & verbatim refutations: `exists_isRegenerativeOLP_uniform`,
  `not_prop_Q3_verbatim`, `not_prop_410_verbatim`, `not_prop_Q4_verbatim`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2209.08657v1`):
- Proposition `\ref{Q4}` / `\label{4.8}` (L537–552, L1327–1432) and Lemma `\ref{A 9}`
  (L1794–1804): `prop_Q4_uniform_quadratic_lower`, `not_prop_Q4_verbatim`.
- Counterexamples for verbatim Propositions `\ref{Q3}` / `\ref{4.10}` / `\ref{Q4}`:
  `not_prop_Q3_verbatim`, `not_prop_410_verbatim`, `not_prop_Q4_verbatim` (while repaired
  Proposition L1353 is proved in `DualConcentration.lean` as `prop_L1353_secondOrder_conc`).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 4. Proposition Q4: Uniform Quadratic Lower Bound and Matrix Chernoff -/

section PropQ4

private def dualConcDeltaScale (lamDens lamMin muDens abar : ℝ) : ℝ :=
  8 * abar + 1 + lamDens * lamMin / 8 +
    9 * (4 * muDens) ^ 2 * abar ^ 4 / (lamDens * lamMin) + 4 * muDens * abar ^ 2

private lemma dualConcDeltaScale_pos {lamDens lamMin muDens abar : ℝ}
    (hl : 0 < lamDens) (hlmin : 0 < lamMin) (hmu : 0 ≤ muDens) (ha : 0 ≤ abar) :
    0 < dualConcDeltaScale lamDens lamMin muDens abar := by
  dsimp only [dualConcDeltaScale]; positivity

/-- Grid contraction ratio `q ∈ [4/5, 1)` ensuring `(1 - q) / q ≤ 1 / 4` and
`256 * muDens * abar ^ 2 * ((1 - q) / q) ≤ lamDens * lamMin`. -/
def dualConcGridRatio (lamDens lamMin muDens abar : ℝ) : ℝ :=
  max (4 / 5) (1 - lamDens * lamMin / (320 * muDens * abar ^ 2 + lamDens * lamMin))

/-- Logarithmic grid depth `N ≥ 1` for the uniform quadratic lower bound in Proposition Q4. -/
def dualConcGridDepth (d_under rbar lamDens lamMin muDens abar ε : ℝ) (m : ℕ) : ℕ :=
  let q := dualConcGridRatio lamDens lamMin muDens abar
  let scale := dualConcDeltaScale lamDens lamMin muDens abar
  let eps' := q / (1 + q) * ε
  Nat.ceil (Real.log (2 * eps' / (scale * Real.sqrt m * (rbar / d_under))) / Real.log q) + 1

/-- Parameter-only grid depth prefactor `c₀ ≥ 4` (independent of `m, n, ε`). -/
def dualConcDepthCoeff (d_under rbar lamDens lamMin muDens abar : ℝ) : ℝ :=
  let q := dualConcGridRatio lamDens lamMin muDens abar
  let scale := dualConcDeltaScale lamDens lamMin muDens abar
  4 + 2 * (max (Real.log (scale * (rbar / d_under) * (1 + q) / (2 * q))) 0 + 1) / (1 - q)

theorem dualConcGridRatio_bounds {lamDens lamMin muDens abar : ℝ}
    (hl : 0 < lamDens) (hlmin : 0 < lamMin) (hmu : 0 ≤ muDens) :
    let q := dualConcGridRatio lamDens lamMin muDens abar
    4 / 5 ≤ q ∧ q < 1 ∧ (1 - q) / q ≤ 1 / 4 ∧
      256 * muDens * abar ^ 2 * ((1 - q) / q) ≤ lamDens * lamMin := by
  intro q
  have hden : 0 < 320 * muDens * abar ^ 2 + lamDens * lamMin := by positivity
  have hq45 : (4 : ℝ) / 5 ≤ q := le_max_left _ _
  have hq1 : q < 1 := max_lt (by norm_num) (by linarith [div_pos (mul_pos hl hlmin) hden])
  have hq_ge : 1 - lamDens * lamMin / (320 * muDens * abar ^ 2 + lamDens * lamMin) ≤ q :=
    le_max_right _ _
  have h1q : 1 - q ≤ lamDens * lamMin / (320 * muDens * abar ^ 2 + lamDens * lamMin) := by linarith
  have hdiv : (1 - q) / q ≤ (5 / 4) * (1 - q) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [sub_nonneg.mpr hq1.le]
  refine ⟨hq45, hq1, (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith), ?_⟩
  calc 256 * muDens * abar ^ 2 * ((1 - q) / q)
      ≤ 320 * muDens * abar ^ 2 * (1 - q) := by
        linarith [mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 256 * muDens * abar ^ 2)]
    _ ≤ (320 * muDens * abar ^ 2 + lamDens * lamMin) * (1 - q) :=
        mul_le_mul_of_nonneg_right (by linarith [mul_pos hl hlmin]) (sub_nonneg.mpr hq1.le)
    _ ≤ lamDens * lamMin :=
        (mul_le_mul_of_nonneg_left h1q hden.le).trans_eq (mul_div_cancel₀ _ hden.ne')

theorem one_le_dualConcGridDepth (d_under rbar lamDens lamMin muDens abar ε : ℝ) (m : ℕ) :
    1 ≤ dualConcGridDepth d_under rbar lamDens lamMin muDens abar ε m := Nat.le_add_left 1 _

theorem four_le_dualConcDepthCoeff {d_under rbar lamDens lamMin muDens abar : ℝ}
    (hl : 0 < lamDens) (hlmin : 0 < lamMin) (hmu : 0 ≤ muDens) :
    4 ≤ dualConcDepthCoeff d_under rbar lamDens lamMin muDens abar := by
  have h1q := sub_pos.mpr (dualConcGridRatio_bounds (abar := abar) hl hlmin hmu).2.1
  dsimp only [dualConcDepthCoeff]
  set q := dualConcGridRatio lamDens lamMin muDens abar
  set s := dualConcDeltaScale lamDens lamMin muDens abar
  have hnn : 0 ≤ max (Real.log (s * (rbar / d_under) * (1 + q) / (2 * q))) 0 + 1 := by
    linarith [le_max_right (Real.log (s * (rbar / d_under) * (1 + q) / (2 * q))) 0]
  linarith [div_nonneg (mul_nonneg zero_le_two hnn) h1q.le]

theorem two_mul_dualConcGridDepth_le {d_under rbar lamDens lamMin muDens abar ε : ℝ} {m : ℕ}
    (hd : 0 < d_under) (hr : 0 < rbar) (hl : 0 < lamDens) (hlmin : 0 < lamMin)
    (hmu : 0 ≤ muDens) (ha : 0 ≤ abar) (hε : 0 < ε) :
    2 * (dualConcGridDepth d_under rbar lamDens lamMin muDens abar ε m : ℝ) ≤
      dualConcDepthCoeff d_under rbar lamDens lamMin muDens abar *
        (1 + max (Real.log (Real.sqrt m / ε)) 0) := by
  set q := dualConcGridRatio lamDens lamMin muDens abar
  set scale := dualConcDeltaScale lamDens lamMin muDens abar
  set A : ℝ := scale * (rbar / d_under) * (1 + q) / (2 * q)
  obtain ⟨hq45, hq1, _, _⟩ := dualConcGridRatio_bounds (abar := abar) hl hlmin hmu
  have hq0 : 0 < q := by linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hscale : 0 < scale := dualConcDeltaScale_pos hl hlmin hmu ha
  have hA : 0 < A := by dsimp only [A]; positivity
  set L : ℝ := max (Real.log A) 0; set M : ℝ := max (Real.log (Real.sqrt m / ε)) 0
  have hL : 0 ≤ L := le_max_right _ _; have hM : 0 ≤ M := le_max_right _ _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [dualConcGridDepth, Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_mul, div_zero,
      Real.log_zero, zero_div, Nat.ceil_zero, zero_add, Nat.cast_one, mul_one]
    nlinarith [four_le_dualConcDepthCoeff (d_under := d_under) (rbar := rbar) (abar := abar)
      hl hlmin hmu]
  · have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
    have harg_eq : scale * Real.sqrt m * (rbar / d_under) / (2 * (q / (1 + q) * ε)) =
        A * (Real.sqrt m / ε) := by
      dsimp only [A]; field_simp [hq0.ne', (by linarith : 1 + q ≠ 0), hε.ne']
    have hdepth : (dualConcGridDepth d_under rbar lamDens lamMin muDens abar ε m : ℝ) ≤
        max 0 (Real.log (A * (Real.sqrt m / ε)) / (1 - q)) + 2 := by
      dsimp only [dualConcGridDepth]; push_cast
      set t := Real.log (2 * (q / (1 + q) * ε) / (scale * Real.sqrt m * (rbar / d_under))) /
        Real.log q
      by_cases ht : t ≤ 0
      · rw [Nat.ceil_eq_zero.mpr ht]; push_cast
        linarith [le_max_left 0 (Real.log (A * (Real.sqrt m / ε)) / (1 - q))]
      · have ht_pos : 0 < t := lt_of_not_ge ht
        have hratio_eq : t = Real.log (A * (Real.sqrt m / ε)) / (-Real.log q) := by
          dsimp only [t]; rw [← harg_eq, ← inv_div (2 * (q / (1 + q) * ε)), Real.log_inv,
            neg_div_neg_eq]
        have hlog_nn : 0 ≤ Real.log (A * (Real.sqrt m / ε)) := by
          have h := mul_nonneg ht_pos.le (neg_pos.mpr hlogq_neg).le
          rwa [hratio_eq, div_mul_cancel₀ _ (neg_pos.mpr hlogq_neg).ne'] at h
        have hdiv_le := div_le_div_of_nonneg_left hlog_nn h1q
          (by linarith [Real.log_le_sub_one_of_pos hq0] : 1 - q ≤ -Real.log q)
        linarith [Nat.ceil_lt_add_one ht_pos.le,
          le_max_right 0 (Real.log (A * (Real.sqrt m / ε)) / (1 - q))]
    have hlog_le : Real.log (A * (Real.sqrt m / ε)) ≤ L + M := by
      rw [Real.log_mul hA.ne' (div_pos hsm_pos hε).ne']
      exact add_le_add (le_max_left _ _) (le_max_left _ _)
    have hmax_le : max 0 (Real.log (A * (Real.sqrt m / ε)) / (1 - q)) ≤ (L + M) / (1 - q) :=
      max_le (div_nonneg (add_nonneg hL hM) h1q.le) (div_le_div_of_nonneg_right hlog_le h1q.le)
    have h2N : 2 * (dualConcGridDepth d_under rbar lamDens lamMin muDens abar ε m : ℝ) ≤
        4 + 2 * (L + M) / (1 - q) := by
      linarith [show 2 * (L + M) / (1 - q) = 2 * ((L + M) / (1 - q)) by ring]
    have hcoeff_ge : 2 / (1 - q) ≤ dualConcDepthCoeff d_under rbar lamDens lamMin muDens abar := by
      change 2 / (1 - q) ≤ 4 + 2 * (L + 1) / (1 - q)
      linarith [div_le_div_of_nonneg_right (by linarith : (2 : ℝ) ≤ 2 * (L + 1)) h1q.le]
    have hmul_eq : dualConcDepthCoeff d_under rbar lamDens lamMin muDens abar * (1 + M) =
        (4 + 2 * (L + 1) / (1 - q)) +
          dualConcDepthCoeff d_under rbar lamDens lamMin muDens abar * M := by
      dsimp only [dualConcDepthCoeff]; change (4 + 2 * (L + 1) / (1 - q)) * (1 + M) = _; ring
    rw [hmul_eq]
    have h2L_le : 4 + 2 * L / (1 - q) ≤ 4 + 2 * (L + 1) / (1 - q) := by
      have : 0 ≤ 2 / (1 - q) := by positivity
      linarith [show 2 * (L + 1) / (1 - q) = 2 * L / (1 - q) + 2 / (1 - q) by ring]
    nlinarith [mul_le_mul_of_nonneg_right hcoeff_ge hM,
      show 4 + 2 * (L + M) / (1 - q) = 4 + 2 * L / (1 - q) + (2 / (1 - q)) * M by ring]

private lemma dualConc_delta_le {d_under rbar lamDens lamMin muDens abar ε : ℝ} {m : ℕ}
    (hd : 0 < d_under) (hr : 0 < rbar) (hl : 0 < lamDens) (hlmin : 0 < lamMin)
    (hmu : 0 ≤ muDens) (ha : 0 ≤ abar) (hε : 0 < ε) :
    let q := dualConcGridRatio lamDens lamMin muDens abar
    let N := dualConcGridDepth d_under rbar lamDens lamMin muDens abar ε m
    let δ := ((1 + q) / q) * (Real.sqrt m * (q ^ (N - 1) * (rbar / d_under) / 2))
    8 * abar * δ ≤ ε ∧
      (lamDens * lamMin / 8 + 9 * (4 * muDens) ^ 2 * abar ^ 4 / (lamDens * lamMin) +
        4 * muDens * abar ^ 2) * δ ^ 2 ≤ ε ^ 2 / 2 := by
  intro q N δ
  obtain ⟨hq45, hq1, _, _⟩ := dualConcGridRatio_bounds (abar := abar) hl hlmin hmu
  have hq0 : 0 < q := by linarith
  have h1pq : 0 < 1 + q := by linarith
  set scale := dualConcDeltaScale lamDens lamMin muDens abar
  have hscale : 0 < scale := dualConcDeltaScale_pos hl hlmin hmu ha
  set R : ℝ := rbar / d_under; have hR : 0 < R := div_pos hr hd
  set δ₀ : ℝ := Real.sqrt m * (q ^ (N - 1) * R / 2)
  have hδ_nn : 0 ≤ δ := by positivity
  have hKδ₀ : scale * δ₀ ≤ q / (1 + q) * ε := by
    by_cases hm : m = 0
    · simp only [δ₀, hm, Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_mul]
      positivity
    · have hmR_pos : 0 < Real.sqrt m * R :=
        mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))) hR
      let target : ℝ := 2 * (q / (1 + q) * ε) / (scale * Real.sqrt m * R)
      have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
      have hmul_log : ((N - 1 : ℕ) : ℝ) * Real.log q ≤ Real.log target := by
        rw [show N - 1 = Nat.ceil (Real.log target / Real.log q) from Nat.add_sub_cancel _ 1]
        have h := mul_le_mul_of_nonpos_right (Nat.le_ceil (Real.log target / Real.log q))
          hlogq_neg.le
        rwa [div_mul_cancel₀ _ hlogq_neg.ne] at h
      have hpow : q ^ (N - 1) ≤ target := by
        rw [← Real.rpow_natCast q (N - 1), Real.rpow_def_of_pos hq0, mul_comm (Real.log q)]
        exact (Real.exp_le_exp.mpr hmul_log).trans_eq (Real.exp_log (by dsimp [target]; positivity))
      have hδ₀_le : δ₀ ≤ Real.sqrt m * (target * R / 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow hR.le) zero_le_two) (Real.sqrt_nonneg m)
      refine (mul_le_mul_of_nonneg_left hδ₀_le hscale.le).trans_eq ?_
      dsimp only [target]; field_simp [hscale.ne', hmR_pos.ne', h1pq.ne']
  have hKδ : scale * δ ≤ ε := by
    rw [show scale * δ = ((1 + q) / q) * (scale * δ₀) by dsimp only [δ, δ₀]; ring]
    exact (mul_le_mul_of_nonneg_left hKδ₀ (by positivity)).trans_eq
      (by field_simp [hq0.ne', h1pq.ne'])
  let M : ℝ := lamDens * lamMin / 8 +
    9 * (4 * muDens) ^ 2 * abar ^ 4 / (lamDens * lamMin) + 4 * muDens * abar ^ 2
  have hM_nn : 0 ≤ M := by positivity
  have h2M_le : 2 * M ≤ scale ^ 2 :=
    (by nlinarith [sq_nonneg M] : 2 * M ≤ (1 + M) ^ 2).trans
      (sq_le_sq' (by linarith) (by dsimp only [scale, dualConcDeltaScale, M]; linarith))
  have hM_sq : M * δ ^ 2 ≤ (scale * δ) ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_right (by linarith : M ≤ scale ^ 2 / 2) (sq_nonneg δ)).trans_eq (by ring)
  have hsq : (scale * δ) ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith [mul_nonneg hscale.le hδ_nn]) hKδ
  refine ⟨(mul_le_mul_of_nonneg_right (by dsimp [scale, dualConcDeltaScale, M] at *; linarith)
    hδ_nn).trans hKδ, hM_sq.trans (by linarith)⟩

private lemma dualConc_scalar_step
    {d d_c ρ η δ eps lamDens lamMin muDens abar : ℝ}
    (hl : 0 < lamDens) (hlmin : 0 < lamMin) (hmu : 0 ≤ muDens)
    (habar : 0 ≤ abar) (heps : 0 ≤ eps)
    (hdc0 : 0 ≤ d_c) (hρ0 : 0 ≤ ρ) (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ) (hη_q : η ≤ 1 / 4)
    (hη_mu : 256 * muDens * abar ^ 2 * η ≤ lamDens * lamMin) (hδ_eps : 8 * abar * δ ≤ eps)
    (hδ_quad : (lamDens * lamMin / 8 + 9 * (4 * muDens) ^ 2 * abar ^ 4 / (lamDens * lamMin) +
      4 * muDens * abar ^ 2) * δ ^ 2 ≤ eps ^ 2 / 2)
    (hρ_le : ρ ≤ η * d_c + δ) (hd_le : d ≤ (1 + η) * d_c + δ) (hdc_le : (1 - η) * d_c ≤ d + δ) :
    -eps ^ 2 - 2 * eps * abar * d + (lamDens * lamMin / 32) * d ^ 2 ≤
      (lamDens * lamMin / 4) * d_c ^ 2 - eps * abar * d_c -
        (4 * muDens * abar ^ 2 * (d_c + ρ) * ρ + 2 * eps * abar * ρ) := by
  have hlin_eps : eps * abar * d_c + 2 * eps * abar * ρ ≤ 2 * eps * abar * d + eps ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show d_c + 2 * ρ ≤ 2 * d + 4 * δ by nlinarith)
      (mul_nonneg heps habar), mul_le_mul_of_nonneg_left hδ_eps heps]
  have hquad_mu : 4 * muDens * abar ^ 2 * (d_c + ρ) * ρ ≤ (lamDens * lamMin / 8) * d_c ^ 2 +
      (9 * (4 * muDens) ^ 2 * abar ^ 4 / (lamDens * lamMin) + 4 * muDens * abar ^ 2) * δ ^ 2 := by
    have hprod_le : (d_c + ρ) * ρ ≤ (5 / 4) * η * d_c ^ 2 + (3 / 2) * d_c * δ + δ ^ 2 := by
      nlinarith [mul_le_mul (by linarith : d_c + ρ ≤ (1 + η) * d_c + δ) hρ_le hρ0 (by positivity),
        mul_nonneg hη0 (sq_nonneg d_c), mul_nonneg hdc0 hδ0]
    have hmu_prod := mul_le_mul_of_nonneg_left hprod_le
      (show 0 ≤ 4 * muDens * abar ^ 2 by positivity)
    have h54 : 4 * muDens * abar ^ 2 * ((5 / 4) * η * d_c ^ 2) ≤
        (lamDens * lamMin / 16) * d_c ^ 2 := by
      nlinarith [sq_nonneg d_c,
        show (5 / 4) * (4 * muDens * abar ^ 2 * η) ≤ lamDens * lamMin / 16 by nlinarith]
    have hyoung : (3 / 2) * (4 * muDens) * abar ^ 2 * d_c * δ ≤ (lamDens * lamMin / 16) * d_c ^ 2 +
        (9 * (4 * muDens) ^ 2 * abar ^ 4 / (lamDens * lamMin)) * δ ^ 2 := by
      have hdiv : 0 ≤ (lamDens * lamMin * d_c - 12 * (4 * muDens) * abar ^ 2 * δ) ^ 2 /
          (16 * (lamDens * lamMin)) := by positivity
      linarith [show (lamDens * lamMin * d_c - 12 * (4 * muDens) * abar ^ 2 * δ) ^ 2 /
          (16 * (lamDens * lamMin)) = (lamDens * lamMin / 16) * d_c ^ 2 +
          (9 * (4 * muDens) ^ 2 * abar ^ 4 / (lamDens * lamMin)) * δ ^ 2 -
          (3 / 2) * (4 * muDens) * abar ^ 2 * d_c * δ by field_simp [(mul_pos hl hlmin).ne']; ring]
    linarith
  have hdc_sq : (lamDens * lamMin / 32) * d ^ 2 - (lamDens * lamMin / 8) * δ ^ 2 ≤
      (lamDens * lamMin / 8) * d_c ^ 2 := by
    have h1 : d ^ 2 ≤ ((1 + η) * d_c + δ) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg (by linarith : 0 ≤ 1 + η) hdc0, hδ0]) hd_le
    have hsq1 : (1 + η) ^ 2 ≤ 25 / 16 := by nlinarith
    have hd_sq_le : d ^ 2 ≤ 2 * (25 / 16) * d_c ^ 2 + 2 * δ ^ 2 := by
      nlinarith [sq_nonneg ((1 + η) * d_c - δ), sq_nonneg d_c]
    nlinarith [(mul_pos hl hlmin).le]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m T : ℕ} {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
  {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}

/-- **Proposition Q4 (measurable good event & grid-depth bound)**: provides a `MeasurableSet`
good event `G` on which the uniform quadratic lower bound holds over `omegaP d_under rbar`, with
complement probability bounded by `2 e² (2N)^m exp(-n ε² / T²)` and
`2N ≤ c₀ (1 + max (log (√m / ε)) 0)` matching `integral_min_one_exp_mul_log_pow_le`. -/
theorem prop_Q4_uniform_quadratic_lower_bad
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let N := dualConcGridDepth d_under rbar lamDens lamMin muDens abar ε m
    let c₀ := dualConcDepthCoeff d_under rbar lamDens lamMin muDens abar
    ∃ G : Set Ω, MeasurableSet G ∧
      G ⊆ {ω | ∀ p ∈ omegaP d_under rbar,
        -ε ^ 2 - 2 * ε * abar * ‖pStar - p‖ + (lamDens * lamMin / 32) * ‖pStar - p‖ ^ 2 ≤
          (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
            secondOrderKernel (P.value t ω).1 p pStar (P.value t ω).2} ∧
      μ.real Gᶜ ≤ 2 * Real.exp 2 * (2 * (N : ℝ)) ^ m *
        Real.exp (-(n : ℝ) * ε ^ 2 / (T : ℝ) ^ 2) ∧
      2 * (N : ℝ) ≤ c₀ * (1 + max (Real.log (Real.sqrt m / ε)) 0) := by
  classical
  intro N c₀
  set R : ℝ := rbar / d_under; set q : ℝ := dualConcGridRatio lamDens lamMin muDens abar
  obtain ⟨hq45, hq1, hη_quarter, hη_mu⟩ :=
    dualConcGridRatio_bounds (abar := abar) hOLP.hlamDens_pos hOLP.hlamMin_pos hOLP.hmuDens_pos.le
  have hq0 : 0 < q := by linarith
  have h1pq : 0 < 1 + q := by linarith
  have hR_nn : 0 ≤ R := (div_pos hOLP.hrbar_pos hOLP.hd_under_pos).le
  have hN1 : 1 ≤ N := one_le_dualConcGridDepth d_under rbar lamDens lamMin muDens abar ε m
  let E1 (p_rep : EuclideanSpace ℝ (Fin m)) : Set Ω :=
    {ω | (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
        secondOrderKernel (P.value t ω).1 p_rep pStar (P.value t ω).2 <
      (lamDens * lamMin / 4) * ‖pStar - p_rep‖ ^ 2 - ε * abar * ‖pStar - p_rep‖}
  let E2 (idx : Fin m → Bool × Fin N) (p_rep : EuclideanSpace ℝ (Fin m)) : Set Ω :=
    {ω | 4 * muDens * abar ^ 2 * (‖p_rep - pStar‖ + 2 * logGridRadius R q N idx) *
        (2 * logGridRadius R q N idx) + 2 * ε * abar * (2 * logGridRadius R q N idx) <
      (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
        cellOsc (activeBox pStar R q N idx d_under rbar) p_rep pStar (P.value t ω).1
          (P.value t ω).2}
  let E (idx : Fin m → Bool × Fin N) : Set Ω :=
    if h : (activeBox pStar R q N idx d_under rbar).Nonempty then E1 h.some ∪ E2 idx h.some else ∅
  let B : Set Ω := ⋃ idx ∈ (Finset.univ : Finset (Fin m → Bool × Fin N)), E idx
  have hE1_meas (p_rep : EuclideanSpace ℝ (Fin m)) : MeasurableSet (E1 p_rep) :=
    measurableSet_lt (Measurable.const_mul (Finset.measurable_sum _ fun t _ ↦
      (measurable_secondOrderKernel p_rep pStar).comp (P.measurable_value t)) _) measurable_const
  have hE2_meas (idx) (h : (activeBox pStar R q N idx d_under rbar).Nonempty) (p_rep) :
      MeasurableSet (E2 idx p_rep) :=
    measurableSet_lt measurable_const (Measurable.const_mul (Finset.measurable_sum _ fun t _ ↦
      (measurable_cellOsc h (isCompact_activeBox pStar R q N idx d_under rbar) p_rep pStar).comp
        (P.measurable_value t)) _)
  have hB_meas : MeasurableSet B := MeasurableSet.biUnion (Finset.countable_toSet _) fun idx _ ↦ by
    dsimp only [E]; split_ifs with h
    exacts [(hE1_meas h.some).union (hE2_meas idx h h.some), MeasurableSet.empty]
  have hE_bound (idx) :
      μ.real (E idx) ≤ 2 * Real.exp 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (T : ℝ) ^ 2) := by
    dsimp only [E]; split_ifs with h
    · have hp_rep_act := h.some_mem
      have h1 := prop_L1353_secondOrder_conc hOLP hn
        (activeBox_subset_omegaP pStar R q N idx d_under rbar hp_rep_act) hε
      have h2_sharp := prop_410_cellOsc_conc hOLP hn h
        (isCompact_activeBox pStar R q N idx d_under rbar)
        (activeBox_subset_omegaP pStar R q N idx d_under rbar) hp_rep_act
        (fun q' hq' ↦ norm_sub_le_two_logGridRadius_of_mem_activeBox hq' hp_rep_act) hε
      have hE2_sub : E2 idx h.some ⊆ {ω | muDens * abar ^ 2 * ‖h.some - pStar‖ *
            (2 * logGridRadius R q N idx) + 2 * ε * abar * (2 * logGridRadius R q N idx) <
          (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
            cellOsc (activeBox pStar R q N idx d_under rbar) h.some pStar (P.value t ω).1
              (P.value t ω).2} := fun ω hω ↦ by
        simp only [E2, Set.mem_ofPred_eq] at hω ⊢
        have hrad_nn : 0 ≤ 2 * logGridRadius R q N idx :=
          mul_nonneg zero_le_two (logGridRadius_nonneg R q N idx)
        have h1_le : muDens * abar ^ 2 * ‖h.some - pStar‖ * (2 * logGridRadius R q N idx) ≤
            4 * muDens * abar ^ 2 * (‖h.some - pStar‖ + 2 * logGridRadius R q N idx) *
              (2 * logGridRadius R q N idx) := by
          have hmu_nn : 0 ≤ muDens * abar ^ 2 :=
            mul_nonneg hOLP.hmuDens_pos.le (sq_nonneg abar)
          nlinarith [mul_nonneg hmu_nn hrad_nn, norm_nonneg (h.some - pStar)]
        linarith
      have h2 := (measureReal_mono hE2_sub (measure_ne_top μ _)).trans h2_sharp
      have hexp_le : Real.exp (-4 * (n : ℝ) * ε ^ 2 / (T : ℝ) ^ 2) ≤
          Real.exp (-(n : ℝ) * ε ^ 2 / (T : ℝ) ^ 2) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (by nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg ε]) (sq_nonneg (T : ℝ)))
      have h2' : μ.real (E2 idx h.some) ≤ Real.exp 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (T : ℝ) ^ 2) :=
        h2.trans (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos 2).le)
      exact (measureReal_union_le _ _).trans (by linarith)
    · rw [measureReal_empty]; positivity
  have hB_bound : μ.real B ≤
      2 * Real.exp 2 * (2 * (N : ℝ)) ^ m * Real.exp (-(n : ℝ) * ε ^ 2 / (T : ℝ) ^ 2) :=
    calc μ.real B ≤ ∑ idx ∈ (Finset.univ : Finset (Fin m → Bool × Fin N)), μ.real (E idx) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _idx : Fin m → Bool × Fin N,
            (2 * Real.exp 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (T : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun idx _ ↦ hE_bound idx
      _ = 2 * Real.exp 2 * (2 * (N : ℝ)) ^ m * Real.exp (-(n : ℝ) * ε ^ 2 / (T : ℝ) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, card_logGridIndex, nsmul_eq_mul]
          push_cast; ring
  have hG_sub : Bᶜ ⊆ {ω | ∀ p ∈ omegaP d_under rbar,
      -ε ^ 2 - 2 * ε * abar * ‖pStar - p‖ + (lamDens * lamMin / 32) * ‖pStar - p‖ ^ 2 ≤
        (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
          secondOrderKernel (P.value t ω).1 p pStar (P.value t ω).2} := by
    intro ω hω p hp
    have hp_bar := omegaP_subset_barOmega hOLP.pStar_mem_omegaP hp
    obtain ⟨idx, hp_box⟩ := exists_mem_logGridBox_of_mem_barOmega (q := q) hN1 hp_bar
    have hp_act : p ∈ activeBox pStar R q N idx d_under rbar := mem_activeBox.mpr ⟨hp_box, hp⟩
    have hne : (activeBox pStar R q N idx d_under rbar).Nonempty := ⟨p, hp_act⟩
    have hnotE : ω ∉ E idx := fun hm ↦ hω (Set.mem_iUnion₂.mpr ⟨idx, Finset.mem_univ idx, hm⟩)
    simp only [E, hne, ↓reduceDIte] at hnotE
    set p_rep := hne.some; have hp_rep_act := hne.some_mem
    have h1_ge : (lamDens * lamMin / 4) * ‖pStar - p_rep‖ ^ 2 - ε * abar * ‖pStar - p_rep‖ ≤
        (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
          secondOrderKernel (P.value t ω).1 p_rep pStar (P.value t ω).2 :=
      not_lt.mp fun h1 ↦ hnotE (Or.inl h1)
    have h2_le : (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
          cellOsc (activeBox pStar R q N idx d_under rbar) p_rep pStar (P.value t ω).1
            (P.value t ω).2 ≤
        4 * muDens * abar ^ 2 * (‖pStar - p_rep‖ + 2 * logGridRadius R q N idx) *
            (2 * logGridRadius R q N idx) + 2 * ε * abar * (2 * logGridRadius R q N idx) := by
      rw [norm_sub_rev pStar p_rep]; exact not_lt.mp fun h2 ↦ hnotE (Or.inr h2)
    have hsplit : (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
          secondOrderKernel (P.value t ω).1 p_rep pStar (P.value t ω).2 -
        (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
          cellOsc (activeBox pStar R q N idx d_under rbar) p_rep pStar (P.value t ω).1
            (P.value t ω).2 ≤
        (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
          secondOrderKernel (P.value t ω).1 p pStar (P.value t ω).2 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
      simp_rw [secondOrderKernel_eq_secondOrderIntegral]
      exact secondOrderIntegral_ge_rep_sub_cellOsc hp_act
        fun q' hq' ↦ norm_sub_le_two_logGridRadius_of_mem_activeBox hq' hp_rep_act
    set r₀ : ℝ := logGridRadius R q N idx; set ρ : ℝ := 2 * r₀
    set δ₀ : ℝ := Real.sqrt m * (q ^ (N - 1) * R / 2)
    set δ' : ℝ := ((1 + q) / q) * δ₀; set η' : ℝ := (1 - q) / q
    have hrep_c := norm_sub_logGridCenter_le_radius (mem_activeBox.mp hp_rep_act).1
    have htri_c : ‖pStar - logGridCenter pStar R q N idx‖ ≤ ‖pStar - p_rep‖ + r₀ := by
      have h := norm_add_le (pStar - p_rep) (p_rep - logGridCenter pStar R q N idx)
      rw [sub_add_sub_cancel] at h; linarith
    have hr₀_1 : r₀ ≤ ((1 - q) / (1 + q)) * (‖pStar - p_rep‖ + r₀) + δ₀ :=
      (logGridRadius_le pStar hR_nn hq0.le hq1 hN1 idx).trans (add_le_add
        (mul_le_mul_of_nonneg_left htri_c (div_nonneg (sub_nonneg.mpr hq1.le) h1pq.le)) le_rfl)
    have hr₀_mul : (1 + q) * r₀ ≤ (1 - q) * (‖pStar - p_rep‖ + r₀) + (1 + q) * δ₀ := by
      have h := mul_le_mul_of_nonneg_left hr₀_1 h1pq.le
      rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ h1pq.ne'] at h
    have hρ_le : ρ ≤ η' * ‖pStar - p_rep‖ + δ' := by
      dsimp only [ρ, η', δ']
      rw [show ((1 - q) / q) * ‖pStar - p_rep‖ + ((1 + q) / q) * δ₀ =
          ((1 - q) * ‖pStar - p_rep‖ + (1 + q) * δ₀) / q by ring, le_div_iff₀ hq0]; linarith
    have hp_rep_dist : ‖p - p_rep‖ ≤ ρ :=
      norm_sub_le_two_logGridRadius_of_mem_activeBox hp_act hp_rep_act
    have hd_le : ‖pStar - p‖ ≤ (1 + η') * ‖pStar - p_rep‖ + δ' := by
      have h := norm_add_le (pStar - p_rep) (p_rep - p)
      rw [sub_add_sub_cancel, norm_sub_rev p_rep p] at h; linarith
    have hdc_le : (1 - η') * ‖pStar - p_rep‖ ≤ ‖pStar - p‖ + δ' := by
      have h := norm_add_le (pStar - p) (p - p_rep); rw [sub_add_sub_cancel] at h; linarith
    obtain ⟨hδ1, hδ2⟩ := dualConc_delta_le (m := m) (ε := ε) hOLP.hd_under_pos hOLP.hrbar_pos
      hOLP.hlamDens_pos hOLP.hlamMin_pos hOLP.hmuDens_pos.le hOLP.habar_pos.le hε
    have hrad0 : 0 ≤ 2 * r₀ := mul_nonneg zero_le_two (logGridRadius_nonneg _ _ _ _)
    exact (dualConc_scalar_step hOLP.hlamDens_pos hOLP.hlamMin_pos hOLP.hmuDens_pos.le
      hOLP.habar_pos.le hε.le (norm_nonneg _) hrad0 (div_nonneg (sub_nonneg.mpr hq1.le) hq0.le)
      (by positivity) hη_quarter hη_mu hδ1 hδ2 hρ_le hd_le hdc_le).trans
      ((sub_le_sub h1_ge h2_le).trans hsplit)
  refine ⟨Bᶜ, hB_meas.compl, hG_sub, ?_, two_mul_dualConcGridDepth_le hOLP.hd_under_pos
    hOLP.hrbar_pos hOLP.hlamDens_pos hOLP.hlamMin_pos hOLP.hmuDens_pos.le hOLP.habar_pos.le hε⟩
  simpa only [compl_compl] using hB_bound

/-- **Repaired Proposition Q4 (uniform quadratic lower bound on `omegaP`)**: for `1 ≤ n` and
`0 < ε`, the sample second-order kernel average satisfies the uniform quadratic lower bound over
`omegaP d_under rbar` with probability at least
`1 - 2 e² (2N)^m exp(-n ε² / T²)`. -/
theorem prop_Q4_uniform_quadratic_lower
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let N := dualConcGridDepth d_under rbar lamDens lamMin muDens abar ε m
    1 - 2 * Real.exp 2 * (2 * (N : ℝ)) ^ m * Real.exp (-(n : ℝ) * ε ^ 2 / (T : ℝ) ^ 2) ≤
      μ.real {ω | ∀ p ∈ omegaP d_under rbar,
        -ε ^ 2 - 2 * ε * abar * ‖pStar - p‖ + (lamDens * lamMin / 32) * ‖pStar - p‖ ^ 2 ≤
          (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
            secondOrderKernel (P.value t ω).1 p pStar (P.value t ω).2} := by
  obtain ⟨G, hG_meas, hG_sub, hGc, _⟩ := prop_Q4_uniform_quadratic_lower_bad hOLP hn hε
  have h1 : 1 - μ.real Gᶜ = μ.real G := by
    have ha := measureReal_add_measureReal_compl (μ := μ) hG_meas
    rw [probReal_univ] at ha; linarith
  exact (sub_le_sub_left hGc 1).trans (h1.symm ▸ measureReal_mono hG_sub (measure_ne_top μ _))

/-- Matrix Chernoff specialization to `IsRegenerativeOLP` (Lemma A.5 on `(P.value j ·).1`). -/
theorem isRegenerativeOLP_matrixChernoff
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    μ.real {ω | (sampleSecondMoment fun j : Fin n ↦ (P.value j.1 ω).1).lambdaMin ≤ lamMin / 2} ≤
      (m : ℝ) * Real.exp (-(n : ℝ) * lamMin / (8 * abar ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha_id (j : Fin n) :
      ∫ ω, outerProd (P.value j.1 ω).1 ∂μ = ∫ ω, outerProd (P.cycleVal 0 ω 0).1 ∂μ :=
    ((hOLP.value_fst_iid.2 j.1).comp continuous_outerProd.measurable).integral_eq
  have hM :
      lamMin ≤ ((1 / (n : ℝ)) • ∑ j : Fin n, ∫ ω, outerProd (P.value j.1 ω).1 ∂μ).lambdaMin := by
    simp_rw [ha_id]
    rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      one_div_mul_cancel hn_pos.ne', one_smul]
    exact hOLP.hM_lambdaMin
  exact lemma_A5_matrix_chernoff hm hn (fun j ω ↦ (P.value j.1 ω).1)
    (hOLP.value_fst_iid.1.precomp Fin.val_injective)
    (fun j ↦ (measurable_fst.comp (P.measurable_value j.1)).aemeasurable)
    hOLP.habar_pos (fun j ↦ (hOLP.value_ae_bounded j.1).mono fun _ h ↦ h.1) hM

end PropQ4

/-! ### 5. Non-Vacuity Witness and Verbatim Source-Statement Counterexamples -/

section NonVacuityAndErrata

private lemma exp_neg_pow2_lt {k : ℕ} (hk : 1 ≤ k) : Real.exp (-(k : ℝ)) < 1 / (2 : ℝ) ^ k := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ k < Real.exp k := by
    calc (2 : ℝ) ^ k < (Real.exp 1) ^ k := pow_lt_pow_left₀ h2 (by norm_num) (by omega)
      _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]
  rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by positivity) hpow

private lemma unifOLP_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin 1) × ℝ) 1)
      (d : EuclideanSpace ℝ (Fin 1)) (X : ℕ → Ω → ℝ),
      d 0 = 3 / 2 ∧
      (∀ t ω, P.value t ω = (EuclideanSpace.single 0 (1 : ℝ), X t ω)) ∧
      (∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ μ.real (⋂ t ∈ Finset.range n, {ω | X t ω < 0})) ∧
      cycleDualSubgrad d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
        (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ 0 0 = 1 ∧
      ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ = 1 ∧
      IsRegenerativeOLP P d 0 1 2 1 1 1 (1 / 2) (1 / 2) := by
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  have hν_prob : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hX_meas (k : ℕ) : Measurable (X k) := measurable_pi_apply k
  have heval_map (k : ℕ) : μ.map (X k) = ν :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) k).map_eq
  let Y : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) × ℝ := fun k ω ↦ (e₀, X k ω)
  have hY_meas (k : ℕ) : Measurable (Y k) := measurable_const.prodMk (hX_meas k)
  let P := DiscreteRegenerativeProcess.ofIID μ Y hY_meas
    ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).comp
      (fun _ r ↦ (e₀, r)) fun _ ↦ measurable_const.prodMk measurable_id)
    (fun k ↦ (Measure.identDistrib_eval_infinitePi ν k 0).comp
      (measurable_const.prodMk measurable_id))
  let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 / 2 : ℝ)
  have hν_Ioi : ∀ v ∈ Set.Icc (-1 : ℝ) 1, (ν (Set.Ioi v)).toReal = (1 - v) / 2 := fun v hv ↦ by
    have hsing : ν {v} = 0 := by
      rw [TauCeti.Probability.uniformMeasure_apply,
        nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans_eq Real.volume_singleton),
        mul_zero]
    have hIci_eq : Set.Ici v = {v} ∪ Set.Ioi v := by
      ext y; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
      exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id,
        fun h ↦ h.elim (fun he ↦ he ▸ le_rfl) le_of_lt⟩
    rw [show ν (Set.Ioi v) = ν (Set.Ici v) from by
      rw [hIci_eq, measure_union (Set.disjoint_singleton_left.mpr (Set.notMem_Ioi.mpr le_rfl))
        measurableSet_Ioi, hsing, zero_add],
      TauCeti.Probability.uniformMeasure_Ici (by norm_num) hv.1,
      ENNReal.toReal_ofReal (by linarith [hv.2])]; ring
  have hX_ae_Ioc : ∀ᵐ ω ∂μ, ω 0 ∈ Set.Ioc (-1 : ℝ) 1 :=
    (ae_map_iff (hX_meas 0).aemeasurable measurableSet_Ioc).mp
      (by rw [heval_map 0]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
  have hlen1 : ∫ ω : ℕ → ℝ, (P.cycleLen 0 ω : ℝ) ∂μ = 1 := by
    simp [P, integral_const, probReal_univ]
  have he0_in (v : EuclideanSpace ℝ (Fin 1)) : ⟪e₀, v⟫_ℝ = v 0 := by
    rw [PiLp.inner_apply]; simp [e₀, PiLp.single_apply]
  have hsubg1 : cycleDualSubgrad d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
      (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ 0 0 = 1 := by
    rw [cycleDualSubgrad_def, PiLp.smul_apply, smul_eq_mul, hlen1, div_one, one_mul]
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ e₀
    have hint : Integrable (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.Icc 1 (P.cycleLen 0 ω),
        olpSubgrad d 0 (P.cycleVal 0 ω (j - 1)).1 (P.cycleVal 0 ω (j - 1)).2) μ := by
      simp only [P, DiscreteRegenerativeProcess.ofIID_cycleLen, Finset.Icc_self,
        Finset.sum_singleton, DiscreteRegenerativeProcess.ofIID_cycleVal, Y]
      refine Integrable.of_bound ?_ (‖d‖ + 1) (ae_of_all μ fun ω ↦ ?_)
      · simp_rw [olpSubgrad_eq_sub_smul]
        have hind : Measurable (fun ω : ℕ → ℝ ↦ if ⟪e₀, (0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ < X 0 ω
            then (1 : ℝ) else 0) :=
          Measurable.ite (measurableSet_lt measurable_const (hX_meas 0))
            measurable_const measurable_const
        exact ((measurable_const : Measurable fun _ : ℕ → ℝ ↦ d).sub
          (hind.smul (measurable_const : Measurable fun _ : ℕ → ℝ ↦ e₀))).aestronglyMeasurable
      · rw [olpSubgrad_eq_sub_smul]; refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_eq_abs]; split_ifs <;> simp [e₀, PiLp.norm_single]
    rw [← he0_in]; change L (∫ ω : ℕ → ℝ, ∑ j ∈ Finset.Icc 1 (P.cycleLen 0 ω),
      olpSubgrad d 0 (P.cycleVal 0 ω (j - 1)).1 (P.cycleVal 0 ω (j - 1)).2 ∂μ) = 1
    rw [← L.integral_comp_comm hint]
    have hpt : (fun ω : ℕ → ℝ ↦ L (∑ j ∈ Finset.Icc 1 (P.cycleLen 0 ω),
        olpSubgrad d 0 (P.cycleVal 0 ω (j - 1)).1 (P.cycleVal 0 ω (j - 1)).2)) =
        fun ω ↦ (3 / 2 : ℝ) - (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (ω 0) := by
      ext ω; change ⟪e₀, _⟫_ℝ = _
      simp only [P, DiscreteRegenerativeProcess.ofIID_cycleLen, Finset.Icc_self,
        Finset.sum_singleton, DiscreteRegenerativeProcess.ofIID_cycleVal, Y, X, he0_in,
        olpSubgrad_apply, d, e₀, PiLp.single_apply, Fin.isValue, ↓reduceIte, one_mul,
        Set.indicator_apply]; rfl
    have hind_int :
        ∫ ω : ℕ → ℝ, (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (ω 0) ∂μ = 1 / 2 := by
      have haesm : AEStronglyMeasurable
          ((Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) (Measure.map (X 0) μ) := by
        rw [heval_map 0]
        exact ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).aestronglyMeasurable
      have hmap := integral_map (hX_meas 0).aemeasurable haesm
      rw [heval_map 0] at hmap
      rw [← hmap, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one,
        Measure.real, hν_Ioi 0 ⟨by norm_num, by norm_num⟩]; norm_num
    have hind_int2 : Integrable
        (fun ω : ℕ → ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (ω 0)) μ :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).comp_measurable (hX_meas 0)
    rw [hpt, integral_sub (integrable_const _) hind_int2, integral_const, probReal_univ,
      one_smul, hind_int]; norm_num
  have hOLP : IsRegenerativeOLP P d 0 1 2 1 1 1 (1 / 2) (1 / 2) :=
    { hd_under_pos := one_pos, hd_bounds := fun i ↦ by rw [Fin.eq_zero i]; norm_num [d]
      hrbar_pos := one_pos, habar_pos := one_pos, hlamMin_pos := one_pos
      hlamDens_pos := by norm_num, hmuDens_pos := by norm_num
      hfst_iIndep := by
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S B _
        simp only [P, DiscreteRegenerativeProcess.ofIID_cycleVal, Y]
        by_cases hmem : ∀ s ∈ S, e₀ ∈ B s
        · have hL : (⋂ i ∈ S, (fun _ : ℕ → ℝ ↦ e₀) ⁻¹' B i) = Set.univ := by
            ext _; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
            exact fun i hi ↦ hmem i hi
          rw [hL, measure_univ, Finset.prod_eq_one fun x hx ↦ by
            rw [show (fun _ : ℕ → ℝ ↦ e₀) ⁻¹' B x = Set.univ from by
                ext _; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact hmem x hx,
              measure_univ]]
        · push Not at hmem; obtain ⟨s, hs, hns⟩ := hmem
          rw [show (⋂ i ∈ S, (fun _ : ℕ → ℝ ↦ e₀) ⁻¹' B i) = ∅ by
              ext _; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false,
                iff_false]; exact fun hf ↦ hns (hf s hs),
            measure_empty, Finset.prod_eq_zero hs (by
              simp only [Set.preimage, hns, Set.ofPred_false, measure_empty])]
      hfst_ident := fun _ ↦ by
        dsimp only [P, Y]; simp only [DiscreteRegenerativeProcess.ofIID_cycleVal]
        exact IdentDistrib.refl measurable_const.aemeasurable
      hfst_indep_len := by
        rw [show P.cycleLen 0 = fun _ ↦ 1 from funext fun ω ↦ by simp [P],
          show (fun ω s ↦ (P.cycleVal 0 ω s).1) = fun _ _ ↦ e₀ from
            funext fun ω ↦ funext fun s ↦ by simp [P, Y]]
        exact ProbabilityTheory.indepFun_const_left (1 : ℕ) _
      ha_bdd := ae_of_all μ fun _ _ _ ↦ by
        simp [P, DiscreteRegenerativeProcess.ofIID_cycleVal, Y, e₀, PiLp.norm_single]
      hr_bdd := hX_ae_Ioc.mono fun ω hω s _ ↦ by
        simp only [P, DiscreteRegenerativeProcess.ofIID_cycleVal, Y, X]
        exact abs_le.mpr ⟨by linarith [hω.1], hω.2⟩
      hM_lambdaMin := by
        have hout : outerProd e₀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; fin_cases i; fin_cases j; simp [outerProd_apply, e₀]
        simp only [P, DiscreteRegenerativeProcess.ofIID_cycleVal, Y, integral_const,
          probReal_univ, one_smul, hout, Matrix.lambdaMin_one, le_rfl]
      hdens := fun i hi _ q hq ↦ by
        obtain rfl : i = 1 := by simp only [Finset.mem_Icc] at hi; omega
        have hS1 : {ω : ℕ → ℝ | 1 ≤ P.cycleLen 0 ω} = Set.univ :=
          Set.eq_univ_iff_forall.mpr (P.cycleLen_pos 0)
        simp only [hS1, cond_univ, P, DiscreteRegenerativeProcess.ofIID_cycleVal, Y, Nat.sub_self]
        have hmap_a : μ.map (fun _ : ℕ → ℝ ↦ e₀) = Measure.dirac e₀ := by
          rw [Measure.map_const, measure_univ, one_smul]
        have hprod_eq : (Measure.dirac e₀).prod ν = ν.map (Prod.mk e₀) := by
          refine Measure.ext_prod fun {s t} hs ht ↦ ?_
          rw [Measure.prod_prod, Measure.map_apply measurable_prodMk_left (hs.prod ht),
            Measure.dirac_apply' _ hs]
          by_cases he : e₀ ∈ s
          · simp [he, show Prod.mk e₀ ⁻¹' (s ×ˢ t) = t from by ext _; simp [he]]
          · simp [he, show Prod.mk e₀ ⁻¹' (s ×ˢ t) = ∅ from by ext _; simp [he]]
        have hcomp_eq : μ.map (fun ω ↦ (e₀, X 0 ω)) =
            (μ.map fun _ : ℕ → ℝ ↦ e₀).compProd (Kernel.const _ ν) := by
          rw [show (fun ω : ℕ → ℝ ↦ (e₀, X 0 ω)) = Prod.mk e₀ ∘ X 0 from rfl,
            ← Measure.map_map measurable_prodMk_left (hX_meas 0), heval_map 0, hmap_a,
            Measure.compProd_const, hprod_eq]
        have hcd := condDistrib_ae_eq_of_measure_eq_compProd measurable_const.aemeasurable
          (hX_meas 0).aemeasurable hcomp_eq
        have hae_e0 : ∀ᵐ x ∂(μ.map fun _ : ℕ → ℝ ↦ e₀), x = e₀ := by
          rw [hmap_a]; exact (ae_dirac_iff (measurableSet_singleton e₀)).mpr rfl
        have hq_mem := mem_omegaP_iff.mp hq
        have hq0 : q 0 ∈ Set.Icc (-1 : ℝ) 1 := by
          have hsum := hq_mem.2; simp only [Fin.sum_univ_one, div_one] at hsum
          exact ⟨by linarith [hq_mem.1 0], hsum⟩
        filter_upwards [hcd, hae_e0] with x hx_cd hx_eq
        subst hx_eq; rw [hx_cd, Kernel.const_apply, he0_in q, he0_in 0, PiLp.zero_apply,
          hν_Ioi (q 0) hq0, hν_Ioi 0 ⟨by norm_num, by norm_num⟩]
        have habs : |(1 - q 0) / 2 - (1 - 0) / 2| = 1 / 2 * |q 0 - 0| := by
          rw [show (1 - q 0) / 2 - (1 - 0) / 2 = -(q 0 / 2) by ring, abs_neg,
            show q 0 - 0 = q 0 by ring, abs_of_nonneg (div_nonneg (hq_mem.1 0) zero_le_two),
            abs_of_nonneg (hq_mem.1 0)]; ring
        rw [habs]; exact ⟨le_rfl, le_rfl⟩
      hpStar_nn := fun _ ↦ le_rfl
      hpStar_min := fun p hp ↦ by
        simp only [cycleDualObj_def, P, DiscreteRegenerativeProcess.ofIID_cycleLen,
          DiscreteRegenerativeProcess.ofIID_cycleVal, Finset.Icc_self, Finset.sum_singleton,
          Nat.cast_one, integral_const, probReal_univ, one_smul, div_one, one_mul, Y, X]
        have hX0_int : Integrable (fun ω : ℕ → ℝ ↦ ω 0) μ :=
          Integrable.of_bound (hX_meas 0).aestronglyMeasurable 1 (hX_ae_Ioc.mono fun ω h ↦ by
            rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [h.1], h.2⟩)
        refine integral_mono (integrable_olpH d 0 (integrable_const e₀) hX0_int)
          (integrable_olpH d p (integrable_const e₀) hX0_int) fun ω ↦ ?_
        simp only [olpH_def, inner_zero_right, sub_zero, zero_add]
        have hdp : ⟪d, p⟫_ℝ = (3 / 2 : ℝ) * p 0 := by rw [PiLp.inner_apply]; simp [d, mul_comm]
        rw [hdp, he0_in p]
        exact max_le (by linarith [hp 0, le_max_right (ω 0 - p 0) 0, le_max_left (ω 0 - p 0) 0])
          (add_nonneg (mul_nonneg (by norm_num) (hp 0)) (le_max_right _ _))
      hstrict_comp := fun i ↦ by
        rw [Fin.eq_zero i]; exact ⟨fun _ ↦ by linarith [hsubg1], fun _ ↦ rfl⟩ }
  refine ⟨ℕ → ℝ, inferInstance, μ, inferInstance, P, d, X, rfl,
    fun t ω ↦ by simp [P, Y, e₀], fun n ↦ ?_, hsubg1, hlen1, hOLP⟩
  have hprod : μ (⋂ t ∈ Finset.range n, (fun ω : ℕ → ℝ ↦ ω t) ⁻¹' Set.Iio (0 : ℝ)) =
      (ENNReal.ofReal (1 / 2)) ^ n := by
    rw [(TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ ν)).measure_inter_preimage_eq_mul (Finset.range n)
      (sets := fun _ ↦ Set.Iio (0 : ℝ)) (fun _ _ ↦ measurableSet_Iio)]
    have hterm (t : ℕ) :
        μ ((fun ω : ℕ → ℝ ↦ ω t) ⁻¹' Set.Iio (0 : ℝ)) = ENNReal.ofReal (1 / 2) := by
      dsimp only [μ]
      rw [← Measure.map_apply (hX_meas t) measurableSet_Iio, heval_map t,
        TauCeti.Probability.uniformMeasure_Iio (by norm_num) (by norm_num)]; norm_num
    rw [Finset.prod_congr rfl fun t _ ↦ hterm t, Finset.prod_const, Finset.card_range]
  rw [Measure.real, show (⋂ t ∈ Finset.range n, {ω : ℕ → ℝ | X t ω < 0}) =
      ⋂ t ∈ Finset.range n, (fun ω : ℕ → ℝ ↦ ω t) ⁻¹' Set.Iio (0 : ℝ) from rfl, hprod,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]

/-- Non-vacuity witness: `IsRegenerativeOLP` is jointly satisfiable on `Uniform[-1, 1]`. -/
theorem exists_isRegenerativeOLP_uniform :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin 1) × ℝ) 1)
      (d pStar : EuclideanSpace ℝ (Fin 1)),
      IsRegenerativeOLP P d pStar 1 2 1 1 1 (1 / 2) (1 / 2) :=
  let ⟨Ω, hM, μ, hP, P, d, _, _, _, _, _, _, hOLP⟩ := unifOLP_witness
  ⟨Ω, hM, μ, hP, P, d, 0, hOLP⟩

/-- **Source-statement counterexample for verbatim Proposition Q3 (L529–533)**: with `t` free and
`K = n ε / (T (d₀ + ā))`, on the `Uniform[-1, 1]` OLP witness (`n = 12, ε = 1/2, δ = 1/100,
t = 200000`), the verbatim upper bound is strictly smaller than the actual tail probability. -/
theorem not_prop_Q3_verbatim :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin 1) × ℝ) 1)
      (d pStar : EuclideanSpace ℝ (Fin 1)) (n : ℕ) (ε δ t : ℝ),
      1 < n ∧ 0 < ε ∧ 0 < δ ∧ δ < (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) ∧ 0 < t ∧
      IsRegenerativeOLP P d pStar 1 2 1 1 1 (1 / 2) (1 / 2) ∧
      (let lam := ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ
       let K := (n : ℝ) * ε / ((1 : ℝ) * (d 0 + 1))
       2 < K ∧
       2 * (1 : ℝ) * Real.exp (-(ε ^ 2 * (K - 2) ^ 2 /
           (K ^ 2 * 2 * lam * 1 ^ 2 * 1 ^ 2 * 1)) * t) +
         1 * (2 * Real.exp (-(δ ^ 2 * t / ((lam - δ) ^ 2 * lam ^ 2 * 1 ^ 2))) +
           Real.exp ((2 * δ * (d 0 + 1) - (K - 2) / (K * Real.sqrt 1) * ε) * t)) <
       μ.real {ω | ε ≤ ‖(1 / (n : ℝ)) • ∑ s ∈ Finset.range n,
           olpSubgrad d pStar (P.value s ω).1 (P.value s ω).2 -
           cycleDualSubgrad d (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).1)
             (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).2) (P.cycleLen 0) μ pStar‖}) := by
  obtain ⟨Ω, hM, μ, hP, P, d, X, hd0, hval, hneg, hsubg1, hlam, hOLP⟩ := unifOLP_witness
  have hsub : (⋂ s ∈ Finset.range 12, {ω : Ω | X s ω < 0}) ⊆
      {ω | (1 / 2 : ℝ) ≤ ‖(1 / (12 : ℝ)) • ∑ s ∈ Finset.range 12,
          olpSubgrad d 0 (P.value s ω).1 (P.value s ω).2 -
          cycleDualSubgrad d (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).1)
            (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).2) (P.cycleLen 0) μ 0‖} := by
    intro ω hω; rw [Set.mem_iInter₂] at hω
    have hcoord : ((1 / (12 : ℝ)) • ∑ s ∈ Finset.range 12,
        olpSubgrad d 0 (P.value s ω).1 (P.value s ω).2 -
        cycleDualSubgrad d (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).1)
          (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).2) (P.cycleLen 0) μ 0) 0 = (1 / 2 : ℝ) := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
        hsubg1]
      have hsum : ∑ s ∈ Finset.range 12, olpSubgrad d 0 (P.value s ω).1 (P.value s ω).2 0 =
          12 * (3 / 2 : ℝ) := by
        trans ∑ _s ∈ Finset.range 12, (3 / 2 : ℝ)
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [hval s ω, olpSubgrad_apply, hd0, inner_zero_right,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt (hω s hs)), mul_zero, sub_zero]
        · simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum]; norm_num
    have hle := PiLp.norm_apply_le ((1 / (12 : ℝ)) • ∑ s ∈ Finset.range 12,
      olpSubgrad d 0 (P.value s ω).1 (P.value s ω).2 -
      cycleDualSubgrad d (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).1)
        (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).2) (P.cycleLen 0) μ 0) 0
    rwa [hcoord, Real.norm_of_nonneg (by norm_num)] at hle
  have hLHS : (1 / 4096 : ℝ) ≤ μ.real _ :=
    ((by norm_num : (1 / 4096 : ℝ) = (1 / 2 : ℝ) ^ 12).trans_le (hneg 12)).trans
      (measureReal_mono hsub (measure_ne_top μ _))
  have hexp20 : Real.exp (-20) < 1 / 1048576 := by
    convert exp_neg_pow2_lt (k := 20) (by decide) using 1; norm_num
  refine ⟨Ω, hM, μ, hP, P, d, 0, 12, 1 / 2, 1 / 100, 200000, by norm_num, by norm_num,
    by norm_num, by rw [hlam]; norm_num, by norm_num, hOLP, ?_⟩
  simp only [hlam, hd0, Real.sqrt_one]; refine ⟨by norm_num, ?_⟩
  have he1 : Real.exp (-((1 / 2 : ℝ) ^ 2 * ((12 : ℝ) * (1 / 2) / (1 * (3 / 2 + 1)) - 2) ^ 2 /
      (((12 : ℝ) * (1 / 2) / (1 * (3 / 2 + 1))) ^ 2 * 2 * 1 * 1 ^ 2 * 1 ^ 2 * 1)) * 200000) ≤
      Real.exp (-20) := Real.exp_le_exp.mpr (by norm_num)
  have he2 : Real.exp (-((1 / 100 : ℝ) ^ 2 * 200000 / ((1 - 1 / 100) ^ 2 * 1 ^ 2 * 1 ^ 2))) ≤
      Real.exp (-20) := Real.exp_le_exp.mpr (by norm_num)
  have he3 : Real.exp ((2 * (1 / 100 : ℝ) * (3 / 2 + 1) -
      ((12 : ℝ) * (1 / 2) / (1 * (3 / 2 + 1)) - 2) /
      ((12 : ℝ) * (1 / 2) / (1 * (3 / 2 + 1)) * 1) * (1 / 2)) * 200000) ≤
      Real.exp (-20) := Real.exp_le_exp.mpr (by norm_num)
  linarith

private lemma uniformMeasure_Ioi_Icc {a b v : ℝ} (hab : a < b) (hva : a ≤ v) (hvb : v ≤ b) :
    (TauCeti.Probability.uniformMeasure a b (Set.Ioi v)).toReal = (b - v) / (b - a) := by
  have hsing : TauCeti.Probability.uniformMeasure a b {v} = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply,
      nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans_eq Real.volume_singleton),
      mul_zero]
  have hIci_eq : Set.Ici v = {v} ∪ Set.Ioi v := by
    ext y; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id,
      fun h ↦ h.elim (fun he ↦ he ▸ le_rfl) le_of_lt⟩
  rw [show TauCeti.Probability.uniformMeasure a b (Set.Ioi v) =
        TauCeti.Probability.uniformMeasure a b (Set.Ici v) from by
      rw [hIci_eq, measure_union (Set.disjoint_singleton_left.mpr (Set.notMem_Ioi.mpr le_rfl))
        measurableSet_Ioi, hsing, zero_add],
    TauCeti.Probability.uniformMeasure_Ici hab hva, ENNReal.toReal_ofReal (div_nonneg
      (sub_nonneg.mpr hvb) (sub_pos.mpr hab).le)]

private lemma cellOsc_unit_box_eval (r : ℝ) :
    let K : Set (EuclideanSpace ℝ (Fin 1)) := omegaP 1 1
    let p_rep : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    0 ≤ cellOsc K p_rep 0 e₀ r ∧ cellOsc K p_rep 0 e₀ r ≤ 1 / 2 ∧
      (r ≤ 0 → cellOsc K p_rep 0 e₀ r = 0) ∧
      (0 < r → r ≤ 1 / 2 → cellOsc K p_rep 0 e₀ r = 1 / 2 - r) := by
  intro K p_rep e₀
  have he0_in (v : EuclideanSpace ℝ (Fin 1)) : ⟪e₀, v⟫_ℝ = v 0 := by
    rw [PiLp.inner_apply]; simp [e₀, PiLp.single_apply]
  have hp_rep_K : p_rep ∈ K := by
    rw [mem_omegaP_iff]; refine ⟨fun i ↦ ?_, by simp [p_rep]; norm_num⟩
    fin_cases i; norm_num [p_rep]
  have hrad : ∀ q ∈ K, ‖q - p_rep‖ ≤ (1 / 2 : ℝ) := fun q hq ↦ by
    rw [mem_omegaP_iff] at hq
    have hq0 : 0 ≤ q 0 := hq.1 0
    have hq1 : q 0 ≤ 1 := by simpa using hq.2
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, p_rep]
    nlinarith [hq0, hq1]
  have hK_ne : K.Nonempty := ⟨p_rep, hp_rep_K⟩
  have hK_cpt : IsCompact K := isCompact_omegaP 1 1
  have ha1 : ‖e₀‖ ≤ (1 : ℝ) := by simp [e₀, PiLp.norm_single]
  refine ⟨cellOsc_nonneg hp_rep_K hrad,
    (cellOsc_le hp_rep_K hrad ha1).trans_eq (one_mul _), ?_, ?_⟩
  · intro hr0
    refine le_antisymm ?_ (cellOsc_nonneg hp_rep_K hrad)
    rw [cellOsc_def]
    refine csSup_le ⟨_, p_rep, hp_rep_K, rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    dsimp only
    rw [mem_omegaP_iff] at hq
    have h0 : (if ⟪e₀, (0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ < r then (1 : ℝ) else 0) = 0 := by
      simp [not_lt.mpr hr0]
    have hq0 : 0 ≤ q 0 := hq.1 0
    have heq_p : ⟪e₀, p_rep⟫_ℝ = 1 / 2 := he0_in p_rep
    have heq_q : ⟪e₀, q⟫_ℝ = q 0 := he0_in q
    rw [heq_p, heq_q]
    have hint0 : ∀ v ∈ Set.uIcc (1 / 2 : ℝ) (q 0),
        (if v < r then (1 : ℝ) else 0) -
          (if ⟪e₀, (0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ < r then (1 : ℝ) else 0) = 0 := by
      intro v hv
      rw [Set.mem_uIcc] at hv
      have hv0 : 0 ≤ v := by rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      rw [h0, sub_zero, ite_eq_right_iff]; intro hvr; linarith
    rw [intervalIntegral.integral_congr hint0, intervalIntegral.integral_zero]
  · intro hr0 hr12
    have he_extr := cellOsc_eq_max_extr hK_ne hK_cpt p_rep 0 e₀ r
    have hinf : sInf ((fun q ↦ ⟪e₀, q⟫_ℝ) '' K) = 0 := by
      refine IsLeast.csInf_eq ⟨⟨0, mem_omegaP_iff.mpr ⟨fun _ ↦ le_rfl, by simp⟩, by simp⟩, ?_⟩
      rintro _ ⟨q, hq, rfl⟩; dsimp only; rw [he0_in]; exact (mem_omegaP_iff.mp hq).1 0
    have hsup : sSup ((fun q ↦ ⟪e₀, q⟫_ℝ) '' K) = 1 := by
      refine IsGreatest.csSup_eq ⟨⟨e₀, mem_omegaP_iff.mpr ⟨fun i ↦ by fin_cases i; simp [e₀],
        by simp [e₀]⟩, by dsimp only; rw [he0_in]; simp [e₀]⟩, ?_⟩
      rintro _ ⟨q, hq, rfl⟩; dsimp only; rw [he0_in]; simpa using (mem_omegaP_iff.mp hq).2
    have he0_rep : ⟪e₀, p_rep⟫_ℝ = 1 / 2 := he0_in p_rep
    have he0_zero : ⟪e₀, (0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ = 0 := by simp
    rw [he_extr, hinf, hsup, he0_rep, he0_zero]
    simp only [hr0, ↓reduceIte]
    have hright : ∫ v in (1 / 2 : ℝ)..1, ((if v < r then (1 : ℝ) else 0) - 1) = -(1 / 2) := by
      have hc : ∫ v in (1 / 2 : ℝ)..1, ((if v < r then (1 : ℝ) else 0) - 1) =
          ∫ _ in (1 / 2 : ℝ)..1, (-1 : ℝ) := by
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), Set.mem_Icc] at hv
        have hnv : ¬ v < r := not_lt.mpr (hr12.trans hv.1)
        simp [hnv]
      rw [hc, intervalIntegral.integral_const]; norm_num
    have hleft : ∫ v in (1 / 2 : ℝ)..0, ((if v < r then (1 : ℝ) else 0) - 1) = 1 / 2 - r := by
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      have hint1 : IntervalIntegrable (fun v : ℝ ↦ -(if v < r then (1 : ℝ) else 0) + 1)
          volume 0 r :=
        ((Antitone.intervalIntegrable fun _ _ h ↦ by split_ifs <;> linarith).neg).add
          intervalIntegrable_const
      have hint2 : IntervalIntegrable (fun v : ℝ ↦ -(if v < r then (1 : ℝ) else 0) + 1)
          volume r (1 / 2) :=
        ((Antitone.intervalIntegrable fun _ _ h ↦ by split_ifs <;> linarith).neg).add
          intervalIntegrable_const
      have hsub_eq : (fun v : ℝ ↦ -((if v < r then (1 : ℝ) else 0) - 1)) =
          fun v ↦ -(if v < r then (1 : ℝ) else 0) + 1 := funext fun v ↦ by ring
      rw [hsub_eq, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hI1 : ∫ v in (0 : ℝ)..r, (-(if v < r then (1 : ℝ) else 0) + 1) = 0 := by
        have hc : ∫ v in (0 : ℝ)..r, (-(if v < r then (1 : ℝ) else 0) + 1) =
            ∫ _ in (0 : ℝ)..r, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [Measure.ae_ne volume r] with v hne hv
          rw [Set.uIoc_of_le hr0.le, Set.mem_Ioc] at hv
          simp [lt_of_le_of_ne hv.2 hne]
        rw [hc, intervalIntegral.integral_zero]
      have hI2 : ∫ v in r..(1 / 2 : ℝ), (-(if v < r then (1 : ℝ) else 0) + 1) = 1 / 2 - r := by
        have hc : ∫ v in r..(1 / 2 : ℝ), (-(if v < r then (1 : ℝ) else 0) + 1) =
            ∫ _ in r..(1 / 2 : ℝ), (1 : ℝ) := by
          refine intervalIntegral.integral_congr fun v hv ↦ ?_
          rw [Set.uIcc_of_le hr12, Set.mem_Icc] at hv
          simp [not_lt.mpr hv.1]
        rw [hc, intervalIntegral.integral_const]; norm_num
      rw [hI1, hI2, zero_add]
    rw [hleft, hright, max_eq_left (by linarith)]

/-- **Source-statement counterexample for verbatim Proposition 4.10 (L1388–1398)**:
omitting the factor of `2` in front of `exp(-n ε² / (2 λ T²))` on the two-sided cell-oscillation
event `|...| ≥ 2 ε ā ρ` fails on a non-degenerate compact cell `K = Ω_p = [0, 1]` (`p_rep = 1/2`,
`ρ = 1/2 > 0`, `2 ε ā ρ = 23/100 > 0`) under all Assumptions 1*–3* (`m = 1`, `n = 2 > m`,
`T = λ = 2`, conditional expectation given `(a₁, ..., aₙ)`). -/
theorem not_prop_410_verbatim :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin 1) × ℝ) 2)
      (d pStar : EuclideanSpace ℝ (Fin 1)) (K : Set (EuclideanSpace ℝ (Fin 1)))
      (p_rep : EuclideanSpace ℝ (Fin 1)) (ρ : ℝ) (n : ℕ) (ε δ K₀ t : ℝ),
      1 < n ∧ 0 < ε ∧ 0 < δ ∧ δ < (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) ∧ 2 < K₀ ∧ 0 < t ∧
      0 < ρ ∧ p_rep ∈ K ∧ IsCompact K ∧ K ⊆ omegaP 1 1 ∧
      (∀ q ∈ K, ‖q - p_rep‖ ≤ ρ) ∧ (∃ q ∈ K, ‖q - p_rep‖ = ρ) ∧
      0 < 2 * ε * 1 * ρ ∧
      IsRegenerativeOLP P d pStar 1 2 1 1 1 (1 / 500) 5000 ∧
      (let lam := ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ
       let rhs := Real.exp (-(n : ℝ) * ε ^ 2 / (2 * lam * 2 ^ 2)) +
         (2 * Real.exp (-(δ ^ 2 * t / ((lam - δ) ^ 2 * lam ^ 2 * 2 ^ 2))) +
           Real.exp ((2 * δ - (K₀ - 2) / K₀ * ε) * t))
       rhs < μ.real {ω | |(1 / (n : ℝ)) * ∑ s ∈ Finset.range n,
           cellOsc K p_rep pStar (P.value s ω).1 (P.value s ω).2 -
           (1 / (n : ℝ)) * ∑ s ∈ Finset.range n,
             condExp (MeasurableSpace.comap (fun ω (j : Fin n) ↦ (P.value j.1 ω).1)
                 inferInstance)
               μ (fun ω' ↦ cellOsc K p_rep pStar (P.value s ω').1 (P.value s ω').2) ω| ≥
         2 * ε * 1 * ρ}) := by
  let ν₁ : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 0
  let ν₂ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 (1 / 10000)
  let ν₃ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hν₁_prob : IsProbabilityMeasure ν₁ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hν₂_prob : IsProbabilityMeasure ν₂ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hν₃_prob : IsProbabilityMeasure ν₃ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let w₁ : ℝ≥0∞ := ENNReal.ofReal (499 / 1000)
  let w₃ : ℝ≥0∞ := ENNReal.ofReal (1 / 500)
  let ν₁₂ : Measure ℝ := w₁ • ν₁ + w₁ • ν₂
  let ν : Measure ℝ := ν₁₂ + w₃ • ν₃
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, ν₁₂, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, w₁, w₃]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hν_top : ∀ s : Set ℝ, ν s ≤ 1 := fun s ↦ (measure_mono (Set.subset_univ s)).trans_eq
    measure_univ
  have hw₁_ne : w₁ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hw₃_ne : w₃ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hν₁₂_finite : IsFiniteMeasure ν₁₂ := ⟨by
    simp only [ν₁₂, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, w₁]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩
  have hν_apply (s : Set ℝ) :
      (ν s).toReal = (499 / 1000 : ℝ) * (ν₁ s).toReal + (499 / 1000 : ℝ) * (ν₂ s).toReal +
        (1 / 500 : ℝ) * (ν₃ s).toReal := by
    have h1 : ν₁ s ≠ ⊤ := measure_ne_top ν₁ s
    have h2 : ν₂ s ≠ ⊤ := measure_ne_top ν₂ s
    have h3 : ν₃ s ≠ ⊤ := measure_ne_top ν₃ s
    simp only [ν, ν₁₂, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hw1r : w₁.toReal = 499 / 1000 := ENNReal.toReal_ofReal (by norm_num)
    have hw3r : w₃.toReal = 1 / 500 := ENNReal.toReal_ofReal (by norm_num)
    rw [hw1r, hw3r]
  have hν_Ioc : ∀ᵐ x ∂ν, x ∈ Set.Ioc (-1 : ℝ) 1 := by
    have h1 : ∀ᵐ x ∂ν₁, x ∈ Set.Ioc (-1 : ℝ) 1 :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ ⟨h.1, h.2.trans (by norm_num)⟩
    have h2 : ∀ᵐ x ∂ν₂, x ∈ Set.Ioc (-1 : ℝ) 1 :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ h ↦
        ⟨by linarith [h.1], h.2.trans (by norm_num)⟩
    have h3 : ∀ᵐ x ∂ν₃, x ∈ Set.Ioc (-1 : ℝ) 1 :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ h ↦
        ⟨by linarith [h.1], h.2⟩
    rw [ae_iff]; simp only [ν, ν₁₂, add_apply, smul_apply, smul_eq_mul,
      ae_iff.mp h1, ae_iff.mp h2, ae_iff.mp h3, mul_zero, add_zero]
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hX_meas (k : ℕ) : Measurable (X k) := measurable_pi_apply k
  have heval_map (k : ℕ) : μ.map (X k) = ν :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) k).map_eq
  let P : DiscreteRegenerativeProcess (ℕ → ℝ) μ (EuclideanSpace ℝ (Fin 1) × ℝ) 2 :=
    { cycleLen := fun _ _ ↦ 2
      cycleVal := fun k ω _ ↦ (e₀, X k ω)
      cycleLen_pos := fun _ _ ↦ by norm_num
      cycleLen_le := fun _ _ ↦ le_rfl
      measurable_cycleLen := fun _ ↦ measurable_const
      measurable_cycleVal := fun k ↦ measurable_pi_iff.mpr fun _ ↦
        measurable_const.prodMk (hX_meas k)
      iIndepFun_cycle := by
        let g : ℕ → ℝ → ℕ × (ℕ → EuclideanSpace ℝ (Fin 1) × ℝ) :=
          fun _ r ↦ (2, fun _ ↦ (e₀, r))
        have hg : ∀ k, Measurable (g k) := fun _ ↦ measurable_const.prodMk
          (measurable_pi_iff.mpr fun _ ↦ measurable_const.prodMk measurable_id)
        exact (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).comp g hg
      identDistrib_cycle := fun k ↦
        (Measure.identDistrib_eval_infinitePi ν k 0).comp (measurable_const.prodMk
          (measurable_pi_iff.mpr fun _ ↦ measurable_const.prodMk measurable_id)) }
  let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 / 2 : ℝ)
  have hX_ae_Ioc : ∀ᵐ ω ∂μ, ω 0 ∈ Set.Ioc (-1 : ℝ) 1 :=
    (ae_map_iff (hX_meas 0).aemeasurable measurableSet_Ioc).mp (by rw [heval_map 0]; exact hν_Ioc)
  have hlen2 : ∫ ω : ℕ → ℝ, (P.cycleLen 0 ω : ℝ) ∂μ = 2 := by
    simp [P, integral_const, probReal_univ]
  have he0_in (v : EuclideanSpace ℝ (Fin 1)) : ⟪e₀, v⟫_ℝ = v 0 := by
    rw [PiLp.inner_apply]; simp [e₀, PiLp.single_apply]
  have hval_fst (s : ℕ) (ω : ℕ → ℝ) : (P.value s ω).1 = e₀ := by
    rw [DiscreteRegenerativeProcess.value_def]
  have harr0 (ω : ℕ → ℝ) : P.arrivalTime 0 ω = 0 := P.arrivalTime_zero ω
  have harr1 (ω : ℕ → ℝ) : P.arrivalTime 1 ω = 2 := by
    simp [DiscreteRegenerativeProcess.arrivalTime_succ,
      DiscreteRegenerativeProcess.arrivalTime_zero,
      P]
  have hrc0 (ω : ℕ → ℝ) : P.renewalCount 0 ω = 0 :=
    P.renewalCount_eq_iff.mpr ⟨by rw [harr0], by rw [harr1]; norm_num⟩
  have hrc1 (ω : ℕ → ℝ) : P.renewalCount 1 ω = 0 :=
    P.renewalCount_eq_iff.mpr ⟨by rw [harr0]; norm_num, by rw [harr1]; norm_num⟩
  have hval0 (ω : ℕ → ℝ) : P.value 0 ω = (e₀, ω 0) := by
    rw [DiscreteRegenerativeProcess.value_def, hrc0]
  have hval1 (ω : ℕ → ℝ) : P.value 1 ω = (e₀, ω 0) := by
    rw [DiscreteRegenerativeProcess.value_def, hrc1]
  have hν₁_Ioi (v : ℝ) (hv : 0 ≤ v) : (ν₁ (Set.Ioi v)).toReal = 0 := by
    have hinter : Set.Ioi v ∩ Set.Ioc (-1 : ℝ) 0 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h1 _ h3; linarith
    dsimp only [ν₁]
    rw [TauCeti.Probability.uniformMeasure_apply, hinter, measure_empty, mul_zero,
      ENNReal.toReal_zero]
  have hν_Ioi_diff (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
      (1 / 500 : ℝ) * q ≤ |(ν (Set.Ioi q)).toReal - (ν (Set.Ioi 0)).toReal| ∧
        |(ν (Set.Ioi q)).toReal - (ν (Set.Ioi 0)).toReal| ≤ 5000 * q := by
    rw [hν_apply, hν_apply, hν₁_Ioi q hq.1, hν₁_Ioi 0 le_rfl, mul_zero, zero_add, zero_add]
    have h3q := uniformMeasure_Ioi_Icc (a := (0 : ℝ)) (b := 1) (by norm_num) hq.1 hq.2
    have h30 := uniformMeasure_Ioi_Icc (a := (0 : ℝ)) (b := 1) (by norm_num) le_rfl (by norm_num)
    have h20 := uniformMeasure_Ioi_Icc (a := (0 : ℝ)) (b := 1 / 10000)
      (by norm_num) le_rfl (by norm_num)
    have h2_diff : 0 ≤ (ν₂ (Set.Ioi 0)).toReal - (ν₂ (Set.Ioi q)).toReal ∧
        (ν₂ (Set.Ioi 0)).toReal - (ν₂ (Set.Ioi q)).toReal ≤ 10000 * q := by
      by_cases hq2 : q ≤ 1 / 10000
      · have h2q := uniformMeasure_Ioi_Icc (a := (0 : ℝ)) (b := 1 / 10000)
          (by norm_num) hq.1 hq2
        dsimp only [ν₂]; rw [h20, h2q]
        have hdiff : (1 / 10000 - 0) / (1 / 10000 - 0) - (1 / 10000 - q) / (1 / 10000 - 0) =
            10000 * q := by ring
        rw [hdiff]; constructor <;> linarith [hq.1]
      · push Not at hq2
        have h2q : (ν₂ (Set.Ioi q)).toReal = 0 := by
          have hinter : Set.Ioi q ∩ Set.Ioc (0 : ℝ) (1 / 10000) = ∅ := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc,
              Set.mem_empty_iff_false, iff_false, not_and]; intro h1 _ h3; linarith
          dsimp only [ν₂]
          rw [TauCeti.Probability.uniformMeasure_apply, hinter, measure_empty, mul_zero,
            ENNReal.toReal_zero]
        dsimp only [ν₂]; rw [h20, h2q]; norm_num; linarith
    dsimp only [ν₃]; rw [h3q, h30]
    have habs : |(499 / 1000 : ℝ) * (ν₂ (Set.Ioi q)).toReal + (1 / 500 : ℝ) * ((1 - q) / (1 - 0)) -
        ((499 / 1000 : ℝ) * (ν₂ (Set.Ioi 0)).toReal + (1 / 500 : ℝ) * ((1 - 0) / (1 - 0)))| =
        (499 / 1000 : ℝ) * ((ν₂ (Set.Ioi 0)).toReal - (ν₂ (Set.Ioi q)).toReal) +
          (1 / 500 : ℝ) * q := by
      rw [← abs_neg]
      have hpos : 0 ≤ (499 / 1000 : ℝ) * ((ν₂ (Set.Ioi 0)).toReal - (ν₂ (Set.Ioi q)).toReal) +
          (1 / 500 : ℝ) * q := by linarith [h2_diff.1, hq.1]
      rw [show -((499 / 1000 : ℝ) * (ν₂ (Set.Ioi q)).toReal +
          (1 / 500 : ℝ) * ((1 - q) / (1 - 0)) -
          ((499 / 1000 : ℝ) * (ν₂ (Set.Ioi 0)).toReal + (1 / 500 : ℝ) * ((1 - 0) / (1 - 0)))) =
          (499 / 1000 : ℝ) * ((ν₂ (Set.Ioi 0)).toReal - (ν₂ (Set.Ioi q)).toReal) +
            (1 / 500 : ℝ) * q by ring, abs_of_nonneg hpos]
    rw [habs]; constructor <;> linarith [h2_diff.1, h2_diff.2, hq.1]
  have hsubg1 : cycleDualSubgrad d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
      (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ 0 0 ≥ 1 / 2 := by
    rw [cycleDualSubgrad_def, PiLp.smul_apply, smul_eq_mul, hlen2]
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ e₀
    have hint : Integrable (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.Icc 1 (P.cycleLen 0 ω),
        olpSubgrad d 0 (P.cycleVal 0 ω (j - 1)).1 (P.cycleVal 0 ω (j - 1)).2) μ := by
      simp only [P, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      refine Integrable.of_bound ?_ (2 * (‖d‖ + 1)) (ae_of_all μ fun ω ↦ ?_)
      · have hint1 : Measurable (fun ω : ℕ → ℝ ↦ olpSubgrad d 0 e₀ (X 0 ω)) := by
          simp_rw [olpSubgrad_eq_sub_smul]
          have hind : Measurable (fun ω : ℕ → ℝ ↦ if ⟪e₀, (0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ < X 0 ω
              then (1 : ℝ) else 0) :=
            Measurable.ite (measurableSet_lt measurable_const (hX_meas 0))
              measurable_const measurable_const
          exact (measurable_const : Measurable fun _ : ℕ → ℝ ↦ d).sub
            (hind.smul (measurable_const : Measurable fun _ : ℕ → ℝ ↦ e₀))
        exact (hint1.add hint1).aestronglyMeasurable
      · refine (norm_add_le _ _).trans ?_
        have hbd : ‖olpSubgrad d 0 e₀ (X 0 ω)‖ ≤ ‖d‖ + 1 := by
          rw [olpSubgrad_eq_sub_smul]; refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_smul, Real.norm_eq_abs]; split_ifs <;> simp [e₀, PiLp.norm_single]
        linarith
    rw [← he0_in]
    have hL_ge : (1 : ℝ) ≤ L (∫ ω : ℕ → ℝ, ∑ j ∈ Finset.Icc 1 (P.cycleLen 0 ω),
        olpSubgrad d 0 (P.cycleVal 0 ω (j - 1)).1 (P.cycleVal 0 ω (j - 1)).2 ∂μ) := by
      rw [← L.integral_comp_comm hint]
      have hpt : (fun ω : ℕ → ℝ ↦ L (∑ j ∈ Finset.Icc 1 (P.cycleLen 0 ω),
          olpSubgrad d 0 (P.cycleVal 0 ω (j - 1)).1 (P.cycleVal 0 ω (j - 1)).2)) =
          fun ω ↦ (3 : ℝ) - 2 * (if 0 < ω 0 then (1 : ℝ) else 0) := by
        ext ω; change ⟪e₀, _⟫_ℝ = _
        simp only [P, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
          Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), X, he0_in, d, e₀]
        by_cases h : 0 < ω 0 <;> simp [h]; norm_num
      have hge : ∀ ω : ℕ → ℝ, (1 : ℝ) ≤ (3 : ℝ) - 2 * (if 0 < ω 0 then (1 : ℝ) else 0) :=
        fun ω ↦ by split_ifs <;> norm_num
      have hint_pt : Integrable (fun ω : ℕ → ℝ ↦
          (3 : ℝ) - 2 * (if 0 < ω 0 then (1 : ℝ) else 0)) μ :=
        (integrable_const _).sub ((Integrable.of_bound
          (Measurable.ite (measurableSet_lt measurable_const (hX_meas 0))
            measurable_const measurable_const).aestronglyMeasurable 1
          (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)).const_mul 2)
      rw [hpt]
      calc (1 : ℝ) = ∫ _ : ℕ → ℝ, (1 : ℝ) ∂μ := by simp [integral_const, probReal_univ]
        _ ≤ ∫ ω : ℕ → ℝ, (3 : ℝ) - 2 * (if 0 < ω 0 then (1 : ℝ) else 0) ∂μ :=
          integral_mono (integrable_const _) hint_pt hge
    change (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * L _
    linarith
  have hOLP : IsRegenerativeOLP P d 0 1 2 1 1 1 (1 / 500) 5000 :=
    { hd_under_pos := one_pos, hd_bounds := fun i ↦ by rw [Fin.eq_zero i]; norm_num [d]
      hrbar_pos := one_pos, habar_pos := one_pos, hlamMin_pos := one_pos
      hlamDens_pos := by norm_num, hmuDens_pos := by norm_num
      hfst_iIndep := by
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S B _
        dsimp only [P]
        by_cases hmem : ∀ s ∈ S, e₀ ∈ B s
        · have hL : (⋂ i ∈ S, (fun _ : ℕ → ℝ ↦ e₀) ⁻¹' B i) = Set.univ := by
            ext _; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
            exact fun i hi ↦ hmem i hi
          rw [hL, measure_univ, Finset.prod_eq_one fun x hx ↦ by
            rw [show (fun _ : ℕ → ℝ ↦ e₀) ⁻¹' B x = Set.univ from by
                ext _; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact hmem x hx,
              measure_univ]]
        · push Not at hmem; obtain ⟨s, hs, hns⟩ := hmem
          rw [show (⋂ i ∈ S, (fun _ : ℕ → ℝ ↦ e₀) ⁻¹' B i) = ∅ by
              ext _; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false,
                iff_false]; exact fun hf ↦ hns (hf s hs),
            measure_empty, Finset.prod_eq_zero hs (by
              simp only [Set.preimage, hns, Set.ofPred_false, measure_empty])]
      hfst_ident := fun _ ↦ by
        dsimp only [P]
        exact IdentDistrib.refl measurable_const.aemeasurable
      hfst_indep_len := by
        rw [show P.cycleLen 0 = fun _ ↦ 2 from rfl,
          show (fun ω s ↦ (P.cycleVal 0 ω s).1) = fun _ _ ↦ e₀ from rfl]
        exact ProbabilityTheory.indepFun_const_left (2 : ℕ) _
      ha_bdd := ae_of_all μ fun _ _ _ ↦ by
        simp [P, e₀, PiLp.norm_single]
      hr_bdd := hX_ae_Ioc.mono fun ω hω s _ ↦ by
        dsimp only [P, X]
        exact abs_le.mpr ⟨by linarith [hω.1], hω.2⟩
      hM_lambdaMin := by
        have hout : outerProd e₀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; fin_cases i; fin_cases j; simp [outerProd_apply, e₀]
        simp only [P, integral_const, probReal_univ, one_smul, hout, Matrix.lambdaMin_one, le_rfl]
      hdens := fun i hi _ q hq ↦ by
        have hS1 : {ω : ℕ → ℝ | i ≤ P.cycleLen 0 ω} = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun _ ↦ (Finset.mem_Icc.mp hi).2
        simp only [hS1, cond_univ]
        dsimp only [P]
        have hmap_a : μ.map (fun _ : ℕ → ℝ ↦ e₀) = Measure.dirac e₀ := by
          rw [Measure.map_const, measure_univ, one_smul]
        have hprod_eq : (Measure.dirac e₀).prod ν = ν.map (Prod.mk e₀) := by
          refine Measure.ext_prod fun {s t} hs ht ↦ ?_
          rw [Measure.prod_prod, Measure.map_apply measurable_prodMk_left (hs.prod ht),
            Measure.dirac_apply' _ hs]
          by_cases he : e₀ ∈ s
          · simp [he, show Prod.mk e₀ ⁻¹' (s ×ˢ t) = t from by ext _; simp [he]]
          · simp [he, show Prod.mk e₀ ⁻¹' (s ×ˢ t) = ∅ from by ext _; simp [he]]
        have hcomp_eq : μ.map (fun ω ↦ (e₀, X 0 ω)) =
            (μ.map fun _ : ℕ → ℝ ↦ e₀).compProd (Kernel.const _ ν) := by
          rw [show (fun ω : ℕ → ℝ ↦ (e₀, X 0 ω)) = Prod.mk e₀ ∘ X 0 from rfl,
            ← Measure.map_map measurable_prodMk_left (hX_meas 0), heval_map 0, hmap_a,
            Measure.compProd_const, hprod_eq]
        have hcd := condDistrib_ae_eq_of_measure_eq_compProd measurable_const.aemeasurable
          (hX_meas 0).aemeasurable hcomp_eq
        have hae_e0 : ∀ᵐ x ∂(μ.map fun _ : ℕ → ℝ ↦ e₀), x = e₀ := by
          rw [hmap_a]; exact (ae_dirac_iff (measurableSet_singleton e₀)).mpr rfl
        have hq_mem := mem_omegaP_iff.mp hq
        have hq0 : q 0 ∈ Set.Icc (0 : ℝ) 1 := by
          have hsum := hq_mem.2; simp only [Fin.sum_univ_one, div_one] at hsum
          exact ⟨hq_mem.1 0, hsum⟩
        filter_upwards [hcd, hae_e0] with x hx_cd hx_eq
        subst hx_eq; rw [hx_cd, Kernel.const_apply, he0_in q, he0_in 0, PiLp.zero_apply,
          sub_zero, abs_of_nonneg (hq_mem.1 0)]
        exact hν_Ioi_diff (q 0) hq0
      hpStar_nn := fun _ ↦ le_rfl
      hpStar_min := fun p hp ↦ by
        simp only [cycleDualObj_def, P, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from by decide,
          Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.cast_ofNat, integral_const,
          probReal_univ, smul_eq_mul, X]
        have hX0_int : Integrable (fun ω : ℕ → ℝ ↦ ω 0) μ :=
          Integrable.of_bound (hX_meas 0).aestronglyMeasurable 1 (hX_ae_Ioc.mono fun ω h ↦ by
            rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [h.1], h.2⟩)
        have hI : ∀ q : EuclideanSpace ℝ (Fin 1),
            (1 / (1 * 2) : ℝ) * ∫ ω : ℕ → ℝ, olpH d q e₀ (ω 0) + olpH d q e₀ (ω 0) ∂μ =
              ∫ ω : ℕ → ℝ, olpH d q e₀ (ω 0) ∂μ := fun q ↦ by
          have hi := integrable_olpH d q (integrable_const e₀) hX0_int
          rw [integral_add hi hi]; ring
        rw [hI 0, hI p]
        refine integral_mono (integrable_olpH d 0 (integrable_const e₀) hX0_int)
          (integrable_olpH d p (integrable_const e₀) hX0_int) fun ω ↦ ?_
        simp only [olpH_def, inner_zero_right, sub_zero, zero_add]
        have hdp : ⟪d, p⟫_ℝ = (3 / 2 : ℝ) * p 0 := by rw [PiLp.inner_apply]; simp [d, mul_comm]
        rw [hdp, he0_in p]
        exact max_le (by linarith [hp 0, le_max_right (ω 0 - p 0) 0, le_max_left (ω 0 - p 0) 0])
          (add_nonneg (mul_nonneg (by norm_num) (hp 0)) (le_max_right _ _))
      hstrict_comp := fun i ↦ by
        rw [Fin.eq_zero i]; exact ⟨fun _ ↦ by linarith [hsubg1], fun _ ↦ rfl⟩ }
  let K : Set (EuclideanSpace ℝ (Fin 1)) := omegaP 1 1
  let p_rep : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hK_ne : K.Nonempty := ⟨0, mem_omegaP_iff.mpr ⟨fun _ ↦ le_rfl, by simp⟩⟩
  have hK_cpt : IsCompact K := isCompact_omegaP 1 1
  have hp_rep_K : p_rep ∈ K :=
    mem_omegaP_iff.mpr ⟨fun i ↦ by fin_cases i; norm_num [p_rep], by simp [p_rep]; norm_num⟩
  have hrad : ∀ q ∈ K, ‖q - p_rep‖ ≤ (1 / 2 : ℝ) := fun q hq ↦ by
    rw [mem_omegaP_iff] at hq
    have hq0 : 0 ≤ q 0 := hq.1 0
    have hq1 : q 0 ≤ 1 := by simpa using hq.2
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, p_rep]
    nlinarith [hq0, hq1]
  have hex_rad : ∃ q ∈ K, ‖q - p_rep‖ = (1 / 2 : ℝ) := by
    refine ⟨0, mem_omegaP_iff.mpr ⟨fun _ ↦ le_rfl, by simp⟩, ?_⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp [p_rep]
  let φ : ℝ → ℝ := fun r ↦ cellOsc K p_rep 0 e₀ r
  have hφ_meas : Measurable φ := measurable_cellOsc hK_ne hK_cpt p_rep 0 |>.comp
    (measurable_const.prodMk measurable_id)
  have hφ_bounds (r : ℝ) : 0 ≤ φ r ∧ φ r ≤ 1 / 2 :=
    ⟨(cellOsc_unit_box_eval r).1, (cellOsc_unit_box_eval r).2.1⟩
  have hφ_int_m (m' : Measure ℝ) [IsFiniteMeasure m'] : Integrable φ m' :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable (1 / 2) (ae_of_all m' fun r ↦ by
      rw [Real.norm_of_nonneg (hφ_bounds r).1]; exact (hφ_bounds r).2)
  have hφ_int_smul (w : ℝ≥0∞) (hw : w ≠ ⊤) (m' : Measure ℝ) [IsFiniteMeasure m'] :
      Integrable φ (w • m') := (hφ_int_m m').smul_measure hw
  have hE_split : ∫ r, φ r ∂ν =
      (499 / 1000 : ℝ) * ∫ r, φ r ∂ν₁ + (499 / 1000 : ℝ) * ∫ r, φ r ∂ν₂ +
        (1 / 500 : ℝ) * ∫ r, φ r ∂ν₃ := by
    have h12 : Integrable φ ν₁₂ :=
      (hφ_int_smul w₁ hw₁_ne ν₁).add_measure (hφ_int_smul w₁ hw₁_ne ν₂)
    rw [show ν = ν₁₂ + w₃ • ν₃ from rfl,
      integral_add_measure h12 (hφ_int_smul w₃ hw₃_ne ν₃),
      show ν₁₂ = w₁ • ν₁ + w₁ • ν₂ from rfl,
      integral_add_measure (hφ_int_smul w₁ hw₁_ne ν₁) (hφ_int_smul w₁ hw₁_ne ν₂),
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hw1r : w₁.toReal = 499 / 1000 := ENNReal.toReal_ofReal (by norm_num)
    have hw3r : w₃.toReal = 1 / 500 := ENNReal.toReal_ofReal (by norm_num)
    rw [hw1r, hw3r]
  have hE₁ : ∫ r, φ r ∂ν₁ = 0 := by
    have h0 : φ =ᵐ[ν₁] fun _ ↦ (0 : ℝ) :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun r hr ↦
        (cellOsc_unit_box_eval r).2.2.1 hr.2
    rw [integral_congr_ae h0, integral_zero]
  have hE₂_lo : (4999 / 10000 : ℝ) ≤ ∫ r, φ r ∂ν₂ := by
    have hpt : ∀ᵐ r ∂ν₂, (4999 / 10000 : ℝ) ≤ φ r :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun r hr ↦ by
        dsimp only [φ]
        rw [(cellOsc_unit_box_eval r).2.2.2 hr.1 (hr.2.trans (by norm_num))]
        linarith [hr.2]
    exact (by simp [integral_const, probReal_univ] :
      (4999 / 10000 : ℝ) = ∫ _, (4999 / 10000 : ℝ) ∂ν₂).symm ▸
      integral_mono_ae (integrable_const _) (hφ_int_m ν₂) hpt
  have hE₂_hi : ∫ r, φ r ∂ν₂ ≤ 1 / 2 :=
    (integral_mono (hφ_int_m ν₂) (integrable_const (1 / 2 : ℝ)) fun r ↦
      (hφ_bounds r).2).trans_eq (by simp [integral_const, probReal_univ])
  have hE₃_lo : 0 ≤ ∫ r, φ r ∂ν₃ := integral_nonneg fun r ↦ (hφ_bounds r).1
  have hE₃_hi : ∫ r, φ r ∂ν₃ ≤ 1 / 2 :=
    (integral_mono (hφ_int_m ν₃) (integrable_const (1 / 2 : ℝ)) fun r ↦
      (hφ_bounds r).2).trans_eq (by simp [integral_const, probReal_univ])
  have hE_eq : ∫ ω' : ℕ → ℝ, cellOsc K p_rep 0 e₀ (ω' 0) ∂μ = ∫ r, φ r ∂ν := by
    have hv : (fun ω' : ℕ → ℝ ↦ cellOsc K p_rep 0 e₀ (ω' 0)) = φ ∘ X 0 := rfl
    rw [hv, ← heval_map 0]
    exact (integral_map (hX_meas 0).aemeasurable hφ_meas.aestronglyMeasurable).symm
  have hE_bounds : (249 / 1000 : ℝ) ≤ ∫ r, φ r ∂ν ∧ ∫ r, φ r ∂ν ≤ 251 / 1000 := by
    rw [hE_split, hE₁]; constructor <;> linarith
  have hmA_eq :
      (MeasurableSpace.comap (fun ω (j : Fin 2) ↦ (P.value j.1 ω).1) inferInstance :
        MeasurableSpace (ℕ → ℝ)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    rintro s ⟨B, _, rfl⟩
    by_cases hB : (fun _ : Fin 2 ↦ e₀) ∈ B
    · convert MeasurableSet.univ; ext ω
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      convert hB using 1; funext j; exact hval_fst j.1 ω
    · convert MeasurableSet.empty; ext ω
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hmem; apply hB; convert hmem using 1; funext j; exact (hval_fst j.1 ω).symm
  have hsub_ev : {ω : ℕ → ℝ | ω 0 ∈ Set.Ioc (-1 : ℝ) (1 / 10000)} ⊆
      {ω : ℕ → ℝ | |(1 / ((2 : ℕ) : ℝ)) * ∑ s ∈ Finset.range 2,
          cellOsc K p_rep 0 (P.value s ω).1 (P.value s ω).2 -
        (1 / ((2 : ℕ) : ℝ)) * ∑ s ∈ Finset.range 2,
          condExp (MeasurableSpace.comap (fun ω (j : Fin 2) ↦ (P.value j.1 ω).1)
              inferInstance)
            μ (fun ω' ↦ cellOsc K p_rep 0 (P.value s ω').1 (P.value s ω').2) ω| ≥
        2 * (23 / 100 : ℝ) * 1 * (1 / 2)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_Ioc] at hω ⊢
    simp only [hmA_eq, condExp_bot, Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, hval0, hval1, hE_eq]
    have havg : (1 / 2 : ℝ) * (cellOsc K p_rep 0 e₀ (ω 0) + cellOsc K p_rep 0 e₀ (ω 0)) =
        cellOsc K p_rep 0 e₀ (ω 0) := by ring
    have hEavg : (1 / 2 : ℝ) * (∫ r, φ r ∂ν + ∫ r, φ r ∂ν) = ∫ r, φ r ∂ν := by ring
    rw [havg, hEavg]
    rcases le_or_gt (ω 0) 0 with hr0 | hr0
    · rw [show cellOsc K p_rep 0 e₀ (ω 0) = 0 from (cellOsc_unit_box_eval (ω 0)).2.2.1 hr0,
        zero_sub, abs_neg, abs_of_nonneg (by linarith [hE_bounds.1])]
      linarith [hE_bounds.1]
    · rw [show cellOsc K p_rep 0 e₀ (ω 0) = 1 / 2 - ω 0 from
          (cellOsc_unit_box_eval (ω 0)).2.2.2 hr0 (hω.2.trans (by norm_num))]
      have hpos : 0 ≤ (1 / 2 - ω 0) - ∫ r, φ r ∂ν := by linarith [hω.2, hE_bounds.2]
      rw [abs_of_nonneg hpos]; linarith [hω.2, hE_bounds.2]
  have hmeas_evt : (998 / 1000 : ℝ) ≤
      μ.real {ω : ℕ → ℝ | ω 0 ∈ Set.Ioc (-1 : ℝ) (1 / 10000)} := by
    have hmap : μ.real {ω : ℕ → ℝ | ω 0 ∈ Set.Ioc (-1 : ℝ) (1 / 10000)} =
        (ν (Set.Ioc (-1 : ℝ) (1 / 10000))).toReal := by
      change (μ (X 0 ⁻¹' Set.Ioc (-1 : ℝ) (1 / 10000))).toReal = _
      rw [← Measure.map_apply (hX_meas 0) measurableSet_Ioc, heval_map 0]
    rw [hmap, hν_apply]
    have h1 : (ν₁ (Set.Ioc (-1 : ℝ) (1 / 10000))).toReal = 1 := by
      have hinter : Set.Ioc (-1 : ℝ) (1 / 10000) ∩ Set.Ioc (-1 : ℝ) 0 = Set.Ioc (-1 : ℝ) 0 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.trans (by norm_num)⟩, h⟩⟩
      dsimp only [ν₁]
      rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    have h2 : (ν₂ (Set.Ioc (-1 : ℝ) (1 / 10000))).toReal = 1 := by
      have hinter : Set.Ioc (-1 : ℝ) (1 / 10000) ∩ Set.Ioc (0 : ℝ) (1 / 10000) =
          Set.Ioc (0 : ℝ) (1 / 10000) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, h⟩⟩
      dsimp only [ν₂]
      rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    rw [h1, h2]; linarith [ENNReal.toReal_nonneg (a := ν₃ (Set.Ioc (-1 : ℝ) (1 / 10000)))]
  have hexp_main : Real.exp (-((2 : ℕ) : ℝ) * (23 / 100 : ℝ) ^ 2 / (2 * 2 * 2 ^ 2)) <
      9935 / 10000 := by
    have hu : (529 / 80000 : ℝ) + 1 ≤ Real.exp (529 / 80000) :=
      by linarith [Real.add_one_le_exp (529 / 80000 : ℝ)]
    have hinv : Real.exp (-(529 / 80000 : ℝ)) ≤ (80000 / 80529 : ℝ) := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) hu).trans_eq (by norm_num)
    rw [show -((2 : ℕ) : ℝ) * (23 / 100 : ℝ) ^ 2 / (2 * 2 * 2 ^ 2) = -(529 / 80000 : ℝ) by
      norm_num]
    linarith
  have hexp20 : Real.exp (-20) < 1 / 1048576 := by
    convert exp_neg_pow2_lt (k := 20) (by decide) using 1; norm_num
  have he2 : Real.exp (-((1 / 20 : ℝ) ^ 2 * 1000000 / ((2 - 1 / 20) ^ 2 * 2 ^ 2 * 2 ^ 2))) ≤
      Real.exp (-20) := Real.exp_le_exp.mpr (by norm_num)
  have he3 : Real.exp ((2 * (1 / 20 : ℝ) - (6 - 2) / 6 * (23 / 100)) * 1000000) ≤
      Real.exp (-20) := Real.exp_le_exp.mpr (by norm_num)
  refine ⟨ℕ → ℝ, inferInstance, μ, inferInstance, P, d, 0, K, p_rep, 1 / 2, 2, 23 / 100,
    1 / 20, 6, 1000000, one_lt_two, by norm_num, by norm_num, by rw [hlen2]; norm_num, by norm_num,
    by norm_num, by norm_num, hp_rep_K, hK_cpt, Set.Subset.rfl, hrad, hex_rad, by norm_num, hOLP,
    ?_⟩
  simp only [hlen2]
  have hLHS : (998 / 1000 : ℝ) ≤ μ.real _ :=
    hmeas_evt.trans (measureReal_mono hsub_ev (measure_ne_top μ _))
  linarith

/-- **Source-statement counterexample for verbatim Proposition Q4 (L545–550, L1430)**: the sign
error `+ 2 exp(-n ε² / (2 λ T²)) · (2N)^m` makes the verbatim lower bound strictly exceed `1`. -/
theorem not_prop_Q4_verbatim :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin 1) × ℝ) 1)
      (d pStar : EuclideanSpace ℝ (Fin 1)) (n : ℕ) (ε δ K t : ℝ),
      1 < n ∧ 0 < ε ∧ 0 < δ ∧ δ < (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) ∧ 2 < K ∧ 0 < t ∧
      IsRegenerativeOLP P d pStar 1 2 1 1 1 (1 / 2) (1 / 2) ∧
      (let lam := ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ
       let q := max (1 / (1 + 1 / Real.sqrt 1))
         (1 / (1 + 1 / Real.sqrt 1 * (lam * 1 / (8 * (1 / 2) * 1 ^ 2)) ^ (1 / 3 : ℝ)))
       let N : ℕ := Int.toNat ⌊Real.log (1 * ε ^ 2 / (1 * 1 * Real.sqrt 1)) / Real.log q⌋ + 1
       μ.real {ω | ∀ p ∈ omegaP 1 1,
           -ε ^ 2 - 2 * ε * 1 * ‖pStar - p‖ + (lam * 1 / 32) * ‖pStar - p‖ ^ 2 ≤
             (1 / (n : ℝ)) * ∑ s ∈ Finset.range n,
               secondOrderKernel (P.value s ω).1 p pStar (P.value s ω).2} <
         1 - (1 : ℝ) * Real.exp (-(n : ℝ) * 1 ^ 2 / (4 * 1 ^ 2)) +
           2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * lam * 1 ^ 2)) * (2 * (N : ℝ)) ^ 1 -
           (2 * (N : ℝ)) ^ 1 *
             (2 * Real.exp (-(δ ^ 2 * t / ((lam - δ) ^ 2 * lam ^ 2 * 1 ^ 2))) +
               Real.exp ((2 * δ - (K - 2) / K * ε) * t))) := by
  obtain ⟨Ω, hM, μ, hP, P, d, _, _, _, _, _, hlam, hOLP⟩ := unifOLP_witness
  let q : ℝ := max (1 / (1 + 1 / Real.sqrt 1))
    (1 / (1 + 1 / Real.sqrt 1 * (1 * 1 / (8 * (1 / 2) * 1 ^ 2)) ^ (1 / 3 : ℝ)))
  have hq_lo : (1 / 2 : ℝ) ≤ q := le_trans (by norm_num) (le_max_left _ _)
  have h14_ge : (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 3 : ℝ) := by
    have hr := Real.rpow_le_rpow (by positivity) (by norm_num : (1 / 2 : ℝ) ^ (3 : ℕ) ≤ 1 / 4)
      (by positivity : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
  have hq_hi : q ≤ 2 / 3 := by
    refine max_le (by norm_num) ?_
    simp only [Real.sqrt_one, div_one, one_mul, one_pow, mul_one,
      show (1 : ℝ) / (8 * (1 / 2)) = 1 / 4 by norm_num]
    rw [div_le_iff₀ (by positivity)]; linarith
  have hlogq_neg : Real.log q < 0 := Real.log_neg (by linarith) (by linarith)
  have hlogq_le : Real.log q ≤ -(1 / 3 : ℝ) := (Real.log_le_log (by linarith) hq_hi).trans
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)])
  have hlog10k_lt : Real.log 10000 < 14 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hlt : (10000 : ℝ) < Real.exp 14 := by
      calc (10000 : ℝ) < (2 : ℝ) ^ (14 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (14 : ℕ) := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
        _ = Real.exp 14 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.log_lt_log (by norm_num) hlt).trans_eq (Real.log_exp 14)
  let arg : ℝ := 1 * (1 / 100 : ℝ) ^ 2 / (1 * 1 * Real.sqrt 1)
  have harg_eq : arg = 1 / 10000 := by simp [arg]; norm_num
  have hratio_ge : 1 < Real.log arg / Real.log q := by
    rw [harg_eq, lt_div_iff_of_neg hlogq_neg, one_mul]
    exact Real.log_lt_log (by norm_num) (by linarith)
  have hratio_le : Real.log arg / Real.log q ≤ 42 := by
    rw [harg_eq, ← neg_div_neg_eq, show -Real.log (1 / 10000 : ℝ) = Real.log 10000 by
      rw [one_div, Real.log_inv, neg_neg], div_le_iff₀ (by linarith)]
    linarith
  let N : ℕ := Int.toNat ⌊Real.log arg / Real.log q⌋ + 1
  have hN_ge : 2 ≤ N := by
    have hfl : (1 : ℤ) ≤ ⌊Real.log arg / Real.log q⌋ :=
      Int.le_floor.mpr (by exact_mod_cast hratio_ge.le)
    omega
  have hN_le : N ≤ 43 := by
    have hfl : ⌊Real.log arg / Real.log q⌋ ≤ 42 := Int.floor_le_iff.mpr (by norm_num; linarith)
    omega
  have h2N_lo : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ 1 := by
    rw [pow_one]; exact_mod_cast (by omega : 4 ≤ 2 * N)
  have h2N_hi : (2 * (N : ℝ)) ^ 1 ≤ 86 := by rw [pow_one]; exact_mod_cast (by omega : 2 * N ≤ 86)
  have hexp10 : Real.exp (-10) < 1 / 1024 := by
    convert exp_neg_pow2_lt (k := 10) (by decide) using 1; norm_num
  have he_main : (99 / 100 : ℝ) ≤ Real.exp (-(200 : ℝ) * (1 / 100) ^ 2 / (2 * 1 * 1 ^ 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 100 : ℝ)),
      show -(200 : ℝ) * (1 / 100) ^ 2 / (2 * 1 * 1 ^ 2) = -(1 / 100 : ℝ) by norm_num]
  have he_neg50 : Real.exp (-(200 : ℝ) * 1 ^ 2 / (4 * 1 ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by norm_num)
  have he_d1 : Real.exp (-((1 / 1000 : ℝ) ^ 2 * 10000000 / ((1 - 1 / 1000) ^ 2 * 1 ^ 2 * 1 ^ 2))) ≤
      Real.exp (-10) := Real.exp_le_exp.mpr (by norm_num)
  have he_d2 : Real.exp ((2 * (1 / 1000 : ℝ) - (3 - 2) / 3 * (1 / 100)) * 10000000) ≤
      Real.exp (-10) := Real.exp_le_exp.mpr (by norm_num)
  refine ⟨Ω, hM, μ, hP, P, d, 0, 200, 1 / 100, 1 / 1000, 3, 10000000, by norm_num, by norm_num,
    by norm_num, by rw [hlam]; norm_num, by norm_num, by norm_num, hOLP, ?_⟩
  simp only [hlam]
  have hLHS : μ.real {ω | ∀ p ∈ omegaP 1 1,
      -(1 / 100 : ℝ) ^ 2 - 2 * (1 / 100) * 1 * ‖(0 : EuclideanSpace ℝ (Fin 1)) - p‖ +
        (1 * 1 / 32) * ‖(0 : EuclideanSpace ℝ (Fin 1)) - p‖ ^ 2 ≤
        (1 / (200 : ℝ)) * ∑ s ∈ Finset.range 200,
          secondOrderKernel (P.value s ω).1 p 0 (P.value s ω).2} ≤ 1 := measureReal_le_one
  change _ < 1 - 1 * Real.exp (-((200 : ℕ) : ℝ) * 1 ^ 2 / (4 * 1 ^ 2)) +
      2 * Real.exp (-((200 : ℕ) : ℝ) * (1 / 100) ^ 2 / (2 * 1 * 1 ^ 2)) * (2 * (N : ℝ)) ^ 1 -
      (2 * (N : ℝ)) ^ 1 * (2 * Real.exp (-((1 / 1000 : ℝ) ^ 2 * 10000000 /
          ((1 - 1 / 1000) ^ 2 * 1 ^ 2 * 1 ^ 2))) +
        Real.exp ((2 * (1 / 1000 : ℝ) - (3 - 2) / 3 * (1 / 100)) * 10000000))
  norm_num only
  have hprod_lo : (2 * (99 / 100 : ℝ)) * 4 ≤
      2 * Real.exp (-(200 : ℝ) * (1 / 100) ^ 2 / (2 * 1 * 1 ^ 2)) * (2 * (N : ℝ)) ^ 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left he_main zero_le_two) h2N_lo (by norm_num) (by positivity)
  have hprod_hi : (2 * (N : ℝ)) ^ 1 * (2 * Real.exp (-((1 / 1000 : ℝ) ^ 2 * 10000000 /
      ((1 - 1 / 1000) ^ 2 * 1 ^ 2 * 1 ^ 2))) +
      Real.exp ((2 * (1 / 1000 : ℝ) - (3 - 2) / 3 * (1 / 100)) * 10000000)) ≤ 86 * (3 / 1024) :=
    mul_le_mul h2N_hi (by linarith) (by positivity) (by norm_num)
  linarith

end NonVacuityAndErrata

end Papers.arxiv_2209_08657

end
end
