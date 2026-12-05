module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Niccolò Pilloni and Claudio Saccon, "On an analytical method for the satellite problem revisited",
arXiv:2212.14243 (v1), https://arxiv.org/abs/2212.14243. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_14243.KeplerDelaunay

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order $J_2$ Brouwer/Von Zeipel Computation (`\bar{\mathcal{H}}`, `\mathcal{K}_2`, `S_2`)

This module formalizes the second-order $J_2$ Von Zeipel / Brouwer computation in Delaunay
variables: the exact second-order integrand `\bar{\mathcal{H}}`, the exact partial derivatives of
`\mathcal{H}_1` with respect to `L` and `G` (including the implicit eccentricity dependence of
`a / r` and `\nu`), the exact mean-anomaly average `\langle \bar{\mathcal{H}} \rangle_l =
\mathcal{K}_2 + L_2 \cos(2 g)` and double `(l, g)`-average `\mathcal{K}_2`, the second-order
homological equation for `\partial S_2 / \partial l`, and a complete verification and discrepancy
analysis of the explicit formulas printed in `arXiv:2212.14243v1`.

## Main declarations

* `Papers.arxiv_2212_14243.brouwerHBar`, `Papers.arxiv_2212_14243.hasDerivAt_oblateH1_L`,
  `Papers.arxiv_2212_14243.hasDerivAt_oblateH1_G`: exact second-order integrand
  `\bar{\mathcal{H}}` and full partial derivatives `\partial \mathcal{H}_1 / \partial L`,
  `\partial \mathcal{H}_1 / \partial G` for `0 < G < L`.
* `Papers.arxiv_2212_14243.brouwerK2`, `Papers.arxiv_2212_14243.brouwerL2`,
  `Papers.arxiv_2212_14243.lAvg_brouwerHBar`, `Papers.arxiv_2212_14243.doubleAvg_brouwerHBar`:
  exact second-order secular Hamiltonian `\mathcal{K}_2` (Brouwer's second-order secular term),
  long-periodic coefficient `L_2`, and exact mean-anomaly and double averages of `brouwerHBar`.
* `Papers.arxiv_2212_14243.vonZeipel_S2_homological_iff`,
  `Papers.arxiv_2212_14243.paper_S2_factor_counterexample`: exact second-order homological
  equation for `\partial S_2 / \partial l` and discrepancy witness for the printed prefactor.
* `Papers.arxiv_2212_14243.paperHBar0`, `Papers.arxiv_2212_14243.paperHBar3`,
  `Papers.arxiv_2212_14243.paperHBar6`, `Papers.arxiv_2212_14243.paperHBar`,
  `Papers.arxiv_2212_14243.paperK2`,
  `Papers.arxiv_2212_14243.paperHBar_eq_explicit_with_flipped_dG`,
  `Papers.arxiv_2212_14243.doubleAvg_paperHBar_eq_paperK2`: exact formalization of the printed
  `\bar{\mathcal{H}}` and `\mathcal{K}_2` formulas, structural identification of the partial
  derivative discrepancy, and proof that the `(l, g)`-average of `paperHBar` equals `paperK2`.
* `Papers.arxiv_2212_14243.brouwerHBar_ne_paperHBar_counterexample`,
  `Papers.arxiv_2212_14243.brouwerK2_ne_paperK2_counterexample`,
  `Papers.arxiv_2212_14243.benchmark_eccentric_inclined_orbit`: explicit rational evaluations and
  counterexample witnesses on the eccentric inclined orbit `(μ, R, L, G, H) = (1, 1, 5, 3, 1)`.

## Source correspondence

Formalizes Section 4 (lines 907--1111) of Niccolò Pilloni and Claudio Saccon,
*On an analytical method for the satellite problem revisited*, `arXiv:2212.14243v1`:
* `\label{condition-C-S-2}` (lines 910--926): `brouwerHBar`, `lAvg_brouwerHBar`,
  `doubleAvg_brouwerHBar`, `brouwerK2`, `brouwerL2`.
* `\label{condition-C-P-2}` (lines 943--960): `vonZeipel_S2_homological_iff`,
  `paper_S2_factor_counterexample`.
* Explicit `\bar{\mathcal{H}}_0, \bar{\mathcal{H}}_3, \bar{\mathcal{H}}_6` and `\mathcal{K}_2`
  (lines 1000--1087): `paperHBar0`, `paperHBar3`, `paperHBar6`, `paperHBar`, `paperK2`,
  `paperHBar_eq_explicit_with_flipped_dG`, `doubleAvg_paperHBar_eq_paperK2`.

## Formalization Notes

* In `arXiv:2212.14243v1` (line 946), the equation for `\partial S_2 / \partial l` prints the
  prefactor `-2 \mu^2 R^2 / L''^3` instead of `L''^3 / \mu^2` (obtained by dividing
  `\label{condition-C-P-2}` by `\partial \mathcal{H}_0 / \partial L = -\mu^2 / L^3`); see
  `vonZeipel_S2_homological_iff` and `paper_S2_factor_counterexample`.
* In `arXiv:2212.14243v1` (line 1004), the third term of `\bar{\mathcal{H}}` prints
  `\bar{\mathcal{H}}_6 (\mathbf{a}/\mathbf{r})^3` instead of
  `\bar{\mathcal{H}}_6 (\mathbf{a}/\mathbf{r})^6`.
* In `arXiv:2212.14243v1` (lines 1000--1087), the explicit expansion `paperHBar` and its exact
  `(l, g)`-average `paperK2` (`doubleAvg_paperHBar_eq_paperK2`) omit the implicit `(L, G)`
  dependence of `a / r` and `\nu` through `e = \sqrt{1 - (G / L)^2}` and flip the sign of the
  explicit `\partial \mathcal{H}_1 / \partial G` contribution
  (`paperHBar_eq_explicit_with_flipped_dG`). Consequently, `paperHBar` differs from `brouwerHBar`
  (`brouwerHBar_ne_paperHBar_counterexample`) and `paperK2` differs from the true second-order
  secular Hamiltonian `brouwerK2` (`brouwerK2_ne_paperK2_counterexample`).
-/

namespace Papers.arxiv_2212_14243

open MeasureTheory
open scoped Real

public section

/-! ### Part 1: Exact Second-Order Integrand `\bar{\mathcal{H}}` and Partial Derivatives -/

section ExactIntegrand

/-- Exact second-order Von Zeipel integrand `\bar{\mathcal{H}}(L, G, H, l, g)` from
`\label{condition-C-S-2}` (lines 910--926 of `arXiv:2212.14243v1`). -/
noncomputable def brouwerHBar (μ R L G H l g : ℝ) : ℝ :=
  (1 / 2) * deriv (fun L' ↦ deriv (keplerH0 μ) L') L *
      (deriv (fun l' ↦ brouwerS1 μ R L G H l' g) l) ^ 2 +
    deriv (fun L' ↦ oblateH1 μ R L' G H l g) L *
      deriv (fun l' ↦ brouwerS1 μ R L G H l' g) l +
    deriv (fun G' ↦ oblateH1 μ R L G' H l g) G *
      deriv (fun g' ↦ brouwerS1 μ R L G H l g') g

/-- Definitional equation for `brouwerHBar`. -/
theorem brouwerHBar_def (μ R L G H l g : ℝ) :
    brouwerHBar μ R L G H l g =
      (1 / 2) * deriv (fun L' ↦ deriv (keplerH0 μ) L') L *
          (deriv (fun l' ↦ brouwerS1 μ R L G H l' g) l) ^ 2 +
        deriv (fun L' ↦ oblateH1 μ R L' G H l g) L *
          deriv (fun l' ↦ brouwerS1 μ R L G H l' g) l +
        deriv (fun G' ↦ oblateH1 μ R L G' H l g) G *
          deriv (fun g' ↦ brouwerS1 μ R L G H l g') g := (rfl)

/-- Exact partial derivative `\partial \mathcal{H}_1 / \partial L` for `0 < G < L`, accounting for
both explicit `L`-dependence and implicit dependence of `radiusRatio` and `trueAnomaly` through
`delaunayEcc L G`. -/
theorem hasDerivAt_oblateH1_L (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G < L) (H l g : ℝ) :
    HasDerivAt (fun L' ↦ oblateH1 μ R L' G H l g)
      (let e := delaunayEcc L G
       let ν := trueAnomaly e l
       let ar := radiusRatio L G l
       let B := (-G ^ 2 + 3 * H ^ 2) + 3 * (G ^ 2 - H ^ 2) * Real.cos (2 * g + 2 * ν)
       (-6 / L) * oblateH1 μ R L G H l g +
         (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2)) *
           (3 * ar ^ 2 * B * (ar ^ 2 * Real.cos ν * (G ^ 2 / (e * L ^ 3))) -
             6 * ar ^ 3 * (G ^ 2 - H ^ 2) * Real.sin (2 * g + 2 * ν) *
               ((2 + e * Real.cos ν) * Real.sin ν / (e * L)))) L := by
  have hL : 0 < L := lt_trans hG hGL
  have he : 0 < delaunayEcc L G := delaunayEcc_pos hG hGL
  set e := delaunayEcc L G
  set ν := trueAnomaly e l
  set ar := radiusRatio L G l
  set B := (-G ^ 2 + 3 * H ^ 2) + 3 * (G ^ 2 - H ^ 2) * Real.cos (2 * g + 2 * ν)
  have hpre : HasDerivAt (fun L' ↦ μ ^ 4 * R ^ 2 / (4 * L' ^ 6 * G ^ 2))
      ((-6 / L) * (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2))) L := by
    have hden : HasDerivAt (fun L' ↦ 4 * L' ^ 6 * G ^ 2) (4 * (6 * L ^ 5) * G ^ 2) L := by
      simpa [mul_assoc] using (((hasDerivAt_pow 6 L).const_mul (4 : ℝ)).mul_const (G ^ 2))
    have hne : 4 * L ^ 6 * G ^ 2 ≠ 0 := by positivity
    convert (hasDerivAt_const L (μ ^ 4 * R ^ 2)).div hden hne using 1
    field_simp [hG.ne', hL.ne']; ring
  have har : HasDerivAt (fun L' ↦ radiusRatio L' G l ^ 3)
      (3 * ar ^ 2 * (ar ^ 2 * Real.cos ν * (G ^ 2 / (e * L ^ 3)))) L := by
    convert (hasDerivAt_radiusRatio_L hG hGL l).pow 3 using 1
  have hB : HasDerivAt
      (fun L' ↦ (-G ^ 2 + 3 * H ^ 2) +
        3 * (G ^ 2 - H ^ 2) * Real.cos (2 * g + 2 * trueAnomaly (delaunayEcc L' G) l))
      (-6 * (G ^ 2 - H ^ 2) * Real.sin (2 * g + 2 * ν) *
        ((2 + e * Real.cos ν) * Real.sin ν / (e * L))) L := by
    have hθ := ((hasDerivAt_trueAnomaly_L hG hGL l).const_mul (2 : ℝ)).const_add (2 * g)
    have hcos := (hθ.cos.const_mul (3 * (G ^ 2 - H ^ 2))).const_add (-G ^ 2 + 3 * H ^ 2)
    convert hcos using 1
    simp only [ν, e]; ring
  rw [funext fun L' ↦ oblateH1_def μ R L' G H l g]
  convert (hpre.mul har).mul hB using 1
  simp only [oblateH1_def, Pi.mul_apply, ar, ν, e]
  field_simp [hG.ne', hL.ne', he.ne']; ring

/-- Exact partial derivative `\partial \mathcal{H}_1 / \partial G` for `0 < G < L`, accounting for
both explicit `G`-dependence and implicit dependence of `radiusRatio` and `trueAnomaly` through
`delaunayEcc L G`. -/
theorem hasDerivAt_oblateH1_G (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G < L) (H l g : ℝ) :
    HasDerivAt (fun G' ↦ oblateH1 μ R L G' H l g)
      (let e := delaunayEcc L G
       let ν := trueAnomaly e l
       let ar := radiusRatio L G l
       let B := (-G ^ 2 + 3 * H ^ 2) + 3 * (G ^ 2 - H ^ 2) * Real.cos (2 * g + 2 * ν)
       (3 * μ ^ 4 * R ^ 2 * H ^ 2 / (2 * L ^ 6 * G ^ 3)) * ar ^ 3 *
           (Real.cos (2 * g + 2 * ν) - 1) +
         (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2)) *
           (3 * ar ^ 2 * B * (ar ^ 2 * Real.cos ν * (-G / (e * L ^ 2))) -
             6 * ar ^ 3 * (G ^ 2 - H ^ 2) * Real.sin (2 * g + 2 * ν) *
               (-((2 + e * Real.cos ν) * Real.sin ν) / (e * G)))) G := by
  have hL : 0 < L := lt_trans hG hGL
  have he : 0 < delaunayEcc L G := delaunayEcc_pos hG hGL
  set e := delaunayEcc L G
  set ν := trueAnomaly e l
  set ar := radiusRatio L G l
  set B := (-G ^ 2 + 3 * H ^ 2) + 3 * (G ^ 2 - H ^ 2) * Real.cos (2 * g + 2 * ν)
  have hpre : HasDerivAt (fun G' ↦ μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G' ^ 2))
      ((-2 / G) * (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2))) G := by
    have hden : HasDerivAt (fun G' ↦ 4 * L ^ 6 * G' ^ 2) (4 * (L ^ 6 * (2 * G))) G := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 G).const_mul (L ^ 6)).const_mul (4 : ℝ)
    have hne : 4 * L ^ 6 * G ^ 2 ≠ 0 := by positivity
    convert (hasDerivAt_const G (μ ^ 4 * R ^ 2)).div hden hne using 1
    field_simp [hG.ne', hL.ne']; ring
  have har : HasDerivAt (fun G' ↦ radiusRatio L G' l ^ 3)
      (3 * ar ^ 2 * (ar ^ 2 * Real.cos ν * (-G / (e * L ^ 2)))) G := by
    convert (hasDerivAt_radiusRatio_G hG hGL l).pow 3 using 1
  have hB : HasDerivAt
      (fun G' ↦ (-G' ^ 2 + 3 * H ^ 2) +
        3 * (G' ^ 2 - H ^ 2) * Real.cos (2 * g + 2 * trueAnomaly (delaunayEcc L G') l))
      ((-2 * G + 6 * G * Real.cos (2 * g + 2 * ν)) -
        6 * (G ^ 2 - H ^ 2) * Real.sin (2 * g + 2 * ν) *
          (-((2 + e * Real.cos ν) * Real.sin ν) / (e * G))) G := by
    have h1 : HasDerivAt (fun G' ↦ -G' ^ 2 + 3 * H ^ 2) (-(2 * G)) G := by
      simpa using ((hasDerivAt_pow 2 G).neg).add_const (3 * H ^ 2)
    have h2a : HasDerivAt (fun G' ↦ 3 * (G' ^ 2 - H ^ 2)) (3 * (2 * G)) G := by
      simpa using ((hasDerivAt_pow 2 G).sub_const (H ^ 2)).const_mul (3 : ℝ)
    have hθ := ((hasDerivAt_trueAnomaly_G hG hGL l).const_mul (2 : ℝ)).const_add (2 * g)
    have h2 := h2a.mul hθ.cos
    convert h1.add h2 using 1
    simp only [ν, e]; ring
  rw [funext fun G' ↦ oblateH1_def μ R L G' H l g]
  convert (hpre.mul har).mul hB using 1
  simp only [Pi.mul_apply, ar, ν, e]
  field_simp [hG.ne', hL.ne', he.ne']; ring

/-- Exact second-order secular Hamiltonian `\mathcal{K}_2(L, G, H)` from `\label{condition-C-S-2}`
for the single-step Von Zeipel transformation with `\mathcal{H}_0(L) = \mu^2 / (2 L^2)`. -/
noncomputable def brouwerK2 (μ R L G H : ℝ) : ℝ :=
  (3 * μ ^ 6 * R ^ 4 / (128 * G ^ 11 * L ^ 5)) *
    (5 * G ^ 6 + 4 * G ^ 5 * L -
      18 * G ^ 4 * H ^ 2 - 5 * G ^ 4 * L ^ 2 -
      24 * G ^ 3 * H ^ 2 * L +
      5 * G ^ 2 * H ^ 4 + 10 * G ^ 2 * H ^ 2 * L ^ 2 +
      36 * G * H ^ 4 * L +
      35 * H ^ 4 * L ^ 2)

/-- Definitional equation for `brouwerK2`. -/
theorem brouwerK2_def (μ R L G H : ℝ) :
    brouwerK2 μ R L G H =
      (3 * μ ^ 6 * R ^ 4 / (128 * G ^ 11 * L ^ 5)) *
        (5 * G ^ 6 + 4 * G ^ 5 * L -
          18 * G ^ 4 * H ^ 2 - 5 * G ^ 4 * L ^ 2 -
          24 * G ^ 3 * H ^ 2 * L +
          5 * G ^ 2 * H ^ 4 + 10 * G ^ 2 * H ^ 2 * L ^ 2 +
          36 * G * H ^ 4 * L +
          35 * H ^ 4 * L ^ 2) := (rfl)

/-- Second-order long-periodic `cos(2 g)` coefficient `L_2(L, G, H)` in the mean-anomaly average
of `\bar{\mathcal{H}}`. -/
noncomputable def brouwerL2 (μ R L G H : ℝ) : ℝ :=
  3 * μ ^ 6 * R ^ 4 * (L ^ 2 - G ^ 2) * (G ^ 2 - H ^ 2) * (G ^ 2 - 15 * H ^ 2) /
    (64 * G ^ 11 * L ^ 5)

/-- Definitional equation for `brouwerL2`. -/
theorem brouwerL2_def (μ R L G H : ℝ) :
    brouwerL2 μ R L G H =
      3 * μ ^ 6 * R ^ 4 * (L ^ 2 - G ^ 2) * (G ^ 2 - H ^ 2) * (G ^ 2 - 15 * H ^ 2) /
        (64 * G ^ 11 * L ^ 5) := (rfl)

end ExactIntegrand

/-! ### Part 2: Trigonometric Averaging Infrastructure -/

section TrigAverages

private noncomputable def cosAvg : ℕ → ℤ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | n + 1, m => (cosAvg n (m + 1) + cosAvg n (m - 1)) / 2

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hcont : Continuous (fun x ↦ ∑ j ∈ s, f j x) := by
      have _ := fun j (hj : j ∈ s) ↦ hf j (Finset.mem_insert_of_mem hj)
      fun_prop
    rw [intervalIntegral.integral_add ((hf i (Finset.mem_insert_self i s)).intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _), ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma avg_cos_add_int_mul (α : ℝ) (m : ℤ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos (α + m * ν) =
      (if m = 0 then 1 else 0) * Real.cos α := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, add_zero, ↓reduceIte, one_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [h2pi]
  · simp only [hm, ↓reduceIte, zero_mul]
    have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ Real.sin (α + m * t) / m) (Real.cos (α + m * x)) x := fun x _ ↦ by
      have hd := ((((hasDerivAt_id' x).const_mul (m : ℝ)).const_add α).sin).div_const (m : ℝ)
      convert hd using 1
      field_simp [hm']
    have hcont : Continuous (fun x : ℝ ↦ Real.cos (α + m * x)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hper : Real.sin (α + (m : ℝ) * (2 * Real.pi)) = Real.sin α := by
      simpa [mul_comm] using Real.sin_add_int_mul_two_pi α m
    rw [hper]; simp

private lemma avg_cos_pow_mul_cos (n : ℕ) : ∀ (m : ℤ) (α : ℝ),
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ n * Real.cos (α + m * ν) =
      cosAvg n m * Real.cos α := by
  induction n with
  | zero =>
    intro m α
    simpa [cosAvg] using avg_cos_add_int_mul α m
  | succ n ih =>
    intro m α
    have hpt : ∀ ν : ℝ, Real.cos ν ^ (n + 1) * Real.cos (α + m * ν) =
        (1 / 2) * (Real.cos ν ^ n * Real.cos (α + ((m + 1 : ℤ) : ℝ) * ν)) +
          (1 / 2) * (Real.cos ν ^ n * Real.cos (α + ((m - 1 : ℤ) : ℝ) * ν)) := fun ν ↦ by
      have h1 := Real.cos_add (α + (m : ℝ) * ν) ν
      have h2 := Real.cos_sub (α + (m : ℝ) * ν) ν
      have he1 : α + (m : ℝ) * ν + ν = α + ((m + 1 : ℤ) : ℝ) * ν := by push_cast; ring
      have he2 : α + (m : ℝ) * ν - ν = α + ((m - 1 : ℤ) : ℝ) * ν := by push_cast; ring
      rw [he1] at h1; rw [he2] at h2
      rw [pow_succ', h1, h2]; ring
    simp_rw [hpt]
    have hc1 : Continuous (fun ν : ℝ ↦
        (1 / 2 : ℝ) * (Real.cos ν ^ n * Real.cos (α + ((m + 1 : ℤ) : ℝ) * ν))) := by fun_prop
    have hc2 : Continuous (fun ν : ℝ ↦
        (1 / 2 : ℝ) * (Real.cos ν ^ n * Real.cos (α + ((m - 1 : ℤ) : ℝ) * ν))) := by fun_prop
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add]
    have h1 := ih (m + 1) α
    have h2 := ih (m - 1) α
    rw [show (2 * Real.pi)⁻¹ * ((1 / 2 : ℝ) *
        ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ n * Real.cos (α + ((m + 1 : ℤ) : ℝ) * ν)) =
        (1 / 2) * ((2 * Real.pi)⁻¹ *
          ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ n * Real.cos (α + ((m + 1 : ℤ) : ℝ) * ν))
      by ring,
      show (2 * Real.pi)⁻¹ * ((1 / 2 : ℝ) *
        ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ n * Real.cos (α + ((m - 1 : ℤ) : ℝ) * ν)) =
        (1 / 2) * ((2 * Real.pi)⁻¹ *
          ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ n * Real.cos (α + ((m - 1 : ℤ) : ℝ) * ν))
      by ring, h1, h2]
    simp only [cosAvg]; ring

private lemma avg_cos_pow_mul_sin_mul_sin (n : ℕ) (m : ℤ) (α : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        Real.cos ν ^ n * Real.sin ν * Real.sin (α + m * ν) =
      ((cosAvg n (m - 1) - cosAvg n (m + 1)) / 2) * Real.cos α := by
  have hpt : ∀ ν : ℝ, Real.cos ν ^ n * Real.sin ν * Real.sin (α + m * ν) =
      (1 / 2) * (Real.cos ν ^ n * Real.cos (α + ((m - 1 : ℤ) : ℝ) * ν)) -
        (1 / 2) * (Real.cos ν ^ n * Real.cos (α + ((m + 1 : ℤ) : ℝ) * ν)) := fun ν ↦ by
    have h1 := Real.cos_add (α + (m : ℝ) * ν) ν
    have h2 := Real.cos_sub (α + (m : ℝ) * ν) ν
    have he1 : α + (m : ℝ) * ν + ν = α + ((m + 1 : ℤ) : ℝ) * ν := by push_cast; ring
    have he2 : α + (m : ℝ) * ν - ν = α + ((m - 1 : ℤ) : ℝ) * ν := by push_cast; ring
    rw [he1] at h1; rw [he2] at h2; linear_combination -(1 / 2) * Real.cos ν ^ n * (h2 - h1)
  simp_rw [hpt]
  have hc1 : Continuous (fun ν : ℝ ↦
      (1 / 2 : ℝ) * (Real.cos ν ^ n * Real.cos (α + ((m - 1 : ℤ) : ℝ) * ν))) := by fun_prop
  have hc2 : Continuous (fun ν : ℝ ↦
      (1 / 2 : ℝ) * (Real.cos ν ^ n * Real.cos (α + ((m + 1 : ℤ) : ℝ) * ν))) := by fun_prop
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_sub]
  have h1 := avg_cos_pow_mul_cos n (m - 1) α
  have h2 := avg_cos_pow_mul_cos n (m + 1) α
  rw [show (2 * Real.pi)⁻¹ * ((1 / 2 : ℝ) *
      ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ n * Real.cos (α + ((m - 1 : ℤ) : ℝ) * ν)) =
      (1 / 2) * ((2 * Real.pi)⁻¹ *
        ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ n * Real.cos (α + ((m - 1 : ℤ) : ℝ) * ν))
    by ring,
    show (2 * Real.pi)⁻¹ * ((1 / 2 : ℝ) *
      ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ n * Real.cos (α + ((m + 1 : ℤ) : ℝ) * ν)) =
      (1 / 2) * ((2 * Real.pi)⁻¹ *
        ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ n * Real.cos (α + ((m + 1 : ℤ) : ℝ) * ν))
    by ring, h1, h2]; ring

private lemma avg_q_pow_mul_cos_pow_mul_cos (p r : ℕ) (m : ℤ) (e α : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        (1 + e * Real.cos ν) ^ p * Real.cos ν ^ r * Real.cos (α + m * ν) =
      (∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * e ^ j * cosAvg (j + r) m) * Real.cos α := by
  have hpt : ∀ ν : ℝ, (1 + e * Real.cos ν) ^ p * Real.cos ν ^ r * Real.cos (α + m * ν) =
      ∑ j ∈ Finset.range (p + 1),
        ((p.choose j : ℝ) * e ^ j) * (Real.cos ν ^ (j + r) * Real.cos (α + m * ν)) := fun ν ↦ by
    rw [add_comm 1 (e * Real.cos ν), add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, pow_add]; ring
  simp_rw [hpt]
  rw [intervalIntegral_finset_sum _ fun j _ ↦ by fun_prop,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    show (2 * Real.pi)⁻¹ * (((p.choose j : ℝ) * e ^ j) *
      ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ (j + r) * Real.cos (α + m * ν)) =
      ((p.choose j : ℝ) * e ^ j) * ((2 * Real.pi)⁻¹ *
        ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ (j + r) * Real.cos (α + m * ν)) by ring,
    avg_cos_pow_mul_cos (j + r) m α]; ring

private lemma avg_q_pow_mul_two_add_sin (p : ℕ) (m : ℤ) (e α : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        (1 + e * Real.cos ν) ^ p * (2 + e * Real.cos ν) * Real.sin ν * Real.sin (α + m * ν) =
      (∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * e ^ j *
        (2 * ((cosAvg j (m - 1) - cosAvg j (m + 1)) / 2) +
          e * ((cosAvg (j + 1) (m - 1) - cosAvg (j + 1) (m + 1)) / 2))) * Real.cos α := by
  have hpt : ∀ ν : ℝ,
      (1 + e * Real.cos ν) ^ p * (2 + e * Real.cos ν) * Real.sin ν * Real.sin (α + m * ν) =
      ∑ j ∈ Finset.range (p + 1),
        (((p.choose j : ℝ) * e ^ j * 2) * (Real.cos ν ^ j * Real.sin ν * Real.sin (α + m * ν)) +
          ((p.choose j : ℝ) * e ^ (j + 1)) *
            (Real.cos ν ^ (j + 1) * Real.sin ν * Real.sin (α + m * ν))) := fun ν ↦ by
    rw [add_comm 1 (e * Real.cos ν), add_pow, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, pow_succ, pow_succ]; ring
  simp_rw [hpt]
  rw [intervalIntegral_finset_sum _ fun j _ ↦ by fun_prop,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc1 : Continuous (fun ν : ℝ ↦
      ((p.choose j : ℝ) * e ^ j * 2) * (Real.cos ν ^ j * Real.sin ν * Real.sin (α + m * ν))) := by
    fun_prop
  have hc2 : Continuous (fun ν : ℝ ↦
      ((p.choose j : ℝ) * e ^ (j + 1)) *
        (Real.cos ν ^ (j + 1) * Real.sin ν * Real.sin (α + m * ν))) := by fun_prop
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add,
    show (2 * Real.pi)⁻¹ * (((p.choose j : ℝ) * e ^ j * 2) *
      ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ j * Real.sin ν * Real.sin (α + m * ν)) =
      ((p.choose j : ℝ) * e ^ j * 2) * ((2 * Real.pi)⁻¹ *
        ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ j * Real.sin ν * Real.sin (α + m * ν)) by ring,
    show (2 * Real.pi)⁻¹ * (((p.choose j : ℝ) * e ^ (j + 1)) *
      ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ (j + 1) * Real.sin ν * Real.sin (α + m * ν)) =
      ((p.choose j : ℝ) * e ^ (j + 1)) * ((2 * Real.pi)⁻¹ *
        ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ν ^ (j + 1) * Real.sin ν * Real.sin (α + m * ν))
      by ring,
    avg_cos_pow_mul_sin_mul_sin j m α, avg_cos_pow_mul_sin_mul_sin (j + 1) m α, pow_succ]; ring

private lemma avg_q1_cos (e α : ℝ) (m : ℤ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        (1 + e * Real.cos ν) * Real.cos (α + m * ν) =
      (cosAvg 0 m + e * cosAvg 1 m) * Real.cos α := by
  simpa [Finset.sum_range_succ] using avg_q_pow_mul_cos_pow_mul_cos 1 0 m e α

private lemma avg_q4_cos (e α : ℝ) (m : ℤ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        (1 + e * Real.cos ν) ^ 4 * Real.cos (α + m * ν) =
      (cosAvg 0 m + 4 * e * cosAvg 1 m + 6 * e ^ 2 * cosAvg 2 m +
        4 * e ^ 3 * cosAvg 3 m + e ^ 4 * cosAvg 4 m) * Real.cos α := by
  have h := avg_q_pow_mul_cos_pow_mul_cos 4 0 m e α
  simp only [pow_zero, mul_one, add_zero, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add] at h
  rw [h]; norm_num [Nat.choose]

private lemma avg_q2_c_cos (e α : ℝ) (m : ℤ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        (1 + e * Real.cos ν) ^ 2 * Real.cos ν * Real.cos (α + m * ν) =
      (cosAvg 1 m + 2 * e * cosAvg 2 m + e ^ 2 * cosAvg 3 m) * Real.cos α := by
  have h := avg_q_pow_mul_cos_pow_mul_cos 2 1 m e α
  simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  rw [h]; norm_num [Nat.choose]

private lemma avg_q5_c_cos (e α : ℝ) (m : ℤ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        (1 + e * Real.cos ν) ^ 5 * Real.cos ν * Real.cos (α + m * ν) =
      (cosAvg 1 m + 5 * e * cosAvg 2 m + 10 * e ^ 2 * cosAvg 3 m +
        10 * e ^ 3 * cosAvg 4 m + 5 * e ^ 4 * cosAvg 5 m + e ^ 5 * cosAvg 6 m) * Real.cos α := by
  have h := avg_q_pow_mul_cos_pow_mul_cos 5 1 m e α
  simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  rw [h]; norm_num [Nat.choose]

private lemma avg_q1_two_add_sin (e α : ℝ) (m : ℤ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        (1 + e * Real.cos ν) * (2 + e * Real.cos ν) * Real.sin ν * Real.sin (α + m * ν) =
      (2 * ((cosAvg 0 (m - 1) - cosAvg 0 (m + 1)) / 2) +
        3 * e * ((cosAvg 1 (m - 1) - cosAvg 1 (m + 1)) / 2) +
        e ^ 2 * ((cosAvg 2 (m - 1) - cosAvg 2 (m + 1)) / 2)) * Real.cos α := by
  have h := avg_q_pow_mul_two_add_sin 1 m e α
  simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  rw [h]; norm_num [Nat.choose]; left; ring

private lemma avg_q4_two_add_sin (e α : ℝ) (m : ℤ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        (1 + e * Real.cos ν) ^ 4 * (2 + e * Real.cos ν) * Real.sin ν * Real.sin (α + m * ν) =
      (2 * ((cosAvg 0 (m - 1) - cosAvg 0 (m + 1)) / 2) +
        9 * e * ((cosAvg 1 (m - 1) - cosAvg 1 (m + 1)) / 2) +
        16 * e ^ 2 * ((cosAvg 2 (m - 1) - cosAvg 2 (m + 1)) / 2) +
        14 * e ^ 3 * ((cosAvg 3 (m - 1) - cosAvg 3 (m + 1)) / 2) +
        6 * e ^ 4 * ((cosAvg 4 (m - 1) - cosAvg 4 (m + 1)) / 2) +
        e ^ 5 * ((cosAvg 5 (m - 1) - cosAvg 5 (m + 1)) / 2)) * Real.cos α := by
  have h := avg_q_pow_mul_two_add_sin 4 m e α
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  rw [h]; norm_num [Nat.choose]; left; ring

private lemma trig_prod_cos_cos (a b : ℝ) :
    Real.cos a * Real.cos b = (1 / 2) * Real.cos (a - b) + (1 / 2) * Real.cos (a + b) := by
  linarith [Real.cos_add a b, Real.cos_sub a b]

private lemma trig_prod_sin_cos (a b : ℝ) :
    Real.sin a * Real.cos b = (1 / 2) * Real.sin (a - b) + (1 / 2) * Real.sin (a + b) := by
  linarith [Real.sin_add a b, Real.sin_sub a b]

private lemma avg_int_add {f₁ f₂ : ℝ → ℝ} {v₁ v₂ : ℝ} (hc₁ : Continuous f₁) (hc₂ : Continuous f₂)
    (h₁ : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi), f₁ ν = v₁)
    (h₂ : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi), f₂ ν = v₂) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi), (f₁ ν + f₂ ν) = v₁ + v₂ := by
  rw [intervalIntegral.integral_add (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _),
    mul_add, h₁, h₂]

private lemma avg_int_sub {f₁ f₂ : ℝ → ℝ} {v₁ v₂ : ℝ} (hc₁ : Continuous f₁) (hc₂ : Continuous f₂)
    (h₁ : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi), f₁ ν = v₁)
    (h₂ : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi), f₂ ν = v₂) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi), (f₁ ν - f₂ ν) = v₁ - v₂ := by
  rw [intervalIntegral.integral_sub (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _),
    mul_sub, h₁, h₂]

private lemma avg_int_const_mul (c : ℝ) {f : ℝ → ℝ} {v : ℝ}
    (h : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi), f ν = v) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi), c * f ν = c * v := by
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ c, mul_assoc, h]

private lemma avg_partAB_exp (K M e g : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        ((1 + e * Real.cos ν) * (K + M * Real.cos (2 * g + 2 * ν))) = K := by
  have h1 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      K * ((1 + e * Real.cos ν) * Real.cos (0 + (0 : ℤ) * ν)) = K := by
    refine (avg_int_const_mul K (avg_q1_cos e 0 0)).trans ?_
    simp [cosAvg]
  have h2 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      M * ((1 + e * Real.cos ν) * Real.cos (2 * g + (2 : ℤ) * ν)) = 0 := by
    refine (avg_int_const_mul M (avg_q1_cos e (2 * g) 2)).trans ?_
    simp [cosAvg]
  have hsum := avg_int_add (by fun_prop) (by fun_prop) h1 h2
  rw [add_zero] at hsum
  refine (congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun ν _ ↦ ?_)).trans hsum
  push_cast; simp only [zero_mul, add_zero, Real.cos_zero, mul_one]; ring

private lemma avg_q4_Bsq (K M e g : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        ((1 + e * Real.cos ν) ^ 4 * (K + M * Real.cos (2 * g + 2 * ν)) ^ 2) =
      (K ^ 2 + M ^ 2 / 2) * (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4) +
        2 * K * M * ((3 / 2) * e ^ 2 + (1 / 4) * e ^ 4) * Real.cos (2 * g) +
        (M ^ 2 / 2) * ((1 / 16) * e ^ 4) * Real.cos (4 * g) := by
  have h0 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (K ^ 2 + M ^ 2 / 2) * ((1 + e * Real.cos ν) ^ 4 * Real.cos (0 + (0 : ℤ) * ν)) =
      (K ^ 2 + M ^ 2 / 2) * (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4) := by
    refine (avg_int_const_mul _ (avg_q4_cos e 0 0)).trans ?_
    simp only [cosAvg, Real.cos_zero, mul_one, mul_eq_mul_left_iff]; left; norm_num; ring
  have h2 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (2 * K * M) * ((1 + e * Real.cos ν) ^ 4 * Real.cos (2 * g + (2 : ℤ) * ν)) =
      2 * K * M * ((3 / 2) * e ^ 2 + (1 / 4) * e ^ 4) * Real.cos (2 * g) := by
    refine (avg_int_const_mul _ (avg_q4_cos e (2 * g) 2)).trans ?_
    simp only [cosAvg]; norm_num; ring
  have h4 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (M ^ 2 / 2) * ((1 + e * Real.cos ν) ^ 4 * Real.cos (4 * g + (4 : ℤ) * ν)) =
      (M ^ 2 / 2) * ((1 / 16) * e ^ 4) * Real.cos (4 * g) := by
    refine (avg_int_const_mul _ (avg_q4_cos e (4 * g) 4)).trans ?_
    simp only [cosAvg]; norm_num; ring
  have hsum := avg_int_add (by fun_prop) (by fun_prop)
    (avg_int_add (by fun_prop) (by fun_prop) h0 h2) h4
  refine (congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun ν _ ↦ ?_)).trans hsum
  have hsq : Real.cos (2 * g + 2 * ν) ^ 2 = (1 / 2) + (1 / 2) * Real.cos (4 * g + 4 * ν) := by
    have h := trig_prod_cos_cos (2 * g + 2 * ν) (2 * g + 2 * ν)
    rw [sub_self, Real.cos_zero, show (2 * g + 2 * ν) + (2 * g + 2 * ν) = 4 * g + 4 * ν by ring]
      at h
    linarith
  push_cast; simp only [zero_mul, add_zero, Real.cos_zero, mul_one]
  linear_combination (1 + e * Real.cos ν) ^ 4 * M ^ 2 * hsq

private lemma avg_partC_exp_core (e g : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        ((1 + e * Real.cos ν) * (Real.cos (2 * g + 2 * ν) - 1) *
          (3 * Real.cos (2 * g + 2 * ν) + 3 * e * Real.cos (2 * g + ν) +
            e * Real.cos (2 * g + 3 * ν))) =
      ((3 / 2) + e ^ 2) - (3 / 2) * e ^ 2 * Real.cos (2 * g) := by
  have h00 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (3 / 2 : ℝ) * ((1 + e * Real.cos ν) * Real.cos (0 + (0 : ℤ) * ν)) = 3 / 2 := by
    refine (avg_int_const_mul _ (avg_q1_cos e 0 0)).trans ?_
    simp only [cosAvg, Real.cos_zero, mul_one]; norm_num
  have h01 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (2 * e) * ((1 + e * Real.cos ν) * Real.cos (0 + (1 : ℤ) * ν)) = e ^ 2 := by
    refine (avg_int_const_mul _ (avg_q1_cos e 0 1)).trans ?_
    simp only [cosAvg, Real.cos_zero, mul_one]; norm_num; ring
  have h21 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (-3 * e) * ((1 + e * Real.cos ν) * Real.cos (2 * g + (1 : ℤ) * ν)) =
      -(3 / 2) * e ^ 2 * Real.cos (2 * g) := by
    refine (avg_int_const_mul _ (avg_q1_cos e (2 * g) 1)).trans ?_
    simp only [cosAvg]; norm_num; ring
  have h22 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (-3 : ℝ) * ((1 + e * Real.cos ν) * Real.cos (2 * g + (2 : ℤ) * ν)) = 0 := by
    refine (avg_int_const_mul _ (avg_q1_cos e (2 * g) 2)).trans ?_
    simp [cosAvg]
  have h23 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (-e) * ((1 + e * Real.cos ν) * Real.cos (2 * g + (3 : ℤ) * ν)) = 0 := by
    refine (avg_int_const_mul _ (avg_q1_cos e (2 * g) 3)).trans ?_
    simp [cosAvg]
  have h43 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (3 * e / 2) * ((1 + e * Real.cos ν) * Real.cos (4 * g + (3 : ℤ) * ν)) = 0 := by
    refine (avg_int_const_mul _ (avg_q1_cos e (4 * g) 3)).trans ?_
    simp [cosAvg]
  have h44 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (3 / 2 : ℝ) * ((1 + e * Real.cos ν) * Real.cos (4 * g + (4 : ℤ) * ν)) = 0 := by
    refine (avg_int_const_mul _ (avg_q1_cos e (4 * g) 4)).trans ?_
    simp [cosAvg]
  have h45 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (e / 2) * ((1 + e * Real.cos ν) * Real.cos (4 * g + (5 : ℤ) * ν)) = 0 := by
    refine (avg_int_const_mul _ (avg_q1_cos e (4 * g) 5)).trans ?_
    simp [cosAvg]
  have hsum := avg_int_add (by fun_prop) (by fun_prop)
    (avg_int_add (by fun_prop) (by fun_prop)
      (avg_int_add (by fun_prop) (by fun_prop) h00 h01)
      (avg_int_add (by fun_prop) (by fun_prop) h21
        (avg_int_add (by fun_prop) (by fun_prop) h22 h23)))
    (avg_int_add (by fun_prop) (by fun_prop) h43
      (avg_int_add (by fun_prop) (by fun_prop) h44 h45))
  have hval : 3 / 2 + e ^ 2 + (-(3 / 2) * e ^ 2 * Real.cos (2 * g) + (0 + 0)) + (0 + (0 + 0)) =
      (3 / 2 + e ^ 2) - (3 / 2) * e ^ 2 * Real.cos (2 * g) := by ring
  rw [hval] at hsum
  refine (congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun ν _ ↦ ?_)).trans hsum
  have hc22 := trig_prod_cos_cos (2 * g + 2 * ν) (2 * g + 2 * ν)
  have hc21 := trig_prod_cos_cos (2 * g + 2 * ν) (2 * g + ν)
  have hc23 := trig_prod_cos_cos (2 * g + 2 * ν) (2 * g + 3 * ν)
  rw [sub_self, Real.cos_zero, show (2 * g + 2 * ν) + (2 * g + 2 * ν) = 4 * g + 4 * ν by ring]
    at hc22
  rw [show (2 * g + 2 * ν) - (2 * g + ν) = ν by ring,
    show (2 * g + 2 * ν) + (2 * g + ν) = 4 * g + 3 * ν by ring] at hc21
  rw [show (2 * g + 2 * ν) - (2 * g + 3 * ν) = -ν by ring, Real.cos_neg,
    show (2 * g + 2 * ν) + (2 * g + 3 * ν) = 4 * g + 5 * ν by ring] at hc23
  push_cast; simp only [zero_mul, add_zero, one_mul, zero_add, Real.cos_zero, mul_one]
  linear_combination (1 + e * Real.cos ν) * (3 * hc22 + 3 * e * hc21 + e * hc23)

private lemma avg_partB_imp_c0 (K D M e g : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        ((1 + e * Real.cos ν) ^ 2 * Real.cos ν * (K + M * Real.cos (2 * g + 2 * ν)) -
          2 * D * (1 + e * Real.cos ν) * (2 + e * Real.cos ν) * Real.sin ν *
            Real.sin (2 * g + 2 * ν)) =
      K * e + (M * ((1 / 2) * e) - 2 * D * ((3 / 4) * e)) * Real.cos (2 * g) := by
  have h1 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      K * ((1 + e * Real.cos ν) ^ 2 * Real.cos ν * Real.cos (0 + (0 : ℤ) * ν)) = K * e := by
    refine (avg_int_const_mul K (avg_q2_c_cos e 0 0)).trans ?_
    simp only [cosAvg, Real.cos_zero, mul_one, mul_eq_mul_left_iff]; left; norm_num; ring
  have h2 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      M * ((1 + e * Real.cos ν) ^ 2 * Real.cos ν * Real.cos (2 * g + (2 : ℤ) * ν)) =
      M * ((1 / 2) * e) * Real.cos (2 * g) := by
    refine (avg_int_const_mul M (avg_q2_c_cos e (2 * g) 2)).trans ?_
    simp only [cosAvg]; norm_num; ring
  have h3 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (2 * D) * ((1 + e * Real.cos ν) * (2 + e * Real.cos ν) * Real.sin ν *
        Real.sin (2 * g + (2 : ℤ) * ν)) = 2 * D * ((3 / 4) * e) * Real.cos (2 * g) := by
    refine (avg_int_const_mul (2 * D) (avg_q1_two_add_sin e (2 * g) 2)).trans ?_
    simp only [cosAvg]; norm_num; ring
  have hsum := avg_int_sub (by fun_prop) (by fun_prop)
    (avg_int_add (by fun_prop) (by fun_prop) h1 h2) h3
  have hval : K * e + M * ((1 / 2) * e) * Real.cos (2 * g) -
      2 * D * ((3 / 4) * e) * Real.cos (2 * g) =
      K * e + (M * ((1 / 2) * e) - 2 * D * ((3 / 4) * e)) * Real.cos (2 * g) := by ring
  rw [hval] at hsum
  refine (congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun ν _ ↦ ?_)).trans hsum
  push_cast; simp only [zero_mul, add_zero, Real.cos_zero, mul_one]; ring

private lemma avg_partB_imp_q4 (K D M e g : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        ((1 + e * Real.cos ν) ^ 5 * Real.cos ν * (K + M * Real.cos (2 * g + 2 * ν)) ^ 2 -
          2 * D * (1 + e * Real.cos ν) ^ 4 * (2 + e * Real.cos ν) * Real.sin ν *
            Real.sin (2 * g + 2 * ν) * (K + M * Real.cos (2 * g + 2 * ν))) =
      (K ^ 2 + M ^ 2 / 2) * ((5 / 2) * e + (15 / 4) * e ^ 3 + (5 / 16) * e ^ 5) +
        (2 * K * M * ((5 / 4) * e + (5 / 2) * e ^ 3 + (15 / 64) * e ^ 5) -
          2 * D * K * ((9 / 4) * e + (7 / 4) * e ^ 3 + (5 / 64) * e ^ 5)) * Real.cos (2 * g) +
        ((M ^ 2 / 2) * ((5 / 8) * e ^ 3 + (3 / 32) * e ^ 5) -
          D * M * ((7 / 8) * e ^ 3 + (1 / 16) * e ^ 5)) * Real.cos (4 * g) := by
  have hc0 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (K ^ 2 + M ^ 2 / 2) *
        ((1 + e * Real.cos ν) ^ 5 * Real.cos ν * Real.cos (0 + (0 : ℤ) * ν)) =
      (K ^ 2 + M ^ 2 / 2) * ((5 / 2) * e + (15 / 4) * e ^ 3 + (5 / 16) * e ^ 5) := by
    refine (avg_int_const_mul _ (avg_q5_c_cos e 0 0)).trans ?_
    simp only [cosAvg, Real.cos_zero, mul_one, mul_eq_mul_left_iff]; left; norm_num; ring
  have hc2 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (2 * K * M) *
        ((1 + e * Real.cos ν) ^ 5 * Real.cos ν * Real.cos (2 * g + (2 : ℤ) * ν)) =
      2 * K * M * ((5 / 4) * e + (5 / 2) * e ^ 3 + (15 / 64) * e ^ 5) * Real.cos (2 * g) := by
    refine (avg_int_const_mul _ (avg_q5_c_cos e (2 * g) 2)).trans ?_
    simp only [cosAvg]; norm_num; ring
  have hc4 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (M ^ 2 / 2) *
        ((1 + e * Real.cos ν) ^ 5 * Real.cos ν * Real.cos (4 * g + (4 : ℤ) * ν)) =
      (M ^ 2 / 2) * ((5 / 8) * e ^ 3 + (3 / 32) * e ^ 5) * Real.cos (4 * g) := by
    refine (avg_int_const_mul _ (avg_q5_c_cos e (4 * g) 4)).trans ?_
    simp only [cosAvg]; norm_num; ring
  have hs2 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (2 * D * K) * ((1 + e * Real.cos ν) ^ 4 * (2 + e * Real.cos ν) * Real.sin ν *
        Real.sin (2 * g + (2 : ℤ) * ν)) =
      2 * D * K * ((9 / 4) * e + (7 / 4) * e ^ 3 + (5 / 64) * e ^ 5) * Real.cos (2 * g) := by
    refine (avg_int_const_mul _ (avg_q4_two_add_sin e (2 * g) 2)).trans ?_
    simp only [cosAvg]; norm_num; ring
  have hs4 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (D * M) * ((1 + e * Real.cos ν) ^ 4 * (2 + e * Real.cos ν) * Real.sin ν *
        Real.sin (4 * g + (4 : ℤ) * ν)) =
      D * M * ((7 / 8) * e ^ 3 + (1 / 16) * e ^ 5) * Real.cos (4 * g) := by
    refine (avg_int_const_mul _ (avg_q4_two_add_sin e (4 * g) 4)).trans ?_
    simp only [cosAvg]; norm_num; ring
  have hsum := avg_int_sub (by fun_prop) (by fun_prop)
    (avg_int_add (by fun_prop) (by fun_prop) (avg_int_add (by fun_prop) (by fun_prop) hc0 hc2) hc4)
    (avg_int_add (by fun_prop) (by fun_prop) hs2 hs4)
  have hval : (K ^ 2 + M ^ 2 / 2) * ((5 / 2) * e + (15 / 4) * e ^ 3 + (5 / 16) * e ^ 5) +
      2 * K * M * ((5 / 4) * e + (5 / 2) * e ^ 3 + (15 / 64) * e ^ 5) * Real.cos (2 * g) +
      M ^ 2 / 2 * ((5 / 8) * e ^ 3 + (3 / 32) * e ^ 5) * Real.cos (4 * g) -
      (2 * D * K * ((9 / 4) * e + (7 / 4) * e ^ 3 + (5 / 64) * e ^ 5) * Real.cos (2 * g) +
        D * M * ((7 / 8) * e ^ 3 + (1 / 16) * e ^ 5) * Real.cos (4 * g)) =
      (K ^ 2 + M ^ 2 / 2) * ((5 / 2) * e + (15 / 4) * e ^ 3 + (5 / 16) * e ^ 5) +
        (2 * K * M * ((5 / 4) * e + (5 / 2) * e ^ 3 + (15 / 64) * e ^ 5) -
          2 * D * K * ((9 / 4) * e + (7 / 4) * e ^ 3 + (5 / 64) * e ^ 5)) * Real.cos (2 * g) +
        ((M ^ 2 / 2) * ((5 / 8) * e ^ 3 + (3 / 32) * e ^ 5) -
          D * M * ((7 / 8) * e ^ 3 + (1 / 16) * e ^ 5)) * Real.cos (4 * g) := by ring
  rw [hval] at hsum
  refine (congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun ν _ ↦ ?_)).trans hsum
  have hcs : Real.cos (2 * g + 2 * ν) ^ 2 = (1 / 2) + (1 / 2) * Real.cos (4 * g + 4 * ν) := by
    have h := trig_prod_cos_cos (2 * g + 2 * ν) (2 * g + 2 * ν)
    rw [sub_self, Real.cos_zero, show (2 * g + 2 * ν) + (2 * g + 2 * ν) = 4 * g + 4 * ν by ring]
      at h
    linarith
  have hsc : Real.sin (2 * g + 2 * ν) * Real.cos (2 * g + 2 * ν) =
      (1 / 2) * Real.sin (4 * g + 4 * ν) := by
    have h := trig_prod_sin_cos (2 * g + 2 * ν) (2 * g + 2 * ν)
    rw [sub_self, Real.sin_zero, show (2 * g + 2 * ν) + (2 * g + 2 * ν) = 4 * g + 4 * ν by ring]
      at h
    linarith
  push_cast; simp only [zero_mul, add_zero, Real.cos_zero, mul_one]
  linear_combination (1 + e * Real.cos ν) ^ 5 * Real.cos ν * M ^ 2 * hcs -
    2 * D * (1 + e * Real.cos ν) ^ 4 * (2 + e * Real.cos ν) * Real.sin ν * M * hsc

private lemma avg_partC_imp_core (K D M e g : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
        (((1 + e * Real.cos ν) ^ 2 * Real.cos ν * (K + M * Real.cos (2 * g + 2 * ν)) -
          2 * D * (1 + e * Real.cos ν) * (2 + e * Real.cos ν) * Real.sin ν *
            Real.sin (2 * g + 2 * ν)) *
          (3 * Real.cos (2 * g + 2 * ν) + 3 * e * Real.cos (2 * g + ν) +
            e * Real.cos (2 * g + 3 * ν))) =
      M * ((5 / 2) * e + (3 / 4) * e ^ 3) - 2 * D * (e + (1 / 8) * e ^ 3) +
        K * (3 * e + (5 / 4) * e ^ 3) * Real.cos (2 * g) +
        ((3 / 16) * M * e ^ 3 - (3 / 8) * D * e ^ 3) * Real.cos (4 * g) := by
  have hk2 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (3 * K) * ((1 + e * Real.cos ν) ^ 2 * Real.cos ν * Real.cos (2 * g + (2 : ℤ) * ν)) =
      (3 / 2) * K * e * Real.cos (2 * g) := by
    refine (avg_int_const_mul _ (avg_q2_c_cos e (2 * g) 2)).trans ?_
    simp only [cosAvg]; norm_num; ring
  have hk1 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (3 * K * e) * ((1 + e * Real.cos ν) ^ 2 * Real.cos ν * Real.cos (2 * g + (1 : ℤ) * ν)) =
      3 * K * e * (1 / 2 + (3 / 8) * e ^ 2) * Real.cos (2 * g) := by
    refine (avg_int_const_mul _ (avg_q2_c_cos e (2 * g) 1)).trans ?_
    simp only [cosAvg]; norm_num; ring
  have hk3 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (K * e) * ((1 + e * Real.cos ν) ^ 2 * Real.cos ν * Real.cos (2 * g + (3 : ℤ) * ν)) =
      K * e * ((1 / 8) * e ^ 2) * Real.cos (2 * g) := by
    refine (avg_int_const_mul _ (avg_q2_c_cos e (2 * g) 3)).trans ?_
    simp only [cosAvg]; norm_num; ring
  have hm0 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      ((3 / 2) * M) * ((1 + e * Real.cos ν) ^ 2 * Real.cos ν * Real.cos (0 + (0 : ℤ) * ν)) =
      (3 / 2) * M * e := by
    refine (avg_int_const_mul _ (avg_q2_c_cos e 0 0)).trans ?_
    simp only [cosAvg, Real.cos_zero, mul_one, mul_eq_mul_left_iff]; left; norm_num; ring
  have hm1 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (2 * M * e) * ((1 + e * Real.cos ν) ^ 2 * Real.cos ν * Real.cos (0 + (1 : ℤ) * ν)) =
      2 * M * e * (1 / 2 + (3 / 8) * e ^ 2) := by
    refine (avg_int_const_mul _ (avg_q2_c_cos e 0 1)).trans ?_
    simp only [cosAvg, Real.cos_zero, mul_one, mul_eq_mul_left_iff]; left; norm_num; ring
  have hm43 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      ((3 / 2) * M * e) *
        ((1 + e * Real.cos ν) ^ 2 * Real.cos ν * Real.cos (4 * g + (3 : ℤ) * ν)) =
      (3 / 16) * M * e ^ 3 * Real.cos (4 * g) := by
    refine (avg_int_const_mul _ (avg_q2_c_cos e (4 * g) 3)).trans ?_
    simp only [cosAvg]; norm_num; ring
  have hm44 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      ((3 / 2) * M) *
        ((1 + e * Real.cos ν) ^ 2 * Real.cos ν * Real.cos (4 * g + (4 : ℤ) * ν)) = 0 := by
    refine (avg_int_const_mul _ (avg_q2_c_cos e (4 * g) 4)).trans ?_
    simp [cosAvg]
  have hm45 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      ((1 / 2) * M * e) *
        ((1 + e * Real.cos ν) ^ 2 * Real.cos ν * Real.cos (4 * g + (5 : ℤ) * ν)) = 0 := by
    refine (avg_int_const_mul _ (avg_q2_c_cos e (4 * g) 5)).trans ?_
    simp [cosAvg]
  have hs01 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (2 * D * e) * ((1 + e * Real.cos ν) * (2 + e * Real.cos ν) * Real.sin ν *
        Real.sin (0 + (1 : ℤ) * ν)) = 2 * D * e * (1 + (1 / 8) * e ^ 2) := by
    refine (avg_int_const_mul _ (avg_q1_two_add_sin e 0 1)).trans ?_
    simp only [cosAvg, Real.cos_zero, mul_one, mul_eq_mul_left_iff]; left; norm_num; ring
  have hs43 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (3 * D * e) * ((1 + e * Real.cos ν) * (2 + e * Real.cos ν) * Real.sin ν *
        Real.sin (4 * g + (3 : ℤ) * ν)) = (3 / 8) * D * e ^ 3 * Real.cos (4 * g) := by
    refine (avg_int_const_mul _ (avg_q1_two_add_sin e (4 * g) 3)).trans ?_
    simp only [cosAvg]; norm_num; ring
  have hs44 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (3 * D) * ((1 + e * Real.cos ν) * (2 + e * Real.cos ν) * Real.sin ν *
        Real.sin (4 * g + (4 : ℤ) * ν)) = 0 := by
    refine (avg_int_const_mul _ (avg_q1_two_add_sin e (4 * g) 4)).trans ?_
    simp [cosAvg]
  have hs45 : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (D * e) * ((1 + e * Real.cos ν) * (2 + e * Real.cos ν) * Real.sin ν *
        Real.sin (4 * g + (5 : ℤ) * ν)) = 0 := by
    refine (avg_int_const_mul _ (avg_q1_two_add_sin e (4 * g) 5)).trans ?_
    simp [cosAvg]
  have hA := avg_int_add (by fun_prop) (by fun_prop)
    (avg_int_add (by fun_prop) (by fun_prop) hk2 hk1) hk3
  have hB := avg_int_add (by fun_prop) (by fun_prop)
    (avg_int_add (by fun_prop) (by fun_prop) hm0 hm1)
    (avg_int_add (by fun_prop) (by fun_prop) hm43
      (avg_int_add (by fun_prop) (by fun_prop) hm44 hm45))
  have hS := avg_int_add (by fun_prop) (by fun_prop)
    (avg_int_add (by fun_prop) (by fun_prop) hs01 hs43)
    (avg_int_add (by fun_prop) (by fun_prop) hs44 hs45)
  have hsum := avg_int_sub (by fun_prop) (by fun_prop)
    (avg_int_add (by fun_prop) (by fun_prop) hA hB) hS
  have hval : ((3 / 2) * K * e * Real.cos (2 * g) +
        3 * K * e * (1 / 2 + (3 / 8) * e ^ 2) * Real.cos (2 * g) +
        K * e * ((1 / 8) * e ^ 2) * Real.cos (2 * g) +
        ((3 / 2) * M * e + 2 * M * e * (1 / 2 + (3 / 8) * e ^ 2) +
          ((3 / 16) * M * e ^ 3 * Real.cos (4 * g) + (0 + 0)))) -
      (2 * D * e * (1 + (1 / 8) * e ^ 2) + (3 / 8) * D * e ^ 3 * Real.cos (4 * g) + (0 + 0)) =
      M * ((5 / 2) * e + (3 / 4) * e ^ 3) - 2 * D * (e + (1 / 8) * e ^ 3) +
        K * (3 * e + (5 / 4) * e ^ 3) * Real.cos (2 * g) +
        ((3 / 16) * M * e ^ 3 - (3 / 8) * D * e ^ 3) * Real.cos (4 * g) := by ring
  rw [hval] at hsum
  refine (congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun ν _ ↦ ?_)).trans hsum
  have hc22 := trig_prod_cos_cos (2 * g + 2 * ν) (2 * g + 2 * ν)
  have hc21 := trig_prod_cos_cos (2 * g + 2 * ν) (2 * g + ν)
  have hc23 := trig_prod_cos_cos (2 * g + 2 * ν) (2 * g + 3 * ν)
  have hs22 := trig_prod_sin_cos (2 * g + 2 * ν) (2 * g + 2 * ν)
  have hs21 := trig_prod_sin_cos (2 * g + 2 * ν) (2 * g + ν)
  have hs23 := trig_prod_sin_cos (2 * g + 2 * ν) (2 * g + 3 * ν)
  rw [sub_self, Real.cos_zero, show (2 * g + 2 * ν) + (2 * g + 2 * ν) = 4 * g + 4 * ν by ring]
    at hc22
  rw [show (2 * g + 2 * ν) - (2 * g + ν) = ν by ring,
    show (2 * g + 2 * ν) + (2 * g + ν) = 4 * g + 3 * ν by ring] at hc21
  rw [show (2 * g + 2 * ν) - (2 * g + 3 * ν) = -ν by ring, Real.cos_neg,
    show (2 * g + 2 * ν) + (2 * g + 3 * ν) = 4 * g + 5 * ν by ring] at hc23
  rw [sub_self, Real.sin_zero, show (2 * g + 2 * ν) + (2 * g + 2 * ν) = 4 * g + 4 * ν by ring]
    at hs22
  rw [show (2 * g + 2 * ν) - (2 * g + ν) = ν by ring,
    show (2 * g + 2 * ν) + (2 * g + ν) = 4 * g + 3 * ν by ring] at hs21
  rw [show (2 * g + 2 * ν) - (2 * g + 3 * ν) = -ν by ring, Real.sin_neg,
    show (2 * g + 2 * ν) + (2 * g + 3 * ν) = 4 * g + 5 * ν by ring] at hs23
  push_cast; simp only [zero_mul, add_zero, one_mul, zero_add, Real.cos_zero, mul_one]
  linear_combination (1 + e * Real.cos ν) ^ 2 * Real.cos ν * M *
      (3 * hc22 + 3 * e * hc21 + e * hc23) -
    2 * D * (1 + e * Real.cos ν) * (2 + e * Real.cos ν) * Real.sin ν *
      (3 * hs22 + 3 * e * hs21 + e * hs23)

end TrigAverages

/-! ### Part 3: Main Theorems for Exact `\bar{\mathcal{H}}`, `\mathcal{K}_2`,
and `\partial S_2 / \partial l` -/

section ExactSecondOrderTheorems

private noncomputable def brouwerHBarCore (μ R L G H g ν : ℝ) : ℝ :=
  let e := delaunayEcc L G
  let K := -G ^ 2 + 3 * H ^ 2
  let D := G ^ 2 - H ^ 2
  let M := 3 * D
  let P := μ ^ 6 * R ^ 4
  let B := K + M * Real.cos (2 * g + 2 * ν)
  let q := 1 + e * Real.cos ν
  let T :=
    3 * Real.cos (2 * g + 2 * ν) + 3 * e * Real.cos (2 * g + ν) + e * Real.cos (2 * g + 3 * ν)
  (3 * P * K / (16 * L ^ 4 * G ^ 10)) * (q * B) +
    (-9 * P / (32 * L * G ^ 13)) * (q ^ 4 * B ^ 2) +
    (3 * P * H ^ 2 * D / (8 * L ^ 3 * G ^ 11)) * (q * (Real.cos (2 * g + 2 * ν) - 1) * T) +
    ((-3 * P * K / (16 * e * L ^ 4 * G ^ 10)) *
        (q ^ 2 * Real.cos ν * B -
          2 * D * q * (2 + e * Real.cos ν) * Real.sin ν * Real.sin (2 * g + 2 * ν)) +
      (3 * P / (16 * e * L * G ^ 13)) *
        (q ^ 5 * Real.cos ν * B ^ 2 -
          2 * D * q ^ 4 * (2 + e * Real.cos ν) * Real.sin ν * Real.sin (2 * g + 2 * ν) * B)) +
    (-3 * P * D / (16 * e * L ^ 3 * G ^ 11)) *
      ((q ^ 2 * Real.cos ν * B -
        2 * D * q * (2 + e * Real.cos ν) * Real.sin ν * Real.sin (2 * g + 2 * ν)) * T)

private lemma brouwerHBar_pointwise (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G < L) (H g l : ℝ) :
    brouwerHBar μ R L G H l g =
      (3 * (μ ^ 6 * R ^ 4) * (-G ^ 2 + 3 * H ^ 2) ^ 2) / (32 * G ^ 10 * L ^ 4) +
        brouwerHBarCore μ R L G H g (trueAnomaly (delaunayEcc L G) l) *
          ((1 + delaunayEcc L G * Real.cos (trueAnomaly (delaunayEcc L G) l)) ^ 2 /
            (G / L) ^ 3) := by
  have hL : 0 < L := lt_trans hG hGL
  have he : 0 < delaunayEcc L G := delaunayEcc_pos hG hGL
  have he_lt : |delaunayEcc L G| < 1 := abs_delaunayEcc_lt_one hG hGL.le
  rw [brouwerHBar_def, (hasDerivAt_keplerH0_deriv μ hL.ne').deriv,
    (hasDerivAt_brouwerS1_l μ R hG hGL.le H l g).deriv,
    (hasDerivAt_oblateH1_L μ R hG hGL H l g).deriv,
    (hasDerivAt_oblateH1_G μ R hG hGL H l g).deriv,
    (hasDerivAt_brouwerS1_g μ R L G H l g).deriv]
  dsimp only [brouwerHBarCore]
  rw [oblateH1_def, radiusRatio_def]
  set e := delaunayEcc L G
  have hq_ne : (1 + e * Real.cos (trueAnomaly e l)) ≠ 0 := by
    have habs : |e * Real.cos (trueAnomaly e l)| < 1 := by
      rw [abs_mul]
      calc |e| * |Real.cos (trueAnomaly e l)| ≤ |e| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ < 1 := by simpa using he_lt
    linarith [neg_le_abs (e * Real.cos (trueAnomaly e l))]
  generalize Real.cos (trueAnomaly e l) = c1 at hq_ne ⊢
  generalize Real.sin (trueAnomaly e l) = s1
  generalize Real.cos (2 * g + 2 * trueAnomaly e l) = c2
  generalize Real.sin (2 * g + 2 * trueAnomaly e l) = s2
  generalize Real.cos (2 * g + trueAnomaly e l) = c21
  generalize Real.cos (2 * g + 3 * trueAnomaly e l) = c23
  set ar := (L / G) ^ 2 * (1 + e * c1)
  set Bv := (-G ^ 2 + 3 * H ^ 2) + 3 * (G ^ 2 - H ^ 2) * c2
  set Tv := 3 * c2 + 3 * e * c21 + e * c23
  have hp1 : (1 / 2 : ℝ) * (3 * μ ^ 2 / L ^ 4) *
      ((μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
        ((-G ^ 2 + 3 * H ^ 2) * (ar ^ 3 - (L / G) ^ 3) +
          3 * (G ^ 2 - H ^ 2) * ar ^ 3 * c2)) ^ 2 =
      3 * (μ ^ 6 * R ^ 4) * (-G ^ 2 + 3 * H ^ 2) ^ 2 / (32 * G ^ 10 * L ^ 4) +
        (-(3 * (μ ^ 6 * R ^ 4) * (-G ^ 2 + 3 * H ^ 2) / (16 * L ^ 4 * G ^ 10)) *
            ((1 + e * c1) * Bv) +
          (3 * (μ ^ 6 * R ^ 4) / (32 * L * G ^ 13)) * ((1 + e * c1) ^ 4 * Bv ^ 2)) *
          ((1 + e * c1) ^ 2 / (G / L) ^ 3) := by
    dsimp only [ar, Bv]
    field_simp [hG.ne', hL.ne', hq_ne]; ring
  have hp2a : (-6 / L * (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2) * ar ^ 3 * Bv)) *
      ((μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
        ((-G ^ 2 + 3 * H ^ 2) * (ar ^ 3 - (L / G) ^ 3) +
          3 * (G ^ 2 - H ^ 2) * ar ^ 3 * c2)) =
      ((6 * (μ ^ 6 * R ^ 4) * (-G ^ 2 + 3 * H ^ 2) / (16 * L ^ 4 * G ^ 10)) *
          ((1 + e * c1) * Bv) +
        (-12 * (μ ^ 6 * R ^ 4) / (32 * L * G ^ 13)) * ((1 + e * c1) ^ 4 * Bv ^ 2)) *
        ((1 + e * c1) ^ 2 / (G / L) ^ 3) := by
    dsimp only [ar, Bv]
    field_simp [hG.ne', hL.ne', hq_ne]; ring
  have hp2b : (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2) *
        (3 * ar ^ 2 * Bv * (ar ^ 2 * c1 * (G ^ 2 / (e * L ^ 3))) -
          6 * ar ^ 3 * (G ^ 2 - H ^ 2) * s2 * ((2 + e * c1) * s1 / (e * L)))) *
      ((μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
        ((-G ^ 2 + 3 * H ^ 2) * (ar ^ 3 - (L / G) ^ 3) +
          3 * (G ^ 2 - H ^ 2) * ar ^ 3 * c2)) =
      ((-3 * (μ ^ 6 * R ^ 4) * (-G ^ 2 + 3 * H ^ 2) / (16 * e * L ^ 4 * G ^ 10)) *
          ((1 + e * c1) ^ 2 * c1 * Bv -
            2 * (G ^ 2 - H ^ 2) * (1 + e * c1) * (2 + e * c1) * s1 * s2) +
        (3 * (μ ^ 6 * R ^ 4) / (16 * e * L * G ^ 13)) *
          ((1 + e * c1) ^ 5 * c1 * Bv ^ 2 -
            2 * (G ^ 2 - H ^ 2) * (1 + e * c1) ^ 4 * (2 + e * c1) * s1 * s2 * Bv)) *
        ((1 + e * c1) ^ 2 / (G / L) ^ 3) := by
    dsimp only [ar, Bv]
    field_simp [hG.ne', hL.ne', he.ne', hq_ne]; ring
  have hp3 : ((3 * μ ^ 4 * R ^ 2 * H ^ 2 / (2 * L ^ 6 * G ^ 3)) * ar ^ 3 * (c2 - 1) +
      μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2) *
        (3 * ar ^ 2 * Bv * (ar ^ 2 * c1 * (-G / (e * L ^ 2))) -
          6 * ar ^ 3 * (G ^ 2 - H ^ 2) * s2 * (-((2 + e * c1) * s1) / (e * G)))) *
      ((μ ^ 2 * R ^ 2 / (4 * G ^ 5)) * (G ^ 2 - H ^ 2) * Tv) =
      ((3 * (μ ^ 6 * R ^ 4) * H ^ 2 * (G ^ 2 - H ^ 2) / (8 * L ^ 3 * G ^ 11)) *
          ((1 + e * c1) * (c2 - 1) * Tv) +
        (-3 * (μ ^ 6 * R ^ 4) * (G ^ 2 - H ^ 2) / (16 * e * L ^ 3 * G ^ 11)) *
          (((1 + e * c1) ^ 2 * c1 * Bv -
            2 * (G ^ 2 - H ^ 2) * (1 + e * c1) * (2 + e * c1) * s1 * s2) * Tv)) *
        ((1 + e * c1) ^ 2 / (G / L) ^ 3) := by
    dsimp only [ar, Bv, Tv]
    field_simp [hG.ne', hL.ne', he.ne', hq_ne]; ring
  have hsplit : (-6 / L * (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2) * ar ^ 3 * Bv) +
      μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2) *
        (3 * ar ^ 2 * Bv * (ar ^ 2 * c1 * (G ^ 2 / (e * L ^ 3))) -
          6 * ar ^ 3 * (G ^ 2 - H ^ 2) * s2 * ((2 + e * c1) * s1 / (e * L)))) *
      ((μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
        ((-G ^ 2 + 3 * H ^ 2) * (ar ^ 3 - (L / G) ^ 3) +
          3 * (G ^ 2 - H ^ 2) * ar ^ 3 * c2)) =
      (-6 / L * (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2) * ar ^ 3 * Bv)) *
        ((μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
          ((-G ^ 2 + 3 * H ^ 2) * (ar ^ 3 - (L / G) ^ 3) +
            3 * (G ^ 2 - H ^ 2) * ar ^ 3 * c2)) +
      (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2) *
        (3 * ar ^ 2 * Bv * (ar ^ 2 * c1 * (G ^ 2 / (e * L ^ 3))) -
          6 * ar ^ 3 * (G ^ 2 - H ^ 2) * s2 * ((2 + e * c1) * s1 / (e * L)))) *
        ((μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
          ((-G ^ 2 + 3 * H ^ 2) * (ar ^ 3 - (L / G) ^ 3) +
            3 * (G ^ 2 - H ^ 2) * ar ^ 3 * c2)) := by ring
  rw [hsplit, hp1, hp2a, hp2b, hp3]; ring

private lemma lAvg_brouwerHBar_alg (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G < L) (H g : ℝ) :
    let e := delaunayEcc L G
    let K := -G ^ 2 + 3 * H ^ 2
    let D := G ^ 2 - H ^ 2
    let M := 3 * D
    let P := μ ^ 6 * R ^ 4
    let H0c := (3 * P * K ^ 2) / (32 * G ^ 10 * L ^ 4)
    H0c +
      ((3 * P * K / (16 * L ^ 4 * G ^ 10)) * K +
        (-9 * P / (32 * L * G ^ 13)) *
          ((K ^ 2 + M ^ 2 / 2) * (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4) +
            2 * K * M * ((3 / 2) * e ^ 2 + (1 / 4) * e ^ 4) * Real.cos (2 * g) +
            (M ^ 2 / 2) * ((1 / 16) * e ^ 4) * Real.cos (4 * g)) +
        (3 * P * H ^ 2 * D / (8 * L ^ 3 * G ^ 11)) *
          (((3 / 2) + e ^ 2) - (3 / 2) * e ^ 2 * Real.cos (2 * g)) +
        ((-3 * P * K / (16 * e * L ^ 4 * G ^ 10)) *
            (K * e + (M * ((1 / 2) * e) - 2 * D * ((3 / 4) * e)) * Real.cos (2 * g)) +
          (3 * P / (16 * e * L * G ^ 13)) *
            ((K ^ 2 + M ^ 2 / 2) * ((5 / 2) * e + (15 / 4) * e ^ 3 + (5 / 16) * e ^ 5) +
              (2 * K * M * ((5 / 4) * e + (5 / 2) * e ^ 3 + (15 / 64) * e ^ 5) -
                2 * D * K * ((9 / 4) * e + (7 / 4) * e ^ 3 + (5 / 64) * e ^ 5)) * Real.cos (2 * g) +
              ((M ^ 2 / 2) * ((5 / 8) * e ^ 3 + (3 / 32) * e ^ 5) -
                D * M * ((7 / 8) * e ^ 3 + (1 / 16) * e ^ 5)) * Real.cos (4 * g))) +
        (-3 * P * D / (16 * e * L ^ 3 * G ^ 11)) *
          (M * ((5 / 2) * e + (3 / 4) * e ^ 3) - 2 * D * (e + (1 / 8) * e ^ 3) +
            K * (3 * e + (5 / 4) * e ^ 3) * Real.cos (2 * g) +
            ((3 / 16) * M * e ^ 3 - (3 / 8) * D * e ^ 3) * Real.cos (4 * g))) =
      brouwerK2 μ R L G H + brouwerL2 μ R L G H * Real.cos (2 * g) := by
  have hL : 0 < L := lt_trans hG hGL
  have he : 0 < delaunayEcc L G := delaunayEcc_pos hG hGL
  have he_sq : delaunayEcc L G ^ 2 = 1 - (G / L) ^ 2 := by
    linarith [one_sub_delaunayEcc_sq hG hGL.le]
  dsimp only []
  rw [brouwerK2_def, brouwerL2_def]
  set e := delaunayEcc L G
  have h1e : e ^ 3 = e * e ^ 2 := by ring
  have h2e : e ^ 5 = e * (e ^ 2) ^ 2 := by ring
  have h4e : e ^ 4 = (e ^ 2) ^ 2 := by ring
  rw [h2e, h4e, h1e, he_sq]
  field_simp [hG.ne', hL.ne', he.ne']
  ring

/-- Exact mean-anomaly average of `\bar{\mathcal{H}}` for `0 < G < L`:
`(2π)⁻¹ ∫_0^{2π} \bar{\mathcal{H}} dl = \mathcal{K}_2 + L_2 \cos(2 g)`. -/
theorem lAvg_brouwerHBar (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G < L) (H g : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi), brouwerHBar μ R L G H l g =
      brouwerK2 μ R L G H + brouwerL2 μ R L G H * Real.cos (2 * g) := by
  have hL : 0 < L := lt_trans hG hGL
  have he_lt : |delaunayEcc L G| < 1 := abs_delaunayEcc_lt_one hG hGL.le
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set e := delaunayEcc L G
  set K := -G ^ 2 + 3 * H ^ 2
  set D := G ^ 2 - H ^ 2
  set M := 3 * D
  set P := μ ^ 6 * R ^ 4
  set H0c := (3 * P * K ^ 2) / (32 * G ^ 10 * L ^ 4)
  let Φ : ℝ → ℝ := fun ν ↦ brouwerHBarCore μ R L G H g ν * ((1 + e * Real.cos ν) ^ 2 / (G / L) ^ 3)
  have hpt : ∀ l : ℝ, brouwerHBar μ R L G H l g = H0c + Φ (trueAnomaly e l) := fun l ↦
    brouwerHBar_pointwise μ R hG hGL H g l
  simp_rw [hpt]
  have hΦ_cont : Continuous Φ := by
    dsimp only [Φ, brouwerHBarCore]; fun_prop
  have hconst_avg : (2 * Real.pi)⁻¹ * ∫ _l in (0 : ℝ)..(2 * Real.pi), H0c = H0c := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [h2pi]
  have hΦ_int : IntervalIntegrable (fun l ↦ Φ (trueAnomaly e l)) volume 0 (2 * Real.pi) :=
    (hΦ_cont.comp (continuous_trueAnomaly he_lt)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hΦ_int,
    mul_add, hconst_avg, integral_meanAnomaly_eq_trueAnomaly he_lt hΦ_cont]
  have hcancel : ∫ ν in (0 : ℝ)..(2 * Real.pi),
      Φ ν * (Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos ν) ^ 2) =
      ∫ ν in (0 : ℝ)..(2 * Real.pi), brouwerHBarCore μ R L G H g ν := by
    refine intervalIntegral.integral_congr fun ν _ ↦ ?_
    have hq_ne : (1 + e * Real.cos ν) ≠ 0 := by
      have habs : |e * Real.cos ν| < 1 := by
        rw [abs_mul]
        calc |e| * |Real.cos ν| ≤ |e| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ < 1 := by simpa using he_lt
      linarith [neg_le_abs (e * Real.cos ν)]
    dsimp only [Φ]
    rw [sqrt_one_sub_delaunayEcc_sq hG hGL.le]
    field_simp [hG.ne', hL.ne', hq_ne]
  rw [hcancel]
  have h1 := avg_int_const_mul (3 * P * K / (16 * L ^ 4 * G ^ 10)) (avg_partAB_exp K M e g)
  have h2 := avg_int_const_mul (-9 * P / (32 * L * G ^ 13)) (avg_q4_Bsq K M e g)
  have h3 := avg_int_const_mul (3 * P * H ^ 2 * D / (8 * L ^ 3 * G ^ 11)) (avg_partC_exp_core e g)
  have h4a := avg_int_const_mul (-3 * P * K / (16 * e * L ^ 4 * G ^ 10))
    (avg_partB_imp_c0 K D M e g)
  have h4b := avg_int_const_mul (3 * P / (16 * e * L * G ^ 13)) (avg_partB_imp_q4 K D M e g)
  have h5 := avg_int_const_mul (-3 * P * D / (16 * e * L ^ 3 * G ^ 11))
    (avg_partC_imp_core K D M e g)
  have hF :=
    avg_int_add (by fun_prop) (by fun_prop)
      (avg_int_add (by fun_prop) (by fun_prop)
        (avg_int_add (by fun_prop) (by fun_prop)
          (avg_int_add (by fun_prop) (by fun_prop) h1 h2) h3)
        (avg_int_add (by fun_prop) (by fun_prop) h4a h4b)) h5
  dsimp only [brouwerHBarCore]
  rw [hF]
  exact lAvg_brouwerHBar_alg μ R hG hGL H g

/-- Double `(l, g)`-average of `\bar{\mathcal{H}}` equals Brouwer's second-order secular
Hamiltonian `\mathcal{K}_2` for `0 < G < L`. -/
theorem doubleAvg_brouwerHBar (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G < L) (H : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ g in (0 : ℝ)..(2 * Real.pi),
      (2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi), brouwerHBar μ R L G H l g =
      brouwerK2 μ R L G H := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp_rw [lAvg_brouwerHBar μ R hG hGL H]
  have hcos : (2 * Real.pi)⁻¹ * ∫ g in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * g) = 0 := by
    have h := avg_cos_add_int_mul 0 2
    simpa using h
  have h1 : (2 * Real.pi)⁻¹ * ∫ _g in (0 : ℝ)..(2 * Real.pi), brouwerK2 μ R L G H =
      brouwerK2 μ R L G H := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [h2pi]
  have h2 : (2 * Real.pi)⁻¹ * ∫ g in (0 : ℝ)..(2 * Real.pi),
      brouwerL2 μ R L G H * Real.cos (2 * g) = 0 := by
    rw [avg_int_const_mul _ hcos, mul_zero]
  simpa using avg_int_add continuous_const (by fun_prop) h1 h2

/-- Second-order homological equation `\label{condition-C-P-2}` (lines 943--960 of
`arXiv:2212.14243v1`): dividing by `\partial \mathcal{H}_0 / \partial L = -\mu^2 / L^3` gives
prefactor `L^3 / \mu^2`. -/
theorem vonZeipel_S2_homological_iff {μ : ℝ} (hμ : μ ≠ 0) {L : ℝ} (hL : L ≠ 0)
    (R G H l g v : ℝ) :
    deriv (keplerH0 μ) L * v = -(brouwerHBar μ R L G H l g - brouwerK2 μ R L G H) ↔
      v = (L ^ 3 / μ ^ 2) * (brouwerHBar μ R L G H l g - brouwerK2 μ R L G H) := by
  rw [(hasDerivAt_keplerH0 μ hL).deriv]
  constructor
  · intro hv
    have hmul := congrArg (fun x ↦ -(L ^ 3 / μ ^ 2) * x) hv
    have hL3 : L ^ 3 ≠ 0 := pow_ne_zero 3 hL
    have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
    have hlhs : -(L ^ 3 / μ ^ 2) * (-μ ^ 2 / L ^ 3 * v) = v := by field_simp [hL3, hμ2]
    rw [hlhs] at hmul; linarith
  · intro hv
    rw [hv]
    have hL3 : L ^ 3 ≠ 0 := pow_ne_zero 3 hL
    have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
    field_simp [hL3, hμ2]

/-- Explicit erratum witness for line 946 of `arXiv:2212.14243v1`: the printed prefactor
`-2 \mu^2 R^2 / L^3` in the equation for `\partial S_2 / \partial l` disagrees with the exact
homological prefactor `L^3 / \mu^2` (e.g. at `\mu = 1, R = 1, L = 1`, where `-2 \ne 1`). -/
theorem paper_S2_factor_counterexample :
    -(2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / (1 : ℝ) ^ 3) ≠ (1 : ℝ) ^ 3 / (1 : ℝ) ^ 2 ∧
      deriv (keplerH0 1) 1 * (-(2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / (1 : ℝ) ^ 3) * 1) ≠ -(1 : ℝ) := by
  rw [(hasDerivAt_keplerH0 1 one_ne_zero).deriv]
  norm_num

end ExactSecondOrderTheorems

/-! ### Part 4: Printed `\bar{\mathcal{H}}` and `\mathcal{K}_2` Formulas and Discrepancy Analysis -/

section PaperFormulas

/-- Printed `\bar{\mathcal{H}}_0(L, G, H)` (line 1008 of `arXiv:2212.14243v1`). -/
noncomputable def paperHBar0 (μ R L G H : ℝ) : ℝ :=
  3 * μ ^ 6 * R ^ 4 * (G ^ 2 - 3 * H ^ 2) ^ 2 / (32 * G ^ 10 * L ^ 4)

/-- Definitional equation for `paperHBar0`. -/
theorem paperHBar0_def (μ R L G H : ℝ) :
    paperHBar0 μ R L G H =
      3 * μ ^ 6 * R ^ 4 * (G ^ 2 - 3 * H ^ 2) ^ 2 / (32 * G ^ 10 * L ^ 4) := (rfl)

/-- Printed `\bar{\mathcal{H}}_3(L, G, H, \nu, g)` (lines 1011--1046 of `arXiv:2212.14243v1`),
with `e = delaunayEcc L G`. -/
noncomputable def paperHBar3 (μ R L G H ν g : ℝ) : ℝ :=
  -(3 * μ ^ 6 * R ^ 4 / (16 * G ^ 8 * L ^ 7)) *
    (-12 * delaunayEcc L G * G ^ 2 * H ^ 2 * L * Real.sin (g + ν) ^ 2 * Real.cos (2 * g + ν) -
      4 * delaunayEcc L G * G ^ 2 * H ^ 2 * L * Real.sin (g + ν) ^ 2 *
        Real.cos (2 * g + 3 * ν) +
      12 * delaunayEcc L G * H ^ 4 * L * Real.sin (g + ν) ^ 2 * Real.cos (2 * g + ν) +
      4 * delaunayEcc L G * H ^ 4 * L * Real.sin (g + ν) ^ 2 * Real.cos (2 * g + 3 * ν) +
      3 * G ^ 5 * Real.cos (2 * (g + ν)) - 12 * G ^ 3 * H ^ 2 * Real.cos (2 * (g + ν)) -
      12 * G ^ 2 * H ^ 2 * L * Real.sin (g + ν) ^ 2 * Real.cos (2 * (g + ν)) +
      9 * G * H ^ 4 * Real.cos (2 * (g + ν)) +
      12 * H ^ 4 * L * Real.sin (g + ν) ^ 2 * Real.cos (2 * (g + ν)) -
      G ^ 5 + 6 * G ^ 3 * H ^ 2 - 9 * G * H ^ 4)

/-- Definitional equation for `paperHBar3`. -/
theorem paperHBar3_def (μ R L G H ν g : ℝ) :
    paperHBar3 μ R L G H ν g =
      -(3 * μ ^ 6 * R ^ 4 / (16 * G ^ 8 * L ^ 7)) *
        (-12 * delaunayEcc L G * G ^ 2 * H ^ 2 * L * Real.sin (g + ν) ^ 2 * Real.cos (2 * g + ν) -
          4 * delaunayEcc L G * G ^ 2 * H ^ 2 * L * Real.sin (g + ν) ^ 2 *
            Real.cos (2 * g + 3 * ν) +
          12 * delaunayEcc L G * H ^ 4 * L * Real.sin (g + ν) ^ 2 * Real.cos (2 * g + ν) +
          4 * delaunayEcc L G * H ^ 4 * L * Real.sin (g + ν) ^ 2 * Real.cos (2 * g + 3 * ν) +
          3 * G ^ 5 * Real.cos (2 * (g + ν)) - 12 * G ^ 3 * H ^ 2 * Real.cos (2 * (g + ν)) -
          12 * G ^ 2 * H ^ 2 * L * Real.sin (g + ν) ^ 2 * Real.cos (2 * (g + ν)) +
          9 * G * H ^ 4 * Real.cos (2 * (g + ν)) +
          12 * H ^ 4 * L * Real.sin (g + ν) ^ 2 * Real.cos (2 * (g + ν)) -
          G ^ 5 + 6 * G ^ 3 * H ^ 2 - 9 * G * H ^ 4) := (rfl)

/-- Printed `\bar{\mathcal{H}}_6(L, G, H, \nu, g)` (lines 1048--1064 of `arXiv:2212.14243v1`). -/
noncomputable def paperHBar6 (μ R L G H ν g : ℝ) : ℝ :=
  -(9 * μ ^ 6 * R ^ 4 / (32 * G ^ 4 * L ^ 10)) *
    (9 * G ^ 4 * Real.cos (2 * (g + ν)) ^ 2 - 6 * G ^ 4 * Real.cos (2 * (g + ν)) -
      18 * G ^ 2 * H ^ 2 * Real.cos (2 * (g + ν)) ^ 2 +
      24 * G ^ 2 * H ^ 2 * Real.cos (2 * (g + ν)) +
      9 * H ^ 4 * Real.cos (2 * (g + ν)) ^ 2 - 18 * H ^ 4 * Real.cos (2 * (g + ν)) +
      G ^ 4 - 6 * G ^ 2 * H ^ 2 + 9 * H ^ 4)

/-- Definitional equation for `paperHBar6`. -/
theorem paperHBar6_def (μ R L G H ν g : ℝ) :
    paperHBar6 μ R L G H ν g =
      -(9 * μ ^ 6 * R ^ 4 / (32 * G ^ 4 * L ^ 10)) *
        (9 * G ^ 4 * Real.cos (2 * (g + ν)) ^ 2 - 6 * G ^ 4 * Real.cos (2 * (g + ν)) -
          18 * G ^ 2 * H ^ 2 * Real.cos (2 * (g + ν)) ^ 2 +
          24 * G ^ 2 * H ^ 2 * Real.cos (2 * (g + ν)) +
          9 * H ^ 4 * Real.cos (2 * (g + ν)) ^ 2 - 18 * H ^ 4 * Real.cos (2 * (g + ν)) +
          G ^ 4 - 6 * G ^ 2 * H ^ 2 + 9 * H ^ 4) := (rfl)

/-- Combined printed `\bar{\mathcal{H}}` formula from lines 1001--1065 of `arXiv:2212.14243v1`
(with the intended exponent `(\mathbf{a}/\mathbf{r})^6` on `\bar{\mathcal{H}}_6`, correcting the
line 1004 typesetting typo `(\mathbf{a}/\mathbf{r})^3`). -/
noncomputable def paperHBar (μ R L G H l g : ℝ) : ℝ :=
  paperHBar0 μ R L G H +
    paperHBar3 μ R L G H (trueAnomaly (delaunayEcc L G) l) g * radiusRatio L G l ^ 3 +
    paperHBar6 μ R L G H (trueAnomaly (delaunayEcc L G) l) g * radiusRatio L G l ^ 6

/-- Definitional equation for `paperHBar`. -/
theorem paperHBar_def (μ R L G H l g : ℝ) :
    paperHBar μ R L G H l g =
      paperHBar0 μ R L G H +
        paperHBar3 μ R L G H (trueAnomaly (delaunayEcc L G) l) g * radiusRatio L G l ^ 3 +
        paperHBar6 μ R L G H (trueAnomaly (delaunayEcc L G) l) g * radiusRatio L G l ^ 6 := (rfl)

/-- Printed second-order secular Hamiltonian `\mathcal{K}_2(L, G, H)` (lines 1069--1087 of
`arXiv:2212.14243v1`). -/
noncomputable def paperK2 (μ R L G H : ℝ) : ℝ :=
  -(3 * μ ^ 6 * R ^ 4 / (512 * G ^ 13 * L ^ 5)) *
    (99 * G ^ 8 - 48 * G ^ 7 * L -
      2 * G ^ 6 * (167 * H ^ 2 + 495 * L ^ 2) +
      288 * G ^ 5 * H ^ 2 * L +
      G ^ 4 * (307 * H ^ 4 + 2860 * H ^ 2 * L ^ 2 + 1155 * L ^ 4) -
      432 * G ^ 3 * H ^ 4 * L -
      70 * G ^ 2 * (37 * H ^ 4 * L ^ 2 + 45 * H ^ 2 * L ^ 4) +
      2835 * H ^ 4 * L ^ 4)

/-- Definitional equation for `paperK2`. -/
theorem paperK2_def (μ R L G H : ℝ) :
    paperK2 μ R L G H =
      -(3 * μ ^ 6 * R ^ 4 / (512 * G ^ 13 * L ^ 5)) *
        (99 * G ^ 8 - 48 * G ^ 7 * L -
          2 * G ^ 6 * (167 * H ^ 2 + 495 * L ^ 2) +
          288 * G ^ 5 * H ^ 2 * L +
          G ^ 4 * (307 * H ^ 4 + 2860 * H ^ 2 * L ^ 2 + 1155 * L ^ 4) -
          432 * G ^ 3 * H ^ 4 * L -
          70 * G ^ 2 * (37 * H ^ 4 * L ^ 2 + 45 * H ^ 2 * L ^ 4) +
          2835 * H ^ 4 * L ^ 4) := (rfl)

/-- Structural identity explaining the discrepancy between `paperHBar` and `brouwerHBar`:
`paperHBar` equals the second-order expression obtained by holding `a / r` and `\nu` fixed when
differentiating `\mathcal{H}_1` with respect to `L` and `G`, and reversing the sign of the
explicit `\partial \mathcal{H}_1 / \partial G` term. -/
theorem paperHBar_eq_explicit_with_flipped_dG (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L)
    (H l g : ℝ) :
    paperHBar μ R L G H l g =
      (1 / 2) * deriv (fun L' ↦ deriv (keplerH0 μ) L') L *
          (deriv (fun l' ↦ brouwerS1 μ R L G H l' g) l) ^ 2 +
        ((-6 / L) * oblateH1 μ R L G H l g) *
          deriv (fun l' ↦ brouwerS1 μ R L G H l' g) l -
        ((3 * μ ^ 4 * R ^ 2 * H ^ 2 / (2 * L ^ 6 * G ^ 3)) * radiusRatio L G l ^ 3 *
            (Real.cos (2 * g + 2 * trueAnomaly (delaunayEcc L G) l) - 1)) *
          deriv (fun g' ↦ brouwerS1 μ R L G H l g') g := by
  have hL : 0 < L := lt_of_lt_of_le hG hGL
  rw [(hasDerivAt_keplerH0_deriv μ hL.ne').deriv,
    (hasDerivAt_brouwerS1_l μ R hG hGL H l g).deriv,
    (hasDerivAt_brouwerS1_g μ R L G H l g).deriv]
  simp only [paperHBar_def, paperHBar0_def, paperHBar3_def, paperHBar6_def, oblateH1_def]
  set ν := trueAnomaly (delaunayEcc L G) l
  have hsin2 : Real.sin (g + ν) ^ 2 = (1 - Real.cos (2 * g + 2 * ν)) / 2 := by
    have h := Real.cos_two_mul (g + ν)
    have hsq := Real.sin_sq_add_cos_sq (g + ν)
    rw [show 2 * (g + ν) = 2 * g + 2 * ν by ring] at h
    linarith
  have h2ang : 2 * (g + ν) = 2 * g + 2 * ν := by ring
  rw [h2ang, hsin2]
  field_simp [hG.ne', hL.ne']; ring

/-- Exact `(l, g)`-average of the paper's `paperHBar` equals the printed formula `paperK2` for all
`0 < G ≤ L` (verifying the integration step on lines 1066--1087 of `arXiv:2212.14243v1`). -/
theorem doubleAvg_paperHBar_eq_paperK2 (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) (H : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ g in (0 : ℝ)..(2 * Real.pi),
      (2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi), paperHBar μ R L G H l g =
      paperK2 μ R L G H := by
  have hL : 0 < L := lt_of_lt_of_le hG hGL
  have he_lt : |delaunayEcc L G| < 1 := abs_delaunayEcc_lt_one hG hGL
  have he_sq : delaunayEcc L G ^ 2 = 1 - (G / L) ^ 2 := by
    linarith [one_sub_delaunayEcc_sq hG hGL]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set e := delaunayEcc L G
  set K := -G ^ 2 + 3 * H ^ 2
  set D := G ^ 2 - H ^ 2
  set M := 3 * D
  set P := μ ^ 6 * R ^ 4
  set H0c := (3 * P * K ^ 2) / (32 * G ^ 10 * L ^ 4)
  -- First compute the exact `l`-average of `paperHBar` for each fixed `g`.
  have hlavg : ∀ g : ℝ, (2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi),
      paperHBar μ R L G H l g =
      (H0c + (3 * P * K ^ 2) / (16 * L ^ 4 * G ^ 10) -
        (9 * P / (32 * L * G ^ 13)) *
          ((K ^ 2 + M ^ 2 / 2) * (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4)) -
        (3 * P * H ^ 2 * D / (8 * L ^ 3 * G ^ 11)) * ((3 / 2) + e ^ 2)) +
      (-(9 * P / (32 * L * G ^ 13)) *
          (2 * K * M * ((3 / 2) * e ^ 2 + (1 / 4) * e ^ 4)) +
        (3 * P * H ^ 2 * D / (8 * L ^ 3 * G ^ 11)) * ((3 / 2) * e ^ 2)) * Real.cos (2 * g) +
      (-(9 * P / (32 * L * G ^ 13)) * ((M ^ 2 / 2) * ((1 / 16) * e ^ 4))) *
        Real.cos (4 * g) := fun g ↦ by
    let B : ℝ → ℝ := fun ν ↦ K + M * Real.cos (2 * g + 2 * ν)
    let q : ℝ → ℝ := fun ν ↦ 1 + e * Real.cos ν
    let T : ℝ → ℝ := fun ν ↦
      3 * Real.cos (2 * g + 2 * ν) + 3 * e * Real.cos (2 * g + ν) + e * Real.cos (2 * g + 3 * ν)
    let Fp : ℝ → ℝ := fun ν ↦
      (3 * P * K / (16 * L ^ 4 * G ^ 10)) * (q ν * B ν) -
        (9 * P / (32 * L * G ^ 13)) * (q ν ^ 4 * B ν ^ 2) -
        (3 * P * H ^ 2 * D / (8 * L ^ 3 * G ^ 11)) * (q ν * (Real.cos (2 * g + 2 * ν) - 1) * T ν)
    let Φp : ℝ → ℝ := fun ν ↦ Fp ν * (q ν ^ 2 / (G / L) ^ 3)
    have hpt : ∀ l : ℝ, paperHBar μ R L G H l g = H0c + Φp (trueAnomaly e l) := fun l ↦ by
      rw [paperHBar_eq_explicit_with_flipped_dG μ R hG hGL H l g,
        (hasDerivAt_keplerH0_deriv μ hL.ne').deriv,
        (hasDerivAt_brouwerS1_l μ R hG hGL H l g).deriv,
        (hasDerivAt_brouwerS1_g μ R L G H l g).deriv]
      dsimp only [Φp, Fp, B, q, T, H0c, P, M, D, K]
      rw [oblateH1_def, radiusRatio_def]
      have hq_ne : (1 + e * Real.cos (trueAnomaly e l)) ≠ 0 := by
        have habs : |e * Real.cos (trueAnomaly e l)| < 1 := by
          rw [abs_mul]
          calc |e| * |Real.cos (trueAnomaly e l)| ≤ |e| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ < 1 := by simpa using he_lt
        linarith [neg_le_abs (e * Real.cos (trueAnomaly e l))]
      field_simp [hG.ne', hL.ne', hq_ne]; ring
    simp_rw [hpt]
    have hΦp_cont : Continuous Φp := by fun_prop
    have hconst_avg : (2 * Real.pi)⁻¹ * ∫ _l in (0 : ℝ)..(2 * Real.pi), H0c = H0c := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [h2pi]
    have hΦp_int : IntervalIntegrable (fun l ↦ Φp (trueAnomaly e l)) volume 0 (2 * Real.pi) :=
      (hΦp_cont.comp (continuous_trueAnomaly he_lt)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const hΦp_int,
      mul_add, hconst_avg, integral_meanAnomaly_eq_trueAnomaly he_lt hΦp_cont]
    have hcancel : ∫ ν in (0 : ℝ)..(2 * Real.pi),
        Φp ν * (Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos ν) ^ 2) =
        ∫ ν in (0 : ℝ)..(2 * Real.pi), Fp ν := by
      refine intervalIntegral.integral_congr fun ν _ ↦ ?_
      have hq_ne : (1 + e * Real.cos ν) ≠ 0 := by
        have habs : |e * Real.cos ν| < 1 := by
          rw [abs_mul]
          calc |e| * |Real.cos ν| ≤ |e| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ < 1 := by simpa using he_lt
        linarith [neg_le_abs (e * Real.cos ν)]
      dsimp only [Φp, q]
      rw [sqrt_one_sub_delaunayEcc_sq hG hGL]
      field_simp [hG.ne', hL.ne', hq_ne]
    rw [hcancel]
    have h1 := avg_int_const_mul (3 * P * K / (16 * L ^ 4 * G ^ 10)) (avg_partAB_exp K M e g)
    have h2 := avg_int_const_mul (9 * P / (32 * L * G ^ 13)) (avg_q4_Bsq K M e g)
    have h3 := avg_int_const_mul (3 * P * H ^ 2 * D / (8 * L ^ 3 * G ^ 11))
      (avg_partC_exp_core e g)
    have hFp : (2 * Real.pi)⁻¹ * ∫ ν in (0 : ℝ)..(2 * Real.pi), Fp ν = _ :=
      avg_int_sub (by fun_prop) (by fun_prop)
        (avg_int_sub (by fun_prop) (by fun_prop) h1 h2) h3
    rw [hFp]; ring
  simp_rw [hlavg]
  have hc2 : (2 * Real.pi)⁻¹ * ∫ g in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * g) = 0 := by
    simpa using avg_cos_add_int_mul 0 2
  have hc4 : (2 * Real.pi)⁻¹ * ∫ g in (0 : ℝ)..(2 * Real.pi), Real.cos (4 * g) = 0 := by
    simpa using avg_cos_add_int_mul 0 4
  have hconst : (2 * Real.pi)⁻¹ * ∫ _g in (0 : ℝ)..(2 * Real.pi),
      (H0c + (3 * P * K ^ 2) / (16 * L ^ 4 * G ^ 10) -
        (9 * P / (32 * L * G ^ 13)) *
          ((K ^ 2 + M ^ 2 / 2) * (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4)) -
        (3 * P * H ^ 2 * D / (8 * L ^ 3 * G ^ 11)) * ((3 / 2) + e ^ 2)) =
      (H0c + (3 * P * K ^ 2) / (16 * L ^ 4 * G ^ 10) -
        (9 * P / (32 * L * G ^ 13)) *
          ((K ^ 2 + M ^ 2 / 2) * (1 + 3 * e ^ 2 + (3 / 8) * e ^ 4)) -
        (3 * P * H ^ 2 * D / (8 * L ^ 3 * G ^ 11)) * ((3 / 2) + e ^ 2)) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [h2pi]
  have hterm2 := (avg_int_const_mul
    (-(9 * P / (32 * L * G ^ 13)) * (2 * K * M * ((3 / 2) * e ^ 2 + (1 / 4) * e ^ 4)) +
      (3 * P * H ^ 2 * D / (8 * L ^ 3 * G ^ 11)) * ((3 / 2) * e ^ 2)) hc2).trans (mul_zero _)
  have hterm4 := (avg_int_const_mul
    (-(9 * P / (32 * L * G ^ 13)) * ((M ^ 2 / 2) * ((1 / 16) * e ^ 4))) hc4).trans (mul_zero _)
  have htot := avg_int_add (by fun_prop) (by fun_prop)
    (avg_int_add continuous_const (by fun_prop) hconst hterm2) hterm4
  rw [add_zero, add_zero] at htot
  rw [htot, paperK2_def]
  dsimp only [H0c, P, M, D, K]
  rw [show e ^ 4 = (e ^ 2) ^ 2 by ring, he_sq]
  field_simp [hG.ne', hL.ne']
  ring

end PaperFormulas

/-! ### Part 5: Explicit Rational Witnesses and Non-Vacuity Benchmark -/

section ConcreteWitnesses

private lemma delaunayEcc_5_3 : delaunayEcc 5 3 = 4 / 5 := by
  rw [delaunayEcc_def]
  rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma trueAnomaly_5_3_zero : trueAnomaly (delaunayEcc 5 3) 0 = 0 := by
  exact trueAnomaly_zero (abs_delaunayEcc_lt_one (by norm_num : (0 : ℝ) < 3) (by norm_num))

private lemma radiusRatio_5_3_zero : radiusRatio 5 3 0 = 5 := by
  rw [radiusRatio_def, trueAnomaly_5_3_zero, Real.cos_zero, mul_one, delaunayEcc_5_3]
  norm_num

/-- Explicit erratum witness on a genuine non-degenerate eccentric inclined orbit
`(μ = 1, R = 1, L = 5, G = 3, H = 1, l = 0, g = 0)` (`0 < H < G < L`, `e = 4 / 5`, `cos I = 1 / 3`):
the printed `paperHBar` disagrees with the exact second-order integrand `brouwerHBar`. -/
theorem brouwerHBar_ne_paperHBar_counterexample :
    brouwerHBar 1 1 5 3 1 0 0 ≠ paperHBar 1 1 5 3 1 0 0 := by
  have hG : (0 : ℝ) < 3 := by norm_num
  have hGL : (3 : ℝ) < 5 := by norm_num
  have hL : (5 : ℝ) ≠ 0 := by norm_num
  rw [brouwerHBar_def, paperHBar_eq_explicit_with_flipped_dG 1 1 hG hGL.le 1 0 0,
    (hasDerivAt_keplerH0_deriv 1 hL).deriv,
    (hasDerivAt_brouwerS1_l 1 1 hG hGL.le 1 0 0).deriv,
    (hasDerivAt_oblateH1_L 1 1 hG hGL 1 0 0).deriv,
    (hasDerivAt_oblateH1_G 1 1 hG hGL 1 0 0).deriv,
    (hasDerivAt_brouwerS1_g 1 1 5 3 1 0 0).deriv]
  simp only [oblateH1_def, radiusRatio_5_3_zero, delaunayEcc_5_3, mul_zero]
  norm_num

/-- Explicit erratum witness on the genuine eccentric inclined orbit
`(μ = 1, R = 1, L = 5, G = 3, H = 1)` (`0 < H < G < L`): the true second-order secular
Hamiltonian (`doubleAvg_brouwerHBar = brouwerK2`) disagrees with the printed `paperK2`. -/
theorem brouwerK2_ne_paperK2_counterexample :
    ((2 * Real.pi)⁻¹ * ∫ g in (0 : ℝ)..(2 * Real.pi),
      (2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi), brouwerHBar 1 1 5 3 1 l g) ≠
      paperK2 1 1 5 3 1 := by
  rw [doubleAvg_brouwerHBar 1 1 (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 5) 1,
    brouwerK2_def, paperK2_def]
  norm_num

/-- Non-vacuity benchmark on the eccentric inclined orbit `(μ = 1, R = 1, L = 5, G = 3, H = 1)`
(`0 < H < G < L`, eccentricity `e = 4 / 5`, inclination `cos I = 1 / 3`), giving exact rational
evaluations of `brouwerK1`, `brouwerK2`, `brouwerL2`, and `paperK2`. -/
theorem benchmark_eccentric_inclined_orbit :
    brouwerK1 1 1 5 3 1 = -1 / 20250 ∧
      brouwerK2 1 1 5 3 1 = -163 / 1476225000 ∧
      brouwerL2 1 1 5 3 1 = -4 / 61509375 ∧
      paperK2 1 1 5 3 1 = -5189 / 147622500 := by
  rw [brouwerK1_def, brouwerK2_def, brouwerL2_def, paperK2_def]
  norm_num

end ConcreteWitnesses

end

end Papers.arxiv_2212_14243
