module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "Maclaurin Integration: A
   Weapon Against Infamous Integrals", arXiv:2201.12717 (v1), https://arxiv.org/abs/2201.12717.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Papers.arxiv_2201_12717.Kernel

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Maclaurin Integration Formula, Finite Remainder, and Analytic Convergence

This module formalizes the repeated integration-by-parts expansion, the main Maclaurin
Integration series formula, analytic convergence criteria on `(0, 2)`, and the smooth
(real-analytic on `(0, 2)`) counterexample illustrating that the local radius of convergence at
`x ∈ (0, 2)` must exceed `|1 - x|`.

## Main declarations

* `Papers.arxiv_2201_12717.maclaurin_ibp_step`: single integration-by-parts step for
  derivatives of `x * f(x)` against `maclaurinKernel`.
* `Papers.arxiv_2201_12717.maclaurin_partialSum_hasDerivAt`: derivative identity
  `d/dx (∑ u ∈ range (N + 1), maclaurinTerm f u x) = f x - iteratedDeriv (N + 1) (t * f t) x * S_N`
  on `(0, 2)`.
* `Papers.arxiv_2201_12717.maclaurin_finite_expansion_Icc`,
  `Papers.arxiv_2201_12717.maclaurin_finite_expansion`, and
  `Papers.arxiv_2201_12717.maclaurin_three_step_expansion`: finite `N`-step and `3`-step
  integration-by-parts expansions with explicit integral remainder.
* `Papers.arxiv_2201_12717.maclaurin_integration_of_tendsto_remainder`: main Maclaurin
  Integration series identity under vanishing integral remainder.
* `Papers.arxiv_2201_12717.maclaurin_integration_of_hasFPowerSeriesOnBall` and
  `Papers.arxiv_2201_12717.maclaurin_integration_of_entire`: main Maclaurin Integration
  series identity whenever `t ↦ t * f t` admits a power series on a ball of radius `> |1 - x|`
  (in particular, when `t ↦ t * f t` extends to an entire function on `ℂ`).
* `Papers.arxiv_2201_12717.hasDerivAt_maclaurinSeries_add_const`: antiderivative property
  `d/dx (maclaurinSeries f x + C) = f x` on `(0, 2)`.
* `Papers.arxiv_2201_12717.counterexampleIntegrand`,
  `Papers.arxiv_2201_12717.counterexample_smooth_divergent`, and
  `Papers.arxiv_2201_12717.not_maclaurin_formula_of_smooth`: smooth function
  `f(x) = (x * (x + 1 / 4))⁻¹` on `(0, 2)` whose Maclaurin series diverges at `x = 1 / 4`,
  directly refuting Subsection 2.1's naive smoothness-sufficiency claim.

## Source correspondence

* `main.tex` (arXiv:2201.12717v1):
  * Section 1.2, Eq. (1.2.1) and Eq. (1.2.2).
  * Section 1.3, finite `N`-step series with integral tail term (line 191).
  * Section 2 (Formula) and Subsection 2.1 (Conditions).
-/

public section

open Filter Set Topology
open scoped Nat ENNReal

namespace Papers.arxiv_2201_12717

/-- Helper: on an open set `U ⊆ ℝ`, `ContDiffOn ℝ (u + 1 : ℕ) g U` implies that `iteratedDeriv u g`
is differentiable on `U` and `iteratedDeriv (u + 1) g` is continuous on `U`. -/
private lemma contDiffOn_succ_iteratedDeriv_props {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (u : ℕ) (hg : ContDiffOn ℝ (u + 1 : ℕ) g U) :
    DifferentiableOn ℝ (iteratedDeriv u g) U ∧ ContinuousOn (iteratedDeriv (u + 1) g) U := by
  have h1 : ContDiffOn ℝ (1 : ℕ) (iteratedDeriv u g) U := by
    cases u with
    | zero =>
      simpa using hg
    | succ m =>
      have hsplit := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
        hU.uniqueDiffOn).mp hg
      exact hsplit.2.congr (fun x hx ↦ (iteratedDerivWithin_of_isOpen hU hx).symm)
  have h1' : ContDiffOn ℝ 1 (iteratedDeriv u g) U := by exact_mod_cast h1
  rw [contDiffOn_one_iff_derivWithin] at h1'
  · rw [iteratedDeriv_succ]
    exact ⟨h1'.1, h1'.2.congr fun x hx ↦ (derivWithin_of_isOpen hU hx).symm⟩
  · exact hU.uniqueDiffOn

/-- Helper: `ContDiffAt ℝ (u + 1 : ℕ) g x` implies `DifferentiableAt ℝ (iteratedDeriv u g) x` and
`ContinuousAt (iteratedDeriv (u + 1) g) x`. -/
private lemma contDiffAt_succ_iteratedDeriv_props {g : ℝ → ℝ} {x : ℝ}
    (u : ℕ) (hg : ContDiffAt ℝ (u + 1 : ℕ) g x) :
    DifferentiableAt ℝ (iteratedDeriv u g) x ∧ ContinuousAt (iteratedDeriv (u + 1) g) x := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hg.contDiffOn (m := ((u + 1 : ℕ) : ℕ∞)) (by simp) (by simp)
  have hV_open : IsOpen (interior U) := isOpen_interior
  have hxV : x ∈ interior U := mem_interior_iff_mem_nhds.mpr hU_nhds
  have hV_cd : ContDiffOn ℝ (u + 1 : ℕ) g (interior U) := hU_cd.mono interior_subset
  obtain ⟨hdiff, hcont⟩ := contDiffOn_succ_iteratedDeriv_props hV_open u hV_cd
  exact ⟨hdiff.differentiableAt (hV_open.mem_nhds hxV),
    hcont.continuousAt (hV_open.mem_nhds hxV)⟩

/-- Helper: continuity of `maclaurinKernel N` at any `x ∈ (0, 2)`. -/
private lemma continuousAt_maclaurinKernel (N : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    ContinuousAt (maclaurinKernel N) x := by
  cases N with
  | zero =>
    have hk := (hasDerivAt_neg_maclaurinKernel_zero hx).continuousAt
    simpa using hk.neg
  | succ m =>
    have hk := (hasDerivAt_neg_maclaurinKernel_succ m hx).continuousAt
    simpa using hk.neg

/-- Single integration-by-parts step on `[[a, b]] ⊆ (0, 2)` (Eq. 1.2.1). -/
theorem maclaurin_ibp_step {g : ℝ → ℝ} {a b : ℝ} (hab : uIcc a b ⊆ Ioo (0 : ℝ) 2)
    (u : ℕ) (hg : ContDiffOn ℝ (u + 1) g (Ioo (0 : ℝ) 2)) :
    (∫ x in a..b, iteratedDeriv u g x * (if u = 0 then x⁻¹ else maclaurinKernel (u - 1) x)) =
      (iteratedDeriv u g b * (-maclaurinKernel u b) -
        iteratedDeriv u g a * (-maclaurinKernel u a)) -
      ∫ x in a..b, iteratedDeriv (u + 1) g x * (-maclaurinKernel u x) := by
  have hg' : ContDiffOn ℝ (u + 1 : ℕ) g (Ioo (0 : ℝ) 2) := by exact_mod_cast hg
  obtain ⟨hdiff_u, hcont_u1⟩ := contDiffOn_succ_iteratedDeriv_props isOpen_Ioo u hg'
  have hu_deriv : ∀ x ∈ uIcc a b,
      HasDerivAt (iteratedDeriv u g) (iteratedDeriv (u + 1) g x) x := by
    intro x hx
    have hx02 : x ∈ Ioo (0 : ℝ) 2 := hab hx
    rw [iteratedDeriv_succ]
    exact (hdiff_u.differentiableAt (isOpen_Ioo.mem_nhds hx02)).hasDerivAt
  have hv_deriv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y : ℝ ↦ -maclaurinKernel u y)
        (if u = 0 then x⁻¹ else maclaurinKernel (u - 1) x) x := by
    intro x hx
    have hx02 : x ∈ Ioo (0 : ℝ) 2 := hab hx
    cases u with
    | zero =>
      simp only [↓reduceIte]
      exact hasDerivAt_neg_maclaurinKernel_zero hx02
    | succ u =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact hasDerivAt_neg_maclaurinKernel_succ u hx02
  have hu_int : IntervalIntegrable (iteratedDeriv (u + 1) g) MeasureTheory.volume a b :=
    (hcont_u1.mono hab).intervalIntegrable
  have hv_int : IntervalIntegrable
      (fun x : ℝ ↦ if u = 0 then x⁻¹ else maclaurinKernel (u - 1) x)
      MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    have hx02 : x ∈ Ioo (0 : ℝ) 2 := hab hx
    cases u with
    | zero =>
      simp only [↓reduceIte]
      exact (continuousAt_inv₀ hx02.1.ne').continuousWithinAt
    | succ u =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact (continuousAt_maclaurinKernel u hx02).continuousWithinAt
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu_int hv_int

/-- Derivative of the `N`-th Maclaurin partial sum:
`d/dx (∑ u ∈ range (N + 1), maclaurinTerm f u x) = f x - iteratedDeriv (N + 1) (t * f t) x * S_N`
on `(0, 2)`. -/
theorem maclaurin_partialSum_hasDerivAt (f : ℝ → ℝ) (N : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2)
    (hg : ContDiffAt ℝ (N + 1) (fun t : ℝ ↦ t * f t) x) :
    HasDerivAt (fun y : ℝ ↦ ∑ u ∈ Finset.range (N + 1), maclaurinTerm f u y)
      (f x - iteratedDeriv (N + 1) (fun t : ℝ ↦ t * f t) x * maclaurinKernel N x) x := by
  let g : ℝ → ℝ := fun t : ℝ ↦ t * f t
  induction N with
  | zero =>
    have h0 : (fun y : ℝ ↦ ∑ u ∈ Finset.range 1, maclaurinTerm f u y) =
        (fun y : ℝ ↦ g y * (-maclaurinKernel 0 y)) := by
      ext y
      simp [maclaurinTerm_def, g]
    rw [h0]
    have hg' : ContDiffAt ℝ (0 + 1 : ℕ) g x := by exact_mod_cast hg
    obtain ⟨hdiff0, -⟩ := contDiffAt_succ_iteratedDeriv_props 0 hg'
    have hg0 : HasDerivAt g (iteratedDeriv 1 g x) x := by
      rw [iteratedDeriv_one]
      simpa using hdiff0.hasDerivAt
    have hprod := hg0.mul (hasDerivAt_neg_maclaurinKernel_zero hx)
    convert hprod using 1
    dsimp [g]
    have hx0 : x ≠ 0 := hx.1.ne'
    field_simp [hx0]
    ring
  | succ N ih =>
    have hg_prev : ContDiffAt ℝ (N + 1) g x := hg.of_le (by exact_mod_cast Nat.le_succ (N + 1))
    have hrec := ih hg_prev
    have hterm_fn : (fun y : ℝ ↦ maclaurinTerm f (N + 1) y) =
        (fun y : ℝ ↦ iteratedDeriv (N + 1) g y * (-maclaurinKernel (N + 1) y)) := by
      ext y
      simp [maclaurinTerm_def, g]
    have hg' : ContDiffAt ℝ (N + 1 + 1 : ℕ) g x := by exact_mod_cast hg
    obtain ⟨hdiffN1, -⟩ := contDiffAt_succ_iteratedDeriv_props (N + 1) hg'
    have hgu : HasDerivAt (iteratedDeriv (N + 1) g) (iteratedDeriv (N + 2) g x) x := by
      rw [iteratedDeriv_succ (n := N + 1)]
      exact hdiffN1.hasDerivAt
    have hterm_deriv : HasDerivAt (fun y : ℝ ↦ maclaurinTerm f (N + 1) y)
        (iteratedDeriv (N + 2) g x * (-maclaurinKernel (N + 1) x) +
          iteratedDeriv (N + 1) g x * maclaurinKernel N x) x := by
      rw [hterm_fn]
      exact hgu.mul (hasDerivAt_neg_maclaurinKernel_succ N hx)
    have hsum_fn : (fun y : ℝ ↦ ∑ u ∈ Finset.range (N + 2), maclaurinTerm f u y) =
        (fun y : ℝ ↦ (∑ u ∈ Finset.range (N + 1), maclaurinTerm f u y) +
          maclaurinTerm f (N + 1) y) := by
      ext y
      rw [Finset.sum_range_succ]
    rw [hsum_fn]
    convert hrec.add hterm_deriv using 1
    dsimp [g]
    ring

/-- Finite `N`-step Maclaurin expansion on `[[a, b]] ⊆ (0, 2)` (line 191). -/
theorem maclaurin_finite_expansion_Icc (f : ℝ → ℝ) (N : ℕ) {a b : ℝ}
    (hab : uIcc a b ⊆ Ioo (0 : ℝ) 2) (hf : ContinuousOn f (Ioo (0 : ℝ) 2))
    (hg : ContDiffOn ℝ (N + 1) (fun t : ℝ ↦ t * f t) (Ioo (0 : ℝ) 2)) :
    (∫ x in a..b, f x) =
      ((∑ u ∈ Finset.range (N + 1), maclaurinTerm f u b) -
        (∑ u ∈ Finset.range (N + 1), maclaurinTerm f u a)) +
      ∫ x in a..b, iteratedDeriv (N + 1) (fun t : ℝ ↦ t * f t) x * maclaurinKernel N x := by
  let g : ℝ → ℝ := fun t : ℝ ↦ t * f t
  have hg' : ContDiffOn ℝ (N + 1 : ℕ) g (Ioo (0 : ℝ) 2) := by exact_mod_cast hg
  obtain ⟨-, hcont_N1⟩ := contDiffOn_succ_iteratedDeriv_props isOpen_Ioo N hg'
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y : ℝ ↦ ∑ u ∈ Finset.range (N + 1), maclaurinTerm f u y)
        (f x - iteratedDeriv (N + 1) g x * maclaurinKernel N x) x := by
    intro x hx
    have hx02 : x ∈ Ioo (0 : ℝ) 2 := hab hx
    exact maclaurin_partialSum_hasDerivAt f N hx02 (hg.contDiffAt (isOpen_Ioo.mem_nhds hx02))
  have hf_int : IntervalIntegrable f MeasureTheory.volume a b :=
    (hf.mono hab).intervalIntegrable
  have hrem_int : IntervalIntegrable
      (fun x : ℝ ↦ iteratedDeriv (N + 1) g x * maclaurinKernel N x)
      MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    have hx02 : x ∈ Ioo (0 : ℝ) 2 := hab hx
    exact ((hcont_N1.continuousAt (isOpen_Ioo.mem_nhds hx02)).mul
      (continuousAt_maclaurinKernel N hx02)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_int.sub hrem_int)
  rw [intervalIntegral.integral_sub hf_int hrem_int] at hftc
  linarith

/-- Finite `N`-step Maclaurin expansion normalized at the lower limit `1` for `x ∈ (0, 2)`. -/
theorem maclaurin_finite_expansion (f : ℝ → ℝ) (N : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2)
    (hf : ContinuousOn f (Ioo (0 : ℝ) 2))
    (hg : ContDiffOn ℝ (N + 1) (fun t : ℝ ↦ t * f t) (Ioo (0 : ℝ) 2)) :
    (∫ t in (1 : ℝ)..x, f t) =
      (∑ u ∈ Finset.range (N + 1), maclaurinTerm f u x) +
      ∫ t in (1 : ℝ)..x, iteratedDeriv (N + 1) (fun s : ℝ ↦ s * f s) t * maclaurinKernel N t := by
  have hab : uIcc (1 : ℝ) x ⊆ Ioo (0 : ℝ) 2 := by
    intro t ht
    rw [mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], by linarith⟩
  have h := maclaurin_finite_expansion_Icc f N hab hf hg
  have h1_zero : (∑ u ∈ Finset.range (N + 1), maclaurinTerm f u 1) = 0 := by
    simp [maclaurinTerm_def]
  rw [h1_zero, sub_zero] at h
  exact h

/-- Explicit `3`-step Maclaurin expansion (`N = 2`, Eq. 1.2.2). -/
theorem maclaurin_three_step_expansion (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2)
    (hf : ContinuousOn f (Ioo (0 : ℝ) 2))
    (hg : ContDiffOn ℝ 3 (fun t : ℝ ↦ t * f t) (Ioo (0 : ℝ) 2)) :
    (∫ t in (1 : ℝ)..x, f t) =
      (-(x * f x * maclaurinKernel 0 x) -
        iteratedDeriv 1 (fun s : ℝ ↦ s * f s) x * maclaurinKernel 1 x -
        iteratedDeriv 2 (fun s : ℝ ↦ s * f s) x * maclaurinKernel 2 x) +
      ∫ t in (1 : ℝ)..x, iteratedDeriv 3 (fun s : ℝ ↦ s * f s) t * maclaurinKernel 2 t := by
  have h := maclaurin_finite_expansion f 2 hx hf hg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [maclaurinTerm_def, iteratedDeriv_zero] at h
  linarith

/-- Main Maclaurin Integration Formula (Section 2, `main.tex:275-279`) under summability and
vanishing integral remainder. -/
theorem maclaurin_integration_of_tendsto_remainder (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2)
    (hf : ContinuousOn f (Ioo (0 : ℝ) 2))
    (hg : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ t * f t) (Ioo (0 : ℝ) 2))
    (hsumm : Summable fun u : ℕ ↦ maclaurinTerm f u x)
    (hrem : Tendsto
      (fun N : ℕ ↦
        ∫ t in (1 : ℝ)..x, iteratedDeriv (N + 1) (fun s : ℝ ↦ s * f s) t * maclaurinKernel N t)
      atTop (𝓝 0)) :
    HasSum (fun u : ℕ ↦ maclaurinTerm f u x) (∫ t in (1 : ℝ)..x, f t) ∧
      maclaurinSeries f x = ∫ t in (1 : ℝ)..x, f t := by
  have hpartial : Tendsto (fun N : ℕ ↦ ∑ u ∈ Finset.range (N + 1), maclaurinTerm f u x)
      atTop (𝓝 (∫ t in (1 : ℝ)..x, f t)) := by
    have hlim : Tendsto
        (fun N : ℕ ↦
          (∫ t in (1 : ℝ)..x, f t) -
            ∫ t in (1 : ℝ)..x,
              iteratedDeriv (N + 1) (fun s : ℝ ↦ s * f s) t * maclaurinKernel N t)
        atTop (𝓝 ((∫ t in (1 : ℝ)..x, f t) - 0)) :=
      tendsto_const_nhds.sub hrem
    rw [sub_zero] at hlim
    refine hlim.congr fun N ↦ ?_
    have hgN : ContDiffOn ℝ (N + 1) (fun t : ℝ ↦ t * f t) (Ioo (0 : ℝ) 2) :=
      hg.of_le le_top
    have hexp := maclaurin_finite_expansion f N hx hf hgN
    linarith
  have h0 : Tendsto (fun N : ℕ ↦ ∑ u ∈ Finset.range N, maclaurinTerm f u x)
      atTop (𝓝 (∫ t in (1 : ℝ)..x, f t)) :=
    (tendsto_add_atTop_iff_nat 1).mp hpartial
  have hs : HasSum (fun u : ℕ ↦ maclaurinTerm f u x) (∫ t in (1 : ℝ)..x, f t) :=
    hsumm.hasSum_iff_tendsto_nat.mpr h0
  exact ⟨hs, hs.tsum_eq⟩

/-- Inductive binomial series `HasSum (fun m ↦ ((n + m).choose m : ℝ) * q ^ m)
((1 - q)⁻¹ ^ (n + 1))` for `0 ≤ q < 1`. -/
private lemma hasSum_choose_pow (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun m : ℕ ↦ (((n + m).choose m : ℝ) * q ^ m)) ((1 - q)⁻¹ ^ (n + 1)) := by
  induction n with
  | zero =>
    simpa using hasSum_geometric_of_lt_one hq0 hq1
  | succ n ih =>
    have hgeom := hasSum_geometric_of_lt_one hq0 hq1
    have hnorm1 : Summable fun m : ℕ ↦ ‖(((n + m).choose m : ℝ) * q ^ m)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ih.summable
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnorm2 : Summable fun m : ℕ ↦ ‖q ^ m‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hgeom.summable
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 m)]
    have hcauchy :=
      hasSum_sum_range_mul_of_summable_norm' hnorm1 ih.summable hnorm2 hgeom.summable
    rw [ih.tsum_eq, hgeom.tsum_eq, ← pow_succ] at hcauchy
    refine hcauchy.congr_fun fun m ↦ ?_
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (((n + k).choose k : ℝ) * q ^ k) * q ^ (m - k) =
          (((n + k).choose k : ℝ)) * q ^ m := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    have hstick : ∀ m : ℕ,
        ∑ k ∈ Finset.range (m + 1), (n + k).choose k = (n + 1 + m).choose m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        have ha : n + 1 + m = m + n + 1 := by omega
        have hb : n + (m + 1) = m + n + 1 := by omega
        have hc : n + 1 + (m + 1) = m + n + 1 + 1 := by omega
        rw [ha, hb, hc, Nat.choose_succ_succ (m + n + 1) m, add_comm]
    exact_mod_cast (hstick m).symm

/-- Analytic sufficiency theorem for Maclaurin Integration (Section 2) up to agreement on `(0, 2)`:
if `x ∈ (0, 2)`, `f` is continuous on `(0, 2)`, and `g` agrees with `t ↦ t * f t` on `(0, 2)` and
admits a convergent power series on a ball centered at `x` of radius `R > |1 - x|`, then the
Maclaurin Integration series converges to `∫ t in 1..x, f t`. -/
theorem maclaurin_integration_of_hasFPowerSeriesOnBall_of_eqOn (f g : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 2) (hf : ContinuousOn f (Ioo (0 : ℝ) 2))
    (hgf : EqOn g (fun t : ℝ ↦ t * f t) (Ioo (0 : ℝ) 2))
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {R : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall g p x R)
    (hR : ENNReal.ofReal |1 - x| < R) :
    HasSum (fun u : ℕ ↦ maclaurinTerm f u x) (∫ t in (1 : ℝ)..x, f t) ∧
      maclaurinSeries f x = ∫ t in (1 : ℝ)..x, f t := by
  obtain ⟨r_nn, hr_lt_R, hr_gt⟩ : ∃ r_nn : NNReal, (r_nn : ℝ≥0∞) < R ∧ |1 - x| < (r_nn : ℝ) := by
    obtain ⟨w, hw1, hw2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR
    refine ⟨w, hw2, ?_⟩
    by_contra! hle
    have hle' : (w : ℝ≥0∞) ≤ ENNReal.ofReal |1 - x| := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hle
    exact not_lt_of_ge hle' hw1
  let r : ℝ := (r_nn : ℝ)
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg _) hr_gt
  have hr_lt_prad : (r_nn : ℝ≥0∞) < p.radius := hr_lt_R.trans_le hp.r_le
  let c : ℕ → ℝ := fun k ↦ p k (fun _ ↦ 1)
  have hp_eq_ofScalars : p = FormalMultilinearSeries.ofScalars ℝ c := by
    ext k
    simp [FormalMultilinearSeries.ofScalars, c]
  obtain ⟨C, -, hC_bound⟩ := p.norm_mul_pow_le_of_lt_radius hr_lt_prad
  have hC_nonneg : 0 ≤ C := le_trans (by positivity) (hC_bound 0)
  have hc_le : ∀ k : ℕ, |c k| ≤ C / r ^ k := by
    intro k
    have hk := hC_bound k
    have hck_norm : |c k| ≤ ‖p k‖ := by
      simp [c, Real.norm_eq_abs]
    dsimp [r]
    have hmul : |c k| * (r_nn : ℝ) ^ k ≤ C :=
      (mul_le_mul_of_nonneg_right hck_norm (pow_nonneg hr_pos.le k)).trans hk
    exact (le_div_iff₀ (pow_pos hr_pos k)).mpr hmul
  have hp0 : HasFPowerSeriesOnBall (fun y : ℝ ↦ g (x + y))
      (FormalMultilinearSeries.ofScalars ℝ c) 0 R := by
    rw [← hp_eq_ofScalars]
    refine ⟨hp.r_le, hp.r_pos, fun {y} hy ↦ ?_⟩
    have hy' : y ∈ Metric.eball (0 : ℝ) R := hy
    simpa using hp.hasSum hy'
  have hab : uIcc (1 : ℝ) x ⊆ Ioo (0 : ℝ) 2 := by
    intro t ht
    rw [mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], by linarith⟩
  have ht_ball : ∀ t ∈ uIcc (1 : ℝ) x, ‖t - x‖ₑ < R := by
    intro t ht
    have hdist : |t - x| ≤ |1 - x| := by
      rw [mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    have he : ‖t - x‖ₑ ≤ ENNReal.ofReal |1 - x| := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hdist
    exact lt_of_le_of_lt he hR
  let K0 : ℝ := C * r / ((r - |1 - x|) * (1 - |1 - x|))
  have hK0_nonneg : 0 ≤ K0 := by
    have : 0 < r - |1 - x| := sub_pos.mpr hr_gt
    have : 0 < 1 - |1 - x| := sub_pos.mpr (abs_one_sub_lt_one hx)
    dsimp [K0]
    positivity
  have hpointwise : ∀ (N : ℕ), ∀ t ∈ uIcc (1 : ℝ) x,
      |iteratedDeriv (N + 1) g t * maclaurinKernel N t| ≤ K0 * (|1 - x| / r) ^ (N + 1) := by
    intro N t ht
    have ht02 : t ∈ Ioo (0 : ℝ) 2 := hab ht
    have htx_le : |t - x| ≤ |1 - x| := by
      rw [mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    have hsum_dist : |t - x| + |1 - t| = |1 - x| := by
      rw [mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
    have hderiv_eq : iteratedDeriv (N + 1) g t =
        ∑' k : ℕ, (k.descFactorial (N + 1) : ℝ) * c k * (t - x) ^ (k - (N + 1)) := by
      have hshift : iteratedDeriv (N + 1) (fun y : ℝ ↦ g (x + y)) (t - x) =
          iteratedDeriv (N + 1) g t := by
        have hcomp := congr_fun (iteratedDeriv_comp_const_add (N + 1) g x) (t - x)
        simpa [add_sub_cancel] using hcomp
      rw [← hshift]
      exact hp0.iteratedDeriv_eq_tsum_descFactorial_mul_pow (ht_ball t ht) (N + 1)
    let q : ℝ := |t - x| / r
    have hq0 : 0 ≤ q := div_nonneg (abs_nonneg _) hr_pos.le
    have hq1 : q < 1 := (div_lt_one hr_pos).mpr (lt_of_le_of_lt htx_le hr_gt)
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
    let M_maj : ℕ → ℝ := fun m : ℕ ↦
      (C * (((N + 1)! : ℝ) / r ^ (N + 1))) * ((((N + 1 + m).choose m : ℝ)) * q ^ m)
    have hmaj_sum : HasSum M_maj
        ((C * (((N + 1)! : ℝ) / r ^ (N + 1))) * ((1 - q)⁻¹ ^ (N + 2))) :=
      (hasSum_choose_pow (N + 1) hq0 hq1).mul_left _
    have hderiv_le : |iteratedDeriv (N + 1) g t| ≤
        (C * (((N + 1)! : ℝ) / r ^ (N + 1))) * ((1 - q)⁻¹ ^ (N + 2)) := by
      rw [hderiv_eq]
      have hshift_sum :
          (∑' k : ℕ, (k.descFactorial (N + 1) : ℝ) * c k * (t - x) ^ (k - (N + 1))) =
            ∑' m : ℕ, (((N + 1 + m).descFactorial (N + 1) : ℝ) * c (N + 1 + m) * (t - x) ^ m) := by
        have hinj := (add_left_injective (N + 1)).tsum_eq
          (f := fun k : ℕ ↦ (k.descFactorial (N + 1) : ℝ) * c k * (t - x) ^ (k - (N + 1)))
          (fun k hk ↦ by
            have hge : N + 1 ≤ k := by
              by_contra hlt
              push Not at hlt
              exact hk (by simp; omega)
            rw [Set.mem_range]
            exact ⟨k - (N + 1), by omega⟩)
        simp only [Nat.add_sub_cancel] at hinj
        have hcomm :
            (∑' c_1 : ℕ, ((c_1 + (N + 1)).descFactorial (N + 1) : ℝ) *
              c (c_1 + (N + 1)) * (t - x) ^ c_1) =
            ∑' m : ℕ, (((N + 1 + m).descFactorial (N + 1) : ℝ) *
              c (N + 1 + m) * (t - x) ^ m) := by
          refine tsum_congr fun m ↦ ?_
          rw [Nat.add_comm m (N + 1)]
        exact hinj.symm.trans hcomm
      rw [hshift_sum]
      have hterm_norm : ∀ m : ℕ,
          ‖(((N + 1 + m).descFactorial (N + 1) : ℝ) * c (N + 1 + m) * (t - x) ^ m)‖ ≤
            M_maj m := by
        intro m
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
        have hdesc : ((N + 1 + m).descFactorial (N + 1) : ℝ) =
            ((N + 1)! : ℝ) * ((N + 1 + m).choose m : ℝ) := by
          have h1 : (N + 1 + m).descFactorial (N + 1) =
              (N + 1)! * (N + 1 + m).choose (N + 1) :=
            Nat.descFactorial_eq_factorial_mul_choose (N + 1 + m) (N + 1)
          rw [h1, Nat.choose_symm_add, Nat.cast_mul]
        calc
          ((N + 1 + m).descFactorial (N + 1) : ℝ) * |c (N + 1 + m)| * |t - x| ^ m ≤
              ((N + 1 + m).descFactorial (N + 1) : ℝ) * (C / r ^ (N + 1 + m)) * |t - x| ^ m := by
            gcongr
            exact hc_le (N + 1 + m)
          _ = M_maj m := by
            rw [hdesc]
            dsimp [M_maj, q]
            rw [pow_add, div_pow]
            have hr1 : r ^ (N + 1) ≠ 0 := pow_ne_zero _ hr_pos.ne'
            have hrm : r ^ m ≠ 0 := pow_ne_zero _ hr_pos.ne'
            field_simp [hr1, hrm]
      have hsumm_lhs : Summable fun m : ℕ ↦
          ‖(((N + 1 + m).descFactorial (N + 1) : ℝ) * c (N + 1 + m) * (t - x) ^ m)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm hmaj_sum.summable
      refine (norm_tsum_le_tsum_norm hsumm_lhs).trans ?_
      rw [← hmaj_sum.tsum_eq]
      exact Summable.tsum_le_tsum hterm_norm hsumm_lhs hmaj_sum.summable
    have hkern_le := abs_maclaurinKernel_le N ht02
    have h1x_lt1 : 0 < 1 - |1 - x| := sub_pos.mpr (abs_one_sub_lt_one hx)
    have h1t_ge : 1 - |1 - x| ≤ 1 - |1 - t| := by linarith [abs_nonneg (t - x)]
    have hkern_le' : |maclaurinKernel N t| ≤
        |1 - t| ^ (N + 1) / (((N + 1)! : ℝ) * (1 - |1 - x|)) := by
      refine hkern_le.trans ?_
      exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) (by positivity)
        (mul_le_mul_of_nonneg_left h1t_ge (by positivity))
    have hfac_ne : (((N + 1)! : ℝ)) ≠ 0 := by positivity
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sub_pos : 0 < r - |1 - x| := sub_pos.mpr hr_gt
    have h1q_ge : (r - |1 - x|) / r ≤ 1 - q := by
      dsimp [q]
      rw [div_le_iff₀ hr_pos, sub_mul, div_mul_cancel₀ _ hr_ne]
      linarith
    have hratio : |1 - t| / (r * (1 - q)) ≤ |1 - x| / r := by
      have hden_pos : 0 < r * (1 - q) := mul_pos hr_pos h1q_pos
      rw [div_le_div_iff₀ hden_pos hr_pos]
      have hden_eq : r * (1 - q) = r - |t - x| := by
        dsimp [q]
        field_simp [hr_ne]
      rw [hden_eq, ← hsum_dist]
      nlinarith [abs_nonneg (t - x), abs_nonneg (1 - t), hr_gt]
    calc
      |iteratedDeriv (N + 1) g t * maclaurinKernel N t| =
          |iteratedDeriv (N + 1) g t| * |maclaurinKernel N t| := abs_mul _ _
      _ ≤ ((C * (((N + 1)! : ℝ) / r ^ (N + 1))) * ((1 - q)⁻¹ ^ (N + 2))) *
            (|1 - t| ^ (N + 1) / (((N + 1)! : ℝ) * (1 - |1 - x|))) :=
          mul_le_mul hderiv_le hkern_le' (abs_nonneg _) (by positivity)
      _ = (C / ((1 - q) * (1 - |1 - x|))) * (|1 - t| / (r * (1 - q))) ^ (N + 1) := by
          have h1x_ne : 1 - |1 - x| ≠ 0 := h1x_lt1.ne'
          have h1q_ne : 1 - q ≠ 0 := h1q_pos.ne'
          rw [pow_succ', inv_pow, div_pow, mul_pow]
          field_simp [hfac_ne, hr_ne, h1q_ne, h1x_ne]
          rw [pow_succ', pow_succ']
          ring
      _ ≤ K0 * (|1 - x| / r) ^ (N + 1) := by
          refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hratio (N + 1))
            (by positivity) hK0_nonneg
          dsimp [K0]
          have h1q_inv : (1 - q)⁻¹ ≤ r / (r - |1 - x|) := by
            simpa [one_div] using one_div_le_one_div_of_le (div_pos hr_sub_pos hr_pos) h1q_ge
          calc
            C / ((1 - q) * (1 - |1 - x|)) = (C / (1 - |1 - x|)) * (1 - q)⁻¹ := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
              ring
            _ ≤ (C / (1 - |1 - x|)) * (r / (r - |1 - x|)) :=
                mul_le_mul_of_nonneg_left h1q_inv (div_nonneg hC_nonneg h1x_lt1.le)
            _ = C * r / ((r - |1 - x|) * (1 - |1 - x|)) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
              ring
  have hrem_tendsto : Tendsto
      (fun N : ℕ ↦
        ∫ t in (1 : ℝ)..x, iteratedDeriv (N + 1) g t * maclaurinKernel N t)
      atTop (𝓝 0) := by
    have hdom_lim : Tendsto (fun N : ℕ ↦ (K0 * |x - 1|) * (|1 - x| / r) ^ (N + 1))
        atTop (𝓝 0) := by
      have hpow0 : Tendsto (fun N : ℕ ↦ (|1 - x| / r) ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (abs_nonneg _) hr_pos.le)
          ((div_lt_one hr_pos).mpr hr_gt)).comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.mul hpow0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_lim
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := K0 * (|1 - x| / r) ^ (N + 1)) (fun t ht ↦ by
        rw [Real.norm_eq_abs]
        exact hpointwise N t (uIoc_subset_uIcc ht))
    exact hint_le.trans (le_of_eq (by ring))
  have hpartial : Tendsto (fun N : ℕ ↦ ∑ u ∈ Finset.range (N + 1), maclaurinTerm f u x)
      atTop (𝓝 (∫ t in (1 : ℝ)..x, f t)) := by
    have hlim : Tendsto
        (fun N : ℕ ↦
          (∫ t in (1 : ℝ)..x, f t) -
            ∫ t in (1 : ℝ)..x, iteratedDeriv (N + 1) g t * maclaurinKernel N t)
        atTop (𝓝 ((∫ t in (1 : ℝ)..x, f t) - 0)) :=
      tendsto_const_nhds.sub hrem_tendsto
    rw [sub_zero] at hlim
    refine hlim.congr fun N ↦ ?_
    have hderiv : ∀ t ∈ uIcc (1 : ℝ) x,
        HasDerivAt (fun y : ℝ ↦ ∑ u ∈ Finset.range (N + 1), maclaurinTerm f u y)
          (f t - iteratedDeriv (N + 1) g t * maclaurinKernel N t) t := by
      intro t ht
      have ht02 : t ∈ Ioo (0 : ℝ) 2 := hab ht
      have hcd : ContDiffAt ℝ ⊤ g t :=
        (hp.analyticOnNhd.mono (fun z hz ↦ hz) t (by
          rw [Metric.mem_eball, eDist_eq_eNorm_sub]
          exact ht_ball t ht)).contDiffAt
      have hcd_f : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ s * f s) t :=
        hcd.congr_of_eventuallyEq (hgf.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht02)).symm
      rw [hgf.iteratedDeriv_of_isOpen isOpen_Ioo (N + 1) ht02]
      exact maclaurin_partialSum_hasDerivAt f N ht02 (hcd_f.of_le le_top)
    have hf_int : IntervalIntegrable f MeasureTheory.volume 1 x :=
      (hf.mono hab).intervalIntegrable
    have hrem_int : IntervalIntegrable
        (fun t : ℝ ↦ iteratedDeriv (N + 1) g t * maclaurinKernel N t)
        MeasureTheory.volume 1 x := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      have ht02 : t ∈ Ioo (0 : ℝ) 2 := hab ht
      have hcd : ContDiffAt ℝ (N + 1 : ℕ) g t :=
        ((hp.analyticOnNhd.mono (fun z hz ↦ hz) t (by
          rw [Metric.mem_eball, eDist_eq_eNorm_sub]
          exact ht_ball t ht)).contDiffAt).of_le le_top
      obtain ⟨-, hcont_N1⟩ := contDiffAt_succ_iteratedDeriv_props N hcd
      exact (hcont_N1.mul (continuousAt_maclaurinKernel N ht02)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_int.sub hrem_int)
    rw [intervalIntegral.integral_sub hf_int hrem_int] at hftc
    have h1_zero : (∑ u ∈ Finset.range (N + 1), maclaurinTerm f u 1) = 0 := by
      simp [maclaurinTerm_def]
    rw [h1_zero, sub_zero] at hftc
    linarith
  have h0 : Tendsto (fun N : ℕ ↦ ∑ u ∈ Finset.range N, maclaurinTerm f u x)
      atTop (𝓝 (∫ t in (1 : ℝ)..x, f t)) :=
    (tendsto_add_atTop_iff_nat 1).mp hpartial
  have hsumm_norm : Summable fun u : ℕ ↦ ‖maclaurinTerm f u x‖ := by
    have hgeom_dom : Summable fun u : ℕ ↦
        (C / (1 - |1 - x|)) * (|1 - x| / r) ^ u :=
      (summable_geometric_of_lt_one (div_nonneg (abs_nonneg _) hr_pos.le)
        ((div_lt_one hr_pos).mpr hr_gt)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun u ↦ ?_) hgeom_dom
    rw [Real.norm_eq_abs, maclaurinTerm_def, abs_neg, abs_mul,
      ← hgf.iteratedDeriv_of_isOpen isOpen_Ioo u hx]
    have hderiv_u : iteratedDeriv u g x = (u ! : ℝ) * c u := by
      have h0 := hp0.iteratedDeriv_eq_tsum_descFactorial_mul_pow
        (by simpa using hp.r_pos : ‖(0 : ℝ)‖ₑ < R) u
      have hshift : iteratedDeriv u (fun y : ℝ ↦ g (x + y)) 0 = iteratedDeriv u g x := by
        have hcomp := congr_fun (iteratedDeriv_comp_const_add u g x) 0
        simpa using hcomp
      rw [← hshift, h0]
      have htsum :
          (∑' k : ℕ, (k.descFactorial u : ℝ) * c k * (0 : ℝ) ^ (k - u)) =
            (u.descFactorial u : ℝ) * c u * (0 : ℝ) ^ (u - u) := by
        refine tsum_eq_single u fun k hk ↦ ?_
        rcases lt_trichotomy k u with hlt | rfl | hgt
        · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
        · exact (hk rfl).elim
        · have hsub : k - u ≠ 0 := by omega
          simp [zero_pow hsub]
      rw [htsum, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    have hdu_le : |iteratedDeriv u g x| ≤ (u ! : ℝ) * (C / r ^ u) := by
      rw [hderiv_u, abs_mul, abs_of_pos (by positivity : 0 < (u ! : ℝ))]
      exact mul_le_mul_of_nonneg_left (hc_le u) (by positivity)
    have hku_le := abs_maclaurinKernel_le u hx
    have h1x_lt1 : 0 < 1 - |1 - x| := sub_pos.mpr (abs_one_sub_lt_one hx)
    calc
      |iteratedDeriv u g x| * |maclaurinKernel u x| ≤
          ((u ! : ℝ) * (C / r ^ u)) *
            (|1 - x| ^ (u + 1) / (((u + 1)! : ℝ) * (1 - |1 - x|))) :=
        mul_le_mul hdu_le hku_le (abs_nonneg _) (by positivity)
      _ ≤ ((u ! : ℝ) * (C / r ^ u)) *
            (|1 - x| ^ u / ((u ! : ℝ) * (1 - |1 - x|))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hnum : |1 - x| ^ (u + 1) ≤ |1 - x| ^ u := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) u) (abs_one_sub_lt_one hx).le
        have hden : ((u ! : ℝ) * (1 - |1 - x|)) ≤ (((u + 1)! : ℝ) * (1 - |1 - x|)) := by
          refine mul_le_mul_of_nonneg_right ?_ h1x_lt1.le
          exact_mod_cast Nat.factorial_le (Nat.le_succ u)
        exact div_le_div₀ (pow_nonneg (abs_nonneg _) u) hnum (by positivity) hden
      _ = (C / (1 - |1 - x|)) * (|1 - x| / r) ^ u := by
        have hfu : ((u ! : ℝ)) ≠ 0 := by positivity
        have hru : r ^ u ≠ 0 := pow_ne_zero _ hr_pos.ne'
        have h1x_ne : 1 - |1 - x| ≠ 0 := h1x_lt1.ne'
        rw [div_pow]
        field_simp [hfu, hru, h1x_ne]
  have hs : HasSum (fun u : ℕ ↦ maclaurinTerm f u x) (∫ t in (1 : ℝ)..x, f t) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hsumm_norm).mpr h0
  exact ⟨hs, hs.tsum_eq⟩

/-- Analytic sufficiency theorem for Maclaurin Integration (Section 2): if `x ∈ (0, 2)`,
`f` is continuous on `(0, 2)`, and `t ↦ t * f t` admits a convergent power series on a ball
centered at `x` of radius `R > |1 - x|`, then the Maclaurin Integration series converges to
`∫ t in 1..x, f t`. -/
theorem maclaurin_integration_of_hasFPowerSeriesOnBall (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 2) (hf : ContinuousOn f (Ioo (0 : ℝ) 2))
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {R : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall (fun t : ℝ ↦ t * f t) p x R)
    (hR : ENNReal.ofReal |1 - x| < R) :
    HasSum (fun u : ℕ ↦ maclaurinTerm f u x) (∫ t in (1 : ℝ)..x, f t) ∧
      maclaurinSeries f x = ∫ t in (1 : ℝ)..x, f t :=
  maclaurin_integration_of_hasFPowerSeriesOnBall_of_eqOn f (fun t : ℝ ↦ t * f t) hx hf
    (fun _ _ ↦ rfl) hp hR

/-- Real restriction of a complex formal multilinear series on `ℂ`. -/
private noncomputable def realPartSeries (P : FormalMultilinearSeries ℂ ℂ ℂ) :
    FormalMultilinearSeries ℝ ℝ ℝ :=
  fun k ↦
    { toFun := fun v ↦ (P k (fun i ↦ (v i : ℂ))).re
      map_update_add' := fun m i a b ↦ by
        have : (fun j ↦ ((Function.update m i (a + b) j : ℝ) : ℂ)) =
            Function.update (fun j ↦ (m j : ℂ)) i ((a : ℂ) + (b : ℂ)) := by
          funext j
          by_cases hj : j = i <;> simp [hj]
        rw [this, (P k).map_update_add, Complex.add_re]
        congr 2 <;> (congr 1; funext j; by_cases hj : j = i <;> simp [hj])
      map_update_smul' := fun m i c a ↦ by
        have : (fun j ↦ ((Function.update m i (c • a) j : ℝ) : ℂ)) =
            Function.update (fun j ↦ (m j : ℂ)) i ((c : ℂ) • (a : ℂ)) := by
          funext j
          by_cases hj : j = i <;> simp [hj]
        rw [this, (P k).map_update_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        refine congrArg (fun z : ℂ ↦ c * z.re) (congrArg (P k) ?_)
        funext j
        by_cases hj : j = i <;> simp [hj]
      cont := by
        have h1 : Continuous fun v : Fin k → ℝ ↦ (fun i ↦ (v i : ℂ)) :=
          continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
        exact Complex.continuous_re.comp ((P k).cont.comp h1) }

/-- Entire-function specialization of Maclaurin Integration (Section 2): if `t ↦ t * f t`
is the restriction to `ℝ` of an entire function `G : ℂ → ℂ`, then the Maclaurin Integration
series converges to `∫ t in 1..x, f t` for every `x ∈ (0, 2)`. -/
theorem maclaurin_integration_of_entire (f : ℝ → ℝ) (G : ℂ → ℂ)
    (hG : Differentiable ℂ G) (hGf : ∀ t : ℝ, G t = ((t * f t : ℝ) : ℂ))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) (hf : ContinuousOn f (Ioo (0 : ℝ) 2)) :
    HasSum (fun u : ℕ ↦ maclaurinTerm f u x) (∫ t in (1 : ℝ)..x, f t) ∧
      maclaurinSeries f x = ∫ t in (1 : ℝ)..x, f t := by
  let Q : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries G (x : ℂ) (1 : NNReal)
  have hpC : HasFPowerSeriesOnBall G Q (x : ℂ) ∞ :=
    hG.hasFPowerSeriesOnBall (x : ℂ) (zero_lt_one : (0 : NNReal) < 1)
  have hrad : ∞ ≤ (realPartSeries Q).radius := by
    refine le_of_eq (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_).symm
    have hr_lt : (r : ℝ≥0∞) < Q.radius := lt_of_lt_of_le ENNReal.coe_lt_top hpC.r_le
    obtain ⟨C, -, hC⟩ := Q.norm_mul_pow_le_of_lt_radius hr_lt
    refine (realPartSeries Q).le_radius_of_bound C fun k ↦ ?_
    have hnorm_le : ‖realPartSeries Q k‖ ≤ ‖Q k‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (Q k)) fun v ↦ ?_
      change |(Q k (fun i ↦ (v i : ℂ))).re| ≤ ‖Q k‖ * ∏ i : Fin k, ‖v i‖
      calc
        |(Q k (fun i ↦ (v i : ℂ))).re| ≤ ‖Q k (fun i ↦ (v i : ℂ))‖ := Complex.abs_re_le_norm _
        _ ≤ ‖Q k‖ * ∏ i : Fin k, ‖(v i : ℂ)‖ := (Q k).le_opNorm _
        _ = ‖Q k‖ * ∏ i : Fin k, ‖v i‖ := by simp
    exact (mul_le_mul_of_nonneg_right hnorm_le (pow_nonneg r.coe_nonneg k)).trans (hC k)
  have hpR : HasFPowerSeriesOnBall (fun t : ℝ ↦ t * f t) (realPartSeries Q) x ∞ := by
    refine ⟨hrad, ENNReal.coe_lt_top, fun {y} _ ↦ ?_⟩
    have hyC : (y : ℂ) ∈ Metric.eball (0 : ℂ) ∞ := by simp
    have hsC := Complex.reCLM.hasSum (hpC.hasSum hyC)
    change HasSum (fun b ↦ Complex.reCLM ((Q b) fun x ↦ ↑y))
      ((G ((x : ℂ) + (y : ℂ))).re) at hsC
    have hval : (G ((x : ℂ) + (y : ℂ))).re = (x + y) * f (x + y) := by
      rw [← Complex.ofReal_add, hGf (x + y), Complex.ofReal_re]
    rw [hval] at hsC
    refine hsC.congr_fun fun k ↦ ?_
    rfl
  exact maclaurin_integration_of_hasFPowerSeriesOnBall f hx hf hpR (ENNReal.ofReal_lt_top)

/-- Antiderivative property (Section 2, `main.tex:275-279`): if `maclaurinSeries f` agrees with
`y ↦ ∫ t in 1..y, f t` on `(0, 2)` and `f` is continuous on `(0, 2)`, then for any constant `C`,
`d/dx (maclaurinSeries f x + C) = f x` on `(0, 2)`. -/
theorem hasDerivAt_maclaurinSeries_add_const (f : ℝ → ℝ) (C : ℝ)
    (hf : ContinuousOn f (Ioo (0 : ℝ) 2))
    (hseries : ∀ y ∈ Ioo (0 : ℝ) 2, maclaurinSeries f y = ∫ t in (1 : ℝ)..y, f t)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt (fun y : ℝ ↦ maclaurinSeries f y + C) (f x) x := by
  have hint_deriv : HasDerivAt (fun y : ℝ ↦ (∫ t in (1 : ℝ)..y, f t) + C) (f x) x := by
    have hu : uIcc (1 : ℝ) x ⊆ Ioo (0 : ℝ) 2 := by
      intro t ht
      rw [mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith, by linarith [hx.2]⟩
      · exact ⟨by linarith [hx.1], by linarith⟩
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hf.mono hu).intervalIntegrable
      (hf.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf.continuousAt (isOpen_Ioo.mem_nhds hx))
    exact hftc.add_const C
  refine hint_deriv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  rw [hseries y hy]

/-- Smooth counterexample function `f(x) = (x * (x + 1 / 4))⁻¹` on `(0, 2)`. -/
@[expose] noncomputable def counterexampleIntegrand (x : ℝ) : ℝ :=
  (x * (x + 1 / 4))⁻¹

lemma counterexampleIntegrand_def (x : ℝ) :
    counterexampleIntegrand x = (x * (x + 1 / 4))⁻¹ :=
  rfl

/-- Iterated derivative formula `iteratedDeriv u (fun t ↦ (t + 1 / 4)⁻¹) y =
(-1)^u * u ! * ((y + 1 / 4) ^ (u + 1))⁻¹` for `y + 1 / 4 ≠ 0`. -/
private lemma iteratedDeriv_inv_add_quarter (u : ℕ) {y : ℝ} (hy : y + 1 / 4 ≠ 0) :
    iteratedDeriv u (fun t : ℝ ↦ (t + 1 / 4)⁻¹) y =
      (-1 : ℝ) ^ u * (u ! : ℝ) * ((y + 1 / 4) ^ (u + 1))⁻¹ := by
  induction u generalizing y with
  | zero => simp
  | succ u ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv u (fun t : ℝ ↦ (t + 1 / 4)⁻¹) =ᶠ[𝓝 y]
        fun z : ℝ ↦ (-1 : ℝ) ^ u * (u ! : ℝ) * ((z + 1 / 4) ^ (u + 1))⁻¹ := by
      have hne : ∀ᶠ z : ℝ in 𝓝 y, z + 1 / 4 ≠ 0 :=
        ContinuousAt.eventually_ne (by fun_prop) hy
      filter_upwards [hne] with z hz
      exact ih hz
    rw [hfn.deriv_eq]
    have h1 : HasDerivAt (fun z : ℝ ↦ z + 1 / 4) 1 y := by
      simpa using (hasDerivAt_id y).add_const (1 / 4 : ℝ)
    have h2 : HasDerivAt (fun z : ℝ ↦ (z + 1 / 4) ^ (u + 1))
        (((u + 1 : ℕ) : ℝ) * (y + 1 / 4) ^ u * 1) y := by
      convert h1.pow (u + 1) using 1
      simp
    have hpow_ne : (y + 1 / 4) ^ (u + 1) ≠ 0 := pow_ne_zero _ hy
    have h3 : HasDerivAt (fun z : ℝ ↦ (-1 : ℝ) ^ u * (u ! : ℝ) * ((z + 1 / 4) ^ (u + 1))⁻¹)
        ((-1 : ℝ) ^ u * (u ! : ℝ) *
          (-(((u + 1 : ℕ) : ℝ) * (y + 1 / 4) ^ u * 1) / ((y + 1 / 4) ^ (u + 1)) ^ 2)) y :=
      (h2.inv hpow_ne).const_mul ((-1 : ℝ) ^ u * (u ! : ℝ))
    rw [h3.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ]
    have hpowu_ne : (y + 1 / 4) ^ u ≠ 0 := pow_ne_zero _ hy
    calc
      (-1 : ℝ) ^ u * (u ! : ℝ) *
          (-(((u + 1 : ℕ) : ℝ) * (y + 1 / 4) ^ u * 1) / ((y + 1 / 4) ^ (u + 1)) ^ 2) =
        (-1 : ℝ) ^ u * (-1) * (((u + 1 : ℕ) : ℝ) * (u ! : ℝ)) *
          ((y + 1 / 4) ^ u / ((y + 1 / 4) ^ (u + 1)) ^ 2) := by ring
      _ = (-1 : ℝ) ^ u * (-1) * (((u + 1 : ℕ) : ℝ) * (u ! : ℝ)) *
          ((y + 1 / 4) ^ (u + 1) * (y + 1 / 4))⁻¹ := by
        congr 1
        have hsq : ((y + 1 / 4) ^ (u + 1)) ^ 2 =
            ((y + 1 / 4) ^ u * (y + 1 / 4)) * ((y + 1 / 4) ^ u * (y + 1 / 4)) := by
          rw [pow_two, pow_succ]
        rw [hsq, pow_succ]
        field_simp [hy, hpowu_ne]

/-- Counterexample showing that the conditions of Subsection 2.1 (`f` continuous and `x * f(x)`
smooth on `(0, 2)`) are insufficient for convergence of the Maclaurin series: for
`f(x) = (x * (x + 1 / 4))⁻¹`, all conditions hold on `(0, 2)`, yet at `x = 1 / 4 ∈ (0, 2)`
the terms satisfy `|maclaurinTerm f u (1 / 4)| ≥ (3 / 2) ^ (u + 1) / (u + 1)`, so the series
is not summable. -/
theorem counterexample_smooth_divergent :
    ContinuousOn counterexampleIntegrand (Ioo (0 : ℝ) 2) ∧
      ContDiffOn ℝ ⊤ (fun t : ℝ ↦ t * counterexampleIntegrand t) (Ioo (0 : ℝ) 2) ∧
      (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 2 ∧
      (∀ u : ℕ, (3 / 2 : ℝ) ^ (u + 1) / ((u + 1 : ℕ) : ℝ) ≤
        |maclaurinTerm counterexampleIntegrand u (1 / 4)|) ∧
      ¬ Summable (fun u : ℕ ↦ maclaurinTerm counterexampleIntegrand u (1 / 4)) := by
  have hx : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hcont : ContinuousOn counterexampleIntegrand (Ioo (0 : ℝ) 2) := by
    intro t ht
    have ht_ne : t * (t + 1 / 4) ≠ 0 := mul_ne_zero ht.1.ne' (by linarith [ht.1])
    have : ContinuousAt (fun s : ℝ ↦ (s * (s + 1 / 4))⁻¹) t := by
      fun_prop (disch := assumption)
    exact this.continuousWithinAt
  have hcongr_g : EqOn (fun t : ℝ ↦ t * counterexampleIntegrand t)
      (fun t : ℝ ↦ (t + 1 / 4)⁻¹) (Ioo (0 : ℝ) 2) := by
    intro t ht
    dsimp [counterexampleIntegrand]
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht4 : t + 1 / 4 ≠ 0 := by linarith [ht.1]
    field_simp [ht0, ht4]
  have hsmooth : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ t * counterexampleIntegrand t) (Ioo (0 : ℝ) 2) := by
    refine ContDiffOn.congr (fun t ht ↦ ?_) hcongr_g
    have ht4 : t + 1 / 4 ≠ 0 := by linarith [ht.1]
    have hcd : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ (s + 1 / 4)⁻¹) t := by
      fun_prop (disch := assumption)
    exact hcd.contDiffWithinAt
  have hprod_id : ∀ m : ℕ, (∏ v ∈ Finset.Icc 1 (m + 1), v) = (m + 1)! := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ (m + 1)]
      ring
  have hterm_ge : ∀ u : ℕ, (3 / 2 : ℝ) ^ (u + 1) / ((u + 1 : ℕ) : ℝ) ≤
      |maclaurinTerm counterexampleIntegrand u (1 / 4)| := by
    intro u
    have hev : (fun t : ℝ ↦ t * counterexampleIntegrand t) =ᶠ[𝓝 (1 / 4 : ℝ)]
        (fun t : ℝ ↦ (t + 1 / 4)⁻¹) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hcongr_g
    have hder : iteratedDeriv u (fun t : ℝ ↦ t * counterexampleIntegrand t) (1 / 4) =
        (-1 : ℝ) ^ u * (u ! : ℝ) * 2 ^ (u + 1) := by
      rw [hev.iteratedDeriv_eq u, iteratedDeriv_inv_add_quarter u (by norm_num)]
      have hhalf : ((1 / 4 + 1 / 4 : ℝ) ^ (u + 1))⁻¹ = (2 : ℝ) ^ (u + 1) := by
        rw [show (1 / 4 + 1 / 4 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_inv]
      rw [hhalf]
    have hkern_ge : (3 / 4 : ℝ) ^ (u + 1) / (((u + 1)! : ℝ)) ≤ maclaurinKernel u (1 / 4) := by
      have h0 := (summable_maclaurinKernelTerm u hx).le_tsum 0 (fun n _ ↦ by
        have hpos_prod : 0 < ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ) := by
          exact_mod_cast risingProd_pos n u
        positivity)
      refine le_trans (le_of_eq ?_) h0
      have hprod0 : (∏ v ∈ Finset.Icc 1 (u + 1), ((0 + v : ℕ) : ℝ)) = (((u + 1)! : ℝ)) := by
        have hnat : (∏ v ∈ Finset.Icc 1 (u + 1), (0 + v)) = (u + 1)! := by
          simp only [zero_add]
          exact hprod_id u
        exact_mod_cast hnat
      rw [zero_add, hprod0]
      norm_num
    have hkern_nonneg : 0 ≤ maclaurinKernel u (1 / 4) :=
      le_trans (by positivity) hkern_ge
    rw [maclaurinTerm_def, abs_neg, abs_mul, hder, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_pos (by positivity : 0 < (u ! : ℝ)),
      abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (u + 1)), abs_of_nonneg hkern_nonneg]
    calc
      (3 / 2 : ℝ) ^ (u + 1) / ((u + 1 : ℕ) : ℝ) =
          ((u ! : ℝ) * 2 ^ (u + 1)) * ((3 / 4 : ℝ) ^ (u + 1) / (((u + 1)! : ℝ))) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hu1 : ((u + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfac : ((u ! : ℝ)) ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ (u + 1) ≠ 0 := by positivity
        rw [show (3 / 2 : ℝ) = (3 / 4 : ℝ) * 2 by norm_num, mul_pow]
        field_simp [hu1, hfac, h2]
      _ ≤ ((u ! : ℝ) * 2 ^ (u + 1)) * maclaurinKernel u (1 / 4) :=
          mul_le_mul_of_nonneg_left hkern_ge (by positivity)
  have hnot_summable :
      ¬ Summable (fun u : ℕ ↦ maclaurinTerm counterexampleIntegrand u (1 / 4)) := by
    intro hsumm
    have hlim0 := hsumm.tendsto_atTop_zero
    have hge1 : ∀ u : ℕ, 8 ≤ u → (1 : ℝ) ≤ |maclaurinTerm counterexampleIntegrand u (1 / 4)| := by
      intro u hu
      have hbern : (((u + 1).choose 2 : ℝ)) * (1 / 2 : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ (u + 1) := by
        have hsum_le := Finset.single_le_sum
          (f := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 : ℝ) ^ (u + 1 - k) * ((u + 1).choose k : ℝ))
          (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 2 < u + 1 + 1))
        rw [← add_pow, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hsum_le
        simpa [one_pow, mul_one, mul_comm] using hsum_le
      have hchoose2 : ((u + 1).choose 2 : ℝ) = ((u + 1 : ℕ) : ℝ) * (u : ℝ) / 2 := by
        have hnat : 2 * (u + 1).choose 2 = (u + 1) * u := by
          rw [Nat.choose_two_right, Nat.add_sub_cancel]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (u + 1)).two_dvd
        have hcast : (2 : ℝ) * ((u + 1).choose 2 : ℝ) = ((u + 1 : ℕ) : ℝ) * (u : ℝ) := by
          exact_mod_cast hnat
        linarith
      rw [hchoose2] at hbern
      have hu_ge8 : (8 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
      calc
        (1 : ℝ) ≤ (u : ℝ) / 8 := by linarith
        _ = (((u + 1 : ℕ) : ℝ) * (u : ℝ) / 2 * (1 / 2 : ℝ) ^ 2) / ((u + 1 : ℕ) : ℝ) := by
          field_simp [hu1_pos.ne']
          ring
        _ ≤ (3 / 2 : ℝ) ^ (u + 1) / ((u + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hbern hu1_pos.le
        _ ≤ |maclaurinTerm counterexampleIntegrand u (1 / 4)| := hterm_ge u
    have hnorm0 := tendsto_zero_iff_norm_tendsto_zero.mp hlim0
    have hev_lt : ∀ᶠ u : ℕ in atTop, ‖maclaurinTerm counterexampleIntegrand u (1 / 4)‖ < 1 :=
      (tendsto_order.mp hnorm0).2 1 zero_lt_one
    obtain ⟨u, hu8, hlt1⟩ := (eventually_ge_atTop 8 |>.and hev_lt).exists
    rw [Real.norm_eq_abs] at hlt1
    linarith [hge1 u hu8]
  exact ⟨hcont, hsmooth, hx, hterm_ge, hnot_summable⟩

/-- Direct refutation of Subsection 2.1's naive smoothness-sufficiency claim (`main.tex:289-295`):
continuity of `f` on `(0, 2)` and `C^∞` smoothness of `x * f(x)` on `(0, 2)` do not imply
convergence of the Maclaurin Integration series to `∫ t in 1..x, f t` on `(0, 2)`. -/
theorem not_maclaurin_formula_of_smooth :
    ¬ (∀ f : ℝ → ℝ, ContinuousOn f (Ioo (0 : ℝ) 2) →
        ContDiffOn ℝ ⊤ (fun t : ℝ ↦ t * f t) (Ioo (0 : ℝ) 2) →
        ∀ x ∈ Ioo (0 : ℝ) 2,
          HasSum (fun u : ℕ ↦ maclaurinTerm f u x) (∫ t in (1 : ℝ)..x, f t)) := by
  intro h
  obtain ⟨hcont, hsmooth, hx, _, hnsumm⟩ := counterexample_smooth_divergent
  exact hnsumm (h counterexampleIntegrand hcont hsmooth (1 / 4) hx).summable

end Papers.arxiv_2201_12717
