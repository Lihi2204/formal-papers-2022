module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Heerten, Julia Krecklenberg, Christoph
   Thäle, "The proportion of triangles in a class of anisotropic Poisson line tessellations",
   arXiv:2209.14121v1, https://arxiv.org/abs/2209.14121v1, DOI: https://doi.org/10.1017/jpr.2023.45.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14121.TypicalTriangle

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Three-Direction Anisotropic Poisson Line Tessellations (Theorem 1)

This module formalizes Section 4.1 and Theorem 1 of Heerten, Krecklenberg, and Thäle
(`arXiv:2209.14121`), proved under standard Lean axioms:

* The three-direction directional distribution
  `G_3(p, q) = p δ_0 + q δ_{π/3} + (1 - p - q) δ_{2π/3}` (Eq. (2)) and proof that it is
  a non-degenerate probability measure on `[0, π)` for `0 < p`, `0 < q`, `p + q < 1`.
* Exact directional intersection intensities `λ(0) = (√3 / 2)(1 - p)`,
  `λ(π / 3) = (√3 / 2)(1 - q)`, `λ(2π / 3) = (√3 / 2)(p + q)` and joint intersection intensity
  `λ = √3 (p + q - p² - q² - p q)`.
* Equilateral regularity (`z₁ = z₂ = z₃`) and weighted perimeter intensity `√3` for both
  admissible triangle configurations `(0, π / 3, -π / 3)` and `(π / 3, 2π / 3, 0)` in Figure 7.
* Exact triangle probability formula
  `p_3(G_3(p, q)) = 2 p q (1 - p - q) / (p + q - p² - q² - p q)` (`triangleProb_threeDir`) for
  the unified `triangleProb (threeDirMeasure p q)` and its unique global maximum `2 / 9` at
  `(p, q) = (1 / 3, 1 / 3)` (`triangleProb_threeDir_one_third`,
  `triangleProb_threeDir_le_two_ninths`, `triangleProb_threeDir_eq_two_ninths_iff`).

## Main declarations

* `Papers.arxiv_2209_14121.threeDirMeasure`,
  `Papers.arxiv_2209_14121.isProbabilityMeasure_threeDirMeasure`,
  `Papers.arxiv_2209_14121.nonDegenerate_threeDirMeasure`: the discrete three-direction
  distribution `G_3(p, q)` and verification that it is a non-degenerate probability measure.
* `Papers.arxiv_2209_14121.directionalIntensity_threeDir_zero`,
  `Papers.arxiv_2209_14121.directionalIntensity_threeDir_pi_div_three`,
  `Papers.arxiv_2209_14121.directionalIntensity_threeDir_two_pi_div_three`,
  `Papers.arxiv_2209_14121.jointIntersectionIntensity_threeDir`,
  `Papers.arxiv_2209_14121.threeDir_denom_pos`: exact directional and total intersection
  intensities and positivity of the denominator.
* `Papers.arxiv_2209_14121.sideLength₂_equilateral_threeDir`,
  `Papers.arxiv_2209_14121.sideLength₃_equilateral_threeDir`,
  `Papers.arxiv_2209_14121.unitTriangleWeightedPerimeter_threeDir_case1`,
  `Papers.arxiv_2209_14121.weightedPerimeter_threeDir_case2`: equilateral side-length
  identities and weighted perimeter intensity `√3` for both admissible triangle configurations.
* `Papers.arxiv_2209_14121.triangleProb_threeDir`,
  `Papers.arxiv_2209_14121.triangleProb_threeDir_one_third`,
  `Papers.arxiv_2209_14121.triangleProb_threeDir_le_two_ninths`,
  `Papers.arxiv_2209_14121.triangleProb_threeDir_eq_two_ninths_iff`: Theorem 1 stated directly
  on `triangleProb (threeDirMeasure p q)`.

## Source correspondence

* Eq. (2) (`Triangles_Final.tex:340-343`): `threeDirMeasure`,
  `isProbabilityMeasure_threeDirMeasure`, `nonDegenerate_threeDirMeasure`.
* Section 4.1 (`Triangles_Final.tex:723-845`) and Figure 7:
  `directionalIntensity_threeDir_zero`, `directionalIntensity_threeDir_pi_div_three`,
  `directionalIntensity_threeDir_two_pi_div_three`, `jointIntersectionIntensity_threeDir`,
  `sideLength₂_equilateral_threeDir`, `sideLength₃_equilateral_threeDir`,
  `unitTriangleWeightedPerimeter_threeDir_case1`, `weightedPerimeter_threeDir_case2`.
* Theorem 1 (`Triangles_Final.tex:348-357`) of `Triangles_Final.tex` (`arXiv:2209.14121`):
  `triangleProb_threeDir`, `triangleProb_threeDir_one_third`,
  `triangleProb_threeDir_le_two_ninths`, `triangleProb_threeDir_eq_two_ninths_iff` (evaluated on
  `triangleProb` and `periodicDirectionalMeasure` from
  `Papers.arxiv_2209_14121.TypicalTriangle`).

## Implementation notes

* In `Triangles_Final.tex:830`, the prose writes `p(1 - p - q)p` for the Case 2 product weight
  where `q(1 - p - q)p = p q (1 - p - q)` is meant and used immediately in the displayed identity
  at `Triangles_Final.tex:832`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2209_14121

/-! ### The three-direction distribution `G_3(p, q)` -/

/-- Three-direction distribution `G_3(p, q) = p δ_0 + q δ_{π/3} + (1 - p - q) δ_{2π/3}` on
`[0, π)` (Eq. (2)). -/
@[expose] def threeDirMeasure (p q : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 0 +
    ENNReal.ofReal q • Measure.dirac (Real.pi / 3) +
    ENNReal.ofReal (1 - p - q) • Measure.dirac (2 * Real.pi / 3)

lemma threeDirMeasure_def (p q : ℝ) :
    threeDirMeasure p q =
      ENNReal.ofReal p • Measure.dirac 0 +
        ENNReal.ofReal q • Measure.dirac (Real.pi / 3) +
        ENNReal.ofReal (1 - p - q) • Measure.dirac (2 * Real.pi / 3) := rfl

lemma threeDirMeasure_apply (p q : ℝ) (s : Set ℝ) :
    threeDirMeasure p q s =
      ENNReal.ofReal p * Measure.dirac 0 s +
        ENNReal.ofReal q * Measure.dirac (Real.pi / 3) s +
        ENNReal.ofReal (1 - p - q) * Measure.dirac (2 * Real.pi / 3) s := by
  simp [threeDirMeasure, add_apply, smul_apply, smul_eq_mul]

instance instIsFiniteMeasureThreeDirMeasure (p q : ℝ) :
    IsFiniteMeasure (threeDirMeasure p q) := by
  refine ⟨?_⟩
  rw [threeDirMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply,
    mul_one]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩

/-- `G_3(p, q)` is a probability measure whenever `0 < p`, `0 < q`, and `p + q < 1`. -/
theorem isProbabilityMeasure_threeDirMeasure {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q < 1) :
    IsProbabilityMeasure (threeDirMeasure p q) := by
  refine ⟨?_⟩
  rw [threeDirMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add hp.le hq.le, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  have hsum : p + q + (1 - p - q) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- `G_3(p, q)` is a non-degenerate directional distribution on `[0, π)` whenever `0 < p`,
`0 < q`, and `p + q < 1`. -/
theorem nonDegenerate_threeDirMeasure {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1) :
    NonDegenerateDirectionalMeasure (threeDirMeasure p q) where
  isProbability := isProbabilityMeasure_threeDirMeasure hp hq hpq
  support_Ico := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h0 : (0 : ℝ) ∉ (Ico (0 : ℝ) Real.pi)ᶜ :=
      notMem_compl_iff.mpr ⟨le_rfl, hpi⟩
    have h1 : Real.pi / 3 ∉ (Ico (0 : ℝ) Real.pi)ᶜ :=
      notMem_compl_iff.mpr ⟨by linarith, by linarith⟩
    have h2 : 2 * Real.pi / 3 ∉ (Ico (0 : ℝ) Real.pi)ᶜ :=
      notMem_compl_iff.mpr ⟨by linarith, by linarith⟩
    rw [threeDirMeasure_apply,
      Measure.dirac_apply' _ measurableSet_Ico.compl,
      Measure.dirac_apply' _ measurableSet_Ico.compl,
      Measure.dirac_apply' _ measurableSet_Ico.compl,
      indicator_of_notMem h0, indicator_of_notMem h1, indicator_of_notMem h2]
    simp
  atom_lt_one θ _ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hne01 : (0 : ℝ) ≠ Real.pi / 3 := by linarith
    have hne02 : (0 : ℝ) ≠ 2 * Real.pi / 3 := by linarith
    have hne12 : Real.pi / 3 ≠ 2 * Real.pi / 3 := by linarith
    rw [threeDirMeasure_apply,
      Measure.dirac_apply' _ (measurableSet_singleton θ),
      Measure.dirac_apply' _ (measurableSet_singleton θ),
      Measure.dirac_apply' _ (measurableSet_singleton θ)]
    by_cases h0 : (0 : ℝ) = θ
    · subst h0
      simp only [mem_singleton_iff, indicator_of_mem, Pi.one_apply, mul_one,
        hne01.symm, hne02.symm, not_false_eq_true, indicator_of_notMem, mul_zero, add_zero]
      exact ENNReal.ofReal_lt_one.mpr (by linarith)
    · by_cases h1 : Real.pi / 3 = θ
      · subst h1
        simp only [mem_singleton_iff, h0, not_false_eq_true, indicator_of_notMem, mul_zero,
          indicator_of_mem, Pi.one_apply, mul_one, zero_add, hne12.symm, add_zero]
        exact ENNReal.ofReal_lt_one.mpr (by linarith)
      · by_cases h2 : 2 * Real.pi / 3 = θ
        · subst h2
          simp only [mem_singleton_iff, h0, h1, not_false_eq_true, indicator_of_notMem,
            mul_zero, zero_add, indicator_of_mem, Pi.one_apply, mul_one]
          exact ENNReal.ofReal_lt_one.mpr (by linarith)
        · simp [h0, h1, h2]

/-! ### Integration against `threeDirMeasure` and intersection intensities -/

private lemma restrict_dirac_of_mem {x : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hx : x ∈ s) :
    (Measure.dirac x).restrict s = Measure.dirac x := by
  ext t ht
  rw [Measure.restrict_apply ht, Measure.dirac_apply' _ (ht.inter hs),
    Measure.dirac_apply' _ ht]
  by_cases hxt : x ∈ t
  · simp [hxt, hx]
  · simp [hxt]

private lemma restrict_dirac_of_notMem {x : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hx : x ∉ s) :
    (Measure.dirac x).restrict s = 0 := by
  ext t ht
  rw [Measure.restrict_apply ht, Measure.dirac_apply' _ (ht.inter hs)]
  simp [hx]

private lemma integral_ofReal_smul_dirac (c x : ℝ) (hc : 0 ≤ c) (f : ℝ → ℝ) :
    (∫ θ, f θ ∂(ENNReal.ofReal c • Measure.dirac x)) = c * f x := by
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal hc]

private lemma integrable_ofReal_smul_dirac (c x : ℝ) (f : ℝ → ℝ) :
    Integrable f (ENNReal.ofReal c • Measure.dirac x) := by
  have : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac x) := by
    refine ⟨?_⟩
    simp [ENNReal.ofReal_lt_top]
  refine (integrable_const (f x)).congr ?_
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {θ | f x ≠ f θ} ⊆ ({x} : Set ℝ)ᶜ := fun θ hθ hx ↦ hθ (congrArg f hx).symm
  refine measure_mono_null hsub ?_
  simp

private lemma integral_ofReal_smul_dirac_restrict (c x : ℝ) (hc : 0 ≤ c) {s : Set ℝ}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ θ, f θ ∂(ENNReal.ofReal c • (Measure.dirac x).restrict s)) =
      c * (if x ∈ s then f x else 0) := by
  by_cases hx : x ∈ s
  · rw [restrict_dirac_of_mem hs hx, integral_ofReal_smul_dirac c x hc f,
      ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  · rw [restrict_dirac_of_notMem hs hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx, mul_zero]
    simp

private lemma integrable_ofReal_smul_dirac_restrict (c x : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) (f : ℝ → ℝ) :
    Integrable f (ENNReal.ofReal c • (Measure.dirac x).restrict s) := by
  classical
  by_cases hx : x ∈ s
  · rw [restrict_dirac_of_mem hs hx]
    exact integrable_ofReal_smul_dirac c x f
  · rw [restrict_dirac_of_notMem hs hx]
    simp

private lemma setIntegral_threeDirMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (s : Set ℝ) [DecidablePred (· ∈ s)] (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ θ in s, f θ ∂(threeDirMeasure p q)) =
      p * (if (0 : ℝ) ∈ s then f 0 else 0) +
        q * (if Real.pi / 3 ∈ s then f (Real.pi / 3) else 0) +
        (1 - p - q) * (if 2 * Real.pi / 3 ∈ s then f (2 * Real.pi / 3) else 0) := by
  have hrest :
      (threeDirMeasure p q).restrict s =
        ENNReal.ofReal p • (Measure.dirac (0 : ℝ)).restrict s +
          ENNReal.ofReal q • (Measure.dirac (Real.pi / 3)).restrict s +
          ENNReal.ofReal (1 - p - q) • (Measure.dirac (2 * Real.pi / 3)).restrict s := by
    simp [threeDirMeasure, Measure.restrict_add, Measure.restrict_smul]
  rw [hrest,
    integral_add_measure
      ((integrable_ofReal_smul_dirac_restrict p 0 hs f).add_measure
        (integrable_ofReal_smul_dirac_restrict q (Real.pi / 3) hs f))
      (integrable_ofReal_smul_dirac_restrict (1 - p - q) (2 * Real.pi / 3) hs f),
    integral_add_measure
      (integrable_ofReal_smul_dirac_restrict p 0 hs f)
      (integrable_ofReal_smul_dirac_restrict q (Real.pi / 3) hs f),
    integral_ofReal_smul_dirac_restrict p 0 hp hs f,
    integral_ofReal_smul_dirac_restrict q (Real.pi / 3) hq hs f,
    integral_ofReal_smul_dirac_restrict (1 - p - q) (2 * Real.pi / 3) (by linarith) hs f]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- `λ(0) = (√3 / 2)(1 - p)` for `G_3(p, q)` (`Triangles_Final.tex:787`). -/
theorem directionalIntensity_threeDir_zero {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    directionalIntensity (threeDirMeasure p q) 0 = (Real.sqrt 3 / 2) * (1 - p) := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [directionalIntensity_def, setIntegral_threeDirMeasure hp hq hpq _ measurableSet_Ico]
  have h1 : (0 : ℝ) ≤ Real.pi / 3 := by linarith
  have h2 : Real.pi / 3 < Real.pi := by linarith
  have h3 : (0 : ℝ) ≤ 2 * Real.pi / 3 := by linarith
  have h4 : 2 * Real.pi / 3 < Real.pi := by linarith
  simp only [mem_Ico, le_rfl, hpi, h1, h2, h3, h4, and_self, ↓reduceIte, sub_zero, Real.sin_zero,
    abs_zero, mul_zero, zero_sub, Real.sin_neg, abs_neg, Real.sin_pi_div_three,
    sin_two_pi_div_three]
  have hnonneg : 0 ≤ Real.sqrt 3 / 2 := by positivity
  rw [abs_of_nonneg hnonneg]
  ring

/-- `λ(π / 3) = (√3 / 2)(1 - q)` for `G_3(p, q)` (`Triangles_Final.tex:788-790`). -/
theorem directionalIntensity_threeDir_pi_div_three {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) :
    directionalIntensity (threeDirMeasure p q) (Real.pi / 3) = (Real.sqrt 3 / 2) * (1 - q) := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [directionalIntensity_def, setIntegral_threeDirMeasure hp hq hpq _ measurableSet_Ico]
  have hsub : Real.pi / 3 - 2 * Real.pi / 3 = -(Real.pi / 3) := by ring
  have h1 : (0 : ℝ) ≤ Real.pi / 3 := by linarith
  have h2 : Real.pi / 3 < Real.pi := by linarith
  have h3 : (0 : ℝ) ≤ 2 * Real.pi / 3 := by linarith
  have h4 : 2 * Real.pi / 3 < Real.pi := by linarith
  simp only [mem_Ico, le_rfl, hpi, h1, h2, h3, h4, and_self, ↓reduceIte, sub_zero, sub_self,
    Real.sin_zero, abs_zero, hsub, Real.sin_neg, abs_neg, Real.sin_pi_div_three]
  have hnonneg : 0 ≤ Real.sqrt 3 / 2 := by positivity
  rw [abs_of_nonneg hnonneg]
  ring

/-- `λ(2π / 3) = (√3 / 2)(p + q)` for `G_3(p, q)` (`Triangles_Final.tex:791-793`). -/
theorem directionalIntensity_threeDir_two_pi_div_three {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) :
    directionalIntensity (threeDirMeasure p q) (2 * Real.pi / 3) =
      (Real.sqrt 3 / 2) * (p + q) := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [directionalIntensity_def, setIntegral_threeDirMeasure hp hq hpq _ measurableSet_Ico]
  have hsub : 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 := by ring
  have h1 : (0 : ℝ) ≤ Real.pi / 3 := by linarith
  have h2 : Real.pi / 3 < Real.pi := by linarith
  have h3 : (0 : ℝ) ≤ 2 * Real.pi / 3 := by linarith
  have h4 : 2 * Real.pi / 3 < Real.pi := by linarith
  simp only [mem_Ico, le_rfl, hpi, h1, h2, h3, h4, and_self, ↓reduceIte, sub_zero, sub_self,
    Real.sin_zero, abs_zero, hsub, Real.sin_pi_div_three, sin_two_pi_div_three]
  have hnonneg : 0 ≤ Real.sqrt 3 / 2 := by positivity
  rw [abs_of_nonneg hnonneg]
  ring

/-- Total intersection intensity `λ = √3 (p + q - p² - q² - p q)` for `G_3(p, q)`
(`Triangles_Final.tex:797`). -/
theorem jointIntersectionIntensity_threeDir {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    jointIntersectionIntensity (threeDirMeasure p q) =
      Real.sqrt 3 * (p + q - p ^ 2 - q ^ 2 - p * q) := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [jointIntersectionIntensity_def, setIntegral_threeDirMeasure hp hq hpq _ measurableSet_Ico]
  have h1 : (0 : ℝ) ≤ Real.pi / 3 := by linarith
  have h2 : Real.pi / 3 < Real.pi := by linarith
  have h3 : (0 : ℝ) ≤ 2 * Real.pi / 3 := by linarith
  have h4 : 2 * Real.pi / 3 < Real.pi := by linarith
  simp only [mem_Ico, le_rfl, hpi, h1, h2, h3, h4, and_self, ↓reduceIte]
  rw [directionalIntensity_threeDir_zero hp hq hpq,
    directionalIntensity_threeDir_pi_div_three hp hq hpq,
    directionalIntensity_threeDir_two_pi_div_three hp hq hpq]
  ring

/-- Positivity of the denominator `p + q - p² - q² - p q` for `0 < p`, `0 < q`, `p + q < 1`. -/
theorem threeDir_denom_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1) :
    0 < p + q - p ^ 2 - q ^ 2 - p * q := by
  have h1 : 0 < p * (1 - p - q) := mul_pos hp (by linarith)
  have h2 : 0 < q * (1 - p - q) := mul_pos hq (by linarith)
  have h3 : 0 < p * (1 - p) := mul_pos hp (by linarith)
  have h4 : 0 < q * (1 - q) := mul_pos hq (by linarith)
  linarith

/-! ### Regularity and weighted perimeter intensity of the two admissible triangles -/

/-- Equilateral side-length identity `z₂ = z₁` for `(ϕ₁ - ϕ₀, ϕ₂ - ϕ₀) = (π / 3, -π / 3)`
(`Triangles_Final.tex:821`). -/
theorem sideLength₂_equilateral_threeDir (z₁ : ℝ) :
    sideLength₂ z₁ (Real.pi / 3) (-(Real.pi / 3)) = z₁ := by
  rw [sideLength₂_def, Real.sin_neg]
  have hsin : Real.sin (Real.pi / 3) ≠ 0 := by
    rw [Real.sin_pi_div_three]
    positivity
  field_simp

/-- Equilateral side-length identity `z₃ = z₁` for `(ϕ₁ - ϕ₀, ϕ₂ - ϕ₀) = (π / 3, -π / 3)`
(`Triangles_Final.tex:821`). -/
theorem sideLength₃_equilateral_threeDir (z₁ : ℝ) :
    sideLength₃ z₁ (Real.pi / 3) (-(Real.pi / 3)) = z₁ := by
  rw [sideLength₃_def, Real.sin_neg, Real.cos_neg]
  have hsin : Real.sin (Real.pi / 3) ≠ 0 := by
    rw [Real.sin_pi_div_three]
    positivity
  rw [Real.cos_pi_div_three]
  field_simp
  ring

/-- Weighted perimeter intensity `λ(π / 3) + λ(-π / 3) z₂(1) + λ(-π) z₃(1) = √3` for Case 1
`(ϕ₀, ϕ₁, ϕ₂) = (0, π / 3, -π / 3)` (`Triangles_Final.tex:818-821`). -/
theorem unitTriangleWeightedPerimeter_threeDir_case1 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) :
    unitTriangleWeightedPerimeter (threeDirMeasure p q) 0 (Real.pi / 3) (-(Real.pi / 3)) =
      Real.sqrt 3 := by
  rw [unitTriangleWeightedPerimeter_def, sub_zero, sub_zero, sideLength₂_equilateral_threeDir,
    sideLength₃_equilateral_threeDir, mul_one, mul_one, edgeAngle₃_def, zero_sub]
  have h1 : directionalIntensity (threeDirMeasure p q) (-(Real.pi / 3)) =
      directionalIntensity (threeDirMeasure p q) (2 * Real.pi / 3) := by
    have heq : -(Real.pi / 3) + Real.pi = 2 * Real.pi / 3 := by ring
    simpa [heq] using (directionalIntensity_add_pi (threeDirMeasure p q) (-(Real.pi / 3))).symm
  have h2 : directionalIntensity (threeDirMeasure p q) (-Real.pi) =
      directionalIntensity (threeDirMeasure p q) 0 := by
    have heq : -Real.pi + Real.pi = 0 := by ring
    simpa [heq] using (directionalIntensity_add_pi (threeDirMeasure p q) (-Real.pi)).symm
  rw [h1, h2, directionalIntensity_threeDir_pi_div_three hp hq hpq,
    directionalIntensity_threeDir_two_pi_div_three hp hq hpq,
    directionalIntensity_threeDir_zero hp hq hpq]
  ring

/-- Weighted perimeter intensity `λ(2π / 3) + λ(0) z₂(1) + λ(π / 3 - π) z₃(1) = √3` for Case 2
`(ϕ₀, ϕ₁, ϕ₂) = (π / 3, 2π / 3, 0)` (`Triangles_Final.tex:819-821`). -/
theorem weightedPerimeter_threeDir_case2 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    unitTriangleWeightedPerimeter (threeDirMeasure p q) (Real.pi / 3) (2 * Real.pi / 3) 0 =
      Real.sqrt 3 := by
  have ha1 : 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 := by ring
  have ha2 : 0 - Real.pi / 3 = -(Real.pi / 3) := by ring
  rw [unitTriangleWeightedPerimeter_def, ha1, ha2, sideLength₂_equilateral_threeDir,
    sideLength₃_equilateral_threeDir, mul_one, mul_one, edgeAngle₃_def]
  have h3 : directionalIntensity (threeDirMeasure p q) (Real.pi / 3 - Real.pi) =
      directionalIntensity (threeDirMeasure p q) (Real.pi / 3) := by
    have heq : (Real.pi / 3 - Real.pi) + Real.pi = Real.pi / 3 := by ring
    simpa [heq] using
      (directionalIntensity_add_pi (threeDirMeasure p q) (Real.pi / 3 - Real.pi)).symm
  rw [h3, directionalIntensity_threeDir_two_pi_div_three hp hq hpq,
    directionalIntensity_threeDir_zero hp hq hpq,
    directionalIntensity_threeDir_pi_div_three hp hq hpq]
  ring

/-! ### Exact triangle probability `p_3(G_3(p, q))` and global maximum `2 / 9` -/

private lemma map_sub_pi_dirac (a : ℝ) :
    (Measure.dirac a).map (fun θ : ℝ ↦ θ - Real.pi) = Measure.dirac (a - Real.pi) := by
  have hm : Measurable (fun θ : ℝ ↦ θ - Real.pi) := measurable_id.sub measurable_const
  ext s hs
  rw [Measure.map_apply hm hs, Measure.dirac_apply' _ (hm hs), Measure.dirac_apply' _ hs]
  by_cases ha : a - Real.pi ∈ s <;> simp [ha]

private lemma setIntegral_periodicThreeDirMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (s : Set ℝ) [DecidablePred (· ∈ s)] (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ θ in s, f θ ∂(periodicDirectionalMeasure (threeDirMeasure p q))) =
      p * (if (0 : ℝ) ∈ s then f 0 else 0) +
        q * (if Real.pi / 3 ∈ s then f (Real.pi / 3) else 0) +
        (1 - p - q) * (if 2 * Real.pi / 3 ∈ s then f (2 * Real.pi / 3) else 0) +
        p * (if -Real.pi ∈ s then f (-Real.pi) else 0) +
        q * (if -(2 * Real.pi / 3) ∈ s then f (-(2 * Real.pi / 3)) else 0) +
        (1 - p - q) * (if -(Real.pi / 3) ∈ s then f (-(Real.pi / 3)) else 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (0 : ℝ) ∈ Ico (0 : ℝ) Real.pi := ⟨le_rfl, hpi⟩
  have h2 : Real.pi / 3 ∈ Ico (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have h3 : 2 * Real.pi / 3 ∈ Ico (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have hrest :
      (threeDirMeasure p q).restrict (Ico 0 Real.pi) =
        ENNReal.ofReal p • Measure.dirac (0 : ℝ) +
          ENNReal.ofReal q • Measure.dirac (Real.pi / 3) +
          ENNReal.ofReal (1 - p - q) • Measure.dirac (2 * Real.pi / 3) := by
    rw [threeDirMeasure_def, Measure.restrict_add, Measure.restrict_add,
      Measure.restrict_smul, Measure.restrict_smul, Measure.restrict_smul,
      restrict_dirac_of_mem measurableSet_Ico h1,
      restrict_dirac_of_mem measurableSet_Ico h2,
      restrict_dirac_of_mem measurableSet_Ico h3]
  have hmap :
      ((threeDirMeasure p q).restrict (Ico 0 Real.pi)).map (fun θ ↦ θ - Real.pi) =
        ENNReal.ofReal p • Measure.dirac (-Real.pi) +
          ENNReal.ofReal q • Measure.dirac (-(2 * Real.pi / 3)) +
          ENNReal.ofReal (1 - p - q) • Measure.dirac (-(Real.pi / 3)) := by
    have hm : Measurable (fun θ : ℝ ↦ θ - Real.pi) := measurable_id.sub measurable_const
    rw [hrest, Measure.map_add _ _ hm, Measure.map_add _ _ hm,
      Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
      Measure.map_smul _ hm.aemeasurable,
      map_sub_pi_dirac, map_sub_pi_dirac, map_sub_pi_dirac]
    have e1 : (0 : ℝ) - Real.pi = -Real.pi := by ring
    have e2 : Real.pi / 3 - Real.pi = -(2 * Real.pi / 3) := by ring
    have e3 : 2 * Real.pi / 3 - Real.pi = -(Real.pi / 3) := by ring
    rw [e1, e2, e3]
  have hper_rest :
      (periodicDirectionalMeasure (threeDirMeasure p q)).restrict s =
        ENNReal.ofReal p • (Measure.dirac (0 : ℝ)).restrict s +
          ENNReal.ofReal q • (Measure.dirac (Real.pi / 3)).restrict s +
          ENNReal.ofReal (1 - p - q) • (Measure.dirac (2 * Real.pi / 3)).restrict s +
          ENNReal.ofReal p • (Measure.dirac (-Real.pi)).restrict s +
          ENNReal.ofReal q • (Measure.dirac (-(2 * Real.pi / 3))).restrict s +
          ENNReal.ofReal (1 - p - q) • (Measure.dirac (-(Real.pi / 3))).restrict s := by
    rw [periodicDirectionalMeasure_def, Measure.restrict_add, hmap, hrest]
    simp [Measure.restrict_add, Measure.restrict_smul, add_assoc]
  have hi0 := integrable_ofReal_smul_dirac_restrict p (0 : ℝ) hs f
  have hi1 := integrable_ofReal_smul_dirac_restrict q (Real.pi / 3) hs f
  have hi2 := integrable_ofReal_smul_dirac_restrict (1 - p - q) (2 * Real.pi / 3) hs f
  have hi3 := integrable_ofReal_smul_dirac_restrict p (-Real.pi) hs f
  have hi4 := integrable_ofReal_smul_dirac_restrict q (-(2 * Real.pi / 3)) hs f
  have hi5 := integrable_ofReal_smul_dirac_restrict (1 - p - q) (-(Real.pi / 3)) hs f
  rw [hper_rest,
    integral_add_measure
      ((((hi0.add_measure hi1).add_measure hi2).add_measure hi3).add_measure hi4) hi5,
    integral_add_measure (((hi0.add_measure hi1).add_measure hi2).add_measure hi3) hi4,
    integral_add_measure ((hi0.add_measure hi1).add_measure hi2) hi3,
    integral_add_measure (hi0.add_measure hi1) hi2,
    integral_add_measure hi0 hi1,
    integral_ofReal_smul_dirac_restrict p 0 hp hs f,
    integral_ofReal_smul_dirac_restrict q (Real.pi / 3) hq hs f,
    integral_ofReal_smul_dirac_restrict (1 - p - q) (2 * Real.pi / 3) (by linarith) hs f,
    integral_ofReal_smul_dirac_restrict p (-Real.pi) hp hs f,
    integral_ofReal_smul_dirac_restrict q (-(2 * Real.pi / 3)) hq hs f,
    integral_ofReal_smul_dirac_restrict (1 - p - q) (-(Real.pi / 3)) (by linarith) hs f]

private lemma threeDir_case1_integrand {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1) :
    (4 / jointIntersectionIntensity (threeDirMeasure p q)) *
      Real.sin (Real.pi / 3 - 0) * Real.sin (Real.pi / 3 - -(Real.pi / 3)) /
        unitTriangleWeightedPerimeter (threeDirMeasure p q) 0 (Real.pi / 3) (-(Real.pi / 3)) =
      1 / (p + q - p ^ 2 - q ^ 2 - p * q) := by
  have hperim := unitTriangleWeightedPerimeter_threeDir_case1 hp.le hq.le hpq.le
  have hsin : Real.sin (Real.pi / 3 - -(Real.pi / 3)) = Real.sqrt 3 / 2 := by
    have heq : Real.pi / 3 - -(Real.pi / 3) = 2 * Real.pi / 3 := by ring
    rw [heq, sin_two_pi_div_three]
  rw [hperim, sub_zero, Real.sin_pi_div_three, hsin,
    jointIntersectionIntensity_threeDir hp.le hq.le hpq.le]
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hden_ne : p + q - p ^ 2 - q ^ 2 - p * q ≠ 0 := ne_of_gt (threeDir_denom_pos hp hq hpq)
  field_simp
  norm_num

private lemma threeDir_case2_integrand {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1) :
    (4 / jointIntersectionIntensity (threeDirMeasure p q)) *
      Real.sin (2 * Real.pi / 3 - Real.pi / 3) * Real.sin (2 * Real.pi / 3 - 0) /
        unitTriangleWeightedPerimeter (threeDirMeasure p q) (Real.pi / 3) (2 * Real.pi / 3) 0 =
      1 / (p + q - p ^ 2 - q ^ 2 - p * q) := by
  have hperim := weightedPerimeter_threeDir_case2 hp.le hq.le hpq.le
  have hsub : 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 := by ring
  rw [hperim, sub_zero, hsub, Real.sin_pi_div_three, sin_two_pi_div_three,
    jointIntersectionIntensity_threeDir hp.le hq.le hpq.le]
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hden_ne : p + q - p ^ 2 - q ^ 2 - p * q ≠ 0 := ne_of_gt (threeDir_denom_pos hp hq hpq)
  field_simp
  norm_num

/-- **Theorem 1, part 1**: for `0 < p`, `0 < q`, `p + q < 1`,
`p_3(G_3(p, q)) = 2 p q (1 - p - q) / (p + q - p² - q² - p q)` (`Triangles_Final.tex:351`). -/
theorem triangleProb_threeDir {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1) :
    triangleProb (threeDirMeasure p q) =
      (2 * p * q * (1 - p - q)) / (p + q - p ^ 2 - q ^ 2 - p * q) := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp0 : 0 ≤ p := hp.le
  have hq0 : 0 ≤ q := hq.le
  have hpq0 : p + q ≤ 1 := hpq.le
  have h0_mem : (0 : ℝ) ∈ Ico (0 : ℝ) Real.pi := ⟨le_rfl, hpi⟩
  have h1_mem : Real.pi / 3 ∈ Ico (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have h2_mem : 2 * Real.pi / 3 ∈ Ico (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  rw [triangleProb_eq_integral (nonDegenerate_threeDirMeasure hp hq hpq), triangleProbIntegral_def]
  rw [setIntegral_threeDirMeasure hp0 hq0 hpq0 _ measurableSet_Ico]
  simp only [h0_mem, h1_mem, h2_mem, ↓reduceIte]
  rw [setIntegral_threeDirMeasure hp0 hq0 hpq0 _ measurableSet_Ico,
    setIntegral_threeDirMeasure hp0 hq0 hpq0 _ measurableSet_Ico,
    setIntegral_threeDirMeasure hp0 hq0 hpq0 _ measurableSet_Ico]
  simp only [h0_mem, h1_mem, h2_mem, ↓reduceIte]
  have hlt01 : (0 : ℝ) < Real.pi / 3 := by linarith
  have hlt02 : (0 : ℝ) < 2 * Real.pi / 3 := by linarith
  have hlt12 : Real.pi / 3 < 2 * Real.pi / 3 := by linarith
  have hnlt00 : ¬ ((0 : ℝ) < 0) := lt_irrefl _
  have hnlt10 : ¬ (Real.pi / 3 < 0) := by linarith
  have hnlt11 : ¬ (Real.pi / 3 < Real.pi / 3) := lt_irrefl _
  have hnlt20 : ¬ (2 * Real.pi / 3 < 0) := by linarith
  have hnlt21 : ¬ (2 * Real.pi / 3 < Real.pi / 3) := by linarith
  have hnlt22 : ¬ (2 * Real.pi / 3 < 2 * Real.pi / 3) := lt_irrefl _
  simp only [hlt01, hlt02, hlt12, hnlt00, hnlt10, hnlt11, hnlt20, hnlt21, hnlt22,
    ↓reduceIte, integral_zero, mul_zero, add_zero, zero_add]
  rw [setIntegral_periodicThreeDirMeasure hp0 hq0 hpq0 _ measurableSet_Ioo,
    setIntegral_periodicThreeDirMeasure hp0 hq0 hpq0 _ measurableSet_Ioo,
    setIntegral_periodicThreeDirMeasure hp0 hq0 hpq0 _ measurableSet_Ioo]
  have hc1_mem : -(Real.pi / 3) ∈ Ioo (Real.pi / 3 - Real.pi) (0 : ℝ) :=
    ⟨by linarith, by linarith⟩
  have hc1_n0 : (0 : ℝ) ∉ Ioo (Real.pi / 3 - Real.pi) (0 : ℝ) := by
    simp [mem_Ioo]
  have hc1_n1 : Real.pi / 3 ∉ Ioo (Real.pi / 3 - Real.pi) (0 : ℝ) := by
    simp only [mem_Ioo, not_and_or]; right; linarith
  have hc1_n2 : 2 * Real.pi / 3 ∉ Ioo (Real.pi / 3 - Real.pi) (0 : ℝ) := by
    simp only [mem_Ioo, not_and_or]; right; linarith
  have hc1_n3 : -Real.pi ∉ Ioo (Real.pi / 3 - Real.pi) (0 : ℝ) := by
    simp only [mem_Ioo, not_and_or]; left; linarith
  have hc1_n4 : -(2 * Real.pi / 3) ∉ Ioo (Real.pi / 3 - Real.pi) (0 : ℝ) := by
    simp only [mem_Ioo, not_and_or]; left; linarith
  have hm_n0 : (0 : ℝ) ∉ Ioo (2 * Real.pi / 3 - Real.pi) (0 : ℝ) := by
    simp [mem_Ioo]
  have hm_n1 : Real.pi / 3 ∉ Ioo (2 * Real.pi / 3 - Real.pi) (0 : ℝ) := by
    simp only [mem_Ioo, not_and_or]; right; linarith
  have hm_n2 : 2 * Real.pi / 3 ∉ Ioo (2 * Real.pi / 3 - Real.pi) (0 : ℝ) := by
    simp only [mem_Ioo, not_and_or]; right; linarith
  have hm_n3 : -Real.pi ∉ Ioo (2 * Real.pi / 3 - Real.pi) (0 : ℝ) := by
    simp only [mem_Ioo, not_and_or]; left; linarith
  have hm_n4 : -(2 * Real.pi / 3) ∉ Ioo (2 * Real.pi / 3 - Real.pi) (0 : ℝ) := by
    simp only [mem_Ioo, not_and_or]; left; linarith
  have hm_n5 : -(Real.pi / 3) ∉ Ioo (2 * Real.pi / 3 - Real.pi) (0 : ℝ) := by
    simp only [mem_Ioo, not_and_or]; left; linarith
  have hc2_mem : (0 : ℝ) ∈ Ioo (2 * Real.pi / 3 - Real.pi) (Real.pi / 3) :=
    ⟨by linarith, by linarith⟩
  have hc2_n1 : Real.pi / 3 ∉ Ioo (2 * Real.pi / 3 - Real.pi) (Real.pi / 3) := by
    simp [mem_Ioo]
  have hc2_n2 : 2 * Real.pi / 3 ∉ Ioo (2 * Real.pi / 3 - Real.pi) (Real.pi / 3) := by
    simp only [mem_Ioo, not_and_or]; right; linarith
  have hc2_n3 : -Real.pi ∉ Ioo (2 * Real.pi / 3 - Real.pi) (Real.pi / 3) := by
    simp only [mem_Ioo, not_and_or]; left; linarith
  have hc2_n4 : -(2 * Real.pi / 3) ∉ Ioo (2 * Real.pi / 3 - Real.pi) (Real.pi / 3) := by
    simp only [mem_Ioo, not_and_or]; left; linarith
  have hc2_n5 : -(Real.pi / 3) ∉ Ioo (2 * Real.pi / 3 - Real.pi) (Real.pi / 3) := by
    simp only [mem_Ioo, not_and_or]; left; linarith
  simp only [hc1_mem, hc1_n0, hc1_n1, hc1_n2, hc1_n3, hc1_n4,
    hm_n0, hm_n1, hm_n2, hm_n3, hm_n4, hm_n5,
    hc2_mem, hc2_n1, hc2_n2, hc2_n3, hc2_n4, hc2_n5,
    ↓reduceIte, mul_zero, add_zero, zero_add]
  rw [threeDir_case1_integrand hp hq hpq, threeDir_case2_integrand hp hq hpq]
  ring

/-- Value `p_3(G_3(1 / 3, 1 / 3)) = 2 / 9` at the symmetric three-direction distribution
(Theorem 1, `Triangles_Final.tex:355`). -/
theorem triangleProb_threeDir_one_third :
    triangleProb (threeDirMeasure (1 / 3) (1 / 3)) = 2 / 9 := by
  rw [triangleProb_threeDir (by norm_num) (by norm_num) (by norm_num)]
  norm_num

private lemma threeDir_max_identity (p q : ℝ) :
    (p + q - p ^ 2 - q ^ 2 - p * q) - 9 * p * q * (1 - p - q) =
      p * (q - (1 - p - q)) ^ 2 + q * ((1 - p - q) - p) ^ 2 +
        (1 - p - q) * (p - q) ^ 2 := by
  ring

/-- **Theorem 1, part 2 (upper bound)**:
`p_3(G_3(p, q)) ≤ 2 / 9` for all `0 < p`, `0 < q`, `p + q < 1` (`Triangles_Final.tex:353-355`). -/
theorem triangleProb_threeDir_le_two_ninths {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q < 1) :
    triangleProb (threeDirMeasure p q) ≤ 2 / 9 := by
  rw [triangleProb_threeDir hp hq hpq]
  have hden : 0 < p + q - p ^ 2 - q ^ 2 - p * q := threeDir_denom_pos hp hq hpq
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 9)]
  have hr : 0 < 1 - p - q := by linarith
  have hid := threeDir_max_identity p q
  have hsq1 : 0 ≤ p * (q - (1 - p - q)) ^ 2 := mul_nonneg hp.le (sq_nonneg _)
  have hsq2 : 0 ≤ q * ((1 - p - q) - p) ^ 2 := mul_nonneg hq.le (sq_nonneg _)
  have hsq3 : 0 ≤ (1 - p - q) * (p - q) ^ 2 := mul_nonneg hr.le (sq_nonneg _)
  linarith

/-- **Theorem 1, part 2 (uniqueness of maximum)**:
for `0 < p`, `0 < q`, `p + q < 1`, `p_3(G_3(p, q)) = 2 / 9` if and only if `p = 1 / 3` and
`q = 1 / 3` (`Triangles_Final.tex:353-355`). -/
theorem triangleProb_threeDir_eq_two_ninths_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q < 1) :
    triangleProb (threeDirMeasure p q) = 2 / 9 ↔ p = 1 / 3 ∧ q = 1 / 3 := by
  constructor
  · intro heq
    rw [triangleProb_threeDir hp hq hpq] at heq
    have hden : 0 < p + q - p ^ 2 - q ^ 2 - p * q := threeDir_denom_pos hp hq hpq
    rw [div_eq_div_iff hden.ne' (by norm_num : (9 : ℝ) ≠ 0)] at heq
    have hr : 0 < 1 - p - q := by linarith
    have hid := threeDir_max_identity p q
    have hsq1 : 0 ≤ p * (q - (1 - p - q)) ^ 2 := mul_nonneg hp.le (sq_nonneg _)
    have hsq2 : 0 ≤ q * ((1 - p - q) - p) ^ 2 := mul_nonneg hq.le (sq_nonneg _)
    have hsq3 : 0 ≤ (1 - p - q) * (p - q) ^ 2 := mul_nonneg hr.le (sq_nonneg _)
    have hsum0 :
        p * (q - (1 - p - q)) ^ 2 + q * ((1 - p - q) - p) ^ 2 +
          (1 - p - q) * (p - q) ^ 2 = 0 := by linarith
    have ht1 : p * (q - (1 - p - q)) ^ 2 = 0 := by linarith
    have ht3 : (1 - p - q) * (p - q) ^ 2 = 0 := by linarith
    have hqr : q = 1 - p - q :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht1).resolve_left hp.ne'))
    have hpq_eq : p = q :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht3).resolve_left hr.ne'))
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    exact triangleProb_threeDir_one_third

end Papers.arxiv_2209_14121
