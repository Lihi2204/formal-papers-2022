module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Sitnik, "On generalizations of
   discrete and integral Cauchy-Bunyakovskii inequalities by the method of mean values. Some
   applications", arXiv:2203.14344 (v1), https://arxiv.org/abs/2203.14344. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.GiniMean
public import PaperLib.Analysis.MeanInequalities.GeneralizedMeans.Basic
public import PaperLib.Analysis.MeanInequalities.PowerMean.Basic
public import PaperLib.Analysis.MeanInequalities.StolarskyMean.Basic
public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
public import Mathlib.Data.EReal.Operations
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Abstract Means, Power Means, Rado Means, Iterative Means, and Classical Families

This module formalizes Section 2.1–2.5 of S. M. Sitnik's paper `arXiv:2203.14344v1`:
axiomatic binary means, complementary (conjugate) means, the power mean scale $M_\alpha$ (via
canonical `Real.powerMean`), Tibor Rado's mean scale $R_\beta$ (built directly on
`Real.stolarskyMean`, `Real.logarithmicMean`, and `Real.identricMean`), iterative means and
Gauss's arithmetic–geometric mean (bridged to `NNReal.agm` and `TauCeti.Real.legendreK`), weighted
arithmetic/geometric means, and Gini and Lehmer means (via canonical `Convex.giniMean` and
`Real.lehmerMean`).

## Main declarations

* `Papers.arxiv_2203_14344.IsAbstractMean`, `Papers.arxiv_2203_14344.IsPosAbstractMean`,
  `Papers.arxiv_2203_14344.IsAbstractMean.comp`: axiomatic definitions of binary means on
  $[0, \infty)^2$ and $(0, \infty)^2$ and closure under composition.
* `Papers.arxiv_2203_14344.complementaryMean`,
  `Papers.arxiv_2203_14344.IsPosAbstractMean.complementary`: complementary mean
  $M^*(x, y) = xy / M(x, y)$ and closure under the mean axioms.
* `Papers.arxiv_2203_14344.arithMean`, `Papers.arxiv_2203_14344.geomMean`,
  `Papers.arxiv_2203_14344.quadMean`, `Papers.arxiv_2203_14344.semiQuadMean`,
  `Papers.arxiv_2203_14344.harmMean`: classical named means.
* `Papers.arxiv_2203_14344.powerMean`, `Papers.arxiv_2203_14344.powerMean_isPosAbstractMean`,
  `Papers.arxiv_2203_14344.complementaryMean_powerMean`,
  `Papers.arxiv_2203_14344.powerMean_mono_order`: power mean scale $M_\alpha$ for
  $\alpha \in [-\infty, +\infty]$ via `Real.powerMean`.
* `Papers.arxiv_2203_14344.radoMean`, `Papers.arxiv_2203_14344.radoMean_isPosAbstractMean`,
  `Papers.arxiv_2203_14344.complementaryMean_radoMean`,
  `Papers.arxiv_2203_14344.radoMean_mono_order`, `Papers.arxiv_2203_14344.radoMean_two`,
  `Papers.arxiv_2203_14344.tendsto_radoMean_neg_one`,
  `Papers.arxiv_2203_14344.tendsto_radoMean_zero`,
  `Papers.arxiv_2203_14344.tendsto_radoMean_atTop`,
  `Papers.arxiv_2203_14344.tendsto_radoMean_atBot`: Rado mean scale $R_\beta$ (including the
  Heron mean at $\beta = 2$ and the four exceptional-parameter limits) via `Real.stolarskyMean`.
* `Papers.arxiv_2203_14344.iterMeanSeq`, `Papers.arxiv_2203_14344.HasIterativeMean`,
  `Papers.arxiv_2203_14344.iterativeMean`, `Papers.arxiv_2203_14344.agm_eq_legendreK`:
  iterative means and Gauss's AGM formula via `NNReal.agm` and `TauCeti.Real.legendreK`.
* `Papers.arxiv_2203_14344.weightedArithMean`, `Papers.arxiv_2203_14344.weightedGeomMean`,
  `Papers.arxiv_2203_14344.giniMean`, `Papers.arxiv_2203_14344.lehmerMean`: weighted, Gini,
  and Lehmer means via `Convex.giniMean` and `Real.lehmerMean`.

## Source correspondence

* `arxivKB.tex` (`arXiv:2203.14344v1`):
  * Definition 1 (lines 119–140): `IsAbstractMean`, `IsPosAbstractMean`
  * Classical means (lines 145–151): `arithMean`, `geomMean`, `quadMean`, `semiQuadMean`, `harmMean`
  * Definition 2 (, lines 155–160): `complementaryMean`
  * Subsection 2.2 (, lines 162–180): `powerMean`, `complementaryMean_powerMean`
  * Subsection 2.3 (, , , lines 187–224): `radoMean`,
    `radoMean_two`, `radoMean_mono_order`, `complementaryMean_radoMean`,
    `tendsto_radoMean_neg_one`, `tendsto_radoMean_zero`, `tendsto_radoMean_atTop`,
    `tendsto_radoMean_atBot`
  * Definition 3 & AGM formula (lines 332–366): `iterMeanSeq`, `HasIterativeMean`, `iterativeMean`,
    `iterativeMean_isPosAbstractMean`, `hasIterativeMean_agm`, `agm_eq_legendreK`
  * Subsection 2.5 (, , , lines 370–412) and
    arithmetic identities (lines 436–460): `weightedArithMean`, `weightedGeomMean`, `giniMean`,
    `lehmerMean`, `add_eq_two_mul_powerMean_one`, `mul_eq_sq_powerMean_zero`,
    `IsPosAbstractMean.comp`, `IsAbstractMean.comp`

## Formalization notes

None in the definitions and basic properties formalized in this module.
-/

public section

open Filter Real Set MeasureTheory PaperLib
open scoped Topology Interval NNReal

namespace Papers.arxiv_2203_14344

/-! ### 1. Axiomatic Binary Means and Complementary Means -/

section AbstractMean

/-- Axiomatic binary mean on $[0, \infty)^2$: internality, unbiasedness (idempotency),
positive homogeneity of degree $1$, and monotonicity in both arguments. Symmetry is not
required. -/
structure IsAbstractMean (M : ℝ → ℝ → ℝ) : Prop where
  /-- Internality: $\min(x, y) \le M(x, y) \le \max(x, y)$ for $x, y \ge 0$. -/
  internality : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → min x y ≤ M x y ∧ M x y ≤ max x y
  /-- Unbiasedness: $M(x, x) = x$ for $x \ge 0$. -/
  unbiased : ∀ ⦃x : ℝ⦄, 0 ≤ x → M x x = x
  /-- Positive homogeneity: $M(a x, a y) = a M(x, y)$ for $a, x, y \ge 0$. -/
  homogeneous : ∀ ⦃a x y : ℝ⦄, 0 ≤ a → 0 ≤ x → 0 ≤ y → M (a * x) (a * y) = a * M x y
  /-- Monotonicity in the first argument on $[0, \infty)$. -/
  mono_left : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y → M x₁ y ≤ M x₂ y
  /-- Monotonicity in the second argument on $[0, \infty)$. -/
  mono_right : ∀ ⦃x y₁ y₂ : ℝ⦄, 0 ≤ x → 0 ≤ y₁ → y₁ ≤ y₂ → M x y₁ ≤ M x y₂

/-- Axiomatic binary mean on the positive quadrant $(0, \infty)^2$: internality, unbiasedness,
positive homogeneity, and monotonicity in both arguments. -/
structure IsPosAbstractMean (M : ℝ → ℝ → ℝ) : Prop where
  /-- Internality on $(0, \infty)^2$. -/
  internality : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → min x y ≤ M x y ∧ M x y ≤ max x y
  /-- Unbiasedness on $(0, \infty)$. -/
  unbiased : ∀ ⦃x : ℝ⦄, 0 < x → M x x = x
  /-- Positive homogeneity on $(0, \infty)^3$. -/
  homogeneous : ∀ ⦃a x y : ℝ⦄, 0 < a → 0 < x → 0 < y → M (a * x) (a * y) = a * M x y
  /-- Monotonicity in the first argument on $(0, \infty)$. -/
  mono_left : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → 0 < y → M x₁ y ≤ M x₂ y
  /-- Monotonicity in the second argument on $(0, \infty)$. -/
  mono_right : ∀ ⦃x y₁ y₂ : ℝ⦄, 0 < x → 0 < y₁ → y₁ ≤ y₂ → M x y₁ ≤ M x y₂

/-- Construct `IsAbstractMean` from unbiasedness, positive homogeneity, and monotonicity;
internality follows automatically. -/
theorem IsAbstractMean.of_unbiased_hom_mono {M : ℝ → ℝ → ℝ}
    (hunb : ∀ ⦃x : ℝ⦄, 0 ≤ x → M x x = x)
    (hhom : ∀ ⦃a x y : ℝ⦄, 0 ≤ a → 0 ≤ x → 0 ≤ y → M (a * x) (a * y) = a * M x y)
    (hml : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y → M x₁ y ≤ M x₂ y)
    (hmr : ∀ ⦃x y₁ y₂ : ℝ⦄, 0 ≤ x → 0 ≤ y₁ → y₁ ≤ y₂ → M x y₁ ≤ M x y₂) :
    IsAbstractMean M where
  internality x y hx hy := by
    constructor
    · calc min x y = M (min x y) (min x y) := (hunb (le_min hx hy)).symm
        _ ≤ M x (min x y) := hml (le_min hx hy) (min_le_left x y) (le_min hx hy)
        _ ≤ M x y := hmr hx (le_min hx hy) (min_le_right x y)
    · calc M x y ≤ M (max x y) y := hml hx (le_max_left x y) hy
        _ ≤ M (max x y) (max x y) := hmr (le_trans hx (le_max_left x y)) hy (le_max_right x y)
        _ = max x y := hunb (le_trans hx (le_max_left x y))
  unbiased := hunb
  homogeneous := hhom
  mono_left := hml
  mono_right := hmr

/-- Construct `IsPosAbstractMean` from unbiasedness, positive homogeneity, and monotonicity on
$(0, \infty)^2$. -/
theorem IsPosAbstractMean.of_unbiased_hom_mono {M : ℝ → ℝ → ℝ}
    (hunb : ∀ ⦃x : ℝ⦄, 0 < x → M x x = x)
    (hhom : ∀ ⦃a x y : ℝ⦄, 0 < a → 0 < x → 0 < y → M (a * x) (a * y) = a * M x y)
    (hml : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → 0 < y → M x₁ y ≤ M x₂ y)
    (hmr : ∀ ⦃x y₁ y₂ : ℝ⦄, 0 < x → 0 < y₁ → y₁ ≤ y₂ → M x y₁ ≤ M x y₂) :
    IsPosAbstractMean M where
  internality x y hx hy := by
    constructor
    · calc min x y = M (min x y) (min x y) := (hunb (lt_min hx hy)).symm
        _ ≤ M x (min x y) := hml (lt_min hx hy) (min_le_left x y) (lt_min hx hy)
        _ ≤ M x y := hmr hx (lt_min hx hy) (min_le_right x y)
    · calc M x y ≤ M (max x y) y := hml hx (le_max_left x y) hy
        _ ≤ M (max x y) (max x y) := hmr (lt_of_lt_of_le hx (le_max_left x y)) hy (le_max_right x y)
        _ = max x y := hunb (lt_of_lt_of_le hx (le_max_left x y))
  unbiased := hunb
  homogeneous := hhom
  mono_left := hml
  mono_right := hmr

/-- Every abstract mean on $[0, \infty)^2$ restricts to a positive abstract mean on
$(0, \infty)^2$. -/
theorem IsAbstractMean.toPosAbstractMean {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M) :
    IsPosAbstractMean M where
  internality _ _ hx hy := hM.internality hx.le hy.le
  unbiased _ hx := hM.unbiased hx.le
  homogeneous _ _ _ ha hx hy := hM.homogeneous ha.le hx.le hy.le
  mono_left _ _ _ hx₁ hle hy := hM.mono_left hx₁.le hle hy.le
  mono_right _ _ _ hx hy₁ hle := hM.mono_right hx.le hy₁.le hle

theorem IsAbstractMean.nonneg {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ M x y :=
  le_trans (le_min hx hy) (hM.internality hx hy).1

theorem IsPosAbstractMean.pos {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : 0 < M x y :=
  lt_of_lt_of_le (lt_min hx hy) (hM.internality hx hy).1

theorem IsPosAbstractMean.mono {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) : M x₁ y₁ ≤ M x₂ y₂ :=
  le_trans (hM.mono_left hx₁ hx hy₁) (hM.mono_right (lt_of_lt_of_le hx₁ hx) hy₁ hy)

theorem IsAbstractMean.mono {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) : M x₁ y₁ ≤ M x₂ y₂ :=
  le_trans (hM.mono_left hx₁ hx hy₁) (hM.mono_right (le_trans hx₁ hx) hy₁ hy)

/-- The complementary (conjugate) mean $M^*(x, y) = \frac{xy}{M(x, y)}$ of a binary mean $M$. -/
noncomputable def complementaryMean (M : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  x * y / M x y

theorem complementaryMean_def (M : ℝ → ℝ → ℝ) (x y : ℝ) :
    complementaryMean M x y = x * y / M x y := by rfl

/-- Product identity $M(x, y) M^*(x, y) = xy$ on $(0, \infty)^2$. -/
theorem IsPosAbstractMean.mul_complementaryMean {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : M x y * complementaryMean M x y = x * y := by
  rw [complementaryMean_def, mul_div_cancel₀ _ (hM.pos hx hy).ne']

/-- Product identity $M(x, y) M^*(x, y) = xy$ on $[0, \infty)^2$ for an abstract mean. -/
theorem IsAbstractMean.mul_complementaryMean {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : M x y * complementaryMean M x y = x * y := by
  by_cases h0 : M x y = 0
  · have hmin : min x y = 0 := le_antisymm (h0 ▸ (hM.internality hx hy).1) (le_min hx hy)
    rcases min_choice x y with h | h
    · rw [h] at hmin; simp [hmin, complementaryMean_def]
    · rw [h] at hmin; simp [hmin, complementaryMean_def]
  · rw [complementaryMean_def, mul_div_cancel₀ _ h0]

theorem IsAbstractMean.complementaryMean_nonneg {M : ℝ → ℝ → ℝ} (hM : IsAbstractMean M)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ complementaryMean M x y :=
  div_nonneg (mul_nonneg hx hy) (hM.nonneg hx hy)

/-- Involution law $(M^*)^* = M$ on $(0, \infty)^2$. -/
theorem IsPosAbstractMean.complementaryMean_involutive {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    complementaryMean (complementaryMean M) x y = M x y := by
  have hpos := hM.pos hx hy
  rw [complementaryMean_def, complementaryMean_def, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ (mul_pos hx hy).ne']

/-- The complementary mean $M^*$ of a positive abstract mean is again a positive abstract mean. -/
theorem IsPosAbstractMean.complementary {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M) :
    IsPosAbstractMean (complementaryMean M) := by
  refine IsPosAbstractMean.of_unbiased_hom_mono ?_ ?_ ?_ ?_
  · intro x hx
    rw [complementaryMean_def, hM.unbiased hx, mul_div_cancel_right₀ _ hx.ne']
  · intro a x y ha hx hy
    rw [complementaryMean_def, complementaryMean_def, hM.homogeneous ha hx hy]
    field_simp [ha.ne', (hM.pos hx hy).ne']
  · intro x₁ x₂ y hx₁ hle hy
    have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hle
    have h1 : M x₁ y = x₁ * M 1 (y / x₁) := by
      rw [← hM.homogeneous hx₁ zero_lt_one (div_pos hy hx₁), mul_one, mul_div_cancel₀ _ hx₁.ne']
    have h2 : M x₂ y = x₂ * M 1 (y / x₂) := by
      rw [← hM.homogeneous hx₂ zero_lt_one (div_pos hy hx₂), mul_one, mul_div_cancel₀ _ hx₂.ne']
    rw [complementaryMean_def, complementaryMean_def, h1, h2,
      mul_div_mul_left _ _ hx₁.ne', mul_div_mul_left _ _ hx₂.ne']
    have hdiv : y / x₂ ≤ y / x₁ := div_le_div_of_nonneg_left hy.le hx₁ hle
    have hm : M 1 (y / x₂) ≤ M 1 (y / x₁) :=
      hM.mono_right zero_lt_one (div_pos hy hx₂) hdiv
    exact div_le_div_of_nonneg_left hy.le (hM.pos zero_lt_one (div_pos hy hx₂)) hm
  · intro x y₁ y₂ hx hy₁ hle
    have hy₂ : 0 < y₂ := lt_of_lt_of_le hy₁ hle
    have h1 : M x y₁ = y₁ * M (x / y₁) 1 := by
      rw [← hM.homogeneous hy₁ (div_pos hx hy₁) zero_lt_one, mul_one, mul_div_cancel₀ _ hy₁.ne']
    have h2 : M x y₂ = y₂ * M (x / y₂) 1 := by
      rw [← hM.homogeneous hy₂ (div_pos hx hy₂) zero_lt_one, mul_one, mul_div_cancel₀ _ hy₂.ne']
    rw [complementaryMean_def, complementaryMean_def, h1, h2,
      mul_comm x y₁, mul_comm x y₂,
      mul_div_mul_left _ _ hy₁.ne', mul_div_mul_left _ _ hy₂.ne']
    have hdiv : x / y₂ ≤ x / y₁ := div_le_div_of_nonneg_left hx.le hy₁ hle
    have hm : M (x / y₂) 1 ≤ M (x / y₁) 1 :=
      hM.mono_left (div_pos hx hy₂) hdiv zero_lt_one
    exact div_le_div_of_nonneg_left hx.le (hM.pos (div_pos hx hy₂) zero_lt_one) hm

/-- Composition of positive abstract means is again a positive abstract mean. -/
theorem IsPosAbstractMean.comp {M N₁ N₂ : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M)
    (hN₁ : IsPosAbstractMean N₁) (hN₂ : IsPosAbstractMean N₂) :
    IsPosAbstractMean (fun x y ↦ M (N₁ x y) (N₂ x y)) := by
  refine IsPosAbstractMean.of_unbiased_hom_mono ?_ ?_ ?_ ?_
  · intro x hx; rw [hN₁.unbiased hx, hN₂.unbiased hx, hM.unbiased hx]
  · intro a x y ha hx hy
    rw [hN₁.homogeneous ha hx hy, hN₂.homogeneous ha hx hy,
      hM.homogeneous ha (hN₁.pos hx hy) (hN₂.pos hx hy)]
  · intro x₁ x₂ y hx₁ hle hy
    exact hM.mono (hN₁.pos hx₁ hy) (hN₁.mono_left hx₁ hle hy)
      (hN₂.pos hx₁ hy) (hN₂.mono_left hx₁ hle hy)
  · intro x y₁ y₂ hx hy₁ hle
    exact hM.mono (hN₁.pos hx hy₁) (hN₁.mono_right hx hy₁ hle)
      (hN₂.pos hx hy₁) (hN₂.mono_right hx hy₁ hle)

/-- Composition of abstract means on $[0, \infty)^2$ is again an abstract mean. -/
theorem IsAbstractMean.comp {M N₁ N₂ : ℝ → ℝ → ℝ} (hM : IsAbstractMean M)
    (hN₁ : IsAbstractMean N₁) (hN₂ : IsAbstractMean N₂) :
    IsAbstractMean (fun x y ↦ M (N₁ x y) (N₂ x y)) := by
  refine IsAbstractMean.of_unbiased_hom_mono ?_ ?_ ?_ ?_
  · intro x hx; rw [hN₁.unbiased hx, hN₂.unbiased hx, hM.unbiased hx]
  · intro a x y ha hx hy
    rw [hN₁.homogeneous ha hx hy, hN₂.homogeneous ha hx hy,
      hM.homogeneous ha (hN₁.nonneg hx hy) (hN₂.nonneg hx hy)]
  · intro x₁ x₂ y hx₁ hle hy
    exact hM.mono (hN₁.nonneg hx₁ hy) (hN₁.mono_left hx₁ hle hy)
      (hN₂.nonneg hx₁ hy) (hN₂.mono_left hx₁ hle hy)
  · intro x y₁ y₂ hx hy₁ hle
    exact hM.mono (hN₁.nonneg hx hy₁) (hN₁.mono_right hx hy₁ hle)
      (hN₂.nonneg hx hy₁) (hN₂.mono_right hx hy₁ hle)

end AbstractMean

/-! ### 2. Classical Named Means -/

section ClassicalMeans

/-- Arithmetic mean $A(x, y) = \frac{x + y}{2}$. -/
noncomputable def arithMean (x y : ℝ) : ℝ := (x + y) / 2

/-- Geometric mean $G(x, y) = \sqrt{xy}$. -/
noncomputable def geomMean (x y : ℝ) : ℝ := Real.sqrt (x * y)

/-- Quadratic (root-mean-square) mean $Q(x, y) = \sqrt{\frac{x^2 + y^2}{2}}$. -/
noncomputable def quadMean (x y : ℝ) : ℝ := Real.sqrt ((x ^ 2 + y ^ 2) / 2)

/-- Semi-quadratic (power $1/2$) mean $S(x, y) = \left(\frac{\sqrt{x} + \sqrt{y}}{2}\right)^2$. -/
noncomputable def semiQuadMean (x y : ℝ) : ℝ := ((Real.sqrt x + Real.sqrt y) / 2) ^ 2

/-- Harmonic mean $H(x, y) = \frac{2xy}{x + y}$. -/
noncomputable def harmMean (x y : ℝ) : ℝ := 2 * x * y / (x + y)

theorem arithMean_def (x y : ℝ) : arithMean x y = (x + y) / 2 := by rfl
theorem geomMean_def (x y : ℝ) : geomMean x y = Real.sqrt (x * y) := by rfl
theorem quadMean_def (x y : ℝ) : quadMean x y = Real.sqrt ((x ^ 2 + y ^ 2) / 2) := by rfl
theorem semiQuadMean_def (x y : ℝ) :
    semiQuadMean x y = ((Real.sqrt x + Real.sqrt y) / 2) ^ 2 := by rfl
theorem harmMean_def (x y : ℝ) : harmMean x y = 2 * x * y / (x + y) := by rfl

theorem isAbstractMean_arithMean : IsAbstractMean arithMean := by
  refine IsAbstractMean.of_unbiased_hom_mono ?_ ?_ ?_ ?_
  · intro x _; rw [arithMean_def]; ring
  · intro a x y _ _ _; rw [arithMean_def, arithMean_def]; ring
  · intro x₁ x₂ y _ hle _; rw [arithMean_def, arithMean_def]; linarith
  · intro x y₁ y₂ _ _ hle; rw [arithMean_def, arithMean_def]; linarith

theorem isAbstractMean_geomMean : IsAbstractMean geomMean := by
  refine IsAbstractMean.of_unbiased_hom_mono ?_ ?_ ?_ ?_
  · intro x hx; rw [geomMean_def, Real.sqrt_mul_self hx]
  · intro a x y ha hx hy
    rw [geomMean_def, geomMean_def,
      show a * x * (a * y) = a ^ 2 * (x * y) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  · intro x₁ x₂ y _ hle hy
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle hy)
  · intro x y₁ y₂ hx _ hle
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hx)

theorem isAbstractMean_quadMean : IsAbstractMean quadMean := by
  refine IsAbstractMean.of_unbiased_hom_mono ?_ ?_ ?_ ?_
  · intro x hx
    rw [quadMean_def, show (x ^ 2 + x ^ 2) / 2 = x ^ 2 by ring, Real.sqrt_sq hx]
  · intro a x y ha _ _
    rw [quadMean_def, quadMean_def,
      show ((a * x) ^ 2 + (a * y) ^ 2) / 2 = a ^ 2 * ((x ^ 2 + y ^ 2) / 2) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  · intro x₁ x₂ y hx₁ hle _
    exact Real.sqrt_le_sqrt (by nlinarith)
  · intro x y₁ y₂ _ hy₁ hle
    exact Real.sqrt_le_sqrt (by nlinarith)

theorem isAbstractMean_semiQuadMean : IsAbstractMean semiQuadMean := by
  refine IsAbstractMean.of_unbiased_hom_mono ?_ ?_ ?_ ?_
  · intro x hx
    rw [semiQuadMean_def, show (Real.sqrt x + Real.sqrt x) / 2 = Real.sqrt x by ring,
      Real.sq_sqrt hx]
  · intro a x y ha _ _
    rw [semiQuadMean_def, semiQuadMean_def, Real.sqrt_mul ha, Real.sqrt_mul ha,
      show (Real.sqrt a * Real.sqrt x + Real.sqrt a * Real.sqrt y) / 2 =
        Real.sqrt a * ((Real.sqrt x + Real.sqrt y) / 2) by ring,
      mul_pow, Real.sq_sqrt ha]
  · intro x₁ x₂ y _ hle _
    have hs := Real.sqrt_le_sqrt hle
    have hnn : 0 ≤ (Real.sqrt x₁ + Real.sqrt y) / 2 := by positivity
    rw [semiQuadMean_def, semiQuadMean_def]
    nlinarith
  · intro x y₁ y₂ _ _ hle
    have hs := Real.sqrt_le_sqrt hle
    have hnn : 0 ≤ (Real.sqrt x + Real.sqrt y₁) / 2 := by positivity
    rw [semiQuadMean_def, semiQuadMean_def]
    nlinarith

theorem complementaryMean_arithMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    complementaryMean arithMean x y = harmMean x y := by
  rw [complementaryMean_def, arithMean_def, harmMean_def]
  field_simp [(add_pos hx hy).ne']

theorem isPosAbstractMean_harmMean : IsPosAbstractMean harmMean := by
  have h := isAbstractMean_arithMean.toPosAbstractMean.complementary
  refine IsPosAbstractMean.of_unbiased_hom_mono ?_ ?_ ?_ ?_
  · intro x hx; rw [← complementaryMean_arithMean hx hx]; exact h.unbiased hx
  · intro a x y ha hx hy
    rw [← complementaryMean_arithMean (mul_pos ha hx) (mul_pos ha hy),
      ← complementaryMean_arithMean hx hy]
    exact h.homogeneous ha hx hy
  · intro x₁ x₂ y hx₁ hle hy
    have hx₂ := lt_of_lt_of_le hx₁ hle
    rw [← complementaryMean_arithMean hx₁ hy, ← complementaryMean_arithMean hx₂ hy]
    exact h.mono_left hx₁ hle hy
  · intro x y₁ y₂ hx hy₁ hle
    have hy₂ := lt_of_lt_of_le hy₁ hle
    rw [← complementaryMean_arithMean hx hy₁, ← complementaryMean_arithMean hx hy₂]
    exact h.mono_right hx hy₁ hle

theorem isAbstractMean_min : IsAbstractMean min := by
  refine IsAbstractMean.of_unbiased_hom_mono (fun _ _ ↦ min_self _) ?_ ?_ ?_
  · intro a x y ha _ _; exact (mul_min_of_nonneg x y ha).symm
  · intro x₁ x₂ y _ hle _; exact min_le_min_right y hle
  · intro x y₁ y₂ _ _ hle; exact min_le_min_left x hle

theorem isAbstractMean_max : IsAbstractMean max := by
  refine IsAbstractMean.of_unbiased_hom_mono (fun _ _ ↦ max_self _) ?_ ?_ ?_
  · intro a x y ha _ _; exact (mul_max_of_nonneg x y ha).symm
  · intro x₁ x₂ y _ hle _; exact max_le_max_right y hle
  · intro x y₁ y₂ _ _ hle; exact max_le_max_left x hle

end ClassicalMeans

/-! ### 3. Power Mean Scale $M_\alpha$ -/

section PowerMean

/-- The binary power mean $M_\alpha(x, y)$ of order $\alpha \in [-\infty, +\infty]$, defined via
canonical `Real.powerMean`: $M_{-\infty} = \min$, $M_{+\infty} = \max$, $M_0 = \sqrt{xy}$, and
$M_\alpha(x, y) = \left(\frac{x^\alpha + y^\alpha}{2}\right)^{1/\alpha}$ for finite
$\alpha \neq 0$. -/
noncomputable def powerMean (α : EReal) (x y : ℝ) : ℝ :=
  Real.powerMean α (by norm_num : 0 < 2) ![x, y]

theorem powerMean_def (α : EReal) (x y : ℝ) :
    powerMean α x y = Real.powerMean α (by norm_num : 0 < 2) ![x, y] := by rfl

@[simp] theorem powerMean_bot (x y : ℝ) : powerMean ⊥ x y = min x y := by
  rw [powerMean_def, Real.powerMean_bot]
  refine le_antisymm (le_min (Finset.inf'_le ![x, y] (Finset.mem_univ 0))
    (Finset.inf'_le ![x, y] (Finset.mem_univ 1))) (Finset.le_inf' _ _ fun i _ ↦ ?_)
  fin_cases i <;> first | exact min_le_left x y | exact min_le_right x y

@[simp] theorem powerMean_top (x y : ℝ) : powerMean ⊤ x y = max x y := by
  rw [powerMean_def, Real.powerMean_top]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
    (max_le (Finset.le_sup' (f := ![x, y]) (Finset.mem_univ 0))
      (Finset.le_sup' (f := ![x, y]) (Finset.mem_univ 1)))
  fin_cases i <;> first | exact le_max_left x y | exact le_max_right x y

@[simp] theorem powerMean_zero (x y : ℝ) : powerMean (0 : EReal) x y = Real.sqrt (x * y) := by
  rw [powerMean_def, Real.powerMean_zero, Fin.prod_univ_two]
  simp [Real.sqrt_eq_rpow]

theorem powerMean_coe_of_ne_zero {p : ℝ} (hp : p ≠ 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    powerMean (p : ℝ) x y = ((x ^ p + y ^ p) / 2) ^ (1 / p) := by
  rw [powerMean_def, Real.powerMean_coe_of_pos hp (by norm_num) (Fin.forall_fin_two.mpr ⟨hx, hy⟩),
    Fin.sum_univ_two]
  simp [div_eq_inv_mul]

theorem powerMean_coe_of_pos_order {p : ℝ} (hp : 0 < p) (x y : ℝ) :
    powerMean (p : ℝ) x y = ((x ^ p + y ^ p) / 2) ^ (1 / p) := by
  rw [powerMean_def, Real.powerMean_coe_of_pos_order hp (by norm_num) ![x, y], Fin.sum_univ_two]
  simp [div_eq_inv_mul]

theorem powerMean_one (x y : ℝ) :
    powerMean (1 : ℝ) x y = arithMean x y := by
  have h1 : ((1 : ℝ) : EReal) = 1 := rfl
  rw [powerMean_def, h1, Real.powerMean_one, Fin.sum_univ_two, arithMean_def]
  simp [div_eq_inv_mul]

theorem powerMean_two (x y : ℝ) :
    powerMean (2 : ℝ) x y = quadMean x y := by
  rw [powerMean_coe_of_pos_order (by norm_num), quadMean_def, Real.sqrt_eq_rpow]
  norm_num

theorem powerMean_one_half (x y : ℝ) :
    powerMean ((1 / 2 : ℝ) : ℝ) x y = semiQuadMean x y := by
  rw [powerMean_coe_of_pos_order (by norm_num), semiQuadMean_def,
    show (1 : ℝ) / (1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

theorem powerMean_neg_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    powerMean (-1 : ℝ) x y = harmMean x y := by
  have hm1 : ((-1 : ℝ) : EReal) = -1 := rfl
  rw [powerMean_def, hm1, Real.powerMean_neg_one (by norm_num) (Fin.forall_fin_two.mpr ⟨hx, hy⟩),
    Fin.sum_univ_two, harmMean_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  field_simp [hx.ne', hy.ne', (add_pos hx hy).ne']
  ring

theorem powerMean_comm (α : EReal) (x y : ℝ) : powerMean α x y = powerMean α y x := by
  cases α with
  | bot => simp [min_comm]
  | top => simp [max_comm]
  | coe p =>
    by_cases hp : p = 0
    · subst hp; rw [EReal.coe_zero, powerMean_zero, powerMean_zero, mul_comm]
    · rw [powerMean_def, powerMean_def, Real.powerMean_coe_ne_zero hp,
        Real.powerMean_coe_ne_zero hp]
      have hex : (∃ i : Fin 2, ![x, y] i ≤ 0) ↔ (∃ i : Fin 2, ![y, x] i ≤ 0) := by
        simp [Fin.exists_fin_two, or_comm]
      simp only [hex, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_comm]

theorem powerMean_self (α : EReal) {x : ℝ} (hx : 0 < x) : powerMean α x x = x := by
  have hconst : (![x, x] : Fin 2 → ℝ) = fun _ ↦ x := by ext i; fin_cases i <;> rfl
  rw [powerMean_def, hconst, Real.powerMean_const α (by norm_num) hx.le]

theorem powerMean_pos (α : EReal) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < powerMean α x y :=
  Real.powerMean_pos α (by norm_num) (Fin.forall_fin_two.mpr ⟨hx, hy⟩)

theorem powerMean_isPosAbstractMean (α : EReal) : IsPosAbstractMean (powerMean α) := by
  refine IsPosAbstractMean.of_unbiased_hom_mono (fun _ hx ↦ powerMean_self α hx) ?_ ?_ ?_
  · intro a x y ha hx hy
    have hsmul : (![a * x, a * y] : Fin 2 → ℝ) = fun i ↦ a * ![x, y] i := by
      ext i; fin_cases i <;> rfl
    rw [powerMean_def, powerMean_def, hsmul]
    exact Real.powerMean_smul α (by norm_num) ha (Fin.forall_fin_two.mpr ⟨hx.le, hy.le⟩)
  · intro x₁ x₂ y hx₁ hle hy
    have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hle
    cases α with
    | bot => rw [powerMean_bot, powerMean_bot]; exact min_le_min_right y hle
    | top => rw [powerMean_top, powerMean_top]; exact max_le_max_right y hle
    | coe p =>
      by_cases hp : p = 0
      · subst hp
        rw [EReal.coe_zero, powerMean_zero, powerMean_zero]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle hy.le)
      · rw [powerMean_coe_of_ne_zero hp hx₁ hy, powerMean_coe_of_ne_zero hp hx₂ hy]
        rcases lt_or_gt_of_ne hp with hneg | hpos
        · have hr : x₂ ^ p ≤ x₁ ^ p := Real.rpow_le_rpow_of_nonpos hx₁ hle hneg.le
          have hpos2 : 0 < (x₂ ^ p + y ^ p) / 2 :=
            div_pos (add_pos (Real.rpow_pos_of_pos hx₂ p) (Real.rpow_pos_of_pos hy p)) two_pos
          exact Real.rpow_le_rpow_of_nonpos hpos2 (by linarith) (one_div_neg.mpr hneg).le
        · have hr : x₁ ^ p ≤ x₂ ^ p := Real.rpow_le_rpow hx₁.le hle hpos.le
          have hnn1 : 0 ≤ (x₁ ^ p + y ^ p) / 2 :=
            div_nonneg (add_nonneg (Real.rpow_pos_of_pos hx₁ p).le
              (Real.rpow_pos_of_pos hy p).le) zero_le_two
          exact Real.rpow_le_rpow hnn1 (by linarith) (one_div_pos.mpr hpos).le
  · intro x y₁ y₂ hx hy₁ hle
    have hy₂ : 0 < y₂ := lt_of_lt_of_le hy₁ hle
    rw [powerMean_comm _ x y₁, powerMean_comm _ x y₂]
    cases α with
    | bot => rw [powerMean_bot, powerMean_bot]; exact min_le_min_right x hle
    | top => rw [powerMean_top, powerMean_top]; exact max_le_max_right x hle
    | coe p =>
      by_cases hp : p = 0
      · subst hp
        rw [EReal.coe_zero, powerMean_zero, powerMean_zero]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle hx.le)
      · rw [powerMean_coe_of_ne_zero hp hy₁ hx, powerMean_coe_of_ne_zero hp hy₂ hx]
        rcases lt_or_gt_of_ne hp with hneg | hpos
        · have hr : y₂ ^ p ≤ y₁ ^ p := Real.rpow_le_rpow_of_nonpos hy₁ hle hneg.le
          have hpos2 : 0 < (y₂ ^ p + x ^ p) / 2 :=
            div_pos (add_pos (Real.rpow_pos_of_pos hy₂ p) (Real.rpow_pos_of_pos hx p)) two_pos
          exact Real.rpow_le_rpow_of_nonpos hpos2 (by linarith) (one_div_neg.mpr hneg).le
        · have hr : y₁ ^ p ≤ y₂ ^ p := Real.rpow_le_rpow hy₁.le hle hpos.le
          have hnn1 : 0 ≤ (y₁ ^ p + x ^ p) / 2 :=
            div_nonneg (add_nonneg (Real.rpow_pos_of_pos hy₁ p).le
              (Real.rpow_pos_of_pos hx p).le) zero_le_two
          exact Real.rpow_le_rpow hnn1 (by linarith) (one_div_pos.mpr hpos).le

/-- Complementary mean of a power mean: $(M_\alpha)^* = M_{-\alpha}$ on $(0, \infty)^2$. -/
theorem complementaryMean_powerMean (α : EReal) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    complementaryMean (powerMean α) x y = powerMean (-α) x y := by
  have ha : ∀ i : Fin 2, 0 < ![x, y] i := Fin.forall_fin_two.mpr ⟨hx, hy⟩
  have hinv : (fun i : Fin 2 ↦ (![x, y] i)⁻¹) = ![x⁻¹, y⁻¹] := by
    ext i; fin_cases i <;> rfl
  have hsmul : (fun i : Fin 2 ↦ (x * y) * ![x⁻¹, y⁻¹] i) = ![y, x] := by
    ext i; fin_cases i <;> dsimp <;> field_simp [hx.ne', hy.ne']
  rw [complementaryMean_def, div_eq_mul_inv, powerMean_def,
    ← Real.powerMean_inv α (by norm_num) ha, hinv,
    ← Real.powerMean_smul (-α) (by norm_num) (mul_pos hx hy)
      (Fin.forall_fin_two.mpr ⟨(inv_pos.mpr hx).le, (inv_pos.mpr hy).le⟩),
    hsmul, ← powerMean_def, powerMean_comm]

/-- Monotonicity of the power mean scale $M_\alpha(x, y)$ in the order
$\alpha \in [-\infty, +\infty]$. -/
theorem powerMean_mono_order {α β : EReal} (hαβ : α ≤ β) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    powerMean α x y ≤ powerMean β x y :=
  Real.powerMean_le_powerMean hαβ (by norm_num) (Fin.forall_fin_two.mpr ⟨hx, hy⟩)

/-- Limit of finite power means as $\alpha \to 0$: $\lim_{\alpha \to 0} M_\alpha(x, y) =
\sqrt{xy}$. -/
theorem tendsto_powerMean_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun p : ℝ ↦ powerMean (p : ℝ) x y) (𝓝 0) (𝓝 (Real.sqrt (x * y))) := by
  have ha : ∀ i : Fin 2, 0 < ![x, y] i := Fin.forall_fin_two.mpr ⟨hx, hy⟩
  have h := Real.tendsto_powerMean_zero (by norm_num : 0 < 2) ha
  rwa [← powerMean_def, powerMean_zero] at h

/-- Limit of power means as $\alpha \to +\infty$: $\lim_{\alpha \to +\infty} M_\alpha(x, y) =
\max(x, y)$. -/
theorem tendsto_powerMean_atTop {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun p : ℝ ↦ powerMean (p : ℝ) x y) atTop (𝓝 (max x y)) := by
  have ha : ∀ i : Fin 2, 0 < ![x, y] i := Fin.forall_fin_two.mpr ⟨hx, hy⟩
  have h := Real.tendsto_powerMean_top (by norm_num : 0 < 2) ha
  rwa [← powerMean_def, powerMean_top] at h

/-- Limit of power means as $\alpha \to -\infty$: $\lim_{\alpha \to -\infty} M_\alpha(x, y) =
\min(x, y)$. -/
theorem tendsto_powerMean_atBot {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun p : ℝ ↦ powerMean (p : ℝ) x y) atBot (𝓝 (min x y)) := by
  have ha : ∀ i : Fin 2, 0 < ![x, y] i := Fin.forall_fin_two.mpr ⟨hx, hy⟩
  have h := Real.tendsto_powerMean_bot (by norm_num : 0 < 2) ha
  rwa [← powerMean_def, powerMean_bot] at h

/-- Addition in terms of the arithmetic power mean: $x + y = 2 M_1(x, y)$. -/
theorem add_eq_two_mul_powerMean_one (x y : ℝ) :
    x + y = 2 * powerMean (1 : EReal) x y := by
  have h1 : (1 : EReal) = ((1 : ℝ) : EReal) := rfl
  rw [h1, powerMean_one, arithMean_def]
  ring

/-- Multiplication in terms of the geometric power mean: $x y = (M_0(x, y))^2$ for $x, y \ge 0$. -/
theorem mul_eq_sq_powerMean_zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y = powerMean (0 : EReal) x y ^ 2 := by
  rw [powerMean_zero, Real.sq_sqrt (mul_nonneg hx hy)]

end PowerMean

/-! ### 4. Tibor Rado Means $R_\beta$ (Built on `Real.stolarskyMean`) -/

section RadoMean

/-- Tibor Rado's one-parameter mean $R_\beta(x, y)$ for $\beta \in [-\infty, +\infty]$,
defined directly via canonical `Real.stolarskyMean (β + 1) x y` for finite $\beta \in \mathbb{R}$,
with $R_{-\infty} = \min$ and $R_{+\infty} = \max$. -/
noncomputable def radoMean (β : EReal) (x y : ℝ) : ℝ :=
  match β with
  | ⊥ => min x y
  | ⊤ => max x y
  | (p : ℝ) => Real.stolarskyMean (p + 1) x y

theorem radoMean_def (β : EReal) (x y : ℝ) :
    radoMean β x y =
      match β with
      | ⊥ => min x y
      | ⊤ => max x y
      | (p : ℝ) => Real.stolarskyMean (p + 1) x y := by rfl

@[simp] theorem radoMean_bot (x y : ℝ) : radoMean ⊥ x y = min x y := by rfl
@[simp] theorem radoMean_top (x y : ℝ) : radoMean ⊤ x y = max x y := by rfl
@[simp] theorem radoMean_coe (p : ℝ) (x y : ℝ) :
    radoMean (p : ℝ) x y = Real.stolarskyMean (p + 1) x y := by rfl

theorem radoMean_neg_one (x y : ℝ) :
    radoMean ((-1 : ℝ) : EReal) x y = Real.logarithmicMean x y := by
  rw [radoMean_coe]
  norm_num

private lemma stolarskyMean_one_eq (x y : ℝ) :
    Real.stolarskyMean 1 x y = Real.identricMean x y := by
  by_cases hpos : 0 < x ∧ 0 < y
  · by_cases hxy : x = y <;>
      simp [Real.stolarskyMean_def, Real.identricMean_def, hpos, hxy]
  · simp [Real.stolarskyMean_def, Real.identricMean_def, hpos]

private lemma stolarskyMean_self (α : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.stolarskyMean α x x = x := by
  simp [Real.stolarskyMean_def, hx]

private lemma identricMean_self {x : ℝ} (hx : 0 < x) :
    Real.identricMean x x = x := by
  simp [Real.identricMean_def, hx]

theorem radoMean_zero (x y : ℝ) : radoMean (0 : EReal) x y = Real.identricMean x y := by
  rw [← EReal.coe_zero, radoMean_coe, zero_add]
  exact stolarskyMean_one_eq x y

theorem radoMean_neg_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    radoMean ((-2 : ℝ) : EReal) x y = powerMean (0 : EReal) x y := by
  rw [radoMean_coe, show (-2 : ℝ) + 1 = -1 by norm_num, Real.stolarskyMean_neg_one hx hy,
    powerMean_zero]

theorem radoMean_neg_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    radoMean ((-1 / 2 : ℝ) : EReal) x y = powerMean ((1 / 2 : ℝ) : EReal) x y := by
  rw [radoMean_coe, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Real.stolarskyMean_one_half hx hy, powerMean_one_half, semiQuadMean_def]

theorem radoMean_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    radoMean ((1 : ℝ) : EReal) x y = powerMean ((1 : ℝ) : EReal) x y := by
  rw [radoMean_coe, show (1 : ℝ) + 1 = 2 by norm_num,
    Real.stolarskyMean_two hx hy, powerMean_one, arithMean_def]

/-- Heron mean identity: $R_2(x, y) = \sqrt{\frac{x^2 + x y + y^2}{3}}$ for $x, y > 0$. -/
theorem radoMean_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    radoMean (2 : ℝ) x y = Real.sqrt ((x ^ 2 + x * y + y ^ 2) / 3) := by
  rw [radoMean_coe, show (2 : ℝ) + 1 = 3 by norm_num]
  by_cases hxy : x = y
  · subst hxy
    rw [stolarskyMean_self 3 hx,
      show (x ^ 2 + x * x + x ^ 2) / 3 = x ^ 2 by ring, Real.sqrt_sq hx.le]
  · rw [Real.stolarskyMean_of_pos_ne (by norm_num) (by norm_num) hx hy hxy,
      show (1 : ℝ) / (3 - 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    congr 1
    norm_cast
    have hdiff : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    field_simp [hdiff]
    ring

theorem radoMean_comm (β : EReal) (x y : ℝ) : radoMean β x y = radoMean β y x := by
  cases β with
  | bot => exact min_comm x y
  | top => exact max_comm x y
  | coe p => exact Real.stolarskyMean_comm (p + 1) x y

theorem radoMean_pos (β : EReal) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < radoMean β x y := by
  cases β with
  | bot => exact lt_min hx hy
  | top => exact lt_of_lt_of_le hx (le_max_left x y)
  | coe p => exact Real.stolarskyMean_pos (p + 1) hx hy

theorem radoMean_isPosAbstractMean (β : EReal) : IsPosAbstractMean (radoMean β) := by
  cases β with
  | bot => exact isAbstractMean_min.toPosAbstractMean
  | top => exact isAbstractMean_max.toPosAbstractMean
  | coe p =>
    refine IsPosAbstractMean.of_unbiased_hom_mono ?_ ?_ ?_ ?_
    · intro x hx; exact stolarskyMean_self (p + 1) hx
    · intro a x y ha _ _; exact Real.stolarskyMean_smul ha.le
    · intro x₁ x₂ y hx₁ hle hy
      exact Real.stolarskyMean_mono (p + 1) hx₁.le hy.le hle le_rfl
    · intro x y₁ y₂ hx hy₁ hle
      exact Real.stolarskyMean_mono (p + 1) hx.le hy₁.le le_rfl hle

/-- Complementary mean identity for any homogeneous symmetric positive mean (in particular
$R_\beta^*(x, y) = 1 / R_\beta(1/x, 1/y)$). -/
theorem complementaryMean_radoMean (β : EReal) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    complementaryMean (radoMean β) x y = 1 / radoMean β x⁻¹ y⁻¹ := by
  have hM := radoMean_isPosAbstractMean β
  have h1 : radoMean β x⁻¹ y⁻¹ = (x * y)⁻¹ * radoMean β y x := by
    rw [← hM.homogeneous (inv_pos.mpr (mul_pos hx hy)) hy hx]
    congr 1 <;> field_simp [hx.ne', hy.ne']
  rw [complementaryMean_def, h1, radoMean_comm β y x, one_div, mul_inv, inv_inv,
    div_eq_mul_inv]

/-- Integral representation of $R_\beta(x, y)$ for every finite $\beta \neq 0$, including
$\beta = -1$: $R_\beta(x, y) = \left(\int_0^1 ((1 - t)x + t y)^\beta\,dt\right)^{1/\beta}$. -/
theorem radoMean_eq_integral {β x y : ℝ} (hβ : β ≠ 0) (hx : 0 < x) (hy : 0 < y) :
    radoMean (β : ℝ) x y =
      (∫ t in (0 : ℝ)..1, ((1 - t) * x + t * y) ^ β) ^ (1 / β) := by
  by_cases hβ1 : β = -1
  · subst hβ1
    rw [radoMean_neg_one, show (1 : ℝ) / (-1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    by_cases hxy : x = y
    · subst hxy
      rw [Real.logarithmicMean_self hx.le]
      have hcon : (fun t : ℝ ↦ ((1 - t) * x + t * x) ^ (-1 : ℝ)) = fun _ ↦ x⁻¹ := by
        ext t; rw [show (1 - t) * x + t * x = x by ring, Real.rpow_neg_one]
      rw [hcon, intervalIntegral.integral_const, sub_zero, one_smul, inv_inv]
    · have hlin : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < (1 - t) * x + t * y := fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have h1 : 0 ≤ (1 - t) * x := mul_nonneg (by linarith [ht.2]) hx.le
        have h2 : 0 ≤ t * y := mul_nonneg ht.1 hy.le
        by_cases ht0 : t = 0
        · subst ht0; simpa
        · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          linarith [mul_pos htpos hy]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s ↦ Real.log ((1 - s) * x + s * y) / (y - x))
            (((1 - t) * x + t * y) ^ (-1 : ℝ)) t := by
        intro t ht
        have hpos := hlin t ht
        have haff : HasDerivAt (fun s ↦ (1 - s) * x + s * y) (y - x) t := by
          have h0 : HasDerivAt (fun s : ℝ ↦ (1 - s) * x + s * y) ((0 - 1) * x + 1 * y) t :=
            ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const x
              |>.add ((hasDerivAt_id t).mul_const y)
          convert h0 using 1; ring
        have hlog := (haff.log hpos.ne').div_const (y - x)
        convert hlog using 1
        rw [Real.rpow_neg_one]
        field_simp [sub_ne_zero.mpr (Ne.symm hxy), hpos.ne']
      have hint : IntervalIntegrable (fun t : ℝ ↦ ((1 - t) * x + t * y) ^ (-1 : ℝ))
          volume 0 1 := by
        refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
        have hpos := hlin t ht
        exact ((continuous_const.sub continuous_id |>.mul continuous_const |>.add
          (continuous_id.mul continuous_const)).continuousAt.rpow_const
            (Or.inl hpos.ne')).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
      rw [Real.logarithmicMean_of_pos_ne hx hy hxy, ← sub_div, inv_div,
        ← neg_sub x y, ← neg_sub (Real.log x) (Real.log y), neg_div_neg_eq]
  · have hα0 : β + 1 ≠ 0 := by intro h; exact hβ1 (by linarith)
    have hα1 : β + 1 ≠ 1 := by intro h; exact hβ (by linarith)
    rw [radoMean_coe, Real.stolarskyMean_eq_integral hα0 hα1 hx hy]
    simp [add_sub_cancel_right]

private lemma affine_pos_on_Icc {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < (1 - t) * x + t * y := by
  by_cases ht0 : t = 0
  · subst ht0; simpa
  · linarith [mul_nonneg (sub_nonneg.mpr ht.2) hx.le,
      mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hy]

private lemma integrableOn_affine_rpow (β : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ ((1 - t) * x + t * y) ^ β) (Ioc (0 : ℝ) 1) volume := by
  have hcont : ContinuousOn (fun t : ℝ ↦ ((1 - t) * x + t * y) ^ β) (Icc 0 1) := fun t ht ↦
    ((continuous_const.sub continuous_id |>.mul continuous_const |>.add
      (continuous_id.mul continuous_const)).continuousAt.rpow_const
        (Or.inl (affine_pos_on_Icc hx hy ht).ne')).continuousWithinAt
  exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self

private lemma integral_affine_rpow_pos (β : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < ∫ t in (0 : ℝ)..1, ((1 - t) * x + t * y) ^ β := by
  have hmin_pos : 0 < min x y := lt_min hx hy
  have hmax_pos : 0 < max x y := lt_of_lt_of_le hx (le_max_left x y)
  have hlow_pos : 0 < min ((min x y) ^ β) ((max x y) ^ β) :=
    lt_min (Real.rpow_pos_of_pos hmin_pos β) (Real.rpow_pos_of_pos hmax_pos β)
  have hle : ∀ t ∈ Icc (0 : ℝ) 1,
      min ((min x y) ^ β) ((max x y) ^ β) ≤ ((1 - t) * x + t * y) ^ β := by
    intro t ht
    have hge_min : min x y ≤ (1 - t) * x + t * y := by
      have h1 : (1 - t) * min x y ≤ (1 - t) * x :=
        mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.mpr ht.2)
      have h2 : t * min x y ≤ t * y :=
        mul_le_mul_of_nonneg_left (min_le_right x y) ht.1
      linarith
    have hle_max : (1 - t) * x + t * y ≤ max x y := by
      have h1 : (1 - t) * x ≤ (1 - t) * max x y :=
        mul_le_mul_of_nonneg_left (le_max_left x y) (sub_nonneg.mpr ht.2)
      have h2 : t * y ≤ t * max x y :=
        mul_le_mul_of_nonneg_left (le_max_right x y) ht.1
      linarith
    rcases le_or_gt 0 β with hβ | hβ
    · exact le_trans (min_le_left _ _) (Real.rpow_le_rpow hmin_pos.le hge_min hβ)
    · exact le_trans (min_le_right _ _)
        (Real.rpow_le_rpow_of_nonpos (affine_pos_on_Icc hx hy ht) hle_max hβ.le)
  have hint_fn : IntervalIntegrable (fun t : ℝ ↦ ((1 - t) * x + t * y) ^ β) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact integrableOn_affine_rpow β hx hy
  have hmono := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_fn hle
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
  exact lt_of_lt_of_le hlow_pos hmono

private lemma radoMean_zero_le_of_pos {β x y : ℝ} (hβ : 0 < β) (hx : 0 < x) (hy : 0 < y) :
    radoMean (0 : EReal) x y ≤ radoMean (β : ℝ) x y := by
  rw [radoMean_zero, Real.identricMean_eq_exp_integral hx hy, radoMean_eq_integral hβ.ne' hx hy]
  have hprob : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hf_int : Integrable (fun t : ℝ ↦ β * Real.log ((1 - t) * x + t * y))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have hc : ContinuousOn (fun t : ℝ ↦ β * Real.log ((1 - t) * x + t * y)) (Icc 0 1) :=
      fun t ht ↦ (continuous_const.continuousAt.mul
        ((continuous_const.sub continuous_id |>.mul continuous_const |>.add
          (continuous_id.mul continuous_const)).continuousAt.log
            (affine_pos_on_Icc hx hy ht).ne')).continuousWithinAt
    exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (β * Real.log ((1 - t) * x + t * y)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine (integrableOn_affine_rpow β hx hy).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [Real.rpow_def_of_pos (affine_pos_on_Icc hx hy (Ioc_subset_Icc_self ht)), mul_comm]
  have hj := ConvexOn.map_integral_le convexOn_exp continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) hf_int hexp_int
  have h1 : ∫ t in Ioc (0 : ℝ) 1, Real.exp (β * Real.log ((1 - t) * x + t * y)) =
      ∫ t in (0 : ℝ)..1, ((1 - t) * x + t * y) ^ β := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [Real.rpow_def_of_pos (affine_pos_on_Icc hx hy (Ioc_subset_Icc_self ht)), mul_comm]
  have h2 : ∫ t in Ioc (0 : ℝ) 1, β * Real.log ((1 - t) * x + t * y) =
      β * ∫ t in (0 : ℝ)..1, Real.log ((1 - t) * x + t * y) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul]
  rw [h1, h2] at hj
  have hr := Real.rpow_le_rpow (Real.exp_pos _).le hj (one_div_pos.mpr hβ).le
  rw [← Real.exp_mul, mul_right_comm, mul_one_div_cancel hβ.ne', one_mul] at hr
  exact hr

private lemma radoMean_le_zero_of_neg {β x y : ℝ} (hβ : β < 0) (hx : 0 < x) (hy : 0 < y) :
    radoMean (β : ℝ) x y ≤ radoMean (0 : EReal) x y := by
  rw [radoMean_zero, Real.identricMean_eq_exp_integral hx hy, radoMean_eq_integral hβ.ne hx hy]
  have hprob : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hf_int : Integrable (fun t : ℝ ↦ β * Real.log ((1 - t) * x + t * y))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have hc : ContinuousOn (fun t : ℝ ↦ β * Real.log ((1 - t) * x + t * y)) (Icc 0 1) :=
      fun t ht ↦ (continuous_const.continuousAt.mul
        ((continuous_const.sub continuous_id |>.mul continuous_const |>.add
          (continuous_id.mul continuous_const)).continuousAt.log
            (affine_pos_on_Icc hx hy ht).ne')).continuousWithinAt
    exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (β * Real.log ((1 - t) * x + t * y)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine (integrableOn_affine_rpow β hx hy).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [Real.rpow_def_of_pos (affine_pos_on_Icc hx hy (Ioc_subset_Icc_self ht)), mul_comm]
  have hj := ConvexOn.map_integral_le convexOn_exp continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) hf_int hexp_int
  have h1 : ∫ t in Ioc (0 : ℝ) 1, Real.exp (β * Real.log ((1 - t) * x + t * y)) =
      ∫ t in (0 : ℝ)..1, ((1 - t) * x + t * y) ^ β := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [Real.rpow_def_of_pos (affine_pos_on_Icc hx hy (Ioc_subset_Icc_self ht)), mul_comm]
  have h2 : ∫ t in Ioc (0 : ℝ) 1, β * Real.log ((1 - t) * x + t * y) =
      β * ∫ t in (0 : ℝ)..1, Real.log ((1 - t) * x + t * y) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul]
  rw [h1, h2] at hj
  have hr := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hj (one_div_neg.mpr hβ).le
  rw [← Real.exp_mul, mul_right_comm, mul_one_div_cancel hβ.ne, one_mul] at hr
  exact hr

private lemma radoMean_le_of_same_sign {p q x y : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hx : 0 < x) (hy : 0 < y) : radoMean (p : ℝ) x y ≤ radoMean (q : ℝ) x y := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  rw [radoMean_eq_integral hp.ne' hx hy, radoMean_eq_integral hq.ne' hx hy]
  have hprob : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hqp : 1 ≤ q / p := (one_le_div hp).mpr hpq
  have hconv : ConvexOn ℝ (Ici 0) (fun u : ℝ ↦ u ^ (q / p)) := convexOn_rpow hqp
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (q / p)) (Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hf_mem : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ((1 - t) * x + t * y) ^ p ∈ Ici (0 : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t ht ↦
      (Real.rpow_pos_of_pos (affine_pos_on_Icc hx hy (Ioc_subset_Icc_self ht)) p).le
  have hcomp_int : Integrable (fun t : ℝ ↦ (((1 - t) * x + t * y) ^ p) ^ (q / p))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine (integrableOn_affine_rpow q hx hy).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [← Real.rpow_mul (affine_pos_on_Icc hx hy (Ioc_subset_Icc_self ht)).le,
      mul_div_cancel₀ _ hp.ne']
  have hj := hconv.map_integral_le hcont isClosed_Ici hf_mem
    (integrableOn_affine_rpow p hx hy) hcomp_int
  have h1 : ∫ t in Ioc (0 : ℝ) 1, (((1 - t) * x + t * y) ^ p) ^ (q / p) =
      ∫ t in (0 : ℝ)..1, ((1 - t) * x + t * y) ^ q := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [← Real.rpow_mul (affine_pos_on_Icc hx hy (Ioc_subset_Icc_self ht)).le,
      mul_div_cancel₀ _ hp.ne']
  rw [h1, ← intervalIntegral.integral_of_le zero_le_one] at hj
  have hpos_p := integral_affine_rpow_pos p hx hy
  have hr := Real.rpow_le_rpow (Real.rpow_pos_of_pos hpos_p _).le hj (one_div_pos.mpr hq).le
  have hexp : q / p * (1 / q) = 1 / p := by field_simp [hp.ne', hq.ne']
  rw [← Real.rpow_mul hpos_p.le, hexp] at hr
  exact hr

private lemma radoMean_le_of_neg {p q x y : ℝ} (hpq : p ≤ q) (hq : q < 0)
    (hx : 0 < x) (hy : 0 < y) : radoMean (p : ℝ) x y ≤ radoMean (q : ℝ) x y := by
  have hp : p < 0 := lt_of_le_of_lt hpq hq
  rw [radoMean_eq_integral hp.ne hx hy, radoMean_eq_integral hq.ne hx hy]
  have hprob : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hpq' : 1 ≤ p / q := (one_le_div_of_neg hq).mpr hpq
  have hconv : ConvexOn ℝ (Ici 0) (fun u : ℝ ↦ u ^ (p / q)) := convexOn_rpow hpq'
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (p / q)) (Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hf_mem : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ((1 - t) * x + t * y) ^ q ∈ Ici (0 : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t ht ↦
      (Real.rpow_pos_of_pos (affine_pos_on_Icc hx hy (Ioc_subset_Icc_self ht)) q).le
  have hcomp_int : Integrable (fun t : ℝ ↦ (((1 - t) * x + t * y) ^ q) ^ (p / q))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine (integrableOn_affine_rpow p hx hy).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [← Real.rpow_mul (affine_pos_on_Icc hx hy (Ioc_subset_Icc_self ht)).le,
      mul_div_cancel₀ _ hq.ne]
  have hj := hconv.map_integral_le hcont isClosed_Ici hf_mem
    (integrableOn_affine_rpow q hx hy) hcomp_int
  have h1 : ∫ t in Ioc (0 : ℝ) 1, (((1 - t) * x + t * y) ^ q) ^ (p / q) =
      ∫ t in (0 : ℝ)..1, ((1 - t) * x + t * y) ^ p := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [← Real.rpow_mul (affine_pos_on_Icc hx hy (Ioc_subset_Icc_self ht)).le,
      mul_div_cancel₀ _ hq.ne]
  rw [h1, ← intervalIntegral.integral_of_le zero_le_one] at hj
  have hpos_q := integral_affine_rpow_pos q hx hy
  have hr := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hpos_q _) hj (one_div_neg.mpr hp).le
  have hexp : p / q * (1 / p) = 1 / q := by field_simp [hp.ne, hq.ne]
  rw [← Real.rpow_mul hpos_q.le, hexp] at hr
  exact hr

/-- Monotonicity of Rado's mean scale $R_\beta(x, y)$ in the parameter
$\beta \in [-\infty, +\infty]$. -/
theorem radoMean_mono_order {α β : EReal} (hαβ : α ≤ β) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    radoMean α x y ≤ radoMean β x y := by
  cases α with
  | bot => exact ((radoMean_isPosAbstractMean β).internality hx hy).1
  | top =>
    have htop : β = ⊤ := top_unique hαβ
    subst htop; exact le_rfl
  | coe p =>
    cases β with
    | bot => exact absurd hαβ (not_le_of_gt (EReal.bot_lt_coe p))
    | top => exact ((radoMean_isPosAbstractMean (p : ℝ)).internality hx hy).2
    | coe q =>
      have hpq : p ≤ q := EReal.coe_le_coe_iff.mp hαβ
      rcases lt_trichotomy p 0 with hpneg | rfl | hppos
      · rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
        · exact radoMean_le_of_neg hpq hqneg hx hy
        · rw [EReal.coe_zero]; exact radoMean_le_zero_of_neg hpneg hx hy
        · exact le_trans (radoMean_le_zero_of_neg hpneg hx hy) (radoMean_zero_le_of_pos hqpos hx hy)
      · rcases eq_or_lt_of_le hpq with rfl | hqpos
        · exact le_rfl
        · rw [EReal.coe_zero]; exact radoMean_zero_le_of_pos hqpos hx hy
      · exact radoMean_le_of_same_sign hppos hpq hx hy

/-- Limit of Rado's mean as $\beta \to -1$: $\lim_{\beta \to -1} R_\beta(x, y) = L(x, y)$. -/
theorem tendsto_radoMean_neg_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun β : ℝ ↦ radoMean (β : ℝ) x y) (𝓝 (-1)) (𝓝 (Real.logarithmicMean x y)) := by
  by_cases hxy : x = y
  · subst hxy
    simp_rw [radoMean_coe, stolarskyMean_self _ hx, Real.logarithmicMean_self hx.le]
    exact tendsto_const_nhds
  · have hval : radoMean ((-1 : ℝ) : EReal) x y = Real.logarithmicMean x y := radoMean_neg_one x y
    rw [← hval]
    refine continuousWithinAt_compl_self.mp ?_
    rw [ContinuousWithinAt, hval]
    have hderiv : HasDerivAt (fun t : ℝ ↦ y ^ t - x ^ t) (Real.log y - Real.log x) 0 := by
      exact (by simpa using (hasDerivAt_id 0).const_rpow hy :
          HasDerivAt (fun t : ℝ ↦ y ^ t) (Real.log y) 0).sub
        (by simpa using (hasDerivAt_id 0).const_rpow hx)
    have hslope : Tendsto (fun t : ℝ ↦ (y ^ t - x ^ t) / t) (𝓝[≠] 0)
        (𝓝 (Real.log y - Real.log x)) := by
      simpa [div_eq_inv_mul] using hderiv.tendsto_slope_zero
    have hshift : Tendsto (fun β : ℝ ↦ β + 1) (𝓝[≠] (-1)) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun β hβ h0 ↦ ?_⟩
      · have hc : ContinuousAt (fun β : ℝ ↦ β + 1) (-1) := continuousAt_id.add continuousAt_const
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hβ h0; exact hβ (by linarith)
    have hquot : Tendsto (fun β : ℝ ↦ (y ^ (β + 1) - x ^ (β + 1)) / ((β + 1) * (y - x)))
        (𝓝[≠] (-1)) (𝓝 ((Real.log y - Real.log x) / (y - x))) := by
      simpa [div_div] using (hslope.comp hshift).div_const (y - x)
    have hexp : Tendsto (fun β : ℝ ↦ 1 / β) (𝓝[≠] (-1)) (𝓝 (-1)) := by
      have hc : ContinuousAt (fun β : ℝ ↦ 1 / β) (-1) :=
        continuousAt_const.div continuousAt_id (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hne : (Real.log y - Real.log x) / (y - x) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr fun h ↦ hxy (Real.log_injOn_pos hx hy h.symm))
        (sub_ne_zero.mpr (Ne.symm hxy))
    have hlim : ((Real.log y - Real.log x) / (y - x)) ^ (-1 : ℝ) = Real.logarithmicMean x y := by
      rw [Real.rpow_neg_one, inv_div, Real.logarithmicMean_of_pos_ne hx hy hxy,
        ← neg_sub x y, ← neg_sub (Real.log x) (Real.log y), neg_div_neg_eq]
    refine (hlim ▸ hquot.rpow hexp (Or.inl hne)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)),
      self_mem_nhdsWithin] with β hβlt hβne
    simp only [Set.mem_Iio, Set.mem_compl_iff, Set.mem_singleton_iff] at hβlt hβne
    rw [radoMean_coe, Real.stolarskyMean_of_pos_ne (fun h ↦ hβne (by linarith)) (by linarith)
      hx hy hxy, add_sub_cancel_right]

/-- Limit of Rado's mean as $\beta \to 0$: $\lim_{\beta \to 0} R_\beta(x, y) = I(x, y)$. -/
theorem tendsto_radoMean_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun β : ℝ ↦ radoMean (β : ℝ) x y) (𝓝 0) (𝓝 (Real.identricMean x y)) := by
  by_cases hxy : x = y
  · subst hxy
    simp_rw [radoMean_coe, stolarskyMean_self _ hx, identricMean_self hx]
    exact tendsto_const_nhds
  · have hval : radoMean ((0 : ℝ) : EReal) x y = Real.identricMean x y := by
      rw [EReal.coe_zero]; exact radoMean_zero x y
    rw [← hval]
    refine continuousWithinAt_compl_self.mp ?_
    rw [ContinuousWithinAt, hval]
    have hdiff : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have hnum : HasDerivAt (fun β : ℝ ↦ y ^ (β + 1) - x ^ (β + 1))
        (y * Real.log y - x * Real.log x) 0 := by
      have h1 : HasDerivAt (fun β : ℝ ↦ β + 1) 1 0 := (hasDerivAt_id 0).add_const 1
      convert (h1.const_rpow hy).sub (h1.const_rpow hx) using 1
      simp only [zero_add, Real.rpow_one, mul_one]; ring
    have hden : HasDerivAt (fun β : ℝ ↦ (β + 1) * (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id 0).add_const 1).mul_const (y - x)
    have hq : HasDerivAt (fun β : ℝ ↦ (y ^ (β + 1) - x ^ (β + 1)) / ((β + 1) * (y - x)))
        ((y * Real.log y - x * Real.log x) / (y - x) - 1) 0 := by
      convert hnum.div hden (by simp [hdiff]) using 1
      simp only [zero_add, Real.rpow_one, one_mul]; field_simp [hdiff]
    have hq0 : (y ^ ((0 : ℝ) + 1) - x ^ ((0 : ℝ) + 1)) / (((0 : ℝ) + 1) * (y - x)) = 1 := by
      simp [div_self hdiff]
    have hlog : HasDerivAt
        (fun β : ℝ ↦ Real.log ((y ^ (β + 1) - x ^ (β + 1)) / ((β + 1) * (y - x))))
        ((y * Real.log y - x * Real.log x) / (y - x) - 1) 0 := by
      simpa [hq0, div_self hdiff] using hq.log (by rw [hq0]; exact one_ne_zero)
    have hslope : Tendsto
        (fun β : ℝ ↦ β⁻¹ * Real.log ((y ^ (β + 1) - x ^ (β + 1)) / ((β + 1) * (y - x))))
        (𝓝[≠] 0) (𝓝 ((y * Real.log y - x * Real.log x) / (y - x) - 1)) := by
      simpa [hq0] using hlog.tendsto_slope_zero
    have hexp := (Real.continuous_exp.tendsto _).comp hslope
    rw [← Real.identricMean_of_pos_ne_exp_sub_one hx hy hxy] at hexp
    refine hexp.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)),
      self_mem_nhdsWithin] with β hβgt hβne
    simp only [Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff] at hβgt hβne
    have hα0 : β + 1 ≠ 0 := by linarith
    have hα1 : β + 1 ≠ 1 := fun h ↦ hβne (by linarith)
    dsimp only [Function.comp_def]
    rw [radoMean_coe, Real.stolarskyMean_of_pos_ne hα0 hα1 hx hy hxy, add_sub_cancel_right,
      Real.rpow_def_of_pos (Real.stolarskyMean_rpow_sub_one hα0 hα1 hx hy hxy).1, one_div, mul_comm]

private lemma tendsto_radoMean_atTop_of_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Tendsto (fun β : ℝ ↦ radoMean (β : ℝ) x y) atTop (𝓝 y) := by
  have hy : 0 < y := lt_trans hx hxy
  have hlog : Tendsto (fun β : ℝ ↦ -(Real.log (β + 1) / β)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
    simpa using (h.congr fun β ↦ by simp [pow_one, one_mul, add_neg_cancel_right]).neg
  have hlow : Tendsto (fun β : ℝ ↦ y * Real.exp (-(Real.log (β + 1) / β))) atTop (𝓝 y) := by
    simpa using tendsto_const_nhds.mul ((Real.continuous_exp.tendsto 0).comp hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun β ↦ by
      simpa [max_eq_right hxy.le] using ((radoMean_isPosAbstractMean (β : ℝ)).internality hx hy).2)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
  have hβpos : 0 < β := by linarith
  have hαpos : 0 < β + 1 := by linarith
  have hpow : (x / y) ^ (β + 1) ≤ x / y := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hx hy) ((div_le_one hy).mpr hxy.le)
      (by linarith : (1 : ℝ) ≤ β + 1)
  have hsub : y ^ β * (y - x) ≤ y ^ (β + 1) - x ^ (β + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hy (β + 1)).le
    rw [Real.div_rpow hx.le hy.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy (β + 1)).ne'] at h1
    have h2 : x / y * y ^ (β + 1) = y ^ β * x := by
      rw [Real.rpow_add_one hy.ne' β]; field_simp [hy.ne']
    linarith [Real.rpow_add_one hy.ne' β]
  have hdiv : y ^ β / (β + 1) ≤ (y ^ (β + 1) - x ^ (β + 1)) / ((β + 1) * (y - x)) := by
    rw [div_le_div_iff₀ hαpos (mul_pos hαpos (sub_pos.mpr hxy))]; nlinarith
  have hr := Real.rpow_le_rpow (div_pos (Real.rpow_pos_of_pos hy β) hαpos).le hdiv
    (one_div_pos.mpr hβpos).le
  rw [Real.div_rpow (Real.rpow_pos_of_pos hy β).le hαpos.le, ← Real.rpow_mul hy.le,
    mul_one_div_cancel hβpos.ne', Real.rpow_one, Real.rpow_def_of_pos hαpos,
    div_eq_mul_inv, ← Real.exp_neg, mul_one_div] at hr
  rwa [radoMean_coe, Real.stolarskyMean_of_pos_ne hαpos.ne' (by linarith) hx hy hxy.ne,
    add_sub_cancel_right]

/-- Limit of Rado's mean as $\beta \to +\infty$: $\lim_{\beta \to +\infty} R_\beta(x, y) =
\max(x, y)$. -/
theorem tendsto_radoMean_atTop {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun β : ℝ ↦ radoMean (β : ℝ) x y) atTop (𝓝 (max x y)) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [max_eq_right hxy.le]; exact tendsto_radoMean_atTop_of_lt hx hxy
  · simp_rw [radoMean_coe, stolarskyMean_self _ hx, max_self]; exact tendsto_const_nhds
  · rw [max_eq_left hyx.le]
    simpa only [radoMean_comm] using tendsto_radoMean_atTop_of_lt hy hyx

private lemma tendsto_radoMean_atBot_of_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Tendsto (fun β : ℝ ↦ radoMean (β : ℝ) x y) atBot (𝓝 x) := by
  have hy : 0 < y := lt_trans hx hxy
  have hlog2 : Tendsto (fun β : ℝ ↦ Real.log (-β - 1) / (-β)) atBot (𝓝 0) :=
    (((Real.tendsto_pow_log_div_mul_add_atTop 1 1 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)).comp
        Filter.tendsto_neg_atBot_atTop).congr fun β ↦ by
      simp [pow_one, one_mul, sub_eq_add_neg, neg_add_cancel_right]
  have hup : Tendsto (fun β : ℝ ↦ x * Real.exp (Real.log (x / y) / β + Real.log (-β - 1) / (-β)))
      atBot (𝓝 x) := by
    simpa using tendsto_const_nhds.mul ((Real.continuous_exp.tendsto 0).comp (by
      simpa using (tendsto_const_nhds.div_atBot tendsto_id).add hlog2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun β ↦ by
      simpa [min_eq_left hxy.le]
        using ((radoMean_isPosAbstractMean (β : ℝ)).internality hx hy).1) ?_
  filter_upwards [eventually_le_atBot (-2 : ℝ)] with β hβ
  have hβneg : β < 0 := by linarith
  have hαneg : β + 1 < 0 := by linarith
  have hpos_m : 0 < -(β + 1) := by linarith
  have hpow : (x / y) ^ (-(β + 1)) ≤ x / y := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hx hy) ((div_le_one hy).mpr hxy.le)
      (by linarith : (1 : ℝ) ≤ -(β + 1))
  have hsub : x ^ β * (x / y) * (y - x) ≤ x ^ (β + 1) - y ^ (β + 1) := by
    have h1 : (y / x) ^ (β + 1) ≤ x / y := by
      rwa [← inv_div x y, Real.inv_rpow (div_pos hx hy).le, ← Real.rpow_neg (div_pos hx hy).le]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hx (β + 1)).le
    rw [Real.div_rpow hy.le hx.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx (β + 1)).ne'] at h2
    have h3 : x ^ (β + 1) - x / y * x ^ (β + 1) = x ^ β * (x / y) * (y - x) := by
      rw [Real.rpow_add_one hx.ne' β]; field_simp [hy.ne']
    linarith
  have hdiv : x ^ β * ((x / y) / (-(β + 1))) ≤
      (y ^ (β + 1) - x ^ (β + 1)) / ((β + 1) * (y - x)) := by
    have hflip : (y ^ (β + 1) - x ^ (β + 1)) / ((β + 1) * (y - x)) =
        (x ^ (β + 1) - y ^ (β + 1)) / ((-(β + 1)) * (y - x)) := by
      field_simp [hαneg.ne, hpos_m.ne', (sub_pos.mpr hxy).ne']; ring
    rw [hflip, mul_div_assoc', div_le_div_iff₀ hpos_m (mul_pos hpos_m (sub_pos.mpr hxy))]
    nlinarith
  have hr := Real.rpow_le_rpow_of_nonpos
    (mul_pos (Real.rpow_pos_of_pos hx β) (div_pos (div_pos hx hy) hpos_m)) hdiv
    (one_div_neg.mpr hβneg).le
  have hrhs : (x ^ β * ((x / y) / (-(β + 1)))) ^ (1 / β) =
      x * Real.exp (Real.log (x / y) / β + Real.log (-β - 1) / (-β)) := by
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hx β).le (div_pos (div_pos hx hy) hpos_m).le,
      ← Real.rpow_mul hx.le, mul_one_div_cancel hβneg.ne, Real.rpow_one,
      Real.rpow_def_of_pos (div_pos (div_pos hx hy) hpos_m),
      Real.log_div (div_pos hx hy).ne' hpos_m.ne', mul_one_div, sub_div,
      show -(β + 1) = -β - 1 by ring, sub_eq_add_neg, ← div_neg]
  rw [radoMean_coe, Real.stolarskyMean_of_pos_ne hαneg.ne (by linarith) hx hy hxy.ne,
    add_sub_cancel_right]
  exact hr.trans_eq hrhs

/-- Limit of Rado's mean as $\beta \to -\infty$: $\lim_{\beta \to -\infty} R_\beta(x, y) =
\min(x, y)$. -/
theorem tendsto_radoMean_atBot {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun β : ℝ ↦ radoMean (β : ℝ) x y) atBot (𝓝 (min x y)) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [min_eq_left hxy.le]; exact tendsto_radoMean_atBot_of_lt hx hxy
  · simp_rw [radoMean_coe, stolarskyMean_self _ hx, min_self]; exact tendsto_const_nhds
  · rw [min_eq_right hyx.le]
    simpa only [radoMean_comm] using tendsto_radoMean_atBot_of_lt hy hyx

end RadoMean

/-! ### 5. Iterative Means and Gauss's Arithmetic–Geometric Mean -/

section IterativeMean

/-- Iterative sequence generated by a pair of binary means $(M, N)$ starting from $(x_0, y_0)$:
$x_{n+1} = M(x_n, y_n)$, $y_{n+1} = N(x_n, y_n)$. -/
def iterMeanSeq (M N : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, y₀)
  | n + 1 =>
    let p := iterMeanSeq M N x₀ y₀ n
    (M p.1 p.2, N p.1 p.2)

@[simp] theorem iterMeanSeq_zero (M N : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) :
    iterMeanSeq M N x₀ y₀ 0 = (x₀, y₀) := by rfl

@[simp] theorem iterMeanSeq_succ (M N : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) (n : ℕ) :
    iterMeanSeq M N x₀ y₀ (n + 1) =
      (M (iterMeanSeq M N x₀ y₀ n).1 (iterMeanSeq M N x₀ y₀ n).2,
       N (iterMeanSeq M N x₀ y₀ n).1 (iterMeanSeq M N x₀ y₀ n).2) := by rfl

/-- Predicate stating that both coordinates of `iterMeanSeq M N x₀ y₀` converge to a common
limit `L` (Definition 3). -/
def HasIterativeMean (M N : ℝ → ℝ → ℝ) (x₀ y₀ L : ℝ) : Prop :=
  Tendsto (fun n ↦ (iterMeanSeq M N x₀ y₀ n).1) atTop (𝓝 L) ∧
  Tendsto (fun n ↦ (iterMeanSeq M N x₀ y₀ n).2) atTop (𝓝 L)

theorem hasIterativeMean_def (M N : ℝ → ℝ → ℝ) (x₀ y₀ L : ℝ) :
    HasIterativeMean M N x₀ y₀ L =
      (Tendsto (fun n ↦ (iterMeanSeq M N x₀ y₀ n).1) atTop (𝓝 L) ∧
       Tendsto (fun n ↦ (iterMeanSeq M N x₀ y₀ n).2) atTop (𝓝 L)) := by rfl

/-- The iterative mean $\mu(M, N \mid x_0, y_0)$ extracted as the limit of the first iterate
sequence. -/
noncomputable def iterativeMean (M N : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ) : ℝ :=
  limUnder atTop (fun n ↦ (iterMeanSeq M N x₀ y₀ n).1)

theorem HasIterativeMean.iterativeMean_eq {M N : ℝ → ℝ → ℝ} {x₀ y₀ L : ℝ}
    (h : HasIterativeMean M N x₀ y₀ L) : iterativeMean M N x₀ y₀ = L :=
  h.1.limUnder_eq

private lemma iterMeanSeq_pos {M N : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M)
    (hN : IsPosAbstractMean N) {x₀ y₀ : ℝ} (hx : 0 < x₀) (hy : 0 < y₀) (n : ℕ) :
    0 < (iterMeanSeq M N x₀ y₀ n).1 ∧ 0 < (iterMeanSeq M N x₀ y₀ n).2 := by
  induction n with
  | zero => exact ⟨hx, hy⟩
  | succ k ih => exact ⟨hM.pos ih.1 ih.2, hN.pos ih.1 ih.2⟩

/-- Whenever the iterative mean $\mu(M, N \mid x, y)$ exists on $(0, \infty)^2$ for a pair of
positive abstract means $(M, N)$, it inherits all four abstract mean axioms. -/
theorem iterativeMean_isPosAbstractMean {M N : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M)
    (hN : IsPosAbstractMean N)
    (hex : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → ∃ L, HasIterativeMean M N x y L) :
    IsPosAbstractMean (iterativeMean M N) := by
  have hlim : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
      HasIterativeMean M N x y (iterativeMean M N x y) := by
    intro x y hx hy
    obtain ⟨L, hL⟩ := hex hx hy
    rwa [hL.iterativeMean_eq]
  refine IsPosAbstractMean.of_unbiased_hom_mono ?_ ?_ ?_ ?_
  · intro x hx
    have hconst : ∀ n, iterMeanSeq M N x x n = (x, x) := by
      intro n; induction n with
      | zero => rfl
      | succ k ih => simp [ih, hM.unbiased hx, hN.unbiased hx]
    have h1 : HasIterativeMean M N x x x :=
      ⟨by simp [hconst], by simp [hconst]⟩
    exact h1.iterativeMean_eq
  · intro a x y ha hx hy
    have hhom : ∀ n, iterMeanSeq M N (a * x) (a * y) n =
        (a * (iterMeanSeq M N x y n).1, a * (iterMeanSeq M N x y n).2) := by
      intro n; induction n with
      | zero => rfl
      | succ k ih =>
        have hp := iterMeanSeq_pos hM hN hx hy k
        simp only [iterMeanSeq_succ, ih, hM.homogeneous ha hp.1 hp.2, hN.homogeneous ha hp.1 hp.2]
    have hxy := hlim hx hy
    have haxy := hlim (mul_pos ha hx) (mul_pos ha hy)
    have ht : Tendsto (fun n ↦ (iterMeanSeq M N (a * x) (a * y) n).1) atTop
        (𝓝 (a * iterativeMean M N x y)) := by
      simpa [hhom] using hxy.1.const_mul a
    exact tendsto_nhds_unique haxy.1 ht
  · intro x₁ x₂ y hx₁ hle hy
    have hx₂ := lt_of_lt_of_le hx₁ hle
    have hmono : ∀ n, (iterMeanSeq M N x₁ y n).1 ≤ (iterMeanSeq M N x₂ y n).1 ∧
        (iterMeanSeq M N x₁ y n).2 ≤ (iterMeanSeq M N x₂ y n).2 := by
      intro n; induction n with
      | zero => exact ⟨hle, le_rfl⟩
      | succ k ih =>
        have hp := iterMeanSeq_pos hM hN hx₁ hy k
        exact ⟨hM.mono hp.1 ih.1 hp.2 ih.2, hN.mono hp.1 ih.1 hp.2 ih.2⟩
    exact le_of_tendsto_of_tendsto (hlim hx₁ hy).1 (hlim hx₂ hy).1
      (Eventually.of_forall fun n ↦ (hmono n).1)
  · intro x y₁ y₂ hx hy₁ hle
    have hy₂ := lt_of_lt_of_le hy₁ hle
    have hmono : ∀ n, (iterMeanSeq M N x y₁ n).1 ≤ (iterMeanSeq M N x y₂ n).1 ∧
        (iterMeanSeq M N x y₁ n).2 ≤ (iterMeanSeq M N x y₂ n).2 := by
      intro n; induction n with
      | zero => exact ⟨le_rfl, hle⟩
      | succ k ih =>
        have hp := iterMeanSeq_pos hM hN hx hy₁ k
        exact ⟨hM.mono hp.1 ih.1 hp.2 ih.2, hN.mono hp.1 ih.1 hp.2 ih.2⟩
    exact le_of_tendsto_of_tendsto (hlim hx hy₁).1 (hlim hx hy₂).1
      (Eventually.of_forall fun n ↦ (hmono n).1)

private lemma coe_nnreal_sqrt (z : ℝ≥0) : ((NNReal.sqrt z : ℝ≥0) : ℝ) = Real.sqrt (z : ℝ) := by
  rw [← Real.sqrt_sq (NNReal.coe_nonneg _), ← NNReal.coe_pow, NNReal.sq_sqrt]

/-- Gauss's arithmetic–geometric mean sequence `(arithMean, geomMean)` converges to canonical
`NNReal.agm`. -/
theorem hasIterativeMean_agm {x₀ y₀ : ℝ} (hx : 0 ≤ x₀) (hy : 0 ≤ y₀) :
    HasIterativeMean arithMean geomMean x₀ y₀ ((NNReal.agm x₀.toNNReal y₀.toNNReal : ℝ≥0) : ℝ) := by
  have hrel : ∀ n,
      (iterMeanSeq arithMean geomMean x₀ y₀ (n + 1)).1 =
        ((NNReal.agmSequences x₀.toNNReal y₀.toNNReal n).2 : ℝ) ∧
      (iterMeanSeq arithMean geomMean x₀ y₀ (n + 1)).2 =
        ((NNReal.agmSequences x₀.toNNReal y₀.toNNReal n).1 : ℝ) := by
    intro n; induction n with
    | zero =>
      constructor
      · simp only [iterMeanSeq_succ, iterMeanSeq_zero, arithMean_def, NNReal.agmSequences_zero,
          NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat, Real.coe_toNNReal x₀ hx,
          Real.coe_toNNReal y₀ hy]
      · simp only [iterMeanSeq_succ, iterMeanSeq_zero, geomMean_def, NNReal.agmSequences_zero,
          coe_nnreal_sqrt, NNReal.coe_mul, Real.coe_toNNReal x₀ hx, Real.coe_toNNReal y₀ hy]
    | succ k ih =>
      constructor
      · rw [iterMeanSeq_succ, arithMean_def, ih.1, ih.2, NNReal.agmSequences_succ',
          NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat, add_comm]
      · rw [iterMeanSeq_succ, geomMean_def, ih.1, ih.2, NNReal.agmSequences_succ',
          coe_nnreal_sqrt, NNReal.coe_mul, mul_comm]
  constructor
  · rw [← tendsto_add_atTop_iff_nat 1]
    have h1 := (NNReal.continuous_coe.tendsto _).comp
      (NNReal.tendsto_agmSequences_snd_agm (x := x₀.toNNReal) (y := y₀.toNNReal))
    exact h1.congr fun n ↦ (hrel n).1.symm
  · rw [← tendsto_add_atTop_iff_nat 1]
    have h2 := (NNReal.continuous_coe.tendsto _).comp
      (NNReal.tendsto_agmSequences_fst_agm (x := x₀.toNNReal) (y := y₀.toNNReal))
    exact h2.congr fun n ↦ (hrel n).2.symm

/-- Gauss's AGM formula in terms of the complete elliptic integral of the first kind
`TauCeti.Real.legendreK`: for $0 < y_0 \le x_0$,
$\mu(M_1, M_0 \mid x_0, y_0) = \frac{(\pi / 2) x_0}{K\left(\sqrt{1 - (y_0 / x_0)^2}\right)}$. -/
theorem agm_eq_legendreK {x₀ y₀ : ℝ} (hy : 0 < y₀) (hxy : y₀ ≤ x₀) :
    iterativeMean arithMean geomMean x₀ y₀ =
      (Real.pi / 2) * x₀ / TauCeti.Real.legendreK (Real.sqrt (1 - (y₀ / x₀) ^ 2)) := by
  have hx : 0 < x₀ := lt_of_lt_of_le hy hxy
  rw [(hasIterativeMean_agm hx.le hy.le).iterativeMean_eq]
  have hrat_pos : 0 < y₀ / x₀ := div_pos hy hx
  have hrat_le : y₀ / x₀ ≤ 1 := (div_le_one hx).mpr hxy
  have h1sub : 0 ≤ 1 - (y₀ / x₀) ^ 2 := by nlinarith
  have hk_sq : (Real.sqrt (1 - (y₀ / x₀) ^ 2)) ^ 2 < 1 := by
    rw [Real.sq_sqrt h1sub]; nlinarith
  have hK := TauCeti.Real.legendreK_eq_pi_div_two_mul_agm hk_sq
  rw [Real.sq_sqrt h1sub, show 1 - (1 - (y₀ / x₀) ^ 2) = (y₀ / x₀) ^ 2 by ring,
    Real.sqrt_sq hrat_pos.le] at hK
  have hagm_scale :
      ((NNReal.agm x₀.toNNReal y₀.toNNReal : ℝ≥0) : ℝ) =
        x₀ * ((NNReal.agm 1 (y₀ / x₀).toNNReal : ℝ≥0) : ℝ) := by
    have hmul : x₀.toNNReal * (y₀ / x₀).toNNReal = y₀.toNNReal := by
      ext; simp [Real.coe_toNNReal _ hx.le, Real.coe_toNNReal _ hy.le,
        Real.coe_toNNReal _ hrat_pos.le, mul_div_cancel₀ _ hx.ne']
    have h1 : x₀.toNNReal * 1 = x₀.toNNReal := mul_one _
    have hsc := NNReal.agm_mul_distrib (k := x₀.toNNReal) (x := 1) (y := (y₀ / x₀).toNNReal)
    rw [h1, hmul] at hsc
    rw [hsc, NNReal.coe_mul, Real.coe_toNNReal _ hx.le]
  have hagm_pos : 0 < ((NNReal.agm 1 (y₀ / x₀).toNNReal : ℝ≥0) : ℝ) := by
    exact_mod_cast NNReal.agm_pos zero_lt_one (Real.toNNReal_pos.mpr hrat_pos)
  rw [hK, hagm_scale]
  field_simp [hagm_pos.ne', Real.pi_pos.ne']

/-- The real-valued arithmetic–geometric mean `agmReal x y = iterativeMean arithMean geomMean x y`
is a positive abstract mean. -/
theorem isPosAbstractMean_agm : IsPosAbstractMean (iterativeMean arithMean geomMean) :=
  iterativeMean_isPosAbstractMean isAbstractMean_arithMean.toPosAbstractMean
    isAbstractMean_geomMean.toPosAbstractMean
    fun _ _ hx hy ↦ ⟨_, hasIterativeMean_agm hx.le hy.le⟩

end IterativeMean

/-! ### 6. Weighted Means and Gini–Lehmer Means -/

section OtherMeans

/-- Weighted arithmetic mean $A_{\alpha, \beta}(x, y) = \alpha x + \beta y$. -/
def weightedArithMean (α β x y : ℝ) : ℝ := α * x + β * y

/-- Weighted geometric mean $G_{\alpha, \beta}(x, y) = x^\alpha y^\beta$. -/
noncomputable def weightedGeomMean (α β x y : ℝ) : ℝ := x ^ α * y ^ β

theorem weightedArithMean_def (α β x y : ℝ) : weightedArithMean α β x y = α * x + β * y := by rfl
theorem weightedGeomMean_def (α β x y : ℝ) : weightedGeomMean α β x y = x ^ α * y ^ β := by rfl

theorem weightedGeomMean_isPosAbstractMean {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsum : α + β = 1) : IsPosAbstractMean (weightedGeomMean α β) := by
  refine IsPosAbstractMean.of_unbiased_hom_mono ?_ ?_ ?_ ?_
  · intro x hx
    rw [weightedGeomMean_def, ← Real.rpow_add hx, hsum, Real.rpow_one]
  · intro a x y ha hx hy
    rw [weightedGeomMean_def, weightedGeomMean_def,
      Real.mul_rpow ha.le hx.le, Real.mul_rpow ha.le hy.le,
      show a ^ α * x ^ α * (a ^ β * y ^ β) = (a ^ α * a ^ β) * (x ^ α * y ^ β) by ring,
      ← Real.rpow_add ha, hsum, Real.rpow_one]
  · intro x₁ x₂ y hx₁ hle hy
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx₁.le hle hα)
      (Real.rpow_pos_of_pos hy β).le
  · intro x y₁ y₂ hx hy₁ hle
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy₁.le hle hβ)
      (Real.rpow_pos_of_pos hx α).le

/-- Complementary mean of weighted geometric mean: $(G_{\alpha, \beta})^* = G_{\beta, \alpha}$
when $\alpha + \beta = 1$. -/
theorem complementaryMean_weightedGeomMean {α β x y : ℝ} (hsum : α + β = 1)
    (hx : 0 < x) (hy : 0 < y) :
    complementaryMean (weightedGeomMean α β) x y = weightedGeomMean β α x y := by
  rw [complementaryMean_def, weightedGeomMean_def, weightedGeomMean_def,
    div_eq_iff (mul_pos (Real.rpow_pos_of_pos hx α) (Real.rpow_pos_of_pos hy β)).ne']
  calc x * y
      = x ^ (α + β) * y ^ (α + β) := by rw [hsum, Real.rpow_one, Real.rpow_one]
    _ = (x ^ α * x ^ β) * (y ^ α * y ^ β) := by rw [Real.rpow_add hx, Real.rpow_add hy]
    _ = x ^ β * y ^ α * (x ^ α * y ^ β) := by ring

/-- Young's inequality as the comparison between weighted geometric and arithmetic means. -/
theorem weightedGeomMean_le_weightedArithMean {α β x y : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsum : α + β = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    weightedGeomMean α β x y ≤ weightedArithMean α β x y := by
  rw [weightedGeomMean_def, weightedArithMean_def]
  exact Real.geom_mean_le_arith_mean2_weighted hα hβ hx hy hsum

/-- Gini's two-parameter mean $Gi_{u, v}(x, y)$ (equation `\eqref{Jini}`), defined via canonical
`Convex.giniMean`. -/
noncomputable def giniMean (u v x y : ℝ) : ℝ :=
  Convex.giniMean u v ![x, y]

theorem giniMean_def (u v x y : ℝ) :
    giniMean u v x y = Convex.giniMean u v ![x, y] := by rfl

theorem giniMean_apply_of_ne {u v : ℝ} (huv : u ≠ v) (x y : ℝ) :
    giniMean u v x y = ((x ^ u + y ^ u) / (x ^ v + y ^ v)) ^ (1 / (u - v)) := by
  rw [giniMean_def, Convex.giniMean_apply_of_ne huv, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

theorem giniMean_apply_self (u x y : ℝ) :
    giniMean u u x y = Real.exp ((x ^ u * Real.log x + y ^ u * Real.log y) / (x ^ u + y ^ u)) := by
  rw [giniMean_def, Convex.giniMean_apply_self, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

theorem giniMean_zero_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    giniMean 0 0 x y = geomMean x y := by
  rw [giniMean_apply_self, geomMean_def, Real.rpow_zero, Real.rpow_zero, one_mul, one_mul,
    show (1 : ℝ) + 1 = 2 by norm_num, ← Real.log_mul hx.ne' hy.ne',
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos hx hy), mul_comm, div_eq_mul_inv, one_div]

/-- Lehmer's one-parameter mean $Le_u(x, y) = \frac{x^{u+1} + y^{u+1}}{x^u + y^u}$, defined via
canonical `Real.lehmerMean`. -/
noncomputable def lehmerMean (u x y : ℝ) : ℝ :=
  Real.lehmerMean Finset.univ (fun _ ↦ (1 : ℝ)) ![x, y] (u + 1)

theorem lehmerMean_def (u x y : ℝ) :
    lehmerMean u x y = (x ^ (u + 1) + y ^ (u + 1)) / (x ^ u + y ^ u) := by
  rw [lehmerMean, Real.lehmerMean_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [add_sub_cancel_right]

/-- Lehmer mean is the specialization $Gi_{u+1, u}$ of Gini's mean. -/
theorem giniMean_add_one (u x y : ℝ) : giniMean (u + 1) u x y = lehmerMean u x y := by
  have hne : u + 1 ≠ u := by linarith
  rw [giniMean_apply_of_ne hne, lehmerMean_def, add_sub_cancel_left, div_one, Real.rpow_one]

end OtherMeans

end Papers.arxiv_2203_14344
