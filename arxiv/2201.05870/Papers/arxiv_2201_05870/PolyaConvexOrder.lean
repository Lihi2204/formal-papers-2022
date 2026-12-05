module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Meleşteu, Mihai N. Pascu, Nicolae R.
   Pascu, "Convex ordering of P\'{o}lya random variables and monotonicity of the error estimate
   of Bernstein-Stancu operators", arXiv:2201.05870, https://arxiv.org/abs/2201.05870. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diana Meleşteu, Mihai N. Pascu, and
Nicolae R. Pascu, "Convex ordering of Pólya random variables and monotonicity of the error
estimate of Bernstein-Stancu operators", arXiv:2201.05870 (v1),
https://arxiv.org/abs/2201.05870. Original paper copyright (c) 2022 Diana Meleşteu,
Mihai N. Pascu, and Nicolae R. Pascu, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.PolyaUrn.StepFactorialLaw

import PaperLib.Probability.ConvexOrder.CallOption
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2201_05870.Interlacing

/-!
# Partial Centered Moment Monotonicity and Convex Ordering of Pólya Laws

This module formalizes the monotonicity of the partial centered first moment of unit-initial
Pólya–Eggenberger distributions, the lower stop-loss characterization of one-dimensional convex
stochastic order, and the convex ordering of Pólya distributions with respect to the replacement
parameter `c`, from Sections 2 and 3 of Diana Meleşteu, Mihai N. Pascu, and Nicolae R. Pascu,
*Convex ordering of Pólya random variables and monotonicity of the error estimate of
Bernstein-Stancu operators* (`main.tex`, `arXiv:2201.05870v1`),
proved under standard Lean axioms.

For `x ∈ [0, 1]` and `n ≥ 1`, the unit-initial Pólya law
`Papers.arxiv_2201_05870.polyaUnitLaw n x c` has constant mean `n x` across all admissible
replacement parameters `c`. Using Koźniewska's closed-form identity for the partial centered sum
`Papers.arxiv_2201_05870.polyaPartialCenteredSum n k x c`, step-factorial differentiation on the
open ray `(-min x (1 - x) / (n - 1), ∞)`, and the Beatty-type rational-sum inequality
`Papers.arxiv_2201_05870.sum_div_polya_step_gt`, we establish strict monotonicity of
`polyaPartialCenteredSum n k x` for `x ∈ (0, 1)`, `n ≥ 2`, and `k ≤ n - 1`, and monotonicity across
all boundary parameters `x ∈ [0, 1]`, `n ≥ 1`, and `k ≤ n`. Inducting upward and downward on the
mesh `{0, ..., n}` yields nonnegativity of all discrete lower stop-loss differences, piecewise
linear interpolation extends lower stop-loss dominance to every real threshold `t ∈ ℝ`, and
convex-order equivalence lifts this to `ProbabilityTheory.IsConvexOrderLe`,
`ProbabilityTheory.ConvexOrder`, random-variable expectations under `ProbabilityTheory.HasLaw`, and
grid expectations of functions convex on `[0, 1]`.

## Main declarations

- `Papers.arxiv_2201_05870.polyaUnitLaw`,
  `Papers.arxiv_2201_05870.isProbabilityMeasure_polyaUnitLaw`,
  `Papers.arxiv_2201_05870.hasFiniteFirstMoment_polyaUnitLaw`,
  `Papers.arxiv_2201_05870.integral_polyaUnitLaw`,
  `Papers.arxiv_2201_05870.integral_id_polyaUnitLaw`: unit-initial Pólya Borel law
  `polyaStepLaw n x (1 - x) c` and its exact first moment `n x`.
- `Papers.arxiv_2201_05870.polyaPartialCenteredSum`,
  `Papers.arxiv_2201_05870.polyaPartialCenteredSum_eq_kozniewska`,
  `Papers.arxiv_2201_05870.polyaPartialCenteredSum_self_eq_zero`: partial centered moment sum
  `∑ i ≤ k, (x - i / n) p_{n, x, 1 - x, c}(i)` and its Koźniewska closed form.
- `Papers.arxiv_2201_05870.strictMonoOn_polyaPartialCenteredSum`,
  `Papers.arxiv_2201_05870.polyaPartialCenteredSum_lt`,
  `Papers.arxiv_2201_05870.monotoneOn_polyaPartialCenteredSum`,
  `Papers.arxiv_2201_05870.polyaPartialCenteredSum_le`,
  `Papers.arxiv_2201_05870.polyaPartialCenteredSum_le_of_ge_neg_min_div`: strict and non-strict
  monotonicity of the partial centered moment sum in the replacement parameter `c`.
- `Papers.arxiv_2201_05870.isConvexOrderLe_iff_forall_integral_posPart_sub_le`,
  `Papers.arxiv_2201_05870.sum_sub_div_mul_polyaStepProb_le`,
  `Papers.arxiv_2201_05870.integral_posPart_sub_polyaUnitLaw_le`: equal-mean lower stop-loss
  characterization of `IsConvexOrderLe`, grid lower stop-loss monotonicity, and real-threshold
  lower stop-loss monotonicity for `polyaUnitLaw`.
- `Papers.arxiv_2201_05870.isConvexOrderLe_polyaUnitLaw`,
  `Papers.arxiv_2201_05870.convexOrder_polyaUnitLaw`,
  `Papers.arxiv_2201_05870.isConvexOrderLe_polyaUnitLaw_of_ge_neg_min_div`,
  `Papers.arxiv_2201_05870.convexOrder_polyaUnitLaw_of_ge_neg_min_div`,
  `Papers.arxiv_2201_05870.HasLaw.integral_convex_le_of_polyaUnitLaw`: convex ordering of
  unit-initial Pólya laws and random variables with respect to `c`.
- `Papers.arxiv_2201_05870.sum_polyaStepProb_mul_le_of_convexOn_Icc`,
  `Papers.arxiv_2201_05870.sum_polyaStepProb_mul_le_of_convexOn_Icc_of_ge_neg_min_div`:
  monotonicity in `c` of Pólya grid expectations `∑ k ≤ n, f(k / n) p_{n, x, 1 - x, c}(k)` for
  functions convex on `[0, 1]`.
- `Papers.arxiv_2201_05870.not_polyaPartialCenteredSum_lt_self`,
  `Papers.arxiv_2201_05870.polyaUnitLaw_two_half_witness_and_sharpness`: top-index sharpness of
  strict monotonicity and concrete `n = 2` non-vacuity and step-direction sharpness witnesses.

## Source correspondence

- `main.tex`: `Papers.arxiv_2201_05870.polyaUnitLaw`,
  `Papers.arxiv_2201_05870.integral_id_polyaUnitLaw`,
  `Papers.arxiv_2201_05870.polyaPartialCenteredSum`,
  `Papers.arxiv_2201_05870.polyaPartialCenteredSum_eq_kozniewska`.
- `main.tex`:
  `Papers.arxiv_2201_05870.isConvexOrderLe_iff_forall_integral_posPart_sub_le`.
- `main.tex`:
  `Papers.arxiv_2201_05870.strictMonoOn_polyaPartialCenteredSum`,
  `Papers.arxiv_2201_05870.polyaPartialCenteredSum_lt`,
  `Papers.arxiv_2201_05870.monotoneOn_polyaPartialCenteredSum`,
  `Papers.arxiv_2201_05870.polyaPartialCenteredSum_le`,
  `Papers.arxiv_2201_05870.polyaPartialCenteredSum_le_of_ge_neg_min_div`.
- `main.tex`:
  `Papers.arxiv_2201_05870.sum_sub_div_mul_polyaStepProb_le`,
  `Papers.arxiv_2201_05870.integral_posPart_sub_polyaUnitLaw_le`.
- `main.tex`: `Papers.arxiv_2201_05870.isConvexOrderLe_polyaUnitLaw`,
  `Papers.arxiv_2201_05870.convexOrder_polyaUnitLaw`,
  `Papers.arxiv_2201_05870.isConvexOrderLe_polyaUnitLaw_of_ge_neg_min_div`,
  `Papers.arxiv_2201_05870.convexOrder_polyaUnitLaw_of_ge_neg_min_div`,
  `Papers.arxiv_2201_05870.HasLaw.integral_convex_le_of_polyaUnitLaw`,
  `Papers.arxiv_2201_05870.sum_polyaStepProb_mul_le_of_convexOn_Icc`,
  `Papers.arxiv_2201_05870.sum_polyaStepProb_mul_le_of_convexOn_Icc_of_ge_neg_min_div`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2201_05870

/-! ### Unit-initial Pólya urn law and partial centered moment sum -/

section UnitLawAndPartialMoment

/-- The atomic Borel law on `ℝ` of the unit-initial Pólya random variable supported on
`{0, 1, ..., n}` with initial white-ball weight `x`, initial black-ball weight `1 - x`, and
replacement step `c`. -/
noncomputable def polyaUnitLaw (n : ℕ) (x c : ℝ) : Measure ℝ :=
  polyaStepLaw n x (1 - x) c

/-- Definitional unfolding of `Papers.arxiv_2201_05870.polyaUnitLaw` in terms of
`ProbabilityTheory.polyaStepLaw`. -/
lemma polyaUnitLaw_def (n : ℕ) (x c : ℝ) :
    polyaUnitLaw n x c = polyaStepLaw n x (1 - x) c := rfl

@[simp, grind =]
lemma polyaUnitLaw_apply (n : ℕ) (x c : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    polyaUnitLaw n x c s =
      ∑ k ∈ Finset.range (n + 1),
        ENNReal.ofReal (polyaStepProb n x (1 - x) c k) * s.indicator 1 (k : ℝ) := by
  rw [polyaUnitLaw_def, polyaStepLaw_apply n x (1 - x) c hs]

private lemma admissible_unit_of_nonneg {n : ℕ} {x c : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c) :
    IsPolyaStepAdmissible n x (1 - x) c :=
  (isPolyaStepAdmissible_unit_iff hx).mpr hc

private lemma endpoint_nonneg_mono {n : ℕ} {x c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c₁ ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c₁)
    (hc : c₁ ≤ c₂) :
    0 ≤ x + ((n - 1 : ℕ) : ℝ) * c₂ ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c₂ := by
  have hmul : ((n - 1 : ℕ) : ℝ) * c₁ ≤ ((n - 1 : ℕ) : ℝ) * c₂ :=
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  exact ⟨by linarith [hc₁.1], by linarith [hc₁.2]⟩

/-- For `x ∈ [0, 1]` and nonnegative final weights `x + (n ⊖ 1) c ≥ 0` and
`1 - x + (n ⊖ 1) c ≥ 0`, `polyaUnitLaw n x c` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_polyaUnitLaw {n : ℕ} {x c : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c) :
    IsProbabilityMeasure (polyaUnitLaw n x c) := by
  rw [polyaUnitLaw_def]
  exact isProbabilityMeasure_polyaStepLaw (admissible_unit_of_nonneg hx hc)

/-- Every function `f : ℝ → E` into a normed additive group `E` is Bochner integrable under
`polyaUnitLaw n x c`. -/
theorem integrable_polyaUnitLaw {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (x c : ℝ) (f : ℝ → E) :
    Integrable f (polyaUnitLaw n x c) := by
  rw [polyaUnitLaw_def]
  exact integrable_polyaStepLaw n x (1 - x) c f

/-- For `x ∈ [0, 1]` and nonnegative final weights `x + (n ⊖ 1) c ≥ 0` and
`1 - x + (n ⊖ 1) c ≥ 0`, `polyaUnitLaw n x c` has a finite first moment. -/
theorem hasFiniteFirstMoment_polyaUnitLaw {n : ℕ} {x c : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c) :
    HasFiniteFirstMoment (polyaUnitLaw n x c) := by
  rw [polyaUnitLaw_def]
  exact hasFiniteFirstMoment_polyaStepLaw (admissible_unit_of_nonneg hx hc)

/-- For `x ∈ [0, 1]` and admissible step `c`, the Bochner integral of `f : ℝ → ℝ` against
`polyaUnitLaw n x c` equals `∑ k ∈ Finset.range (n + 1), polyaStepProb n x (1 - x) c k * f k`. -/
theorem integral_polyaUnitLaw {n : ℕ} {x c : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c) (f : ℝ → ℝ) :
    ∫ y, f y ∂(polyaUnitLaw n x c) =
      ∑ k ∈ Finset.range (n + 1), polyaStepProb n x (1 - x) c k * f (k : ℝ) := by
  rw [polyaUnitLaw_def]
  exact integral_polyaStepLaw (admissible_unit_of_nonneg hx hc) f

/-- For `x ∈ [0, 1]` and admissible step `c`, the expectation of `polyaUnitLaw n x c` equals
`n * x`, independently of `c`. -/
theorem integral_id_polyaUnitLaw {n : ℕ} {x c : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c) :
    ∫ y, y ∂(polyaUnitLaw n x c) = (n : ℝ) * x := by
  rw [polyaUnitLaw_def, integral_id_polyaStepLaw (admissible_unit_of_nonneg hx hc),
    add_sub_cancel, div_one]

/-- Partial centered first-moment sum
`∑ i ∈ Finset.range (k + 1), (x - i / n) * polyaStepProb n x (1 - x) c i` of the unit-initial
Pólya distribution up to index `k`. -/
noncomputable def polyaPartialCenteredSum (n k : ℕ) (x c : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (x - (i : ℝ) / n) * polyaStepProb n x (1 - x) c i

/-- Definitional unfolding of `Papers.arxiv_2201_05870.polyaPartialCenteredSum` as a function of
the replacement step `c`. -/
lemma polyaPartialCenteredSum_def (n k : ℕ) (x : ℝ) :
    polyaPartialCenteredSum n k x =
      fun c ↦ ∑ i ∈ Finset.range (k + 1), (x - (i : ℝ) / n) * polyaStepProb n x (1 - x) c i := rfl

@[simp, grind =]
lemma polyaPartialCenteredSum_apply (n k : ℕ) (x c : ℝ) :
    polyaPartialCenteredSum n k x c =
      ∑ i ∈ Finset.range (k + 1), (x - (i : ℝ) / n) * polyaStepProb n x (1 - x) c i := rfl

/-- Closed-form Koźniewska identity for `polyaPartialCenteredSum`: for `1 ≤ n`, `k ≤ n - 1`, and
`1^{[n, c]} ≠ 0`,
`polyaPartialCenteredSum n k x c = ((k + 1) / n) * p_{n, x, 1 - x, c}(k + 1) *
(1 - x + (n - (k + 1)) c)`. -/
theorem polyaPartialCenteredSum_eq_kozniewska {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1)
    {x c : ℝ} (hden : Polynomial.ascStepFactorial 1 c n ≠ 0) :
    polyaPartialCenteredSum n k x c =
      ((k + 1 : ℝ) / n) * polyaStepProb n x (1 - x) c (k + 1) *
        (1 - x + ((n - (k + 1) : ℕ) : ℝ) * c) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkoz := kozniewska_polyaStepProb_unit (n := n) (s := k + 1) (by omega) (x := x) hden
  rw [polyaPartialCenteredSum_apply]
  have hsum : ∑ i ∈ Finset.range (k + 1), (x - (i : ℝ) / n) * polyaStepProb n x (1 - x) c i =
      (∑ i ∈ Finset.range (k + 1), ((n : ℝ) * x - (i : ℝ)) * polyaStepProb n x (1 - x) c i) /
        (n : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlin : x - (i : ℝ) / n = ((n : ℝ) * x - (i : ℝ)) / n := by
      rw [sub_div, mul_div_cancel_left₀ x hn0]
    rw [hlin, div_mul_eq_mul_div]
  rw [hsum, hkoz, Nat.cast_add, Nat.cast_one]
  ring

/-- When `1 ≤ n` and `1^{[n, c]} ≠ 0`, the full centered sum `polyaPartialCenteredSum n n x c`
vanishes. -/
theorem polyaPartialCenteredSum_self_eq_zero {n : ℕ} (hn : 1 ≤ n) {x c : ℝ}
    (hden : Polynomial.ascStepFactorial 1 c n ≠ 0) :
    polyaPartialCenteredSum n n x c = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hab : x + (1 - x) ≠ 0 := by norm_num
  have hden' : Polynomial.ascStepFactorial (x + (1 - x)) c n ≠ 0 := by rwa [add_sub_cancel]
  have hzero := sum_centered_polyaStepProb_eq_zero (n := n) hab hden'
  simp only [add_sub_cancel, div_one] at hzero
  rw [polyaPartialCenteredSum_apply]
  have hsum : ∑ i ∈ Finset.range (n + 1), (x - (i : ℝ) / n) * polyaStepProb n x (1 - x) c i =
      (∑ i ∈ Finset.range (n + 1), ((n : ℝ) * x - (i : ℝ)) * polyaStepProb n x (1 - x) c i) /
        (n : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlin : x - (i : ℝ) / n = ((n : ℝ) * x - (i : ℝ)) / n := by
      rw [sub_div, mul_div_cancel_left₀ x hn0]
    rw [hlin, div_mul_eq_mul_div]
  rw [hsum, hzero, zero_div]

end UnitLawAndPartialMoment

/-! ### Monotonicity of the partial centered moment sum -/

section PartialMomentMonotonicity

private noncomputable def kozniewskaRatio (n k : ℕ) (x c : ℝ) : ℝ :=
  (((k : ℝ) + 1) / (n : ℝ) * (n.choose (k + 1) : ℝ)) *
    (Polynomial.ascStepFactorial x c (k + 1) *
      Polynomial.ascStepFactorial (1 - x) c (n - k) /
      Polynomial.ascStepFactorial 1 c n)

private lemma polyaPartialCenteredSum_eq_kozniewskaRatio {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1)
    (x c : ℝ) :
    polyaPartialCenteredSum n k x c = kozniewskaRatio n k x c := by
  by_cases hden : Polynomial.ascStepFactorial 1 c n = 0
  · rw [polyaPartialCenteredSum_apply, kozniewskaRatio, hden, div_zero, mul_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [polyaStepProb_def, add_sub_cancel, hden, div_zero, mul_zero]
  · rw [polyaPartialCenteredSum_eq_kozniewska hn hk hden, polyaStepProb_def, add_sub_cancel]
    have hsub : n - (k + 1) + 1 = n - k := by omega
    have hfac : Polynomial.ascStepFactorial (1 - x) c (n - (k + 1)) *
        (1 - x + ((n - (k + 1) : ℕ) : ℝ) * c) =
        Polynomial.ascStepFactorial (1 - x) c (n - k) := by
      rw [← Polynomial.ascStepFactorial_succ, hsub]
    dsimp [kozniewskaRatio]
    calc ((k + 1 : ℝ) / (n : ℝ)) *
            ((n.choose (k + 1) : ℝ) * Polynomial.ascStepFactorial x c (k + 1) *
              Polynomial.ascStepFactorial (1 - x) c (n - (k + 1)) /
              Polynomial.ascStepFactorial 1 c n) *
            (1 - x + ((n - (k + 1) : ℕ) : ℝ) * c)
        = (((k : ℝ) + 1) / (n : ℝ) * (n.choose (k + 1) : ℝ)) *
            (Polynomial.ascStepFactorial x c (k + 1) *
              (Polynomial.ascStepFactorial (1 - x) c (n - (k + 1)) *
                (1 - x + ((n - (k + 1) : ℕ) : ℝ) * c)) /
              Polynomial.ascStepFactorial 1 c n) := by ring
      _ = (((k : ℝ) + 1) / (n : ℝ) * (n.choose (k + 1) : ℝ)) *
            (Polynomial.ascStepFactorial x c (k + 1) *
              Polynomial.ascStepFactorial (1 - x) c (n - k) /
              Polynomial.ascStepFactorial 1 c n) := by rw [hfac]

private lemma factor_pos_of_gt_neg_min_div {u c : ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hu : 0 < u) (hun : 0 < u + ((n - 1 : ℕ) : ℝ) * c) :
    0 < Polynomial.ascStepFactorial u c m ∧ ∀ j < m, u + (j : ℝ) * c ≠ 0 := by
  have hj_pos : ∀ j < m, 0 < u + (j : ℝ) * c := by
    intro j hj
    rcases le_or_gt 0 c with hc0 | hc0
    · linarith [mul_nonneg (Nat.cast_nonneg j) hc0]
    · have hjle : (j : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      linarith [mul_le_mul_of_nonpos_right hjle hc0.le]
  refine ⟨Polynomial.ascStepFactorial_pos hu ?_, fun j hj ↦ (hj_pos j hj).ne'⟩
  rcases eq_zero_or_pos m with rfl | hm0
  · simpa using hu
  · exact hj_pos (m - 1) (by omega)

/-- For `x ∈ (0, 1)`, `n ≥ 2`, and `0 ≤ k ≤ n - 1`, `polyaPartialCenteredSum n k x` is strictly
increasing on `[-min x (1 - x) / (n - 1), ∞)`. -/
theorem strictMonoOn_polyaPartialCenteredSum {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 1) :
    StrictMonoOn (polyaPartialCenteredSum n k x)
      (Set.Ici (-min x (1 - x) / ((n : ℝ) - 1))) := by
  have hn1 : 1 ≤ n := by omega
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
  have hfun : polyaPartialCenteredSum n k x = kozniewskaRatio n k x :=
    funext (polyaPartialCenteredSum_eq_kozniewskaRatio hn1 hk x)
  rw [hfun]
  let c₀ : ℝ := -min x (1 - x) / ((n : ℝ) - 1)
  have hden_pos : ∀ c ∈ Set.Ici c₀, 0 < Polynomial.ascStepFactorial 1 c n := by
    intro c hc
    have hadm : IsPolyaStepAdmissible n x (1 - x) c :=
      (isPolyaStepAdmissible_unit_iff_ge_neg_min_div hn hx_mem).mpr hc
    simpa only [add_sub_cancel] using ascStepFactorial_add_pos_of_admissible hadm
  have hcont : ContinuousOn (kozniewskaRatio n k x) (Set.Ici c₀) := by
    unfold kozniewskaRatio
    refine ContinuousOn.const_mul ?_ _
    exact ((Polynomial.continuous_ascStepFactorial_step x (k + 1)).mul
      (Polynomial.continuous_ascStepFactorial_step (1 - x) (n - k))).continuousOn.div
      (Polynomial.continuous_ascStepFactorial_step 1 n).continuousOn
      fun c hc ↦ (hden_pos c hc).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ici c₀) hcont fun c hc_int ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hc_int
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmin_end : 0 < min x (1 - x) + ((n - 1 : ℕ) : ℝ) * c := by
    have hlt := (div_lt_iff₀ hn1_pos).mp hc_int
    rw [hn_cast]
    linarith
  have hx_end : 0 < x + ((n - 1 : ℕ) : ℝ) * c := by
    linarith [min_le_left x (1 - x)]
  have hy_end : 0 < 1 - x + ((n - 1 : ℕ) : ℝ) * c := by
    linarith [min_le_right x (1 - x)]
  have h1_end : 0 < 1 + ((n - 1 : ℕ) : ℝ) * c := by linarith [sub_pos.mpr hx1]
  obtain ⟨hA_pos, hA_nz⟩ := factor_pos_of_gt_neg_min_div (m := k + 1) (by omega) hx0 hx_end
  obtain ⟨hB_pos, hB_nz⟩ :=
    factor_pos_of_gt_neg_min_div (m := n - k) (Nat.sub_le n k) (sub_pos.mpr hx1) hy_end
  obtain ⟨hD_pos, hD_nz⟩ := factor_pos_of_gt_neg_min_div (m := n) le_rfl one_pos h1_end
  let SA : ℝ := ∑ j ∈ Finset.range (k + 1), (j : ℝ) / (x + (j : ℝ) * c)
  let SB : ℝ := ∑ j ∈ Finset.range (n - k), (j : ℝ) / (1 - x + (j : ℝ) * c)
  let SD : ℝ := ∑ j ∈ Finset.range n, (j : ℝ) / (1 + (j : ℝ) * c)
  have hdA : HasDerivAt (fun t ↦ Polynomial.ascStepFactorial x t (k + 1))
      (Polynomial.ascStepFactorial x c (k + 1) * SA) c :=
    Polynomial.hasDerivAt_ascStepFactorial_step hA_nz
  have hdB : HasDerivAt (fun t ↦ Polynomial.ascStepFactorial (1 - x) t (n - k))
      (Polynomial.ascStepFactorial (1 - x) c (n - k) * SB) c :=
    Polynomial.hasDerivAt_ascStepFactorial_step hB_nz
  have hdD : HasDerivAt (fun t ↦ Polynomial.ascStepFactorial 1 t n)
      (Polynomial.ascStepFactorial 1 c n * SD) c :=
    Polynomial.hasDerivAt_ascStepFactorial_step hD_nz
  let K : ℝ := ((k : ℝ) + 1) / (n : ℝ) * (n.choose (k + 1) : ℝ)
  have hK_pos : 0 < K := by
    have hchoose : 0 < (n.choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hderiv : HasDerivAt (kozniewskaRatio n k x)
      (K * (((Polynomial.ascStepFactorial x c (k + 1) * SA *
          Polynomial.ascStepFactorial (1 - x) c (n - k) +
          Polynomial.ascStepFactorial x c (k + 1) *
            (Polynomial.ascStepFactorial (1 - x) c (n - k) * SB)) *
          Polynomial.ascStepFactorial 1 c n -
          Polynomial.ascStepFactorial x c (k + 1) *
            Polynomial.ascStepFactorial (1 - x) c (n - k) *
            (Polynomial.ascStepFactorial 1 c n * SD)) /
        Polynomial.ascStepFactorial 1 c n ^ 2)) c := by
    unfold kozniewskaRatio
    exact ((hdA.mul hdB).div hdD hD_pos.ne').const_mul K
  rw [hderiv.deriv]
  have hsum_gt : SD < SA + SB := sum_div_polya_step_gt hx0 hx1 hn hk hc_int
  have hnum_eq :
      (Polynomial.ascStepFactorial x c (k + 1) * SA *
          Polynomial.ascStepFactorial (1 - x) c (n - k) +
          Polynomial.ascStepFactorial x c (k + 1) *
            (Polynomial.ascStepFactorial (1 - x) c (n - k) * SB)) *
          Polynomial.ascStepFactorial 1 c n -
          Polynomial.ascStepFactorial x c (k + 1) *
            Polynomial.ascStepFactorial (1 - x) c (n - k) *
            (Polynomial.ascStepFactorial 1 c n * SD) =
        Polynomial.ascStepFactorial x c (k + 1) *
          Polynomial.ascStepFactorial (1 - x) c (n - k) *
          Polynomial.ascStepFactorial 1 c n * (SA + SB - SD) := by ring
  rw [hnum_eq]
  have hdiff_pos : 0 < SA + SB - SD := sub_pos.mpr hsum_gt
  positivity

/-- Pointwise strict monotonicity of `polyaPartialCenteredSum`: for `0 < x < 1`, `2 ≤ n`,
`k ≤ n - 1`, and `-min x (1 - x) / (n - 1) ≤ c₁ < c₂`,
`polyaPartialCenteredSum n k x c₁ < polyaPartialCenteredSum n k x c₂`. -/
theorem polyaPartialCenteredSum_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 1) {c₁ c₂ : ℝ}
    (hc₁ : -min x (1 - x) / ((n : ℝ) - 1) ≤ c₁) (hc : c₁ < c₂) :
    polyaPartialCenteredSum n k x c₁ < polyaPartialCenteredSum n k x c₂ :=
  strictMonoOn_polyaPartialCenteredSum hx0 hx1 hn hk hc₁ (hc₁.trans hc.le) hc

private lemma polyaStepProb_one_eq (x c₁ c₂ : ℝ) (i : ℕ) :
    polyaStepProb 1 x (1 - x) c₁ i = polyaStepProb 1 x (1 - x) c₂ i := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [polyaStepProb_def]
  · rcases eq_or_ne i 1 with rfl | hi1
    · simp [polyaStepProb_def]
    · rw [polyaStepProb_of_gt (by omega), polyaStepProb_of_gt (by omega)]

/-- Non-strict monotonicity of `polyaPartialCenteredSum` across all `x ∈ [0, 1]`, `1 ≤ n`, `k ≤ n`,
and admissible steps `c₁ ≤ c₂` satisfying `x + (n ⊖ 1) c₁ ≥ 0` and `1 - x + (n ⊖ 1) c₁ ≥ 0`. -/
theorem polyaPartialCenteredSum_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c₁ ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c₁)
    (hc : c₁ ≤ c₂) :
    polyaPartialCenteredSum n k x c₁ ≤ polyaPartialCenteredSum n k x c₂ := by
  have hc₂ := endpoint_nonneg_mono hc₁ hc
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine le_of_eq ?_
    simp only [polyaPartialCenteredSum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [polyaStepProb_one_eq x c₁ c₂ i]
  · have hn2' : 2 ≤ n := hn2
    rcases eq_or_lt_of_le hk with rfl | hkn
    · have hd1 : Polynomial.ascStepFactorial 1 c₁ k ≠ 0 := by
        simpa only [add_sub_cancel] using
          (ascStepFactorial_add_pos_of_admissible (admissible_unit_of_nonneg hx hc₁)).ne'
      have hd2 : Polynomial.ascStepFactorial 1 c₂ k ≠ 0 := by
        simpa only [add_sub_cancel] using
          (ascStepFactorial_add_pos_of_admissible (admissible_unit_of_nonneg hx hc₂)).ne'
      rw [polyaPartialCenteredSum_self_eq_zero hn hd1,
        polyaPartialCenteredSum_self_eq_zero hn hd2]
    · have hk1 : k ≤ n - 1 := by omega
      have hn1_pos : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · have hc₁0 : 0 ≤ c₁ :=
          nonneg_of_mul_nonneg_right (by linarith [hc₁.1] : 0 ≤ ((n - 1 : ℕ) : ℝ) * c₁) hn1_pos
        have hc₂0 : 0 ≤ c₂ := hc₁0.trans hc
        have he1 : 0 < 1 + ((n - 1 : ℕ) : ℝ) * c₁ := by
          linarith [mul_nonneg hn1_pos.le hc₁0]
        have he2 : 0 < 1 + ((n - 1 : ℕ) : ℝ) * c₂ := by
          linarith [mul_nonneg hn1_pos.le hc₂0]
        refine le_of_eq ?_
        simp only [polyaPartialCenteredSum_apply, sub_zero]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [polyaStepProb_zero_left_of_pos one_pos he1 i,
            polyaStepProb_zero_left_of_pos one_pos he2 i]
      · rcases eq_or_lt_of_le hx.2 with rfl | hx1
        · have hc₁0 : 0 ≤ c₁ :=
            nonneg_of_mul_nonneg_right (by linarith [hc₁.2] : 0 ≤ ((n - 1 : ℕ) : ℝ) * c₁) hn1_pos
          have hc₂0 : 0 ≤ c₂ := hc₁0.trans hc
          have he1 : 0 < 1 + ((n - 1 : ℕ) : ℝ) * c₁ := by
            linarith [mul_nonneg hn1_pos.le hc₁0]
          have he2 : 0 < 1 + ((n - 1 : ℕ) : ℝ) * c₂ := by
            linarith [mul_nonneg hn1_pos.le hc₂0]
          refine le_of_eq ?_
          simp only [polyaPartialCenteredSum_apply, sub_self]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [polyaStepProb_zero_right_of_pos one_pos he1 i,
              polyaStepProb_zero_right_of_pos one_pos he2 i]
        · have hc₁_ge : -min x (1 - x) / ((n : ℝ) - 1) ≤ c₁ :=
            (isPolyaStepAdmissible_unit_iff_ge_neg_min_div hn2' hx).mp
              (admissible_unit_of_nonneg hx hc₁)
          exact (strictMonoOn_polyaPartialCenteredSum hx0 hx1 hn2' hk1).monotoneOn
            hc₁_ge (hc₁_ge.trans hc) hc

/-- For `x ∈ [0, 1]`, `1 ≤ n`, and `k ≤ n`, `polyaPartialCenteredSum n k x` is monotone on the
admissible step ray `{c : ℝ | 0 ≤ x + (n ⊖ 1) c ∧ 0 ≤ 1 - x + (n ⊖ 1) c}`. -/
theorem monotoneOn_polyaPartialCenteredSum {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    MonotoneOn (polyaPartialCenteredSum n k x)
      {c : ℝ | 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c} :=
  fun _ hc₁ _ _ hc ↦ polyaPartialCenteredSum_le hx hn hk hc₁ hc

/-- For `x ∈ [0, 1]`, `2 ≤ n`, `k ≤ n`, and `-min x (1 - x) / (n - 1) ≤ c₁ ≤ c₂`,
`polyaPartialCenteredSum n k x c₁ ≤ polyaPartialCenteredSum n k x c₂`. -/
theorem polyaPartialCenteredSum_le_of_ge_neg_min_div {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) {c₁ c₂ : ℝ}
    (hc₁ : -min x (1 - x) / ((n : ℝ) - 1) ≤ c₁) (hc : c₁ ≤ c₂) :
    polyaPartialCenteredSum n k x c₁ ≤ polyaPartialCenteredSum n k x c₂ := by
  have hadm := (isPolyaStepAdmissible_unit_iff_ge_neg_min_div hn hx).mpr hc₁
  exact polyaPartialCenteredSum_le hx (by omega) hk
    ((isPolyaStepAdmissible_unit_iff hx).mp hadm) hc

end PartialMomentMonotonicity

/-! ### Lower stop-loss characterization and convex ordering of Pólya laws -/

section PolyaConvexOrdering

private lemma integral_posPart_sub_eq_callPriceMeasure_add {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (t : ℝ) :
    ∫ y, max (t - y) 0 ∂μ = callPriceMeasure μ t + (t - ∫ y, y ∂μ) := by
  have hμ' : Integrable (fun y : ℝ ↦ y) μ := hμ
  have hpt : (fun y : ℝ ↦ max (t - y) 0) = fun y ↦ callPayoff t y + (t - y) := by
    ext y
    rw [callPayoff_apply]
    rcases le_total y t with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  rw [hpt, integral_add (f := callPayoff t) (g := fun y ↦ t - y)
      (integrable_callPayoff_of_integrable_id hμ t) ((integrable_const t).sub hμ'),
    ← callPriceMeasure_apply,
    integral_sub (f := fun _ ↦ t) (g := fun y ↦ y) (integrable_const t) hμ',
    integral_const, probReal_univ, one_smul]

/-- Lower stop-loss characterization of `ProbabilityTheory.IsConvexOrderLe`: for Borel probability
measures `μ` and `ν` on `ℝ` with integrable identities and equal means `∫ y, y ∂μ = ∫ y, y ∂ν`,
`IsConvexOrderLe μ ν` holds if and only if `∫ y, max (t - y) 0 ∂μ ≤ ∫ y, max (t - y) 0 ∂ν` for all
`t : ℝ`. -/
theorem isConvexOrderLe_iff_forall_integral_posPart_sub_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) :
    IsConvexOrderLe μ ν ↔ ∀ t : ℝ, ∫ y, max (t - y) 0 ∂μ ≤ ∫ y, max (t - y) 0 ∂ν := by
  rw [isConvexOrderLe_iff_isCallConvexOrder, isCallConvexOrder_iff]
  refine ⟨fun ⟨_, _, _, hcall⟩ t ↦ ?_, fun hput ↦ ⟨hμ, hν, hmean, fun t ↦ ?_⟩⟩
  · rw [integral_posPart_sub_eq_callPriceMeasure_add hμ t,
      integral_posPart_sub_eq_callPriceMeasure_add hν t, hmean]
    linarith [hcall t]
  · have h := hput t
    rw [integral_posPart_sub_eq_callPriceMeasure_add hμ t,
      integral_posPart_sub_eq_callPriceMeasure_add hν t, hmean] at h
    linarith

private noncomputable def polyaGridStopLossDiff (n : ℕ) (x c c' : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    ((k : ℝ) / n - (i : ℝ) / n) *
      (polyaStepProb n x (1 - x) c' i - polyaStepProb n x (1 - x) c i)

private lemma polyaGridStopLossDiff_comb {n : ℕ} (hn : 1 ≤ n) (x c c' : ℝ) (m : ℕ) :
    ((m : ℝ) + 1 - (n : ℝ) * x) * polyaGridStopLossDiff n x c c' m +
      ((n : ℝ) * x - (m : ℝ)) * polyaGridStopLossDiff n x c c' (m + 1) =
      polyaPartialCenteredSum n m x c' - polyaPartialCenteredSum n m x c := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsucc : polyaGridStopLossDiff n x c c' (m + 1) =
      ∑ i ∈ Finset.range (m + 1),
        (((m : ℝ) + 1) / n - (i : ℝ) / n) *
          (polyaStepProb n x (1 - x) c' i - polyaStepProb n x (1 - x) c i) := by
    rw [polyaGridStopLossDiff, Finset.sum_range_succ, sub_self, zero_mul, add_zero,
      Nat.cast_add, Nat.cast_one]
  rw [polyaGridStopLossDiff, hsucc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    polyaPartialCenteredSum_apply, polyaPartialCenteredSum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlin : ((m : ℝ) + 1 - (n : ℝ) * x) * ((m : ℝ) / n - (i : ℝ) / n) +
      ((n : ℝ) * x - (m : ℝ)) * (((m : ℝ) + 1) / n - (i : ℝ) / n) = x - (i : ℝ) / n := by
    field_simp [hn0]
    ring
  calc ((m : ℝ) + 1 - (n : ℝ) * x) *
          (((m : ℝ) / n - (i : ℝ) / n) *
            (polyaStepProb n x (1 - x) c' i - polyaStepProb n x (1 - x) c i)) +
        ((n : ℝ) * x - (m : ℝ)) *
          ((((m : ℝ) + 1) / n - (i : ℝ) / n) *
            (polyaStepProb n x (1 - x) c' i - polyaStepProb n x (1 - x) c i))
      = (((m : ℝ) + 1 - (n : ℝ) * x) * ((m : ℝ) / n - (i : ℝ) / n) +
          ((n : ℝ) * x - (m : ℝ)) * (((m : ℝ) + 1) / n - (i : ℝ) / n)) *
          (polyaStepProb n x (1 - x) c' i - polyaStepProb n x (1 - x) c i) := by ring
    _ = (x - (i : ℝ) / n) * polyaStepProb n x (1 - x) c' i -
          (x - (i : ℝ) / n) * polyaStepProb n x (1 - x) c i := by rw [hlin]; ring

private lemma polyaGridStopLossDiff_self {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {c c' : ℝ}
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c)
    (hcc' : c ≤ c') :
    polyaGridStopLossDiff n x c c' n = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hadm := admissible_unit_of_nonneg hx hc
  have hadm' := admissible_unit_of_nonneg hx (endpoint_nonneg_mono hc hcc')
  have hval : ∀ ξ : ℝ, IsPolyaStepAdmissible n x (1 - x) ξ →
      ∑ i ∈ Finset.range (n + 1), ((n : ℝ) / n - (i : ℝ) / n) * polyaStepProb n x (1 - x) ξ i =
        1 - x := by
    intro ξ hξ
    have hsplit : ∑ i ∈ Finset.range (n + 1),
          ((n : ℝ) / n - (i : ℝ) / n) * polyaStepProb n x (1 - x) ξ i =
        (∑ i ∈ Finset.range (n + 1), polyaStepProb n x (1 - x) ξ i) -
          (∑ i ∈ Finset.range (n + 1), (i : ℝ) * polyaStepProb n x (1 - x) ξ i) / (n : ℝ) := by
      rw [div_self hn0, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsplit, sum_polyaStepProb hξ, sum_mul_polyaStepProb hξ, add_sub_cancel, div_one,
      mul_div_cancel_left₀ x hn0]
  have hexp : polyaGridStopLossDiff n x c c' n =
      (∑ i ∈ Finset.range (n + 1),
        ((n : ℝ) / n - (i : ℝ) / n) * polyaStepProb n x (1 - x) c' i) -
      (∑ i ∈ Finset.range (n + 1),
        ((n : ℝ) / n - (i : ℝ) / n) * polyaStepProb n x (1 - x) c i) := by
    rw [polyaGridStopLossDiff, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
  rw [hexp, hval c' hadm', hval c hadm, sub_self]

/-- Grid lower stop-loss monotonicity: for `1 ≤ n`, `x ∈ [0, 1]`, `k ≤ n`, and admissible steps
`c ≤ c'`, the partial sum `∑ i ≤ k, (k / n - i / n) * polyaStepProb n x (1 - x) c i` is
non-decreasing in `c`. -/
theorem sum_sub_div_mul_polyaStepProb_le {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : k ≤ n) {c c' : ℝ}
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c)
    (hcc' : c ≤ c') :
    ∑ i ∈ Finset.range (k + 1), ((k : ℝ) / n - (i : ℝ) / n) * polyaStepProb n x (1 - x) c i ≤
      ∑ i ∈ Finset.range (k + 1), ((k : ℝ) / n - (i : ℝ) / n) * polyaStepProb n x (1 - x) c' i := by
  suffices hnn : 0 ≤ polyaGridStopLossDiff n x c c' k by
    have hexp : polyaGridStopLossDiff n x c c' k =
        (∑ i ∈ Finset.range (k + 1),
          ((k : ℝ) / n - (i : ℝ) / n) * polyaStepProb n x (1 - x) c' i) -
        (∑ i ∈ Finset.range (k + 1),
          ((k : ℝ) / n - (i : ℝ) / n) * polyaStepProb n x (1 - x) c i) := by
      rw [polyaGridStopLossDiff, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
    linarith
  rcases lt_or_ge (k : ℝ) ((n : ℝ) * x) with hlt | hge
  · induction k with
    | zero => simp [polyaGridStopLossDiff]
    | succ m ih =>
      have hm_lt : (m : ℝ) < (n : ℝ) * x := by push_cast at hlt; linarith
      have hm_nn : 0 ≤ polyaGridStopLossDiff n x c c' m := ih (Nat.le_of_succ_le hk) hm_lt
      have hcomb := polyaGridStopLossDiff_comb hn x c c' m
      have hM : 0 ≤ polyaPartialCenteredSum n m x c' - polyaPartialCenteredSum n m x c :=
        sub_nonneg.mpr (polyaPartialCenteredSum_le hx hn (Nat.le_of_succ_le hk) hc hcc')
      have hα_neg : (m : ℝ) + 1 - (n : ℝ) * x < 0 := by push_cast at hlt; linarith
      have h1α_pos : 0 < (n : ℝ) * x - (m : ℝ) := by linarith
      have hterm1 : ((m : ℝ) + 1 - (n : ℝ) * x) * polyaGridStopLossDiff n x c c' m ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hα_neg.le hm_nn
      exact nonneg_of_mul_nonneg_right (by linarith) h1α_pos
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    induction d generalizing k with
    | zero =>
      have hkn : k = n := by omega
      subst hkn
      exact (polyaGridStopLossDiff_self hn hx hc hcc').ge
    | succ d ih =>
      have hk1_le : k + 1 ≤ n := by omega
      have hk1_ge : (n : ℝ) * x ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hk1_nn : 0 ≤ polyaGridStopLossDiff n x c c' (k + 1) :=
        ih hk1_le hk1_ge (by omega)
      have hcomb := polyaGridStopLossDiff_comb hn x c c' k
      have hM : 0 ≤ polyaPartialCenteredSum n k x c' - polyaPartialCenteredSum n k x c :=
        sub_nonneg.mpr (polyaPartialCenteredSum_le hx hn hk hc hcc')
      have hα_pos : 0 < (k : ℝ) + 1 - (n : ℝ) * x := by linarith
      have h1α_np : (n : ℝ) * x - (k : ℝ) ≤ 0 := by linarith
      have hterm2 : ((n : ℝ) * x - (k : ℝ)) * polyaGridStopLossDiff n x c c' (k + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1α_np hk1_nn
      exact nonneg_of_mul_nonneg_right (by linarith) hα_pos

private lemma sum_polyaStepProb_mul_posPart_nat {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n)
    (x ξ : ℝ) :
    ∑ i ∈ Finset.range (n + 1), polyaStepProb n x (1 - x) ξ i * max ((m : ℝ) - (i : ℝ)) 0 =
      (n : ℝ) * ∑ i ∈ Finset.range (m + 1),
        ((m : ℝ) / n - (i : ℝ) / n) * polyaStepProb n x (1 - x) ξ i := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ∑ i ∈ Finset.range (m + 1),
        polyaStepProb n x (1 - x) ξ i * max ((m : ℝ) - (i : ℝ)) 0 =
      ∑ i ∈ Finset.range (n + 1),
        polyaStepProb n x (1 - x) ξ i * max ((m : ℝ) - (i : ℝ)) 0 := by
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hm 1)) fun i _ him ↦ ?_
    have hmi : (m : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (by simp at him; omega)
    rw [max_eq_right (sub_nonpos.mpr hmi), mul_zero]
  rw [← hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [max_eq_left (sub_nonneg.mpr him)]
  field_simp [hn0]

/-- Lower stop-loss monotonicity for `polyaUnitLaw` across all real thresholds `t : ℝ`: for
`1 ≤ n`, `x ∈ [0, 1]`, and admissible steps `c ≤ c'`,
`∫ y, max (t - y) 0 ∂(polyaUnitLaw n x c) ≤ ∫ y, max (t - y) 0 ∂(polyaUnitLaw n x c')`. -/
theorem integral_posPart_sub_polyaUnitLaw_le {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {c c' : ℝ}
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c)
    (hcc' : c ≤ c') (t : ℝ) :
    ∫ y, max (t - y) 0 ∂(polyaUnitLaw n x c) ≤
      ∫ y, max (t - y) 0 ∂(polyaUnitLaw n x c') := by
  have hc' := endpoint_nonneg_mono hc hcc'
  rw [integral_polyaUnitLaw hx hc, integral_polyaUnitLaw hx hc']
  rcases le_or_gt t 0 with ht0 | ht0
  · have hz : ∀ ξ : ℝ,
        ∑ k ∈ Finset.range (n + 1), polyaStepProb n x (1 - x) ξ k * max (t - (k : ℝ)) 0 = 0 := by
      intro ξ
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hle : t - (k : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [max_eq_right hle, mul_zero]
    rw [hz c, hz c']
  · rcases le_or_gt (n : ℝ) t with htn | htn
    · have hlin : ∀ {ξ : ℝ}, IsPolyaStepAdmissible n x (1 - x) ξ →
          ∑ k ∈ Finset.range (n + 1), polyaStepProb n x (1 - x) ξ k * max (t - (k : ℝ)) 0 =
            t - (n : ℝ) * x := by
        intro ξ hξ
        have hcongr : ∑ k ∈ Finset.range (n + 1),
              polyaStepProb n x (1 - x) ξ k * max (t - (k : ℝ)) 0 =
            t * (∑ k ∈ Finset.range (n + 1), polyaStepProb n x (1 - x) ξ k) -
              ∑ k ∈ Finset.range (n + 1), (k : ℝ) * polyaStepProb n x (1 - x) ξ k := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : (k : ℝ) ≤ (n : ℝ) :=
            Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          rw [max_eq_left (by linarith : 0 ≤ t - (k : ℝ))]
          ring
        rw [hcongr, sum_polyaStepProb hξ, sum_mul_polyaStepProb hξ, add_sub_cancel, div_one,
          mul_one]
      rw [hlin (admissible_unit_of_nonneg hx hc), hlin (admissible_unit_of_nonneg hx hc')]
    · let k : ℕ := ⌊t⌋₊
      have hk_le_t : (k : ℝ) ≤ t := Nat.floor_le ht0.le
      have ht_lt_succ : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
      have hk_lt_n : k < n := (Nat.floor_lt ht0.le).mpr htn
      let α : ℝ := (k : ℝ) + 1 - t
      have hα0 : 0 ≤ α := by dsimp [α]; linarith
      have h1α0 : 0 ≤ 1 - α := by dsimp [α]; linarith
      have hinterp : ∀ i : ℕ, max (t - (i : ℝ)) 0 =
          α * max ((k : ℝ) - (i : ℝ)) 0 + (1 - α) * max (((k + 1 : ℕ) : ℝ) - (i : ℝ)) 0 := by
        intro i
        rcases le_or_gt i k with hik | hik
        · have hi_le_k : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik
          have hi_le_succ : (i : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
          rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
          push_cast; dsimp [α]; ring
        · have hk1_le_i : ((k + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hik
          have hk_le_i : (k : ℝ) ≤ (i : ℝ) := by push_cast at hk1_le_i; linarith
          rw [max_eq_right (by push_cast at hk1_le_i; linarith),
            max_eq_right (by linarith), max_eq_right (by linarith)]
          ring
      have hdecomp : ∀ ξ : ℝ,
          ∑ i ∈ Finset.range (n + 1), polyaStepProb n x (1 - x) ξ i * max (t - (i : ℝ)) 0 =
            α * ((n : ℝ) * ∑ i ∈ Finset.range (k + 1),
                ((k : ℝ) / n - (i : ℝ) / n) * polyaStepProb n x (1 - x) ξ i) +
              (1 - α) * ((n : ℝ) * ∑ i ∈ Finset.range (k + 2),
                (((k + 1 : ℕ) : ℝ) / n - (i : ℝ) / n) * polyaStepProb n x (1 - x) ξ i) := by
        intro ξ
        simp_rw [hinterp, mul_add, mul_left_comm _ α, mul_left_comm _ (1 - α)]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_polyaStepProb_mul_posPart_nat hn hk_lt_n.le x ξ,
          sum_polyaStepProb_mul_posPart_nat hn hk_lt_n x ξ]
      rw [hdecomp c, hdecomp c']
      have hle_k := sum_sub_div_mul_polyaStepProb_le hn hx hk_lt_n.le hc hcc'
      have hle_succ := sum_sub_div_mul_polyaStepProb_le hn hx (k := k + 1) hk_lt_n hc hcc'
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_k (Nat.cast_nonneg n)) hα0)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_succ (Nat.cast_nonneg n)) h1α0)

/-- Convex ordering (`ProbabilityTheory.IsConvexOrderLe`) of unit-initial Pólya laws with respect
to the replacement parameter: for `x ∈ [0, 1]`, `1 ≤ n`, and admissible steps `c ≤ c'` satisfying
`x + (n ⊖ 1) c ≥ 0` and `1 - x + (n ⊖ 1) c ≥ 0`,
`IsConvexOrderLe (polyaUnitLaw n x c) (polyaUnitLaw n x c')`. -/
theorem isConvexOrderLe_polyaUnitLaw {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) {c c' : ℝ}
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c)
    (hcc' : c ≤ c') :
    IsConvexOrderLe (polyaUnitLaw n x c) (polyaUnitLaw n x c') := by
  have hc' := endpoint_nonneg_mono hc hcc'
  have : IsProbabilityMeasure (polyaUnitLaw n x c) := isProbabilityMeasure_polyaUnitLaw hx hc
  have : IsProbabilityMeasure (polyaUnitLaw n x c') := isProbabilityMeasure_polyaUnitLaw hx hc'
  have hmean : ∫ y, y ∂(polyaUnitLaw n x c) = ∫ y, y ∂(polyaUnitLaw n x c') := by
    rw [integral_id_polyaUnitLaw hx hc, integral_id_polyaUnitLaw hx hc']
  exact (isConvexOrderLe_iff_forall_integral_posPart_sub_le
    (integrable_polyaUnitLaw n x c id) (integrable_polyaUnitLaw n x c' id) hmean).mpr
    (integral_posPart_sub_polyaUnitLaw_le hn hx hc hcc')

/-- Convex ordering (`ProbabilityTheory.ConvexOrder`) of unit-initial Pólya laws with respect to
the replacement parameter: for `x ∈ [0, 1]`, `1 ≤ n`, and admissible steps `c ≤ c'` satisfying
`x + (n ⊖ 1) c ≥ 0` and `1 - x + (n ⊖ 1) c ≥ 0`,
`ConvexOrder (polyaUnitLaw n x c) (polyaUnitLaw n x c')`. -/
theorem convexOrder_polyaUnitLaw {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) {c c' : ℝ}
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c)
    (hcc' : c ≤ c') :
    ConvexOrder (polyaUnitLaw n x c) (polyaUnitLaw n x c') := by
  have : IsProbabilityMeasure (polyaUnitLaw n x c) := isProbabilityMeasure_polyaUnitLaw hx hc
  have : IsProbabilityMeasure (polyaUnitLaw n x c') :=
    isProbabilityMeasure_polyaUnitLaw hx (endpoint_nonneg_mono hc hcc')
  exact (isConvexOrderLe_polyaUnitLaw hx hn hc hcc').convexOrder

/-- Explicit lower-bound form of `Papers.arxiv_2201_05870.isConvexOrderLe_polyaUnitLaw` for
`n ≥ 2` and `-min x (1 - x) / (n - 1) ≤ c ≤ c'`. -/
theorem isConvexOrderLe_polyaUnitLaw_of_ge_neg_min_div {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 2 ≤ n) {c c' : ℝ}
    (hc : -min x (1 - x) / ((n : ℝ) - 1) ≤ c) (hcc' : c ≤ c') :
    IsConvexOrderLe (polyaUnitLaw n x c) (polyaUnitLaw n x c') := by
  have hadm := (isPolyaStepAdmissible_unit_iff_ge_neg_min_div hn hx).mpr hc
  exact isConvexOrderLe_polyaUnitLaw hx (by omega)
    ((isPolyaStepAdmissible_unit_iff hx).mp hadm) hcc'

/-- Explicit lower-bound form of `Papers.arxiv_2201_05870.convexOrder_polyaUnitLaw` for `n ≥ 2`
and `-min x (1 - x) / (n - 1) ≤ c ≤ c'`. -/
theorem convexOrder_polyaUnitLaw_of_ge_neg_min_div {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 2 ≤ n) {c c' : ℝ}
    (hc : -min x (1 - x) / ((n : ℝ) - 1) ≤ c) (hcc' : c ≤ c') :
    ConvexOrder (polyaUnitLaw n x c) (polyaUnitLaw n x c') := by
  have hadm := (isPolyaStepAdmissible_unit_iff_ge_neg_min_div hn hx).mpr hc
  exact convexOrder_polyaUnitLaw hx (by omega)
    ((isPolyaStepAdmissible_unit_iff hx).mp hadm) hcc'

/-- Random-variable expectation form of Pólya convex ordering: if `X : Ω → ℝ` under `P` and
`Y : Ω' → ℝ` under `P'` have laws `polyaUnitLaw n x c` and `polyaUnitLaw n x c'` with `x ∈ [0, 1]`,
`1 ≤ n`, and admissible steps `c ≤ c'`, then `∫ ω, φ (X ω) ∂P ≤ ∫ ω', φ (Y ω') ∂P'` for every
convex function `φ : ℝ → ℝ` on `Set.univ`. -/
theorem HasLaw.integral_convex_le_of_polyaUnitLaw
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    {n : ℕ} {x c c' : ℝ}
    (hX : HasLaw X (polyaUnitLaw n x c) P)
    (hY : HasLaw Y (polyaUnitLaw n x c') P')
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hn : 1 ≤ n)
    (hc : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c)
    (hcc' : c ≤ c') {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ∫ ω, φ (X ω) ∂P ≤ ∫ ω', φ (Y ω') ∂P' := by
  have h1 : ∫ ω, φ (X ω) ∂P = ∫ y, φ y ∂(polyaUnitLaw n x c) :=
    hX.integral_comp (integrable_polyaUnitLaw n x c φ).aestronglyMeasurable
  have h2 : ∫ ω', φ (Y ω') ∂P' = ∫ y, φ y ∂(polyaUnitLaw n x c') :=
    hY.integral_comp (integrable_polyaUnitLaw n x c' φ).aestronglyMeasurable
  rw [h1, h2]
  exact (isConvexOrderLe_polyaUnitLaw hx hn hc hcc').integral_le hφ
    (integrable_polyaUnitLaw n x c φ) (integrable_polyaUnitLaw n x c' φ)

end PolyaConvexOrdering

/-! ### Grid-convex expectation monotonicity on `[0, 1]` -/

section GridConvexMonotonicity

private def gridLowerHingeExt (a : ℕ → ℝ) (s : ℕ) (y : ℝ) : ℝ :=
  a (s + 1) - (a (s + 1) - a s) * (((s + 1 : ℕ) : ℝ) - y) +
    ∑ r ∈ Finset.range s,
      ((a (r + 2) - a (r + 1)) - (a (r + 1) - a r)) * max (((r + 1 : ℕ) : ℝ) - y) 0

private lemma gridLowerHingeExt_nat_eq (a : ℕ → ℝ) :
    ∀ (s k : ℕ), k ≤ s + 1 → gridLowerHingeExt a s (k : ℝ) = a k
  | 0, k, hk => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;>
      simp [gridLowerHingeExt]
  | s + 1, k, hk => by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp only [gridLowerHingeExt, sub_self, mul_zero, sub_zero]
      have hsum : ∑ r ∈ Finset.range (s + 1),
            ((a (r + 2) - a (r + 1)) - (a (r + 1) - a r)) *
              max (((r + 1 : ℕ) : ℝ) - ((s + 1 + 1 : ℕ) : ℝ)) 0 = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hr_le : ((r + 1 : ℕ) : ℝ) ≤ ((s + 1 + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by have := Finset.mem_range.mp hr; omega)
        rw [max_eq_right (sub_nonpos.mpr hr_le), mul_zero]
      rw [hsum, add_zero]
    · have hks : k ≤ s + 1 := Nat.lt_succ_iff.mp hlt
      have hks_real : (k : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hks
      have hstep : gridLowerHingeExt a (s + 1) (k : ℝ) = gridLowerHingeExt a s (k : ℝ) := by
        simp only [gridLowerHingeExt, Finset.sum_range_succ,
          max_eq_left (sub_nonneg.mpr hks_real)]
        push_cast
        ring
      rw [hstep, gridLowerHingeExt_nat_eq a s k hks]

private lemma convexOn_gridLowerHingeExt {a : ℕ → ℝ} {s : ℕ}
    (hsec : ∀ r < s, 0 ≤ (a (r + 2) - a (r + 1)) - (a (r + 1) - a r)) :
    ConvexOn ℝ Set.univ (gridLowerHingeExt a s) := by
  unfold gridLowerHingeExt
  have haff : ConvexOn ℝ Set.univ
      (fun y : ℝ ↦ a (s + 1) - (a (s + 1) - a s) * (((s + 1 : ℕ) : ℝ) - y)) := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ u v _ _ huv ↦ ?_⟩
    simp only [smul_eq_mul]
    have heq : a (s + 1) - (a (s + 1) - a s) * (((s + 1 : ℕ) : ℝ) - (u * y₁ + v * y₂)) =
        u * (a (s + 1) - (a (s + 1) - a s) * (((s + 1 : ℕ) : ℝ) - y₁)) +
          v * (a (s + 1) - (a (s + 1) - a s) * (((s + 1 : ℕ) : ℝ) - y₂)) := by
      calc a (s + 1) - (a (s + 1) - a s) * (((s + 1 : ℕ) : ℝ) - (u * y₁ + v * y₂))
          = 1 * (a (s + 1) - (a (s + 1) - a s) * ((s + 1 : ℕ) : ℝ)) +
              (a (s + 1) - a s) * (u * y₁ + v * y₂) := by ring
        _ = (u + v) * (a (s + 1) - (a (s + 1) - a s) * ((s + 1 : ℕ) : ℝ)) +
              (a (s + 1) - a s) * (u * y₁ + v * y₂) := by rw [huv]
        _ = u * (a (s + 1) - (a (s + 1) - a s) * (((s + 1 : ℕ) : ℝ) - y₁)) +
              v * (a (s + 1) - (a (s + 1) - a s) * (((s + 1 : ℕ) : ℝ) - y₂)) := by ring
    exact heq.le
  have hsum : ∀ m ≤ s, ConvexOn ℝ Set.univ (fun y : ℝ ↦
      ∑ r ∈ Finset.range m,
        ((a (r + 2) - a (r + 1)) - (a (r + 1) - a r)) * max (((r + 1 : ℕ) : ℝ) - y) 0) := by
    intro m hm
    induction m with
    | zero => simpa using convexOn_const (0 : ℝ) convex_univ
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      have hterm : ConvexOn ℝ Set.univ (fun y : ℝ ↦
          ((a (m + 2) - a (m + 1)) - (a (m + 1) - a m)) * max (((m + 1 : ℕ) : ℝ) - y) 0) := by
        have hhinge : ConvexOn ℝ Set.univ (fun y : ℝ ↦ max (((m + 1 : ℕ) : ℝ) - y) 0) :=
          ((convexOn_const _ convex_univ).sub (concaveOn_id convex_univ)).sup
            (convexOn_const 0 convex_univ)
        simpa only [smul_eq_mul] using hhinge.smul (hsec m (Nat.lt_of_succ_le hm))
      exact (ih (Nat.le_of_succ_le hm)).add hterm
  exact haff.add (hsum s le_rfl)

/-- Grid-convex expectation monotonicity on `[0, 1]`: for any function `f : ℝ → ℝ` convex on
`[0, 1]`, `x ∈ [0, 1]`, `1 ≤ n`, and admissible steps `c₁ ≤ c₂` satisfying
`x + (n ⊖ 1) c₁ ≥ 0` and `1 - x + (n ⊖ 1) c₁ ≥ 0`,
`∑ k ≤ n, f (k / n) * p_{n, x, 1 - x, c₁}(k) ≤ ∑ k ≤ n, f (k / n) * p_{n, x, 1 - x, c₂}(k)`. -/
theorem sum_polyaStepProb_mul_le_of_convexOn_Icc {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ x + ((n - 1 : ℕ) : ℝ) * c₁ ∧ 0 ≤ 1 - x + ((n - 1 : ℕ) : ℝ) * c₁)
    (hc : c₁ ≤ c₂) :
    ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * polyaStepProb n x (1 - x) c₁ k ≤
      ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * polyaStepProb n x (1 - x) c₂ k := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hn_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  let a : ℕ → ℝ := fun k ↦ f ((k : ℝ) / ((s + 1 : ℕ) : ℝ))
  have hmem : ∀ {k : ℕ}, k ≤ s + 1 → (k : ℝ) / ((s + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    exact ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)⟩
  have hsec : ∀ r < s, 0 ≤ (a (r + 2) - a (r + 1)) - (a (r + 1) - a r) := by
    intro r hr
    have hmid := hf.2 (hmem (by omega : r ≤ s + 1)) (hmem (by omega : r + 2 ≤ s + 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hpt : (1 / 2 : ℝ) * ((r : ℝ) / ((s + 1 : ℕ) : ℝ)) +
        (1 / 2 : ℝ) * (((r + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) =
        ((r + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hpt] at hmid
    dsimp [a]
    linarith
  have hg_conv : ConvexOn ℝ Set.univ (gridLowerHingeExt a s) := convexOn_gridLowerHingeExt hsec
  have hc₂ := endpoint_nonneg_mono hc₁ hc
  have hle := (isConvexOrderLe_polyaUnitLaw hx hn hc₁ hc).integral_le hg_conv
    (integrable_polyaUnitLaw (s + 1) x c₁ _) (integrable_polyaUnitLaw (s + 1) x c₂ _)
  rw [integral_polyaUnitLaw hx hc₁, integral_polyaUnitLaw hx hc₂] at hle
  have hrew : ∀ ξ : ℝ,
      ∑ k ∈ Finset.range (s + 1 + 1),
        polyaStepProb (s + 1) x (1 - x) ξ k * gridLowerHingeExt a s (k : ℝ) =
      ∑ k ∈ Finset.range (s + 1 + 1),
        f ((k : ℝ) / ((s + 1 : ℕ) : ℝ)) * polyaStepProb (s + 1) x (1 - x) ξ k := by
    intro ξ
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [gridLowerHingeExt_nat_eq a s k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_comm]
  rwa [hrew c₁, hrew c₂] at hle

/-- Explicit lower-bound form of
`Papers.arxiv_2201_05870.sum_polyaStepProb_mul_le_of_convexOn_Icc` for `2 ≤ n` and
`-min x (1 - x) / (n - 1) ≤ c₁ ≤ c₂`. -/
theorem sum_polyaStepProb_mul_le_of_convexOn_Icc_of_ge_neg_min_div {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 2 ≤ n) {c₁ c₂ : ℝ}
    (hc₁ : -min x (1 - x) / ((n : ℝ) - 1) ≤ c₁) (hc : c₁ ≤ c₂) :
    ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * polyaStepProb n x (1 - x) c₁ k ≤
      ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * polyaStepProb n x (1 - x) c₂ k := by
  have hadm := (isPolyaStepAdmissible_unit_iff_ge_neg_min_div hn hx).mpr hc₁
  exact sum_polyaStepProb_mul_le_of_convexOn_Icc hf hx (by omega)
    ((isPolyaStepAdmissible_unit_iff hx).mp hadm) hc

end GridConvexMonotonicity

/-! ### Concrete witnesses and sharpness checks -/

section SharpnessAndWitnesses

/-- Sharpness of `k ≤ n - 1` in `Papers.arxiv_2201_05870.polyaPartialCenteredSum_lt`: at the top
index `k = n` (`n ≥ 2`), `polyaPartialCenteredSum n n x` is identically zero across all admissible
steps, so strict monotonicity fails even when `0 < x < 1` and `c₁ < c₂`. -/
theorem not_polyaPartialCenteredSum_lt_self {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {n : ℕ} (hn : 2 ≤ n) {c₁ c₂ : ℝ}
    (hc₁ : -min x (1 - x) / ((n : ℝ) - 1) ≤ c₁) (hc : c₁ ≤ c₂) :
    ¬ polyaPartialCenteredSum n n x c₁ < polyaPartialCenteredSum n n x c₂ := by
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
  have hd1 : Polynomial.ascStepFactorial 1 c₁ n ≠ 0 := by
    simpa only [add_sub_cancel] using (ascStepFactorial_add_pos_of_admissible
      ((isPolyaStepAdmissible_unit_iff_ge_neg_min_div hn hx).mpr hc₁)).ne'
  have hd2 : Polynomial.ascStepFactorial 1 c₂ n ≠ 0 := by
    simpa only [add_sub_cancel] using (ascStepFactorial_add_pos_of_admissible
      ((isPolyaStepAdmissible_unit_iff_ge_neg_min_div hn hx).mpr (hc₁.trans hc))).ne'
  rw [polyaPartialCenteredSum_self_eq_zero (by omega) hd1,
    polyaPartialCenteredSum_self_eq_zero (by omega) hd2]
  exact lt_irrefl 0

/-- Concrete non-vacuity and step-direction sharpness at `n = 2`, `x = 1 / 2`: the extreme
depletion step `c = -1 / 2` strictly precedes `c' = 1` in both `polyaPartialCenteredSum 2 0 (1 / 2)`
and `ConvexOrder (polyaUnitLaw 2 (1 / 2) ·)`, whereas reversing the step order fails
`ConvexOrder`. -/
theorem polyaUnitLaw_two_half_witness_and_sharpness :
    polyaPartialCenteredSum 2 0 (1 / 2) (-1 / 2) < polyaPartialCenteredSum 2 0 (1 / 2) 1 ∧
      ConvexOrder (polyaUnitLaw 2 (1 / 2) (-1 / 2)) (polyaUnitLaw 2 (1 / 2) 1) ∧
      ¬ ConvexOrder (polyaUnitLaw 2 (1 / 2) 1) (polyaUnitLaw 2 (1 / 2) (-1 / 2)) := by
  have hc₀ : -min (1 / 2 : ℝ) (1 - 1 / 2) / ((2 : ℝ) - 1) ≤ (-1 / 2 : ℝ) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, min_self]
    norm_num
  refine ⟨polyaPartialCenteredSum_lt (by norm_num) (by norm_num) (by decide) (by decide) hc₀
      (by norm_num),
    convexOrder_polyaUnitLaw_of_ge_neg_min_div ⟨by norm_num, by norm_num⟩ (by decide) hc₀
      (by norm_num),
    ?_⟩
  rw [polyaUnitLaw_def, polyaUnitLaw_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  exact not_convexOrder_polyaStepLaw_two_half_one_neg_half

end SharpnessAndWitnesses

end Papers.arxiv_2201_05870
