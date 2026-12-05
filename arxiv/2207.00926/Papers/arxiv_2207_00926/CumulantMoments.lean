module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.HermiteDerivatives
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.CumulantReduction

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# Higher-Order Rejection Cumulants and Fubini Omission Lemma for `arXiv:2207.00926v1`

This module defines the two-sided Hermite coefficient differences `dCoef1`, `dCoef2`, `dCoef3`, the
third- and fourth-order joint cumulant expectations `cumul3` and `cumul4`, the pairwise
distinctness predicates `Distinct3` and `Distinct4`, and proves polynomial moment expansions
(`cumul3_eq`, `cumul4_eq`) as well as the `piFinSuccAbove` coordinate-omission annihilation lemma
`stdPolyExpect_eq_zero_of_omit` used in evaluating cubic Taylor expansions for `d = 3, 4`.

## Main declarations

- `Papers.arxiv_2207_00926.dCoef1`, `dCoef2`, `dCoef3`: Hermite difference coefficients
  $C_{t/2}(k) - C_{1-t/2}(k)$ for $k = 1, 2, 3$ with zero-mean vanishing and uniform bounds.
- `Papers.arxiv_2207_00926.cumul3`, `cumul4`: centered 3- and 4-indicator expectations together
  with uncentered expansions `cumul3_eq` and `cumul4_eq`.
- `Papers.arxiv_2207_00926.stdPolyInt_of_abs_le`,
  `Papers.arxiv_2207_00926.stdPolyExpect_eq_zero_of_omit`: standard-normal integrability and
  Fubini annihilation for functions omitting at least one coordinate.
- `Papers.arxiv_2207_00926.Distinct3`, `Papers.arxiv_2207_00926.Distinct4`: pairwise
  distinctness predicates for 3- and 4-tuples.

## Source correspondence

- `Supp.tex` Section 2: expansions `\label{eq-lem6-1}` (lines 421–427), `\label{eq-lem6-5}`
  (lines 478–482), and Lemma `\label{lem-5}` (lines 562–574).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

/-! ### Hermite Difference Coefficients `dCoef1`, `dCoef2`, `dCoef3` -/

section HermiteDiffCoefs

/-- First-order Hermite coefficient difference `C^a_{t/2}(1) - C^a_{1-t/2}(1)`. -/
def dCoef1 (t m : ℝ) : ℝ :=
  Ccoef t m 1 - Ccoef (2 - t) m 1

/-- Definitional equality for `dCoef1`. -/
theorem dCoef1_def (t m : ℝ) :
    dCoef1 t m = Ccoef t m 1 - Ccoef (2 - t) m 1 :=
  rfl

/-- Second-order Hermite coefficient difference `C^a_{t/2}(2) - C^a_{1-t/2}(2)`. -/
def dCoef2 (t m : ℝ) : ℝ :=
  Ccoef t m 2 - Ccoef (2 - t) m 2

/-- Definitional equality for `dCoef2`. -/
theorem dCoef2_def (t m : ℝ) :
    dCoef2 t m = Ccoef t m 2 - Ccoef (2 - t) m 2 :=
  rfl

/-- Third-order Hermite coefficient difference `C^a_{t/2}(3) - C^a_{1-t/2}(3)`. -/
def dCoef3 (t m : ℝ) : ℝ :=
  Ccoef t m 3 - Ccoef (2 - t) m 3

/-- Definitional equality for `dCoef3`. -/
theorem dCoef3_def (t m : ℝ) :
    dCoef3 t m = Ccoef t m 3 - Ccoef (2 - t) m 3 :=
  rfl

/-- Under zero mean (`m = 0`), `dCoef1 t 0 = 0` for `t ∈ (0, 1)`. -/
@[simp]
theorem dCoef1_zero {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : dCoef1 t 0 = 0 :=
  Ccoef_diff_zero_odd ht (by decide)

/-- Under zero mean (`m = 0`), `dCoef3 t 0 = 0` for `t ∈ (0, 1)`. -/
@[simp]
theorem dCoef3_zero {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : dCoef3 t 0 = 0 :=
  Ccoef_diff_zero_odd ht (by decide)

/-- Uniform upper bound constant for `|dCoef1 t m|`. -/
def dCoef1Bound : ℝ :=
  (abs_Ccoef_diff_le (k := 1) le_rfl).choose

/-- `0 ≤ dCoef1Bound`. -/
theorem dCoef1Bound_nonneg : 0 ≤ dCoef1Bound :=
  (abs_Ccoef_diff_le (k := 1) le_rfl).choose_spec.1

/-- Universal bound `|dCoef1 t m| ≤ dCoef1Bound`. -/
theorem abs_dCoef1_le (t m : ℝ) : |dCoef1 t m| ≤ dCoef1Bound :=
  (abs_Ccoef_diff_le (k := 1) le_rfl).choose_spec.2 t m

/-- Uniform upper bound constant for `|dCoef2 t m|`. -/
def dCoef2Bound : ℝ :=
  (abs_Ccoef_diff_le (k := 2) (by decide)).choose

/-- `0 ≤ dCoef2Bound`. -/
theorem dCoef2Bound_nonneg : 0 ≤ dCoef2Bound :=
  (abs_Ccoef_diff_le (k := 2) (by decide)).choose_spec.1

/-- Universal bound `|dCoef2 t m| ≤ dCoef2Bound`. -/
theorem abs_dCoef2_le (t m : ℝ) : |dCoef2 t m| ≤ dCoef2Bound :=
  (abs_Ccoef_diff_le (k := 2) (by decide)).choose_spec.2 t m

/-- Uniform upper bound constant for `|dCoef3 t m|`. -/
def dCoef3Bound : ℝ :=
  (abs_Ccoef_diff_le (k := 3) (by decide)).choose

/-- `0 ≤ dCoef3Bound`. -/
theorem dCoef3Bound_nonneg : 0 ≤ dCoef3Bound :=
  (abs_Ccoef_diff_le (k := 3) (by decide)).choose_spec.1

/-- Universal bound `|dCoef3 t m| ≤ dCoef3Bound`. -/
theorem abs_dCoef3_le (t m : ℝ) : |dCoef3 t m| ≤ dCoef3Bound :=
  (abs_Ccoef_diff_le (k := 3) (by decide)).choose_spec.2 t m

end HermiteDiffCoefs

/-! ### Third- and Fourth-Order Cumulants and Algebraic Expansions -/

section Cumulants

/-- Centered third-order product moment
`E[(t_i - E t_i) (t_j - E t_j) (t_k - E t_k)]` of rejection indicators. -/
def cumul3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (t : ℝ) (Z : Ω → EuclideanSpace ℝ (Fin p)) (i j k : Fin p) : ℝ :=
  ∫ ω, (testInd t (Z ω) i - ∫ ω', testInd t (Z ω') i ∂P) *
    (testInd t (Z ω) j - ∫ ω', testInd t (Z ω') j ∂P) *
    (testInd t (Z ω) k - ∫ ω', testInd t (Z ω') k ∂P) ∂P

/-- Definitional equality for `cumul3`. -/
theorem cumul3_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (t : ℝ) (Z : Ω → EuclideanSpace ℝ (Fin p)) (i j k : Fin p) :
    cumul3 P t Z i j k =
      ∫ ω, (testInd t (Z ω) i - ∫ ω', testInd t (Z ω') i ∂P) *
        (testInd t (Z ω) j - ∫ ω', testInd t (Z ω') j ∂P) *
        (testInd t (Z ω) k - ∫ ω', testInd t (Z ω') k ∂P) ∂P :=
  rfl

/-- Centered fourth-order product expectation
`E[(t_i - E t_i) (t_j - E t_j) (t_k - E t_k) (t_l - E t_l)]` of rejection indicators. -/
def cumul4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (t : ℝ) (Z : Ω → EuclideanSpace ℝ (Fin p)) (i j k l : Fin p) : ℝ :=
  ∫ ω, (testInd t (Z ω) i - ∫ ω', testInd t (Z ω') i ∂P) *
    (testInd t (Z ω) j - ∫ ω', testInd t (Z ω') j ∂P) *
    (testInd t (Z ω) k - ∫ ω', testInd t (Z ω') k ∂P) *
    (testInd t (Z ω) l - ∫ ω', testInd t (Z ω') l ∂P) ∂P

/-- Definitional equality for `cumul4`. -/
theorem cumul4_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (t : ℝ) (Z : Ω → EuclideanSpace ℝ (Fin p)) (i j k l : Fin p) :
    cumul4 P t Z i j k l =
      ∫ ω, (testInd t (Z ω) i - ∫ ω', testInd t (Z ω') i ∂P) *
        (testInd t (Z ω) j - ∫ ω', testInd t (Z ω') j ∂P) *
        (testInd t (Z ω) k - ∫ ω', testInd t (Z ω') k ∂P) *
        (testInd t (Z ω) l - ∫ ω', testInd t (Z ω') l ∂P) ∂P :=
  rfl

private lemma integrable_testInd_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P)
    (t : ℝ) (i : Fin p) :
    Integrable (fun ω => testInd t (Z ω) i) P :=
  (memLp_testInd hZ t i 1).integrable le_rfl

private lemma integrable_testInd_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p d : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P)
    (t : ℝ) (idx : Fin d → Fin p) :
    Integrable (fun ω => ∏ a : Fin d, testInd t (Z ω) (idx a)) P := by
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin p) => ∏ a : Fin d, testInd t z (idx a)) :=
    Finset.measurable_prod Finset.univ fun a _ => measurable_testInd t (idx a)
  refine Integrable.of_bound (hm.comp_aemeasurable hZ).aestronglyMeasurable 1
    (ae_of_all P fun ω => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc ∏ a : Fin d, |testInd t (Z ω) (idx a)|
      ≤ ∏ _a : Fin d, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          fun a _ => by simpa [Real.norm_eq_abs] using norm_testInd_le_one t (Z ω) (idx a)
    _ = 1 := by simp

private lemma integrable_testInd_mul2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P)
    (t : ℝ) (i j : Fin p) :
    Integrable (fun ω => testInd t (Z ω) i * testInd t (Z ω) j) P := by
  simpa [Fin.prod_univ_two] using integrable_testInd_prod hZ t ![i, j]

private lemma integrable_testInd_mul3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P)
    (t : ℝ) (i j k : Fin p) :
    Integrable (fun ω => testInd t (Z ω) i * testInd t (Z ω) j * testInd t (Z ω) k) P := by
  simpa [Fin.prod_univ_three, mul_assoc] using integrable_testInd_prod hZ t ![i, j, k]

private lemma integrable_testInd_mul4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P)
    (t : ℝ) (i j k l : Fin p) :
    Integrable (fun ω =>
      testInd t (Z ω) i * testInd t (Z ω) j * testInd t (Z ω) k * testInd t (Z ω) l) P := by
  simpa [Fin.prod_univ_four, mul_assoc] using integrable_testInd_prod hZ t ![i, j, k, l]

private lemma integral_add_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    ∫ ω, (f ω + g ω) ∂P = (∫ ω, f ω ∂P) + ∫ ω, g ω ∂P :=
  integral_add hf hg

private lemma integral_sub_fn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    ∫ ω, (f ω - g ω) ∂P = (∫ ω, f ω ∂P) - ∫ ω, g ω ∂P :=
  integral_sub hf hg

/-- Expanded uncentered moment formula for `cumul3` (`Supp.tex:566`). -/
theorem cumul3_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P) (t : ℝ) (i j k : Fin p) :
    cumul3 P t Z i j k =
      (∫ ω, testInd t (Z ω) i * testInd t (Z ω) j * testInd t (Z ω) k ∂P) -
        (∫ ω, testInd t (Z ω) i * testInd t (Z ω) j ∂P) * (∫ ω, testInd t (Z ω) k ∂P) -
        (∫ ω, testInd t (Z ω) i * testInd t (Z ω) k ∂P) * (∫ ω, testInd t (Z ω) j ∂P) -
        (∫ ω, testInd t (Z ω) j * testInd t (Z ω) k ∂P) * (∫ ω, testInd t (Z ω) i ∂P) +
        2 * (∫ ω, testInd t (Z ω) i ∂P) * (∫ ω, testInd t (Z ω) j ∂P) *
          (∫ ω, testInd t (Z ω) k ∂P) := by
  let X : Fin p → Ω → ℝ := fun a ω => testInd t (Z ω) a
  let m : Fin p → ℝ := fun a => ∫ ω, X a ω ∂P
  have h1 : ∀ a, Integrable (X a) P := fun a => integrable_testInd_const hZ t a
  have h2 : ∀ a b, Integrable (fun ω => X a ω * X b ω) P := fun a b =>
    integrable_testInd_mul2 hZ t a b
  have h3 : Integrable (fun ω => X i ω * X j ω * X k ω) P := integrable_testInd_mul3 hZ t i j k
  have hid : (fun ω => (X i ω - m i) * (X j ω - m j) * (X k ω - m k)) =
      fun ω => (X i ω * X j ω * X k ω - m k * (X i ω * X j ω) - m j * (X i ω * X k ω) -
        m i * (X j ω * X k ω)) + (m j * m k * X i ω + m i * m k * X j ω +
          m i * m j * X k ω - m i * m j * m k) := by
    ext ω; ring
  have hint1 : Integrable (fun ω => X i ω * X j ω * X k ω - m k * (X i ω * X j ω)) P :=
    h3.sub ((h2 i j).const_mul _)
  have hint2 : Integrable (fun ω =>
      X i ω * X j ω * X k ω - m k * (X i ω * X j ω) - m j * (X i ω * X k ω)) P :=
    hint1.sub ((h2 i k).const_mul _)
  have hintA : Integrable (fun ω => X i ω * X j ω * X k ω - m k * (X i ω * X j ω) -
      m j * (X i ω * X k ω) - m i * (X j ω * X k ω)) P :=
    hint2.sub ((h2 j k).const_mul _)
  have hintB1 : Integrable (fun ω => m j * m k * X i ω + m i * m k * X j ω) P :=
    ((h1 i).const_mul _).add ((h1 j).const_mul _)
  have hintB2 : Integrable (fun ω =>
      m j * m k * X i ω + m i * m k * X j ω + m i * m j * X k ω) P :=
    hintB1.add ((h1 k).const_mul _)
  have hintB : Integrable (fun ω => m j * m k * X i ω + m i * m k * X j ω +
      m i * m j * X k ω - m i * m j * m k) P :=
    hintB2.sub (integrable_const _)
  rw [cumul3_def]
  change ∫ ω, (X i ω - m i) * (X j ω - m j) * (X k ω - m k) ∂P = _
  rw [hid, integral_add_fn hintA hintB,
    integral_sub_fn hint2 ((h2 j k).const_mul _),
    integral_sub_fn hint1 ((h2 i k).const_mul _),
    integral_sub_fn h3 ((h2 i j).const_mul _),
    integral_sub_fn hintB2 (integrable_const _),
    integral_add_fn hintB1 ((h1 k).const_mul _),
    integral_add_fn ((h1 i).const_mul _) ((h1 j).const_mul _)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  change (∫ ω, X i ω * X j ω * X k ω ∂P) - m k * ∫ ω, X i ω * X j ω ∂P -
      m j * ∫ ω, X i ω * X k ω ∂P - m i * ∫ ω, X j ω * X k ω ∂P +
      (m j * m k * m i + m i * m k * m j + m i * m j * m k - m i * m j * m k) = _
  ring

/-- Expanded uncentered moment formula for `cumul4` (`Supp.tex:409-411`, `eq-lem7-2`). -/
theorem cumul4_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P) (t : ℝ)
    (i j k l : Fin p) :
    cumul4 P t Z i j k l =
      (∫ ω, testInd t (Z ω) i * testInd t (Z ω) j * testInd t (Z ω) k * testInd t (Z ω) l ∂P) -
        (∫ ω, testInd t (Z ω) i * testInd t (Z ω) j * testInd t (Z ω) k ∂P) *
          (∫ ω, testInd t (Z ω) l ∂P) -
        (∫ ω, testInd t (Z ω) i * testInd t (Z ω) j * testInd t (Z ω) l ∂P) *
          (∫ ω, testInd t (Z ω) k ∂P) -
        (∫ ω, testInd t (Z ω) i * testInd t (Z ω) k * testInd t (Z ω) l ∂P) *
          (∫ ω, testInd t (Z ω) j ∂P) -
        (∫ ω, testInd t (Z ω) j * testInd t (Z ω) k * testInd t (Z ω) l ∂P) *
          (∫ ω, testInd t (Z ω) i ∂P) +
        (∫ ω, testInd t (Z ω) i * testInd t (Z ω) j ∂P) * (∫ ω, testInd t (Z ω) k ∂P) *
          (∫ ω, testInd t (Z ω) l ∂P) +
        (∫ ω, testInd t (Z ω) i * testInd t (Z ω) k ∂P) * (∫ ω, testInd t (Z ω) j ∂P) *
          (∫ ω, testInd t (Z ω) l ∂P) +
        (∫ ω, testInd t (Z ω) i * testInd t (Z ω) l ∂P) * (∫ ω, testInd t (Z ω) j ∂P) *
          (∫ ω, testInd t (Z ω) k ∂P) +
        (∫ ω, testInd t (Z ω) j * testInd t (Z ω) k ∂P) * (∫ ω, testInd t (Z ω) i ∂P) *
          (∫ ω, testInd t (Z ω) l ∂P) +
        (∫ ω, testInd t (Z ω) j * testInd t (Z ω) l ∂P) * (∫ ω, testInd t (Z ω) i ∂P) *
          (∫ ω, testInd t (Z ω) k ∂P) +
        (∫ ω, testInd t (Z ω) k * testInd t (Z ω) l ∂P) * (∫ ω, testInd t (Z ω) i ∂P) *
          (∫ ω, testInd t (Z ω) j ∂P) -
        3 * (∫ ω, testInd t (Z ω) i ∂P) * (∫ ω, testInd t (Z ω) j ∂P) *
          (∫ ω, testInd t (Z ω) k ∂P) * (∫ ω, testInd t (Z ω) l ∂P) := by
  let X : Fin p → Ω → ℝ := fun a ω => testInd t (Z ω) a
  let m : Fin p → ℝ := fun a => ∫ ω, X a ω ∂P
  have h1 : ∀ a, Integrable (X a) P := fun a => integrable_testInd_const hZ t a
  have h2 : ∀ a b, Integrable (fun ω => X a ω * X b ω) P := fun a b =>
    integrable_testInd_mul2 hZ t a b
  have h3 : ∀ a b c, Integrable (fun ω => X a ω * X b ω * X c ω) P := fun a b c =>
    integrable_testInd_mul3 hZ t a b c
  have h4 : Integrable (fun ω => X i ω * X j ω * X k ω * X l ω) P :=
    integrable_testInd_mul4 hZ t i j k l
  let fA1 : Ω → ℝ := fun ω => X i ω * X j ω * X k ω * X l ω - m l * (X i ω * X j ω * X k ω)
  let fA2 : Ω → ℝ := fun ω => fA1 ω - m k * (X i ω * X j ω * X l ω)
  let fA3 : Ω → ℝ := fun ω => fA2 ω - m j * (X i ω * X k ω * X l ω)
  let fA : Ω → ℝ := fun ω => fA3 ω - m i * (X j ω * X k ω * X l ω)
  have hfA1 : Integrable fA1 P := h4.sub ((h3 i j k).const_mul _)
  have hfA2 : Integrable fA2 P := hfA1.sub ((h3 i j l).const_mul _)
  have hfA3 : Integrable fA3 P := hfA2.sub ((h3 i k l).const_mul _)
  have hfA : Integrable fA P := hfA3.sub ((h3 j k l).const_mul _)
  let fB1 : Ω → ℝ := fun ω => (m k * m l) * (X i ω * X j ω) + (m j * m l) * (X i ω * X k ω)
  let fB2 : Ω → ℝ := fun ω => fB1 ω + (m j * m k) * (X i ω * X l ω)
  let fB3 : Ω → ℝ := fun ω => fB2 ω + (m i * m l) * (X j ω * X k ω)
  let fB4 : Ω → ℝ := fun ω => fB3 ω + (m i * m k) * (X j ω * X l ω)
  let fB : Ω → ℝ := fun ω => fB4 ω + (m i * m j) * (X k ω * X l ω)
  have hfB1 : Integrable fB1 P := ((h2 i j).const_mul _).add ((h2 i k).const_mul _)
  have hfB2 : Integrable fB2 P := hfB1.add ((h2 i l).const_mul _)
  have hfB3 : Integrable fB3 P := hfB2.add ((h2 j k).const_mul _)
  have hfB4 : Integrable fB4 P := hfB3.add ((h2 j l).const_mul _)
  have hfB : Integrable fB P := hfB4.add ((h2 k l).const_mul _)
  let fC1 : Ω → ℝ := fun ω => m j * m k * m l * X i ω + m i * m k * m l * X j ω
  let fC2 : Ω → ℝ := fun ω => fC1 ω + m i * m j * m l * X k ω
  let fC3 : Ω → ℝ := fun ω => fC2 ω + m i * m j * m k * X l ω
  let fC : Ω → ℝ := fun ω => fC3 ω - m i * m j * m k * m l
  have hfC1 : Integrable fC1 P := ((h1 i).const_mul _).add ((h1 j).const_mul _)
  have hfC2 : Integrable fC2 P := hfC1.add ((h1 k).const_mul _)
  have hfC3 : Integrable fC3 P := hfC2.add ((h1 l).const_mul _)
  have hfC : Integrable fC P := hfC3.sub (integrable_const _)
  have hfAB : Integrable (fun ω => fA ω + fB ω) P := hfA.add hfB
  have hid : (fun ω => (X i ω - m i) * (X j ω - m j) * (X k ω - m k) * (X l ω - m l)) =
      fun ω => fA ω + fB ω - fC ω := by
    ext ω; dsimp only [fA, fA3, fA2, fA1, fB, fB4, fB3, fB2, fB1, fC, fC3, fC2, fC1]; ring
  rw [cumul4_def]
  change ∫ ω, (X i ω - m i) * (X j ω - m j) * (X k ω - m k) * (X l ω - m l) ∂P = _
  rw [hid, integral_sub_fn hfAB hfC, integral_add_fn hfA hfB]
  have intA : ∫ ω, fA ω ∂P =
      (∫ ω, X i ω * X j ω * X k ω * X l ω ∂P) - m l * (∫ ω, X i ω * X j ω * X k ω ∂P) -
        m k * (∫ ω, X i ω * X j ω * X l ω ∂P) - m j * (∫ ω, X i ω * X k ω * X l ω ∂P) -
        m i * (∫ ω, X j ω * X k ω * X l ω ∂P) := by
    dsimp only [fA, fA3, fA2, fA1]
    rw [integral_sub_fn hfA3 ((h3 j k l).const_mul _),
      integral_sub_fn hfA2 ((h3 i k l).const_mul _),
      integral_sub_fn hfA1 ((h3 i j l).const_mul _),
      integral_sub_fn h4 ((h3 i j k).const_mul _)]
    simp_rw [integral_const_mul]
  have intB : ∫ ω, fB ω ∂P =
      (m k * m l) * (∫ ω, X i ω * X j ω ∂P) + (m j * m l) * (∫ ω, X i ω * X k ω ∂P) +
        (m j * m k) * (∫ ω, X i ω * X l ω ∂P) + (m i * m l) * (∫ ω, X j ω * X k ω ∂P) +
        (m i * m k) * (∫ ω, X j ω * X l ω ∂P) + (m i * m j) * (∫ ω, X k ω * X l ω ∂P) := by
    dsimp only [fB, fB4, fB3, fB2, fB1]
    rw [integral_add_fn hfB4 ((h2 k l).const_mul _),
      integral_add_fn hfB3 ((h2 j l).const_mul _),
      integral_add_fn hfB2 ((h2 j k).const_mul _),
      integral_add_fn hfB1 ((h2 i l).const_mul _),
      integral_add_fn ((h2 i j).const_mul _) ((h2 i k).const_mul _)]
    simp_rw [integral_const_mul]
  have intC : ∫ ω, fC ω ∂P = 3 * m i * m j * m k * m l := by
    dsimp only [fC, fC3, fC2, fC1]
    rw [integral_sub_fn hfC3 (integrable_const _),
      integral_add_fn hfC2 ((h1 l).const_mul _),
      integral_add_fn hfC1 ((h1 k).const_mul _),
      integral_add_fn ((h1 i).const_mul _) ((h1 j).const_mul _),
      integral_const, probReal_univ, one_smul]
    simp_rw [integral_const_mul]
    change m j * m k * m l * m i + m i * m k * m l * m j + m i * m j * m l * m k +
      m i * m j * m k * m l - m i * m j * m k * m l = _
    ring
  rw [intA, intB, intC]
  change (∫ ω, X i ω * X j ω * X k ω * X l ω ∂P) - m l * (∫ ω, X i ω * X j ω * X k ω ∂P) -
      m k * (∫ ω, X i ω * X j ω * X l ω ∂P) - m j * (∫ ω, X i ω * X k ω * X l ω ∂P) -
      m i * (∫ ω, X j ω * X k ω * X l ω ∂P) +
      ((m k * m l) * (∫ ω, X i ω * X j ω ∂P) + (m j * m l) * (∫ ω, X i ω * X k ω ∂P) +
        (m j * m k) * (∫ ω, X i ω * X l ω ∂P) + (m i * m l) * (∫ ω, X j ω * X k ω ∂P) +
        (m i * m k) * (∫ ω, X j ω * X l ω ∂P) + (m i * m j) * (∫ ω, X k ω * X l ω ∂P)) -
      3 * m i * m j * m k * m l = _
  ring

/-- Under Gaussian law, `cumul3` equals the centered product expectation. -/
theorem cumul3_eq_integral_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (idx : Fin 3 → Fin p) :
    cumul3 P t Z (idx 0) (idx 1) (idx 2) =
      ∫ ω, (∏ a : Fin 3, (testInd t (Z ω) (idx a) - xiFun t (μ (idx a)))) ∂P := by
  rw [cumul3_def]
  simp_rw [integral_testInd_eq_xiFun hZ hSigma hdiag ht, Fin.prod_univ_three]

/-- Under Gaussian law, `cumul4` equals the centered 4-product expectation. -/
theorem cumul4_eq_integral_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (idx : Fin 4 → Fin p) :
    cumul4 P t Z (idx 0) (idx 1) (idx 2) (idx 3) =
      ∫ ω, (∏ a : Fin 4, (testInd t (Z ω) (idx a) - xiFun t (μ (idx a)))) ∂P := by
  rw [cumul4_def]
  simp_rw [integral_testInd_eq_xiFun hZ hSigma hdiag ht, Fin.prod_univ_four]

end Cumulants

/-! ### Standard-Normal Integrability & Coordinate-Omission Annihilation -/

section OmissionFubini

private lemma integrable_one_add_sq_pow_three_exp :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ 3 * Real.exp (-(x ^ 2 / 2))) := by
  have heq : (fun x : ℝ => (1 + x ^ 2) ^ 3 * Real.exp (-(x ^ 2 / 2))) =
      fun x => Polynomial.aeval x ((1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ 3) *
        Real.exp (-(x ^ 2 / 2)) := by
    ext x; simp
  rw [heq]
  exact TauCeti.integrable_aeval_mul_gaussian ((1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ 3)

/-- Any measurable function `f : (Fin d → ℝ) → ℝ` bounded by `C * ∏ a, (1 + z a ^ 2) ^ 3`
satisfies `StdPolyInt t m f`. -/
theorem stdPolyInt_of_abs_le {d : ℕ} (t : ℝ) (m : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf_meas : Measurable f) (C : ℝ)
    (hb : ∀ z : Fin d → ℝ, |f z| ≤ C * ∏ a : Fin d, (1 + z a ^ 2) ^ 3) :
    StdPolyInt t m f := by
  have hmaj_int : Integrable (fun z : Fin d → ℝ =>
      3 ^ d * C * ((∏ a : Fin d, (1 + z a ^ 2) ^ 3) * stdFactor d z)) := by
    have hprod : Integrable (fun z : Fin d → ℝ =>
        ∏ a : Fin d, ((1 + z a ^ 2) ^ 3 * Real.exp (-(z a ^ 2 / 2)))) := by
      rw [volume_pi]
      exact MeasureTheory.Integrable.fin_nat_prod fun _ => integrable_one_add_sq_pow_three_exp
    have heq : (fun z : Fin d → ℝ =>
        3 ^ d * C * ((∏ a : Fin d, (1 + z a ^ 2) ^ 3) * stdFactor d z)) =
        fun z => 3 ^ d * C * ∏ a : Fin d, ((1 + z a ^ 2) ^ 3 * Real.exp (-(z a ^ 2 / 2))) := by
      ext z
      rw [Finset.prod_mul_distrib, stdFactor_eq_prod]
    rw [heq]
    exact hprod.const_mul (3 ^ d * C)
  have hmeas_g : Measurable (fun z : Fin d → ℝ =>
      (∏ a : Fin d, centeredInd t (m a) (z a)) * f z * stdFactor d z) := by
    have hp : Measurable (fun z : Fin d → ℝ => ∏ a : Fin d, centeredInd t (m a) (z a)) :=
      Finset.measurable_prod Finset.univ fun a _ =>
        (measurable_centeredInd t (m a)).comp (measurable_pi_apply a)
    have hs : Measurable (stdFactor d) := by
      have heq : stdFactor d = fun z => Real.exp (-(z ⬝ᵥ z) / 2) := funext (stdFactor_def d)
      rw [heq]
      simp_rw [dotProduct]
      fun_prop
    exact (hp.mul hf_meas).mul hs
  refine hmaj_int.mono' hmeas_g.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hci : ∀ a, |centeredInd t (m a) (z a)| ≤ 3 := fun a => by
    have h1 : |if |zQuantile t| < |z a + m a| then (1 : ℝ) else 0| ≤ 1 := by
      split_ifs <;> norm_num
    have h2 : |xiFun t (m a)| ≤ 2 := by
      rw [xiFun_def]
      have c1 := cdf_nonneg (gaussianReal 0 1) (zQuantile t + m a)
      have c2 := cdf_le_one (gaussianReal 0 1) (zQuantile t + m a)
      have c3 := cdf_nonneg (gaussianReal 0 1) (zQuantile t - m a)
      have c4 := cdf_le_one (gaussianReal 0 1) (zQuantile t - m a)
      rw [abs_le]
      constructor <;> linarith [phiCdf_def (zQuantile t + m a), phiCdf_def (zQuantile t - m a)]
    exact (abs_sub _ _).trans (by linarith)
  have hprod_ci : |∏ a : Fin d, centeredInd t (m a) (z a)| ≤ 3 ^ d := by
    rw [Finset.abs_prod]
    calc ∏ a : Fin d, |centeredInd t (m a) (z a)|
        ≤ ∏ _a : Fin d, (3 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
            fun a _ => hci a
      _ = 3 ^ d := by simp
  have hstd_nn : 0 ≤ stdFactor d z := by rw [stdFactor_def]; exact (Real.exp_pos _).le
  have hfz : |f z| ≤ C * ∏ a : Fin d, (1 + z a ^ 2) ^ 3 := hb z
  have hC_nn : 0 ≤ C * ∏ a : Fin d, (1 + z a ^ 2) ^ 3 := (abs_nonneg _).trans hfz
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hstd_nn]
  calc |∏ a : Fin d, centeredInd t (m a) (z a)| * |f z| * stdFactor d z
      ≤ 3 ^ d * (C * ∏ a : Fin d, (1 + z a ^ 2) ^ 3) * stdFactor d z := by gcongr
    _ = 3 ^ d * C * ((∏ a : Fin d, (1 + z a ^ 2) ^ 3) * stdFactor d z) := by ring

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hf

private lemma single_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  exact le_mul_of_one_le_right (by linarith [hf a ha])
    (one_le_prod_real (s.erase a) fun i hi => hf i (Finset.mem_of_mem_erase hi))

/-- Pointwise bound `|z a * z b| ≤ ∏ c, (1 + z c ^ 2)` for `StdPolyInt` polynomial majorants. -/
theorem abs_mul_coord_le_prod_one_add_sq {d : ℕ} (z : Fin d → ℝ) (a b : Fin d) :
    |z a * z b| ≤ ∏ c : Fin d, (1 + z c ^ 2) := by
  have h1 : ∀ c : Fin d, 1 ≤ 1 + z c ^ 2 := fun c => by linarith [sq_nonneg (z c)]
  have hsq : |z a * z b| ≤ (1 + z a ^ 2) * (1 + z b ^ 2) := by
    have ha : |z a| ≤ 1 + z a ^ 2 := by nlinarith [sq_nonneg (|z a| - 1), sq_abs (z a)]
    have hb : |z b| ≤ 1 + z b ^ 2 := by nlinarith [sq_nonneg (|z b| - 1), sq_abs (z b)]
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
  by_cases hab : a = b
  · subst hab
    have hsq1 : |z a * z a| ≤ 1 + z a ^ 2 := by
      rw [abs_mul, ← sq, sq_abs]
      linarith
    exact hsq1.trans (single_le_prod_real Finset.univ (fun c _ => h1 c) (Finset.mem_univ a))
  · have h2 : (1 + z a ^ 2) * (1 + z b ^ 2) =
        ∏ c ∈ ({a, b} : Finset (Fin d)), (1 + z c ^ 2) := by
      rw [Finset.prod_pair hab]
    have hsdiff : ({a, b} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
    have hsub : ∏ c ∈ ({a, b} : Finset (Fin d)), (1 + z c ^ 2) ≤
        ∏ c : Fin d, (1 + z c ^ 2) := by
      rw [← Finset.prod_sdiff hsdiff]
      exact le_mul_of_one_le_left (by positivity) (one_le_prod_real _ fun c _ => h1 c)
    exact hsq.trans (h2.symm ▸ hsub)

/-- Pointwise bound `z a ^ 2 ≤ ∏ c, (1 + z c ^ 2)`. -/
theorem sq_coord_le_prod_one_add_sq {d : ℕ} (z : Fin d → ℝ) (a : Fin d) :
    z a ^ 2 ≤ ∏ c : Fin d, (1 + z c ^ 2) := by
  have h1 : ∀ c : Fin d, 1 ≤ 1 + z c ^ 2 := fun c => by linarith [sq_nonneg (z c)]
  exact (by linarith : z a ^ 2 ≤ 1 + z a ^ 2).trans
    (single_le_prod_real Finset.univ (fun c _ => h1 c) (Finset.mem_univ a))

/-- Power-cube monotonicity `(∏ c, (1 + z c ^ 2)) ^ 2 ≤ ∏ c, (1 + z c ^ 2) ^ 3`. -/
theorem prod_one_add_sq_pow_le {d : ℕ} (z : Fin d → ℝ) :
    (∏ c : Fin d, (1 + z c ^ 2)) ^ 2 ≤ ∏ c : Fin d, (1 + z c ^ 2) ^ 3 := by
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun c _ => ?_
  have h1 : 1 ≤ 1 + z c ^ 2 := by linarith [sq_nonneg (z c)]
  exact pow_le_pow_right₀ h1 (by decide)

/-- Coordinate-omission annihilation: any function `z ↦ f (fun k => z (a.succAbove k))` independent
of coordinate `a : Fin (d + 1)` has zero `stdPolyExpect` for `t ∈ (0, 1)`. -/
theorem stdPolyExpect_eq_zero_of_omit {d : ℕ} (a : Fin (d + 1)) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (m : Fin (d + 1) → ℝ) (f : (Fin d → ℝ) → ℝ) :
    stdPolyExpect t m (fun z => f (fun k => z (a.succAbove k))) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) a
  have hemp : MeasurePreserving e.symm
      (volume : Measure (ℝ × (Fin d → ℝ))) (volume : Measure (Fin (d + 1) → ℝ)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) a).symm
  let g1 : ℝ → ℝ := fun x => centeredInd t (m a) x * Real.exp (-(x ^ 2 / 2))
  let g2 : (Fin d → ℝ) → ℝ := fun w =>
    (∏ k : Fin d, centeredInd t (m (a.succAbove k)) (w k)) * f w * stdFactor d w
  have he_int : (∫ z : Fin (d + 1) → ℝ,
      (∏ b : Fin (d + 1), centeredInd t (m b) (z b)) * f (fun k => z (a.succAbove k)) *
        stdFactor (d + 1) z) =
      ∫ p : ℝ × (Fin d → ℝ), g1 p.1 * g2 p.2 := by
    rw [← hemp.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hcomp : e (e.symm p) = p := e.apply_symm_apply p
    have ha_val : e.symm p a = p.1 := congrArg Prod.fst hcomp
    have hrest : (fun k : Fin d => e.symm p (a.succAbove k)) = p.2 := congrArg Prod.snd hcomp
    have hci : (∏ b : Fin (d + 1), centeredInd t (m b) (e.symm p b)) =
        centeredInd t (m a) p.1 * ∏ k : Fin d, centeredInd t (m (a.succAbove k)) (p.2 k) := by
      rw [Fin.prod_univ_succAbove _ a, ha_val]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [congrFun hrest k]
    have hstd : stdFactor (d + 1) (e.symm p) = Real.exp (-(p.1 ^ 2 / 2)) * stdFactor d p.2 := by
      rw [stdFactor_eq_prod, Fin.prod_univ_succAbove _ a, ha_val, stdFactor_eq_prod]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [congrFun hrest k]
    have hfk : f (fun k => e.symm p (a.succAbove k)) = f p.2 := by rw [hrest]
    rw [hci, hstd, hfk]
    dsimp only [g1, g2]
    ring
  have hg1_zero : ∫ x : ℝ, g1 x = 0 := by
    have heq : g1 = fun x => Real.sqrt (2 * Real.pi) *
        (gaussianPDFReal 0 1 x • centeredInd t (m a) x) := by
      ext x
      rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
      have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp only [g1]
      field_simp [hsq]
    rw [heq, integral_const_mul,
      ← ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_centeredInd_eq_zero ht (m a), mul_zero]
  rw [stdPolyExpect_def, he_int, Measure.volume_eq_prod, integral_prod_mul, hg1_zero,
    zero_mul, mul_zero]

end OmissionFubini

/-! ### Pairwise Distinctness Predicates `Distinct3` and `Distinct4` -/

section DistinctTuples

/-- Pairwise distinctness predicate on 3-tuples `(i, j, k)`. -/
def Distinct3 {α : Type*} (i j k : α) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k

/-- Definitional equality for `Distinct3`. -/
theorem distinct3_def {α : Type*} (i j k : α) :
    Distinct3 i j k ↔ i ≠ j ∧ i ≠ k ∧ j ≠ k :=
  Iff.rfl

instance instDecidableDistinct3 {α : Type*} [DecidableEq α] (i j k : α) :
    Decidable (Distinct3 i j k) :=
  inferInstanceAs (Decidable (i ≠ j ∧ i ≠ k ∧ j ≠ k))

/-- Pairwise distinctness predicate on 4-tuples `(i, j, k, l)`. -/
def Distinct4 {α : Type*} (i j k l : α) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

/-- Definitional equality for `Distinct4`. -/
theorem distinct4_def {α : Type*} (i j k l : α) :
    Distinct4 i j k l ↔ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l :=
  Iff.rfl

instance instDecidableDistinct4 {α : Type*} [DecidableEq α] (i j k l : α) :
    Decidable (Distinct4 i j k l) :=
  inferInstanceAs (Decidable (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l))

end DistinctTuples

end Papers.arxiv_2207_00926

end
