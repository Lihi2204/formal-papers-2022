module

/- Source paper attribution (adapted work):
   Adapted from: Mumtaz Hussain, Bixuan Li, and Nikita Shulga, "A Hausdorff dimension analysis
   of sets with the product of consecutive vs single partial quotients in continued fractions",
   arXiv:2208.09091 (v1), https://arxiv.org/abs/2208.09091. Copyright (c) 2022 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import PaperLib.Algebra.ContinuedFractions.BorelBernstein
public import PaperLib.Algebra.ContinuedFractions.Comparison
public import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure
public import PaperLib.Dynamics.ConformalIFS.HausdorffDim

import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Preliminaries and Auxiliary Results for Consecutive vs Single Continued-Fraction Sets

Foundational definitions, Diophantine continued-fraction properties, and Hausdorff dimension tools
for `arXiv:2208.09091v1` (Sections 1 and 2.1–2.2; Section 2.3 Bowen–Ruelle lives in `BowenRuelle`):

1. **Target exceptional sets and set-difference structure**: `singleQuotientSet` ($\mathcal{E}_1$),
   `consecProductSet` ($\mathcal{E}_2$), `consecVsSingleSet` ($\mathcal{F}(\Phi_1, \Phi_2)$),
   `sameRateConsecVsSingleSet` ($\mathcal{F}(\Phi)$), `expConsecVsSingleSet`
   ($\mathcal{F}_{B_1, B_2}$), `consecBandSet`, `unitConsecBandSet` ($E(A_1, A_2)$), and boundary
   sets `boundaryExpSetOne`, `boundaryExpSetTwo`, `boundarySuperExpSetOne`, `boundarySuperExpSetTwo`
   with measurability, irrationality, `borelBernsteinSet` bridge, shifted set-difference identity,
   and unshifted set-difference counterexample.
2. **Logarithmic growth rates**: `expLogRate` and `superExpLogRate` with guarded `EReal`-`liminf`
   and `Filter.Tendsto` threshold extraction lemmas.
3. **Hausdorff Borel–Cantelli lemma and mass distribution principle**:
   `hausdorffMeasure_limsup_eq_zero_of_tsum_ediam_rpow_ne_top`,
   `hausdorffMeasure_limsup_eq_zero_of_summable_diam_rpow`, and
   `ofReal_le_dimH_of_measure_ball_le`.
4. **Continued-fraction cylinders, ($\mathrm{P}_1$)–($\mathrm{P}_5$), Gauss measure, and sibling
   ordering**: `digitCylinder`, ($\mathrm{P}_1$)–($\mathrm{P}_5$), `gaussMeasure` equivalence to
   Lebesgue measure on $[0, 1)$, and Khintchine sibling ordering.

## Main declarations

- Section 1 target sets: `singleQuotientSet`, `consecProductSet`, `consecVsSingleSet`,
  `sameRateConsecVsSingleSet`, `expConsecVsSingleSet`, `consecBandSet`, `unitConsecBandSet`,
  `boundaryExpSetOne`, `boundaryExpSetTwo`, `boundarySuperExpSetOne`, `boundarySuperExpSetTwo`,
  `consecVsSingleSet_eq_sdiff`, `erratum_consecVsSingleSet_ne_sdiff`,
  `sameRateConsecVsSingleSet_eq_sdiff`, `erratum_sameRateConsecVsSingleSet_ne_sdiff`.
- Section 1 growth rates: `expLogRate`, `superExpLogRate`,
  `eventually_rpow_le_of_lt_liminf_expLogRate` ..
  `eventually_exp_rpow_le_of_tendsto_superExpLogRate`.
- Section 2.1: `hausdorffMeasure_limsup_eq_zero_of_tsum_ediam_rpow_ne_top`,
  `hausdorffMeasure_limsup_eq_zero_of_summable_diam_rpow`, `ofReal_le_dimH_of_measure_ball_le`.
- Section 2.2: `digitCylinder`, `digitCylinder_eq_cylinder_of_two_le`,
  `digitCylinder_eq_openCylinder_of_eq_one`, `volume_digitCylinder`, `diam_digitCylinder`,
  `erratum_digitCylinder_ne_cylinder`, `two_rpow_sub_one_div_two_le_cfDenSeq`,
  `cfDenSeq_concat_div_mul_bounds`, `prod_Icc_le_cfDenSeq`,
  `cfDenSeq_le_prod_Icc_add_one`, `cfDenSeq_prod_bounds`,
  `abs_sub_cfNumSeqInt_div_cfDenSeq_eq`, `one_div_three_mul_lt_abs_sub_cfNumSeqInt_div`,
  `abs_sub_cfNumSeqInt_div_lt_one_div_mul`, `exists_ae_eventually_cfDenSeq_le_pow`,
  `gaussMeasure_bounds_volume_Ico`, `lt_of_mem_digitCylinder_of_odd`,
  `lt_of_mem_digitCylinder_of_even`.

## Source correspondence

- `arXiv:2208.09091v1`, Section 1: target sets, growth rates $\log B_i, \log b_i$.
- `\label{bclem}` (Proposition 2.1):
  `hausdorffMeasure_limsup_eq_zero_of_tsum_ediam_rpow_ne_top`,
  `hausdorffMeasure_limsup_eq_zero_of_summable_diam_rpow`.
- `\label{p1}` (Proposition 2.2): `ofReal_le_dimH_of_measure_ball_le`.
- `\label{pp3}` (Proposition 2.3, ($\mathrm{P}_1$)–($\mathrm{P}_5$)):
  `digitCylinder_eq_cylinder_of_two_le` .. `exists_ae_eventually_cfDenSeq_le_pow`.
- `\label{pp2}` (Proposition 2.4): `lt_of_mem_digitCylinder_of_odd`,
  `lt_of_mem_digitCylinder_of_even`.

## Formalization Notes

1. In `arXiv:2208.09091v1`, Section 1 (lines 489 and 529), the displays write
   $\mathcal{F}(\Phi) := \mathcal{E}_2(\Phi) \setminus \mathcal{E}_1(\Phi)$ and
   $\mathcal{F}(\Phi_1, \Phi_2) := \mathcal{E}_2(\Phi_1) \setminus \mathcal{E}_1(\Phi_2)$
   alongside $a_{n+1}(x) < \Phi(n)$ (resp. $\Phi_2(n)$) eventually. Because $\mathcal{E}_1$ tests
   $a_n(x)$ rather than $a_{n+1}(x)$, at $\Phi_1(n) = 4^n$, $\Phi_2(n) = 2^n$ the unshifted set
   difference contains $[0; 1, 3, 7, \dots, 2^n - 1, \dots]$ while
   $\mathcal{F}(\Phi_1, \Phi_2) = \emptyset$ (`erratum_consecVsSingleSet_ne_sdiff`; shifted
   identity `consecVsSingleSet_eq_sdiff`), and at $\Phi(n) = 2^n$ the same point lies in
   $\mathcal{E}_2(\Phi) \setminus \mathcal{E}_1(\Phi)$ outside $\mathcal{F}(\Phi)$
   (`erratum_sameRateConsecVsSingleSet_ne_sdiff`; shifted identity
   `sameRateConsecVsSingleSet_eq_sdiff`).
2. In `arXiv:2208.09091v1`, Proposition 2.3 ($\mathrm{P}_1$) (lines 781–790), $I_n(a_1, \dots, a_n)$
   is identified with half-open endpoints without requiring $a_n \ge 2$. When $a_n = 1$,
   `digitCylinder a n = openCylinder a n ≠ cylinder a n` (`erratum_digitCylinder_ne_cylinder`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_09091

open GenContFract

/-! ### Section 1: Target Exceptional Sets and Set-Difference Discrepancy -/

section TargetSets

/-- Single partial-quotient limsup set $\mathcal{E}_1(\Phi)$. -/
def singleQuotientSet (Φ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, Φ n ≤ (cfDigit x n : ℝ)}
theorem singleQuotientSet_def (Φ : ℕ → ℝ) :
    singleQuotientSet Φ = {x ∈ Set.Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, Φ n ≤ (cfDigit x n : ℝ)} := rfl
@[simp, grind =] theorem mem_singleQuotientSet_iff {Φ : ℕ → ℝ} {x : ℝ} :
    x ∈ singleQuotientSet Φ ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ᶠ n in atTop, Φ n ≤ (cfDigit x n : ℝ) := Iff.rfl

/-- Bridge from `singleQuotientSet` to `borelBernsteinSet` when `Φ` is eventually positive. -/
theorem singleQuotientSet_eq_borelBernsteinSet {Φ : ℕ → ℝ} (hΦ : ∀ᶠ n in atTop, 0 < Φ n) :
    singleQuotientSet Φ = borelBernsteinSet Φ := (borelBernsteinSet_eq_of_eventually_pos hΦ).symm

/-- Unconditional Lebesgue measure equality between `singleQuotientSet Φ` and
`borelBernsteinSet Φ`. -/
theorem volume_singleQuotientSet_eq_borelBernsteinSet (Φ : ℕ → ℝ) :
    volume (singleQuotientSet Φ) = volume (borelBernsteinSet Φ) :=
  (volume_borelBernsteinSet_eq_setOf_frequently Φ).symm

/-- Consecutive-product limsup set $\mathcal{E}_2(\Phi)$. -/
def consecProductSet (Φ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, Φ n ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ)}
theorem consecProductSet_def (Φ : ℕ → ℝ) :
    consecProductSet Φ = {x ∈ Set.Ico (0 : ℝ) 1 |
      ∃ᶠ n in atTop, Φ n ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ)} := rfl
@[simp, grind =] theorem mem_consecProductSet_iff {Φ : ℕ → ℝ} {x : ℝ} :
    x ∈ consecProductSet Φ ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ᶠ n in atTop, Φ n ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ) := Iff.rfl

/-- Consecutive-product vs single-quotient exceptional set $\mathcal{F}(\Phi_1, \Phi_2)$. -/
def consecVsSingleSet (Φ₁ Φ₂ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 |
    (∃ᶠ n in atTop, Φ₁ n ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ)) ∧
      (∀ᶠ n in atTop, (cfDigit x (n + 1) : ℝ) < Φ₂ n)}
theorem consecVsSingleSet_def (Φ₁ Φ₂ : ℕ → ℝ) :
    consecVsSingleSet Φ₁ Φ₂ = {x ∈ Set.Ico (0 : ℝ) 1 |
      (∃ᶠ n in atTop, Φ₁ n ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ)) ∧
        (∀ᶠ n in atTop, (cfDigit x (n + 1) : ℝ) < Φ₂ n)} := rfl
@[simp, grind =] theorem mem_consecVsSingleSet_iff {Φ₁ Φ₂ : ℕ → ℝ} {x : ℝ} :
    x ∈ consecVsSingleSet Φ₁ Φ₂ ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧
      (∃ᶠ n in atTop, Φ₁ n ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ)) ∧
      (∀ᶠ n in atTop, (cfDigit x (n + 1) : ℝ) < Φ₂ n) :=
  ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, h2⟩, fun ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, h2⟩⟩

/-- Equal-threshold consecutive-vs-single set $\mathcal{F}(\Phi) = \mathcal{F}(\Phi, \Phi)$. -/
def sameRateConsecVsSingleSet (Φ : ℕ → ℝ) : Set ℝ := consecVsSingleSet Φ Φ
theorem sameRateConsecVsSingleSet_def (Φ : ℕ → ℝ) :
    sameRateConsecVsSingleSet Φ = consecVsSingleSet Φ Φ := rfl
@[simp, grind =] theorem mem_sameRateConsecVsSingleSet_iff {Φ : ℕ → ℝ} {x : ℝ} :
    x ∈ sameRateConsecVsSingleSet Φ ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧
      (∃ᶠ n in atTop, Φ n ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ)) ∧
      (∀ᶠ n in atTop, (cfDigit x (n + 1) : ℝ) < Φ n) := mem_consecVsSingleSet_iff

/-- Exponential consecutive-vs-single set $\mathcal{F}_{B_1, B_2}$. -/
def expConsecVsSingleSet (B₁ B₂ : ℝ) : Set ℝ :=
  consecVsSingleSet (fun n ↦ B₁ ^ n) (fun n ↦ B₂ ^ n)
theorem expConsecVsSingleSet_def (B₁ B₂ : ℝ) :
    expConsecVsSingleSet B₁ B₂ = consecVsSingleSet (fun n ↦ B₁ ^ n) (fun n ↦ B₂ ^ n) := rfl
@[simp, grind =] theorem mem_expConsecVsSingleSet_iff {B₁ B₂ x : ℝ} :
    x ∈ expConsecVsSingleSet B₁ B₂ ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧
      (∃ᶠ n in atTop, B₁ ^ n ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ)) ∧
      (∀ᶠ n in atTop, (cfDigit x (n + 1) : ℝ) < B₂ ^ n) := mem_consecVsSingleSet_iff

/-- Two-parameter dyadic consecutive-quotient band set $E_{c_1, c_2}(A_1, A_2)$. -/
def consecBandSet (c₁ c₂ A₁ A₂ : ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∃ᶠ n in atTop,
    c₁ * A₁ ^ n ≤ (cfDigit x n : ℝ) ∧ (cfDigit x n : ℝ) < 2 * c₁ * A₁ ^ n ∧
      c₂ * A₂ ^ n ≤ (cfDigit x (n + 1) : ℝ) ∧ (cfDigit x (n + 1) : ℝ) < 2 * c₂ * A₂ ^ n}
theorem consecBandSet_def (c₁ c₂ A₁ A₂ : ℝ) :
    consecBandSet c₁ c₂ A₁ A₂ = {x ∈ Set.Ico (0 : ℝ) 1 | ∃ᶠ n in atTop,
      c₁ * A₁ ^ n ≤ (cfDigit x n : ℝ) ∧ (cfDigit x n : ℝ) < 2 * c₁ * A₁ ^ n ∧
        c₂ * A₂ ^ n ≤ (cfDigit x (n + 1) : ℝ) ∧ (cfDigit x (n + 1) : ℝ) < 2 * c₂ * A₂ ^ n} := rfl
@[simp, grind =] theorem mem_consecBandSet_iff {c₁ c₂ A₁ A₂ x : ℝ} :
    x ∈ consecBandSet c₁ c₂ A₁ A₂ ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ᶠ n in atTop,
      c₁ * A₁ ^ n ≤ (cfDigit x n : ℝ) ∧ (cfDigit x n : ℝ) < 2 * c₁ * A₁ ^ n ∧
        c₂ * A₂ ^ n ≤ (cfDigit x (n + 1) : ℝ) ∧ (cfDigit x (n + 1) : ℝ) < 2 * c₂ * A₂ ^ n :=
  Iff.rfl

/-- Normalized unit-coefficient band set $E(A_1, A_2) = E_{1, 1}(A_1, A_2)$. -/
def unitConsecBandSet (A₁ A₂ : ℝ) : Set ℝ := consecBandSet 1 1 A₁ A₂
theorem unitConsecBandSet_def (A₁ A₂ : ℝ) :
    unitConsecBandSet A₁ A₂ = consecBandSet 1 1 A₁ A₂ := rfl
@[simp, grind =] theorem mem_unitConsecBandSet_iff {A₁ A₂ x : ℝ} :
    x ∈ unitConsecBandSet A₁ A₂ ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ᶠ n in atTop,
      A₁ ^ n ≤ (cfDigit x n : ℝ) ∧ (cfDigit x n : ℝ) < 2 * A₁ ^ n ∧
        A₂ ^ n ≤ (cfDigit x (n + 1) : ℝ) ∧ (cfDigit x (n + 1) : ℝ) < 2 * A₂ ^ n := by
  simp [unitConsecBandSet_def]

/-- Boundary example set $E_1 = \mathcal{F}(n \mapsto B_2^{2n}, n \mapsto B_2^n)$. -/
def boundaryExpSetOne (B₂ : ℝ) : Set ℝ :=
  consecVsSingleSet (fun n ↦ B₂ ^ (2 * n)) (fun n ↦ B₂ ^ n)
theorem boundaryExpSetOne_def (B₂ : ℝ) :
    boundaryExpSetOne B₂ = consecVsSingleSet (fun n ↦ B₂ ^ (2 * n)) (fun n ↦ B₂ ^ n) := rfl
@[simp, grind =] theorem mem_boundaryExpSetOne_iff {B₂ x : ℝ} :
    x ∈ boundaryExpSetOne B₂ ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧
      (∃ᶠ n in atTop, B₂ ^ (2 * n) ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ)) ∧
      (∀ᶠ n in atTop, (cfDigit x (n + 1) : ℝ) < B₂ ^ n) := mem_consecVsSingleSet_iff

/-- Boundary example set $E_2 = \mathcal{F}(n \mapsto B_2^{2n - 1}, n \mapsto 3 B_2^{n + 1})$. -/
def boundaryExpSetTwo (B₂ : ℝ) : Set ℝ :=
  consecVsSingleSet (fun n ↦ B₂ ^ (2 * n - 1)) (fun n ↦ 3 * B₂ ^ (n + 1))
theorem boundaryExpSetTwo_def (B₂ : ℝ) :
    boundaryExpSetTwo B₂ =
      consecVsSingleSet (fun n ↦ B₂ ^ (2 * n - 1)) (fun n ↦ 3 * B₂ ^ (n + 1)) := rfl
@[simp, grind =] theorem mem_boundaryExpSetTwo_iff {B₂ x : ℝ} :
    x ∈ boundaryExpSetTwo B₂ ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧
      (∃ᶠ n in atTop, B₂ ^ (2 * n - 1) ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ)) ∧
      (∀ᶠ n in atTop, (cfDigit x (n + 1) : ℝ) < 3 * B₂ ^ (n + 1)) := mem_consecVsSingleSet_iff

/-- Super-exponential boundary example set
$P_1 = \mathcal{F}(n \mapsto e^{b_1^n}, n \mapsto e^{b_1^n})$. -/
noncomputable def boundarySuperExpSetOne (b₁ : ℝ) : Set ℝ :=
  consecVsSingleSet (fun n ↦ Real.exp (b₁ ^ n)) (fun n ↦ Real.exp (b₁ ^ n))
theorem boundarySuperExpSetOne_def (b₁ : ℝ) :
    boundarySuperExpSetOne b₁ =
      consecVsSingleSet (fun n ↦ Real.exp (b₁ ^ n)) (fun n ↦ Real.exp (b₁ ^ n)) := rfl
@[simp, grind =] theorem mem_boundarySuperExpSetOne_iff {b₁ x : ℝ} :
    x ∈ boundarySuperExpSetOne b₁ ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧
      (∃ᶠ n in atTop, Real.exp (b₁ ^ n) ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ)) ∧
      (∀ᶠ n in atTop, (cfDigit x (n + 1) : ℝ) < Real.exp (b₁ ^ n)) := mem_consecVsSingleSet_iff

/-- Super-exponential boundary example set
$P_2 = \mathcal{F}(n \mapsto e^{5 b_1^n}, n \mapsto e^{b_1^{n - 1}})$. -/
noncomputable def boundarySuperExpSetTwo (b₁ : ℝ) : Set ℝ :=
  consecVsSingleSet (fun n ↦ Real.exp (5 * b₁ ^ n)) (fun n ↦ Real.exp (b₁ ^ (n - 1)))
theorem boundarySuperExpSetTwo_def (b₁ : ℝ) :
    boundarySuperExpSetTwo b₁ =
      consecVsSingleSet (fun n ↦ Real.exp (5 * b₁ ^ n)) (fun n ↦ Real.exp (b₁ ^ (n - 1))) := rfl
@[simp, grind =] theorem mem_boundarySuperExpSetTwo_iff {b₁ x : ℝ} :
    x ∈ boundarySuperExpSetTwo b₁ ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧
      (∃ᶠ n in atTop, Real.exp (5 * b₁ ^ n) ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ)) ∧
      (∀ᶠ n in atTop, (cfDigit x (n + 1) : ℝ) < Real.exp (b₁ ^ (n - 1))) :=
  mem_consecVsSingleSet_iff

private lemma measurable_cfDigit_real (n : ℕ) : Measurable fun x : ℝ ↦ (cfDigit x n : ℝ) :=
  (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_cfDigit n)
private lemma measurableSet_frequently_pred {P : ℕ → ℝ → Prop}
    (hP : ∀ n, MeasurableSet {x : ℝ | P n x}) :
    MeasurableSet {x : ℝ | ∃ᶠ n in atTop, P n x} := by
  have heq : {x : ℝ | ∃ᶠ n in atTop, P n x} = ⋂ N : ℕ, ⋃ n ≥ N, {x : ℝ | P n x} := by
    ext x; simp [frequently_atTop]
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hP n

/-- Borel measurability of `singleQuotientSet Φ`. -/
theorem measurableSet_singleQuotientSet (Φ : ℕ → ℝ) : MeasurableSet (singleQuotientSet Φ) :=
  measurableSet_Ico.inter <| measurableSet_frequently_pred fun n ↦
    measurableSet_Ici.preimage (measurable_cfDigit_real n)

/-- Borel measurability of `consecProductSet Φ`. -/
theorem measurableSet_consecProductSet (Φ : ℕ → ℝ) : MeasurableSet (consecProductSet Φ) :=
  measurableSet_Ico.inter <| measurableSet_frequently_pred fun n ↦
    measurableSet_Ici.preimage ((measurable_cfDigit_real n).mul (measurable_cfDigit_real (n + 1)))

/-- Borel measurability of `consecVsSingleSet Φ₁ Φ₂`. -/
theorem measurableSet_consecVsSingleSet (Φ₁ Φ₂ : ℕ → ℝ) :
    MeasurableSet (consecVsSingleSet Φ₁ Φ₂) := by
  have hev : {x : ℝ | ∀ᶠ n in atTop, (cfDigit x n.succ : ℝ) < Φ₂ n} =
      ⋃ N : ℕ, ⋂ n ≥ N, {x : ℝ | (cfDigit x (n + 1) : ℝ) < Φ₂ n} := by
    ext x; simp [eventually_atTop]
  have hmev : MeasurableSet {x : ℝ | ∀ᶠ n in atTop, (cfDigit x (n + 1) : ℝ) < Φ₂ n} := by
    rw [hev]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_Iio.preimage (measurable_cfDigit_real (n + 1))
  have hset : consecVsSingleSet Φ₁ Φ₂ =
      consecProductSet Φ₁ ∩ {x : ℝ | ∀ᶠ n in atTop, (cfDigit x (n + 1) : ℝ) < Φ₂ n} := by
    ext x; simp only [mem_consecVsSingleSet_iff, mem_consecProductSet_iff, mem_inter_iff,
      mem_ofPred_eq, and_assoc]
  rw [hset]; exact (measurableSet_consecProductSet Φ₁).inter hmev

/-- Borel measurability of `consecBandSet c₁ c₂ A₁ A₂`. -/
theorem measurableSet_consecBandSet (c₁ c₂ A₁ A₂ : ℝ) :
    MeasurableSet (consecBandSet c₁ c₂ A₁ A₂) := by
  have heq : consecBandSet c₁ c₂ A₁ A₂ = Set.Ico (0 : ℝ) 1 ∩ {x : ℝ | ∃ᶠ n in atTop,
      (c₁ * A₁ ^ n ≤ (cfDigit x n : ℝ) ∧ (cfDigit x n : ℝ) < 2 * c₁ * A₁ ^ n) ∧
      (c₂ * A₂ ^ n ≤ (cfDigit x (n + 1) : ℝ) ∧ (cfDigit x (n + 1) : ℝ) < 2 * c₂ * A₂ ^ n)} := by
    ext x; simp [consecBandSet_def, and_assoc]
  rw [heq]
  exact measurableSet_Ico.inter <| measurableSet_frequently_pred fun n ↦
    ((measurableSet_Ici.preimage (measurable_cfDigit_real n)).inter
      (measurableSet_Iio.preimage (measurable_cfDigit_real n))).inter
      ((measurableSet_Ici.preimage (measurable_cfDigit_real (n + 1))).inter
        (measurableSet_Iio.preimage (measurable_cfDigit_real (n + 1))))

/-- Every element of `singleQuotientSet Φ` is irrational when `Φ` is eventually positive. -/
theorem irrational_of_mem_singleQuotientSet {Φ : ℕ → ℝ} (hΦ : ∀ᶠ n in atTop, 0 < Φ n) {x : ℝ}
    (hx : x ∈ singleQuotientSet Φ) : Irrational x := by
  rw [singleQuotientSet_eq_borelBernsteinSet hΦ, mem_borelBernsteinSet_iff] at hx; exact hx.2.1

/-- Every element of `consecProductSet Φ` is irrational when `Φ` is eventually positive. -/
theorem irrational_of_mem_consecProductSet {Φ : ℕ → ℝ} (hΦ : ∀ᶠ n in atTop, 0 < Φ n) {x : ℝ}
    (hx : x ∈ consecProductSet Φ) : Irrational x := by
  rw [mem_consecProductSet_iff] at hx
  rw [irrational_iff_frequently_one_le_cfDigit hx.1]
  refine (hx.2.and_eventually hΦ).mono fun n ⟨hprod, hpos⟩ ↦ ?_
  have hmul : 0 < (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ) := hpos.trans_le hprod
  have hdn : 0 < cfDigit x n := by
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hmul
  omega

/-- Every element of `consecVsSingleSet Φ₁ Φ₂` is irrational when `Φ₁` is eventually positive. -/
theorem irrational_of_mem_consecVsSingleSet {Φ₁ Φ₂ : ℕ → ℝ} (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n)
    {x : ℝ} (hx : x ∈ consecVsSingleSet Φ₁ Φ₂) : Irrational x :=
  irrational_of_mem_consecProductSet hΦ₁ ⟨hx.1, hx.2.1⟩

/-- Every element of `consecBandSet c₁ c₂ A₁ A₂` is irrational when `c₁ * A₁ ^ n` is eventually
positive. -/
theorem irrational_of_mem_consecBandSet {c₁ c₂ A₁ A₂ : ℝ}
    (hpos : ∀ᶠ n in atTop, 0 < c₁ * A₁ ^ n) {x : ℝ}
    (hx : x ∈ consecBandSet c₁ c₂ A₁ A₂) : Irrational x :=
  irrational_of_mem_singleQuotientSet hpos ⟨hx.1, hx.2.mono fun _ h ↦ h.1⟩

/-- Inclusion $\mathcal{E}_1(\Phi) \subseteq \mathcal{E}_2(\Phi)$ when `Φ` is eventually
positive. -/
theorem singleQuotientSet_subset_consecProductSet {Φ : ℕ → ℝ} (hΦ : ∀ᶠ n in atTop, 0 < Φ n) :
    singleQuotientSet Φ ⊆ consecProductSet Φ := by
  intro x hx
  have hirr := irrational_of_mem_singleQuotientSet hΦ hx
  have hall := (irrational_iff_forall_one_le_cfDigit hx.1).mp hirr
  refine ⟨hx.1, (hx.2.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hle, _⟩ ↦ ?_⟩
  have hnext : (1 : ℝ) ≤ (cfDigit x (n + 1) : ℝ) := by exact_mod_cast hall (n + 1) (by omega)
  calc Φ n ≤ (cfDigit x n : ℝ) * 1 := by linarith
    _ ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ) :=
        mul_le_mul_of_nonneg_left hnext (Nat.cast_nonneg _)

/-- Exact index-shifted set-difference identity for `consecVsSingleSet Φ₁ Φ₂`. -/
theorem consecVsSingleSet_eq_sdiff (Φ₁ Φ₂ : ℕ → ℝ) :
    consecVsSingleSet Φ₁ Φ₂ =
      consecProductSet Φ₁ \
        {x ∈ Set.Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, Φ₂ n ≤ (cfDigit x (n + 1) : ℝ)} := by
  ext x
  simp only [mem_consecVsSingleSet_iff, Set.mem_sdiff, mem_consecProductSet_iff, mem_ofPred_eq]
  refine ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨⟨hx, h1⟩, fun ⟨_, hf⟩ ↦ ?_⟩,
    fun ⟨⟨hx, h1⟩, hnot⟩ ↦ ⟨hx, h1, ?_⟩⟩
  · obtain ⟨n, hge, hlt⟩ := (hf.and_eventually h2).exists; exact (not_le_of_gt hlt) hge
  · by_contra hnot'; rw [Filter.not_eventually] at hnot'
    exact hnot ⟨hx, hnot'.mono fun _ hlt ↦ le_of_not_gt hlt⟩

/-- **Counterexample to the unshifted set-difference notation
$\mathcal{F}(\Phi_1, \Phi_2) = \mathcal{E}_2(\Phi_1) \setminus \mathcal{E}_1(\Phi_2)$**. -/
theorem erratum_consecVsSingleSet_ne_sdiff :
    let Φ₁ : ℕ → ℝ := fun n ↦ (4 : ℝ) ^ n
    let Φ₂ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    (∀ n, 1 ≤ Φ₁ n ∧ 1 ≤ Φ₂ n) ∧
      Tendsto Φ₁ atTop atTop ∧ Tendsto Φ₂ atTop atTop ∧
      infEvalInt 0 (fun n ↦ 2 ^ n - 1) ∈ consecProductSet Φ₁ \ singleQuotientSet Φ₂ ∧
      consecVsSingleSet Φ₁ Φ₂ = ∅ ∧
      consecVsSingleSet Φ₁ Φ₂ ≠ consecProductSet Φ₁ \ singleQuotientSet Φ₂ := by
  dsimp only
  let a : ℕ → ℕ := fun n ↦ 2 ^ n - 1
  let x : ℝ := infEvalInt 0 a
  have hge1 : ∀ n, 1 ≤ (4 : ℝ) ^ n ∧ 1 ≤ (2 : ℝ) ^ n := fun _ ↦
    ⟨one_le_pow₀ (by norm_num), one_le_pow₀ (by norm_num)⟩
  have htend1 : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have htend2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ha : ∀ n, 1 ≤ n → 1 ≤ a n := fun n hn ↦ by
    have h2 : 2 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hn)
    dsimp [a]; omega
  have hx01 : x ∈ Set.Ico (0 : ℝ) 1 :=
    Ioo_subset_Ico_self (openCylinder_subset_Ioo_zero_one (fun j hj _ ↦ ha j hj)
      (infEvalInt_zero_mem_openCylinder ha 0))
  have hdig : ∀ n, 1 ≤ n → (cfDigit x n : ℝ) = (2 : ℝ) ^ n - 1 := fun n hn ↦ by
    rw [cfDigit_infEvalInt_zero ha hn]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    dsimp [a]; rw [Nat.cast_sub h1]; simp
  have hx_mem : x ∈ consecProductSet (fun n ↦ (4 : ℝ) ^ n) \
      singleQuotientSet (fun n ↦ (2 : ℝ) ^ n) := by
    refine ⟨⟨hx01, (eventually_ge_atTop 2).frequently.mono fun n hn ↦ ?_⟩, fun ⟨_, hf⟩ ↦ ?_⟩
    · rw [hdig n (by omega), hdig (n + 1) (by omega), pow_succ]
      have h2n : (4 : ℝ) ≤ (2 : ℝ) ^ n :=
        (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hn
      have h4n : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      nlinarith
    · obtain ⟨n, hge, hn1⟩ := (hf.and_eventually (eventually_ge_atTop 1)).exists
      rw [hdig n hn1] at hge; linarith
  have hemp : consecVsSingleSet (fun n ↦ (4 : ℝ) ^ n) (fun n ↦ (2 : ℝ) ^ n) = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy ↦ ?_
    rw [mem_consecVsSingleSet_iff] at hy
    obtain ⟨N, hN⟩ := eventually_atTop.mp hy.2.2
    have hev_lt : ∀ᶠ n in atTop, (cfDigit y n : ℝ) * (cfDigit y (n + 1) : ℝ) < (4 : ℝ) ^ n := by
      rw [eventually_atTop]; refine ⟨N + 1, fun n hn ↦ ?_⟩
      have hprev : (cfDigit y n : ℝ) < (2 : ℝ) ^ (n - 1) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hN (n - 1) (by omega)
      have hcurr : (cfDigit y (n + 1) : ℝ) < (2 : ℝ) ^ n := hN n (by omega)
      have hpow_le : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
      have h4n : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      nlinarith [mul_lt_mul'' (hprev.trans_le hpow_le) hcurr
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    obtain ⟨n, hge, hlt⟩ := (hy.2.1.and_eventually hev_lt).exists; linarith
  exact ⟨hge1, htend1, htend2, hx_mem, hemp,
    fun h ↦ by rw [h] at hemp; exact Set.notMem_empty x (hemp ▸ hx_mem)⟩

/-- Exact index-shifted set-difference identity for `sameRateConsecVsSingleSet Φ`. -/
theorem sameRateConsecVsSingleSet_eq_sdiff (Φ : ℕ → ℝ) :
    sameRateConsecVsSingleSet Φ =
      consecProductSet Φ \
        {x ∈ Set.Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, Φ n ≤ (cfDigit x (n + 1) : ℝ)} :=
  consecVsSingleSet_eq_sdiff Φ Φ

/-- **Counterexample to the unshifted set-difference notation
$\mathcal{F}(\Phi) = \mathcal{E}_2(\Phi) \setminus \mathcal{E}_1(\Phi)$**. -/
theorem erratum_sameRateConsecVsSingleSet_ne_sdiff :
    let Φ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    (∀ n, 1 ≤ Φ n) ∧
      Tendsto Φ atTop atTop ∧
      infEvalInt 0 (fun n ↦ 2 ^ n - 1) ∈ consecProductSet Φ \ singleQuotientSet Φ ∧
      infEvalInt 0 (fun n ↦ 2 ^ n - 1) ∉ sameRateConsecVsSingleSet Φ ∧
      sameRateConsecVsSingleSet Φ ≠ consecProductSet Φ \ singleQuotientSet Φ := by
  dsimp only
  let a : ℕ → ℕ := fun n ↦ 2 ^ n - 1
  let x : ℝ := infEvalInt 0 a
  have hge1 : ∀ n, 1 ≤ (2 : ℝ) ^ n := fun _ ↦ one_le_pow₀ (by norm_num)
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ha : ∀ n, 1 ≤ n → 1 ≤ a n := fun n hn ↦ by
    have h2 : 2 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hn)
    dsimp [a]; omega
  have hx01 : x ∈ Set.Ico (0 : ℝ) 1 :=
    Ioo_subset_Ico_self (openCylinder_subset_Ioo_zero_one (fun j hj _ ↦ ha j hj)
      (infEvalInt_zero_mem_openCylinder ha 0))
  have hdig : ∀ n, 1 ≤ n → (cfDigit x n : ℝ) = (2 : ℝ) ^ n - 1 := fun n hn ↦ by
    rw [cfDigit_infEvalInt_zero ha hn]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    dsimp [a]; rw [Nat.cast_sub h1]; simp
  have hx_mem : x ∈ consecProductSet (fun n ↦ (2 : ℝ) ^ n) \
      singleQuotientSet (fun n ↦ (2 : ℝ) ^ n) := by
    refine ⟨⟨hx01, (eventually_ge_atTop 2).frequently.mono fun n hn ↦ ?_⟩, fun ⟨_, hf⟩ ↦ ?_⟩
    · rw [hdig n (by omega), hdig (n + 1) (by omega), pow_succ]
      have h2n : (4 : ℝ) ≤ (2 : ℝ) ^ n :=
        (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hn
      nlinarith
    · obtain ⟨n, hge, hn1⟩ := (hf.and_eventually (eventually_ge_atTop 1)).exists
      rw [hdig n hn1] at hge; linarith
  have hx_not_mem : x ∉ sameRateConsecVsSingleSet (fun n ↦ (2 : ℝ) ^ n) := by
    rw [mem_sameRateConsecVsSingleSet_iff]
    rintro ⟨_, _, hev⟩
    obtain ⟨n, hlt, hn1⟩ := (hev.and (eventually_ge_atTop 1)).exists
    rw [hdig (n + 1) (by omega), pow_succ] at hlt
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn1
    linarith
  exact ⟨hge1, htend, hx_mem, hx_not_mem, fun h ↦ hx_not_mem (h ▸ hx_mem)⟩

end TargetSets

/-! ### Section 2: Guarded Logarithmic Growth Rates and Threshold Extraction -/

section GrowthRates

/-- Exponential logarithmic growth rate $\frac{\log \Phi(n)}{n}$ (zero at $n = 0$). -/
noncomputable def expLogRate (Φ : ℕ → ℝ) (n : ℕ) : ℝ := Real.log (Φ n) / (n : ℝ)
theorem expLogRate_def (Φ : ℕ → ℝ) (n : ℕ) : expLogRate Φ n = Real.log (Φ n) / (n : ℝ) := rfl
@[simp, grind =] theorem expLogRate_zero (Φ : ℕ → ℝ) : expLogRate Φ 0 = 0 := by
  simp [expLogRate_def]

/-- Super-exponential double-logarithmic growth rate $\frac{\log \log \Phi(n)}{n}$
(zero at $n = 0$). -/
noncomputable def superExpLogRate (Φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (Real.log (Φ n)) / (n : ℝ)
theorem superExpLogRate_def (Φ : ℕ → ℝ) (n : ℕ) :
    superExpLogRate Φ n = Real.log (Real.log (Φ n)) / (n : ℝ) := rfl
@[simp, grind =] theorem superExpLogRate_zero (Φ : ℕ → ℝ) : superExpLogRate Φ 0 = 0 := by
  simp [superExpLogRate_def]

private lemma rpow_le_of_log_lt_expLogRate {Φ : ℕ → ℝ} {c : ℝ} {n : ℕ}
    (hc : 0 < c) (hΦ : 0 < Φ n) (hn : 1 ≤ n) (hlt : Real.log c < expLogRate Φ n) :
    c ^ (n : ℝ) ≤ Φ n := by
  rw [expLogRate_def, lt_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm, ← Real.log_rpow hc] at hlt
  exact ((Real.log_lt_log_iff (Real.rpow_pos_of_pos hc _) hΦ).mp hlt).le

private lemma le_rpow_of_expLogRate_lt_log {Φ : ℕ → ℝ} {c : ℝ} {n : ℕ}
    (hc : 0 < c) (hn : 1 ≤ n) (hlt : expLogRate Φ n < Real.log c) :
    Φ n ≤ c ^ (n : ℝ) := by
  rcases le_or_gt (Φ n) 0 with hle | hpos
  · exact hle.trans (Real.rpow_pos_of_pos hc _).le
  · rw [expLogRate_def, div_lt_iff₀ (Nat.cast_pos.mpr hn), mul_comm, ← Real.log_rpow hc] at hlt
    exact ((Real.log_lt_log_iff hpos (Real.rpow_pos_of_pos hc _)).mp hlt).le

private lemma exp_rpow_le_of_log_lt_superExpLogRate {Φ : ℕ → ℝ} {c : ℝ} {n : ℕ}
    (hc : 0 < c) (hΦ : 1 < Φ n) (hn : 1 ≤ n) (hlt : Real.log c < superExpLogRate Φ n) :
    Real.exp (c ^ (n : ℝ)) ≤ Φ n := by
  rw [superExpLogRate_def, lt_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm, ← Real.log_rpow hc] at hlt
  have h1 := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hc _) (Real.log_pos hΦ)).mp hlt
  exact (Real.exp_le_exp.mpr h1.le).trans_eq (Real.exp_log (zero_lt_one.trans hΦ))

private lemma le_exp_rpow_of_superExpLogRate_lt_log {Φ : ℕ → ℝ} {c : ℝ} {n : ℕ}
    (hc : 0 < c) (hn : 1 ≤ n) (hlt : superExpLogRate Φ n < Real.log c) :
    Φ n ≤ Real.exp (c ^ (n : ℝ)) := by
  rcases le_or_gt (Φ n) 1 with hle | hgt
  · exact hle.trans (Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hc _)).le
  · rw [superExpLogRate_def, div_lt_iff₀ (Nat.cast_pos.mpr hn), mul_comm, ← Real.log_rpow hc] at hlt
    have h1 := (Real.log_lt_log_iff (Real.log_pos hgt) (Real.rpow_pos_of_pos hc _)).mp hlt
    exact (Real.exp_log (zero_lt_one.trans hgt)).symm.trans_le (Real.exp_le_exp.mpr h1.le)

/-- Exponential lower bound from strict inequality below `EReal`-`liminf` of `expLogRate`. -/
theorem eventually_rpow_le_of_lt_liminf_expLogRate {Φ : ℕ → ℝ} {c : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n) (hc : 0 < c)
    (hlt : (Real.log c : EReal) < Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop) :
    ∀ᶠ n : ℕ in atTop, c ^ (n : ℝ) ≤ Φ n := by
  filter_upwards [Filter.eventually_lt_of_lt_liminf hlt, hΦ, eventually_ge_atTop 1] with
    n hn hpos hn1
  exact rpow_le_of_log_lt_expLogRate hc hpos hn1 (EReal.coe_lt_coe_iff.mp hn)

/-- Frequent upper bound extracted from strict inequality above `EReal`-`liminf` of `expLogRate`. -/
theorem frequently_le_rpow_of_liminf_expLogRate_lt {Φ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlt : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop < (Real.log c : EReal)) :
    ∃ᶠ n : ℕ in atTop, Φ n ≤ c ^ (n : ℝ) :=
  ((Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).and_eventually
      (eventually_ge_atTop 1)).mono
    fun _ ⟨hn, hn1⟩ ↦ le_rpow_of_expLogRate_lt_log hc hn1 (EReal.coe_lt_coe_iff.mp hn)

/-- Exponential lower bound extracted from `liminf (expLogRate Φ) = ⊤`. -/
theorem eventually_rpow_le_of_liminf_expLogRate_eq_top {Φ : ℕ → ℝ} {c : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n) (hc : 0 < c)
    (htop : Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop = ⊤) :
    ∀ᶠ n : ℕ in atTop, c ^ (n : ℝ) ≤ Φ n :=
  eventually_rpow_le_of_lt_liminf_expLogRate hΦ hc (htop ▸ EReal.coe_lt_top (Real.log c))

/-- Eventual exponential upper bound from `Tendsto (expLogRate Φ) atTop (𝓝 L)`. -/
theorem eventually_le_rpow_of_tendsto_expLogRate {Φ : ℕ → ℝ} {L c : ℝ}
    (htend : Tendsto (expLogRate Φ) atTop (𝓝 L)) (hc : 0 < c) (hLc : L < Real.log c) :
    ∀ᶠ n : ℕ in atTop, Φ n ≤ c ^ (n : ℝ) := by
  filter_upwards [htend.eventually (gt_mem_nhds hLc), eventually_ge_atTop 1] with n hn hn1
  exact le_rpow_of_expLogRate_lt_log hc hn1 hn

/-- Eventual exponential lower bound from `Tendsto (expLogRate Φ) atTop (𝓝 L)`. -/
theorem eventually_rpow_le_of_tendsto_expLogRate {Φ : ℕ → ℝ} {L c : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n) (htend : Tendsto (expLogRate Φ) atTop (𝓝 L))
    (hc : 0 < c) (hcL : Real.log c < L) :
    ∀ᶠ n : ℕ in atTop, c ^ (n : ℝ) ≤ Φ n := by
  filter_upwards [htend.eventually (lt_mem_nhds hcL), hΦ, eventually_ge_atTop 1] with
    n hn hpos hn1
  exact rpow_le_of_log_lt_expLogRate hc hpos hn1 hn

/-- Super-exponential lower bound from strict inequality below `EReal`-`liminf` of
`superExpLogRate`. -/
theorem eventually_exp_rpow_le_of_lt_liminf_superExpLogRate {Φ : ℕ → ℝ} {c : ℝ}
    (hΦ : ∀ᶠ n in atTop, 1 < Φ n) (hc : 0 < c)
    (hlt : (Real.log c : EReal) < Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop) :
    ∀ᶠ n : ℕ in atTop, Real.exp (c ^ (n : ℝ)) ≤ Φ n := by
  filter_upwards [Filter.eventually_lt_of_lt_liminf hlt, hΦ, eventually_ge_atTop 1] with
    n hn hgt hn1
  exact exp_rpow_le_of_log_lt_superExpLogRate hc hgt hn1 (EReal.coe_lt_coe_iff.mp hn)

/-- Frequent super-exponential upper bound from strict inequality above `EReal`-`liminf` of
`superExpLogRate`. -/
theorem frequently_le_exp_rpow_of_liminf_superExpLogRate_lt {Φ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlt : Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop < (Real.log c : EReal)) :
    ∃ᶠ n : ℕ in atTop, Φ n ≤ Real.exp (c ^ (n : ℝ)) :=
  ((Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).and_eventually
      (eventually_ge_atTop 1)).mono
    fun _ ⟨hn, hn1⟩ ↦ le_exp_rpow_of_superExpLogRate_lt_log hc hn1 (EReal.coe_lt_coe_iff.mp hn)

/-- Super-exponential lower bound from `liminf (superExpLogRate Φ) = ⊤`. -/
theorem eventually_exp_rpow_le_of_liminf_superExpLogRate_eq_top {Φ : ℕ → ℝ} {c : ℝ}
    (hΦ : ∀ᶠ n in atTop, 1 < Φ n) (hc : 0 < c)
    (htop : Filter.liminf (fun n ↦ (superExpLogRate Φ n : EReal)) atTop = ⊤) :
    ∀ᶠ n : ℕ in atTop, Real.exp (c ^ (n : ℝ)) ≤ Φ n :=
  eventually_exp_rpow_le_of_lt_liminf_superExpLogRate hΦ hc (htop ▸ EReal.coe_lt_top (Real.log c))

/-- Eventual super-exponential upper bound from `Tendsto (superExpLogRate Φ) atTop (𝓝 L)`. -/
theorem eventually_le_exp_rpow_of_tendsto_superExpLogRate {Φ : ℕ → ℝ} {L c : ℝ}
    (htend : Tendsto (superExpLogRate Φ) atTop (𝓝 L)) (hc : 0 < c) (hLc : L < Real.log c) :
    ∀ᶠ n : ℕ in atTop, Φ n ≤ Real.exp (c ^ (n : ℝ)) := by
  filter_upwards [htend.eventually (gt_mem_nhds hLc), eventually_ge_atTop 1] with n hn hn1
  exact le_exp_rpow_of_superExpLogRate_lt_log hc hn1 hn

/-- Eventual super-exponential lower bound from `Tendsto (superExpLogRate Φ) atTop (𝓝 L)`. -/
theorem eventually_exp_rpow_le_of_tendsto_superExpLogRate {Φ : ℕ → ℝ} {L c : ℝ}
    (hΦ : ∀ᶠ n in atTop, 1 < Φ n) (htend : Tendsto (superExpLogRate Φ) atTop (𝓝 L))
    (hc : 0 < c) (hcL : Real.log c < L) :
    ∀ᶠ n : ℕ in atTop, Real.exp (c ^ (n : ℝ)) ≤ Φ n := by
  filter_upwards [htend.eventually (lt_mem_nhds hcL), hΦ, eventually_ge_atTop 1] with
    n hn hgt hn1
  exact exp_rpow_le_of_log_lt_superExpLogRate hc hgt hn1 hn

end GrowthRates

/-! ### Section 3: Hausdorff Borel–Cantelli Lemma and Mass Distribution Principle -/

section HausdorffTools

/-- **Hausdorff Borel–Cantelli lemma** (`ediam` form). -/
theorem hausdorffMeasure_limsup_eq_zero_of_tsum_ediam_rpow_ne_top
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {B : ℕ → Set X} {s : ℝ} (hs : 0 < s) (hsum : (∑' i : ℕ, Metric.ediam (B i) ^ s) ≠ ⊤) :
    μH[s] (Filter.limsup B atTop) = 0 := by
  have hfin : ∀ i : ℕ, Metric.ediam (B i) ^ s ≠ ⊤ :=
    fun i ↦ ne_top_of_le_ne_top hsum (le_tsum (f := fun j ↦ Metric.ediam (B j) ^ s) i)
  have hnn : Summable fun i : ℕ ↦ (Metric.ediam (B i) ^ s).toNNReal :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp
      (by simp_rw [fun i ↦ ENNReal.coe_toNNReal (hfin i)]; exact hsum)
  let tailSum : ℕ → ℝ≥0∞ := fun N ↦ ∑' k : ℕ, Metric.ediam (B (k + N)) ^ s
  have htail_tendsto : Tendsto tailSum atTop (𝓝 0) := by
    have hreal : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ((Metric.ediam (B (k + N)) ^ s).toNNReal : ℝ))
        atTop (𝓝 0) := by
      simpa using tendsto_sum_nat_add fun i : ℕ ↦ ((Metric.ediam (B i) ^ s).toNNReal : ℝ)
    have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    rw [ENNReal.ofReal_zero] at hof
    refine hof.congr fun N ↦ ?_
    have hs_shift : Summable fun k : ℕ ↦ ((Metric.ediam (B (k + N)) ^ s).toNNReal : ℝ) :=
      (_root_.summable_nat_add_iff N).mpr (NNReal.summable_coe.mpr hnn)
    rw [Function.comp_apply, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ NNReal.coe_nonneg _) hs_shift]
    dsimp only [tailSum]
    exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (hfin (k + N))]
  let r : ℕ → ℝ≥0∞ := fun N ↦ tailSum N ^ s⁻¹
  have hr : Tendsto r atTop (𝓝 0) := by
    have h0 := (ENNReal.continuous_rpow_const (y := s⁻¹)).tendsto 0 |>.comp htail_tendsto
    simpa [r, Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hs)] using h0
  have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum s (Filter.limsup B atTop)
    r hr (fun N k ↦ B (k + N))
    (Eventually.of_forall fun N k ↦ by
      have h1 : Metric.ediam (B (k + N)) ^ s ≤ tailSum N :=
        le_tsum (f := fun j ↦ Metric.ediam (B (j + N)) ^ s) k
      have h2 := ENNReal.rpow_le_rpow h1 (inv_nonneg.mpr hs.le)
      rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one] at h2)
    (Eventually.of_forall fun N x hx ↦ by
      rw [Filter.mem_limsup_iff_frequently_mem, frequently_atTop] at hx
      obtain ⟨m, hmN, hxm⟩ := hx N
      exact mem_iUnion.mpr ⟨m - N, by rwa [Nat.sub_add_cancel hmN]⟩)
  exact nonpos_iff_eq_zero.mp (hle.trans_eq htail_tendsto.liminf_eq)

/-- **Hausdorff Borel–Cantelli lemma on `ℝ`** (`Metric.diam` form). -/
theorem hausdorffMeasure_limsup_eq_zero_of_summable_diam_rpow
    {B : ℕ → Set ℝ} {s : ℝ} (hs : 0 < s) (hbdd : ∀ i, Bornology.IsBounded (B i))
    (hsum : Summable fun i : ℕ ↦ Metric.diam (B i) ^ s) :
    μH[s] (Filter.limsup B atTop) = 0 := by
  refine hausdorffMeasure_limsup_eq_zero_of_tsum_ediam_rpow_ne_top hs ?_
  have heq : (fun i : ℕ ↦ Metric.ediam (B i) ^ s) =
      fun i : ℕ ↦ ENNReal.ofReal (Metric.diam (B i) ^ s) := funext fun i ↦ by
    rw [← ENNReal.ofReal_toReal (hbdd i).ediam_ne_top, ← Metric.diam,
      ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs.le]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg Metric.diam_nonneg s) hsum]
  exact ENNReal.ofReal_ne_top

/-- **Mass Distribution Principle** on `ℝ`. -/
theorem ofReal_le_dimH_of_measure_ball_le
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : Set ℝ} (hsupp : μ Fᶜ = 0)
    {c r₀ s : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hball : ∀ x ∈ F, ∀ r, 0 < r → r ≤ r₀ → μ (Metric.ball x r) ≤ ENNReal.ofReal (c * r ^ s)) :
    ENNReal.ofReal s ≤ dimH F := by
  have hμF : μ F ≠ 0 := fun h0 ↦ by
    have h1 : (1 : ℝ≥0∞) ≤ μ F + μ Fᶜ := by
      calc (1 : ℝ≥0∞) = μ Set.univ := (measure_univ (μ := μ)).symm
        _ = μ (F ∪ Fᶜ) := by rw [Set.union_compl_self]
        _ ≤ μ F + μ Fᶜ := measure_union_le F Fᶜ
    rw [h0, hsupp, add_zero] at h1; exact zero_ne_one (le_antisymm zero_le h1)
  refine MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul hμF fun x hx ↦ ⟨c, hc, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨hr_pos, hr_lt⟩
  exact hball x hx r hr_pos hr_lt.le

end HausdorffTools

/-! ### Section 4: Symbolic Continued-Fraction Cylinders, Properties ($P_1$)–($P_5$), and Order -/

section ContinuedFractionPreliminaries

/-- Symbolic continued-fraction cylinder of order `n`:
$I_n(a_1, \dots, a_n) = \{x \in [0, 1) : a_1(x) = a_1, \dots, a_n(x) = a_n\}$. -/
def digitCylinder (a : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k}
theorem digitCylinder_def (a : ℕ → ℕ) (n : ℕ) :
    digitCylinder a n = {x ∈ Set.Ico (0 : ℝ) 1 | ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k} := rfl
@[simp, grind =] theorem mem_digitCylinder_iff {a : ℕ → ℕ} {n : ℕ} {x : ℝ} :
    x ∈ digitCylinder a n ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = a k :=
  Iff.rfl
@[simp, grind =] theorem digitCylinder_zero (a : ℕ → ℕ) :
    digitCylinder a 0 = Set.Ico (0 : ℝ) 1 := by
  ext x
  simp only [mem_digitCylinder_iff, Set.mem_Ico, nonpos_iff_eq_zero, and_iff_left_iff_imp, and_imp]
  intro _ _ k hk1 hk0; omega
theorem digitCylinder_subset_Ico (a : ℕ → ℕ) (n : ℕ) : digitCylinder a n ⊆ Set.Ico (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1
theorem digitCylinder_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ k, 1 ≤ k → k ≤ n → a k = b k) :
    digitCylinder a n = digitCylinder b n := by
  ext x; simp only [mem_digitCylinder_iff]
  exact ⟨fun ⟨hx, hd⟩ ↦ ⟨hx, fun k h1 h2 ↦ (hd k h1 h2).trans (h k h1 h2)⟩,
    fun ⟨hx, hd⟩ ↦ ⟨hx, fun k h1 h2 ↦ (hd k h1 h2).trans (h k h1 h2).symm⟩⟩
theorem digitCylinder_mono_subset (a : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    digitCylinder a n ⊆ digitCylinder a m :=
  fun _ ⟨hx, hd⟩ ↦ ⟨hx, fun k hk1 hkm ↦ hd k hk1 (hkm.trans hmn)⟩
theorem disjoint_digitCylinder_of_exists_ne {a b : ℕ → ℕ} {n : ℕ}
    (hne : ∃ k, 1 ≤ k ∧ k ≤ n ∧ a k ≠ b k) :
    Disjoint (digitCylinder a n) (digitCylinder b n) := by
  obtain ⟨k, hk1, hkn, hab⟩ := hne
  exact disjoint_left.mpr fun _ hxa hxb ↦ hab ((hxa.2 k hk1 hkn).symm.trans (hxb.2 k hk1 hkn))
theorem measurableSet_digitCylinder (a : ℕ → ℕ) (n : ℕ) : MeasurableSet (digitCylinder a n) := by
  have heq : digitCylinder a n =
      Set.Ico (0 : ℝ) 1 ∩ ⋂ k ∈ Finset.Icc 1 n, {x : ℝ | cfDigit x k = a k} := by
    ext x; simp [digitCylinder_def]
  rw [heq]
  exact measurableSet_Ico.inter <| MeasurableSet.biInter (Finset.Icc 1 n).countable_toSet fun k _ ↦
    (measurableSet_singleton (a k)).preimage (measurable_cfDigit k)

/-- Inclusion `openCylinder a n ⊆ digitCylinder a n` for positive digits. -/
theorem openCylinder_subset_digitCylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) : openCylinder a n ⊆ digitCylinder a n :=
  fun _ hx ↦ cfDigit_eq_of_mem_openCylinder ha hx

/-- Inclusion `digitCylinder a n ⊆ cylinder a n` for positive digits. -/
theorem digitCylinder_subset_cylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) : digitCylinder a n ⊆ cylinder a n :=
  fun _ ⟨hx, hd⟩ ↦ mem_cylinder_of_cfDigit_eq hx ha hd

/-- Equality `digitCylinder a n = cylinder a n` when `1 ≤ n` and `2 ≤ a n`. -/
theorem digitCylinder_eq_cylinder_of_two_le {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) (h2 : 2 ≤ a n) :
    digitCylinder a n = cylinder a n :=
  Set.ext fun _ ↦ (mem_cylinder_iff_of_two_le hn ha h2).symm

/-- Equality `digitCylinder a n = openCylinder a n` when `1 ≤ n` and `a n = 1`. -/
theorem digitCylinder_eq_openCylinder_of_eq_one {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) (h1 : a n = 1) :
    digitCylinder a n = openCylinder a n := by
  refine Subset.antisymm (fun x hx ↦ ?_) (openCylinder_subset_digitCylinder ha)
  have hxc : x ∈ cylinder a n := digitCylinder_subset_cylinder ha hx
  have hne : x ≠ (cfNumSeqInt 0 a n : ℝ) / cfDenSeq a n := by
    intro heq
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [cfNumSeqInt_one, cfDenSeq_one, h1] at heq; norm_num at heq; exact hx.1.2.ne heq
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hgt
      have hfin : (cfNumSeqInt 0 a (m + 1 + 1) : ℝ) / cfDenSeq a (m + 1 + 1) =
          finEvalInt 0 a (m + 1 + 1) := (finEvalInt_eq_div 0 ha).symm
      rw [hfin, finEvalInt_append_one_eq_update_succ 0 (by omega : 1 ≤ m + 1) h1] at heq
      let b : ℕ → ℕ := Function.update a (m + 1) (a (m + 1) + 1)
      have hb : ∀ j, 1 ≤ j → j ≤ m + 1 → 1 ≤ b j := fun j hj1 hj2 ↦ by
        by_cases hj : j = m + 1
        · subst hj; dsimp [b]; simp
        · dsimp [b]; rw [Function.update_of_ne hj]; exact ha j hj1 (by omega)
      have hparam : finEvalInt 0 b (m + 1) = cylinderParamEval b (m + 1) 0 := by
        rw [finEvalInt_eq_div 0 hb, cylinderParamEval_at_zero]
      have hdig_b := (cfDigit_eq_of_cylinderParamEval hb le_rfl zero_lt_one (Or.inr (Or.inr (by
        dsimp [b]; rw [Function.update_self]
        have := ha (m + 1) (by omega) (by omega); omega)))).2 (m + 1) (by omega) le_rfl
      rw [← hparam, ← heq, hx.2 (m + 1) (by omega) (by omega)] at hdig_b
      dsimp [b] at hdig_b; rw [Function.update_self] at hdig_b; omega
  rw [cylinder_def] at hxc; rw [openCylinder_def]
  rcases Nat.even_or_odd n with he | ho
  · simp only [he, ↓reduceIte] at hxc
    exact ⟨lt_of_le_of_ne hxc.1 (by rwa [cylinderLeft_of_even a he, ne_comm]), hxc.2⟩
  · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte] at hxc
    exact ⟨hxc.1, lt_of_le_of_ne hxc.2 (by rwa [cylinderRight_of_odd a ho])⟩

/-- On irrational numbers in `[0, 1)`, `digitCylinder a n` and `cylinder a n` coincide. -/
theorem mem_digitCylinder_iff_mem_cylinder_of_irrational {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hirr : Irrational x) (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    x ∈ digitCylinder a n ↔ x ∈ cylinder a n := by
  rw [mem_digitCylinder_iff, mem_cylinder_iff_of_irrational hx hirr ha]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

/-- Irrational subsets of `digitCylinder a n` and `cylinder a n` coincide. -/
theorem digitCylinder_inter_irrational_eq_cylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    {x ∈ digitCylinder a n | Irrational x} = {x ∈ cylinder a n | Irrational x} := by
  ext x; simp only [mem_ofPred_eq]
  refine ⟨fun ⟨hx, hirr⟩ ↦ ⟨digitCylinder_subset_cylinder ha hx, hirr⟩, fun ⟨hxc, hirr⟩ ↦ ?_⟩
  have hIcc := cylinder_subset_Icc_zero_one ha hxc
  have hx01 : x ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨hIcc.1, lt_of_le_of_ne hIcc.2 fun h1 ↦ hirr ⟨1, by simp [h1]⟩⟩
  exact ⟨(mem_digitCylinder_iff_mem_cylinder_of_irrational hx01 hirr ha).mpr hxc, hirr⟩

/-- Lebesgue measure of `digitCylinder a n`:
`volume (digitCylinder a n) = ENNReal.ofReal (1 / (q_n * (q_n + q_{n-1})))`. -/
theorem volume_digitCylinder {a : ℕ → ℕ} {n : ℕ} (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    volume (digitCylinder a n) =
      ENNReal.ofReal (1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) :=
  le_antisymm ((measure_mono (digitCylinder_subset_cylinder ha)).trans_eq (volume_cylinder ha))
    ((volume_openCylinder ha).symm.trans_le (measure_mono (openCylinder_subset_digitCylinder ha)))

/-- Extended diameter `Metric.ediam (digitCylinder a n)`. -/
theorem ediam_digitCylinder {a : ℕ → ℕ} {n : ℕ} (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    Metric.ediam (digitCylinder a n) =
      ENNReal.ofReal (1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) :=
  le_antisymm ((Metric.ediam_mono (digitCylinder_subset_cylinder ha)).trans_eq (ediam_cylinder ha))
    ((ediam_openCylinder ha).symm.trans_le
      (Metric.ediam_mono (openCylinder_subset_digitCylinder ha)))

/-- Exact diameter of `digitCylinder a n`:
`Metric.diam (digitCylinder a n) = 1 / (q_n * (q_n + q_{n-1}))`. -/
theorem diam_digitCylinder {a : ℕ → ℕ} {n : ℕ} (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    Metric.diam (digitCylinder a n) =
      1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  rw [Metric.diam, ediam_digitCylinder ha,
    ENNReal.toReal_ofReal (by have := cfDenSeq_pos ha; positivity)]

/-- Lower diameter bound `1 / (2 * q_n ^ 2) ≤ Metric.diam (digitCylinder a n)`. -/
theorem one_div_two_mul_sq_le_diam_digitCylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    1 / (2 * (cfDenSeq a n : ℝ) ^ 2) ≤ Metric.diam (digitCylinder a n) := by
  rw [diam_digitCylinder ha, ← diam_cylinder ha]; exact one_div_two_mul_sq_le_diam_cylinder ha

/-- Upper diameter bound `Metric.diam (digitCylinder a n) ≤ 1 / q_n ^ 2`. -/
theorem diam_digitCylinder_le_one_div_sq {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    Metric.diam (digitCylinder a n) ≤ 1 / (cfDenSeq a n : ℝ) ^ 2 := by
  rw [diam_digitCylinder ha, ← diam_cylinder ha]; exact diam_cylinder_le_one_div_sq ha

/-- Cassini determinant identity: $p_{n-1} q_n - p_n q_{n-1} = (-1)^n$ for $n \ge 1$. -/
theorem cfNumSeqInt_pred_mul_cfDenSeq_sub (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    cfNumSeqInt 0 a (n - 1) * (cfDenSeq a n : ℤ) -
      cfNumSeqInt 0 a n * (cfDenSeq a (n - 1) : ℤ) = (-1 : ℤ) ^ n := by
  rw [← cfNumZeroPrev_eq_sub_one a hn, ← cfDenPrev_eq_sub_one a hn]
  exact cfNumZeroPrev_mul_cfDenSeq_sub a n

/-- Rational-endpoint discrepancy counterexample separating `digitCylinder` from `cylinder` when
$a_n = 1$. -/
theorem erratum_digitCylinder_ne_cylinder :
    let a : ℕ → ℕ := fun _ ↦ 1
    digitCylinder a 1 = Set.Ioo (1 / 2 : ℝ) 1 ∧
      cylinder a 1 = Set.Ioc (1 / 2 : ℝ) 1 ∧
      digitCylinder a 1 ≠ cylinder a 1 ∧
      (1 / 2 : ℝ) ∈ cylinder a 2 \ digitCylinder a 2 := by
  dsimp only
  have ha1 : ∀ k, 1 ≤ k → k ≤ 1 → 1 ≤ (fun _ : ℕ ↦ 1) k := fun _ _ _ ↦ le_rfl
  have hd1 : digitCylinder (fun _ : ℕ ↦ 1) 1 = Set.Ioo (1 / 2 : ℝ) 1 := by
    rw [digitCylinder_eq_openCylinder_of_eq_one le_rfl ha1 rfl, openCylinder_def,
      cylinderLeft_of_odd _ odd_one, cylinderRight_of_odd _ odd_one]
    simp [cfNumZeroPrev_one, cfDenPrev_one]; norm_num
  have hc1 : cylinder (fun _ : ℕ ↦ 1) 1 = Set.Ioc (1 / 2 : ℝ) 1 := by
    rw [cylinder_one]; norm_num
  have hne1 : digitCylinder (fun _ : ℕ ↦ 1) 1 ≠ cylinder (fun _ : ℕ ↦ 1) 1 := fun h ↦ by
    have hmem : (1 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1 := by rw [← hd1, h, hc1]; norm_num
    exact hmem.2.ne rfl
  obtain ⟨_, _, hc2, _, _, _, _, _⟩ := erratum_cylinder_endpoint_counterexample
  refine ⟨hd1, hc1, hne1, hc2, fun hmem ↦ ?_⟩
  have h1 := hmem.2 1 le_rfl (by omega); omega

/-- Exponential continuant lower bound: $2^{(n - 1) / 2} \le q_n(a_1, \dots, a_n)$ for positive
digits. -/
theorem two_rpow_sub_one_div_two_le_cfDenSeq {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) :
    (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ (cfDenSeq a n : ℝ) := by
  have hhalf : ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
    have hdiv : n ≤ 2 * (n / 2) + 1 := by omega
    have hcast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
    linarith
  have hpow_nat : 2 ^ (n / 2) ≤ cfDenSeq a n := by
    rw [cfDenSeq_def]; exact two_pow_half_le_cfDen fun j hj ↦ ha (j + 1) (by omega) (by omega)
  calc (2 : ℝ) ^ (((n : ℝ) - 1) / 2)
      ≤ (2 : ℝ) ^ ((n / 2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hhalf
    _ = ((2 ^ (n / 2) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ (cfDenSeq a n : ℝ) := by exact_mod_cast hpow_nat

/-- Continuant concatenation ratio bounds $1 \le q_{n+m} / (q_n q_m) \le 2$ (shifted-tail form). -/
theorem cfDenSeq_add_div_mul_bounds {a : ℕ → ℕ} {n m : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n + m → 1 ≤ a k) :
    1 ≤ (cfDenSeq a (n + m) : ℝ) /
          ((cfDenSeq a n : ℝ) * (cfDenSeq (fun i ↦ a (n + i)) m : ℝ)) ∧
      (cfDenSeq a (n + m) : ℝ) /
          ((cfDenSeq a n : ℝ) * (cfDenSeq (fun i ↦ a (n + i)) m : ℝ)) ≤ 2 := by
  have hqn : (0 : ℝ) < cfDenSeq a n :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun k h1 h2 ↦ ha k h1 (by omega))
  have hqm : (0 : ℝ) < cfDenSeq (fun i ↦ a (n + i)) m :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun k h1 h2 ↦ ha (n + k) (by omega) (by omega))
  have hlo : (cfDenSeq a n : ℝ) * (cfDenSeq (fun i ↦ a (n + i)) m : ℝ) ≤ cfDenSeq a (n + m) := by
    exact_mod_cast cfDenSeq_mul_le a n m
  have hhi : (cfDenSeq a (n + m) : ℝ) ≤
      2 * ((cfDenSeq a n : ℝ) * (cfDenSeq (fun i ↦ a (n + i)) m : ℝ)) := by
    exact_mod_cast cfDenSeq_add_le_two_mul (m := n) (n := m) ha
  exact ⟨(one_le_div (mul_pos hqn hqm)).mpr hlo, (div_le_iff₀ (mul_pos hqn hqm)).mpr hhi⟩

/-- Continuant concatenation ratio bounds $1 \le q_{n+m}(ab) / (q_n(a) q_m(b)) \le 2$ (explicit
two-word form). -/
theorem cfDenSeq_concat_div_mul_bounds {a b : ℕ → ℕ} {n m : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ a k) (hb : ∀ k, 1 ≤ k → k ≤ m → 1 ≤ b k) :
    let c : ℕ → ℕ := fun k ↦ if k ≤ n then a k else b (k - n)
    1 ≤ (cfDenSeq c (n + m) : ℝ) / ((cfDenSeq a n : ℝ) * (cfDenSeq b m : ℝ)) ∧
      (cfDenSeq c (n + m) : ℝ) / ((cfDenSeq a n : ℝ) * (cfDenSeq b m : ℝ)) ≤ 2 := by
  intro c
  have hc : ∀ k, 1 ≤ k → k ≤ n + m → 1 ≤ c k := fun k hk1 hkm ↦ by
    dsimp [c]; split_ifs with hkn
    · exact ha k hk1 hkn
    · exact hb (k - n) (by omega) (by omega)
  have hcn : cfDenSeq c n = cfDenSeq a n :=
    cfDenSeq_congr fun k _ hkn ↦ by dsimp [c]; simp [hkn]
  have hcm : cfDenSeq (fun i ↦ c (n + i)) m = cfDenSeq b m :=
    cfDenSeq_congr fun k hk1 _ ↦ by dsimp [c]; simp [show ¬ n + k ≤ n by omega]
  simpa only [hcn, hcm] using cfDenSeq_add_div_mul_bounds hc

private lemma prod_Icc_one_eq_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, f i = ∏ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.prod_insert (by simp), mul_comm]

/-- Lower product bound $\prod_{i=1}^n a_i \le q_n(a_1, \dots, a_n)$. -/
theorem prod_Icc_le_cfDenSeq (a : ℕ → ℕ) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, a i ≤ cfDenSeq a n := by
  rw [prod_Icc_one_eq_range, cfDenSeq_def]; exact prod_le_cfDen fun _ _ ↦ Nat.zero_le _

/-- Upper product bound $q_n(a_1, \dots, a_n) \le \prod_{i=1}^n (a_i + 1)$. -/
theorem cfDenSeq_le_prod_Icc_add_one (a : ℕ → ℕ) (n : ℕ) :
    cfDenSeq a n ≤ ∏ i ∈ Finset.Icc 1 n, (a i + 1) := by
  rw [prod_Icc_one_eq_range, cfDenSeq_def]; exact cfDen_le_prod_add_one fun _ _ ↦ Nat.zero_le _

/-- Factor-of-$2$ product bound $\prod_{i=1}^n (a_i + 1) \le 2^n \prod_{i=1}^n a_i$. -/
theorem prod_Icc_add_one_le_two_pow_mul {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) :
    ∏ i ∈ Finset.Icc 1 n, (a i + 1) ≤ 2 ^ n * ∏ i ∈ Finset.Icc 1 n, a i := by
  calc ∏ i ∈ Finset.Icc 1 n, (a i + 1)
      ≤ ∏ i ∈ Finset.Icc 1 n, (2 * a i) :=
        Finset.prod_le_prod (fun i hi ↦ by
          have := Finset.mem_Icc.mp hi; have := ha i this.1 this.2; omega)
    _ = 2 ^ n * ∏ i ∈ Finset.Icc 1 n, a i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

/-- Combined continuant product bounds:
$\prod_{i=1}^n a_i \le q_n \le \prod_{i=1}^n (a_i + 1) \le 2^n \prod_{i=1}^n a_i$. -/
theorem cfDenSeq_prod_bounds {a : ℕ → ℕ} {n : ℕ} (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) :
    ∏ i ∈ Finset.Icc 1 n, a i ≤ cfDenSeq a n ∧
      cfDenSeq a n ≤ ∏ i ∈ Finset.Icc 1 n, (a i + 1) ∧
      ∏ i ∈ Finset.Icc 1 n, (a i + 1) ≤ 2 ^ n * ∏ i ∈ Finset.Icc 1 n, a i :=
  ⟨prod_Icc_le_cfDenSeq a n, cfDenSeq_le_prod_Icc_add_one a n, prod_Icc_add_one_le_two_pow_mul ha⟩

/-- Exact Diophantine convergent approximation identity for irrational `x ∈ [0, 1)`:
`|x - p_n / q_n| = 1 / (q_n * (q_{n+1} + T^{n+1}(x) * q_n))`. -/
theorem abs_sub_cfNumSeqInt_div_cfDenSeq_eq {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hirr : Irrational x) (n : ℕ) :
    |x - (cfNumSeqInt 0 (cfDigit x) n : ℝ) / (cfDenSeq (cfDigit x) n : ℝ)| =
      1 / ((cfDenSeq (cfDigit x) n : ℝ) *
        ((cfDenSeq (cfDigit x) (n + 1) : ℝ) +
          gaussMap^[n + 1] x * (cfDenSeq (cfDigit x) n : ℝ))) := by
  have hd : ∀ k, 1 ≤ k → 1 ≤ cfDigit x k := (irrational_iff_forall_one_le_cfDigit hx).mp hirr
  set y : ℝ := gaussMap^[n] x
  have hy_pos : 0 < y := (one_le_cfDigit_succ_iff hx n).mp (hd (n + 1) (by omega))
  have hy_inv : y⁻¹ = (cfDigit x (n + 1) : ℝ) + gaussMap^[n + 1] x := by
    rw [inv_eq_gaussDigit_add_gaussMap y, ← cfDigit_succ_cast_real hx n,
      Function.iterate_succ_apply']
  cases n with
  | zero =>
    simp only [cfNumSeqInt_zero, Int.cast_zero, cfDenSeq_zero, Nat.cast_one, div_one, sub_zero,
      cfDenSeq_one, zero_add, mul_one, one_mul]
    have hx_pos : 0 < x := by simpa [y] using hy_pos
    have hy_inv_x : x⁻¹ = (cfDigit x 1 : ℝ) + gaussMap^[1] x := by simpa [y] using hy_inv
    rw [abs_of_pos hx_pos, ← hy_inv_x]; simp only [one_div, inv_inv]
  | succ m =>
    have hnum_cast : (cfNumSeqInt 0 (cfDigit x) (m + 1) : ℝ) =
        (cfNumSeq (cfDigit x) (m + 1) : ℝ) := by
      have h0 : (0 : ℤ) = (cfDigit x 0 : ℤ) := by simp
      rw [h0, cfNumSeqInt_natCast, Int.cast_natCast]
    rw [hnum_cast, sub_cfNumSeq_div_cfDenSeq_eq_gaussMap hx (by omega) fun k hk _ ↦ hd k hk,
      Nat.add_sub_cancel]
    have hqn : (0 : ℝ) < cfDenSeq (cfDigit x) (m + 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun k hk _ ↦ hd k hk)
    have hqm : (0 : ℝ) ≤ cfDenSeq (cfDigit x) m := Nat.cast_nonneg _
    have hden1 : 0 < (cfDenSeq (cfDigit x) (m + 1) : ℝ) *
        ((cfDenSeq (cfDigit x) (m + 1) : ℝ) + y * cfDenSeq (cfDigit x) m) := by positivity
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hy_pos, abs_of_pos hden1]
    have hrec : (cfDenSeq (cfDigit x) (m + 2) : ℝ) +
        gaussMap^[m + 2] x * (cfDenSeq (cfDigit x) (m + 1) : ℝ) =
        y⁻¹ * (cfDenSeq (cfDigit x) (m + 1) : ℝ) + (cfDenSeq (cfDigit x) m : ℝ) := by
      rw [cfDenSeq_add_two, hy_inv]; push_cast; ring
    rw [hrec]
    have hd2 : y⁻¹ * (cfDenSeq (cfDigit x) (m + 1) : ℝ) + cfDenSeq (cfDigit x) m ≠ 0 := by
      positivity
    field_simp [hy_pos.ne', hqn.ne', hden1.ne', hd2]

/-- Strict Diophantine lower bound `1 / (3 * a_{n+1} * q_n ^ 2) < |x - p_n / q_n|` for irrational
`x ∈ [0, 1)`. -/
theorem one_div_three_mul_lt_abs_sub_cfNumSeqInt_div {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hirr : Irrational x) (n : ℕ) :
    1 / (3 * (cfDigit x (n + 1) : ℝ) * (cfDenSeq (cfDigit x) n : ℝ) ^ 2) <
      |x - (cfNumSeqInt 0 (cfDigit x) n : ℝ) / (cfDenSeq (cfDigit x) n : ℝ)| := by
  have hd : ∀ k, 1 ≤ k → 1 ≤ cfDigit x k := (irrational_iff_forall_one_le_cfDigit hx).mp hirr
  rw [abs_sub_cfNumSeqInt_div_cfDenSeq_eq hx hirr n, cfDenSeq_succ_eq_mul_add_prev]; push_cast
  have hqn : (0 : ℝ) < cfDenSeq (cfDigit x) n :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun k hk _ ↦ hd k hk)
  have hprev : (cfDenPrev (cfDigit x) n : ℝ) ≤ cfDenSeq (cfDigit x) n := by
    exact_mod_cast cfDenPrev_le_cfDenSeq fun k hk _ ↦ hd k hk
  have ha1 : (1 : ℝ) ≤ cfDigit x (n + 1) := by exact_mod_cast hd (n + 1) (by omega)
  have ht0 : 0 ≤ gaussMap^[n + 1] x := (iterate_gaussMap_mem_Ico hx (n + 1)).1
  have ht1 : gaussMap^[n + 1] x < 1 := (iterate_gaussMap_mem_Ico hx (n + 1)).2
  have hprev_nn : (0 : ℝ) ≤ cfDenPrev (cfDigit x) n := Nat.cast_nonneg _
  have hlt1 : (cfDigit x (n + 1) : ℝ) * (cfDenSeq (cfDigit x) n : ℝ) +
      (cfDenPrev (cfDigit x) n : ℝ) + gaussMap^[n + 1] x * (cfDenSeq (cfDigit x) n : ℝ) <
      3 * (cfDigit x (n + 1) : ℝ) * (cfDenSeq (cfDigit x) n : ℝ) := by nlinarith
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

/-- Strict Diophantine upper bound `|x - p_n / q_n| < 1 / (a_{n+1} * q_n ^ 2)` for irrational
`x ∈ [0, 1)`. -/
theorem abs_sub_cfNumSeqInt_div_lt_one_div_mul {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hirr : Irrational x) (n : ℕ) :
    |x - (cfNumSeqInt 0 (cfDigit x) n : ℝ) / (cfDenSeq (cfDigit x) n : ℝ)| <
      1 / ((cfDigit x (n + 1) : ℝ) * (cfDenSeq (cfDigit x) n : ℝ) ^ 2) := by
  have hd : ∀ k, 1 ≤ k → 1 ≤ cfDigit x k := (irrational_iff_forall_one_le_cfDigit hx).mp hirr
  rw [abs_sub_cfNumSeqInt_div_cfDenSeq_eq hx hirr n, cfDenSeq_succ_eq_mul_add_prev]; push_cast
  have hqn : (0 : ℝ) < cfDenSeq (cfDigit x) n :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun k hk _ ↦ hd k hk)
  have ha1 : (1 : ℝ) ≤ cfDigit x (n + 1) := by exact_mod_cast hd (n + 1) (by omega)
  have ht_pos : 0 < gaussMap^[n + 1] x :=
    (one_le_cfDigit_succ_iff hx (n + 1)).mp (hd (n + 2) (by omega))
  have hprev_nn : (0 : ℝ) ≤ cfDenPrev (cfDigit x) n := Nat.cast_nonneg _
  have hlt1 : (cfDigit x (n + 1) : ℝ) * (cfDenSeq (cfDigit x) n : ℝ) <
      (cfDigit x (n + 1) : ℝ) * (cfDenSeq (cfDigit x) n : ℝ) +
      (cfDenPrev (cfDigit x) n : ℝ) + gaussMap^[n + 1] x * (cfDenSeq (cfDigit x) n : ℝ) := by
    nlinarith [mul_pos ht_pos hqn]
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

private lemma inv_mul_sqrt_le_two_mul_sub {m : ℕ} (hm : 2 ≤ m) :
    1 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
      2 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := by
  set x : ℝ := (m : ℝ)
  have hx2 : 2 ≤ x := by dsimp [x]; exact_mod_cast hm
  have hx1_pos : 0 < x - 1 := by linarith
  have hx_pos : 0 < x := by linarith
  have hsx1 : 0 < Real.sqrt (x - 1) := Real.sqrt_pos.mpr hx1_pos
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hprod_le : Real.sqrt (x - 1) * Real.sqrt x ≤ x + 1 := by
    have hsq : (Real.sqrt (x - 1) * Real.sqrt x) ^ 2 ≤ (x + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx1_pos.le, Real.sq_sqrt hx_pos.le]; nlinarith
    nlinarith [sq_nonneg (Real.sqrt (x - 1) * Real.sqrt x - (x + 1))]
  have hdiff_sq : (Real.sqrt x - Real.sqrt (x - 1)) * (Real.sqrt x + Real.sqrt (x - 1)) = 1 := by
    nlinarith [Real.sq_sqrt hx_pos.le, Real.sq_sqrt hx1_pos.le]
  have hnum : Real.sqrt (x - 1) ≤ 2 * x * (Real.sqrt x - Real.sqrt (x - 1)) := by
    have hmul : Real.sqrt (x - 1) * (Real.sqrt x + Real.sqrt (x - 1)) ≤
        2 * x * ((Real.sqrt x - Real.sqrt (x - 1)) * (Real.sqrt x + Real.sqrt (x - 1))) := by
      rw [hdiff_sq, mul_one]; nlinarith [Real.sq_sqrt hx1_pos.le]
    nlinarith
  rw [div_sub_div _ _ hsx1.ne' hsx.ne', one_mul, mul_one, mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma tsum_pnat_inv_mul_sqrt_le_three :
    (∑' d : {m : ℕ // 1 ≤ m}, ENNReal.ofReal (1 / ((d.1 : ℝ) * Real.sqrt (d.1 : ℝ)))) ≤ 3 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ d ∈ s, d.1 ≤ M + 1 :=
    ⟨s.sup fun d ↦ d.1, fun d hd ↦ (Finset.le_sup (f := fun x : {m : ℕ // 1 ≤ m} ↦ x.1) hd).trans
      (Nat.le_succ _)⟩
  let emb : {m : ℕ // 1 ≤ m} ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : s.map emb ⊆ insert 1 ((Finset.range M).map ⟨(· + 2), add_left_injective 2⟩) := by
    intro m hm; rcases Finset.mem_map.mp hm with ⟨d, hd, rfl⟩
    change d.1 ∈ _
    rcases eq_or_lt_of_le d.2 with heq | hgt
    · rw [← heq]; exact Finset.mem_insert_self 1 _
    · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
        ⟨d.1 - 2, Finset.mem_range.mpr (by have := hM d hd; omega), by dsimp; omega⟩)
  calc (∑ d ∈ s, ENNReal.ofReal (1 / ((d.1 : ℝ) * Real.sqrt (d.1 : ℝ))))
      = ∑ m ∈ s.map emb, ENNReal.ofReal (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) :=
        (Finset.sum_map s emb fun m : ℕ ↦
          ENNReal.ofReal (1 / ((m : ℝ) * Real.sqrt (m : ℝ)))).symm
    _ ≤ ∑ m ∈ insert 1 ((Finset.range M).map ⟨(· + 2), add_left_injective 2⟩),
          ENNReal.ofReal (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := Finset.sum_le_sum_of_subset hsub
    _ = ENNReal.ofReal 1 + ∑ k ∈ Finset.range M,
          ENNReal.ofReal (1 / (((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ))) := by
        rw [Finset.sum_insert (by simp), Finset.sum_map]; simp
    _ ≤ 1 + ENNReal.ofReal (∑ k ∈ Finset.range M,
          2 * (1 / Real.sqrt (((k + 1 : ℕ) : ℝ)) - 1 / Real.sqrt (((k + 2 : ℕ) : ℝ)))) := by
        rw [ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by
          have hle : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k + 1 ≤ k + 2))
          have hp : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
          linarith [one_div_le_one_div_of_le hp hle]]
        refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ENNReal.ofReal_le_ofReal ?_)
        have hk2 : 2 ≤ k + 2 := by omega
        have hsub1 : (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        have hinv := inv_mul_sqrt_le_two_mul_sub hk2
        rwa [hsub1] at hinv
    _ ≤ 1 + 2 := by
        gcongr
        rw [← Finset.mul_sum,
          Finset.sum_range_sub' (fun j : ℕ ↦ 1 / Real.sqrt (((j + 1 : ℕ) : ℝ))) M]
        simp only [Nat.zero_add, Nat.cast_one, Real.sqrt_one, div_one]
        have hpos : (0 : ℝ) ≤ 1 / Real.sqrt (((M + 1 : ℕ) : ℝ)) := by positivity
        simpa using ENNReal.ofReal_le_ofReal (by linarith :
          2 * (1 - 1 / Real.sqrt (((M + 1 : ℕ) : ℝ))) ≤ 2)
    _ = 3 := by norm_num

private lemma tsum_fin_prod_ennreal {α : Type*} (f : α → ℝ≥0∞) :
    ∀ n : ℕ, (∑' w : Fin n → α, ∏ i : Fin n, f (w i)) = (∑' d : α, f d) ^ n
  | 0 => by have : Unique (Fin 0 → α) := inferInstance; rw [tsum_fintype]; simp
  | n + 1 => by
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) := (Fin.consEquiv fun _ ↦ α).symm
    rw [← e.symm.tsum_eq, pow_succ', ← tsum_fin_prod_ennreal f n]
    have hmul : ∀ (a : α) (u : Fin n → α),
        (∏ i : Fin (n + 1), f (e.symm (a, u) i)) = f a * ∏ i : Fin n, f (u i) :=
      fun a u ↦ Fin.prod_univ_succ _
    calc (∑' p : α × (Fin n → α), ∏ i : Fin (n + 1), f (e.symm p i))
        = ∑' a : α, ∑' u : Fin n → α, (f a * ∏ i : Fin n, f (u i)) := by
            rw [tsum_prod']; exact tsum_congr fun a ↦ tsum_congr fun u ↦ hmul a u
      _ = (∑' d : α, f d) * ∑' w : Fin n → α, ∏ i : Fin n, f (w i) := by
            simp_rw [ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]

/-- Almost-everywhere exponential upper bound on convergent denominators: there exists $K > 1$
(`K = 16`) such that for Lebesgue-a.e. $x \in [0, 1)$, $q_n(x) \le K^n$ for all sufficiently
large $n$. -/
theorem exists_ae_eventually_cfDenSeq_le_pow :
    ∃ K : ℝ, 1 < K ∧ ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∀ᶠ n in atTop, (cfDenSeq (cfDigit x) n : ℝ) ≤ K ^ n := by
  refine ⟨16, by norm_num, ?_⟩
  let PosD := {m : ℕ // 1 ≤ m}
  let wSeq : ∀ {n : ℕ}, (Fin n → PosD) → ℕ → ℕ := fun {n} w j ↦
    if h : 1 ≤ j ∧ j ≤ n then (w ⟨j - 1, by omega⟩).1 else 1
  let A : ℕ → Set ℝ := fun n ↦
    {x ∈ Set.Ico (0 : ℝ) 1 | Irrational x ∧ (16 : ℝ) ^ n < (cfDenSeq (cfDigit x) n : ℝ)}
  have hvol_A : ∀ n : ℕ, volume (A n) ≤ (3 / 4 : ℝ≥0∞) ^ n := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · have hemp : A 0 = ∅ := by ext x; simp [A]
      simp [hemp]
    · have hcov : A n ⊆ ⋃ (w : Fin n → PosD)
          (_ : (16 : ℝ) ^ n < (cfDenSeq (wSeq w) n : ℝ)), cylinder (wSeq w) n := by
        intro x ⟨hx, hirr, hgt⟩
        have hd := (irrational_iff_forall_one_le_cfDigit hx).mp hirr
        let w : Fin n → PosD := fun i ↦ ⟨cfDigit x (i.1 + 1), hd (i.1 + 1) (by omega)⟩
        have hweq : ∀ k, 1 ≤ k → k ≤ n → wSeq w k = cfDigit x k := fun k hk1 hkn ↦ by
          dsimp [wSeq, w]; split_ifs with hcond
          · congr 1; omega
          · exact absurd ⟨hk1, hkn⟩ hcond
        refine mem_iUnion₂.mpr ⟨w, by rwa [cfDenSeq_congr hweq], ?_⟩
        exact mem_cylinder_of_cfDigit_eq hx (fun k hk1 hkn ↦ by rw [hweq k hk1 hkn]; exact hd k hk1)
          fun k hk1 hkn ↦ (hweq k hk1 hkn).symm
      calc volume (A n)
          ≤ ∑' w : Fin n → PosD,
              ⨆ (_ : (16 : ℝ) ^ n < (cfDenSeq (wSeq w) n : ℝ)), volume (cylinder (wSeq w) n) := by
            have hbi : volume (⋃ (w : Fin n → PosD)
                (_ : (16 : ℝ) ^ n < (cfDenSeq (wSeq w) n : ℝ)), cylinder (wSeq w) n) ≤
                ∑' w : Fin n → PosD,
                  ⨆ (_ : (16 : ℝ) ^ n < (cfDenSeq (wSeq w) n : ℝ)),
                    volume (cylinder (wSeq w) n) := by
              refine (measure_iUnion_le _).trans (tsum_le_tsum fun w ↦ ?_)
              by_cases hgt : (16 : ℝ) ^ n < (cfDenSeq (wSeq w) n : ℝ) <;> simp [hgt]
            exact (measure_mono hcov).trans hbi
        _ ≤ ∑' w : Fin n → PosD,
              ENNReal.ofReal ((1 / 4 : ℝ) ^ n) *
                ∏ i : Fin n, ENNReal.ofReal (1 / (((w i).1 : ℝ) * Real.sqrt ((w i).1 : ℝ))) := by
            refine tsum_le_tsum fun w ↦ iSup_le fun hgt ↦ ?_
            have hw1 : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ wSeq w k := fun k hk1 hkn ↦ by
              dsimp [wSeq]; simp only [hk1, hkn, and_self]; exact (w _).2
            set q : ℝ := (cfDenSeq (wSeq w) n : ℝ)
            set P : ℝ := ∏ i : Fin n, ((w i).1 : ℝ)
            have hP_le_q : P ≤ q := by
              have hp0 := prod_Icc_le_cfDenSeq (wSeq w) n
              rw [prod_Icc_one_eq_range, ← Fin.prod_univ_eq_prod_range] at hp0
              have hp_real : (∏ i : Fin n, (wSeq w (i.1 + 1) : ℝ)) ≤
                  (cfDenSeq (wSeq w) n : ℝ) := by exact_mod_cast hp0
              have heqP : (∏ i : Fin n, (wSeq w (i.1 + 1) : ℝ)) = P :=
                Finset.prod_congr rfl fun i _ ↦ by
                  dsimp [wSeq]
                  simp only [show 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n from ⟨by omega, by omega⟩]; simp
              rwa [heqP] at hp_real
            have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (w i).2
            have hq_pos : 0 < q := lt_of_lt_of_le hP_pos hP_le_q
            have hsq16 : (4 : ℝ) ^ n < Real.sqrt q := by
              have h4 : Real.sqrt ((16 : ℝ) ^ n) = (4 : ℝ) ^ n := by
                rw [show (16 : ℝ) ^ n = ((4 : ℝ) ^ n) ^ 2 by
                      rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
              rw [← h4]; exact Real.sqrt_lt_sqrt (by positivity) hgt
            have hP32 : P * Real.sqrt P ≤ q * Real.sqrt q :=
              mul_le_mul hP_le_q (Real.sqrt_le_sqrt hP_le_q) (Real.sqrt_nonneg _) hq_pos.le
            have hq2 : (4 : ℝ) ^ n * (P * Real.sqrt P) ≤ q ^ 2 := by
              calc (4 : ℝ) ^ n * (P * Real.sqrt P)
                  ≤ Real.sqrt q * (q * Real.sqrt q) :=
                    mul_le_mul hsq16.le hP32 (by positivity) (Real.sqrt_nonneg _)
                _ = q * (Real.sqrt q * Real.sqrt q) := by ring
                _ = q ^ 2 := by rw [Real.mul_self_sqrt hq_pos.le, sq]
            have hinv_le : 1 / q ^ 2 ≤ (1 / 4 : ℝ) ^ n * (1 / (P * Real.sqrt P)) := by
              rw [one_div_pow, div_mul_div_comm, one_mul]
              exact one_div_le_one_div_of_le (by positivity) hq2
            have hprod_eq : ENNReal.ofReal (1 / (P * Real.sqrt P)) =
                ∏ i : Fin n,
                  ENNReal.ofReal (1 / (((w i).1 : ℝ) * Real.sqrt ((w i).1 : ℝ))) := by
              have hsqrtP : Real.sqrt P = ∏ i : Fin n, Real.sqrt ((w i).1 : ℝ) :=
                Real.sqrt_prod Finset.univ fun i _ ↦ Nat.cast_nonneg _
              rw [hsqrtP, ← Finset.prod_mul_distrib]
              have hdiv_prod : 1 / ∏ i : Fin n, (((w i).1 : ℝ) * Real.sqrt ((w i).1 : ℝ)) =
                  ∏ i : Fin n, (1 / (((w i).1 : ℝ) * Real.sqrt ((w i).1 : ℝ))) := by
                simp only [one_div, Finset.prod_inv_distrib]
              rw [hdiv_prod]; exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity
            calc volume (cylinder (wSeq w) n)
                = ENNReal.ofReal (Metric.diam (cylinder (wSeq w) n)) := by
                    rw [volume_cylinder hw1, diam_cylinder hw1]
              _ ≤ ENNReal.ofReal (1 / q ^ 2) :=
                    ENNReal.ofReal_le_ofReal (diam_cylinder_le_one_div_sq hw1)
              _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ n * (1 / (P * Real.sqrt P))) :=
                    ENNReal.ofReal_le_ofReal hinv_le
              _ = ENNReal.ofReal ((1 / 4 : ℝ) ^ n) *
                    ∏ i : Fin n,
                      ENNReal.ofReal (1 / (((w i).1 : ℝ) * Real.sqrt ((w i).1 : ℝ))) := by
                    rw [ENNReal.ofReal_mul (by positivity), hprod_eq]
        _ ≤ (3 / 4 : ℝ≥0∞) ^ n := by
            rw [ENNReal.tsum_mul_left, tsum_fin_prod_ennreal (fun d : PosD ↦
              ENNReal.ofReal (1 / ((d.1 : ℝ) * Real.sqrt (d.1 : ℝ)))) n]
            have h14 : ENNReal.ofReal ((1 / 4 : ℝ) ^ n) = (1 / 4 : ℝ≥0∞) ^ n := by
              rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; simp
            rw [h14]
            calc (1 / 4 : ℝ≥0∞) ^ n *
                  (∑' d : PosD, ENNReal.ofReal (1 / ((d.1 : ℝ) * Real.sqrt (d.1 : ℝ)))) ^ n
                ≤ (1 / 4 : ℝ≥0∞) ^ n * (3 : ℝ≥0∞) ^ n := by
                    gcongr; exact tsum_pnat_inv_mul_sqrt_le_three
              _ = (3 / 4 : ℝ≥0∞) ^ n := by
                    rw [← mul_pow]; congr 1; rw [one_div, ← ENNReal.div_eq_inv_mul]
  have hsum_lt : (∑' n : ℕ, volume (A n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hvol_A)
    rw [ENNReal.tsum_geometric]
    have hsub0 : (1 - (3 / 4 : ℝ≥0∞)) ≠ 0 := fun h0 ↦
      (ENNReal.div_lt_of_lt_mul (by norm_num) : (3 / 4 : ℝ≥0∞) < 1).not_ge
        (tsub_eq_zero_iff_le.mp h0)
    exact ENNReal.inv_ne_top.mpr hsub0
  have hbc : volume (Filter.limsup A atTop) = 0 :=
    MeasureTheory.measure_limsup_atTop_eq_zero hsum_lt
  rw [ae_restrict_iff' measurableSet_Ico, eventually_iff_exists_mem]
  refine ⟨(Set.range (Rat.cast : ℚ → ℝ) ∪ Filter.limsup A atTop)ᶜ,
    mem_ae_iff.mpr (by
      rw [compl_compl]; exact measure_union_null ((countable_range _).measure_zero volume) hbc),
    fun x hx hx01 ↦ ?_⟩
  rw [mem_compl_iff, mem_union, not_or] at hx
  have hirr : Irrational x := fun hrat ↦ hx.1 hrat
  have hnot : ¬ ∃ᶠ n in atTop, x ∈ A n := by
    rw [← Filter.mem_limsup_iff_frequently_mem]; exact hx.2
  rw [Filter.not_frequently] at hnot
  exact hnot.mono fun n hn ↦ not_lt.mp fun hgt ↦ hn ⟨hx01, hirr, hgt⟩

/-- Explicit two-sided equivalence bounds between `gaussMeasure` and Lebesgue measure on
`[0, 1)`. -/
theorem gaussMeasure_bounds_volume_Ico {A : Set ℝ} (hA : MeasurableSet A) :
    ENNReal.ofReal ((2 * Real.log 2)⁻¹) * volume (A ∩ Set.Ico 0 1) ≤ gaussMeasure A ∧
      gaussMeasure A ≤ ENNReal.ofReal ((Real.log 2)⁻¹) * volume (A ∩ Set.Ico 0 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hIco_eq : volume (A ∩ Set.Icc 0 1) = volume (A ∩ Set.Ico 0 1) := by
    have hunion : A ∩ Set.Icc (0 : ℝ) 1 = (A ∩ Set.Ico 0 1) ∪ (A ∩ {1}) := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_union, mem_Ico, mem_singleton_iff]
      exact ⟨fun ⟨hx, h0, h1⟩ ↦ h1.lt_or_eq.imp (fun h ↦ ⟨hx, h0, h⟩) (fun h ↦ ⟨hx, h⟩),
        fun h ↦ h.elim (fun ⟨hx, h0, h1⟩ ↦ ⟨hx, h0, h1.le⟩)
          (fun ⟨hx, h1⟩ ↦ ⟨hx, by linarith, h1.le⟩)⟩
    have hnull : volume (A ∩ {(1 : ℝ)}) = 0 :=
      measure_mono_null inter_subset_right Real.volume_singleton
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_right A Ico_subset_Icc_self))
    rw [hunion]; exact (measure_union_le _ _).trans_eq (by rw [hnull, add_zero])
  rw [gaussMeasure_def, genGaussMeasure_def, withDensity_apply _ hA, Measure.restrict_restrict hA]
  have hlo : ∀ x ∈ A ∩ Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal ((2 * Real.log 2)⁻¹) ≤ ENNReal.ofReal (genGaussDensity 1 x) := fun x hx ↦ by
    rw [← gaussDensity_def, gaussDensity_eq]; refine ENNReal.ofReal_le_ofReal ?_
    have hpos : 0 < Real.log 2 * (1 + x) := by nlinarith [hx.2.1]
    rw [inv_le_inv₀ (by positivity) hpos]; nlinarith [hx.2.2]
  have hhi : ∀ x ∈ A ∩ Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal (genGaussDensity 1 x) ≤ ENNReal.ofReal ((Real.log 2)⁻¹) := fun x hx ↦ by
    rw [← gaussDensity_def, gaussDensity_eq]; refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_le_inv₀ (by nlinarith [hx.2.1]) hlog2]; nlinarith [hx.2.1]
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal ((2 * Real.log 2)⁻¹) * volume (A ∩ Set.Ico 0 1)
        = ∫⁻ _ in A ∩ Set.Icc 0 1, ENNReal.ofReal ((2 * Real.log 2)⁻¹) := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hIco_eq]
      _ ≤ ∫⁻ x in A ∩ Set.Icc 0 1, ENNReal.ofReal (genGaussDensity 1 x) :=
            setLIntegral_mono' (hA.inter measurableSet_Icc) hlo
  · calc (∫⁻ x in A ∩ Set.Icc 0 1, ENNReal.ofReal (genGaussDensity 1 x))
        ≤ ∫⁻ _ in A ∩ Set.Icc 0 1, ENNReal.ofReal ((Real.log 2)⁻¹) :=
            setLIntegral_mono' (hA.inter measurableSet_Icc) hhi
      _ = ENNReal.ofReal ((Real.log 2)⁻¹) * volume (A ∩ Set.Ico 0 1) := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hIco_eq]

/-- `gaussMeasure` is absolutely continuous with respect to `volume.restrict [0, 1)`. -/
theorem gaussMeasure_absolutelyContinuous_volume_Ico :
    gaussMeasure ≪ volume.restrict (Set.Ico (0 : ℝ) 1) :=
  Measure.AbsolutelyContinuous.mk fun _ hs h0 ↦ nonpos_iff_eq_zero.mp <|
    (gaussMeasure_bounds_volume_Ico hs).2.trans_eq <| by
      rw [Measure.restrict_apply hs] at h0; rw [h0, mul_zero]

/-- `volume.restrict [0, 1)` is absolutely continuous with respect to `gaussMeasure`. -/
theorem volume_Ico_absolutelyContinuous_gaussMeasure :
    volume.restrict (Set.Ico (0 : ℝ) 1) ≪ gaussMeasure :=
  Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    have hle := (gaussMeasure_bounds_volume_Ico hs).1
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hle
    have hc : ENNReal.ofReal ((2 * Real.log 2)⁻¹) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (mul_pos two_pos (Real.log_pos (by norm_num))))).ne'
    rw [Measure.restrict_apply hs]; exact hle.resolve_left hc

/-- Strict left-to-right ordering of sibling cylinders `cylinder a (n + 1)` and
`cylinder b (n + 1)` for odd `n` when `a` and `b` agree up to `n` and `a (n + 1) < b (n + 1)`. -/
theorem lt_of_mem_cylinder_of_odd {a b : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n + 1 → 1 ≤ a k)
    (hpre : ∀ k, 1 ≤ k → k ≤ n → a k = b k) (ho : Odd n) (hlt : a (n + 1) < b (n + 1))
    {x y : ℝ} (hx : x ∈ cylinder a (n + 1)) (hy : y ∈ cylinder b (n + 1)) : x < y := by
  have hca : cylinder a (n + 1) = cylinder (Function.update a (n + 1) (a (n + 1))) (n + 1) :=
    cylinder_congr fun k _ _ ↦ by simp
  have hcb : cylinder b (n + 1) = cylinder (Function.update a (n + 1) (b (n + 1))) (n + 1) :=
    cylinder_congr fun k hk1 hkn1 ↦ by
      by_cases hk : k = n + 1
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact (hpre k hk1 (by omega)).symm
  exact lt_of_mem_cylinder_update_of_odd (fun k h1 h2 ↦ ha k h1 (by omega)) ho
    (ha (n + 1) (by omega) le_rfl) hlt (hca ▸ hx) (hcb ▸ hy)

/-- Strict right-to-left ordering of sibling cylinders `cylinder a (n + 1)` and
`cylinder b (n + 1)` for even `n` when `a` and `b` agree up to `n` and `b (n + 1) < a (n + 1)`. -/
theorem lt_of_mem_cylinder_of_even {a b : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n + 1 → 1 ≤ a k) (hb : ∀ k, 1 ≤ k → k ≤ n + 1 → 1 ≤ b k)
    (hpre : ∀ k, 1 ≤ k → k ≤ n → a k = b k) (he : Even n) (hlt : b (n + 1) < a (n + 1))
    {x y : ℝ} (hx : x ∈ cylinder a (n + 1)) (hy : y ∈ cylinder b (n + 1)) : x < y := by
  have hca : cylinder a (n + 1) = cylinder (Function.update a (n + 1) (a (n + 1))) (n + 1) :=
    cylinder_congr fun k _ _ ↦ by simp
  have hcb : cylinder b (n + 1) = cylinder (Function.update a (n + 1) (b (n + 1))) (n + 1) :=
    cylinder_congr fun k hk1 hkn1 ↦ by
      by_cases hk : k = n + 1
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact (hpre k hk1 (by omega)).symm
  exact lt_of_mem_cylinder_update_of_even (fun k h1 h2 ↦ ha k h1 (by omega)) he
    (hb (n + 1) (by omega) le_rfl) hlt (hca ▸ hx) (hcb ▸ hy)

/-- Strict left-to-right ordering of sibling digit cylinders `digitCylinder a (n + 1)` and
`digitCylinder b (n + 1)` for odd `n` when `a` and `b` agree up to `n` and
`a (n + 1) < b (n + 1)`. -/
theorem lt_of_mem_digitCylinder_of_odd {a b : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n + 1 → 1 ≤ a k) (hb : ∀ k, 1 ≤ k → k ≤ n + 1 → 1 ≤ b k)
    (hpre : ∀ k, 1 ≤ k → k ≤ n → a k = b k) (ho : Odd n) (hlt : a (n + 1) < b (n + 1))
    {x y : ℝ} (hx : x ∈ digitCylinder a (n + 1)) (hy : y ∈ digitCylinder b (n + 1)) : x < y :=
  lt_of_mem_cylinder_of_odd ha hpre ho hlt
    (digitCylinder_subset_cylinder ha hx) (digitCylinder_subset_cylinder hb hy)

/-- Strict right-to-left ordering of sibling digit cylinders `digitCylinder a (n + 1)` and
`digitCylinder b (n + 1)` for even `n` when `a` and `b` agree up to `n` and
`b (n + 1) < a (n + 1)`. -/
theorem lt_of_mem_digitCylinder_of_even {a b : ℕ → ℕ} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n + 1 → 1 ≤ a k) (hb : ∀ k, 1 ≤ k → k ≤ n + 1 → 1 ≤ b k)
    (hpre : ∀ k, 1 ≤ k → k ≤ n → a k = b k) (he : Even n) (hlt : b (n + 1) < a (n + 1))
    {x y : ℝ} (hx : x ∈ digitCylinder a (n + 1)) (hy : y ∈ digitCylinder b (n + 1)) : x < y :=
  lt_of_mem_cylinder_of_even ha hb hpre he hlt
    (digitCylinder_subset_cylinder ha hx) (digitCylinder_subset_cylinder hb hy)

end ContinuedFractionPreliminaries

end Papers.arxiv_2208_09091
