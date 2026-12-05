module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugnė Čižikovienė and Viktor Skorniakov,
   "On the Optimal Pairwise Group Testing Algorithm", arXiv:2207.10331,
   https://arxiv.org/abs/2207.10331, DOI: https://doi.org/10.1214/24-BJPS603. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2207_10331.PairwiseTesting

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Moment Generating Function, Mean, and Variance of the Pairwise Testing Algorithm Cost

This module formalizes the exact moment-generating function and exact first and second cumulants of
the random test count `Papers.arxiv_2207_10331.ptaCost X n` of the Pairwise Testing Algorithm
(PTA) in Ugnė Čižikovienė and Viktor Skorniakov, *On the Optimal Pairwise Group Testing Algorithm*
(`arXiv:2207.10331v1`), on canonical Mathlib/`TauCeti` carriers (`ProbabilityTheory.mgf`,
`ProbabilityTheory.variance`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasLaw`):

1. **Characteristic roots and Lucas-type sequence**: `Papers.arxiv_2207_10331.ptaDiscriminant`,
   `Papers.arxiv_2207_10331.ptaAlpha0`, `Papers.arxiv_2207_10331.ptaAlpha1`,
   `Papers.arxiv_2207_10331.ptaAlpha`, and `Papers.arxiv_2207_10331.ptaKappa`, together with
   strict positivity of the discriminant and root gap on `0 ≤ p ≤ 1` (guarding division in
   `ptaKappa`), strict root-dominance `|ptaAlpha1 p l| < ptaAlpha0 p l` on `0 < p < 1`,
   evaluations at `l = 0`, Vieta relations, and the homogeneous two-step recurrence
   `Papers.arxiv_2207_10331.ptaKappa_succ_succ`.
2. **Exact moment generating function**: unconditional expectation-level two-step recurrence for
   transformed costs `f (ptaCost X (m + 2) ω)` without ambient measurability assumptions on `X i`,
   the two-step MGF recurrence `Papers.arxiv_2207_10331.mgf_ptaCost_succ_succ`, base cases
   `n = 0, 1, 2`, and the closed-form MGF formula `Papers.arxiv_2207_10331.mgf_ptaCost_eq` for
   all `n ≥ 3` and `0 ≤ p ≤ 1`.
3. **Exact mean and variance**: closed-form expectation
   `Papers.arxiv_2207_10331.integral_ptaCost_eq` and closed-form variance
   `Papers.arxiv_2207_10331.variance_ptaCost_eq` valid for all `n : ℕ` and `0 ≤ p ≤ 1`.

## Main declarations

- `Papers.arxiv_2207_10331.ptaDiscriminant`, `Papers.arxiv_2207_10331.ptaAlpha0`,
  `Papers.arxiv_2207_10331.ptaAlpha1`, `Papers.arxiv_2207_10331.ptaAlpha`,
  `Papers.arxiv_2207_10331.ptaKappa`
- `Papers.arxiv_2207_10331.ptaDiscriminant_pos`,
  `Papers.arxiv_2207_10331.ptaAlpha0_sub_ptaAlpha1_eq`,
  `Papers.arxiv_2207_10331.ptaAlpha0_sub_ptaAlpha1_pos`,
  `Papers.arxiv_2207_10331.ptaAlpha0_pos`, `Papers.arxiv_2207_10331.ptaAlpha1_neg`,
  `Papers.arxiv_2207_10331.abs_ptaAlpha1_lt_ptaAlpha0`,
  `Papers.arxiv_2207_10331.ptaDiscriminant_zero`, `Papers.arxiv_2207_10331.ptaAlpha0_zero`,
  `Papers.arxiv_2207_10331.ptaAlpha1_zero`,
  `Papers.arxiv_2207_10331.ptaAlpha0_add_ptaAlpha1`,
  `Papers.arxiv_2207_10331.ptaAlpha0_mul_ptaAlpha1`, `Papers.arxiv_2207_10331.ptaKappa_zero`,
  `Papers.arxiv_2207_10331.ptaKappa_one`, `Papers.arxiv_2207_10331.ptaKappa_two`,
  `Papers.arxiv_2207_10331.ptaKappa_succ_succ`, `Papers.arxiv_2207_10331.ptaKappa_zero_right`
- `Papers.arxiv_2207_10331.mgf_ptaCost_zero`, `Papers.arxiv_2207_10331.mgf_ptaCost_one`,
  `Papers.arxiv_2207_10331.mgf_ptaCost_two`, `Papers.arxiv_2207_10331.mgf_ptaCost_succ_succ`,
  `Papers.arxiv_2207_10331.mgf_ptaCost_eq`
- `Papers.arxiv_2207_10331.integral_ptaCost_eq`, `Papers.arxiv_2207_10331.variance_ptaCost_eq`

## Source correspondence (`main.tex`)

- Equations `\eqref{e:alpha_i}` and `\eqref{e:kappa_n}` (`main.tex:232--235, 443--446`):
  `Papers.arxiv_2207_10331.ptaDiscriminant`, `Papers.arxiv_2207_10331.ptaAlpha0`,
  `Papers.arxiv_2207_10331.ptaAlpha1`, `Papers.arxiv_2207_10331.ptaAlpha`,
  `Papers.arxiv_2207_10331.ptaKappa`, `Papers.arxiv_2207_10331.ptaDiscriminant_pos`,
  `Papers.arxiv_2207_10331.ptaAlpha0_sub_ptaAlpha1_pos`,
  `Papers.arxiv_2207_10331.abs_ptaAlpha1_lt_ptaAlpha0`,
  `Papers.arxiv_2207_10331.ptaKappa_succ_succ`.
- Proposition 2.2 (`\label{p:Tn_mgf}`, `\eqref{e:Tn_mgf}`, `main.tex:230--244, 358--472`):
  `Papers.arxiv_2207_10331.mgf_ptaCost_succ_succ`, `Papers.arxiv_2207_10331.mgf_ptaCost_eq`.
- Corollary 2.1 (`\label{c:moments}`, `\eqref{e:Var_T_n}`, `main.tex:246--253, 474--512`):
  `Papers.arxiv_2207_10331.integral_ptaCost_eq`, `Papers.arxiv_2207_10331.variance_ptaCost_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_10331

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

/-! ### Characteristic Roots and Homogeneous Recurrence Sequence -/

section CharacteristicRoots

/-- Discriminant `p ^ 2 * exp (4 * l) + 4 * (1 - p) * exp l * ((1 - p) + p * exp l)` of the
second-order characteristic equation governing the moment generating function of the Pairwise
Testing Algorithm test count. -/
noncomputable def ptaDiscriminant (p l : ℝ) : ℝ :=
  p ^ 2 * Real.exp (4 * l) + 4 * (1 - p) * Real.exp l * ((1 - p) + p * Real.exp l)

lemma ptaDiscriminant_def (p l : ℝ) :
    ptaDiscriminant p l =
      p ^ 2 * Real.exp (4 * l) + 4 * (1 - p) * Real.exp l * ((1 - p) + p * Real.exp l) := rfl

/-- Dominant characteristic root `(p * exp (2 * l) + √(ptaDiscriminant p l)) / 2` of the Pairwise
Testing Algorithm moment generating function recurrence. -/
noncomputable def ptaAlpha0 (p l : ℝ) : ℝ :=
  (p * Real.exp (2 * l) + Real.sqrt (ptaDiscriminant p l)) / 2

lemma ptaAlpha0_def (p l : ℝ) :
    ptaAlpha0 p l = (p * Real.exp (2 * l) + Real.sqrt (ptaDiscriminant p l)) / 2 := rfl

/-- Subdominant characteristic root `(p * exp (2 * l) - √(ptaDiscriminant p l)) / 2` of the
Pairwise Testing Algorithm moment generating function recurrence. -/
noncomputable def ptaAlpha1 (p l : ℝ) : ℝ :=
  (p * Real.exp (2 * l) - Real.sqrt (ptaDiscriminant p l)) / 2

lemma ptaAlpha1_def (p l : ℝ) :
    ptaAlpha1 p l = (p * Real.exp (2 * l) - Real.sqrt (ptaDiscriminant p l)) / 2 := rfl

/-- Indexed characteristic root `(p * exp (2 * l) + (-1)^i * √(ptaDiscriminant p l)) / 2` for
`i : Fin 2`, coinciding with `ptaAlpha0` at `0` and `ptaAlpha1` at `1`. -/
noncomputable def ptaAlpha (p : ℝ) (i : Fin 2) (l : ℝ) : ℝ :=
  (p * Real.exp (2 * l) + (-1 : ℝ) ^ (i : ℕ) * Real.sqrt (ptaDiscriminant p l)) / 2

lemma ptaAlpha_def (p : ℝ) (i : Fin 2) (l : ℝ) :
    ptaAlpha p i l =
      (p * Real.exp (2 * l) + (-1 : ℝ) ^ (i : ℕ) * Real.sqrt (ptaDiscriminant p l)) / 2 := rfl

@[simp, grind =] lemma ptaAlpha_zero (p l : ℝ) : ptaAlpha p 0 l = ptaAlpha0 p l := by
  simp [ptaAlpha_def, ptaAlpha0_def]

@[simp, grind =] lemma ptaAlpha_one (p l : ℝ) : ptaAlpha p 1 l = ptaAlpha1 p l := by
  simp [ptaAlpha_def, ptaAlpha1_def, sub_eq_add_neg]

/-- Auxiliary Lucas-type sequence `(ptaAlpha0 p l ^ n - ptaAlpha1 p l ^ n) / (ptaAlpha0 p l -
ptaAlpha1 p l)` solving the homogeneous two-step recurrence for the Pairwise Testing Algorithm
moment generating function. -/
noncomputable def ptaKappa (p : ℝ) (n : ℕ) (l : ℝ) : ℝ :=
  (ptaAlpha0 p l ^ n - ptaAlpha1 p l ^ n) / (ptaAlpha0 p l - ptaAlpha1 p l)

lemma ptaKappa_def (p : ℝ) (n : ℕ) (l : ℝ) :
    ptaKappa p n l =
      (ptaAlpha0 p l ^ n - ptaAlpha1 p l ^ n) / (ptaAlpha0 p l - ptaAlpha1 p l) := rfl

/-- For every `p ∈ [0, 1]` and `l : ℝ`, the discriminant `ptaDiscriminant p l` is strictly
positive. -/
theorem ptaDiscriminant_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℝ) :
    0 < ptaDiscriminant p l := by
  rw [ptaDiscriminant_def]
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · have hexp : 0 < Real.exp l := Real.exp_pos l
    linarith
  · have h1 : 0 < p ^ 2 * Real.exp (4 * l) := mul_pos (sq_pos_of_pos hp_pos) (Real.exp_pos _)
    have h2 : 0 ≤ 4 * (1 - p) * Real.exp l * ((1 - p) + p * Real.exp l) := by positivity
    linarith

/-- The gap `ptaAlpha0 p l - ptaAlpha1 p l` equals `√(ptaDiscriminant p l)`. -/
theorem ptaAlpha0_sub_ptaAlpha1_eq (p l : ℝ) :
    ptaAlpha0 p l - ptaAlpha1 p l = Real.sqrt (ptaDiscriminant p l) := by
  rw [ptaAlpha0_def, ptaAlpha1_def]
  ring

/-- For every `p ∈ [0, 1]` and `l : ℝ`, `ptaAlpha0 p l - ptaAlpha1 p l` is strictly positive,
ensuring the denominator of `ptaKappa p n l` never vanishes. -/
theorem ptaAlpha0_sub_ptaAlpha1_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℝ) :
    0 < ptaAlpha0 p l - ptaAlpha1 p l := by
  rw [ptaAlpha0_sub_ptaAlpha1_eq]
  exact Real.sqrt_pos.mpr (ptaDiscriminant_pos hp0 hp1 l)

/-- For every `p ∈ [0, 1]` and `l : ℝ`, the dominant characteristic root `ptaAlpha0 p l` is
strictly positive. -/
theorem ptaAlpha0_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℝ) :
    0 < ptaAlpha0 p l := by
  rw [ptaAlpha0_def]
  have h1 : 0 ≤ p * Real.exp (2 * l) := mul_nonneg hp0 (Real.exp_pos _).le
  have h2 : 0 < Real.sqrt (ptaDiscriminant p l) :=
    Real.sqrt_pos.mpr (ptaDiscriminant_pos hp0 hp1 l)
  linarith

/-- Sum of the characteristic roots `ptaAlpha0 p l + ptaAlpha1 p l = p * exp (2 * l)`. -/
theorem ptaAlpha0_add_ptaAlpha1 (p l : ℝ) :
    ptaAlpha0 p l + ptaAlpha1 p l = p * Real.exp (2 * l) := by
  rw [ptaAlpha0_def, ptaAlpha1_def]
  ring

/-- Product of the characteristic roots `ptaAlpha0 p l * ptaAlpha1 p l` for `p ∈ [0, 1]`. -/
theorem ptaAlpha0_mul_ptaAlpha1 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℝ) :
    ptaAlpha0 p l * ptaAlpha1 p l =
      -(1 - p) * Real.exp l * ((1 - p) + p * Real.exp l) := by
  rw [ptaAlpha0_def, ptaAlpha1_def]
  have hsq : Real.sqrt (ptaDiscriminant p l) ^ 2 = ptaDiscriminant p l :=
    Real.sq_sqrt (ptaDiscriminant_pos hp0 hp1 l).le
  have hexp4 : Real.exp (4 * l) = Real.exp (2 * l) ^ 2 := by
    rw [show 4 * l = 2 * l + 2 * l by ring, Real.exp_add, sq]
  calc
    (p * Real.exp (2 * l) + Real.sqrt (ptaDiscriminant p l)) / 2 *
        ((p * Real.exp (2 * l) - Real.sqrt (ptaDiscriminant p l)) / 2) =
      (p ^ 2 * Real.exp (2 * l) ^ 2 - Real.sqrt (ptaDiscriminant p l) ^ 2) / 4 := by ring
    _ = -(1 - p) * Real.exp l * ((1 - p) + p * Real.exp l) := by
      rw [hsq, ptaDiscriminant_def, hexp4]
      ring

/-- For `p ∈ (0, 1)` and `l : ℝ`, the subdominant root `ptaAlpha1 p l` is strictly negative. -/
theorem ptaAlpha1_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (l : ℝ) :
    ptaAlpha1 p l < 0 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hprod : ptaAlpha0 p l * ptaAlpha1 p l < 0 := by
    rw [ptaAlpha0_mul_ptaAlpha1 hp0.le hp1.le l]
    have hpos : 0 < (1 - p) * Real.exp l * ((1 - p) + p * Real.exp l) := by positivity
    linarith
  exact neg_of_mul_neg_right hprod (ptaAlpha0_pos hp0.le hp1.le l).le

/-- For `p ∈ (0, 1)` and `l : ℝ`, `ptaAlpha0 p l` strictly dominates `|ptaAlpha1 p l|`. -/
theorem abs_ptaAlpha1_lt_ptaAlpha0 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (l : ℝ) :
    |ptaAlpha1 p l| < ptaAlpha0 p l := by
  rw [abs_of_neg (ptaAlpha1_neg hp0 hp1 l)]
  have hsum : 0 < ptaAlpha0 p l + ptaAlpha1 p l := by
    rw [ptaAlpha0_add_ptaAlpha1]
    exact mul_pos hp0 (Real.exp_pos _)
  linarith

/-- At `l = 0`, `ptaDiscriminant p 0` simplifies to `(1 + (1 - p)) ^ 2`. -/
@[simp, grind =] theorem ptaDiscriminant_zero (p : ℝ) :
    ptaDiscriminant p 0 = (1 + (1 - p)) ^ 2 := by
  rw [ptaDiscriminant_def, mul_zero, Real.exp_zero]
  ring

/-- At `l = 0`, the dominant root `ptaAlpha0 p 0` equals `1` whenever `p ≤ 1`. -/
theorem ptaAlpha0_zero {p : ℝ} (hp1 : p ≤ 1) : ptaAlpha0 p 0 = 1 := by
  have hnonneg : 0 ≤ 1 + (1 - p) := by linarith
  rw [ptaAlpha0_def, mul_zero, Real.exp_zero, ptaDiscriminant_zero, Real.sqrt_sq hnonneg]
  ring

/-- At `l = 0`, the subdominant root `ptaAlpha1 p 0` equals `-(1 - p)` whenever `p ≤ 1`. -/
theorem ptaAlpha1_zero {p : ℝ} (hp1 : p ≤ 1) : ptaAlpha1 p 0 = -(1 - p) := by
  have hnonneg : 0 ≤ 1 + (1 - p) := by linarith
  rw [ptaAlpha1_def, mul_zero, Real.exp_zero, ptaDiscriminant_zero, Real.sqrt_sq hnonneg]
  ring

@[simp, grind =] lemma ptaKappa_zero (p l : ℝ) : ptaKappa p 0 l = 0 := by
  simp [ptaKappa_def]

/-- Initial value `ptaKappa p 1 l = 1` for `p ∈ [0, 1]`. -/
theorem ptaKappa_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℝ) :
    ptaKappa p 1 l = 1 := by
  rw [ptaKappa_def, pow_one, pow_one, div_self (ptaAlpha0_sub_ptaAlpha1_pos hp0 hp1 l).ne']

/-- Homogeneous second-order linear recurrence satisfied by `ptaKappa p · l` for `p ∈ [0, 1]`. -/
theorem ptaKappa_succ_succ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (l : ℝ) :
    ptaKappa p (n + 2) l =
      p * Real.exp (2 * l) * ptaKappa p (n + 1) l +
        (1 - p) * Real.exp l * ((1 - p) + p * Real.exp l) * ptaKappa p n l := by
  have hne : ptaAlpha0 p l - ptaAlpha1 p l ≠ 0 :=
    (ptaAlpha0_sub_ptaAlpha1_pos hp0 hp1 l).ne'
  have hmul :
      (1 - p) * Real.exp l * ((1 - p) + p * Real.exp l) =
        -(ptaAlpha0 p l * ptaAlpha1 p l) := by
    rw [ptaAlpha0_mul_ptaAlpha1 hp0 hp1 l]
    ring
  rw [ptaKappa_def, ptaKappa_def, ptaKappa_def, ← ptaAlpha0_add_ptaAlpha1, hmul]
  field_simp [hne]
  ring

/-- Value `ptaKappa p 2 l = p * exp (2 * l)` for `p ∈ [0, 1]`. -/
theorem ptaKappa_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℝ) :
    ptaKappa p 2 l = p * Real.exp (2 * l) := by
  rw [ptaKappa_succ_succ hp0 hp1 0 l, ptaKappa_one hp0 hp1 l, ptaKappa_zero]
  ring

/-- Evaluation of `ptaKappa p n 0` at `l = 0` for `p ≤ 1`. -/
theorem ptaKappa_zero_right {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) :
    ptaKappa p n 0 = (1 - (-(1 - p)) ^ n) / (1 + (1 - p)) := by
  rw [ptaKappa_def, ptaAlpha0_zero hp1, ptaAlpha1_zero hp1, one_pow, sub_neg_eq_add]

end CharacteristicRoots

/-! ### Unconditional Expectation Recurrence via Disjoint Block Sigma-Algebras -/

section ExpectationRecurrence

private lemma iIndepFun_Icc_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P) :
    iIndepFun (fun i : ↥(Finset.Icc 1 m) ↦ X i.1) P := by
  let g : ↥(Finset.Icc 1 m) → ↥(Finset.Icc 1 n) :=
    fun i ↦ ⟨i.1, Finset.Icc_subset_Icc_right hmn i.2⟩
  have hg : Function.Injective g := fun _ _ h ↦
    Subtype.ext (by simpa [g] using congrArg Subtype.val h)
  exact hX_indep.precomp hg

private lemma hasLaw_Icc_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {q : unitInterval} {m n : ℕ} (hmn : m ≤ n)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, q) P) :
    ∀ i ∈ Finset.Icc 1 m, HasLaw (X i) Ber((1 : ℝ), 0, q) P :=
  fun i hi ↦ hX_law i (Finset.Icc_subset_Icc_right hmn hi)

private noncomputable def btaMeasurableMk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {q : unitInterval} (n : ℕ) (X : ℕ → Ω → ℝ)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, q) P)
    (i : ℕ) : Ω → ℝ :=
  if hi : i ∈ Finset.Icc 1 n then (hX_law i hi).aemeasurable.mk (X i) else fun _ ↦ 0

private lemma btaMeasurableMk_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : unitInterval} {n : ℕ} {X : ℕ → Ω → ℝ}
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, q) P) (i : ℕ) :
    Measurable (btaMeasurableMk P n X hX_law i) := by
  dsimp only [btaMeasurableMk]
  by_cases hi : i ∈ Finset.Icc 1 n
  · simp only [hi, ↓reduceDIte]
    exact (hX_law i hi).aemeasurable.measurable_mk
  · simp only [hi, ↓reduceDIte]
    exact measurable_const

private lemma btaMeasurableMk_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : unitInterval} {n : ℕ} {X : ℕ → Ω → ℝ}
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, q) P)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 n) :
    btaMeasurableMk P n X hX_law i =ᵐ[P] X i := by
  dsimp only [btaMeasurableMk]
  simp only [hi, ↓reduceDIte]
  exact (hX_law i hi).aemeasurable.ae_eq_mk.symm

private lemma ptaCost_btaMeasurableMk_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : unitInterval} {n : ℕ} {X : ℕ → Ω → ℝ}
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, q) P)
    {k : ℕ} (hk : k ≤ n) :
    ptaCost X k =ᵐ[P] ptaCost (btaMeasurableMk P n X hX_law) k := by
  have hall :
      ∀ᵐ ω ∂P, ∀ i ∈ Finset.Icc 1 k,
        X i ω = btaMeasurableMk P n X hX_law i ω := by
    rw [Finset.eventually_all]
    intro i hi
    exact (btaMeasurableMk_ae_eq hX_law (Finset.Icc_subset_Icc_right hk hi)).symm
  filter_upwards [hall] with ω hω
  rw [ptaCost_def, ptaCost_def, ptaNatCost_eq_of_eqOn _ _ k ω hω]

private lemma indepFun_blockSigma_of_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {n : ℕ}
    (hY_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ Y i.1) P)
    (hY_meas : ∀ i, Measurable (Y i))
    {S T : Set ℕ} (hdisj : Disjoint S T) (hsub : S ∪ T ⊆ ↑(Finset.Icc 1 n))
    {U V : Ω → ℝ} (hU : Measurable[blockSigma Y S] U) (hV : Measurable[blockSigma Y T] V) :
    IndepFun U V P := by
  let g : ↥(S ∪ T) → ↥(Finset.Icc 1 n) := fun i ↦ ⟨i.1, Finset.mem_coe.mp (hsub i.2)⟩
  have hg : Function.Injective g := fun _ _ h ↦
    Subtype.ext (by simpa [g] using congrArg Subtype.val h)
  have hind : iIndepFun (fun i : ↥(S ∪ T) ↦ Y i.1) P := hY_indep.precomp hg
  exact indepFun_of_measurable_blockSigma hind (fun i _ ↦ hY_meas i) hdisj hU hV

private lemma integrable_comp_ptaCost_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {Y : ℕ → Ω → ℝ} (hY_meas : ∀ i, Measurable (Y i))
    {f : ℝ → ℝ} (hf : Measurable f) (c : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ f (c + ptaCost Y k ω)) P := by
  refine Integrable.of_bound
    (hf.comp (measurable_const.add (measurable_ptaCost fun i _ ↦ hY_meas i))).aestronglyMeasurable
    (∑ j ∈ Finset.range (2 * k + 1), |f (c + (j : ℝ))|)
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, ptaCost_def]
  exact Finset.single_le_sum (f := fun j : ℕ ↦ |f (c + (j : ℝ))|)
    (fun j _ ↦ abs_nonneg (f (c + (j : ℝ))))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (ptaNatCost_le_two_mul Y k ω)))

private lemma comp_ptaCost_succ_succ_of_mem_zero_one {Ω : Type*} (f : ℝ → ℝ) (Y : ℕ → Ω → ℝ)
    (m : ℕ) (ω : Ω)
    (h1 : Y (m + 1) ω = 0 ∨ Y (m + 1) ω = 1) (h2 : Y (m + 2) ω = 0 ∨ Y (m + 2) ω = 1) :
    f (ptaCost Y (m + 2) ω) =
      Y (m + 2) ω * f (2 + ptaCost Y (m + 1) ω) +
        (1 - Y (m + 2) ω) * Y (m + 1) ω * f (2 + ptaCost Y m ω) +
        (1 - Y (m + 2) ω) * (1 - Y (m + 1) ω) * f (1 + ptaCost Y m ω) := by
  rw [ptaCost_succ_succ_of_mem_zero_one Y m ω h1 h2]
  rcases h2 with h20 | h21 <;> rcases h1 with h10 | h11
  · simp [h10, h20, add_comm]
  · simp only [h11, h20]
    rw [show (1 - (0 : ℝ)) * (1 + 1) + 2 * 0 + ptaCost Y (m + 1) ω * 0 +
          ptaCost Y m ω * (1 - 0) = 2 + ptaCost Y m ω by ring]
    ring
  · simp only [h10, h21]
    rw [show (1 - (1 : ℝ)) * (1 + 0) + 2 * 1 + ptaCost Y (m + 1) ω * 1 +
          ptaCost Y m ω * (1 - 1) = 2 + ptaCost Y (m + 1) ω by ring]
    ring
  · simp only [h11, h21]
    rw [show (1 - (1 : ℝ)) * (1 + 1) + 2 * 1 + ptaCost Y (m + 1) ω * 1 +
          ptaCost Y m ω * (1 - 1) = 2 + ptaCost Y (m + 1) ω by ring]
    ring

private lemma integral_bernoulli_ind_terms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {Y1 Y2 : Ω → ℝ}
    (hY1_meas : Measurable Y1) (hY2_meas : Measurable Y2)
    (hY1_law : HasLaw Y1 Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    (hY2_law : HasLaw Y2 Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    (hind : IndepFun Y2 Y1 P) :
    Integrable Y2 P ∧
      Integrable (fun ω ↦ (1 - Y2 ω) * Y1 ω) P ∧
      Integrable (fun ω ↦ (1 - Y2 ω) * (1 - Y1 ω)) P ∧
      ∫ ω, Y2 ω ∂P = p ∧
      ∫ ω, (1 - Y2 ω) * Y1 ω ∂P = (1 - p) * p ∧
      ∫ ω, (1 - Y2 ω) * (1 - Y1 ω) ∂P = (1 - p) ^ 2 := by
  have hY1_int : Integrable Y1 P :=
    Integrable.of_bound hY1_meas.aestronglyMeasurable 1 <| by
      filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli hY1_law] with ω hω
      rcases hω with h0 | h1
      · simp [h0]
      · simp [h1]
  have hY2_int : Integrable Y2 P :=
    Integrable.of_bound hY2_meas.aestronglyMeasurable 1 <| by
      filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli hY2_law] with ω hω
      rcases hω with h0 | h1
      · simp [h0]
      · simp [h1]
  have h1Y1_int : Integrable (fun ω ↦ 1 - Y1 ω) P := (integrable_const 1).sub hY1_int
  have h1Y2_int : Integrable (fun ω ↦ 1 - Y2 ω) P := (integrable_const 1).sub hY2_int
  have hind_10 : IndepFun (fun ω ↦ 1 - Y2 ω) Y1 P :=
    hind.comp (measurable_const.sub measurable_id) measurable_id
  have hind_00 : IndepFun (fun ω ↦ 1 - Y2 ω) (fun ω ↦ 1 - Y1 ω) P :=
    hind.comp (measurable_const.sub measurable_id) (measurable_const.sub measurable_id)
  have hE1 : ∫ ω, Y1 ω ∂P = p := integral_of_hasLaw_bernoulliMeasure hY1_law
  have hE2 : ∫ ω, Y2 ω ∂P = p := integral_of_hasLaw_bernoulliMeasure hY2_law
  have hE1c : ∫ ω, (1 - Y1 ω) ∂P = 1 - p := by
    rw [integral_sub (integrable_const 1) hY1_int, integral_const, hE1]; simp
  have hE2c : ∫ ω, (1 - Y2 ω) ∂P = 1 - p := by
    rw [integral_sub (integrable_const 1) hY2_int, integral_const, hE2]; simp
  refine ⟨hY2_int, hind_10.integrable_mul h1Y2_int hY1_int,
    hind_00.integrable_mul h1Y2_int h1Y1_int, hE2, ?_, ?_⟩
  · rw [hind_10.integral_fun_mul_eq_mul_integral h1Y2_int.1 hY1_int.1, hE2c, hE1]
  · rw [hind_00.integral_fun_mul_eq_mul_integral h1Y2_int.1 h1Y1_int.1, hE2c, hE1c, sq]

private lemma integral_comp_ptaCost_succ_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 (m + 2)) ↦ X i.1) P)
    (hX_law : ∀ i ∈ Finset.Icc 1 (m + 2), HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (ptaCost X (m + 2) ω) ∂P =
      p * ∫ ω, f (2 + ptaCost X (m + 1) ω) ∂P +
        (1 - p) * p * ∫ ω, f (2 + ptaCost X m ω) ∂P +
        (1 - p) ^ 2 * ∫ ω, f (1 + ptaCost X m ω) ∂P := by
  let Y := btaMeasurableMk P (m + 2) X hX_law
  have hY_meas : ∀ i, Measurable (Y i) := btaMeasurableMk_measurable hX_law
  have hY_indep : iIndepFun (fun i : ↥(Finset.Icc 1 (m + 2)) ↦ Y i.1) P :=
    hX_indep.congr fun i ↦ (btaMeasurableMk_ae_eq hX_law i.2).symm
  have hY_law : ∀ i ∈ Finset.Icc 1 (m + 2), HasLaw (Y i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P :=
    fun i hi ↦ (hX_law i hi).congr (btaMeasurableMk_ae_eq hX_law hi)
  have hm1_mem : m + 1 ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hm2_mem : m + 2 ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hind21 : IndepFun (Y (m + 2)) (Y (m + 1)) P :=
    indepFun_blockSigma_of_subset hY_indep hY_meas
      (S := {m + 2}) (T := {m + 1}) (by simp)
      (fun x hx ↦ by
        rcases hx with hx2 | hx1
        · rw [Set.mem_singleton_iff.mp hx2]; exact Finset.mem_coe.mpr hm2_mem
        · rw [Set.mem_singleton_iff.mp hx1]; exact Finset.mem_coe.mpr hm1_mem)
      (measurable_blockSigma_of_mem (Set.mem_singleton _))
      (measurable_blockSigma_of_mem (Set.mem_singleton _))
  obtain ⟨hY2_int, h10_int, h00_int, hE2, hE10, hE00⟩ :=
    integral_bernoulli_ind_terms hp0 hp1 (hY_meas (m + 1)) (hY_meas (m + 2))
      (hY_law (m + 1) hm1_mem) (hY_law (m + 2) hm2_mem) hind21
  have hindA : IndepFun (Y (m + 2)) (fun ω ↦ f (2 + ptaCost Y (m + 1) ω)) P :=
    indepFun_blockSigma_of_subset hY_indep hY_meas
      (S := {m + 2}) (T := ↑(Finset.Icc 1 (m + 1)))
      (Set.disjoint_singleton_left.mpr fun h ↦ by
        have := Finset.mem_Icc.mp (Finset.mem_coe.mp h); omega)
      (fun x hx ↦ by
        rcases hx with hx | hx
        · rw [Set.mem_singleton_iff.mp hx]; exact Finset.mem_coe.mpr hm2_mem
        · exact Finset.mem_coe.mpr (Finset.Icc_subset_Icc_right (by omega) (Finset.mem_coe.mp hx)))
      (measurable_blockSigma_of_mem (Set.mem_singleton _))
      ((hf.comp (measurable_const.add measurable_id)).comp
        (measurable_ptaCost_blockSigma Y (m + 1)))
  have hdisjB : Disjoint ({m + 1, m + 2} : Set ℕ) ↑(Finset.Icc 1 m) :=
    Set.disjoint_left.mpr fun x hx12 hxm ↦ by
      have hm := Finset.mem_Icc.mp (Finset.mem_coe.mp hxm)
      rcases hx12 with rfl | hx2
      · omega
      · rw [Set.mem_singleton_iff] at hx2; omega
  have hsubB : ({m + 1, m + 2} : Set ℕ) ∪ ↑(Finset.Icc 1 m) ⊆ ↑(Finset.Icc 1 (m + 2)) :=
    fun x hx ↦ by
      rcases hx with (rfl | hx2) | hxm
      · exact Finset.mem_coe.mpr hm1_mem
      · rw [Set.mem_singleton_iff.mp hx2]; exact Finset.mem_coe.mpr hm2_mem
      · exact Finset.mem_coe.mpr (Finset.Icc_subset_Icc_right (by omega) (Finset.mem_coe.mp hxm))
  have hm1_blk : Measurable[blockSigma Y {m + 1, m + 2}] (Y (m + 1)) :=
    measurable_blockSigma_of_mem (Set.mem_insert _ _)
  have hm2_blk : Measurable[blockSigma Y {m + 1, m + 2}] (Y (m + 2)) :=
    measurable_blockSigma_of_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hindB1 : IndepFun (fun ω ↦ (1 - Y (m + 2) ω) * Y (m + 1) ω)
      (fun ω ↦ f (2 + ptaCost Y m ω)) P :=
    indepFun_blockSigma_of_subset hY_indep hY_meas hdisjB hsubB
      ((measurable_const.sub hm2_blk).mul hm1_blk)
      ((hf.comp (measurable_const.add measurable_id)).comp (measurable_ptaCost_blockSigma Y m))
  have hindB0 : IndepFun (fun ω ↦ (1 - Y (m + 2) ω) * (1 - Y (m + 1) ω))
      (fun ω ↦ f (1 + ptaCost Y m ω)) P :=
    indepFun_blockSigma_of_subset hY_indep hY_meas hdisjB hsubB
      ((measurable_const.sub hm2_blk).mul (measurable_const.sub hm1_blk))
      ((hf.comp (measurable_const.add measurable_id)).comp (measurable_ptaCost_blockSigma Y m))
  have hf1_int := integrable_comp_ptaCost_of_measurable P hY_meas hf 2 (m + 1)
  have hf02_int := integrable_comp_ptaCost_of_measurable P hY_meas hf 2 m
  have hf01_int := integrable_comp_ptaCost_of_measurable P hY_meas hf 1 m
  have hdecomp_ae :
      (fun ω ↦ f (ptaCost Y (m + 2) ω)) =ᵐ[P]
        fun ω ↦ Y (m + 2) ω * f (2 + ptaCost Y (m + 1) ω) +
          (1 - Y (m + 2) ω) * Y (m + 1) ω * f (2 + ptaCost Y m ω) +
          (1 - Y (m + 2) ω) * (1 - Y (m + 1) ω) * f (1 + ptaCost Y m ω) := by
    filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli (hY_law (m + 1) hm1_mem),
      ae_zero_or_one_of_hasLaw_bernoulli (hY_law (m + 2) hm2_mem)] with ω h1 h2
    exact comp_ptaCost_succ_succ_of_mem_zero_one f Y m ω h1 h2
  have hterm1_int : Integrable (fun ω ↦ Y (m + 2) ω * f (2 + ptaCost Y (m + 1) ω)) P :=
    hindA.integrable_mul hY2_int hf1_int
  have hterm2_int :
      Integrable (fun ω ↦ (1 - Y (m + 2) ω) * Y (m + 1) ω * f (2 + ptaCost Y m ω)) P :=
    hindB1.integrable_mul h10_int hf02_int
  have hterm3_int :
      Integrable (fun ω ↦ (1 - Y (m + 2) ω) * (1 - Y (m + 1) ω) * f (1 + ptaCost Y m ω)) P :=
    hindB0.integrable_mul h00_int hf01_int
  have hterm12_int :
      Integrable (fun ω ↦ Y (m + 2) ω * f (2 + ptaCost Y (m + 1) ω) +
        (1 - Y (m + 2) ω) * Y (m + 1) ω * f (2 + ptaCost Y m ω)) P :=
    hterm1_int.add hterm2_int
  have hXY : ∀ (c : ℝ) (k : ℕ) (_ : k ≤ m + 2),
      ∫ ω, f (c + ptaCost X k ω) ∂P = ∫ ω, f (c + ptaCost Y k ω) ∂P := fun c k hk ↦
    integral_congr_ae <| (ptaCost_btaMeasurableMk_ae hX_law hk).mono fun _ h ↦
      congrArg (fun t ↦ f (c + t)) h
  have hXY_2 : ∫ ω, f (ptaCost X (m + 2) ω) ∂P = ∫ ω, f (ptaCost Y (m + 2) ω) ∂P :=
    integral_congr_ae <| (ptaCost_btaMeasurableMk_ae hX_law le_rfl).mono fun _ h ↦
      congrArg f h
  rw [hXY_2, hXY 2 (m + 1) (by omega), hXY 2 m (by omega), hXY 1 m (by omega),
    integral_congr_ae hdecomp_ae,
    integral_add hterm12_int hterm3_int,
    integral_add hterm1_int hterm2_int,
    hindA.integral_fun_mul_eq_mul_integral hY2_int.1 hf1_int.1,
    hindB1.integral_fun_mul_eq_mul_integral h10_int.1 hf02_int.1,
    hindB0.integral_fun_mul_eq_mul_integral h00_int.1 hf01_int.1,
    hE2, hE10, hE00]

end ExpectationRecurrence

/-! ### Moment Generating Function of `ptaCost` -/

section MomentGeneratingFunction

/-- Moment generating function of `ptaCost X 0` on any probability space is identically `1`. -/
@[simp, grind =] theorem mgf_ptaCost_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (l : ℝ) :
    mgf (ptaCost X 0) P l = 1 := by
  rw [show ptaCost X 0 = fun _ ↦ (0 : ℝ) from funext (ptaCost_zero X), mgf_const]
  simp

/-- Moment generating function of `ptaCost X 1` on any probability space equals `exp l`. -/
@[simp, grind =] theorem mgf_ptaCost_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (l : ℝ) :
    mgf (ptaCost X 1) P l = Real.exp l := by
  rw [show ptaCost X 1 = fun _ ↦ (1 : ℝ) from funext (ptaCost_one X), mgf_const, mul_one]

/-- Unconditional two-step recurrence for the moment generating function of `ptaCost` under
independent `Ber((1 : ℝ), 0, p)` item indicators on `{1, ..., m + 2}`. -/
theorem mgf_ptaCost_succ_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 (m + 2)) ↦ X i.1) P)
    (hX_law : ∀ i ∈ Finset.Icc 1 (m + 2), HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    (l : ℝ) :
    mgf (ptaCost X (m + 2)) P l =
      p * Real.exp (2 * l) * mgf (ptaCost X (m + 1)) P l +
        (1 - p) * Real.exp l * ((1 - p) + p * Real.exp l) * mgf (ptaCost X m) P l := by
  have hrec := integral_comp_ptaCost_succ_succ hp0 hp1 m hX_indep hX_law
    (f := fun t ↦ Real.exp (l * t)) (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hshift : ∀ (c : ℝ) (k : ℕ),
      (∫ ω, Real.exp (l * (c + ptaCost X k ω)) ∂P) =
        Real.exp (c * l) * mgf (ptaCost X k) P l := fun c k ↦ by
    simp_rw [mul_add, Real.exp_add, mul_comm l c, integral_const_mul]
    rfl
  rw [mgf, hrec, hshift 2 (m + 1), hshift 2 m, hshift 1 m, one_mul,
    show 2 * l = l + l by ring, Real.exp_add]
  ring

/-- Moment generating function of `ptaCost X 2` under independent `Ber((1 : ℝ), 0, p)` item
indicators on `{1, 2}`. -/
theorem mgf_ptaCost_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 2) ↦ X i.1) P)
    (hX_law : ∀ i ∈ Finset.Icc 1 2, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) (l : ℝ) :
    mgf (ptaCost X 2) P l =
      p * Real.exp (3 * l) + p * (1 - p) * Real.exp (2 * l) + (1 - p) ^ 2 * Real.exp l := by
  rw [mgf_ptaCost_succ_succ hp0 hp1 0 hX_indep hX_law l, mgf_ptaCost_one, mgf_ptaCost_zero]
  simp_rw [show 3 * l = l + l + l by ring, show 2 * l = l + l by ring, Real.exp_add]
  ring

private lemma mgf_ptaCost_add_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (k : ℕ) {X : ℕ → Ω → ℝ},
      iIndepFun (fun i : ↥(Finset.Icc 1 (k + 3)) ↦ X i.1) P →
      (∀ i ∈ Finset.Icc 1 (k + 3), HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) →
      ∀ l : ℝ,
        mgf (ptaCost X (k + 3)) P l =
          Real.exp (2 * l) *
            (((1 - (1 - p)) ^ 2 * Real.exp (3 * l) +
                (1 - p) * (1 - (1 - p)) ^ 2 * Real.exp (2 * l) +
                (1 - p) * (1 - (1 - p) ^ 2) * Real.exp l + (1 - p) ^ 2) *
              ptaKappa p (k + 1) l +
            (1 - p) *
              ((1 - (1 - p)) ^ 2 * Real.exp (3 * l) +
                (1 - p) * (1 - (1 - p)) * (2 - (1 - p)) * Real.exp (2 * l) +
                2 * (1 - p) ^ 2 * (1 - (1 - p)) * Real.exp l + (1 - p) ^ 3) *
              ptaKappa p k l)
  | 0, X, hX_indep, hX_law, l => by
      have h2 := mgf_ptaCost_two hp0 hp1
        (iIndepFun_Icc_mono (by omega) hX_indep) (hasLaw_Icc_mono (by omega) hX_law) l
      rw [mgf_ptaCost_succ_succ hp0 hp1 1 hX_indep hX_law l, h2, mgf_ptaCost_one,
        ptaKappa_one hp0 hp1 l, ptaKappa_zero]
      simp_rw [show 3 * l = l + l + l by ring, show 2 * l = l + l by ring, Real.exp_add]
      ring
  | 1, X, hX_indep, hX_law, l => by
      have h2 := mgf_ptaCost_two hp0 hp1
        (iIndepFun_Icc_mono (by omega) hX_indep) (hasLaw_Icc_mono (by omega) hX_law) l
      have h3 := mgf_ptaCost_add_three hp0 hp1 0
        (iIndepFun_Icc_mono (by omega) hX_indep) (hasLaw_Icc_mono (by omega) hX_law) l
      rw [show (1 : ℕ) + 3 = 2 + 2 from rfl,
        mgf_ptaCost_succ_succ hp0 hp1 2 hX_indep hX_law l, h3, h2,
        ptaKappa_one hp0 hp1 l, ptaKappa_zero, ptaKappa_two hp0 hp1 l]
      simp_rw [show 3 * l = l + l + l by ring, show 2 * l = l + l by ring, Real.exp_add]
      ring
  | k + 2, X, hX_indep, hX_law, l => by
      have ih0 := mgf_ptaCost_add_three hp0 hp1 k
        (iIndepFun_Icc_mono (by omega) hX_indep) (hasLaw_Icc_mono (by omega) hX_law) l
      have ih1 := mgf_ptaCost_add_three hp0 hp1 (k + 1)
        (iIndepFun_Icc_mono (by omega) hX_indep) (hasLaw_Icc_mono (by omega) hX_law) l
      rw [show k + 2 + 3 = (k + 3) + 2 by omega,
        mgf_ptaCost_succ_succ hp0 hp1 (k + 3) hX_indep hX_law l,
        show k + 3 + 1 = k + 1 + 3 by omega, ih1, ih0,
        show k + 2 + 1 = k + 1 + 2 by omega,
        ptaKappa_succ_succ hp0 hp1 (k + 1) l, ptaKappa_succ_succ hp0 hp1 k l]
      ring

/-- Exact closed-form moment generating function of the Pairwise Testing Algorithm test count
`ptaCost X n` for all `n ≥ 3` and `p ∈ [0, 1]` under mutually independent `Ber((1 : ℝ), 0, p)` item
indicators on `{1, ..., n}`. -/
theorem mgf_ptaCost_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    (l : ℝ) :
    mgf (ptaCost X n) P l =
      Real.exp (2 * l) *
        (((1 - (1 - p)) ^ 2 * Real.exp (3 * l) +
            (1 - p) * (1 - (1 - p)) ^ 2 * Real.exp (2 * l) +
            (1 - p) * (1 - (1 - p) ^ 2) * Real.exp l + (1 - p) ^ 2) *
          ptaKappa p (n - 2) l +
        (1 - p) *
          ((1 - (1 - p)) ^ 2 * Real.exp (3 * l) +
            (1 - p) * (1 - (1 - p)) * (2 - (1 - p)) * Real.exp (2 * l) +
            2 * (1 - p) ^ 2 * (1 - (1 - p)) * Real.exp l + (1 - p) ^ 3) *
          ptaKappa p (n - 3) l) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simpa [show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega] using
    mgf_ptaCost_add_three hp0 hp1 k hX_indep hX_law l

end MomentGeneratingFunction

/-! ### Exact Mean and Variance of `ptaCost` -/

section Moments

/-- Exact closed-form expectation of the Pairwise Testing Algorithm test count `ptaCost X n` for
all `n : ℕ` and `p ∈ [0, 1]` under mutually independent `Ber((1 : ℝ), 0, p)` item indicators on
`{1, ..., n}`. -/
theorem integral_ptaCost_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) :
    ∫ ω, ptaCost X n ω ∂P =
      (n : ℝ) * ((2 - (1 - p) ^ 2) / (1 + (1 - p))) +
        ((1 - p) ^ 2 + (1 - p) - 1) / (1 + (1 - p)) ^ 2 * (1 - (-(1 - p)) ^ n) := by
  rw [integral_ptaCost_eq_ptaExpectedCost hp0 hp1 hX_indep hX_law,
    ptaExpectedCost_eq_closedForm p (by linarith) n]

private noncomputable def ptaClosedMean (p : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * ((2 - (1 - p) ^ 2) / ((1 - p) + 1)) +
    ((1 - p) ^ 2 + (1 - p) - 1) / ((1 - p) + 1) ^ 2 * (1 - (-(1 - p)) ^ n)

private noncomputable def ptaClosedVar (p : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * ((1 - (1 - p)) / ((1 - p) + 1) ^ 3) *
      ((1 - p) * ((1 - p) ^ 3 + 3 * (1 - p) ^ 2 + 5 * (1 - p) + 4) +
        (-(1 - p)) ^ n * (2 * (1 - p) + 4) * ((1 - p) ^ 2 + (1 - p) - 1)) +
    ((1 - (-(1 - p)) ^ n) / ((1 - p) + 1) ^ 4) *
      ((1 - p) * (5 * (1 - p) ^ 2 + 3 * (1 - p) - 7) +
        (-(1 - p)) ^ n * ((1 - p) ^ 2 + (1 - p) - 1) ^ 2)

private lemma ptaClosedSecondMoment_zero (p : ℝ) :
    ptaClosedVar p 0 + ptaClosedMean p 0 ^ 2 = 0 := by
  simp [ptaClosedVar, ptaClosedMean]

private lemma ptaClosedSecondMoment_one {p : ℝ} (hp1 : p ≤ 1) :
    ptaClosedVar p 1 + ptaClosedMean p 1 ^ 2 = 1 := by
  have hq : (1 - p) + 1 ≠ 0 := by linarith
  simp only [ptaClosedVar, ptaClosedMean, Nat.cast_one, pow_one]
  field_simp [hq]
  ring

private lemma ptaClosedSecondMoment_succ_succ {p : ℝ} (hp1 : p ≤ 1) (m : ℕ) :
    ptaClosedVar p (m + 2) + ptaClosedMean p (m + 2) ^ 2 =
      p * (4 + 4 * ptaClosedMean p (m + 1) +
          (ptaClosedVar p (m + 1) + ptaClosedMean p (m + 1) ^ 2)) +
        (1 - p) * p * (4 + 4 * ptaClosedMean p m +
          (ptaClosedVar p m + ptaClosedMean p m ^ 2)) +
        (1 - p) ^ 2 * (1 + 2 * ptaClosedMean p m +
          (ptaClosedVar p m + ptaClosedMean p m ^ 2)) := by
  have hq : (1 - p) + 1 ≠ 0 := by linarith
  dsimp only [ptaClosedVar, ptaClosedMean]
  set r : ℝ := (-(1 - p)) ^ m
  have hr1 : (-(1 - p)) ^ (m + 1) = -(1 - p) * r := by rw [pow_succ, mul_comm]
  have hr2 : (-(1 - p)) ^ (m + 2) = (1 - p) ^ 2 * r := by rw [pow_add, sq]; ring
  rw [hr1, hr2]
  push_cast
  field_simp [hq]
  ring

private lemma integral_sq_ptaCost_succ_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 (m + 2)) ↦ X i.1) P)
    (hX_law : ∀ i ∈ Finset.Icc 1 (m + 2), HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) :
    ∫ ω, ptaCost X (m + 2) ω ^ 2 ∂P =
      p * (4 + 4 * (∫ ω, ptaCost X (m + 1) ω ∂P) + ∫ ω, ptaCost X (m + 1) ω ^ 2 ∂P) +
        (1 - p) * p * (4 + 4 * (∫ ω, ptaCost X m ω ∂P) + ∫ ω, ptaCost X m ω ^ 2 ∂P) +
        (1 - p) ^ 2 * (1 + 2 * (∫ ω, ptaCost X m ω ∂P) + ∫ ω, ptaCost X m ω ^ 2 ∂P) := by
  have hrec := integral_comp_ptaCost_succ_succ hp0 hp1 m hX_indep hX_law
    (f := fun t ↦ t ^ 2) (measurable_id.pow_const 2)
  have hshift : ∀ (c : ℝ) (k : ℕ) (hk : k ≤ m + 2),
      (∫ ω, (c + ptaCost X k ω) ^ 2 ∂P) =
        c ^ 2 + 2 * c * (∫ ω, ptaCost X k ω ∂P) + ∫ ω, ptaCost X k ω ^ 2 ∂P := fun c k hk ↦ by
    have hint : Integrable (ptaCost X k) P :=
      integrable_ptaCost hp0 hp1 (hasLaw_Icc_mono hk hX_law)
    have hlin : Integrable (fun ω ↦ c ^ 2 + 2 * c * ptaCost X k ω) P :=
      (integrable_const (c ^ 2)).add (hint.const_mul (2 * c))
    have hsq : Integrable (fun ω ↦ ptaCost X k ω ^ 2) P :=
      (memLp_two_ptaCost hp0 hp1 (hasLaw_Icc_mono hk hX_law)).integrable_sq
    have hrew : (fun ω ↦ (c + ptaCost X k ω) ^ 2) =
        fun ω ↦ (c ^ 2 + 2 * c * ptaCost X k ω) + ptaCost X k ω ^ 2 := funext fun _ ↦ by ring
    rw [hrew, integral_add hlin hsq,
      integral_add (integrable_const (c ^ 2)) (hint.const_mul (2 * c)),
      integral_const, integral_const_mul]
    simp
  rw [hrec, hshift 2 (m + 1) (by omega), hshift 2 m (by omega), hshift 1 m (by omega)]
  ring

private lemma integral_sq_ptaCost_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (n : ℕ) {X : ℕ → Ω → ℝ},
      iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P →
      (∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) →
      ∫ ω, ptaCost X n ω ^ 2 ∂P = ptaClosedVar p n + ptaClosedMean p n ^ 2
  | 0, X, _, _ => by
      simp [ptaClosedSecondMoment_zero]
  | 1, X, _, _ => by
      simp [ptaClosedSecondMoment_one hp1]
  | m + 2, X, hX_indep, hX_law => by
      have ih0 := integral_sq_ptaCost_eq hp0 hp1 m
        (iIndepFun_Icc_mono (by omega) hX_indep) (hasLaw_Icc_mono (by omega) hX_law)
      have ih1 := integral_sq_ptaCost_eq hp0 hp1 (m + 1)
        (iIndepFun_Icc_mono (by omega) hX_indep) (hasLaw_Icc_mono (by omega) hX_law)
      have hm0 : ∫ ω, ptaCost X m ω ∂P = ptaClosedMean p m := by
        rw [integral_ptaCost_eq hp0 hp1
          (iIndepFun_Icc_mono (by omega) hX_indep) (hasLaw_Icc_mono (by omega) hX_law),
          ptaClosedMean, add_comm (1 : ℝ) (1 - p)]
      have hm1 : ∫ ω, ptaCost X (m + 1) ω ∂P = ptaClosedMean p (m + 1) := by
        rw [integral_ptaCost_eq hp0 hp1
          (iIndepFun_Icc_mono (by omega) hX_indep) (hasLaw_Icc_mono (by omega) hX_law),
          ptaClosedMean, add_comm (1 : ℝ) (1 - p)]
      rw [integral_sq_ptaCost_succ_succ hp0 hp1 m hX_indep hX_law, hm0, hm1, ih0, ih1,
        ← ptaClosedSecondMoment_succ_succ hp1 m]

/-- Exact closed-form variance of the Pairwise Testing Algorithm test count `ptaCost X n` for all
`n : ℕ` and `p ∈ [0, 1]` under mutually independent `Ber((1 : ℝ), 0, p)` item indicators on
`{1, ..., n}`. -/
theorem variance_ptaCost_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P)
    (hX_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) :
    variance (ptaCost X n) P =
      (n : ℝ) * ((1 - (1 - p)) / ((1 - p) + 1) ^ 3) *
          ((1 - p) * ((1 - p) ^ 3 + 3 * (1 - p) ^ 2 + 5 * (1 - p) + 4) +
            (-(1 - p)) ^ n * (2 * (1 - p) + 4) * ((1 - p) ^ 2 + (1 - p) - 1)) +
        ((1 - (-(1 - p)) ^ n) / ((1 - p) + 1) ^ 4) *
          ((1 - p) * (5 * (1 - p) ^ 2 + 3 * (1 - p) - 7) +
            (-(1 - p)) ^ n * ((1 - p) ^ 2 + (1 - p) - 1) ^ 2) := by
  have hmean : ∫ ω, ptaCost X n ω ∂P = ptaClosedMean p n := by
    rw [integral_ptaCost_eq hp0 hp1 hX_indep hX_law, ptaClosedMean, add_comm (1 : ℝ) (1 - p)]
  rw [variance_eq_sub (memLp_two_ptaCost hp0 hp1 hX_law)]
  change (∫ ω, ptaCost X n ω ^ 2 ∂P) - (∫ ω, ptaCost X n ω ∂P) ^ 2 = ptaClosedVar p n
  rw [integral_sq_ptaCost_eq hp0 hp1 n hX_indep hX_law, hmean, add_sub_cancel_right]

end Moments

end Papers.arxiv_2207_10331
