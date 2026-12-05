module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Bradley, "On some possible
   combinations of mixing rates for strictly stationary, reversible Markov chains",
   arXiv:2210.00355, https://arxiv.org/abs/2210.00355. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2210_00355.MarkovMixing

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.Real

/-!
# Two-State Matrices, Dependence Coefficients, and Condition $\mathcal{S}$

This module formalizes Notations 2.1, Lemmas 2.2–2.3, and Definition 2.4 of Richard C. Bradley's
paper *On some possible combinations of mixing rates for strictly stationary, reversible Markov
chains* (`arXiv:2210.00355`), together with measure-preserving and trajectory-law transfer lemmas
for Markov chains and Condition $\mathcal{S}(\varepsilon, \theta)$, proved in Lean with standard
axioms.

## Main declarations

- `jointProbMatrix`, `rankOneRowMatrix`, `transProbMatrix`: the $2 \times 2$ joint and transition
  probability matrices $\Lambda^{(\varepsilon, \theta)}$, $A^{(\varepsilon)}$, and
  $\mathbb{P}^{(\varepsilon, \theta)}$ (Notations 2.1).
- `identDistrib_swap_of_jointProbMatrix`, `marginals_of_jointProbMatrix`,
  `pearsonCorr_eq_of_jointProbMatrix`, `rhoDep_rvSigma_eq_of_jointProbMatrix`,
  `alphaDep_rvSigma_eq_of_jointProbMatrix`, `betaDep_rvSigma_eq_of_jointProbMatrix`: properties
  and exact dependence coefficients for a $\{0, 1\}$-valued pair with joint matrix
  $\Lambda^{(\varepsilon, \theta)}$ (Lemma 2.2).
- `jointProbMatrix_eq_of_transProbMatrix`, `snd_marginal_eq_of_transProbMatrix`: joint law and
  second marginal from marginal distribution and transition matrix
  $\mathbb{P}^{(\varepsilon, \theta)}$ (Lemma 2.3).
- `SatisfiesCondS`, `SatisfiesCondS.comp_measurePreserving`, `SatisfiesCondS.of_map_traj_eq`:
  Condition $\mathcal{S}(\varepsilon, \theta)$ (Definition 2.4) and transfer along
  measure-preserving maps and equal trajectory laws.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 639–830):

- Notations 2.1 (, –): `jointProbMatrix`,
  `rankOneRowMatrix`, `transProbMatrix`, `transProbMatrix_mul`, `transProbMatrix_pow`.
- Lemma 2.2 (, –):
  `identDistrib_swap_of_jointProbMatrix`, `marginals_of_jointProbMatrix`,
  `pearsonCorr_eq_of_jointProbMatrix`, `rhoDep_rvSigma_eq_of_jointProbMatrix`,
  `alphaDep_rvSigma_eq_of_jointProbMatrix`, `betaDep_rvSigma_eq_of_jointProbMatrix`.
- Lemma 2.3 (, –):
  `jointProbMatrix_eq_of_transProbMatrix`, `snd_marginal_eq_of_transProbMatrix`.
- Definition 2.4: `SatisfiesCondS`, `satisfiesCondS_def`,
  `satisfiesCondS_iff`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal Function

namespace Papers.arxiv_2210_00355

private lemma fin_two_eq (i : Fin 2) : i = 0 ∨ i = 1 := by omega

/-! ### 1. Notations 2.1: Joint and Transition Probability Matrices -/

section Matrices

/-- The $2 \times 2$ joint probability matrix $\Lambda^{(\varepsilon, \theta)}$ on states
`{0, 1}`, with diagonal entries `(1 - ε)^2 + (1 - ε) * ε * θ` and `ε^2 + (1 - ε) * ε * θ`
and off-diagonal entries `(1 - ε) * ε - (1 - ε) * ε * θ`. -/
@[expose]
def jointProbMatrix (ε θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (1 - ε) ^ 2 + (1 - ε) * ε * θ
      else (1 - ε) * ε - (1 - ε) * ε * θ
    else
      if j = 0 then (1 - ε) * ε - (1 - ε) * ε * θ
      else ε ^ 2 + (1 - ε) * ε * θ

/-- The `(0, 0)` entry of `jointProbMatrix ε θ`. -/
@[simp]
lemma jointProbMatrix_zero_zero (ε θ : ℝ) :
    jointProbMatrix ε θ 0 0 = (1 - ε) ^ 2 + (1 - ε) * ε * θ := by
  simp [jointProbMatrix]

/-- The `(0, 1)` entry of `jointProbMatrix ε θ`. -/
@[simp]
lemma jointProbMatrix_zero_one (ε θ : ℝ) :
    jointProbMatrix ε θ 0 1 = (1 - ε) * ε - (1 - ε) * ε * θ := by
  simp [jointProbMatrix]

/-- The `(1, 0)` entry of `jointProbMatrix ε θ`. -/
@[simp]
lemma jointProbMatrix_one_zero (ε θ : ℝ) :
    jointProbMatrix ε θ 1 0 = (1 - ε) * ε - (1 - ε) * ε * θ := by
  simp [jointProbMatrix]

/-- The `(1, 1)` entry of `jointProbMatrix ε θ`. -/
@[simp]
lemma jointProbMatrix_one_one (ε θ : ℝ) :
    jointProbMatrix ε θ 1 1 = ε ^ 2 + (1 - ε) * ε * θ := by
  simp [jointProbMatrix]

/-- Symmetry of `jointProbMatrix ε θ`. -/
lemma jointProbMatrix_symm (ε θ : ℝ) (i j : Fin 2) :
    jointProbMatrix ε θ j i = jointProbMatrix ε θ i j := by
  rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq j with rfl | rfl <;> simp

/-- Every entry of `jointProbMatrix ε θ` is strictly positive for `ε ∈ (0, 1 / 2]` and
`θ ∈ (0, 1)`. -/
lemma jointProbMatrix_pos {ε θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (i j : Fin 2) :
    0 < jointProbMatrix ε θ i j := by
  have hε0 : 0 < ε := hε.1
  have h1ε : 0 < 1 - ε := by linarith [hε.2]
  have hθ0 : 0 < θ := hθ.1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq j with rfl | rfl
  · simp only [jointProbMatrix_zero_zero]; positivity
  · simp only [jointProbMatrix_zero_one]
    rw [show (1 - ε) * ε - (1 - ε) * ε * θ = (1 - ε) * ε * (1 - θ) by ring]
    positivity
  · simp only [jointProbMatrix_one_zero]
    rw [show (1 - ε) * ε - (1 - ε) * ε * θ = (1 - ε) * ε * (1 - θ) by ring]
    positivity
  · simp only [jointProbMatrix_one_one]; positivity

/-- The sum of all entries of `jointProbMatrix ε θ` is `1`. -/
lemma sum_jointProbMatrix (ε θ : ℝ) :
    ∑ i : Fin 2, ∑ j : Fin 2, jointProbMatrix ε θ i j = 1 := by
  simp only [Fin.sum_univ_two, jointProbMatrix_zero_zero, jointProbMatrix_zero_one,
    jointProbMatrix_one_zero, jointProbMatrix_one_one]
  ring

/-- Row `0` of `jointProbMatrix ε θ` sums to `1 - ε`. -/
lemma sum_jointProbMatrix_row_zero (ε θ : ℝ) :
    ∑ j : Fin 2, jointProbMatrix ε θ 0 j = 1 - ε := by
  simp only [Fin.sum_univ_two, jointProbMatrix_zero_zero, jointProbMatrix_zero_one]
  ring

/-- Row `1` of `jointProbMatrix ε θ` sums to `ε`. -/
lemma sum_jointProbMatrix_row_one (ε θ : ℝ) :
    ∑ j : Fin 2, jointProbMatrix ε θ 1 j = ε := by
  simp only [Fin.sum_univ_two, jointProbMatrix_one_zero, jointProbMatrix_one_one]
  ring

/-- The rank-one $2 \times 2$ matrix $A^{(\varepsilon)}$ whose rows are both `[1 - ε, ε]`. -/
@[expose]
def rankOneRowMatrix (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 - ε else ε

/-- Column `0` of `rankOneRowMatrix ε`. -/
@[simp]
lemma rankOneRowMatrix_apply_zero (ε : ℝ) (i : Fin 2) :
    rankOneRowMatrix ε i 0 = 1 - ε := by
  simp [rankOneRowMatrix]

/-- Column `1` of `rankOneRowMatrix ε`. -/
@[simp]
lemma rankOneRowMatrix_apply_one (ε : ℝ) (i : Fin 2) :
    rankOneRowMatrix ε i 1 = ε := by
  simp [rankOneRowMatrix]

/-- Idempotence `rankOneRowMatrix ε * rankOneRowMatrix ε = rankOneRowMatrix ε`. -/
lemma rankOneRowMatrix_mul_self (ε : ℝ) :
    rankOneRowMatrix ε * rankOneRowMatrix ε = rankOneRowMatrix ε := by
  ext i j
  rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The $2 \times 2$ transition probability matrix
$\mathbb{P}^{(\varepsilon, \theta)} = \theta I_2 + (1 - \theta) A^{(\varepsilon)}$. -/
@[expose]
def transProbMatrix (ε θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 - θ) • rankOneRowMatrix ε

/-- Definitional unfolding of `transProbMatrix`. -/
lemma transProbMatrix_def (ε θ : ℝ) :
    transProbMatrix ε θ = θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 - θ) • rankOneRowMatrix ε :=
  rfl

/-- The `(0, 0)` entry of `transProbMatrix ε θ`. -/
@[simp]
lemma transProbMatrix_zero_zero (ε θ : ℝ) :
    transProbMatrix ε θ 0 0 = (1 - ε) + ε * θ := by
  simp only [transProbMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    rankOneRowMatrix_apply_zero, smul_eq_mul]
  ring

/-- The `(0, 1)` entry of `transProbMatrix ε θ`. -/
@[simp]
lemma transProbMatrix_zero_one (ε θ : ℝ) :
    transProbMatrix ε θ 0 1 = ε - ε * θ := by
  simp only [transProbMatrix, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    rankOneRowMatrix_apply_one, smul_eq_mul]
  ring

/-- The `(1, 0)` entry of `transProbMatrix ε θ`. -/
@[simp]
lemma transProbMatrix_one_zero (ε θ : ℝ) :
    transProbMatrix ε θ 1 0 = (1 - ε) - (1 - ε) * θ := by
  simp only [transProbMatrix, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    rankOneRowMatrix_apply_zero, smul_eq_mul]
  ring

/-- The `(1, 1)` entry of `transProbMatrix ε θ`. -/
@[simp]
lemma transProbMatrix_one_one (ε θ : ℝ) :
    transProbMatrix ε θ 1 1 = ε + (1 - ε) * θ := by
  simp only [transProbMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    rankOneRowMatrix_apply_one, smul_eq_mul]
  ring

/-- Every entry of `transProbMatrix ε θ` is strictly positive for `ε ∈ (0, 1 / 2]` and
`θ ∈ (0, 1)`. -/
lemma transProbMatrix_pos {ε θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (i j : Fin 2) :
    0 < transProbMatrix ε θ i j := by
  have hε0 : 0 < ε := hε.1
  have h1ε : 0 < 1 - ε := by linarith [hε.2]
  have hθ0 : 0 < θ := hθ.1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq j with rfl | rfl
  · simp only [transProbMatrix_zero_zero]; positivity
  · simp only [transProbMatrix_zero_one]
    rw [show ε - ε * θ = ε * (1 - θ) by ring]
    positivity
  · simp only [transProbMatrix_one_zero]
    rw [show (1 - ε) - (1 - ε) * θ = (1 - ε) * (1 - θ) by ring]
    positivity
  · simp only [transProbMatrix_one_one]; positivity

/-- Each row of `transProbMatrix ε θ` sums to `1`. -/
lemma sum_transProbMatrix_row (ε θ : ℝ) (i : Fin 2) :
    ∑ j : Fin 2, transProbMatrix ε θ i j = 1 := by
  rcases fin_two_eq i with rfl | rfl <;> simp [Fin.sum_univ_two]

/-- Semigroup identity for `transProbMatrix`:
`transProbMatrix ε θ * transProbMatrix ε τ = transProbMatrix ε (θ * τ)`. -/
theorem transProbMatrix_mul (ε θ τ : ℝ) :
    transProbMatrix ε θ * transProbMatrix ε τ = transProbMatrix ε (θ * τ) := by
  ext i j
  rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq j with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Positive-integer powers of `transProbMatrix ε r` equal `transProbMatrix ε (r ^ n)`. -/
theorem transProbMatrix_pow (ε r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (transProbMatrix ε r) ^ n = transProbMatrix ε (r ^ n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ, ih, transProbMatrix_mul, pow_succ]

/-- Row-weighted entries of `transProbMatrix ε θ` recover `jointProbMatrix ε θ`. -/
lemma mul_transProbMatrix_eq_jointProbMatrix (ε θ : ℝ) (i j : Fin 2) :
    (if i = 0 then 1 - ε else ε) * transProbMatrix ε θ i j = jointProbMatrix ε θ i j := by
  rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq j with rfl | rfl <;> simp <;> ring

end Matrices

/-! ### 2. Lemma 2.2: Properties of Pairs with Joint Matrix $\Lambda^{(\varepsilon, \theta)}$ -/

section Lemma22

lemma setOf_eq_zero_union_one {Ω : Type*} {Y : Ω → ℝ}
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) :
    {ω | Y ω = 0} ∪ {ω | Y ω = 1} = Set.univ := by
  ext ω
  simpa [Set.mem_union, Set.mem_univ] using hY01 ω

private lemma setOf_eq_zero_disjoint_one {Ω : Type*} (Y : Ω → ℝ) :
    Disjoint {ω | Y ω = 0} {ω | Y ω = 1} :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦ zero_ne_one (h0.symm.trans h1)

private lemma setOf_pair_partition_left {Ω : Type*} {Y Z : Ω → ℝ}
    (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1) (x : ℝ) :
    {ω | Y ω = x ∧ Z ω = 0} ∪ {ω | Y ω = x ∧ Z ω = 1} = {ω | Y ω = x} := by
  ext ω
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ (hZ01 ω).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩

private lemma setOf_pair_partition_right {Ω : Type*} {Y Z : Ω → ℝ}
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) (y : ℝ) :
    {ω | Y ω = 0 ∧ Z ω = y} ∪ {ω | Y ω = 1 ∧ Z ω = y} = {ω | Z ω = y} := by
  ext ω
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim And.right And.right, fun hy ↦ (hY01 ω).imp (⟨·, hy⟩) (⟨·, hy⟩)⟩

lemma measurableSet_of_rvSigma_zero_one {Ω : Type*} {Y : Ω → ℝ}
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) {A : Set Ω} (hA : MeasurableSet[rvSigma Y] A) :
    A = ∅ ∨ A = {ω | Y ω = 0} ∨ A = {ω | Y ω = 1} ∨ A = Set.univ := by
  rcases hA with ⟨S, _, rfl⟩
  by_cases h0 : (0 : ℝ) ∈ S <;> by_cases h1 : (1 : ℝ) ∈ S
  · right; right; right
    ext ω; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    rcases hY01 ω with h | h <;> simp [h, h0, h1]
  · right; left
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rcases hY01 ω with h | h <;> simp [h, h0, h1]
  · right; right; left
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rcases hY01 ω with h | h <;> simp [h, h0, h1]
  · left
    ext ω; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    rcases hY01 ω with h | h <;> simp [h, h0, h1]

/-- If `(Y, Z)` takes values in `{0, 1}^2` with joint probability matrix `jointProbMatrix ε θ`,
then `(Z, Y)` and `(Y, Z)` are identically distributed. -/
theorem identDistrib_swap_of_jointProbMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε θ : ℝ} {Y Z : Ω → ℝ}
    (hYm : Measurable Y) (hZm : Measurable Z)
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hjoint : ∀ i j : Fin 2,
      P.real {ω | Y ω = (i : ℝ) ∧ Z ω = (j : ℝ)} = jointProbMatrix ε θ i j) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ (Z ω, Y ω)) (fun ω ↦ (Y ω, Z ω)) P P := by
  classical
  refine ⟨(hZm.prodMk hYm).aemeasurable, (hYm.prodMk hZm).aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply (hZm.prodMk hYm) hS, Measure.map_apply (hYm.prodMk hZm) hS]
  let T : Finset (Fin 2 × Fin 2) := Finset.univ.filter fun p ↦ ((p.1 : ℝ), (p.2 : ℝ)) ∈ S
  have hpre1 : (fun ω ↦ (Z ω, Y ω)) ⁻¹' S =
      ⋃ p ∈ T, {ω | Z ω = (p.1 : ℝ) ∧ Y ω = (p.2 : ℝ)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq, T]
    constructor
    · intro hωS
      rcases hZ01 ω with hZ | hZ <;> rcases hY01 ω with hY | hY
      · exact ⟨(0, 0), by simpa [hZ, hY] using hωS, by simp [hZ], by simp [hY]⟩
      · exact ⟨(0, 1), by simpa [hZ, hY] using hωS, by simp [hZ], by simp [hY]⟩
      · exact ⟨(1, 0), by simpa [hZ, hY] using hωS, by simp [hZ], by simp [hY]⟩
      · exact ⟨(1, 1), by simpa [hZ, hY] using hωS, by simp [hZ], by simp [hY]⟩
    · rintro ⟨p, hpS, hZ, hY⟩
      rwa [hZ, hY]
  have hpre2 : (fun ω ↦ (Y ω, Z ω)) ⁻¹' S =
      ⋃ p ∈ T, {ω | Y ω = (p.1 : ℝ) ∧ Z ω = (p.2 : ℝ)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq, T]
    constructor
    · intro hωS
      rcases hY01 ω with hY | hY <;> rcases hZ01 ω with hZ | hZ
      · exact ⟨(0, 0), by simpa [hY, hZ] using hωS, by simp [hY], by simp [hZ]⟩
      · exact ⟨(0, 1), by simpa [hY, hZ] using hωS, by simp [hY], by simp [hZ]⟩
      · exact ⟨(1, 0), by simpa [hY, hZ] using hωS, by simp [hY], by simp [hZ]⟩
      · exact ⟨(1, 1), by simpa [hY, hZ] using hωS, by simp [hY], by simp [hZ]⟩
    · rintro ⟨p, hpS, hY, hZ⟩
      rwa [hY, hZ]
  have hm1 : ∀ p : Fin 2 × Fin 2, MeasurableSet {ω | Z ω = (p.1 : ℝ) ∧ Y ω = (p.2 : ℝ)} :=
    fun p ↦ (hZm (measurableSet_singleton _)).inter (hYm (measurableSet_singleton _))
  have hm2 : ∀ p : Fin 2 × Fin 2, MeasurableSet {ω | Y ω = (p.1 : ℝ) ∧ Z ω = (p.2 : ℝ)} :=
    fun p ↦ (hYm (measurableSet_singleton _)).inter (hZm (measurableSet_singleton _))
  have hd1 : Set.PairwiseDisjoint (T : Set (Fin 2 × Fin 2))
      fun p ↦ {ω | Z ω = (p.1 : ℝ) ∧ Y ω = (p.2 : ℝ)} := fun p₁ _ p₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Prod.ext
      (by have := h1.1.symm.trans h2.1; rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩;
          rcases fin_two_eq a₁ with rfl | rfl <;> rcases fin_two_eq a₂ with rfl | rfl <;>
            simp_all)
      (by have := h1.2.symm.trans h2.2; rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩;
          rcases fin_two_eq b₁ with rfl | rfl <;> rcases fin_two_eq b₂ with rfl | rfl <;>
            simp_all))
  have hd2 : Set.PairwiseDisjoint (T : Set (Fin 2 × Fin 2))
      fun p ↦ {ω | Y ω = (p.1 : ℝ) ∧ Z ω = (p.2 : ℝ)} := fun p₁ _ p₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Prod.ext
      (by have := h1.1.symm.trans h2.1; rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩;
          rcases fin_two_eq a₁ with rfl | rfl <;> rcases fin_two_eq a₂ with rfl | rfl <;>
            simp_all)
      (by have := h1.2.symm.trans h2.2; rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩;
          rcases fin_two_eq b₁ with rfl | rfl <;> rcases fin_two_eq b₂ with rfl | rfl <;>
            simp_all))
  rw [hpre1, hpre2, measure_biUnion_finset hd1 (fun p _ ↦ hm1 p),
    measure_biUnion_finset hd2 (fun p _ ↦ hm2 p)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hl := ENNReal.ofReal_toReal
    (measure_ne_top P {ω | Z ω = (p.1 : ℝ) ∧ Y ω = (p.2 : ℝ)})
  have hr := ENNReal.ofReal_toReal
    (measure_ne_top P {ω | Y ω = (p.1 : ℝ) ∧ Z ω = (p.2 : ℝ)})
  rw [← hl, ← hr]
  change ENNReal.ofReal (P.real {ω | Z ω = (p.1 : ℝ) ∧ Y ω = (p.2 : ℝ)}) =
    ENNReal.ofReal (P.real {ω | Y ω = (p.1 : ℝ) ∧ Z ω = (p.2 : ℝ)})
  congr 1
  have hcomm : {ω | Z ω = (p.1 : ℝ) ∧ Y ω = (p.2 : ℝ)} =
      {ω | Y ω = (p.2 : ℝ) ∧ Z ω = (p.1 : ℝ)} := by ext ω; simp [and_comm]
  rw [hcomm, hjoint p.2 p.1, jointProbMatrix_symm, hjoint p.1 p.2]

/-- Marginal probabilities of `Y` and `Z` when `(Y, Z)` has joint probability matrix
`jointProbMatrix ε θ`. -/
theorem marginals_of_jointProbMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε θ : ℝ} {Y Z : Ω → ℝ}
    (hYm : Measurable Y) (hZm : Measurable Z)
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hjoint : ∀ i j : Fin 2,
      P.real {ω | Y ω = (i : ℝ) ∧ Z ω = (j : ℝ)} = jointProbMatrix ε θ i j) :
    P.real {ω | Y ω = 0} = 1 - ε ∧ P.real {ω | Z ω = 0} = 1 - ε ∧
      P.real {ω | Y ω = 1} = ε ∧ P.real {ω | Z ω = 1} = ε := by
  have hmY0 : MeasurableSet {ω | Y ω = (0 : ℝ)} := hYm (measurableSet_singleton 0)
  have hmY1 : MeasurableSet {ω | Y ω = (1 : ℝ)} := hYm (measurableSet_singleton 1)
  have hmZ0 : MeasurableSet {ω | Z ω = (0 : ℝ)} := hZm (measurableSet_singleton 0)
  have hmZ1 : MeasurableSet {ω | Z ω = (1 : ℝ)} := hZm (measurableSet_singleton 1)
  have hdZ : ∀ x : ℝ, Disjoint {ω | Y ω = x ∧ Z ω = 0} {ω | Y ω = x ∧ Z ω = 1} := fun x ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ zero_ne_one (h1.2.symm.trans h2.2)
  have hdY : ∀ y : ℝ, Disjoint {ω | Y ω = 0 ∧ Z ω = y} {ω | Y ω = 1 ∧ Z ω = y} := fun y ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ zero_ne_one (h1.1.symm.trans h2.1)
  have h00 : P.real {ω | Y ω = 0 ∧ Z ω = 0} = jointProbMatrix ε θ 0 0 := by simpa using hjoint 0 0
  have h01 : P.real {ω | Y ω = 0 ∧ Z ω = 1} = jointProbMatrix ε θ 0 1 := by simpa using hjoint 0 1
  have h10 : P.real {ω | Y ω = 1 ∧ Z ω = 0} = jointProbMatrix ε θ 1 0 := by simpa using hjoint 1 0
  have h11 : P.real {ω | Y ω = 1 ∧ Z ω = 1} = jointProbMatrix ε θ 1 1 := by simpa using hjoint 1 1
  have hY0 : P.real {ω | Y ω = 0} = 1 - ε := by
    rw [← setOf_pair_partition_left hZ01 0, measureReal_union (hdZ 0) (hmY0.inter hmZ1),
      h00, h01, jointProbMatrix_zero_zero, jointProbMatrix_zero_one]
    ring
  have hY1 : P.real {ω | Y ω = 1} = ε := by
    rw [← setOf_pair_partition_left hZ01 1, measureReal_union (hdZ 1) (hmY1.inter hmZ1),
      h10, h11, jointProbMatrix_one_zero, jointProbMatrix_one_one]
    ring
  have hZ0 : P.real {ω | Z ω = 0} = 1 - ε := by
    rw [← setOf_pair_partition_right hY01 0, measureReal_union (hdY 0) (hmY1.inter hmZ0),
      h00, h10, jointProbMatrix_zero_zero, jointProbMatrix_one_zero]
    ring
  have hZ1 : P.real {ω | Z ω = 1} = ε := by
    rw [← setOf_pair_partition_right hY01 1, measureReal_union (hdY 1) (hmY1.inter hmZ1),
      h01, h11, jointProbMatrix_zero_one, jointProbMatrix_one_one]
    ring
  exact ⟨hY0, hZ0, hY1, hZ1⟩

private lemma indicator_eq_of_zero_one {Ω : Type*} {Y : Ω → ℝ}
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) :
    Y = {ω | Y ω = 1}.indicator (1 : Ω → ℝ) := by
  ext ω
  rcases hY01 ω with h | h <;> simp [h]

private lemma mul_indicator_eq_of_zero_one {Ω : Type*} {Y Z : Ω → ℝ}
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1) :
    (fun ω ↦ Y ω * Z ω) = {ω | Y ω = 1 ∧ Z ω = 1}.indicator (1 : Ω → ℝ) := by
  ext ω
  rcases hY01 ω with hY | hY <;> rcases hZ01 ω with hZ | hZ <;> simp [hY, hZ]

private lemma sq_eq_of_zero_one {Ω : Type*} {Y : Ω → ℝ} (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) :
    Y ^ 2 = Y := by
  ext ω
  rcases hY01 ω with h | h <;> simp [h]

private lemma memLp_two_of_zero_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hYm : Measurable Y)
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) : MemLp Y 2 P :=
  MemLp.of_bound hYm.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
    rcases hY01 ω with h | h <;> simp [h])

/-- For `{0, 1}`-valued random variables `Y, Z` with joint probability matrix
`jointProbMatrix ε θ` (`ε ∈ (0, 1 / 2]`), the Pearson correlation `pearsonCorr Y Z P`
equals `θ`. -/
theorem pearsonCorr_eq_of_jointProbMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) {Y Z : Ω → ℝ}
    (hYm : Measurable Y) (hZm : Measurable Z)
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hjoint : ∀ i j : Fin 2,
      P.real {ω | Y ω = (i : ℝ) ∧ Z ω = (j : ℝ)} = jointProbMatrix ε θ i j) :
    ProbabilityTheory.pearsonCorr Y Z P = θ := by
  have hmarg := marginals_of_jointProbMatrix hYm hZm hY01 hZ01 hjoint
  have hYL2 := memLp_two_of_zero_one P hYm hY01
  have hZL2 := memLp_two_of_zero_one P hZm hZ01
  have hEY : ∫ ω, Y ω ∂P = ε := by
    rw [indicator_eq_of_zero_one hY01,
      integral_indicator_one (s := {ω | Y ω = 1}) (hYm (measurableSet_singleton 1)),
      hmarg.2.2.1]
  have hEZ : ∫ ω, Z ω ∂P = ε := by
    rw [indicator_eq_of_zero_one hZ01,
      integral_indicator_one (s := {ω | Z ω = 1}) (hZm (measurableSet_singleton 1)),
      hmarg.2.2.2]
  have hEYZ : ∫ ω, Y ω * Z ω ∂P = ε ^ 2 + (1 - ε) * ε * θ := by
    rw [mul_indicator_eq_of_zero_one hY01 hZ01,
      integral_indicator_one (s := {ω | Y ω = 1 ∧ Z ω = 1})
        ((hYm (measurableSet_singleton 1)).inter (hZm (measurableSet_singleton 1)))]
    simpa [jointProbMatrix_one_one] using hjoint 1 1
  have hVY : Var[Y; P] = (1 - ε) * ε := by
    rw [ProbabilityTheory.variance_eq_sub hYL2, sq_eq_of_zero_one hY01, hEY]
    ring
  have hVZ : Var[Z; P] = (1 - ε) * ε := by
    rw [ProbabilityTheory.variance_eq_sub hZL2, sq_eq_of_zero_one hZ01, hEZ]
    ring
  have hcov : cov[Y, Z; P] = (1 - ε) * ε * θ := by
    rw [ProbabilityTheory.covariance_eq_sub hYL2 hZL2]
    change ∫ ω, Y ω * Z ω ∂P - (∫ ω, Y ω ∂P) * ∫ ω, Z ω ∂P = _
    rw [hEYZ, hEY, hEZ]
    ring
  have hpos : 0 < (1 - ε) * ε := mul_pos (by linarith [hε.2]) hε.1
  rw [ProbabilityTheory.pearsonCorr_def, hcov, hVY, hVZ, Real.mul_self_sqrt hpos.le,
    mul_div_cancel_left₀ _ hpos.ne']

/-- For `{0, 1}`-valued random variables `Y, Z` with joint probability matrix
`jointProbMatrix ε θ` (`ε ∈ (0, 1 / 2]`, `θ ∈ (0, 1)`), the maximal correlation
`rhoDep (rvSigma Y) (rvSigma Z) P` equals `θ`. -/
theorem rhoDep_rvSigma_eq_of_jointProbMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {Y Z : Ω → ℝ}
    (hYm : Measurable Y) (hZm : Measurable Z)
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hjoint : ∀ i j : Fin 2,
      P.real {ω | Y ω = (i : ℝ) ∧ Z ω = (j : ℝ)} = jointProbMatrix ε θ i j) :
    rhoDep (rvSigma Y) (rvSigma Z) P = θ := by
  have hYL2 := memLp_two_of_zero_one P hYm hY01
  have hZL2 := memLp_two_of_zero_one P hZm hZ01
  have hcorr := pearsonCorr_eq_of_jointProbMatrix hε hYm hZm hY01 hZ01 hjoint
  refine le_antisymm ?_ ?_
  · rw [rhoDep_le_iff]
    intro V W hVm hWm _ _
    obtain ⟨f, _, hf_eq⟩ := Measurable.exists_eq_measurable_comp hVm
    obtain ⟨g, _, hg_eq⟩ := Measurable.exists_eq_measurable_comp hWm
    let a : ℝ := f 1 - f 0
    let b : ℝ := f 0
    let c : ℝ := g 1 - g 0
    let d : ℝ := g 0
    have hV_aff : V = fun ω ↦ a * Y ω + b := by
      rw [hf_eq]; ext ω; rcases hY01 ω with h | h <;> simp [a, b, h]
    have hW_aff : W = fun ω ↦ c * Z ω + d := by
      rw [hg_eq]; ext ω; rcases hZ01 ω with h | h <;> simp [c, d, h]
    rw [hV_aff, hW_aff]
    by_cases ha : a = 0
    · simp only [ha, zero_mul, zero_add, ProbabilityTheory.pearsonCorr_const_left, abs_zero]
      exact hθ.1.le
    · by_cases hc : c = 0
      · simp only [hc, zero_mul, zero_add, ProbabilityTheory.pearsonCorr_const_right, abs_zero]
        exact hθ.1.le
      · rw [ProbabilityTheory.pearsonCorr_affine hYL2 hZL2 ha hc b d, hcorr, abs_mul]
        have hsign : |Real.sign (a * c)| = 1 := by
          rcases lt_or_gt_of_ne (mul_ne_zero ha hc) with h | h
          · simp [Real.sign_of_neg h]
          · simp [Real.sign_of_pos h]
        rw [hsign, one_mul, abs_of_pos hθ.1]
  · calc
      θ = |ProbabilityTheory.pearsonCorr Y Z P| := by rw [hcorr, abs_of_pos hθ.1]
      _ ≤ rhoDep (rvSigma Y) (rvSigma Z) P :=
          le_rhoDep (measurable_rvSigma Y) (measurable_rvSigma Z) hYL2 hZL2

private lemma abs_inter_sub_mul_of_jointProbMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {Y Z : Ω → ℝ}
    (hYm : Measurable Y) (hZm : Measurable Z)
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hjoint : ∀ i j : Fin 2,
      P.real {ω | Y ω = (i : ℝ) ∧ Z ω = (j : ℝ)} = jointProbMatrix ε θ i j)
    (i j : Fin 2) :
    |P.real ({ω | Y ω = (i : ℝ)} ∩ {ω | Z ω = (j : ℝ)}) -
        P.real {ω | Y ω = (i : ℝ)} * P.real {ω | Z ω = (j : ℝ)}| =
      (1 - ε) * ε * θ := by
  have hmarg := marginals_of_jointProbMatrix hYm hZm hY01 hZ01 hjoint
  have h1ε : 0 < 1 - ε := by linarith [hε.2]
  have hpos : 0 ≤ (1 - ε) * ε * θ := mul_nonneg (mul_nonneg h1ε.le hε.1.le) hθ.1.le
  have hinter : {ω | Y ω = (i : ℝ)} ∩ {ω | Z ω = (j : ℝ)} =
      {ω | Y ω = (i : ℝ) ∧ Z ω = (j : ℝ)} := rfl
  rw [hinter, hjoint i j]
  rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq j with rfl | rfl
  · simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero,
      hmarg.1, hmarg.2.1, jointProbMatrix_zero_zero]
    rw [show (1 - ε) ^ 2 + (1 - ε) * ε * θ - (1 - ε) * (1 - ε) = (1 - ε) * ε * θ by ring,
      abs_of_nonneg hpos]
  · simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero,
      Nat.mod_succ, Nat.cast_one, hmarg.1, hmarg.2.2.2, jointProbMatrix_zero_one]
    rw [show (1 - ε) * ε - (1 - ε) * ε * θ - (1 - ε) * ε = -((1 - ε) * ε * θ) by ring,
      abs_neg, abs_of_nonneg hpos]
  · simp only [Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_one,
      Nat.zero_mod, Nat.cast_zero, hmarg.2.2.1, hmarg.2.1, jointProbMatrix_one_zero]
    rw [show (1 - ε) * ε - (1 - ε) * ε * θ - ε * (1 - ε) = -((1 - ε) * ε * θ) by ring,
      abs_neg, abs_of_nonneg hpos]
  · simp only [Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_one,
      hmarg.2.2.1, hmarg.2.2.2, jointProbMatrix_one_one]
    rw [show ε ^ 2 + (1 - ε) * ε * θ - ε * ε = (1 - ε) * ε * θ by ring,
      abs_of_nonneg hpos]

private lemma abs_inter_sub_mul_rvSigma_cases {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {Y Z : Ω → ℝ}
    (hYm : Measurable Y) (hZm : Measurable Z)
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hjoint : ∀ i j : Fin 2,
      P.real {ω | Y ω = (i : ℝ) ∧ Z ω = (j : ℝ)} = jointProbMatrix ε θ i j)
    {A B : Set Ω} (hA : MeasurableSet[rvSigma Y] A) (hB : MeasurableSet[rvSigma Z] B) :
    |P.real (A ∩ B) - P.real A * P.real B| =
      if (A = {ω | Y ω = 0} ∨ A = {ω | Y ω = 1}) ∧
          (B = {ω | Z ω = 0} ∨ B = {ω | Z ω = 1})
        then (1 - ε) * ε * θ
      else 0 := by
  have h1ε : 0 < 1 - ε := by linarith [hε.2]
  have hmarg := marginals_of_jointProbMatrix hYm hZm hY01 hZ01 hjoint
  have hY0_ne_emp : {ω | Y ω = 0} ≠ ∅ := by
    intro h; have h0 := congrArg (fun s ↦ P.real s) h
    rw [hmarg.1, measureReal_empty] at h0; linarith
  have hY1_ne_emp : {ω | Y ω = 1} ≠ ∅ := by
    intro h; have h0 := congrArg (fun s ↦ P.real s) h
    rw [hmarg.2.2.1, measureReal_empty] at h0; linarith [hε.1]
  have hY0_ne_univ : {ω | Y ω = 0} ≠ Set.univ := by
    intro h; have h0 := congrArg (fun s ↦ P.real s) h
    rw [hmarg.1, probReal_univ] at h0; linarith [hε.1]
  have hY1_ne_univ : {ω | Y ω = 1} ≠ Set.univ := by
    intro h; have h0 := congrArg (fun s ↦ P.real s) h
    rw [hmarg.2.2.1, probReal_univ] at h0; linarith [hε.2]
  have hZ0_ne_emp : {ω | Z ω = 0} ≠ ∅ := by
    intro h; have h0 := congrArg (fun s ↦ P.real s) h
    rw [hmarg.2.1, measureReal_empty] at h0; linarith
  have hZ1_ne_emp : {ω | Z ω = 1} ≠ ∅ := by
    intro h; have h0 := congrArg (fun s ↦ P.real s) h
    rw [hmarg.2.2.2, measureReal_empty] at h0; linarith [hε.1]
  have hZ0_ne_univ : {ω | Z ω = 0} ≠ Set.univ := by
    intro h; have h0 := congrArg (fun s ↦ P.real s) h
    rw [hmarg.2.1, probReal_univ] at h0; linarith [hε.1]
  have hZ1_ne_univ : {ω | Z ω = 1} ≠ Set.univ := by
    intro h; have h0 := congrArg (fun s ↦ P.real s) h
    rw [hmarg.2.2.2, probReal_univ] at h0; linarith [hε.2]
  have hcell : ∀ i j : Fin 2,
      |P.real ({ω | Y ω = (i : ℝ)} ∩ {ω | Z ω = (j : ℝ)}) -
          P.real {ω | Y ω = (i : ℝ)} * P.real {ω | Z ω = (j : ℝ)}| =
        (1 - ε) * ε * θ :=
    abs_inter_sub_mul_of_jointProbMatrix hε hθ hYm hZm hY01 hZ01 hjoint
  have hnot_Y : ∀ S : Set Ω, (S = ∅ ∨ S = Set.univ) →
      ¬ (S = {ω | Y ω = 0} ∨ S = {ω | Y ω = 1}) := by
    rintro S (rfl | rfl) (h | h)
    · exact hY0_ne_emp h.symm
    · exact hY1_ne_emp h.symm
    · exact hY0_ne_univ h.symm
    · exact hY1_ne_univ h.symm
  have hnot_Z : ∀ S : Set Ω, (S = ∅ ∨ S = Set.univ) →
      ¬ (S = {ω | Z ω = 0} ∨ S = {ω | Z ω = 1}) := by
    rintro S (rfl | rfl) (h | h)
    · exact hZ0_ne_emp h.symm
    · exact hZ1_ne_emp h.symm
    · exact hZ0_ne_univ h.symm
    · exact hZ1_ne_univ h.symm
  rcases measurableSet_of_rvSigma_zero_one hY01 hA with hA_e | hA0 | hA1 | hA_u
  · rw [hA_e]; split_ifs with h
    · exact absurd h.1 (hnot_Y _ (Or.inl rfl))
    · simp
  · rcases measurableSet_of_rvSigma_zero_one hZ01 hB with hB_e | hB0 | hB1 | hB_u
    · rw [hB_e]; split_ifs with h
      · exact absurd h.2 (hnot_Z _ (Or.inl rfl))
      · simp
    · rw [hA0, hB0]; simpa using hcell 0 0
    · rw [hA0, hB1]; simpa using hcell 0 1
    · rw [hB_u]; split_ifs with h
      · exact absurd h.2 (hnot_Z _ (Or.inr rfl))
      · simp [probReal_univ]
  · rcases measurableSet_of_rvSigma_zero_one hZ01 hB with hB_e | hB0 | hB1 | hB_u
    · rw [hB_e]; split_ifs with h
      · exact absurd h.2 (hnot_Z _ (Or.inl rfl))
      · simp
    · rw [hA1, hB0]; simpa using hcell 1 0
    · rw [hA1, hB1]; simpa using hcell 1 1
    · rw [hB_u]; split_ifs with h
      · exact absurd h.2 (hnot_Z _ (Or.inr rfl))
      · simp [probReal_univ]
  · rw [hA_u]; split_ifs with h
    · exact absurd h.1 (hnot_Y _ (Or.inr rfl))
    · simp [probReal_univ]

/-- Strong mixing dependence `alphaDep (rvSigma Y) (rvSigma Z) P` for `{0, 1}`-valued
random variables with joint probability matrix `jointProbMatrix ε θ`. -/
theorem alphaDep_rvSigma_eq_of_jointProbMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {Y Z : Ω → ℝ}
    (hYm : Measurable Y) (hZm : Measurable Z)
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hjoint : ∀ i j : Fin 2,
      P.real {ω | Y ω = (i : ℝ) ∧ Z ω = (j : ℝ)} = jointProbMatrix ε θ i j) :
    alphaDep (rvSigma Y) (rvSigma Z) P = (1 - ε) * ε * θ := by
  have h1ε : 0 < 1 - ε := by linarith [hε.2]
  have hpos : 0 ≤ (1 - ε) * ε * θ := mul_nonneg (mul_nonneg h1ε.le hε.1.le) hθ.1.le
  refine le_antisymm ?_ ?_
  · rw [alphaDep_le_iff]
    intro A B hA hB
    rw [abs_inter_sub_mul_rvSigma_cases hε hθ hYm hZm hY01 hZ01 hjoint hA hB]
    split_ifs <;> linarith
  · have h00 : |P.real ({ω | Y ω = 0} ∩ {ω | Z ω = 0}) -
        P.real {ω | Y ω = 0} * P.real {ω | Z ω = 0}| = (1 - ε) * ε * θ := by
      simpa using abs_inter_sub_mul_of_jointProbMatrix hε hθ hYm hZm hY01 hZ01 hjoint 0 0
    have hA0 : MeasurableSet[rvSigma Y] {ω | Y ω = 0} :=
      ⟨{0}, measurableSet_singleton 0, rfl⟩
    have hB0 : MeasurableSet[rvSigma Z] {ω | Z ω = 0} :=
      ⟨{0}, measurableSet_singleton 0, rfl⟩
    exact h00 ▸ le_alphaDep (P := P) hA0 hB0

/-- Lower bound `ε * θ / 2 ≤ alphaDep (rvSigma Y) (rvSigma Z) P` under `ε ∈ (0, 1 / 2]` and
`θ ∈ (0, 1)`. -/
theorem le_alphaDep_rvSigma_of_jointProbMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {Y Z : Ω → ℝ}
    (hYm : Measurable Y) (hZm : Measurable Z)
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hjoint : ∀ i j : Fin 2,
      P.real {ω | Y ω = (i : ℝ) ∧ Z ω = (j : ℝ)} = jointProbMatrix ε θ i j) :
    ε * θ / 2 ≤ alphaDep (rvSigma Y) (rvSigma Z) P := by
  rw [alphaDep_rvSigma_eq_of_jointProbMatrix hε hθ hYm hZm hY01 hZ01 hjoint]
  have h12 : 1 / 2 ≤ 1 - ε := by linarith [hε.2]
  have hmul := mul_le_mul_of_nonneg_right h12 (mul_nonneg hε.1.le hθ.1.le)
  linarith

/-- Absolute regularity dependence `betaDep (rvSigma Y) (rvSigma Z) P` for `{0, 1}`-valued
random variables with joint probability matrix `jointProbMatrix ε θ`. -/
theorem betaDep_rvSigma_eq_of_jointProbMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {Y Z : Ω → ℝ}
    (hYm : Measurable Y) (hZm : Measurable Z)
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hjoint : ∀ i j : Fin 2,
      P.real {ω | Y ω = (i : ℝ) ∧ Z ω = (j : ℝ)} = jointProbMatrix ε θ i j) :
    betaDep (rvSigma Y) (rvSigma Z) P = 2 * (1 - ε) * ε * θ := by
  classical
  have h1ε : 0 < 1 - ε := by linarith [hε.2]
  have hpos : 0 ≤ (1 - ε) * ε * θ := mul_nonneg (mul_nonneg h1ε.le hε.1.le) hθ.1.le
  have hmarg := marginals_of_jointProbMatrix hYm hZm hY01 hZ01 hjoint
  have hY0_ne : {ω | Y ω = 0}.Nonempty := nonempty_of_measureReal_ne_zero (by linarith [hmarg.1])
  have hY1_ne : {ω | Y ω = 1}.Nonempty :=
    nonempty_of_measureReal_ne_zero (by linarith [hmarg.2.2.1, hε.1])
  have hZ0_ne : {ω | Z ω = 0}.Nonempty := nonempty_of_measureReal_ne_zero (by linarith [hmarg.2.1])
  have hZ1_ne : {ω | Z ω = 1}.Nonempty :=
    nonempty_of_measureReal_ne_zero (by linarith [hmarg.2.2.2, hε.1])
  refine le_antisymm ?_ ?_
  · rw [betaDep_le_iff (rvSigma_le hYm) (rvSigma_le hZm)]
    intro I J _ _ A B hA hB
    have hcard_le_one : ∀ {k : ℕ} (C : Fin k → Set Ω) (S : Set Ω),
        Pairwise (Disjoint on C) → S.Nonempty →
        (Finset.univ.filter fun i : Fin k ↦ C i = S).card ≤ 1 := by
      intro k C S hdisj hSne
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      by_contra hne
      rcases hSne with ⟨ω, hω⟩
      exact Set.disjoint_left.mp (hdisj hne) (h1 ▸ hω) (h2 ▸ hω)
    let fA := Finset.univ.filter fun i : Fin I ↦ A i = {ω | Y ω = 0} ∨ A i = {ω | Y ω = 1}
    let fB := Finset.univ.filter fun j : Fin J ↦ B j = {ω | Z ω = 0} ∨ B j = {ω | Z ω = 1}
    have hfA_card : fA.card ≤ 2 := by
      have hsub : fA ⊆ (Finset.univ.filter fun i : Fin I ↦ A i = {ω | Y ω = 0}) ∪
          (Finset.univ.filter fun i : Fin I ↦ A i = {ω | Y ω = 1}) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, fA] at hi ⊢
        exact hi
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (add_le_add (hcard_le_one A {ω | Y ω = 0} hA.2.1 hY0_ne)
          (hcard_le_one A {ω | Y ω = 1} hA.2.1 hY1_ne)))
    have hfB_card : fB.card ≤ 2 := by
      have hsub : fB ⊆ (Finset.univ.filter fun j : Fin J ↦ B j = {ω | Z ω = 0}) ∪
          (Finset.univ.filter fun j : Fin J ↦ B j = {ω | Z ω = 1}) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, fB] at hj ⊢
        exact hj
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (add_le_add (hcard_le_one B {ω | Z ω = 0} hB.2.1 hZ0_ne)
          (hcard_le_one B {ω | Z ω = 1} hB.2.1 hZ1_ne)))
    have hsum_eq : ∑ i : Fin I, ∑ j : Fin J,
        |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)| =
        ((fA.card * fB.card : ℕ) : ℝ) * ((1 - ε) * ε * θ) := by
      have hterm : ∀ i j,
          |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)| =
            (if i ∈ fA then (1 : ℝ) else 0) *
              ((if j ∈ fB then (1 : ℝ) else 0) * ((1 - ε) * ε * θ)) := fun i j ↦ by
        rw [abs_inter_sub_mul_rvSigma_cases hε hθ hYm hZm hY01 hZ01 hjoint (hA.1 i) (hB.1 j)]
        by_cases hi : A i = {ω | Y ω = 0} ∨ A i = {ω | Y ω = 1} <;>
          by_cases hj : B j = {ω | Z ω = 0} ∨ B j = {ω | Z ω = 1}
        · have hi' : i ∈ fA := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          have hj' : j ∈ fB := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          simp [hi, hj, hi', hj']
        · have hi' : i ∈ fA := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          have hj' : j ∉ fB := fun h ↦ hj (Finset.mem_filter.mp h).2
          simp [hi, hj, hi', hj']
        · have hi' : i ∉ fA := fun h ↦ hi (Finset.mem_filter.mp h).2
          have hj' : j ∈ fB := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          simp [hi, hj, hi', hj']
        · have hi' : i ∉ fA := fun h ↦ hi (Finset.mem_filter.mp h).2
          have hj' : j ∉ fB := fun h ↦ hj (Finset.mem_filter.mp h).2
          simp [hi, hj, hi', hj']
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      push_cast
      ring
    rw [hsum_eq]
    have hcard_le : ((fA.card * fB.card : ℕ) : ℝ) ≤ 4 := by
      exact_mod_cast Nat.mul_le_mul hfA_card hfB_card
    nlinarith [mul_le_mul_of_nonneg_right hcard_le hpos]
  · let A : Fin 2 → Set Ω := ![{ω | Y ω = 0}, {ω | Y ω = 1}]
    let B : Fin 2 → Set Ω := ![{ω | Z ω = 0}, {ω | Z ω = 1}]
    have hA : IsFiniteMeasurablePartition (rvSigma Y) A := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
      · rcases fin_two_eq i with rfl | rfl
        · exact ⟨{0}, measurableSet_singleton 0, rfl⟩
        · exact ⟨{1}, measurableSet_singleton 1, rfl⟩
      · rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq j with rfl | rfl
        · exact absurd rfl hij
        · exact setOf_eq_zero_disjoint_one Y
        · exact (setOf_eq_zero_disjoint_one Y).symm
        · exact absurd rfl hij
      · rw [← setOf_eq_zero_union_one hY01]
        ext ω; simp [A, Fin.exists_fin_two]
    have hB : IsFiniteMeasurablePartition (rvSigma Z) B := by
      refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
      · rcases fin_two_eq j with rfl | rfl
        · exact ⟨{0}, measurableSet_singleton 0, rfl⟩
        · exact ⟨{1}, measurableSet_singleton 1, rfl⟩
      · rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq j with rfl | rfl
        · exact absurd rfl hij
        · exact setOf_eq_zero_disjoint_one Z
        · exact (setOf_eq_zero_disjoint_one Z).symm
        · exact absurd rfl hij
      · rw [← setOf_eq_zero_union_one hZ01]
        ext ω; simp [B, Fin.exists_fin_two]
    have hle := le_betaDep (P := P) (rvSigma_le hYm) (rvSigma_le hZm)
      (by norm_num : 0 < 2) (by norm_num : 0 < 2) hA hB
    have hcalc : (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
        |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)| = 2 * (1 - ε) * ε * θ := by
      have hterm : ∀ i j : Fin 2,
          |P.real (A i ∩ B j) - P.real (A i) * P.real (B j)| = (1 - ε) * ε * θ := by
        intro i j
        have hAB := abs_inter_sub_mul_of_jointProbMatrix hε hθ hYm hZm hY01 hZ01 hjoint i j
        rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq j with rfl | rfl <;>
          simpa [A, B] using hAB
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    linarith

/-- Upper bound `betaDep (rvSigma Y) (rvSigma Z) P ≤ 2 * ε * θ` under `ε ∈ (0, 1 / 2]` and
`θ ∈ (0, 1)`. -/
theorem betaDep_rvSigma_le_of_jointProbMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {Y Z : Ω → ℝ}
    (hYm : Measurable Y) (hZm : Measurable Z)
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hjoint : ∀ i j : Fin 2,
      P.real {ω | Y ω = (i : ℝ) ∧ Z ω = (j : ℝ)} = jointProbMatrix ε θ i j) :
    betaDep (rvSigma Y) (rvSigma Z) P ≤ 2 * ε * θ := by
  rw [betaDep_rvSigma_eq_of_jointProbMatrix hε hθ hYm hZm hY01 hZ01 hjoint]
  have h1le : 1 - ε ≤ 1 := by linarith [hε.1]
  have h2εθ : 0 ≤ 2 * ε * θ := by positivity [hε.1.le, hθ.1.le]
  calc
    2 * (1 - ε) * ε * θ = (1 - ε) * (2 * ε * θ) := by ring
    _ ≤ 1 * (2 * ε * θ) := mul_le_mul_of_nonneg_right h1le h2εθ
    _ = 2 * ε * θ := one_mul _

end Lemma22

/-! ### 3. Lemma 2.3: Joint Law from Marginal and One-Step Transition Matrix -/

section Lemma23

/-- If `V` has marginal distribution `(1 - ε, ε)` and conditional transitions
`P(W = j | V = i) = transProbMatrix ε θ i j`, then `(V, W)` has joint probability matrix
`jointProbMatrix ε θ`. -/
theorem jointProbMatrix_eq_of_transProbMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) {V W : Ω → ℝ}
    (hVmarg : P.real {ω | V ω = 0} = 1 - ε ∧ P.real {ω | V ω = 1} = ε)
    (htrans : ∀ i j : Fin 2,
      P.real {ω | V ω = (i : ℝ) ∧ W ω = (j : ℝ)} / P.real {ω | V ω = (i : ℝ)} =
        transProbMatrix ε θ i j) :
    ∀ i j : Fin 2,
      P.real {ω | V ω = (i : ℝ) ∧ W ω = (j : ℝ)} = jointProbMatrix ε θ i j := by
  intro i j
  have hVne : P.real {ω | V ω = (i : ℝ)} ≠ 0 := by
    rcases fin_two_eq i with rfl | rfl
    · simpa [hVmarg.1] using (show 1 - ε ≠ 0 by linarith [hε.2])
    · simpa [hVmarg.2] using hε.1.ne'
  have hmul : P.real {ω | V ω = (i : ℝ) ∧ W ω = (j : ℝ)} =
      P.real {ω | V ω = (i : ℝ)} * transProbMatrix ε θ i j := by
    rw [← htrans i j, mul_comm, div_mul_cancel₀ _ hVne]
  rw [hmul]
  have hVi : P.real {ω | V ω = (i : ℝ)} = if i = 0 then 1 - ε else ε := by
    rcases fin_two_eq i with rfl | rfl <;> simp [hVmarg.1, hVmarg.2]
  rw [hVi, mul_transProbMatrix_eq_jointProbMatrix]

/-- Under the hypotheses of `jointProbMatrix_eq_of_transProbMatrix`, the second coordinate `W`
also has marginal distribution `(1 - ε, ε)`. -/
theorem snd_marginal_eq_of_transProbMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) {V W : Ω → ℝ}
    (hVm : Measurable V) (hWm : Measurable W)
    (hV01 : ∀ ω, V ω = 0 ∨ V ω = 1) (hW01 : ∀ ω, W ω = 0 ∨ W ω = 1)
    (hVmarg : P.real {ω | V ω = 0} = 1 - ε ∧ P.real {ω | V ω = 1} = ε)
    (htrans : ∀ i j : Fin 2,
      P.real {ω | V ω = (i : ℝ) ∧ W ω = (j : ℝ)} / P.real {ω | V ω = (i : ℝ)} =
        transProbMatrix ε θ i j) :
    P.real {ω | W ω = 0} = 1 - ε ∧ P.real {ω | W ω = 1} = ε := by
  have hjoint := jointProbMatrix_eq_of_transProbMatrix hε hVmarg htrans
  have hmarg := marginals_of_jointProbMatrix hVm hWm hV01 hW01 hjoint
  exact ⟨hmarg.2.1, hmarg.2.2.2⟩

end Lemma23

/-! ### 4. Definition 2.4: Condition $\mathcal{S}(\varepsilon, \theta)$ and Transfer API -/

section Definition24

/-- Condition $\mathcal{S}(\varepsilon, \theta)$ for a $\mathbb{Z}$-indexed real-valued
process `X` under `P`: `X` is a strictly stationary Markov chain taking values in `{0, 1}` with
time-0 marginal `(1 - ε, ε)` and one-step transition matrix `transProbMatrix ε θ`. -/
@[expose]
def SatisfiesCondS {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (ε θ : ℝ) : Prop :=
  IsStrictlyStationary X P ∧ IsMarkovChain X P ∧
    (∀ k : ℤ, ∀ ω : Ω, X k ω = 0 ∨ X k ω = 1) ∧
    (P.real {ω | X 0 ω = 0} = 1 - ε ∧ P.real {ω | X 0 ω = 1} = ε) ∧
    (∀ i j : Fin 2,
      P.real {ω | X 0 ω = (i : ℝ) ∧ X 1 ω = (j : ℝ)} / P.real {ω | X 0 ω = (i : ℝ)} =
        transProbMatrix ε θ i j)

/-- Definitional unfolding of `SatisfiesCondS`. -/
lemma satisfiesCondS_def {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (ε θ : ℝ) :
    SatisfiesCondS X P ε θ ↔
      IsStrictlyStationary X P ∧ IsMarkovChain X P ∧
        (∀ k : ℤ, ∀ ω : Ω, X k ω = 0 ∨ X k ω = 1) ∧
        (P.real {ω | X 0 ω = 0} = 1 - ε ∧ P.real {ω | X 0 ω = 1} = ε) ∧
        (∀ i j : Fin 2,
          P.real {ω | X 0 ω = (i : ℝ) ∧ X 1 ω = (j : ℝ)} / P.real {ω | X 0 ω = (i : ℝ)} =
            transProbMatrix ε θ i j) :=
  Iff.rfl

/-- Characterization of `SatisfiesCondS`. -/
lemma satisfiesCondS_iff {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ} {P : Measure Ω}
    {ε θ : ℝ} :
    SatisfiesCondS X P ε θ ↔
      IsStrictlyStationary X P ∧ IsMarkovChain X P ∧
        (∀ k : ℤ, ∀ ω : Ω, X k ω = 0 ∨ X k ω = 1) ∧
        (P.real {ω | X 0 ω = 0} = 1 - ε ∧ P.real {ω | X 0 ω = 1} = ε) ∧
        (∀ i j : Fin 2,
          P.real {ω | X 0 ω = (i : ℝ) ∧ X 1 ω = (j : ℝ)} / P.real {ω | X 0 ω = (i : ℝ)} =
            transProbMatrix ε θ i j) :=
  Iff.rfl

/-- Strict stationarity extracted from `SatisfiesCondS`. -/
lemma SatisfiesCondS.isStrictlyStationary {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} {ε θ : ℝ} (h : SatisfiesCondS X P ε θ) :
    IsStrictlyStationary X P :=
  h.1

/-- Markov property extracted from `SatisfiesCondS`. -/
lemma SatisfiesCondS.isMarkovChain {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} {ε θ : ℝ} (h : SatisfiesCondS X P ε θ) :
    IsMarkovChain X P :=
  h.2.1

/-- State space `{0, 1}` extracted from `SatisfiesCondS`. -/
lemma SatisfiesCondS.zero_or_one {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} {ε θ : ℝ} (h : SatisfiesCondS X P ε θ) :
    ∀ k : ℤ, ∀ ω : Ω, X k ω = 0 ∨ X k ω = 1 :=
  h.2.2.1

/-- Two-state predicate extracted from `SatisfiesCondS`. -/
lemma SatisfiesCondS.isTwoState {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} {ε θ : ℝ} (h : SatisfiesCondS X P ε θ) :
    IsTwoState X :=
  ⟨0, 1, h.zero_or_one⟩

/-- Countable-state predicate extracted from `SatisfiesCondS`. -/
lemma SatisfiesCondS.isCountableState {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} {ε θ : ℝ} (h : SatisfiesCondS X P ε θ) :
    IsCountableState X :=
  h.isTwoState.isCountableState

/-- Coordinate measurability extracted from `SatisfiesCondS`. -/
lemma SatisfiesCondS.measurable {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} {ε θ : ℝ} (h : SatisfiesCondS X P ε θ) :
    ∀ k : ℤ, Measurable (X k) :=
  h.1.1

/-- Marginal probability at time `0` extracted from `SatisfiesCondS`. -/
lemma SatisfiesCondS.marginal_zero {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} {ε θ : ℝ} (h : SatisfiesCondS X P ε θ) :
    P.real {ω | X 0 ω = 0} = 1 - ε ∧ P.real {ω | X 0 ω = 1} = ε :=
  h.2.2.2.1

/-- One-step transition probabilities extracted from `SatisfiesCondS`. -/
lemma SatisfiesCondS.trans_oneStep {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} {ε θ : ℝ} (h : SatisfiesCondS X P ε θ) :
    ∀ i j : Fin 2,
      P.real {ω | X 0 ω = (i : ℝ) ∧ X 1 ω = (j : ℝ)} / P.real {ω | X 0 ω = (i : ℝ)} =
        transProbMatrix ε θ i j :=
  h.2.2.2.2

/-- Marginal distribution at an arbitrary time `k : ℤ` under `SatisfiesCondS`. -/
lemma SatisfiesCondS.marginal_coord {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    {P : Measure Ω} {ε θ : ℝ} (h : SatisfiesCondS X P ε θ) (k : ℤ) :
    P.real {ω | X k ω = 0} = 1 - ε ∧ P.real {ω | X k ω = 1} = ε := by
  have hid := (h.isStrictlyStationary.identDistrib_coord k 0).map_eq
  have hpre : ∀ (t : ℤ) (c : ℝ), {ω | X t ω = c} = X t ⁻¹' {c} := fun _ _ ↦ rfl
  have heq : ∀ c : ℝ, P.real {ω | X k ω = c} = P.real {ω | X 0 ω = c} := fun c ↦ by
    rw [hpre k c, hpre 0 c, ← MeasureTheory.map_measureReal_apply (h.measurable k)
      (measurableSet_singleton c), hid, MeasureTheory.map_measureReal_apply (h.measurable 0)
      (measurableSet_singleton c)]
  rw [heq 0, heq 1]
  exact h.marginal_zero

private lemma pastSigma_comp_eq {Ω' Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E)
    (f : Ω' → Ω) (t : ℤ) :
    pastSigma (fun k ω' ↦ X k (f ω')) t = (pastSigma X t).comap f := by
  rw [pastSigma_eq_iSup, pastSigma_eq_iSup, MeasurableSpace.comap_iSup]
  refine iSup_congr fun k ↦ ?_
  by_cases hk : k ≤ t
  · simp [hk, rvSigma_def, MeasurableSpace.comap_comp]; rfl
  · simp [hk]

private lemma futureSigma_comp_eq {Ω' Ω E : Type*} [MeasurableSpace E] (X : ℤ → Ω → E)
    (f : Ω' → Ω) (t : ℤ) :
    futureSigma (fun k ω' ↦ X k (f ω')) t = (futureSigma X t).comap f := by
  rw [futureSigma_eq_iSup, futureSigma_eq_iSup, MeasurableSpace.comap_iSup]
  refine iSup_congr fun k ↦ ?_
  by_cases hk : t ≤ k
  · simp [hk, rvSigma_def, MeasurableSpace.comap_comp]; rfl
  · simp [hk]

private lemma rvSigma_comp_eq {Ω' Ω E : Type*} [MeasurableSpace E] (Y : Ω → E) (f : Ω' → Ω) :
    rvSigma (fun ω' ↦ Y (f ω')) = (rvSigma Y).comap f := by
  simp [rvSigma_def, MeasurableSpace.comap_comp]; rfl

/-- Pulling back a Markov chain along a measure-preserving map preserves `IsMarkovChain`. -/
theorem IsMarkovChain.comp_measurePreserving {Ω' Ω E : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Ω] [MeasurableSpace E] {P' : Measure Ω'} {P : Measure Ω}
    {f : Ω' → Ω} (hf : MeasurePreserving f P' P) {X : ℤ → Ω → E}
    (hX : IsMarkovChain X P) [IsFiniteMeasure P] :
    IsMarkovChain (fun k ω' ↦ X k (f ω')) P' := by
  have hP' : IsFiniteMeasure P' := by
    refine ⟨?_⟩
    have h1 := hf.measure_preimage MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ] at h1
    rw [h1]
    exact measure_lt_top P Set.univ
  have hXm : ∀ k : ℤ, Measurable (fun ω' ↦ X k (f ω')) := fun k ↦ (hX.1 k).comp hf.measurable
  refine ⟨hXm, fun t B' hB' ↦ ?_⟩
  rw [futureSigma_comp_eq] at hB'
  rcases hB' with ⟨B, hB, rfl⟩
  have hBm : MeasurableSet B := ProbabilityTheory.futureSigma_le hX.1 t B hB
  let g : Ω → ℝ := P[B.indicator (1 : Ω → ℝ) | rvSigma (X t)]
  have hg_sm : StronglyMeasurable[rvSigma (X t)] g := stronglyMeasurable_condExp
  have hg_int : Integrable g P := integrable_condExp
  have hg_amb : StronglyMeasurable g := hg_sm.mono (rvSigma_le (hX.1 t))
  have hgf_sm : StronglyMeasurable[rvSigma (fun ω' ↦ X t (f ω'))] (g ∘ f) := by
    rw [rvSigma_comp_eq]
    exact hg_sm.comp_measurable (comap_measurable f)
  have hgf_int : Integrable (g ∘ f) P' := by
    rw [← hf.map_eq] at hg_int
    exact (integrable_map_measure hg_amb.aestronglyMeasurable hf.measurable.aemeasurable).mp hg_int
  have hB'_int : Integrable ((f ⁻¹' B).indicator (1 : Ω' → ℝ)) P' :=
    (integrable_const (1 : ℝ)).indicator (hf.measurable hBm)
  have hset : ∀ A' : Set Ω', MeasurableSet[pastSigma (fun k ω' ↦ X k (f ω')) t] A' →
      ∫ ω' in A', (g ∘ f) ω' ∂P' = ∫ ω' in A', (f ⁻¹' B).indicator (1 : Ω' → ℝ) ω' ∂P' := by
    intro A' hA'
    rw [pastSigma_comp_eq] at hA'
    rcases hA' with ⟨A, hA, rfl⟩
    have hAm : MeasurableSet A := ProbabilityTheory.pastSigma_le hX.1 t A hA
    have hL : ∫ ω' in f ⁻¹' A, (g ∘ f) ω' ∂P' = ∫ ω in A, g ω ∂P := by
      change ∫ ω' in f ⁻¹' A, g (f ω') ∂P' = ∫ ω in A, g ω ∂P
      rw [← setIntegral_map hAm hg_amb.aestronglyMeasurable hf.measurable.aemeasurable, hf.map_eq]
    have hM : ∫ ω in A, g ω ∂P = ∫ ω in A, B.indicator (1 : Ω → ℝ) ω ∂P := by
      rw [setIntegral_congr_ae hAm ((hX.2 t B hB).symm.mono fun ω hω _ ↦ hω)]
      exact setIntegral_condExp (ProbabilityTheory.pastSigma_le hX.1 t)
        ((integrable_const 1).indicator hBm) hA
    have hR : ∫ ω in A, B.indicator (1 : Ω → ℝ) ω ∂P =
        ∫ ω' in f ⁻¹' A, (f ⁻¹' B).indicator (1 : Ω' → ℝ) ω' ∂P' := by
      rw [setIntegral_indicator hBm, setIntegral_indicator (hf.measurable hBm)]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one,
        MeasureTheory.measureReal_def]
      rw [← Set.preimage_inter, hf.measure_preimage (hAm.inter hBm).nullMeasurableSet]
    exact hL.trans (hM.trans hR)
  have hpast_le := ProbabilityTheory.pastSigma_le hXm t
  have hrv_le := rvSigma_le (hXm t)
  have hrv_past : rvSigma (fun ω' ↦ X t (f ω')) ≤ pastSigma (fun k ω' ↦ X k (f ω')) t :=
    rvSigma_le_pastSigma (fun k ω' ↦ X k (f ω')) le_rfl
  exact (ae_eq_condExp_of_forall_setIntegral_eq hpast_le hB'_int (fun _ _ _ ↦ hgf_int.integrableOn)
    (fun A' hA' _ ↦ hset A' hA') (hgf_sm.mono hrv_past).aestronglyMeasurable).symm.trans
    (ae_eq_condExp_of_forall_setIntegral_eq hrv_le hB'_int (fun _ _ _ ↦ hgf_int.integrableOn)
      (fun A' hA' _ ↦ hset A' (hrv_past A' hA')) hgf_sm.aestronglyMeasurable)

private lemma isMarkovChain_coord_of_isMarkovChain {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsMarkovChain X P) :
    IsMarkovChain (fun k (x : ℤ → E) ↦ x k) (P.map (fun ω k ↦ X k ω)) := by
  let τ : Ω → (ℤ → E) := fun ω k ↦ X k ω
  have hτ : Measurable τ := Measurable.of_eval hX.1
  let W : ℤ → (ℤ → E) → E := fun k x ↦ x k
  have hWm : ∀ k : ℤ, Measurable (W k) := fun k ↦ measurable_pi_apply k
  refine ⟨hWm, fun t B₀ hB₀ ↦ ?_⟩
  have hB₀m : MeasurableSet B₀ := ProbabilityTheory.futureSigma_le hWm t B₀ hB₀
  have hB : MeasurableSet[futureSigma X t] (τ ⁻¹' B₀) := by
    rw [show futureSigma X t = (futureSigma W t).comap τ from futureSigma_comp_eq W τ t]
    exact ⟨B₀, hB₀, rfl⟩
  obtain ⟨h, hh_meas, hh_eq⟩ := Measurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (m := rvSigma (X t))
      (f := (τ ⁻¹' B₀).indicator (1 : Ω → ℝ)) (μ := P)).measurable
  let g₀ : (ℤ → E) → ℝ := h ∘ W t
  have hg₀_sm : StronglyMeasurable[rvSigma (W t)] g₀ :=
    (hh_meas.comp (measurable_rvSigma (W t))).stronglyMeasurable
  have hg₀_am : AEStronglyMeasurable g₀ (P.map τ) :=
    (hh_meas.comp (hWm t)).aestronglyMeasurable
  have hg₀_int : Integrable g₀ (P.map τ) := by
    refine (integrable_map_measure hg₀_am hτ.aemeasurable).mpr ?_
    have heq : (g₀ ∘ τ) = P[(τ ⁻¹' B₀).indicator (1 : Ω → ℝ) | rvSigma (X t)] := by
      ext ω; exact (congrFun hh_eq ω).symm
    change Integrable (g₀ ∘ τ) P
    rw [heq]
    exact integrable_condExp
  have hB₀_int : Integrable (B₀.indicator (1 : (ℤ → E) → ℝ)) (P.map τ) :=
    (integrable_const (1 : ℝ)).indicator hB₀m
  have hset : ∀ A₀ : Set (ℤ → E), MeasurableSet[pastSigma W t] A₀ →
      ∫ x in A₀, g₀ x ∂(P.map τ) = ∫ x in A₀, B₀.indicator (1 : (ℤ → E) → ℝ) x ∂(P.map τ) := by
    intro A₀ hA₀
    have hA₀m : MeasurableSet A₀ := ProbabilityTheory.pastSigma_le hWm t A₀ hA₀
    have hA : MeasurableSet[pastSigma X t] (τ ⁻¹' A₀) := by
      rw [show pastSigma X t = (pastSigma W t).comap τ from pastSigma_comp_eq W τ t]
      exact ⟨A₀, hA₀, rfl⟩
    have hL : ∫ x in A₀, g₀ x ∂(P.map τ) =
        ∫ ω in τ ⁻¹' A₀, P[(τ ⁻¹' B₀).indicator (1 : Ω → ℝ) | rvSigma (X t)] ω ∂P := by
      rw [setIntegral_map hA₀m hg₀_am hτ.aemeasurable]
      congr 1; ext ω; exact (congrFun hh_eq ω).symm
    have hM : ∫ ω in τ ⁻¹' A₀, P[(τ ⁻¹' B₀).indicator (1 : Ω → ℝ) | rvSigma (X t)] ω ∂P =
        ∫ ω in τ ⁻¹' A₀, (τ ⁻¹' B₀).indicator (1 : Ω → ℝ) ω ∂P := by
      rw [setIntegral_congr_ae (hτ hA₀m) ((hX.2 t (τ ⁻¹' B₀) hB).symm.mono fun ω hω _ ↦ hω)]
      exact setIntegral_condExp (ProbabilityTheory.pastSigma_le hX.1 t)
        ((integrable_const 1).indicator (hτ hB₀m)) hA
    have hR : ∫ ω in τ ⁻¹' A₀, (τ ⁻¹' B₀).indicator (1 : Ω → ℝ) ω ∂P =
        ∫ x in A₀, B₀.indicator (1 : (ℤ → E) → ℝ) x ∂(P.map τ) := by
      rw [setIntegral_indicator (hτ hB₀m), setIntegral_indicator hB₀m]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one,
        MeasureTheory.measureReal_def]
      rw [← Set.preimage_inter, Measure.map_apply hτ (hA₀m.inter hB₀m)]
    exact hL.trans (hM.trans hR)
  have hpast_le := ProbabilityTheory.pastSigma_le hWm t
  have hrv_le := rvSigma_le (hWm t)
  have hrv_past : rvSigma (W t) ≤ pastSigma W t := rvSigma_le_pastSigma W le_rfl
  exact (ae_eq_condExp_of_forall_setIntegral_eq hpast_le hB₀_int (fun _ _ _ ↦ hg₀_int.integrableOn)
    (fun A₀ hA₀ _ ↦ hset A₀ hA₀) (hg₀_sm.mono hrv_past).aestronglyMeasurable).symm.trans
    (ae_eq_condExp_of_forall_setIntegral_eq hrv_le hB₀_int (fun _ _ _ ↦ hg₀_int.integrableOn)
      (fun A₀ hA₀ _ ↦ hset A₀ (hrv_past A₀ hA₀)) hg₀_sm.aestronglyMeasurable)

/-- If `X'` has the same trajectory law as a Markov chain `X`, then `X'` is also a Markov
chain. -/
theorem IsMarkovChain.of_map_traj_eq {Ω' Ω E : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Ω] [MeasurableSpace E] {P' : Measure Ω'} {P : Measure Ω}
    {X' : ℤ → Ω' → E} {X : ℤ → Ω → E} (hX'm : ∀ k : ℤ, Measurable (X' k))
    (hmap : P'.map (fun ω' k ↦ X' k ω') = P.map (fun ω k ↦ X k ω))
    (hX : IsMarkovChain X P) [IsFiniteMeasure P] :
    IsMarkovChain X' P' := by
  have hcoord := isMarkovChain_coord_of_isMarkovChain hX
  have hmp : MeasurePreserving (fun ω' k ↦ X' k ω') P' (P.map (fun ω k ↦ X k ω)) :=
    ⟨Measurable.of_eval hX'm, hmap⟩
  exact hcoord.comp_measurePreserving hmp

/-- Pulling back a process satisfying Condition $\mathcal{S}(\varepsilon, \theta)$ along a
measure-preserving map preserves `SatisfiesCondS`. -/
theorem SatisfiesCondS.comp_measurePreserving {Ω' Ω : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Ω] {P' : Measure Ω'} {P : Measure Ω} [IsFiniteMeasure P] {f : Ω' → Ω}
    (hf : MeasurePreserving f P' P) {X : ℤ → Ω → ℝ} {ε θ : ℝ}
    (h : SatisfiesCondS X P ε θ) :
    SatisfiesCondS (fun k ω' ↦ X k (f ω')) P' ε θ := by
  refine ⟨?_, h.isMarkovChain.comp_measurePreserving hf, fun k ω' ↦ h.zero_or_one k (f ω'), ?_, ?_⟩
  · rw [isStrictlyStationary_iff_map_shift]
    refine ⟨fun k ↦ (h.measurable k).comp hf.measurable, fun s ↦ ?_⟩
    have htraj : ∀ r : ℤ, (fun ω' k ↦ X (k + r) (f ω')) = (fun ω k ↦ X (k + r) ω) ∘ f :=
      fun _ ↦ rfl
    rw [htraj s, ← Measure.map_map (Measurable.of_eval fun k ↦ h.measurable (k + s)) hf.measurable,
      hf.map_eq, (isStrictlyStationary_iff_map_shift.mp h.isStrictlyStationary).2 s,
      ← hf.map_eq, Measure.map_map (Measurable.of_eval fun k ↦ h.measurable k) hf.measurable]
    rfl
  · have hmeas : ∀ c : ℝ, P'.real {ω' | X 0 (f ω') = c} = P.real {ω | X 0 ω = c} := fun c ↦ by
      have hm : MeasurableSet {ω | X 0 ω = c} := h.measurable 0 (measurableSet_singleton c)
      rw [MeasureTheory.measureReal_def,
        show {ω' | X 0 (f ω') = c} = f ⁻¹' {ω | X 0 ω = c} from rfl,
        hf.measure_preimage hm.nullMeasurableSet]
      rfl
    rw [hmeas 0, hmeas 1]
    exact h.marginal_zero
  · intro i j
    have hm1 : MeasurableSet {ω | X 0 ω = (i : ℝ) ∧ X 1 ω = (j : ℝ)} :=
      (h.measurable 0 (measurableSet_singleton _)).inter
        (h.measurable 1 (measurableSet_singleton _))
    have hm0 : MeasurableSet {ω | X 0 ω = (i : ℝ)} := h.measurable 0 (measurableSet_singleton _)
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      show {ω' | X 0 (f ω') = (i : ℝ) ∧ X 1 (f ω') = (j : ℝ)} =
        f ⁻¹' {ω | X 0 ω = (i : ℝ) ∧ X 1 ω = (j : ℝ)} from rfl,
      show {ω' | X 0 (f ω') = (i : ℝ)} = f ⁻¹' {ω | X 0 ω = (i : ℝ)} from rfl,
      hf.measure_preimage hm1.nullMeasurableSet, hf.measure_preimage hm0.nullMeasurableSet]
    exact h.trans_oneStep i j

/-- If a `{0, 1}`-valued measurable process `X'` has the same trajectory law as a process `X`
satisfying Condition $\mathcal{S}(\varepsilon, \theta)$, then `X'` also satisfies
`SatisfiesCondS X' P' ε θ`. -/
theorem SatisfiesCondS.of_map_traj_eq {Ω' Ω : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Ω] {P' : Measure Ω'} {P : Measure Ω} [IsFiniteMeasure P]
    {X' : ℤ → Ω' → ℝ} {X : ℤ → Ω → ℝ} {ε θ : ℝ}
    (hX'm : ∀ k : ℤ, Measurable (X' k))
    (hX'01 : ∀ k : ℤ, ∀ ω' : Ω', X' k ω' = 0 ∨ X' k ω' = 1)
    (hmap : P'.map (fun ω' k ↦ X' k ω') = P.map (fun ω k ↦ X k ω))
    (h : SatisfiesCondS X P ε θ) :
    SatisfiesCondS X' P' ε θ := by
  let τ : Ω → (ℤ → ℝ) := fun ω k ↦ X k ω
  let τ' : Ω' → (ℤ → ℝ) := fun ω' k ↦ X' k ω'
  have hτ : Measurable τ := Measurable.of_eval h.measurable
  have hτ' : Measurable τ' := Measurable.of_eval hX'm
  refine ⟨?_, h.isMarkovChain.of_map_traj_eq hX'm hmap, hX'01, ?_, ?_⟩
  · rw [isStrictlyStationary_iff_map_shift]
    refine ⟨hX'm, fun s ↦ ?_⟩
    let sh : (ℤ → ℝ) → (ℤ → ℝ) := fun x k ↦ x (k + s)
    have hsh : Measurable sh := Measurable.of_eval fun k ↦ measurable_pi_apply (k + s)
    have hc' : (fun ω' k ↦ X' (k + s) ω') = sh ∘ τ' := rfl
    have hc : (fun ω k ↦ X (k + s) ω) = sh ∘ τ := rfl
    rw [hc', ← Measure.map_map hsh hτ', hmap, Measure.map_map hsh hτ, ← hc,
      (isStrictlyStationary_iff_map_shift.mp h.isStrictlyStationary).2 s, ← hmap]
  · have hm : ∀ c : ℝ, P'.real {ω' | X' 0 ω' = c} = P.real {ω | X 0 ω = c} := fun c ↦ by
      have hs : MeasurableSet {x : ℤ → ℝ | x 0 = c} :=
        (measurableSet_singleton c).preimage (measurable_pi_apply (0 : ℤ))
      have h1 : P'.real {ω' | X' 0 ω' = c} = (P'.map τ').real {x : ℤ → ℝ | x 0 = c} :=
        (MeasureTheory.map_measureReal_apply hτ' hs).symm
      have h2 : P.real {ω | X 0 ω = c} = (P.map τ).real {x : ℤ → ℝ | x 0 = c} :=
        (MeasureTheory.map_measureReal_apply hτ hs).symm
      rw [h1, hmap, ← h2]
    rw [hm 0, hm 1]
    exact h.marginal_zero
  · intro i j
    have hp1 : P'.real {ω' | X' 0 ω' = (i : ℝ) ∧ X' 1 ω' = (j : ℝ)} =
        P.real {ω | X 0 ω = (i : ℝ) ∧ X 1 ω = (j : ℝ)} := by
      have hs : MeasurableSet {x : ℤ → ℝ | x 0 = (i : ℝ) ∧ x 1 = (j : ℝ)} :=
        ((measurableSet_singleton _).preimage (measurable_pi_apply (0 : ℤ))).inter
          ((measurableSet_singleton _).preimage (measurable_pi_apply (1 : ℤ)))
      have hL : P'.real {ω' | X' 0 ω' = (i : ℝ) ∧ X' 1 ω' = (j : ℝ)} =
          (P'.map τ').real {x : ℤ → ℝ | x 0 = (i : ℝ) ∧ x 1 = (j : ℝ)} :=
        (MeasureTheory.map_measureReal_apply hτ' hs).symm
      have hR : P.real {ω | X 0 ω = (i : ℝ) ∧ X 1 ω = (j : ℝ)} =
          (P.map τ).real {x : ℤ → ℝ | x 0 = (i : ℝ) ∧ x 1 = (j : ℝ)} :=
        (MeasureTheory.map_measureReal_apply hτ hs).symm
      rw [hL, hmap, ← hR]
    have hp0 : P'.real {ω' | X' 0 ω' = (i : ℝ)} = P.real {ω | X 0 ω = (i : ℝ)} := by
      have hs : MeasurableSet {x : ℤ → ℝ | x 0 = (i : ℝ)} :=
        (measurableSet_singleton _).preimage (measurable_pi_apply (0 : ℤ))
      have hL : P'.real {ω' | X' 0 ω' = (i : ℝ)} =
          (P'.map τ').real {x : ℤ → ℝ | x 0 = (i : ℝ)} :=
        (MeasureTheory.map_measureReal_apply hτ' hs).symm
      have hR : P.real {ω | X 0 ω = (i : ℝ)} = (P.map τ).real {x : ℤ → ℝ | x 0 = (i : ℝ)} :=
        (MeasureTheory.map_measureReal_apply hτ hs).symm
      rw [hL, hmap, ← hR]
    rw [hp1, hp0]
    exact h.trans_oneStep i j

end Definition24

end Papers.arxiv_2210_00355
