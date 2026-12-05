module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farrukh Mukhamedov, Otabek Khakimov, Izzat
   Qaralleh, "On $\exp(Der(E))$ of nilpotent evolution algebras", arXiv:2207.02684,
   https://arxiv.org/abs/2207.02684. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02684.Automorphisms
public import Papers.arxiv_2207_02684.Derivations
public import Papers.arxiv_2207_02684.NormedAlgebra

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Description of `exp(Der(E))` and Linear Differential Equations

Formalization of Proposition 4.4 and Example 1 from
*On $\exp(\mathrm{Der}(E))$ of nilpotent evolution algebras* (`arXiv:2207.02684`) by Farrukh
Mukhamedov, Otabek Khakimov, and Izzat Qaralleh, in Lean with standard axioms.

## Main declarations

- **Case (i) (`I_A ≠ ∅`) exponential normal form**:
  `expDerMatCaseOne`, `expDerMatCaseOne_def`, `expDerMatCaseOne_apply`,
  `expDerMatCaseOne_zero`, `expDerMatCaseOne_eq_one_add`, `expDerMatCaseOne_mul`,
  `exp_derMatCaseOne`, `mem_expDerSet_iff_caseOne`
- **Rescaled top-right factor and Case (ii) (`I_A = ∅`) exponential normal form**:
  `expDerScaleFactor`, `expDerScaleFactor_def`, `expDerScaleFactor_zero`,
  `expDerScaleFactor_of_ne_zero`, `expDerScaleFactor_mul_denom`,
  `expDerScaleFactor_real_ne_zero`, `expDerMatCaseTwo`, `expDerMatCaseTwo_def`,
  `expDerMatCaseTwo_apply`, `expDerMatCaseTwo_diag`, `expDerMatCaseTwo_topRight`,
  `expDerMatCaseTwo_lastCol`, `expDerMatCaseTwo_zero`, `exp_derMatCaseTwo`,
  `autRowMatrix_expAut_derivationEquivCaseTwo`, `mem_expDerSet_iff_caseTwo_rclike`,
  `mem_expDerSet_iff_caseTwo_real`
- **Complex counterexample to surjectivity of `(α, β) ↦ exp(d(α, β))` in Case (ii)**:
  `not_mem_expDerSet_caseTwo_complex_counterexample`
- **Exact coordinate trajectories for `ẋ = D x` (Example 1)**:
  `expAut_smul_derivationEquivCaseOne_coord`, `expAut_smul_derivationEquivCaseTwo_coord`

## Source correspondence

- `main.tex` (`arXiv:2207.02684`, Section 4):
  - Proposition 4.4: `expDerMatCaseOne`, `mem_expDerSet_iff_caseOne`,
    `expDerScaleFactor`, `expDerMatCaseTwo`, `exp_derMatCaseTwo`,
    `mem_expDerSet_iff_caseTwo_rclike`, `mem_expDerSet_iff_caseTwo_real`,
    `not_mem_expDerSet_caseTwo_complex_counterexample`.
  - Example 1: `expAut_smul_derivationEquivCaseOne_coord`,
    `expAut_smul_derivationEquivCaseTwo_coord`.

## Formalization Notes

- Proposition 4.4(ii) asserts that `(e^{2^{n-1}α} - e^α) / ((2^{n-1}-1)α) * β`
  attains every value in `𝕜` as `β` varies. This holds over `ℝ` (`mem_expDerSet_iff_caseTwo_real`),
  but fails over `ℂ` when `n ≥ 3` and `α = 2πi / (2^{n-1} - 1)`, where `e^{2^{n-1}α} = e^α`
  forces the `(1, n)`-entry of `e^d` to vanish (`not_mem_expDerSet_caseTwo_complex_counterexample`).
- Example 1 omits the basis vectors `e_i, e_n` and the top-right derivation
  parameter `β` in the display formula for `x(t)` (`expAut_smul_derivationEquivCaseTwo_coord`).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2207_02684

/-! ### 1. Case (i) (`I_A ≠ ∅`) exponential normal form -/

section CaseOneExp

/-- Normal-form matrix `I + derMatCaseOne n β` of `exp(d)` in Case (i) (`I_A ≠ ∅`). -/
noncomputable def expDerMatCaseOne (n : ℕ) {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (β : 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.val = 0 ∧ j.val = n - 1 then β else 0

/-- Definitional unfolding of `expDerMatCaseOne`. -/
theorem expDerMatCaseOne_def (n : ℕ) {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (β : 𝕜) :
    expDerMatCaseOne n β =
      Matrix.of fun i j ↦ if i = j then 1 else if i.val = 0 ∧ j.val = n - 1 then β else 0 := rfl

/-- Entrywise evaluation of `expDerMatCaseOne`. -/
@[simp, grind =] theorem expDerMatCaseOne_apply (n : ℕ) {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    (β : 𝕜) (i j : Fin n) :
    expDerMatCaseOne n β i j =
      if i = j then 1 else if i.val = 0 ∧ j.val = n - 1 then β else 0 := rfl

/-- `expDerMatCaseOne n 0` is the identity matrix `1`. -/
@[simp] theorem expDerMatCaseOne_zero (n : ℕ) {𝕜 : Type*} [Zero 𝕜] [One 𝕜] :
    expDerMatCaseOne n (0 : 𝕜) = 1 := by
  ext i j; simp only [expDerMatCaseOne_apply, Matrix.one_apply]; split_ifs <;> rfl

/-- For `2 ≤ n`, `expDerMatCaseOne n β = 1 + derMatCaseOne n β`. -/
theorem expDerMatCaseOne_eq_one_add {n : ℕ} {𝕜 : Type*} [NonAssocSemiring 𝕜] (hn : 2 ≤ n)
    (β : 𝕜) : expDerMatCaseOne n β = 1 + derMatCaseOne n β := by
  ext i j
  simp only [expDerMatCaseOne_apply, Matrix.add_apply, Matrix.one_apply, derMatCaseOne_apply]
  split_ifs with hij h0n
  · subst hij; exfalso; omega
  · simp
  · simp
  · simp

/-- Multiplicative law for `expDerMatCaseOne` when `2 ≤ n`:
`expDerMatCaseOne n β₁ * expDerMatCaseOne n β₂ = expDerMatCaseOne n (β₁ + β₂)`. -/
theorem expDerMatCaseOne_mul {n : ℕ} {𝕜 : Type*} [Semiring 𝕜] (hn : 2 ≤ n) (β₁ β₂ : 𝕜) :
    expDerMatCaseOne n β₁ * expDerMatCaseOne n β₂ = expDerMatCaseOne n (β₁ + β₂) := by
  rw [expDerMatCaseOne_eq_one_add hn, expDerMatCaseOne_eq_one_add hn,
    expDerMatCaseOne_eq_one_add hn, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul]
  have hsq : derMatCaseOne n β₁ * derMatCaseOne n β₂ = 0 := by
    ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [derMatCaseOne_apply]; split_ifs <;> [omega; exact mul_zero _; exact zero_mul _;
      exact zero_mul _]
  rw [hsq, add_zero, add_assoc, derMatCaseOne_add, add_comm β₂ β₁]

/-- Matrix exponential of `derMatCaseOne n β` for `2 ≤ n`. -/
theorem exp_derMatCaseOne {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 2 ≤ n) (β : 𝕜) :
    NormedSpace.exp (derMatCaseOne n β) = expDerMatCaseOne n β := by
  have hsq : (derMatCaseOne n β) ^ 2 = 0 := by
    rw [sq]; exact derMatCaseOne_sq_eq_zero hn β
  have hpow : ∀ m : ℕ, 2 ≤ m → (derMatCaseOne n β) ^ m = 0 := by
    intro m hm; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; rw [pow_add, hsq, mul_zero]
  rw [expDerMatCaseOne_eq_one_add hn]
  ext i j
  have hsum := Matrix.exp_series_hasSum_exp_apply (derMatCaseOne n β) i j
  have hfin : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((derMatCaseOne n β) ^ k) i j)
      ((1 + derMatCaseOne n β) i j) := by
    have h01 : (∑ k ∈ Finset.range 2,
        (k.factorial⁻¹ : ℚ) • ((derMatCaseOne n β) ^ k) i j) =
        (1 + derMatCaseOne n β) i j := by
      simp [Finset.sum_range_succ]
    rw [← h01]
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [hpow k (by omega)]
  exact hsum.unique hfin

/-- **Proposition 4.4(i)**: when `I_A ≠ ∅`, an automorphism `φ : E ≃ₙₐ[𝕜] E`
lies in `exp(Der(E))` if and only if `autRowMatrix b φ = expDerMatCaseOne n β` for some `β : 𝕜`. -/
theorem mem_expDerSet_iff_caseOne {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [FiniteDimensional 𝕜 E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) 𝕜 E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty)
    (φ : E ≃ₙₐ[𝕜] E) :
    φ ∈ expDerSet 𝕜 E ↔ ∃ β : 𝕜, autRowMatrix b φ = expDerMatCaseOne n β := by
  constructor
  · rintro ⟨D, rfl⟩
    obtain ⟨β, hβ⟩ :=
      (mem_derivationLieAlgebra_iff_caseOne hn b hb hA hne (D : Module.End 𝕜 E)).mp D.2
    refine ⟨β, ?_⟩
    rw [autRowMatrix_def, rowMatrix_expAut b D, hβ, exp_derMatCaseOne hn β]
  · rintro ⟨β, hφ⟩
    refine ⟨derivationEquivCaseOne hn b hb hA hne β, autRowMatrix_injective b ?_⟩
    rw [autRowMatrix_def, rowMatrix_expAut b _, rowMatrix_derivationEquivCaseOne,
      exp_derMatCaseOne hn β, hφ]

end CaseOneExp

/-! ### 2. Case (ii) (`I_A = ∅`) exponential normal form -/

section CaseTwoExp

/-- Rescaled top-right coefficient `(exp(2^{n-1} α) - exp(α)) / ((2^{n-1} - 1) α)` (with value `1`
at `α = 0`). -/
noncomputable def expDerScaleFactor (n : ℕ) {𝕜 : Type*} [RCLike 𝕜] (α : 𝕜) : 𝕜 :=
  if α = 0 then 1
  else (NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α) - NormedSpace.exp α) /
    ((((2 ^ (n - 1) : ℕ) : 𝕜) - 1) * α)

/-- Definitional unfolding of `expDerScaleFactor`. -/
theorem expDerScaleFactor_def (n : ℕ) {𝕜 : Type*} [RCLike 𝕜] (α : 𝕜) :
    expDerScaleFactor n α =
      if α = 0 then 1
      else (NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α) - NormedSpace.exp α) /
        ((((2 ^ (n - 1) : ℕ) : 𝕜) - 1) * α) := rfl

/-- `expDerScaleFactor n 0 = 1`. -/
@[simp] theorem expDerScaleFactor_zero (n : ℕ) {𝕜 : Type*} [RCLike 𝕜] :
    expDerScaleFactor n (0 : 𝕜) = 1 := by simp [expDerScaleFactor_def]

/-- Evaluation of `expDerScaleFactor n α` for `α ≠ 0`. -/
theorem expDerScaleFactor_of_ne_zero (n : ℕ) {𝕜 : Type*} [RCLike 𝕜] {α : 𝕜} (hα : α ≠ 0) :
    expDerScaleFactor n α =
      (NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α) - NormedSpace.exp α) /
        ((((2 ^ (n - 1) : ℕ) : 𝕜) - 1) * α) := by
  simp [expDerScaleFactor_def, hα]

/-- Clearing the denominator of `expDerScaleFactor n α` for all `α : 𝕜` whenever `2 ≤ n`. -/
theorem expDerScaleFactor_mul_denom {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 2 ≤ n) (α : 𝕜) :
    expDerScaleFactor n α * ((((2 ^ (n - 1) : ℕ) : 𝕜) - 1) * α) =
      NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α) - NormedSpace.exp α := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [expDerScaleFactor_of_ne_zero n hα]
    have hpow_gt : (1 : ℕ) < 2 ^ (n - 1) := Nat.one_lt_two_pow (by omega)
    have hpow_ne : (((2 ^ (n - 1) : ℕ) : 𝕜) - 1) ≠ 0 := by
      intro h0
      have hcast : ((2 ^ (n - 1) : ℕ) : 𝕜) = ((1 : ℕ) : 𝕜) := by simpa using sub_eq_zero.mp h0
      have hnat : 2 ^ (n - 1) = 1 := Nat.cast_injective (R := 𝕜) hcast
      omega
    exact div_mul_cancel₀ _ (mul_ne_zero hpow_ne hα)

/-- Over `ℝ`, `expDerScaleFactor n α` is nonzero for every `α : ℝ` whenever `2 ≤ n`. -/
theorem expDerScaleFactor_real_ne_zero {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    expDerScaleFactor n α ≠ 0 := by
  by_cases hα : α = 0
  · subst hα; simp
  · intro h0
    have hmul := expDerScaleFactor_mul_denom hn α
    rw [h0, zero_mul, eq_comm, sub_eq_zero, ← Real.exp_eq_exp_ℝ] at hmul
    have harg := Real.exp_injective hmul
    have hpow_gt : (1 : ℕ) < 2 ^ (n - 1) := Nat.one_lt_two_pow (by omega)
    have hpow_ne : (((2 ^ (n - 1) : ℕ) : ℝ) - 1) ≠ 0 := by
      intro hc
      have hcast : ((2 ^ (n - 1) : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by simpa using sub_eq_zero.mp hc
      have hnat : 2 ^ (n - 1) = 1 := Nat.cast_injective (R := ℝ) hcast
      omega
    exact mul_ne_zero hpow_ne hα (by linear_combination harg)

/-- Normal-form matrix of `exp(d)` in Case (ii) (`I_A = ∅`) with parameters `α β : 𝕜`. -/
noncomputable def expDerMatCaseTwo {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (α β : 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦
    if i = j then NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α)
    else if i.val = 0 ∧ j.val = n - 1 then β
    else if h : 1 ≤ i.val ∧ i.val + 1 < n ∧ j.val = n - 1 then
      (NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α) -
        NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α)) *
        A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩
    else 0

/-- Definitional unfolding of `expDerMatCaseTwo`. -/
theorem expDerMatCaseTwo_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (α β : 𝕜) :
    expDerMatCaseTwo A α β = Matrix.of fun i j ↦
      if i = j then NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α)
      else if i.val = 0 ∧ j.val = n - 1 then β
      else if h : 1 ≤ i.val ∧ i.val + 1 < n ∧ j.val = n - 1 then
        (NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α) -
          NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α)) *
          A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩
      else 0 := rfl

/-- Entrywise evaluation of `expDerMatCaseTwo`. -/
@[simp, grind =] theorem expDerMatCaseTwo_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (α β : 𝕜) (i j : Fin n) :
    expDerMatCaseTwo A α β i j =
      if i = j then NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α)
      else if i.val = 0 ∧ j.val = n - 1 then β
      else if h : 1 ≤ i.val ∧ i.val + 1 < n ∧ j.val = n - 1 then
        (NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α) -
          NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α)) *
          A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩
      else 0 := rfl

/-- Diagonal entry of `expDerMatCaseTwo`. -/
theorem expDerMatCaseTwo_diag {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (α β : 𝕜) (i : Fin n) :
    expDerMatCaseTwo A α β i i = NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α) := by
  simp [expDerMatCaseTwo_apply]

/-- Top-right entry `(0, n - 1)` of `expDerMatCaseTwo` for `2 ≤ n`. -/
theorem expDerMatCaseTwo_topRight {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝕜) (α β : 𝕜) :
    expDerMatCaseTwo A α β ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = β := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [expDerMatCaseTwo_apply, hne]

/-- Last-column entry `(i, n - 1)` of `expDerMatCaseTwo` for `1 ≤ i.val` and `i.val + 1 < n`. -/
theorem expDerMatCaseTwo_lastCol {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (α β : 𝕜) {i : Fin n} (hi1 : 1 ≤ i.val) (hi2 : i.val + 1 < n) :
    expDerMatCaseTwo A α β i ⟨n - 1, by omega⟩ =
      (NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α) -
        NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α)) *
        A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
  have hne : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [expDerMatCaseTwo_apply, hne, show i.val ≠ 0 by omega, hi1, hi2]

/-- `expDerMatCaseTwo A 0 0` is the identity matrix `1`. -/
@[simp] theorem expDerMatCaseTwo_zero {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) : expDerMatCaseTwo A 0 0 = 1 := by
  ext i j; simp only [expDerMatCaseTwo_apply, Matrix.one_apply]; split_ifs <;> simp

private def topRightSeq (n : ℕ) {𝕜 : Type*} [CommRing 𝕜] (α : 𝕜) : ℕ → 𝕜
  | 0 => 0
  | m + 1 => α * topRightSeq n α m + (((2 ^ (n - 1) : ℕ) : 𝕜) * α) ^ m

private lemma topRightSeq_mul_denom (n : ℕ) {𝕜 : Type*} [CommRing 𝕜] (α : 𝕜) (m : ℕ) :
    ((((2 ^ (n - 1) : ℕ) : 𝕜) - 1) * α) * topRightSeq n α m =
      (((2 ^ (n - 1) : ℕ) : 𝕜) * α) ^ m - α ^ m := by
  induction m with
  | zero => simp [topRightSeq]
  | succ m ih =>
    simp only [topRightSeq, pow_succ]
    linear_combination α * ih

private lemma topRightSeq_zero_of_two_le (n : ℕ) {𝕜 : Type*} [CommRing 𝕜] {m : ℕ} (hm : 2 ≤ m) :
    topRightSeq n (0 : 𝕜) m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simp [topRightSeq]
  | succ k ih =>
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, topRightSeq, ih (by omega)]
    simp

private lemma derMatCaseTwo_pow_entries {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝕜) (α β : 𝕜) :
    ∀ m : ℕ, 1 ≤ m →
      (∀ i : Fin n, ((derMatCaseTwo A α β) ^ m) i i = (((2 ^ i.val : ℕ) : 𝕜) * α) ^ m) ∧
      (((derMatCaseTwo A α β) ^ m) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
        topRightSeq n α m * β) ∧
      (∀ i : Fin n, 1 ≤ i.val → i.val + 1 < n →
        ((derMatCaseTwo A α β) ^ m) i ⟨n - 1, by omega⟩ =
          ((((2 ^ i.val : ℕ) : 𝕜) * α) ^ m - (((2 ^ (n - 1) : ℕ) : 𝕜) * α) ^ m) *
            A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩) ∧
      (∀ i j : Fin n, i ≠ j → j.val ≠ n - 1 → ((derMatCaseTwo A α β) ^ m) i j = 0) := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    refine ⟨fun i ↦ ?_, ?_, fun i hi1 hi2 ↦ ?_, fun i j hij hjn ↦ ?_⟩
    · rw [zero_add, pow_one, pow_one, derMatCaseTwo_diag]; push_cast; rfl
    · rw [zero_add, pow_one, derMatCaseTwo_topRight hn]; simp [topRightSeq]
    · rw [zero_add, pow_one, pow_one, pow_one, derMatCaseTwo_lastCol A α β hi1 hi2]
      push_cast; ring
    · rw [zero_add, pow_one]; simp [derMatCaseTwo_apply, hij, hjn]
  | succ k ih =>
    obtain ⟨ih_diag, ih_top, ih_last, ih_off⟩ := ih (by omega)
    have hmul : (derMatCaseTwo A α β) ^ (k + 1 + 1) =
        derMatCaseTwo A α β * (derMatCaseTwo A α β) ^ (k + 1) := by
      rw [pow_succ']
    have hdiag : ∀ i : Fin n,
        ((derMatCaseTwo A α β) ^ (k + 1 + 1)) i i = (((2 ^ i.val : ℕ) : 𝕜) * α) ^ (k + 1 + 1) := by
      intro i
      rw [hmul, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [derMatCaseTwo_diag, ih_diag i, pow_succ']; push_cast; ring
      · intro l _ hli
        by_cases hln : l.val = n - 1
        · by_cases hin : i.val = n - 1
          · exact absurd (Fin.ext (by omega)) hli
          · have h0 : ((derMatCaseTwo A α β) ^ (k + 1)) l i = 0 := ih_off l i hli hin
            rw [h0, mul_zero]
        · have h0 : derMatCaseTwo A α β i l = 0 := by
            simp [derMatCaseTwo_apply, hli.symm, hln]
          rw [h0, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
    have htop : ((derMatCaseTwo A α β) ^ (k + 1 + 1)) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
        topRightSeq n α (k + 1 + 1) * β := by
      have h0_ne_last : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [hmul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩)]
      have hrest : (∑ l ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨n - 1, by omega⟩,
          derMatCaseTwo A α β ⟨0, by omega⟩ l *
            ((derMatCaseTwo A α β) ^ (k + 1)) l ⟨n - 1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hln : l.val ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
        have hl0 : (⟨0, by omega⟩ : Fin n) ≠ l :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
        have h0 : derMatCaseTwo A α β ⟨0, by omega⟩ l = 0 := by
          simp [derMatCaseTwo_apply, hl0, hln]
        rw [h0, zero_mul]
      rw [hrest, add_zero, derMatCaseTwo_diag, derMatCaseTwo_topRight hn, ih_top,
        ih_diag ⟨n - 1, by omega⟩]
      conv_rhs => rw [topRightSeq]
      have h0_pow : (2 : 𝕜) ^ (⟨0, by omega⟩ : Fin n).val * α = α := by simp
      rw [h0_pow]
      ring
    have hlast : ∀ i : Fin n, 1 ≤ i.val → i.val + 1 < n →
        ((derMatCaseTwo A α β) ^ (k + 1 + 1)) i ⟨n - 1, by omega⟩ =
          ((((2 ^ i.val : ℕ) : 𝕜) * α) ^ (k + 1 + 1) -
            (((2 ^ (n - 1) : ℕ) : 𝕜) * α) ^ (k + 1 + 1)) *
            A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
      intro i hi1 hi2
      have hi_ne_last : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [hmul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hi_ne_last.symm, Finset.mem_univ _⟩)]
      have hrest : (∑ l ∈ (Finset.univ.erase i).erase ⟨n - 1, by omega⟩,
          derMatCaseTwo A α β i l *
            ((derMatCaseTwo A α β) ^ (k + 1)) l ⟨n - 1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hln : l.val ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
        have hil : i ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
        have h0 : derMatCaseTwo A α β i l = 0 := by simp [derMatCaseTwo_apply, hil, hln]
        rw [h0, zero_mul]
      rw [hrest, add_zero, derMatCaseTwo_diag, derMatCaseTwo_lastCol A α β hi1 hi2,
        ih_last i hi1 hi2, ih_diag ⟨n - 1, by omega⟩]
      dsimp; simp only [pow_succ']; push_cast; ring
    have hoff : ∀ i j : Fin n, i ≠ j → j.val ≠ n - 1 →
        ((derMatCaseTwo A α β) ^ (k + 1 + 1)) i j = 0 := by
      intro i j hij hjn
      rw [hmul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hlj : l = j
      · subst hlj
        have h0 : derMatCaseTwo A α β i l = 0 := by simp [derMatCaseTwo_apply, hij, hjn]
        rw [h0, zero_mul]
      · rw [ih_off l j hlj hjn, mul_zero]
    exact ⟨hdiag, htop, hlast, hoff⟩

/-- **Matrix exponential of `derMatCaseTwo A α β`** (`\eqref{der33}` in Proposition 4.4(ii)):
for `2 ≤ n` and any `α β : 𝕜`,
`NormedSpace.exp (derMatCaseTwo A α β) = expDerMatCaseTwo A α (expDerScaleFactor n α * β)`. -/
theorem exp_derMatCaseTwo {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝕜) (α β : 𝕜) :
    NormedSpace.exp (derMatCaseTwo A α β) =
      expDerMatCaseTwo A α (expDerScaleFactor n α * β) := by
  ext i j
  have hsum := Matrix.exp_series_hasSum_exp_apply (derMatCaseTwo A α β) i j
  rw [expDerMatCaseTwo_apply]
  split_ifs with hij h0n hlast
  · subst hij
    have hexp : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((((2 ^ i.val : ℕ) : 𝕜) * α) ^ k))
        (NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α)) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (((2 ^ i.val : ℕ) : 𝕜) * α)
    have hmatch : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((derMatCaseTwo A α β) ^ k) i i) =
        (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((((2 ^ i.val : ℕ) : 𝕜) * α) ^ k)) := by
      ext k
      cases k with
      | zero => simp
      | succ k => rw [(derMatCaseTwo_pow_entries hn A α β (k + 1) (by omega)).1 i]
    rw [hmatch] at hsum
    exact hsum.unique hexp
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0n.1
    have hjn : j = ⟨n - 1, by omega⟩ := Fin.ext h0n.2
    have h0_ne_last : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hsum' : HasSum (fun k : ℕ ↦
        ((k.factorial⁻¹ : ℚ) • topRightSeq n α k) * β)
        (NormedSpace.exp (derMatCaseTwo A α β) i j) := by
      rw [hi0, hjn] at hsum ⊢
      refine hsum.congr_fun fun k ↦ ?_
      cases k with
      | zero => simp [topRightSeq, h0_ne_last]
      | succ k =>
        rw [(derMatCaseTwo_pow_entries hn A α β (k + 1) (by omega)).2.1, smul_mul_assoc]
    suffices hseq : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • topRightSeq n α k)
        (expDerScaleFactor n α) from hsum'.unique (hseq.mul_right β)
    by_cases hα : α = 0
    · subst hα
      rw [expDerScaleFactor_zero]
      have h01 : (∑ k ∈ Finset.range 2, (k.factorial⁻¹ : ℚ) • topRightSeq n (0 : 𝕜) k) = 1 := by
        simp [Finset.sum_range_succ, topRightSeq]
      rw [← h01]
      refine hasSum_sum_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk2 : 2 ≤ k := by omega
      rw [topRightSeq_zero_of_two_le n hk2, smul_zero]
    · have hpow_gt : (1 : ℕ) < 2 ^ (n - 1) := Nat.one_lt_two_pow (by omega)
      have hpow_ne : (((2 ^ (n - 1) : ℕ) : 𝕜) - 1) ≠ 0 := by
        intro hc
        have hcast : ((2 ^ (n - 1) : ℕ) : 𝕜) = ((1 : ℕ) : 𝕜) := by simpa using sub_eq_zero.mp hc
        have hnat : 2 ^ (n - 1) = 1 := Nat.cast_injective (R := 𝕜) hcast
        omega
      let c : 𝕜 := (((2 ^ (n - 1) : ℕ) : 𝕜) - 1) * α
      have hc : c ≠ 0 := mul_ne_zero hpow_ne hα
      have hexp1 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((((2 ^ (n - 1) : ℕ) : 𝕜) * α) ^ k))
          (NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α)) :=
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (((2 ^ (n - 1) : ℕ) : 𝕜) * α)
      have hexp2 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (α ^ k)) (NormedSpace.exp α) :=
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) α
      have hdiff := hexp1.sub hexp2
      have hscaled := hdiff.const_smul c⁻¹
      have hterm : (fun k : ℕ ↦ c⁻¹ • ((k.factorial⁻¹ : ℚ) • ((((2 ^ (n - 1) : ℕ) : 𝕜) * α) ^ k) -
          (k.factorial⁻¹ : ℚ) • (α ^ k))) =
          (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • topRightSeq n α k) := by
        ext k
        calc c⁻¹ • ((k.factorial⁻¹ : ℚ) • ((((2 ^ (n - 1) : ℕ) : 𝕜) * α) ^ k) -
              (k.factorial⁻¹ : ℚ) • (α ^ k))
            = (k.factorial⁻¹ : ℚ) • (c⁻¹ * ((((2 ^ (n - 1) : ℕ) : 𝕜) * α) ^ k - α ^ k)) := by
              rw [← smul_sub, smul_comm, smul_eq_mul]
          _ = (k.factorial⁻¹ : ℚ) • (c⁻¹ * (c * topRightSeq n α k)) := by
              rw [topRightSeq_mul_denom n α k]
          _ = (k.factorial⁻¹ : ℚ) • topRightSeq n α k := by
              rw [inv_mul_cancel_left₀ hc]
      rw [hterm, smul_eq_mul, inv_mul_eq_div] at hscaled
      simpa [c, expDerScaleFactor_of_ne_zero n hα] using hscaled
  · have hjn : j = ⟨n - 1, by omega⟩ := Fin.ext hlast.2.2
    have hi_ne_last : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    let a : 𝕜 := A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩
    have hsum' : HasSum (fun k : ℕ ↦
        ((k.factorial⁻¹ : ℚ) • ((((2 ^ i.val : ℕ) : 𝕜) * α) ^ k) -
          (k.factorial⁻¹ : ℚ) • ((((2 ^ (n - 1) : ℕ) : 𝕜) * α) ^ k)) * a)
        (NormedSpace.exp (derMatCaseTwo A α β) i j) := by
      rw [hjn] at hsum ⊢
      refine hsum.congr_fun fun k ↦ ?_
      cases k with
      | zero => simp [hi_ne_last]
      | succ k =>
        rw [(derMatCaseTwo_pow_entries hn A α β (k + 1) (by omega)).2.2.1 i hlast.1 hlast.2.1,
          ← smul_sub, smul_mul_assoc]
    have hexp1 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((((2 ^ i.val : ℕ) : 𝕜) * α) ^ k))
        (NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α)) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (((2 ^ i.val : ℕ) : 𝕜) * α)
    have hexp2 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((((2 ^ (n - 1) : ℕ) : 𝕜) * α) ^ k))
        (NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α)) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (((2 ^ (n - 1) : ℕ) : 𝕜) * α)
    exact hsum'.unique ((hexp1.sub hexp2).mul_right a)
  · have hjn : j.val ≠ n - 1 := by
      intro hjn
      by_cases hi0 : i.val = 0
      · exact h0n ⟨hi0, hjn⟩
      · by_cases hi2 : i.val + 1 < n
        · exact hlast ⟨by omega, hi2, hjn⟩
        · exact hij (Fin.ext (by have := i.isLt; omega))
    have hmatch : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((derMatCaseTwo A α β) ^ k) i j) =
        (fun _ : ℕ ↦ (0 : 𝕜)) := by
      ext k
      cases k with
      | zero => simp [hij]
      | succ k =>
        rw [(derMatCaseTwo_pow_entries hn A α β (k + 1) (by omega)).2.2.2 i j hij hjn, smul_zero]
    rw [hmatch] at hsum
    exact hsum.unique hasSum_zero

/-- Explicit row matrix of `expAut 𝕜 (derivationEquivCaseTwo hn b hb hA hemp (α, β))`. -/
theorem autRowMatrix_expAut_derivationEquivCaseTwo {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [FiniteDimensional 𝕜 E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) 𝕜 E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅) (α β : 𝕜) :
    autRowMatrix b (expAut 𝕜 (derivationEquivCaseTwo hn b hb hA hemp (α, β))) =
      expDerMatCaseTwo (EvolutionAlgebra.structureMatrix b) α (expDerScaleFactor n α * β) := by
  rw [autRowMatrix_def, rowMatrix_expAut b _, rowMatrix_derivationEquivCaseTwo,
    exp_derMatCaseTwo hn]

/-- **Proposition 4.4(ii) over `ℂ` / general `RCLike`**: when `I_A = ∅`,
`φ ∈ expDerSet 𝕜 E` if and only if
`autRowMatrix b φ = expDerMatCaseTwo A α (expDerScaleFactor n α * β)` for some `α β : 𝕜`. -/
theorem mem_expDerSet_iff_caseTwo_rclike {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [FiniteDimensional 𝕜 E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) 𝕜 E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅)
    (φ : E ≃ₙₐ[𝕜] E) :
    φ ∈ expDerSet 𝕜 E ↔
      ∃ α β : 𝕜, autRowMatrix b φ =
        expDerMatCaseTwo (EvolutionAlgebra.structureMatrix b) α (expDerScaleFactor n α * β) := by
  constructor
  · rintro ⟨D, rfl⟩
    obtain ⟨α, β, hαβ⟩ :=
      (mem_derivationLieAlgebra_iff_caseTwo hn b hb hA hemp (D : Module.End 𝕜 E)).mp D.2
    refine ⟨α, β, ?_⟩
    rw [autRowMatrix_def, rowMatrix_expAut b D, hαβ, exp_derMatCaseTwo hn]
  · rintro ⟨α, β, hφ⟩
    refine ⟨derivationEquivCaseTwo hn b hb hA hemp (α, β), autRowMatrix_injective b ?_⟩
    rw [autRowMatrix_expAut_derivationEquivCaseTwo hn b hb hA hemp α β, hφ]

/-- **Proposition 4.4(ii) over `ℝ`**: over the real field `ℝ`, since
`expDerScaleFactor n α ≠ 0` for every `α : ℝ`, `φ ∈ expDerSet ℝ E` if and only if
`autRowMatrix b φ = expDerMatCaseTwo (structureMatrix b) α β` for some `α β : ℝ`. -/
theorem mem_expDerSet_iff_caseTwo_real {n : ℕ} {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
    [FiniteDimensional ℝ E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) ℝ E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅)
    (φ : E ≃ₙₐ[ℝ] E) :
    φ ∈ expDerSet ℝ E ↔
      ∃ α β : ℝ, autRowMatrix b φ =
        expDerMatCaseTwo (EvolutionAlgebra.structureMatrix b) α β := by
  rw [mem_expDerSet_iff_caseTwo_rclike hn b hb hA hemp φ]
  constructor
  · rintro ⟨α, β, hφ⟩; exact ⟨α, expDerScaleFactor n α * β, hφ⟩
  · rintro ⟨α, β', hφ⟩
    refine ⟨α, β' / expDerScaleFactor n α, ?_⟩
    rw [mul_div_cancel₀ _ (expDerScaleFactor_real_ne_zero hn α), hφ]

end CaseTwoExp

/-! ### 3. Complex counterexample in Proposition 4.4(ii) -/

section ComplexCounterexample

private lemma isNormalizedMaxNilpMatrix_nilp3 :
    IsNormalizedMaxNilpMatrix (Matrix.of fun i j : Fin 3 ↦
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) then (1 : ℂ) else 0) :=
  ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all,
   fun i hi ↦ by fin_cases i <;> [simp; simp; exact absurd hi (by decide)]⟩

private lemma offSuperdiagSupport_nilp3 :
    offSuperdiagSupport (Matrix.of fun i j : Fin 3 ↦
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) then (1 : ℂ) else 0) = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_offSuperdiagSupport_iff, Finset.notMem_empty, iff_false]
  fin_cases i <;> fin_cases j <;> simp

/-- **Complex counterexample to Proposition 4.4(ii)**: for the 3-dimensional complex nilpotent
evolution algebra with `a_{12} = a_{23} = 1` and `a_{13} = 0` (`I_A = ∅`, `rank A = 2`), the
matrix `expDerMatCaseTwo A (2πi / 3) 1` defines an automorphism `φ` that does **not** belong to
`exp(Der(E))` because every derivation `d` with `e^{α} = e^{2πi/3}` satisfies `e^{4α} = e^{α}`,
forcing the `(1, 3)`-entry of `e^d` to vanish. -/
theorem not_mem_expDerSet_caseTwo_complex_counterexample :
    let A₃ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦
        if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) then 1 else 0
    let α₀ : ℂ := (2 * (Real.pi : ℂ) * Complex.I) / 3
    let φ : EvolutionAlgebra.OfMatrix A₃ ≃ₙₐ[ℂ] EvolutionAlgebra.OfMatrix A₃ :=
      autOfCaseTwo (by omega) (EvolutionAlgebra.stdBasis A₃)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₃)
        (by
          rw [EvolutionAlgebra.structureMatrix_stdBasis]
          exact isNormalizedMaxNilpMatrix_nilp3)
        (by
          rw [EvolutionAlgebra.structureMatrix_stdBasis]
          exact offSuperdiagSupport_nilp3)
        (NormedSpace.exp α₀) 1 (by rw [← Complex.exp_eq_exp_ℂ]; exact Complex.exp_ne_zero α₀)
    have : FiniteDimensional ℂ (EvolutionAlgebra.OfMatrix A₃) :=
      (EvolutionAlgebra.stdBasis A₃).finiteDimensional_of_finite
    autRowMatrix (EvolutionAlgebra.stdBasis A₃) φ = expDerMatCaseTwo A₃ α₀ 1 ∧
      φ ∉ expDerSet ℂ (EvolutionAlgebra.OfMatrix A₃) := by
  intro A₃ α₀ φ
  have hfd : FiniteDimensional ℂ (EvolutionAlgebra.OfMatrix A₃) :=
    (EvolutionAlgebra.stdBasis A₃).finiteDimensional_of_finite
  have hnorm : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix
      (EvolutionAlgebra.stdBasis A₃)) := by
    rw [EvolutionAlgebra.structureMatrix_stdBasis]; exact isNormalizedMaxNilpMatrix_nilp3
  have hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix
      (EvolutionAlgebra.stdBasis A₃)) = ∅ := by
    rw [EvolutionAlgebra.structureMatrix_stdBasis]; exact offSuperdiagSupport_nilp3
  have hrow : autRowMatrix (EvolutionAlgebra.stdBasis A₃) φ = expDerMatCaseTwo A₃ α₀ 1 := by
    rw [autRowMatrix_autOfCaseTwo, EvolutionAlgebra.structureMatrix_stdBasis]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₃, autoMatCaseTwo_apply, expDerMatCaseTwo_apply, ← Complex.exp_eq_exp_ℂ,
        ← Complex.exp_nat_mul]
  refine ⟨hrow, fun hmem ↦ ?_⟩
  rw [mem_expDerSet_iff_caseTwo_rclike (by omega) (EvolutionAlgebra.stdBasis A₃)
    (EvolutionAlgebra.isNaturalBasis_stdBasis A₃) hnorm hemp φ] at hmem
  obtain ⟨α, β, hαβ⟩ := hmem
  rw [hrow, EvolutionAlgebra.structureMatrix_stdBasis] at hαβ
  have h00 := congrFun (congrFun hαβ 0) 0
  have h02 := congrFun (congrFun hαβ 0) 2
  have h02_ne : (0 : Fin 3) ≠ (2 : Fin 3) := by decide
  simp only [expDerMatCaseTwo_apply, pow_zero, Nat.cast_one, one_mul, Fin.val_zero, Fin.val_two,
    ↓reduceIte, h02_ne, and_self] at h00 h02
  have hexp_eq : NormedSpace.exp (((2 ^ 2 : ℕ) : ℂ) * α) = NormedSpace.exp α := by
    have h1 : NormedSpace.exp α = NormedSpace.exp α₀ := h00.symm
    have h4 : NormedSpace.exp (((2 ^ 2 : ℕ) : ℂ) * α) = (NormedSpace.exp α) ^ 4 := by
      rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_nat_mul]
      congr 1
    rw [h4, h1]
    have h4₀ : (NormedSpace.exp α₀) ^ 4 = NormedSpace.exp α₀ := by
      rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_nat_mul]
      have harg : ((4 : ℕ) : ℂ) * α₀ = α₀ + 2 * (Real.pi : ℂ) * Complex.I := by
        dsimp [α₀]; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact h4₀
  have hsf : expDerScaleFactor 3 α = 0 := by
    by_cases hα0 : α = 0
    · subst hα0
      rw [NormedSpace.exp_zero] at h00
      have hcexp : Complex.exp α₀ = 1 := by
        rw [Complex.exp_eq_exp_ℂ]; exact h00
      have hper := Complex.exp_eq_one_iff.mp hcexp
      obtain ⟨m, hm⟩ := hper
      have hre : 2 * Real.pi / 3 = (m : ℝ) * (2 * Real.pi) := by
        have h1 := congrArg Complex.im hm
        simpa [α₀] using h1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hm_eq : ((2 : ℕ) : ℝ) = ((6 * m : ℤ) : ℝ) := by
        push_cast
        have hmul3 : 2 * Real.pi = 6 * (m : ℝ) * Real.pi := by linarith
        exact mul_right_cancel₀ hpi (by linarith)
      have hm_int : (2 : ℤ) = 6 * m := Int.cast_injective (α := ℝ) hm_eq
      omega
    · rw [expDerScaleFactor_of_ne_zero 3 hα0, show 3 - 1 = 2 by omega, hexp_eq, sub_self,
        zero_div]
  rw [hsf, zero_mul] at h02
  exact one_ne_zero h02

end ComplexCounterexample

/-! ### 4. Exact coordinate trajectories for `ẋ = D x` (Example 1) -/

section Example1Coordinates

private lemma finsupp_sum_fin_eval {n : ℕ} {M : Type*} [AddCommMonoid M]
    (s : Finset (Fin n)) (f : Fin n → (Fin n →₀ M)) (j : Fin n) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- **Example 1, Case (i)**: for a derivation `D = derivationEquivCaseOne ... β`
in Case (i) (`I_A ≠ ∅`), the coordinates of `x(t) = exp(t D) x₀` are `x_j(0)` for `j < n - 1`
and `(t * β) * x_0(0) + x_{n - 1}(0)` for `j = n - 1`. -/
theorem expAut_smul_derivationEquivCaseOne_coord {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [FiniteDimensional 𝕜 E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) 𝕜 E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty)
    (β t : 𝕜) (x₀ : E) (j : Fin n) :
    b.repr (expAut 𝕜 (t • derivationEquivCaseOne hn b hb hA hne β) x₀) j =
      if j.val = n - 1 then
        (t * β) * b.repr x₀ ⟨0, by omega⟩ + b.repr x₀ ⟨n - 1, by omega⟩
      else b.repr x₀ j := by
  let D := derivationEquivCaseOne hn b hb hA hne β
  have hsmul : t • D = derivationEquivCaseOne hn b hb hA hne (t * β) := by
    rw [← map_smul, smul_eq_mul]
  have hsum : b.repr (expAut 𝕜 (t • D) x₀) j =
      ∑ i : Fin n, b.repr x₀ i * expDerMatCaseOne n (t * β) i j := by
    rw [hsmul]
    conv_lhs => rw [← b.sum_repr x₀, map_sum, map_sum, finsupp_sum_fin_eval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, expAut_repr_basis,
      rowMatrix_derivationEquivCaseOne, exp_derMatCaseOne hn]
  rw [hsum]
  split_ifs with hjn
  · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext hjn
    rw [hj_eq]
    have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)⟩)]
    have hrest : (∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨n - 1, by omega⟩,
        b.repr x₀ i * expDerMatCaseOne n (t * β) i ⟨n - 1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hin : i ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
      have hi0 : i.val ≠ 0 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      simp [expDerMatCaseOne_apply, hin, hi0]
    rw [hrest, add_zero, expDerMatCaseOne_apply, expDerMatCaseOne_apply]
    simp [h0_ne]; ring
  · rw [Finset.sum_eq_single j]
    · simp [expDerMatCaseOne_apply]
    · intro i _ hij; simp [expDerMatCaseOne_apply, hij, hjn]
    · intro hnot; exact (hnot (Finset.mem_univ j)).elim

/-- **Example 1, Case (ii)**: for a derivation
`D = derivationEquivCaseTwo ... (α, β)` in Case (ii) (`I_A = ∅`), the coordinates of
`x(t) = exp(t D) x₀` are `exp(2^j t α) x_j(0)` for `j < n - 1` and
`expDerScaleFactor n (t α) * (t β) * x_0(0) + ∑_{i=1}^{n-2} (exp(2^i t α) - exp(2^{n-1} t α))
a_{i-1, n-1} x_i(0) + exp(2^{n-1} t α) x_{n-1}(0)` for `j = n - 1`. -/
theorem expAut_smul_derivationEquivCaseTwo_coord {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [FiniteDimensional 𝕜 E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) 𝕜 E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅)
    (α β t : 𝕜) (x₀ : E) (j : Fin n) :
    b.repr (expAut 𝕜 (t • derivationEquivCaseTwo hn b hb hA hemp (α, β)) x₀) j =
      if j.val = n - 1 then
        expDerScaleFactor n (t * α) * (t * β) * b.repr x₀ ⟨0, by omega⟩ +
          (∑ i : Fin n, if h : 1 ≤ i.val ∧ i.val + 1 < n then
            (NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * (t * α)) -
              NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * (t * α))) *
              EvolutionAlgebra.structureMatrix b ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩ *
              b.repr x₀ i
          else 0) +
          NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * (t * α)) *
            b.repr x₀ ⟨n - 1, by omega⟩
      else
        NormedSpace.exp (((2 ^ j.val : ℕ) : 𝕜) * (t * α)) * b.repr x₀ j := by
  let D := derivationEquivCaseTwo hn b hb hA hemp (α, β)
  have hsmul : t • D = derivationEquivCaseTwo hn b hb hA hemp (t * α, t * β) := by
    rw [← map_smul]; rfl
  have hsum : b.repr (expAut 𝕜 (t • D) x₀) j =
      ∑ i : Fin n, b.repr x₀ i *
        expDerMatCaseTwo (EvolutionAlgebra.structureMatrix b) (t * α)
          (expDerScaleFactor n (t * α) * (t * β)) i j := by
    rw [hsmul]
    conv_lhs => rw [← b.sum_repr x₀, map_sum, map_sum, finsupp_sum_fin_eval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, expAut_repr_basis,
      rowMatrix_derivationEquivCaseTwo, exp_derMatCaseTwo hn]
  rw [hsum]
  split_ifs with hjn
  · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext hjn
    rw [hj_eq]
    have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)⟩)]
    have hmid : (∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨n - 1, by omega⟩,
        b.repr x₀ i * expDerMatCaseTwo (EvolutionAlgebra.structureMatrix b) (t * α)
          (expDerScaleFactor n (t * α) * (t * β)) i ⟨n - 1, by omega⟩) =
        ∑ i : Fin n, if h : 1 ≤ i.val ∧ i.val + 1 < n then
          (NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * (t * α)) -
            NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * (t * α))) *
            EvolutionAlgebra.structureMatrix b ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩ *
            b.repr x₀ i
        else 0 := by
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)⟩)]
      have h0_term : (if h : 1 ≤ (⟨0, by omega⟩ : Fin n).val ∧
          (⟨0, by omega⟩ : Fin n).val + 1 < n then
          (NormedSpace.exp (((2 ^ (⟨0, by omega⟩ : Fin n).val : ℕ) : 𝕜) * (t * α)) -
            NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * (t * α))) *
            EvolutionAlgebra.structureMatrix b ⟨(⟨0, by omega⟩ : Fin n).val - 1, by omega⟩
              ⟨n - 1, by omega⟩ *
            b.repr x₀ ⟨0, by omega⟩
        else (0 : 𝕜)) = 0 := dite_eq_right (by dsimp; omega)
      have hn_term : (if h : 1 ≤ (⟨n - 1, by omega⟩ : Fin n).val ∧
          (⟨n - 1, by omega⟩ : Fin n).val + 1 < n then
          (NormedSpace.exp (((2 ^ (⟨n - 1, by omega⟩ : Fin n).val : ℕ) : 𝕜) * (t * α)) -
            NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * (t * α))) *
            EvolutionAlgebra.structureMatrix b ⟨(⟨n - 1, by omega⟩ : Fin n).val - 1, by omega⟩
              ⟨n - 1, by omega⟩ *
            b.repr x₀ ⟨n - 1, by omega⟩
        else (0 : 𝕜)) = 0 := dite_eq_right (by dsimp; omega)
      rw [h0_term, hn_term, zero_add, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i.val ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hi0 : i.val ≠ 0 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      have := i.isLt
      have hi_cond : 1 ≤ i.val ∧ i.val + 1 < n := ⟨by omega, by omega⟩
      rw [dite_eq_left hi_cond, expDerMatCaseTwo_lastCol _ _ _ hi_cond.1 hi_cond.2]
      ring
    rw [hmid, expDerMatCaseTwo_topRight hn, expDerMatCaseTwo_diag]
    dsimp; ring
  · rw [Finset.sum_eq_single j]
    · rw [expDerMatCaseTwo_diag]; ring
    · intro i _ hij; simp [expDerMatCaseTwo_apply, hij, hjn]
    · intro hnot; exact (hnot (Finset.mem_univ j)).elim

end Example1Coordinates

end Papers.arxiv_2207_02684
