module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paskal Piperkov, Iliya Bouyukliev, Stefka
   Bouyuklieva, "An Algorithm for Computing the Covering Radius of a Linear Code Based on
   Vilenkin-Chrestenson Transform", arXiv:2202.12111 (v1), https://arxiv.org/abs/2202.12111.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2202_12111.Preliminaries
public import Papers.arxiv_2202_12111.SimplexAndReduced
public import Papers.arxiv_2202_12111.VilenkinTransform

import Mathlib.FieldTheory.Finite.Basic

/-!
# Covering Radius of a Linear Code over a Prime Field via Vilenkin-Chrestenson Transform

Formalizes Section 4 of Piperkov, Bouyukliev, and Bouyuklieva (`arXiv:2202.12111v1`) in Lean with
standard axioms: the extended parity-check matrix and its characteristic function, the double
Vilenkin-Chrestenson transform characterization of covering radius and coset-weight counts over odd
prime fields, proportionality symmetry and integrality of the transform, the reduced-distribution
block matrix formulation, and the projective reduction to simplex-generator columns.

## Main declarations

* `Papers.arxiv_2202_12111.extParityMatrix`,
  `Papers.arxiv_2202_12111.charFunParityCheckInt`,
  `Papers.arxiv_2202_12111.charFunParityCheck`,
  `Papers.arxiv_2202_12111.exists_col_extParityMatrix_iff`: the extended parity-check matrix
  `(\alpha_1 H | \alpha_2 H | \dots | \alpha_{q-1} H)` and the `{0, 1}`-valued characteristic
  function `h_H`.
* `Papers.arxiv_2202_12111.isLinearCombCols_one_iff_charFunParityCheck_ne_zero`,
  `Papers.arxiv_2202_12111.isLinearCombCols_iff_exists_sum_charFunParityCheck`,
  `Papers.arxiv_2202_12111.vilenkinTransform_pow_charFunParityCheck_eq_mul_card`,
  `Papers.arxiv_2202_12111.vilenkinTransform_pow_charFunParityCheck_ne_zero_iff`,
  `Papers.arxiv_2202_12111.vilenkinTransform_pow_charFunParityCheck_ne_zero_succ`,
  `Papers.arxiv_2202_12111.coveringRadius_eq_sInf_vilenkinTransform`,
  `Papers.arxiv_2202_12111.coveringRadius_eq_sInf_vilenkinTransform_of_linearIndependent`:
  syndrome linear-combination characterization, double-transform counting formula, monotonicity, and
  covering radius via iterated Vilenkin-Chrestenson transforms over odd prime fields.
* `Papers.arxiv_2202_12111.exists_hammingNorm_le_of_sum_charFunParityCheck`,
  `Papers.arxiv_2202_12111.cosetWeight_eq_zero_iff`,
  `Papers.arxiv_2202_12111.card_cosetWeight_eq_zero`,
  `Papers.arxiv_2202_12111.card_cosetWeight_eq_one`,
  `Papers.arxiv_2202_12111.card_cosetWeight_eq_of_two_le`: coset-weight upper bounds from sums
  of parity-check columns and exact counts of cosets of weights `0`, `1`, and `j \ge 2`.
* `Papers.arxiv_2202_12111.sum_fin_field_eq_zero_add_sum_simplexCols`,
  `Papers.arxiv_2202_12111.vilenkinTransform_zero_of_smul_invariant`,
  `Papers.arxiv_2202_12111.sum_units_zmod_pow_mul`,
  `Papers.arxiv_2202_12111.vilenkinTransform_simplexCol_of_smul_invariant`,
  `Papers.arxiv_2202_12111.vilenkinTransform_smul_invariant`,
  `Papers.arxiv_2202_12111.vilenkinTransformInt`,
  `Papers.arxiv_2202_12111.vilenkinTransform_eq_int_of_smul_invariant`,
  `Papers.arxiv_2202_12111.vilenkinTransform_simplexCol_eq_reducedDist`,
  `Papers.arxiv_2202_12111.reducedBlockMatrix`,
  `Papers.arxiv_2202_12111.reducedBlockMatrix_mulVec_eq_vilenkinTransform`,
  `Papers.arxiv_2202_12111.coveringRadius_eq_sInf_vilenkinTransform_simplexCols`: projective
  summation partition, proportionality invariance and integrality of `ĥ`, reduced-distribution
  matrix relation, and covering radius evaluated on simplex-generator columns.

## Source correspondence

* `main.tex`, Section 4 (lines 253--465):
  * Section 4.1, characteristic function `\eqref{PBB:eq:h}`: `extParityMatrix`,
    `charFunParityCheckInt`, `charFunParityCheck`, `exists_col_extParityMatrix_iff`.
  * Section 4.1, double-transform characterization and covering-radius theorem:
    `isLinearCombCols_one_iff_charFunParityCheck_ne_zero`,
    `isLinearCombCols_iff_exists_sum_charFunParityCheck`,
    `vilenkinTransform_pow_charFunParityCheck_eq_mul_card`,
    `vilenkinTransform_pow_charFunParityCheck_ne_zero_iff`,
    `vilenkinTransform_pow_charFunParityCheck_ne_zero_succ`,
    `coveringRadius_eq_sInf_vilenkinTransform`.
  * Section 4.1, Remarks 1 and 2: `exists_hammingNorm_le_of_sum_charFunParityCheck`,
    `card_cosetWeight_eq_one`, `card_cosetWeight_eq_of_two_le`.
  * Section 4.2, projective reduction `\eqref{PBB:eq0}`--`\eqref{PBB:eqtt}` and integrality lemma:
    `sum_fin_field_eq_zero_add_sum_simplexCols`, `vilenkinTransform_zero_of_smul_invariant`,
    `sum_units_zmod_pow_mul`, `vilenkinTransform_simplexCol_of_smul_invariant`,
    `vilenkinTransform_smul_invariant`, `vilenkinTransformInt`,
    `vilenkinTransform_eq_int_of_smul_invariant`, `vilenkinTransform_simplexCol_eq_reducedDist`,
    `reducedBlockMatrix`, `reducedBlockMatrix_mulVec_eq_vilenkinTransform`.
  * Section 4.2, projective covering-radius corollary:
    `coveringRadius_eq_sInf_vilenkinTransform_simplexCols`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_12111

open Finset Matrix TauCeti
open TauCeti.LinearCode (IsParityCheckMatrix cosetWeight cosetWeight_mk_eq_hammingDistInf
  cosetWeight_mk_le)

/-! ### Extended parity-check matrix and characteristic function -/

section CharacteristicFunction

/-- The extended parity-check matrix `(α₁ H | α₂ H | ... | α_{q-1} H)` indexed by
`Fin (q - 1) × ι`, whose `(m, i)`-th column is `α ⟨m.1 + 1, _⟩ • H.col i`. When `α 0 = 0` and
`α 1 = 1`, this is `(H | α₂ H | ... | α_{q-1} H)`. -/
def extParityMatrix {F ρ ι : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    (H : Matrix ρ ι F) : Matrix ρ (Fin (q - 1) × ι) F :=
  Matrix.of fun r p ↦
    α ⟨p.1.1 + 1, by have := two_le_of_equiv_field α; omega⟩ * H r p.2

/-- Definitional expansion of `extParityMatrix`. -/
theorem extParityMatrix_def {F ρ ι : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    (H : Matrix ρ ι F) :
    extParityMatrix α H =
      Matrix.of fun r p ↦
        α ⟨p.1.1 + 1, by have := two_le_of_equiv_field α; omega⟩ * H r p.2 := by
  rfl

/-- Entrywise evaluation of `extParityMatrix`. -/
@[simp, grind =]
theorem extParityMatrix_apply {F ρ ι : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    (H : Matrix ρ ι F) (r : ρ) (p : Fin (q - 1) × ι) :
    extParityMatrix α H r p =
      α ⟨p.1.1 + 1, by have := two_le_of_equiv_field α; omega⟩ * H r p.2 := by
  rfl

/-- Column `(m, i)` of `extParityMatrix α H` is `α ⟨m.1 + 1, _⟩ • H.col i`. -/
@[simp, grind =]
theorem extParityMatrix_col {F ρ ι : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    (H : Matrix ρ ι F) (m : Fin (q - 1)) (i : ι) :
    (extParityMatrix α H).col (m, i) =
      α ⟨m.1 + 1, by have := two_le_of_equiv_field α; omega⟩ • H.col i := by
  ext r
  simp [Matrix.col_apply]

/-- When `α ⟨1, _⟩ = 1`, the `(0, i)`-th column of `extParityMatrix α H` is `H.col i`. -/
theorem extParityMatrix_col_zero {F ρ ι : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    (h1 : α ⟨1, two_le_of_equiv_field α⟩ = 1) (H : Matrix ρ ι F) (i : ι) :
    (extParityMatrix α H).col (⟨0, Nat.sub_pos_of_lt (two_le_of_equiv_field α)⟩, i) =
      H.col i := by
  simp [h1]

/-- Integer-valued characteristic function `h_H : (ρ → F) → ℤ` of a parity-check matrix `H`,
returning `1` if `x` is a nonzero scalar multiple of a column of `H` and `0` otherwise. -/
noncomputable def charFunParityCheckInt {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) (x : ρ → F) : ℤ :=
  @ite ℤ (∃ (u : Fˣ) (i : ι), (u : F) • H.col i = x) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `charFunParityCheckInt`. -/
theorem charFunParityCheckInt_def {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) (x : ρ → F) :
    charFunParityCheckInt H x =
      @ite ℤ (∃ (u : Fˣ) (i : ι), (u : F) • H.col i = x) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Complex-valued characteristic function `h_H : (ρ → F) → ℂ` of a parity-check matrix `H`,
obtained by casting `charFunParityCheckInt H x` to `ℂ`. -/
noncomputable def charFunParityCheck {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) (x : ρ → F) : ℂ :=
  (charFunParityCheckInt H x : ℂ)

/-- Definitional expansion of `charFunParityCheck`. -/
theorem charFunParityCheck_def {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) (x : ρ → F) :
    charFunParityCheck H x = (charFunParityCheckInt H x : ℂ) := by
  rfl

/-- `charFunParityCheckInt H x = 1` iff `x` is a nonzero scalar multiple of a column of `H`. -/
@[simp]
theorem charFunParityCheckInt_eq_one_iff {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) (x : ρ → F) :
    charFunParityCheckInt H x = 1 ↔ ∃ (u : Fˣ) (i : ι), (u : F) • H.col i = x := by
  classical
  rw [charFunParityCheckInt_def]
  split_ifs with h <;> simp [h]

/-- `charFunParityCheckInt H x = 0` iff `x` is not a nonzero scalar multiple of a column of `H`. -/
@[simp]
theorem charFunParityCheckInt_eq_zero_iff {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) (x : ρ → F) :
    charFunParityCheckInt H x = 0 ↔ ¬ ∃ (u : Fˣ) (i : ι), (u : F) • H.col i = x := by
  classical
  rw [charFunParityCheckInt_def]
  split_ifs with h <;> simp [h]

/-- `charFunParityCheckInt H x ≠ 0` iff `x` is a nonzero scalar multiple of a column of `H`. -/
theorem charFunParityCheckInt_ne_zero_iff {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) (x : ρ → F) :
    charFunParityCheckInt H x ≠ 0 ↔ ∃ (u : Fˣ) (i : ι), (u : F) • H.col i = x := by
  simp

/-- `charFunParityCheckInt H x` is always nonnegative. -/
theorem charFunParityCheckInt_nonneg {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) (x : ρ → F) : 0 ≤ charFunParityCheckInt H x := by
  classical
  rw [charFunParityCheckInt_def]
  split_ifs <;> omega

/-- `charFunParityCheckInt H x` is at most `1`. -/
theorem charFunParityCheckInt_le_one {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) (x : ρ → F) : charFunParityCheckInt H x ≤ 1 := by
  classical
  rw [charFunParityCheckInt_def]
  split_ifs <;> omega

/-- Every column of `H` satisfies `charFunParityCheckInt H (H.col i) = 1`. -/
theorem charFunParityCheckInt_col {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) (i : ι) : charFunParityCheckInt H (H.col i) = 1 :=
  (charFunParityCheckInt_eq_one_iff H (H.col i)).mpr ⟨1, i, one_smul F _⟩

/-- `charFunParityCheck H x = 1` iff `x` is a nonzero scalar multiple of a column of `H`. -/
@[simp]
theorem charFunParityCheck_eq_one_iff {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) (x : ρ → F) :
    charFunParityCheck H x = 1 ↔ ∃ (u : Fˣ) (i : ι), (u : F) • H.col i = x := by
  rw [charFunParityCheck_def, ← Int.cast_one, Int.cast_inj, charFunParityCheckInt_eq_one_iff]

/-- `charFunParityCheck H x = 0` iff `x` is not a nonzero scalar multiple of any column of `H`. -/
@[simp]
theorem charFunParityCheck_eq_zero_iff {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) (x : ρ → F) :
    charFunParityCheck H x = 0 ↔ ¬ ∃ (u : Fˣ) (i : ι), (u : F) • H.col i = x := by
  rw [charFunParityCheck_def, Int.cast_eq_zero, charFunParityCheckInt_eq_zero_iff]

/-- `charFunParityCheck H x ≠ 0` iff `x` is a nonzero scalar multiple of a column of `H`. -/
theorem charFunParityCheck_ne_zero_iff {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) (x : ρ → F) :
    charFunParityCheck H x ≠ 0 ↔ ∃ (u : Fˣ) (i : ι), (u : F) • H.col i = x := by
  simp

/-- Invariance of `charFunParityCheckInt H` under nonzero scalar multiplication. -/
theorem charFunParityCheckInt_smul {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) {u : F} (hu : u ≠ 0) (x : ρ → F) :
    charFunParityCheckInt H (u • x) = charFunParityCheckInt H x := by
  let u₀ : Fˣ := Units.mk0 u hu
  have hiff : (∃ (v : Fˣ) (i : ι), (v : F) • H.col i = u • x) ↔
      ∃ (v : Fˣ) (i : ι), (v : F) • H.col i = x := by
    constructor
    · rintro ⟨v, i, hvi⟩
      refine ⟨u₀⁻¹ * v, i, ?_⟩
      rw [Units.val_mul, mul_smul, hvi, Units.val_inv_eq_inv_val]
      exact inv_smul_smul₀ hu x
    · rintro ⟨v, i, hvi⟩
      refine ⟨u₀ * v, i, ?_⟩
      rw [Units.val_mul, mul_smul, hvi]
      rfl
  classical
  simp only [charFunParityCheckInt_def]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- Invariance of `charFunParityCheck H` under nonzero scalar multiplication. -/
theorem charFunParityCheck_smul {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) {u : F} (hu : u ≠ 0) (x : ρ → F) :
    charFunParityCheck H (u • x) = charFunParityCheck H x := by
  rw [charFunParityCheck_def, charFunParityCheck_def, charFunParityCheckInt_smul H hu x]

/-- When `α ⟨0, _⟩ = 0`, a vector `x` is a column of `extParityMatrix α H` if and only if
`charFunParityCheckInt H x = 1`. -/
theorem exists_col_extParityMatrix_iff {F ρ ι : Type*} [Field F] {q : ℕ}
    (α : Fin q ≃ F) (h0 : α ⟨0, Nat.zero_lt_of_lt (two_le_of_equiv_field α)⟩ = 0)
    (H : Matrix ρ ι F) (x : ρ → F) :
    (∃ p : Fin (q - 1) × ι, (extParityMatrix α H).col p = x) ↔
      charFunParityCheckInt H x = 1 := by
  rw [charFunParityCheckInt_eq_one_iff]
  have hq2 := two_le_of_equiv_field α
  constructor
  · rintro ⟨⟨m, i⟩, hmi⟩
    have hm0 : (⟨m.1 + 1, by omega⟩ : Fin q) ≠ ⟨0, Nat.zero_lt_of_lt hq2⟩ :=
      fun heq ↦ Nat.succ_ne_zero m.1 (congrArg Fin.val heq)
    have hau : α ⟨m.1 + 1, by omega⟩ ≠ 0 := by
      intro ha
      apply hm0
      exact α.injective (ha.trans h0.symm)
    refine ⟨Units.mk0 _ hau, i, ?_⟩
    simpa [extParityMatrix_col] using hmi
  · rintro ⟨u, i, hui⟩
    let k : Fin q := α.symm (u : F)
    have hk0 : k.1 ≠ 0 := by
      intro hk
      have hk' : k = ⟨0, Nat.zero_lt_of_lt hq2⟩ := Fin.ext hk
      have hu0 : (u : F) = 0 := by
        calc
          (u : F) = α k := (α.apply_symm_apply (u : F)).symm
          _ = α ⟨0, Nat.zero_lt_of_lt hq2⟩ := by rw [hk']
          _ = 0 := h0
      exact u.ne_zero hu0
    let m : Fin (q - 1) := ⟨k.1 - 1, by have := k.isLt; omega⟩
    have hmk : (⟨m.1 + 1, by omega⟩ : Fin q) = k := Fin.ext (by simp [m]; omega)
    refine ⟨(m, i), ?_⟩
    rw [extParityMatrix_col, hmk]
    simpa [k] using hui

end CharacteristicFunction

/-! ### Double-transform characterization and covering radius over odd prime fields -/

section DoubleTransformCovering

/-- A nonzero vector `y` is a linear combination of at most `1` column of `H` if and only if
`charFunParityCheck H y ≠ 0`. -/
theorem isLinearCombCols_one_iff_charFunParityCheck_ne_zero {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) {y : ρ → F} (hy : y ≠ 0) :
    isLinearCombCols H 1 y ↔ charFunParityCheck H y ≠ 0 := by
  classical
  rw [charFunParityCheck_ne_zero_iff, isLinearCombCols_def]
  constructor
  · rintro ⟨S, hS, a, ha⟩
    have hcard : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at ha
      exact absurd ha.symm hy
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton] at ha
      have hai : a i ≠ 0 := by
        intro ha0
        rw [ha0, zero_smul] at ha
        exact hy ha.symm
      exact ⟨Units.mk0 (a i) hai, i, ha⟩
  · rintro ⟨u, i, hui⟩
    refine ⟨{i}, by simp, fun _ ↦ (u : F), ?_⟩
    simpa using hui

private lemma exists_sum_charFunParityCheck_succ {F ρ ι : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (H : Matrix ρ ι F) {m : ℕ} {y : ρ → F}
    (h : ∃ xs : Fin (m + 1) → (ρ → F),
      (∀ i, charFunParityCheck H (xs i) ≠ 0) ∧ (∑ i, xs i) + y = 0) :
    ∃ xs : Fin (m + 2) → (ρ → F),
      (∀ i, charFunParityCheck H (xs i) ≠ 0) ∧ (∑ i, xs i) + y = 0 := by
  obtain ⟨zs, hzs_ne, hzs_sum⟩ := h
  let c : F := (2 : F)⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero h2
  have hcc : c + c = 1 := by
    calc
      c + c = 2 * (2 : F)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ h2
  let xs : Fin (m + 2) → (ρ → F) := Fin.cons (c • zs 0) (Fin.cons (c • zs 0) (Fin.tail zs))
  refine ⟨xs, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
    · simp only [xs, Fin.cons_zero, charFunParityCheck_smul H hc0]
      exact hzs_ne 0
    · simp only [xs, Fin.cons_succ, Fin.cons_zero, charFunParityCheck_smul H hc0]
      exact hzs_ne 0
    · simp only [xs, Fin.cons_succ, Fin.tail_def]
      exact hzs_ne k.succ
  · have hsum : ∑ i : Fin (m + 2), xs i = ∑ i : Fin (m + 1), zs i := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [xs, Fin.cons_zero, Fin.cons_succ]
      calc
        c • zs 0 + (c • zs 0 + ∑ i : Fin m, Fin.tail zs i)
          = (c + c) • zs 0 + ∑ i : Fin m, zs i.succ := by
              rw [← add_assoc, ← add_smul]
              rfl
        _ = zs 0 + ∑ i : Fin m, zs i.succ := by rw [hcc, one_smul]
        _ = ∑ i : Fin (m + 1), zs i := (Fin.sum_univ_succ zs).symm
    rw [hsum, hzs_sum]

private lemma exists_sum_charFunParityCheck_cast {F ρ ι : Type*} [Field F]
    (H : Matrix ρ ι F) {a b : ℕ} (hab : a = b) {y : ρ → F}
    (h : ∃ xs : Fin a → (ρ → F),
      (∀ i, charFunParityCheck H (xs i) ≠ 0) ∧ (∑ i, xs i) + y = 0) :
    ∃ xs : Fin b → (ρ → F),
      (∀ i, charFunParityCheck H (xs i) ≠ 0) ∧ (∑ i, xs i) + y = 0 := by
  subst hab
  exact h

private lemma exists_sum_charFunParityCheck_of_le {F ρ ι : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (H : Matrix ρ ι F) {m j : ℕ} (hm : 1 ≤ m) (hmj : m ≤ j) {y : ρ → F}
    (h : ∃ xs : Fin m → (ρ → F),
      (∀ i, charFunParityCheck H (xs i) ≠ 0) ∧ (∑ i, xs i) + y = 0) :
    ∃ xs : Fin j → (ρ → F),
      (∀ i, charFunParityCheck H (xs i) ≠ 0) ∧ (∑ i, xs i) + y = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmj
  clear hmj
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have hm1 : 1 ≤ m + t := by omega
    obtain ⟨m', hm'⟩ : ∃ m', m + t = m' + 1 := ⟨m + t - 1, (Nat.sub_add_cancel hm1).symm⟩
    have ih' := exists_sum_charFunParityCheck_cast H hm' ih
    exact exists_sum_charFunParityCheck_cast H (by omega)
      (exists_sum_charFunParityCheck_succ h2 H ih')

/-- Over any field `F` with `2 ≠ 0`, a nonzero vector `y` is a linear combination of at most
`j` columns of `H` if and only if `-y` is a sum of `j` vectors on each of which
`charFunParityCheck H` is nonzero. -/
theorem isLinearCombCols_iff_exists_sum_charFunParityCheck {F ρ ι : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (H : Matrix ρ ι F) (j : ℕ) {y : ρ → F} (hy : y ≠ 0) :
    isLinearCombCols H j y ↔
      ∃ xs : Fin j → (ρ → F),
        (∀ i : Fin j, charFunParityCheck H (xs i) ≠ 0) ∧ (∑ i : Fin j, xs i) + y = 0 := by
  classical
  rw [isLinearCombCols_def]
  constructor
  · rintro ⟨S, hS, a, ha⟩
    let T : Finset ι := S.filter fun i ↦ a i ≠ 0
    have hT_le : T.card ≤ j := (Finset.card_filter_le S _).trans hS
    have hT_sum : ∑ i ∈ T, a i • H.col i = y := by
      rw [← ha]
      refine Finset.sum_subset (Finset.filter_subset _ S) fun i hiS hiT ↦ ?_
      have hai : a i = 0 := by
        by_contra hne
        exact hiT (Finset.mem_filter.mpr ⟨hiS, hne⟩)
      simp [hai]
    have hT_ne : T.Nonempty := by
      by_contra hTe
      rw [Finset.not_nonempty_iff_eq_empty.mp hTe, Finset.sum_empty] at hT_sum
      exact hy hT_sum.symm
    have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr hT_ne
    let e : Fin T.card ≃ T := T.equivFin.symm
    let zs : Fin T.card → (ρ → F) := fun p ↦ -(a (e p).1) • H.col (e p).1
    refine exists_sum_charFunParityCheck_of_le h2 H hT_pos hT_le ⟨zs, ?_, ?_⟩
    · intro p
      have hap : a (e p).1 ≠ 0 := (Finset.mem_filter.mp (e p).2).2
      rw [charFunParityCheck_ne_zero_iff]
      exact ⟨Units.mk0 (-(a (e p).1)) (neg_ne_zero.mpr hap), (e p).1, rfl⟩
    · have hsum_zs : ∑ p : Fin T.card, zs p = -y := by
        calc
          ∑ p : Fin T.card, zs p
            = ∑ p : Fin T.card, -(a (e p).1 • H.col (e p).1) := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                simp [zs, neg_smul]
          _ = - ∑ p : Fin T.card, a (e p).1 • H.col (e p).1 := by
                rw [Finset.sum_neg_distrib]
          _ = - ∑ i : T, a i.1 • H.col i.1 := by
                rw [Fintype.sum_equiv e (fun p ↦ a (e p).1 • H.col (e p).1)
                  (fun i : T ↦ a i.1 • H.col i.1) (fun _ ↦ rfl)]
          _ = - ∑ i ∈ T, a i • H.col i := by
                congr 1
                exact Finset.sum_coe_sort T (fun i ↦ a i • H.col i)
          _ = -y := by rw [hT_sum]
      rw [hsum_zs, neg_add_cancel]
  · rintro ⟨xs, hxs_ne, hxs_sum⟩
    have hcol : ∀ i : Fin j, ∃ (u : Fˣ) (k : ι), (u : F) • H.col k = xs i := fun i ↦
      (charFunParityCheck_ne_zero_iff H (xs i)).mp (hxs_ne i)
    choose u k huk using hcol
    let S : Finset ι := Finset.univ.image k
    have hS : S.card ≤ j := (Finset.card_image_le (s := Finset.univ)).trans (by simp)
    let a : ι → F := fun r ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ k i = r), -(u i : F)
    refine ⟨S, hS, a, ?_⟩
    have hy_eq : y = - ∑ i : Fin j, xs i := eq_neg_of_add_eq_zero_right hxs_sum
    rw [hy_eq]
    calc
      ∑ r ∈ S, a r • H.col r
        = ∑ r ∈ S, ∑ i ∈ Finset.univ.filter (fun i ↦ k i = r), (-(u i : F)) • H.col r := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp [a, Finset.sum_smul]
      _ = ∑ r ∈ S, ∑ i ∈ Finset.univ.filter (fun i ↦ k i = r), -(xs i) := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
            rw [← (Finset.mem_filter.mp hi).2, neg_smul, huk i]
      _ = ∑ i : Fin j, -(xs i) :=
            Finset.sum_fiberwise_of_maps_to
              (fun i _ ↦ Finset.mem_image_of_mem k (Finset.mem_univ i)) (fun i ↦ -(xs i))
      _ = - ∑ i : Fin j, xs i := by rw [Finset.sum_neg_distrib]

private lemma zmod_two_ne_zero_of_prime_ne_two {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    (2 : ZMod q) ≠ 0 := by
  intro h
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have h2le : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  exact hq (by omega)

/-- Double-transform counting formula: at `y : Fin s → ZMod q`, the second Vilenkin-Chrestenson
transform of `ω ↦ (ĥ_H(ω))^j` equals `q ^ s` times the number of `j`-tuples of columns of the
extended parity-check matrix summing to `-y`. -/
theorem vilenkinTransform_pow_charFunParityCheck_eq_mul_card
    {q s : ℕ} [Fact (Nat.Prime q)] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    {ι : Type*} (H : Matrix (Fin s) ι (ZMod q)) (j : ℕ) (y : Fin s → ZMod q) :
    vilenkinTransform ξ q
        (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ j) y =
      (q : ℂ) ^ s * ((Finset.univ.filter fun xs : Fin j → (Fin s → ZMod q) ↦
        (∀ i : Fin j, charFunParityCheckInt H (xs i) = 1) ∧
          (∑ i : Fin j, xs i) + y = 0).card : ℂ) := by
  rw [vilenkinTransform_vilenkinTransform_pow ξ q hξ (charFunParityCheck H) j y]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  have hprod : ∏ i : Fin j, charFunParityCheck H (xs i) =
      if ∀ i : Fin j, charFunParityCheckInt H (xs i) = 1 then 1 else 0 := by
    split_ifs with h
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [charFunParityCheck_def, h i, Int.cast_one]
    · push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      have h0 : charFunParityCheckInt H (xs i₀) = 0 := by
        have hnn := charFunParityCheckInt_nonneg H (xs i₀)
        have hle := charFunParityCheckInt_le_one H (xs i₀)
        omega
      rw [charFunParityCheck_def, h0, Int.cast_zero]
  by_cases hsum : (∑ i : Fin j, xs i) + y = 0
  · by_cases h1 : ∀ i : Fin j, charFunParityCheckInt H (xs i) = 1
    · rw [ite_eq_left hsum, hprod, ite_eq_left h1, ite_eq_left ⟨h1, hsum⟩, Nat.cast_one]
    · rw [ite_eq_left hsum, hprod, ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.1), Nat.cast_zero]
  · rw [ite_eq_right hsum, ite_eq_right (fun h ↦ hsum h.2), Nat.cast_zero]

/-- For an odd prime `q`, any primitive `q`-th root of unity `ξ`, any `j : ℕ`, and any nonzero
syndrome `y : Fin s → ZMod q`, the double transform of `(ĥ_H)^j` is nonzero at `y` if and only if
`y` is a linear combination of at most `j` columns of `H`. -/
theorem vilenkinTransform_pow_charFunParityCheck_ne_zero_iff
    {q s : ℕ} [Fact (Nat.Prime q)] (hq_odd : q ≠ 2) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    {ι : Type*} (H : Matrix (Fin s) ι (ZMod q)) (j : ℕ)
    {y : Fin s → ZMod q} (hy : y ≠ 0) :
    vilenkinTransform ξ q (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ j) y ≠ 0 ↔
      isLinearCombCols H j y := by
  rw [vilenkinTransform_pow_charFunParityCheck_eq_mul_card hξ H j y]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero
  have hqs0 : (q : ℂ) ^ s ≠ 0 := pow_ne_zero s hq0
  rw [mul_ne_zero_iff, and_iff_right hqs0, Nat.cast_ne_zero, Finset.card_ne_zero,
    Finset.filter_nonempty_iff, isLinearCombCols_iff_exists_sum_charFunParityCheck
      (zmod_two_ne_zero_of_prime_ne_two hq_odd) H j hy]
  constructor
  · rintro ⟨xs, _, hxs, hsum⟩
    refine ⟨xs, fun i ↦ ?_, hsum⟩
    rw [charFunParityCheck_def, hxs i, Int.cast_one]
    exact one_ne_zero
  · rintro ⟨xs, hxs, hsum⟩
    refine ⟨xs, Finset.mem_univ xs, fun i ↦ ?_, hsum⟩
    exact (charFunParityCheckInt_eq_one_iff H (xs i)).mpr
      ((charFunParityCheck_ne_zero_iff H (xs i)).mp (hxs i))

/-- Monotonicity of nonvanishing of the double transform from `j` to `j + 1` for odd prime `q`
and `y ≠ 0`. -/
theorem vilenkinTransform_pow_charFunParityCheck_ne_zero_succ
    {q s : ℕ} [Fact (Nat.Prime q)] (hq_odd : q ≠ 2) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    {ι : Type*} (H : Matrix (Fin s) ι (ZMod q)) {j : ℕ} {y : Fin s → ZMod q}
    (hy : y ≠ 0)
    (hj : vilenkinTransform ξ q
      (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ j) y ≠ 0) :
    vilenkinTransform ξ q
      (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ (j + 1)) y ≠ 0 := by
  rw [vilenkinTransform_pow_charFunParityCheck_ne_zero_iff hq_odd hξ H (j + 1) hy]
  rw [vilenkinTransform_pow_charFunParityCheck_ne_zero_iff hq_odd hξ H j hy] at hj
  exact isLinearCombCols_mono (Nat.le_succ j) hj

/-- Covering radius of a linear code over an odd prime field `ZMod q` via the double
Vilenkin-Chrestenson transform of `charFunParityCheck H`, for a parity-check matrix `H` with
`s = |ι| - dim C`. -/
theorem coveringRadius_eq_sInf_vilenkinTransform
    {q s : ℕ} [Fact (Nat.Prime q)] (hq_odd : q ≠ 2) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode (ZMod q) ι}
    {H : Matrix (Fin s) ι (ZMod q)} (hH : C.IsParityCheckMatrix H)
    (hs : s = Fintype.card ι - Module.finrank (ZMod q) C) :
    TauCeti.coveringRadius (C : Set (ι → ZMod q)) =
      sInf {j : ℕ | ∀ y : Fin s → ZMod q, y ≠ 0 →
        vilenkinTransform ξ q
          (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ j) y ≠ 0} := by
  have hsurj : Function.Surjective H.mulVecLin :=
    surjective_mulVecLin_of_isParityCheckMatrix_card_eq hH (by simpa using hs)
  rw [IsParityCheckMatrix.coveringRadius_eq_sInf_isLinearCombCols hH hsurj]
  congr 1
  ext j
  exact forall₂_congr fun y hy ↦
    (vilenkinTransform_pow_charFunParityCheck_ne_zero_iff hq_odd hξ H j hy).symm

/-- Covering radius of a linear code over an odd prime field `ZMod q` via the double
Vilenkin-Chrestenson transform of `charFunParityCheck H`, assuming linearly independent rows
of `H`. -/
theorem coveringRadius_eq_sInf_vilenkinTransform_of_linearIndependent
    {q s : ℕ} [Fact (Nat.Prime q)] (hq_odd : q ≠ 2) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode (ZMod q) ι}
    {H : Matrix (Fin s) ι (ZMod q)} (hH : C.IsParityCheckMatrix H)
    (hli : LinearIndependent (ZMod q) H.row) :
    TauCeti.coveringRadius (C : Set (ι → ZMod q)) =
      sInf {j : ℕ | ∀ y : Fin s → ZMod q, y ≠ 0 →
        vilenkinTransform ξ q
          (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ j) y ≠ 0} := by
  have hsurj : Function.Surjective H.mulVecLin :=
    surjective_mulVecLin_of_linearIndependent_row hli
  rw [IsParityCheckMatrix.coveringRadius_eq_sInf_isLinearCombCols hH hsurj]
  congr 1
  ext j
  exact forall₂_congr fun y hy ↦
    (vilenkinTransform_pow_charFunParityCheck_ne_zero_iff hq_odd hξ H j hy).symm

end DoubleTransformCovering

/-! ### Coset weights and coset-leader weight distribution -/

section CosetWeightDistribution

/-- If `y` is a sum of `j` vectors on each of which `charFunParityCheck H` is nonzero, then there
exists a word `w` of Hamming weight at most `j` with syndrome `H *ᵥ w = y`, and its coset has
weight at most `j`. -/
theorem exists_hammingNorm_le_of_sum_charFunParityCheck
    {F ρ ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) (H : Matrix ρ ι F) {j : ℕ}
    (xs : Fin j → (ρ → F)) (hxs : ∀ i : Fin j, charFunParityCheck H (xs i) ≠ 0)
    {y : ρ → F} (hsum : ∑ i : Fin j, xs i = y) :
    ∃ w : ι → F, hammingNorm w ≤ j ∧ H *ᵥ w = y ∧
      cosetWeight C (Submodule.Quotient.mk w) ≤ j := by
  classical
  have hcol : ∀ i : Fin j, ∃ (u : Fˣ) (k : ι), (u : F) • H.col k = xs i := fun i ↦
    (charFunParityCheck_ne_zero_iff H (xs i)).mp (hxs i)
  choose u k huk using hcol
  let w : ι → F := fun r ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ k i = r), (u i : F)
  have hw_le : hammingNorm w ≤ j := by
    have hsub : (Finset.univ.filter fun r : ι ↦ w r ≠ 0) ⊆ Finset.univ.image k := by
      intro r hr
      have hwr : w r ≠ 0 := (Finset.mem_filter.mp hr).2
      have hne : (Finset.univ.filter (fun i : Fin j ↦ k i = r)).Nonempty := by
        by_contra he
        dsimp only [w] at hwr
        rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hwr
        exact hwr rfl
      obtain ⟨i, hi⟩ := hne
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
  have hmul : H *ᵥ w = y := by
    have hmul_sum : H *ᵥ w = ∑ r : ι, w r • H.col r := by
      ext ρ₀
      simp [Matrix.mulVec_apply, dotProduct, mul_comm]
    have hsub : ∑ r : ι, w r • H.col r = ∑ r ∈ Finset.univ.image k, w r • H.col r := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
      have hfilter : Finset.univ.filter (fun i : Fin j ↦ k i = r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hi
        exact hr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      simp [w, hfilter]
    rw [hmul_sum, hsub, ← hsum]
    calc
      ∑ r ∈ Finset.univ.image k, w r • H.col r
        = ∑ r ∈ Finset.univ.image k,
            ∑ i ∈ Finset.univ.filter (fun i : Fin j ↦ k i = r), (u i : F) • H.col r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [w, Finset.sum_smul]
      _ = ∑ r ∈ Finset.univ.image k,
            ∑ i ∈ Finset.univ.filter (fun i : Fin j ↦ k i = r), xs i := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
          rw [← (Finset.mem_filter.mp hi).2, huk i]
      _ = ∑ i : Fin j, xs i :=
          Finset.sum_fiberwise_of_maps_to
            (fun i _ ↦ Finset.mem_image_of_mem k (Finset.mem_univ i)) xs
  exact ⟨w, hw_le, hmul, (cosetWeight_mk_le C w).trans hw_le⟩

/-- When `H` is a parity-check matrix for `C`, the word `w` produced by
`exists_hammingNorm_le_of_sum_charFunParityCheck` projects to the coset with syndrome `y`. -/
theorem exists_hammingNorm_le_of_sum_charFunParityCheck_syndrome
    {F ρ ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : TauCeti.LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H)
    {j : ℕ} (xs : Fin j → (ρ → F)) (hxs : ∀ i : Fin j, charFunParityCheck H (xs i) ≠ 0)
    {y : ρ → F} (hsum : ∑ i : Fin j, xs i = y) :
    ∃ w : ι → F, hammingNorm w ≤ j ∧ H *ᵥ w = y ∧
      (hH.syndromeQuotientEquiv (Submodule.Quotient.mk w) : ρ → F) = y ∧
      cosetWeight C (Submodule.Quotient.mk w) ≤ j := by
  obtain ⟨w, hw, hmul, hcoset⟩ :=
    exists_hammingNorm_le_of_sum_charFunParityCheck C H xs hxs hsum
  exact ⟨w, hw, hmul, by simpa [hH.coe_syndromeQuotientEquiv_mk] using hmul, hcoset⟩

/-- A coset `u : (ι → F) ⧸ C` has coset weight `0` if and only if `u = 0`. -/
@[simp]
theorem cosetWeight_eq_zero_iff {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) (u : (ι → F) ⧸ C) :
    cosetWeight C u = 0 ↔ u = 0 := by
  constructor
  · intro hu
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective C u
    rw [cosetWeight_mk_eq_hammingDistInf] at hu
    obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf w ⟨0, C.zero_mem⟩
    have hwc : w = c := hammingDist_eq_zero.mp (hdist.trans hu)
    rw [Submodule.Quotient.mk_eq_zero]
    exact hwc ▸ hc
  · rintro rfl
    exact TauCeti.LinearCode.cosetWeight_zero C

/-- There is a unique coset of weight `0`, namely `C` itself. -/
theorem card_cosetWeight_eq_zero {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) :
    Nat.card {u : (ι → F) ⧸ C // cosetWeight C u = 0} = 1 := by
  have huniq : Unique {u : (ι → F) ⧸ C // cosetWeight C u = 0} :=
    { default := ⟨0, TauCeti.LinearCode.cosetWeight_zero C⟩
      uniq := fun ⟨u, hu⟩ ↦ Subtype.ext ((cosetWeight_eq_zero_iff C u).mp hu) }
  exact Nat.card_unique

private noncomputable def quotientEquivSyndrome {F ρ ι : Type*} [Field F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H)
    (hsurj : Function.Surjective H.mulVecLin) : ((ι → F) ⧸ C) ≃ (ρ → F) where
  toFun u := (hH.syndromeQuotientEquiv u).1
  invFun y := hH.syndromeQuotientEquiv.symm ⟨y, hsurj y⟩
  left_inv u := hH.syndromeQuotientEquiv.left_inv u
  right_inv y := by simp

private lemma cosetWeight_quotientEquivSyndrome_symm_le_iff
    {F ρ ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : TauCeti.LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H)
    (hsurj : Function.Surjective H.mulVecLin) (y : ρ → F) (j : ℕ) :
    cosetWeight C ((quotientEquivSyndrome hH hsurj).symm y) ≤ j ↔ isLinearCombCols H j y :=
  IsParityCheckMatrix.cosetWeight_syndromeQuotientEquiv_symm_le_iff hH ⟨y, hsurj y⟩ j

private lemma cosetWeight_quotientEquivSyndrome_symm_eq_iff
    {F ρ ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : TauCeti.LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H)
    (hsurj : Function.Surjective H.mulVecLin) (y : ρ → F) {j : ℕ} (hj : 1 ≤ j) :
    cosetWeight C ((quotientEquivSyndrome hH hsurj).symm y) = j ↔
      y ≠ 0 ∧ isLinearCombCols H j y ∧ ¬ isLinearCombCols H (j - 1) y := by
  have hle1 := cosetWeight_quotientEquivSyndrome_symm_le_iff hH hsurj y j
  have hle0 := cosetWeight_quotientEquivSyndrome_symm_le_iff hH hsurj y (j - 1)
  constructor
  · intro heq
    have hnot : ¬ isLinearCombCols H (j - 1) y := by
      rw [← hle0]
      omega
    have hy0 : y ≠ 0 := by
      intro hy
      subst hy
      exact hnot (isLinearCombCols_zero_right H (j - 1))
    exact ⟨hy0, hle1.mp (le_of_eq heq), hnot⟩
  · rintro ⟨_, h1, h0⟩
    have hle : cosetWeight C ((quotientEquivSyndrome hH hsurj).symm y) ≤ j := hle1.mpr h1
    have hgt : ¬ cosetWeight C ((quotientEquivSyndrome hH hsurj).symm y) ≤ j - 1 := by
      rw [hle0]
      exact h0
    omega

private theorem card_cosetWeight_eq_one_of_surjective
    {q s : ℕ} [Fact (Nat.Prime q)] {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode (ZMod q) ι} {H : Matrix (Fin s) ι (ZMod q)}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) :
    Nat.card {u : (ι → ZMod q) ⧸ C // cosetWeight C u = 1} =
      (@Finset.filter (Fin s → ZMod q) (fun y ↦ y ≠ 0 ∧ charFunParityCheck H y ≠ 0)
        (Classical.decPred _) Finset.univ).card := by
  let e := quotientEquivSyndrome hH hsurj
  let sFin := @Finset.filter (Fin s → ZMod q) (fun y ↦ y ≠ 0 ∧ charFunParityCheck H y ≠ 0)
    (Classical.decPred _) Finset.univ
  have hiff : ∀ y : Fin s → ZMod q,
      cosetWeight C (e.symm y) = 1 ↔ y ∈ sFin := by
    intro y
    rw [cosetWeight_quotientEquivSyndrome_symm_eq_iff hH hsurj y le_rfl]
    simp only [Nat.sub_self, isLinearCombCols_zero, sFin, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hy0, h1, _⟩
      exact ⟨hy0, (isLinearCombCols_one_iff_charFunParityCheck_ne_zero H hy0).mp h1⟩
    · rintro ⟨hy0, hc⟩
      exact ⟨hy0, (isLinearCombCols_one_iff_charFunParityCheck_ne_zero H hy0).mpr hc, hy0⟩
  let eSub : {u : (ι → ZMod q) ⧸ C // cosetWeight C u = 1} ≃ sFin :=
    { toFun := fun u ↦ ⟨e u.1, (hiff (e u.1)).mp (by simpa [e] using u.2)⟩
      invFun := fun y ↦ ⟨e.symm y.1, (hiff y.1).mpr y.2⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  rw [Nat.card_congr eSub, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Weight-`1` coset count: for `C` with parity-check matrix `H` of `s = |ι| - dim C` rows, the
number of cosets of weight `1` equals the number of nonzero syndromes `y` where `h_H(y) ≠ 0`. -/
theorem card_cosetWeight_eq_one
    {q s : ℕ} [Fact (Nat.Prime q)] {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode (ZMod q) ι} {H : Matrix (Fin s) ι (ZMod q)}
    (hH : C.IsParityCheckMatrix H)
    (hs : s = Fintype.card ι - Module.finrank (ZMod q) C) :
    Nat.card {u : (ι → ZMod q) ⧸ C // cosetWeight C u = 1} =
      (@Finset.filter (Fin s → ZMod q) (fun y ↦ y ≠ 0 ∧ charFunParityCheck H y ≠ 0)
        (Classical.decPred _) Finset.univ).card :=
  card_cosetWeight_eq_one_of_surjective hH
    (surjective_mulVecLin_of_isParityCheckMatrix_card_eq hH (by simpa using hs))

/-- Weight-`1` coset count assuming linearly independent rows of `H`. -/
theorem card_cosetWeight_eq_one_of_linearIndependent
    {q s : ℕ} [Fact (Nat.Prime q)] {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode (ZMod q) ι} {H : Matrix (Fin s) ι (ZMod q)}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent (ZMod q) H.row) :
    Nat.card {u : (ι → ZMod q) ⧸ C // cosetWeight C u = 1} =
      (@Finset.filter (Fin s → ZMod q) (fun y ↦ y ≠ 0 ∧ charFunParityCheck H y ≠ 0)
        (Classical.decPred _) Finset.univ).card :=
  card_cosetWeight_eq_one_of_surjective hH (surjective_mulVecLin_of_linearIndependent_row hli)

private theorem card_cosetWeight_eq_of_two_le_of_surjective
    {q s : ℕ} [Fact (Nat.Prime q)] (hq_odd : q ≠ 2) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode (ZMod q) ι}
    {H : Matrix (Fin s) ι (ZMod q)} (hH : C.IsParityCheckMatrix H)
    (hsurj : Function.Surjective H.mulVecLin) {j : ℕ} (hj : 2 ≤ j) :
    Nat.card {u : (ι → ZMod q) ⧸ C // cosetWeight C u = j} =
      (@Finset.filter (Fin s → ZMod q)
        (fun y ↦ y ≠ 0 ∧
          vilenkinTransform ξ q
            (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ j) y ≠ 0 ∧
          vilenkinTransform ξ q
            (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ (j - 1)) y = 0)
        (Classical.decPred _) Finset.univ).card := by
  let e := quotientEquivSyndrome hH hsurj
  let sFin := @Finset.filter (Fin s → ZMod q)
    (fun y ↦ y ≠ 0 ∧
      vilenkinTransform ξ q
        (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ j) y ≠ 0 ∧
      vilenkinTransform ξ q
        (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ (j - 1)) y = 0)
    (Classical.decPred _) Finset.univ
  have hj1 : 1 ≤ j := by omega
  have hiff : ∀ y : Fin s → ZMod q, cosetWeight C (e.symm y) = j ↔ y ∈ sFin := by
    intro y
    rw [cosetWeight_quotientEquivSyndrome_symm_eq_iff hH hsurj y hj1]
    simp only [sFin, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy0, h1, h0⟩
      refine ⟨hy0, ?_, ?_⟩
      · exact (vilenkinTransform_pow_charFunParityCheck_ne_zero_iff hq_odd hξ H j hy0).mpr h1
      · by_contra hne
        exact h0 ((vilenkinTransform_pow_charFunParityCheck_ne_zero_iff hq_odd hξ H (j - 1) hy0).mp
          hne)
    · rintro ⟨hy0, h1, h0⟩
      refine ⟨hy0, ?_, ?_⟩
      · exact (vilenkinTransform_pow_charFunParityCheck_ne_zero_iff hq_odd hξ H j hy0).mp h1
      · intro hl
        exact ((vilenkinTransform_pow_charFunParityCheck_ne_zero_iff hq_odd hξ H (j - 1) hy0).mpr
          hl) h0
  let eSub : {u : (ι → ZMod q) ⧸ C // cosetWeight C u = j} ≃ sFin :=
    { toFun := fun u ↦ ⟨e u.1, (hiff (e u.1)).mp (by simpa [e] using u.2)⟩
      invFun := fun y ↦ ⟨e.symm y.1, (hiff y.1).mpr y.2⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  rw [Nat.card_congr eSub, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Weight-`j` (`2 ≤ j`) coset count over an odd prime field `ZMod q`: for `C` with parity-check
matrix `H` of `s = |ι| - dim C` rows, the number of cosets of weight `j` equals the number of
nonzero syndromes `y` at which the double transform of `(ĥ_H)^j` is nonzero and that of
`(ĥ_H)^(j - 1)` is zero. -/
theorem card_cosetWeight_eq_of_two_le
    {q s : ℕ} [Fact (Nat.Prime q)] (hq_odd : q ≠ 2) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode (ZMod q) ι}
    {H : Matrix (Fin s) ι (ZMod q)} (hH : C.IsParityCheckMatrix H)
    (hs : s = Fintype.card ι - Module.finrank (ZMod q) C) {j : ℕ} (hj : 2 ≤ j) :
    Nat.card {u : (ι → ZMod q) ⧸ C // cosetWeight C u = j} =
      (@Finset.filter (Fin s → ZMod q)
        (fun y ↦ y ≠ 0 ∧
          vilenkinTransform ξ q
            (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ j) y ≠ 0 ∧
          vilenkinTransform ξ q
            (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ (j - 1)) y = 0)
        (Classical.decPred _) Finset.univ).card :=
  card_cosetWeight_eq_of_two_le_of_surjective hq_odd hξ hH
    (surjective_mulVecLin_of_isParityCheckMatrix_card_eq hH (by simpa using hs)) hj

/-- Weight-`j` (`2 ≤ j`) coset count assuming linearly independent rows of `H`. -/
theorem card_cosetWeight_eq_of_two_le_of_linearIndependent
    {q s : ℕ} [Fact (Nat.Prime q)] (hq_odd : q ≠ 2) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode (ZMod q) ι}
    {H : Matrix (Fin s) ι (ZMod q)} (hH : C.IsParityCheckMatrix H)
    (hli : LinearIndependent (ZMod q) H.row) {j : ℕ} (hj : 2 ≤ j) :
    Nat.card {u : (ι → ZMod q) ⧸ C // cosetWeight C u = j} =
      (@Finset.filter (Fin s → ZMod q)
        (fun y ↦ y ≠ 0 ∧
          vilenkinTransform ξ q
            (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ j) y ≠ 0 ∧
          vilenkinTransform ξ q
            (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ (j - 1)) y = 0)
        (Classical.decPred _) Finset.univ).card :=
  card_cosetWeight_eq_of_two_le_of_surjective hq_odd hξ hH
    (surjective_mulVecLin_of_linearIndependent_row hli) hj

end CosetWeightDistribution

/-! ### Proportionality symmetry, integrality, and projective reduction -/

section ProjectiveReduction

/-- Partition of any sum over `Fin s → F` (for a finite field `F`) into `0` and the nonzero scalar
orbits of the columns of `simplexGenMatrix α s` (`s : ℕ`, including `s = 0`). -/
theorem sum_fin_field_eq_zero_add_sum_simplexCols
    {F M : Type*} [Field F] [Fintype F] [DecidableEq F] [AddCommMonoid M] {q : ℕ}
    (α : Fin q ≃ F) (s : ℕ) (f : (Fin s → F) → M) :
    ∑ x : Fin s → F, f x =
      f 0 + ∑ j : Fin (TauCeti.qarySimplexLength q s), ∑ u : Fˣ,
        f ((u : F) • (simplexGenMatrix α s).col j) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hsum0 : ∑ x : Fin 0 → F, f x = f 0 := by
      rw [Fintype.sum_unique]
      congr 1
      exact Subsingleton.elim _ _
    rw [hsum0]
    simp
  · let φ : Unit ⊕ Fin (TauCeti.qarySimplexLength q s) × Fˣ → (Fin s → F) :=
      Sum.elim (fun _ ↦ 0) (fun p ↦ (p.2 : F) • (simplexGenMatrix α s).col p.1)
    have hbij : Function.Bijective φ := by
      constructor
      · intro a b hab
        rcases a with ⟨⟩ | ⟨j₁, u₁⟩ <;> rcases b with ⟨⟩ | ⟨j₂, u₂⟩
        · rfl
        · exfalso
          exact smul_ne_zero u₂.ne_zero (simplexGenMatrix_col_ne_zero α hs j₂) hab.symm
        · exfalso
          exact smul_ne_zero u₁.ne_zero (simplexGenMatrix_col_ne_zero α hs j₁) hab
        · have hne0 : (u₁ : F) • (simplexGenMatrix α s).col j₁ ≠ 0 :=
            smul_ne_zero u₁.ne_zero (simplexGenMatrix_col_ne_zero α hs j₁)
          have huniq := existsUnique_simplexGenMatrix_col_smul α hs hne0
          have heq := huniq.unique (y₁ := (j₁, (u₁ : F))) (y₂ := (j₂, (u₂ : F)))
            ⟨u₁.ne_zero, rfl⟩ ⟨u₂.ne_zero, hab⟩
          have hj : j₁ = j₂ := congrArg Prod.fst heq
          have hu : u₁ = u₂ := Units.ext (congrArg Prod.snd heq)
          rw [hj, hu]
      · intro x
        by_cases hx : x = 0
        · exact ⟨Sum.inl (), by simp [φ, hx]⟩
        · obtain ⟨⟨j, c⟩, ⟨hc0, hxc⟩, _⟩ := existsUnique_simplexGenMatrix_col_smul α hs hx
          exact ⟨Sum.inr (j, Units.mk0 c hc0), by simpa [φ] using hxc.symm⟩
    let e : Unit ⊕ Fin (TauCeti.qarySimplexLength q s) × Fˣ ≃ (Fin s → F) :=
      Equiv.ofBijective φ hbij
    rw [← Fintype.sum_equiv e (fun p ↦ f (φ p)) f (fun _ ↦ rfl),
      Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
    simp [φ]

private lemma sum_eq_zero_add_mul_sum_simplexCols
    {q s : ℕ} [Fact (Nat.Prime q)] (α : Fin q ≃ ZMod q)
    (h : (Fin s → ZMod q) → ℤ)
    (h_inv : ∀ (u : ZMod q) (x : Fin s → ZMod q), u ≠ 0 → h (u • x) = h x) :
    ∑ x : Fin s → ZMod q, h x =
      h 0 + (q - 1 : ℤ) *
        ∑ i : Fin (TauCeti.qarySimplexLength q s), h ((simplexGenMatrix α s).col i) := by
  rw [sum_fin_field_eq_zero_add_sum_simplexCols α s h]
  congr 1
  have hcard : (Fintype.card (ZMod q)ˣ : ℤ) = (q : ℤ) - 1 := by
    rw [Fintype.card_units, ZMod.card]
    have hq1 : 1 ≤ q := (Fact.out : Nat.Prime q).one_le
    omega
  calc
    ∑ j : Fin (TauCeti.qarySimplexLength q s), ∑ u : (ZMod q)ˣ,
        h ((u : ZMod q) • (simplexGenMatrix α s).col j)
      = ∑ j : Fin (TauCeti.qarySimplexLength q s), ∑ _u : (ZMod q)ˣ,
          h ((simplexGenMatrix α s).col j) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        exact h_inv (u : ZMod q) ((simplexGenMatrix α s).col j) u.ne_zero
    _ = ∑ j : Fin (TauCeti.qarySimplexLength q s),
          (Fintype.card (ZMod q)ˣ : ℤ) * h ((simplexGenMatrix α s).col j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (q - 1 : ℤ) *
          ∑ i : Fin (TauCeti.qarySimplexLength q s), h ((simplexGenMatrix α s).col i) := by
        rw [hcard, ← Finset.mul_sum]

/-- Evaluation at `0` of the Vilenkin-Chrestenson transform of a nonzero-scalar-invariant integer
function: `ĥ(0) = h(0) + (q - 1) ∑ i, h(e_i)`. -/
theorem vilenkinTransform_zero_of_smul_invariant
    {q s : ℕ} [Fact (Nat.Prime q)] {ξ : ℂ} (α : Fin q ≃ ZMod q)
    (h : (Fin s → ZMod q) → ℤ)
    (h_inv : ∀ (u : ZMod q) (x : Fin s → ZMod q), u ≠ 0 → h (u • x) = h x) :
    vilenkinTransform ξ q (fun x ↦ (h x : ℂ)) 0 =
      ((h 0 + (q - 1 : ℤ) *
        ∑ i : Fin (TauCeti.qarySimplexLength q s), h ((simplexGenMatrix α s).col i) : ℤ) : ℂ) := by
  rw [vilenkinTransform_def]
  simp only [vilenkinKernel_zero_left, mul_one, ← Int.cast_sum]
  rw [sum_eq_zero_add_mul_sum_simplexCols α h h_inv]

/-- Sum of `(ξ ^ a.val) ^ u.val` over `u : (ZMod q)ˣ` equals `q - 1` if `a = 0` and `-1`
otherwise. -/
theorem sum_units_zmod_pow_mul
    {q : ℕ} [Fact (Nat.Prime q)] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q) (a : ZMod q) :
    ∑ u : (ZMod q)ˣ, (ξ ^ a.val) ^ (u : ZMod q).val = if a = 0 then (q : ℂ) - 1 else -1 := by
  let e : Unit ⊕ (ZMod q)ˣ ≃ ZMod q :=
    { toFun := Sum.elim (fun _ ↦ (0 : ZMod q)) (fun u ↦ (u : ZMod q))
      invFun := fun i ↦ if hi : i = 0 then Sum.inl () else Sum.inr (Units.mk0 i hi)
      left_inv := fun p ↦ by
        rcases p with ⟨⟩ | u
        · simp
        · simp [u.ne_zero]
      right_inv := fun i ↦ by
        by_cases hi : i = 0
        · simp [hi]
        · simp [hi] }
  have hsum_all := sum_zmod_pow_mul ξ q hξ a
  rw [← Fintype.sum_equiv e (fun p ↦ ξ ^ ((e p).val * a.val)) (fun i ↦ ξ ^ (i.val * a.val))
    (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.sum_unique] at hsum_all
  have h0 : ξ ^ ((e (Sum.inl ())).val * a.val) = 1 := by simp [e]
  have hu : ∑ u : (ZMod q)ˣ, ξ ^ ((e (Sum.inr u)).val * a.val) =
      ∑ u : (ZMod q)ˣ, (ξ ^ a.val) ^ (u : ZMod q).val := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [e, pow_mul, mul_comm]
  rw [h0, hu] at hsum_all
  have hsub := eq_sub_of_add_eq' hsum_all
  rw [hsub]
  split_ifs <;> ring

/-- Sum of `(ξ ^ a.val) ^ u` over `u ∈ Finset.Icc 1 (q - 1)` equals `q - 1` if `a = 0` and
`-1` otherwise. -/
theorem sum_Icc_zmod_pow_mul
    {q : ℕ} [Fact (Nat.Prime q)] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q) (a : ZMod q) :
    ∑ u ∈ Finset.Icc 1 (q - 1), (ξ ^ a.val) ^ u = if a = 0 then (q : ℂ) - 1 else -1 := by
  have hq1 : 1 ≤ q := (Fact.out : Nat.Prime q).one_le
  let toUnit : ∀ u ∈ Finset.Icc 1 (q - 1), (ZMod q)ˣ := fun u hu ↦
    Units.mk0 (u : ZMod q) (by
      have hmem := Finset.mem_Icc.mp hu
      intro h0
      have hdvd : q ∣ u := (ZMod.natCast_eq_zero_iff u q).mp h0
      have hle : q ≤ u := Nat.le_of_dvd (by omega) hdvd
      omega)
  have hbij : ∑ u ∈ Finset.Icc 1 (q - 1), (ξ ^ a.val) ^ u =
      ∑ u : (ZMod q)ˣ, (ξ ^ a.val) ^ (u : ZMod q).val := by
    refine Finset.sum_bij (fun u hu ↦ toUnit u hu) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := Finset.mem_Icc.mp hu₁
      have h2 := Finset.mem_Icc.mp hu₂
      have hu₁q : u₁ < q := by omega
      have hu₂q : u₂ < q := by omega
      have hv : ((u₁ : ZMod q).val) = ((u₂ : ZMod q).val) :=
        congrArg ZMod.val (congrArg Units.val heq)
      rwa [ZMod.val_natCast_of_lt hu₁q, ZMod.val_natCast_of_lt hu₂q] at hv
    · intro v _
      have hv0 : (v : ZMod q).val ≠ 0 := by
        intro h0
        apply v.ne_zero
        exact (ZMod.val_eq_zero v.1).mp h0
      have hv_lt : (v : ZMod q).val < q := ZMod.val_lt _
      refine ⟨(v : ZMod q).val, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hv0, by omega⟩, ?_⟩
      ext
      simp [toUnit]
    · intro u hu
      have h1 := Finset.mem_Icc.mp hu
      have huq : u < q := by omega
      simp [toUnit, Nat.mod_eq_of_lt huq]
  rw [hbij, sum_units_zmod_pow_mul hξ a]

private lemma vilenkinKernel_smul_eq_pow {q s : ℕ} [NeZero q] {ξ : ℂ} (hξ : ξ ^ q = 1)
    (u : ZMod q) (x y : Fin s → ZMod q) :
    vilenkinKernel ξ q x (u • y) = (ξ ^ (x ⬝ᵥ y).val) ^ u.val := by
  rw [vilenkinKernel_eq_zmodChar ξ q hξ, dotProduct_smul, smul_eq_mul]
  have hmul : u * (x ⬝ᵥ y) = ((u.val * (x ⬝ᵥ y).val : ℕ) : ZMod q) := by
    simp [Nat.cast_mul]
  rw [hmul, AddChar.zmodChar_apply', mul_comm, pow_mul]

/-- Evaluation of the Vilenkin-Chrestenson transform at column `e_i` of `simplexGenMatrix α s`
for a nonzero-scalar-invariant integer function `h`. -/
theorem vilenkinTransform_simplexCol_of_smul_invariant
    {q s : ℕ} [Fact (Nat.Prime q)] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    (α : Fin q ≃ ZMod q) (h : (Fin s → ZMod q) → ℤ)
    (h_inv : ∀ (u : ZMod q) (x : Fin s → ZMod q), u ≠ 0 → h (u • x) = h x)
    (i : Fin (TauCeti.qarySimplexLength q s)) :
    vilenkinTransform ξ q (fun x ↦ (h x : ℂ)) ((simplexGenMatrix α s).col i) =
      ((h 0 + ∑ j : Fin (TauCeti.qarySimplexLength q s),
        h ((simplexGenMatrix α s).col j) *
          (if simplexGramMatrix α s i j = 0 then (q : ℤ) - 1 else -1) : ℤ) : ℂ) := by
  rw [vilenkinTransform_def, sum_fin_field_eq_zero_add_sum_simplexCols α s
    (fun x ↦ (h x : ℂ) * vilenkinKernel ξ q ((simplexGenMatrix α s).col i) x)]
  simp only [vilenkinKernel_zero_right, mul_one]
  have hsum :
      ∑ j : Fin (TauCeti.qarySimplexLength q s), ∑ u : (ZMod q)ˣ,
          (h ((u : ZMod q) • (simplexGenMatrix α s).col j) : ℂ) *
            vilenkinKernel ξ q ((simplexGenMatrix α s).col i)
              ((u : ZMod q) • (simplexGenMatrix α s).col j) =
        ∑ j : Fin (TauCeti.qarySimplexLength q s),
          (h ((simplexGenMatrix α s).col j) : ℂ) *
            ((if simplexGramMatrix α s i j = 0 then (q : ℤ) - 1 else -1 : ℤ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner :
        ∑ u : (ZMod q)ˣ,
            (h ((u : ZMod q) • (simplexGenMatrix α s).col j) : ℂ) *
              vilenkinKernel ξ q ((simplexGenMatrix α s).col i)
                ((u : ZMod q) • (simplexGenMatrix α s).col j) =
          (h ((simplexGenMatrix α s).col j) : ℂ) *
            ∑ u : (ZMod q)ˣ, (ξ ^ (simplexGramMatrix α s i j).val) ^ (u : ZMod q).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [h_inv (u : ZMod q) ((simplexGenMatrix α s).col j) u.ne_zero,
        vilenkinKernel_smul_eq_pow hξ.pow_eq_one, simplexGramMatrix_apply]
    rw [hinner, sum_units_zmod_pow_mul hξ]
    congr 1
    split_ifs <;> simp
  rw [hsum]
  push_cast
  rfl

/-- Nonzero-scalar invariance of the Vilenkin-Chrestenson transform: if `h(u • x) = h(x)` for all
`u ≠ 0` in `ZMod q` (`q` prime), then `ĥ(u • ω) = ĥ(ω)` for all `u ≠ 0`. -/
theorem vilenkinTransform_smul_invariant
    {q s : ℕ} [Fact (Nat.Prime q)] {ξ : ℂ} (hξ : ξ ^ q = 1)
    (h : (Fin s → ZMod q) → ℂ)
    (h_inv : ∀ (u : ZMod q) (x : Fin s → ZMod q), u ≠ 0 → h (u • x) = h x)
    (u : ZMod q) (hu : u ≠ 0) (ω : Fin s → ZMod q) :
    vilenkinTransform ξ q h (u • ω) = vilenkinTransform ξ q h ω := by
  let e : (Fin s → ZMod q) ≃ (Fin s → ZMod q) :=
    { toFun := fun x ↦ u • x
      invFun := fun x ↦ u⁻¹ • x
      left_inv := fun x ↦ inv_smul_smul₀ hu x
      right_inv := fun x ↦ smul_inv_smul₀ hu x }
  rw [vilenkinTransform_def, vilenkinTransform_def]
  calc
    ∑ x : Fin s → ZMod q, h x * vilenkinKernel ξ q (u • ω) x
      = ∑ x : Fin s → ZMod q, h (u • x) * vilenkinKernel ξ q ω (u • x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [h_inv u x hu, vilenkinKernel_smul_left ξ q hξ]
    _ = ∑ y : Fin s → ZMod q, h y * vilenkinKernel ξ q ω y :=
          Fintype.sum_equiv e (fun x ↦ h (u • x) * vilenkinKernel ξ q ω (u • x))
            (fun y ↦ h y * vilenkinKernel ξ q ω y) (fun _ ↦ rfl)

/-- Integer-valued Vilenkin-Chrestenson transform of a nonzero-scalar-invariant function
`h : (Fin s → ZMod q) → ℤ`, defined by `(q * ∑_{ω · x = 0} h(x) - ∑_x h(x)) / (q - 1)`. -/
def vilenkinTransformInt (q : ℕ) [NeZero q] {s : ℕ} (h : (Fin s → ZMod q) → ℤ)
    (ω : Fin s → ZMod q) : ℤ :=
  ((q : ℤ) * (∑ x : Fin s → ZMod q, if ω ⬝ᵥ x = 0 then h x else 0) -
    ∑ x : Fin s → ZMod q, h x) / ((q : ℤ) - 1)

/-- Definitional expansion of `vilenkinTransformInt`. -/
theorem vilenkinTransformInt_def (q : ℕ) [NeZero q] {s : ℕ} (h : (Fin s → ZMod q) → ℤ)
    (ω : Fin s → ZMod q) :
    vilenkinTransformInt q h ω =
      ((q : ℤ) * (∑ x : Fin s → ZMod q, if ω ⬝ᵥ x = 0 then h x else 0) -
        ∑ x : Fin s → ZMod q, h x) / ((q : ℤ) - 1) := by
  rfl

/-- Nonzero-scalar invariance of `vilenkinTransformInt`. -/
theorem vilenkinTransformInt_smul {q s : ℕ} [Fact (Nat.Prime q)]
    (h : (Fin s → ZMod q) → ℤ) (u : ZMod q) (hu : u ≠ 0) (ω : Fin s → ZMod q) :
    vilenkinTransformInt q h (u • ω) = vilenkinTransformInt q h ω := by
  simp only [vilenkinTransformInt_def, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hu]

/-- Integrality of the Vilenkin-Chrestenson transform of a nonzero-scalar-invariant integer
function: `ĥ(ω) = (vilenkinTransformInt q h ω : ℂ)`. -/
theorem vilenkinTransform_eq_int_of_smul_invariant
    {q s : ℕ} [Fact (Nat.Prime q)] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    (h : (Fin s → ZMod q) → ℤ)
    (h_inv : ∀ (u : ZMod q) (x : Fin s → ZMod q), u ≠ 0 → h (u • x) = h x)
    (ω : Fin s → ZMod q) :
    vilenkinTransform ξ q (fun x ↦ (h x : ℂ)) ω = (vilenkinTransformInt q h ω : ℂ) := by
  let α : Fin q ≃ ZMod q := (ZMod.finEquiv q).toEquiv
  let e := fun j : Fin (TauCeti.qarySimplexLength q s) ↦ (simplexGenMatrix α s).col j
  let g : (Fin s → ZMod q) → ℤ := fun x ↦ if ω ⬝ᵥ x = 0 then h x else 0
  have hg_inv : ∀ (u : ZMod q) (x : Fin s → ZMod q), u ≠ 0 → g (u • x) = g x := by
    intro u x hu
    simp only [g, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right hu, h_inv u x hu]
  have h0_zero : ω ⬝ᵥ (0 : Fin s → ZMod q) = 0 := dotProduct_zero ω
  have hsum_g : ∑ x : Fin s → ZMod q, g x =
      h 0 + (q - 1 : ℤ) * ∑ j : Fin (TauCeti.qarySimplexLength q s), g (e j) := by
    simpa [g, h0_zero] using sum_eq_zero_add_mul_sum_simplexCols α g hg_inv
  have hsum_h : ∑ x : Fin s → ZMod q, h x =
      h 0 + (q - 1 : ℤ) * ∑ j : Fin (TauCeti.qarySimplexLength q s), h (e j) :=
    sum_eq_zero_add_mul_sum_simplexCols α h h_inv
  have hnum :
      (q : ℤ) * (∑ x : Fin s → ZMod q, g x) - ∑ x : Fin s → ZMod q, h x =
        ((q : ℤ) - 1) * (h 0 + (q : ℤ) * ∑ j, g (e j) - ∑ j, h (e j)) := by
    rw [hsum_g, hsum_h]
    ring
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  have hqm1 : ((q : ℤ) - 1) ≠ 0 := by omega
  have hint :
      vilenkinTransformInt q h ω = h 0 + (q : ℤ) * ∑ j, g (e j) - ∑ j, h (e j) := by
    rw [vilenkinTransformInt_def]
    change ((q : ℤ) * (∑ x : Fin s → ZMod q, g x) - ∑ x : Fin s → ZMod q, h x) / ((q : ℤ) - 1) = _
    rw [hnum, Int.mul_ediv_cancel_left _ hqm1]
  have hqm1_c : ((q : ℂ) - 1) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (by omega : q ≠ 1)
  have hmul_c : ((q : ℂ) - 1) * vilenkinTransform ξ q (fun x ↦ (h x : ℂ)) ω =
      ((q : ℂ) - 1) * (vilenkinTransformInt q h ω : ℂ) := by
    have hcard : (Fintype.card (ZMod q)ˣ : ℂ) = (q : ℂ) - 1 := by
      rw [Fintype.card_units, ZMod.card, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have h_inv_c : ∀ (u : ZMod q) (x : Fin s → ZMod q), u ≠ 0 →
        ((h (u • x) : ℤ) : ℂ) = ((h x : ℤ) : ℂ) := fun u x hu ↦ by
      rw [h_inv u x hu]
    calc
      ((q : ℂ) - 1) * vilenkinTransform ξ q (fun x ↦ (h x : ℂ)) ω
        = ∑ _u : (ZMod q)ˣ, vilenkinTransform ξ q (fun x ↦ (h x : ℂ)) ω := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ = ∑ u : (ZMod q)ˣ,
            vilenkinTransform ξ q (fun x ↦ (h x : ℂ)) ((u : ZMod q) • ω) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            exact (vilenkinTransform_smul_invariant hξ.pow_eq_one _ h_inv_c
              (u : ZMod q) u.ne_zero ω).symm
      _ = ∑ x : Fin s → ZMod q, (h x : ℂ) *
            ∑ u : (ZMod q)ˣ, vilenkinKernel ξ q ((u : ZMod q) • ω) x := by
            simp_rw [vilenkinTransform_def, Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ x : Fin s → ZMod q, (h x : ℂ) * (if ω ⬝ᵥ x = 0 then (q : ℂ) - 1 else -1) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            congr 1
            have hk : ∑ u : (ZMod q)ˣ, vilenkinKernel ξ q ((u : ZMod q) • ω) x =
                ∑ u : (ZMod q)ˣ, (ξ ^ (ω ⬝ᵥ x).val) ^ (u : ZMod q).val := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [vilenkinKernel_comm, vilenkinKernel_smul_eq_pow hξ.pow_eq_one, dotProduct_comm]
            rw [hk, sum_units_zmod_pow_mul hξ]
      _ = (((q : ℤ) * (∑ x : Fin s → ZMod q, g x) - ∑ x : Fin s → ZMod q, h x : ℤ) : ℂ) := by
            push_cast
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : ω ⬝ᵥ x = 0
            · simp [g, hx]
              ring
            · simp [g, hx]
      _ = (((((q : ℤ) - 1) * vilenkinTransformInt q h ω : ℤ)) : ℂ) := by
            rw [hint, hnum]
      _ = ((q : ℂ) - 1) * (vilenkinTransformInt q h ω : ℂ) := by
            push_cast
            ring
  exact mul_left_cancel₀ hqm1_c hmul_c

/-- Reduced-distribution formula for the Vilenkin-Chrestenson transform at `e_i`: when
`α ⟨0, _⟩ = 0`, `ĥ(e_i) = h(0) + r(v_h)_i` where `v_h j = h(e_j)`. -/
theorem vilenkinTransform_simplexCol_eq_reducedDist
    {q s : ℕ} [Fact (Nat.Prime q)] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    (α : Fin q ≃ ZMod q) (h0 : α ⟨0, Nat.zero_lt_of_lt (two_le_of_equiv_field α)⟩ = 0)
    (h : (Fin s → ZMod q) → ℤ)
    (h_inv : ∀ (u : ZMod q) (x : Fin s → ZMod q), u ≠ 0 → h (u • x) = h x)
    (i : Fin (TauCeti.qarySimplexLength q s)) :
    vilenkinTransform ξ q (fun x ↦ (h x : ℂ)) ((simplexGenMatrix α s).col i) =
      ((h 0 + reducedDist α s (fun j ↦ h ((simplexGenMatrix α s).col j)) i : ℤ) : ℂ) := by
  rw [vilenkinTransform_simplexCol_of_smul_invariant hξ α h h_inv i]
  congr 2
  rw [reducedDist_eq α h0 s (fun j ↦ h ((simplexGenMatrix α s).col j))]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, supportIndicator_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- The `(1 + θ(q, s)) × (1 + θ(q, s))` block transform matrix mapping `(h(0), h(e_1), ..., h(e_θ))`
to `(ĥ(0), ĥ(e_1), ..., ĥ(e_θ))`. -/
noncomputable def reducedBlockMatrix {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (s : ℕ) :
    Matrix (Fin 1 ⊕ Fin (TauCeti.qarySimplexLength q s))
      (Fin 1 ⊕ Fin (TauCeti.qarySimplexLength q s)) ℤ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ (1 : ℤ))
    (Matrix.of fun _ _ ↦ (q : ℤ) - 1)
    (Matrix.of fun _ _ ↦ (1 : ℤ))
    ((q - 1 : ℤ) • Matrix.of (fun _ _ ↦ (1 : ℤ)) -
      (q : ℤ) • supportIndicator (simplexGramMatrix α s))

/-- Definitional expansion of `reducedBlockMatrix`. -/
theorem reducedBlockMatrix_def {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (s : ℕ) :
    reducedBlockMatrix α s =
      Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ (1 : ℤ))
        (Matrix.of fun _ _ ↦ (q : ℤ) - 1)
        (Matrix.of fun _ _ ↦ (1 : ℤ))
        ((q - 1 : ℤ) • Matrix.of (fun _ _ ↦ (1 : ℤ)) -
          (q : ℤ) • supportIndicator (simplexGramMatrix α s)) := by
  rfl

/-- Matrix-vector multiplication by `reducedBlockMatrix α s` reproduces the pair
`(h(0) + (q - 1) ∑ j, h(e_j), fun i ↦ h(0) + r(v_h)_i)`. -/
theorem reducedBlockMatrix_mulVec_eq_reducedDist
    {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    (h0 : α ⟨0, Nat.zero_lt_of_lt (two_le_of_equiv_field α)⟩ = 0) (s : ℕ)
    (h : (Fin s → F) → ℤ) :
    reducedBlockMatrix α s *ᵥ
        Sum.elim (fun _ : Fin 1 ↦ h 0) (fun j ↦ h ((simplexGenMatrix α s).col j)) =
      Sum.elim
        (fun _ : Fin 1 ↦
          h 0 + (q - 1 : ℤ) *
            ∑ j : Fin (TauCeti.qarySimplexLength q s), h ((simplexGenMatrix α s).col j))
        (fun i ↦ h 0 + reducedDist α s (fun j ↦ h ((simplexGenMatrix α s).col j)) i) := by
  rw [reducedBlockMatrix_def, Matrix.fromBlocks_mulVec]
  ext p
  rcases p with _ | i
  · simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
  · simp only [Sum.elim_inr, Function.comp_def, Sum.elim_inl]
    rw [← reducedDist_eq α h0 s (fun j ↦ h ((simplexGenMatrix α s).col j))]
    simp [Matrix.mulVec, dotProduct]

/-- Block-matrix representation of the Vilenkin-Chrestenson transform on `{0} ∪ {e_1, ..., e_θ}`
for a nonzero-scalar-invariant integer function `h`. -/
theorem reducedBlockMatrix_mulVec_eq_vilenkinTransform
    {q s : ℕ} [Fact (Nat.Prime q)] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    (α : Fin q ≃ ZMod q) (h0 : α ⟨0, Nat.zero_lt_of_lt (two_le_of_equiv_field α)⟩ = 0)
    (h : (Fin s → ZMod q) → ℤ)
    (h_inv : ∀ (u : ZMod q) (x : Fin s → ZMod q), u ≠ 0 → h (u • x) = h x) :
    (fun p : Fin 1 ⊕ Fin (TauCeti.qarySimplexLength q s) ↦
        ((reducedBlockMatrix α s *ᵥ
          Sum.elim (fun _ : Fin 1 ↦ h 0) (fun j ↦ h ((simplexGenMatrix α s).col j))) p : ℂ)) =
      Sum.elim (fun _ : Fin 1 ↦ vilenkinTransform ξ q (fun x ↦ (h x : ℂ)) 0)
        (fun i ↦ vilenkinTransform ξ q (fun x ↦ (h x : ℂ)) ((simplexGenMatrix α s).col i)) := by
  rw [reducedBlockMatrix_mulVec_eq_reducedDist α h0 s h]
  ext p
  rcases p with _ | i
  · simp [vilenkinTransform_zero_of_smul_invariant α h h_inv]
  · simp [vilenkinTransform_simplexCol_eq_reducedDist hξ α h0 h h_inv i]

private theorem vilenkinTransform_pow_charFunParityCheck_forall_iff_simplexCols
    {q s : ℕ} [Fact (Nat.Prime q)] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    (α : Fin q ≃ ZMod q) {ι : Type*} (H : Matrix (Fin s) ι (ZMod q)) (j : ℕ) :
    (∀ y : Fin s → ZMod q, y ≠ 0 →
        vilenkinTransform ξ q
          (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ j) y ≠ 0) ↔
      (∀ i : Fin (TauCeti.qarySimplexLength q s),
        vilenkinTransform ξ q
          (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ j)
          ((simplexGenMatrix α s).col i) ≠ 0) := by
  have h1_inv : ∀ (u : ZMod q) (x : Fin s → ZMod q), u ≠ 0 →
      charFunParityCheck H (u • x) = charFunParityCheck H x :=
    fun u x hu ↦ charFunParityCheck_smul H hu x
  have h2_inv : ∀ (u : ZMod q) (ω : Fin s → ZMod q), u ≠ 0 →
      (vilenkinTransform ξ q (charFunParityCheck H) (u • ω)) ^ j =
        (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ j := by
    intro u ω hu
    rw [vilenkinTransform_smul_invariant hξ.pow_eq_one _ h1_inv u hu ω]
  constructor
  · intro hall i
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact absurd i.isLt (by simp)
    · exact hall _ (simplexGenMatrix_col_ne_zero α hs i)
  · intro hall y hy
    have hs : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      subst hs0
      exact hy (Subsingleton.elim y 0)
    obtain ⟨⟨i, u⟩, ⟨hu0, hyi⟩, _⟩ := existsUnique_simplexGenMatrix_col_smul α hs hy
    rw [hyi, vilenkinTransform_smul_invariant hξ.pow_eq_one _ h2_inv u hu0]
    exact hall i

/-- Projective covering-radius characterization over an odd prime field `ZMod q`: it suffices to
test nonvanishing of the double transform of `(ĥ_H)^j` on the columns of `simplexGenMatrix α s`. -/
theorem coveringRadius_eq_sInf_vilenkinTransform_simplexCols
    {q s : ℕ} [Fact (Nat.Prime q)] (hq_odd : q ≠ 2) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    (α : Fin q ≃ ZMod q) {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode (ZMod q) ι}
    {H : Matrix (Fin s) ι (ZMod q)} (hH : C.IsParityCheckMatrix H)
    (hs : s = Fintype.card ι - Module.finrank (ZMod q) C) :
    TauCeti.coveringRadius (C : Set (ι → ZMod q)) =
      sInf {j : ℕ | ∀ i : Fin (TauCeti.qarySimplexLength q s),
        vilenkinTransform ξ q
          (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ j)
          ((simplexGenMatrix α s).col i) ≠ 0} := by
  rw [coveringRadius_eq_sInf_vilenkinTransform hq_odd hξ hH hs]
  congr 1
  ext j
  exact vilenkinTransform_pow_charFunParityCheck_forall_iff_simplexCols hξ α H j

/-- Projective covering-radius characterization over an odd prime field `ZMod q` assuming linearly
independent rows of `H`. -/
theorem coveringRadius_eq_sInf_vilenkinTransform_simplexCols_of_linearIndependent
    {q s : ℕ} [Fact (Nat.Prime q)] (hq_odd : q ≠ 2) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    (α : Fin q ≃ ZMod q) {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode (ZMod q) ι}
    {H : Matrix (Fin s) ι (ZMod q)} (hH : C.IsParityCheckMatrix H)
    (hli : LinearIndependent (ZMod q) H.row) :
    TauCeti.coveringRadius (C : Set (ι → ZMod q)) =
      sInf {j : ℕ | ∀ i : Fin (TauCeti.qarySimplexLength q s),
        vilenkinTransform ξ q
          (fun ω ↦ (vilenkinTransform ξ q (charFunParityCheck H) ω) ^ j)
          ((simplexGenMatrix α s).col i) ≠ 0} := by
  rw [coveringRadius_eq_sInf_vilenkinTransform_of_linearIndependent hq_odd hξ hH hli]
  congr 1
  ext j
  exact vilenkinTransform_pow_charFunParityCheck_forall_iff_simplexCols hξ α H j

end ProjectiveReduction

end Papers.arxiv_2202_12111
