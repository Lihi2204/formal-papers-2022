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

public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Simplex Generator Matrix, Characteristic Vector, and Reduced Distribution

Formalizes the simplex-code generator matrix, characteristic vector, support-indicator Gram
multiplication, composition matrix, and reduced distribution matrix from Section 3 of
Piperkov, Bouyukliev, and Bouyuklieva (arXiv:2202.12111v1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_12111.exists_field_enum`,
  `Papers.arxiv_2202_12111.zmod_finEquiv_zero_one`: field enumerations sending `0 ↦ 0` and
  `1 ↦ 1`.
* `Papers.arxiv_2202_12111.simplexGenMatrix`, `Papers.arxiv_2202_12111.projColIndex`:
  recursive $k \times \theta(q, k)$ generator matrix $G_k$ of the $q$-ary simplex code and the
  projective column selector.
* `Papers.arxiv_2202_12111.simplexGenMatrix_col_ne_zero`,
  `Papers.arxiv_2202_12111.simplexGenMatrix_col_nonproportional`,
  `Papers.arxiv_2202_12111.existsUnique_simplexGenMatrix_col_smul`,
  `Papers.arxiv_2202_12111.linearIndependent_simplexGenMatrix_row`,
  `Papers.arxiv_2202_12111.finrank_generatedBy_simplexGenMatrix`,
  `Papers.arxiv_2202_12111.isFullLength_generatedBy_simplexGenMatrix`,
  `Papers.arxiv_2202_12111.isMonomialEquivalent_generatedBy_simplexGenMatrix`,
  `Papers.arxiv_2202_12111.hammingNorm_eq_of_mem_generatedBy_simplexGenMatrix`,
  `Papers.arxiv_2202_12111.weightDistribution_generatedBy_simplexGenMatrix`: projective column
  maximality, linear independence, full length, monomial equivalence with `TauCeti.simplexCode`,
  constant nonzero weight $q^{k-1}$, and weight distribution of $\mathcal{S}_{q,k}$.
* `Papers.arxiv_2202_12111.charVec`, `Papers.arxiv_2202_12111.charVec_simplexGenMatrix`,
  `Papers.arxiv_2202_12111.sum_charVec_eq_card`,
  `Papers.arxiv_2202_12111.charVec_monomial_invariant`,
  `Papers.arxiv_2202_12111.isMonomialEquivalent_of_charVec_eq`,
  `Papers.arxiv_2202_12111.weightDistribution_eq_of_charVec_eq`: characteristic vector
  $\chi(C, G)$, coordinate-sum identity, monomial invariance, and restoration of monomially
  equivalent codes and weight distributions.
* `Papers.arxiv_2202_12111.simplexGramMatrix`, `Papers.arxiv_2202_12111.supportIndicator`,
  `Papers.arxiv_2202_12111.row_simplexGenMatrix_transpose_mul_spec`: $M_k = G_k^T G_k$,
  $\mathcal{N}(M_k)$, maximal nonproportional codeword rows of $G_k^T G$, and row weight formula
  $\mathrm{wt}((G_k^T G)_i) = (\mathcal{N}(M_k) \chi^T)_i$.
* `Papers.arxiv_2202_12111.compRow`, `Papers.arxiv_2202_12111.compMatrix`,
  `Papers.arxiv_2202_12111.reducedRow`, `Papers.arxiv_2202_12111.reducedDiffMatrix`,
  `Papers.arxiv_2202_12111.reducedMatrix`, `Papers.arxiv_2202_12111.reducedDist`,
  `Papers.arxiv_2202_12111.reducedDist_eq`: composition $m^{[v]}$, reduced matrix
  $M_k^{[v]_r}$, difference-matrix identity, and $r(v) = [(q - 1)J - q\mathcal{N}(M_k)]v^T$.

## Source correspondence

* `main.tex`, Section 3 (lines 175–251):
  * Recursive simplex generator matrix $G_k$ (lines 178–186): `simplexGenMatrix` and its column,
    rank, simplex-equivalence, constant-weight, and weight-distribution theorems.
  * Characteristic vector $\chi(C, G)$ (lines 191–202): `charVec`, `sum_charVec_eq_card`,
    `charVec_monomial_invariant`, `isMonomialEquivalent_of_charVec_eq`,
    `weightDistribution_eq_of_charVec_eq`.
  * Gram matrix and row weights (line 203): `simplexGramMatrix`, `supportIndicator`,
    `row_simplexGenMatrix_transpose_mul_spec`.
  * Composition, reduced matrix, and reduced distribution (lines 206–248): `compRow`,
    `compMatrix`, `reducedRow`, `reducedDiffMatrix`, `reducedMatrix`, `reducedDist`,
    `supportIndicator_simplexGramMatrix_mulVec_apply`, `sum_reducedRow`, `reducedDist_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_12111

open Finset Matrix

/-! ### Field enumerations and auxiliary arithmetic -/

/-- Any `q` indexing a field `F` via `α : Fin q ≃ F` satisfies `2 ≤ q`. -/
theorem two_le_of_equiv_field {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) : 2 ≤ q := by
  have hne : α.symm 0 ≠ α.symm 1 := fun h ↦ zero_ne_one (α.symm.injective h)
  have hcard : 2 ≤ (Finset.univ : Finset (Fin q)).card :=
    Finset.one_lt_card.mpr ⟨α.symm 0, Finset.mem_univ _, α.symm 1, Finset.mem_univ _, hne⟩
  simpa using hcard

/-- For `1 ≤ k`, `TauCeti.qarySimplexLength q k` is positive. -/
theorem qarySimplexLength_pos {q k : ℕ} (hk : 1 ≤ k) :
    0 < TauCeti.qarySimplexLength q k := by
  rw [TauCeti.qarySimplexLength_def]
  calc
    0 < q ^ 0 := by simp
    _ ≤ ∑ i ∈ Finset.range k, q ^ i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk)

/-- Commuted recursive length identity `θ(q, k + 2) = q * θ(q, k + 1) + 1`. -/
theorem qarySimplexLength_succ_comm (q k : ℕ) :
    TauCeti.qarySimplexLength q (k + 2) = q * TauCeti.qarySimplexLength q (k + 1) + 1 :=
  (TauCeti.qarySimplexLength_succ' q (k + 1)).trans (Nat.add_comm _ _)

/-- Every finite field `F` admits an enumeration `α : Fin |F| ≃ F` sending `0 ↦ 0` and `1 ↦ 1`. -/
theorem exists_field_enum (F : Type*) [Field F] [Fintype F] :
    ∃ α : Fin (Fintype.card F) ≃ F, α 0 = 0 ∧ α 1 = 1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h01 : (0 : Fin (Fintype.card F)) ≠ 1 := Fin.ne_of_val_ne (by
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < Fintype.card F)]
    exact Nat.zero_ne_one)
  let α₀ : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let α₁ : Fin (Fintype.card F) ≃ F :=
    (Equiv.swap (0 : Fin (Fintype.card F)) (α₀.symm 0)).trans α₀
  have hα₁0 : α₁ 0 = 0 := by simp [α₁]
  have hne0 : α₁.symm 1 ≠ 0 := by
    intro h
    have h1 := congrArg α₁ h
    rw [Equiv.apply_symm_apply, hα₁0] at h1
    exact one_ne_zero h1
  let α₂ : Fin (Fintype.card F) ≃ F :=
    (Equiv.swap (1 : Fin (Fintype.card F)) (α₁.symm 1)).trans α₁
  refine ⟨α₂, ?_, ?_⟩
  · simp [α₂, Equiv.swap_apply_of_ne_of_ne h01 hne0.symm, hα₁0]
  · simp [α₂]

/-- On `ZMod q` with `2 ≤ q`, the standard enumeration `(ZMod.finEquiv q).toEquiv` maps `0 ↦ 0`
and `1 ↦ 1`. -/
theorem zmod_finEquiv_zero_one (q : ℕ) (hq : 2 ≤ q) :
    have : NeZero q := ⟨by omega⟩
    (ZMod.finEquiv q).toEquiv 0 = 0 ∧ (ZMod.finEquiv q).toEquiv 1 = 1 := by
  have : NeZero q := ⟨by omega⟩
  exact ⟨map_zero (ZMod.finEquiv q), map_one (ZMod.finEquiv q)⟩

/-! ### Recursive simplex generator matrix and projective column properties -/

/-- The recursive $k \times \theta(q, k)$ generator matrix $G_k$ of the $q$-ary simplex code
relative to a field enumeration `α : Fin q ≃ F`: $G_1 = (1)$ and for $k \ge 2$,
$G_k$ concatenates columns `(α u, G_{k-1}.col j')` for `(u, j') : Fin q × Fin θ(q, k-1)`
followed by the unit column `(1, 0, ..., 0)^T`. -/
def simplexGenMatrix {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) :
    (k : ℕ) → Matrix (Fin k) (Fin (TauCeti.qarySimplexLength q k)) F
  | 0 => Matrix.of fun i _ ↦ Fin.elim0 i
  | 1 => Matrix.of fun _ _ ↦ (1 : F)
  | k + 2 =>
    Matrix.of fun i j ↦
      Fin.lastCases
        (Fin.cons (α := fun _ ↦ F) (1 : F) (0 : Fin (k + 1) → F) i)
        (fun p ↦
          let up := finProdFinEquiv.symm p
          Fin.cons (α := fun _ ↦ F) (α up.1) (fun r ↦ simplexGenMatrix α (k + 1) r up.2) i)
        (Fin.cast (qarySimplexLength_succ_comm q k) j)

/-- Definitional unfolding of `simplexGenMatrix` at `k = 0`. -/
theorem simplexGenMatrix_zero_def {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) :
    simplexGenMatrix α 0 = Matrix.of fun i _ ↦ Fin.elim0 i := (rfl)

/-- Definitional unfolding of `simplexGenMatrix` at `k = 1`. -/
theorem simplexGenMatrix_one_def {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) :
    simplexGenMatrix α 1 = Matrix.of fun _ _ ↦ (1 : F) := (rfl)

/-- Every entry of the `1 × 1` simplex generator matrix `simplexGenMatrix α 1` is `1`. -/
@[simp, grind =]
theorem simplexGenMatrix_one_apply {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    (i : Fin 1) (j : Fin (TauCeti.qarySimplexLength q 1)) :
    simplexGenMatrix α 1 i j = 1 := by
  rw [simplexGenMatrix_one_def]
  rfl

/-- The last column of `simplexGenMatrix α (k + 2)` is `(1, 0, ..., 0)`. -/
theorem simplexGenMatrix_col_last {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ) :
    (simplexGenMatrix α (k + 2)).col
      (Fin.cast (qarySimplexLength_succ_comm q k).symm
        (Fin.last (q * TauCeti.qarySimplexLength q (k + 1)))) =
      Fin.cons (1 : F) (0 : Fin (k + 1) → F) := by
  ext i
  simp [simplexGenMatrix, Matrix.col_apply]

/-- The `(u, j')`-th column of `simplexGenMatrix α (k + 2)` prepends `α u` to column `j'` of
`simplexGenMatrix α (k + 1)`. -/
theorem simplexGenMatrix_col_castSucc {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ)
    (u : Fin q) (j' : Fin (TauCeti.qarySimplexLength q (k + 1))) :
    (simplexGenMatrix α (k + 2)).col
      (Fin.cast (qarySimplexLength_succ_comm q k).symm
        (Fin.castSucc (finProdFinEquiv (u, j')))) =
      Fin.cons (α u) ((simplexGenMatrix α (k + 1)).col j') := by
  ext i
  have hcast : Fin.cast (qarySimplexLength_succ_comm q k)
      (Fin.cast (qarySimplexLength_succ_comm q k).symm
        (Fin.castSucc (finProdFinEquiv (u, j')))) =
      Fin.castSucc (finProdFinEquiv (u, j')) := Fin.ext rfl
  simp only [simplexGenMatrix, Matrix.col_apply, Matrix.of_apply, hcast, Fin.lastCases_castSucc,
    Equiv.symm_apply_apply]
  cases i using Fin.cases <;> rfl

private lemma fin_simplex_succ_cases {q k : ℕ} (j : Fin (TauCeti.qarySimplexLength q (k + 2))) :
    j = Fin.cast (qarySimplexLength_succ_comm q k).symm
          (Fin.last (q * TauCeti.qarySimplexLength q (k + 1))) ∨
      ∃ (u : Fin q) (j' : Fin (TauCeti.qarySimplexLength q (k + 1))),
        j = Fin.cast (qarySimplexLength_succ_comm q k).symm
          (Fin.castSucc (finProdFinEquiv (u, j'))) := by
  rcases Fin.eq_castSucc_or_eq_last (Fin.cast (qarySimplexLength_succ_comm q k) j) with
    ⟨p, hp⟩ | hp
  · obtain ⟨⟨u, j'⟩, rfl⟩ := finProdFinEquiv.surjective p
    refine Or.inr ⟨u, j', ?_⟩
    exact Fin.ext (by simpa [Fin.ext_iff] using hp)
  · refine Or.inl ?_
    exact Fin.ext (by simpa [Fin.ext_iff] using hp)

private lemma smul_fin_cons {F : Type*} [Mul F] {n : ℕ} (c a : F) (v : Fin n → F) :
    c • Fin.cons (α := fun _ ↦ F) a v = Fin.cons (α := fun _ ↦ F) (c * a) (c • v) := by
  ext i
  cases i using Fin.cases with
  | zero => simp
  | succ r => simp

private lemma fin_cons_eq_zero_iff {F : Type*} [Zero F] {n : ℕ} (a : F) (v : Fin n → F) :
    Fin.cons (α := fun _ ↦ F) a v = 0 ↔ a = 0 ∧ v = 0 := by
  have h0 : (0 : Fin (n + 1) → F) = Fin.cons (α := fun _ ↦ F) 0 0 := by
    ext i
    cases i using Fin.cases <;> rfl
  rw [h0, Fin.cons_inj]

private lemma simplexGenMatrix_col_ne_zero_aux {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) :
    ∀ (k : ℕ) (j : Fin (TauCeti.qarySimplexLength q k)), (simplexGenMatrix α k).col j ≠ 0
  | 0, j => absurd j.isLt (by simp)
  | 1, j => fun h ↦ by
    have h1 := congrFun h 0
    simp only [Matrix.col_apply, simplexGenMatrix_one_apply, Pi.zero_apply] at h1
    exact one_ne_zero h1
  | k + 2, j => by
    rcases fin_simplex_succ_cases j with rfl | ⟨u, j', rfl⟩
    · rw [simplexGenMatrix_col_last]
      intro h
      rw [fin_cons_eq_zero_iff] at h
      exact one_ne_zero h.1
    · rw [simplexGenMatrix_col_castSucc]
      intro h
      rw [fin_cons_eq_zero_iff] at h
      exact simplexGenMatrix_col_ne_zero_aux α (k + 1) j' h.2

/-- Every column of `simplexGenMatrix α k` is nonzero (`1 ≤ k`). -/
theorem simplexGenMatrix_col_ne_zero {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    {k : ℕ} (_hk : 1 ≤ k) (j : Fin (TauCeti.qarySimplexLength q k)) :
    (simplexGenMatrix α k).col j ≠ 0 :=
  simplexGenMatrix_col_ne_zero_aux α k j

private lemma simplexGenMatrix_col_nonproportional_aux {F : Type*} [Field F] {q : ℕ}
    (α : Fin q ≃ F) :
    ∀ (k : ℕ) {j₁ j₂ : Fin (TauCeti.qarySimplexLength q k)}, j₁ ≠ j₂ →
      ¬ ∃ c : F, (simplexGenMatrix α k).col j₁ = c • (simplexGenMatrix α k).col j₂
  | 0, j₁, _, _, _ => absurd j₁.isLt (by simp)
  | 1, j₁, j₂, hj, _ => by
    exfalso
    exact hj (Fin.ext (by
      have h1 : j₁.1 < 1 := by simpa using j₁.isLt
      have h2 : j₂.1 < 1 := by simpa using j₂.isLt
      omega))
  | k + 2, j₁, j₂, hj, ⟨c, hEq⟩ => by
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hEq
      exact simplexGenMatrix_col_ne_zero_aux α (k + 2) j₁ hEq
    rcases fin_simplex_succ_cases j₁ with rfl | ⟨u₁, j₁', rfl⟩ <;>
      rcases fin_simplex_succ_cases j₂ with rfl | ⟨u₂, j₂', rfl⟩
    · exact hj rfl
    · rw [simplexGenMatrix_col_last, simplexGenMatrix_col_castSucc, smul_fin_cons,
        Fin.cons_inj] at hEq
      have htail : (simplexGenMatrix α (k + 1)).col j₂' = 0 := by
        simpa [hc0] using hEq.2.symm
      exact simplexGenMatrix_col_ne_zero_aux α (k + 1) j₂' htail
    · rw [simplexGenMatrix_col_castSucc, simplexGenMatrix_col_last, smul_fin_cons,
        Fin.cons_inj] at hEq
      have htail : (simplexGenMatrix α (k + 1)).col j₁' = 0 := by
        simpa using hEq.2
      exact simplexGenMatrix_col_ne_zero_aux α (k + 1) j₁' htail
    · rw [simplexGenMatrix_col_castSucc, simplexGenMatrix_col_castSucc, smul_fin_cons,
        Fin.cons_inj] at hEq
      have hj' : j₁' = j₂' := by
        by_contra hne
        exact simplexGenMatrix_col_nonproportional_aux α (k + 1) hne ⟨c, hEq.2⟩
      subst hj'
      have hne0 := simplexGenMatrix_col_ne_zero_aux α (k + 1) j₁'
      obtain ⟨r, hr⟩ : ∃ r, (simplexGenMatrix α (k + 1)).col j₁' r ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hne0 (funext h0)
      have hc1 : c = 1 := by
        have hcr : (simplexGenMatrix α (k + 1)).col j₁' r =
            c * (simplexGenMatrix α (k + 1)).col j₁' r := by
          simpa using congrFun hEq.2 r
        calc
          c = (c * (simplexGenMatrix α (k + 1)).col j₁' r) *
              ((simplexGenMatrix α (k + 1)).col j₁' r)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hr, mul_one]
          _ = (simplexGenMatrix α (k + 1)).col j₁' r *
              ((simplexGenMatrix α (k + 1)).col j₁' r)⁻¹ := by rw [← hcr]
          _ = 1 := mul_inv_cancel₀ hr
      subst hc1
      have hu : u₁ = u₂ := α.injective (by simpa using hEq.1)
      subst hu
      exact hj rfl

/-- Distinct columns of `simplexGenMatrix α k` are pairwise linearly independent (nonproportional).
-/
theorem simplexGenMatrix_col_nonproportional {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    {k : ℕ} (_hk : 1 ≤ k) {j₁ j₂ : Fin (TauCeti.qarySimplexLength q k)} (hj : j₁ ≠ j₂) :
    ¬ ∃ c : F, (simplexGenMatrix α k).col j₁ = c • (simplexGenMatrix α k).col j₂ :=
  simplexGenMatrix_col_nonproportional_aux α k hj

private lemma exists_simplexGenMatrix_col_smul_aux {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) :
    ∀ {k : ℕ} {v : Fin k → F}, v ≠ 0 →
      ∃ (j : Fin (TauCeti.qarySimplexLength q k)) (c : F),
        c ≠ 0 ∧ v = c • (simplexGenMatrix α k).col j
  | 0, v, hv => absurd (Subsingleton.elim v 0) hv
  | 1, v, hv => by
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by
      rw [Subsingleton.elim i 0, h0]; rfl)
    refine ⟨⟨0, qarySimplexLength_pos (by omega)⟩, v 0, hv0, funext fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0]
    simp [Matrix.col_apply]
  | k + 2, v, hv => by
    by_cases htail : Fin.tail v = 0
    · have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        rw [← Fin.cons_self_tail v]
        change Fin.cons (α := fun _ ↦ F) (v 0) (Fin.tail v) = 0
        rw [fin_cons_eq_zero_iff]
        exact ⟨h0, htail⟩
      refine ⟨Fin.cast (qarySimplexLength_succ_comm q k).symm
        (Fin.last (q * TauCeti.qarySimplexLength q (k + 1))), v 0, hv0, ?_⟩
      rw [simplexGenMatrix_col_last, smul_fin_cons, smul_zero, mul_one, ← htail,
        ← Fin.cons_self_tail v]
      rfl
    · obtain ⟨j', c, hc0, hvt⟩ := exists_simplexGenMatrix_col_smul_aux α htail
      let u : Fin q := α.symm (c⁻¹ * v 0)
      refine ⟨Fin.cast (qarySimplexLength_succ_comm q k).symm
        (Fin.castSucc (finProdFinEquiv (u, j'))), c, hc0, ?_⟩
      rw [simplexGenMatrix_col_castSucc, smul_fin_cons]
      have hu : c * α u = v 0 := by
        simp [u, ← mul_assoc, mul_inv_cancel₀ hc0]
      rw [hu, ← hvt, ← Fin.cons_self_tail v]
      rfl

/-- Every nonzero vector `v : Fin k → F` is proportional to a unique column of
`simplexGenMatrix α k` with a unique nonzero scalar (`1 ≤ k`). -/
theorem existsUnique_simplexGenMatrix_col_smul {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → F} (hv : v ≠ 0) :
    ∃! p : Fin (TauCeti.qarySimplexLength q k) × F,
      p.2 ≠ 0 ∧ v = p.2 • (simplexGenMatrix α k).col p.1 := by
  obtain ⟨j, c, hc0, hvc⟩ := exists_simplexGenMatrix_col_smul_aux α hv
  refine ⟨(j, c), ⟨hc0, hvc⟩, ?_⟩
  rintro ⟨j', c'⟩ ⟨hc'0, hvc'⟩
  have hcol : (simplexGenMatrix α k).col j = (c⁻¹ * c') • (simplexGenMatrix α k).col j' := by
    calc
      (simplexGenMatrix α k).col j = c⁻¹ • v := by rw [hvc, inv_smul_smul₀ hc0]
      _ = (c⁻¹ * c') • (simplexGenMatrix α k).col j' := by rw [hvc', smul_smul]
  have hj : j' = j := by
    by_contra hne
    exact simplexGenMatrix_col_nonproportional α hk (Ne.symm hne) ⟨c⁻¹ * c', hcol⟩
  rcases hj with rfl
  have hcc' : c = c' := by
    have h0 : (c - c') • (simplexGenMatrix α k).col j' = 0 := by
      rw [sub_smul, ← hvc, ← hvc', sub_self]
    have hcol0 := smul_eq_zero.mp h0
    exact sub_eq_zero.mp (hcol0.resolve_right (simplexGenMatrix_col_ne_zero α hk j'))
  exact Prod.ext rfl hcc'.symm

/-- Maps a nonzero vector `v : Fin k → F` (`1 ≤ k`) to the unique column index of
`simplexGenMatrix α k` proportional to `v`, defaulting to index `0` at `v = 0`. -/
noncomputable def projColIndex {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) {k : ℕ}
    (hk : 1 ≤ k) (v : Fin k → F) : Fin (TauCeti.qarySimplexLength q k) := by
  classical
  exact if hv : v = 0 then ⟨0, qarySimplexLength_pos hk⟩
    else (existsUnique_simplexGenMatrix_col_smul α hk hv).exists.choose.1

/-- Definitional characterization of `projColIndex` on nonzero vectors. -/
theorem projColIndex_spec {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) {k : ℕ}
    (hk : 1 ≤ k) {v : Fin k → F} (hv : v ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ v = c • (simplexGenMatrix α k).col (projColIndex α hk v) := by
  classical
  have h := (existsUnique_simplexGenMatrix_col_smul α hk hv).exists.choose_spec
  refine ⟨(existsUnique_simplexGenMatrix_col_smul α hk hv).exists.choose.2, h.1, ?_⟩
  simpa [projColIndex, hv] using h.2

/-- If `v = c • (simplexGenMatrix α k).col j` with `v ≠ 0`, then `projColIndex α hk v = j`. -/
theorem projColIndex_eq_of_eq_smul {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) {k : ℕ}
    (hk : 1 ≤ k) {v : Fin k → F} (hv : v ≠ 0) {j : Fin (TauCeti.qarySimplexLength q k)}
    {c : F} (hc : c ≠ 0) (h : v = c • (simplexGenMatrix α k).col j) :
    projColIndex α hk v = j := by
  obtain ⟨c₀, hc₀, hv₀⟩ := projColIndex_spec α hk hv
  have huniq := existsUnique_simplexGenMatrix_col_smul α hk hv
  have h1 := huniq.unique (y₁ := (projColIndex α hk v, c₀)) (y₂ := (j, c)) ⟨hc₀, hv₀⟩ ⟨hc, h⟩
  exact congrArg Prod.fst h1

/-- `projColIndex` evaluates column `j` of `simplexGenMatrix α k` to `j`. -/
@[simp, grind =]
theorem projColIndex_col {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) {k : ℕ}
    (hk : 1 ≤ k) (j : Fin (TauCeti.qarySimplexLength q k)) :
    projColIndex α hk ((simplexGenMatrix α k).col j) = j :=
  projColIndex_eq_of_eq_smul α hk (simplexGenMatrix_col_ne_zero α hk j) one_ne_zero
    (one_smul F _).symm

/-- `projColIndex` is invariant under nonzero scalar multiplication. -/
@[simp, grind =]
theorem projColIndex_smul {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) {k : ℕ}
    (hk : 1 ≤ k) (v : Fin k → F) {c : F} (hc : c ≠ 0) :
    projColIndex α hk (c • v) = projColIndex α hk v := by
  by_cases hv : v = 0
  · simp [projColIndex, hv]
  · have hcv : c • v ≠ 0 := smul_ne_zero hc hv
    obtain ⟨d, hd, hvd⟩ := projColIndex_spec α hk hv
    have hcd : c • v = (c * d) • (simplexGenMatrix α k).col (projColIndex α hk v) := by
      conv_lhs => rw [hvd]
      rw [smul_smul]
    exact projColIndex_eq_of_eq_smul α hk hcv (mul_ne_zero hc hd) hcd

/-- The rows of `simplexGenMatrix α k` are linearly independent (`1 ≤ k`). -/
theorem linearIndependent_simplexGenMatrix_row {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    {k : ℕ} (hk : 1 ≤ k) :
    LinearIndependent F (simplexGenMatrix α k).row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha r
  have hr : (Pi.single r (1 : F) : Fin k → F) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 r
    simp only [Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  obtain ⟨⟨j, c⟩, -, hj⟩ := (existsUnique_simplexGenMatrix_col_smul α hk hr).exists
  have hsum : a ⬝ᵥ (simplexGenMatrix α k).col j = 0 := by
    simpa [dotProduct, Matrix.row_apply] using congrFun ha j
  calc
    a r = a ⬝ᵥ Pi.single r (1 : F) := by simp [dotProduct, Pi.single_apply]
    _ = a ⬝ᵥ (c • (simplexGenMatrix α k).col j) := by rw [hj]
    _ = c * (a ⬝ᵥ (simplexGenMatrix α k).col j) := dotProduct_smul c a _
    _ = 0 := by rw [hsum, mul_zero]

/-- The simplex code generated by `simplexGenMatrix α k` has dimension `k` (`1 ≤ k`). -/
theorem finrank_generatedBy_simplexGenMatrix {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank F (simplexGenMatrix α k).generatedBy = k := by
  rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card
    (linearIndependent_simplexGenMatrix_row α hk), Fintype.card_fin]

/-- The code `(simplexGenMatrix α k).generatedBy` is monomially equivalent to the intrinsic
projective simplex code `TauCeti.simplexCode F (Fin k → F)` (`1 ≤ k`). -/
theorem isMonomialEquivalent_generatedBy_simplexGenMatrix {F : Type*} [Field F] {q : ℕ}
    (α : Fin q ≃ F) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.IsMonomialEquivalent (TauCeti.simplexCode F (Fin k → F))
      (simplexGenMatrix α k).generatedBy := by
  let f : Fin (TauCeti.qarySimplexLength q k) → Projectivization F (Fin k → F) :=
    fun j ↦ Projectivization.mk F ((simplexGenMatrix α k).col j)
      (simplexGenMatrix_col_ne_zero α hk j)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
    by_contra hne
    exact simplexGenMatrix_col_nonproportional α hk hne ⟨c, hc.symm⟩
  have hf_surj : Function.Surjective f := by
    intro p
    induction p using Projectivization.ind with | h v hv =>
    obtain ⟨⟨j, c⟩, hc0, hvc⟩ := (existsUnique_simplexGenMatrix_col_smul α hk hv).exists
    refine ⟨j, ?_⟩
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨c⁻¹, by
      rw [hvc, inv_smul_smul₀ hc0]⟩
  let e : Fin (TauCeti.qarySimplexLength q k) ≃ Projectivization F (Fin k → F) :=
    Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  let rep : Projectivization F (Fin k → F) → (Fin k → F) :=
    fun p ↦ (simplexGenMatrix α k).col (e.symm p)
  have hrep : ∀ p : Projectivization F (Fin k → F),
      ∃ hr : rep p ≠ 0, Projectivization.mk F (rep p) hr = p := fun p ↦ by
    refine ⟨simplexGenMatrix_col_ne_zero α hk (e.symm p), ?_⟩
    change f (e.symm p) = p
    exact e.apply_symm_apply p
  have h1 : TauCeti.IsMonomialEquivalent (TauCeti.simplexCode F (Fin k → F))
      (TauCeti.simplexCodeWith F (Fin k → F) rep) :=
    TauCeti.isMonomialEquivalent_simplexCodeWith F (Fin k → F) hrep
  have h2 : TauCeti.IsPermutationEquivalent (TauCeti.simplexCodeWith F (Fin k → F) rep)
      (simplexGenMatrix α k).generatedBy := by
    rw [TauCeti.isPermutationEquivalent_iff]
    refine ⟨e.symm, ?_⟩
    ext x
    rw [Submodule.mem_map_equiv, Equiv.symm_symm, TauCeti.mem_simplexCodeWith,
      Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨φ, hφ⟩
      refine ⟨fun i ↦ φ (Pi.single i 1), funext fun j ↦ ?_⟩
      have hj : TauCeti.projectiveEvalLinearMapWith F (Fin k → F) rep φ (e j) =
          (LinearEquiv.funCongrLeft F F e).symm x (e j) := by
        rw [hφ]
      rw [LinearEquiv.funCongrLeft_symm] at hj
      have hj' : x j = φ ((simplexGenMatrix α k).col j) := by
        simpa [rep, LinearMap.funLeft_apply] using hj.symm
      rw [hj']
      have hcol : (simplexGenMatrix α k).col j =
          ∑ i : Fin k, (simplexGenMatrix α k i j) • Pi.single i (1 : F) := by
        ext r
        simp [Matrix.col_apply, Pi.single_apply]
      rw [hcol, map_sum]
      simp [Matrix.vecMul_eq_sum, smul_eq_mul, mul_comm]
    · rintro ⟨a, rfl⟩
      let φ : Module.Dual F (Fin k → F) :=
        { toFun := fun v ↦ a ⬝ᵥ v
          map_add' := dotProduct_add a
          map_smul' := fun c v ↦ by simp [dotProduct_smul] }
      refine ⟨φ, funext fun p ↦ ?_⟩
      simp [φ, rep, LinearEquiv.funCongrLeft_symm, LinearMap.funLeft_apply,
        Matrix.vecMul_eq_sum, dotProduct, Matrix.col_apply]
  exact h1.trans h2.isMonomialEquivalent

/-- Constant-weight theorem for `simplexGenMatrix α k`: every nonzero codeword in
`(simplexGenMatrix α k).generatedBy` has Hamming weight `q ^ (k - 1)` (`1 ≤ k`). -/
theorem hammingNorm_eq_of_mem_generatedBy_simplexGenMatrix {F : Type*} [Field F] [DecidableEq F]
    {q : ℕ} (α : Fin q ≃ F) {k : ℕ} (hk : 1 ≤ k)
    {x : Fin (TauCeti.qarySimplexLength q k) → F}
    (hx : x ∈ (simplexGenMatrix α k).generatedBy) (hx0 : x ≠ 0) :
    hammingNorm x = q ^ (k - 1) := by
  let _ : Fintype F := Fintype.ofEquiv (Fin q) α
  have : Finite (Fin k → F) := inferInstance
  have : Finite (Projectivization F (Fin k → F)) := inferInstance
  let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  have : Nontrivial (Fin k → F) := ⟨⟨Pi.single ⟨0, hk⟩ 1, 0, fun h ↦ by
    have h1 := congrFun h ⟨0, hk⟩
    simp only [Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1⟩⟩
  obtain ⟨w, hw, hwx⟩ :=
    (isMonomialEquivalent_generatedBy_simplexGenMatrix α hk).exists_mem_hammingNorm_eq hx
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at hwx
    exact hx0 (hammingNorm_eq_zero.mp hwx.symm)
  rw [← hwx, TauCeti.hammingNorm_eq_of_mem_simplexCode hw hw0,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    (Fintype.card_congr α.symm).trans (Fintype.card_fin q)]

/-- Weight distribution of the $q$-ary simplex code `(simplexGenMatrix α k).generatedBy` (`1 ≤ k`):
$A_0 = 1$, $A_{q^{k-1}} = q^k - 1$, and $A_w = 0$ otherwise. -/
theorem weightDistribution_generatedBy_simplexGenMatrix {F : Type*} [Field F] [DecidableEq F]
    {q : ℕ} (α : Fin q ≃ F) {k : ℕ} (hk : 1 ≤ k) (w : ℕ) :
    ((simplexGenMatrix α k).generatedBy :
      Set (Fin (TauCeti.qarySimplexLength q k) → F)).weightDistribution w =
      if w = 0 then 1 else if w = q ^ (k - 1) then q ^ k - 1 else 0 := by
  let _ : Fintype F := Fintype.ofEquiv (Fin q) α
  have hcard : Nat.card ((simplexGenMatrix α k).generatedBy :
      Set (Fin (TauCeti.qarySimplexLength q k) → F)) = q ^ k := by
    rw [SetLike.coe_sort_coe, Module.natCard_eq_pow_finrank (K := F),
      finrank_generatedBy_simplexGenMatrix α hk, Nat.card_eq_fintype_card,
      (Fintype.card_congr α.symm).trans (Fintype.card_fin q)]
  rw [TauCeti.weightDistribution_eq_of_constant_weight (Set.toFinite _)
    (simplexGenMatrix α k).generatedBy.zero_mem
    (fun _ hx hx0 ↦ hammingNorm_eq_of_mem_generatedBy_simplexGenMatrix α hk hx hx0) w, hcard]

/-! ### Characteristic vector of a linear code with respect to a generator matrix -/

/-- The characteristic vector $\chi(C, G) \in \mathbb{Z}^{\theta(q, k)}$: its $u$-th entry
counts the nonzero columns of $G$ proportional to column $u$ of `simplexGenMatrix α k`. -/
noncomputable def charVec {F ι : Type*} [Field F] {q k : ℕ} (α : Fin q ≃ F)
    (G : Matrix (Fin k) ι F) (u : Fin (TauCeti.qarySimplexLength q k)) : ℤ :=
  ({j : ι | G.col j ≠ 0 ∧ ∃ c : F, c ≠ 0 ∧ G.col j = c • (simplexGenMatrix α k).col u}.ncard : ℤ)

/-- Definitional expansion of `charVec`. -/
theorem charVec_def {F ι : Type*} [Field F] {q k : ℕ} (α : Fin q ≃ F)
    (G : Matrix (Fin k) ι F) (u : Fin (TauCeti.qarySimplexLength q k)) :
    charVec α G u =
      ({j : ι | G.col j ≠ 0 ∧
        ∃ c : F, c ≠ 0 ∧ G.col j = c • (simplexGenMatrix α k).col u}.ncard : ℤ) := (rfl)

/-- Every coordinate of `charVec α G` is nonnegative. -/
theorem charVec_nonneg {F ι : Type*} [Field F] {q k : ℕ} (α : Fin q ≃ F)
    (G : Matrix (Fin k) ι F) (u : Fin (TauCeti.qarySimplexLength q k)) :
    0 ≤ charVec α G u := Int.natCast_nonneg _

/-- Finset-filter formula for `charVec` in terms of `projColIndex` when `1 ≤ k` and every column
of `G` is nonzero. -/
theorem charVec_eq_card_filter_projColIndex {F ι : Type*} [Field F] [Fintype ι] {q k : ℕ}
    (α : Fin q ≃ F) (hk : 1 ≤ k) {G : Matrix (Fin k) ι F} (hcol : ∀ j : ι, G.col j ≠ 0)
    (u : Fin (TauCeti.qarySimplexLength q k)) :
    charVec α G u =
      ((Finset.univ.filter fun j : ι ↦ projColIndex α hk (G.col j) = u).card : ℤ) := by
  classical
  rw [charVec_def]
  congr 1
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext j
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hj0, c, hc0, hjc⟩
    exact projColIndex_eq_of_eq_smul α hk hj0 hc0 hjc
  · rintro rfl
    refine ⟨hcol j, projColIndex_spec α hk (hcol j)⟩

/-- If `C` has full length and `G` is a generator matrix for `C`, then no column of `G` is zero. -/
theorem col_ne_zero_of_isGeneratorMatrix_isFullLength {F ι : Type*} [Field F] {k : ℕ}
    {C : TauCeti.LinearCode F ι} {G : Matrix (Fin k) ι F} (hG : C.IsGeneratorMatrix G)
    (hfull : C.IsFullLength) (j : ι) : G.col j ≠ 0 := by
  intro hcol0
  obtain ⟨c, hcC, hcj⟩ := TauCeti.LinearCode.isFullLength_iff.mp hfull j
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG
  rw [← hG, Matrix.mem_generatedBy_iff] at hcC
  obtain ⟨a, rfl⟩ := hcC
  apply hcj
  calc
    (a ᵥ* G) j = ∑ r : Fin k, a r * G r j := by simp [Matrix.vecMul_eq_sum]
    _ = ∑ r : Fin k, a r * 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h0 : G r j = 0 := congrFun hcol0 r
      rw [h0]
    _ = 0 := by simp

/-- The coordinates of `charVec α G` sum to `Fintype.card ι` when `1 ≤ k` and every column of `G`
is nonzero. -/
theorem sum_charVec_eq_card {F ι : Type*} [Field F] [Fintype ι] {q k : ℕ} (α : Fin q ≃ F)
    (hk : 1 ≤ k) {G : Matrix (Fin k) ι F} (hcol : ∀ j : ι, G.col j ≠ 0) :
    ∑ u : Fin (TauCeti.qarySimplexLength q k), charVec α G u = Fintype.card ι := by
  simp_rw [charVec_eq_card_filter_projColIndex α hk hcol]
  norm_cast
  rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
    (t := Finset.univ) (f := fun j : ι ↦ projColIndex α hk (G.col j))
    (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ]

/-- For a full-length code `C` with generator matrix `G` (`1 ≤ k`), the coordinates of
`charVec α G` sum to the code length `Fintype.card ι`. -/
theorem sum_charVec_eq_card_of_isGeneratorMatrix {F ι : Type*} [Field F] [Fintype ι] {q k : ℕ}
    (α : Fin q ≃ F) (hk : 1 ≤ k) {C : TauCeti.LinearCode F ι} {G : Matrix (Fin k) ι F}
    (hG : C.IsGeneratorMatrix G) (hfull : C.IsFullLength) :
    ∑ u : Fin (TauCeti.qarySimplexLength q k), charVec α G u = Fintype.card ι :=
  sum_charVec_eq_card α hk (col_ne_zero_of_isGeneratorMatrix_isFullLength hG hfull)

/-- The simplex code `(simplexGenMatrix α k).generatedBy` has full length (`1 ≤ k`). -/
theorem isFullLength_generatedBy_simplexGenMatrix {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    {k : ℕ} (hk : 1 ≤ k) :
    (simplexGenMatrix α k).generatedBy.IsFullLength := by
  rw [TauCeti.LinearCode.isFullLength_iff]
  intro j
  have hj : (simplexGenMatrix α k).col j ≠ 0 := simplexGenMatrix_col_ne_zero α hk j
  obtain ⟨r, hr⟩ : ∃ r : Fin k, (simplexGenMatrix α k).col j r ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hj (funext h0)
  exact ⟨(simplexGenMatrix α k).row r, Matrix.row_mem_generatedBy _ r, hr⟩

/-- Entrywise characteristic vector of `simplexGenMatrix α k` relative to itself (`1 ≤ k`). -/
@[simp, grind =]
theorem charVec_simplexGenMatrix_apply {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    {k : ℕ} (hk : 1 ≤ k) (u : Fin (TauCeti.qarySimplexLength q k)) :
    charVec α (simplexGenMatrix α k) u = 1 := by
  rw [charVec_eq_card_filter_projColIndex α hk (simplexGenMatrix_col_ne_zero α hk)]
  have hfilt : (Finset.univ.filter fun j : Fin (TauCeti.qarySimplexLength q k) ↦
      projColIndex α hk ((simplexGenMatrix α k).col j) = u) = {u} := by
    ext j
    simp
  rw [hfilt, Finset.card_singleton]
  rfl

/-- The characteristic vector of `simplexGenMatrix α k` relative to itself is the all-ones
vector (`1 ≤ k`). -/
theorem charVec_simplexGenMatrix {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    {k : ℕ} (hk : 1 ≤ k) :
    charVec α (simplexGenMatrix α k) = fun _ ↦ 1 :=
  funext fun u ↦ charVec_simplexGenMatrix_apply α hk u

/-- Permuting columns of `G` along `e : ι ≃ κ` and scaling each column by a nonzero scalar
preserves `charVec`. -/
theorem charVec_monomial_invariant {F ι κ : Type*} [Field F] {q k : ℕ}
    (α : Fin q ≃ F) {G : Matrix (Fin k) ι F} {G' : Matrix (Fin k) κ F} (e : ι ≃ κ)
    (d : κ → F) (hd : ∀ j : κ, d j ≠ 0) (hcol : ∀ j : κ, G'.col j = d j • G.col (e.symm j)) :
    charVec α G' = charVec α G := by
  funext u
  simp only [charVec_def]
  congr 1
  refine Set.ncard_congr (fun j _ ↦ e.symm j) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · rintro j ⟨hj0, c, hc0, hjc⟩
    have hgj0 : G.col (e.symm j) ≠ 0 := fun h0 ↦ hj0 (by rw [hcol j, h0, smul_zero])
    refine ⟨hgj0, (d j)⁻¹ * c, mul_ne_zero (inv_ne_zero (hd j)) hc0, ?_⟩
    calc
      G.col (e.symm j) = (d j)⁻¹ • G'.col j := by rw [hcol j, inv_smul_smul₀ (hd j)]
      _ = ((d j)⁻¹ * c) • (simplexGenMatrix α k).col u := by rw [hjc, smul_smul]
  · rintro i ⟨hi0, c, hc0, hic⟩
    refine ⟨e i, ⟨?_, d (e i) * c, mul_ne_zero (hd (e i)) hc0, ?_⟩, e.symm_apply_apply i⟩
    · rw [hcol (e i), e.symm_apply_apply]
      exact smul_ne_zero (hd (e i)) hi0
    · rw [hcol (e i), e.symm_apply_apply, hic, smul_smul]

/-- Two matrices (`1 ≤ k`) with nonzero columns and the same `charVec` generate monomially
equivalent linear codes. -/
theorem isMonomialEquivalent_generatedBy_of_charVec_eq {F ι₁ ι₂ : Type*} [Field F]
    [Finite ι₁] [Finite ι₂] {q k : ℕ} (α : Fin q ≃ F) (hk : 1 ≤ k)
    {G₁ : Matrix (Fin k) ι₁ F} {G₂ : Matrix (Fin k) ι₂ F}
    (hcol₁ : ∀ j : ι₁, G₁.col j ≠ 0) (hcol₂ : ∀ j : ι₂, G₂.col j ≠ 0)
    (hchar : charVec α G₁ = charVec α G₂) :
    TauCeti.IsMonomialEquivalent G₁.generatedBy G₂.generatedBy := by
  classical
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁
  let _ : Fintype ι₂ := Fintype.ofFinite ι₂
  let f₁ : ι₁ → Fin (TauCeti.qarySimplexLength q k) := fun j ↦ projColIndex α hk (G₁.col j)
  let f₂ : ι₂ → Fin (TauCeti.qarySimplexLength q k) := fun j ↦ projColIndex α hk (G₂.col j)
  have hfib : ∀ u : Fin (TauCeti.qarySimplexLength q k),
      Fintype.card {j : ι₁ // f₁ j = u} = Fintype.card {j : ι₂ // f₂ j = u} := fun u ↦ by
    have h1 := charVec_eq_card_filter_projColIndex α hk hcol₁ u
    have h2 := charVec_eq_card_filter_projColIndex α hk hcol₂ u
    have h12 : ((Finset.univ.filter fun j : ι₁ ↦ f₁ j = u).card : ℤ) =
        ((Finset.univ.filter fun j : ι₂ ↦ f₂ j = u).card : ℤ) := by
      rw [← h1, ← h2, hchar]
    have hnat : (Finset.univ.filter fun j : ι₁ ↦ f₁ j = u).card =
        (Finset.univ.filter fun j : ι₂ ↦ f₂ j = u).card := Int.ofNat.inj h12
    simpa [Fintype.card_subtype] using hnat
  let eu : ∀ u, {j : ι₁ // f₁ j = u} ≃ {j : ι₂ // f₂ j = u} :=
    fun u ↦ Fintype.equivOfCardEq (hfib u)
  let e : ι₁ ≃ ι₂ :=
    (Equiv.sigmaFiberEquiv f₁).symm.trans ((Equiv.sigmaCongrRight eu).trans
      (Equiv.sigmaFiberEquiv f₂))
  have he_fiber : ∀ j : ι₁, f₂ (e j) = f₁ j := fun j ↦ by
    change f₂ ((eu (f₁ j) ⟨j, rfl⟩).1) = f₁ j
    exact (eu (f₁ j) ⟨j, rfl⟩).2
  have hscale : ∀ j : ι₁, ∃ d : Fˣ, (d : F) • G₁.col j = G₂.col (e j) := fun j ↦ by
    obtain ⟨c₁, hc₁, hj₁⟩ := projColIndex_spec α hk (hcol₁ j)
    obtain ⟨c₂, hc₂, hj₂⟩ := projColIndex_spec α hk (hcol₂ (e j))
    refine ⟨Units.mk0 (c₂ * c₁⁻¹) (mul_ne_zero hc₂ (inv_ne_zero hc₁)), ?_⟩
    calc
      (↑(Units.mk0 (c₂ * c₁⁻¹) _) : F) • G₁.col j = (c₂ * c₁⁻¹) • G₁.col j := rfl
      _ = c₂ • (c₁⁻¹ • G₁.col j) := by rw [smul_smul]
      _ = c₂ • (simplexGenMatrix α k).col (f₁ j) := by rw [hj₁, inv_smul_smul₀ hc₁]
      _ = c₂ • (simplexGenMatrix α k).col (f₂ (e j)) := by rw [he_fiber j]
      _ = G₂.col (e j) := hj₂.symm
  choose d hd using hscale
  rw [TauCeti.isMonomialEquivalent_iff]
  refine ⟨d, e, ?_⟩
  ext x
  rw [Submodule.mem_map_equiv, Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
  refine exists_congr fun a ↦ ?_
  constructor
  · intro ha
    ext j
    have haj := congrFun ha (e.symm j)
    have hj_mon : ((TauCeti.monomialEquiv d e).symm x) (e.symm j) =
        ((d (e.symm j))⁻¹ : F) * x j := by
      simp
    have hdot : a ⬝ᵥ G₂.col j = (d (e.symm j) : F) * (a ⬝ᵥ G₁.col (e.symm j)) := by
      have hcol_j := hd (e.symm j)
      rw [e.apply_symm_apply] at hcol_j
      rw [← hcol_j, dotProduct_smul, smul_eq_mul]
    have haj' : a ⬝ᵥ G₁.col (e.symm j) = ((d (e.symm j))⁻¹ : F) * x j := by
      simpa [Matrix.vecMul_eq_sum, dotProduct, Matrix.col_apply, hj_mon] using haj
    have hmul : (a ᵥ* G₂) j = a ⬝ᵥ G₂.col j := by
      simp [Matrix.vecMul_eq_sum, dotProduct, Matrix.col_apply]
    rw [hmul, hdot, haj', ← mul_assoc, mul_inv_cancel₀ (d (e.symm j)).ne_zero, one_mul]
  · intro ha
    ext j
    have haj := congrFun ha (e j)
    have hcol_j := hd j
    have hdot : a ⬝ᵥ G₂.col (e j) = (d j : F) * (a ⬝ᵥ G₁.col j) := by
      rw [← hcol_j, dotProduct_smul, smul_eq_mul]
    have haj' : (d j : F) * (a ⬝ᵥ G₁.col j) = x (e j) := by
      rw [← hdot]
      simpa [Matrix.vecMul_eq_sum, dotProduct, Matrix.col_apply] using haj
    have hlhs : (a ᵥ* G₁) j = a ⬝ᵥ G₁.col j := by
      simp [Matrix.vecMul_eq_sum, dotProduct, Matrix.col_apply]
    have hrhs : ((TauCeti.monomialEquiv d e).symm x) j = ((d j)⁻¹ : F) * x (e j) := by
      simp
    rw [hlhs, hrhs, ← haj', ← mul_assoc, inv_mul_cancel₀ (d j).ne_zero, one_mul]

/-- Full-length linear codes (`1 ≤ k`) whose generator matrices have the same characteristic vector
are monomially equivalent. -/
theorem isMonomialEquivalent_of_charVec_eq {F ι₁ ι₂ : Type*} [Field F] [Finite ι₁] [Finite ι₂]
    {q k : ℕ} (α : Fin q ≃ F) (hk : 1 ≤ k)
    {C₁ : TauCeti.LinearCode F ι₁} {C₂ : TauCeti.LinearCode F ι₂}
    {G₁ : Matrix (Fin k) ι₁ F} {G₂ : Matrix (Fin k) ι₂ F}
    (hG₁ : C₁.IsGeneratorMatrix G₁) (hG₂ : C₂.IsGeneratorMatrix G₂)
    (hfull₁ : C₁.IsFullLength) (hfull₂ : C₂.IsFullLength)
    (hchar : charVec α G₁ = charVec α G₂) :
    TauCeti.IsMonomialEquivalent C₁ C₂ := by
  have hcol₁ := col_ne_zero_of_isGeneratorMatrix_isFullLength hG₁ hfull₁
  have hcol₂ := col_ne_zero_of_isGeneratorMatrix_isFullLength hG₂ hfull₂
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG₁ hG₂
  rw [← hG₁, ← hG₂]
  exact isMonomialEquivalent_generatedBy_of_charVec_eq α hk hcol₁ hcol₂ hchar

/-- Two matrices (`1 ≤ k`) with nonzero columns and the same `charVec` generate codes with the
same weight distribution. -/
theorem weightDistribution_generatedBy_eq_of_charVec_eq {F ι₁ ι₂ : Type*} [Field F] [DecidableEq F]
    [Fintype ι₁] [Fintype ι₂] {q k : ℕ} (α : Fin q ≃ F) (hk : 1 ≤ k)
    {G₁ : Matrix (Fin k) ι₁ F} {G₂ : Matrix (Fin k) ι₂ F}
    (hcol₁ : ∀ j : ι₁, G₁.col j ≠ 0) (hcol₂ : ∀ j : ι₂, G₂.col j ≠ 0)
    (hchar : charVec α G₁ = charVec α G₂) (w : ℕ) :
    (G₁.generatedBy : Set (ι₁ → F)).weightDistribution w =
      (G₂.generatedBy : Set (ι₂ → F)).weightDistribution w :=
  (isMonomialEquivalent_generatedBy_of_charVec_eq α hk hcol₁ hcol₂ hchar).weightDistribution_eq w

/-- Full-length linear codes (`1 ≤ k`) whose generator matrices have the same characteristic vector
have the same weight distribution. -/
theorem weightDistribution_eq_of_charVec_eq {F ι₁ ι₂ : Type*} [Field F] [DecidableEq F]
    [Fintype ι₁] [Fintype ι₂] {q k : ℕ} (α : Fin q ≃ F) (hk : 1 ≤ k)
    {C₁ : TauCeti.LinearCode F ι₁} {C₂ : TauCeti.LinearCode F ι₂}
    {G₁ : Matrix (Fin k) ι₁ F} {G₂ : Matrix (Fin k) ι₂ F}
    (hG₁ : C₁.IsGeneratorMatrix G₁) (hG₂ : C₂.IsGeneratorMatrix G₂)
    (hfull₁ : C₁.IsFullLength) (hfull₂ : C₂.IsFullLength)
    (hchar : charVec α G₁ = charVec α G₂) (w : ℕ) :
    (C₁ : Set (ι₁ → F)).weightDistribution w = (C₂ : Set (ι₂ → F)).weightDistribution w :=
  (isMonomialEquivalent_of_charVec_eq α hk hG₁ hG₂ hfull₁ hfull₂ hchar).weightDistribution_eq w

/-! ### Gram matrix $M_k$, support indicator $\mathcal{N}(M_k)$, and row weights of $G_k^T G$ -/

/-- The $\theta(q, k) \times \theta(q, k)$ Gram matrix $M_k = G_k^T G_k$ of the simplex generator
matrix. -/
def simplexGramMatrix {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ) :
    Matrix (Fin (TauCeti.qarySimplexLength q k)) (Fin (TauCeti.qarySimplexLength q k)) F :=
  (simplexGenMatrix α k)ᵀ * simplexGenMatrix α k

/-- Definitional expansion of `simplexGramMatrix`. -/
theorem simplexGramMatrix_def {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ) :
    simplexGramMatrix α k = (simplexGenMatrix α k)ᵀ * simplexGenMatrix α k := (rfl)

/-- Entry `(i, j)` of `simplexGramMatrix α k` is the dot product of columns `i` and `j` of
`simplexGenMatrix α k`. -/
@[simp, grind =]
theorem simplexGramMatrix_apply {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ)
    (i j : Fin (TauCeti.qarySimplexLength q k)) :
    simplexGramMatrix α k i j = (simplexGenMatrix α k).col i ⬝ᵥ (simplexGenMatrix α k).col j := by
  simp [simplexGramMatrix, Matrix.mul_apply, dotProduct, Matrix.col_apply]

/-- `simplexGramMatrix α k` is symmetric. -/
@[simp]
theorem simplexGramMatrix_transpose {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ) :
    (simplexGramMatrix α k)ᵀ = simplexGramMatrix α k := by
  simp [simplexGramMatrix, Matrix.transpose_mul]

/-- The `{0, 1}`-valued support-indicator matrix $\mathcal{N}(M)$ obtained by replacing every
nonzero entry of `M` with `1` in `ℤ`. -/
noncomputable def supportIndicator {m n F : Type*} [Zero F] (M : Matrix m n F) :
    Matrix m n ℤ :=
  Matrix.of fun i j ↦ @ite ℤ (M i j = 0) (Classical.propDecidable _) 0 1

/-- Definitional expansion of `supportIndicator`. -/
theorem supportIndicator_def {m n F : Type*} [Zero F] (M : Matrix m n F) :
    supportIndicator M =
      Matrix.of fun i j ↦ @ite ℤ (M i j = 0) (Classical.propDecidable _) 0 1 := (rfl)

/-- Entrywise evaluation of `supportIndicator M` using an ambient `[DecidableEq F]` instance. -/
@[simp]
theorem supportIndicator_apply {m n F : Type*} [Zero F] [DecidableEq F]
    (M : Matrix m n F) (i : m) (j : n) :
    supportIndicator M i j = if M i j = 0 then 0 else 1 := by
  simp only [supportIndicator_def, Matrix.of_apply]
  split_ifs <;> rfl

/-- `supportIndicator M i j = 0` iff `M i j = 0`. -/
@[simp, grind =]
theorem supportIndicator_eq_zero_iff {m n F : Type*} [Zero F] (M : Matrix m n F)
    (i : m) (j : n) :
    supportIndicator M i j = 0 ↔ M i j = 0 := by
  classical
  simp [supportIndicator_apply]

/-- `supportIndicator M i j = 1` iff `M i j ≠ 0`. -/
@[simp, grind =]
theorem supportIndicator_eq_one_iff {m n F : Type*} [Zero F] (M : Matrix m n F)
    (i : m) (j : n) :
    supportIndicator M i j = 1 ↔ M i j ≠ 0 := by
  classical
  simp [supportIndicator_apply]

/-- Every entry of `supportIndicator M` is nonnegative. -/
theorem supportIndicator_nonneg {m n F : Type*} [Zero F] (M : Matrix m n F) (i : m) (j : n) :
    0 ≤ supportIndicator M i j := by
  classical
  rw [supportIndicator_apply]
  split_ifs <;> omega

/-- The Hamming weight of row `i` of `(simplexGenMatrix α k)ᵀ * G` equals the `i`-th entry of
`supportIndicator (simplexGramMatrix α k) *ᵥ charVec α G`, whenever `1 ≤ k` and `G` has no zero
columns. -/
theorem hammingNorm_row_simplexGenMatrix_transpose_mul {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {q k : ℕ} (α : Fin q ≃ F) (hk : 1 ≤ k) {G : Matrix (Fin k) ι F}
    (hcol : ∀ j : ι, G.col j ≠ 0) (i : Fin (TauCeti.qarySimplexLength q k)) :
    (hammingNorm (((simplexGenMatrix α k)ᵀ * G).row i) : ℤ) =
      (supportIndicator (simplexGramMatrix α k) *ᵥ charVec α G) i := by
  let f : ι → Fin (TauCeti.qarySimplexLength q k) := fun j ↦ projColIndex α hk (G.col j)
  have hcoord : ∀ j : ι,
      (((simplexGenMatrix α k)ᵀ * G).row i j = 0 ↔ simplexGramMatrix α k i (f j) = 0) := fun j ↦ by
    obtain ⟨c, hc0, hj⟩ := projColIndex_spec α hk (hcol j)
    have hmul : ((simplexGenMatrix α k)ᵀ * G).row i j =
        c * simplexGramMatrix α k i (f j) := by
      have hdot : ((simplexGenMatrix α k)ᵀ * G).row i j =
          (simplexGenMatrix α k).col i ⬝ᵥ G.col j := by
        simp [Matrix.row_apply, Matrix.mul_apply, dotProduct, Matrix.col_apply]
      rw [hdot, hj, dotProduct_smul, smul_eq_mul, simplexGramMatrix_apply]
    rw [hmul, mul_eq_zero, or_iff_right hc0]
  have hwt : (hammingNorm (((simplexGenMatrix α k)ᵀ * G).row i) : ℤ) =
      ∑ j : ι, supportIndicator (simplexGramMatrix α k) i (f j) := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [supportIndicator_apply]
    have hcoord_j : ((simplexGenMatrix α k)ᵀ * G) i j = 0 ↔
        simplexGramMatrix α k i (f j) = 0 := by
      simpa only [Matrix.row_apply] using hcoord j
    split_ifs with h1 h2 h2
    · exact absurd (hcoord_j.mpr h2) h1
    · rfl
    · simp only [not_not] at h1
      rfl
    · simp only [not_not] at h1
      exact absurd (hcoord_j.mp h1) h2
  rw [hwt]
  have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin (TauCeti.qarySimplexLength q k))))
    (g := f) (fun _ _ ↦ Finset.mem_univ _)
    (fun j ↦ supportIndicator (simplexGramMatrix α k) i (f j))
  rw [← hpart]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hcongr : ∑ j ∈ Finset.univ.filter (fun j : ι ↦ f j = u),
      supportIndicator (simplexGramMatrix α k) i (f j) =
      ∑ _j ∈ Finset.univ.filter (fun j : ι ↦ f j = u),
        supportIndicator (simplexGramMatrix α k) i u :=
    Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm,
    charVec_eq_card_filter_projColIndex α hk hcol u]

/-- For a full-length linear code `C` (`1 ≤ k`) with generator matrix `G` having linearly
independent rows:
(1) the rows of `(simplexGenMatrix α k)ᵀ * G` are nonzero codewords in `C`, are pairwise
nonproportional, and every nonzero codeword in `C` is proportional to a unique row;
(2) the Hamming weight of the `i`-th row of `(simplexGenMatrix α k)ᵀ * G` equals the `i`-th
coordinate of `supportIndicator (simplexGramMatrix α k) *ᵥ charVec α G`. -/
theorem row_simplexGenMatrix_transpose_mul_spec {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {q k : ℕ} (α : Fin q ≃ F) (hk : 1 ≤ k)
    {C : TauCeti.LinearCode F ι} {G : Matrix (Fin k) ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (hfull : C.IsFullLength) :
    (∀ i, ((simplexGenMatrix α k)ᵀ * G).row i ∈ C) ∧
      (∀ i, ((simplexGenMatrix α k)ᵀ * G).row i ≠ 0) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → ¬ ∃ c : F,
        ((simplexGenMatrix α k)ᵀ * G).row i₁ = c • ((simplexGenMatrix α k)ᵀ * G).row i₂) ∧
      (∀ w ∈ C, w ≠ 0 → ∃! p : Fin (TauCeti.qarySimplexLength q k) × F,
        p.2 ≠ 0 ∧ w = p.2 • ((simplexGenMatrix α k)ᵀ * G).row p.1) ∧
      (∀ i, hammingNorm (((simplexGenMatrix α k)ᵀ * G).row i) =
          ((supportIndicator (simplexGramMatrix α k) *ᵥ charVec α G) i).toNat ∧
        (hammingNorm (((simplexGenMatrix α k)ᵀ * G).row i) : ℤ) =
          (supportIndicator (simplexGramMatrix α k) *ᵥ charVec α G) i) := by
  have hcol := col_ne_zero_of_isGeneratorMatrix_isFullLength hG hfull
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG
  have hrow_eq : ∀ i, ((simplexGenMatrix α k)ᵀ * G).row i = (simplexGenMatrix α k).col i ᵥ* G :=
    fun i ↦ by
      ext j
      simp [Matrix.row_apply, Matrix.vecMul_eq_sum, Matrix.mul_apply, Matrix.col_apply]
  have hinj : Function.Injective G.vecMulLinear := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rw [Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum] at ha
    ext i
    exact linearIndependent_iff'.mp hli Finset.univ a
      (by simpa [Matrix.row_apply'] using ha) i (Finset.mem_univ i)
  have hmem : ∀ i, ((simplexGenMatrix α k)ᵀ * G).row i ∈ C := fun i ↦ by
    rw [hrow_eq i, ← hG, Matrix.mem_generatedBy_iff]
    exact ⟨_, rfl⟩
  have hne0 : ∀ i, ((simplexGenMatrix α k)ᵀ * G).row i ≠ 0 := fun i h0 ↦ by
    rw [hrow_eq i] at h0
    have ha0 : (simplexGenMatrix α k).col i = 0 := hinj (by simpa using h0)
    exact simplexGenMatrix_col_ne_zero α hk i ha0
  have hnonprop : ∀ i₁ i₂, i₁ ≠ i₂ → ¬ ∃ c : F,
      ((simplexGenMatrix α k)ᵀ * G).row i₁ = c • ((simplexGenMatrix α k)ᵀ * G).row i₂ := by
    rintro i₁ i₂ hne ⟨c, hc⟩
    rw [hrow_eq i₁, hrow_eq i₂, ← Matrix.smul_vecMul] at hc
    have hcol_eq : (simplexGenMatrix α k).col i₁ = c • (simplexGenMatrix α k).col i₂ :=
      hinj hc
    exact simplexGenMatrix_col_nonproportional α hk hne ⟨c, hcol_eq⟩
  have huniq : ∀ w ∈ C, w ≠ 0 → ∃! p : Fin (TauCeti.qarySimplexLength q k) × F,
      p.2 ≠ 0 ∧ w = p.2 • ((simplexGenMatrix α k)ᵀ * G).row p.1 := by
    intro w hw hw0
    rw [← hG, Matrix.mem_generatedBy_iff] at hw
    obtain ⟨a, rfl⟩ := hw
    have ha0 : a ≠ 0 := fun h0 ↦ hw0 (by rw [h0, Matrix.zero_vecMul])
    obtain ⟨⟨i, c⟩, ⟨hc0, hac⟩, hunique⟩ := existsUnique_simplexGenMatrix_col_smul α hk ha0
    refine ⟨(i, c), ⟨hc0, ?_⟩, ?_⟩
    · rw [hac, Matrix.smul_vecMul, hrow_eq i]
    · rintro ⟨i', c'⟩ ⟨hc'0, hwc'⟩
      rw [hrow_eq i', ← Matrix.smul_vecMul] at hwc'
      exact hunique (i', c') ⟨hc'0, hinj hwc'⟩
  have hwt : ∀ i, hammingNorm (((simplexGenMatrix α k)ᵀ * G).row i) =
      ((supportIndicator (simplexGramMatrix α k) *ᵥ charVec α G) i).toNat ∧
      (hammingNorm (((simplexGenMatrix α k)ᵀ * G).row i) : ℤ) =
        (supportIndicator (simplexGramMatrix α k) *ᵥ charVec α G) i := fun i ↦ by
    have hz := hammingNorm_row_simplexGenMatrix_transpose_mul α hk hcol i
    refine ⟨?_, hz⟩
    rw [← hz, Int.toNat_natCast]
  exact ⟨hmem, hne0, hnonprop, huniq, hwt⟩

/-! ### Composition matrix $M_k^{[v]}$ and reduced distribution $r(v)$ -/

/-- The composition vector $m^{[v]} \in \mathbb{Z}^q$ of a row `m : θ → F` weighted by
`v : θ → ℤ` relative to `α : Fin q ≃ F`: coordinate `u` is `∑_{j : m j = α u} v j`. -/
noncomputable def compRow {F θ : Type*} {q : ℕ} [Fintype θ] (α : Fin q ≃ F) (m : θ → F)
    (v : θ → ℤ) (u : Fin q) : ℤ :=
  ∑ j : θ, @ite ℤ (m j = α u) (Classical.propDecidable _) (v j) 0

/-- Definitional expansion of `compRow`. -/
theorem compRow_def {F θ : Type*} {q : ℕ} [Fintype θ] (α : Fin q ≃ F) (m : θ → F)
    (v : θ → ℤ) (u : Fin q) :
    compRow α m v u = ∑ j : θ, @ite ℤ (m j = α u) (Classical.propDecidable _) (v j) 0 := (rfl)

/-- Evaluates `compRow α m v u` using an ambient `[DecidableEq F]` instance. -/
@[simp]
theorem compRow_apply {F θ : Type*} {q : ℕ} [Fintype θ] [DecidableEq F] (α : Fin q ≃ F)
    (m : θ → F) (v : θ → ℤ) (u : Fin q) :
    compRow α m v u = ∑ j : θ, if m j = α u then v j else 0 := by
  simp only [compRow_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- The coordinates of `compRow α m v` sum to `∑ j, v j`. -/
theorem sum_compRow {F θ : Type*} {q : ℕ} [Fintype θ] (α : Fin q ≃ F) (m : θ → F)
    (v : θ → ℤ) :
    ∑ u : Fin q, compRow α m v u = ∑ j : θ, v j := by
  classical
  simp_rw [compRow_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have huniq : ∑ u : Fin q, (if m j = α u then v j else 0) =
      ∑ u : Fin q, (if u = α.symm (m j) then v j else 0) :=
    Finset.sum_congr rfl fun u _ ↦ ite_congr
      (by rw [eq_comm (a := m j), ← α.eq_symm_apply]) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [huniq, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- The $\theta(q, k) \times q$ composition matrix $M_k^{[v]}$ obtained by replacing each row
$m$ of $M_k$ by $m^{[v]}$. -/
noncomputable def compMatrix {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ)
    (v : Fin (TauCeti.qarySimplexLength q k) → ℤ) :
    Matrix (Fin (TauCeti.qarySimplexLength q k)) (Fin q) ℤ :=
  Matrix.of fun i u ↦ compRow α (simplexGramMatrix α k i) v u

/-- Definitional expansion of `compMatrix`. -/
theorem compMatrix_def {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ)
    (v : Fin (TauCeti.qarySimplexLength q k) → ℤ) :
    compMatrix α k v = Matrix.of fun i u ↦ compRow α (simplexGramMatrix α k i) v u := (rfl)

/-- Entry `(i, u)` of `compMatrix α k v` is `compRow α (simplexGramMatrix α k i) v u`. -/
@[simp, grind =]
theorem compMatrix_apply {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ)
    (v : Fin (TauCeti.qarySimplexLength q k) → ℤ)
    (i : Fin (TauCeti.qarySimplexLength q k)) (u : Fin q) :
    compMatrix α k v i u = compRow α (simplexGramMatrix α k i) v u := (rfl)

/-- The `0`-th column identity `(N(M_k) *ᵥ v) i = (∑ j, v j) - (M_k^{[v]})_{i, 0}` when
`α ⟨0, _⟩ = 0`. -/
theorem supportIndicator_simplexGramMatrix_mulVec_apply {F : Type*} [Field F] {q : ℕ}
    (α : Fin q ≃ F) (h0 : α ⟨0, Nat.zero_lt_of_lt (two_le_of_equiv_field α)⟩ = 0) (k : ℕ)
    (v : Fin (TauCeti.qarySimplexLength q k) → ℤ)
    (i : Fin (TauCeti.qarySimplexLength q k)) :
    (supportIndicator (simplexGramMatrix α k) *ᵥ v) i =
      (∑ j : Fin (TauCeti.qarySimplexLength q k), v j) -
        compMatrix α k v i ⟨0, Nat.zero_lt_of_lt (two_le_of_equiv_field α)⟩ := by
  classical
  simp only [Matrix.mulVec, dotProduct, compMatrix_apply, compRow_apply, h0, supportIndicator_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- The reduced composition row $m^{[v]_r} = (\mu_0 - \mu_1, \ldots, \mu_0 - \mu_{q-1})$. -/
def reducedRow {q : ℕ} (hq : 1 ≤ q) (μ : Fin q → ℤ) (u : Fin (q - 1)) : ℤ :=
  μ ⟨0, hq⟩ - μ ⟨u.1 + 1, by omega⟩

/-- Definitional expansion of `reducedRow`. -/
theorem reducedRow_def {q : ℕ} (hq : 1 ≤ q) (μ : Fin q → ℤ) (u : Fin (q - 1)) :
    reducedRow hq μ u = μ ⟨0, hq⟩ - μ ⟨u.1 + 1, by omega⟩ := (rfl)

/-- Pointwise evaluation of `reducedRow`. -/
@[simp, grind =]
theorem reducedRow_apply {q : ℕ} (hq : 1 ≤ q) (μ : Fin q → ℤ) (u : Fin (q - 1)) :
    reducedRow hq μ u = μ ⟨0, hq⟩ - μ ⟨u.1 + 1, by omega⟩ := (rfl)

/-- The $(q - 1) \times q$ difference matrix whose multiplication on the right by `μ` produces
`reducedRow hq μ`. -/
def reducedDiffMatrix (q : ℕ) : Matrix (Fin (q - 1)) (Fin q) ℤ :=
  Matrix.of fun u w ↦ if w.1 = 0 then 1 else if w.1 = u.1 + 1 then -1 else 0

/-- Definitional expansion of `reducedDiffMatrix`. -/
theorem reducedDiffMatrix_def (q : ℕ) :
    reducedDiffMatrix q =
      Matrix.of fun u w ↦ if w.1 = 0 then 1 else if w.1 = u.1 + 1 then -1 else 0 := (rfl)

/-- Entrywise evaluation of `reducedDiffMatrix`. -/
@[simp, grind =]
theorem reducedDiffMatrix_apply (q : ℕ) (u : Fin (q - 1)) (w : Fin q) :
    reducedDiffMatrix q u w = if w.1 = 0 then 1 else if w.1 = u.1 + 1 then -1 else 0 := (rfl)

/-- Matrix form of the reduced composition row: `reducedDiffMatrix q *ᵥ μ = reducedRow hq μ`. -/
theorem reducedDiffMatrix_mulVec_eq_reducedRow {q : ℕ} (hq : 1 ≤ q) (μ : Fin q → ℤ) :
    reducedDiffMatrix q *ᵥ μ = reducedRow hq μ := by
  ext u
  let w₀ : Fin q := ⟨0, hq⟩
  let w₁ : Fin q := ⟨u.1 + 1, by omega⟩
  have hne : w₁ ≠ w₀ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [w₀, w₁] at hv
  simp only [Matrix.mulVec, dotProduct, reducedDiffMatrix_apply, reducedRow_apply]
  have hsplit : ∑ w : Fin q,
      (if w.1 = 0 then (1 : ℤ) else if w.1 = u.1 + 1 then -1 else 0) * μ w =
      μ w₀ + ∑ w ∈ Finset.univ.erase w₀,
        (if w.1 = 0 then (1 : ℤ) else if w.1 = u.1 + 1 then -1 else 0) * μ w := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀)]
    simp [w₀]
  have htail : ∑ w ∈ Finset.univ.erase w₀,
      (if w.1 = 0 then (1 : ℤ) else if w.1 = u.1 + 1 then -1 else 0) * μ w = -μ w₁ := by
    rw [← Finset.add_sum_erase (Finset.univ.erase w₀) _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w₁⟩)]
    have h0 : ∑ w ∈ (Finset.univ.erase w₀).erase w₁,
        (if w.1 = 0 then (1 : ℤ) else if w.1 = u.1 + 1 then -1 else 0) * μ w = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hw1 : w ≠ w₁ := (Finset.mem_erase.mp hw).1
      have hw0 : w ≠ w₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      have hv0 : w.1 ≠ 0 := fun h ↦ hw0 (Fin.ext h)
      have hv1 : w.1 ≠ u.1 + 1 := fun h ↦ hw1 (Fin.ext h)
      simp [hv0, hv1]
    rw [h0, add_zero]
    simp [w₁]
  rw [hsplit, htail, sub_eq_add_neg]

/-- Sum of the coordinates of `reducedRow hq μ`:
`∑ u, reducedRow hq μ u = q * μ 0 - ∑ u, μ u`. -/
theorem sum_reducedRow {q : ℕ} (hq : 1 ≤ q) (μ : Fin q → ℤ) :
    ∑ u : Fin (q - 1), reducedRow hq μ u = (q : ℤ) * μ ⟨0, hq⟩ - ∑ u : Fin q, μ u := by
  obtain ⟨m, hm⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.sub_add_cancel hq).symm⟩
  subst hm
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  let μ' : Fin (m + 1) → ℤ := μ
  have hsum_succ : ∑ u : Fin (m + 1), μ' u = μ' 0 + ∑ u : Fin m, μ' u.succ :=
    Fin.sum_univ_succ μ'
  have h0eq : (⟨0, hq⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
  have hlhs : ∑ u : Fin (m + 1 - 1), reducedRow hq μ u =
      (m : ℤ) * μ' 0 - ∑ u : Fin m, μ' u.succ := by
    have heqv : ∑ u : Fin (m + 1 - 1), reducedRow hq μ u =
        ∑ u : Fin m, (μ' 0 - μ' u.succ) := by
      refine Finset.sum_equiv (finCongr hsub) (fun u ↦ by simp) (fun u _ ↦ ?_)
      simp only [reducedRow_apply, μ', h0eq]
      rfl
    rw [heqv]
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib]
  rw [hlhs, hsum_succ, h0eq]
  push_cast
  ring

/-- The $\theta(q, k) \times (q - 1)$ reduced matrix $M_k^{[v]_r}$ whose rows are the vectors
$m^{[v]_r}$. -/
noncomputable def reducedMatrix {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ)
    (v : Fin (TauCeti.qarySimplexLength q k) → ℤ) :
    Matrix (Fin (TauCeti.qarySimplexLength q k)) (Fin (q - 1)) ℤ :=
  Matrix.of fun i u ↦
    reducedRow (Nat.le_trans (by decide) (two_le_of_equiv_field α)) (compMatrix α k v i) u

/-- Definitional expansion of `reducedMatrix`. -/
theorem reducedMatrix_def {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ)
    (v : Fin (TauCeti.qarySimplexLength q k) → ℤ) :
    reducedMatrix α k v = Matrix.of fun i u ↦
      reducedRow (Nat.le_trans (by decide) (two_le_of_equiv_field α)) (compMatrix α k v i) u :=
  (rfl)

/-- Entrywise evaluation of `reducedMatrix`. -/
@[simp, grind =]
theorem reducedMatrix_apply {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ)
    (v : Fin (TauCeti.qarySimplexLength q k) → ℤ)
    (i : Fin (TauCeti.qarySimplexLength q k)) (u : Fin (q - 1)) :
    reducedMatrix α k v i u =
      reducedRow (Nat.le_trans (by decide) (two_le_of_equiv_field α)) (compMatrix α k v i) u :=
  (rfl)

/-- Matrix relation `reducedMatrix α k v = compMatrix α k v * (reducedDiffMatrix q)ᵀ`. -/
theorem reducedMatrix_eq_compMatrix_mul_transpose {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    (k : ℕ) (v : Fin (TauCeti.qarySimplexLength q k) → ℤ) :
    reducedMatrix α k v = compMatrix α k v * (reducedDiffMatrix q)ᵀ := by
  ext i u
  have hmul : (compMatrix α k v * (reducedDiffMatrix q)ᵀ) i u =
      (reducedDiffMatrix q *ᵥ (compMatrix α k v i)) u := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hmul, reducedDiffMatrix_mulVec_eq_reducedRow
    (Nat.le_trans (by decide) (two_le_of_equiv_field α)), reducedMatrix_apply]

/-- The reduced distribution $r(v) \in \mathbb{Z}^{\theta(q, k)}$, defined as the sum of the
columns of $M_k^{[v]_r}$. -/
noncomputable def reducedDist {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ)
    (v : Fin (TauCeti.qarySimplexLength q k) → ℤ)
    (i : Fin (TauCeti.qarySimplexLength q k)) : ℤ :=
  ∑ u : Fin (q - 1), reducedMatrix α k v i u

/-- Definitional expansion of `reducedDist`. -/
theorem reducedDist_def {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ)
    (v : Fin (TauCeti.qarySimplexLength q k) → ℤ)
    (i : Fin (TauCeti.qarySimplexLength q k)) :
    reducedDist α k v i = ∑ u : Fin (q - 1), reducedMatrix α k v i u := (rfl)

/-- Pointwise evaluation of `reducedDist`. -/
@[simp, grind =]
theorem reducedDist_apply {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F) (k : ℕ)
    (v : Fin (TauCeti.qarySimplexLength q k) → ℤ)
    (i : Fin (TauCeti.qarySimplexLength q k)) :
    reducedDist α k v i = ∑ u : Fin (q - 1), reducedMatrix α k v i u := (rfl)

/-- **Reduced distribution formula**: assuming `α ⟨0, _⟩ = 0`, for any integer vector
$v \in \mathbb{Z}^{\theta(q, k)}$,
$r(v) = [(q - 1)J - q\mathcal{N}(M_k)] v^T$. -/
theorem reducedDist_eq {F : Type*} [Field F] {q : ℕ} (α : Fin q ≃ F)
    (h0 : α ⟨0, Nat.zero_lt_of_lt (two_le_of_equiv_field α)⟩ = 0) (k : ℕ)
    (v : Fin (TauCeti.qarySimplexLength q k) → ℤ) :
    reducedDist α k v =
      ((q - 1 : ℤ) • Matrix.of (fun _ _ ↦ (1 : ℤ)) -
        (q : ℤ) • supportIndicator (simplexGramMatrix α k)) *ᵥ v := by
  ext i
  have hq1 : 1 ≤ q := Nat.le_trans (by decide) (two_le_of_equiv_field α)
  have h0eq : (⟨0, hq1⟩ : Fin q) = ⟨0, Nat.zero_lt_of_lt (two_le_of_equiv_field α)⟩ := rfl
  have hrow : reducedDist α k v i =
      (q : ℤ) * compMatrix α k v i ⟨0, Nat.zero_lt_of_lt (two_le_of_equiv_field α)⟩ -
        ∑ j : Fin (TauCeti.qarySimplexLength q k), v j := by
    rw [reducedDist_apply]
    simp_rw [reducedMatrix_apply]
    rw [sum_reducedRow hq1 (compMatrix α k v i), h0eq]
    congr 1
    exact sum_compRow α (simplexGramMatrix α k i) v
  have hcol0 := supportIndicator_simplexGramMatrix_mulVec_apply α h0 k v i
  have hJ : (Matrix.of (fun _ _ ↦ (1 : ℤ)) *ᵥ v) i =
      ∑ j : Fin (TauCeti.qarySimplexLength q k), v j := by
    simp [Matrix.mulVec, dotProduct]
  rw [hrow, Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hJ, hcol0]
  ring

end Papers.arxiv_2202_12111
