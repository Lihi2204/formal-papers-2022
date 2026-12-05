module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ying Zhao, "Skew constacyclic codes over a class of finite commutative semisimple rings",
arXiv:2205.08964 (v1, 2022), https://arxiv.org/abs/2205.08964.
Original paper copyright (c) 2022 Ying Zhao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_08964.CodeOptimalityBounds
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Generator Matrix, Parity-Check Matrix, and Minimum Distance Criteria

Reusable matrix and polynomial-code criteria for verifying generator matrices,
parity-check matrices, dimensions, and exact minimum Hamming distances of cyclic, negacyclic,
Plotkin `(u | u + v)`, and `Ψ`-sum codes over finite fields.

## Main declarations

- **Systematic generator and parity-check matrices**:
  `Papers.arxiv_2205_08964.isGeneratorMatrix_of_finrank_eq_of_rows_mem`,
  `Papers.arxiv_2205_08964.sysGenMatrix`, `Papers.arxiv_2205_08964.sysCheckMatrix`,
  `Papers.arxiv_2205_08964.sysGenMatrix_isParityCheckMatrix`,
  `Papers.arxiv_2205_08964.sysGenMatrix_finrank`,
  `Papers.arxiv_2205_08964.isParityCheckMatrix_of_mul_transpose_eq_zero`.
- **Toeplitz generator matrices of polynomial codes**:
  `Papers.arxiv_2205_08964.polyToeplitzMatrix`,
  `Papers.arxiv_2205_08964.row_polyToeplitzMatrix_eq`,
  `Papers.arxiv_2205_08964.generatedBy_polyToeplitzMatrix_le`,
  `Papers.arxiv_2205_08964.linearIndependent_rows_polyToeplitzMatrix`,
  `Papers.arxiv_2205_08964.isGeneratorMatrix_polyToeplitzMatrix`,
  `Papers.arxiv_2205_08964.polyCode_finrank_and_isGeneratorMatrix`.
- **Minimum Hamming distance and image generator-matrix criteria**:
  `Papers.arxiv_2205_08964.two_le_hammingMinDist_of_col_ne_zero`,
  `Papers.arxiv_2205_08964.three_le_hammingMinDist_of_cols`,
  `Papers.arxiv_2205_08964.four_le_hammingMinDist_of_cols`,
  `Papers.arxiv_2205_08964.le_hammingMinDist_of_vecMul_ge`,
  `Papers.arxiv_2205_08964.polyCode_params_eq_two_of_check`,
  `Papers.arxiv_2205_08964.polyCode_params_of_vecMul`,
  `Papers.arxiv_2205_08964.plotkinSumCode_isGeneratorMatrix`,
  `Papers.arxiv_2205_08964.psiCode_two_isGeneratorMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_08964

open Finset Matrix Polynomial TauCeti

section MatrixAndToeplitzCriteria

private theorem linearIndependent_three_of_combos {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {v₀ v₁ v₂ : V} (h2 : v₂ ≠ 0)
    (h12 : ∀ u : F, v₁ + u • v₂ ≠ 0)
    (h012 : ∀ u w : F, v₀ + u • v₁ + w • v₂ ≠ 0) :
    LinearIndependent F ![v₀, v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ = 0 := by
    simpa [Fin.sum_univ_three] using hc
  by_cases hc0 : c 0 = 0
  · rw [hc0, zero_smul, zero_add] at hsum
    by_cases hc1 : c 1 = 0
    · rw [hc1, zero_smul, zero_add] at hsum
      have hc2 : c 2 = 0 := (smul_eq_zero.mp hsum).resolve_right h2
      intro i
      fin_cases i <;> assumption
    · exfalso
      apply h12 ((c 1 : F)⁻¹ * c 2)
      calc
        v₁ + ((c 1 : F)⁻¹ * c 2) • v₂ = (c 1 : F)⁻¹ • (c 1 • v₁ + c 2 • v₂) := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_smul]
        _ = 0 := by rw [hsum, smul_zero]
  · exfalso
    apply h012 ((c 0 : F)⁻¹ * c 1) ((c 0 : F)⁻¹ * c 2)
    calc
      v₀ + ((c 0 : F)⁻¹ * c 1) • v₁ + ((c 0 : F)⁻¹ * c 2) • v₂
          = (c 0 : F)⁻¹ • (c 0 • v₀ + c 1 • v₁ + c 2 • v₂) := by
            simp only [smul_add, smul_smul, inv_mul_cancel₀ hc0]
            module
      _ = 0 := by rw [hsum, smul_zero]

private theorem linearIndepOn_pair_of_combos {F ι V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {f : ι → V} {i j : ι}
    (hij : i ≠ j) (h1 : f j ≠ 0)
    (h01 : ∀ u : F, f i + u • f j ≠ 0) :
    LinearIndepOn F f {i, j} := by
  classical
  rw [linearIndepOn_iff']
  intro t g hts hsum x hxt
  have hsub : t ⊆ (insert i {j} : Finset ι) := fun z hz ↦ by simpa using hts hz
  have hs0 : ∑ z ∈ t, g z • f z = ∑ z ∈ t, (if z ∈ t then g z else 0) • f z :=
    Finset.sum_congr rfl fun z hz ↦ by simp [hz]
  have hs1 : ∑ z ∈ t, (if z ∈ t then g z else 0) • f z =
      ∑ z ∈ (insert i {j} : Finset ι), (if z ∈ t then g z else 0) • f z :=
    Finset.sum_subset hsub fun z _ hzt ↦ by simp [hzt]
  have hs2 := hs0.trans hs1
  rw [Finset.sum_insert (by simp [hij]), Finset.sum_singleton] at hs2
  have hsum' : (if i ∈ t then g i else 0) • f i + (if j ∈ t then g j else 0) • f j = 0 :=
    hs2.symm.trans hsum
  by_cases hi : i ∈ t
  · have hgi : g i = 0 := by
      by_contra hnz
      exact h01 ((g i)⁻¹ * (if j ∈ t then g j else 0)) (by
        calc
          f i + ((g i)⁻¹ * (if j ∈ t then g j else 0)) • f j
              = (g i)⁻¹ • ((if i ∈ t then g i else 0) • f i +
                  (if j ∈ t then g j else 0) • f j) := by
                simp only [hi, ↓reduceIte, smul_add, smul_smul, inv_mul_cancel₀ hnz, one_smul]
          _ = 0 := by rw [hsum', smul_zero])
    rcases hts hxt with rfl | rfl
    · exact hgi
    · have hgj : (if x ∈ t then g x else 0) • f x = 0 := by
        simpa [hi, hgi] using hsum'
      rcases smul_eq_zero.mp hgj with h | h
      · simpa [hxt] using h
      · exact absurd h h1
  · rcases hts hxt with rfl | rfl
    · exact absurd hxt hi
    · have hgj : g x • f x = 0 := by simpa [hi, hxt] using hsum'
      exact (smul_eq_zero.mp hgj).resolve_right h1

private theorem linearIndepOn_triple_of_combos {F ι V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {f : ι → V} {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h2 : f k ≠ 0)
    (h12 : ∀ u : F, f j + u • f k ≠ 0)
    (h012 : ∀ u w : F, f i + u • f j + w • f k ≠ 0) :
    LinearIndepOn F f {i, j, k} := by
  classical
  have hli3 := linearIndependent_three_of_combos h2 h12 h012
  rw [linearIndepOn_iff']
  intro t g hts hsum x hxt
  let g' : Fin 3 → F :=
    ![if i ∈ t then g i else 0, if j ∈ t then g j else 0, if k ∈ t then g k else 0]
  have hsub : t ⊆ (insert i (insert j {k}) : Finset ι) := fun z hz ↦ by simpa using hts hz
  have hs0 : ∑ z ∈ t, g z • f z = ∑ z ∈ t, (if z ∈ t then g z else 0) • f z :=
    Finset.sum_congr rfl fun z hz ↦ by simp [hz]
  have hs1 : ∑ z ∈ t, (if z ∈ t then g z else 0) • f z =
      ∑ z ∈ (insert i (insert j {k}) : Finset ι), (if z ∈ t then g z else 0) • f z :=
    Finset.sum_subset hsub fun z _ hzt ↦ by simp [hzt]
  have hs2 := hs0.trans hs1
  rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton, ← add_assoc] at hs2
  have hsum' : ∑ r : Fin 3, g' r • (![f i, f j, f k] r) = 0 := by
    rw [Fin.sum_univ_three]
    exact hs2.symm.trans hsum
  have hg' := Fintype.linearIndependent_iff.mp hli3 g' hsum'
  rcases hts hxt with rfl | rfl | rfl
  · simpa [g', hxt] using hg' 0
  · simpa [g', hxt] using hg' 1
  · simpa [g', hxt] using hg' 2

private theorem linearIndepOn_triple_of_lt {F : Type*} [Field F] {N r : ℕ}
    {H : Matrix (Fin r) (Fin N) F}
    (h1 : ∀ i : Fin N, H.col i ≠ 0)
    (h2 : ∀ i j : Fin N, i < j → ∀ u : F, u ≠ 0 → H.col i + u • H.col j ≠ 0)
    (h3 : ∀ i j k : Fin N, i < j → j < k →
      ∀ u w : F, u ≠ 0 → w ≠ 0 → H.col i + u • H.col j + w • H.col k ≠ 0)
    {a b c : Fin N} (hab : a < b) (hbc : b < c) :
    LinearIndepOn F H.col {a, b, c} := by
  refine linearIndepOn_triple_of_combos (ne_of_lt hab) (ne_of_lt (lt_trans hab hbc))
    (ne_of_lt hbc) (h1 c) (fun u ↦ ?_) (fun u w ↦ ?_)
  · by_cases hu : u = 0
    · simpa [hu] using h1 b
    · exact h2 b c hbc u hu
  · by_cases hu : u = 0
    · rw [hu, zero_smul, add_zero]
      by_cases hw : w = 0
      · simpa [hw] using h1 a
      · exact h2 a c (lt_trans hab hbc) w hw
    · by_cases hw : w = 0
      · simpa [hw] using h2 a b hab u hu
      · exact h3 a b c hab hbc u w hu hw

private theorem linearIndependent_rows_of_pivots {F : Type*} [Field F] {k N : ℕ}
    (M : Matrix (Fin k) (Fin N) F) (piv : Fin k → Fin N)
    (hpiv : ∀ i j : Fin k, M i (piv j) = if i = j then 1 else 0) :
    LinearIndependent F M.row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hj := congrFun hc (piv j)
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply] at hj
  have hterm : ∀ i ∈ Finset.univ, c i * M i (piv j) = if i = j then c j else 0 := by
    intro i _
    rw [hpiv i j]
    split_ifs with hij
    · subst hij; ring
    · ring
  rw [Finset.sum_congr rfl hterm] at hj
  simpa using hj

/-- A matrix `G : Matrix (Fin k) (Fin N) F` whose rows belong to a `k`-dimensional code `C` and
which restricts to the identity matrix on a `k`-tuple of pivot coordinates is a generator matrix
for `C`. -/
theorem isGeneratorMatrix_of_finrank_eq_of_rows_mem {F : Type*} [Field F] {N k : ℕ}
    {C : LinearCode F (Fin N)} (hCk : Module.finrank F C = k)
    (G : Matrix (Fin k) (Fin N) F) (hrows : ∀ i : Fin k, G.row i ∈ C)
    (piv : Fin k → Fin N) (hpiv : ∀ i j : Fin k, G i (piv j) = if i = j then 1 else 0) :
    C.IsGeneratorMatrix G := by
  have hli : LinearIndependent F G.row := linearIndependent_rows_of_pivots G piv hpiv
  have hle : G.generatedBy ≤ C := Matrix.generatedBy_le_iff.mpr hrows
  have hdim : Module.finrank F G.generatedBy = Module.finrank F C := by
    rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin, hCk]
  rw [LinearCode.isGeneratorMatrix_def]
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

/-- Systematic generator matrix `(I_k | A)` over `Fin (k + r)`. -/
def sysGenMatrix {F : Type*} [CommRing F] {k r : ℕ} (A : Matrix (Fin k) (Fin r) F) :
    Matrix (Fin k) (Fin (k + r)) F :=
  (Matrix.fromCols 1 A).reindex (Equiv.refl (Fin k)) finSumFinEquiv

/-- Evaluating `sysGenMatrix A` on the left `k` pivot columns yields the identity matrix. -/
@[simp]
theorem sysGenMatrix_castAdd {F : Type*} [CommRing F] {k r : ℕ}
    (A : Matrix (Fin k) (Fin r) F) (i j : Fin k) :
    sysGenMatrix A i (Fin.castAdd r j) = if i = j then 1 else 0 := by
  simp [sysGenMatrix, Matrix.reindex_apply, Matrix.one_apply]

/-- Systematic parity-check matrix `(-Aᵀ | I_r)` paired with `sysGenMatrix A`. -/
def sysCheckMatrix {F : Type*} [CommRing F] {k r : ℕ} (A : Matrix (Fin k) (Fin r) F) :
    Matrix (Fin r) (Fin (k + r)) F :=
  (Matrix.fromCols (-Aᵀ) 1).reindex (Equiv.refl (Fin r)) finSumFinEquiv

/-- `sysCheckMatrix A` is a parity-check matrix for the code generated by `sysGenMatrix A`. -/
theorem sysGenMatrix_isParityCheckMatrix {F : Type*} [Field F] {k r : ℕ}
    (A : Matrix (Fin k) (Fin r) F) :
    (sysGenMatrix A).generatedBy.IsParityCheckMatrix (sysCheckMatrix A) := by
  rw [LinearCode.isParityCheckMatrix_def]
  simpa [sysGenMatrix, sysCheckMatrix, Matrix.reindex_apply] using
    (Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one_submatrix A
      finSumFinEquiv.symm).symm

/-- The code generated by `sysGenMatrix A` has dimension `k`. -/
theorem sysGenMatrix_finrank {F : Type*} [Field F] {k r : ℕ}
    (A : Matrix (Fin k) (Fin r) F) :
    Module.finrank F (sysGenMatrix A).generatedBy = k := by
  have hli : LinearIndependent F (sysGenMatrix A).row :=
    linearIndependent_rows_of_pivots (sysGenMatrix A) (Fin.castAdd r) (sysGenMatrix_castAdd A)
  rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin]

/-- Computable `k × n` Toeplitz generator matrix of a polynomial code `cyclicCodeOfGenPoly n g`
with `k + r = n` and degree `r`. -/
def polyToeplitzMatrix {F : Type*} [Semiring F] {k r n : ℕ} (_ : k + r = n)
    (g : Fin (r + 1) → F) : Matrix (Fin k) (Fin n) F :=
  Matrix.of fun (i : Fin k) (j : Fin n) ↦
    if _ : i.1 ≤ j.1 then
      if h2 : j.1 - i.1 ≤ r then g ⟨j.1 - i.1, Nat.lt_succ_of_le h2⟩ else 0
    else 0

/-- Each row of `polyToeplitzMatrix hkr g` is the codeword of `X^i * codewordToPoly g`. -/
theorem row_polyToeplitzMatrix_eq {F : Type*} [CommRing F] {k r n : ℕ} (hkr : k + r = n)
    (g : Fin (r + 1) → F) (i : Fin k) :
    (polyToeplitzMatrix hkr g).row i =
      polyToCodeword n (Polynomial.X ^ (i : ℕ) * codewordToPoly g) := by
  ext j
  rw [polyToCodeword_apply, Polynomial.coeff_X_pow_mul']
  simp only [Matrix.row_apply, polyToeplitzMatrix, Matrix.of_apply]
  split_ifs with h1 h2
  · exact (coeff_codewordToPoly g ⟨j.1 - i.1, Nat.lt_succ_of_le h2⟩).symm
  · exact (coeff_codewordToPoly_of_ge g (Nat.lt_of_not_ge h2)).symm
  · rfl

/-- The row space of `polyToeplitzMatrix hkr g` is contained in
`cyclicCodeOfGenPoly n (codewordToPoly g)`. -/
theorem generatedBy_polyToeplitzMatrix_le {F : Type*} [Field F] {k r n : ℕ}
    (hkr : k + r = n) (g : Fin (r + 1) → F)
    (hg0 : codewordToPoly g ≠ 0) (hdeg : (codewordToPoly g).natDegree = r) :
    (polyToeplitzMatrix hkr g).generatedBy ≤ cyclicCodeOfGenPoly n (codewordToPoly g) := by
  rw [Matrix.generatedBy_le_iff]
  intro i
  rw [row_polyToeplitzMatrix_eq hkr g i]
  refine polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt ?_ (dvd_mul_left _ _)
  have hd : (Polynomial.X ^ (i : ℕ) * codewordToPoly g).natDegree < n := by
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hg0,
      Polynomial.natDegree_X_pow, hdeg]
    omega
  exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd)

/-- Linear independence of rows of `polyToeplitzMatrix hkr g` whenever `g 0 ≠ 0`. -/
theorem linearIndependent_rows_polyToeplitzMatrix {F : Type*} [Field F] {k r n : ℕ}
    (hkr : k + r = n) (g : Fin (r + 1) → F) (hg0 : g 0 ≠ 0) :
    LinearIndependent F (polyToeplitzMatrix hkr g).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hzero : ∀ m : ℕ, ∀ hm : m < k, c ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hcol := congrFun hc ⟨m, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
        Pi.zero_apply] at hcol
      have hterm : ∀ i ∈ Finset.univ,
          c i * polyToeplitzMatrix hkr g i ⟨m, by omega⟩ =
            if i = ⟨m, hm⟩ then c ⟨m, hm⟩ * g 0 else 0 := by
        intro i _
        rcases lt_trichotomy i.1 m with hlt | rfl | hgt
        · have hi_ne : i ≠ ⟨m, hm⟩ := Fin.ne_of_lt hlt
          simp [hi_ne, ih i.1 hlt i.2]
        · simp [polyToeplitzMatrix]
        · have hi_ne : i ≠ ⟨m, hm⟩ := Fin.ne_of_gt hgt
          have hnot : ¬ (i.1 ≤ m) := Nat.not_le_of_gt hgt
          simp [hi_ne, polyToeplitzMatrix, hnot]
      rw [Finset.sum_congr rfl hterm] at hcol
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hcol
      exact (mul_eq_zero.mp hcol).resolve_right hg0
  intro j
  exact hzero j.1 j.2

/-- When `cyclicCodeOfGenPoly n (codewordToPoly g)` has dimension `k` and `g 0 ≠ 0`,
`polyToeplitzMatrix hkr g` is a generator matrix for `cyclicCodeOfGenPoly n (codewordToPoly g)`. -/
theorem isGeneratorMatrix_polyToeplitzMatrix {F : Type*} [Field F] {k r n : ℕ}
    (hkr : k + r = n) (g : Fin (r + 1) → F) (hg0 : g 0 ≠ 0)
    (hdim : Module.finrank F (cyclicCodeOfGenPoly n (codewordToPoly g)) = k) :
    (cyclicCodeOfGenPoly n (codewordToPoly g) :
      LinearCode F (Fin n)).IsGeneratorMatrix (polyToeplitzMatrix hkr g) := by
  have hdeg_g : (codewordToPoly g).degree ≤ (r : WithBot ℕ) := by
    change (∑ u : Fin (r + 1), Polynomial.monomial (u : ℕ) (g u)).degree ≤ (r : WithBot ℕ)
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun u _ ↦ ?_)
    have hu : u.1 ≤ r := Nat.le_of_lt_succ u.2
    exact (Polynomial.degree_monomial_le u.1 (g u)).trans (WithBot.coe_le_coe.mpr hu)
  have hrow_deg : ∀ i : Fin k,
      (Polynomial.X ^ (i : ℕ) * codewordToPoly g).degree < (n : WithBot ℕ) := by
    intro i
    have hmul : (Polynomial.X ^ (i : ℕ) * codewordToPoly g).degree ≤
        (Polynomial.X ^ (i : ℕ) : Polynomial F).degree + (codewordToPoly g).degree :=
      Polynomial.degree_mul_le _ _
    have hXi : (Polynomial.X ^ (i : ℕ) : Polynomial F).degree = (i.1 : WithBot ℕ) :=
      Polynomial.degree_X_pow i.1
    have hsum : (i.1 : WithBot ℕ) + (r : WithBot ℕ) < (n : WithBot ℕ) := by
      have hi : i.1 + r < n := by omega
      exact_mod_cast hi
    exact lt_of_le_of_lt (hmul.trans (add_le_add hXi.le hdeg_g)) hsum
  have hle : (polyToeplitzMatrix hkr g).generatedBy ≤ cyclicCodeOfGenPoly n (codewordToPoly g) := by
    rw [Matrix.generatedBy_le_iff]
    intro i
    rw [row_polyToeplitzMatrix_eq hkr g i]
    exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt (hrow_deg i) (dvd_mul_left _ _)
  have hli := linearIndependent_rows_polyToeplitzMatrix hkr g hg0
  have hfin : Module.finrank F (polyToeplitzMatrix hkr g).generatedBy =
      Module.finrank F (cyclicCodeOfGenPoly n (codewordToPoly g)) := by
    rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin, hdim]
  rw [LinearCode.isGeneratorMatrix_def]
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

/-- Parity-check criterion from systematic pivot rows and `H * Gᵀ = 0`. -/
theorem isParityCheckMatrix_of_mul_transpose_eq_zero {F : Type*} [Field F] {k r n : ℕ}
    (_ : k + r = n) {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F}
    (hG : C.IsGeneratorMatrix G) (hdim : Module.finrank F C = k)
    (H : Matrix (Fin r) (Fin n) F) (piv : Fin r → Fin n)
    (hpiv : ∀ i j : Fin r, H i (piv j) = if i = j then 1 else 0)
    (hmul : H * Gᵀ = 0) : C.IsParityCheckMatrix H := by
  have hli : LinearIndependent F H.row := linearIndependent_rows_of_pivots H piv hpiv
  have hle : G.generatedBy ≤ H.checkedBy := Matrix.generatedBy_le_checkedBy_iff.mpr hmul
  have hG' : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def (C := C) (G := G)).mp hG
  have hC_le : C ≤ H.checkedBy := hG' ▸ hle
  have hdim_H : Module.finrank F H.checkedBy = k := by
    have hfc := Matrix.finrank_checkedBy H
    rw [hli.rank_matrix, Fintype.card_fin, Fintype.card_fin] at hfc
    omega
  rw [LinearCode.isParityCheckMatrix_def]
  exact (Submodule.eq_of_le_of_finrank_eq hC_le (hdim.trans hdim_H.symm)).symm

/-- Dimension, Toeplitz inclusion, and Toeplitz generator matrix of a constacyclic code
`cyclicCodeOfGenPoly n (codewordToPoly g)` where `codewordToPoly g ∣ X^n - C a` has degree `r`
and `g 0 ≠ 0`. -/
theorem polyCode_finrank_and_isGeneratorMatrix {F : Type*} [Field F] {k r n : ℕ}
    (hkr : k + r = n) (hn : 0 < n) (a : F) (g : Fin (r + 1) → F)
    (hdvd : codewordToPoly g ∣ Polynomial.X ^ n - Polynomial.C a)
    (hdeg : (codewordToPoly g).natDegree = r) (hg0 : g 0 ≠ 0) :
    Module.finrank F (cyclicCodeOfGenPoly n (codewordToPoly g)) = k ∧
      (polyToeplitzMatrix hkr g).generatedBy ≤ cyclicCodeOfGenPoly n (codewordToPoly g) ∧
      (cyclicCodeOfGenPoly n (codewordToPoly g) :
        LinearCode F (Fin n)).IsGeneratorMatrix (polyToeplitzMatrix hkr g) := by
  have hnz : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hdim : Module.finrank F (cyclicCodeOfGenPoly n (codewordToPoly g)) = k := by
    have h := finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hdvd
    rw [hdeg] at h
    omega
  have hg_ne0 : codewordToPoly g ≠ 0 :=
    ne_zero_of_dvd_ne_zero (Polynomial.X_pow_sub_C_ne_zero hn a) hdvd
  exact ⟨hdim, generatedBy_polyToeplitzMatrix_le hkr g hg_ne0 hdeg,
    isGeneratorMatrix_polyToeplitzMatrix hkr g hg0 hdim⟩

/-- Minimum Hamming distance `≥ 2` from nonzero parity-check columns. -/
theorem two_le_hammingMinDist_of_col_ne_zero {F : Type*} [Field F] [DecidableEq F] {N r : ℕ}
    {C : LinearCode F (Fin N)} (hC : C ≠ ⊥) {H : Matrix (Fin r) (Fin N) F}
    (hH : C.IsParityCheckMatrix H) (hcols : ∀ j : Fin N, H.col j ≠ 0) :
    2 ≤ (C : Set (Fin N → F)).hammingMinDist :=
  (LinearCode.two_le_hammingMinDist_iff_col_ne_zero hC hH).mpr hcols

/-- Minimum Hamming distance `≥ 3` from pairwise linearly independent parity-check columns. -/
theorem three_le_hammingMinDist_of_cols {F : Type*} [Field F] [DecidableEq F] {N r : ℕ}
    {C : LinearCode F (Fin N)} (hC : C ≠ ⊥) {H : Matrix (Fin r) (Fin N) F}
    (hH : C.IsParityCheckMatrix H) (h1 : ∀ j : Fin N, H.col j ≠ 0)
    (h2 : ∀ i j : Fin N, i < j → ∀ u : F, u ≠ 0 → H.col i + u • H.col j ≠ 0) :
    3 ≤ (C : Set (Fin N → F)).hammingMinDist := by
  rw [LinearCode.three_le_hammingMinDist_iff_col_ne_zero_and_not_smul hC hH]
  refine ⟨h1, fun i j hij ⟨u, hsmul⟩ ↦ ?_⟩
  have hu : u ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hsmul
    exact h1 j hsmul.symm
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine h2 i j hlt (-u⁻¹) (neg_ne_zero.mpr (inv_ne_zero hu)) ?_
    rw [← hsmul, smul_smul, neg_mul, inv_mul_cancel₀ hu, neg_smul, one_smul, add_neg_cancel]
  · refine h2 j i hgt (-u) (neg_ne_zero.mpr hu) ?_
    rw [← hsmul, neg_smul, add_neg_cancel]

/-- Minimum Hamming distance `≥ 4` from 3-wise linearly independent parity-check columns. -/
theorem four_le_hammingMinDist_of_cols {F : Type*} [Field F] [DecidableEq F] {N r : ℕ}
    {C : LinearCode F (Fin N)} (hC : C ≠ ⊥) {H : Matrix (Fin r) (Fin N) F}
    (hH : C.IsParityCheckMatrix H)
    (h1 : ∀ i : Fin N, H.col i ≠ 0)
    (h2 : ∀ i j : Fin N, i < j → ∀ u : F, u ≠ 0 → H.col i + u • H.col j ≠ 0)
    (h3 : ∀ i j k : Fin N, i < j → j < k →
      ∀ u w : F, u ≠ 0 → w ≠ 0 → H.col i + u • H.col j + w • H.col k ≠ 0) :
    4 ≤ (C : Set (Fin N → F)).hammingMinDist := by
  rw [LinearCode.le_hammingMinDist_iff_linearIndepOn_col hC hH (by decide)]
  intro s hs
  have h12_all : ∀ i j : Fin N, i < j → ∀ u : F, H.col i + u • H.col j ≠ 0 := by
    intro i j hij u
    by_cases hu : u = 0
    · simpa [hu] using h1 i
    · exact h2 i j hij u hu
  have hcard : s.ncard = 0 ∨ s.ncard = 1 ∨ s.ncard = 2 ∨ s.ncard = 3 := by omega
  rcases hcard with hc | hc | hc | hc
  · rw [(Set.ncard_eq_zero (s := s)).mp hc]
    exact linearIndepOn_empty F H.col
  · obtain ⟨i, rfl⟩ := Set.ncard_eq_one.mp hc
    exact (linearIndepOn_singleton_iff F).mpr (h1 i)
  · obtain ⟨i, j, hij, rfl⟩ := Set.ncard_eq_two.mp hc
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact linearIndepOn_pair_of_combos hij (h1 j) (h12_all i j hlt)
    · rw [Set.pair_comm]
      exact linearIndepOn_pair_of_combos hij.symm (h1 i) (h12_all j i hgt)
  · obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Set.ncard_eq_three.mp hc
    rcases lt_or_gt_of_ne hij with hij' | hij' <;>
      rcases lt_or_gt_of_ne hik with hik' | hik' <;>
      rcases lt_or_gt_of_ne hjk with hjk' | hjk'
    · exact linearIndepOn_triple_of_lt h1 h2 h3 hij' hjk'
    · have hset : ({i, j, k} : Set (Fin N)) = {i, k, j} := by
        ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset]
      exact linearIndepOn_triple_of_lt h1 h2 h3 hik' hjk'
    · exfalso; exact absurd (lt_trans hij' hjk') (not_lt.mpr hik'.le)
    · have hset : ({i, j, k} : Set (Fin N)) = {k, i, j} := by
        ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset]
      exact linearIndepOn_triple_of_lt h1 h2 h3 hik' hij'
    · have hset : ({i, j, k} : Set (Fin N)) = {j, i, k} := by
        ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset]
      exact linearIndepOn_triple_of_lt h1 h2 h3 hij' hik'
    · exfalso; exact absurd (lt_trans hij' hik') (not_lt.mpr hjk'.le)
    · have hset : ({i, j, k} : Set (Fin N)) = {j, k, i} := by
        ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset]
      exact linearIndepOn_triple_of_lt h1 h2 h3 hjk' hik'
    · have hset : ({i, j, k} : Set (Fin N)) = {k, j, i} := by
        ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset]
      exact linearIndepOn_triple_of_lt h1 h2 h3 hjk' hij'

/-- Minimum Hamming distance lower bound from exhaustive weight check on `a ᵥ* G`. -/
theorem le_hammingMinDist_of_vecMul_ge {F : Type*} [Field F] [DecidableEq F] {k N : ℕ}
    (G : Matrix (Fin k) (Fin N) F) (hG : G.generatedBy ≠ ⊥) (d : ℕ)
    (hwt : ∀ a : Fin k → F, a ≠ 0 → d ≤ hammingNorm (a ᵥ* G)) :
    d ≤ (G.generatedBy : Set (Fin N → F)).hammingMinDist := by
  have hE : G.generatedBy.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hG (Submodule.toAddSubgroup_injective h)
  refine (Set.le_hammingMinDist_iff_hammingNorm (d := d) hE).mpr fun y hy hy0 ↦ ?_
  change y ∈ G.generatedBy at hy
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
  have ha : a ≠ 0 := fun h ↦ hy0 (by rw [h, Matrix.zero_vecMul])
  exact hwt a ha

/-- Reduces a minimum-weight check over `Fin (k + 1) → ZMod 3` (`3^(k+1)` vectors) to two
`3^k`-sized checks: leading coordinate `1` (any tail) and leading coordinate `0` (nonzero tail). -/
theorem le_hammingNorm_vecMul_succ_zmod3 {k N d : ℕ}
    (G : Matrix (Fin (k + 1)) (Fin N) (ZMod 3))
    (h1 : ∀ c : Fin k → ZMod 3, d ≤ hammingNorm (Fin.cons (1 : ZMod 3) c ᵥ* G))
    (h0 : ∀ c : Fin k → ZMod 3, c ≠ 0 → d ≤ hammingNorm (Fin.cons (0 : ZMod 3) c ᵥ* G))
    (c : Fin (k + 1) → ZMod 3) (hc : c ≠ 0) :
    d ≤ hammingNorm (c ᵥ* G) := by
  have hc_eq : c = Fin.cons (c 0) (Fin.tail c) := (Fin.cons_self_tail c).symm
  by_cases hc0 : c 0 = 0
  · have htail : Fin.tail c ≠ 0 := by
      intro ht
      apply hc
      rw [hc_eq, hc0, ht]
      ext i
      refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hc_eq, hc0]
    exact h0 (Fin.tail c) htail
  · have hscale : c = (c 0) • Fin.cons (1 : ZMod 3) ((c 0)⁻¹ • Fin.tail c) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        simp [Fin.tail, ← mul_assoc, mul_inv_cancel₀ hc0]
    rw [hscale, Matrix.smul_vecMul]
    have hnorm : hammingNorm ((c 0) • (Fin.cons (1 : ZMod 3) ((c 0)⁻¹ • Fin.tail c) ᵥ* G)) =
        hammingNorm (Fin.cons (1 : ZMod 3) ((c 0)⁻¹ • Fin.tail c) ᵥ* G) := by
      simp only [hammingNorm, Finset.card_filter, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [hc0]
    rw [hnorm]
    exact h1 ((c 0)⁻¹ • Fin.tail c)

/-- Parameters `[n, k, 2]` and Toeplitz inclusion for a polynomial code via parity check. -/
theorem polyCode_params_eq_two_of_check {F : Type*} [Field F] [DecidableEq F] {k r n : ℕ}
    (hkr : k + r = n) (hk : 0 < k) (hn : 0 < n) (a : F) (g : Fin (r + 1) → F)
    (hdvd : codewordToPoly g ∣ Polynomial.X ^ n - Polynomial.C a)
    (hdeg : (codewordToPoly g).natDegree = r) (hg0 : g 0 ≠ 0)
    (H : Matrix (Fin r) (Fin n) F) (piv : Fin r → Fin n)
    (hpiv : ∀ i j : Fin r, H i (piv j) = if i = j then 1 else 0)
    (hmul : H * (polyToeplitzMatrix hkr g)ᵀ = 0)
    (hcols : ∀ j : Fin n, H.col j ≠ 0)
    (hw0 : (polyToeplitzMatrix hkr g).row ⟨0, hk⟩ ≠ 0)
    (hwn : hammingNorm ((polyToeplitzMatrix hkr g).row ⟨0, hk⟩) = 2) :
    Module.finrank F (cyclicCodeOfGenPoly n (codewordToPoly g)) = k ∧
      (cyclicCodeOfGenPoly n (codewordToPoly g) : Set (Fin n → F)).hammingMinDist = 2 ∧
      (polyToeplitzMatrix hkr g).generatedBy ≤ cyclicCodeOfGenPoly n (codewordToPoly g) := by
  obtain ⟨hdim, hle, hgen⟩ :=
    polyCode_finrank_and_isGeneratorMatrix hkr hn a g hdvd hdeg hg0
  have hH :
      (cyclicCodeOfGenPoly n (codewordToPoly g) :
        LinearCode F (Fin n)).IsParityCheckMatrix H :=
    isParityCheckMatrix_of_mul_transpose_eq_zero hkr hgen hdim H piv hpiv hmul
  have hne : (cyclicCodeOfGenPoly n (codewordToPoly g) : LinearCode F (Fin n)) ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hdim
    omega
  have hd_ge : 2 ≤ (cyclicCodeOfGenPoly n (codewordToPoly g) : Set (Fin n → F)).hammingMinDist :=
    two_le_hammingMinDist_of_col_ne_zero hne hH hcols
  have hd_le : (cyclicCodeOfGenPoly n (codewordToPoly g) : Set (Fin n → F)).hammingMinDist ≤ 2 :=
    (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _)
      (hle (Matrix.row_mem_generatedBy _ ⟨0, hk⟩)) hw0).trans_eq hwn
  exact ⟨hdim, le_antisymm hd_le hd_ge, hle⟩

/-- Parameters `[n, k, d]` and Toeplitz inclusion for a polynomial code via `vecMul` weight
check. -/
theorem polyCode_params_of_vecMul {F : Type*} [Field F] [DecidableEq F] {k r n d : ℕ}
    (hkr : k + r = n) (hn : 0 < n) (a : F) (g : Fin (r + 1) → F)
    (hdvd : codewordToPoly g ∣ Polynomial.X ^ n - Polynomial.C a)
    (hdeg : (codewordToPoly g).natDegree = r) (hg0 : g 0 ≠ 0)
    (hwt_ge : ∀ c : Fin k → F, c ≠ 0 → d ≤ hammingNorm (c ᵥ* polyToeplitzMatrix hkr g))
    (u : Fin k → F) (hu0 : u ᵥ* polyToeplitzMatrix hkr g ≠ 0)
    (hu_wt : hammingNorm (u ᵥ* polyToeplitzMatrix hkr g) = d) :
    Module.finrank F (cyclicCodeOfGenPoly n (codewordToPoly g)) = k ∧
      (cyclicCodeOfGenPoly n (codewordToPoly g) : Set (Fin n → F)).hammingMinDist = d ∧
      (polyToeplitzMatrix hkr g).generatedBy ≤ cyclicCodeOfGenPoly n (codewordToPoly g) := by
  obtain ⟨hdim, hle, hgen⟩ :=
    polyCode_finrank_and_isGeneratorMatrix hkr hn a g hdvd hdeg hg0
  have hgen_eq :
      (polyToeplitzMatrix hkr g).generatedBy = cyclicCodeOfGenPoly n (codewordToPoly g) :=
    (LinearCode.isGeneratorMatrix_def (C := cyclicCodeOfGenPoly n (codewordToPoly g))
      (G := polyToeplitzMatrix hkr g)).mp hgen
  have hne : (polyToeplitzMatrix hkr g).generatedBy ≠ ⊥ := by
    intro hbot
    have hu_mem : u ᵥ* polyToeplitzMatrix hkr g ∈ (polyToeplitzMatrix hkr g).generatedBy :=
      Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩
    rw [hbot, Submodule.mem_bot] at hu_mem
    exact hu0 hu_mem
  have hd_ge : d ≤ (cyclicCodeOfGenPoly n (codewordToPoly g) : Set (Fin n → F)).hammingMinDist := by
    rw [← hgen_eq]
    exact le_hammingMinDist_of_vecMul_ge (polyToeplitzMatrix hkr g) hne d hwt_ge
  have hd_le : (cyclicCodeOfGenPoly n (codewordToPoly g) : Set (Fin n → F)).hammingMinDist ≤ d :=
    (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _)
      (hle (Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩)) hu0).trans_eq hu_wt
  exact ⟨hdim, le_antisymm hd_le hd_ge, hle⟩

/-- Generator matrix verification for `plotkinSumCode C₁ C₂` via Toeplitz decompositions. -/
theorem plotkinSumCode_isGeneratorMatrix {k r₁ r₂ n : ℕ}
    (hk₁ : (n - r₁) + r₁ = n) (hk₂ : (n - r₂) + r₂ = n)
    (g₁ : Fin (r₁ + 1) → ZMod 3) (g₂ : Fin (r₂ + 1) → ZMod 3)
    {C₁ C₂ : LinearCode (ZMod 3) (Fin n)}
    (hT₁ : (polyToeplitzMatrix hk₁ g₁).generatedBy ≤ C₁)
    (hT₂ : (polyToeplitzMatrix hk₂ g₂).generatedBy ≤ C₂)
    (hdim : Module.finrank (ZMod 3) (plotkinSumCode C₁ C₂) = k)
    (G : Matrix (Fin k) (Fin (2 * n)) (ZMod 3))
    (Q₁ : Matrix (Fin k) (Fin (n - r₁)) (ZMod 3))
    (Q₂ : Matrix (Fin k) (Fin (n - r₂)) (ZMod 3))
    (hleft : ∀ i : Fin k, ∀ j : Fin n,
      G i ⟨j.1, by omega⟩ = (Q₁ * polyToeplitzMatrix hk₁ g₁) i j)
    (hright : ∀ i : Fin k, ∀ j : Fin n,
      G i ⟨n + j.1, by omega⟩ - G i ⟨j.1, by omega⟩ =
        (Q₂ * polyToeplitzMatrix hk₂ g₂) i j)
    (piv : Fin k → Fin (2 * n))
    (hpiv : ∀ i j : Fin k, G i (piv j) = if i = j then 1 else 0) :
    (plotkinSumCode C₁ C₂).IsGeneratorMatrix G := by
  let T₁ := polyToeplitzMatrix hk₁ g₁
  let T₂ := polyToeplitzMatrix hk₂ g₂
  have hrows : ∀ i : Fin k, G.row i ∈ plotkinSumCode C₁ C₂ := by
    intro i
    rw [mem_plotkinSumCode_iff]
    refine ⟨(Q₁ * T₁).row i, hT₁ (Matrix.mem_generatedBy_iff.mpr ⟨Q₁.row i, rfl⟩),
      (Q₂ * T₂).row i, hT₂ (Matrix.mem_generatedBy_iff.mpr ⟨Q₂.row i, rfl⟩),
      fun j ↦ ?_, fun j ↦ ?_⟩
    · have hidx : finProdFinEquiv ((0 : Fin 2), j) = ⟨j.1, by omega⟩ := by
        ext
        simp [finProdFinEquiv]
      rw [hidx, Matrix.row_apply, hleft i j]
      rfl
    · have hidx : finProdFinEquiv ((1 : Fin 2), j) = ⟨n + j.1, by omega⟩ := by
        ext
        simp [finProdFinEquiv, Nat.add_comm]
      rw [hidx, Matrix.row_apply, Matrix.row_apply]
      exact eq_add_of_sub_eq' ((hleft i j) ▸ (hright i j))
  exact isGeneratorMatrix_of_finrank_eq_of_rows_mem hdim G hrows piv hpiv

/-- Generator matrix verification for `C₁ ⊔ C₂` via Toeplitz decompositions. -/
theorem psiCode_two_isGeneratorMatrix {k r₁ r₂ n : ℕ}
    (hk₁ : (n - r₁) + r₁ = n) (hk₂ : (n - r₂) + r₂ = n)
    (g₁ : Fin (r₁ + 1) → ZMod 3) (g₂ : Fin (r₂ + 1) → ZMod 3)
    {C₁ C₂ : LinearCode (ZMod 3) (Fin n)}
    (hT₁ : (polyToeplitzMatrix hk₁ g₁).generatedBy ≤ C₁)
    (hT₂ : (polyToeplitzMatrix hk₂ g₂).generatedBy ≤ C₂)
    (hdim : Module.finrank (ZMod 3) (C₁ ⊔ C₂ : LinearCode (ZMod 3) (Fin n)) = k)
    (G : Matrix (Fin k) (Fin n) (ZMod 3))
    (Q₁ : Matrix (Fin k) (Fin (n - r₁)) (ZMod 3))
    (Q₂ : Matrix (Fin k) (Fin (n - r₂)) (ZMod 3))
    (hsum : G = Q₁ * polyToeplitzMatrix hk₁ g₁ + Q₂ * polyToeplitzMatrix hk₂ g₂)
    (piv : Fin k → Fin n)
    (hpiv : ∀ i j : Fin k, G i (piv j) = if i = j then 1 else 0) :
    (C₁ ⊔ C₂ : LinearCode (ZMod 3) (Fin n)).IsGeneratorMatrix G := by
  let T₁ := polyToeplitzMatrix hk₁ g₁
  let T₂ := polyToeplitzMatrix hk₂ g₂
  have hrows : ∀ i : Fin k, G.row i ∈ (C₁ ⊔ C₂ : LinearCode (ZMod 3) (Fin n)) := by
    intro i
    have hrow_eq : G.row i = (Q₁ * T₁).row i + (Q₂ * T₂).row i := by
      rw [hsum]
      rfl
    rw [hrow_eq]
    exact Submodule.mem_sup.mpr
      ⟨(Q₁ * T₁).row i, hT₁ (Matrix.mem_generatedBy_iff.mpr ⟨Q₁.row i, rfl⟩),
       (Q₂ * T₂).row i, hT₂ (Matrix.mem_generatedBy_iff.mpr ⟨Q₂.row i, rfl⟩), rfl⟩
  exact isGeneratorMatrix_of_finrank_eq_of_rows_mem hdim G hrows piv hpiv

end MatrixAndToeplitzCriteria

end Papers.arxiv_2205_08964
