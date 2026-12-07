module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rogerson, Frank Pollmann, Ananda Roy,
   "Entanglement entropy and negativity in the Ising model with defects", arXiv:2204.03601 (v3),
   https://arxiv.org/abs/2204.03601, DOI: https://doi.org/10.1007/JHEP06(2022)165. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases

/-!
# Pauli Matrices, Tensor-Site Operators, and Jordan–Wigner Majorana Families

This module provides the finite-dimensional Pauli matrices (`pauliX`, `pauliY`, `pauliZ`),
multi-qubit site tensor products (`tensorSite`) acting on `Fin m → Fin 2`, the abstract Majorana
family predicate (`IsMajoranaFamily`), and the canonical $2^m \times 2^m$ Jordan–Wigner Majorana
matrix construction (`majoranaSiteFactor`, `majoranaMatrix`, `isMajoranaFamily_majoranaMatrix`)
used throughout the spin-chain and fermionic defect formalization of `arXiv:2204.03601v3`.

## Main declarations

- **Majorana families**: `Papers.arxiv_2204_03601.IsMajoranaFamily`, `isMajoranaFamily_iff`,
  `IsMajoranaFamily.isHermitian`, `IsMajoranaFamily.anticomm`, `IsMajoranaFamily.mul_self`,
  `IsMajoranaFamily.anticomm_of_ne`, `IsMajoranaFamily.mem_unitaryGroup`.
- **Single-qubit Pauli matrices**: `Papers.arxiv_2204_03601.pauliX`,
  `Papers.arxiv_2204_03601.pauliY`, `Papers.arxiv_2204_03601.pauliZ`, and their definitional
  expansions `pauliX_def`, `pauliY_def`, `pauliZ_def`.
- **Multi-qubit tensor products and Jordan–Wigner matrices**:
  `Papers.arxiv_2204_03601.tensorSite`, `tensorSite_apply`, `tensorSite_mul`,
  `tensorSite_conjTranspose`, `tensorSite_one`,
  `Papers.arxiv_2204_03601.majoranaSiteFactor`, `majoranaSiteFactor_def`,
  `Papers.arxiv_2204_03601.majoranaMatrix`, `majoranaMatrix_def`, `card_majoranaIndex`,
  `isMajoranaFamily_majoranaMatrix`.

## Source correspondence

Supports Section 2 (Eqs. (2.1), (2.4)–(2.8)) and Appendix A of
`EE_EN_TFI_defect.tex` (`arXiv:2204.03601v3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_03601

open scoped BigOperators Matrix

/-! ### Section 1: Majorana Matrix Families -/

section MajoranaFamily

/-- A family of $N$ complex matrices $\psi_1, \ldots, \psi_N$ is a **Majorana family** if every
$\psi_i$ is Hermitian and they satisfy the Clifford anticommutation relations
$\psi_i \psi_j + \psi_j \psi_i = 2 \delta_{ij} I$. -/
def IsMajoranaFamily {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : Fin N → Matrix ι ι ℂ) : Prop :=
  (∀ i, (ψ i).IsHermitian) ∧
    ∀ i j, ψ i * ψ j + ψ j * ψ i = if i = j then (2 : ℂ) • (1 : Matrix ι ι ℂ) else 0

/-- Definitional characterization of `IsMajoranaFamily`. -/
lemma isMajoranaFamily_iff {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : Fin N → Matrix ι ι ℂ} :
    IsMajoranaFamily ψ ↔
      (∀ i, (ψ i).IsHermitian) ∧
        ∀ i j, ψ i * ψ j + ψ j * ψ i = if i = j then (2 : ℂ) • (1 : Matrix ι ι ℂ) else 0 := by
  rfl

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : Fin N → Matrix ι ι ℂ}

/-- Every matrix in a Majorana family is Hermitian. -/
lemma IsMajoranaFamily.isHermitian (hψ : IsMajoranaFamily ψ) (i : Fin N) :
    (ψ i).IsHermitian := hψ.1 i

/-- Clifford anticommutation relation for a Majorana family. -/
lemma IsMajoranaFamily.anticomm (hψ : IsMajoranaFamily ψ) (i j : Fin N) :
    ψ i * ψ j + ψ j * ψ i = if i = j then (2 : ℂ) • (1 : Matrix ι ι ℂ) else 0 := hψ.2 i j

/-- Every matrix in a Majorana family squares to the identity matrix. -/
lemma IsMajoranaFamily.mul_self (hψ : IsMajoranaFamily ψ) (i : Fin N) : ψ i * ψ i = 1 := by
  have h := hψ.2 i i
  rw [ite_eq_left rfl, ← two_smul ℂ (ψ i * ψ i)] at h
  exact smul_right_injective (Matrix ι ι ℂ) (by norm_num : (2 : ℂ) ≠ 0) h

/-- Distinct matrices in a Majorana family anticommute: $\psi_i \psi_j = -\psi_j \psi_i$. -/
lemma IsMajoranaFamily.anticomm_of_ne (hψ : IsMajoranaFamily ψ) {i j : Fin N} (hij : i ≠ j) :
    ψ i * ψ j = -(ψ j * ψ i) := by
  have h := hψ.2 i j; rw [ite_eq_right hij] at h; exact eq_neg_of_add_eq_zero_left h

/-- Every matrix in a Majorana family is unitary. -/
lemma IsMajoranaFamily.mem_unitaryGroup (hψ : IsMajoranaFamily ψ) (i : Fin N) :
    ψ i ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (hψ.isHermitian i).eq,
    hψ.mul_self i]

end MajoranaFamily

/-! ### Section 2: Single-Qubit Pauli Matrices, Tensor-Site Products, and Jordan–Wigner Matrices -/

section JordanWigner

/-- Single-qubit Pauli $X$ matrix on `Fin 2`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional expansion of `pauliX`. -/
lemma pauliX_def : pauliX = Matrix.of fun i j ↦ if i = j then 0 else 1 := by rfl

/-- Single-qubit Pauli $Y$ matrix on `Fin 2`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -Complex.I else Complex.I

/-- Definitional expansion of `pauliY`. -/
lemma pauliY_def :
    pauliY = Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -Complex.I else Complex.I := by
  rfl

/-- Single-qubit Pauli $Z$ matrix on `Fin 2`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

/-- Definitional expansion of `pauliZ`. -/
lemma pauliZ_def :
    pauliZ = Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0 := by rfl

private lemma pauliX_herm : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def]

private lemma pauliY_herm : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY_def]

private lemma pauliZ_herm : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_def]

private lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliY_sq : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_def, Matrix.mul_apply]

private lemma pauliXY_anti : pauliX * pauliY = -(pauliY * pauliX) :=
  eq_neg_of_add_eq_zero_left <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX_def, pauliY_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliXZ_anti : pauliX * pauliZ = -(pauliZ * pauliX) :=
  eq_neg_of_add_eq_zero_left <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX_def, pauliZ_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliYZ_anti : pauliY * pauliZ = -(pauliZ * pauliY) :=
  eq_neg_of_add_eq_zero_left <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliY_def, pauliZ_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Kronecker tensor product of $m$ single-qubit $2 \times 2$ complex matrices acting on
`Fin m → Fin 2`. -/
def tensorSite {m : ℕ} (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  Matrix.of fun a b ↦ ∏ r : Fin m, M r (a r) (b r)

/-- Matrix entry formula for `tensorSite`. -/
lemma tensorSite_apply {m : ℕ} (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin m → Fin 2) :
    tensorSite M a b = ∏ r : Fin m, M r (a r) (b r) := by rfl

/-- Sitewise multiplicativity of `tensorSite`. -/
lemma tensorSite_mul {m : ℕ} (M M' : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorSite M * tensorSite M' = tensorSite (fun r ↦ M r * M' r) := by
  ext a b; rw [Matrix.mul_apply, tensorSite_apply]
  simp_rw [tensorSite_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun (r : Fin m) (c : Fin 2) ↦ M r (a r) c * M' r c (b r)).symm

/-- Conjugate transpose of `tensorSite` acts sitewise. -/
lemma tensorSite_conjTranspose {m : ℕ} (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorSite M)ᴴ = tensorSite (fun r ↦ (M r)ᴴ) := by
  ext a b; simp only [Matrix.conjTranspose_apply, tensorSite_apply, star_prod]

/-- The tensor product of $m$ copies of the $2 \times 2$ identity matrix is the identity matrix. -/
@[simp]
lemma tensorSite_one {m : ℕ} :
    tensorSite (fun _ : Fin m ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext a b; rw [tensorSite_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right hab]
    have ⟨r, hr⟩ : ∃ r : Fin m, a r ≠ b r := by
      by_contra h; push Not at h; exact hab (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

private lemma tensorSite_update_neg {m : ℕ} (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin m) :
    tensorSite (Function.update M k (-M k)) = -(tensorSite M) := by
  ext a b; simp only [Matrix.neg_apply, tensorSite_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Matrix.neg_apply, neg_mul]
  congr 2
  exact Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]

/-- Single-site Pauli factor of the $j$-th canonical Jordan–Wigner Majorana matrix on $m$ qubits. -/
def majoranaSiteFactor (m : ℕ) (j : Fin (2 * m)) (r : Fin m) : Matrix (Fin 2) (Fin 2) ℂ :=
  if r.val < j.val / 2 then pauliZ
  else if r.val = j.val / 2 then (if j.val % 2 = 0 then pauliX else pauliY)
  else 1

/-- Definitional expansion of `majoranaSiteFactor`. -/
lemma majoranaSiteFactor_def (m : ℕ) (j : Fin (2 * m)) (r : Fin m) :
    majoranaSiteFactor m j r =
      if r.val < j.val / 2 then pauliZ
      else if r.val = j.val / 2 then (if j.val % 2 = 0 then pauliX else pauliY)
      else 1 := by rfl

/-- Canonical $2^m \times 2^m$ Jordan–Wigner Majorana matrices $\psi_0, \ldots, \psi_{2m-1}$ acting
on `Fin m → Fin 2`. -/
def majoranaMatrix (m : ℕ) (j : Fin (2 * m)) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  tensorSite (majoranaSiteFactor m j)

/-- Definitional expansion of `majoranaMatrix`. -/
lemma majoranaMatrix_def (m : ℕ) (j : Fin (2 * m)) :
    majoranaMatrix m j = tensorSite (majoranaSiteFactor m j) := by rfl

/-- Dimension $2^m$ of the canonical $m$-qubit Majorana representation space `Fin m → Fin 2`. -/
lemma card_majoranaIndex (m : ℕ) : Fintype.card (Fin m → Fin 2) = 2 ^ m := by
  simp [Fintype.card_pi]

/-- The canonical Jordan–Wigner matrices `majoranaMatrix m` form a Majorana family of $2m$
matrices of size $2^m \times 2^m$. -/
theorem isMajoranaFamily_majoranaMatrix (m : ℕ) : IsMajoranaFamily (majoranaMatrix m) := by
  refine ⟨fun j ↦ ?_, fun i j ↦ ?_⟩
  · rw [Matrix.IsHermitian, majoranaMatrix_def, tensorSite_conjTranspose]
    congr 1; funext r; rw [majoranaSiteFactor_def]; split_ifs
    exacts [pauliZ_herm.eq, pauliX_herm.eq, pauliY_herm.eq, Matrix.isHermitian_one.eq]
  · by_cases hij : i = j
    · subst hij
      have hsq : (fun r ↦ majoranaSiteFactor m i r * majoranaSiteFactor m i r) = fun _ ↦ 1 := by
        funext r; rw [majoranaSiteFactor_def]; split_ifs
        exacts [pauliZ_sq, pauliX_sq, pauliY_sq, one_mul 1]
      rw [ite_eq_left rfl, majoranaMatrix_def, tensorSite_mul, hsq, tensorSite_one, two_smul]
    · rw [ite_eq_right hij]
      have hanti : ∀ a b : Fin (2 * m), a.val < b.val →
          majoranaMatrix m a * majoranaMatrix m b = -(majoranaMatrix m b * majoranaMatrix m a) := by
        intro a b hab
        let k : Fin m := ⟨a.val / 2, by omega⟩
        rw [majoranaMatrix_def, majoranaMatrix_def, tensorSite_mul, tensorSite_mul,
          ← tensorSite_update_neg _ k]
        congr 1; funext r
        by_cases hrk : r = k
        · subst hrk; rw [Function.update_self, majoranaSiteFactor_def, majoranaSiteFactor_def]
          dsimp only [k]
          by_cases hdiv : a.val / 2 = b.val / 2
          · have ha0 : a.val % 2 = 0 := by omega
            have hb1 : b.val % 2 = 1 := by omega
            simp only [lt_irrefl, ↓reduceIte, hdiv, ha0, hb1, one_ne_zero]; exact pauliXY_anti
          · have hlt : a.val / 2 < b.val / 2 := by omega
            simp only [lt_irrefl, ↓reduceIte, hlt]; split_ifs
            exacts [pauliXZ_anti, pauliYZ_anti]
        · rw [Function.update_of_ne hrk, majoranaSiteFactor_def, majoranaSiteFactor_def]
          have hne : r.val ≠ a.val / 2 := fun h ↦ hrk (Fin.ext h)
          by_cases hrlt : r.val < a.val / 2
          · have hrlt' : r.val < b.val / 2 := by omega
            simp only [hrlt, hrlt', ↓reduceIte]
          · simp only [hrlt, hne, ↓reduceIte, one_mul, mul_one]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · rw [hanti i j hlt, neg_add_cancel]
      · rw [hanti j i hgt, add_neg_cancel]

end JordanWigner

end Papers.arxiv_2204_03601

end
