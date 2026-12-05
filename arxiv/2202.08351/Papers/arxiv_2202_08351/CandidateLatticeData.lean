module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiu-Yen Kao, Braxton Osting, Jackson C.
   Turner, "Flat tori with large Laplacian eigenvalues in dimensions up to eight",
   arXiv:2202.08351 (v1), https://arxiv.org/abs/2202.08351, DOI:
   https://doi.org/10.1137/22m1478823. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Geometry.Riemannian.LatticeFlatTorus.Weyl
public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski

import PaperLib.LinearAlgebra.Matrix.BlockBorder
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Candidate Lattice Data for Flat Torus Eigenvalue Optimization

Combinatorial, matrix, Cholesky, determinant, $E_8$-embedding, and numerical table data for the
candidate flat tori $T^\circ_{k,d} = \mathbb{R}^d / B^\circ_{k,d}\mathbb{Z}^d$
($1 \le d \le 8$, $k \ge 1$).

## Main declarations

- **Multiplicity pairing**: `Papers.arxiv_2202_08351.kappa`, `kappa_def`, `kappa_zero`,
  `kappa_one`, `kappa_two`, `kappa_ge_two_of_pos`, `kappa_ge_four_of_three_le`, `even_kappa`.
- **Matrices & bases**: `calGInt`, `calG`, `candGramInt`, `candGram`, `upperLeftM7`,
  `isSymm_calGInt`, `isSymm_calG`, `isSymm_candGramInt`, `isSymm_candGram`, `calG_posDef`,
  `candGram_posDef`, `candBasis`, `candBasis_det_ne_zero`, `candBasis_inv_mul_inv_transpose`.
- **$E_8$ quadratic bounds**: `e8EmbRat`, `e8EmbRat_transpose_mul_self`, `e8EmbDouble`,
  `e8EmbDoubleInv`, `e8EmbDouble_transpose_mul_self`, `e8EmbDoubleInv_mul_e8EmbDouble`,
  `dotProduct_calGInt_four_ge_eight`, `dotProduct_upperLeftM7_ge_two`, `dotProduct_calGInt_split`,
  `dotProduct_candGramInt_ge`, `dotProduct_candGramInt_ge_eight`.
- **Determinants & Table `t:EigTable` constants**: `det_candGram_one`..`det_candGram_eight`,
  `det_candGram_pos`, `candShiftConst`, `candScaleConst`, `weylRatioConst`,
  `candLamFormula_eq`, `weylRatioConst_one`, `weylRatioConst_two_gt`..`weylRatioConst_eight_gt`.
- **`t:Lam1` & `LamVals.tex`**: `candLamFormula_k1_d1`..`candLamFormula_k1_d8`, `lamValsTable`,
  `lamValsTable_approx`.

## Source correspondence

- `main.tex`: all declarations above.
- `LamVals.tex`: `lamValsTable`, `lamValsTable_approx`.

## Formalization Notes

- **Erratum #1 (`t:EigTable`, $d = 6$)**: `main.tex` prints $h_6 = 2^{11/6}$ and
  $h_6 / g_6 = \pi / (\sqrt{2}\sqrt[3]{3}) \approx 1.54$. From
  $\det G^\circ_{k,6} = 16 \kappa^8 (2\kappa^2 - 5) = 32\kappa^8(\kappa^2 - \frac{5}{2})$, the
  true constant is $h_6 = 8 \cdot 32^{-1/6} = 2^{13/6}$, giving
  $h_6 / g_6 = \pi \cdot 2^{-1/6} 3^{-1/3} > 1.94$ (matching `LamVals.tex`).
- **Erratum #1b (`t:EigTable`, $d = 4, 7, 8$ rounding)**: true $h_d / g_d$ values are
  $\approx 1.8680 > 1.86$ ($d = 4$), $\approx 1.9794 > 1.97$ ($d = 7$),
  $\approx 2.0073 > 2.00$ ($d = 8$).
-/

public section

open MeasureTheory Matrix
open scoped Real

namespace Papers.arxiv_2202_08351

section Kappa

/-- Even ceiling `2 * ⌈k / 2⌉` used for torus eigenvalue multiplicity pairing. -/
def kappa (k : ℕ) : ℕ := 2 * ((k + 1) / 2)

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def (k : ℕ) : kappa k = 2 * ((k + 1) / 2) := by rfl
@[simp, grind =] theorem kappa_zero : kappa 0 = 0 := by rfl
@[simp, grind =] theorem kappa_one : kappa 1 = 2 := by rfl
@[simp, grind =] theorem kappa_two : kappa 2 = 2 := by rfl
/-- For `0 < k`, `2 ≤ kappa k`. -/
theorem kappa_ge_two_of_pos {k : ℕ} (hk : 0 < k) : 2 ≤ kappa k := by rw [kappa_def]; omega
/-- For `3 ≤ k`, `4 ≤ kappa k`. -/
theorem kappa_ge_four_of_three_le {k : ℕ} (hk : 3 ≤ k) : 4 ≤ kappa k := by rw [kappa_def]; omega
/-- `kappa k` is always even. -/
theorem even_kappa (k : ℕ) : Even (kappa k) := ⟨(k + 1) / 2, by rw [kappa_def]; ring⟩
/-- For `0 < k`, `0 < kappa k`. -/
theorem kappa_pos_of_pos {k : ℕ} (hk : 0 < k) : 0 < kappa k := by rw [kappa_def]; omega
/-- For `0 < k`, `4 ≤ kappa k ^ 2`. -/
theorem kappa_sq_ge_four_of_pos {k : ℕ} (hk : 0 < k) : 4 ≤ kappa k ^ 2 := by
  nlinarith [kappa_ge_two_of_pos hk]
/-- Odd-even pairing `kappa (2 * m - 1) = 2 * m` for `1 ≤ m`. -/
theorem kappa_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) : kappa (2 * m - 1) = 2 * m := by
  rw [kappa_def]; omega
/-- Even pairing `kappa (2 * m) = 2 * m`. -/
theorem kappa_two_mul (m : ℕ) : kappa (2 * m) = 2 * m := by rw [kappa_def]; omega
/-- Explicit pairing `kappa (2 * m + 1) = 2 * (m + 1)`. -/
@[simp, grind =] theorem kappa_two_mul_add_one (m : ℕ) : kappa (2 * m + 1) = 2 * (m + 1) := by
  rw [kappa_def]; omega

end Kappa

section CandidateMatrices

/-- Integer template $8 \times 8$ Gram matrix $\mathcal{G}_k$ with parameter $K = \kappa(k)^2$. -/
def calGInt (K : ℕ) : Matrix (Fin 8) (Fin 8) ℤ := let k : ℤ := K; Matrix.of ![
  ![2 * k, k, k, 0, k, 0, k, -4], ![k, 2 * k, 0, 0, 0, 0, k, -4],
  ![k, 0, 2 * k, 0, k, 0, 0, 0], ![0, 0, 0, 2 * k, -k, k, -k, 0],
  ![k, 0, k, -k, 2 * k, 0, k, 0], ![0, 0, 0, k, 0, 2 * k, -k, 0],
  ![k, k, 0, -k, k, -k, 2 * k, -4], ![-4, -4, 0, 0, 0, 0, -4, 8]]

/-- Definitional unfolding of `calGInt`. -/
theorem calGInt_def (K : ℕ) : calGInt K = let k : ℤ := K; Matrix.of ![
  ![2 * k, k, k, 0, k, 0, k, -4], ![k, 2 * k, 0, 0, 0, 0, k, -4],
  ![k, 0, 2 * k, 0, k, 0, 0, 0], ![0, 0, 0, 2 * k, -k, k, -k, 0],
  ![k, 0, k, -k, 2 * k, 0, k, 0], ![0, 0, 0, k, 0, 2 * k, -k, 0],
  ![k, k, 0, -k, k, -k, 2 * k, -4], ![-4, -4, 0, 0, 0, 0, -4, 8]] := by rfl

@[simp, grind =]
theorem calGInt_apply (K : ℕ) (i j : Fin 8) : calGInt K i j = (let k : ℤ := K; ![
  ![2 * k, k, k, 0, k, 0, k, -4], ![k, 2 * k, 0, 0, 0, 0, k, -4],
  ![k, 0, 2 * k, 0, k, 0, 0, 0], ![0, 0, 0, 2 * k, -k, k, -k, 0],
  ![k, 0, k, -k, 2 * k, 0, k, 0], ![0, 0, 0, k, 0, 2 * k, -k, 0],
  ![k, k, 0, -k, k, -k, 2 * k, -4], ![-4, -4, 0, 0, 0, 0, -4, 8]] i j) := by rfl

/-- `calGInt K` is symmetric for every `K`. -/
theorem isSymm_calGInt (K : ℕ) : (calGInt K).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem calGInt_transpose (K : ℕ) : (calGInt K)ᵀ = calGInt K := (isSymm_calGInt K).eq

/-- Upper-left $7 \times 7$ block of `calGInt 1`. -/
def upperLeftM7 : Matrix (Fin 7) (Fin 7) ℤ := (calGInt 1).submatrix Fin.castSucc Fin.castSucc
/-- Definitional unfolding of `upperLeftM7`. -/
theorem upperLeftM7_def : upperLeftM7 = (calGInt 1).submatrix Fin.castSucc Fin.castSucc := by rfl
@[simp, grind =]
theorem upperLeftM7_apply (i j : Fin 7) :
    upperLeftM7 i j = calGInt 1 i.castSucc j.castSucc := by rfl
/-- `upperLeftM7` is symmetric. -/
theorem isSymm_upperLeftM7 : upperLeftM7.IsSymm := (isSymm_calGInt 1).submatrix Fin.castSucc

/-- Lower-right $d \times d$ integer submatrix of `calGInt (kappa k ^ 2)` (zero for `d > 8`). -/
def candGramInt (k d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  if hd : d ≤ 8 then (calGInt (kappa k ^ 2)).submatrix
    (fun i : Fin d ↦ ⟨8 - d + i.1, by omega⟩) (fun j : Fin d ↦ ⟨8 - d + j.1, by omega⟩) else 0
/-- Definitional unfolding of `candGramInt`. -/
theorem candGramInt_def (k d : ℕ) : candGramInt k d = if hd : d ≤ 8 then
    (calGInt (kappa k ^ 2)).submatrix
      (fun i : Fin d ↦ ⟨8 - d + i.1, by omega⟩) (fun j : Fin d ↦ ⟨8 - d + j.1, by omega⟩)
  else 0 := by rfl
@[simp, grind =]
theorem candGramInt_apply {k d : ℕ} (hd : d ≤ 8) (i j : Fin d) : candGramInt k d i j =
    calGInt (kappa k ^ 2) ⟨8 - d + i.1, by omega⟩ ⟨8 - d + j.1, by omega⟩ := by
  simp [candGramInt_def, hd]
/-- `candGramInt k d` is symmetric. -/
theorem isSymm_candGramInt (k d : ℕ) : (candGramInt k d).IsSymm := by
  by_cases hd : d ≤ 8
  · ext i j; simp only [Matrix.transpose_apply, candGramInt_apply hd]
    exact (isSymm_calGInt (kappa k ^ 2)).apply _ _
  · simp [candGramInt_def, hd]

/-- Real $8 \times 8$ candidate Gram matrix $\mathcal{G}_k$. -/
noncomputable def calG (k : ℕ) : Matrix (Fin 8) (Fin 8) ℝ := (calGInt (kappa k ^ 2)).map Int.cast
/-- Definitional unfolding of `calG`. -/
theorem calG_def (k : ℕ) : calG k = (calGInt (kappa k ^ 2)).map Int.cast := by rfl
@[simp, grind =]
theorem calG_apply (k : ℕ) (i j : Fin 8) : calG k i j = (calGInt (kappa k ^ 2) i j : ℝ) := by rfl
/-- `calG k` is symmetric. -/
theorem isSymm_calG (k : ℕ) : (calG k).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, calG_apply]
  exact congrArg Int.cast ((isSymm_calGInt (kappa k ^ 2)).apply i j)
@[simp] theorem calG_transpose (k : ℕ) : (calG k)ᵀ = calG k := (isSymm_calG k).eq

/-- Lower-right $d \times d$ real candidate Gram matrix $G^\circ_{k,d}$ (zero for `d > 8`). -/
noncomputable def candGram (k d : ℕ) : Matrix (Fin d) (Fin d) ℝ := (candGramInt k d).map Int.cast
/-- Definitional unfolding of `candGram`. -/
theorem candGram_def (k d : ℕ) : candGram k d = (candGramInt k d).map Int.cast := by rfl
@[simp, grind =]
theorem candGram_apply {k d : ℕ} (hd : d ≤ 8) (i j : Fin d) :
    candGram k d i j = calG k ⟨8 - d + i.1, by omega⟩ ⟨8 - d + j.1, by omega⟩ := by
  simp [candGram_def, candGramInt_apply hd, calG_apply]
/-- Entrywise cast identity `candGram k d i j = (candGramInt k d i j : ℝ)`. -/
theorem candGram_apply_cast (k d : ℕ) (i j : Fin d) :
    candGram k d i j = (candGramInt k d i j : ℝ) := by rfl
/-- `candGram k d` is symmetric. -/
theorem isSymm_candGram (k d : ℕ) : (candGram k d).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, candGram_apply_cast]
  exact congrArg Int.cast ((isSymm_candGramInt k d).apply i j)
@[simp] theorem candGram_transpose (k d : ℕ) : (candGram k d)ᵀ = candGram k d :=
  (isSymm_candGram k d).eq

end CandidateMatrices

section E8Embedding

/-- Explicit $8 \times 8$ rational matrix whose columns $r_0, \dots, r_7$ lie in $E_8$ and
satisfy `e8EmbRatᵀ * e8EmbRat = (1 / 4 : ℚ) • (calGInt 4).map Int.cast`. -/
def e8EmbRat : Matrix (Fin 8) (Fin 8) ℚ := (Matrix.of ![
  ![-1 / 2, 1 / 2, -1 / 2, -1 / 2, 1 / 2, -1 / 2, 1 / 2, 1 / 2],
  ![-1 / 2, 1 / 2, -1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2, 1 / 2],
  ![0, 0, 0, -1, 1, 0, 0, 0], ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2],
  ![0, 0, -1, -1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0, 0, 0]])ᵀ

/-- Definitional unfolding of `e8EmbRat`. -/
theorem e8EmbRat_def : e8EmbRat = (Matrix.of ![
  ![-1 / 2, 1 / 2, -1 / 2, -1 / 2, 1 / 2, -1 / 2, 1 / 2, 1 / 2],
  ![-1 / 2, 1 / 2, -1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2, 1 / 2],
  ![0, 0, 0, -1, 1, 0, 0, 0], ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2],
  ![0, 0, -1, -1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0],
  ![-1, 0, -1, 0, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0, 0, 0]])ᵀ := by rfl

@[simp, grind =]
theorem e8EmbRat_apply (i j : Fin 8) : e8EmbRat i j =
    (![![-1 / 2, 1 / 2, -1 / 2, -1 / 2, 1 / 2, -1 / 2, 1 / 2, 1 / 2],
       ![-1 / 2, 1 / 2, -1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2, 1 / 2],
       ![0, 0, 0, -1, 1, 0, 0, 0], ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2],
       ![0, 0, -1, -1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0],
       ![-1, 0, -1, 0, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0, 0, 0]] :
      Fin 8 → Fin 8 → ℚ) j i := by rfl

private def e8EmbDouble : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
  ![-1, -1, 0, 1, 0, 2, -2, 2], ![1, 1, 0, 1, 0, 2, 0, -2],
  ![-1, -1, 0, 1, -2, 0, -2, 0], ![-1, 1, -2, 1, -2, 0, 0, 0],
  ![1, 1, 2, 1, 0, 0, 0, 0], ![-1, -1, 0, 1, 0, 0, 0, 0],
  ![1, -1, 0, 1, 0, 0, 0, 0], ![1, 1, 0, 1, 0, 0, 0, 0]]

private def e8EmbDoubleInv : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of ![
  ![0, 0, 0, 0, 0, -2, 2, 0], ![0, 0, 0, 0, 0, 0, -2, 2],
  ![0, 0, 0, 0, 2, 0, 0, -2], ![0, 0, 0, 0, 0, 2, 0, 2],
  ![0, 0, 0, -2, -2, 2, -2, 4], ![1, 1, -1, 1, 1, -1, 1, -3],
  ![0, 0, -2, 2, 2, 0, 2, -4], ![1, -1, -1, 1, 1, -1, 1, -1]]

private lemma e8EmbRat_eq_smul_e8EmbDouble :
    e8EmbRat = (1 / 2 : ℚ) • e8EmbDouble.map Int.cast := by
  ext i j; simp only [e8EmbRat_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    e8EmbDouble, Matrix.of_apply]; fin_cases i <;> fin_cases j <;> norm_num

private lemma e8EmbDouble_transpose_mul_self : e8EmbDoubleᵀ * e8EmbDouble = calGInt 4 := by
  have h : (List.finRange 8).all (fun i ↦ (List.finRange 8).all (fun j ↦
      decide ((∑ k : Fin 8, e8EmbDouble k i * e8EmbDouble k j) = calGInt 4 i j))) = true := by
    decide
  ext i j; exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

private lemma e8EmbDoubleInv_mul_e8EmbDouble :
    e8EmbDoubleInv * e8EmbDouble = (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  have h : (List.finRange 8).all (fun i ↦ (List.finRange 8).all (fun j ↦
      decide ((∑ k : Fin 8, e8EmbDoubleInv i k * e8EmbDouble k j) =
        ((4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) i j))) = true := by decide
  ext i j; exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

private lemma e8EmbDouble_col_parity (i j : Fin 8) :
    (e8EmbDouble i j - e8EmbDouble 0 j) % 2 = 0 := by revert i j; decide

private lemma e8EmbDouble_col_sum_mod_four (j : Fin 8) :
    (∑ i : Fin 8, e8EmbDouble i j) % 4 = 0 := by revert j; decide

/-- Gram identity `e8EmbRatᵀ * e8EmbRat = (1 / 4 : ℚ) • (calGInt 4).map Int.cast`. -/
theorem e8EmbRat_transpose_mul_self :
    e8EmbRatᵀ * e8EmbRat = (1 / 4 : ℚ) • (calGInt 4).map Int.cast := by
  rw [e8EmbRat_eq_smul_e8EmbDouble, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, show (1 / 2 : ℚ) * (1 / 2) = 1 / 4 by norm_num]
  congr 1; ext i j
  have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ ↦ (M i j : ℚ))
    e8EmbDouble_transpose_mul_self
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using h

/-- Every nonzero integer vector `v : Fin 8 → ℤ` satisfies `8 ≤ v ⬝ᵥ (calGInt 4 *ᵥ v)`. -/
theorem dotProduct_calGInt_four_ge_eight :
    ∀ v : Fin 8 → ℤ, v ≠ 0 → 8 ≤ v ⬝ᵥ (calGInt 4 *ᵥ v) := by
  intro v hv; let z : Fin 8 → ℤ := e8EmbDouble *ᵥ v
  have hz_ne : z ≠ 0 := fun hz ↦ hv <| by
    have hmul : e8EmbDoubleInv *ᵥ z = 0 := by rw [hz, mulVec_zero]
    dsimp [z] at hmul
    rw [mulVec_mulVec, e8EmbDoubleInv_mul_e8EmbDouble, smul_mulVec, one_mulVec] at hmul
    ext i; have hi : (4 : ℤ) * v i = 0 := congrFun hmul i; change v i = 0; omega
  have hdot : v ⬝ᵥ (calGInt 4 *ᵥ v) = ∑ i : Fin 8, z i * z i := by
    rw [← e8EmbDouble_transpose_mul_self, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  rw [hdot]
  have hpar : ∀ i : Fin 8, (z i - z 0) % 2 = 0 := fun i ↦ by
    have hdiff : z i - z 0 = ∑ j : Fin 8, (e8EmbDouble i j - e8EmbDouble 0 j) * v j := by
      simp only [z, mulVec, dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hz0 : (∑ j : Fin 8, (e8EmbDouble i j - e8EmbDouble 0 j) * v j % 2) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [Int.mul_emod, e8EmbDouble_col_parity i j, zero_mul, Int.zero_emod]
    rw [hdiff, Finset.sum_int_mod, hz0, Int.zero_emod]
  by_cases hodd : z 0 % 2 = 0
  · let u : Fin 8 → ℤ := fun i ↦ z i / 2
    have hu_eq : ∀ i : Fin 8, z i = 2 * u i := fun i ↦ by have := hpar i; dsimp [u]; omega
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 8, u i₀ ≠ 0 := by
      by_contra! hall; apply hz_ne; ext i; change z i = 0; rw [hu_eq i, hall i, mul_zero]
    have hsum4 : (∑ i : Fin 8, z i) % 4 = 0 := by
      have hswap : ∑ i : Fin 8, z i = ∑ j : Fin 8, (∑ i : Fin 8, e8EmbDouble i j) * v j := by
        simp only [z, mulVec, dotProduct, Finset.sum_mul]; exact Finset.sum_comm
      have hz0 : (∑ j : Fin 8, (∑ i : Fin 8, e8EmbDouble i j) * v j % 4) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [Int.mul_emod, e8EmbDouble_col_sum_mod_four j, zero_mul, Int.zero_emod]
      rw [hswap, Finset.sum_int_mod, hz0, Int.zero_emod]
    have hsum_u_even : (∑ i : Fin 8, u i) % 2 = 0 := by
      have h2 : ∑ i : Fin 8, z i = 2 * ∑ i : Fin 8, u i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hu_eq i
      omega
    have hu_sq_ge_two : 2 ≤ ∑ i : Fin 8, u i * u i := by
      by_contra! hlt
      have hi₀_ge : 1 ≤ u i₀ * u i₀ := by
        have := Int.one_le_abs hi₀; rcases abs_choice (u i₀) with h | h <;> nlinarith
      have hrest : ∀ i : Fin 8, i ≠ i₀ → u i = 0 := fun i hi ↦ by
        have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        have := Finset.add_sum_erase (Finset.univ : Finset (Fin 8)) (fun k ↦ u k * u k)
          (Finset.mem_univ i₀)
        have h2 := Finset.single_le_sum (f := fun k : Fin 8 ↦ u k * u k)
          (fun k _ ↦ mul_self_nonneg (u k)) hmem
        nlinarith
      have hsum_eq : ∑ i : Fin 8, u i = u i₀ :=
        Finset.sum_eq_single i₀ (fun i _ hi ↦ hrest i hi) (fun h ↦ absurd (Finset.mem_univ i₀) h)
      rw [hsum_eq] at hsum_u_even
      have hle_single : u i₀ * u i₀ ≤ ∑ i : Fin 8, u i * u i :=
        Finset.single_le_sum (f := fun i : Fin 8 ↦ u i * u i)
          (fun i _ ↦ mul_self_nonneg (u i)) (Finset.mem_univ i₀)
      have hsq1 : (u i₀ - 1) * (u i₀ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hsq1 with h | h <;> omega
    have h4 : ∑ i : Fin 8, z i * z i = 4 * ∑ i : Fin 8, u i * u i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hu_eq i]; ring
    omega
  · have hzi_ne : ∀ i : Fin 8, z i ≠ 0 := fun i hzi ↦ by have := hpar i; omega
    have hge1 : ∀ i : Fin 8, 1 ≤ z i * z i := fun i ↦ by
      have := Int.one_le_abs (hzi_ne i); rcases abs_choice (z i) with h | h <;> nlinarith
    calc (8 : ℤ) = ∑ _ : Fin 8, (1 : ℤ) := by norm_num
      _ ≤ ∑ i : Fin 8, z i * z i := Finset.sum_le_sum fun i _ ↦ hge1 i

private def padUpperLeftM7 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j ↦
  if hi : i.1 < 7 then if hj : j.1 < 7 then upperLeftM7 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0

private lemma calGInt_eq_add_smul (K : ℕ) :
    calGInt K = ((K : ℤ) - 4) • padUpperLeftM7 + calGInt 4 := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, calGInt_apply,
    padUpperLeftM7, upperLeftM7_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma dotProduct_padUpperLeftM7 {R : Type*} [CommRing R] (x : Fin 7 → R) (x7 : R) :
    Fin.snoc (α := fun _ ↦ R) x x7 ⬝ᵥ
        (padUpperLeftM7.map Int.cast *ᵥ Fin.snoc (α := fun _ ↦ R) x x7) =
      x ⬝ᵥ (upperLeftM7.map Int.cast *ᵥ x) := by
  simp only [dotProduct, mulVec]; rw [Fin.sum_univ_castSucc]
  have hrow : ∀ i : Fin 7, (∑ j : Fin 8, padUpperLeftM7.map (Int.cast : ℤ → R) i.castSucc j *
      Fin.snoc (α := fun _ ↦ R) x x7 j) = ∑ j : Fin 7, (upperLeftM7 i j : R) * x j := fun i ↦ by
    rw [Fin.sum_univ_castSucc]; simp [padUpperLeftM7, Fin.snoc_castSucc]
  have hlast : (∑ j : Fin 8, padUpperLeftM7.map (Int.cast : ℤ → R) (Fin.last 7) j *
      Fin.snoc (α := fun _ ↦ R) x x7 j) = 0 := by rw [Fin.sum_univ_castSucc]; simp [padUpperLeftM7]
  simp_rw [Fin.snoc_castSucc, Fin.snoc_last, hrow, hlast, mul_zero, add_zero]; rfl

/-- Quadratic-form splitting of `calGInt K` into the upper-left $7 \times 7$ block `upperLeftM7`
and the $E_8$ form `calGInt 4`. -/
theorem dotProduct_calGInt_split (K : ℕ) (x : Fin 7 → ℤ) (x7 : ℤ) :
    Fin.snoc x x7 ⬝ᵥ (calGInt K *ᵥ Fin.snoc x x7) =
      ((K : ℤ) - 4) * (x ⬝ᵥ (upperLeftM7 *ᵥ x)) +
        Fin.snoc x x7 ⬝ᵥ (calGInt 4 *ᵥ Fin.snoc x x7) := by
  rw [calGInt_eq_add_smul K, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  change ((K : ℤ) - 4) * (Fin.snoc (α := fun _ ↦ ℤ) x x7 ⬝ᵥ
    (padUpperLeftM7.map Int.cast *ᵥ Fin.snoc (α := fun _ ↦ ℤ) x x7)) + _ = _
  rw [dotProduct_padUpperLeftM7 (R := ℤ) x x7]; rfl

/-- Every nonzero integer vector `x : Fin 7 → ℤ` satisfies `2 ≤ x ⬝ᵥ (upperLeftM7 *ᵥ x)`. -/
theorem dotProduct_upperLeftM7_ge_two :
    ∀ x : Fin 7 → ℤ, x ≠ 0 → 2 ≤ x ⬝ᵥ (upperLeftM7 *ᵥ x) := by
  intro x hx; have hsplit := dotProduct_calGInt_split 0 x 0
  have h0 : Fin.snoc (α := fun _ ↦ ℤ) x 0 ⬝ᵥ
      (calGInt 0 *ᵥ Fin.snoc (α := fun _ ↦ ℤ) x 0) = 0 := by
    have hcal0 : ∀ i j : Fin 7, calGInt 0 i.castSucc j.castSucc = 0 := by
      have h : (List.finRange 7).all (fun i ↦ (List.finRange 7).all (fun j ↦
          decide (calGInt 0 i.castSucc j.castSucc = 0))) = true := by decide
      intro i j; exact of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))
    have h7L : Fin.snoc (α := fun _ ↦ ℤ) x 0 (Fin.last 7) = 0 := by simp only [Fin.snoc_last]
    simp only [dotProduct, mulVec]; rw [Fin.sum_univ_castSucc]
    have hrow : ∀ i : Fin 7,
        (∑ j : Fin 8, calGInt 0 i.castSucc j * Fin.snoc (α := fun _ ↦ ℤ) x 0 j) = 0 := fun i ↦ by
      rw [Fin.sum_univ_castSucc, h7L, mul_zero, add_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hcal0 i j, zero_mul]
    simp_rw [hrow, h7L, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [h0, Nat.cast_zero, zero_sub] at hsplit
  have hsnoc : Fin.snoc (α := fun _ ↦ ℤ) x 0 ≠ 0 := fun hs ↦ hx <| by
    ext i; have hi := congrFun hs i.castSucc; simp only [Fin.snoc_castSucc, Pi.zero_apply] at hi
    exact hi
  have h8 := dotProduct_calGInt_four_ge_eight (Fin.snoc (α := fun _ ↦ ℤ) x 0) hsnoc; omega

private def padCandVec {d : ℕ} (hd : d ≤ 8) (w : Fin d → ℤ) : Fin 8 → ℤ :=
  fun j ↦ if h : 8 - d ≤ j.1 then w ⟨j.1 - (8 - d), by omega⟩ else 0

private lemma padCandVec_snoc_split {k d : ℕ} (hd : d ≤ 8) (w : Fin d → ℤ) :
    let x : Fin 7 → ℤ := fun i ↦ padCandVec hd w i.castSucc
    let x7 : ℤ := padCandVec hd w (Fin.last 7)
    w ⬝ᵥ (candGramInt k d *ᵥ w) = ((kappa k : ℤ) ^ 2 - 4) * (x ⬝ᵥ (upperLeftM7 *ᵥ x)) +
        Fin.snoc (α := fun _ ↦ ℤ) x x7 ⬝ᵥ (calGInt 4 *ᵥ Fin.snoc (α := fun _ ↦ ℤ) x x7) ∧
      padCandVec hd w = Fin.snoc (α := fun _ ↦ ℤ) x x7 := by
  have hsum : ∀ M : Fin 8 → ℤ,
      ∑ j : Fin 8, padCandVec hd w j * M j = ∑ i : Fin d, w i * M ⟨8 - d + i.1, by omega⟩ := by
    intro M; let f : Fin d → Fin 8 := fun i ↦ ⟨8 - d + i.1, by omega⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ)) (fun j _ hj ↦ by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
      have hjlt : j.1 < 8 - d := by
        by_contra! hge; exact hj ⟨j.1 - (8 - d), by omega⟩ (Fin.ext (by simp [f]; omega))
      simp [padCandVec, not_le.mpr hjlt]), Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [f, padCandVec, show 8 - d ≤ (f i).1 by simp [f]]
  have heq : w ⬝ᵥ (candGramInt k d *ᵥ w) =
      padCandVec hd w ⬝ᵥ (calGInt (kappa k ^ 2) *ᵥ padCandVec hd w) := by
    simp only [dotProduct, mulVec]; rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·) ?_
    have h1 : ∑ j : Fin d, candGramInt k d i j * w j =
        ∑ j : Fin d, w j * calGInt (kappa k ^ 2) ⟨8 - d + i.1, by omega⟩ ⟨8 - d + j.1, by omega⟩ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [candGramInt_apply hd, mul_comm]
    rw [h1, ← hsum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hsnoc : padCandVec hd w = Fin.snoc (α := fun _ ↦ ℤ)
      (fun i : Fin 7 ↦ padCandVec hd w i.castSucc) (padCandVec hd w (Fin.last 7)) := by
    ext j; induction j using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨?_, hsnoc⟩; rw [heq]; nth_rw 1 2 [hsnoc]
  have hs := dotProduct_calGInt_split (kappa k ^ 2)
    (fun i : Fin 7 ↦ padCandVec hd w i.castSucc) (padCandVec hd w (Fin.last 7))
  push_cast at hs; exact hs

/-- For `1 ≤ k`, `1 ≤ d ≤ 8`, any `w : Fin d → ℤ` whose first `d - 1` coordinates are not all
zero satisfies `2 * (kappa k : ℤ) ^ 2 ≤ w ⬝ᵥ (candGramInt k d *ᵥ w)`. -/
theorem dotProduct_candGramInt_ge {k d : ℕ} (hk : 1 ≤ k) (_hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    {w : Fin d → ℤ} (hw : ∃ i : Fin (d - 1), w ⟨i.1, by omega⟩ ≠ 0) :
    2 * (kappa k : ℤ) ^ 2 ≤ w ⬝ᵥ (candGramInt k d *ᵥ w) := by
  obtain ⟨hsplit, _⟩ := padCandVec_snoc_split (k := k) hd8 w; rw [hsplit]
  let x : Fin 7 → ℤ := fun i ↦ padCandVec hd8 w i.castSucc
  have hx_ne : x ≠ 0 := by
    obtain ⟨i, hi⟩ := hw; intro hx0; have hxi := congrFun hx0 ⟨8 - d + i.1, by omega⟩
    have hge : 8 - d ≤ 8 - d + i.1 := by omega
    have hsub : (⟨8 - d + i.1 - (8 - d), by omega⟩ : Fin d) = ⟨i.1, by omega⟩ := Fin.ext (by simp)
    simp only [x, padCandVec, Fin.val_castSucc, hge, ↓reduceDIte, hsub, Pi.zero_apply] at hxi
    exact hi hxi
  have hv_ne : Fin.snoc (α := fun _ ↦ ℤ) x (padCandVec hd8 w (Fin.last 7)) ≠ 0 := fun h0 ↦
    hx_ne <| by
      ext i; have hi := congrFun h0 i.castSucc
      simp only [Fin.snoc_castSucc, Pi.zero_apply] at hi; exact hi
  have hx2 := dotProduct_upperLeftM7_ge_two x hx_ne
  have hv8 := dotProduct_calGInt_four_ge_eight _ hv_ne
  have hK4 : (4 : ℤ) ≤ (kappa k : ℤ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
  linarith [mul_le_mul_of_nonneg_left hx2 (by omega : 0 ≤ (kappa k : ℤ) ^ 2 - 4)]

/-- Every nonzero integer vector `w : Fin d → ℤ` (`1 ≤ k`, `1 ≤ d ≤ 8`) satisfies
`8 ≤ w ⬝ᵥ (candGramInt k d *ᵥ w)`. -/
theorem dotProduct_candGramInt_ge_eight {k d : ℕ} (hk : 1 ≤ k) (_hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    {w : Fin d → ℤ} (hw : w ≠ 0) : 8 ≤ w ⬝ᵥ (candGramInt k d *ᵥ w) := by
  obtain ⟨hsplit, hsnoc⟩ := padCandVec_snoc_split (k := k) hd8 w; rw [hsplit]
  let x : Fin 7 → ℤ := fun i ↦ padCandVec hd8 w i.castSucc
  have hv_ne : Fin.snoc (α := fun _ ↦ ℤ) x (padCandVec hd8 w (Fin.last 7)) ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin d, w i ≠ 0 := by by_contra! hall; exact hw (funext hall)
    intro h0; have hvi := congrFun h0 ⟨8 - d + i.1, by omega⟩; rw [← hsnoc] at hvi
    have hge : 8 - d ≤ 8 - d + i.1 := by omega
    have hsub : (⟨8 - d + i.1 - (8 - d), by omega⟩ : Fin d) = i := Fin.ext (by simp)
    simp only [padCandVec, hge, ↓reduceDIte, hsub, Pi.zero_apply] at hvi; exact hi hvi
  have hv8 := dotProduct_calGInt_four_ge_eight _ hv_ne
  have hK4 : (0 : ℤ) ≤ (kappa k : ℤ) ^ 2 - 4 := by
    have h4 : (4 : ℤ) ≤ (kappa k : ℤ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
    omega
  have hx_nonneg : 0 ≤ x ⬝ᵥ (upperLeftM7 *ᵥ x) := by
    by_cases hx : x = 0; · simp [hx]
    · linarith [dotProduct_upperLeftM7_ge_two x hx]
  linarith [mul_nonneg hK4 hx_nonneg]

end E8Embedding

section PosDefAndBasis

private lemma calGInt_four_castSucc (i j : Fin 7) :
    calGInt 4 i.castSucc j.castSucc = 4 * upperLeftM7 i j := by
  have h : (List.finRange 7).all (fun i ↦ (List.finRange 7).all (fun j ↦
      decide (calGInt 4 i.castSucc j.castSucc = 4 * upperLeftM7 i j))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

/-- For `1 ≤ k`, the $8 \times 8$ real Gram matrix `calG k` is positive definite. -/
theorem calG_posDef {k : ℕ} (hk : 1 ≤ k) : (calG k).PosDef := by
  let E8R : Matrix (Fin 8) (Fin 8) ℝ := e8EmbDouble.map Int.cast
  let E8RInv : Matrix (Fin 8) (Fin 8) ℝ := e8EmbDoubleInv.map Int.cast
  let E7R : Matrix (Fin 8) (Fin 7) ℝ := (e8EmbDouble.submatrix id Fin.castSucc).map Int.cast
  have hmul_eq : E8Rᵀ * E8R = (calGInt 4).map Int.cast := by
    ext i j; have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ ↦ (M i j : ℝ))
      e8EmbDouble_transpose_mul_self
    simpa [E8R, Matrix.mul_apply, Matrix.transpose_apply] using h
  have hlinv : E8RInv * E8R = (4 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
    ext i j; have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ ↦ (M i j : ℝ))
      e8EmbDoubleInv_mul_e8EmbDouble
    simpa [E8R, E8RInv, Matrix.mul_apply, Matrix.one_apply] using h
  have hinj : Function.Injective E8R.mulVec := fun x y hxy ↦ by
    have h4 : (4 : ℝ) • (x - y) = 0 := by
      calc (4 : ℝ) • (x - y) = ((4 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *ᵥ (x - y) := by
            rw [smul_mulVec, one_mulVec]
        _ = E8RInv *ᵥ (E8R *ᵥ (x - y)) := by rw [← hlinv, mulVec_mulVec]
        _ = 0 := by rw [mulVec_sub, hxy, sub_self, mulVec_zero]
    exact sub_eq_zero.mp (smul_eq_zero.mp h4 |>.resolve_left (by norm_num))
  have hmul7 : E7Rᵀ * E7R = (4 : ℝ) • upperLeftM7.map Int.cast := by
    ext i j; have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ ↦ (M i.castSucc j.castSucc : ℝ))
      e8EmbDouble_transpose_mul_self
    have hc4 : (calGInt 4 i.castSucc j.castSucc : ℝ) = 4 * (upperLeftM7 i j : ℝ) := by
      exact_mod_cast calGInt_four_castSucc i j
    rw [hc4] at h; simpa [E7R, Matrix.mul_apply, Matrix.transpose_apply] using h
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_calG k)) fun v hv ↦ ?_
  rw [star_trivial]
  have hmat : calG k =
      ((kappa k : ℝ) ^ 2 - 4) • padUpperLeftM7.map Int.cast + (calGInt 4).map Int.cast := by
    ext i j; have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ ↦ (M i j : ℝ))
      (calGInt_eq_add_smul (kappa k ^ 2))
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
    push_cast at h; simpa [calG] using h
  rw [hmat, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hE8_pos : 0 < v ⬝ᵥ ((calGInt 4).map Int.cast *ᵥ v) := by
    rw [← hmul_eq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hne : E8R *ᵥ v ≠ 0 := fun h0 ↦ hv (hinj (h0.trans (mulVec_zero E8R).symm))
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 8, (E8R *ᵥ v) i ≠ 0 := by by_contra! hall; exact hne (funext hall)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀) (by
      simpa [dotProduct, sq] using Finset.single_le_sum (f := fun i : Fin 8 ↦ (E8R *ᵥ v) i ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hM7_nonneg : 0 ≤ v ⬝ᵥ (padUpperLeftM7.map Int.cast *ᵥ v) := by
    let x : Fin 7 → ℝ := fun i ↦ v i.castSucc
    have hv_snoc : v = Fin.snoc (α := fun _ ↦ ℝ) x (v (Fin.last 7)) := by
      ext j; induction j using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, x]
    have hpad_eq : 4 * (v ⬝ᵥ (padUpperLeftM7.map Int.cast *ᵥ v)) = (E7R *ᵥ x) ⬝ᵥ (E7R *ᵥ x) := by
      calc 4 * (v ⬝ᵥ (padUpperLeftM7.map Int.cast *ᵥ v))
          = 4 * (x ⬝ᵥ (upperLeftM7.map Int.cast *ᵥ x)) := by
            nth_rw 1 2 [hv_snoc]; rw [dotProduct_padUpperLeftM7 x (v (Fin.last 7))]
        _ = x ⬝ᵥ (((4 : ℝ) • upperLeftM7.map Int.cast) *ᵥ x) := by
            rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        _ = (E7R *ᵥ x) ⬝ᵥ (E7R *ᵥ x) := by
            rw [← hmul7, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hdot_nonneg : 0 ≤ (E7R *ᵥ x) ⬝ᵥ (E7R *ᵥ x) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    linarith
  have hK4 : (0 : ℝ) ≤ (kappa k : ℝ) ^ 2 - 4 := by
    have h4 : (4 : ℝ) ≤ (kappa k : ℝ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
    linarith
  exact add_pos_of_nonneg_of_pos (mul_nonneg hK4 hM7_nonneg) hE8_pos

/-- For `1 ≤ k` and `1 ≤ d ≤ 8`, the candidate Gram matrix `candGram k d` is positive definite. -/
theorem candGram_posDef {k d : ℕ} (hk : 1 ≤ k) (_hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    (candGram k d).PosDef := by
  have heq : candGram k d = (calG k).submatrix (fun i : Fin d ↦ ⟨8 - d + i.1, by omega⟩)
      (fun j : Fin d ↦ ⟨8 - d + j.1, by omega⟩) := by
    ext i j; rw [candGram_apply hd8, Matrix.submatrix_apply]
  have hinj : Function.Injective (fun i : Fin d ↦ (⟨8 - d + i.1, by omega⟩ : Fin 8)) :=
    fun _ _ hij ↦ Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
  rw [heq]; exact (calG_posDef hk).submatrix hinj

/-- Canonical Cholesky lattice basis $B^\circ_{k,d}$ recovered as
`((candGram_posDef ...).posSemidef.choleskyLower)⁻¹ᵀ` for `1 ≤ k`, `1 ≤ d ≤ 8`. -/
noncomputable def candBasis (k d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  if h : 1 ≤ k ∧ 1 ≤ d ∧ d ≤ 8 then
    (candGram_posDef h.1 h.2.1 h.2.2).posSemidef.choleskyLower⁻¹ᵀ else 1

/-- Definitional unfolding of `candBasis`. -/
theorem candBasis_def (k d : ℕ) : candBasis k d = if h : 1 ≤ k ∧ 1 ≤ d ∧ d ≤ 8 then
    (candGram_posDef h.1 h.2.1 h.2.2).posSemidef.choleskyLower⁻¹ᵀ else 1 := by rfl

/-- Explicit Cholesky formula for `candBasis k d` on `1 ≤ k`, `1 ≤ d ≤ 8`. -/
theorem candBasis_eq {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    candBasis k d = (candGram_posDef hk hd1 hd8).posSemidef.choleskyLower⁻¹ᵀ := by
  simp [candBasis_def, hk, hd1, hd8]

private lemma choleskyLower_det_ne_zero {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    (candGram_posDef hk hd1 hd8).posSemidef.choleskyLower.det ≠ 0 := by
  set hG := candGram_posDef hk hd1 hd8; set L := hG.posSemidef.choleskyLower
  have hdet_pos : 0 < (candGram k d).det := hG.det_pos
  have hLsq : L.det ^ 2 = (candGram k d).det := by
    rw [sq]; nth_rw 1 [← Matrix.det_transpose L]
    rw [← Matrix.det_mul, Matrix.PosSemidef.transpose_choleskyLower_mul_self]
  intro h0; rw [h0, zero_pow two_ne_zero] at hLsq; linarith

/-- For `1 ≤ k` and `1 ≤ d ≤ 8`, `candBasis k d` is invertible (`det ≠ 0`). -/
theorem candBasis_det_ne_zero {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    (candBasis k d).det ≠ 0 := by
  rw [candBasis_eq hk hd1 hd8, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero (choleskyLower_det_ne_zero hk hd1 hd8)

/-- Dual Gram reconstruction identity `(candBasis k d)⁻¹ * (candBasis k d)⁻¹ᵀ = candGram k d`. -/
theorem candBasis_inv_mul_inv_transpose {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    (candBasis k d)⁻¹ * (candBasis k d)⁻¹ᵀ = candGram k d := by
  rw [candBasis_eq hk hd1 hd8]
  set hG := candGram_posDef hk hd1 hd8; set L := hG.posSemidef.choleskyLower
  have hLt_unit : IsUnit Lᵀ.det := isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_transpose]; exact choleskyLower_det_ne_zero hk hd1 hd8)
  have hinv : (L⁻¹ᵀ)⁻¹ = Lᵀ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _ hLt_unit]
  rw [hinv, Matrix.transpose_transpose]; exact hG.posSemidef.transpose_choleskyLower_mul_self

/-- Squared Euclidean norm identity for dual lattice vectors `‖B⁻¹ᵀ w‖² = wᵀ G w`. -/
theorem norm_sq_toLp_candBasis_inv_transpose_mulVec {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d)
    (hd8 : d ≤ 8) (w : Fin d → ℤ) :
    ‖WithLp.toLp 2 ((candBasis k d)⁻¹ᵀ *ᵥ fun i ↦ (w i : ℝ))‖ ^ 2 =
      ((w ⬝ᵥ (candGramInt k d *ᵥ w) : ℤ) : ℝ) := by
  set x : Fin d → ℝ := fun i ↦ (w i : ℝ)
  have hnorm : ‖WithLp.toLp 2 ((candBasis k d)⁻¹ᵀ *ᵥ x)‖ ^ 2 =
      ((candBasis k d)⁻¹ᵀ *ᵥ x) ⬝ᵥ ((candBasis k d)⁻¹ᵀ *ᵥ x) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hmv : (candBasis k d)⁻¹ *ᵥ ((candBasis k d)⁻¹ᵀ *ᵥ x) =
      ((candBasis k d)⁻¹ * (candBasis k d)⁻¹ᵀ) *ᵥ x := (Matrix.mulVec_mulVec x _ _)
  rw [hnorm, dotProduct_mulVec, vecMul_transpose, hmv,
    candBasis_inv_mul_inv_transpose hk hd1 hd8, dotProduct_comm]
  simp only [x, dotProduct, mulVec, candGram_apply_cast, Int.cast_sum, Int.cast_mul]

end PosDefAndBasis

section DeterminantsAndConstants

private def revIdx7 (i : Fin 7) : Fin 7 := ⟨6 - i.1, by omega⟩

private def m7LInt : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of ![
  ![12, 0, 0, 0, 0, 0, 0], ![-6, 12, 0, 0, 0, 0, 0], ![6, 4, 12, 0, 0, 0, 0],
  ![-6, 4, -6, 12, 0, 0, 0], ![0, 0, 9, 6, 12, 0, 0], ![6, 4, -6, 0, 6, 12, 0],
  ![6, 4, 3, 6, 6, 4, 12]]

private def m7DInt : Fin 7 → ℤ := ![24, 18, 16, 12, 12, 9, 8]
private def m7VRevInt : Fin 7 → ℤ := ![1, 0, 0, 0, 0, 1, 1]
private def m7YInt : Fin 7 → ℤ := ![12, 6, -8, 0, 6, -3, 4]

private lemma m7LInt_lt_zero (i j : Fin 7) (hij : i < j) : m7LInt i j = 0 := by
  have h : (List.finRange 7).all (fun i ↦ (List.finRange 7).all (fun j ↦
      if i < j then decide (m7LInt i j = 0) else true)) = true := by decide
  simpa [hij] using List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j
    (List.mem_finRange j)

private lemma m7LInt_diag (i : Fin 7) : m7LInt i i = 12 := by revert i; decide
private lemma m7DInt_pos (i : Fin 7) : 0 < m7DInt i := by revert i; decide

private lemma m7Int_ldlt (i j : Fin 7) :
    ∑ k : Fin 7, m7LInt i k * m7DInt k * m7LInt j k =
      1728 * upperLeftM7 (revIdx7 i) (revIdx7 j) := by
  have h : (List.finRange 7).all (fun i ↦ (List.finRange 7).all (fun j ↦
      decide ((∑ k : Fin 7, m7LInt i k * m7DInt k * m7LInt j k) =
        1728 * upperLeftM7 (revIdx7 i) (revIdx7 j)))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

private lemma m7Int_mulVec (i : Fin 7) :
    ∑ k : Fin 7, m7LInt i k * m7YInt k = 144 * m7VRevInt i := by revert i; decide

private def candDetPrefRat : Fin 8 → ℚ := ![8, 16, 24, 32, 32, 32, 24, 16]
private def candShiftRat : Fin 8 → ℚ := ![0, 1, 4 / 3, 2, 2, 5 / 2, 8 / 3, 3]

private lemma candDetPref_eq_prod {m : ℕ} (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    8 * ∏ i : Fin m, (m7DInt ⟨i.1, by omega⟩ : ℚ) / 12 = candDetPrefRat ⟨m, by omega⟩ := by
  have hc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Fin.prod_univ_succ, m7DInt, candDetPrefRat] <;> norm_num

private lemma candShift_eq_sum {m : ℕ} (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    2 * ∑ i : Fin m, ((m7YInt ⟨i.1, by omega⟩ : ℚ) / 12) ^ 2 /
        ((m7DInt ⟨i.1, by omega⟩ : ℚ) / 12) = candShiftRat ⟨m, by omega⟩ := by
  have hc : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Fin.sum_univ_succ, m7YInt, m7DInt, candShiftRat] <;> norm_num

private lemma sub_sum_fin7_eq {m : ℕ} (hm : m ≤ 7) (f : Fin 7 → ℝ) (i : Fin m)
    (hzero : ∀ k : Fin 7, i.1 < k.1 → f k = 0) :
    ∑ k : Fin 7, f k = ∑ k : Fin m, f ⟨k.1, by omega⟩ := by
  let emb : Fin m → Fin 7 := fun k ↦ ⟨k.1, by omega⟩
  have hinj : Function.Injective emb := fun _ _ h ↦
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image emb Finset.univ)) (fun k _ hk ↦ by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
    exact hzero k (by by_contra! hle; exact hk ⟨k.1, by omega⟩ (Fin.ext (by simp [emb])))),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]

private lemma m7_Am_quad {m : ℕ} (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    let emb : Fin m → Fin 7 := fun i ↦ ⟨i.1, by omega⟩
    let Am : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j ↦ (upperLeftM7 (revIdx7 (emb i)) (revIdx7 (emb j)) : ℝ)
    let Dm : Fin m → ℝ := fun i ↦ (m7DInt (emb i) : ℝ) / 12
    let vm : Fin m → ℝ := fun i ↦ (m7VRevInt (emb i) : ℝ)
    let ym : Fin m → ℝ := fun i ↦ (m7YInt (emb i) : ℝ) / 12
    0 < Am.det ∧ Am.det = ∏ i : Fin m, Dm i ∧
      vm ⬝ᵥ (Am⁻¹ *ᵥ vm) = ∑ i : Fin m, ym i ^ 2 / Dm i := by
  intro emb Am Dm vm ym
  let Lm : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ (m7LInt (emb i) (emb j) : ℝ) / 12
  have hAm_fac : Am = Lm * Matrix.diagonal Dm * Lmᵀ := by
    ext i j; have h7 := congrArg (Int.cast : ℤ → ℝ) (m7Int_ldlt (emb i) (emb j))
    let g : Fin 7 → ℝ := fun x ↦
      ((m7LInt (emb i) x : ℝ) / 12) * ((m7DInt x : ℝ) / 12) * ((m7LInt (emb j) x : ℝ) / 12)
    have hsplit : ∑ x : Fin 7, g x = ∑ x : Fin m, Lm i x * Dm x * Lm j x :=
      sub_sum_fin7_eq hm7 g i fun x hx ↦ by have := m7LInt_lt_zero (emb i) x hx; simp [g, this]
    have hdiv : ∑ x : Fin 7, g x = Am i j := by
      have : (1728 : ℝ) * Am i j = 1728 * ∑ x : Fin 7, g x := by
        push_cast at h7 ⊢
        calc (1728 : ℝ) * Am i j =
              ∑ x : Fin 7, (m7LInt (emb i) x : ℝ) * (m7DInt x : ℝ) * (m7LInt (emb j) x : ℝ) :=
              h7.symm
          _ = 1728 * ∑ x : Fin 7, g x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by dsimp [g]; ring
      linarith
    rw [← hdiv, hsplit]; simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hL_tri : Lm.IsLowerTriangular := fun i j hij ↦ by
    have := m7LInt_lt_zero (emb i) (emb j) hij; simp [Lm, this]
  have hL_det : Lm.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Lm hL_tri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [Lm, m7LInt_diag (emb i)]
  have hAm_det : Am.det = ∏ i : Fin m, Dm i := by
    rw [hAm_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det,
      Matrix.det_diagonal, one_mul, mul_one]
  have hDm_pos : ∀ i : Fin m, 0 < Dm i := fun i ↦ by
    have : (0 : ℝ) < (m7DInt (emb i) : ℝ) := by exact_mod_cast m7DInt_pos (emb i)
    dsimp [Dm]; linarith
  have hAm_pos : 0 < Am.det := by rw [hAm_det]; exact Finset.prod_pos fun i _ ↦ hDm_pos i
  have hLm_ym : Lm *ᵥ ym = vm := by
    ext i; have h7 := congrArg (Int.cast : ℤ → ℝ) (m7Int_mulVec (emb i))
    let g : Fin 7 → ℝ := fun x ↦ ((m7LInt (emb i) x : ℝ) / 12) * ((m7YInt x : ℝ) / 12)
    have hsplit : ∑ x : Fin 7, g x = ∑ x : Fin m, Lm i x * ym x :=
      sub_sum_fin7_eq hm7 g i fun x hx ↦ by have := m7LInt_lt_zero (emb i) x hx; simp [g, this]
    have hdiv : ∑ x : Fin 7, g x = vm i := by
      have : (144 : ℝ) * vm i = 144 * ∑ x : Fin 7, g x := by
        push_cast at h7 ⊢
        calc (144 : ℝ) * vm i = ∑ x : Fin 7, (m7LInt (emb i) x : ℝ) * (m7YInt x : ℝ) := h7.symm
          _ = 144 * ∑ x : Fin 7, g x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by dsimp [g]; ring
      linarith
    simpa [mulVec, dotProduct] using hsplit.symm.trans hdiv
  have hLt_unit : IsUnit Lmᵀ.det := by rw [Matrix.det_transpose, hL_det]; exact isUnit_one
  let z : Fin m → ℝ := Lmᵀ⁻¹ *ᵥ (fun i ↦ (Dm i)⁻¹ * ym i)
  have hLt_z : Lmᵀ *ᵥ z = fun i ↦ (Dm i)⁻¹ * ym i := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hLt_unit, one_mulVec]
  have hAm_z : Am *ᵥ z = vm := by
    have hD_z : Matrix.diagonal Dm *ᵥ (Lmᵀ *ᵥ z) = ym := by
      ext i; rw [hLt_z, mulVec_diagonal, ← mul_assoc, mul_inv_cancel₀ (hDm_pos i).ne', one_mul]
    rw [hAm_fac, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hD_z, hLm_ym]
  refine ⟨hAm_pos, hAm_det, ?_⟩
  have hinv : Am⁻¹ *ᵥ vm = z := by
    rw [← hAm_z, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAm_pos.ne'),
      one_mulVec]
  rw [hinv, ← hLm_ym, dotProduct_comm (Lm *ᵥ ym) z, dotProduct_mulVec, ← mulVec_transpose,
    hLt_z, dotProduct_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma det_candGram_uniform {k d : ℕ} (hk : 1 ≤ k) (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    (candGram k d).det =
      (candDetPrefRat ⟨d - 1, by omega⟩ : ℝ) * (kappa k : ℝ) ^ (2 * (d - 2)) *
        ((kappa k : ℝ) ^ 2 - (candShiftRat ⟨d - 1, by omega⟩ : ℝ)) := by
  set m := d - 1; have hm_eq : m = d - 1 := by rfl
  have hm1 : 1 ≤ m := by omega
  have hm7 : m ≤ 7 := by omega
  let emb : Fin m → Fin 7 := fun i ↦ ⟨i.1, by omega⟩
  let Am : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ (upperLeftM7 (revIdx7 (emb i)) (revIdx7 (emb j)) : ℝ)
  let vm : Fin m → ℝ := fun i ↦ (m7VRevInt (emb i) : ℝ)
  obtain ⟨hAm_pos, hAm_det, hvm_quad⟩ := m7_Am_quad hm1 hm7
  have hAm_unit : IsUnit Am.det := isUnit_iff_ne_zero.mpr hAm_pos.ne'
  let σ : Fin m ⊕ Unit ≃ Fin d :=
    { toFun := Sum.elim (fun i ↦ ⟨m - 1 - i.1, by omega⟩) (fun _ ↦ ⟨m, by omega⟩)
      invFun := fun j ↦ if h : j.1 < m then Sum.inl ⟨m - 1 - j.1, by omega⟩ else Sum.inr ()
      left_inv := fun x ↦ by
        rcases x with i | ⟨⟩
        · simp only [Sum.elim_inl, show m - 1 - i.1 < m by omega, ↓reduceDIte]
          congr 1; ext; simp; omega
        · simp
      right_inv := fun j ↦ by
        by_cases hj : j.1 < m
        · simp only [hj, ↓reduceDIte, Sum.elim_inl]; ext; simp; omega
        · simp only [hj, ↓reduceDIte, Sum.elim_inr]; ext; simp; omega }
  let K : ℝ := (kappa k : ℝ) ^ 2
  have hK_pos : 0 < K := by have := kappa_ge_two_of_pos hk; dsimp [K]; positivity
  have hsub_eq : (candGram k d).submatrix σ σ = Matrix.blockBorder (K • Am) ((-4 : ℝ) • vm) 8 := by
    have hlastR : ∀ r : Fin 7, calGInt 1 r.castSucc (Fin.last 7) = -4 * m7VRevInt (revIdx7 r) :=
      fun r ↦ by revert r; decide
    have hlastC : ∀ c : Fin 7, calGInt 1 (Fin.last 7) c.castSucc = -4 * m7VRevInt (revIdx7 c) :=
      fun c ↦ by revert c; decide
    have hM7 : ∀ a b : Fin 7,
        calGInt (kappa k ^ 2) a.castSucc b.castSucc = (kappa k : ℤ) ^ 2 * upperLeftM7 a b := by
      intro a b; have hsp := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ ↦ M a.castSucc b.castSucc)
        (calGInt_eq_add_smul (kappa k ^ 2))
      have h4 := calGInt_four_castSucc a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, padUpperLeftM7, Matrix.of_apply,
        Fin.val_castSucc, a.isLt, b.isLt, ↓reduceDIte, Fin.eta] at hsp
      rw [hsp, h4]; push_cast; ring
    have hcR : ∀ a : Fin 7, calGInt (kappa k ^ 2) a.castSucc (Fin.last 7) =
        calGInt 1 a.castSucc (Fin.last 7) := fun a ↦ by
      have hk1 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ ↦ M a.castSucc (Fin.last 7))
        (calGInt_eq_add_smul (kappa k ^ 2))
      have h1 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ ↦ M a.castSucc (Fin.last 7))
        (calGInt_eq_add_smul 1)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, padUpperLeftM7, Matrix.of_apply,
        Fin.val_castSucc, a.isLt, Fin.val_last, lt_irrefl, ↓reduceDIte, mul_zero,
        zero_add] at hk1 h1
      rw [hk1, h1]
    have hcC : ∀ b : Fin 7, calGInt (kappa k ^ 2) (Fin.last 7) b.castSucc =
        calGInt 1 (Fin.last 7) b.castSucc := fun b ↦ by
      have hk1 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ ↦ M (Fin.last 7) b.castSucc)
        (calGInt_eq_add_smul (kappa k ^ 2))
      have h1 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ ↦ M (Fin.last 7) b.castSucc)
        (calGInt_eq_add_smul 1)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, padUpperLeftM7, Matrix.of_apply,
        Fin.val_last, lt_irrefl, ↓reduceDIte, mul_zero, zero_add] at hk1 h1
      rw [hk1, h1]
    ext (i | ⟨⟩) (j | ⟨⟩)
    · have hi : (⟨8 - d + (σ (Sum.inl i)).1, by omega⟩ : Fin 8) = (revIdx7 (emb i)).castSucc :=
        Fin.ext (by simp [σ, revIdx7, emb, hm_eq]; omega)
      have hj : (⟨8 - d + (σ (Sum.inl j)).1, by omega⟩ : Fin 8) = (revIdx7 (emb j)).castSucc :=
        Fin.ext (by simp [σ, revIdx7, emb, hm_eq]; omega)
      simp only [Matrix.submatrix_apply, candGram_apply hd8, Matrix.blockBorder_apply_inl_inl,
        Matrix.smul_apply, smul_eq_mul, Am, Matrix.of_apply, calG_apply, hi, hj, hM7]
      push_cast [K]; rfl
    · have hi : (⟨8 - d + (σ (Sum.inl i)).1, by omega⟩ : Fin 8) = (revIdx7 (emb i)).castSucc :=
        Fin.ext (by simp [σ, revIdx7, emb, hm_eq]; omega)
      have h7 : (⟨8 - d + (σ (Sum.inr ())).1, by omega⟩ : Fin 8) = Fin.last 7 :=
        Fin.ext (by simp [σ, hm_eq]; omega)
      have hrev : revIdx7 (revIdx7 (emb i)) = emb i := Fin.ext (by simp [revIdx7]; omega)
      simp only [Matrix.submatrix_apply, candGram_apply hd8, Matrix.blockBorder_apply_inl_inr,
        Pi.smul_apply, vm, calG_apply, hi, h7, hcR, hlastR, hrev, smul_eq_mul]
      push_cast; rfl
    · have hj : (⟨8 - d + (σ (Sum.inl j)).1, by omega⟩ : Fin 8) = (revIdx7 (emb j)).castSucc :=
        Fin.ext (by simp [σ, revIdx7, emb, hm_eq]; omega)
      have h7 : (⟨8 - d + (σ (Sum.inr ())).1, by omega⟩ : Fin 8) = Fin.last 7 :=
        Fin.ext (by simp [σ, hm_eq]; omega)
      have hrev : revIdx7 (revIdx7 (emb j)) = emb j := Fin.ext (by simp [revIdx7]; omega)
      simp only [Matrix.submatrix_apply, candGram_apply hd8, Matrix.blockBorder_apply_inr_inl,
        Pi.smul_apply, vm, calG_apply, hj, h7, hcC, hlastC, hrev, smul_eq_mul]
      push_cast; rfl
    · have h7 : (⟨8 - d + (σ (Sum.inr ())).1, by omega⟩ : Fin 8) = Fin.last 7 :=
        Fin.ext (by simp [σ, hm_eq]; omega)
      simp only [Matrix.submatrix_apply, candGram_apply hd8, Matrix.blockBorder_apply_inr_inr,
        calG_apply, h7]; norm_num [calGInt]
  have hKAm_det : (K • Am).det = K ^ m * Am.det := by rw [Matrix.det_smul, Fintype.card_fin]
  have hKAm_unit : IsUnit (K • Am).det := isUnit_iff_ne_zero.mpr (by
    rw [hKAm_det]; exact mul_ne_zero (pow_ne_zero m hK_pos.ne') hAm_pos.ne')
  have hKAm_inv : (K • Am)⁻¹ *ᵥ ((-4 : ℝ) • vm) = (-4 / K) • (Am⁻¹ *ᵥ vm) := by
    have hmul : (K • Am) *ᵥ ((-4 / K) • (Am⁻¹ *ᵥ vm)) = (-4 : ℝ) • vm := by
      rw [smul_mulVec, mulVec_smul, mulVec_mulVec, Matrix.mul_nonsing_inv _ hAm_unit,
        one_mulVec, smul_smul, mul_div_cancel₀ (-4 : ℝ) hK_pos.ne']
    rw [← hmul, mulVec_mulVec, Matrix.nonsing_inv_mul _ hKAm_unit, one_mulVec]
  have hpref : (∏ i : Fin m, (m7DInt ⟨i.1, by omega⟩ : ℝ) / 12) =
      (candDetPrefRat ⟨m, by omega⟩ : ℝ) / 8 := by
    have hq := congrArg (Rat.cast : ℚ → ℝ) (candDetPref_eq_prod hm1 hm7); push_cast at hq; linarith
  have hshift : (∑ i : Fin m, ((m7YInt ⟨i.1, by omega⟩ : ℝ) / 12) ^ 2 /
      ((m7DInt ⟨i.1, by omega⟩ : ℝ) / 12)) = (candShiftRat ⟨m, by omega⟩ : ℝ) / 2 := by
    have hq := congrArg (Rat.cast : ℚ → ℝ) (candShift_eq_sum hm1 hm7); push_cast at hq; linarith
  rw [← Matrix.det_submatrix_equiv_self σ (candGram k d), hsub_eq,
    Matrix.det_blockBorder hKAm_unit, Matrix.schurComplementScalar_def, hKAm_det, hKAm_inv,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hvm_quad, hAm_det, hpref, hshift]
  have hpow : K ^ m = K ^ (d - 2) * K := by rw [show m = (d - 2) + 1 by omega, pow_succ]
  have hkap_ne : (kappa k : ℝ) ≠ 0 := by exact_mod_cast (kappa_pos_of_pos hk).ne'
  rw [hpow]; dsimp [K]; rw [pow_mul]; simp only [hm_eq]; field_simp [hkap_ne]; ring

/-- Determinant of `candGram k 1`: $\det G^\circ_{k,1} = 8$. -/
theorem det_candGram_one (k : ℕ) : (candGram k 1).det = 8 := by
  rw [Matrix.det_fin_one]; norm_num [candGram_apply, calG, calGInt]
/-- Determinant of `candGram k 2`: $\det G^\circ_{k,2} = 16(\kappa(k)^2 - 1)$. -/
theorem det_candGram_two {k : ℕ} (hk : 1 ≤ k) :
    (candGram k 2).det = 16 * ((kappa k : ℝ) ^ 2 - 1) := by
  rw [det_candGram_uniform hk (by decide) (by decide)]; norm_num [candDetPrefRat, candShiftRat]
/-- Determinant of `candGram k 3`: $\det G^\circ_{k,3} = 8\kappa(k)^2(3\kappa(k)^2 - 4)$. -/
theorem det_candGram_three {k : ℕ} (hk : 1 ≤ k) :
    (candGram k 3).det = 8 * (kappa k : ℝ) ^ 2 * (3 * (kappa k : ℝ) ^ 2 - 4) := by
  rw [det_candGram_uniform hk (by decide) (by decide)]
  norm_num [candDetPrefRat, candShiftRat]; ring
/-- Determinant of `candGram k 4`: $\det G^\circ_{k,4} = 32\kappa(k)^4(\kappa(k)^2 - 2)$. -/
theorem det_candGram_four {k : ℕ} (hk : 1 ≤ k) :
    (candGram k 4).det = 32 * (kappa k : ℝ) ^ 4 * ((kappa k : ℝ) ^ 2 - 2) := by
  rw [det_candGram_uniform hk (by decide) (by decide)]; norm_num [candDetPrefRat, candShiftRat]
/-- Determinant of `candGram k 5`: $\det G^\circ_{k,5} = 32\kappa(k)^6(\kappa(k)^2 - 2)$. -/
theorem det_candGram_five {k : ℕ} (hk : 1 ≤ k) :
    (candGram k 5).det = 32 * (kappa k : ℝ) ^ 6 * ((kappa k : ℝ) ^ 2 - 2) := by
  rw [det_candGram_uniform hk (by decide) (by decide)]; norm_num [candDetPrefRat, candShiftRat]
/-- Determinant of `candGram k 6`: $\det G^\circ_{k,6} = 16\kappa(k)^8(2\kappa(k)^2 - 5)$. -/
theorem det_candGram_six {k : ℕ} (hk : 1 ≤ k) :
    (candGram k 6).det = 16 * (kappa k : ℝ) ^ 8 * (2 * (kappa k : ℝ) ^ 2 - 5) := by
  rw [det_candGram_uniform hk (by decide) (by decide)]
  norm_num [candDetPrefRat, candShiftRat]; ring
/-- Determinant of `candGram k 7`: $\det G^\circ_{k,7} = 8\kappa(k)^{10}(3\kappa(k)^2 - 8)$. -/
theorem det_candGram_seven {k : ℕ} (hk : 1 ≤ k) :
    (candGram k 7).det = 8 * (kappa k : ℝ) ^ 10 * (3 * (kappa k : ℝ) ^ 2 - 8) := by
  rw [det_candGram_uniform hk (by decide) (by decide)]
  norm_num [candDetPrefRat, candShiftRat]; ring
/-- Determinant of `candGram k 8`: $\det G^\circ_{k,8} = 16\kappa(k)^{12}(\kappa(k)^2 - 3)$. -/
theorem det_candGram_eight {k : ℕ} (hk : 1 ≤ k) :
    (candGram k 8).det = 16 * (kappa k : ℝ) ^ 12 * ((kappa k : ℝ) ^ 2 - 3) := by
  rw [det_candGram_uniform hk (by decide) (by decide)]; norm_num [candDetPrefRat, candShiftRat]
/-- Positivity of `(candGram k d).det` for `1 ≤ k`, `1 ≤ d ≤ 8`. -/
theorem det_candGram_pos {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    0 < (candGram k d).det := (candGram_posDef hk hd1 hd8).det_pos

/-- Shift constants from Table `t:EigTable`: `0, 1, 4/3, 2, 2, 5/2, 8/3, 3` for `d = 1..8`. -/
noncomputable def candShiftConst : ℕ → ℝ
  | 1 => 0 | 2 => 1 | 3 => 4 / 3 | 4 => 2 | 5 => 2 | 6 => 5 / 2 | 7 => 8 / 3 | 8 => 3 | _ => 0
/-- Definitional unfolding of `candShiftConst`. -/
theorem candShiftConst_def (d : ℕ) : candShiftConst d = match d with
    | 1 => 0 | 2 => 1 | 3 => 4 / 3 | 4 => 2 | 5 => 2 | 6 => 5 / 2 | 7 => 8 / 3 | 8 => 3
    | _ => 0 := by cases d <;> rfl
@[simp] theorem candShiftConst_one : candShiftConst 1 = 0 := by rfl
@[simp] theorem candShiftConst_two : candShiftConst 2 = 1 := by rfl
@[simp] theorem candShiftConst_three : candShiftConst 3 = 4 / 3 := by rfl
@[simp] theorem candShiftConst_four : candShiftConst 4 = 2 := by rfl
@[simp] theorem candShiftConst_five : candShiftConst 5 = 2 := by rfl
@[simp] theorem candShiftConst_six : candShiftConst 6 = 5 / 2 := by rfl
@[simp] theorem candShiftConst_seven : candShiftConst 7 = 8 / 3 := by rfl
@[simp] theorem candShiftConst_eight : candShiftConst 8 = 3 := by rfl

/-- Scale constants $h_d$ from Table `t:EigTable` (with Erratum #1 repaired: $h_6 = 2^{13/6}$). -/
noncomputable def candScaleConst : ℕ → ℝ
  | 1 => 1 | 2 => 2 | 3 => 4 * (3 : ℝ) ^ (-(1 : ℝ) / 3) | 4 => (2 : ℝ) ^ ((7 : ℝ) / 4)
  | 5 => 4 | 6 => (2 : ℝ) ^ ((13 : ℝ) / 6) | 7 => 4 * ((16 : ℝ) / 3) ^ ((1 : ℝ) / 7)
  | 8 => (2 : ℝ) ^ ((5 : ℝ) / 2) | _ => 0
/-- Definitional unfolding of `candScaleConst`. -/
theorem candScaleConst_def (d : ℕ) : candScaleConst d = match d with
    | 1 => 1 | 2 => 2 | 3 => 4 * (3 : ℝ) ^ (-(1 : ℝ) / 3) | 4 => (2 : ℝ) ^ ((7 : ℝ) / 4)
    | 5 => 4 | 6 => (2 : ℝ) ^ ((13 : ℝ) / 6) | 7 => 4 * ((16 : ℝ) / 3) ^ ((1 : ℝ) / 7)
    | 8 => (2 : ℝ) ^ ((5 : ℝ) / 2) | _ => 0 := by cases d <;> rfl
@[simp] theorem candScaleConst_one : candScaleConst 1 = 1 := by rfl
@[simp] theorem candScaleConst_two : candScaleConst 2 = 2 := by rfl
@[simp] theorem candScaleConst_three : candScaleConst 3 = 4 * (3 : ℝ) ^ (-(1 : ℝ) / 3) := by rfl
@[simp] theorem candScaleConst_four : candScaleConst 4 = (2 : ℝ) ^ ((7 : ℝ) / 4) := by rfl
@[simp] theorem candScaleConst_five : candScaleConst 5 = 4 := by rfl
@[simp] theorem candScaleConst_six : candScaleConst 6 = (2 : ℝ) ^ ((13 : ℝ) / 6) := by rfl
@[simp] theorem candScaleConst_seven :
    candScaleConst 7 = 4 * ((16 : ℝ) / 3) ^ ((1 : ℝ) / 7) := by rfl
@[simp] theorem candScaleConst_eight : candScaleConst 8 = (2 : ℝ) ^ ((5 : ℝ) / 2) := by rfl

private lemma candScaleConst_pos {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : 0 < candScaleConst d := by
  have hc : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [candScaleConst_one]; positivity
  · rw [candScaleConst_two]; positivity
  · rw [candScaleConst_three]; positivity
  · rw [candScaleConst_four]; positivity
  · rw [candScaleConst_five]; positivity
  · rw [candScaleConst_six]; positivity
  · rw [candScaleConst_seven]; positivity
  · rw [candScaleConst_eight]; positivity

private lemma candScaleConst_eq_pref {d : ℕ} (hd2 : 2 ≤ d) (hd8 : d ≤ 8) :
    candScaleConst d = 8 * (candDetPrefRat ⟨d - 1, by omega⟩ : ℝ) ^ (-(1 : ℝ) / d) := by
  have hd_pos : d ≠ 0 := by omega
  refine (pow_left_inj₀ (candScaleConst_pos (by omega) hd8).le (by
    have hc : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [candDetPrefRat] <;> positivity) hd_pos).mp ?_
  rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by
    have hc : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [candDetPrefRat])]
  rw [show (-(1 : ℝ) / d) * d = -1 by have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos; field_simp,
    Real.rpow_neg_one]
  have hc : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [candDetPrefRat]
  · rw [candScaleConst_three, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num)]
    norm_num [candDetPrefRat, Real.rpow_neg_one]
  · rw [candScaleConst_four, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num)]
    norm_num [candDetPrefRat]
  · norm_num [candDetPrefRat]
  · rw [candScaleConst_six, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num)]
    norm_num [candDetPrefRat]
  · rw [candScaleConst_seven, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num)]
    norm_num [candDetPrefRat]
  · rw [candScaleConst_eight, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num)]
    norm_num [candDetPrefRat]

/-- Exact Table `t:EigTable` eigenvalue formula relating `det (candGram k d)` to `candScaleConst`
and `candShiftConst` for all `1 ≤ k` and `1 ≤ d ≤ 8`. -/
theorem candLamFormula_eq {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) :
    8 * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 * (candGram k d).det ^ (-(1 : ℝ) / d) =
      candScaleConst d * Real.pi ^ 2 *
        ((kappa k : ℝ) ^ 4 / ((kappa k : ℝ) ^ 2 - candShiftConst d)) ^ (1 / (d : ℝ)) := by
  have hK_ge4 : (4 : ℝ) ≤ (kappa k : ℝ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
  have hK_pos : 0 < (kappa k : ℝ) ^ 2 := by positivity
  by_cases hd1_eq : d = 1
  · subst hd1_eq; rw [det_candGram_one, candShiftConst_one, candScaleConst_one]
    simp only [Nat.cast_one, div_one, Real.rpow_neg_one, Real.rpow_one, sub_zero, one_mul]
    rw [show (kappa k : ℝ) ^ 4 / (kappa k : ℝ) ^ 2 = (kappa k : ℝ) ^ 2 by field_simp]; ring
  · have hd2 : 2 ≤ d := by omega
    have hshift_eq : candShiftConst d = (candShiftRat ⟨d - 1, by omega⟩ : ℝ) := by
      have hc : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [candShiftConst, candShiftRat]
    have hshift_le : candShiftConst d ≤ 3 := by
      have hc : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [candShiftConst]
    have hsub_pos : 0 < (kappa k : ℝ) ^ 2 - candShiftConst d := by linarith
    set P : ℝ := (candDetPrefRat ⟨d - 1, by omega⟩ : ℝ)
    have hP_pos : 0 < P := by
      have hc : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [P, candDetPrefRat]
    set K : ℝ := (kappa k : ℝ) ^ 2
    have hdet : (candGram k d).det = P * (K ^ (d - 2) * (K - candShiftConst d)) := by
      rw [det_candGram_uniform hk hd2 hd8, hshift_eq]; dsimp [P, K]; rw [pow_mul]; ring
    have hpow_pos : 0 < K ^ (d - 2) * (K - candShiftConst d) := by positivity
    have hneg_rpow : (P * (K ^ (d - 2) * (K - candShiftConst d))) ^ (-(1 : ℝ) / d) =
        P ^ (-(1 : ℝ) / d) * ((K ^ (d - 2) * (K - candShiftConst d))⁻¹) ^ ((1 : ℝ) / d) := by
      rw [Real.mul_rpow hP_pos.le hpow_pos.le, neg_div, Real.rpow_neg hP_pos.le,
        Real.rpow_neg hpow_pos.le, Real.inv_rpow hpow_pos.le]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hK_rpow : K = (K ^ (d : ℝ)) ^ ((1 : ℝ) / d) := by
      rw [← Real.rpow_mul hK_pos.le, mul_one_div_cancel hd_ne, Real.rpow_one]
    have hKd_eq : K ^ (d : ℝ) * (K ^ (d - 2) * (K - candShiftConst d))⁻¹ =
        K ^ 2 / (K - candShiftConst d) := by
      rw [Real.rpow_natCast, div_eq_mul_inv, mul_inv,
        show K ^ d = K ^ 2 * K ^ (d - 2) by rw [← pow_add, show 2 + (d - 2) = d by omega]]
      field_simp [hK_pos.ne', hsub_pos.ne']
    rw [hdet, hneg_rpow, candScaleConst_eq_pref hd2 hd8]
    calc 8 * Real.pi ^ 2 * K *
          (P ^ (-(1 : ℝ) / d) * ((K ^ (d - 2) * (K - candShiftConst d))⁻¹) ^ ((1 : ℝ) / d))
        = (8 * P ^ (-(1 : ℝ) / d)) * Real.pi ^ 2 *
            ((K ^ (d : ℝ)) ^ ((1 : ℝ) / d) *
              ((K ^ (d - 2) * (K - candShiftConst d))⁻¹) ^ ((1 : ℝ) / d)) := by
          nth_rw 1 [hK_rpow]; ring
      _ = (8 * P ^ (-(1 : ℝ) / d)) * Real.pi ^ 2 *
            ((kappa k : ℝ) ^ 4 / ((kappa k : ℝ) ^ 2 - candShiftConst d)) ^ (1 / (d : ℝ)) := by
          rw [← Real.mul_rpow (Real.rpow_nonneg hK_pos.le _) (inv_nonneg.mpr hpow_pos.le),
            hKd_eq]; dsimp [K]; ring_nf

end DeterminantsAndConstants

section WeylRatios

/-- Weyl's law constant $g_d = 4 \omega_d^{-2/d}$, where $\omega_d$ is the Euclidean unit ball
volume in $\mathbb{R}^d$. -/
noncomputable def weylConst (d : ℕ) : ℝ :=
  4 * (volume.real (ConvexBody.euclideanUnitBall d :
    Set (EuclideanSpace ℝ (Fin d)))) ^ (-(2 : ℝ) / d)
/-- Definitional unfolding of `weylConst`. -/
theorem weylConst_def (d : ℕ) : weylConst d = 4 * (volume.real (ConvexBody.euclideanUnitBall d :
    Set (EuclideanSpace ℝ (Fin d)))) ^ (-(2 : ℝ) / d) := by rfl
/-- Ratio `h_d / g_d` of the candidate scale constant to Weyl's law constant. -/
noncomputable def weylRatioConst (d : ℕ) : ℝ := candScaleConst d / weylConst d
/-- Definitional unfolding of `weylRatioConst`. -/
theorem weylRatioConst_def (d : ℕ) : weylRatioConst d = candScaleConst d / weylConst d := by rfl

/-- Gamma expression `weylConst d = 4 * Γ(d / 2 + 1)^(2 / d) / π` for `1 ≤ d`. -/
theorem weylConst_eq_gamma {d : ℕ} (hd : 1 ≤ d) :
    weylConst d = 4 * Real.Gamma ((d : ℝ) / 2 + 1) ^ ((2 : ℝ) / d) / Real.pi := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [weylConst_def, ConvexBody.volume_real_euclideanUnitBall,
    Real.div_rpow (Real.rpow_nonneg hpi.le _) hG.le, ← Real.rpow_mul hpi.le]
  have hexp : ((d : ℝ) / 2) * (-(2 : ℝ) / d) = -1 := by field_simp [hdR]
  rw [hexp, Real.rpow_neg_one, neg_div, Real.rpow_neg hG.le, div_inv_eq_mul]; ring

private lemma gamma_three_halves : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * √Real.pi := by
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
private lemma gamma_five_halves : Real.Gamma ((5 : ℝ) / 2) = (3 / 4 : ℝ) * √Real.pi := by
  rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_three_halves]; ring
private lemma gamma_seven_halves : Real.Gamma ((7 : ℝ) / 2) = (15 / 8 : ℝ) * √Real.pi := by
  rw [show (7 : ℝ) / 2 = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_five_halves]; ring
private lemma gamma_nine_halves : Real.Gamma ((9 : ℝ) / 2) = (105 / 16 : ℝ) * √Real.pi := by
  rw [show (9 : ℝ) / 2 = 7 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_seven_halves]; ring

private lemma weylRatioConst_pow_eq (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) (n : ℕ) (hn : n ≠ 0)
    {rhs : ℝ} (hrhs : 0 ≤ rhs)
    (hpow : candScaleConst d ^ n * Real.pi ^ n =
      (4 : ℝ) ^ n * (Real.Gamma ((d : ℝ) / 2 + 1)) ^ (((2 : ℝ) / d) * n) * rhs ^ n) :
    weylRatioConst d = rhs := by
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hscale := candScaleConst_pos hd1 hd8
  have hpos : 0 < weylRatioConst d := by
    rw [weylRatioConst_def, weylConst_eq_gamma hd1]; have := Real.pi_pos; positivity
  refine (pow_left_inj₀ hpos.le hrhs hn).mp ?_
  rw [weylRatioConst_def, weylConst_eq_gamma hd1, div_pow, div_pow, mul_pow,
    ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hG.le]
  have hden : (4 : ℝ) ^ n * Real.Gamma ((d : ℝ) / 2 + 1) ^ ((2 : ℝ) / d * n) ≠ 0 := by positivity
  rw [div_div_eq_mul_div, div_eq_iff hden, mul_comm (rhs ^ n)]; exact hpow

/-- Exact value `weylRatioConst 1 = 1`. -/
theorem weylRatioConst_one : weylRatioConst 1 = 1 := by
  refine weylRatioConst_pow_eq 1 (by decide) (by decide) 1 (by decide) (by norm_num) ?_
  norm_num [candScaleConst_one, gamma_three_halves, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
/-- Exact formula `weylRatioConst 2 = π / 2`. -/
theorem weylRatioConst_two : weylRatioConst 2 = Real.pi / 2 := by
  refine weylRatioConst_pow_eq 2 (by decide) (by decide) 1 (by decide) (by positivity) (by
    norm_num [candScaleConst_two, show (2 : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]; ring)
/-- Exact formula `weylRatioConst 3 = (2 / 3) * 2^(1/3) * π^(2/3)`. -/
theorem weylRatioConst_three :
    weylRatioConst 3 = (2 / 3 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.pi ^ ((2 : ℝ) / 3) := by
  refine weylRatioConst_pow_eq 3 (by decide) (by decide) 3 (by decide) (by positivity) ?_
  rw [candScaleConst_three, mul_pow, mul_pow, mul_pow,
    ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le]
  norm_num [gamma_five_halves, Real.rpow_neg_one, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
/-- Exact formula `weylRatioConst 4 = π * 2^(-3/4)`. -/
theorem weylRatioConst_four : weylRatioConst 4 = Real.pi * (2 : ℝ) ^ (-(3 : ℝ) / 4) := by
  refine weylRatioConst_pow_eq 4 (by decide) (by decide) 4 (by decide) (by positivity) ?_
  rw [candScaleConst_four, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ _),
    ← Real.rpow_mul (by norm_num)]
  norm_num [show (4 : ℝ) / 2 + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring
/-- Exact formula `weylRatioConst 5 = 2 * 2^(1/5) * π^(4/5) / 15^(2/5)`. -/
theorem weylRatioConst_five :
    weylRatioConst 5 =
      2 * (2 : ℝ) ^ ((1 : ℝ) / 5) * Real.pi ^ ((4 : ℝ) / 5) / (15 : ℝ) ^ ((2 : ℝ) / 5) := by
  refine weylRatioConst_pow_eq 5 (by decide) (by decide) 5 (by decide) (by positivity) ?_
  rw [candScaleConst_five, div_pow, mul_pow, mul_pow,
    ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le,
    ← Real.rpow_natCast ((15 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  norm_num [gamma_seven_halves, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
/-- Exact repaired formula `weylRatioConst 6 = π * 2^(-1/6) * 3^(-1/3)` (Erratum #1). -/
theorem weylRatioConst_six :
    weylRatioConst 6 = Real.pi * (2 : ℝ) ^ (-(1 : ℝ) / 6) * (3 : ℝ) ^ (-(1 : ℝ) / 3) := by
  refine weylRatioConst_pow_eq 6 (by decide) (by decide) 6 (by decide) (by positivity) ?_
  rw [candScaleConst_six, mul_pow, mul_pow,
    ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  norm_num [show (6 : ℝ) / 2 + 1 = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    Real.rpow_neg_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]; ring
/-- Exact formula `weylRatioConst 7 = 2 * 2^(5/7) * π^(6/7) / (3^(3/7) * 35^(2/7))`. -/
theorem weylRatioConst_seven :
    weylRatioConst 7 =
      2 * (2 : ℝ) ^ ((5 : ℝ) / 7) * Real.pi ^ ((6 : ℝ) / 7) /
        ((3 : ℝ) ^ ((3 : ℝ) / 7) * (35 : ℝ) ^ ((2 : ℝ) / 7)) := by
  refine weylRatioConst_pow_eq 7 (by decide) (by decide) 7 (by decide) (by positivity) ?_
  rw [candScaleConst_seven, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
    ← Real.rpow_natCast (((16 : ℝ) / 3) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le,
    ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((35 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  norm_num [gamma_nine_halves, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
/-- Exact formula `weylRatioConst 8 = π * 6^(-1/4)`. -/
theorem weylRatioConst_eight : weylRatioConst 8 = Real.pi * (6 : ℝ) ^ (-(1 : ℝ) / 4) := by
  refine weylRatioConst_pow_eq 8 (by decide) (by decide) 4 (by decide) (by positivity) ?_
  rw [candScaleConst_eight, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((6 : ℝ) ^ _),
    ← Real.rpow_mul (by norm_num)]
  norm_num [show (8 : ℝ) / 2 + 1 = (4 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    Real.rpow_neg_one]; ring

private lemma lt_of_pow_lt_pow (n : ℕ) {a b : ℝ} (hb : 0 ≤ b) (h : a ^ n < b ^ n) : a < b := by
  by_contra! hle; exact not_lt_of_ge (pow_le_pow_left₀ hb hle n) h

/-- Lower bound `1.57 < weylRatioConst 2`. -/
theorem weylRatioConst_two_gt : (1.57 : ℝ) < weylRatioConst 2 := by
  rw [weylRatioConst_two]; linarith [Real.pi_gt_d2]
/-- Lower bound `1.80 < weylRatioConst 3`. -/
theorem weylRatioConst_three_gt : (1.80 : ℝ) < weylRatioConst 3 := by
  rw [weylRatioConst_three]; refine lt_of_pow_lt_pow 3 (by positivity) ?_
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le]
  norm_num; nlinarith [Real.pi_gt_d4, Real.pi_pos]
/-- Lower bound `1.86 < weylRatioConst 4`. -/
theorem weylRatioConst_four_gt : (1.86 : ℝ) < weylRatioConst 4 := by
  rw [weylRatioConst_four]; refine lt_of_pow_lt_pow 4 (by positivity) ?_
  rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have : (3.1415 : ℝ) ^ 4 < Real.pi ^ 4 := by gcongr; exact Real.pi_gt_d4
  linarith
/-- Lower bound `1.94 < weylRatioConst 5`. -/
theorem weylRatioConst_five_gt : (1.94 : ℝ) < weylRatioConst 5 := by
  rw [weylRatioConst_five]; refine lt_of_pow_lt_pow 5 (by positivity) ?_
  rw [div_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le,
    ← Real.rpow_natCast ((15 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  norm_num; have : (3.1415 : ℝ) ^ 4 < Real.pi ^ 4 := by gcongr; exact Real.pi_gt_d4
  linarith
/-- Lower bound `1.94 < weylRatioConst 6` (repaired from paper's `1.54`, Erratum #1). -/
theorem weylRatioConst_six_gt : (1.94 : ℝ) < weylRatioConst 6 := by
  rw [weylRatioConst_six]; refine lt_of_pow_lt_pow 6 (by positivity) ?_
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  have : (3.1415 : ℝ) ^ 6 < Real.pi ^ 6 := by gcongr; exact Real.pi_gt_d4
  linarith
/-- Lower bound `1.97 < weylRatioConst 7`. -/
theorem weylRatioConst_seven_gt : (1.97 : ℝ) < weylRatioConst 7 := by
  rw [weylRatioConst_seven]; refine lt_of_pow_lt_pow 7 (by positivity) ?_
  rw [div_pow, mul_pow, mul_pow, mul_pow,
    ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le,
    ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((35 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  norm_num; have : (3.1415 : ℝ) ^ 6 < Real.pi ^ 6 := by gcongr; exact Real.pi_gt_d4
  linarith
/-- Lower bound `2.00 < weylRatioConst 8`. -/
theorem weylRatioConst_eight_gt : (2.00 : ℝ) < weylRatioConst 8 := by
  rw [weylRatioConst_eight]; refine lt_of_pow_lt_pow 4 (by positivity) ?_
  rw [mul_pow, ← Real.rpow_natCast ((6 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg_one]
  have : (3.1415 : ℝ) ^ 4 < Real.pi ^ 4 := by gcongr; exact Real.pi_gt_d4
  linarith

end WeylRatios

section LamValsVerification

private lemma candLamFormula_k1_pow_eq (d : ℕ) (hd1 : 1 ≤ d) (hd8 : d ≤ 8) {rhs : ℝ}
    (hrhs : 0 ≤ rhs) (hpow : (8 * Real.pi ^ 2 * 4) ^ d / (candGram 1 d).det = rhs ^ d) :
    8 * Real.pi ^ 2 * (kappa 1 : ℝ) ^ 2 * (candGram 1 d).det ^ (-(1 : ℝ) / d) = rhs := by
  have hd_pos : d ≠ 0 := by omega
  have hdet_pos : 0 < (candGram 1 d).det := (candGram_posDef (by decide) hd1 hd8).det_pos
  refine (pow_left_inj₀ (by positivity) hrhs hd_pos).mp ?_
  rw [kappa_one, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hdet_pos.le]
  rw [show (-(1 : ℝ) / d) * d = -1 by have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos; field_simp,
    Real.rpow_neg_one, ← div_eq_mul_inv]
  norm_num at hpow ⊢; simpa using hpow

/-- Exact Table `t:Lam1` formula for `k = 1` and `d = 1`: `4 π²`. -/
theorem candLamFormula_k1_d1 :
    8 * Real.pi ^ 2 * (kappa 1 : ℝ) ^ 2 * (candGram 1 1).det ^ (-(1 : ℝ) / 1) =
      4 * Real.pi ^ 2 := by rw [det_candGram_one]; norm_num; ring
/-- Exact Table `t:Lam1` formula for `k = 1` and `d = 2`: `8 π² / √3`. -/
theorem candLamFormula_k1_d2 :
    8 * Real.pi ^ 2 * (kappa 1 : ℝ) ^ 2 * (candGram 1 2).det ^ (-(1 : ℝ) / 2) =
      8 * Real.pi ^ 2 / √3 := by
  refine candLamFormula_k1_pow_eq 2 (by decide) (by decide) (by positivity) ?_
  rw [det_candGram_two (by decide), kappa_one, div_pow, Real.sq_sqrt (by norm_num)]; norm_num; ring
/-- Exact Table `t:Lam1` formula for `k = 1` and `d = 3`: `4 π² · 2^(1/3)`. -/
theorem candLamFormula_k1_d3 :
    8 * Real.pi ^ 2 * (kappa 1 : ℝ) ^ 2 * (candGram 1 3).det ^ (-(1 : ℝ) / 3) =
      4 * Real.pi ^ 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  refine candLamFormula_k1_pow_eq 3 (by decide) (by decide) (by positivity) ?_
  rw [det_candGram_three (by decide), kappa_one]
  conv_rhs => rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  norm_num; ring
/-- Exact Table `t:Lam1` formula for `k = 1` and `d = 4`: `4 π² √2`. -/
theorem candLamFormula_k1_d4 :
    8 * Real.pi ^ 2 * (kappa 1 : ℝ) ^ 2 * (candGram 1 4).det ^ (-(1 : ℝ) / 4) =
      4 * Real.pi ^ 2 * √2 := by
  refine candLamFormula_k1_pow_eq 4 (by decide) (by decide) (by positivity) ?_
  rw [det_candGram_four (by decide), kappa_one]
  conv_rhs => rw [mul_pow, show (√2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
  norm_num; ring
/-- Exact Table `t:Lam1` formula for `k = 1` and `d = 5`: `4 π² · 2^(3/5)`. -/
theorem candLamFormula_k1_d5 :
    8 * Real.pi ^ 2 * (kappa 1 : ℝ) ^ 2 * (candGram 1 5).det ^ (-(1 : ℝ) / 5) =
      4 * Real.pi ^ 2 * (2 : ℝ) ^ ((3 : ℝ) / 5) := by
  refine candLamFormula_k1_pow_eq 5 (by decide) (by decide) (by positivity) ?_
  rw [det_candGram_five (by decide), kappa_one]
  conv_rhs => rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  norm_num; ring
/-- Exact Table `t:Lam1` formula for `k = 1` and `d = 6`: `8 π² · 3^(-1/6)`. -/
theorem candLamFormula_k1_d6 :
    8 * Real.pi ^ 2 * (kappa 1 : ℝ) ^ 2 * (candGram 1 6).det ^ (-(1 : ℝ) / 6) =
      8 * Real.pi ^ 2 * (3 : ℝ) ^ (-(1 : ℝ) / 6) := by
  refine candLamFormula_k1_pow_eq 6 (by decide) (by decide) (by positivity) ?_
  rw [det_candGram_six (by decide), kappa_one]
  conv_rhs => rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg_one]; ring
/-- Exact Table `t:Lam1` formula for `k = 1` and `d = 7`: `4 π² · 2^(6/7)`. -/
theorem candLamFormula_k1_d7 :
    8 * Real.pi ^ 2 * (kappa 1 : ℝ) ^ 2 * (candGram 1 7).det ^ (-(1 : ℝ) / 7) =
      4 * Real.pi ^ 2 * (2 : ℝ) ^ ((6 : ℝ) / 7) := by
  refine candLamFormula_k1_pow_eq 7 (by decide) (by decide) (by positivity) ?_
  rw [det_candGram_seven (by decide), kappa_one]
  conv_rhs => rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
  norm_num; ring
/-- Exact Table `t:Lam1` formula for `k = 1` and `d = 8`: `8 π²`. -/
theorem candLamFormula_k1_d8 :
    8 * Real.pi ^ 2 * (kappa 1 : ℝ) ^ 2 * (candGram 1 8).det ^ (-(1 : ℝ) / 8) =
      8 * Real.pi ^ 2 := by
  refine candLamFormula_k1_pow_eq 8 (by decide) (by decide) (by positivity) ?_
  rw [det_candGram_eight (by decide), kappa_one]; norm_num; ring

/-- Tabulated numerical values of $\Lambda^\circ_{k,d}$ from `LamVals.tex` (`k ∈ {1,3,...,19}`,
`d ∈ {1,...,8}`), stored as exact thousandths. -/
def lamValsTable (r : Fin 10) (c : Fin 8) : ℚ :=
  let entries : Fin 10 → Fin 8 → ℕ := ![
    ![39478, 45586, 49740, 55831, 59838, 65746, 71513, 78957],
    ![157914, 81546, 71005, 68648, 70596, 72363, 76480, 81033],
    ![355306, 120115, 91527, 82487, 81768, 81494, 84590, 88336],
    ![631655, 159162, 110262, 94644, 91275, 89217, 91387, 94461],
    ![986960, 198387, 127623, 105511, 99567, 95873, 97187, 99662],
    ![1421223, 237697, 143920, 115401, 106966, 101748, 102262, 104187],
    ![1934442, 277057, 159365, 124532, 113685, 107029, 106790, 108204],
    ![2526619, 316446, 174109, 133050, 119864, 111845, 110892, 111826],
    ![3197752, 355855, 188263, 141062, 125605, 116283, 114651, 115132],
    ![3947842, 395279, 201909, 148649, 130981, 120410, 118128, 118179]]
  (entries r c : ℚ) / 1000

private def lamValsMilliNat : Fin 10 → Fin 8 → ℕ := ![
  ![39478, 45586, 49740, 55831, 59838, 65746, 71513, 78957],
  ![157914, 81546, 71005, 68648, 70596, 72363, 76480, 81033],
  ![355306, 120115, 91527, 82487, 81768, 81494, 84590, 88336],
  ![631655, 159162, 110262, 94644, 91275, 89217, 91387, 94461],
  ![986960, 198387, 127623, 105511, 99567, 95873, 97187, 99662],
  ![1421223, 237697, 143920, 115401, 106966, 101748, 102262, 104187],
  ![1934442, 277057, 159365, 124532, 113685, 107029, 106790, 108204],
  ![2526619, 316446, 174109, 133050, 119864, 111845, 110892, 111826],
  ![3197752, 355855, 188263, 141062, 125605, 116283, 114651, 115132],
  ![3947842, 395279, 201909, 148649, 130981, 120410, 118128, 118179]]

/-- Definitional unfolding of `lamValsTable`. -/
theorem lamValsTable_def (r : Fin 10) (c : Fin 8) :
    lamValsTable r c =
      ((![![39478, 45586, 49740, 55831, 59838, 65746, 71513, 78957],
         ![157914, 81546, 71005, 68648, 70596, 72363, 76480, 81033],
         ![355306, 120115, 91527, 82487, 81768, 81494, 84590, 88336],
         ![631655, 159162, 110262, 94644, 91275, 89217, 91387, 94461],
         ![986960, 198387, 127623, 105511, 99567, 95873, 97187, 99662],
         ![1421223, 237697, 143920, 115401, 106966, 101748, 102262, 104187],
         ![1934442, 277057, 159365, 124532, 113685, 107029, 106790, 108204],
         ![2526619, 316446, 174109, 133050, 119864, 111845, 110892, 111826],
         ![3197752, 355855, 188263, 141062, 125605, 116283, 114651, 115132],
         ![3947842, 395279, 201909, 148649, 130981, 120410, 118128, 118179]] :
        Fin 10 → Fin 8 → ℕ) r c : ℚ) / 1000 := by rfl

private lemma lamValsTable_eq_milli (r : Fin 10) (c : Fin 8) :
    lamValsTable r c = (lamValsMilliNat r c : ℚ) / 1000 := by rfl

private def detPrefNat : Fin 8 → ℕ := ![8, 16, 24, 32, 32, 32, 24, 16]
private def detDenNat : Fin 8 → ℕ := ![1, 1, 3, 1, 1, 2, 3, 1]
private def shiftNumNat : Fin 8 → ℕ := ![0, 1, 4, 2, 2, 5, 8, 3]

private def detNumNat (r : Fin 10) (c : Fin 8) : ℕ :=
  let K : ℕ := (2 * (r.1 + 1)) ^ 2
  if c.1 = 0 then 8 else detPrefNat c * K ^ (c.1 - 1) * (detDenNat c * K - shiftNumNat c)

private lemma lamVals_nat_bounds (r : Fin 10) (c : Fin 8) :
    let K : ℕ := (2 * (r.1 + 1)) ^ 2; let d : ℕ := c.1 + 1
    let rNum : ℕ := K ^ d * detDenNat c; let rDen : ℕ := detNumNat r c
    let loNum : ℕ := (2 * lamValsMilliNat r c - 1) * 16551 ^ 2; let loDen : ℕ := 4000 * 103993 ^ 2
    let hiNum : ℕ := (2 * lamValsMilliNat r c + 1) * 6643 ^ 2; let hiDen : ℕ := 10240 * 26087 ^ 2
    0 < 2 * lamValsMilliNat r c - 1 ∧
      loNum ^ d * rDen < rNum * loDen ^ d ∧ rNum * hiDen ^ d < hiNum ^ d * rDen := by
  have h : (List.finRange 10).all (fun r ↦ (List.finRange 8).all (fun c ↦
      let K : ℕ := (2 * (r.1 + 1)) ^ 2; let d : ℕ := c.1 + 1
      let rNum : ℕ := K ^ d * detDenNat c; let rDen : ℕ := detNumNat r c
      let loNum : ℕ := (2 * lamValsMilliNat r c - 1) * 16551 ^ 2
      let loDen : ℕ := 4000 * 103993 ^ 2
      let hiNum : ℕ := (2 * lamValsMilliNat r c + 1) * 6643 ^ 2
      let hiDen : ℕ := 10240 * 26087 ^ 2
      decide (0 < 2 * lamValsMilliNat r c - 1 ∧
        loNum ^ d * rDen < rNum * loDen ^ d ∧ rNum * hiDen ^ d < hiNum ^ d * rDen))) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h r (List.mem_finRange r)) c (List.mem_finRange c))

/-- Every entry of `LamVals.tex` matches the exact formula
`8 * π^2 * κ(k)^2 * (det G°_{k,d})^(-1/d)` within `1 / 2000 = 0.0005` (3-decimal accuracy). -/
theorem lamValsTable_approx (r : Fin 10) (c : Fin 8) :
    |8 * Real.pi ^ 2 * (kappa (2 * r.1 + 1) : ℝ) ^ 2 *
        (candGram (2 * r.1 + 1) (c.1 + 1)).det ^ (-(1 : ℝ) / (c.1 + 1 : ℕ)) -
      (lamValsTable r c : ℝ)| < 1 / 2000 := by
  set k := 2 * r.1 + 1; set d := c.1 + 1
  have hk : 1 ≤ k := by omega
  have hd1 : 1 ≤ d := by omega
  have hd8 : d ≤ 8 := by omega
  have hd_pos : d ≠ 0 := by omega
  have hdet_pos : 0 < (candGram k d).det := (candGram_posDef hk hd1 hd8).det_pos
  have hdet_eq : (candGram k d).det = (detNumNat r c : ℝ) / (detDenNat c : ℝ) := by
    by_cases hc : c.1 = 0
    · have hc0 : c = 0 := Fin.ext hc
      rw [show d = 1 by omega, det_candGram_one]; simp [hc0, detNumNat, detDenNat]
    · have hd2 : 2 ≤ d := by omega
      rw [det_candGram_uniform hk hd2 hd8]
      have hK_eq : (kappa k : ℝ) = ((2 * (r.1 + 1) : ℕ) : ℝ) := by
        exact_mod_cast kappa_two_mul_add_one r.1
      have hpref_eq : (candDetPrefRat ⟨d - 1, by omega⟩ : ℝ) = (detPrefNat c : ℝ) := by
        fin_cases c <;> simp at hc <;> norm_num [candDetPrefRat, detPrefNat, d]
      have hshift_eq : (candShiftRat ⟨d - 1, by omega⟩ : ℝ) =
          (shiftNumNat c : ℝ) / (detDenNat c : ℝ) := by
        fin_cases c <;> simp at hc <;> norm_num [candShiftRat, shiftNumNat, detDenNat, d]
      have hden_ne : (detDenNat c : ℝ) ≠ 0 := by fin_cases c <;> norm_num [detDenNat]
      have hr2 : 4 ≤ (2 * (r.1 + 1)) ^ 2 := by
        simpa using Nat.pow_le_pow_left (by omega : 2 ≤ 2 * (r.1 + 1)) 2
      have hsub_le : shiftNumNat c ≤ detDenNat c * (2 * (r.1 + 1)) ^ 2 := by
        fin_cases c <;> simp [detDenNat, shiftNumNat] <;> omega
      rw [hpref_eq, hshift_eq, hK_eq, show 2 * (d - 2) = 2 * (c.1 - 1) by omega, pow_mul]
      simp only [detNumNat, hc, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hsub_le]
      field_simp [hden_ne]
  set K : ℝ := (kappa k : ℝ) ^ 2
  have hK_pos : 0 < K := by have := kappa_pos_of_pos hk; dsimp [K]; positivity
  have hden_pos : (0 : ℝ) < (detDenNat c : ℝ) := by fin_cases c <;> norm_num [detDenNat]
  set lam : ℝ := 8 * Real.pi ^ 2 * K * (candGram k d).det ^ (-(1 : ℝ) / d)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlam_pow : lam ^ d = (8 * Real.pi ^ 2) ^ d *
      ((K ^ d * (detDenNat c : ℝ)) / (detNumNat r c : ℝ)) := by
    have h1 : (candGram k d).det ^ ((-(1 : ℝ) / d) * d) = (candGram k d).det ^ (-1 : ℝ) := by
      rw [show (-(1 : ℝ) / d) * d = -1 by
        have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos; field_simp]
    rw [show lam = 8 * Real.pi ^ 2 * K * (candGram k d).det ^ (-(1 : ℝ) / d) from rfl,
      mul_pow, mul_pow, ← Real.rpow_natCast ((candGram k d).det ^ _), ← Real.rpow_mul hdet_pos.le,
      h1, Real.rpow_neg_one, hdet_eq, inv_div]; ring
  obtain ⟨hm_pos, hlo_lt, hhi_lt⟩ := lamVals_nat_bounds r c
  have hlo_ltR : (((2 * lamValsMilliNat r c - 1) * 16551 ^ 2 : ℕ) : ℝ) ^ d * (detNumNat r c : ℝ) <
      (((2 * (r.1 + 1)) ^ 2) ^ d * detDenNat c : ℕ) * ((4000 * 103993 ^ 2 : ℕ) : ℝ) ^ d := by
    exact_mod_cast hlo_lt
  have hhi_ltR : (((2 * (r.1 + 1)) ^ 2) ^ d * detDenNat c : ℕ) * ((10240 * 26087 ^ 2 : ℕ) : ℝ) ^ d <
      (((2 * lamValsMilliNat r c + 1) * 6643 ^ 2 : ℕ) : ℝ) ^ d * (detNumNat r c : ℝ) := by
    exact_mod_cast hhi_lt
  have hdetNum_pos : (0 : ℝ) < (detNumNat r c : ℝ) :=
    (div_pos_iff_of_pos_right hden_pos).mp (hdet_eq ▸ hdet_pos)
  have hK_nat : ((((2 * (r.1 + 1)) ^ 2) ^ d * detDenNat c : ℕ) : ℝ) =
      K ^ d * (detDenNat c : ℝ) := by
    have hK_eq : K = (((2 * (r.1 + 1)) ^ 2 : ℕ) : ℝ) := by
      dsimp [K]; norm_cast; rw [kappa_two_mul_add_one]
    rw [hK_eq]; push_cast; rfl
  rw [hK_nat] at hlo_ltR hhi_ltR
  have hpi_lo : (103993 : ℝ) / 33102 < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (104348 : ℝ) / 33215 := by linarith [Real.pi_lt_d20]
  have h2m_ge : 1 ≤ 2 * lamValsMilliNat r c := by omega
  have hlo_bound : ((lamValsTable r c : ℝ) - 1 / 2000) ^ d < lam ^ d := by
    have hscaled : ((lamValsTable r c : ℝ) - 1 / 2000) / (8 * ((103993 : ℝ) / 33102) ^ 2) =
        (((2 * lamValsMilliNat r c - 1) * 16551 ^ 2 : ℕ) : ℝ) / ((4000 * 103993 ^ 2 : ℕ) : ℝ) := by
      rw [lamValsTable_eq_milli]; push_cast [Nat.cast_sub h2m_ge]; ring
    have hsub_pos : 0 < (lamValsTable r c : ℝ) - 1 / 2000 := by
      have : (1 : ℝ) < 2 * (lamValsMilliNat r c : ℝ) := by
        exact_mod_cast (by omega : 1 < 2 * lamValsMilliNat r c)
      rw [lamValsTable_eq_milli]; push_cast; linarith
    have hpi_pow : (8 * ((103993 : ℝ) / 33102) ^ 2) ^ d < (8 * Real.pi ^ 2) ^ d := by gcongr
    have hfrac : ((((2 * lamValsMilliNat r c - 1) * 16551 ^ 2 : ℕ) : ℝ) /
        ((4000 * 103993 ^ 2 : ℕ) : ℝ)) ^ d < (K ^ d * (detDenNat c : ℝ)) / (detNumNat r c : ℝ) := by
      rw [div_pow, div_lt_div_iff₀ (by positivity) hdetNum_pos]; exact hlo_ltR
    calc ((lamValsTable r c : ℝ) - 1 / 2000) ^ d
        = (8 * ((103993 : ℝ) / 33102) ^ 2) ^ d *
            ((((2 * lamValsMilliNat r c - 1) * 16551 ^ 2 : ℕ) : ℝ) /
              ((4000 * 103993 ^ 2 : ℕ) : ℝ)) ^ d := by rw [← hscaled, ← mul_pow]; field_simp
      _ < (8 * Real.pi ^ 2) ^ d * ((K ^ d * (detDenNat c : ℝ)) / (detNumNat r c : ℝ)) := by gcongr
      _ = lam ^ d := hlam_pow.symm
  have hhi_bound : lam ^ d < ((lamValsTable r c : ℝ) + 1 / 2000) ^ d := by
    have hscaled : ((lamValsTable r c : ℝ) + 1 / 2000) / (8 * ((104348 : ℝ) / 33215) ^ 2) =
        (((2 * lamValsMilliNat r c + 1) * 6643 ^ 2 : ℕ) : ℝ) / ((10240 * 26087 ^ 2 : ℕ) : ℝ) := by
      rw [lamValsTable_eq_milli]; push_cast; ring
    have hpi_pow : (8 * Real.pi ^ 2) ^ d < (8 * ((104348 : ℝ) / 33215) ^ 2) ^ d := by gcongr
    have hfrac : (K ^ d * (detDenNat c : ℝ)) / (detNumNat r c : ℝ) <
        ((((2 * lamValsMilliNat r c + 1) * 6643 ^ 2 : ℕ) : ℝ) /
          ((10240 * 26087 ^ 2 : ℕ) : ℝ)) ^ d := by
      rw [div_pow, div_lt_div_iff₀ hdetNum_pos (by positivity)]; exact hhi_ltR
    calc lam ^ d
        = (8 * Real.pi ^ 2) ^ d * ((K ^ d * (detDenNat c : ℝ)) / (detNumNat r c : ℝ)) := hlam_pow
      _ < (8 * ((104348 : ℝ) / 33215) ^ 2) ^ d *
            ((((2 * lamValsMilliNat r c + 1) * 6643 ^ 2 : ℕ) : ℝ) /
              ((10240 * 26087 ^ 2 : ℕ) : ℝ)) ^ d := by gcongr
      _ = ((lamValsTable r c : ℝ) + 1 / 2000) ^ d := by rw [← hscaled, ← mul_pow]; field_simp
  have hadd_pos : 0 ≤ (lamValsTable r c : ℝ) + 1 / 2000 := by
    rw [lamValsTable_eq_milli]; positivity
  exact abs_lt.mpr ⟨by linarith [lt_of_pow_lt_pow d hlam_pos.le hlo_bound],
    by linarith [lt_of_pow_lt_pow d hadd_pos hhi_bound]⟩

end LamValsVerification

end Papers.arxiv_2202_08351
