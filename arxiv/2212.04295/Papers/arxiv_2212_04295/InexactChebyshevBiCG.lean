module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siobhán Correnty, Elias Jarlebring, Daniel
   B. Szyld, "Preconditioned Chebyshev BiCG for parameterized linear systems", arXiv:2212.04295v3,
   https://arxiv.org/abs/2212.04295. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import Papers.arxiv_2212_04295.ChebyshevLinearization

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Inexact Preconditioned Chebyshev BiCG and Convergence Analysis

This module formalizes Section 8 of Correnty, Jarlebring, and Szyld (*Preconditioned Chebyshev BiCG
for parameterized linear systems*, `arXiv:2212.04295v3`) under standard Lean axioms.

## Main declarations

- Flexible Bi-Lanczos & Algorithm 2: `underlineI`, `flexErrorOp`, `inexactSolCoeffs`,
  `inexactApproxUHat`, `inexactApproxX`, `inexactBiCGStep`, `inexactPostProcess` (in
  `Papers.arxiv_2212_04295`).
- Inner residuals & decomposition: `innerResidual`, `innerResidualMatrix`, `inexactResidual`,
  `exactResidualFormula`, `residualDiffNorm`, `inexactResidual_eq_of_flex_fac`.
- Givens QR & coefficient bounds: `givensChain`, `givensRhs`, `deltaK`, `givensTailNormBound`,
  `exists_givensQR_of_isUpperHessenberg`, `abs_inexactSolCoeffs_le_inv_singularValues`.
- Convergence bound & counterexample witness: `conv_theorem_repaired`,
  `conv_theorem_repaired_canonical`, `exists_counterexample_theorem2_largest_singularValue`,
  `exists_nondegenerate_conv_theorem_repaired_witness`.

## Source correspondence

- `submission3_black.tex` (`arXiv:2212.04295v3`), Section 8:
  - Section 8.1: Equations (8.1)–(8.11), Remarks 8.1–8.3, Algorithm 2.
  - Section 8.2: Equations (8.12)–(8.14) (`exactResidualFormula` models $r_i^{\mathrm{app}}$).
  - Section 8.3: Equations (8.15)–(8.25) and Theorem 8.4.

## Formalization notes

- In `submission3_black.tex` (`arXiv:2212.04295v3`), Section 8.3 (line 743) defines
  $\sigma_j(\mathbf{T}_j)$ in $\|\mathbf{T}_j^{-1}\|_2 = 1/\sigma_j(\mathbf{T}_j)$ as the
  *largest* singular value rather than $\sigma_{\min}(\mathbf{T}_j)$, falsifying Theorem 8.4
  (`exists_counterexample_theorem2_largest_singularValue`). Both `conv_theorem_repaired` and
  `conv_theorem_repaired_canonical` repair the hypothesis using $\sigma_{\min}(\mathbf{T}_j)$ and
  establish both $\|r_j^{\mathrm{in}} - r_j^{\mathrm{app}}\|_2 \le \varepsilon$ and Theorem 8.4's
  conclusion $\|r_j^{\mathrm{in}}\|_2 \le \|r_j^{\mathrm{app}}\|_2 + \varepsilon$.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2212_04295

/-! ### 1. Flexible Bi-Lanczos Factorization, Error Operators, and Algorithm 2 -/

section FlexibleBiLanczos

/-- Rectangular `(j + 1) × j` identity matrix $\underline{I}_j$ obtained by appending a zero row
at the bottom of $I_j$. -/
def underlineI (j : ℕ) : Matrix (Fin (j + 1)) (Fin j) ℝ :=
  Matrix.of fun (r : Fin (j + 1)) (s : Fin j) ↦ if (r : ℕ) = (s : ℕ) then 1 else 0
/-- Definitional expansion of `underlineI`. -/
theorem underlineI_def (j : ℕ) :
    underlineI j = Matrix.of fun (r : Fin (j + 1)) (s : Fin j) ↦
      if (r : ℕ) = (s : ℕ) then 1 else 0 := rfl
/-- Entrywise evaluation of `underlineI` on the top `j` rows. -/
@[simp, grind =]
theorem underlineI_apply_castSucc {j : ℕ} (i s : Fin j) :
    underlineI j i.castSucc s = if i = s then 1 else 0 := by simp [underlineI_def, Fin.ext_iff]
/-- The bottom row of `underlineI j` vanishes identically. -/
@[simp, grind =]
theorem underlineI_apply_last {j : ℕ} (s : Fin j) : underlineI j (Fin.last j) s = 0 := by
  rw [underlineI_def, Matrix.of_apply]; simp [Nat.ne_of_gt s.isLt]
/-- The leading `j × j` square block of `underlineI j` is the identity matrix. -/
@[simp, grind =]
theorem topSquare_underlineI (j : ℕ) : (underlineI j).topSquare = 1 := by
  ext i s; simp [Matrix.topSquare_apply, Matrix.one_apply]
/-- `underlineI j` is rectangular tridiagonal. -/
theorem isRectTridiagonal_underlineI (j : ℕ) : (underlineI j).IsRectTridiagonal := by
  rw [Matrix.isRectTridiagonal_iff]; intro r s hrs
  rw [underlineI_def, Matrix.of_apply]; simp [show (r : ℕ) ≠ (s : ℕ) by omega]
/-- Right-multiplying `V : Matrix I (Fin (j + 1)) ℝ` by `underlineI j` extracts `V.firstCols`. -/
@[simp, grind =]
theorem mul_underlineI {I : Type*} {j : ℕ} (V : Matrix I (Fin (j + 1)) ℝ) :
    V * underlineI j = V.firstCols := by
  ext p s; rw [Matrix.mul_apply, Matrix.firstCols_apply, Fin.sum_univ_castSucc]; simp

/-- The leading `j × j` block of $\hat{\bar{T}}_j^{\top}$ equals $\hat{T}_j^{\top}$. -/
theorem topSquare_rectTridiagonal_swap {j : ℕ} (α β γ : Fin j → ℝ) :
    (Matrix.rectTridiagonal α γ β).topSquare = (Matrix.rectTridiagonal α β γ).topSquareᵀ := by
  ext i k; rcases lt_trichotomy i k with hik | rfl | hik <;> simp only [Matrix.topSquare_apply,
    Matrix.transpose_apply]
  · by_cases h1 : (i : ℕ) + 1 = (k : ℕ)
    · rw [Matrix.rectTridiagonal_apply_superdiag α γ β h1,
        ← (Fin.ext (by simp [h1]) : (i.succ : Fin (j + 1)) = k.castSucc),
        Matrix.rectTridiagonal_apply_succ]
    · have hgt : (i : ℕ) + 1 < (k : ℕ) := lt_of_le_of_ne (Fin.lt_def.mp hik) h1
      rw [Matrix.rectTridiagonal_apply_of_off_tridiag α γ β (Or.inr hgt),
        Matrix.rectTridiagonal_apply_of_off_tridiag α β γ (Or.inl (by simpa using hgt))]
  · simp
  · by_cases h1 : (k : ℕ) + 1 = (i : ℕ)
    · rw [← (Fin.ext (by simp [h1]) : (k.succ : Fin (j + 1)) = i.castSucc),
        Matrix.rectTridiagonal_apply_succ, Matrix.rectTridiagonal_apply_superdiag α β γ h1]
    · have hgt : (k : ℕ) + 1 < (i : ℕ) := lt_of_le_of_ne (Fin.lt_def.mp hik) h1
      rw [Matrix.rectTridiagonal_apply_of_off_tridiag α γ β (Or.inl (by simpa using hgt)),
        Matrix.rectTridiagonal_apply_of_off_tridiag α β γ (Or.inr hgt)]

/-- Splitting `V * T` into its square leading part `V.firstCols * T.topSquare` plus the rank-one
tail term `T (Fin.last j) ⟨j - 1, _⟩ • v_{j+1} e_{j-1}^T` for any rectangular upper Hessenberg
matrix `T` (`1 ≤ j`). -/
theorem mul_rectUpperHessenberg_eq {I : Type*} {j : ℕ} [NeZero j]
    (V : Matrix I (Fin (j + 1)) ℝ) {T : Matrix (Fin (j + 1)) (Fin j) ℝ}
    (hT : T.IsRectUpperHessenberg) :
    V * T =
      V.firstCols * T.topSquare +
        T (Fin.last j) ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ •
          Matrix.vecMulVec (fun p ↦ V p (Fin.last j))
            (Pi.single ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ 1) := by
  ext p s; rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  simp_rw [Matrix.firstCols_apply, Matrix.topSquare_apply]
  congr 1; by_cases hs : s = ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩
  · subst hs; simp [Pi.single_eq_same]; ring
  · have hs_lt : s.1 + 1 < j := by
      have := s.isLt; have : s.1 ≠ j - 1 := fun h ↦ hs (Fin.ext h); omega
    simp [(Matrix.isRectUpperHessenberg_iff.mp hT) (Fin.last j) s (by simpa using hs_lt),
      Pi.single_eq_of_ne hs]

/-- Splitting `V * rectTridiagonal α β γ` into `V.firstCols * topSquare` plus the rank-one tail
term `β_{j-1} v_{j+1} e_{j-1}^T`. -/
theorem mul_rectTridiagonal_eq {I : Type*} {j : ℕ} [NeZero j]
    (V : Matrix I (Fin (j + 1)) ℝ) (α β γ : Fin j → ℝ) :
    V * Matrix.rectTridiagonal α β γ =
      V.firstCols * (Matrix.rectTridiagonal α β γ).topSquare +
        β ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ •
          Matrix.vecMulVec (fun p ↦ V p (Fin.last j))
            (Pi.single ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ 1) := by
  have h := mul_rectUpperHessenberg_eq V (Matrix.isRectUpperHessenberg_rectTridiagonal α β γ)
  have hlast : (⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ : Fin j).succ = Fin.last j :=
    Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; have := NeZero.pos j; omega)
  rwa [show (Matrix.rectTridiagonal α β γ) (Fin.last j)
      ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ =
      β ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ from by
    rw [← hlast, Matrix.rectTridiagonal_apply_succ]] at h

/-- **Primal flexible Bi-Lanczos equivalence**: `M * ZHat = V * THatUnder` iff
`M * ZHat = V.firstCols * THat + βHat_{j-1} v_{j+1} e_{j-1}^T`. -/
theorem flex_fac_primal_iff {I : Type*} [Fintype I] {j : ℕ} [NeZero j]
    (M : Matrix I I ℝ) (ZHat : Matrix I (Fin j) ℝ) (V : Matrix I (Fin (j + 1)) ℝ)
    (α β γ : Fin j → ℝ) :
    M * ZHat = V * Matrix.rectTridiagonal α β γ ↔
      M * ZHat = V.firstCols * (Matrix.rectTridiagonal α β γ).topSquare +
        β ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ • Matrix.vecMulVec
          (fun p ↦ V p (Fin.last j))
          (Pi.single ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ 1) := by
  rw [mul_rectTridiagonal_eq]

/-- **Adjoint flexible Bi-Lanczos equivalence**: `XHat = W * THatBarTT` iff
`XHat = W.firstCols * THatᵀ + γHat_{j-1} w_{j+1} e_{j-1}^T`. -/
theorem flex_fac_dual_iff {I : Type*} {j : ℕ} [NeZero j]
    (XHat : Matrix I (Fin j) ℝ) (W : Matrix I (Fin (j + 1)) ℝ) (α β γ : Fin j → ℝ) :
    XHat = W * Matrix.rectTridiagonal α γ β ↔
      XHat = W.firstCols * (Matrix.rectTridiagonal α β γ).topSquareᵀ +
        γ ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ • Matrix.vecMulVec
          (fun p ↦ W p (Fin.last j))
          (Pi.single ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ 1) := by
  rw [mul_rectTridiagonal_eq, topSquare_rectTridiagonal_swap]

/-- Forward implication from the flexible Bi-Lanczos factorization to the shifted rectangular
relation `V_j + (-μ + σ) M ZHat_j = V_{j+1} (I_under + (-μ + σ) THatUnder_j)`. -/
theorem shifted_krylov_rel_primal_of_flex_fac {I : Type*} [Fintype I] {j : ℕ}
    (M : Matrix I I ℝ) (ZHat : Matrix I (Fin j) ℝ) (V : Matrix I (Fin (j + 1)) ℝ)
    (THatUnder : Matrix (Fin (j + 1)) (Fin j) ℝ) (μ σ : ℝ)
    (hflex : M * ZHat = V * THatUnder) :
    V.firstCols + (-μ + σ) • (M * ZHat) = V * (underlineI j + (-μ + σ) • THatUnder) := by
  rw [Matrix.mul_add, Matrix.mul_smul, mul_underlineI, hflex]

/-- Equivalence between `M * ZHat = V * THatUnder` and the shifted rectangular Krylov relation
for `μ ≠ σ`. -/
theorem shifted_krylov_rel_primal_iff_of_ne {I : Type*} [Fintype I] {j : ℕ}
    (M : Matrix I I ℝ) (ZHat : Matrix I (Fin j) ℝ) (V : Matrix I (Fin (j + 1)) ℝ)
    (THatUnder : Matrix (Fin (j + 1)) (Fin j) ℝ) {μ σ : ℝ} (hμσ : μ ≠ σ) :
    M * ZHat = V * THatUnder ↔
      V.firstCols + (-μ + σ) • (M * ZHat) = V * (underlineI j + (-μ + σ) • THatUnder) := by
  refine ⟨shifted_krylov_rel_primal_of_flex_fac M ZHat V THatUnder μ σ, fun h ↦ ?_⟩
  rw [Matrix.mul_add, Matrix.mul_smul, mul_underlineI] at h
  exact smul_right_injective (Matrix I (Fin j) ℝ) (fun h0 ↦ hμσ (by linarith)) (add_left_cancel h)

/-- Adjoint equivalence between `XHat = W * THatBarTT` and the shifted rectangular Krylov relation
for `μ ≠ σ`. -/
theorem shifted_krylov_rel_dual_iff_of_ne {I : Type*} {j : ℕ}
    (XHat : Matrix I (Fin j) ℝ) (W : Matrix I (Fin (j + 1)) ℝ)
    (THatBarTT : Matrix (Fin (j + 1)) (Fin j) ℝ) {μ σ : ℝ} (hμσ : μ ≠ σ) :
    XHat = W * THatBarTT ↔
      W.firstCols + (-μ + σ) • XHat = W * (underlineI j + (-μ + σ) • THatBarTT) := by
  refine ⟨fun h ↦ by rw [Matrix.mul_add, Matrix.mul_smul, mul_underlineI, h], fun h ↦ ?_⟩
  rw [Matrix.mul_add, Matrix.mul_smul, mul_underlineI] at h
  exact smul_right_injective (Matrix I (Fin j) ℝ) (fun h0 ↦ hμσ (by linarith)) (add_left_cancel h)

/-- Equivalence between the rectangular shifted Krylov relation and the square-plus-tail shifted
Krylov relation (`1 ≤ j`). -/
theorem shifted_krylov_rel_eq_shifted_krylov_rel2 {I : Type*} {j : ℕ} [NeZero j]
    (V : Matrix I (Fin (j + 1)) ℝ) (α β γ : Fin j → ℝ) (μ σ : ℝ) :
    V * (underlineI j + (-μ + σ) • Matrix.rectTridiagonal α β γ) =
      V.firstCols * (1 + (-μ + σ) • (Matrix.rectTridiagonal α β γ).topSquare) +
        ((-μ + σ) * β ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩) •
          Matrix.vecMulVec (fun p ↦ V p (Fin.last j))
            (Pi.single ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ 1) := by
  rw [Matrix.mul_add, Matrix.mul_smul, mul_underlineI, mul_rectTridiagonal_eq,
    Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, smul_add, smul_smul, add_assoc]

/-- Column `i` of `V * rectTridiagonal α β γ` gives the three-term recurrence combination. -/
theorem col_mul_rectTridiagonal {I : Type*} {j : ℕ}
    (V : Matrix I (Fin (j + 1)) ℝ) (α β γ : Fin j → ℝ) (i : Fin j) :
    (V * Matrix.rectTridiagonal α β γ).col i =
      (if h : 0 < i.1 then
        γ ⟨i.1 - 1, by omega⟩ • V.col ⟨i.1 - 1, by omega⟩
      else 0) +
        α i • V.col i.castSucc +
        β i • V.col i.succ := by
  classical
  ext p
  simp only [Matrix.col_apply, Matrix.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i.castSucc),
    ← Finset.add_sum_erase (Finset.univ.erase i.castSucc) _ (Finset.mem_erase.mpr
      ⟨Fin.ne_of_gt Fin.castSucc_lt_succ, Finset.mem_univ i.succ⟩),
    Matrix.rectTridiagonal_apply_castSucc, Matrix.rectTridiagonal_apply_succ]
  by_cases hi : 0 < i.1
  · let ip : Fin (j + 1) := ⟨i.1 - 1, by omega⟩
    have hip_c : ip ≠ i.castSucc := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [ip]; omega))
    have hip_s : ip ≠ i.succ := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [ip]; omega))
    rw [← Finset.add_sum_erase ((Finset.univ.erase i.castSucc).erase i.succ) _
        (Finset.mem_erase.mpr ⟨hip_s, Finset.mem_erase.mpr ⟨hip_c, Finset.mem_univ ip⟩⟩),
      Finset.sum_eq_zero (fun k hk ↦ by
        have hk1 := (Finset.mem_erase.mp hk).1
        have hk2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hk3 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
        rw [Matrix.rectTridiagonal_apply_of_off_tridiag α β γ (by
          rcases lt_or_gt_of_ne (fun h ↦ hk3 (Fin.ext h)) with hlt | hgt
          · right; have : k.1 ≠ i.1 - 1 := fun h ↦ hk1 (Fin.ext (by dsimp [ip]; omega))
            have : k.1 < i.1 := hlt; omega
          · left; exact lt_of_le_of_ne hgt (fun h ↦ hk2 (Fin.ext (by simp; omega)))), mul_zero]),
      add_zero, show ip = (⟨i.1 - 1, by omega⟩ : Fin j).castSucc from Fin.ext rfl,
      Matrix.rectTridiagonal_apply_superdiag α β γ (by dsimp; omega),
      dite_eq_left_of_eq_true (eq_true hi)]
    simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, Fin.castSucc_mk]; ring
  · rw [Finset.sum_eq_zero (fun k hk ↦ by
        have hk1 := (Finset.mem_erase.mp hk).1
        have hk2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [Matrix.rectTridiagonal_apply_of_off_tridiag α β γ (by
          rcases lt_or_gt_of_ne (fun h ↦ hk2 (Fin.ext h)) with hlt | hgt
          · exfalso; simp at hlt; omega
          · left; exact lt_of_le_of_ne hgt (fun h ↦ hk1 (Fin.ext (by simp; omega)))), mul_zero]),
      add_zero, dite_eq_right_of_eq_false (eq_false hi)]
    simp only [Pi.zero_apply]; ring

/-- Column `i` of the flexible Bi-Lanczos factorization recovers the primal and adjoint three-term
recurrences for each `i : Fin j`. -/
theorem col_eq_of_flex_fac {I : Type*} [Fintype I] {j : ℕ}
    {M : Matrix I I ℝ} {ZHat XHat : Matrix I (Fin j) ℝ}
    {V W : Matrix I (Fin (j + 1)) ℝ} {α β γ : Fin j → ℝ}
    (hP : M * ZHat = V * Matrix.rectTridiagonal α β γ)
    (hD : XHat = W * Matrix.rectTridiagonal α γ β) (i : Fin j) :
    M *ᵥ ZHat.col i = (if h : 0 < i.1 then γ ⟨i.1 - 1, by omega⟩ •
        V.col ⟨i.1 - 1, by omega⟩ else 0) + α i • V.col i.castSucc + β i • V.col i.succ ∧
      XHat.col i = (if h : 0 < i.1 then β ⟨i.1 - 1, by omega⟩ •
        W.col ⟨i.1 - 1, by omega⟩ else 0) + α i • W.col i.castSucc + γ i • W.col i.succ := by
  refine ⟨?_, ?_⟩
  · have hc := congrArg (fun A : Matrix I (Fin j) ℝ ↦ A.col i) hP
    rw [← col_mul_rectTridiagonal V α β γ i, ← hc]; rfl
  · have hc := congrArg (fun A : Matrix I (Fin j) ℝ ↦ A.col i) hD
    rwa [col_mul_rectTridiagonal] at hc

/-- Under biorthogonality `W^T V = I_{j+1}`, `α_i = w_i^T M \hat{z}_i`. -/
theorem alpha_eq_dotProduct_of_flex_fac {I : Type*} [Fintype I] {j : ℕ}
    {M : Matrix I I ℝ} {ZHat : Matrix I (Fin j) ℝ}
    {V W : Matrix I (Fin (j + 1)) ℝ} {α β γ : Fin j → ℝ}
    (hVW : Matrix.IsBiorthogonalPair V W)
    (hP : M * ZHat = V * Matrix.rectTridiagonal α β γ) (i : Fin j) :
    α i = W.col i.castSucc ⬝ᵥ (M *ᵥ ZHat.col i) := by
  have hcol := (col_eq_of_flex_fac hP (rfl : W * Matrix.rectTridiagonal α γ β = _) i).1
  have hdot (r : Fin (j + 1)) : W.col i.castSucc ⬝ᵥ V.col r = if i.castSucc = r then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using
      congrFun (congrFun (Matrix.isBiorthogonalPair_iff.mp hVW) i.castSucc) r
  rw [hcol, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, hdot i.castSucc,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hdot i.succ,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.ne_of_lt Fin.castSucc_lt_succ))]
  split_ifs with h0
  · rw [dotProduct_smul, hdot _, ite_eq_right_iff.mpr (fun h ↦ absurd h
      (Fin.ne_of_lt (by simp [Fin.lt_def]; omega)).symm)]; simp
  · simp

/-- Residual vector $\hat{r}_i = M \hat{z}_i - \hat{\alpha}_i v_i - \hat{\gamma}_{i-1} v_{i-1}$. -/
def flexPrimalVecRes {I : Type*} [Fintype I]
    (M : Matrix I I ℝ) (zHat vCurr vPrev : I → ℝ) (α γPrev : ℝ) : I → ℝ :=
  M *ᵥ zHat - α • vCurr - γPrev • vPrev
/-- Residual vector $\hat{s}_i = \hat{x}_i - \hat{\alpha}_i w_i - \hat{\beta}_{i-1} w_{i-1}$. -/
def flexDualVecRes {I : Type*} (xHat wCurr wPrev : I → ℝ) (α βPrev : ℝ) : I → ℝ :=
  xHat - α • wCurr - βPrev • wPrev

/-- From $\hat{r}_i = \hat{\beta}_i v_{i+1}$, $\hat{s}_i = \hat{\gamma}_i w_{i+1}$, and
$w_{i+1}^T v_{i+1} = 1$, we recover $\hat{\gamma}_i = \hat{s}_i^T \hat{r}_i / \hat{\beta}_i$
and $\hat{\beta}_i = \|\hat{r}_i\|_2$ when $\|v_{i+1}\|_2 = 1$ and $\hat{\beta}_i \ge 0$. -/
theorem flex_gamma_and_beta_eq {I : Type*} [Fintype I]
    {rHat sHat vNext wNext : I → ℝ} {β γ : ℝ}
    (hr : rHat = β • vNext) (hs : sHat = γ • wNext) (hvw : wNext ⬝ᵥ vNext = 1) :
    (β ≠ 0 → γ = (sHat ⬝ᵥ rHat) / β) ∧
      (0 ≤ β → ‖WithLp.toLp 2 vNext‖ = 1 → β = ‖WithLp.toLp 2 rHat‖) := by
  refine ⟨fun hβ ↦ ?_, fun hβ hv ↦ ?_⟩
  · rw [hs, hr, dotProduct_smul, smul_dotProduct, hvw, smul_eq_mul, smul_eq_mul, mul_one]
    field_simp
  · rw [show WithLp.toLp 2 rHat = β • WithLp.toLp 2 vNext from WithLp.ofLp_injective 2 hr,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ, hv, mul_one]

/-- The flexible error matrix $\mathcal{E}_j = \sum_{i=1}^j E_i v_i w_i^T$. -/
def flexErrorOp {I : Type*} [Fintype I] {j : ℕ} (E : Fin j → Matrix I I ℝ)
    (V W : Matrix I (Fin j) ℝ) : Matrix I I ℝ :=
  ∑ i : Fin j, E i * Matrix.vecMulVec (V.col i) (W.col i)
/-- Definitional expansion of `flexErrorOp`. -/
theorem flexErrorOp_def {I : Type*} [Fintype I] {j : ℕ} (E : Fin j → Matrix I I ℝ)
    (V W : Matrix I (Fin j) ℝ) :
    flexErrorOp E V W = ∑ i : Fin j, E i * Matrix.vecMulVec (V.col i) (W.col i) := rfl

/-- Under `W^T V = I_j`, acting on `V` by `flexErrorOp E V W` maps column `v_k` to `E_k v_k`. -/
theorem flexErrorOp_mul_col {I : Type*} [Fintype I] {j : ℕ}
    (E : Fin j → Matrix I I ℝ) {V W : Matrix I (Fin j) ℝ}
    (hVW : Matrix.IsBiorthogonalPair V W) (k : Fin j) :
    (flexErrorOp E V W * V).col k = E k *ᵥ V.col k := by
  change flexErrorOp E V W *ᵥ V.col k = E k *ᵥ V.col k; rw [flexErrorOp_def, Matrix.sum_mulVec]
  have hWV (i : Fin j) : W.col i ⬝ᵥ V.col k = if i = k then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using
      congrFun (congrFun (Matrix.isBiorthogonalPair_iff.mp hVW) i) k
  refine (Finset.sum_eq_single k ?_ (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
  · intro i _ hik; rw [← Matrix.mulVec_mulVec, show Matrix.vecMulVec (V.col i) (W.col i) *ᵥ
        V.col k = 0 from by
      ext p; rw [Matrix.vecMulVec_mulVec, hWV i, ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]; simp,
      Matrix.mulVec_zero]
  · rw [← Matrix.mulVec_mulVec, show Matrix.vecMulVec (V.col k) (W.col k) *ᵥ V.col k =
        V.col k from by
      ext p; rw [Matrix.vecMulVec_mulVec, hWV k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; simp]

/-- **Flexible Bi-Lanczos error-operator identity**:
under `W_j^T V_j = I_j` (`IsBiorthogonalPair V_j W_j`), if
`M \hat{z}_i = M (K - \sigma M)^{-1} v_i + E_i v_i` and
`\hat{x}_i = (K - \sigma M)^{-T} M^T w_i + F_i w_i` for each `i`, then
`(M (K - \sigma M)^{-1} + \mathcal{E}_j) V_j = M \hat{Z}_j` and
`((K - \sigma M)^{-T} M^T + \mathcal{F}_j) W_j = \hat{X}_j`. -/
theorem flex_fac_errorOp_eq {I : Type*} [Fintype I] [DecidableEq I] {j : ℕ}
    (K M : Matrix I I ℝ) (σ : ℝ) (E F : Fin j → Matrix I I ℝ)
    {V W ZHat XHat : Matrix I (Fin j) ℝ} (hVW : Matrix.IsBiorthogonalPair V W)
    (hE : ∀ i : Fin j, M *ᵥ ZHat.col i = (M * (K - σ • M)⁻¹) *ᵥ V.col i + E i *ᵥ V.col i)
    (hF : ∀ i : Fin j, XHat.col i = ((K - σ • M)⁻¹ᵀ * Mᵀ) *ᵥ W.col i + F i *ᵥ W.col i) :
    (M * (K - σ • M)⁻¹ + flexErrorOp E V W) * V = M * ZHat ∧
      ((K - σ • M)⁻¹ᵀ * Mᵀ + flexErrorOp F W V) * W = XHat := by
  have hWV := Matrix.isBiorthogonalPair_comm.mp hVW; refine ⟨?_, ?_⟩
  · ext p i; have hc := congrFun (flexErrorOp_mul_col E hVW i) p
    change ((M * (K - σ • M)⁻¹ + flexErrorOp E V W) * V).col i p = (M * ZHat).col i p
    rw [Matrix.add_mul]
    change ((M * (K - σ • M)⁻¹) *ᵥ V.col i) p + (flexErrorOp E V W * V).col i p =
      (M *ᵥ ZHat.col i) p; rw [hc, hE i, Pi.add_apply]
  · ext p i; have hc := congrFun (flexErrorOp_mul_col F hWV i) p
    change (((K - σ • M)⁻¹ᵀ * Mᵀ + flexErrorOp F W V) * W).col i p = XHat.col i p
    rw [Matrix.add_mul]
    change (((K - σ • M)⁻¹ᵀ * Mᵀ) *ᵥ W.col i) p + (flexErrorOp F W V * W).col i p = XHat.col i p
    rw [hc, hF i, Pi.add_apply]

/-- Shifted reduced coefficient vector
$y_j(\mu) = (I_j + (-\mu + \sigma) \hat{T}_j)^{-1} (\beta e_1)$. -/
noncomputable def inexactSolCoeffs {j : ℕ} [NeZero j]
    (THat : Matrix (Fin j) (Fin j) ℝ) (μ σ β : ℝ) : Fin j → ℝ :=
  (1 + (-μ + σ) • THat)⁻¹ *ᵥ (β • Pi.single 0 1)
/-- Definitional expansion of `inexactSolCoeffs`. -/
theorem inexactSolCoeffs_def {j : ℕ} [NeZero j]
    (THat : Matrix (Fin j) (Fin j) ℝ) (μ σ β : ℝ) :
    inexactSolCoeffs THat μ σ β = (1 + (-μ + σ) • THat)⁻¹ *ᵥ (β • Pi.single 0 1) := rfl
/-- When `1 + (-μ + σ) • THat` is nonsingular, `inexactSolCoeffs` solves
`(1 + (-μ + σ) • THat) *ᵥ y = β • e_0`. -/
theorem one_add_smul_mulVec_inexactSolCoeffs {j : ℕ} [NeZero j]
    {THat : Matrix (Fin j) (Fin j) ℝ} {μ σ : ℝ} (hT : IsUnit (1 + (-μ + σ) • THat)) (β : ℝ) :
    (1 + (-μ + σ) • THat) *ᵥ inexactSolCoeffs THat μ σ β = β • Pi.single 0 1 := by
  rw [inexactSolCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hT), Matrix.one_mulVec]
/-- Lifted approximate companion solution $\hat{u}_j(\mu) = \hat{Z}_j y_j(\mu)$. -/
def inexactApproxUHat {I : Type*} {j : ℕ} (ZHat : Matrix I (Fin j) ℝ) (y : Fin j → ℝ) : I → ℝ :=
  ZHat *ᵥ y
/-- Definitional expansion of `inexactApproxUHat`. -/
theorem inexactApproxUHat_def {I : Type*} {j : ℕ} (ZHat : Matrix I (Fin j) ℝ) (y : Fin j → ℝ) :
    inexactApproxUHat ZHat y = ZHat *ᵥ y := rfl
/-- Projected approximate solution $\tilde{x}_j(\mu) = (\hat{u}_j(\mu))_{1:n}$. -/
def inexactApproxX {d n : ℕ} (hd : 0 < d) (uHat : Fin d × Fin n → ℝ) : Fin n → ℝ :=
  fun s ↦ uHat (⟨0, hd⟩, s)
/-- Definitional expansion of `inexactApproxX`. -/
theorem inexactApproxX_def {d n : ℕ} (hd : 0 < d) (uHat : Fin d × Fin n → ℝ) :
    inexactApproxX hd uHat = fun s ↦ uHat (⟨0, hd⟩, s) := rfl
/-- Post-processing routine `\mathrm{PostProcess}(\hat{T}_j, \hat{Z}_j, \mu, \sigma)`. -/
noncomputable def inexactPostProcess {d n j : ℕ} (hd : 0 < d) [NeZero j]
    (THat : Matrix (Fin j) (Fin j) ℝ) (ZHat : Matrix (Fin d × Fin n) (Fin j) ℝ)
    (μ σ β : ℝ) : Fin n → ℝ :=
  inexactApproxX hd (inexactApproxUHat ZHat (inexactSolCoeffs THat μ σ β))
/-- Definitional expansion of `inexactPostProcess`. -/
theorem inexactPostProcess_def {d n j : ℕ} (hd : 0 < d) [NeZero j]
    (THat : Matrix (Fin j) (Fin j) ℝ) (ZHat : Matrix (Fin d × Fin n) (Fin j) ℝ)
    (μ σ β : ℝ) :
    inexactPostProcess hd THat ZHat μ σ β =
      inexactApproxX hd (inexactApproxUHat ZHat (inexactSolCoeffs THat μ σ β)) := rfl

/-- Single iteration step of the inexact Chebyshev BiCG method, returning
`(v, w, zHat, xHat, αHat, rNext, sNext, βNext, γNext)` given `P1Inv` and `P2Inv`. -/
noncomputable def inexactBiCGStep {I : Type*} [Fintype I]
    (M : Matrix I I ℝ) (P1Inv P2Inv : (I → ℝ) → (I → ℝ))
    (rPrev sPrev vPrev wPrev : I → ℝ) (βPrev γPrev : ℝ) :
    (I → ℝ) × (I → ℝ) × (I → ℝ) × (I → ℝ) × ℝ × (I → ℝ) × (I → ℝ) × ℝ × ℝ :=
  let v := (1 / βPrev) • rPrev; let w := (1 / γPrev) • sPrev
  let zHat := P1Inv v; let xHat := P2Inv (Mᵀ *ᵥ w); let αHat := w ⬝ᵥ (M *ᵥ zHat)
  let rNext := flexPrimalVecRes M zHat v vPrev αHat γPrev
  let sNext := flexDualVecRes xHat w wPrev αHat βPrev; let βNext := ‖WithLp.toLp 2 rNext‖
  (v, w, zHat, xHat, αHat, rNext, sNext, βNext, (sNext ⬝ᵥ rNext) / βNext)

/-- One step of `inexactBiCGStep` satisfies the exact three-term recurrence identities and
normalization equations whenever `βNext ≠ 0`. -/
theorem inexactBiCGStep_spec {I : Type*} [Fintype I]
    (M : Matrix I I ℝ) (P1Inv P2Inv : (I → ℝ) → (I → ℝ))
    (rPrev sPrev vPrev wPrev : I → ℝ) (βPrev γPrev : ℝ) :
    let res := inexactBiCGStep M P1Inv P2Inv rPrev sPrev vPrev wPrev βPrev γPrev
    let v := res.1; let w := res.2.1; let zHat := res.2.2.1; let xHat := res.2.2.2.1
    let αHat := res.2.2.2.2.1; let rNext := res.2.2.2.2.2.1; let sNext := res.2.2.2.2.2.2.1
    let βNext := res.2.2.2.2.2.2.2.1; let γNext := res.2.2.2.2.2.2.2.2
    αHat = w ⬝ᵥ (M *ᵥ zHat) ∧ M *ᵥ zHat = γPrev • vPrev + αHat • v + rNext ∧
      xHat = βPrev • wPrev + αHat • w + sNext ∧
      βNext = ‖WithLp.toLp 2 rNext‖ ∧ (βNext ≠ 0 → γNext = (sNext ⬝ᵥ rNext) / βNext) := by
  dsimp only [inexactBiCGStep, flexPrimalVecRes, flexDualVecRes]
  refine ⟨rfl, ?_, ?_, rfl, fun _ ↦ rfl⟩ <;>
    (ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)

end FlexibleBiLanczos

/-! ### 2. Inner Residuals and Exact vs. Inexact Residual Decomposition -/

section InnerResidualsAndDecomp

/-- Inner preconditioning residual vector $p_i = (K - \sigma M)\hat{z}_i - v_i$. -/
def innerResidual {I : Type*} [Fintype I]
    (K M : Matrix I I ℝ) (σ : ℝ) (zHat v : I → ℝ) : I → ℝ := (K - σ • M) *ᵥ zHat - v
/-- Definitional expansion of `innerResidual`. -/
theorem innerResidual_def {I : Type*} [Fintype I] (K M : Matrix I I ℝ) (σ : ℝ) (zHat v : I → ℝ) :
    innerResidual K M σ zHat v = (K - σ • M) *ᵥ zHat - v := rfl
/-- Matrix of inner preconditioning residuals $P_j = (K - \sigma M)\hat{Z}_j - V_j$. -/
def innerResidualMatrix {I : Type*} [Fintype I] {j : ℕ}
    (K M : Matrix I I ℝ) (σ : ℝ) (ZHat V : Matrix I (Fin j) ℝ) : Matrix I (Fin j) ℝ :=
  (K - σ • M) * ZHat - V
/-- Definitional expansion of `innerResidualMatrix`. -/
theorem innerResidualMatrix_def {I : Type*} [Fintype I] {j : ℕ}
    (K M : Matrix I I ℝ) (σ : ℝ) (ZHat V : Matrix I (Fin j) ℝ) :
    innerResidualMatrix K M σ ZHat V = (K - σ • M) * ZHat - V := rfl
/-- Each column `i` of `innerResidualMatrix K M σ ZHat V` equals `innerResidual` on column `i`. -/
@[simp, grind =]
theorem innerResidualMatrix_col {I : Type*} [Fintype I] {j : ℕ}
    (K M : Matrix I I ℝ) (σ : ℝ) (ZHat V : Matrix I (Fin j) ℝ) (i : Fin j) :
    (innerResidualMatrix K M σ ZHat V).col i = innerResidual K M σ (ZHat.col i) (V.col i) := by
  ext p; rfl

/-- Perturbed preconditioned basis identity $\hat{Z}_j = Z_j + (K - \sigma M)^{-1} P_j$. -/
theorem zHat_eq_add_inv_mul_innerResidualMatrix {I : Type*} [Fintype I] [DecidableEq I] {j : ℕ}
    {K M : Matrix I I ℝ} {σ : ℝ} (hσ : IsUnit (K - σ • M))
    (ZHat Z V : Matrix I (Fin j) ℝ) (hZ : Z = (K - σ • M)⁻¹ * V) :
    ZHat = Z + (K - σ • M)⁻¹ * innerResidualMatrix K M σ ZHat V := by
  rw [innerResidualMatrix_def, Matrix.mul_sub, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hσ), Matrix.one_mul, ← hZ]; abel

/-- Inexact residual vector $r_i^{\mathrm{in}} = \tilde{b} - (K - \mu M)\hat{Z}_i y_i(\mu)$. -/
def inexactResidual {I : Type*} [Fintype I] {j : ℕ} (K M : Matrix I I ℝ) (μ : ℝ) (bTilde : I → ℝ)
    (ZHat : Matrix I (Fin j) ℝ) (y : Fin j → ℝ) : I → ℝ := bTilde - (K - μ • M) *ᵥ (ZHat *ᵥ y)
/-- Definitional expansion of `inexactResidual`. -/
theorem inexactResidual_def {I : Type*} [Fintype I] {j : ℕ} (K M : Matrix I I ℝ) (μ : ℝ)
    (bTilde : I → ℝ) (ZHat : Matrix I (Fin j) ℝ) (y : Fin j → ℝ) :
    inexactResidual K M μ bTilde ZHat y = bTilde - (K - μ • M) *ᵥ (ZHat *ᵥ y) := rfl
/-- Exact residual vector $r_i^{\mathrm{ex}} = (\mu - \sigma)\hat{\beta}_i v_{i+1} (e_i^T y_i)$. -/
def exactResidualFormula {I : Type*} (μ σ βLast : ℝ) (vNext : I → ℝ) (yLast : ℝ) : I → ℝ :=
  ((μ - σ) * βLast * yLast) • vNext
/-- Definitional expansion of `exactResidualFormula`. -/
theorem exactResidualFormula_def {I : Type*} (μ σ βLast : ℝ) (vNext : I → ℝ) (yLast : ℝ) :
    exactResidualFormula μ σ βLast vNext yLast = ((μ - σ) * βLast * yLast) • vNext := rfl

/-- **Exact vs. inexact residual decomposition**:
if `bTilde = β • V.col 0`, `(1 + (-μ + σ) • THat) *ᵥ y = β • e_0`, and the shifted flexible
Krylov relation holds, then `r^{in} = r^{ex} - P *ᵥ y`, where `P = (K - σ M) ZHat - V_first`. -/
theorem inexactResidual_eq_exactResidualFormula_sub_innerResidual {I : Type*} [Fintype I]
    {j : ℕ} [NeZero j] (K M : Matrix I I ℝ) (μ σ β βLast : ℝ) (bTilde : I → ℝ)
    (V : Matrix I (Fin (j + 1)) ℝ) (ZHat : Matrix I (Fin j) ℝ)
    (THat : Matrix (Fin j) (Fin j) ℝ) (y : Fin j → ℝ)
    (hb : bTilde = β • V.col 0) (hy : (1 + (-μ + σ) • THat) *ᵥ y = β • Pi.single 0 1)
    (hrel : V.firstCols + (-μ + σ) • (M * ZHat) =
      V.firstCols * (1 + (-μ + σ) • THat) +
        ((-μ + σ) * βLast) • Matrix.vecMulVec (fun p ↦ V p (Fin.last j))
          (Pi.single ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ 1)) :
    inexactResidual K M μ bTilde ZHat y =
      exactResidualFormula μ σ βLast (V.col (Fin.last j))
        (y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩) -
        innerResidualMatrix K M σ ZHat V.firstCols *ᵥ y := by
  let iLast : Fin j := ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩
  have hKMZ : (K - μ • M) *ᵥ (ZHat *ᵥ y) = V.firstCols *ᵥ y +
      innerResidualMatrix K M σ ZHat V.firstCols *ᵥ y + (-μ + σ) • ((M * ZHat) *ᵥ y) := by
    rw [show K - μ • M = (K - σ • M) + (-μ + σ) • M from by
        ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show (K - σ • M) * ZHat = V.firstCols + innerResidualMatrix K M σ ZHat V.firstCols from by
        rw [innerResidualMatrix_def]; abel, Matrix.add_mulVec]
  have hVrel : (V.firstCols + (-μ + σ) • (M * ZHat)) *ᵥ y =
      bTilde + ((-μ + σ) * βLast * y iLast) • V.col (Fin.last j) := by
    rw [hrel, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.smul_mulVec,
      show V.firstCols *ᵥ (β • Pi.single 0 1) = bTilde from by
        rw [Matrix.mulVec_smul, hb]; congr 1; ext p
        simp [Matrix.mulVec_single, Matrix.firstCols_apply, Matrix.col_apply],
      show Matrix.vecMulVec (fun p ↦ V p (Fin.last j)) (Pi.single iLast 1) *ᵥ y =
          y iLast • V.col (Fin.last j) from by
        ext p; rw [Matrix.vecMulVec_mulVec, dotProduct_comm, dotProduct_single, mul_one,
          op_smul_eq_smul]; rfl, smul_smul, mul_assoc]
  rw [inexactResidual_def, hKMZ, exactResidualFormula_def]
  have hcomb : V.firstCols *ᵥ y + (-μ + σ) • ((M * ZHat) *ᵥ y) =
      bTilde + ((-μ + σ) * βLast * y iLast) • V.col (Fin.last j) := by
    rwa [Matrix.add_mulVec, Matrix.smul_mulVec] at hVrel
  ext p; have hp1 := congrFun hcomb p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hp1 ⊢
  linarith

/-- Corollary of `inexactResidual_eq_exactResidualFormula_sub_innerResidual` directly from
`M * ZHat = V * rectTridiagonal α β γ`. -/
theorem inexactResidual_eq_of_flex_fac {I : Type*} [Fintype I] {j : ℕ} [NeZero j]
    (K M : Matrix I I ℝ) (μ σ β0 : ℝ) (bTilde : I → ℝ)
    (V : Matrix I (Fin (j + 1)) ℝ) (ZHat : Matrix I (Fin j) ℝ) (α β γ : Fin j → ℝ)
    (hb : bTilde = β0 • V.col 0)
    (hT : IsUnit (1 + (-μ + σ) • (Matrix.rectTridiagonal α β γ).topSquare))
    (hflex : M * ZHat = V * Matrix.rectTridiagonal α β γ) :
    let THat := (Matrix.rectTridiagonal α β γ).topSquare
    let y := inexactSolCoeffs THat μ σ β0
    inexactResidual K M μ bTilde ZHat y =
      exactResidualFormula μ σ (β ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩)
        (V.col (Fin.last j)) (y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩) -
        innerResidualMatrix K M σ ZHat V.firstCols *ᵥ y := by
  dsimp only; set THat := (Matrix.rectTridiagonal α β γ).topSquare
  refine inexactResidual_eq_exactResidualFormula_sub_innerResidual K M μ σ β0
    (β ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩) bTilde V ZHat THat
    (inexactSolCoeffs THat μ σ β0) hb (one_add_smul_mulVec_inexactSolCoeffs hT β0) ?_
  rw [shifted_krylov_rel_primal_of_flex_fac M ZHat V (Matrix.rectTridiagonal α β γ) μ σ hflex,
    shifted_krylov_rel_eq_shifted_krylov_rel2]

/-- Euclidean residual discrepancy norm $\delta_i = \|r_i^{\mathrm{in}} - r_i^{\mathrm{ex}}\|_2$. -/
noncomputable def residualDiffNorm {I : Type*} [Fintype I] (rIn rEx : I → ℝ) : ℝ :=
  ‖WithLp.toLp 2 rIn - WithLp.toLp 2 rEx‖
/-- Definitional expansion of `residualDiffNorm`. -/
theorem residualDiffNorm_def {I : Type*} [Fintype I] (rIn rEx : I → ℝ) :
    residualDiffNorm rIn rEx = ‖WithLp.toLp 2 rIn - WithLp.toLp 2 rEx‖ := rfl

/-- Under `rIn = rEx - P *ᵥ y`, we have `‖rIn - rEx‖₂ = ‖P *ᵥ y‖₂`. -/
theorem residualDiffNorm_eq_norm_mulVec_of_eq_sub {I : Type*} [Fintype I] {j : ℕ}
    (P : Matrix I (Fin j) ℝ) (y : Fin j → ℝ) {rIn rEx : I → ℝ} (h : rIn = rEx - P *ᵥ y) :
    residualDiffNorm rIn rEx = ‖WithLp.toLp 2 (P *ᵥ y)‖ := by
  rw [residualDiffNorm_def, h, show WithLp.toLp 2 (rEx - P *ᵥ y) - WithLp.toLp 2 rEx =
    -(WithLp.toLp 2 (P *ᵥ y)) from by apply WithLp.ofLp_injective 2; ext p; simp, norm_neg]

/-- Upper bound `‖rIn - rEx‖₂ ≤ ∑ i, ‖p_i‖₂ * |y_i|` when `rIn = rEx - P *ᵥ y`. -/
theorem residualDiffNorm_le_sum_norm_col_mul_abs {I : Type*} [Fintype I] {j : ℕ}
    (P : Matrix I (Fin j) ℝ) (y : Fin j → ℝ) {rIn rEx : I → ℝ} (h : rIn = rEx - P *ᵥ y) :
    residualDiffNorm rIn rEx ≤ ∑ i : Fin j, ‖WithLp.toLp 2 (P.col i)‖ * |y i| := by
  rw [residualDiffNorm_eq_norm_mulVec_of_eq_sub P y h,
    show WithLp.toLp 2 (P *ᵥ y) = ∑ i : Fin j, y i • WithLp.toLp 2 (P.col i) from by
      apply WithLp.ofLp_injective 2; ext p
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm]]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_comm])

end InnerResidualsAndDecomp

/-! ### 3. Givens QR Factorization and Coefficient Bounds -/

section GivensQRAndCoeffBounds

/-- Planar Givens rotation matrix $\Omega_{r+1}$ acting on rows `r` and `r + 1` of
$\mathbb{R}^j$. -/
def givensStep (j : ℕ) (r : Fin (j - 1)) (c s : ℝ) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.givensMatrix ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ c s
/-- Definitional expansion of `givensStep`. -/
theorem givensStep_def (j : ℕ) (r : Fin (j - 1)) (c s : ℝ) :
    givensStep j r c s = Matrix.givensMatrix ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ c s := rfl
private lemma givensStep_pair_ne {j : ℕ} (r : Fin (j - 1)) :
    (⟨r.1, by omega⟩ : Fin j) ≠ ⟨r.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
/-- When `c ^ 2 + s ^ 2 = 1`, `givensStep j r c s` belongs to `unitaryGroup (Fin j) ℝ`. -/
theorem givensStep_mem_unitaryGroup {j : ℕ} (r : Fin (j - 1)) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    givensStep j r c s ∈ Matrix.unitaryGroup (Fin j) ℝ :=
  Matrix.givensMatrix_mem_unitaryGroup (givensStep_pair_ne r) (by
    simpa [Real.norm_eq_abs, sq_abs] using hcs)
/-- When `c ^ 2 + s ^ 2 = 1`, `givensStep j r c s` has determinant `1`. -/
theorem det_givensStep {j : ℕ} (r : Fin (j - 1)) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (givensStep j r c s).det = 1 :=
  Matrix.det_givensMatrix (givensStep_pair_ne r) (by simpa [Real.norm_eq_abs, sq_abs] using hcs)

private lemma givensMatrix_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    {p q : I} (hpq : p ≠ q) (c s : ℝ) (x : I → ℝ) (i : I) :
    (Matrix.givensMatrix p q c s *ᵥ x) i =
      if i = p then c * x p + s * x q
      else if i = q then -s * x p + c * x q else x i := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase (Finset.univ.erase p) _
      (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
  have hcol0 : ∀ {r : I}, r = p ∨ r = q →
      ∑ k ∈ (Finset.univ.erase p).erase q, Matrix.givensMatrix p q c s r k * x k = 0 := fun hr ↦
    Finset.sum_eq_zero fun k hk ↦ by
      have hk2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hk1 := (Finset.mem_erase.mp hk).1
      rw [Matrix.givensMatrix_apply_of_ne_col hk2 hk1]
      rcases hr with rfl | rfl <;> simp [hk1.symm, hk2.symm]
  by_cases hip : i = p
  · subst hip; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hcol0 (Or.inl rfl), add_zero,
      Matrix.givensMatrix_apply_pp, Matrix.givensMatrix_apply_pq hpq]
  · by_cases hiq : i = q
    · subst hiq; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hip),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hcol0 (Or.inr rfl), add_zero,
        Matrix.givensMatrix_apply_qp hpq, Matrix.givensMatrix_apply_qq hpq]; simp [star_trivial]
    · have hrest : ∑ k ∈ (Finset.univ.erase p).erase q, Matrix.givensMatrix p q c s i k * x k =
          x i := (Finset.sum_eq_single i (fun k _ hki ↦ by
            rw [Matrix.givensMatrix_apply_of_ne_row hip hiq,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hki.symm), zero_mul])
          (fun hi' ↦ absurd (Finset.mem_erase.mpr
            ⟨hiq, Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩⟩) hi')).trans
          (by rw [Matrix.givensMatrix_apply_of_ne_row hip hiq,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul])
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hip), ite_eq_right_iff.mpr (fun h ↦ absurd h hiq),
        Matrix.givensMatrix_apply_of_ne_row hip hiq, Matrix.givensMatrix_apply_of_ne_row hip hiq,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hip), ite_eq_right_iff.mpr (fun h ↦ absurd h hiq),
        zero_mul, zero_mul, zero_add, zero_add, hrest]

private lemma givensStep_mul_apply {j : ℕ} (r : Fin (j - 1)) (c s : ℝ)
    (A : Matrix (Fin j) (Fin j) ℝ) (i k : Fin j) :
    (givensStep j r c s * A) i k =
      if i = ⟨r.1, by omega⟩ then c * A ⟨r.1, by omega⟩ k + s * A ⟨r.1 + 1, by omega⟩ k
      else if i = ⟨r.1 + 1, by omega⟩ then -s * A ⟨r.1, by omega⟩ k + c * A ⟨r.1 + 1, by omega⟩ k
      else A i k := by
  change (givensStep j r c s *ᵥ A.col k) i = _
  rw [givensStep_def, givensMatrix_mulVec (givensStep_pair_ne r)]; rfl

/-- Prefix product of Givens rotations $\Omega_m \cdots \Omega_1$ on $\mathbb{R}^j$. -/
def givensPrefixChain {j : ℕ} (c s : Fin (j - 1) → ℝ) : ℕ → Matrix (Fin j) (Fin j) ℝ
  | 0 => 1
  | m + 1 =>
    if h : m < j - 1 then givensStep j ⟨m, h⟩ (c ⟨m, h⟩) (s ⟨m, h⟩) * givensPrefixChain c s m
    else givensPrefixChain c s m
/-- Full Givens orthogonal factor $Q_{j-1}^T = \Omega_{j-1} \cdots \Omega_1$ in
$\mathbb{R}^{j \times j}$. -/
def givensChain {j : ℕ} (c s : Fin (j - 1) → ℝ) : Matrix (Fin j) (Fin j) ℝ :=
  givensPrefixChain c s (j - 1)
/-- Definitional expansion of `givensChain`. -/
theorem givensChain_def {j : ℕ} (c s : Fin (j - 1) → ℝ) :
    givensChain c s = givensPrefixChain c s (j - 1) := rfl

private lemma givensPrefixChain_congr {j : ℕ} {c₁ s₁ c₂ s₂ : Fin (j - 1) → ℝ} (m : ℕ)
    (hc : ∀ r : Fin (j - 1), r.1 < m → c₁ r = c₂ r)
    (hs : ∀ r : Fin (j - 1), r.1 < m → s₁ r = s₂ r) :
    givensPrefixChain c₁ s₁ m = givensPrefixChain c₂ s₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [givensPrefixChain]; have ihm := ih (fun r hr ↦ hc r (Nat.lt_succ_of_lt hr))
      (fun r hr ↦ hs r (Nat.lt_succ_of_lt hr))
    split_ifs with h
    · rw [ihm, hc ⟨m, h⟩ (Nat.lt_succ_self m), hs ⟨m, h⟩ (Nat.lt_succ_self m)]
    · exact ihm

/-- Every prefix Givens product belongs to `unitaryGroup (Fin j) ℝ` when `c r ^ 2 + s r ^ 2 = 1`. -/
theorem givensPrefixChain_mem_unitaryGroup {j : ℕ} {c s : Fin (j - 1) → ℝ}
    (hcs : ∀ r : Fin (j - 1), c r ^ 2 + s r ^ 2 = 1) (m : ℕ) :
    givensPrefixChain c s m ∈ Matrix.unitaryGroup (Fin j) ℝ := by
  induction m with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    simp only [givensPrefixChain]; split_ifs with h
    · exact Submonoid.mul_mem _ (givensStep_mem_unitaryGroup ⟨m, h⟩ (hcs ⟨m, h⟩)) ih
    · exact ih
/-- `givensChain c s` ($Q_{j-1}^T$) is orthogonal whenever `c r ^ 2 + s r ^ 2 = 1`. -/
theorem givensChain_mem_unitaryGroup {j : ℕ} {c s : Fin (j - 1) → ℝ}
    (hcs : ∀ r : Fin (j - 1), c r ^ 2 + s r ^ 2 = 1) :
    givensChain c s ∈ Matrix.unitaryGroup (Fin j) ℝ :=
  givensPrefixChain_mem_unitaryGroup hcs (j - 1)
/-- `(givensChain c s)ᵀ` ($Q_{j-1}$) is orthogonal whenever `c r ^ 2 + s r ^ 2 = 1`. -/
theorem givensChain_transpose_mem_unitaryGroup {j : ℕ} {c s : Fin (j - 1) → ℝ}
    (hcs : ∀ r : Fin (j - 1), c r ^ 2 + s r ^ 2 = 1) :
    (givensChain c s)ᵀ ∈ Matrix.unitaryGroup (Fin j) ℝ :=
  Unitary.star_mem (givensChain_mem_unitaryGroup hcs)
/-- Determinant of `givensChain c s` equals `1` when `c r ^ 2 + s r ^ 2 = 1`. -/
theorem det_givensChain {j : ℕ} {c s : Fin (j - 1) → ℝ}
    (hcs : ∀ r : Fin (j - 1), c r ^ 2 + s r ^ 2 = 1) : (givensChain c s).det = 1 := by
  suffices ∀ m : ℕ, (givensPrefixChain c s m).det = 1 from this (j - 1)
  intro m; induction m with
  | zero => simp [givensPrefixChain]
  | succ m ih =>
    simp only [givensPrefixChain]; split_ifs with h
    · rw [Matrix.det_mul, det_givensStep ⟨m, h⟩ (hcs ⟨m, h⟩), ih, one_mul]
    · exact ih

/-- Sequential Givens QR reduction state on a `j × j` matrix `H`. -/
noncomputable def givensQRState {j : ℕ} (H : Matrix (Fin j) (Fin j) ℝ) :
    ℕ → Matrix (Fin j) (Fin j) ℝ × (Fin (j - 1) → ℝ) × (Fin (j - 1) → ℝ)
  | 0 => (H, 1, 0)
  | m + 1 =>
    let prev := givensQRState H m
    if h : m < j - 1 then
      let c' := Matrix.givensCos (prev.1 ⟨m, by omega⟩ ⟨m, by omega⟩)
        (prev.1 ⟨m + 1, by omega⟩ ⟨m, by omega⟩)
      let s' := Matrix.givensSin (prev.1 ⟨m, by omega⟩ ⟨m, by omega⟩)
        (prev.1 ⟨m + 1, by omega⟩ ⟨m, by omega⟩)
      (givensStep j ⟨m, h⟩ c' s' * prev.1,
        Function.update prev.2.1 ⟨m, h⟩ c', Function.update prev.2.2 ⟨m, h⟩ s')
    else prev
/-- Canonical Givens cosine parameters extracted from `H`. -/
noncomputable def givensCosOfHessenberg {j : ℕ} (H : Matrix (Fin j) (Fin j) ℝ) :
    Fin (j - 1) → ℝ := (givensQRState H (j - 1)).2.1
/-- Canonical Givens sine parameters extracted from `H`. -/
noncomputable def givensSinOfHessenberg {j : ℕ} (H : Matrix (Fin j) (Fin j) ℝ) :
    Fin (j - 1) → ℝ := (givensQRState H (j - 1)).2.2
/-- Canonical upper-triangular factor $\tilde{R}_j = Q_{j-1}^T H$ produced by Givens QR. -/
noncomputable def givensFactorROfHessenberg {j : ℕ} (H : Matrix (Fin j) (Fin j) ℝ) :
    Matrix (Fin j) (Fin j) ℝ := (givensQRState H (j - 1)).1

private lemma givensQRState_chain_and_unit {j : ℕ} (H : Matrix (Fin j) (Fin j) ℝ) (m : ℕ) :
    (givensQRState H m).1 =
        givensPrefixChain (givensQRState H m).2.1 (givensQRState H m).2.2 m * H ∧
      (∀ r : Fin (j - 1), (givensQRState H m).2.1 r ^ 2 + (givensQRState H m).2.2 r ^ 2 = 1) ∧
      (∀ r : Fin (j - 1), m ≤ r.1 →
        (givensQRState H m).2.1 r = 1 ∧ (givensQRState H m).2.2 r = 0) := by
  induction m with
  | zero => simp [givensQRState, givensPrefixChain]
  | succ m ih =>
    rcases ih with ⟨hA, hunit, hrest⟩; simp only [givensQRState]; split_ifs with h
    · dsimp only; let r0 : Fin j := ⟨m, by omega⟩; let r1 : Fin j := ⟨m + 1, by omega⟩
      set c' := Matrix.givensCos ((givensQRState H m).1 r0 r0) ((givensQRState H m).1 r1 r0)
      set s' := Matrix.givensSin ((givensQRState H m).1 r0 r0) ((givensQRState H m).1 r1 r0)
      have hcongr := givensPrefixChain_congr m
        (fun r hr ↦ Function.update_of_ne (Fin.ne_of_lt (show r < ⟨m, h⟩ from hr)) c'
          (givensQRState H m).2.1)
        (fun r hr ↦ Function.update_of_ne (Fin.ne_of_lt (show r < ⟨m, h⟩ from hr)) s'
          (givensQRState H m).2.2)
      refine ⟨by simp only [givensPrefixChain, h, ↓reduceDIte, Function.update_self, hcongr,
          Matrix.mul_assoc, ← hA], fun r ↦ ?_, fun r hr ↦ ?_⟩
      · by_cases hr : r = ⟨m, h⟩
        · subst hr; simp only [Function.update_self]; simpa [Real.norm_eq_abs, sq_abs] using
            Matrix.norm_sq_givensCos_add_norm_sq_givensSin
              ((givensQRState H m).1 r0 r0) ((givensQRState H m).1 r1 r0)
        · rw [Function.update_of_ne hr, Function.update_of_ne hr]; exact hunit r
      · have hne : r ≠ ⟨m, h⟩ := Fin.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hr)
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
        exact hrest r (Nat.le_of_succ_le hr)
    · exact ⟨by rw [hA, givensPrefixChain, dite_eq_right_iff.mpr (fun h' ↦ absurd h' h)],
        hunit, fun r hr ↦ hrest r (Nat.le_of_succ_le hr)⟩

private lemma givensQRState_hessenberg_and_zero {j : ℕ} {H : Matrix (Fin j) (Fin j) ℝ}
    (hH : H.IsUpperHessenberg) (m : ℕ) :
    (givensQRState H m).1.IsUpperHessenberg ∧
      ∀ (i k : Fin j), k.1 < m → k.1 < i.1 → (givensQRState H m).1 i k = 0 := by
  induction m with
  | zero => exact ⟨hH, fun i k hk _ ↦ absurd hk (Nat.not_lt_zero k.1)⟩
  | succ m ih =>
    rcases ih with ⟨hHess, hZero⟩; simp only [givensQRState]; split_ifs with h
    · dsimp only; let r0 : Fin j := ⟨m, by omega⟩; let r1 : Fin j := ⟨m + 1, by omega⟩
      set A := (givensQRState H m).1; set c' := Matrix.givensCos (A r0 r0) (A r1 r0)
      set s' := Matrix.givensSin (A r0 r0) (A r1 r0)
      refine ⟨Matrix.isUpperHessenberg_fin_iff.mpr fun i k hki ↦ by
        rw [givensStep_mul_apply]; split_ifs with h0 h1
        · subst h0; rw [(Matrix.isUpperHessenberg_fin_iff.mp hHess) r0 k hki,
            (Matrix.isUpperHessenberg_fin_iff.mp hHess) r1 k (by simp only [r1] at hki ⊢; omega),
            mul_zero, mul_zero, add_zero]
        · subst h1; have hk_lt : k.1 < m := by simp only at hki; omega
          rw [hZero r0 k hk_lt (by simp only [r0]; exact hk_lt),
            hZero r1 k hk_lt (by simp only [r1]; omega), mul_zero, mul_zero, add_zero]
        · exact (Matrix.isUpperHessenberg_fin_iff.mp hHess) i k hki,
        fun i k hkm hki ↦ ?_⟩
      by_cases hkm' : k.1 < m
      · rw [givensStep_mul_apply]; split_ifs with h0 h1
        · subst h0; rw [hZero r0 k hkm' (by simp only [r0]; exact hkm'),
            hZero r1 k hkm' (by simp only [r1]; omega), mul_zero, mul_zero, add_zero]
        · subst h1; rw [hZero r0 k hkm' (by simp only [r0]; exact hkm'),
            hZero r1 k hkm' (by simp only [r1]; omega), mul_zero, mul_zero, add_zero]
        · exact hZero i k hkm' hki
      · have hkr0 : k = r0 := Fin.ext (by dsimp [r0]; omega); subst hkr0
        rw [givensStep_mul_apply]; split_ifs with h0 h1
        · exfalso; subst h0; exact Nat.lt_irrefl _ hki
        · subst h1; simpa [c', s', star_trivial] using
            Matrix.neg_star_givensSin_mul_add_star_givensCos_mul (A r0 r0) (A r1 r0)
        · have hne : i.1 ≠ r1.1 := fun heq ↦ h1 (Fin.ext heq); have hr1 : r1.1 = m + 1 := rfl
          rw [hr1] at hne
          exact (Matrix.isUpperHessenberg_fin_iff.mp hHess) i r0 (by change m + 1 < i.1; omega)
    · exact ⟨hHess, fun i k hk hki ↦ hZero i k (by omega) hki⟩

/-- Canonical Givens parameters satisfy `c r ^ 2 + s r ^ 2 = 1`. -/
theorem givensCos_sq_add_givensSin_sq_of_Hessenberg {j : ℕ} (H : Matrix (Fin j) (Fin j) ℝ)
    (r : Fin (j - 1)) :
    givensCosOfHessenberg H r ^ 2 + givensSinOfHessenberg H r ^ 2 = 1 :=
  (givensQRState_chain_and_unit H (j - 1)).2.1 r
/-- Canonical Givens QR equation `givensChain c s * H = givensFactorROfHessenberg H`. -/
theorem givensChain_mul_eq_givensFactorROfHessenberg {j : ℕ} (H : Matrix (Fin j) (Fin j) ℝ) :
    givensChain (givensCosOfHessenberg H) (givensSinOfHessenberg H) * H =
      givensFactorROfHessenberg H :=
  (givensQRState_chain_and_unit H (j - 1)).1.symm
/-- For any upper Hessenberg matrix `H`, `givensFactorROfHessenberg H` is upper triangular. -/
theorem isUpperTriangular_givensFactorROfHessenberg {j : ℕ}
    {H : Matrix (Fin j) (Fin j) ℝ} (hH : H.IsUpperHessenberg) :
    (givensFactorROfHessenberg H).IsUpperTriangular := fun i k hki ↦
  (givensQRState_hessenberg_and_zero hH (j - 1)).2 i k
    (by have := i.isLt; have : k.1 < i.1 := hki; omega) hki

/-- **Existence of Givens QR factorization** for any upper Hessenberg matrix `H`:
there exist `(c, s)` with `c r ^ 2 + s r ^ 2 = 1` and upper-triangular `RTilde` such that
`H = (givensChain c s)ᵀ * RTilde` (equivalently `givensChain c s * H = RTilde`). -/
theorem exists_givensQR_of_isUpperHessenberg {j : ℕ}
    {H : Matrix (Fin j) (Fin j) ℝ} (hH : H.IsUpperHessenberg) :
    ∃ (c s : Fin (j - 1) → ℝ) (RTilde : Matrix (Fin j) (Fin j) ℝ),
      (∀ r : Fin (j - 1), c r ^ 2 + s r ^ 2 = 1) ∧ RTilde.IsUpperTriangular ∧
        givensChain c s * H = RTilde ∧ H = (givensChain c s)ᵀ * RTilde := by
  refine ⟨givensCosOfHessenberg H, givensSinOfHessenberg H, givensFactorROfHessenberg H,
    givensCos_sq_add_givensSin_sq_of_Hessenberg H, isUpperTriangular_givensFactorROfHessenberg hH,
    givensChain_mul_eq_givensFactorROfHessenberg H, ?_⟩
  have hQTQ : (givensChain (givensCosOfHessenberg H) (givensSinOfHessenberg H))ᵀ *
      givensChain (givensCosOfHessenberg H) (givensSinOfHessenberg H) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp
      (givensChain_mem_unitaryGroup (givensCos_sq_add_givensSin_sq_of_Hessenberg H))
  rw [← givensChain_mul_eq_givensFactorROfHessenberg H, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]

/-- The shifted matrix `1 + (-μ + σ) • THat` is upper Hessenberg for any tridiagonal `THat`. -/
theorem isUpperHessenberg_one_add_smul_topSquare_rectTridiagonal {j : ℕ}
    (μ σ : ℝ) (α β γ : Fin j → ℝ) :
    (1 + (-μ + σ) • (Matrix.rectTridiagonal α β γ).topSquare).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff]; intro i k hki
  have h0 : (Matrix.rectTridiagonal α β γ).topSquare i k = 0 := by
    rw [Matrix.topSquare_apply]
    exact Matrix.rectTridiagonal_apply_of_off_tridiag α β γ (Or.inl (by simpa using hki))
  have hne : i ≠ k := Fin.ne_of_gt (Fin.lt_def.mpr (by omega))
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hne, ↓reduceIte,
    h0, mul_zero, add_zero]

/-- Rectangular Givens factorization of the first `m` columns of `(m + 1) × (m + 1)` matrix
`bmT`: `bmT.firstCols = (givensChain c s)ᵀ * RTilde.firstCols`, with zero bottom row. -/
theorem firstCols_eq_givens_mul_of_isUpperTriangular {m : ℕ}
    {c s : Fin m → ℝ} (hcs : ∀ r : Fin m, c r ^ 2 + s r ^ 2 = 1)
    {bmT RTilde : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hRTri : RTilde.IsUpperTriangular)
    (hQR : givensChain (j := m + 1) c s * bmT = RTilde) :
    bmT.firstCols = (givensChain (j := m + 1) c s)ᵀ * RTilde.firstCols ∧
      ∀ k : Fin m, RTilde.firstCols (Fin.last m) k = 0 := by
  have hQTQ : (givensChain (j := m + 1) c s)ᵀ * givensChain (j := m + 1) c s = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp
      (givensChain_mem_unitaryGroup (j := m + 1) hcs)
  have hbmT : bmT = (givensChain (j := m + 1) c s)ᵀ * RTilde := by
    rw [← hQR, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
  refine ⟨?_, fun k ↦ by rw [Matrix.firstCols_apply]; exact hRTri (Fin.castSucc_lt_last k)⟩
  ext i k; simp only [Matrix.firstCols_apply, Matrix.mul_apply]; rw [hbmT, Matrix.mul_apply]

/-- Transformed Givens right-hand side vector $\hat{g}_j = Q_{j-1}^T (\beta e_1)$. -/
def givensRhs {j : ℕ} [NeZero j] (c s : Fin (j - 1) → ℝ) (β : ℝ) : Fin j → ℝ :=
  givensChain c s *ᵥ (β • Pi.single 0 1)
/-- Definitional expansion of `givensRhs`. -/
theorem givensRhs_def {j : ℕ} [NeZero j] (c s : Fin (j - 1) → ℝ) (β : ℝ) :
    givensRhs c s β = givensChain c s *ᵥ (β • Pi.single 0 1) := rfl

private lemma givensPrefixChain_mulVec_single_zero {j : ℕ} [NeZero j]
    (c s : Fin (j - 1) → ℝ) (β : ℝ) {m : ℕ} (hm : m ≤ j - 1) :
    (∀ k : Fin j, m < k.1 → (givensPrefixChain c s m *ᵥ (β • Pi.single 0 1)) k = 0) ∧
      ((givensPrefixChain c s m *ᵥ (β • Pi.single 0 1))
          ⟨m, Nat.lt_of_le_of_lt hm (Nat.sub_lt (NeZero.pos j) Nat.one_pos)⟩ =
        (-1 : ℝ) ^ m * (∏ r ∈ Finset.univ.filter (fun r : Fin (j - 1) ↦ r.1 < m), s r) * β) ∧
      (∀ (k : Fin j) (hk : k.1 < m),
        (givensPrefixChain c s m *ᵥ (β • Pi.single 0 1)) k =
          (-1 : ℝ) ^ k.1 * c ⟨k.1, lt_of_lt_of_le hk hm⟩ *
            (∏ r ∈ Finset.univ.filter (fun r : Fin (j - 1) ↦ r.1 < k.1), s r) * β) := by
  have hj := NeZero.pos j; induction m with
  | zero =>
    refine ⟨fun k hk ↦ by simp [givensPrefixChain, Fin.ne_of_gt (show (0 : Fin j) < k from hk)],
      ?_, fun k hk ↦ absurd hk (Nat.not_lt_zero k.1)⟩
    simp [givensPrefixChain, show (⟨0, Nat.lt_of_le_of_lt hm (Nat.sub_lt hj Nat.one_pos)⟩ :
      Fin j) = 0 from Fin.ext rfl]
  | succ m ih =>
    rcases ih (Nat.le_of_succ_le hm) with ⟨hgt, heq, hlt⟩; have hm_lt : m < j - 1 := hm
    set v := givensPrefixChain c s m *ᵥ (β • Pi.single 0 1)
    set r0 : Fin j := ⟨m, by omega⟩; set r1 : Fin j := ⟨m + 1, by omega⟩
    have hstep (k : Fin j) : (givensPrefixChain c s (m + 1) *ᵥ (β • Pi.single 0 1)) k =
        (givensStep j ⟨m, hm_lt⟩ (c ⟨m, hm_lt⟩) (s ⟨m, hm_lt⟩) *ᵥ v) k := by
      rw [givensPrefixChain, dite_eq_left_of_eq_true (eq_true hm_lt), ← Matrix.mulVec_mulVec]
    have hv1 : v r1 = 0 := hgt r1 (by simp [r1])
    have hprod_succ :
        (∏ r ∈ Finset.univ.filter (fun r : Fin (j - 1) ↦ r.1 < m + 1), s r) =
          s ⟨m, hm_lt⟩ * ∏ r ∈ Finset.univ.filter (fun r : Fin (j - 1) ↦ r.1 < m), s r := by
      rw [show (Finset.univ.filter fun r : Fin (j - 1) ↦ r.1 < m + 1) =
          insert ⟨m, hm_lt⟩ (Finset.univ.filter fun r : Fin (j - 1) ↦ r.1 < m) from by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega, Finset.prod_insert (by simp)]
    have hr0 : r0.1 = m := rfl; have hr1 : r1.1 = m + 1 := rfl
    refine ⟨fun k hk ↦ ?_, ?_, fun k hk ↦ ?_⟩
    · rw [hstep, givensStep_def, givensMatrix_mulVec (givensStep_pair_ne ⟨m, hm_lt⟩),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.ne_of_gt (Fin.lt_def.mpr (by
          rw [hr0]; omega)))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.ne_of_gt (Fin.lt_def.mpr (by
          rw [hr1]; omega))))]; exact hgt k (by omega)
    · rw [hstep, givensStep_def, givensMatrix_mulVec (givensStep_pair_ne ⟨m, hm_lt⟩),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (givensStep_pair_ne ⟨m, hm_lt⟩).symm),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), heq, hv1, hprod_succ, pow_succ]; ring
    · rw [hstep, givensStep_def, givensMatrix_mulVec (givensStep_pair_ne ⟨m, hm_lt⟩)]
      by_cases hkm : k.1 = m
      · have hkr0 : k = r0 := Fin.ext hkm; subst hkr0
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), heq, hv1,
          (Fin.ext hkm : (⟨r0.1, lt_of_lt_of_le hk hm⟩ : Fin (j - 1)) = ⟨m, hm_lt⟩)]; ring
      · have hk_lt_m : k.1 < m := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.ne_of_lt (Fin.lt_def.mpr (by
              rw [hr0]; exact hk_lt_m)))),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.ne_of_lt (Fin.lt_def.mpr (by
              rw [hr1]; omega))))]; exact hlt k hk_lt_m

/-- Entry formula for `givensRhs` at indices `k.1 < j - 1`. -/
theorem givensRhs_apply_lt {j : ℕ} [NeZero j] (c s : Fin (j - 1) → ℝ) (β : ℝ)
    {k : Fin j} (hk : k.1 < j - 1) :
    givensRhs c s β k = (-1 : ℝ) ^ k.1 * c ⟨k.1, hk⟩ *
      (∏ r ∈ Finset.univ.filter (fun r : Fin (j - 1) ↦ r.1 < k.1), s r) * β :=
  (givensPrefixChain_mulVec_single_zero c s β le_rfl).2.2 k hk
/-- Entry formula for `givensRhs` at the last index `⟨j - 1, _⟩`. -/
theorem givensRhs_apply_last {j : ℕ} [NeZero j] (c s : Fin (j - 1) → ℝ) (β : ℝ) :
    givensRhs c s β ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩ =
      (-1 : ℝ) ^ (j - 1) * (∏ r : Fin (j - 1), s r) * β := by
  rw [givensRhs_def, givensChain_def, (givensPrefixChain_mulVec_single_zero c s β le_rfl).2.1,
    show (Finset.univ.filter fun r : Fin (j - 1) ↦ r.1 < j - 1) = Finset.univ from by ext r; simp]

/-- Givens scaling factor $\Delta_i = |\beta \prod_{r < i} s_r|$. -/
def deltaK {j : ℕ} (β : ℝ) (s : Fin (j - 1) → ℝ) (i : Fin j) : ℝ :=
  |β * ∏ r ∈ Finset.univ.filter (fun r : Fin (j - 1) ↦ r.1 < i.1), s r|
/-- Definitional expansion of `deltaK`. -/
theorem deltaK_def {j : ℕ} (β : ℝ) (s : Fin (j - 1) → ℝ) (i : Fin j) :
    deltaK β s i = |β * ∏ r ∈ Finset.univ.filter (fun r : Fin (j - 1) ↦ r.1 < i.1), s r| := rfl
/-- At `i = 0`, `deltaK β s 0 = |β|`. -/
@[simp, grind =]
theorem deltaK_zero {j : ℕ} [NeZero j] (β : ℝ) (s : Fin (j - 1) → ℝ) :
    deltaK β s 0 = |β| := by simp [deltaK_def]

/-- Tail sum-of-squares identity $\|(\hat{g}_j)_{i:j}\|_2^2 = \Delta_i^2$ when
$c_r^2 + s_r^2 = 1$ for all $r$. -/
theorem sum_givensRhs_sq_ge {j : ℕ} [NeZero j] {c s : Fin (j - 1) → ℝ}
    (hcs : ∀ r : Fin (j - 1), c r ^ 2 + s r ^ 2 = 1) (β : ℝ) (i : Fin j) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin j ↦ i ≤ k), givensRhs c s β k ^ 2 = deltaK β s i ^ 2 := by
  have hj := NeZero.pos j
  suffices ∀ (d : ℕ) (i : Fin j), d = j - 1 - i.1 →
      ∑ k ∈ Finset.univ.filter (fun k : Fin j ↦ i ≤ k), givensRhs c s β k ^ 2 = deltaK β s i ^ 2
    from this (j - 1 - i.1) i rfl
  intro d; induction d with
  | zero =>
    intro i hd; let iLast : Fin j := ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩
    have hi : i = iLast := Fin.ext (by have := i.isLt; simp only [iLast]; omega)
    subst hi; rw [show (Finset.univ.filter fun k : Fin j ↦ iLast ≤ k) = {iLast} from by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff, iLast]; have := k.isLt; omega,
      Finset.sum_singleton, givensRhs_apply_last, deltaK_def,
      show (Finset.univ.filter fun r : Fin (j - 1) ↦ r.1 < iLast.1) = Finset.univ from by
        ext r; simp [iLast], sq_abs]
    simp [mul_pow, ← pow_mul, mul_comm (j - 1) 2]; ring
  | succ d ih =>
    intro i hd; have hi_lt : i.1 < j - 1 := by have := i.isLt; omega
    let iNext : Fin j := ⟨i.1 + 1, by omega⟩
    rw [show (Finset.univ.filter fun k : Fin j ↦ i ≤ k) =
        insert i (Finset.univ.filter fun k : Fin j ↦ iNext ≤ k) from by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, iNext]; omega, Finset.sum_insert (by simp [iNext, Fin.le_def]),
      ih iNext (by simp only [iNext]; omega), givensRhs_apply_lt c s β hi_lt,
      deltaK_def, deltaK_def, sq_abs, sq_abs,
      show (∏ r ∈ Finset.univ.filter (fun r : Fin (j - 1) ↦ r.1 < iNext.1), s r) =
          s ⟨i.1, hi_lt⟩ * ∏ r ∈ Finset.univ.filter (fun r : Fin (j - 1) ↦ r.1 < i.1), s r from
        by rw [show (Finset.univ.filter fun r : Fin (j - 1) ↦ r.1 < iNext.1) =
            insert ⟨i.1, hi_lt⟩ (Finset.univ.filter fun r : Fin (j - 1) ↦ r.1 < i.1) from by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, iNext]; omega, Finset.prod_insert (by simp)]]
    set P := ∏ r ∈ Finset.univ.filter (fun r : Fin (j - 1) ↦ r.1 < i.1), s r
    calc ((-1 : ℝ) ^ i.1 * c ⟨i.1, hi_lt⟩ * P * β) ^ 2 + (β * (s ⟨i.1, hi_lt⟩ * P)) ^ 2
        = (c ⟨i.1, hi_lt⟩ ^ 2 + s ⟨i.1, hi_lt⟩ ^ 2) * (β * P) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm i.1 2, pow_mul]; norm_num; ring
      _ = (β * P) ^ 2 := by rw [hcs ⟨i.1, hi_lt⟩, one_mul]

/-- Tail norm identity $\|(\hat{g}_j)_{i:j}\|_2 = \Delta_i$. -/
theorem givensTailNormBound {j : ℕ} [NeZero j] {c s : Fin (j - 1) → ℝ}
    (hcs : ∀ r : Fin (j - 1), c r ^ 2 + s r ^ 2 = 1) (β : ℝ) (i : Fin j) :
    Real.sqrt (∑ k ∈ Finset.univ.filter (fun k : Fin j ↦ i ≤ k), givensRhs c s β k ^ 2) =
      deltaK β s i := by rw [sum_givensRhs_sq_ge hcs β i, deltaK_def, Real.sqrt_sq (abs_nonneg _)]

private lemma givensChain_unit_props {j : ℕ} {c s : Fin (j - 1) → ℝ}
    (hcs : ∀ r : Fin (j - 1), c r ^ 2 + s r ^ 2 = 1) :
    givensChain c s * (givensChain c s)ᵀ = 1 ∧ IsUnit (givensChain c s) := by
  have hQQT : givensChain c s * (givensChain c s)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (givensChain_mem_unitaryGroup hcs)
  have hQTQ : (givensChain c s)ᵀ * givensChain c s = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (givensChain_mem_unitaryGroup hcs)
  exact ⟨hQQT, ⟨⟨givensChain c s, (givensChain c s)ᵀ, hQQT, hQTQ⟩, rfl⟩⟩

/-- **Componentwise bound on $y_j(\mu)$ via Givens QR and singular values**:
if `bmT = 1 + (-μ + σ) • THat` is invertible and `givensChain c s * bmT = RTilde` is upper
triangular with `c r ^ 2 + s r ^ 2 = 1`, then for every `i : Fin j`,
`|inexactSolCoeffs THat μ σ β i| ≤ ((bmT.toEuclideanLin).singularValues (j - 1))⁻¹ * Δ_i`. -/
theorem abs_inexactSolCoeffs_le_inv_singularValues {j : ℕ} [NeZero j]
    {THat : Matrix (Fin j) (Fin j) ℝ} {μ σ β : ℝ} (hT : IsUnit (1 + (-μ + σ) • THat))
    {c s : Fin (j - 1) → ℝ} (hcs : ∀ r : Fin (j - 1), c r ^ 2 + s r ^ 2 = 1)
    {RTilde : Matrix (Fin j) (Fin j) ℝ} (hRTri : RTilde.IsUpperTriangular)
    (hQR : givensChain c s * (1 + (-μ + σ) • THat) = RTilde) (i : Fin j) :
    |inexactSolCoeffs THat μ σ β i| ≤
      (((1 + (-μ + σ) • THat).toEuclideanLin).singularValues (j - 1))⁻¹ * deltaK β s i := by
  set bmT := 1 + (-μ + σ) • THat; set y := inexactSolCoeffs THat μ σ β
  rcases givensChain_unit_props hcs with ⟨hQQT, hQT_inv⟩
  have hQTunit := givensChain_transpose_mem_unitaryGroup hcs
  have hRT_det : IsUnit RTilde.det := (Matrix.isUnit_iff_isUnit_det _).mp (hQR ▸ hQT_inv.mul hT)
  have hbmT_det : IsUnit bmT.det := (Matrix.isUnit_iff_isUnit_det _).mp hT
  let _ : Invertible RTilde := Matrix.invertibleOfIsUnitDet RTilde hRT_det
  have hRT_inv_tri : RTilde⁻¹.IsUpperTriangular :=
    Matrix.blockTriangular_inv_of_blockTriangular hRTri
  have hy_eq : y = RTilde⁻¹ *ᵥ givensRhs c s β := by
    rw [← show RTilde *ᵥ y = givensRhs c s β from by
        rw [← hQR, ← Matrix.mulVec_mulVec, one_add_smul_mulVec_inexactSolCoeffs hT β,
          givensRhs_def],
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hRT_det, Matrix.one_mulVec]
  let u : EuclideanSpace ℝ (Fin j) := WithLp.toLp 2 (fun k : Fin j ↦ RTilde⁻¹ i k)
  let v : EuclideanSpace ℝ (Fin j) :=
    WithLp.toLp 2 (fun k : Fin j ↦ if i ≤ k then givensRhs c s β k else 0)
  have hy_inner : y i = ⟪u, v⟫_ℝ := by
    conv_lhs => rw [hy_eq]
    rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : i ≤ k
    · simp [u, v, hik, mul_comm]
    · simp [u, v, hik, hRT_inv_tri (lt_of_not_ge hik)]
  have hnorm_v : ‖v‖ = deltaK β s i := by
    rw [EuclideanSpace.norm_eq, show (∑ k : Fin j, ‖v k‖ ^ 2) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin j ↦ i ≤ k), givensRhs c s β k ^ 2 from by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin j ↦ i ≤ k)
        (fun k : Fin j ↦ ‖v k‖ ^ 2), show ∑ k ∈ Finset.univ.filter (fun k : Fin j ↦ ¬i ≤ k),
          ‖v k‖ ^ 2 = 0 from Finset.sum_eq_zero fun k hk ↦ by simp [v, (Finset.mem_filter.mp hk).2],
        add_zero]; exact Finset.sum_congr rfl fun k hk ↦ by
        simp [v, (Finset.mem_filter.mp hk).2, Real.norm_eq_abs, sq_abs],
      givensTailNormBound hcs β i]
  have hnorm_u : ‖u‖ ≤ ‖RTilde⁻¹‖ := by
    have hu_eq : (EuclideanSpace.equiv (Fin j) ℝ).symm
        ((RTilde⁻¹)ᵀ *ᵥ (EuclideanSpace.single i 1).ofLp) = u := by
      apply WithLp.ofLp_injective 2; ext k; simp [u, Matrix.mulVec_single]
    have hle := (RTilde⁻¹)ᵀ.l2_opNorm_mulVec (EuclideanSpace.single i 1)
    rw [hu_eq, show ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin j))‖ = 1 by
      simp [EuclideanSpace.single, PiLp.norm_single], mul_one] at hle
    exact hle.trans_eq (by change ‖star (RTilde⁻¹)‖ = ‖RTilde⁻¹‖; exact norm_star _)
  have hnorm_RT_inv : ‖RTilde⁻¹‖ = ((bmT.toEuclideanLin).singularValues (j - 1))⁻¹ := by
    let QT : Matrix.unitaryGroup (Fin j) ℝ := ⟨(givensChain c s)ᵀ, hQTunit⟩
    have hinv_eq : RTilde⁻¹ = bmT⁻¹ * (QT : Matrix (Fin j) (Fin j) ℝ) :=
      Matrix.inv_eq_right_inv <| by
        calc RTilde * (bmT⁻¹ * (QT : Matrix (Fin j) (Fin j) ℝ))
            = givensChain c s * (bmT * bmT⁻¹) * (givensChain c s)ᵀ := by
                rw [← hQR]; simp only [Matrix.mul_assoc, QT]
          _ = 1 := by rw [Matrix.mul_nonsing_inv _ hbmT_det, Matrix.mul_one, hQQT]
    rw [hinv_eq, CStarRing.norm_mul_coe_unitary]
    exact Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hT
  calc |y i| ≤ ‖u‖ * ‖v‖ := hy_inner ▸ abs_real_inner_le_norm u v
    _ = ‖u‖ * deltaK β s i := by rw [hnorm_v]
    _ ≤ ‖RTilde⁻¹‖ * deltaK β s i := mul_le_mul_of_nonneg_right hnorm_u (abs_nonneg _)
    _ = ((bmT.toEuclideanLin).singularValues (j - 1))⁻¹ * deltaK β s i := by rw [hnorm_RT_inv]

/-- Exact residual norm formula at iteration `j`:
when `‖v_{j+1}‖₂ = 1` and `RTilde_{j-1, j-1} ≠ 0`,
`‖r_j^{ex}‖₂ = (|(-μ + σ) * βLast| / |RTilde_{j-1, j-1}|) * deltaK β s ⟨j - 1, _⟩`. -/
theorem norm_exactResidualFormula_last_eq {I : Type*} [Fintype I] {j : ℕ} [NeZero j]
    {THat : Matrix (Fin j) (Fin j) ℝ} {μ σ β βLast : ℝ} (hT : IsUnit (1 + (-μ + σ) • THat))
    {c s : Fin (j - 1) → ℝ} (hcs : ∀ r : Fin (j - 1), c r ^ 2 + s r ^ 2 = 1)
    {RTilde : Matrix (Fin j) (Fin j) ℝ} (hRTri : RTilde.IsUpperTriangular)
    (hQR : givensChain c s * (1 + (-μ + σ) • THat) = RTilde)
    {vNext : I → ℝ} (hv : ‖WithLp.toLp 2 vNext‖ = 1) :
    let iLast : Fin j := ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩
    let y := inexactSolCoeffs THat μ σ β
    ‖WithLp.toLp 2 (exactResidualFormula μ σ βLast vNext (y iLast))‖ =
      (|(-μ + σ) * βLast| / |RTilde iLast iLast|) * deltaK β s iLast := by
  dsimp only; set iLast : Fin j := ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩
  set y := inexactSolCoeffs THat μ σ β
  have hRT_det : IsUnit RTilde.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hQR ▸ (givensChain_unit_props hcs).2.mul hT)
  have hdiag_ne : RTilde iLast iLast ≠ 0 := fun h0 ↦ hRT_det.ne_zero <| by
    rw [Matrix.det_of_isUpperTriangular hRTri]; exact Finset.prod_eq_zero (Finset.mem_univ iLast) h0
  have hrow : RTilde iLast iLast * y iLast = givensRhs c s β iLast := by
    have hRTy : (RTilde *ᵥ y) iLast = givensRhs c s β iLast := by
      rw [← hQR, ← Matrix.mulVec_mulVec, one_add_smul_mulVec_inexactSolCoeffs hT β, givensRhs_def]
    rw [Matrix.mulVec, dotProduct] at hRTy
    rwa [Finset.sum_eq_single iLast (fun k _ hki ↦ by
        rw [hRTri (lt_of_le_of_ne (Fin.le_def.mpr (by
          change k.1 ≤ j - 1; have := k.isLt; omega)) hki), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ iLast) h)] at hRTy
  have hy_abs : |y iLast| = deltaK β s iLast / |RTilde iLast iLast| := by
    have heq := congrArg abs hrow
    rw [abs_mul, show |givensRhs c s β iLast| = deltaK β s iLast from by
      rw [givensRhs_apply_last, deltaK_def, show (Finset.univ.filter fun r : Fin (j - 1) ↦
        r.1 < iLast.1) = Finset.univ from by ext r; simp [iLast], abs_mul, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, mul_comm, abs_mul]] at heq
    exact eq_div_of_mul_eq (abs_ne_zero.mpr hdiag_ne) (by linarith)
  rw [show WithLp.toLp 2 (exactResidualFormula μ σ βLast vNext (y iLast)) =
      ((μ - σ) * βLast * y iLast) • WithLp.toLp 2 vNext from rfl, norm_smul, Real.norm_eq_abs,
    hv, mul_one, abs_mul, abs_mul, hy_abs,
    show |μ - σ| = |-μ + σ| by rw [← abs_neg]; congr 1; ring, ← abs_mul]; ring

end GivensQRAndCoeffBounds

/-! ### 4. Repaired Convergence Bound (Theorem 8.4) and Largest-Singular-Value Counterexample -/

section ConvTheoremRepairedAndCounterexample

/-- **Repaired inner-residual convergence bound (Theorem 8.4)**: using the smallest singular value
$\sigma_{\min}(\mathbf{T}_j) = \sigma_{j-1}(\mathbf{T}_j)$ instead of the largest singular value,
if every inner preconditioning residual satisfies
$\|p_i\|_2 \le \frac{1}{j}\frac{\sigma_{\min}(\mathbf{T}_j)}{\Delta_i}\varepsilon$, then both
$\|r_j^{\mathrm{in}} - r_j^{\mathrm{app}}\|_2 \le \varepsilon$ and
$\|r_j^{\mathrm{in}}\|_2 \le \|r_j^{\mathrm{app}}\|_2 + \varepsilon$. -/
theorem conv_theorem_repaired {I : Type*} [Fintype I] {j : ℕ} [NeZero j]
    (K M : Matrix I I ℝ) (μ σ β ε : ℝ) (hε : 0 ≤ ε) (bTilde : I → ℝ)
    (V : Matrix I (Fin (j + 1)) ℝ) (ZHat : Matrix I (Fin j) ℝ) (α βHat γ : Fin j → ℝ)
    (hb : bTilde = β • V.col 0)
    (hT : IsUnit (1 + (-μ + σ) • (Matrix.rectTridiagonal α βHat γ).topSquare))
    (hflex : M * ZHat = V * Matrix.rectTridiagonal α βHat γ)
    (c s : Fin (j - 1) → ℝ) (hcs : ∀ r : Fin (j - 1), c r ^ 2 + s r ^ 2 = 1)
    {RTilde : Matrix (Fin j) (Fin j) ℝ} (hRTri : RTilde.IsUpperTriangular)
    (hQR : givensChain c s *
      (1 + (-μ + σ) • (Matrix.rectTridiagonal α βHat γ).topSquare) = RTilde)
    (hp : ∀ i : Fin j, 0 < deltaK β s i ∧
      ‖WithLp.toLp 2 (innerResidual K M σ (ZHat.col i) (V.firstCols.col i))‖ ≤
        (1 / (j : ℝ)) * (((1 + (-μ + σ) •
          (Matrix.rectTridiagonal α βHat γ).topSquare).toEuclideanLin).singularValues (j - 1) /
          deltaK β s i) * ε) :
    let THat := (Matrix.rectTridiagonal α βHat γ).topSquare
    let y := inexactSolCoeffs THat μ σ β
    let rIn := inexactResidual K M μ bTilde ZHat y
    let rApp := exactResidualFormula μ σ (βHat ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩)
      (V.col (Fin.last j)) (y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩)
    residualDiffNorm rIn rApp ≤ ε ∧ ‖WithLp.toLp 2 rIn‖ ≤ ‖WithLp.toLp 2 rApp‖ + ε := by
  dsimp only; set THat := (Matrix.rectTridiagonal α βHat γ).topSquare
  set bmT := 1 + (-μ + σ) • THat; set y := inexactSolCoeffs THat μ σ β
  set rIn := inexactResidual K M μ bTilde ZHat y
  set rApp := exactResidualFormula μ σ (βHat ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩)
    (V.col (Fin.last j)) (y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩)
  have hσ_pos := Matrix.singularValues_pred_pos_of_isUnit hT
  have hdiff : residualDiffNorm rIn rApp ≤ ε :=
    calc residualDiffNorm rIn rApp
        ≤ ∑ i : Fin j, ‖WithLp.toLp 2 ((innerResidualMatrix K M σ ZHat V.firstCols).col i)‖ *
            |y i| :=
          residualDiffNorm_le_sum_norm_col_mul_abs (innerResidualMatrix K M σ ZHat V.firstCols) _
            (inexactResidual_eq_of_flex_fac K M μ σ β bTilde V ZHat α βHat γ hb hT hflex)
      _ ≤ ∑ _i : Fin j, (1 / (j : ℝ)) * ε := Finset.sum_le_sum fun i _ ↦ by
          calc ‖WithLp.toLp 2 ((innerResidualMatrix K M σ ZHat V.firstCols).col i)‖ * |y i|
              ≤ ((1 / (j : ℝ)) * ((bmT.toEuclideanLin).singularValues (j - 1) / deltaK β s i) *
                  ε) * (((bmT.toEuclideanLin).singularValues (j - 1))⁻¹ * deltaK β s i) := by
                rw [innerResidualMatrix_col]
                exact mul_le_mul (hp i).2
                  (abs_inexactSolCoeffs_le_inv_singularValues hT hcs hRTri hQR i)
                  (abs_nonneg _)
                  (mul_nonneg (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg j))
                    (div_nonneg hσ_pos.le (hp i).1.le)) hε)
            _ = (1 / (j : ℝ)) * ε := by field_simp [hσ_pos.ne', (hp i).1.ne']
      _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [Nat.cast_ne_zero.mpr (NeZero.ne j)]
  refine ⟨hdiff, ?_⟩
  have htri := norm_add_le (WithLp.toLp 2 rIn - WithLp.toLp 2 rApp) (WithLp.toLp 2 rApp)
  rw [sub_add_cancel, ← residualDiffNorm_def] at htri
  linarith
/-- Canonical Givens form of `conv_theorem_repaired` using `givensSinOfHessenberg`. -/
theorem conv_theorem_repaired_canonical {I : Type*} [Fintype I] {j : ℕ} [NeZero j]
    (K M : Matrix I I ℝ) (μ σ β ε : ℝ) (hε : 0 ≤ ε) (bTilde : I → ℝ)
    (V : Matrix I (Fin (j + 1)) ℝ) (ZHat : Matrix I (Fin j) ℝ) (α βHat γ : Fin j → ℝ)
    (hb : bTilde = β • V.col 0)
    (hT : IsUnit (1 + (-μ + σ) • (Matrix.rectTridiagonal α βHat γ).topSquare))
    (hflex : M * ZHat = V * Matrix.rectTridiagonal α βHat γ)
    (hp : let bmT := 1 + (-μ + σ) • (Matrix.rectTridiagonal α βHat γ).topSquare
      let s := givensSinOfHessenberg bmT
      ∀ i : Fin j, 0 < deltaK β s i ∧
        ‖WithLp.toLp 2 (innerResidual K M σ (ZHat.col i) (V.firstCols.col i))‖ ≤
          (1 / (j : ℝ)) * ((bmT.toEuclideanLin).singularValues (j - 1) / deltaK β s i) * ε) :
    let THat := (Matrix.rectTridiagonal α βHat γ).topSquare
    let y := inexactSolCoeffs THat μ σ β
    let rIn := inexactResidual K M μ bTilde ZHat y
    let rApp := exactResidualFormula μ σ (βHat ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩)
      (V.col (Fin.last j)) (y ⟨j - 1, Nat.sub_lt (NeZero.pos j) Nat.one_pos⟩)
    residualDiffNorm rIn rApp ≤ ε ∧ ‖WithLp.toLp 2 rIn‖ ≤ ‖WithLp.toLp 2 rApp‖ + ε :=
  conv_theorem_repaired K M μ σ β ε hε bTilde V ZHat α βHat γ hb hT hflex
    (givensCosOfHessenberg _) (givensSinOfHessenberg _)
    (givensCos_sq_add_givensSin_sq_of_Hessenberg _)
    (isUpperTriangular_givensFactorROfHessenberg
      (isUpperHessenberg_one_add_smul_topSquare_rectTridiagonal μ σ α βHat γ))
    (givensChain_mul_eq_givensFactorROfHessenberg _) hp
private noncomputable def cePoly : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![(1 / 2 : ℝ) • 1, 0, (-1 / 2 : ℝ) • 1]
private noncomputable def ceK := companionK cePoly
private noncomputable def ceM := companionM 1 cePoly
private def ceB : Fin 2 → ℝ := ![1, 0]
private def ceV : Matrix (Fin 2 × Fin 2) (Fin 3) ℝ := Matrix.of fun p r ↦ match r with
  | 0 => if p = (1, 0) then 1 else 0 | 1 => if p = (0, 0) then 1 else 0
  | 2 => if p = (1, 1) then 1 else 0
private def ceAlpha : Fin 2 → ℝ := ![(-6 : ℝ), (-6 : ℝ)]
private def ceBeta : Fin 2 → ℝ := ![(6 : ℝ), (20 : ℝ)]
private def ceGamma : Fin 2 → ℝ := ![(6 : ℝ), (0 : ℝ)]
private noncomputable def ceZHat := ceV * Matrix.rectTridiagonal ceAlpha ceBeta ceGamma
private noncomputable def ceBmT :=
  1 + (-(1 / 2 : ℝ) + 0) • (Matrix.rectTridiagonal ceAlpha ceBeta ceGamma).topSquare
private noncomputable def ceBmTInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 4 / 7 else 3 / 7
private noncomputable def ceU2 : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt 2)⁻¹ • Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else 1
private lemma ceTri_eq : Matrix.rectTridiagonal ceAlpha ceBeta ceGamma =
    Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ match i.1, j.1 with
      | 0, 0 => (-6 : ℝ) | 0, 1 => 6 | 1, 0 => 6 | 1, 1 => -6 | 2, 1 => 20 | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j
  · exact (Matrix.rectTridiagonal_apply_castSucc _ _ _ 0).trans (by simp [ceAlpha])
  · exact (Matrix.rectTridiagonal_apply_superdiag ceAlpha ceBeta ceGamma (i := 0) (j := 1)
      (by decide)).trans (by simp [ceGamma])
  · exact (Matrix.rectTridiagonal_apply_succ _ _ _ 0).trans (by simp [ceBeta])
  · exact (Matrix.rectTridiagonal_apply_castSucc _ _ _ 1).trans (by simp [ceAlpha])
  · exact Matrix.rectTridiagonal_apply_of_off_tridiag _ _ _ (Or.inl (by decide))
  · exact (Matrix.rectTridiagonal_apply_succ _ _ _ 1).trans (by simp [ceBeta])
private lemma ceBmT_eq : ceBmT = Matrix.of fun (i j : Fin 2) ↦ if i = j then (4 : ℝ) else -3 := by
  ext a b; dsimp only [ceBmT]; rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.topSquare_apply, ceTri_eq, smul_eq_mul]; fin_cases a <;> fin_cases b <;> norm_num
private lemma ceBmT_mul_inv : ceBmT * ceBmTInv = 1 ∧ ceBmTInv * ceBmT = 1 := by
  refine ⟨?_, ?_⟩ <;> (ext a b; fin_cases a <;> fin_cases b <;>
    simp [ceBmT_eq, ceBmTInv, Matrix.mul_apply] <;> norm_num)
private lemma ceU2_mem_unitary : ceU2 ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext a b; fin_cases a <;> fin_cases b <;>
    (simp only [ceU2, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue,
      Fin.reduceFinMk, ↓reduceIte, smul_eq_mul, star_trivial, and_self, and_true, true_and,
      one_ne_zero, zero_ne_one]
     field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num)
private lemma ceU2_conj_diag (d₀ d₁ a b : ℝ) (ha : a = (d₀ + d₁) / 2) (hb : b = (d₀ - d₁) / 2) :
    (Matrix.of fun (i j : Fin 2) ↦ if i = j then a else b) =
      ceU2 * Matrix.diagonal ![d₀, d₁] * ceU2ᵀ := by
  have hd : ∀ d : ℝ, (Real.sqrt 2)⁻¹ * d * (Real.sqrt 2)⁻¹ = d / 2 := fun d ↦ by
    rw [mul_comm _ d, mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; ring
  ext i k; fin_cases i <;> fin_cases k <;>
    (simp only [ceU2, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceFinMk,
      ↓reduceIte, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, and_self, and_true,
      true_and, one_ne_zero, zero_ne_one, mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_mul,
      neg_zero, hd]; linarith)
private lemma ceBmT_sv :
    (ceBmT.toEuclideanLin).singularValues 0 = 7 ∧
      (ceBmT.toEuclideanLin).singularValues 1 = 1 := by
  let U : Matrix.unitaryGroup (Fin 2) ℝ := ⟨ceU2, ceU2_mem_unitary⟩
  have hnd : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      A = (U : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal d *
        ((star U : Matrix.unitaryGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) →
      ‖A‖ = ‖d‖ := fun A d h ↦ by
    rw [h, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
  have hnorm1 : ‖ceBmT‖ = 7 := by
    rw [hnd ceBmT ![1, 7] (by
      change _ = ceU2 * _ * ceU2ᵀ; rw [ceBmT_eq]
      exact ceU2_conj_diag 1 7 4 (-3) (by norm_num) (by norm_num))]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (![(1 : ℝ), 7]) 1)
  have hnorm2 : ‖ceBmT⁻¹‖ = 1 := by
    rw [hnd ceBmT⁻¹ ![1, 1 / 7] (by
      change _ = ceU2 * _ * ceU2ᵀ; rw [Matrix.inv_eq_right_inv ceBmT_mul_inv.1]
      exact ceU2_conj_diag 1 (1 / 7) (4 / 7) (3 / 7) (by norm_num) (by norm_num))]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      (fin_cases i <;> simp); norm_num) (by simpa using norm_le_pi_norm (![(1 : ℝ), 1 / 7]) 0)
  have hU : IsUnit ceBmT := ⟨⟨ceBmT, ceBmTInv, ceBmT_mul_inv.1, ceBmT_mul_inv.2⟩, rfl⟩
  rw [← Matrix.l2_opNorm_eq_singularValues_zero ceBmT, hnorm1]
  have hinv := Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hU
  rw [hnorm2] at hinv; exact ⟨rfl, by simpa using congrArg Inv.inv hinv.symm⟩
private lemma ceDeltaK :
    deltaK 1 (givensSinOfHessenberg ceBmT) 0 = 1 ∧
      deltaK 1 (givensSinOfHessenberg ceBmT) 1 = 3 / 5 := by
  have hs : givensSinOfHessenberg ceBmT 0 = -3 / 5 := by
    change (givensQRState ceBmT 1).2.2 0 = -3 / 5
    rw [givensQRState, dite_eq_left_of_eq_true (eq_true Nat.zero_lt_one)]
    simp only [givensQRState, ceBmT_eq, Matrix.givensSin_def, Real.norm_eq_abs, sq_abs,
      star_trivial, show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl, Function.update_self,
      Fin.isValue, Nat.zero_add, Fin.mk_one, Fin.zero_eta, Matrix.of_apply, Fin.reduceEq,
      ↓reduceIte]
    rw [ite_eq_right_iff.mpr (fun h ↦ by norm_num at h),
      show (4 : ℝ) ^ 2 + (-3 : ℝ) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨by simp, ?_⟩
  rw [deltaK_def, show (Finset.univ.filter fun r : Fin 1 ↦ r.1 < (1 : Fin 2).1) = Finset.univ from
    by ext r; fin_cases r; simp, Fin.prod_univ_one, hs]; norm_num
private lemma ceM_eq : ceM = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [ceM, cePoly] <;> norm_num
private lemma ceK_apply (p q : Fin 2 × Fin 2) :
    ceK p q = if p.1 ≠ q.1 ∧ p.2 = q.2 then 1 else 0 := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [ceK, cePoly] <;> norm_num
private lemma ceZHat_apply (p : Fin 2 × Fin 2) (s : Fin 2) :
    ceZHat p s = match p, s with
      | (0, 0), 0 => 6 | (1, 0), 0 => -6
      | (0, 0), 1 => -6 | (1, 0), 1 => 6 | (1, 1), 1 => 20 | _, _ => 0 := by
  rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> fin_cases s <;>
    (rw [ceZHat, Matrix.mul_apply, ceTri_eq, Fin.sum_univ_three]; simp [ceV])
private lemma cePolyHalf_unit :
    IsUnit (chebMatrixPoly 1 cePoly (1 / 2)) ∧ IsUnit (ceK - (1 / 2 : ℝ) • ceM) := by
  have ht2 : chebyshevTau (1 : ℝ) 2 (1 / 2) = -1 / 2 := by rw [chebyshevTau_two]; norm_num
  have hP : chebMatrixPoly 1 cePoly (1 / 2) = (3 / 4 : ℝ) • 1 := by
    ext r s; rw [chebMatrixPoly_apply, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, chebyshevTau_zero, chebyshevTau_one, ht2]
    fin_cases r <;> fin_cases s <;> simp [cePoly] <;> norm_num
  have hu : IsUnit (chebMatrixPoly 1 cePoly (1 / 2)) := by
    rw [hP]
    exact ⟨⟨(3 / 4 : ℝ) • 1, (4 / 3 : ℝ) • 1, by rw [smul_mul_smul_comm, mul_one]; norm_num,
      by rw [smul_mul_smul_comm, mul_one]; norm_num⟩, rfl⟩
  exact ⟨hu, (isUnit_companionPencil_iff_isUnit_chebMatrixPoly (by omega) 1 cePoly (1 / 2)).mpr hu⟩
private lemma ceStandingOk :
    cePoly (Fin.last 2) ≠ 0 ∧ ceB ≠ 0 ∧ IsUnit (ceK - (0 : ℝ) • ceM) ∧
      Matrix.IsBiorthogonalPair ceV ceV ∧ (∀ r : Fin 3, ‖WithLp.toLp 2 (ceV.col r)‖ = 1) ∧
      companionRhs (d := 2) ceB = (1 : ℝ) • ceV.col 0 ∧ IsUnit ceBmT ∧
      ceM * ceZHat = ceV * Matrix.rectTridiagonal ceAlpha ceBeta ceGamma ∧
      (∀ r : Fin 1, givensCosOfHessenberg ceBmT r ^ 2 + givensSinOfHessenberg ceBmT r ^ 2 = 1) ∧
      (givensFactorROfHessenberg ceBmT).IsUpperTriangular ∧
      givensChain (givensCosOfHessenberg ceBmT) (givensSinOfHessenberg ceBmT) * ceBmT =
        givensFactorROfHessenberg ceBmT := by
  have hK : ceK * ceK = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      (rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
       simp only [Fin.sum_univ_two, ceK_apply, Matrix.one_apply]; norm_num)
  refine ⟨fun h ↦ by have := congr_fun (congr_fun h 0) 0; simp [cePoly] at this,
    fun h ↦ by have := congr_fun h 0; simp [ceB] at this,
    by rw [zero_smul, sub_zero]; exact ⟨⟨ceK, ceK, hK, hK⟩, rfl⟩,
    by rw [Matrix.isBiorthogonalPair_iff]; ext r s; fin_cases r <;> fin_cases s <;>
      simp [ceV, Matrix.mul_apply], fun r ↦ by fin_cases r <;> simp [EuclideanSpace.norm_eq, ceV],
    by ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [ceV, ceB],
    ⟨⟨ceBmT, ceBmTInv, ceBmT_mul_inv.1, ceBmT_mul_inv.2⟩, rfl⟩,
    by rw [ceM_eq, Matrix.one_mul]; rfl, givensCos_sq_add_givensSin_sq_of_Hessenberg ceBmT,
    isUpperTriangular_givensFactorROfHessenberg
      (isUpperHessenberg_one_add_smul_topSquare_rectTridiagonal (1 / 2) 0 ceAlpha ceBeta ceGamma),
    givensChain_mul_eq_givensFactorROfHessenberg ceBmT⟩
private noncomputable def ceY :=
  inexactSolCoeffs (Matrix.rectTridiagonal ceAlpha ceBeta ceGamma).topSquare (1 / 2) 0 1
private noncomputable def ceRIn :=
  inexactResidual ceK ceM (1 / 2) (companionRhs (d := 2) ceB) ceZHat ceY
private noncomputable def ceRApp :=
  exactResidualFormula (1 / 2) 0 (ceBeta ⟨1, by norm_num⟩) (ceV.col (Fin.last 2))
    (ceY ⟨1, by norm_num⟩)
private lemma ceInnerRes_sq :
    ‖WithLp.toLp 2 (innerResidual ceK ceM 0 (ceZHat.col 0) (ceV.firstCols.col 0))‖ ^ 2 = 61 ∧
      ‖WithLp.toLp 2 (innerResidual ceK ceM 0 (ceZHat.col 1) (ceV.firstCols.col 1))‖ ^ 2 = 461 ∧
      residualDiffNorm ceRIn ceRApp ^ 2 = 3685 / 49 ∧ ‖WithLp.toLp 2 ceRApp‖ = 30 / 7 ∧
      ‖WithLp.toLp 2 ceRIn‖ ^ 2 = 4585 / 49 := by
  have hy : ceY = ![(4 / 7 : ℝ), 3 / 7] := by
    rw [ceY, inexactSolCoeffs_def, show (1 + (-(1 / 2) + 0 : ℝ) •
        (Matrix.rectTridiagonal ceAlpha ceBeta ceGamma).topSquare)⁻¹ = ceBmT⁻¹ from rfl,
      Matrix.inv_eq_right_inv ceBmT_mul_inv.1]
    ext i; fin_cases i <;> simp [ceBmTInv, Matrix.mulVec, dotProduct]
  have hp0 : innerResidual ceK ceM 0 (ceZHat.col 0) (ceV.firstCols.col 0) = fun p ↦ match p with
      | (0, 0) => -6 | (1, 0) => 5 | _ => 0 := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      (rw [innerResidual, Pi.sub_apply, zero_smul, sub_zero, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
       simp only [ceK_apply, Matrix.col_apply, ceZHat_apply, Matrix.firstCols_apply, ceV]; norm_num)
  have hp1 : innerResidual ceK ceM 0 (ceZHat.col 1) (ceV.firstCols.col 1) = fun p ↦ match p with
      | (0, 0) => 5 | (0, 1) => 20 | (1, 0) => -6 | _ => 0 := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      (rw [innerResidual, Pi.sub_apply, zero_smul, sub_zero, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
       simp only [ceK_apply, Matrix.col_apply, ceZHat_apply, Matrix.firstCols_apply, ceV]; norm_num)
  have hres_eq : ceRIn = ceRApp - innerResidualMatrix ceK ceM 0 ceZHat ceV.firstCols *ᵥ ceY :=
    inexactResidual_eq_of_flex_fac ceK ceM (1 / 2) 0 1 (companionRhs (d := 2) ceB) ceV ceZHat
      ceAlpha ceBeta ceGamma ceStandingOk.2.2.2.2.2.1 ceStandingOk.2.2.2.2.2.2.1
      ceStandingOk.2.2.2.2.2.2.2.1
  have hdiff := residualDiffNorm_eq_norm_mulVec_of_eq_sub
    (innerResidualMatrix ceK ceM 0 ceZHat ceV.firstCols) _ hres_eq
  have hnorm_sq : ∀ x : Fin 2 × Fin 2 → ℝ, ‖WithLp.toLp 2 x‖ ^ 2 =
      x (0, 0) ^ 2 + x (0, 1) ^ 2 + x (1, 0) ^ 2 + x (1, 1) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]; ring
  have hcol2 : ceV.col (Fin.last 2) = fun p ↦ match p with | (1, 1) => (1 : ℝ) | _ => 0 := by
    ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [ceV]
  have hy1 : ceY ⟨1, by norm_num⟩ = 3 / 7 := by rw [hy]; simp
  have hβ1 : ceBeta ⟨1, by norm_num⟩ = 20 := by simp [ceBeta]
  have hP0 (p) : innerResidualMatrix ceK ceM 0 ceZHat ceV.firstCols p 0 =
      innerResidual ceK ceM 0 (ceZHat.col 0) (ceV.firstCols.col 0) p := rfl
  have hP1 (p) : innerResidualMatrix ceK ceM 0 ceZHat ceV.firstCols p 1 =
      innerResidual ceK ceM 0 (ceZHat.col 1) (ceV.firstCols.col 1) p := rfl
  refine ⟨by rw [hnorm_sq, hp0]; norm_num, by rw [hnorm_sq, hp1]; norm_num, ?_, ?_, ?_⟩
  · rw [hdiff, hnorm_sq, hy]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, hP0, hP1, hp0, hp1]; norm_num
  · rw [show WithLp.toLp 2 ceRApp = (((1 / 2 : ℝ) - 0) * ceBeta ⟨1, by norm_num⟩ *
          ceY ⟨1, by norm_num⟩) • WithLp.toLp 2 (ceV.col (Fin.last 2)) from rfl,
      norm_smul, Real.norm_eq_abs, ceStandingOk.2.2.2.2.1 (Fin.last 2), mul_one, hβ1, hy1]
    norm_num
  · rw [hres_eq, hnorm_sq, ceRApp, exactResidualFormula_def, hβ1, hy1, hcol2, hy]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hP0, hP1, hp0, hp1]
    norm_num
private lemma ceBoundCheck (sv ε : ℝ) (hsv : (sv = 7 ∧ ε = 4) ∨ (sv = 1 ∧ ε = 40)) :
    ∀ i : Fin 2, 0 < deltaK 1 (givensSinOfHessenberg ceBmT) i ∧
      ‖WithLp.toLp 2 (innerResidual ceK ceM 0 (ceZHat.col i) (ceV.firstCols.col i))‖ ≤
        (1 / 2 : ℝ) * (sv / deltaK 1 (givensSinOfHessenberg ceBmT) i) * ε := fun i ↦ by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · refine ⟨by rw [ceDeltaK.1]; norm_num, ?_⟩; rw [ceDeltaK.1]
    rcases hsv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [ceInnerRes_sq.1]; norm_num)
  · refine ⟨by rw [ceDeltaK.2]; norm_num, ?_⟩; rw [ceDeltaK.2]
    rcases hsv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [ceInnerRes_sq.2.1]; norm_num)
/-- **Largest-singular-value counterexample (Theorem 8.4)**: on a $4 \times 4$ (`d = 2, n = 2`)
Chebyshev companion linearization `(K, M)` satisfying all standing invertibility assumptions,
replacing $\sigma_{\min}(\mathbf{T}_j)$ by $\sigma_0(\mathbf{T}_j) = \|\mathbf{T}_j\|_2$ makes
both $\|r_j^{\mathrm{in}} - r_j^{\mathrm{app}}\|_2 \le \varepsilon$ and Theorem 8.4's conclusion
$\|r_j^{\mathrm{in}}\|_2 \le \|r_j^{\mathrm{app}}\|_2 + \varepsilon$ **false**. -/
theorem exists_counterexample_theorem2_largest_singularValue :
    ∃ (a : ℝ) (P : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (μ σ β ε : ℝ)
      (V W : Matrix (Fin 2 × Fin 2) (Fin 3) ℝ) (ZHat : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ)
      (α βHat γ : Fin 2 → ℝ) (c s : Fin 1 → ℝ) (RTilde : Matrix (Fin 2) (Fin 2) ℝ),
      let K := companionK P; let M := companionM a P; let bTilde := companionRhs (d := 2) b
      let THat := (Matrix.rectTridiagonal α βHat γ).topSquare
      let bmT := 1 + (-μ + σ) • THat; let y := inexactSolCoeffs THat μ σ β
      0 < a ∧ σ ∈ Set.Ioo (-a) a ∧ μ ∈ Set.Ioo (-a) a ∧ μ ≠ σ ∧ P (Fin.last 2) ≠ 0 ∧ b ≠ 0 ∧
        0 < ε ∧ 0 < β ∧ IsUnit (chebMatrixPoly a P μ) ∧ IsUnit (K - σ • M) ∧ IsUnit (K - μ • M) ∧
        Matrix.IsBiorthogonalPair V W ∧ (∀ r : Fin 3, ‖WithLp.toLp 2 (V.col r)‖ = 1) ∧
        bTilde = β • V.col 0 ∧ IsUnit bmT ∧ M * ZHat = V * Matrix.rectTridiagonal α βHat γ ∧
        (∀ r : Fin 1, c r ^ 2 + s r ^ 2 = 1) ∧ RTilde.IsUpperTriangular ∧
        givensChain c s * bmT = RTilde ∧
        (∀ i : Fin 2, 0 < deltaK β s i ∧
          ‖WithLp.toLp 2 (innerResidual K M σ (ZHat.col i) (V.firstCols.col i))‖ ≤
            (1 / 2 : ℝ) * ((bmT.toEuclideanLin).singularValues 0 / deltaK β s i) * ε) ∧
        ε < residualDiffNorm (inexactResidual K M μ bTilde ZHat y) (exactResidualFormula μ σ
          (βHat ⟨1, by norm_num⟩) (V.col (Fin.last 2)) (y ⟨1, by norm_num⟩)) ∧
        ‖WithLp.toLp 2 (exactResidualFormula μ σ (βHat ⟨1, by norm_num⟩) (V.col (Fin.last 2))
          (y ⟨1, by norm_num⟩))‖ + ε <
          ‖WithLp.toLp 2 (inexactResidual K M μ bTilde ZHat y)‖ := by
  rcases ceStandingOk with ⟨hPn, hbn, hK, hVW, hVn, hb, hT, hfl, hcs, hR, hQR⟩
  refine ⟨1, cePoly, ceB, 1 / 2, 0, 1, 4, ceV, ceV, ceZHat, ceAlpha, ceBeta, ceGamma,
    givensCosOfHessenberg ceBmT, givensSinOfHessenberg ceBmT, givensFactorROfHessenberg ceBmT,
    by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, hPn, hbn,
    by norm_num, by norm_num, cePolyHalf_unit.1, hK, cePolyHalf_unit.2, hVW, hVn, hb, hT, hfl, hcs,
    hR, hQR, ?_, ?_, ?_⟩
  · change ∀ i : Fin 2, 0 < deltaK 1 (givensSinOfHessenberg ceBmT) i ∧
      ‖WithLp.toLp 2 (innerResidual ceK ceM 0 (ceZHat.col i) (ceV.firstCols.col i))‖ ≤
        (1 / 2 : ℝ) * ((ceBmT.toEuclideanLin).singularValues 0 /
          deltaK 1 (givensSinOfHessenberg ceBmT) i) * 4
    rw [ceBmT_sv.1]; exact ceBoundCheck _ 4 (Or.inl ⟨rfl, rfl⟩)
  · exact (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp
      (show (4 : ℝ) ^ 2 < residualDiffNorm ceRIn ceRApp ^ 2 by rw [ceInnerRes_sq.2.2.1]; norm_num)
  · exact (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp
      (show (‖WithLp.toLp 2 ceRApp‖ + 4) ^ 2 < ‖WithLp.toLp 2 ceRIn‖ ^ 2 by
        rw [ceInnerRes_sq.2.2.2.1, ceInnerRes_sq.2.2.2.2]; norm_num)

/-- Non-degenerate $4 \times 4$ (`d = 2, n = 2, j = 2`) companion-linearized witness satisfying
all hypotheses of `conv_theorem_repaired` with `p_i ≠ 0` and `σ_max = 7 > σ_min = 1`. -/
theorem exists_nondegenerate_conv_theorem_repaired_witness :
    ∃ (a : ℝ) (P : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (μ σ β ε : ℝ)
      (V W : Matrix (Fin 2 × Fin 2) (Fin 3) ℝ) (ZHat : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ)
      (α βHat γ : Fin 2 → ℝ) (c s : Fin 1 → ℝ) (RTilde : Matrix (Fin 2) (Fin 2) ℝ),
      let K := companionK P; let M := companionM a P; let bTilde := companionRhs (d := 2) b
      let THat := (Matrix.rectTridiagonal α βHat γ).topSquare
      let bmT := 1 + (-μ + σ) • THat; let y := inexactSolCoeffs THat μ σ β
      0 < a ∧ σ ∈ Set.Ioo (-a) a ∧ μ ∈ Set.Ioo (-a) a ∧ μ ≠ σ ∧ P (Fin.last 2) ≠ 0 ∧ b ≠ 0 ∧
        0 < ε ∧ 0 < β ∧ IsUnit (chebMatrixPoly a P μ) ∧ IsUnit (K - σ • M) ∧ IsUnit (K - μ • M) ∧
        Matrix.IsBiorthogonalPair V W ∧ (∀ r : Fin 3, ‖WithLp.toLp 2 (V.col r)‖ = 1) ∧
        bTilde = β • V.col 0 ∧ IsUnit bmT ∧ M * ZHat = V * Matrix.rectTridiagonal α βHat γ ∧
        (∀ r : Fin 1, c r ^ 2 + s r ^ 2 = 1) ∧ RTilde.IsUpperTriangular ∧
        givensChain c s * bmT = RTilde ∧
        (∀ i : Fin 2, 0 < deltaK β s i ∧
          ‖WithLp.toLp 2 (innerResidual K M σ (ZHat.col i) (V.firstCols.col i))‖ ≤
            (1 / 2 : ℝ) * ((bmT.toEuclideanLin).singularValues 1 / deltaK β s i) * ε) ∧
        (residualDiffNorm (inexactResidual K M μ bTilde ZHat y) (exactResidualFormula μ σ
          (βHat ⟨1, by norm_num⟩) (V.col (Fin.last 2)) (y ⟨1, by norm_num⟩)) ≤ ε ∧
        ‖WithLp.toLp 2 (inexactResidual K M μ bTilde ZHat y)‖ ≤
          ‖WithLp.toLp 2 (exactResidualFormula μ σ (βHat ⟨1, by norm_num⟩) (V.col (Fin.last 2))
            (y ⟨1, by norm_num⟩))‖ + ε) := by
  rcases ceStandingOk with ⟨hPn, hbn, hK, hVW, hVn, hb, hT, hfl, hcs, hR, hQR⟩
  have hp : ∀ i : Fin 2, 0 < deltaK 1 (givensSinOfHessenberg ceBmT) i ∧
      ‖WithLp.toLp 2 (innerResidual ceK ceM 0 (ceZHat.col i) (ceV.firstCols.col i))‖ ≤
        (1 / 2 : ℝ) * ((ceBmT.toEuclideanLin).singularValues 1 /
          deltaK 1 (givensSinOfHessenberg ceBmT) i) * 40 := by
    rw [ceBmT_sv.2]; exact ceBoundCheck _ 40 (Or.inr ⟨rfl, rfl⟩)
  exact ⟨1, cePoly, ceB, 1 / 2, 0, 1, 40, ceV, ceV, ceZHat, ceAlpha, ceBeta, ceGamma,
    givensCosOfHessenberg ceBmT, givensSinOfHessenberg ceBmT, givensFactorROfHessenberg ceBmT,
    by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, hPn, hbn,
    by norm_num, by norm_num, cePolyHalf_unit.1, hK, cePolyHalf_unit.2, hVW, hVn, hb, hT, hfl, hcs,
    hR, hQR, hp, conv_theorem_repaired_canonical ceK ceM (1 / 2) 0 1 40 (by norm_num)
      (companionRhs (d := 2) ceB) ceV ceZHat ceAlpha ceBeta ceGamma hb hT hfl hp⟩

end ConvTheoremRepairedAndCounterexample

end Papers.arxiv_2212_04295
