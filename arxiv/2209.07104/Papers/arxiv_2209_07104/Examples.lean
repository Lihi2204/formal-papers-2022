module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Kong, Salah Sukkarieh, Travis J.
   Arnold, Tianshi Chen, Biqiang Mu, and Wei Xing Zheng, "Identifiability Analysis of Noise
   Covariances for LTI Stochastic Systems with Unknown Inputs", arXiv:2209.07104,
   https://arxiv.org/abs/2209.07104. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2209_07104.Defs
public import Papers.arxiv_2209_07104.SeparateIdentifiability

import PaperLib.LinearAlgebra.KalmanObservability.RankSupport
import PaperLib.LinearAlgebra.Matrix.Kronecker
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Numerical Examples and Stochastic Realization Witness (`arXiv:2209.07104`, Section IV)

This module formalizes all three concrete LTI stochastic plant models and the stationary
white-noise estimation witness from Section IV (`\label{exten_delay}`, lines 1076–1366) of
He Kong, Salah Sukkarieh, Travis J. Arnold, Tianshi Chen, Biqiang Mu, and Wei Xing Zheng,
*Identifiability Analysis of Noise Covariances for LTI Stochastic Systems with Unknown Inputs*
(`arXiv:2209.07104`, `NCI_TAC_V3.tex`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations and source correspondence

All line references are to `NCI_TAC_V3.tex`:
- **Example 1 (lines 1079–1146, Case (a), total unidentifiability)**:
  `ex1A`, `ex1B`, `ex1G`, `ex1C`, `ex1D`, `ex1_admissible`, `ex1_decouplingMat_eq`,
  `ex1_mul_decouplingMat_eq_zero_iff` (for arbitrary row index type `r`), and
  `ex1_designMats_eq_zero` (`designMat = 0`, `designMatQ = 0`, `designMatR = 0`).
- **Example 2 (lines 1148–1258, Case (a), rank deficiency for joint and separate estimation)**:
  `ex2A`, `ex2B`, `ex2G`, `ex2C`, `ex2D`, `ex2K`, `ex2_admissible`, `ex2_decouplingMat_eq`,
  `ex2_mul_decouplingMat_eq_zero_iff` (for arbitrary `r`), `ex2_general_rank_bounds`
  (`rank(K_M) ≤ 2` and `rank(K C G) ≤ 1` for arbitrary `r` and `K * H = 0`),
  `ex2_general_designMat_rank_bounds`, and `ex2_K_ranks` (`rank(K_M) = 2`, `rank(K C G) = 1`,
  `rank(designMat) = 2`, `rank(designMatQ) = 1`, `rank(designMatR) = 2`, and
  `rank(H) + 2 ≠ rank([H, C G])`).
- **Example 3 (lines 1260–1343, Case (b), `Q` uniquely identifiable when `R` is known)**:
  `ex3A`, `ex3B`, `ex3G`, `ex3C`, `ex3D`, `ex3K`, `ex3_admissible`, `ex3_decouplingMat_eq`,
  `ex3_mul_decouplingMat_eq_zero_iff` (for arbitrary `r`), `ex3_general_kmMatrix_rank_le`
  (`rank(K_M) ≤ 2` for arbitrary `r` and `K * H = 0`), `ex3_general_not_fullColRank`, and
  `ex3_K_ranks` (`ex3K * H = 0`, `IsFullLeftAnnihilator`, `rank(K_M) = 2`, `rank(K C G) = 1`,
  `rank(designMat) = 5`, `rank(designMatQ) = 1`, `rank(designMatR) = 4`, and
  `rank(B) + 1 = rank([B, G])`).
- **Simulation covariance model and end-to-end stochastic realization (lines 1345–1360)**:
  `ex3Q`, `ex3R`, and `ex3_stochastic_realization`, instantiating
  `exists_secondOrderRealization_stationary` with $Q = 1$ and $R = 0.1 I_3$ and proving exact
  decoupled mean, lag-0 covariance, lag-1 cross-covariance, vanishing lag-`≥ 2`
  cross-covariances, and unique recovery of `Q` from `autoCovZero` for arbitrary unknown inputs.
-/

public section

namespace Papers.arxiv_2209_07104

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker Matrix

/-! ### Algebraic rank and Kronecker helper lemmas -/

section RankHelpers

private lemma le_rank_of_left_inv_submatrix {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    {k : ℕ} (r : Fin k → m) (c : Fin k → n) (L : Matrix (Fin k) (Fin k) ℝ)
    (hL : ∀ a b : Fin k, ∑ t : Fin k, L a t * M (r t) (c b) = if a = b then 1 else 0) :
    k ≤ M.rank := by
  classical
  let Sc : Matrix n (Fin k) ℝ := Matrix.of fun j b ↦ if j = c b then 1 else 0
  have hL_mat : L * (M * Sc).submatrix r id = 1 := by
    ext a b; simpa [Sc, Matrix.mul_apply, Matrix.one_apply] using hL a b
  have hinj : Function.Injective (M * Sc).mulVec := fun x y hxy ↦ sub_eq_zero.mp <| by
    have h0 : (M * Sc).submatrix r id *ᵥ (x - y) = 0 := by
      ext t; simpa [Matrix.submatrix, Matrix.mulVec, dotProduct] using
        congrFun (show (M * Sc) *ᵥ (x - y) = 0 by rw [Matrix.mulVec_sub, hxy, sub_self]) (r t)
    calc x - y = (L * (M * Sc).submatrix r id) *ᵥ (x - y) := by rw [hL_mat, Matrix.one_mulVec]
      _ = L *ᵥ ((M * Sc).submatrix r id *ᵥ (x - y)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have : FiniteDimensional ℝ ↥(LinearMap.range M.mulVecLin) := LinearMap.finiteDimensional_range _
  have hle : LinearMap.range (M * Sc).mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rintro y ⟨v, rfl⟩; exact ⟨Sc *ᵥ v, by simp [Matrix.mulVec_mulVec]⟩
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = (M * Sc).rank := ((Matrix.rank_eq_card_iff_mulVec_injective (M * Sc)).mpr hinj).symm
    _ ≤ M.rank := Submodule.finrank_mono hle

private lemma rank_col_fin1_eq_one {m : Type*} (v : Matrix m (Fin 1) ℝ) {i₀ : m}
    (hi : v i₀ 0 ≠ 0) : v.rank = 1 := by
  have hinj : Function.Injective v.mulVec := by
    intro x y hxy; ext j; fin_cases j
    have h0 := congrFun hxy i₀
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at h0
    exact mul_left_cancel₀ hi h0
  simpa using (Matrix.rank_eq_card_iff_mulVec_injective v).mpr hinj

private lemma designMat_eq_fromCols {n g p r : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p] (A : Matrix n n ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ) :
    designMat A G C K =
      Matrix.fromCols (Matrix.fromRows (designMatQ G C K) 0) (designMatR A C K) := by
  rw [designMat_eq_fromBlocks, designMatQ_def, designMatR_def]
  ext (i | i) (j | j) <;> rfl

private lemma rank_le_rank_fromCols_right {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) : B.rank ≤ (Matrix.fromCols A B).rank := by
  have hle : LinearMap.range B.mulVecLin ≤ LinearMap.range (Matrix.fromCols A B).mulVecLin := by
    rintro y ⟨v, rfl⟩; exact ⟨Sum.elim 0 v, by simp [Matrix.fromCols_mulVec]⟩
  have : FiniteDimensional ℝ ↥(LinearMap.range (Matrix.fromCols A B).mulVecLin) :=
    LinearMap.finiteDimensional_range _
  exact Submodule.finrank_mono hle

private lemma rank_fromCols_le_add {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) : (Matrix.fromCols A B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (Matrix.fromCols A B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, show Matrix.fromCols A B *ᵥ v =
        A *ᵥ (v ∘ Sum.inl) + B *ᵥ (v ∘ Sum.inr) by
      rw [show v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) by ext (j | j) <;> rfl,
        Matrix.fromCols_mulVec]]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.mem_sup_right ⟨_, rfl⟩)
  have := LinearMap.finiteDimensional_range A.mulVecLin
  have := LinearMap.finiteDimensional_range B.mulVecLin
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle; rw [← Matrix.rank] at hmono
  have hA : Module.finrank ℝ ↥(LinearMap.range A.mulVecLin) = A.rank := rfl
  have hB : Module.finrank ℝ ↥(LinearMap.range B.mulVecLin) = B.rank := rfl
  omega

private lemma kronBar_mul_calA₂ {n p r : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ) :
    kronBar K * calA₂ A C =
      (K ⊗ₖ K) + (K * (C * A * leftPseudoInv C)) ⊗ₖ (K * (C * A * leftPseudoInv C)) := by
  rw [kronBar_def, calA₂_def, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_assoc]

private lemma kronBar_mul_one_kronecker {n p r : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ) :
    kronBar K * ((1 : Matrix p p ℝ) ⊗ₖ (C * A * leftPseudoInv C)) =
      K ⊗ₖ (K * (C * A * leftPseudoInv C)) := by
  rw [kronBar_def, ← mul_kronecker_mul, Matrix.mul_one]

end RankHelpers

/-! ### 1. First numerical example: Case (a) with total unidentifiability -/

section Example1

/-- State transition matrix $A = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ for the first
example of `\label{exten_delay}`. -/
def ex1A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
/-- Definitional unfolding of `ex1A`. -/
theorem ex1A_def : ex1A = Matrix.of ![![1, 1], ![0, 1]] := by rfl
/-- Entrywise evaluation of `ex1A`. -/
@[simp, grind =] theorem ex1A_apply (i j : Fin 2) : ex1A i j = ![![1, 1], ![0, 1]] i j := by rfl

/-- Unknown-input state matrix $B = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ for the first
example of `\label{exten_delay}`. -/
def ex1B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
/-- Definitional unfolding of `ex1B`. -/
theorem ex1B_def : ex1B = Matrix.of ![![0, 1], ![1, 0]] := by rfl
/-- Entrywise evaluation of `ex1B`. -/
@[simp, grind =] theorem ex1B_apply (i j : Fin 2) : ex1B i j = ![![0, 1], ![1, 0]] i j := by rfl

/-- Process-noise shaping matrix $G = \begin{bmatrix} 1 \\ 1 \end{bmatrix}$ for the first example
of `\label{exten_delay}`. -/
def ex1G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
/-- Definitional unfolding of `ex1G`. -/
theorem ex1G_def : ex1G = Matrix.of ![![1], ![1]] := by rfl
/-- Entrywise evaluation of `ex1G`. -/
@[simp, grind =]
theorem ex1G_apply (i : Fin 2) (j : Fin 1) : ex1G i j = ![![1], ![1]] i j := by rfl

/-- Output matrix $C = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$ for the first example of
`\label{exten_delay}`. -/
def ex1C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
/-- Definitional unfolding of `ex1C`. -/
theorem ex1C_def : ex1C = Matrix.of ![![1, 0], ![1, 1]] := by rfl
/-- Entrywise evaluation of `ex1C`. -/
@[simp, grind =] theorem ex1C_apply (i j : Fin 2) : ex1C i j = ![![1, 0], ![1, 1]] i j := by rfl

/-- Direct feedthrough matrix $D = \begin{bmatrix} 1 & 0 \\ 2 & 0 \end{bmatrix}$ for the first
example of `\label{exten_delay}`. -/
def ex1D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![2, 0]]
/-- Definitional unfolding of `ex1D`. -/
theorem ex1D_def : ex1D = Matrix.of ![![1, 0], ![2, 0]] := by rfl
/-- Entrywise evaluation of `ex1D`. -/
@[simp, grind =] theorem ex1D_apply (i j : Fin 2) : ex1D i j = ![![1, 0], ![2, 0]] i j := by rfl

private lemma ex1C_rank : ex1C.rank = 2 := by
  refine le_antisymm (by simpa using ex1C.rank_le_card_width) ?_
  refine le_rank_of_left_inv_submatrix ex1C id id (Matrix.of ![![1, 0], ![-1, 1]]) ?_
  intro a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]

private lemma leftPseudoInv_ex1C : leftPseudoInv ex1C = Matrix.of ![![1, 0], ![-1, 1]] := by
  let Cinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 1]]
  have hR : ex1C * Cinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Cinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hC : ex1C.rank = Fintype.card (Fin 2) := by simpa using ex1C_rank
  calc leftPseudoInv ex1C = leftPseudoInv ex1C * (ex1C * Cinv) := by rw [hR, Matrix.mul_one]
    _ = (leftPseudoInv ex1C * ex1C) * Cinv := (Matrix.mul_assoc _ _ _).symm
    _ = Cinv := by rw [leftPseudoInv_mul_self hC, Matrix.one_mul]

private lemma ex1_left_block :
    ex1C * (ex1B - ex1A * leftPseudoInv ex1C * ex1D) = Matrix.of ![![-2, 1], ![-2, 1]] := by
  rw [leftPseudoInv_ex1C]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num

/-- Explicit decoupling matrix
$H = \begin{bmatrix} -2 & 1 & 1 & 0 \\ -2 & 1 & 2 & 0 \end{bmatrix}$ for the first example. -/
theorem ex1_decouplingMat_eq :
    decouplingMat ex1A ex1B ex1C ex1D =
      Matrix.fromCols (Matrix.of ![![-2, 1], ![-2, 1]]) (Matrix.of ![![1, 0], ![2, 0]]) := by
  rw [decouplingMat_def, ex1_left_block, ex1D_def]

/-- Plant admissibility, full column rank of `ex1C`, and Case (a) membership for the first
numerical example. -/
theorem ex1_admissible :
    IsAdmissiblePlant ex1A ex1G ex1C ∧ ex1C.rank = 2 ∧ IsCaseA ex1A ex1B ex1C ex1D := by
  have hC : ex1C.rank = Fintype.card (Fin 2) := by simpa using ex1C_rank
  have hG : ex1G.rank = Fintype.card (Fin 1) := by
    simpa using rank_col_fin1_eq_one ex1G (i₀ := 0) (by simp)
  have hAdm : IsAdmissiblePlant ex1A ex1G ex1C :=
    isAdmissiblePlant_iff.mpr ⟨isDetectable_of_rank_eq_card ex1A hC, by decide, hG⟩
  have hCaseA : IsCaseA ex1A ex1B ex1C ex1D := by
    rw [isCaseA_iff, ex1_left_block]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have h := congrFun (congrFun h0 0) 0; simp at h
    · have h := congrFun (congrFun h0 0) 0; simp at h
  exact ⟨hAdm, ex1C_rank, hCaseA⟩

/-- For any row index type `r` (arbitrary row dimension of `K`), the decoupling condition
`K * H = 0` in the first example holds if and only if `K = 0`. -/
theorem ex1_mul_decouplingMat_eq_zero_iff {r : Type*} (K : Matrix r (Fin 2) ℝ) :
    K * decouplingMat ex1A ex1B ex1C ex1D = 0 ↔ K = 0 := by
  rw [ex1_decouplingMat_eq, Matrix.mul_fromCols]
  constructor
  · intro h
    ext i j
    have h1 : K i 0 + K i 1 = 0 := by
      have hc := congrFun (congrFun h i) (Sum.inl 1)
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using hc
    have h2 : K i 0 + K i 1 * 2 = 0 := by
      have hc := congrFun (congrFun h i) (Sum.inr 0)
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using hc
    fin_cases j <;> simp <;> linarith
  · rintro rfl
    simp

/-- In the first numerical example, any decoupling matrix `K` satisfying `K * H = 0` forces all
three least-squares design matrices `designMat`, `designMatQ`, and `designMatR` to vanish
identically, regardless of the row dimension of `K`. -/
theorem ex1_designMats_eq_zero {r : Type*} {K : Matrix r (Fin 2) ℝ}
    (hKH : K * decouplingMat ex1A ex1B ex1C ex1D = 0) :
    designMat ex1A ex1G ex1C K = 0 ∧
      designMatQ ex1G ex1C K = 0 ∧
      designMatR ex1A ex1C K = 0 := by
  have hK0 : K = 0 := (ex1_mul_decouplingMat_eq_zero_iff K).mp hKH
  subst hK0
  have hkb : kronBar (0 : Matrix r (Fin 2) ℝ) = 0 := by rw [kronBar_def, Matrix.zero_kronecker]
  refine ⟨?_, ?_, ?_⟩
  · rw [designMat_eq_fromBlocks, hkb]; ext (i | i) (j | j) <;> simp
  · rw [designMatQ_def, hkb, Matrix.zero_mul]
  · rw [designMatR_def, hkb]; ext (i | i) j <;> simp

end Example1

/-! ### 2. Second numerical example: Case (a) with rank-deficient design matrices -/

section Example2

/-- State transition matrix $A = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ for the second
example of `\label{exten_delay}`. -/
def ex2A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
/-- Definitional unfolding of `ex2A`. -/
theorem ex2A_def : ex2A = Matrix.of ![![1, 1], ![0, 1]] := by rfl
/-- Entrywise evaluation of `ex2A`. -/
@[simp, grind =] theorem ex2A_apply (i j : Fin 2) : ex2A i j = ![![1, 1], ![0, 1]] i j := by rfl

/-- Unknown-input state matrix $B = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$ for the second example
of `\label{exten_delay}`. -/
def ex2B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
/-- Definitional unfolding of `ex2B`. -/
theorem ex2B_def : ex2B = Matrix.of ![![1], ![0]] := by rfl
/-- Entrywise evaluation of `ex2B`. -/
@[simp, grind =] theorem ex2B_apply (i : Fin 2) (j : Fin 1) : ex2B i j = ![![1], ![0]] i j := by
  rfl

/-- Process-noise shaping matrix $G = \begin{bmatrix} 1 & 0 \\ 1 & -2 \end{bmatrix}$ for the
second example of `\label{exten_delay}`. -/
def ex2G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, -2]]
/-- Definitional unfolding of `ex2G`. -/
theorem ex2G_def : ex2G = Matrix.of ![![1, 0], ![1, -2]] := by rfl
/-- Entrywise evaluation of `ex2G`. -/
@[simp, grind =] theorem ex2G_apply (i j : Fin 2) : ex2G i j = ![![1, 0], ![1, -2]] i j := by rfl

/-- Output matrix $C = \begin{bmatrix} 1 & -2 \\ 1 & 1 \\ -2 & 1 \end{bmatrix}$ for the second
example of `\label{exten_delay}`. -/
def ex2C : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, -2], ![1, 1], ![-2, 1]]
/-- Definitional unfolding of `ex2C`. -/
theorem ex2C_def : ex2C = Matrix.of ![![1, -2], ![1, 1], ![-2, 1]] := by rfl
/-- Entrywise evaluation of `ex2C`. -/
@[simp, grind =] theorem ex2C_apply (i : Fin 3) (j : Fin 2) :
    ex2C i j = ![![1, -2], ![1, 1], ![-2, 1]] i j := by rfl

/-- Direct feedthrough matrix $D = \begin{bmatrix} 1 \\ 2 \\ 1 \end{bmatrix}$ for the second
example of `\label{exten_delay}`. -/
def ex2D : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![2], ![1]]
/-- Definitional unfolding of `ex2D`. -/
theorem ex2D_def : ex2D = Matrix.of ![![1], ![2], ![1]] := by rfl
/-- Entrywise evaluation of `ex2D`. -/
@[simp, grind =] theorem ex2D_apply (i : Fin 3) (j : Fin 1) :
    ex2D i j = ![![1], ![2], ![1]] i j := by rfl

/-- Concrete decoupling matrix
$K = \begin{bmatrix} 1 & -1 & 1 \\ 2 & -2 & 2 \\ 3 & -3 & 3 \end{bmatrix}$ for the second example
of `\label{exten_delay}`. -/
def ex2K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, -1, 1], ![2, -2, 2], ![3, -3, 3]]
/-- Definitional unfolding of `ex2K`. -/
theorem ex2K_def : ex2K = Matrix.of ![![1, -1, 1], ![2, -2, 2], ![3, -3, 3]] := by rfl
/-- Entrywise evaluation of `ex2K`. -/
@[simp, grind =] theorem ex2K_apply (i j : Fin 3) :
    ex2K i j = ![![1, -1, 1], ![2, -2, 2], ![3, -3, 3]] i j := by rfl

private lemma leftPseudoInv_ex2C :
    leftPseudoInv ex2C = Matrix.of ![![0, 1 / 3, -1 / 3], ![-1 / 3, 1 / 3, 0]] := by
  have hgram_inv : (ex2Cᵀ * ex2C)⁻¹ = Matrix.of ![![2 / 9, 1 / 9], ![1 / 9, 2 / 9]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
  rw [leftPseudoInv_def, hgram_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma ex2C_rank : ex2C.rank = 2 := by
  refine le_antisymm (by simpa using ex2C.rank_le_card_width) ?_
  refine le_rank_of_left_inv_submatrix ex2C ![0, 1] id
    (Matrix.of ![![1 / 3, 2 / 3], ![-1 / 3, 1 / 3]]) ?_
  intro a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two] <;> norm_num

private lemma ex2_left_block :
    ex2C * (ex2B - ex2A * leftPseudoInv ex2C * ex2D) = Matrix.of ![![1], ![0], ![-1]] := by
  rw [leftPseudoInv_ex2C]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num

/-- Plant admissibility, full column rank of `ex2C`, and Case (a) membership for the second
numerical example. -/
theorem ex2_admissible :
    IsAdmissiblePlant ex2A ex2G ex2C ∧ ex2C.rank = 2 ∧ IsCaseA ex2A ex2B ex2C ex2D := by
  have hC : ex2C.rank = Fintype.card (Fin 2) := by simpa using ex2C_rank
  have hG : ex2G.rank = Fintype.card (Fin 2) := by
    refine le_antisymm (by simpa using ex2G.rank_le_card_width) ?_
    simpa using le_rank_of_left_inv_submatrix ex2G id id
      (Matrix.of ![![1, 0], ![1 / 2, -1 / 2]]) (by
        intro a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]; norm_num)
  have hAdm : IsAdmissiblePlant ex2A ex2G ex2C :=
    isAdmissiblePlant_iff.mpr ⟨isDetectable_of_rank_eq_card ex2A hC, le_rfl, hG⟩
  have hCaseA : IsCaseA ex2A ex2B ex2C ex2D := by
    rw [isCaseA_iff, ex2_left_block]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have h := congrFun (congrFun h0 0) 0; simp at h
    · have h := congrFun (congrFun h0 0) 0; simp at h
  exact ⟨hAdm, ex2C_rank, hCaseA⟩

/-- Explicit decoupling matrix $H = \begin{bmatrix} 1 & 1 \\ 0 & 2 \\ -1 & 1 \end{bmatrix}$ and
its rank `2` for the second numerical example. -/
theorem ex2_decouplingMat_eq :
    decouplingMat ex2A ex2B ex2C ex2D =
      Matrix.fromCols (Matrix.of ![![1], ![0], ![-1]]) (Matrix.of ![![1], ![2], ![1]]) ∧
      (decouplingMat ex2A ex2B ex2C ex2D).rank = 2 := by
  have hH : decouplingMat ex2A ex2B ex2C ex2D =
      Matrix.fromCols (Matrix.of ![![1], ![0], ![-1]]) (Matrix.of ![![1], ![2], ![1]]) := by
    rw [decouplingMat_def, ex2_left_block, ex2D_def]
  refine ⟨hH, le_antisymm ?_ ?_⟩
  · simpa using (decouplingMat ex2A ex2B ex2C ex2D).rank_le_card_width
  · rw [hH]
    refine le_rank_of_left_inv_submatrix _ ![0, 1] ![Sum.inl 0, Sum.inr 0]
      (Matrix.of ![![1, -1 / 2], ![0, 1 / 2]]) ?_
    intro a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]

/-- For any row index type `r`, `K * H = 0` in the second numerical example holds if and only if
every row of `K` satisfies `K i 0 = K i 2` and `K i 1 = -(K i 0)`. -/
theorem ex2_mul_decouplingMat_eq_zero_iff {r : Type*} (K : Matrix r (Fin 3) ℝ) :
    K * decouplingMat ex2A ex2B ex2C ex2D = 0 ↔
      ∀ i, K i 0 = K i 2 ∧ K i 1 = -(K i 0) := by
  rw [ex2_decouplingMat_eq.1, Matrix.mul_fromCols]
  constructor
  · intro h i
    have h1 : K i 0 + -K i 2 = 0 := by
      have hc := congrFun (congrFun h i) (Sum.inl 0)
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using hc
    have h2 : K i 0 + K i 1 * 2 + K i 2 = 0 := by
      have hc := congrFun (congrFun h i) (Sum.inr 0)
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using hc
    exact ⟨by linarith, by linarith⟩
  · intro h
    ext i (j | j) <;> fin_cases j
    · obtain ⟨h02, _⟩ := h i; simp [Matrix.mul_apply, Fin.sum_univ_three, h02]
    · obtain ⟨h02, h10⟩ := h i; simp [Matrix.mul_apply, Fin.sum_univ_three, h02, h10]; ring

private lemma ex2_eq_mul_row {r : Type*} {K : Matrix r (Fin 3) ℝ}
    (hKH : K * decouplingMat ex2A ex2B ex2C ex2D = 0) :
    K = (Matrix.of fun i (_ : Fin 1) ↦ K i 0) * Matrix.of ![![(1 : ℝ), -1, 1]] := by
  have h := (ex2_mul_decouplingMat_eq_zero_iff K).mp hKH
  ext i j; obtain ⟨h02, h10⟩ := h i; fin_cases j <;> simp [Matrix.mul_apply, h02, h10]

/-- In the second numerical example, for arbitrary row index type `r` and any `K` satisfying
`K * H = 0`, both necessary rank conditions of `\label{nece_condition_uni}` fail uniformly:
`(kmMatrix ex2A ex2C K).rank ≤ 2` (`< 3`) and `(K * ex2C * ex2G).rank ≤ 1` (`< 2`). -/
theorem ex2_general_rank_bounds {r : Type*} {K : Matrix r (Fin 3) ℝ}
    (hKH : K * decouplingMat ex2A ex2B ex2C ex2D = 0) :
    (kmMatrix ex2A ex2C K).rank ≤ 2 ∧ (K * ex2C * ex2G).rank ≤ 1 := by
  let u : Matrix r (Fin 1) ℝ := Matrix.of fun i _ ↦ K i 0
  let v₀ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), -1, 1]]
  have hK : K = u * v₀ := ex2_eq_mul_row hKH
  refine ⟨?_, ?_⟩
  · have hKM : kmMatrix ex2A ex2C K =
        Matrix.fromBlocks u 0 0 u *
          Matrix.fromRows v₀ (v₀ * ex2C * ex2A * leftPseudoInv ex2C) := by
      rw [kmMatrix_def, hK]; ext (i | i) j <;> simp [Matrix.mul_apply, Matrix.mul_assoc]
    rw [hKM]
    calc (Matrix.fromBlocks u 0 0 u *
            Matrix.fromRows v₀ (v₀ * ex2C * ex2A * leftPseudoInv ex2C)).rank
        ≤ (Matrix.fromRows v₀ (v₀ * ex2C * ex2A * leftPseudoInv ex2C)).rank :=
          Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card (Fin 1 ⊕ Fin 1) := Matrix.rank_le_card_height _
      _ = 2 := by decide
  · have hKCG : K * ex2C * ex2G = u * (v₀ * ex2C * ex2G) := by
      rw [hK]; simp only [Matrix.mul_assoc]
    rw [hKCG]
    calc (u * (v₀ * ex2C * ex2G)).rank
        ≤ (v₀ * ex2C * ex2G).rank := Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_height _
      _ = 1 := by decide

/-- Uniform rank upper bounds on `designMat`, `designMatQ`, and `designMatR` for arbitrary row
dimension `r` whenever `K * H = 0` in the second numerical example. -/
theorem ex2_general_designMat_rank_bounds {r : Type*} {K : Matrix r (Fin 3) ℝ}
    (hKH : K * decouplingMat ex2A ex2B ex2C ex2D = 0) :
    (designMat ex2A ex2G ex2C K).rank ≤ 2 ∧
      (designMatQ ex2G ex2C K).rank ≤ 1 ∧
      (designMatR ex2A ex2C K).rank ≤ 2 := by
  let u : Matrix r (Fin 1) ℝ := Matrix.of fun i _ ↦ K i 0
  let v₀ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), -1, 1]]
  have hkb : kronBar K = (u ⊗ₖ u) * kronBar v₀ := by
    rw [kronBar_def, kronBar_def, ex2_eq_mul_row hKH, mul_kronecker_mul]
  have hQ : (designMatQ ex2G ex2C K).rank ≤ 1 := by
    rw [designMatQ_def, hkb, Matrix.mul_assoc]
    calc ((u ⊗ₖ u) * (kronBar v₀ * calA₁ ex2C ex2G)).rank
        ≤ (kronBar v₀ * calA₁ ex2C ex2G).rank := Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card (Fin 1 × Fin 1) := Matrix.rank_le_card_height _
      _ = 1 := by decide
  have hD : (designMat ex2A ex2G ex2C K).rank ≤ 2 := by
    have hfac : designMat ex2A ex2G ex2C K =
        Matrix.fromBlocks (u ⊗ₖ u) 0 0 (u ⊗ₖ u) * designMat ex2A ex2G ex2C v₀ := by
      rw [designMat_eq_fromBlocks, designMat_eq_fromBlocks, Matrix.fromBlocks_multiply, hkb]
      simp [Matrix.mul_assoc, Matrix.mul_neg]
    rw [hfac]
    calc (Matrix.fromBlocks (u ⊗ₖ u) 0 0 (u ⊗ₖ u) * designMat ex2A ex2G ex2C v₀).rank
        ≤ (designMat ex2A ex2G ex2C v₀).rank := Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) := Matrix.rank_le_card_height _
      _ = 2 := by decide
  have hR : (designMatR ex2A ex2C K).rank ≤ 2 := by
    refine le_trans ?_ hD
    rw [designMat_eq_fromCols]; exact rank_le_rank_fromCols_right _ _
  exact ⟨hD, hQ, hR⟩

private lemma ex2K_mul_cam :
    ex2K * (ex2C * ex2A * leftPseudoInv ex2C) =
      Matrix.of ![![4 / 3, -2, 2 / 3], ![8 / 3, -4, 4 / 3], ![4, -6, 2]] := by
  rw [leftPseudoInv_ex2C]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num

/-- Exact ranks and Proposition 3(ii) rank inequality for the concrete matrix `ex2K` in the second
numerical example: `ex2K * H = 0`, `rank(K_M) = 2`, `rank(K C G) = 1`, `rank(designMat) = 2`,
`rank(designMatQ) = 1`, `rank(designMatR) = 2`, and `rank(H) + 2 ≠ rank([H, C G])` (`4 ≠ 3`). -/
theorem ex2_K_ranks :
    ex2K * decouplingMat ex2A ex2B ex2C ex2D = 0 ∧
      (kmMatrix ex2A ex2C ex2K).rank = 2 ∧
      (ex2K * ex2C * ex2G).rank = 1 ∧
      (designMat ex2A ex2G ex2C ex2K).rank = 2 ∧
      (designMatQ ex2G ex2C ex2K).rank = 1 ∧
      (designMatR ex2A ex2C ex2K).rank = 2 ∧
      (decouplingMat ex2A ex2B ex2C ex2D).rank + 2 ≠
        (Matrix.fromCols (decouplingMat ex2A ex2B ex2C ex2D) (ex2C * ex2G)).rank := by
  have hKH : ex2K * decouplingMat ex2A ex2B ex2C ex2D = 0 := by
    rw [ex2_mul_decouplingMat_eq_zero_iff]; intro i; fin_cases i <;> simp
  obtain ⟨hKM_le, hKCG_le⟩ := ex2_general_rank_bounds hKH
  obtain ⟨hDes_le, _, hDesR_le⟩ := ex2_general_designMat_rank_bounds hKH
  have hKM_ge : 2 ≤ (kmMatrix ex2A ex2C ex2K).rank := by
    have hcam : ex2K * ex2C * ex2A * leftPseudoInv ex2C =
        Matrix.of ![![4 / 3, -2, 2 / 3], ![8 / 3, -4, 4 / 3], ![4, -6, 2]] := by
      simpa only [Matrix.mul_assoc] using ex2K_mul_cam
    rw [kmMatrix_def, hcam]
    refine le_rank_of_left_inv_submatrix _
      ![Sum.inl 0, Sum.inr 0] ![0, 2] (Matrix.of ![![-1, 3 / 2], ![2, -3 / 2]]) ?_
    intro a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two] <;> norm_num
  have hKCG_ge : 1 ≤ (ex2K * ex2C * ex2G).rank := by
    refine le_rank_of_left_inv_submatrix (ex2K * ex2C * ex2G) ![0] ![0]
      (Matrix.of ![![-1 / 4]]) ?_
    intro a b; fin_cases a; fin_cases b
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  have hKCG_eq : (ex2K * ex2C * ex2G).rank = 1 := le_antisymm hKCG_le hKCG_ge
  have hDesQ_eq : (designMatQ ex2G ex2C ex2K).rank = 1 := by
    rw [designMatQ_eq_kronecker, Matrix.rank_kronecker, hKCG_eq]
  have hDesR_ge : 2 ≤ (designMatR ex2A ex2C ex2K).rank := by
    rw [designMatR_def, kronBar_mul_calA₂, kronBar_mul_one_kronecker, ex2K_mul_cam]
    refine le_rank_of_left_inv_submatrix _
      ![Sum.inl (0, 0), Sum.inr (0, 0)] ![(0, 0), (0, 2)]
      (Matrix.of ![![-1, -17 / 6], ![2, 25 / 6]]) ?_
    intro a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two] <;> norm_num
  have hDesR_eq : (designMatR ex2A ex2C ex2K).rank = 2 := le_antisymm hDesR_le hDesR_ge
  have hDes_eq : (designMat ex2A ex2G ex2C ex2K).rank = 2 := by
    refine le_antisymm hDes_le (le_trans hDesR_ge ?_)
    rw [designMat_eq_fromCols]; exact rank_le_rank_fromCols_right _ _
  have hHCG_le :
      (Matrix.fromCols (decouplingMat ex2A ex2B ex2C ex2D) (ex2C * ex2G)).rank ≤ 3 := by
    simpa using
      (Matrix.fromCols (decouplingMat ex2A ex2B ex2C ex2D) (ex2C * ex2G)).rank_le_card_height
  have hne : (decouplingMat ex2A ex2B ex2C ex2D).rank + 2 ≠
      (Matrix.fromCols (decouplingMat ex2A ex2B ex2C ex2D) (ex2C * ex2G)).rank := by
    rw [ex2_decouplingMat_eq.2]; omega
  exact ⟨hKH, le_antisymm hKM_le hKM_ge, hKCG_eq, hDes_eq, hDesQ_eq, hDesR_eq, hne⟩

end Example2

/-! ### 3. Third numerical example: Case (b) with unique identifiability of `Q` -/

section Example3

/-- State matrix $A = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ in `\label{exten_delay}`. -/
def ex3A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
/-- Definitional unfolding of `ex3A`. -/
theorem ex3A_def : ex3A = Matrix.of ![![1, 1], ![0, 1]] := by rfl
/-- Entrywise evaluation of `ex3A`. -/
@[simp, grind =] theorem ex3A_apply (i j : Fin 2) : ex3A i j = ![![1, 1], ![0, 1]] i j := by rfl

/-- Unknown-input matrix $B = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$ in `\label{exten_delay}`. -/
def ex3B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
/-- Definitional unfolding of `ex3B`. -/
theorem ex3B_def : ex3B = Matrix.of ![![1], ![0]] := by rfl
/-- Entrywise evaluation of `ex3B`. -/
@[simp, grind =] theorem ex3B_apply (i : Fin 2) (j : Fin 1) :
    ex3B i j = ![![1], ![0]] i j := by rfl

/-- Shaping matrix $G = \begin{bmatrix} 1 \\ 4 \end{bmatrix}$ in `\label{exten_delay}`. -/
def ex3G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![4]]
/-- Definitional unfolding of `ex3G`. -/
theorem ex3G_def : ex3G = Matrix.of ![![1], ![4]] := by rfl
/-- Entrywise evaluation of `ex3G`. -/
@[simp, grind =] theorem ex3G_apply (i : Fin 2) (j : Fin 1) :
    ex3G i j = ![![1], ![4]] i j := by rfl

/-- Output matrix $C = \begin{bmatrix} 1 & -2 \\ 1 & 1 \\ -2 & 1 \end{bmatrix}$ in
`\label{exten_delay}`. -/
def ex3C : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, -2], ![1, 1], ![-2, 1]]
/-- Definitional unfolding of `ex3C`. -/
theorem ex3C_def : ex3C = Matrix.of ![![1, -2], ![1, 1], ![-2, 1]] := by rfl
/-- Entrywise evaluation of `ex3C`. -/
@[simp, grind =] theorem ex3C_apply (i : Fin 3) (j : Fin 2) :
    ex3C i j = ![![1, -2], ![1, 1], ![-2, 1]] i j := by rfl

/-- Vanishing direct feedthrough matrix $D = 0$ for the third example of `\label{exten_delay}`. -/
def ex3D : Matrix (Fin 3) (Fin 1) ℝ := 0
/-- Definitional unfolding of `ex3D`. -/
theorem ex3D_def : ex3D = 0 := by rfl
/-- Entrywise evaluation of `ex3D`. -/
@[simp, grind =] theorem ex3D_apply (i : Fin 3) (j : Fin 1) : ex3D i j = 0 := by rfl

/-- Decoupling matrix $K = \begin{bmatrix} 1 & -1 & 0 \\ 1 & 3 & 2 \\ 2 & 4 & 3 \end{bmatrix}$
in `\label{exten_delay}`. -/
def ex3K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, -1, 0], ![1, 3, 2], ![2, 4, 3]]
/-- Definitional unfolding of `ex3K`. -/
theorem ex3K_def : ex3K = Matrix.of ![![1, -1, 0], ![1, 3, 2], ![2, 4, 3]] := by rfl
/-- Entrywise evaluation of `ex3K`. -/
@[simp, grind =] theorem ex3K_apply (i j : Fin 3) :
    ex3K i j = ![![1, -1, 0], ![1, 3, 2], ![2, 4, 3]] i j := by rfl

private lemma ex3C_eq_ex2C : ex3C = ex2C := rfl
private lemma ex3C_rank : ex3C.rank = 2 := by rw [ex3C_eq_ex2C]; exact ex2C_rank
private lemma leftPseudoInv_ex3C :
    leftPseudoInv ex3C = Matrix.of ![![0, 1 / 3, -1 / 3], ![-1 / 3, 1 / 3, 0]] := by
  rw [ex3C_eq_ex2C]; exact leftPseudoInv_ex2C
private lemma ex3C_mul_ex3B : ex3C * ex3B = Matrix.of ![![1], ![1], ![-2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Plant admissibility, full column rank of `ex3C`, and Case (b) membership for the third
numerical example. -/
theorem ex3_admissible :
    IsAdmissiblePlant ex3A ex3G ex3C ∧ ex3C.rank = 2 ∧ IsCaseB ex3A ex3B ex3C ex3D := by
  have hC : ex3C.rank = Fintype.card (Fin 2) := by simpa using ex3C_rank
  have hG : ex3G.rank = Fintype.card (Fin 1) := by
    simpa using rank_col_fin1_eq_one ex3G (i₀ := 0) (by simp)
  have hAdm : IsAdmissiblePlant ex3A ex3G ex3C :=
    isAdmissiblePlant_iff.mpr ⟨isDetectable_of_rank_eq_card ex3A hC, by decide, hG⟩
  have hCaseB : IsCaseB ex3A ex3B ex3C ex3D := by
    rw [isCaseB_iff, ex3C_mul_ex3B, ex3D_def]
    refine ⟨fun h0 ↦ ?_, rfl⟩
    have h := congrFun (congrFun h0 0) 0; simp at h
  exact ⟨hAdm, ex3C_rank, hCaseB⟩

/-- Explicit decoupling matrix $H = \begin{bmatrix} 1 & 0 \\ 1 & 0 \\ -2 & 0 \end{bmatrix}$ and
its rank `1` for the third numerical example. -/
theorem ex3_decouplingMat_eq :
    decouplingMat ex3A ex3B ex3C ex3D = Matrix.fromCols (Matrix.of ![![1], ![1], ![-2]]) 0 ∧
      (decouplingMat ex3A ex3B ex3C ex3D).rank = 1 := by
  have hH : decouplingMat ex3A ex3B ex3C ex3D =
      Matrix.fromCols (Matrix.of ![![1], ![1], ![-2]]) 0 := by
    rw [decouplingMat_def, ex3D_def, Matrix.mul_zero, sub_zero, ex3C_mul_ex3B]
  refine ⟨hH, ?_⟩
  rw [hH, Matrix.rank_fromCols_zero_right]
  exact rank_col_fin1_eq_one (Matrix.of ![![1], ![1], ![-2]]) (i₀ := 0) (by simp)

/-- For any row index type `r`, `K * H = 0` in the third numerical example holds if and only if
every row of `K` satisfies `K i 0 + K i 1 - 2 * K i 2 = 0`. -/
theorem ex3_mul_decouplingMat_eq_zero_iff {r : Type*} (K : Matrix r (Fin 3) ℝ) :
    K * decouplingMat ex3A ex3B ex3C ex3D = 0 ↔
      ∀ i, K i 0 + K i 1 - 2 * K i 2 = 0 := by
  rw [ex3_decouplingMat_eq.1, Matrix.mul_fromCols, Matrix.mul_zero]
  constructor
  · intro h i
    have hc := congrFun (congrFun h i) (Sum.inl 0)
    simp [Matrix.mul_apply, Fin.sum_univ_three] at hc; linarith
  · intro h
    ext i (j | j) <;> fin_cases j
    · have hi := h i; simp [Matrix.mul_apply, Fin.sum_univ_three]; linarith
    · simp

/-- In the third numerical example, for arbitrary row index type `r` and any `K` satisfying
`K * H = 0`, the vector `![1, 1, -2]` lies in the right kernel of `kmMatrix ex3A ex3C K`, forcing
`(kmMatrix ex3A ex3C K).rank ≤ 2` (`< 3`). -/
theorem ex3_general_kmMatrix_rank_le {r : Type*} {K : Matrix r (Fin 3) ℝ}
    (hKH : K * decouplingMat ex3A ex3B ex3C ex3D = 0) :
    (kmMatrix ex3A ex3C K).rank ≤ 2 := by
  let w : Fin 3 → ℝ := ![1, 1, -2]
  have hKw : K *ᵥ w = 0 := by
    ext i
    have hi := (ex3_mul_decouplingMat_eq_zero_iff K).mp hKH i
    simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linarith
  have hCAMw : (ex3C * ex3A * leftPseudoInv ex3C) *ᵥ w = w := by
    rw [leftPseudoInv_ex3C]
    ext i; fin_cases i <;>
      simp [w, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
      <;> norm_num
  have hker : w ∈ LinearMap.ker (kmMatrix ex3A ex3C K).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, kmMatrix_def]
    ext (i | i)
    · simpa [Matrix.fromRows_mulVec] using congrFun hKw i
    · have h2 : (K * ex3C * ex3A * leftPseudoInv ex3C) *ᵥ w = 0 := by
        calc (K * ex3C * ex3A * leftPseudoInv ex3C) *ᵥ w
            = K *ᵥ ((ex3C * ex3A * leftPseudoInv ex3C) *ᵥ w) := by
                simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = K *ᵥ w := by rw [hCAMw]
          _ = 0 := hKw
      simpa [Matrix.fromRows_mulVec] using congrFun h2 i
  have hw_ne : (⟨w, hker⟩ : ↥(LinearMap.ker (kmMatrix ex3A ex3C K).mulVecLin)) ≠ 0 := by
    intro h0; have hc := congrFun (congrArg Subtype.val h0) 0; simp [w] at hc
  have hpos : 0 < Module.finrank ℝ ↥(LinearMap.ker (kmMatrix ex3A ex3C K).mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨w, hker⟩, hw_ne⟩
  have hnull := LinearMap.finrank_range_add_finrank_ker (kmMatrix ex3A ex3C K).mulVecLin
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
  omega

/-- Increasing the row dimension `r` of `K` in the third numerical example can never make either
`designMatR` or `designMat` achieve full column rank when `K * H = 0`. -/
theorem ex3_general_not_fullColRank {r : Type*} {K : Matrix r (Fin 3) ℝ}
    (hKH : K * decouplingMat ex3A ex3B ex3C ex3D = 0) :
    (designMatR ex3A ex3C K).rank < Fintype.card (Fin 3 × Fin 3) ∧
      (designMat ex3A ex3G ex3C K).rank < Fintype.card ((Fin 1 × Fin 1) ⊕ (Fin 3 × Fin 3)) := by
  have hKM := ex3_general_kmMatrix_rank_le hKH
  have hR_ne : (designMatR ex3A ex3C K).rank ≠ Fintype.card (Fin 3 × Fin 3) := by
    intro hR
    have hfull := prop4_designMatR_necessary ex3A ex3C K hR
    rw [Fintype.card_fin] at hfull; omega
  refine ⟨lt_of_le_of_ne (Matrix.rank_le_card_width _) hR_ne,
    lt_of_le_of_ne (Matrix.rank_le_card_width _) fun hD ↦ hR_ne ?_⟩
  have hinjD : Function.Injective (designMat ex3A ex3G ex3C K).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective _).mp hD
  rw [Matrix.rank_eq_card_iff_mulVec_injective]
  intro v₁ v₂ hv
  have h0 : designMat ex3A ex3G ex3C K *ᵥ Sum.elim 0 v₁ =
      designMat ex3A ex3G ex3C K *ᵥ Sum.elim 0 v₂ := by
    rw [designMat_eq_fromCols, Matrix.fromCols_mulVec, Matrix.fromCols_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.mulVec_zero, zero_add, zero_add, hv]
  ext ij; exact congrFun (hinjD h0) (Sum.inr ij)

private lemma ex3K_mul_cam :
    ex3K * (ex3C * ex3A * leftPseudoInv ex3C) =
      Matrix.of ![![1, -1, 0], ![-1, 1, 0], ![-1, 1, 0]] := by
  rw [leftPseudoInv_ex3C]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num

private lemma ex3_designMatR_rank_le_four : (designMatR ex3A ex3C ex3K).rank ≤ 4 := by
  let U₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 2], ![2, 3]]
  let U₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0], ![-1, 0]]
  let V : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, -1, 0], ![0, 2, 1]]
  have hK : ex3K = U₁ * V := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₁, V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hKCAM : ex3K * (ex3C * ex3A * leftPseudoInv ex3C) = U₂ * V := by
    rw [ex3K_mul_cam]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₂, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hfac : designMatR ex3A ex3C ex3K =
      Matrix.fromRows ((U₁ ⊗ₖ U₁) + (U₂ ⊗ₖ U₂)) (-(U₁ ⊗ₖ U₂)) * (V ⊗ₖ V) := by
    rw [designMatR_def, kronBar_mul_calA₂, kronBar_mul_one_kronecker, hKCAM, hK,
      mul_kronecker_mul, mul_kronecker_mul, mul_kronecker_mul, ← Matrix.add_mul]
    ext (i | i) j <;> simp [Matrix.fromRows_mul]
  rw [hfac]
  calc (Matrix.fromRows ((U₁ ⊗ₖ U₁) + (U₂ ⊗ₖ U₂)) (-(U₁ ⊗ₖ U₂)) * (V ⊗ₖ V)).rank
      ≤ (V ⊗ₖ V).rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (Fin 2 × Fin 2) := Matrix.rank_le_card_height _
    _ = 4 := by decide

/-- Exact ranks, full left annihilator property, and Proposition 3(iii) rank identity for the
concrete matrix `ex3K` in the third numerical example: `ex3K * H = 0`, `IsFullLeftAnnihilator`,
`rank(K_M) = 2`, `rank(K C G) = 1`, `rank(designMat) = 5` (on `18 × 10`),
`rank(designMatQ) = 1` (full column rank on `9 × 1`), `rank(designMatR) = 4` (on `18 × 9`), and
`ex3B.rank + 1 = (Matrix.fromCols ex3B ex3G).rank` (`1 + 1 = 2`). -/
theorem ex3_K_ranks :
    ex3K * decouplingMat ex3A ex3B ex3C ex3D = 0 ∧
      IsFullLeftAnnihilator ex3K (decouplingMat ex3A ex3B ex3C ex3D) ∧
      (kmMatrix ex3A ex3C ex3K).rank = 2 ∧
      (ex3K * ex3C * ex3G).rank = 1 ∧
      (designMat ex3A ex3G ex3C ex3K).rank = 5 ∧
      (designMatQ ex3G ex3C ex3K).rank = 1 ∧
      (designMatR ex3A ex3C ex3K).rank = 4 ∧
      ex3B.rank + 1 = (Matrix.fromCols ex3B ex3G).rank := by
  have hKH : ex3K * decouplingMat ex3A ex3B ex3C ex3D = 0 := by
    rw [ex3_mul_decouplingMat_eq_zero_iff]; intro i; fin_cases i <;> simp <;> norm_num
  have hK_ge : 2 ≤ ex3K.rank := by
    refine le_rank_of_left_inv_submatrix ex3K ![0, 1] ![0, 1]
      (Matrix.of ![![3 / 4, 1 / 4], ![-1 / 4, 1 / 4]]) ?_
    intro a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two] <;> norm_num
  have hKM_le : (kmMatrix ex3A ex3C ex3K).rank ≤ 2 := ex3_general_kmMatrix_rank_le hKH
  have hKM_ge : 2 ≤ (kmMatrix ex3A ex3C ex3K).rank := by
    refine le_rank_of_left_inv_submatrix (kmMatrix ex3A ex3C ex3K)
      ![Sum.inl 0, Sum.inl 1] ![0, 1] (Matrix.of ![![3 / 4, 1 / 4], ![-1 / 4, 1 / 4]]) ?_
    intro a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two] <;> norm_num
  have hK_le : ex3K.rank ≤ 2 := by
    have hH_rank := ex3_decouplingMat_eq.2
    have hnull := LinearMap.finrank_range_add_finrank_ker ex3K.mulVecLin
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
    have hle : LinearMap.range (decouplingMat ex3A ex3B ex3C ex3D).mulVecLin ≤
        LinearMap.ker ex3K.mulVecLin := by
      rintro y ⟨v, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, hKH, Matrix.zero_mulVec]
    have hfin := Submodule.finrank_mono hle
    change (decouplingMat ex3A ex3B ex3C ex3D).rank ≤ _ at hfin
    omega
  have hAnn : IsFullLeftAnnihilator ex3K (decouplingMat ex3A ex3B ex3C ex3D) := by
    rw [isFullLeftAnnihilator_iff, le_antisymm hK_le hK_ge, ex3_decouplingMat_eq.2]
    exact ⟨hKH, rfl⟩
  have hKCG_eq : (ex3K * ex3C * ex3G).rank = 1 := by
    refine rank_col_fin1_eq_one (ex3K * ex3C * ex3G) (i₀ := 0) ?_
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  have hDesQ_eq : (designMatQ ex3G ex3C ex3K).rank = 1 := by
    rw [designMatQ_eq_kronecker, Matrix.rank_kronecker, hKCG_eq]
  have hDesR_ge : 4 ≤ (designMatR ex3A ex3C ex3K).rank := by
    rw [designMatR_def, kronBar_mul_calA₂, kronBar_mul_one_kronecker, ex3K_mul_cam]
    refine le_rank_of_left_inv_submatrix _
      ![Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (1, 0), Sum.inl (1, 1)]
      ![(0, 0), (0, 1), (1, 0), (1, 1)]
      (Matrix.of ![![7 / 16, 3 / 16, 3 / 16, 1 / 16],
        ![-1 / 16, 3 / 16, -1 / 16, 1 / 16],
        ![-1 / 16, -1 / 16, 3 / 16, 1 / 16],
        ![-1 / 16, -1 / 16, -1 / 16, 1 / 16]]) ?_
    intro a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four] <;> norm_num
  have hDesR_eq : (designMatR ex3A ex3C ex3K).rank = 4 :=
    le_antisymm ex3_designMatR_rank_le_four hDesR_ge
  have hDes_le : (designMat ex3A ex3G ex3C ex3K).rank ≤ 5 := by
    rw [designMat_eq_fromCols]
    calc (Matrix.fromCols (Matrix.fromRows (designMatQ ex3G ex3C ex3K) 0)
            (designMatR ex3A ex3C ex3K)).rank
        ≤ (Matrix.fromRows (designMatQ ex3G ex3C ex3K) 0).rank +
            (designMatR ex3A ex3C ex3K).rank := rank_fromCols_le_add _ _
      _ ≤ Fintype.card (Fin 1 × Fin 1) + 4 := by
          rw [hDesR_eq]; exact Nat.add_le_add_right (Matrix.rank_le_card_width _) 4
      _ = 5 := by decide
  have hDes_ge : 5 ≤ (designMat ex3A ex3G ex3C ex3K).rank := by
    have hKCG_val : ex3K * ex3C * ex3G = Matrix.of ![![-12], ![12], ![12]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
    rw [designMat_eq_fromBlocks, ← designMatQ_def, designMatQ_eq_kronecker, hKCG_val,
      kronBar_mul_calA₂, kronBar_mul_one_kronecker, ex3K_mul_cam]
    refine le_rank_of_left_inv_submatrix _
      ![Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (1, 0), Sum.inl (1, 1), Sum.inr (0, 0)]
      ![Sum.inl (0, 0), Sum.inr (0, 0), Sum.inr (0, 1), Sum.inr (1, 0), Sum.inr (1, 1)]
      (Matrix.of ![![1 / 144, 0, 0, 0, 1 / 72],
        ![5 / 16, 3 / 16, 3 / 16, 1 / 16, -1 / 4],
        ![1 / 16, 3 / 16, -1 / 16, 1 / 16, 1 / 4],
        ![1 / 16, -1 / 16, 3 / 16, 1 / 16, 1 / 4],
        ![-3 / 16, -1 / 16, -1 / 16, 1 / 16, -1 / 4]]) ?_
    intro a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_five] <;> norm_num
  have hB_rank : ex3B.rank = 1 := rank_col_fin1_eq_one ex3B (i₀ := 0) (by simp)
  have hBG_rank : (Matrix.fromCols ex3B ex3G).rank = 2 := by
    refine le_antisymm (by simpa using (Matrix.fromCols ex3B ex3G).rank_le_card_width) ?_
    refine le_rank_of_left_inv_submatrix (Matrix.fromCols ex3B ex3G) id ![Sum.inl 0, Sum.inr 0]
      (Matrix.of ![![1, -1 / 4], ![0, 1 / 4]]) ?_
    intro a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
  exact ⟨hKH, hAnn, le_antisymm hKM_le hKM_ge, hKCG_eq, le_antisymm hDes_le hDes_ge, hDesQ_eq,
    hDesR_eq, by rw [hB_rank, hBG_rank]⟩

/-! ### 4. Stationary white-noise realization and unique `Q` recovery for Example 3 -/

/-- True scalar process-noise covariance $Q = 1$ in the simulation setup of `\label{exten_delay}`.
-/
def ex3Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
/-- Definitional unfolding of `ex3Q`. -/
theorem ex3Q_def : ex3Q = Matrix.of ![![(1 : ℝ)]] := by rfl
/-- Entrywise evaluation of `ex3Q`. -/
@[simp, grind =] theorem ex3Q_apply (i j : Fin 1) : ex3Q i j = ![![(1 : ℝ)]] i j := by rfl

/-- True measurement-noise covariance $R = 0.1 I_3$ in the simulation setup of
`\label{exten_delay}`. -/
noncomputable def ex3R : Matrix (Fin 3) (Fin 3) ℝ := (1 / 10 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
/-- Definitional unfolding of `ex3R`. -/
theorem ex3R_def : ex3R = (1 / 10 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
/-- Entrywise evaluation of `ex3R`. -/
@[simp, grind =]
theorem ex3R_apply (i j : Fin 3) :
    ex3R i j = ((1 / 10 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j := by rfl

/-- **End-to-end stationary white-noise realization and unique `Q` recovery for Example 3**:
with true covariances `ex3Q = Matrix.of ![![(1 : ℝ)]]` and `ex3R = (1 / 10 : ℝ) • 1`, for every
initial mean `m₀`, positive semidefinite initial covariance `P₀`, and arbitrary deterministic
unknown input sequence `d : ℕ → Fin 1 → ℝ`, there exists a probability space `(Ω, P)` carrying a
stationary second-order white-noise realization `(x₀, w, v)` whose decoupled measurement
differences `z_k` have zero mean, exact lag-0 covariance `autoCovZero`, exact lag-1
cross-covariance `autoCovOne`, vanishing lag-`≥ 2` cross-covariances, and uniquely determine
`ex3Q` (hence `ex3Q.vec`) from `autoCovZero` via the full-column-rank design matrix
`designMatQ ex3G ex3C ex3K`. -/
theorem ex3_stochastic_realization (m₀ : Fin 2 → ℝ) {P₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hP₀ : P₀.PosSemidef) (d : ℕ → Fin 1 → ℝ) :
    ex3Q.PosSemidef ∧ ex3R.PosDef ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (x₀ : Ω → Fin 2 → ℝ) (w : ℕ → Ω → Fin 1 → ℝ) (v : ℕ → Ω → Fin 3 → ℝ),
        IsSecondOrderRealization m₀ P₀ (fun _ ↦ ex3Q) (fun _ ↦ ex3R) P x₀ w v ∧
        (∀ k : ℕ, vecMean P (fun ω ↦ decoupledMeasDiff ex3A ex3C ex3K
            (fun t ↦ plantOutput ex3A ex3B ex3G ex3C ex3D d x₀ w v t ω) k) = 0) ∧
        (∀ k : ℕ, vecCov P (fun ω ↦ decoupledMeasDiff ex3A ex3C ex3K
            (fun t ↦ plantOutput ex3A ex3B ex3G ex3C ex3D d x₀ w v t ω) k) =
          autoCovZero ex3A ex3G ex3C ex3K ex3Q ex3R) ∧
        (∀ k : ℕ, vecCrossCov P
            (fun ω ↦ decoupledMeasDiff ex3A ex3C ex3K
              (fun t ↦ plantOutput ex3A ex3B ex3G ex3C ex3D d x₀ w v t ω) (k + 1))
            (fun ω ↦ decoupledMeasDiff ex3A ex3C ex3K
              (fun t ↦ plantOutput ex3A ex3B ex3G ex3C ex3D d x₀ w v t ω) k) =
          autoCovOne ex3A ex3C ex3K ex3R) ∧
        (∀ k j : ℕ, 2 ≤ j → vecCrossCov P
            (fun ω ↦ decoupledMeasDiff ex3A ex3C ex3K
              (fun t ↦ plantOutput ex3A ex3B ex3G ex3C ex3D d x₀ w v t ω) (k + j))
            (fun ω ↦ decoupledMeasDiff ex3A ex3C ex3K
              (fun t ↦ plantOutput ex3A ex3B ex3G ex3C ex3D d x₀ w v t ω) k) = 0) ∧
        (∀ Q' : Matrix (Fin 1) (Fin 1) ℝ,
          designMatQ ex3G ex3C ex3K *ᵥ Q'.vec =
              (autoCovZero ex3A ex3G ex3C ex3K ex3Q ex3R).vec -
                (kronBar ex3K * calA₂ ex3A ex3C) *ᵥ ex3R.vec ↔
            Q' = ex3Q) := by
  have hQ_one : ex3Q = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by ext i j; fin_cases i; fin_cases j; rfl
  have hQ_psd : ex3Q.PosSemidef := by rw [hQ_one]; exact Matrix.PosSemidef.one
  have hR_pd : ex3R.PosDef := by
    rw [ex3R_def]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 10)
  obtain ⟨Ω, mΩ, P, hP, x₀, w, v, hSO⟩ :=
    exists_secondOrderRealization_stationary m₀ hP₀ hQ_psd hR_pd.posSemidef
  have hC : ex3C.rank = Fintype.card (Fin 2) := by simpa using ex3_admissible.2.1
  have hKH : ex3K * decouplingMat ex3A ex3B ex3C ex3D = 0 := ex3_K_ranks.1
  have hQ_rank : (designMatQ ex3G ex3C ex3K).rank = Fintype.card (Fin 1 × Fin 1) := by
    simpa using ex3_K_ranks.2.2.2.2.2.1
  have hinjQ : Function.Injective (designMatQ ex3G ex3C ex3K).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective _).mp hQ_rank
  refine ⟨hQ_psd, hR_pd, Ω, mΩ, P, hP, x₀, w, v, hSO,
    fun k ↦ vecMean_decoupledMeasDiff_eq_zero ex3A ex3B ex3G ex3D d hC hKH hSO k,
    fun k ↦ vecCov_decoupledMeasDiff ex3A ex3B ex3G ex3D d hC hKH hSO k,
    fun k ↦ vecCrossCov_decoupledMeasDiff_succ ex3A ex3B ex3G ex3D d hC hKH hSO k,
    fun k j hj ↦
      vecCrossCov_decoupledMeasDiff_add_of_two_le ex3A ex3B ex3G ex3D d hC hKH hSO k hj,
    fun Q' ↦ ?_⟩
  rw [← designMatQ_mulVec_vec ex3A ex3G ex3C ex3K ex3Q ex3R]
  exact ⟨fun h ↦ Matrix.vec_inj.mp (hinjQ h), fun h ↦ by rw [h]⟩

end Example3

end Papers.arxiv_2209_07104
