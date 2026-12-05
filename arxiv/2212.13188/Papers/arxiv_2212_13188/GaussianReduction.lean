module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Arthur Sidorenko, "An
   Axiomatic Viewpoint on the Rogers--Veraart and Suzuki--Elsinger Models of Systemic Risk",
   arXiv:2212.13188 (v1), https://arxiv.org/abs/2212.13188v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13188.FixedPoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gaussian Reduction Step for Maximal Clearing Pairs (`arXiv:2212.13188`, Section 4)

Foundational lemmas and single-step Gaussian elimination reduction for the maximal clearing pair
`(p*, V*)` when `α = β = γ ∈ [0, 1]` and `‖Θ‖_∞ < 1`, proved under standard Lean axioms
(`Kabanov-Sidorenko.tex`, lines 504–570):

- **Row-sum norm `< 1` (`‖Θ‖_∞ < 1`)**:
  `isRowSubstochastic_of_rowSum_lt_one`, `no_eig_one_of_rowSum_lt_one`.
- **Base case (all banks solvent at `l`)**:
  `maximalClearingPair_eq_of_le_assets_at_liab`.
- **Equivariance under index permutations**:
  `transpose_submatrix_mulVec`, `submatrix_mulVec_comp`,
  `isRowSubstochastic_submatrix_equiv`, `no_eig_one_submatrix_equiv`,
  `equitySol_comp_equiv`, `isMaximalSystemSol_comp_equiv`, `maximalClearingPair_comp_equiv`.
- **Pivot elimination definitions and invariant preservation on `Fin (n + 1)`**:
  `pivotDiag_lt_one`, `gaussStepCash`, `gaussStepLiab`, `gaussStepRel`, `gaussStepCross`,
  `gaussLiftPair`, `gaussStepCash_nonneg`, `gaussStepLiab_nonneg`,
  `gaussStepRel_isRowSubstochastic`, `gaussStepCross_nonneg`, `gaussStepCross_rowSum_lt_one`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_13188

/-! ### 1. Row-sum norm `< 1` (`‖Θ‖_∞ < 1`) -/

section RowSumNorm

/-- A nonnegative square matrix whose row sums are strictly less than `1` is row-substochastic. -/
theorem isRowSubstochastic_of_rowSum_lt_one {ι : Type*} [Fintype ι] {Θ : Matrix ι ι ℝ}
    (hΘ : ∀ i j, 0 ≤ Θ i j) (hsum : ∀ i, ∑ j, Θ i j < 1) :
    Θ.IsRowSubstochastic :=
  Matrix.isRowSubstochastic_of_rowSum_lt_one hΘ hsum

/-- A nonnegative square matrix with all row sums strictly less than `1` does not have eigenvalue
`1` (covering both empty and nonempty finite index types). -/
theorem no_eig_one_of_rowSum_lt_one {ι : Type*} [Fintype ι] {Θ : Matrix ι ι ℝ}
    (hΘ : ∀ i j, 0 ≤ Θ i j) (hsum : ∀ i, ∑ j, Θ i j < 1) :
    ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0 :=
  Matrix.no_eig_one_of_rowSum_lt_one hΘ hsum

end RowSumNorm

/-! ### 2. Base case: all banks solvent at `l` -/

section BaseCase

/-- **Base case**: if every bank satisfies `l i ≤ e i + (Pᵀ *ᵥ l) i + (Θᵀ *ᵥ H(l)) i`, then the
maximal clearing pair is `(l, H(l))`. -/
theorem maximalClearingPair_eq_of_le_assets_at_liab {ι : Type*} [Fintype ι]
    {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1)
    (hfull : ∀ i, l i ≤ e i + (Pᵀ *ᵥ l) i + (Θᵀ *ᵥ equitySol e l P Θ l) i) :
    maximalClearingPair e l P Θ α β γ = (l, equitySol e l P Θ l) := by
  have hgreat := isGreatest_maximalSystemSol he hl hP hΘ hEig hα hβ hγ
  have hmem_l : (l, equitySol e l P Θ l) ∈
      {pv : (ι → ℝ) × (ι → ℝ) | IsMaximalSystemSol e l P Θ α β γ pv.1 pv.2} := by
    rw [Set.mem_ofPred_eq, isMaximalSystemSol_iff_fixedMap he hP hΘ hEig hα hβ hγ]
    refine ⟨⟨hl, le_rfl⟩, ?_, rfl⟩
    rw [fixedMap_true]
    ext i
    simp only [phiOne_apply, not_lt.mpr (hfull i), ↓reduceIte]
  have hle_max : (l, equitySol e l P Θ l) ≤ maximalClearingPair e l P Θ α β γ := hgreat.2 hmem_l
  have hmax_mem : IsMaximalSystemSol e l P Θ α β γ
      (maximalClearingPair e l P Θ α β γ).1 (maximalClearingPair e l P Θ α β γ).2 := hgreat.1
  obtain ⟨hpIcc, _, hVeq⟩ :=
    (isMaximalSystemSol_iff_fixedMap he hP hΘ hEig hα hβ hγ).mp hmax_mem
  have hp_eq : (maximalClearingPair e l P Θ α β γ).1 = l :=
    le_antisymm hpIcc.2 hle_max.1
  exact Prod.ext hp_eq (hVeq.trans (congrArg (equitySol e l P Θ) hp_eq))

end BaseCase

/-! ### 3. Equivariance under index permutations -/

section Equivariance

/-- Compatibility of transpose matrix-vector multiplication with index permutation submatrices. -/
theorem transpose_submatrix_mulVec {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (σ : ι' ≃ ι) (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    (M.submatrix σ σ)ᵀ *ᵥ (x ∘ σ) = (Mᵀ *ᵥ x) ∘ σ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  exact Equiv.sum_comp σ fun j ↦ M j (σ i) * x j

/-- Compatibility of matrix-vector multiplication with index permutation submatrices. -/
theorem submatrix_mulVec_comp {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (σ : ι' ≃ ι) (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    (M.submatrix σ σ) *ᵥ (v ∘ σ) = (M *ᵥ v) ∘ σ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact Equiv.sum_comp σ fun j ↦ M (σ i) j * v j

/-- Row-substochasticity is preserved under simultaneous row/column index equivalences. -/
theorem isRowSubstochastic_submatrix_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (σ : ι' ≃ ι) {Θ : Matrix ι ι ℝ} (hΘ : Θ.IsRowSubstochastic) :
    (Θ.submatrix σ σ).IsRowSubstochastic := by
  rw [Matrix.isRowSubstochastic_iff]
  refine ⟨fun i j ↦ hΘ.nonneg (σ i) (σ j), fun i ↦ ?_⟩
  simp only [Matrix.submatrix_apply]
  rw [Equiv.sum_comp σ fun j ↦ Θ (σ i) j]
  exact hΘ.rowSum_le_one (σ i)

/-- Absence of eigenvalue `1` is preserved under simultaneous row/column index equivalences. -/
theorem no_eig_one_submatrix_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (σ : ι' ≃ ι) {Θ : Matrix ι ι ℝ} (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) :
    ∀ w : ι' → ℝ, (Θ.submatrix σ σ) *ᵥ w = w → w = 0 := by
  intro w hw
  have hw_comp : w = (w ∘ σ.symm) ∘ σ := by
    ext i; simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [hw_comp, submatrix_mulVec_comp] at hw
  have hσ_eq : Θ *ᵥ (w ∘ σ.symm) = w ∘ σ.symm := by
    ext i
    have hi := congrFun hw (σ.symm i)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi
  have hzero := hEig (w ∘ σ.symm) hσ_eq
  ext i
  have hi := congrFun hzero (σ i)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using hi

/-- Equivariance of `equitySol` under any index equivalence `σ : ι' ≃ ι`. -/
theorem equitySol_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (σ : ι' ≃ ι) (e l : ι → ℝ) (P : Matrix ι ι ℝ) {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) (x : ι → ℝ) :
    equitySol (e ∘ σ) (l ∘ σ) (P.submatrix σ σ) (Θ.submatrix σ σ) (x ∘ σ) =
      equitySol e l P Θ x ∘ σ := by
  symm
  refine equitySol_eq (e ∘ σ) (l ∘ σ) (P.submatrix σ σ)
    (isRowSubstochastic_submatrix_equiv σ hΘ) (no_eig_one_submatrix_equiv σ hEig) ?_
  ext i
  have hspec := congrFun (equitySol_spec e l P hΘ hEig x) (σ i)
  simp only [Function.comp_apply, equityMapPos_apply, transpose_submatrix_mulVec] at hspec ⊢
  exact hspec

private lemma phiOne_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (σ : ι' ≃ ι) (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) :
    phiOne (e ∘ σ) (l ∘ σ) (P.submatrix σ σ) (Θ.submatrix σ σ) α β γ (p ∘ σ) (V ∘ σ) =
      phiOne e l P Θ α β γ p V ∘ σ := by
  ext i
  simp only [phiOne_apply, Function.comp_apply, transpose_submatrix_mulVec]

/-- Equivariance of `IsMaximalSystemSol` under any index equivalence `σ : ι' ≃ ι`. -/
theorem isMaximalSystemSol_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (σ : ι' ≃ ι) (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (α β γ : ℝ) (p V : ι → ℝ) :
    IsMaximalSystemSol (e ∘ σ) (l ∘ σ) (P.submatrix σ σ) (Θ.submatrix σ σ) α β γ
        (p ∘ σ) (V ∘ σ) ↔
      IsMaximalSystemSol e l P Θ α β γ p V := by
  simp only [isMaximalSystemSol_iff, phiOne_comp_equiv]
  have hIcc : (p ∘ σ) ∈ Set.Icc 0 (l ∘ σ) ↔ p ∈ Set.Icc 0 l := by
    simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Function.comp_apply]
    exact ⟨fun ⟨h0, hl⟩ ↦ ⟨fun i ↦ by simpa using h0 (σ.symm i),
        fun i ↦ by simpa using hl (σ.symm i)⟩,
      fun ⟨h0, hl⟩ ↦ ⟨fun i ↦ h0 (σ i), fun i ↦ hl (σ i)⟩⟩
  have hV0 : 0 ≤ V ∘ σ ↔ 0 ≤ V := by
    simp only [Pi.le_def, Pi.zero_apply, Function.comp_apply]
    exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
  have hpEq : p ∘ σ = phiOne e l P Θ α β γ p V ∘ σ ↔ p = phiOne e l P Θ α β γ p V :=
    ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (σ.symm i),
     fun h ↦ congrArg (· ∘ σ) h⟩
  have hVEq : (∀ i' : ι', V (σ i') =
      if e (σ i') + ((P.submatrix σ σ)ᵀ *ᵥ (p ∘ σ)) i' +
          ((Θ.submatrix σ σ)ᵀ *ᵥ (V ∘ σ)) i' < l (σ i') then 0
      else max (e (σ i') + ((P.submatrix σ σ)ᵀ *ᵥ (p ∘ σ)) i' +
          ((Θ.submatrix σ σ)ᵀ *ᵥ (V ∘ σ)) i' - l (σ i')) 0) ↔
      (∀ i : ι, V i =
        if e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i < l i then 0
        else max (e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i - l i) 0) := by
    simp only [transpose_submatrix_mulVec, Function.comp_apply]
    exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i' ↦ h (σ i')⟩
  simp only [hIcc, hV0, hpEq, Function.comp_apply, hVEq]

/-- Equivariance of `maximalClearingPair` under any index equivalence `σ : ι' ≃ ι`, justifying the
without-loss-of-generality reordering of a defaulting bank to index `0`. -/
theorem maximalClearingPair_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (σ : ι' ≃ ι) {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    maximalClearingPair (e ∘ σ) (l ∘ σ) (P.submatrix σ σ) (Θ.submatrix σ σ) α β γ =
      ((maximalClearingPair e l P Θ α β γ).1 ∘ σ,
        (maximalClearingPair e l P Θ α β γ).2 ∘ σ) := by
  have he' : 0 ≤ e ∘ σ := fun i ↦ he (σ i)
  have hl' : 0 ≤ l ∘ σ := fun i ↦ hl (σ i)
  have hP' : ∀ i j, 0 ≤ P.submatrix σ σ i j := fun i j ↦ hP (σ i) (σ j)
  have hΘ' := isRowSubstochastic_submatrix_equiv σ hΘ
  have hEig' := no_eig_one_submatrix_equiv σ hEig
  have hgreat := isGreatest_maximalSystemSol he hl hP hΘ hEig hα hβ hγ
  have hgreat' := isGreatest_maximalSystemSol he' hl' hP' hΘ' hEig' hα hβ hγ
  set pair := maximalClearingPair e l P Θ α β γ
  set pair' := maximalClearingPair (e ∘ σ) (l ∘ σ) (P.submatrix σ σ) (Θ.submatrix σ σ) α β γ
  have hmem1 : (pair.1 ∘ σ, pair.2 ∘ σ) ∈
      {pv' | IsMaximalSystemSol (e ∘ σ) (l ∘ σ) (P.submatrix σ σ) (Θ.submatrix σ σ)
        α β γ pv'.1 pv'.2} := by
    rw [Set.mem_ofPred_eq, isMaximalSystemSol_comp_equiv]
    exact hgreat.1
  have hle1 : (pair.1 ∘ σ, pair.2 ∘ σ) ≤ pair' := hgreat'.2 hmem1
  have hmem2 : (pair'.1 ∘ σ.symm, pair'.2 ∘ σ.symm) ∈
      {pv | IsMaximalSystemSol e l P Θ α β γ pv.1 pv.2} := by
    rw [Set.mem_ofPred_eq, ← isMaximalSystemSol_comp_equiv σ]
    have hcomp1 : (pair'.1 ∘ σ.symm) ∘ σ = pair'.1 := by
      ext i; simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have hcomp2 : (pair'.2 ∘ σ.symm) ∘ σ = pair'.2 := by
      ext i; simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hcomp1, hcomp2]
    exact hgreat'.1
  have hle2 : (pair'.1 ∘ σ.symm, pair'.2 ∘ σ.symm) ≤ pair := hgreat.2 hmem2
  have hle2' : pair' ≤ (pair.1 ∘ σ, pair.2 ∘ σ) :=
    ⟨fun i ↦ by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hle2.1 (σ i),
     fun i ↦ by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hle2.2 (σ i)⟩
  exact le_antisymm hle2' hle1

end Equivariance

/-! ### 4. Pivot elimination step on `Fin (n + 1)` -/

section PivotStep

/-- When bank `0` strictly defaults at `(l, H(l))`, its self-liability fraction satisfies
`P 0 0 < 1`, and for every `α ∈ [0, 1]`, `α * P 0 0 < 1` (`0 < 1 - α * P 0 0`). Consequently,
the subcase `α = 1, π^{11} = 1` is unreachable in the strict-default branch. -/
theorem pivotDiag_lt_one {n : ℕ} {e l : Fin (n + 1) → ℝ}
    {P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (he : 0 ≤ e) (hl : 0 ≤ l) (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hH : 0 ≤ equitySol e l P Θ l)
    (hdef0 : e 0 + (Pᵀ *ᵥ l) 0 + (Θᵀ *ᵥ equitySol e l P Θ l) 0 < l 0) :
    P 0 0 < 1 ∧ ∀ α ∈ Set.Icc (0 : ℝ) 1, α * P 0 0 < 1 ∧ 0 < 1 - α * P 0 0 := by
  have he0 : 0 ≤ e 0 := he 0
  have hPl0 : 0 ≤ (Pᵀ *ᵥ l) 0 := Matrix.mulVec_nonneg (fun a b ↦ hP b a) hl 0
  have hΘH0 : 0 ≤ (Θᵀ *ᵥ equitySol e l P Θ l) 0 :=
    Matrix.mulVec_nonneg (fun a b ↦ hΘ b a) hH 0
  have hl0_pos : 0 < l 0 := by linarith
  have hterm : P 0 0 * l 0 ≤ (Pᵀ *ᵥ l) 0 := by
    change P 0 0 * l 0 ≤ ∑ j : Fin (n + 1), P j 0 * l j
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hP j 0) (hl j)) (Finset.mem_univ 0)
  have hmul_lt : P 0 0 * l 0 < 1 * l 0 := by linarith
  have hP00_lt : P 0 0 < 1 := lt_of_mul_lt_mul_right hmul_lt hl0_pos.le
  refine ⟨hP00_lt, fun α hα ↦ ?_⟩
  have hαP_lt : α * P 0 0 < 1 :=
    (mul_le_of_le_one_left (hP 0 0) hα.2).trans_lt hP00_lt
  exact ⟨hαP_lt, sub_pos.mpr hαP_lt⟩

/-- Reduced cash endowment vector `e₁` on `Fin n` obtained after eliminating pivot bank `0`. -/
@[expose] noncomputable def gaussStepCash {n : ℕ} (e : Fin (n + 1) → ℝ)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ) (i : Fin n) : ℝ :=
  e i.succ + α / (1 - α * P 0 0) * e 0 * P 0 i.succ

/-- Definitional formula for `gaussStepCash`. -/
theorem gaussStepCash_def {n : ℕ} (e : Fin (n + 1) → ℝ)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ) :
    gaussStepCash e P α =
      fun i : Fin n ↦ e i.succ + α / (1 - α * P 0 0) * e 0 * P 0 i.succ := rfl

@[simp, grind =]
theorem gaussStepCash_apply {n : ℕ} (e : Fin (n + 1) → ℝ)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ) (i : Fin n) :
    gaussStepCash e P α i = e i.succ + α / (1 - α * P 0 0) * e 0 * P 0 i.succ := rfl

/-- Reduced liability vector `\tilde l` on `Fin n` obtained by dropping bank `0`. -/
@[expose] def gaussStepLiab {n : ℕ} (l : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  l i.succ

/-- Definitional formula for `gaussStepLiab`. -/
theorem gaussStepLiab_def {n : ℕ} (l : Fin (n + 1) → ℝ) :
    gaussStepLiab l = fun i : Fin n ↦ l i.succ := rfl

@[simp, grind =]
theorem gaussStepLiab_apply {n : ℕ} (l : Fin (n + 1) → ℝ) (i : Fin n) :
    gaussStepLiab l i = l i.succ := rfl

/-- Reduced relative liabilities matrix `Π₁` on `Fin n` obtained after eliminating bank `0`. -/
@[expose] noncomputable def gaussStepRel {n : ℕ} (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ P i.succ j.succ + α / (1 - α * P 0 0) * P i.succ 0 * P 0 j.succ

/-- Definitional formula for `gaussStepRel`. -/
theorem gaussStepRel_def {n : ℕ} (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ) :
    gaussStepRel P α =
      fun i j ↦ P i.succ j.succ + α / (1 - α * P 0 0) * P i.succ 0 * P 0 j.succ := rfl

@[simp, grind =]
theorem gaussStepRel_apply {n : ℕ} (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ)
    (i j : Fin n) :
    gaussStepRel P α i j =
      P i.succ j.succ + α / (1 - α * P 0 0) * P i.succ 0 * P 0 j.succ := rfl

/-- Reduced cross-holding matrix `Θ₁` on `Fin n` obtained after eliminating bank `0`. -/
@[expose] noncomputable def gaussStepCross {n : ℕ} (P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ Θ i.succ j.succ + α / (1 - α * P 0 0) * Θ i.succ 0 * P 0 j.succ

/-- Definitional formula for `gaussStepCross`. -/
theorem gaussStepCross_def {n : ℕ} (P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ) :
    gaussStepCross P Θ α =
      fun i j ↦ Θ i.succ j.succ + α / (1 - α * P 0 0) * Θ i.succ 0 * P 0 j.succ := rfl

@[simp, grind =]
theorem gaussStepCross_apply {n : ℕ} (P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ)
    (i j : Fin n) :
    gaussStepCross P Θ α i j =
      Θ i.succ j.succ + α / (1 - α * P 0 0) * Θ i.succ 0 * P 0 j.succ := rfl

/-- Lift a reduced pair `(p', V')` on `Fin n` back to `(p, V)` on `Fin (n + 1)` by prepending
the solved pivot clearing payment `p⁰` and zero equity `V⁰ = 0`. -/
@[expose] noncomputable def gaussLiftPair {n : ℕ} (e : Fin (n + 1) → ℝ)
    (P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ)
    (p' V' : Fin n → ℝ) : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  (Fin.cons
    (α / (1 - α * P 0 0) *
      (e 0 + ∑ i : Fin n, P i.succ 0 * p' i + ∑ i : Fin n, Θ i.succ 0 * V' i))
    p',
   Fin.cons 0 V')

/-- Definitional formula for `gaussLiftPair`. -/
theorem gaussLiftPair_def {n : ℕ} (e : Fin (n + 1) → ℝ)
    (P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ) (p' V' : Fin n → ℝ) :
    gaussLiftPair e P Θ α p' V' =
      (Fin.cons
        (α / (1 - α * P 0 0) *
          (e 0 + ∑ i : Fin n, P i.succ 0 * p' i + ∑ i : Fin n, Θ i.succ 0 * V' i))
        p',
       Fin.cons 0 V') := rfl

@[simp]
theorem gaussLiftPair_fst_zero {n : ℕ} (e : Fin (n + 1) → ℝ)
    (P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ) (p' V' : Fin n → ℝ) :
    (gaussLiftPair e P Θ α p' V').1 0 =
      α / (1 - α * P 0 0) *
        (e 0 + ∑ i : Fin n, P i.succ 0 * p' i + ∑ i : Fin n, Θ i.succ 0 * V' i) := rfl

@[simp]
theorem gaussLiftPair_fst_succ {n : ℕ} (e : Fin (n + 1) → ℝ)
    (P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ) (p' V' : Fin n → ℝ) (i : Fin n) :
    (gaussLiftPair e P Θ α p' V').1 i.succ = p' i := rfl

@[simp]
theorem gaussLiftPair_snd_zero {n : ℕ} (e : Fin (n + 1) → ℝ)
    (P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ) (p' V' : Fin n → ℝ) :
    (gaussLiftPair e P Θ α p' V').2 0 = 0 := rfl

@[simp]
theorem gaussLiftPair_snd_succ {n : ℕ} (e : Fin (n + 1) → ℝ)
    (P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ) (p' V' : Fin n → ℝ) (i : Fin n) :
    (gaussLiftPair e P Θ α p' V').2 i.succ = V' i := rfl

/-- Nonnegativity of `gaussStepCash`. -/
theorem gaussStepCash_nonneg {n : ℕ} {e : Fin (n + 1) → ℝ}
    {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {α : ℝ}
    (he : 0 ≤ e) (hP : ∀ i j, 0 ≤ P i j) (hα : 0 ≤ α) (hdiag : α * P 0 0 < 1) :
    0 ≤ gaussStepCash e P α := fun i ↦ by
  rw [gaussStepCash_apply]
  have hden : 0 < 1 - α * P 0 0 := sub_pos.mpr hdiag
  exact add_nonneg (he i.succ)
    (mul_nonneg (mul_nonneg (div_nonneg hα hden.le) (he 0)) (hP 0 i.succ))

/-- Nonnegativity of `gaussStepLiab`. -/
theorem gaussStepLiab_nonneg {n : ℕ} {l : Fin (n + 1) → ℝ} (hl : 0 ≤ l) :
    0 ≤ gaussStepLiab l := fun i ↦ hl i.succ

private lemma gaussStep_factor_le_one {n : ℕ} {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {α : ℝ}
    (hP : P.IsRowSubstochastic) (hα : α ∈ Set.Icc 0 1) (hdiag : α * P 0 0 < 1) :
    α / (1 - α * P 0 0) * ∑ j : Fin n, P 0 j.succ ≤ 1 := by
  have hden : 0 < 1 - α * P 0 0 := sub_pos.mpr hdiag
  have hrow0 : P 0 0 + ∑ j : Fin n, P 0 j.succ ≤ 1 := by
    rw [← Fin.sum_univ_succ (fun j : Fin (n + 1) ↦ P 0 j)]
    exact hP.rowSum_le_one 0
  have hsum_succ : ∑ j : Fin n, P 0 j.succ ≤ 1 - P 0 0 := by linarith
  have hprod : α * ∑ j : Fin n, P 0 j.succ ≤ α * (1 - P 0 0) :=
    mul_le_mul_of_nonneg_left hsum_succ hα.1
  have hnum : α * (1 - P 0 0) ≤ 1 - α * P 0 0 := by nlinarith [hα.2]
  rw [div_mul_eq_mul_div, div_le_one hden]
  exact hprod.trans hnum

/-- Preservation of row-substochasticity for `gaussStepRel`. -/
theorem gaussStepRel_isRowSubstochastic {n : ℕ} {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {α : ℝ} (hP : P.IsRowSubstochastic) (hα : α ∈ Set.Icc 0 1) (hdiag : α * P 0 0 < 1) :
    (gaussStepRel P α).IsRowSubstochastic := by
  rw [Matrix.isRowSubstochastic_iff]
  have hden : 0 < 1 - α * P 0 0 := sub_pos.mpr hdiag
  have hfac := gaussStep_factor_le_one hP hα hdiag
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [gaussStepRel_apply]
    exact add_nonneg (hP.nonneg i.succ j.succ)
      (mul_nonneg (mul_nonneg (div_nonneg hα.1 hden.le) (hP.nonneg i.succ 0))
        (hP.nonneg 0 j.succ))
  · simp only [gaussStepRel_apply, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hrow_i : P i.succ 0 + ∑ j : Fin n, P i.succ j.succ ≤ 1 := by
      rw [← Fin.sum_univ_succ (fun j : Fin (n + 1) ↦ P i.succ j)]
      exact hP.rowSum_le_one i.succ
    have hterm : α / (1 - α * P 0 0) * (P i.succ 0 * ∑ j : Fin n, P 0 j.succ) ≤ P i.succ 0 := by
      calc α / (1 - α * P 0 0) * (P i.succ 0 * ∑ j : Fin n, P 0 j.succ)
          = P i.succ 0 * (α / (1 - α * P 0 0) * ∑ j : Fin n, P 0 j.succ) := by ring
        _ ≤ P i.succ 0 * 1 := mul_le_mul_of_nonneg_left hfac (hP.nonneg i.succ 0)
        _ = P i.succ 0 := mul_one _
    linarith

/-- Entrywise nonnegativity of `gaussStepCross`. -/
theorem gaussStepCross_nonneg {n : ℕ} {P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {α : ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : ∀ i j, 0 ≤ Θ i j) (hα : 0 ≤ α) (hdiag : α * P 0 0 < 1) :
    ∀ i j : Fin n, 0 ≤ gaussStepCross P Θ α i j := fun i j ↦ by
  rw [gaussStepCross_apply]
  have hden : 0 < 1 - α * P 0 0 := sub_pos.mpr hdiag
  exact add_nonneg (hΘ i.succ j.succ)
    (mul_nonneg (mul_nonneg (div_nonneg hα hden.le) (hΘ i.succ 0)) (hP 0 j.succ))

/-- Strict row-sum bound `< 1` preservation for `gaussStepCross`. -/
theorem gaussStepCross_rowSum_lt_one {n : ℕ} {P Θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {α : ℝ} (hP : P.IsRowSubstochastic) (hΘ : ∀ i j, 0 ≤ Θ i j)
    (hΘsum : ∀ i, ∑ j, Θ i j < 1) (hα : α ∈ Set.Icc 0 1) (hdiag : α * P 0 0 < 1) :
    ∀ i : Fin n, ∑ j : Fin n, gaussStepCross P Θ α i j < 1 := fun i ↦ by
  have hfac := gaussStep_factor_le_one hP hα hdiag
  simp only [gaussStepCross_apply, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hrow_i : Θ i.succ 0 + ∑ j : Fin n, Θ i.succ j.succ < 1 := by
    rw [← Fin.sum_univ_succ (fun j : Fin (n + 1) ↦ Θ i.succ j)]
    exact hΘsum i.succ
  have hterm : α / (1 - α * P 0 0) * (Θ i.succ 0 * ∑ j : Fin n, P 0 j.succ) ≤ Θ i.succ 0 := by
    calc α / (1 - α * P 0 0) * (Θ i.succ 0 * ∑ j : Fin n, P 0 j.succ)
        = Θ i.succ 0 * (α / (1 - α * P 0 0) * ∑ j : Fin n, P 0 j.succ) := by ring
      _ ≤ Θ i.succ 0 * 1 := mul_le_mul_of_nonneg_left hfac (hΘ i.succ 0)
      _ = Θ i.succ 0 := mul_one _
  linarith

end PivotStep

end Papers.arxiv_2212_13188
