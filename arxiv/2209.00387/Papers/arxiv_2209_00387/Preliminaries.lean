module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. K. Das, "More on semipositive
   tensor and tensor complementarity problem", arXiv:2209.00387,
   https://arxiv.org/abs/2209.00387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity
public import PaperLib.Optimization.Complementarity.Tensor
public import Mathlib.Data.List.TFAE

/-!
# Preliminaries on Semipositive Tensors and Tensor Complementarity Problems

Foundational definitions, algebraic product identities, structured tensor classes, and principal
subtensor characterizations for `arXiv:2209.00387` (*More on semipositive tensor and tensor
complementarity problem*, by R. Deb and A. K. Das), formalized under standard Lean axioms on top
of `Complementarity` and `Hypermatrix`.

## Main declarations

- **Entrywise real vector powers, diagonal tensors, positivity, and contraction bridges**:
  `rpowVec`, `IsDiagonalTensor`, `IsPosTensor`, `IsPosDiagonalTensor`,
  `isDiagonalTensor_iff_exists_diagonalTensor`, `idTensor_eq_unitTensor`,
  `tensorMulVec_eq_contract`, `tensorForm_eq_eval`, `shaoProd_eq_generalMulTensor`.
- **Semimonotone matrices and tensor null vectors**: `IsSemimonotone`, `IsStrictlySemimonotone`,
  `IsStrictlySemimonotone.isSemimonotone`, `IsNullVector`.
- **Order-preserving matrix-tensor and tensor-matrix Shao products**: `matMulTensor`,
  `tensorMulMat`, `matMulTensor_apply`, `tensorMulMat_apply`, `tensorMulVec_matMulTensor`,
  `tensorMulVec_tensorMulMat`, associativity and identity laws, and exact `Complementarity.shaoProd`
  compatibility.
- **Principal subtensors and zero-padded vector extensions**: `principalSubtensor`, `extendByZero`,
  `tensorMulVec_extendByZero`.
- **TCP feasibility, solvability, and structured tensor classes**: `IsTCPFeasibleVec`,
  `IsStrictlyTCPFeasibleVec`, `IsTCPFeasible`, `IsStrictlyTCPFeasible`, `IsTCPSolvable`,
  `IsP0Tensor`, `IsRTensor`, `IsQTensor`.
- **Row-diagonal tensors and majorization matrix factorization**: `IsRowDiagonal`,
  `isRowDiagonal_iff_isMajorizationSupported`, `isRowDiagonal_iff_eq_matMulTensor_idTensor`,
  `isRowDiagonal_iff_eq_shaoProd_idTensor`, `IsRowDiagonal.tensorMulVec_eq`.
- **Semipositive and strictly semipositive tensors, principal subtensor inheritance, and TCP
  uniqueness characterizations**: `IsSemipositiveTensor`, `IsStrictlySemipositiveTensor`,
  `IsSemipositiveTensor.principalSubtensor`, `IsStrictlySemipositiveTensor.principalSubtensor`,
  `isSemipositiveTensor_iff_forall_pos_existsUnique_isTCPSolution`,
  `isStrictlySemipositiveTensor_iff_forall_nonneg_existsUnique_isTCPSolution`,
  `isSemipositiveTensor_tfae`, `isStrictlySemipositiveTensor_tfae`,
  `cyclicCounterexampleMatrix`, `cyclicCounterexampleTensor`.

## Source correspondence

- `main.tex` (`arXiv:2209.00387`):
  - Section 1 & Section 2 notation (lines 208–267): `rpowVec`, `IsDiagonalTensor`, `IsPosTensor`,
    `IsPosDiagonalTensor`, `IsSemimonotone` (Definition 2.1), `IsStrictlySemimonotone`
    (Definition 2.2), `IsNullVector`, `matMulTensor`, `tensorMulMat`.
  - Definitions 2.3–2.10 (lines 268–312): `principalSubtensor`, `IsTCPFeasibleVec`,
    `IsStrictlyTCPFeasibleVec`, `IsTCPFeasible`, `IsStrictlyTCPFeasible`, `IsTCPSolvable`,
    `IsP0Tensor`, `IsRTensor`, `IsQTensor`, together with `Complementarity.IsTCPSolution`,
    `Complementarity.IsPTensor`, and `Complementarity.IsR0Tensor`.
  - Definitions 2.11–2.12 & Lemma 2.1 (lines 314–325): `IsRowDiagonal`,
    `Hypermatrix.majorizationMatrix`, `isRowDiagonal_iff_eq_matMulTensor_idTensor`,
    `isRowDiagonal_iff_eq_shaoProd_idTensor`, `IsRowDiagonal.tensorMulVec_eq`.
  - Definition 3.1 (lines 373–375): `IsSemipositiveTensor`, `IsStrictlySemipositiveTensor`.
  - Theorem 2.1 (lines 343–345): `IsSemipositiveTensor.principalSubtensor`,
    `IsStrictlySemipositiveTensor.principalSubtensor`.
  - Theorems 2.2 & 2.3 (lines 349–361): `isSemipositiveTensor_tfae`,
    `isStrictlySemipositiveTensor_tfae`, and `cyclicCounterexampleTensor`.
-/

@[expose] public section

namespace Papers.arxiv_2209_00387

open Matrix

/-! ### Section 1: Entrywise real powers, diagonal tensors, positivity, and contraction bridges -/

section EntrywisePowerAndBridges

/-- Entrywise real power `u^{[p]}` sending coordinate `i` to `u i ^ p`. -/
noncomputable def rpowVec {ι : Type*} (u : ι → ℝ) (p : ℝ) : ι → ℝ := fun i ↦ u i ^ p
theorem rpowVec_def {ι : Type*} (u : ι → ℝ) (p : ℝ) : rpowVec u p = fun i ↦ u i ^ p := rfl
@[simp, grind =] theorem rpowVec_apply {ι : Type*} (u : ι → ℝ) (p : ℝ) (i : ι) :
    rpowVec u p i = u i ^ p := rfl

/-- Natural-number exponents in `rpowVec` agree with `Hypermatrix.powVec`. -/
theorem rpowVec_natCast {ι : Type*} (u : ι → ℝ) (k : ℕ) :
    rpowVec u (k : ℝ) = Hypermatrix.powVec k u :=
  funext fun i ↦ by simp [rpowVec_apply, Hypermatrix.powVec_apply, Real.rpow_natCast]

/-- Entrywise real power preserves coordinatewise nonnegativity. -/
theorem rpowVec_nonneg {ι : Type*} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (p : ℝ) (i : ι) :
    0 ≤ rpowVec u p i :=
  Real.rpow_nonneg (hu i) p

/-- On nonnegative vectors and nonzero exponents, `rpowVec` preserves strict coordinate positivity.
-/
theorem rpowVec_pos_iff_of_nonneg {ι : Type*} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {p : ℝ}
    (hp : p ≠ 0) (i : ι) : 0 < rpowVec u p i ↔ 0 < u i := by
  rw [rpowVec_apply]
  refine ⟨fun h ↦ lt_of_le_of_ne (hu i) fun h0 ↦ ?_, fun h ↦ Real.rpow_pos_of_pos h p⟩
  rw [← h0, Real.zero_rpow hp] at h; exact lt_irrefl 0 h

/-- On nonnegative vectors and nonzero exponents, `rpowVec u p = 0` iff `u = 0`. -/
theorem rpowVec_eq_zero_iff_of_nonneg {ι : Type*} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {p : ℝ}
    (hp : p ≠ 0) : rpowVec u p = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; funext i; simp [Real.zero_rpow hp]⟩
  change u i = 0
  by_contra hne
  have hpos : 0 < u i := lt_of_le_of_ne (hu i) (Ne.symm hne)
  have h0 : rpowVec u p i = 0 := congrFun h i
  linarith [(rpowVec_pos_iff_of_nonneg hu hp i).mpr hpos]

/-- Taking the `k`-th entrywise power of `rpowVec u (1 / k)` recovers a nonnegative vector `u`. -/
theorem powVec_rpowVec_one_div {ι : Type*} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {k : ℕ}
    (hk : k ≠ 0) : Hypermatrix.powVec k (rpowVec u (1 / (k : ℝ))) = u := by
  funext i
  rw [Hypermatrix.powVec_apply, rpowVec_apply, ← Real.rpow_natCast,
    ← Real.rpow_mul (hu i), one_div_mul_cancel (Nat.cast_ne_zero.mpr hk), Real.rpow_one]

/-- An order-`r` tensor is diagonal if every entry with two distinct mode indices vanishes. -/
def IsDiagonalTensor {r : ℕ} {ι R : Type*} [Zero R] (M : (Fin r → ι) → R) : Prop :=
  ∀ α : Fin r → ι, (∃ j k : Fin r, α j ≠ α k) → M α = 0
theorem isDiagonalTensor_def {r : ℕ} {ι R : Type*} [Zero R] (M : (Fin r → ι) → R) :
    IsDiagonalTensor M = ∀ α : Fin r → ι, (∃ j k : Fin r, α j ≠ α k) → M α = 0 := rfl
@[simp, grind =] theorem isDiagonalTensor_iff {r : ℕ} {ι R : Type*} [Zero R]
    {M : (Fin r → ι) → R} :
    IsDiagonalTensor M ↔ ∀ α : Fin r → ι, (∃ j k : Fin r, α j ≠ α k) → M α = 0 := Iff.rfl

/-- Every `Hypermatrix.diagonalTensor r d` satisfies `IsDiagonalTensor`. -/
theorem isDiagonalTensor_diagonalTensor {ι R : Type*} [DecidableEq ι] [Zero R] (r : ℕ)
    (d : ι → R) : IsDiagonalTensor (Hypermatrix.diagonalTensor r d) := by
  rintro α ⟨_, _, hne⟩; exact Hypermatrix.diagonalTensor_apply_of_ne d hne

/-- For `1 ≤ r`, `IsDiagonalTensor M` holds iff `M = Hypermatrix.diagonalTensor r d` for some `d`.
-/
theorem isDiagonalTensor_iff_exists_diagonalTensor {r : ℕ} {ι R : Type*} [DecidableEq ι]
    [Zero R] (hr : 1 ≤ r) {M : (Fin r → ι) → R} :
    IsDiagonalTensor M ↔ ∃ d : ι → R, M = Hypermatrix.diagonalTensor r d := by
  refine ⟨fun hM ↦ ⟨fun i ↦ M (fun _ ↦ i), funext fun α ↦ ?_⟩, ?_⟩
  · have hpos : 0 < r := by omega
    rw [Hypermatrix.diagonalTensor_apply_of_pos hpos]
    split_ifs with hall
    · exact congrArg M (funext hall)
    · push Not at hall; obtain ⟨j, hj⟩ := hall; exact hM α ⟨j, ⟨0, hpos⟩, hj⟩
  · rintro ⟨d, rfl⟩; exact isDiagonalTensor_diagonalTensor r d

/-- An order-`r` real tensor is entrywise strictly positive if `0 < M α` for every multi-index `α`.
-/
def IsPosTensor {r : ℕ} {ι : Type*} (M : (Fin r → ι) → ℝ) : Prop := ∀ α : Fin r → ι, 0 < M α
theorem isPosTensor_def {r : ℕ} {ι : Type*} (M : (Fin r → ι) → ℝ) :
    IsPosTensor M = ∀ α : Fin r → ι, 0 < M α := rfl
@[simp, grind =] theorem isPosTensor_iff {r : ℕ} {ι : Type*} {M : (Fin r → ι) → ℝ} :
    IsPosTensor M ↔ ∀ α : Fin r → ι, 0 < M α := Iff.rfl

/-- Every entrywise strictly positive tensor is entrywise nonnegative. -/
theorem IsPosTensor.isNonneg {r : ℕ} {ι : Type*} {M : (Fin r → ι) → ℝ} (hM : IsPosTensor M) :
    Hypermatrix.IsNonneg M := fun α ↦ (hM α).le

/-- A diagonal tensor has strictly positive diagonal entries if it is diagonal and `0 < D (i,…,i)`
for every `i : ι`. -/
def IsPosDiagonalTensor {r : ℕ} {ι : Type*} (D : (Fin r → ι) → ℝ) : Prop :=
  IsDiagonalTensor D ∧ ∀ i : ι, 0 < D (fun _ ↦ i)
theorem isPosDiagonalTensor_def {r : ℕ} {ι : Type*} (D : (Fin r → ι) → ℝ) :
    IsPosDiagonalTensor D = (IsDiagonalTensor D ∧ ∀ i : ι, 0 < D (fun _ ↦ i)) := rfl
@[simp, grind =] theorem isPosDiagonalTensor_iff {r : ℕ} {ι : Type*} {D : (Fin r → ι) → ℝ} :
    IsPosDiagonalTensor D ↔ IsDiagonalTensor D ∧ ∀ i : ι, 0 < D (fun _ ↦ i) := Iff.rfl

/-- For `1 ≤ r`, `IsPosDiagonalTensor D` holds iff `D = Hypermatrix.diagonalTensor r d` for some
strictly positive vector `d : ι → ℝ`. -/
theorem isPosDiagonalTensor_iff_exists_diagonalTensor {r : ℕ} {ι : Type*} [DecidableEq ι]
    (hr : 1 ≤ r) {D : (Fin r → ι) → ℝ} :
    IsPosDiagonalTensor D ↔
      ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ D = Hypermatrix.diagonalTensor r d := by
  rw [isPosDiagonalTensor_iff, isDiagonalTensor_iff_exists_diagonalTensor hr]
  refine ⟨fun ⟨⟨d, hd⟩, hpos⟩ ↦ ⟨d, fun i ↦ ?_, hd⟩, fun ⟨d, hd, hD⟩ ↦ ⟨⟨d, hD⟩, fun i ↦ ?_⟩⟩
  · subst hd
    have h := hpos i
    rwa [Hypermatrix.diagonalTensor_const (by omega : 0 < r)] at h
  · subst hD
    rw [Hypermatrix.diagonalTensor_const (by omega : 0 < r)]
    exact hd i

/-- `Complementarity.idTensor r ι` coincides with the real `Hypermatrix.unitTensor r ι`. -/
theorem idTensor_eq_unitTensor (r : ℕ) (ι : Type*) [DecidableEq ι] :
    Complementarity.idTensor r ι = (Hypermatrix.unitTensor r ι : Hypermatrix r ι ℝ) :=
  funext fun α ↦ by rw [Complementarity.idTensor_apply, Hypermatrix.unitTensor_apply]

/-- Every identity tensor `Complementarity.idTensor r ι` is a diagonal tensor. -/
theorem isDiagonalTensor_idTensor (r : ℕ) (ι : Type*) [DecidableEq ι] :
    IsDiagonalTensor (Complementarity.idTensor r ι) := by
  rw [idTensor_eq_unitTensor, Hypermatrix.unitTensor_def]
  exact isDiagonalTensor_diagonalTensor r _

/-- `Complementarity.tensorOfMatrix` coincides with `Hypermatrix.ofMatrix`. -/
theorem tensorOfMatrix_eq_ofMatrix {ι R : Type*} (M : Matrix ι ι R) :
    Complementarity.tensorOfMatrix M = Hypermatrix.ofMatrix M :=
  funext fun α ↦ by rw [Complementarity.tensorOfMatrix_apply, Hypermatrix.ofMatrix_apply]

/-- `Complementarity.matrixOfTensor` coincides with `Hypermatrix.majorizationMatrix` on order `2`.
-/
theorem matrixOfTensor_eq_majorizationMatrix {ι R : Type*} (A : (Fin 2 → ι) → R) :
    Complementarity.matrixOfTensor A = Hypermatrix.majorizationMatrix A := by
  ext i j
  rw [Complementarity.matrixOfTensor_apply, Hypermatrix.majorizationMatrix_succ_apply]
  exact congrArg A (funext fun k ↦ by fin_cases k <;> rfl)

/-- `Complementarity.tensorMulVec` coincides with `Hypermatrix.contract` for every order `r`. -/
theorem tensorMulVec_eq_contract {r : ℕ} {ι R : Type*} [Fintype ι] [CommSemiring R]
    (M : (Fin r → ι) → R) (u : ι → R) :
    Complementarity.tensorMulVec M u = Hypermatrix.contract M u := by
  cases r with
  | zero => rw [Complementarity.tensorMulVec_zero_order, Hypermatrix.contract_zero_order]
  | succ d =>
    ext i
    rw [Complementarity.tensorMulVec_apply (Nat.succ_pos d), Hypermatrix.contract_apply_succ]
    rfl

/-- For `1 ≤ r`, `Complementarity.tensorForm` coincides with `Hypermatrix.eval`. -/
theorem tensorForm_eq_eval {r : ℕ} {ι R : Type*} [Fintype ι] [CommSemiring R] (hr : 1 ≤ r)
    (M : (Fin r → ι) → R) (u : ι → R) :
    Complementarity.tensorForm M u = Hypermatrix.eval M u := by
  rw [Complementarity.tensorForm_apply hr, Hypermatrix.eval_def]

/-- On successor orders `p + 1` and `q + 1`, `Complementarity.shaoProd` coincides with
`Hypermatrix.generalMulTensor`. -/
theorem shaoProd_eq_generalMulTensor {p q : ℕ} {ι R : Type*} [Fintype ι] [CommSemiring R]
    (A : (Fin (p + 1) → ι) → R) (B : (Fin (q + 1) → ι) → R) :
    Complementarity.shaoProd A B = Hypermatrix.generalMulTensor A B := by
  funext α
  rw [Complementarity.shaoProd_apply (Nat.succ_pos p) (Nat.succ_pos q),
    Hypermatrix.generalMulTensor_apply, Hypermatrix.generalMul_def]
  rfl

end EntrywisePowerAndBridges

/-! ### Section 2: Semimonotone matrices and null vectors (Definitions 2.1–2.2) -/

section SemimonotoneAndNullVector
variable {r : ℕ} {ι : Type*} [Fintype ι]

/-- A real square matrix `M` is semimonotone if for every nonzero nonnegative vector `z`, some
strictly positive coordinate `z k > 0` satisfies `0 ≤ (M *ᵥ z) k`. -/
def IsSemimonotone (M : Matrix ι ι ℝ) : Prop :=
  ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 → ∃ k : ι, 0 < z k ∧ 0 ≤ (M *ᵥ z) k
theorem isSemimonotone_def (M : Matrix ι ι ℝ) :
    IsSemimonotone M =
      ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 → ∃ k : ι, 0 < z k ∧ 0 ≤ (M *ᵥ z) k := rfl
@[simp, grind =] theorem isSemimonotone_iff {M : Matrix ι ι ℝ} :
    IsSemimonotone M ↔
      ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 → ∃ k : ι, 0 < z k ∧ 0 ≤ (M *ᵥ z) k := Iff.rfl

/-- A real square matrix `M` is strictly semimonotone if for every nonzero nonnegative vector `z`,
some strictly positive coordinate `z k > 0` satisfies `0 < (M *ᵥ z) k`. -/
def IsStrictlySemimonotone (M : Matrix ι ι ℝ) : Prop :=
  ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 → ∃ k : ι, 0 < z k ∧ 0 < (M *ᵥ z) k
theorem isStrictlySemimonotone_def (M : Matrix ι ι ℝ) :
    IsStrictlySemimonotone M =
      ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 → ∃ k : ι, 0 < z k ∧ 0 < (M *ᵥ z) k := rfl
@[simp, grind =] theorem isStrictlySemimonotone_iff {M : Matrix ι ι ℝ} :
    IsStrictlySemimonotone M ↔
      ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 → ∃ k : ι, 0 < z k ∧ 0 < (M *ᵥ z) k := Iff.rfl

/-- Every strictly semimonotone matrix is semimonotone. -/
theorem IsStrictlySemimonotone.isSemimonotone {M : Matrix ι ι ℝ}
    (hM : IsStrictlySemimonotone M) : IsSemimonotone M :=
  fun z hz hne ↦ let ⟨k, hzk, hMk⟩ := hM z hz hne; ⟨k, hzk, hMk.le⟩

/-- A vector `u : ι → ℝ` is a null vector of `M : (Fin r → ι) → ℝ` if `tensorMulVec M u = 0`. -/
def IsNullVector (M : (Fin r → ι) → ℝ) (u : ι → ℝ) : Prop :=
  Complementarity.tensorMulVec M u = 0
theorem isNullVector_def (M : (Fin r → ι) → ℝ) (u : ι → ℝ) :
    IsNullVector M u = (Complementarity.tensorMulVec M u = 0) := rfl
@[simp, grind =] theorem isNullVector_iff {M : (Fin r → ι) → ℝ} {u : ι → ℝ} :
    IsNullVector M u ↔ Complementarity.tensorMulVec M u = 0 := Iff.rfl

/-- When `2 ≤ r`, the zero vector is a null vector of every order-`r` tensor. -/
theorem isNullVector_zero (hr : 2 ≤ r) (M : (Fin r → ι) → ℝ) : IsNullVector M 0 :=
  Complementarity.tensorMulVec_zero_right hr M

end SemimonotoneAndNullVector

/-! ### Section 3: Order-preserving matrix-tensor and tensor-matrix Shao products -/

section MatrixTensorShaoProducts
variable {r : ℕ} {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- Left matrix-tensor Shao product `P M : (Fin r → ι) → R`, reindexing
`Complementarity.shaoProd (Complementarity.tensorOfMatrix P) M` to order `r` when `1 ≤ r` (and `0`
when `r = 0`). -/
def matMulTensor (P : Matrix ι ι R) (M : (Fin r → ι) → R) : (Fin r → ι) → R :=
  if hr : 1 ≤ r then
    Hypermatrix.castOrder (by omega)
      (Complementarity.shaoProd (Complementarity.tensorOfMatrix P) M)
  else 0
theorem matMulTensor_def (P : Matrix ι ι R) (M : (Fin r → ι) → R) :
    matMulTensor P M =
      if hr : 1 ≤ r then
        Hypermatrix.castOrder (by omega)
          (Complementarity.shaoProd (Complementarity.tensorOfMatrix P) M)
      else 0 := rfl

@[simp] theorem matMulTensor_zero_order (P : Matrix ι ι R) (M : (Fin 0 → ι) → R) :
    matMulTensor P M = 0 := by simp [matMulTensor_def]

/-- Compatibility of `matMulTensor` with `Complementarity.shaoProd` for `1 ≤ r`. -/
theorem matMulTensor_eq_castOrder_shaoProd (hr : 1 ≤ r) (P : Matrix ι ι R)
    (M : (Fin r → ι) → R) :
    matMulTensor P M =
      Hypermatrix.castOrder (by omega)
        (Complementarity.shaoProd (Complementarity.tensorOfMatrix P) M) := by
  simp [matMulTensor_def, hr]

/-- Expressing `Complementarity.shaoProd (Complementarity.tensorOfMatrix P) M` via `matMulTensor`
for `1 ≤ r`. -/
theorem shaoProd_tensorOfMatrix_left (hr : 1 ≤ r) (P : Matrix ι ι R) (M : (Fin r → ι) → R) :
    Complementarity.shaoProd (Complementarity.tensorOfMatrix P) M =
      Hypermatrix.castOrder (by omega) (matMulTensor P M) := by
  rw [matMulTensor_eq_castOrder_shaoProd hr, Hypermatrix.castOrder_castOrder,
    Hypermatrix.castOrder_rfl]

private lemma matMulTensor_succ_eq_generalMulTensor {d : ℕ} (P : Matrix ι ι R)
    (M : (Fin (d + 1) → ι) → R) :
    matMulTensor P M =
      Hypermatrix.castOrder (by omega)
        (Hypermatrix.generalMulTensor (Hypermatrix.ofMatrix P) M) := by
  rw [matMulTensor_eq_castOrder_shaoProd (Nat.succ_pos d), tensorOfMatrix_eq_ofMatrix,
    shaoProd_eq_generalMulTensor]

/-- Entrywise formula for the left matrix-tensor Shao product `matMulTensor P M` when `1 ≤ r`. -/
theorem matMulTensor_apply (hr : 1 ≤ r) (P : Matrix ι ι R) (M : (Fin r → ι) → R)
    (α : Fin r → ι) :
    matMulTensor P M α = ∑ j : ι, P (α ⟨0, hr⟩) j * M (Function.update α ⟨0, hr⟩ j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [matMulTensor_succ_eq_generalMulTensor, Hypermatrix.castOrder_apply,
    Hypermatrix.generalMulTensor_apply, Hypermatrix.generalMul_def,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) ι).symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hhead :
      Hypermatrix.ofMatrix P
        (Fin.cons ((α ∘ Fin.cast (by omega : 1 * d + 1 = d + 1)) 0)
          ((Equiv.funUnique (Fin 1) ι).symm j)) = P (α 0) j := rfl
  have h0 : (⟨0, hr⟩ : Fin (d + 1)) = 0 := rfl
  rw [hhead, h0, Fin.prod_univ_one]
  congr 2; funext k; refine Fin.cases rfl (fun l ↦ ?_) k
  rw [Fin.cons_succ, Function.comp_apply, Function.update_of_ne (Fin.succ_ne_zero l)]
  exact congrArg α (Fin.ext (by simp [finProdFinEquiv]))

/-- Diagonal left matrix-tensor scaling multiplies mode `0` by the corresponding diagonal entry. -/
theorem matMulTensor_diagonal_apply [DecidableEq ι] (hr : 1 ≤ r) (d : ι → R)
    (M : (Fin r → ι) → R) (α : Fin r → ι) :
    matMulTensor (Matrix.diagonal d) M α = d (α ⟨0, hr⟩) * M α := by
  rw [matMulTensor_apply hr, Finset.sum_eq_single (α ⟨0, hr⟩)]
  · simp
  · intro j _ hj; rw [Matrix.diagonal_apply_ne _ hj.symm, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Contracting `matMulTensor P M` with `u` multiplies `tensorMulVec M u` on the left by `P`. -/
@[simp, grind =] theorem tensorMulVec_matMulTensor (hr : 1 ≤ r) (P : Matrix ι ι R)
    (M : (Fin r → ι) → R) (u : ι → R) :
    Complementarity.tensorMulVec (matMulTensor P M) u =
      P *ᵥ Complementarity.tensorMulVec M u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [tensorMulVec_eq_contract, tensorMulVec_eq_contract, matMulTensor_succ_eq_generalMulTensor,
    Hypermatrix.contract_castOrder, Hypermatrix.contract_generalMulTensor,
    Hypermatrix.contract_ofMatrix]

/-- Left additivity of `matMulTensor` in the matrix argument. -/
theorem matMulTensor_add_left (P₁ P₂ : Matrix ι ι R) (M : (Fin r → ι) → R) :
    matMulTensor (P₁ + P₂) M = matMulTensor P₁ M + matMulTensor P₂ M := by
  by_cases hr : 1 ≤ r
  · funext α; simp [matMulTensor_apply hr, add_mul, Finset.sum_add_distrib]
  · obtain rfl : r = 0 := by omega
    simp

/-- Right additivity of `matMulTensor` in the tensor argument. -/
theorem matMulTensor_add_right (P : Matrix ι ι R) (M₁ M₂ : (Fin r → ι) → R) :
    matMulTensor P (M₁ + M₂) = matMulTensor P M₁ + matMulTensor P M₂ := by
  by_cases hr : 1 ≤ r
  · funext α; simp [matMulTensor_apply hr, mul_add, Finset.sum_add_distrib]
  · obtain rfl : r = 0 := by omega
    simp

/-- Right tensor-matrix Shao product `M Q : (Fin r → ι) → R`, reindexing
`Complementarity.shaoProd M (Complementarity.tensorOfMatrix Q)` to order `r` when `1 ≤ r` (and `0`
when `r = 0`). -/
def tensorMulMat (M : (Fin r → ι) → R) (Q : Matrix ι ι R) : (Fin r → ι) → R :=
  if hr : 1 ≤ r then
    Hypermatrix.castOrder (by omega)
      (Complementarity.shaoProd M (Complementarity.tensorOfMatrix Q))
  else 0
theorem tensorMulMat_def (M : (Fin r → ι) → R) (Q : Matrix ι ι R) :
    tensorMulMat M Q =
      if hr : 1 ≤ r then
        Hypermatrix.castOrder (by omega)
          (Complementarity.shaoProd M (Complementarity.tensorOfMatrix Q))
      else 0 := rfl

@[simp] theorem tensorMulMat_zero_order (M : (Fin 0 → ι) → R) (Q : Matrix ι ι R) :
    tensorMulMat M Q = 0 := by simp [tensorMulMat_def]

/-- Compatibility of `tensorMulMat` with `Complementarity.shaoProd` for `1 ≤ r`. -/
theorem tensorMulMat_eq_castOrder_shaoProd (hr : 1 ≤ r) (M : (Fin r → ι) → R)
    (Q : Matrix ι ι R) :
    tensorMulMat M Q =
      Hypermatrix.castOrder (by omega)
        (Complementarity.shaoProd M (Complementarity.tensorOfMatrix Q)) := by
  simp [tensorMulMat_def, hr]

/-- Expressing `Complementarity.shaoProd M (Complementarity.tensorOfMatrix Q)` via `tensorMulMat`
for `1 ≤ r`. -/
theorem shaoProd_tensorOfMatrix_right (hr : 1 ≤ r) (M : (Fin r → ι) → R) (Q : Matrix ι ι R) :
    Complementarity.shaoProd M (Complementarity.tensorOfMatrix Q) =
      Hypermatrix.castOrder (by omega) (tensorMulMat M Q) := by
  rw [tensorMulMat_eq_castOrder_shaoProd hr, Hypermatrix.castOrder_castOrder,
    Hypermatrix.castOrder_rfl]

private lemma tensorMulMat_succ_eq_generalMulTensor {d : ℕ} (M : (Fin (d + 1) → ι) → R)
    (Q : Matrix ι ι R) :
    tensorMulMat M Q =
      Hypermatrix.castOrder (by omega)
        (Hypermatrix.generalMulTensor M (Hypermatrix.ofMatrix Q)) := by
  rw [tensorMulMat_eq_castOrder_shaoProd (Nat.succ_pos d), tensorOfMatrix_eq_ofMatrix,
    shaoProd_eq_generalMulTensor]

/-- Entrywise formula for the right tensor-matrix Shao product `tensorMulMat M Q` when `1 ≤ r`. -/
theorem tensorMulMat_apply (hr : 1 ≤ r) (M : (Fin r → ι) → R) (Q : Matrix ι ι R)
    (α : Fin r → ι) :
    tensorMulMat M Q α =
      ∑ γ : Fin (r - 1) → ι,
        M (Fin.cons (α ⟨0, hr⟩) γ ∘ Fin.cast (Nat.sub_add_cancel hr).symm) *
          ∏ k : Fin (r - 1), Q (γ k) (α ⟨(k : ℕ) + 1, by omega⟩) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [tensorMulMat_succ_eq_generalMulTensor, Hypermatrix.castOrder_apply,
    Hypermatrix.generalMulTensor_apply, Hypermatrix.generalMul_def]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [Hypermatrix.ofMatrix_apply, Fin.cons_zero, Function.comp_apply]
  exact congrArg (Q (γ k)) (congrArg α (Fin.ext (by simp [finProdFinEquiv])))

/-- Contracting `tensorMulMat M Q` with `u` contracts `M` against `Q *ᵥ u`. -/
@[simp, grind =] theorem tensorMulVec_tensorMulMat (hr : 1 ≤ r) (M : (Fin r → ι) → R)
    (Q : Matrix ι ι R) (u : ι → R) :
    Complementarity.tensorMulVec (tensorMulMat M Q) u =
      Complementarity.tensorMulVec M (Q *ᵥ u) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [tensorMulVec_eq_contract, tensorMulVec_eq_contract, tensorMulMat_succ_eq_generalMulTensor,
    Hypermatrix.contract_castOrder, Hypermatrix.contract_generalMulTensor,
    Hypermatrix.contract_ofMatrix]

private lemma ofMatrix_one_eq_unitTensor {V S : Type*} [DecidableEq V] [Zero S] [One S] :
    (Hypermatrix.ofMatrix (1 : Matrix V V S)) = Hypermatrix.unitTensor 2 V := by
  funext α
  have hpos : 0 < 2 := by decide
  rw [Hypermatrix.ofMatrix_apply, Hypermatrix.unitTensor_apply_of_pos hpos, Matrix.one_apply]
  by_cases h01 : α 0 = α 1
  · have hall : ∀ j : Fin 2, α j = α ⟨0, hpos⟩ := fun j ↦ by
      fin_cases j
      · rfl
      · exact h01.symm
    rw [ite_eq_left h01, ite_eq_left hall]
  · have hnot : ¬ ∀ j : Fin 2, α j = α ⟨0, hpos⟩ := fun hall ↦ h01 (hall 1).symm
    rw [ite_eq_right h01, ite_eq_right hnot]

/-- Left identity law `1 M = M` for `matMulTensor` when `1 ≤ r`. -/
@[simp] theorem matMulTensor_one [DecidableEq ι] (hr : 1 ≤ r) (M : (Fin r → ι) → R) :
    matMulTensor 1 M = M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [matMulTensor_succ_eq_generalMulTensor, ofMatrix_one_eq_unitTensor,
    Hypermatrix.generalMulTensor_unitTensor_left, Hypermatrix.castOrder_castOrder,
    Hypermatrix.castOrder_rfl]

/-- Right identity law `M 1 = M` for `tensorMulMat` when `1 ≤ r`. -/
@[simp] theorem tensorMulMat_one [DecidableEq ι] (hr : 1 ≤ r) (M : (Fin r → ι) → R) :
    tensorMulMat M 1 = M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [tensorMulMat_succ_eq_generalMulTensor, ofMatrix_one_eq_unitTensor,
    Hypermatrix.generalMulTensor_unitTensor_right, Hypermatrix.castOrder_castOrder,
    Hypermatrix.castOrder_rfl]

/-- Left matrix-multiplication associativity `(P₁ * P₂) M = P₁ (P₂ M)` for `matMulTensor`. -/
theorem matMulTensor_mul (P₁ P₂ : Matrix ι ι R) (M : (Fin r → ι) → R) :
    matMulTensor (P₁ * P₂) M = matMulTensor P₁ (matMulTensor P₂ M) := by
  by_cases hr : 1 ≤ r
  · funext α
    simp only [matMulTensor_apply hr, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Function.update_self, Function.update_idem, mul_assoc]
  · obtain rfl : r = 0 := by omega
    simp

/-- Right matrix-multiplication associativity `(M Q₁) Q₂ = M (Q₁ * Q₂)` for `tensorMulMat`. -/
theorem tensorMulMat_mul (M : (Fin r → ι) → R) (Q₁ Q₂ : Matrix ι ι R) :
    tensorMulMat (tensorMulMat M Q₁) Q₂ = tensorMulMat M (Q₁ * Q₂) := by
  cases r with
  | zero => simp
  | succ d =>
    funext α
    have hsucc (B : (Fin (d + 1) → ι) → R) (Q : Matrix ι ι R) (β : Fin (d + 1) → ι) :
        tensorMulMat B Q β =
          ∑ γ : Fin d → ι, B (Fin.cons (β 0) γ) * ∏ k : Fin d, Q (γ k) (β k.succ) := by
      rw [tensorMulMat_apply (Nat.succ_pos d)]; rfl
    rw [hsucc, hsucc]
    simp_rw [hsucc, Fin.cons_zero, Fin.cons_succ, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [← Finset.prod_mul_distrib]
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum fun (k : Fin d) (j : ι) ↦ Q₁ (γ k) j * Q₂ j (α k.succ)).symm

/-- Bimodule associativity `(P M) Q = P (M Q)` between `matMulTensor` and `tensorMulMat`. -/
theorem tensorMulMat_matMulTensor (P : Matrix ι ι R) (M : (Fin r → ι) → R) (Q : Matrix ι ι R) :
    tensorMulMat (matMulTensor P M) Q = matMulTensor P (tensorMulMat M Q) := by
  cases r with
  | zero => simp
  | succ d =>
    funext α
    have hmat (B : (Fin (d + 1) → ι) → R) (β : Fin (d + 1) → ι) :
        matMulTensor P B β = ∑ j : ι, P (β 0) j * B (Function.update β 0 j) := by
      rw [matMulTensor_apply (Nat.succ_pos d)]; rfl
    have hten (B : (Fin (d + 1) → ι) → R) (β : Fin (d + 1) → ι) :
        tensorMulMat B Q β =
          ∑ γ : Fin d → ι, B (Fin.cons (β 0) γ) * ∏ k : Fin d, Q (γ k) (β k.succ) := by
      rw [tensorMulMat_apply (Nat.succ_pos d)]; rfl
    rw [hten, hmat]
    simp_rw [hmat, hten, Fin.cons_zero, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hupd :
        Function.update (Fin.cons (α 0) γ : Fin (d + 1) → ι) 0 j = Fin.cons j γ := by
      funext t; refine Fin.cases (by simp) (fun l ↦ ?_) t
      rw [Function.update_of_ne (Fin.succ_ne_zero l), Fin.cons_succ, Fin.cons_succ]
    have h0 : Function.update α 0 j 0 = j := Function.update_self 0 j α
    have hsucc (k : Fin d) : Function.update α 0 j k.succ = α k.succ :=
      Function.update_of_ne (Fin.succ_ne_zero k) j α
    simp_rw [hupd, h0, hsucc, mul_assoc]

end MatrixTensorShaoProducts

/-! ### Section 4: Principal subtensors and zero-padded vector extensions (Definition 2.3) -/

section PrincipalSubtensor

/-- The principal subtensor `M^J` obtained by restricting all `r` modes of `M` to `J : Finset ι`.
-/
def principalSubtensor {r : ℕ} {ι R : Type*} (M : (Fin r → ι) → R) (J : Finset ι) :
    (Fin r → J) → R := fun α ↦ M (Subtype.val ∘ α)
theorem principalSubtensor_def {r : ℕ} {ι R : Type*} (M : (Fin r → ι) → R) (J : Finset ι) :
    principalSubtensor M J = fun α : Fin r → J ↦ M (Subtype.val ∘ α) := rfl
@[simp, grind =] theorem principalSubtensor_apply {r : ℕ} {ι R : Type*} (M : (Fin r → ι) → R)
    (J : Finset ι) (α : Fin r → J) : principalSubtensor M J α = M (Subtype.val ∘ α) := rfl

/-- Zero-padded extension of a subvector `u : J → R` to the ambient index type `ι`. -/
def extendByZero {ι R : Type*} [DecidableEq ι] [Zero R] (J : Finset ι) (u : J → R) : ι → R :=
  fun i ↦ if hi : i ∈ J then u ⟨i, hi⟩ else 0
theorem extendByZero_def {ι R : Type*} [DecidableEq ι] [Zero R] (J : Finset ι) (u : J → R) :
    extendByZero J u = fun i ↦ if hi : i ∈ J then u ⟨i, hi⟩ else 0 := rfl
theorem extendByZero_apply {ι R : Type*} [DecidableEq ι] [Zero R] (J : Finset ι) (u : J → R)
    (i : ι) : extendByZero J u i = if hi : i ∈ J then u ⟨i, hi⟩ else 0 := rfl
@[simp, grind =] theorem extendByZero_coe {ι R : Type*} [DecidableEq ι] [Zero R] (J : Finset ι)
    (u : J → R) (k : J) : extendByZero J u k = u k := by simp [extendByZero, k.2]
theorem extendByZero_of_mem {ι R : Type*} [DecidableEq ι] [Zero R] (J : Finset ι) (u : J → R)
    {i : ι} (hi : i ∈ J) : extendByZero J u i = u ⟨i, hi⟩ := by simp [extendByZero, hi]
@[simp, grind =] theorem extendByZero_of_notMem {ι R : Type*} [DecidableEq ι] [Zero R]
    (J : Finset ι) (u : J → R) {i : ι} (hi : i ∉ J) : extendByZero J u i = 0 := by
  simp [extendByZero, hi]

/-- `extendByZero J u` preserves coordinatewise nonnegativity. -/
theorem extendByZero_nonneg {ι R : Type*} [DecidableEq ι] [Zero R] [Preorder R] {J : Finset ι}
    {u : J → R} (hu : ∀ k : J, 0 ≤ u k) (i : ι) : 0 ≤ extendByZero J u i := by
  rw [extendByZero_apply]; split_ifs with hi; exacts [hu ⟨i, hi⟩, le_rfl]

/-- `extendByZero J u` vanishes iff `u` vanishes. -/
@[simp] theorem extendByZero_eq_zero_iff {ι R : Type*} [DecidableEq ι] [Zero R] {J : Finset ι}
    {u : J → R} : extendByZero J u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrFun h k
  · subst h; funext i; simp [extendByZero_apply]

/-- Contracting `M` against `extendByZero J u` at `k : J` agrees with contracting
`principalSubtensor M J` against `u` at `k`. -/
theorem tensorMulVec_extendByZero {r : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (M : (Fin r → ι) → R) (J : Finset ι) (u : J → R) (k : J) :
    Complementarity.tensorMulVec M (extendByZero J u) k =
      Complementarity.tensorMulVec (principalSubtensor M J) u k := by
  cases r with
  | zero => simp
  | succ d =>
    rw [tensorMulVec_eq_contract, tensorMulVec_eq_contract, Hypermatrix.contract_apply_succ,
      Hypermatrix.contract_apply_succ]
    let emb : (Fin d → J) ↪ (Fin d → ι) :=
      ⟨fun α ↦ Subtype.val ∘ α, fun α₁ α₂ h ↦ funext fun j ↦ Subtype.ext (congrFun h j)⟩
    have hsub :
        ∑ β : Fin d → ι, M (Fin.cons (k : ι) β) * ∏ j : Fin d, extendByZero J u (β j) =
          ∑ β ∈ Finset.univ.map emb,
            M (Fin.cons (k : ι) β) * ∏ j : Fin d, extendByZero J u (β j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun β _ hnot ↦ ?_
      have hnot_all : ¬ ∀ j : Fin d, β j ∈ J := fun hall ↦
        hnot (Finset.mem_map.mpr ⟨fun j ↦ ⟨β j, hall j⟩, Finset.mem_univ _, rfl⟩)
      push Not at hnot_all; obtain ⟨j, hj⟩ := hnot_all
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (extendByZero_of_notMem J u hj), mul_zero]
    rw [hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hcons : Subtype.val ∘ Fin.cons k α = Fin.cons (k : ι) (Subtype.val ∘ α) :=
      funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
    have hemb : emb α = Subtype.val ∘ α := rfl
    have hprod : (∏ j : Fin d, extendByZero J u ((Subtype.val ∘ α) j)) = ∏ j : Fin d, u (α j) :=
      Finset.prod_congr rfl fun j _ ↦ extendByZero_coe J u (α j)
    rw [hemb, hprod, principalSubtensor_apply, hcons]

end PrincipalSubtensor

/-! ### Section 5: TCP feasibility, solvability, and structured classes (Definitions 2.4–2.10) -/

section TCPClasses
variable {r : ℕ} {ι : Type*} [Fintype ι]

/-- A vector `u` is feasible for `TCP(M, q)` if `0 ≤ u` and `0 ≤ tensorMulVec M u + q`. -/
def IsTCPFeasibleVec (M : (Fin r → ι) → ℝ) (q u : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ ∀ i, 0 ≤ (Complementarity.tensorMulVec M u + q) i
theorem isTCPFeasibleVec_def (M : (Fin r → ι) → ℝ) (q u : ι → ℝ) :
    IsTCPFeasibleVec M q u =
      ((∀ i, 0 ≤ u i) ∧ ∀ i, 0 ≤ (Complementarity.tensorMulVec M u + q) i) := rfl
@[simp, grind =] theorem isTCPFeasibleVec_iff {M : (Fin r → ι) → ℝ} {q u : ι → ℝ} :
    IsTCPFeasibleVec M q u ↔
      (∀ i, 0 ≤ u i) ∧ ∀ i, 0 ≤ (Complementarity.tensorMulVec M u + q) i := Iff.rfl

/-- `IsTCPFeasibleVec M q u` coincides with membership in `Complementarity.tcpFeasibleSet M q`. -/
theorem isTCPFeasibleVec_iff_mem_tcpFeasibleSet {M : (Fin r → ι) → ℝ} {q u : ι → ℝ} :
    IsTCPFeasibleVec M q u ↔ u ∈ Complementarity.tcpFeasibleSet M q :=
  Complementarity.mem_tcpFeasibleSet.symm

/-- A vector `u` is strictly feasible for `TCP(M, q)` if `0 < u` and `0 < tensorMulVec M u + q`
entrywise. -/
def IsStrictlyTCPFeasibleVec (M : (Fin r → ι) → ℝ) (q u : ι → ℝ) : Prop :=
  (∀ i, 0 < u i) ∧ ∀ i, 0 < (Complementarity.tensorMulVec M u + q) i
theorem isStrictlyTCPFeasibleVec_def (M : (Fin r → ι) → ℝ) (q u : ι → ℝ) :
    IsStrictlyTCPFeasibleVec M q u =
      ((∀ i, 0 < u i) ∧ ∀ i, 0 < (Complementarity.tensorMulVec M u + q) i) := rfl
@[simp, grind =] theorem isStrictlyTCPFeasibleVec_iff {M : (Fin r → ι) → ℝ} {q u : ι → ℝ} :
    IsStrictlyTCPFeasibleVec M q u ↔
      (∀ i, 0 < u i) ∧ ∀ i, 0 < (Complementarity.tensorMulVec M u + q) i := Iff.rfl

/-- Every strictly feasible vector of `TCP(M, q)` is feasible. -/
theorem IsStrictlyTCPFeasibleVec.isTCPFeasibleVec {M : (Fin r → ι) → ℝ} {q u : ι → ℝ}
    (hu : IsStrictlyTCPFeasibleVec M q u) : IsTCPFeasibleVec M q u :=
  ⟨fun i ↦ (hu.1 i).le, fun i ↦ (hu.2 i).le⟩

/-- `TCP(M, q)` is feasible if it admits at least one feasible vector. -/
def IsTCPFeasible (M : (Fin r → ι) → ℝ) (q : ι → ℝ) : Prop :=
  ∃ u : ι → ℝ, IsTCPFeasibleVec M q u
theorem isTCPFeasible_def (M : (Fin r → ι) → ℝ) (q : ι → ℝ) :
    IsTCPFeasible M q = ∃ u : ι → ℝ, IsTCPFeasibleVec M q u := rfl
@[simp, grind =] theorem isTCPFeasible_iff {M : (Fin r → ι) → ℝ} {q : ι → ℝ} :
    IsTCPFeasible M q ↔ ∃ u : ι → ℝ, IsTCPFeasibleVec M q u := Iff.rfl

/-- `IsTCPFeasible M q` iff `Complementarity.tcpFeasibleSet M q` is nonempty. -/
theorem isTCPFeasible_iff_tcpFeasibleSet_nonempty {M : (Fin r → ι) → ℝ} {q : ι → ℝ} :
    IsTCPFeasible M q ↔ (Complementarity.tcpFeasibleSet M q).Nonempty :=
  exists_congr fun _ ↦ isTCPFeasibleVec_iff_mem_tcpFeasibleSet

/-- `TCP(M, q)` is strictly feasible if it admits at least one strictly feasible vector. -/
def IsStrictlyTCPFeasible (M : (Fin r → ι) → ℝ) (q : ι → ℝ) : Prop :=
  ∃ u : ι → ℝ, IsStrictlyTCPFeasibleVec M q u
theorem isStrictlyTCPFeasible_def (M : (Fin r → ι) → ℝ) (q : ι → ℝ) :
    IsStrictlyTCPFeasible M q = ∃ u : ι → ℝ, IsStrictlyTCPFeasibleVec M q u := rfl
@[simp, grind =] theorem isStrictlyTCPFeasible_iff {M : (Fin r → ι) → ℝ} {q : ι → ℝ} :
    IsStrictlyTCPFeasible M q ↔ ∃ u : ι → ℝ, IsStrictlyTCPFeasibleVec M q u := Iff.rfl

/-- Strict feasibility of `TCP(M, q)` implies feasibility. -/
theorem IsStrictlyTCPFeasible.isTCPFeasible {M : (Fin r → ι) → ℝ} {q : ι → ℝ}
    (h : IsStrictlyTCPFeasible M q) : IsTCPFeasible M q :=
  let ⟨u, hu⟩ := h; ⟨u, hu.isTCPFeasibleVec⟩

/-- Homogeneous strict feasibility `IsStrictlyTCPFeasible M 0` coincides with
`Complementarity.IsSTensor M`. -/
theorem isStrictlyTCPFeasible_zero_iff_isSTensor {M : (Fin r → ι) → ℝ} :
    IsStrictlyTCPFeasible M 0 ↔ Complementarity.IsSTensor M := by
  simp [Complementarity.isSTensor_iff]

/-- `TCP(M, q)` is solvable if it admits a complementarity solution `u`. -/
def IsTCPSolvable (M : (Fin r → ι) → ℝ) (q : ι → ℝ) : Prop :=
  ∃ u : ι → ℝ, Complementarity.IsTCPSolution M q u
theorem isTCPSolvable_def (M : (Fin r → ι) → ℝ) (q : ι → ℝ) :
    IsTCPSolvable M q = ∃ u : ι → ℝ, Complementarity.IsTCPSolution M q u := rfl
@[simp, grind =] theorem isTCPSolvable_iff {M : (Fin r → ι) → ℝ} {q : ι → ℝ} :
    IsTCPSolvable M q ↔ ∃ u : ι → ℝ, Complementarity.IsTCPSolution M q u := Iff.rfl

/-- `IsTCPSolvable M q` iff `Complementarity.tcpSolutionSet M q` is nonempty. -/
theorem isTCPSolvable_iff_tcpSolutionSet_nonempty {M : (Fin r → ι) → ℝ} {q : ι → ℝ} :
    IsTCPSolvable M q ↔ (Complementarity.tcpSolutionSet M q).Nonempty :=
  exists_congr fun _ ↦ Complementarity.mem_tcpSolutionSet.symm

/-- Dot-product characterization of `IsTCPSolvable M q` via feasible vectors. -/
theorem isTCPSolvable_iff_exists_feasibleVec_dotProduct_eq_zero {M : (Fin r → ι) → ℝ}
    {q : ι → ℝ} :
    IsTCPSolvable M q ↔
      ∃ u : ι → ℝ, IsTCPFeasibleVec M q u ∧ u ⬝ᵥ (Complementarity.tensorMulVec M u + q) = 0 := by
  simp_rw [isTCPSolvable_iff, Complementarity.isTCPSolution_iff_dotProduct_eq_zero,
    isTCPFeasibleVec_iff, and_assoc]

/-- Solvability of `TCP(M, q)` implies feasibility of `TCP(M, q)`. -/
theorem IsTCPSolvable.isTCPFeasible {M : (Fin r → ι) → ℝ} {q : ι → ℝ}
    (h : IsTCPSolvable M q) : IsTCPFeasible M q := by
  obtain ⟨u, hu⟩ := h; rw [Complementarity.isTCPSolution_iff] at hu; exact ⟨u, hu.1, hu.2.1⟩

/-- A real tensor `M` is a `P₀`-tensor if every nonzero vector `u` has a nonzero coordinate `u i`
satisfying `0 ≤ u i * tensorMulVec M u i`. -/
def IsP0Tensor (M : (Fin r → ι) → ℝ) : Prop :=
  ∀ u : ι → ℝ, u ≠ 0 → ∃ i : ι, u i ≠ 0 ∧ 0 ≤ u i * Complementarity.tensorMulVec M u i
theorem isP0Tensor_def (M : (Fin r → ι) → ℝ) :
    IsP0Tensor M = ∀ u : ι → ℝ, u ≠ 0 →
      ∃ i : ι, u i ≠ 0 ∧ 0 ≤ u i * Complementarity.tensorMulVec M u i := rfl
@[simp, grind =] theorem isP0Tensor_iff {M : (Fin r → ι) → ℝ} :
    IsP0Tensor M ↔ ∀ u : ι → ℝ, u ≠ 0 →
      ∃ i : ι, u i ≠ 0 ∧ 0 ≤ u i * Complementarity.tensorMulVec M u i := Iff.rfl

/-- Compatibility between `Complementarity.IsPTensor` and the explicit `u i ≠ 0` formulation. -/
theorem isPTensor_iff_forall_ne_zero_exists {M : (Fin r → ι) → ℝ} :
    Complementarity.IsPTensor M ↔
      ∀ u : ι → ℝ, u ≠ 0 → ∃ i : ι, u i ≠ 0 ∧ 0 < u i * Complementarity.tensorMulVec M u i := by
  rw [Complementarity.isPTensor_iff]
  refine forall_congr' fun u ↦ imp_congr_right fun _ ↦ exists_congr fun i ↦ ?_
  exact ⟨fun h ↦ ⟨fun h0 ↦ by rw [h0, zero_mul] at h; exact lt_irrefl 0 h, h⟩, And.right⟩

/-- Every `P`-tensor is a `P₀`-tensor. -/
theorem isP0Tensor_of_isPTensor {M : (Fin r → ι) → ℝ} (hM : Complementarity.IsPTensor M) :
    IsP0Tensor M := fun u hu ↦
  let ⟨i, hi_ne, hi_pos⟩ := isPTensor_iff_forall_ne_zero_exists.mp hM u hu
  ⟨i, hi_ne, hi_pos.le⟩

/-- For `2 ≤ r`, `M` is an `R₀`-tensor iff `0` is the unique solution of `TCP(M, 0)`. -/
theorem isR0Tensor_iff_existsUnique (hr : 2 ≤ r) {M : (Fin r → ι) → ℝ} :
    Complementarity.IsR0Tensor M ↔ ∃! u : ι → ℝ, Complementarity.IsTCPSolution M 0 u := by
  have hzero : Complementarity.IsTCPSolution M 0 0 := by
    rw [Complementarity.isTCPSolution_iff, Complementarity.tensorMulVec_zero_right hr]; simp
  rw [Complementarity.isR0Tensor_iff]
  exact ⟨fun h ↦ ⟨0, hzero, h⟩, fun ⟨_, _, hunique⟩ u hu ↦
    (hunique u hu).trans (hunique 0 hzero).symm⟩

/-- A real tensor `M` is an `R`-tensor if it is an `R₀`-tensor and `0` is the only solution to
`TCP(M, fun _ ↦ 1)`. -/
def IsRTensor (M : (Fin r → ι) → ℝ) : Prop :=
  Complementarity.IsR0Tensor M ∧
    ∀ u : ι → ℝ, Complementarity.IsTCPSolution M (fun _ ↦ 1) u → u = 0
theorem isRTensor_def (M : (Fin r → ι) → ℝ) :
    IsRTensor M = (Complementarity.IsR0Tensor M ∧
      ∀ u : ι → ℝ, Complementarity.IsTCPSolution M (fun _ ↦ 1) u → u = 0) := rfl
@[simp, grind =] theorem isRTensor_iff {M : (Fin r → ι) → ℝ} :
    IsRTensor M ↔ Complementarity.IsR0Tensor M ∧
      ∀ u : ι → ℝ, Complementarity.IsTCPSolution M (fun _ ↦ 1) u → u = 0 := Iff.rfl

/-- Every `R`-tensor is an `R₀`-tensor. -/
theorem IsRTensor.isR0Tensor {M : (Fin r → ι) → ℝ} (hM : IsRTensor M) :
    Complementarity.IsR0Tensor M := hM.1

/-- For `2 ≤ r`, `M` is an `R`-tensor iff both `TCP(M, 0)` and `TCP(M, fun _ ↦ 1)` admit unique
solutions. -/
theorem isRTensor_iff_existsUnique (hr : 2 ≤ r) {M : (Fin r → ι) → ℝ} :
    IsRTensor M ↔
      (∃! u : ι → ℝ, Complementarity.IsTCPSolution M 0 u) ∧
        (∃! u : ι → ℝ, Complementarity.IsTCPSolution M (fun _ ↦ 1) u) := by
  have hone : Complementarity.IsTCPSolution M (fun _ ↦ 1) 0 := by
    rw [Complementarity.isTCPSolution_iff, Complementarity.tensorMulVec_zero_right hr]; simp
  rw [isRTensor_iff, isR0Tensor_iff_existsUnique hr]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨0, hone, h⟩, fun ⟨_, _, hunique⟩ u hu ↦
    (hunique u hu).trans (hunique 0 hone).symm⟩

/-- A real tensor `M` is a `Q`-tensor if `TCP(M, q)` is solvable for every `q : ι → ℝ`. -/
def IsQTensor (M : (Fin r → ι) → ℝ) : Prop :=
  ∀ q : ι → ℝ, ∃ u : ι → ℝ, Complementarity.IsTCPSolution M q u
theorem isQTensor_def (M : (Fin r → ι) → ℝ) :
    IsQTensor M = ∀ q : ι → ℝ, ∃ u : ι → ℝ, Complementarity.IsTCPSolution M q u := rfl
@[simp, grind =] theorem isQTensor_iff {M : (Fin r → ι) → ℝ} :
    IsQTensor M ↔ ∀ q : ι → ℝ, ∃ u : ι → ℝ, Complementarity.IsTCPSolution M q u := Iff.rfl

/-- `IsQTensor M` iff `IsTCPSolvable M q` holds for every `q`. -/
theorem isQTensor_iff_forall_isTCPSolvable {M : (Fin r → ι) → ℝ} :
    IsQTensor M ↔ ∀ q : ι → ℝ, IsTCPSolvable M q := Iff.rfl

/-- An order-`2` matrix tensor `Complementarity.tensorOfMatrix M` is a `Q`-tensor iff `M` is a
`Q`-matrix. -/
theorem isQTensor_tensorOfMatrix_iff_isQMatrix {M : Matrix ι ι ℝ} :
    IsQTensor (Complementarity.tensorOfMatrix M) ↔ M.IsQMatrix := by
  rw [isQTensor_iff, Matrix.isQMatrix_iff]
  simp only [Complementarity.isTCPSolution_tensorOfMatrix_iff_isLCPSolution]

/-- Every `P`-tensor of order `2 ≤ r` is a `Q`-tensor. -/
theorem isQTensor_of_isPTensor (hr : 2 ≤ r) {M : (Fin r → ι) → ℝ}
    (hM : Complementarity.IsPTensor M) : IsQTensor M := fun q ↦
  let ⟨u, hu⟩ := hM.nonempty_tcpSolutionSet hr q
  ⟨u, Complementarity.mem_tcpSolutionSet.mp hu⟩

end TCPClasses

/-! ### Section 6: Row-diagonal tensors and majorization matrix (Definitions 2.11–2.12, Lemma 2.1)
-/

section RowDiagonalAndMajorization

/-- An order-`r` tensor `M` is row-diagonal if all of its row subtensors
`Complementarity.rowSubtensor M i` are diagonal tensors. -/
def IsRowDiagonal {r : ℕ} {ι R : Type*} [Zero R] (M : (Fin r → ι) → R) : Prop :=
  ∀ i : ι, IsDiagonalTensor (Complementarity.rowSubtensor M i)
theorem isRowDiagonal_def {r : ℕ} {ι R : Type*} [Zero R] (M : (Fin r → ι) → R) :
    IsRowDiagonal M = ∀ i : ι, IsDiagonalTensor (Complementarity.rowSubtensor M i) := rfl
@[simp, grind =] theorem isRowDiagonal_iff {r : ℕ} {ι R : Type*} [Zero R]
    {M : (Fin r → ι) → R} :
    IsRowDiagonal M ↔ ∀ i : ι, IsDiagonalTensor (Complementarity.rowSubtensor M i) := Iff.rfl

/-- Every diagonal tensor is row-diagonal. -/
theorem IsDiagonalTensor.isRowDiagonal {r : ℕ} {ι R : Type*} [Zero R] {M : (Fin r → ι) → R}
    (hM : IsDiagonalTensor M) : IsRowDiagonal M := by
  intro i α ⟨j, k, hjk⟩
  by_cases hr : 1 ≤ r
  · rw [Complementarity.rowSubtensor_apply hr]
    refine hM _ ⟨Fin.cast (Nat.sub_add_cancel hr) j.succ,
      Fin.cast (Nat.sub_add_cancel hr) k.succ, ?_⟩
    simpa [Function.comp_apply] using hjk
  · obtain rfl : r = 0 := by omega
    simp

/-- `IsRowDiagonal M` is equivalent to `Hypermatrix.IsMajorizationSupported M`. -/
theorem isRowDiagonal_iff_isMajorizationSupported {r : ℕ} {ι R : Type*} [Zero R]
    {M : (Fin r → ι) → R} : IsRowDiagonal M ↔ Hypermatrix.IsMajorizationSupported M := by
  cases r with
  | zero =>
    exact iff_of_true (fun _ _ ⟨j, _, _⟩ ↦ Fin.elim0 j)
      (Hypermatrix.isMajorizationSupported_of_le_two (by decide) M)
  | succ d =>
    rw [isRowDiagonal_iff, Hypermatrix.isMajorizationSupported_iff]
    refine ⟨fun h idx ⟨j, k, hj, hk, hne⟩ ↦ ?_, fun h i α ⟨j, k, hne⟩ ↦ ?_⟩
    · let j' : Fin d := j.pred (Fin.ne_of_val_ne hj)
      let k' : Fin d := k.pred (Fin.ne_of_val_ne hk)
      have htail : Fin.tail idx j' ≠ Fin.tail idx k' := by
        simpa [Fin.tail, j', k', Fin.succ_pred] using hne
      have hrow := h (idx 0) (Fin.tail idx) ⟨j', k', htail⟩
      rw [Complementarity.rowSubtensor_apply (Nat.succ_pos d)] at hrow
      simpa [Fin.cons_self_tail] using hrow
    · rw [Complementarity.rowSubtensor_apply (Nat.succ_pos d)]
      exact h (Fin.cons i α) ⟨j.succ, k.succ, Nat.succ_ne_zero j, Nat.succ_ne_zero k, hne⟩

/-- Entrywise evaluation of `matMulTensor P (Complementarity.idTensor r ι)` for `2 ≤ r`. -/
theorem matMulTensor_idTensor_apply {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hr : 2 ≤ r) (P : Matrix ι ι ℝ) (α : Fin r → ι) :
    matMulTensor P (Complementarity.idTensor r ι) α =
      if ∀ j k : Fin r, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → α j = α k then
        P (α ⟨0, by omega⟩) (α ⟨1, by omega⟩)
      else 0 := by
  have hr1 : 1 ≤ r := by omega
  have hr0 : 0 < r := by omega
  rw [matMulTensor_apply hr1]
  split_ifs with hall
  · rw [Finset.sum_eq_single (α ⟨1, hr⟩)]
    · have hconst : ∀ j : Fin r,
          Function.update α ⟨0, hr1⟩ (α ⟨1, hr⟩) j =
            Function.update α ⟨0, hr1⟩ (α ⟨1, hr⟩) ⟨0, hr0⟩ := by
        intro j
        by_cases hj : (j : ℕ) = 0
        · have hj0 : j = ⟨0, hr1⟩ := Fin.ext hj; subst hj0; rfl
        · have hj_ne : j ≠ ⟨0, hr1⟩ := fun h ↦ hj (congrArg Fin.val h)
          rw [Function.update_of_ne hj_ne, Function.update_self]
          exact hall j ⟨1, hr⟩ hj Nat.one_ne_zero
      rw [Complementarity.idTensor_apply_of_pos hr0, ite_eq_left hconst, mul_one]
    · intro b _ hb
      have hnot : ¬ ∀ j : Fin r,
          Function.update α ⟨0, hr1⟩ b j =
            Function.update α ⟨0, hr1⟩ b ⟨0, hr0⟩ := by
        intro hc
        have hc1 := hc ⟨1, hr⟩
        have h1_ne : (⟨1, hr⟩ : Fin r) ≠ ⟨0, hr1⟩ := Fin.ne_of_val_ne Nat.one_ne_zero
        rw [Function.update_of_ne h1_ne, Function.update_self] at hc1
        exact hb hc1.symm
      rw [Complementarity.idTensor_apply_of_pos hr0, ite_eq_right hnot, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    push Not at hall; obtain ⟨j, k, hj, hk, hne⟩ := hall
    have hnot : ¬ ∀ t : Fin r,
        Function.update α ⟨0, hr1⟩ b t =
          Function.update α ⟨0, hr1⟩ b ⟨0, hr0⟩ := by
      intro hc
      have hj_ne : j ≠ ⟨0, hr1⟩ := fun h ↦ hj (congrArg Fin.val h)
      have hk_ne : k ≠ ⟨0, hr1⟩ := fun h ↦ hk (congrArg Fin.val h)
      have hjk := (hc j).trans (hc k).symm
      rw [Function.update_of_ne hj_ne, Function.update_of_ne hk_ne] at hjk
      exact hne hjk
    rw [Complementarity.idTensor_apply_of_pos hr0, ite_eq_right hnot, mul_zero]

/-- For `2 ≤ r`, an order-`r` real tensor `M` is row-diagonal iff it factors as
`matMulTensor (Hypermatrix.majorizationMatrix M) (Complementarity.idTensor r ι)`. -/
theorem isRowDiagonal_iff_eq_matMulTensor_idTensor {r : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hr : 2 ≤ r) {M : (Fin r → ι) → ℝ} :
    IsRowDiagonal M ↔
      M = matMulTensor (Hypermatrix.majorizationMatrix M) (Complementarity.idTensor r ι) := by
  rw [isRowDiagonal_iff_isMajorizationSupported, Hypermatrix.isMajorizationSupported_iff]
  refine ⟨fun hM ↦ funext fun α ↦ ?_, fun hEq idx ⟨j, k, hj, hk, hne⟩ ↦ ?_⟩
  · rw [matMulTensor_idTensor_apply hr]
    split_ifs with hall
    · rw [Hypermatrix.majorizationMatrix_apply]
      refine congrArg M (funext fun k ↦ ?_)
      rw [Hypermatrix.majorizationIdx_apply]
      split_ifs with hk0
      · exact congrArg α (Fin.ext hk0)
      · exact hall k ⟨1, hr⟩ hk0 Nat.one_ne_zero
    · push Not at hall; obtain ⟨j, k, hj, hk, hne⟩ := hall; exact hM α ⟨j, k, hj, hk, hne⟩
  · rw [hEq, matMulTensor_idTensor_apply hr]
    split_ifs with hall
    · exact absurd (hall j k hj hk) hne
    · rfl

/-- Shao-product formulation of the row-diagonal factorization: for `2 ≤ r`, `M` is row-diagonal
iff `M` equals `Complementarity.shaoProd (tensorOfMatrix (majorizationMatrix M)) (idTensor r ι)` up
to `Hypermatrix.castOrder`. -/
theorem isRowDiagonal_iff_eq_shaoProd_idTensor {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hr : 2 ≤ r) {M : (Fin r → ι) → ℝ} :
    IsRowDiagonal M ↔
      M = Hypermatrix.castOrder (by omega)
        (Complementarity.shaoProd
          (Complementarity.tensorOfMatrix (Hypermatrix.majorizationMatrix M))
          (Complementarity.idTensor r ι)) := by
  rw [isRowDiagonal_iff_eq_matMulTensor_idTensor hr,
    matMulTensor_eq_castOrder_shaoProd (by omega : 1 ≤ r)]

/-- Contracting a row-diagonal tensor `M` of order `2 ≤ r` against `u` multiplies its majorization
matrix by `Hypermatrix.powVec (r - 1) u`. -/
theorem IsRowDiagonal.tensorMulVec_eq {r : ℕ} {ι R : Type*} [Fintype ι] [CommSemiring R]
    (hr : 2 ≤ r) {M : (Fin r → ι) → R} (hM : IsRowDiagonal M) (u : ι → R) :
    Complementarity.tensorMulVec M u =
      Hypermatrix.majorizationMatrix M *ᵥ Hypermatrix.powVec (r - 1) u := by
  ext i
  rw [tensorMulVec_eq_contract,
    Hypermatrix.contract_eq_of_isMajorizationSupported hr
      (isRowDiagonal_iff_isMajorizationSupported.mp hM),
    Matrix.mulVec, dotProduct]
  rfl

end RowDiagonalAndMajorization

/-! ### Section 7: Semipositive and strictly semipositive tensors (Definition 3.1, Theorem 2.1) -/

section SemipositiveBasic
variable {r : ℕ} {ι : Type*} [Fintype ι]

/-- A real tensor `M` is semipositive if for every nonzero nonnegative vector `u`, some strictly
positive coordinate `0 < u l` satisfies `0 ≤ tensorMulVec M u l`. -/
def IsSemipositiveTensor (M : (Fin r → ι) → ℝ) : Prop :=
  ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → u ≠ 0 →
    ∃ l : ι, 0 < u l ∧ 0 ≤ Complementarity.tensorMulVec M u l
theorem isSemipositiveTensor_def (M : (Fin r → ι) → ℝ) :
    IsSemipositiveTensor M = ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → u ≠ 0 →
      ∃ l : ι, 0 < u l ∧ 0 ≤ Complementarity.tensorMulVec M u l := rfl
@[simp, grind =] theorem isSemipositiveTensor_iff {M : (Fin r → ι) → ℝ} :
    IsSemipositiveTensor M ↔ ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → u ≠ 0 →
      ∃ l : ι, 0 < u l ∧ 0 ≤ Complementarity.tensorMulVec M u l := Iff.rfl

/-- A real tensor `M` is strictly semipositive if for every nonzero nonnegative vector `u`, some
strictly positive coordinate `0 < u l` satisfies `0 < tensorMulVec M u l`. -/
def IsStrictlySemipositiveTensor (M : (Fin r → ι) → ℝ) : Prop :=
  ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → u ≠ 0 →
    ∃ l : ι, 0 < u l ∧ 0 < Complementarity.tensorMulVec M u l
theorem isStrictlySemipositiveTensor_def (M : (Fin r → ι) → ℝ) :
    IsStrictlySemipositiveTensor M = ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → u ≠ 0 →
      ∃ l : ι, 0 < u l ∧ 0 < Complementarity.tensorMulVec M u l := rfl
@[simp, grind =] theorem isStrictlySemipositiveTensor_iff {M : (Fin r → ι) → ℝ} :
    IsStrictlySemipositiveTensor M ↔ ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → u ≠ 0 →
      ∃ l : ι, 0 < u l ∧ 0 < Complementarity.tensorMulVec M u l := Iff.rfl

/-- Every strictly semipositive tensor is semipositive. -/
theorem IsStrictlySemipositiveTensor.isSemipositiveTensor {M : (Fin r → ι) → ℝ}
    (hM : IsStrictlySemipositiveTensor M) : IsSemipositiveTensor M :=
  fun u hu hne ↦ let ⟨l, hul, hMl⟩ := hM u hu hne; ⟨l, hul, hMl.le⟩

/-- `Complementarity.tensorOfMatrix M` is semipositive iff `M` is semimonotone. -/
theorem isSemipositiveTensor_tensorOfMatrix_iff_isSemimonotone {M : Matrix ι ι ℝ} :
    IsSemipositiveTensor (Complementarity.tensorOfMatrix M) ↔ IsSemimonotone M := by
  simp [isSemipositiveTensor_iff, isSemimonotone_iff]

/-- `Complementarity.tensorOfMatrix M` is strictly semipositive iff `M` is strictly semimonotone.
-/
theorem isStrictlySemipositiveTensor_tensorOfMatrix_iff_isStrictlySemimonotone
    {M : Matrix ι ι ℝ} :
    IsStrictlySemipositiveTensor (Complementarity.tensorOfMatrix M) ↔
      IsStrictlySemimonotone M := by
  simp [isStrictlySemipositiveTensor_iff, isStrictlySemimonotone_iff]

/-- Every `P₀`-tensor is semipositive. -/
theorem IsP0Tensor.isSemipositiveTensor {M : (Fin r → ι) → ℝ} (hM : IsP0Tensor M) :
    IsSemipositiveTensor M := by
  intro u hu hne; obtain ⟨l, hul_ne, hprod⟩ := hM u hne
  have hul : 0 < u l := lt_of_le_of_ne (hu l) (Ne.symm hul_ne)
  exact ⟨l, hul, nonneg_of_mul_nonneg_right hprod hul⟩

/-- Every `P`-tensor is strictly semipositive. -/
theorem isStrictlySemipositiveTensor_of_isPTensor {M : (Fin r → ι) → ℝ}
    (hM : Complementarity.IsPTensor M) : IsStrictlySemipositiveTensor M := by
  intro u hu hne; obtain ⟨l, hul_ne, hprod⟩ := isPTensor_iff_forall_ne_zero_exists.mp hM u hne
  exact ⟨l, lt_of_le_of_ne (hu l) (Ne.symm hul_ne), pos_of_mul_pos_right hprod (hu l)⟩

/-- Every strictly semipositive tensor is an `R`-tensor. -/
theorem IsStrictlySemipositiveTensor.isRTensor {M : (Fin r → ι) → ℝ}
    (hM : IsStrictlySemipositiveTensor M) : IsRTensor M := by
  rw [isRTensor_iff, Complementarity.isR0Tensor_iff]
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · by_contra hne; rw [Complementarity.isTCPSolution_iff] at hu
    obtain ⟨l, hul, hMl⟩ := hM u hu.1 hne
    have hcomp := hu.2.2 l; simp only [Pi.add_apply, Pi.zero_apply, add_zero] at hcomp
    linarith [mul_pos hul hMl]
  · by_contra hne; rw [Complementarity.isTCPSolution_iff] at hu
    obtain ⟨l, hul, hMl⟩ := hM u hu.1 hne
    have hcomp := hu.2.2 l; simp only [Pi.add_apply] at hcomp
    linarith [mul_pos hul (by linarith : 0 < Complementarity.tensorMulVec M u l + 1)]

/-- Every principal subtensor of a semipositive tensor is semipositive. -/
theorem IsSemipositiveTensor.principalSubtensor {M : (Fin r → ι) → ℝ}
    (hM : IsSemipositiveTensor M) (J : Finset ι) :
    IsSemipositiveTensor (_root_.Papers.arxiv_2209_00387.principalSubtensor M J) := by
  classical
  intro u hu hne
  obtain ⟨l, hvl, hMl⟩ := hM (extendByZero J u) (extendByZero_nonneg hu) (by simpa using hne)
  have hl : l ∈ J := by
    by_contra hnot; rw [extendByZero_of_notMem J u hnot] at hvl; exact lt_irrefl 0 hvl
  rw [extendByZero_of_mem J u hl] at hvl
  exact ⟨⟨l, hl⟩, hvl, by rwa [← tensorMulVec_extendByZero M J u ⟨l, hl⟩]⟩

/-- Every principal subtensor of a strictly semipositive tensor is strictly semipositive. -/
theorem IsStrictlySemipositiveTensor.principalSubtensor {M : (Fin r → ι) → ℝ}
    (hM : IsStrictlySemipositiveTensor M) (J : Finset ι) :
    IsStrictlySemipositiveTensor (_root_.Papers.arxiv_2209_00387.principalSubtensor M J) := by
  classical
  intro u hu hne
  obtain ⟨l, hvl, hMl⟩ := hM (extendByZero J u) (extendByZero_nonneg hu) (by simpa using hne)
  have hl : l ∈ J := by
    by_contra hnot; rw [extendByZero_of_notMem J u hnot] at hvl; exact lt_irrefl 0 hvl
  rw [extendByZero_of_mem J u hl] at hvl
  exact ⟨⟨l, hl⟩, hvl, by rwa [← tensorMulVec_extendByZero M J u ⟨l, hl⟩]⟩

end SemipositiveBasic

/-! ### Section 8: TCP uniqueness and principal subtensor characterizations (Theorems 2.2–2.3) -/

section SemipositiveCharacterizations
variable {r : ℕ} {ι : Type*} [Fintype ι]

private lemma exists_coord_pos_of_nonneg_ne_zero {V : Type*} {u : V → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hne : u ≠ 0) : ∃ i : V, 0 < u i := by
  by_contra hall; push Not at hall; exact hne (funext fun i ↦ le_antisymm (hall i) (hu i))

/-- If `M` is semipositive and `q` is strictly positive, `0` is the only solution to `TCP(M, q)`.
-/
theorem IsSemipositiveTensor.eq_zero_of_isTCPSolution_of_pos {M : (Fin r → ι) → ℝ}
    (hM : IsSemipositiveTensor M) {q u : ι → ℝ} (hq : ∀ i, 0 < q i)
    (hu : Complementarity.IsTCPSolution M q u) : u = 0 := by
  by_contra hne; rw [Complementarity.isTCPSolution_iff] at hu
  obtain ⟨l, hul, hMl⟩ := hM u hu.1 hne
  have hcomp := hu.2.2 l; simp only [Pi.add_apply] at hcomp
  linarith [mul_pos hul (add_pos_of_nonneg_of_pos hMl (hq l))]

/-- For `2 ≤ r`, `M` is semipositive iff `TCP(M, q)` has a unique solution for every strictly
positive vector `q`. -/
theorem isSemipositiveTensor_iff_forall_pos_existsUnique_isTCPSolution (hr : 2 ≤ r)
    {M : (Fin r → ι) → ℝ} :
    IsSemipositiveTensor M ↔
      ∀ q : ι → ℝ, (∀ i, 0 < q i) → ∃! u : ι → ℝ, Complementarity.IsTCPSolution M q u := by
  refine ⟨fun hM q hq ↦ ?_, fun hb ↦ ?_⟩
  · have hzero : Complementarity.IsTCPSolution M q 0 := by
      rw [Complementarity.isTCPSolution_iff, Complementarity.tensorMulVec_zero_right hr]
      exact ⟨fun _ ↦ le_rfl, fun i ↦ by simpa using (hq i).le, fun _ ↦ by simp⟩
    exact ⟨0, hzero, fun u hu ↦ hM.eq_zero_of_isTCPSolution_of_pos hq hu⟩
  · by_contra hnot
    rw [isSemipositiveTensor_iff] at hnot; push Not at hnot
    obtain ⟨u, hu_nn, hu_ne, hu_neg⟩ := hnot
    classical
    let q : ι → ℝ := fun i ↦
      if 0 < u i then -Complementarity.tensorMulVec M u i
      else max 1 (-Complementarity.tensorMulVec M u i + 1)
    have hq_pos : ∀ i, 0 < q i := fun i ↦ by
      simp only [q]; split_ifs with hi
      · linarith [hu_neg i hi]
      · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsol0 : Complementarity.IsTCPSolution M q 0 := by
      rw [Complementarity.isTCPSolution_iff, Complementarity.tensorMulVec_zero_right hr]
      exact ⟨fun _ ↦ le_rfl, fun i ↦ by simpa using (hq_pos i).le, fun _ ↦ by simp⟩
    have hsolu : Complementarity.IsTCPSolution M q u := by
      rw [Complementarity.isTCPSolution_iff]
      refine ⟨hu_nn, fun i ↦ ?_, fun i ↦ ?_⟩
      · simp only [Pi.add_apply, q]; split_ifs with hi
        · linarith
        · linarith [le_max_right 1 (-Complementarity.tensorMulVec M u i + 1)]
      · simp only [Pi.add_apply, q]; split_ifs with hi
        · ring
        · rw [le_antisymm (le_of_not_gt hi) (hu_nn i), zero_mul]
    exact hu_ne ((hb q hq_pos).unique hsolu hsol0)

/-- On any nonempty subset `J : Finset ι`, a semipositive tensor `M` admits no nonnegative `u`
making `tensorMulVec (principalSubtensor M J) u` entrywise strictly negative. -/
theorem IsSemipositiveTensor.not_exists_principalSubtensor_neg {M : (Fin r → ι) → ℝ}
    (hM : IsSemipositiveTensor M) {J : Finset ι} (hJ : J.Nonempty) :
    ¬ ∃ u : J → ℝ, (∀ k, 0 ≤ u k) ∧
      ∀ k, Complementarity.tensorMulVec
        (_root_.Papers.arxiv_2209_00387.principalSubtensor M J) u k < 0 := by
  rintro ⟨u, hu_nn, hu_neg⟩
  obtain ⟨i₀, hi₀⟩ := hJ
  let k₀ : J := ⟨i₀, hi₀⟩
  cases r with
  | zero => have h0 := hu_neg k₀; simp at h0
  | succ d =>
    cases d with
    | zero =>
      let e : J → ℝ := fun _ ↦ 1
      have he_ne : e ≠ 0 := fun h ↦ by have h1 := congrFun h k₀; norm_num [e] at h1
      obtain ⟨k, _, hMk⟩ := (hM.principalSubtensor J) e (fun _ ↦ zero_le_one) he_ne
      have heq :
          Complementarity.tensorMulVec
              (_root_.Papers.arxiv_2209_00387.principalSubtensor M J) e k =
            Complementarity.tensorMulVec
              (_root_.Papers.arxiv_2209_00387.principalSubtensor M J) u k := by
        rw [tensorMulVec_eq_contract, tensorMulVec_eq_contract, Hypermatrix.contract_apply_succ,
          Hypermatrix.contract_apply_succ]
        simp
      linarith [hu_neg k]
    | succ d' =>
      have hu_ne : u ≠ 0 := fun h0 ↦ by
        subst h0; have hk := hu_neg k₀
        rw [Complementarity.tensorMulVec_zero_right (by omega : 2 ≤ d' + 2)] at hk
        exact lt_irrefl 0 hk
      obtain ⟨k, _, hMk⟩ := (hM.principalSubtensor J) u hu_nn hu_ne
      linarith [hu_neg k]

/-- A real tensor `M` is semipositive iff for every nonempty index subset `J : Finset ι`, the
system `u ≥ 0` and `tensorMulVec (principalSubtensor M J) u < 0` has no solution. -/
theorem isSemipositiveTensor_iff_forall_nonempty_not_exists_neg {M : (Fin r → ι) → ℝ} :
    IsSemipositiveTensor M ↔
      ∀ J : Finset ι, J.Nonempty →
        ¬ ∃ u : J → ℝ, (∀ k, 0 ≤ u k) ∧
          ∀ k, Complementarity.tensorMulVec (principalSubtensor M J) u k < 0 := by
  refine ⟨fun hM J hJ ↦ hM.not_exists_principalSubtensor_neg hJ, fun hc ↦ ?_⟩
  by_contra hnot
  rw [isSemipositiveTensor_iff] at hnot; push Not at hnot
  obtain ⟨u, hu_nn, hu_ne, hu_neg⟩ := hnot
  classical
  let J : Finset ι := Finset.univ.filter fun i ↦ 0 < u i
  obtain ⟨i₀, hi₀⟩ := exists_coord_pos_of_nonneg_ne_zero hu_nn hu_ne
  have hJ_ne : J.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let uJ : J → ℝ := fun k ↦ u k
  have hext : extendByZero J uJ = u := by
    funext i; rw [extendByZero_apply]; split_ifs with hi
    · rfl
    · have hnp : ¬ 0 < u i := fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
      exact (le_antisymm (le_of_not_gt hnp) (hu_nn i)).symm
  refine hc J hJ_ne ⟨uJ, fun k ↦ hu_nn k, fun k ↦ ?_⟩
  rw [← tensorMulVec_extendByZero M J uJ k, hext]
  exact hu_neg k (Finset.mem_filter.mp k.2).2

/-- Three-way equivalence for semipositive tensors of order `2 ≤ r` across the defining condition,
unique solvability of `TCP(M, q)` for `q > 0`, and nonexistence of negative solutions on nonempty
principal subtensors. -/
theorem isSemipositiveTensor_tfae (hr : 2 ≤ r) (M : (Fin r → ι) → ℝ) :
    [IsSemipositiveTensor M,
      ∀ q : ι → ℝ, (∀ i, 0 < q i) → ∃! u : ι → ℝ, Complementarity.IsTCPSolution M q u,
      ∀ J : Finset ι, J.Nonempty →
        ¬ ∃ u : J → ℝ, (∀ k, 0 ≤ u k) ∧
          ∀ k, Complementarity.tensorMulVec (principalSubtensor M J) u k < 0].TFAE := by
  tfae_have 1 ↔ 2 := isSemipositiveTensor_iff_forall_pos_existsUnique_isTCPSolution hr
  tfae_have 1 ↔ 3 := isSemipositiveTensor_iff_forall_nonempty_not_exists_neg
  tfae_finish

/-- When `Fintype.card ι ≤ r`, bounded-cardinality principal subtensors `J.card ≤ r` suffice to
characterize semipositivity. -/
theorem isSemipositiveTensor_iff_forall_card_le_not_exists_neg (hcard : Fintype.card ι ≤ r)
    {M : (Fin r → ι) → ℝ} :
    IsSemipositiveTensor M ↔
      ∀ J : Finset ι, J.Nonempty → J.card ≤ r →
        ¬ ∃ u : J → ℝ, (∀ k, 0 ≤ u k) ∧
          ∀ k, Complementarity.tensorMulVec (principalSubtensor M J) u k < 0 := by
  rw [isSemipositiveTensor_iff_forall_nonempty_not_exists_neg]
  exact ⟨fun h J hJ _ ↦ h J hJ, fun h J hJ ↦ h J hJ (J.card_le_univ.trans hcard)⟩

/-- If `M` is strictly semipositive and `q` is nonnegative, `0` is the only solution to
`TCP(M, q)`. -/
theorem IsStrictlySemipositiveTensor.eq_zero_of_isTCPSolution_of_nonneg {M : (Fin r → ι) → ℝ}
    (hM : IsStrictlySemipositiveTensor M) {q u : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hu : Complementarity.IsTCPSolution M q u) : u = 0 := by
  by_contra hne; rw [Complementarity.isTCPSolution_iff] at hu
  obtain ⟨l, hul, hMl⟩ := hM u hu.1 hne
  have hcomp := hu.2.2 l; simp only [Pi.add_apply] at hcomp
  linarith [mul_pos hul (add_pos_of_pos_of_nonneg hMl (hq l))]

/-- For `2 ≤ r`, `M` is strictly semipositive iff `TCP(M, q)` has a unique solution for every
nonnegative vector `q`. -/
theorem isStrictlySemipositiveTensor_iff_forall_nonneg_existsUnique_isTCPSolution (hr : 2 ≤ r)
    {M : (Fin r → ι) → ℝ} :
    IsStrictlySemipositiveTensor M ↔
      ∀ q : ι → ℝ, (∀ i, 0 ≤ q i) → ∃! u : ι → ℝ, Complementarity.IsTCPSolution M q u := by
  refine ⟨fun hM q hq ↦ ?_, fun hb ↦ ?_⟩
  · have hzero : Complementarity.IsTCPSolution M q 0 := by
      rw [Complementarity.isTCPSolution_iff, Complementarity.tensorMulVec_zero_right hr]
      exact ⟨fun _ ↦ le_rfl, fun i ↦ by simpa using hq i, fun _ ↦ by simp⟩
    exact ⟨0, hzero, fun u hu ↦ hM.eq_zero_of_isTCPSolution_of_nonneg hq hu⟩
  · by_contra hnot
    rw [isStrictlySemipositiveTensor_iff] at hnot; push Not at hnot
    obtain ⟨u, hu_nn, hu_ne, hu_nonpos⟩ := hnot
    classical
    let q : ι → ℝ := fun i ↦
      if 0 < u i then -Complementarity.tensorMulVec M u i
      else max 0 (-Complementarity.tensorMulVec M u i)
    have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ by
      simp only [q]; split_ifs with hi
      · linarith [hu_nonpos i hi]
      · exact le_max_left _ _
    have hsol0 : Complementarity.IsTCPSolution M q 0 := by
      rw [Complementarity.isTCPSolution_iff, Complementarity.tensorMulVec_zero_right hr]
      exact ⟨fun _ ↦ le_rfl, fun i ↦ by simpa using hq_nn i, fun _ ↦ by simp⟩
    have hsolu : Complementarity.IsTCPSolution M q u := by
      rw [Complementarity.isTCPSolution_iff]
      refine ⟨hu_nn, fun i ↦ ?_, fun i ↦ ?_⟩
      · simp only [Pi.add_apply, q]; split_ifs with hi
        · linarith
        · linarith [le_max_right 0 (-Complementarity.tensorMulVec M u i)]
      · simp only [Pi.add_apply, q]; split_ifs with hi
        · ring
        · rw [le_antisymm (le_of_not_gt hi) (hu_nn i), zero_mul]
    exact hu_ne ((hb q hq_nn).unique hsolu hsol0)

/-- On any subset `J : Finset ι`, a strictly semipositive tensor `M` admits no nonzero nonnegative
`u` making `tensorMulVec (principalSubtensor M J) u` entrywise nonpositive. -/
theorem IsStrictlySemipositiveTensor.not_exists_principalSubtensor_nonpos {M : (Fin r → ι) → ℝ}
    (hM : IsStrictlySemipositiveTensor M) (J : Finset ι) :
    ¬ ∃ u : J → ℝ, (∀ k, 0 ≤ u k) ∧ u ≠ 0 ∧
      ∀ k, Complementarity.tensorMulVec
        (_root_.Papers.arxiv_2209_00387.principalSubtensor M J) u k ≤ 0 := by
  rintro ⟨u, hu_nn, hu_ne, hu_le⟩
  obtain ⟨k, _, hMk⟩ := (hM.principalSubtensor J) u hu_nn hu_ne
  linarith [hu_le k]

/-- A real tensor `M` is strictly semipositive iff for every nonempty index subset `J : Finset ι`,
the system `u ≥ 0`, `u ≠ 0`, and `tensorMulVec (principalSubtensor M J) u ≤ 0` has no solution. -/
theorem isStrictlySemipositiveTensor_iff_forall_nonempty_not_exists_nonpos
    {M : (Fin r → ι) → ℝ} :
    IsStrictlySemipositiveTensor M ↔
      ∀ J : Finset ι, J.Nonempty →
        ¬ ∃ u : J → ℝ, (∀ k, 0 ≤ u k) ∧ u ≠ 0 ∧
          ∀ k, Complementarity.tensorMulVec (principalSubtensor M J) u k ≤ 0 := by
  refine ⟨fun hM J _ ↦ hM.not_exists_principalSubtensor_nonpos J, fun hc ↦ ?_⟩
  by_contra hnot
  rw [isStrictlySemipositiveTensor_iff] at hnot; push Not at hnot
  obtain ⟨u, hu_nn, hu_ne, hu_le⟩ := hnot
  classical
  let J : Finset ι := Finset.univ.filter fun i ↦ 0 < u i
  obtain ⟨i₀, hi₀⟩ := exists_coord_pos_of_nonneg_ne_zero hu_nn hu_ne
  have hJ_ne : J.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let uJ : J → ℝ := fun k ↦ u k
  have huJ_ne : uJ ≠ 0 := fun h0 ↦
    hi₀.ne' (congrFun h0 ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩)
  have hext : extendByZero J uJ = u := by
    funext i; rw [extendByZero_apply]; split_ifs with hi
    · rfl
    · have hnp : ¬ 0 < u i := fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
      exact (le_antisymm (le_of_not_gt hnp) (hu_nn i)).symm
  refine hc J hJ_ne ⟨uJ, fun k ↦ hu_nn k, huJ_ne, fun k ↦ ?_⟩
  rw [← tensorMulVec_extendByZero M J uJ k, hext]
  exact hu_le k (Finset.mem_filter.mp k.2).2

/-- Three-way equivalence for strictly semipositive tensors of order `2 ≤ r` across the defining
condition, unique solvability of `TCP(M, q)` for `q ≥ 0`, and nonexistence of nonzero nonnegative
nonpositive-image vectors on nonempty principal subtensors. -/
theorem isStrictlySemipositiveTensor_tfae (hr : 2 ≤ r) (M : (Fin r → ι) → ℝ) :
    [IsStrictlySemipositiveTensor M,
      ∀ q : ι → ℝ, (∀ i, 0 ≤ q i) → ∃! u : ι → ℝ, Complementarity.IsTCPSolution M q u,
      ∀ J : Finset ι, J.Nonempty →
        ¬ ∃ u : J → ℝ, (∀ k, 0 ≤ u k) ∧ u ≠ 0 ∧
          ∀ k, Complementarity.tensorMulVec (principalSubtensor M J) u k ≤ 0].TFAE := by
  tfae_have 1 ↔ 2 := isStrictlySemipositiveTensor_iff_forall_nonneg_existsUnique_isTCPSolution hr
  tfae_have 1 ↔ 3 := isStrictlySemipositiveTensor_iff_forall_nonempty_not_exists_nonpos
  tfae_finish

/-- When `Fintype.card ι ≤ r`, bounded-cardinality principal subtensors `J.card ≤ r` suffice to
characterize strict semipositivity. -/
theorem isStrictlySemipositiveTensor_iff_forall_card_le_not_exists_nonpos
    (hcard : Fintype.card ι ≤ r) {M : (Fin r → ι) → ℝ} :
    IsStrictlySemipositiveTensor M ↔
      ∀ J : Finset ι, J.Nonempty → J.card ≤ r →
        ¬ ∃ u : J → ℝ, (∀ k, 0 ≤ u k) ∧ u ≠ 0 ∧
          ∀ k, Complementarity.tensorMulVec (principalSubtensor M J) u k ≤ 0 := by
  rw [isStrictlySemipositiveTensor_iff_forall_nonempty_not_exists_nonpos]
  exact ⟨fun h J hJ _ ↦ h J hJ, fun h J hJ ↦ h J hJ (J.card_le_univ.trans hcard)⟩

/-! ### Section 9: Counterexamples to fixed-cardinality `|J| = r` principal subtensor conditions -/

/-- Cyclic `3 × 3` real matrix `[[1, -2, 0], [0, 1, -2], [-2, 0, 1]]` whose proper principal
submatrices are strictly semimonotone while the full matrix fails semimonotonicity at `![1, 1, 1]`.
-/
def cyclicCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -2, 0], ![0, 1, -2], ![-2, 0, 1]]

/-- Order-`2`, dimension-`3` real tensor (`r = 2, n = 3`) induced by `cyclicCounterexampleMatrix`.
-/
def cyclicCounterexampleTensor : (Fin 2 → Fin 3) → ℝ :=
  Complementarity.tensorOfMatrix cyclicCounterexampleMatrix

/-- `cyclicCounterexampleTensor` is not semipositive. -/
theorem not_isSemipositiveTensor_cyclicCounterexampleTensor :
    ¬ IsSemipositiveTensor cyclicCounterexampleTensor := by
  intro hM
  let e : Fin 3 → ℝ := fun _ ↦ 1
  have he_ne : e ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [e] at h0
  obtain ⟨l, _, hMl⟩ := hM e (fun _ ↦ zero_le_one) he_ne
  rw [cyclicCounterexampleTensor, Complementarity.tensorMulVec_tensorOfMatrix] at hMl
  fin_cases l <;>
    simp [cyclicCounterexampleMatrix, e, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hMl

/-- `cyclicCounterexampleTensor` is not strictly semipositive. -/
theorem not_isStrictlySemipositiveTensor_cyclicCounterexampleTensor :
    ¬ IsStrictlySemipositiveTensor cyclicCounterexampleTensor :=
  fun hM ↦ not_isSemipositiveTensor_cyclicCounterexampleTensor hM.isSemipositiveTensor

private lemma cyclicCounterexampleMatrix_mulVec_apply (v : Fin 3 → ℝ) :
    (cyclicCounterexampleMatrix *ᵥ v) 0 = v 0 - 2 * v 1 ∧
      (cyclicCounterexampleMatrix *ᵥ v) 1 = v 1 - 2 * v 2 ∧
      (cyclicCounterexampleMatrix *ᵥ v) 2 = -2 * v 0 + v 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cyclicCounterexampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [cyclicCounterexampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [cyclicCounterexampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Every proper principal subtensor (`J ≠ Finset.univ`) of `cyclicCounterexampleTensor` is
strictly semipositive. -/
theorem isStrictlySemipositiveTensor_principalSubtensor_cyclicCounterexampleTensor
    {J : Finset (Fin 3)} (hJ : J ≠ Finset.univ) :
    IsStrictlySemipositiveTensor (principalSubtensor cyclicCounterexampleTensor J) := by
  intro u hu_nn hu_ne
  by_contra hnot; push Not at hnot
  have hexists_notMem : ∃ i₀ : Fin 3, i₀ ∉ J := by
    by_contra hall; push Not at hall; exact hJ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨i₀, hi₀⟩ := hexists_notMem
  let v : Fin 3 → ℝ := extendByZero J u
  have hv_nn : ∀ i : Fin 3, 0 ≤ v i := extendByZero_nonneg hu_nn
  have hv_i0 : v i₀ = 0 := extendByZero_of_notMem J u hi₀
  have hv_le : ∀ i : Fin 3, 0 < v i → (cyclicCounterexampleMatrix *ᵥ v) i ≤ 0 := by
    intro i hvi
    have hiJ : i ∈ J := by
      by_contra hni; simp only [v, extendByZero_of_notMem J u hni] at hvi; exact lt_irrefl 0 hvi
    have hpos_u : 0 < u ⟨i, hiJ⟩ := by
      simpa only [v, extendByZero_of_mem J u hiJ] using hvi
    have hk := hnot ⟨i, hiJ⟩ hpos_u
    rwa [← tensorMulVec_extendByZero cyclicCounterexampleTensor J u ⟨i, hiJ⟩,
      cyclicCounterexampleTensor, Complementarity.tensorMulVec_tensorOfMatrix] at hk
  obtain ⟨hm0, hm1, hm2⟩ := cyclicCounterexampleMatrix_mulVec_apply v
  have hzero_of_le (i : Fin 3) (hbound : 0 < v i → False) : v i = 0 := by
    by_contra hne
    exact hbound (lt_of_le_of_ne (hv_nn i) (Ne.symm hne))
  have hv012 : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
    rcases i₀ with ⟨_ | _ | _ | n, hn⟩
    · have hv0 : v 0 = 0 := hv_i0
      have hv2 : v 2 = 0 := hzero_of_le 2 fun hp ↦ by linarith [hv_le 2 hp]
      have hv1 : v 1 = 0 := hzero_of_le 1 fun hp ↦ by linarith [hv_le 1 hp]
      exact ⟨hv0, hv1, hv2⟩
    · have hv1 : v 1 = 0 := hv_i0
      have hv0 : v 0 = 0 := hzero_of_le 0 fun hp ↦ by linarith [hv_le 0 hp]
      have hv2 : v 2 = 0 := hzero_of_le 2 fun hp ↦ by linarith [hv_le 2 hp]
      exact ⟨hv0, hv1, hv2⟩
    · have hv2 : v 2 = 0 := hv_i0
      have hv1 : v 1 = 0 := hzero_of_le 1 fun hp ↦ by linarith [hv_le 1 hp]
      have hv0 : v 0 = 0 := hzero_of_le 0 fun hp ↦ by linarith [hv_le 0 hp]
      exact ⟨hv0, hv1, hv2⟩
    · omega
  have hv_eq : v = 0 := funext fun i ↦ by
    fin_cases i; exacts [hv012.1, hv012.2.1, hv012.2.2]
  exact hu_ne (extendByZero_eq_zero_iff.mp hv_eq)

/-- On every `2`-element subset `J : Finset (Fin 3)`, the literal `|J| = 2` nonpositive system for
`cyclicCounterexampleTensor` has no nonzero nonnegative solution, refuting `(c) → (a)` under fixed
cardinality `|J| = r` for strict semipositivity (`r = 2, n = 3`). -/
theorem cyclicCounterexampleTensor_card_two_no_nonpos_sol {J : Finset (Fin 3)}
    (hJ : J.card = 2) :
    ¬ ∃ u : J → ℝ, (∀ k, 0 ≤ u k) ∧ u ≠ 0 ∧
      ∀ k, Complementarity.tensorMulVec (principalSubtensor cyclicCounterexampleTensor J) u k ≤
        0 := by
  have hproper : J ≠ Finset.univ := fun heq ↦ by rw [heq] at hJ; norm_num at hJ
  have hstrict := isStrictlySemipositiveTensor_principalSubtensor_cyclicCounterexampleTensor hproper
  rintro ⟨u, hu_nn, hu_ne, hu_le⟩
  obtain ⟨k, _, hMk⟩ := hstrict u hu_nn hu_ne
  linarith [hu_le k]

/-- On every `2`-element subset `J : Finset (Fin 3)`, the literal `|J| = 2` negative system for
`cyclicCounterexampleTensor` has no nonnegative solution, refuting `(c) → (a)` under fixed
cardinality `|J| = r` for semipositivity (`r = 2, n = 3`). -/
theorem cyclicCounterexampleTensor_card_two_no_neg_sol {J : Finset (Fin 3)} (hJ : J.card = 2) :
    ¬ ∃ u : J → ℝ, (∀ k, 0 ≤ u k) ∧
      ∀ k, Complementarity.tensorMulVec (principalSubtensor cyclicCounterexampleTensor J) u k <
        0 := by
  have hproper : J ≠ Finset.univ := fun heq ↦ by rw [heq] at hJ; norm_num at hJ
  have hsemi :=
    (isStrictlySemipositiveTensor_principalSubtensor_cyclicCounterexampleTensor
      hproper).isSemipositiveTensor
  have hne : J.Nonempty := Finset.card_pos.mp (by omega)
  rintro ⟨u, hu_nn, hu_neg⟩
  obtain ⟨i₀, hi₀⟩ := hne
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    subst h0; have hk := hu_neg ⟨i₀, hi₀⟩
    rw [Complementarity.tensorMulVec_zero_right (by decide : 2 ≤ 2)] at hk
    exact lt_irrefl 0 hk
  obtain ⟨k, _, hMk⟩ := hsemi u hu_nn hu_ne
  linarith [hu_neg k]

/-- Disproof of the literal fixed-cardinality `|J| = r` implication `(c) → (a)` of Theorem 2.2
(`main.tex`, lines 349–354) under all standing hypotheses
`2 ≤ r` and `2 ≤ n`, witnessed by `cyclicCounterexampleTensor` at `r = 2, n = 3`. -/
theorem not_theorem22_fixed_card :
    ¬ (∀ (r n : ℕ), 2 ≤ r → 2 ≤ n → ∀ M : (Fin r → Fin n) → ℝ,
      (∀ J : Finset (Fin n), J.card = r →
        ¬ ∃ u : J → ℝ, (∀ k, 0 ≤ u k) ∧
          ∀ k, Complementarity.tensorMulVec (principalSubtensor M J) u k < 0) →
      IsSemipositiveTensor M) :=
  fun h ↦ not_isSemipositiveTensor_cyclicCounterexampleTensor
    (h 2 3 (by decide) (by decide) cyclicCounterexampleTensor
      fun _ hJ ↦ cyclicCounterexampleTensor_card_two_no_neg_sol hJ)

/-- Disproof of the literal fixed-cardinality `|J| = r` implication `(c) → (a)` of Theorem 2.3
(`main.tex`, lines 356–361) under all standing hypotheses
`2 ≤ r` and `2 ≤ n`, witnessed by `cyclicCounterexampleTensor` at `r = 2, n = 3`. -/
theorem not_theorem23_fixed_card :
    ¬ (∀ (r n : ℕ), 2 ≤ r → 2 ≤ n → ∀ M : (Fin r → Fin n) → ℝ,
      (∀ J : Finset (Fin n), J.card = r →
        ¬ ∃ u : J → ℝ, (∀ k, 0 ≤ u k) ∧ u ≠ 0 ∧
          ∀ k, Complementarity.tensorMulVec (principalSubtensor M J) u k ≤ 0) →
      IsStrictlySemipositiveTensor M) :=
  fun h ↦ not_isStrictlySemipositiveTensor_cyclicCounterexampleTensor
    (h 2 3 (by decide) (by decide) cyclicCounterexampleTensor
      fun _ hJ ↦ cyclicCounterexampleTensor_card_two_no_nonpos_sol hJ)

end SemipositiveCharacterizations

end Papers.arxiv_2209_00387
