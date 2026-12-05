module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Hua Guo, "Computing the extremal
   nonnegative solutions of the M-tensor equation with a nonnegative right side vector",
   arXiv:2210.15171, https://arxiv.org/abs/2210.15171. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HMatrixSplitting
public import PaperLib.LinearAlgebra.NonnegativeTensor.MTensorEquation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Solution Sets and Tensor Splittings for `arXiv:2210.15171`

Shared definitions and core lemmas for Chun-Hua Guo (2022), *Computing the extremal nonnegative
solutions of the M-tensor equation with a nonnegative right side vector* (`arXiv:2210.15171v1`):

1. **Solution sets and extremal nonnegative solutions**: `Sg`, `Sl`, `IsMinNonnegSol`,
   `IsMaxNonnegSol`, together with uniqueness and least/greatest characterization lemmas.
2. **Level-1 and level-2 tensor splittings**: `diagMatrix`, `levelOneDiag` (`ℳ`), `levelOneOff`
   (`𝒩`), `IsLevelTwoSplitting` (`M = P - Q`), `splitTensor` (`ℒ`), `splitStep` (`φ`), and
   `splitIter` (`{x_k}`), along with implicit-explicit equivalence, monotonicity, diagonal
   domination, and subtensor reduction compatibility.
-/

public section

open Filter Hypermatrix
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2210_15171

/-! ### Section 1: Solution sets and extremal nonnegative solutions -/

section SolutionSets

variable {m : ℕ} {V : Type*} [Fintype V]

/-- Upper-solution set `𝒮_g = {x ∈ ℝ_+ | 𝒜 x^{m-1} ≥ b}`. -/
def Sg (A : Hypermatrix m V ℝ) (b : V → ℝ) : Set (V → ℝ) :=
  {x | x ∈ nonnegOrthant V ∧ ∀ i, b i ≤ contract A x i}

theorem Sg_def (A : Hypermatrix m V ℝ) (b : V → ℝ) :
    Sg A b = {x | x ∈ nonnegOrthant V ∧ ∀ i, b i ≤ contract A x i} := by rfl

@[simp, grind =]
theorem mem_Sg_iff (A : Hypermatrix m V ℝ) (b x : V → ℝ) :
    x ∈ Sg A b ↔ x ∈ nonnegOrthant V ∧ ∀ i, b i ≤ contract A x i := by rfl

/-- Lower-solution set `𝒮_l = {x ∈ ℝ_+ | 𝒜 x^{m-1} ≤ b}`. -/
def Sl (A : Hypermatrix m V ℝ) (b : V → ℝ) : Set (V → ℝ) :=
  {x | x ∈ nonnegOrthant V ∧ ∀ i, contract A x i ≤ b i}

theorem Sl_def (A : Hypermatrix m V ℝ) (b : V → ℝ) :
    Sl A b = {x | x ∈ nonnegOrthant V ∧ ∀ i, contract A x i ≤ b i} := by rfl

@[simp, grind =]
theorem mem_Sl_iff (A : Hypermatrix m V ℝ) (b x : V → ℝ) :
    x ∈ Sl A b ↔ x ∈ nonnegOrthant V ∧ ∀ i, contract A x i ≤ b i := by rfl

/-- Minimal nonnegative solution predicate for `𝒜 x^{m-1} = b`. -/
def IsMinNonnegSol (A : Hypermatrix m V ℝ) (b x : V → ℝ) : Prop :=
  x ∈ nonnegOrthant V ∧ contract A x = b ∧
    ∀ y ∈ nonnegOrthant V, contract A y = b → ∀ i, x i ≤ y i

theorem isMinNonnegSol_def (A : Hypermatrix m V ℝ) (b x : V → ℝ) :
    IsMinNonnegSol A b x ↔
      x ∈ nonnegOrthant V ∧ contract A x = b ∧
        ∀ y ∈ nonnegOrthant V, contract A y = b → ∀ i, x i ≤ y i := by rfl

@[simp, grind =]
theorem isMinNonnegSol_iff (A : Hypermatrix m V ℝ) (b x : V → ℝ) :
    IsMinNonnegSol A b x ↔
      x ∈ nonnegOrthant V ∧ contract A x = b ∧
        ∀ y ∈ nonnegOrthant V, contract A y = b → ∀ i, x i ≤ y i := by rfl

/-- Maximal nonnegative solution predicate for `𝒜 x^{m-1} = b`. -/
def IsMaxNonnegSol (A : Hypermatrix m V ℝ) (b x : V → ℝ) : Prop :=
  x ∈ nonnegOrthant V ∧ contract A x = b ∧
    ∀ y ∈ nonnegOrthant V, contract A y = b → ∀ i, y i ≤ x i

theorem isMaxNonnegSol_def (A : Hypermatrix m V ℝ) (b x : V → ℝ) :
    IsMaxNonnegSol A b x ↔
      x ∈ nonnegOrthant V ∧ contract A x = b ∧
        ∀ y ∈ nonnegOrthant V, contract A y = b → ∀ i, y i ≤ x i := by rfl

@[simp, grind =]
theorem isMaxNonnegSol_iff (A : Hypermatrix m V ℝ) (b x : V → ℝ) :
    IsMaxNonnegSol A b x ↔
      x ∈ nonnegOrthant V ∧ contract A x = b ∧
        ∀ y ∈ nonnegOrthant V, contract A y = b → ∀ i, y i ≤ x i := by rfl

theorem IsMinNonnegSol.unique {A : Hypermatrix m V ℝ} {b x y : V → ℝ}
    (hx : IsMinNonnegSol A b x) (hy : IsMinNonnegSol A b y) : x = y := by
  ext i
  exact le_antisymm (hx.2.2 y hy.1 hy.2.1 i) (hy.2.2 x hx.1 hx.2.1 i)

theorem IsMaxNonnegSol.unique {A : Hypermatrix m V ℝ} {b x y : V → ℝ}
    (hx : IsMaxNonnegSol A b x) (hy : IsMaxNonnegSol A b y) : x = y := by
  ext i
  exact le_antisymm (hy.2.2 x hx.1 hx.2.1 i) (hx.2.2 y hy.1 hy.2.1 i)

theorem isMinNonnegSol_of_least_Sg {A : Hypermatrix m V ℝ} {b x : V → ℝ}
    (hx_mem : x ∈ Sg A b) (hx_sol : contract A x = b)
    (hx_least : ∀ y ∈ Sg A b, ∀ i, x i ≤ y i) : IsMinNonnegSol A b x :=
  ⟨hx_mem.1, hx_sol, fun y hy_nn hy_eq ↦
    hx_least y ⟨hy_nn, fun i ↦ (congrFun hy_eq i).ge⟩⟩

theorem isMaxNonnegSol_of_greatest_Sl {A : Hypermatrix m V ℝ} {b x : V → ℝ}
    (hx_mem : x ∈ Sl A b) (hx_sol : contract A x = b)
    (hx_great : ∀ y ∈ Sl A b, ∀ i, y i ≤ x i) : IsMaxNonnegSol A b x :=
  ⟨hx_mem.1, hx_sol, fun y hy_nn hy_eq ↦
    hx_great y ⟨hy_nn, fun i ↦ (congrFun hy_eq i).le⟩⟩

end SolutionSets

/-! ### Section 2: Level-1 and level-2 splittings and fixed-point iteration -/

section Splittings

private lemma prod_le_prod_defs {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma mulVec_mono_of_nonneg {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.IsEntrywiseNonneg) {x y : V → ℝ} (hxy : ∀ i, x i ≤ y i) (i : V) :
    (M *ᵥ x) i ≤ (M *ᵥ y) i :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (hM i j)

private lemma majorizationMatrix_diag_eq {m : ℕ} {V : Type*} (A : Hypermatrix m V ℝ) (i : V) :
    A.majorizationMatrix i i = A fun _ ↦ i := by
  rw [majorizationMatrix_apply]
  congr 1
  ext l
  rw [majorizationIdx_apply]
  split_ifs <;> rfl

/-- Monotonicity of `Hypermatrix.contract` for nonnegative hypermatrices over `ℝ`. -/
theorem contract_mono_vec {r : ℕ} {V : Type*} [Fintype V] {A : Hypermatrix r V ℝ}
    (hA : A.IsNonneg) {x y : V → ℝ} (hx : x ∈ nonnegOrthant V) (hxy : ∀ i, x i ≤ y i)
    (i : V) : contract A x i ≤ contract A y i := by
  cases r with
  | zero => simp
  | succ k =>
    refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (hA _)
    exact prod_le_prod_defs (fun j _ ↦ hx (t j)) (fun j _ ↦ hxy (t j))

/-- Diagonal matrix `diag(𝒜)` with diagonal entries `𝒜_{i...i}`. -/
def diagMatrix {m : ℕ} {V : Type*} [DecidableEq V] (A : Hypermatrix m V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ A fun _ ↦ i

theorem diagMatrix_def {m : ℕ} {V : Type*} [DecidableEq V] (A : Hypermatrix m V ℝ) :
    diagMatrix A = Matrix.diagonal fun i ↦ A fun _ ↦ i := by rfl

@[simp, grind =]
theorem diagMatrix_apply {m : ℕ} {V : Type*} [DecidableEq V] (A : Hypermatrix m V ℝ)
    (i j : V) : diagMatrix A i j = if i = j then A (fun _ ↦ i) else 0 := by
  rw [diagMatrix_def, Matrix.diagonal_apply]

/-- Any diagonal matrix with strictly positive diagonal entries is a nonsingular `M`-matrix. -/
theorem isNonsingularMMatrix_diagonal {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : ∀ i, 0 < d i) : (Matrix.diagonal d).IsNonsingularMMatrix := by
  rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg]
  have hZ : (Matrix.diagonal d).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    simp [hij]
  have hunit : IsUnit (Matrix.diagonal d) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd i).ne'
  have hinv_eq : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(hd i).ne']
    · simp [hij]
  have hinv : (Matrix.diagonal d)⁻¹.IsEntrywiseNonneg := by
    rw [hinv_eq]
    intro i j
    by_cases hij : i = j
    · subst hij; simp [inv_nonneg.mpr (hd i).le]
    · simp [hij]
  exact ⟨hZ, hunit, hinv⟩

/-- Explicit action of the inverse of a positive diagonal matrix on a vector. -/
theorem diagonal_inv_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : ∀ i, d i ≠ 0) (v : V → ℝ) (i : V) :
    ((Matrix.diagonal d)⁻¹ *ᵥ v) i = v i / d i := by
  have hinv_eq : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun j ↦ (d j)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [hd a]
    · simp [hab]
  rw [hinv_eq, Matrix.mulVec_diagonal, div_eq_inv_mul]

section Defs

variable {m : ℕ} {V : Type*}

/-- Level-1 majorization tensor `ℳ = ofMajorizationMatrix m (majorizationMatrix 𝒜)`. -/
noncomputable def levelOneDiag (m : ℕ) (A : Hypermatrix m V ℝ) : Hypermatrix m V ℝ :=
  ofMajorizationMatrix m A.majorizationMatrix

theorem levelOneDiag_def (m : ℕ) (A : Hypermatrix m V ℝ) :
    levelOneDiag m A = ofMajorizationMatrix m A.majorizationMatrix := by rfl

@[simp, grind =]
theorem levelOneDiag_apply (m : ℕ) (A : Hypermatrix m V ℝ) (idx : Fin m → V) :
    levelOneDiag m A idx = ofMajorizationMatrix m A.majorizationMatrix idx := by rfl

/-- Level-1 remainder tensor `𝒩 = ℳ - 𝒜` collecting off-majorization entries negated. -/
noncomputable def levelOneOff (m : ℕ) (A : Hypermatrix m V ℝ) : Hypermatrix m V ℝ :=
  levelOneDiag m A - A

theorem levelOneOff_def (m : ℕ) (A : Hypermatrix m V ℝ) :
    levelOneOff m A = levelOneDiag m A - A := by rfl

@[simp, grind =]
theorem levelOneOff_apply (m : ℕ) (A : Hypermatrix m V ℝ) (idx : Fin m → V) :
    levelOneOff m A idx = levelOneDiag m A idx - A idx := by rfl

theorem levelOneDiag_sub_levelOneOff (A : Hypermatrix m V ℝ) :
    levelOneDiag m A - levelOneOff m A = A := by
  ext idx; simp [levelOneOff_apply]

theorem majorizationMatrix_levelOneDiag (hm : 2 ≤ m) (A : Hypermatrix m V ℝ) :
    (levelOneDiag m A).majorizationMatrix = A.majorizationMatrix := by
  rw [levelOneDiag_def, majorizationMatrix_ofMajorizationMatrix hm]

theorem contract_levelOneDiag [Fintype V] (hm : 2 ≤ m) (A : Hypermatrix m V ℝ) (x : V → ℝ) :
    contract (levelOneDiag m A) x = A.majorizationMatrix *ᵥ powVec (m - 1) x := by
  ext i
  rw [levelOneDiag_def, contract_eq_of_isMajorizationSupported hm
      (isMajorizationSupported_ofMajorizationMatrix m A.majorizationMatrix),
    majorizationMatrix_ofMajorizationMatrix hm]
  rfl

theorem levelOneOff_nonneg (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) :
    (levelOneOff m A).IsNonneg := by
  intro idx
  rw [levelOneOff_apply, levelOneDiag_apply, ofMajorizationMatrix_apply]
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  simp only [h0, ↓reduceDIte, h1]
  split_ifs with htail
  · have hidx_eq : idx = majorizationIdx m (idx ⟨0, h0⟩) (idx ⟨1, h1⟩) := by
      ext k
      rw [majorizationIdx_apply]
      split_ifs with hk0
      · exact congrArg idx (Fin.ext hk0)
      · exact htail k ⟨1, h1⟩ hk0 Nat.one_ne_zero
    have hmaj : A.majorizationMatrix (idx ⟨0, h0⟩) (idx ⟨1, h1⟩) = A idx := by
      rw [majorizationMatrix_apply, ← hidx_eq]
    rw [hmaj, sub_self]
  · push Not at htail
    obtain ⟨j, k, _, _, hjk⟩ := htail
    rw [zero_sub, neg_nonneg]
    exact hA.offDiag_nonpos hjk

/-- Level-2 matrix splitting `M(𝒜) = P - Q` with `P` a nonsingular `M`-matrix and `Q ≥ 0`. -/
def IsLevelTwoSplitting [Fintype V] [DecidableEq V] (A : Hypermatrix m V ℝ)
    (P Q : Matrix V V ℝ) : Prop :=
  A.majorizationMatrix.IsMSplitting P Q

theorem isLevelTwoSplitting_def [Fintype V] [DecidableEq V] (A : Hypermatrix m V ℝ)
    (P Q : Matrix V V ℝ) :
    IsLevelTwoSplitting A P Q ↔
      A.majorizationMatrix = P - Q ∧ P.IsNonsingularMMatrix ∧ Q.IsEntrywiseNonneg := by rfl

@[simp, grind =]
theorem isLevelTwoSplitting_iff [Fintype V] [DecidableEq V] (A : Hypermatrix m V ℝ)
    (P Q : Matrix V V ℝ) :
    IsLevelTwoSplitting A P Q ↔
      A.majorizationMatrix = P - Q ∧ P.IsNonsingularMMatrix ∧ Q.IsEntrywiseNonneg := by rfl

/-- Combined nonnegative splitting tensor `ℒ = ofMajorizationMatrix m Q + 𝒩`. -/
noncomputable def splitTensor (m : ℕ) (A : Hypermatrix m V ℝ) (Q : Matrix V V ℝ) :
    Hypermatrix m V ℝ :=
  ofMajorizationMatrix m Q + levelOneOff m A

theorem splitTensor_def (m : ℕ) (A : Hypermatrix m V ℝ) (Q : Matrix V V ℝ) :
    splitTensor m A Q = ofMajorizationMatrix m Q + levelOneOff m A := by rfl

@[simp, grind =]
theorem splitTensor_apply (m : ℕ) (A : Hypermatrix m V ℝ) (Q : Matrix V V ℝ)
    (idx : Fin m → V) :
    splitTensor m A Q idx = ofMajorizationMatrix m Q idx + levelOneOff m A idx := by rfl

theorem splitTensor_nonneg (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {Q : Matrix V V ℝ} (hQ : Q.IsEntrywiseNonneg) : (splitTensor m A Q).IsNonneg := by
  rw [splitTensor_def]
  exact ((isNonneg_ofMajorizationMatrix_iff hm Q).mpr hQ).add (levelOneOff_nonneg hm hA)

theorem contract_splitTensor [Fintype V] (hm : 2 ≤ m) (A : Hypermatrix m V ℝ)
    (Q : Matrix V V ℝ) (x : V → ℝ) :
    contract (splitTensor m A Q) x = Q *ᵥ powVec (m - 1) x + contract (levelOneOff m A) x := by
  rw [splitTensor_def, contract_add]
  congr 1
  ext i
  rw [contract_eq_of_isMajorizationSupported hm
      (isMajorizationSupported_ofMajorizationMatrix m Q),
    majorizationMatrix_ofMajorizationMatrix hm]
  rfl

theorem contract_add_splitTensor [Fintype V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    {P Q : Matrix V V ℝ} (hPQ : A.majorizationMatrix = P - Q) (x : V → ℝ) :
    contract A x + contract (splitTensor m A Q) x = P *ᵥ powVec (m - 1) x := by
  rw [contract_splitTensor hm]
  have h1 : contract A x + contract (levelOneOff m A) x =
      A.majorizationMatrix *ᵥ powVec (m - 1) x := by
    rw [← contract_add, levelOneOff_def, add_sub_cancel, contract_levelOneDiag hm]
  calc contract A x + (Q *ᵥ powVec (m - 1) x + contract (levelOneOff m A) x)
      = Q *ᵥ powVec (m - 1) x + (contract A x + contract (levelOneOff m A) x) := by abel
    _ = Q *ᵥ powVec (m - 1) x + (P - Q) *ᵥ powVec (m - 1) x := by rw [h1, hPQ]
    _ = P *ᵥ powVec (m - 1) x := by rw [Matrix.sub_mulVec, add_sub_cancel]

/-- Explicit splitting iteration map `φ(x) = (P⁻¹ (ℒ x^{m-1} + b))^{[1/(m-1)]}`. -/
noncomputable def splitStep [Fintype V] [DecidableEq V] (m : ℕ) (A : Hypermatrix m V ℝ)
    (P Q : Matrix V V ℝ) (b x : V → ℝ) : V → ℝ :=
  fun i ↦ ((P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i) ^ (((m - 1 : ℕ) : ℝ)⁻¹)

theorem splitStep_def [Fintype V] [DecidableEq V] (m : ℕ) (A : Hypermatrix m V ℝ)
    (P Q : Matrix V V ℝ) (b x : V → ℝ) :
    splitStep m A P Q b x =
      fun i ↦ ((P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i) ^ (((m - 1 : ℕ) : ℝ)⁻¹) := by
  rfl

@[simp, grind =]
theorem splitStep_apply [Fintype V] [DecidableEq V] (m : ℕ) (A : Hypermatrix m V ℝ)
    (P Q : Matrix V V ℝ) (b x : V → ℝ) (i : V) :
    splitStep m A P Q b x i =
      ((P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i) ^ (((m - 1 : ℕ) : ℝ)⁻¹) := by rfl

/-- Splitting sequence `x_k` starting from `x₀`. -/
noncomputable def splitIter [Fintype V] [DecidableEq V] (m : ℕ) (A : Hypermatrix m V ℝ)
    (P Q : Matrix V V ℝ) (b x₀ : V → ℝ) (k : ℕ) : V → ℝ :=
  (splitStep m A P Q b)^[k] x₀

theorem splitIter_def [Fintype V] [DecidableEq V] (m : ℕ) (A : Hypermatrix m V ℝ)
    (P Q : Matrix V V ℝ) (b x₀ : V → ℝ) (k : ℕ) :
    splitIter m A P Q b x₀ k = (splitStep m A P Q b)^[k] x₀ := by rfl

@[simp]
theorem splitIter_zero [Fintype V] [DecidableEq V] (m : ℕ) (A : Hypermatrix m V ℝ)
    (P Q : Matrix V V ℝ) (b x₀ : V → ℝ) :
    splitIter m A P Q b x₀ 0 = x₀ := by
  rw [splitIter_def, Function.iterate_zero_apply]

@[simp]
theorem splitIter_succ [Fintype V] [DecidableEq V] (m : ℕ) (A : Hypermatrix m V ℝ)
    (P Q : Matrix V V ℝ) (b x₀ : V → ℝ) (k : ℕ) :
    splitIter m A P Q b x₀ (k + 1) =
      splitStep m A P Q b (splitIter m A P Q b x₀ k) := by
  rw [splitIter_def, splitIter_def, Function.iterate_succ_apply']

end Defs

section SplittingLemmas

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

theorem splitStep_nonneg {A : Hypermatrix m V ℝ}
    {P Q : Matrix V V ℝ} {b x : V → ℝ}
    (harg : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i) :
    splitStep m A P Q b x ∈ nonnegOrthant V := fun i ↦ by
  rw [splitStep_apply]
  exact Real.rpow_nonneg (harg i) _

theorem splitStep_nonneg_of_nonneg (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsZTensor) {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    {b : V → ℝ} (hb : b ∈ nonnegOrthant V) {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    splitStep m A P Q b x ∈ nonnegOrthant V := by
  refine splitStep_nonneg fun i ↦ ?_
  refine hPQ.isNonsingularMMatrix.isEntrywiseNonneg_inv.mulVec_nonneg (fun j ↦ ?_) i
  exact add_nonneg (contract_nonneg (splitTensor_nonneg hm hA hPQ.isEntrywiseNonneg) hx j) (hb j)

theorem powVec_splitStep (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    {P Q : Matrix V V ℝ} {b x : V → ℝ}
    (harg : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i) :
    powVec (m - 1) (splitStep m A P Q b x) =
      P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b) := by
  ext i
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  rw [powVec_apply, splitStep_apply, ← Real.rpow_natCast, ← Real.rpow_mul (harg i),
    inv_mul_cancel₀ hm1_pos.ne', Real.rpow_one]

theorem mulVec_powVec_splitStep (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    {P Q : Matrix V V ℝ} (hP : P.IsNonsingularMMatrix) {b x : V → ℝ}
    (harg : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i) :
    P *ᵥ powVec (m - 1) (splitStep m A P Q b x) =
      contract (splitTensor m A Q) x + b := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  rw [powVec_splitStep hm harg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hdet,
    Matrix.one_mulVec]

theorem le_of_mulVec_powVec_le (hm : 2 ≤ m) {P : Matrix V V ℝ}
    (hP : P.IsNonsingularMMatrix) {x y : V → ℝ}
    (_hx : x ∈ nonnegOrthant V) (hy : y ∈ nonnegOrthant V)
    (hxy : ∀ i, (P *ᵥ powVec (m - 1) x) i ≤ (P *ᵥ powVec (m - 1) y) i) :
    ∀ i, x i ≤ y i := by
  have hpow : ∀ i, x i ^ (m - 1) ≤ y i ^ (m - 1) :=
    hP.vec_le_of_mulVec_le hxy
  intro i
  by_contra hgt
  push Not at hgt
  exact absurd (pow_lt_pow_left₀ hgt (hy i) (by omega)) (not_lt.mpr (hpow i))

theorem eq_of_mulVec_powVec_eq (hm : 2 ≤ m) {P : Matrix V V ℝ}
    (hP : P.IsNonsingularMMatrix) {x y : V → ℝ}
    (hx : x ∈ nonnegOrthant V) (hy : y ∈ nonnegOrthant V)
    (hxy : P *ᵥ powVec (m - 1) x = P *ᵥ powVec (m - 1) y) : x = y := by
  ext i
  exact le_antisymm
    (le_of_mulVec_powVec_le hm hP hx hy (fun j ↦ (congrFun hxy j).le) i)
    (le_of_mulVec_powVec_le hm hP hy hx (fun j ↦ (congrFun hxy j).symm.le) i)

theorem eq_splitStep_of_mulVec_powVec (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    {P Q : Matrix V V ℝ} (hP : P.IsNonsingularMMatrix) {b x y : V → ℝ}
    (hy : y ∈ nonnegOrthant V)
    (hPy : P *ᵥ powVec (m - 1) y = contract (splitTensor m A Q) x + b) :
    y = splitStep m A P Q b x := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hinv : powVec (m - 1) y = P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b) := by
    rw [← hPy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
  have harg : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i := fun i ↦ by
    rw [← hinv, powVec_apply]
    exact pow_nonneg (hy i) _
  exact eq_of_mulVec_powVec_eq hm hP hy (splitStep_nonneg harg)
    (hPy.trans (mulVec_powVec_splitStep hm hP harg).symm)

theorem splitStep_mono_vec (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q) {b x y : V → ℝ}
    (hx : x ∈ nonnegOrthant V) (hxy : ∀ i, x i ≤ y i)
    (harg_x : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i) :
    ∀ i, splitStep m A P Q b x i ≤ splitStep m A P Q b y i := by
  have hL : (splitTensor m A Q).IsNonneg := splitTensor_nonneg hm hA hPQ.isEntrywiseNonneg
  have hcon : ∀ i, contract (splitTensor m A Q) x i ≤ contract (splitTensor m A Q) y i :=
    contract_mono_vec hL hx hxy
  have harg_y : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) y + b)) i := fun i ↦
    (harg_x i).trans (mulVec_mono_of_nonneg hPQ.isNonsingularMMatrix.isEntrywiseNonneg_inv
      (fun j ↦ add_le_add (hcon j) le_rfl) i)
  refine le_of_mulVec_powVec_le hm hPQ.isNonsingularMMatrix
    (splitStep_nonneg harg_x) (splitStep_nonneg harg_y) fun i ↦ ?_
  rw [mulVec_powVec_splitStep hm hPQ.isNonsingularMMatrix harg_x,
    mulVec_powVec_splitStep hm hPQ.isNonsingularMMatrix harg_y]
  exact add_le_add (hcon i) le_rfl

/-- Fixed-point equivalence for `splitStep` when the root argument is nonnegative. -/
theorem splitStep_fixedPt_iff (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    {P Q : Matrix V V ℝ} (hP : P.IsNonsingularMMatrix)
    (hPQ : A.majorizationMatrix = P - Q) {b x : V → ℝ} (hx : x ∈ nonnegOrthant V)
    (harg : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i) :
    splitStep m A P Q b x = x ↔ contract A x = b := by
  constructor
  · intro hfix
    have hmul : P *ᵥ powVec (m - 1) x = contract (splitTensor m A Q) x + b := by
      simpa [hfix] using mulVec_powVec_splitStep hm hP harg
    rw [← contract_add_splitTensor hm hPQ x] at hmul
    exact (add_right_inj (contract (splitTensor m A Q) x)).mp
      (by simpa [add_comm] using hmul)
  · intro hcon
    refine (eq_splitStep_of_mulVec_powVec hm hP hx ?_).symm
    rw [← contract_add_splitTensor hm hPQ x, hcon, add_comm]

/-- Fixed-point equivalence for `splitStep` when `b ≥ 0` and `x ≥ 0`. -/
theorem splitStep_fixedPt_iff_of_nonneg (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsZTensor) {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    {b x : V → ℝ} (hb : b ∈ nonnegOrthant V) (hx : x ∈ nonnegOrthant V) :
    splitStep m A P Q b x = x ↔ contract A x = b :=
  splitStep_fixedPt_iff hm hPQ.isNonsingularMMatrix hPQ.eq_sub hx fun i ↦
    hPQ.isNonsingularMMatrix.isEntrywiseNonneg_inv.mulVec_nonneg (fun j ↦
      add_nonneg (contract_nonneg (splitTensor_nonneg hm hA hPQ.isEntrywiseNonneg) hx j)
        (hb j)) i

end SplittingLemmas

end Splittings

/-! ### Section 3: Diagonal dominance and subtensor splitting compatibility -/

section DiagonalAndSubtensor

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Diagonal level-2 splitting `M(𝒜) = diag(d) - (diag(d) - M(𝒜))` for any `d > 0` dominating
the diagonal of `𝒜`. -/
theorem isLevelTwoSplitting_diagonal (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {d : V → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_ge : ∀ i, A (fun _ ↦ i) ≤ d i) :
    IsLevelTwoSplitting A (Matrix.diagonal d) (Matrix.diagonal d - A.majorizationMatrix) := by
  refine ⟨by simp, isNonsingularMMatrix_diagonal hd_pos, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [Matrix.sub_apply, Matrix.diagonal_apply_eq, majorizationMatrix_diag_eq]
    exact sub_nonneg.mpr (hd_ge i)
  · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, zero_sub, neg_nonneg]
    exact (hA.majorizationMatrix_isZMatrix hm).offDiag_nonpos hij

/-- For any level-2 splitting `M(𝒜) = P - Q`, replacing `P` by its diagonal part `diag(P)`
yields a valid level-2 splitting with larger `Q`-matrix (`Q ≤ Q_P`), preserving the positivity/zero
pattern of `P⁻¹ b` vs `b`. -/
theorem isLevelTwoSplitting_diagPart (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q) :
    let D := Matrix.diagonal fun i ↦ P i i
    let Qp := D - A.majorizationMatrix
    IsLevelTwoSplitting A D Qp ∧ (∀ i j, Q i j ≤ Qp i j) ∧
      ∀ (b : V → ℝ) (i : V),
        (0 < (D⁻¹ *ᵥ b) i ↔ 0 < b i) ∧ ((D⁻¹ *ᵥ b) i = 0 ↔ b i = 0) := by
  intro D Qp
  have hPdiag : ∀ i, 0 < P i i := hPQ.isNonsingularMMatrix.isPMatrix.diag_pos
  have hM_eq : A.majorizationMatrix = P - Q := hPQ.eq_sub
  have hge_diag : ∀ i, A (fun _ ↦ i) ≤ P i i := fun i ↦ by
    have hii : A.majorizationMatrix i i = P i i - Q i i := by
      simpa [Matrix.sub_apply] using congr_fun₂ hM_eq i i
    rw [majorizationMatrix_diag_eq] at hii
    linarith [hPQ.isEntrywiseNonneg i i]
  refine ⟨isLevelTwoSplitting_diagonal hm hA hPdiag hge_diag, fun i j ↦ ?_, fun b i ↦ ?_⟩
  · have hij_eq : A.majorizationMatrix i j = P i j - Q i j := by
      simpa [Matrix.sub_apply] using congr_fun₂ hM_eq i j
    rw [show Qp i j = D i j - A.majorizationMatrix i j from rfl, hij_eq]
    by_cases hij : i = j
    · subst hij
      simp [D]
    · simp only [D, Matrix.diagonal_apply_ne _ hij, zero_sub]
      linarith [hPQ.isNonsingularMMatrix.isZMatrix.offDiag_nonpos hij]
  · rw [diagonal_inv_mulVec (fun j ↦ (hPdiag j).ne')]
    exact ⟨div_pos_iff_of_pos_right (hPdiag i), div_eq_zero_iff.trans
      (or_iff_left (hPdiag i).ne')⟩

omit [Fintype V] in
/-- When `splitTensor` is built from `D - M(𝒜)` where `D = diagMatrix 𝒜`, `splitTensor` equals
the Jacobi remainder tensor `diagonalTensor m (diag 𝒜) - 𝒜`. -/
theorem splitTensor_diag_eq_sub (hm : 2 ≤ m) (A : Hypermatrix m V ℝ) :
    splitTensor m A (diagMatrix A - A.majorizationMatrix) =
      diagonalTensor m (fun i ↦ A fun _ ↦ i) - A := by
  classical
  rw [splitTensor_def, levelOneOff_def, levelOneDiag_def]
  ext idx
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  simp only [Pi.add_apply, Pi.sub_apply, diagonalTensor_apply_of_pos h0]
  have hmaj_pos (M : Matrix V V ℝ)
      (ht : ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k) :
      ofMajorizationMatrix m M idx = M (idx ⟨0, h0⟩) (idx ⟨1, h1⟩) := by
    rw [ofMajorizationMatrix_apply]; split_ifs; rfl
  have hmaj_neg (M : Matrix V V ℝ)
      (ht : ¬ ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k) :
      ofMajorizationMatrix m M idx = 0 := by
    rw [ofMajorizationMatrix_apply]; split_ifs; rfl
  by_cases htail : ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k
  · rw [hmaj_pos _ htail, hmaj_pos _ htail, Matrix.sub_apply, diagMatrix_apply]
    by_cases heq : ∀ j : Fin m, idx j = idx ⟨0, h0⟩
    · have h01 : idx ⟨0, h0⟩ = idx ⟨1, h1⟩ := (heq ⟨1, h1⟩).symm
      split_ifs
      ring
    · have h01 : idx ⟨0, h0⟩ ≠ idx ⟨1, h1⟩ := fun h ↦ heq fun j ↦ by
        by_cases hj0 : (j : ℕ) = 0
        · exact congrArg idx (Fin.ext hj0)
        · exact (htail j ⟨1, h1⟩ hj0 Nat.one_ne_zero).trans h.symm
      split_ifs with ha
      · exact absurd ha h01
      · ring
  · have hnot : ¬ ∀ j : Fin m, idx j = idx ⟨0, h0⟩ := fun heq ↦
      htail fun j k _ _ ↦ (heq j).trans (heq k).symm
    rw [hmaj_neg _ htail, hmaj_neg _ htail]
    split_ifs
    ring

omit [Fintype V] [DecidableEq V] in
theorem majorizationMatrix_subtensor (A : Hypermatrix m V ℝ) (S : Set V) :
    (A.subtensor S).majorizationMatrix =
      A.majorizationMatrix.submatrix Subtype.val Subtype.val := by
  ext i j
  rw [Matrix.submatrix_apply, majorizationMatrix_apply, majorizationMatrix_apply, subtensor_apply]
  congr 1
  ext l
  simp only [Function.comp_apply, majorizationIdx_apply]
  split_ifs <;> rfl

omit [Fintype V] [DecidableEq V] in
theorem levelOneOff_subtensor (hm : 2 ≤ m) (A : Hypermatrix m V ℝ) (S : Set V) :
    (levelOneOff m A).subtensor S = levelOneOff m (A.subtensor S) := by
  ext idx
  simp only [subtensor_apply, levelOneOff_apply, levelOneDiag_apply, ofMajorizationMatrix_apply]
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  simp only [h0, ↓reduceDIte, h1, majorizationMatrix_subtensor]
  split_ifs with h1t h2t h3t
  · rfl
  · exfalso; exact h2t fun j k hj hk ↦ Subtype.ext (h1t j k hj hk)
  · exfalso; exact h1t fun j k hj hk ↦ congrArg Subtype.val (h3t j k hj hk)
  · rfl

omit [Fintype V] [DecidableEq V] in
theorem splitTensor_subtensor (hm : 2 ≤ m) (A : Hypermatrix m V ℝ) (Q : Matrix V V ℝ)
    (S : Set V) :
    (splitTensor m A Q).subtensor S =
      splitTensor m (A.subtensor S) (Q.submatrix Subtype.val Subtype.val) := by
  ext idx
  rw [subtensor_apply, splitTensor_apply, splitTensor_apply, ← subtensor_apply (levelOneOff m A),
    levelOneOff_subtensor hm]
  congr 1
  simp only [ofMajorizationMatrix_apply]
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  simp only [h0, ↓reduceDIte, h1]
  split_ifs with h1t h2t h3t
  · simp [Matrix.submatrix_apply]
  · exfalso; exact h2t fun j k hj hk ↦ Subtype.ext (h1t j k hj hk)
  · exfalso; exact h1t fun j k hj hk ↦ congrArg Subtype.val (h3t j k hj hk)
  · rfl

theorem IsLevelTwoSplitting.subtensor {A : Hypermatrix m V ℝ}
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q) (S : Set V) [Fintype S]
    [DecidableEq S] :
    IsLevelTwoSplitting (A.subtensor S) (P.submatrix Subtype.val Subtype.val)
      (Q.submatrix Subtype.val Subtype.val) := by
  refine ⟨?_, ?_, fun i j ↦ hPQ.isEntrywiseNonneg i.1 j.1⟩
  · rw [majorizationMatrix_subtensor, hPQ.eq_sub]
    rfl
  · simpa [Matrix.submatrixClass_def] using hPQ.isNonsingularMMatrix.submatrixClass S

omit [DecidableEq V] in
theorem contract_subtensor_eq_of_zero_compl (hm : 2 ≤ m) (A : Hypermatrix m V ℝ)
    (S : Set V) [Fintype S] {x : V → ℝ} (hx_zero : ∀ i ∉ S, x i = 0) (i : S) :
    contract A x i.1 = contract (A.subtensor S) (x ∘ Subtype.val) i := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [contract_apply_succ, contract_apply_succ]
  let f : (Fin (k + 1) → S) → (Fin (k + 1) → V) := fun t l ↦ (t l).1
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ funext fun l ↦ Subtype.ext (congrFun h l)
  let U : Finset (Fin (k + 1) → V) := Finset.univ.map ⟨f, hf_inj⟩
  have hmap :
      (∑ t : Fin (k + 1) → S,
          (A.subtensor S) (Fin.cons i t) * ∏ l : Fin (k + 1), (x ∘ Subtype.val) (t l)) =
        ∑ t ∈ U, A (Fin.cons i.1 t) * ∏ l : Fin (k + 1), x (t l) := by
    dsimp only [U]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcons : Subtype.val ∘ Fin.cons i t = Fin.cons i.1 (f t) := by
      ext l; cases l using Fin.cases <;> rfl
    simp [subtensor_apply, hcons, f]
  rw [hmap, ← Finset.sum_add_sum_compl U]
  have hcompl : ∑ t ∈ Uᶜ, A (Fin.cons i.1 t) * ∏ l : Fin (k + 1), x (t l) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hnot : ¬ ∀ l : Fin (k + 1), t l ∈ S := fun hall ↦
      Finset.mem_compl.mp ht (Finset.mem_map.mpr ⟨fun l ↦ ⟨t l, hall l⟩, Finset.mem_univ _, rfl⟩)
    push Not at hnot
    obtain ⟨l, hl⟩ := hnot
    have hprod0 : ∏ s : Fin (k + 1), x (t s) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (hx_zero (t l) hl)
    rw [hprod0, mul_zero]
  rw [hcompl, add_zero]

/-- Subtensor reduction compatibility of `splitStep` when iterates vanish outside `S`. -/
theorem splitStep_subtensor_eq (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    {P Q : Matrix V V ℝ} (hP : P.IsNonsingularMMatrix) (S : Set V) [Fintype S] [DecidableEq S]
    {b x : V → ℝ} (hx_zero : ∀ i ∉ S, x i = 0)
    (hnext_zero : ∀ i ∉ S, splitStep m A P Q b x i = 0)
    (harg : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i) (j : S) :
    splitStep m A P Q b x j.1 =
      splitStep m (A.subtensor S) (P.submatrix Subtype.val Subtype.val)
        (Q.submatrix Subtype.val Subtype.val) (b ∘ Subtype.val) (x ∘ Subtype.val) j := by
  classical
  let PS : Matrix S S ℝ := P.submatrix Subtype.val Subtype.val
  let QS : Matrix S S ℝ := Q.submatrix Subtype.val Subtype.val
  have hPS : PS.IsNonsingularMMatrix := by
    simpa [PS, Matrix.submatrixClass_def] using hP.submatrixClass S
  let y : S → ℝ := (splitStep m A P Q b x) ∘ Subtype.val
  have hy_nn : y ∈ nonnegOrthant S := fun k ↦ splitStep_nonneg harg k.1
  have hPy : PS *ᵥ powVec (m - 1) y =
      contract (splitTensor m (A.subtensor S) QS) (x ∘ Subtype.val) + (b ∘ Subtype.val) := by
    ext k
    have hfull := congrFun (mulVec_powVec_splitStep hm hP harg) k.1
    have hL : (PS *ᵥ powVec (m - 1) y) k =
        (P *ᵥ powVec (m - 1) (splitStep m A P Q b x)) k.1 := by
      simp only [Matrix.mulVec, dotProduct, PS, Matrix.submatrix_apply, powVec_apply, y,
        Function.comp_apply]
      have hS_eq : (∑ i : S, P k.1 i.1 * splitStep m A P Q b x i.1 ^ (m - 1)) =
          ∑ r ∈ Finset.univ.filter (· ∈ S), P k.1 r * splitStep m A P Q b x r ^ (m - 1) :=
        Finset.sum_bij (fun i _ ↦ i.1)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun r hr ↦ ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hS_eq]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
      have hrS : r ∉ S := fun h ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [hnext_zero r hrS, zero_pow (by omega), mul_zero]
    have hR : contract (splitTensor m A Q) x k.1 =
        contract (splitTensor m (A.subtensor S) QS) (x ∘ Subtype.val) k := by
      rw [← splitTensor_subtensor hm]
      exact contract_subtensor_eq_of_zero_compl hm (splitTensor m A Q) S hx_zero k
    change (PS *ᵥ powVec (m - 1) y) k =
      contract (splitTensor m (A.subtensor S) QS) (x ∘ Subtype.val) k + b k.1
    rw [hL, hfull, Pi.add_apply, hR]
  exact congrFun (eq_splitStep_of_mulVec_powVec hm hPS hy_nn hPy) j

end DiagonalAndSubtensor

end Papers.arxiv_2210_15171
