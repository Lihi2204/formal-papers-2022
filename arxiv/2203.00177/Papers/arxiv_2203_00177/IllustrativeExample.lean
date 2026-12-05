module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd Nesbitt, "Leveraging the Cayley
   Hamilton Theorem for Efficiently Solving the Jordan Canonical Form Problem",
   arXiv:2203.00177, https://arxiv.org/abs/2203.00177. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00177.MeasureGenericity
public import Papers.arxiv_2203_00177.BlockReduction

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition

/-!
# Section 8 Illustrative `10 × 10` Example and Joint Non-Vacuity Witness

This module formalizes the complete Section 8 worked example of Lloyd Nesbitt,
*Leveraging the Cayley Hamilton Theorem for Efficiently Solving the Jordan Canonical Form
Problem* (`arXiv:2203.00177`, lines 254–356), under standard Lean axioms, and simultaneously
establishes joint non-vacuity of every standing and local hypothesis of the paper on a concrete
non-diagonalizable `10 × 10` complex matrix:

1. **Concrete `10 × 10` matrix `illustrativeMatrix` (`A`)**: nonsingular over `ℂ` with
   characteristic polynomial `(X - C 2) ^ 4 * (X - C 3) ^ 6` and no standard basis vector `e_i`
   lying in any generalized eigenspace (verifying Starting Assumptions 1–3 of Section 4).
2. **Step A maximal Jordan chains from `w = (1, 1, …, 1)`**:
   * `g₀ = (A - 2I)^4 *ᵥ w = complementaryCharFactor A ![3, 2] ![6, 4] 0 *ᵥ w` generates a
     maximal Jordan chain `[g₃, g₂, g₁, g₀]` of length `4` (`r = 3`) for eigenvalue `3`.
   * `h₀ = (A - 3I)^4 *ᵥ w` generates a maximal Jordan chain `[h₂, h₁, h₀]` of length `3`
     (`r = 2`) for eigenvalue `2`.
3. **Steps B.1–B.4 partial transition matrices and complete Jordan normal form**:
   * Completions `h₃ ∈ ker (A - 2I)` and Jordan chain `[z₁, z₀]` for eigenvalue `3`
     (`(A - 3I) *ᵥ z₀ = z₁`, `(A - 3I) *ᵥ z₁ = 0`).
   * Terminal `10 × 10` invertible transition matrix `illustrativeP` (`IsUnit illustrativeP`)
     satisfying `P⁻¹ * A * P = J` where
     `J = Matrix.jordanNormalMatrix ![4, 3, 1, 2] ![3, 2, 2, 3] _`
     (`J₄(3) ⊕ J₃(2) ⊕ J₁(2) ⊕ J₂(3)`).

## Main declarations

* `illustrativeMatrixInt`, `illustrativeMatrix`, `illustrativeMatrix_def`,
  `illustrativeMatrix_apply`, `allOnesVec`, `allOnesVec_def`, `allOnesVec_apply`.
* `chainThreeVecInt`, `chainThreeVec`, `chainTwoVecInt`, `chainTwoVec`,
  `extraEigTwoVecInt`, `extraEigTwoVec`, `extraChainThreeVecInt`, `extraChainThreeVec`.
* `illustrativePInt`, `illustrativeP`, `illustrativeP_def`, `illustrativeP_apply`,
  `illustrativeP_isUnit`, `illustrativeJordanForm`, `illustrativeJordanForm_def`.
* `illustrative_chainThree_stepA`, `illustrative_chainTwo_stepA`, `illustrativeMatrix_mul_P`,
  `illustrativeP_inv_mul_A_mul_P`, `illustrativeMatrix_isSimilar_jordanForm`,
  `illustrativeMatrix_charpoly`, `illustrativeMatrix_isUnit`,
  `illustrative_no_std_basis_genEigenvector`, `illustrative_stepA_maximalChains`,
  `illustrativeExample_complete`.

## Source correspondence

Corresponds to `jordPap.tex`, Section 8 (lines 254–356):
* Matrix `A` (lines 258–270), characteristic polynomial `(x - 2)^4 (x - 3)^6` (line 276),
  starting vector `w = (1, …, 1)` (line 279).
* Maximal Jordan chains `[g₃, g₂, g₁, g₀]` for `λ = 3` (line 282) and `[h₂, h₁, h₀]` for `λ = 2`
  (line 285).
* Intermediate matrices `P₁, J₁` (lines 291–307), `P₂, J₂` (lines 318–333), and final similarity
  `P⁻¹ A P = J` (lines 339–351).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2203_00177

/-- The `10 × 10` integer matrix `A` from Section 8 of `arXiv:2203.00177`. -/
abbrev illustrativeMatrixInt : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of ![
    ![1679, 5708, -545, 1814, 948, -1644, 6250, -672, 5777, -4718],
    ![-384, -1320, 99, -450, -217, 376, -1337, 131, -1274, 1030],
    ![224, 1301, 692, 1211, -136, -227, -2023, 550, -1153, 710],
    ![-152, -530, 16, -211, -103, 145, -451, 28, -501, 355],
    ![-105, -197, 238, 136, -170, 94, -1170, 206, -971, 635],
    ![-101, -73, 365, 292, -267, 85, -1652, 304, -1386, 821],
    ![-55, -20, 245, 225, -127, 49, -1060, 210, -802, 547],
    ![35, 122, -2, 52, 27, -34, 98, -2, 113, -73],
    ![10, -74, -141, -158, 81, -4, 563, -115, 446, -258],
    ![-5, -76, -75, -100, 36, 8, 273, -60, 205, -113]]

/-- The `10 × 10` complex matrix `A` from Section 8 of `arXiv:2203.00177`. -/
noncomputable def illustrativeMatrix : Matrix (Fin 10) (Fin 10) ℂ :=
  illustrativeMatrixInt.map (Int.castRingHom ℂ)

/-- Definitional expansion of `illustrativeMatrix`. -/
theorem illustrativeMatrix_def :
    illustrativeMatrix = illustrativeMatrixInt.map (Int.castRingHom ℂ) := rfl

/-- Entrywise evaluation of `illustrativeMatrix`. -/
@[simp, grind =]
theorem illustrativeMatrix_apply (i j : Fin 10) :
    illustrativeMatrix i j = (illustrativeMatrixInt i j : ℂ) := rfl

private abbrev allOnesVecInt : Fin 10 → ℤ := fun _ ↦ 1

/-- The starting vector `w = (1, 1, …, 1) ∈ ℂ^10` used in Section 8. -/
def allOnesVec : Fin 10 → ℂ := fun _ ↦ 1

/-- Definitional expansion of `allOnesVec`. -/
theorem allOnesVec_def : allOnesVec = fun _ : Fin 10 ↦ (1 : ℂ) := rfl

/-- Entrywise evaluation of `allOnesVec`. -/
@[simp, grind =]
theorem allOnesVec_apply (i : Fin 10) : allOnesVec i = 1 := rfl

/-- Integer vectors `[g₀, g₁, g₂, g₃]` of the maximal Jordan chain for eigenvalue `3`. -/
abbrev chainThreeVecInt : Fin 4 → Fin 10 → ℤ :=
  ![![1105, 201, -21333, -352, -7642, -13142, -7130, 48, 5055, 2747],
    ![-4290, 1550, -20797, 650, -6102, -10428, -6235, -243, 4240, 2379],
    ![-5335, 1485, -9240, 660, -2255, -3960, -2475, -220, 1705, 990],
    ![-1485, 385, -1595, 165, -330, -605, -385, -55, 275, 165]]

/-- Complex vectors `[g₀, g₁, g₂, g₃]` of the maximal Jordan chain for eigenvalue `3`. -/
noncomputable def chainThreeVec (s : Fin 4) : Fin 10 → ℂ :=
  fun i ↦ (chainThreeVecInt s i : ℂ)

/-- Integer vectors `[h₀, h₁, h₂]` of the maximal Jordan chain for eigenvalue `2`. -/
abbrev chainTwoVecInt : Fin 3 → Fin 10 → ℤ :=
  ![![82166, -17036, -44040, -5197, -20069, -29503, -19167, 1221, 10566, 5322],
    ![-80820, 17189, 29159, 5590, 15736, 22366, 14547, -1305, -7695, -3753],
    ![24650, -5287, -7395, -1751, -4369, -6103, -3978, 408, 2057, 986]]

/-- Complex vectors `[h₀, h₁, h₂]` of the maximal Jordan chain for eigenvalue `2`. -/
noncomputable def chainTwoVec (s : Fin 3) : Fin 10 → ℂ :=
  fun i ↦ (chainTwoVecInt s i : ℂ)

/-- Integer eigenvector `h₃ ∈ ker (A - 2I)` linearly independent from `h₂`, completing `G_A(2)`. -/
abbrev extraEigTwoVecInt : Fin 10 → ℤ :=
  ![5191, -1168, 464, -448, -352, -337, -230, 92, 53, 0]

/-- Complex eigenvector `h₃ ∈ ker (A - 2I)` linearly independent from `h₂`. -/
noncomputable def extraEigTwoVec : Fin 10 → ℂ :=
  fun i ↦ (extraEigTwoVecInt i : ℂ)

/-- Integer Jordan chain `[z₀, z₁]` of length `2` for eigenvalue `3`, completing `G_A(3)`. -/
abbrev extraChainThreeVecInt : Fin 2 → Fin 10 → ℤ :=
  ![![-67, 20, -35, 16, 10, 25, 0, -7, -4, 0],
    ![-57, 12, 0, 3, 3, 0, 3, 0, 0, 0]]

/-- Complex Jordan chain `[z₀, z₁]` of length `2` for eigenvalue `3`. -/
noncomputable def extraChainThreeVec (s : Fin 2) : Fin 10 → ℂ :=
  fun i ↦ (extraChainThreeVecInt s i : ℂ)

/-- Integer column vectors `[g₃, g₂, g₁, g₀, h₂, h₁, h₀, h₃, z₁, z₀]` of the final transition
matrix `P`. -/
abbrev illustrativePColsInt : Fin 10 → Fin 10 → ℤ :=
  ![chainThreeVecInt 3, chainThreeVecInt 2, chainThreeVecInt 1, chainThreeVecInt 0,
    chainTwoVecInt 2, chainTwoVecInt 1, chainTwoVecInt 0, extraEigTwoVecInt,
    extraChainThreeVecInt 1, extraChainThreeVecInt 0]

/-- Final `10 × 10` integer transition matrix `P` with columns
`[g₃, g₂, g₁, g₀, h₂, h₁, h₀, h₃, z₁, z₀]`. -/
abbrev illustrativePInt : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j ↦ illustrativePColsInt j i

/-- Final `10 × 10` complex transition matrix `P` with columns
`[g₃, g₂, g₁, g₀, h₂, h₁, h₀, h₃, z₁, z₀]`. -/
noncomputable def illustrativeP : Matrix (Fin 10) (Fin 10) ℂ :=
  illustrativePInt.map (Int.castRingHom ℂ)

/-- Definitional expansion of `illustrativeP`. -/
theorem illustrativeP_def :
    illustrativeP = illustrativePInt.map (Int.castRingHom ℂ) := rfl

/-- Entrywise evaluation of `illustrativeP`. -/
@[simp, grind =]
theorem illustrativeP_apply (i j : Fin 10) :
    illustrativeP i j = (illustrativePInt i j : ℂ) := rfl

private abbrev illustrativeAdjInt : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of ![
    ![14147773756050, 34681569681825, -11163578743350, 8794841627550, 37732999590825,
      -1237380687675, 83553581419275, -9367631224875, 172285542832425, -94752070589550],
    ![-7199305819200, -18273669027075, 4266829957500, -6931659212775, -19037819483100,
      1617516447525, -37722655760625, 4480171455375, -81166742600625, 42629510211750],
    ![2773439472375, 7253610927750, -853365991500, 4053488459625, 7680293923500,
      -853365991500, 11947123881000, -1066707489375, 29227785208875, -13227172868250],
    ![-640024493625, -1706731983000, 0, -1280048987250, -1920073480875,
      213341497875, -2133414978750, 0, -6400244936250, 2133414978750],
    ![-12686801675625, -48131921475000, -4049426081250, -23377138290000, -9327598087500,
      12686801675625, -15816809559375, -4049426081250, -23171743361250, 10586239104375],
    ![-5278172006250, -20422465531875, -1948863510000, -9866121519375, -3329308496250,
      5278172006250, -5399975975625, -1948863510000, -8039061978750, 4019530989375],
    ![-1380444986250, -5521779945000, -690222493125, -2760889972500, -690222493125,
      1380444986250, -690222493125, -690222493125, -1380444986250, 690222493125],
    ![-285609307500, -1547050415625, -142804653750, 238007756250, -142804653750,
      285609307500, 666421717500, -142804653750, 928230249375, 142804653750],
    ![48807793791625, 202461081483375, -26383231903875, 13962015805375, -110321259012250,
      -20480783796000, 209951738519875, -63291311036250, 188427951845375, -443133995697250],
    ![14436108022875, 56748838434750, -11733782383125, -2417870309250, -23183109435750,
      -10027050400125, 72891678440625, -23467564766250, 58313342752500, -131560590356250]]

private abbrev illustrativeJInt : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of ![
    ![3, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 3, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 3, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 3, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 2, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 2, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 3, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 3]]

/-- Target `10 × 10` Jordan normal form `J = J₄(3) ⊕ J₃(2) ⊕ J₁(2) ⊕ J₂(3)` from Section 8. -/
def illustrativeJordanForm : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.jordanNormalMatrix ![4, 3, 1, 2] ![3, 2, 2, 3] (by decide)

/-- Definitional expansion of `illustrativeJordanForm`. -/
theorem illustrativeJordanForm_def :
    illustrativeJordanForm = Matrix.jordanNormalMatrix ![4, 3, 1, 2] ![3, 2, 2, 3] (by decide) :=
  rfl

private theorem int_mulVec_cast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    (M.map (Int.castRingHom ℂ)) *ᵥ (fun i ↦ (v i : ℂ)) =
      fun i ↦ ((M *ᵥ v) i : ℂ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private theorem int_sub_algebraMap_cast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) :
    (M.map (Int.castRingHom ℂ)) - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (c : ℂ) =
      (M - algebraMap ℤ (Matrix (Fin n) (Fin n) ℤ) c).map (Int.castRingHom ℂ) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, Int.coe_castRingHom,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem int_sub_algebraMap_pow_mulVec_cast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (c : ℤ) (s : ℕ) (v : Fin n → ℤ) :
    (((M.map (Int.castRingHom ℂ)) - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (c : ℂ)) ^ s) *ᵥ
        (fun i ↦ (v i : ℂ)) =
      fun i ↦ ((((M - algebraMap ℤ (Matrix (Fin n) (Fin n) ℤ) c) ^ s) *ᵥ v) i : ℂ) := by
  induction s with
  | zero => ext i; simp
  | succ s ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, int_sub_algebraMap_cast, int_mulVec_cast,
      Matrix.mulVec_mulVec, ← pow_succ']

private theorem int_vec_ne_zero_cast {n : ℕ} {v : Fin n → ℤ} (hv : v ≠ 0) :
    (fun i : Fin n ↦ (v i : ℂ)) ≠ 0 := by
  intro h0
  apply hv
  ext i
  exact Int.cast_eq_zero.mp (congrFun h0 i)

/-- **Step A verification for eigenvalue `3`**: starting from `w = (1, …, 1)`, the complementary
Cayley–Hamilton factor `complementaryCharFactor A ![3, 2] ![6, 4] 0 = (A - 2I)^4` produces
`g₀ = chainThreeVec 0`, and iterating `(A - 3I)` yields the length-`4` Jordan chain
`[g₀, g₁, g₂, g₃]` (`(A - 3I)^3 *ᵥ g₀ = g₃ ≠ 0`, `(A - 3I)^4 *ᵥ g₀ = 0`). -/
theorem illustrative_chainThree_stepA :
    complementaryCharFactor illustrativeMatrix ![3, 2] ![6, 4] 0 *ᵥ allOnesVec =
        chainThreeVec 0 ∧
      (∀ s : Fin 4,
        ((illustrativeMatrix - algebraMap ℂ (Matrix (Fin 10) (Fin 10) ℂ) 3) ^ (s : ℕ)) *ᵥ
            chainThreeVec 0 = chainThreeVec s) ∧
      IsJordanChain illustrativeMatrix 3 (chainThreeVec 0) 3 := by
  have hB : complementaryCharFactor illustrativeMatrix ![3, 2] ![6, 4] 0 =
      (illustrativeMatrix - algebraMap ℂ (Matrix (Fin 10) (Fin 10) ℂ) 2) ^ 4 := by
    rw [complementaryCharFactor_eq_list_prod,
      show (List.finRange 2).erase (0 : Fin 2) = [1] by decide]
    simp
  have hg₀_int :
      (((illustrativeMatrixInt - algebraMap ℤ (Matrix (Fin 10) (Fin 10) ℤ) 2) ^ 4) *ᵥ
        allOnesVecInt) = chainThreeVecInt 0 := by decide
  have hg₀ : complementaryCharFactor illustrativeMatrix ![3, 2] ![6, 4] 0 *ᵥ allOnesVec =
      chainThreeVec 0 := by
    rw [hB, illustrativeMatrix_def, show (2 : ℂ) = ((2 : ℤ) : ℂ) by norm_num,
      show allOnesVec = fun i ↦ (allOnesVecInt i : ℂ) by ext i; simp [allOnesVecInt],
      int_sub_algebraMap_pow_mulVec_cast, hg₀_int]
    rfl
  have hsteps_int : ∀ s : Fin 4,
      (((illustrativeMatrixInt - algebraMap ℤ (Matrix (Fin 10) (Fin 10) ℤ) 3) ^ (s : ℕ)) *ᵥ
        chainThreeVecInt 0) = chainThreeVecInt s := by decide
  have hzero_int :
      (((illustrativeMatrixInt - algebraMap ℤ (Matrix (Fin 10) (Fin 10) ℤ) 3) ^ 4) *ᵥ
        chainThreeVecInt 0) = 0 := by decide
  have hne_int : ∀ k ≤ 3,
      (((illustrativeMatrixInt - algebraMap ℤ (Matrix (Fin 10) (Fin 10) ℤ) 3) ^ k) *ᵥ
        chainThreeVecInt 0) ≠ 0 := by decide
  refine ⟨hg₀, fun s ↦ ?_, ⟨fun k hk ↦ ?_, ?_⟩⟩
  · rw [illustrativeMatrix_def, show (3 : ℂ) = ((3 : ℤ) : ℂ) by norm_num]
    change (((illustrativeMatrixInt.map (Int.castRingHom ℂ)) -
        algebraMap ℂ (Matrix (Fin 10) (Fin 10) ℂ) ((3 : ℤ) : ℂ)) ^ (s : ℕ)) *ᵥ
      (fun i ↦ (chainThreeVecInt 0 i : ℂ)) = _
    rw [int_sub_algebraMap_pow_mulVec_cast, hsteps_int s]
    rfl
  · rw [illustrativeMatrix_def, show (3 : ℂ) = ((3 : ℤ) : ℂ) by norm_num]
    change (((illustrativeMatrixInt.map (Int.castRingHom ℂ)) -
        algebraMap ℂ (Matrix (Fin 10) (Fin 10) ℂ) ((3 : ℤ) : ℂ)) ^ k) *ᵥ
      (fun i ↦ (chainThreeVecInt 0 i : ℂ)) ≠ 0
    rw [int_sub_algebraMap_pow_mulVec_cast]
    exact int_vec_ne_zero_cast (hne_int k hk)
  · rw [illustrativeMatrix_def, show (3 : ℂ) = ((3 : ℤ) : ℂ) by norm_num]
    change (((illustrativeMatrixInt.map (Int.castRingHom ℂ)) -
        algebraMap ℂ (Matrix (Fin 10) (Fin 10) ℂ) ((3 : ℤ) : ℂ)) ^ 4) *ᵥ
      (fun i ↦ (chainThreeVecInt 0 i : ℂ)) = 0
    rw [int_sub_algebraMap_pow_mulVec_cast, hzero_int]
    ext i; simp

/-- **Step A verification for eigenvalue `2`**: starting from `w = (1, …, 1)`, `(A - 3I)^4 *ᵥ w`
produces `h₀ = chainTwoVec 0`, and iterating `(A - 2I)` yields the length-`3` Jordan chain
`[h₀, h₁, h₂]` (`(A - 2I)^2 *ᵥ h₀ = h₂ ≠ 0`, `(A - 2I)^3 *ᵥ h₀ = 0`). -/
theorem illustrative_chainTwo_stepA :
    ((illustrativeMatrix - algebraMap ℂ (Matrix (Fin 10) (Fin 10) ℂ) 3) ^ 4) *ᵥ allOnesVec =
        chainTwoVec 0 ∧
      (∀ s : Fin 3,
        ((illustrativeMatrix - algebraMap ℂ (Matrix (Fin 10) (Fin 10) ℂ) 2) ^ (s : ℕ)) *ᵥ
            chainTwoVec 0 = chainTwoVec s) ∧
      IsJordanChain illustrativeMatrix 2 (chainTwoVec 0) 2 := by
  have hh₀_int :
      (((illustrativeMatrixInt - algebraMap ℤ (Matrix (Fin 10) (Fin 10) ℤ) 3) ^ 4) *ᵥ
        allOnesVecInt) = chainTwoVecInt 0 := by decide
  have hh₀ :
      ((illustrativeMatrix - algebraMap ℂ (Matrix (Fin 10) (Fin 10) ℂ) 3) ^ 4) *ᵥ allOnesVec =
        chainTwoVec 0 := by
    rw [illustrativeMatrix_def, show (3 : ℂ) = ((3 : ℤ) : ℂ) by norm_num,
      show allOnesVec = fun i ↦ (allOnesVecInt i : ℂ) by ext i; simp [allOnesVecInt],
      int_sub_algebraMap_pow_mulVec_cast, hh₀_int]
    rfl
  have hsteps_int : ∀ s : Fin 3,
      (((illustrativeMatrixInt - algebraMap ℤ (Matrix (Fin 10) (Fin 10) ℤ) 2) ^ (s : ℕ)) *ᵥ
        chainTwoVecInt 0) = chainTwoVecInt s := by decide
  have hzero_int :
      (((illustrativeMatrixInt - algebraMap ℤ (Matrix (Fin 10) (Fin 10) ℤ) 2) ^ 3) *ᵥ
        chainTwoVecInt 0) = 0 := by decide
  have hne_int : ∀ k ≤ 2,
      (((illustrativeMatrixInt - algebraMap ℤ (Matrix (Fin 10) (Fin 10) ℤ) 2) ^ k) *ᵥ
        chainTwoVecInt 0) ≠ 0 := by decide
  refine ⟨hh₀, fun s ↦ ?_, ⟨fun k hk ↦ ?_, ?_⟩⟩
  · rw [illustrativeMatrix_def, show (2 : ℂ) = ((2 : ℤ) : ℂ) by norm_num]
    change (((illustrativeMatrixInt.map (Int.castRingHom ℂ)) -
        algebraMap ℂ (Matrix (Fin 10) (Fin 10) ℂ) ((2 : ℤ) : ℂ)) ^ (s : ℕ)) *ᵥ
      (fun i ↦ (chainTwoVecInt 0 i : ℂ)) = _
    rw [int_sub_algebraMap_pow_mulVec_cast, hsteps_int s]
    rfl
  · rw [illustrativeMatrix_def, show (2 : ℂ) = ((2 : ℤ) : ℂ) by norm_num]
    change (((illustrativeMatrixInt.map (Int.castRingHom ℂ)) -
        algebraMap ℂ (Matrix (Fin 10) (Fin 10) ℂ) ((2 : ℤ) : ℂ)) ^ k) *ᵥ
      (fun i ↦ (chainTwoVecInt 0 i : ℂ)) ≠ 0
    rw [int_sub_algebraMap_pow_mulVec_cast]
    exact int_vec_ne_zero_cast (hne_int k hk)
  · rw [illustrativeMatrix_def, show (2 : ℂ) = ((2 : ℤ) : ℂ) by norm_num]
    change (((illustrativeMatrixInt.map (Int.castRingHom ℂ)) -
        algebraMap ℂ (Matrix (Fin 10) (Fin 10) ℂ) ((2 : ℤ) : ℂ)) ^ 3) *ᵥ
      (fun i ↦ (chainTwoVecInt 0 i : ℂ)) = 0
    rw [int_sub_algebraMap_pow_mulVec_cast, hzero_int]
    ext i; simp

/-- **Invertibility of the `10 × 10` transition matrix `P` (`IsUnit illustrativeP`)** proved via the
exact integer adjugate identity `P * adjP = (-11733782383125) • 1`. -/
theorem illustrativeP_isUnit : IsUnit illustrativeP := by
  have hmul_r_int : illustrativePInt * illustrativeAdjInt =
      (-11733782383125 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by decide
  have hmul_l_int : illustrativeAdjInt * illustrativePInt =
      (-11733782383125 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by decide
  let d : ℂ := ((-11733782383125 : ℤ) : ℂ)
  have hd : d ≠ 0 := by dsimp [d]; norm_num
  let Pinv : Matrix (Fin 10) (Fin 10) ℂ := d⁻¹ • (illustrativeAdjInt.map (Int.castRingHom ℂ))
  have hmap_mul (X Y : Matrix (Fin 10) (Fin 10) ℤ) :
      (X.map (Int.castRingHom ℂ)) * (Y.map (Int.castRingHom ℂ)) =
        (X * Y).map (Int.castRingHom ℂ) := by
    ext i j; simp [Matrix.mul_apply]
  have hr : illustrativeP * Pinv = 1 := by
    rw [illustrativeP_def, Matrix.mul_smul, hmap_mul, hmul_r_int]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs <;> simp [d]
  have hl : Pinv * illustrativeP = 1 := by
    rw [illustrativeP_def, Matrix.smul_mul, hmap_mul, hmul_l_int]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs <;> simp [d]
  exact ⟨⟨illustrativeP, Pinv, hr, hl⟩, rfl⟩

private theorem illustrativeJordanForm_eq_map_int :
    illustrativeJordanForm = illustrativeJInt.map (Int.castRingHom ℂ) := by
  have hJ_int :
      Matrix.jordanNormalMatrix ![4, 3, 1, 2] (![3, 2, 2, 3] : Fin 4 → ℤ)
        (by decide : ∑ i : Fin 4, (![4, 3, 1, 2] : Fin 4 → ℕ) i = 10) = illustrativeJInt := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.jordanNormalMatrix_apply, Matrix.upperJordanBlock_apply] <;>
      decide
  have hmu_cast (k : Fin 4) :
      (![3, 2, 2, 3] : Fin 4 → ℂ) k = ((![3, 2, 2, 3] : Fin 4 → ℤ) k : ℂ) := by
    fin_cases k <;> norm_num
  rw [← hJ_int, illustrativeJordanForm_def]
  ext i j
  simp only [Matrix.jordanNormalMatrix_apply, Matrix.upperJordanBlock_apply, Matrix.map_apply,
    Int.coe_castRingHom]
  split_ifs <;> simp [hmu_cast]

/-- **Intertwining identity `A * P = P * J`** for the `10 × 10` Section 8 matrix `A`, transition
matrix `P`, and Jordan normal form `J = J₄(3) ⊕ J₃(2) ⊕ J₁(2) ⊕ J₂(3)`. -/
theorem illustrativeMatrix_mul_P :
    illustrativeMatrix * illustrativeP = illustrativeP * illustrativeJordanForm := by
  have hint : illustrativeMatrixInt * illustrativePInt = illustrativePInt * illustrativeJInt := by
    decide
  rw [illustrativeMatrix_def, illustrativeP_def, illustrativeJordanForm_eq_map_int]
  ext i j
  have hij := congrFun (congrFun hint i) j
  simpa [Matrix.mul_apply] using congrArg (Int.castRingHom ℂ) hij

/-- **Similarity reduction `P⁻¹ * A * P = J`** for the Section 8 matrix `A`. -/
theorem illustrativeP_inv_mul_A_mul_P :
    (illustrativeP_isUnit.unit)⁻¹.val * illustrativeMatrix * (illustrativeP_isUnit.unit).val =
      illustrativeJordanForm := by
  have hmul : (illustrativeP_isUnit.unit)⁻¹.val *
      (illustrativeMatrix * (illustrativeP_isUnit.unit).val) =
      (illustrativeP_isUnit.unit)⁻¹.val *
        ((illustrativeP_isUnit.unit).val * illustrativeJordanForm) :=
    congrArg ((illustrativeP_isUnit.unit)⁻¹.val * ·) illustrativeMatrix_mul_P
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc ((illustrativeP_isUnit.unit)⁻¹.val),
    Units.inv_mul, Matrix.one_mul] at hmul

/-- `illustrativeMatrix` is similar over `ℂ` to `illustrativeJordanForm`. -/
theorem illustrativeMatrix_isSimilar_jordanForm :
    Matrix.IsSimilar illustrativeMatrix illustrativeJordanForm :=
  ⟨(illustrativeP_isUnit.unit)⁻¹, illustrativeP_inv_mul_A_mul_P⟩

/-- **Characteristic polynomial of `illustrativeMatrix`**:
`illustrativeMatrix.charpoly = (X - C 2) ^ 4 * (X - C 3) ^ 6`. -/
theorem illustrativeMatrix_charpoly :
    illustrativeMatrix.charpoly =
      (Polynomial.X - Polynomial.C 2) ^ 4 * (Polynomial.X - Polynomial.C 3) ^ 6 := by
  rw [illustrativeMatrix_isSimilar_jordanForm.charpoly_eq, illustrativeJordanForm_def]
  have htri : (Matrix.jordanNormalMatrix ![4, 3, 1, 2] (![3, 2, 2, 3] : Fin 4 → ℂ) (by decide :
      ∑ i : Fin 4, (![4, 3, 1, 2] : Fin 4 → ℕ) i = 10)).IsUpperTriangular :=
    Matrix.isUpperTriangular_jordanNormalMatrix ![4, 3, 1, 2] (![3, 2, 2, 3] : Fin 4 → ℂ) _
  rw [Matrix.charpoly_of_isUpperTriangular _ htri]
  have hd (k : Fin 10) :
      Matrix.jordanNormalMatrix ![4, 3, 1, 2] (![3, 2, 2, 3] : Fin 4 → ℂ)
        (by decide : ∑ i : Fin 4, (![4, 3, 1, 2] : Fin 4 → ℕ) i = 10) k k =
        (illustrativeJInt k k : ℂ) := by
    change illustrativeJordanForm k k = (illustrativeJInt k k : ℂ)
    rw [illustrativeJordanForm_eq_map_int]; rfl
  simp_rw [hd]
  simp only [Fin.prod_univ_succ, Fin.isValue, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton]
  norm_num
  ring

/-- **Nonsingularity of `illustrativeMatrix` (`IsUnit illustrativeMatrix`)**:
`illustrativeMatrix.det = 11664 ≠ 0`. -/
theorem illustrativeMatrix_isUnit : IsUnit illustrativeMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det, illustrativeMatrix_isSimilar_jordanForm.det_eq,
    illustrativeJordanForm_def]
  have htri : (Matrix.jordanNormalMatrix ![4, 3, 1, 2] (![3, 2, 2, 3] : Fin 4 → ℂ) (by decide :
      ∑ i : Fin 4, (![4, 3, 1, 2] : Fin 4 → ℕ) i = 10)).IsUpperTriangular :=
    Matrix.isUpperTriangular_jordanNormalMatrix ![4, 3, 1, 2] (![3, 2, 2, 3] : Fin 4 → ℂ) _
  rw [Matrix.det_of_isUpperTriangular htri]
  have hd (k : Fin 10) :
      Matrix.jordanNormalMatrix ![4, 3, 1, 2] (![3, 2, 2, 3] : Fin 4 → ℂ)
        (by decide : ∑ i : Fin 4, (![4, 3, 1, 2] : Fin 4 → ℕ) i = 10) k k =
        (illustrativeJInt k k : ℂ) := by
    change illustrativeJordanForm k k = (illustrativeJInt k k : ℂ)
    rw [illustrativeJordanForm_eq_map_int]; rfl
  simp_rw [hd]
  simp only [Fin.prod_univ_succ, Fin.isValue, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton]
  norm_num

/-- **Starting Assumption 3 verification**: none of the `10` standard basis vectors
`Pi.single i 1` is a generalized eigenvector of `illustrativeMatrix` for any eigenvalue `μ : ℂ`. -/
theorem illustrative_no_std_basis_genEigenvector (i : Fin 10) (μ : ℂ) (k : ℕ) :
    (Pi.single i (1 : ℂ) : Fin 10 → ℂ) ∉
      Module.End.genEigenspace illustrativeMatrix.mulVecLin μ k := by
  intro hmem
  have hmax : (Pi.single i (1 : ℂ) : Fin 10 → ℂ) ∈
      Module.End.maxGenEigenspace illustrativeMatrix.mulVecLin μ :=
    Module.End.genEigenspace_le_maximal illustrativeMatrix.mulVecLin μ k hmem
  have hne : (Pi.single i (1 : ℂ) : Fin 10 → ℂ) ≠ 0 :=
    Function.ne_iff.mpr ⟨i, by simp⟩
  obtain ⟨d, hd⟩ := (Module.End.mem_maxGenEigenspace illustrativeMatrix.mulVecLin μ _).mp hmax
  have heig : Module.End.HasEigenvalue illustrativeMatrix.mulVecLin μ :=
    Module.End.hasEigenvalue_of_hasGenEigenvalue
      (Module.End.HasUnifEigenvector.hasUnifEigenvalue
        ⟨Module.End.mem_genEigenspace_nat.mpr hd, hne⟩)
  have heigJ : Module.End.HasEigenvalue illustrativeJordanForm.mulVecLin μ :=
    (illustrativeMatrix_isSimilar_jordanForm.hasEigenvalue_iff μ).mp heig
  rw [illustrativeJordanForm_def,
    Matrix.hasEigenvalue_jordanNormalMatrix_iff ![4, 3, 1, 2] (![3, 2, 2, 3] : Fin 4 → ℂ) _
      (fun idx ↦ by fin_cases idx <;> decide) μ] at heigJ
  obtain ⟨idx, hidx⟩ := heigJ
  have hmu : μ = 2 ∨ μ = 3 := by
    fin_cases idx <;> simp at hidx <;> simp [hidx]
  have hstab := Module.End.maxGenEigenspace_eq_genEigenspace_finrank
    (illustrativeMatrix.mulVecLin : Module.End ℂ (Fin 10 → ℂ)) μ
  rw [Module.finrank_fin_fun] at hstab
  rcases hmu with rfl | rfl
  · have hdim : Module.finrank ℂ
        (Module.End.genEigenspace illustrativeMatrix.mulVecLin 2 ((10 : ℕ) : ℕ∞)) = 4 := by
      have hker : Module.End.genEigenspace illustrativeMatrix.mulVecLin 2 ((10 : ℕ) : ℕ∞) =
          LinearMap.ker (((illustrativeMatrix - algebraMap ℂ _ 2) ^ 10).mulVecLin) := by
        ext v; rw [mem_genEigenspace_mulVecLin_iff, LinearMap.mem_ker]; rfl
      rw [hker, illustrativeMatrix_isSimilar_jordanForm.finrank_ker_sub_pow_eq 2 10,
        illustrativeJordanForm_def,
        Matrix.finrank_ker_jordanNormalMatrix_sub_pow ![4, 3, 1, 2]
          (![3, 2, 2, 3] : Fin 4 → ℂ) _ 2 10]
      rw [Finset.sum_filter, Fin.sum_univ_four]
      norm_num
    have hstab4 : Module.End.genEigenspace illustrativeMatrix.mulVecLin 2 4 =
        Module.End.maxGenEigenspace illustrativeMatrix.mulVecLin 2 :=
      genEigenspace_eq_maxGenEigenspace_of_finrank_eq illustrativeMatrix 2 (hstab ▸ hdim)
    have h4 : (Pi.single i (1 : ℂ) : Fin 10 → ℂ) ∈
        Module.End.genEigenspace illustrativeMatrix.mulVecLin 2 4 := hstab4.symm ▸ hmax
    have hker4 : ((illustrativeMatrix - algebraMap ℂ (Matrix (Fin 10) (Fin 10) ℂ) 2) ^ 4) *ᵥ
        (Pi.single i 1) = 0 := (mem_genEigenspace_mulVecLin_iff illustrativeMatrix 2 4 _).mp h4
    have hcol : ∀ j : Fin 10,
        (((illustrativeMatrixInt - algebraMap ℤ (Matrix (Fin 10) (Fin 10) ℤ) 2) ^ 4) *ᵥ
          (Pi.single j 1)) ≠ 0 := by decide
    have hcast := int_sub_algebraMap_pow_mulVec_cast illustrativeMatrixInt 2 4 (Pi.single i 1)
    have hsingle : (fun r : Fin 10 ↦ ((Pi.single i (1 : ℤ) : Fin 10 → ℤ) r : ℂ)) =
        Pi.single i (1 : ℂ) := by ext r; simp [Pi.single_apply]
    rw [hsingle, Int.cast_ofNat, ← illustrativeMatrix_def] at hcast
    rw [hcast] at hker4
    exact int_vec_ne_zero_cast (hcol i) hker4
  · have hdim : Module.finrank ℂ
        (Module.End.genEigenspace illustrativeMatrix.mulVecLin 3 ((10 : ℕ) : ℕ∞)) = 6 := by
      have hker : Module.End.genEigenspace illustrativeMatrix.mulVecLin 3 ((10 : ℕ) : ℕ∞) =
          LinearMap.ker (((illustrativeMatrix - algebraMap ℂ _ 3) ^ 10).mulVecLin) := by
        ext v; rw [mem_genEigenspace_mulVecLin_iff, LinearMap.mem_ker]; rfl
      rw [hker, illustrativeMatrix_isSimilar_jordanForm.finrank_ker_sub_pow_eq 3 10,
        illustrativeJordanForm_def,
        Matrix.finrank_ker_jordanNormalMatrix_sub_pow ![4, 3, 1, 2]
          (![3, 2, 2, 3] : Fin 4 → ℂ) _ 3 10]
      rw [Finset.sum_filter, Fin.sum_univ_four]
      norm_num
    have hstab6 : Module.End.genEigenspace illustrativeMatrix.mulVecLin 3 6 =
        Module.End.maxGenEigenspace illustrativeMatrix.mulVecLin 3 :=
      genEigenspace_eq_maxGenEigenspace_of_finrank_eq illustrativeMatrix 3 (hstab ▸ hdim)
    have h6 : (Pi.single i (1 : ℂ) : Fin 10 → ℂ) ∈
        Module.End.genEigenspace illustrativeMatrix.mulVecLin 3 6 := hstab6.symm ▸ hmax
    have hker6 : ((illustrativeMatrix - algebraMap ℂ (Matrix (Fin 10) (Fin 10) ℂ) 3) ^ 6) *ᵥ
        (Pi.single i 1) = 0 := (mem_genEigenspace_mulVecLin_iff illustrativeMatrix 3 6 _).mp h6
    have hcol : ∀ j : Fin 10,
        (((illustrativeMatrixInt - algebraMap ℤ (Matrix (Fin 10) (Fin 10) ℤ) 3) ^ 6) *ᵥ
          (Pi.single j 1)) ≠ 0 := by decide
    have hcast := int_sub_algebraMap_pow_mulVec_cast illustrativeMatrixInt 3 6 (Pi.single i 1)
    have hsingle : (fun r : Fin 10 ↦ ((Pi.single i (1 : ℤ) : Fin 10 → ℤ) r : ℂ)) =
        Pi.single i (1 : ℂ) := by ext r; simp [Pi.single_apply]
    rw [hsingle, Int.cast_ofNat, ← illustrativeMatrix_def] at hcast
    rw [hcast] at hker6
    exact int_vec_ne_zero_cast (hcol i) hker6

/-- **Maximality of both Step A Jordan chains on `illustrativeMatrix`**:
`chainThreeVec 0` generates a maximal Jordan chain of length `4` (`r = 3`) for `3`, and
`chainTwoVec 0` generates a maximal Jordan chain of length `3` (`r = 2`) for `2`. -/
theorem illustrative_stepA_maximalChains :
    IsMaximalJordanChain illustrativeMatrix 3 (chainThreeVec 0) 3 ∧
      IsMaximalJordanChain illustrativeMatrix 2 (chainTwoVec 0) 2 := by
  have hsim := illustrativeMatrix_isSimilar_jordanForm
  have hstab := Module.End.maxGenEigenspace_eq_genEigenspace_finrank
    (illustrativeMatrix.mulVecLin : Module.End ℂ (Fin 10 → ℂ))
  rw [Module.finrank_fin_fun] at hstab
  refine ⟨?_, ?_⟩
  · refine ⟨illustrative_chainThree_stepA.2.2, fun w s hs ↦ ?_⟩
    obtain ⟨hw_mem, hw_not⟩ := (isJordanChain_iff illustrativeMatrix 3 w s).mp hs
    have hscast : ((s + 1 : ℕ) : ℕ∞) = (s : ℕ∞) + 1 := by simp
    rw [← hscast] at hw_mem
    have hmax3 : w ∈ Module.End.maxGenEigenspace illustrativeMatrix.mulVecLin 3 :=
      Module.End.genEigenspace_le_maximal illustrativeMatrix.mulVecLin 3 (s + 1) hw_mem
    have hker4 : Module.End.genEigenspace illustrativeMatrix.mulVecLin 3 ((4 : ℕ) : ℕ∞) =
        Module.End.genEigenspace illustrativeMatrix.mulVecLin 3 ((10 : ℕ) : ℕ∞) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact (Module.End.genEigenspace illustrativeMatrix.mulVecLin 3).monotone (by decide)
      · have hk4 : Module.End.genEigenspace illustrativeMatrix.mulVecLin 3 ((4 : ℕ) : ℕ∞) =
            LinearMap.ker (((illustrativeMatrix - algebraMap ℂ _ 3) ^ 4).mulVecLin) := by
          ext v; rw [mem_genEigenspace_mulVecLin_iff, LinearMap.mem_ker]; rfl
        have hk10 : Module.End.genEigenspace illustrativeMatrix.mulVecLin 3 ((10 : ℕ) : ℕ∞) =
            LinearMap.ker (((illustrativeMatrix - algebraMap ℂ _ 3) ^ 10).mulVecLin) := by
          ext v; rw [mem_genEigenspace_mulVecLin_iff, LinearMap.mem_ker]; rfl
        rw [hk4, hk10, hsim.finrank_ker_sub_pow_eq 3 4, hsim.finrank_ker_sub_pow_eq 3 10,
          illustrativeJordanForm_def,
          Matrix.finrank_ker_jordanNormalMatrix_sub_pow ![4, 3, 1, 2]
            (![3, 2, 2, 3] : Fin 4 → ℂ) _ 3 4,
          Matrix.finrank_ker_jordanNormalMatrix_sub_pow ![4, 3, 1, 2]
            (![3, 2, 2, 3] : Fin 4 → ℂ) _ 3 10]
        simp_rw [Finset.sum_filter, Fin.sum_univ_four]
        norm_num
    have hw4 : w ∈ Module.End.genEigenspace illustrativeMatrix.mulVecLin 3 ((4 : ℕ) : ℕ∞) := by
      rw [hker4, ← hstab 3]; exact hmax3
    by_contra! hlt
    exact hw_not ((Module.End.genEigenspace illustrativeMatrix.mulVecLin 3).monotone
      (by exact_mod_cast hlt) hw4)
  · refine ⟨illustrative_chainTwo_stepA.2.2, fun w s hs ↦ ?_⟩
    obtain ⟨hw_mem, hw_not⟩ := (isJordanChain_iff illustrativeMatrix 2 w s).mp hs
    have hscast : ((s + 1 : ℕ) : ℕ∞) = (s : ℕ∞) + 1 := by simp
    rw [← hscast] at hw_mem
    have hmax2 : w ∈ Module.End.maxGenEigenspace illustrativeMatrix.mulVecLin 2 :=
      Module.End.genEigenspace_le_maximal illustrativeMatrix.mulVecLin 2 (s + 1) hw_mem
    have hker3 : Module.End.genEigenspace illustrativeMatrix.mulVecLin 2 ((3 : ℕ) : ℕ∞) =
        Module.End.genEigenspace illustrativeMatrix.mulVecLin 2 ((10 : ℕ) : ℕ∞) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact (Module.End.genEigenspace illustrativeMatrix.mulVecLin 2).monotone (by decide)
      · have hk3 : Module.End.genEigenspace illustrativeMatrix.mulVecLin 2 ((3 : ℕ) : ℕ∞) =
            LinearMap.ker (((illustrativeMatrix - algebraMap ℂ _ 2) ^ 3).mulVecLin) := by
          ext v; rw [mem_genEigenspace_mulVecLin_iff, LinearMap.mem_ker]; rfl
        have hk10 : Module.End.genEigenspace illustrativeMatrix.mulVecLin 2 ((10 : ℕ) : ℕ∞) =
            LinearMap.ker (((illustrativeMatrix - algebraMap ℂ _ 2) ^ 10).mulVecLin) := by
          ext v; rw [mem_genEigenspace_mulVecLin_iff, LinearMap.mem_ker]; rfl
        rw [hk3, hk10, hsim.finrank_ker_sub_pow_eq 2 3, hsim.finrank_ker_sub_pow_eq 2 10,
          illustrativeJordanForm_def,
          Matrix.finrank_ker_jordanNormalMatrix_sub_pow ![4, 3, 1, 2]
            (![3, 2, 2, 3] : Fin 4 → ℂ) _ 2 3,
          Matrix.finrank_ker_jordanNormalMatrix_sub_pow ![4, 3, 1, 2]
            (![3, 2, 2, 3] : Fin 4 → ℂ) _ 2 10]
        simp_rw [Finset.sum_filter, Fin.sum_univ_four]
        norm_num
    have hw3 : w ∈ Module.End.genEigenspace illustrativeMatrix.mulVecLin 2 ((3 : ℕ) : ℕ∞) := by
      rw [hker3, ← hstab 2]; exact hmax2
    by_contra! hlt
    exact hw_not ((Module.End.genEigenspace illustrativeMatrix.mulVecLin 2).monotone
      (by exact_mod_cast hlt) hw3)

/-- **Joint intended-domain witness and Section 8 end-to-end theorem**: `illustrativeMatrix` is
nonsingular over `ℂ`, has characteristic polynomial `(X - C 2) ^ 4 * (X - C 3) ^ 6`, has no
standard basis vector as a generalized eigenvector, produces maximal Jordan chains of lengths `4`
and `3` from `w = (1, …, 1)` in Step A, and satisfies `P⁻¹ * A * P = J₄(3) ⊕ J₃(2) ⊕ J₁(2) ⊕ J₂(3)`.
-/
theorem illustrativeExample_complete :
    IsUnit illustrativeMatrix ∧
      illustrativeMatrix.charpoly =
        (Polynomial.X - Polynomial.C 2) ^ 4 * (Polynomial.X - Polynomial.C 3) ^ 6 ∧
      (∀ (i : Fin 10) (μ : ℂ) (k : ℕ),
        (Pi.single i (1 : ℂ) : Fin 10 → ℂ) ∉
          Module.End.genEigenspace illustrativeMatrix.mulVecLin μ k) ∧
      IsMaximalJordanChain illustrativeMatrix 3
        (complementaryCharFactor illustrativeMatrix ![3, 2] ![6, 4] 0 *ᵥ allOnesVec) 3 ∧
      IsMaximalJordanChain illustrativeMatrix 2 (chainTwoVec 0) 2 ∧
      IsUnit illustrativeP ∧
      (illustrativeP_isUnit.unit)⁻¹.val * illustrativeMatrix * (illustrativeP_isUnit.unit).val =
        illustrativeJordanForm := by
  refine ⟨illustrativeMatrix_isUnit, illustrativeMatrix_charpoly,
    illustrative_no_std_basis_genEigenvector, ?_, illustrative_stepA_maximalChains.2,
    illustrativeP_isUnit, illustrativeP_inv_mul_A_mul_P⟩
  rw [illustrative_chainThree_stepA.1]
  exact illustrative_stepA_maximalChains.1

end Papers.arxiv_2203_00177
