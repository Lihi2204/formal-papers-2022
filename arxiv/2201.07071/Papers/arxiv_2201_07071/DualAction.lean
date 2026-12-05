module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maria Loukaki, "Counting characters of small degree in upper unitriangular groups",
arXiv:2201.07071 (v1), https://arxiv.org/abs/2201.07071 (also J. Pure Appl. Algebra 215, no. 2,
154-160, 2011). Original paper copyright (c) 2011 Maria Loukaki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2201_07071.CliffordCount
public import Papers.arxiv_2201_07071.Quasimonomial
import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Fin.Basic

/-!
# Block Semidirect Decomposition and Dual Action on `U_n(F_q)`

For integers `t, s : ℕ` (with `n = t + s`) and a ring `F`, the upper-unitriangular group
`U_{t + s}(F)` splits as a semidirect product `M_{t + s, t} ⋊ H_{t + s, t}`, where
`M_{t + s, t} ≅ F^{t × s}` (`blockAbelianSubgroup t s F`) is the abelian normal subgroup of block
upper-unitriangular matrices `[[I_t, C], [0, I_s]]` and
`H_{t + s, t} ≅ U_s(F) × U_t(F)` (`blockComplementSubgroup t s F`) is the block-diagonal complement
`[[B, 0], [0, A]]`. Under these identifications, conjugation of `C ∈ M_{t + s, t}` by
`(A, B) ∈ H_{t + s, t}` is given by `C ↦ B⁻¹ C A`.

Over a finite field `F` of characteristic `p = ringChar F` with a primitive `p`-th root of unity
`ω : ℂ`, Marjoram's dual characterization identifies the complex linear character group
`M_{t + s, t} →* ℂˣ` with the additive matrix group `F^{s × t}` via
`D ↦ λ_D`, `λ_D(C) = ω ^ (Tr_{F / F_p}(tr(D C)))`. The dual conjugation action of
`(A, B) ∈ U_s(F) × U_t(F)` on `λ_D` transports to the right matrix action
`D ↦ A⁻¹ D B` (`unitriangularAct`), identifying character stabilizers with `unitriangularStabilizer`
and orbit sizes with `Nat.card (unitriangularOrbit D)`. Combining this duality with the
quasimonomial orbit classification and the Clifford–Gallagher degree-counting formula yields the
character-degree reduction identity for `N_k(U_n(F))`.

## Main declarations

* `Papers.arxiv_2201_07071.blockAbelianSubgroup`,
  `Papers.arxiv_2201_07071.blockAbelianEquiv`,
  `Papers.arxiv_2201_07071.instIsMulCommutativeBlockAbelianSubgroup`,
  `Papers.arxiv_2201_07071.instNormalBlockAbelianSubgroup`: the abelian normal block
  subgroup `M_{t + s, t}` and its isomorphism with `Multiplicative (Matrix (Fin t) (Fin s) F)`.
* `Papers.arxiv_2201_07071.blockComplementSubgroup`,
  `Papers.arxiv_2201_07071.blockComplementEquiv`: the block-diagonal complement
  `H_{t + s, t}` and its isomorphism with `U_s(F) × U_t(F)`.
* `Papers.arxiv_2201_07071.blockAbelianSubgroup_inf_blockComplementSubgroup`,
  `Papers.arxiv_2201_07071.blockAbelianSubgroup_sup_blockComplementSubgroup`,
  `Papers.arxiv_2201_07071.conjNormal_blockComplementEquiv_inv_blockAbelianEquiv`:
  complementarity `U_{t + s}(F) = M_{t + s, t} ⋊ H_{t + s, t}` and the conjugation law
  `C^{(A, B)} = B⁻¹ C A`.
* `Papers.arxiv_2201_07071.traceChar`,
  `Papers.arxiv_2201_07071.traceCharEquiv`,
  `Papers.arxiv_2201_07071.traceChar_conjNormal`,
  `Papers.arxiv_2201_07071.linearCharStabilizerTraceCharEquiv`,
  `Papers.arxiv_2201_07071.index_linearCharStabilizer_traceChar`: Marjoram's
  parametrization `D ↦ λ_D` of linear characters of `M_{t + s, t}`, dual-action equivariance, and
  stabilizer/index identifications.
* `Papers.arxiv_2201_07071.quasimonomialFinset`,
  `Papers.arxiv_2201_07071.numIrredCharOfDegree_upperUnitriangularGroup_add_eq_sum`,
  `Papers.arxiv_2201_07071.numIrredCharOfDegree_upperUnitriangularGroup_add_eq_sum_orbit`,
  `Papers.arxiv_2201_07071.numIrredCharOfDegree_upperUnitriangularGroup_eq_sum`,
  `Papers.arxiv_2201_07071.numIrredCharOfDegree_upperUnitriangularGroup_eq_sum_orbit`:
  the finite set `Ω_{n, t}` of quasimonomial `s × t` matrices and the Clifford–Gallagher
  character-degree reduction formula for `N_k(U_n(F))`.

## Source correspondence

* Maria Loukaki, *Counting characters of small degree in upper unitriangular groups*,
  `arXiv:2201.07071v1`, Section 3:
  - Block decomposition `M_{n, t}`, `H_{n, t}`, and Eq. (3.1):
    `blockAbelianSubgroup`, `blockAbelianEquiv`, `instNormalBlockAbelianSubgroup`,
    `blockComplementSubgroup`, `blockComplementEquiv`,
    `blockAbelianSubgroup_inf_blockComplementSubgroup`,
    `blockAbelianSubgroup_sup_blockComplementSubgroup`,
    `conjNormal_blockComplementEquiv_inv_blockAbelianEquiv`.
  - Proposition 1: `traceChar`, `traceCharEquiv`, `traceChar_conjNormal`,
    `linearCharStabilizerTraceCharEquiv`, `index_linearCharStabilizer_traceChar`.
  - Orbit representative set Eq. (3.2) and Eq. (3.3):
    `quasimonomialFinset`, `numIrredCharOfDegree_upperUnitriangularGroup_add_eq_sum`,
    `numIrredCharOfDegree_upperUnitriangularGroup_add_eq_sum_orbit`,
    `numIrredCharOfDegree_upperUnitriangularGroup_eq_sum`,
    `numIrredCharOfDegree_upperUnitriangularGroup_eq_sum_orbit`.
-/

public section

namespace Papers.arxiv_2201_07071

open Matrix TauCeti TauCeti.UpperUnitriangularGroup

open Matrix

/-! ### 1. Block Matrix Helpers -/

section BlockHelpersBasic

variable {t s : ℕ} {F : Type*}

private lemma strictMono_castAdd (t s : ℕ) : StrictMono (Fin.castAdd s : Fin t → Fin (t + s)) :=
  fun _ _ h ↦ h

private lemma strictMono_natAdd (t s : ℕ) : StrictMono (Fin.natAdd t : Fin s → Fin (t + s)) :=
  fun i j h ↦ by
    change t + i.val < t + j.val
    exact Nat.add_lt_add_left h t

/-- Assemble a `(t + s) × (t + s)` matrix from four blocks indexed by `Fin t` and `Fin s` via
`finSumFinEquiv`. -/
private def mkBlockMatrix (B : Matrix (Fin t) (Fin t) F) (C : Matrix (Fin t) (Fin s) F)
    (L : Matrix (Fin s) (Fin t) F) (A : Matrix (Fin s) (Fin s) F) :
    Matrix (Fin (t + s)) (Fin (t + s)) F :=
  (Matrix.fromBlocks B C L A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private lemma mkBlockMatrix_castAdd_castAdd (B : Matrix (Fin t) (Fin t) F)
    (C : Matrix (Fin t) (Fin s) F) (L : Matrix (Fin s) (Fin t) F)
    (A : Matrix (Fin s) (Fin s) F) (i j : Fin t) :
    mkBlockMatrix B C L A (Fin.castAdd s i) (Fin.castAdd s j) = B i j := by
  simp [mkBlockMatrix, finSumFinEquiv_symm_apply_castAdd]

private lemma mkBlockMatrix_castAdd_natAdd (B : Matrix (Fin t) (Fin t) F)
    (C : Matrix (Fin t) (Fin s) F) (L : Matrix (Fin s) (Fin t) F)
    (A : Matrix (Fin s) (Fin s) F) (i : Fin t) (j : Fin s) :
    mkBlockMatrix B C L A (Fin.castAdd s i) (Fin.natAdd t j) = C i j := by
  simp [mkBlockMatrix, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

private lemma mkBlockMatrix_natAdd_castAdd (B : Matrix (Fin t) (Fin t) F)
    (C : Matrix (Fin t) (Fin s) F) (L : Matrix (Fin s) (Fin t) F)
    (A : Matrix (Fin s) (Fin s) F) (i : Fin s) (j : Fin t) :
    mkBlockMatrix B C L A (Fin.natAdd t i) (Fin.castAdd s j) = L i j := by
  simp [mkBlockMatrix, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

private lemma mkBlockMatrix_natAdd_natAdd (B : Matrix (Fin t) (Fin t) F)
    (C : Matrix (Fin t) (Fin s) F) (L : Matrix (Fin s) (Fin t) F)
    (A : Matrix (Fin s) (Fin s) F) (i j : Fin s) :
    mkBlockMatrix B C L A (Fin.natAdd t i) (Fin.natAdd t j) = A i j := by
  simp [mkBlockMatrix, finSumFinEquiv_symm_apply_natAdd]

private lemma matrix_eq_mkBlockMatrix (M : Matrix (Fin (t + s)) (Fin (t + s)) F) :
    M = mkBlockMatrix
      (M.submatrix (Fin.castAdd s) (Fin.castAdd s))
      (M.submatrix (Fin.castAdd s) (Fin.natAdd t))
      (M.submatrix (Fin.natAdd t) (Fin.castAdd s))
      (M.submatrix (Fin.natAdd t) (Fin.natAdd t)) := by
  ext i j
  refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i
  · refine Fin.addCases (fun j' ↦ ?_) (fun j' ↦ ?_) j
    · rw [mkBlockMatrix_castAdd_castAdd, Matrix.submatrix_apply]
    · rw [mkBlockMatrix_castAdd_natAdd, Matrix.submatrix_apply]
  · refine Fin.addCases (fun j' ↦ ?_) (fun j' ↦ ?_) j
    · rw [mkBlockMatrix_natAdd_castAdd, Matrix.submatrix_apply]
    · rw [mkBlockMatrix_natAdd_natAdd, Matrix.submatrix_apply]

end BlockHelpersBasic

section BlockHelpersRing

variable {t s : ℕ} {F : Type*} [Ring F]

private lemma mkBlockMatrix_one :
    mkBlockMatrix (1 : Matrix (Fin t) (Fin t) F) 0 0 (1 : Matrix (Fin s) (Fin s) F) = 1 := by
  ext i j
  rw [mkBlockMatrix, Matrix.submatrix_apply, Matrix.fromBlocks_one, Matrix.one_apply,
    Matrix.one_apply]
  simp

private lemma mkBlockMatrix_mul (B₁ : Matrix (Fin t) (Fin t) F) (C₁ : Matrix (Fin t) (Fin s) F)
    (L₁ : Matrix (Fin s) (Fin t) F) (A₁ : Matrix (Fin s) (Fin s) F)
    (B₂ : Matrix (Fin t) (Fin t) F) (C₂ : Matrix (Fin t) (Fin s) F)
    (L₂ : Matrix (Fin s) (Fin t) F) (A₂ : Matrix (Fin s) (Fin s) F) :
    mkBlockMatrix B₁ C₁ L₁ A₁ * mkBlockMatrix B₂ C₂ L₂ A₂ =
      mkBlockMatrix (B₁ * B₂ + C₁ * L₂) (B₁ * C₂ + C₁ * A₂)
        (L₁ * B₂ + A₁ * L₂) (L₁ * C₂ + A₁ * A₂) := by
  rw [mkBlockMatrix, mkBlockMatrix, mkBlockMatrix, ← Matrix.fromBlocks_multiply]
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp finSumFinEquiv.symm
    (fun k ↦ Matrix.fromBlocks B₁ C₁ L₁ A₁ (finSumFinEquiv.symm i) k *
      Matrix.fromBlocks B₂ C₂ L₂ A₂ k (finSumFinEquiv.symm j))

private lemma isUpperUnitriangular_mkBlockMatrix {B : Matrix (Fin t) (Fin t) F}
    {A : Matrix (Fin s) (Fin s) F} (hB : B.IsUpperUnitriangular) (hA : A.IsUpperUnitriangular)
    (C : Matrix (Fin t) (Fin s) F) :
    (mkBlockMatrix B C 0 A).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  constructor
  · intro i j hji
    refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i hji
    · refine Fin.addCases (fun j' h ↦ ?_) (fun j' h ↦ ?_) j
      · rw [mkBlockMatrix_castAdd_castAdd]
        exact hB.isUpperTriangular (by exact h)
      · exfalso
        have hlt : (Fin.castAdd s i').val < (Fin.natAdd t j').val := by
          simp only [Fin.val_castAdd, Fin.val_natAdd]
          omega
        exact (not_lt_of_gt h) hlt
    · refine Fin.addCases (fun j' _ ↦ ?_) (fun j' h ↦ ?_) j
      · rw [mkBlockMatrix_natAdd_castAdd]
        rfl
      · rw [mkBlockMatrix_natAdd_natAdd]
        have h' : j' < i' := by
          change j'.val < i'.val
          have hv : (Fin.natAdd t j').val < (Fin.natAdd t i').val := h
          simp only [Fin.val_natAdd] at hv
          omega
        exact hA.isUpperTriangular h'
  · intro i
    refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i
    · rw [mkBlockMatrix_castAdd_castAdd]
      exact hB.apply_diag i'
    · rw [mkBlockMatrix_natAdd_natAdd]
      exact hA.apply_diag i'

end BlockHelpersRing

/-! ### 2. Block Semidirect Decomposition `U_{t + s}(F) = M_{t + s, t} ⋊ H_{t + s, t}` -/

section BlockDecomposition

variable (t s : ℕ) (F : Type*) [Ring F]

/-- The abelian normal subgroup `M_{t + s, t} ≤ U_{t + s}(F)` of block upper-unitriangular matrices
`[[I_t, C], [0, I_s]]`, consisting of elements of `U_{t + s}(F)` whose strict upper-triangular
entries vanish outside the upper-right `t × s` block. -/
def blockAbelianSubgroup : Subgroup (upperUnitriangularGroup (Fin (t + s)) F) where
  carrier :=
    {X | ∀ i j : Fin (t + s), i < j → ¬ (i.val < t ∧ t ≤ j.val) →
      ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) i j = 0}
  one_mem' i j hij _ := Matrix.one_apply_ne hij.ne
  mul_mem' {X Y} hX hY i j hij hnot := by
    change (((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) *
      ((Y : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F)) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_trichotomy k i with hki | rfl | hik
    · rw [isUpperTriangular X hki, zero_mul]
    · rw [apply_diag X, one_mul, hY k j hij hnot]
    · rcases lt_trichotomy k j with hkj | rfl | hjk
      · have hk_not : ¬ (i.val < t ∧ t ≤ k.val) ∨ ¬ (k.val < t ∧ t ≤ j.val) := by
          by_cases hkt : k.val < t
          · left; omega
          · right; omega
        rcases hk_not with h1 | h2
        · rw [hX i k hik h1, zero_mul]
        · rw [hY k j hkj h2, mul_zero]
      · rw [hX i k hij hnot, zero_mul]
      · rw [isUpperTriangular Y hjk, mul_zero]
  inv_mem' {X} hX := by
    have hX_mat :
        ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) =
          mkBlockMatrix 1
            (((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F).submatrix
              (Fin.castAdd s) (Fin.natAdd t)) 0 1 := by
      ext i j
      refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i
      · refine Fin.addCases (fun j' ↦ ?_) (fun j' ↦ ?_) j
        · rw [mkBlockMatrix_castAdd_castAdd, Matrix.one_apply]
          rcases lt_trichotomy i' j' with hij | rfl | hji
          · rw [ite_eq_right hij.ne]
            exact hX (Fin.castAdd s i') (Fin.castAdd s j') hij (by simp)
          · rw [ite_eq_left rfl, apply_diag X]
          · rw [ite_eq_right hji.ne']
            exact isUpperTriangular X hji
        · rw [mkBlockMatrix_castAdd_natAdd, Matrix.submatrix_apply]
      · refine Fin.addCases (fun j' ↦ ?_) (fun j' ↦ ?_) j
        · rw [mkBlockMatrix_natAdd_castAdd]
          have hlt : Fin.castAdd s j' < Fin.natAdd t i' := by
            change (Fin.castAdd s j').val < (Fin.natAdd t i').val
            simp only [Fin.val_castAdd, Fin.val_natAdd]
            omega
          exact isUpperTriangular X hlt
        · rw [mkBlockMatrix_natAdd_natAdd, Matrix.one_apply]
          rcases lt_trichotomy i' j' with hij | rfl | hji
          · rw [ite_eq_right hij.ne]
            have hlt : Fin.natAdd t i' < Fin.natAdd t j' := strictMono_natAdd t s hij
            exact hX (Fin.natAdd t i') (Fin.natAdd t j') hlt (by simp)
          · rw [ite_eq_left rfl, apply_diag X]
          · rw [ite_eq_right hji.ne']
            exact isUpperTriangular X (strictMono_natAdd t s hji)
    let C := ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F).submatrix
      (Fin.castAdd s) (Fin.natAdd t)
    have hinv_mat :
        (((X⁻¹ : upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
          Matrix (Fin (t + s)) (Fin (t + s)) F) = mkBlockMatrix 1 (-C) 0 1 := by
      have h1 :
          mkBlockMatrix 1 (-C) 0 1 *
            ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) = 1 := by
        rw [hX_mat, mkBlockMatrix_mul]
        simp [C, mkBlockMatrix_one]
      have h2 :
          ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) *
            (((X⁻¹ : upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
              Matrix (Fin (t + s)) (Fin (t + s)) F) = 1 := by
        change ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) *
          (((X : GL (Fin (t + s)) F)⁻¹ : GL (Fin (t + s)) F) :
            Matrix (Fin (t + s)) (Fin (t + s)) F) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc
        (((X⁻¹ : upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
            Matrix (Fin (t + s)) (Fin (t + s)) F)
            = 1 * (((X⁻¹ : upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
                Matrix (Fin (t + s)) (Fin (t + s)) F) := (Matrix.one_mul _).symm
        _ = (mkBlockMatrix 1 (-C) 0 1 *
              ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F)) *
            (((X⁻¹ : upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
              Matrix (Fin (t + s)) (Fin (t + s)) F) := by rw [h1]
        _ = mkBlockMatrix 1 (-C) 0 1 * 1 := by rw [Matrix.mul_assoc, h2]
        _ = mkBlockMatrix 1 (-C) 0 1 := Matrix.mul_one _
    intro i j hij hnot
    rw [hinv_mat]
    refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i hij hnot
    · refine Fin.addCases (fun j' hij _ ↦ ?_) (fun j' _ hnot ↦ ?_) j
      · rw [mkBlockMatrix_castAdd_castAdd]
        exact Matrix.one_apply_ne (by intro heq; subst heq; exact lt_irrefl _ hij)
      · exfalso
        exact hnot ⟨by simp [i'.isLt], by simp⟩
    · refine Fin.addCases (fun j' _ _ ↦ ?_) (fun j' hij _ ↦ ?_) j
      · rw [mkBlockMatrix_natAdd_castAdd]
        rfl
      · rw [mkBlockMatrix_natAdd_natAdd]
        exact Matrix.one_apply_ne (by intro heq; subst heq; exact lt_irrefl _ hij)

variable {t s F}

/-- Membership characterization for `blockAbelianSubgroup`. -/
@[simp, grind =]
theorem mem_blockAbelianSubgroup_iff {X : upperUnitriangularGroup (Fin (t + s)) F} :
    X ∈ blockAbelianSubgroup t s F ↔
      ∀ i j : Fin (t + s), i < j → ¬ (i.val < t ∧ t ≤ j.val) →
        ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) i j = 0 :=
  Iff.rfl

variable (t s F)

/-- The block-diagonal complement subgroup `H_{t + s, t} ≤ U_{t + s}(F)` of matrices
`[[B, 0], [0, A]]` with `B ∈ U_t(F)` and `A ∈ U_s(F)`, characterized by the vanishing of the
upper-right `t × s` block. -/
def blockComplementSubgroup : Subgroup (upperUnitriangularGroup (Fin (t + s)) F) where
  carrier :=
    {X | ∀ i j : Fin (t + s), i.val < t → t ≤ j.val →
      ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) i j = 0}
  one_mem' i j hi hj := Matrix.one_apply_ne (by intro h; subst h; omega)
  mul_mem' {X Y} hX hY i j hi hj := by
    change (((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) *
      ((Y : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F)) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.val < t
    · rw [hY k j hk hj, mul_zero]
    · rw [hX i k hi (Nat.le_of_not_lt hk), zero_mul]
  inv_mem' {X} hX := by
    let B := ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F).submatrix
      (Fin.castAdd s) (Fin.castAdd s)
    let A := ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F).submatrix
      (Fin.natAdd t) (Fin.natAdd t)
    have hB : B.IsUpperUnitriangular := (isUpperUnitriangular X).submatrix (strictMono_castAdd t s)
    have hA : A.IsUpperUnitriangular := (isUpperUnitriangular X).submatrix (strictMono_natAdd t s)
    let gB : upperUnitriangularGroup (Fin t) F := ⟨hB.toGL, toGL_mem_upperUnitriangularGroup hB⟩
    let gA : upperUnitriangularGroup (Fin s) F := ⟨hA.toGL, toGL_mem_upperUnitriangularGroup hA⟩
    have hX_mat :
        ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) =
          mkBlockMatrix B 0 0 A := by
      ext i j
      refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i
      · refine Fin.addCases (fun j' ↦ ?_) (fun j' ↦ ?_) j
        · rw [mkBlockMatrix_castAdd_castAdd]; rfl
        · rw [mkBlockMatrix_castAdd_natAdd]
          exact hX (Fin.castAdd s i') (Fin.natAdd t j') (by simp [i'.isLt]) (by simp)
      · refine Fin.addCases (fun j' ↦ ?_) (fun j' ↦ ?_) j
        · rw [mkBlockMatrix_natAdd_castAdd]
          have hlt : Fin.castAdd s j' < Fin.natAdd t i' := by
            change (Fin.castAdd s j').val < (Fin.natAdd t i').val
            simp only [Fin.val_castAdd, Fin.val_natAdd]
            omega
          exact isUpperTriangular X hlt
        · rw [mkBlockMatrix_natAdd_natAdd]; rfl
    let Binv := (((gB⁻¹ : upperUnitriangularGroup (Fin t) F) : GL (Fin t) F) :
      Matrix (Fin t) (Fin t) F)
    let Ainv := (((gA⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
      Matrix (Fin s) (Fin s) F)
    have hBinv : Binv * B = 1 := by
      have hcoe : ((gB : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) = B := hB.coe_toGL
      rw [← hcoe]
      change (((gB : GL (Fin t) F)⁻¹ : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) *
        ((gB : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hAinv : Ainv * A = 1 := by
      have hcoe : ((gA : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) = A := hA.coe_toGL
      rw [← hcoe]
      change (((gA : GL (Fin s) F)⁻¹ : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *
        ((gA : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hinv_mat :
        (((X⁻¹ : upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
          Matrix (Fin (t + s)) (Fin (t + s)) F) = mkBlockMatrix Binv 0 0 Ainv := by
      have h1 :
          mkBlockMatrix Binv 0 0 Ainv *
            ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) = 1 := by
        rw [hX_mat, mkBlockMatrix_mul]
        simp [hBinv, hAinv, mkBlockMatrix_one]
      have h2 :
          ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) *
            (((X⁻¹ : upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
              Matrix (Fin (t + s)) (Fin (t + s)) F) = 1 := by
        change ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) *
          (((X : GL (Fin (t + s)) F)⁻¹ : GL (Fin (t + s)) F) :
            Matrix (Fin (t + s)) (Fin (t + s)) F) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc
        (((X⁻¹ : upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
            Matrix (Fin (t + s)) (Fin (t + s)) F)
            = 1 * (((X⁻¹ : upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
                Matrix (Fin (t + s)) (Fin (t + s)) F) := (Matrix.one_mul _).symm
        _ = (mkBlockMatrix Binv 0 0 Ainv *
              ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F)) *
            (((X⁻¹ : upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
              Matrix (Fin (t + s)) (Fin (t + s)) F) := by rw [h1]
        _ = mkBlockMatrix Binv 0 0 Ainv * 1 := by rw [Matrix.mul_assoc, h2]
        _ = mkBlockMatrix Binv 0 0 Ainv := Matrix.mul_one _
    intro i j hi hj
    rw [hinv_mat]
    refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i hi
    · intro _
      refine Fin.addCases (fun j' hj ↦ ?_) (fun j' _ ↦ ?_) j hj
      · exfalso
        have : j'.val < t := j'.isLt
        simp only [Fin.val_castAdd] at hj
        omega
      · rw [mkBlockMatrix_castAdd_natAdd]
        rfl
    · intro hi
      exfalso
      simp only [Fin.val_natAdd] at hi
      omega

variable {t s F}

/-- Membership characterization for `blockComplementSubgroup`. -/
@[simp, grind =]
theorem mem_blockComplementSubgroup_iff {X : upperUnitriangularGroup (Fin (t + s)) F} :
    X ∈ blockComplementSubgroup t s F ↔
      ∀ i j : Fin (t + s), i.val < t → t ≤ j.val →
        ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) i j = 0 :=
  Iff.rfl

variable (t s F)

/-- Group isomorphism `Multiplicative (Matrix (Fin t) (Fin s) F) ≃* blockAbelianSubgroup t s F`
sending `C` to the block matrix `[[I_t, C], [0, I_s]]`. -/
noncomputable def blockAbelianEquiv :
    Multiplicative (Matrix (Fin t) (Fin s) F) ≃* blockAbelianSubgroup t s F where
  toFun C :=
    let hM : (mkBlockMatrix 1 (Multiplicative.toAdd C) 0 1).IsUpperUnitriangular :=
      isUpperUnitriangular_mkBlockMatrix Matrix.isUpperUnitriangular_one
        Matrix.isUpperUnitriangular_one _
    ⟨⟨hM.toGL, toGL_mem_upperUnitriangularGroup hM⟩, by
      intro i j hij hnot
      rw [hM.coe_toGL]
      refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i hij hnot
      · refine Fin.addCases (fun j' hij _ ↦ ?_) (fun j' _ hnot ↦ ?_) j
        · rw [mkBlockMatrix_castAdd_castAdd]
          exact Matrix.one_apply_ne (by intro h; subst h; exact lt_irrefl _ hij)
        · exfalso
          exact hnot ⟨by simp [i'.isLt], by simp⟩
      · refine Fin.addCases (fun j' _ _ ↦ ?_) (fun j' hij _ ↦ ?_) j
        · rw [mkBlockMatrix_natAdd_castAdd]; rfl
        · rw [mkBlockMatrix_natAdd_natAdd]
          exact Matrix.one_apply_ne (by intro h; subst h; exact lt_irrefl _ hij)⟩
  invFun X := Multiplicative.ofAdd
    (((X.1 : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F).submatrix
      (Fin.castAdd s) (Fin.natAdd t))
  left_inv C := by
    apply Multiplicative.toAdd.injective
    ext i j
    have hM := isUpperUnitriangular_mkBlockMatrix (F := F) Matrix.isUpperUnitriangular_one
      Matrix.isUpperUnitriangular_one (Multiplicative.toAdd C)
    change ((hM.toGL : Matrix (Fin (t + s)) (Fin (t + s)) F)
      (Fin.castAdd s i) (Fin.natAdd t j)) = Multiplicative.toAdd C i j
    rw [hM.coe_toGL, mkBlockMatrix_castAdd_natAdd]
  right_inv X := by
    apply Subtype.ext
    apply UpperUnitriangularGroup.ext
    intro i j hij
    have hM := isUpperUnitriangular_mkBlockMatrix (F := F) Matrix.isUpperUnitriangular_one
      Matrix.isUpperUnitriangular_one
      (((X.1 : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F).submatrix
        (Fin.castAdd s) (Fin.natAdd t))
    change (hM.toGL : Matrix (Fin (t + s)) (Fin (t + s)) F) i j =
      ((X.1 : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) i j
    rw [hM.coe_toGL]
    refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i hij
    · refine Fin.addCases (fun j' hij ↦ ?_) (fun j' _ ↦ ?_) j
      · rw [mkBlockMatrix_castAdd_castAdd,
          Matrix.one_apply_ne (by intro h; subst h; exact lt_irrefl _ hij)]
        exact (X.2 (Fin.castAdd s i') (Fin.castAdd s j') hij (by simp)).symm
      · rw [mkBlockMatrix_castAdd_natAdd, Matrix.submatrix_apply]
    · refine Fin.addCases (fun j' hij ↦ ?_) (fun j' hij ↦ ?_) j
      · exfalso
        have hlt : (Fin.natAdd t i').val < (Fin.castAdd s j').val := hij
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hlt
        omega
      · rw [mkBlockMatrix_natAdd_natAdd,
          Matrix.one_apply_ne (by intro h; subst h; exact lt_irrefl _ hij)]
        exact (X.2 (Fin.natAdd t i') (Fin.natAdd t j') hij (by simp)).symm
  map_mul' C₁ C₂ := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    have h1 := isUpperUnitriangular_mkBlockMatrix (F := F) Matrix.isUpperUnitriangular_one
      Matrix.isUpperUnitriangular_one (Multiplicative.toAdd C₁)
    have h2 := isUpperUnitriangular_mkBlockMatrix (F := F) Matrix.isUpperUnitriangular_one
      Matrix.isUpperUnitriangular_one (Multiplicative.toAdd C₂)
    have h12 := isUpperUnitriangular_mkBlockMatrix (F := F) Matrix.isUpperUnitriangular_one
      Matrix.isUpperUnitriangular_one (Multiplicative.toAdd (C₁ * C₂))
    change (h12.toGL : Matrix (Fin (t + s)) (Fin (t + s)) F) =
      (h1.toGL : Matrix (Fin (t + s)) (Fin (t + s)) F) *
        (h2.toGL : Matrix (Fin (t + s)) (Fin (t + s)) F)
    rw [h12.coe_toGL, h1.coe_toGL, h2.coe_toGL, mkBlockMatrix_mul]
    simp [toAdd_mul, add_comm]

private lemma coe_blockAbelianEquiv (C : Matrix (Fin t) (Fin s) F) :
    (((blockAbelianEquiv t s F (Multiplicative.ofAdd C) : upperUnitriangularGroup (Fin (t + s)) F) :
      GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) =
      mkBlockMatrix 1 C 0 1 := by
  have hM := isUpperUnitriangular_mkBlockMatrix (F := F) Matrix.isUpperUnitriangular_one
    Matrix.isUpperUnitriangular_one C
  exact hM.coe_toGL

/-- The underlying matrix of `blockAbelianEquiv t s F (Multiplicative.ofAdd C)` has upper-right
`t × s` block equal to `C`. -/
@[simp, grind =]
theorem blockAbelianEquiv_apply_castAdd_natAdd (C : Matrix (Fin t) (Fin s) F)
    (i : Fin t) (j : Fin s) :
    (((blockAbelianEquiv t s F (Multiplicative.ofAdd C) : upperUnitriangularGroup (Fin (t + s)) F) :
      GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F)
      (Fin.castAdd s i) (Fin.natAdd t j) = C i j := by
  rw [coe_blockAbelianEquiv, mkBlockMatrix_castAdd_natAdd]

/-- Evaluating `(blockAbelianEquiv t s F).symm X` extracts the upper-right `t × s` block of `X`. -/
@[simp, grind =]
theorem blockAbelianEquiv_symm_apply (X : blockAbelianSubgroup t s F) :
    Multiplicative.toAdd ((blockAbelianEquiv t s F).symm X) =
      ((X.1 : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F).submatrix
        (Fin.castAdd s) (Fin.natAdd t) := by
  rfl

/-- The block subgroup `blockAbelianSubgroup t s F` is abelian. -/
instance instIsMulCommutativeBlockAbelianSubgroup :
    IsMulCommutative (blockAbelianSubgroup t s F) :=
  ⟨⟨fun X Y ↦ by
    obtain ⟨C₁, rfl⟩ := (blockAbelianEquiv t s F).surjective X
    obtain ⟨C₂, rfl⟩ := (blockAbelianEquiv t s F).surjective Y
    rw [← map_mul, ← map_mul, mul_comm]⟩⟩

/-- Group isomorphism
`(upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F) ≃*
  blockComplementSubgroup t s F`
sending `(A, B)` to the block-diagonal matrix `diag(B, A)` with `B ∈ U_t(F)` in the top-left
block and `A ∈ U_s(F)` in the bottom-right block. -/
noncomputable def blockComplementEquiv :
    (upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F) ≃*
      blockComplementSubgroup t s F where
  toFun g :=
    let hM : (mkBlockMatrix ((g.2 : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) 0 0
        ((g.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F)).IsUpperUnitriangular :=
      isUpperUnitriangular_mkBlockMatrix (isUpperUnitriangular g.2) (isUpperUnitriangular g.1) 0
    ⟨⟨hM.toGL, toGL_mem_upperUnitriangularGroup hM⟩, by
      intro i j hi hj
      rw [hM.coe_toGL]
      refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i hi
      · intro _
        refine Fin.addCases (fun j' hj ↦ ?_) (fun j' _ ↦ ?_) j hj
        · exfalso
          have : j'.val < t := j'.isLt
          simp only [Fin.val_castAdd] at hj
          omega
        · rw [mkBlockMatrix_castAdd_natAdd]; rfl
      · intro hi
        exfalso
        simp only [Fin.val_natAdd] at hi
        omega⟩
  invFun X :=
    let hA : (((X.1 : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F).submatrix
        (Fin.natAdd t) (Fin.natAdd t)).IsUpperUnitriangular :=
      (isUpperUnitriangular X.1).submatrix (strictMono_natAdd t s)
    let hB : (((X.1 : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F).submatrix
        (Fin.castAdd s) (Fin.castAdd s)).IsUpperUnitriangular :=
      (isUpperUnitriangular X.1).submatrix (strictMono_castAdd t s)
    (⟨hA.toGL, toGL_mem_upperUnitriangularGroup hA⟩,
      ⟨hB.toGL, toGL_mem_upperUnitriangularGroup hB⟩)
  left_inv g := by
    have hM := isUpperUnitriangular_mkBlockMatrix (isUpperUnitriangular g.2)
      (isUpperUnitriangular g.1) 0
    apply Prod.ext
    · apply UpperUnitriangularGroup.ext
      intro i j _
      have hA : ((hM.toGL : Matrix (Fin (t + s)) (Fin (t + s)) F).submatrix
          (Fin.natAdd t) (Fin.natAdd t)).IsUpperUnitriangular :=
        (isUpperUnitriangular ⟨hM.toGL, toGL_mem_upperUnitriangularGroup hM⟩).submatrix
          (strictMono_natAdd t s)
      change (hA.toGL : Matrix (Fin s) (Fin s) F) i j =
        ((g.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) i j
      rw [hA.coe_toGL, Matrix.submatrix_apply, hM.coe_toGL, mkBlockMatrix_natAdd_natAdd]
    · apply UpperUnitriangularGroup.ext
      intro i j _
      have hB : ((hM.toGL : Matrix (Fin (t + s)) (Fin (t + s)) F).submatrix
          (Fin.castAdd s) (Fin.castAdd s)).IsUpperUnitriangular :=
        (isUpperUnitriangular ⟨hM.toGL, toGL_mem_upperUnitriangularGroup hM⟩).submatrix
          (strictMono_castAdd t s)
      change (hB.toGL : Matrix (Fin t) (Fin t) F) i j =
        ((g.2 : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) i j
      rw [hB.coe_toGL, Matrix.submatrix_apply, hM.coe_toGL, mkBlockMatrix_castAdd_castAdd]
  right_inv X := by
    apply Subtype.ext
    apply UpperUnitriangularGroup.ext
    intro i j hij
    have hA : (((X.1 : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F).submatrix
        (Fin.natAdd t) (Fin.natAdd t)).IsUpperUnitriangular :=
      (isUpperUnitriangular X.1).submatrix (strictMono_natAdd t s)
    have hB : (((X.1 : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F).submatrix
        (Fin.castAdd s) (Fin.castAdd s)).IsUpperUnitriangular :=
      (isUpperUnitriangular X.1).submatrix (strictMono_castAdd t s)
    have hM := isUpperUnitriangular_mkBlockMatrix
      (isUpperUnitriangular ⟨hB.toGL, toGL_mem_upperUnitriangularGroup hB⟩)
      (isUpperUnitriangular ⟨hA.toGL, toGL_mem_upperUnitriangularGroup hA⟩) 0
    change (hM.toGL : Matrix (Fin (t + s)) (Fin (t + s)) F) i j =
      ((X.1 : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) i j
    rw [hM.coe_toGL]
    refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i hij
    · refine Fin.addCases (fun j' _ ↦ ?_) (fun j' _ ↦ ?_) j
      · rw [mkBlockMatrix_castAdd_castAdd]
        exact congrFun (congrFun hB.coe_toGL i') j'
      · rw [mkBlockMatrix_castAdd_natAdd]
        exact (X.2 (Fin.castAdd s i') (Fin.natAdd t j') (by simp [i'.isLt]) (by simp)).symm
    · refine Fin.addCases (fun j' hij ↦ ?_) (fun j' _ ↦ ?_) j
      · exfalso
        have hlt : (Fin.natAdd t i').val < (Fin.castAdd s j').val := hij
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hlt
        omega
      · rw [mkBlockMatrix_natAdd_natAdd]
        exact congrFun (congrFun hA.coe_toGL i') j'
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    have h1 := isUpperUnitriangular_mkBlockMatrix (isUpperUnitriangular g₁.2)
      (isUpperUnitriangular g₁.1) 0
    have h2 := isUpperUnitriangular_mkBlockMatrix (isUpperUnitriangular g₂.2)
      (isUpperUnitriangular g₂.1) 0
    have h12 := isUpperUnitriangular_mkBlockMatrix (isUpperUnitriangular (g₁ * g₂).2)
      (isUpperUnitriangular (g₁ * g₂).1) 0
    change (h12.toGL : Matrix (Fin (t + s)) (Fin (t + s)) F) =
      (h1.toGL : Matrix (Fin (t + s)) (Fin (t + s)) F) *
        (h2.toGL : Matrix (Fin (t + s)) (Fin (t + s)) F)
    rw [h12.coe_toGL, h1.coe_toGL, h2.coe_toGL, mkBlockMatrix_mul]
    simp

private lemma coe_blockComplementEquiv
    (A : upperUnitriangularGroup (Fin s) F) (B : upperUnitriangularGroup (Fin t) F) :
    (((blockComplementEquiv t s F (A, B) : upperUnitriangularGroup (Fin (t + s)) F) :
      GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) =
      mkBlockMatrix ((B : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) 0 0
        ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) := by
  have hM := isUpperUnitriangular_mkBlockMatrix (isUpperUnitriangular B)
    (isUpperUnitriangular A) 0
  exact hM.coe_toGL

/-- The top-left `t × t` block of `blockComplementEquiv t s F (A, B)` is `B`. -/
@[simp, grind =]
theorem blockComplementEquiv_apply_castAdd_castAdd
    (A : upperUnitriangularGroup (Fin s) F) (B : upperUnitriangularGroup (Fin t) F)
    (i j : Fin t) :
    (((blockComplementEquiv t s F (A, B) : upperUnitriangularGroup (Fin (t + s)) F) :
      GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F)
      (Fin.castAdd s i) (Fin.castAdd s j) =
      ((B : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) i j := by
  rw [coe_blockComplementEquiv, mkBlockMatrix_castAdd_castAdd]

/-- The bottom-right `s × s` block of `blockComplementEquiv t s F (A, B)` is `A`. -/
@[simp, grind =]
theorem blockComplementEquiv_apply_natAdd_natAdd
    (A : upperUnitriangularGroup (Fin s) F) (B : upperUnitriangularGroup (Fin t) F)
    (i j : Fin s) :
    (((blockComplementEquiv t s F (A, B) : upperUnitriangularGroup (Fin (t + s)) F) :
      GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F)
      (Fin.natAdd t i) (Fin.natAdd t j) =
      ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) i j := by
  rw [coe_blockComplementEquiv, mkBlockMatrix_natAdd_natAdd]

/-- The block subgroup `blockAbelianSubgroup t s F` is normal in `U_{t + s}(F)`. -/
instance instNormalBlockAbelianSubgroup : (blockAbelianSubgroup t s F).Normal := by
  constructor
  intro X hX g
  let C := ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F).submatrix
    (Fin.castAdd s) (Fin.natAdd t)
  have hX_eq : X = (blockAbelianEquiv t s F (Multiplicative.ofAdd C) : _) := by
    have := (blockAbelianEquiv t s F).apply_symm_apply ⟨X, hX⟩
    exact (congrArg Subtype.val this).symm
  let gMat := ((g : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F)
  let gInvMat := (((g⁻¹ : upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
    Matrix (Fin (t + s)) (Fin (t + s)) F)
  let B := gMat.submatrix (Fin.castAdd s) (Fin.castAdd s)
  let D := gMat.submatrix (Fin.castAdd s) (Fin.natAdd t)
  let A := gMat.submatrix (Fin.natAdd t) (Fin.natAdd t)
  let B' := gInvMat.submatrix (Fin.castAdd s) (Fin.castAdd s)
  let D' := gInvMat.submatrix (Fin.castAdd s) (Fin.natAdd t)
  let A' := gInvMat.submatrix (Fin.natAdd t) (Fin.natAdd t)
  have hg_low : gMat.submatrix (Fin.natAdd t) (Fin.castAdd s) = 0 := by
    ext i j
    exact isUpperTriangular g (by
      change (Fin.castAdd s j).val < (Fin.natAdd t i).val
      simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
  have hgi_low : gInvMat.submatrix (Fin.natAdd t) (Fin.castAdd s) = 0 := by
    ext i j
    exact isUpperTriangular g⁻¹ (by
      change (Fin.castAdd s j).val < (Fin.natAdd t i).val
      simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
  have hg_blk : gMat = mkBlockMatrix B D 0 A := by
    simpa [B, D, A, hg_low] using matrix_eq_mkBlockMatrix gMat
  have hgi_blk : gInvMat = mkBlockMatrix B' D' 0 A' := by
    simpa [B', D', A', hgi_low] using matrix_eq_mkBlockMatrix gInvMat
  have hgg : gMat * gInvMat = 1 := by
    change ((g : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) *
      (((g : GL (Fin (t + s)) F)⁻¹ : GL (Fin (t + s)) F) :
        Matrix (Fin (t + s)) (Fin (t + s)) F) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hBB' : B * B' = 1 := by
    ext i j
    have hij := congrFun (congrFun hgg (Fin.castAdd s i)) (Fin.castAdd s j)
    rw [hg_blk, hgi_blk, mkBlockMatrix_mul, mkBlockMatrix_castAdd_castAdd] at hij
    simpa [Matrix.one_apply] using hij
  have hAA' : A * A' = 1 := by
    ext i j
    have hij := congrFun (congrFun hgg (Fin.natAdd t i)) (Fin.natAdd t j)
    rw [hg_blk, hgi_blk, mkBlockMatrix_mul, mkBlockMatrix_natAdd_natAdd] at hij
    simpa [Matrix.one_apply] using hij
  have hBD : B * D' + D * A' = 0 := by
    ext i j
    have hij := congrFun (congrFun hgg (Fin.castAdd s i)) (Fin.natAdd t j)
    rw [hg_blk, hgi_blk, mkBlockMatrix_mul, mkBlockMatrix_castAdd_natAdd] at hij
    have hne : Fin.castAdd s i ≠ Fin.natAdd t j := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    simpa [Matrix.one_apply_ne hne] using hij
  have hconj_mat :
      (((g * X * g⁻¹ : upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
        Matrix (Fin (t + s)) (Fin (t + s)) F) =
      mkBlockMatrix 1 (B * C * A') 0 1 := by
    change gMat * ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) * gInvMat = _
    rw [hX_eq, coe_blockAbelianEquiv, hg_blk, hgi_blk, mkBlockMatrix_mul, mkBlockMatrix_mul]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hBB', hAA']
    congr 1
    calc
      B * D' + (B * C + D) * A'
          = B * D' + (B * C * A' + D * A') := by rw [Matrix.add_mul]
      _ = B * C * A' + (B * D' + D * A') := by
          rw [add_left_comm, ← add_assoc, add_comm (B * C * A') (B * D'), add_assoc]
      _ = B * C * A' := by rw [hBD, add_zero]
  rw [mem_blockAbelianSubgroup_iff]
  intro i j hij hnot
  rw [hconj_mat]
  refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i hij hnot
  · refine Fin.addCases (fun j' hij _ ↦ ?_) (fun j' _ hnot ↦ ?_) j
    · rw [mkBlockMatrix_castAdd_castAdd]
      exact Matrix.one_apply_ne (by intro h; subst h; exact lt_irrefl _ hij)
    · exfalso
      exact hnot ⟨by simp [i'.isLt], by simp⟩
  · refine Fin.addCases (fun j' _ _ ↦ ?_) (fun j' hij _ ↦ ?_) j
    · rw [mkBlockMatrix_natAdd_castAdd]; rfl
    · rw [mkBlockMatrix_natAdd_natAdd]
      exact Matrix.one_apply_ne (by intro h; subst h; exact lt_irrefl _ hij)

/-- `M_{t + s, t}` and `H_{t + s, t}` intersect trivially in `U_{t + s}(F)`. -/
theorem blockAbelianSubgroup_inf_blockComplementSubgroup :
    blockAbelianSubgroup t s F ⊓ blockComplementSubgroup t s F = ⊥ := by
  ext X
  simp only [Subgroup.mem_inf, mem_blockAbelianSubgroup_iff, mem_blockComplementSubgroup_iff,
    Subgroup.mem_bot]
  constructor
  · rintro ⟨hM, hH⟩
    apply UpperUnitriangularGroup.ext
    intro i j hij
    by_cases hblk : i.val < t ∧ t ≤ j.val
    · rw [hH i j hblk.1 hblk.2]
      exact (Matrix.one_apply_ne hij.ne).symm
    · rw [hM i j hij hblk]
      exact (Matrix.one_apply_ne hij.ne).symm
  · rintro rfl
    exact ⟨(blockAbelianSubgroup t s F).one_mem, (blockComplementSubgroup t s F).one_mem⟩

/-- `M_{t + s, t}` and `H_{t + s, t}` generate the whole group `U_{t + s}(F)`. -/
theorem blockAbelianSubgroup_sup_blockComplementSubgroup :
    blockAbelianSubgroup t s F ⊔ blockComplementSubgroup t s F = ⊤ := by
  ext X
  simp only [Subgroup.mem_top, iff_true]
  let XMat := ((X : GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F)
  let B := XMat.submatrix (Fin.castAdd s) (Fin.castAdd s)
  let D := XMat.submatrix (Fin.castAdd s) (Fin.natAdd t)
  let A := XMat.submatrix (Fin.natAdd t) (Fin.natAdd t)
  have hB : B.IsUpperUnitriangular := (isUpperUnitriangular X).submatrix (strictMono_castAdd t s)
  have hA : A.IsUpperUnitriangular := (isUpperUnitriangular X).submatrix (strictMono_natAdd t s)
  let gB : upperUnitriangularGroup (Fin t) F := ⟨hB.toGL, toGL_mem_upperUnitriangularGroup hB⟩
  let gA : upperUnitriangularGroup (Fin s) F := ⟨hA.toGL, toGL_mem_upperUnitriangularGroup hA⟩
  let h : blockComplementSubgroup t s F := blockComplementEquiv t s F (gA, gB)
  let C : Matrix (Fin t) (Fin s) F :=
    D * (((gA⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) : Matrix (Fin s) (Fin s) F)
  let m : blockAbelianSubgroup t s F := blockAbelianEquiv t s F (Multiplicative.ofAdd C)
  have hX_eq : X = (m : upperUnitriangularGroup (Fin (t + s)) F) * (h : _) := by
    apply Subtype.ext
    apply Units.ext
    change XMat =
      (((m : upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
        Matrix (Fin (t + s)) (Fin (t + s)) F) *
      (((h : upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
        Matrix (Fin (t + s)) (Fin (t + s)) F)
    rw [coe_blockAbelianEquiv, coe_blockComplementEquiv, mkBlockMatrix_mul]
    have hlow : XMat.submatrix (Fin.natAdd t) (Fin.castAdd s) = 0 := by
      ext i j
      exact isUpperTriangular X (by
        change (Fin.castAdd s j).val < (Fin.natAdd t i).val
        simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
    have hA_coe : ((gA : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) = A := hA.coe_toGL
    have hB_coe : ((gB : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) = B := hB.coe_toGL
    have hCA : C * A = D := by
      rw [← hA_coe]
      dsimp only [C]
      rw [Matrix.mul_assoc]
      have hinv :
          (((gA⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *
            ((gA : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) = 1 := by
        change (((gA : GL (Fin s) F)⁻¹ : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) *
          ((gA : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hinv, Matrix.mul_one]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hA_coe,
      hB_coe, hCA]
    simpa [B, D, A, hlow] using matrix_eq_mkBlockMatrix XMat
  rw [hX_eq]
  exact Subgroup.mul_mem_sup m.2 h.2

/-- **Conjugation action of `H_{t + s, t}` on `M_{t + s, t}`**: conjugating `[[I_t, C], [0, I_s]]`
by `diag(B, A)⁻¹` sends `C` to `B⁻¹ * C * A`. -/
theorem conjNormal_blockComplementEquiv_inv_blockAbelianEquiv
    (A : upperUnitriangularGroup (Fin s) F) (B : upperUnitriangularGroup (Fin t) F)
    (C : Matrix (Fin t) (Fin s) F) :
    MulAut.conjNormal ((blockComplementEquiv t s F (A, B) :
        upperUnitriangularGroup (Fin (t + s)) F)⁻¹)
      (blockAbelianEquiv t s F (Multiplicative.ofAdd C)) =
      blockAbelianEquiv t s F (Multiplicative.ofAdd
        ((((B⁻¹ : upperUnitriangularGroup (Fin t) F) : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) *
          C * ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F))) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  have hinv_eq :
      ((blockComplementEquiv t s F (A, B) : upperUnitriangularGroup (Fin (t + s)) F)⁻¹) =
        (blockComplementEquiv t s F (A⁻¹, B⁻¹) : upperUnitriangularGroup (Fin (t + s)) F) := by
    have h := map_inv (blockComplementEquiv t s F) (A, B)
    exact (congrArg Subtype.val h).symm
  have hinv_mat :
      ((((blockComplementEquiv t s F (A, B) : upperUnitriangularGroup (Fin (t + s)) F)⁻¹ :
          upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
          Matrix (Fin (t + s)) (Fin (t + s)) F) =
        mkBlockMatrix
          (((B⁻¹ : upperUnitriangularGroup (Fin t) F) : GL (Fin t) F) : Matrix (Fin t) (Fin t) F)
          0 0
          (((A⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
            Matrix (Fin s) (Fin s) F) := by
    rw [hinv_eq, coe_blockComplementEquiv]
  change ((((blockComplementEquiv t s F (A, B) : upperUnitriangularGroup (Fin (t + s)) F)⁻¹ :
      upperUnitriangularGroup (Fin (t + s)) F) : GL (Fin (t + s)) F) :
      Matrix (Fin (t + s)) (Fin (t + s)) F) *
    (((blockAbelianEquiv t s F (Multiplicative.ofAdd C) : upperUnitriangularGroup (Fin (t + s)) F) :
      GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) *
    (((blockComplementEquiv t s F (A, B) : upperUnitriangularGroup (Fin (t + s)) F) :
      GL (Fin (t + s)) F) : Matrix (Fin (t + s)) (Fin (t + s)) F) = _
  rw [hinv_mat, coe_blockAbelianEquiv, coe_blockComplementEquiv, coe_blockAbelianEquiv,
    mkBlockMatrix_mul, mkBlockMatrix_mul]
  simp

/-- Left-conjugation form of the action of `H_{t + s, t}` on `M_{t + s, t}`: conjugating
`[[I_t, C], [0, I_s]]` by `diag(B, A)` sends `C` to `B * C * A⁻¹`. -/
theorem conjNormal_blockComplementEquiv_blockAbelianEquiv
    (A : upperUnitriangularGroup (Fin s) F) (B : upperUnitriangularGroup (Fin t) F)
    (C : Matrix (Fin t) (Fin s) F) :
    MulAut.conjNormal (blockComplementEquiv t s F (A, B) :
        upperUnitriangularGroup (Fin (t + s)) F)
      (blockAbelianEquiv t s F (Multiplicative.ofAdd C)) =
      blockAbelianEquiv t s F (Multiplicative.ofAdd
        (((B : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) * C *
          (((A⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
            Matrix (Fin s) (Fin s) F))) := by
  have h := conjNormal_blockComplementEquiv_inv_blockAbelianEquiv t s F A⁻¹ B⁻¹ C
  have hinv :
      ((blockComplementEquiv t s F (A⁻¹, B⁻¹) : upperUnitriangularGroup (Fin (t + s)) F)⁻¹) =
        (blockComplementEquiv t s F (A, B) : upperUnitriangularGroup (Fin (t + s)) F) := by
    have hmap := map_inv (blockComplementEquiv t s F) (A⁻¹, B⁻¹)
    simpa using (congrArg Subtype.val hmap).symm
  simpa only [hinv, inv_inv] using h

end BlockDecomposition

/-! ### 3. Marjoram's Dual Action on `Hom(M_{t + s, t}, ℂˣ)` -/

section FiniteFieldHelpers

private lemma ringChar_prime (F : Type*) [Field F] [Finite F] : Nat.Prime (ringChar F) :=
  CharP.char_is_prime F (ringChar F)

private lemma ringChar_ne_zero (F : Type*) [Field F] [Finite F] : ringChar F ≠ 0 :=
  (ringChar_prime F).ne_zero

end FiniteFieldHelpers

section DualAction

variable {t s : ℕ} {F : Type*} [Field F] [Fintype F]

/-- The additive character `a ↦ ω ^ a.val` on `ZMod (ringChar F)` valued in `ℂˣ`, induced by a
primitive `(ringChar F)`-th root of unity `ω : ℂ`. -/
private noncomputable def zmodUnitChar {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F)) :
    AddChar (ZMod (ringChar F)) ℂˣ :=
  let _ : NeZero (ringChar F) := ⟨ringChar_ne_zero F⟩
  let u : ℂˣ := Units.mk0 ω (hω.ne_zero (ringChar_ne_zero F))
  have hu : u ^ ringChar F = 1 := Units.ext (by simp [u, hω.pow_eq_one])
  AddChar.zmodChar (ringChar F) hu

private lemma coe_zmodUnitChar_apply {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (a : ZMod (ringChar F)) :
    (zmodUnitChar (F := F) hω a : ℂ) = ω ^ a.val := by
  let _ : NeZero (ringChar F) := ⟨ringChar_ne_zero F⟩
  simp [zmodUnitChar, AddChar.zmodChar_apply]

private lemma zmodUnitChar_eq_one_iff {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (a : ZMod (ringChar F)) :
    zmodUnitChar (F := F) hω a = 1 ↔ a = 0 := by
  let _ : NeZero (ringChar F) := ⟨ringChar_ne_zero F⟩
  have hprim := AddChar.zmodChar_primitive_of_primitive_root (ringChar F) hω
  rw [← Units.val_inj, coe_zmodUnitChar_apply, Units.val_one]
  exact hprim.zmod_char_eq_one_iff (ringChar F) a

/-- **Marjoram's linear character `λ_D`** of `M_{t + s, t} = blockAbelianSubgroup t s F`
associated to an `s × t` matrix `D` over a finite field `F` and a primitive `(ringChar F)`-th root
of unity `ω : ℂ`: it maps `[[I_t, C], [0, I_s]]` to `ω ^ (Tr_{F / F_p}(tr(D * C)))`. -/
noncomputable def traceChar {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (D : Matrix (Fin s) (Fin t) F) : blockAbelianSubgroup t s F →* ℂˣ :=
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  { toFun X :=
      zmodUnitChar (F := F) hω
        (Algebra.trace (ZMod (ringChar F)) F
          (Matrix.trace (D * Multiplicative.toAdd ((blockAbelianEquiv t s F).symm X))))
    map_one' := by
      simp [AddChar.map_zero_eq_one]
    map_mul' X Y := by
      simp only [map_mul, toAdd_mul, Matrix.mul_add, Matrix.trace_add, map_add,
        AddChar.map_add_eq_mul] }

/-- Explicit evaluation of `traceChar hω D` on `blockAbelianEquiv t s F (Multiplicative.ofAdd C)`
coerced to `ℂ`. -/
theorem coe_traceChar_blockAbelianEquiv {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (D : Matrix (Fin s) (Fin t) F) (C : Matrix (Fin t) (Fin s) F) :
    let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
    (traceChar (t := t) (s := s) hω D (blockAbelianEquiv t s F (Multiplicative.ofAdd C)) : ℂ) =
      ω ^ (Algebra.trace (ZMod (ringChar F)) F (Matrix.trace (D * C))).val := by
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  change (zmodUnitChar (F := F) hω
      (Algebra.trace (ZMod (ringChar F)) F
        (Matrix.trace (D * Multiplicative.toAdd ((blockAbelianEquiv t s F).symm
          (blockAbelianEquiv t s F (Multiplicative.ofAdd C)))))) : ℂ) = _
  rw [(blockAbelianEquiv t s F).symm_apply_apply, toAdd_ofAdd, coe_zmodUnitChar_apply]

/-- `traceChar hω` is multiplicative in `D` (from the additive group of `s × t` matrices). -/
theorem traceChar_add {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (D₁ D₂ : Matrix (Fin s) (Fin t) F) :
    traceChar (t := t) (s := s) hω (D₁ + D₂) =
      traceChar (t := t) (s := s) hω D₁ * traceChar (t := t) (s := s) hω D₂ := by
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  apply MonoidHom.ext
  intro X
  change zmodUnitChar (F := F) hω
      (Algebra.trace (ZMod (ringChar F)) F
        (Matrix.trace ((D₁ + D₂) * Multiplicative.toAdd ((blockAbelianEquiv t s F).symm X)))) =
    zmodUnitChar (F := F) hω
      (Algebra.trace (ZMod (ringChar F)) F
        (Matrix.trace (D₁ * Multiplicative.toAdd ((blockAbelianEquiv t s F).symm X)))) *
    zmodUnitChar (F := F) hω
      (Algebra.trace (ZMod (ringChar F)) F
        (Matrix.trace (D₂ * Multiplicative.toAdd ((blockAbelianEquiv t s F).symm X))))
  rw [Matrix.add_mul, Matrix.trace_add, map_add, AddChar.map_add_eq_mul]

/-- The zero matrix maps to the trivial character under `traceChar`. -/
@[simp, grind =]
theorem traceChar_zero {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F)) :
    traceChar (t := t) (s := s) hω (0 : Matrix (Fin s) (Fin t) F) = 1 := by
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  apply MonoidHom.ext
  intro X
  change zmodUnitChar (F := F) hω
      (Algebra.trace (ZMod (ringChar F)) F
        (Matrix.trace (0 * Multiplicative.toAdd ((blockAbelianEquiv t s F).symm X)))) = 1
  simp [AddChar.map_zero_eq_one]

/-- **Marjoram's dual isomorphism**: for a finite field `F` and a primitive `(ringChar F)`-th root
of unity `ω : ℂ`, `D ↦ traceChar hω D` is a group isomorphism from
`Multiplicative (Matrix (Fin s) (Fin t) F)` onto the character group
`blockAbelianSubgroup t s F →* ℂˣ`. -/
noncomputable def traceCharEquiv {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F)) :
    Multiplicative (Matrix (Fin s) (Fin t) F) ≃* (blockAbelianSubgroup t s F →* ℂˣ) := by
  let φ : Multiplicative (Matrix (Fin s) (Fin t) F) →* (blockAbelianSubgroup t s F →* ℂˣ) :=
    { toFun D := traceChar (t := t) (s := s) hω (Multiplicative.toAdd D)
      map_one' := traceChar_zero hω
      map_mul' D₁ D₂ := by
        rw [toAdd_mul]
        exact traceChar_add hω (Multiplicative.toAdd D₁) (Multiplicative.toAdd D₂) }
  have hinj : Function.Injective φ := by
    let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
    rw [injective_iff_map_eq_one]
    intro D hD
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd D = 0
    ext i j
    by_contra hne
    obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F hne
    have hX := DFunLike.congr_fun hD (blockAbelianEquiv t s F (Multiplicative.ofAdd
      (Matrix.single j i a)))
    change zmodUnitChar (F := F) hω
        (Algebra.trace (ZMod (ringChar F)) F
          (Matrix.trace (Multiplicative.toAdd D *
            Multiplicative.toAdd ((blockAbelianEquiv t s F).symm
              (blockAbelianEquiv t s F (Multiplicative.ofAdd (Matrix.single j i a))))))) = 1 at hX
    rw [(blockAbelianEquiv t s F).symm_apply_apply, toAdd_ofAdd] at hX
    have htr : Matrix.trace (Multiplicative.toAdd D * Matrix.single j i a) =
        Multiplicative.toAdd D i j * a := by
      change ∑ k : Fin s, (Multiplicative.toAdd D * Matrix.single j i a) k k = _
      rw [Finset.sum_eq_single i]
      · rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [Matrix.single]
        · intro k _ hkj
          simp [Matrix.single, hkj.symm]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      · intro k _ hki
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [Matrix.single, hki.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [htr, zmodUnitChar_eq_one_iff hω] at hX
    exact ha hX
  have hcard :
      Nat.card (Multiplicative (Matrix (Fin s) (Fin t) F)) =
        Nat.card (blockAbelianSubgroup t s F →* ℂˣ) := by
    have hM_card : Nat.card (blockAbelianSubgroup t s F) =
        Nat.card (Multiplicative (Matrix (Fin s) (Fin t) F)) := by
      rw [← Nat.card_congr (blockAbelianEquiv t s F).toEquiv,
        Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      change Fintype.card (Fin t → Fin s → F) = Fintype.card (Fin s → Fin t → F)
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul, mul_comm]
    have hAb : Nat.card (Group.Abelianization (blockAbelianSubgroup t s F)) =
        Nat.card (blockAbelianSubgroup t s F) := by
      have hcomm : commutator (blockAbelianSubgroup t s F) = ⊥ :=
        Subgroup.commutator_eq_bot_iff_le_centralizer.mpr fun x _ y _ ↦ mul_comm' y x
      have e : Group.Abelianization (blockAbelianSubgroup t s F) ≃* blockAbelianSubgroup t s F :=
        (QuotientGroup.quotientMulEquivOfEq hcomm).trans QuotientGroup.quotientBot
      exact Nat.card_congr e.toEquiv
    rw [TauCeti.card_monoidHom_units_eq_card_abelianization, hAb, hM_card]
  have _ : Finite (Multiplicative (Matrix (Fin s) (Fin t) F)) :=
    Finite.of_equiv _ Multiplicative.ofAdd
  have _ : Finite (blockAbelianSubgroup t s F →* ℂˣ) := by
    have hpos : 0 < Nat.card (blockAbelianSubgroup t s F →* ℂˣ) := by
      rw [← hcard]
      exact Nat.card_pos
    exact Nat.finite_of_card_ne_zero hpos.ne'
  have hbij : Function.Bijective φ := by
    let _ := Fintype.ofFinite (Multiplicative (Matrix (Fin s) (Fin t) F))
    let _ := Fintype.ofFinite (blockAbelianSubgroup t s F →* ℂˣ)
    have hfc :
        Fintype.card (Multiplicative (Matrix (Fin s) (Fin t) F)) =
          Fintype.card (blockAbelianSubgroup t s F →* ℂˣ) := by
      simpa only [Nat.card_eq_fintype_card] using hcard
    exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hfc⟩
  exact MulEquiv.ofBijective φ hbij

/-- Evaluating `traceCharEquiv hω` on `Multiplicative.ofAdd D` gives `traceChar hω D`. -/
@[simp, grind =]
theorem traceCharEquiv_apply {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (D : Matrix (Fin s) (Fin t) F) :
    traceCharEquiv (t := t) (s := s) hω (Multiplicative.ofAdd D) = traceChar hω D := by
  rfl

/-- **Dual conjugation action**: for `(A, B) ∈ U_s(F) × U_t(F)`, `D ∈ F^{s × t}`, and
`X ∈ M_{t + s, t}`, `λ_D(diag(B, A) * X * diag(B, A)⁻¹) = λ_{A⁻¹ * D * B}(X)`. -/
theorem traceChar_conjNormal {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (A : upperUnitriangularGroup (Fin s) F) (B : upperUnitriangularGroup (Fin t) F)
    (D : Matrix (Fin s) (Fin t) F) (X : blockAbelianSubgroup t s F) :
    traceChar hω D
        (MulAut.conjNormal (blockComplementEquiv t s F (A, B) :
          upperUnitriangularGroup (Fin (t + s)) F) X) =
      traceChar hω (unitriangularAct (A, B) D) X := by
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  obtain ⟨C, rfl⟩ := (blockAbelianEquiv t s F).surjective X
  obtain ⟨C, rfl⟩ := Multiplicative.ofAdd.surjective C
  apply Units.ext
  rw [conjNormal_blockComplementEquiv_blockAbelianEquiv,
    coe_traceChar_blockAbelianEquiv, coe_traceChar_blockAbelianEquiv]
  congr 2
  rw [unitriangularAct_def]
  have htr :
      Matrix.trace
          (D * (((B : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) * C *
            (((A⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
              Matrix (Fin s) (Fin s) F))) =
        Matrix.trace
          ((((A⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
              Matrix (Fin s) (Fin s) F) *
            D * ((B : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) * C) := by
    calc
      Matrix.trace
          (D * (((B : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) * C *
            (((A⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
              Matrix (Fin s) (Fin s) F)))
          = Matrix.trace
              ((D * ((B : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) * C) *
                (((A⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
                  Matrix (Fin s) (Fin s) F)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace
            ((((A⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
                Matrix (Fin s) (Fin s) F) *
              (D * ((B : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) * C)) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace
            ((((A⁻¹ : upperUnitriangularGroup (Fin s) F) : GL (Fin s) F) :
                Matrix (Fin s) (Fin s) F) *
              D * ((B : GL (Fin t) F) : Matrix (Fin t) (Fin t) F) * C) := by
            simp only [Matrix.mul_assoc]
  rw [htr]

/-- Inverse-conjugation form of `traceChar_conjNormal`:
`λ_D(diag(B, A)⁻¹ * X * diag(B, A)) = λ_{A * D * B⁻¹}(X)`. -/
theorem traceChar_conjNormal_inv {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (A : upperUnitriangularGroup (Fin s) F) (B : upperUnitriangularGroup (Fin t) F)
    (D : Matrix (Fin s) (Fin t) F) (X : blockAbelianSubgroup t s F) :
    traceChar hω D
        (MulAut.conjNormal ((blockComplementEquiv t s F (A, B) :
          upperUnitriangularGroup (Fin (t + s)) F)⁻¹) X) =
      traceChar hω (unitriangularAct (A⁻¹, B⁻¹) D) X := by
  have hinv :
      ((blockComplementEquiv t s F (A, B) : upperUnitriangularGroup (Fin (t + s)) F)⁻¹) =
        (blockComplementEquiv t s F (A⁻¹, B⁻¹) : upperUnitriangularGroup (Fin (t + s)) F) := by
    have hmap := map_inv (blockComplementEquiv t s F) (A, B)
    exact (congrArg Subtype.val hmap).symm
  rw [hinv]
  exact traceChar_conjNormal hω A⁻¹ B⁻¹ D X

/-- An element `blockComplementEquiv t s F g` stabilizes `traceChar hω D` in `H_{t + s, t}` if and
only if `g ∈ unitriangularStabilizer D`. -/
theorem blockComplementEquiv_mem_linearCharStabilizer_iff {ω : ℂ}
    (hω : IsPrimitiveRoot ω (ringChar F)) (D : Matrix (Fin s) (Fin t) F)
    (g : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin t) F) :
    blockComplementEquiv t s F g ∈
        linearCharStabilizer (blockComplementSubgroup t s F) (traceChar hω D) ↔
      g ∈ unitriangularStabilizer D := by
  rcases g with ⟨A, B⟩
  rw [mem_linearCharStabilizer_iff, mem_unitriangularStabilizer_iff]
  constructor
  · intro h
    have hchar : traceChar hω (unitriangularAct (A⁻¹, B⁻¹) D) = traceChar hω D := by
      apply MonoidHom.ext
      intro X
      rw [← traceChar_conjNormal_inv hω A B D X]
      exact h X
    have hact_inv : unitriangularAct (A⁻¹, B⁻¹) D = D := by
      have hinj := (traceCharEquiv (t := t) (s := s) hω).injective
      have h' : traceCharEquiv (t := t) (s := s) hω
          (Multiplicative.ofAdd (unitriangularAct (A⁻¹, B⁻¹) D)) =
          traceCharEquiv (t := t) (s := s) hω (Multiplicative.ofAdd D) := hchar
      exact Multiplicative.ofAdd.injective (hinj h')
    calc
      unitriangularAct (A, B) D
          = unitriangularAct (A, B) (unitriangularAct (A⁻¹, B⁻¹) D) := by rw [hact_inv]
      _ = unitriangularAct ((A⁻¹, B⁻¹) * (A, B)) D := (unitriangularAct_mul _ _ _).symm
      _ = D := by
          have h1 : (A⁻¹, B⁻¹) * (A, B) = 1 := Prod.ext (inv_mul_cancel A) (inv_mul_cancel B)
          rw [h1, unitriangularAct_one]
  · intro h X
    rw [traceChar_conjNormal_inv hω A B D X]
    have hact_inv : unitriangularAct (A⁻¹, B⁻¹) D = D := by
      calc
        unitriangularAct (A⁻¹, B⁻¹) D
            = unitriangularAct (A⁻¹, B⁻¹) (unitriangularAct (A, B) D) := by rw [h]
        _ = unitriangularAct ((A, B) * (A⁻¹, B⁻¹)) D := (unitriangularAct_mul _ _ _).symm
        _ = D := by
            have h1 : (A, B) * (A⁻¹, B⁻¹) = 1 := Prod.ext (mul_inv_cancel A) (mul_inv_cancel B)
            rw [h1, unitriangularAct_one]
    rw [hact_inv]

/-- Group isomorphism identifying the stabilizer in `H_{t + s, t}` of `traceChar hω D` with
`unitriangularStabilizer D ≤ U_s(F) × U_t(F)`. -/
noncomputable def linearCharStabilizerTraceCharEquiv {ω : ℂ}
    (hω : IsPrimitiveRoot ω (ringChar F)) (D : Matrix (Fin s) (Fin t) F) :
    linearCharStabilizer (blockComplementSubgroup t s F) (traceChar hω D) ≃*
      unitriangularStabilizer D := by
  let e := (blockComplementEquiv t s F).symm
  have hmap :
      (linearCharStabilizer (blockComplementSubgroup t s F) (traceChar hω D)).map
        e.toMonoidHom = unitriangularStabilizer D := by
    ext g
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨h, hh, rfl⟩
      have hh' : blockComplementEquiv t s F (e h) ∈
          linearCharStabilizer (blockComplementSubgroup t s F) (traceChar hω D) := by
        simpa [e] using hh
      exact (blockComplementEquiv_mem_linearCharStabilizer_iff hω D (e h)).mp hh'
    · intro hg
      exact ⟨blockComplementEquiv t s F g,
        (blockComplementEquiv_mem_linearCharStabilizer_iff hω D g).mpr hg,
        (blockComplementEquiv t s F).symm_apply_apply g⟩
  exact (e.subgroupMap _).trans (MulEquiv.subgroupCongr hmap)

/-- The index of the stabilizer of `traceChar hω D` in `H_{t + s, t}` equals the index of
`unitriangularStabilizer D` in `U_s(F) × U_t(F)`. -/
theorem index_linearCharStabilizer_traceChar {ω : ℂ} (hω : IsPrimitiveRoot ω (ringChar F))
    (D : Matrix (Fin s) (Fin t) F) :
    (linearCharStabilizer (blockComplementSubgroup t s F) (traceChar hω D)).index =
      (unitriangularStabilizer D).index := by
  let e := blockComplementEquiv t s F
  have hcomap :
      (linearCharStabilizer (blockComplementSubgroup t s F) (traceChar hω D)).comap
        e.toMonoidHom = unitriangularStabilizer D := by
    ext g
    exact blockComplementEquiv_mem_linearCharStabilizer_iff hω D g
  rw [← hcomap, Subgroup.index_comap_of_surjective _ e.surjective]

end DualAction

/-! ### 4. Quasimonomial Representatives and the Character-Degree Reduction Formula -/

section CharacterDegreeReduction

/-- The finite set `Ω_{s, t}` of all quasimonomial `s × t` matrices over a finite type `F` with
`0`. -/
noncomputable def quasimonomialFinset (s t : ℕ) (F : Type*) [Fintype F] [Zero F] :
    Finset (Matrix (Fin s) (Fin t) F) :=
  @Finset.filter (Matrix (Fin s) (Fin t) F) IsQuasimonomial (Classical.decPred _)
    Finset.univ

/-- Defining formula for `quasimonomialFinset`. -/
theorem quasimonomialFinset_def (s t : ℕ) (F : Type*) [Fintype F] [Zero F] :
    quasimonomialFinset s t F =
      @Finset.filter (Matrix (Fin s) (Fin t) F) IsQuasimonomial (Classical.decPred _)
        Finset.univ := by
  rfl

/-- A matrix `T` belongs to `quasimonomialFinset s t F` if and only if `IsQuasimonomial T`. -/
@[simp, grind =]
theorem mem_quasimonomialFinset_iff {s t : ℕ} {F : Type*} [Fintype F] [Zero F]
    {T : Matrix (Fin s) (Fin t) F} :
    T ∈ quasimonomialFinset s t F ↔ IsQuasimonomial T := by
  classical
  simp [quasimonomialFinset]

/-- **Character-degree reduction formula for `U_{t + s}(F)`**: over any finite field `F`, for every
`t s k : ℕ`,
$$
N_k(U_{t + s}(F)) = \sum_{T \in \Omega_{s, t}}
  \begin{cases}
    N_{k / [U_s \times U_t : H_T]}(H_T) & \text{if } [U_s \times U_t : H_T] \mid k, \\
    0 & \text{otherwise},
  \end{cases}
$$
where `H_T = unitriangularStabilizer T`. -/
theorem numIrredCharOfDegree_upperUnitriangularGroup_add_eq_sum
    {F : Type*} [Field F] [Fintype F] (t s k : ℕ) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin (t + s)) F) k =
      ∑ T ∈ quasimonomialFinset s t F,
        if (unitriangularStabilizer T).index ∣ k then
          numIrredCharOfDegree (unitriangularStabilizer T)
            (k / (unitriangularStabilizer T).index)
        else 0 := by
  classical
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (ringChar F : ℂ))
  have hω : IsPrimitiveRoot ω (ringChar F) :=
    Complex.isPrimitiveRoot_exp (ringChar F) (ringChar_ne_zero F)
  let Ω : Finset (blockAbelianSubgroup t s F →* ℂˣ) :=
    (quasimonomialFinset s t F).image (traceChar (t := t) (s := s) hω)
  have htrace_inj : Function.Injective (traceChar (t := t) (s := s) hω) := fun D₁ D₂ h ↦
    Multiplicative.ofAdd.injective ((traceCharEquiv (t := t) (s := s) hω).injective h)
  have hΩ : ∀ χ : blockAbelianSubgroup t s F →* ℂˣ,
      ∃! μ ∈ Ω, ∃ h : blockComplementSubgroup t s F, ∀ n : blockAbelianSubgroup t s F,
        χ n = μ (MulAut.conjNormal (h : upperUnitriangularGroup (Fin (t + s)) F)⁻¹ n) := by
    intro χ
    let D : Matrix (Fin s) (Fin t) F :=
      Multiplicative.toAdd ((traceCharEquiv (t := t) (s := s) hω).symm χ)
    have hχ : χ = traceChar hω D := by
      have h := (traceCharEquiv (t := t) (s := s) hω).apply_symm_apply χ
      have hof : Multiplicative.ofAdd D = (traceCharEquiv (t := t) (s := s) hω).symm χ :=
        ofAdd_toAdd _
      rw [← traceCharEquiv_apply hω D, hof, h]
    obtain ⟨T, ⟨hT_qm, hT_orb⟩, hT_uniq⟩ :=
      existsUnique_isQuasimonomial_mem_unitriangularOrbit D
    obtain ⟨⟨A, B⟩, hAB⟩ := mem_unitriangularOrbit_iff.mp (mem_unitriangularOrbit_symm hT_orb)
    refine ⟨traceChar hω T,
      ⟨Finset.mem_image_of_mem _ (mem_quasimonomialFinset_iff.mpr hT_qm),
        blockComplementEquiv t s F (A⁻¹, B⁻¹), fun n ↦ ?_⟩, ?_⟩
    · rw [hχ, traceChar_conjNormal_inv hω A⁻¹ B⁻¹ T n, inv_inv, inv_inv, hAB]
    · rintro μ ⟨hμΩ, h, hh⟩
      obtain ⟨T', hT'mem, rfl⟩ := Finset.mem_image.mp hμΩ
      have hT'_qm : IsQuasimonomial T' := mem_quasimonomialFinset_iff.mp hT'mem
      obtain ⟨⟨A', B'⟩, rfl⟩ := (blockComplementEquiv t s F).surjective h
      have hchar_eq : traceChar hω D = traceChar hω (unitriangularAct (A'⁻¹, B'⁻¹) T') := by
        apply MonoidHom.ext
        intro n
        rw [← hχ, hh n, traceChar_conjNormal_inv hω A' B' T' n]
      have hDeq : D = unitriangularAct (A'⁻¹, B'⁻¹) T' := htrace_inj hchar_eq
      have hT'_orb : T' ∈ unitriangularOrbit D :=
        mem_unitriangularOrbit_symm (mem_unitriangularOrbit_iff.mpr ⟨(A'⁻¹, B'⁻¹), hDeq.symm⟩)
      exact congrArg (traceChar hω) (hT_uniq T' ⟨hT'_qm, hT'_orb⟩)
  have hmain := numIrredCharOfDegree_eq_sum_of_abelian_normal_complement
    (G := upperUnitriangularGroup (Fin (t + s)) F)
    (N := blockAbelianSubgroup t s F)
    (H := blockComplementSubgroup t s F)
    (blockAbelianSubgroup_inf_blockComplementSubgroup t s F)
    (blockAbelianSubgroup_sup_blockComplementSubgroup t s F) Ω hΩ k
  rw [hmain, Finset.sum_image (fun _ _ _ _ h ↦ htrace_inj h)]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [index_linearCharStabilizer_traceChar hω T]
  split_ifs with hdvd
  · exact numIrredCharOfDegree_congr (linearCharStabilizerTraceCharEquiv hω T) _
  · rfl

/-- Orbit-cardinality form of the character-degree reduction formula for `U_{t + s}(F)`: replaces
the stabilizer index `(unitriangularStabilizer T).index` by `Nat.card (unitriangularOrbit T)`. -/
theorem numIrredCharOfDegree_upperUnitriangularGroup_add_eq_sum_orbit
    {F : Type*} [Field F] [Fintype F] (t s k : ℕ) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin (t + s)) F) k =
      ∑ T ∈ quasimonomialFinset s t F,
        if Nat.card (unitriangularOrbit T) ∣ k then
          numIrredCharOfDegree (unitriangularStabilizer T)
            (k / Nat.card (unitriangularOrbit T))
        else 0 := by
  rw [numIrredCharOfDegree_upperUnitriangularGroup_add_eq_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [card_unitriangularOrbit_eq_index]

/-- **Character-degree reduction formula for `U_n(F)`**: for any finite field `F` and integers
`t ≤ n`,
$$
N_k(U_n(F)) = \sum_{T \in \Omega_{n - t, t}}
  \begin{cases}
    N_{k / [U_{n - t} \times U_t : H_T]}(H_T) & \text{if } [U_{n - t} \times U_t : H_T] \mid k, \\
    0 & \text{otherwise},
  \end{cases}
$$
where `H_T = unitriangularStabilizer T`. -/
theorem numIrredCharOfDegree_upperUnitriangularGroup_eq_sum
    {F : Type*} [Field F] [Fintype F] {n t : ℕ} (ht : t ≤ n) (k : ℕ) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) k =
      ∑ T ∈ quasimonomialFinset (n - t) t F,
        if (unitriangularStabilizer T).index ∣ k then
          numIrredCharOfDegree (unitriangularStabilizer T)
            (k / (unitriangularStabilizer T).index)
        else 0 := by
  let e : upperUnitriangularGroup (Fin n) F ≃* upperUnitriangularGroup (Fin (t + (n - t))) F :=
    (Fin.castOrderIso (Nat.add_sub_of_le ht).symm).reindexUpperUnitriangularGroup F
  rw [numIrredCharOfDegree_congr e k,
    numIrredCharOfDegree_upperUnitriangularGroup_add_eq_sum]

/-- Orbit-cardinality form of the character-degree reduction formula for `U_n(F)` with `t ≤ n`. -/
theorem numIrredCharOfDegree_upperUnitriangularGroup_eq_sum_orbit
    {F : Type*} [Field F] [Fintype F] {n t : ℕ} (ht : t ≤ n) (k : ℕ) :
    numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) k =
      ∑ T ∈ quasimonomialFinset (n - t) t F,
        if Nat.card (unitriangularOrbit T) ∣ k then
          numIrredCharOfDegree (unitriangularStabilizer T)
            (k / Nat.card (unitriangularOrbit T))
        else 0 := by
  rw [numIrredCharOfDegree_upperUnitriangularGroup_eq_sum ht k]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [card_unitriangularOrbit_eq_index]

end CharacterDegreeReduction

end Papers.arxiv_2201_07071
