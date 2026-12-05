module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdon E. Choque-Rivero, Monika Winklmeier,
   "Explicit relation between two resolvent matrices of the truncated Hausdorff matrix moment
   problem", arXiv:2210.00374, https://arxiv.org/abs/2210.00374. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2210_00374.Shifts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Block Hankel Matrices, Moment Sequences, and Schur Factorizations

Block Hankel matrices, moment sequences, and Schur complements for
`arXiv:2210.00374` (Section 1 and Section 2.2).

## Main declarations

- `Papers.arxiv_2210_00374.momentSeq` (`s_k^{(r)}`, `r = 1..4`)
- `Papers.arxiv_2210_00374.hankelMat` (`H_{r,j}`), `shiftedHankelMat` (`\widetilde H_{r,j}`)
- `Papers.arxiv_2210_00374.hankelBorderCol` (`Y_{r,j}`), `hankelSchur` (`\widehat H_{r,j}`),
  `sigmaMat` (`\Sigma_{r,j}`)
- `Papers.arxiv_2210_00374.IsHausdorffPosDefEven`, `IsHausdorffPosDefOdd`
- Schur factorization (`eq:SchurFacH`–`eq:lastcolumn`, `eqA01`) and hereditary positive
  definiteness.

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Section 1
  - Section 2.2 (–)
  - Section 3

## Formalization Notes

- None.
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2210_00374

section IndexEquivs

/-- Canonical equivalence splitting `Fin (j + 2)` into leading `Fin (j + 1)` and last index
`Unit`. -/
def splitLastEquiv (j : ℕ) : Fin (j + 2) ≃ Fin (j + 1) ⊕ Unit where
  toFun k :=
    if hk : (k : ℕ) < j + 1 then Sum.inl ⟨k, hk⟩ else Sum.inr ()
  invFun
    | Sum.inl k => k.castSucc
    | Sum.inr () => Fin.last (j + 1)
  left_inv k := by
    by_cases hk : (k : ℕ) < j + 1
    · simp [hk]
    · have hk' : (k : ℕ) = j + 1 := by omega
      simp [Fin.ext_iff, hk']
  right_inv
    | Sum.inl k => by simp [k.isLt]
    | Sum.inr () => by simp

@[simp]
theorem splitLastEquiv_symm_inl (j : ℕ) (k : Fin (j + 1)) :
    (splitLastEquiv j).symm (Sum.inl k) = k.castSucc := rfl

@[simp]
theorem splitLastEquiv_symm_inr (j : ℕ) :
    (splitLastEquiv j).symm (Sum.inr ()) = Fin.last (j + 1) := rfl

/-- Block-matrix equivalence splitting `Fin (j + 2) × Fin q` into `(Fin (j + 1) × Fin q) ⊕ Fin q`
(the top-left `(j + 1) × (j + 1)` block and the trailing `q`-block). -/
def splitLastBlockEquiv (j q : ℕ) :
    Fin (j + 2) × Fin q ≃ (Fin (j + 1) × Fin q) ⊕ Fin q :=
  ((splitLastEquiv j).prodCongr (Equiv.refl (Fin q))).trans
    ((Equiv.sumProdDistrib (Fin (j + 1)) Unit (Fin q)).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.punitProd (Fin q))))

@[simp]
theorem splitLastBlockEquiv_symm_inl (j q : ℕ) (k : Fin (j + 1)) (i : Fin q) :
    (splitLastBlockEquiv j q).symm (Sum.inl (k, i)) = (k.castSucc, i) := rfl

@[simp]
theorem splitLastBlockEquiv_symm_inr (j q : ℕ) (i : Fin q) :
    (splitLastBlockEquiv j q).symm (Sum.inr i) = (Fin.last (j + 1), i) := rfl

end IndexEquivs

section MomentSequences

/-- Index tag for the four associated moment sequences `s^{(r)}` (`r = 1, 2, 3, 4`). -/
inductive MomentKind : Type
  | one
  | two
  | three
  | four
  deriving DecidableEq, Repr

/-- Associated Hausdorff moment sequences `s_k^{(r)}` on `[a, b]` (`r = 1, 2, 3, 4`):
- `s_k^{(1)} = s_k`
- `s_k^{(2)} = -ab s_k + (a + b) s_{k+1} - s_{k+2}`
- `s_k^{(3)} = b s_k - s_{k+1}`
- `s_k^{(4)} = -a s_k + s_{k+1}`. -/
def momentSeq {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    MomentKind → ℕ → Matrix (Fin q) (Fin q) ℂ
  | .one, k => s k
  | .two, k => (-((a * b : ℝ) : ℂ)) • s k + (((a + b : ℝ) : ℂ)) • s (k + 1) - s (k + 2)
  | .three, k => (b : ℂ) • s k - s (k + 1)
  | .four, k => (-((a : ℝ) : ℂ)) • s k + s (k + 1)

@[simp]
theorem momentSeq_one {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (k : ℕ) :
    momentSeq a b s .one k = s k := rfl

@[simp]
theorem momentSeq_two {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (k : ℕ) :
    momentSeq a b s .two k =
      (-((a * b : ℝ) : ℂ)) • s k + (((a + b : ℝ) : ℂ)) • s (k + 1) - s (k + 2) := rfl

@[simp]
theorem momentSeq_three {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (k : ℕ) :
    momentSeq a b s .three k = (b : ℂ) • s k - s (k + 1) := rfl

@[simp]
theorem momentSeq_four {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (k : ℕ) :
    momentSeq a b s .four k = (-((a : ℝ) : ℂ)) • s k + s (k + 1) := rfl

theorem momentSeq_two_eq_three {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (k : ℕ) :
    momentSeq a b s .two k =
      (-((a : ℝ) : ℂ)) • momentSeq a b s .three k + momentSeq a b s .three (k + 1) := by
  ext i j
  simp only [momentSeq_two, momentSeq_three, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  push_cast
  ring

theorem momentSeq_two_eq_four {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (k : ℕ) :
    momentSeq a b s .two k =
      (b : ℂ) • momentSeq a b s .four k - momentSeq a b s .four (k + 1) := by
  ext i j
  simp only [momentSeq_two, momentSeq_four, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  push_cast
  ring

theorem momentSeq_three_add_four {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (k : ℕ) :
    momentSeq a b s .three k + momentSeq a b s .four k = ((b - a : ℝ) : ℂ) • s k := by
  ext i j
  simp only [momentSeq_three, momentSeq_four, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  push_cast
  ring

theorem momentSeq_smul_three_add_four {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (k : ℕ) :
    (a : ℂ) • momentSeq a b s .three k + (b : ℂ) • momentSeq a b s .four k =
      ((b - a : ℝ) : ℂ) • s (k + 1) := by
  ext i j
  simp only [momentSeq_three, momentSeq_four, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  push_cast
  ring

theorem isHermitian_momentSeq {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) (r : MomentKind) (k : ℕ) :
    (momentSeq a b s r k).IsHermitian := by
  cases r with
  | one => exact hs k
  | two =>
    refine ((IsSelfAdjoint.smul ?_ (hs k)).add (IsSelfAdjoint.smul ?_ (hs (k + 1)))).sub
      (hs (k + 2))
    · simp [IsSelfAdjoint]
    · simp [IsSelfAdjoint]
  | three =>
    exact (IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (hs k)).sub (hs (k + 1))
  | four =>
    exact (IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (hs k)).add (hs (k + 1))

end MomentSequences

section HankelAndSchur

variable {q : ℕ}

/-- Block Hankel matrix `H_{r,j} = (s^{(r)}_{k + ℓ})_{ℓ,k=0}^j`. -/
def hankelMat (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ) :
    Matrix (Fin (j + 1) × Fin q) (Fin (j + 1) × Fin q) ℂ :=
  Matrix.of fun ⟨r₁, a₁⟩ ⟨c₁, b₁⟩ ↦ momentSeq a b s r (r₁ + c₁) a₁ b₁

theorem hankelMat_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ) :
    hankelMat a b s r j =
      Matrix.of fun ⟨r₁, a₁⟩ ⟨c₁, b₁⟩ ↦ momentSeq a b s r (r₁ + c₁) a₁ b₁ := rfl

@[simp, grind =]
theorem hankelMat_apply (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ)
    (r₁ c₁ : Fin (j + 1)) (a₁ b₁ : Fin q) :
    hankelMat a b s r j (r₁, a₁) (c₁, b₁) = momentSeq a b s r (r₁ + c₁) a₁ b₁ := rfl

theorem isHermitian_hankelMat (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) (r : MomentKind) (j : ℕ) :
    (hankelMat a b s r j).IsHermitian := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  have hH := isHermitian_momentSeq a b s hs r (c₁ + r₁)
  have hEntry : star (momentSeq a b s r (c₁ + r₁) b₁ a₁) = momentSeq a b s r (c₁ + r₁) a₁ b₁ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH a₁) b₁
  simpa [Matrix.conjTranspose_apply, hankelMat_apply, Nat.add_comm] using hEntry

/-- Shifted block Hankel matrix `\widetilde H_{r,j} = (s^{(r)}_{k + ℓ + 1})_{ℓ,k=0}^j`. -/
def shiftedHankelMat (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ) :
    Matrix (Fin (j + 1) × Fin q) (Fin (j + 1) × Fin q) ℂ :=
  Matrix.of fun ⟨r₁, a₁⟩ ⟨c₁, b₁⟩ ↦ momentSeq a b s r (r₁ + c₁ + 1) a₁ b₁

theorem shiftedHankelMat_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind)
    (j : ℕ) :
    shiftedHankelMat a b s r j =
      Matrix.of fun ⟨r₁, a₁⟩ ⟨c₁, b₁⟩ ↦ momentSeq a b s r (r₁ + c₁ + 1) a₁ b₁ := rfl

@[simp, grind =]
theorem shiftedHankelMat_apply (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind)
    (j : ℕ) (r₁ c₁ : Fin (j + 1)) (a₁ b₁ : Fin q) :
    shiftedHankelMat a b s r j (r₁, a₁) (c₁, b₁) = momentSeq a b s r (r₁ + c₁ + 1) a₁ b₁ := rfl

theorem isHermitian_shiftedHankelMat (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) (r : MomentKind) (j : ℕ) :
    (shiftedHankelMat a b s r j).IsHermitian := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  have hH := isHermitian_momentSeq a b s hs r (c₁ + r₁ + 1)
  have hEntry :
      star (momentSeq a b s r (c₁ + r₁ + 1) b₁ a₁) = momentSeq a b s r (c₁ + r₁ + 1) a₁ b₁ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH a₁) b₁
  simpa [Matrix.conjTranspose_apply, shiftedHankelMat_apply, Nat.add_comm] using hEntry

/-- Hausdorff positive definiteness for an even number of moments `(s_k)_{k=0}^{2n+1}` on `[a, b]`:
`H_{3,n}` and `H_{4,n}` are positive definite. -/
def IsHausdorffPosDefEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) : Prop :=
  (hankelMat a b s .three n).PosDef ∧ (hankelMat a b s .four n).PosDef

/-- Hausdorff positive definiteness for an odd number of moments `(s_k)_{k=0}^{2n}` on `[a, b]`:
For `n = 0`, `H_{1,0}` is positive definite; for `n ≥ 1`, `H_{1,n}` and `H_{2,n-1}` are positive
definite. -/
def IsHausdorffPosDefOdd (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) : Prop :=
  (hankelMat a b s .one n).PosDef ∧
    match n with
    | 0 => True
    | n' + 1 => (hankelMat a b s .two n').PosDef

theorem isHausdorffPosDefEven_iff (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    IsHausdorffPosDefEven a b s n ↔
      (hankelMat a b s .three n).PosDef ∧ (hankelMat a b s .four n).PosDef := Iff.rfl

theorem isHausdorffPosDefOdd_succ_iff (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    IsHausdorffPosDefOdd a b s (n + 1) ↔
      (hankelMat a b s .one (n + 1)).PosDef ∧ (hankelMat a b s .two n).PosDef := Iff.rfl

/-- Border column `Y_{r,j} = [s_j^{(r)}; ...; s_{2j-1}^{(r)}]` for `j ≥ 1`. -/
def hankelBorderCol (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ) :
    Matrix (Fin j × Fin q) (Fin q) ℂ :=
  Matrix.of fun ⟨r₁, a₁⟩ b₁ ↦ momentSeq a b s r (j + r₁) a₁ b₁

theorem hankelBorderCol_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind)
    (j : ℕ) :
    hankelBorderCol a b s r j =
      Matrix.of fun ⟨r₁, a₁⟩ b₁ ↦ momentSeq a b s r (j + r₁) a₁ b₁ := rfl

@[simp, grind =]
theorem hankelBorderCol_apply (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind)
    (j : ℕ) (r₁ : Fin j) (a₁ b₁ : Fin q) :
    hankelBorderCol a b s r j (r₁, a₁) b₁ = momentSeq a b s r (j + r₁) a₁ b₁ := rfl

/-- Schur complement `\widehat H_{r,j}` of `s_{2j}^{(r)}` in `H_{r,j}`.
At `j = 0`, `\widehat H_{r,0} = s_0^{(r)}`. -/
noncomputable def hankelSchur (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind)
    (j : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  match j with
  | 0 => momentSeq a b s r 0
  | j' + 1 =>
    momentSeq a b s r (2 * (j' + 1)) -
      (hankelBorderCol a b s r (j' + 1))ᴴ * (hankelMat a b s r j')⁻¹ *
        hankelBorderCol a b s r (j' + 1)

@[simp]
theorem hankelSchur_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) :
    hankelSchur a b s r 0 = momentSeq a b s r 0 := rfl

theorem hankelSchur_succ (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ) :
    hankelSchur a b s r (j + 1) =
      momentSeq a b s r (2 * (j + 1)) -
        (hankelBorderCol a b s r (j + 1))ᴴ * (hankelMat a b s r j)⁻¹ *
          hankelBorderCol a b s r (j + 1) := rfl

/-- Canonical `(j + 1) × 1` block vector `\Sigma_{r,j} = [-H_{r,j-1}^{-1} Y_{r,j}; I_q]`
(–), with `\Sigma_{r,0} = I_q`. -/
noncomputable def sigmaMat (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ) :
    Matrix (Fin (j + 1) × Fin q) (Fin q) ℂ :=
  match j with
  | 0 => Matrix.of fun ⟨_, a₁⟩ b₁ ↦ (1 : Matrix (Fin q) (Fin q) ℂ) a₁ b₁
  | j' + 1 =>
    Matrix.of fun ⟨r₁, a₁⟩ b₁ ↦
      if h : (r₁ : ℕ) < j' + 1 then
        (-((hankelMat a b s r j')⁻¹ * hankelBorderCol a b s r (j' + 1))) (⟨r₁, h⟩, a₁) b₁
      else (1 : Matrix (Fin q) (Fin q) ℂ) a₁ b₁

@[simp]
theorem sigmaMat_zero_apply (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind)
    (r₁ : Fin 1) (a₁ b₁ : Fin q) :
    sigmaMat a b s r 0 (r₁, a₁) b₁ = (1 : Matrix (Fin q) (Fin q) ℂ) a₁ b₁ := rfl

@[simp]
theorem sigmaMat_succ_castSucc (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind)
    (j : ℕ) (r₁ : Fin (j + 1)) (a₁ b₁ : Fin q) :
    sigmaMat a b s r (j + 1) (r₁.castSucc, a₁) b₁ =
      (-((hankelMat a b s r j)⁻¹ * hankelBorderCol a b s r (j + 1))) (r₁, a₁) b₁ := by
  change (if h : (r₁.castSucc : ℕ) < j + 1 then
      (-((hankelMat a b s r j)⁻¹ * hankelBorderCol a b s r (j + 1))) (⟨r₁.castSucc, h⟩, a₁) b₁
    else (1 : Matrix (Fin q) (Fin q) ℂ) a₁ b₁) = _
  split_ifs with h
  · rfl
  · exact False.elim (h r₁.isLt)

@[simp]
theorem sigmaMat_succ_last (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ)
    (a₁ b₁ : Fin q) :
    sigmaMat a b s r (j + 1) (Fin.last (j + 1), a₁) b₁ =
      (1 : Matrix (Fin q) (Fin q) ℂ) a₁ b₁ := by
  simp [sigmaMat]

/-- Leading `(j + 1) × (j + 1)` principal submatrix identity:
`L_{2,j+1}ᴴ * H_{r,j+1} * L_{2,j+1} = H_{r,j}`. -/
@[simp]
theorem conjTranspose_blockShiftL2_mul_hankelMat_mul_blockShiftL2
    (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ) :
    (blockShiftL2 (j + 1) q)ᴴ * hankelMat a b s r (j + 1) * blockShiftL2 (j + 1) q =
      hankelMat a b s r j := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c₁.castSucc]
  · rw [Finset.sum_eq_single b₁]
    · simp only [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r₁.castSucc]
      · rw [Finset.sum_eq_single a₁]
        · simp
        · intro x _ hxa; simp [blockShiftL2_apply, hxa]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro k _ hk
        exact Finset.sum_eq_zero fun x _ ↦ by
          have hk' : (r₁ : ℕ) ≠ (k : ℕ) := fun heq ↦ hk (Fin.ext (by simpa using heq.symm))
          simp [blockShiftL2_apply, hk'.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro x _ hxb; simp [blockShiftL2_apply, hxb]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro c _ hc
    exact Finset.sum_eq_zero fun x _ ↦ by
      have hc' : (c : ℕ) ≠ (c₁ : ℕ) := fun heq ↦ hc (Fin.ext (by simpa using heq))
      simp [blockShiftL2_apply, hc']
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

theorem hankelMat_posDef_of_succ {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    {r : MomentKind} {j : ℕ} (hH : (hankelMat a b s r (j + 1)).PosDef) :
    (hankelMat a b s r j).PosDef := by
  have hinj : Function.Injective (blockShiftL2 (j + 1) q).mulVec := by
    intro x y hxy
    have h1 := congrArg ((blockShiftL2 (j + 1) q)ᴴ.mulVec) hxy
    simpa only [Matrix.mulVec_mulVec, blockShiftL2_conjTranspose_mul_self,
      Matrix.one_mulVec] using h1
  rw [← conjTranspose_blockShiftL2_mul_hankelMat_mul_blockShiftL2 a b s r j]
  exact hH.conjTranspose_mul_mul_same hinj

theorem hankelMat_posDef_of_le {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    {r : MomentKind} {i j : ℕ} (hij : i ≤ j) (hH : (hankelMat a b s r j).PosDef) :
    (hankelMat a b s r i).PosDef := by
  induction j with
  | zero =>
    obtain rfl := Nat.le_zero.mp hij
    exact hH
  | succ j ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact hH
    · exact ih (Nat.lt_succ_iff.mp hlt) (hankelMat_posDef_of_succ hH)

/-- Block reindexing of `H_{r,j+1}` via `splitLastBlockEquiv` into `fromBlocks` form. -/
theorem hankelMat_succ_reindex {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) (r : MomentKind) (j : ℕ) :
    Matrix.reindex (splitLastBlockEquiv j q) (splitLastBlockEquiv j q)
        (hankelMat a b s r (j + 1)) =
      Matrix.fromBlocks (hankelMat a b s r j) (hankelBorderCol a b s r (j + 1))
        (hankelBorderCol a b s r (j + 1))ᴴ (momentSeq a b s r (2 * (j + 1))) := by
  ext x y
  rcases x with ⟨r₁, a₁⟩ | a₁ <;> rcases y with ⟨c₁, b₁⟩ | b₁
  · simp [Matrix.reindex_apply, hankelMat_apply]
  · simp [Matrix.reindex_apply, hankelMat_apply, hankelBorderCol_apply, Nat.add_comm]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitLastBlockEquiv_symm_inr,
      splitLastBlockEquiv_symm_inl, hankelMat_apply, Fin.val_last, Fin.val_castSucc,
      Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, hankelBorderCol_apply]
    have hHerm := isHermitian_momentSeq a b s hs r (j + 1 + c₁)
    have hE := congrFun (congrFun hHerm a₁) b₁
    simpa [Matrix.conjTranspose_apply] using hE.symm
  · simp [Matrix.reindex_apply, hankelMat_apply, two_mul]

/-- Schur factorization  for `H_{r,j+1}` in block form. -/
theorem hankelMat_succ_schur_factor {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {j : ℕ}
    (hHj : (hankelMat a b s r j).PosDef) :
    Matrix.reindex (splitLastBlockEquiv j q) (splitLastBlockEquiv j q)
        (hankelMat a b s r (j + 1)) =
      Matrix.fromBlocks 1 0 ((hankelBorderCol a b s r (j + 1))ᴴ * (hankelMat a b s r j)⁻¹) 1 *
        Matrix.fromBlocks (hankelMat a b s r j) 0 0 (hankelSchur a b s r (j + 1)) *
        Matrix.fromBlocks 1 ((hankelMat a b s r j)⁻¹ * hankelBorderCol a b s r (j + 1)) 0 1 := by
  let _ : Invertible (hankelMat a b s r j) := hHj.isUnit.invertible
  have hLDU := Matrix.fromBlocks_eq_of_invertible₁₁
    (hankelMat a b s r j) (hankelBorderCol a b s r (j + 1))
    (hankelBorderCol a b s r (j + 1))ᴴ (momentSeq a b s r (2 * (j + 1)))
  rw [hankelMat_succ_reindex hs r j, hLDU, Matrix.invOf_eq_nonsing_inv]
  rfl

/-- Inverse Schur factorization  in block form. -/
theorem blockDiagonal_hankelSchur_eq {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {j : ℕ}
    (hHj : (hankelMat a b s r j).PosDef) :
    Matrix.fromBlocks (hankelMat a b s r j) 0 0 (hankelSchur a b s r (j + 1)) =
      Matrix.fromBlocks 1 0 (-(hankelBorderCol a b s r (j + 1))ᴴ * (hankelMat a b s r j)⁻¹) 1 *
        Matrix.reindex (splitLastBlockEquiv j q) (splitLastBlockEquiv j q)
          (hankelMat a b s r (j + 1)) *
        Matrix.fromBlocks 1 (-(hankelMat a b s r j)⁻¹ * hankelBorderCol a b s r (j + 1)) 0 1 := by
  rw [hankelMat_succ_schur_factor hs hHj]
  let A := hankelMat a b s r j
  let B := hankelBorderCol a b s r (j + 1)
  let S := hankelSchur a b s r (j + 1)
  let I₁ : Matrix (Fin (j + 1) × Fin q) (Fin (j + 1) × Fin q) ℂ := 1
  let I₂ : Matrix (Fin q) (Fin q) ℂ := 1
  have hL :
      Matrix.fromBlocks I₁ 0 (-Bᴴ * A⁻¹) I₂ *
        Matrix.fromBlocks I₁ 0 (Bᴴ * A⁻¹) I₂ = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [I₁, I₂, Matrix.fromBlocks_one, Matrix.neg_mul]
  have hR :
      Matrix.fromBlocks I₁ (A⁻¹ * B) 0 I₂ *
        Matrix.fromBlocks I₁ (-A⁻¹ * B) 0 I₂ = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [I₁, I₂, Matrix.fromBlocks_one, Matrix.neg_mul]
  calc
    Matrix.fromBlocks A 0 0 S
        = 1 * Matrix.fromBlocks A 0 0 S * 1 := by simp
    _ = (Matrix.fromBlocks I₁ 0 (-Bᴴ * A⁻¹) I₂ * Matrix.fromBlocks I₁ 0 (Bᴴ * A⁻¹) I₂) *
          Matrix.fromBlocks A 0 0 S *
          (Matrix.fromBlocks I₁ (A⁻¹ * B) 0 I₂ * Matrix.fromBlocks I₁ (-A⁻¹ * B) 0 I₂) := by
          rw [hL, hR]
    _ = Matrix.fromBlocks I₁ 0 (-Bᴴ * A⁻¹) I₂ *
          (Matrix.fromBlocks I₁ 0 (Bᴴ * A⁻¹) I₂ * Matrix.fromBlocks A 0 0 S *
            Matrix.fromBlocks I₁ (A⁻¹ * B) 0 I₂) *
          Matrix.fromBlocks I₁ (-A⁻¹ * B) 0 I₂ := by
          simp only [Matrix.mul_assoc]

theorem hankelSchur_posDef {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {j : ℕ}
    (hH : (hankelMat a b s r (j + 1)).PosDef) :
    (hankelSchur a b s r (j + 1)).PosDef := by
  have hHj : (hankelMat a b s r j).PosDef := hankelMat_posDef_of_succ hH
  let e := splitLastBlockEquiv j q
  have hReidx : (Matrix.reindex e e (hankelMat a b s r (j + 1))).PosDef := by
    simpa [Matrix.reindex_apply] using hH.submatrix e.symm.injective
  let I₁ : Matrix (Fin (j + 1) × Fin q) (Fin (j + 1) × Fin q) ℂ := 1
  let I₂ : Matrix (Fin q) (Fin q) ℂ := 1
  let U := Matrix.fromBlocks I₁
    (-(hankelMat a b s r j)⁻¹ * hankelBorderCol a b s r (j + 1)) 0 I₂
  have hUstar : Uᴴ = Matrix.fromBlocks I₁ 0
      (-(hankelBorderCol a b s r (j + 1))ᴴ * (hankelMat a b s r j)⁻¹) I₂ := by
    simp only [U, I₁, I₂, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_nonsing_inv, hHj.isHermitian.eq, Matrix.neg_mul]
  have hU : IsUnit U := by
    rw [Matrix.isUnit_fromBlocks_zero₂₁]
    exact ⟨isUnit_one, isUnit_one⟩
  have hDiag : (Matrix.fromBlocks (hankelMat a b s r j) 0 0
      (hankelSchur a b s r (j + 1))).PosDef := by
    rw [blockDiagonal_hankelSchur_eq hs hHj, ← hUstar]
    exact (hU.posDef_star_left_conjugate_iff).mpr hReidx
  exact hDiag.submatrix Sum.inr_injective

theorem hankelSchur_posDef_of_le {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {i j : ℕ} (hij : i ≤ j)
    (hH : (hankelMat a b s r j).PosDef) :
    (hankelSchur a b s r i).PosDef := by
  have hHi := hankelMat_posDef_of_le hij hH
  cases i with
  | zero =>
    have hsub : ((hankelMat a b s r 0).submatrix
        (fun a₁ : Fin q ↦ ((0 : Fin 1), a₁)) (fun a₁ : Fin q ↦ ((0 : Fin 1), a₁))).PosDef :=
      hHi.submatrix (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
    have heq : (hankelMat a b s r 0).submatrix
        (fun a₁ : Fin q ↦ ((0 : Fin 1), a₁)) (fun a₁ : Fin q ↦ ((0 : Fin 1), a₁)) =
        hankelSchur a b s r 0 := by
      ext a₁ b₁
      simp [hankelMat_apply]
    exact heq ▸ hsub
  | succ i' => exact hankelSchur_posDef hs hHi

/-- Schur complement formula :
`H_{r,j} * \Sigma_{r,j} = [0; \widehat H_{r,j}]`. -/
theorem hankelMat_mul_sigmaMat_apply (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {j : ℕ}
    (hH : (hankelMat a b s r j).PosDef) (r₁ : Fin (j + 1)) (a₁ b₁ : Fin q) :
    (hankelMat a b s r j * sigmaMat a b s r j) (r₁, a₁) b₁ =
      if (r₁ : ℕ) = j then hankelSchur a b s r j a₁ b₁ else 0 := by
  cases j with
  | zero =>
    fin_cases r₁
    simp only [↓reduceIte, hankelSchur_zero, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin 1)]
    · rw [Finset.sum_eq_single b₁]
      · simp
      · intro x _ hxb; simp [sigmaMat_zero_apply, Matrix.one_apply_ne hxb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro c _ hc; exact False.elim (hc (Fin.ext (Fin.val_eq_zero c)))
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  | succ j' =>
    have hHj' : (hankelMat a b s r j').PosDef := hankelMat_posDef_of_succ hH
    have hUnit := hHj'.isUnit
    have hTop : ∀ k : Fin (j' + 1),
        (hankelMat a b s r (j' + 1) * sigmaMat a b s r (j' + 1)) (k.castSucc, a₁) b₁ = 0 := by
      intro k
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
      have h1 :
          ∑ x : Fin (j' + 1), ∑ y : Fin q,
              hankelMat a b s r (j' + 1) (k.castSucc, a₁) (x.castSucc, y) *
                sigmaMat a b s r (j' + 1) (x.castSucc, y) b₁ =
            (-(hankelBorderCol a b s r (j' + 1))) (k, a₁) b₁ := by
        have hmul :
            -(hankelBorderCol a b s r (j' + 1)) =
              hankelMat a b s r j' *
                (-((hankelMat a b s r j')⁻¹ * hankelBorderCol a b s r (j' + 1))) := by
          rw [Matrix.mul_neg, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hUnit), Matrix.one_mul]
        rw [hmul, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sigmaMat_succ_castSucc]
        simp [hankelMat_apply]
      have h2 :
          ∑ y : Fin q,
              hankelMat a b s r (j' + 1) (k.castSucc, a₁) (Fin.last (j' + 1), y) *
                sigmaMat a b s r (j' + 1) (Fin.last (j' + 1), y) b₁ =
            hankelBorderCol a b s r (j' + 1) (k, a₁) b₁ := by
        rw [Finset.sum_eq_single b₁]
        · simp [hankelMat_apply, hankelBorderCol_apply, Nat.add_comm]
        · intro y _ hyb; simp [sigmaMat_succ_last, Matrix.one_apply_ne hyb]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [h1, h2]
      simp
    have hBot :
        (hankelMat a b s r (j' + 1) * sigmaMat a b s r (j' + 1))
            (Fin.last (j' + 1), a₁) b₁ =
          hankelSchur a b s r (j' + 1) a₁ b₁ := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
      have h1 :
          ∑ x : Fin (j' + 1), ∑ y : Fin q,
              hankelMat a b s r (j' + 1) (Fin.last (j' + 1), a₁) (x.castSucc, y) *
                sigmaMat a b s r (j' + 1) (x.castSucc, y) b₁ =
            -((hankelBorderCol a b s r (j' + 1))ᴴ * (hankelMat a b s r j')⁻¹ *
              hankelBorderCol a b s r (j' + 1)) a₁ b₁ := by
        rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sigmaMat_succ_castSucc, Matrix.neg_apply, mul_neg]
        congr 1
        have hHerm := isHermitian_momentSeq a b s hs r ((x : ℕ) + (j' + 1))
        have hE := congrFun (congrFun hHerm a₁) y
        simp only [Matrix.conjTranspose_apply, hankelMat_apply, hankelBorderCol_apply,
          Fin.val_last, Fin.val_castSucc] at hE ⊢
        rw [Nat.add_comm (j' + 1) (x : ℕ), ← hE]
      have h2 :
          ∑ y : Fin q,
              hankelMat a b s r (j' + 1) (Fin.last (j' + 1), a₁) (Fin.last (j' + 1), y) *
                sigmaMat a b s r (j' + 1) (Fin.last (j' + 1), y) b₁ =
            momentSeq a b s r (2 * (j' + 1)) a₁ b₁ := by
        rw [Finset.sum_eq_single b₁]
        · simp [hankelMat_apply, two_mul]
        · intro y _ hyb; simp [sigmaMat_succ_last, Matrix.one_apply_ne hyb]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [h1, h2, hankelSchur_succ, Matrix.sub_apply]
      ring
    by_cases hr : (r₁ : ℕ) = j' + 1
    · have hrEq : r₁ = Fin.last (j' + 1) := Fin.ext (by simpa using hr)
      subst hrEq
      simpa using hBot
    · have hrLt : (r₁ : ℕ) < j' + 1 := by omega
      let k : Fin (j' + 1) := ⟨r₁, hrLt⟩
      have hkEq : r₁ = k.castSucc := Fin.ext rfl
      rw [hkEq, hTop k]
      simp [k.isLt.ne]

/-- Adjoint of : `\Sigma_{r,j}ᴴ * H_{r,j} = [0, \widehat H_{r,j}]`. -/
theorem conjTranspose_sigmaMat_mul_hankelMat_apply (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {j : ℕ}
    (hH : (hankelMat a b s r j).PosDef) (a₁ : Fin q) (c₁ : Fin (j + 1)) (b₁ : Fin q) :
    ((sigmaMat a b s r j)ᴴ * hankelMat a b s r j) a₁ (c₁, b₁) =
      if (c₁ : ℕ) = j then hankelSchur a b s r j a₁ b₁ else 0 := by
  have hS : (hankelSchur a b s r j).IsHermitian :=
    (hankelSchur_posDef_of_le hs le_rfl hH).isHermitian
  have hHM : (hankelMat a b s r j).IsHermitian := hH.isHermitian
  have hEntry :
      ((sigmaMat a b s r j)ᴴ * hankelMat a b s r j) a₁ (c₁, b₁) =
        star ((hankelMat a b s r j * sigmaMat a b s r j) (c₁, b₁) a₁) := by
    rw [← Matrix.conjTranspose_apply (hankelMat a b s r j * sigmaMat a b s r j) (c₁, b₁) a₁,
      Matrix.conjTranspose_mul, hHM.eq]
  rw [hEntry, hankelMat_mul_sigmaMat_apply a b s hs hH]
  split_ifs with hc
  · have hE := congrFun (congrFun hS a₁) b₁
    simpa [Matrix.conjTranspose_apply] using hE
  · simp

/-- `T_j * H_{r,j} * \Sigma_{r,j} = 0` and `L_{2,j}ᴴ * H_{r,j} * \Sigma_{r,j} = 0`. -/
@[simp]
theorem blockShift_mul_hankelMat_mul_sigmaMat (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {j : ℕ}
    (hH : (hankelMat a b s r j).PosDef) :
    blockShift j q * (hankelMat a b s r j * sigmaMat a b s r j) = 0 := by
  ext ⟨r₁, a₁⟩ b₁
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.zero_apply]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  rw [hankelMat_mul_sigmaMat_apply a b s hs hH]
  by_cases hx : (x : ℕ) = j
  · have hrx : ¬((r₁ : ℕ) = j + 1 ∧ a₁ = y) := fun h ↦ by omega
    simp [blockShift_apply, hx, hrx]
  · simp [hx]

@[simp]
theorem conjTranspose_blockShiftL2_mul_hankelMat_mul_sigmaMat (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {j : ℕ}
    (hH : (hankelMat a b s r (j + 1)).PosDef) :
    (blockShiftL2 (j + 1) q)ᴴ * (hankelMat a b s r (j + 1) * sigmaMat a b s r (j + 1)) = 0 := by
  ext ⟨r₁, a₁⟩ b₁
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.zero_apply]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  rw [hankelMat_mul_sigmaMat_apply a b s hs hH]
  by_cases hx : (x : ℕ) = j + 1
  · have hrx : ¬(j + 1 = (r₁ : ℕ) ∧ y = a₁) := fun h ↦ by omega
    simp [blockShiftL2_apply, hx, hrx]
  · simp [hx]

/-- Multiplication by any `X` extracts `\widehat H_{r,j}` times the last block of `X` via
`\Sigma_{r,j}ᴴ H_{r,j}`. -/
theorem conjTranspose_sigmaMat_mul_hankelMat_mul_col {nCols : Type*}
    (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {j : ℕ} (hH : (hankelMat a b s r j).PosDef)
    (X : Matrix (Fin (j + 1) × Fin q) nCols ℂ) :
    ((sigmaMat a b s r j)ᴴ * hankelMat a b s r j * X) =
      hankelSchur a b s r j * Matrix.of (fun a₁ c₁ ↦ X (Fin.last j, a₁) c₁) := by
  ext a₁ c₁
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Fin.last j)]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [conjTranspose_sigmaMat_mul_hankelMat_apply a b s hs hH]
    simp
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ ↦ by
      have hx' : (x : ℕ) ≠ j := fun heq ↦ hx (Fin.ext (by simpa using heq))
      rw [conjTranspose_sigmaMat_mul_hankelMat_apply a b s hs hH]
      simp [hx']
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma mul_conjTranspose_blockShiftL2_castSucc {nRows : Type*} (j q : ℕ)
    (X : Matrix nRows (Fin (j + 1) × Fin q) ℂ) (r₁ : nRows) (c₁ : Fin (j + 1)) (b₁ : Fin q) :
    (X * (blockShiftL2 (j + 1) q)ᴴ) r₁ (c₁.castSucc, b₁) = X r₁ (c₁, b₁) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c₁]
  · rw [Finset.sum_eq_single b₁]
    · simp [blockShiftL2_apply]
    · intro y _ hy; simp [blockShiftL2_apply, Ne.symm hy]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ ↦ by
      have hx' : (c₁ : ℕ) ≠ (x : ℕ) := fun heq ↦ hx (Fin.ext (by simpa using heq.symm))
      simp [blockShiftL2_apply, hx']
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma mul_conjTranspose_blockShiftL2_last {nRows : Type*} (j q : ℕ)
    (X : Matrix nRows (Fin (j + 1) × Fin q) ℂ) (r₁ : nRows) (b₁ : Fin q) :
    (X * (blockShiftL2 (j + 1) q)ᴴ) r₁ (Fin.last (j + 1), b₁) = 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  have hx' : j + 1 ≠ (x : ℕ) := by omega
  simp [blockShiftL2_apply, hx']

/-- Explicit Schur-complement inverse block formula  for `H_{r,j+1}^{-1}`:
`H_{r,j+1}^{-1} = L_{2,j+1} H_{r,j}^{-1} L_{2,j+1}ᴴ +
\Sigma_{r,j+1} \widehat H_{r,j+1}^{-1} \Sigma_{r,j+1}ᴴ`. -/
theorem hankelMat_succ_inv_eq (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {j : ℕ}
    (hH : (hankelMat a b s r (j + 1)).PosDef) :
    (hankelMat a b s r (j + 1))⁻¹ =
      blockShiftL2 (j + 1) q * (hankelMat a b s r j)⁻¹ * (blockShiftL2 (j + 1) q)ᴴ +
        sigmaMat a b s r (j + 1) * (hankelSchur a b s r (j + 1))⁻¹ *
          (sigmaMat a b s r (j + 1))ᴴ := by
  have hHj : (hankelMat a b s r j).PosDef := hankelMat_posDef_of_succ hH
  have hS : (hankelSchur a b s r (j + 1)).PosDef := hankelSchur_posDef hs hH
  let A := hankelMat a b s r j
  let B := hankelBorderCol a b s r (j + 1)
  let S := hankelSchur a b s r (j + 1)
  let H := hankelMat a b s r (j + 1)
  let L2 := blockShiftL2 (j + 1) q
  let Sig := sigmaMat a b s r (j + 1)
  have hAA : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (Matrix.isUnit_iff_isUnit_det A |>.mp hHj.isUnit)
  have hSS : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S (Matrix.isUnit_iff_isUnit_det S |>.mp hS.isUnit)
  have hHL2 : ∀ (k c₁ : Fin (j + 1)) (a₁ b₁ : Fin q),
      (H * L2) (k.castSucc, a₁) (c₁, b₁) = A (k, a₁) (c₁, b₁) := by
    intro k c₁ a₁ b₁
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c₁.castSucc]
    · rw [Finset.sum_eq_single b₁]
      · simp [H, A, L2]
      · intro y _ hy; simp [L2, blockShiftL2_apply, hy]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ ↦ by
        have hx' : (x : ℕ) ≠ (c₁ : ℕ) := fun heq ↦ hx (Fin.ext (by simpa using heq))
        simp [L2, blockShiftL2_apply, hx']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hHL2_last : ∀ (c₁ : Fin (j + 1)) (a₁ b₁ : Fin q),
      (H * L2) (Fin.last (j + 1), a₁) (c₁, b₁) = Bᴴ a₁ (c₁, b₁) := by
    intro c₁ a₁ b₁
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c₁.castSucc]
    · rw [Finset.sum_eq_single b₁]
      · simp only [H, B, L2, blockShiftL2_apply, Fin.val_castSucc, and_self, ↓reduceIte, mul_one,
          hankelMat_apply, Fin.val_last, Matrix.conjTranspose_apply, hankelBorderCol_apply]
        have hHerm := isHermitian_momentSeq a b s hs r (j + 1 + c₁)
        have hE := congrFun (congrFun hHerm a₁) b₁
        simpa [Matrix.conjTranspose_apply] using hE.symm
      · intro y _ hy; simp [L2, blockShiftL2_apply, hy]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ ↦ by
        have hx' : (x : ℕ) ≠ (c₁ : ℕ) := fun heq ↦ hx (Fin.ext (by simpa using heq))
        simp [L2, blockShiftL2_apply, hx']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hLeftTop : ∀ (k c₁ : Fin (j + 1)) (a₁ b₁ : Fin q),
      (H * L2 * A⁻¹) (k.castSucc, a₁) (c₁, b₁) = (1 : Matrix _ _ ℂ) (k, a₁) (c₁, b₁) := by
    intro k c₁ a₁ b₁
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    calc
      ∑ x : Fin (j + 1), ∑ y : Fin q, (H * L2) (k.castSucc, a₁) (x, y) * A⁻¹ (x, y) (c₁, b₁)
          = ∑ x : Fin (j + 1), ∑ y : Fin q, A (k, a₁) (x, y) * A⁻¹ (x, y) (c₁, b₁) := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            rw [hHL2]
      _ = (A * A⁻¹) (k, a₁) (c₁, b₁) := by rw [Matrix.mul_apply, Fintype.sum_prod_type]
      _ = (1 : Matrix _ _ ℂ) (k, a₁) (c₁, b₁) := by rw [hAA]
  have hLeftBot : ∀ (c₁ : Fin (j + 1)) (a₁ b₁ : Fin q),
      (H * L2 * A⁻¹) (Fin.last (j + 1), a₁) (c₁, b₁) = (Bᴴ * A⁻¹) a₁ (c₁, b₁) := by
    intro c₁ a₁ b₁
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hHL2_last]
  have hRightTop : ∀ (k : Fin (j + 1)) (a₁ d : Fin q),
      (H * Sig * S⁻¹) (k.castSucc, a₁) d = 0 := by
    intro k a₁ d
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [hankelMat_mul_sigmaMat_apply a b s hs hH k.castSucc a₁ y]
    simp [k.isLt.ne]
  have hRightBot : ∀ (a₁ d : Fin q),
      (H * Sig * S⁻¹) (Fin.last (j + 1), a₁) d = (1 : Matrix (Fin q) (Fin q) ℂ) a₁ d := by
    intro a₁ d
    rw [Matrix.mul_apply]
    calc
      ∑ y : Fin q, (H * Sig) (Fin.last (j + 1), a₁) y * S⁻¹ y d
          = ∑ y : Fin q, S a₁ y * S⁻¹ y d := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [hankelMat_mul_sigmaMat_apply a b s hs hH (Fin.last (j + 1)) a₁ y]
            simp [S]
      _ = (S * S⁻¹) a₁ d := (Matrix.mul_apply (M := S) (N := S⁻¹)).symm
      _ = (1 : Matrix (Fin q) (Fin q) ℂ) a₁ d := by rw [hSS]
  have hSigHerm : (A⁻¹)ᴴ = A⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hHj.isHermitian.eq]
  have hmul :
      hankelMat a b s r (j + 1) *
          (blockShiftL2 (j + 1) q * (hankelMat a b s r j)⁻¹ * (blockShiftL2 (j + 1) q)ᴴ +
            sigmaMat a b s r (j + 1) * (hankelSchur a b s r (j + 1))⁻¹ *
              (sigmaMat a b s r (j + 1))ᴴ) =
        1 := by
    change H * (L2 * A⁻¹ * L2ᴴ + Sig * S⁻¹ * Sigᴴ) = 1
    ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
    rw [Matrix.mul_add, Matrix.add_apply]
    have hT1 : H * (L2 * A⁻¹ * L2ᴴ) = (H * L2 * A⁻¹) * L2ᴴ := by simp only [Matrix.mul_assoc]
    have hT2 : H * (Sig * S⁻¹ * Sigᴴ) = (H * Sig * S⁻¹) * Sigᴴ := by simp only [Matrix.mul_assoc]
    rw [hT1, hT2]
    rcases Fin.eq_castSucc_or_eq_last r₁ with ⟨k, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last c₁ with ⟨m, rfl⟩ | rfl
    · have hSig0 : ((H * Sig * S⁻¹) * Sigᴴ) (k.castSucc, a₁) (m.castSucc, b₁) = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun y _ ↦ by rw [hRightTop, zero_mul]
      rw [mul_conjTranspose_blockShiftL2_castSucc, hLeftTop, hSig0, add_zero]
      simp [Matrix.one_apply, Fin.ext_iff]
    · have hSig0 : ((H * Sig * S⁻¹) * Sigᴴ) (k.castSucc, a₁) (Fin.last (j + 1), b₁) = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun y _ ↦ by rw [hRightTop, zero_mul]
      rw [mul_conjTranspose_blockShiftL2_last, hSig0, add_zero]
      have hne : (k.castSucc, a₁) ≠ (Fin.last (j + 1), b₁) := by
        intro h
        have hv := congrArg (fun p : Fin (j + 2) × Fin q ↦ (p.1 : ℕ)) h
        simp at hv
        omega
      rw [Matrix.one_apply_ne hne]
    · have hSigBot :
          ((H * Sig * S⁻¹) * Sigᴴ) (Fin.last (j + 1), a₁) (m.castSucc, b₁) =
            -(Bᴴ * A⁻¹) a₁ (m, b₁) := by
        rw [Matrix.mul_apply]
        have hsum :
            ∑ y : Fin q, (H * Sig * S⁻¹) (Fin.last (j + 1), a₁) y * Sigᴴ y (m.castSucc, b₁) =
              Sigᴴ a₁ (m.castSucc, b₁) := by
          rw [Finset.sum_eq_single a₁]
          · rw [hRightBot, Matrix.one_apply_eq, one_mul]
          · intro y _ hy; rw [hRightBot, Matrix.one_apply_ne (Ne.symm hy), zero_mul]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        rw [hsum, Matrix.conjTranspose_apply]
        simp only [Sig, sigmaMat_succ_castSucc]
        have hEntry :
            star ((-((A)⁻¹ * B)) (m, b₁) a₁) = (-(A⁻¹ * B))ᴴ a₁ (m, b₁) := rfl
        rw [hEntry, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hSigHerm]
        rfl
      rw [mul_conjTranspose_blockShiftL2_castSucc, hLeftBot, hSigBot, add_neg_cancel]
      have hne : (Fin.last (j + 1), a₁) ≠ (m.castSucc, b₁) := by
        intro h
        have hv := congrArg (fun p : Fin (j + 2) × Fin q ↦ (p.1 : ℕ)) h
        simp at hv
        omega
      rw [Matrix.one_apply_ne hne]
    · have hSigBot :
          ((H * Sig * S⁻¹) * Sigᴴ) (Fin.last (j + 1), a₁) (Fin.last (j + 1), b₁) =
            (1 : Matrix (Fin q) (Fin q) ℂ) a₁ b₁ := by
        rw [Matrix.mul_apply, Finset.sum_eq_single a₁]
        · rw [hRightBot, Matrix.one_apply_eq, one_mul, Matrix.conjTranspose_apply]
          simp only [Sig, sigmaMat_succ_last]
          by_cases hab : a₁ = b₁
          · subst hab; simp
          · simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne (Ne.symm hab)]
        · intro y _ hy; rw [hRightBot, Matrix.one_apply_ne (Ne.symm hy), zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [mul_conjTranspose_blockShiftL2_last, hSigBot, zero_add]
      simp [Matrix.one_apply]
  have hmul' :
      hankelMat a b s r (j + 1) *
          (blockShiftL2 (j + 1) q * (hankelMat a b s r j)⁻¹ * (blockShiftL2 (j + 1) q)ᴴ +
            sigmaMat a b s r (j + 1) * (hankelSchur a b s r (j + 1))⁻¹ *
              (sigmaMat a b s r (j + 1))ᴴ) =
        1 := by
    exact hmul
  rw [Matrix.inv_eq_right_inv hmul']

end HankelAndSchur

end Papers.arxiv_2210_00374
