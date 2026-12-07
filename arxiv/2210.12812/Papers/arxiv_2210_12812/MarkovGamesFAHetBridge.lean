module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarath Pattathil, Kaiqing Zhang, Asuman
   Ozdaglar, "Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
   Parameter Convergence", arXiv:2210.12812v2, https://arxiv.org/abs/2210.12812. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12812.MarkovGamesFAConv

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Action-Split Transport Bridge for State-Varying Function Approximation

Equivalence-transport infrastructure (`splitVec`, `unsplitVec`, `splitMat`, `unsplitMat`) mapping
between uniform state-independent action spaces `A, B` and per-state active/redundant action splits
`D₁ s ⊕ R₁ s`, `D₂ s ⊕ R₂ s` in Appendix E.2 (`Appendix.tex` lines 1505–1580) of Pattathil, Zhang,
and Ozdaglar, *Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
Parameter Convergence* (`arXiv:2210.12812v2`), together with the generalized `ℓ²` FA sensitivity
lemma `l2NormSq_onpgFALimit_sub_le_gen` supporting empty redundant or active action blocks.

## Main declarations

* `splitVec`, `unsplitVec`, `splitMat`, `unsplitMat` and roundtrip/algebraic identities.
* Transport invariance of probability distributions (`isProbDist_splitVec_iff`), Shannon entropy
  (`shannonEntropy_splitVec`), `ℓ¹`/max/Frobenius norms (`l1NormVec_splitVec`, `norm_splitMat`,
  `matrixFrobSq_splitMat`), softmax (`unsplitVec_softmax`, `splitVec_softmax`), matrix-vector
  products (`splitMat_mulVec_splitVec`), and regularized matrix-game values and saddle points
  (`entrRegMatrixValue_splitMat`, `entrRegMatrixSaddle_splitMat`).
* `l2NormSq_onpgFALimit_sub_le_gen`: `ℓ²` equilibrium parameter sensitivity w.r.t. `Q` without
  assuming `[Nonempty R₁] [Nonempty R₂]`.
-/

public section

open Filter Set Topology MeasureTheory InformationTheory GameTheory
open ProbabilityTheory (IsProbDist isProbDist_iff)
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_12812

/-! ### 1. Equivalence transport for statewise active/redundant action splits -/

section SplitTransport

/-- Transport a vector along an action-space equivalence `e : α ≃ β`. -/
@[expose] def splitVec {α β : Type*} (e : α ≃ β) (f : α → ℝ) : β → ℝ :=
  fun b ↦ f (e.symm b)

/-- Inverse transport of a vector from `β` back to `α` along `e : α ≃ β`. -/
@[expose] def unsplitVec {α β : Type*} (e : α ≃ β) (g : β → ℝ) : α → ℝ :=
  fun a ↦ g (e a)

/-- Transport a payoff matrix `Q : Matrix A B ℝ` along `eA : A ≃ A'`, `eB : B ≃ B'`. -/
@[expose] def splitMat {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A B ℝ) :
    Matrix A' B' ℝ :=
  Matrix.of fun a' b' ↦ Q (eA.symm a') (eB.symm b')

/-- Inverse transport of a matrix from `A' × B'` back to `A × B`. -/
@[expose] def unsplitMat {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A' B' ℝ) :
    Matrix A B ℝ :=
  Matrix.of fun a b ↦ Q (eA a) (eB b)

/-- Definitional equality for `splitVec`. -/
theorem splitVec_def {α β : Type*} (e : α ≃ β) (f : α → ℝ) :
    splitVec e f = fun b ↦ f (e.symm b) := rfl

/-- Definitional equality for `unsplitVec`. -/
theorem unsplitVec_def {α β : Type*} (e : α ≃ β) (g : β → ℝ) :
    unsplitVec e g = fun a ↦ g (e a) := rfl

/-- Definitional equality for `splitMat`. -/
theorem splitMat_def {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A B ℝ) :
    splitMat eA eB Q = Matrix.of fun a' b' ↦ Q (eA.symm a') (eB.symm b') := rfl

/-- Definitional equality for `unsplitMat`. -/
theorem unsplitMat_def {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A' B' ℝ) :
    unsplitMat eA eB Q = Matrix.of fun a b ↦ Q (eA a) (eB b) := rfl

/-- Pointwise evaluation formula for `splitVec`. -/
@[simp] theorem splitVec_apply {α β : Type*} (e : α ≃ β) (f : α → ℝ) (b : β) :
    splitVec e f b = f (e.symm b) := rfl

/-- Pointwise evaluation formula for `unsplitVec`. -/
@[simp] theorem unsplitVec_apply {α β : Type*} (e : α ≃ β) (g : β → ℝ) (a : α) :
    unsplitVec e g a = g (e a) := rfl

/-- Entrywise evaluation formula for `splitMat`. -/
@[simp] theorem splitMat_apply {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B')
    (Q : Matrix A B ℝ) (a' : A') (b' : B') :
    splitMat eA eB Q a' b' = Q (eA.symm a') (eB.symm b') := rfl

/-- Entrywise evaluation formula for `unsplitMat`. -/
@[simp] theorem unsplitMat_apply {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B')
    (Q : Matrix A' B' ℝ) (a : A) (b : B) :
    unsplitMat eA eB Q a b = Q (eA a) (eB b) := rfl

/-- Relation `unsplitVec e g = splitVec e.symm g`. -/
theorem unsplitVec_eq_splitVec_symm {α β : Type*} (e : α ≃ β) (g : β → ℝ) :
    unsplitVec e g = splitVec e.symm g := rfl

/-- Relation `unsplitMat eA eB Q = splitMat eA.symm eB.symm Q`. -/
theorem unsplitMat_eq_splitMat_symm {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B')
    (Q : Matrix A' B' ℝ) :
    unsplitMat eA eB Q = splitMat eA.symm eB.symm Q := rfl

/-- Left inverse `unsplitVec e (splitVec e f) = f`. -/
@[simp] theorem unsplitVec_splitVec {α β : Type*} (e : α ≃ β) (f : α → ℝ) :
    unsplitVec e (splitVec e f) = f := by
  ext a; simp

/-- Right inverse `splitVec e (unsplitVec e g) = g`. -/
@[simp] theorem splitVec_unsplitVec {α β : Type*} (e : α ≃ β) (g : β → ℝ) :
    splitVec e (unsplitVec e g) = g := by
  ext b; simp

/-- Left inverse `unsplitMat eA eB (splitMat eA eB Q) = Q`. -/
@[simp] theorem unsplitMat_splitMat {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B')
    (Q : Matrix A B ℝ) : unsplitMat eA eB (splitMat eA eB Q) = Q := by
  ext a b; simp

/-- Right inverse `splitMat eA eB (unsplitMat eA eB Q) = Q`. -/
@[simp] theorem splitMat_unsplitMat {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B')
    (Q : Matrix A' B' ℝ) : splitMat eA eB (unsplitMat eA eB Q) = Q := by
  ext a' b'; simp

/-- `splitVec` commutes with addition. -/
theorem splitVec_add {α β : Type*} (e : α ≃ β) (f₁ f₂ : α → ℝ) :
    splitVec e (f₁ + f₂) = splitVec e f₁ + splitVec e f₂ := rfl

/-- `unsplitVec` commutes with addition. -/
theorem unsplitVec_add {α β : Type*} (e : α ≃ β) (g₁ g₂ : β → ℝ) :
    unsplitVec e (g₁ + g₂) = unsplitVec e g₁ + unsplitVec e g₂ := rfl

/-- `splitVec` commutes with subtraction. -/
theorem splitVec_sub {α β : Type*} (e : α ≃ β) (f₁ f₂ : α → ℝ) :
    splitVec e (f₁ - f₂) = splitVec e f₁ - splitVec e f₂ := rfl

/-- `unsplitVec` commutes with subtraction. -/
theorem unsplitVec_sub {α β : Type*} (e : α ≃ β) (g₁ g₂ : β → ℝ) :
    unsplitVec e (g₁ - g₂) = unsplitVec e g₁ - unsplitVec e g₂ := rfl

/-- `splitVec` commutes with scalar multiplication. -/
theorem splitVec_smul {α β : Type*} (e : α ≃ β) (c : ℝ) (f : α → ℝ) :
    splitVec e (c • f) = c • splitVec e f := rfl

/-- `unsplitVec` commutes with scalar multiplication. -/
theorem unsplitVec_smul {α β : Type*} (e : α ≃ β) (c : ℝ) (g : β → ℝ) :
    unsplitVec e (c • g) = c • unsplitVec e g := rfl

/-- `splitVec` preserves constant vectors. -/
@[simp] theorem splitVec_const {α β : Type*} (e : α ≃ β) (c : ℝ) :
    splitVec e (fun _ ↦ c) = fun _ ↦ c := rfl

/-- `unsplitVec` preserves constant vectors. -/
@[simp] theorem unsplitVec_const {α β : Type*} (e : α ≃ β) (c : ℝ) :
    unsplitVec e (fun _ ↦ c) = fun _ ↦ c := rfl

/-- `splitMat` commutes with subtraction. -/
theorem splitMat_sub {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B')
    (Q₁ Q₂ : Matrix A B ℝ) :
    splitMat eA eB (Q₁ - Q₂) = splitMat eA eB Q₁ - splitMat eA eB Q₂ := by
  ext a' b'; simp

/-- `unsplitMat` commutes with subtraction. -/
theorem unsplitMat_sub {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B')
    (Q₁ Q₂ : Matrix A' B' ℝ) :
    unsplitMat eA eB (Q₁ - Q₂) = unsplitMat eA eB Q₁ - unsplitMat eA eB Q₂ := by
  ext a b; simp

/-- Transpose of `splitMat` equals `splitMat` with swapped equivalences. -/
theorem splitMat_transpose {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B')
    (Q : Matrix A B ℝ) : (splitMat eA eB Q)ᵀ = splitMat eB eA Qᵀ := rfl

/-- `splitMat` commutes with matrix-vector multiplication via `splitVec`. -/
theorem splitMat_mulVec_splitVec {A B A' B' : Type*} [Fintype B] [Fintype B']
    (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A B ℝ) (v : B → ℝ) :
    splitMat eA eB Q *ᵥ splitVec eB v = splitVec eA (Q *ᵥ v) := by
  ext a'
  simp only [Matrix.mulVec, dotProduct, splitMat_apply, splitVec_apply]
  exact Equiv.sum_comp eB.symm fun b ↦ Q (eA.symm a') b * v b

/-- `splitMat` transpose commutes with matrix-vector multiplication via `splitVec`. -/
theorem splitMat_transpose_mulVec_splitVec {A B A' B' : Type*} [Fintype A] [Fintype A']
    (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A B ℝ) (u : A → ℝ) :
    (splitMat eA eB Q)ᵀ *ᵥ splitVec eA u = splitVec eB (Qᵀ *ᵥ u) := by
  rw [splitMat_transpose]
  exact splitMat_mulVec_splitVec eB eA Qᵀ u

/-- `splitVec` preserves probability distributions. -/
theorem isProbDist_splitVec_iff {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → ℝ) :
    IsProbDist (splitVec e f) ↔ IsProbDist f := by
  simp only [isProbDist_iff, splitVec_apply]
  constructor
  · rintro ⟨hnn, hsum⟩
    refine ⟨fun a ↦ by simpa using hnn (e a), ?_⟩
    simpa only [← hsum] using (Equiv.sum_comp e.symm f).symm
  · rintro ⟨hnn, hsum⟩
    exact ⟨fun b ↦ hnn (e.symm b), (Equiv.sum_comp e.symm f).trans hsum⟩

/-- `unsplitVec` preserves probability distributions. -/
theorem isProbDist_unsplitVec_iff {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (g : β → ℝ) : IsProbDist (unsplitVec e g) ↔ IsProbDist g := by
  rw [unsplitVec_eq_splitVec_symm]
  exact isProbDist_splitVec_iff e.symm g

/-- `splitVec` preserves Shannon entropy. -/
theorem shannonEntropy_splitVec {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → ℝ) :
    shannonEntropy (splitVec e f) = shannonEntropy f := by
  simp only [shannonEntropy_apply, splitVec_apply]
  exact Equiv.sum_comp e.symm (fun a ↦ Real.negMulLog (f a))

/-- `unsplitVec` preserves Shannon entropy. -/
theorem shannonEntropy_unsplitVec {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (g : β → ℝ) :
    shannonEntropy (unsplitVec e g) = shannonEntropy g := by
  rw [unsplitVec_eq_splitVec_symm]
  exact shannonEntropy_splitVec e.symm g

/-- `splitVec` preserves `ℓ¹` norms. -/
theorem l1NormVec_splitVec {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → ℝ) :
    GameTheory.l1NormVec (splitVec e f) = GameTheory.l1NormVec f := by
  simp only [GameTheory.l1NormVec_apply, splitVec_apply]
  exact Equiv.sum_comp e.symm (fun a ↦ |f a|)

/-- `unsplitVec` preserves `ℓ¹` norms. -/
theorem l1NormVec_unsplitVec {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (g : β → ℝ) :
    GameTheory.l1NormVec (unsplitVec e g) = GameTheory.l1NormVec g := by
  rw [unsplitVec_eq_splitVec_symm]
  exact l1NormVec_splitVec e.symm g

/-- `splitMat` preserves the entrywise matrix max norm. -/
theorem norm_splitMat {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A B ℝ) : ‖splitMat eA eB Q‖ = ‖Q‖ := by
  refine le_antisymm ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr fun a' ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr fun b' ↦ by
        rw [Real.norm_eq_abs, splitMat_apply]
        exact abs_matrix_entry_le_norm Q (eA.symm a') (eB.symm b')
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg (splitMat eA eB Q))).mpr fun a ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg (splitMat eA eB Q))).mpr fun b ↦ by
        have h := abs_matrix_entry_le_norm (splitMat eA eB Q) (eA a) (eB b)
        simpa [Real.norm_eq_abs] using h

/-- `unsplitMat` preserves the entrywise matrix max norm. -/
theorem norm_unsplitMat {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A' B' ℝ) : ‖unsplitMat eA eB Q‖ = ‖Q‖ := by
  rw [unsplitMat_eq_splitMat_symm]
  exact norm_splitMat eA.symm eB.symm Q

/-- `splitMat` preserves the squared Frobenius norm. -/
theorem matrixFrobSq_splitMat {A B A' B' : Type*} [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A B ℝ) :
    matrixFrobSq (splitMat eA eB Q) = matrixFrobSq Q := by
  simp only [matrixFrobSq_def, splitMat_apply]
  refine (Equiv.sum_comp eA.symm fun a ↦ ∑ b' : B', Q a (eB.symm b') ^ 2).trans
    (Finset.sum_congr rfl fun a _ ↦ ?_)
  exact Equiv.sum_comp eB.symm (fun b ↦ Q a b ^ 2)

/-- `splitMat` preserves bilinear matrix payoffs. -/
theorem matrixPayoff_splitMat {A B A' B' : Type*} [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A B ℝ)
    (g : A → ℝ) (h : B → ℝ) :
    matrixPayoff (splitMat eA eB Q) (splitVec eA g) (splitVec eB h) = matrixPayoff Q g h := by
  simp only [matrixPayoff_def, splitMat_apply, splitVec_apply]
  refine (Equiv.sum_comp eA.symm
      fun a ↦ ∑ b' : B', g a * Q a (eB.symm b') * h (eB.symm b')).trans
    (Finset.sum_congr rfl fun a _ ↦ ?_)
  exact Equiv.sum_comp eB.symm (fun b ↦ g a * Q a b * h b)

/-- `unsplitMat` preserves bilinear matrix payoffs. -/
theorem matrixPayoff_unsplitMat {A B A' B' : Type*} [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A' B' ℝ)
    (g : A' → ℝ) (h : B' → ℝ) :
    matrixPayoff (unsplitMat eA eB Q) (unsplitVec eA g) (unsplitVec eB h) =
      matrixPayoff Q g h := by
  rw [unsplitMat_eq_splitMat_symm, unsplitVec_eq_splitVec_symm, unsplitVec_eq_splitVec_symm]
  exact matrixPayoff_splitMat eA.symm eB.symm Q g h

/-- `splitMat` preserves entropy-regularized matrix payoffs. -/
theorem entrRegMatrixPayoff_splitMat {A B A' B' : Type*} [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A B ℝ) (τ : ℝ)
    (g : A → ℝ) (h : B → ℝ) :
    entrRegMatrixPayoff (splitMat eA eB Q) τ (splitVec eA g) (splitVec eB h) =
      entrRegMatrixPayoff Q τ g h := by
  simp only [entrRegMatrixPayoff_def, matrixPayoff_splitMat, shannonEntropy_splitVec]

/-- `unsplitMat` preserves entropy-regularized matrix payoffs. -/
theorem entrRegMatrixPayoff_unsplitMat {A B A' B' : Type*} [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A' B' ℝ) (τ : ℝ)
    (g : A' → ℝ) (h : B' → ℝ) :
    entrRegMatrixPayoff (unsplitMat eA eB Q) τ (unsplitVec eA g) (unsplitVec eB h) =
      entrRegMatrixPayoff Q τ g h := by
  rw [unsplitMat_eq_splitMat_symm, unsplitVec_eq_splitVec_symm, unsplitVec_eq_splitVec_symm]
  exact entrRegMatrixPayoff_splitMat eA.symm eB.symm Q τ g h

/-- `splitMat` preserves the entropy-regularized matrix saddle point for `τ > 0`. -/
theorem entrRegMatrixSaddle_splitMat {A B A' B' : Type*} [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] [Nonempty A] [Nonempty B]
    (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 < τ) :
    entrRegMatrixSaddle (splitMat eA eB Q) τ =
      (splitVec eA (entrRegMatrixSaddle Q τ).1, splitVec eB (entrRegMatrixSaddle Q τ).2) := by
  obtain ⟨hg, hh, hs⟩ := entrRegMatrixSaddle_spec Q hτ.le
  have hs' : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (GameTheory.regMatrixPayoff negShannonEntropy negShannonEntropy τ (splitMat eA eB Q))
      (splitVec eA (entrRegMatrixSaddle Q τ).1) (splitVec eB (entrRegMatrixSaddle Q τ).2) := by
    intro p' hp' q' hq'
    rw [← entrRegMatrixPayoff_eq_regMatrixPayoff]
    have hp_eq : p' = splitVec eA (unsplitVec eA p') := (splitVec_unsplitVec eA p').symm
    have hq_eq : q' = splitVec eB (unsplitVec eB q') := (splitVec_unsplitVec eB q').symm
    rw [hq_eq, entrRegMatrixPayoff_splitMat, hp_eq, entrRegMatrixPayoff_splitMat]
    exact hs _ ((isProbDist_unsplitVec_iff eA p').mpr hp') _
      ((isProbDist_unsplitVec_iff eB q').mpr hq')
  rw [entrRegMatrixSaddle_def]
  exact GameTheory.regMatrixSaddle_eq_of_isSaddlePointOn one_pos hτ
    isStronglyConvexWrt_l1NormVec_negShannonEntropy isStronglyConvexWrt_l1NormVec_negShannonEntropy
    continuous_negShannonEntropy.continuousOn continuous_negShannonEntropy.continuousOn
    ((isProbDist_splitVec_iff eA _).mpr hg) ((isProbDist_splitVec_iff eB _).mpr hh) hs'

/-- `unsplitMat` preserves the entropy-regularized matrix saddle point for `τ > 0`. -/
theorem entrRegMatrixSaddle_unsplitMat {A B A' B' : Type*} [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] [Nonempty A'] [Nonempty B']
    (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A' B' ℝ) {τ : ℝ} (hτ : 0 < τ) :
    entrRegMatrixSaddle (unsplitMat eA eB Q) τ =
      (unsplitVec eA (entrRegMatrixSaddle Q τ).1,
        unsplitVec eB (entrRegMatrixSaddle Q τ).2) := by
  rw [unsplitMat_eq_splitMat_symm, unsplitVec_eq_splitVec_symm, unsplitVec_eq_splitVec_symm]
  exact entrRegMatrixSaddle_splitMat eA.symm eB.symm Q hτ

/-- `splitMat` preserves the entropy-regularized matrix game value for `τ ≥ 0`. -/
theorem entrRegMatrixValue_splitMat {A B A' B' : Type*} [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] [Nonempty A] [Nonempty B]
    (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A B ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    entrRegMatrixValue (splitMat eA eB Q) τ = entrRegMatrixValue Q τ := by
  obtain ⟨hg, hh, hs⟩ := entrRegMatrixSaddle_spec Q hτ
  have hs' : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (GameTheory.regMatrixPayoff negShannonEntropy negShannonEntropy τ (splitMat eA eB Q))
      (splitVec eA (entrRegMatrixSaddle Q τ).1) (splitVec eB (entrRegMatrixSaddle Q τ).2) := by
    intro p' hp' q' hq'
    rw [← entrRegMatrixPayoff_eq_regMatrixPayoff]
    have hp_eq : p' = splitVec eA (unsplitVec eA p') := (splitVec_unsplitVec eA p').symm
    have hq_eq : q' = splitVec eB (unsplitVec eB q') := (splitVec_unsplitVec eB q').symm
    rw [hq_eq, entrRegMatrixPayoff_splitMat, hp_eq, entrRegMatrixPayoff_splitMat]
    exact hs _ ((isProbDist_unsplitVec_iff eA p').mpr hp') _
      ((isProbDist_unsplitVec_iff eB q').mpr hq')
  have h1 := (GameTheory.maximinValue_eq_and_regMatrixValue_eq_of_isSaddlePointOn
    continuous_negShannonEntropy.continuousOn continuous_negShannonEntropy.continuousOn
    ((isProbDist_splitVec_iff eA _).mpr hg) ((isProbDist_splitVec_iff eB _).mpr hh) hs').2
  have h2 := (GameTheory.maximinValue_eq_and_regMatrixValue_eq_of_isSaddlePointOn
    continuous_negShannonEntropy.continuousOn continuous_negShannonEntropy.continuousOn hg hh
    (by simpa only [entrRegMatrixPayoff_eq_regMatrixPayoff] using hs)).2
  rw [← entrRegMatrixValue_def, ← entrRegMatrixPayoff_eq_regMatrixPayoff,
    entrRegMatrixPayoff_splitMat] at h1
  rw [← entrRegMatrixValue_def, ← entrRegMatrixPayoff_eq_regMatrixPayoff] at h2
  linarith

/-- `unsplitMat` preserves the entropy-regularized matrix game value for `τ ≥ 0`. -/
theorem entrRegMatrixValue_unsplitMat {A B A' B' : Type*} [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] [Nonempty A'] [Nonempty B']
    (eA : A ≃ A') (eB : B ≃ B') (Q : Matrix A' B' ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    entrRegMatrixValue (unsplitMat eA eB Q) τ = entrRegMatrixValue Q τ := by
  rw [unsplitMat_eq_splitMat_symm]
  exact entrRegMatrixValue_splitMat eA.symm eB.symm Q hτ

/-- `unsplitVec` preserves `softmax`. -/
theorem unsplitVec_softmax {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (z : β → ℝ) :
    unsplitVec e (softmax z) = softmax (unsplitVec e z) := by
  ext a
  rw [unsplitVec_apply, softmax_apply, softmax_apply, unsplitVec_apply]
  congr 1
  exact (Equiv.sum_comp e (fun b ↦ Real.exp (z b))).symm

/-- `splitVec` preserves `softmax`. -/
theorem splitVec_softmax {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (z : α → ℝ) :
    splitVec e (softmax z) = softmax (splitVec e z) :=
  unsplitVec_softmax e.symm z

end SplitTransport

/-! ### 2. Generalized `ℓ²` FA parameter sensitivity without `[Nonempty R₁] [Nonempty R₂]` -/

section GeneralizedFASensitivity

private lemma l2NormSq_param_diff_aux_loc {C B A' B' : Type*} [Fintype C] [Fintype B] [Fintype A']
    [Fintype B'] (Md M₂ : Matrix C B ℝ) (Q₁ Q₂ : Matrix A' B' ℝ) (v₁ v₂ : B → ℝ)
    (hv₁ : IsProbDist v₁) {τ : ℝ} (sgn : ℝ) (hτ : 0 < τ) (hsgn : sgn ^ 2 = 1)
    (hv : l1NormVec (v₁ - v₂) ≤ (2 / τ) * ‖Q₁ - Q₂‖) :
    l2NormSq ((sgn * τ⁻¹) • (Md *ᵥ v₁ + M₂ *ᵥ (v₁ - v₂))) ≤
      (2 / τ ^ 2) * (matrixFrobSq Md + (4 / τ ^ 2) * matrixFrobSq M₂ * matrixFrobSq (Q₁ - Q₂)) := by
  rw [l2NormSq_smul, mul_pow, hsgn, one_mul, inv_pow]
  have hpar : l2NormSq (Md *ᵥ v₁ + M₂ *ᵥ (v₁ - v₂)) + l2NormSq (Md *ᵥ v₁ - M₂ *ᵥ (v₁ - v₂)) =
      2 * l2NormSq (Md *ᵥ v₁) + 2 * l2NormSq (M₂ *ᵥ (v₁ - v₂)) := by
    simp only [l2NormSq_apply, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hb₁ : l2NormSq (Md *ᵥ v₁) ≤ matrixFrobSq Md := by
    simpa [l1NormVec_of_isProbDist hv₁] using l2NormSq_mulVec_le_frobSq_mul_l1 Md v₁
  have hsq : l1NormVec (v₁ - v₂) ^ 2 ≤ (4 / τ ^ 2) * matrixFrobSq (Q₁ - Q₂) := by
    have h1 := pow_le_pow_left₀ (l1NormVec_nonneg _) hv 2
    have h2 : ‖Q₁ - Q₂‖ ^ 2 ≤ matrixFrobSq (Q₁ - Q₂) := matrixFrobNorm_sq (Q₁ - Q₂) ▸
      pow_le_pow_left₀ (norm_nonneg _) (matrixMaxNorm_le_frobNorm _) 2
    nlinarith [div_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (sq_nonneg τ),
      show ((2 / τ) * ‖Q₁ - Q₂‖) ^ 2 = (4 / τ ^ 2) * ‖Q₁ - Q₂‖ ^ 2 by ring]
  have hb₂ := (l2NormSq_mulVec_le_frobSq_mul_l1 M₂ (v₁ - v₂)).trans
    (mul_le_mul_of_nonneg_left hsq (matrixFrobSq_nonneg _))
  exact (mul_le_mul_of_nonneg_left (show l2NormSq (Md *ᵥ v₁ + M₂ *ᵥ (v₁ - v₂)) ≤
      2 * matrixFrobSq Md + 2 * (matrixFrobSq M₂ * ((4 / τ ^ 2) * matrixFrobSq (Q₁ - Q₂))) by
      linarith [l2NormSq_nonneg (Md *ᵥ v₁ - M₂ *ᵥ (v₁ - v₂))])
    (by positivity)).trans_eq (by field_simp [hτ.ne'])

/-- State-varying heterogeneous `ℓ²` FA equilibrium parameter sensitivity without requiring
`[Nonempty R₁] [Nonempty R₂]`. -/
theorem l2NormSq_onpgFALimit_sub_le_gen {D₁ R₁ D₂ R₂ : Type*} [Fintype D₁] [Fintype R₁]
    [DecidableEq D₁] [Fintype D₂] [Fintype R₂] [DecidableEq D₂]
    [Nonempty (D₁ ⊕ R₁)] [Nonempty (D₂ ⊕ R₂)] (M₁ : Matrix D₁ D₁ ℝ) (M₂ : Matrix D₂ D₂ ℝ)
    (Q₁ Q₂ : Matrix (D₁ ⊕ R₁) (D₂ ⊕ R₂) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let z₁ := entrRegMatrixSaddle (mgFAProjQ Q₁) τ
    let z₂ := entrRegMatrixSaddle (mgFAProjQ Q₂) τ
    let L₁ := leftInvBlock (R := R₁) M₁ * pTildeMatrix D₁ R₁
    let L₂ := leftInvBlock (R := R₂) M₂ * pTildeMatrix D₂ R₂
    l2NormSq (onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q₁ τ z₁.2 -
        onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q₂ τ z₂.2) ≤
      (2 / τ ^ 2) * (matrixFrobSq (L₁ * (Q₁ - Q₂)) +
        (4 / τ ^ 2) * matrixFrobSq (L₁ * Q₂) * matrixFrobSq (Q₁ - Q₂)) ∧
    l2NormSq (onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q₁ τ z₁.1 -
        onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q₂ τ z₂.1) ≤
      (2 / τ ^ 2) * (matrixFrobSq (L₂ * (Q₁ - Q₂)ᵀ) +
        (4 / τ ^ 2) * matrixFrobSq (L₂ * Q₂ᵀ) * matrixFrobSq (Q₁ - Q₂)) := by
  intro z₁ z₂ L₁ L₂
  have hl1 := (lemma_smooth_wrtQ_FA_gen Q₁ Q₂ hτ).1
  refine ⟨?_, ?_⟩
  · rw [show onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q₁ τ z₁.2 -
        onpgFALimitTheta (R₁ := R₁) (R₂ := R₂) M₁ Q₂ τ z₂.2 =
        ((-1 : ℝ) * τ⁻¹) • ((L₁ * (Q₁ - Q₂)) *ᵥ z₁.2 + (L₁ * Q₂) *ᵥ (z₁.2 - z₂.2)) by
      ext i; simp only [onpgFALimitTheta_apply, L₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mul_sub, Matrix.sub_mulVec, Matrix.mulVec_sub, div_eq_inv_mul]; ring]
    exact l2NormSq_param_diff_aux_loc (L₁ * (Q₁ - Q₂)) (L₁ * Q₂) Q₁ Q₂ z₁.2 z₂.2
      (entrRegMatrixSaddle_spec (mgFAProjQ Q₁) hτ.le).2.1 (-1) hτ neg_one_sq
      (by linarith [l1NormVec_nonneg (z₁.1 - z₂.1)])
  · rw [show onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q₁ τ z₁.1 -
        onpgFALimitNu (R₁ := R₁) (R₂ := R₂) M₂ Q₂ τ z₂.1 =
        ((1 : ℝ) * τ⁻¹) • ((L₂ * (Q₁ - Q₂)ᵀ) *ᵥ z₁.1 + (L₂ * Q₂ᵀ) *ᵥ (z₁.1 - z₂.1)) by
      ext j; simp only [onpgFALimitNu_apply, L₂, Matrix.transpose_sub, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mul_sub, Matrix.sub_mulVec, Matrix.mulVec_sub,
        div_eq_inv_mul]; ring]
    exact l2NormSq_param_diff_aux_loc (L₂ * (Q₁ - Q₂)ᵀ) (L₂ * Q₂ᵀ) Q₁ Q₂ z₁.1 z₂.1
      (entrRegMatrixSaddle_spec (mgFAProjQ Q₁) hτ.le).1 1 hτ (one_pow 2)
      (by linarith [l1NormVec_nonneg (z₁.2 - z₂.2)])

end GeneralizedFASensitivity

end Papers.arxiv_2210_12812
