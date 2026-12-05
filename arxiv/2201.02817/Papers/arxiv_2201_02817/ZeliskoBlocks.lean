module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Bovdi, V. P. Shchedryk, "Generating
   solutions of a linear equation and structure of elements of the Zelisko group II",
   arXiv:2201.02817, https://arxiv.org/abs/2201.02817. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2201_02817.ZeliskoGroup

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Int.Basic

/-!
# Explicit Block-Matrix Characterizations of the Zelisko Group

This module formalizes the explicit block-matrix decompositions of Theorem 1 (parts (i)–(v) and
Equations (6)–(8)) of V. A. Bovdi and V. P. Shchedryk (`arXiv:2201.02817v1`) over the quotient
ring $R / (m)$ of a Bézout domain $R$ of almost stable range one ($m \neq 0$), together with a
counterexample to the base-ring unit condition printed in part (v) and a concrete non-degenerate
witness for the general $3 \times 3$ block case (i) over $\mathbb{Z} / (12)$.

## Main declarations

- `finSplit2`, `finSplit3`, `fromBlocks3x3`: order-preserving `Fin` index splittings and explicit
  $3 \times 3$ block-matrix assembly via nested `Matrix.fromBlocks`, `Matrix.fromRows`, and
  `Matrix.fromCols`.
- `blockH21`, `blockH22`, `blockH32`: structured block builders corresponding to the row-scaled,
  telescoping subdiagonal-scaled, and annihilator column-scaled blocks of a Zelisko-group element.
- `theorem1_case_i`, `theorem1_case_ii`, `theorem1_case_iii`, `theorem1_case_iv`,
  `theorem1_case_v`: explicit block-matrix characterizations for all five cases of Theorem 1.
- `counterexample_theorem1_case_v_base_ring_units`: counterexample over $R = \mathbb{Z}$, $m = 5$
  demonstrating that the diagonal blocks in Case (v) range over $\mathrm{GL}_s(R / (m))$ rather
  than lifts from $\mathrm{GL}_s(R)$.
- `nonvacuous_theorem1_case_i_int_mod12`: concrete non-diagonal element of $\mathbf{G}_\Phi$ over
  $\mathbb{Z} / (12)$ with $n = 4$, $p = 1$, $k = 3$ and nonzero entries across all three
  structured lower blocks.

All theorems are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2201_02817

public section

/-! ### Order-preserving `Fin` splits and explicit block builders -/

section BlockBuilders

/-- Order-preserving equivalence splitting `Fin n` into the first `p` indices and the remaining
`n - p` indices when `p ≤ n`. -/
def finSplit2 {p n : ℕ} (hpn : p ≤ n) : Fin p ⊕ Fin (n - p) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hpn))

/-- Unapplied unfolding identity for `finSplit2`. -/
theorem finSplit2_def {p n : ℕ} (hpn : p ≤ n) :
    finSplit2 hpn = finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hpn)) := by
  rfl

/-- Underlying natural-number index of `finSplit2` on the left summand `Fin p`. -/
@[simp]
theorem finSplit2_inl_val {p n : ℕ} (hpn : p ≤ n) (a : Fin p) :
    (finSplit2 hpn (Sum.inl a)).1 = a.1 := by
  simp [finSplit2_def]

/-- Underlying natural-number index of `finSplit2` on the right summand `Fin (n - p)`. -/
@[simp]
theorem finSplit2_inr_val {p n : ℕ} (hpn : p ≤ n) (b : Fin (n - p)) :
    (finSplit2 hpn (Sum.inr b)).1 = p + b.1 := by
  simp [finSplit2_def]

/-- Order-preserving equivalence splitting `Fin n` into three consecutive blocks of sizes `p`,
`k - p`, and `n - k` when `p ≤ k` and `k ≤ n`. -/
def finSplit3 {p k n : ℕ} (hpk : p ≤ k) (hkn : k ≤ n) :
    (Fin p ⊕ Fin (k - p)) ⊕ Fin (n - k) ≃ Fin n :=
  (Equiv.sumCongr (finSplit2 hpk) (Equiv.refl _)).trans (finSplit2 hkn)

/-- Unapplied unfolding identity for `finSplit3`. -/
theorem finSplit3_def {p k n : ℕ} (hpk : p ≤ k) (hkn : k ≤ n) :
    finSplit3 hpk hkn =
      (Equiv.sumCongr (finSplit2 hpk) (Equiv.refl _)).trans (finSplit2 hkn) := by
  rfl

/-- Underlying natural-number index of `finSplit3` on the first block `Fin p`. -/
@[simp]
theorem finSplit3_inl_inl_val {p k n : ℕ} (hpk : p ≤ k) (hkn : k ≤ n) (a : Fin p) :
    (finSplit3 hpk hkn (Sum.inl (Sum.inl a))).1 = a.1 := by
  simp [finSplit3_def]

/-- Underlying natural-number index of `finSplit3` on the middle block `Fin (k - p)`. -/
@[simp]
theorem finSplit3_inl_inr_val {p k n : ℕ} (hpk : p ≤ k) (hkn : k ≤ n) (b : Fin (k - p)) :
    (finSplit3 hpk hkn (Sum.inl (Sum.inr b))).1 = p + b.1 := by
  simp [finSplit3_def]

/-- Underlying natural-number index of `finSplit3` on the third block `Fin (n - k)`. -/
@[simp]
theorem finSplit3_inr_val {p k n : ℕ} (hpk : p ≤ k) (hkn : k ≤ n) (c : Fin (n - k)) :
    (finSplit3 hpk hkn (Sum.inr c)).1 = k + c.1 := by
  simp [finSplit3_def]

section FromBlocks3x3

variable {m₁ m₂ m₃ n₁ n₂ n₃ α : Type*}
  (A₁₁ : Matrix m₁ n₁ α) (A₁₂ : Matrix m₁ n₂ α) (A₁₃ : Matrix m₁ n₃ α)
  (A₂₁ : Matrix m₂ n₁ α) (A₂₂ : Matrix m₂ n₂ α) (A₂₃ : Matrix m₂ n₃ α)
  (A₃₁ : Matrix m₃ n₁ α) (A₃₂ : Matrix m₃ n₂ α) (A₃₃ : Matrix m₃ n₃ α)

/-- Assembly of a $3 \times 3$ partitioned matrix on `(m₁ ⊕ m₂) ⊕ m₃` by `(n₁ ⊕ n₂) ⊕ n₃` from
its nine constituent blocks via nested `Matrix.fromBlocks`, `Matrix.fromRows`, and
`Matrix.fromCols`. -/
def fromBlocks3x3 : Matrix ((m₁ ⊕ m₂) ⊕ m₃) ((n₁ ⊕ n₂) ⊕ n₃) α :=
  Matrix.fromBlocks
    (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
    (Matrix.fromRows A₁₃ A₂₃)
    (Matrix.fromCols A₃₁ A₃₂)
    A₃₃

/-- Unapplied unfolding identity for `fromBlocks3x3`. -/
theorem fromBlocks3x3_def :
    fromBlocks3x3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ =
      Matrix.fromBlocks (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
        (Matrix.fromRows A₁₃ A₂₃) (Matrix.fromCols A₃₁ A₃₂) A₃₃ := by rfl

/-- Evaluation of `fromBlocks3x3` on block `(1, 1)`. -/
@[simp]
theorem fromBlocks3x3_apply_11 (i : m₁) (j : n₁) :
    fromBlocks3x3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = A₁₁ i j := by rfl

/-- Evaluation of `fromBlocks3x3` on block `(1, 2)`. -/
@[simp]
theorem fromBlocks3x3_apply_12 (i : m₁) (j : n₂) :
    fromBlocks3x3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) = A₁₂ i j := by rfl

/-- Evaluation of `fromBlocks3x3` on block `(1, 3)`. -/
@[simp]
theorem fromBlocks3x3_apply_13 (i : m₁) (j : n₃) :
    fromBlocks3x3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inl (Sum.inl i)) (Sum.inr j) = A₁₃ i j := by rfl

/-- Evaluation of `fromBlocks3x3` on block `(2, 1)`. -/
@[simp]
theorem fromBlocks3x3_apply_21 (i : m₂) (j : n₁) :
    fromBlocks3x3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) = A₂₁ i j := by rfl

/-- Evaluation of `fromBlocks3x3` on block `(2, 2)`. -/
@[simp]
theorem fromBlocks3x3_apply_22 (i : m₂) (j : n₂) :
    fromBlocks3x3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) = A₂₂ i j := by rfl

/-- Evaluation of `fromBlocks3x3` on block `(2, 3)`. -/
@[simp]
theorem fromBlocks3x3_apply_23 (i : m₂) (j : n₃) :
    fromBlocks3x3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inl (Sum.inr i)) (Sum.inr j) = A₂₃ i j := by rfl

/-- Evaluation of `fromBlocks3x3` on block `(3, 1)`. -/
@[simp]
theorem fromBlocks3x3_apply_31 (i : m₃) (j : n₁) :
    fromBlocks3x3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inr i) (Sum.inl (Sum.inl j)) = A₃₁ i j := by rfl

/-- Evaluation of `fromBlocks3x3` on block `(3, 2)`. -/
@[simp]
theorem fromBlocks3x3_apply_32 (i : m₃) (j : n₂) :
    fromBlocks3x3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inr i) (Sum.inl (Sum.inr j)) = A₃₂ i j := by rfl

/-- Evaluation of `fromBlocks3x3` on block `(3, 3)`. -/
@[simp]
theorem fromBlocks3x3_apply_33 (i : m₃) (j : n₃) :
    fromBlocks3x3 A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inr i) (Sum.inr j) = A₃₃ i j := by rfl

end FromBlocks3x3

/-- Structured $(k - p) \times p$ block $H_{21}$ whose $a$-th row is scaled on the left by
$\varphi_{p + a}$. -/
def blockH21 {S : Type*} [Mul S] (p k : ℕ) (φ : ℕ → S)
    (h₂₁ : Matrix (Fin (k - p)) (Fin p) S) : Matrix (Fin (k - p)) (Fin p) S :=
  Matrix.of fun a b ↦ φ (p + a.1) * h₂₁ a b

/-- Unapplied unfolding identity for `blockH21`. -/
theorem blockH21_def {S : Type*} [Mul S] (p k : ℕ) (φ : ℕ → S)
    (h₂₁ : Matrix (Fin (k - p)) (Fin p) S) :
    blockH21 p k φ h₂₁ = Matrix.of fun a b ↦ φ (p + a.1) * h₂₁ a b := by rfl

/-- Entrywise evaluation of `blockH21`. -/
@[simp, grind =]
theorem blockH21_apply {S : Type*} [Mul S] (p k : ℕ) (φ : ℕ → S)
    (h₂₁ : Matrix (Fin (k - p)) (Fin p) S) (a : Fin (k - p)) (b : Fin p) :
    blockH21 p k φ h₂₁ a b = φ (p + a.1) * h₂₁ a b := by rfl

/-- Structured $(k - p) \times (k - p)$ block $H_{22}$ whose entries below the diagonal are scaled
by `telescopingWeight δ (p + a) (p + b)` and whose entries on or above the diagonal coincide with
`h₂₂`. -/
def blockH22 {S : Type*} [CommRing S] (p k : ℕ) (δ : ℕ → S)
    (h₂₂ : Matrix (Fin (k - p)) (Fin (k - p)) S) : Matrix (Fin (k - p)) (Fin (k - p)) S :=
  Matrix.of fun a b ↦ telescopingWeight δ (p + a.1) (p + b.1) * h₂₂ a b

/-- Unapplied unfolding identity for `blockH22`. -/
theorem blockH22_def {S : Type*} [CommRing S] (p k : ℕ) (δ : ℕ → S)
    (h₂₂ : Matrix (Fin (k - p)) (Fin (k - p)) S) :
    blockH22 p k δ h₂₂ =
      Matrix.of fun a b ↦ telescopingWeight δ (p + a.1) (p + b.1) * h₂₂ a b := by rfl

/-- Entrywise evaluation of `blockH22`. -/
@[simp, grind =]
theorem blockH22_apply {S : Type*} [CommRing S] (p k : ℕ) (δ : ℕ → S)
    (h₂₂ : Matrix (Fin (k - p)) (Fin (k - p)) S) (a b : Fin (k - p)) :
    blockH22 p k δ h₂₂ a b = telescopingWeight δ (p + a.1) (p + b.1) * h₂₂ a b := by rfl

/-- When $p = 0$, `blockH22 0 n δ` coincides directly with `leftWeightedMatrix δ`. -/
theorem blockH22_zero_eq_leftWeightedMatrix {S : Type*} [CommRing S] (n : ℕ) (δ : ℕ → S)
    (h₂₂ : Matrix (Fin n) (Fin n) S) :
    blockH22 0 n δ h₂₂ = leftWeightedMatrix δ h₂₂ := by
  ext a b; simp [blockH22_apply, leftWeightedMatrix_apply]

/-- Structured $(n - k) \times (k - p)$ block $H_{32}$ whose $b$-th column is scaled on the left by
the annihilator generator $\alpha_{p + b}$. -/
def blockH32 {S : Type*} [Mul S] (p k n : ℕ) (α : ℕ → S)
    (h₃₂ : Matrix (Fin (n - k)) (Fin (k - p)) S) : Matrix (Fin (n - k)) (Fin (k - p)) S :=
  Matrix.of fun a b ↦ α (p + b.1) * h₃₂ a b

/-- Unapplied unfolding identity for `blockH32`. -/
theorem blockH32_def {S : Type*} [Mul S] (p k n : ℕ) (α : ℕ → S)
    (h₃₂ : Matrix (Fin (n - k)) (Fin (k - p)) S) :
    blockH32 p k n α h₃₂ = Matrix.of fun a b ↦ α (p + b.1) * h₃₂ a b := by rfl

/-- Entrywise evaluation of `blockH32`. -/
@[simp, grind =]
theorem blockH32_apply {S : Type*} [Mul S] (p k n : ℕ) (α : ℕ → S)
    (h₃₂ : Matrix (Fin (n - k)) (Fin (k - p)) S) (a : Fin (n - k)) (b : Fin (k - p)) :
    blockH32 p k n α h₃₂ a b = α (p + b.1) * h₃₂ a b := by rfl

end BlockBuilders

/-! ### Explicit block-matrix characterizations for parts (i)–(v) -/

section BlockCharacterizations

private theorem reindex_apply_self {m n p q α : Type*} (eₘ : m ≃ n) (eₙ : p ≃ q)
    (M : Matrix m p α) (x : m) (y : p) :
    Matrix.reindex eₘ eₙ M (eₘ x) (eₙ y) = M x y := by simp [Matrix.reindex_apply]

private theorem matrix_eq_of_apply_equiv {m n p q α : Type*} (eₘ : m ≃ n) (eₙ : p ≃ q)
    {M₁ M₂ : Matrix n q α} (h : ∀ x y, M₁ (eₘ x) (eₙ y) = M₂ (eₘ x) (eₙ y)) : M₁ = M₂ := by
  ext i j
  obtain ⟨x, rfl⟩ := eₘ.surjective i
  obtain ⟨y, rfl⟩ := eₙ.surjective j
  exact h x y

private theorem fromBlocks3x3_subblocks {m₁ m₂ m₃ n₁ n₂ n₃ α : Type*}
    (M : Matrix ((m₁ ⊕ m₂) ⊕ m₃) ((n₁ ⊕ n₂) ⊕ n₃) α) :
    fromBlocks3x3
        (Matrix.of fun i j ↦ M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)))
        (Matrix.of fun i j ↦ M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)))
        (Matrix.of fun i j ↦ M (Sum.inl (Sum.inl i)) (Sum.inr j))
        (Matrix.of fun i j ↦ M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)))
        (Matrix.of fun i j ↦ M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)))
        (Matrix.of fun i j ↦ M (Sum.inl (Sum.inr i)) (Sum.inr j))
        (Matrix.of fun i j ↦ M (Sum.inr i) (Sum.inl (Sum.inl j)))
        (Matrix.of fun i j ↦ M (Sum.inr i) (Sum.inl (Sum.inr j)))
        (Matrix.of fun i j ↦ M (Sum.inr i) (Sum.inr j)) = M := by
  ext ((i₁ | i₂) | i₃) ((j₁ | j₂) | j₃) <;> rfl

private theorem zeliskoFormMatrix_reindex_fromBlocks3x3 {S : Type*} [CommRing S] {n p k : ℕ}
    (hpk : p ≤ k) (hkn : k ≤ n) (φ δ α : ℕ → S)
    (H₁₁ : Matrix (Fin p) (Fin p) S) (H₁₂ : Matrix (Fin p) (Fin (k - p)) S)
    (H₁₃ : Matrix (Fin p) (Fin (n - k)) S) (h₂₁ : Matrix (Fin (k - p)) (Fin p) S)
    (h₂₂ : Matrix (Fin (k - p)) (Fin (k - p)) S) (H₂₃ : Matrix (Fin (k - p)) (Fin (n - k)) S)
    (H₃₁ : Matrix (Fin (n - k)) (Fin p) S) (h₃₂ : Matrix (Fin (n - k)) (Fin (k - p)) S)
    (H₃₃ : Matrix (Fin (n - k)) (Fin (n - k)) S) :
    zeliskoFormMatrix p k φ δ α
        (Matrix.reindex (finSplit3 hpk hkn) (finSplit3 hpk hkn)
          (fromBlocks3x3 H₁₁ H₁₂ H₁₃ h₂₁ h₂₂ H₂₃ H₃₁ h₃₂ H₃₃)) =
      Matrix.reindex (finSplit3 hpk hkn) (finSplit3 hpk hkn)
        (fromBlocks3x3 H₁₁ H₁₂ H₁₃ (blockH21 p k φ h₂₁) (blockH22 p k δ h₂₂) H₂₃
          0 (blockH32 p k n α h₃₂) H₃₃) := by
  refine matrix_eq_of_apply_equiv (finSplit3 hpk hkn) (finSplit3 hpk hkn) fun x y ↦ ?_
  rw [reindex_apply_self]
  rcases x with (x₁ | x₂) | x₃ <;> rcases y with (y₁ | y₂) | y₃
  · rw [zeliskoFormMatrix_of_row_lt φ δ α _ (by simp [x₁.2]), reindex_apply_self]; rfl
  · rw [zeliskoFormMatrix_of_row_lt φ δ α _ (by simp [x₁.2]), reindex_apply_self]; rfl
  · rw [zeliskoFormMatrix_of_row_lt φ δ α _ (by simp [x₁.2]), reindex_apply_self]; rfl
  · rw [zeliskoFormMatrix_block21 φ δ α _ (by simp) (by simp; omega) (by simp [y₁.2]),
      reindex_apply_self]; simp
  · rw [zeliskoFormMatrix_block22 φ δ α _ (by simp; omega) (by simp), reindex_apply_self]; simp
  · rw [zeliskoFormMatrix_of_col_ge φ δ α _ _ (by simp; omega) (by simp), reindex_apply_self]; rfl
  · rw [zeliskoFormMatrix_block31 φ δ α _ (by simp; omega) (by simp) (by simp [y₁.2])]; rfl
  · rw [zeliskoFormMatrix_block32 φ δ α _ (by simp) (by simp) (by simp; omega),
      reindex_apply_self]; simp
  · rw [zeliskoFormMatrix_of_col_ge φ δ α _ _ (by simp; omega) (by simp), reindex_apply_self]; rfl

private theorem zeliskoFormMatrix_zero_reindex_fromBlocks {S : Type*} [CommRing S] {n k : ℕ}
    (hkn : k ≤ n) (φ δ α : ℕ → S)
    (h₂₂ : Matrix (Fin k) (Fin k) S) (H₂₃ : Matrix (Fin k) (Fin (n - k)) S)
    (h₃₂ : Matrix (Fin (n - k)) (Fin k) S) (H₃₃ : Matrix (Fin (n - k)) (Fin (n - k)) S) :
    zeliskoFormMatrix 0 k φ δ α
        (Matrix.reindex (finSplit2 hkn) (finSplit2 hkn) (Matrix.fromBlocks h₂₂ H₂₃ h₃₂ H₃₃)) =
      Matrix.reindex (finSplit2 hkn) (finSplit2 hkn)
        (Matrix.fromBlocks (blockH22 0 k δ h₂₂) H₂₃ (blockH32 0 k n α h₃₂) H₃₃) := by
  refine matrix_eq_of_apply_equiv (finSplit2 hkn) (finSplit2 hkn) fun x y ↦ ?_
  rw [reindex_apply_self]
  rcases x with x₂ | x₃ <;> rcases y with y₂ | y₃
  · rw [zeliskoFormMatrix_block22 φ δ α _ (by simp [x₂.2]) (Nat.zero_le _), reindex_apply_self]
    simp
  · rw [zeliskoFormMatrix_of_col_ge φ δ α _ _ (Nat.zero_le _) (by simp), reindex_apply_self]; rfl
  · rw [zeliskoFormMatrix_block32 φ δ α _ (by simp) (Nat.zero_le _) (by simp [y₂.2]),
      reindex_apply_self]; simp
  · rw [zeliskoFormMatrix_of_col_ge φ δ α _ _ (Nat.zero_le _) (by simp), reindex_apply_self]; rfl

private theorem zeliskoFormMatrix_right_reindex_fromBlocks {S : Type*} [CommRing S] {n p : ℕ}
    (hpn : p ≤ n) (φ δ α : ℕ → S)
    (H₁₁ : Matrix (Fin p) (Fin p) S) (H₁₂ : Matrix (Fin p) (Fin (n - p)) S)
    (h₂₁ : Matrix (Fin (n - p)) (Fin p) S) (h₂₂ : Matrix (Fin (n - p)) (Fin (n - p)) S) :
    zeliskoFormMatrix p n φ δ α
        (Matrix.reindex (finSplit2 hpn) (finSplit2 hpn) (Matrix.fromBlocks H₁₁ H₁₂ h₂₁ h₂₂)) =
      Matrix.reindex (finSplit2 hpn) (finSplit2 hpn)
        (Matrix.fromBlocks H₁₁ H₁₂ (blockH21 p n φ h₂₁) (blockH22 p n δ h₂₂)) := by
  refine matrix_eq_of_apply_equiv (finSplit2 hpn) (finSplit2 hpn) fun x y ↦ ?_
  rw [reindex_apply_self]
  rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
  · rw [zeliskoFormMatrix_of_row_lt φ δ α _ (by simp [x₁.2]), reindex_apply_self]; rfl
  · rw [zeliskoFormMatrix_of_row_lt φ δ α _ (by simp [x₁.2]), reindex_apply_self]; rfl
  · rw [zeliskoFormMatrix_block21 φ δ α _ (by simp) (by simp; omega) (by simp [y₁.2]),
      reindex_apply_self]; simp
  · rw [zeliskoFormMatrix_block22 φ δ α _ (by simp; omega) (by simp), reindex_apply_self]; simp

/-- General $3 \times 3$ block-matrix characterization of the Zelisko group of
$\mathrm{diag}(1, \ldots, 1, \varphi_p, \ldots, \varphi_{k-1}, 0, \ldots, 0)$ over $R / (m)$ when
$p < k \le n$. -/
theorem theorem1_case_i {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm0 : m ≠ 0) {n p k : ℕ}
    (hpk : p < k) (hkn : k ≤ n) {φ δ α : ℕ → R ⧸ Ideal.span {m}}
    (hδ : ∀ r, p ≤ r → r + 1 < k → IsGeneratingSolution (φ r) (φ (r + 1)) (δ r))
    (hα : ∀ j, p ≤ j → j < k →
      (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {φ j} = Ideal.span {α j})
    (H : Matrix.GeneralLinearGroup (Fin n) (R ⧸ Ideal.span {m})) :
    H ∈ zeliskoGroup (Matrix.diagonal (zeliskoDiag p k φ)) ↔
      ∃ (H₁₁ : Matrix (Fin p) (Fin p) (R ⧸ Ideal.span {m}))
        (H₁₂ : Matrix (Fin p) (Fin (k - p)) (R ⧸ Ideal.span {m}))
        (H₁₃ : Matrix (Fin p) (Fin (n - k)) (R ⧸ Ideal.span {m}))
        (h₂₁ : Matrix (Fin (k - p)) (Fin p) (R ⧸ Ideal.span {m}))
        (h₂₂ : Matrix (Fin (k - p)) (Fin (k - p)) (R ⧸ Ideal.span {m}))
        (H₂₃ : Matrix (Fin (k - p)) (Fin (n - k)) (R ⧸ Ideal.span {m}))
        (h₃₂ : Matrix (Fin (n - k)) (Fin (k - p)) (R ⧸ Ideal.span {m}))
        (H₃₃ : Matrix (Fin (n - k)) (Fin (n - k)) (R ⧸ Ideal.span {m})),
        (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) =
          Matrix.reindex (finSplit3 hpk.le hkn) (finSplit3 hpk.le hkn)
            (fromBlocks3x3 H₁₁ H₁₂ H₁₃ (blockH21 p k φ h₂₁) (blockH22 p k δ h₂₂) H₂₃
              0 (blockH32 p k n α h₃₂) H₃₃) := by
  rw [mem_zeliskoGroup_zeliskoDiag_iff hm0 hpk hδ hα H]
  let e := finSplit3 hpk.le hkn
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hH⟩
    let B := h.submatrix e e
    have hh : h = Matrix.reindex e e B := by ext i j; simp [B, Matrix.reindex_apply]
    rw [hh, ← fromBlocks3x3_subblocks B,
      zeliskoFormMatrix_reindex_fromBlocks3x3 hpk.le hkn] at hH
    exact ⟨_, _, _, _, _, _, _, _, hH⟩
  · rintro ⟨H₁₁, H₁₂, H₁₃, h₂₁, h₂₂, H₂₃, h₃₂, H₃₃, hH⟩
    refine ⟨Matrix.reindex e e (fromBlocks3x3 H₁₁ H₁₂ H₁₃ h₂₁ h₂₂ H₂₃ 0 h₃₂ H₃₃), ?_⟩
    rw [hH, zeliskoFormMatrix_reindex_fromBlocks3x3 hpk.le hkn]

/-- Two-by-two block-matrix characterization of the Zelisko group of
$\mathrm{diag}(\varphi_0, \ldots, \varphi_{k-1}, 0, \ldots, 0)$ over $R / (m)$ when the leading
unit block is absent ($p = 0$, $0 < k \le n$). -/
theorem theorem1_case_ii {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm0 : m ≠ 0) {n k : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) {φ δ α : ℕ → R ⧸ Ideal.span {m}}
    (hδ : ∀ r, r + 1 < k → IsGeneratingSolution (φ r) (φ (r + 1)) (δ r))
    (hα : ∀ j, j < k →
      (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {φ j} = Ideal.span {α j})
    (H : Matrix.GeneralLinearGroup (Fin n) (R ⧸ Ideal.span {m})) :
    H ∈ zeliskoGroup (Matrix.diagonal (zeliskoDiag 0 k φ)) ↔
      ∃ (h₂₂ : Matrix (Fin k) (Fin k) (R ⧸ Ideal.span {m}))
        (H₂₃ : Matrix (Fin k) (Fin (n - k)) (R ⧸ Ideal.span {m}))
        (h₃₂ : Matrix (Fin (n - k)) (Fin k) (R ⧸ Ideal.span {m}))
        (H₃₃ : Matrix (Fin (n - k)) (Fin (n - k)) (R ⧸ Ideal.span {m})),
        (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) =
          Matrix.reindex (finSplit2 hkn) (finSplit2 hkn)
            (Matrix.fromBlocks (blockH22 0 k δ h₂₂) H₂₃ (blockH32 0 k n α h₃₂) H₃₃) := by
  rw [mem_zeliskoGroup_zeliskoDiag_iff hm0 hk (fun r _ hrk ↦ hδ r hrk)
    (fun j _ hjk ↦ hα j hjk) H]
  let e := finSplit2 hkn
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hH⟩
    let B := h.submatrix e e
    have hh : h = Matrix.reindex e e (Matrix.fromBlocks
        B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂) := by
      rw [Matrix.fromBlocks_toBlocks]; ext i j; simp [B, Matrix.reindex_apply]
    rw [hh, zeliskoFormMatrix_zero_reindex_fromBlocks hkn] at hH
    exact ⟨_, _, _, _, hH⟩
  · rintro ⟨h₂₂, H₂₃, h₃₂, H₃₃, hH⟩
    refine ⟨Matrix.reindex e e (Matrix.fromBlocks h₂₂ H₂₃ h₃₂ H₃₃), ?_⟩
    rw [hH, zeliskoFormMatrix_zero_reindex_fromBlocks hkn]

/-- Single-block characterization of the Zelisko group of
$\mathrm{diag}(\varphi_0, \ldots, \varphi_{n-1})$ over $R / (m)$ when both the leading unit block
and the trailing zero block are absent ($p = 0$, $k = n$, $0 < n$). -/
theorem theorem1_case_iii {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm0 : m ≠ 0) {n : ℕ} (hn : 0 < n)
    {φ δ : ℕ → R ⧸ Ideal.span {m}}
    (hδ : ∀ r, r + 1 < n → IsGeneratingSolution (φ r) (φ (r + 1)) (δ r))
    (H : Matrix.GeneralLinearGroup (Fin n) (R ⧸ Ideal.span {m})) :
    H ∈ zeliskoGroup (Matrix.diagonal (zeliskoDiag 0 n φ)) ↔
      ∃ h₂₂ : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m}),
        (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) = leftWeightedMatrix δ h₂₂ := by
  obtain ⟨α, hα, _, _⟩ :=
    exists_coherent_annihilators_of_chain hm0 (p := 0) (k := n) (fun r _ hrn ↦ hδ r hrn)
  rw [mem_zeliskoGroup_zeliskoDiag_iff hm0 hn (fun r _ hrn ↦ hδ r hrn) hα H]
  refine exists_congr fun h₂₂ ↦ ?_
  have hform : zeliskoFormMatrix 0 n φ δ α h₂₂ = leftWeightedMatrix δ h₂₂ := by
    ext i j
    rw [zeliskoFormMatrix_block22 φ δ α h₂₂ i.2 (Nat.zero_le j.1), leftWeightedMatrix_apply]
  rw [hform]

/-- Two-by-two block-matrix characterization of the Zelisko group of
$\mathrm{diag}(1, \ldots, 1, \varphi_p, \ldots, \varphi_{n-1})$ over $R / (m)$ when the trailing
zero block is absent ($k = n$, $p < n$). -/
theorem theorem1_case_iv {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm0 : m ≠ 0) {n p : ℕ} (hpn : p < n)
    {φ δ : ℕ → R ⧸ Ideal.span {m}}
    (hδ : ∀ r, p ≤ r → r + 1 < n → IsGeneratingSolution (φ r) (φ (r + 1)) (δ r))
    (H : Matrix.GeneralLinearGroup (Fin n) (R ⧸ Ideal.span {m})) :
    H ∈ zeliskoGroup (Matrix.diagonal (zeliskoDiag p n φ)) ↔
      ∃ (H₁₁ : Matrix (Fin p) (Fin p) (R ⧸ Ideal.span {m}))
        (H₁₂ : Matrix (Fin p) (Fin (n - p)) (R ⧸ Ideal.span {m}))
        (h₂₁ : Matrix (Fin (n - p)) (Fin p) (R ⧸ Ideal.span {m}))
        (h₂₂ : Matrix (Fin (n - p)) (Fin (n - p)) (R ⧸ Ideal.span {m})),
        (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) =
          Matrix.reindex (finSplit2 hpn.le) (finSplit2 hpn.le)
            (Matrix.fromBlocks H₁₁ H₁₂ (blockH21 p n φ h₂₁) (blockH22 p n δ h₂₂)) := by
  obtain ⟨α, hα, _, _⟩ := exists_coherent_annihilators_of_chain hm0 hδ
  rw [mem_zeliskoGroup_zeliskoDiag_iff hm0 hpn hδ hα H]
  let e := finSplit2 hpn.le
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hH⟩
    let B := h.submatrix e e
    have hh : h = Matrix.reindex e e (Matrix.fromBlocks
        B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂) := by
      rw [Matrix.fromBlocks_toBlocks]; ext i j; simp [B, Matrix.reindex_apply]
    rw [hh, zeliskoFormMatrix_right_reindex_fromBlocks hpn.le] at hH
    exact ⟨_, _, _, _, hH⟩
  · rintro ⟨H₁₁, H₁₂, h₂₁, h₂₂, hH⟩
    refine ⟨Matrix.reindex e e (Matrix.fromBlocks H₁₁ H₁₂ h₂₁ h₂₂), ?_⟩
    rw [hH, zeliskoFormMatrix_right_reindex_fromBlocks hpn.le]

private def matrixReindexMulEquiv {m n S : Type*} [Fintype m] [Fintype n] [Semiring S]
    (e : m ≃ n) : Matrix m m S ≃* Matrix n n S where
  toFun M := Matrix.reindex e e M
  invFun N := Matrix.reindex e.symm e.symm N
  left_inv M := by simp
  right_inv N := by simp
  map_mul' M₁ M₂ := by simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private theorem mem_zeliskoGroup_reindex_iff {m n S : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Semiring S] (e : m ≃ n) (Φ : Matrix m m S)
    (H : Matrix.GeneralLinearGroup n S) :
    H ∈ zeliskoGroup (Matrix.reindex e e Φ) ↔
      (Units.mapEquiv (matrixReindexMulEquiv e.symm) H) ∈ zeliskoGroup Φ := by
  rw [mem_zeliskoGroup_iff, mem_zeliskoGroup_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨G, hHG⟩
    refine ⟨Units.mapEquiv (matrixReindexMulEquiv e.symm) G, ?_⟩
    have hsub := congr_arg (matrixReindexMulEquiv e.symm) hHG
    rw [map_mul, map_mul] at hsub; simpa [matrixReindexMulEquiv] using hsub
  · rintro ⟨G', hHG'⟩
    refine ⟨Units.mapEquiv (matrixReindexMulEquiv e) G', ?_⟩
    have hsub := congr_arg (matrixReindexMulEquiv e) hHG'
    rw [map_mul, map_mul] at hsub; simpa [matrixReindexMulEquiv] using hsub

private theorem diagonal_zeliskoUnitZeroDiag_eq_reindex_fromBlocks {S : Type*} [Zero S] [One S]
    {n s : ℕ} (hsn : s ≤ n) :
    Matrix.diagonal (zeliskoUnitZeroDiag (S := S) n s) =
      Matrix.reindex (finSplit2 hsn) (finSplit2 hsn)
        (Matrix.fromBlocks (1 : Matrix (Fin s) (Fin s) S) 0 0 0) := by
  refine matrix_eq_of_apply_equiv (finSplit2 hsn) (finSplit2 hsn) fun x y ↦ ?_
  rw [reindex_apply_self]
  rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
  · by_cases hxy : x₁ = y₁
    · subst hxy
      rw [Matrix.diagonal_apply_eq, zeliskoUnitZeroDiag_of_lt (by simp [x₁.2])]; simp
    · have hne : finSplit2 hsn (Sum.inl x₁) ≠ finSplit2 hsn (Sum.inl y₁) :=
        fun h ↦ hxy (Sum.inl_injective ((finSplit2 hsn).injective h))
      rw [Matrix.diagonal_apply_ne _ hne]; simp [Matrix.one_apply_ne hxy]
  · have hne : finSplit2 hsn (Sum.inl x₁) ≠ finSplit2 hsn (Sum.inr y₂) :=
      fun h ↦ Sum.inl_ne_inr ((finSplit2 hsn).injective h)
    rw [Matrix.diagonal_apply_ne _ hne]; rfl
  · have hne : finSplit2 hsn (Sum.inr x₂) ≠ finSplit2 hsn (Sum.inl y₁) :=
      fun h ↦ Sum.inr_ne_inl ((finSplit2 hsn).injective h)
    rw [Matrix.diagonal_apply_ne _ hne]; rfl
  · by_cases hxy : x₂ = y₂
    · subst hxy; rw [Matrix.diagonal_apply_eq, zeliskoUnitZeroDiag_of_le (by simp)]; rfl
    · have hne : finSplit2 hsn (Sum.inr x₂) ≠ finSplit2 hsn (Sum.inr y₂) :=
        fun h ↦ hxy (Sum.inr_injective ((finSplit2 hsn).injective h))
      rw [Matrix.diagonal_apply_ne _ hne]; rfl

/-- Block upper-triangular characterization of the Zelisko group of
$\mathrm{diag}(1, \ldots, 1, 0, \ldots, 0)$ over any commutative ring $S$ when $s \le n$:
the diagonal blocks belong to $\mathrm{GL}_s(S)$ and $\mathrm{GL}_{n-s}(S)$. -/
theorem theorem1_case_v {S : Type*} [CommRing S] {n s : ℕ} (hsn : s ≤ n)
    (H : Matrix.GeneralLinearGroup (Fin n) S) :
    H ∈ zeliskoGroup (Matrix.diagonal (zeliskoUnitZeroDiag n s)) ↔
      ∃ (M₁₁ : Matrix.GeneralLinearGroup (Fin s) S)
        (M₁₂ : Matrix (Fin s) (Fin (n - s)) S)
        (M₂₂ : Matrix.GeneralLinearGroup (Fin (n - s)) S),
        (H : Matrix (Fin n) (Fin n) S) =
          Matrix.reindex (finSplit2 hsn) (finSplit2 hsn)
            (Matrix.fromBlocks (M₁₁ : Matrix (Fin s) (Fin s) S) M₁₂ 0
              (M₂₂ : Matrix (Fin (n - s)) (Fin (n - s)) S)) := by
  rw [diagonal_zeliskoUnitZeroDiag_eq_reindex_fromBlocks hsn,
    mem_zeliskoGroup_reindex_iff (finSplit2 hsn), mem_zeliskoGroup_fromBlocks_one_zero_iff]
  refine exists_congr fun M₁₁ ↦ exists_congr fun M₁₂ ↦ exists_congr fun M₂₂ ↦ ?_
  constructor
  · intro hEq
    simpa [matrixReindexMulEquiv] using
      congr_arg (Matrix.reindex (finSplit2 hsn) (finSplit2 hsn)) hEq
  · intro hEq
    simpa [matrixReindexMulEquiv] using
      congr_arg (Matrix.reindex (finSplit2 hsn).symm (finSplit2 hsn).symm) hEq

end BlockCharacterizations

/-! ### Source-discrepancy counterexample and intended-domain witness -/

section CounterexampleAndWitness

/-- Counterexample over $R = \mathbb{Z}$, $m = 5$, $n = 2$, $s = 1$ demonstrating that an element
$H \in \mathbf{G}_\Phi \le \mathrm{GL}_2(\mathbb{Z} / (5))$ for $\Phi = \mathrm{diag}(1, 0)$ need
not have its upper-left $1 \times 1$ block lifted from $\mathrm{GL}_1(\mathbb{Z})$:
$\mathrm{diag}(\overline{2}, \overline{1}) \in \mathbf{G}_\Phi$, whereas every image of
$\mathrm{GL}_1(\mathbb{Z})$ in $\mathrm{GL}_1(\mathbb{Z} / (5))$ has entry $\pm \overline{1} \neq
\overline{2}$. -/
theorem counterexample_theorem1_case_v_base_ring_units :
    let q := Ideal.Quotient.mk (Ideal.span {(5 : ℤ)})
    (5 : ℤ) ≠ 0 ∧
      ¬ IsUnit (5 : ℤ) ∧
      ∃ H : Matrix.GeneralLinearGroup (Fin 2) (ℤ ⧸ Ideal.span {(5 : ℤ)}),
        (H : Matrix (Fin 2) (Fin 2) (ℤ ⧸ Ideal.span {(5 : ℤ)})) =
            Matrix.diagonal ![q 2, q 1] ∧
          H ∈ zeliskoGroup (Matrix.diagonal (zeliskoUnitZeroDiag 2 1)) ∧
          (¬ ∃ M₁₁ : Matrix.GeneralLinearGroup (Fin 1) ℤ,
            (Matrix.GeneralLinearGroup.map q M₁₁ :
              Matrix (Fin 1) (Fin 1) (ℤ ⧸ Ideal.span {(5 : ℤ)})) 0 0 = q 2) ∧
          (¬ ∃ (M₁₁ : Matrix.GeneralLinearGroup (Fin 1) ℤ)
              (M₁₂ : Matrix (Fin 1) (Fin (2 - 1)) (ℤ ⧸ Ideal.span {(5 : ℤ)}))
              (M₂₂ : Matrix.GeneralLinearGroup (Fin (2 - 1)) ℤ),
            (H : Matrix (Fin 2) (Fin 2) (ℤ ⧸ Ideal.span {(5 : ℤ)})) =
              Matrix.reindex (finSplit2 (by decide : 1 ≤ 2)) (finSplit2 (by decide : 1 ≤ 2))
                (Matrix.fromBlocks
                  (Matrix.GeneralLinearGroup.map q M₁₁ :
                    Matrix (Fin 1) (Fin 1) (ℤ ⧸ Ideal.span {(5 : ℤ)}))
                  M₁₂ 0
                  (Matrix.GeneralLinearGroup.map q M₂₂ :
                    Matrix (Fin (2 - 1)) (Fin (2 - 1)) (ℤ ⧸ Ideal.span {(5 : ℤ)})))) := by
  intro q
  have hm0 : (5 : ℤ) ≠ 0 := by decide
  have hm_unit : ¬ IsUnit (5 : ℤ) := by
    intro hu; rcases Int.isUnit_iff.mp hu with h | h <;> omega
  have h23 : (2 : ℤ ⧸ Ideal.span {(5 : ℤ)}) * 3 = 1 := by
    change q 2 * q 3 = q 1
    rw [← map_mul, Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr ⟨1, by ring⟩
  have h32 : (3 : ℤ ⧸ Ideal.span {(5 : ℤ)}) * 2 = 1 := by rw [mul_comm, h23]
  let H : Matrix.GeneralLinearGroup (Fin 2) (ℤ ⧸ Ideal.span {(5 : ℤ)}) :=
    { val := Matrix.diagonal ![q 2, q 1]
      inv := Matrix.diagonal ![q 3, q 1]
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i <;> fin_cases j <;> simp [h23]
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i <;> fin_cases j <;> simp [h32] }
  have hH_mem : H ∈ zeliskoGroup (Matrix.diagonal (zeliskoUnitZeroDiag 2 1)) := by
    rw [mem_zeliskoGroup_zeliskoUnitZeroDiag_iff]
    intro i j h1i hj1
    have hi1 : i = 1 := by omega
    have hj0 : j = 0 := by omega
    subst hi1 hj0
    simp [H]
  have hno_M11 : ¬ ∃ M₁₁ : Matrix.GeneralLinearGroup (Fin 1) ℤ,
      (Matrix.GeneralLinearGroup.map q M₁₁ :
        Matrix (Fin 1) (Fin 1) (ℤ ⧸ Ideal.span {(5 : ℤ)})) 0 0 = q 2 := by
    rintro ⟨M₁₁, hM₁₁⟩
    let x : ℤ := (M₁₁ : Matrix (Fin 1) (Fin 1) ℤ) 0 0
    have hx_unit : IsUnit x := by
      refine isUnit_iff_exists_inv.mpr ⟨(↑M₁₁⁻¹ : Matrix (Fin 1) (Fin 1) ℤ) 0 0, ?_⟩
      have hmul := congr_arg (fun A ↦ A 0 0) M₁₁.mul_inv
      simpa [x, Matrix.mul_apply] using hmul
    have hqx : q x = q 2 := by simpa [x, Matrix.GeneralLinearGroup.map_apply] using hM₁₁
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hqx) with ⟨k, hk⟩
    rcases Int.isUnit_iff.mp hx_unit with hx1 | hxm1 <;> omega
  refine ⟨hm0, hm_unit, H, rfl, hH_mem, hno_M11, ?_⟩
  rintro ⟨M₁₁, M₁₂, M₂₂, hBlocks⟩
  refine hno_M11 ⟨M₁₁, ?_⟩
  have h00 := congr_arg (fun A ↦ A (finSplit2 (by decide : 1 ≤ 2) (Sum.inl 0))
      (finSplit2 (by decide : 1 ≤ 2) (Sum.inl 0))) hBlocks
  have hfin0 : finSplit2 (by decide : 1 ≤ 2) (Sum.inl 0) = (0 : Fin 2) := by decide
  rw [reindex_apply_self, hfin0] at h00
  simpa [H] using h00.symm

private theorem int_quotient_colon_singleton {m a b : ℤ} (hm : m ≠ 0) (hab : a * b = m) :
    let q := Ideal.Quotient.mk (Ideal.span {m})
    (⊥ : Ideal (ℤ ⧸ Ideal.span {m})).colon {q a} = Ideal.span {q b} := by
  intro q
  have ha0 : a ≠ 0 := fun h ↦ hm (by rw [← hab, h, zero_mul])
  apply le_antisymm
  · intro w hw
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hw
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hmem : z * a ∈ Ideal.span {m} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact hw
    rcases Ideal.mem_span_singleton.mp hmem with ⟨k, hk⟩
    have hz : z = b * k := mul_left_cancel₀ ha0 (by rw [mul_comm a z, hk, ← hab]; ring)
    exact Ideal.mem_span_singleton.mpr ⟨q k, by rw [hz, map_mul]⟩
  · rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_colon_singleton, smul_eq_mul,
      Submodule.mem_bot, ← map_mul, mul_comm, hab, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self m

/-- Concrete intended-domain witness for `theorem1_case_i` over the Bézout domain $R = \mathbb{Z}$
modulo $m = 12$ with $n = 4$, $p = 1$, $k = 3$, $\varphi_1 = \overline{2}$, $\varphi_2 =
\overline{6}$, $\delta_1 = \overline{3}$, $\alpha_1 = \overline{6}$, and $\alpha_2 =
\overline{2}$: all divisibility, non-zero, non-unit, generating-solution, and annihilator
hypotheses hold jointly, and the non-diagonal lower-unitriangular matrix $H$ has nonzero entries
across all three structured blocks $H_{21}$, strictly lower $H_{22}$, and $H_{32}$. -/
theorem nonvacuous_theorem1_case_i_int_mod12 :
    let q := Ideal.Quotient.mk (Ideal.span {(12 : ℤ)})
    let φ : ℕ → ℤ ⧸ Ideal.span {(12 : ℤ)} := fun j ↦ if j = 1 then q 2 else q 6
    let δ : ℕ → ℤ ⧸ Ideal.span {(12 : ℤ)} := fun _ ↦ q 3
    let α : ℕ → ℤ ⧸ Ideal.span {(12 : ℤ)} := fun j ↦ if j = 1 then q 6 else q 2
    (12 : ℤ) ≠ 0 ∧ ¬ IsUnit (12 : ℤ) ∧ φ 1 ∣ φ 2 ∧ φ 2 ≠ 0 ∧ ¬ IsUnit (φ 1) ∧
      (∀ r, 1 ≤ r → r + 1 < 3 → IsGeneratingSolution (φ r) (φ (r + 1)) (δ r)) ∧
      (∀ j, 1 ≤ j → j < 3 →
        (⊥ : Ideal (ℤ ⧸ Ideal.span {(12 : ℤ)})).colon {φ j} = Ideal.span {α j}) ∧
      ∃ H : Matrix.GeneralLinearGroup (Fin 4) (ℤ ⧸ Ideal.span {(12 : ℤ)}),
        H ∈ zeliskoGroup (Matrix.diagonal (zeliskoDiag 1 3 φ)) ∧
          (H : Matrix (Fin 4) (Fin 4) (ℤ ⧸ Ideal.span {(12 : ℤ)})) 1 0 = q 2 ∧
          (H : Matrix (Fin 4) (Fin 4) (ℤ ⧸ Ideal.span {(12 : ℤ)})) 1 0 ≠ 0 ∧
          (H : Matrix (Fin 4) (Fin 4) (ℤ ⧸ Ideal.span {(12 : ℤ)})) 2 1 = q 3 ∧
          (H : Matrix (Fin 4) (Fin 4) (ℤ ⧸ Ideal.span {(12 : ℤ)})) 2 1 ≠ 0 ∧
          (H : Matrix (Fin 4) (Fin 4) (ℤ ⧸ Ideal.span {(12 : ℤ)})) 3 1 = q 6 ∧
          (H : Matrix (Fin 4) (Fin 4) (ℤ ⧸ Ideal.span {(12 : ℤ)})) 3 1 ≠ 0 := by
  intro q φ δ α
  have : Ring.HasAlmostStableRangeOne ℤ := Ring.hasAlmostStableRangeOne_int
  have hm0 : (12 : ℤ) ≠ 0 := by decide
  have hm_unit : ¬ IsUnit (12 : ℤ) := fun hu ↦ by rcases Int.isUnit_iff.mp hu with h | h <;> omega
  have hq_ne_zero : ∀ c : ℤ, ¬ (12 : ℤ) ∣ c → q c ≠ 0 := fun c hndvd h0 ↦
    hndvd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  have hq2_ne : q 2 ≠ 0 := hq_ne_zero 2 (by omega)
  have hq3_ne : q 3 ≠ 0 := hq_ne_zero 3 (by omega)
  have hq6_ne : q 6 ≠ 0 := hq_ne_zero 6 (by omega)
  have hφ_dvd : φ 1 ∣ φ 2 := ⟨q 3, by change q 6 = q 2 * q 3; rw [← map_mul]; rfl⟩
  have hφ1_nunit : ¬ IsUnit (φ 1) := by
    intro hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : 2 * z - 1 ∈ Ideal.span {(12 : ℤ)} := by
      rw [← Ideal.Quotient.eq, map_mul, map_one]; exact hy
    rcases Ideal.mem_span_singleton.mp hmem with ⟨k, hk⟩; omega
  have hδ_gen : ∀ r, 1 ≤ r → r + 1 < 3 → IsGeneratingSolution (φ r) (φ (r + 1)) (δ r) := by
    intro r hr1 hr3
    obtain rfl : r = 1 := by omega
    rw [isGeneratingSolution_iff_dvd_annihilator]
    refine ⟨by change q 2 * q 3 = q 6; rw [← map_mul]; rfl, fun w hw ↦ ?_⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hmem : 2 * z ∈ Ideal.span {(12 : ℤ)} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact hw
    rcases Ideal.mem_span_singleton.mp hmem with ⟨k, hk⟩
    have hz : z = 3 * (2 * k) := by omega
    exact ⟨q (2 * k), by rw [hz, map_mul]⟩
  have hα_ann : ∀ j, 1 ≤ j → j < 3 →
      (⊥ : Ideal (ℤ ⧸ Ideal.span {(12 : ℤ)})).colon {φ j} = Ideal.span {α j} := by
    intro j hj1 hj3
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · exact int_quotient_colon_singleton hm0 (by ring : (2 : ℤ) * 6 = 12)
    · exact int_quotient_colon_singleton hm0 (by ring : (6 : ℤ) * 2 = 12)
  let e := finSplit3 (by decide : 1 ≤ 3) (by decide : 3 ≤ 4)
  let h₂₁ : Matrix (Fin (3 - 1)) (Fin 1) (ℤ ⧸ Ideal.span {(12 : ℤ)}) := Matrix.of ![![1], ![0]]
  let h₂₂ : Matrix (Fin (3 - 1)) (Fin (3 - 1)) (ℤ ⧸ Ideal.span {(12 : ℤ)}) :=
    Matrix.of ![![1, 0], ![1, 1]]
  let h₃₂ : Matrix (Fin (4 - 3)) (Fin (3 - 1)) (ℤ ⧸ Ideal.span {(12 : ℤ)}) := Matrix.of ![![1, 0]]
  let B := fromBlocks3x3
    (1 : Matrix (Fin 1) (Fin 1) (ℤ ⧸ Ideal.span {(12 : ℤ)})) 0 0
    (blockH21 1 3 φ h₂₁) (blockH22 1 3 δ h₂₂) 0
    0 (blockH32 1 3 4 α h₃₂)
    (1 : Matrix (Fin (4 - 3)) (Fin (4 - 3)) (ℤ ⧸ Ideal.span {(12 : ℤ)}))
  let H₀ : Matrix (Fin 4) (Fin 4) (ℤ ⧸ Ideal.span {(12 : ℤ)}) := Matrix.reindex e e B
  have hdet : H₀.det = 1 := by
    change (Matrix.reindex e e B).det = 1
    rw [Matrix.det_reindex_self]
    dsimp [B]
    rw [fromBlocks3x3_def, Matrix.fromRows_zero, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, mul_one, Matrix.det_fin_two]
    simp [h₂₂]
  have hUnit : IsUnit H₀ := (Matrix.isUnit_iff_isUnit_det H₀).mpr (hdet ▸ isUnit_one)
  let H : Matrix.GeneralLinearGroup (Fin 4) (ℤ ⧸ Ideal.span {(12 : ℤ)}) := hUnit.unit
  have hH_mem : H ∈ zeliskoGroup (Matrix.diagonal (zeliskoDiag 1 3 φ)) := by
    rw [theorem1_case_i hm0 (by decide : 1 < 3) (by decide : 3 ≤ 4) hδ_gen hα_ann H]
    exact ⟨1, 0, 0, h₂₁, h₂₂, 0, h₃₂, 1, hUnit.unit_spec⟩
  have he0 : e (Sum.inl (Sum.inl 0)) = 0 := by decide
  have he1 : e (Sum.inl (Sum.inr 0)) = 1 := by decide
  have he2 : e (Sum.inl (Sum.inr 1)) = 2 := by decide
  have he3 : e (Sum.inr 0) = 3 := by decide
  have hH10 : (H : Matrix (Fin 4) (Fin 4) (ℤ ⧸ Ideal.span {(12 : ℤ)})) 1 0 = q 2 := by
    rw [hUnit.unit_spec, ← he1, ← he0]; simp [H₀, B, Matrix.reindex_apply, h₂₁, φ]
  have hH21 : (H : Matrix (Fin 4) (Fin 4) (ℤ ⧸ Ideal.span {(12 : ℤ)})) 2 1 = q 3 := by
    rw [hUnit.unit_spec, ← he2, ← he1]; simp [H₀, B, Matrix.reindex_apply, h₂₂, δ]
  have hH31 : (H : Matrix (Fin 4) (Fin 4) (ℤ ⧸ Ideal.span {(12 : ℤ)})) 3 1 = q 6 := by
    rw [hUnit.unit_spec, ← he3, ← he1]; simp [H₀, B, Matrix.reindex_apply, h₃₂, α]
  exact ⟨hm0, hm_unit, hφ_dvd, hq6_ne, hφ1_nunit, hδ_gen, hα_ann, H, hH_mem,
    hH10, hH10 ▸ hq2_ne, hH21, hH21 ▸ hq3_ne, hH31, hH31 ▸ hq6_ne⟩

end CounterexampleAndWitness

end

end Papers.arxiv_2201_02817
