module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qichen Liao, Zihao Wang, Jing Chen, Bo Bai,
   Shi Jin, Hao Wu, "Fast Sinkhorn II: Collinear Triangular Matrix and Linear Time Accurate
   Computation of Optimal Transport", arXiv:2206.09049, https://arxiv.org/abs/2206.09049, DOI:
   https://doi.org/10.1007/s10915-023-02403-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Prod
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2206_09049.CollinearTriangular
import Mathlib.Tactic.Ring

/-!
# Hadamard Algebra and Diagonal Scaling of Collinear Triangular Matrices

This module formalizes the Hadamard algebraic structures and diagonal matrix-scaling symmetries of
collinear triangular (CoLT) matrices under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2206.09049».lColtOne`, `uColtOne`, `lColtOne_add_uColtOne`: Hadamard identity
  matrices on $\mathcal{C}_L^N$ and $\mathcal{C}_U^N$ summing to $\mathbf{1}_N \mathbf{1}_N^T$.
* `Papers.«arxiv-2206.09049».lColtMatrix_hadamard`, `uColtMatrix_hadamard`,
  `coltMatrix_hadamard`: closed-form parameter update laws under the Hadamard product `⊙`.
* `Papers.«arxiv-2206.09049».instCommMonoidLColtSet`, `instCommMonoidUColtSet`,
  `instCommMonoidColtSet`: commutative monoid instances on `lColtSet N`, `uColtSet N`, and
  `coltSet N` under `⊙`.
* `Papers.«arxiv-2206.09049».lColtCounterexample`, `uColtCounterexample`, `coltCounterexample`:
  concrete counterexamples showing that $\mathcal{C}_L^N$, $\mathcal{C}_U^N$, and $\mathcal{C}^N$
  (and even `lColtStrictRatioSet` / `uColtStrictRatioSet`) fail to be Hadamard groups without
  additional nonzero-entry hypotheses.
* `Papers.«arxiv-2206.09049».lColtUnitSet`, `uColtUnitSet`, `coltUnitSet`, `lColtInv`, `uColtInv`,
  `coltInv`, `instCommGroupLColtUnitSet`, `instCommGroupUColtUnitSet`,
  `instCommGroupColtUnitSet`, `lColtUnitMulEquiv`, `uColtUnitMulEquiv`: repaired abelian Hadamard
  unit groups and explicit product-of-units group isomorphisms.
* `Papers.«arxiv-2206.09049».diagonal_mul_lColtMatrix`, `lColtMatrix_mul_diagonal`,
  `diagonal_mul_uColtMatrix`, `uColtMatrix_mul_diagonal`, `diagonal_mul_coltMatrix`,
  `coltMatrix_mul_diagonal`, `diagonal_mul_coltMatrix_mul_diagonal`, `lColtMatrix_transpose`,
  `coltMatrix_const_transpose`: diagonal scaling parameter formulas and transpose helpers.
* `Papers.«arxiv-2206.09049».lColtLeftScalePerm`, `lColtRightScalePerm`, `uColtLeftScalePerm`,
  `uColtRightScalePerm`, `coltLeftScalePerm`, `coltRightScalePerm` (and unit-set restrictions):
  left and right diagonal-scaling permutations on CoLT sets and CoLT unit groups.

## Source correspondence

* Section 3.2 (`\label{subsec:basicproperties}`):
  - Theorem 3.4 (`\label{thm:colt}`, `\label{eqn:closure}`, `\label{eqn:idelement}`), and
    Corollary 3.5 (`\label{cor:colt1}`): Hadamard `CommMonoid` instances on `lColtSet`,
    `uColtSet`, `coltSet`; counterexamples `lColtCounterexample`, `uColtCounterexample`,
    `coltCounterexample`; repaired `CommGroup` structures on `lColtUnitSet`, `uColtUnitSet`,
    `coltUnitSet`.
  - Theorem 3.6 (`\label{thm:colt2}`, `\label{eqn:lemma_right}`) and Corollary 3.7
    (`\label{cor:colt2}`): diagonal scaling identities and `Equiv.Perm` bijections.

## Formalization notes

* Statement discrepancy in Theorem 3.4 (`\label{thm:colt}`) and Corollary 3.5 (`\label{cor:colt1}`):
  the sets $\mathcal{C}_L^N$, $\mathcal{C}_U^N$, and $\mathcal{C}^N$ are commutative monoids under
  `⊙`, whereas Hadamard inverses require nonzero diagonal entries in $\mathcal{C}_L^N$, nonzero
  superdiagonal entries in $\mathcal{C}_U^N$, and all entries nonzero in $\mathcal{C}^N$. Even under
  the strict nonzero-denominator ratio conditions of `\eqref{eqn:coltdef}` and
  `\eqref{eqn:ucoltdef}`, the bottom-right diagonal entry $m_{N,N}$ in $\mathcal{C}_L^N$ and
  top-left superdiagonal entry $m_{1,2}$ in $\mathcal{C}_U^N$ never appear in any ratio equation
  (`lColtCounterexample`, `uColtCounterexample`, `coltCounterexample`). Restricting to
  `lColtUnitSet`, `uColtUnitSet`, and `coltUnitSet` yields the intended abelian groups.
-/

public section

namespace Papers.arxiv_2206_09049

open scoped Matrix

/-! ### Hadamard identity matrices and parameter-update laws -/

/-- Hadamard identity of $\mathcal{C}_L^N$, equal to $1$ for $j \le i$ and $0$ for $i < j$. -/
def lColtOne (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := lColtMatrix 1 1

theorem lColtOne_def (N : ℕ) : lColtOne N = lColtMatrix 1 1 := by rfl

theorem lColtOne_apply (N : ℕ) (i j : Fin N) :
    lColtOne N i j = if j ≤ i then 1 else 0 := by simp [lColtOne, lColtMatrix_apply]

/-- Hadamard identity of $\mathcal{C}_U^N$, equal to $1$ for $i < j$ and $0$ for $j \le i$. -/
def uColtOne (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := uColtMatrix 1 1

theorem uColtOne_def (N : ℕ) : uColtOne N = uColtMatrix 1 1 := by rfl

theorem uColtOne_apply (N : ℕ) (i j : Fin N) :
    uColtOne N i j = if i < j then 1 else 0 := by simp [uColtOne, uColtMatrix_apply]

/-- The lower and strictly upper Hadamard identities sum to $\mathbf{1}_N \mathbf{1}_N^T$. -/
@[simp, grind =]
theorem lColtOne_add_uColtOne (N : ℕ) : lColtOne N + uColtOne N = Matrix.of 1 := by
  ext i j
  rw [Matrix.add_apply, lColtOne_apply, uColtOne_apply, Matrix.of_apply, Pi.one_apply, Pi.one_apply]
  rcases le_or_gt j i with hle | hlt
  · simp [hle, not_lt_of_ge hle]
  · simp [hlt, not_le_of_gt hlt]

/-- The lower-triangular all-ones matrix `lColtOne N` belongs to `lColtSet N`. -/
theorem lColtOne_mem_lColtSet (N : ℕ) : lColtOne N ∈ lColtSet N :=
  lColtMatrix_mem_lColtSet 1 fun _ ↦ one_ne_zero

/-- The strictly-upper-triangular all-ones matrix `uColtOne N` belongs to `uColtSet N`. -/
theorem uColtOne_mem_uColtSet (N : ℕ) : uColtOne N ∈ uColtSet N :=
  uColtMatrix_mem_uColtSet 1 fun _ ↦ one_ne_zero

/-- The $N \times N$ all-ones matrix `Matrix.of 1` belongs to `coltSet N`. -/
theorem of_one_mem_coltSet (N : ℕ) : (Matrix.of 1 : Matrix (Fin N) (Fin N) ℝ) ∈ coltSet N :=
  mem_coltSet_iff.mpr ⟨lColtOne N, lColtOne_mem_lColtSet N, uColtOne N, uColtOne_mem_uColtSet N,
    (lColtOne_add_uColtOne N).symm⟩

/-- Parameter-update formula for the Hadamard product of two `lColtMatrix` matrices. -/
@[simp, grind =]
theorem lColtMatrix_hadamard {N : ℕ} (γ₁ γ₂ : Fin N → ℝ) (r₁ r₂ : Fin (N - 1) → ℝ) :
    lColtMatrix γ₁ r₁ ⊙ lColtMatrix γ₂ r₂ = lColtMatrix (γ₁ * γ₂) (r₁ * r₂) := by
  ext i j; rcases le_or_gt j i with hle | hlt
  · rw [Matrix.hadamard_apply, lColtMatrix_apply_of_le _ _ hle, lColtMatrix_apply_of_le _ _ hle,
      lColtMatrix_apply_of_le _ _ hle]
    simp only [Pi.mul_apply, Finset.prod_mul_distrib]; ring
  · simp [hlt]

/-- Parameter-update formula for the Hadamard product of two `uColtMatrix` matrices. -/
@[simp, grind =]
theorem uColtMatrix_hadamard {N : ℕ} (γ'₁ γ'₂ : Fin (N - 1) → ℝ) (r'₁ r'₂ : Fin (N - 2) → ℝ) :
    uColtMatrix γ'₁ r'₁ ⊙ uColtMatrix γ'₂ r'₂ = uColtMatrix (γ'₁ * γ'₂) (r'₁ * r'₂) := by
  ext i j; rcases le_or_gt j i with hle | hlt
  · simp [hle]
  · rw [Matrix.hadamard_apply, uColtMatrix_apply_of_lt _ _ hlt, uColtMatrix_apply_of_lt _ _ hlt,
      uColtMatrix_apply_of_lt _ _ hlt]
    simp only [Pi.mul_apply, Finset.prod_mul_distrib]; ring

private lemma hadamard_eq_zero_of_disjoint_triangular {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j : Fin N, i < j → A i j = 0) (hB : ∀ i j : Fin N, j ≤ i → B i j = 0) :
    A ⊙ B = 0 := by ext i j; rcases le_or_gt j i with hle | hlt <;> simp [*]

/-- Parameter-update formula for the Hadamard product of two `coltMatrix` matrices; cross-terms
between lower and strictly upper parts vanish by disjoint triangular support. -/
@[simp, grind =]
theorem coltMatrix_hadamard {N : ℕ} (γ₁ γ₂ : Fin N → ℝ) (γ'₁ γ'₂ : Fin (N - 1) → ℝ)
    (r₁ r₂ : Fin (N - 1) → ℝ) (r'₁ r'₂ : Fin (N - 2) → ℝ) :
    coltMatrix γ₁ γ'₁ r₁ r'₁ ⊙ coltMatrix γ₂ γ'₂ r₂ r'₂ =
      coltMatrix (γ₁ * γ₂) (γ'₁ * γ'₂) (r₁ * r₂) (r'₁ * r'₂) := by
  rw [coltMatrix_def, coltMatrix_def, coltMatrix_def, Matrix.add_hadamard, Matrix.hadamard_add,
    Matrix.hadamard_add, lColtMatrix_hadamard, uColtMatrix_hadamard,
    hadamard_eq_zero_of_disjoint_triangular
      (fun _ _ ↦ lColtMatrix_apply_of_lt γ₁ r₁) (fun _ _ ↦ uColtMatrix_apply_of_le γ'₂ r'₂),
    Matrix.hadamard_comm (uColtMatrix γ'₁ r'₁) (lColtMatrix γ₂ r₂),
    hadamard_eq_zero_of_disjoint_triangular
      (fun _ _ ↦ lColtMatrix_apply_of_lt γ₂ r₂) (fun _ _ ↦ uColtMatrix_apply_of_le γ'₁ r'₁),
    add_zero, zero_add]

/-- Closure of `lColtSet N` under the Hadamard product `⊙`. -/
theorem hadamard_mem_lColtSet {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A ∈ lColtSet N) (hB : B ∈ lColtSet N) : A ⊙ B ∈ lColtSet N := by
  obtain ⟨r₁, hr₁, hAeq⟩ := mem_lColtSet_iff_exists_lColtMatrix.mp hA
  obtain ⟨r₂, hr₂, hBeq⟩ := mem_lColtSet_iff_exists_lColtMatrix.mp hB
  rw [hAeq, hBeq, lColtMatrix_hadamard]
  exact lColtMatrix_mem_lColtSet _ fun k ↦ mul_ne_zero (hr₁ k) (hr₂ k)

/-- Closure of `uColtSet N` under the Hadamard product `⊙`. -/
theorem hadamard_mem_uColtSet {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A ∈ uColtSet N) (hB : B ∈ uColtSet N) : A ⊙ B ∈ uColtSet N := by
  obtain ⟨r'₁, hr'₁, hAeq⟩ := mem_uColtSet_iff_exists_uColtMatrix.mp hA
  obtain ⟨r'₂, hr'₂, hBeq⟩ := mem_uColtSet_iff_exists_uColtMatrix.mp hB
  rw [hAeq, hBeq, uColtMatrix_hadamard]
  exact uColtMatrix_mem_uColtSet _ fun k ↦ mul_ne_zero (hr'₁ k) (hr'₂ k)

/-- Closure of `coltSet N` under the Hadamard product `⊙`. -/
theorem hadamard_mem_coltSet {N : ℕ} {M₁ M₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : M₁ ∈ coltSet N) (h₂ : M₂ ∈ coltSet N) : M₁ ⊙ M₂ ∈ coltSet N := by
  obtain ⟨r₁, r'₁, hr₁, hr'₁, h₁eq⟩ := mem_coltSet_iff_exists_coltMatrix.mp h₁
  obtain ⟨r₂, r'₂, hr₂, hr'₂, h₂eq⟩ := mem_coltSet_iff_exists_coltMatrix.mp h₂
  rw [h₁eq, h₂eq, coltMatrix_hadamard]
  exact coltMatrix_mem_coltSet _ _ (fun k ↦ mul_ne_zero (hr₁ k) (hr₂ k))
    (fun k ↦ mul_ne_zero (hr'₁ k) (hr'₂ k))

private lemma hadamard_lColtOne_of_upper_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j : Fin N, i < j → M i j = 0) : M ⊙ lColtOne N = M := by
  ext i j; rw [Matrix.hadamard_apply, lColtOne_apply]
  rcases le_or_gt j i with hle | hlt
  · simp [hle]
  · simp [not_le_of_gt hlt, hM i j hlt]

private lemma hadamard_uColtOne_of_lower_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j : Fin N, j ≤ i → M i j = 0) : M ⊙ uColtOne N = M := by
  ext i j; rw [Matrix.hadamard_apply, uColtOne_apply]
  rcases le_or_gt j i with hle | hlt
  · simp [not_lt_of_ge hle, hM i j hle]
  · simp [hlt]

/-! ### Hadamard commutative monoid structures and errata counterexamples -/

/-- Commutative monoid structure on `lColtSet N` under `⊙` with identity `lColtOne N`. -/
instance instCommMonoidLColtSet (N : ℕ) : CommMonoid (lColtSet N) where
  mul A B := ⟨A.1 ⊙ B.1, hadamard_mem_lColtSet A.2 B.2⟩
  one := ⟨lColtOne N, lColtOne_mem_lColtSet N⟩
  mul_assoc _ _ _ := by exact Subtype.ext (Matrix.hadamard_assoc _ _ _)
  one_mul A := by
    exact Subtype.ext <| (Matrix.hadamard_comm _ _).trans
      (hadamard_lColtOne_of_upper_zero (mem_lColtSet_iff.mp A.2).1)
  mul_one A := by exact Subtype.ext (hadamard_lColtOne_of_upper_zero (mem_lColtSet_iff.mp A.2).1)
  mul_comm _ _ := by exact Subtype.ext (Matrix.hadamard_comm _ _)

@[simp, grind =]
theorem coe_mul_lColtSet {N : ℕ} (A B : lColtSet N) :
    ((A * B : lColtSet N) : Matrix (Fin N) (Fin N) ℝ) = A.1 ⊙ B.1 := by rfl

/-- The monoid identity of `lColtSet N` coerces to `lColtOne N`. -/
theorem coe_one_lColtSet (N : ℕ) :
    ((1 : lColtSet N) : Matrix (Fin N) (Fin N) ℝ) = lColtOne N := by rfl

/-- Commutative monoid structure on `uColtSet N` under `⊙` with identity `uColtOne N`. -/
instance instCommMonoidUColtSet (N : ℕ) : CommMonoid (uColtSet N) where
  mul A B := ⟨A.1 ⊙ B.1, hadamard_mem_uColtSet A.2 B.2⟩
  one := ⟨uColtOne N, uColtOne_mem_uColtSet N⟩
  mul_assoc _ _ _ := by exact Subtype.ext (Matrix.hadamard_assoc _ _ _)
  one_mul A := by
    exact Subtype.ext <| (Matrix.hadamard_comm _ _).trans
      (hadamard_uColtOne_of_lower_zero (mem_uColtSet_iff.mp A.2).1)
  mul_one A := by exact Subtype.ext (hadamard_uColtOne_of_lower_zero (mem_uColtSet_iff.mp A.2).1)
  mul_comm _ _ := by exact Subtype.ext (Matrix.hadamard_comm _ _)

@[simp, grind =]
theorem coe_mul_uColtSet {N : ℕ} (A B : uColtSet N) :
    ((A * B : uColtSet N) : Matrix (Fin N) (Fin N) ℝ) = A.1 ⊙ B.1 := by rfl

/-- The monoid identity of `uColtSet N` coerces to `uColtOne N`. -/
theorem coe_one_uColtSet (N : ℕ) :
    ((1 : uColtSet N) : Matrix (Fin N) (Fin N) ℝ) = uColtOne N := by rfl

/-- Commutative monoid structure on `coltSet N` under `⊙` with identity `Matrix.of 1`. -/
instance instCommMonoidColtSet (N : ℕ) : CommMonoid (coltSet N) where
  mul A B := ⟨A.1 ⊙ B.1, hadamard_mem_coltSet A.2 B.2⟩
  one := ⟨Matrix.of 1, of_one_mem_coltSet N⟩
  mul_assoc _ _ _ := by exact Subtype.ext (Matrix.hadamard_assoc _ _ _)
  one_mul A := by exact Subtype.ext (Matrix.of_one_hadamard A.1)
  mul_one A := by exact Subtype.ext (Matrix.hadamard_of_one A.1)
  mul_comm _ _ := by exact Subtype.ext (Matrix.hadamard_comm _ _)

@[simp, grind =]
theorem coe_mul_coltSet {N : ℕ} (A B : coltSet N) :
    ((A * B : coltSet N) : Matrix (Fin N) (Fin N) ℝ) = A.1 ⊙ B.1 := by rfl

/-- The monoid identity of `coltSet N` coerces to `Matrix.of 1`. -/
theorem coe_one_coltSet (N : ℕ) :
    ((1 : coltSet N) : Matrix (Fin N) (Fin N) ℝ) = Matrix.of 1 := by rfl

/-- Concrete $2 \times 2$ lower-collinear matrix $\begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$
satisfying the strict nonzero-denominator ratio condition while having a zero diagonal entry. -/
def lColtCounterexample : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0

/-- `lColtCounterexample` belongs to `lColtStrictRatioSet 2` and `lColtSet 2`, yet admits no
Hadamard inverse for `lColtOne 2`. -/
theorem lColtCounterexample_mem_and_not_exists_hadamard_inv :
    lColtCounterexample ∈ lColtStrictRatioSet 2 ∧ lColtCounterexample ∈ lColtSet 2 ∧
      ¬ ∃ B : Matrix (Fin 2) (Fin 2) ℝ, lColtCounterexample ⊙ B = lColtOne 2 := by
  have hstrict : lColtCounterexample ∈ lColtStrictRatioSet 2 := by
    refine mem_lColtStrictRatioSet_iff.mpr
      ⟨fun i j hij ↦ ?_, fun _ ↦ 1, fun _ ↦ one_ne_zero, fun i j hj ↦ ?_⟩
    · have hj : j.1 ≠ 0 := by (have : i.1 < j.1 := hij; omega)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hj
    · have hj0 : j.1 = 0 := by omega
      change (if j.1 = 0 then (1 : ℝ) else 0) ≠ 0 ∧
        (if j.1 = 0 then (1 : ℝ) else 0) / (if j.1 = 0 then (1 : ℝ) else 0) = 1
      simp [hj0]
  refine ⟨hstrict, lColtStrictRatioSet_subset_lColtSet 2 hstrict, fun ⟨B, hB⟩ ↦ ?_⟩
  have h11 := congr($hB 1 1)
  norm_num [lColtCounterexample, lColtOne_apply] at h11

/-- Concrete $3 \times 3$ strictly upper-collinear matrix with $(0, 2)$- and $(1, 2)$-entries $1$
and all other entries $0$, satisfying the strict ratio condition while $M_{0,1} = 0$. -/
def uColtCounterexample : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 < 2 ∧ j.1 = 2 then 1 else 0

/-- `uColtCounterexample` belongs to `uColtStrictRatioSet 3` and `uColtSet 3`, yet admits no
Hadamard inverse for `uColtOne 3`. -/
theorem uColtCounterexample_mem_and_not_exists_hadamard_inv :
    uColtCounterexample ∈ uColtStrictRatioSet 3 ∧ uColtCounterexample ∈ uColtSet 3 ∧
      ¬ ∃ B : Matrix (Fin 3) (Fin 3) ℝ, uColtCounterexample ⊙ B = uColtOne 3 := by
  have hstrict : uColtCounterexample ∈ uColtStrictRatioSet 3 := by
    refine mem_uColtStrictRatioSet_iff.mpr
      ⟨fun i j hle ↦ ?_, fun _ ↦ 1, fun _ ↦ one_ne_zero, fun i j hij ↦ ?_⟩
    · have hnot : ¬ (i.1 < 2 ∧ j.1 = 2) := by (have : j.1 ≤ i.1 := hle; omega)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    · have hj2 : j.1 = 2 := by omega
      change (if i.1 + 1 < 2 ∧ j.1 = 2 then (1 : ℝ) else 0) ≠ 0 ∧
        (if i.1 < 2 ∧ j.1 = 2 then (1 : ℝ) else 0) /
          (if i.1 + 1 < 2 ∧ j.1 = 2 then (1 : ℝ) else 0) = 1
      simp [hj2]
  refine ⟨hstrict, uColtStrictRatioSet_subset_uColtSet 3 hstrict, fun ⟨B, hB⟩ ↦ ?_⟩
  have h01 := congr($hB 0 1)
  norm_num [uColtCounterexample, uColtOne_apply] at h01

/-- Concrete $2 \times 2$ matrix $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix} \in \mathcal{C}^2$
admitting no Hadamard inverse for $\mathbf{1}_2 \mathbf{1}_2^T$. -/
def coltCounterexample : Matrix (Fin 2) (Fin 2) ℝ := lColtCounterexample + uColtOne 2

/-- `coltCounterexample` belongs to `coltSet 2`, yet has no Hadamard inverse for `Matrix.of 1`. -/
theorem coltCounterexample_mem_and_not_exists_hadamard_inv :
    coltCounterexample ∈ coltSet 2 ∧
      ¬ ∃ B : Matrix (Fin 2) (Fin 2) ℝ, coltCounterexample ⊙ B = Matrix.of 1 := by
  refine ⟨mem_coltSet_iff.mpr ⟨lColtCounterexample,
      lColtCounterexample_mem_and_not_exists_hadamard_inv.2.1,
      uColtOne 2, uColtOne_mem_uColtSet 2, rfl⟩, fun ⟨B, hB⟩ ↦ ?_⟩
  have h11 := congr($hB 1 1)
  norm_num [coltCounterexample, lColtCounterexample, uColtOne_apply] at h11

/-! ### Repaired Hadamard unit groups and parameter-space isomorphisms -/

/-- Subset of $\mathcal{C}_L^N$ with nonzero diagonal entries, forming the Hadamard unit group. -/
def lColtUnitSet (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {M | M ∈ lColtSet N ∧ ∀ i : Fin N, M i i ≠ 0}

theorem lColtUnitSet_def (N : ℕ) :
    lColtUnitSet N = {M | M ∈ lColtSet N ∧ ∀ i : Fin N, M i i ≠ 0} := by rfl

@[simp, grind =]
theorem mem_lColtUnitSet_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    M ∈ lColtUnitSet N ↔ M ∈ lColtSet N ∧ ∀ i : Fin N, M i i ≠ 0 := by rfl

/-- When `γ` and `r` are entrywise nonzero, `lColtMatrix γ r` belongs to `lColtUnitSet N`. -/
theorem lColtMatrix_mem_lColtUnitSet {N : ℕ} {γ : Fin N → ℝ} {r : Fin (N - 1) → ℝ}
    (hγ : ∀ i, γ i ≠ 0) (hr : ∀ k, r k ≠ 0) : lColtMatrix γ r ∈ lColtUnitSet N :=
  ⟨lColtMatrix_mem_lColtSet γ hr, fun i ↦ by simpa using hγ i⟩

/-- Entrywise lower-triangular reciprocal matrix, equal to $1 / M_{i,j}$ for $j \le i$ and $0$
strictly above the diagonal. -/
noncomputable def lColtInv {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then 1 / M i j else 0

/-- Entrywise inversion of `γ` and `r` in `lColtMatrix` equals `lColtInv (lColtMatrix γ r)`. -/
theorem lColtMatrix_inv_eq_lColtInv {N : ℕ} (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) :
    lColtMatrix γ⁻¹ r⁻¹ = lColtInv (lColtMatrix γ r) := by
  ext i j; rcases le_or_gt j i with hle | hlt
  · rw [lColtMatrix_apply_of_le _ _ hle, lColtInv, Matrix.of_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hle h), lColtMatrix_apply_of_le _ _ hle]
    simp only [Pi.inv_apply, Finset.prod_inv_distrib, one_div, mul_inv_rev]; ring
  · simp [lColtInv, hlt, not_le_of_gt hlt]

/-- Characterization of Hadamard invertibility in `lColtSet N`: for `M ∈ lColtSet N`, nonzero
diagonal entries, nonzero lower-triangular entries, and Hadamard invertibility are equivalent. -/
theorem lColtSet_unit_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ lColtSet N) :
    ((∀ i : Fin N, M i i ≠ 0) ↔ ∀ i j : Fin N, j ≤ i → M i j ≠ 0) ∧
      ((∀ i : Fin N, M i i ≠ 0) ↔ ∃ B ∈ lColtSet N, M ⊙ B = lColtOne N) := by
  obtain ⟨r, hr, hMeq⟩ := mem_lColtSet_iff_exists_lColtMatrix.mp hM
  let γ := M.diag
  refine ⟨⟨fun hdiag i j hle ↦ ?_, fun hall i ↦ hall i i le_rfl⟩,
    ⟨fun hdiag ↦ ?_, fun ⟨B, _, hB⟩ i ↦ ?_⟩⟩
  · rw [hMeq, lColtMatrix_apply_of_le _ _ hle]
    exact mul_ne_zero (hdiag j) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr k)
  · refine ⟨lColtMatrix γ⁻¹ r⁻¹, lColtMatrix_mem_lColtSet _ fun k ↦ inv_ne_zero (hr k), ?_⟩
    calc
      M ⊙ lColtMatrix γ⁻¹ r⁻¹ = lColtMatrix γ r ⊙ lColtMatrix γ⁻¹ r⁻¹ := by
        conv_lhs => rw [hMeq]
      _ = lColtOne N := by
        rw [lColtMatrix_hadamard, lColtOne]; congr 1
        · ext i; exact mul_inv_cancel₀ (hdiag i)
        · ext k; exact mul_inv_cancel₀ (hr k)
  · have hii := congr($hB i i)
    simp only [Matrix.hadamard_apply, lColtOne_apply, le_refl, ↓reduceIte] at hii
    exact left_ne_zero_of_mul_eq_one hii

/-- Every Hadamard unit in `lColtUnitSet N` belongs to `lColtStrictRatioSet N`. -/
theorem lColtUnitSet_subset_lColtStrictRatioSet (N : ℕ) :
    lColtUnitSet N ⊆ lColtStrictRatioSet N := by
  intro M hM
  obtain ⟨hML, hdiag⟩ := mem_lColtUnitSet_iff.mp hM
  have hall := (lColtSet_unit_iff hML).1.mp hdiag
  obtain ⟨hupper, r, hr, hstep⟩ := mem_lColtSet_iff.mp hML
  refine mem_lColtStrictRatioSet_iff.mpr ⟨hupper, r, hr, fun i j hj ↦ ?_⟩
  have hne : M ⟨i.1, by omega⟩ j ≠ 0 := hall ⟨i.1, by omega⟩ j (Fin.mk_le_mk.mpr hj)
  exact ⟨hne, lColtSet_ratio_eq hstep i j hj hne⟩

/-- Uniqueness of `(γ, r)` for `lColtMatrix` whenever `γ` has no zero entries. -/
theorem lColtMatrix_inj_of_ne_zero {N : ℕ} {γ₁ γ₂ : Fin N → ℝ} {r₁ r₂ : Fin (N - 1) → ℝ}
    (hγ₁ : ∀ i, γ₁ i ≠ 0) (h : lColtMatrix γ₁ r₁ = lColtMatrix γ₂ r₂) : γ₁ = γ₂ ∧ r₁ = r₂ := by
  have hγ : γ₁ = γ₂ := funext fun i ↦ by simpa using congr($h i i)
  refine ⟨hγ, funext fun k ↦ ?_⟩
  have hk := congr($h ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩)
  rw [lColtMatrix_apply_subdiag, lColtMatrix_apply_subdiag, ← hγ] at hk
  exact mul_left_cancel₀ (hγ₁ ⟨k.1, by omega⟩) hk

private lemma lColtInv_mem_lColtUnitSet {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M ∈ lColtUnitSet N) : lColtInv M ∈ lColtUnitSet N := by
  obtain ⟨hML, hdiag⟩ := mem_lColtUnitSet_iff.mp hM
  obtain ⟨r, hr, hMeq⟩ := mem_lColtSet_iff_exists_lColtMatrix.mp hML
  have heq : lColtInv M = lColtMatrix M.diag⁻¹ r⁻¹ := by
    conv_lhs => rw [hMeq]
    exact (lColtMatrix_inv_eq_lColtInv M.diag r).symm
  rw [heq]
  exact lColtMatrix_mem_lColtUnitSet (fun i ↦ inv_ne_zero (hdiag i)) (fun k ↦ inv_ne_zero (hr k))

private lemma hadamard_lColtInv {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M ∈ lColtUnitSet N) : M ⊙ lColtInv M = lColtOne N := by
  obtain ⟨hML, hdiag⟩ := mem_lColtUnitSet_iff.mp hM
  have hall := (lColtSet_unit_iff hML).1.mp hdiag
  ext i j; rw [Matrix.hadamard_apply, lColtInv, Matrix.of_apply, lColtOne_apply]
  rcases le_or_gt j i with hle | hlt
  · simp [hle, one_div, mul_inv_cancel₀ (hall i j hle)]
  · simp [not_le_of_gt hlt]

/-- Repaired abelian group structure on `lColtUnitSet N` under `⊙` with identity `lColtOne N` and
entrywise lower-triangular inverse `lColtInv`. -/
noncomputable instance instCommGroupLColtUnitSet (N : ℕ) : CommGroup (lColtUnitSet N) where
  mul A B := ⟨A.1 ⊙ B.1, mem_lColtUnitSet_iff.mpr
    ⟨hadamard_mem_lColtSet (mem_lColtUnitSet_iff.mp A.2).1 (mem_lColtUnitSet_iff.mp B.2).1,
      fun i ↦ mul_ne_zero ((mem_lColtUnitSet_iff.mp A.2).2 i)
        ((mem_lColtUnitSet_iff.mp B.2).2 i)⟩⟩
  one := ⟨lColtOne N,
    mem_lColtUnitSet_iff.mpr ⟨lColtOne_mem_lColtSet N, fun i ↦ by simp [lColtOne]⟩⟩
  inv A := ⟨lColtInv A.1, by exact lColtInv_mem_lColtUnitSet A.2⟩
  mul_assoc _ _ _ := by exact Subtype.ext (Matrix.hadamard_assoc _ _ _)
  one_mul A := by
    exact Subtype.ext ((Matrix.hadamard_comm _ _).trans
      (hadamard_lColtOne_of_upper_zero (mem_lColtSet_iff.mp (mem_lColtUnitSet_iff.mp A.2).1).1))
  mul_one A := by
    exact Subtype.ext
      (hadamard_lColtOne_of_upper_zero (mem_lColtSet_iff.mp (mem_lColtUnitSet_iff.mp A.2).1).1)
  inv_mul_cancel A := by
    exact Subtype.ext ((Matrix.hadamard_comm _ _).trans (hadamard_lColtInv A.2))
  mul_comm _ _ := by exact Subtype.ext (Matrix.hadamard_comm _ _)

@[simp, grind =]
theorem coe_mul_lColtUnitSet {N : ℕ} (A B : lColtUnitSet N) :
    ((A * B : lColtUnitSet N) : Matrix (Fin N) (Fin N) ℝ) = A.1 ⊙ B.1 := by rfl

/-- The group identity of `lColtUnitSet N` coerces to `lColtOne N`. -/
theorem coe_one_lColtUnitSet (N : ℕ) :
    ((1 : lColtUnitSet N) : Matrix (Fin N) (Fin N) ℝ) = lColtOne N := by rfl

@[simp, grind =]
theorem coe_inv_lColtUnitSet {N : ℕ} (A : lColtUnitSet N) :
    ((A⁻¹ : lColtUnitSet N) : Matrix (Fin N) (Fin N) ℝ) = lColtInv A.1 := by rfl

/-- Multiplicative group isomorphism between `(lColtUnitSet N, ⊙)` and
`(Fin N → ℝˣ) × (Fin (N - 1) → ℝˣ)`. -/
noncomputable def lColtUnitMulEquiv (N : ℕ) :
    lColtUnitSet N ≃* ((Fin N → ℝˣ) × (Fin (N - 1) → ℝˣ)) where
  toFun M :=
    let hMu := mem_lColtUnitSet_iff.mp M.2
    let hall := (lColtSet_unit_iff hMu.1).1.mp hMu.2
    (fun i ↦ Units.mk0 (M.1 i i) (hMu.2 i),
      fun k ↦ Units.mk0
        (M.1 ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ / M.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩)
        (div_ne_zero (hall ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ (Fin.mk_le_mk.mpr (Nat.le_succ k.1)))
          (hMu.2 ⟨k.1, by omega⟩)))
  invFun p :=
    ⟨lColtMatrix (fun i ↦ (p.1 i : ℝ)) (fun k ↦ (p.2 k : ℝ)),
      lColtMatrix_mem_lColtUnitSet (fun i ↦ (p.1 i).ne_zero) (fun k ↦ (p.2 k).ne_zero)⟩
  left_inv M := Subtype.ext <| by
    have hMu := mem_lColtUnitSet_iff.mp M.2
    obtain ⟨r, _, hMeq⟩ := mem_lColtSet_iff_exists_lColtMatrix.mp hMu.1
    have hr_eq : (fun k : Fin (N - 1) ↦
        M.1 ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ / M.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩) = r := by
      ext k
      have hsub : M.1 ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ =
          M.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩ * r k := by
        conv_lhs => rw [hMeq]
        exact lColtMatrix_apply_subdiag M.1.diag r k
      rw [hsub, mul_div_cancel_left₀ _ (hMu.2 ⟨k.1, by omega⟩)]
    have hdiag_eq : (fun i : Fin N ↦ M.1 i i) = M.1.diag := rfl
    simpa [hr_eq, hdiag_eq] using hMeq.symm
  right_inv p := Prod.ext (funext fun i ↦ Units.ext (by simp))
    (funext fun k ↦ Units.ext (by simp [(p.1 ⟨k.1, by omega⟩).ne_zero]))
  map_mul' A B := Prod.ext (funext fun i ↦ Units.ext (by simp))
    (funext fun k ↦ Units.ext (by simp [mul_div_mul_comm]))

/-- Subset of $\mathcal{C}_U^N$ with nonzero superdiagonal entries, forming the Hadamard unit
group of `uColtSet N`. -/
def uColtUnitSet (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {M | M ∈ uColtSet N ∧ ∀ i : Fin (N - 1), M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0}

theorem uColtUnitSet_def (N : ℕ) :
    uColtUnitSet N =
      {M | M ∈ uColtSet N ∧ ∀ i : Fin (N - 1), M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_uColtUnitSet_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    M ∈ uColtUnitSet N ↔
      M ∈ uColtSet N ∧ ∀ i : Fin (N - 1), M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0 := by rfl

/-- When `γ'` and `r'` are entrywise nonzero, `uColtMatrix γ' r'` belongs to `uColtUnitSet N`. -/
theorem uColtMatrix_mem_uColtUnitSet {N : ℕ} {γ' : Fin (N - 1) → ℝ} {r' : Fin (N - 2) → ℝ}
    (hγ' : ∀ i, γ' i ≠ 0) (hr' : ∀ k, r' k ≠ 0) : uColtMatrix γ' r' ∈ uColtUnitSet N :=
  ⟨uColtMatrix_mem_uColtSet γ' hr', fun i ↦ by simpa using hγ' i⟩

/-- Entrywise strictly-upper-triangular reciprocal matrix, equal to $1 / M_{i,j}$ for $i < j$ and
$0$ on and below the diagonal. -/
noncomputable def uColtInv {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i < j then 1 / M i j else 0

/-- Entrywise inversion of `γ'` and `r'` in `uColtMatrix` equals `uColtInv (uColtMatrix γ' r')`. -/
theorem uColtMatrix_inv_eq_uColtInv {N : ℕ} (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    uColtMatrix γ'⁻¹ r'⁻¹ = uColtInv (uColtMatrix γ' r') := by
  ext i j; rcases le_or_gt j i with hle | hlt
  · simp [uColtInv, hle, not_lt_of_ge hle]
  · rw [uColtMatrix_apply_of_lt _ _ hlt, uColtInv, Matrix.of_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), uColtMatrix_apply_of_lt _ _ hlt]
    simp only [Pi.inv_apply, Finset.prod_inv_distrib, one_div, mul_inv_rev]; ring

/-- Characterization of Hadamard invertibility in `uColtSet N`: for `M ∈ uColtSet N`, nonzero
superdiagonal entries, nonzero strictly-upper entries, and Hadamard invertibility coincide. -/
theorem uColtSet_unit_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ uColtSet N) :
    ((∀ i : Fin (N - 1), M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0) ↔
        ∀ i j : Fin N, i < j → M i j ≠ 0) ∧
      ((∀ i : Fin (N - 1), M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0) ↔
        ∃ B ∈ uColtSet N, M ⊙ B = uColtOne N) := by
  obtain ⟨r', hr', hMeq⟩ := mem_uColtSet_iff_exists_uColtMatrix.mp hM
  let γ' : Fin (N - 1) → ℝ := fun i ↦ M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
  refine ⟨⟨fun hsup i j hlt ↦ ?_,
      fun hall i ↦ hall ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))⟩,
    ⟨fun hsup ↦ ?_, fun ⟨B, _, hB⟩ i ↦ ?_⟩⟩
  · rw [hMeq, uColtMatrix_apply_of_lt _ _ hlt]
    exact mul_ne_zero (hsup ⟨j.1 - 1, by omega⟩) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr' k)
  · refine ⟨uColtMatrix γ'⁻¹ r'⁻¹, uColtMatrix_mem_uColtSet _ fun k ↦ inv_ne_zero (hr' k), ?_⟩
    calc
      M ⊙ uColtMatrix γ'⁻¹ r'⁻¹ = uColtMatrix γ' r' ⊙ uColtMatrix γ'⁻¹ r'⁻¹ := by
        conv_lhs => rw [hMeq]
      _ = uColtOne N := by
        rw [uColtMatrix_hadamard, uColtOne]; congr 1
        · ext i; exact mul_inv_cancel₀ (hsup i)
        · ext k; exact mul_inv_cancel₀ (hr' k)
  · have hlt : (⟨i.1, by omega⟩ : Fin N) < ⟨i.1 + 1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)
    have hval := congr($hB ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)
    rw [Matrix.hadamard_apply, uColtOne_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)] at hval
    exact left_ne_zero_of_mul_eq_one hval

/-- Every Hadamard unit in `uColtUnitSet N` belongs to `uColtStrictRatioSet N`. -/
theorem uColtUnitSet_subset_uColtStrictRatioSet (N : ℕ) :
    uColtUnitSet N ⊆ uColtStrictRatioSet N := by
  intro M hM
  obtain ⟨hMU, hsup⟩ := mem_uColtUnitSet_iff.mp hM
  have hall := (uColtSet_unit_iff hMU).1.mp hsup
  obtain ⟨hlower, r', hr', hstep⟩ := mem_uColtSet_iff.mp hMU
  refine mem_uColtStrictRatioSet_iff.mpr ⟨hlower, r', hr', fun i j hij ↦ ?_⟩
  have hne : M ⟨i.1 + 1, by omega⟩ j ≠ 0 := hall ⟨i.1 + 1, by omega⟩ j (Fin.mk_lt_mk.mpr hij)
  exact ⟨hne, uColtSet_ratio_eq hstep i j hij hne⟩

/-- Uniqueness of `(γ', r')` for `uColtMatrix` whenever `γ'` has no zero entries. -/
theorem uColtMatrix_inj_of_ne_zero {N : ℕ} {γ'₁ γ'₂ : Fin (N - 1) → ℝ}
    {r'₁ r'₂ : Fin (N - 2) → ℝ} (hγ'₁ : ∀ i, γ'₁ i ≠ 0)
    (h : uColtMatrix γ'₁ r'₁ = uColtMatrix γ'₂ r'₂) : γ'₁ = γ'₂ ∧ r'₁ = r'₂ := by
  have hγ' : γ'₁ = γ'₂ := funext fun i ↦ by
    simpa using congr($h ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)
  refine ⟨hγ', funext fun k ↦ ?_⟩
  have hk := congr($h ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩)
  rw [uColtMatrix_apply_second_superdiag, uColtMatrix_apply_second_superdiag, ← hγ'] at hk
  exact mul_left_cancel₀ (hγ'₁ ⟨k.1 + 1, by omega⟩) hk

private lemma uColtInv_mem_uColtUnitSet {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M ∈ uColtUnitSet N) : uColtInv M ∈ uColtUnitSet N := by
  obtain ⟨hMU, hsup⟩ := mem_uColtUnitSet_iff.mp hM
  obtain ⟨r', hr', hMeq⟩ := mem_uColtSet_iff_exists_uColtMatrix.mp hMU
  have heq : uColtInv M =
      uColtMatrix (fun i : Fin (N - 1) ↦ M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)⁻¹ r'⁻¹ := by
    conv_lhs => rw [hMeq]
    exact (uColtMatrix_inv_eq_uColtInv _ r').symm
  rw [heq]
  exact uColtMatrix_mem_uColtUnitSet (fun i ↦ inv_ne_zero (hsup i)) (fun k ↦ inv_ne_zero (hr' k))

private lemma hadamard_uColtInv {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M ∈ uColtUnitSet N) : M ⊙ uColtInv M = uColtOne N := by
  obtain ⟨hMU, hsup⟩ := mem_uColtUnitSet_iff.mp hM
  have hall := (uColtSet_unit_iff hMU).1.mp hsup
  ext i j; rw [Matrix.hadamard_apply, uColtInv, Matrix.of_apply, uColtOne_apply]
  rcases le_or_gt j i with hle | hlt
  · simp [not_lt_of_ge hle]
  · simp [hlt, one_div, mul_inv_cancel₀ (hall i j hlt)]

/-- Repaired abelian group structure on `uColtUnitSet N` under `⊙` with identity `uColtOne N` and
entrywise strictly-upper-triangular inverse `uColtInv`. -/
noncomputable instance instCommGroupUColtUnitSet (N : ℕ) : CommGroup (uColtUnitSet N) where
  mul A B := ⟨A.1 ⊙ B.1, mem_uColtUnitSet_iff.mpr
    ⟨hadamard_mem_uColtSet (mem_uColtUnitSet_iff.mp A.2).1 (mem_uColtUnitSet_iff.mp B.2).1,
      fun i ↦ mul_ne_zero ((mem_uColtUnitSet_iff.mp A.2).2 i)
        ((mem_uColtUnitSet_iff.mp B.2).2 i)⟩⟩
  one := ⟨uColtOne N,
    mem_uColtUnitSet_iff.mpr ⟨uColtOne_mem_uColtSet N, fun i ↦ by simp [uColtOne]⟩⟩
  inv A := ⟨uColtInv A.1, by exact uColtInv_mem_uColtUnitSet A.2⟩
  mul_assoc _ _ _ := by exact Subtype.ext (Matrix.hadamard_assoc _ _ _)
  one_mul A := by
    exact Subtype.ext ((Matrix.hadamard_comm _ _).trans
      (hadamard_uColtOne_of_lower_zero (mem_uColtSet_iff.mp (mem_uColtUnitSet_iff.mp A.2).1).1))
  mul_one A := by
    exact Subtype.ext
      (hadamard_uColtOne_of_lower_zero (mem_uColtSet_iff.mp (mem_uColtUnitSet_iff.mp A.2).1).1)
  inv_mul_cancel A := by
    exact Subtype.ext ((Matrix.hadamard_comm _ _).trans (hadamard_uColtInv A.2))
  mul_comm _ _ := by exact Subtype.ext (Matrix.hadamard_comm _ _)

@[simp, grind =]
theorem coe_mul_uColtUnitSet {N : ℕ} (A B : uColtUnitSet N) :
    ((A * B : uColtUnitSet N) : Matrix (Fin N) (Fin N) ℝ) = A.1 ⊙ B.1 := by rfl

/-- The group identity of `uColtUnitSet N` coerces to `uColtOne N`. -/
theorem coe_one_uColtUnitSet (N : ℕ) :
    ((1 : uColtUnitSet N) : Matrix (Fin N) (Fin N) ℝ) = uColtOne N := by rfl

@[simp, grind =]
theorem coe_inv_uColtUnitSet {N : ℕ} (A : uColtUnitSet N) :
    ((A⁻¹ : uColtUnitSet N) : Matrix (Fin N) (Fin N) ℝ) = uColtInv A.1 := by rfl

/-- Multiplicative group isomorphism between `(uColtUnitSet N, ⊙)` and
`(Fin (N - 1) → ℝˣ) × (Fin (N - 2) → ℝˣ)`. -/
noncomputable def uColtUnitMulEquiv (N : ℕ) :
    uColtUnitSet N ≃* ((Fin (N - 1) → ℝˣ) × (Fin (N - 2) → ℝˣ)) where
  toFun M :=
    let hMu := mem_uColtUnitSet_iff.mp M.2
    let hall := (uColtSet_unit_iff hMu.1).1.mp hMu.2
    (fun i ↦ Units.mk0 (M.1 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) (hMu.2 i),
      fun k ↦ Units.mk0
        (M.1 ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩ / M.1 ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩)
        (div_ne_zero (hall ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
          (hMu.2 ⟨k.1 + 1, by omega⟩)))
  invFun p :=
    ⟨uColtMatrix (fun i ↦ (p.1 i : ℝ)) (fun k ↦ (p.2 k : ℝ)),
      uColtMatrix_mem_uColtUnitSet (fun i ↦ (p.1 i).ne_zero) (fun k ↦ (p.2 k).ne_zero)⟩
  left_inv M := Subtype.ext <| by
    have hMu := mem_uColtUnitSet_iff.mp M.2
    obtain ⟨r', _, hMeq⟩ := mem_uColtSet_iff_exists_uColtMatrix.mp hMu.1
    have hr'_eq : (fun k : Fin (N - 2) ↦
        M.1 ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩ /
          M.1 ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩) = r' := by
      ext k
      have hsec : M.1 ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩ =
          M.1 ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ * r' k := by
        conv_lhs => rw [hMeq]
        exact uColtMatrix_apply_second_superdiag _ r' k
      rw [hsec, mul_div_cancel_left₀ _ (hMu.2 ⟨k.1 + 1, by omega⟩)]
    simpa [hr'_eq] using hMeq.symm
  right_inv p := Prod.ext (funext fun i ↦ Units.ext (by simp))
    (funext fun k ↦ Units.ext <| by
      have hne : (p.1 ⟨k.1 + 1, by omega⟩ : ℝ) ≠ 0 := (p.1 ⟨k.1 + 1, by omega⟩).ne_zero
      change uColtMatrix (fun i ↦ (p.1 i : ℝ)) (fun k ↦ (p.2 k : ℝ))
          ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩ /
        uColtMatrix (fun i ↦ (p.1 i : ℝ)) (fun k ↦ (p.2 k : ℝ))
          ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ = (p.2 k : ℝ)
      have hden : uColtMatrix (fun i ↦ (p.1 i : ℝ)) (fun k ↦ (p.2 k : ℝ))
          ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ = (p.1 ⟨k.1 + 1, by omega⟩ : ℝ) :=
        uColtMatrix_apply_superdiag _ _ ⟨k.1 + 1, by omega⟩
      rw [uColtMatrix_apply_second_superdiag, hden, mul_div_cancel_left₀ _ hne])
  map_mul' A B := Prod.ext (funext fun i ↦ Units.ext (by simp))
    (funext fun k ↦ Units.ext (by simp [mul_div_mul_comm]))

/-- Subset of $\mathcal{C}^N$ with all entries nonzero, forming the Hadamard unit group. -/
def coltUnitSet (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {M | M ∈ coltSet N ∧ ∀ i j : Fin N, M i j ≠ 0}

theorem coltUnitSet_def (N : ℕ) :
    coltUnitSet N = {M | M ∈ coltSet N ∧ ∀ i j : Fin N, M i j ≠ 0} := by rfl

@[simp, grind =]
theorem mem_coltUnitSet_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    M ∈ coltUnitSet N ↔ M ∈ coltSet N ∧ ∀ i j : Fin N, M i j ≠ 0 := by rfl

/-- Direct-sum decomposition of `coltUnitSet N` into `lColtUnitSet N` and `uColtUnitSet N`. -/
theorem mem_coltUnitSet_iff_exists_add {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    M ∈ coltUnitSet N ↔ ∃ A ∈ lColtUnitSet N, ∃ B ∈ uColtUnitSet N, M = A + B := by
  constructor
  · rintro ⟨hMc, hall⟩
    obtain ⟨A, hA, B, hB, rfl⟩ := mem_coltSet_iff.mp hMc
    have hA0 := (mem_lColtSet_iff.mp hA).1
    have hB0 := (mem_uColtSet_iff.mp hB).1
    have hAu : A ∈ lColtUnitSet N := ⟨hA, fun i ↦ by
      have h := hall i i; rwa [Matrix.add_apply, hB0 i i le_rfl, add_zero] at h⟩
    have hBu : B ∈ uColtUnitSet N := ⟨hB, fun i ↦ by
      have h := hall ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
      rwa [Matrix.add_apply, hA0 _ _ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)), zero_add] at h⟩
    exact ⟨A, hAu, B, hBu, rfl⟩
  · rintro ⟨A, hAu, B, hBu, rfl⟩
    obtain ⟨hAL, hAdiag⟩ := mem_lColtUnitSet_iff.mp hAu
    obtain ⟨hBU, hBsup⟩ := mem_uColtUnitSet_iff.mp hBu
    refine ⟨mem_coltSet_iff.mpr ⟨A, hAL, B, hBU, rfl⟩, fun i j ↦ ?_⟩
    rcases le_or_gt j i with hle | hlt
    · rw [Matrix.add_apply, (mem_uColtSet_iff.mp hBU).1 i j hle, add_zero]
      exact (lColtSet_unit_iff hAL).1.mp hAdiag i j hle
    · rw [Matrix.add_apply, (mem_lColtSet_iff.mp hAL).1 i j hlt, zero_add]
      exact (uColtSet_unit_iff hBU).1.mp hBsup i j hlt

/-- When `γ`, `γ'`, `r`, and `r'` are entrywise nonzero, `coltMatrix γ γ' r r' ∈ coltUnitSet N`. -/
theorem coltMatrix_mem_coltUnitSet {N : ℕ} {γ : Fin N → ℝ} {γ' : Fin (N - 1) → ℝ}
    {r : Fin (N - 1) → ℝ} {r' : Fin (N - 2) → ℝ}
    (hγ : ∀ i, γ i ≠ 0) (hγ' : ∀ i, γ' i ≠ 0) (hr : ∀ k, r k ≠ 0) (hr' : ∀ k, r' k ≠ 0) :
    coltMatrix γ γ' r r' ∈ coltUnitSet N :=
  mem_coltUnitSet_iff_exists_add.mpr
    ⟨lColtMatrix γ r, lColtMatrix_mem_lColtUnitSet hγ hr,
      uColtMatrix γ' r', uColtMatrix_mem_uColtUnitSet hγ' hr', coltMatrix_def γ γ' r r'⟩

/-- Uniqueness of `(γ, γ', r, r')` for `coltMatrix` whenever `γ` and `γ'` are entrywise nonzero. -/
theorem coltMatrix_inj_of_ne_zero {N : ℕ} {γ₁ γ₂ : Fin N → ℝ} {γ'₁ γ'₂ : Fin (N - 1) → ℝ}
    {r₁ r₂ : Fin (N - 1) → ℝ} {r'₁ r'₂ : Fin (N - 2) → ℝ}
    (hγ₁ : ∀ i, γ₁ i ≠ 0) (hγ'₁ : ∀ i, γ'₁ i ≠ 0)
    (h : coltMatrix γ₁ γ'₁ r₁ r'₁ = coltMatrix γ₂ γ'₂ r₂ r'₂) :
    γ₁ = γ₂ ∧ γ'₁ = γ'₂ ∧ r₁ = r₂ ∧ r'₁ = r'₂ := by
  rw [coltMatrix_def, coltMatrix_def] at h
  obtain ⟨hL, hU⟩ := eq_and_eq_of_triangular_add_eq
    (fun _ _ ↦ lColtMatrix_apply_of_lt γ₁ r₁) (fun _ _ ↦ lColtMatrix_apply_of_lt γ₂ r₂)
    (fun _ _ ↦ uColtMatrix_apply_of_le γ'₁ r'₁) (fun _ _ ↦ uColtMatrix_apply_of_le γ'₂ r'₂) h
  exact ⟨(lColtMatrix_inj_of_ne_zero hγ₁ hL).1, (uColtMatrix_inj_of_ne_zero hγ'₁ hU).1,
    (lColtMatrix_inj_of_ne_zero hγ₁ hL).2, (uColtMatrix_inj_of_ne_zero hγ'₁ hU).2⟩

/-- Entrywise reciprocal matrix `Matrix.of fun i j ↦ 1 / M i j` on `coltUnitSet N`. -/
noncomputable def coltInv {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ 1 / M i j

private lemma coltInv_mem_coltUnitSet {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M ∈ coltUnitSet N) : coltInv M ∈ coltUnitSet N := by
  obtain ⟨A, hAu, B, hBu, hAB⟩ := mem_coltUnitSet_iff_exists_add.mp hM
  have hA0 := (mem_lColtSet_iff.mp (mem_lColtUnitSet_iff.mp hAu).1).1
  have hB0 := (mem_uColtSet_iff.mp (mem_uColtUnitSet_iff.mp hBu).1).1
  refine mem_coltUnitSet_iff_exists_add.mpr
    ⟨lColtInv A, lColtInv_mem_lColtUnitSet hAu, uColtInv B, uColtInv_mem_uColtUnitSet hBu, ?_⟩
  ext i j; rw [coltInv, hAB, Matrix.of_apply, Matrix.add_apply, Matrix.add_apply,
    lColtInv, uColtInv, Matrix.of_apply, Matrix.of_apply]
  rcases le_or_gt j i with hle | hlt
  · simp [hle, not_lt_of_ge hle, hB0 i j hle]
  · simp [hlt, not_le_of_gt hlt, hA0 i j hlt]

private lemma hadamard_coltInv {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M ∈ coltUnitSet N) : M ⊙ coltInv M = Matrix.of 1 := by
  ext i j; simp [coltInv, one_div, mul_inv_cancel₀ ((mem_coltUnitSet_iff.mp hM).2 i j)]

/-- Repaired abelian group structure on `coltUnitSet N` under `⊙` with identity `Matrix.of 1`
($\mathbf{1}_N \mathbf{1}_N^T$) and entrywise reciprocal inverse `coltInv`. -/
noncomputable instance instCommGroupColtUnitSet (N : ℕ) : CommGroup (coltUnitSet N) where
  mul A B := ⟨A.1 ⊙ B.1, mem_coltUnitSet_iff.mpr
    ⟨hadamard_mem_coltSet (mem_coltUnitSet_iff.mp A.2).1 (mem_coltUnitSet_iff.mp B.2).1,
      fun i j ↦ mul_ne_zero ((mem_coltUnitSet_iff.mp A.2).2 i j)
        ((mem_coltUnitSet_iff.mp B.2).2 i j)⟩⟩
  one := ⟨Matrix.of 1, mem_coltUnitSet_iff.mpr ⟨of_one_mem_coltSet N, fun _ _ ↦ one_ne_zero⟩⟩
  inv A := ⟨coltInv A.1, by exact coltInv_mem_coltUnitSet A.2⟩
  mul_assoc _ _ _ := by exact Subtype.ext (Matrix.hadamard_assoc _ _ _)
  one_mul A := by exact Subtype.ext (Matrix.of_one_hadamard A.1)
  mul_one A := by exact Subtype.ext (Matrix.hadamard_of_one A.1)
  inv_mul_cancel A := by
    exact Subtype.ext ((Matrix.hadamard_comm _ _).trans (hadamard_coltInv A.2))
  mul_comm _ _ := by exact Subtype.ext (Matrix.hadamard_comm _ _)

@[simp, grind =]
theorem coe_mul_coltUnitSet {N : ℕ} (A B : coltUnitSet N) :
    ((A * B : coltUnitSet N) : Matrix (Fin N) (Fin N) ℝ) = A.1 ⊙ B.1 := by rfl

/-- The group identity of `coltUnitSet N` coerces to `Matrix.of 1`. -/
theorem coe_one_coltUnitSet (N : ℕ) :
    ((1 : coltUnitSet N) : Matrix (Fin N) (Fin N) ℝ) = Matrix.of 1 := by rfl

@[simp, grind =]
theorem coe_inv_coltUnitSet {N : ℕ} (A : coltUnitSet N) :
    ((A⁻¹ : coltUnitSet N) : Matrix (Fin N) (Fin N) ℝ) = coltInv A.1 := by rfl

/-! ### Diagonal matrix scaling, transpose helpers, and scaling permutations -/

/-- Left-multiplying `lColtMatrix γ r` by `Matrix.diagonal x` (for nonzero `x`) updates `γ` to
`x * γ` and `r` to `i ↦ (x (i + 1) / x i) * r i`. -/
theorem diagonal_mul_lColtMatrix {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, x i ≠ 0)
    (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) :
    Matrix.diagonal x * lColtMatrix γ r =
      lColtMatrix (x * γ)
        (fun i : Fin (N - 1) ↦ (x ⟨i.1 + 1, by omega⟩ / x ⟨i.1, by omega⟩) * r i) := by
  refine eq_lColtMatrix_of_step (fun i j hlt ↦ by simp [hlt]) (fun i ↦ by simp) fun i j hj ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul, lColtMatrix_succ_row γ r i j hj]
  calc
    x ⟨i.1 + 1, by omega⟩ * (r i * lColtMatrix γ r ⟨i.1, by omega⟩ j)
        = (x ⟨i.1 + 1, by omega⟩ / x ⟨i.1, by omega⟩ * x ⟨i.1, by omega⟩) *
            (r i * lColtMatrix γ r ⟨i.1, by omega⟩ j) := by
            rw [div_mul_cancel₀ _ (hx ⟨i.1, by omega⟩)]
    _ = (x ⟨i.1 + 1, by omega⟩ / x ⟨i.1, by omega⟩ * r i) *
          (x ⟨i.1, by omega⟩ * lColtMatrix γ r ⟨i.1, by omega⟩ j) := by ring

/-- Right-multiplying `lColtMatrix γ r` by `Matrix.diagonal x` scales `γ` to `γ * x` and preserves
`r`. -/
@[simp, grind =]
theorem lColtMatrix_mul_diagonal {N : ℕ} (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) (x : Fin N → ℝ) :
    lColtMatrix γ r * Matrix.diagonal x = lColtMatrix (γ * x) r := by
  refine eq_lColtMatrix_of_step (fun i j hlt ↦ by simp [hlt]) (fun i ↦ by simp) fun i j hj ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, lColtMatrix_succ_row γ r i j hj, mul_assoc]

/-- Left-multiplying `uColtMatrix γ' r'` by `Matrix.diagonal x` (for nonzero `x`) updates `γ'` to
`i ↦ x i * γ' i` and `r'` to `i ↦ (x i / x (i + 1)) * r' i`. -/
theorem diagonal_mul_uColtMatrix {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, x i ≠ 0)
    (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    Matrix.diagonal x * uColtMatrix γ' r' =
      uColtMatrix (fun i : Fin (N - 1) ↦ x ⟨i.1, by omega⟩ * γ' i)
        (fun i : Fin (N - 2) ↦ (x ⟨i.1, by omega⟩ / x ⟨i.1 + 1, by omega⟩) * r' i) := by
  refine eq_uColtMatrix_of_step (fun i j hle ↦ by simp [hle]) (fun i ↦ by simp) fun i j hij ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul, uColtMatrix_pred_row γ' r' i j hij]
  calc
    x ⟨i.1, by omega⟩ * (r' i * uColtMatrix γ' r' ⟨i.1 + 1, by omega⟩ j)
        = (x ⟨i.1, by omega⟩ / x ⟨i.1 + 1, by omega⟩ * x ⟨i.1 + 1, by omega⟩) *
            (r' i * uColtMatrix γ' r' ⟨i.1 + 1, by omega⟩ j) := by
            rw [div_mul_cancel₀ _ (hx ⟨i.1 + 1, by omega⟩)]
    _ = (x ⟨i.1, by omega⟩ / x ⟨i.1 + 1, by omega⟩ * r' i) *
          (x ⟨i.1 + 1, by omega⟩ * uColtMatrix γ' r' ⟨i.1 + 1, by omega⟩ j) := by ring

/-- Right-multiplying `uColtMatrix γ' r'` by `Matrix.diagonal x` updates `γ'` to
`i ↦ γ' i * x (i + 1)` and preserves `r'`. -/
@[simp, grind =]
theorem uColtMatrix_mul_diagonal {N : ℕ} (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    (x : Fin N → ℝ) :
    uColtMatrix γ' r' * Matrix.diagonal x =
      uColtMatrix (fun i : Fin (N - 1) ↦ γ' i * x ⟨i.1 + 1, by omega⟩) r' := by
  refine eq_uColtMatrix_of_step (fun i j hle ↦ by simp [hle]) (fun i ↦ by simp) fun i j hij ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, uColtMatrix_pred_row γ' r' i j hij, mul_assoc]

/-- Left diagonal scaling formula for `coltMatrix` with nonzero vector `x`. -/
theorem diagonal_mul_coltMatrix {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, x i ≠ 0)
    (γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ) (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    Matrix.diagonal x * coltMatrix γ γ' r r' =
      coltMatrix (x * γ) (fun i : Fin (N - 1) ↦ x ⟨i.1, by omega⟩ * γ' i)
        (fun i : Fin (N - 1) ↦ (x ⟨i.1 + 1, by omega⟩ / x ⟨i.1, by omega⟩) * r i)
        (fun i : Fin (N - 2) ↦ (x ⟨i.1, by omega⟩ / x ⟨i.1 + 1, by omega⟩) * r' i) := by
  rw [coltMatrix_def, Matrix.mul_add, diagonal_mul_lColtMatrix hx, diagonal_mul_uColtMatrix hx,
    coltMatrix_def]

/-- Right diagonal scaling formula for `coltMatrix`. -/
@[simp, grind =]
theorem coltMatrix_mul_diagonal {N : ℕ} (γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) (x : Fin N → ℝ) :
    coltMatrix γ γ' r r' * Matrix.diagonal x =
      coltMatrix (γ * x) (fun i : Fin (N - 1) ↦ γ' i * x ⟨i.1 + 1, by omega⟩) r r' := by
  rw [coltMatrix_def, Matrix.add_mul, lColtMatrix_mul_diagonal, uColtMatrix_mul_diagonal,
    coltMatrix_def]

/-- Two-sided diagonal scaling formula for `coltMatrix` used in each outer IPOT / FS-2 update. -/
theorem diagonal_mul_coltMatrix_mul_diagonal {N : ℕ} {φ : Fin N → ℝ} (hφ : ∀ i, φ i ≠ 0)
    (ψ γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ) (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    Matrix.diagonal φ * coltMatrix γ γ' r r' * Matrix.diagonal ψ =
      coltMatrix (φ * γ * ψ)
        (fun i : Fin (N - 1) ↦ φ ⟨i.1, by omega⟩ * γ' i * ψ ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (N - 1) ↦ (φ ⟨i.1 + 1, by omega⟩ / φ ⟨i.1, by omega⟩) * r i)
        (fun i : Fin (N - 2) ↦ (φ ⟨i.1, by omega⟩ / φ ⟨i.1 + 1, by omega⟩) * r' i) := by
  rw [diagonal_mul_coltMatrix hφ, coltMatrix_mul_diagonal]

/-- Explicit transpose decomposition of `lColtMatrix γ r` (for nonzero `γ`) as `Matrix.diagonal γ`
plus a `uColtMatrix`. -/
theorem lColtMatrix_transpose {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i, γ i ≠ 0) (r : Fin (N - 1) → ℝ) :
    (lColtMatrix γ r)ᵀ = Matrix.diagonal γ +
      uColtMatrix (fun i : Fin (N - 1) ↦ γ ⟨i.1, by omega⟩ * r i)
        (fun k : Fin (N - 2) ↦
          (γ ⟨k.1, by omega⟩ / γ ⟨k.1 + 1, by omega⟩) * r ⟨k.1, by omega⟩) := by
  suffices hsub : (lColtMatrix γ r)ᵀ - Matrix.diagonal γ =
      uColtMatrix (fun i : Fin (N - 1) ↦ γ ⟨i.1, by omega⟩ * r i)
        (fun k : Fin (N - 2) ↦ (γ ⟨k.1, by omega⟩ / γ ⟨k.1 + 1, by omega⟩) * r ⟨k.1, by omega⟩) by
    rw [← hsub, add_sub_cancel]
  refine eq_uColtMatrix_of_step ?_ ?_ ?_
  · intro i j hle; rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · simp [Matrix.diagonal_apply_ne _ (ne_of_gt hlt), hlt]
  · intro i; simp
  · intro k j hkj
    have hne1 : (⟨k.1, by omega⟩ : Fin N) ≠ j := by
      intro h; have := congr_arg Fin.val h; change k.1 = j.1 at this; omega
    have hne2 : (⟨k.1 + 1, by omega⟩ : Fin N) ≠ j := by
      intro h; have := congr_arg Fin.val h; change k.1 + 1 = j.1 at this; omega
    simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.diagonal_apply_ne _ hne1,
      Matrix.diagonal_apply_ne _ hne2, sub_zero]
    let m : Fin (N - 1) := ⟨k.1, by omega⟩
    have hcol := lColtMatrix_succ_col_mul γ r j m (Nat.le_of_lt hkj)
    refine mul_right_cancel₀ (hγ ⟨k.1 + 1, by omega⟩) ?_
    calc
      lColtMatrix γ r j ⟨k.1, by omega⟩ * γ ⟨k.1 + 1, by omega⟩
          = lColtMatrix γ r j ⟨k.1 + 1, by omega⟩ * (γ ⟨k.1, by omega⟩ * r m) := hcol
      _ = (γ ⟨k.1, by omega⟩ / γ ⟨k.1 + 1, by omega⟩ * γ ⟨k.1 + 1, by omega⟩) *
            (r m * lColtMatrix γ r j ⟨k.1 + 1, by omega⟩) := by
            rw [div_mul_cancel₀ _ (hγ ⟨k.1 + 1, by omega⟩)]; ring
      _ = (γ ⟨k.1, by omega⟩ / γ ⟨k.1 + 1, by omega⟩ * r m *
            lColtMatrix γ r j ⟨k.1 + 1, by omega⟩) * γ ⟨k.1 + 1, by omega⟩ := by ring

private lemma card_filter_fin_interval {M a b : ℕ} (hb : b ≤ M) :
    (Finset.univ.filter (fun k : Fin M ↦ a ≤ k.1 ∧ k.1 < b)).card = b - a := by
  let f : Fin (b - a) ↪ Fin M := ⟨fun t ↦ ⟨a + t.1, by omega⟩, fun x y h ↦ Fin.ext (by
    have := congr_arg Fin.val h; change a + x.1 = a + y.1 at this; omega)⟩
  have hmap : Finset.univ.filter (fun k : Fin M ↦ a ≤ k.1 ∧ k.1 < b) = Finset.univ.map f := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hk ↦ ⟨⟨k.1 - a, by omega⟩, by change a + (k.1 - a) = k.1; omega⟩,
      fun ⟨t, ht⟩ ↦ by change a + t.1 = k.1 at ht; omega⟩
  rw [hmap, Finset.card_map, Finset.card_fin]

/-- Symmetry of a constant-parameter `coltMatrix`, covering the 1D uniform-grid Sinkhorn kernel
$K_{i,j} = c \lambda^{|i - j|}$. -/
theorem coltMatrix_const_transpose {N : ℕ} (c lam : ℝ) :
    (coltMatrix (fun _ : Fin N ↦ c) (fun _ : Fin (N - 1) ↦ c * lam)
      (fun _ : Fin (N - 1) ↦ lam) (fun _ : Fin (N - 2) ↦ lam))ᵀ =
      coltMatrix (fun _ : Fin N ↦ c) (fun _ : Fin (N - 1) ↦ c * lam)
        (fun _ : Fin (N - 1) ↦ lam) (fun _ : Fin (N - 2) ↦ lam) := by
  have hentry : ∀ {i j : Fin N}, i < j →
      lColtMatrix (fun _ : Fin N ↦ c) (fun _ : Fin (N - 1) ↦ lam) j i =
        uColtMatrix (fun _ : Fin (N - 1) ↦ c * lam) (fun _ : Fin (N - 2) ↦ lam) i j := by
    intro i j hij; have hij_val : i.1 < j.1 := hij
    rw [lColtMatrix_apply_of_le _ _ (le_of_lt hij), uColtMatrix_apply_of_lt _ _ hij]
    simp only [Finset.prod_const]
    have hfilt : Finset.univ.filter (fun k : Fin (N - 2) ↦ i.1 ≤ k.1 ∧ k.1 + 1 < j.1) =
        Finset.univ.filter (fun k : Fin (N - 2) ↦ i.1 ≤ k.1 ∧ k.1 < j.1 - 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt, card_filter_fin_interval (by omega), card_filter_fin_interval (by omega)]
    have hpow : j.1 - i.1 = (j.1 - 1 - i.1) + 1 := by omega
    rw [hpow, pow_succ']; ring
  ext i j; rw [Matrix.transpose_apply]; rcases lt_trichotomy i j with hij | rfl | hji
  · rw [coltMatrix_apply_of_le _ _ _ _ (le_of_lt hij), coltMatrix_apply_of_lt _ _ _ _ hij,
      hentry hij]
  · rfl
  · rw [coltMatrix_apply_of_lt _ _ _ _ hji, coltMatrix_apply_of_le _ _ _ _ (le_of_lt hji),
      hentry hji]

/-- Left multiplication by `Matrix.diagonal x` (for entrywise nonzero `x`) preserves
`lColtSet N`. -/
theorem diagonal_mul_mem_lColtSet {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, x i ≠ 0)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ lColtSet N) : Matrix.diagonal x * M ∈ lColtSet N := by
  obtain ⟨r, hr, hMeq⟩ := mem_lColtSet_iff_exists_lColtMatrix.mp hM
  rw [hMeq, diagonal_mul_lColtMatrix hx]
  exact lColtMatrix_mem_lColtSet _ fun i ↦ mul_ne_zero (div_ne_zero (hx _) (hx _)) (hr i)

/-- Right multiplication by `Matrix.diagonal x` preserves `lColtSet N`. -/
theorem mul_diagonal_mem_lColtSet {N : ℕ} (x : Fin N → ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ lColtSet N) : M * Matrix.diagonal x ∈ lColtSet N := by
  obtain ⟨r, hr, hMeq⟩ := mem_lColtSet_iff_exists_lColtMatrix.mp hM
  rw [hMeq, lColtMatrix_mul_diagonal]; exact lColtMatrix_mem_lColtSet _ hr

/-- Left multiplication by `Matrix.diagonal x` (for entrywise nonzero `x`) preserves
`uColtSet N`. -/
theorem diagonal_mul_mem_uColtSet {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, x i ≠ 0)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ uColtSet N) : Matrix.diagonal x * M ∈ uColtSet N := by
  obtain ⟨r', hr', hMeq⟩ := mem_uColtSet_iff_exists_uColtMatrix.mp hM
  rw [hMeq, diagonal_mul_uColtMatrix hx]
  exact uColtMatrix_mem_uColtSet _ fun i ↦ mul_ne_zero (div_ne_zero (hx _) (hx _)) (hr' i)

/-- Right multiplication by `Matrix.diagonal x` preserves `uColtSet N`. -/
theorem mul_diagonal_mem_uColtSet {N : ℕ} (x : Fin N → ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ uColtSet N) : M * Matrix.diagonal x ∈ uColtSet N := by
  obtain ⟨r', hr', hMeq⟩ := mem_uColtSet_iff_exists_uColtMatrix.mp hM
  rw [hMeq, uColtMatrix_mul_diagonal]; exact uColtMatrix_mem_uColtSet _ hr'

/-- Left multiplication by `Matrix.diagonal x` (for entrywise nonzero `x`) preserves `coltSet N`. -/
theorem diagonal_mul_mem_coltSet {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, x i ≠ 0)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ coltSet N) : Matrix.diagonal x * M ∈ coltSet N := by
  obtain ⟨A, hA, B, hB, rfl⟩ := mem_coltSet_iff.mp hM
  exact mem_coltSet_iff.mpr ⟨Matrix.diagonal x * A, diagonal_mul_mem_lColtSet hx hA,
    Matrix.diagonal x * B, diagonal_mul_mem_uColtSet hx hB, Matrix.mul_add _ _ _⟩

/-- Right multiplication by `Matrix.diagonal x` preserves `coltSet N`. -/
theorem mul_diagonal_mem_coltSet {N : ℕ} (x : Fin N → ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ coltSet N) : M * Matrix.diagonal x ∈ coltSet N := by
  obtain ⟨A, hA, B, hB, rfl⟩ := mem_coltSet_iff.mp hM
  exact mem_coltSet_iff.mpr ⟨A * Matrix.diagonal x, mul_diagonal_mem_lColtSet x hA,
    B * Matrix.diagonal x, mul_diagonal_mem_uColtSet x hB, Matrix.add_mul _ _ _⟩

private lemma diagonal_mul_mem_lColtUnitSet {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, x i ≠ 0)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ lColtUnitSet N) :
    Matrix.diagonal x * M ∈ lColtUnitSet N := by
  obtain ⟨hML, hdiag⟩ := mem_lColtUnitSet_iff.mp hM
  exact ⟨diagonal_mul_mem_lColtSet hx hML, fun i ↦ by
    rw [Matrix.diagonal_mul]; exact mul_ne_zero (hx i) (hdiag i)⟩

private lemma mul_diagonal_mem_lColtUnitSet {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, x i ≠ 0)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ lColtUnitSet N) :
    M * Matrix.diagonal x ∈ lColtUnitSet N := by
  obtain ⟨hML, hdiag⟩ := mem_lColtUnitSet_iff.mp hM
  exact ⟨mul_diagonal_mem_lColtSet x hML, fun i ↦ by
    rw [Matrix.mul_diagonal]; exact mul_ne_zero (hdiag i) (hx i)⟩

private lemma diagonal_mul_mem_uColtUnitSet {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, x i ≠ 0)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ uColtUnitSet N) :
    Matrix.diagonal x * M ∈ uColtUnitSet N := by
  obtain ⟨hMU, hsup⟩ := mem_uColtUnitSet_iff.mp hM
  exact ⟨diagonal_mul_mem_uColtSet hx hMU, fun i ↦ by
    rw [Matrix.diagonal_mul]; exact mul_ne_zero (hx _) (hsup i)⟩

private lemma mul_diagonal_mem_uColtUnitSet {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, x i ≠ 0)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ uColtUnitSet N) :
    M * Matrix.diagonal x ∈ uColtUnitSet N := by
  obtain ⟨hMU, hsup⟩ := mem_uColtUnitSet_iff.mp hM
  exact ⟨mul_diagonal_mem_uColtSet x hMU, fun i ↦ by
    rw [Matrix.mul_diagonal]; exact mul_ne_zero (hsup i) (hx _)⟩

private lemma diagonal_mul_mem_coltUnitSet {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, x i ≠ 0)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ coltUnitSet N) :
    Matrix.diagonal x * M ∈ coltUnitSet N := by
  obtain ⟨hMC, hall⟩ := mem_coltUnitSet_iff.mp hM
  exact ⟨diagonal_mul_mem_coltSet hx hMC, fun i j ↦ by
    rw [Matrix.diagonal_mul]; exact mul_ne_zero (hx i) (hall i j)⟩

private lemma mul_diagonal_mem_coltUnitSet {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, x i ≠ 0)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ coltUnitSet N) :
    M * Matrix.diagonal x ∈ coltUnitSet N := by
  obtain ⟨hMC, hall⟩ := mem_coltUnitSet_iff.mp hM
  exact ⟨mul_diagonal_mem_coltSet x hMC, fun i j ↦ by
    rw [Matrix.mul_diagonal]; exact mul_ne_zero (hall i j) (hx j)⟩

private noncomputable def leftScalePermOfMem {N : ℕ} {S : Set (Matrix (Fin N) (Fin N) ℝ)}
    (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0)
    (hmem : ∀ {y : Fin N → ℝ}, (∀ i, y i ≠ 0) → ∀ {M}, M ∈ S → Matrix.diagonal y * M ∈ S) :
    Equiv.Perm S where
  toFun M := ⟨Matrix.diagonal x * M.1, hmem hx M.2⟩
  invFun M := ⟨Matrix.diagonal x⁻¹ * M.1, hmem (fun i ↦ inv_ne_zero (hx i)) M.2⟩
  left_inv M := Subtype.ext <| by
    dsimp; rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ x⁻¹ i * x i) = 1 := funext fun i ↦ inv_mul_cancel₀ (hx i)
    rw [h1, Matrix.diagonal_one', Matrix.one_mul]
  right_inv M := Subtype.ext <| by
    dsimp; rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ x i * x⁻¹ i) = 1 := funext fun i ↦ mul_inv_cancel₀ (hx i)
    rw [h1, Matrix.diagonal_one', Matrix.one_mul]

private noncomputable def rightScalePermOfMem {N : ℕ} {S : Set (Matrix (Fin N) (Fin N) ℝ)}
    (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0)
    (hmem : ∀ {y : Fin N → ℝ}, (∀ i, y i ≠ 0) → ∀ {M}, M ∈ S → M * Matrix.diagonal y ∈ S) :
    Equiv.Perm S where
  toFun M := ⟨M.1 * Matrix.diagonal x, hmem hx M.2⟩
  invFun M := ⟨M.1 * Matrix.diagonal x⁻¹, hmem (fun i ↦ inv_ne_zero (hx i)) M.2⟩
  left_inv M := Subtype.ext <| by
    dsimp; rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ x i * x⁻¹ i) = 1 := funext fun i ↦ mul_inv_cancel₀ (hx i)
    rw [h1, Matrix.diagonal_one', Matrix.mul_one]
  right_inv M := Subtype.ext <| by
    dsimp; rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ x⁻¹ i * x i) = 1 := funext fun i ↦ inv_mul_cancel₀ (hx i)
    rw [h1, Matrix.diagonal_one', Matrix.mul_one]

/-- Left diagonal-scaling bijection $M \mapsto \mathrm{diag}(x)\, M$ on `lColtSet N`. -/
noncomputable def lColtLeftScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    Equiv.Perm (lColtSet N) :=
  leftScalePermOfMem x hx fun hy _ hM ↦ diagonal_mul_mem_lColtSet hy hM

/-- Right diagonal-scaling bijection $M \mapsto M\, \mathrm{diag}(x)$ on `lColtSet N`. -/
noncomputable def lColtRightScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    Equiv.Perm (lColtSet N) :=
  rightScalePermOfMem x hx fun _ _ hM ↦ mul_diagonal_mem_lColtSet _ hM

/-- Left diagonal-scaling bijection $M \mapsto \mathrm{diag}(x)\, M$ on `uColtSet N`. -/
noncomputable def uColtLeftScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    Equiv.Perm (uColtSet N) :=
  leftScalePermOfMem x hx fun hy _ hM ↦ diagonal_mul_mem_uColtSet hy hM

/-- Right diagonal-scaling bijection $M \mapsto M\, \mathrm{diag}(x)$ on `uColtSet N`. -/
noncomputable def uColtRightScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    Equiv.Perm (uColtSet N) :=
  rightScalePermOfMem x hx fun _ _ hM ↦ mul_diagonal_mem_uColtSet _ hM

/-- Left diagonal-scaling bijection $M \mapsto \mathrm{diag}(x)\, M$ on `coltSet N`. -/
noncomputable def coltLeftScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    Equiv.Perm (coltSet N) :=
  leftScalePermOfMem x hx fun hy _ hM ↦ diagonal_mul_mem_coltSet hy hM

/-- Right diagonal-scaling bijection $M \mapsto M\, \mathrm{diag}(x)$ on `coltSet N`. -/
noncomputable def coltRightScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    Equiv.Perm (coltSet N) :=
  rightScalePermOfMem x hx fun _ _ hM ↦ mul_diagonal_mem_coltSet _ hM

/-- Left diagonal-scaling bijection $M \mapsto \mathrm{diag}(x)\, M$ on `lColtUnitSet N`. -/
noncomputable def lColtUnitLeftScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    Equiv.Perm (lColtUnitSet N) :=
  leftScalePermOfMem x hx fun hy _ hM ↦ diagonal_mul_mem_lColtUnitSet hy hM

/-- Right diagonal-scaling bijection $M \mapsto M\, \mathrm{diag}(x)$ on `lColtUnitSet N`. -/
noncomputable def lColtUnitRightScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    Equiv.Perm (lColtUnitSet N) :=
  rightScalePermOfMem x hx fun hy _ hM ↦ mul_diagonal_mem_lColtUnitSet hy hM

/-- Left diagonal-scaling bijection $M \mapsto \mathrm{diag}(x)\, M$ on `uColtUnitSet N`. -/
noncomputable def uColtUnitLeftScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    Equiv.Perm (uColtUnitSet N) :=
  leftScalePermOfMem x hx fun hy _ hM ↦ diagonal_mul_mem_uColtUnitSet hy hM

/-- Right diagonal-scaling bijection $M \mapsto M\, \mathrm{diag}(x)$ on `uColtUnitSet N`. -/
noncomputable def uColtUnitRightScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    Equiv.Perm (uColtUnitSet N) :=
  rightScalePermOfMem x hx fun hy _ hM ↦ mul_diagonal_mem_uColtUnitSet hy hM

/-- Left diagonal-scaling bijection $M \mapsto \mathrm{diag}(x)\, M$ on `coltUnitSet N`. -/
noncomputable def coltUnitLeftScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    Equiv.Perm (coltUnitSet N) :=
  leftScalePermOfMem x hx fun hy _ hM ↦ diagonal_mul_mem_coltUnitSet hy hM

/-- Right diagonal-scaling bijection $M \mapsto M\, \mathrm{diag}(x)$ on `coltUnitSet N`. -/
noncomputable def coltUnitRightScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) :
    Equiv.Perm (coltUnitSet N) :=
  rightScalePermOfMem x hx fun hy _ hM ↦ mul_diagonal_mem_coltUnitSet hy hM

@[simp, grind =]
theorem coe_lColtLeftScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) (M : lColtSet N) :
    (lColtLeftScalePerm x hx M : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal x * M.1 := by rfl

@[simp, grind =]
theorem coe_lColtRightScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) (M : lColtSet N) :
    (lColtRightScalePerm x hx M : Matrix (Fin N) (Fin N) ℝ) = M.1 * Matrix.diagonal x := by rfl

@[simp, grind =]
theorem coe_uColtLeftScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) (M : uColtSet N) :
    (uColtLeftScalePerm x hx M : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal x * M.1 := by rfl

@[simp, grind =]
theorem coe_uColtRightScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) (M : uColtSet N) :
    (uColtRightScalePerm x hx M : Matrix (Fin N) (Fin N) ℝ) = M.1 * Matrix.diagonal x := by rfl

@[simp, grind =]
theorem coe_coltLeftScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) (M : coltSet N) :
    (coltLeftScalePerm x hx M : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal x * M.1 := by rfl

@[simp, grind =]
theorem coe_coltRightScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0) (M : coltSet N) :
    (coltRightScalePerm x hx M : Matrix (Fin N) (Fin N) ℝ) = M.1 * Matrix.diagonal x := by rfl

@[simp, grind =]
theorem coe_lColtUnitLeftScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0)
    (M : lColtUnitSet N) :
    (lColtUnitLeftScalePerm x hx M : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal x * M.1 := by rfl

@[simp, grind =]
theorem coe_lColtUnitRightScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0)
    (M : lColtUnitSet N) :
    (lColtUnitRightScalePerm x hx M : Matrix (Fin N) (Fin N) ℝ) = M.1 * Matrix.diagonal x := by rfl

@[simp, grind =]
theorem coe_uColtUnitLeftScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0)
    (M : uColtUnitSet N) :
    (uColtUnitLeftScalePerm x hx M : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal x * M.1 := by rfl

@[simp, grind =]
theorem coe_uColtUnitRightScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0)
    (M : uColtUnitSet N) :
    (uColtUnitRightScalePerm x hx M : Matrix (Fin N) (Fin N) ℝ) = M.1 * Matrix.diagonal x := by rfl

@[simp, grind =]
theorem coe_coltUnitLeftScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0)
    (M : coltUnitSet N) :
    (coltUnitLeftScalePerm x hx M : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal x * M.1 := by rfl

@[simp, grind =]
theorem coe_coltUnitRightScalePerm {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i ≠ 0)
    (M : coltUnitSet N) :
    (coltUnitRightScalePerm x hx M : Matrix (Fin N) (Fin N) ℝ) = M.1 * Matrix.diagonal x := by rfl

end Papers.arxiv_2206_09049
