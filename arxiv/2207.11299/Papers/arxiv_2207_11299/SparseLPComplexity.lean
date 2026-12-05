module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Dai, Lek-Heng Lim, "Rank-constrained
   Hyperbolic Programming", arXiv:2207.11299, https://arxiv.org/abs/2207.11299. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparsity-Constrained Linear Programming and Combinatorial Subproblem Reduction

This module formalizes the foundational sparsity definitions and the combinatorial subproblem
reduction of Theorem 3.1 (`thm:lp:complexity`) from Section 3 of Zhen Dai and Lek-Heng Lim,
*"Rank-constrained Hyperbolic Programming"* (`arXiv:2207.11299`), under standard Lean axioms:

1. **Vector cardinality and diagonal-matrix rank bridge**: `vecCard`, `rank_diagonal_eq_vecCard`.
2. **Standard-form LP attainment via strong duality**: `IsStdLPFeasible`, `IsStdLPOptimal`, and
   `exists_isStdLPOptimal_of_bddBelow` proved from
   `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`.
3. **Sparsity-constrained linear programming**: `IsSparseLPFeasible`, `IsSparseLPOptimal`,
   subproblem enumeration over coordinate subsets of size `n - min κ n` (`sparseLPSubDropSets`,
   `card_sparseLPSubDropSets`), zero-extension lifting `liftSubLP`, and exact feasibility and
   optimality equivalences with standard-form LP subproblems.

## Main declarations

- `Papers.arxiv_2207_11299.vecCard`, `Papers.arxiv_2207_11299.rank_diagonal_eq_vecCard`.
- `Papers.arxiv_2207_11299.IsStdLPFeasible`, `Papers.arxiv_2207_11299.IsStdLPOptimal`,
  `Papers.arxiv_2207_11299.exists_isStdLPOptimal_of_bddBelow`.
- `Papers.arxiv_2207_11299.IsSparseLPFeasible`, `Papers.arxiv_2207_11299.IsSparseLPOptimal`,
  `Papers.arxiv_2207_11299.sparseLPSubDropSets`,
  `Papers.arxiv_2207_11299.card_compl_of_mem_sparseLPSubDropSets`,
  `Papers.arxiv_2207_11299.card_sparseLPSubDropSets`,
  `Papers.arxiv_2207_11299.subLPMatrix`, `Papers.arxiv_2207_11299.subLPCost`,
  `Papers.arxiv_2207_11299.liftSubLP`,
  `Papers.arxiv_2207_11299.sparseLP_feasible_iff_exists_subproblem`,
  `Papers.arxiv_2207_11299.isSparseLPOptimal_liftSubLP_of_min`,
  `Papers.arxiv_2207_11299.sparseLP_optimal_iff_exists_subproblem`.

## Source correspondence

- `main.tex`, Section 3, Eq. `(def:sclp)` and line 613:
  `vecCard`, `rank_diagonal_eq_vecCard`, `IsSparseLPFeasible`, `IsSparseLPOptimal`.
- `main.tex`, Section 3, Theorem 3.1 (`thm:lp:complexity`):
  `sparseLPSubDropSets`, `card_compl_of_mem_sparseLPSubDropSets`, `card_sparseLPSubDropSets`,
  `subLPMatrix`, `subLPCost`, `liftSubLP`, `sparseLP_feasible_iff_exists_subproblem`,
  `isSparseLPOptimal_liftSubLP_of_min`, `sparseLP_optimal_iff_exists_subproblem`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_11299

/-! ### 1. Vector Cardinality and Diagonal-Matrix Rank Bridge -/

/-- Number of nonzero coordinates (`card(x)`) of a vector `x : Fin n → ℝ`. -/
noncomputable def vecCard {n : ℕ} (x : Fin n → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i ↦ x i ≠ 0).card

lemma vecCard_def {n : ℕ} (x : Fin n → ℝ) :
    vecCard x = (by classical exact (Finset.univ.filter fun i ↦ x i ≠ 0).card) := rfl

@[simp]
theorem vecCard_zero {n : ℕ} : vecCard (0 : Fin n → ℝ) = 0 := by
  classical simp [vecCard_def]

theorem vecCard_le {n : ℕ} (x : Fin n → ℝ) : vecCard x ≤ n := by
  classical
  simpa [vecCard_def] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i ≠ 0)

@[simp]
theorem vecCard_neg {n : ℕ} (x : Fin n → ℝ) : vecCard (-x) = vecCard x := by
  classical simp [vecCard_def]

@[simp]
theorem vecCard_abs {n : ℕ} (x : Fin n → ℝ) : vecCard (fun i ↦ |x i|) = vecCard x := by
  classical simp [vecCard_def]

/-- Bridging LP vector cardinality to SDP matrix rank: the rank of `Matrix.diagonal x` equals
`vecCard x`. -/
theorem rank_diagonal_eq_vecCard {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.diagonal x).rank = vecCard x := by
  classical
  rw [Matrix.rank_diagonal, vecCard_def, Fintype.card_subtype]

/-! ### 2. Standard-Form Linear Programming Feasibility, Optimality, and Attainment -/

/-- Feasibility for a standard-form linear program: `A *ᵥ x = b` and `0 ≤ x`. -/
def IsStdLPFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : Prop :=
  A *ᵥ x = b ∧ ∀ i, 0 ≤ x i

lemma isStdLPFeasible_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : IsStdLPFeasible A b x = (A *ᵥ x = b ∧ ∀ i, 0 ≤ x i) := rfl

@[simp, grind =]
lemma isStdLPFeasible_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} : IsStdLPFeasible A b x ↔ A *ᵥ x = b ∧ ∀ i, 0 ≤ x i := Iff.rfl

/-- Optimality for a standard-form linear program: `x` is feasible and minimizes `c ⬝ᵥ x`. -/
def IsStdLPOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (x : Fin n → ℝ) : Prop :=
  IsStdLPFeasible A b x ∧ ∀ y, IsStdLPFeasible A b y → c ⬝ᵥ x ≤ c ⬝ᵥ y

lemma isStdLPOptimal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (x : Fin n → ℝ) :
    IsStdLPOptimal A b c x =
      (IsStdLPFeasible A b x ∧ ∀ y, IsStdLPFeasible A b y → c ⬝ᵥ x ≤ c ⬝ᵥ y) := rfl

@[simp, grind =]
lemma isStdLPOptimal_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c : Fin n → ℝ} {x : Fin n → ℝ} :
    IsStdLPOptimal A b c x ↔
      IsStdLPFeasible A b x ∧ ∀ y, IsStdLPFeasible A b y → c ⬝ᵥ x ≤ c ⬝ᵥ y := Iff.rfl

/-- **Standard-form LP attainment**: every feasible standard-form linear program over `ℝ` whose
objective is bounded below attains a primal optimal solution (via `CslibFrontier`'s
`Matrix.exists_isGreatest_of_bddAbove`). -/
theorem exists_isStdLPOptimal_of_bddBelow {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ}
    (hfeas : ∃ x : Fin n → ℝ, IsStdLPFeasible A b x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | IsStdLPFeasible A b x})) :
    ∃ x : Fin n → ℝ, IsStdLPOptimal A b c x := by
  let M : Matrix (Fin m ⊕ Fin m ⊕ Fin n) (Fin n) ℝ :=
    Matrix.fromRows A (Matrix.fromRows (-A) (-1))
  let rhs : Fin m ⊕ Fin m ⊕ Fin n → ℝ := Sum.elim b (Sum.elim (-b) 0)
  have hM : ∀ x : Fin n → ℝ, M *ᵥ x ≤ rhs ↔ IsStdLPFeasible A b x := fun x ↦ by
    simp only [M, rhs, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.le_def,
      isStdLPFeasible_iff]
    constructor
    · intro h
      refine ⟨funext fun r ↦ le_antisymm ?_ ?_, fun j ↦ ?_⟩
      · simpa using h (.inl r)
      · have := h (.inr (.inl r)); simpa using this
      · have := h (.inr (.inr j)); simpa using this
    · rintro ⟨heq, hnn⟩ (r | r | j)
      · simpa using (congrFun heq r).le
      · simpa using (congrFun heq r).symm.le
      · simpa using hnn j
  have hP : ∃ x, M *ᵥ x ≤ rhs := hfeas.imp fun x hx ↦ (hM x).mpr hx
  have hBddAbove : BddAbove (((-c) ⬝ᵥ ·) '' {x | M *ᵥ x ≤ rhs}) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨-B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hle : B ≤ c ⬝ᵥ x := hB ⟨x, (hM x).mp hx, rfl⟩
    simpa [neg_dotProduct] using neg_le_neg hle
  obtain ⟨x, hx, hgreatest⟩ := Matrix.exists_isGreatest_of_bddAbove M rhs (-c) hP hBddAbove
  refine ⟨x, (hM x).mp hx, fun y hy ↦ ?_⟩
  have hle : (-c) ⬝ᵥ y ≤ (-c) ⬝ᵥ x := hgreatest.2 ⟨y, (hM y).mpr hy, rfl⟩
  simpa [neg_dotProduct] using neg_le_neg hle

/-! ### 3. Sparsity-Constrained LP and Combinatorial Subproblem Reduction -/

/-- Feasibility for a sparsity-constrained standard-form LP: `A *ᵥ x = b`, `x ≥ 0`, and
`vecCard x ≤ κ`. -/
def IsSparseLPFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (κ : ℕ)
    (x : Fin n → ℝ) : Prop :=
  A *ᵥ x = b ∧ (∀ i, 0 ≤ x i) ∧ vecCard x ≤ κ

lemma isSparseLPFeasible_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (κ : ℕ)
    (x : Fin n → ℝ) :
    IsSparseLPFeasible A b κ x = (A *ᵥ x = b ∧ (∀ i, 0 ≤ x i) ∧ vecCard x ≤ κ) := rfl

@[simp, grind =]
lemma isSparseLPFeasible_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {κ : ℕ}
    {x : Fin n → ℝ} :
    IsSparseLPFeasible A b κ x ↔ A *ᵥ x = b ∧ (∀ i, 0 ≤ x i) ∧ vecCard x ≤ κ := Iff.rfl

/-- Optimality for a sparsity-constrained standard-form LP: `x` is feasible and minimizes
`c ⬝ᵥ x` among all feasible vectors of cardinality at most `κ`. -/
def IsSparseLPOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (κ : ℕ) (x : Fin n → ℝ) : Prop :=
  IsSparseLPFeasible A b κ x ∧ ∀ y, IsSparseLPFeasible A b κ y → c ⬝ᵥ x ≤ c ⬝ᵥ y

lemma isSparseLPOptimal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (κ : ℕ) (x : Fin n → ℝ) :
    IsSparseLPOptimal A b c κ x =
      (IsSparseLPFeasible A b κ x ∧ ∀ y, IsSparseLPFeasible A b κ y → c ⬝ᵥ x ≤ c ⬝ᵥ y) := rfl

@[simp, grind =]
lemma isSparseLPOptimal_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c : Fin n → ℝ} {κ : ℕ} {x : Fin n → ℝ} :
    IsSparseLPOptimal A b c κ x ↔
      IsSparseLPFeasible A b κ x ∧ ∀ y, IsSparseLPFeasible A b κ y → c ⬝ᵥ x ≤ c ⬝ᵥ y := Iff.rfl

/-- Family of dropped-coordinate sets `S ⊆ Fin n` of size `n - min κ n` used to reduce a
sparsity-constrained LP to standard LPs of dimension `min κ n`. -/
def sparseLPSubDropSets (n κ : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard (n - min κ n)

lemma sparseLPSubDropSets_def (n κ : ℕ) :
    sparseLPSubDropSets n κ = (Finset.univ : Finset (Fin n)).powersetCard (n - min κ n) := rfl

@[simp, grind =]
lemma mem_sparseLPSubDropSets_iff {n κ : ℕ} {S : Finset (Fin n)} :
    S ∈ sparseLPSubDropSets n κ ↔ S.card = n - min κ n := by
  simp [sparseLPSubDropSets_def]

/-- Retained coordinate cardinality `Sᶜ.card = min κ n` for `S ∈ sparseLPSubDropSets n κ`. -/
theorem card_compl_of_mem_sparseLPSubDropSets {n κ : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ sparseLPSubDropSets n κ) : Sᶜ.card = min κ n := by
  have hcard : S.card = n - min κ n := mem_sparseLPSubDropSets_iff.mp hS
  have hle : min κ n ≤ n := Nat.min_le_right κ n
  rw [Finset.card_compl, Fintype.card_fin, hcard]
  omega

private lemma choose_le_pow_of_pos (n k : ℕ) (hn : 1 ≤ n) : Nat.choose n k ≤ n ^ k := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => simp
    | succ j =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · cases j with
        | zero => simp
        | succ _ => rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      · rw [Nat.choose_succ_succ]
        have h1 := ih j hm_pos
        have h2 := ih (j + 1) hm_pos
        have hp1 : m ^ j ≤ (m + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ m) j
        have hp2 : m ^ (j + 1) ≤ m * (m + 1) ^ j := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left m hp1
        calc Nat.choose m j + Nat.choose m (j + 1)
            ≤ m ^ j + m ^ (j + 1) := Nat.add_le_add h1 h2
          _ ≤ (m + 1) ^ j + m * (m + 1) ^ j := Nat.add_le_add hp1 hp2
          _ = (m + 1) ^ (j + 1) := by rw [pow_succ']; ring

/-- Exact count and polynomial upper bound `(sparseLPSubDropSets n κ).card ≤ max (n ^ κ) 1` for
the LP subproblem family. -/
theorem card_sparseLPSubDropSets (n κ : ℕ) :
    (sparseLPSubDropSets n κ).card = Nat.choose n (min κ n) ∧
      (κ ≤ n → (sparseLPSubDropSets n κ).card = Nat.choose n κ) ∧
      (sparseLPSubDropSets n κ).card ≤ max (n ^ κ) 1 := by
  have hle : min κ n ≤ n := Nat.min_le_right κ n
  have hcard : (sparseLPSubDropSets n κ).card = Nat.choose n (min κ n) := by
    rw [sparseLPSubDropSets_def, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      ← Nat.choose_symm hle]
  refine ⟨hcard, fun hkn ↦ by rw [hcard, Nat.min_eq_left hkn], ?_⟩
  rw [hcard]
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
  · simp
  · calc Nat.choose n (min κ n)
        ≤ n ^ (min κ n) := choose_le_pow_of_pos n (min κ n) hn_pos
      _ ≤ n ^ κ := Nat.pow_le_pow_right hn_pos (Nat.min_le_left κ n)
      _ ≤ max (n ^ κ) 1 := le_max_left _ _

/-- Column-dropped submatrix `A_S ∈ ℝ^{m × min κ n}` obtained via the order-preserving embedding
of `[n] \ S`. -/
def subLPMatrix {m n κ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {S : Finset (Fin n)}
    (hS : S ∈ sparseLPSubDropSets n κ) : Matrix (Fin m) (Fin (min κ n)) ℝ :=
  Matrix.of fun r j ↦ A r (Sᶜ.orderEmbOfFin (card_compl_of_mem_sparseLPSubDropSets hS) j)

/-- Entry-dropped cost subvector `c_S ∈ ℝ^{min κ n}` obtained via `Sᶜ.orderEmbOfFin`. -/
def subLPCost {n κ : ℕ} (c : Fin n → ℝ) {S : Finset (Fin n)}
    (hS : S ∈ sparseLPSubDropSets n κ) : Fin (min κ n) → ℝ :=
  fun j ↦ c (Sᶜ.orderEmbOfFin (card_compl_of_mem_sparseLPSubDropSets hS) j)

/-- Zero-extension lift `\tilde{x}_S ∈ ℝ^n` setting coordinates in `S` to `0` and placing `x'` on
`[n] \ S` in increasing coordinate order. -/
noncomputable def liftSubLP {n κ : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ sparseLPSubDropSets n κ) (x' : Fin (min κ n) → ℝ) : Fin n → ℝ := fun i ↦
  let emb := Sᶜ.orderEmbOfFin (card_compl_of_mem_sparseLPSubDropSets hS)
  if h : ∃ j : Fin (min κ n), emb j = i then x' (Classical.choose h) else 0

lemma liftSubLP_def {n κ : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ sparseLPSubDropSets n κ) (x' : Fin (min κ n) → ℝ) (i : Fin n) :
    liftSubLP hS x' i =
      let emb := Sᶜ.orderEmbOfFin (card_compl_of_mem_sparseLPSubDropSets hS)
      if h : ∃ j : Fin (min κ n), emb j = i then x' (Classical.choose h) else 0 := rfl

@[simp]
lemma liftSubLP_of_mem {n κ : ℕ} {S : Finset (Fin n)} (hS : S ∈ sparseLPSubDropSets n κ)
    (x' : Fin (min κ n) → ℝ) {i : Fin n} (hi : i ∈ S) :
    liftSubLP hS x' i = 0 := by
  let emb := Sᶜ.orderEmbOfFin (card_compl_of_mem_sparseLPSubDropSets hS)
  have hnex : ¬ ∃ j : Fin (min κ n), emb j = i := by
    rintro ⟨j, rfl⟩
    exact (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ
      (card_compl_of_mem_sparseLPSubDropSets hS) j)) hi
  rw [liftSubLP_def]
  change (if h : ∃ j : Fin (min κ n), emb j = i then x' (Classical.choose h) else 0) = 0
  exact dite_eq_right_of_eq_false (eq_false hnex)

@[simp]
lemma liftSubLP_orderEmbOfFin {n κ : ℕ} {S : Finset (Fin n)} (hS : S ∈ sparseLPSubDropSets n κ)
    (x' : Fin (min κ n) → ℝ) (j : Fin (min κ n)) :
    liftSubLP hS x' (Sᶜ.orderEmbOfFin (card_compl_of_mem_sparseLPSubDropSets hS) j) = x' j := by
  let emb := Sᶜ.orderEmbOfFin (card_compl_of_mem_sparseLPSubDropSets hS)
  have hex : ∃ k : Fin (min κ n), emb k = emb j := ⟨j, rfl⟩
  rw [liftSubLP_def]
  change (if h : ∃ k : Fin (min κ n), emb k = emb j then x' (Classical.choose h) else 0) = x' j
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg x' (emb.injective (Classical.choose_spec hex))

private lemma orderEmbOfFin_symm_eq {n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k)
    {i : Fin n} (hi : i ∈ T) :
    T.orderEmbOfFin hT ((T.orderIsoOfFin hT).symm ⟨i, hi⟩) = i := by
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

private lemma mulVec_liftSubLP {m n κ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {S : Finset (Fin n)} (hS : S ∈ sparseLPSubDropSets n κ) (x' : Fin (min κ n) → ℝ) :
    A *ᵥ liftSubLP hS x' = subLPMatrix A hS *ᵥ x' := by
  ext r
  simp only [Matrix.mulVec, dotProduct, subLPMatrix, Matrix.of_apply]
  rw [← Finset.sum_subset (s₁ := Sᶜ) (Finset.subset_univ Sᶜ)]
  · conv_lhs =>
      rw [← Finset.map_orderEmbOfFin_univ Sᶜ (card_compl_of_mem_sparseLPSubDropSets hS)]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [liftSubLP_orderEmbOfFin]
  · intro i _ hi
    rw [Finset.mem_compl, not_not] at hi
    rw [liftSubLP_of_mem hS x' hi, mul_zero]

private lemma dotProduct_liftSubLP {n κ : ℕ} (c : Fin n → ℝ)
    {S : Finset (Fin n)} (hS : S ∈ sparseLPSubDropSets n κ) (x' : Fin (min κ n) → ℝ) :
    c ⬝ᵥ liftSubLP hS x' = subLPCost c hS ⬝ᵥ x' := by
  have h := congrFun (mulVec_liftSubLP (Matrix.of fun (_ : Fin 1) j ↦ c j) hS x') 0
  simpa [Matrix.mulVec, dotProduct, subLPMatrix, subLPCost] using h

private lemma isSparseLPFeasible_liftSubLP {m n κ : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {S : Finset (Fin n)} (hS : S ∈ sparseLPSubDropSets n κ)
    {x' : Fin (min κ n) → ℝ} (hx' : IsStdLPFeasible (subLPMatrix A hS) b x') :
    IsSparseLPFeasible A b κ (liftSubLP hS x') := by
  classical
  refine ⟨by rw [mulVec_liftSubLP, hx'.1], fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ S
    · rw [liftSubLP_of_mem hS x' hi]
    · have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
      let j := (Sᶜ.orderIsoOfFin (card_compl_of_mem_sparseLPSubDropSets hS)).symm ⟨i, hi'⟩
      rw [← orderEmbOfFin_symm_eq Sᶜ (card_compl_of_mem_sparseLPSubDropSets hS) hi',
        liftSubLP_orderEmbOfFin]
      exact hx'.2 j
  · have hsub : (Finset.univ.filter fun i ↦ liftSubLP hS x' i ≠ 0) ⊆ Sᶜ := by
      intro i hi
      rw [Finset.mem_compl]
      intro hiS
      exact (Finset.mem_filter.mp hi).2 (liftSubLP_of_mem hS x' hiS)
    calc vecCard (liftSubLP hS x')
        ≤ Sᶜ.card := by simpa [vecCard_def] using Finset.card_le_card hsub
      _ = min κ n := card_compl_of_mem_sparseLPSubDropSets hS
      _ ≤ κ := Nat.min_le_left κ n

private lemma exists_subLP_of_isSparseLPFeasible {m n κ : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} (hx : IsSparseLPFeasible A b κ x) :
    ∃ (S : Finset (Fin n)) (hS : S ∈ sparseLPSubDropSets n κ) (x' : Fin (min κ n) → ℝ),
      IsStdLPFeasible (subLPMatrix A hS) b x' ∧ liftSubLP hS x' = x := by
  classical
  let supp := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
  have hsupp_le : supp.card ≤ min κ n := le_min hx.2.2 (by
    simpa [supp] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i ≠ 0))
  have hcompl_ge : n - min κ n ≤ suppᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcompl_ge
  have hS_mem : S ∈ sparseLPSubDropSets n κ := mem_sparseLPSubDropSets_iff.mpr hS_card
  let emb := Sᶜ.orderEmbOfFin (card_compl_of_mem_sparseLPSubDropSets hS_mem)
  let x' : Fin (min κ n) → ℝ := fun j ↦ x (emb j)
  have hlift : liftSubLP hS_mem x' = x := by
    ext i
    by_cases hi : i ∈ S
    · rw [liftSubLP_of_mem hS_mem x' hi]
      have his : i ∉ supp := Finset.mem_compl.mp (hS_sub hi)
      have hxi : x i = 0 := by simpa [supp] using his
      exact hxi.symm
    · have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
      rw [← orderEmbOfFin_symm_eq Sᶜ (card_compl_of_mem_sparseLPSubDropSets hS_mem) hi',
        liftSubLP_orderEmbOfFin]
  refine ⟨S, hS_mem, x', ⟨?_, fun j ↦ hx.2.1 (emb j)⟩, hlift⟩
  rw [← mulVec_liftSubLP A hS_mem x', hlift, hx.1]

/-- **Feasibility equivalence for sparsity-constrained LP**: `IsSparseLPFeasible A b κ` is
satisfiable if and only if at least one standard-form LP subproblem `S ∈ sparseLPSubDropSets n κ`
is primal feasible. -/
theorem sparseLP_feasible_iff_exists_subproblem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (κ : ℕ) :
    (∃ x, IsSparseLPFeasible A b κ x) ↔
      ∃ (S : Finset (Fin n)) (hS : S ∈ sparseLPSubDropSets n κ) (xS : Fin (min κ n) → ℝ),
        IsStdLPFeasible (subLPMatrix A hS) b xS :=
  ⟨fun ⟨_, hx⟩ ↦ let ⟨S, hS, xS, hxS, _⟩ := exists_subLP_of_isSparseLPFeasible hx
      ⟨S, hS, xS, hxS⟩,
   fun ⟨_, hS, xS, hxS⟩ ↦ ⟨liftSubLP hS xS, isSparseLPFeasible_liftSubLP hS hxS⟩⟩

/-- **Optimality of the minimum-objective subproblem lift**: if every feasible subproblem
`S ∈ sparseLPSubDropSets n κ` attains a standard-form LP optimal solution and `S*` minimizes the
optimal objective value `subLPCost c hS ⬝ᵥ x_S` among feasible subproblems, then `liftSubLP hS* x*`
is an optimal solution of the sparsity-constrained LP with equal objective value. -/
theorem isSparseLPOptimal_liftSubLP_of_min {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {κ : ℕ}
    {SStar : Finset (Fin n)} (hSStar : SStar ∈ sparseLPSubDropSets n κ)
    {xStar : Fin (min κ n) → ℝ}
    (hxStar : IsStdLPOptimal (subLPMatrix A hSStar) b (subLPCost c hSStar) xStar)
    (hmin : ∀ (S : Finset (Fin n)) (hS : S ∈ sparseLPSubDropSets n κ) (yS : Fin (min κ n) → ℝ),
      IsStdLPFeasible (subLPMatrix A hS) b yS →
      ∃ xS : Fin (min κ n) → ℝ,
        IsStdLPOptimal (subLPMatrix A hS) b (subLPCost c hS) xS ∧
          subLPCost c hSStar ⬝ᵥ xStar ≤ subLPCost c hS ⬝ᵥ xS) :
    IsSparseLPOptimal A b c κ (liftSubLP hSStar xStar) ∧
      c ⬝ᵥ liftSubLP hSStar xStar = subLPCost c hSStar ⬝ᵥ xStar := by
  refine ⟨⟨isSparseLPFeasible_liftSubLP hSStar hxStar.1, fun y hy ↦ ?_⟩,
    dotProduct_liftSubLP c hSStar xStar⟩
  obtain ⟨S, hS, yS, hyS, rfl⟩ := exists_subLP_of_isSparseLPFeasible hy
  obtain ⟨xS, hxS, hle⟩ := hmin S hS yS hyS
  rw [dotProduct_liftSubLP, dotProduct_liftSubLP]
  exact hle.trans (hxS.2 yS hyS)

/-- **Exact solvability equivalence for sparsity-constrained LP**: `IsSparseLPOptimal A b c κ`
admits a solution if and only if at least one standard-form LP subproblem in
`sparseLPSubDropSets n κ` admits a primal optimal solution and every feasible subproblem in
`sparseLPSubDropSets n κ` admits a primal optimal solution (equivalently, is bounded below). -/
theorem sparseLP_optimal_iff_exists_subproblem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (κ : ℕ) :
    (∃ x, IsSparseLPOptimal A b c κ x) ↔
      (∃ (S : Finset (Fin n)) (hS : S ∈ sparseLPSubDropSets n κ) (xS : Fin (min κ n) → ℝ),
        IsStdLPOptimal (subLPMatrix A hS) b (subLPCost c hS) xS) ∧
      ∀ (S : Finset (Fin n)) (hS : S ∈ sparseLPSubDropSets n κ),
        (∃ yS, IsStdLPFeasible (subLPMatrix A hS) b yS) →
        ∃ xS, IsStdLPOptimal (subLPMatrix A hS) b (subLPCost c hS) xS := by
  classical
  constructor
  · rintro ⟨x, hx_feas, hx_opt⟩
    obtain ⟨S₀, hS₀, x₀, hx₀_feas, hlift₀⟩ := exists_subLP_of_isSparseLPFeasible hx_feas
    have hx₀_opt : IsStdLPOptimal (subLPMatrix A hS₀) b (subLPCost c hS₀) x₀ :=
      ⟨hx₀_feas, fun y' hy' ↦ by
        rw [← dotProduct_liftSubLP c hS₀ x₀, ← dotProduct_liftSubLP c hS₀ y', hlift₀]
        exact hx_opt (liftSubLP hS₀ y') (isSparseLPFeasible_liftSubLP hS₀ hy')⟩
    refine ⟨⟨S₀, hS₀, x₀, hx₀_opt⟩, fun S hS hfeasS ↦ ?_⟩
    have hbddS : BddBelow ((subLPCost c hS ⬝ᵥ ·) ''
        {yS | IsStdLPFeasible (subLPMatrix A hS) b yS}) := by
      refine ⟨c ⬝ᵥ x, ?_⟩
      rintro _ ⟨yS, hyS, rfl⟩
      change c ⬝ᵥ x ≤ subLPCost c hS ⬝ᵥ yS
      rw [← dotProduct_liftSubLP c hS yS]
      exact hx_opt (liftSubLP hS yS) (isSparseLPFeasible_liftSubLP hS hyS)
    exact exists_isStdLPOptimal_of_bddBelow hfeasS hbddS
  · rintro ⟨⟨S₀, hS₀, x₀, hx₀⟩, hall⟩
    let solvable := (sparseLPSubDropSets n κ).attach.filter fun p ↦
      ∃ xS : Fin (min κ n) → ℝ,
        IsStdLPOptimal (subLPMatrix A p.2) b (subLPCost c p.2) xS
    have hne : solvable.Nonempty :=
      ⟨⟨S₀, hS₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ⟨x₀, hx₀⟩⟩⟩
    let optVal : {S // S ∈ sparseLPSubDropSets n κ} → ℝ := fun p ↦
      if h : ∃ xS, IsStdLPOptimal (subLPMatrix A p.2) b (subLPCost c p.2) xS
      then subLPCost c p.2 ⬝ᵥ Classical.choose h else 0
    obtain ⟨pStar, hpStar_mem, hpStar_min⟩ := Finset.exists_min_image solvable optVal hne
    have hpStar_ex : ∃ xS, IsStdLPOptimal (subLPMatrix A pStar.2) b (subLPCost c pStar.2) xS :=
      (Finset.mem_filter.mp hpStar_mem).2
    let xStar := Classical.choose hpStar_ex
    have hxStar : IsStdLPOptimal (subLPMatrix A pStar.2) b (subLPCost c pStar.2) xStar :=
      Classical.choose_spec hpStar_ex
    refine ⟨liftSubLP pStar.2 xStar,
      (isSparseLPOptimal_liftSubLP_of_min pStar.2 hxStar fun S hS yS hyS ↦ ?_).1⟩
    have hexS := hall S hS ⟨yS, hyS⟩
    have hmemS : ⟨S, hS⟩ ∈ solvable :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hexS⟩
    have hle := hpStar_min ⟨S, hS⟩ hmemS
    dsimp only [optVal] at hle
    rw [dite_eq_left_of_eq_true (eq_true hpStar_ex),
      dite_eq_left_of_eq_true (eq_true hexS)] at hle
    exact ⟨Classical.choose hexS, Classical.choose_spec hexS, hle⟩

end Papers.arxiv_2207_11299
