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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2207_11299.Sparsity

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Quadratically Constrained Quadratic Program Sparsification and Tightness

This module formalizes Subsection 3.1 (Theorem 3.3 and Example 3.4) of Zhen Dai and Lek-Heng Lim,
*"Rank-constrained Hyperbolic Programming"* (`arXiv:2207.11299`), under standard Lean axioms:

1. **Quadratically constrained quadratic programs (QCQP)**: `qcqpQuadVal`, `IsQCQPFeasible`,
   `IsQCQPOptimal`, and positive-semidefinite rank factorization `Pᵀ * P = M`
   (`exists_transpose_mul_self_of_posSemidef`).
2. **QCQP sparsification & convex quadratic attainment**: QCQP sparsification from an optimal
   solution (`exists_isQCQPOptimal_vecCard_le_of_optimal`), self-contained convex QCQP attainment
   from feasibility plus boundedness below (`exists_isQCQPOptimal_of_bddBelow`,
   `exists_isQCQPOptimal_vecCard_le_of_bddBelow`), and a `Fin 2` counterexample showing
   feasibility alone does not guarantee existence of an optimal solution
   (`qcqp_feasible_not_exists_optimal_counterexample`).
3. **Tightness of the QCQP sparsity bound**: `qcqpSparsityTightness` for arbitrary dimensions,
   constraint counts, and PSD matrix ranks.

## Main declarations

- `Papers.arxiv_2207_11299.qcqpQuadVal`, `Papers.arxiv_2207_11299.IsQCQPFeasible`,
  `Papers.arxiv_2207_11299.IsQCQPOptimal`,
  `Papers.arxiv_2207_11299.exists_transpose_mul_self_of_posSemidef`,
  `Papers.arxiv_2207_11299.exists_isQCQPOptimal_of_bddBelow`,
  `Papers.arxiv_2207_11299.exists_isQCQPOptimal_vecCard_le_of_optimal`,
  `Papers.arxiv_2207_11299.exists_isQCQPOptimal_vecCard_le_of_bddBelow`,
  `Papers.arxiv_2207_11299.qcqp_feasible_not_exists_optimal_counterexample`,
  `Papers.arxiv_2207_11299.qcqpSparsityTightness`.

## Source correspondence

- `main.tex`, Section 3.1, Theorem 3.3 (`thm:qcqp:sparsity`,
  `qcqp:sp:def`) & Example 3.4 (`eg:sp:qcqp:01`): `qcqpQuadVal`, `IsQCQPFeasible`,
  `IsQCQPOptimal`, `exists_transpose_mul_self_of_posSemidef`,
  `exists_isQCQPOptimal_vecCard_le_of_optimal`, `exists_isQCQPOptimal_vecCard_le_of_bddBelow`,
  `qcqpSparsityTightness`.

## Formalization notes

- In `arXiv:2207.11299`, Theorem 3.3 (`thm:qcqp:sparsity`) states only that the convex QCQP is
  feasible, and opens its proof with *"Let $y$ be a solution..."*. Feasibility alone does not
  ensure finite infimum or attainment: `qcqp_feasible_not_exists_optimal_counterexample` exhibits
  a feasible convex QCQP on `Fin 2` with unbounded objective (infimum `-∞`) and no optimal
  solution. The bound holds whenever an optimal solution exists
  (`exists_isQCQPOptimal_vecCard_le_of_optimal`), and whenever the convex QCQP is feasible and
  bounded below (`exists_isQCQPOptimal_vecCard_le_of_bddBelow`, proved via
  `exists_isQCQPOptimal_of_bddBelow`).
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2207_11299

/-- Quadratic form value `x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x + d`. -/
def qcqpQuadVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (d : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x + d

lemma qcqpQuadVal_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (d : ℝ)
    (x : Fin n → ℝ) : qcqpQuadVal Q c d x = x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x + d := rfl

/-- Feasibility for a QCQP: `qcqpQuadVal (Q i) (c i) (d i) x ≤ 0` for all `i : Fin k` and
`A *ᵥ x = b`. -/
def IsQCQPFeasible {m n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℝ) (c : Fin k → Fin n → ℝ)
    (d : Fin k → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin k, qcqpQuadVal (Q i) (c i) (d i) x ≤ 0) ∧ A *ᵥ x = b

lemma isQCQPFeasible_def {m n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    IsQCQPFeasible Q c d A b x =
      ((∀ i : Fin k, qcqpQuadVal (Q i) (c i) (d i) x ≤ 0) ∧ A *ᵥ x = b) := rfl

@[simp, grind =]
lemma isQCQPFeasible_iff {m n k : ℕ} {Q : Fin k → Matrix (Fin n) (Fin n) ℝ}
    {c : Fin k → Fin n → ℝ} {d : Fin k → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} :
    IsQCQPFeasible Q c d A b x ↔
      (∀ i : Fin k, qcqpQuadVal (Q i) (c i) (d i) x ≤ 0) ∧ A *ᵥ x = b := Iff.rfl

/-- Optimality for a QCQP: `x` is feasible and minimizes `x ⬝ᵥ (Q₀ *ᵥ x) + c₀ ⬝ᵥ x` among all
feasible vectors. -/
def IsQCQPOptimal {m n k : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℝ) (c₀ : Fin n → ℝ)
    (Q : Fin k → Matrix (Fin n) (Fin n) ℝ) (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  IsQCQPFeasible Q c d A b x ∧
    ∀ y, IsQCQPFeasible Q c d A b y →
      qcqpQuadVal Q₀ c₀ 0 x ≤ qcqpQuadVal Q₀ c₀ 0 y

lemma isQCQPOptimal_def {m n k : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℝ) (c₀ : Fin n → ℝ)
    (Q : Fin k → Matrix (Fin n) (Fin n) ℝ) (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    IsQCQPOptimal Q₀ c₀ Q c d A b x =
      (IsQCQPFeasible Q c d A b x ∧
        ∀ y, IsQCQPFeasible Q c d A b y →
          qcqpQuadVal Q₀ c₀ 0 x ≤ qcqpQuadVal Q₀ c₀ 0 y) := rfl

@[simp, grind =]
lemma isQCQPOptimal_iff {m n k : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℝ} {c₀ : Fin n → ℝ}
    {Q : Fin k → Matrix (Fin n) (Fin n) ℝ} {c : Fin k → Fin n → ℝ} {d : Fin k → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} :
    IsQCQPOptimal Q₀ c₀ Q c d A b x ↔
      IsQCQPFeasible Q c d A b x ∧
        ∀ y, IsQCQPFeasible Q c d A b y →
          qcqpQuadVal Q₀ c₀ 0 x ≤ qcqpQuadVal Q₀ c₀ 0 y := Iff.rfl

/-- **Positive-semidefinite rank factorization**: every real positive semidefinite matrix
`M : Matrix (Fin n) (Fin n) ℝ` factors as `M = Pᵀ * P` for a matrix
`P : Matrix (Fin M.rank) (Fin n) ℝ` whose row count equals `M.rank`. -/
theorem exists_transpose_mul_self_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) :
    ∃ P : Matrix (Fin M.rank) (Fin n) ℝ, Pᵀ * P = M := by
  classical
  have hH : M.IsHermitian := hM.isHermitian
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ hH.eigenvalues j ≠ 0
  have hS_card : S.card = M.rank := by
    rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  let emb := S.orderEmbOfFin hS_card
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let P : Matrix (Fin M.rank) (Fin n) ℝ :=
    Matrix.of fun r j ↦ Real.sqrt (hH.eigenvalues (emb r)) * U j (emb r)
  refine ⟨P, ?_⟩
  have hspec := hH.spectral_theorem
  ext a b
  have hM_entry : M a b = ∑ j : Fin n, U a j * hH.eigenvalues j * U b j := by
    have hconv := congrFun (congrFun hspec a) b
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial, mul_ite, mul_zero] at hconv
    rw [hconv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin n)) k
      (fun j ↦ (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) a j * hH.eigenvalues j)]
    simp [U]
  rw [hM_entry, Matrix.mul_apply]
  have hP_sum : (∑ r : Fin M.rank, Pᵀ a r * P r b) =
       ∑ j ∈ S, U a j * hH.eigenvalues j * U b j := by
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S hS_card]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hnn : 0 ≤ hH.eigenvalues (emb r) := hM.eigenvalues_nonneg (emb r)
    simp only [P, Matrix.transpose_apply, Matrix.of_apply]
    calc (Real.sqrt (hH.eigenvalues (emb r)) * U a (emb r)) *
          (Real.sqrt (hH.eigenvalues (emb r)) * U b (emb r))
        = U a (emb r) * (Real.sqrt (hH.eigenvalues (emb r)) * Real.sqrt (hH.eigenvalues (emb r))) *
            U b (emb r) := by ring
      _ = U a (emb r) * hH.eigenvalues (emb r) * U b (emb r) := by
            rw [Real.mul_self_sqrt hnn]
  rw [hP_sum]
  exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
    have hj0 : hH.eigenvalues j = 0 := by simpa [S] using hj
    simp [hj0]

/-- **QCQP sparsification from an optimal solution**: given an optimal solution `y` of a convex
QCQP `(Q₀, c₀, Q, c, d, A, b)` with `Q₀.PosSemidef` and `∀ i, (Q i).PosSemidef`, there exists an
optimal solution `x*` with `vecCard x* ≤ m + k + (Q₀.rank + ∑ i, (Q i).rank)` (which equals
$m - 1 + \sum_{i = 0}^k (\mathrm{rank}(Q_i) + 1)$). -/
theorem exists_isQCQPOptimal_vecCard_le_of_optimal {m n k : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀.PosSemidef) (c₀ : Fin n → ℝ)
    {Q : Fin k → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).PosSemidef)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {y : Fin n → ℝ}
    (hy : IsQCQPOptimal Q₀ c₀ Q c d A b y) :
    ∃ xStar : Fin n → ℝ, IsQCQPOptimal Q₀ c₀ Q c d A b xStar ∧
      vecCard xStar ≤ m + k + (Q₀.rank + ∑ i : Fin k, (Q i).rank) := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_transpose_mul_self_of_posSemidef hQ₀
  choose P hP using fun i : Fin k ↦ exists_transpose_mul_self_of_posSemidef (hQ i)
  have hquad_eq : ∀ {r : ℕ} (Pr : Matrix (Fin r) (Fin n) ℝ) (Mr : Matrix (Fin n) (Fin n) ℝ),
      Prᵀ * Pr = Mr → ∀ x : Fin n → ℝ, x ⬝ᵥ (Mr *ᵥ x) = ∑ j : Fin r, (Pr *ᵥ x) j ^ 2 := by
    intro r Pr Mr hMr x
    rw [← hMr, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  let RowIdx := Fin Q₀.rank ⊕ (Σ i : Fin k, Fin (Q i).rank) ⊕ Fin k ⊕ Fin m
  let hCard : Fintype.card RowIdx = m + k + (Q₀.rank + ∑ i : Fin k, (Q i).rank) := by
    simp only [RowIdx, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    omega
  let eRow : Fin (m + k + (Q₀.rank + ∑ i : Fin k, (Q i).rank)) ≃ RowIdx :=
    (Fintype.equivFinOfCardEq hCard).symm
  let rowMat : RowIdx → Fin n → ℝ
    | .inl t => P₀ t
    | .inr (.inl ⟨i, t⟩) => P i t
    | .inr (.inr (.inl i)) => c i
    | .inr (.inr (.inr s)) => A s
  let rowRhs : RowIdx → ℝ
    | .inl t => (P₀ *ᵥ y) t
    | .inr (.inl ⟨i, t⟩) => (P i *ᵥ y) t
    | .inr (.inr (.inl i)) => c i ⬝ᵥ y
    | .inr (.inr (.inr s)) => b s
  let A_lp : Matrix (Fin (m + k + (Q₀.rank + ∑ i : Fin k, (Q i).rank))) (Fin n) ℝ :=
    Matrix.of fun r j ↦ rowMat (eRow r) j
  let b_lp : Fin (m + k + (Q₀.rank + ∑ i : Fin k, (Q i).rank)) → ℝ := fun r ↦ rowRhs (eRow r)
  have hfeas_iff : ∀ x : Fin n → ℝ,
      IsEqLPFeasible A_lp b_lp x ↔
        P₀ *ᵥ x = P₀ *ᵥ y ∧ (∀ i : Fin k, P i *ᵥ x = P i *ᵥ y) ∧
          (∀ i : Fin k, c i ⬝ᵥ x = c i ⬝ᵥ y) ∧ A *ᵥ x = b := fun x ↦ by
    rw [isEqLPFeasible_iff]
    constructor
    · intro hx
      have hrow : ∀ rw : RowIdx, rowMat rw ⬝ᵥ x = rowRhs rw := fun rw ↦ by
        have h := congrFun hx (eRow.symm rw)
        simpa [A_lp, b_lp, Matrix.mulVec, Equiv.apply_symm_apply] using h
      refine ⟨funext fun t ↦ hrow (.inl t), fun i ↦ funext fun t ↦ hrow (.inr (.inl ⟨i, t⟩)),
        fun i ↦ hrow (.inr (.inr (.inl i))), funext fun s ↦ hrow (.inr (.inr (.inr s)))⟩
    · rintro ⟨h1, h2, h3, h4⟩
      ext r
      change rowMat (eRow r) ⬝ᵥ x = rowRhs (eRow r)
      rcases eRow r with t | ⟨i, t⟩ | i | s
      · exact congrFun h1 t
      · exact congrFun (h2 i) t
      · exact h3 i
      · exact congrFun h4 s
  have hy_lp_opt : IsEqLPOptimal A_lp b_lp c₀ y := by
    refine ⟨(hfeas_iff y).mpr ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, hy.1.2⟩, fun z hz ↦ ?_⟩
    obtain ⟨hP0z, hPiz, hcz, hAz⟩ := (hfeas_iff z).mp hz
    have hz_qcqp : IsQCQPFeasible Q c d A b z := by
      refine ⟨fun i ↦ ?_, hAz⟩
      have hqi : qcqpQuadVal (Q i) (c i) (d i) z = qcqpQuadVal (Q i) (c i) (d i) y := by
        simp only [qcqpQuadVal, hquad_eq (P i) (Q i) (hP i), hPiz i, hcz i]
      rw [hqi]
      exact hy.1.1 i
    have hopt := hy.2 z hz_qcqp
    simp only [qcqpQuadVal, hquad_eq P₀ Q₀ hP₀, hP0z, add_zero] at hopt
    linarith
  obtain ⟨xStar, hxStar_opt, hxStar_card, hxStar_obj⟩ :=
    exists_isEqLPOptimal_vecCard_le_of_optimal hy_lp_opt
  obtain ⟨hP0x, hPix, hcx, hAx⟩ := (hfeas_iff xStar).mp hxStar_opt.1
  refine ⟨xStar, ⟨⟨fun i ↦ ?_, hAx⟩, fun z hz ↦ ?_⟩, hxStar_card⟩
  · have hqi : qcqpQuadVal (Q i) (c i) (d i) xStar = qcqpQuadVal (Q i) (c i) (d i) y := by
      simp only [qcqpQuadVal, hquad_eq (P i) (Q i) (hP i), hPix i, hcx i]
    rw [hqi]
    exact hy.1.1 i
  · have hq0 : qcqpQuadVal Q₀ c₀ 0 xStar = qcqpQuadVal Q₀ c₀ 0 y := by
      simp only [qcqpQuadVal, hquad_eq P₀ Q₀ hP₀, hP0x, hxStar_obj]
    rw [hq0]
    exact hy.2 z hz

private lemma mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) {u : Fin n → ℝ}
    (hu : u ⬝ᵥ (Q *ᵥ u) = 0) : Q *ᵥ u = 0 := by
  obtain ⟨P, hP⟩ := exists_transpose_mul_self_of_posSemidef hQ
  have hsum : ∑ j : Fin Q.rank, (P *ᵥ u) j ^ 2 = 0 := by
    rw [← hP, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hu
    simpa [dotProduct, sq] using hu
  have hPu : P *ᵥ u = 0 := by
    ext j
    have hj := Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg ((P *ᵥ u) k)) |>.mp
      hsum j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  rw [← hP, ← Matrix.mulVec_mulVec, hPu, Matrix.mulVec_zero]

private lemma qcqpQuadVal_add_smul_of_mulVec_eq_zero {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (c : Fin n → ℝ) (d : ℝ)
    {u : Fin n → ℝ} (hQu : Q *ᵥ u = 0) (x : Fin n → ℝ) (s : ℝ) :
    qcqpQuadVal Q c d (x + s • u) = qcqpQuadVal Q c d x + s * (c ⬝ᵥ u) := by
  have hsymm : Qᵀ = Q := hQ.isHermitian
  have hxu : u ⬝ᵥ (Q *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm, hQu,
      dotProduct_zero]
  simp only [qcqpQuadVal, Matrix.mulVec_add, Matrix.mulVec_smul, hQu, smul_zero, add_zero,
    add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul, hxu, mul_zero]
  ring

private lemma continuous_sum_fin {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert has
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_qcqpQuadVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (d : ℝ) : Continuous (qcqpQuadVal Q c d) := by
  unfold qcqpQuadVal
  have hmul : Continuous fun x : Fin n → ℝ ↦ Q *ᵥ x :=
    continuous_pi fun i ↦ continuous_sum_fin Finset.univ (fun j (x : Fin n → ℝ) ↦ Q i j * x j)
      fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hdot1 : Continuous fun x : Fin n → ℝ ↦ x ⬝ᵥ (Q *ᵥ x) :=
    continuous_sum_fin Finset.univ (fun i (x : Fin n → ℝ) ↦ x i * (Q *ᵥ x) i) fun i _ ↦
      (continuous_apply i).mul ((continuous_apply i).comp hmul)
  have hdot2 : Continuous fun x : Fin n → ℝ ↦ c ⬝ᵥ x :=
    continuous_sum_fin Finset.univ (fun i (x : Fin n → ℝ) ↦ c i * x i) fun i _ ↦
      continuous_const.mul (continuous_apply i)
  exact (hdot1.add hdot2).add continuous_const

private lemma continuous_mulVec_real {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous fun x : Fin n → ℝ ↦ A *ᵥ x :=
  continuous_pi fun i ↦ continuous_sum_fin Finset.univ (fun j (x : Fin n → ℝ) ↦ A i j * x j)
    fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma exists_subseq_le_of_not_tendsto_atTop (f : ℕ → ℝ)
    (h : ¬ Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∃ R : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t, f (φ t) ≤ R := by
  rw [Filter.tendsto_atTop_atTop] at h
  push Not at h
  obtain ⟨R, hR⟩ := h
  have hstep : ∀ N : ℕ, ∃ t ≥ N, f t ≤ R := fun N ↦ by
    obtain ⟨t, ht, hft⟩ := hR N
    exact ⟨t, ht, le_of_lt hft⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0)) fun _ prev ↦
    Classical.choose (hstep (prev + 1))
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    have hge := (Classical.choose_spec (hstep (φ k + 1))).1
    exact Nat.lt_of_succ_le hge
  refine ⟨R, φ, hmono, fun t ↦ ?_⟩
  cases t with
  | zero => exact (Classical.choose_spec (hstep 0)).2
  | succ k => exact (Classical.choose_spec (hstep (φ k + 1))).2

/-- **Convex QCQP attainment (Frank–Wolfe / Belousov–Klatte)**: every convex QCQP that is feasible
and bounded below on its feasible set attains an optimal solution, proved by dimension induction
on the recession direction of an unbounded minimizing sequence. -/
theorem exists_isQCQPOptimal_of_bddBelow :
    ∀ (n : ℕ) {m k : ℕ}
      {Q₀ : Matrix (Fin n) (Fin n) ℝ} (_hQ₀ : Q₀.PosSemidef) (c₀ : Fin n → ℝ)
      {Q : Fin k → Matrix (Fin n) (Fin n) ℝ} (_hQ : ∀ i, (Q i).PosSemidef)
      (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
      (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
      (∃ x : Fin n → ℝ, IsQCQPFeasible Q c d A b x) →
      BddBelow ((qcqpQuadVal Q₀ c₀ 0) '' {x | IsQCQPFeasible Q c d A b x}) →
      ∃ xStar : Fin n → ℝ, IsQCQPOptimal Q₀ c₀ Q c d A b xStar := by
  intro n
  induction n with
  | zero =>
    intro m k Q₀ _ c₀ Q _ c d A b ⟨x₀, hx₀⟩ _
    exact ⟨x₀, hx₀, fun y _ ↦ by rw [Subsingleton.elim y x₀]⟩
  | succ n ih =>
    intro m k Q₀ hQ₀ c₀ Q hQ c d A b hfeas hbdd
    classical
    let K : Set (Fin (n + 1) → ℝ) := {x | IsQCQPFeasible Q c d A b x}
    have hKne : ((qcqpQuadVal Q₀ c₀ 0) '' K).Nonempty :=
      let ⟨x₀, hx₀⟩ := hfeas; ⟨_, x₀, hx₀, rfl⟩
    set α := sInf ((qcqpQuadVal Q₀ c₀ 0) '' K)
    have hα_le : ∀ x ∈ K, α ≤ qcqpQuadVal Q₀ c₀ 0 x := fun x hx ↦
      csInf_le hbdd ⟨x, hx, rfl⟩
    have hmin_ex : ∀ t : ℕ, ∃ x ∈ K, qcqpQuadVal Q₀ c₀ 0 x < α + 1 / ((t : ℝ) + 1) := fun t ↦ by
      have hpos : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
      obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hKne (lt_add_of_pos_right α hpos)
      exact ⟨x, hx, hlt⟩
    let seq : ℕ → Fin (n + 1) → ℝ := fun t ↦ Classical.choose (hmin_ex t)
    have hseq_mem : ∀ t, seq t ∈ K := fun t ↦ (Classical.choose_spec (hmin_ex t)).1
    have hseq_lt : ∀ t, qcqpQuadVal Q₀ c₀ 0 (seq t) < α + 1 / ((t : ℝ) + 1) :=
      fun t ↦ (Classical.choose_spec (hmin_ex t)).2
    by_cases hnorm : Filter.Tendsto (fun t ↦ ‖seq t‖) Filter.atTop Filter.atTop
    · -- Unbounded minimizing sequence: extract unit recession direction `u`
      have hpos_ev : ∀ᶠ t in Filter.atTop, 0 < ‖seq t‖ :=
        hnorm.eventually (Filter.eventually_gt_atTop 0)
      let uSeq : ℕ → Fin (n + 1) → ℝ := fun t ↦ (‖seq t‖)⁻¹ • seq t
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hpos_ev
      have hu_mem : ∀ t, uSeq (t + N₀) ∈ Metric.sphere (0 : Fin (n + 1) → ℝ) 1 := fun t ↦ by
        have hpt : 0 < ‖seq (t + N₀)‖ := hN₀ _ (Nat.le_add_left N₀ t)
        simp only [Metric.mem_sphere, dist_zero_right, uSeq, norm_smul, norm_inv,
          Real.norm_of_nonneg hpt.le, inv_mul_cancel₀ hpt.ne']
      obtain ⟨u, hu_sphere, φ, hφ_mono, hu_lim⟩ :=
        (isCompact_sphere (0 : Fin (n + 1) → ℝ) 1).tendsto_subseq hu_mem
      have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu_sphere
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
      let idx : ℕ → ℕ := fun t ↦ φ t + N₀
      have hidx_mono : StrictMono idx := fun a b hab ↦ Nat.add_lt_add_right (hφ_mono hab) N₀
      have hnorm_sub : Filter.Tendsto (fun t ↦ ‖seq (idx t)‖) Filter.atTop Filter.atTop :=
        hnorm.comp hidx_mono.tendsto_atTop
      have hinv_lim : Filter.Tendsto (fun t ↦ (‖seq (idx t)‖)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hnorm_sub
      have hinv2_lim : Filter.Tendsto (fun t ↦ ((‖seq (idx t)‖)⁻¹) ^ 2) Filter.atTop (𝓝 0) := by
        simpa using hinv_lim.pow 2
      have hpos_idx : ∀ t, 0 < ‖seq (idx t)‖ := fun t ↦ hN₀ _ (Nat.le_add_left N₀ (φ t))
      have hquad_zero : ∀ {Q' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}, Q'.PosSemidef →
          ∀ (c' : Fin (n + 1) → ℝ) (B : ℝ),
            (∀ t, qcqpQuadVal Q' c' 0 (seq (idx t)) ≤ B) →
            u ⬝ᵥ (Q' *ᵥ u) = 0 ∧ c' ⬝ᵥ u ≤ 0 := by
        intro Q' hQ' c' B hB
        have hlim_c : Filter.Tendsto (fun t ↦ c' ⬝ᵥ uSeq (idx t)) Filter.atTop (𝓝 (c' ⬝ᵥ u)) :=
          ((continuous_sum_fin _ _ fun j _ ↦
            continuous_const.mul (continuous_apply j)).continuousAt.tendsto).comp hu_lim
        have hlim_q : Filter.Tendsto (fun t ↦ uSeq (idx t) ⬝ᵥ (Q' *ᵥ uSeq (idx t)))
            Filter.atTop (𝓝 (u ⬝ᵥ (Q' *ᵥ u))) := by
          have hcont : Continuous fun x : Fin (n + 1) → ℝ ↦ x ⬝ᵥ (Q' *ᵥ x) := by
            have heq : (fun x : Fin (n + 1) → ℝ ↦ x ⬝ᵥ (Q' *ᵥ x)) = qcqpQuadVal Q' 0 0 :=
              funext fun x ↦ by simp [qcqpQuadVal]
            rw [heq]
            exact continuous_qcqpQuadVal Q' 0 0
          exact hcont.continuousAt.tendsto.comp hu_lim
        have hscaled_q : ∀ t, uSeq (idx t) ⬝ᵥ (Q' *ᵥ uSeq (idx t)) ≤
            ((‖seq (idx t)‖)⁻¹) ^ 2 * B - (‖seq (idx t)‖)⁻¹ * (c' ⬝ᵥ uSeq (idx t)) := fun t ↦ by
          have hr : 0 < ‖seq (idx t)‖ := hpos_idx t
          have hBt := hB t
          simp only [qcqpQuadVal, add_zero, uSeq, Matrix.mulVec_smul, dotProduct_smul,
            smul_dotProduct, smul_eq_mul] at hBt ⊢
          have hmul := mul_le_mul_of_nonneg_left hBt (sq_nonneg (‖seq (idx t)‖)⁻¹)
          have hident : (‖seq (idx t)‖)⁻¹ ^ 2 * (c' ⬝ᵥ seq (idx t)) =
              (‖seq (idx t)‖)⁻¹ * (c' ⬝ᵥ ((‖seq (idx t)‖)⁻¹ • seq (idx t))) := by
            simp only [dotProduct_smul, smul_eq_mul]; ring
          linarith
        have hrhs_q : Filter.Tendsto (fun t ↦ ((‖seq (idx t)‖)⁻¹) ^ 2 * B -
            (‖seq (idx t)‖)⁻¹ * (c' ⬝ᵥ uSeq (idx t))) Filter.atTop (𝓝 0) := by
          simpa using (hinv2_lim.mul_const B).sub (hinv_lim.mul hlim_c)
        have hq_le : u ⬝ᵥ (Q' *ᵥ u) ≤ 0 := le_of_tendsto_of_tendsto' hlim_q hrhs_q hscaled_q
        have hq_eq : u ⬝ᵥ (Q' *ᵥ u) = 0 := le_antisymm hq_le (hQ'.re_dotProduct_nonneg u)
        have hscaled_c : ∀ t, c' ⬝ᵥ uSeq (idx t) ≤ (‖seq (idx t)‖)⁻¹ * B := fun t ↦ by
          have hr : 0 < ‖seq (idx t)‖ := hpos_idx t
          have hqnn : 0 ≤ seq (idx t) ⬝ᵥ (Q' *ᵥ seq (idx t)) := hQ'.re_dotProduct_nonneg _
          have hBt : c' ⬝ᵥ seq (idx t) ≤ B := by
            have := hB t; simp only [qcqpQuadVal, add_zero] at this; linarith
          have hmul := mul_le_mul_of_nonneg_left hBt (inv_nonneg.mpr hr.le)
          simpa [uSeq, dotProduct_smul, smul_eq_mul] using hmul
        have hrhs_c : Filter.Tendsto (fun t ↦ (‖seq (idx t)‖)⁻¹ * B) Filter.atTop (𝓝 0) := by
          simpa using hinv_lim.mul_const B
        exact ⟨hq_eq, le_of_tendsto_of_tendsto' hlim_c hrhs_c hscaled_c⟩
      have hQ0u_pair := hquad_zero hQ₀ c₀ (α + 1) fun t ↦ by
        have h1 := (hseq_lt (idx t)).le
        have h2 : (1 : ℝ) / ((idx t : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (idx t)]) (by positivity)
        linarith
      have hQ0u : Q₀ *ᵥ u = 0 := mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero hQ₀ hQ0u_pair.1
      have hQiu : ∀ i, Q i *ᵥ u = 0 := fun i ↦
        mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero (hQ i)
          (hquad_zero (hQ i) (c i) (-d i) fun t ↦ by
            have := (hseq_mem (idx t)).1 i; simp only [qcqpQuadVal] at this ⊢; linarith).1
      have hciu : ∀ i, c i ⬝ᵥ u ≤ 0 := fun i ↦
        (hquad_zero (hQ i) (c i) (-d i) fun t ↦ by
          have := (hseq_mem (idx t)).1 i; simp only [qcqpQuadVal] at this ⊢; linarith).2
      have hAu : A *ᵥ u = 0 := by
        have hlim_A : Filter.Tendsto (fun t ↦ A *ᵥ uSeq (idx t)) Filter.atTop (𝓝 (A *ᵥ u)) :=
          (continuous_mulVec_real A).continuousAt.tendsto.comp hu_lim
        have hA_eq : (fun t ↦ A *ᵥ uSeq (idx t)) = fun t ↦ (‖seq (idx t)‖)⁻¹ • b := by
          funext t
          simp only [uSeq, Matrix.mulVec_smul, (hseq_mem (idx t)).2]
        have hlim_rhs : Filter.Tendsto (fun t ↦ (‖seq (idx t)‖)⁻¹ • b) Filter.atTop (𝓝 0) := by
          simpa using hinv_lim.smul_const b
        rw [hA_eq] at hlim_A
        exact tendsto_nhds_unique hlim_A hlim_rhs
      have hc0u : c₀ ⬝ᵥ u = 0 := by
        refine le_antisymm hQ0u_pair.2 ?_
        by_contra hlt
        push Not at hlt
        obtain ⟨x₀, hx₀⟩ := hfeas
        let s : ℝ := (qcqpQuadVal Q₀ c₀ 0 x₀ - α + 1) / (-(c₀ ⬝ᵥ u))
        have hneg : 0 < -(c₀ ⬝ᵥ u) := neg_pos.mpr hlt
        have hs_nn : 0 ≤ s := by
          refine div_nonneg ?_ hneg.le
          have := hα_le x₀ hx₀; linarith
        have hxs_feas : x₀ + s • u ∈ K := by
          refine ⟨fun i ↦ ?_, ?_⟩
          · rw [qcqpQuadVal_add_smul_of_mulVec_eq_zero (hQ i) (c i) (d i) (hQiu i)]
            nlinarith [hx₀.1 i, hciu i]
          · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx₀.2, hAu, smul_zero, add_zero]
        have hle := hα_le (x₀ + s • u) hxs_feas
        rw [qcqpQuadVal_add_smul_of_mulVec_eq_zero hQ₀ c₀ 0 hQ0u] at hle
        have hcancel : s * (c₀ ⬝ᵥ u) = -(qcqpQuadVal Q₀ c₀ 0 x₀ - α + 1) := by
          dsimp only [s]; field_simp [hlt.ne]
        linarith
      -- Reduce to constraints `Ieq = {i | c i ⬝ᵥ u = 0}` and project onto a coordinate hyperplane
      let Ieq : Finset (Fin k) := Finset.univ.filter fun i ↦ c i ⬝ᵥ u = 0
      let eI : Fin Ieq.card ≃ Ieq := (Fintype.equivFinOfCardEq (Fintype.card_coe Ieq)).symm
      have hshift_to_K : ∀ x : Fin (n + 1) → ℝ,
          (∀ i ∈ Ieq, qcqpQuadVal (Q i) (c i) (d i) x ≤ 0) → A *ᵥ x = b →
          ∃ s : ℝ, x + s • u ∈ K := fun x hxI hxA ↦ by
        let s : ℝ := ∑ i : Fin k,
          if c i ⬝ᵥ u < 0 then max 0 (qcqpQuadVal (Q i) (c i) (d i) x / (-(c i ⬝ᵥ u))) else 0
        have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ by
          split_ifs
          · exact le_max_left _ _
          · exact le_rfl
        refine ⟨s, fun i ↦ ?_, ?_⟩
        · rw [qcqpQuadVal_add_smul_of_mulVec_eq_zero (hQ i) (c i) (d i) (hQiu i)]
          rcases eq_or_lt_of_le (hciu i) with h0 | hlt
          · rw [h0, mul_zero, add_zero]
            exact hxI i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
          · have hterm_le : max 0 (qcqpQuadVal (Q i) (c i) (d i) x / (-(c i ⬝ᵥ u))) ≤ s := by
              have hterm_eq : (if c i ⬝ᵥ u < 0 then
                  max 0 (qcqpQuadVal (Q i) (c i) (d i) x / (-(c i ⬝ᵥ u))) else 0) =
                  max 0 (qcqpQuadVal (Q i) (c i) (d i) x / (-(c i ⬝ᵥ u))) := by simp [hlt]
              rw [← hterm_eq]
              exact Finset.single_le_sum
                (f := fun j ↦ if c j ⬝ᵥ u < 0 then
                  max 0 (qcqpQuadVal (Q j) (c j) (d j) x / (-(c j ⬝ᵥ u))) else 0)
                (fun j _ ↦ by split_ifs <;> [exact le_max_left _ _; exact le_rfl])
                (Finset.mem_univ i)
            have hs_ge : qcqpQuadVal (Q i) (c i) (d i) x / (-(c i ⬝ᵥ u)) ≤ s :=
              (le_max_right _ _).trans hterm_le
            have hneg_pos : 0 < -(c i ⬝ᵥ u) := neg_pos.mpr hlt
            have hmul := (div_le_iff₀ hneg_pos).mp hs_ge
            linarith
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxA, hAu, smul_zero, add_zero]
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 1), u j₀ ≠ 0 := by
        by_contra h0; push Not at h0; exact hu_ne (funext h0)
      let L : Matrix (Fin (n + 1)) (Fin n) ℝ :=
        Matrix.of fun r j ↦ if r = j₀.succAbove j then 1 else 0
      have hL_mul : ∀ y : Fin n → ℝ, L *ᵥ y = j₀.insertNth 0 y := fun y ↦ by
        ext r
        simp only [L, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
        by_cases hr : r = j₀
        · subst hr
          simp [Fin.insertNth_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
          rw [Fin.insertNth_apply_succAbove, Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'
            simp [show j₀.succAbove j ≠ j₀.succAbove j' from fun h ↦
              hj' (Fin.succAbove_right_injective h).symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hdecomp : ∀ x : Fin (n + 1) → ℝ,
          ∃ y : Fin n → ℝ, ∃ s : ℝ, x = L *ᵥ y + s • u := fun x ↦ by
        let s : ℝ := x j₀ / u j₀
        let x' : Fin (n + 1) → ℝ := x - s • u
        have hx'0 : x' j₀ = 0 := by
          simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, s]
          rw [div_mul_cancel₀ _ hj₀, sub_self]
        refine ⟨j₀.removeNth x', s, ?_⟩
        rw [hL_mul]
        have hback : j₀.insertNth 0 (j₀.removeNth x') = x' := by
          simp [hx'0]
        rw [hback]
        simp [x']
      have hquad_L : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1) → ℝ)
          (e : ℝ) (y : Fin n → ℝ),
          qcqpQuadVal (Lᵀ * M * L) (Lᵀ *ᵥ v) e y = qcqpQuadVal M v e (L *ᵥ y) := fun M v e y ↦ by
        simp only [qcqpQuadVal, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_transpose,
          ← Matrix.dotProduct_mulVec]
      have hpos_L : ∀ {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}, M.PosSemidef →
          (Lᵀ * M * L).PosSemidef := fun hM ↦ by
        have hct : Lᴴ = Lᵀ := by ext r c; simp
        simpa [hct, Matrix.mul_assoc] using hM.conjTranspose_mul_mul_same L
      let Q₀' : Matrix (Fin n) (Fin n) ℝ := Lᵀ * Q₀ * L
      let c₀' : Fin n → ℝ := Lᵀ *ᵥ c₀
      let Q' : Fin Ieq.card → Matrix (Fin n) (Fin n) ℝ := fun r ↦ Lᵀ * Q (eI r).1 * L
      let c' : Fin Ieq.card → Fin n → ℝ := fun r ↦ Lᵀ *ᵥ c (eI r).1
      let d' : Fin Ieq.card → ℝ := fun r ↦ d (eI r).1
      let A' : Matrix (Fin m) (Fin n) ℝ := A * L
      have hfeas' : ∃ y : Fin n → ℝ, IsQCQPFeasible Q' c' d' A' b y := by
        obtain ⟨x₀, hx₀⟩ := hfeas
        obtain ⟨y₀, s₀, rfl⟩ := hdecomp x₀
        refine ⟨y₀, fun r ↦ ?_, ?_⟩
        · rw [hquad_L]
          have h := hx₀.1 (eI r).1
          rw [qcqpQuadVal_add_smul_of_mulVec_eq_zero (hQ _) (c _) (d _) (hQiu _),
            (Finset.mem_filter.mp (eI r).2).2, mul_zero, add_zero] at h
          exact h
        · have h := hx₀.2
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAu, smul_zero, add_zero,
            Matrix.mulVec_mulVec] at h
          exact h
      have hbdd' : BddBelow ((qcqpQuadVal Q₀' c₀' 0) '' {y | IsQCQPFeasible Q' c' d' A' b y}) := by
        refine ⟨α, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have hLyI : ∀ i ∈ Ieq, qcqpQuadVal (Q i) (c i) (d i) (L *ᵥ y) ≤ 0 := fun i hi ↦ by
          have hr := hy.1 (eI.symm ⟨i, hi⟩)
          rw [hquad_L] at hr
          simpa [d', eI.apply_symm_apply] using hr
        have hLyA : A *ᵥ (L *ᵥ y) = b := by rw [Matrix.mulVec_mulVec]; exact hy.2
        obtain ⟨s, hs⟩ := hshift_to_K (L *ᵥ y) hLyI hLyA
        have hle := hα_le (L *ᵥ y + s • u) hs
        rw [qcqpQuadVal_add_smul_of_mulVec_eq_zero hQ₀ c₀ 0 hQ0u, hc0u, mul_zero, add_zero] at hle
        rwa [hquad_L]
      obtain ⟨yStar, hyStar⟩ :=
        ih (hpos_L hQ₀) c₀' (fun r ↦ hpos_L (hQ (eI r).1)) c' d' A' b hfeas' hbdd'
      have hxI : ∀ i ∈ Ieq, qcqpQuadVal (Q i) (c i) (d i) (L *ᵥ yStar) ≤ 0 := fun i hi ↦ by
        have hr := hyStar.1.1 (eI.symm ⟨i, hi⟩)
        rw [hquad_L] at hr
        simpa [d', eI.apply_symm_apply] using hr
      have hxA : A *ᵥ (L *ᵥ yStar) = b := by rw [Matrix.mulVec_mulVec]; exact hyStar.1.2
      obtain ⟨sStar, hsStar⟩ := hshift_to_K (L *ᵥ yStar) hxI hxA
      refine ⟨L *ᵥ yStar + sStar • u, hsStar, fun z hz ↦ ?_⟩
      obtain ⟨yz, sz, rfl⟩ := hdecomp z
      have hyz_feas : IsQCQPFeasible Q' c' d' A' b yz := by
        refine ⟨fun r ↦ ?_, ?_⟩
        · rw [hquad_L]
          have h := hz.1 (eI r).1
          rw [qcqpQuadVal_add_smul_of_mulVec_eq_zero (hQ _) (c _) (d _) (hQiu _),
            (Finset.mem_filter.mp (eI r).2).2, mul_zero, add_zero] at h
          exact h
        · have h := hz.2
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAu, smul_zero, add_zero,
            Matrix.mulVec_mulVec] at h
          exact h
      have hopt := hyStar.2 yz hyz_feas
      rw [hquad_L, hquad_L] at hopt
      rw [qcqpQuadVal_add_smul_of_mulVec_eq_zero hQ₀ c₀ 0 hQ0u, hc0u, mul_zero, add_zero,
        qcqpQuadVal_add_smul_of_mulVec_eq_zero hQ₀ c₀ 0 hQ0u, hc0u, mul_zero, add_zero]
      exact hopt
    · -- Bounded subsequence: extract convergent subsequence by compactness
      obtain ⟨R, φ, hφ_mono, hφ_le⟩ := exists_subseq_le_of_not_tendsto_atTop _ hnorm
      have hball : ∀ t, seq (φ t) ∈ Metric.closedBall (0 : Fin (n + 1) → ℝ) R := fun t ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hφ_le t
      obtain ⟨xStar, -, ψ, hψ_mono, hx_lim⟩ :=
        (isCompact_closedBall (0 : Fin (n + 1) → ℝ) R).tendsto_subseq hball
      have hcomp_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
      have hxStar_feas : IsQCQPFeasible Q c d A b xStar := by
        refine ⟨fun i ↦ ?_, ?_⟩
        · exact le_of_tendsto ((continuous_qcqpQuadVal (Q i) (c i) (d i)).continuousAt.tendsto.comp
            hx_lim) (Filter.Eventually.of_forall fun t ↦ (hseq_mem (φ (ψ t))).1 i)
        · have hA_eq : ((fun x ↦ A *ᵥ x) ∘ (fun n ↦ seq (φ n)) ∘ ψ) = fun _ ↦ b :=
            funext fun t ↦ (hseq_mem (φ (ψ t))).2
          exact tendsto_nhds_unique
            ((continuous_mulVec_real A).continuousAt.tendsto.comp hx_lim)
            (hA_eq ▸ tendsto_const_nhds)
      have hxStar_le : qcqpQuadVal Q₀ c₀ 0 xStar ≤ α := by
        have hlim_obj : Filter.Tendsto (fun t ↦ qcqpQuadVal Q₀ c₀ 0 (seq (φ (ψ t))))
            Filter.atTop (𝓝 (qcqpQuadVal Q₀ c₀ 0 xStar)) :=
          (continuous_qcqpQuadVal Q₀ c₀ 0).continuousAt.tendsto.comp hx_lim
        have hlim_rhs : Filter.Tendsto (fun t ↦ α + 1 / (((φ (ψ t) : ℕ) : ℝ) + 1))
            Filter.atTop (𝓝 α) := by
          have h1 : Filter.Tendsto (fun t ↦ 1 / (((φ (ψ t) : ℕ) : ℝ) + 1)) Filter.atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hcomp_mono.tendsto_atTop
          simpa using tendsto_const_nhds.add h1
        exact le_of_tendsto_of_tendsto' hlim_obj hlim_rhs fun t ↦ (hseq_lt (φ (ψ t))).le
      exact ⟨xStar, hxStar_feas, fun y hy ↦ hxStar_le.trans (hα_le y hy)⟩

/-- **QCQP sparsification from feasibility and boundedness below**: every convex QCQP that is
feasible and bounded below on its feasible set attains an optimal solution `x*` with
`vecCard x* ≤ m + k + (Q₀.rank + ∑ i, (Q i).rank)` (via `exists_isQCQPOptimal_of_bddBelow`). -/
theorem exists_isQCQPOptimal_vecCard_le_of_bddBelow {m n k : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀.PosSemidef) (c₀ : Fin n → ℝ)
    {Q : Fin k → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).PosSemidef)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hfeas : ∃ x : Fin n → ℝ, IsQCQPFeasible Q c d A b x)
    (hbdd : BddBelow ((qcqpQuadVal Q₀ c₀ 0) '' {x | IsQCQPFeasible Q c d A b x})) :
    ∃ xStar : Fin n → ℝ, IsQCQPOptimal Q₀ c₀ Q c d A b xStar ∧
      vecCard xStar ≤ m + k + (Q₀.rank + ∑ i : Fin k, (Q i).rank) := by
  obtain ⟨yStar, hyStar_opt⟩ := exists_isQCQPOptimal_of_bddBelow n hQ₀ c₀ hQ c d A b hfeas hbdd
  exact exists_isQCQPOptimal_vecCard_le_of_optimal hQ₀ c₀ hQ c d A b hyStar_opt

/-- **Feasibility-without-attainment counterexample for convex QCQP**: on `Fin 2`, minimizing
`-x₁` subject to the single convex quadratic constraint `x₀² ≤ 0` and `0` linear equality
constraints is convex (`Q₀.PosSemidef`, `Q₁.PosSemidef`) and feasible, yet has unbounded objective
(infimum `-∞`) and attains no optimal solution. -/
theorem qcqp_feasible_not_exists_optimal_counterexample :
    ∃ (Q₀ : Matrix (Fin 2) (Fin 2) ℝ) (c₀ : Fin 2 → ℝ)
      (Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 1 → Fin 2 → ℝ) (d : Fin 1 → ℝ)
      (A : Matrix (Fin 0) (Fin 2) ℝ) (b : Fin 0 → ℝ),
      Q₀.PosSemidef ∧ (∀ i, (Q i).PosSemidef) ∧
      (∃ x : Fin 2 → ℝ, IsQCQPFeasible Q c d A b x) ∧
      ¬ ∃ xStar : Fin 2 → ℝ, IsQCQPOptimal Q₀ c₀ Q c d A b xStar := by
  let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let c₀ : Fin 2 → ℝ := ![0, -1]
  let Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 0]
  let c : Fin 1 → Fin 2 → ℝ := 0
  let d : Fin 1 → ℝ := 0
  let A : Matrix (Fin 0) (Fin 2) ℝ := 0
  let b : Fin 0 → ℝ := 0
  have hQ₀ : Q₀.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ : ∀ i : Fin 1, (Q i).PosSemidef := fun _ ↦ hQ₀
  have hfeas0 : IsQCQPFeasible Q c d A b 0 :=
    ⟨fun _ ↦ by simp [Q, c, d, qcqpQuadVal], by ext r; exact Fin.elim0 r⟩
  refine ⟨Q₀, c₀, Q, c, d, A, b, hQ₀, hQ, ⟨0, hfeas0⟩, ?_⟩
  rintro ⟨xStar, _, hxStar_opt⟩
  let z : Fin 2 → ℝ := ![0, |xStar 1| + 1]
  have hz_feas : IsQCQPFeasible Q c d A b z := by
    refine ⟨fun _ ↦ ?_, by ext r; exact Fin.elim0 r⟩
    simp only [Q, c, d, z, qcqpQuadVal, Pi.zero_apply, dotProduct, Matrix.mulVec_diagonal,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hle := hxStar_opt z hz_feas
  simp only [qcqpQuadVal, Q₀, c₀, z, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hle
  have hsq : 0 ≤ xStar 0 * xStar 0 := mul_self_nonneg (xStar 0)
  have habs : xStar 1 ≤ |xStar 1| := le_abs_self (xStar 1)
  nlinarith

/-- **Tightness of the QCQP sparsity bound**: for every `m n k : ℕ` and rank parameters
`r : Fin (k + 1) → ℕ` satisfying `m + k + ∑ i, r i < n`, there exists a convex QCQP with
`Q₀.rank = r 0`, `(Q i).rank = r i.succ`, and `m` linear equality constraints that attains optimal
value `k - r 0` and whose every optimal solution has cardinality at least `m + k + ∑ i, r i`. -/
theorem qcqpSparsityTightness (m n k : ℕ) (r : Fin (k + 1) → ℕ)
    (hlt : m + k + ∑ i : Fin (k + 1), r i < n) :
    ∃ (Q₀ : Matrix (Fin n) (Fin n) ℝ) (c₀ : Fin n → ℝ)
      (Q : Fin k → Matrix (Fin n) (Fin n) ℝ) (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
      (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
      Q₀.PosSemidef ∧ (∀ i, (Q i).PosSemidef) ∧
      Q₀.rank = r 0 ∧ (∀ i : Fin k, (Q i).rank = r i.succ) ∧
      (∃ xStar : Fin n → ℝ, IsQCQPOptimal Q₀ c₀ Q c d A b xStar) ∧
      ∀ y : Fin n → ℝ, IsQCQPOptimal Q₀ c₀ Q c d A b y →
        m + k + ∑ i : Fin (k + 1), r i ≤ vecCard y := by
  let s : Fin (k + 2) → ℕ := fun p ↦
    ∑ j : Fin (k + 1), if j.1 < p.1 then r j + (if j.1 = 0 then 0 else 1) else 0
  have hs_zero : s 0 = 0 := by simp [s]
  have hs_one : s 1 = r 0 := by
    simp only [s, Fin.val_one]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      have hj_ne : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have hj_pos : ¬ j.1 < 1 := by omega
      simp [hj_pos]
    · intro hm; exact (hm (Finset.mem_univ 0)).elim
  have hs_succ : ∀ i : Fin k, s i.succ.succ = s i.succ.castSucc + (r i.succ + 1) := fun i ↦ by
    simp only [s, Fin.val_succ, Fin.val_castSucc]
    rw [show r i.succ + 1 = ∑ j : Fin (k + 1), if j = i.succ then r j + (if j.1 = 0 then 0 else 1)
        else 0 from by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : j = i.succ
    · subst hij; simp
    · have h1 : j.1 < i.1 + 1 + 1 ↔ j.1 < i.1 + 1 := by
        have hne : j.1 ≠ i.1 + 1 := fun h ↦ hij (Fin.ext h)
        omega
      simp [hij, h1]
  have hs_mono : Monotone s := fun a b hab ↦ Finset.sum_le_sum fun j _ ↦ by
    split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | omega
  have hs_last : s (Fin.last (k + 1)) = k + ∑ i : Fin (k + 1), r i := by
    simp only [s, Fin.val_last]
    have hlt_all : ∀ j : Fin (k + 1), j.1 < k + 1 := fun j ↦ j.2
    simp only [hlt_all, ↓reduceIte, Finset.sum_add_distrib]
    have hsum_ind : (∑ j : Fin (k + 1), if j.1 = 0 then 0 else 1) = k := by
      rw [Fin.sum_univ_succ]
      simp
    rw [hsum_ind]
    omega
  have hs_total : s (Fin.last (k + 1)) + m = m + k + ∑ i : Fin (k + 1), r i := by
    rw [hs_last]; omega
  let diagMask (i : Fin (k + 1)) : Fin n → ℝ := fun idx ↦
    if s i.castSucc ≤ idx.1 ∧ idx.1 < s i.castSucc + r i then 1 else 0
  let Qall (i : Fin (k + 1)) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (diagMask i)
  let Q₀ := Qall 0
  let Q : Fin k → Matrix (Fin n) (Fin n) ℝ := fun i ↦ Qall i.succ
  let c₀ : Fin n → ℝ := fun idx ↦
    (if idx.1 < r 0 then -2 else 0) +
      ∑ i : Fin k, (if idx.1 = s i.succ.castSucc + r i.succ then 1 else 0)
  let c : Fin k → Fin n → ℝ := fun i idx ↦
    (if idx.1 = s i.succ.castSucc + r i.succ then -1 else 0) +
      (if s i.succ.castSucc ≤ idx.1 ∧ idx.1 < s i.succ.castSucc + r i.succ then -2 else 0)
  let d : Fin k → ℝ := fun i ↦ (r i.succ : ℝ) + 1
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun row idx ↦
    if idx.1 = s (Fin.last (k + 1)) + row.1 then 1 else 0
  let b : Fin m → ℝ := fun _ ↦ 1
  have hQall_psd : ∀ i : Fin (k + 1), (Qall i).PosSemidef := fun i ↦
    Matrix.PosSemidef.diagonal fun a ↦ by dsimp only [diagMask]; split_ifs <;> norm_num
  have hsi_lt : ∀ i : Fin (k + 1), s i.castSucc + r i ≤ s (Fin.last (k + 1)) := fun i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [Fin.castSucc_zero, hs_zero, zero_add, ← hs_one]
      exact hs_mono (Fin.le_last (1 : Fin (k + 2)))
    · have h1 : s j.succ.castSucc + r j.succ ≤ s j.succ.succ := by rw [hs_succ j]; omega
      exact h1.trans (hs_mono (Fin.le_last _))
  have hslot_lt : ∀ i : Fin k, s i.succ.castSucc + r i.succ < s (Fin.last (k + 1)) := fun i ↦ by
    have h1 : s i.succ.castSucc + r i.succ < s i.succ.succ := by rw [hs_succ i]; omega
    exact lt_of_lt_of_le h1 (hs_mono (Fin.le_last _))
  have hQall_rank : ∀ i : Fin (k + 1), (Qall i).rank = r i := fun i ↦ by
    classical
    dsimp only [Qall]
    rw [Matrix.rank_diagonal]
    have hsi : s i.castSucc + r i ≤ n := (hsi_lt i).trans (by rw [hs_last]; omega)
    have hcard_eq : Fintype.card {idx : Fin n // diagMask i idx ≠ 0} =
        (Finset.Ico (s i.castSucc) (s i.castSucc + r i)).card := by
      refine (Fintype.card_of_bijective
        (f := fun x : {idx : Fin n // diagMask i idx ≠ 0} ↦
          (⟨x.1.1, Finset.mem_Ico.mpr (by
            have hx := x.2
            dsimp only [diagMask] at hx
            split_ifs at hx with h
            · exact h
            · exact (hx rfl).elim)⟩ : Finset.Ico (s i.castSucc) (s i.castSucc + r i)))
        ⟨fun x y hxy ↦ Subtype.ext (Fin.ext (congrArg Subtype.val hxy)), fun y ↦ by
          have hy_mem := Finset.mem_Ico.mp y.2
          have hy_lt : y.1 < n := lt_of_lt_of_le hy_mem.2 hsi
          refine ⟨⟨⟨y.1, hy_lt⟩, ?_⟩, rfl⟩
          dsimp only [diagMask]
          split_ifs
          · exact one_ne_zero
          · contradiction⟩).trans (Fintype.card_coe _)
    rw [hcard_eq, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hAx_eq : ∀ (x : Fin n → ℝ) (row : Fin m),
      (A *ᵥ x) row = x ⟨s (Fin.last (k + 1)) + row.1, by
        have h1 := row.2; rw [hs_last]; omega⟩ := fun x row ↦ by
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨s (Fin.last (k + 1)) + row.1, by rw [hs_last]; omega⟩]
    · simp
    · intro idx _ hne
      have hne_val : idx.1 ≠ s (Fin.last (k + 1)) + row.1 := fun h ↦ hne (Fin.ext h)
      simp [hne_val]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hQall_quad : ∀ (i : Fin (k + 1)) (z : Fin n → ℝ),
      z ⬝ᵥ (Qall i *ᵥ z) =
        ∑ idx : Fin n, if s i.castSucc ≤ idx.1 ∧ idx.1 < s i.castSucc + r i then z idx ^ 2
          else 0 := fun i z ↦ by
    simp only [Qall, Matrix.mulVec_diagonal, dotProduct, diagMask]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs <;> ring
  have hci_quad : ∀ (i : Fin k) (z : Fin n → ℝ),
      qcqpQuadVal (Q i) (c i) (d i) z =
        (∑ idx : Fin n, if s i.succ.castSucc ≤ idx.1 ∧ idx.1 < s i.succ.castSucc + r i.succ then
          (z idx - 1) ^ 2 else 0) +
          (1 - z ⟨s i.succ.castSucc + r i.succ, by
            have := hslot_lt i; rw [hs_last] at this; omega⟩) := fun i z ↦ by
    have hp_lt : s i.succ.castSucc + r i.succ < n := by
      have := hslot_lt i; rw [hs_last] at this; omega
    have hri_lt : s i.succ.castSucc + r i.succ ≤ n := le_of_lt hp_lt
    have hcard_ico : (Finset.univ.filter fun idx : Fin n ↦
        s i.succ.castSucc ≤ idx.1 ∧ idx.1 < s i.succ.castSucc + r i.succ).card = r i.succ := by
      have hbi : (Finset.univ.filter fun idx : Fin n ↦
          s i.succ.castSucc ≤ idx.1 ∧ idx.1 < s i.succ.castSucc + r i.succ).card =
          (Finset.Ico (s i.succ.castSucc) (s i.succ.castSucc + r i.succ)).card := by
        refine Finset.card_bij (fun idx _ ↦ idx.1)
          (fun idx hidx ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hidx).2)
          (fun a _ b _ hab ↦ Fin.ext hab)
          (fun u hu ↦ ⟨⟨u, lt_of_lt_of_le (Finset.mem_Ico.mp hu).2 hri_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hu⟩, rfl⟩)
      rw [hbi, Nat.card_Ico, Nat.add_sub_cancel_left]
    have hsum_one : (∑ idx : Fin n,
        if s i.succ.castSucc ≤ idx.1 ∧ idx.1 < s i.succ.castSucc + r i.succ then (1 : ℝ) else 0) =
        (r i.succ : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
        mul_one, hcard_ico]
    have hdot_c : c i ⬝ᵥ z =
        -z ⟨s i.succ.castSucc + r i.succ, hp_lt⟩ +
          ∑ idx : Fin n, if s i.succ.castSucc ≤ idx.1 ∧ idx.1 < s i.succ.castSucc + r i.succ then
            (-2 : ℝ) * z idx else 0 := by
      simp only [c, dotProduct, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single ⟨s i.succ.castSucc + r i.succ, hp_lt⟩]
        · simp
        · intro idx _ hne
          have hne' : idx.1 ≠ s i.succ.castSucc + r i.succ := fun h ↦ hne (Fin.ext h)
          split_ifs
          · contradiction
          · ring
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · refine Finset.sum_congr rfl fun idx _ ↦ ?_
        split_ifs <;> ring
    simp only [qcqpQuadVal, Q, hQall_quad i.succ z, hdot_c, d]
    have hcomb : (∑ idx : Fin n,
        if s i.succ.castSucc ≤ idx.1 ∧ idx.1 < s i.succ.castSucc + r i.succ then (z idx - 1) ^ 2
        else 0) =
        (∑ idx : Fin n,
          if s i.succ.castSucc ≤ idx.1 ∧ idx.1 < s i.succ.castSucc + r i.succ then z idx ^ 2
          else 0) +
        (∑ idx : Fin n,
          if s i.succ.castSucc ≤ idx.1 ∧ idx.1 < s i.succ.castSucc + r i.succ then
            (-2 : ℝ) * z idx else 0) +
        (∑ idx : Fin n,
          if s i.succ.castSucc ≤ idx.1 ∧ idx.1 < s i.succ.castSucc + r i.succ then (1 : ℝ)
          else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      split_ifs <;> ring
    rw [hcomb, hsum_one]
    ring
  have hobj_eq : ∀ z : Fin n → ℝ,
      qcqpQuadVal Q₀ c₀ 0 z =
        ((∑ idx : Fin n, if idx.1 < r 0 then (z idx - 1) ^ 2 else 0) - (r 0 : ℝ)) +
          ∑ i : Fin k, z ⟨s i.succ.castSucc + r i.succ, by
            have := hslot_lt i; rw [hs_last] at this; omega⟩ := fun z ↦ by
    have hr0_le : r 0 ≤ n := by
      have := hsi_lt 0
      rw [Fin.castSucc_zero, hs_zero, zero_add, hs_last] at this
      omega
    have hcard_r0 : (Finset.univ.filter fun idx : Fin n ↦ idx.1 < r 0).card = r 0 := by
      have hbi : (Finset.univ.filter fun idx : Fin n ↦ idx.1 < r 0).card =
          (Finset.range (r 0)).card := by
        refine Finset.card_bij (fun idx _ ↦ idx.1)
          (fun idx hidx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hidx).2)
          (fun a _ b _ hab ↦ Fin.ext hab)
          (fun u hu ↦ ⟨⟨u, lt_of_lt_of_le (Finset.mem_range.mp hu) hr0_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hu⟩, rfl⟩)
      rw [hbi, Finset.card_range]
    have hsum_one0 : (∑ idx : Fin n, if idx.1 < r 0 then (1 : ℝ) else 0) = (r 0 : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
        mul_one, hcard_r0]
    have hq0_quad : z ⬝ᵥ (Q₀ *ᵥ z) =
        ∑ idx : Fin n, if idx.1 < r 0 then z idx ^ 2 else 0 := by
      simp only [Q₀, hQall_quad 0 z, Fin.castSucc_zero, hs_zero, zero_le, true_and, zero_add]
    have hc0_dot : c₀ ⬝ᵥ z =
        (∑ idx : Fin n, if idx.1 < r 0 then (-2 : ℝ) * z idx else 0) +
          ∑ i : Fin k, z ⟨s i.succ.castSucc + r i.succ, by
            have := hslot_lt i; rw [hs_last] at this; omega⟩ := by
      simp only [c₀, dotProduct, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun idx _ ↦ ?_
        split_ifs <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hp_lt : s i.succ.castSucc + r i.succ < n := by
          have := hslot_lt i; rw [hs_last] at this; omega
        rw [Finset.sum_eq_single ⟨s i.succ.castSucc + r i.succ, hp_lt⟩]
        · simp
        · intro idx _ hne
          have hne' : idx.1 ≠ s i.succ.castSucc + r i.succ := fun h ↦ hne (Fin.ext h)
          split_ifs
          · contradiction
          · ring
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hcomb0 : (∑ idx : Fin n, if idx.1 < r 0 then (z idx - 1) ^ 2 else 0) =
        (∑ idx : Fin n, if idx.1 < r 0 then z idx ^ 2 else 0) +
        (∑ idx : Fin n, if idx.1 < r 0 then (-2 : ℝ) * z idx else 0) +
        (∑ idx : Fin n, if idx.1 < r 0 then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      split_ifs <;> ring
    simp only [qcqpQuadVal, hq0_quad, hc0_dot, add_zero]
    rw [hcomb0, hsum_one0]
    ring
  have hfeas_lb : ∀ z : Fin n → ℝ, IsQCQPFeasible Q c d A b z →
      (k : ℝ) - (r 0 : ℝ) ≤ qcqpQuadVal Q₀ c₀ 0 z := fun z hz ↦ by
    have hz_slot : ∀ i : Fin k,
        1 ≤ z ⟨s i.succ.castSucc + r i.succ, by
          have := hslot_lt i; rw [hs_last] at this; omega⟩ := fun i ↦ by
      have hqi := hz.1 i
      rw [hci_quad i z] at hqi
      have hsq_nn : 0 ≤ ∑ idx : Fin n,
          if s i.succ.castSucc ≤ idx.1 ∧ idx.1 < s i.succ.castSucc + r i.succ then
            (z idx - 1) ^ 2 else 0 :=
        Finset.sum_nonneg fun idx _ ↦ by split_ifs <;> positivity
      linarith
    rw [hobj_eq z]
    have hsq0_nn : 0 ≤ ∑ idx : Fin n, if idx.1 < r 0 then (z idx - 1) ^ 2 else 0 :=
      Finset.sum_nonneg fun idx _ ↦ by split_ifs <;> positivity
    have hsum_ge : (k : ℝ) ≤ ∑ i : Fin k, z ⟨s i.succ.castSucc + r i.succ, by
        have := hslot_lt i; rw [hs_last] at this; omega⟩ := by
      calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hz_slot i
    linarith
  let xStar : Fin n → ℝ := fun idx ↦ if idx.1 < s (Fin.last (k + 1)) + m then 1 else 0
  have hxStar_feas : IsQCQPFeasible Q c d A b xStar := by
    refine ⟨fun i ↦ ?_, funext fun row ↦ ?_⟩
    · rw [hci_quad i xStar]
      have hsum0 : (∑ idx : Fin n,
          if s i.succ.castSucc ≤ idx.1 ∧ idx.1 < s i.succ.castSucc + r i.succ then
            (xStar idx - 1) ^ 2 else 0) = 0 := Finset.sum_eq_zero fun idx _ ↦ by
        split_ifs with h
        · have hlt_last : idx.1 < s (Fin.last (k + 1)) + m := by
            have := hsi_lt i.succ; omega
          have hx1 : xStar idx = 1 := by dsimp only [xStar]; split_ifs; rfl
          rw [hx1, sub_self]; norm_num
        · rfl
      have hslot1 : xStar ⟨s i.succ.castSucc + r i.succ, by
          have := hslot_lt i; rw [hs_last] at this; omega⟩ = 1 := by
        have hlt_last : s i.succ.castSucc + r i.succ < s (Fin.last (k + 1)) + m := by
          have := hslot_lt i; omega
        dsimp only [xStar]; split_ifs; rfl
      rw [hsum0, hslot1]
      norm_num
    · rw [hAx_eq xStar row]
      have hlt_row : s (Fin.last (k + 1)) + row.1 < s (Fin.last (k + 1)) + m := by
        have := row.2; omega
      dsimp only [xStar]; split_ifs; rfl
  have hxStar_obj : qcqpQuadVal Q₀ c₀ 0 xStar = (k : ℝ) - (r 0 : ℝ) := by
    rw [hobj_eq xStar]
    have hsum0 : (∑ idx : Fin n, if idx.1 < r 0 then (xStar idx - 1) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun idx _ ↦ by
        split_ifs with h
        · have hlt_last : idx.1 < s (Fin.last (k + 1)) + m := by
            have := hsi_lt 0; rw [Fin.castSucc_zero, hs_zero, zero_add] at this; omega
          have hx1 : xStar idx = 1 := by dsimp only [xStar]; split_ifs; rfl
          rw [hx1, sub_self]; norm_num
        · rfl
    have hslot1 : ∀ i : Fin k, xStar ⟨s i.succ.castSucc + r i.succ, by
        have := hslot_lt i; rw [hs_last] at this; omega⟩ = 1 := fun i ↦ by
      have hlt_last : s i.succ.castSucc + r i.succ < s (Fin.last (k + 1)) + m := by
        have := hslot_lt i; omega
      dsimp only [xStar]; split_ifs; rfl
    have hsum_k : (∑ i : Fin k, xStar ⟨s i.succ.castSucc + r i.succ, by
        have := hslot_lt i; rw [hs_last] at this; omega⟩) = (k : ℝ) := by
      calc (∑ i : Fin k, xStar ⟨s i.succ.castSucc + r i.succ, _⟩)
          = ∑ _i : Fin k, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ hslot1 i
        _ = (k : ℝ) := by simp
    rw [hsum0, zero_sub, hsum_k]
    ring
  have hxStar_opt : IsQCQPOptimal Q₀ c₀ Q c d A b xStar :=
    ⟨hxStar_feas, fun z hz ↦ hxStar_obj.symm ▸ hfeas_lb z hz⟩
  refine ⟨Q₀, c₀, Q, c, d, A, b, hQall_psd 0, fun i ↦ hQall_psd i.succ, hQall_rank 0,
    fun i ↦ hQall_rank i.succ, ⟨xStar, hxStar_opt⟩, fun y hy ↦ ?_⟩
  have hy_obj : qcqpQuadVal Q₀ c₀ 0 y = (k : ℝ) - (r 0 : ℝ) :=
    le_antisymm (hxStar_obj ▸ hy.2 xStar hxStar_feas) (hfeas_lb y hy.1)
  have hy_slot_ge : ∀ i : Fin k,
      1 ≤ y ⟨s i.succ.castSucc + r i.succ, by
        have := hslot_lt i; rw [hs_last] at this; omega⟩ := fun i ↦ by
    have hqi := hy.1.1 i
    rw [hci_quad i y] at hqi
    have hsq_nn : 0 ≤ ∑ idx : Fin n,
        if s i.succ.castSucc ≤ idx.1 ∧ idx.1 < s i.succ.castSucc + r i.succ then
          (y idx - 1) ^ 2 else 0 :=
      Finset.sum_nonneg fun idx _ ↦ by split_ifs <;> positivity
    linarith
  have hy_sum_slot : (∑ i : Fin k, y ⟨s i.succ.castSucc + r i.succ, by
      have := hslot_lt i; rw [hs_last] at this; omega⟩) = (k : ℝ) := by
    have hge : (k : ℝ) ≤ ∑ i : Fin k, y ⟨s i.succ.castSucc + r i.succ, by
        have := hslot_lt i; rw [hs_last] at this; omega⟩ := by
      calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hy_slot_ge i
    have hsq0_nn : 0 ≤ ∑ idx : Fin n, if idx.1 < r 0 then (y idx - 1) ^ 2 else 0 :=
      Finset.sum_nonneg fun idx _ ↦ by split_ifs <;> positivity
    rw [hobj_eq y] at hy_obj
    linarith
  have hy_slot_eq : ∀ i : Fin k,
      y ⟨s i.succ.castSucc + r i.succ, by
        have := hslot_lt i; rw [hs_last] at this; omega⟩ = 1 := fun i ↦ by
    have h0 : ∑ j : Fin k, (y ⟨s j.succ.castSucc + r j.succ, by
        have := hslot_lt j; rw [hs_last] at this; omega⟩ - 1) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        hy_sum_slot, sub_self]
    have hall := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hy_slot_ge j)) |>.mp
      h0 i (Finset.mem_univ i)
    linarith
  have hy_sq0_zero : (∑ idx : Fin n, if idx.1 < r 0 then (y idx - 1) ^ 2 else 0) = 0 := by
    rw [hobj_eq y, hy_sum_slot] at hy_obj
    linarith
  have hy_eq_one : ∀ (u : ℕ) (hu : u < s (Fin.last (k + 1)) + m),
      y ⟨u, by rw [hs_last] at hu; omega⟩ = 1 := by
    intro u hu
    rcases lt_or_ge u (s (Fin.last (k + 1))) with hu_pre | hu_tail
    · rcases lt_or_ge u (r 0) with hu0 | hu_ge0
      · have hterm := Finset.sum_eq_zero_iff_of_nonneg (fun (idx : Fin n) _ ↦ by
            split_ifs <;> positivity) |>.mp hy_sq0_zero
            ⟨u, by rw [hs_last] at hu; omega⟩ (Finset.mem_univ _)
        simp only [hu0, ↓reduceIte] at hterm
        linarith [sq_eq_zero_iff.mp hterm]
      · have hfind : ∀ N : ℕ, (hN : 1 ≤ N) → (hNk : N ≤ k + 1) →
            u < s ⟨N, by omega⟩ →
            ∃ i : Fin k, s i.succ.castSucc ≤ u ∧ u < s i.succ.succ := by
          intro N
          induction N with
          | zero => intro h1; omega
          | succ N' ih =>
            intro _ hNk hltN
            rcases eq_or_lt_of_le (Nat.zero_le N') with rfl | hpos
            · rw [show (⟨1, by omega⟩ : Fin (k + 2)) = 1 from rfl, hs_one] at hltN
              omega
            · by_cases hprev : u < s ⟨N', by omega⟩
              · exact ih hpos (by omega) hprev
              · refine ⟨⟨N' - 1, by omega⟩, ?_, ?_⟩
                · simpa [Fin.succ, Fin.castSucc, show N' - 1 + 1 = N' by omega] using
                    not_lt.mp hprev
                · simpa [Fin.succ, show N' - 1 + 1 + 1 = N' + 1 by omega] using hltN
        obtain ⟨i, hi_lo, hi_hi⟩ := hfind (k + 1) (Nat.succ_pos k) le_rfl
          (by simpa [Fin.last] using hu_pre)
        have hi_hi' : u < s i.succ.castSucc + r i.succ + 1 := by
          rw [hs_succ i] at hi_hi; omega
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi_hi') with hu_eq | hu_lt
        · have := hy_slot_eq i
          simpa [hu_eq] using this
        · have hqi := hy.1.1 i
          rw [hci_quad i y, hy_slot_eq i, sub_self, add_zero] at hqi
          have hsum_i : (∑ idx : Fin n,
              if s i.succ.castSucc ≤ idx.1 ∧ idx.1 < s i.succ.castSucc + r i.succ then
                (y idx - 1) ^ 2 else 0) = 0 :=
            le_antisymm hqi (Finset.sum_nonneg fun idx _ ↦ by split_ifs <;> positivity)
          have hterm := Finset.sum_eq_zero_iff_of_nonneg (fun (idx : Fin n) _ ↦ by
              split_ifs <;> positivity) |>.mp hsum_i
              ⟨u, by rw [hs_last] at hu; omega⟩ (Finset.mem_univ _)
          simp only [hi_lo, hu_lt, and_self, ↓reduceIte] at hterm
          linarith [sq_eq_zero_iff.mp hterm]
    · let row : Fin m := ⟨u - s (Fin.last (k + 1)), by omega⟩
      have hrow := congrFun hy.1.2 row
      rw [hAx_eq y row] at hrow
      have hidx_eq : s (Fin.last (k + 1)) + row.1 = u := by simp [row]; omega
      simpa [b, hidx_eq] using hrow
  have hsub : (Finset.univ.filter fun idx : Fin n ↦ idx.1 < s (Fin.last (k + 1)) + m) ⊆
      Finset.univ.filter fun idx : Fin n ↦ y idx ≠ 0 := by
    intro idx hidx
    have hlt_u : idx.1 < s (Fin.last (k + 1)) + m := (Finset.mem_filter.mp hidx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ idx, ?_⟩
    have h1 := hy_eq_one idx.1 hlt_u
    rw [show (⟨idx.1, _⟩ : Fin n) = idx from Fin.ext rfl] at h1
    rw [h1]
    exact one_ne_zero
  have hcard_range : (Finset.univ.filter fun idx : Fin n ↦ idx.1 < s (Fin.last (k + 1)) + m).card =
      s (Fin.last (k + 1)) + m := by
    have hbi : (Finset.univ.filter fun idx : Fin n ↦ idx.1 < s (Fin.last (k + 1)) + m).card =
        (Finset.range (s (Fin.last (k + 1)) + m)).card := by
      refine Finset.card_bij (fun idx _ ↦ idx.1)
        (fun idx hidx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hidx).2)
        (fun a _ b _ hab ↦ Fin.ext hab)
        (fun u hu ↦ ⟨⟨u, by
          have := Finset.mem_range.mp hu
          rw [hs_last] at this
          omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hu⟩, rfl⟩)
    rw [hbi, Finset.card_range]
  calc m + k + ∑ i : Fin (k + 1), r i
      = s (Fin.last (k + 1)) + m := hs_total.symm
    _ = (Finset.univ.filter fun idx : Fin n ↦ idx.1 < s (Fin.last (k + 1)) + m).card :=
          hcard_range.symm
    _ ≤ vecCard y := by simpa [vecCard_def] using Finset.card_le_card hsub

end Papers.arxiv_2207_11299
