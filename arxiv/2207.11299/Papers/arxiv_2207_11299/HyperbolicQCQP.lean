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

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2207_11299.HyperbolicSOCPComplexity
public import Papers.arxiv_2207_11299.QCQPSparsity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rank-Constrained Quadratically Constrained Quadratic Programming (Section 4.2)

Formalizes Section 4.2 of Zhen Dai and Lek-Heng Lim, *"Rank-Constrained Hyperbolic Programming"*
(`arXiv:2207.11299`):

- **Section 4.2.1**: epigraph SOCP translation of convex QCQP, proof that both sides of the
  converted SOCP constraint never vanish simultaneously (`e(x) = 0`), hyperbolic rank
  `qcqpRank x = 2k + 1 - s(x)` (`k + 1 ≤ qcqpRank x`), and **Theorem 4.3** (`qcqp:sp:def2`):
  rank reduction yielding an optimal solution `x*` with
  `qcqpRank x* + ⌈n / (max(m - 1, rank Q₀, ..., rank Q_k) + 1)⌉ ≤ 2k + 3` from any optimal
  solution (`exists_isQCQPOptimal_qcqpRank_le_of_optimal`) and from feasibility plus boundedness
  below (`exists_isQCQPOptimal_qcqpRank_le_of_bddBelow` via `exists_isQCQPOptimal_of_bddBelow`).
- **Section 4.2.2, Theorem 4.4**: $\mathrm{NP}$-hardness of rank-constrained QCQP with rank bound
  `rank(x) ≤ k + s` for every constant `s ≥ 1`, via polynomial-time many-one reduction from
  `SimpleMaxCut` using `canonicalPSDBasis` and `s - 1` strictly-inactive padding constraints
  `y_p^2 ≤ 2` (`y_p = 1`).

## Main declarations

- `Papers.arxiv_2207_11299.qcqpActiveCount`,
  `Papers.arxiv_2207_11299.qcqpRank`,
  `Papers.arxiv_2207_11299.le_qcqpRank`,
  `Papers.arxiv_2207_11299.IsRankQCQPFeasible`,
  `Papers.arxiv_2207_11299.IsRankQCQPOptimal`.
- `Papers.arxiv_2207_11299.exists_rank_factor_of_posSemidef`,
  `Papers.arxiv_2207_11299.qcqp_le_zero_iff_socp`,
  `Papers.arxiv_2207_11299.qcqp_socp_not_both_zero`.
- `Papers.arxiv_2207_11299.exists_isQCQPOptimal_qcqpRank_le_of_optimal`,
  `Papers.arxiv_2207_11299.exists_isQCQPOptimal_qcqpRank_le_of_bddBelow` (Theorem 4.3).
- `Papers.arxiv_2207_11299.RatQCQPConstraint`,
  `Papers.arxiv_2207_11299.RatRankQCQPInstance`,
  `Papers.arxiv_2207_11299.ratRankQCQPLanguage`,
  `Papers.arxiv_2207_11299.rankQCQP_npHard` (Theorem 4.4),
  `Papers.arxiv_2207_11299.hyperbolicQCQP_nondegenerate_witness`.

## Source correspondence

- `main.tex` (Section 4.2, lines 1463–1618).
-/

@[expose] public section

namespace Papers.arxiv_2207_11299

open Matrix Turing.MultiTapeTM
open scoped BigOperators Topology

/-! ### QCQP hyperbolic rank and epigraph SOCP translation (Section 4.2.1) -/

/-- Number `s(x)` of quadratic inequality constraints satisfied with equality. -/
noncomputable def qcqpActiveCount {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (x : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ qcqpQuadVal (Q i) (c i) (d i) x = 0).card

/-- Explicit filter-cardinality formula for `qcqpActiveCount`. -/
theorem qcqpActiveCount_apply {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (x : Fin n → ℝ) :
    qcqpActiveCount Q c d x =
      (Finset.univ.filter fun i : Fin k ↦ qcqpQuadVal (Q i) (c i) (d i) x = 0).card := rfl

/-- Hyperbolic rank of `x` for a convex QCQP with `k` quadratic inequality constraints:
`rank(x) = 2k + 1 - s(x)` (from its epigraph SOCP with `k + 1` constraints and `e = 0`). -/
noncomputable def qcqpRank {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (x : Fin n → ℝ) : ℕ :=
  2 * k + 1 - qcqpActiveCount Q c d x

theorem le_qcqpRank {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (x : Fin n → ℝ) :
    k + 1 ≤ qcqpRank Q c d x := by
  have hs : qcqpActiveCount Q c d x ≤ k := by
    rw [qcqpActiveCount_apply]
    simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin k)))
  dsimp only [qcqpRank]; omega

/-- Feasibility of a rank-constrained convex QCQP. -/
def IsRankQCQPFeasible {m n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (r : ℕ) (x : Fin n → ℝ) : Prop :=
  IsQCQPFeasible Q c d A b x ∧ qcqpRank Q c d x ≤ r

/-- Optimality for a rank-constrained convex QCQP. -/
def IsRankQCQPOptimal {m n k : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℝ) (c₀ : Fin n → ℝ)
    (Q : Fin k → Matrix (Fin n) (Fin n) ℝ) (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (r : ℕ) (x : Fin n → ℝ) : Prop :=
  IsRankQCQPFeasible Q c d A b r x ∧
    ∀ y : Fin n → ℝ, IsRankQCQPFeasible Q c d A b r y →
      qcqpQuadVal Q₀ c₀ 0 x ≤ qcqpQuadVal Q₀ c₀ 0 y

/-- Rank-exact Cholesky/spectral factorization: every real PSD matrix `Q : Matrix (Fin n) (Fin n) ℝ`
factors as `Pᵀ * P` for `P : Matrix (Fin Q.rank) (Fin n) ℝ` with `ker P = ker Q`. -/
theorem exists_rank_factor_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) :
    ∃ P : Matrix (Fin Q.rank) (Fin n) ℝ, Pᵀ * P = Q ∧ ∀ v : Fin n → ℝ, P *ᵥ v = 0 ↔ Q *ᵥ v = 0 := by
  classical
  let hH := hQ.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let eig : Fin n → ℝ := hH.eigenvalues
  have hspec : Q = U * Matrix.diagonal eig * Uᵀ := by
    simpa [U, eig, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_mul_star_self hH.eigenvectorUnitary)
  have hUt_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
  have hU_unit : IsUnit U := ⟨⟨U, Uᵀ, hU_mul, hUt_mul⟩, rfl⟩
  have hUt_unit : IsUnit Uᵀ := ⟨⟨Uᵀ, U, hUt_mul, hU_mul⟩, rfl⟩
  have hrank_diag : (Matrix.diagonal eig).rank = Q.rank := by
    rw [hspec,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hUt_unit),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_unit)]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ eig i ≠ 0
  have hScard : S.card = Q.rank := by
    rw [← hrank_diag, Matrix.rank_diagonal]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i ↦ eig i ≠ 0)
    have hne : S.card = Fintype.card {i : Fin n // eig i ≠ 0} := (Fintype.card_subtype _).symm
    have hzero : (Finset.univ.filter fun i : Fin n ↦ ¬ eig i ≠ 0).card =
        Fintype.card {i : Fin n // eig i = 0} := by
      rw [Fintype.card_subtype]; congr 1; ext i; simp
    have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
    omega
  let e : Fin Q.rank ≃ S := (S.equivFinOfCardEq hScard).symm
  let P : Matrix (Fin Q.rank) (Fin n) ℝ := Matrix.of fun r j ↦ Real.sqrt (eig (e r).1) * U j (e r).1
  have hP : Pᵀ * P = Q := by
    conv_rhs => rw [hspec]
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero]
    have hsum_S :
        (∑ r : Fin Q.rank, Real.sqrt (eig (e r).1) * U a (e r).1 *
          (Real.sqrt (eig (e r).1) * U b (e r).1)) =
        ∑ i ∈ S, eig i * (U a i * U b i) := by
      refine Finset.sum_bij (fun (r : Fin Q.rank) _ ↦ (e r).1) ?_ ?_ ?_ ?_
      · intro r _; exact (e r).2
      · intro r₁ _ r₂ _ h; exact e.injective (Subtype.ext h)
      · intro i hi; exact ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩
      · intro r _
        have hnn : 0 ≤ eig (e r).1 := Matrix.PosSemidef.eigenvalues_nonneg hQ (e r).1
        have hsq : Real.sqrt (eig (e r).1) * Real.sqrt (eig (e r).1) = eig (e r).1 :=
          Real.mul_self_sqrt hnn
        calc Real.sqrt (eig (e r).1) * U a (e r).1 * (Real.sqrt (eig (e r).1) * U b (e r).1)
            = (Real.sqrt (eig (e r).1) * Real.sqrt (eig (e r).1)) *
                (U a (e r).1 * U b (e r).1) := by ring
          _ = eig (e r).1 * (U a (e r).1 * U b (e r).1) := by rw [hsq]
    rw [hsum_S]
    have hsum_all : (∑ i ∈ S, eig i * (U a i * U b i)) = ∑ i : Fin n, eig i * (U a i * U b i) := by
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
      have he0 : eig i = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [he0]
    rw [hsum_all]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  refine ⟨P, hP, fun v ↦ ?_⟩
  constructor
  · intro hPv; rw [← hP, ← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_zero]
  · intro hQv
    have hdot : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = 0 := by
      have hquad_eq : v ⬝ᵥ ((Pᵀ * P) *ᵥ v) = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [← hquad_eq, hP, hQv, dotProduct_zero]
    ext r
    have hsq : (P *ᵥ v) r ^ 2 = 0 := by
      have hge : ∀ i : Fin Q.rank, 0 ≤ (P *ᵥ v) i * (P *ᵥ v) i := fun i ↦ mul_self_nonneg _
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hge i).mp hdot r (Finset.mem_univ r)
      simpa [sq] using this
    exact sq_eq_zero_iff.mp hsq

/-- Exact equivalence of a convex quadratic inequality with its SOCP representation
(Eq. `hp:qcqp:eq:3`). -/
theorem qcqp_le_zero_iff_socp {r n : ℕ} (P : Matrix (Fin r) (Fin n) ℝ) (c : Fin n → ℝ) (d : ℝ)
    (x : Fin n → ℝ) :
    (x ⬝ᵥ ((Pᵀ * P) *ᵥ x) + c ⬝ᵥ x + d ≤ 0 ↔
      ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (P *ᵥ x) (1 / 4 + c ⬝ᵥ x + d))‖ ≤
        1 / 4 - c ⬝ᵥ x - d) ∧
    (x ⬝ᵥ ((Pᵀ * P) *ᵥ x) + c ⬝ᵥ x + d = 0 ↔
      ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (P *ᵥ x) (1 / 4 + c ⬝ᵥ x + d))‖ =
        1 / 4 - c ⬝ᵥ x - d) := by
  have hpx : x ⬝ᵥ ((Pᵀ * P) *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hsq : ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (P *ᵥ x) (1 / 4 + c ⬝ᵥ x + d))‖ ^ 2 =
      (P *ᵥ x) ⬝ᵥ (P *ᵥ x) + (1 / 4 + c ⬝ᵥ x + d) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs]
    simp only [dotProduct, sq]
  have hnorm_nn :
      0 ≤ ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (P *ᵥ x) (1 / 4 + c ⬝ᵥ x + d))‖ :=
    norm_nonneg _
  have hpx_nn : 0 ≤ (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [hpx]
  constructor
  · constructor
    · intro hle
      have hrhs_nn : 0 ≤ 1 / 4 - c ⬝ᵥ x - d := by linarith
      have hsq_le :
          ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (P *ᵥ x) (1 / 4 + c ⬝ᵥ x + d))‖ ^ 2 ≤
            (1 / 4 - c ⬝ᵥ x - d) ^ 2 := by rw [hsq]; nlinarith
      nlinarith
    · intro hle
      have hsq_le :
          ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (P *ᵥ x) (1 / 4 + c ⬝ᵥ x + d))‖ ^ 2 ≤
            (1 / 4 - c ⬝ᵥ x - d) ^ 2 := by
        have hrhs_nn : 0 ≤ 1 / 4 - c ⬝ᵥ x - d := hnorm_nn.trans hle
        nlinarith
      rw [hsq] at hsq_le; linarith
  · constructor
    · intro heq
      have hrhs_nn : 0 ≤ 1 / 4 - c ⬝ᵥ x - d := by linarith
      have hsq_eq :
          ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (P *ᵥ x) (1 / 4 + c ⬝ᵥ x + d))‖ ^ 2 =
            (1 / 4 - c ⬝ᵥ x - d) ^ 2 := by rw [hsq]; linarith
      nlinarith
    · intro heq
      have hsq_eq :
          ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (P *ᵥ x) (1 / 4 + c ⬝ᵥ x + d))‖ ^ 2 =
            (1 / 4 - c ⬝ᵥ x - d) ^ 2 := by rw [heq]
      rw [hsq] at hsq_eq; linarith

/-- Both sides of Eq. `hp:qcqp:eq:3` can never vanish simultaneously, so `e(x) = 0`. -/
theorem qcqp_socp_not_both_zero {r n : ℕ} (P : Matrix (Fin r) (Fin n) ℝ) (c : Fin n → ℝ) (d : ℝ)
    (x : Fin n → ℝ) :
    ¬ (‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (P *ᵥ x) (1 / 4 + c ⬝ᵥ x + d))‖ = 0 ∧
      1 / 4 - c ⬝ᵥ x - d = 0) := by
  rintro ⟨h0, h1⟩
  have hsq : ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (P *ᵥ x) (1 / 4 + c ⬝ᵥ x + d))‖ ^ 2 =
      (P *ᵥ x) ⬝ᵥ (P *ᵥ x) + (1 / 4 + c ⬝ᵥ x + d) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs]
    simp only [dotProduct, sq]
  have hpx_nn : 0 ≤ (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [h0] at hsq
  nlinarith

/-! ### Theorem 4.3 (`qcqp:sp:def2`): QCQP rank reduction -/

/-- **Theorem 4.3 (`qcqp:sp:def2`, optimal-solution form)**: every optimal solution to a convex
QCQP satisfying the trivial joint-kernel condition $\bigcap_{i=0}^{k+1} \ker B_i = \{0\}$ can be
reduced to an optimal solution `xStar` with
`qcqpRank xStar + ⌈n / (max(m - 1, rank Q₀, ..., rank Q_k) + 1)⌉ ≤ 2k + 3`. -/
theorem exists_isQCQPOptimal_qcqpRank_le_of_optimal {m n k : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (c₀ : Fin n → ℝ)
    (Q : Fin k → Matrix (Fin n) (Fin n) ℝ) (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hQ₀ : Q₀.PosSemidef) (hQ : ∀ i : Fin k, (Q i).PosSemidef)
    {x₀ : Fin n → ℝ} (hx₀ : IsQCQPOptimal Q₀ c₀ Q c d A b x₀)
    (hker : ∀ v : Fin n → ℝ, A *ᵥ v = 0 → (Q₀ *ᵥ v = 0 ∧ c₀ ⬝ᵥ v = 0) →
      (∀ i : Fin k, Q i *ᵥ v = 0 ∧ c i ⬝ᵥ v = 0) → v = 0) :
    let m' := max (m - 1) (max Q₀.rank (Finset.univ.sup fun i : Fin k ↦ (Q i).rank))
    ∃ xStar : Fin n → ℝ, IsQCQPOptimal Q₀ c₀ Q c d A b xStar ∧
      qcqpRank Q c d xStar + (n + m') / (m' + 1) ≤ 2 * k + 3 := by
  classical
  dsimp only
  set m' := max (m - 1) (max Q₀.rank (Finset.univ.sup fun i : Fin k ↦ (Q i).rank))
  let T : ℕ := (n + m') / (m' + 1) - 1
  -- Uniform `Fin (k + 1)` indexing: `0` is the epigraph objective `Q₀ x + c₀ᵀ x - f(x₀) ≤ 0`,
  -- and `i.succ` is the `i`-th quadratic constraint `Q_i x + c_iᵀ x + d_i ≤ 0`.
  let Qall : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ := Fin.cons Q₀ Q
  let call : Fin (k + 1) → Fin n → ℝ := Fin.cons c₀ c
  let dall : Fin (k + 1) → ℝ := Fin.cons (-(qcqpQuadVal Q₀ c₀ 0 x₀)) d
  have hQall : ∀ i : Fin (k + 1), (Qall i).PosSemidef := fun i ↦
    Fin.cases hQ₀ hQ i
  have hstep : ∀ (t : ℕ), t ≤ T →
      ∃ (x : Fin n → ℝ) (S : Finset (Fin (k + 1))),
        IsQCQPOptimal Q₀ c₀ Q c d A b x ∧ S.card = t ∧
        ∀ j ∈ S, qcqpQuadVal (Qall j) (call j) (dall j) x = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨x₀, ∅, hx₀, Finset.card_empty, fun j hj ↦ by simp at hj⟩
    | succ t ih =>
      intro ht
      obtain ⟨x, S, hx, hScard, hSact⟩ := ih (Nat.le_of_succ_le ht)
      have hdim_lt : m + ∑ j ∈ S, ((Qall j).rank + 1) < n := by
        have hm_le : m ≤ m' + 1 := by
          have : m - 1 ≤ m' := le_max_left _ _; omega
        have hr_le : ∀ j ∈ S, (Qall j).rank ≤ m' := fun j _ ↦ by
          cases j using Fin.cases with
          | zero => exact (le_max_left _ _).trans (le_max_right _ _)
          | succ i =>
            have hsup : (Q i).rank ≤ Finset.univ.sup fun j : Fin k ↦ (Q j).rank :=
              Finset.le_sup (f := fun j : Fin k ↦ (Q j).rank) (Finset.mem_univ i)
            exact (hsup.trans (le_max_right _ _)).trans (le_max_right _ _)
        have hsum_le : ∑ j ∈ S, ((Qall j).rank + 1) ≤ S.card * (m' + 1) := by
          calc ∑ j ∈ S, ((Qall j).rank + 1) ≤ ∑ _j ∈ S, (m' + 1) :=
                Finset.sum_le_sum fun j hj ↦ Nat.add_le_add_right (hr_le j hj) 1
            _ = S.card * (m' + 1) := by simp
        have hbound : (t + 1) * (m' + 1) < n := by
          have h1 : t + 1 ≤ (n + m') / (m' + 1) - 1 := ht
          have hpos : 0 < (n + m') / (m' + 1) := by omega
          have h2 : (t + 2) * (m' + 1) ≤ n + m' := by
            have hle : t + 2 ≤ (n + m') / (m' + 1) := by omega
            exact (Nat.mul_le_mul_right (m' + 1) hle).trans (Nat.div_mul_le_self _ _)
          have h3 : (t + 2) * (m' + 1) = (t + 1) * (m' + 1) + m' + 1 := by ring
          omega
        rw [hScard] at hsum_le
        have : (t + 1) * (m' + 1) = t * (m' + 1) + (m' + 1) := by ring
        omega
      -- Factor each `Qall j` as `P_jᵀ * P_j` with `P_j` of size `(Qall j).rank × n`.
      let Pall : ∀ j : Fin (k + 1), Matrix (Fin (Qall j).rank) (Fin n) ℝ :=
        fun j ↦ Classical.choose (exists_rank_factor_of_posSemidef (hQall j))
      have hPall : ∀ j : Fin (k + 1),
          (Pall j)ᵀ * (Pall j) = Qall j ∧ ∀ v : Fin n → ℝ, Pall j *ᵥ v = 0 ↔ Qall j *ᵥ v = 0 :=
        fun j ↦ Classical.choose_spec (exists_rank_factor_of_posSemidef (hQall j))
      let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) × (∀ j : S, (Fin (Qall j.1).rank → ℝ) × ℝ) :=
        { toFun := fun v ↦ (A *ᵥ v, fun j ↦ (Pall j.1 *ᵥ v, call j.1 ⬝ᵥ v))
          map_add' := fun u v ↦ by
            refine Prod.ext (Matrix.mulVec_add A u v) ?_
            ext j
            · simp [Matrix.mulVec_add]
            · simp [dotProduct_add]
          map_smul' := fun r v ↦ by
            refine Prod.ext (Matrix.mulVec_smul A r v) ?_
            ext j
            · simp [Matrix.mulVec_smul]
            · simp [dotProduct_smul] }
      have hker_nontriv : ∃ v : Fin n → ℝ, v ≠ 0 ∧ L v = 0 := by
        by_contra h
        push Not at h
        have hinj : Function.Injective L := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro v hv; by_contra hv0; exact h v hv0 hv
        have hfin := LinearMap.finrank_le_finrank_of_injective hinj
        have hdom : Module.finrank ℝ (Fin n → ℝ) = n := by
          rw [Module.finrank_pi, Fintype.card_fin]
        have hcod : Module.finrank ℝ ((Fin m → ℝ) × (∀ j : S, (Fin (Qall j.1).rank → ℝ) × ℝ)) =
            m + ∑ j ∈ S, ((Qall j).rank + 1) := by
          simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype,
            Module.finrank_self, Fintype.card_fin]
          rw [Finset.sum_coe_sort S (fun j ↦ (Qall j).rank + 1)]
        omega
      obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := hker_nontriv
      have hv₀_A : A *ᵥ v₀ = 0 := congrArg Prod.fst hv₀_ker
      have hv₀_S : ∀ j ∈ S, Qall j *ᵥ v₀ = 0 ∧ call j ⬝ᵥ v₀ = 0 := fun j hj ↦ by
        have h := congrFun (congrArg Prod.snd hv₀_ker) ⟨j, hj⟩
        exact ⟨(hPall j).2 v₀ |>.mp (congrArg Prod.fst h), congrArg Prod.snd h⟩
      have hex_u : ∃ u : Fin (k + 1), Qall u *ᵥ v₀ ≠ 0 ∨ call u ⬝ᵥ v₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv₀_ne (hker v₀ hv₀_A (hall 0) fun i ↦ hall i.succ)
      obtain ⟨u₀, hu₀⟩ := hex_u
      -- Pick `s ∈ {1, -1}` so that `qcqpQuadVal (Qall u₀) (call u₀) (dall u₀) (x + r•(s•v₀)) → +∞`.
      have hsym_u₀ : (Qall u₀).IsSymm := by
        simpa [Matrix.IsSymm, Matrix.IsHermitian] using (hQall u₀).isHermitian
      have hdot_sym : ∀ u : Fin (k + 1), v₀ ⬝ᵥ (Qall u *ᵥ x) = x ⬝ᵥ (Qall u *ᵥ v₀) := by
        intro u
        have hsym_u : (Qall u).IsSymm := by
          simpa [Matrix.IsSymm, Matrix.IsHermitian] using (hQall u).isHermitian
        rw [Matrix.dotProduct_mulVec]
        conv_lhs => rw [← hsym_u.eq]
        rw [Matrix.vecMul_transpose, dotProduct_comm]
      have hquad_pos : 0 ≤ v₀ ⬝ᵥ (Qall u₀ *ᵥ v₀) := by
        simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hQall u₀)).2 v₀
      have hquad_zero_iff : v₀ ⬝ᵥ (Qall u₀ *ᵥ v₀) = 0 ↔ Qall u₀ *ᵥ v₀ = 0 := by
        constructor
        · intro h0
          have hP0 : (Pall u₀ *ᵥ v₀) ⬝ᵥ (Pall u₀ *ᵥ v₀) = 0 := by
            have hquad_eq : v₀ ⬝ᵥ (((Pall u₀)ᵀ * Pall u₀) *ᵥ v₀) =
                (Pall u₀ *ᵥ v₀) ⬝ᵥ (Pall u₀ *ᵥ v₀) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
            rw [← hquad_eq, (hPall u₀).1, h0]
          have hPv0 : Pall u₀ *ᵥ v₀ = 0 := by
            ext r
            have hge : ∀ i : Fin (Qall u₀).rank, 0 ≤ (Pall u₀ *ᵥ v₀) i * (Pall u₀ *ᵥ v₀) i :=
              fun i ↦ mul_self_nonneg _
            have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hge i).mp hP0 r
              (Finset.mem_univ r)
            exact sq_eq_zero_iff.mp (by simpa [sq] using this)
          exact (hPall u₀).2 v₀ |>.mp hPv0
        · intro h0; rw [h0, dotProduct_zero]
      -- Find `s ∈ {1, -1}` giving `Filter.Tendsto ... atTop atTop` for `u₀`.
      have htend_ex : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          Filter.Tendsto (fun r : ℝ ↦ qcqpQuadVal (Qall u₀) (call u₀) (dall u₀) (x + r • (s • v₀)))
            Filter.atTop Filter.atTop := by
        have hexp : ∀ (s : ℝ), s * s = 1 → ∀ r : ℝ,
            qcqpQuadVal (Qall u₀) (call u₀) (dall u₀) (x + r • (s • v₀)) =
              qcqpQuadVal (Qall u₀) (call u₀) (dall u₀) x +
                r * (s * (2 * (v₀ ⬝ᵥ (Qall u₀ *ᵥ x)) + call u₀ ⬝ᵥ v₀)) +
                r ^ 2 * (v₀ ⬝ᵥ (Qall u₀ *ᵥ v₀)) := by
          intro s hs2 r
          calc qcqpQuadVal (Qall u₀) (call u₀) (dall u₀) (x + r • (s • v₀))
              = (x ⬝ᵥ (Qall u₀ *ᵥ x) + call u₀ ⬝ᵥ x + dall u₀) +
                  r * (s * (2 * (x ⬝ᵥ (Qall u₀ *ᵥ v₀)) + call u₀ ⬝ᵥ v₀)) +
                  r ^ 2 * (s * s) * (v₀ ⬝ᵥ (Qall u₀ *ᵥ v₀)) := by
                rw [qcqpQuadVal_def]
                simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
                  add_dotProduct, smul_dotProduct, smul_eq_mul]
                rw [hdot_sym u₀]; ring
            _ = (x ⬝ᵥ (Qall u₀ *ᵥ x) + call u₀ ⬝ᵥ x + dall u₀) +
                  r * (s * (2 * (x ⬝ᵥ (Qall u₀ *ᵥ v₀)) + call u₀ ⬝ᵥ v₀)) +
                  r ^ 2 * (v₀ ⬝ᵥ (Qall u₀ *ᵥ v₀)) := by rw [hs2, mul_one]
            _ = qcqpQuadVal (Qall u₀) (call u₀) (dall u₀) x +
                  r * (s * (2 * (v₀ ⬝ᵥ (Qall u₀ *ᵥ x)) + call u₀ ⬝ᵥ v₀)) +
                  r ^ 2 * (v₀ ⬝ᵥ (Qall u₀ *ᵥ v₀)) := by
                rw [qcqpQuadVal_def, hdot_sym u₀]
        by_cases hq : v₀ ⬝ᵥ (Qall u₀ *ᵥ v₀) > 0
        · refine ⟨1, Or.inl rfl, ?_⟩
          rw [Filter.tendsto_atTop_atTop]
          intro B
          let a := v₀ ⬝ᵥ (Qall u₀ *ᵥ v₀)
          let b₁ := 2 * (v₀ ⬝ᵥ (Qall u₀ *ᵥ x)) + call u₀ ⬝ᵥ v₀
          let c₁ := qcqpQuadVal (Qall u₀) (call u₀) (dall u₀) x
          have ha : 0 < a := hq
          refine ⟨max 1 ((|b₁| + |c₁| + |B|) / a), fun r hr ↦ ?_⟩
          rw [hexp 1 (by ring) r]
          have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
          have hra : |b₁| + |c₁| + |B| ≤ r * a := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hr)
          have hmul_r : r * (|b₁| + |c₁| + |B|) ≤ r ^ 2 * a := by
            have := mul_le_mul_of_nonneg_left hra (by linarith : 0 ≤ r); nlinarith
          have hb_le : -|b₁| ≤ b₁ := neg_abs_le b₁
          have hrb : -(r * |b₁|) ≤ r * b₁ := by
            have := mul_le_mul_of_nonneg_left hb_le (by linarith : 0 ≤ r); linarith
          have hc_le : -|c₁| ≤ c₁ := neg_abs_le c₁
          have hB_le : B ≤ |B| := le_abs_self B
          have hcB : |c₁| + |B| ≤ r * (|c₁| + |B|) := by nlinarith [abs_nonneg c₁, abs_nonneg B]
          change B ≤ c₁ + r * (1 * b₁) + r ^ 2 * a
          linarith
        · have hq0 : v₀ ⬝ᵥ (Qall u₀ *ᵥ v₀) = 0 := le_antisymm (not_lt.mp hq) hquad_pos
          have hQv0 : Qall u₀ *ᵥ v₀ = 0 := hquad_zero_iff.mp hq0
          have hcv0 : call u₀ ⬝ᵥ v₀ ≠ 0 := hu₀.resolve_left (not_not.mpr hQv0)
          have hlin_ne : 2 * (v₀ ⬝ᵥ (Qall u₀ *ᵥ x)) + call u₀ ⬝ᵥ v₀ ≠ 0 := by
            rw [hdot_sym u₀, hQv0, dotProduct_zero]; simpa using hcv0
          rcases lt_or_gt_of_ne hlin_ne with hlt | hgt
          · refine ⟨-1, Or.inr rfl, ?_⟩
            rw [Filter.tendsto_atTop_atTop]
            intro B
            let b₁ := 2 * (v₀ ⬝ᵥ (Qall u₀ *ᵥ x)) + call u₀ ⬝ᵥ v₀
            let c₁ := qcqpQuadVal (Qall u₀) (call u₀) (dall u₀) x
            have hpos : 0 < -b₁ := by linarith
            refine ⟨max 0 ((B - c₁) / (-b₁)), fun r hr ↦ ?_⟩
            rw [hexp (-1) (by ring) r, hq0, mul_zero, add_zero]
            have hmul : B - c₁ ≤ r * (-b₁) := (div_le_iff₀ hpos).mp ((le_max_right _ _).trans hr)
            linarith
          · refine ⟨1, Or.inl rfl, ?_⟩
            rw [Filter.tendsto_atTop_atTop]
            intro B
            let b₁ := 2 * (v₀ ⬝ᵥ (Qall u₀ *ᵥ x)) + call u₀ ⬝ᵥ v₀
            let c₁ := qcqpQuadVal (Qall u₀) (call u₀) (dall u₀) x
            refine ⟨max 0 ((B - c₁) / b₁), fun r hr ↦ ?_⟩
            rw [hexp 1 (by ring) r, hq0, mul_zero, add_zero]
            have hmul : B - c₁ ≤ r * b₁ := (div_le_iff₀ hgt).mp ((le_max_right _ _).trans hr)
            linarith
      obtain ⟨s, _, htend⟩ := htend_ex
      let v : Fin n → ℝ := s • v₀
      have hv_A : A *ᵥ v = 0 := by simp [v, Matrix.mulVec_smul, hv₀_A]
      have hv_S : ∀ j ∈ S, Qall j *ᵥ v = 0 ∧ call j ⬝ᵥ v = 0 := fun j hj ↦ by
        simp [v, Matrix.mulVec_smul, dotProduct_smul, (hv₀_S j hj).1, (hv₀_S j hj).2]
      have hu₀_not_S : u₀ ∉ S := fun hmem ↦ by
        rcases hu₀ with h1 | h2
        · exact h1 (hv₀_S u₀ hmem).1
        · exact h2 (hv₀_S u₀ hmem).2
      let gfun : Fin (k + 1) → ℝ → ℝ := fun u r ↦
        qcqpQuadVal (Qall u) (call u) (dall u) (x + r • v)
      have hg_cont : ∀ u : Fin (k + 1), Continuous (gfun u) := fun u ↦ by
        have hfn : gfun u = fun r : ℝ ↦
            (x + r • v) ⬝ᵥ (Qall u *ᵥ (x + r • v)) + call u ⬝ᵥ (x + r • v) + dall u :=
          funext fun r ↦ qcqpQuadVal_def _ _ _ _
        rw [hfn]; simp only [dotProduct, Matrix.mulVec]; fun_prop
      have hobj_eq : qcqpQuadVal Q₀ c₀ 0 x = qcqpQuadVal Q₀ c₀ 0 x₀ :=
        le_antisymm (hx.2 x₀ hx₀.1) (hx₀.2 x hx.1)
      have hg_zero_le : ∀ u : Fin (k + 1), gfun u 0 ≤ 0 := fun u ↦ by
        cases u using Fin.cases with
        | zero =>
          simp only [gfun, zero_smul, add_zero, Qall, call, dall, Fin.cons_zero]
          rw [qcqpQuadVal_def, qcqpQuadVal_def]
          rw [qcqpQuadVal_def, qcqpQuadVal_def] at hobj_eq
          linarith
        | succ i =>
          simp only [gfun, zero_smul, add_zero, Qall, call, dall, Fin.cons_succ]
          exact hx.1.1 i
      let Z : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ u : Fin (k + 1), u ∉ S ∧ gfun u r = 0}
      have hZ_ne : Z.Nonempty := by
        obtain ⟨R, hR⟩ := (Filter.tendsto_atTop_atTop.mp htend) 0
        have hr₁_ge : 0 ≤ gfun u₀ (max 0 R) := hR (max 0 R) (le_max_right _ _)
        obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
          intermediate_value_Icc (le_max_left 0 R) (hg_cont u₀).continuousOn
            ⟨hg_zero_le u₀, hr₁_ge⟩
        exact ⟨r₀, hr₀_mem.1, u₀, hu₀_not_S, hr₀_eq⟩
      have hZ_bdd : BddBelow Z := ⟨0, fun _ hr ↦ hr.1⟩
      have hZ_closed : IsClosed Z := by
        have hZ_eq : Z = ⋃ u ∈ (Finset.univ \ S), (Set.Ici (0 : ℝ) ∩ (gfun u) ⁻¹' {0}) := by
          ext r
          simp only [Z, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ici,
            Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hr0, u, hu, hgu⟩ ↦ ⟨u, hu, hr0, hgu⟩,
            fun ⟨u, hu, hr0, hgu⟩ ↦ ⟨hr0, u, hu, hgu⟩⟩
        rw [hZ_eq]
        exact (Finset.univ \ S).finite_toSet.isClosed_biUnion fun u _ ↦
          isClosed_Ici.inter (isClosed_singleton.preimage (hg_cont u))
      let rStar : ℝ := sInf Z
      obtain ⟨hrStar_nn, uStar, huStar_not_S, hguStar⟩ := hZ_closed.csInf_mem hZ_ne hZ_bdd
      let x' : Fin n → ℝ := x + rStar • v
      have hg_all_le : ∀ u : Fin (k + 1), gfun u rStar ≤ 0 := fun u ↦ by
        by_cases huS : u ∈ S
        · have hsym_u : (Qall u).IsSymm := by
            simpa [Matrix.IsSymm, Matrix.IsHermitian] using (hQall u).isHermitian
          have hconst : gfun u rStar = gfun u 0 := by
            have hdot_u : v ⬝ᵥ (Qall u *ᵥ x) = x ⬝ᵥ (Qall u *ᵥ v) := by
              rw [Matrix.dotProduct_mulVec]
              conv_lhs => rw [← hsym_u.eq]
              rw [Matrix.vecMul_transpose, dotProduct_comm]
            dsimp only [gfun]; rw [qcqpQuadVal_def, qcqpQuadVal_def]
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
              add_dotProduct, smul_dotProduct, hdot_u, (hv_S u huS).1, (hv_S u huS).2,
              dotProduct_zero, smul_zero, add_zero]
          rw [hconst, show gfun u 0 = 0 by simpa [gfun] using hSact u huS]
        · by_contra hgt
          push Not at hgt
          obtain ⟨r', hr'_mem, hr'_eq⟩ :=
            intermediate_value_Icc hrStar_nn (hg_cont u).continuousOn
              ⟨hg_zero_le u, le_of_lt hgt⟩
          have hr'_lt : r' < rStar := lt_of_le_of_ne hr'_mem.2 fun heq ↦ by
            rw [heq] at hr'_eq; linarith
          have := csInf_le hZ_bdd ⟨hr'_mem.1, u, huS, hr'_eq⟩
          linarith
      have hx'_feas : IsQCQPFeasible Q c d A b x' := by
        refine ⟨fun i ↦ ?_, ?_⟩
        · simpa [gfun, Qall, call, dall] using hg_all_le i.succ
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv_A, smul_zero, add_zero]
          exact hx.1.2
      have hx'_opt : IsQCQPOptimal Q₀ c₀ Q c d A b x' := by
        refine ⟨hx'_feas, fun y hy ↦ ?_⟩
        have h0 : qcqpQuadVal Q₀ c₀ 0 x' ≤ qcqpQuadVal Q₀ c₀ 0 x₀ := by
          have h0_raw : qcqpQuadVal Q₀ c₀ (-qcqpQuadVal Q₀ c₀ 0 x₀) x' ≤ 0 := hg_all_le 0
          rw [qcqpQuadVal_def, qcqpQuadVal_def] at h0_raw ⊢
          linarith
        exact h0.trans (hx₀.2 y hy)
      refine ⟨x', insert uStar S, hx'_opt, Finset.card_insert_of_notMem huStar_not_S ▸ by omega,
        fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact hguStar
      · have hsym_j : (Qall j).IsSymm := by
          simpa [Matrix.IsSymm, Matrix.IsHermitian] using (hQall j).isHermitian
        have hdot_j : v ⬝ᵥ (Qall j *ᵥ x) = x ⬝ᵥ (Qall j *ᵥ v) := by
          rw [Matrix.dotProduct_mulVec]
          conv_lhs => rw [← hsym_j.eq]
          rw [Matrix.vecMul_transpose, dotProduct_comm]
        have hconst : gfun j rStar = gfun j 0 := by
          dsimp only [gfun]; rw [qcqpQuadVal_def, qcqpQuadVal_def]
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
            add_dotProduct, smul_dotProduct, hdot_j, (hv_S j hjS).1, (hv_S j hjS).2,
            dotProduct_zero, smul_zero, add_zero]
        rw [show qcqpQuadVal (Qall j) (call j) (dall j) x' = gfun j rStar from rfl, hconst]
        simpa [gfun] using hSact j hjS
  obtain ⟨xStar, S, hxStar, hScard, hSact⟩ := hstep T le_rfl
  let S' : Finset (Fin k) := (S.erase 0).preimage Fin.succ (Fin.succ_injective k).injOn
  have hS'_sub : S' ⊆
      Finset.univ.filter fun i : Fin k ↦ qcqpQuadVal (Q i) (c i) (d i) xStar = 0 := by
    intro i hi
    have his : i.succ ∈ S := Finset.mem_of_mem_erase (Finset.mem_preimage.mp hi)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, by simpa [Qall, call, dall] using hSact i.succ his⟩
  have hS'_card : S.card - 1 ≤ S'.card := by
    have hcard_er : S.card - 1 ≤ (S.erase 0).card := Finset.pred_card_le_card_erase
    have hbij : (S.erase 0).card = S'.card := by
      refine Finset.card_bij (fun j hj ↦ j.pred (Finset.ne_of_mem_erase hj)) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_preimage, Fin.succ_pred]
        exact hj
      · intro a ha b hb h
        have h1 := congrArg Fin.succ h
        rwa [Fin.succ_pred, Fin.succ_pred] at h1
      · intro i hi
        exact ⟨i.succ, Finset.mem_preimage.mp hi, Fin.pred_succ i⟩
    omega
  have hs_ge : T - 1 ≤ qcqpActiveCount Q c d xStar := by
    have := Finset.card_le_card hS'_sub
    rw [hScard] at hS'_card
    dsimp only [qcqpActiveCount]; omega
  have hs_le_k : qcqpActiveCount Q c d xStar ≤ k := by
    simpa [qcqpActiveCount] using
      Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin k)))
  refine ⟨xStar, hxStar, ?_⟩
  dsimp only [qcqpRank]
  omega

/-- **Theorem 4.3 (`qcqp:sp:def2`, bounded-below form)**: every feasible, bounded-below convex
QCQP with trivial joint kernel attains an optimal solution `xStar` with
`qcqpRank xStar + ⌈n / (max(m - 1, rank Q₀, ..., rank Q_k) + 1)⌉ ≤ 2k + 3`. -/
theorem exists_isQCQPOptimal_qcqpRank_le_of_bddBelow {m n k : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (c₀ : Fin n → ℝ)
    (Q : Fin k → Matrix (Fin n) (Fin n) ℝ) (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hQ₀ : Q₀.PosSemidef) (hQ : ∀ i : Fin k, (Q i).PosSemidef)
    (hfeas : ∃ x : Fin n → ℝ, IsQCQPFeasible Q c d A b x)
    (hbdd : BddBelow {v : ℝ | ∃ x : Fin n → ℝ, IsQCQPFeasible Q c d A b x ∧
      qcqpQuadVal Q₀ c₀ 0 x = v})
    (hker : ∀ v : Fin n → ℝ, A *ᵥ v = 0 → (Q₀ *ᵥ v = 0 ∧ c₀ ⬝ᵥ v = 0) →
      (∀ i : Fin k, Q i *ᵥ v = 0 ∧ c i ⬝ᵥ v = 0) → v = 0) :
    let m' := max (m - 1) (max Q₀.rank (Finset.univ.sup fun i : Fin k ↦ (Q i).rank))
    ∃ xStar : Fin n → ℝ, IsQCQPOptimal Q₀ c₀ Q c d A b xStar ∧
      qcqpRank Q c d xStar + (n + m') / (m' + 1) ≤ 2 * k + 3 := by
  obtain ⟨x₀, hx₀⟩ := exists_isQCQPOptimal_of_bddBelow n hQ₀ c₀ hQ c d A b hfeas hbdd
  exact exists_isQCQPOptimal_qcqpRank_le_of_optimal Q₀ c₀ Q c d A b hQ₀ hQ hx₀ hker

/-! ### Theorem 4.4 (Section 4.2.2): $\mathrm{NP}$-hardness of rank-constrained QCQP -/

/-- A single rational convex quadratic constraint `xᵀ Q x + cᵀ x + d ≤ 0`. -/
structure RatQCQPConstraint where
  /-- Matrix `Q ∈ ℚ^{n × n}`. -/
  qMat : List (List ℚ)
  /-- Linear term `c ∈ ℚ^n`. -/
  cVec : List ℚ
  /-- Constant offset `d ∈ ℚ`. -/
  dVal : ℚ

/-- Canonical binary encoding of `RatQCQPConstraint`. -/
enc_structure encRatQCQPConstraint : RatQCQPConstraint where
  qMat : (encList (encList encRat)),
  cVec : (encList encRat),
  dVal : encRat

attribute [local fun_prop] encRatQCQPConstraint_qMat_polyTime encRatQCQPConstraint_cVec_polyTime
  encRatQCQPConstraint_dVal_polyTime encRatQCQPConstraint_mk_polyTime

/-- A rational rank-constrained convex QCQP optimization instance (decision form). -/
structure RatRankQCQPInstance where
  /-- Number of variables `n` (encoded in unary). -/
  numVars : ℕ
  /-- Objective PSD matrix `Q₀ ∈ ℚ^{n × n}`. -/
  objQ : List (List ℚ)
  /-- Objective linear vector `c₀ ∈ ℚ^n`. -/
  objC : List ℚ
  /-- Convex quadratic inequality constraints (`k = quadCons.length`). -/
  quadCons : List RatQCQPConstraint
  /-- Linear equality matrix `A ∈ ℚ^{m × n}`. -/
  eqRows : List (List ℚ)
  /-- Linear equality RHS `b ∈ ℚ^m`. -/
  eqRhs : List ℚ
  /-- Decision threshold `γ ∈ ℚ`. -/
  threshold : ℚ

/-- Canonical binary encoding of `RatRankQCQPInstance`. -/
enc_structure encRatRankQCQPInstance : RatRankQCQPInstance where
  numVars : encUnary,
  objQ : (encList (encList encRat)),
  objC : (encList encRat),
  quadCons : (encList encRatQCQPConstraint),
  eqRows : (encList (encList encRat)),
  eqRhs : (encList encRat),
  threshold : encRat

attribute [local fun_prop]
  encRatRankQCQPInstance_numVars_polyTime encRatRankQCQPInstance_objQ_polyTime
  encRatRankQCQPInstance_objC_polyTime encRatRankQCQPInstance_quadCons_polyTime
  encRatRankQCQPInstance_eqRows_polyTime encRatRankQCQPInstance_eqRhs_polyTime
  encRatRankQCQPInstance_threshold_polyTime encRatRankQCQPInstance_mk_polyTime

/-- Decision language for rank-constrained convex QCQP with rank bound `rank(x) ≤ k + s`
(`k = I.quadCons.length`, `Q₀ ≽ 0`, `Q_i ≽ 0`). -/
def ratRankQCQPLanguage (s : ℕ) : Set RatRankQCQPInstance :=
  {I | (realRectMatOfList I.numVars I.numVars I.objQ).PosSemidef ∧
       (∀ i : Fin I.quadCons.length,
         (realRectMatOfList I.numVars I.numVars (I.quadCons[i.1]).qMat).PosSemidef) ∧
       ∃ x : Fin I.numVars → ℝ,
         IsRankQCQPFeasible
           (fun i : Fin I.quadCons.length ↦
             realRectMatOfList I.numVars I.numVars (I.quadCons[i.1]).qMat)
           (fun i ↦ realVecOfList I.numVars (I.quadCons[i.1]).cVec)
           (fun i ↦ ((I.quadCons[i.1]).dVal : ℝ))
           (realRectMatOfList I.eqRows.length I.numVars I.eqRows)
           (realVecOfList I.eqRows.length I.eqRhs)
           (I.quadCons.length + s) x ∧
         qcqpQuadVal (realRectMatOfList I.numVars I.numVars I.objQ)
           (realVecOfList I.numVars I.objC) 0 x ≤ (I.threshold : ℝ)}

/-- Build the `ℓ`-th main convex quadratic constraint `xᵀ A_ℓ x - tr(A_ℓ X) ≤ 0` of Theorem 4.4. -/
def maxCutQCQPMainConstraint (n s' ℓ : ℕ) : RatQCQPConstraint :=
  let N := n + n * n + 1 + s'
  let qMat : List (List ℚ) := (List.range N).map fun r ↦
    (List.range N).map fun c ↦
      if decide (r < n) && decide (c < n) then canonicalPSDBasisRat n ℓ r c else 0
  let cVec : List ℚ := (List.range N).map fun idx ↦
    if decide (n ≤ idx) && decide (idx < n + n * n) then
      -(canonicalPSDBasisRat n ℓ ((idx - n) / n) ((idx - n) % n))
    else 0
  ⟨qMat, cVec, (0 : ℚ)⟩

/-- Build the `p`-th padding convex quadratic constraint `y_p^2 - 2 ≤ 0` (`p < s'`). -/
def maxCutQCQPPadConstraint (n s' p : ℕ) : RatQCQPConstraint :=
  let N := n + n * n + 1 + s'
  let idxY := n + n * n + 1 + p
  let qMat : List (List ℚ) := (List.range N).map fun r ↦
    (List.range N).map fun c ↦ if decide (r = idxY) && decide (c = idxY) then (1 : ℚ) else 0
  ⟨qMat, List.replicate N (0 : ℚ), (-2 : ℚ)⟩

/-- Polynomial-time many-one reduction from `SimpleMaxCut` to `ratRankQCQPLanguage s` (`s ≥ 1`). -/
def simpleMaxCutToRankQCQP (s : ℕ) (I : SimpleMaxCutInstance) : RatRankQCQPInstance :=
  let s' := s - 1
  let n := I.graph.distinctVertices.length
  let k := 1 + n * (n + 1) / 2
  let N := n + n * n + 1 + s'
  let objQ : List (List ℚ) := List.replicate N (List.replicate N (0 : ℚ))
  let objC : List ℚ := (List.range N).map fun idx ↦
    if decide (idx = n + n * n) then (1 : ℚ) else 0
  let mainCons : List RatQCQPConstraint :=
    (List.range k).map fun ℓ ↦ maxCutQCQPMainConstraint n s' ℓ
  let padCons : List RatQCQPConstraint :=
    (List.range s').map fun p ↦ maxCutQCQPPadConstraint n s' p
  ⟨N, objQ, objC, mainCons ++ padCons, maxCutLiftEqRows I.graph s', maxCutLiftEqRhs I.graph s',
    -(I.bound : ℚ)⟩

section PolyTimeQCQP
open Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] encRatRankQCQPInstance encRatQCQPConstraint
  Cslib.Complexity.encSimpleMaxCut Cslib.Complexity.encGraph
  encRat encIntBin encNat encUnary encPair encList encBool encBits simpleMaxCutAdjBool

private theorem computableInPolyTime_maxCutQCQPMainConstraint (s' : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ maxCutQCQPMainConstraint p.1 s' p.2)
      (encPair encUnary encUnary) encRatQCQPConstraint := by
  unfold maxCutQCQPMainConstraint
  let enc2 := encPair encUnary encUnary
  have hN : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 + p.1 * p.1 + 1 + s') enc2 encUnary := by
    fun_prop
  have hqMat : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        let N := p.1 + p.1 * p.1 + 1 + s'
        (List.range N).map fun r ↦ (List.range N).map fun c ↦
          if decide (r < p.1) && decide (c < p.1) then canonicalPSDBasisRat p.1 p.2 r c else 0)
      enc2 (encList (encList encRat)) := by
    refine mapWithInput (range.comp hN) ?_
    refine mapWithInput (range.comp (hN.comp (fst _ _))) ?_
    let enc4 := encPair (encPair enc2 encUnary) encUnary
    have hq1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1) enc4 encUnary := by
      fun_prop
    have hq2 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.2) enc4 encUnary := by
      fun_prop
    have hq3 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2) enc4 encUnary := by
      fun_prop
    have hq4 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.2) enc4 encUnary := by
      fun_prop
    have hbasis := computableInPolyTime_canonicalPSDBasisRat.comp
      ((hq1.prod hq2).prod (hq3.prod hq4))
    exact ite' (by fun_prop) hbasis (const 0)
  have hcVec : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        (List.range (p.1 + p.1 * p.1 + 1 + s')).map fun idx ↦
          if decide (p.1 ≤ idx) && decide (idx < p.1 + p.1 * p.1) then
            -(canonicalPSDBasisRat p.1 p.2 ((idx - p.1) / p.1) ((idx - p.1) % p.1))
          else 0)
      enc2 (encList encRat) := by
    refine mapWithInput (range.comp hN) ?_
    let enc3 := encPair enc2 encUnary
    have hq1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) enc3 encUnary := by fun_prop
    have hq2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) enc3 encUnary := by fun_prop
    have hq3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2) enc3 encUnary := by fun_prop
    have hdiv : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ ↦ (q.2 - q.1.1) / q.1.1) enc3 encUnary := by
      have hbin := binary_div' (binary_sub' (unary_to_binary.comp hq3)
        (unary_to_binary.comp hq1)) (unary_to_binary.comp hq1)
      exact (binary_min_unary' hq3 hbin).of_enc_eq fun q ↦
        congrArg encUnary (Nat.min_eq_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))).symm
    have hmod : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ ↦ (q.2 - q.1.1) % q.1.1) enc3 encUnary := by
      have hbin := binary_mod' (binary_sub' (unary_to_binary.comp hq3)
        (unary_to_binary.comp hq1)) (unary_to_binary.comp hq1)
      exact (binary_min_unary' hq3 hbin).of_enc_eq fun q ↦
        congrArg encUnary (Nat.min_eq_right ((Nat.mod_le _ _).trans (Nat.sub_le _ _))).symm
    have hbasis := rat_neg' (computableInPolyTime_canonicalPSDBasisRat.comp
      ((hq1.prod hq2).prod (hdiv.prod hmod)))
    exact ite' (by fun_prop) hbasis (const 0)
  exact encRatQCQPConstraint_mk_polyTime hqMat hcVec (const 0)

private theorem computableInPolyTime_maxCutQCQPPadConstraint (s' : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ maxCutQCQPPadConstraint p.1 s' p.2)
      (encPair encUnary encUnary) encRatQCQPConstraint := by
  unfold maxCutQCQPPadConstraint
  let enc2 := encPair encUnary encUnary
  have hN : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 + p.1 * p.1 + 1 + s') enc2 encUnary := by
    fun_prop
  have hqMat : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        let N := p.1 + p.1 * p.1 + 1 + s'
        let idxY := p.1 + p.1 * p.1 + 1 + p.2
        (List.range N).map fun r ↦ (List.range N).map fun c ↦
          if decide (r = idxY) && decide (c = idxY) then (1 : ℚ) else 0)
      enc2 (encList (encList encRat)) := by
    refine mapWithInput (range.comp hN) ?_
    refine mapWithInput (range.comp (hN.comp (fst _ _))) ?_
    exact ite' (by fun_prop) (const 1) (const 0)
  exact encRatQCQPConstraint_mk_polyTime hqMat (replicate hN (const 0)) (const (-2))

attribute [local irreducible] maxCutQCQPMainConstraint maxCutQCQPPadConstraint
  maxCutLiftEqRows maxCutLiftEqRhs

private theorem computableInPolyTime_simpleMaxCutToRankQCQP (s : ℕ) :
    ComputableInPolyTime (simpleMaxCutToRankQCQP s)
      Cslib.Complexity.encSimpleMaxCut encRatRankQCQPInstance := by
  unfold simpleMaxCutToRankQCQP
  let s' := s - 1
  let encI := Cslib.Complexity.encSimpleMaxCut
  have hn : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦ I.graph.distinctVertices.length) encI encUnary := by
    fun_prop
  have hk : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        1 + I.graph.distinctVertices.length * (I.graph.distinctVertices.length + 1) / 2)
      encI encUnary := by
    have hbin := binary_div'
      (binary_mul' (unary_to_binary.comp hn) (binary_add' (unary_to_binary.comp hn) (const 1)))
      (const 2)
    have htri := (binary_min_unary' (by fun_prop : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        I.graph.distinctVertices.length * (I.graph.distinctVertices.length + 1)) encI encUnary)
      hbin).of_enc_eq fun I ↦ congrArg encUnary (Nat.min_eq_right (Nat.div_le_self _ _)).symm
    exact unary_add' (const 1) htri
  have hN : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        I.graph.distinctVertices.length +
          I.graph.distinctVertices.length * I.graph.distinctVertices.length + 1 + s')
      encI encUnary := by fun_prop
  have hobjQ : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        let N := I.graph.distinctVertices.length +
          I.graph.distinctVertices.length * I.graph.distinctVertices.length + 1 + s'
        List.replicate N (List.replicate N (0 : ℚ)))
      encI (encList (encList encRat)) := replicate hN (replicate hN (const (0 : ℚ)))
  have hobjC : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        let n := I.graph.distinctVertices.length
        (List.range (n + n * n + 1 + s')).map fun idx ↦
          if decide (idx = n + n * n) then (1 : ℚ) else 0)
      encI (encList encRat) := by
    refine mapWithInput (range.comp hN) ?_
    exact ite' (by fun_prop) (const 1) (const 0)
  have hmain : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        let n := I.graph.distinctVertices.length
        (List.range (1 + n * (n + 1) / 2)).map fun ℓ ↦ maxCutQCQPMainConstraint n s' ℓ)
      encI (encList encRatQCQPConstraint) := by
    refine mapWithInput (range.comp hk) ?_
    exact (computableInPolyTime_maxCutQCQPMainConstraint s').comp
      ((hn.comp (fst _ _)).prod (snd _ _))
  have hpad : ComputableInPolyTime
      (fun I : SimpleMaxCutInstance ↦
        let n := I.graph.distinctVertices.length
        (List.range s').map fun p ↦ maxCutQCQPPadConstraint n s' p)
      encI (encList encRatQCQPConstraint) := by
    refine mapWithInput (range.comp (const s')) ?_
    exact (computableInPolyTime_maxCutQCQPPadConstraint s').comp
      ((hn.comp (fst _ _)).prod (snd _ _))
  have hcons := (listAppend _).comp (hmain.prod hpad)
  have hg : ComputableInPolyTime (fun I : SimpleMaxCutInstance ↦ I.graph) encI
      Cslib.Complexity.encGraph := by fun_prop
  have hb : ComputableInPolyTime (fun I : SimpleMaxCutInstance ↦ I.bound) encI encNat := by
    fun_prop
  have heqRows := (computableInPolyTime_maxCutLiftEqRows s').comp hg
  have heqRhs := (computableInPolyTime_maxCutLiftEqRhs s').comp hg
  have hthr := rat_neg' (rat_natCast.comp hb)
  exact encRatRankQCQPInstance_mk_polyTime hN hobjQ hobjC hcons heqRows heqRhs hthr

end PolyTimeQCQP

private theorem maxCutQCQPMainConstraint_quad (n s' : ℕ) (ℓ : Fin (1 + n * (n + 1) / 2))
    (z : Fin (n + n * n + 1 + s') → ℝ) :
    z ⬝ᵥ (realRectMatOfList (n + n * n + 1 + s') (n + n * n + 1 + s')
      (maxCutQCQPMainConstraint n s' ℓ.1).qMat *ᵥ z) =
    (fun i : Fin n ↦ z ⟨i.1, by omega⟩) ⬝ᵥ
      (canonicalPSDBasis n ℓ *ᵥ fun i : Fin n ↦ z ⟨i.1, by omega⟩) := by
  let N := n + n * n + 1 + s'
  let Qℓ := realRectMatOfList N N (maxCutQCQPMainConstraint n s' ℓ.1).qMat
  have hQℓ_eq : ∀ (r c : Fin N), Qℓ r c =
      if hr : r.1 < n then if hc : c.1 < n then canonicalPSDBasis n ℓ ⟨r.1, hr⟩ ⟨c.1, hc⟩ else 0
      else 0 := by
    intro r c
    simp only [Qℓ, realRectMatOfList_apply, maxCutQCQPMainConstraint]
    rw [List.getD_eq_getElem (n := r.1) _ _ (by rw [List.length_map, List.length_range]; exact r.2),
      List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact c.2),
      List.getElem_map, List.getElem_range]
    by_cases hr : r.1 < n <;> by_cases hc : c.1 < n
    · simp [hr, hc, canonicalPSDBasisRat_eq n ℓ ⟨r.1, hr⟩ ⟨c.1, hc⟩]
    · simp [hr, hc]
    · simp [hr, hc]
    · simp [hr, hc]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hsum_r :
      (∑ r : Fin N, ∑ c : Fin N, z r * (Qℓ r c * z c)) =
      ∑ r : Fin N, (if r.1 < n then
        (if hr : r.1 < n then
          ∑ c : Fin n, canonicalPSDBasis n ℓ ⟨r.1, hr⟩ c * z ⟨c.1, by omega⟩ else 0)
      else 0) * z r := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : r.1 < n
    · simp only [hr, ↓reduceIte, ↓reduceDIte]
      have hsub := sum_fin_vec_block (s := s')
        (g := fun c ↦ if hc : c < n then canonicalPSDBasis n ℓ ⟨r.1, hr⟩ ⟨c, hc⟩ else 0) z
      have hrew : (∑ c : Fin N, z r * (Qℓ r c * z c)) =
          (∑ c : Fin N, (if c.1 < n then
            if hc : c.1 < n then canonicalPSDBasis n ℓ ⟨r.1, hr⟩ ⟨c.1, hc⟩ else 0 else 0) *
              z c) * z r := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hQℓ_eq r c]
        by_cases hc : c.1 < n <;> simp [hr, hc]; ring
      rw [hrew, hsub]
      congr 1
      refine Finset.sum_congr rfl fun (c : Fin n) _ ↦ by simp [c.2]
    · simp only [hr, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun c _ ↦ by rw [hQℓ_eq r c]; simp [hr]
  rw [hsum_r, sum_fin_vec_block (s := s')
    (g := fun r ↦ if hr : r < n then
      ∑ c : Fin n, canonicalPSDBasis n ℓ ⟨r, hr⟩ c * z ⟨c.1, by omega⟩ else 0)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [r.2, ↓reduceDIte, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

private theorem maxCutQCQPMainConstraint_psd (n s' : ℕ) (ℓ : Fin (1 + n * (n + 1) / 2)) :
    (realRectMatOfList (n + n * n + 1 + s') (n + n * n + 1 + s')
      (maxCutQCQPMainConstraint n s' ℓ.1).qMat).PosSemidef := by
  let N := n + n * n + 1 + s'
  let Qℓ := realRectMatOfList N N (maxCutQCQPMainConstraint n s' ℓ.1).qMat
  have hQℓ_eq : ∀ (r c : Fin N), Qℓ r c =
      if hr : r.1 < n then if hc : c.1 < n then canonicalPSDBasis n ℓ ⟨r.1, hr⟩ ⟨c.1, hc⟩ else 0
      else 0 := by
    intro r c
    simp only [Qℓ, realRectMatOfList_apply, maxCutQCQPMainConstraint]
    rw [List.getD_eq_getElem (n := r.1) _ _ (by rw [List.length_map, List.length_range]; exact r.2),
      List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact c.2),
      List.getElem_map, List.getElem_range]
    by_cases hr : r.1 < n <;> by_cases hc : c.1 < n
    · simp [hr, hc, canonicalPSDBasisRat_eq n ℓ ⟨r.1, hr⟩ ⟨c.1, hc⟩]
    · simp [hr, hc]
    · simp [hr, hc]
    · simp [hr, hc]
  have hsym : Qℓ.IsHermitian := by
    ext r c
    simp only [Matrix.conjTranspose_apply, star_trivial, hQℓ_eq]
    by_cases hr : r.1 < n <;> by_cases hc : c.1 < n
    · simp only [hr, hc, ↓reduceDIte]; exact (isSymm_canonicalPSDBasis n ℓ).apply _ _
    · simp [hr, hc]
    · simp [hr, hc]
    · simp [hr, hc]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun z ↦ ?_⟩
  simp only [star_trivial]
  rw [maxCutQCQPMainConstraint_quad n s' ℓ z]
  simpa [star_trivial] using
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp (posSemidef_canonicalPSDBasis n ℓ)).2 _

private theorem maxCutQCQPMainConstraint_val (n s' : ℕ) (ℓ : Fin (1 + n * (n + 1) / 2))
    (z : Fin (n + n * n + 1 + s') → ℝ) :
    qcqpQuadVal
      (realRectMatOfList (n + n * n + 1 + s') (n + n * n + 1 + s')
        (maxCutQCQPMainConstraint n s' ℓ.1).qMat)
      (realVecOfList (n + n * n + 1 + s') (maxCutQCQPMainConstraint n s' ℓ.1).cVec)
      ((maxCutQCQPMainConstraint n s' ℓ.1).dVal : ℝ) z =
    (fun i : Fin n ↦ z ⟨i.1, by omega⟩) ⬝ᵥ
      (canonicalPSDBasis n ℓ *ᵥ fun i : Fin n ↦ z ⟨i.1, by omega⟩) -
      (canonicalPSDBasis n ℓ * Matrix.of fun (r c : Fin n) ↦
        z ⟨n + r.1 * n + c.1, by have := r.2; have := c.2; nlinarith⟩).trace := by
  let N := n + n * n + 1 + s'
  have hlin : realVecOfList N (maxCutQCQPMainConstraint n s' ℓ.1).cVec ⬝ᵥ z =
      -(canonicalPSDBasis n ℓ * Matrix.of fun (r c : Fin n) ↦
        z ⟨n + r.1 * n + c.1, by have := r.2; have := c.2; nlinarith⟩).trace := by
    have hterm :
        realVecOfList N (maxCutQCQPMainConstraint n s' ℓ.1).cVec ⬝ᵥ z =
        ∑ idx : Fin N,
          (if n ≤ idx.1 ∧ idx.1 < n + n * n then
            -(canonicalPSDBasisRat n ℓ.1 ((idx.1 - n) / n) ((idx.1 - n) % n) : ℝ) else 0) *
            z idx := by
      simp only [realVecOfList_apply, maxCutQCQPMainConstraint, dotProduct]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact idx.2),
        List.getElem_map, List.getElem_range]
      by_cases h1 : n ≤ idx.1 <;> by_cases h2 : idx.1 < n + n * n <;> simp [h1, h2]
    rw [hterm, sum_fin_matrix_block
      (g := fun a b ↦ -(canonicalPSDBasisRat n ℓ.1 a b : ℝ))]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    have hsym := isSymm_canonicalPSDBasis n ℓ
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [canonicalPSDBasisRat_eq n ℓ c r, hsym.apply r c]; ring
  rw [qcqpQuadVal_def, maxCutQCQPMainConstraint_quad n s' ℓ z, hlin]
  simp only [maxCutQCQPMainConstraint, Rat.cast_zero, add_zero]
  ring

private theorem maxCutQCQPPadConstraint_eq (n s' : ℕ) (p : Fin s') :
    let N := n + n * n + 1 + s'
    let idxY : Fin N := ⟨n + n * n + 1 + p.1, by omega⟩
    realRectMatOfList N N (maxCutQCQPPadConstraint n s' p.1).qMat =
      Matrix.vecMulVec (fun i : Fin N ↦ if i = idxY then 1 else 0)
        (fun i : Fin N ↦ if i = idxY then 1 else 0) := by
  intro N idxY
  ext r c
  simp only [realRectMatOfList_apply, maxCutQCQPPadConstraint, Matrix.vecMulVec_apply]
  rw [List.getD_eq_getElem (n := r.1) _ _ (by rw [List.length_map, List.length_range]; exact r.2),
    List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact c.2),
    List.getElem_map, List.getElem_range]
  by_cases hr : r = idxY <;> by_cases hc : c = idxY <;> simp_all [Fin.ext_iff, idxY]

private theorem maxCutQCQPPadConstraint_val (n s' : ℕ) (p : Fin s')
    (z : Fin (n + n * n + 1 + s') → ℝ) :
    qcqpQuadVal
      (realRectMatOfList (n + n * n + 1 + s') (n + n * n + 1 + s')
        (maxCutQCQPPadConstraint n s' p.1).qMat)
      (realVecOfList (n + n * n + 1 + s') (maxCutQCQPPadConstraint n s' p.1).cVec)
      ((maxCutQCQPPadConstraint n s' p.1).dVal : ℝ) z =
    (z ⟨n + n * n + 1 + p.1, by omega⟩) ^ 2 - 2 := by
  let N := n + n * n + 1 + s'
  let idxY : Fin N := ⟨n + n * n + 1 + p.1, by omega⟩
  have hquad : z ⬝ᵥ (realRectMatOfList N N (maxCutQCQPPadConstraint n s' p.1).qMat *ᵥ z) =
      (z idxY) ^ 2 := by
    rw [maxCutQCQPPadConstraint_eq n s' p, ← trace_mul_vecMulVec_self]
    have h1 : ∀ v : Fin N → ℝ, (Matrix.vecMulVec v v * Matrix.vecMulVec z z).trace =
        (v ⬝ᵥ z) ^ 2 := fun v ↦ by
      rw [trace_mul_vecMulVec_self]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [h1]
    have hvz : (fun i : Fin N ↦ if i = idxY then (1 : ℝ) else 0) ⬝ᵥ z = z idxY := by
      simp [dotProduct]
    rw [hvz]
  have hlin : realVecOfList N (maxCutQCQPPadConstraint n s' p.1).cVec ⬝ᵥ z = 0 := by
    simp only [dotProduct, realVecOfList_apply, maxCutQCQPPadConstraint]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact idx.2)]; simp
  rw [qcqpQuadVal_def, hquad, hlin]
  simp only [maxCutQCQPPadConstraint, Rat.cast_neg, Rat.cast_ofNat, add_zero]
  ring

/-- **Theorem 4.4 (Section 4.2.2)**: for every constant `s ≥ 1`, rank-constrained convex QCQP
with rank constraint `rank(x) ≤ k + s` (`ratRankQCQPLanguage s`) is $\mathrm{NP}$-hard. -/
theorem rankQCQP_npHard {s : ℕ} (hs : 1 ≤ s) :
    Cslib.Complexity.NPHard encRatRankQCQPInstance (ratRankQCQPLanguage s) := by
  refine simpleMaxCut_npComplete.2.trans ⟨simpleMaxCutToRankQCQP s,
    computableInPolyTime_simpleMaxCutToRankQCQP s, fun I ↦ ?_⟩
  let s' := s - 1
  let n := I.graph.distinctVertices.length
  let k := 1 + n * (n + 1) / 2
  let N := n + n * n + 1 + s'
  set G := simpleGraphOfCslibGraph I.graph
  set w := graphWeightMatrix G
  have hw : w.IsSymm := isSymm_graphWeightMatrix G
  set inst := simpleMaxCutToRankQCQP s I
  have hinst_len : inst.quadCons.length = k + s' := by
    simp [inst, simpleMaxCutToRankQCQP, k, n, s']
  let zX : (Fin N → ℝ) → (Fin n → ℝ) := fun z i ↦ z ⟨i.1, by dsimp only [N]; omega⟩
  let zM : (Fin N → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun z ↦
    Matrix.of fun r c ↦ z ⟨n + r.1 * n + c.1, by
      change _ < n + n * n + 1 + s'; nlinarith [r.2, c.2]⟩
  let zT : (Fin N → ℝ) → ℝ := fun z ↦ z ⟨n + n * n, by dsimp only [N]; omega⟩
  let zY : (Fin N → ℝ) → (Fin s' → ℝ) := fun z p ↦
    z ⟨n + n * n + 1 + p.1, by dsimp only [N]; omega⟩
  let pack : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ → (Fin s' → ℝ) → (Fin N → ℝ) :=
    fun x M t y idx ↦
      if h1 : idx.1 < n then x ⟨idx.1, h1⟩
      else if h2 : idx.1 < n + n * n then
        have hsub : idx.1 - n < n * n := by omega
        have hn_pos : 0 < n := by
          by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0] at hsub; omega
        M ⟨(idx.1 - n) / n, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hsub)⟩
          ⟨(idx.1 - n) % n, Nat.mod_lt _ hn_pos⟩
      else if _h3 : idx.1 = n + n * n then t
      else y ⟨idx.1 - (n + n * n + 1), by have hlt : idx.1 < n + n * n + 1 + s' := idx.2; omega⟩
  have hpack_X : ∀ x M t y, zX (pack x M t y) = x := fun x M t y ↦ by
    ext i; simp [zX, pack, i.2]
  have hpack_M : ∀ x M t y, zM (pack x M t y) = M := fun x M t y ↦ by
    ext r c
    have hn_pos : 0 < n := by have := r.2; omega
    have hlt : n + r.1 * n + c.1 < n + n * n := by have := r.2; have := c.2; nlinarith
    have hsub : n + r.1 * n + c.1 - n = n * r.1 + c.1 := by rw [Nat.mul_comm]; omega
    have hdiv : (n * r.1 + c.1) / n = r.1 := by
      rw [Nat.mul_add_div hn_pos, Nat.div_eq_of_lt c.2, add_zero]
    have hmod : (n * r.1 + c.1) % n = c.1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
    simp [zM, pack, show ¬ n + r.1 * n + c.1 < n by omega, hlt, hsub, hdiv, hmod]
  have hpack_T : ∀ x M t y, zT (pack x M t y) = t := fun x M t y ↦ by
    simp [zT, pack, show ¬ n + n * n < n by omega]
  have hpack_Y : ∀ x M t y, zY (pack x M t y) = y := fun x M t y ↦ by
    ext p
    simp [zY, pack, show ¬ n + n * n + 1 + p.1 < n by omega,
      show ¬ n + n * n + 1 + p.1 < n + n * n by omega,
      show n + n * n + 1 + p.1 ≠ n + n * n by omega]
  let Qi : Fin inst.quadCons.length → Matrix (Fin N) (Fin N) ℝ :=
    fun i ↦ realRectMatOfList N N (inst.quadCons[i.1]).qMat
  let ci : Fin inst.quadCons.length → Fin N → ℝ :=
    fun i ↦ realVecOfList N (inst.quadCons[i.1]).cVec
  let di : Fin inst.quadCons.length → ℝ := fun i ↦ ((inst.quadCons[i.1]).dVal : ℝ)
  have hobjQ_zero : realRectMatOfList N N inst.objQ = 0 := by
    ext r c
    simp only [realRectMatOfList_apply, Matrix.zero_apply, inst, simpleMaxCutToRankQCQP]
    rw [List.getD_eq_getElem (n := r.1) _ _ (by rw [List.length_replicate]; exact r.2),
      List.getElem_replicate,
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact c.2),
      List.getElem_replicate, Rat.cast_zero]
  have hobj_val : ∀ z : Fin N → ℝ,
      qcqpQuadVal (realRectMatOfList N N inst.objQ) (realVecOfList N inst.objC) 0 z = zT z := by
    intro z
    rw [hobjQ_zero, qcqpQuadVal_def, Matrix.zero_mulVec, dotProduct_zero, zero_add, add_zero]
    simp only [dotProduct, realVecOfList_apply, inst, simpleMaxCutToRankQCQP]
    rw [Finset.sum_eq_single ⟨n + n * n, by dsimp only [n, N]; omega⟩]
    · rw [List.getD_eq_getElem _ _
        (by rw [List.length_map, List.length_range]; dsimp only [n, N]; omega)]
      simp [zT, n]
    · intro idx _ hne
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact idx.2)]
      simp [show idx.1 ≠ n + n * n from fun h ↦ hne (Fin.ext h), n]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hquad_psd : ∀ i : Fin inst.quadCons.length, (Qi i).PosSemidef := by
    intro i
    dsimp only [Qi]
    by_cases hi : i.1 < k
    · have hget : inst.quadCons[i.1] = maxCutQCQPMainConstraint n s' i.1 := by
        simp only [inst, simpleMaxCutToRankQCQP]
        rw [List.getElem_append_left (by rw [List.length_map, List.length_range]; exact hi)]
        simp [n, s']
      rw [hget]; exact maxCutQCQPMainConstraint_psd n s' ⟨i.1, hi⟩
    · have hp : i.1 - k < s' := by have := i.2; omega
      have hget : inst.quadCons[i.1] = maxCutQCQPPadConstraint n s' (i.1 - k) := by
        simp only [inst, simpleMaxCutToRankQCQP]
        rw [List.getElem_append_right (by
          rw [List.length_map, List.length_range]; exact Nat.le_of_not_lt hi)]
        simp [k, n, s']
      rw [hget, maxCutQCQPPadConstraint_eq n s' ⟨i.1 - k, hp⟩]
      exact posSemidef_vecMulVec_self _
  rw [mem_simpleMaxCut_iff_le_maxWeightedCut]
  constructor
  · intro hle
    obtain ⟨S, hS⟩ := exists_weightedCutVal_eq_maxWeightedCut w
    let x := signVecOfFinset S
    let X := Matrix.vecMulVec x x
    let t := (maxCutSDPWeight w * X).trace
    let z := pack x X t (fun _ ↦ 1)
    have hzx : zX z = x := hpack_X x X t (fun _ ↦ 1)
    have hzM : zM z = X := hpack_M x X t (fun _ ↦ 1)
    have hzT : zT z = t := hpack_T x X t (fun _ ↦ 1)
    have hzY : zY z = fun _ ↦ 1 := hpack_Y x X t (fun _ ↦ 1)
    refine ⟨by
        change (realRectMatOfList N N inst.objQ).PosSemidef
        rw [hobjQ_zero]; exact Matrix.PosSemidef.zero,
      hquad_psd, z, ⟨⟨fun i ↦ ?_, (maxCutLiftEq_iff I.graph s' z).mpr ?_⟩, ?_⟩, ?_⟩
    · change qcqpQuadVal (Qi i) (ci i) (di i) z ≤ 0
      dsimp only [Qi, ci, di]
      by_cases hi : i.1 < k
      · have hget : inst.quadCons[i.1] = maxCutQCQPMainConstraint n s' i.1 := by
          simp only [inst, simpleMaxCutToRankQCQP]
          rw [List.getElem_append_left (by rw [List.length_map, List.length_range]; exact hi)]
          simp [n, s']
        rw [hget, maxCutQCQPMainConstraint_val n s' ⟨i.1, hi⟩ z]
        dsimp only [zX, zM] at hzx hzM; rw [hzx, hzM]
        dsimp only [X]; rw [trace_mul_vecMulVec_self]; linarith
      · have hp : i.1 - k < s' := by have := i.2; omega
        have hget : inst.quadCons[i.1] = maxCutQCQPPadConstraint n s' (i.1 - k) := by
          simp only [inst, simpleMaxCutToRankQCQP]
          rw [List.getElem_append_right (by
            rw [List.length_map, List.length_range]; exact Nat.le_of_not_lt hi)]
          simp [k, n, s']
        rw [hget, maxCutQCQPPadConstraint_val n s' ⟨i.1 - k, hp⟩ z]
        change (zY z ⟨i.1 - k, hp⟩) ^ 2 - 2 ≤ 0; rw [hzY]; norm_num
    · dsimp only
      change (zM z).IsSymm ∧ (∀ i : Fin n, zM z i i = 1) ∧
        (maxCutSDPWeight w * zM z).trace = zT z ∧ ∀ p : Fin s', zY z p = 1
      rw [hzM, hzT, hzY]
      refine ⟨Matrix.transpose_vecMulVec x x, fun i ↦ ?_, rfl, fun _ ↦ rfl⟩
      have hsq := (isSignVec_iff_sq_eq_one (x := x)).mp (isSignVec_signVecOfFinset S) i
      simpa only [X, Matrix.vecMulVec_apply, ← sq] using hsq
    · have hs_ge : k ≤ qcqpActiveCount Qi ci di z := by
        let f : Fin k ↪ Fin inst.quadCons.length :=
          ⟨fun ℓ ↦ ⟨ℓ.1, by rw [hinst_len]; omega⟩,
            fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin inst.quadCons.length → ℕ) h)⟩
        have hsub : Finset.univ.map f ⊆
            Finset.univ.filter fun i : Fin inst.quadCons.length ↦
              qcqpQuadVal (Qi i) (ci i) (di i) z = 0 := by
          intro i hi
          rcases Finset.mem_map.mp hi with ⟨ℓ, _, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hget : inst.quadCons[ℓ.1]'(by rw [hinst_len]; omega) =
              maxCutQCQPMainConstraint n s' ℓ.1 := by
            simp only [inst, simpleMaxCutToRankQCQP]
            rw [List.getElem_append_left (by simp [k, n])]; simp [n, s']
          have hf_val : (f ℓ).1 = ℓ.1 := rfl
          dsimp only [Qi, ci, di]
          simp_rw [hf_val]
          rw [hget, maxCutQCQPMainConstraint_val n s' ℓ z]
          dsimp only [zX, zM] at hzx hzM; rw [hzx, hzM]
          dsimp only [X]; rw [trace_mul_vecMulVec_self]; ring
        simpa [qcqpActiveCount] using Finset.card_le_card hsub
      have hrank' : 2 * inst.quadCons.length + 1 - qcqpActiveCount Qi ci di z ≤
          inst.quadCons.length + s := by omega
      exact hrank'
    · change qcqpQuadVal (realRectMatOfList N N inst.objQ) (realVecOfList N inst.objC) 0 z ≤
        (inst.threshold : ℝ)
      rw [hobj_val, hzT]
      dsimp only [t, X, x]
      rw [trace_maxCutSDPWeight_vecMulVec_self hw (isSignVec_signVecOfFinset S),
        finsetOfSignVec_signVecOfFinset, hS]
      dsimp only [inst, simpleMaxCutToRankQCQP]
      push_cast; linarith
  · rintro ⟨_, _, z0, ⟨⟨_, heq⟩, hrank⟩, hobj⟩
    let z : Fin N → ℝ := z0
    obtain ⟨hsym, hdiag, htr, hpad⟩ := (maxCutLiftEq_iff I.graph s' z).mp heq
    have hpad_strict : ∀ p : Fin s',
        let i : Fin inst.quadCons.length := ⟨k + p.1, by rw [hinst_len]; omega⟩
        qcqpQuadVal (Qi i) (ci i) (di i) z ≠ 0 := by
      intro p
      have hget : inst.quadCons[k + p.1]'(by rw [hinst_len]; omega) =
          maxCutQCQPPadConstraint n s' p.1 := by
        simp only [inst, simpleMaxCutToRankQCQP]
        rw [List.getElem_append_right (by simp [k, n])]; simp [k, n, s']
      dsimp only [Qi, ci, di]
      rw [hget, maxCutQCQPPadConstraint_val n s' p z]
      have hp1 : zY z p = 1 := hpad p
      change (zY z p) ^ 2 - 2 ≠ 0; rw [hp1]; norm_num
    have hcard_lt : (Finset.univ.filter (fun i : Fin inst.quadCons.length ↦ i.1 < k)).card = k := by
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin k)))
        (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_).trans (by simp)
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
      · intro ℓ _; exact ⟨⟨ℓ.1, by rw [hinst_len]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.2⟩, rfl⟩
    have hact_sub :
        (Finset.univ.filter fun i : Fin inst.quadCons.length ↦
          qcqpQuadVal (Qi i) (ci i) (di i) z = 0) ⊆
        Finset.univ.filter (fun i : Fin inst.quadCons.length ↦ i.1 < k) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hp : i.1 - k < s' := by have := i.2; omega
      apply hpad_strict ⟨i.1 - k, hp⟩
      have hki : k + (i.1 - k) = i.1 := Nat.add_sub_of_le (Nat.le_of_not_lt hge)
      have heq_i : (⟨k + (i.1 - k), by rw [hki]; exact i.2⟩ : Fin inst.quadCons.length) = i :=
        Fin.ext hki
      rw [heq_i]; exact hi.2
    have hs_eq_k : qcqpActiveCount Qi ci di z = k := by
      have hs_le : qcqpActiveCount Qi ci di z ≤ k := by
        rw [qcqpActiveCount_apply]; exact (Finset.card_le_card hact_sub).trans_eq hcard_lt
      have hrank' : 2 * inst.quadCons.length + 1 - qcqpActiveCount Qi ci di z ≤
          inst.quadCons.length + s := hrank
      omega
    have hact_eq :
        (Finset.univ.filter fun i : Fin inst.quadCons.length ↦
          qcqpQuadVal (Qi i) (ci i) (di i) z = 0) =
        Finset.univ.filter (fun i : Fin inst.quadCons.length ↦ i.1 < k) :=
      Finset.eq_of_subset_of_card_le hact_sub
        (by rw [hcard_lt, ← qcqpActiveCount_apply]; exact hs_eq_k.ge)
    have hM_eq : zM z = Matrix.vecMulVec (zX z) (zX z) := by
      rw [eq_vecMulVec_self_iff_trace_canonicalPSDBasis_eq_zero hsym (zX z)]
      intro ℓ
      have hℓ : ℓ.1 < inst.quadCons.length := by
        rw [hinst_len]; exact lt_of_lt_of_le ℓ.2 (Nat.le_add_right _ _)
      have hmem_ℓ : (⟨ℓ.1, hℓ⟩ : Fin inst.quadCons.length) ∈
          Finset.univ.filter (fun i : Fin inst.quadCons.length ↦ i.1 < k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.2⟩
      rw [← hact_eq] at hmem_ℓ
      have hact_ℓ := (Finset.mem_filter.mp hmem_ℓ).2
      have hget : inst.quadCons[ℓ.1]'hℓ = maxCutQCQPMainConstraint n s' ℓ.1 := by
        simp only [inst, simpleMaxCutToRankQCQP]
        rw [List.getElem_append_left (by simp)]; simp [n, s']
      dsimp only [Qi, ci, di] at hact_ℓ
      rw [hget, maxCutQCQPMainConstraint_val n s' ℓ z] at hact_ℓ
      rw [Matrix.mul_sub, Matrix.trace_sub, trace_mul_vecMulVec_self]
      linarith
    have hsign : IsSignVec (zX z) := (isSignVec_iff_sq_eq_one (x := zX z)).mpr fun i ↦ by
      have hi : zM z i i = 1 := hdiag i
      rw [hM_eq] at hi; simpa [Matrix.vecMulVec_apply, sq] using hi
    have hobj' : qcqpQuadVal (realRectMatOfList N N inst.objQ)
        (realVecOfList N inst.objC) 0 z ≤ (inst.threshold : ℝ) := hobj
    have htr' : (maxCutSDPWeight w * zM z).trace = zT z := htr
    rw [hobj_val z, ← htr', hM_eq, trace_maxCutSDPWeight_vecMulVec_self hw hsign] at hobj'
    have hcut := weightedCutVal_le_maxWeightedCut w (finsetOfSignVec (zX z))
    dsimp only [inst, simpleMaxCutToRankQCQP] at hobj'
    push_cast at hobj'; linarith

/-! ### Non-degenerate intended-domain witness -/

/-- Non-degenerate witness verifying `qcqp_le_zero_iff_socp`, `qcqp_socp_not_both_zero`, and
`qcqpRank` on a concrete active convex quadratic constraint in `ℝ²`. -/
theorem hyperbolicQCQP_nondegenerate_witness :
    let Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let c : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 0
    let d : Fin 1 → ℝ := fun _ ↦ -1
    let x : Fin 2 → ℝ := ![1, 0]
    qcqpQuadVal (Q 0) (c 0) (d 0) x = 0 ∧
      qcqpRank Q c d x = 2 ∧
      1 + 1 ≤ qcqpRank Q c d x := by
  intro Q c d x
  have hval : qcqpQuadVal (Q 0) (c 0) (d 0) x = 0 := by
    rw [qcqpQuadVal_def]; simp [Q, c, d, x, dotProduct, Matrix.one_mulVec]
  have hrank : qcqpRank Q c d x = 2 := by
    simp only [qcqpRank, qcqpActiveCount]
    have hact :
        (Finset.univ.filter fun i : Fin 1 ↦ qcqpQuadVal (Q i) (c i) (d i) x = 0).card = 1 := by
      have : (Finset.univ.filter fun i : Fin 1 ↦ qcqpQuadVal (Q i) (c i) (d i) x = 0) =
          Finset.univ := by ext i; fin_cases i; simp [hval]
      rw [this]; simp
    rw [hact]
  exact ⟨hval, hrank, by rw [hrank]⟩

end Papers.arxiv_2207_11299
