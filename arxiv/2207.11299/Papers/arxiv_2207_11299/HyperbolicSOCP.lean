module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Dai, Lek-Heng Lim, "Rank-Constrained
   Hyperbolic Programming", arXiv:2207.11299v1, https://arxiv.org/abs/2207.11299. Original paper
   copyright (c) 2022 Zhen Dai, Lek-Heng Lim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11299.HyperbolicProg
public import Papers.arxiv_2207_11299.RankSDP
public import Papers.arxiv_2207_11299.SOCPSparsity

import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rank-Constrained SOCP Foundations, Rank Reduction & Section 4.1.2 Example (Section 4.1)

Formalizes Section 4.1.1 and the Section 4.1.2 example of Zhen Dai and Lek-Heng Lim,
*"Rank-Constrained Hyperbolic Programming"* (`arXiv:2207.11299v1`):

- **Section 4.1.1**: SOCP hyperbolic rank `socpRank x = 2k - s(x) - e(x)` bridged directly to
  `hpRank (lorentzProdPoly ms) (lorentzDir ms)` from `HyperbolicProg.lean`, and **Theorem 4.1**:
  every optimal solution to a feasible SOCP with trivial joint kernel
  $\bigcap_{i \in [k+1]} \ker B_i = \{0\}$ can be reduced to an optimal solution $x^*$ with
  `socpRank x* + ⌈n / (max(m, m₁, ..., m_k) + 1)⌉ ≤ 2k + 1`.
- **Section 4.1.2 Example**: exact equivalence of nonconvex QCLP (and hence Max-Cut) with
  rank-`k` SOCP ($k = 1 + n(n+1)/2$) using `canonicalPSDBasis` from `MaxCutBasis.lean`.
- **Theorem 4.2** lives in `HyperbolicSOCPComplexity.lean`.

## Main declarations

- `Papers.arxiv_2207_11299.socpActiveCount`,
  `Papers.arxiv_2207_11299.socpZeroActiveCount`,
  `Papers.arxiv_2207_11299.socpRank`,
  `Papers.arxiv_2207_11299.socpLorentzPoint`,
  `Papers.arxiv_2207_11299.hpRank_socpLorentzPoint`.
- `Papers.arxiv_2207_11299.IsRankSOCPFeasible`,
  `Papers.arxiv_2207_11299.IsRankSOCPOptimal`.
- `Papers.arxiv_2207_11299.exists_isSOCPOptimal_socpRank_le_of_optimal` (Theorem 4.1).
- `Papers.arxiv_2207_11299.IsQCLPFeasible`,
  `Papers.arxiv_2207_11299.socp_eq_iff_a_eq_dotProduct_self`,
  `Papers.arxiv_2207_11299.socp_not_both_zero`,
  `Papers.arxiv_2207_11299.canonicalPSDBasis_socp_rank_le_iff`,
  `Papers.arxiv_2207_11299.qclp_equiv_rankSOCP`.

## Source correspondence

- `main.tex` (Section 4.1, lines 1094–1403).
-/

@[expose] public section

namespace Papers.arxiv_2207_11299

open Matrix
open scoped BigOperators Topology

/-! ### SOCP hyperbolic rank and bridge to `HyperbolicProg.lean` -/

/-- Number `s(x)` of SOCP constraints satisfied with equality. -/
noncomputable def socpActiveCount {n k : ℕ} {ms : Fin k → ℕ}
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (x : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ socpLhsNorm (A i) (b i) x = c i ⬝ᵥ x + d i).card

/-- Explicit filter-cardinality formula for `socpActiveCount`. -/
theorem socpActiveCount_apply {n k : ℕ} {ms : Fin k → ℕ}
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (x : Fin n → ℝ) :
    socpActiveCount A b c d x =
      (Finset.univ.filter fun i : Fin k ↦ socpLhsNorm (A i) (b i) x = c i ⬝ᵥ x + d i).card := rfl

/-- Number `e(x)` of SOCP constraints satisfied with both sides equal to zero. -/
noncomputable def socpZeroActiveCount {n k : ℕ} {ms : Fin k → ℕ}
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (x : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦
    socpLhsNorm (A i) (b i) x = 0 ∧ c i ⬝ᵥ x + d i = 0).card

/-- Explicit filter-cardinality formula for `socpZeroActiveCount`. -/
theorem socpZeroActiveCount_apply {n k : ℕ} {ms : Fin k → ℕ}
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (x : Fin n → ℝ) :
    socpZeroActiveCount A b c d x =
      (Finset.univ.filter fun i : Fin k ↦
        socpLhsNorm (A i) (b i) x = 0 ∧ c i ⬝ᵥ x + d i = 0).card := rfl

/-- Hyperbolic rank of `x` for an SOCP with `k` second-order cone constraints:
`rank(x) = 2k - s(x) - e(x)`. -/
noncomputable def socpRank {n k : ℕ} {ms : Fin k → ℕ}
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (x : Fin n → ℝ) : ℕ :=
  2 * k - socpActiveCount A b c d x - socpZeroActiveCount A b c d x

/-- Explicit formula `2k - s(x) - e(x)` for `socpRank`. -/
theorem socpRank_apply {n k : ℕ} {ms : Fin k → ℕ}
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (x : Fin n → ℝ) :
    socpRank A b c d x = 2 * k - socpActiveCount A b c d x - socpZeroActiveCount A b c d x := rfl

/-- Homogeneous Lorentz-cone block vector `z(x)` associated to an SOCP point `x`:
`z(x)⟨i, none⟩ = c_iᵀ x + d_i` and `z(x)⟨i, some j⟩ = (A_i x + b_i)_j`. -/
def socpLorentzPoint {n k : ℕ} {ms : Fin k → ℕ}
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (x : Fin n → ℝ) :
    (Σ i : Fin k, Option (Fin (ms i))) → ℝ
  | ⟨i, none⟩ => c i ⬝ᵥ x + d i
  | ⟨i, some j⟩ => (A i *ᵥ x + b i) j

/-- The SOCP cone inequalities hold at `x` iff `socpLorentzPoint ... x` lies in the closed
hyperbolic cone of `lorentzProdPoly ms`. -/
theorem mem_hyperbolicConeClosed_socpLorentzPoint_iff {n k : ℕ} {ms : Fin k → ℕ}
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (x : Fin n → ℝ) :
    socpLorentzPoint A b c d x ∈ hyperbolicConeClosed (lorentzProdPoly ms) (lorentzDir ms) ↔
      ∀ i : Fin k, socpLhsNorm (A i) (b i) x ≤ c i ⬝ᵥ x + d i := by
  rw [mem_hyperbolicConeClosed_lorentzProdPoly_iff]
  rfl

/-- Exact agreement between `hpRank` on `lorentzProdPoly ms` and `socpRank`. -/
theorem hpRank_socpLorentzPoint {n k : ℕ} {ms : Fin k → ℕ}
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) {x : Fin n → ℝ}
    (hx : ∀ i : Fin k, socpLhsNorm (A i) (b i) x ≤ c i ⬝ᵥ x + d i) :
    hpRank (lorentzProdPoly ms) (lorentzDir ms) (socpLorentzPoint A b c d x) =
      socpRank A b c d x := by
  have hz := (mem_hyperbolicConeClosed_socpLorentzPoint_iff A b c d x).mpr hx
  rw [hpRank_lorentzProdPoly ms hz]
  classical
  rw [socpRank, socpActiveCount, socpZeroActiveCount]
  have h1 : (Finset.univ.filter fun i : Fin k ↦
        ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ socpLorentzPoint A b c d x ⟨i, some j⟩)‖ =
          socpLorentzPoint A b c d x ⟨i, none⟩) =
      (Finset.univ.filter fun i : Fin k ↦ socpLhsNorm (A i) (b i) x = c i ⬝ᵥ x + d i) := by
    ext i; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, socpLorentzPoint, socpLhsNorm_def]
  have h2 : (Finset.univ.filter fun i : Fin k ↦
        ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ socpLorentzPoint A b c d x ⟨i, some j⟩)‖ = 0 ∧
          socpLorentzPoint A b c d x ⟨i, none⟩ = 0) =
      (Finset.univ.filter fun i : Fin k ↦
        socpLhsNorm (A i) (b i) x = 0 ∧ c i ⬝ᵥ x + d i = 0) := by
    ext i; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, socpLorentzPoint, socpLhsNorm_def]
  have hc1 : (Finset.univ.filter fun i : Fin k ↦
        ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ socpLorentzPoint A b c d x ⟨i, some j⟩)‖ =
          socpLorentzPoint A b c d x ⟨i, none⟩).card =
      (Finset.univ.filter fun i : Fin k ↦ socpLhsNorm (A i) (b i) x = c i ⬝ᵥ x + d i).card := by
    convert congrArg Finset.card h1
  have hc2 : (Finset.univ.filter fun i : Fin k ↦
        ‖WithLp.toLp 2 (fun j : Fin (ms i) ↦ socpLorentzPoint A b c d x ⟨i, some j⟩)‖ = 0 ∧
          socpLorentzPoint A b c d x ⟨i, none⟩ = 0).card =
      (Finset.univ.filter fun i : Fin k ↦
        socpLhsNorm (A i) (b i) x = 0 ∧ c i ⬝ᵥ x + d i = 0).card := by
    convert congrArg Finset.card h2
  convert congrArg₂ (fun u v ↦ 2 * k - u - v) hc1 hc2

/-- Feasibility of a rank-constrained SOCP. -/
def IsRankSOCPFeasible {m n k : ℕ} {ms : Fin k → ℕ}
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (F : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ)
    (r : ℕ) (x : Fin n → ℝ) : Prop :=
  IsSOCPFeasible A b c d F g x ∧ socpRank A b c d x ≤ r

/-- Optimality for a rank-constrained SOCP. -/
def IsRankSOCPOptimal {m n k : ℕ} {ms : Fin k → ℕ} (obj : Fin n → ℝ)
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ) (F : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ)
    (r : ℕ) (x : Fin n → ℝ) : Prop :=
  IsRankSOCPFeasible A b c d F g r x ∧
    ∀ y : Fin n → ℝ, IsRankSOCPFeasible A b c d F g r y → obj ⬝ᵥ x ≤ obj ⬝ᵥ y

/-! ### Theorem 4.1 (`socp:rank:reduction`): SOCP rank reduction -/

private lemma continuous_socpGap {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (d : ℝ) (x v : Fin n → ℝ) :
    Continuous fun t : ℝ ↦ socpLhsNorm A b (x + t • v) - (c ⬝ᵥ (x + t • v) + d) := by
  have hlin : Continuous fun t : ℝ ↦ WithLp.toLp 2 (A *ᵥ (x + t • v) + b) := by
    have hpi : Continuous fun t : ℝ ↦ A *ᵥ (x + t • v) + b := by
      refine continuous_pi fun r ↦ ?_
      have heq : (fun t : ℝ ↦ (A *ᵥ (x + t • v) + b) r) =
          fun t : ℝ ↦ (A *ᵥ x) r + b r + t * (A *ᵥ v) r := funext fun t ↦ by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      exact continuous_const.add (continuous_id.mul continuous_const)
    exact (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.continuous_of_finiteDimensional.comp hpi
  have hnorm : Continuous fun t : ℝ ↦ socpLhsNorm A b (x + t • v) :=
    continuous_norm.comp hlin
  have hrhs : Continuous fun t : ℝ ↦ c ⬝ᵥ (x + t • v) + d := by
    have heq : (fun t : ℝ ↦ c ⬝ᵥ (x + t • v) + d) =
        fun t : ℝ ↦ c ⬝ᵥ x + d + t * (c ⬝ᵥ v) := funext fun t ↦ by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    rw [heq]
    exact continuous_const.add (continuous_id.mul continuous_const)
  exact hnorm.sub hrhs

private lemma tendsto_socpGap_of_nonzero {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (d : ℝ) (x v : Fin n → ℝ)
    (hne : A *ᵥ v ≠ 0 ∨ c ⬝ᵥ v ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Filter.Tendsto
        (fun t : ℝ ↦ socpLhsNorm A b (x + t • (s • v)) - (c ⬝ᵥ (x + t • (s • v)) + d))
        Filter.atTop Filter.atTop := by
  by_cases hcv : c ⬝ᵥ v = 0
  · have hAv : A *ᵥ v ≠ 0 := hne.resolve_right (not_not.mpr hcv)
    refine ⟨1, Or.inl rfl, ?_⟩
    simp only [one_smul]
    have hv_pos : 0 < ‖WithLp.toLp 2 (A *ᵥ v)‖ := by
      rw [norm_pos_iff]
      intro h0
      apply hAv
      simpa using congrArg WithLp.ofLp h0
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨max 0 ((B + (c ⬝ᵥ x + d) + ‖WithLp.toLp 2 (A *ᵥ x + b)‖) /
      ‖WithLp.toLp 2 (A *ᵥ v)‖), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have hmul : B + (c ⬝ᵥ x + d) + ‖WithLp.toLp 2 (A *ᵥ x + b)‖ ≤
        t * ‖WithLp.toLp 2 (A *ᵥ v)‖ := (div_le_iff₀ hv_pos).mp ((le_max_right _ _).trans ht)
    have hdot : c ⬝ᵥ (x + t • v) = c ⬝ᵥ x := by
      rw [dotProduct_add, dotProduct_smul, hcv, smul_zero, add_zero]
    have hvec : WithLp.toLp 2 (A *ᵥ (x + t • v) + b) =
        WithLp.toLp 2 (A *ᵥ x + b) + t • WithLp.toLp 2 (A *ᵥ v) := by
      apply (WithLp.equiv 2 (Fin m → ℝ)).injective
      ext r
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
      ring
    have htri : t * ‖WithLp.toLp 2 (A *ᵥ v)‖ - ‖WithLp.toLp 2 (A *ᵥ x + b)‖ ≤
        socpLhsNorm A b (x + t • v) := by
      rw [socpLhsNorm_def, hvec]
      have h1 : ‖t • WithLp.toLp 2 (A *ᵥ v)‖ - ‖WithLp.toLp 2 (A *ᵥ x + b)‖ ≤
          ‖WithLp.toLp 2 (A *ᵥ x + b) + t • WithLp.toLp 2 (A *ᵥ v)‖ := by
        have hadd := norm_add_le (WithLp.toLp 2 (A *ᵥ x + b) + t • WithLp.toLp 2 (A *ᵥ v))
          (-(WithLp.toLp 2 (A *ᵥ x + b)))
        simp only [add_neg_cancel_comm, norm_neg] at hadd
        linarith
      rw [norm_smul, Real.norm_of_nonneg ht0] at h1
      exact h1
    rw [hdot]; linarith
  · rcases lt_or_gt_of_ne hcv with hlt | hgt
    · refine ⟨1, Or.inl rfl, ?_⟩
      simp only [one_smul]
      rw [Filter.tendsto_atTop_atTop]
      intro B
      have hpos : 0 < -(c ⬝ᵥ v) := by linarith
      refine ⟨max 0 ((B + (c ⬝ᵥ x + d)) / (-(c ⬝ᵥ v))), fun t ht ↦ ?_⟩
      have hmul : B + (c ⬝ᵥ x + d) ≤ t * (-(c ⬝ᵥ v)) :=
        (div_le_iff₀ hpos).mp ((le_max_right _ _).trans ht)
      have hnn : 0 ≤ socpLhsNorm A b (x + t • v) := norm_nonneg _
      have hdot : c ⬝ᵥ (x + t • v) = c ⬝ᵥ x + t * (c ⬝ᵥ v) := by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [hdot]; linarith
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [Filter.tendsto_atTop_atTop]
      intro B
      refine ⟨max 0 ((B + (c ⬝ᵥ x + d)) / (c ⬝ᵥ v)), fun t ht ↦ ?_⟩
      have hmul : B + (c ⬝ᵥ x + d) ≤ t * (c ⬝ᵥ v) :=
        (div_le_iff₀ hgt).mp ((le_max_right _ _).trans ht)
      have hnn : 0 ≤ socpLhsNorm A b (x + t • ((-1 : ℝ) • v)) := norm_nonneg _
      have hdot : c ⬝ᵥ (x + t • ((-1 : ℝ) • v)) = c ⬝ᵥ x - t * (c ⬝ᵥ v) := by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [hdot]; linarith

/-- **Theorem 4.1 (`socp:rank:reduction`)**: every optimal solution to a feasible SOCP satisfying
the trivial joint-kernel condition $\bigcap_{i=1}^{k+1} \ker B_i = \{0\}$ can be reduced to an
optimal solution $x^*$ with `socpRank x* + ⌈n / (m' + 1)⌉ ≤ 2k + 1` (equivalently
`socpRank x* ≤ 2k - ⌈n / (m' + 1)⌉ + 1`, where `m' = max(m, m₁, ..., m_k)`). -/
theorem exists_isSOCPOptimal_socpRank_le_of_optimal {m n k : ℕ} {ms : Fin k → ℕ}
    (obj : Fin n → ℝ) (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (ms i) → ℝ) (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (F : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ)
    {x₀ : Fin n → ℝ} (hx₀ : IsSOCPOptimal obj A b c d F g x₀)
    (hker : ∀ v : Fin n → ℝ, F *ᵥ v = 0 → obj ⬝ᵥ v = 0 →
      (∀ i : Fin k, A i *ᵥ v = 0 ∧ c i ⬝ᵥ v = 0) → v = 0) :
    let m' := max m (Finset.univ.sup ms)
    ∃ xStar : Fin n → ℝ, IsSOCPOptimal obj A b c d F g xStar ∧
      socpRank A b c d xStar + (n + m') / (m' + 1) ≤ 2 * k + 1 := by
  classical
  dsimp only
  set m' := max m (Finset.univ.sup ms)
  let T : ℕ := (n + m') / (m' + 1) - 1
  have hstep : ∀ (t : ℕ), t ≤ T →
      ∃ (x : Fin n → ℝ) (S : Finset (Fin k)),
        IsSOCPOptimal obj A b c d F g x ∧ S.card = t ∧
        ∀ j ∈ S, socpLhsNorm (A j) (b j) x = c j ⬝ᵥ x + d j := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨x₀, ∅, hx₀, Finset.card_empty, fun j hj ↦ by simp at hj⟩
    | succ t ih =>
      intro ht
      obtain ⟨x, S, hx, hScard, hSact⟩ := ih (Nat.le_of_succ_le ht)
      have hdim_lt : m + 1 + ∑ j ∈ S, (ms j + 1) < n := by
        have hm_le : m ≤ m' := le_max_left _ _
        have hms_le : ∀ j ∈ S, ms j ≤ m' := fun j _ ↦
          (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
        have hsum_le : ∑ j ∈ S, (ms j + 1) ≤ S.card * (m' + 1) := by
          calc ∑ j ∈ S, (ms j + 1) ≤ ∑ _j ∈ S, (m' + 1) :=
                Finset.sum_le_sum fun j hj ↦ Nat.add_le_add_right (hms_le j hj) 1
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
        have : m + 1 + t * (m' + 1) ≤ (t + 1) * (m' + 1) := by
          have : (t + 1) * (m' + 1) = t * (m' + 1) + (m' + 1) := by ring
          omega
        omega
      let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) × ℝ × (∀ j : S, (Fin (ms j.1) → ℝ) × ℝ) :=
        { toFun := fun v ↦ (F *ᵥ v, obj ⬝ᵥ v, fun j ↦ (A j.1 *ᵥ v, c j.1 ⬝ᵥ v))
          map_add' := fun u v ↦ by
            refine Prod.ext (Matrix.mulVec_add F u v) (Prod.ext (dotProduct_add obj u v) ?_)
            ext j
            · simp [Matrix.mulVec_add]
            · simp [dotProduct_add]
          map_smul' := fun r v ↦ by
            refine Prod.ext (Matrix.mulVec_smul F r v) (Prod.ext (dotProduct_smul r obj v) ?_)
            ext j
            · simp [Matrix.mulVec_smul]
            · simp [dotProduct_smul] }
      have hker_nontriv : ∃ v : Fin n → ℝ, v ≠ 0 ∧ L v = 0 := by
        by_contra h
        push Not at h
        have hinj : Function.Injective L := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro v hv
          by_contra hv0
          exact h v hv0 hv
        have hfin : Module.finrank ℝ (Fin n → ℝ) ≤
            Module.finrank ℝ ((Fin m → ℝ) × ℝ × (∀ j : S, (Fin (ms j.1) → ℝ) × ℝ)) :=
          LinearMap.finrank_le_finrank_of_injective hinj
        have hdom : Module.finrank ℝ (Fin n → ℝ) = n := by
          rw [Module.finrank_pi, Fintype.card_fin]
        have hcod : Module.finrank ℝ ((Fin m → ℝ) × ℝ × (∀ j : S, (Fin (ms j.1) → ℝ) × ℝ)) =
            m + 1 + ∑ j ∈ S, (ms j + 1) := by
          simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype,
            Module.finrank_self, Fintype.card_fin]
          rw [Finset.sum_coe_sort S (fun j ↦ ms j + 1)]
          omega
        omega
      obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := hker_nontriv
      have hv₀_F : F *ᵥ v₀ = 0 := congrArg Prod.fst hv₀_ker
      have hv₀_obj : obj ⬝ᵥ v₀ = 0 := congrArg (fun p ↦ p.2.1) hv₀_ker
      have hv₀_S : ∀ j ∈ S, A j *ᵥ v₀ = 0 ∧ c j ⬝ᵥ v₀ = 0 := fun j hj ↦ by
        have h := congrFun (congrArg (fun p ↦ p.2.2) hv₀_ker) ⟨j, hj⟩
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      have hex_u : ∃ u : Fin k, A u *ᵥ v₀ ≠ 0 ∨ c u ⬝ᵥ v₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv₀_ne (hker v₀ hv₀_F hv₀_obj hall)
      obtain ⟨u₀, hu₀⟩ := hex_u
      obtain ⟨s, _, htend⟩ := tendsto_socpGap_of_nonzero (A u₀) (b u₀) (c u₀) (d u₀) x v₀ hu₀
      let v : Fin n → ℝ := s • v₀
      have hv_F : F *ᵥ v = 0 := by simp [v, Matrix.mulVec_smul, hv₀_F]
      have hv_obj : obj ⬝ᵥ v = 0 := by simp [v, dotProduct_smul, hv₀_obj]
      have hv_S : ∀ j ∈ S, A j *ᵥ v = 0 ∧ c j ⬝ᵥ v = 0 := fun j hj ↦ by
        simp [v, Matrix.mulVec_smul, dotProduct_smul, (hv₀_S j hj).1, (hv₀_S j hj).2]
      have hu₀_not_S : u₀ ∉ S := by
        intro hmem
        have := hv₀_S u₀ hmem
        rcases hu₀ with h1 | h2
        · exact h1 this.1
        · exact h2 this.2
      let gfun : Fin k → ℝ → ℝ := fun u r ↦
        socpLhsNorm (A u) (b u) (x + r • v) - (c u ⬝ᵥ (x + r • v) + d u)
      have hg_cont : ∀ u : Fin k, Continuous (gfun u) := fun u ↦
        continuous_socpGap (A u) (b u) (c u) (d u) x v
      have hg_zero_le : ∀ u : Fin k, gfun u 0 ≤ 0 := fun u ↦ by
        simp only [gfun, zero_smul, add_zero, sub_nonpos]
        exact hx.1.1 u
      let Z : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ u : Fin k, u ∉ S ∧ gfun u r = 0}
      have hZ_ne : Z.Nonempty := by
        obtain ⟨R, hR⟩ := (Filter.tendsto_atTop_atTop.mp htend) 0
        have hr₁_ge : 0 ≤ gfun u₀ (max 0 R) := hR (max 0 R) (le_max_right _ _)
        have hmem : (0 : ℝ) ∈ Set.Icc (gfun u₀ 0) (gfun u₀ (max 0 R)) := ⟨hg_zero_le u₀, hr₁_ge⟩
        obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
          intermediate_value_Icc (le_max_left 0 R) (hg_cont u₀).continuousOn hmem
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
      have hx'_feas : IsSOCPFeasible A b c d F g x' := by
        refine ⟨fun u ↦ ?_, ?_⟩
        · by_cases huS : u ∈ S
          · have hconst : gfun u rStar = gfun u 0 := by
              simp only [gfun, socpLhsNorm_def, Matrix.mulVec_add, Matrix.mulVec_smul,
                dotProduct_add, dotProduct_smul, (hv_S u huS).1, (hv_S u huS).2,
                smul_zero, add_zero]
            have hle : gfun u rStar ≤ 0 := by rw [hconst]; simp [gfun, hSact u huS]
            exact sub_nonpos.mp hle
          · by_contra hgt
            push Not at hgt
            have hmem : (0 : ℝ) ∈ Set.Icc (gfun u 0) (gfun u rStar) :=
              ⟨hg_zero_le u, le_of_lt (sub_pos.mpr hgt)⟩
            obtain ⟨r', hr'_mem, hr'_eq⟩ :=
              intermediate_value_Icc hrStar_nn (hg_cont u).continuousOn hmem
            have hr'_lt : r' < rStar := lt_of_le_of_ne hr'_mem.2 fun heq ↦ by
              rw [heq] at hr'_eq; linarith [sub_pos.mpr hgt]
            have := csInf_le hZ_bdd ⟨hr'_mem.1, u, huS, hr'_eq⟩
            linarith
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv_F, smul_zero, add_zero]
          exact hx.1.2
      have hx'_opt : IsSOCPOptimal obj A b c d F g x' := by
        refine ⟨hx'_feas, fun y hy ↦ ?_⟩
        have hobj : obj ⬝ᵥ x' = obj ⬝ᵥ x := by
          simp [x', dotProduct_add, dotProduct_smul, hv_obj]
        rw [hobj]
        exact hx.2 y hy
      refine ⟨x', insert uStar S, hx'_opt, Finset.card_insert_of_notMem huStar_not_S ▸ by omega,
        fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact sub_eq_zero.mp hguStar
      · have hconst : gfun j rStar = gfun j 0 := by
          simp only [gfun, socpLhsNorm_def, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
            dotProduct_smul, (hv_S j hjS).1, (hv_S j hjS).2, smul_zero, add_zero]
        have h0 : gfun j 0 = 0 := by simp [gfun, hSact j hjS]
        exact sub_eq_zero.mp (hconst.trans h0)
  obtain ⟨xStar, S, hxStar, hScard, hSact⟩ := hstep T le_rfl
  classical
  have hS_sub : S ⊆
      Finset.univ.filter fun i : Fin k ↦ socpLhsNorm (A i) (b i) xStar = c i ⬝ᵥ xStar + d i :=
    fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hSact j hj⟩
  have hT_le_s : T ≤ socpActiveCount A b c d xStar := by
    rw [← hScard]; exact Finset.card_le_card hS_sub
  have hs_le_k : socpActiveCount A b c d xStar ≤ k := by
    simpa [socpActiveCount] using
      Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin k)))
  refine ⟨xStar, hxStar, ?_⟩
  dsimp only [socpRank]
  omega

/-! ### Section 4.1.2 Example: Nonconvex QCLP and Max-Cut as rank-`k` SOCP -/

/-- Feasibility of a nonconvex QCLP:
`xᵀ Q_i x + g_iᵀ x + f_i = 0` for `i : Fin m`. -/
def IsQCLPFeasible {m n : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (g : Fin m → Fin n → ℝ)
    (f : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin m, x ⬝ᵥ (Q i *ᵥ x) + g i ⬝ᵥ x + f i = 0

/-- Key algebraic identity of the Section 4.1.2 example:
`‖[a - 1, 2u]‖₂ = a + 1 ↔ a = uᵀ u`. -/
theorem socp_eq_iff_a_eq_dotProduct_self {n : ℕ} (a : ℝ) (u : Fin n → ℝ) :
    ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (a - 1) (fun j ↦ 2 * u j))‖ = a + 1 ↔
      a = u ⬝ᵥ u := by
  have hsq : ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (a - 1) (fun j ↦ 2 * u j))‖ ^ 2 =
      (a - 1) ^ 2 + 4 * (u ⬝ᵥ u) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs,
      dotProduct, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  constructor
  · intro heq
    have h1 : (a - 1) ^ 2 + 4 * (u ⬝ᵥ u) = (a + 1) ^ 2 := by rw [← hsq, heq]
    linarith
  · intro ha
    have hnn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (u j)
    have ha1 : 0 ≤ a + 1 := by linarith
    have h2 : ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (a - 1) (fun j ↦ 2 * u j))‖ ^ 2 =
        (a + 1) ^ 2 := by rw [hsq, ha]; ring
    have hnorm_nn :
        0 ≤ ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (a - 1) (fun j ↦ 2 * u j))‖ := norm_nonneg _
    nlinarith

/-- Non-vanishing of both sides in the Section 4.1.2 example: `‖[a - 1, 2u]‖₂` and `a + 1` cannot
both be `0`, hence `e(x) = 0` for every point satisfying the SOCP constraints of the Section 4.1.2
example. -/
theorem socp_not_both_zero {n : ℕ} (a : ℝ) (u : Fin n → ℝ) :
    ¬ (‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (a - 1) (fun j ↦ 2 * u j))‖ = 0 ∧
      a + 1 = 0) := by
  rintro ⟨h0, ha⟩
  have ha_eq : a = -1 := by linarith
  have hsq : ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (a - 1) (fun j ↦ 2 * u j))‖ ^ 2 =
      (a - 1) ^ 2 + 4 * (u ⬝ᵥ u) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs,
      dotProduct, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hnn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (u j)
  rw [h0, ha_eq] at hsq
  linarith

/-- Exact equivalence for the Section 4.1.2 example: for `k = 1 + n(n+1)/2` and symmetric `X`, the
`k` `canonicalPSDBasis` SOCP constraints hold with `rank ≤ k` iff `X = x xᵀ`. -/
theorem canonicalPSDBasis_socp_rank_le_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm)
    (x : Fin n → ℝ) :
    let k := 1 + n * (n + 1) / 2
    let lhs : Fin k → ℝ := fun ℓ ↦
      let V : Matrix (Fin n) (Fin n) ℝ := (canonicalPSDFactor n ℓ).map Int.cast
      ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) ((canonicalPSDBasis n ℓ * X).trace - 1)
        (fun j ↦ 2 * (Vᵀ *ᵥ x) j))‖
    let rhs : Fin k → ℝ := fun ℓ ↦ (canonicalPSDBasis n ℓ * X).trace + 1
    ((∀ ℓ, lhs ℓ ≤ rhs ℓ) ∧
      2 * k - (Finset.univ.filter fun ℓ ↦ lhs ℓ = rhs ℓ).card -
        (Finset.univ.filter fun ℓ ↦ lhs ℓ = 0 ∧ rhs ℓ = 0).card ≤ k) ↔
      X = Matrix.vecMulVec x x := by
  intro k lhs rhs
  have he0 : (Finset.univ.filter fun ℓ : Fin k ↦ lhs ℓ = 0 ∧ rhs ℓ = 0).card = 0 := by
    exact Finset.card_eq_zero.mpr
      ((Finset.filter_eq_empty_iff (p := fun ℓ : Fin k ↦ lhs ℓ = 0 ∧ rhs ℓ = 0)).mpr
        fun ℓ _ ↦ socp_not_both_zero _ _)
  rw [he0, Nat.sub_zero]
  have htr_dot : ∀ ℓ : Fin k,
      let V : Matrix (Fin n) (Fin n) ℝ := (canonicalPSDFactor n ℓ).map Int.cast
      (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ x) = (canonicalPSDBasis n ℓ * Matrix.vecMulVec x x).trace := by
    intro ℓ
    rw [canonicalPSDBasis_def]; dsimp only
    set V : Matrix (Fin n) (Fin n) ℝ := (canonicalPSDFactor n ℓ).map Int.cast
    rw [trace_mul_vecMulVec_self, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.mulVec_mulVec, dotProduct_comm]
  constructor
  · rintro ⟨_, hrank⟩
    have hcard_le : (Finset.univ.filter fun ℓ : Fin k ↦ lhs ℓ = rhs ℓ).card ≤ k := by
      simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin k)))
    have hcard_eq : (Finset.univ.filter fun ℓ : Fin k ↦ lhs ℓ = rhs ℓ).card = k := by omega
    have hall : ∀ ℓ : Fin k, lhs ℓ = rhs ℓ := by
      intro ℓ
      have hsub : Finset.univ.filter (fun ℓ : Fin k ↦ lhs ℓ = rhs ℓ) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using hcard_eq.ge)
      have hmem : ℓ ∈ Finset.univ.filter (fun ℓ : Fin k ↦ lhs ℓ = rhs ℓ) := by
        rw [hsub]; exact Finset.mem_univ ℓ
      exact (Finset.mem_filter.mp hmem).2
    rw [eq_vecMulVec_self_iff_trace_canonicalPSDBasis_eq_zero hX x]
    intro ℓ
    have heq := (socp_eq_iff_a_eq_dotProduct_self _ _).mp (hall ℓ)
    rw [htr_dot ℓ] at heq
    rw [Matrix.mul_sub, Matrix.trace_sub, heq, sub_self]
  · intro hXeq
    subst hXeq
    have hall : ∀ ℓ : Fin k, lhs ℓ = rhs ℓ := fun ℓ ↦ by
      rw [socp_eq_iff_a_eq_dotProduct_self, htr_dot ℓ]
    refine ⟨fun ℓ ↦ le_of_eq (hall ℓ), ?_⟩
    have hcard : (Finset.univ.filter fun ℓ : Fin k ↦ lhs ℓ = rhs ℓ).card = k := by
      have hsub : Finset.univ.filter (fun ℓ : Fin k ↦ lhs ℓ = rhs ℓ) = Finset.univ := by
        ext ℓ; simp [hall ℓ]
      rw [hsub]; simp
    rw [hcard]; omega

/-- Exact QCLP-to-rank-`k` SOCP feasibility equivalence (Section 4.1.2 example): a pair `(x, X)`
with
symmetric `X` satisfies the linearized QCLP equalities together with the `k = 1 + n(n+1)/2`
`canonicalPSDBasis` SOCP constraints at rank `≤ k` iff `X = x xᵀ` and `x` is QCLP feasible. -/
theorem qclp_equiv_rankSOCP {m n : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (g : Fin m → Fin n → ℝ) (f : Fin m → ℝ) (x : Fin n → ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    ((∀ i : Fin m, (Q i * X).trace + g i ⬝ᵥ x + f i = 0) ∧
      let k := 1 + n * (n + 1) / 2
      let lhs : Fin k → ℝ := fun ℓ ↦
        let V : Matrix (Fin n) (Fin n) ℝ := (canonicalPSDFactor n ℓ).map Int.cast
        ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) ((canonicalPSDBasis n ℓ * X).trace - 1)
          (fun j ↦ 2 * (Vᵀ *ᵥ x) j))‖
      let rhs : Fin k → ℝ := fun ℓ ↦ (canonicalPSDBasis n ℓ * X).trace + 1
      (∀ ℓ, lhs ℓ ≤ rhs ℓ) ∧
        2 * k - (Finset.univ.filter fun ℓ ↦ lhs ℓ = rhs ℓ).card -
          (Finset.univ.filter fun ℓ ↦ lhs ℓ = 0 ∧ rhs ℓ = 0).card ≤ k) ↔
    (IsQCLPFeasible Q g f x ∧ X = Matrix.vecMulVec x x) := by
  have hcanon := canonicalPSDBasis_socp_rank_le_iff hX x
  dsimp only at hcanon ⊢
  rw [hcanon]
  constructor
  · rintro ⟨hlin, rfl⟩
    refine ⟨fun i ↦ ?_, rfl⟩
    have hi := hlin i
    rw [trace_mul_vecMulVec_self] at hi
    exact hi
  · rintro ⟨hfeas, rfl⟩
    refine ⟨fun i ↦ ?_, rfl⟩
    rw [trace_mul_vecMulVec_self]
    exact hfeas i

end Papers.arxiv_2207_11299
