module

/-
Source paper attribution (adapted work):
- Title: The perturbation bound of the extended vertical linear complementarity problem
- Authors: Shiliang Wu, Wen Li, Hehui Wang
- Source: https://arxiv.org/abs/2210.01268 (arXiv:2210.01268v1)
- Copyright: Copyright © 2022 Shiliang Wu, Wen Li, Hehui Wang. Retained by the authors.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer: Provided without warranty under CC BY 4.0 Section 5.
- Modification notice: AI-generated Lean 4 formalization adapted from the arXiv preprint.
- Non-endorsement: The authors and licensors do not endorse this adaptation.
-/

public import Papers.arxiv_2210_01268.PerturbationFramework
public import Papers.arxiv_2210_01268.AlphaEstimation

/-!
# EVLCP/VLCP Perturbation Theorems and Classical LCP Bounds (`arXiv:2210.01268v1`, Sections 1 & 3.1)

Formalizes the second half of Section 3.1 (Lemma 3.2, Theorem 3.2, Theorem 3.3, Remark 3.1,
Remark 3.2), the equivalence between the row $\mathcal{W}$-property of $(I, M)$ and the $P$-matrix
property of $M$, and the classical linear complementarity problem perturbation bounds from
Section 1 (Lemmas 1.1 and 1.2).
-/

public section

namespace Papers.arxiv_2210_01268

open Matrix Complementarity
open scoped ENNReal NNReal BigOperators

/-! ### Section 3.1 (Continued): Lemma 3.2, Theorem 3.2, and Theorem 3.3 -/

section Section3_1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- **Lemma 3.2** (`\label{3.2}`, L458–493): if `M` has the row
$\mathcal{W}$-property and `x_star` is the solution of `EVLCP(M, q)`, then there exists
`D ∈ diagPartitionSet ι k` such that
`x_star = - ∑ i, ((weightedSumMatrix M D)⁻¹ * D i) *ᵥ q i`. -/
theorem lemma_3_2
    {M : Fin (k + 1) → Matrix ι ι ℝ} {q : Fin (k + 1) → (ι → ℝ)} {x_star : ι → ℝ}
    (hM : HasRowWProperty M) (hx : IsEVLCPSolution M q x_star) :
    ∃ D ∈ diagPartitionSet ι k,
      x_star = -∑ i : Fin (k + 1), ((weightedSumMatrix M D)⁻¹ * D i) *ᵥ q i := by
  obtain ⟨_, hex⟩ := isEVLCPSolution_iff.mp hx
  choose idx hidx using hex
  let d : Fin (k + 1) → (ι → ℝ) := fun i s ↦ if i = idx s then 1 else 0
  have hd : d ∈ weightSimplexSet ι k := by
    rw [mem_weightSimplexSet_iff]
    refine ⟨fun i s ↦ ?_, fun s ↦ by simp [d]⟩
    by_cases hi : i = idx s <;> simp [d, hi]
  have hD : diagOfWeights d ∈ diagPartitionSet ι k := diagOfWeights_mem_diagPartitionSet hd
  have hsum0 : weightedSumMatrix M (diagOfWeights d) *ᵥ x_star =
      -∑ i : Fin (k + 1), diagOfWeights d i *ᵥ q i := by
    apply eq_neg_of_add_eq_zero_left
    rw [weightedSumMatrix_mulVec, ← Finset.sum_add_distrib]
    ext s
    simp only [Finset.sum_apply, Pi.zero_apply, ← mulVec_add, diagOfWeights_def, mulVec_diagonal,
      d, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hidx s
  have hdet : IsUnit (weightedSumMatrix M (diagOfWeights d)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hM.isUnit hD)
  refine ⟨diagOfWeights d, hD, ?_⟩
  have hleft := congrArg ((weightedSumMatrix M (diagOfWeights d))⁻¹ *ᵥ ·) hsum0
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec, mulVec_neg,
    mulVec_sum] at hleft
  refine hleft.trans (congrArg Neg.neg ?_)
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_mulVec]

/-- **Equation (3.10)** (`\label{eq:310}`, L528–530): under the row $\mathcal{W}$-property for `M`,
any solution `x_star` of `EVLCP(M, q)` satisfies
`‖x_star‖_p ≤ ∑ i, α_i(M) ‖q_i‖_p`. -/
theorem evlcp_solution_norm_le_sum_alphaConst_mul (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M : Fin (k + 1) → Matrix ι ι ℝ} {q : Fin (k + 1) → (ι → ℝ)} {x_star : ι → ℝ}
    (hM : HasRowWProperty M) (hx : IsEVLCPSolution M q x_star) :
    vecLpNorm p x_star ≤ ∑ i : Fin (k + 1), alphaConst p M i * vecLpNorm p (q i) := by
  obtain ⟨D, hD, hEq⟩ := lemma_3_2 hM hx
  rw [hEq, vecLpNorm_neg]
  refine (vecLpNorm_sum_le p Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (vecLpNorm_mulVec_le p _ _).trans
    (mul_le_mul_of_nonneg_right (le_alphaConst p hM hD i) (vecLpNorm_nonneg p _))

/-- **Theorem 3.2** (`\label{eq:38}`, L497–532): if `M` has the
row $\mathcal{W}$-property, `η < 1`, and `A, B ∈ perturbationNeighborhood p M η`, then for any
`q_bar` and `p_bar`, `EVLCP(A, q_bar)` and `EVLCP(B, p_bar)` have unique solutions `x_star` and
`y_star`, and any solutions satisfy
`‖x_star - y_star‖_p ≤ (∑ i, τ_i(M) ‖A_i - B_i‖_p) (∑ i, τ_i(M) ‖p_bar_i‖_p) +`
`∑ i, τ_i(M) ‖q_bar_i - p_bar_i‖_p`. -/
theorem theorem_3_2 (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M A B : Fin (k + 1) → Matrix ι ι ℝ} {η : ℝ}
    (hM : HasRowWProperty M) (hη : η < 1)
    (hA : A ∈ perturbationNeighborhood p M η) (hB : B ∈ perturbationNeighborhood p M η)
    (q_bar p_bar : Fin (k + 1) → (ι → ℝ)) :
    (∃! x_star : ι → ℝ, IsEVLCPSolution A q_bar x_star) ∧
    (∃! y_star : ι → ℝ, IsEVLCPSolution B p_bar y_star) ∧
    ∀ x_star y_star : ι → ℝ,
      IsEVLCPSolution A q_bar x_star → IsEVLCPSolution B p_bar y_star →
      vecLpNorm p (x_star - y_star) ≤
        (∑ i : Fin (k + 1), tauConst p M η i * matLpNorm p (A i - B i)) *
          (∑ i : Fin (k + 1), tauConst p M η i * vecLpNorm p (p_bar i)) +
        ∑ i : Fin (k + 1), tauConst p M η i * vecLpNorm p (q_bar i - p_bar i) := by
  have hAW : HasRowWProperty A := lemma_3_1_part1 p hM hη hA
  have hBW : HasRowWProperty B := lemma_3_1_part1 p hM hη hB
  refine ⟨hAW.existsUnique_isEVLCPSolution q_bar, hBW.existsUnique_isEVLCPSolution p_bar, ?_⟩
  intro x_star y_star hx hy
  have hτ_nn : ∀ i : Fin (k + 1), 0 ≤ tauConst p M η i := tauConst_nonneg p M hη
  have hy_bound : vecLpNorm p y_star ≤
      ∑ i : Fin (k + 1), tauConst p M η i * vecLpNorm p (p_bar i) := by
    refine (evlcp_solution_norm_le_sum_alphaConst_mul p hBW hy).trans ?_
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (lemma_3_1_part2 p hM hη hB i) (vecLpNorm_nonneg p _)
  have heq39 : vecLpNorm p (x_star - y_star) ≤
      ∑ i : Fin (k + 1),
        tauConst p M η i *
          (matLpNorm p (A i - B i) * vecLpNorm p y_star + vecLpNorm p (q_bar i - p_bar i)) := by
    refine (evlcp_solution_sub_bound_eq_33 p hAW hx hy).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hterm : vecLpNorm p ((B i - A i) *ᵥ y_star + (p_bar i - q_bar i)) ≤
        matLpNorm p (A i - B i) * vecLpNorm p y_star + vecLpNorm p (q_bar i - p_bar i) := by
      calc
        vecLpNorm p ((B i - A i) *ᵥ y_star + (p_bar i - q_bar i))
          ≤ vecLpNorm p ((B i - A i) *ᵥ y_star) + vecLpNorm p (p_bar i - q_bar i) :=
          vecLpNorm_add_le p _ _
        _ ≤ matLpNorm p (B i - A i) * vecLpNorm p y_star + vecLpNorm p (p_bar i - q_bar i) :=
          add_le_add (vecLpNorm_mulVec_le p _ _) le_rfl
        _ = matLpNorm p (A i - B i) * vecLpNorm p y_star + vecLpNorm p (q_bar i - p_bar i) := by
          rw [matLpNorm_sub_rev, vecLpNorm_sub_rev]
    exact mul_le_mul (lemma_3_1_part2 p hM hη hA i) hterm (vecLpNorm_nonneg p _) (hτ_nn i)
  calc
    vecLpNorm p (x_star - y_star)
      ≤ ∑ i : Fin (k + 1),
          tauConst p M η i *
            (matLpNorm p (A i - B i) * vecLpNorm p y_star + vecLpNorm p (q_bar i - p_bar i)) :=
      heq39
    _ = (∑ i : Fin (k + 1), tauConst p M η i * matLpNorm p (A i - B i)) * vecLpNorm p y_star +
          ∑ i : Fin (k + 1), tauConst p M η i * vecLpNorm p (q_bar i - p_bar i) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ (∑ i : Fin (k + 1), tauConst p M η i * matLpNorm p (A i - B i)) *
          (∑ i : Fin (k + 1), tauConst p M η i * vecLpNorm p (p_bar i)) +
          ∑ i : Fin (k + 1), tauConst p M η i * vecLpNorm p (q_bar i - p_bar i) := by
      refine add_le_add (mul_le_mul_of_nonneg_left hy_bound ?_) le_rfl
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hτ_nn i) (matLpNorm_nonneg p _)

/-- Unique solvability of `VLCP(M, q)` when `(I, M_1, ..., M_k)` has the row
$\mathcal{W}$-property. -/
theorem HasRowWProperty.existsUnique_isVLCPSolution
    {M : Fin k → Matrix ι ι ℝ} (hM : HasRowWProperty (vlcpBlockMatrix M))
    (q : Fin k → (ι → ℝ)) :
    ∃! x : ι → ℝ, IsVLCPSolution M q x := by
  simp only [isVLCPSolution_def]
  exact hM.existsUnique_isEVLCPSolution (vlcpBlockVec q)

/-- **Theorem 3.3(i)** (L583–593): if `vlcpBlockMatrix M = (I, M_1, ..., M_k)` has the row
$\mathcal{W}$-property, then for any `q, q_tilde : Fin k → (ι → ℝ)`, `VLCP(M, q)` and
`VLCP(M, q_tilde)` have unique solutions `x_star` and `y_star`, and any solutions satisfy
`‖x_star - y_star‖_p ≤ ∑ i : Fin k, tildeAlphaConst p M i * ‖q_tilde_i - q_i‖_p`. -/
theorem theorem_3_3_part1 (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M : Fin k → Matrix ι ι ℝ} (hM : HasRowWProperty (vlcpBlockMatrix M))
    (q q_tilde : Fin k → (ι → ℝ)) :
    (∃! x_star : ι → ℝ, IsVLCPSolution M q x_star) ∧
    (∃! y_star : ι → ℝ, IsVLCPSolution M q_tilde y_star) ∧
    ∀ x_star y_star : ι → ℝ,
      IsVLCPSolution M q x_star → IsVLCPSolution M q_tilde y_star →
      vecLpNorm p (x_star - y_star) ≤
        ∑ i : Fin k, tildeAlphaConst p M i * vecLpNorm p (q_tilde i - q i) := by
  refine ⟨hM.existsUnique_isVLCPSolution q, hM.existsUnique_isVLCPSolution q_tilde, ?_⟩
  intro x_star y_star hx hy
  rw [isVLCPSolution_def] at hx hy
  have h31 := (theorem_3_1 p hM (vlcpBlockVec q) (vlcpBlockVec q_tilde)).2.2 x_star y_star hx hy
  refine h31.trans_eq ?_
  rw [Fin.sum_univ_succ, vlcpBlockVec_zero, vlcpBlockVec_zero, sub_self, vecLpNorm_zero,
    mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vlcpBlockVec_succ, vlcpBlockVec_succ, tildeAlphaConst_def]

/-- Solution norm bound for `VLCP(B, p_hat)` (L567–572): since `0` solves `VLCP(B, (p_hat)_+)`,
any solution `y_star` of `VLCP(B, p_hat)` satisfies
`‖y_star‖_p ≤ ∑ i : Fin k, tildeAlphaConst p B i * ‖(-p_hat_i)_+‖_p`. -/
theorem vlcp_solution_norm_le_sum_tildeAlphaConst_mul_vecPosPart_neg (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {B : Fin k → Matrix ι ι ℝ} (hB : HasRowWProperty (vlcpBlockMatrix B))
    {p_hat : Fin k → (ι → ℝ)} {y_star : ι → ℝ} (hy : IsVLCPSolution B p_hat y_star) :
    vecLpNorm p y_star ≤
      ∑ i : Fin k, tildeAlphaConst p B i * vecLpNorm p (vecPosPart (-p_hat i)) := by
  have h0 : IsVLCPSolution B (fun i ↦ vecPosPart (p_hat i)) 0 :=
    isVLCPSolution_zero_vecPosPart B p_hat
  have hbound :=
    (theorem_3_3_part1 p hB p_hat (fun i ↦ vecPosPart (p_hat i))).2.2 y_star 0 hy h0
  simpa [vecPosPart_sub_self] using hbound

/-- Membership in `vlcpPerturbationNeighborhood` is equivalent to membership of `vlcpBlockMatrix`
in `perturbationNeighborhood`. -/
theorem mem_vlcpPerturbationNeighborhood_iff_vlcpBlockMatrix (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M A : Fin k → Matrix ι ι ℝ} {η : ℝ} :
    A ∈ vlcpPerturbationNeighborhood p M η ↔
      vlcpBlockMatrix A ∈ perturbationNeighborhood p (vlcpBlockMatrix M) η := by
  rw [mem_vlcpPerturbationNeighborhood_iff, mem_perturbationNeighborhood_iff, Fin.sum_univ_succ]
  simp [tildeAlphaConst_def]

/-- **Theorem 3.3(ii)** (L594–611): if `vlcpBlockMatrix M = (I, M_1, ..., M_k)` has the row
$\mathcal{W}$-property and `η < 1`, then:
1. every `A ∈ vlcpPerturbationNeighborhood p M η` has `HasRowWProperty (vlcpBlockMatrix A)` and
   `tildeAlphaConst p A i ≤ tildeTauConst p M η i`;
2. for any `A, B ∈ vlcpPerturbationNeighborhood p M η` and `q_hat, p_hat : Fin k → (ι → ℝ)`,
   `VLCP(A, q_hat)` and `VLCP(B, p_hat)` have unique solutions `x_star` and `y_star`, and
   `‖x_star - y_star‖_p ≤ (∑ i, tildeTau_i(M) ‖A_i - B_i‖_p) *`
   `(∑ i, tildeTau_i(M) ‖(-p_hat_i)_+‖_p) + ∑ i, tildeTau_i(M) ‖q_hat_i - p_hat_i‖_p`. -/
theorem theorem_3_3_part2 (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M A B : Fin k → Matrix ι ι ℝ} {η : ℝ}
    (hM : HasRowWProperty (vlcpBlockMatrix M)) (hη : η < 1)
    (hA : A ∈ vlcpPerturbationNeighborhood p M η)
    (hB : B ∈ vlcpPerturbationNeighborhood p M η)
    (q_hat p_hat : Fin k → (ι → ℝ)) :
    HasRowWProperty (vlcpBlockMatrix A) ∧
    HasRowWProperty (vlcpBlockMatrix B) ∧
    (∀ i : Fin k, tildeAlphaConst p A i ≤ tildeTauConst p M η i) ∧
    (∃! x_star : ι → ℝ, IsVLCPSolution A q_hat x_star) ∧
    (∃! y_star : ι → ℝ, IsVLCPSolution B p_hat y_star) ∧
    ∀ x_star y_star : ι → ℝ,
      IsVLCPSolution A q_hat x_star → IsVLCPSolution B p_hat y_star →
      vecLpNorm p (x_star - y_star) ≤
        (∑ i : Fin k, tildeTauConst p M η i * matLpNorm p (A i - B i)) *
          (∑ i : Fin k, tildeTauConst p M η i * vecLpNorm p (vecPosPart (-p_hat i))) +
        ∑ i : Fin k, tildeTauConst p M η i * vecLpNorm p (q_hat i - p_hat i) := by
  have hA' : vlcpBlockMatrix A ∈ perturbationNeighborhood p (vlcpBlockMatrix M) η :=
    (mem_vlcpPerturbationNeighborhood_iff_vlcpBlockMatrix p).mp hA
  have hB' : vlcpBlockMatrix B ∈ perturbationNeighborhood p (vlcpBlockMatrix M) η :=
    (mem_vlcpPerturbationNeighborhood_iff_vlcpBlockMatrix p).mp hB
  have hAW : HasRowWProperty (vlcpBlockMatrix A) := lemma_3_1_part1 p hM hη hA'
  have hBW : HasRowWProperty (vlcpBlockMatrix B) := lemma_3_1_part1 p hM hη hB'
  have hαA : ∀ i : Fin k, tildeAlphaConst p A i ≤ tildeTauConst p M η i := fun i ↦ by
    rw [tildeAlphaConst_def, tildeTauConst_def, tildeAlphaConst_def, ← tauConst_def]
    exact lemma_3_1_part2 p hM hη hA' i.succ
  have hαB : ∀ i : Fin k, tildeAlphaConst p B i ≤ tildeTauConst p M η i := fun i ↦ by
    rw [tildeAlphaConst_def, tildeTauConst_def, tildeAlphaConst_def, ← tauConst_def]
    exact lemma_3_1_part2 p hM hη hB' i.succ
  refine ⟨hAW, hBW, hαA, hAW.existsUnique_isVLCPSolution q_hat,
    hBW.existsUnique_isVLCPSolution p_hat, ?_⟩
  intro x_star y_star hx hy
  have hτ_nn : ∀ i : Fin k, 0 ≤ tildeTauConst p M η i := tildeTauConst_nonneg p M hη
  have hy_bound : vecLpNorm p y_star ≤
      ∑ i : Fin k, tildeTauConst p M η i * vecLpNorm p (vecPosPart (-p_hat i)) := by
    refine (vlcp_solution_norm_le_sum_tildeAlphaConst_mul_vecPosPart_neg p hBW hy).trans ?_
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hαB i) (vecLpNorm_nonneg p _)
  rw [isVLCPSolution_def] at hx hy
  have h33 := evlcp_solution_sub_bound_eq_33 p hAW hx hy
  rw [Fin.sum_univ_succ, vlcpBlockMatrix_zero, vlcpBlockMatrix_zero, sub_self, zero_mulVec,
    vlcpBlockVec_zero, vlcpBlockVec_zero, sub_self, add_zero, vecLpNorm_zero, mul_zero,
    zero_add] at h33
  have hstep : vecLpNorm p (x_star - y_star) ≤
      ∑ i : Fin k,
        tildeTauConst p M η i *
          (matLpNorm p (A i - B i) * vecLpNorm p y_star + vecLpNorm p (q_hat i - p_hat i)) := by
    refine h33.trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [vlcpBlockMatrix_succ, vlcpBlockMatrix_succ, vlcpBlockVec_succ, vlcpBlockVec_succ,
      ← tildeAlphaConst_def]
    have hterm : vecLpNorm p ((B i - A i) *ᵥ y_star + (p_hat i - q_hat i)) ≤
        matLpNorm p (A i - B i) * vecLpNorm p y_star + vecLpNorm p (q_hat i - p_hat i) := by
      calc
        vecLpNorm p ((B i - A i) *ᵥ y_star + (p_hat i - q_hat i))
          ≤ vecLpNorm p ((B i - A i) *ᵥ y_star) + vecLpNorm p (p_hat i - q_hat i) :=
          vecLpNorm_add_le p _ _
        _ ≤ matLpNorm p (B i - A i) * vecLpNorm p y_star + vecLpNorm p (p_hat i - q_hat i) :=
          add_le_add (vecLpNorm_mulVec_le p _ _) le_rfl
        _ = matLpNorm p (A i - B i) * vecLpNorm p y_star + vecLpNorm p (q_hat i - p_hat i) := by
          rw [matLpNorm_sub_rev, vecLpNorm_sub_rev]
    exact mul_le_mul (hαA i) hterm (vecLpNorm_nonneg p _) (hτ_nn i)
  calc
    vecLpNorm p (x_star - y_star)
      ≤ ∑ i : Fin k,
          tildeTauConst p M η i *
            (matLpNorm p (A i - B i) * vecLpNorm p y_star + vecLpNorm p (q_hat i - p_hat i)) :=
      hstep
    _ = (∑ i : Fin k, tildeTauConst p M η i * matLpNorm p (A i - B i)) * vecLpNorm p y_star +
          ∑ i : Fin k, tildeTauConst p M η i * vecLpNorm p (q_hat i - p_hat i) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ (∑ i : Fin k, tildeTauConst p M η i * matLpNorm p (A i - B i)) *
          (∑ i : Fin k, tildeTauConst p M η i * vecLpNorm p (vecPosPart (-p_hat i))) +
          ∑ i : Fin k, tildeTauConst p M η i * vecLpNorm p (q_hat i - p_hat i) := by
      refine add_le_add (mul_le_mul_of_nonneg_left hy_bound ?_) le_rfl
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hτ_nn i) (matLpNorm_nonneg p _)

/-- **Theorem 3.3** (L578–612): combined statement of Theorem 3.3(i) and Theorem 3.3(ii). -/
theorem theorem_3_3 (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M : Fin k → Matrix ι ι ℝ} (hM : HasRowWProperty (vlcpBlockMatrix M)) :
    (∀ q q_tilde : Fin k → (ι → ℝ),
      (∃! x_star : ι → ℝ, IsVLCPSolution M q x_star) ∧
      (∃! y_star : ι → ℝ, IsVLCPSolution M q_tilde y_star) ∧
      ∀ x_star y_star : ι → ℝ,
        IsVLCPSolution M q x_star → IsVLCPSolution M q_tilde y_star →
        vecLpNorm p (x_star - y_star) ≤
          ∑ i : Fin k, tildeAlphaConst p M i * vecLpNorm p (q_tilde i - q i)) ∧
    (∀ {η : ℝ} {A B : Fin k → Matrix ι ι ℝ},
      η < 1 →
      A ∈ vlcpPerturbationNeighborhood p M η →
      B ∈ vlcpPerturbationNeighborhood p M η →
      ∀ q_hat p_hat : Fin k → (ι → ℝ),
        HasRowWProperty (vlcpBlockMatrix A) ∧
        HasRowWProperty (vlcpBlockMatrix B) ∧
        (∀ i : Fin k, tildeAlphaConst p A i ≤ tildeTauConst p M η i) ∧
        (∃! x_star : ι → ℝ, IsVLCPSolution A q_hat x_star) ∧
        (∃! y_star : ι → ℝ, IsVLCPSolution B p_hat y_star) ∧
        ∀ x_star y_star : ι → ℝ,
          IsVLCPSolution A q_hat x_star → IsVLCPSolution B p_hat y_star →
          vecLpNorm p (x_star - y_star) ≤
            (∑ i : Fin k, tildeTauConst p M η i * matLpNorm p (A i - B i)) *
              (∑ i : Fin k, tildeTauConst p M η i * vecLpNorm p (vecPosPart (-p_hat i))) +
            ∑ i : Fin k, tildeTauConst p M η i * vecLpNorm p (q_hat i - p_hat i)) :=
  ⟨fun q q_tilde ↦ theorem_3_3_part1 p hM q q_tilde,
    fun hη hA hB q_hat p_hat ↦ theorem_3_3_part2 p hM hη hA hB q_hat p_hat⟩

end Section3_1

/-! ### Classical LCP Specialization: Remarks 3.1–3.2 and Section 1 Lemmas 1.1–1.2 -/

section ClassicalLCP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sznajder–Gowda (1995) single-block bridge** (`Perturbation_bounds_of_EVLCP.tex:615-617`):
the block matrix $\mathbf{M} = (I, M)$ has the row $\mathcal{W}$-property if and only if $M$ is a
$P$-matrix. -/
theorem hasRowWProperty_vlcpBlockMatrix_fin_one_iff_isPMatrix (M : Matrix ι ι ℝ) :
    HasRowWProperty (vlcpBlockMatrix (fun _ : Fin 1 ↦ M)) ↔ M.IsPMatrix := by
  constructor
  · intro hW
    rw [hasRowWProperty_def] at hW
    rw [Matrix.isPMatrix_iff_forall_exists_mul_mulVec_pos]
    intro x hx
    by_contra hno; push Not at hno
    have hmin :
        ∀ s, vecMin (fun i ↦ vlcpBlockMatrix (fun _ : Fin 1 ↦ M) i *ᵥ x) s ≤ 0 := fun s ↦ by
      rw [vecMin_le_iff]
      rcases le_or_gt (x s) 0 with hxs | hxs
      · exact ⟨0, by simpa using hxs⟩
      · exact ⟨1, by simpa using nonpos_of_mul_nonpos_right (hno s) hxs⟩
    have hmax :
        ∀ s, 0 ≤ vecMax (fun i ↦ vlcpBlockMatrix (fun _ : Fin 1 ↦ M) i *ᵥ x) s := fun s ↦ by
      rw [le_vecMax_iff]
      rcases le_or_gt 0 (x s) with hxs | hxs
      · exact ⟨0, by simpa using hxs⟩
      · exact ⟨1, by simpa using nonneg_of_mul_nonpos_right (hno s) hxs⟩
    exact hx (hW x hmin hmax)
  · intro hP
    rw [hasRowWProperty_def]
    intro x hmin hmax
    by_contra hx
    obtain ⟨s, hs⟩ := hP.exists_mul_mulVec_pos hx
    obtain ⟨i₁, hi₁⟩ := vecMin_le_iff.mp (hmin s)
    obtain ⟨i₂, hi₂⟩ := le_vecMax_iff.mp (hmax s)
    have hxs_le : x s ≤ 0 ∨ (M *ᵥ x) s ≤ 0 := by
      refine Fin.cases (fun h ↦ Or.inl (by simpa using h))
        (fun j h ↦ Or.inr (by simpa using h)) i₁ hi₁
    have hxs_ge : 0 ≤ x s ∨ 0 ≤ (M *ᵥ x) s := by
      refine Fin.cases (fun h ↦ Or.inl (by simpa using h))
        (fun j h ↦ Or.inr (by simpa using h)) i₂ hi₂
    rcases hxs_le with h1 | h1 <;> rcases hxs_ge with h2 | h2
    · have h0 : x s = 0 := le_antisymm h1 h2
      rw [h0, zero_mul] at hs; exact lt_irrefl 0 hs
    · nlinarith
    · nlinarith
    · have h0 : (M *ᵥ x) s = 0 := le_antisymm h1 h2
      rw [h0, mul_zero] at hs; exact lt_irrefl 0 hs

/-- **Lemma 1.2(a)** (`Perturbation_bounds_of_EVLCP.tex:145-153`, Theorem 2.8(a) of Chen and Xiang
2007): if $M$ is a $P$-matrix, then for any $q, \tilde{q} \in \mathbb{R}^\iota$,
$\mathrm{LCP}(M, q)$ and $\mathrm{LCP}(M, \tilde{q})$ have unique solutions $x^*$ and $y^*$, and
$\|x^* - y^*\|_p \le \beta_p(M) \|\tilde{q} - q\|_p$. -/
theorem lemma_1_2_a (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) (q q_tilde : ι → ℝ) :
    (∃! x_star : ι → ℝ, IsLCPSolution M q x_star) ∧
    (∃! y_star : ι → ℝ, IsLCPSolution M q_tilde y_star) ∧
    ∀ x_star y_star : ι → ℝ,
      IsLCPSolution M q x_star → IsLCPSolution M q_tilde y_star →
      vecLpNorm p (x_star - y_star) ≤ betaConst p M * vecLpNorm p (q_tilde - q) := by
  have hW : HasRowWProperty (vlcpBlockMatrix (fun _ : Fin 1 ↦ M)) :=
    (hasRowWProperty_vlcpBlockMatrix_fin_one_iff_isPMatrix M).mpr hM
  refine ⟨hM.existsUnique_isLCPSolution q, hM.existsUnique_isLCPSolution q_tilde, ?_⟩
  intro x_star y_star hx hy
  have hx' : IsVLCPSolution (fun _ : Fin 1 ↦ M) (fun _ : Fin 1 ↦ q) x_star :=
    (isVLCPSolution_fin_one_iff_isLCPSolution M q x_star).mpr hx
  have hy' : IsVLCPSolution (fun _ : Fin 1 ↦ M) (fun _ : Fin 1 ↦ q_tilde) y_star :=
    (isVLCPSolution_fin_one_iff_isLCPSolution M q_tilde y_star).mpr hy
  have h33 :=
    (theorem_3_3_part1 p hW (fun _ : Fin 1 ↦ q) (fun _ : Fin 1 ↦ q_tilde)).2.2
      x_star y_star hx' hy'
  simpa [← betaConst_eq_tildeAlphaConst_fin_one p M] using h33

/-- **Remark 3.1** (`Perturbation_bounds_of_EVLCP.tex:395-400`): taking $k = 1$ and $M_0 = I$ gives
$\beta_p(M) = \alpha_1((I, M)) = \tilde{\alpha}_1(M)$, and taking $q_0 = \tilde{q}_0 = 0$ reduces
the EVLCP perturbation bound (3.4) of Theorem 3.1 to the Chen–Xiang LCP bound of Lemma 1.2(a). -/
theorem remark_3_1 (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) (q q_tilde : ι → ℝ) :
    betaConst p M = alphaConst p (vlcpBlockMatrix (fun _ : Fin 1 ↦ M)) 1 ∧
    (∃! x_star : ι → ℝ, IsLCPSolution M q x_star) ∧
    (∃! y_star : ι → ℝ, IsLCPSolution M q_tilde y_star) ∧
    ∀ x_star y_star : ι → ℝ,
      IsLCPSolution M q x_star → IsLCPSolution M q_tilde y_star →
      vecLpNorm p (x_star - y_star) ≤ betaConst p M * vecLpNorm p (q_tilde - q) := by
  have hβ : betaConst p M = alphaConst p (vlcpBlockMatrix (fun _ : Fin 1 ↦ M)) 1 := by
    rw [betaConst_eq_tildeAlphaConst_fin_one p M, tildeAlphaConst_def]
    rfl
  exact ⟨hβ, lemma_1_2_a p hM q q_tilde⟩

/-- Solution norm bound for $\mathrm{LCP}(M, q)$ when $M$ is a $P$-matrix: any solution $x^*$
satisfies $\|x^*\|_p \le \beta_p(M) \|(-q)_+\|_p$. -/
theorem lcp_solution_norm_le_betaConst_mul_vecPosPart_neg (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) {q x_star : ι → ℝ}
    (hx : IsLCPSolution M q x_star) :
    vecLpNorm p x_star ≤ betaConst p M * vecLpNorm p (vecPosPart (-q)) := by
  have hW : HasRowWProperty (vlcpBlockMatrix (fun _ : Fin 1 ↦ M)) :=
    (hasRowWProperty_vlcpBlockMatrix_fin_one_iff_isPMatrix M).mpr hM
  have hx' : IsVLCPSolution (fun _ : Fin 1 ↦ M) (fun _ : Fin 1 ↦ q) x_star :=
    (isVLCPSolution_fin_one_iff_isLCPSolution M q x_star).mpr hx
  have hbound := vlcp_solution_norm_le_sum_tildeAlphaConst_mul_vecPosPart_neg p hW hx'
  simpa [← betaConst_eq_tildeAlphaConst_fin_one p M] using hbound

/-- **Lemma 1.2(b)** (`Perturbation_bounds_of_EVLCP.tex:154-163`, Theorem 2.8(b) of Chen and Xiang
2007): when $M$ is a $P$-matrix and $\beta_p(M) \|\tilde{M} - M\|_p < 1$, $\tilde{M}$ is a
$P$-matrix, $\mathrm{LCP}(M, q)$ and $\mathrm{LCP}(\tilde{M}, \tilde{q})$ have unique solutions
$x^*$ and $y^*$, and any solutions satisfy both the residual bound in terms of $\|x^*\|_p$ and the
a priori bound in terms of $\beta_p(M) \|(-q)_+\|_p$. -/
theorem lemma_1_2_b (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M M_tilde : Matrix ι ι ℝ} (hM : M.IsPMatrix)
    (hη : betaConst p M * matLpNorm p (M_tilde - M) < 1)
    (q q_tilde : ι → ℝ) :
    M_tilde.IsPMatrix ∧
    (∃! x_star : ι → ℝ, IsLCPSolution M q x_star) ∧
    (∃! y_star : ι → ℝ, IsLCPSolution M_tilde q_tilde y_star) ∧
    ∀ x_star y_star : ι → ℝ,
      IsLCPSolution M q x_star → IsLCPSolution M_tilde q_tilde y_star →
      vecLpNorm p (x_star - y_star) ≤
        (betaConst p M / (1 - betaConst p M * matLpNorm p (M_tilde - M))) *
          (matLpNorm p (M_tilde - M) * vecLpNorm p x_star + vecLpNorm p (q_tilde - q)) ∧
      vecLpNorm p (x_star - y_star) ≤
        (betaConst p M / (1 - betaConst p M * matLpNorm p (M_tilde - M))) *
          (matLpNorm p (M_tilde - M) * betaConst p M * vecLpNorm p (vecPosPart (-q)) +
            vecLpNorm p (q_tilde - q)) := by
  let η : ℝ := betaConst p M * matLpNorm p (M_tilde - M)
  have hW : HasRowWProperty (vlcpBlockMatrix (fun _ : Fin 1 ↦ M)) :=
    (hasRowWProperty_vlcpBlockMatrix_fin_one_iff_isPMatrix M).mpr hM
  have hmem_tilde :
      (fun _ : Fin 1 ↦ M_tilde) ∈
        vlcpPerturbationNeighborhood p (fun _ : Fin 1 ↦ M) η := by
    rw [mem_vlcpPerturbationNeighborhood_iff]
    simp [η, ← betaConst_eq_tildeAlphaConst_fin_one p M]
  have hmem_M :
      (fun _ : Fin 1 ↦ M) ∈
        vlcpPerturbationNeighborhood p (fun _ : Fin 1 ↦ M) η := by
    rw [mem_vlcpPerturbationNeighborhood_iff]
    simp only [Fin.sum_univ_one, sub_self, matLpNorm_zero, mul_zero]
    exact mul_nonneg (betaConst_nonneg p M) (matLpNorm_nonneg p (M_tilde - M))
  have h33 := theorem_3_3_part2 p hW hη hmem_tilde hmem_M
    (fun _ : Fin 1 ↦ q_tilde) (fun _ : Fin 1 ↦ q)
  have hM_tilde_P : M_tilde.IsPMatrix :=
    (hasRowWProperty_vlcpBlockMatrix_fin_one_iff_isPMatrix M_tilde).mp h33.1
  refine ⟨hM_tilde_P, hM.existsUnique_isLCPSolution q,
    hM_tilde_P.existsUnique_isLCPSolution q_tilde, ?_⟩
  intro x_star y_star hx hy
  have hx_vlcp : IsVLCPSolution (fun _ : Fin 1 ↦ M) (fun _ : Fin 1 ↦ q) x_star :=
    (isVLCPSolution_fin_one_iff_isLCPSolution M q x_star).mpr hx
  have hy_vlcp : IsVLCPSolution (fun _ : Fin 1 ↦ M_tilde) (fun _ : Fin 1 ↦ q_tilde) y_star :=
    (isVLCPSolution_fin_one_iff_isLCPSolution M_tilde q_tilde y_star).mpr hy
  have hβ_tilde : betaConst p M_tilde ≤
      betaConst p M / (1 - betaConst p M * matLpNorm p (M_tilde - M)) := by
    have h0 := h33.2.2.1 0
    rw [← betaConst_eq_tildeAlphaConst_fin_one p M_tilde, tildeTauConst_def,
      ← betaConst_eq_tildeAlphaConst_fin_one p M] at h0
    rw [div_eq_inv_mul]
    exact h0
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη
  have hfac_nn : 0 ≤ betaConst p M / (1 - η) := div_nonneg (betaConst_nonneg p M) h1η_pos.le
  have hbound_x :
      vecLpNorm p (x_star - y_star) ≤
        (betaConst p M / (1 - η)) *
          (matLpNorm p (M_tilde - M) * vecLpNorm p x_star + vecLpNorm p (q_tilde - q)) := by
    rw [vecLpNorm_sub_rev]
    rw [isVLCPSolution_def] at hx_vlcp hy_vlcp
    have heq33 := evlcp_solution_sub_bound_eq_33 p h33.1 hy_vlcp hx_vlcp
    rw [Fin.sum_univ_succ, vlcpBlockMatrix_zero, vlcpBlockMatrix_zero, sub_self, zero_mulVec,
      vlcpBlockVec_zero, vlcpBlockVec_zero, sub_self, add_zero, vecLpNorm_zero, mul_zero,
      zero_add, Fin.sum_univ_one, vlcpBlockMatrix_succ, vlcpBlockMatrix_succ,
      vlcpBlockVec_succ, vlcpBlockVec_succ, ← tildeAlphaConst_def,
      ← betaConst_eq_tildeAlphaConst_fin_one p M_tilde] at heq33
    have hinner : vecLpNorm p ((M - M_tilde) *ᵥ x_star + (q - q_tilde)) ≤
        matLpNorm p (M_tilde - M) * vecLpNorm p x_star + vecLpNorm p (q_tilde - q) := by
      calc
        vecLpNorm p ((M - M_tilde) *ᵥ x_star + (q - q_tilde))
          ≤ vecLpNorm p ((M - M_tilde) *ᵥ x_star) + vecLpNorm p (q - q_tilde) :=
          vecLpNorm_add_le p _ _
        _ ≤ matLpNorm p (M - M_tilde) * vecLpNorm p x_star + vecLpNorm p (q - q_tilde) :=
          add_le_add (vecLpNorm_mulVec_le p _ _) le_rfl
        _ = matLpNorm p (M_tilde - M) * vecLpNorm p x_star + vecLpNorm p (q_tilde - q) := by
          rw [matLpNorm_sub_rev, vecLpNorm_sub_rev]
    exact heq33.trans (mul_le_mul hβ_tilde hinner (vecLpNorm_nonneg p _) hfac_nn)
  have hx_norm : vecLpNorm p x_star ≤ betaConst p M * vecLpNorm p (vecPosPart (-q)) :=
    lcp_solution_norm_le_betaConst_mul_vecPosPart_neg p hM hx
  have hbound_q :
      vecLpNorm p (x_star - y_star) ≤
        (betaConst p M / (1 - η)) *
          (matLpNorm p (M_tilde - M) * betaConst p M * vecLpNorm p (vecPosPart (-q)) +
            vecLpNorm p (q_tilde - q)) := by
    refine hbound_x.trans (mul_le_mul_of_nonneg_left ?_ hfac_nn)
    rw [mul_assoc]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hx_norm (matLpNorm_nonneg p (M_tilde - M))) le_rfl
  exact ⟨hbound_x, hbound_q⟩

/-- **Remark 3.2** (`Perturbation_bounds_of_EVLCP.tex:614-621` and `154-163`): when $k = 1$,
$\mathbf{M} = (I, M)$ has the row $\mathcal{W}$-property if and only if $M$ is a $P$-matrix,
$\beta_p(M) = \tilde{\alpha}_1(M)$, and Theorem 3.3(ii) reduces to the two-matrix Chen–Xiang
perturbation bound of Lemma 1.2(b) on
$\mathcal{M}_\eta = \{A \mid \beta_p(M) \|A - M\|_p \le \eta\}$. -/
theorem remark_3_2 (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M M_bar M_hat : Matrix ι ι ℝ} {η : ℝ}
    (hM : M.IsPMatrix) (hη : η < 1)
    (hM_bar : betaConst p M * matLpNorm p (M_bar - M) ≤ η)
    (hM_hat : betaConst p M * matLpNorm p (M_hat - M) ≤ η)
    (q_bar q_hat : ι → ℝ) :
    M_bar.IsPMatrix ∧
    M_hat.IsPMatrix ∧
    betaConst p M_bar ≤ (1 - η)⁻¹ * betaConst p M ∧
    (∃! x : ι → ℝ, IsLCPSolution M_bar q_bar x) ∧
    (∃! y : ι → ℝ, IsLCPSolution M_hat q_hat y) ∧
    ∀ x y : ι → ℝ,
      IsLCPSolution M_bar q_bar x → IsLCPSolution M_hat q_hat y →
      vecLpNorm p (x - y) ≤
        (betaConst p M ^ 2 / (1 - η) ^ 2) *
          vecLpNorm p (vecPosPart (-q_hat)) * matLpNorm p (M_bar - M_hat) +
        (betaConst p M / (1 - η)) * vecLpNorm p (q_bar - q_hat) := by
  have hW : HasRowWProperty (vlcpBlockMatrix (fun _ : Fin 1 ↦ M)) :=
    (hasRowWProperty_vlcpBlockMatrix_fin_one_iff_isPMatrix M).mpr hM
  have hA : (fun _ : Fin 1 ↦ M_bar) ∈ vlcpPerturbationNeighborhood p (fun _ : Fin 1 ↦ M) η := by
    rw [mem_vlcpPerturbationNeighborhood_iff]
    simpa [← betaConst_eq_tildeAlphaConst_fin_one p M] using hM_bar
  have hB : (fun _ : Fin 1 ↦ M_hat) ∈ vlcpPerturbationNeighborhood p (fun _ : Fin 1 ↦ M) η := by
    rw [mem_vlcpPerturbationNeighborhood_iff]
    simpa [← betaConst_eq_tildeAlphaConst_fin_one p M] using hM_hat
  have h33 := theorem_3_3_part2 p hW hη hA hB (fun _ : Fin 1 ↦ q_bar) (fun _ : Fin 1 ↦ q_hat)
  have hP_bar : M_bar.IsPMatrix :=
    (hasRowWProperty_vlcpBlockMatrix_fin_one_iff_isPMatrix M_bar).mp h33.1
  have hP_hat : M_hat.IsPMatrix :=
    (hasRowWProperty_vlcpBlockMatrix_fin_one_iff_isPMatrix M_hat).mp h33.2.1
  have hβ_bar : betaConst p M_bar ≤ (1 - η)⁻¹ * betaConst p M := by
    have h0 := h33.2.2.1 0
    rwa [← betaConst_eq_tildeAlphaConst_fin_one p M_bar, tildeTauConst_def,
      ← betaConst_eq_tildeAlphaConst_fin_one p M] at h0
  refine ⟨hP_bar, hP_hat, hβ_bar, hP_bar.existsUnique_isLCPSolution q_bar,
    hP_hat.existsUnique_isLCPSolution q_hat, ?_⟩
  intro x y hx hy
  have hx' : IsVLCPSolution (fun _ : Fin 1 ↦ M_bar) (fun _ : Fin 1 ↦ q_bar) x :=
    (isVLCPSolution_fin_one_iff_isLCPSolution M_bar q_bar x).mpr hx
  have hy' : IsVLCPSolution (fun _ : Fin 1 ↦ M_hat) (fun _ : Fin 1 ↦ q_hat) y :=
    (isVLCPSolution_fin_one_iff_isLCPSolution M_hat q_hat y).mpr hy
  have hbound := h33.2.2.2.2.2 x y hx' hy'
  simp only [Fin.sum_univ_one, tildeTauConst_def,
    ← betaConst_eq_tildeAlphaConst_fin_one p M] at hbound
  refine hbound.trans_eq ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  ring

/-! ### Section 1: Classical Mathias–Pang Bounds in Terms of $c(M)$ (Lemma 1.1) -/

omit [DecidableEq ι] in
private lemma continuous_finset_sup'_mul_mulVec (M : Matrix ι ι ℝ) (s : Finset ι) :
    ∀ hs : s.Nonempty, Continuous (fun x : ι → ℝ ↦ s.sup' hs (fun i ↦ x i * (M *ᵥ x) i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
  | cons a s ha ih =>
    intro hs
    have hterm : Continuous (fun x : ι → ℝ ↦ x a * (M *ᵥ x) a) :=
      (continuous_apply a).mul
        ((continuous_apply a).comp M.mulVecLin.toContinuousLinearMap.continuous)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa only [Finset.cons_empty, Finset.sup'_singleton] using hterm
    · have hcons :
          (fun x : ι → ℝ ↦ (Finset.cons a s ha).sup' hs (fun i ↦ x i * (M *ᵥ x) i)) =
            fun x ↦ max (x a * (M *ᵥ x) a) (s.sup' hne (fun i ↦ x i * (M *ᵥ x) i)) := by
        funext x
        exact Finset.sup'_cons hne _
      rw [hcons]
      exact hterm.max (ih hne)

omit [DecidableEq ι] in
private lemma unitSphere_eq_sphere :
    {x : ι → ℝ | ‖x‖ = 1} = Metric.sphere (0 : ι → ℝ) 1 := by
  ext x
  simp

omit [DecidableEq ι] in
private lemma unitSphere_nonempty [Nonempty ι] :
    ({x : ι → ℝ | ‖x‖ = 1}).Nonempty := by
  refine ⟨fun _ ↦ 1, ?_⟩
  change ‖(fun _ : ι ↦ (1 : ℝ))‖ = 1
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro s; simp
  · obtain ⟨s₀⟩ := ‹Nonempty ι›
    have hle := norm_le_pi_norm (fun _ : ι ↦ (1 : ℝ)) s₀
    simp

/-- For any $P$-matrix $M$ over a nonempty finite index type $\iota$, the constant
$c(M) = \min_{\|x\|_\infty = 1} \max_i x_i (M x)_i$ is strictly positive
(`Perturbation_bounds_of_EVLCP.tex:105-108`). -/
theorem cConst_pos [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) :
    0 < cConst M := by
  let g : (ι → ℝ) → ℝ :=
    fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun s ↦ x s * (M *ᵥ x) s)
  have hg_cont : Continuous g :=
    continuous_finset_sup'_mul_mulVec M Finset.univ Finset.univ_nonempty
  have hS_comp : IsCompact {x : ι → ℝ | ‖x‖ = 1} := by
    rw [unitSphere_eq_sphere]
    exact isCompact_sphere (0 : ι → ℝ) 1
  have himg_comp : IsCompact (g '' {x : ι → ℝ | ‖x‖ = 1}) :=
    hS_comp.image hg_cont
  have himg_ne : (g '' {x : ι → ℝ | ‖x‖ = 1}).Nonempty :=
    unitSphere_nonempty.image g
  rw [cConst_def]
  have hmem : sInf (g '' {x : ι → ℝ | ‖x‖ = 1}) ∈ g '' {x : ι → ℝ | ‖x‖ = 1} :=
    himg_comp.sInf_mem himg_ne
  rcases hmem with ⟨x, hx_norm, hx_eq⟩
  have hx_ne : x ≠ 0 := by
    intro h0
    change ‖x‖ = 1 at hx_norm
    rw [h0, norm_zero] at hx_norm
    exact zero_ne_one hx_norm
  obtain ⟨s, hs⟩ := hM.exists_mul_mulVec_pos hx_ne
  rw [← hx_eq]
  exact hs.trans_le (Finset.le_sup' (fun i : ι ↦ x i * (M *ᵥ x) i) (Finset.mem_univ s))

omit [DecidableEq ι] in
/-- For every vector $u \in \mathbb{R}^\iota$ and matrix $M$, there exists an index $s \in \iota$
such that $c(M) \|u\|_\infty^2 \le u_s (M u)_s$. -/
theorem exists_cConst_mul_norm_sq_le_mul_mulVec [Nonempty ι] (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    ∃ s : ι, cConst M * ‖u‖ ^ 2 ≤ u s * (M *ᵥ u) s := by
  by_cases hu : u = 0
  · obtain ⟨s₀⟩ := ‹Nonempty ι›
    refine ⟨s₀, ?_⟩
    simp [hu]
  · have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let w : ι → ℝ := ‖u‖⁻¹ • u
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hunorm_pos),
        inv_mul_cancel₀ hunorm_pos.ne']
    let g : (ι → ℝ) → ℝ :=
      fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun s ↦ x s * (M *ᵥ x) s)
    have hg_cont : Continuous g :=
      continuous_finset_sup'_mul_mulVec M Finset.univ Finset.univ_nonempty
    have hS_comp : IsCompact {x : ι → ℝ | ‖x‖ = 1} := by
      rw [unitSphere_eq_sphere]
      exact isCompact_sphere (0 : ι → ℝ) 1
    have hle : cConst M ≤ g w := by
      rw [cConst_def]
      exact csInf_le (hS_comp.image hg_cont).bddBelow ⟨w, hw_norm, rfl⟩
    obtain ⟨s, _, hs⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s : ι ↦ w s * (M *ᵥ w) s)
    have hcw : cConst M ≤ w s * (M *ᵥ w) s := by
      dsimp [g] at hle
      rwa [hs] at hle
    have hws : w s * (M *ᵥ w) s = (‖u‖ ^ 2)⁻¹ * (u s * (M *ᵥ u) s) := by
      dsimp [w]
      rw [Matrix.mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hws] at hcw
    refine ⟨s, ?_⟩
    have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hunorm_pos
    have hmul := mul_le_mul_of_nonneg_right hcw hsq_pos.le
    have hcancel : (‖u‖ ^ 2)⁻¹ * (u s * (M *ᵥ u) s) * ‖u‖ ^ 2 = u s * (M *ᵥ u) s := by
      rw [mul_comm ((‖u‖ ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ hsq_pos.ne', mul_one]
    rwa [hcancel] at hmul

/-- For any $P$-matrix $M$, the Chen–Xiang $\ell_\infty$ constant $\beta_\infty(M)$ is bounded
above by $c(M)^{-1}$ (`Perturbation_bounds_of_EVLCP.tex:134-144`). -/
theorem betaConst_top_le_inv_cConst [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) :
    betaConst ⊤ M ≤ (cConst M)⁻¹ := by
  have hc_pos : 0 < cConst M := cConst_pos hM
  have hW : HasRowWProperty (vlcpBlockMatrix (fun _ : Fin 1 ↦ M)) :=
    (hasRowWProperty_vlcpBlockMatrix_fin_one_iff_isPMatrix M).mpr hM
  rw [betaConst_def]
  have hbox_ne : ({d : ι → ℝ | ∀ s, d s ∈ Set.Icc (0 : ℝ) 1}).Nonempty :=
    ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  refine csSup_le (hbox_ne.image _) ?_
  rintro _ ⟨d, hd, rfl⟩
  dsimp only
  rw [matLpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc_pos.le) fun x ↦ ?_
  set v : ι → ℝ := WithLp.ofLp x
  have hxv : ‖x‖ = ‖v‖ := by
    rw [← WithLp.toLp_ofLp ⊤ x, ← vecLpNorm_def, vecLpNorm_top]
  rw [matLpLin_apply, ← vecLpNorm_def, vecLpNorm_top, hxv]
  set S : Matrix ι ι ℝ := 1 - Matrix.diagonal d + Matrix.diagonal d * M
  set u : ι → ℝ := (S⁻¹ * Matrix.diagonal d) *ᵥ v
  change ‖u‖ ≤ (cConst M)⁻¹ * ‖v‖
  by_cases hu : u = 0
  · rw [hu, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (norm_nonneg v)
  · have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let w : Fin 2 → (ι → ℝ) := ![fun s ↦ 1 - d s, d]
    have hw : w ∈ weightSimplexSet ι 1 := by
      rw [mem_weightSimplexSet_iff]
      refine ⟨fun i s ↦ ?_, fun s ↦ by simp [w, Fin.sum_univ_two]⟩
      refine Fin.cases (fun s ↦ ⟨sub_nonneg.mpr (hd s).2, sub_le_self 1 (hd s).1⟩)
        (fun j s ↦ by fin_cases j; exact hd s) i s
    have hD : diagOfWeights w ∈ diagPartitionSet ι 1 := diagOfWeights_mem_diagPartitionSet hw
    have hS_eq : weightedSumMatrix (vlcpBlockMatrix (fun _ : Fin 1 ↦ M)) (diagOfWeights w) = S := by
      rw [weightedSumMatrix_def, Fin.sum_univ_two, vlcpBlockMatrix_zero, mul_one,
        vlcpBlockMatrix_one]
      have hD0 : diagOfWeights w 0 = 1 - Matrix.diagonal d := by
        ext s t
        by_cases hst : s = t
        · subst hst; simp [w]
        · simp [w, Matrix.diagonal_apply_ne _ hst, Matrix.one_apply_ne hst]
      have hD1 : diagOfWeights w 1 = Matrix.diagonal d := by simp [w]
      rw [hD0, hD1]
    have hdetS : IsUnit S.det := by
      rw [← hS_eq]
      exact (Matrix.isUnit_iff_isUnit_det _).mp (hW.isUnit hD)
    have hSu : S *ᵥ u = Matrix.diagonal d *ᵥ v := by
      dsimp [u]
      rw [← mulVec_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetS, one_mulVec]
    obtain ⟨s, hs⟩ := exists_cConst_mul_norm_sq_le_mul_mulVec M u
    have hrow : (1 - d s) * u s + d s * (M *ᵥ u) s = d s * v s := by
      have hs_eq := congrFun hSu s
      simp only [S, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_diagonal,
        Pi.add_apply, Pi.sub_apply] at hs_eq
      linarith
    have hpos_prod : 0 < u s * (M *ᵥ u) s :=
      (mul_pos hc_pos (sq_pos_of_pos hunorm_pos)).trans_le hs
    have hds_pos : 0 < d s := by
      rcases eq_or_lt_of_le (hd s).1 with h0 | hpos
      · exfalso
        rw [← h0, sub_zero, one_mul, zero_mul, add_zero, zero_mul] at hrow
        rw [hrow, zero_mul] at hpos_prod
        exact lt_irrefl 0 hpos_prod
      · exact hpos
    have hmul_u : d s * (u s * (M *ᵥ u) s) ≤ d s * (u s * v s) := by
      have h1 : 0 ≤ (1 - d s) * (u s * u s) :=
        mul_nonneg (sub_nonneg.mpr (hd s).2) (mul_self_nonneg (u s))
      have h2 := congrArg (· * u s) hrow
      linarith
    have huv_le : u s * (M *ᵥ u) s ≤ ‖u‖ * ‖v‖ := by
      have h3 : u s * (M *ᵥ u) s ≤ u s * v s := le_of_mul_le_mul_left hmul_u hds_pos
      have h4 : u s * v s ≤ ‖u‖ * ‖v‖ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm u s) (norm_le_pi_norm v s) (abs_nonneg _) (norm_nonneg u)
      exact h3.trans h4
    have hsq_le : ‖u‖ * (cConst M * ‖u‖) ≤ ‖u‖ * ‖v‖ := by
      have h5 := hs.trans huv_le
      linarith
    have hcu_le : cConst M * ‖u‖ ≤ ‖v‖ := le_of_mul_le_mul_left hsq_le hunorm_pos
    rw [← div_eq_inv_mul, le_div_iff₀' hc_pos]
    exact hcu_le

/-- **Lemma 1.1(a)** (`Perturbation_bounds_of_EVLCP.tex:111-120`, Lemma 7.3.10(a) of Cottle, Pang,
and Stone 1992 / Mathias and Pang 1990): if $M$ is a $P$-matrix, then for any
$q, \check{q} \in \mathbb{R}^\iota$, $\mathrm{LCP}(M, q)$ and $\mathrm{LCP}(M, \check{q})$ have
unique solutions $x^\ast$ and $x^\star$, and
$\|x^\ast - x^\star\|_\infty \le \frac{1}{c(M)} \|q - \check{q}\|_\infty$. -/
theorem lemma_1_1_a [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) (q q_check : ι → ℝ) :
    (∃! x_star : ι → ℝ, IsLCPSolution M q x_star) ∧
    (∃! x_check : ι → ℝ, IsLCPSolution M q_check x_check) ∧
    ∀ x_star x_check : ι → ℝ,
      IsLCPSolution M q x_star → IsLCPSolution M q_check x_check →
      vecLpNorm ⊤ (x_star - x_check) ≤ (cConst M)⁻¹ * vecLpNorm ⊤ (q - q_check) := by
  have h12 := lemma_1_2_a ⊤ hM q q_check
  refine ⟨h12.1, h12.2.1, fun x_star x_check hx hy ↦ ?_⟩
  rw [vecLpNorm_sub_rev ⊤ q q_check]
  exact (h12.2.2 x_star x_check hx hy).trans
    (mul_le_mul_of_nonneg_right (betaConst_top_le_inv_cConst hM) (vecLpNorm_nonneg ⊤ _))

/-- **Lemma 1.1(b)** (`Perturbation_bounds_of_EVLCP.tex:121-130`, Lemma 7.3.10(b) of Cottle, Pang,
and Stone 1992 / Mathias and Pang 1990): for any $P$-matrix $M$:
1. if $c(M)^{-1} \|\tilde{M} - M\|_\infty < 1$, then $\tilde{M}$ is a $P$-matrix,
   $\mathrm{LCP}(M, q)$ and $\mathrm{LCP}(\tilde{M}, \tilde{q})$ have unique solutions $x^*$ and
   $y^*$, and $\|x^* - y^*\|_\infty$ satisfies the explicit $c(M)^{-1}$ perturbation bounds;
2. for each $q \in \mathbb{R}^\iota$, there exist an open neighborhood $U$ of $(M, q)$ and a
   constant $c_0 > 0$ such that for any $(\bar{M}, \bar{q}), (\hat{M}, \hat{q}) \in U$,
   $\bar{M}$ and $\hat{M}$ are $P$-matrices, $\mathrm{LCP}(\bar{M}, \bar{q})$ and
   $\mathrm{LCP}(\hat{M}, \hat{q})$ have unique solutions $x$ and $y$, and
   $\|x - y\|_\infty \le c_0 (\|\bar{q} - \hat{q}\|_\infty + \|\bar{M} - \hat{M}\|_\infty)$. -/
theorem lemma_1_1_b [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) :
    (∀ {M_tilde : Matrix ι ι ℝ},
      (cConst M)⁻¹ * matLpNorm ⊤ (M_tilde - M) < 1 →
      ∀ q q_tilde : ι → ℝ,
        M_tilde.IsPMatrix ∧
        (∃! x_star : ι → ℝ, IsLCPSolution M q x_star) ∧
        (∃! y_star : ι → ℝ, IsLCPSolution M_tilde q_tilde y_star) ∧
        ∀ x_star y_star : ι → ℝ,
          IsLCPSolution M q x_star → IsLCPSolution M_tilde q_tilde y_star →
          vecLpNorm ⊤ (x_star - y_star) ≤
            ((cConst M)⁻¹ / (1 - (cConst M)⁻¹ * matLpNorm ⊤ (M_tilde - M))) *
              (matLpNorm ⊤ (M_tilde - M) * vecLpNorm ⊤ x_star + vecLpNorm ⊤ (q_tilde - q)) ∧
          vecLpNorm ⊤ (x_star - y_star) ≤
            ((cConst M)⁻¹ / (1 - (cConst M)⁻¹ * matLpNorm ⊤ (M_tilde - M))) *
              (matLpNorm ⊤ (M_tilde - M) * (cConst M)⁻¹ * vecLpNorm ⊤ (vecPosPart (-q)) +
                vecLpNorm ⊤ (q_tilde - q))) ∧
    (∀ q : ι → ℝ,
      ∃ (U : Set (Matrix ι ι ℝ × (ι → ℝ))) (c₀ : ℝ),
        IsOpen U ∧ (M, q) ∈ U ∧ 0 < c₀ ∧
        ∀ {M_bar M_hat : Matrix ι ι ℝ} {q_bar q_hat : ι → ℝ},
          (M_bar, q_bar) ∈ U → (M_hat, q_hat) ∈ U →
          M_bar.IsPMatrix ∧ M_hat.IsPMatrix ∧
          (∃! x : ι → ℝ, IsLCPSolution M_bar q_bar x) ∧
          (∃! y : ι → ℝ, IsLCPSolution M_hat q_hat y) ∧
          ∀ x y : ι → ℝ,
            IsLCPSolution M_bar q_bar x → IsLCPSolution M_hat q_hat y →
            vecLpNorm ⊤ (x - y) ≤
              c₀ * (vecLpNorm ⊤ (q_bar - q_hat) + matLpNorm ⊤ (M_bar - M_hat))) := by
  have hc_pos : 0 < cConst M := cConst_pos hM
  have hβ_le : betaConst ⊤ M ≤ (cConst M)⁻¹ := betaConst_top_le_inv_cConst hM
  constructor
  · intro M_tilde hη_c q q_tilde
    have hΔ_nn : 0 ≤ matLpNorm ⊤ (M_tilde - M) := matLpNorm_nonneg ⊤ _
    have hη_β : betaConst ⊤ M * matLpNorm ⊤ (M_tilde - M) < 1 :=
      (mul_le_mul_of_nonneg_right hβ_le hΔ_nn).trans_lt hη_c
    have h12 := lemma_1_2_b ⊤ hM hη_β q q_tilde
    refine ⟨h12.1, h12.2.1, h12.2.2.1, fun x_star y_star hx hy ↦ ?_⟩
    have h1c_pos : 0 < 1 - (cConst M)⁻¹ * matLpNorm ⊤ (M_tilde - M) := sub_pos.mpr hη_c
    have h1β_pos : 0 < 1 - betaConst ⊤ M * matLpNorm ⊤ (M_tilde - M) := sub_pos.mpr hη_β
    have hdiv_le :
        betaConst ⊤ M / (1 - betaConst ⊤ M * matLpNorm ⊤ (M_tilde - M)) ≤
          (cConst M)⁻¹ / (1 - (cConst M)⁻¹ * matLpNorm ⊤ (M_tilde - M)) := by
      have hden_le :
          1 - (cConst M)⁻¹ * matLpNorm ⊤ (M_tilde - M) ≤
            1 - betaConst ⊤ M * matLpNorm ⊤ (M_tilde - M) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_right hβ_le hΔ_nn) 1
      exact div_le_div₀ (inv_nonneg.mpr hc_pos.le) hβ_le h1c_pos hden_le
    have hfac_c_nn : 0 ≤ (cConst M)⁻¹ / (1 - (cConst M)⁻¹ * matLpNorm ⊤ (M_tilde - M)) :=
      div_nonneg (inv_nonneg.mpr hc_pos.le) h1c_pos.le
    obtain ⟨hb1, hb2⟩ := h12.2.2.2 x_star y_star hx hy
    refine ⟨hb1.trans ?_, hb2.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right hdiv_le
        (add_nonneg (mul_nonneg hΔ_nn (vecLpNorm_nonneg ⊤ _)) (vecLpNorm_nonneg ⊤ _))
    · refine mul_le_mul hdiv_le ?_
        (add_nonneg (mul_nonneg (mul_nonneg hΔ_nn (betaConst_nonneg ⊤ M))
          (vecLpNorm_nonneg ⊤ _)) (vecLpNorm_nonneg ⊤ _))
        hfac_c_nn
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hβ_le hΔ_nn) (vecLpNorm_nonneg ⊤ _))
        le_rfl
  · intro q
    let rM : ℝ := cConst M / 2
    have hrM_pos : 0 < rM := half_pos hc_pos
    let U : Set (Matrix ι ι ℝ × (ι → ℝ)) :=
      {p | matLpNorm ⊤ (p.1 - M) < rM ∧ ‖p.2 - q‖ < 1}
    let c₀ : ℝ := max (2 * (cConst M)⁻¹) (4 * (cConst M)⁻¹ ^ 2 * (‖q‖ + 1) + 1)
    have hc₀_pos : 0 < c₀ :=
      lt_max_of_lt_left (mul_pos zero_lt_two (inv_pos.mpr hc_pos))
    have hU_open : IsOpen U := by
      have hL : Continuous (fun A : Matrix ι ι ℝ ↦ matLpNorm ⊤ A) := by
        let L : Matrix ι ι ℝ →ₗ[ℝ] (WithLp ⊤ (ι → ℝ) →L[ℝ] WithLp ⊤ (ι → ℝ)) :=
          { toFun := matLpLin ⊤, map_add' := matLpLin_add ⊤, map_smul' := matLpLin_smul ⊤ }
        have heq : (fun A : Matrix ι ι ℝ ↦ matLpNorm ⊤ A) = fun A ↦ ‖L A‖ := by
          funext A; exact matLpNorm_def ⊤ A
        rw [heq]
        exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)
      have h1 : IsOpen {p : Matrix ι ι ℝ × (ι → ℝ) | matLpNorm ⊤ (p.1 - M) < rM} :=
        isOpen_lt (hL.comp (continuous_fst.sub continuous_const)) continuous_const
      have h2 : IsOpen {p : Matrix ι ι ℝ × (ι → ℝ) | ‖p.2 - q‖ < 1} :=
        isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const)) continuous_const
      exact h1.inter h2
    have hMq_mem : (M, q) ∈ U := by
      change matLpNorm ⊤ (M - M) < rM ∧ ‖q - q‖ < 1
      simp [hrM_pos, zero_lt_one]
    refine ⟨U, c₀, hU_open, hMq_mem, hc₀_pos, ?_⟩
    intro M_bar M_hat q_bar q_hat hbar hhat
    have hbar_M : betaConst ⊤ M * matLpNorm ⊤ (M_bar - M) ≤ 1 / 2 := by
      calc
        betaConst ⊤ M * matLpNorm ⊤ (M_bar - M)
          ≤ (cConst M)⁻¹ * rM :=
          mul_le_mul hβ_le hbar.1.le (matLpNorm_nonneg ⊤ _) (inv_nonneg.mpr hc_pos.le)
        _ = 1 / 2 := by
          dsimp [rM]
          rw [inv_mul_eq_div, div_div_cancel_left₀ hc_pos.ne', one_div]
    have hhat_M : betaConst ⊤ M * matLpNorm ⊤ (M_hat - M) ≤ 1 / 2 := by
      calc
        betaConst ⊤ M * matLpNorm ⊤ (M_hat - M)
          ≤ (cConst M)⁻¹ * rM :=
          mul_le_mul hβ_le hhat.1.le (matLpNorm_nonneg ⊤ _) (inv_nonneg.mpr hc_pos.le)
        _ = 1 / 2 := by
          dsimp [rM]
          rw [inv_mul_eq_div, div_div_cancel_left₀ hc_pos.ne', one_div]
    have hrem := remark_3_2 ⊤ hM (by norm_num : (1 / 2 : ℝ) < 1) hbar_M hhat_M q_bar q_hat
    refine ⟨hrem.1, hrem.2.1, hrem.2.2.2.1, hrem.2.2.2.2.1, fun x y hx hy ↦ ?_⟩
    have hxy := hrem.2.2.2.2.2 x y hx hy
    have hq_hat_pos : vecLpNorm ⊤ (vecPosPart (-q_hat)) ≤ ‖q‖ + 1 := by
      have h1 : vecLpNorm ⊤ (vecPosPart (-q_hat)) ≤ vecLpNorm ⊤ (-q_hat) := by
        refine vecLpNorm_mono ⊤ fun s ↦ ?_
        rw [vecPosPart_apply, abs_of_nonneg (le_max_left 0 _)]
        exact max_le (abs_nonneg _) (le_abs_self _)
      have h2 : ‖q_hat‖ ≤ ‖q‖ + 1 := by
        have hsub : q_hat = (q_hat - q) + q := by abel
        calc
          ‖q_hat‖ = ‖(q_hat - q) + q‖ := by rw [← hsub]
          _ ≤ ‖q_hat - q‖ + ‖q‖ := norm_add_le _ _
          _ ≤ ‖q‖ + 1 := by linarith [hhat.2]
      simpa [vecLpNorm_top] using h1.trans (by simpa [vecLpNorm_top] using h2)
    have hcoeff1 :
        (betaConst ⊤ M ^ 2 / (1 - (1 / 2 : ℝ)) ^ 2) * vecLpNorm ⊤ (vecPosPart (-q_hat)) ≤ c₀ := by
      have hsq : betaConst ⊤ M ^ 2 ≤ (cConst M)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (betaConst_nonneg ⊤ M) hβ_le 2
      have hleft :
          (betaConst ⊤ M ^ 2 / (1 - (1 / 2 : ℝ)) ^ 2) * vecLpNorm ⊤ (vecPosPart (-q_hat)) ≤
            4 * (cConst M)⁻¹ ^ 2 * (‖q‖ + 1) := by
        have h4 : betaConst ⊤ M ^ 2 / (1 - (1 / 2 : ℝ)) ^ 2 = 4 * betaConst ⊤ M ^ 2 := by ring
        rw [h4]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hq_hat_pos
          (vecLpNorm_nonneg ⊤ _) (by positivity)
      exact hleft.trans ((by linarith : 4 * (cConst M)⁻¹ ^ 2 * (‖q‖ + 1) ≤
        4 * (cConst M)⁻¹ ^ 2 * (‖q‖ + 1) + 1).trans (le_max_right _ _))
    have hcoeff2 : betaConst ⊤ M / (1 - (1 / 2 : ℝ)) ≤ c₀ := by
      have h2 : betaConst ⊤ M / (1 - (1 / 2 : ℝ)) = 2 * betaConst ⊤ M := by ring
      rw [h2]
      exact (mul_le_mul_of_nonneg_left hβ_le zero_le_two).trans (le_max_left _ _)
    calc
      vecLpNorm ⊤ (x - y)
        ≤ (betaConst ⊤ M ^ 2 / (1 - (1 / 2 : ℝ)) ^ 2) *
            vecLpNorm ⊤ (vecPosPart (-q_hat)) * matLpNorm ⊤ (M_bar - M_hat) +
          (betaConst ⊤ M / (1 - (1 / 2 : ℝ))) * vecLpNorm ⊤ (q_bar - q_hat) := hxy
      _ ≤ c₀ * matLpNorm ⊤ (M_bar - M_hat) + c₀ * vecLpNorm ⊤ (q_bar - q_hat) :=
        add_le_add
          (mul_le_mul_of_nonneg_right hcoeff1 (matLpNorm_nonneg ⊤ _))
          (mul_le_mul_of_nonneg_right hcoeff2 (vecLpNorm_nonneg ⊤ _))
      _ = c₀ * (vecLpNorm ⊤ (q_bar - q_hat) + matLpNorm ⊤ (M_bar - M_hat)) := by ring

end ClassicalLCP

end Papers.arxiv_2210_01268
