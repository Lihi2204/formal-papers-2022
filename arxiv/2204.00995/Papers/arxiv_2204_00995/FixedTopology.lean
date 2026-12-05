module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanhao Zhao, Zhijian Ji, Yungang Liu, Chong
   Lin, "Controllability and observability of linear multi-agent systems over matrix-weighted
   signed networks", arXiv:2204.00995, https://arxiv.org/abs/2204.00995. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00995.SignedNetwork
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Controllability of Matrix-Weighted Signed Networks under Fixed Topology

This module formalizes Section 3 and Section 4.1 of Zhao, Ji, Liu, and Lin
(`arXiv:2204.00995v1`):

1. **Leader selection, input matrices, and multi-agent ODE dynamics**: leader block matrix $M$,
   aggregated input matrix $\tilde{M} = M (I_m \otimes C)$, aggregated system matrix
   $\tilde{L} = (I_n \otimes A) - (I_n \otimes B K) L$, agentwise decomposition of
   $\dot{x}(t) = \tilde{L} x(t) + \tilde{M} y(t)$ into follower and leader equations, and
   continuous-time controllability characterizations via Kalman rank and the Gramian.
2. **Extended characteristic matrix and $\tilde{L}$-invariance (Lemma 2)**: the extended
   characteristic matrix $\tilde{P}_\pi = P_\pi (I_{|\pi|} \otimes C)$, the intertwining identity
   $\tilde{L} \tilde{P}_\pi = \tilde{P}_\pi Q$ whenever $A C = C Q_1$ and
   $B K \widehat{L}_{\pi, U W} C = C Q_{U W}$, and $\tilde{L}$-invariance of
   $\mathrm{im}(\tilde{P}_\pi)$.
3. **Controllable subspace upper bound and trivial-cell criteria (Theorem 1, Corollaries 1–2)**:
   containment $\mathcal{W} = \langle \tilde{L} \mid \tilde{M} \rangle \subseteq
   \mathrm{im}(\tilde{P}_\pi) \subseteq \mathrm{im}(P_\pi)$ under leader-singleton equitable
   partitions, necessity of trivial cells for controllability, solvability across four
   coefficient-matrix regimes, complete control inputs (`IsUnit C`), and Corollary 2.

## Main declarations

- `Papers.arxiv_2204_00995.leaderBlockMatrix`, `Papers.arxiv_2204_00995.leaderMatrix`,
  `Papers.arxiv_2204_00995.inputMatrix`, `Papers.arxiv_2204_00995.prefixLeaderEmbedding`.
- `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.systemMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.systemMatrix_mulVec_agent`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.hasDerivAt_system_iff_agents`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.
    isControllable_system_iff_controllabilityRank`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.
    isControllable_system_iff_posDef_weightedControllabilityGramian`.
- `Papers.arxiv_2204_00995.extCharMatrix`,
  `Papers.arxiv_2204_00995.range_extCharMatrix_le_range_charMatrix`,
  `Papers.arxiv_2204_00995.quotientSystemMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.HasQuotientSystemMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.systemMatrix_mul_extCharMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.
    range_extCharMatrix_systemMatrix_invariant`.
- `Papers.arxiv_2204_00995.IsLeaderSingletonPartition`,
  `Papers.arxiv_2204_00995.range_inputMatrix_le_range_extCharMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.controllableSubspace_le_range_extCharMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.controllableSubspace_le_range_charMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.forall_isTrivialCell_of_isControllable`,
  `Papers.arxiv_2204_00995.IsCompleteControlInput`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.
    forall_isTrivialCell_of_isControllable_of_isCompleteControlInput`.

## Source correspondence

- Section 3 (`NO3.tex`, lines 133–198): `leaderBlockMatrix`, `leaderMatrix`, `inputMatrix`,
  `prefixLeaderEmbedding`, `MatrixWeightedSignedGraph.systemMatrix`,
  `MatrixWeightedSignedGraph.systemMatrix_mulVec_agent`,
  `MatrixWeightedSignedGraph.hasDerivAt_system_iff_agents`.
- Section 4.1 (`NO3.tex`, lines 250–255):
  `MatrixWeightedSignedGraph.isControllable_system_iff_controllabilityRank`,
  `MatrixWeightedSignedGraph.isControllable_system_iff_posDef_weightedControllabilityGramian`.
- Section 4.1, Lemma 2 (`NO3.tex`, lines 256–287): `extCharMatrix`, `quotientSystemMatrix`,
  `MatrixWeightedSignedGraph.HasQuotientSystemMatrix`,
  `MatrixWeightedSignedGraph.systemMatrix_mul_extCharMatrix`,
  `MatrixWeightedSignedGraph.range_extCharMatrix_systemMatrix_invariant`.
- Section 4.1, Theorem 1 and Corollary 1 (`NO3.tex`, lines 440–460):
  `IsLeaderSingletonPartition`, `range_inputMatrix_le_range_extCharMatrix`,
  `MatrixWeightedSignedGraph.controllableSubspace_le_range_extCharMatrix`,
  `MatrixWeightedSignedGraph.controllableSubspace_le_range_charMatrix`,
  `MatrixWeightedSignedGraph.forall_isTrivialCell_of_isControllable`.
- Section 4.1, coefficient-matrix analysis, Definition 3, and Corollary 2 (`NO3.tex`,
  lines 470–509): `MatrixWeightedSignedGraph.hasQuotientSystemMatrix_of_all_one`,
  `MatrixWeightedSignedGraph.hasQuotientSystemMatrix_of_ABKC_one`,
  `MatrixWeightedSignedGraph.hasQuotientSystemMatrix_of_C_one`,
  `MatrixWeightedSignedGraph.hasQuotientSystemMatrix_of_isUnit`, `IsCompleteControlInput`,
  `MatrixWeightedSignedGraph.forall_isTrivialCell_of_isControllable_of_isCompleteControlInput`.

## Formalization Notes

- In Theorem 1 and Corollaries 1–2 (`NO3.tex`, lines 440–460, 507–509), the proof asserts
  $\mathrm{im}(\tilde{M}) \subseteq \mathrm{im}(\tilde{P}_{\pi_L^*})$ and applies
  $\tilde{L}$-invariance of $\mathrm{im}(\tilde{P}_\pi)$ to the same partition $\pi$, which
  requires each leader to form a singleton cell $\{\mathrm{leader}(l)\} \in \pi$
  (`IsLeaderSingletonPartition`). In addition, `NO3.tex` line 161 writes a minus sign before the
  leader input term, whereas lines 143 and 178 use $+\tilde{M} y(t)$.
- In Lemma 2 (`NO3.tex`, lines 266–287), the proof substitutes $L P_\pi = P_\pi L_\pi$ from
  Lemma 1; for general signed matrix-weighted networks with negative or intra-cell edges, this
  holds with the signed quotient Laplacian `quotientLaplacian` (`quotientLaplacianBlock`) rather
  than the unsigned `quotientLaplacianUnsigned`.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2204_00995

private lemma sum_univ_eq_single {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (i₀ : ι) (f : ι → M) (h : ∀ i, i ≠ i₀ → f i = 0) :
    ∑ i : ι, f i = f i₀ :=
  Finset.sum_eq_single i₀ (fun i _ hi ↦ h i hi) (fun hi ↦ (hi (Finset.mem_univ _)).elim)

section LeaderMatrices

/-- Canonical prefix embedding `Fin m ↪ Fin n` corresponding to $V_L = \{v_1, \dots, v_m\}$. -/
def prefixLeaderEmbedding (n m : ℕ) (hm : m ≤ n) : Fin m ↪ Fin n :=
  Fin.castLEEmb hm

/-- Definitional unfolding of `prefixLeaderEmbedding`. -/
theorem prefixLeaderEmbedding_def (n m : ℕ) (hm : m ≤ n) :
    prefixLeaderEmbedding n m hm = Fin.castLEEmb hm := rfl

/-- Pointwise evaluation of `prefixLeaderEmbedding`. -/
@[simp]
theorem prefixLeaderEmbedding_apply (n m : ℕ) (hm : m ≤ n) (l : Fin m) :
    prefixLeaderEmbedding n m hm l = Fin.castLE hm l := rfl

variable {V LIdx : Type*} [DecidableEq V]

/-- Block leader selection matrix $M \in (\mathbb{R}^{d \times d})^{V \times \mathrm{LIdx}}$, with
$(i, l)$ block equal to $I_d$ if $i = \mathrm{leader}(l)$ and $0$ otherwise. -/
def leaderBlockMatrix (leader : LIdx ↪ V) (d : ℕ) :
    Matrix V LIdx (Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.of fun i l ↦ if i = leader l then 1 else 0

/-- Definitional unfolding of `leaderBlockMatrix`. -/
theorem leaderBlockMatrix_def (leader : LIdx ↪ V) (d : ℕ) :
    leaderBlockMatrix leader d = Matrix.of fun i l ↦ if i = leader l then 1 else 0 := rfl

/-- Entrywise block evaluation of `leaderBlockMatrix`. -/
@[simp]
theorem leaderBlockMatrix_apply (leader : LIdx ↪ V) (d : ℕ) (i : V) (l : LIdx) :
    leaderBlockMatrix leader d i l = if i = leader l then 1 else 0 := rfl

/-- Flattened leader selection matrix $M \in \mathbb{R}^{(V \times \mathrm{Fin}\, d) \times
(\mathrm{LIdx} \times \mathrm{Fin}\, d)}$. -/
def leaderMatrix (leader : LIdx ↪ V) (d : ℕ) :
    Matrix (V × Fin d) (LIdx × Fin d) ℝ :=
  Matrix.comp V LIdx (Fin d) (Fin d) ℝ (leaderBlockMatrix leader d)

/-- Definitional unfolding of `leaderMatrix`. -/
theorem leaderMatrix_def (leader : LIdx ↪ V) (d : ℕ) :
    leaderMatrix leader d =
      Matrix.comp V LIdx (Fin d) (Fin d) ℝ (leaderBlockMatrix leader d) := rfl

/-- Entrywise evaluation of `leaderMatrix`. -/
@[simp]
theorem leaderMatrix_apply (leader : LIdx ↪ V) (d : ℕ) (i : V) (α : Fin d) (l : LIdx)
    (β : Fin d) :
    leaderMatrix leader d (i, α) (l, β) =
      (if i = leader l then (1 : Matrix (Fin d) (Fin d) ℝ) else 0) α β := rfl

variable [Fintype LIdx] [DecidableEq LIdx] {d q : ℕ}

/-- Aggregated external input matrix $\tilde{M} = M (I_{\mathrm{LIdx}} \otimes C) \in
\mathbb{R}^{(V \times \mathrm{Fin}\, d) \times (\mathrm{LIdx} \times \mathrm{Fin}\, q)}$. -/
def inputMatrix (leader : LIdx ↪ V) (C : Matrix (Fin d) (Fin q) ℝ) :
    Matrix (V × Fin d) (LIdx × Fin q) ℝ :=
  leaderMatrix leader d * (1 ⊗ₖ C)

/-- Definitional unfolding of `inputMatrix`. -/
theorem inputMatrix_def (leader : LIdx ↪ V) (C : Matrix (Fin d) (Fin q) ℝ) :
    inputMatrix leader C = leaderMatrix leader d * (1 ⊗ₖ C) := rfl

/-- Entrywise evaluation of `inputMatrix`: block $(i, l)$ equals $C$ when $i = \mathrm{leader}(l)$
and $0$ otherwise. -/
@[simp]
theorem inputMatrix_apply (leader : LIdx ↪ V) (C : Matrix (Fin d) (Fin q) ℝ)
    (i : V) (α : Fin d) (l : LIdx) (γ : Fin q) :
    inputMatrix leader C (i, α) (l, γ) =
      (if i = leader l then C else 0) α γ := by
  simp only [inputMatrix_def, Matrix.mul_apply, Fintype.sum_prod_type, leaderMatrix_apply,
    Matrix.kronecker_apply, Matrix.one_apply]
  rw [sum_univ_eq_single l _ (fun l' hl' ↦ by simp [hl'])]
  simp only [↓reduceIte, one_mul]
  by_cases hi : i = leader l
  · simp only [hi, ↓reduceIte, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [sum_univ_eq_single α _ (fun β hβ ↦ by simp [Ne.symm hβ])]
    simp
  · simp [hi]

end LeaderMatrices

section SystemDynamics

/-- Extract the $q$-dimensional external input $y_l \in \mathbb{R}^q$ of leader `l`. -/
def agentInput {LIdx : Type*} {q : ℕ} (y : LIdx × Fin q → ℝ) (l : LIdx) : Fin q → ℝ :=
  fun γ ↦ y (l, γ)

/-- Definitional unfolding of `agentInput`. -/
theorem agentInput_def {LIdx : Type*} {q : ℕ} (y : LIdx × Fin q → ℝ) (l : LIdx) :
    agentInput y l = fun γ ↦ y (l, γ) := rfl

/-- Coordinate evaluation of `agentInput`. -/
@[simp]
theorem agentInput_apply {LIdx : Type*} {q : ℕ} (y : LIdx × Fin q → ℝ) (l : LIdx) (γ : Fin q) :
    agentInput y l γ = y (l, γ) := rfl

/-- Extract the $d$-dimensional state $x_i \in \mathbb{R}^d$ of agent `i`. -/
def agentState {V : Type*} {d : ℕ} (x : V × Fin d → ℝ) (i : V) : Fin d → ℝ :=
  fun α ↦ x (i, α)

/-- Definitional unfolding of `agentState`. -/
theorem agentState_def {V : Type*} {d : ℕ} (x : V × Fin d → ℝ) (i : V) :
    agentState x i = fun α ↦ x (i, α) := rfl

/-- Coordinate evaluation of `agentState`. -/
@[simp]
theorem agentState_apply {V : Type*} {d : ℕ} (x : V × Fin d → ℝ) (i : V) (α : Fin d) :
    agentState x i α = x (i, α) := rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {d p q : ℕ}

namespace MatrixWeightedSignedGraph

/-- Neighbor coupling protocol $u_i = \sum_{j \in V} K (\mathcal{A}_{ij} x_j -
|\mathcal{A}_{ij}| x_i) \in \mathbb{R}^p$. -/
noncomputable def neighborInput (G : MatrixWeightedSignedGraph V d)
    (K : Matrix (Fin p) (Fin d) ℝ) (x : V × Fin d → ℝ) (i : V) : Fin p → ℝ :=
  ∑ j : V, K *ᵥ (G.adj i j *ᵥ agentState x j - absWeight (G.adj i j) *ᵥ agentState x i)

/-- Definitional unfolding of `neighborInput`. -/
theorem neighborInput_def (G : MatrixWeightedSignedGraph V d)
    (K : Matrix (Fin p) (Fin d) ℝ) (x : V × Fin d → ℝ) (i : V) :
    neighborInput G K x i =
      ∑ j : V, K *ᵥ (G.adj i j *ᵥ agentState x j - absWeight (G.adj i j) *ᵥ agentState x i) :=
  rfl

/-- Aggregated system matrix $\tilde{L} = (I_V \otimes A) - (I_V \otimes B K) L$. -/
noncomputable def systemMatrix (G : MatrixWeightedSignedGraph V d)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) :
    Matrix (V × Fin d) (V × Fin d) ℝ :=
  (1 ⊗ₖ A) - (1 ⊗ₖ (B * K)) * G.laplacian

/-- Definitional unfolding of `systemMatrix`. -/
theorem systemMatrix_def (G : MatrixWeightedSignedGraph V d)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) :
    G.systemMatrix A B K = (1 ⊗ₖ A) - (1 ⊗ₖ (B * K)) * G.laplacian := rfl

/-- Entrywise evaluation of `systemMatrix`. -/
@[simp]
theorem systemMatrix_apply (G : MatrixWeightedSignedGraph V d)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (i j : V) (α β : Fin d) :
    G.systemMatrix A B K (i, α) (j, β) =
      ((if i = j then A else 0) - B * K * G.laplacianBlock i j) α β := by
  simp only [systemMatrix_def, Matrix.sub_apply, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, laplacian_apply]
  congr 1
  · split_ifs <;> simp
  · rw [sum_univ_eq_single i _ (fun k hki ↦ by simp [Ne.symm hki])]
    simp

variable {LIdx : Type*} [Fintype LIdx] [DecidableEq LIdx]

/-- Agentwise decomposition of the aggregated right-hand side $\tilde{L} x + \tilde{M} y$ into
self-dynamics $A x_i$, neighbor coupling $B u_i$, and leader external input $C y_l$. -/
theorem systemMatrix_mulVec_agent (G : MatrixWeightedSignedGraph V d)
    (leader : LIdx ↪ V) (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (C : Matrix (Fin d) (Fin q) ℝ)
    (x : V × Fin d → ℝ) (y : LIdx × Fin q → ℝ) (i : V) (α : Fin d) :
    (G.systemMatrix A B K *ᵥ x + inputMatrix leader C *ᵥ y) (i, α) =
      (A *ᵥ agentState x i + B *ᵥ neighborInput G K x i +
        if h : ∃ l, leader l = i then
          C *ᵥ agentInput y (Classical.choose h)
        else 0) α := by
  have hsys :
      (G.systemMatrix A B K *ᵥ x) (i, α) =
        (A *ᵥ agentState x i + B *ᵥ neighborInput G K x i) α := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, systemMatrix_apply,
      Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hA :
        (∑ j : V, ∑ β : Fin d, (if i = j then A else 0) α β * x (j, β)) =
          (A *ᵥ agentState x i) α := by
      rw [sum_univ_eq_single i _ (fun j hji ↦ by simp [Ne.symm hji])]
      simp [Matrix.mulVec, dotProduct]
    have hBvec :
        -(∑ j : V, (B * K * G.laplacianBlock i j) *ᵥ agentState x j) =
          B *ᵥ neighborInput G K x i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), laplacianBlock_apply]
      simp only [↓reduceIte, G.deg_def, neg_add, add_comm]
      have hdiag :
          -((B * K * ∑ j : V, absWeight (G.adj i j)) *ᵥ agentState x i) =
            ∑ j : V, -(B *ᵥ (K *ᵥ (absWeight (G.adj i j) *ᵥ agentState x i))) := by
        rw [Matrix.mul_sum Finset.univ]
        ext α'
        simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply,
          Finset.sum_mul, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hvec :
            (B * K * absWeight (G.adj i j)) *ᵥ agentState x i =
              B *ᵥ (K *ᵥ (absWeight (G.adj i j) *ᵥ agentState x i)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simpa [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib] using
          congrArg Neg.neg (congrFun hvec α')
      have hoff :
          -(∑ j ∈ Finset.univ.erase i, (B * K * G.laplacianBlock i j) *ᵥ agentState x j) =
            ∑ j : V, B *ᵥ (K *ᵥ (G.adj i j *ᵥ agentState x j)) := by
        symm
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), G.loopless i, Matrix.zero_mulVec,
          Matrix.mulVec_zero K, Matrix.mulVec_zero B, add_zero, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
        simp only [laplacianBlock_apply, hji, ↓reduceIte, Matrix.mul_neg, Matrix.neg_mulVec,
          neg_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hdiag, hoff, ← Finset.sum_add_distrib, neighborInput_def, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_add_neg, add_comm]
    have hB :
        -(∑ j : V, ∑ β : Fin d, (B * K * G.laplacianBlock i j) α β * x (j, β)) =
          (B *ᵥ neighborInput G K x i) α := by
      have hcoord :
          (∑ j : V, ∑ β : Fin d, (B * K * G.laplacianBlock i j) α β * x (j, β)) =
            (∑ j : V, (B * K * G.laplacianBlock i j) *ᵥ agentState x j) α := by
        simp [Matrix.mulVec, dotProduct]
      rw [hcoord, ← Pi.neg_apply, hBvec]
    rw [sub_eq_add_neg, hA, hB, Pi.add_apply]
  have hinp :
      (inputMatrix leader C *ᵥ y) (i, α) =
        (if h : ∃ l, leader l = i then
          C *ᵥ agentInput y (Classical.choose h)
        else 0) α := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, inputMatrix_apply]
    split_ifs with h
    · set l₀ := Classical.choose h
      have hl₀ : leader l₀ = i := Classical.choose_spec h
      rw [sum_univ_eq_single l₀ _ fun l hll₀ ↦ by
        simp [show i ≠ leader l from fun heq ↦ hll₀ (leader.injective (hl₀.trans heq)).symm]]
      simp [hl₀, Matrix.mulVec, dotProduct]
    · exact Finset.sum_eq_zero fun l _ ↦ by
        simp [show i ≠ leader l from fun heq ↦ h ⟨l, heq.symm⟩]
  simp only [Pi.add_apply, hsys, hinp]

/-- **System (1) ODE equivalence.** The aggregated trajectory $x(t)$ solves
$\dot{x}(t) = \tilde{L} x(t) + \tilde{M} y(t)$ at $t$ if and only if every agent $i \in V$ solves
$\dot{x}_i(t) = A x_i(t) + B u_i(t) + C y_l(t)$ (for $i = \mathrm{leader}(l)$) or
$\dot{x}_i(t) = A x_i(t) + B u_i(t)$ (for followers). -/
theorem hasDerivAt_system_iff_agents (G : MatrixWeightedSignedGraph V d)
    (leader : LIdx ↪ V) (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (C : Matrix (Fin d) (Fin q) ℝ)
    (x : ℝ → V × Fin d → ℝ) (y : ℝ → LIdx × Fin q → ℝ) (t : ℝ) :
    HasDerivAt x (G.systemMatrix A B K *ᵥ x t + inputMatrix leader C *ᵥ y t) t ↔
      ∀ i : V, HasDerivAt (fun s ↦ agentState (x s) i)
        (A *ᵥ agentState (x t) i + B *ᵥ neighborInput G K (x t) i +
          if h : ∃ l, leader l = i then
            C *ᵥ agentInput (y t) (Classical.choose h)
          else 0) t := by
  simp_rw [hasDerivAt_pi, Prod.forall, agentState_apply,
    G.systemMatrix_mulVec_agent leader A B K C]

/-- System (1) is controllable if and only if its Kalman controllability matrix has full row
rank $|V| \cdot d$. -/
theorem isControllable_system_iff_controllabilityRank (G : MatrixWeightedSignedGraph V d)
    (leader : LIdx ↪ V) (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (C : Matrix (Fin d) (Fin q) ℝ) :
    Matrix.IsControllable (G.systemMatrix A B K) (inputMatrix leader C) ↔
      Matrix.controllabilityRank (G.systemMatrix A B K) (inputMatrix leader C) =
        Fintype.card V * d := by
  rw [← Matrix.controllabilityRank_eq_card_iff_isControllable, Fintype.card_prod, Fintype.card_fin]

/-- Continuous-time Gramian criterion: for any horizon $T > 0$, system (1) is controllable if and
only if its controllability Gramian $\int_0^T e^{-s\tilde{L}} \tilde{M} \tilde{M}^\top
e^{-s\tilde{L}^\top} \, ds$ is positive definite. -/
theorem isControllable_system_iff_posDef_weightedControllabilityGramian
    (G : MatrixWeightedSignedGraph V d) (leader : LIdx ↪ V)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (C : Matrix (Fin d) (Fin q) ℝ)
    {T : ℝ} (hT : 0 < T) :
    Matrix.IsControllable (G.systemMatrix A B K) (inputMatrix leader C) ↔
      (Matrix.weightedControllabilityGramian (G.systemMatrix A B K)
        (inputMatrix leader C) (fun _ ↦ 1) 0 T).PosDef :=
  Matrix.isControllable_iff_posDef_weightedControllabilityGramian hT continuousOn_const
    (fun _ _ ↦ zero_le_one) ⟨T / 2, ⟨half_pos hT, half_lt_self hT⟩, zero_lt_one⟩

end MatrixWeightedSignedGraph

end SystemDynamics

section ExtendedCharMatrixAndLemma2

variable {V : Type*} [Fintype V] [DecidableEq V] {d p q : ℕ}

/-- Extended characteristic matrix $\tilde{P}_\pi = P_\pi (I_{|\pi|} \otimes C)$. -/
def extCharMatrix (π : Finpartition (Finset.univ : Finset V))
    (C : Matrix (Fin d) (Fin q) ℝ) :
    Matrix (V × Fin d) (↥π.parts × Fin q) ℝ :=
  charMatrix π d * (1 ⊗ₖ C)

/-- Definitional unfolding of `extCharMatrix`. -/
theorem extCharMatrix_def (π : Finpartition (Finset.univ : Finset V))
    (C : Matrix (Fin d) (Fin q) ℝ) :
    extCharMatrix π C = charMatrix π d * (1 ⊗ₖ C) := rfl

/-- Entrywise evaluation of `extCharMatrix`: block $(i, U)$ equals $C$ when $i \in U$ and $0$
otherwise. -/
@[simp]
theorem extCharMatrix_apply (π : Finpartition (Finset.univ : Finset V))
    (C : Matrix (Fin d) (Fin q) ℝ) (i : V) (α : Fin d) (U : ↥π.parts) (γ : Fin q) :
    extCharMatrix π C (i, α) (U, γ) =
      (if i ∈ U.1 then C else 0) α γ := by
  simp only [extCharMatrix_def, Matrix.mul_apply, Fintype.sum_prod_type, charMatrix_apply,
    Matrix.kronecker_apply, Matrix.one_apply]
  rw [sum_univ_eq_single U _ (fun W hWU ↦ by simp [hWU])]
  simp only [↓reduceIte, one_mul]
  by_cases hi : i ∈ U.1
  · simp only [hi, ↓reduceIte, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [sum_univ_eq_single α _ (fun β hβ ↦ by simp [Ne.symm hβ])]
    simp
  · simp [hi]

/-- Column space inclusion $\mathrm{im}(\tilde{P}_\pi) \subseteq \mathrm{im}(P_\pi)$. -/
theorem range_extCharMatrix_le_range_charMatrix
    (π : Finpartition (Finset.univ : Finset V)) (C : Matrix (Fin d) (Fin q) ℝ) :
    LinearMap.range (extCharMatrix π C).mulVecLin ≤
      LinearMap.range (charMatrix π d).mulVecLin := by
  rintro _ ⟨w, rfl⟩
  refine ⟨(1 ⊗ₖ C) *ᵥ w, ?_⟩
  simp [extCharMatrix_def, Matrix.mulVec_mulVec]

/-- Quotient system matrix $Q = (I_{|\pi|} \otimes Q_1) - (Q_{UW})_{U, W \in \pi}$. -/
def quotientSystemMatrix {π : Finpartition (Finset.univ : Finset V)}
    (Q₁ : Matrix (Fin q) (Fin q) ℝ)
    (Q_blk : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ) :
    Matrix (↥π.parts × Fin q) (↥π.parts × Fin q) ℝ :=
  (1 ⊗ₖ Q₁) - Matrix.comp ↥π.parts ↥π.parts (Fin q) (Fin q) ℝ (Matrix.of Q_blk)

/-- Definitional unfolding of `quotientSystemMatrix`. -/
theorem quotientSystemMatrix_def {π : Finpartition (Finset.univ : Finset V)}
    (Q₁ : Matrix (Fin q) (Fin q) ℝ)
    (Q_blk : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ) :
    quotientSystemMatrix Q₁ Q_blk =
      (1 ⊗ₖ Q₁) - Matrix.comp ↥π.parts ↥π.parts (Fin q) (Fin q) ℝ (Matrix.of Q_blk) := rfl

/-- Entrywise evaluation of `quotientSystemMatrix`. -/
@[simp]
theorem quotientSystemMatrix_apply {π : Finpartition (Finset.univ : Finset V)}
    (Q₁ : Matrix (Fin q) (Fin q) ℝ)
    (Q_blk : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ)
    (U W : ↥π.parts) (γ δ : Fin q) :
    quotientSystemMatrix Q₁ Q_blk (U, γ) (W, δ) =
      ((if U = W then Q₁ else 0) - Q_blk U W) γ δ := by
  simp only [quotientSystemMatrix_def, Matrix.sub_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.comp_apply, Matrix.of_apply]
  congr 1
  split_ifs <;> simp

private lemma kronecker_one_comm
    (π : Finpartition (Finset.univ : Finset V)) (M : Matrix (Fin d) (Fin d) ℝ) :
    (1 ⊗ₖ M) * charMatrix π d = charMatrix π d * (1 ⊗ₖ M) := by
  rw [charMatrix_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  symm
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

namespace MatrixWeightedSignedGraph

/-- Existence of a quotient system matrix $Q$ satisfying $A C = C Q_1$ and
$B K \widehat{L}_{\pi, U W} C = C Q_{U W}$ for all $U, W \in \pi$. -/
def HasQuotientSystemMatrix (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V))
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (C : Matrix (Fin d) (Fin q) ℝ) : Prop :=
  ∃ (Q₁ : Matrix (Fin q) (Fin q) ℝ)
    (Q_blk : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ),
    A * C = C * Q₁ ∧
    ∀ U W : ↥π.parts, B * K * G.quotientLaplacianBlock π U W * C = C * Q_blk U W

/-- Definitional unfolding of `HasQuotientSystemMatrix`. -/
theorem hasQuotientSystemMatrix_def (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V))
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (C : Matrix (Fin d) (Fin q) ℝ) :
    G.HasQuotientSystemMatrix π A B K C ↔
      ∃ (Q₁ : Matrix (Fin q) (Fin q) ℝ)
        (Q_blk : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ),
        A * C = C * Q₁ ∧
        ∀ U W : ↥π.parts, B * K * G.quotientLaplacianBlock π U W * C = C * Q_blk U W :=
  Iff.rfl

/-- **Lemma 2 (Extended Intertwining Identity).** Under an equitable partition `π` and
intertwining blocks $Q_1, Q_{U W}$, $\tilde{L} \tilde{P}_\pi = \tilde{P}_\pi Q$. -/
theorem systemMatrix_mul_extCharMatrix {G : MatrixWeightedSignedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsEquitablePartition π)
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    {Q₁ : Matrix (Fin q) (Fin q) ℝ}
    {Q_blk : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ}
    (hAC : A * C = C * Q₁)
    (hQ : ∀ U W : ↥π.parts, B * K * G.quotientLaplacianBlock π U W * C = C * Q_blk U W) :
    G.systemMatrix A B K * extCharMatrix π C =
      extCharMatrix π C * quotientSystemMatrix Q₁ Q_blk := by
  let Iπ : Matrix ↥π.parts ↥π.parts ℝ := 1
  have hterm1 : (1 ⊗ₖ A) * extCharMatrix π C = extCharMatrix π C * (1 ⊗ₖ Q₁) := by
    calc
      (1 ⊗ₖ A) * extCharMatrix π C
        = (charMatrix π d * (1 ⊗ₖ A)) * (1 ⊗ₖ C) := by
            rw [extCharMatrix_def, ← Matrix.mul_assoc, kronecker_one_comm]
      _ = charMatrix π d * (((1 : Matrix ↥π.parts ↥π.parts ℝ) * 1) ⊗ₖ (A * C)) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
      _ = charMatrix π d * ((1 ⊗ₖ C) * (Iπ ⊗ₖ Q₁)) := by
            rw [hAC, Matrix.mul_kronecker_mul (1 : Matrix ↥π.parts ↥π.parts ℝ) 1 C Q₁]
      _ = extCharMatrix π C * (Iπ ⊗ₖ Q₁) := by rw [← Matrix.mul_assoc, ← extCharMatrix_def]
  have hquot :
      (Iπ ⊗ₖ (B * K)) * G.quotientLaplacian π * (Iπ ⊗ₖ C) =
        (Iπ ⊗ₖ C) * Matrix.comp ↥π.parts ↥π.parts (Fin q) (Fin q) ℝ (Matrix.of Q_blk) := by
    ext ⟨U, α⟩ ⟨W, δ⟩
    have hmid :
        ∀ (W' : ↥π.parts) (β : Fin d),
          ((Iπ ⊗ₖ (B * K)) * G.quotientLaplacian π) (U, α) (W', β) =
            ∑ γ : Fin d, (B * K) α γ * G.quotientLaplacianBlock π U W' γ β := by
      intro W' β
      rw [Matrix.mul_apply]
      simp only [Iπ, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
        quotientLaplacian_apply]
      rw [sum_univ_eq_single U _ fun U' hU'U ↦ by
        simp only [Ne.symm hU'U, ite_false, zero_mul, Finset.sum_const_zero]]
      simp only [↓reduceIte, one_mul]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Iπ, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
      Matrix.comp_apply, Matrix.of_apply, hmid]
    have hR :
        ∀ γ : Fin d,
          (∑ W' : ↥π.parts, ∑ β : Fin d,
            G.quotientLaplacianBlock π U W' γ β *
              ((if W' = W then (1 : ℝ) else 0) * C β δ)) =
            ∑ β : Fin d, G.quotientLaplacianBlock π U W γ β * C β δ := by
      intro γ
      rw [sum_univ_eq_single W _ fun W' hW'W ↦ by
        simp only [hW'W, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]]
      simp only [↓reduceIte, one_mul]
    have hLHS :
        (∑ W' : ↥π.parts, ∑ β : Fin d,
          (∑ γ : Fin d, (B * K) α γ * G.quotientLaplacianBlock π U W' γ β) *
            ((if W' = W then (1 : ℝ) else 0) * C β δ)) =
          (B * K * G.quotientLaplacianBlock π U W * C) α δ := by
      calc
        (∑ W' : ↥π.parts, ∑ β : Fin d,
          (∑ γ : Fin d, (B * K) α γ * G.quotientLaplacianBlock π U W' γ β) *
            ((if W' = W then (1 : ℝ) else 0) * C β δ))
          = ∑ W' : ↥π.parts, ∑ γ : Fin d, (B * K) α γ *
              ∑ β : Fin d, G.quotientLaplacianBlock π U W' γ β *
                ((if W' = W then (1 : ℝ) else 0) * C β δ) := by
              refine Finset.sum_congr rfl fun W' _ ↦ ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
              ring
        _ = ∑ γ : Fin d, (B * K) α γ *
              ∑ β : Fin d, G.quotientLaplacianBlock π U W γ β * C β δ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun γ _ ↦ ?_
              rw [← Finset.mul_sum, hR]
        _ = (B * K * G.quotientLaplacianBlock π U W * C) α δ := by
              rw [Matrix.mul_assoc, Matrix.mul_apply]
              refine Finset.sum_congr rfl fun γ _ ↦ ?_
              rw [Matrix.mul_apply, Matrix.mul_apply]
    have hRHS :
        (∑ U' : ↥π.parts, ∑ γ : Fin q,
          ((if U = U' then (1 : ℝ) else 0) * C α γ) * Q_blk U' W γ δ) =
          (C * Q_blk U W) α δ := by
      rw [sum_univ_eq_single U _ fun U' hU'U ↦ by
        simp only [Ne.symm hU'U, ite_false, zero_mul, Finset.sum_const_zero]]
      simp only [↓reduceIte, one_mul]
      rw [Matrix.mul_apply]
    rw [hLHS, hRHS, hQ U W]
  have hterm2 :
      ((1 ⊗ₖ (B * K)) * G.laplacian) * extCharMatrix π C =
        extCharMatrix π C *
          Matrix.comp ↥π.parts ↥π.parts (Fin q) (Fin q) ℝ (Matrix.of Q_blk) := by
    calc
      ((1 ⊗ₖ (B * K)) * G.laplacian) * extCharMatrix π C
        = ((1 ⊗ₖ (B * K)) * (G.laplacian * charMatrix π d)) * (1 ⊗ₖ C) := by
            rw [extCharMatrix_def]
            simp only [Matrix.mul_assoc]
      _ = (charMatrix π d * ((1 ⊗ₖ (B * K)) * G.quotientLaplacian π)) * (1 ⊗ₖ C) := by
            rw [G.laplacian_mul_charMatrix hπ, ← Matrix.mul_assoc, kronecker_one_comm]
            simp only [Matrix.mul_assoc]
      _ = extCharMatrix π C *
            Matrix.comp ↥π.parts ↥π.parts (Fin q) (Fin q) ℝ (Matrix.of Q_blk) := by
            rw [Matrix.mul_assoc, hquot, ← Matrix.mul_assoc, ← extCharMatrix_def]
  rw [systemMatrix_def, quotientSystemMatrix_def, Matrix.sub_mul, Matrix.mul_sub, hterm1, hterm2]

/-- **Lemma 2 ($\mathrm{im}(\tilde{P}_\pi)$ Invariance).** Whenever `π` is an equitable partition
and `HasQuotientSystemMatrix` holds, $\mathrm{im}(\tilde{P}_\pi)$ is $\tilde{L}$-invariant. -/
theorem range_extCharMatrix_systemMatrix_invariant {G : MatrixWeightedSignedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsEquitablePartition π)
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hQ : G.HasQuotientSystemMatrix π A B K C) :
    ∀ v ∈ LinearMap.range (extCharMatrix π C).mulVecLin,
      G.systemMatrix A B K *ᵥ v ∈ LinearMap.range (extCharMatrix π C).mulVecLin := by
  obtain ⟨Q₁, Q_blk, hAC, hQblk⟩ := hQ
  rintro _ ⟨w, rfl⟩
  refine ⟨quotientSystemMatrix Q₁ Q_blk *ᵥ w, ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    G.systemMatrix_mul_extCharMatrix hπ hAC hQblk]

end MatrixWeightedSignedGraph

end ExtendedCharMatrixAndLemma2

section FixedTopologyControllability

variable {V LIdx : Type*} [Fintype V] [DecidableEq V]

/-- Predicate stating that every leader vertex forms a singleton cell `{leader l} ∈ π.parts`. -/
def IsLeaderSingletonPartition (leader : LIdx ↪ V)
    (π : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ l : LIdx, {leader l} ∈ π.parts

/-- Definitional unfolding of `IsLeaderSingletonPartition`. -/
theorem isLeaderSingletonPartition_def (leader : LIdx ↪ V)
    (π : Finpartition (Finset.univ : Finset V)) :
    IsLeaderSingletonPartition leader π ↔ ∀ l : LIdx, {leader l} ∈ π.parts := Iff.rfl

variable [Fintype LIdx] [DecidableEq LIdx] {d p q : ℕ}

/-- When every leader is a singleton cell of `π`, $\mathrm{im}(\tilde{M}) \subseteq
\mathrm{im}(\tilde{P}_\pi)$. -/
theorem range_inputMatrix_le_range_extCharMatrix
    {leader : LIdx ↪ V} {π : Finpartition (Finset.univ : Finset V)}
    (hlead : IsLeaderSingletonPartition leader π) (C : Matrix (Fin d) (Fin q) ℝ) :
    LinearMap.range (inputMatrix leader C).mulVecLin ≤
      LinearMap.range (extCharMatrix π C).mulVecLin := by
  classical
  rintro _ ⟨u, rfl⟩
  let w : ↥π.parts × Fin q → ℝ := fun p ↦
    if h : ∃ l : LIdx, ({leader l} : Finset V) = p.1.1 then
      u (Classical.choose h, p.2)
    else 0
  refine ⟨w, ?_⟩
  ext ⟨i, α⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    extCharMatrix_apply, inputMatrix_apply]
  let U₀ : ↥π.parts := ⟨π.part i, π.part_mem.mpr (Finset.mem_univ i)⟩
  have hiU₀ : i ∈ U₀.1 := π.mem_part_self.mpr (Finset.mem_univ i)
  have hLHS :
      (∑ U : ↥π.parts, ∑ γ : Fin q, (if i ∈ U.1 then C else 0) α γ * w (U, γ)) =
        ∑ γ : Fin q, C α γ * w (U₀, γ) := by
    rw [sum_univ_eq_single U₀ _ fun U hUU₀ ↦ by
      have hiU : i ∉ U.1 := Finset.disjoint_right.mp
        (π.disjoint U.2 U₀.2 (Subtype.coe_ne_coe.mpr hUU₀)) hiU₀
      simp [hiU]]
    simp [hiU₀]
  rw [hLHS]
  by_cases h : ∃ l : LIdx, ({leader l} : Finset V) = U₀.1
  · set l₀ := Classical.choose h
    have hl₀ : ({leader l₀} : Finset V) = U₀.1 := Classical.choose_spec h
    have hil₀ : i = leader l₀ := Finset.mem_singleton.mp (hl₀ ▸ hiU₀)
    have hw : ∀ γ : Fin q, w (U₀, γ) = u (l₀, γ) := fun γ ↦ by simp [w, h]; rfl
    simp_rw [hw]
    rw [sum_univ_eq_single l₀ _ fun l hll₀ ↦ by
      simp [show i ≠ leader l from fun heq ↦ hll₀ (leader.injective (heq.symm.trans hil₀))]]
    simp [hil₀]
  · have hw : ∀ γ : Fin q, w (U₀, γ) = 0 := fun γ ↦ by simp [w, h]
    simp_rw [hw]
    simp only [mul_zero, Finset.sum_const_zero]
    symm
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hil : i ≠ leader l := fun heq ↦ h ⟨l,
      π.eq_of_mem_parts (hlead l) U₀.2 (Finset.mem_singleton.mpr heq) hiU₀⟩
    simp [hil]

namespace MatrixWeightedSignedGraph

/-- **Theorem 1 (Controllable Subspace Upper Bound).** If `π` is an equitable partition of `G`
isolating each leader as a singleton cell and admitting a quotient system matrix $Q$, then
$\mathcal{W} = \langle \tilde{L} \mid \tilde{M} \rangle \subseteq \mathrm{im}(\tilde{P}_\pi)$. -/
theorem controllableSubspace_le_range_extCharMatrix {G : MatrixWeightedSignedGraph V d}
    {leader : LIdx ↪ V} {π : Finpartition (Finset.univ : Finset V)}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hπ : G.IsEquitablePartition π) (hlead : IsLeaderSingletonPartition leader π)
    (hQ : G.HasQuotientSystemMatrix π A B K C) :
    Matrix.controllabilitySubspace (G.systemMatrix A B K) (inputMatrix leader C) ≤
      LinearMap.range (extCharMatrix π C).mulVecLin := by
  rw [Matrix.controllabilitySubspace_eq_reachableSubmodule, Matrix.reachableSubmodule_def]
  refine iSup_le fun k ↦ ?_
  rintro _ ⟨u, rfl⟩
  induction k with
  | zero =>
    change (G.systemMatrix A B K ^ 0 * inputMatrix leader C) *ᵥ u ∈ _
    rw [pow_zero, Matrix.one_mul]
    exact range_inputMatrix_le_range_extCharMatrix hlead C ⟨u, rfl⟩
  | succ k ih =>
    change (G.systemMatrix A B K ^ (k + 1) * inputMatrix leader C) *ᵥ u ∈ _
    rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact G.range_extCharMatrix_systemMatrix_invariant hπ hQ _ ih

/-- **Theorem 1 (Characteristic Subspace Bound).** Under the hypotheses of Theorem 1,
$\mathcal{W} \subseteq \mathrm{im}(P_\pi)$. -/
theorem controllableSubspace_le_range_charMatrix {G : MatrixWeightedSignedGraph V d}
    {leader : LIdx ↪ V} {π : Finpartition (Finset.univ : Finset V)}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hπ : G.IsEquitablePartition π) (hlead : IsLeaderSingletonPartition leader π)
    (hQ : G.HasQuotientSystemMatrix π A B K C) :
    Matrix.controllabilitySubspace (G.systemMatrix A B K) (inputMatrix leader C) ≤
      LinearMap.range (charMatrix π d).mulVecLin :=
  le_trans (G.controllableSubspace_le_range_extCharMatrix hπ hlead hQ)
    (range_extCharMatrix_le_range_charMatrix π C)

/-- **Corollary 1 (Trivial-Cell Necessity).** For positive state dimension $d > 0$, if system (1)
is controllable under an equitable partition `π` isolating the leaders and admitting a quotient
system matrix, then every cell of `π` is trivial. -/
theorem forall_isTrivialCell_of_isControllable {G : MatrixWeightedSignedGraph V d}
    {leader : LIdx ↪ V} {π : Finpartition (Finset.univ : Finset V)}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hd : 0 < d) (hπ : G.IsEquitablePartition π)
    (hlead : IsLeaderSingletonPartition leader π)
    (hQ : G.HasQuotientSystemMatrix π A B K C)
    (hctrl : Matrix.IsControllable (G.systemMatrix A B K) (inputMatrix leader C)) :
    ∀ U ∈ π.parts, IsTrivialCell U := by
  have hreach :
      Matrix.controllabilitySubspace (G.systemMatrix A B K) (inputMatrix leader C) = ⊤ := by
    rw [Matrix.controllabilitySubspace_eq_reachableSubmodule]
    exact hctrl
  have htop : LinearMap.range (charMatrix π d).mulVecLin = ⊤ :=
    top_unique (hreach ▸ G.controllableSubspace_le_range_charMatrix hπ hlead hQ)
  have hfin : π.parts.card * d = Fintype.card V * d := by
    have h1 := congrArg (fun S : Submodule ℝ (V × Fin d → ℝ) ↦ Module.finrank ℝ S) htop
    rw [finrank_range_charMatrix, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin] at h1
    exact h1
  exact (forall_isTrivialCell_iff_parts_card_eq π).mpr (Nat.mul_right_cancel hd hfin)

/-- Coefficient-matrix Case 1 (`NO3.tex`, lines 470–474): when $A = B = K = C = I_d$ and all
quotient Laplacian blocks equal $I_d$, $Q_1 = Q_{U W} = I_d$ satisfies Lemma 2. -/
theorem hasQuotientSystemMatrix_of_all_one (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V))
    (hL : ∀ U W : ↥π.parts, G.quotientLaplacianBlock π U W = 1) :
    G.HasQuotientSystemMatrix (p := d) (q := d) π 1 1 1 1 :=
  ⟨1, fun _ _ ↦ 1, rfl, fun U W ↦ by simp only [Matrix.mul_one, hL U W]⟩

/-- Coefficient-matrix Case 2 (`NO3.tex`, lines 476–480): when $A = B = K = C = I_d$,
$Q_1 = I_d$ and $Q_{U W} = \widehat{L}_{\pi, U W}$ satisfy Lemma 2. -/
theorem hasQuotientSystemMatrix_of_ABKC_one (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.HasQuotientSystemMatrix (p := d) (q := d) π 1 1 1 1 :=
  ⟨1, fun U W ↦ G.quotientLaplacianBlock π U W, rfl, fun U W ↦ by simp⟩

/-- Coefficient-matrix Case 3 (`NO3.tex`, lines 482–486): when $C = I_d$, $Q_1 = A$ and
$Q_{U W} = B K \widehat{L}_{\pi, U W}$ satisfy Lemma 2 for arbitrary $A, B, K$. -/
theorem hasQuotientSystemMatrix_of_C_one (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V))
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) :
    G.HasQuotientSystemMatrix π A B K (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨A, fun U W ↦ B * K * G.quotientLaplacianBlock π U W, by simp, fun U W ↦ by simp⟩

/-- Coefficient-matrix Case 4 (`NO3.tex`, lines 488–492): when $C \in \mathbb{R}^{d \times d}$ is
invertible (`IsUnit C`), $Q_1 = C^{-1} A C$ and $Q_{U W} = C^{-1} B K \widehat{L}_{\pi, U W} C$
satisfy Lemma 2 for arbitrary $A, B, K$. -/
theorem hasQuotientSystemMatrix_of_isUnit (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V))
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) {C : Matrix (Fin d) (Fin d) ℝ} (hC : IsUnit C) :
    G.HasQuotientSystemMatrix π A B K C := by
  let Cinv : Matrix (Fin d) (Fin d) ℝ := ↑hC.unit⁻¹
  have hCCinv : C * Cinv = 1 := hC.mul_val_inv
  refine ⟨Cinv * A * C, fun U W ↦ Cinv * (B * K * G.quotientLaplacianBlock π U W) * C, ?_, ?_⟩
  · rw [← Matrix.one_mul (A * C), ← hCCinv]
    simp only [Matrix.mul_assoc]
  · intro U W
    rw [← Matrix.one_mul (B * K * G.quotientLaplacianBlock π U W * C), ← hCCinv]
    simp only [Matrix.mul_assoc]

end MatrixWeightedSignedGraph

/-- **Definition 3 (Complete Control Input).** The external leader control input is complete when
the input matrix $C \in \mathbb{R}^{d \times d}$ is invertible (`IsUnit C`). -/
def IsCompleteControlInput (C : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsUnit C

/-- Definitional unfolding of `IsCompleteControlInput`. -/
theorem isCompleteControlInput_def (C : Matrix (Fin d) (Fin d) ℝ) :
    IsCompleteControlInput C ↔ IsUnit C := Iff.rfl

namespace MatrixWeightedSignedGraph

/-- **Corollary 2.** Under a complete control input (`IsCompleteControlInput C`), controllability
of system (1) forces every cell of any leader-isolating equitable partition `π` to be trivial. -/
theorem forall_isTrivialCell_of_isControllable_of_isCompleteControlInput
    {G : MatrixWeightedSignedGraph V d} {leader : LIdx ↪ V}
    {π : Finpartition (Finset.univ : Finset V)}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hd : 0 < d) (hπ : G.IsEquitablePartition π)
    (hlead : IsLeaderSingletonPartition leader π) (hC : IsCompleteControlInput C)
    (hctrl : Matrix.IsControllable (G.systemMatrix A B K) (inputMatrix leader C)) :
    ∀ U ∈ π.parts, IsTrivialCell U :=
  G.forall_isTrivialCell_of_isControllable hd hπ hlead
    (G.hasQuotientSystemMatrix_of_isUnit π A B K hC) hctrl

end MatrixWeightedSignedGraph

end FixedTopologyControllability

end Papers.arxiv_2204_00995
