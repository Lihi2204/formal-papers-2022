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

public import Papers.arxiv_2204_00995.FixedTopology
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition

/-!
# Heterogeneous Multi-Agent Systems and Network Observability

This module formalizes Section 4.3 and Section 6 of Zhao, Ji, Liu, and Lin
(`arXiv:2204.00995v1`):

1. **Heterogeneous multi-agent networks (System (3), Lemma 3, Theorem 3)**: agent-dependent state
   and input dynamics $(A_i, B_i)$, the aggregated heterogeneous system matrix $\tilde{L}'$,
   cell-constant dynamics (`IsCellConstantDynamics`), the heterogeneous quotient system matrix
   $Q'$, the intertwining identity $\tilde{L}' \tilde{P}_\pi = \tilde{P}_\pi Q'$ and
   $\tilde{L}'$-invariance of $\mathrm{im}(\tilde{P}_\pi)$ (Lemma 3), and necessity of trivial
   cells for controllability of heterogeneous networks (Theorem 3).
2. **Observability and dual systems (Systems (5)–(6), Lemma 5, Theorem 6, Corollary 3)**:
   Kalman duality between observability of System (5) $(\tilde{L}, \tilde{M}^\top)$ and
   controllability of Dual System (6) $(\tilde{L}^\top, \tilde{M})$, the dual quotient system
   matrix $Q^*$, the transpose intertwining identity $\tilde{L}^\top \tilde{P}_\pi =
   \tilde{P}_\pi Q^*$ and $\tilde{L}^\top$-invariance of $\mathrm{im}(\tilde{P}_\pi)$ for
   undirected networks (Lemma 5), uncontrollability of the dual system and unobservability of
   System (5) in the presence of nontrivial cells (Theorem 6), and simultaneous
   uncontrollability and unobservability for first-order networks (Corollary 3).

## Main declarations

- `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.heteroSystemMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.heteroSystemMatrix_mulVec_agent`,
  `Papers.arxiv_2204_00995.IsCellConstantDynamics`,
  `Papers.arxiv_2204_00995.heteroQuotientSystemMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.HasHeteroQuotientSystemMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.heteroSystemMatrix_mul_extCharMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.
    range_extCharMatrix_heteroSystemMatrix_invariant`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.
    heteroControllableSubspace_le_range_extCharMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.
    forall_isTrivialCell_of_hetero_isControllable`.
- `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.system_isObservable_iff_dual_isControllable`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.systemMatrix_transpose`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.HasDualQuotientSystemMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.systemMatrix_transpose_mul_extCharMatrix`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.
    range_extCharMatrix_systemMatrix_transpose_invariant`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.
    dual_not_isControllable_of_nontrivial_cell`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.
    system_not_isObservable_of_nontrivial_cell`,
  `Papers.arxiv_2204_00995.MatrixWeightedSignedGraph.
    firstOrder_not_isControllable_and_not_isObservable`.

## Source correspondence

- Section 4.3 (`NO3.tex`, lines 581–630): `MatrixWeightedSignedGraph.heteroSystemMatrix`,
  `MatrixWeightedSignedGraph.heteroSystemMatrix_mulVec_agent`, `IsCellConstantDynamics`.
- Section 4.3, Lemma 3 (`NO3.tex`, lines 631–651): `heteroQuotientSystemMatrix`,
  `MatrixWeightedSignedGraph.HasHeteroQuotientSystemMatrix`,
  `MatrixWeightedSignedGraph.heteroSystemMatrix_mul_extCharMatrix`,
  `MatrixWeightedSignedGraph.range_extCharMatrix_heteroSystemMatrix_invariant`.
- Section 4.3, Theorem 3 (`NO3.tex`, lines 653–656):
  `MatrixWeightedSignedGraph.heteroControllableSubspace_le_range_extCharMatrix`,
  `MatrixWeightedSignedGraph.forall_isTrivialCell_of_hetero_isControllable`.
- Section 6 (`NO3.tex`, lines 753–815):
  `MatrixWeightedSignedGraph.system_isObservable_iff_dual_isControllable`,
  `MatrixWeightedSignedGraph.systemMatrix_transpose`.
- Section 6, Lemma 5 (`NO3.tex`, lines 816–840):
  `MatrixWeightedSignedGraph.HasDualQuotientSystemMatrix`,
  `MatrixWeightedSignedGraph.systemMatrix_transpose_mul_extCharMatrix`,
  `MatrixWeightedSignedGraph.range_extCharMatrix_systemMatrix_transpose_invariant`.
- Section 6, Theorem 6 (`NO3.tex`, lines 844–849):
  `MatrixWeightedSignedGraph.dual_not_isControllable_of_nontrivial_cell`,
  `MatrixWeightedSignedGraph.system_not_isObservable_of_nontrivial_cell`.
- Section 6, Corollary 3 (`NO3.tex`, lines 852–855):
  `MatrixWeightedSignedGraph.hasQuotientSystemMatrix_firstOrder`,
  `MatrixWeightedSignedGraph.hasDualQuotientSystemMatrix_firstOrder`,
  `MatrixWeightedSignedGraph.firstOrder_not_isControllable_and_not_isObservable`.

## Formalization Notes

- In Theorem 3 (`NO3.tex`, lines 654–656), Theorem 6 (`NO3.tex`, lines 844–849), and
  Corollary 3 (`NO3.tex`, lines 853–855), the proof uses $\mathrm{im}(\tilde{M}) \subseteq
  \mathrm{im}(\tilde{P}_\pi)$ together with invariance of $\mathrm{im}(\tilde{P}_\pi)$ for the
  same equitable partition $\pi$, which requires each leader / output node to form a singleton
  cell $\{\mathrm{leader}(l)\} \in \pi$ (`IsLeaderSingletonPartition`).
- In Lemma 5 (`NO3.tex`, lines 816–840), Theorem 6, and Corollary 3, the intertwining relation
  $\tilde{L}^\top \tilde{P}_\pi = \tilde{P}_\pi Q^*$ uses the quotient Laplacian blocks
  $\widehat{L}_{\pi, U W}$ of $G$ via $L^\top = L$, which requires $G$ to be undirected
  (`G.IsUndirected`); for general directed matrix-weighted signed networks, $L^\top \neq L$.
- In `NO3.tex` line 602, System (3) writes $-\tilde{M} y(t)$ before rewriting the equation as
  $+\tilde{M} y(t)$ in line 612, and Lemma 3 (`NO3.tex`, line 646) indexes the diagonal quotient
  blocks $Q'_i$ over cells $1 \le i \le s$ rather than vertices $n$.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2204_00995

private lemma sum_univ_eq_single {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (i₀ : ι) (f : ι → M) (h : ∀ i, i ≠ i₀ → f i = 0) :
    ∑ i : ι, f i = f i₀ :=
  Finset.sum_eq_single i₀ (fun i _ hi ↦ h i hi) (fun hi ↦ (hi (Finset.mem_univ _)).elim)

section HeterogeneousSystems

variable {V : Type*} [Fintype V] [DecidableEq V] {d p q : ℕ}

namespace MatrixWeightedSignedGraph

/-- Aggregated heterogeneous system matrix $\tilde{L}'$ for System (3), with diagonal block $(i, i)$
equal to $A_i - B_i K d_i$ and off-diagonal block $(i, j)$ ($i \neq j$) equal to
$B_i K \mathcal{A}_{ij}$. -/
noncomputable def heteroSystemMatrix (G : MatrixWeightedSignedGraph V d)
    (A : V → Matrix (Fin d) (Fin d) ℝ) (B : V → Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) :
    Matrix (V × Fin d) (V × Fin d) ℝ :=
  Matrix.comp V V (Fin d) (Fin d) ℝ
    (Matrix.of fun i j ↦ if i = j then A i - B i * K * G.deg i else B i * K * G.adj i j)

/-- Definitional unfolding of `heteroSystemMatrix`. -/
theorem heteroSystemMatrix_def (G : MatrixWeightedSignedGraph V d)
    (A : V → Matrix (Fin d) (Fin d) ℝ) (B : V → Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) :
    G.heteroSystemMatrix A B K =
      Matrix.comp V V (Fin d) (Fin d) ℝ
        (Matrix.of fun i j ↦ if i = j then A i - B i * K * G.deg i else B i * K * G.adj i j) :=
  rfl

/-- Entrywise evaluation of `heteroSystemMatrix`. -/
@[simp]
theorem heteroSystemMatrix_apply (G : MatrixWeightedSignedGraph V d)
    (A : V → Matrix (Fin d) (Fin d) ℝ) (B : V → Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (i j : V) (α β : Fin d) :
    G.heteroSystemMatrix A B K (i, α) (j, β) =
      (if i = j then A i - B i * K * G.deg i else B i * K * G.adj i j) α β := rfl

private lemma heteroSystemMatrix_entry_eq_systemMatrix_entry
    (G : MatrixWeightedSignedGraph V d)
    (A : V → Matrix (Fin d) (Fin d) ℝ) (B : V → Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (i j : V) (α β : Fin d) :
    G.heteroSystemMatrix A B K (i, α) (j, β) =
      G.systemMatrix (A i) (B i) K (i, α) (j, β) := by
  simp only [heteroSystemMatrix_apply, systemMatrix_apply, laplacianBlock_apply]
  by_cases hij : i = j <;> simp [hij]

/-- Homogeneous specialization: when $A_i = A$ and $B_i = B$ for all $i \in V$,
`heteroSystemMatrix` coincides with `systemMatrix`. -/
theorem heteroSystemMatrix_const (G : MatrixWeightedSignedGraph V d)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) :
    G.heteroSystemMatrix (fun _ ↦ A) (fun _ ↦ B) K = G.systemMatrix A B K := by
  ext ⟨i, α⟩ ⟨j, β⟩
  exact G.heteroSystemMatrix_entry_eq_systemMatrix_entry (fun _ ↦ A) (fun _ ↦ B) K i j α β

section AgentDynamics

variable {LIdx : Type*} [Fintype LIdx] [DecidableEq LIdx]

/-- Agentwise decomposition of the heterogeneous right-hand side $\tilde{L}' x + \tilde{M} y$
for System (3) into self-dynamics $A_i x_i$, neighbor coupling $B_i u_i$, and leader external
input $C y_l$. -/
theorem heteroSystemMatrix_mulVec_agent (G : MatrixWeightedSignedGraph V d)
    (leader : LIdx ↪ V) (A : V → Matrix (Fin d) (Fin d) ℝ) (B : V → Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (C : Matrix (Fin d) (Fin q) ℝ)
    (x : V × Fin d → ℝ) (y : LIdx × Fin q → ℝ) (i : V) (α : Fin d) :
    (G.heteroSystemMatrix A B K *ᵥ x + inputMatrix leader C *ᵥ y) (i, α) =
      (A i *ᵥ agentState x i + B i *ᵥ neighborInput G K x i +
        if h : ∃ l, leader l = i then
          C *ᵥ agentInput y (Classical.choose h)
        else 0) α := by
  have hrow : (G.heteroSystemMatrix A B K *ᵥ x) (i, α) =
      (G.systemMatrix (A i) (B i) K *ᵥ x) (i, α) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [G.heteroSystemMatrix_entry_eq_systemMatrix_entry]
  simp only [Pi.add_apply, hrow]
  exact G.systemMatrix_mulVec_agent leader (A i) (B i) K C x y i α

end AgentDynamics

end MatrixWeightedSignedGraph

/-- Predicate stating that agent dynamics matrices $(A_i, B_i)$ are identical for all agents
belonging to the same cell of the partition `π`. -/
def IsCellConstantDynamics (π : Finpartition (Finset.univ : Finset V))
    (A : V → Matrix (Fin d) (Fin d) ℝ) (B : V → Matrix (Fin d) (Fin p) ℝ) : Prop :=
  ∀ U ∈ π.parts, ∀ i ∈ U, ∀ j ∈ U, A i = A j ∧ B i = B j

/-- Definitional unfolding of `IsCellConstantDynamics`. -/
theorem isCellConstantDynamics_def (π : Finpartition (Finset.univ : Finset V))
    (A : V → Matrix (Fin d) (Fin d) ℝ) (B : V → Matrix (Fin d) (Fin p) ℝ) :
    IsCellConstantDynamics π A B ↔
      ∀ U ∈ π.parts, ∀ i ∈ U, ∀ j ∈ U, A i = A j ∧ B i = B j :=
  Iff.rfl

/-- Quotient system matrix $Q'$ for a heterogeneous network, with diagonal blocks
$Q'_U - Q'_{U U}$ and off-diagonal blocks $-Q'_{U W}$ ($U \neq W$). -/
def heteroQuotientSystemMatrix {π : Finpartition (Finset.univ : Finset V)}
    (Q_diag : ↥π.parts → Matrix (Fin q) (Fin q) ℝ)
    (Q_blk : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ) :
    Matrix (↥π.parts × Fin q) (↥π.parts × Fin q) ℝ :=
  Matrix.comp ↥π.parts ↥π.parts (Fin q) (Fin q) ℝ
    (Matrix.of fun U W ↦ if U = W then Q_diag U - Q_blk U W else -Q_blk U W)

/-- Definitional unfolding of `heteroQuotientSystemMatrix`. -/
theorem heteroQuotientSystemMatrix_def {π : Finpartition (Finset.univ : Finset V)}
    (Q_diag : ↥π.parts → Matrix (Fin q) (Fin q) ℝ)
    (Q_blk : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ) :
    heteroQuotientSystemMatrix Q_diag Q_blk =
      Matrix.comp ↥π.parts ↥π.parts (Fin q) (Fin q) ℝ
        (Matrix.of fun U W ↦ if U = W then Q_diag U - Q_blk U W else -Q_blk U W) :=
  rfl

/-- Entrywise evaluation of `heteroQuotientSystemMatrix`. -/
@[simp]
theorem heteroQuotientSystemMatrix_apply {π : Finpartition (Finset.univ : Finset V)}
    (Q_diag : ↥π.parts → Matrix (Fin q) (Fin q) ℝ)
    (Q_blk : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ)
    (U W : ↥π.parts) (γ δ : Fin q) :
    heteroQuotientSystemMatrix Q_diag Q_blk (U, γ) (W, δ) =
      (if U = W then Q_diag U - Q_blk U W else -Q_blk U W) γ δ := rfl

namespace MatrixWeightedSignedGraph

/-- Existence of a heterogeneous quotient system matrix $Q'$ satisfying
$A_{\mathrm{rep}(U)} C = C Q'_U$ and
$B_{\mathrm{rep}(U)} K \widehat{L}_{\pi, U W} C = C Q'_{U W}$ for all $U, W \in \pi$. -/
def HasHeteroQuotientSystemMatrix (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V))
    (A : V → Matrix (Fin d) (Fin d) ℝ) (B : V → Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (C : Matrix (Fin d) (Fin q) ℝ) : Prop :=
  ∃ (Q_diag : ↥π.parts → Matrix (Fin q) (Fin q) ℝ)
    (Q_blk : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ),
    (∀ U : ↥π.parts, A (cellRep U) * C = C * Q_diag U) ∧
    (∀ U W : ↥π.parts, B (cellRep U) * K * G.quotientLaplacianBlock π U W * C = C * Q_blk U W)

/-- Definitional unfolding of `HasHeteroQuotientSystemMatrix`. -/
theorem hasHeteroQuotientSystemMatrix_def (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V))
    (A : V → Matrix (Fin d) (Fin d) ℝ) (B : V → Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (C : Matrix (Fin d) (Fin q) ℝ) :
    G.HasHeteroQuotientSystemMatrix π A B K C ↔
      ∃ (Q_diag : ↥π.parts → Matrix (Fin q) (Fin q) ℝ)
        (Q_blk : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ),
        (∀ U : ↥π.parts, A (cellRep U) * C = C * Q_diag U) ∧
        (∀ U W : ↥π.parts,
          B (cellRep U) * K * G.quotientLaplacianBlock π U W * C = C * Q_blk U W) :=
  Iff.rfl

private lemma extCharMatrix_mul_heteroQuotient_entry_eq
    {π : Finpartition (Finset.univ : Finset V)}
    (C : Matrix (Fin d) (Fin q) ℝ)
    (Q_diag : ↥π.parts → Matrix (Fin q) (Fin q) ℝ)
    (Q_blk : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ)
    (U : ↥π.parts) {i : V} (hiU : i ∈ U.1) (α : Fin d) (W : ↥π.parts) (δ : Fin q) :
    (extCharMatrix π C * heteroQuotientSystemMatrix Q_diag Q_blk) (i, α) (W, δ) =
      (C * (if U = W then Q_diag U - Q_blk U W else -Q_blk U W)) α δ := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, extCharMatrix_apply,
    heteroQuotientSystemMatrix_apply]
  rw [sum_univ_eq_single U _ fun U' hU'U ↦ by
    have hiU' : i ∉ U'.1 := Finset.disjoint_right.mp
      (π.disjoint U'.2 U.2 (Subtype.coe_ne_coe.mpr hU'U)) hiU
    simp [hiU']]
  simp only [hiU, ↓reduceIte]

private lemma laplacian_mul_extCharMatrix_entry
    {G : MatrixWeightedSignedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsEquitablePartition π)
    (C : Matrix (Fin d) (Fin q) ℝ)
    (U : ↥π.parts) {i : V} (hiU : i ∈ U.1) (γ : Fin d) (W : ↥π.parts) (δ : Fin q) :
    (G.laplacian * extCharMatrix π C) (i, γ) (W, δ) =
      (G.quotientLaplacianBlock π U W * C) γ δ := by
  have hprod :
      G.laplacian * extCharMatrix π C =
        charMatrix π d * (G.quotientLaplacian π * ((1 : Matrix ↥π.parts ↥π.parts ℝ) ⊗ₖ C)) := by
    rw [extCharMatrix_def, ← Matrix.mul_assoc, G.laplacian_mul_charMatrix hπ, Matrix.mul_assoc]
  rw [hprod, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, charMatrix_apply]
  rw [sum_univ_eq_single U _ fun U' hU'U ↦ by
    have hiU' : i ∉ U'.1 := Finset.disjoint_right.mp
      (π.disjoint U'.2 U.2 (Subtype.coe_ne_coe.mpr hU'U)) hiU
    simp [hiU']]
  simp only [hiU, ↓reduceIte, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [sum_univ_eq_single γ _ fun β hβγ ↦ by simp [Ne.symm hβγ]]
  simp only [↓reduceIte, Matrix.mul_apply, Fintype.sum_prod_type, quotientLaplacian_apply,
    Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hWsum :
      (∑ W' : ↥π.parts, G.quotientLaplacianBlock π U W' γ β *
        ((if W' = W then (1 : ℝ) else 0) * C β δ)) =
        G.quotientLaplacianBlock π U W γ β * C β δ := by
    rw [sum_univ_eq_single W _ fun W' hW'W ↦ by simp [hW'W]]
    simp
  exact hWsum

/-- **Lemma 3 (Heterogeneous Intertwining Identity).** Under an equitable partition `π`,
cell-constant dynamics $(A_i, B_i)$, and quotient blocks $(Q'_U, Q'_{U W})$,
$\tilde{L}' \tilde{P}_\pi = \tilde{P}_\pi Q'$. -/
theorem heteroSystemMatrix_mul_extCharMatrix {G : MatrixWeightedSignedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsEquitablePartition π)
    {A : V → Matrix (Fin d) (Fin d) ℝ} {B : V → Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    {Q_diag : ↥π.parts → Matrix (Fin q) (Fin q) ℝ}
    {Q_blk : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ}
    (hcell : IsCellConstantDynamics π A B)
    (hAC : ∀ U : ↥π.parts, A (cellRep U) * C = C * Q_diag U)
    (hQ : ∀ U W : ↥π.parts,
      B (cellRep U) * K * G.quotientLaplacianBlock π U W * C = C * Q_blk U W) :
    G.heteroSystemMatrix A B K * extCharMatrix π C =
      extCharMatrix π C * heteroQuotientSystemMatrix Q_diag Q_blk := by
  let IV : Matrix V V ℝ := 1
  ext ⟨i, α⟩ ⟨W, δ⟩
  obtain ⟨U, hiU⟩ : ∃ U : ↥π.parts, i ∈ U.1 :=
    ⟨⟨π.part i, π.part_mem.mpr (Finset.mem_univ i)⟩, π.mem_part_self.mpr (Finset.mem_univ i)⟩
  obtain ⟨hAi, hBi⟩ := hcell U.1 U.2 i hiU (cellRep U) (cellRep_mem U)
  have hrow :
      ∀ (j : V) (β : Fin d),
        G.heteroSystemMatrix A B K (i, α) (j, β) =
          (IV ⊗ₖ A (cellRep U)) (i, α) (j, β) -
            ((IV ⊗ₖ (B (cellRep U) * K)) * G.laplacian) (i, α) (j, β) := by
    intro j β
    have hsys := G.systemMatrix_apply (A (cellRep U)) (B (cellRep U)) K i j α β
    rw [systemMatrix_def, Matrix.sub_apply] at hsys
    rw [G.heteroSystemMatrix_entry_eq_systemMatrix_entry, hAi, hBi,
      G.systemMatrix_apply (A (cellRep U)) (B (cellRep U)) K i j α β]
    exact hsys.symm
  have hL :
      (G.heteroSystemMatrix A B K * extCharMatrix π C) (i, α) (W, δ) =
        ((IV ⊗ₖ A (cellRep U)) * extCharMatrix π C) (i, α) (W, δ) -
          ((IV ⊗ₖ (B (cellRep U) * K)) * (G.laplacian * extCharMatrix π C)) (i, α) (W, δ) := by
    rw [← Matrix.mul_assoc (IV ⊗ₖ (B (cellRep U) * K)), Matrix.mul_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    simp only [Fintype.sum_prod_type]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hrow j β, sub_mul]
  have h1 :
      ((IV ⊗ₖ A (cellRep U)) * extCharMatrix π C) (i, α) (W, δ) =
        (if U = W then C * Q_diag U else 0) α δ := by
    rw [Matrix.mul_apply]
    simp only [IV, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
      extCharMatrix_apply]
    rw [sum_univ_eq_single i _ fun j hji ↦ by simp [Ne.symm hji]]
    simp only [↓reduceIte, one_mul]
    by_cases hUW : U = W
    · subst hUW
      simp only [hiU, ↓reduceIte, ← Matrix.mul_apply, hAC U]
    · have hiW : i ∉ W.1 := Finset.disjoint_left.mp
        (π.disjoint U.2 W.2 (Subtype.coe_ne_coe.mpr hUW)) hiU
      simp [hUW, hiW]
  have h2 :
      ((IV ⊗ₖ (B (cellRep U) * K)) * (G.laplacian * extCharMatrix π C)) (i, α) (W, δ) =
        (C * Q_blk U W) α δ := by
    rw [Matrix.mul_apply]
    simp only [IV, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
    rw [sum_univ_eq_single i _ fun j hji ↦ by simp [Ne.symm hji]]
    simp only [↓reduceIte, one_mul]
    have hsum :
        (∑ γ : Fin d,
          (B (cellRep U) * K) α γ * (G.laplacian * extCharMatrix π C) (i, γ) (W, δ)) =
          (B (cellRep U) * K * G.quotientLaplacianBlock π U W * C) α δ := by
      rw [Matrix.mul_assoc (B (cellRep U) * K), Matrix.mul_apply]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [laplacian_mul_extCharMatrix_entry hπ C U hiU γ W δ]
    rw [hsum, hQ U W]
  rw [hL, h1, h2, extCharMatrix_mul_heteroQuotient_entry_eq C Q_diag Q_blk U hiU α W δ]
  by_cases hUW : U = W
  · subst hUW
    simp [Matrix.mul_sub]
  · simp [hUW, Matrix.mul_neg]

/-- **Lemma 3 ($\mathrm{im}(\tilde{P}_\pi)$ Invariance for Heterogeneous Systems).** Whenever `π`
is an equitable partition with cell-constant dynamics and `HasHeteroQuotientSystemMatrix` holds,
$\mathrm{im}(\tilde{P}_\pi)$ is $\tilde{L}'$-invariant. -/
theorem range_extCharMatrix_heteroSystemMatrix_invariant {G : MatrixWeightedSignedGraph V d}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsEquitablePartition π)
    {A : V → Matrix (Fin d) (Fin d) ℝ} {B : V → Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hcell : IsCellConstantDynamics π A B)
    (hQ' : G.HasHeteroQuotientSystemMatrix π A B K C) :
    ∀ v ∈ LinearMap.range (extCharMatrix π C).mulVecLin,
      G.heteroSystemMatrix A B K *ᵥ v ∈ LinearMap.range (extCharMatrix π C).mulVecLin := by
  obtain ⟨Q_diag, Q_blk, hAC, hQblk⟩ := hQ'
  rintro _ ⟨w, rfl⟩
  refine ⟨heteroQuotientSystemMatrix Q_diag Q_blk *ᵥ w, ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    G.heteroSystemMatrix_mul_extCharMatrix hπ hcell hAC hQblk]

section Controllability

variable {LIdx : Type*} [Fintype LIdx] [DecidableEq LIdx]

/-- Controllable subspace upper bound $\mathcal{W}' = \langle \tilde{L}' \mid \tilde{M} \rangle
\subseteq \mathrm{im}(\tilde{P}_\pi)$ for heterogeneous System (3). -/
theorem heteroControllableSubspace_le_range_extCharMatrix
    {G : MatrixWeightedSignedGraph V d}
    {leader : LIdx ↪ V} {π : Finpartition (Finset.univ : Finset V)}
    {A : V → Matrix (Fin d) (Fin d) ℝ} {B : V → Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hπ : G.IsEquitablePartition π) (hlead : IsLeaderSingletonPartition leader π)
    (hcell : IsCellConstantDynamics π A B)
    (hQ' : G.HasHeteroQuotientSystemMatrix π A B K C) :
    Matrix.controllabilitySubspace (G.heteroSystemMatrix A B K) (inputMatrix leader C) ≤
      LinearMap.range (extCharMatrix π C).mulVecLin := by
  rw [Matrix.controllabilitySubspace_eq_reachableSubmodule, Matrix.reachableSubmodule_def]
  refine iSup_le fun k ↦ ?_
  rintro _ ⟨u, rfl⟩
  induction k with
  | zero =>
    change (G.heteroSystemMatrix A B K ^ 0 * inputMatrix leader C) *ᵥ u ∈ _
    rw [pow_zero, Matrix.one_mul]
    exact range_inputMatrix_le_range_extCharMatrix hlead C ⟨u, rfl⟩
  | succ k ih =>
    change (G.heteroSystemMatrix A B K ^ (k + 1) * inputMatrix leader C) *ᵥ u ∈ _
    rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact G.range_extCharMatrix_heteroSystemMatrix_invariant hπ hcell hQ' _ ih

/-- **Theorem 3 (Trivial-Cell Necessity for Heterogeneous Networks).** For positive state
dimension $d > 0$, if heterogeneous System (3) is controllable under an equitable partition `π`
isolating the leaders with cell-constant dynamics and a quotient matrix $Q'$, then every cell of
`π` is trivial. -/
theorem forall_isTrivialCell_of_hetero_isControllable {G : MatrixWeightedSignedGraph V d}
    {leader : LIdx ↪ V} {π : Finpartition (Finset.univ : Finset V)}
    {A : V → Matrix (Fin d) (Fin d) ℝ} {B : V → Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hd : 0 < d) (hπ : G.IsEquitablePartition π)
    (hlead : IsLeaderSingletonPartition leader π)
    (hcell : IsCellConstantDynamics π A B)
    (hQ' : G.HasHeteroQuotientSystemMatrix π A B K C)
    (hctrl : Matrix.IsControllable (G.heteroSystemMatrix A B K) (inputMatrix leader C)) :
    ∀ U ∈ π.parts, IsTrivialCell U := by
  have hreach :
      Matrix.controllabilitySubspace (G.heteroSystemMatrix A B K) (inputMatrix leader C) = ⊤ := by
    rw [Matrix.controllabilitySubspace_eq_reachableSubmodule]
    exact hctrl
  have hle :
      Matrix.controllabilitySubspace (G.heteroSystemMatrix A B K) (inputMatrix leader C) ≤
        LinearMap.range (charMatrix π d).mulVecLin :=
    le_trans (G.heteroControllableSubspace_le_range_extCharMatrix hπ hlead hcell hQ')
      (range_extCharMatrix_le_range_charMatrix π C)
  have htop : LinearMap.range (charMatrix π d).mulVecLin = ⊤ := top_unique (hreach ▸ hle)
  have hfin : π.parts.card * d = Fintype.card V * d := by
    have h1 := congrArg (fun S : Submodule ℝ (V × Fin d → ℝ) ↦ Module.finrank ℝ S) htop
    rw [finrank_range_charMatrix, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin] at h1
    exact h1
  exact (forall_isTrivialCell_iff_parts_card_eq π).mpr (Nat.mul_right_cancel hd hfin)

end Controllability

end MatrixWeightedSignedGraph

end HeterogeneousSystems

section ObservabilityAndDualSystem

variable {V : Type*} [Fintype V] [DecidableEq V] {d p q : ℕ}

private lemma kronecker_one_comm_right
    (π : Finpartition (Finset.univ : Finset V)) (M : Matrix (Fin d) (Fin d) ℝ) :
    (1 ⊗ₖ M) * charMatrix π d = charMatrix π d * (1 ⊗ₖ M) := by
  rw [charMatrix_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  symm
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

namespace MatrixWeightedSignedGraph

/-- Transpose expansion of the system matrix $\tilde{L}^\top =
(I_V \otimes A^\top) - L^\top (I_V \otimes K^\top B^\top)$ appearing in Dual System (6). -/
theorem systemMatrix_transpose (G : MatrixWeightedSignedGraph V d)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) :
    (G.systemMatrix A B K)ᵀ =
      (1 ⊗ₖ Aᵀ) - G.laplacianᵀ * (1 ⊗ₖ (Kᵀ * Bᵀ)) := by
  have h1 : ((1 : Matrix V V ℝ) ⊗ₖ A)ᵀ = 1 ⊗ₖ Aᵀ := by
    ext ⟨i, α⟩ ⟨j, β⟩
    simp [Matrix.one_apply, eq_comm]
  have h2 : ((1 : Matrix V V ℝ) ⊗ₖ (B * K))ᵀ = 1 ⊗ₖ (Kᵀ * Bᵀ) := by
    ext ⟨i, α⟩ ⟨j, β⟩
    simp only [Matrix.transpose_apply, Matrix.kronecker_apply, Matrix.one_apply, eq_comm]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, one_mul]
      exact congrFun (congrFun (Matrix.transpose_mul B K) α) β
    · simp [hij]
  rw [systemMatrix_def, Matrix.transpose_sub, Matrix.transpose_mul, h1, h2]

/-- Existence of a dual quotient system matrix $Q^*$ satisfying $A^\top C = C Q_{1*}$ and
$\widehat{L}_{\pi, U W} K^\top B^\top C = C Q_{U W *}$ for all $U, W \in \pi$. -/
def HasDualQuotientSystemMatrix (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V))
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (C : Matrix (Fin d) (Fin q) ℝ) : Prop :=
  ∃ (Q₁s : Matrix (Fin q) (Fin q) ℝ)
    (Q_blks : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ),
    Aᵀ * C = C * Q₁s ∧
    ∀ U W : ↥π.parts, G.quotientLaplacianBlock π U W * Kᵀ * Bᵀ * C = C * Q_blks U W

/-- Definitional unfolding of `HasDualQuotientSystemMatrix`. -/
theorem hasDualQuotientSystemMatrix_def (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V))
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (C : Matrix (Fin d) (Fin q) ℝ) :
    G.HasDualQuotientSystemMatrix π A B K C ↔
      ∃ (Q₁s : Matrix (Fin q) (Fin q) ℝ)
        (Q_blks : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ),
        Aᵀ * C = C * Q₁s ∧
        ∀ U W : ↥π.parts, G.quotientLaplacianBlock π U W * Kᵀ * Bᵀ * C = C * Q_blks U W :=
  Iff.rfl

/-- **Lemma 5 (Dual Intertwining Identity).** For an undirected matrix-weighted signed graph `G`,
an equitable partition `π`, and dual quotient blocks $Q_{1*}, Q_{U W *}$,
$\tilde{L}^\top \tilde{P}_\pi = \tilde{P}_\pi Q^*$. -/
theorem systemMatrix_transpose_mul_extCharMatrix {G : MatrixWeightedSignedGraph V d}
    (hundir : G.IsUndirected)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsEquitablePartition π)
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    {Q₁s : Matrix (Fin q) (Fin q) ℝ}
    {Q_blks : ↥π.parts → ↥π.parts → Matrix (Fin q) (Fin q) ℝ}
    (hAC : Aᵀ * C = C * Q₁s)
    (hQ : ∀ U W : ↥π.parts,
      G.quotientLaplacianBlock π U W * Kᵀ * Bᵀ * C = C * Q_blks U W) :
    (G.systemMatrix A B K)ᵀ * extCharMatrix π C =
      extCharMatrix π C * quotientSystemMatrix Q₁s Q_blks := by
  let IV : Matrix V V ℝ := 1
  let Iπ : Matrix ↥π.parts ↥π.parts ℝ := 1
  have hterm1 : (IV ⊗ₖ Aᵀ) * extCharMatrix π C = extCharMatrix π C * (Iπ ⊗ₖ Q₁s) := by
    calc
      (IV ⊗ₖ Aᵀ) * extCharMatrix π C
        = (charMatrix π d * (Iπ ⊗ₖ Aᵀ)) * (Iπ ⊗ₖ C) := by
            rw [extCharMatrix_def, ← Matrix.mul_assoc, kronecker_one_comm_right]
      _ = charMatrix π d * (((1 : Matrix ↥π.parts ↥π.parts ℝ) * 1) ⊗ₖ (Aᵀ * C)) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
      _ = charMatrix π d * ((Iπ ⊗ₖ C) * (Iπ ⊗ₖ Q₁s)) := by
            rw [hAC, Matrix.mul_kronecker_mul (1 : Matrix ↥π.parts ↥π.parts ℝ) 1 C Q₁s]
      _ = extCharMatrix π C * (Iπ ⊗ₖ Q₁s) := by rw [← Matrix.mul_assoc, ← extCharMatrix_def]
  have hquot :
      G.quotientLaplacian π * (Iπ ⊗ₖ (Kᵀ * Bᵀ)) * (Iπ ⊗ₖ C) =
        (Iπ ⊗ₖ C) * Matrix.comp ↥π.parts ↥π.parts (Fin q) (Fin q) ℝ (Matrix.of Q_blks) := by
    have hKB : (Iπ ⊗ₖ (Kᵀ * Bᵀ)) * (Iπ ⊗ₖ C) = Iπ ⊗ₖ (Kᵀ * Bᵀ * C) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, hKB]
    ext ⟨U, α⟩ ⟨W, δ⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Iπ, Fintype.sum_prod_type, quotientLaplacian_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Matrix.comp_apply, Matrix.of_apply]
    have hLHS :
        (∑ W' : ↥π.parts, ∑ β : Fin d,
          G.quotientLaplacianBlock π U W' α β * ((if W' = W then (1 : ℝ) else 0) *
            (Kᵀ * Bᵀ * C) β δ)) =
          (G.quotientLaplacianBlock π U W * Kᵀ * Bᵀ * C) α δ := by
      rw [sum_univ_eq_single W _ fun W' hW'W ↦ by
        simp only [hW'W, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]]
      simp only [↓reduceIte, one_mul]
      rw [Matrix.mul_assoc (G.quotientLaplacianBlock π U W) Kᵀ Bᵀ,
        Matrix.mul_assoc (G.quotientLaplacianBlock π U W) (Kᵀ * Bᵀ) C, Matrix.mul_apply]
    have hRHS :
        (∑ U' : ↥π.parts, ∑ γ : Fin q,
          ((if U = U' then (1 : ℝ) else 0) * C α γ) * Q_blks U' W γ δ) =
          (C * Q_blks U W) α δ := by
      rw [sum_univ_eq_single U _ fun U' hU'U ↦ by
        simp only [Ne.symm hU'U, ite_false, zero_mul, Finset.sum_const_zero]]
      simp only [↓reduceIte, one_mul]
      rw [Matrix.mul_apply]
    rw [hLHS, hRHS, hQ U W]
  have hterm2 :
      (G.laplacianᵀ * (IV ⊗ₖ (Kᵀ * Bᵀ))) * extCharMatrix π C =
        extCharMatrix π C *
          Matrix.comp ↥π.parts ↥π.parts (Fin q) (Fin q) ℝ (Matrix.of Q_blks) := by
    calc
      (G.laplacianᵀ * (IV ⊗ₖ (Kᵀ * Bᵀ))) * extCharMatrix π C
        = (G.laplacian * ((IV ⊗ₖ (Kᵀ * Bᵀ)) * charMatrix π d)) * (Iπ ⊗ₖ C) := by
            rw [G.laplacian_transpose_of_isUndirected hundir, extCharMatrix_def,
              Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ((G.laplacian * charMatrix π d) * (Iπ ⊗ₖ (Kᵀ * Bᵀ))) * (Iπ ⊗ₖ C) := by
            rw [kronecker_one_comm_right, ← Matrix.mul_assoc]
      _ = charMatrix π d * (G.quotientLaplacian π * (Iπ ⊗ₖ (Kᵀ * Bᵀ)) * (Iπ ⊗ₖ C)) := by
            rw [G.laplacian_mul_charMatrix hπ, Matrix.mul_assoc (charMatrix π d),
              Matrix.mul_assoc (charMatrix π d)]
      _ = extCharMatrix π C *
            Matrix.comp ↥π.parts ↥π.parts (Fin q) (Fin q) ℝ (Matrix.of Q_blks) := by
            rw [hquot, ← Matrix.mul_assoc, ← extCharMatrix_def]
  rw [G.systemMatrix_transpose A B K, quotientSystemMatrix_def, Matrix.sub_mul, Matrix.mul_sub,
    hterm1, hterm2]

/-- **Lemma 5 ($\mathrm{im}(\tilde{P}_\pi)$ Invariance under $\tilde{L}^\top$).** For an undirected
graph `G`, an equitable partition `π`, and `HasDualQuotientSystemMatrix`,
$\mathrm{im}(\tilde{P}_\pi)$ is $\tilde{L}^\top$-invariant. -/
theorem range_extCharMatrix_systemMatrix_transpose_invariant
    {G : MatrixWeightedSignedGraph V d} (hundir : G.IsUndirected)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsEquitablePartition π)
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hQs : G.HasDualQuotientSystemMatrix π A B K C) :
    ∀ v ∈ LinearMap.range (extCharMatrix π C).mulVecLin,
      (G.systemMatrix A B K)ᵀ *ᵥ v ∈ LinearMap.range (extCharMatrix π C).mulVecLin := by
  obtain ⟨Q₁s, Q_blks, hAC, hQblk⟩ := hQs
  rintro _ ⟨w, rfl⟩
  refine ⟨quotientSystemMatrix Q₁s Q_blks *ᵥ w, ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    G.systemMatrix_transpose_mul_extCharMatrix hundir hπ hAC hQblk]

section ObservabilityAndDuality

variable {LIdx : Type*} [Fintype LIdx] [DecidableEq LIdx]

/-- **Kalman Duality (Systems (5) and (6)).** Observability of System (5) with state matrix
$\tilde{L}$ and output matrix $\tilde{M}^\top$ is equivalent to controllability of Dual System (6)
with state matrix $\tilde{L}^\top$ and input matrix $\tilde{M}$. -/
theorem system_isObservable_iff_dual_isControllable (G : MatrixWeightedSignedGraph V d)
    (leader : LIdx ↪ V) (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin d) ℝ) (C : Matrix (Fin d) (Fin q) ℝ) :
    Matrix.IsObservable (G.systemMatrix A B K) (inputMatrix leader C)ᵀ ↔
      Matrix.IsControllable (G.systemMatrix A B K)ᵀ (inputMatrix leader C) := by
  rw [Matrix.isObservable_iff_isControllable_transpose, Matrix.transpose_transpose]

/-- Controllable subspace upper bound $\langle \tilde{L}^\top \mid \tilde{M} \rangle \subseteq
\mathrm{im}(\tilde{P}_\pi)$ for Dual System (6). -/
theorem dualControllableSubspace_le_range_extCharMatrix
    {G : MatrixWeightedSignedGraph V d} (hundir : G.IsUndirected)
    {leader : LIdx ↪ V} {π : Finpartition (Finset.univ : Finset V)}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hπ : G.IsEquitablePartition π) (hlead : IsLeaderSingletonPartition leader π)
    (hQs : G.HasDualQuotientSystemMatrix π A B K C) :
    Matrix.controllabilitySubspace (G.systemMatrix A B K)ᵀ (inputMatrix leader C) ≤
      LinearMap.range (extCharMatrix π C).mulVecLin := by
  rw [Matrix.controllabilitySubspace_eq_reachableSubmodule, Matrix.reachableSubmodule_def]
  refine iSup_le fun k ↦ ?_
  rintro _ ⟨u, rfl⟩
  induction k with
  | zero =>
    change ((G.systemMatrix A B K)ᵀ ^ 0 * inputMatrix leader C) *ᵥ u ∈ _
    rw [pow_zero, Matrix.one_mul]
    exact range_inputMatrix_le_range_extCharMatrix hlead C ⟨u, rfl⟩
  | succ k ih =>
    change ((G.systemMatrix A B K)ᵀ ^ (k + 1) * inputMatrix leader C) *ᵥ u ∈ _
    rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact G.range_extCharMatrix_systemMatrix_transpose_invariant hundir hπ hQs _ ih

/-- **Theorem 6 (Dual Uncontrollability under Nontrivial Cells).** For positive state dimension
$d > 0$ on an undirected network `G`, if an equitable partition `π` isolating the output nodes
admits a dual quotient system matrix $Q^*$ and contains a nontrivial cell, then Dual System (6)
is uncontrollable. -/
theorem dual_not_isControllable_of_nontrivial_cell
    {G : MatrixWeightedSignedGraph V d}
    {leader : LIdx ↪ V} {π : Finpartition (Finset.univ : Finset V)}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hd : 0 < d) (hundir : G.IsUndirected) (hπ : G.IsEquitablePartition π)
    (hlead : IsLeaderSingletonPartition leader π)
    (hQs : G.HasDualQuotientSystemMatrix π A B K C)
    (hnontriv : ∃ U ∈ π.parts, IsNontrivialCell U) :
    ¬ Matrix.IsControllable (G.systemMatrix A B K)ᵀ (inputMatrix leader C) := by
  intro hctrl
  have hreach :
      Matrix.controllabilitySubspace (G.systemMatrix A B K)ᵀ (inputMatrix leader C) = ⊤ := by
    rw [Matrix.controllabilitySubspace_eq_reachableSubmodule]
    exact hctrl
  have hle :
      Matrix.controllabilitySubspace (G.systemMatrix A B K)ᵀ (inputMatrix leader C) ≤
        LinearMap.range (charMatrix π d).mulVecLin :=
    le_trans (G.dualControllableSubspace_le_range_extCharMatrix hundir hπ hlead hQs)
      (range_extCharMatrix_le_range_charMatrix π C)
  have htop : LinearMap.range (charMatrix π d).mulVecLin = ⊤ := top_unique (hreach ▸ hle)
  have hfin : π.parts.card * d = Fintype.card V * d := by
    have h1 := congrArg (fun S : Submodule ℝ (V × Fin d → ℝ) ↦ Module.finrank ℝ S) htop
    rw [finrank_range_charMatrix, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin] at h1
    exact h1
  have hlt : π.parts.card < Fintype.card V := (parts_card_lt_iff_exists_nontrivial π).mpr hnontriv
  exact Nat.ne_of_lt hlt (Nat.mul_right_cancel hd hfin)

/-- **Theorem 6 (Unobservability of System (5) under Nontrivial Cells).** Under the hypotheses of
Theorem 6, System (5) $(\tilde{L}, \tilde{M}^\top)$ is unobservable. -/
theorem system_not_isObservable_of_nontrivial_cell
    {G : MatrixWeightedSignedGraph V d}
    {leader : LIdx ↪ V} {π : Finpartition (Finset.univ : Finset V)}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin p) ℝ}
    {K : Matrix (Fin p) (Fin d) ℝ} {C : Matrix (Fin d) (Fin q) ℝ}
    (hd : 0 < d) (hundir : G.IsUndirected) (hπ : G.IsEquitablePartition π)
    (hlead : IsLeaderSingletonPartition leader π)
    (hQs : G.HasDualQuotientSystemMatrix π A B K C)
    (hnontriv : ∃ U ∈ π.parts, IsNontrivialCell U) :
    ¬ Matrix.IsObservable (G.systemMatrix A B K) (inputMatrix leader C)ᵀ := by
  rw [G.system_isObservable_iff_dual_isControllable]
  exact G.dual_not_isControllable_of_nontrivial_cell hd hundir hπ hlead hQs hnontriv

/-- Existence of a primal quotient system matrix $Q$ in the first-order regime
$A = 0$, $B = I_d$, $K = I_d$, $C = I_d$. -/
theorem hasQuotientSystemMatrix_firstOrder (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.HasQuotientSystemMatrix (p := d) (q := d) π 0 1 1 1 :=
  ⟨0, fun U W ↦ G.quotientLaplacianBlock π U W, by simp, fun U W ↦ by simp⟩

/-- Existence of a dual quotient system matrix $Q^*$ in the first-order regime
$A = 0$, $B = I_d$, $K = I_d$, $C = I_d$. -/
theorem hasDualQuotientSystemMatrix_firstOrder (G : MatrixWeightedSignedGraph V d)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.HasDualQuotientSystemMatrix (p := d) (q := d) π 0 1 1 1 :=
  ⟨0, fun U W ↦ G.quotientLaplacianBlock π U W, by simp, fun U W ↦ by simp⟩

/-- **Corollary 3 (First-Order Uncontrollability and Unobservability).** When $A = 0$ and
$B = K = C = I_d$ on an undirected network `G` with $d > 0$, if a leader-isolating equitable
partition `π` contains a nontrivial cell, then System (5) is both uncontrollable and
unobservable. -/
theorem firstOrder_not_isControllable_and_not_isObservable
    {G : MatrixWeightedSignedGraph V d}
    {leader : LIdx ↪ V} {π : Finpartition (Finset.univ : Finset V)}
    (hd : 0 < d) (hundir : G.IsUndirected) (hπ : G.IsEquitablePartition π)
    (hlead : IsLeaderSingletonPartition leader π)
    (hnontriv : ∃ U ∈ π.parts, IsNontrivialCell U) :
    ¬ Matrix.IsControllable (G.systemMatrix (p := d) 0 1 1) (inputMatrix (q := d) leader 1) ∧
      ¬ Matrix.IsObservable (G.systemMatrix (p := d) 0 1 1) (inputMatrix (q := d) leader 1)ᵀ := by
  refine ⟨?_, G.system_not_isObservable_of_nontrivial_cell hd hundir hπ hlead
    (G.hasDualQuotientSystemMatrix_firstOrder π) hnontriv⟩
  intro hctrl
  have htriv := G.forall_isTrivialCell_of_isControllable hd hπ hlead
    (G.hasQuotientSystemMatrix_firstOrder π) hctrl
  have hlt : π.parts.card < Fintype.card V := (parts_card_lt_iff_exists_nontrivial π).mpr hnontriv
  exact Nat.ne_of_lt hlt ((forall_isTrivialCell_iff_parts_card_eq π).mp htriv)

end ObservabilityAndDuality

end MatrixWeightedSignedGraph

end ObservabilityAndDualSystem

end Papers.arxiv_2204_00995
