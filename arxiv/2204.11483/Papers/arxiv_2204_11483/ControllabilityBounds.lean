module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanhao Zhao, "Estimation of Strong
   Structural Controllable Subspace of Network: Equitable Partition Method", arXiv:2204.11483v2,
   https://arxiv.org/abs/2204.11483. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11483.EquitableQuotient
import Mathlib.Data.Nat.Find

/-!
# Strong Structural Controllable Subspace Upper Bounds and Invariant Nodes

This module formalizes the scalar-weight embedding, the minimal $L$-invariant subspace
characterization of controllable subspaces, Lemma 1, Lemma 3, Theorem 1, the tight-bound
invariant-node property of Section IV.D, and a non-vacuous four-node diamond network example under
standard Lean axioms:

1. **Scalar-weighted networks (`MatrixWeightedGraph.ofScalarWeights`,
   `isEquitablePartition_ofScalarWeights_iff`)**: embedding scalar-weighted networks ($d = 1$)
   into matrix-weighted graphs (Remark 1).
2. **Minimal $L$-invariant subspace (`controllableSubspace_eq_sInf_invariant`)**: characterization
   of $\mathcal{W} = \langle L \mid M \rangle$ as the smallest $L$-invariant subspace containing
   $\mathrm{im}(M)$.
3. **Lemma 1 (`strongStructuralControllableSubspace_le_of_forall_le`)**: if $\mathcal{W}_w \subseteq
   \mathcal{W}_*$ for every weight selection $w$, then $\mathcal{W}' \subseteq \mathcal{W}_*$.
4. **Lemma 3 (`controllableSubspace_le_range_charMatrix_of_range_le`,
   `controllableSubspace_le_range_charMatrix`, `controllabilityRank_le_of_ep`,
   `exists_non_singleton_leader_ep_counterexample`)**: if $\pi$ is an equitable partition of $G$
   with $\mathrm{im}(M) \subseteq \mathrm{im}(P_\pi)$ (in particular, when every leader is a
   singleton cell of $\pi$), then $\mathcal{W} \subseteq \mathrm{im}(P_\pi)$ and
   $\mathrm{rank}\,\mathcal{W} \le k d$; without $\mathrm{im}(M) \subseteq \mathrm{im}(P_\pi)$,
   both Lemma 3 and Theorem 1 fail on $K_2$ with a single-cell equitable partition.
5. **Theorem 1 (`strongStructuralControllableSubspace_le_range_charMatrix_of_range_le`,
   `finrank_strongStructuralControllableSubspace_le_of_range_le`,
   `strongStructuralControllableSubspace_le_range_charMatrix`,
   `finrank_strongStructuralControllableSubspace_le`,
   `strongStructuralControllableSubspace_le_of_coarsening`, `exists_min_cell_ep_upper_bound`,
   `exists_min_cell_not_coarsening_counterexample`)**: if some admissible weight selection realizes
   an equitable partition $\pi$ with $\mathrm{im}(M) \subseteq \mathrm{im}(P_\pi)$ (e.g., singleton
   leaders), then $\mathcal{W}' \subseteq \mathrm{im}(P_\pi)$ and $\dim \mathcal{W}' \le k d$;
   choosing $\pi_{jm}$ with the fewest cells yields the sharpest partition bound without assuming
   coarsening.
6. **Invariant attribute (`not_isStronglyStructurallyControllable_of_card_lt`,
   `strongStructuralControllableSubspace_eq_range_charMatrix_of_finrank_eq`,
   `singleton_node_controllable_of_tight`)**: when $k < |V|$ ($0 < d$), the network is not
   strongly structurally controllable; when $\dim \mathcal{W}' = k d$, $\mathcal{W}' =
   \mathrm{im}(P_\pi)$ and every singleton-cell node is invariantly controllable across all
   admissible weight selections.
7. **Four-node diamond witness (`fourNodeDiamondWeightFamily`,
   `fourNodeDiamondWeightFamily_nonvacuous_bound`)**: concrete non-degenerate instantiation on
   Figure 1 (`Fin 4`, $d = 2$, single leader `0`).

## Main declarations

- `MatrixWeightedGraph.ofScalarWeights`, `isEquitablePartition_ofScalarWeights_iff`.
- `controllableSubspace_le_of_invariant`, `controllableSubspace_eq_sInf_invariant`.
- `strongStructuralControllableSubspace_le_of_forall_le`,
  `strongStructuralControllableSubspace_le`.
- `controllableSubspace_le_range_charMatrix_of_range_le`,
  `controllableSubspace_le_range_charMatrix`, `controllabilityRank_le_of_ep`,
  `exists_non_singleton_leader_ep_counterexample`.
- `strongStructuralControllableSubspace_le_range_charMatrix_of_range_le`,
  `finrank_strongStructuralControllableSubspace_le_of_range_le`,
  `strongStructuralControllableSubspace_le_range_charMatrix`,
  `finrank_strongStructuralControllableSubspace_le`,
  `strongStructuralControllableSubspace_le_of_coarsening`, `exists_min_cell_ep_upper_bound`,
  `exists_min_cell_not_coarsening_counterexample`.
- `not_isStronglyStructurallyControllable_of_card_lt`,
  `strongStructuralControllableSubspace_eq_range_charMatrix_of_finrank_eq`,
  `range_charMatrix_le_controllableSubspace_of_tight`, `singleton_node_controllable_of_tight`.
- `fourNodeDiamondWeightFamily`, `fourNodeDiamondWeightFamily_nonvacuous_bound`.

## Source correspondence

Formalizes Remark 1 (line 111), Lemma 1 (lines 130--132), Lemma 3 (lines 181--194), Theorem 1
(lines 195--205), and Section IV.D ("Invariant attribute of strong structural controllability
analysis", lines 229--232) of Lanhao Zhao, *Estimation of Strong Structural Controllable Subspace
of Network: Equitable Partition Method*, `arXiv:2204.11483v2`
(`conference_101719.tex`).
-/

namespace Papers.arxiv_2204_11483

open Matrix Finset

public section

namespace MatrixWeightedGraph

section ScalarEmbedding

variable {V : Type*} {R : Type*}

/-- **Remark 1 (`conference_101719.tex`, line 111)**: embedding a loopless scalar-weighted graph
with weights $w_{ij} \in R$ as a $1 \times 1$ matrix-weighted graph `MatrixWeightedGraph V 1 R`. -/
@[expose, nolint defsWithUnderscore]
def ofScalarWeights [Zero R] (w : V → V → R) (hw : ∀ i : V, w i i = 0) :
    MatrixWeightedGraph V 1 R where
  weight i j := Matrix.of fun _ _ ↦ w i j
  weight_diag i := by
    ext a b
    fin_cases a
    fin_cases b
    simp [hw i]

theorem ofScalarWeights_def [Zero R] (w : V → V → R) (hw : ∀ i : V, w i i = 0) :
    ofScalarWeights w hw =
      { weight := fun i j ↦ Matrix.of fun _ _ ↦ w i j
        weight_diag := fun i ↦ by
          ext a b
          fin_cases a
          fin_cases b
          simp [hw i] } :=
  rfl

@[simp]
theorem ofScalarWeights_weight_apply [Zero R] (w : V → V → R) (hw : ∀ i : V, w i i = 0)
    (i j : V) (a b : Fin 1) :
    (ofScalarWeights w hw).weight i j a b = w i j :=
  rfl

end ScalarEmbedding

end MatrixWeightedGraph

section ScalarEquitable

variable {V : Type*} {R : Type*}

/-- For a scalar-weighted network (`d = 1`), `IsEquitablePartition` reduces to equality of scalar
row sums into every cell $V_{c_2}$. -/
theorem isEquitablePartition_ofScalarWeights_iff [Fintype V] [Ring R] [DecidableEq R]
    {k : ℕ} (w : V → V → R) (hw : ∀ i : V, w i i = 0) (π : GraphPartition V k) :
    IsEquitablePartition (MatrixWeightedGraph.ofScalarWeights w hw) π ↔
      ∀ (c₁ c₂ : Fin k) (r s : V), π.cell r = c₁ → π.cell s = c₁ →
        (∑ t ∈ Finset.univ.filter (fun t ↦ π.cell t = c₂), w r t) =
          ∑ t ∈ Finset.univ.filter (fun t ↦ π.cell t = c₂), w s t := by
  rw [isEquitablePartition_iff_sum_cell]
  constructor
  · intro h c₁ c₂ r s hr hs
    have hmat := h c₁ c₂ r s hr hs
    simpa [Matrix.sum_apply] using congrFun (congrFun hmat 0) 0
  · intro h c₁ c₂ r s hr hs
    ext a b
    fin_cases a
    fin_cases b
    simpa [Matrix.sum_apply] using h c₁ c₂ r s hr hs

end ScalarEquitable

section MinimalInvariant

variable {V : Type*} [Fintype V] [DecidableEq V] {d m : ℕ}

/-- Any $L$-invariant subspace $S$ containing $\mathrm{im}(M)$ contains the controllable
subspace $\mathcal{W} = \langle L \mid M \rangle$. -/
theorem controllableSubspace_le_of_invariant
    (G : MatrixWeightedGraph V d ℝ) (leaders : Fin m → V)
    {S : Submodule ℝ (V × Fin d → ℝ)}
    (hm : LinearMap.range (leaderInputMatrix leaders d ℝ).mulVecLin ≤ S)
    (hinv : Submodule.map G.laplacianMatrix.mulVecLin S ≤ S) :
    controllableSubspace G leaders ≤ S := by
  rw [controllableSubspace_eq_reachableSubmodule, Matrix.reachableSubmodule_def]
  refine iSup_le fun t ↦ ?_
  induction t with
  | zero =>
    simpa using hm
  | succ t ih =>
    rintro _ ⟨u, rfl⟩
    have hpow : G.laplacianMatrix ^ (t + 1) * leaderInputMatrix leaders d ℝ =
        G.laplacianMatrix * (G.laplacianMatrix ^ t * leaderInputMatrix leaders d ℝ) := by
      rw [pow_succ', Matrix.mul_assoc]
    simp only [mulVecLin_apply] at ih ⊢
    rw [hpow, ← Matrix.mulVec_mulVec]
    exact hinv ⟨_, ih ⟨u, rfl⟩, rfl⟩

/-- **Minimal $L$-invariant subspace (`conference_101719.tex`, line 121)**: $\mathcal{W} =
\langle L \mid M \rangle$ equals the intersection of all $L$-invariant subspaces containing
$\mathrm{im}(M)$. -/
theorem controllableSubspace_eq_sInf_invariant
    (G : MatrixWeightedGraph V d ℝ) (leaders : Fin m → V) :
    controllableSubspace G leaders =
      sInf {S : Submodule ℝ (V × Fin d → ℝ) |
        LinearMap.range (leaderInputMatrix leaders d ℝ).mulVecLin ≤ S ∧
          Submodule.map G.laplacianMatrix.mulVecLin S ≤ S} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf fun S hS ↦ ?_
    exact controllableSubspace_le_of_invariant G leaders hS.1 hS.2
  · exact sInf_le ⟨range_leaderInputMatrix_le_controllableSubspace G leaders,
      map_laplacian_controllableSubspace_le G leaders⟩

end MinimalInvariant

section LemmaOneAndThree

variable {V : Type*} [Fintype V] [DecidableEq V] {d k m : ℕ}

/-- **Lemma 1 (`conference_101719.tex`, lines 130--132)**: if
$\mathcal{W}_w \subseteq \mathcal{W}_*$ for every admissible weight selection $w$, then
$\mathcal{W}' \subseteq \mathcal{W}_*$. -/
theorem strongStructuralControllableSubspace_le_of_forall_le
    (W : WeightFamily V d) (leaders : Fin m → V)
    {W_star : Submodule ℝ (V × Fin d → ℝ)}
    (hall : ∀ w : W.Index, controllableSubspace (W.graphs w) leaders ≤ W_star) :
    strongStructuralControllableSubspace W leaders ≤ W_star := by
  obtain ⟨w₀⟩ := W.nonempty_index
  exact le_trans (iInf_le _ w₀) (hall w₀)

/-- For every admissible weight selection $w$, $\mathcal{W}' \subseteq \mathcal{W}_w$. -/
theorem strongStructuralControllableSubspace_le
    (W : WeightFamily V d) (leaders : Fin m → V) (w : W.Index) :
    strongStructuralControllableSubspace W leaders ≤
      controllableSubspace (W.graphs w) leaders := by
  rw [strongStructuralControllableSubspace_def W leaders]
  exact iInf_le _ w

/-- **Lemma 3 (column-inclusion form, `conference_101719.tex`, lines 181--194)**: if $\pi$ is an
equitable partition of $G$ and $\mathrm{im}(M) \subseteq \mathrm{im}(P_\pi)$, then the
controllable subspace $\mathcal{W}$ satisfies $\mathcal{W} \subseteq \mathrm{im}(P_\pi)$. -/
theorem controllableSubspace_le_range_charMatrix_of_range_le
    (G : MatrixWeightedGraph V d ℝ) (leaders : Fin m → V) (π : GraphPartition V k)
    (hπ : IsEquitablePartition G π)
    (him : LinearMap.range (leaderInputMatrix leaders d ℝ).mulVecLin ≤
      LinearMap.range (π.charMatrix d ℝ).mulVecLin) :
    controllableSubspace G leaders ≤ LinearMap.range (π.charMatrix d ℝ).mulVecLin :=
  controllableSubspace_le_of_invariant G leaders him (map_laplacian_range_charMatrix_le hπ)

/-- **Lemma 3 (`conference_101719.tex`, lines 181--194)**: if $\pi$ is an equitable partition
of $G$ with singleton leaders, then $\mathcal{W} \subseteq \mathrm{im}(P_\pi)$. -/
theorem controllableSubspace_le_range_charMatrix
    (G : MatrixWeightedGraph V d ℝ) (leaders : Fin m → V) (π : GraphPartition V k)
    (hπ : IsEquitablePartition G π)
    (hsingle : ∀ l : Fin m, π.IsSingletonCell (leaders l)) :
    controllableSubspace G leaders ≤ LinearMap.range (π.charMatrix d ℝ).mulVecLin :=
  controllableSubspace_le_range_charMatrix_of_range_le G leaders π hπ
    (range_leaderInputMatrix_le_range_charMatrix π leaders hsingle)

/-- Under an equitable partition $\pi$ with $k$ cells and singleton leaders, the controllability
rank of $(L, M)$ is bounded above by $k d$. -/
theorem controllabilityRank_le_of_ep
    (G : MatrixWeightedGraph V d ℝ) (leaders : Fin m → V) (π : GraphPartition V k)
    (hπ : IsEquitablePartition G π)
    (hsingle : ∀ l : Fin m, π.IsSingletonCell (leaders l)) :
    Matrix.controllabilityRank G.laplacianMatrix (leaderInputMatrix leaders d ℝ) ≤ k * d := by
  rw [Matrix.controllabilityRank_def, ← controllableSubspace_def]
  calc
    Module.finrank ℝ (controllableSubspace G leaders)
      ≤ Module.finrank ℝ (LinearMap.range (π.charMatrix d ℝ).mulVecLin) :=
        Submodule.finrank_mono (controllableSubspace_le_range_charMatrix G leaders π hπ hsingle)
    _ = k * d := π.finrank_range_charMatrix_eq

end LemmaOneAndThree

section TheoremOne

variable {V : Type*} [Fintype V] [DecidableEq V] {d k m : ℕ}

/-- **Theorem 1 (column-inclusion form, `conference_101719.tex`, lines 196--202)**: if some
admissible weight selection $w_0 \in W.\mathrm{Index}$ admits an equitable partition $\pi$ with
$\mathrm{im}(M) \subseteq \mathrm{im}(P_\pi)$, then $\mathcal{W}' \subseteq \mathrm{im}(P_\pi)$. -/
theorem strongStructuralControllableSubspace_le_range_charMatrix_of_range_le
    (W : WeightFamily V d) (leaders : Fin m → V)
    (w₀ : W.Index) (π : GraphPartition V k)
    (hπ : IsEquitablePartition (W.graphs w₀) π)
    (him : LinearMap.range (leaderInputMatrix leaders d ℝ).mulVecLin ≤
      LinearMap.range (π.charMatrix d ℝ).mulVecLin) :
    strongStructuralControllableSubspace W leaders ≤
      LinearMap.range (π.charMatrix d ℝ).mulVecLin :=
  le_trans (strongStructuralControllableSubspace_le W leaders w₀)
    (controllableSubspace_le_range_charMatrix_of_range_le (W.graphs w₀) leaders π hπ him)

/-- **Theorem 1 dimension bound (column-inclusion form, `conference_101719.tex`,
lines 195--205)**: under the hypotheses of
`strongStructuralControllableSubspace_le_range_charMatrix_of_range_le`, the SSC index satisfies
$\dim_{\mathbb{R}} \mathcal{W}' \le k d$. -/
theorem finrank_strongStructuralControllableSubspace_le_of_range_le
    (W : WeightFamily V d) (leaders : Fin m → V)
    (w₀ : W.Index) (π : GraphPartition V k)
    (hπ : IsEquitablePartition (W.graphs w₀) π)
    (him : LinearMap.range (leaderInputMatrix leaders d ℝ).mulVecLin ≤
      LinearMap.range (π.charMatrix d ℝ).mulVecLin) :
    Module.finrank ℝ (strongStructuralControllableSubspace W leaders) ≤ k * d := by
  calc
    Module.finrank ℝ (strongStructuralControllableSubspace W leaders)
      ≤ Module.finrank ℝ (LinearMap.range (π.charMatrix d ℝ).mulVecLin) :=
        Submodule.finrank_mono
          (strongStructuralControllableSubspace_le_range_charMatrix_of_range_le
            W leaders w₀ π hπ him)
    _ = k * d := π.finrank_range_charMatrix_eq

/-- **Theorem 1 (`conference_101719.tex`, lines 196--202)**: if some admissible weight selection
$w_0 \in W.\mathrm{Index}$ admits an equitable partition $\pi$ in which every leader is a
singleton cell, then the strong structural controllable subspace satisfies
$\mathcal{W}' \subseteq \mathrm{im}(P_\pi)$. -/
theorem strongStructuralControllableSubspace_le_range_charMatrix
    (W : WeightFamily V d) (leaders : Fin m → V)
    (w₀ : W.Index) (π : GraphPartition V k)
    (hπ : IsEquitablePartition (W.graphs w₀) π)
    (hsingle : ∀ l : Fin m, π.IsSingletonCell (leaders l)) :
    strongStructuralControllableSubspace W leaders ≤
      LinearMap.range (π.charMatrix d ℝ).mulVecLin :=
  le_trans (strongStructuralControllableSubspace_le W leaders w₀)
    (controllableSubspace_le_range_charMatrix (W.graphs w₀) leaders π hπ hsingle)

/-- **Theorem 1 dimension bound (`conference_101719.tex`, lines 195--205)**: under the hypotheses
of `strongStructuralControllableSubspace_le_range_charMatrix`, the SSC index satisfies
$\dim_{\mathbb{R}} \mathcal{W}' \le k d$. -/
theorem finrank_strongStructuralControllableSubspace_le
    (W : WeightFamily V d) (leaders : Fin m → V)
    (w₀ : W.Index) (π : GraphPartition V k)
    (hπ : IsEquitablePartition (W.graphs w₀) π)
    (hsingle : ∀ l : Fin m, π.IsSingletonCell (leaders l)) :
    Module.finrank ℝ (strongStructuralControllableSubspace W leaders) ≤ k * d := by
  calc
    Module.finrank ℝ (strongStructuralControllableSubspace W leaders)
      ≤ Module.finrank ℝ (LinearMap.range (π.charMatrix d ℝ).mulVecLin) :=
        Submodule.finrank_mono
          (strongStructuralControllableSubspace_le_range_charMatrix W leaders w₀ π hπ hsingle)
    _ = k * d := π.finrank_range_charMatrix_eq

/-- **Theorem 1 coarsening chain (`conference_101719.tex`, line 200)**: if $\pi_{\min}$ coarsens
$\pi_j$ (`π_min.IsCoarsening π_j`) and is realized as an equitable partition at $w_0$ with
singleton leaders, then $\mathcal{W}' \subseteq \mathrm{im}(P_{\pi_{\min}}) \subseteq
\mathrm{im}(P_{\pi_j})$. -/
theorem strongStructuralControllableSubspace_le_of_coarsening
    {k_min k_j : ℕ} (W : WeightFamily V d) (leaders : Fin m → V)
    (w₀ : W.Index) (π_min : GraphPartition V k_min) (π_j : GraphPartition V k_j)
    (hπ : IsEquitablePartition (W.graphs w₀) π_min)
    (hsingle : ∀ l : Fin m, π_min.IsSingletonCell (leaders l))
    (hcoarse : π_min.IsCoarsening π_j) :
    strongStructuralControllableSubspace W leaders ≤
        LinearMap.range (π_min.charMatrix d ℝ).mulVecLin ∧
      LinearMap.range (π_min.charMatrix d ℝ).mulVecLin ≤
        LinearMap.range (π_j.charMatrix d ℝ).mulVecLin :=
  ⟨strongStructuralControllableSubspace_le_range_charMatrix W leaders w₀ π_min hπ hsingle,
    GraphPartition.range_charMatrix_le_of_isCoarsening hcoarse⟩

/-- **Minimal-cell realization (`conference_101719.tex`, lines 195--198)**: whenever at least
one admissible weight selection realizes an equitable partition with singleton leaders, there
exists a realized equitable partition $\pi_{jm}$ with the minimum number of cells $k_{\min}$
bounding $\mathcal{W}' \subseteq \mathrm{im}(P_{\pi_{jm}})$ and $\dim \mathcal{W}' \le
k_{\min} d$. -/
theorem exists_min_cell_ep_upper_bound
    (W : WeightFamily V d) (leaders : Fin m → V)
    (hex : ∃ (k : ℕ) (w : W.Index) (π : GraphPartition V k),
      IsEquitablePartition (W.graphs w) π ∧ ∀ l : Fin m, π.IsSingletonCell (leaders l)) :
    ∃ (k_min : ℕ) (w_min : W.Index) (π_min : GraphPartition V k_min),
      IsEquitablePartition (W.graphs w_min) π_min ∧
      (∀ l : Fin m, π_min.IsSingletonCell (leaders l)) ∧
      strongStructuralControllableSubspace W leaders ≤
        LinearMap.range (π_min.charMatrix d ℝ).mulVecLin ∧
      Module.finrank ℝ (strongStructuralControllableSubspace W leaders) ≤ k_min * d ∧
      ∀ (k : ℕ) (w : W.Index) (π : GraphPartition V k),
        IsEquitablePartition (W.graphs w) π →
        (∀ l : Fin m, π.IsSingletonCell (leaders l)) →
        k_min ≤ k := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ (w : W.Index) (π : GraphPartition V k),
      IsEquitablePartition (W.graphs w) π ∧ ∀ l : Fin m, π.IsSingletonCell (leaders l)
  have hP : ∃ k, P k := hex
  let k_min := Nat.find hP
  obtain ⟨w_min, π_min, hπ_min, hsingle_min⟩ := Nat.find_spec hP
  refine ⟨k_min, w_min, π_min, hπ_min, hsingle_min,
    strongStructuralControllableSubspace_le_range_charMatrix W leaders w_min π_min
      hπ_min hsingle_min,
    finrank_strongStructuralControllableSubspace_le W leaders w_min π_min hπ_min hsingle_min, ?_⟩
  intro k w π hπ hsingle
  exact Nat.find_min' hP ⟨w, π, hπ, hsingle⟩

/-- Counterexample showing that the column-inclusion / singleton-leader hypothesis
$\mathrm{im}(M) \subseteq \mathrm{im}(P_\pi)$ is necessary in Lemma 3 and Theorem 1
(`conference_101719.tex`, lines 181--202): on the two-vertex complete graph $K_2$ with unit
scalar weight, leader `0`, and the single-cell equitable partition $\pi = \{\{0, 1\}\}$, we have
$\mathcal{W} \not\subseteq \mathrm{im}(P_\pi)$ and $\mathcal{W}' \not\subseteq
\mathrm{im}(P_\pi)$. -/
theorem exists_non_singleton_leader_ep_counterexample :
    ∃ (W : WeightFamily.{0, 0} (Fin 2) 1) (leaders : Fin 1 → Fin 2)
      (w₀ : W.Index) (π : GraphPartition (Fin 2) 1),
      IsEquitablePartition (W.graphs w₀) π ∧
      ¬ (LinearMap.range (leaderInputMatrix leaders 1 ℝ).mulVecLin ≤
        LinearMap.range (π.charMatrix 1 ℝ).mulVecLin) ∧
      ¬ (controllableSubspace (W.graphs w₀) leaders ≤
        LinearMap.range (π.charMatrix 1 ℝ).mulVecLin) ∧
      ¬ (strongStructuralControllableSubspace W leaders ≤
        LinearMap.range (π.charMatrix 1 ℝ).mulVecLin) := by
  let G : MatrixWeightedGraph (Fin 2) 1 ℝ :=
    { weight := fun i j ↦ if i = j then 0 else 1
      weight_diag := fun i ↦ by simp }
  let π : GraphPartition (Fin 2) 1 :=
    { cell := fun _ ↦ 0
      surjective := fun c ↦ ⟨0, (Fin.eq_zero c).symm⟩ }
  let leaders : Fin 1 → Fin 2 := fun _ ↦ 0
  let W : WeightFamily.{0, 0} (Fin 2) 1 := ⟨Unit, ⟨()⟩, fun _ ↦ G⟩
  have hπ : IsEquitablePartition G π := by
    rw [isEquitablePartition_iff_sum_cell]
    intro c₁ c₂ r s _ _
    fin_cases c₂
    fin_cases r <;> fin_cases s <;> simp [G, π, Fin.sum_univ_two]
  have hnot_im :
      ¬ (LinearMap.range (leaderInputMatrix leaders 1 ℝ).mulVecLin ≤
        LinearMap.range (π.charMatrix 1 ℝ).mulVecLin) := by
    intro hle
    have hmem :
        (leaderInputMatrix leaders 1 ℝ) *ᵥ (fun _ ↦ (1 : ℝ)) ∈
          LinearMap.range (π.charMatrix 1 ℝ).mulVecLin :=
      hle ⟨fun _ ↦ 1, rfl⟩
    rcases hmem with ⟨x, hx⟩
    have h0 := congr_fun hx (0, 0)
    have h1 := congr_fun hx (1, 0)
    simp only [mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h0 h1
    simp [GraphPartition.charMatrix_def, leaders, π] at h0 h1
    linarith
  have hnot_w :
      ¬ (controllableSubspace G leaders ≤ LinearMap.range (π.charMatrix 1 ℝ).mulVecLin) :=
    fun hle ↦ hnot_im (le_trans (range_leaderInputMatrix_le_controllableSubspace G leaders) hle)
  have hnot_ssc :
      ¬ (strongStructuralControllableSubspace W leaders ≤
        LinearMap.range (π.charMatrix 1 ℝ).mulVecLin) := by
    have h_eq :
        strongStructuralControllableSubspace W leaders = controllableSubspace G leaders := by
      simp [strongStructuralControllableSubspace_def, W]
    rw [h_eq]
    exact hnot_w
  exact ⟨W, leaders, (), π, hπ, hnot_im, hnot_w, hnot_ssc⟩

/-- Counterexample showing that minimizing cell count ($k_{\min} < k_j$) does not imply
partition coarsening or characteristic-subspace inclusion (`conference_101719.tex`, line 200):
on a five-vertex network with singleton leader `0`, there exist realized equitable partitions
$\pi_{\min}$ ($k_{\min} = 3$) and $\pi_j$ ($k_j = 4$) with $k_{\min} < k_j$, yet
$\pi_{\min}$ does not coarsen $\pi_j$, $\mathrm{im}(P_{\pi_{\min}}) \not\subseteq
\mathrm{im}(P_{\pi_j})$, and $\mathcal{W}_{w_j} \not\subseteq \mathrm{im}(P_{\pi_{\min}})$. -/
theorem exists_min_cell_not_coarsening_counterexample :
    ∃ (W : WeightFamily.{0, 0} (Fin 5) 1) (leaders : Fin 1 → Fin 5)
      (w_min w_j : W.Index) (π_min : GraphPartition (Fin 5) 3) (π_j : GraphPartition (Fin 5) 4),
      IsEquitablePartition (W.graphs w_min) π_min ∧
      IsEquitablePartition (W.graphs w_j) π_j ∧
      (∀ l : Fin 1, π_min.IsSingletonCell (leaders l)) ∧
      (∀ l : Fin 1, π_j.IsSingletonCell (leaders l)) ∧
      3 < 4 ∧
      ¬ π_min.IsCoarsening π_j ∧
      ¬ (LinearMap.range (π_min.charMatrix 1 ℝ).mulVecLin ≤
        LinearMap.range (π_j.charMatrix 1 ℝ).mulVecLin) ∧
      ¬ (controllableSubspace (W.graphs w_j) leaders ≤
        LinearMap.range (π_min.charMatrix 1 ℝ).mulVecLin) := by
  let G_min : MatrixWeightedGraph (Fin 5) 1 ℝ :=
    { weight := fun i j ↦
        if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ ((i = 1 ∨ i = 2 ∨ i = 3) ∧ j = 0)
        then 1 else 0
      weight_diag := fun i ↦ by fin_cases i <;> simp }
  let G_j : MatrixWeightedGraph (Fin 5) 1 ℝ :=
    { weight := fun i j ↦
        if (i = 0 ∧ (j = 1 ∨ j = 4)) ∨ ((i = 1 ∨ i = 4) ∧ j = 0)
        then 1 else 0
      weight_diag := fun i ↦ by fin_cases i <;> simp }
  let π_min : GraphPartition (Fin 5) 3 :=
    { cell := fun i ↦ if i = 0 then 0 else if i = 4 then 2 else 1
      surjective := fun c ↦ by
        fin_cases c
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨4, by decide⟩ }
  let π_j : GraphPartition (Fin 5) 4 :=
    { cell := fun i ↦ if i = 0 then 0 else if i = 1 ∨ i = 4 then 1 else if i = 2 then 2 else 3
      surjective := fun c ↦ by
        fin_cases c
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨3, by decide⟩ }
  let leaders : Fin 1 → Fin 5 := fun _ ↦ 0
  let W : WeightFamily.{0, 0} (Fin 5) 1 := ⟨Bool, ⟨false⟩, fun b ↦ if b then G_j else G_min⟩
  have hπ_min : IsEquitablePartition (W.graphs false) π_min := by
    have hweq : ∀ r s : Fin 5, π_min.cell r = π_min.cell s →
        ∀ t : Fin 5, G_min.weight r t = G_min.weight s t := by
      intro r s hrs t
      fin_cases r <;> fin_cases s <;> simp_all [π_min, G_min]
    rw [isEquitablePartition_iff_sum_cell]
    intro c₁ c₂ r s hr hs
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact hweq r s (hr.trans hs.symm) t
  have hπ_j : IsEquitablePartition (W.graphs true) π_j := by
    have hweq : ∀ r s : Fin 5, π_j.cell r = π_j.cell s →
        ∀ t : Fin 5, G_j.weight r t = G_j.weight s t := by
      intro r s hrs t
      fin_cases r <;> fin_cases s <;> simp_all [π_j, G_j]
    rw [isEquitablePartition_iff_sum_cell]
    intro c₁ c₂ r s hr hs
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact hweq r s (hr.trans hs.symm) t
  have hs_min : ∀ l : Fin 1, π_min.IsSingletonCell (leaders l) := by
    intro l u hu
    fin_cases u <;> simp_all [leaders, π_min]
  have hs_j : ∀ l : Fin 1, π_j.IsSingletonCell (leaders l) := by
    intro l u hu
    fin_cases u <;> simp_all [leaders, π_j]
  have hnot_coarse : ¬ π_min.IsCoarsening π_j := by
    intro hc
    have h14 : π_min.cell 1 = π_min.cell 4 := hc 1 4 (by decide)
    revert h14
    decide
  have hnot_im :
      ¬ (LinearMap.range (π_min.charMatrix 1 ℝ).mulVecLin ≤
        LinearMap.range (π_j.charMatrix 1 ℝ).mulVecLin) := by
    intro hle
    let y : Fin 3 × Fin 1 → ℝ := fun q ↦ if q.1 = 1 then 1 else 0
    rcases hle ⟨y, rfl⟩ with ⟨x, hx⟩
    have h1 := congr_fun hx (1, 0)
    have h4 := congr_fun hx (4, 0)
    have hcard : ({x ∈ ({0} : Finset (Fin 1)) | (0 : Fin 1) = x}).card = 1 := by decide
    have h1' : x (1, 0) = 1 := by
      simpa [mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        GraphPartition.charMatrix_def, π_min, π_j, y, hcard] using h1
    have h4' : x (1, 0) = 0 := by
      simpa [mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        GraphPartition.charMatrix_def, π_min, π_j, y] using h4
    linarith
  have hnot_w :
      ¬ (controllableSubspace (W.graphs true) leaders ≤
        LinearMap.range (π_min.charMatrix 1 ℝ).mulVecLin) := by
    intro hle
    have hmem :
        ((W.graphs true).laplacianMatrix * leaderInputMatrix leaders 1 ℝ) *ᵥ
            (fun _ ↦ (1 : ℝ)) ∈
          LinearMap.range (π_min.charMatrix 1 ℝ).mulVecLin := by
      apply hle
      rw [controllableSubspace_eq_reachableSubmodule]
      simpa using Matrix.pow_mul_mulVec_mem_reachableSubmodule
        (W.graphs true).laplacianMatrix (leaderInputMatrix leaders 1 ℝ) 1 (fun _ ↦ 1)
    rcases hmem with ⟨x, hx⟩
    have h1 := congr_fun hx (1, 0)
    have h2 := congr_fun hx (2, 0)
    simp only [mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.mul_apply] at h1 h2
    simp [W, G_j, MatrixWeightedGraph.laplacianMatrix_def,
      MatrixWeightedGraph.degBlockMatrix_def, MatrixWeightedGraph.adjBlockMatrix_def,
      MatrixWeightedGraph.vertexDegree_eq_sum, leaderInputMatrix_def, leaders,
      GraphPartition.charMatrix_def, π_min, Fin.sum_univ_five] at h1 h2
    linarith
  exact ⟨W, leaders, false, true, π_min, π_j, hπ_min, hπ_j, hs_min, hs_j,
    by decide, hnot_coarse, hnot_im, hnot_w⟩

end TheoremOne

section InvariantAttribute

variable {V : Type*} [Fintype V] [DecidableEq V] {d k m : ℕ}

/-- **Section IV.D non-controllability criterion (`conference_101719.tex`, line 230)**: if
$0 < d$ and the equitable partition $\pi$ has strictly fewer cells than vertices
($k < |V|$), then $\mathcal{W}' \neq \top$ and the network is not strongly structurally
controllable. -/
theorem not_isStronglyStructurallyControllable_of_card_lt
    (W : WeightFamily V d) (leaders : Fin m → V)
    (hd : 0 < d) (hk : k < Fintype.card V)
    (w₀ : W.Index) (π : GraphPartition V k)
    (hπ : IsEquitablePartition (W.graphs w₀) π)
    (hsingle : ∀ l : Fin m, π.IsSingletonCell (leaders l)) :
    strongStructuralControllableSubspace W leaders ≠ ⊤ ∧
      ¬ IsStronglyStructurallyControllable W leaders := by
  have hfin := finrank_strongStructuralControllableSubspace_le W leaders w₀ π hπ hsingle
  have hlt : k * d < Fintype.card V * d := Nat.mul_lt_mul_of_pos_right hk hd
  have hne_top : strongStructuralControllableSubspace W leaders ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hfin
    simp [Fintype.card_prod] at hfin
    omega
  refine ⟨hne_top, ?_⟩
  intro hssc
  apply hne_top
  rw [strongStructuralControllableSubspace_def, iInf_eq_top]
  intro w
  rw [controllableSubspace_eq_reachableSubmodule]
  exact hssc w

/-- **Section IV.D tight-bound equality (`conference_101719.tex`, line 232)**: if
$\mathcal{W}' \subseteq \mathrm{im}(P_\pi)$ and $\dim_{\mathbb{R}} \mathcal{W}' = k d$, then
$\mathcal{W}' = \mathrm{im}(P_\pi)$. -/
theorem strongStructuralControllableSubspace_eq_range_charMatrix_of_finrank_eq
    (W : WeightFamily V d) (leaders : Fin m → V) (π : GraphPartition V k)
    (hle : strongStructuralControllableSubspace W leaders ≤
      LinearMap.range (π.charMatrix d ℝ).mulVecLin)
    (hdim : Module.finrank ℝ (strongStructuralControllableSubspace W leaders) = k * d) :
    strongStructuralControllableSubspace W leaders =
      LinearMap.range (π.charMatrix d ℝ).mulVecLin := by
  show strongStructuralControllableSubspace W leaders =
    LinearMap.range (π.charMatrix d ℝ).mulVecLin
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [hdim, π.finrank_range_charMatrix_eq]

/-- When the equitable-partition bound is tight ($\dim_{\mathbb{R}} \mathcal{W}' = k d$), every
admissible weight selection $w$ satisfies $\mathrm{im}(P_\pi) \subseteq \mathcal{W}_w$. -/
theorem range_charMatrix_le_controllableSubspace_of_tight
    (W : WeightFamily V d) (leaders : Fin m → V) (π : GraphPartition V k)
    (hle : strongStructuralControllableSubspace W leaders ≤
      LinearMap.range (π.charMatrix d ℝ).mulVecLin)
    (hdim : Module.finrank ℝ (strongStructuralControllableSubspace W leaders) = k * d)
    (w : W.Index) :
    LinearMap.range (π.charMatrix d ℝ).mulVecLin ≤
      controllableSubspace (W.graphs w) leaders := by
  rw [← strongStructuralControllableSubspace_eq_range_charMatrix_of_finrank_eq
    W leaders π hle hdim]
  exact strongStructuralControllableSubspace_le W leaders w

/-- **Section IV.D invariant node controllability (`conference_101719.tex`, line 232)**: when the
equitable-partition upper bound is tight ($\dim_{\mathbb{R}} \mathcal{W}' = k d$), every
singleton cell vertex $v$ of $\pi$ has every local coordinate vector $e_{(v, a)}$ contained in
$\mathcal{W}'$ and hence controllable under every admissible weight selection $w$. -/
theorem singleton_node_controllable_of_tight
    (W : WeightFamily V d) (leaders : Fin m → V) (π : GraphPartition V k)
    (hle : strongStructuralControllableSubspace W leaders ≤
      LinearMap.range (π.charMatrix d ℝ).mulVecLin)
    (hdim : Module.finrank ℝ (strongStructuralControllableSubspace W leaders) = k * d)
    {v : V} (hv : π.IsSingletonCell v) (a : Fin d) (w : W.Index) :
    Pi.single (v, a) (1 : ℝ) ∈ controllableSubspace (W.graphs w) leaders := by
  apply range_charMatrix_le_controllableSubspace_of_tight W leaders π hle hdim w
  refine ⟨Pi.single (π.cell v, a) (1 : ℝ), ?_⟩
  ext ⟨i, b⟩
  simp only [mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (π.cell v)]
  · rw [Finset.sum_eq_single a]
    · by_cases hi : i = v
      · subst hi
        simp [Pi.single_apply, eq_comm]
      · have hcell : π.cell i ≠ π.cell v := fun h ↦ hi (hv i h)
        simp [hi, hcell]
    · intro b' _ hb'
      simp [Ne.symm hb']
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  · intro c' _ hc'
    simp [Ne.symm hc']
  · intro hc
    exact False.elim (hc (Finset.mem_univ (π.cell v)))

end InvariantAttribute

section DiamondExample

/-- Non-degenerate two-element weight family on the four-node diamond network (`Fin 4`, `d = 2`):
- `false` selects symmetric weights $A_{01} = A_{02} = I_2$ and $A_{13} = A_{23} = 2 I_2$,
  realizing the nontrivial equitable partition $\{\{0\}, \{1, 2\}, \{3\}\}$;
- `true` selects distinct weights $A_{01} = I_2$, $A_{02} = 2 I_2$, $A_{13} = I_2$,
  $A_{23} = 3 I_2$, breaking equitability. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fourNodeDiamondWeightFamily : WeightFamily.{0, 0} (Fin 4) 2 where
  Index := Bool
  nonempty_index := ⟨false⟩
  graphs b :=
    if b then
      fourNodeDiamondGraph (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ((3 : ℝ) • 1)
    else
      fourNodeDiamondGraph (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((2 : ℝ) • 1) ((2 : ℝ) • 1)

/-- Joint non-vacuity verification on `fourNodeDiamondWeightFamily` with single leader `0`:
1. The two admissible weight selections are distinct (`graphs false ≠ graphs true`).
2. `fourNodeDiamondPartition` (`{{0}, {1, 2}, {3}}`) is equitable for `graphs false` and not
   equitable for `graphs true`.
3. Leader `0` is a singleton cell of `fourNodeDiamondPartition`.
4. $\mathcal{W}' \subseteq \mathrm{im}(P_\pi)$ with $\dim_{\mathbb{R}} \mathcal{W}' \le 6 < 8$,
   so the network is not strongly structurally controllable. -/
theorem fourNodeDiamondWeightFamily_nonvacuous_bound :
    let leaders : Fin 1 → Fin 4 := fun _ ↦ 0
    fourNodeDiamondWeightFamily.graphs false ≠ fourNodeDiamondWeightFamily.graphs true ∧
    IsEquitablePartition (fourNodeDiamondWeightFamily.graphs false) fourNodeDiamondPartition ∧
    ¬ IsEquitablePartition (fourNodeDiamondWeightFamily.graphs true) fourNodeDiamondPartition ∧
    (∀ l : Fin 1, fourNodeDiamondPartition.IsSingletonCell (leaders l)) ∧
    strongStructuralControllableSubspace fourNodeDiamondWeightFamily leaders ≤
      LinearMap.range (fourNodeDiamondPartition.charMatrix 2 ℝ).mulVecLin ∧
    Module.finrank ℝ (strongStructuralControllableSubspace fourNodeDiamondWeightFamily leaders) ≤
      6 ∧
    ¬ IsStronglyStructurallyControllable fourNodeDiamondWeightFamily leaders := by
  intro leaders
  have hne :
      fourNodeDiamondWeightFamily.graphs false ≠ fourNodeDiamondWeightFamily.graphs true := by
    intro heq
    have h02 := congrFun (congrFun (congrArg MatrixWeightedGraph.weight heq) 0) 2
    have h00 := congrFun (congrFun h02 0) 0
    simp [fourNodeDiamondWeightFamily, fourNodeDiamondGraph_def] at h00
  have hep_false :
      IsEquitablePartition
        (fourNodeDiamondWeightFamily.graphs false) fourNodeDiamondPartition := by
    simp only [fourNodeDiamondWeightFamily, Bool.false_eq_true, ↓reduceIte]
    exact (isEquitablePartition_fourNodeDiamond_iff _ _ _ _).mpr ⟨rfl, rfl⟩
  have hep_true :
      ¬ IsEquitablePartition
        (fourNodeDiamondWeightFamily.graphs true) fourNodeDiamondPartition := by
    simp only [fourNodeDiamondWeightFamily, ↓reduceIte]
    rw [isEquitablePartition_fourNodeDiamond_iff]
    rintro ⟨h01, _⟩
    have h00 := congrFun (congrFun h01 0) 0
    simp at h00
  have hsingle : ∀ l : Fin 1, fourNodeDiamondPartition.IsSingletonCell (leaders l) := by
    intro l u hu
    fin_cases u <;> simp_all [leaders, fourNodeDiamondPartition_def]
  have hsub :=
    strongStructuralControllableSubspace_le_range_charMatrix
      fourNodeDiamondWeightFamily leaders false fourNodeDiamondPartition hep_false hsingle
  have hfin :
      Module.finrank ℝ
        (strongStructuralControllableSubspace fourNodeDiamondWeightFamily leaders) ≤ 6 := by
    simpa using
      finrank_strongStructuralControllableSubspace_le
        fourNodeDiamondWeightFamily leaders false fourNodeDiamondPartition hep_false hsingle
  have hnot_ssc :
      ¬ IsStronglyStructurallyControllable fourNodeDiamondWeightFamily leaders :=
    (not_isStronglyStructurallyControllable_of_card_lt
      fourNodeDiamondWeightFamily leaders (by decide) (by decide)
      false fourNodeDiamondPartition hep_false hsingle).2
  exact ⟨hne, hep_false, hep_true, hsingle, hsub, hfin, hnot_ssc⟩

end DiamondExample

end

end Papers.arxiv_2204_11483
