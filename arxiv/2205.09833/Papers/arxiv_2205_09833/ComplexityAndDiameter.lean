module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Taghibakhshi, Nicolas Nytko,
Tareq Zaman, Scott MacLachlan, Luke Olson, Matthew West, "Learning Interface Conditions
in Domain Decomposition Solvers", arXiv:2205.09833 (v1), https://arxiv.org/abs/2205.09833.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2205_09833.GnnArchitecture
public import Papers.arxiv_2205_09833.LloydAggregation

/-!
# Structured Grid Diameter, Linear Evaluation Complexity, and End-to-End Witness

Formalization of Remark 1 (, structured grid graph diameter and GNN depth
condition on the canonical `Combinatorics.Grid.rectGridGraph` from
`PaperLib.Combinatorics.Grid.RectGrid`), Theorem 2 (, linear `O(n)`
computational complexity of MLORAS evaluation and Lloyd subdomain aggregation), and a concrete
non-degenerate intended-domain end-to-end witness for Taghibakhshi et al., *Learning Interface
Conditions in Domain Decomposition Solvers* (`arXiv:2205.09833v1`), under standard Lean axioms.

## Main declarations

All declarations lie in `namespace Papers.arxiv_2205_09833`:

- **Canonical 2D grid diameter (Remark 1)**: `rectGridGraph_square_dist_le_two_mul_pred`,
  `rectGridGraph_square_dist_corners`, `forall_rectGridGraph_square_dist_le_iff`,
  `rectGridGraph_square_dist_le_of_two_mul_le_depth`.
- **Sparse matrix support and MLORAS operation counts (Theorem 2)**: `rowNonzeros`, `matrixNNZ`,
  `mulVec_eq_sum_rowNonzeros`, `matrixNNZ_le_maxDegree_mul_card`, `iteratedMulVecNNZ`,
  `iteratedMulVecNNZ_le_mul_maxDegree_mul_card`, `tagConvLayerOps`, `resNetBlockOps`,
  `nodeConvBlockOps`, `edgePreprocessPerEdgeOps`, `edgeConvPerEdgeOps`, `mlorasGnnEvalOps`,
  `mlorasTotalEvalOps`, `mlorasPerNodeConst`, `tagConvLayerOps_le_const_mul`,
  `mlorasTotalEvalOps_le_const_mul`, `bellmanFordRelaxOps_isBigO`, `lloydAggregationOps_isBigO`,
  `tagConvLayerOps_isBigO`, `mlorasTotalEvalOps_isBigO`.
- **End-to-end intended-domain witness**: `exists_endToEnd_lloyd_mlorasGnn_witness`.

## Source correspondence

- `paper-oras-neurips.tex` (`arXiv:2205.09833v1`):
  - Section 3.2, Remark 1 (, lines 386–388):
    `rectGridGraph_square_dist_le_two_mul_pred`, `rectGridGraph_square_dist_corners`,
    `forall_rectGridGraph_square_dist_le_iff`, `rectGridGraph_square_dist_le_of_two_mul_le_depth`
    (on `Combinatorics.Grid.rectGridGraph N N`).
  - Section 3.2, Theorem 2 (, lines 395–401) and Appendix E (Time
    Complexity, lines 709–712): `rowNonzeros`, `matrixNNZ`, `iteratedMulVecNNZ`,
    `tagConvLayerOps`, `resNetBlockOps`, `nodeConvBlockOps`, `edgePreprocessPerEdgeOps`,
    `edgeConvPerEdgeOps`, `mlorasGnnEvalOps`, `mlorasTotalEvalOps`,
    `mlorasTotalEvalOps_le_const_mul`, `bellmanFordRelaxOps_isBigO`, `lloydAggregationOps_isBigO`,
    `tagConvLayerOps_isBigO`, `mlorasTotalEvalOps_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09833

open Matrix

/-! ### 1. Canonical 2D Structured Grid Graph Diameter (Remark 1) -/

section GridDiameter

/-- Every pair of vertices in the canonical `N × N` structured 2D grid graph
`Combinatorics.Grid.rectGridGraph N N` has graph shortest-path distance at most `2 * (N - 1)`. -/
theorem rectGridGraph_square_dist_le_two_mul_pred {N : ℕ} (p q : Fin N × Fin N) :
    (Combinatorics.Grid.rectGridGraph N N).dist p q ≤ 2 * (N - 1) := by
  rw [Combinatorics.Grid.rectGridGraph_dist, Combinatorics.Grid.rectGridDist_def]
  have hp1 : p.1.1 < N := p.1.2
  have hq1 : q.1.1 < N := q.1.2
  have hp2 : p.2.1 < N := p.2.2
  have hq2 : q.2.1 < N := q.2.2
  omega

/-- Opposite corners `(0, 0)` and `(N - 1, N - 1)` of a nonempty `N × N` structured 2D grid graph
`Combinatorics.Grid.rectGridGraph N N` realize the exact diameter `2 * (N - 1)`. -/
theorem rectGridGraph_square_dist_corners {N : ℕ} (hN : 0 < N) :
    (Combinatorics.Grid.rectGridGraph N N).dist (⟨0, hN⟩, ⟨0, hN⟩)
      (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) = 2 * (N - 1) := by
  rw [Combinatorics.Grid.rectGridGraph_dist, Combinatorics.Grid.rectGridDist_def]
  dsimp only
  omega

/-- Exact diameter characterization for Remark 1: a message-passing
radius `D` covers every pair of vertices in the `N × N` structured 2D grid graph
`Combinatorics.Grid.rectGridGraph N N` iff `2 * (N - 1) ≤ D`. -/
theorem forall_rectGridGraph_square_dist_le_iff {N D : ℕ} (hN : 0 < N) :
    (∀ p q : Fin N × Fin N, (Combinatorics.Grid.rectGridGraph N N).dist p q ≤ D) ↔
      2 * (N - 1) ≤ D := by
  constructor
  · intro h
    have hcorner := h (⟨0, hN⟩, ⟨0, hN⟩)
      (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)
    rwa [rectGridGraph_square_dist_corners hN] at hcorner
  · intro hD p q
    exact le_trans (rectGridGraph_square_dist_le_two_mul_pred p q) hD

/-- Remark 1 depth condition: whenever a GNN receptive-field depth `D`
satisfies `2 * N ≤ D`, every pair of vertices on the `N × N` structured 2D grid
`Combinatorics.Grid.rectGridGraph N N` lies within distance `D` (since the exact diameter
`2 * (N - 1)` is bounded by `2 * N`). -/
theorem rectGridGraph_square_dist_le_of_two_mul_le_depth {N D : ℕ} (hD : 2 * N ≤ D)
    (p q : Fin N × Fin N) : (Combinatorics.Grid.rectGridGraph N N).dist p q ≤ D := by
  have hle : (Combinatorics.Grid.rectGridGraph N N).dist p q ≤ 2 * (N - 1) :=
    rectGridGraph_square_dist_le_two_mul_pred p q
  omega

end GridDiameter

/-! ### 2. Sparse Matrix Support and Linear Complexity Bounds (Theorem 2) -/

section LinearComplexity

/-- The finite set of column indices with nonzero entries in row `i` of a real matrix `M`. -/
noncomputable def rowNonzeros {V : Type*} [Fintype V] (M : Matrix V V ℝ) (i : V) : Finset V :=
  by classical exact Finset.univ.filter (fun j ↦ M i j ≠ 0)

/-- Definitional expansion of `rowNonzeros`. -/
theorem rowNonzeros_def {V : Type*} [Fintype V] (M : Matrix V V ℝ) (i : V) :
    rowNonzeros M i = by classical exact Finset.univ.filter (fun j ↦ M i j ≠ 0) := by rfl

/-- Membership characterization for `rowNonzeros`. -/
@[simp, grind =]
theorem mem_rowNonzeros {V : Type*} [Fintype V] (M : Matrix V V ℝ) (i j : V) :
    j ∈ rowNonzeros M i ↔ M i j ≠ 0 := by
  classical
  simp [rowNonzeros_def]

/-- Total number of nonzero entries `nnz(M)` of a finite square matrix `M`. -/
noncomputable def matrixNNZ {V : Type*} [Fintype V] (M : Matrix V V ℝ) : ℕ :=
  ∑ i : V, (rowNonzeros M i).card

/-- Definitional expansion of `matrixNNZ`. -/
theorem matrixNNZ_def {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    matrixNNZ M = ∑ i : V, (rowNonzeros M i).card := by rfl

/-- Sparse matrix-vector product identity: `(M *ᵥ x) i` depends only on the nonzero support
`rowNonzeros M i` of row `i`. -/
theorem mulVec_eq_sum_rowNonzeros {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (x : V → ℝ) (i : V) :
    (M *ᵥ x) i = ∑ j ∈ rowNonzeros M i, M i j * x j := by
  rw [Matrix.mulVec, dotProduct]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hzero : M i j = 0 := not_not.mp (mt (mem_rowNonzeros M i j).mpr hj)
  simp [hzero]

/-- If every row of `M` has at most `dMax` nonzero entries, then `matrixNNZ M ≤ dMax * |V|`. -/
theorem matrixNNZ_le_maxDegree_mul_card {V : Type*} [Fintype V] (M : Matrix V V ℝ) {dMax : ℕ}
    (hdeg : ∀ i : V, (rowNonzeros M i).card ≤ dMax) :
    matrixNNZ M ≤ dMax * Fintype.card V := by
  rw [matrixNNZ_def]
  calc
    ∑ i : V, (rowNonzeros M i).card ≤ ∑ _i : V, dMax := Finset.sum_le_sum fun i _ ↦ hdeg i
    _ = Fintype.card V * dMax := by simp
    _ = dMax * Fintype.card V := Nat.mul_comm _ _

/-- Sparse multiplication count `j * nnz(M)` for computing `M^j x` via `j` iterated sparse
matrix-vector multiplications. -/
noncomputable def iteratedMulVecNNZ {V : Type*} [Fintype V] (M : Matrix V V ℝ) (j : ℕ) : ℕ :=
  j * matrixNNZ M

/-- Definitional expansion of `iteratedMulVecNNZ`. -/
theorem iteratedMulVecNNZ_def {V : Type*} [Fintype V] (M : Matrix V V ℝ) (j : ℕ) :
    iteratedMulVecNNZ M j = j * matrixNNZ M := by rfl

/-- Bounded-degree bound on `iteratedMulVecNNZ`. -/
theorem iteratedMulVecNNZ_le_mul_maxDegree_mul_card {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (j : ℕ) {dMax : ℕ} (hdeg : ∀ i : V, (rowNonzeros M i).card ≤ dMax) :
    iteratedMulVecNNZ M j ≤ j * dMax * Fintype.card V := by
  calc
    iteratedMulVecNNZ M j = j * matrixNNZ M := rfl
    _ ≤ j * (dMax * Fintype.card V) :=
        Nat.mul_le_mul_left j (matrixNNZ_le_maxDegree_mul_card M hdeg)
    _ = j * dMax * Fintype.card V := (Nat.mul_assoc j dMax (Fintype.card V)).symm

/-- Exact operation count for evaluating a degree-`J` TAGConv layer with `Lin` input channels and
`Lout` output channels on sparse adjacency matrix `M` over vertex set `V`: for each output channel,
each input channel evaluates `G_ℓ x_ℓ = ∑_{j=0}^J g_{ℓ,j} M^j x_ℓ` via `J` sparse SpMVs
(`J * matrixNNZ M`) plus `(J + 1) * |V|` scalar-vector products/accumulations, followed by adding
the bias vector of length `|V|`. -/
noncomputable def tagConvLayerOps {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (Lin Lout J : ℕ) : ℕ :=
  Lout * (Lin * (J * matrixNNZ M + (J + 1) * Fintype.card V) + Fintype.card V)

/-- Definitional expansion of `tagConvLayerOps`. -/
theorem tagConvLayerOps_def {V : Type*} [Fintype V] (M : Matrix V V ℝ) (Lin Lout J : ℕ) :
    tagConvLayerOps M Lin Lout J =
      Lout * (Lin * (J * matrixNNZ M + (J + 1) * Fintype.card V) + Fintype.card V) := by rfl

/-- Per-node operation count for a single width-`d` residual feature-network block `ResNetBlock d`:
LayerNorm, two `d × d` affine maps, two ReLUs, and one residual addition. -/
def resNetBlockOps (d : ℕ) : ℕ :=
  2 * d * d + 5 * d

/-- Definitional expansion of `resNetBlockOps`. -/
theorem resNetBlockOps_def (d : ℕ) : resNetBlockOps d = 2 * d * d + 5 * d := by rfl

/-- Graph-and-matrix-driven operation count for one `NodeConvBlock dIn dOut J numResBlocks`:
one `tagConvLayerOps M dIn dOut J` plus per-node ReLU, InstanceNorm, and `numResBlocks` residual
blocks of width `dOut`. -/
noncomputable def nodeConvBlockOps {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (dIn dOut J numResBlocks : ℕ) : ℕ :=
  tagConvLayerOps M dIn dOut J + Fintype.card V * (2 * dOut + numResBlocks * resNetBlockOps dOut)

/-- Definitional expansion of `nodeConvBlockOps`. -/
theorem nodeConvBlockOps_def {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (dIn dOut J numResBlocks : ℕ) :
    nodeConvBlockOps M dIn dOut J numResBlocks =
      tagConvLayerOps M dIn dOut J +
        Fintype.card V * (2 * dOut + numResBlocks * resNetBlockOps dOut) := by rfl

/-- Exact per-edge operation count for `EdgePreprocessNet` (`2 → 32 → 64 → 32 → 1` with width-32
InstanceNorm). -/
def edgePreprocessPerEdgeOps : ℕ :=
  2 * 32 + 32 * 64 + 64 * 32 + 32 + 32 * 1

/-- Definitional expansion of `edgePreprocessPerEdgeOps`. -/
theorem edgePreprocessPerEdgeOps_def :
    edgePreprocessPerEdgeOps = 2 * 32 + 32 * 64 + 64 * 32 + 32 + 32 * 1 := by rfl

/-- Exact per-edge operation count for `EdgeConvNet` (`257 → 128 → 64 → 64 → 32 → 32 → 1` with
LayerNorm of widths `128` and `64`). -/
def edgeConvPerEdgeOps : ℕ :=
  257 * 128 + 128 * 64 + 64 * 64 + 64 * 32 + 32 * 32 + 32 * 1 + 128 + 64

/-- Definitional expansion of `edgeConvPerEdgeOps`. -/
theorem edgeConvPerEdgeOps_def :
    edgeConvPerEdgeOps =
      257 * 128 + 128 * 64 + 64 * 64 + 64 * 32 + 32 * 32 + 32 * 1 + 128 + 64 := by rfl

/-- End-to-end GNN forward-pass operation count for `MlorasGNN numExtraBlocks numResBlocks J` on
sparse adjacency matrix `M` and edge list `edges`: one initial `1 → 128` node convolution block,
`numExtraBlocks` hidden `128 → 128` node convolution blocks, and per-edge preprocessing, edge
convolution, and boundary masking across all `edges.length` edges. -/
noncomputable def mlorasGnnEvalOps {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (edges : List (V × V)) (numExtraBlocks numResBlocks J : ℕ) : ℕ :=
  nodeConvBlockOps M 1 128 J numResBlocks +
    numExtraBlocks * nodeConvBlockOps M 128 128 J numResBlocks +
    edges.length * (edgePreprocessPerEdgeOps + edgeConvPerEdgeOps + 1)

/-- Definitional expansion of `mlorasGnnEvalOps`. -/
theorem mlorasGnnEvalOps_def {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (edges : List (V × V)) (numExtraBlocks numResBlocks J : ℕ) :
    mlorasGnnEvalOps M edges numExtraBlocks numResBlocks J =
      nodeConvBlockOps M 1 128 J numResBlocks +
        numExtraBlocks * nodeConvBlockOps M 128 128 J numResBlocks +
        edges.length * (edgePreprocessPerEdgeOps + edgeConvPerEdgeOps + 1) := by rfl

/-- Combined total operation count of MLORAS evaluation: `lloydCycles` cycles of Lloyd subdomain
aggregation (each with `bfSweeps` Bellman-Ford sweeps) plus the full `MlorasGNN` forward pass. -/
noncomputable def mlorasTotalEvalOps {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (edges : List (V × V)) (lloydCycles bfSweeps numExtraBlocks numResBlocks J : ℕ) : ℕ :=
  lloydAggregationOps edges lloydCycles bfSweeps +
    mlorasGnnEvalOps M edges numExtraBlocks numResBlocks J

/-- Definitional expansion of `mlorasTotalEvalOps`. -/
theorem mlorasTotalEvalOps_def {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (edges : List (V × V)) (lloydCycles bfSweeps numExtraBlocks numResBlocks J : ℕ) :
    mlorasTotalEvalOps M edges lloydCycles bfSweeps numExtraBlocks numResBlocks J =
      lloydAggregationOps edges lloydCycles bfSweeps +
        mlorasGnnEvalOps M edges numExtraBlocks numResBlocks J := by rfl

/-- Explicit per-node constant multiplying `Fintype.card V` in the Theorem 2 linear bound on
`mlorasTotalEvalOps`. Depends solely on the uniform degree bound `dMax`, subdomain radius bound
`maxRadius`, and fixed algorithmic/GNN hyperparameters `(lloydCycles, numExtraBlocks, numResBlocks,
J)` — never on the graph size `|V|`. -/
def mlorasPerNodeConst (dMax maxRadius lloydCycles numExtraBlocks numResBlocks J : ℕ) : ℕ :=
  lloydCycles * (2 * (maxRadius + 1) * dMax + dMax + 1) +
    (128 * (1 * (J * dMax + (J + 1)) + 1) + (2 * 128 + numResBlocks * resNetBlockOps 128)) +
    numExtraBlocks *
      (128 * (128 * (J * dMax + (J + 1)) + 1) + (2 * 128 + numResBlocks * resNetBlockOps 128)) +
    dMax * (edgePreprocessPerEdgeOps + edgeConvPerEdgeOps + 1)

/-- Definitional expansion of `mlorasPerNodeConst`. -/
theorem mlorasPerNodeConst_def (dMax maxRadius lloydCycles numExtraBlocks numResBlocks J : ℕ) :
    mlorasPerNodeConst dMax maxRadius lloydCycles numExtraBlocks numResBlocks J =
      lloydCycles * (2 * (maxRadius + 1) * dMax + dMax + 1) +
        (128 * (1 * (J * dMax + (J + 1)) + 1) + (2 * 128 + numResBlocks * resNetBlockOps 128)) +
        numExtraBlocks *
          (128 * (128 * (J * dMax + (J + 1)) + 1) +
            (2 * 128 + numResBlocks * resNetBlockOps 128)) +
        dMax * (edgePreprocessPerEdgeOps + edgeConvPerEdgeOps + 1) := by rfl

/-- Linear vertex-count bound for a single TAGConv layer under bounded row degree `dMax`. -/
theorem tagConvLayerOps_le_const_mul {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (Lin Lout J : ℕ) {dMax : ℕ} (hdeg : ∀ i : V, (rowNonzeros M i).card ≤ dMax) :
    tagConvLayerOps M Lin Lout J ≤
      Lout * (Lin * (J * dMax + (J + 1)) + 1) * Fintype.card V := by
  have hnnz : matrixNNZ M ≤ dMax * Fintype.card V := matrixNNZ_le_maxDegree_mul_card M hdeg
  calc
    tagConvLayerOps M Lin Lout J
      = Lout * (Lin * (J * matrixNNZ M + (J + 1) * Fintype.card V) + Fintype.card V) := rfl
    _ ≤ Lout * (Lin * (J * (dMax * Fintype.card V) + (J + 1) * Fintype.card V) +
        Fintype.card V) := by
          apply Nat.mul_le_mul_left
          apply Nat.add_le_add_right
          apply Nat.mul_le_mul_left
          apply Nat.add_le_add_right
          exact Nat.mul_le_mul_left J hnnz
    _ = Lout * (Lin * (J * dMax + (J + 1)) + 1) * Fintype.card V := by ring

private theorem nodeConvBlockOps_le_const_mul {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (dIn dOut J numResBlocks : ℕ) {dMax : ℕ}
    (hdeg : ∀ i : V, (rowNonzeros M i).card ≤ dMax) :
    nodeConvBlockOps M dIn dOut J numResBlocks ≤
      (dOut * (dIn * (J * dMax + (J + 1)) + 1) +
        (2 * dOut + numResBlocks * resNetBlockOps dOut)) * Fintype.card V := by
  have htag := tagConvLayerOps_le_const_mul M dIn dOut J hdeg
  calc
    nodeConvBlockOps M dIn dOut J numResBlocks
      = tagConvLayerOps M dIn dOut J +
          Fintype.card V * (2 * dOut + numResBlocks * resNetBlockOps dOut) := rfl
    _ ≤ dOut * (dIn * (J * dMax + (J + 1)) + 1) * Fintype.card V +
          Fintype.card V * (2 * dOut + numResBlocks * resNetBlockOps dOut) :=
          Nat.add_le_add_right htag _
    _ = (dOut * (dIn * (J * dMax + (J + 1)) + 1) +
          (2 * dOut + numResBlocks * resNetBlockOps dOut)) * Fintype.card V := by ring

/-- Pointwise linear complexity bound for Theorem 2: on any finite graph
with vertex set `V`, sparse matrix `M` of maximum row degree `≤ dMax`, edge list of length
`≤ dMax * |V|`, and Bellman-Ford sweep count `≤ maxRadius + 1`, the combined Lloyd aggregation plus
`MlorasGNN` forward-pass cost is at most
`mlorasPerNodeConst dMax maxRadius lloydCycles numExtraBlocks numResBlocks J * Fintype.card V`. -/
theorem mlorasTotalEvalOps_le_const_mul {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (edges : List (V × V)) {lloydCycles bfSweeps numExtraBlocks numResBlocks J dMax maxRadius : ℕ}
    (hdeg : ∀ i : V, (rowNonzeros M i).card ≤ dMax)
    (hedge : edges.length ≤ dMax * Fintype.card V)
    (hsweeps : bfSweeps ≤ maxRadius + 1) :
    mlorasTotalEvalOps M edges lloydCycles bfSweeps numExtraBlocks numResBlocks J ≤
      mlorasPerNodeConst dMax maxRadius lloydCycles numExtraBlocks numResBlocks J *
        Fintype.card V := by
  have hlloyd :=
    lloydAggregationOps_le_of_edge_bound (lloydCycles := lloydCycles) (R := maxRadius)
      edges hedge hsweeps
  have hfirst := nodeConvBlockOps_le_const_mul M 1 128 J numResBlocks hdeg
  have hhidden := nodeConvBlockOps_le_const_mul M 128 128 J numResBlocks hdeg
  have hedges :
      edges.length * (edgePreprocessPerEdgeOps + edgeConvPerEdgeOps + 1) ≤
        dMax * (edgePreprocessPerEdgeOps + edgeConvPerEdgeOps + 1) * Fintype.card V := by
    calc
      edges.length * (edgePreprocessPerEdgeOps + edgeConvPerEdgeOps + 1)
        ≤ (dMax * Fintype.card V) * (edgePreprocessPerEdgeOps + edgeConvPerEdgeOps + 1) :=
          Nat.mul_le_mul_right _ hedge
      _ = dMax * (edgePreprocessPerEdgeOps + edgeConvPerEdgeOps + 1) * Fintype.card V := by ring
  calc
    mlorasTotalEvalOps M edges lloydCycles bfSweeps numExtraBlocks numResBlocks J
      = lloydAggregationOps edges lloydCycles bfSweeps +
          (nodeConvBlockOps M 1 128 J numResBlocks +
            numExtraBlocks * nodeConvBlockOps M 128 128 J numResBlocks +
            edges.length * (edgePreprocessPerEdgeOps + edgeConvPerEdgeOps + 1)) := rfl
    _ ≤ lloydCycles * (2 * (maxRadius + 1) * dMax + dMax + 1) * Fintype.card V +
          ((128 * (1 * (J * dMax + (J + 1)) + 1) +
            (2 * 128 + numResBlocks * resNetBlockOps 128)) * Fintype.card V +
          numExtraBlocks *
            ((128 * (128 * (J * dMax + (J + 1)) + 1) +
              (2 * 128 + numResBlocks * resNetBlockOps 128)) * Fintype.card V) +
          dMax * (edgePreprocessPerEdgeOps + edgeConvPerEdgeOps + 1) * Fintype.card V) := by
            apply Nat.add_le_add hlloyd
            apply Nat.add_le_add _ hedges
            exact Nat.add_le_add hfirst (Nat.mul_le_mul_left numExtraBlocks hhidden)
    _ = mlorasPerNodeConst dMax maxRadius lloydCycles numExtraBlocks numResBlocks J *
          Fintype.card V := by
            rw [mlorasPerNodeConst_def]
            ring

private theorem nat_isBigO_of_le_const_mul {f g : ℕ → ℕ} {C : ℕ} (h : ∀ k, f k ≤ C * g k) :
    (fun k ↦ (f k : ℝ)) =O[Filter.atTop] (fun k ↦ (g k : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast h k

/-- Asymptotic `O(n)` complexity of modified Bellman-Ford (Appendix E) across any family of
bounded-degree graphs with uniformly bounded subdomain radius. -/
theorem bellmanFordRelaxOps_isBigO {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (edges : ∀ k, List (V k × V k)) (bfSweeps : ℕ → ℕ) {dMax maxRadius : ℕ}
    (hedge : ∀ k, (edges k).length ≤ dMax * Fintype.card (V k))
    (hsweeps : ∀ k, bfSweeps k ≤ maxRadius + 1) :
    (fun k ↦ (bellmanFordRelaxOps (edges k) (bfSweeps k) : ℝ)) =O[Filter.atTop]
      (fun k ↦ (Fintype.card (V k) : ℝ)) :=
  nat_isBigO_of_le_const_mul fun k ↦
    bellmanFordRelaxOps_le_of_edge_bound (edges k) (hedge k) (hsweeps k)

/-- Asymptotic `O(n)` complexity of Lloyd subdomain aggregation (Appendix E) across any family of
bounded-degree graphs with uniformly bounded subdomain radius and fixed cycle count
`lloydCycles`. -/
theorem lloydAggregationOps_isBigO {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (edges : ∀ k, List (V k × V k)) (lloydCycles : ℕ) (bfSweeps : ℕ → ℕ) {dMax maxRadius : ℕ}
    (hedge : ∀ k, (edges k).length ≤ dMax * Fintype.card (V k))
    (hsweeps : ∀ k, bfSweeps k ≤ maxRadius + 1) :
    (fun k ↦ (lloydAggregationOps (edges k) lloydCycles (bfSweeps k) : ℝ)) =O[Filter.atTop]
      (fun k ↦ (Fintype.card (V k) : ℝ)) :=
  nat_isBigO_of_le_const_mul fun k ↦
    lloydAggregationOps_le_of_edge_bound (edges k) (hedge k) (hsweeps k)

/-- Asymptotic `O(n)` complexity of a degree-`J` TAGConv layer across any family of bounded-degree
sparse matrices. -/
theorem tagConvLayerOps_isBigO {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (M : ∀ k, Matrix (V k) (V k) ℝ) (Lin Lout J : ℕ) {dMax : ℕ}
    (hdeg : ∀ k (i : V k), (rowNonzeros (M k) i).card ≤ dMax) :
    (fun k ↦ (tagConvLayerOps (M k) Lin Lout J : ℝ)) =O[Filter.atTop]
      (fun k ↦ (Fintype.card (V k) : ℝ)) :=
  nat_isBigO_of_le_const_mul fun k ↦ tagConvLayerOps_le_const_mul (M k) Lin Lout J (hdeg k)

/-- **Theorem 2 — Linear Computational Complexity of MLORAS Evaluation.**
For any family of finite graphs `(V k, M k, edges k)` with uniformly bounded vertex degree
(`∀ i, (rowNonzeros (M k) i).card ≤ dMax` and `(edges k).length ≤ dMax * |V k|`) and uniformly
bounded subdomain radius (`bfSweeps k ≤ maxRadius + 1`, certified for modified Bellman-Ford by
`bellmanFordFinished_of_bounded_radius`), the combined evaluation cost of Lloyd aggregation and the
full MLORAS GNN forward pass grows linearly in the number of vertices:
`mlorasTotalEvalOps = O(|V k|)` as `k → ∞`. -/
theorem mlorasTotalEvalOps_isBigO {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (M : ∀ k, Matrix (V k) (V k) ℝ) (edges : ∀ k, List (V k × V k))
    (lloydCycles : ℕ) (bfSweeps : ℕ → ℕ) (numExtraBlocks numResBlocks J : ℕ)
    {dMax maxRadius : ℕ}
    (hdeg : ∀ k (i : V k), (rowNonzeros (M k) i).card ≤ dMax)
    (hedge : ∀ k, (edges k).length ≤ dMax * Fintype.card (V k))
    (hsweeps : ∀ k, bfSweeps k ≤ maxRadius + 1) :
    (fun k ↦
      (mlorasTotalEvalOps (M k) (edges k) lloydCycles (bfSweeps k)
        numExtraBlocks numResBlocks J : ℝ)) =O[Filter.atTop]
      (fun k ↦ (Fintype.card (V k) : ℝ)) :=
  nat_isBigO_of_le_const_mul fun k ↦
    mlorasTotalEvalOps_le_const_mul (M k) (edges k) (hdeg k) (hedge k) (hsweeps k)

end LinearComplexity

/-! ### 3. Concrete Non-Degenerate End-to-End Intended-Domain Witness -/

section EndToEndWitness

private def witnessNormWeights (d : ℕ) : AffineNormWeights d where
  gamma := fun _ ↦ 1
  beta := fun _ ↦ 0
  eps := 1

private def witnessResNetBlock (d : ℕ) : ResNetBlock d where
  norm := witnessNormWeights d
  W₁ := Matrix.of fun _ _ ↦ 1
  b₁ := fun _ ↦ 0
  W₂ := Matrix.of fun _ _ ↦ 1
  b₂ := fun _ ↦ 0

private def witnessNodeConvBlock (dIn dOut J B : ℕ) : NodeConvBlock dIn dOut J B where
  filterCoeff := fun _ _ _ ↦ 1
  bias := fun _ ↦ 0
  instNorm := witnessNormWeights dOut
  featureBlocks := fun _ ↦ witnessResNetBlock dOut

private def witnessEdgePreprocess : EdgePreprocessNet where
  W₁ := Matrix.of fun _ _ ↦ 1
  b₁ := fun _ ↦ 0
  W₂ := Matrix.of fun _ _ ↦ 1
  b₂ := fun _ ↦ 0
  W₃ := Matrix.of fun _ _ ↦ 1
  b₃ := fun _ ↦ 0
  instNorm := witnessNormWeights 32
  W₄ := Matrix.of fun _ _ ↦ 1
  b₄ := fun _ ↦ 0

private def witnessEdgeConv : EdgeConvNet where
  W₁ := Matrix.of fun _ _ ↦ 1
  b₁ := fun _ ↦ 0
  norm128 := witnessNormWeights 128
  W₂ := Matrix.of fun _ _ ↦ 1
  b₂ := fun _ ↦ 0
  W₃ := Matrix.of fun _ _ ↦ 1
  b₃ := fun _ ↦ 0
  norm64 := witnessNormWeights 64
  W₄ := Matrix.of fun _ _ ↦ 1
  b₄ := fun _ ↦ 0
  W₅ := Matrix.of fun _ _ ↦ 1
  b₅ := fun _ ↦ 0
  W₆ := Matrix.of fun _ _ ↦ 1
  b₆ := fun _ ↦ 1

private def witnessMlorasGNN : MlorasGNN 3 8 2 where
  edgePreprocess := witnessEdgePreprocess
  firstConv := witnessNodeConvBlock 1 128 2 8
  hiddenConvs := fun _ ↦ witnessNodeConvBlock 128 128 2 8
  edgeConv := witnessEdgeConv

private def witnessPathEdges : List (Fin 4 × Fin 4) :=
  [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2)]

private def witnessPathMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 3
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
    else 0

private theorem evalEdgeConv_witness_pos (z : Fin 257 → ℝ) :
    0 < evalEdgeConv witnessEdgeConv z 0 := by
  rw [evalEdgeConv_def]
  dsimp only
  rw [gnnAffine_apply, Matrix.mulVec, dotProduct]
  apply add_pos_of_nonneg_of_pos
  · refine Finset.sum_nonneg fun j _ ↦ ?_
    simp only [witnessEdgeConv, Matrix.of_apply, one_mul]
    exact gnnReluVec_nonneg _ j
  · simp [witnessEdgeConv]

private theorem witnessPathMatrix_row_card_le (i : Fin 4) :
    (rowNonzeros witnessPathMatrix i).card ≤ 3 := by
  have hsub :
      rowNonzeros witnessPathMatrix i ⊆
        Finset.univ.filter (fun j : Fin 4 ↦ i = j ∨ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
    intro j hj
    rw [mem_rowNonzeros] at hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, ?_⟩
    by_contra hnot
    push Not at hnot
    apply hj
    simp [witnessPathMatrix, hnot.1, hnot.2.1, hnot.2.2]
  refine le_trans (Finset.card_le_card hsub) ?_
  fin_cases i <;> decide

private theorem witness_st₁_eval :
    let st₁ := bellmanFordSweep witnessPathEdges (fun _ _ ↦ 1) (bellmanFordInit ({0, 3} : Finset _))
    st₁.dist 0 = 0 ∧ st₁.dist 1 = 1 ∧ st₁.dist 2 = 1 ∧ st₁.dist 3 = 0 ∧
      st₁.center 0 = some 0 ∧ st₁.center 1 = some 0 ∧
      st₁.center 2 = some 3 ∧ st₁.center 3 = some 3 := by
  dsimp only
  simp only [witnessPathEdges, bellmanFordSweep_def, List.foldl_cons, List.foldl_nil,
    bellmanFordRelaxEdge_def, bellmanFordInit_def]
  decide

private def witnessEdgeSet : Finset (Fin 4 × Fin 4) :=
  {(0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2)}

/-- **Concrete non-degenerate end-to-end intended-domain witness.**
On the 4-node path graph `0 - 1 - 2 - 3` with tridiagonal stiffness matrix `A = 3I - adj`,
sparse graph edge set `edgeSet` (the 6 directed path edges plus subdomain-interface self-loops),
initial centers `Vc = {0, 3}`, global boundary `{0, 3}`, and subdomain `U = {0, 1}`, instantiates
the full paper-default `MlorasGNN 3 8 2` (`1 + 3 = 4` TAGConv layers of degree `J = 2` with `8`
ResNet blocks per layer) using strictly nonzero weight matrices and non-degenerate normalization
parameters (`γ = 1, β = 0, ε = 1`), and simultaneously certifies:
1. Modified Bellman-Ford terminates after 1 sweep;
2. Lloyd clusters form a non-overlapping partition with nonempty border nodes and nonempty
   centroids;
3. The masked end-to-end GNN interface matrix (with sparse edge-set InstanceNorm and preprocessed
   edge weights coupled into TAGConv) satisfies `IsInterfaceBoundaryMatrix`;
4. The masked end-to-end GNN interface matrix is strictly nonzero (`≠ 0`); and
5. Both `edgeSet.card ≤ 3 * |Fin 4|` and the Theorem 2 linear complexity bound
   `mlorasTotalEvalOps_le_const_mul` hold with `dMax = 3` and `maxRadius = 1`. -/
theorem exists_endToEnd_lloyd_mlorasGnn_witness :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ)
      (edges : List (Fin 4 × Fin 4))
      (edgeSet : Finset (Fin 4 × Fin 4))
      (Vc globalBdy bdyNodes U : Finset (Fin 4))
      (edgeFeat : edgeSet → Fin 2 → ℝ)
      (gnn : MlorasGNN 3 8 2),
      let st₁ := bellmanFordSweep edges (fun _ _ ↦ 1) (bellmanFordInit Vc)
      let B := lloydBorderNodes edges st₁.center
      let st₂ := bellmanFordSweep edges (fun _ _ ↦ 1) (bellmanFordInit B)
      let centroids := lloydClusterCentroids st₂.dist st₁.center
      let L_gnn := evalMlorasInterfaceMatrix gnn A edgeSet globalBdy bdyNodes edgeFeat U
      gnn.firstConv.instNorm.gamma = (fun _ ↦ 1) ∧
      gnn.firstConv.instNorm.eps = 1 ∧
      gnn.edgeConv.W₆ ≠ 0 ∧
      bellmanFordFinished edges (fun _ _ ↦ 1) st₁ ∧
      IsNonOverlappingPartition (lloydCluster st₁.center) ∧
      B.Nonempty ∧
      centroids.Nonempty ∧
      IsInterfaceBoundaryMatrix A globalBdy U L_gnn ∧
      L_gnn ≠ 0 ∧
      edgeSet.card ≤ 3 * Fintype.card (Fin 4) ∧
      mlorasTotalEvalOps A edges 1 2 3 8 2 ≤ mlorasPerNodeConst 3 1 1 3 8 2 * Fintype.card (Fin 4)
    := by
  refine ⟨witnessPathMatrix, witnessPathEdges, witnessEdgeSet, {0, 3}, {0, 3}, {1, 2}, {0, 1},
    (fun _ _ ↦ 1), witnessMlorasGNN, ?_⟩
  dsimp only
  obtain ⟨hd0, hd1, hd2, hd3, hc0, hc1, hc2, hc3⟩ := witness_st₁_eval
  refine ⟨rfl, rfl, ?_, ?_, isNonOverlappingPartition_lloydCluster _, ?_, ?_,
    isInterfaceBoundaryMatrix_evalMlorasInterfaceMatrix _ _ _ _ _ _ _, ?_, ?_, ?_⟩
  · intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    simp [witnessMlorasGNN, witnessEdgeConv] at h00
  · rw [bellmanFordFinished_def]
    intro e he
    have hmem : e ∈ witnessPathEdges := he
    simp only [witnessPathEdges, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [hd0, hd1]; decide
    · simp only [hd0, hd1]; decide
    · simp only [hd1, hd2]; decide
    · simp only [hd1, hd2]; decide
    · simp only [hd2, hd3]; decide
    · simp only [hd2, hd3]; decide
  · refine ⟨1, ?_⟩
    have h12 : ((1 : Fin 4), (2 : Fin 4)) ∈ witnessPathEdges := by decide
    have hne :
        (bellmanFordSweep witnessPathEdges (fun _ _ ↦ 1)
          (bellmanFordInit ({0, 3} : Finset (Fin 4)))).center 1 ≠
        (bellmanFordSweep witnessPathEdges (fun _ _ ↦ 1)
          (bellmanFordInit ({0, 3} : Finset (Fin 4)))).center 2 := by
      rw [hc1, hc2]
      decide
    exact mem_lloydBorderNodes_fst witnessPathEdges _ h12 hne
  · have hcl :
        (Finset.univ.filter (fun j : Fin 4 ↦
          (bellmanFordSweep witnessPathEdges (fun _ _ ↦ 1)
            (bellmanFordInit ({0, 3} : Finset (Fin 4)))).center j = some 0)).Nonempty := by
      refine ⟨0, ?_⟩
      simp [hc0]
    obtain ⟨i, hi, _⟩ := exists_mem_lloydClusterCentroids_of_cluster_nonempty _ _ 0 hcl
    exact ⟨i, hi⟩
  · intro hLzero
    let u₁ : ({0, 1} : Finset (Fin 4)) := ⟨1, by decide⟩
    have hu₁_bdy : u₁ ∈ subdomainBoundaryNodes witnessPathMatrix ({0, 3} : Finset (Fin 4))
        ({0, 1} : Finset (Fin 4)) := by
      rw [mem_subdomainBoundaryNodes]
      refine ⟨by decide, 2, by decide, Or.inl ?_⟩
      simp [witnessPathMatrix, u₁]
    have hentry := congrFun (congrFun hLzero u₁) u₁
    rw [evalMlorasInterfaceMatrix_def, gnnMaskInterfaceMatrix_apply, Matrix.zero_apply] at hentry
    have hcond :
        u₁ ∈ subdomainBoundaryNodes witnessPathMatrix {0, 3} {0, 1} ∧
        u₁ ∈ subdomainBoundaryNodes witnessPathMatrix {0, 3} {0, 1} ∧
        (u₁ = u₁ ∨ witnessPathMatrix (u₁ : Fin 4) (u₁ : Fin 4) ≠ 0 ∨
          witnessPathMatrix (u₁ : Fin 4) (u₁ : Fin 4) ≠ 0) :=
      ⟨hu₁_bdy, hu₁_bdy, Or.inl rfl⟩
    simp only [hcond] at hentry
    rw [evalMlorasRawEdgeWeights_def] at hentry
    have hmem_edge : ((u₁ : Fin 4), (u₁ : Fin 4)) ∈ witnessEdgeSet := by
      simp [u₁, witnessEdgeSet]
    simp only [hmem_edge] at hentry
    exact (ne_of_gt (evalEdgeConv_witness_pos _)) hentry
  · decide
  · exact mlorasTotalEvalOps_le_const_mul witnessPathMatrix witnessPathEdges
      witnessPathMatrix_row_card_le (by decide) (by decide)

end EndToEndWitness

end Papers.arxiv_2205_09833
