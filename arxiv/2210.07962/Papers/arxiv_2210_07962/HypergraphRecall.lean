module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Duttweiler, Sally W. Thurston, Anthony
   Almudevar, "Spectral Bayesian Network Theory", arXiv:2210.07962 (v1),
   https://arxiv.org/abs/2210.07962. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IncidenceWeightedHypergraph.Laplacian

/-!
# Weighted Hypergraph Background and Spectral Bound Recall (`arXiv:2210.07962v1`)

This module provides a 1-to-1 paper-namespace recall of the weighted hypergraph definitions,
associated hypergraph matrices, and Appendix A.1 spectral lemmas from *Spectral Bayesian Network
Theory* (`arXiv:2210.07962v1`, `main.tex`, Sections 2.1–2.2 and
Appendix A.1), backed by the general incidence-weighted hypergraph theory in
`PaperLib.Combinatorics.IncidenceWeightedHypergraph.Laplacian` under standard Lean axioms.

## Main declarations

- **Sections 2.1–2.2 hypergraph definitions**: `Hypergraph`, `WeightedHypergraph`,
  `hypergraphAdjGraph`, `hypergraphDeg`, `hypergraphEdgeSize`, `hypergraphMaxDeg`,
  `hypergraphMaxEdgeSize`, `hypergraphMag`, `hypergraphEff`, `hypergraphAdjWeight`,
  `hypergraphMagMatrix`, `hypergraphInvSqrtMagMatrix`, `hypergraphIncMatrix`,
  `hypergraphAdjMatrix`, `hypergraphNormAdjMatrix`, `hypergraphKirchhoffLaplacian`,
  `hypergraphNormLaplacian`.
- **Section 2.2 matrix identities**: `hypergraphKirchhoffLaplacian_eq_incMatrix_mul_transpose`,
  `hypergraphNormLaplacian_eq_one_sub_normAdjMatrix`.
- **Appendix A.1 spectral lemmas**: `lemma_A_1_1_max`, `lemma_A_1_1_min`, `lemma_A_1_2`,
  `lemma_A_1_3`.

## Source correspondence

`main.tex`:
- Section 2.1, Definition 1 (lines 73–84): `Hypergraph`, `hypergraphAdjGraph`.
- Section 2.1, Definition 2 (lines 86–93): `hypergraphDeg`, `hypergraphEdgeSize`,
  `hypergraphMaxDeg`, `hypergraphMaxEdgeSize`.
- Section 2.1, Definition 3 (lines 105–111): `WeightedHypergraph`.
- Section 2.1, Definition 4 (lines 112–119): `hypergraphMag`, `hypergraphEff`.
- Section 2.1, Definition 5 (, lines 130–138): `hypergraphAdjWeight`.
- Section 2.2, Definition 6 (lines 143–183): `hypergraphMagMatrix`,
  `hypergraphInvSqrtMagMatrix`, `hypergraphIncMatrix`, `hypergraphAdjMatrix`,
  `hypergraphNormAdjMatrix`, `hypergraphKirchhoffLaplacian`, `hypergraphNormLaplacian`,
  `hypergraphKirchhoffLaplacian_eq_incMatrix_mul_transpose`,
  `hypergraphNormLaplacian_eq_one_sub_normAdjMatrix`.
- Appendix A.1, Lemma A.1.1 (, lines 514–531): `lemma_A_1_1_max`,
  `lemma_A_1_1_min`.
- Appendix A.1, Lemma A.1.2 (, lines 535–541): `lemma_A_1_2`.
- Appendix A.1, Lemma A.1.3 (, lines 567–573): `lemma_A_1_3`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_07962

open scoped Matrix

/-! ### Sections 2.1–2.2: Hypergraphs, Weighted Hypergraphs, and Hypergraph Matrices -/

/-- Incidence-simple hypergraph $G = (V, E, \mathcal{I})$. -/
abbrev Hypergraph := _root_.IncidenceHypergraph

/-- Incidence-weighted hypergraph $G = (V, E, \mathcal{I}, \omega)$. -/
abbrev WeightedHypergraph := _root_.IncidenceWeightedHypergraph

/-- Vertex adjacency simple graph on $V$ where distinct vertices are adjacent iff they are
jointly incident with at least one hyperedge. -/
abbrev hypergraphAdjGraph := @_root_.IncidenceHypergraph.adjGraph

/-- Combinatorial vertex degree $\mathrm{deg}(v)$. -/
abbrev hypergraphDeg := @_root_.IncidenceHypergraph.deg

/-- Combinatorial hyperedge size $\mathrm{size}(e)$. -/
abbrev hypergraphEdgeSize := @_root_.IncidenceHypergraph.edgeSize

/-- Maximum vertex degree $\Delta = \max_{v \in V} \mathrm{deg}(v)$. -/
abbrev hypergraphMaxDeg := @_root_.IncidenceHypergraph.maxDeg

/-- Maximum hyperedge size $\nabla = \max_{e \in E} \mathrm{size}(e)$. -/
abbrev hypergraphMaxEdgeSize := @_root_.IncidenceHypergraph.maxEdgeSize

/-- Vertex magnitude $\mathrm{mag}(v) = \sum_{e \in E} \omega(v, e)^2$. -/
abbrev hypergraphMag := @_root_.IncidenceWeightedHypergraph.mag

/-- Hyperedge effect $\mathrm{eff}(e) = \sum_{v \in V} \omega(v, e)^2$. -/
abbrev hypergraphEff := @_root_.IncidenceWeightedHypergraph.eff

/-- Pairwise adjacency weight function $\zeta_e(u, v) = -\omega(u, e)\omega(v, e)$ for $u \neq v$
and $0$ on the diagonal. -/
abbrev hypergraphAdjWeight := @_root_.IncidenceWeightedHypergraph.adjWeight

/-- Diagonal vertex-magnitude matrix $M(G) = \mathrm{diag}(m_1, \dots, m_{p_V})$. -/
abbrev hypergraphMagMatrix := @_root_.IncidenceWeightedHypergraph.magMatrix

/-- Moore–Penrose inverse square-root vertex-magnitude matrix $M^{-1/2}(G)$ (with diagonal entry
$0$ when $\mathrm{mag}(v) = 0$). -/
abbrev hypergraphInvSqrtMagMatrix := @_root_.IncidenceWeightedHypergraph.invSqrtMagMatrix

/-- Vertex-edge incidence matrix $H(G)$ with entries $H(G)_{v, e} = \omega(v, e)$. -/
abbrev hypergraphIncMatrix := @_root_.IncidenceWeightedHypergraph.incMatrix

/-- Weighted hypergraph adjacency matrix $A(G)$ with entries
$A(G)_{u, v} = \sum_{e \in E} \zeta_e(u, v)$. -/
abbrev hypergraphAdjMatrix := @_root_.IncidenceWeightedHypergraph.adjMatrix

/-- Normalized hypergraph adjacency matrix $C(G) = M^{-1/2}(G) A(G) M^{-1/2}(G)$. -/
abbrev hypergraphNormAdjMatrix := @_root_.IncidenceWeightedHypergraph.normAdjMatrix

/-- Kirchhoff Laplacian matrix $K(G) = M(G) - A(G)$. -/
abbrev hypergraphKirchhoffLaplacian := @_root_.IncidenceWeightedHypergraph.kirchhoffLaplacian

/-- Normalized hypergraph Laplacian matrix $L(G) = M^{-1/2}(G) K(G) M^{-1/2}(G)$. -/
abbrev hypergraphNormLaplacian := @_root_.IncidenceWeightedHypergraph.normLaplacian

/-- Gram factorization $K(G) = H(G) H(G)^\top$ of the Kirchhoff Laplacian. -/
theorem hypergraphKirchhoffLaplacian_eq_incMatrix_mul_transpose
    {V E : Type*} [DecidableEq V] [Fintype E] (G : WeightedHypergraph V E) :
    G.kirchhoffLaplacian = G.incMatrix * G.incMatrixᵀ :=
  G.kirchhoffLaplacian_eq_incMatrix_mul_transpose

/-- Normalized Laplacian identity $L(G) = I - C(G)$ when all vertex magnitudes are strictly
positive. -/
theorem hypergraphNormLaplacian_eq_one_sub_normAdjMatrix
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {G : WeightedHypergraph V E} (hpos : ∀ v, 0 < G.mag v) :
    G.normLaplacian = 1 - G.normAdjMatrix :=
  G.normLaplacian_eq_one_sub_normAdjMatrix hpos

/-! ### Appendix A.1: Rayleigh–Ritz Characterizations and Maximum-Edge-Size Spectral Bound -/

/-- **Rayleigh–Ritz maximum characterization**: the largest eigenvalue of a real Hermitian matrix
`B` on a nonempty finite index type is the greatest value of its Rayleigh quotient on nonzero
vectors. -/
theorem lemma_A_1_1_max {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    IsGreatest (B.rayleighQuotient '' {x : ι → ℝ | x ≠ 0})
      (hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :=
  hB.isGreatest_rayleighQuotient

/-- **Rayleigh–Ritz minimum characterization**: the smallest eigenvalue of a real Hermitian matrix
`B` on a nonempty finite index type is the least value of its Rayleigh quotient on nonzero
vectors. -/
theorem lemma_A_1_1_min {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    IsLeast (B.rayleighQuotient '' {x : ι → ℝ | x ≠ 0})
      (hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :=
  hB.isLeast_rayleighQuotient

/-- **Normalized Laplacian Rayleigh quotient formula**: for a weighted hypergraph `G` with
strictly positive vertex magnitudes and any nonzero vector `x`, the Rayleigh quotient of
`L(G)` equals $\bigl(\sum_e (\sum_v \frac{\omega(v, e)}{\sqrt{\mathrm{mag}(v)}} x_v)^2\bigr)
/ \sum_v x_v^2$. -/
theorem lemma_A_1_2 {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {G : WeightedHypergraph V E} (hpos : ∀ v, 0 < G.mag v) {x : V → ℝ} (hx : x ≠ 0) :
    G.normLaplacian.rayleighQuotient x =
      (∑ e, (∑ v, G.weight v e / Real.sqrt (G.mag v) * x v) ^ 2) / ∑ v, x v ^ 2 :=
  G.rayleighQuotient_normLaplacian_of_pos hpos hx

/-- **Maximum hyperedge-size spectral upper bound**: for any weighted hypergraph `G` on a nonempty
finite vertex set, the largest eigenvalue of its normalized Laplacian `L(G)` is at most
`G.maxEdgeSize` ($\nabla$). -/
theorem lemma_A_1_3 {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    (G : WeightedHypergraph V E) :
    G.isHermitian_normLaplacian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ G.maxEdgeSize :=
  G.eigenvalues₀_zero_normLaplacian_le_maxEdgeSize

end Papers.arxiv_2210_07962

end

end
