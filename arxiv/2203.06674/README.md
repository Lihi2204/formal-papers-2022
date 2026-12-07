# Quasi-Semilattices on Networks (`arXiv:2203.06674v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Yanhui Wang and Dazhi Meng, *"Quasi-semilattices on networks"* (`arXiv:2203.06674v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies observed while formalizing Yanhui Wang and Dazhi Meng, *"Quasi-semilattices on networks"* (`arXiv:2203.06674v1`, `main.tex`). Each entry cites the exact location in `arXiv:2203.06674v1`, describes the discrepancy, references the compiling Lean counterexample on canonical carriers satisfying the paper's standing assumptions, and points to the sharp amended theorem.

---

### 1. Strict non-associativity in Sections 2 and 3 requires at least one non-empty $2$-chain

- **Source location (`arXiv:2203.06674v1`)**:
  - `main.tex`, Section 2, definition of *quasi-semilattice* (line 278) and Theorem 2.6 (`lines 291–298`).
  - `main.tex`, Section 3.2, Lemma 3.7 (`lines 387–399`).
- **Description**:
  Line 278 explicitly defines a *quasi-semilattice* as an idempotent commutative algebraic system that does not satisfy the associative law. Theorem 2.6 (line 291) states that for *any* general network $\Gamma$, $\mathcal{L}(\Gamma)$ forms a quasi-semilattice under reducing $\mathring{\cup}$, and Lemma 3.7 (line 387) likewise states that $\mathcal{L}(\Gamma)/\delta$ forms a quasi-semilattice under the induced operation $*$. Both proofs (lines 297 and 395) select three non-empty chains $l_1, l_2, l_3$ with $P_1 \cap P_2 \neq \emptyset$, $P_1 \cap P_3 \neq \emptyset$, and $P_2 \cap P_3 = \emptyset$. Whenever $\Gamma$ has no non-empty $2$-chains ($T_{n2} = \emptyset$), every non-empty tensor chain is a single tensor $1$-chain, so both $\mathcal{L}(\Gamma)$ and $\mathcal{L}(\Gamma)/\delta$ are associative and hence semilattices rather than strict quasi-semilattices.
- **Compiling Lean counterexamples** (all inside `namespace Papers.arxiv_2203_06674`, satisfying the paper's finite non-empty network assumptions $|\Gamma^0| < \infty$, $|T| < \infty$, and $\psi(t) \neq \emptyset$):
  - `singleEdgeNetwork` (`Papers/arxiv_2203_06674/QuasiSemilattice.lean`, line 712): finite network with $2$ vertices, $1$ tensor, and $\psi(0) = \{0, 1\}$. Proved associative and not a strict `IsQuasiSemilattice` in `not_isQuasiSemilattice_singleEdgeNetwork` (`QuasiSemilattice.lean`, line 719) and `not_isQuasiSemilattice_deltaQuotient_singleEdgeNetwork` (`Papers/arxiv_2203_06674/SubalgebraQuotient.lean`, line 663).
  - `twoDisjointEdgesNetwork` (`QuasiSemilattice.lean`, line 727): finite network with $4$ vertices and $2$ disjoint tensors ($\psi(0) = \{0, 1\}$, $\psi(1) = \{2, 3\}$), refuted in `not_isQuasiSemilattice_twoDisjointEdgesNetwork` (`QuasiSemilattice.lean`, line 737) and `not_isQuasiSemilattice_deltaQuotient_twoDisjointEdgesNetwork` (`SubalgebraQuotient.lean`, line 671).
  - `not_isQuasiSemilattice_ofSimpleGraph_top_fin2` (`QuasiSemilattice.lean`, line 752): connected simple graph $K_2$ whose correlation network has $1$ tensor and fails strict non-associativity.
- **Sharp amended statements**:
  - `instIsCommIdempMagmaNetworkChain` (`QuasiSemilattice.lean`, line 613) and `instIsCommIdempMagmaDeltaQuotient` (`SubalgebraQuotient.lean`, line 604): both $\mathcal{L}(\Gamma)$ and $\mathcal{L}(\Gamma)/\delta$ are unconditionally commutative idempotent magmas.
  - `isQuasiSemilattice_iff_exists_adj` (`QuasiSemilattice.lean`, line 703) and `isQuasiSemilattice_deltaQuotient_iff_exists_adj` (`SubalgebraQuotient.lean`, line 654): each is a strict `IsQuasiSemilattice` if and only if `∃ t₁ t₂ : T, Γ.chainGraph.Adj t₁ t₂` (there exists at least one non-empty $2$-chain), with associativity proved in the complementary case via `mul_assoc_of_no_adj` (`QuasiSemilattice.lean`, line 648) and `mul_assoc_deltaQuotient_of_no_adj` (`SubalgebraQuotient.lean`, line 636).

---

### 2. Non-congruence of $\sigma$ in Section 3.1 requires at least two tensors (`[Nontrivial T]`)

- **Source location (`arXiv:2203.06674v1`)**:
  - `main.tex`, Section 3.1, line 331.
- **Description**:
  Line 331 states that in $(\mathcal{L}(\Gamma), \mathring{\cup})$, the tensor-cardinality relation $\sigma$ (`sizeRel`) is not a congruence, and its argument selects $l_1, l_2, l_3 \in \mathcal{L}(\Gamma)$ with $(l_1, l_2) \in \sigma$, $l_3 \mathring{\cup} l_1 = \emptyset$, and $l_3 \mathring{\cup} l_2 \neq \emptyset$. Whenever $\Gamma$ has at most one tensor (`[Subsingleton T]`), every non-empty chain has the same singleton tensor set, so $\sigma$ coincides with $\delta$ and is therefore a congruence.
- **Compiling Lean counterexamples** (inside `namespace Papers.arxiv_2203_06674`):
  - `isCongruence_sizeRel_of_subsingleton` (`Papers/arxiv_2203_06674/Subalgebra.lean`, line 227) and `isCongruence_sizeRel_singleEdgeNetwork` (`Subalgebra.lean`, line 248): on any `[Subsingleton T]` network—and concretely on the finite non-empty network `singleEdgeNetwork` (`Fin 2`, `Fin 1`)—`sizeRel` coincides with `deltaCon` and is a congruence.
- **Sharp amended statements**:
  - `not_isCongruence_sizeRel_of_nontrivial` (`Subalgebra.lean`, line 187) and `not_isCongruence_sizeRel_iff_nontrivial` (`Subalgebra.lean`, line 255): `sizeRel Γ` fails to be a congruence on `NetworkChain Γ` if and only if `Nontrivial T` (at least two distinct tensors exist).

---

### 3. Permitting $\emptyset$ in `IsLocalMax` and `IsLocalMin` to reconcile Definition 4.2 with Propositions 4.3–4.4

- **Source location (`arXiv:2203.06674v1`)**:
  - `main.tex`, Section 4, Definition 4.2 (`lines 436–438`), Proposition 4.3 (`lines 440–447`), and Proposition 4.4 (`lines 451–456`).
- **Description**:
  Definition 4.2 (`lines 436–438`) defines *local maximum* and *local minimum* elements for "a non-empty element $l \in \mathcal{L}(\Gamma)$", whereas Propositions 4.3 and 4.4 (`lines 440–456`) assert unconditionally that *each* $\delta$-class of $\mathcal{L}(\Gamma)$ contains a unique local maximum element and local minimum elements, and their proofs explicitly treat $\emptyset$ as the unique local maximum and unique local minimum element of $\emptyset\delta = \{\emptyset\}$ (`lines 444` and `454`). Because $\emptyset\delta$ contains no non-empty chains, enforcing $l \neq \emptyset$ in `IsLocalMax` and `IsLocalMin` would falsify Propositions 4.3–4.4 at $\emptyset\delta$.
- **Compiling Lean witness and alignment** (inside `namespace Papers.arxiv_2203_06674`):
  - `not_exists_ne_empty_tensorSet_eq_empty` (`Papers/arxiv_2203_06674/Order.lean`, line 266): proves that no non-empty chain lies in `.empty`'s $\delta$-class.
  - `IsLocalMax` (`Order.lean`, line 233) and `IsLocalMin` (`Order.lean`, line 240) permit `.empty` (`isLocalMax_empty`, line 256; `isLocalMin_empty`, line 260) so that `existsUnique_isLocalMax_in_deltaClass` (`Order.lean`, line 354) and `exists_isLocalMin_in_deltaClass` (`Order.lean`, line 458) hold verbatim for every $\delta$-class while agreeing with Definition 4.2 on all non-empty chains (`isLocalMax_ofSubgraph_iff`, `isLocalMin_iff_isTree`).

---

### 4. Omitted $C^*$-involution conditions and `(CK2)` order in the Section 5 presentation of $C^*(\Gamma)$

- **Source location (`arXiv:2203.06674v1`)**:
  - `main.tex`, Section 5, `lines 599–611`.
- **Description**:
  In Section 5 (`lines 599–603` and `606–611`), the universal Cuntz–Krieger graph $C^*$-algebra $C^*(\Gamma)$ (and its tensor presentation via `T^0`, `T`, `T^*`, and `∅`) is described as the universal $C^*$-algebra generated by $\Gamma^0 \cup \Gamma^1 \cup (\Gamma^1)^*$ and $o$ satisfying only `(I1)`–`(I4)`, `(CK1)`, and `(CK2)` (`(TCK1)` and `(TCK2)`). Two issues occur in that description:
  1. **Omitted involution compatibility**: Earlier (`line 480`), $e^* \in (\Gamma^1)^*$ is introduced solely as an abstract symbol distinct from $e \in \Gamma^1$, and `lines 599–611` omit the $C^*$-involution relations $v^* = v$ (`star (p v) = p v`) and $(e)^* = e^*$ (`star (s e) = t e`) identifying $e^*$ with the $C^*$-algebra adjoint of $e$. Without these involution identities, representations satisfying `(I1)`–`(I4)`, `(CK1)`, and `(CK2)` (even in finite-dimensional $C^*$-algebras) have unbounded operator norm, so no universal $C^*$-seminorm exists.
  2. **Projection order vs. reachability preorder in `(CK2)`**: Line 601 states `(CK2)` as $ee^* \leq s(e)$, and line 603 immediately defines $u \leq v$ via directed-path reachability on $\Gamma^0$ (and $q \leq v$ step-by-step). In a graph $C^*$-algebra, `(CK2)` is instead the $C^*$-algebra projection partial order (`s e * t e ≤ p u`, i.e., `p u * (s e * t e) = s e * t e`), which is automatic from `(I1)`, `(I4)`, and the involution identities.
- **Compiling Lean counterexamples** (inside `namespace Papers.arxiv_2203_06674`, on the finite countable one-loop quiver `OneLoopQuiver`, with out-degree `1 > 0`, into the genuine $C^*$-algebra `Matrix (Fin 2) (Fin 2) ℂ`):
  - `OneLoopQuiver.isTensorCKFamily_unbounded` (`Papers/arxiv_2203_06674/GraphCStar.lean`, line 588), `norm_unboundedEdge_ge` (`GraphCStar.lean`, line 599), `not_isSelfAdjointTensorCKFamily_unbounded` (`GraphCStar.lean`, line 602), `exists_isTensorCKFamily_norm_gt` (`GraphCStar.lean`, line 611), and `exists_isTensorCKFamily_ck2_norm_gt` (`GraphCStar.lean`, line 622): taking `p .pt = 1`, `s loopE = [[1, n], [0, 1]]`, and `t loopE = [[1, -n], [0, 1]]` satisfies every explicit algebraic relation `(I1)`–`(I4)`, `(CK1)`, and `(CK2)` (`s e * t e ≤ p u` in `CStarAlgebra.spectralOrder`), while `‖s loopE‖ ≥ n` grows without bound as $n \to \infty$.
- **Sharp amended statements**:
  - `IsSelfAdjointTensorCKFamily` (`Papers/arxiv_2203_06674/LeavittPath.lean`, line 273) and `IsUnitalSelfAdjointTensorCKFamily` (`LeavittPath.lean`, line 307): adjoin `star (p v) = p v` and `star (s e) = t e`.
  - `TensorLeavittPathAlgebra.instIsCStarBounded` (`GraphCStar.lean`, line 293), `TensorGraphCStarAlgebra` (`GraphCStar.lean`, line 323), `TensorGraphCStarAlgebra.liftNonUnitalEquiv` (`GraphCStar.lean`, line 391), and `TensorGraphCStarAlgebra.liftEquiv` (`GraphCStar.lean`, line 439): establish existence and the universal property of `TensorGraphCStarAlgebra V` over all `IsSelfAdjointTensorCKFamily` representations.
  - `IsSelfAdjointTensorCKFamily.proj_le_source` (`GraphCStar.lean`, line 476) and `TensorGraphCStarAlgebra.cstarEdge_mul_cstarInvEdge_le_cstarVertex` (`GraphCStar.lean`, line 496): prove `(TCK2)` in `CStarAlgebra.spectralOrder` from `IsSelfAdjointTensorCKFamily`.

## Source & Attribution

- **Title**: *Quasi-semilattices on networks*
- **Authors**: Yanhui Wang, Dazhi Meng
- **Copyright**: Copyright © 2022 Yanhui Wang and Dazhi Meng (retained by the authors under the source license; no explicit copyright line appears in `main.tex`)
- **Source**: [https://arxiv.org/abs/2203.06674](https://arxiv.org/abs/2203.06674) (`arXiv:2203.06674v1`, submitted 13 March 2022; primary TeX source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided without warranties, as described in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2203_06674/` and `README.md` are an AI-generated Lean 4 formalization adapted from the `arXiv:2203.06674v1` preprint by translating and formalizing its mathematical definitions, theorems, and proofs into Lean 4.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete compiled-TeX coverage**: All formalizable definitions, examples, lemmas, propositions, and theorems across Sections 1–5 of `main.tex` (`arXiv:2203.06674v1`) are formalized with zero `sorry`s inside `namespace Papers.arxiv_2203_06674`.
- **Statement discrepancies & repairs**: Four statements/definitions in `arXiv:2203.06674v1` require mild additional hypotheses or boundary/presentation alignments to hold consistently (non-empty $2$-chain existence for strict non-associativity in Sections 2 and 3; `[Nontrivial T]` for non-congruence of $\sigma$ in Section 3.1; permitting $\emptyset$ in `IsLocalMax`/`IsLocalMin` to reconcile Definition 4.2 with Propositions 4.3–4.4 in Section 4; and the $C^*$-involution relations and projection order in the Section 5 presentation of $C^*(\Gamma)$). All four are documented with compiling Lean witnesses and sharp amended theorems in `## Formalization Notes`.
- **Generality**: Sections 1–4 drop unneeded finiteness restrictions on the ambient vertex/tensor types (formulating `sizeRel` via `Cardinal.mk`, extended counts via `Set.encard`, and finite `ℕ` counts / Laplacian matrices under explicit `[Finite T]` or `[Fintype P]`), and Section 5 establishes the Leavitt path algebra and Cuntz–Krieger graph $C^*$-algebra universal properties for arbitrary quivers using regular vertices (`IsRegularVertex`) and opposite-ring correspondence (`Aᵐᵒᵖ`).

## Source-to-Module Mapping

| Paper Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 & Section 2 (Definitions 2.1–2.5, Example 2.3, lines 79–265) | [`Papers.arxiv_2203_06674.Network`](Papers/arxiv_2203_06674/Network.lean) | `GeneralNetwork`, `GeneralNetwork.indexSet`, `GeneralNetwork.ofSimpleGraph`, `GeneralNetwork.ofQuiver`, `GeneralNetwork.chainGraph`, `NetworkChain`, `GeneralNetwork.chainAdd`, `GeneralNetwork.reduceSet` |
| Section 2 (Definitions 2.2, 2.5, Example 2.3, Theorem 2.6, lines 216–298) | [`Papers.arxiv_2203_06674.QuasiSemilattice`](Papers/arxiv_2203_06674/QuasiSemilattice.lean) | `NetworkChain.instMulNetworkChain`, `IsCommIdempMagma`, `IsQuasiSemilattice`, `threeElemQuasiSemilattice`, `isQuasiSemilattice_iff_exists_adj`, `mul_assoc_of_no_adj`, `singleEdgeNetwork`, `twoDisjointEdgesNetwork`, `not_isQuasiSemilattice_ofSimpleGraph_top_fin2` |
| Section 3.1 & Section 3.2A (Definitions 3.1, 3.4, Lemmas 3.2–3.3, Proposition 3.5, lines 300–358) | [`Papers.arxiv_2203_06674.Subalgebra`](Papers/arxiv_2203_06674/Subalgebra.lean) | `sizeRel`, `tensorSetRel`, `not_isCongruence_sizeRel_of_nontrivial`, `isCongruence_sizeRel_of_subsingleton`, `not_isCongruence_sizeRel_iff_nontrivial`, `deltaCon`, `IsSubsemilattice`, `deltaClass`, `isSubsemilattice_deltaClass`, `instSemigroupDeltaClass` |
| Section 3.2B–D (Proposition 3.6, Lemma 3.7, Definition 3.8, Theorem 3.9, lines 359–416) | [`Papers.arxiv_2203_06674.SubalgebraQuotient`](Papers/arxiv_2203_06674/SubalgebraQuotient.lean) | `deltaClassMulEquiv`, `deltaClassMulEquivOfIso`, `diamondNetwork`, `diamondDeltaClassMulEquiv`, `isQuasiSemilattice_deltaQuotient_iff_exists_adj`, `mul_assoc_deltaQuotient_of_no_adj`, `IsQuasiSemilatticeHom`, `IsQuasiSemilatticeEpi`, `chiHom`, `isQuasiSemilatticeEpi_chiHom` |
| Section 4 (Proposition 4.1, Definition 4.2, Propositions 4.3–4.4, lines 418–457) | [`Papers.arxiv_2203_06674.Order`](Papers/arxiv_2203_06674/Order.lean) | `NetworkChain.instPartialOrderNetworkChain`, `IsLocalMax`, `IsLocalMin`, `GeneralNetwork.inducedChainOf`, `existsUnique_isLocalMax_in_deltaClass`, `isLocalMin_iff_isTree`, `exists_isLocalMin_in_deltaClass`, `twoChainSet_ncard_add_one_of_isLocalMin` |
| Section 4 (Laplace matrix and Matrix-Tree formula, lines 458–466) | [`Papers.arxiv_2203_06674.MatrixTree`](Papers/arxiv_2203_06674/MatrixTree.lean) | `localMinEquivSpanningTree`, `laplaceMatrix`, `card_localMin_eq_det_laplaceMatrix`, `card_localMin_eq_det_submatrix_laplaceMatrix`, `card_localMin_eq_det_succAbove_laplaceMatrix`, `card_localMin_starChain`, `card_localMin_triangleNetwork` |
| Section 5 (Definition 5.1, relations `(I1)`–`(I4)`, lines 472–520) | [`Papers.arxiv_2203_06674.GraphInverse`](Papers/arxiv_2203_06674/GraphInverse.lean) | `NetworkTensor`, `GraphInvRel`, `GraphInvSemigroup`, `GraphInvSemigroup.liftHom`, `TensorPathSemigroup`, `TensorPathSemigroup.instMul` |
| Section 5 (Definition 5.2, Lemma 5.3, Proposition 5.4, lines 518–594) | [`Papers.arxiv_2203_06674.TensorPathSemigroup`](Papers/arxiv_2203_06674/TensorPathSemigroup.lean) | `TensorPathSemigroup.chainAddExt`, `chainAddExt_eq_mul`, `TensorPathSemigroup.instInverseSemigroup`, `TensorPathSemigroup.mem_idempotents_iff`, `GraphInvSemigroup.theta`, `GraphInvSemigroup.instInverseSemigroup`, `OneLoopQuiver`, `TwoVertexWitnesses` |
| Section 5 (Leavitt path algebra, lines 595–598 & 606–608) | [`Papers.arxiv_2203_06674.LeavittPath`](Papers/arxiv_2203_06674/LeavittPath.lean) | `IsTensorCKFamily`, `IsSelfAdjointTensorCKFamily`, `isTensorCKFamily_iff_isCuntzKriegerFamily_op`, `TensorLeavittPathAlgebra`, `liftNonUnital`, `liftAlgHom`, `tensorLeavittEquivOp` |
| Section 5 (Cuntz–Krieger graph $C^*$-algebra, lines 599–613) | [`Papers.arxiv_2203_06674.GraphCStar`](Papers/arxiv_2203_06674/GraphCStar.lean) | `TensorLeavittPathAlgebra.instIsCStarBounded`, `TensorGraphCStarAlgebra`, `liftNonUnitalEquiv`, `liftEquiv`, `IsSelfAdjointTensorCKFamily.proj_le_source`, `TensorGraphCStarAlgebra.cstarEdge_mul_cstarInvEdge_le_cstarVertex`, `OneLoopQuiver.exists_isTensorCKFamily_ck2_norm_gt`, `OrientedA2.cstarGenerators_norm_eq_one` |

## Concrete Benchmark Witnesses

- **Four-tensor star chain (`starNetwork`, `starChain`)**: verified $4$-chain whose central tensor has degree `3` (`starSubgraph_degree_one`) and which is not realized by any simple path (`starSubgraph_not_path`), forming a strict quasi-semilattice (`isQuasiSemilattice_starNetwork`) whose unique chain in its $\delta$-class satisfies Kirchhoff's Matrix-Tree count `1` (`card_localMin_starChain`).
- **Three-element quasi-semilattice (`threeElemQuasiSemilattice`)**: explicit non-associative commutative idempotent magma on `Fin 3`.
- **Diamond network (`diamondNetwork`)**: nontrivial isomorphism between two four-element semilattice $\delta$-classes on $\{0, 1, 2\}$ and $\{1, 2, 3\}$ (`diamondDeltaClassMulEquiv`).
- **Triangle network (`triangleNetwork`)**: `triangleTopChain` is a local maximum but not a local minimum (`not_isLocalMin_triangleTopChain`), with Matrix-Tree count `3` (`card_localMin_triangleNetwork`).
- **Graph inverse semigroup witnesses (`OneLoopQuiver`, `TwoVertexWitnesses`)**: bicyclic non-commutativity `e * e^* ≠ e^* * e` and orthogonal/nested idempotent identities.
- **Path algebra & `C^*`-algebra witnesses (`OneLoopQuiver`, `OrientedA2`)**: nontriviality of `TensorLeavittPathAlgebra` and `TensorGraphCStarAlgebra`, exact operator norm `1` on generators of `OrientedA2` (`cstarGenerators_norm_eq_one`), and unbounded shear-matrix norms when `star`-involution conditions are dropped (`exists_isTensorCKFamily_norm_gt`).
