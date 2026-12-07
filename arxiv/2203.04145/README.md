# The Structure of the Linearizer of a Connected Complex Lie Group (`arXiv:2203.04145v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Oleg Aristov's paper *"The structure of the linearizer of a connected complex Lie group"* (`arXiv:2203.04145v4`, `main.tex`; *Siberian Math. J.* **64**:2 (2023), 287–290).

## Formalization Notes

This note records a minor hypothesis discrepancy encountered while formalizing Oleg Aristov, *"The structure of the linearizer of a connected complex Lie group"*, `arXiv:2203.04145v4` (*Siberian Math. J.* **64**:2 (2023), 287–290; `main.tex`). None of the paper's connected results (Theorem 1, Corollary 2, Theorem 3, Theorem 4, Proposition 6, or Remark 7) are affected.

---

### 1. Normality of $H \le \mathrm{Lin}_{\mathbb{C}}(G)$ and Disconnectedness in Lemma 5

### Source Location

- **Preprint**: `arXiv:2203.04145v4`, `main.tex`, lines 120–132 (`Lemma 5`), together with the remark at lines 111 and 125.

### Statement Discrepancy

In `Lemma 5` (`main.tex` lines 120–123), connectedness of $G$ is omitted: $G$ is taken to be a complex Lie group (*"Let $G$ be a complex Lie group, and let $H$ be a closed subgroup of $\mathrm{Lin}_{\mathbb{C}}(G)$"*) without assuming connectedness of $G$ or normality $H \trianglelefteq G$ (and implicitly treating $H$ as a closed complex Lie subgroup so that $G / H$ carries a complex Lie group structure), and the conclusion writes the quotient group $G / H$ and asserts $\mathrm{Lin}_{\mathbb{C}}(G / H) = q(\mathrm{Lin}_{\mathbb{C}}(G))$ for the quotient homomorphism $q : G \to G / H$.

1. **Normality of $H \le \mathrm{Lin}_{\mathbb{C}}(G)$ and Disconnectedness in Lemma 5**:
   - **Normality of $H$ in disconnected $G$**: When $G$ is connected, $\mathrm{Lin}_{\mathbb{C}}(G)$ is contained in the center $Z(G)$ (because every holomorphic linear representation acts trivially on $\mathrm{Lin}_{\mathbb{C}}(G)$, so conjugation by $\mathrm{Lin}_{\mathbb{C}}(G)$ acts trivially on the Lie algebra $\mathfrak{g}$ and hence on $G$ by connectedness; see `LieGroup.complexLinearizer_le_center` in `PaperLib.Geometry.Lie.ComplexGroup.LinearizerMorimoto`, cf. J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer, 2012, §15.2). Consequently, every subgroup $H \le \mathrm{Lin}_{\mathbb{C}}(G)$ of a connected complex Lie group $G$ is automatically normal in $G$. When $G$ is disconnected, however, $\mathrm{Lin}_{\mathbb{C}}(G)$ is normal in $G$ and centralizes the identity component $G_0$, yet need not be central in $G$: conjugation by components outside $G_0$ can act non-trivially on $\mathrm{Lin}_{\mathbb{C}}(G)$ and move a closed complex Lie subgroup $H \le \mathrm{Lin}_{\mathbb{C}}(G)$ off itself, so $G / H$ is not a quotient group without assuming $H \trianglelefteq G$.
2. **Proof remark on complex-linearity of $G / \mathrm{Lin}_{\mathbb{C}}(G)$ (`main.tex` lines 111, 125)**: The proof of Lemma 5 at `main.tex` line 125 (mirroring Theorem 4 line 111, which cites Hilgert–Neeb 2012, Lemma 15.2.14, p. 578) asserts that $G / \mathrm{Lin}_{\mathbb{C}}(G)$ is linear. In Hilgert–Neeb (2012, Lemma 15.2.14), connectedness (or finiteness of $\pi_0(G)$) is required so that the descending chain of intersection kernels stabilizes by finite-dimensionality; for a complex Lie group with infinitely many connected components, $G / \mathrm{Lin}_{\mathbb{C}}(G)$ can have trivial linearizer while failing to admit any single faithful finite-dimensional representation. Nevertheless, once $H$ is assumed to be a normal closed complex Lie subgroup of $G$ satisfying $H \le \mathrm{Lin}_{\mathbb{C}}(G)$, the conclusion $\mathrm{Lin}_{\mathbb{C}}(G / H) = q(\mathrm{Lin}_{\mathbb{C}}(G))$ of Lemma 5 holds for every (possibly disconnected) complex Lie group $G$ directly: every finite-dimensional holomorphic representation $\rho : G \to \mathrm{GL}_n(\mathbb{C})$ satisfies $H \le \mathrm{Lin}_{\mathbb{C}}(G) \le \ker \rho$ and therefore descends holomorphically to $G / H$.

### Standard-Lean-Axioms Counterexamples

Both phenomena on disconnected complex Lie groups are established in `Papers/arxiv_2203_04145/AuxiliaryResults.lean` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`, with zero external literature axioms):

- **Non-normal closed complex Lie subgroup inside $\mathrm{Lin}_{\mathbb{C}}(G)$**: Let $T = \mathbb{C} / \mathbb{Z}[i]$ be the $1$-dimensional compact complex Gaussian torus (`LieGroup.GaussianComplexTorus`), and form the $2$-dimensional disconnected complex Lie group
  $$G = (T \times T) \rtimes (\mathbb{Z} / 2\mathbb{Z})$$
  (`Papers.arxiv_2203_04145.TorusSwapGroup`), where the non-trivial element of $\mathbb{Z} / 2\mathbb{Z}$ swaps the two torus coordinates. Because $T \times T$ is compact and connected, every holomorphic map from $T \times T$ into $\mathrm{GL}_n(\mathbb{C})$ is constant by Liouville's maximum-modulus principle, forcing $T \times T \le \mathrm{Lin}_{\mathbb{C}}(G)$. The first factor $H = (T \times \{1\}) \times \{0\}$ (`Papers.arxiv_2203_04145.torusSwapFirstFactor`) is a non-trivial $1$-dimensional closed complex Lie subgroup satisfying $H \le \mathrm{Lin}_{\mathbb{C}}(G)$, yet conjugation by $((1, 1), 1) \in G$ sends $H$ to $(\{1\} \times T) \times \{0\}$, so $H$ is not normal in $G$:
  - Public counterexample theorem: `Papers.arxiv_2203_04145.exists_closedComplexLieSubgroup_le_linearizer_not_normal` (with explicit witness theorem `Papers.arxiv_2203_04145.not_normal_torusSwapFirstFactor`).
  - Public standing-hypothesis non-vacuity witness: `Papers.arxiv_2203_04145.torusSwapFirstFactor_nonvacuity` (verifying `Nontrivial`, `IsComplexLieSubgroup`, inclusion in `complexLinearizer`, and `¬ ConnectedSpace` on `TorusSwapGroup`).
- **Non-linearity of $G / \mathrm{Lin}_{\mathbb{C}}(G)$ for disconnected $G$**: On the $0$-dimensional discrete elementary abelian $2$-group $G = \bigoplus_{n \in \mathbb{N}} (\mathbb{Z} / 2\mathbb{Z})$ (`LieGroup.InfiniteElemTwoGroup`), coordinate projections into $\{\pm 1\} \subset \mathbb{C}^\times$ separate points so $\mathrm{Lin}_{\mathbb{C}}(G) = \{1\}$, yet every commuting family of involutions in $\mathrm{GL}_n(\mathbb{C})$ is simultaneously diagonalizable with $\{\pm 1\}$ entries and hence has cardinality at most $2^n < \infty$, so $G / \mathrm{Lin}_{\mathbb{C}}(G) \cong G$ admits no injective finite-dimensional complex linear representation:
  - Public counterexample theorem: `Papers.arxiv_2203_04145.exists_complexLieGroup_not_linear_quotient_linearizer`.

### Sharp Repair and Downstream Impact

- **General disconnected repair**: `Papers.arxiv_2203_04145.complexLinearizer_quotient_eq_map` (and biholomorphic equivalence `Papers.arxiv_2203_04145.complexLieEquivLinearizerQuotient`) proves $\mathrm{Lin}_{\mathbb{C}}(G / H) = q(\mathrm{Lin}_{\mathbb{C}}(G))$ for every finite-dimensional complex analytic Lie group $G$ and every normal closed complex Lie subgroup $H \trianglelefteq G$ with $H \le \mathrm{Lin}_{\mathbb{C}}(G)$, using direct representation descent across $H \le \ker \rho$.
- **Connected specialization (zero added hypotheses)**: `Papers.arxiv_2203_04145.complexLinearizer_quotient_eq_map_of_preconnected` deduces `H.Normal` automatically from `[PreconnectedSpace G]` via centrality $\mathrm{Lin}_{\mathbb{C}}(G) \le Z(G)$. Because Proposition 6 and Theorem 1 both assume connectedness of $G$, every downstream result in `arXiv:2203.04145v4` holds verbatim with zero added hypotheses.

## Source & Attribution

- **Title**: *The structure of the linearizer of a connected complex Lie group*
- **Author(s)**: Oleg Aristov
- **Copyright**: Copyright © 2022 Oleg Aristov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04145 (`arXiv:2203.04145v4`); DOI: https://doi.org/10.1134/S0037446623020039; Siberian Math. J., 64:2 (2023), 287-290
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The source paper (`arXiv:2203.04145v4`, English version corresponding to *Siberian Math. J.* **64**:2 (2023), 287–290) determines the structure of the complex linearizer $\mathrm{Lin}_{\mathbb{C}}(G)$—the intersection of the kernels of all finite-dimensional holomorphic linear representations—of an arbitrary connected finite-dimensional complex analytic Lie group $G$: namely, $\mathrm{Lin}_{\mathbb{C}}(G) \cong M \times (\mathbb{C}^\times)^k$ as complex Lie groups, where $M$ is the Morimoto subgroup of $G$ (the smallest closed complex Lie subgroup with Stein quotient $G / M$) and $k \in \mathbb{N}$; in particular, $\mathrm{Lin}_{\mathbb{C}}(G) \cong (\mathbb{C}^\times)^k$ whenever $G$ is a connected Stein complex Lie group.

All definitions, theorems, corollaries, lemmas, propositions, and counterexample remarks in `main.tex` are formalized in Lean 4 inside `namespace Papers.arxiv_2203_04145`, including the real universal-cover counterexample $\widetilde{\mathrm{SL}}(2, \mathbb{R})$ (`Papers/arxiv_2203_04145/RealCounterexample.lean`) and the disconnected counterexample witnesses documented in `## Formalization Notes`, building on the complex-Lie-group structure theory in `PaperLib.Geometry.Lie.ComplexGroup.StructurePillars`.

## Source-to-Lean Correspondence

| Source label (`main.tex` lines) | English description | Lean 4 declaration(s) in `Papers.arxiv_2203_04145` |
| :--- | :--- | :--- |
| Theorem 1 (69–72, proof 155–188) | For connected complex Lie group $G$ with Morimoto subgroup $M$, $\mathrm{Lin}_{\mathbb{C}}(G) \cong M \times (\mathbb{C}^\times)^k$ for some $k \in \mathbb{N}$ | `Papers.arxiv_2203_04145.theorem1_complexLinearizer_structure`, `Papers.arxiv_2203_04145.morimotoSubgroup_complexLinearizer_eq`, `Papers.arxiv_2203_04145.complexLieEquiv_morimotoSubgroup_linearizer`, `Papers.arxiv_2203_04145.not_nonempty_complexLieEquiv_linearizer_multiplicative_complex` |
| Corollary 2 (77–79) | For connected Stein complex Lie group $G$, $\mathrm{Lin}_{\mathbb{C}}(G) \cong (\mathbb{C}^\times)^k$ for some $k \in \mathbb{N}$ | `Papers.arxiv_2203_04145.corollary2_complexLinearizer_stein`, `Papers.arxiv_2203_04145.complexLinearizer_multiplicative_fin_complex_stein` |
| Theorem 3 (85–88) | Connected complex Lie group $G$ is complex-linear iff its solvable radical $R$ is complex-linear | `Papers.arxiv_2203_04145.theorem3_isComplexLinear_iff_solvableRadical` |
| Theorem 4 (96–115) | For connected complex Lie group $G$ with solvable radical $R$, $\mathrm{Lin}_{\mathbb{C}}(R) = \mathrm{Lin}_{\mathbb{C}}(G)$ | `Papers.arxiv_2203_04145.theorem4_complexLinearizer_solvableRadical_eq`, `Papers.arxiv_2203_04145.theorem4_complexLieEquiv_linearizer_solvableRadical` |
| Lemma 5 (120–132) | Quotient linearizer $\mathrm{Lin}_{\mathbb{C}}(G / H) = q(\mathrm{Lin}_{\mathbb{C}}(G))$ for normal closed complex Lie subgroups $H \le \mathrm{Lin}_{\mathbb{C}}(G)$ (automatic when $G$ is preconnected; see `## Formalization Notes` for disconnected $G$) | `Papers.arxiv_2203_04145.complexLinearizer_quotient_eq_map`, `Papers.arxiv_2203_04145.complexLinearizer_quotient_eq_map_of_preconnected`, `Papers.arxiv_2203_04145.complexLieEquivLinearizerQuotient`, `Papers.arxiv_2203_04145.exists_closedComplexLieSubgroup_le_linearizer_not_normal`, `Papers.arxiv_2203_04145.exists_complexLieGroup_not_linear_quotient_linearizer` |
| Proposition 6 (134–148) | If $G$ is connected, then $\mathrm{Lin}_{\mathbb{C}}(G)$ is connected | `Papers.arxiv_2203_04145.prop6_connectedSpace_complexLinearizer`, `Papers.arxiv_2203_04145.prop6_isConnected_complexLinearizer`, `Papers.arxiv_2203_04145.complexLinearizer_eq_bot_of_discrete` |
| Remark 7 (150–153) | Real linearizer of universal covering group $\widetilde{\mathrm{SL}}(2, \mathbb{R})$ is isomorphic to $\mathbb{Z}$ and disconnected | `Papers.arxiv_2203_04145.realLinearizer_sl2UniversalCover_mulEquiv_int`, `Papers.arxiv_2203_04145.not_isConnected_realLinearizer_sl2UniversalCover`, `Papers.arxiv_2203_04145.exists_connected_realLieGroup_not_isConnected_realLinearizer` |

## Module Structure

- `Papers/arxiv_2203_04145/AuxiliaryResults.lean`: Formalizes Lemma 5 together with its disconnected counterexample witnesses, Theorem 3, Theorem 4, and Proposition 6.
- `Papers/arxiv_2203_04145/MainTheorem.lean`: Formalizes Morimoto subgroup coincidence $\mathrm{Mor}(\mathrm{Lin}_{\mathbb{C}}(G)) = \mathrm{Mor}(G)$, Stein torus complexification $K^* \cong (\mathbb{C}^\times)^r$, exclusion of a $\mathbb{C}$-factor via maximal compact subgroups and complex-linear semidirect products, Theorem 1, Corollary 2, and concrete instantiations on $(\mathbb{C} / \mathbb{Z}[i]) \times (\mathbb{C}^\times)^k$ and $\mathbb{C}^m$.
- `Papers/arxiv_2203_04145/RealCounterexample.lean`: Self-contained construction of $\widetilde{\mathrm{SL}}(2, \mathbb{R})$, its Iwasawa decomposition $\mathbb{S}^1 \times \mathbb{R}^2$, $\pi_1(\mathrm{SL}(2, \mathbb{R})) \cong \mathbb{Z}$, and $\mathrm{Lin}_{\mathbb{R}}(\widetilde{\mathrm{SL}}(2, \mathbb{R})) \cong \mathbb{Z}$ under standard Lean axioms.

## Summary of Quotient-Hypothesis Scope

In `Lemma 5` (`main.tex` lines 120–132), $G$ is stated to be a complex Lie group (not explicitly assumed connected) and $H$ a closed subgroup of $\mathrm{Lin}_{\mathbb{C}}(G)$. For connected $G$—including every downstream invocation in Proposition 6 and Theorem 1—$\mathrm{Lin}_{\mathbb{C}}(G)$ is central in $G$, so normality of $H$ in $G$ is automatic (`Papers.arxiv_2203_04145.complexLinearizer_quotient_eq_map_of_preconnected`). For disconnected $G$, a closed complex Lie subgroup $H \le \mathrm{Lin}_{\mathbb{C}}(G)$ need not be normal in $G$ (`Papers.arxiv_2203_04145.exists_closedComplexLieSubgroup_le_linearizer_not_normal`), whereas adding `[H.Normal]` yields the quotient-linearizer identity for arbitrary $G$ (`Papers.arxiv_2203_04145.complexLinearizer_quotient_eq_map`). Full details and counterexample witnesses are recorded in `## Formalization Notes`.
