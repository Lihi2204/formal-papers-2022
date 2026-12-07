# A proof of the $\frac{n!}{2}$ conjecture for hook shapes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of `arXiv:2203.15146v2`:

* **Author**: Sam Armon
* **Title**: *A proof of the $\frac{n!}{2}$ conjecture for hook shapes*
* **arXiv**: [arXiv:2203.15146](https://arxiv.org/abs/2203.15146) (`arXiv:2203.15146v2`, March 28, 2022)

## Source & Attribution

* **Title**: *A proof of the $\frac{n!}{2}$ conjecture for hook shapes*
* **Author(s)**: Sam Armon
* **Copyright**: Copyright © 2022 Sam Armon, retained under the Creative Commons Attribution 4.0 International License (`CC BY 4.0`).
* **Source**: [https://arxiv.org/abs/2203.15146](https://arxiv.org/abs/2203.15146) (`arXiv:2203.15146v2`, March 28, 2022; arXiv `math.CO`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 Legal Code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2203_15146/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted and translated from the source preprint `arXiv:2203.15146v2`. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Overview and Scope

For any partition $\mu \vdash n$, the Garsia–Haiman module $\mathcal{H}_\mu$ (defined as the
quotient algebra $\mathbb{Q}[X_n, Y_n] / \mathfrak{I}_\mu$ modulo the ideal $\mathfrak{I}_\mu$ of
polynomial differential operators annihilating $\Delta_\mu(X_n, Y_n)$, and isomorphic via
$f(X, Y) \mapsto f(\partial_X, \partial_Y)\Delta_\mu$ to the harmonic derivative space $D_\mu$) has
dimension $n!$. When $\lambda \vdash n + 1$ has $k$ distinct removable corners releasing partitions
$\mu^{(1)}, \dots, \mu^{(k)} \vdash n$, the Bergeron–Garsia $\frac{n!}{k}$ conjecture predicts that
the intersection of the corresponding Garsia–Haiman modules has dimension $\frac{n!}{k}$.

Every hook shape $\lambda = (a, 1^\ell) \vdash n + 1$ has $k \le 2$ removable corners. When $k = 1$,
the intersection reduces to a single hook Garsia–Haiman module of dimension $n!$. When $k = 2$
($a \ge 2$, $\ell \ge 1$, $n = a + \ell - 1$), the two released hook shapes are $\mu =
(a, 1^{\ell - 1})$ and $\rho = (a - 1, 1^\ell)$. In Section 4, Sam Armon identifies each hook
quotient module $\mathcal{H}_\nu = \mathbb{Q}[X, Y] / \mathfrak{I}_\nu$ with its Adin–Remmel–Roichman
Artin-basis subspace $\mathrm{span}_{\mathbb{Q}}\{\varphi_S(X, Y): S \in \mathrm{SF}(\nu)\} \le
\mathbb{Q}[X, Y]$ (which projects $\mathbb{Q}$-linearly isomorphically onto
$\mathbb{Q}[X, Y] / \mathfrak{I}_\nu$ by Section 3, and is contrasted with $D_\mu \cap D_\rho$ in
Remark 4.1) and proves $\dim_{\mathbb{Q}}(\mathcal{H}_\mu \cap \mathcal{H}_\rho) = \frac{n!}{2}$:

1. Proving via orbit harmonics and interpolation polynomials $\psi_S(X, Y)$ that
   $\{\varphi_S(X, Y) : S \in \mathrm{SF}(a, 1^\ell)\}$ is a $\mathbb{Q}$-basis of
   $\mathcal{H}_{(a, 1^\ell)}$ of dimension $(a + \ell)!$.
2. Splitting $\mathrm{SF}(\mu) = \mathrm{SF}_<(\mu) \sqcup \mathrm{SF}_>(\mu)$ and
   $\mathrm{SF}(\rho) = \mathrm{SF}_<(\rho) \sqcup \mathrm{SF}_>(\rho)$ into half-sets of size
   $\frac{n!}{2}$, and constructing a Foata-like bijection
   $\theta = \mathsf{leg}_v \circ \mathsf{arm}_u \circ \mathsf{bump}: \mathrm{SF}_<(\mu) \to
   \mathrm{SF}_<(\rho)$ satisfying $\varphi_S(X, Y) = \varphi_{\theta(S)}(X, Y)$, yielding
   $\dim_{\mathbb{Q}}(\mathcal{H}_\mu \cap \mathcal{H}_\rho) \ge \frac{n!}{2}$.
3. Constructing explicit forbidden monomial divisors $m_S(Y) \mid \varphi_S$ for
   $S \in \mathrm{SF}_>(\mu)$ and $m_T(X) \mid \varphi_T$ for $T \in \mathrm{SF}_>(\rho)$ that
   divide no monomial in the opposite Artin basis, forcing every $\mathrm{SF}_>$-linear combination
   in $\mathcal{H}_\mu \cap \mathcal{H}_\rho$ to vanish and proving
   $\mathcal{H}_\mu \cap \mathcal{H}_\rho = \mathrm{span}_{\mathbb{Q}}\{\varphi_S: S \in
   \mathrm{SF}_<(\mu)\}$ of dimension $\frac{n!}{2}$.

### Conditional Hypotheses

The general open $\frac{n!}{k}$ harmonic-intersection conjecture discussed as motivating background in `Background.lean` is stated as the explicit `Prop` definition `YoungDiagram.BergeronGarsiaConjecture` (not assumed by any of the paper's hook-shape theorems). All hook-shape results (`HookBasis.lean`, `OrbitHarmonics.lean`, `FoataMaps.lean`, `HalfNFactorialTransport.lean`, `HalfNFactorialTheta.lean`, and `HalfNFactorial.lean`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); only the motivating general-partition background results in `Background.lean` (Theorems 1.1, 3.1, and 3.2) invoke the `PaperLib` megatheorem `PaperLib.YoungDiagram.garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH` (also recorded in `formalization.yaml`).

## Formalization Notes

* **Inversion multiplicities in Equations (2) and (3) of Theorem 4.2**: In the proof of Theorem 4.2, Equations (2) and (3) are written in set-builder notation for the smaller entries of row inversions and larger entries of column inversions, whereas equality of the monomials $\varphi_S(X, Y)$ and $\varphi_{\theta(S)}(X, Y)$ relies on equality of the corresponding *multisets* (per-label multiplicities), as established by the body of the proof. In `Papers/arxiv_2203_15146/FoataMaps.lean` and `Papers/arxiv_2203_15146/HalfNFactorialTheta.lean`, we formalize both the per-label inversion multiplicity preservation (`wordRowInvCount_armMap_eq_cons`, `wordColInvCount_cons_legMap_eq`, `rowInvCount_thetaMap_eq`, `colInvCount_thetaMap_eq`) and the resulting support-set equalities (`rowInv_rightSupport_thetaMap_eq`, `colInv_leftSupport_thetaMap_eq`).
* **Ambient subspace convention in Section 4**: Following Section 4 and Remark 4.1 of the paper, each hook Garsia–Haiman quotient module $\mathcal{H}_\nu = \mathbb{Q}[X, Y] / \mathfrak{I}_\nu$ is identified with its isomorphic Adin–Remmel–Roichman Artin monomial subspace $\mathrm{span}_{\mathbb{Q}}\{\varphi_S(X, Y) : S \in \mathrm{SF}(\nu)\} \le \mathbb{Q}[X, Y]$ when forming the intersection $\mathcal{H}_\mu \cap \mathcal{H}_\rho$ in Theorem 4.1, Corollary 4.2, and Theorem 4.3, whereas the general open Bergeron–Garsia conjecture (`YoungDiagram.BergeronGarsiaConjecture`) is stated in terms of the dual harmonic derivative spaces $D_\mu$.

## Module Structure and Fidelity Mapping

| Paper Section (`arXiv:2203.15146v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2 & Remark 4.1: Partition bridges, Garsia–Haiman / Macdonald background, Bergeron–Garsia conjecture, dual harmonic counterexamples | `Papers/arxiv_2203_15146/Background.lean` | `hookPartition`, `ofPartition_hookPartition`, `partition_garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH`, `partition_transformedMacdonaldEval_eq_sum_schurPoly`, `bergeronGarsiaConjecture_iff_partition`, `disjoint_image_phiHarmonic_two_one_one_two`, `phiHarmonic_remark41CounterexampleFilling_notMem_hookHarmonic`, `phiHarmonic_remark41DualCounterexampleFilling_notMem_hookHarmonic` |
| Section 3: Hook Young diagrams, fillings, row/column inversions, $\varphi_S(X, Y)$, orbit points, interpolation polynomials $\psi_S(X, Y)$ | `Papers/arxiv_2203_15146/HookBasis.lean` | `hookDiagram`, `corners_hookDiagram`, `erase_hookDiagram_colEnd`, `erase_hookDiagram_rowEnd`, `HookFilling`, `rowInv`, `colInv`, `phiPoly`, `phiPoly_exampleFilling`, `orbitPoint`, `psiPoly` |
| Section 3: Orbit harmonics, apolarity pairing, and Adin–Remmel–Roichman Artin basis of $\mathcal{H}_{(a, 1^\ell)}$ | `Papers/arxiv_2203_15146/OrbitHarmonics.lean` | `HookGHModule`, `hookGHModuleEquiv`, `orbitIdeal`, `psiOrbitBasis`, `artinBasisHook`, `artinBasisGarsiaHaimanModule`, `finrank_garsiaHaimanModule_hookDiagram`, `phiPoly_injective`, `artinSubspace`, `artinSubspaceEquivHookGHModule` |
| Section 4: Word domains $\mathcal{A}_u, \mathcal{L}_v$, Foata maps $\mathsf{arm}_u, \mathsf{leg}_v$, Examples 4.1–4.2, inversion multiplicity preservation | `Papers/arxiv_2203_15146/FoataMaps.lean` | `IsArmWord`, `IsLegWord`, `armMap`, `legMap`, `armMap_eq_armBarBlocks_shuffle`, `legMap_eq_legBarBlocks_shuffle`, `armMap_example`, `legMap_example`, `wordRowInvCount_armMap_eq_cons`, `wordColInvCount_cons_legMap_eq` |
| Section 4: Ambient polynomial transport, $\mathsf{bump}$, half-sets $\mathrm{SF}_<, \mathrm{SF}_>$, computable word reconstruction | `Papers/arxiv_2203_15146/HalfNFactorialTransport.lean` | `artinSubspaceOfCard`, `muArtinSubspace`, `rhoArtinSubspace`, `bumpFilling`, `sfLtMu`, `sfGtMu`, `sfLtRho`, `sfGtRho`, `card_sfLtMu`, `card_sfLtRho`, `hookFillingOfWords` |
| Section 4: Bijection $\theta$, Example 4.3, Theorem 4.2, Corollaries 4.1–4.2 | `Papers/arxiv_2203_15146/HalfNFactorialTheta.lean` | `armOnHookFilling`, `legOnHookFilling`, `thetaMap`, `thetaEquiv`, `example43Filling`, `muPhiPoly_eq_rhoPhiPoly_thetaMap`, `rowInv_rightSupport_thetaMap_eq`, `colInv_leftSupport_thetaMap_eq`, `thetaMap_bijective`, `half_factorial_le_finrank_artinSubspace_inf` |
| Section 4: Conjecture 4.1 for hooks, Theorem 4.1, Lemma 4.1, Theorem 4.3 | `Papers/arxiv_2203_15146/HalfNFactorial.lean` | `badMonomialMu`, `badMonomialRho`, `badMonomialMu_dvd_muPhiPoly`, `not_badMonomialMu_dvd_rhoPhiPoly`, `eq_zero_of_sum_sfGtMu_mem_inf`, `artinSubspace_inf_eq_span_sfLtMu`, `artinSubspaceInfBasisMu`, `artinSubspaceInfBasisRho`, `finrank_artinSubspace_inf_eq_half_factorial`, `finrank_iInf_cornerArtinSubspace` |
