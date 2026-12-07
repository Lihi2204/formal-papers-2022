# `arXiv:2208.14917v1` — Varadhan's Decomposition on General Crystal Lattices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (inside `namespace Papers.arxiv_2208_14917`, under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) of Kenichi Bannai and Makiko Sasada, *"Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms for Large Scale Interacting Systems on General Crystal Lattices"* (`arXiv:2208.14917v1`).

## Source & Attribution

- **Title**: *Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms for Large Scale Interacting Systems on General Crystal Lattices*
- **Author(s)**: Kenichi Bannai, Makiko Sasada
- **Copyright**: Copyright © 2022 Kenichi Bannai, Makiko Sasada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14917 (`arXiv:2208.14917v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in Sections 1–4 of `arXiv:2208.14917v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:
- `varadhanDecompositionEquiv`: for any crystal lattice `L` over a finitely generated abelian group `G` and any irreducibly quantified interaction `(S, φ)` (assuming `(S, φ)` is simple if `L.dim = 1`), `𝒞 ≃ₗ[ℝ] ℰ × ∂_X 𝒱` (`invariantClosedUniformForms_eq_sup`, `isCompl_invariantExact_shiftWeightDiff`), together with the split exact sequence of Remark 4.14 (`varadhanExact_inclusion_invDiff`, `varadhanExact_invDiff_coboundary`, `varadhanCoboundary_comp_section`).
- `surjective_uniformDiff`: surjectivity of `∂_X : C_unif(S^X) →ₗ[ℝ] Z¹_unif(S^X)` for arbitrary crystal lattices, via reduction to essentially Euclidean crystal lattices (`surjective_uniformDiff_of_isEssentiallyEuclidean`) and locale equivalence (`\label{def: equivalent}`–`\label{lem: existence}`).
- Concrete intended-domain non-vacuity (`euclidean_simpleExclusion_nonvacuity`, `euclidean_multiSpeciesExclusion_nonvacuity`, `hexagonal_multiSpeciesExclusion_nonvacuity`) witnessing non-trivial `ℰ ≠ ⊥` and `dim_ℝ(∂_X 𝒱) = c_φ * d > 0`.
- Three edge-case hypotheses omitted in `arXiv:2208.14917v1` are documented with compiling Lean counterexamples and repaired statements under `## Formalization Notes` below.

## Formalization Notes

1. **Theorem 2.17 (`\label{thm: old}`, `_LocalCrystalv1.0.tex:818-827`) — Finite locales violate `Consv^φ(S) ≅ ker ∂_X`**:
   - **Source statement (`arXiv:2208.14917v1`, `_LocalCrystalv1.0.tex:818-827`)**: States that for *any* locale $\mathcal{X} = (X, E)$ (connected locally finite symmetric multigraph, Definition `\label{def: locale}`, `_LocalCrystalv1.0.tex:385-387`) and any irreducibly quantified interaction $(S, \phi)$, the embedding $\xi \mapsto \xi_X$ gives an isomorphism $\operatorname{Consv}^\phi(S) \cong \ker(\partial_{\mathcal{X}} \colon C^0_{\mathrm{unif}}(S^X) \to Z^1_{\mathrm{unif}}(S^X))$.
   - **Resolution & Lean counterexample**: Every finite connected multigraph satisfies Definition `\label{def: locale}`. On a finite vertex set $X$, $C^0_{\mathrm{unif}}(S^X)$ equals all of $C^0(S^X_*)$, so $\ker \partial_{\mathcal{X}}$ contains non-additive functions of the total conserved quantity outside the image of $\xi \mapsto \xi_X$. In `Papers/arxiv_2208_14917/UniformForms.lean`, `Papers.arxiv_2208_14917.exists_finiteLocale_ker_uniformDiffZero_ne_conserved` exhibits $f(\eta) = \mathbf{1}_{\eta(0) = 1 \wedge \eta(1) = 1}$ on `twoVertexLocale` with `simpleExclusion`. Adding `[Infinite X.V]` (automatic for every `CrystalLattice` via `CrystalLattice.infinite_V`) yields `Papers.arxiv_2208_14917.conservedEquivKerUniformDiffZero`.

2. **Definition 3.5 (`\label{def: pairing}`, `_LocalCrystalv1.0.tex:1129-1150`) — Order-dependence of the separated local pairing in dimension $1$**:
   - **Source statement (`arXiv:2208.14917v1`, `_LocalCrystalv1.0.tex:1129-1150`)**: For $f \in C(S^X_*)$ with $\partial_{\mathcal{X}} f \in C^1_R(S^X)$ on an essentially Euclidean crystal lattice $\mathcal{X}$, defines $h_f(\alpha, \beta) \coloneqq h_f^{D_1, D_2}(\alpha, \beta)$ for an arbitrary separated pair $(D_1, D_2) \in \mathscr{B}^k_R$, claiming independence via a chain $(D_1, D_2) \leftrightarrow (D_1, D_2'') \leftrightarrow (D_1', D_2'') \leftrightarrow (D_1', D_2')$ built by placing $D_2'' \subset X \setminus (\mathscr{B}(D_1, R) \cup \mathscr{B}(D_1', R))$.
   - **Resolution & Lean counterexample**: When $\dim \mathcal{X} = 1$, removing $\mathscr{B}(D_1, R)$ disconnects $X$ into left and right rays, so moving $D_2$ past $D_1$ requires permuting their left-to-right order and $h_f^{D_1, D_2}(\alpha, \beta)$ need not be symmetric. In `Papers/arxiv_2208_14917/PairingCounterexample.lean`, `Papers.arxiv_2208_14917.exists_dim_one_localPairing_ne` exhibits `asymPairFn` on `euclideanCrystalLattice 1` with `multiSpeciesExclusion 2` (`base = 0 : Fin 3`), showing $\partial_{\mathcal{X}}(\mathrm{asymPairFn}) \in C^1_1(S^X)$ (`isRUniformForm_one_asymPairFn`) while `localPairing` returns $+1$ on $(B(0, 0), B(10, 0))$ and $-1$ on $(B(10, 0), B(0, 0))$. Defining `globalPairing` via a left-to-right ordered separated pair ($n_1(D_1) + R < n_1(D_2)$ when $\dim \mathcal{X} = 1$, and any separated pair when $\dim \mathcal{X} > 1$) makes `globalPairing` well-defined in all dimensions $\ge 1$ (`globalPairing_eq_localPairing_of_ordered` and `isAdditiveTwoCocycle_globalPairing` in `Papers/arxiv_2208_14917/GlobalPairing.lean`).

3. **Example 2.7(ii) and Lemma 3.11 (`_LocalCrystalv1.0.tex:508-515`, `\label{lem: maximal2}` at `_LocalCrystalv1.0.tex:1425-1450`) — Maximal abelian covering requires positive Betti rank ($d > 0$)**:
   - **Source statement (`arXiv:2208.14917v1`, `_LocalCrystalv1.0.tex:508-515`, `1425-1437`)**: States that for *any* connected crystal $\mathcal{X}_0 = (X_0, E_0)$, its maximal abelian covering $\mathcal{X}^{\mathrm{ab}}$ is a crystal lattice (hence essentially Euclidean in Lemma `\label{lem: maximal2}`) for the action of $G = \pi_1^{\mathrm{ab}}(\mathcal{X}_0)$.
   - **Resolution & Lean counterexample**: By Definition 2.6(ii) (`_LocalCrystalv1.0.tex:480-484`), a crystal lattice requires $\operatorname{rank} G > 0$. If $\mathcal{X}_0$ is a finite tree, its first Betti rank is $d = 1 - |X_0| + \frac{1}{2}|E_0| = 0$, so $\pi_1^{\mathrm{ab}}(\mathcal{X}_0)$ is trivial and $\mathcal{X}^{\mathrm{ab}} \cong \mathcal{X}_0$ is finite. In `Papers/arxiv_2208_14917/MaximalAbelian.lean`, `Papers.arxiv_2208_14917.isEmpty_crystalLattice_p2SeedCrystal` proves that on the connected $2$-vertex tree crystal `p2SeedCrystal`, `maximalAbelianCover` is finite (`isFinite_maximalAbelianCover_p2SeedCrystal`) and admits no `CrystalLattice` structure. Requiring positive first Betti rank `0 < Module.finrank ℤ (Additive (CrystalPi1Ab X₀ ...))` (equivalently `2 * Nat.card X₀.V < 2 + Nat.card X₀.E`) yields `maximalAbelianCrystalLattice` (`Papers/arxiv_2208_14917/MaximalAbelian.lean`) and `isEssentiallyEuclidean_maximalAbelianCrystalLattice` (`Papers/arxiv_2208_14917/CrystalExamples.lean`).

## Module Inventory

| Module | Paper Sections & Labels | Summary |
| :--- | :--- | :--- |
| [Multigraph.lean](Papers/arxiv_2208_14917/Multigraph.lean) | §2.1 | Symmetric multigraphs, Serre graph bridges, paths, graph distances/balls, locales |
| [CrystalLattice.lean](Papers/arxiv_2208_14917/CrystalLattice.lean) | §2.1 | Coverings, quotients, crystals, `CrystalLattice`, `dim`, Euclidean lattice `ℤᵈ` |
| [MaximalAbelian.lean](Papers/arxiv_2208_14917/MaximalAbelian.lean) | §2.1 Ex. 2.7(ii)–(iii) | `CrystalPi1Ab`, Betti rank formula, `maximalAbelianCover`, `P₂` counterexample |
| [ConfigSpace.lean](Papers/arxiv_2208_14917/ConfigSpace.lean) | §2.2 (`\label{ref: choice}`–§2.2) | Interactions, `PointedConfig`, cluster expansion, `UniformFn`, `ConservedSubspace`, exclusion models |
| [UniformForms.lean](Papers/arxiv_2208_14917/UniformForms.lean) | §2.3 (`\label{lem: exact}`–`\label{prop: pairing}`) | 1-forms, `∂_X`, path integrals, `UniformForm`, `ClosedUniformForm`, `\label{thm: old}` (+ finite counterexample), `\label{lem: dependence}` |
| [BlockCoord.lean](Papers/arxiv_2208_14917/BlockCoord.lean) | §3.1, §3.3 | Covering path lifting, `BlockCoordinate`, `blockDist`, essentially Euclidean criterion |
| [PairingIndependence.lean](Papers/arxiv_2208_14917/PairingIndependence.lean) | §3.1 | Complement connectivity and independence of separated local pairings |
| [GlobalPairing.lean](Papers/arxiv_2208_14917/GlobalPairing.lean) | §3.1 | Well-defined global pairing `h_f` on `conservedImageMonoid` and 2-cocycle identity |
| [PairingCounterexample.lean](Papers/arxiv_2208_14917/PairingCounterexample.lean) | §3.1 | Dimension-1 order-dependence counterexample `exists_dim_one_localPairing_ne` on `ℤ¹` |
| [UniformityCriterion.lean](Papers/arxiv_2208_14917/UniformityCriterion.lean) | §3.2 (`\label{prop: criterion}`–`\label{prop: wow}`), §4.2 | Criterion for uniform locality and surjectivity of `∂_X` for essentially Euclidean lattices |
| [CrystalExamples.lean](Papers/arxiv_2208_14917/CrystalExamples.lean) | §3.3 | Maximal abelian covering EE theorem, hexagonal, triangular, and `ℤᵈₙ` examples |
| [CocycleSplitting.lean](Papers/arxiv_2208_14917/CocycleSplitting.lean) | §4.2 | Monoid 2-cocycle splitting for symmetric cocycles and `ℕ`/`ℤ` monoids |
| [LocaleComparison.lean](Papers/arxiv_2208_14917/LocaleComparison.lean) | §4.1–§4.2 | FG abelian `FreePartSplitting`, locale equivalence, edge-disjoint union, EE equivalent lattice |
| [LocaleEquivalence.lean](Papers/arxiv_2208_14917/LocaleEquivalence.lean) | §4.2 | Invariance of `C_unif`/`C⁰_unif`/`Z¹_unif` under equivalence (commuting with `∂_X`) and surjectivity of `∂_X` |
| [ShiftInvariance.lean](Papers/arxiv_2208_14917/ShiftInvariance.lean) | §4.1, §4.3 | `G`-actions, `𝒞`, `ℰ`, shift-weights `𝔄^j_ξ`, `∂_X 𝒱 ≅ ⊕ Consv`, `ℰ ⊓ ∂_X 𝒱 = ⊥` |
| [MainTheorem.lean](Papers/arxiv_2208_14917/MainTheorem.lean) | §4.1, §4.3 (`\label{thm: main}`, Remark 4.14) | `𝒞 = ℰ ⊔ ∂_X 𝒱`, split exact sequence, and Euclidean/hexagonal non-vacuity |
| [../arxiv-2208.14917.lean](Papers/arxiv_2208_14917/) | Top-level import | Root entry module exporting all 16 paper modules |

## Verification

Build and check all modules under standard Lean axioms via:
```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2208_14917'
lake exe axioms --module 'Papers.arxiv_2208_14917'
```
