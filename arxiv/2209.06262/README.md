# Unifying Causal Inference and Reinforcement Learning using Higher-Order Category Theory

Lean 4 formalization of Sridhar Mahadevan, *"Unifying Causal Inference and Reinforcement Learning using Higher-Order Category Theory"*, `arXiv:2209.06262v1`.

## Formalization Notes

All citations below refer to the compiled body of `uci.tex` (`arXiv:2209.06262v1`).

### 1. Formula for Elementary Codegeneracy Maps (`uci.tex`, Section 2, lines 281–288)

- **Compiled source statement**: In Section 2 of `uci.tex` (`arXiv:2209.06262v1`, lines 281–288), the map $\sigma_j : [n+1] \to [n]$ is printed as
  $$\sigma_j(k) = \begin{cases} j & \text{for } 0 \le k \le j, \\ k - 1 & \text{for } j < k \le n + 1. \end{cases}$$
- **Note**: Because the first branch evaluates to $j$ rather than $k$, the printed map is constant on $\{0, \dots, j\}$ instead of acting as the identity there; for $j \ge 1$ it fails to be surjective (omitting $0, \dots, j-1$) and fails the simplicial retraction identity $\sigma_j \circ \delta_j = 1_{[n]}$.
- **Counterexample (`SimplicialFoundations.lean`)**: `Papers.arxiv_2209_06262.printedSigma_not_surjective_and_retraction_fails` defines `printedSigma` matching the displayed formula and proves for $n = 1, j = 1$ that `printedSigma 1 1` is not surjective (`0 ∉ Set.range (printedSigma 1 1)`) and violates $\sigma_1(\delta_1(0)) = 0$.
- **Amended formalization**: `SimplicialFoundations.lean` proves the standard piecewise formulas `simplexSigma_apply_le` ($\sigma_j(k) = k$ for $k \le j$), `simplexSigma_apply_gt` ($\sigma_j(k) = k - 1$ for $k > j$), and `simplexSigma_val` on Mathlib's `SimplexCategory.σ`.

### 2. Cosimplicial Identity for $\sigma_j \circ \delta_i$ (`uci.tex`, Section 2, lines 295–302)

- **Compiled source statement**: In Section 2 of `uci.tex` (`arXiv:2209.06262v1`, lines 295–302), the composite $\sigma_j \circ \delta_i$ is printed as
  $$\sigma_j \circ \delta_i = \begin{cases} \sigma_i \circ \sigma_{j+1} & \text{for } i < j, \\ 1_{[n]} & \text{for } i = j, j+1, \\ \sigma_{i-1} \circ \sigma_j & \text{for } i > j + 1. \end{cases}$$
- **Note**: In the $i < j$ and $i > j + 1$ branches, the right-hand sides print composites of two codegeneracy maps ($\sigma_i \circ \sigma_{j+1}$ and $\sigma_{i-1} \circ \sigma_j$), whereas a composite $\sigma_j \circ \delta_i$ is neither surjective nor of domain $[n+2]$; the standard cosimplicial identities express $\sigma_j \circ \delta_i$ as $\delta_i \circ \sigma_{j-1}$ (for $i < j$) and $\delta_{i-1} \circ \sigma_j$ (for $i > j + 1$).
- **Counterexample (`SimplicialFoundations.lean`)**: `Papers.arxiv_2209_06262.cosimplicial_sigma_delta_lt_ne_sigma_sigma` proves both concretely on $[1]$ and $[2]$ and uniformly for all $n, i, j$ that `¬ Epi (SimplexCategory.δ i ≫ SimplexCategory.σ j)` whenever $i < j$ or $j + 1 < i$, whereas every composite `SimplexCategory.σ a ≫ SimplexCategory.σ b` is an epimorphism (`Epi`).
- **Amended formalization**: `cosimplicial_delta_comp_sigma_lt` and `cosimplicial_delta_comp_sigma_gt` (together with `δ_comp_σ_of_le`, `δ_comp_σ_self`, `δ_comp_σ_succ`, and `δ_comp_σ_of_gt`) formalize the standard cosimplicial identities in `SimplexCategory`.

### 3. Variance of the Nerve Functor (`uci.tex`, Section 2.1, Definition 1 and line 360)

- **Compiled source statement**: In Section 2.1 of `uci.tex` (`arXiv:2209.06262v1`, Definition 1 at line 308 and line 360), the nerve $N_\bullet(\mathcal{C})$ is described as a covariant functor $\Delta \to \mathbf{Set}$ assigning $N_n(\sigma_j) = d_j : N_{n+1}(\mathcal{C}) \to N_n(\mathcal{C})$ and $N_n(\delta_i) = s_i : N_{n-1}(\mathcal{C}) \to N_n(\mathcal{C})$ (with the terminology "face" and "degeneracy" for $\sigma_j$ and $\delta_i$ also swapped relative to standard conventions).
- **Note**: Precomposition of functors $[n] \to \mathcal{C}$ along morphisms $[m] \to [n]$ in $\Delta$ is contravariant ($\Delta^{\mathrm{op}} \to \mathbf{Set}$), with face maps $d_j$ induced by coface maps $\delta_j$ and degeneracy maps $s_i$ induced by codegeneracy maps $\sigma_i$. Assigning $\sigma_j \mapsto d_j$ and $\delta_i \mapsto s_i$ covariantly violates functoriality on $\Delta$.
- **Counterexample (`SimplicialFoundations.lean`)**: `Papers.arxiv_2209_06262.nerve_not_covariant_via_d_s` proves that in `SimplexCategory`, `δ 0 ≫ σ 1 = σ 0 ≫ δ 0` as morphisms `⦋1⦌ ⟶ ⦋1⦌`, yet evaluating the nerve face and degeneracy maps in the covariant order on the non-identity $1$-simplex `0 ⟶ 1` of `nerve (Fin 2)` gives `d₁ (s₀ x) ≠ s₀ (d₀ x)`.
- **Amended formalization**: `SimplicialFoundations.lean` formalizes the standard contravariant `CategoryTheory.nerve C : SSet` together with explicit formulas for `(nerve C).δ i` and `(nerve C).σ i` in `nerve_d0`, `nerve_dn`, `nerve_di`, and `nerve_si`.

## Source & Attribution

- **Title**: *Unifying Causal Inference and Reinforcement Learning using Higher-Order Category Theory*
- **Author(s)**: Sridhar Mahadevan
- **Copyright**: Copyright © 2022 Sridhar Mahadevan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.06262 (`arXiv:2209.06262v1`); arXiv cs.AI (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Coverage**: Formalizes all mathematical definitions, theorems, and examples across Sections 2, 3, 4, and 5 of `uci.tex` (`arXiv:2209.06262v1`), including the companion figure constructions (simplicial factorization diagram, PSR system dynamics matrix and `[0, 1]`-enriched test-extension category, COVID-19 intervention category, and 3-variable imset lattices and Markov equivalence graphs).
- **Formalization notes**: Three formula/variance discrepancies identified in Section 2 of `uci.tex` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`uci.tex`) | Module | Formalized Content |
|:--- |:--- |:--- |
| Sections 2 & 2.1 (Simplicial Objects, Nerve, Adjunction) | [`SimplicialFoundations.lean`](Papers/arxiv_2209_06262/SimplicialFoundations.lean) | Elementary coface/codegeneracy formulas (`SimplexCategory.δ`, `SimplexCategory.σ`), repaired cosimplicial identities and Section 2 counterexamples, epi-mono factorizations (`IsFaceComposite`, `IsDegeneracyComposite`), representables, Yoneda simplex identification (`simplexEquivMapFromStdSimplex`), adjoints, full faithfulness of `nerveFunctor`, lossiness of `hoFunctor` (`hoFunctor_lossy_boundary_three`), nerve face/degeneracy actions, and degeneracy criterion. |
| Sections 3.1–3.3 (Horns, Fibrations, Quasicategories) | [`SimplicialFoundations.lean`](Papers/arxiv_2209_06262/SimplicialFoundations.lean) | Subcomplex closure, boundaries, horns, lifting properties (characterizing surjectivity/injectivity and retract stability), Kan fibrations, Kan complexes, simplicial homotopies, universe-polymorphic quasicategories (`quasicategory_of_kanComplex`, `quasicategory_of_propertyC`), Property K, Property C (`IsStrictSegal`), and separating witnesses (`Δ[1]`, `Λ[2, 1]`, `∂Δ[2]`, `singReal`). |
| Section 4.1 (UDM Category of MDPs) | [`UniversalMDP.lean`](Papers/arxiv_2209_06262/UniversalMDP.lean) | `FiniteMDP`, `FinMDP`, surjective stochastic-substitution and reward-preserving homomorphisms (`MDPHom`), categorical instances (`instCategoryFiniteMDP`, `instSmallCategoryFinMDP`), Bellman operator and optimal value pullback (`optValue_comp_mdpHom`), a non-injective 3-state, 2-action quotient witness (`exampleMDPHom`), and a proper admissible-action subset witness (`exampleProperAdmMDP`). |
| Sections 4.2–4.4 (UDM Category of PSRs, Predictive Horns, Singular Homology) | [`UniversalRL.lean`](Papers/arxiv_2209_06262/UniversalRL.lean) | `FinitePSR`, `SmallPSR`, coupled core-test linear prediction (`HasLinearPrediction`), `sysDynMatrix`, surjective PSR homomorphisms (`PSRHom`), concrete linear PSR quotient (`examplePSR3 ↠ examplePSR2`), test-extension category `PSRTestCat P` with multiplicative conditional probabilities and `[0, 1]`-enriched symmetric monoidal poset category (`psrTestEnrichedCat`, `psrTestEnrichedCategory`), `PredictiveHorn`, outer-horn non-fillability (`not_kanComplex_psrTestNerve_examplePSR3`), Universal PSR theorem (`universal_psr_theorem`), quasicategory structure on `nerve`, classifying spaces, and singular homology (`psrSingularChainComplex`, contractibility of `|nerve (PSRTestCat P)|`, nontrivial degree-zero homology of `|nerve SmallPSR|`). |
| Sections 5–5.5 (Universal Causal Model, Causal Horns, Separoids, Imsets, Homology) | [`UniversalCausal.lean`](Papers/arxiv_2209_06262/UniversalCausal.lean) | `UniversalCausalFramework` (with coupled `constructFunctor`) instantiated on COVID-19 (`covidUniversalCausal`) and simplicial/singular-homology (`simplicialUniversalCausal`) models; `CausalHorn`, unique 3-simplex `Λ[3, 2]` filler (`existsUnique_threeSimplexCausalFiller`), and 3-variable collider outer-horn `Λ[2, 2]` fillability contrast (`not_exists_filler_outerHorn₂₂_colliderThreeDigraph` vs. `exists_filler_outerHorn₂₂_completeThreeDigraph`); `IsSeparoid` and `IsStrongSeparoid` bridged to semi-graphoids, graphoids, `SimpleGraph.Separates`, and `Digraph.IsDSeparated` (plus strictness of `P6`); `Imset`, `StructuralImset`, `dagStandardImset`, zero-sum conservation, and all 3-variable DAG equivalence/d-separation proofs (including collider marginal independence and conditioning dependence); causal nerve adjunction, classifying space, and singular homology of the 8-element discrete 3-variable subset lattice (`imsetLatticeSpace`). |
