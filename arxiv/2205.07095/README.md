# Virial Expansions for Correlation Functions in Canonical Ensemble (`arXiv:2205.07095v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. L. Rebenko, *Virial Expansions for Correlation Functions in Canonical Ensemble* (`arXiv:2205.07095v1`), formalizing all definitions, lemmas, propositions, remarks, and recurrence equations in `main.tex` (compiled lines 87–811).

## Formalization Notes

The items below record mathematical discrepancies found strictly inside the compiled source `main.tex` (`arXiv:2205.07095v1`, lines 87–811). Each entry cites the exact compiled location, summarizes the mathematical issue, references a compiling Lean counterexample on genuine `EuclideanSpace ℝ (Fin 1)` carriers satisfying all standing assumptions of the paper, and points to the amended theorem.

### 1. Stability peeling lower bound: `-B` vs. `-2B` (`\label{St}`, `main.tex:377–379`)

- **Compiled source (`arXiv:2205.07095v1`, `main.tex:375–379`)**: Under Condition **(A)** stability `U(γ) ≥ -B |γ|` with `B ≥ 0` (`\label{stU}`, `main.tex:328–330`), the text asserts that in any finite configuration `η = {x₁, ..., xₘ}` one can choose `x₁ ∈ η` satisfying `W(x₁; η \ {x₁}) ≥ -B`.
- **Note**: Stability `U(η) ≥ -B |η|` implies `∑_{x ∈ η} W(x; η \ {x}) = 2 U(η) ≥ -2B |η|`, which guarantees a vertex `x₁ ∈ η` with `W(x₁; η \ {x₁}) ≥ -2B` (Ruelle's bound, `Ru69` Prop. 3.2.2), but not `≥ -B`.
- **Compiling counterexample (`Papers/arxiv_2205_07095/ErrataExamples.lean`)**:
  - `erratumStPotential`: the radial pair potential `φ(0) = +∞`, `φ(r) = cos(r) exp(-r² / 100)` (`r > 0`) on `EuclideanSpace ℝ (Fin 1)` with Lebesgue `volume`.
  - It satisfies all standing assumptions (`erratumStRadial_zero`, `isSymmetricPotential_erratumStPotential`, `isStablePotential_erratumStPotential` with `B = 1 / 2` proved via Bochner positivity of its Gaussian-modulated cosine kernel, and `isRegularPotential_erratumStPotential` for every `β : ℝ`).
  - `not_exists_peeling_point_ge_neg_B`: for `η = {0, 3}` (`|η| = 2`), every `x ∈ η` has `W(x; η \ {x}) = cos(3) exp(-9 / 100) < -1 / 2 = -B`, while `∃ x ∈ η, W(x; η \ {x}) ≥ -2B = -1` holds.
- **Formalized statement**: `exists_peeling_point_ge_neg_two_mul` (`Papers/arxiv_2205_07095/CanonicalEnsemble.lean`) proves `∃ x₁ ∈ η, ((-2 * B : ℝ) : WithTop ℝ) ≤ crossEnergy Φ {x₁} (η.erase x₁)`.

### 2. Bounded-domain 1-point correlation & cutoff index (`\label{corfCA-2}`, `main.tex:344, 428–431, 436`)

- **Compiled source (`arXiv:2205.07095v1`, `main.tex:338–359, 427–437`)**:
  1. For a finite system of `N` interacting particles in a bounded measurable volume `Λ` (without periodic boundary conditions), `\label{corfCA-2}` (`main.tex:344`) sets `ρ_Λ^{(N)}({x₁}) := ϱ = N / V` (`V = σ(Λ)`) for `|η| = 1`, and `\label{I-1}` (`main.tex:428–431`) asserts `ρ_Λ^{(N)}({x₁}) = N / V = a_N^Λ ∫_{Γ_Λ} K(x₁; ξ) ρ_Λ^{(N-1)}(ξ) dλ_σ(ξ)`.
  2. `\label{I-2-3}` (`main.tex:435–436`) writes `ρ_Λ^{(N)}(η) = 0` if `|η| ≥ N`, whereas `\label{corfCA-2}` (`line 345`) writes `0` at `|η| > N` and `\label{corfCA-3}` (`lines 348–351`) defines `ρ_Λ^{(N)}(η)` for `2 ≤ m ≤ N` as `(1 / Z_Λ(β, N)) e^{-β U(η)}` when `m = N`.
- **Note**:
  1. On a bounded volume `Λ` with free/vacuum boundary conditions and a non-zero interaction `Φ`, the true canonical 1-point density `ρ_Λ^{(N)}({x₁})` depends on the position `x₁ ∈ Λ` and is not identically `N / V`; likewise the integral RHS of `\label{I-1}` varies with `x₁` even when `ρ_Λ^{(1)}({y}) = 1 / V` is substituted from `\label{corfCA-2}`. Constant 1-point density `N / V` holds for the ideal gas (`Φ = 0`) and in the periodic or thermodynamic limit.
  2. At `|η| = N`, the canonical formula `\label{corfCA-3}` evaluates to `(1 / Z_Λ(β, N)) e^{-β U(η)}`, which is strictly positive whenever `U(η) < +∞`; vanishing occurs for `|η| > N` (and inside `\label{corfCA123}` when the shifted argument `η^{(\hat{x}_1)} ∪ ξ` has cardinality `≥ N`, i.e. `> N - 1`).
- **Compiling counterexamples (`Papers/arxiv_2205_07095/ErrataExamples.lean`)**:
  - On `Λ₃ = [0, 3] ⊂ ℝ¹` (`volume.real Λ₃ = 3`) with unit hard-core interaction `Φ = hardCorePotential 1 1` and `N = 2`:
    - `canonicalPartitionFun_hardCore_Icc_one` (`Z = 3`), `canonicalPartitionFun_hardCore_Icc_two` (`Z = 2`), and `canonicalActivityRatio_hardCore_Icc_two` (`a₂ = 3 / 2`).
    - `canonicalCorrelation_hardCore_Icc_two_boundary` (`ρ_{[0,3]}^{(2)}({0}) = 1 ≠ 2 / 3`) and `canonicalCorrelation_hardCore_Icc_two_midpoint` (`ρ_{[0,3]}^{(2)}({3 / 2}) = 1 / 2 ≠ 2 / 3`).
    - `canonicalKS_one_point_literal_rhs_hardCore_Icc_two`: directly evaluating the RHS of `\label{I-1}` with `ρ_{[0,3]}^{(1)}({y}) = 1 / 3` gives `1 ≠ 2 / 3` at `x₁ = 0` and `1 / 2 ≠ 2 / 3` at `x₁ = 3 / 2`.
    - `canonicalCorrelation_hardCore_Icc_two_pair_pos`: at `|η| = N = 2` (`η = {0, 2}`), `ρ_{[0,3]}^{(2)}({0, 2}) = 1 / 2 ≠ 0`.
- **Amended theorems (`Papers/arxiv_2205_07095/CanonicalEnsemble.lean`)**: `canonicalCorrelation` uniformly uses `\label{corfCA-3}` for all `|η| ≤ N`, `canonicalCorrelation_singleton_zero_potential` proves `ρ_Λ^{(N)}({x₁}) = N / V` for `Φ = 0`, `canonicalCorrelation_kirkwoodSalsburg` holds uniformly for `1 ≤ |η| ≤ N`, and `canonicalCorrelation_of_card_gt` proves vanishing for `|η| > N`.

### 3. Rooted 2-connected virial diagram conditions (Remark 2 `\label{graph}` & Proposition 4.2 `\label{dens}`, `main.tex:599–629`)

- **Compiled source (`arXiv:2205.07095v1`, `main.tex:599–629`)**: Remark 2 characterizes `G ∈ D(η; γ)` as graphs with vertex set `η ∪ γ`, no `η–η` edges, every `y ∈ γ` having degree at least `2`, and connected components containing vertices of `γ` being 2-connected (`2-connected graphs with respect to configuration γ`), allowing vertices of `η` to have degree `0`. Proposition 4.2 expresses the virial kernel `T(η | γ)` as the sum over `D(η; γ)`.
- **Note**: Two additional root conditions (present in Jansen's [Ja21] definition `D(W; B)`, cited at `main.tex:605`) are omitted from the literal wording of Remark 2:
  1. **Single-root exclusion (`|η| = 1`, `γ ≠ ∅`)**: When `|η| = 1` and `|γ| ≥ 2`, the complete graph `K_{1+|γ|}` on `η ∪ γ` (for example `K₃` on `{x₁, y₁, y₂}`) has no `η–η` edges, is 2-connected, and gives every `y ∈ γ` degree `≥ 2`, yet Proposition 4.1 (`main.tex:588`) shows `T({x₁} | γ) = 0` for all `γ ≠ ∅`.
  2. **Root-clique biconnectivity (`|η| ≥ 2`)**: Requiring only that `γ`-components of `G` are 2-connected admits graphs where `γ` attaches to a proper subset of `η` (for example, a triangle on `{x₁, y₁, y₂}` with isolated `x₂`), leaving `x₁` as a cut vertex even after joining all root vertices `η` by a clique `rootClique η γ`. Such diagrams cancel in the recurrence and must be excluded.
- **Compiling counterexamples (`Papers/arxiv_2205_07095/ErrataExamples.lean`)**:
  - `erratumRemark2_singleton_triangle`: on `ℝ¹` with `Φ = hardCorePotential 1 10`, `η = {0}`, `γ = {2, 4}`, the complete graph `G = ⊤` (`K₃`) satisfies every literal condition of Remark 2 and has `diagramWeight Φ 1 G = -1 ≠ 0`, whereas `¬ IsVirialDiagram η γ G` and `virialGraphKernel Φ 1 1 η γ = 0`.
  - `erratumRemark2_cutVertex_root`: on `ℝ¹` with `Φ = hardCorePotential 1 10`, `η = {0, 6}`, `γ = {2, 4}`, the graph `G` with edges on `{0, 2, 4}` and isolated root `6` has no `η–η` edges, degree `2` at both `y ∈ γ`, and a biconnected `γ`-component `{0, 2, 4}` with `diagramWeight Φ 1 G = -1 ≠ 0`, yet `0` is a cut vertex of `G ⊔ rootClique η γ`, so `¬ (G ⊔ rootClique η γ).IsBiconnected` and `¬ IsVirialDiagram η γ G`.
- **Amended definitions and theorems (`Papers/arxiv_2205_07095/BiconnectedDiagrams.lean`)**: `IsVirialDiagram` and `isVirialDiagram_iff_isBiconnected_sup_rootClique` establish that for disjoint `η` and nonempty `γ`, `IsVirialDiagram η γ G ↔ (no η–η edges) ∧ 2 ≤ η.card ∧ (G ⊔ rootClique η γ).IsBiconnected`, under which Proposition 4.2 (`virialGraphKernel_recurrence`) holds verbatim.

## Source & Attribution

- **Title**: *Virial Expansions for Correlation Functions in Canonical Ensemble*
- **Author(s)**: A. L. Rebenko
- **Copyright**: Copyright © 2022 A. L. Rebenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.07095 (`arXiv:2205.07095v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytic hypotheses**: Matching the `L¹` hypothesis of Lemma 2.1 and the normalization `a(ϱ) = 1 / Q̃(ρ)` in `\label{ratioPF1}`, `virialAnsatz_one_satisfies_canonicalKS` and `virialAnsatz_virialGraphKernel_satisfies_canonicalKS` take explicit sectorwise `Integrable`/`Summable` hypotheses and non-vanishing / position-independence assumptions on `canonicalNormQ` at `j ≡ 1`. These assumptions are verified unconditionally for the ideal gas (`Φ = 0`) on `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) in `satisfiesCanonicalKS_virialGraphKernel_zero`.
- **Statement discrepancies and repairs**: Three compiled-source discrepancies (the stability peeling constant at `\label{St}`, bounded-domain 1-point correlation constancy and cutoff index at `\label{corfCA-2}` / `\label{I-1}` / `\label{I-2-3}`, and the missing root-clique and singleton biconnectedness conditions in Remark 2 / Proposition 4.2) are documented in `## Formalization Notes` with compiling Euclidean counterexamples and amended statements in `Papers/arxiv_2205_07095/ErrataExamples.lean`.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 2.1 (`lines 205–268`) | `LebesguePoisson.lean` | `lebesguePoissonIntegral`, `windowLebesguePoissonIntegral`, `lebesguePoissonIntegral_minlos` (Lemma 2.1), `ae_injective_pi`, `ae_disjoint_image_univ`, `ofFinset_window_eq_self` |
| Section 2.2 (`lines 272–306`) | `LebesguePoisson.lean` | `expProduct`, `generatingFunctional`, `ruelleOne`, `ruelleMul` (`_comm`, `_assoc`), `generatingFunctional_mul`, `generatingFunctional_mul_of_integrable`, unit-cube Euclidean witnesses |
| Section 3.1 (`lines 311–335`) | `CanonicalEnsemble.lean` | `boltzmannExp`, `radialPotential`, `IsSymmetricPotential`, `crossEnergy`, `configEnergy`, `IsStablePotential`, `exists_peeling_point_ge_neg_two_mul`, `IsRegularPotential` |
| Section 3.2 (`lines 336–458`) | `CanonicalEnsemble.lean` | `mayerK`, `boltzmannExp_crossEnergy_singleton_eq_sum_mayerK`, `canonicalPartitionFun`, `canonicalCorrelation`, `canonicalActivityRatio`, `canonicalCorrelation_kirkwoodSalsburg`, `canonicalNormQ`, `SatisfiesCanonicalKS`, `hardCorePotential` witnesses |
| Section 4.1 (`lines 469–563`) | `VirialRecurrence.lean` | `virialAnsatz`, `virialNormPsi1`, `canonicalNormQ_virialAnsatz`, `virialLHS_eq_generatingFunctional`, `virialRHS_eq_generatingFunctional`, `virialAnsatz_satisfies_limeq1`, `SatisfiesVirialRecurrence`, `virialConvolution_iff_recurrence`, `virialAnsatz_one_satisfies_canonicalKS`, `eq_of_satisfiesVirialRecurrence`, `virialKernel` |
| Section 4.2, forests & Prop. 4.1 (`lines 565–593`) | `VirialRecurrence.lean` | `virialForestCount`, `linearForestCount`, `linearForestCount_eq_pow`, `linearForestCount_le_virialForestCount`, `virial_singleton_singleton_eq_zero`, `T_singleton_empty`, `T_singleton_of_nonempty`, `virialAnsatz_one_singleton`, `T_empty_right` |
| Section 4.2, Remarks 2–3 & Prop. 4.2 (`lines 594–629`) | `BiconnectedDiagrams.lean` | `symMayerEdge`, `diagramWeight`, `rootClique`, `IsVirialDiagram`, `virialDiagrams`, `isVirialDiagram_iff_isBiconnected_sup_rootClique`, `IsVirialDiagram.two_le_degree_of_mem_right`, `virialGraphKernel`, `virialGraphKernel_recurrence`, `virialGraphKernel_two_one`, `card_virialDiagrams_two_two` |
| Section 4.2, integrated kernels (`lines 630–656`) | `VirialRecurrence.lean` | `integratedVirialKernel`, `virialAnsatz_one_eq_tsum_integratedVirialKernel`, `integratedVirialKernel_recurrence` |
| Synthesis, Euclidean instantiations & formalization notes disproofs | `ErrataExamples.lean` | `satisfiesVirialRecurrence_virialGraphKernel`, `eq_virialGraphKernel_of_satisfiesVirialRecurrence`, `virialAnsatz_virialGraphKernel_satisfies_canonicalKS`, `satisfiesCanonicalKS_virialGraphKernel_zero`, `virialGraphKernel_hardCore_two_one`, and compiling counterexamples for Items 1–3 of `## Formalization Notes` |

## Canonical Upstream Carriers Reused

- Finite configurations on metric/topological spaces: `ProbabilityTheory.PointConfig` and `ProbabilityTheory.PointConfig.ofFinset` (`PaperLib.Probability.PointProcess.EuclideanPointConfig`).
- Particle spaces and Lebesgue volume: `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`) with `MeasureTheory.volume` and `NullSingletonClass`.
- Graph biconnectivity and cut vertices: `SimpleGraph` (`Mathlib.Combinatorics.SimpleGraph.Basic`), `SimpleGraph.IsCutVertex` (`TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex`), and `SimpleGraph.IsBiconnected` (`PaperLib.Combinatorics.GraphMinor.PumpkinBlock`).
