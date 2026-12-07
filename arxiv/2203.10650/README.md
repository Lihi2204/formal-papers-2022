# Inverse Spectral Problem for Compact Self-Adjoint Hankel Operators (`arXiv:2203.10650v6`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhehui Liang and Sergei Treil, *"A dynamical system approach to the inverse spectral problem for Hankel operators: a model case"* (`arXiv:2203.10650v6`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference: `main.tex` (`arXiv:2203.10650v6`, Zhehui Liang and Sergei Treil, *A dynamical system approach to the inverse spectral problem for Hankel operators: a model case*).

None.

## Source & Attribution

- **Title**: *A Dynamical System Approach to the Inverse Spectral Problem for Hankel Operators: A Model Case*
- **Author(s)**: Zhehui Liang, Sergei Treil
- **Copyright**: Copyright © 2022 Zhehui Liang, Sergei Treil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10650 (`arXiv:2203.10650`, version `arXiv:2203.10650v6`, 2022-03-20); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, intermediate lemmas, propositions, theorems, and remarks from `main.tex` (ending at `\end{document}` on line 2119) are formalized in `Papers/arxiv_2203_10650/` strictly inside `namespace Papers.arxiv_2203_10650`, with zero `sorry`s and solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external axiomatized theorems or open-conjecture hypotheses are introduced.

All Hilbert space operators act on canonical types from `Mathlib`, `TauCeti`, and `PaperLib` (`lp (fun _ : ℕ ↦ ℂ) 2`, `forwardShift` / `backwardShift`, `lp.diagonalCLM`, `posSqrt`, `polarFactor`, and `IsCompactOperator`). Because Section 1 indexes eigenvalues from `n = 1` whereas Lean `ℕ` starts at `0`, sequences `(lam, μ)` in the formalization are `0`-indexed (`IsIntertwiningPair`), which is equivalent by index shift and preserves every inequality and trivial-kernel series.

## Module Map

Root exporter: `Papers/arxiv_2203_10650.lean` (`Papers.arxiv_2203_10650`).

1. **`Papers/arxiv_2203_10650/Basic.lean`**: Standard basis `stdBasisVec`, shift identities (`forwardShift`, `backwardShift`), `IsHankel` characterization (`Γ S = S* Γ`), shift defect `Γ^2 - (Γ S)^2 = u u*`, and Douglas contraction `douglasSigmaAdj` (`Σ*`) / `douglasSigma`.
2. **`Papers/arxiv_2203_10650/SpectralDefs.lean`**: `IsAsymptoticallyStable`, `IsWeaklyAsymptoticallyStable`, `IsStrictContraction`, `IsCyclicVector`, `HasNonzeroEigenvalues`, `HasSimpleNonzeroEigenvalues`, `AreTriplesUnitarilyEquivalent`, and `IsIntertwiningPair` (plus `tendsto_mu_zero_of_tendsto_lam_zero` and gap-summability lemmas).
3. **`Papers/arxiv_2203_10650/AbstractInverseProblem.lean`**: Section 2 Proposition 2.5 (`uniqueHankel`) and Remark 2.6 (`r:uniq V`): Hankel observability isometry, `constructedHankel`, uniqueness of the realizing Hankel operator under asymptotic stability of `Σ*`, `ker Γ = ⊥` characterization (`‖q‖ = 1` and `q ∉ ran R`), and unimodular phase ambiguity of the intertwining unitary `V`.
4. **`Papers/arxiv_2203_10650/ContractionStability.lean`**: Section 3.1–3.2: compact dense-range intertwining (`isAsymptoticallyStable_of_intertwining_compact`), Löwner–Heinz square-root intertwining contraction `A` (`modulusSqrtContraction`), and weak asymptotic stability of strict contractions via Sz.-Nagy unitary dilation (`IsStrictContraction.isWeaklyAsymptoticallyStable`).
5. **`Papers/arxiv_2203_10650/AsymptoticStability.lean`**: Section 3.3 & Proposition 3.1 (`p:asy stability`): polar sign `selfAdjointPolarSign`, modulus square-root Douglas factor `Q` (`modulusSqrtFactor`), block decomposition of `Q`, cyclicity of `p` for `R^2`, and strong asymptotic stability of `douglasSigmaAdj R R₁`.
6. **`Papers/arxiv_2203_10650/SpectralProduct.lean`**: Section 4.2.2–4.2.3: uniform convergence on compacts (`borgPhi`), Herglotz upper-half-plane properties (`IsHerglotzUpperHalfPlane`), and analytic uniqueness of `Φ` (`eq_borgPhi_of_hasBorgPhiProperties`).
7. **`Papers/arxiv_2203_10650/PartialFractions.lean`**: Section 4.2.4 & 4.3: positive spectral weights `borgWeight`, partial-fraction decomposition of `Φ` (`borgPhi_eq_one_sub_tsum`), and equivalence of `∑ a_n / λ_n^4 = ∞` with divergence of `∑ (μ_j^2 / λ_{j+1}^2 - 1)` via the planar Harnack inequality.
8. **`Papers/arxiv_2203_10650/SignedSquareRoot.lean`**: Section 4.2.1 & 4.1: rank-one perturbation formula for `operatorCauchyTransform` (Aronszajn–Krein formula) and uniqueness/reconstruction of compact self-adjoint square roots `signedPosSqrt` with prescribed eigenvalue signs.
9. **`Papers/arxiv_2203_10650/FiniteRank.lean`**: Section 1 Remark 1.2: finite-rank inverse spectral existence and uniqueness (`existsUnique_finiteRank_hankel_of_isFiniteIntertwiningPair`), guaranteed nontrivial kernel (`ker_ne_bot_of_finiteRank_hankel`), and two rank-`2` witnesses (`existsUnique_finiteRank_hankel_example_zero_mu`, `existsUnique_finiteRank_hankel_example_nonzero_mu`).
10. **`Papers/arxiv_2203_10650/BorgModel.lean`**: Canonical diagonal `ℓ²` Borg triple `(borgDiagOp, borgPerturbedOp, borgVector)`, eigenvalue simplicity, Hilbert-basis spectral diagonalization, and Cauchy series residues.
11. **`Papers/arxiv_2203_10650/AbstractBorg.lean`**: Section 4 Theorem 4.1 (`abstract_borg_theorem`): existence, universe-polymorphic uniqueness up to unitary equivalence, simplicity (`dim ker W₁ ≤ 1`), and both spectral series characterizations for `‖W^{-1/2} p‖ = 1` and `p ∉ ran W`.
12. **`Papers/arxiv_2203_10650/MainResult.lean`**: Section 1 Theorem 1.1 (`main_theorem`, `existsUnique_hankel_of_isIntertwiningPair`, `ker_hankel_eq_bot_iff_of_isIntertwiningPair`) and three concrete infinite-dimensional rational-sequence witnesses (`altHarmonicLam`/`altHarmonicMu` with `ker Γ = ⊥`, `geomSubLam`/`geomSubMu` with convergent first series and `ker Γ ≠ ⊥`, and `geomAddLam`/`geomAddMu` with divergent first series, convergent second series, and `ker Γ ≠ ⊥`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2203_10650'
lake exe axioms --module 'Papers.arxiv_2203_10650'
```
