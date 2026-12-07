# Formalization of `arXiv:2203.02789`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A monotonicity version of a concavity theorem of Lieb*
- **Author(s)**: Eric A. Carlen
- **Copyright**: Copyright © 2022 Eric A. Carlen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02789 (`arXiv:2203.02789v1`); DOI: https://doi.org/10.1007/s00013-022-01774-6; Archiv der Mathematik (Rank #192)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, variational principles, lemmas, theorems,
proofs, and remarks of `main.tex` (`arXiv:2203.02789`, lines
147–317) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero custom axioms.

- **Exact domain note (`README.md#formalization-notes`)**: In Theorem 1.2 (`\label{newmon}`, `main.tex` L165–169) and
  its proof (`main.tex` L215), `\Phi^\dagger` does not map `M_m^{++}(\mathbb{C})` into
  `M_n^{++}(\mathbb{C})` for general positive unital maps `\Phi` (demonstrated on `Fin 2` by
  `exists_hsAdjoint_not_posDef_counterexample_fin_two`). We formalize Theorem 1.2 both in its
  exact domain form (`(hsAdjoint Φ Y).PosDef` and its sharp equivalence with annihilating no nonzero
  positive semidefinite matrix) and unconditionally for every positive unital map via
  `\varepsilon`-regularization `hsAdjoint Φ Y + ε • 1` (`ε > 0`).
- **Faithful deduction of Theorem 1.1**: `liebConcavity` is deduced directly from
  Theorem 1.2 (`liebMonotonicity_of_posDef`) using Carlen's block-diagonal map
  `diagEmbed n A = Matrix.fromBlocks A 0 0 A` (`\eqref{phiex}`) and degree-one positive homogeneity
  (`re_trace_exp_add_cfc_log_smul`).
- **Quiet typographic normalizations**: The dimension-index typo `W \in M_m^{++}(\mathbb{C})` at
  `main.tex` L189 is unified to `M_n^{++}(\mathbb{C})`, and the wording at `main.tex` L201
  concerning unital Schwarz maps `\Phi` and their duals `\Phi^\dagger` is formalized directly as
  `IsSchwarzLinearMap Φ`.

## Module Structure & Source Correspondence

- [Papers/arxiv_2203_02789.lean](Papers/arxiv_2203_02789/): Public entrypoint exporting the
  formalization.
- [Papers/arxiv_2203_02789/GibbsVariational.lean](Papers/arxiv_2203_02789/GibbsVariational.lean):
  - `\eqref{gibbs2}` (`main.tex` L182–184): `gibbsVariational_le`,
    `gibbsVariational_eq_sSup_posDef`, `gibbsVariational_eq_sSup`.
  - `\eqref{gibbs4}` (`main.tex` L188–192): `relativeEntropy_eq_toReal_of_posDef`,
    `relativeEntropy_toReal_of_posDef`, `gibbsVariational_add_log_le`,
    `gibbsVariational_add_log_eq_sSup_posDef`, `gibbsVariational_add_log_eq_sSup`.
  - Lemma 1.3 (`\label{rock}`, `main.tex` L223–225): `concaveOn_sSup_of_jointly_concave`,
    `concaveOn_sSup_prod`, `convexOn_sInf_of_jointly_convex`, `convexOn_sInf_prod`.
  - Duality remark (`main.tex` L227–234): `concaveOn_log_re_trace_exp_add_cfc_log`,
    `concaveOn_log_comp_of_concaveOn`, `second_deriv_log_comp`, `log_exp_concave_not_concave_exp`,
    `log_monotone_iff`.
- [Papers/arxiv_2203_02789/MainTheorem.lean](Papers/arxiv_2203_02789/MainTheorem.lean):
  - Theorem 1.2 (`\label{newmon}`, `main.tex` L165–169, proof L208–217):
    `liebMonotonicity_of_posDef`, `forall_posDef_hsAdjoint_iff`, `liebMonotonicity_of_faithful`,
    `liebMonotonicity_add_smul_one`, `liebMonotonicity_le_sInf_add_smul_one`.
  - Schwarz-map remark (`main.tex` L200–204): `IsSchwarzLinearMap`,
    `isPositiveLinearMap_of_isSchwarz`, `liebMonotonicity_of_isSchwarz`.
  - `\eqref{phiex}` & Theorem 1.1 (`\label{L4}`, `main.tex` L150–156, proof L171–179):
    `diagEmbed`, `isPositiveLinearMap_diagEmbed`, `isUnitalLinearMap_diagEmbed`,
    `hsAdjoint_diagEmbed`, `cfc_log_fromBlocks_diagonal`, `liebSuperadditive`,
    `re_trace_exp_add_cfc_log_smul`, `liebConcavity`.
  - Non-vacuity witnesses and `Fin 2` counterexample: `exists_liebMonotonicity_witness_fin_two`,
    `exists_liebConcavity_witness_fin_two`, `exists_hsAdjoint_not_posDef_counterexample_fin_two`.
- [Formalization Notes](#formalization-notes): Exact domain note for `main.tex` L165–168 and
  L215 together with the Lean 4 counterexample and repaired theorems.

## Canonical Upstream Modules Used

- `PaperLib.InformationTheory.QuantumEntropy.PositiveMap`: `Matrix.IsPositiveLinearMap`,
  `Matrix.IsUnitalLinearMap`, `Matrix.IsTracePreservingLinearMap`, `Matrix.hsAdjoint`, duality, and
  Russo–Dye / trace-norm contractions.
- `PaperLib.InformationTheory.QuantumEntropy.SandwichedRenyi`: `Matrix.spectralCpow`,
  `Matrix.sandwichedRenyiTrace`, `Matrix.sandwichedRenyiDiv`, and Beigi's data processing inequality.
- `PaperLib.InformationTheory.QuantumEntropy.DataProcessing`: the Müller–Hermes–Reeb (2017) data
  processing inequality `\eqref{MHR}` for Umegaki relative entropy under positive trace-preserving
  maps (`Matrix.relativeEntropy_map_le_of_isPositive_isTracePreserving`).
- `PaperLib.InformationTheory.QuantumEntropy.Gibbs`: `Matrix.IsDensityMatrix`,
  `Matrix.gibbsDensity`, `Matrix.gibbsFreeEnergy`, and the foundational Gibbs variational identity.
- `PaperLib.Analysis.Matrix.LiebConcavity`: `Matrix.jointConvex_re_relativeEntropy_posDef` (used
  in `GibbsVariational.lean` for Carlen's remark after Lemma 1.3).
- `PaperLib.LinearAlgebra.Matrix.AlbertSchur`: `Matrix.PosDef.fromBlocks_diagonal_iff` and
  `Matrix.PosSemidef.fromBlocks_diagonal_iff`.
- `TauCeti.Analysis.Matrix.Entropy`, `TauCeti.Analysis.Matrix.Exponential.Block`,
  `TauCeti.Analysis.Matrix.Exponential.Log`, and `TauCeti.Analysis.Matrix.PosDef`.

## Formalization Notes

This note documents the domain discrepancy encountered when formalizing Eric A. Carlen,
*A monotonicity version of a concavity theorem of Lieb* (`arXiv:2203.02789`, *Archiv der
Mathematik*, 2022, DOI `10.1007/s00013-022-01774-6`, compiled source
`main.tex`).

### 1. Theorem 1.2 (`\label{newmon}`, L165–169) and Proof Inclusion (`main.tex` L215)

- **Source location**: `main.tex` (`arXiv:2203.02789`), Theorem 1.2
  (`\label{newmon}`, lines 165–169) and Proof of Theorem 1.2 (lines 208–216, specifically line 215).
- **Statement discrepancy**:
  Line 215 of the proof of Theorem 1.2 states that for a general unital positive linear map
  `\Phi : M_n(\mathbb{C}) \to M_m(\mathbb{C})`,
  $$\{\Phi^\dagger(W) : W \in M_m^{++}(\mathbb{C}),\ \mathrm{Tr}[W] = 1\} \subset \{X \in M_n^{++}(\mathbb{C}),\ \mathrm{Tr}[X] = 1\},$$
  and Theorem 1.2 writes `\log \Phi^\dagger(Y)` for every `Y \in M_m^{++}(\mathbb{C})` without an
  additional faithfulness or positivity-preserving condition on `\Phi^\dagger`. Because `\Phi` is
  only assumed positive and unital (not necessarily injective or strictly positive on nonzero
  positive semidefinite matrices), `\Phi^\dagger(W)` is in general only positive semidefinite and
  may fail to be strictly positive definite, so `\log \Phi^\dagger(Y)` is not defined in
  `M_n^{++}(\mathbb{C})` in full generality.
- **Lean 4 counterexample**:
  `Papers.arxiv_2203_02789.exists_hsAdjoint_not_posDef_counterexample_fin_two` in
  [MainTheorem.lean](Papers/arxiv_2203_02789/MainTheorem.lean) constructs the rank-1 linear map
  `\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})`, `\Phi(A) = A_{00} I_2`, and the positive definite
  density matrix `W = \frac{1}{2} I_2`. Both `IsPositiveLinearMap Φ`, `IsUnitalLinearMap Φ`,
  `W.IsDensityMatrix`, and `W.PosDef` hold, while `\Phi^\dagger(W) = \mathrm{diag}(1, 0)` satisfies
  `(\Phi^\dagger(W))_{11} = 0`, proving `¬ (hsAdjoint Φ W).PosDef`.
- **Repaired statements**:
  1. `Papers.arxiv_2203_02789.forall_posDef_hsAdjoint_iff` proves the sharp characterization: for
     any positive linear map `\Phi`, `\Phi^\dagger(W)` is positive definite for every
     `W \in M_m^{++}(\mathbb{C})` if and only if `\Phi` annihilates no nonzero positive
     semidefinite matrix (`∀ ⦃A⦄, A.PosSemidef → Φ A = 0 → A = 0`).
  2. `Papers.arxiv_2203_02789.liebMonotonicity_of_posDef` and
     `Papers.arxiv_2203_02789.liebMonotonicity_of_faithful` prove Carlen's exact inequality
     `\mathrm{Tr}[\exp(\Phi(H) + \log Y)] \le \mathrm{Tr}[\exp(H + \log \Phi^\dagger(Y))]`
     under `(hsAdjoint Φ Y).PosDef` (which automatically holds for Carlen's block-diagonal map
     `\eqref{phiex}` in the proof of Theorem 1.1) and under faithfulness on positive semidefinite
     matrices.
  3. `Papers.arxiv_2203_02789.liebMonotonicity_add_smul_one` and
     `Papers.arxiv_2203_02789.liebMonotonicity_le_sInf_add_smul_one` prove the unconditional
     regularized statement for **every** positive unital map `\Phi`, Hermitian `H`, and
     `Y \in M_m^{++}(\mathbb{C})`:
     `\mathrm{Tr}[\exp(\Phi(H) + \log Y)] \le \mathrm{Tr}[\exp(H + \log(\Phi^\dagger(Y) + \varepsilon I_n))]`
     for all `\varepsilon > 0`.
