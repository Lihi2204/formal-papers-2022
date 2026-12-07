# Formalization of `arXiv:2212.10172`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Shaul Zemel, *"On Higher Partial Derivatives of Implicit Functions and their Combinatorics"* (`arXiv:2212.10172`, `math.CO`, 2022), proved entirely under standard Lean axioms.

## Source & Attribution

- **Title**: *On Higher Partial Derivatives of Implicit Functions and their Combinatorics*
- **Author(s)**: Shaul Zemel
- **Copyright**: Copyright © 2022 Shaul Zemel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.10172 (`arXiv:2212.10172v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

- **`PaperLib.Analysis.Calculus.HigherPartialDeriv`** (`PaperLib/Analysis/Calculus/HigherPartialDeriv.lean`): reusable library infrastructure for iterated directional derivatives, finite-$C^n$ Schwarz symmetry, multi-index coordinate partial derivatives `MultiIndex.iterPartialDeriv` on `(Fin d → 𝕜) → F`, mixed coordinate partial derivatives `MultiIndex.mixedPartialDeriv` on `(Fin d → 𝕜) × 𝕜 → F`, monomial derivative evaluations, and the first partial derivatives of `ContDiffAt.implicitFunction`.
- **`Papers.arxiv_2212_10172.BuildingBlocks`** (`Papers/arxiv_2212_10172/BuildingBlocks.lean`): Section 1 equations and operators — section chain rule (`eq_ddj1stder_fx`, `eq_ddj1stder_fy`), second derivative formula (`eq_yder2`, `eq_yder2_deltaOp`), denominator-free induction step (`lemma_denfree`, `lemma_denfree_deltaOp`), differential building blocks $\Delta_J g$ (`deltaOp`, `deltaOp_def`), third-order formula (`eq_yder3fin`), differentiation of $\Delta_J g$ (`lemma_derDelta`), and fourth-order formula (`eq_yder4`).
- **`Papers.arxiv_2212_10172.PartitionIndex`** (`Papers/arxiv_2212_10172/PartitionIndex.lean`): Section 2b & Section 3b definitions — vector-sum characterization (`prop_genrec`), partition multiplicity sets $\tilde{A}_I$ and $A_I$ (`IsATilde`, `ATilde`, `IsA`, `ASet`), finiteness and canonical bijection (`lemma_AItilde_raw_finite`, `lemma_AI_raw_finite`, `aTildeEquivA`), degree-2 uniqueness (`isA_degree_two_iff`), and combinatorial coefficients $C_\alpha$ and $D_\gamma$ (`combCoeff`, `clasCoeff`, `combCoeffDenom_dvd_num`).
- **`Papers.arxiv_2212_10172.CombinatorialRecurrence`** (`Papers/arxiv_2212_10172/CombinatorialRecurrence.lean`): Section 3a–3b combinatorial operations — index transitions $\tilde{\alpha}_{k,+}$, $\tilde{\alpha}_{k,t}$, $\tilde{\alpha}_{k,m}$ and dual transitions $\beta_{k,-}$, $\beta_{k,b}$, $\beta_{k,d}$, duality equivalences (`lemma_dualnot_plus_minus`, `lemma_dualnot_t_b`, `lemma_dualnot_m_d`), and the algebraic recurrence for $C_\beta$ (`prop_indcomb`).
- **`Papers.arxiv_2212_10172.BallBoxInterpretation`** (`Papers/arxiv_2212_10172/BallBoxInterpretation.lean`): Section 3b combinatorial interpretation of $C_\alpha$ via distributing marked colored and red balls into identical boxes (`MarkedBall`, `BallBoxProfile`, `combCoeffNat_eq_card_ballBoxProfile`).
- **`Papers.arxiv_2212_10172.DifferentialAction`** (`Papers/arxiv_2212_10172/DifferentialAction.lean`): Section 3a differential operator action — building-block products (`deltaTerm`, `deltaProd`), action of $f_y^2 \partial_k - (2n-1)\Delta_k f_y$ on single building-block monomials (`lemma_contcalpha`, `lemma_contcalpha_implicitFunction`), and induced recurrence on coefficients (`cor_contcbeta`, `cor_contcbeta_implicitFunction`).
- **`Papers.arxiv_2212_10172.CoefficientFormula`** (`Papers/arxiv_2212_10172/CoefficientFormula.lean`): Section 2a–3b structural and closed-form coefficient derivations — signed fixed-point property (`prop_indcomb_signed`), core denominator-free evaluation (`thm_coeffval_denfree_core`), denominator-free linear combination structure (`prop_formnoden`, `prop_formnoden_implicitFunction`), and reduced-denominator expansion (`cor_formwden`, `cor_formwden_implicitFunction`).
- **`Papers.arxiv_2212_10172.MultinomialIdentity`** (`Papers/arxiv_2212_10172/MultinomialIdentity.lean`): Section 4b combinatorial multinomial identity (`prop_sumZgamma`, `prop_sumZgamma_partMult`) and Hardy collapsing-partition factorization (`fundamentalCombCoeff`, `collapsingFactor`, `rmk_hardy_combCoeff_factorization`, `rmk_hardy_clasCoeff_factorization`, `rmk_hardy_set_case`).
- **`Papers.arxiv_2212_10172.ShiftTransformation`** (`Papers/arxiv_2212_10172/ShiftTransformation.lean`): Section 4a linear-shift coordinate transformation $\varphi(\vec{x}, z) = f(\vec{x}, z + \vec{\lambda}\cdot\vec{x})$ (`shiftedFn`, `shiftedImplicit`, `lemma_trans`, `eq_fi_zero_rhs_eq_coeffval_rhs_of_trans`).
- **`Papers.arxiv_2212_10172.ClassicalExpansion`** (`Papers/arxiv_2212_10172/ClassicalExpansion.lean`): Section 4a–4b algebraic expansion of building blocks into ordinary partial derivatives (`lemma_expDeltaJfyr_rhs`, `coeffvalRhs_eq_claseltsRhs`, `claseltsRhs_single_one`, `coeffvalRhs_eq_fiZeroRhs`, `claseltsRhs_eq_fiZeroRhs`).
- **`Papers.arxiv_2212_10172.MainResults`** (`Papers/arxiv_2212_10172/MainResults.lean`): direct headline statements for `MultiIndex.iterPartialDeriv I y p.1` and `ContDiffAt.implicitFunction` (`thm_coeffval`, `thm_coeffval_implicitFunction`, `eq_fi_zero`, `eq_fi_zero_implicitFunction`, `lemma_expDeltaJfyr`, `lemma_expDeltaJfyr_implicitFunction`, `thm_claselts`, `thm_claselts_implicitFunction`) and unconditional non-degenerate joint-hypothesis witness (`exists_nondegenerate_implicit_setup`).
- **`Papers.arxiv_2212_10172`** (`Papers/arxiv_2212_10172.lean`): top-level re-export module.

## Paper-to-Lean Item Correspondence

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2212_10172.*`) |
|:--- |:--- |
| Equation (1) (`main.tex:67`, `ddj1stder`) | `eq_ddj1stder_fx`, `eq_ddj1stder_fy`, `eq_ddj1stder_fx_implicitFunction`, `eq_ddj1stder_fy_implicitFunction` |
| Equation (2) (`main.tex:71`, `yder2`) | `eq_yder2_denfree`, `eq_yder2`, `eq_yder2_deltaOp`, `eq_yder2_implicitFunction`, `eq_yder2_deltaOp_implicitFunction` |
| Lemma 1 (`main.tex:76`, `denfree`) | `lemma_denfree`, `lemma_denfree_deltaOp`, `lemma_denfree_implicitFunction` |
| Definition 2 (`main.tex:101`, `DeltaJg`) | `deltaOp`, `deltaOp_def` |
| Equation (6) (`main.tex:108`, `yder3fin`) | `eq_yder3fin`, `eq_yder3fin_implicitFunction` |
| Lemma 3 (`main.tex:115`, `derDelta`) | `lemma_derDelta`, `lemma_derDelta_implicitFunction` |
| Equation (7) (`main.tex:137`, `yder4`) | `eq_yder4`, `eq_yder4_implicitFunction` |
| Proposition 4 (`main.tex:144`, `formnoden`) | `prop_formnoden_aTilde`, `prop_formnoden`, `prop_formnoden_implicitFunction` |
| Proposition 5 (`main.tex:153`, `genrec`) | `prop_genrec` |
| Definition 6 (`main.tex:164`, `AIdef`) | `IsATilde`, `ATilde`, `IsA`, `ASet` |
| Lemma 7 (`main.tex:169`, `AItildeAI`) | `lemma_AItilde_raw_finite`, `lemma_AI_raw_finite`, `aTildeEquivA` |
| Corollary 8 (`main.tex:178`, `formwden`) | `cor_formwden`, `cor_formwden_implicitFunction` |
| Remark 9 (`main.tex:187`, `setpart`) | `IsAh`, `AhSet`, `IsAGlobal`, `rmk_setpart_bounds`, `rmk_setpart_global_partition`, `isA_iff_isAGlobal`, `aSet_equiv_sigma_ahSet` |
| Lemma 10 (`main.tex:196`, `contcalpha`) | `lemma_contcalpha`, `lemma_contcalpha_implicitFunction` |
| Lemma 11 (`main.tex:207`, `dualnot`) | `isA_betaMinus`, `isA_betaB`, `isA_betaD`, `lemma_dualnot_plus_minus`, `lemma_dualnot_t_b`, `lemma_dualnot_m_d` |
| Corollary 12 (`main.tex:220`, `contcbeta`) | `cor_contcbeta`, `cor_contcbeta_implicitFunction` |
| Definition 13 (`main.tex:231`, `combcoeff`) | `combCoeff`, `combCoeff_def`, `BallBoxProfile`, `combCoeffNat_eq_card_ballBoxProfile` |
| Proposition 14 (`main.tex:235`, `indcomb`) | `prop_indcomb` |
| Theorem 15 (`main.tex:251`, `coeffval`) | `thm_coeffval`, `thm_coeffval_implicitFunction`, `thm_coeffval_denfree_core` |
| Equation (8) (`main.tex:272`, `fi=0`) | `eq_fi_zero`, `eq_fi_zero_implicitFunction`, `coeffvalRhs_eq_fiZeroRhs` |
| Lemma 16 (`main.tex:285`, `trans`) | `lemma_trans` |
| Theorem 17 (`main.tex:301`, `claselts`) | `thm_claselts`, `thm_claselts_implicitFunction`, `coeffvalRhs_eq_claseltsRhs`, `claseltsRhs_single_one` |
| Lemma 18 (`main.tex:308`, `expDeltaJfyr`) | `lemma_expDeltaJfyr`, `lemma_expDeltaJfyr_implicitFunction`, `lemma_expDeltaJfyr_rhs` |
| Proposition 19 (`main.tex:324`, `sumZgamma`) | `prop_sumZgamma`, `prop_sumZgamma_partMult` |
| Remark 20 (`main.tex:345`, `Hardy`) | `fundamentalCombCoeff`, `collapsingFactor`, `rmk_hardy_combCoeff_factorization`, `rmk_hardy_clasCoeff_factorization`, `rmk_hardy_set_case` |
