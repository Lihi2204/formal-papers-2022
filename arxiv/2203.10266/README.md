# An Approximation Problem in the Space of Bounded Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arpita Mal, *"An approximation problem in the space of bounded operators"*, `arXiv:2203.10266v1` (2022).

## Source & Attribution

- **Title**: *An approximation problem in the space of bounded operators*
- **Author(s)**: Arpita Mal
- **Copyright**: Copyright © 2022 Arpita Mal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10266 (`arXiv:2203.10266v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map & Source Correspondence

| Module | Source items (`main.tex`) | Key declarations (`Papers.arxiv_2203_10266`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2203_10266/Defs.lean` | §1 setup, Eq. `(2)`, Proposition 2.1 (`main.tex:85–133`) | `rangeSubspace`, `rangeSubspaceEquiv`, `bidualOp`, `IsBirkhoffOrthogonalSubspace`, `localApproxSup`, `localApproxSup_le_infDist_rangeSubspace`, `extremeEvalSet`, `prop_smooth_bestApprox` |
| `Papers/arxiv_2203_10266/L1Property.lean` | Definition 2.5, Remark 2.7, `[MP20, Cor. 2.3]` on $\ell_1^n$ (`main.tex:238–252, 297–304`) | `HasL1Property`, `hasL1Property_of_hasALNorm`, `hasL1Property_lp_one`, `hasL1Property_strongDual_of_isL1Predual`, `hasL1Property_bidual_strongDual_of_isL1Predual`, `hasL1Property_bidual_of_hasALNorm`, `isFiniteMultiSmooth_of_piLp_one`, `normAttainmentSet_inter_extremePoints_piLp_one` |
| `Papers/arxiv_2203_10266/MIdealMinimax.lean` | Theorem 2.2, Corollary 2.3, Corollary 2.4, Remark 2.8 ($M$-ideal case) (`main.tex:141–237, 253–256`) | `thm_gen`, `thm_gen_of_clm`, `thm_gen_extreme`, `thm_gen_clm_extreme`, `cor_bestApprox_mIdeal`, `cor_bestApprox_mIdeal_extreme`, `cor_reflexive_mIdeal`, `cor_reflexive_mIdeal_of_clm`, `tfae_birkhoffOrthogonal_mIdeal`, `tfae_birkhoffOrthogonal_mIdeal_extreme` |
| `Papers/arxiv_2203_10266/ReflexiveAndL1.lean` | Theorem 2.6, Remark 2.7, Remark 2.8 ($L^1$-property case), Theorem 2.9, Corollary 2.10, Corollary 2.11 (`main.tex:244–313`) | `thm_propl1`, `thm_propl1_of_clm`, `thm_propl1_dual_of_isL1Predual`, `thm_propl1_of_hasALNorm`, `tfae_birkhoffOrthogonal_l1Property`, `thm_reflexive_independent_extreme`, `thm_reflexive_independent_extreme_of_clm`, `cor_piLp_one_minimax`, `cor_piLp_one_minimax_of_isSmoothNorm`, `cor_piLp_one_isProximinal`, `cor_piLp_one_isProximinal_of_isSmoothNorm`, `witness_joint_piLp_one_euclidean` |

### Companion `PaperLib` Foundations Added

- `PaperLib.Analysis.Convex.Minkowski`: Minkowski–Carathéodory theorem for compact convex subsets of finite-dimensional spaces and Singer's extremal decomposition for finite-dimensional subspaces of dual spaces (`[S, Lem. 1.1, p. 166]`).
- `PaperLib.Analysis.Normed.MStructureExtreme`: dual $\ell_1$-splitting $Y^* = Z^* \oplus_1 Z^\perp$ and extreme-point partition $E_{Y^*} = E_{Z^*} \sqcup E_{Z^\perp}$ for $M$-ideals (`[HWW93, Lem. I.1.5 & Rem. I.1.13]`), plus canonical isometric identification $Z^{**} \simeq Z^{\perp\perp}$ (`[MEGG, Prop. 1.11.14]`).
- `PaperLib.Analysis.NormedSpace.MultiSmooth`: $k$-smooth and finite-order multi-smooth points and operators, `[SPMR, Th. 3.3]` characterizing smooth norm-attaining operators, and finite convex extremal decompositions of norming functionals.
- `PaperLib.Analysis.NormedSpace.CompactOperatorEmbedding`: canonical linear isometric embedding $\mathcal{K}(X, Y) \hookrightarrow C(B_{X^{**}}^{w^*} \times B_{Y^*}^{w^*})$ and measure-free proof of the Ruess–Stegall extreme-point characterization for nontrivial real normed spaces.
- `PaperLib.Analysis.NormedSpace.CompactOperatorDual`: elementary dual tensors on $\mathcal{K}(X, Y)$, multi-smoothness restriction bridge, and the unconditional Ruess–Stegall extreme-point characterization (`[RS, Th. 1.3]`) under standard Lean axioms.
- `PaperLib.Analysis.Normed.MIdealDistance`: bidual double-annihilator distance identities and bidual extreme-point attainment for compact operators into spaces containing an $M$-ideal, proved under standard Lean axioms.
- `PaperLib.Analysis.Normed.DoubleOrthogonalBalls`: finite Helly/Goldstine double-annihilator ball-intersection theorem (`Submodule.exists_mem_norm_sub_lt_of_doubleOrthogonal`), proved under standard Lean axioms.
- `PaperLib.Analysis.Normed.MIdealLifting`: $(1 + \eta)$ linear lifting theorem (`Submodule.IsMIdeal.exists_linearLifting_norm_le`, derived from Lindenstrauss's bidual extension characterization) and compact-operator minimax distance formula for $L^1$-predual $M$-ideals (`[HWW93, Th. II.2.1]`), plus $M$-summand lifting and sharpness witnesses.

## Formalization Notes

- **Corollary 2.3 (`cor_bestApprox_mIdeal`)**: In `main.tex:218–220`, the written proof applies Theorem 2.2 directly to $T - S$ for $S \in \mathscr{L}_{\mathcal{L}(X, Z)}(T)$, although an arbitrary best approximation $S \in \mathcal{L}(X, Z)$ to a compact operator $T \in \mathcal{K}(X, Y)$ need not be compact. The corollary statement itself holds in full generality without assuming compactness of $S$: in `MIdealMinimax.lean`, `cor_bestApprox_mIdeal` and `cor_bestApprox_mIdeal_extreme` establish part (i) directly from the compact-operator $M$-ideal minimax theorem (`Submodule.IsMIdeal.infDist_compactOperator_eq_iSup_infDist`) and part (ii) by combining Schauder compactness of $T$ with `Submodule.IsMIdeal.exists_extremePoint_bidual_infDist_of_isCompactOperator`.
- **Generality in Theorem 2.2, Corollary 2.3, and Remark 2.8**: Grouping the Ruess–Stegall terms modulo $\pm z^*$ on the $Z^*$ factor (`thm_gen_extreme`, `thm_gen_clm_extreme`, `tfae_birkhoffOrthogonal_mIdeal_extreme`) and applying Bauer's maximum principle on the weak\*-compact dual ball (`cor_bestApprox_mIdeal_extreme`) produces an extreme point $x_0^{**} \in E_{X^{**}}$ without needing smoothness of $X^*$, so `[NormedSpace.IsSmoothNorm (StrongDual ℝ X)]` is omitted to avoid unused typeclass binders.
- **Generality with respect to closedness and completeness**: In Proposition 2.1, Theorems 2.6 and 2.9, and Corollaries 2.10 and 2.11, the proofs use only annihilators $Z^\perp$ and double annihilators $Z^{\perp\perp}$ (and in Theorem 2.2, $M$-ideals are closed automatically), so the `IsClosed (Z : Set Y)` hypothesis is mathematically unused and omitted from the Lean theorem binders. Likewise, now that Ruess–Stegall (`ContinuousLinearMap.ruess_stegall_extremePoints_compactOperator_dual`) is proved for arbitrary real normed spaces without completeness, `[CompleteSpace X]` and `[CompleteSpace Y]` are omitted where mathematically unused (while `[CompleteSpace Y]` is retained in Corollary 2.3 for $M$-ideal lifting, and `[CompleteSpace W]` is retained in Remark 2.7 for $L^1$-predual bidual duality).
- **Dimension convention on $\ell_1^n$**: Corollary 2.11 (`cor_piLp_one_isProximinal`) includes `[NeZero n]`, matching the standard Banach-space convention $n \ge 1$ in $\ell_1^n$ (used when selecting a unit functional $x^* \in E_{(\ell_1^n)^*}$).

**Paper**: Arpita Mal, *An approximation problem in the space of bounded operators*, `arXiv:2203.10266v1` (2022).
