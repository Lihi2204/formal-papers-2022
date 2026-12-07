# Can we dream of a 1-adic Langlands correspondence?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xavier Caruso, Agnès David, and Ariane Mézard, *Can we dream of a 1-adic Langlands correspondence?* (`arXiv:2204.00658v1`, submitted 2022-04-01), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Can we dream of a 1-adic Langlands correspondence?*
- **Author(s)**: Xavier Caruso, Agnès David, Ariane Mézard
- **Copyright**: Copyright © 2022 Xavier Caruso, Agnès David, Ariane Mézard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.00658 (`arXiv:2204.00658v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Coverage

- **Section 1**: Expository survey of the classical $p$-adic Breuil–Mézard conjecture (Conjecture 1) and earlier results of Breuil–Mézard and Caruso–David–Mézard (Conjecture 2, Breuil–Kisin modules, Kisin varieties, and genes).
- **Section 2 and Appendix A (A.1–A.3)**: All original mathematical definitions, propositions, proofs, representation-theoretic classifications, Galois-group calculations, inverse-limit identifications, and classical $\mathbb{Q}_p$ comparisons are formalized inside `namespace Papers.arxiv_2204_00658`.

## Formalization Notes

All references below refer to the compiled LaTeX source `dream-arxiv.tex` (`arXiv:2204.00658v1`). Five technical statement clarifications in Appendix A are resolved with verified counterexamples and repaired theorems:

1. **Multiplicative scalar restriction on partial functions (`dream-arxiv.tex:1265-1270`, `arXiv:2204.00658v1`):**
   - In $\mathbb{F}_1\text{-}\mathbf{Vect}$ and $\mathbb{F}_{1^n}\text{-}\mathbf{Vect}$, morphisms are partially defined functions. The source states the adjunction $\mathrm{Hom}_{\mathbb{F}_{1^n}\text{-}\mathbf{Vect}}(\mathbb{F}_{1^n} \otimes_{\mathbb{F}_1} W, V) = \mathrm{Hom}_{\mathbb{F}_1\text{-}\mathbf{Vect}}(W, \mathrm{mRes}_{\mathbb{F}_{1^n}/\mathbb{F}_1}(V))$ with $\mathrm{mRes}_{\mathbb{F}_{1^n}/\mathbb{F}_1}(V) = V^{\otimes n} = V^n$. However, a partial function $W \to V^n$ is either undefined or defined in all $n$ coordinates simultaneously, whereas an $n$-tuple of partial functions $(f_1, \dots, f_n)$ allows independent domains per coordinate.
   - **Counterexamples (`Papers/arxiv_2204_00658/F1GaloisTheory.lean`)**: `Papers.arxiv_2204_00658.mRes_hom_card_counterexample` ($4 \ne 2$ for $n=2$, $W=\mathbb{F}_1$, $V=\mathbb{F}_{1^2}$) and `Papers.arxiv_2204_00658.not_scalarExt_mRes_adjunction`.
   - **Repaired theorems (`Papers/arxiv_2204_00658/F1GaloisTheory.lean`)**: `Papers.arxiv_2204_00658.scalarExtProdResAdjunction` (right adjoint is the categorical $n$-fold product functor `prodRes` on nonempty tuples of `Part V.carrier`), and `Papers.arxiv_2204_00658.totalScalarExtMResEquiv` (currying bijection on total functions).

2. **Functorial Frobenius centralizers and profinite continuity on $\hat{\mathbb{Z}}$ (`dream-arxiv.tex:1303-1306`, `1339-1341`, `arXiv:2204.00658v1`):**
   - Morphisms in $\mathbb{F}_{1^n}\text{-}\mathbf{Vect}$ and $\overline{\mathbb{F}}_1\text{-}\mathbf{Vect}$ can vary independently across coordinates, so Frobenius shifts fail naturality on the full categories and the full-category functor automorphism groups of $\mathrm{mRes}_{\mathbb{F}_{1^n}/\mathbb{F}_1}$, $\mathrm{aRes}_{\mathbb{F}_{1^n}/\mathbb{F}_1}$, $\mathrm{mRes}_{\overline{\mathbb{F}}_1/\mathbb{F}_1}$, and $\mathrm{aRes}_{\overline{\mathbb{F}}_1/\mathbb{F}_1}$ are trivial. Moreover, without profinite continuity on $\hat{\mathbb{Z}}$, set-theoretic bijections commuting with $x \mapsto x + 1$ strictly contain translations by $\hat{\mathbb{Z}}$.
   - **Counterexamples**: `Papers.arxiv_2204_00658.mResFrob_not_natural_on_vectF1Pow`, `Papers.arxiv_2204_00658.subsingleton_aut_mRes_vectF1Pow`, `Papers.arxiv_2204_00658.aResFrob_not_natural_on_vectF1Pow`, `Papers.arxiv_2204_00658.subsingleton_aut_aRes_vectF1Pow` (`F1GaloisTheory.lean`); `Papers.arxiv_2204_00658.discrete_zHat_frobComm_nonTranslation`, `Papers.arxiv_2204_00658.not_nonempty_mulEquiv_autFrobPerm_zHat`, `Papers.arxiv_2204_00658.not_nonempty_mulEquiv_autFrob_aResBar_stdOne` (`F1BarGaloisTheory.lean`); `Papers.arxiv_2204_00658.aResBarFrob_not_natural_on_vectF1Bar`, `Papers.arxiv_2204_00658.subsingleton_aut_aResBar`, `Papers.arxiv_2204_00658.mResBarFrob_not_natural_on_vectF1Bar`, `Papers.arxiv_2204_00658.subsingleton_aut_mResBar`, `Papers.arxiv_2204_00658.not_nonempty_mulEquiv_autFrob_aResBarExt` (`F1BarFunctorCentralizers.lean`).
   - **Repaired theorems**: Restricting naturality to $\mathbb{F}_1$-linear morphisms (`scalarExt n ⋙ -` and `scalarExtBar ⋙ -`) and imposing profinite continuity on $\hat{\mathbb{Z}}$ where $\hat{\mathbb{Z}}$ acts directly recovers $\mathbb{Z}/n\mathbb{Z}$ (`Papers.arxiv_2204_00658.autFrob_mResExt_mulEquiv`, `Papers.arxiv_2204_00658.autFrob_aResExt_mulEquiv` in `F1GaloisTheory.lean`) and $\hat{\mathbb{Z}}$ (`Papers.arxiv_2204_00658.autFrobContinuous_zHat_mulEquiv`, `Papers.arxiv_2204_00658.contAutFrob_aResBar_point_mulEquiv`, `Papers.arxiv_2204_00658.contAutFrob_aResBar_stdOne_mulEquiv` in `F1BarGaloisTheory.lean`; `Papers.arxiv_2204_00658.autFrob_mResBarExt_mulEquiv` unconditionally and `Papers.arxiv_2204_00658.autFrob_aResBarExt_mulEquiv` in `F1BarFunctorCentralizers.lean`).

3. **Norm preservation and profinite continuity for unramified $\mathbb{Q}_{1^n}$ / $\mathbb{Q}_1^{\mathrm{ur}}$ automorphisms (`dream-arxiv.tex:1366-1369`, `arXiv:2204.00658v1`):**
   - Commuting solely with the Frobenius shift and $\varpi$-multiplication on $\mathbb{Z}/n\mathbb{Z} \times \varpi^{\mathbb{Z}}$ (resp. $\hat{\mathbb{Z}} \times \varpi^{\mathbb{Z}}$) permits arbitrary $\varpi$-shifts, yielding $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}$ (resp. $\hat{\mathbb{Z}} \times \mathbb{Z}$); similarly, omitting profinite continuity on $\hat{\mathbb{Z}} \times \varpi^{\mathbb{Z}}$ admits non-translation coset permutations.
   - **Counterexamples**: `Papers.arxiv_2204_00658.bareAutQ1UnramPow_mulEquiv`, `Papers.arxiv_2204_00658.infinite_bareAutQ1UnramPow` (`Q1GaloisTheory.lean`); `Papers.arxiv_2204_00658.discrete_q1UnramMax_frobShiftNorm_nonTranslation`, `Papers.arxiv_2204_00658.not_nonempty_mulEquiv_discreteAutQ1UnramMax_zHat`, `Papers.arxiv_2204_00658.contBareAutQ1UnramMax_mulEquiv`, `Papers.arxiv_2204_00658.not_nonempty_mulEquiv_contBareAutQ1UnramMax_zHat` (`Q1UnramifiedObstructions.lean`).
   - **Repaired theorems (`Papers/arxiv_2204_00658/Q1GaloisTheory.lean`)**: Imposing preservation of $\|\varpi^v\| = r^v$ ($0 < r < 1$) and profinite continuity yields `Papers.arxiv_2204_00658.autQ1UnramPow_mulEquiv` ($\simeq \mathbb{Z}/n\mathbb{Z}$) and `Papers.arxiv_2204_00658.autQ1UnramMax_mulEquiv` ($\simeq \hat{\mathbb{Z}}$).

4. **Inclusion-maximality (vs. uniqueness) of $K_{p,n}$ (`dream-arxiv.tex:1458-1459`, `arXiv:2204.00658v1`):**
   - The source describes $K_{p,n} = \mathbb{Q}_{p^n}[p^{1/(p^n-1)}]$ as "the maximal totally and tamely ramified Galois extension of $\mathbb{Q}_{p^n}$." While $K_{p,n}$ is inclusion-maximal among finite totally and tamely ramified Galois extensions of $\mathbb{Q}_{p^n}$, it is not unique in general because distinct roots of $p$ times a unit give distinct maximal extensions.
   - **Counterexample & repaired theorem (`Papers/arxiv_2204_00658/PadicTameTower.lean`)**: `Papers.arxiv_2204_00658.padic_maximal_tame_not_unique_p3_n1` exhibits $\mathbb{Q}_3(\sqrt{3}) \ne \mathbb{Q}_3(\sqrt{-3})$ over $\mathbb{Q}_3$, and `Papers.arxiv_2204_00658.Kpn_maximal_totallyRamified_tame_galois` establishes inclusion-maximality.

5. **Subgroup of order $[n]_p$ in $\mathrm{Gal}(K_{p,n}/\mathbb{Q}_{p^n})$ (`dream-arxiv.tex:1501-1503`, `arXiv:2204.00658v1`):**
   - For a prime $p$ and $n \ge 2$, the source identifies the subgroup of $\mathrm{Gal}(K_{p,n}/\mathbb{Q}_{p^n})$ of order $[n]_p$ as $\mathrm{Gal}(K_{p,n}/K_{p,1})$. Since $\mathbb{Q}_{p^n}/\mathbb{Q}_p$ is unramified of degree $n \ge 2$ whereas $K_{p,1}/\mathbb{Q}_p$ is totally ramified of degree $p - 1$, $\mathbb{Q}_{p^n} \not\le K_{p,1}$, so $\mathrm{Gal}(K_{p,n}/K_{p,1})$ is not contained in $\mathrm{Gal}(K_{p,n}/\mathbb{Q}_{p^n})$ and has order $n \cdot [n]_p \ne [n]_p$.
   - **Counterexamples (`Papers/arxiv_2204_00658/PadicGaloisGroup.lean`)**: `Papers.arxiv_2204_00658.not_Qpn_le_Kp1`, `Papers.arxiv_2204_00658.card_galKpnOverKp1`, `Papers.arxiv_2204_00658.card_galKpnOverKp1_ne_qInt`, and `Papers.arxiv_2204_00658.padic_galKpnOverKp1_counterexample_p2_n2` ($|\mathrm{Gal}(K_{2,2}/K_{2,1})| = 6 \ne 3 = [2]_2$).
   - **Repaired theorems (`Papers/arxiv_2204_00658/PadicGaloisGroup.lean`)**: Using the compositum $\mathbb{Q}_{p^n} \cdot K_{p,1}$ (`KpnMid`), `Papers.arxiv_2204_00658.card_galKpnOverMid` and `Papers.arxiv_2204_00658.galKpnOverMid_mulEquiv_zmod` prove $\mathrm{Gal}(K_{p,n}/(\mathbb{Q}_{p^n} \cdot K_{p,1})) \simeq \mathbb{Z}/[n]_p\mathbb{Z}$.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
| --- | --- | --- |
| §2, App. A.1–A.2 | Natural-number telescoping identity on `QAnalogue.qInt`, $\mathrm{Sym}^k \mathbb{F}_1^2$, $\mathrm{Sym}^{\underline{k}} \mathbb{F}_1^2$, categories $\mathbb{F}_1\text{-}\mathbf{Vect}$ and $\mathbb{F}_{1^n}\text{-}\mathbf{Vect}$ (Def. A.1), scalar extension, $\mathrm{aRes}$, $\mathrm{mRes}$, `prodRes`, Frobenius shifts | `Papers/arxiv_2204_00658/Defs.lean` |
| App. A.2 | $\overline{\mathbb{F}}_1\text{-}\mathbf{Vect}$ (Def. A.3), scalar extensions, profinite evaluation on $\hat{\mathbb{Z}}$, periodic sequences, $\mathrm{aRes}_{\overline{\mathbb{F}}_1/\mathbb{F}_1}$ and $\mathrm{mRes}_{\overline{\mathbb{F}}_1/\mathbb{F}_1}$ with Frobenius shifts | `Papers/arxiv_2204_00658/F1BarDefs.lean` |
| §2 (Eq. (11), §2.1), App. A.1 | Factorization and $q \to 1$ asymptotics of $|\mathrm{GL}_n(\mathbb{F}_q)|$, transitivity classification of $\mathrm{Sym}^{\underline{k}} \mathbb{F}_1^2$, $\mathrm{GL}_d(\mathbb{F}_1) \simeq \mathfrak{S}_d$, free monoid-module automorphisms, $\mathrm{GL}_d(\mathbb{F}_1(X))$, $\mathrm{GL}_d(\mathbb{F}_1[X_1,\dots,X_r])$ | `Papers/arxiv_2204_00658/F1Representations.lean` |
| App. A.2 | Cyclotomic $\mathbb{F}_{1^n}$ comparison ($X^{\mathbb{Z}/n\mathbb{Z}}$ vs. `VectF1Pow n`), $\mathrm{GL}_d(\mathbb{F}_{1^n})$, $\mathrm{GL}_d(\mathbb{F}_{1^n}(X))$, $R[X^{\mathbb{Z}/n\mathbb{Z}}] \simeq R[X]/(X^n - 1)$ | `Papers/arxiv_2204_00658/F1CyclotomicComparison.lean` |
| App. A.2 (Prop. A.2) | Adjunctions $\mathrm{aRes} \dashv \mathrm{Ext}$ and $\mathrm{Ext} \dashv \mathrm{prodRes}$, $\mathrm{mRes}$ partial-map counterexample, Proposition A.2, naturality obstructions on full `VectF1Pow`, functorial Frobenius centralizers for $\mathbb{F}_{1^n}$ | `Papers/arxiv_2204_00658/F1GaloisTheory.lean` |
| App. A.2 | Finite-domain factorization through `scalarExtPowToBar`, profinite Frobenius centralizer on $\hat{\mathbb{Z}}$, discrete counterexamples, $\hat{\mathbb{Z}}$ Galois groups on point and standard objects | `Papers/arxiv_2204_00658/F1BarGaloisTheory.lean` |
| App. A.2 | Functorial Frobenius centralizers $\hat{\mathbb{Z}}$ on `scalarExtBar ⋙ mResBar` and `scalarExtBar ⋙ aResBar`, naturality obstructions on full `VectF1Bar` | `Papers/arxiv_2204_00658/F1BarFunctorCentralizers.lean` |
| App. A.3 | $\mathbb{F}_1$-analytic algebras $\mathbb{Z}_1, \mathbb{Q}_1, \mathbb{Q}_1[\sqrt[e]{\varpi}], \mathbb{Q}_{1^n}, \mathbb{Q}_1^{\mathrm{ur}}$, bare-centralizer counterexample over $\mathbb{Q}_{1^n}$, norm-preserving unramified Galois groups | `Papers/arxiv_2204_00658/Q1GaloisTheory.lean` |
| App. A.3 | Bare-centralizer and discrete-topology obstructions over $\mathbb{Q}_1^{\mathrm{ur}}$ | `Papers/arxiv_2204_00658/Q1UnramifiedObstructions.lean` |
| App. A.3 (Prop. A.4) | Rigidity of $\varpi^{\mathbb{Q}}/\varpi^{\mathbb{Z}}$, Proposition A.4, $\mathrm{Gal}(K_n/\mathbb{Q}_1) \simeq (\mathbb{Z}/n\mathbb{Z})^2$, geometric monoid-embedding restriction maps, inverse limits $\hat{\mathbb{Z}}$ and $\hat{\mathbb{Z}}^2$ | `Papers/arxiv_2204_00658/Q1TameGalois.lean` |
| App. A.3 (classical $\mathbb{Q}_p$ comparison) | Genuine $p$-adic extensions $\mathbb{Q}_{p^n}$ and $K_{p,n} = \mathbb{Q}_{p^n}(p^{1/(p^n-1)})$ inside $\overline{\mathbb{Q}}_p$, degrees, total tame ramification | `Papers/arxiv_2204_00658/PadicComparison.lean` |
| App. A.3 (classical $\mathbb{Q}_p$ comparison) | Split short exact sequence and $\mathrm{Gal}(K_{p,n}/\mathbb{Q}_p) \simeq \mathbb{Z}/(p^n-1)\mathbb{Z} \rtimes \mathbb{Z}/n\mathbb{Z}$, subgroup $\mathrm{Gal}(K_{p,n}/(\mathbb{Q}_{p^n} \cdot K_{p,1}))$ of order $[n]_p$, counterexample for $\mathrm{Gal}(K_{p,n}/K_{p,1})$, $p \to 1$ limits | `Papers/arxiv_2204_00658/PadicGaloisGroup.lean` |
| App. A.3 (classical $\mathbb{Q}_p$ comparison) | Root-choice independence, divisibility monotonicity, inclusion-maximality and $p = 3, n = 1$ non-uniqueness, cofinality of $\{K_{p,n}\}_{n \ge 1}$ in the maximal tamely ramified extension of $\mathbb{Q}_p$ | `Papers/arxiv_2204_00658/PadicTameTower.lean` |
| Root export | Re-exports all 13 modules above | `Papers/arxiv_2204_00658.lean` |

## Building

```bash
lake build
```
