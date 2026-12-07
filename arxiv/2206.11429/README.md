# Homotopy Cartesian Squares in Extriangulated Categories (`arXiv:2206.11429v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Homotopy cartesian squares in extriangulated categories*
- **Author(s)**: Jing He, Chenbei Xie, Panyue Zhou
- **Copyright**: Copyright © 2022 Jing He, Chenbei Xie, Panyue Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.11429 (`arXiv:2206.11429v1`); arXiv math.RT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, and model-category remarks in Jing He, Chenbei Xie, and Panyue Zhou, *Homotopy cartesian squares in extriangulated categories* (`arXiv:2206.11429v1`), on top of the canonical Nakaoka–Palu extriangulated category framework in `CategoryTheory.ExtriangulatedStructure`.

In `arXiv:2206.11429v1`, Lemma 3.1 (`main.tex:293-305`) states $\theta = (y')^{\ast}\delta$ for $(a, b, \mathrm{id}_{C'})$ without the minus sign; the literal unnegated identity is disproved in `Papers.arxiv_2206_11429.lemma3_1_unnegated_counterexample` and sharply repaired in `Papers.arxiv_2206_11429.exists_etriangleMorphism_id_of_homotopyCartesianWith` ($\theta = -(y')^{\ast}\delta$) and `Papers.arxiv_2206_11429.exists_etriangleMorphism_neg_id_of_homotopyCartesianWith`. Because the transposition step in `main.tex:386-425` carries a compensating sign, the main pasting theorem (Theorem 1.2 / Theorem 3.2) holds verbatim and is proved in full (`Papers.arxiv_2206_11429.homotopyCartesianWith_comp` and `Papers.arxiv_2206_11429.homotopyCartesian_comp`).

## Formalization Notes

- **Lemma 3.1 sign repair (`main.tex:293-355`, `arXiv:2206.11429v1`)**: Lemma 3.1 considers a homotopy cartesian square $(a, x, x', b)$ with differential $\theta \in \mathbb{E}(B', A)$ and an $\mathbb{E}$-triangle $A' \xrightarrow{x'} B' \xrightarrow{y'} C' \dashrightarrow^{\delta'}$, and asserts that setting $y = y' \circ b$ extends the square to a morphism of $\mathbb{E}$-triangles $(a, b, \mathrm{id}_{C'})$ from $A \xrightarrow{x} B \xrightarrow{y} C' \dashrightarrow^{\delta}$ to $A' \xrightarrow{x'} B' \xrightarrow{y'} C' \dashrightarrow^{\delta'}$ satisfying $\theta = (y')^{\ast}\delta$.
  - In the proof (`main.tex:319-355`), applying the dual of Nakaoka–Palu Proposition 3.17 first produces an $\mathbb{E}$-triangle $A \xrightarrow{x} B \xrightarrow{-y} C' \dashrightarrow^{-\delta}$ (with $y := y' \circ b$) and a morphism of $\mathbb{E}$-triangles $(a, b, -\mathrm{id}_{C'})$ satisfying $a_{\ast}(-\delta) = (-\mathrm{id}_{C'})^{\ast}\delta' = -\delta'$ and $(y')^{\ast}(-\delta) = \theta$, whereas `main.tex:343` omits the minus sign on $-\delta$ and writes $\theta = (y')^{\ast}\delta$ (and `main.tex:347,349` writes $C$ where $C'$ is intended).
  - Precomposing with $(\mathrm{id}_A, \mathrm{id}_B, -\mathrm{id}_{C'}) \colon (A \xrightarrow{x} B \xrightarrow{y} C', \delta) \xrightarrow{\sim} (A \xrightarrow{x} B \xrightarrow{-y} C', -\delta)$ yields $(a, b, \mathrm{id}_{C'})$ with $a_{\ast}\delta = \delta'$ and $\theta = -(y')^{\ast}\delta$, whereas keeping $(a, b, -\mathrm{id}_{C'})$ on $A \xrightarrow{x} B \xrightarrow{-y} C' \dashrightarrow^{-\delta}$ satisfies $\theta = (y')^{\ast}(-\delta)$.
  - Both sharp repairs are proved in `Papers/arxiv_2206_11429/HomotopyCartesian.lean`:
    - `Papers.arxiv_2206_11429.exists_etriangleMorphism_id_of_homotopyCartesianWith`: under the exact hypotheses of Lemma 3.1, there exists $\delta \in \mathbb{E}(C', A)$ realizing $A \xrightarrow{x} B \xrightarrow{b \gg y'} C'$ such that $(a, b, \mathrm{id}_{C'})$ is a morphism of $\mathbb{E}$-triangles and $\theta = -(y')^{\ast}\delta$.
    - `Papers.arxiv_2206_11429.exists_etriangleMorphism_neg_id_of_homotopyCartesianWith`: there exists $\delta \in \mathbb{E}(C', A)$ realizing $A \xrightarrow{x} B \xrightarrow{-(b \gg y')} C'$ such that $(a, b, -\mathrm{id}_{C'})$ is a morphism of $\mathbb{E}$-triangles and $\theta = (y')^{\ast}\delta$.
- **Transposition sign in the proof of Theorem 3.2 (`main.tex:385-425`, `arXiv:2206.11429v1`)**: In the proof of Theorem 3.2, the isomorphism diagram $(1_A, \left[\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\right], -\mathrm{id}_{B'})$ from $A \xrightarrow{[a, x]^T} A' \oplus B \xrightarrow{[x', -b]} B' \dashrightarrow^{\theta_L}$ to $A \xrightarrow{[x, a]^T} B \oplus A' \xrightarrow{[b, -x']} B'$ yields differential $-\theta_L = (-\mathrm{id}_{B'})^{\ast}\theta_L$ on the transposed square (`Papers.arxiv_2206_11429.isHomotopyCartesianWith_flip_iff`), whereas `main.tex:409,422` writes $\theta_L$. Because `main.tex:590-617` applies Lemma 3.1 without the minus sign from above, the two sign discrepancies cancel and Theorem 1.2 / Theorem 3.2 holds verbatim (`Papers.arxiv_2206_11429.homotopyCartesianWith_comp` and `Papers.arxiv_2206_11429.homotopyCartesian_comp`) with $x_{\ast}\theta_P = \theta_R$ and $(y')^{\ast}\theta_P = \theta_L$.
- **Disproof of unnegated Lemma 3.1**: The unnegated identity $\theta = (y')^{\ast}\delta$ for $(a, b, \mathrm{id}_{C'})$ under all standing and local hypotheses of Lemma 3.1 (`main.tex:293-305`) is explicitly disproved in `ofAbelian (ModuleCat.{0} ℤ)` by `Papers.arxiv_2206_11429.lemma3_1_unnegated_counterexample` (`Papers/arxiv_2206_11429/HomotopyCartesian.lean`, taking $A = B = \mathbb{Z}$, $A' = C' = \mathbb{Z}/3\mathbb{Z}$, $B' = \mathbb{Z}/9\mathbb{Z}$, $x = (\cdot 3)$, $x'([n]_3) = [3n]_9$, where $\theta \neq 0$ and $\delta' \neq 0$ correspond to $-3 \not\equiv +3 \pmod 9$ in $\mathrm{Ext}^1_{\mathbb{Z}}(\mathbb{Z}/9\mathbb{Z}, \mathbb{Z})$).

## Module Map

| File | Contents |
| :--- | :--- |
| `Papers/arxiv_2206_11429.lean` | Root module re-exporting `HomotopyCartesian` and `MainTheorem` |
| `Papers/arxiv_2206_11429/HomotopyCartesian.lean` | Section 1 abelian pullback/pushout/bicartesian characterizations, Definition 1.1 (`IsHomotopyCartesianWith`, `IsHomotopyCartesian`, isomorphism/transpose API), `ofAbelian`/`ofExactStructure`/`ofTriangulated` equivalences, Definition 2.2 terminology bridges, dual of Nakaoka–Palu Prop. 3.17 (`exists_noether_comp_dual`), repaired Lemma 3.1, and `lemma3_1_unnegated_counterexample` |
| `Papers/arxiv_2206_11429/MainTheorem.lean` | Theorem 1.2 / 3.2 (`homotopyCartesianWith_comp`, `homotopyCartesian_comp`), Remark 2.1 specializations (Quillen exact categories, triangulated categories, extension-closed subcategories), Remark 3.3 specializations (Mac Lane's abelian bicartesian pasting and Christensen–Frankland's triangulated differential pasting), and joint non-degenerate `ModuleCat.{0} ℤ` / `HomotopyCategory` witnesses |

## Upstream Extriangulated Prerequisites Used

- `PaperLib.CategoryTheory.Extriangulated.Defs`, `ExactSequence`: `CategoryTheory.ExtriangulatedStructure`, `exists_noether_comp`, opposite duality `S.op`, hom-ext exact sequences.
- `PaperLib.CategoryTheory.Extriangulated.Triangulated`: `ofTriangulated`, `ofHomotopyCategory`, and `ETriangle.toTriangleFunctor`.
- `PaperLib.CategoryTheory.Extriangulated.ExtensionClosed`: `IsExtensionClosed`, `restrictToExtensionClosed`, and `hasBinaryBiproducts_fullSubcategory`.
- `PaperLib.CategoryTheory.Extriangulated.ExactStructureBridge`: `ofExactStructure`, `ofAbelian`, and Yoneda `TauCeti.ExactStructure.Ext1` bridges.
