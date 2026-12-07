# Counterexample to a Conjecture About Dihedral Quandle (`arXiv:2205.15024`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Saikat Panja and Sachchidanand Prasad, *Counterexample to a conjecture about dihedral quandle* (`arXiv:2205.15024`, `main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Counterexample to a conjecture about dihedral quandle*
- **Author(s)**: Saikat Panja, Sachchidanand Prasad
- **Copyright**: Copyright © 2022 Saikat Panja, Sachchidanand Prasad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.15024 (`arXiv:2205.15024v1`); DOI: https://doi.org/10.18514/MMN.2024.4383; Published (math.GR, DOI 10.18514/MMN.2024.4383)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`; applies to the Lean 4 formalization code and documentation in this repository).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- **Namespace & umbrella module**: [`Papers/arxiv_2205_15024.lean`](Papers/arxiv_2205_15024/) (`Papers.arxiv_2205_15024`, with all paper declarations strictly inside `namespace Papers.arxiv_2205_15024`).
- **Canonical mathematical carriers**:
  - `Mathlib.Algebra.Quandle`: `Shelf`, `Rack`, `Quandle`, and `Quandle.Dihedral n`.
  - `PaperLib.Algebra.QuandleRing.Basic`: `QuandleRing k S`, basis `of k x`, coordinates `coeff`, and augmentation homomorphism `augmentation k S`.
  - `PaperLib.Algebra.QuandleRing.Augmentation`: `augmentationIdeal k S`, free basis `augmentationBasis k x₀`, submodule multiplication `mulSubmodule`, left-associated powers `augmentationIdealPow k S n`, and consecutive quotients `augmentationIdealQuotient k S n`.

| Module | Source section | Key Lean declarations (`Papers.arxiv_2205_15024.*`) |
| :--- | :--- | :--- |
| [`DihedralStructure.lean`](Papers/arxiv_2205_15024/DihedralStructure.lean) | Section 1 (Proposition A, Bardakov–Passi–Singh Conjecture 6.5) & Section 2 (Lemma 2.2, Lemma 2.3) | `augmentationIdealBasis`, `augmentationIdeal_linearIndependent_sub`, `augmentationIdeal_hasBasis_sub`, `DihedralAugmentationConjectureOdd`, `DihedralAugmentationConjectureEven`, `DihedralAugmentationConjecture`, `dihedralElem`, `dihedralAugmentationBasis`, `dihedralElem_mul_dihedralElem`, `dihedralElem_mul_half`, `dihedralElem_mul_add_half`, `mulSubmodule_augmentationIdeal_dihedral_two_mul`, `augmentationIdealPow_dihedral_two_mul_two` |
| [`Counterexample.lean`](Papers/arxiv_2205_15024/Counterexample.lean) | Section 2 (Theorem 2.1) | `e8`, `u8`, `delta2Basis`, `v8`, `delta3Basis`, `v8_zero_eq`–`v8_five_eq`, `e8_two_mul_e8_three`, `u8_three_mul_e8_one`, `delta2QuotMap`, `surjective_delta2QuotMap`, `ker_delta2QuotMap_eq`, `augmentationIdealQuotientDihedralEightLinearEquiv`, `augmentationIdealQuotientDihedralEightEquiv`, `card_augmentationIdealQuotient_dihedralEight`, `not_dihedralAugmentationConjectureEven`, `not_dihedralAugmentationConjecture` |

## Formalization Notes

All formalizable theorem, lemma, proposition, and conjecture statements in `sec_intro.tex` and `sec_counterexample.tex` (`arXiv:2205.15024`) hold verbatim as stated, with no statement-level repairs required.

For traceability, the proof of Theorem 2.1 in `sec_counterexample.tex` (`arXiv:2205.15024`) contains minor arithmetic/transcription slips in displayed intermediate tables and basis presentations that do not affect the theorem or its conclusion ($\Delta^2(\mathrm{R}_8) / \Delta^3(\mathrm{R}_8) \cong \mathbb{Z}_4 \oplus \mathbb{Z}_4$ of order $16$):

1. **Table 1 (`sec_counterexample.tex:45`, entry $(e_2, e_3)$)**: prints $-2e_6$ instead of $e_4 - 2e_6$ (in `u8` coordinates, $u_4 - u_6$; verified in `Papers.arxiv_2205_15024.e8_two_mul_e8_three`). Note that $u_4 = e_4 + 2e_6$ and $u_6 = 4e_6$ in $\mathcal{B}_2$ (`sec_counterexample.tex:63–64`) remain exact generators and agree with the true product $e_2 \cdot e_3 = e_4 - 2e_6$.
2. **Table 2 (`sec_counterexample.tex:78`, entry $(u_4, e_1)$)**: prints $-5e_2 - e_4 + e_6$ instead of $-5e_2 + e_4 + e_6$ (verified in `Papers.arxiv_2205_15024.u8_three_mul_e8_one`). Again, $\mathcal{B}_3$ (`sec_counterexample.tex:90–91`) remains an exact $\mathbb{Z}$-basis of $\Delta^3(\mathrm{R}_8)$.
3. **Presentation of $\mathcal{B}_3$ in terms of $\mathcal{B}_2$ (`sec_counterexample.tex:96–100`)**:
   - Line 96 prints $v_1 = u_1 + 2u_4 - u_5 - u_6$, omitting $+u_3$; the exact identity is $v_1 = u_1 + u_3 + 2u_4 - u_5 - u_6$ (`Papers.arxiv_2205_15024.v8_zero_eq`).
   - Line 97 prints $v_2 = u_2 - u_3 - u_4 + 2u_5 + u_6$; the exact identity is $v_2 = u_2 - u_3 - 3u_4 + 2u_5 + 2u_6$ (`Papers.arxiv_2205_15024.v8_one_eq`).
   - Line 99 prints $v_4 = 2u_4 - u_6$; the exact identity is $v_4 = -2u_4 + u_6$ (`Papers.arxiv_2205_15024.v8_three_eq`).
   - Line 100 prints $v_5 = -4u_5$, omitting $-2u_6$; the exact identity is $v_5 = -4u_5 - 2u_6$ (`Papers.arxiv_2205_15024.v8_four_eq`).
4. **Quotient basis simplification (`sec_counterexample.tex:105–113`)**: inherits the presentation slips above and rewrites the quotient $(\mathbb{Z}u_4 \oplus \mathbb{Z}u_6) / (\mathbb{Z}(2u_4 - u_6) \oplus \mathbb{Z}(2u_6))$ as $(\mathbb{Z}u_4 \oplus \mathbb{Z}u_6) / (\mathbb{Z}u_4 \oplus \mathbb{Z}(4u_6))$, which are distinct submodules of $\mathbb{Z}u_4 \oplus \mathbb{Z}u_6$ (though both give quotients isomorphic to $\mathbb{Z}_4$, e.g. under swapping $u_4$ and $u_6$ in the quotient). Using the exact presentation (`Papers.arxiv_2205_15024.v8_zero_eq`–`Papers.arxiv_2205_15024.v8_five_eq`), $v_5 + v_6 = -4u_5$ decouples $u_5$, and $(x_0, \dots, x_5) \mapsto (-x_1 + x_3 + 2x_5, -x_0 + 2x_2 + x_4) \pmod{4}$ establishes $\Delta^2(\mathrm{R}_8) / \Delta^3(\mathrm{R}_8) \cong \mathbb{Z}_4 \oplus \mathbb{Z}_4$ of cardinality $16$ (`Papers.arxiv_2205_15024.augmentationIdealQuotientDihedralEightEquiv`, `Papers.arxiv_2205_15024.card_augmentationIdealQuotient_dihedralEight`).

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2205_15024
```
