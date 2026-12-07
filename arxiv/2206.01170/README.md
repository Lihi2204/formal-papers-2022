# Hermite's Identity and the Quadratic Reciprocity Law

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Franz Lemmermeyer's note *"Hermite's identity and the quadratic reciprocity law"* (`arXiv:2206.01170v1`).

## Source & Attribution

- **Title**: *Hermite's identity and the quadratic reciprocity law*
- **Author(s)**: Franz Lemmermeyer
- **Copyright**: Copyright © 2022 Franz Lemmermeyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.01170 (`arXiv:2206.01170v1`); arXiv math.HO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled mathematical definitions, lemmas, and proofs of `main.tex` (`arXiv:2206.01170v1`, lines 1–183 up to `\end{document}`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Proof faithfulness**: The paper's reasoning is formalized directly without appealing to pre-existing reciprocity or Hermite-identity theorems: Gauss's Lemma is proved in the $\lfloor 2qa/p \rfloor$ floor-sum form via the half-system product argument, transformed modulo $2$ to $\sum_{a \in A} \lfloor qa/p \rfloor$ using the floor reflection identity and pairing $a > p/4$ with $p - 2a$, Hermite's identity is proved via $1/n$-periodicity of the discrepancy function on $\mathbb{R}$, and $\mu + \nu = \frac{p-1}{2}\frac{q-1}{2}$ is deduced from Hermite's expansion to yield quadratic reciprocity.
- **Explicit standing hypotheses**: The standing distinctness condition `p ≠ q` (equivalently `(q : ZMod p) ≠ 0` when `p` and `q` are prime), tacitly assumed when forming $(\frac{q}{p})$ and $(\frac{p}{q})$ and dividing by $p$ and $q$, is stated explicitly where required. Hermite's identity is proved for all real numbers $x \in \mathbb{R}$ and all natural numbers $n \ge 1$ (generalizing the source's $x \ge 0$).

## Module Overview

| Module | Source Coverage (`main.tex`, `arXiv:2206.01170v1`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2206_01170/GaussHalfSystem.lean` | Half systems, product congruence, Gauss's Lemma, Lemma 2 (parity reduction), Eisenstein sum, `(Emn)` (lines 47–111) | `halfSystem`, `halfResidue`, `halfSign`, `halfFold`, `pow_mul_factorial_zmod`, `legendreSym_eq_prod_halfSign`, `floor_two_mul_sub_two_mul_floor`, `gaussFloorSum`, `gauss_lemma_floor`, `floor_intCast_sub_of_notMem_range`, `eisensteinFloorSum`, `gaussFloorSum_modEq_eisensteinFloorSum`, `legendreSym_eq_neg_one_pow_eisensteinFloorSum`, `legendreSym_mul_symm_eq_neg_one_pow` |
| `Papers/arxiv_2206_01170/HermiteReciprocity.lean` | Hermite's identity, Hermite expansion of $\mu, \nu$, $\mu + \nu = \frac{p-1}{2}\frac{q-1}{2}$, Quadratic Reciprocity Law, concrete checks (lines 115–163) | `hermiteDiscrepancy`, `hermiteDiscrepancy_add_inv`, `hermiteDiscrepancy_eq_zero_of_Ico`, `hermite_identity`, `floor_div_add_div_eq_zero`, `eisensteinFloorSum_eq_double_sum`, `floor_sub_add_one_add_symm`, `eisensteinFloorSum_add_symm`, `quadratic_reciprocity`, `quadratic_reciprocity_three_five`, `quadratic_reciprocity_three_seven` |
| `Papers/arxiv_2206_01170.lean` | Umbrella export | Imports `GaussHalfSystem` and `HermiteReciprocity` |
