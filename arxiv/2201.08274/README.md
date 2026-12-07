# Formalization of `arXiv:2201.08274` — *On the number of constituents of products of characters*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical divergences or errata were encountered; the formalization follows the source preprint directly.

## Source & Attribution

- **Title**: *On the number of constituents of products of characters*
- **Authors**: Maria Loukaki, Alexander Moretó
- **Copyright**: Copyright © 2022 Maria Loukaki and Alexander Moretó (retained under the source license)
- **Source**: [arXiv:2201.08274v1](https://arxiv.org/abs/2201.08274) (publication date `2022-01-19`; journal reference: *Algebra Colloq.* 14, no. 2 (2007), 207–208; TeX source: `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legalcode: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2201_08274.lean`, `Papers/arxiv_2201_08274/*.lean`) and this documentation (`README.md`) are an AI-generated formalization adapted from the source preprint (repository Lean formalization licensed under Apache-2.0). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Root umbrella**: `Papers/arxiv_2201_08274.lean` (`Papers.arxiv_2201_08274`)
- **Status**: Complete, `sorry`-free formalization under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). No megatheorems or unproven axioms are used, and no proved theorem assumes an open conjecture as a hypothesis.
- **Modules**:
  - `Papers/arxiv_2201_08274/WreathStructure.lean` (662 lines): structural group theory of `RegularWreathProduct D Q` and $C_p \wr C_p = \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z}) \wr_r \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$, unique minimal normal subgroup $Z(C_p \wr C_p)$, bijection between $p$-tuples and base linear characters, conjugation shift, and induced irreducibility criterion.
  - `Papers/arxiv_2201_08274/ProductFormula.lean` (426 lines): `IsFaithfulChar` and unique-minimal-normal faithfulness test, general product decomposition for linear characters induced from a normal subgroup, prime-index abelian-normal irreducible classification (via Itô's theorem and Gallagher's theorem), and isomorphism transport.
  - `Papers/arxiv_2201_08274/MainTheorem.lean` (854 lines): faithful irreducible character classification on $C_p \wr C_p$, exact $p - 1$ constituent count for the Loukaki–Moretó product $\varphi\psi$ (`p ≥ 5`), `FDRep` and `TauCeti.PermutationWreathProduct` variants, refutation of Adan-Bante's conjecture for all primes $p \ge 5$, and formalization of the modified open question.

## Mathematical Overview

1. **Structure of $P = C_p \wr C_p$ (`WreathStructure.lean`)**:
   - Models $P = \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z}) \wr_r \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ using Mathlib's `RegularWreathProduct`, showing `IsPGroup p P`, $|P| = p^{p+1}$, and that the base group $A = \ker(\mathrm{rightHom})$ is elementary abelian of order $p^p$ and index $p$.
   - Proves that $Z(P) = \{(x, \dots, x) \mid x \in C_p\}$ has order $p$ and is contained in every nontrivial normal subgroup of $P$ (`center_le_of_normal_ne_bot_cyclicWreath`), making $Z(P)$ the unique minimal normal subgroup of $P$.
   - Constructs an explicit bijection `baseLinearCharEquiv` between $p$-tuples $i : \mathbb{Z}/p\mathbb{Z} \to \mathbb{Z}/p\mathbb{Z}$ and linear characters $A \to^\times \mathbb{C}^\times$, proves that conjugation by $g \in P$ shifts the tuple by `toAdd g.right`, proves that $\nu_i^P \in \mathrm{Irr}(P)$ if and only if $i$ is non-constant, and evaluates $\nu_i^P$ on the central generator as $p \varepsilon^{\sum_x i(x)}$.
2. **General Character Tools (`ProductFormula.lean`)**:
   - Proves Isaacs Lemma 5.11-style faithfulness detection on any finite group with a unique minimal normal subgroup (`isFaithfulChar_of_unique_min_normal`, `isFaithfulChar_mem_irreducibleCharacters_of_unique_min_normal_zpowers`).
   - Proves the product formula $(\lambda^G)(\mu^G) = \sum_{t \in G/N} ((t \cdot \lambda)\mu)^G$ for linear characters of a normal subgroup $N \trianglelefteq G$ (`character_indFDRep_ofLinearCharacter_mul`).
   - Proves that whenever an abelian normal subgroup $N \trianglelefteq G$ has prime index $p$, every non-linear $\chi \in \mathrm{Irr}(G)$ has degree $p$ and is induced from a non-invariant linear character of $N$ (`exists_indFDRep_ofLinearCharacter_of_normal_abelian_prime_index`).
3. **Counterexample & Open Question (`MainTheorem.lean`)**:
   - Proves the faithfulness criterion $\sum_x i(x) \not\equiv 0 \pmod{p}$ for non-constant $\nu_i^P \in \mathrm{Irr}(P)$ (`isFaithfulChar_indFDRep_baseLinearChar_iff`).
   - Takes $a = (1, 0, \dots, 0)$ (`tupleA p`) and $b = (1, 1, 0, \dots, 0)$ (`tupleB p`) for prime $p \ge 5$, proves their induced characters $\varphi, \psi$ are faithful and irreducible, decomposes $\varphi\psi$ into the $p$ induced irreducible characters $\nu_{v_r}^P$ (`tupleProd p r`), and proves that $r = 2$ and $r = -1$ ($p - 1$) give the unique conjugate pair (`character_indFDRep_tupleProd_eq_iff`), yielding `Nat.card (irreducibleConstituents ℂ (φ * ψ)) = p - 1` (`loukakiMoreto_theorem`, `loukakiMoreto_theorem_fdRep`, `loukakiMoreto_theorem_permWreath`).
   - Formalizes and refutes Adan-Bante's conjecture (`AdanBanteConjectureAt`, `AdanBanteConjecture`, `not_adanBanteConjectureAt`, `not_adanBanteConjecture`) for every prime $p \ge 5$, and formalizes the modified open question (`LoukakiMoretoQuestionAt`, `LoukakiMoretoQuestion`), proving it directly for $p = 2, 3$ and confirming that the $C_p \wr C_p$ witness attains equality $p - 1$ for $p \ge 5$.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Abstract & Intro: Adan-Bante conjecture (lines 79–84, 100–103) | `MainTheorem.lean` | `AdanBanteConjectureAt`, `AdanBanteConjecture`, `not_adanBanteConjectureAt`, `not_adanBanteConjecture` |
| Main Theorem (`\begin{thm}`, lines 105–109) | `MainTheorem.lean` | `loukakiMoreto_theorem`, `loukakiMoreto_theorem_fdRep`, `loukakiMoreto_theorem_permWreath` |
| Proof: $P = CA$, elementary abelian base group of order $p^p$ (lines 112–113) | `WreathStructure.lean` | `baseSubgroup`, `natCard_baseSubgroup_cyclicWreath`, `index_baseSubgroup_cyclicWreath`, `pow_prime_eq_one_baseSubgroup`, `isPGroup_cyclicWreath` |
| Proof: Non-linear $\chi \in \mathrm{Irr}(P)$ induced from $A$, degree $p$ (lines 113–115) | `ProductFormula.lean`, `MainTheorem.lean` | `exists_indFDRep_ofLinearCharacter_of_normal_abelian_prime_index`, `exists_baseLinearChar_of_characterDegree_gt_one_cyclicWreath` |
| Proof: Tuple bijection & $\nu^P \in \mathrm{Irr}(P)$ iff non-constant (lines 115–121) | `WreathStructure.lean` | `baseLinearChar`, `baseLinearCharEquiv`, `conjLinearChar_baseLinearChar`, `indFDRep_baseLinearChar_mem_irreducibleCharacters_iff` |
| Proof: $Z(P)$ unique minimal normal subgroup & Isaacs Lem. 5.11 faithfulness (lines 123–133) | `WreathStructure.lean`, `ProductFormula.lean`, `MainTheorem.lean` | `center_cyclicWreath_eq_range_diagHom`, `center_le_of_normal_ne_bot_cyclicWreath`, `isFaithfulChar_mem_irreducibleCharacters_of_unique_min_normal_zpowers`, `isFaithfulChar_indFDRep_baseLinearChar_iff` |
| Proof: Faithful pair $(1,0,\dots,0)$, $(1,1,0,\dots,0)$ & product constituent count $p - 1$ (lines 134–156) | `MainTheorem.lean` | `tupleA`, `tupleB`, `tupleProd`, `character_indFDRep_tupleA_mul_tupleB`, `irreducibleConstituents_tupleA_mul_tupleB`, `character_indFDRep_tupleProd_eq_iff`, `card_irreducibleConstituents_tupleA_mul_tupleB` |
| Open Question (`\begin{que}`, lines 165–170) | `MainTheorem.lean` | `LoukakiMoretoQuestionAt`, `LoukakiMoretoQuestion`, `loukakiMoretoQuestionAt_two`, `loukakiMoretoQuestionAt_three`, `loukakiMoreto_witness_satisfies_question` |
