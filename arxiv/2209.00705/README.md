# Formalization of arXiv:2209.00705v1 — *Finite groups with large Chermak-Delgado lattices*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Source Paper**: Georgiana Fasolă and Marius Tărnăuceanu, *Finite groups with large Chermak-Delgado
lattices* (`main.tex`, `arXiv:2209.00705v1`, September 1, 2022;
*Bulletin of the Australian Mathematical Society*, 2022, DOI: `10.1017/S0004972722000806`).  
**Umbrella Target**: `Papers.arxiv_2209_00705` (`Papers/arxiv_2209_00705.lean`).  
**Dependency Scope**: Built over `Mathlib`, `TauCeti`, and reusable `PaperLib` leaf modules
(`PaperLib.GroupTheory.Finite.ChermakDelgado.Basic`,
`PaperLib.GroupTheory.Finite.ChermakDelgado.MeasureImage`,
`PaperLib.GroupTheory.Order.FrobeniusCount`,
`PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup`,
`PaperLib.GroupTheory.SpecificGroups.Quaternion`, `PaperLib.GroupTheory.Finite.PCriterion`).

## Source & Attribution

- **Title**: *Finite groups with large Chermak-Delgado lattices*
- **Author(s)**: Georgiana Fasolă, Marius Tărnăuceanu
- **Copyright**: Copyright © 2022 Georgiana Fasolă, Marius Tărnăuceanu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.00705 (`arXiv:2209.00705v1`); DOI: https://doi.org/10.1017/S0004972722000806; Bulletin of the Australian Mathematical Society, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Highlights & Fidelity

Every formalizable theorem, auxiliary classification, lemma, and proof step in
`main.tex` (`arXiv:2209.00705v1`) is formalized faithfully over
Mathlib's canonical `Group G`, `Subgroup G`, `IsPGroup p G`, `Sylow p G`,
`Multiplicative (ZMod m)`, and `QuaternionGroup m`, together with the shared carrier
`ChermakDelgado G`:

- **Theorem 1.1(a)–(b) (`Papers.arxiv_2209_00705.natCard_eq_sub_one_iff`,
  `Papers.arxiv_2209_00705.natCard_eq_sub_two_iff`)**:
  Unconditionally classifies all finite groups $G$ with
  $\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - 1$ (iff $G \cong C_p$ for a
  prime $p$ or $G \cong Q_8$) and $\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - 2$
  (iff $G \cong C_{p^2}$ for a prime $p$). Truncated `ℕ`-subtraction is non-vacuous and exact
  since `0 < Nat.card (ChermakDelgado G)` (`Papers.arxiv_2209_00705.natCard_eq_sub_iff_add`).
- **Domain-Authentic Separation Witnesses (`section Witnesses` in `MainTheorem.lean`)**:
  Explicitly separates every branch of Theorem 1.1 across genuine intended-domain groups:
  $C_3$ (`Multiplicative (ZMod 3)`, abelian codimension $1$), $Q_8$ (`QuaternionGroup 2`,
  non-abelian codimension $1$), $C_9$ (`Multiplicative (ZMod 9)`, codimension $2$),
  $S_3$ (`Equiv.Perm (Fin 3)`, non-$p$-group with $\ge 4$ non-Chermak–Delgado subgroups), and
  $Q_{16}$ (`QuaternionGroup 4`, non-abelian $2$-group missing codimension $1$ and $2$).
- **Lemma 2.1 & Generalized Quaternion $2$-Groups (`Quaternion.lean`)**:
  For $Q_{2^n} \cong \mathrm{QuaternionGroup}\; (2^{n - 2})$ ($n \ge 3$), proves $m^*(Q_{2^n}) =
  2^{2n - 2}$ (`Papers.arxiv_2209_00705.maxChermakDelgadoMeasure_two_pow_sub_two`), explicitly
  determines all $6$ subgroups and $\mathcal{CD}(Q_8) = \{Q_8, \langle a_1 \rangle,
  \langle xa_0 \rangle, \langle xa_1 \rangle, \langle a_2 \rangle\}$ ($n = 3$) and
  $\mathcal{CD}(Q_{2^n}) = \{\langle a_1 \rangle\}$ ($n \ge 4$), and establishes Lemma 2.1(a)–(b)
  (`Papers.arxiv_2209_00705.natCard_chermakDelgado_eq_sub_one_iff`,
  `Papers.arxiv_2209_00705.natCard_chermakDelgado_ne_sub_two`).
- **External Pillars Proved under Standard Lean Axioms**:
  - **Theorem A** (`main.tex:92–94`, Burnside's unique-order-$p$-subgroup characterization): proved
    under standard Lean axioms in `PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup` and
    repackaged for $Q_{2^n}$ under `[Nontrivial P]` alongside a compiling disproof of the unguarded
    statement (see `## Formalization Notes`).
  - **Theorem B** (`main.tex:103–108`, Tărnăuceanu's measure-image lower bound): proved under
    standard Lean axioms in `PaperLib.GroupTheory.Finite.ChermakDelgado.MeasureImage` and
    wrapped as `Papers.arxiv_2209_00705.natCard_range_chermakDelgadoMeasure_ge_sylow_center`
    (`Preliminaries.lean`).
  - **Order-$p$ subgroup congruence modulo $p$** (`main.tex:163`) and **interval nilpotency**
    (`main.tex:208`, Proposition / Corollary 2 of [11]): both proved under standard Lean axioms in
    `PaperLib` (`Group.natCard_subgroup_eq_prime_modEq_one` and
    `Group.isNilpotent_of_center_le_imp_isChermakDelgado`).

## Module Architecture

| Module | Source Coverage |
| :--- | :--- |
| `PaperLib/GroupTheory/Finite/ChermakDelgado/MeasureImage.lean` | $\mathcal{CD}(M(G)) \simeq_o \mathcal{CD}(G)$, interval nilpotency (`Group.isNilpotent_of_center_le_imp_isChermakDelgado`), Theorem B (`Group.one_add_sum_sylow_center_le_natCard_range_chermakDelgadoMeasure`), proper sublattice theorem (`ChermakDelgado.natCard_lt_natCard_subgroup_of_nontrivial`), and $S_3$ / $Q_8$ witnesses. |
| `PaperLib/GroupTheory/Order/FrobeniusCount.lean` | Frobenius's theorem and order-$p$ subgroup congruence `Group.natCard_subgroup_eq_prime_modEq_one` ($\equiv 1 \pmod p$). |
| `PaperLib/GroupTheory/Order/TSolvable/BurnsidePGroup.lean` | Burnside's unique-order-$p$-subgroup theorem (`IsPGroup.existsUnique_subgroup_card_eq_prime_iff`) and $C_1$ sharpness counterexample. |
| `Papers/arxiv_2209_00705/Preliminaries.lean` | Guarded `ℕ`-subtraction, isomorphism congruence, complement & measure-image bounds, abelian/cyclic evaluations, Theorem A disproof + sharp repaired theorem, and Theorem B specializations for $\lvert \mathrm{Im}(m_G) \rvert \in \{2, 3\}$. |
| `Papers/arxiv_2209_00705/Quaternion.lean` | Complete Chermak–Delgado measure/lattice analysis for $Q_{2^n}$ ($n \ge 3$) and Lemma 2.1(a)–(b). |
| `Papers/arxiv_2209_00705/MainTheorem.lean` | Full proof of Theorem 1.1(a)–(b) (`natCard_eq_sub_one_iff`, `natCard_eq_sub_two_iff`) and five domain-authentic positive/negative separation witnesses. |
| `Papers/arxiv_2209_00705.lean` | Package umbrella re-exporting `Preliminaries`, `Quaternion`, and `MainTheorem`. |

## Formalization Notes

- **Theorem A nontriviality hypothesis (`main.tex:92–94`,
  `arXiv:2209.00705v1`)**: Theorem A states that a finite $p$-group has a unique subgroup of
  order $p$ if and only if it is either cyclic or a generalized quaternion $2$-group, leaving the
  nontriviality hypothesis $\lvert P \rvert > 1$ implicit. For the trivial group
  $P = \mathrm{Multiplicative}(\mathbb{Z}/1\mathbb{Z})$ and $p = 2$, $P$ is a cyclic $2$-group
  (satisfying the right-hand side) yet has no subgroup of order $2$.
  `Papers.arxiv_2209_00705.not_theoremA_unguarded` records this counterexample to the unguarded
  statement under standard Lean axioms, and
  `Papers.arxiv_2209_00705.existsUnique_subgroup_card_eq_prime_iff_isCyclic_or_quaternion_two_pow`
  establishes the sharp equivalence under `[Nontrivial P]`. Whenever Theorem A is invoked in the
  proof of Theorem 1.1(a)–(b), $\lvert Z(G) \rvert = p > 1$ already implies `[Nontrivial G]`, so
  the paper's main classification Theorem 1.1(a)–(b) is unaffected.
- **Generalized quaternion indexing (`main.tex:96–99`)**: The paper indexes $Q_{2^n}$ ($n \ge 3$)
  by order $2^n$, whereas Mathlib's `QuaternionGroup m` has order $4m$. Thus $Q_{2^n}$ corresponds
  faithfully to `QuaternionGroup (2 ^ (n - 2))` for $n \ge 3$
  (`Papers.arxiv_2209_00705.natCard_two_pow_sub_two`), with $Q_8$ corresponding to
  `QuaternionGroup 2`.
- **Open Problem (`main.tex:112`)**: *"Determine the finite groups $G$ such that
  $|{\cal CD}(G)|=|L(G)|-k$, where $k\geq 3$"* is posed as an open research question for future
  work rather than a proved claim of the paper, and is therefore outside the formalized theorems.
