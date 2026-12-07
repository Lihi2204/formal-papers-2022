# Extensions and Congruences of Partial Lattices (`arXiv:2201.06046v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Chajda and Helmut Länger, *Extensions and congruences of partial
lattices* (`arXiv:2201.06046v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The following discrepancies in the compiled source `main.tex`
(`arXiv:2201.06046v1`) were identified during formalization and verified with counterexamples and
repairs in `Papers/arxiv_2201_06046/Example34.lean`:

1. **Example 3.4 (Figures 2 and 3, `main.tex` lines 377–420)**:
   - *Source statement*: The paper states that the four-element partial lattice
     $\mathbf{L}_1 = \{0, a, b, c\}$ depicted in Figure 2 ($0 < a$, $0 < b < c$, with $a$
     incomparable to $b$ and $c$) is a partial sublattice of the four-element diamond lattice
     $\mathbf{L}_2 = \{0, a, b, c\}$ depicted in Figure 3 ($0 < a, b < c$), with
     $\mathrm{id}_{L_1}$ a non-closed homomorphism from $\mathbf{L}_1$ to $\mathbf{L}_2$.
   - *Discrepancy*: Under the vertex identification of Figures 2 and 3, $\mathrm{id}_{L_1}$
     preserves all defined partial joins (`ex34Incl_map_psup`), but the partial meet $a \wedge c$
     is already defined in $\mathbf{L}_1$ with $a \wedge_{\mathbf{L}_1} c = 0$ (as
     $L_{\mathbf{L}_1}(a, c) = \{0\}$), whereas in $\mathbf{L}_2$ we have $a < c$ and hence
     $a \wedge_{\mathbf{L}_2} c = a \ne 0$. Consequently, $\mathrm{id}_{L_1}$ does not preserve
     $a \wedge c$, and $\mathbf{L}_1$ is not a partial sublattice of $\mathbf{L}_2$ under this
     embedding (`not_exists_hom_ex34Incl`, `not_isPartialSublattice_range_ex34Incl`). The main
     conclusions of Example 3.4—namely $\mathbf{L}_1^* \simeq_o \mathbf{N}_5$
     (`twoPointExtEx34L1OrderIsoPentagonN5`), $\mathbf{L}_2^* \simeq_o \mathbf{L}_2$
     (`twoPointExtEx34L2OrderIsoSelf`), and $|L_1^*| = 5 > 4 = |L_2^*|$
     (`not_exists_injective_twoPointExt_ex34`)—all hold unconditionally.

2. **Section 6 Conclusion (`main.tex` line 1004)**:
   - *Source statement*: Regarding strong distributivity and strong modularity of partial lattices,
     the paper writes that for a finite antichain $\mathbf{L}$ of $n \ge 3$ elements, $\mathbf{L}$
     trivially satisfies the strong distributive identity while "its two-point extension
     $\mathbf{L}^*$ is isomorphic to the non-modular lattice $\mathbf{M}_n$."
   - *Discrepancy*: For any antichain $\mathbf{L}$ of $n \ge 3$ elements, the two-point extension
     $\mathbf{L}^* \cong \mathbf{M}_n$ (an antichain of $n$ atoms with adjoined $0$ and $1$) is
     **non-distributive** (`not_distribLattice_twoPointExt_antichain`,
     `not_distribLattice_twoPointExt_antichain_fin`), but it **is modular**
     (`isModularLattice_twoPointExt_antichain`), because every pair $x \le z$ in $\mathbf{M}_n$
     satisfies $x = 0$, $z = 1$, or $x = z$.
   - *Repair*: To demonstrate that strong modularity is also not preserved by two-point
     extensions, `Papers/arxiv_2201_06046/Example34.lean` formalizes the four-element partial
     lattice `TwoChainsPartialLattice` of two disjoint two-element chains ($a_0 < a_1$ and
     $b_0 < b_1$), proving that it satisfies `IsStronglyModular`
     (`isStronglyModular_twoChainsPartialLattice`) while its two-point extension contains a
     pentagon $\mathbf{N}_5$ and fails modularity (`not_isModularLattice_twoPointExt_twoChains`).

## Source & Attribution

- **Title**: *Extensions and congruences of partial lattices*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2022 Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.06046 (`arXiv:2201.06046v1`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, theorems, remarks, and worked finite examples in
Sections 1–6 of `arXiv:2201.06046v1` under standard Lean axioms:

- **Section 1 (`PartialSignature.lean`)**: Partial algebras of an arbitrary similarity type
  `arity : I → ℕ`, strict partial term evaluation, existence equality $p \stackrel{e}{=} q$, weak
  identities $p \stackrel{w}{\approx} q$, strong identities $p \stackrel{s}{\approx} q$, regular
  identities, homomorphisms, closed homomorphisms, isomorphisms, weak subalgebras, subalgebras,
  and the one-point extension $\bar{\mathbf{A}}$ preserving strong regular identities.
- **Section 2 (`PartialLattice.lean`)**: Partial lattices $(L, \vee, \wedge)$, weak absorption
  (Lemma 2.2(i)), strong absorption upgrade to total lattices (Lemma 2.2(ii)), induced partial
  order $\le$, lower and upper bound properties, partially lattice-ordered sets, the six-element
  bowtie poset counterexample (Example 2.3 / Figure 1), and the mutual inverse functors $\mathbb{P}$
  and $\mathbb{L}$ (Theorem 2.4).
- **Section 3 (`TwoPointExtension.lean`, `Example34.lean`)**: The similarity type $(2, 2)$ bridge
  between partial lattices and partial algebras, absorption/distributivity/modularity terms, the
  two-point extension $\mathbf{L}^*$ (Definition 3.1), its lattice structure and operational
  characterizations (Lemma 3.2), partial sublattice inclusion and total collapse, restriction and
  extension of closed homomorphisms (Theorem 3.3), and Example 3.4 (Figures 2–3,
  $\mathbf{L}_1^* \simeq_o \mathbf{N}_5$).
- **Section 4 (`Congruence.lean`)**: Congruences $E \in \mathrm{Con}\,\mathbf{L}$ characterized by
  $\Theta(E) \cap L^2 = E$ (Definition 4.1), the complete lattice $(\mathrm{Con}\,\mathbf{L}, \subseteq)$
  (Lemma 4.2), explicit piecewise quotient join/meet formulas (Lemma 4.3 and Remark 4.4), the
  quotient partial lattice $\mathbf{L}/E$ (Theorem 4.5), quotient homomorphisms and closedness
  criteria (Lemma 4.6), the Homomorphism Theorem $\mathbf{L}_1/(\ker h) \cong \mathrm{im}\,h$
  (Theorem 4.7), and the lattice isomorphism $(\mathbf{L}/E)^* \simeq_o \mathbf{L}^*/\Theta(E)$
  (Theorem 4.8).
- **Sections 5–6 (`Examples.lean`, `Example34.lean`)**: Worked finite examples illustrating
  congruences and quotient partial lattices across Figures 4–18 (Examples 5.1–5.4), together with
  the Section 6 analysis of strong distributivity and strong modularity under two-point
  extensions (see `## Formalization Notes` for two minor statement discrepancies in Example 3.4 and Section 6).

## Module Map

- `Papers/arxiv_2201_06046.lean`: Root umbrella module importing all paper submodules.
- `Papers/arxiv_2201_06046/PartialSignature.lean`: Section 1 general partial algebras and
  one-point extensions.
- `Papers/arxiv_2201_06046/PartialLattice.lean`: Section 2 partial lattices and partially
  lattice-ordered sets.
- `Papers/arxiv_2201_06046/TwoPointExtension.lean`: Sections 1–2 signature bridge and Section 3
  two-point extensions and homomorphism extension/restriction.
- `Papers/arxiv_2201_06046/Example34.lean`: Example 3.4 (Figures 2–3) and Section 6 distributivity
  and modularity counterexamples.
- `Papers/arxiv_2201_06046/Congruence.lean`: Section 4 congruences, quotient partial lattices,
  Homomorphism Theorem, and $(\mathbf{L}/E)^* \simeq_o \mathbf{L}^*/\Theta(E)$.
- `Papers/arxiv_2201_06046/Examples.lean`: Section 5 Examples 5.1–5.4 (Figures 4–18).
- `## Formalization Notes`: Formalization notes and counterexamples for Example 3.4 and
  Section 6.
