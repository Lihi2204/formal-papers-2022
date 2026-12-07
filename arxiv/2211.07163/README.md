# Strongly Continuous Domains

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yinglong Song and Jinbo Yang, *Strongly Continuous Domains*.

## Source & Attribution

- **Title**: *Strongly Continuous Domains*
- **Author(s)**: Yinglong Song, Jinbo Yang
- **Copyright**: Copyright © 2022 Y. Song, J. Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07163 (`arXiv:2211.07163v2`); DOI: https://doi.org/10.46298/entics.10312; *Electronic Notes in Theoretical Informatics and Computer Science*, Volume 2 — Proceedings of ISDT 9 (March 21, 2023), `entics:10312`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2211_07163.lean`, `Papers/arxiv_2211_07163/*.lean`) and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint by translating and formally proving its mathematical definitions, theorems, and examples in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, remark, lemma, proposition, theorem, corollary, and separating example in `Strongly_continuous_domains.tex` (`arXiv:2211.07163`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no extra axioms, and no megatheorem pillars or conditional conjecture hypotheses.

Three compiled-source statement discrepancies are documented in [Formalization Notes](#formalization-notes), each paired with a compiling counterexample on intended-domain posets and the corresponding repaired statement:

1. Section 2 (Proposition 2): the inclusion $\upsilon(L) \subseteq \sigma^s(L)$ fails at $\emptyset$ on the Xu--Zhao poset; all basic upper-open sets lie in $\sigma^s(L)$ and $\upsilon(L) \subseteq \sigma_s(L) \subseteq \sigma(L)$ holds unconditionally.
2. Section 4 (Proposition 8(1)): the English statement swaps $\forall x \in U$ and $\exists u \in U$; the paper's proof and our formalization establish the pointwise condition $\forall x \in U,\, \exists u \in U,\, x \in \Uparrow_s u$.
3. Section 4 (Lemma 2, Proposition 9(1)): excluding the trivial extremal elements $\bot$/$\top$ (via `SupPrime` / `InfPrime`) and requiring $A$ closed and nonempty yields the exact equivalences.

## Section-to-Module Map

All declarations in `Papers/arxiv_2211_07163/*.lean` reside inside `namespace Papers.arxiv_2211_07163`.

| Paper section / items | Lean module(s) | Key declarations |
| :--- | :--- | :--- |
| Section 2: continuous & hypercontinuous domains, $C$-spaces, Proposition 1, Theorem 1 | `PaperLib/Topology/DomainTopology/CSpace.lean`, `PaperLib/Topology/Order/Hypercontinuous.lean` | `TopologicalSpace.IsCSpace`, `TopologicalSpace.isCSpace_iff_nonempty_completelyDistribLatticeOpens`, `Order.UpperBelow`, `Order.IsHypercontinuous`, `Topology.IsScott.isCSpace_iff_isContinuousPreorder`, `Topology.IsUpper.isCSpace_iff_isHypercontinuous` |
| Section 2: prime-continuous lattices, Theorem 2 (GHK complete distributivity) | `PaperLib/Order/WedgeBelow/Basic.lean`, `PaperLib/Order/CompleteLattice/CompletelyDistributive.lean` | `Order.WedgeBelow`, `Order.IsPrimeContinuous`, `Order.HasEnoughSupPrimes`, `Order.completelyDistribLattice_tfae` |
| Section 2: strong Scott open sets $\sigma^s(L)$, strong Scott topology $\sigma_s(L)$, Proposition 2 (topology comparison) | `Papers/arxiv_2211_07163/Defs.lean`, `Papers/arxiv_2211_07163/StrongScott.lean` | `IsStronglyScottOpen`, `strongScott`, `WithStrongScott`, `isStronglyScottOpen_compl_lowerClosure_of_finite`, `strongScott_le_upper`, `scott_le_strongScott` |
| Section 3: Definition 5, Xu--Mao local way-below (Definition 6), $\ll_s$ (Definition 7), Remark 1, Proposition 3, Theorem 3, Proposition 4, Proposition 5 | `Papers/arxiv_2211_07163/Defs.lean`, `Papers/arxiv_2211_07163/StrongScott.lean` | `IsStronglyContinuous`, `LocalWayBelow`, `StrongWayBelow`, `isStronglyContinuous_iff_strongWayBelow`, `StrongWayBelow.exists_strongWayBelow_of_le_isLUB`, `StrongWayBelow.exists_between` |
| Section 3: Lemma 1, Theorem 4, Theorem 5 | `PaperLib/Topology/Order/Hypercontinuous.lean`, `Papers/arxiv_2211_07163/StrongScott.lean` | `Order.isHypercontinuous_tfae`, `isHypercontinuous_tfae_strongScott`, `isStronglyContinuous_tfae_scott` |
| Section 3: Example 1, Example 2, joint non-vacuity & counterexamples | `PaperLib/Topology/Order/CompleteSemilattice.lean`, `Papers/arxiv_2211_07163/Examples.lean` | `FlatNat.isStronglyContinuous_and_not_isHypercontinuous`, `FlatNat.joint_nonvacuity`, `XuZhaoPoset`, `XuZhaoPoset.isContinuousPreorder_and_not_isStronglyContinuous`, `XuZhaoPoset.not_upper_subset_stronglyScottOpen` |
| Section 4: Proposition 6, Proposition 7, Proposition 8, Lemma 2 | `Papers/arxiv_2211_07163/StrongScott.lean`, `Papers/arxiv_2211_07163/StrongTopologies.lean`, `PaperLib/Topology/Order/Hypercontinuous.lean` | `IsStrongScott.closure_singleton`, `IsStrongScott.instT0Space`, `IsStrongScott.mem_interior_Ici_iff_strongWayBelow`, `IsStrongScott.isTopologicalBasis_strongWayBelowIoi`, `TopologicalSpace.isIrreducible_isClosed_tfae` |
| Section 4: $\mathrm{SOFilt}(L)$ (Definition 8), Proposition 9, Corollaries 1--2 (sobriety & local compactness), Theorem 6, Corollary 3 (hypercontinuous semilattice) | `Papers/arxiv_2211_07163/Defs.lean`, `Papers/arxiv_2211_07163/StrongTopologies.lean` | `strongScottOpenFilters`, `WithStrongScott.supPrime_opens_iff_mem_strongScottOpenFilters`, `WithStrongScott.exists_eq_compl_Iic_of_infPrime`, `IsStrongScott.locallyCompact_quasiSober_and_t0Space`, `isStronglyContinuous_tfae`, `isStronglyContinuous_tfae_of_isCompleteSemilattice`, `isHypercontinuous_iff_isLUB_nonemptyInf` |
| Section 4: strong Lawson topology $\lambda_s(L)$ (Definition 9), Lemma 3, Theorem 7, Theorem 8, Corollary 4 (compact Hausdorff), Proposition 10 (strongly Scott-continuous maps), Proposition 11 (retracts) | `PaperLib/Topology/Order/CompleteSemilattice.lean`, `Papers/arxiv_2211_07163/StrongLawson.lean` | `Topology.IsLawson.compact_and_t1_of_isCompleteSemilattice`, `strongLawson`, `WithStrongLawson`, `IsStrongLawson.compact_and_t1_of_isCompleteSemilattice`, `IsStrongLawson.t2Space`, `IsStrongLawson.compact_and_t2_of_isCompleteSemilattice`, `stronglyScottContinuous_tfae_of_semilatticeSup`, `isDirectedComplete_and_isStronglyContinuous_of_retract` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2211_07163
```

## Formalization Notes

The notes below refer to the compiled LaTeX source
`Strongly_continuous_domains.tex` of Yinglong Song and Jinbo Yang,
*Strongly Continuous Domains* (`arXiv:2211.07163`, published in *ENTICS* Vol. 2, ISDT 9,
`entics:10312`, DOI `10.46298/entics.10312`). All formalization items below are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Upper topology vs. strongly Scott open basis (Section 2, Proposition 2, $\upsilon(L) \subseteq \sigma^s(L) \subseteq \sigma_s(L) \subseteq \sigma(L)$, lines 130--132)

### Statement discrepancy

Section 2 defines $U \subseteq L$ to be *strongly Scott open* ($U \in \sigma^s(L)$) when $U = \uparrow U$ and for every directed subset $D \subseteq L$ and every $x \in L$, $\bigcap_{d \in D} \uparrow d \cap \uparrow x \subseteq U$ implies $\uparrow d \cap \uparrow x \subseteq U$ for some $d \in D$, and defines $\sigma_s(L)$ to be the topology generated by $\sigma^s(L)$ as a basis. Proposition 2 immediately following asserts for an arbitrary poset $L$ that
$$\upsilon(L) \subseteq \sigma^s(L) \subseteq \sigma_s(L) \subseteq \sigma(L).$$

While every basic upper-open set $L \setminus \downarrow F$ (for finite $F \subseteq L$) belongs to $\sigma^s(L)$, and therefore the topology inclusion $\upsilon(L) \subseteq \sigma_s(L) \subseteq \sigma(L)$ holds, an arbitrary union of basic upper-open sets in $\upsilon(L)$ need not satisfy the strongly Scott open condition. In particular, the empty union $\emptyset \in \upsilon(L)$ fails to belong to $\sigma^s(L)$ whenever $L$ contains a directed subset $D$ and an element $x$ such that $\bigcap_{d \in D} \uparrow d \cap \uparrow x = \emptyset$ while $\uparrow d \cap \uparrow x \neq \emptyset$ for every $d \in D$.

### Counterexample

On the continuous directed-complete poset $L$ of Example 2 (`Papers.arxiv_2211_07163.XuZhaoPoset`, lines 274--280), take $D = \{a_n : n \in \mathbb{N}\}$ and $x = b$. Then $\bigcap_{d \in D} \uparrow d \cap \uparrow b = \uparrow \omega_0 \cap \uparrow b = \emptyset \subseteq \emptyset$, whereas $\uparrow a_n \cap \uparrow b = \{\omega_k : k \ge n\}$ is nonempty (containing $\omega_n$) for every $n$. Hence $\emptyset \in \upsilon(L) \setminus \sigma^s(L)$.

- Compiling counterexample in Lean:
  - `Papers.arxiv_2211_07163.XuZhaoPoset.isOpen_upper_empty_and_not_isStronglyScottOpen` (`Papers/arxiv_2211_07163/Examples.lean`)
  - `Papers.arxiv_2211_07163.XuZhaoPoset.not_upper_subset_stronglyScottOpen` (`Papers/arxiv_2211_07163/Examples.lean`)

### Repaired statement

Every subbasic and finite-intersection basic upper-open set belongs to $\sigma^s(L)$, and the topology inclusions $\upsilon(L) \subseteq \sigma_s(L) \subseteq \sigma(L)$ together with $\sigma^s(L) \subseteq \sigma_s(L) \subseteq \sigma(L)$ hold on every preorder $L$ (which is all that downstream proofs in Sections 3 and 4 require):

- `Papers.arxiv_2211_07163.isStronglyScottOpen_compl_Iic` (`Papers/arxiv_2211_07163/StrongScott.lean`)
- `Papers.arxiv_2211_07163.isStronglyScottOpen_compl_lowerClosure_of_finite` (`Papers/arxiv_2211_07163/StrongScott.lean`)
- `Papers.arxiv_2211_07163.strongScott_le_upper` (`Papers/arxiv_2211_07163/StrongScott.lean`)
- `Papers.arxiv_2211_07163.isOpen_strongScott_of_isStronglyScottOpen` (`Papers/arxiv_2211_07163/Defs.lean`)
- `Papers.arxiv_2211_07163.scott_le_strongScott` (`Papers/arxiv_2211_07163/StrongScott.lean`)

---

### 2. Quantifier order in the strong Scott openness characterization (Section 4, Proposition 8(1), line 323)

### Statement discrepancy

Proposition 8(1) states for a strongly continuous domain $L$ and an upper set $U = \uparrow U$:
> "$U \in \sigma_s(L)$ iff there is a $u \in U$ such that $x \in \Uparrow_s u$ for all $x \in U$."

Read literally, this places $\exists u \in U$ outside $\forall x \in U$, which would require every strong Scott open set to lie inside a single cone $\Uparrow_s u$ with $u \in U$. The paper's own proof on line 330 begins "For each $x \in U$, ... Therefore there exists $u \in U$ such that $x \in \Uparrow_s u$," establishing the pointwise quantifier order $\forall x \in U,\, \exists u \in U,\, x \in \Uparrow_s u$. On the strongly continuous domain `Order.FlatNat` (Example 1), the strong Scott open set $U = \{e_0, e_1\}$ has no single $u \in U$ with $U \subseteq \Uparrow_s u$, since $\Uparrow_s e_0 = \{e_0\}$ and $\Uparrow_s e_1 = \{e_1\}$.

### Counterexample

In `Order.FlatNat`, $\Uparrow_s (\mathrm{elem}\, 0) = \{\mathrm{elem}\, 0\}$ and $\Uparrow_s (\mathrm{elem}\, 1) = \{\mathrm{elem}\, 1\}$ are both strongly Scott open (`Papers.arxiv_2211_07163.FlatNat.strongWayBelowIoi_elem`, `Papers.arxiv_2211_07163.FlatNat.isStronglyScottOpen_singleton_elem`), so their union $U = \{\mathrm{elem}\, 0, \mathrm{elem}\, 1\}$ is a strong Scott open upper set with no single $u \in U$ satisfying $U \subseteq \Uparrow_s u$.

- Compiling counterexample in Lean:
  - `Papers.arxiv_2211_07163.FlatNat.exists_open_upper_not_subset_single_strongWayBelowIoi` (`Papers/arxiv_2211_07163/Examples.lean`)

### Repaired statement

For a strongly continuous domain $L$ and an upper set $U \subseteq L$, $U \in \sigma_s(L)$ if and only if for every $x \in U$ there exists $u \in U$ such that $x \in \Uparrow_s u$:

- `Papers.arxiv_2211_07163.IsStrongScott.isOpen_iff_forall_exists_strongWayBelow` (`Papers/arxiv_2211_07163/StrongTopologies.lean`)

---

### 3. Inclusive top/bottom prime convention and closedness assumption (Section 4, Lemma 2 and Proposition 9(1), lines 336--356)

### Statement discrepancy

1. On line 336, the text defines a prime element of a poset $L$ by "$p = 1$ or $L \setminus \downarrow p$ is a filter" (and dually a co-prime element by "$p = 0$ or $L \setminus \uparrow p$ is an ideal"), whereas irreducible sets (line 336) and filters (Section 2, line 82) are required to be nonempty.
   - Under the inclusive definition of co-prime (admitting $0 = \emptyset$), Proposition 9(1) ("$U$ is a co-prime in $\sigma_s(L)$ iff $U \in \mathrm{SOFilt}(L)$") fails at $U = \emptyset$: $\emptyset$ is the bottom element of $\sigma_s(L)$, hence inclusively co-prime, yet $\emptyset$ is not a filter because filters are nonempty.
   - Likewise, in Lemma 2, $A = \emptyset$ is the bottom element of $\mathcal{C}(X)$ (inclusively co-prime in $\mathcal{C}(X)$, with complement $X = 1 \in \mathcal{O}(X)$ inclusively prime in $\mathcal{O}(X)$) and vacuously satisfies condition (4) ("for any $U, V \in \mathcal{O}(X)$, $U \cap A \neq \emptyset$ and $V \cap A \neq \emptyset$ imply $U \cap V \cap A \neq \emptyset$"), yet $\emptyset$ is not an irreducible closed set because irreducible sets are nonempty.
2. In addition, Lemma 2 states conditions (1)--(4) for an arbitrary subset $A \subseteq X$ without assuming $A$ is closed (and without requiring $A$ nonempty in (4)). A nonempty irreducible subset that is not closed satisfies (4) while failing (1).

### Counterexamples

On the two-element complete lattice `Bool` (which is a strongly continuous domain, `Papers.arxiv_2211_07163.isStronglyContinuous_bool`, with strong Scott topology equal to the Sierpiński topology on $\{\mathrm{false} < \mathrm{true}\}$):

- `(⊥ : TopologicalSpace.Opens (WithStrongScott Bool))` satisfies $U = \bot \lor \mathrm{SupPrime}(U)$ yet its carrier $\emptyset$ is not a filter:
  `Papers.arxiv_2211_07163.WithStrongScott.bot_opens_inclusive_coprime_not_filter` (`Papers/arxiv_2211_07163/Examples.lean`).
- `(⊥ : TopologicalSpace.Closeds (WithStrongScott Bool))` is inclusively co-prime in $\mathcal{C}(X)$, has inclusively prime complement $\top$ in $\mathcal{O}(X)$, and vacuously satisfies the open-intersection condition, yet is not irreducible:
  `Papers.arxiv_2211_07163.WithStrongScott.bot_closeds_inclusive_coprime_not_irreducible` (`Papers/arxiv_2211_07163/Examples.lean`).
- The singleton $\{\mathrm{true}\}$ in `Papers.arxiv_2211_07163.WithStrongScott Bool` is nonempty and irreducible (hence satisfies the open-intersection condition), yet is not closed because its closure is all of `Bool`:
  `Papers.arxiv_2211_07163.WithStrongScott.singleton_true_not_isClosed_and_irreducible` (`Papers/arxiv_2211_07163/Examples.lean`).

### Repaired statements

Using the standard strict lattice-theoretic notions of non-bottom join-prime (`SupPrime`) and non-top meet-prime (`InfPrime`), together with closedness of $A$ and nonemptiness of $A$ in condition (4):

- Lemma 2: `TopologicalSpace.Closeds.isIrreducible_tfae` and `TopologicalSpace.isIrreducible_isClosed_tfae` (`PaperLib/Topology/Order/Hypercontinuous.lean`).
- Proposition 9(1): `Papers.arxiv_2211_07163.IsStrongScott.supPrime_opens_iff_mem_strongScottOpenFilters` and `Papers.arxiv_2211_07163.WithStrongScott.supPrime_opens_iff_mem_strongScottOpenFilters` (`Papers/arxiv_2211_07163/StrongTopologies.lean`).
- Proposition 9(2) (which already excluded $U = L$): `Papers.arxiv_2211_07163.WithStrongScott.infPrime_compl_Iic` and `Papers.arxiv_2211_07163.WithStrongScott.exists_eq_compl_Iic_of_infPrime` (`Papers/arxiv_2211_07163/StrongTopologies.lean`).
