# An Atom's Worth of Anonymity (`arXiv:2210.07834v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jouko Väänänen, *"An atom's worth of anonymity"* (`arXiv:2210.07834v1`),
built on `Mathlib` and `PaperLib.Logic.TeamSemantics.FirstOrder`.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex`
of Jouko Väänänen, *"An atom's worth of anonymity"* (`arXiv:2210.07834v1`, `CC BY 4.0`).

---

### 1. Sequence vs. Finite-Set Formulation in Definition 2 and Theorem 3

- **Source location**: `main.tex` (`arXiv:2210.07834v1`), Section 1
  (`main.tex:141–142`) and Section 2, Definition 2 (`main.tex:172–180`) & Theorem 3
  (`main.tex:184–232`).
- **Note**: Section 1 defines attribute tuples $x, y, z, u, v$ as finite sequences
  (`List V`) with concatenation $xy$, and Definition 2 states the axioms
  - `A1`: $xy \mathbin{\Upsilon} zu \implies yx \mathbin{\Upsilon} zu$ and $xy \mathbin{\Upsilon} uz$,
  - `A2`: $xy \mathbin{\Upsilon} z \implies x \mathbin{\Upsilon} zu$,
  - `A3`: $xy \mathbin{\Upsilon} zy \implies xy \mathbin{\Upsilon} z$,
  - `A4`: $x \mathbin{\Upsilon} \langle\rangle \implies \bot$,
  without duplication or contraction rules for repeated attributes. By contrast, the proof of
  Theorem 3 (`main.tex:193, 219, 230`) treats $x, y, u, v$ as sets (writing $x \cap y = \emptyset$,
  $x \subseteq u$, $v \subseteq y$, and $u \cap v = \emptyset$). Literally on finite sequences
  `List V`, rule `A1` generates only cyclic shifts of a tuple rather than arbitrary permutations
  of length $\ge 3$, and `A1`–`A4` cannot duplicate attributes on the left or contract duplicate
  attributes on the left or right.
- **Lean counterexamples** (`Papers/arxiv_2210_07834/AnonymityCompleteness.lean`):
  - `Papers.arxiv_2210_07834.not_literalAnonDerives_perm` (paired with
    `Papers.arxiv_2210_07834.semantic_perm_entails`): in the literal sequence calculus
    `LiteralAnonDerives`, `{([0, 1, 2], [3])}` does not derive `([1, 0, 2], [3])` over `Fin 4`,
    even though the semantic entailment holds in every model and team.
  - `Papers.arxiv_2210_07834.not_literalAnonDerives_contract_left` (paired with
    `Papers.arxiv_2210_07834.semantic_contract_left_entails`): `{([0], [1])}` does not derive
    `([0, 0], [1])` over `Fin 2`.
  - `Papers.arxiv_2210_07834.not_literalAnonDerives_contract_right` (paired with
    `Papers.arxiv_2210_07834.semantic_contract_right_entails`): `{([0], [1, 1])}` does not
    derive `([0], [1])` over `Fin 2`.
- **Amended formalization**:
  - Over `List V`, `Papers.arxiv_2210_07834.AnonDerives` adjoins arbitrary list permutations
    (`List.Perm`) and duplication/contraction rules, yielding the soundness and completeness
    equivalence `Papers.arxiv_2210_07834.anonDerives_iff_semantic`.
  - Over `Finset V`, `Papers.arxiv_2210_07834.SetAnonDerives` uses literal `A1`–`A4` with
    finite-set union (and no extra permutation or contraction rules), yielding the soundness and
    completeness equivalence `Papers.arxiv_2210_07834.setAnonDerives_iff_semantic`.

---

### 2. Existential Characterization of $k$-Anonymity (`main.tex:254`)

- **Source location**: `main.tex` (`arXiv:2210.07834v1`), Section 3,
  displayed formula following Definition 6 (`main.tex:254`).
- **Note**: The displayed equivalence states
  $$M \models_X x \mathbin{\Upsilon}_k y \iff \forall s \in X\, \exists s'_1 \dots \exists s'_k \in X \bigwedge_{1 \le i < j \le k} \bigl(s(x) = s'_i(x) \wedge s'_i(y) \neq s'_j(y)\bigr).$$
  Because $s(x) = s'_i(x)$ is placed inside the conjunction indexed by $1 \le i < j \le k$, the
  final witness $s'_k$ is never constrained to satisfy $s(x) = s'_k(x)$ whenever $k \ge 2$.
- **Lean counterexample** (`Papers/arxiv_2210_07834/Atoms.lean`):
  - `Papers.arxiv_2210_07834.exists_literal_chain_not_modelsKAnon` exhibits the two-row Boolean
    team $X = \{(0, 0), (1, 1)\}$ over `Fin 2` ($k = 2$, $x = [0]$, $y = [1]$), which satisfies
    the displayed formula (taking $(s'_1, s'_2) = ((0, 0), (1, 1))$ for $(0, 0)$ and
    $((1, 1), (0, 0))$ for $(1, 1)$) while failing $2$-anonymity `X.ModelsKAnon 2 [0] [1]`.
- **Amended formalization**:
  - `Papers.arxiv_2210_07834.modelsKAnon_iff_exists_tuple` quantifies $s(x) = s'_i(x)$ over all
    $1 \le i \le k$ outside the $1 \le i < j \le k$ pairwise-distinctness conjunction, restoring
    equivalence for all $k \in \mathbb{N}$.

---

### 3. Lower-Bound Condition $k \ge 2$ in Definition 7 (Rule `A4`) and Theorem 8 (`main.tex:274–296`)

- **Source location**: `main.tex` (`arXiv:2210.07834v1`), Section 3,
  Definition 7 (`main.tex:258–267`) and Theorem 8 (`main.tex:274–296`).
- **Note**:
  1. Rule `A4` ($x \mathbin{\Upsilon}_k \langle\rangle \implies \bot$) is stated without a lower
     bound on $k$. For $k \in \{0, 1\}$, every team $X$ satisfies $x \mathbin{\Upsilon}_k \langle\rangle$
     (for any $s \in X$, the fiber $\{s'(\langle\rangle) \mid s' \in X \wedge s(x) = s'(x)\}$ equals
     $\{\langle\rangle\}$ of cardinality $1 \ge k$), so unguarded `A4` derives false conclusions
     from valid premises on nonempty teams.
  2. Theorem 8 states completeness for simple $k$-anonymity atoms (omitting `A5`) for varying $k$,
     whereas its proof (`main.tex:283`) explicitly restricts to $k \ge 2$. When `A5` is omitted and
     no zero-premise $1$-anonymity axiom $\vdash x \mathbin{\Upsilon}_1 y$ is included, the empty
     premise set $\Sigma = \emptyset$ derives no $1$-anonymity atom, even though
     $x \mathbin{\Upsilon}_1 y$ holds in every model and team. (As in Item 1, on `List V` the left
     sequence $x$ also requires arbitrary permutations and left duplication/contraction, whereas
     on `Finset V` literal `A1`–`A4` suffice.)
- **Lean counterexamples** (`Papers/arxiv_2210_07834/KAnonymityCompleteness.lean`):
  - `Papers.arxiv_2210_07834.not_kAnon_a4_zero` and `Papers.arxiv_2210_07834.not_kAnon_a4_one`
    show on the nonempty team `Set.univ : FirstOrder.Team (Fin 1) Unit` that
    $x \mathbin{\Upsilon}_0 \langle\rangle$ and $x \mathbin{\Upsilon}_1 \langle\rangle$ hold while
    $[0] \mathbin{\Upsilon}_2 [0]$ fails.
  - `Papers.arxiv_2210_07834.not_simpleKAnonDerives_one_of_empty` shows
    $\emptyset \nvdash [0] \mathbin{\Upsilon}_1 [1]$ in `SimpleKAnonDerives` without `A5` or a
    $k = 1$ axiom.
- **Amended formalization**:
  - `Papers.arxiv_2210_07834.KAnonDerives` and `Papers.arxiv_2210_07834.kAnonDerives_sound`
    guard `A4` by `2 ≤ k`.
  - `Papers.arxiv_2210_07834.SimpleKAnonDerives` and
    `Papers.arxiv_2210_07834.simpleKAnonDerives_iff_semantic_of_two_le` (together with the
    finite-set version `SimpleSetKAnonDerives` and `simpleSetKAnonDerives_iff_semantic_of_two_le`)
    establish soundness and completeness for all `2 ≤ k`.
  - `Papers.arxiv_2210_07834.SimpleKAnonDerives₀` and
    `Papers.arxiv_2210_07834.simpleKAnonDerives₀_iff_semantic` adjoin the zero-premise
    $1$-anonymity axiom `triv_one` ($\vdash x \mathbin{\Upsilon}_1 [y_0]$), establishing soundness
    and completeness for all $k \in \mathbb{N}$.

## Source & Attribution

- **Title**: *An atom's worth of anonymity*
- **Author(s)**: Jouko Väänänen
- **Copyright**: Copyright © 2022 Jouko Väänänen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.07834 (`arXiv:2210.07834v1`); arXiv cs.CR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Formalized results**: Every formalizable definition, structural property, database/counterexample
  table, team-logic example, axiomatic proof system, and soundness/completeness theorem in
  `main.tex` (`arXiv:2210.07834v1`, Sections 1–3, Definitions 1, 2, 6, and 7,
  Tables 1–2, Examples 4–5, and Theorems 3 and 8) is formalized under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero `sorry`s, together with Galliani's inclusion-logic
  definability of anonymity atoms (`teamModels_anonInclusionFormula_iff`).
- **Open conjecture & external remarks not proved in the paper**: Section 3 (`main.tex:272`)
  states as an open conjecture that the general system `A1`–`A5` is complete for arbitrary
  (non-simple) $k$-anonymity atoms before proving Theorem 8 for simple $k$-anonymity atoms. Two
  background results from Galliani's thesis mentioned in passing without proof in the source
  preprint—full expressive equivalence of anonymity logic and inclusion logic (Section 1) and
  non-axiomatizability of full first-order logic with anonymity atoms (Section 3)—likewise lie
  outside the source proofs and are not formalized here.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `PaperLib.Logic.TeamSemantics.FirstOrder` | Reusable first-order team semantics (`Assignment`, `Team`, `evalTuple`, `restrictFinset`), relational team atoms (`ModelsDep`, `ModelsInc`, `ModelsIndep`, `ModelsAnon`, `ModelsKAnon`), union/cardinality/closure properties, and first-order team logic (`TeamFormula`, flat implication, Galliani's inclusion-logic formula). |
| `Papers.arxiv_2210_07834.Atoms` | Definition 1 (`AnonAtom`, `SetAnonAtom`), basic properties of $x \mathbin{\Upsilon} y$, Table 1 (`Table1Attr`, `Table1Val`, `table1Team`), Table 2 (`table2Team`, failure of transitivity), Examples 4 & 5, and Definition 6 (`KAnonAtom`, `SetKAnonAtom`, simple $k$-anonymity, fiber-count comparisons, and existential characterizations). |
| `Papers.arxiv_2210_07834.AnonymityCompleteness` | Definition 2 (`LiteralAnonDerives` and incompleteness counterexamples on `List V`), repaired sequence calculus (`AnonDerives`) and Soundness & Completeness Theorem 3 (`anonDerives_iff_semantic`), and literal finite-set calculus (`SetAnonDerives`, `setAnonDerives_iff_semantic`). |
| `Papers.arxiv_2210_07834.KAnonymityCompleteness` | Definition 7 (`KAnonDerives` with guarded `A4` and $n$-ary product rule `A5`, soundness `kAnonDerives_sound`, $k \in \{0, 1\}$ counterexamples), simple $k$-anonymity calculus (`SimpleKAnonDerives`, infinite `ULift ℕ` countermodel completeness `simpleKAnonDerives_iff_semantic_of_two_le` for `2 ≤ k`), full-$k$ simple calculus (`SimpleKAnonDerives₀`, `simpleKAnonDerives₀_iff_semantic`), and finite-set simple calculus (`SimpleSetKAnonDerives`). |
| `Papers.arxiv_2210_07834` | Top-level umbrella re-exporting all paper modules. |

## Source-to-Lean Correspondence (`arXiv:2210.07834v1`)

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1, Table 1 | `Table1Attr`, `Table1Val`, `table1Team`, `table1_modelsAnon_hometown_salary_surname`, `table1_modelsDep_surname`, `table1_not_modelsAnon_surname` |
| Section 1, Definition 1 | `AnonAtom`, `Team.ModelsAnonAtom`, `SetAnonAtom`, `Team.ModelsSetAnonAtom` |
| Section 1, properties & inclusion definability (`main.tex:150–155`) | `modelsAnon_empty`, `modelsAnon_univ_iff`, `modelsAnon_union`, `modelsAnon_iUnion`, `exists_not_downward_closed_modelsAnon`, `exists_not_upward_closed_modelsAnon`, `modelsAnon_not_modelsDep`, `exists_modelsIndep_not_modelsAnon`, `teamModels_anonInclusionFormula_iff` |
| Section 2, Table 2 | `table2Team`, `table2_modelsAnon_xy`, `table2_modelsAnon_yz`, `table2_eq_xz`, `table2_not_modelsAnon_xz`, `exists_modelsAnon_not_trans` |
| Section 2, Definition 2 | `LiteralAnonDerives`, `AnonDerives`, `SetAnonDerives`, `anon_a1_left`, `anon_a1_right`, `anon_a2`, `anon_a3`, `anon_a4` |
| Section 2, Theorem 3 | `anonDerives_sound`, `anonDerives_complete`, `anonDerives_iff_semantic`, `setAnonDerives_sound`, `setAnonDerives_complete`, `setAnonDerives_iff_semantic` |
| Section 2, Example 4 (`main.tex:236–238`) | `example1_imp_modelsAnon_iff`, `example1_imp_modelsAnon_iff_empty`, `example1_imp_modelsAnon_subset`, `exists_subset_modelsAnon_not_imp`, `example1_tensor_modelsAnon_iff` |
| Section 2, Example 5 (`main.tex:240–242`) | `example2_ex_and_modelsAnon_iff` |
| Section 3, Definition 6 & characterizations (`main.tex:247–256`) | `KAnonAtom`, `KAnonAtom.IsSimple`, `Team.ModelsKAnonAtom`, `SetKAnonAtom`, `SetKAnonAtom.IsSimple`, `Team.ModelsSetKAnonAtom`, `modelsKAnon_one`, `modelsKAnon_two_iff_modelsAnon`, `exists_modelsKAnon_ne_other_fiber_count`, `exists_literal_chain_not_modelsKAnon`, `modelsKAnon_iff_exists_tuple` |
| Section 3, Definition 7 | `KAnonDerives`, `kAnon_a1_left`, `kAnon_a1_right`, `kAnon_a2`, `kAnon_a3`, `kAnon_a4`, `kAnon_a5_binary`, `modelsKAnon_append_mul`, `kAnonDerives_sound`, `not_kAnon_a4_zero`, `not_kAnon_a4_one` |
| Section 3, Theorem 8 (`main.tex:274–296`) | `SimpleKAnonDerives`, `simpleKAnonDerives_sound`, `not_simpleKAnonDerives_one_of_empty`, `simpleKAnonDerives_complete_of_two_le`, `simpleKAnonDerives_iff_semantic_of_two_le`, `SimpleKAnonDerives₀`, `simpleKAnonDerives₀_iff_semantic`, `SimpleSetKAnonDerives`, `simpleSetKAnonDerives_iff_semantic_of_two_le` |
