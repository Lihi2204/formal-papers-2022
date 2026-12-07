# Operations on Fuzzy Incidence Graphs and Strong Incidence Domination (`arXiv:2210.14092v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Operations on Fuzzy Incidence Graphs and Strong Incidence Domination* by Kavya. R. Nair and M. S. Sunitha (`arXiv:2210.14092v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following formalization notes record statement discrepancies and boundary hypotheses encountered when formalizing Kavya. R. Nair and M. S. Sunitha, *Operations on Fuzzy Incidence Graphs and Strong Incidence Domination* (`arXiv:2210.14092v1`, `main.tex`).

### 1. Theorem `\label{13}`, Corollary `\label{14}`, and Corollary `\label{15}` (Strong Incidence Domination in Joins)

- **Compiled source (`main.tex:539-550`)**:
  - Theorem `\label{13}` states that if $\tilde{\mathscr{X}} = \tilde{\mathscr{X}}_1 \oplus \tilde{\mathscr{X}}_2$ is a strong fuzzy incidence graph (`SFIG`) and $D_1, D_2$ are minimum strong incidence dominating sets (`SIDS`) of $\tilde{\mathscr{X}}_1, \tilde{\mathscr{X}}_2$, then
    $$\gamma_{IS}(\tilde{\mathscr{X}}) = \min\{W(D_1), W(D_2), W(\{a, b\}) \mid a \in \tilde{\mathscr{X}}_1,\, b \in \tilde{\mathscr{X}}_2\}.$$
  - Corollary `\label{14}` states that if $D$ is a minimum `SIDS` of $\tilde{\mathscr{X}}$, then $|D| = \min\{|D_1|, |D_2|, 2\}$.
  - Corollary `\label{15}` states the same equality for $\gamma_{IS}(\tilde{\mathscr{X}}_1 \oplus \tilde{\mathscr{X}}_2)$ under the equal-incident-weight hypothesis of Theorem `\label{10}`.
- **Note**:
  1. **Single-vertex domination in joins**: If $\tilde{\mathscr{X}}_1$ admits a non-minimum-weight `SIDS` $\{u\}$ of cardinality $1$ (for example, the center vertex $1$ of $P_3$ when endpoint weights are much smaller than the center weight), then $\{u\}$ dominates every vertex of $\tilde{\mathscr{X}}_1 \oplus \tilde{\mathscr{X}}_2$ because every vertex of $\tilde{\mathscr{X}}_1$ is adjacent to every vertex of $\tilde{\mathscr{X}}_2$ in a strong join, and its join weight $\min(\varepsilon_2(b), \mathrm{incidentMinEta}_{\tilde{\mathscr{X}}_1}(u))$ can drop strictly below $\min\{W(D_1), W(D_2), W(\{a, b\})\}$ while its cardinality is $1 < \min\{|D_1|, |D_2|, 2\} = 2$.
  2. **Cross-pair weight reduction**: Even for embedded sets $D_1 \hookrightarrow V_1 \oplus V_2$, the join weight $W_{\tilde{\mathscr{X}}_1 \oplus \tilde{\mathscr{X}}_2}(D_1)$ uses strong-neighbor pair weights in $\tilde{\mathscr{X}}_1 \oplus \tilde{\mathscr{X}}_2$ rather than factor weights in $\tilde{\mathscr{X}}_1$.
  3. **Positive vertex memberships**: Because Section 2 (`main.tex:73`) allows vertices outside $\varepsilon^* = \{x \in V : \varepsilon(x) > 0\}$, if $\varepsilon_1(x) = 0$ or $\varepsilon_2(y) = 0$ then all pairs incident to that zero-membership vertex have weight $0 \notin \eta^*$, so $\{a, b\}$ fails to dominate zero-membership vertices outside $\{a, b\}$.
- **Counterexamples & Repaired Formalizations (`Papers/arxiv_2210_14092/JoinDomination.lean`)**:
  - `FuzzyIncidenceGraph.errataPath3` ($P_3$ with vertex weights $1$, edge weights $0.8$, and incident pair weights $0.12$ at endpoints $0, 2$ and $0.8$ at center $1$) and `FuzzyIncidenceGraph.errataPath4` ($P_4$ with uniform weights $0.15$) are connected non-trivial `SFIG`s with strictly positive weights satisfying the equal-incident-weight hypothesis of Theorem `\label{10}` and Corollary `\label{15}`, and their join is an `SFIG`.
  - `FuzzyIncidenceGraph.thm13_cor15_counterexample` proves that `(errataPath3.join errataPath4).sidn = 0.15` (attained by `{Sum.inl 1}`), which is strictly smaller than `min (errataPath3.sidsWeight D₁) (min (errataPath4.sidsWeight D₂) _)` (at least `0.24`) under both factor weights and join-induced weights for all minimum-weight `SIDS`s $D_1, D_2$ and all $a, b$.
  - `FuzzyIncidenceGraph.cor14_minWeight_counterexample` proves that `{Sum.inl 1}` is a minimum-weight `SIDS` of `errataPath3.join errataPath4` of cardinality $1$, whereas every minimum-weight `SIDS` of `errataPath3` or `errataPath4` has cardinality at least $2$.
  - `FuzzyIncidenceGraph.join_eps_zero_pair_not_isSIDS` witnesses on non-trivial active-edge path graphs on `Fin 3 ⊕ Fin 3` (`¬ IsTrivialFIG`) that `{Sum.inl 0, Sum.inr 0}` fails `IsSIDS` when `X₁.eps 2 = 0`.
  - `FuzzyIncidenceGraph.join_sidn_le_min_sidsWeight` and `FuzzyIncidenceGraph.join_sidn_le_of_forall_incident_eta_eq` formalize the valid upper bounds, `FuzzyIncidenceGraph.join_sidn_eq` characterizes the exact infimum over `SIDS`s of $\tilde{\mathscr{X}}_1$, `SIDS`s of $\tilde{\mathscr{X}}_2$, and cross pairs $\{a, b\}$, and `FuzzyIncidenceGraph.join_minSIDSCard_eq` establishes the exact minimum-cardinality identity `min X₁.minSIDSCard (min X₂.minSIDSCard 2)`.

### 2. Remark `\label{18}`, Remark `\label{20}`, Proposition `\label{27}`, and Theorem `\label{28}` (Cartesian Products)

- **Compiled source (`main.tex:578-586, 613-615, 671-673, 686-688`)**:
  - Remark `\label{18}` states that in the Cartesian product of two `CFIG`s, every vertex dominates all vertices in the same row and column.
  - Remark `\label{20}` states that a pair of non-adjacent vertices always exists in $\tilde{\mathscr{X}}_1 \times \tilde{\mathscr{X}}_2$, so a Cartesian product can never be a `CFIG`.
  - Proposition `\label{27}` states that for two `CFIG`s with $m$ and $n$ vertices, a minimum dominating set $D$ of $\tilde{\mathscr{X}}_1 \times \tilde{\mathscr{X}}_2$ satisfies $|D| = \min\{m, n\}$ and $\gamma_{IS} = \min\{m, n\} \times w$, where $w$ is the least vertex weight in $V_1 \cup V_2$.
  - Theorem `\label{28}` states that for two `SFIG`s $\tilde{\mathscr{X}}_1, \tilde{\mathscr{X}}_2$ with `SIDS`s $D_1, D_2$, both $D_1 \times V_2$ and $V_1 \times D_2$ are `SIDS`s of $\tilde{\mathscr{X}}_1 \times \tilde{\mathscr{X}}_2$ and $\gamma_{IS} \le \min\{W(D_1 \times V_2), W(V_1 \times D_2)\}$.
- **Discrepancy & Boundary Conditions**:
  1. **Positive vertex memberships (`∀ a, 0 < X₁.eps a` and `∀ b, 0 < X₂.eps b`)**: Because Section 2 (`main.tex:73`) allows $\varepsilon(v) = 0$, if $X_2$ has a vertex $b$ with $\varepsilon_2(b) = 0$ then every product vertex $(a, b)$ has membership $\min(\varepsilon_1(a), 0) = 0$ and is `SIN`-isolated in $\tilde{\mathscr{X}}_1 \times \tilde{\mathscr{X}}_2$. On non-trivial `CFIG`s on `Fin 2 × Fin 3` (`¬ IsTrivialFIG`, $m = 2, n = 3$) with $\varepsilon_2 = (0.5, 0.5, 0)$, `(0, 0)` and `(0, 2)` are not `SIN` (Remark `\label{18}`), `{0} × V₂` is not an `SIDS` even though `{0}` is an `SIDS` of $X_1$ (Theorem `\label{28}`), and `minSIDSCard ≥ 3 ≠ min(2, 3)` (Proposition `\label{27}`).
  2. **Single-vertex factors (`[Nontrivial V₁] [Nontrivial V₂]` and `1 < m ∨ 1 < n`)**: Section 2 (`main.tex:73`) includes trivial `FIG`s ($|\varepsilon^*| = 1$). When $|V_1| = 1$ and $\tilde{\mathscr{X}}_2$ is a non-trivial `CFIG` on `Fin 3`, $\tilde{\mathscr{X}}_1 \times \tilde{\mathscr{X}}_2 \cong \tilde{\mathscr{X}}_2$ is a `CFIG`. When $m = n = 1$ and $w > 0$, the sole vertex of $\tilde{\mathscr{X}}_1 \times \tilde{\mathscr{X}}_2$ has $N_{IS} = \emptyset$, so $\gamma_{IS} = 0 \ne 1 \cdot w$.
- **Witnesses & Formalizations (`Papers/arxiv_2210_14092/Cartesian.lean`, `Papers/arxiv_2210_14092/CartesianDomination.lean`)**:
  - `FuzzyIncidenceGraph.boxProd_eps_zero_counterexample` witnesses simultaneous failure of Remark `\label{18}`, Proposition `\label{27}`, and Theorem `\label{28}` on non-trivial `CFIG`s on `Fin 2 × Fin 3` when `X₂.eps 2 = 0`.
  - `FuzzyIncidenceGraph.boxProd_one_vertex_isCompleteFIG` witnesses `(X₁.boxProd X₂).IsCompleteFIG` on `Fin 1 × Fin 3`, and `FuzzyIncidenceGraph.boxProd_one_vertex_sidn_eq_zero` witnesses $\gamma_{IS} = 0 \ne 1 \cdot w$ on `Fin 1 × Fin 1`.
  - `FuzzyIncidenceGraph.not_isCompleteFIG_boxProd`, `FuzzyIncidenceGraph.boxProd_isSIN_of_isCompleteFIG_row_col`, `FuzzyIncidenceGraph.boxProd_minCard_and_sidn_of_isCompleteFIG`, and `FuzzyIncidenceGraph.boxProd_isSIDS_and_sidn_le` prove the sharp statements under these hypotheses.

### 3. Theorem `\label{39}` and Corollary `\label{40}` (Strong Incidence Domination in Composition)

- **Compiled source (`main.tex:1104-1120`)**: Theorem `\label{39}` states that if $\tilde{\mathscr{X}} = \tilde{\mathscr{X}}_1[\tilde{\mathscr{X}}_2]$ is an `SFIG` and $D_1, D_2$ are `SIDS`s of $\tilde{\mathscr{X}}_1, \tilde{\mathscr{X}}_2$, then $D_1 \times D_2$ is an `SIDS` of $\tilde{\mathscr{X}}$ and $\gamma_{IS} \le W(D_1 \times D_2)$ (with Corollary `\label{40}` specializing via Theorem `\label{38}`); Case 3 of the proof (`main.tex:1114-1115`, when $u \notin D_1$ and $v \notin D_2$) writes $(u', v)$ instead of choosing $v' \in D_2$ dominating $v$ and taking $(u', v') \in D_1 \times D_2$.
- **Discrepancy & Formalization (`Papers/arxiv_2210_14092/Composition.lean`)**: Both factors must have positive vertex memberships (`∀ a, 0 < X₁.eps a` and `∀ b, 0 < X₂.eps b`), since a vertex with $\varepsilon = 0$ forces all incident product pair weights to vanish (`FuzzyIncidenceGraph.lexProd_eps_zero_not_isSIDS_prod` on non-trivial active-edge `SFIG`s on `Fin 2 × Fin 3`). In Case 3 ($u \notin D_1$ and $v \notin D_2$), `FuzzyIncidenceGraph.lexProd_isSIDS_prod` uses $(u', v') \in D_1 \times D_2$ where $u' \in D_1$ dominates $u$ in $\tilde{\mathscr{X}}_1$ and $v' \in D_2$ dominates $v$ in $\tilde{\mathscr{X}}_2$, yielding `FuzzyIncidenceGraph.lexProd_isSIDS_and_sidn_le` and `FuzzyIncidenceGraph.lexProd_isSIDS_and_sidn_le_of_eta_le`.

## Source & Attribution

- **Title**: *Operations on Fuzzy Incidence Graphs and Strong Incidence Domination*
- **Author(s)**: Kavya. R. Nair, M. S. Sunitha
- **Copyright**: Copyright © 2022 Kavya. R. Nair, M. S. Sunitha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14092 (`arXiv:2210.14092v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every definition, remark, example, proposition, theorem, and corollary in Sections 2–7 of `main.tex` (`arXiv:2210.14092v1`) is formalized in `namespace Papers.arxiv_2210_14092` on canonical `SimpleGraph` carriers (`SimpleGraph.Dart`, `SimpleGraph.join`, `SimpleGraph.boxProd`, `SimpleGraph.tensorProd`, `SimpleGraph.lexProd`, and `SimpleGraph.IsDominatingSet`) under standard Lean axioms:

- **Foundations & Domination (`Defs.lean`, `Domination.lean`, `Cycles.lean`)**:
  - Fuzzy incidence graphs (`FuzzyIncidenceGraph`), support sets ($\varepsilon^*, \rho^*, \eta^*$), active simple graph (`activeGraph`), effective pairs (`IsEffectivePair`, `HasEffectivePairs`), complete fuzzy incidence graphs (`IsCompleteFIG`), incidence path connectivity $\eta'^{\infty}$ (`etaPrimeInfty`), $\alpha$/$\beta$/$\delta$-pairs, and strong fuzzy incidence graphs (`IsSFIG`).
  - Strong incidence neighbors (`IsSIN`), strong incidence neighborhoods $N_{IS}(x)$ (`strongNeighborSet`), strong incidence dominating sets (`IsSIDS`), vertex strong weight (`vertexStrongWeight`), set weight $W(D)$ (`sidsWeight`), strong incidence domination number $\gamma_{IS}$ (`sidn`), and minimum cardinality (`minSIDSCard`).
  - Fuzzy cycles (`IsFC`), fuzzy incidence cycles (`IsFIC`), weak fuzzy incidence cycles (`IsWFIC`), the 5-cycle example (`example3_isWFIC_and_not_isFC`), characterization of `SFIG` via `WFIC` (`fuzzyIncidenceGraph_isSFIG_iff_forall_isWFIC`), equal-incident-weight strongness (`isSFIG_of_forall_incident_eta_eq`), and strongness of effective pairs (`IsEffectivePair.isStrongPair`).
- **Join (`Join.lean`, `JoinDomination.lean`)**:
  - Join operation $X_1 \oplus X_2$ (`join`), necessity of factor strongness (`isSFIG_fst_and_snd_of_join`), equal-incident-weight sufficiency (`isSFIG_join_of_forall_incident_eta_eq`), and explicit finite counterexamples (`join_not_isSFIG_counterexample` and `join_isSFIG_not_converse_thm10`).
  - Valid upper bound (`join_sidn_le_min_sidsWeight`, `join_sidn_le_of_forall_incident_eta_eq`), exact join domination number infimum (`join_sidn_eq`), minimum cardinality identity (`join_minSIDSCard_eq`), and counterexamples refuting the literal equalities in Theorem 3.13 and Corollaries 3.14–3.15 (`thm13_cor15_counterexample`, `cor14_minWeight_counterexample`; see `## Formalization Notes`).
- **Cartesian Product (`Cartesian.lean`, `CartesianDomination.lean`)**:
  - Cartesian product $X_1 \square X_2$ (`boxProd`), preservation of `SFIG` (`IsSFIG.boxProd`) and effective pairs (`HasEffectivePairs.boxProd`), non-completeness (`not_isCompleteFIG_boxProd`), sufficient conditions for effective/strong product pairs (`boxProd_isEffectivePair_of_eps_le`, `boxProd_isStrongPair_of_eps_le`, `boxProd_isEffectivePair_of_isEffectivePair`, `boxProd_isStrongPair_of_isEffectivePair`), row/column strong neighbors in `CFIG` products (`boxProd_isSIN_of_isCompleteFIG_row_col`), exact minimum cardinality and `SIDN` for `CFIG` products (`boxProd_minCard_and_sidn_of_isCompleteFIG`), upper bounds for `SFIG` products (`boxProd_isSIDS_and_sidn_le`), and single-vertex / zero-membership boundary witnesses (`boxProd_one_vertex_isCompleteFIG`, `boxProd_one_vertex_sidn_eq_zero`, `boxProd_eps_zero_counterexample`).
- **Tensor Product (`Tensor.lean`)**:
  - Tensor product $X_1 \diamond X_2$ (`tensorProd`), preservation of effective pairs (`HasEffectivePairs.tensorProd`) and `SFIG` (`IsSFIG.tensorProd`), the $K_3 \diamond K_2$ non-`CFIG` counterexample (`tensorProd_not_isCompleteFIG_counterexample`), and `SIDS`/`SIDN` bounds (`tensorProd_isSIDS_and_sidn_le`).
- **Composition (`Composition.lean`)**:
  - Composition (lexicographic product) $X_1[X_2]$ (`lexProd`), the $K_2[P_3]$ non-`SFIG` counterexample (`lexProd_not_isSFIG_counterexample`), sufficient condition for `SFIG` (`IsSFIG.lexProd_of_eta_le`), `SIDS`/`SIDN` upper bounds (`lexProd_isSIDS_and_sidn_le`, `lexProd_isSIDS_and_sidn_le_of_eta_le`), and preservation of `CFIG` (`IsCompleteFIG.lexProd`).
- **Collaboration Network Application (`Application.lean`)**:
  - Explicit formalization of the $P_3 \diamond P_4$ research-group collaboration network (`collabGroup1`, `collabGroup2`, `collabDomSet`, `collab_network_isSFIG_and_minSIDS`), verifying `IsSFIG`, minimum `SIDS` cardinality `4`, and $\gamma_{IS}(P_3 \diamond P_4) = 0.6$.

## Module Layout

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2210_14092.lean` | Public umbrella importing all paper modules |
| `Papers/arxiv_2210_14092/Defs.lean` | Core `FuzzyIncidenceGraph` structure, supports, active graph, `ICONN`, strong pairs, `SFIG` |
| `Papers/arxiv_2210_14092/Domination.lean` | `IsSIN`, `IsSIDS`, `vertexStrongWeight`, `sidsWeight`, `sidn`, `minSIDSCard` |
| `Papers/arxiv_2210_14092/Cycles.lean` | `IsFC`, `IsFIC`, `IsWFIC`, `SFIG ↔ ∀ cycle WFIC`, Fig. 1 example, equal-weight and effective-pair strongness |
| `Papers/arxiv_2210_14092/Join.lean` | Join `X₁.join X₂`, strongness criteria, Fig. 2 and Fig. 3 counterexamples |
| `Papers/arxiv_2210_14092/JoinDomination.lean` | Join `SIDS`/`SIDN` bounds, exact formulas, and formalization notes counterexamples |
| `Papers/arxiv_2210_14092/Cartesian.lean` | Cartesian product `X₁.boxProd X₂`, `SFIG` and effective-pair preservation |
| `Papers/arxiv_2210_14092/CartesianDomination.lean` | Cartesian product `SIN`, `CFIG` domination formulas, `SFIG` upper bounds, $K_2 \square K_3$ benchmark |
| `Papers/arxiv_2210_14092/Tensor.lean` | Tensor product `X₁.tensorProd X₂`, `SFIG`/effective-pair preservation, Fig. 4 example, `SIDN` bounds |
| `Papers/arxiv_2210_14092/Composition.lean` | Composition `X₁.lexProd X₂`, Fig. 5 example, weight-ordered `SFIG` theorem, `SIDN` bounds, `CFIG` preservation |
| `Papers/arxiv_2210_14092/Application.lean` | Section 7 collaboration network $P_3 \diamond P_4$ (`minSIDSCard = 4`, `sidn = 0.6`) |
