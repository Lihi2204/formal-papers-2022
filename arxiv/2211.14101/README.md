# On the number of $A$-transversals in hypergraphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of János Barát, Dániel Gerbner, and Anastasia Halfpap, *"On the number of
$A$-transversals in hypergraphs"* (`arXiv:2211.14101v2`).

## Formalization Notes

All citations refer to the compiled LaTeX source (`main.tex`,
strictly before `\end{document}` at line 597) of János Barát, Dániel Gerbner, and Anastasia
Halfpap, *"On the number of $A$-transversals in hypergraphs"*, `arXiv:2211.14101v2`. Every
counterexample witness and amended theorem below is proved under standard Lean axioms inside
`namespace Papers.arxiv_2211_14101`.

### Statement and Proof Discrepancies

#### 1. Section 1 `{1}`-transversal and `$r$-partiteness` observation (`main.tex`, line 227, `arXiv:2211.14101v2`)

- **Compiled text**: Section 1 defines an $r$-uniform hypergraph $\mathcal{H}$ to be $k$-partite
  if $V(\mathcal{H})$ can be partitioned into $k$ strongly independent parts, and states:
  *"Observe, no non-$r$-partite $r$-graph contains a $\{1\}$-transversal."*
- **Note**: For $r = 2$, any $\{1\}$-transversal $S$ partitions $V(\mathcal{H})$ into the
  two strongly independent color classes $S$ and $V(\mathcal{H}) \setminus S$. For $r \ge 3$,
  however, $V(\mathcal{H}) \setminus S$ meets each hyperedge in $r - 1 \ge 2$ vertices and need
  not decompose into $r - 1$ strongly independent parts. On $n = 4$ vertices, the $3$-uniform
  hypergraph with hyperedges $\{\{0, 1, 2\}, \{0, 1, 3\}, \{0, 2, 3\}\}$ has no isolated vertices
  and admits $\{0\}$ as a $\{1\}$-transversal, yet every pair of distinct vertices lies in a
  common hyperedge; hence every strongly independent set has size at most $1$ and $V(\mathcal{H})$
  cannot be partitioned into $3$ strongly independent parts.
- **Counterexample witness and $r = 2$ theorem (`ElementaryBounds.lean`)**:
  `linkTriangleHypergraph`, `hasNoIsolatedVertices_linkTriangleHypergraph`,
  `isATransversal_singleton_one_linkTriangleHypergraph`,
  `not_isKPartite_three_linkTriangleHypergraph`, and
  `isKPartite_two_of_isATransversal_singleton_one`.

#### 2. Neighborhood-deletion maximality step in the proof of Theorem 1.2 (, `main.tex`, lines 351–355, `arXiv:2211.14101v2`)

- **Compiled proof claim**: In the Section 2 proof of Theorem 1.2, for a
  $3$-uniform hypergraph $\mathcal{H}$ on $n \ge 3$ vertices and a vertex $x$ of minimum
  closed-neighborhood size $|N[x]|$, the proof states that if $X$ is a maximal strongly
  independent set of $\mathcal{H}$ and $v \in N[x] \cap X$, then $X \setminus \{v\}$ is a maximal
  strongly independent set in the induced $3$-uniform subhypergraph $\mathcal{H} - N[v]$ on
  $V(\mathcal{H}) \setminus N[v]$, deducing
  $\mathrm{MSIS}(\mathcal{H}) \le \sum_{v \in N[x]} \mathrm{MSIS}(\mathcal{H} - N[v])$.
- **Note**: Deleting $N[v]$ removes every $3$-edge intersecting $N[v]$—including $3$-edges
  that met $N[v]$ at a vertex $w \neq v$ and prevented two remaining vertices of
  $V(\mathcal{H}) \setminus N[v]$ from both joining $X \setminus \{v\}$ in $\mathcal{H}$. On the
  $5$-vertex $3$-uniform bowtie hypergraph with hyperedges $\{\{0, 1, 2\}, \{2, 3, 4\}\}$ (which
  has no isolated vertices and minimum closed-neighborhood size $|N[0]| = |\{0, 1, 2\}| = 3$),
  $X = \{0, 3\}$ is maximal strongly independent in $\mathcal{H}$, whereas the induced $3$-uniform
  subhypergraph on $V \setminus N[0] = \{3, 4\}$ is edgeless so $X \setminus \{0\} = \{3\}$ is not
  maximal. Moreover, $\mathrm{MSIS}(\mathcal{H}) = 5$ (the sets $\{2\}, \{0, 3\}, \{0, 4\},
  \{1, 3\}, \{1, 4\}$), whereas $\sum_{v \in N[0]} \mathrm{MSIS}(\mathcal{H} - N[v]) = 1 + 1 + 1
  = 3$.
- **Counterexample witness and repaired proof (`ThreeUniform.lean`)**: `bowtieHypergraph`,
  `isMaximalStronglyIndep_bowtieHypergraph_pair`,
  `not_isMaximalStronglyIndep_induceSubtype_bowtieHypergraph`,
  `msisCount_bowtieHypergraph_eq_five`,
  `sum_msisCount_induceSubtype_bowtieHypergraph_eq_three`, and
  `not_msisCount_le_sum_closedNeighborhood`. Theorem 1.2 itself holds unchanged
  (`msisCount_le_msisBound`, `exists_threeUniform_msisCount_eq_msisBound`) and is proved by
  routing neighborhood deletion through the $2$-shadow simple graph `twoShadow H`
  (`msisCount_eq_twoShadow_misCount`, `msisCount_le_sum_twoShadow_induce`) together with
  isolated-hyperedge decomposition (`msisCount_eq_three_mul_induceSubtype_of_isolated_edge`).

#### 3. Upper bound `a ≤ r` in Proposition 1.4(vii) (, `main.tex`, lines 304 and 411, `arXiv:2211.14101v2`)

- **Compiled statement and proof**: Proposition 1.4(vii) states $g_{\{a\}}^{(r)}(n) =
  h_{\{a\}}^{(r)}(n)$ for $n \ge r$, and line 411 of its proof defines
  $j := a - |S \cap Q| \le a - r + i \le i$, implicitly assuming $a \le r$.
- **Note**: When $a > r$ and $n \ge r \ge 1$, every hyperedge $e$ of an $r$-uniform
  hypergraph without isolated vertices satisfies $|e \cap S| \le |e| = r < a$, so no
  $\{a\}$-transversal exists and $g_{\{a\}}^{(r)}(n) = 0$. In contrast, $h_{\{a\}}^{(r)}(n)$
  ranges over all $r$-uniform hypergraphs on $n$ vertices, including the edgeless hypergraph whose
  unique maximal $\{a\}$-transversal is the full vertex set, giving $h_{\{a\}}^{(r)}(n) = 1$.
- **Counterexample witness and amended theorem (`ElementaryBounds.lean`)**:
  `maxATransversalsNoIso_singleton_of_gt`, `maxMaximalATransversals_singleton_of_gt`,
  `maxATransversalsNoIso_ne_maxMaximal_four_three_six` ($a = 4, r = 3, n = 6$:
  $g_{\{4\}}^{(3)}(6) = 0 \neq 1 = h_{\{4\}}^{(3)}(6)$), and
  `maxATransversalsNoIso_singleton_eq_maxMaximalATransversals` (`1 ≤ r`, `r ≤ n`, `a ≤ r`).

#### 4. Single-vertex boundary `n = 1` in Theorem 1.1 (, `main.tex`, lines 197–202, `arXiv:2211.14101v2`)

- **Compiled statement**: Theorem 1.1 states $\mathrm{MIS}(n) = 4 \cdot
  3^{\lfloor n/3 \rfloor - 1}$ when $n \equiv 1 \pmod 3$, without writing $n \ge 2$ (compare the
  explicit $n \ge 4$ condition in line 385).
- **Note**: At $n = 1$, $4 \cdot 3^{\lfloor 1/3 \rfloor - 1} = 4/3$ in $\mathbb{R}$,
  whereas the unique $1$-vertex simple graph $K_1$ has $\mathrm{MIS}(1) = 1$. (In Table 1 /
  Theorem 1.3, the standing non-isolated graph condition $n \ge 2$ excludes $n = 1$, so Table 1
  is unaffected.)
- **Witness and formalized statements (`ElementaryBounds.lean`)**:
  `cast_misMax_one_ne_moonMoserBound` ($\mathrm{MIS}(1) = 1 \neq 4/3$), `misMax_eq_moonMoserNat`
  (exact natural-number formula for all $n \in \mathbb{N}$), and `cast_misMax_eq_moonMoserBound`
  (exact equality with `moonMoserBound n` for all $n \neq 1$).

### Formalization Notes

- **Standing domain conventions (`1 ≤ r ≤ n` for $g_A^{(r)}(n)$ and `1 ≤ q ≤ r` in Theorem 1.5(i))**:
  Section 1 notes that an $r$-uniform $n$-vertex hypergraph without isolated vertices exists for
  $n \ge 1$ only when $n \ge r$ (`main.tex`, line 231: *"Note that this is only possible if
  $n \ge r$; we omit this extra assumption later"*). Accordingly, theorems evaluating
  $g_A^{(r)}(n)$ take explicit `1 ≤ r` and `r ≤ n` hypotheses (`2 ≤ n` for $r = 2$ in
  Theorem 1.3), and Theorem 1.5(iii) takes `r ≤ n` (alongside `r - k ≤ n` for `n - (r - k)` on
  $h$) so vertex counts remain in $\mathbb{N}$ without truncated subtraction. Similarly, in
  Theorem 1.5(i) (`main.tex`, lines 314, 322, and 505–510), the maximization of $f(q, i, A)^{1/q}$
  over $q$-sets takes `1 ≤ q ≤ r` and `1 ≤ p ≤ r`.
- **Hypergraph independence terminology**: Following the paper (`main.tex`, lines 191 and 216),
  `IsHypergraphIndep H S` denotes hypergraph independence ($\forall e \in E(\mathcal{H}),
  e \not\subseteq S$, bridged to `TauCeti.UniformHypergraph.IsStrongIndep` via
  `isHypergraphIndep_iff_isStrongIndep`), while `IsStronglyIndep H S` denotes strong independence
  ($\forall e \in E(\mathcal{H}), |e \cap S| \le 1$, i.e., $\{0, 1\}$-transversals).

## Source & Attribution

- **Title**: *On the number of $A$-transversals in hypergraphs*
- **Author(s)**: János Barát, Dániel Gerbner, Anastasia Halfpap
- **Copyright**: Copyright © 2022 János Barát, Dániel Gerbner, Anastasia Halfpap (retained under
  the Creative Commons Attribution 4.0 International license; no separate verbatim copyright
  notice appears in the compiled LaTeX source).
- **Source**: <https://arxiv.org/abs/2211.14101> (`arXiv:2211.14101v2`, submitted 2022-11-25;
  arXiv math.CO, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source work is provided as-is and without warranties of any
  kind as set forth in Section 5 of CC BY 4.0
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2211_14101.lean` and
  `Papers/arxiv_2211_14101/*.lean`) and companion `README.md` is an
  AI-generated mathematical formalization adapted from `arXiv:2211.14101v2`, translating and
  formalizing the mathematical statements and proofs in Lean 4 with statement and proof
  discrepancy notes documented in `## Formalization Notes`. No endorsement by or affiliation with
  the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2211.14101v2` (all compiled content strictly before
  `\end{document}` at line 597 of `main.tex`).
- **Shared mathematical carriers**: Uniform hypergraphs are represented on
  `TauCeti.UniformHypergraph r V`, simple graphs on Mathlib's `SimpleGraph V` with maximal
  independent set counts `SimpleGraph.misCount`, and asymptotic order-of-magnitude bounds via
  `Asymptotics.IsTheta` along `Filter.atTop`.
- **Statement and proof discrepancies**: Four localized statement/proof discrepancies in
  `arXiv:2211.14101v2` are documented with compiling counterexample witnesses in
  `## Formalization Notes`:
  1. **Section 1 `{1}`-transversal `$r$-partiteness` remark**: holds at $r = 2$, whereas at $r = 3$
     the $4$-vertex no-isolated-vertex $3$-uniform hypergraph `linkTriangleHypergraph` admits $\{0\}$
     as a $\{1\}$-transversal yet cannot be partitioned into $3$ strongly independent sets.
  2. **Section 2 proof of Theorem 1.2**: deleting a closed neighborhood $N[v]$ in
     a $3$-uniform hypergraph need not preserve maximality of $X \setminus \{v\}$ in the induced
     $3$-uniform subhypergraph $\mathcal{H} - N[v]$, and the intermediate sum inequality
     $\mathrm{MSIS}(\mathcal{H}) \le \sum_{v \in N[x]} \mathrm{MSIS}(\mathcal{H} - N[v])$ fails on
     the $5$-vertex bowtie $3$-graph `bowtieHypergraph` ($5 > 3$). Theorem 1.2 itself holds in full
     and is proved via the $2$-shadow graph `twoShadow H` and isolated-hyperedge factorization.
  3. **Proposition 1.4(vii)**: $g_{\{a\}}^{(r)}(n) = h_{\{a\}}^{(r)}(n)$ requires
     $a \le r$ (used implicitly in line 411 of the proof); for $a > r$ and $n \ge r \ge 1$,
     $g_{\{a\}}^{(r)}(n) = 0$ while $h_{\{a\}}^{(r)}(n) = 1$.
  4. **Single-vertex boundary `n = 1` in Theorem 1.1**: the $n \equiv 1 \pmod 3$
     expression $4 \cdot 3^{\lfloor n/3 \rfloor - 1}$ evaluates in $\mathbb{R}$ to $4/3$ at $n = 1$
     whereas $\mathrm{MIS}(1) = 1$; both the exact all-$n$ natural-number formula `moonMoserNat`
     and the real-valued formula for $n \neq 1$ are proved.

## Module Structure & Source Correspondence

| Module | Paper results | Key declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2211_14101/Defs.lean) | Abstract & Section 1 definitions, graph–hypergraph bridge, disjoint sums, extremal functions, shifted binomial sums | `IsATransversal`, `IsMaximalATransversal`, `IsHypergraphIndep`, `IsStronglyIndep`, `msisCount`, `IsKPartite`, `HasNoIsolatedVertices`, `misMax`, `maxATransversalsNoIso`, `maxMaximalATransversals`, `moonMoserBound`, `moonMoserNat`, `msisBound`, `shiftedSet`, `shiftedBinomSum`, `card_powerset_filter_mem_shiftedSet`, `card_powerset_filter_union_mem` |
| [ElementaryBounds.lean](Papers/arxiv_2211_14101/ElementaryBounds.lean) | Theorem 1.1, Section 1 `{1}`-transversal partiteness, Proposition 1.4 ( (i)–(vii)) | `misCount_le_moonMoserNat`, `misCount_le_three_rpow_div_three`, `misMax_eq_moonMoserNat`, `cast_misMax_eq_moonMoserBound`, `isKPartite_two_of_isATransversal_singleton_one`, `linkTriangleHypergraph`, `not_isKPartite_three_linkTriangleHypergraph`, `maxATransversalsNoIso_zero_self`, `maxATransversalsNoIso_image_sub`, `maxATransversalsNoIso_singleton_eq_maxMaximalATransversals`, `maxATransversalsNoIso_ne_maxMaximal_four_three_six` |
| [GraphTransversals.lean](Papers/arxiv_2211_14101/GraphTransversals.lean) | Theorem 1.3 (, Table 1 ) | `card_indepFinsets_le_of_forall_degree_pos`, `starGraph`, `card_indepFinsets_starGraph`, `maxMaximalATransversals_singleton_one_two`, `maxATransversalsNoIso_singleton_one_two`, `maxATransversalsNoIso_zero_one_two`, `maxATransversalsNoIso_one_two_two`, `graph_transversal_extremal_values` |
| [ThreeUniform.lean](Papers/arxiv_2211_14101/ThreeUniform.lean) | Theorem 1.2: $3$-uniform `MSIS` sharp bound, extremal constructions for $n \ge 6$, `n = 5` sharpness, and `bowtieHypergraph` repair | `closedNeighborhood`, `twoShadow`, `msisCount_eq_twoShadow_misCount`, `msisCount_le_sum_twoShadow_induce`, `bowtieHypergraph`, `not_msisCount_le_sum_closedNeighborhood`, `msisCount_le_msisBound`, `exists_threeUniform_msisCount_eq_msisBound`, `maxMaximalATransversals_zero_one_three_eq_msisBound`, `forall_threeUniform_msisCount_ne_msisBound_five` |
| [GeneralUniform.lean](Papers/arxiv_2211_14101/GeneralUniform.lean) | Theorem 1.5 ( (i)–(iii)): asymptotic order of magnitude, even/odd parity formulas, and $k$-shadow / cone bounds | `aTransversalCount_le_sum_fiber_of_hasNoIsolatedVertices`, `exists_maximizer_shiftedBinomSum_rpow`, `maxATransversalsNoIso_isTheta`, `maxATransversalsNoIso_evenNatSet`, `maxATransversalsNoIso_oddNatSet`, `maxATransversalsNoIso_evenNatSet_eq_two_pow_floor`, `kShadow`, `coneHypergraph`, `maxATransversalsNoIso_Iic_bounds`, `maxMaximalATransversals_Iic_bounds` |
| [../arxiv-2211.14101.lean](Papers/arxiv_2211_14101/) | Top-level paper entry point | Re-exports all five modules |
