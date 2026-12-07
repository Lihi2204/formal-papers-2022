# Formalization of arXiv:2209.14588v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Fatih Yetgin, Uğur Odabaşı, and
Sibel Özkan, *"On the Directed Hamilton-Waterloo Problem with Two Cycle Sizes"* (`arXiv:2209.14588v1`),
carried out on canonical `Mathlib` and `PaperLib` `SimpleGraph` and `Digraph` carriers inside
`namespace Papers.arxiv_2209_14588`.

## Formalization Notes

The notes below record statement and certificate discrepancies observed in
`main.tex` (`arXiv:2209.14588v1`) together with the corresponding
compiling counterexamples and verified repairs in `Papers/arxiv_2209_14588/Errata.lean`.

### 1. Theorem 1.1 (`main.tex:100–102`) — Omitted `(m, k) = (4, 1)` Exception

- **Compiled statement**: Theorem 1.1 states that for even $m$ or odd $m, k$ with $m \ge 3$,
  $\mathrm{OP}^*(m^k)$ has a solution if and only if $(m, k) \neq (6, 1)$.
- **Note**: As noted in the prose paragraph immediately preceding Theorem 1.1 (`main.tex:94`,
  citing Alspach et al. 2003), $K_4^*$ admits no directed $4$-cycle factorization (Tillson's
  obstruction), so $(m, k) = (4, 1)$ must also be excluded.
- **Witness & repair**: `errata_thm_1_1_four_one` (`Papers/arxiv_2209_14588/Errata.lean`) proves
  `(m, k) = (4, 1)` satisfies `1 ≤ k`, `2 ≤ m ∧ Even m`, and `(4, 1) ≠ (6, 1)` while
  `¬ HasDirectedOP 4 1` (`not_hasDirectedOP_four_one`, verified via exhaustive check over
  fixed-point-free $4$-cycle permutations of `Fin 4` under standard Lean axioms). `thm_1_1_directed_oberwolfach`
  states the corrected biconditional `(m, k) ≠ (4, 1) ∧ (m, k) ≠ (6, 1)`.

### 2. Theorems 3.8, 4.3, and 4.4 (`main.tex:250–253, 298–300, 317–324`) — `"Only If"` Divisibility When `r = 0` or `s = 0`

- **Compiled statements**: Theorem 3.8 (`main.tex:250–253`), Theorem 4.3
  (`main.tex:298–300`), and Theorem 4.4 (`main.tex:317–324`) assert that for all nonnegative integers
  `r` and `s`, $\mathrm{HWP}^*(v; m^r, n^s)$ has a solution if and only if `r + s = v - 1` and
  $\mathrm{lcm}(m, n) \mid v$. Their proofs invoke Lemma 1.2
  (`main.tex:110–117`) to deduce both $m \mid v$ and $n \mid v$.
- **Note**: Lemma 1.2 guarantees $m \mid v$ only when $r > 0$, and $n \mid v$ only when
  $s > 0$. When $s = 0$ (all factors have cycle length $m$) or $r = 0$ (all factors have cycle
  length $n$), only divisibility by the single active cycle length is required, so
  $\mathrm{lcm}(m, n) \mid v$ can fail even when $m \nmid n$.
- **Witnesses & repairs**:
  - `errata_thm_3_8_necessity_zero_s` exhibits even $v = 8$, $(m, n) = (4, 6) \in \{(4, 6), (4, 8),
    (4, 12), (4, 16), (6, 12), (8, 16)\}$, and $(r, s) = (7, 0)$ with an explicit kernel-verified
    solution `HasDirectedHWP 8 4 7 6 0` (`OP*(4^2)`), while $\mathrm{lcm}(4, 6) = 12 \nmid 8$.
  - `errata_thm_4_3_necessity_zero_s` exhibits odd $v = 27 > 15$, $(m, n) = (3, 5) \in \{(3, 5),
    (3, 15), (5, 15)\}$, and $(r, s) = (26, 0)$ with an explicit constructive solution
    `HasDirectedHWP 27 3 26 5 0` (via parallel classes of affine directed triangles on
    `ZMod 3 × ZMod 3 × ZMod 3`), while $\mathrm{lcm}(3, 5) = 15 \nmid 27$.
  - `errata_thm_4_4_necessity_zero_s` packages both witnesses for Theorem 4.4.
  - Both the sufficiency theorems (`thm_3_8_even_sufficiency`, `thm_4_3_odd_sufficiency`,
    `thm_4_4_main_sufficiency`), the positive-multiplicity biconditionals (`0 < r` and `0 < s`:
    `thm_3_8_even_cycles_iff`, `thm_4_3_odd_cycles_iff`, `thm_4_4_main_pos_iff`), and the full
    all-`(r, s)` characterizations (`thm_3_8_even_cycles_all_iff`, `thm_4_3_odd_cycles_all_iff`,
    `thm_4_4_main_lcm_iff`) are proved in `OddCycles.lean` and `MainTheorems.lean`.

### 3. Lemma 3.3 Proof (`main.tex:204–210`) and Appendix Certificates (`main.tex:405–433`)

- **Lemma 3.3 proof (`main.tex:204–210`)**: While the statement of Lemma 3.3 holds
  verbatim for all even $m \ge 2$, the proof defines $\overrightarrow{C}_{(3)} = (v_0, \dots, v_{2m-1})$
  stepping straight along $0 \le i \le m - 1$ in fiber $0$ and $m \le i \le 2m - 1$ in fiber $1$
  (the text line `m - 2 \le i \le 2m - 1` at `main.tex:208` is also a typo for `m \le i \le 2m - 1`),
  and then sets $F_4 = \overrightarrow{C}_{(3)} + (1, 0)$. Because translating $\overrightarrow{C}_{(3)}$
  by $(1, 0)$ simply shifts the cycle along itself by $m$ steps, $F_3$ and $F_3 + (1, 0)$ define the
  exact same directed graph (`errata_lem_3_3_shift_same_digraph` in `Errata.lean`). Pairing
  $\overrightarrow{C}_{(3)}$ with the complementary twist factor (crossing fibers on $m - 1$ steps
  and stepping straight on one step, which has odd total cross count $m - 1$ for even $m$) gives two
  arc-disjoint directed $(2m)$-cycle factors as proved in `lem_3_3_wreath_cycle_two_m_decomposition`.
- **Appendix certificate Items 1, 3, and 7 (`main.tex:405–407, 413–415, 429–433`)**:
  - **Item 1 (`HWP*(8; 4^1, 8^6)`, `main.tex:406`)**: The first factor is printed with reversed
    orientation `[(0, 3, 2, 1), (4, 7, 6, 5)]`, which shares arc `(0, 3)` with the second factor
    (`errata_appendix_item_1_printed_false`, `errata_appendix_item_1_printed_not_arcDecomposition`).
    Replacing the first factor by `[(0, 1, 2, 3), (4, 5, 6, 7)]` yields a valid decomposition of
    $K_8^*$.
  - **Item 3 (`HWP*(8; 4^3, 8^4)`, `main.tex:415`)**: The fifth factor is printed as
    `[(0, 4, 2, 5, 7, 3, 6, 1)]`, which repeats arc `(0, 4)` from the fourth factor
    (`errata_appendix_item_3_printed_false`, `errata_appendix_item_3_printed_not_arcDecomposition`).
    Replacing the fifth factor by `[(0, 5, 1, 6, 2, 7, 3, 4)]` yields a valid decomposition of $K_8^*$.
  - **Item 7 (`HWP*(12; 4^1, 6^{10})`, `main.tex:429–433`)**: Only 10 factors (`9` $6$-cycle factors
    and `1` $4$-cycle factor) are printed instead of $11$ (`errata_appendix_item_7_printed_false`,
    `errata_appendix_item_7_printed_not_arcDecomposition`). Adding the missing $6$-cycle factor
    `[(0, 5, 1, 6, 2, 8), (3, 10, 4, 11, 7, 9)]` completes a valid decomposition of $K_{12}^*$.
  - In addition, Appendix Items 8 (`main.tex:436`: `[0,5,1,6,2,8)`), 13 (`main.tex:469`: `[0,8,5,2)`),
    69 (`main.tex:924`: `(2,5,14,3,8]`), and 73 (`main.tex:956`: `(6,8,1(0)`) contain delimiter
    typos in the TeX source whose intended tuples verify directly.

## Source & Attribution

- **Title**: *On the Directed Hamilton-Waterloo Problem with Two Cycle Sizes*
- **Author(s)**: Fatih Yetgin, Uğur Odabaşı, Sibel Özkan
- **Copyright**: Copyright © 2022 Fatih Yetgin, Uğur Odabaşı, Sibel Özkan (template line in
  `main.tex` also carries `\copyrightinfo{2008}{University of Calgary}`).
- **Source**: https://arxiv.org/abs/2209.14588 (`arXiv:2209.14588v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint `arXiv:2209.14588v1`. Mathematical definitions, statements, and proofs have been
  translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Mathematical Scope

Every definition, lemma, observation, theorem, and small-order certificate in `arXiv:2209.14588v1`
is formalized faithfully on `SimpleGraph` and `Digraph` carriers — including Burgess and Šajna's
even-cycle directed Oberwolfach characterization
`Digraph.burgess_sajna_even_directedCycleFactorization_iff` (*Electron. J. Combin.* 21(1), #P1.15,
Theorem 1.2) via Tillson's even Hamiltonian decompositions and explicit small-cycle factorizations,
the constructive proof of Burgess–Šajna's bipartite factorization of `K_{(mx/2 : 2)}^*` (Lemma 2.3),
Kotzig's `K_x^* \wr \overline{K}_2` decomposition (Lemma 3.1), both main blow-up constructions
(Lemmas 3.2 and 4.1), the wreath and `Gamma_m` constructions (Lemmas 3.3 and 3.4), the 57 even-order
Appendix certificates (repaired where noted in `## Formalization Notes`), the 17 undirected `K_15`
factorizations, the 18 odd-order `v = 15` Appendix certificates, and explicit new certificates for
the four `v = 15` parameter pairs left open in the preprint (`HWP*(15; 3^{13}, 15^1)`,
`HWP*(15; 3^{13}, 5^1)`, `HWP*(15; 3^{12}, 5^2)`, and `HWP*(15; 3^{11}, 5^3)`).

Because the four previously open `v = 15` cases are resolved explicitly via `Z_3`-orbit shifts,
`lem_4_2_odd_15_unconditional`, `thm_4_3_odd_sufficiency`, `thm_4_3_odd_cycles_iff`, and
`thm_4_4_main_pos_iff` remove the `"except possibly"` caveats on `r ∈ {11, 12, 13}` for `(3, 5)`
and `r = 13` for `(3, 15)` (while `lem_4_2_odd_15` preserves the exact paper statement and
three-branch proof).

## Axioms

All 8 modules in `Papers/arxiv_2209_14588/` compile with zero `sorry`, zero `admit`, and zero custom axioms, relying solely on the three standard Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) and one `PaperLib` `@[megatheorem]` declaration:

- `PaperLib.SimpleGraph.completeEquipartiteGraph_hasCycleFactorization_iff` (`PaperLib/Combinatorics/SimpleGraph/OberwolfachPillars.lean`): the unified complete equipartite uniform Oberwolfach theorem combining Alspach, Schellenberg, Stinson, and Wagner (1989, Theorem 1, `x = 1`) and Liu (2003, Theorem 1.2, `x ≥ 2`), used for the odd-order branch of Theorem 1.1, Theorem 2.4, and Lemma 4.1.

The entire even-cycle development (`EvenConstructions`, `EvenAppendix`, Lemmas 3.1–3.7, and the even-cycle sufficiency theorems), all `CertCheckers`, all `OddAppendix` certificates, and all 12 `Errata` witnesses depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2209_14588.Defs` | Host graphs/digraphs, `HasDirectedOP`, `HasUndirectedHWP`, `HasDirectedHWP`, `gammaDigraph`, Sections 1–2 (Thm 1.1, Lem 1.2, Obs 2.1, Lem 2.2, Lem 2.3, Thm 2.4) |
| `Papers.arxiv_2209_14588.CertCheckers` | Vertex-grouped `Bool` cycle-factorization checkers and soundness theorems (`by decide`) |
| `Papers.arxiv_2209_14588.EvenConstructions` | Lemmas 3.1, 3.2, 3.3, and 3.4 under standard Lean axioms |
| `Papers.arxiv_2209_14588.EvenAppendix` | Kernel-verified `v ∈ {8, 12, 16}` Appendix certificates (`hasDirectedHWP_8_4_8_pos` .. `hasDirectedHWP_16_8_16_even_pos`) |
| `Papers.arxiv_2209_14588.OddAppendix` | 17 undirected `K_15` certificates (`hasUndirectedHWP_15`), 18 printed `K_15^*` certificates, and 4 newly solved `v = 15` certificates |
| `Papers.arxiv_2209_14588.OddCycles` | Lemmas 4.1 and 4.2 (`lem_4_2_odd_15` and `lem_4_2_odd_15_unconditional`) and Theorem 4.3 |
| `Papers.arxiv_2209_14588.MainTheorems` | Lemmas 3.5–3.7, Theorem 3.8, Main Theorem 4.4, and non-vacuity checks |
| `Papers.arxiv_2209_14588.Errata` | Compiling genuine-carrier witnesses and counterexamples for `## Formalization Notes` |

## Upstream Reusable Library Modules

Four paper-independent combinatorial modules live in `PaperLib/`:

- `PaperLib.Combinatorics.SimpleGraph.CycleFactorization` (standard Lean axioms)
- `PaperLib.Combinatorics.SimpleGraph.OberwolfachPillars` (unified Alspach–Schellenberg–Stinson–Wagner and Liu pillar, Kirkman wreath corollary, base cases, and sharpness counterexamples)
- `PaperLib.Combinatorics.Digraph.CycleFactorization` (standard Lean axioms, including constructive Burgess–Šajna bipartite `C_m`-factorization)
- `PaperLib.Combinatorics.Digraph.DirectedOberwolfach` (bidirectional-orientation bridges, Burgess–Šajna even-cycle theorem under standard Lean axioms, Bermond–Šajna odd-cycle corollary, and Tillson `K_4^*` counterexample)
