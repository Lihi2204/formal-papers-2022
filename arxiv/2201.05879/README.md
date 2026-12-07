# Orientation-Preserving and Orientation-Reversing Mappings: A New Description

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Peter M. Higgins and Alexei Vernitski
- **Source**: `arXiv:2201.05879v1` (January 15, 2022; `Orientation-preserving-version-January-2022.tex`)
- **Modules**: `Papers/arxiv_2201_05879/{Defs,Triples,Chords}.lean` (`Papers.arxiv_2201_05879`)

## Formalization Notes

The notes below record two statement discrepancies encountered when formalizing Peter M. Higgins and
Alexei Vernitski, *Orientation-preserving and orientation-reversing mappings: a new description*,
`arXiv:2201.05879v1` (January 15, 2022; `Orientation-preserving-version-January-2022.tex`).

### 1. Section 2, Theorem 3: Rank-$2$ Transformations for $n \ge 4$

- **Source location**: `Orientation-preserving-version-January-2022.tex` (`arXiv:2201.05879v1`),
  Section 2, Theorem 3 (lines 115–119) and Case 3 of its proof (line 141),
  which also proves a statement attributed without proof to Proposition 1.1 of Levi and Mitchell
  (2006).
- **Statement in `arXiv:2201.05879v1`**: For $\alpha \in \mathcal{T}_n$, $\alpha \in \mathcal{OP}_n$
  (resp. $\alpha \in \mathcal{OR}_n$) if and only if for every triple $S = (i, j, k)$ of members of
  $[n]$, $S\alpha$ has the same (resp. the opposite) orientation as $S$.
- **Note**: The forward implication ($\Rightarrow$) holds unconditionally for all $n \in
  \mathbb{N}$ and all $\alpha \in \mathcal{T}_n$. In Case 3 of the converse ($\Leftarrow$) proof
  (line 141), where $i \neq j$ satisfy $i\alpha > (i + 1)\alpha$, $j\alpha > (j + 1)\alpha$,
  $i\alpha = j\alpha$, and $(i + 1)\alpha = (j + 1)\alpha$, the proof selects $k \in [n]$ with
  $k\alpha \notin \{i\alpha, (i + 1)\alpha\}$ by invoking $\lvert\mathrm{im}(\alpha)\rvert \ge 3$.
  However, for $n \ge 4$, assuming $\alpha \notin \mathcal{OP}_n$ (or $\alpha \notin
  \mathcal{OR}_n$) does not imply $\lvert\mathrm{im}(\alpha)\rvert \ge 3$: as noted in Section 1
  (line 106), $\mathcal{OP}_n \cap \mathcal{OR}_n = \{\alpha \in \mathcal{P}_n:
  \lvert\mathrm{im}(\alpha)\rvert \le 2\}$ already restricts to $\alpha \in \mathcal{P}_n$, and
  there exist transformations of image size $2$ lying outside $\mathcal{P}_n$.

  Concretely, for $n = 4$, let $\alpha \in \mathcal{T}_4$ be given by
  $$0\alpha = 0,\quad 1\alpha = 1,\quad 2\alpha = 0,\quad 3\alpha = 1.$$
  Then $(0, 1, 2, 3)\alpha = (0, 1, 0, 1)$, which is neither cyclic nor anti-cyclic (as observed on
  line 69 of the paper), so $\alpha \notin \mathcal{OP}_4$ and $\alpha \notin \mathcal{OR}_4$. Yet
  every triple $S = (i, j, k) \in [4]^3$ maps to a length-$3$ sequence in $\{0, 1\}^3$, and every
  length-$3$ sequence with at most two distinct entries is simultaneously cyclic and anti-cyclic.
  Moreover, for every triple $(i, j, k) \in [4]^3$, at least one element of $[4]$ does not occur in
  $\{i, j, k\}$, so there exists $\beta \in \mathcal{OP}_4 \cap \mathcal{OR}_4$ agreeing with
  $\alpha$ on $\{i, j, k\}$; hence no condition depending only on individual triples and their
  images can separate $\alpha$ from $\mathcal{OP}_4 \cap \mathcal{OR}_4$. (By contrast, Section 3's
  quadruple characterization in Theorem 7 distinguishes $\alpha$ immediately via $S = (0, 1, 2, 3)$.)
- **Verified Lean counterexample (`Papers/arxiv_2201_05879/Triples.lean`)**:
  - `Papers.arxiv_2201_05879.alternatingModTwo`: $\alpha = \mathopen{!}[0, 1, 0, 1]: \mathrm{Fin}\,4 \to
    \mathrm{Fin}\,4$.
  - `Papers.arxiv_2201_05879.not_isOrientationPreserving_alternatingModTwo`,
    `Papers.arxiv_2201_05879.not_isOrientationReversing_alternatingModTwo`, and
    `Papers.arxiv_2201_05879.not_mem_orientationSet_alternatingModTwo`: $\alpha \notin \mathcal{OP}_4$,
    $\alpha \notin \mathcal{OR}_4$, and $\alpha \notin \mathcal{P}_4$, with
    `Papers.arxiv_2201_05879.card_image_alternatingModTwo` proving $\lvert\mathrm{im}(\alpha)\rvert = 2$.
  - `Papers.arxiv_2201_05879.alternatingModTwo_triple_both_orientations`: for every $i, j, k \in
    \mathrm{Fin}\,4$, $[\alpha(i), \alpha(j), \alpha(k)]$ is both cyclic and anti-cyclic.
  - `Papers.arxiv_2201_05879.exists_op_and_or_eq_alternatingModTwo_on_triple`: for every $i, j, k \in
    \mathrm{Fin}\,4$, there exists $\beta \in \mathcal{OP}_4 \cap \mathcal{OR}_4$ with
    $\beta(i) = \alpha(i)$, $\beta(j) = \alpha(j)$, and $\beta(k) = \alpha(k)$.
- **Amended statements (`Papers/arxiv_2201_05879/Triples.lean`)**:
  - Unconditional necessity: `Papers.arxiv_2201_05879.IsOrientationPreserving.triple_orientation` and
    `Papers.arxiv_2201_05879.IsOrientationReversing.triple_orientation`.
  - Sharp equivalence whenever $\lvert\mathrm{im}(\alpha)\rvert \ne 2$ (covering
    $\lvert\mathrm{im}(\alpha)\rvert \ge 3$ as in Case 3 of the proof, as well as
    $\lvert\mathrm{im}(\alpha)\rvert \le 1$, $\alpha \in \mathcal{P}_n$, and all $n \le 3$):
    `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_triple`,
    `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_triple`,
    `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_btw`,
    `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_btw`,
    `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_triple_of_three_le_card`,
    `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_triple_of_three_le_card`,
    `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_triple_of_mem_orientationSet`,
    `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_triple_of_mem_orientationSet`,
    `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_triple_of_le_three`, and
    `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_triple_of_le_three`.
  - Exact unconditional characterization on all of $\mathcal{T}_n$:
    `Papers.arxiv_2201_05879.forall_triple_preserve_iff` and `Papers.arxiv_2201_05879.forall_triple_reverse_iff` prove
    that preserving (resp. reversing) orientation on all triples is equivalent to $\alpha \in
    \mathcal{OP}_n \lor \lvert\mathrm{im}(\alpha)\rvert = 2$ (resp. $\alpha \in \mathcal{OR}_n \lor
    \lvert\mathrm{im}(\alpha)\rvert = 2$).

### 2. Section 1, Non-Closure of $\mathcal{OR}_n$ for $n \le 2$

- **Source location**: `Orientation-preserving-version-January-2022.tex` (`arXiv:2201.05879v1`),
  Section 1 (line 104).
- **Statement in `arXiv:2201.05879v1`**: "However $\mathcal{OR}_n$ is not a semigroup."
- **Note**: For $n \le 2$, every sequence of length $n$ has length at most $2$ and is therefore
  anti-cyclic, so $\mathcal{OR}_n = \mathcal{T}_n$ coincides with all of $\mathrm{End}(\mathrm{Fin}\,n)$
  and is closed under multiplication. Non-closure of $\mathcal{OR}_n$ under multiplication holds if
  and only if $n \ge 3$ (for example, $\mathrm{Fin.rev} \in \mathcal{OR}_n$ satisfies
  $\mathrm{Fin.rev}^2 = \mathrm{id} \notin \mathcal{OR}_n$ for every $n \ge 3$).
- **Verified Lean witnesses and amended statements (`Papers/arxiv_2201_05879/Defs.lean`)**:
  - `Papers.arxiv_2201_05879.orientationReversingSet_eq_univ_of_le_two` and
    `Papers.arxiv_2201_05879.mulClosed_orientationReversingSet_of_le_two`: for $n \le 2$,
    $\mathcal{OR}_n = \mathcal{T}_n$ is closed under multiplication.
  - `Papers.arxiv_2201_05879.not_mulClosed_orientationReversingSet`: for $3 \le n$, $\mathcal{OR}_n$
    is not closed under multiplication.
  - `Papers.arxiv_2201_05879.not_mulClosed_orientationReversingSet_iff`: unconditional
    characterization proving non-closure holds if and only if $3 \le n$.

## Source & Attribution

- **Title**: *Orientation-preserving and orientation-reversing mappings: a new description*
- **Author(s)**: Peter M. Higgins, Alexei Vernitski
- **Copyright**: Copyright © 2022 Peter M. Higgins, Alexei Vernitski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.05879v1 (`arXiv:2201.05879v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes all three sections of `arXiv:2201.05879v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no unproven
conjecture hypotheses:

- **Finite cycle and transformations**: $[n] = \{0, 1, \dots, n - 1\}$ is modeled on `Fin n` with
  its standard linear and circular orders (`Mathlib.Order.Circular.ZMod`), finite sequences on
  `List (Fin n)` (and `List α` over general preorders and linear orders), and the full
  transformation monoid $\mathcal{T}_n$ on `Function.End (Fin n)` (noting that all stated
  set-product and submonoid identities hold identically for function composition `(α * β) x = α (β x)`).
- **Euclidean circle and chords**: Section 3 places $\{0, 1, \dots, n - 1\}$ clockwise around the
  unit sphere in `EuclideanSpace ℝ (Fin 2)` via
  $\mathrm{circleVertex}(n, a) = (\cos(2\pi a / n), -\sin(2\pi a / n))$ and models each chord $ac$
  (including degenerate one-point chords when $a = c$) as the closed Euclidean line segment
  `segment ℝ (circleVertex n a) (circleVertex n c)`.
- **Note on Section 1 ($\mathcal{OR}_n$ non-closure) and Section 2 (Theorem 3)**: Non-closure of
  $\mathcal{OR}_n$ under multiplication holds sharply for $n \ge 3$ (whereas $\mathcal{OR}_n =
  \mathcal{T}_n$ for $n \le 2$), and Case 3 of Theorem 3's sufficiency argument uses
  $\lvert\mathrm{im}(\alpha)\rvert \ge 3$ (while rank-$2$ transformations outside $\mathcal{P}_n$
  such as `alternatingModTwo` on $\mathrm{Fin}\,4$ preserve all triple orientations). Both sharp
  equivalences and unconditional classifications are proved in `Defs.lean` and `Triples.lean`; see
  `## Formalization Notes`.

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2201_05879/Defs.lean` | Section 1 & Section 3 (Def. 4) | Cyclic variants, `IsCyclicSeq`, `IsAntiCyclicSeq`, `IsOrientedSeq`, `IsUniquelyOrientedSeq`, `SameOrientation`, `uniquelyOrientedSetoid`, chain characterizations, subsequence inheritance, Definition 1 (`IsOrientationPreserving`, `IsOrientationReversing`, `orientationSet`), Lemma 2, submonoid and pointwise-product identities on $\mathcal{OP}_n$, $\mathcal{OR}_n$, and $\mathcal{P}_n$, and Definition 4 (`circleVertex`, `circleChord`, `HasChordProperty`). |
| `Papers/arxiv_2201_05879/Triples.lean` | Section 2 | Circular-order `btw` characterization of cyclic/anti-cyclic triples, unconditional necessity of Theorem 3, the rank-$2$ counterexample `alternatingModTwo` on `Fin 4`, sharp sufficiency and equivalence for $\lvert\mathrm{im}(\alpha)\rvert \ne 2$ (and $\lvert\mathrm{im}(\alpha)\rvert \ge 3$, $\alpha \in \mathcal{P}_n$, $n \le 3$), and exact unconditional classifications over all `Fin n → Fin n`. |
| `Papers/arxiv_2201_05879/Chords.lean` | Section 3 | Vertex-on-chord and injectivity lemmas, Lemma 5 (Euclidean chords $ac$ and $bd$ meet iff $[a, b, c, d]$ is oriented), Proposition 6, Theorem 7(a) ($\alpha \in \mathcal{P}_n$ iff $\alpha$ preserves oriented quadruples), Theorem 7(b) (`HasChordProperty α ↔ α ∈ orientationSet n`), submonoid equality `chordPropertySubmonoid n = orientationSubmonoid n`, and Figure 3.1 examples. |

## Key Results Correspondence

| Paper Result (`arXiv:2201.05879v1`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, cyclic variants & chain equivalence | `List.IsRotated`, `Papers.arxiv_2201_05879.isRotated_iff_exists_fin`, `Papers.arxiv_2201_05879.isCyclicSeq_iff_exists_isRotated_isChain`, `Papers.arxiv_2201_05879.isAntiCyclicSeq_iff_exists_isRotated_isChain` |
| Section 1, inheritance by subsequences | `Papers.arxiv_2201_05879.IsCyclicSeq.sublist`, `Papers.arxiv_2201_05879.IsAntiCyclicSeq.sublist`, `Papers.arxiv_2201_05879.IsOrientedSeq.sublist` |
| Section 1, $\lvert S \rvert \le 2$ dichotomy & unique orientation | `Papers.arxiv_2201_05879.isCyclicSeq_iff_isAntiCyclicSeq_of_card_toFinset_le_two`, `Papers.arxiv_2201_05879.isUniquelyOrientedSeq_iff_three_le_card_toFinset` |
| Definition 1 ($\mathcal{OP}_n$, $\mathcal{OR}_n$, $\mathcal{P}_n$) | `Papers.arxiv_2201_05879.IsOrientationPreserving`, `Papers.arxiv_2201_05879.IsOrientationReversing`, `Papers.arxiv_2201_05879.orientationPreservingSet`, `Papers.arxiv_2201_05879.orientationReversingSet`, `Papers.arxiv_2201_05879.orientationSet` |
| Lemma 2 | `Papers.arxiv_2201_05879.sameOrientation_map_of_isOrientationPreserving`, `Papers.arxiv_2201_05879.sameOrientation_map_reverse_of_isOrientationReversing` |
| Section 1, semigroup & product identities | `Papers.arxiv_2201_05879.orientationPreservingSubmonoid`, `Papers.arxiv_2201_05879.orientationReversingSet_eq_univ_of_le_two`, `Papers.arxiv_2201_05879.mulClosed_orientationReversingSet_of_le_two`, `Papers.arxiv_2201_05879.not_mulClosed_orientationReversingSet`, `Papers.arxiv_2201_05879.not_mulClosed_orientationReversingSet_iff`, `Papers.arxiv_2201_05879.orientationReversingSet_mul_self`, `Papers.arxiv_2201_05879.orientationReversingSet_mul_orientationPreservingSet`, `Papers.arxiv_2201_05879.orientationPreservingSet_mul_orientationReversingSet`, `Papers.arxiv_2201_05879.orientationPreservingSet_inter_orientationReversingSet`, `Papers.arxiv_2201_05879.orientationSubmonoid` |
| Theorem 3 | `Papers.arxiv_2201_05879.IsOrientationPreserving.triple_orientation`, `Papers.arxiv_2201_05879.IsOrientationReversing.triple_orientation`, `Papers.arxiv_2201_05879.isOrientationPreserving_iff_forall_triple`, `Papers.arxiv_2201_05879.isOrientationReversing_iff_forall_triple`, `Papers.arxiv_2201_05879.forall_triple_preserve_iff`, `Papers.arxiv_2201_05879.forall_triple_reverse_iff` |
| Definition 4 (circle vertices, chords, chord property) | `Papers.arxiv_2201_05879.circleVertex`, `Papers.arxiv_2201_05879.circleChord`, `Papers.arxiv_2201_05879.HasChordProperty` |
| Lemma 5 | `Papers.arxiv_2201_05879.circleChord_inter_nonempty_iff_isOrientedSeq` |
| Proposition 6 | `Papers.arxiv_2201_05879.hasChordProperty_iff_forall_quadruple_isOrientedSeq` |
| Theorem 7(a) | `Papers.arxiv_2201_05879.mem_orientationSet_iff_forall_quadruple_isOrientedSeq` |
| Theorem 7(b) & chord semigroup equality | `Papers.arxiv_2201_05879.hasChordProperty_iff_mem_orientationSet`, `Papers.arxiv_2201_05879.chordPropertySubmonoid_eq_orientationSubmonoid` |
