# Geodesic Words in the Central Extension of the Klein Bottle Group (`arXiv:2204.07383v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Oleg Chistov and Ruslan Magdiev, *Geodesic words in central extension of
the Klein bottle group* (`arXiv:2204.07383v2`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record literal statement discrepancies encountered while formalizing Oleg Chistov and
Ruslan Magdiev, *Geodesic words in central extension of the Klein bottle group*
(`arXiv:2204.07383v2`, compiled from `main.tex`). Every discrepancy
below is backed by a compiling counterexample theorem proved under standard Lean axioms and is
accompanied by the sharp amended statement formalized in `Papers/arxiv-2204.07383/`.

### 1. Omitted Even-Relator Hypothesis in Lemma 5.3 (label `DEC`)

- **Location**: `main.tex`, Section 5, Lemma 5.3 (label `DEC`, lines 313–320).
- **Statement in source**: *"The element $g \in G$ is a dead end if and only if for each letter
  $s \in S \cup S^{-1}$, $g$ has a geodesic representative ending with this letter."*
- **Note**: Unlike the preceding two lemmas (Lemma 5.1, label `EvenRelatorLemma`, and Lemma 5.2,
  label `LastLetterLemma`), the statement omits the even-relator assumption that its proof
  invokes via Lemma 5.2. Without even relators, a dead-end element can satisfy
  $l(g s) = l(g)$ for some generator $s$ without admitting a geodesic representative ending in
  $s^{-1}$.
- **Counterexample**: In the finitely presented group $\langle a \mid a^3 = 1 \rangle$, the
  generator $a$ has word length $1$ and satisfies $l(a \cdot a) = l(a^{-1}) = 1 \le 1$ and
  $l(a \cdot a^{-1}) = l(1) = 0 \le 1$, so $a$ is a dead end; however, $a$ has no geodesic
  representative ending in $a^{-1}$
  (`Papers.arxiv_2204_07383.cyclicThree_deadEnd_without_inv_lastLetter` in
  `Papers/arxiv-2204.07383/EvenRelators.lean`).
- **Formalization**: Unconditionally, having geodesic representatives ending in every signed
  generator characterizes *strict* dead ends ($l(g s) < l(g)$ for all $s \in S \cup S^{-1}$,
  `isStrictDeadEndElement_iff_forall_lastLetter`); under `HasEvenRelators`, dead ends and strict
  dead ends coincide and the criterion holds as stated
  (`isDeadEndElement_iff_forall_lastLetter_of_even`).

### 2. Inverted Sign and $k = 0$ Case in Lemma 5.4 (Subsection 5.1)

- **Location**: `main.tex`, Subsection 5.1, Lemma 5.4 and following corollary paragraph
  (lines 333–340).
- **Statement in source**: *"All geodesic representatives of the element $(k, 0, 0)$ are cyclic
  shifts of the word $w = b^{-k} a^{-1} b^{-k} a$."* Followed by: *"This lemma implies that
  $(k, 0, 0)$ has no geodesic representative ending with the letter $b^{-1}$..."*
- **Note**:
  1. Under the paper's normal form $(k, m, n) = \{a, b\}^k b^m a^n$ (Section 4, lines 229 and
     244), $b^{-k} a^{-1} b^{-k} a$ evaluates to $\{a, b\}^{-k} = (-k, 0, 0) \neq (k, 0, 0)$ for
     every $k \neq 0$ (`eval_paperLoopWord_eq_neg`, `eval_paperLoopWord_ne_ckT_zpow` in
     `Papers/arxiv-2204.07383/StandardWords.lean`).
  2. At $k = 0$, the identity $(0, 0, 0) = 1$ has unique geodesic representative `[]` of length
     $0$, whereas the unreduced word $a^{-1} a$ has length $2$
     (`not_isGeodesic_ckLoopWord_zero`, `isGeodesic_ckT_zero_iff`).
  3. Consequently, for $k < 0$, $(k, 0, 0)$ does admit geodesic representatives ending in $b^{-1}$:
     at $k = -1$, $a^{-1} b^{-1} a b^{-1}$ is a geodesic representative of $(-1, 0, 0)$ ending in
     $b^{-1}$ (`exists_geodesic_ckT_inv_end_b_inv`).
- **Formalization**: For every $k \neq 0$, the geodesic representatives of $(k, 0, 0)$ are precisely
  the cyclic shifts of $b^k a^{-1} b^k a$ (`isGeodesic_ckT_zpow_iff_cyclicShift`). Accordingly,
  $(k, 0, 0)$ has no geodesic representative ending in $b^{-1}$ when $k > 0$
  (`not_exists_geodesic_ckT_zpow_end_b_inv_of_pos`) and none ending in $b$ when $k < 0$
  (`not_exists_geodesic_ckT_zpow_end_b_of_neg`), so $(k, 0, 0)$ and all prefixes of its geodesic
  representatives are still dead-end-free for all $k \in \mathbb{Z}$
  (`not_isDeadEndElement_ckT_zpow`, `not_isDeadEndElement_of_prefix_geodesic_ckT_zpow`).

### 3. Boundary $n = 0$ Exclusion for $a$-Continuation in Theorem 3 / Theorem 5.12

- **Location**: `main.tex`, Section 2, Theorem 3 (lines 150–166) and Subsection 5.2, Theorem 5.12
  (lines 416–433).
- **Statement in source** (under Subsection 4.1's standing convention $m \ge 0, n \ge 0$):
  1. Any geodesic representative of $(k, m, n)$ can be continued with $a$ and $b^{-1}$ when
     $k < 0 \land |k| > m$.
  2. Any geodesic representative of $(k, m, n)$ can be continued with $a$ and $b$ when
     $k < 0 \land |k| \le m$ and $n \bmod 2 = 0$.
  3. Any geodesic representative of $(k, m, n)$ can be continued with $a$ and $b^{-1}$ when
     $k < 0 \land |k| \le m$ and $n \bmod 2 \neq 0$.
  4. Any geodesic representative of $(k, m, n)$ can be continued with $a$ and $b$ when $k > 0$.
- **Note**: Under the standing convention $m \ge 0, n \ge 0$, branches 1, 2, and 4 include
  $n = 0$. For every $k \neq 0$ and every $m \in \mathbb{Z}$, the exact word length of $(k, m, 0)$
  is $|k + m| + |k| + 2$, whereas $(k, m, 0) \cdot a = (k, m, 1)$ has word length
  $|k + m| + |k| + 1$. Thus *no* geodesic representative of $(k, m, 0)$ ($k \neq 0$) continues
  geodesically with $a$ (or $a^{-1}$).
- **Counterexamples** (`Papers/arxiv-2204.07383/StandardWords.lean`):
  - Universal obstruction: `not_isGeodesic_append_a_of_n_zero_k_ne_zero`.
  - Branch 1 at $(-1, 0, 0)$: length $4 \to 3$ (`counterexample_branch1_n_zero`).
  - Branch 2 at $(-1, 1, 0)$: length $3 \to 2$ (`counterexample_branch2_n_zero`).
  - Branch 4 at $(1, 0, 0)$ and $(1, 1, 0)$: lengths $4 \to 3$ and $5 \to 4$
    (`counterexample_branch4_n_zero`).
- **Formalization**: Requiring $1 \le n$ in branches 1, 2, and 4 (branch 3 already forces $n \ge 1$
  from $n \ge 0$ and $n \bmod 2 \neq 0$) yields all four statements sharply
  (`isGeodesic_append_of_k_neg_gt_m`, `isGeodesic_append_of_k_neg_le_m_even`,
  `isGeodesic_append_of_k_neg_le_m_odd`, `isGeodesic_append_of_k_pos`), while vertical
  $b^{\pm 1}$-continuation holds at all $n \in \mathbb{Z}$ including $n = 0$
  (`isGeodesic_append_b_inv_of_k_neg_gt_m`, `isGeodesic_append_b_of_k_neg_le_m_even`,
  `isGeodesic_append_b_of_k_pos`).

### 4. Sign Typo in Even Castling (Definition 5.13, label `kok`, Item 1)

- **Location**: `main.tex`, Subsection 5.2, Definition 5.13 (label `kok`, item 1, line 467).
- **Statement in source**: *"If there is subword $b^{\pm} a^2$ or $a^2 b^{\pm}$. Then one can
  change it with $a^2 b^{\mp}$ or $b^{\mp} a^2$."*
- **Note**: Because $a^2$ is central in $cK$ (Lemma 4.1), commuting $b^{\pm 1}$ past $a^2$
  *preserves* the sign of $b$; inverting the exponent to $b^{\mp 1}$ changes the group element.
- **Counterexample**: $b a^2$ is geodesic and evaluates to $(0, 1, 2)$, whereas $a^2 b^{-1}$
  evaluates to $(0, -1, 2) \neq (0, 1, 2)$; by contrast $a^2 b$ evaluates to $(0, 1, 2)$ and is
  geodesic (`ckEval_evenCastling_literal_counterexample` in
  `Papers/arxiv-2204.07383/BasicMoves.lean`).
- **Formalization**: `EvenCastlingStep` performs the sign-preserving swap
  $b^{\pm 1} a^{\pm 2} \leftrightarrow a^{\pm 2} b^{\pm 1}$, which preserves both group evaluation
  and geodesicity (`BasicMoveStep.ckEval_eq`, `BasicMoveStep.isGeodesic`).

### 5. Exponent-Sign Typo in Detowering (Definition 5.13, label `kok`, Item 2)

- **Location**: `main.tex`, Subsection 5.2, Definition 5.13 (label `kok`, item 2, line 469).
- **Statement in source**: *"If there is subword $w_0 = b^{\pm x} a b^{\mp x}$ where
  $x \le 0$ and subword $w_1 = \dots a \dots$, then you can change $w_0$ to
  $b^{\pm x \mp 1} a b^{\pm x \mp 1}$ and transform $w_1$ with $\dots b^{\pm} a b^{\pm} \dots$ at
  the same moment."*
- **Note**: The asymmetric subword $b^s a b^{-s}$ does not satisfy
  $b^s a b^{-s} = \{a, b\}^s a$; rather, the central relation is $b^s a b^s = \{a, b\}^s a$.
  Replacing an asymmetric subword $b a b^{-1}$ by $a$ while replacing $a$ by $b a b$ changes the
  represented group element.
- **Counterexample**: $b a b^{-1} a$ is geodesic and evaluates to $(-1, 2, 2)$, whereas replacing
  $b a b^{-1}$ by $a$ and the second $a$ by $b a b$ produces $a b a b$, which evaluates to
  $(1, 0, 2) \neq (-1, 2, 2)$ (`ckEval_detowering_literal_counterexample` in
  `Papers/arxiv-2204.07383/BasicMoves.lean`).
- **Formalization**: `DetoweringStep` uses the symmetric tower subword
  $b^{\pm 1} a^{\pm 1} b^{\pm 1} \leftrightarrow a^{\pm 1}$ (realizing height-$s$ detowering
  $b^{\pm s} a^{\pm 1} b^{\pm s} \leftrightarrow b^{\pm(s-1)} a^{\pm 1} b^{\pm(s-1)}$ for every
  $s \ge 1$ via `detoweringStep_tower_of_height`), which preserves both group evaluation and
  geodesicity.

### 6. Vertical Fiber $n = 0$ ($k \neq 0$) Boundary in Theorem 2 / Theorem 5.16 (label `ll`)

- **Location**: `main.tex`, Section 2, Theorem 2 (lines 145–146) and Subsection 5.2,
  Theorem 5.16 (label `ll`, lines 677–683).
- **Statement in source**: *"Any geodesic representative of element $(k, m, n)$ can be obtained
  from a standard geodesic representative by finitely many applying basic moves."*
- **Note**: Under Subsection 4.1's standing convention $m \ge 0, n \ge 0$, the vertical
  fiber $n = 0$ with $k \neq 0$ contains elements with multiple geodesic representatives to which
  none of the three basic moves (even castling, detowering, clipping) can apply, because every
  geodesic word has horizontal letter sequence $[a, a^{-1}]$ or $[a^{-1}, a]$ (so it contains no
  $a^{\pm 2}$, no two equal-sign horizontal letters for detowering, and no reduced odd-distance
  corner flip pair).
- **Counterexample**: For $(1, 0, 0) = \{a, b\}$, the words $w_1 = b a b a^{-1}$ and
  $w_2 = a b a^{-1} b$ are distinct geodesic representatives of $(1, 0, 0)$, yet there exists no
  word $w'$ with `BasicMoveStep w₁ w'` (`no_basicMove_at_n_zero_counterexample` in
  `Papers/arxiv-2204.07383/BasicMoves.lean`).
- **Formalization**: For all $n \neq 0$, the three basic moves suffice to connect `standardWord` to
  every geodesic representative (`reflTransGen_basicMoveStep_from_rawStandardWord` for $n \ge 1$
  and `reflTransGen_basicMoveStep_of_n_ne_zero` for all $n \neq 0$ in
  `Papers/arxiv-2204.07383/MoveCompleteness.lean`). Augmenting `BasicMoveStep` with the
  vertical-fiber cycle move `LoopCycleStep` (`a b^k a^{-1} \leftrightarrow a^{-1} b^k a` and
  commutation of $b^{\pm 1}$ across $a^{\pm 1} b^k a^{\mp 1}$) yields complete connectivity across
  all $(k, m, n) \in \mathbb{Z}^3$ (`reflTransGen_extendedBasicMoveStep`).

### 7. Bounding Rectangle `ABCD` Vertical Coordinates in Definition 5.13 (label `kok`, Item 3)

- **Location**: `main.tex`, Subsection 5.2, Definition 5.13 (label `kok`, item 3, lines 471–478).
- **Statement in source**: Defines the vertical $y$-coordinates of the rectangle $ABCD$ over
  $[0, n]$ by five case bullets:
  - $k < 0 \land m > 0$: $y \in [k + m, -k]$ (line 473);
  - $k < 0 \land m < 0$: $y \in [m + k, m - k]$ (line 474);
  - $k > 0 \land m > 0$: $y \in [-k, k + m]$ (line 475);
  - $k > 0 \land m < 0$: $y$ between $m$ and $k + m$ (line 476);
  - $k < m$: $y \in [0, m]$ (line 477).
- **Note**:
  1. Line 473 omits the condition $|k| > m$ (i.e. $k + m < 0$) and overlaps line 477 ($k < m$): for
     $-m < k < 0 < m$, the interval $[k + m, -k]$ is inverted or strictly smaller than $[0, m]$ and
     fails to contain geodesic polylines starting at height $0$ or reaching height $m$.
  2. Lines 474 and 476 explicitly state $m < 0$ cases whose intervals omit height $0$ (where every
     polyline starting without initial $b$-steps begins): for $k < 0 \land m < 0$, the even-column
     exponents sum to $k + m < 0$ and the odd-column exponents sum to $k < 0$ (which step upward in
     the Cayley grid), so heights span $[k + m, -k]$, not $[m + k, m - k]$; similarly, for
     $k > 0 \land m < 0$ with $k + m \le 0$, heights span $[m, 0]$, not $[m, k + m]$.
- **Counterexamples** (`abcd_literal_rectangle_counterexamples` in
  `Papers/arxiv-2204.07383/YoungDiagrams.lean`):
  1. At $(-1, 3, 4)$ ($k < 0 \land m > 0$), $a b^{-1} a^3 b^2$ is geodesic with heights
     $[0, 1, 1, 1] \not\subseteq [2, 1]$.
  2. At $(-1, -2, 2)$ ($k < 0 \land m < 0$), $a b^{-1} a b^{-3}$ is geodesic with heights
     $[0, 1] \not\subseteq [-3, -1]$.
  3. At $(1, -2, 2)$ ($k > 0 \land m < 0$), $a b a b^{-1}$ is geodesic with heights
     $[0, -1] \not\subseteq [-2, -1]$.
- **Formalization**: Defining
  $y_{\min}(k, m) = \min(0, k + m) + \min(0, -k)$ and
  $y_{\max}(k, m) = \max(0, k + m) + \max(0, -k)$ (`yMin`, `yMax`, `yMin_yMax_quadrants`,
  `yMin_yMax_regimes` in `Papers/arxiv-2204.07383/YoungDiagrams.lean`) bounds every geodesic
  polyline (`polylineHeights_mem_bounds`) and yields Lemma 5.14
  (`geodesic_eq_iff_youngDiagrams_eq`) unconditionally for all $k, m \in \mathbb{Z}$ and $1 \le n$.

## Source & Attribution

- **Title**: *Geodesic words in central extension of the Klein bottle group*
- **Author(s)**: Oleg Chistov, Ruslan Magdiev
- **Copyright**: Copyright © 2022 Oleg Chistov, Ruslan Magdiev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.07383 (`arXiv:2204.07383v2`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Mathematical Overview & Scope

The paper studies the central extension
$$cK = \langle a, b \mid [a b a^{-1} b, a] = [b, a b a^{-1} b] = 1 \rangle$$
of the Klein bottle fundamental group $\pi_1(K) = \langle a, b \mid a b a^{-1} b \rangle$ with
respect to the standard two-element generating set $\{a, b\}$, establishing:

1. **Presentations, normal forms, and Cayley-graph geometry** (`Model.lean`, `Contours.lean`):
   explicit normal-form group isomorphisms $\pi_1(K) \simeq^* \mathbb{Z}^2$ and
   $cK \simeq^* \mathbb{Z}^3$ with multiplication
   $(k_1 + k_2 + m_2(n_1 \bmod 2),\, m_1 + m_2(-1)^{n_1},\, n_1 + n_2)$, topological
   identification $\pi_1(K) \simeq^* \pi_1(\text{KleinBottle})$, the central short exact sequence
   $1 \to \langle \{a, b\} \rangle \to cK \to \pi_1(K) \to 1$, centrality of $a^2$ (Lemma 4.1),
   Cayley-graph projection and coordinate-reflection isometries, combinatorial Dehn area lower
   bounds, and vanishing signed area on even-width rectangular contours (Lemma 4.2, label `cut`).
2. **General evenly presented groups and dead-end criteria** (`EvenRelators.lean`):
   modulo-`2` word-length parity, `±1` step dichotomy, absence of depth-`1` dead ends
   (Lemma 5.1, label `EvenRelatorLemma`), last-letter geodesic continuation
   (Lemma 5.2, label `LastLetterLemma`), the dead-end last-letter criterion
   (Lemma 5.3, label `DEC`), and the strict-prefix standard-language criterion for
   dead-end-freeness (Theorem 4 / Theorem 5.11, label `kek`, together with a sharpness
   counterexample showing that strict prefixes `w <+: u ∧ w ≠ u` cannot be weakened to weak
   prefixes on $\langle a \mid a^2 = 1 \rangle$).
3. **Word length, standard representatives, dead-end freeness, and continuations**
   (`StandardWords.lean`): universal closed-form word-length formula on $cK$, exact parity-column
   classification of all geodesic words, standard representatives $b^{k+m} a b^k a^{n-1}$ (with
   automatic free reduction in `FreeGroup Gen` and explicit reduced list representative `b^m` at
   $(0, m, 0)$), geodesicity of $St(cK, \{a, b\})$ (Proposition 5.10), cyclic-shift classification
   of geodesics on the central fiber $(k, 0, 0)$ (Lemma 5.4), global absence of dead-end elements
   and words in $cK$ (Theorem 1 / Lemmas 5.5–5.9), and the four geodesic continuation regimes
   (Theorem 3 / Theorem 5.12, with the sharp $n \ge 1$ boundary).
4. **Horizontal profiles, Young diagrams, basic moves, and connectivity** (`HorizProfile.lean`,
   `YoungDiagrams.lean`, `BasicMoves.lean`, `MoveCompleteness.lean`): unique horizontal profile
   decomposition $b^{r_0} a b^{r_1} a \dots a b^{r_n}$ for $n \ge 1$, unified bounding rectangle
   $[0, n] \times [y_{\min}(k, m), y_{\max}(k, m)]$ across all $k, m \in \mathbb{Z}$
   (Definition 5.13(3), label `kok`), `YoungDiagram` complements, corner-flip preservation, and
   injectivity (Lemma 5.14), soundness and symmetry of the three repaired basic moves (even
   castling, detowering, clipping; Lemma 5.15), completeness of the three basic moves for all
   $n \neq 0$, and full connectivity over all $(k, m, n) \in \mathbb{Z}^3$ via
   `ExtendedBasicMoveStep` (Theorem 2 / Theorem 5.16, label `ll`).

All compiled definitions, lemmas, propositions, and theorems of `main.tex`
are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms. Seven literal statement discrepancies in the source
preprint (each with a machine-checked counterexample and adjusted formulation) are recorded in
`## Formalization Notes`.

## Module Map

| File | Main contents |
|:--- |:--- |
| `Papers/arxiv-2204.07383.lean` | Umbrella module re-exporting all eight submodules. |
| `Papers/arxiv-2204.07383/EvenRelators.lean` | Geodesic languages, `IsDeadEndElement` / `Group.IsDeadEnd`, `TupleNormalForm`, `dehnArea`, Lemmas 5.1–5.3 (labels `EvenRelatorLemma`, `LastLetterLemma`, `DEC`), and Theorem 4 / Theorem 5.11 (label `kek`). |
| `Papers/arxiv-2204.07383/Model.lean` | `KleinBottleGroup`, `CentralKleinGroup`, `KleinNormalForm`, `CKNormalForm`, `kleinBottleFundamentalGroupEquiv`, Lemma 4.1 (`ckA_sq_mem_center`), and the central short exact sequence. |
| `Papers/arxiv-2204.07383/Contours.lean` | Cayley-graph projection & reflection isometries, `hasEvenRelators_ckRelators`, `natAbs_ckSignedArea_le_dehnArea`, and Lemma 4.2 (label `cut`). |
| `Papers/arxiv-2204.07383/StandardWords.lean` | `ckWordLengthFormula`, parity-column geodesic classification, `standardWord`, Proposition 5.10 (`ckStandardLanguage_isGeodesic`), Lemma 5.4 (cyclic shifts), Theorem 1 / Lemmas 5.5–5.9 (no dead ends), and Theorem 3 / Theorem 5.12 (continuations). |
| `Papers/arxiv-2204.07383/HorizProfile.lean` | `horizProfileWord`, `evenIndexSum`, `oddIndexSum`, and `existsUnique_horizProfileWord_of_isGeodesic`. |
| `Papers/arxiv-2204.07383/YoungDiagrams.lean` | Bounding rectangle `yMin`/`yMax` for all `k, m : ℤ`, `polylineHeights`, `upperMonotoneDiagram`, `lowerMonotoneDiagram`, `ABCDYoungDecomposition`, Lemma 5.14 (`geodesic_eq_iff_youngDiagrams_eq`), and `abcd_literal_rectangle_counterexamples`. |
| `Papers/arxiv-2204.07383/BasicMoves.lean` | Definition 5.13 (`EvenCastlingStep`, `DetoweringStep`, `ClippingStep`), `LoopCycleStep`, `ExtendedBasicMoveStep`, `clippingStep_monotone_youngDiagram_card`, Lemma 5.15 (soundness/symmetry), and literal-wording counterexamples. |
| `Papers/arxiv-2204.07383/MoveCompleteness.lean` | `reflectWord`, `reflTransGen_basicMoveStep_from_rawStandardWord`, `reflTransGen_basicMoveStep_of_n_ne_zero`, and `reflTransGen_extendedBasicMoveStep` (Theorem 2 / Theorem 5.16, label `ll`). |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2204_07383'
lake exe axioms --module 'Papers.arxiv_2204_07383'
```
