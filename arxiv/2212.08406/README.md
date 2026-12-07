# Antichain Codes (`arXiv:2212.08406`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Antichain Codes* by Benjamin Gunby, Xiaoyu He, Bhargav Narayanan, and Sam Spiro.

## Formalization Notes

This document records statement and proof-step discrepancies observed when formalizing Benjamin Gunby, Xiaoyu He, Bhargav Narayanan, and Sam Spiro, *Antichain Codes* (`arXiv:2212.08406`, `2022-12-16`; compiled source `Temp_Antichains.tex`, lines 1–283).

Neither main theorem (`Theorem 1.1` and `Theorem 1.2`) nor the Sárközy–Szemerédi deduction is affected in truth value; all hold unconditionally as formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Source & Attribution

- **Title**: *Antichain Codes*
- **Authors**: Benjamin Gunby, Xiaoyu He, Bhargav Narayanan, and Sam Spiro
- **Source**: [`arXiv:2212.08406v1`](https://arxiv.org/abs/2212.08406v1) (`2022-12-16`; `arXiv math.CO (2022)`; compiled source `Temp_Antichains.tex`, lines 1–283 ending at `\end{document}`; `SOURCE_LICENSE.txt` records `arXiv ID: 2212.08406` and publication date `2022-12-16` without a separate `vN` version suffix)
- **Copyright**: Copyright © 2022 Benjamin Gunby, Xiaoyu He, Bhargav Narayanan, and Sam Spiro (retained under the license; no explicit `\copyright` line appears in the compiled LaTeX source)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications and adaptation notice**: All Lean 4 modules in `Papers/arxiv-2212.08406/` and `Papers/arxiv-2212.08406.lean`, together with `Papers/arxiv-2212.08406/README.md`, are an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-endorsement notice**: This adaptation and formalization are not endorsed by the original authors.

## Scope

Formalizes every mathematical definition, lemma, claim, equation, theorem, and optimality construction in the compiled source `Temp_Antichains.tex` (lines 1–283, ending at `\end{document}`; trailing uncompiled text after `\end{document}` and `%`-commented draft notes are excluded). All declarations live strictly inside `namespace Papers.arxiv_2212_08406`:

- **Main antichain-code upper bound (`Theorem 1.1`)**: $|A| = O_r(2^n n^{-r-1/2})$ for every family $A \subset 2^{[n]}$ that is simultaneously an antichain and a distance-$(2r+1)$ code (`Papers.arxiv_2212_08406.antichain_isDistCode_card_bound`, `Papers.arxiv_2212_08406.antichain_isDistCode_card_bound_of_fintype`, `Papers.arxiv_2212_08406.maxAntichainCodeCard_le_const_mul`, `Papers.arxiv_2212_08406.maxAntichainCodeCard_isBigO`).
- **Matching optimality lower bound (`Section 1, line 117`)**: explicit binary narrow-sense BCH codes of distance $2r+1$ (`Papers.arxiv_2212_08406.exists_bch_distCode_finset`) averaged by symmetric-difference shifts into the middle layer (`Papers.arxiv_2212_08406.exists_antichain_isDistCode_card_ge`, `Papers.arxiv_2212_08406.antichain_isDistCode_lower_bound`, `Papers.arxiv_2212_08406.maxAntichainCodeCard_lower_bound`, `Papers.arxiv_2212_08406.maxAntichainCodeCard_isTheta`).
- **Halász's theorem (`Theorem 1.2`) and Sárközy–Szemerédi (`r = 1`)**: proved via `Theorem 1.1` on the canonical fair Bernoulli product measure `Papers.arxiv_2212_08406.bernoulliCubeMeasure` and transferred to arbitrary mutually independent families of fair `{0, 1}`-valued Bernoulli random variables on any measurable space (`Papers.arxiv_2212_08406.halasz_theorem`, `Papers.arxiv_2212_08406.halasz_theorem_of_one_le`, `Papers.arxiv_2212_08406.halasz_theorem_iIndepFun`, `Papers.arxiv_2212_08406.halasz_theorem_isBigO`, `Papers.arxiv_2212_08406.sarkozy_szemeredi_theorem`, `Papers.arxiv_2212_08406.sarkozy_szemeredi_theorem_iIndepFun`).
- **Shadow Expansion Lemma (`Lemma 2.1`) and claims**: triple binomial bound `(1)`, concentration bounds `Claim 2.2` and `Claim 2.3`, distance-$2r$ edge-expansion `Claim 2.4`, `Papers.arxiv_2212_08406.shadow_expansion_lemma`, one-step falling bound `Papers.arxiv_2212_08406.falling_step_le`, and inductive falling bound `(2)` (`Papers.arxiv_2212_08406.inductive_falling_bound`).
- **Formalization notes and proof repairs (`## Formalization Notes`)**: Both main theorems and the Sárközy–Szemerédi bound hold unconditionally as formalized. Two statement/proof-step discrepancies are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`:
  1. In Section 2 (`lines 271–272`), the unsplit lower-layer reduction omits layer $k - r$ when $k \ge n/2 + r$; `Papers.arxiv_2212_08406.lines_271_272_counterexample` refutes the unsplit inequality for arbitrarily large $n$ via Graham–Sloane fibers (with concrete $n = 240$ witness `Papers.arxiv_2212_08406.lines_271_272_counterexample_240`), and `Papers.arxiv_2212_08406.repaired_inductive_and_bottom_layer_bound` restores Theorem 1.1 by splitting at $\lceil n/2 \rceil = (n + 1)/2$ and bounding layer $k - r$ directly.
  2. In Section 1 (`line 137`), the remark equating the $r = 1$ Halász condition with distinct entries $a_i \ne a_j$ omits positivity; `Papers.arxiv_2212_08406.not_halasz_condition_one_pair` refutes the unrestricted equivalence on $(1, -1)$, `Papers.arxiv_2212_08406.halasz_condition_one_iff_injective_of_pos` proves it under $a_i > 0$, and `Papers.arxiv_2212_08406.sarkozy_szemeredi_theorem` establishes the Sárközy–Szemerédi bound unconditionally for all injective real vectors.

## Source-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_2212_08406`.

| Source section / label (lines) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (`lines 107, 117`): BCH codes of distance $2r+1$ | [BCH.lean](Papers/arxiv_2212_08406/BCH.lean) | `bchSyndromeMap`, `bchCode`, `bchCode_hammingNorm_ge`, `two_pow_le_card_bchCode_mul`, `exists_bch_distCode_finset` |
| Section 1–2 (`lines 102–115, 158–164, 176–190, 271`): codes, shadows, local-LYM, binomial bounds | [Defs.lean](Papers/arxiv_2212_08406/Defs.lean) | `IsDistCode`, `maxAntichainCodeCard`, `card_le_card_shadow_iterate_of_half_le`, `card_shadow_iterate_of_isDistCode`, `card_upShadow_iterate_of_isDistCode`, `pow_div_le_choose`, `sum_choose_tail_le_one_point_nine` |
| Section 1 (`line 117`): optimality via BCH shifts | [Optimality.lean](Papers/arxiv_2212_08406/Optimality.lean) | `exists_image_symmDiff_inter_powersetCard_ge`, `exists_antichain_isDistCode_card_ge`, `antichain_isDistCode_lower_bound`, `maxAntichainCodeCard_lower_bound`, `two_pow_mul_rpow_isBigO_maxAntichainCodeCard`, `fanoFinSeven` |
| Section 2 (`Lemma 2.1`, `lines 168–258`): claims and shadow expansion | [ShadowLemma.lean](Papers/arxiv_2212_08406/ShadowLemma.lean) | `quadSampleSpace`, `binomial_triple_lower_bound`, `shadow_claim_down`, `shadow_claim_up_down_down`, `shadow_claim_edge_expansion`, `shadow_expansion_lemma` |
| Section 1–2 (`Theorem 1.1`, `lines 112–115, 260–274`): main theorem, repair, counterexamples | [MainTheorem.lean](Papers/arxiv_2212_08406/MainTheorem.lean) | `inductiveLayers`, `falling_step_le`, `inductive_falling_bound`, `repaired_inductive_and_bottom_layer_bound`, `antichain_isDistCode_card_bound`, `maxAntichainCodeCard_isTheta`, `grahamSloaneFiber`, `lines_271_272_counterexample`, `lines_271_272_counterexample_240` |
| Section 1 (`Theorem 1.2`, `lines 124–147`): Halász and Sárközy–Szemerédi | [Halasz.lean](Papers/arxiv_2212_08406/Halasz.lean) | `bernoulliCubeMeasure`, `littlewoodOffordConcentration`, `iSup_iIndepFun_bernoulli_eq`, `halasz_theorem`, `halasz_theorem_of_one_le`, `halasz_theorem_iIndepFun`, `halasz_theorem_isBigO`, `halasz_condition_one_iff_injective_of_pos`, `sarkozy_szemeredi_theorem`, `not_halasz_condition_one_pair`, `halasz_iIndepFun_witness` |
| Umbrella re-export | [`Papers/arxiv-2212.08406.lean`](Papers/arxiv_2212_08406/) | Public re-export of all six modules |
| Statement and proof discrepancy notes | `## Formalization Notes` | Analysis of Section 2 (`lines 271–272`), Section 1 (`line 137`), and minor Section 2 typos |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2212_08406'
```

## 1. Bottom-Layer Coverage in the Inductive Reduction (`Temp_Antichains.tex`, lines 271–272)

- **Source location**: `Temp_Antichains.tex`, Section 2, *Proof of Theorem 1.1*, lines 271–272 (`arXiv:2212.08406`, `2022-12-16`).
- **Source claim**: After assuming $A_\ell = \emptyset$ for $\ell < n/2$ and $A_\ell = \emptyset$ for $\ell \not\equiv i \pmod{3r}$, and setting $k \ge n/2$ minimal with $k \equiv i - 2r \pmod{3r}$, the proof invokes Eq. `(2)` (`lines 268–269`) to claim that for $n$ sufficiently large,
  $$\frac{n^r}{4(2r)^{3r}}\bigl(|A| - 1.9^n\bigr) \le |S_k|.$$
- **Note**: Eq. `(2)` sums $|A_\ell|$ only over $\ell \in L_k$, which requires $\ell \ge k$ and $\ell \equiv k + 2r \pmod{3r}$. When $k \ge n/2 + r$ (which occurs whenever $k \in [n/2 + r, n/2 + 3r)$), the single residue layer $\ell = k - r$ satisfies $\ell \ge n/2$, $\ell \equiv i \pmod{3r}$, and $\ell < k$, so $A_{k - r}$ is omitted from $L_k$. In particular, if $A$ is supported on layer $k - r$, then every set in $A$ has cardinality strictly smaller than $k$, making $S_k = \emptyset$ and $|S_k| = 0$ even when $|A| > 1.9^n$ for arbitrarily large $n$.
  - *Floor/ceiling precision*: The paper omits floors and ceilings throughout (`line 158`); in formalization, splitting $A$ at $\lceil n/2 \rceil = (n + 1)/2$ rather than $\lfloor n/2 \rfloor$ ensures that sets in the upper half satisfy $|x| \ge n/2$ in $\mathbb{R}$ when $n$ is odd.
- **Compiling Lean counterexamples**:
  - *Asymptotic refutation (`Papers.arxiv_2212_08406.lines_271_272_counterexample`)* in `Papers/arxiv-2212.08406/MainTheorem.lean`: Given any threshold $N_0 \in \mathbb{N}$, take $r = 1$, $n = 6m \ge \max(N_0, 12)$ sufficiently large, $i = 3m + 1$, $k = 3m + 2$, and $A = \mathrm{grahamSloaneFiber}\; n\; (3m + 1)\; c$ for a residue $c \in \mathbb{Z}/n\mathbb{Z}$ maximizing the fiber size. Then $A$ is an antichain and distance-$3$ code (`Papers.arxiv_2212_08406.grahamSloaneFiber_isAntichain`, `Papers.arxiv_2212_08406.grahamSloaneFiber_isDistCode`) satisfying $8r \le n$, the upper-tail bound $\sum_{\ell \ge 3n/4 - 3r} \binom{n}{\ell} \le 1.9^n$, $|x| \ge n/2$ and $|x| \equiv i \pmod{3}$ for all $x \in A$, and minimal $k \ge n/2$ with $k + 2 \equiv i \pmod{3}$. Yet every set in $A$ has size $3m + 1 < k$, giving $\mathrm{falling}\; k\; A = S_k = \emptyset$ while $|A| \ge \binom{6m}{3m+1}/(6m) > 1.9^n$, refuting the unsplit inequality even for arbitrarily large $n$.
  - *Concrete instance at $n = 240$ (`Papers.arxiv_2212_08406.lines_271_272_counterexample_240`)*: Explicitly verifies the construction at $n = 240, r = 1, i = 121, k = 122$, where $|S_{122}| = 0 < \frac{240}{4 \cdot 2^3}(|A| - 1.9^{240})$.
- **Formalized statement**: `Papers.arxiv_2212_08406.repaired_inductive_and_bottom_layer_bound` in `Papers/arxiv-2212.08406/MainTheorem.lean` splits $A$ at $\lceil n/2 \rceil = (n + 1)/2$ and bounds the single bottom residue layer $k - r$ directly via the distance-$(2r + 1)$ shadow bound `Papers.arxiv_2212_08406.card_mul_choose_le_of_isDistCode`, giving
  $$|B| \le \bigl((2r)^r + 4(2r)^{3r}\bigr)\, n^{-r} \binom{n}{\lfloor n/2 \rfloor}$$
  for any antichain distance-$(2r + 1)$ code $B$ supported on $\ell \in [(n + 1)/2,\, 3n/4 - 3r)$ in a single residue class modulo $3r$. This restores the proof of Theorem 1.1 (`Papers.arxiv_2212_08406.antichain_isDistCode_card_bound`).

---

## 2. Mixed Signs in the $r = 1$ Equivalence Remark (`Temp_Antichains.tex`, line 137)

- **Source location**: `Temp_Antichains.tex`, Section 1, line 137 (`arXiv:2212.08406`, `2022-12-16`).
- **Source claim**: Immediately after Theorem 1.2 (`lines 131–136`), the paper notes: *"Note in particular that the $r=1$ case is equivalent to saying $a_i\ne a_j$ for any $i\ne j$, so the result in this case reduces to the Sárközy--Szemerédi theorem on the Erdős--Moser problem."*
- **Note**: For a general real vector $\mathbf{a} = (a_1, \dots, a_n) \in \mathbb{R}^n$ (even under the standing nonvanishing condition $a_i \ne 0$ from `line 124`), the $r = 1$ disjoint-subset sum hypothesis ($\sum_{i \in x} a_i \ne \sum_{j \in y} a_j$ for distinct disjoint $x, y \subset [n]$ with $|x| + |y| \le 2$) forbids $a_i + a_j = 0$ (taking $x = \{i, j\}, y = \emptyset$) and $a_i = 0$ (taking $x = \{i\}, y = \emptyset$) in addition to $a_i = a_j$ (taking $x = \{i\}, y = \{j\}$). Thus distinctness of entries ($a_i \ne a_j$ for $i \ne j$) is strictly weaker than the $r = 1$ Halász condition when entries have mixed signs.
- **Compiling Lean counterexample**: `Papers.arxiv_2212_08406.not_halasz_condition_one_pair` in `Papers/arxiv-2212.08406/Halasz.lean` verifies that $\mathbf{a} = (1, -1) \in \mathbb{R}^2$ has nonzero entries ($\forall i,\, a_i \ne 0$) and distinct coordinates (`Function.Injective a`), yet violates the $r = 1$ Halász condition at $x = \{0, 1\}, y = \emptyset$ since $1 + (-1) = 0$.
- **Amended statements**:
  - `Papers.arxiv_2212_08406.halasz_condition_one_iff_injective_of_pos` in `Papers/arxiv-2212.08406/Halasz.lean` establishes the equivalence under the positivity condition $\forall i,\, 0 < a_i$ (the sign-normalized regime used inside the proof at `line 141`).
  - `Papers.arxiv_2212_08406.sarkozy_szemeredi_theorem` (and `Papers.arxiv_2212_08406.sarkozy_szemeredi_theorem_iIndepFun`) establishes the Sárközy–Szemerédi bound $\rho(\mathbf{a}) \le C n^{-3/2}$ unconditionally for every injective $\mathbf{a} : \mathrm{Fin}\; n \to \mathbb{R}$ (allowing mixed signs and up to one zero coordinate) by restricting to the larger of $\{i : a_i > 0\}$ and $\{i : a_i < 0\}$.

---

## 3. Minor Proof Typos Handled Quietly in the Formalization

The following minor typographical slips in the Section 2 proofs (`Temp_Antichains.tex`) do not affect any lemma or theorem statement and are resolved quietly in the Lean proofs:

- `line 188`: prints "distance-$(2r+2)$ code" where the hypothesis "distance-$(2r+1)$ code" (`line 170`) suffices (`ShadowLemma.lean`).
- `line 236`: prints $\binom{k-r}{d}$ and $\binom{n-k-r}{r}$ in place of $\binom{k-r}{r}$ and $\binom{n-k+r}{r}$ (`ShadowLemma.lean`).
- `line 253`: writes strict inequality $<$ between $\binom{n/2}{r}(|\partial^{3r}S| - |\partial^{2r}S|)$ and the preceding bound; equality holds when $S = \emptyset$, and $\le$ suffices because the final comparison at `line 256` is strict (`ShadowLemma.lean`).
- `line 265`: prints $S_k \subset \partial^{3r} S_{k+3r} \cup \partial^{2r} A_{k+2r}$ in place of $S_k \supset \partial^{3r} S_{k+3r} \cup \partial^{2r} A_{k+2r}$ (`Papers.arxiv_2212_08406.falling_step_le` in `MainTheorem.lean`).
- `line 271`: prints $k < n/2$ in place of $\ell < n/2$ (`MainTheorem.lean`).
