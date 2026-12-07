# Coulhon–Saloff-Coste Isoperimetric Inequalities for Finitely Generated Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Coulhon Saloff-Coste isoperimetric inequalities for finitely generated
groups* by Christophe Pittet and Bogdan Stankov (`arXiv:2211.03227`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled portion of `main.tex`
(`arXiv:2211.03227`).

### Note

#### 1. Proposition 19 Part 2 (`main.tex`, lines 509–516; proof lines 535–565) and $B_S(1) = S$ (line 157)

- **Compiled statement**:
  - Line 156 defines the closed word ball $B_S(r) = \{x \in G : |x|_S \le r\}$, and line 157 adds
    "$B_S(1) = S$".
  - Lines 509–516 state that for any finite symmetric generating set $S \neq \emptyset$ and
    constants $c > 0$, $\alpha \ge 0$, $\rho \ge 0$, if
    $\mathrm{F\o l}_S(n) \ge |B_S(cn - \rho)| / (1 + \alpha)$ for all $n \in \mathbb{N}$, then for
    every finite nonempty $\Omega \subseteq G$,
    $$\frac{|\partial_S \Omega|}{|\Omega|} \ge \frac{c}{\Phi_S\!\left[|S|^{\lceil \rho + c \rceil} (1 + \alpha) |\Omega|\right]}.$$
- **Note**:
  - When $e \notin S$, the identity element satisfies $|e|_S = 0 \le 1$, so $B_S(1) = S \cup \{e\}$
    has cardinality $|S| + 1$ rather than $|S|$.
  - In Part 2 of Proposition 19, Case 2 ($cn - \rho < 1$, lines
    559–564) writes $\frac{1}{n+1} > \frac{c}{\rho + c}$ (which requires $cn < \rho$ rather than
    $cn < \rho + 1$; the implied bound is $\frac{1}{n+1} > \frac{c}{\rho + c + 1}$) and uses
    $|B_S(\rho + c)| \le |S|^{\lceil \rho + c \rceil}$. When $e \notin S$, the literal statement
    with multiplier $|S|^{\lceil \rho + c \rceil}$ fails.
- **Lean counterexample**:
  `Papers.arxiv_2211_03227.folner_implies_cs_counterexample` in
  `Papers/arxiv-2211.03227/FolnerEquivalence.lean`.
  Take $G = \mathbb{Z}/2\mathbb{Z}$ (`Multiplicative (ZMod 2)`), $S = \{1\}$ (a nonempty finite
  symmetric generating set with $e \notin S$ and $|S| = 1$), $c = 2$, $\alpha = 0$, and $\rho = 2$.
  Then $\mathrm{F\o l}_S(n) \ge |B_S(2n - 2)|$ holds for all $n \in \mathbb{N}$, while at
  $\Omega = \{e\}$ one has $|S|^{\lceil \rho + c \rceil}(1 + \alpha)|\Omega| = 1$,
  $\Phi_S[1] = 1$, and $c / \Phi_S[1] = 2 > 1 = |\partial_S \Omega| / |\Omega|$.
- **Adjusted formulation and literal recovery**:
  - Because $\Phi_S$ takes values in $\mathbb{N} \cup \{\infty\}$, the bound
    $|B_S(\lceil \rho + c \rceil)| \le |B_S(1)|^{\lceil \rho + c \rceil}(1 + \alpha)|\Omega|$
    forces $\Phi_S[\cdots] \ge \lceil \rho + c \rceil + 1 \ge \rho + c + 1 > c(n + 1)$ in Case 2.
  - Replacing $|S|$ by $|B_S(1)|$ while retaining the exact exponent $\lceil \rho + c \rceil$
    yields an unconditional theorem valid for every finite symmetric generating set $S$ (including
    $e \notin S$, $S = \emptyset$, and finite $G$), formalized in
    `Papers.arxiv_2211_03227.folner_implies_cs_repaired`.
  - When $e \in S$ (so that $B_S(1) = S$), the literal multiplier $|S|^{\lceil \rho + c \rceil}$
    holds verbatim, formalized in `Papers.arxiv_2211_03227.folner_implies_cs_of_one_mem`.
  - All subsequent results (Proposition 8, Theorem 9, Theorem 11) are unaffected and hold
    unconditionally.

#### 2. Nonempty generating set hypothesis in Lemma 13 (`lemmaballs`, `main.tex`, line 337)

- **Compiled statement**: Lemma 13 states that for $r \ge 2$, $|B_S(r)| \le |S| \cdot |B_S(r - 1)|$.
- **Note**: On the trivial group $G = \{e\}$ with $S = \emptyset$ (a valid finite symmetric generating
  set), $|B_\emptyset(r)| = 1$ for all $r \ge 0$, whereas $|S| \cdot |B_\emptyset(r - 1)| = 0 < 1$.
- **Adjusted formulation**: `Papers.arxiv_2211_03227.lemmaballs` (and the derived iterated bounds
  `card_wordBallReal_add_le_pow` and `card_wordBallReal_le_pow_mul` in `MassTransport.lean`) adds
  the hypothesis `hSne : S.Nonempty` to exclude the trivial-group empty-generator case
  $(G, S) = (\{e\}, \emptyset)$.

### Minor Typographical Notes

- **First-exit notation (`main.tex`, lines 366–367)**: The definition displays $E_g(x) = g_k$ with
  $g_k \in \partial \Omega$, whereas the proof of Lemma 15 (line 385) uses
  the translated point $x g_{k(x)} \in \partial \Omega$. The formalization uses $x g_k$
  (`firstExit` in `MassTransport.lean`).
- **Backtracking generator in Lemma 12 (`main.tex`, lines 333–334)**: Given
  $z t = p_r(x)$ with $z \in S(r - 2)$, the excluded right factor returning to $z$ is $t^{-1}$
  rather than $t$; `lemmaspheres` in `MassTransport.lean` removes $t^{-1} \in S$.

## Source & Attribution

- **Title**: *Coulhon Saloff-Coste isoperimetric inequalities for finitely generated groups*
- **Author(s)**: Christophe Pittet, Bogdan Stankov
- **Copyright**: Copyright © 2022 Christophe Pittet, Bogdan Stankov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.03227 (`arXiv:2211.03227v1`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, theorems, and corollaries in Sections 1–4 of
`main.tex` (`arXiv:2211.03227`, compiled portion up to
`\end{document}`) are formalized and proved under standard Lean axioms, without external axioms or
unproved hypotheses:

- **Section 2**: The original Coulhon–Saloff-Coste inequality is formalized and proved
  (`coulhonSaloffCoste_original`). The surrounding historical remarks on random walks (Pólya,
  Kesten, Varopoulos, Gromov) serve as narrative context in the paper.
- **Sections 3.1, 4.1, and 4.2**: Word balls, spheres, average word length, generalized growth
  inverse $\Phi_S$, inner boundary $\partial_S \Omega$, Gromov mass transportation, and all main
  isoperimetric inequalities (`thmaveragegrowth`, `thmgrowth`, `thmepsilon`, `maincor`) together
  with the tautological finite-group value $C(G, S) = \infty$ and universal lower bound
  $1 \le C(G, S)$.
- **Sections 3.2, 4.3, and 4.4**: The Følner function $\mathrm{F\o l}_S$, optimal constants
  $C(G, S)$ and $F(G, S)$, the equivalence between Coulhon–Saloff-Coste inequalities and Følner
  growth lower bounds (see `## Formalization Notes` for the $1 \notin S$ boundary case of Part 2 and its
  unconditional adjusted formulation), the equality $C(G, S) = F(G, S)$ (`equal`), the Fekete
  logarithmic growth limit and non-amenability characterization from the Remark following Theorem
  `quotient`, and the exponential-growth quotient formula (`quotient`,
  `quotient_of_hasExponentialGrowth`). The cited external example of Erschler–Zheng illustrating
  oscillations of $\ln(\mathrm{F\o l}_S(n))/n$ is background motivation for using $\liminf$ over
  $[0, \infty]$.
- **Section 3.3**: Rather than assuming Stankov's lamplighter bound externally, the upper bound
  $C((\mathbb{Z}/2\mathbb{Z}) \wr \mathbb{Z}, S_{\mathrm{sws}}) \le 2$ is proved directly from
  combinatorial word-growth and Følner-box estimates via `quotient`, establishing the universal
  constant framing $1 \le \inf_{(G, S)} C(G, S) \le 2$ (`thmc0`) across every universe.

## Module Overview

| Module | Source section(s) | Main formalised results |
|:--- |:--- |:--- |
| `Papers.arxiv_2211_03227.Defs` | §3.1, §3.2 (Definition 6) | `wordBallReal`, `wordSphereReal`, `avgWordLength`, `growthInverse`, `innerBoundary`, `folnerFn`, `cscConstSet`, `optimalCSCConst`, `folnerGrowthConstSet`, `optimalFolnerGrowthConst` |
| `Papers.arxiv_2211_03227.MassTransport` | §4.1 (Lemmas 12–18) | `lemmaspheres`, `lemmaballs`, `massTransportSet`, `firstExit`, `lemmatransport`, `rays`, `lemmatwocount`, `lemma35`, `lemmaconclude` |
| `Papers.arxiv_2211_03227.Isoperimetric` | §2, §3.1, §3.2, §4.2 (Theorem 1–Corollary 4) | `thmaveragegrowth`, `thmgrowth`, `thmepsilon`, `maincor`, `coulhonSaloffCoste_original`, `optimalCSCConst_eq_top_of_finite`, `one_le_optimalCSCConst` |
| `Papers.arxiv_2211_03227.FolnerEquivalence` | §3.2, §4.3, §4.4 (Proposition 8, Proposition 19) | `cs_implies_folner`, `folner_implies_cs_counterexample`, `folner_implies_cs_repaired`, `folner_implies_cs_of_one_mem`, `cscConstSet_eq_folnerGrowthConstSet`, `equal` |
| `Papers.arxiv_2211_03227.ExponentialGrowth` | §3.2, §4.4 (Theorem 9, Remark 10) | `subadditive_log_wordGrowth`, `tendsto_log_wordGrowth_div`, `log_growthRate_eq_sInf`, `zero_lt_log_growthRate_iff_hasExponentialGrowth`, `folnerLogDiv`, `exists_folnerFn_eq_top_iff_not_amenable`, `quotient`, `quotient_of_hasExponentialGrowth` |
| `Papers.arxiv_2211_03227.Lamplighter` | §3.3 (lamplighter witness) | `Lamplighter`, `swsGenSet`, `isSymmetricGeneratingSet_swsGenSet`, `two_pow_le_wordGrowth_swsGenSet`, `lamplighterBox`, `card_innerBoundary_lamplighterBox_le`, `folnerFn_swsGenSet_le` |
| `Papers.arxiv_2211_03227.UniversalConstant` | §3.3 (Theorem 11) | `two_le_growthRate_swsGenSet`, `liminf_folnerLogDiv_swsGenSet_le`, `optimalCSCConst_swsGenSet_le_two`, `optimalCSCConst_map_mulEquiv`, `universalCSCConst`, `thmc0` |
| `Papers.arxiv_2211_03227` | Root module | Re-exports all paper modules |
