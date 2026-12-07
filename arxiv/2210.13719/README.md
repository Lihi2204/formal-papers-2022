# Devaney Chaos on a Set-Valued Map and Its Inverse Limit

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Yingcui Zhao, Lidong Wang, and Nan Wang,
*Devaney Chaos on a Set-valued Map and Its Inverse Limit*, `arXiv:2210.13719v1`
(`bjourdoc.tex`).

## Formalization Notes

### Source Statement and Proof Notes for `arXiv:2210.13719v1`

This document records mathematical discrepancies encountered while formalizing Yingcui Zhao,
Lidong Wang, and Nan Wang, *Devaney Chaos on a Set-valued Map and Its Inverse Limit*,
`arXiv:2210.13719v1` (`bjourdoc.tex`). Throughout the paper
(Section 2, lines 155–197), $(X, d)$ denotes a compact metric space (normalized to diameter $1$
for the inverse-limit metric $\rho(x, y) = \sum_{i=0}^{\infty} d(x_i, y_i) / 2^i$), $2^X$ denotes
the hyperspace of nonempty closed subsets of $X$, and $(X, F)$ denotes an upper semicontinuous map
$F : X \to 2^X$. Every counterexample below is constructed on a concrete compact metric space of
diameter $1$ — either $X_2 = \{0, 1\} \subseteq \mathbb{R}$
(`Papers.arxiv_2210_13719.TwoPointSpace`) or $[0, 1] \subseteq \mathbb{R}$ (`Set.Icc (0 : ℝ) 1`) —
satisfying all standing and local assumptions of the paper.

---

### 1. Lemma 3.2 (`bjourdoc.tex`, lines 210–212, `arXiv:2210.13719v1`)

- **Source statement**:
  $$P(\sigma|_{\varprojlim F}) = \varprojlim F|_{P(F)},$$
  where $F|_{P(F)}(x) = F(x) \cap P(F)$ for $x \in P(F)$.
- **Note**:
  The forward inclusion $P(\sigma|_{\varprojlim F}) \subseteq \varprojlim F|_{P(F)}$ holds for
  every set-valued map, because any $m$-periodic point $x \in \varprojlim F$ of $\sigma$ yields an
  $m$-periodic forward orbit of $F$ through each coordinate $x_i$ by reversing indices modulo $m$.
  However, the reverse inclusion fails when fibers are multi-valued: a backward thread in
  $\varprojlim F|_{P(F)}$ can transition between distinct periodic points without repeating
  periodically under $\sigma$. On $X_2 = \{0, 1\} \subseteq \mathbb{R}$, the constant map
  $F(x) = \{0, 1\}$ is both upper and lower semicontinuous with $F(X_2) = X_2$ and
  $P(F) = \{0, 1\}$, so $(1, 0, 0, 0, \dots) \in \varprojlim F|_{P(F)}$, yet
  $\sigma^m(1, 0, 0, \dots) = (0, 0, 0, \dots) \neq (1, 0, 0, \dots)$ for every $m \ge 1$.
- **Lean declarations** (`Papers/arxiv_2210_13719/PeriodicAndTransitivity.lean`):
  - Counterexample: `Papers.arxiv_2210_13719.lem1_counterexample_reverse_inclusion`.
  - Sharp forward inclusion: `Papers.arxiv_2210_13719.lem1_periodicPts_shift_subset`.
  - Single-valued equality repair:
    `Papers.arxiv_2210_13719.lem1_periodicPts_shift_eq_of_subsingleton`.

---

### 2. Theorem 3.3(1) (`bjourdoc.tex`, lines 215–225, `arXiv:2210.13719v1`)

- **Source statement**:
  $\overline{P(F)} = X$ implies $\overline{P(\sigma|_{\varprojlim F})} = \varprojlim F$.
- **Note**:
  The proof on lines 224–225 intersects an arbitrary basic open set in $\varprojlim F$ coordinatewise
  with $P(F)$ without enforcing coherence $x_i \in F(x_{i+1})$, and then invokes equality in
  Lemma 3.2. Even when $F$ is continuous (both upper and lower semicontinuous) and
  surjective on $X_2 = \{0, 1\} \subseteq \mathbb{R}$, the map $G(0) = \{0, 1\}$, $G(1) = \{1\}$
  satisfies $P(G) = X_2$ ($0 \in G(0)$ and $1 \in G(1)$), yet the nonempty open cylinder
  $\mathcal{U} = \{y \in \varprojlim G \mid y_0 = 1 \text{ and } y_1 = 0\}$ (inhabited by
  $(1, 0, 0, \dots)$) forces $y_k = 0$ for all $k \ge 1$ (since $0 \notin G(1)$), so
  $\mathcal{U} \cap P(\sigma|_{\varprojlim G}) = \emptyset$ and
  $\overline{P(\sigma|_{\varprojlim G})} \neq \varprojlim G$. Part (2) of Theorem 3.3 holds as
  stated, and Part (1) holds for single-valued continuous maps (Block's theorem).
- **Lean declarations** (`Papers/arxiv_2210_13719/PeriodicAndTransitivity.lean`):
  - Counterexample to Part (1): `Papers.arxiv_2210_13719.thmpero_part1_counterexample`.
  - Single-valued repair (Block's theorem): `Papers.arxiv_2210_13719.thmpero_part1_of_singleton`.
  - Unconditional Part (2): `Papers.arxiv_2210_13719.thmpero_part2`.

---

### 3. Example in Section 3 (lines 254–256) and Final Example in Section 5 (lines 434–440, `arXiv:2210.13719v1`)

- **Source statement**:
  For $F : \{0, 1\} \to 2^{\{0, 1\}}$ defined by $F(0) = \{0, 1\}$ and $F(1) = \{0\}$, the Section 3
  Example sets $\mathcal{U} = \{0\} \times \{1\} \times \{0\} \times \{1\} \times \cdots$
  and $\mathcal{V} = \{0\} \times \{0\} \times \{0\} \times \cdots$, claims that both $\mathcal{U}$
  and $\mathcal{V}$ are nonempty open subsets of $\varprojlim F$, and concludes that
  $\varprojlim F$ is not transitive via $\sigma$. The final Example of Section 5 (lines 434–440)
  reuses the same map to claim that $F$ is Devaney chaotic (citing Theorem 5.4 in item (1)) while
  $\varprojlim F$ is not Devaney chaotic via $\sigma$ (citing the Section 3 Example in item (2)).
- **Note**:
  1. In the Tychonoff product / discounted-metric topology on $\varprojlim F \subseteq X_2^{\mathbb{N}}$,
     open sets constrain only finitely many coordinates; the infinite cylinder $\mathcal{U} = \{u\}$
     around $u = (0, 1, 0, 1, \dots)$ is a non-isolated singleton (approximated by
     $(0, 1, \dots, 0, 1, 0, 0, \dots) \in \varprojlim F$) and is therefore not open.
  2. In fact, $\varprojlim F = \{x \in \{0, 1\}^{\mathbb{N}} \mid \forall i,\, x_{i+1} = 1 \implies
     x_i = 0\}$ is the golden-mean subshift, on which any two finite admissible prefixes can be
     concatenated across a single $0$ symbol; hence $\sigma : \varprojlim F \to \varprojlim F$
     **is** positively topologically transitive and Devaney chaotic. (Item (1) of the Section 5
     example — that $F$ itself is Devaney chaotic on $\{0, 1\}$ — is nevertheless true, even though
     Theorem 5.4 requires an infinite base space.)
  3. The mathematical point intended by both examples — that transitivity and Devaney chaos of a
     continuous surjective set-valued dynamical system $F$ do **not** imply transitivity or Devaney
     chaos of $\varprojlim F$ via $\sigma$ — is genuine and holds on $X = [0, 1]$ for the
     continuous surjective two-valued map $F(x) = \{f(x), g(x)\}$ (`SetValuedMap.sawtoothPairIcc`),
     where $f$ is the three-branch sawtooth map ($3x$ on $[0, 1/3]$, $2 - 3x$ on $[1/3, 2/3]$,
     $3x - 2$ on $[2/3, 1]$) and $g$ equals $1/2$ on $[0, 1/20]$, interpolates linearly to $3/10$
     on $[1/20, 1/10]$, and equals $f$ on $[1/10, 1]$.
- **Lean declarations**:
  - Analysis of the paper's two-point map: `Papers.arxiv_2210_13719.exatran_paperMap_analysis`
    (`PeriodicAndTransitivity.lean`) and `Papers.arxiv_2210_13719.isDevaneyChaotic_exatranMap`
    (`SensitivityAndDevaney.lean`).
  - Repaired `[0, 1]` counterexamples: `Papers.arxiv_2210_13719.exatran_repaired_counterexample`
    (`PeriodicAndTransitivity.lean`) and `Papers.arxiv_2210_13719.sec5_final_example_repaired`
    (`SensitivityAndDevaney.lean`).

---

### 4. Proof Step in Section 4, Example 2(3) (`bjourdoc.tex`, line 331, `arXiv:2210.13719v1`)

- **Source argument**:
  For $F : [0, 1] \to 2^{[0, 1]}$ given by $F(x) = \{T(x), 0\}$ (where $T$ is the tent map), item
  (3) argues that for $x^{(0)} = (0, 0, \dots) \in \varprojlim F^{-1}$ and $\varepsilon = 1/3$,
  $\rho(x^{(0)}, y) < \varepsilon$ implies $y_0 = 0$ and hence $y_1 = y_2 = \cdots = 0$, concluding
  that $\varprojlim F^{-1}$ is not sensitive via $\sigma$.
- **Note**:
  Because $[0, 1]$ is connected rather than discrete, $\rho(x^{(0)}, y) < 1/3$ only implies
  $y_0 < 1/3$, not $y_0 = 0$. Moreover, for every $k \ge 1$, the sequence
  $y^{(k)} = (2^{-k}, 2^{1-k}, \dots, 1/2, 1, 0, 0, \dots)$ belongs to $\varprojlim F^{-1}$,
  satisfies $\rho(x^{(0)}, y^{(k)}) = (k + 1)/2^k \to 0$, and separates from $x^{(0)}$ to distance
  $\ge 1$ under $\sigma^k$. Thus sensitivity does **not** fail at $(0, 0, \dots)$.
  The conclusion of Section 4, Example 2(3) — that $\varprojlim F^{-1}$ is not sensitive via
  $\sigma$ — is nonetheless true, and is established by centering the ball at
  $x^* = (1/2, 0, 0, \dots) \in \varprojlim F^{-1}$ with radius $\varepsilon = 1/10$: any
  $y \in \varprojlim F^{-1}$ with $\rho(x^*, y) < 1/10$ has $|y_0 - 1/2| < 1/10$ (forcing
  $T(y_0) > 4/5$) and $y_1 < 1/5$, which forces $y_1 = 0$ from $y_1 \in \{T(y_0), 0\}$ and then
  $y_k = 0$ inductively for all $k \ge 1$, so $\sigma^n(y) = (0, 0, \dots) = \sigma^n(x^*)$ for
  all $n \ge 1$.
- **Lean declarations** (`Papers/arxiv_2210_13719/StrongSensitivity.lean`):
  - Non-isolation of $(0, 0, \dots)$: `Papers.arxiv_2210_13719.exa3_part3_zero_thread_not_isolated`.
  - Repaired proof of the conclusion:
    `Papers.arxiv_2210_13719.exa3_part3_not_isSensitive_shift_inv`.

---

### 5. First Example in Section 5 (`bjourdoc.tex`, lines 366–372, `arXiv:2210.13719v1`)

- **Source statement**:
  Defines $F(x) = \{2x, 3x\}$ for $x \in [0, +\infty]$ to illustrate a set-valued map that is
  sensitive while $\varprojlim F$ is not sensitive via $\sigma$, writing $|y_l - x_l| >
  \varepsilon 2^l$ on $[0, +\infty]$ in (1) and claiming $\rho((0, 0, \dots), y) < 1/3 \implies
  y_0 = 0$ in (2).
- **Note**:
  1. On the compactified interval $[0, +\infty]$ (homeomorphic to $[0, 1]$ via
     $x \mapsto x / (1 + x)$, under which $F$ becomes $F_{\mathrm{comp}}(u) =
     \{2u/(1+u), 3u/(1+2u)\}$ with $+\infty \leftrightarrow 1$), Euclidean subtraction
     $|y_l - x_l|$ is undefined at $+\infty$, and $F_{\mathrm{comp}}(1) = \{1\}$ is an attracting
     fixed point ($u \le z$ for all $z \in F_{\mathrm{comp}}(u)$), so $F_{\mathrm{comp}}$ fails
     sensitivity at $1$.
  2. On the non-compact Euclidean half-line $[0, +\infty)$, $F(x) = \{2x, 3x\}$ is indeed sensitive
     and the discounted distance $\rho$ on $\varprojlim F$ converges for every thread ($y_i \le
     y_0 / 2^i$) and fails sensitivity at $(0, 0, \dots)$ because $\rho(\sigma^n(0), \sigma^n(y))
     \le \frac{4}{3 \cdot 2^n} y_0 \le \frac{2}{3}\rho(0, y)$, although $[0, +\infty)$ is not
     compact and $\rho(0, y) < 1/3$ does not force $y_0 = 0$ (witnessed by $y_i = 1/(5 \cdot 2^i)$).
  3. On the compact unit interval $[0, 1]$ satisfying all standing assumptions, the map
     $G = F_{\mathrm{exa3}}^{-1}$ ($G(0) = [0, 1]$ and $G(x) = \{x/2, 1 - x/2\}$ for $0 < x \le 1$)
     cleanly realizes both properties: $G$ is sensitive on $[0, 1]$ (with constant $\delta = 1/8$)
     while $\varprojlim G$ is not sensitive via $\sigma$.
- **Lean declarations** (`Papers/arxiv_2210_13719/SensitivityAndDevaney.lean`):
  - Compactified $[0, +\infty] \cong [0, 1]$ non-sensitivity at $+\infty$:
    `Papers.arxiv_2210_13719.sec5_example1_compactified_not_sensitive_at_top`.
  - Non-compact $[0, +\infty)$ analysis: `Papers.arxiv_2210_13719.sec5_example1_noncompact_Ici`.
  - Compact $[0, 1]$ repair: `Papers.arxiv_2210_13719.sec5_example1_compact_Icc_repair`.

---

### 6. Theorem 5.4 and Remark 5.5 (`bjourdoc.tex`, lines 408–424, `arXiv:2210.13719v1`)

- **Source statement**:
  Theorem 5.4 states: *"Let $(X, F)$ be a set-valued dynamical system. If $F$ is transitive and
  $\overline{P(F)} = X$, then $F$ is sensitive."* Immediately after the proof (which applies
  Proposition 2.2 on line 418 to conclude that $\bigcap_{i=0}^{n} F^{-i}(B(q_i, \delta))$ is open),
  Remark 5.5 (lines 422–424) adds: *"For Theorem 5.4, we need $F$ is lower semi-continuous but not
  upper semi-continuous."*
- **Note**:
  1. As noted in the authors' own Remark 5.5, the proof of Theorem 5.4 requires lower semicontinuity of
     $F$ (via Proposition 2.2) rather than upper semicontinuity.
  2. Both Theorem 5.4 and Remark 5.5 omit the hypothesis that $X$ is infinite (just as in the
     classical single-valued Banks–Brooks–Cairns–Davis–Stacey theorem): on the two-point compact
     metric space $X_2 = \{0, 1\} \subseteq \mathbb{R}$ of diameter $1$, the swap map
     $F(0) = \{1\}$, $F(1) = \{0\}$ is both upper and lower semicontinuous, satisfies $F(X_2) = X_2$,
     is transitive, and has $P(F) = X_2$, yet is not sensitive (at radius $\varepsilon = 1/2$,
     $B(x, \varepsilon) = \{x\}$ and every point has a unique forward orbit).
  3. In addition, line 412 of the proof assumes the existence of two periodic orbits with positive
     minimum separation; when two periodic orbits share a point, a set-valued map on an infinite
     space can still have $\overline{P(F)} = X$ by branching along a single periodic cycle. Covering
     both disjoint periodic orbits and branching periodic cycles yields the complete set-valued
     Banks theorem on any infinite metric space under lower semicontinuity. (Note: Theorem 5.6
     (lines 426–431) does **not** require lower semicontinuity or `[Infinite X]`
     and is proved unconditionally in `Papers.arxiv_2210_13719.devaney` directly from Devaney
     chaos of $\sigma$ on $\varprojlim F$.)
- **Lean declarations** (`Papers/arxiv_2210_13719/SensitivityAndDevaney.lean`):
  - Finite-space counterexample (satisfying both USC and LSC):
    `Papers.arxiv_2210_13719.thm123_counterexample_finite_even_with_lsc`.
  - Sharp amended theorem under lower semicontinuity and `[Infinite X]`:
    `Papers.arxiv_2210_13719.thm123_repaired` and
    `Papers.arxiv_2210_13719.thm123_repaired_of_dynamicalSystem`.
  - Note on Theorem 5.2 (lines 390–395): the implication holds as stated
    (`Papers.arxiv_2210_13719.sec5_all_periodic_sensitivity_implication`); by the Baire category
    theorem on compact Hausdorff $\varprojlim F$, its hypotheses are vacuously incompatible on
    nonempty compact metric spaces
    (`Papers.arxiv_2210_13719.sec5_all_periodic_hypothesis_vacuous`).

## Source & Attribution

- **Title**: *Devaney Chaos on a Set-valued Map and Its Inverse Limit*
- **Author(s)**: Yingcui Zhao, Lidong Wang, Nan Wang
- **Copyright**: Copyright © 2022 Yingcui Zhao, Lidong Wang, Nan Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.13719 (`arXiv:2210.13719v1`); DOI: https://doi.org/10.1016/j.chaos.2023.113454
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes every definition, proposition, lemma, theorem, remark, and example in
  Sections 2–5 of `arXiv:2210.13719v1` on compact metric spaces, Hausdorff-metric hyperspaces
  (`TopologicalSpace.NonemptyCompacts`), and Mahavier generalized inverse limits
  (`SetValuedMap.InverseLimit`). Statements in the compiled source that require sharper
  hypotheses or corrected finite/interval examples are accompanied by compiling counterexamples on
  genuine compact metric spaces (`({0, 1} : Set ℝ)` and `Set.Icc (0 : ℝ) 1`) and sharp repaired
  theorems in `## Formalization Notes`.

## Module Structure

| Module | Source Section | Main Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2210_13719`](Papers/arxiv_2210_13719/) | Umbrella | Re-exports all paper modules and declarations |
| [`Preliminaries`](Papers/arxiv_2210_13719/Preliminaries.lean) | Section 2 (lines 154–203) | Single-valued transitivity, exactness, and Banks equivalence; `IsSetValuedDynamicalSystem`, hyperspace `2^X`, `F⁻¹` (Definition 2.1), open-preimage characterization of LSC (Proposition 2.2), discounted inverse-limit metric `ρ`, and orbits (Definition 2.3) |
| [`PeriodicAndTransitivity`](Papers/arxiv_2210_13719/PeriodicAndTransitivity.lean) | Section 3 (lines 204–256) | Fixed points and returning non-periodic orbits (Definition 3.1); periodic points in inverse limits (Lemma 3.2, Theorem 3.3(1)–(2)) with two-point counterexamples and Block's theorem; `P(F)` vs. `P(F⁻¹)` (Theorem 3.4); surjective transitivity descent (Theorem 3.6); analysis of the two-point map and repaired `[0, 1]` sawtooth separation (Section 3 Example) |
| [`StrongSensitivity`](Papers/arxiv_2210_13719/StrongSensitivity.lean) | Section 4 (lines 257–356) | `IsStronglySensitive` (Definition 4.1) and `IsStronglyDevaneyChaotic` (Definition 4.2); full-fiber obstruction (Proposition 4.3); two-point inverse-limit separation (Section 4, Example 1 & Remark 4.4); tent-zero map $F(x) = \{T(x), 0\}$ and its inverse on `[0, 1]` (Section 4, Example 2(1)–(4)); transitivity + dense periodic points without strong sensitivity (Section 4, Examples 3 & 4) |
| [`SensitivityAndDevaney`](Papers/arxiv_2210_13719/SensitivityAndDevaney.lean) | Section 5 (lines 358–440) | `IsSensitive` (Definition 5.1) and `strongSensitivity_implies_sensitivity`; Section 5, Examples 1 & 2 on `[0, +∞]`, `[0, +∞)`, and `[0, 1]`; Theorem 5.2 and Baire vacuity; repaired set-valued Banks theorem under LSC + `[Infinite X]` and two-point counterexample (Theorem 5.4 & Remark 5.5); unconditional Devaney chaos descent (Theorem 5.6); Section 5, Example 3 and `[0, 1]` sawtooth repair |
| [Formalization Notes](#formalization-notes) | Compiled TeX notes | Statement/example discrepancies, counterexamples, and amended theorems |

## Building and Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2210_13719
```
