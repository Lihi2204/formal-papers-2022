# Formalization of *Repeated averages on graphs* (`arXiv:2205.04535v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Source**: Ramis Movassagh, Mario Szegedy, Guanyang Wang, *Repeated averages on graphs*
(`arXiv:2205.04535v1`, 2022 preprint, submitted 2022-05-09; later published in *The Annals of
Applied Probability*, 2024, DOI `10.1214/24-aap2050`; compiled source `arxiv_MSW.tex`).

All counterexamples below are proved on canonical connected graphs in
`Papers/arxiv_2205_04535/Errata.lean` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Integer ceiling on continuous mixing-time upper bounds

- **Compiled locations**: Corollary 1 (Eq. (4), `arxiv_MSW.tex:563–566`), Theorem 4 (Eq. (5),
  `arxiv_MSW.tex:599–605`), Corollary 6 (Eqs. (17)–(18), `arxiv_MSW.tex:1493–1503`), Theorem 8
  (Eqs. (20)–(21), `arxiv_MSW.tex:1522–1533`), and the $L^2$ and $L^{2\to 1}$ graph-family
  examples in Section 6 for the complete graph (`arxiv_MSW.tex:1953`, `2394`), star graph
  (`arxiv_MSW.tex:1972`, `2415`), and binary tree (`arxiv_MSW.tex:1990`).
- **Note**: Definition 1 (`arxiv_MSW.tex:278`) defines $t_{\epsilon, p \to q}(G)$ as a natural
  number $t \in \mathbb{N}$, whereas the spectral upper bounds are written as unrounded real
  expressions (such as $4\gamma(G)\log\epsilon^{-1}$ and
  $4\gamma(G)\log(\sqrt{n}\epsilon^{-1})$). For $0 < \epsilon < 1$ close enough to $1$ that the
  real expression lies strictly below $1$ while $t = 0$ does not achieve $\epsilon$-mixing, the
  unrounded inequality fails.
- **Counterexamples (`Papers/arxiv_2205_04535/Errata.lean`)**:
  - `erratum_L2_unrounded_upper_counterexample`: on $K_3$ ($n = 3$, $\gamma(K_3) = 1$) with
    $\epsilon = 4/5 \in (0, 1)$, $t_{4/5, 2}(K_3) \ge 1 > 4 \log(5/4) = 4\gamma(K_3)\log\epsilon^{-1}$
    (also falsifying $(2n - 2)\log\epsilon^{-1}$ in the complete-graph $L^2$ example).
  - `erratum_L1_and_L21_unrounded_upper_counterexample`: on $K_2$ ($n = 2$, $\gamma(K_2) = 1/2$,
    with $1$-delocalized unit Fiedler eigenvector) with $\epsilon = 9/10 \in (0, 1)$, both
    $t_{9/10, 1}(K_2) \ge 1$ and $t_{9/10, 2 \to 1}(K_2) \ge 1$, whereas
    $4\gamma(K_2)\log(\sqrt{2}\cdot (9/10)^{-1}) = \log(200/81) < 1$ (falsifying the unrounded
    upper bounds of Theorem 4, Corollary 6, Theorem 8, and the complete-graph $L^{2\to 1}$
    example).
  - `erratum_star_L2_unrounded_upper_counterexample`: on $S_2$ ($n = 3$, $\gamma(S_2) = 2$) with
    $\epsilon = 9/10 \in (0, 1)$, $t_{9/10, 2}(S_2) \ge 1 > (4\cdot 3 - 4)\log(10/9)$.
  - `erratum_binTree_L2_unrounded_upper_counterexample`: on $B_7$ ($h = 2$, $n = 7$) with
    $\epsilon = 199/200 \in (0, 1)$, $t_{199/200, 2}(B_7) \ge 1 > 4(7^2 - 7)\log(200/199)$.
- **Formalization**: Every affected spectral mixing-time upper bound is formalized with the
  sharp integer ceiling $\lceil \cdot \rceil_+$ (`mixingTimeL2_bounds`, `mixingTimeL1_bounds`,
  `mixingTimeL21_bounds`, `mixingTimeL21_bounds_of_three_le_card`,
  `mixingTimeL21_bounds_delocalized`, `mixingTimeL21_bounds_delocalized_of_three_le_card`,
  `complete_L2_mixing`, `cycle_L2_mixing`, `star_L2_mixing`, `binTree_L2_mixing`,
  `complete_L21_mixing`, `cycle_L21_mixing`, `star_L21_mixing`, `binTree_L21_mixing`).

---

### 2. Binary tree spectral upper bound $\lambda_2(B_n) < 2/n$ at height $h = 1$ ($n = 3$)

- **Compiled location**: Binary-tree $L^2$ example in Section 6 (`arxiv_MSW.tex:1979–1993`,
  specifically the display $1/n < \lambda_2(B_n) < 2/n$ at line 1982).
- **Note**: For a balanced full binary tree $B_n$ of height $h \ge 1$ on $n = 2^{h+1} - 1$
  vertices, the lower bound $1/n < \lambda_2(B_n)$ holds for all $h \ge 1$, but the upper bound
  $\lambda_2(B_n) < 2/n$ fails at height $h = 1$ ($n = 3$), where $B_3 \cong S_2$ has
  $\lambda_2(B_3) = 1 > 2/3 = 2/n$.
- **Counterexample (`Papers/arxiv_2205_04535/Errata.lean`)**:
  - `erratum_binTree_h1_algebraicConnectivity`: proves `Fintype.card (BinTreeVertex 1) = 3`,
    `(binTree 1).Connected`, `(binTree 1).algebraicConnectivity = 1`, and
    `¬ ((binTree 1).algebraicConnectivity < 2 / (Fintype.card (BinTreeVertex 1) : ℝ))`.
- **Formalization**: `inv_card_lt_algebraicConnectivity_binTree` is proved for all $h \ge 1$,
  while `algebraicConnectivity_binTree_lt_two_div_card`, `gammaParam_binTree_bounds`,
  `binTree_L2_convergence` (for $t \ge 1$), and `binTree_L2_mixing` are proved for all heights
  $h \ge 2$ ($n \ge 7$). (The binary-tree $L^{2\to 1}$ mixing bound, `binTree_L21_mixing`, holds
  for all $h \ge 1$.)

---

### 3. Covering-time proof steps and weighted-averaging generality

- **Compiled locations**: Proposition 3 (`arxiv_MSW.tex:1156–1160`), the generality remark
  asserting applicability to averaging processes with different edge weights
  (`arxiv_MSW.tex:1188–1191`), and the covering-time proof in Section 6
  (`arxiv_MSW.tex:2067–2079`).
- **Note**: The compiled proof makes two invalid steps, and the stated constant-$1$
  inequality $t_{\epsilon, 1} \ge t_{\mathrm{cov}}(1 - \epsilon)$ fails as soon as edges carry
  unequal weights (equivalently, on connected multigraphs):
  1. At line 2069, the proof asserts that $\|v(t) - \bar{v}\|_1 \ge \epsilon$ holds for every
     $t \le T_{\mathrm{cov}}(1 - \epsilon, i)$. This fails at the endpoint
     $t = T_{\mathrm{cov}}(1 - \epsilon, i)$ itself (it holds for $t < T_{\mathrm{cov}}(1 - \epsilon, i)$,
     and in fact with the stronger lower bound $2\epsilon$).
  2. At lines 2073–2076, from $\|v(t) - \bar{v}\|_1 \ge \epsilon$ prior to a stopping time $T$, the
     proof infers $t_{\epsilon, 1} \ge \mathbb{E}[T]$. While pointwise domination implies
     $\mathbb{E}[\tau_\epsilon(i)] \ge \mathbb{E}[T]$ for the random $L^1$ $\epsilon$-hitting
     time $\tau_\epsilon(i) = \inf \{t \in \mathbb{N} \mid \|v(t) - \bar{v}\|_1 < \epsilon\}$,
     the deterministic mixing time $t_{\epsilon, 1}(G)$ can be strictly smaller than
     $\mathbb{E}[\tau_\epsilon(i)]$.
  3. At lines 1188–1191, the paper states that the covering-time bound applies to averaging
     processes with different weight updates. On $P_3$ with edge probabilities $(19/20, 1/20)$
     (equivalently, uniform edge averaging on the 20-edge connected multigraph on 3 vertices with
     19 parallel $\{0, 1\}$ edges and 1 $\{1, 2\}$ edge), the constant-$1$ inequality
     $t_{\epsilon, 1} \ge t_{\mathrm{cov}}(1 - \epsilon)$ itself is false. Because this
     multigraph averaging process satisfies every weight-independent property of the model
     (monotone support growth by at most $1$ per step, monotone $L^1$ distance, corner maximizers,
     positive semidefinite averaging matrix, Markov's inequality, and covering-tail
     submultiplicativity), no weight-independent argument can yield constant $1$.
- **Counterexamples (`Papers/arxiv_2205_04535/Errata.lean`)**:
  - `erratum_covering_proof_endpoint_counterexample`: on $K_2$ with $\epsilon = 1/3 \in (0, 1)$
    starting at $e_0$, $T_{\mathrm{cov}}(2/3, 0) = 1$ deterministically (`coverTimeFrom = 1`), yet
    at $t = 1$, $\|v(1) - \bar{v}\|_1 = 0 < 1/3$ along every edge sequence.
  - `erratum_covering_proof_expectation_counterexample`: on $K_3$ with $\epsilon = 8/9 \in (0, 1)$,
    $t_{8/9, 1}(K_3) = 1$ whereas $\mathbb{E}[\tau_{8/9}(0)] = 3/2 > 1$.
  - `erratum_weighted_covering_counterexample`: on `SimpleGraph.pathGraph 3` (`0 -- 1 -- 2`) with
    edge probabilities `19/20` on `{0, 1}` and `1/20` on `{1, 2}` and $\epsilon = 199/300 \in (0, 1)$,
    every $L^1$-unit initial vector $v_0 \in \mathbb{R}^3$ satisfies
    $\mathbb{E}[\|v(19) - \bar{v}\|_1] \le 199/300$ (so weighted $t_{199/300, 1} \le 19$), whereas
    the weighted $(1 - 199/300)$-covering time starting at $e_2$ is exactly $20 > 19$.
- **Formalized repair (`Papers/arxiv_2205_04535/CoveringTime.lean`)**:
  We prove both:
  1. `coverTimeFrom_le_expectL1HitTime`: the exact constant-$1$ stopping-time bound
     $t_{\mathrm{cov}}(1 - \epsilon, i) \le \mathbb{E}[\tau_\epsilon(i)]$ established by the
     pointwise domination argument, and
  2. `half_coverTime_le_mixingTimeL1`: the unconditional deterministic mixing-time lower bound
     $\tfrac{1}{2} t_{\mathrm{cov}}(1 - \epsilon) \le t_{\epsilon, 1}(G)$ proved via Markov's
     inequality (using the sharp $2\epsilon$ lower bound on $\|v(t) - \bar{v}\|_1$ prior to
     covering) and submultiplicativity of covering tail probabilities. This immediately yields
     Proposition 5 (`expander_mixingTimeL1_and_coverTime_bounds`) with no loss in asymptotic
     order. Whether the un-weakened constant $1$ holds in
     $t_{\mathrm{cov}}(1 - \epsilon) \le t_{\epsilon, 1}(G)$ for all connected unweighted simple
     graphs is not established by the source proof and remains open.

## Source & Attribution

- **Title**: *Repeated averages on graphs*
- **Author(s)**: Ramis Movassagh, Mario Szegedy, Guanyang Wang
- **Copyright**: Copyright © 2022–2024 Ramis Movassagh, Mario Szegedy, Guanyang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04535 (`arXiv:2205.04535v1`, 2022 preprint, submitted 2022-05-09); subsequently published in *The Annals of Applied Probability* (2024), DOI: https://doi.org/10.1214/24-aap2050
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization proves every mathematical definition, lemma, proposition, theorem, corollary,
and concrete graph family example in `arXiv:2205.04535v1` (`arxiv_MSW.tex`)
entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
external axioms or `sorry`s. In particular, external literature results invoked in the proofs—such
as the Guattery–Miller spectral gap bounds for balanced full binary trees and the sharp asymptotic
$L^1$ mixing-time upper bound for the complete graph $K_n$—are proved from first principles.

- **Non-theorem sections**: Section 4 (Numerical Explorations) and Section 5.3 (Numerical
  illustrations for the lazy process) consist of empirical simulation plots rather than mathematical
  theorems and are outside the formalization scope.
- **Open problems**: Section 1.3 states two open conjectures (Conjectures 1 and 2), which are
  formalized as `Prop` definitions (`L1MixingConjecture`, `L21MixingConjecture`) in `Defs.lean`
  and are not assumed by any theorem.
- **Statement & proof discrepancies**: Three compiled-source discrepancies (missing integer
  ceilings on continuous mixing-time upper bounds, the height $h = 1$ edge case of
  $\lambda_2(B_n) < 2/n$, and the covering-time proof steps plus weighted-averaging generality
  for Proposition 3) are documented with compiling counterexamples in
  `Papers/arxiv_2205_04535/Errata.lean` and `## Formalization Notes`. In particular,
  `CoveringTime.lean` proves both the exact constant-$1$ stopping-time bound
  $t_{\mathrm{cov}}(1 - \epsilon, i) \le \mathbb{E}[\tau_\epsilon(i)]$ and the unconditional
  deterministic bound $\tfrac{1}{2} t_{\mathrm{cov}}(1 - \epsilon) \le t_{\epsilon, 1}(G)$.
- **Splitting process coupling (`CycleSplitting.lean`)**: The cycle splitting process $PC_2$
  (`splitList`) updates all split copies synchronously along the same edge sequence $\omega$ rather
  than using independent edge sequences per split copy; because $\tilde{T}_v(t)$ and $\tilde{Q}(t)$
  are additive across split copies, their expectations, conditional drift, Lemma 8, Lemma 9, and
  Theorem 7 (`cycle_mixingTimeL1_upper`) are identical.

---

## Module Structure

All declarations live in `namespace Papers.arxiv_2205_04535` across the leaf modules in
`Papers/arxiv_2205_04535/`.

| Module | Contents & Paper Statements |
|:--- |:--- |
| `Defs.lean` | Averaging step and walk, i.i.d. uniform product probability space (`Measure.infinitePi`), norms, averaging matrix `M`, spectral parameter `γ(G)` (Definition 2), mixing times (Definition 1), `δ`-delocalization (Definition 6), open conjectures (Conjectures 1 and 2). |
| `Basic.lean` | Lemma 3, Propositions 10, 11, 12, 13, Corollary 7, Definition 4, Proposition 1, Lemma 7, Proposition 2, Theorem 2. |
| `SpectralBounds.lean` | Proposition 14, Theorem 3, Corollary 1, Theorem 4, Propositions 8 and 9, Corollary 6, Theorem 8. |
| `CompleteGraphUpper.lean` | Self-contained `S_p`-potential proof of the sharp asymptotic `L¹` mixing-time upper bound `(2 log 2) t_{ε, 1}(K_n) / (n log n) ≤ 1 + η` used in Corollary 5. |
| `AugmentedEntropy.lean` | Definition 3, Lemma 1, Lemma 2 (Fannes inequality), Corollary 2, Lemma 4, Corollary 3, Lemma 5, Theorem 5, Lemma 6 (Eq. (14)), Theorem 1 (universal `Ω(n log n)` lower bound), Corollary 4, Corollary 5 (`ε-δ-N` and `EReal` `liminf` forms). |
| `CoveringTime.lean` | Definition 5, Proposition 3 (exact stopping-time bound and repaired `(1/2) t_cov(1 - ε) ≤ t_{ε, 1}(G)` bound), Proposition 4, Proposition 5 (`Θ_ε(n log n)` bounds on spectral expanders). |
| `LazyProcess.lean` | Section 5 lazy averaging process, trajectorywise `L¹` monotonicity, complete-graph extremality in expectation (Theorem 9), and the 5-vertex coupled pointwise counterexample (Section 5.2 Remark). |
| `BinaryTreeExample.lean` | Balanced full binary tree `B_n`, Guattery–Miller bounds `1/n < λ₂(B_n) < 2/n` (`h ≥ 2`), `L²` mixing, and antisymmetric level-monotonicity `L² → L¹` mixing. |
| `GraphExamples.lean` | Tables 2 and 3 examples: `L²` convergence rates and mixing times for `K_n`, `C_n`, `S_{n-1}`, and `B_n`, and `L² → L¹` mixing times for `K_n`, `C_n`, and `S_{n-1}`. |
| `FlowPath.lean` | General mass-flow upper bound (Proposition 6, Eq. (15), following remark) and exact `Θ_ε(n³)` mixing time of the path graph `P_n` from `e₁` (Proposition 7). |
| `Dumbbell.lean` | Dumbbell graph `D_n` Laplacian spectral bounds and two-stage `Θ_ε(n³)` `L¹` mixing-time proof (Theorem 6). |
| `CycleSplitting.lean` | Coupled splitting process `PC₂` on `C_n`, comparison lemma (Lemma 8), drift potential (Lemma 9), and `Θ_ε(n³)` `L¹` mixing time (Theorem 7). |
| `Errata.lean` | Compiling counterexamples on `K_2`, `K_3`, `P_3` (weighted), `S_2`, `B_3`, and `B_7` for all discrepancies documented in `## Formalization Notes`. |

---

## Verification

Build and audit the entire formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2205_04535
lake exe axioms --root Papers
```
