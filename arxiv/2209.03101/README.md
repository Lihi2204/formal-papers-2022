# Formalization of *Round and sleek subspaces of linear metric spaces and metric spaces* (`arXiv:2209.03101v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled source `articleII-2022v1.tex` of `arXiv:2209.03101v1`.

### 1. Difference-Set Radial Monotonicity in Section 3 (Theorem 3.5 and Theorem 3.9)

- **Compiled source locations (`arXiv:2209.03101v1`)**:
  - Section 3, Theorem 3.5 (lines 211–225) and its fixed-metric application in Section 4, Example 4.4 (line 442).
  - Section 3, Theorem 3.9 (lines 259–270).
- **Note**:
  - Theorem 3.5 assumes that for each nonzero $x \in C$, the radial distance map $f_x : [0, 1] \to \mathbb{R}$ given by $f_x(t) = d(0, tx)$ is strictly increasing, and states that $C$ is a round subset of $X$ in the subspace topology (line 216), while its proof (lines 219–223) and its citation in Example 4.4 (line 442) assert that the given metric $d$ is round for $C$. Theorem 3.9 assumes the same radial monotonicity on $C \setminus \{0\}$ together with affine extrapolation, and states directly that $d$ is a sleek metric for $C$ (line 269).
  - The literal topological statement of Theorem 3.5 holds unconditionally—in fact, every convex subset $C$ of any real linear metric space $X$ is a round topological space (`Papers.arxiv_2209_03101.isRoundSpace_convex_linearMetric`, `Papers.arxiv_2209_03101.isRoundSpace_convex_of_strictMonoOn`), and likewise every subset satisfying affine extrapolation is a sleek topological space (`Papers.arxiv_2209_03101.isSleekSpace_of_hasAffineExtrapolation`), by constructing an equivalent translation-invariant radially strictly increasing metric on $X$.
  - By contrast, for the fixed metric $d$ itself, the proof of Theorem 3.5 (lines 220–223) applies $f_{x-y}$ to $x - y$ for distinct points $x, y \in C$, and analogously Theorem 3.9 needs strict monotonicity on $[0, 1]$ at $z_n - x = (1 + t_n)(y - x)$ for $x, z_n \in C$. When $C \subseteq X$ is not closed under subtraction, $x - y$ and $z_n - x$ lie in $C - C$ rather than $C$, so strict monotonicity on $C \setminus \{0\}$ alone does not force $d$ to be round or sleek on $C$.
- **Lean counterexamples (satisfying all standing assumptions, for the fixed metric $d$)**:
  - Consider the complete linear metric space $(\mathbb{R}, d)$ with $d(x, y) = \min\{1, |x - y|\}$ (`Metric.TruncatedReal`, introduced in the paper at line 182) and the open convex subset $C = (-1, 1)$ (`Papers.arxiv_2209_03101.truncatedRealOpenUnitInterval`), both having at least two points and no isolated points. For every $x \in (-1, 1) \setminus \{0\}$ and $t \in [0, 1]$, $d(0, tx) = \min\{1, t|x|\} = t|x|$ is strictly increasing on $[0, 1]$, and $C$ is open so $z_n = (1 + t_n)y - t_n x \in C$ converges to $y$ for suitable $t_n \in (0, 1)$. Nevertheless, at center $-1/2 \in C$ and radius $r = 1$, $B_C(-1/2, 1) = (-1, 1/2)$ with closure in $C$ equal to $(-1, 1/2]$, whereas $B_C[-1/2, 1] = (-1, 1)$ (whose interior in $C$ is $(-1, 1)$), so $d$ is neither round nor sleek for $C$:
    - `Papers.arxiv_2209_03101.counterexample_th4_fixed_metric` (`Papers/arxiv_2209_03101/LinearSubspaces.lean`)
    - `Papers.arxiv_2209_03101.counterexample_sth3` (`Papers/arxiv_2209_03101/LinearSubspaces.lean`)
- **Formalized statements**:
  - Unmodified literal topological statement of Theorem 3.5 and topological counterpart of Theorem 3.9: `Papers.arxiv_2209_03101.isRoundSpace_convex_of_strictMonoOn`, `Papers.arxiv_2209_03101.isRoundSpace_convex_linearMetric`, and `Papers.arxiv_2209_03101.isSleekSpace_of_hasAffineExtrapolation`.
  - Fixed-metric $C - C$ repair: requiring $f_v$ to be strictly increasing on $[0, 1]$ for every nonzero $v \in C - C$ makes both fixed-metric conclusions hold in full generality (`Papers.arxiv_2209_03101.isRound_convex_of_strictMonoOn_sub` and `Papers.arxiv_2209_03101.isSleekMetricSpace_of_strictMonoOn_sub_and_extrapolation`). Whenever $C$ is a linear subspace ($C - C = C$) or $f_x$ is strictly increasing on $[0, 1]$ for all nonzero $x \in X$ (covering Remark 1 and Examples 4.3 and 4.4), the original fixed-metric hypotheses apply without modification (`Papers.arxiv_2209_03101.isRound_submodule_of_strictMonoOn`, `Papers.arxiv_2209_03101.isRound_convex_of_strictMonoOn_all`, `Papers.arxiv_2209_03101.isSleekMetricSpace_submodule_of_strictMonoOn`, and `Papers.arxiv_2209_03101.isRound_and_isSleek_submodule_of_strictMonoOn_Ici`).

### 2. Connectedness in Section 4 (Example 4.1)

- **Compiled source locations (`arXiv:2209.03101v1`)**:
  - Section 4, Example 4.1 (lines 389–394).
- **Note**:
  - For a smooth surface $A \subseteq \mathbb{R}^n$, the path-length metric $d_A(x, y) = \inf_\gamma \{\ell(\gamma) \mid \gamma \text{ joins } x \text{ and } y \text{ in } A\}$ is finite-valued only when every pair of points in $A$ can be joined by a curve in $A$, so connectedness is implicitly assumed. Moreover, no disconnected compact nonempty space can admit a round metric (`Papers.arxiv_2209_03101.preconnectedSpace_of_compact_isRoundSpace`), because a nonempty proper clopen subset is compact and any exterior point attains a minimum distance on it.
  - Accordingly, `Papers.arxiv_2209_03101.isRoundSpace_of_compact_immersed_surface` (`Papers/arxiv_2209_03101/ExampleCircleSurface.lean`) includes `[PreconnectedSpace A]` and assumes $C^1$ manifold and $C^1$ immersion regularity matching the $C^1$ definition of smooth curves at line 385.

### 3. Proof Cross-Reference Notes in Section 4 (Examples 4.2 and 4.3)

- **Compiled source locations (`arXiv:2209.03101v1`)**:
  - Section 4, Example 4.2 (line 409) and Example 4.3 (line 431).
- **Note**:
  - Both lines cite Theorem 3.7 (which requires the ambient linear metric space to be strictly convex) to deduce sleekness of $M_c \subseteq \mathscr{C}[0, 1]$ and $\mathbb{R}^\infty \subseteq (\mathbb{R}^\omega, D)$, respectively. Neither $(\mathscr{C}[0, 1], \|\cdot\|_\infty)$ nor $(\mathbb{R}^\omega, D)$ is strictly convex:
    - `Papers.arxiv_2209_03101.not_isStrictlyConvexLinearMetric_continuousMap_unitInterval` (`Papers/arxiv_2209_03101/ExampleContinuousUnion.lean`, witnessed by $f(t) = 1$ and $g(t) = t$)
    - `Papers.arxiv_2209_03101.not_isStrictlyConvexLinearMetric_frechetRealSeq` (`Papers/arxiv_2209_03101/ExampleSequenceSpace.lean`, witnessed by $2 e_0$ and $2 e_1$)
  - Both ambient spaces instead satisfy global radial strict monotonicity $t \mapsto d(0, tx)$ for all $x \neq 0$, so both sleekness conclusions follow unconditionally from the amended Theorem 3.9 and are formalized in full (`Papers.arxiv_2209_03101.isSleekMetricSpace_evalZeroSlice`, `Papers.arxiv_2209_03101.isSleekSpace_evalZeroSlice`, `Papers.arxiv_2209_03101.isSleekMetricSpace_eventuallyZeroSeqSubmodule`, and `Papers.arxiv_2209_03101.isSleekSpace_eventuallyZeroSeqSubmodule`).

## Source & Attribution

- **Title**: *Round and sleek subspaces of linear metric spaces and metric spaces*
- **Author(s)**: Jitender Singh and T. D. Narang (Department of Mathematics, Guru Nanak Dev University, Amritsar, India)
- **Copyright**: Copyright © 2022 Jitender Singh and T. D. Narang, retained under the Creative Commons Attribution 4.0 International License.
- **Source**: https://arxiv.org/abs/2209.03101 (`arXiv:2209.03101v1`, submitted 2022-09-07; `articleII-2022v1.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Consistent with Section 5 of CC BY 4.0, the original work and this adaptation are provided "as-is", without warranties or conditions of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2209_03101/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2209.03101v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2209.03101v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or unproven conditional hypotheses. All paper-specific types, definitions, theorems, and instances reside strictly in `namespace Papers.arxiv_2209_03101`.

1. **Reusable Theory (`PaperLib/Topology/MetricSpace/RoundMetric/`, building on `PaperLib/Topology/MetricSpace/MengerConvex.lean`)**:
   - Round metrics ($\overline{B_d(x, r)} = B_d[x, r]$ for $r > 0$), sleek metrics ($B_d^\circ[x, r] = B_d(x, r)$ for $r > 0$), round and sleek metrizable spaces, metrically and externally convex subsets, and segment sets $S(x, y)$ and $S_c(x, y)$ (`Defs.lean`), reusing `Metric.IsMengerConvex` and `Metric.IsExternallyConvex` from `MengerConvex.lean`.
   - Singh–Narang open-set minimum and maximum characterizations, isolated-point and compactness obstructions, and Kiventidis open/dense/component permanence (`Extremum.lean`).
   - Wong's completeness theorem for Menger-convex and geodesic metric spaces via Ekeland's variational principle (`MetricConvexity.lean`).
   - Linear metric space convexity hierarchy (strict convexity, ball convexity, strict ball convexity), Sastry–Naidu radial strict monotonicity, and Vasil'ev's and Singh–Narang's strict convexity theorems (`LinearMetric.lean`).
   - Separating literature witnesses $(\mathbb{R}, \min\{1, |x - y|\})$ and $(\mathbb{R}^2, \sqrt{|x_1 - x_2| + |y_1 - y_2|})$ (`Witnesses.lean`).
2. **Main Paper Theorems (`LinearSubspaces.lean`, `MetricSubspaces.lean`, `ComponentCharacterizations.lean`)**:
   - All definitions, theorems, corollaries, and remarks of Section 2 (lines 95–139) and Section 3 (lines 140–369), proved directly inside `Papers/arxiv_2209_03101/`: roundness of compact Riemannian manifolds, convex/externally-convex and affine-extrapolating subspace theorems (Theorem 3.1, Theorem 3.2, Theorem 3.7), difference-set radial monotonicity refinements and standing-assumption counterexamples for Theorem 3.5 and Theorem 3.9, external convexity and open-subset/segment-ball criteria (Theorem 3.10, Corollary 3.11, Corollary 3.12, Theorem 3.13, Theorem 3.15), spider-metric gluing component-pair characterizations (Theorem 3.14), and the $[0, 1] \cup [2, 3]$ sharpness remark.
3. **Section 4 Concrete Examples (`Defs.lean`, `ExampleCircleSurface.lean`, `ExampleContinuousUnion.lean`, `ExampleSequenceSpace.lean`, `ExampleLpSpace.lean`)**:
   - **Example 4.1 (`ExampleCircleSurface.lean`)**: The unit circle $\mathbb{S}^1 \subseteq \mathbb{R}^2$ with smooth parametrization $\gamma(t) = (\cos 2\pi t, \sin 2\pi t)$ and normalized intrinsic arc metric $d_{\mathbb{S}^1}(\gamma(t), \gamma(s)) = \min\{|t - s|, 1 - |t - s|\}$ ($t, s \in [0, 1]$), non-sleekness and non-external-convexity under every compatible metric, rectifiability and arc-length integration for $C^1$ curves in $\mathbb{R}^n$, and roundness of compact smooth Riemannian manifolds, compact length spaces, and compact preconnected $C^1$ immersed surfaces.
   - **Examples 4.2 & 4.5 (`ExampleContinuousUnion.lean`)**: The Banach space $\mathscr{C}[0, 1]$ with the supremum norm, roundness and sleekness of the evaluation hyperplanes $M_c = \{f \mid f(0) = c\}$, failure of ambient strict convexity, roundness of the closed unit ball $D$, and topological non-sleekness of $X = \mathbb{S}^1 \cup (\{2\} \times \mathbb{R}) \subseteq \mathbb{R}^2$.
   - **Example 4.3 (`Defs.lean`, `ExampleSequenceSpace.lean`)**: The Fréchet sequence space $(\mathbb{R}^\omega, D)$ with $D((x_n), (y_n)) = \sum_{n=1}^\infty 2^{-n} \frac{|x_n - y_n|}{1 + |x_n - y_n|}$, product-topology compatibility, completeness, roundness, sleekness, and roundness and sleekness of the eventually-zero subspace $\mathbb{R}^\infty$.
   - **Example 4.4 (`Defs.lean`, `ExampleLpSpace.lean`)**: The complete, non-ball-convex, topologically non-normable linear metric space $(L^p[0, 1], d)$ for $0 < p < 1$ with $d(f, g) = \int_{[0, 1]} |f - g|^p$, radial $t^p$ scaling, roundness of all convex subsets, extrapolation decay $d(h_n, g) = n^{-p} d(f, g) \to 0$, and sleekness of all linear subspaces.

## Module Map

| File | Paper Coverage (`arXiv:2209.03101v1`) |
|:--- |:--- |
| `Papers/arxiv_2209_03101/Defs.lean` | Sequence and $L^p[0, 1]$ carriers for Examples 4.3 & 4.4 (lines 417–450) |
| `Papers/arxiv_2209_03101/LinearSubspaces.lean` | Section 2 (lines 95–139) & Section 3 linear/normed results (lines 140–273) |
| `Papers/arxiv_2209_03101/MetricSubspaces.lean` | Section 3 metric/external-convexity/open-subset/segment results (lines 274–328, 342–369) |
| `Papers/arxiv_2209_03101/ComponentCharacterizations.lean` | Section 3 component-pair characterization (Theorem 3.14) & Remark 2 (lines 329–341) |
| `Papers/arxiv_2209_03101/ExampleCircleSurface.lean` | Section 4: Example 4.1 & arc-length formula (lines 371–394) |
| `Papers/arxiv_2209_03101/ExampleContinuousUnion.lean` | Section 4: Examples 4.2 & 4.5 (lines 396–416, 451–453) |
| `Papers/arxiv_2209_03101/ExampleSequenceSpace.lean` | Section 4: Example 4.3 (lines 417–432) |
| `Papers/arxiv_2209_03101/ExampleLpSpace.lean` | Section 4: Example 4.4 (lines 433–450) |
| `## Formalization Notes` | Statement and cross-reference notes on `arXiv:2209.03101v1` |
