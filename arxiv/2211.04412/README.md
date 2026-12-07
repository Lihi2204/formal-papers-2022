# Carnot-Carathéodory and Korányi-Geodesics in the Heisenberg Group (`arXiv:2211.04412v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor statement discrepancies noted while formalizing Josh Ascher and Armin
Schikorra, *"Carnot-Carathéodory and Korányi-Geodesics in the Heisenberg Group"*,
`arXiv:2211.04412v1`, together with Lean counterexamples on the paper's carriers and the repaired
statements proved under standard Lean axioms in this formalization.

---

### 1. Horizontal Coordinate Scaling in Section 1, Example 1.3

- **Source location**: `main.tex`, Section 1, Example 1.3
  (lines 205–216 of `arXiv:2211.04412v1`).
- **Statement in source**: Between $p := (0, 0, 0)$ and $q := \left(0, 0, \frac{1}{4\pi}\right)$,
  the curve
  $$\gamma(t) = \begin{pmatrix} 1 - \cos(2\pi t) \\ \sin(2\pi t) \\
    \frac{1}{4\pi}\left(t - \frac{\sin(2\pi t)}{2\pi}\right) \end{pmatrix}$$
  (citing Hajłasz–Zimmerman, *Geodesics in the Heisenberg group*, Anal. Geom. Metr. Spaces **3**
  (2015), 325–337, Theorem 2.1) is presented as the shortest curve between $p$ and $q$, satisfying
  $\mathcal{L}_K(\gamma) = \mathcal{L}_{cc}(\gamma) > d_K(p, q)$.
- **Explanation**: Hajłasz–Zimmerman [HZ, Theorem 2.1] uses the horizontal contact convention with
  factor $\frac{1}{2}$ (and unit-speed radius $\frac{1}{2\pi}$), whereas Equation (1.2)
  (line 118 of `arXiv:2211.04412v1`) defines horizontal curves with the
  factor $-2$:
  $$\dot{\gamma}^3(t) = -2\big(\gamma^1(t)\dot{\gamma}^2(t) - \gamma^2(t)\dot{\gamma}^1(t)\big).$$
  Because the scaling factor $\frac{1}{4\pi}$ appears in $\gamma^3(t)$ without the matching
  $\frac{1}{4\pi}$ scaling in $\gamma^1(t)$ and $\gamma^2(t)$, at $t = 1/2 \in (0, 1)$ one has
  $\dot{\gamma}^3(1/2) = \frac{1}{2\pi}$ while
  $-2(\gamma^1(1/2)\dot{\gamma}^2(1/2) - \gamma^2(1/2)\dot{\gamma}^1(1/2)) = 8\pi$. Consequently,
  under the definitions of `arXiv:2211.04412v1`, the displayed curve is not horizontal, has infinite
  Korányi length $\mathcal{L}_K(\gamma) = +\infty \neq 2\pi = \mathcal{L}_{cc}(\gamma)$, and does
  not minimize $\mathcal{L}_K$ between $p$ and $q$.
- **Lean counterexample**: `example13RawCurve` in `SpiralGeodesics.lean` and `LengthEquality.lean`:
  - `Papers.arxiv_2211_04412.not_isHorizontalOnIoo_example13RawCurve`
  - `Papers.arxiv_2211_04412.koranyiELength_example13RawCurve_eq_top`
  - `Papers.arxiv_2211_04412.koranyiELength_example13RawCurve_ne_ccELength`
  - `Papers.arxiv_2211_04412.not_isShortestCurveOn_example13RawCurve`
- **Amended statements**:
  1. Rescaling the first two coordinates by $\frac{1}{4\pi}$ gives `example13SpiralCurve`,
     $$\gamma_{\mathrm{spiral}}(t) =
       \begin{pmatrix} \frac{1 - \cos(2\pi t)}{4\pi} \\ \frac{\sin(2\pi t)}{4\pi} \\
       \frac{1}{4\pi}\left(t - \frac{\sin(2\pi t)}{2\pi}\right) \end{pmatrix},$$
     which connects $p = (0, 0, 0)$ to $q = \left(0, 0, \frac{1}{4\pi}\right)$, satisfies Equation
     (1.2), minimizes $\mathcal{L}_K$ over all continuous curves from $p$ to $q$, and satisfies
     $\mathcal{L}_K(\gamma_{\mathrm{spiral}}) = \mathcal{L}_{cc}(\gamma_{\mathrm{spiral}}) =
     \frac{1}{2} > \frac{1}{2\sqrt{\pi}} = d_K(p, q)$
     (`Papers.arxiv_2211_04412.example13SpiralCurve_shortest_and_gt_koranyiDist`), confirming the
     paper's conclusion that $(\mathbb{R}^3, d_K)$ is not a length space
     (`Papers.arxiv_2211_04412.not_isLengthSpace_heisenbergKoranyi`,
     `Papers.arxiv_2211_04412.not_forall_exists_koranyiELength_eq_koranyiDist`).
  2. Equivalently, keeping $(1 - \cos(2\pi t), \sin(2\pi t))$ in the first two coordinates and
     rescaling the third coordinate to $4\pi\left(t - \frac{\sin(2\pi t)}{2\pi}\right)$ gives
     `example13UnscaledSpiralCurve` connecting $(0, 0, 0)$ to $(0, 0, 4\pi)$, with
     $\mathcal{L}_K = \mathcal{L}_{cc} = 2\pi > 2\sqrt{\pi} = d_K$
     (`Papers.arxiv_2211_04412.example13UnscaledSpiralCurve_shortest_and_gt_koranyiDist`).

---

### 2. Monotonicity Direction of $s \mapsto \mathcal{L}(\gamma|_{[s, b]})$ in Section 2, Lemma 2.3

- **Source location**: `main.tex`, Section 2, Lemma 2.3
  (lines 254–272 of `arXiv:2211.04412v1`).
- **Statement in source**: For a curve $\gamma : [a, b] \to X$ of finite length
  $\mathcal{L}(\gamma) < \infty$, Lemma 2.3 states together that both
  $[a, b] \ni s \mapsto \mathcal{L}(\gamma|_{[a, s]})$ and
  $[a, b] \ni s \mapsto \mathcal{L}(\gamma|_{[s, b]})$ are "continuous monotone increasing maps."
- **Explanation**: As noted in the proof immediately below (line 280), for $a \le s_1 < s_2 \le b$,
  $$\mathcal{L}(\gamma|_{[s_1, b]}) - \mathcal{L}(\gamma|_{[s_2, b]}) =
    \mathcal{L}(\gamma|_{[s_1, s_2]}) \ge 0,$$
  so as the left endpoint $s$ increases toward $b$, the remaining length
  $\mathcal{L}(\gamma|_{[s, b]})$ is monotone decreasing (`AntitoneOn`), rather than monotone
  increasing (`MonotoneOn`), whenever $\mathcal{L}(\gamma) > 0$.
- **Lean counterexample**: `Papers.arxiv_2211_04412.not_monotoneOn_curveELengthOn_right_of_id`
  (`Preliminaries.lean`), where $\gamma = \mathrm{id} : [0, 1] \to \mathbb{R}$ is a continuous curve
  of finite length $1$, while $\mathcal{L}(\gamma|_{[0, 1]}) = 1 > 0 = \mathcal{L}(\gamma|_{[1, 1]})$.
- **Formalized statement**: `Papers.arxiv_2211_04412.antitoneOn_toReal_curveELengthOn_right` and
  `Papers.arxiv_2211_04412.rectifiable_subinterval_properties` (`Preliminaries.lean`).

## Source & Attribution

- **Title**: *Carnot-Carathéodory and Korányi-Geodesics in the Heisenberg Group*
- **Author(s)**: Josh Ascher, Armin Schikorra
- **Copyright**: Copyright © 2022 Josh Ascher, Armin Schikorra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.04412v1 (`arXiv:2211.04412v1`); arXiv math.DG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This directory contains a Lean 4 formalization of `arXiv:2211.04412v1` (2022-11-08), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms. All
paper-specific definitions, theorems, and instances reside under
`namespace Papers.arxiv_2211_04412` and are exported via `Papers/arxiv_2211_04412.lean`.

Working on three-dimensional Euclidean space $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), the paper
compares two left-invariant metrics on the first Heisenberg group $\mathbb{H}_1$:

1. The **Carnot–Carathéodory metric** $d_{cc}(p, q)$, defined as the infimum of horizontal curve
   lengths $\mathcal{L}_{cc}(\gamma) = \int_0^1 \sqrt{|\dot{\gamma}^1(t)|^2 + |\dot{\gamma}^2(t)|^2}\,dt$
   over $C^1$ curves connecting $p$ to $q$ tangent to the contact plane distribution
   $H_p \mathbb{H}_1 = \mathrm{span}\{(1, 0, 2 p^2)^\top, (0, 1, -2 p^1)^\top\}$, i.e.,
   $\dot{\gamma}^3(t) = -2(\gamma^1(t)\dot{\gamma}^2(t) - \gamma^2(t)\dot{\gamma}^1(t))$.
2. The **Korányi gauge metric**
   $$d_K(p, q) =
     \left((|p_1 - q_1|^2 + |p_2 - q_2|^2)^2 + |p_3 - q_3 + 2(p_2 q_1 - p_1 q_2)|^2\right)^{1/4}$$
   and its induced variational curve length $\mathcal{L}_K(\gamma)$.

The main results formalized are:

- **Existence of Korányi geodesics (Theorem 1.1)**: For every $p, q \in \mathbb{R}^3$, there exists
  a continuous curve $\gamma : [0, 1] \to \mathbb{R}^3$ connecting $p$ to $q$ that minimizes
  $\mathcal{L}_K$ over all continuous connecting curves (`exists_shortest_koranyi_curve`,
  `exists_shortest_koranyiLength_curve`).
- **Equality of curve lengths (Theorem 1.2)**: For every twice continuously differentiable
  horizontal curve $\gamma : [0, 1] \to \mathbb{R}^3$, $\mathcal{L}_K(\gamma) < \infty$ and
  $\mathcal{L}_K(\gamma) = \mathcal{L}_{cc}(\gamma)$ (`koranyiELength_lt_top_and_eq_ccELength`,
  `koranyiELength_eq_ccELength`, `koranyiLength_eq_ccLength`).
- **Failure of the length-space property for $(\mathbb{R}^3, d_K)$ (Section 1 & Example 1.3)**:
  Every continuous curve from $p$ to $q$ satisfies $d_{cc}(p, q) \le \mathcal{L}_K(\gamma)$
  (`ofReal_ccDistPaper_le_koranyiELength`), and along the vertical axis horizontal circular spirals
  attain $\mathcal{L}_K(\gamma) = \mathcal{L}_{cc}(\gamma) = d_{cc}(p, q) > d_K(p, q)$
  (`example13SpiralCurve_shortest_and_gt_koranyiDist`), proving that $(\mathbb{R}^3, d_K)$ is not a
  length space (`not_isLengthSpace_heisenbergKoranyi`,
  `not_forall_exists_koranyiELength_eq_koranyiDist`).

## Section-to-Module Mapping

| Paper section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 1 (definitions & bridges) | `Papers/arxiv_2211_04412/HeisenbergDefs.lean` | Euclidean curve length (`norm_sub_eq_sInf_euclideanCurveLength`), contact planes `horizontalSpace`, `IsHorizontalOnIoo`, polynomial connectivity `horizontalPolyCurve`, `ccLength`, `ccDistPaper`, `koranyiDist`, `HeisenbergKoranyi`, `koranyiELength`, and isometric bridges to `Heisenberg.ccDist` and `TauCeti.HeisenbergGroup.WithKoranyiMetric` |
| Section 1 (lower bound & Example 1.3 curves) | `Papers/arxiv_2211_04412/SpiralGeodesics.lean` | Horizontal line steps `horizStepPoint`, global lower bound `ofReal_ccDistPaper_le_koranyiELength`, vertical circular spirals `verticalOriginSpiral`, `example13RawCurve`, `example13SpiralCurve`, and `example13UnscaledSpiralCurve` |
| Section 2 | `Papers/arxiv_2211_04412/Preliminaries.lean` | Partitions `IntervalPartition`, polygonal sums and `curveELengthOn` (bridged to `eVariationOn`), Lemma 2.3 subinterval properties (`rectifiable_subinterval_properties`), Lemma 2.5 reparametrization invariance (`reparametrization_preserves_curve_and_length`), Theorem 2.6 Arzelà–Ascoli (`arzela_ascoli_Icc`), Proposition 2.7 Lipschitz reparametrization (`exists_lipschitz_reparametrization`), Proposition 2.8 lower semicontinuity (`curveELengthOn_le_liminf`), and Theorem 2.9 compact geodesic existence (`exists_shortestCurve_in_compact`) |
| Sections 3 & 4 & Theorem 1.1 | `Papers/arxiv_2211_04412/HorizontalCurves.lean` | Proposition 3.1 twisted second-order quotient (`uniform_horizontalSecondOrderQuotient`), Corollary 3.2 uniform Korányi derivative rate and finiteness (`uniform_koranyiDist_div_abs_sub`, `koranyiELength_lt_top_of_contDiffOn_horizontal`), non-horizontal blow-up (`koranyiELength_eq_top_of_not_isHorizontalOnIoo`), Lemma 4.1 compactness (`isCompact_toHeisenbergKoranyi_image`), Lemma 4.2 coercivity (`exists_koranyiDist_gt_of_dist_gt`), and Theorem 1.1 (`exists_shortest_koranyi_curve`) |
| Section 5, Theorem 1.2 & Section 1 non-length-space proof | `Papers/arxiv_2211_04412/LengthEquality.lean` | Theorem 1.2 (`koranyiELength_eq_ccELength`, `koranyiLength_eq_ccLength`), shortest-curve optimality of vertical spirals (`isShortestCurveOn_verticalOriginSpiral`), Example 1.3 verification (`example13SpiralCurve_shortest_and_gt_koranyiDist`), and non-length-space theorems (`not_isLengthSpace_heisenbergKoranyi`, `not_forall_exists_koranyiELength_eq_koranyiDist`) |
| Umbrella | `Papers/arxiv_2211_04412.lean` | Re-exports all five modules |

See [Formalization Notes](#formalization-notes) for notes on two minor statement discrepancies in `arXiv:2211.04412v1`
(the horizontal coordinate scaling in Example 1.3 and the monotonicity direction of the
right-subinterval length map in Lemma 2.3).
