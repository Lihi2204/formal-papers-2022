# On Carlier's Inequality (`arXiv:2206.14872v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Heinz H. Bauschke, Shambhavi Singh, and Xianfu Wang,
*On Carlier's inequality*, `arXiv:2206.14872v1` (*Journal of Convex Analysis* 30 (2023),
No. 2, 499–514).

## Overview & Verification Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks,
and worked examples across Sections 1–7 of `arXiv:2206.14872v1` on real Hilbert spaces, proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor
boundary discrepancies in Section 6 (Examples 6.1 and 6.2) are documented with compiling
counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2206_14872.lean`](Papers/arxiv_2206_14872/): Umbrella module re-exporting all five
  submodules inside `namespace Papers.arxiv_2206_14872`.
- [`CarlierDuality.lean`](Papers/arxiv_2206_14872/CarlierDuality.lean): Sections 1–4 — the Fenchel–Young gap
  $G_f(x, x^*)$, Fitzpatrick four-point inequalities (Proposition 2.1, Fact 2.2, Corollary 2.3),
  Minty parametrization and inverse-resolvent identities (Lemmas 3.1–3.2), the Carlier bound
  $C_{A,\gamma}(x, x^*)$ (Definition 4.1), Carlier's sharpening of the Fenchel–Young inequality and
  its equality characterization (Theorems 4.2–4.3), operator-inversion and conjugate duality
  $C_{A,\gamma}(x, x^*) = C_{A^{-1},\gamma^{-1}}(x^*, x)$ (Theorem 4.5), and Bregman-divergence
  summability along proximal-gradient iterates (Remark 4.6).
- [`Asymptotics.lean`](Papers/arxiv_2206_14872/Asymptotics.lean): Section 5 — small-step ($\gamma \to 0^+$) and
  large-step ($\gamma \to +\infty$) limits of $C_{A,\gamma}(x, x^*)$ (Theorem 5.1, Corollary 5.2)
  and effective-domain inclusion for $\sup_{\gamma > 0} C_{A,\gamma}$ (Corollary 5.3).
- [`Examples.lean`](Papers/arxiv_2206_14872/Examples.lean): Section 6 — closed-form Carlier bounds, convexity/monotonicity
  regimes, and boundary limits for the subspace normal cone $N_U$ (Example 6.1), the quadratic
  energy $\frac{1}{2}\|\cdot\|^2$ (Example 6.2), the $\pi/2$ rotator on $\mathbb{R}^2$
  (Example 6.3), the negative Burg entropy (Example 6.4), and the negative Boltzmann–Shannon
  entropy via the Lambert $W$ function (Example 6.5, Remark 6.6), together with compiling
  counterexamples for the two Section 6 formalization notes.
- [`CyclicMonotonicity.lean`](Papers/arxiv_2206_14872/CyclicMonotonicity.lean): Section 7 (first half) — $n$-cyclic
  monotonicity, $n$-th order Fitzpatrick functions $F_{A,n}$ and $F_{A,\infty}$, convexity and
  lower semicontinuity, maximal $n$-cyclic monotonicity characterization (Fact 7.1), monotonicity
  in $n$, and the subdifferential identity $\partial F_{A,\infty}(x, x^*) = (x^*, x)$ on
  $\mathrm{gra}\, A$.
- [`HigherOrderCarlier.lean`](Papers/arxiv_2206_14872/HigherOrderCarlier.lean): Section 7 (second half) — cyclic
  telescoping identity (Lemma 7.2), higher-order Carlier inequalities via iterated Minty and
  proximal sequences (Theorem 7.3), infinite-series lower bound
  $\sum_{k=0}^\infty \gamma_k^{-1}\|x - \mathrm{prox}_{\gamma_k f}(x + \gamma_k a_k^*)\|^2 \le
  G_f(x, x^*)$ (Corollary 7.4), decay rate of proximal residuals (Remark 7.5), and closed-form
  series evaluations for $\iota_U$ (Example 7.6) and $\frac{1}{2}\|\cdot\|^2$ (Example 7.7).
- `## Formalization Notes`: Verified mathematical discrepancies in `arXiv:2206.14872v1` and their
  formalized counterexamples and repairs.

## Formalization Notes

The notes below record two minor mathematical discrepancies identified in the compiled LaTeX source
(`main.tex`) of Heinz H. Bauschke, Shambhavi Singh, and Xianfu Wang,
*On Carlier's inequality* (`arXiv:2206.14872v1`), together with their compiling counterexamples
and adjusted formulations in [`Examples.lean`](Papers/arxiv_2206_14872/Examples.lean).

### 1. Example 6.1 (Indicator of a linear subspace): Joint convexity when $U = \{0\}$

- **Compiled location**: `main.tex`, Example 6.1, lines 1333–1334.
- **Statement in source**: For a closed linear subspace $U \subseteq X$, the paper writes that
  $$X \times X \times (0, \infty) \to \mathbb{R} : (x, x^*, \gamma) \mapsto C_{N_U, \gamma}(x, x^*)
  = \frac{1}{\gamma}\|P_{U^\perp} x\|^2 + \gamma\|P_U x^*\|^2$$
  is *not* convex.
- **Note**: When $U = \{0\}$, one has $P_U = 0$ and $P_{U^\perp} = \mathrm{Id}$,
  so $C_{N_{\{0\}}, \gamma}(x, x^*) = \|x\|^2 / \gamma$. As the perspective of the convex function
  $x \mapsto \|x\|^2$, the map $(x, x^*, \gamma) \mapsto \|x\|^2 / \gamma$ is jointly convex on
  $X \times X \times (0, \infty)$ for every Hilbert space $X$ (including $X = \mathbb{R}$). Joint
  convexity fails if and only if $U \ne \{0\}$.
- **Counterexample and formalization**:
  - [`Papers.arxiv_2206_14872.convexOn_carlierBound_convexNormalCone_bot_real`](Papers/arxiv_2206_14872/Examples.lean#L375-L380)
    proves that $(x, x^*, \gamma) \mapsto C_{N_{\{0\}}, \gamma}(x, x^*)$ is jointly convex on
    $\mathbb{R} \times \mathbb{R} \times (0, \infty)$.
  - [`Papers.arxiv_2206_14872.convexOn_carlierBound_convexNormalCone_subspace_iff`](Papers/arxiv_2206_14872/Examples.lean#L356-L371)
    establishes the exact equivalence: $(x, x^*, \gamma) \mapsto C_{N_U, \gamma}(x, x^*)$ is
    jointly convex on $X \times X \times (0, \infty)$ if and only if $U = \{0\}$.

### 2. Example 6.2 (Quadratic energy / identity operator): Missing $-\langle x, x^* \rangle$ term at $\gamma = 1$

- **Compiled location**: `main.tex`, Example 6.2,
  line 1383.
- **Statement in source**: For $f = \frac{1}{2}\|\cdot\|^2$ ($\nabla f = \mathrm{Id}$) and
  $x \ne x^*$, the paper evaluates Carlier's bound at its unique global maximizer $\gamma = 1$ as
  $$C_{\mathrm{Id}, 1}(x, x^*) = \tfrac{1}{4}\|x - x^*\|^2 = F_{\mathrm{Id}}(x, x^*).$$
- **Note**: As computed earlier in the same example (`main.tex`, lines
  1366–1367), $F_{\mathrm{Id}}(x, x^*) = \frac{1}{4}\|x + x^*\|^2$ and
  $F_{\mathrm{Id}}(x, x^*) - \langle x, x^* \rangle = \frac{1}{4}\|x - x^*\|^2$. Consequently,
  $C_{\mathrm{Id}, 1}(x, x^*) = \frac{1}{4}\|x - x^*\|^2$ equals the Fitzpatrick gap
  $F_{\mathrm{Id}}(x, x^*) - \langle x, x^* \rangle$, not $F_{\mathrm{Id}}(x, x^*)$ itself; equality
  with $F_{\mathrm{Id}}(x, x^*)$ holds if and only if $\langle x, x^* \rangle = 0$. For example, on
  $X = \mathbb{R}$ with $x = 1 \ne 2 = x^*$, one has $C_{\mathrm{Id}, 1}(1, 2) = \frac{1}{4} \ne
  \frac{9}{4} = F_{\mathrm{Id}}(1, 2)$.
- **Counterexample and formalization**:
  - [`Papers.arxiv_2206_14872.exists_counterexample_carlierBound_ofFun_id_one_ne_fitzpatrick_real`](Papers/arxiv_2206_14872/Examples.lean#L781-L786)
    verifies $1 \ne 2$ and $C_{\mathrm{Id}, 1}(1, 2) \ne F_{\mathrm{Id}}(1, 2)$ on $\mathbb{R}$.
  - [`Papers.arxiv_2206_14872.coe_carlierBound_ofFun_id_one_eq_fitzpatrick_sub_inner`](Papers/arxiv_2206_14872/Examples.lean#L765-L769)
    proves the corrected identity $C_{\mathrm{Id}, 1}(x, x^*) = F_{\mathrm{Id}}(x, x^*) -
    \langle x, x^* \rangle$ for all $x, x^* \in X$, and
    [`Papers.arxiv_2206_14872.coe_carlierBound_ofFun_id_one_eq_fitzpatrick_iff`](Papers/arxiv_2206_14872/Examples.lean#L772-L778)
    proves $C_{\mathrm{Id}, 1}(x, x^*) = F_{\mathrm{Id}}(x, x^*) \iff \langle x, x^* \rangle = 0$.

## Source & Attribution

- **Title**: On Carlier's inequality
- **Authors / Creators**: Heinz H. Bauschke, Shambhavi Singh, Xianfu Wang
- **Copyright Notice**: Copyright © 2022 Heinz H. Bauschke, Shambhavi Singh, and Xianfu Wang
- **Source**: <https://arxiv.org/abs/2206.14872> (`arXiv:2206.14872v1`; published in
  *Journal of Convex Analysis* 30 (2023), No. 2, 499–514)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adaptation are provided "as is",
  without warranties or conditions of any kind, express or implied, as set forth in Section 5 of
  the Creative Commons Attribution 4.0 International Public License.
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4
  formalization and accompanying documentation adapted from the original preprint, translating the
  mathematical definitions, statements, and proofs into machine-checked Lean 4 code.
- **Non-Endorsement**: No endorsement of this adaptation by the original authors or by Creative
  Commons is implied.
