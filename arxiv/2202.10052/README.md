# Formalization of `arXiv:2202.10052v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *Global convergence and acceleration of projection methods for feasibility problems
  involving union convex sets*
- **Authors**: Jan Harold Alcantara, Ching-pei Lee
- **Source**: `arXiv:2202.10052v4` (2022-02-21)

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, examples, remarks, and
algorithmic specifications in Sections 3–6 and Appendices A–B of `arXiv:2202.10052v4`
(`pm-lcp.tex`) are formalized in `Papers/arxiv_2202_10052/` and
proved under standard Lean axioms, with four minor source discrepancies documented with compiling
counterexamples and sharp repaired statements under `## Formalization Notes` below. Section 7
(`Numerical experiments`, `pm-lcp.tex`, lines 5052–5567) reports empirical computational benchmarks
and plots and contains no mathematical theorems.

## Formalization Notes

Four minor technical omissions or typographical discrepancies in the compiled source
(`arXiv:2202.10052v4`, `pm-lcp.tex`) are accompanied by formal
counterexamples and sharp repaired statements under standard Lean axioms:

1. **Closed effective domain in Definition 4.1 and Theorem 4.2 (`pm-lcp.tex:1609-1737`, `arXiv:2202.10052v4`)**:
   Definition 4.1 requires $V : \mathbb{E} \to \mathbb{R} \cup \{+\infty\}$
   to be continuous on its effective domain $\mathrm{dom}(V) = \{w \in \mathbb{E} \mid V(w) < +\infty\}$,
   without explicitly assuming that $\mathrm{dom}(V)$ is closed (or equivalently that $V$ is lower
   semicontinuous on $\mathbb{E}$). In the proof of Theorem 4.2 (lines
   1727–1731), applying continuity of $V$ at an accumulation point $w^*$ requires
   $w^* \in \mathrm{dom}(V)$. Without closedness of $\mathrm{dom}(V)$, iterates in $\mathrm{dom}(V)$
   can accumulate at a boundary point $w^* \notin \mathrm{dom}(V)$ with $w^* \notin \mathrm{Fix}(T)$,
   as witnessed on $\mathbb{R}^2$ by
   `Papers.arxiv_2202_10052.exists_counterexample_thm_global_acce_without_closed_dom`.
   Adding `IsClosed {x | V x ≠ ⊤}` (or assuming $V(w^*) \ne +\infty$ at the cluster point $w^*$)
   repairs Theorems 4.2 and 4.4 in
   `Papers.arxiv_2202_10052.accelFixedPtSeq_cluster_mem_fixedPoints_of_isClosed_dom`,
   `Papers.arxiv_2202_10052.fixedPtSeq_cluster_mem_fixedPoints_of_isClosed_dom`,
   `Papers.arxiv_2202_10052.accelFixedPtSeq_cluster_mem_fixedPoints_of_ne_top`, and
   `Papers.arxiv_2202_10052.tendsto_fullSequence_of_isCalmAtWithin`. (In all optimization
   applications of Sections 5 and 6, $\mathrm{dom}(V) = \bigcup_j \mathrm{dom}(g_j)$ is a finite
   union of closed sets and therefore closed.)

2. **Closedness of active sets $D_j(g)$ in Remark 5.3(b) (`pm-lcp.tex:2282-2295`, `arXiv:2202.10052v4`)**:
   While $D_i(f)$ and $D_m(h)$ are unconditionally closed under Assumption 5.2,
   the active set $D_j(g) = \{w \in \mathrm{dom}(g) \mid g(w) = g_j(w)\}$ need not be closed when
   pieces $g_j$ have distinct closed domains—for instance on $\mathbb{R}$ with $g_0 \equiv 1$ and
   $g_1 = \delta_{[0,\infty)}$, giving $D_0(g) = (-\infty, 0)$, as witnessed by
   `Papers.arxiv_2202_10052.not_isClosed_activeMinSet_g_witness`. Closedness of $D_j(g)$ holds
   when all components $g_j$ share a common effective domain
   (`Papers.arxiv_2202_10052.IsMinConvexAssump.isClosed_activeMinSet_g_of_common_dom` and
   `Papers.arxiv_2202_10052.isClosed_activeTripleDom_of_common_dom`), while the Moreau-envelope
   active sets $D_j(M_g^\lambda)$ are unconditionally closed and all convergence theorems of
   Sections 5.1–5.2 hold without any common-domain hypothesis.

3. **Typographical omission of inverse on $Q = (A A^\top)^{-1}$ in Theorem 6.3 (`pm-lcp.tex:4059`, `arXiv:2202.10052v4`)**:
   The statement of Theorem 6.3 (inherited by Theorem 6.4 at line 4160) prints
   $Q \in \{(A A^\top), \mathrm{Id}\}$ instead of $Q \in \{(A A^\top)^{-1}, \mathrm{Id}\}$,
   whereas (6.4) and (6.8) (lines 3903–3940), the proof at line 4095, and Theorem 6.7 (line
   4380) use $Q = (A A^\top)^{-1}$. For literal $Q = A A^\top$ with $L_Q = \|A\|^2$, taking
   $A = [2] \in \mathbb{R}^{1 \times 1}$, $b = 0$, $s = 1$, $Q = [4]$, and $\lambda = 1/5 < 1/L_Q = 1/4$
   satisfies all standing hypotheses while PDMC diverges as $(-5/3)^k$ and FB/PS diverge as
   $(-11/5)^k$, as witnessed by `Papers.arxiv_2202_10052.exists_counterexample_safp_pdmc_literal_AAt`.
   The repaired theorems `Papers.arxiv_2202_10052.safp_global_pdmc_and_fb` and
   `Papers.arxiv_2202_10052.safp_global_ps_qLinear` establish global convergence for
   $Q \in \{(A A^\top)^{-1}, \mathrm{Id}\}$.

4. **Properness and lower semicontinuity of $g$ in Corollary 5.6 (`pm-lcp.tex:2607-2613`, `arXiv:2202.10052v4`)**:
   Corollary 5.6 states that under Assumption 5.2(a), (b), (d), and (e) together with convexity of
   $g$, the conclusions of Theorem 5.4 hold for $\lambda = 1/L$, omitting Assumption 5.2(c).
   Properness (`TauCeti.IsProper`) and lower semicontinuity (`LowerSemicontinuous`) of $g$ remain
   indispensable—without properness ($g \equiv +\infty$) orbits can be unbounded
   (`Papers.arxiv_2202_10052.exists_counterexample_cor_pdmc_g_convex_without_isProper`), and
   without lower semicontinuity ($g = \delta_{(0,\infty)}$) iterates can accumulate at a boundary
   point outside $\mathrm{Fix}(T)$
   (`Papers.arxiv_2202_10052.exists_counterexample_cor_pdmc_g_convex_without_lsc`). Under
   Assumption 5.2(a), (b), (d), and (e) (`Papers.arxiv_2202_10052.IsMinConvexBaseAssump`)
   together with properness, lower semicontinuity, and convexity of $g$,
   `Papers.arxiv_2202_10052.bounded_and_cluster_mem_fixedPoints_of_pdmcOp_of_convex`
   establishes global subsequential convergence for all $\lambda \in (0, 1/L]$ without
   Assumption 5.2(c), covering proper lower semicontinuous convex regularizers with non-closed
   effective domains such as $g(x) = -\log x$ on $(0, \infty)$
   (`Papers.arxiv_2202_10052.corPdmcGConvexWitness_log`).

## Module Map

### Paper Modules (`namespace Papers.arxiv_2202_10052`)

- `Papers/arxiv_2202_10052.lean`: Umbrella export for all paper modules.
- `Papers/arxiv_2202_10052/FixedPoint.lean`: Preliminaries on upper semicontinuity, union upper
  semicontinuity, Moreau envelopes of finite minima, Lyapunov functions, accelerated fixed-point
  convergence, full-sequence convergence under calmness, component identification, and
  counterexamples (Sections 3 and 4; Remark 3.1, Definition 3.2, Lemma 3.3, Definition 4.1,
  Algorithm 1, Theorems 4.2 and 4.4, Examples 4.3 and 4.7, Lemma 4.5, Remark 4.6).
- `Papers/arxiv_2202_10052/PdmcDefs.lean`: Min-$\rho$-convex optimization setup, Assumption 5.2,
  Remark 5.3, PDMC/FB/PS operators, union upper semicontinuity decomposition, Lyapunov descent,
  and global subsequential convergence (Section 5, Section 5.1; Definition 5.1, Assumption 5.2,
  Remark 5.3, Theorem 5.4, Corollary 5.6).
- `Papers/arxiv_2202_10052/PdmcWitnesses.lean`: Structural sharpness and counterexample witnesses
  for Section 5, covering non-closed active sets $D_j(g)$ (Remark 5.3(b)), boundary sharpness at
  $\lambda = 1/L$ (Remark 5.5), and the proper/lower-semicontinuous convex-$g$ generality witness
  and counterexamples (Corollary 5.6).
- `Papers/arxiv_2202_10052/PdmcGlobal.lean`: Full-sequence global convergence of PDMC, FB, and PS
  and local $Q$-linear convergence of PS onto unions of closed convex sets (Section 5.2;
  Theorem 5.7, Remark 5.8, Proposition 5.9).
- `Papers/arxiv_2202_10052/FeasibilityProjection.lean`: Applications to union-convex feasibility
  via MAveP, MARP, and relaxed/classical MAP (Section 5.3), together with the motivating
  two-axis geometry (Example 5.15 and Figure 1).
- `Papers/arxiv_2202_10052/Criticality.lean`: Inclusions between local minima, PDMC fixed points,
  and limiting-subdifferential critical points, nondegenerate PS fixed points, and the
  distinguishing 2D example (Section 5.4; Theorems 5.10 and 5.11, Remark 5.12, Proposition 5.13,
  Example 5.14).
- `Papers/arxiv_2202_10052/Acceleration.lean`: Component-aware extrapolated PDMC (Algorithm 2) and
  PDMC+ component identification (Algorithm 3), with global subsequential convergence and active
  triple identification (Section 5.5).
- `Papers/arxiv_2202_10052/AffineFeasibility.lean`: Unified quadratic affine-union-convex
  feasibility formulations ($Q \in \{(A A^\top)^{-1}, I\}$), Moore–Penrose projection, Lipschitz
  gradient constants, and global convergence under coercivity (Section 6, Remark 6.1).
- `Papers/arxiv_2202_10052/SparseAffineFeasibility.lean`: Submatrix rank lemma and global
  convergence (including local $Q$-linear convergence of PS) for the sparse affine feasibility
  problem under lower scaled restricted isometry conditions (Section 6.1; Lemma 6.2,
  Theorems 6.3 and 6.4).
- `Papers/arxiv_2202_10052/LcpNondegenerate.lean`: Feasibility reformulation of the linear
  complementarity problem, complementarity cone decomposition and projection, nondegenerate
  matrices, lower-bound property, and global convergence of PDMC/FB/PS (Section 6.2.1;
  Definition 6.5, Lemma 6.6, Theorem 6.7).
- `Papers/arxiv_2202_10052/LcpPMatrix.lean`: $P$-matrix LCP fixed-point characterization,
  component identification and reduced linear systems, strict Lyapunov descent of $f_Q$ for PS
  (including full stepsize $\lambda = 1/L_Q$), and global $Q$-linear convergence of PS and
  classical MAP, together with joint non-vacuity witnesses for Theorem 6.12 and Proposition A.3
  (Section 6.2.1–6.2.2, Appendices A and B; Definition 6.8, Theorems 6.9, 6.12, and 6.13,
  Corollary 6.10, Remark 6.11, Lemmas A.1, A.4, and A.5, Definition A.2, Proposition A.3).

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Optimization/VariationalAnalysis/UnionUsc.lean`: Upper semicontinuous and union
  upper semicontinuous set-valued operators, calmness, pointwise Lipschitz continuity, and
  active-index stability.
- `PaperLib/Optimization/VariationalAnalysis/LyapunovIteration.lean`: Lyapunov functions,
  fixed-point and extrapolated fixed-point iterations, subsequential and full-sequence
  convergence, and component identification.
- `PaperLib/Optimization/VariationalAnalysis/RhoConvexProx.lean`: $\rho$-convex functions,
  Moreau envelopes, proximal mappings, single-valuedness and $(1 + \rho\lambda)^{-1}$-Lipschitz
  continuity for $\lambda \in (0, \bar{\lambda})$.
- `PaperLib/Optimization/VariationalAnalysis/MinConvexProx.lean`: Finite-minimum
  min-$\rho$-convex functions, Moreau-envelope and proximal-mapping decompositions, and
  metric-projection specialization.

## Source & Attribution

- **Title**: *Global convergence and acceleration of projection methods for feasibility problems
  involving union convex sets*
- **Author(s)**: Jan Harold Alcantara, Ching-pei Lee
- **Copyright**: Copyright © 2022 Jan Harold Alcantara, Ching-pei Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.10052 (`arXiv:2202.10052v4`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement or
  affiliation with the original authors or copyright holders is implied.
