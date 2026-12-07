# Goal-Oriented Adaptive Finite Element Multilevel Monte Carlo with Convergence Rates (`arXiv:2206.10314`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Goal-Oriented Adaptive Finite Element Multilevel Monte Carlo with Convergence Rates*
- **Author(s)**: Joakim Beck, Yang Liu, Erik von Schwerin, Raúl Tempone
- **Copyright**: Copyright © 2022 Joakim Beck, Yang Liu, Erik von Schwerin, Raúl Tempone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.10314 (`arXiv:2206.10314v2`); DOI: https://doi.org/10.1016/j.cma.2022.115582; Elsevier Mathematics Journals (Rank #180)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization proves all mathematical results of Beck, Liu, von Schwerin, and Tempone
(`arXiv:2206.10314`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no megatheorems and no unproved external hypotheses:

- **Section 2 (`theory_MLMC_adaptive.tex`)**: Assumption 1 (well-posedness of the stochastic
  elliptic BVP, with non-vacuity witness on Example 0), MLMC telescoping and optimal sample
  allocation bridged to `PaperLib.Probability.MonteCarlo.Multilevel.{Basic,Allocation}`,
  Assumption 2 and base-$\kappa$ Giles complexity, **Theorem 1** (MLMC complexity with variable
  level 0, in both level-0-replacement and level-dropping forms plus a full probability-space
  instantiation on `ProbabilityTheory.randomMLMCEstimator`), and **Remark 1** (deterministic FEM
  MLMC vs. MC complexity).
- **Section 3.1 & Appendix B (`adaptiveMLMC.tex`, `opt_app_MLMC_adaptive.tex`)**: Euler–Lagrange
  stationarity and global optimality (via weighted AM–GM) of all four single-level mesh strategies
  (stochastic adaptive, stochastic uniform, deterministic adaptive, deterministic uniform), exact
  work and samplewise error formulas, the four-inequality Jensen quasi-norm hierarchy
  (`eq:norm_relations`), constant-density equality, singularity separation ($L^{d/(p+d)}$ finite
  with $L^1$ divergent), and the stochastic scaling factor.
- **Section 3.2, Section 3.3, Appendix A & Appendix C (`adaptiveMLMC.tex`,
  `App_proof_corollary.tex`, `algos_MLMC_adaptive.tex`, `implementation.tex`)**: Multilevel
  hierarchy variance/work rates and Assumption 2 verification, exact derivation of $K_3$ in cases
  (i) and (ii), algebraic identity Eq. (C.1), **Corollary 1** (Adaptive MLMC complexity across
  $d < 2p$, $d = 2p$, and $d > 2p$, for both real and integer deepest levels), **Remark 2** sharp
  integer-level $\liminf$/$\limsup$ bounds, **Remark 3** slowly vanishing $\mathrm{TOL}_0$,
  **Remark 4** variance upper bound in $C$, **Remark 5** unique $\mathrm{TOL}_0$ minimizer of $K_4$
  for $d < 2p$, **Remark 6** ($d = 3, 4$ needle-problem rates), and discrete error-indicator /
  regularized-density / stochastic-acceptance properties.

Five minor typographical or algebraic discrepancies in the compiled source (Remark 1 work exponent,
Remark 2 ceiling exponent for $d > 2p$, Appendix C spurious $\mathrm{TOL}_0^{-d/p}$ factor for
$d = 2p$, Appendix C ceiling-term negligibility for $d > 2p$, and Remark 4 factor $2(C^2 + 1)$)
are documented with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes). Section 4
(`numex_MLMC_adaptive.tex`, `implementation.tex`) and Section 5 (`concl_MLMC_adaptive.tex`) consist
primarily of `C++`/`deal.II`/`UMFPACK`/PAPI numerical experiments, plots, and discussion, with their
mathematical definitions (Example 0 domain/data, regularized error density Eq. (36), and cell error
indicators Eqs. (A.1)–(A.5)) included in the formalization.

## Module Map

- [`Papers/arxiv_2206_10314.lean`](Papers/arxiv_2206_10314/) — Umbrella module re-exporting the
  paper formalization.
- [`Papers/arxiv_2206_10314/Defs.lean`](Papers/arxiv_2206_10314/Defs.lean) — Shared definitions, Assumptions 1 and 2,
  MLMC allocation and complexity functionals, mesh work/bias models, quasi-norms, hierarchy
  constants, and discrete adaptive error indicators.
- [`Papers/arxiv_2206_10314/VariableLevelZero.lean`](Papers/arxiv_2206_10314/VariableLevelZero.lean) — Section 2 MLMC
  telescoping/allocation bridge, base-$\kappa$ Giles complexity, Theorem 1 (variable level 0),
  Remark 1, and Remark 3.
- [`Papers/arxiv_2206_10314/MeshOptimization.lean`](Papers/arxiv_2206_10314/MeshOptimization.lean) — Section 3.1 and
  Appendix B variational mesh optimizations, global optimality, Jensen quasi-norm hierarchy,
  constant-density equality, singularity separation, and stochastic scaling factor.
- [`Papers/arxiv_2206_10314/AdaptiveComplexity.lean`](Papers/arxiv_2206_10314/AdaptiveComplexity.lean) — Section 3.2,
  Section 3.3, Appendix A, and Appendix C multilevel hierarchy rates, Corollary 1, Remark 2 sharp
  bounds, Remarks 4–6, discrete error indicators, stochastic acceptance, and errata counterexamples.
- [Formalization Notes](#formalization-notes) — Formal errata log with counterexample and
  repaired theorem references.

## Formalization Notes

This file records minor mathematical discrepancies identified in the compiled LaTeX source of
Joakim Beck, Yang Liu, Erik von Schwerin, and Raúl Tempone, *Goal-Oriented Adaptive Finite Element
Multilevel Monte Carlo with Convergence Rates* (`arXiv:2206.10314`, DOI
`10.1016/j.cma.2022.115582`). Each item is paired with a formal counterexample and its sharp
repaired statement in Lean 4 under standard Lean axioms.

1. **Remark 2 (`rem:integer_L`, `adaptiveMLMC.tex:445-448`) and Appendix C
   (`App_proof_corollary.tex:118-124`) — Missing square on the ceiling rounding factor for
   $d > 2p$**:
   - *Source statement*: For $d > 2p$ and integer $L = \lceil L^* \rceil$, the paper states
     $\limsup_{\mathrm{TOL} \to 0^+} W_{\mathrm{MLMC}} / \mathrm{TOL}^{-d/p} \le
     K C^{1 - d/(2p)}$.
   - *Discrepancy*: Since $T(L)$ squares the geometric sum $S(L) \asymp C^{(1 - d/(2p)) L}$ and
     $L \in [L^*, L^* + 1)$ with $C \in (0, 1)$ and $1 - d/(2p) < 0$, the ratio
     $(C^{(1 - d/(2p)) L} / C^{(1 - d/(2p)) L^*})^2$ approaches $(C^{1 - d/(2p)})^2 = C^{2 - d/p}$,
     which is strictly larger than $C^{1 - d/(2p)}$.
   - *Formalization*: Disproved under all standing hypotheses in
     `Papers.arxiv_2206_10314.erratum_remark2_limsup_counterexample`. The sharp repaired bounds
     $[K, K C^{2 - d/p}]$ and subsequence attainment of both endpoints are proved in
     `Papers.arxiv_2206_10314.remark2_int_eventually_bounds`,
     `Papers.arxiv_2206_10314.remark2_int_subseq_lower`, and
     `Papers.arxiv_2206_10314.remark2_int_subseq_upper`.

2. **Appendix C (`App_proof_corollary.tex:89-91`) — Spurious $\mathrm{TOL}_0^{-d/p}$ factor in the
   $d = 2p$ limit display**:
   - *Source statement*: In the proof of Corollary 1 for $d = 2p$, the displayed limit reads
     $W_{\mathrm{MLMC}} / (\mathrm{TOL}^{-2} \log(\mathrm{TOL}^{-1})^2) \to
     K_3 K_5 \mathrm{TOL}_0^{-d/p} (\log C)^{-2}$.
   - *Discrepancy*: In Eq. (C.1), $T(L) = \mathrm{TOL}_0^{-d/p}(\text{const} + \mathrm{TOL}_0 L)^2$;
     when $d = 2p$, the factors $\mathrm{TOL}_0^{-d/p} = \mathrm{TOL}_0^{-2}$ and $\mathrm{TOL}_0^2$
     cancel identically, giving the $\mathrm{TOL}_0$-independent limit $K_3 K_5 (\log C)^{-2}$
     stated in Corollary 1 (`adaptiveMLMC.tex:418`) and Remark 5 (`adaptiveMLMC.tex:488`).
   - *Formalization*: Disproved for every $\mathrm{TOL}_0 \neq 1$ in
     `Papers.arxiv_2206_10314.erratum_appC_d_eq_2p_factor`. The exact limit matching Corollary 1
     is proved in `Papers.arxiv_2206_10314.cor_amlmc_complexity_eq` and
     `Papers.arxiv_2206_10314.cor_amlmc_complexity_int_eq`.

3. **Appendix C (`App_proof_corollary.tex:8-10`) — Non-negligibility of the discrete ceiling work
   term $\sum_{\ell=0}^L W_\ell$ when $d > 2p$**:
   - *Source statement*: The opening paragraph of Appendix C states that because Assumption 2 holds
     with $\kappa = C^{-1}$, $\gamma = d/p$, $q_s = 2$, and $q_w = 1$, the second term
     $\sum_{\ell=0}^L W_\ell$ of Eq. (11) is asymptotically negligible as $\mathrm{TOL} \to 0$.
   - *Discrepancy*: While $\sum_{\ell=0}^L W_\ell$ is indeed $o(W_{\mathrm{MLMC}})$ for $d \le 2p$
     (`Papers.arxiv_2206_10314.ceiling_term_negligible_of_le_two_mul`), when $d > 2p$ we have
     $q_w = 1 = q_s/2$ and $\gamma = d/p > 2$, so $\sum_{\ell=0}^L W_\ell = \Theta(\mathrm{TOL}^{-d/p})$
     has the same asymptotic order as the leading continuous-sample term. (Corollary 1 itself is
     unaffected, since `adaptiveMLMC.tex:376-378` evaluates the continuous-sample work model
     Eq. (7) with $M_\ell$ from Eq. (10).)
   - *Formalization*: Strictly positive asymptotic lower bound and failure to vanish proved in
     `Papers.arxiv_2206_10314.erratum_appC_ceiling_term_not_negligible`.

4. **Remark 4 (`rem:tolsep`, `adaptiveMLMC.tex:479-484`) — Variance bound factor $2(C^2 + 1)$ vs.
   $2(C^{-2} + 1)$**:
   - *Source statement*: Using $\mathrm{Var}[Q_\ell - Q_{\ell-1}] \le 2\mathrm{Var}[Q - Q_\ell] +
     2\mathrm{Var}[Q - Q_{\ell-1}]$, the paper states that this replaces $(C^{-1} - 1)$ by
     $2(C^2 + 1)$.
   - *Discrepancy*: Since $\mathrm{TOL}_{\ell-1} = C^{-1} \mathrm{TOL}_\ell$, the bound yields
     $2(1 + C^{-2}) \mathrm{TOL}_\ell^2 \mathrm{Var}[K_1]$, replacing $(C^{-1} - 1)^2$ by
     $2(C^{-2} + 1)$ (equivalently replacing $C^{-1} - 1$ by $\sqrt{2(C^{-2} + 1)}$). For
     $C \in (0, 1)$ such as the paper's $C = 1/4$, $(C^{-1} - 1)^2 = 9$ exceeds both
     $2(C^2 + 1) = 17/8$ and $(2(C^2 + 1))^2 = 289/64$.
   - *Formalization*: Counterexample at $C = 1/4$ proved in
     `Papers.arxiv_2206_10314.erratum_remark4_factor_counterexample`; the general inequality and
     repaired bound are proved in `Papers.arxiv_2206_10314.variance_sub_le_two_mul_add` and
     `Papers.arxiv_2206_10314.remark4_repaired_variance_bound`.

5. **Remark 1 (`theory_MLMC_adaptive.tex:373`) — Typo `h{-(d+\gamma)}` for deterministic FEM
   sample work**:
   - *Source statement*: Line 373 writes an average cost per sample of order `h{-(d+\gamma)}`
     (missing `^` and with exponent $-(d + \gamma)$) with $1 \le \gamma \le 3$, before deriving
     $W_{\mathrm{MLMC}} \propto \mathrm{TOL}^{-\max(2, d\gamma/2)} (\log \mathrm{TOL})^{2\chi}$
     ($\chi = 1 \iff d\gamma = 4$) and $W_{\mathrm{MC}} \propto \mathrm{TOL}^{-(2 + d\gamma/2)}$.
   - *Discrepancy*: The stated complexity formulas correspond to solver cost
     $N^\gamma \propto (h^{-d})^\gamma = h^{-d\gamma}$, not $h^{-(d + \gamma)}$ (for instance, at
     $d = 2, \gamma = 3$, exponent $d + \gamma = 5$ gives MLMC exponent $5/2 \neq 3 = d\gamma/2$).
   - *Formalization*: Discrepancy proved in
     `Papers.arxiv_2206_10314.remark1_work_exponent_typo_counterexample`; repaired complexity
     formula and MC comparison proved in
     `Papers.arxiv_2206_10314.remark1_deterministic_fem_complexity`.
