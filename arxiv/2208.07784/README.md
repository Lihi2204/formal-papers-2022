# Restriction Estimates for the Flat Disks over Finite Fields (`arXiv:2208.07784v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source of Doowon Koh, *Restriction estimates for the flat disks over finite fields* (`arXiv:2208.07784v2`, DOI `10.1016/j.jmaa.2022.126714`) during formalization in Lean 4.

### 1. Even-Dimension Sign/Branch Error on $\Omega_4$ in Proposition 3.1

- **Compiled Location**: `arXiv:2208.07784v2`, Section 3 (`main.tex`, Proposition 3.1, lines 379–387, and its proof, lines 422–425).
- **Statement in Paper**: For all integers $d \ge 2$ and all $m \in \Omega_4$, the proposition writes
  $$(d\sigma)^\vee(m) = q^{\frac{1 - d}{2}} \eta(m_d)^{d - 1} \eta(-1)^{(d - 1)/2} \chi\!\left(\frac{m_1^2 + \cdots + m_{d - 1}^2}{-4 m_d}\right),$$
  deducing this in line 424 from $\mathcal{G}^{d - 1} = (\mathcal{G}^2)^{(d - 1)/2} = (\eta(-1) q)^{(d - 1)/2}$.
- **Mathematical Issue**: When $d$ is even, $(d - 1)/2$ is a half-integer rather than an integer, and when $q \equiv 3 \pmod{4}$ ($\eta(-1) = -1$), the standard Gauss sum $\mathcal{G}(\eta, \chi)$ equals $\pm i \sqrt{q}$ with a sign that depends on the extension degree $[F : \mathbb{F}_p]$ (by the Davenport–Hasse theorem, $\mathcal{G}_{\mathbb{F}_{p^r}} = -(-\mathcal{G}_{\mathbb{F}_p})^r$). Consequently, for $F = \mathbb{F}_p$ ($r = 1$) vs. $F = \mathbb{F}_{p^3}$ ($r = 3$) with $p \equiv 3 \pmod{4}$, both fields satisfy $\mathrm{char}\,F = p \ne 2$, $q \equiv 3 \pmod{4}$, and $\eta(-1) = -1$, yet $\mathcal{G}(\eta, \chi)$—and hence $(d\sigma)^\vee(m)$ on $\Omega_4$ in even dimensions $d$—has opposite imaginary signs on the two fields. No choice of branch of $\eta(-1)^{(d - 1)/2}$ depending solely on $q \bmod 4$ can agree with $(d\sigma)^\vee(m)$ in even dimensions.
- **Formal Counterexample (`Papers/arxiv_2208_07784/SurfaceFourier.lean`)**:
  `Papers.arxiv_2208_07784.erratum_promain_omega4_even_dim_counterexample` verifies the following concrete counterexample for $d = 2$ and $m = (0, 1, 0, 0) \in \Omega_4$:
  - Over $F = \mathbb{F}_3$ (`ZMod 3`): $\mathrm{char}\,\mathbb{F}_3 = 3 \ne 2$, $|\mathbb{F}_3| \equiv 3 \pmod{4}$, $\eta(-1) = -1$, and
    $$(d\sigma_{\mathbb{F}_3})^\vee(m) = \frac{1}{3} i \sqrt{3}, \qquad \mathrm{Im}\,(d\sigma_{\mathbb{F}_3})^\vee(m) > 0.$$
  - Over $F = \mathbb{F}_{27}$ (`F27` $\cong \mathbb{F}_3[\alpha]/(\alpha^3 - \alpha + 1)$): $\mathrm{char}\,\mathbb{F}_{27} = 3 \ne 2$, $|\mathbb{F}_{27}| \equiv 3 \pmod{4}$, $\eta(-1) = -1$, and
    $$(d\sigma_{\mathbb{F}_{27}})^\vee(m) = -\frac{1}{27} i \sqrt{27}, \qquad \mathrm{Im}\,(d\sigma_{\mathbb{F}_{27}})^\vee(m) < 0.$$
- **Verified Repair**:
  1. **General formula for all $d \ge 1$ (`flatDisk_surfaceFourier_omega4`)**: Keep the factor $\mathcal{G}(\eta, e)^{d - 1}$ unreduced:
     $$(d\sigma)^\vee(m) = q^{1 - d}\,\eta(m_d)^{d - 1}\,\mathcal{G}(\eta, e)^{d - 1}\,e\!\left(-\frac{\alpha' \cdot \alpha'}{4 m_d}\right).$$
  2. **Odd dimensions (`flatDisk_surfaceFourier_omega4_odd`)**: When $d$ is odd ($d - 1 = 2k$), $(\mathcal{G}(\eta, e)^2)^k = (\eta(-1) q)^k$, so the paper's formula holds verbatim.
  3. **Modulus identity (`norm_flatDisk_surfaceFourier_omega4`)**: Since $|\mathcal{G}(\eta, e)| = \sqrt{q}$, $|(d\sigma)^\vee(m)| = q^{(1 - d)/2}$ holds for all $d \ge 1$ (even and odd), so all downstream $L^2$ restriction proofs in Section 4 (Theorem 4.1 and Theorem 1.3) are completely unaffected.

## Source & Attribution

- **Title**: *Restriction estimates for the flat disks over finite fields*
- **Author(s)**: Doowon Koh
- **Copyright**: Copyright © 2023 Doowon Koh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07784 (`arXiv:2208.07784`); DOI: https://doi.org/10.1016/j.jmaa.2022.126714; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Doowon Koh, *Restriction estimates for the flat disks over finite fields* (`arXiv:2208.07784v2`, *J. Math. Anal. Appl.* 2023), built on shared carriers in `Mathlib`, `TauCeti`, and `PaperLib/Analysis/FiniteFieldRestriction/`. Every paper-level declaration lives inside `namespace Papers.arxiv_2208_07784`.

Standing assumptions across the paper are a finite field $F$ of odd characteristic (`ringChar F ≠ 2`), ambient dimension $n = 2d$ with $d \ge 2$, and positive integers $\ell \ge 1$ in the congruence cases $d = 4\ell + 1$ and $d = 4\ell + 3$.

## Module Map

| Module | Lines | Source Coverage |
| --- | ---: | --- |
| [`Papers/arxiv_2208_07784.lean`](Papers/arxiv_2208_07784/) | 94 | Umbrella re-export of all six submodules |
| [`Defs.lean`](Papers/arxiv_2208_07784/Defs.lean) | 671 | Sec. 1, Notation, Sec. 2.2: $\mathcal{F} \subset F^{2d}$, `flatDiskCoordEquiv`, $d\sigma$, $R^*_{\mathcal{F}}$, $R_{\mathcal{F}}$, duality, $\chi$, $\eta$, $\mathcal{G}$, orthogonality, Lemma 2.6, (2.1) |
| [`NecessaryConditions.lean`](Papers/arxiv_2208_07784/NecessaryConditions.lean) | 605 | Sec. 1 & 2.1: Remark 1.1, Lemma 1.2, (1.4), Lemma 2.1, Lemma 2.2 ($H \subset \mathcal{F}$), Conjecture 2.3, diagonal endpoint reduction |
| [`SurfaceFourier.lean`](Papers/arxiv_2208_07784/SurfaceFourier.lean) | 1,353 | Sec. 3 & L160–163: partition $\Omega_0, \dots, \Omega_5$, Proposition 3.1 (all $d \ge 1$, odd $d$, moduli), suboptimal Stein–Tomas comparison, $\mathbb{F}_3$ vs $\mathbb{F}_{27}$ counterexample |
| [`KakeyaTransference.lean`](Papers/arxiv_2208_07784/KakeyaTransference.lean) | 1,198 | Sec. 2.3 & 5: Kakeya operator, Theorem 2.7, full proof of Theorem 2.8 ($2 \le p, r \le \infty$), Proposition 5.1 ((5.1)) |
| [`SharpL2Restriction.lean`](Papers/arxiv_2208_07784/SharpL2Restriction.lean) | 1,461 | Sec. 4, Theorem 1.3, Remark 2.4: Plancherel, discrete Young, Riesz–Thorin (Theorem 4.2), $RR^*$ decomposition, $\widehat{K_j}$ bounds ($j = 2, 5, 4$), Theorem 4.1, Theorem 1.3 (constant $3$), endpoint sharpness |
| [`BeyondL2Estimates.lean`](Papers/arxiv_2208_07784/BeyondL2Estimates.lean) | 1,452 | Sec. 1 & 5: Theorem 5.2, Theorem 1.5, Theorem 5.4, Theorem 1.6, `flatDiskConjecture_dim_two`, $d = 3$ interpolated improvement, Remark 5.3 & odd-$d$ sharpness |

## Conditional Hypotheses

- Conjecture 2.3 (`FlatDiskConjecture`) is formalized as a universe-polymorphic `Prop` definition in `PaperLib` and re-exported in `NecessaryConditions.lean`; it remains open for $d \ge 3$ and is proved unconditionally under standard Lean axioms for $d = 2$ (`flatDiskConjecture_dim_two`).

## Verification Commands

Verified on the final frozen `HEAD` commit via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2208_07784`
- `lake exe axioms --module Papers.arxiv_2208_07784`
