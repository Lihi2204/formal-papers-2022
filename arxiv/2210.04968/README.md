# The coverage ratio of the frog model on complete graphs (`arXiv:2210.04968v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Gustavo O. de Carvalho and Fábio P. Machado, *The coverage ratio
of the frog model on complete graphs* (`arXiv:2210.04968v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Source & Attribution

- **Title**: *The coverage ratio of the frog model on complete graphs*
- **Author(s)**: Gustavo O. de Carvalho, Fábio P. Machado
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2210.04968 (`arXiv:2210.04968v1`); arXiv math.PR (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Main Theorem & Mathematical Scope

Every theorem, lemma, and equation from the active compiled text
(`CovRatio-Out10.tex`, lines 48–544) is formalized in full generality under standard Lean axioms
(without external unproven hypotheses or axioms beyond Lean's standard kernel axioms):

- **Main Theorem (`Papers.arxiv_2210_04968.teorema_principal`)** — on $n$-vertex complete graphs
  $K_n$ (`Fin n` for $n \ge 1$, root $0$):
  1. **Subcritical & critical phase ($p \le 1/2$, `teorema_principal_part_i`)**: for every
     function $f : \mathbb{N} \to \mathbb{R}$ with $\lim_{n \to \infty} f(n) = +\infty$,
     $$\lim_{n \to \infty} P(V_\infty(K_n) \le f(n)) = 1.$$
     We also prove the paper's stated remark for arbitrary sequences of finite rooted graphs
     `(G_n)` (`tendsto_frogVisitedInfty_le_of_le_half`) and for $f(n) = c \log n$ ($c > 0$,
     `tendsto_frogVisitedInfty_le_mul_log_of_le_half`).
  2. **Supercritical phase ($p > 1/2$, `teorema_principal_part_ii`)**: there exist explicit
     constants $c > 0$ (`supercritKMinusCoeff p`) and $c' \in (0, 1)$
     (`supercritLinearVisitedCoeff p / 2`) such that for all $p \in (1/2, 1]$,
     $$\lim_{n \to \infty} P(V_\infty(K_n) \le c \log n) = \frac{1 - p}{p}, \qquad
       \lim_{n \to \infty} P(V_\infty(K_n) \ge c' n) = \frac{2p - 1}{p}.$$
     The degenerate endpoint $p = 1$ (where every vertex is almost surely visited on any finite
     connected graph, giving limits $0$ and $1$) is proved unconditionally alongside $p \in (1/2, 1)$.

## Source-to-Module Mapping

| Source section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Frog model & $V_\infty$) | `Papers/arxiv_2210_04968/FrogModel.lean` | `frogStepMeasure`, `frogWalkMeasure`, `frogSyncState`, `frogVisitedInfty`, `frogVisitedInfty_eq_card_ae_of_eq_one` |
| Section 2 (Auxiliary process & $A'_k, R, V'_k, V_k, V_\infty$) | `Papers/arxiv_2210_04968/AuxProcess.lean` | `frogAuxMeasure`, `frogAuxState`, `auxOffspring`, `auxPotActive`, `auxExtinctionTime`, `auxActive`, `auxPotVisited`, `auxVisited`, `auxVisitedInfty` |
| Łukasiewicz walk & Galton–Watson hitting | `Papers/arxiv_2210_04968/LukasiewiczHitting.lean` | `walkHitTime`, `walkHitFinite`, `walkActive`, `hasLaw_lampertiProcess`, `measureReal_walkHitFinite`, `measureReal_hitWindow_le` |
| Section 2 (Equivalence, transition laws ) & Section 3 | `Papers/arxiv_2210_04968/EquivalenceAndChernoff.lean` | `binomial_chernoff_lower_tail`, `measureReal_cond_auxPotVisited_auxOffspring_eq`, `identDistrib_frogVisitedInfty_auxVisitedInfty` |
| Section 3.1 (Subcritical phase $p \le 1/2$, Part (i)) | `Papers/arxiv_2210_04968/Subcritical.lean` | `subcritPlusOffspring`, `subcritBinaryMeasure`, `auxVisitedInfty_le_subcritPlusVisitedInfty`, `tendsto_frogVisitedInfty_le_of_le_half`, `teorema_principal_part_i` |
| Section 3.2 (Supercritical parameters & monotone coupling) | `Papers/arxiv_2210_04968/SupercriticalCoupling.lean` | `supercritKMinus`, `supercritKPlus`, `supercritSlope`, `coupledOffspringStep`, `coupledX`, `coupledXPlus`, `coupledThreshX`, `identDistrib_coupledX_auxOffspring` |
| Section 3.2(a)–(c) (Chernoff window, $R < k_-$ bound, branching sandwich) | `Papers/arxiv_2210_04968/Supercritical.lean` | `measureReal_auxPotActive_le_exp`, `tendsto_auxExtinctionTime_mem_Icc_zero`, `cond_auxVisitedInfty_le_kMinus_eq_one`, `tendsto_cond_auxVisitedInfty_le_kMinus`, `tendsto_auxPotVisited_floor_kPlus_le_zero`, `tendsto_auxExtinctionTime_lt_kMinus` |
| Section 3.2(b)–(c) ($R > k_+$ limits) & Theorem 1.2 | `Papers/arxiv_2210_04968/SupercriticalLimits.lean` | `tendsto_auxExtinctionTime_gt_kPlus`, `tendsto_cond_auxVisitedInfty_ge_linear_of_gt_half`, `tendsto_frogVisitedInfty_le_mul_log_of_gt_half`, `tendsto_frogVisitedInfty_ge_mul_card_of_gt_half`, `teorema_principal_part_ii`, `teorema_principal` |
| Top-level re-export | `Papers/arxiv_2210_04968.lean` | Exports all submodules above |
