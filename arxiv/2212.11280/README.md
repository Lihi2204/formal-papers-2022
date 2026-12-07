# Formalization of `arXiv:2212.11280v1`: Subharmonic Solutions for Predator-Prey Models with Degenerate Weights

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Subharmonic solutions for a class of predator-prey models with degenerate weights in periodic environments*
- **Author(s)**: Julián López-Gómez, Eduardo Muñoz-Hernández, Fabio Zanolin
- **Copyright**: Copyright © 2022 Julián López-Gómez, Eduardo Muñoz-Hernández, Fabio Zanolin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11280 (`arXiv:2212.11280v1`); arXiv q-bio.PE (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This package formalizes all definitions, intermediate lemmas, propositions, theorems, and appendix constructions from Julián López-Gómez, Eduardo Muñoz-Hernández, and Fabio Zanolin, *"Subharmonic solutions for a class of predator-prey models with degenerate weights in periodic environments"* (`arXiv:2212.11280v1`, `LG-MH-Z4.tex`), strictly inside `namespace Papers.arxiv_2212_11280` alongside the reusable topological dynamics foundation `PaperLib.Dynamics.Topological.StretchingAlongPaths`.

Every compiled mathematical result in Sections 1–3 and the Appendix of `LG-MH-Z4.tex` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with formal disproofs and sharp repairs for five localized statement discrepancies documented in [Formalization Notes](#formalization-notes) (numerical simulation plots in Figures 14–16 are empirical illustrations of the proved dynamical systems and carry no separate theorem obligations).

## Module Structure

- [Papers/arxiv_2212_11280.lean](Papers/arxiv_2212_11280/): Top-level umbrella re-exporting all 16 paper modules.
- [Defs.lean](Papers/arxiv_2212_11280/Defs.lean): Planar Lotka–Volterra and generalized predator–prey ODEs, global flow homeomorphisms, Poincaré maps, periodic/subharmonic/coexistence predicates, logarithmic conjugacy, closed-form shear maps, and chaotic dynamics (`Definition 1.1`).
- [BifurcationPolynomials.lean](Papers/arxiv_2212_11280/BifurcationPolynomials.lean): Iterated exponential maps, subharmonic bifurcation functions $\varphi_n, \psi_n$, bifurcation polynomials $p_n, q_n$, recurrence relations (`Proposition 2.1`), trigonometric root formulas, degrees, and root counts.
- [HalfStepAngles.lean](Papers/arxiv_2212_11280/HalfStepAngles.lean): Logarithmic half-step iterates, cumulative angular rotation, and coprime minimal-period detection.
- [SingleHumpBifurcation.lean](Papers/arxiv_2212_11280/SingleHumpBifurcation.lean): Single-hump ($k = \ell = 1$) Poincaré maps, $T$-periodic uniqueness, exact $2T$-periodic multiplicity, and antidiagonal characterization (`Theorem 2.1`, `Remark 2.1`, `Theorem 2.2`).
- [SingleHumpSubharmonics.lean](Papers/arxiv_2212_11280/SingleHumpSubharmonics.lean): Linearized angular lower bounds and diagonal/antidiagonal subharmonic multiplicity (`Theorem 2.1`, `Theorem 2.2`).
- [SingleHumpCounterexample.lean](Papers/arxiv_2212_11280/SingleHumpCounterexample.lean): Formal disproof of the exact-two even-$n$ antidiagonal claim in `Theorem 2.2` at $n = 8$ (Formalization Note #1).
- [MinimalPeriodDivisors.lean](Papers/arxiv_2212_11280/MinimalPeriodDivisors.lean): Counterexample to the literal divisor-filtering statement of `Proposition 2.2` and sharp gcd-root-closed repair applied to $p_n$ and $q_n$ (Formalization Note #2).
- [MultiHumpMinimalPeriod.lean](Papers/arxiv_2212_11280/MultiHumpMinimalPeriod.lean): Multi-hump ($k = \ell = m \ge 2$) Poincaré iterate identity (`Lemma 2.1`), subharmonic multiplicity lower bounds (`Theorem 2.3`), at least $\varphi(nm)$ minimal-period subharmonics (`Theorem 2.4`), and odd/even parity periodicity-class characterization (`Proposition 2.3`).
- [AsymmetricHumpsAndNonexistence.lean](Papers/arxiv_2212_11280/AsymmetricHumpsAndNonexistence.lean): General multi-hump chains, conjugacy and boundary-hump merging for $|k - \ell| = 1$ (`Theorem 2.5`), counterexample to `Lemma 2.2(i)` for constant states, nonconstant repair, and `Lemma 2.2(ii)` (Formalization Note #3).
- [SimplexCoexistenceTheorem.lean](Papers/arxiv_2212_11280/SimplexCoexistenceTheorem.lean): Brouwer fixed-point existence on the log-invariant simplex for $k + \ell \ge 4$, full iff characterization (`Theorem 2.6`), and unconditional non-vacuity witness (`symmetricDegenerateAltConfig_nonvacuous_witness`).
- [LimitingTranscritical.lean](Papers/arxiv_2212_11280/LimitingTranscritical.lean): Limiting $2 \times 2$ ($k = \ell = 2$) coexistence equations (`Theorem 2.7` existence under `(ii.41)` and `(ii.42)`) and corrected critical thresholds for `(ii.53)` and `(ii.54)` (Formalization Note #4).
- [LimitingTranscriticalBifurcation.lean](Papers/arxiv_2212_11280/LimitingTranscriticalBifurcation.lean): Hadamard desingularization, $C^\infty$ implicit-function bifurcation branches, subcritical multiplicity criteria, and formal disproofs of the `(ii.42)` second-derivative, slope $\lambda_1$, and subcriticality formulas (Formalization Note #5).
- [AutonomousVolterraPeriod.lean](Papers/arxiv_2212_11280/AutonomousVolterraPeriod.lean): Waldvogel's period integral for the autonomous planar Lotka–Volterra system, strict monotonicity in energy $h > \alpha_0 + \beta_0$, and boundary asymptotics $2\pi/\sqrt{\alpha_0\beta_0}$ and $+\infty$.
- [AnnularChaosModel.lean](Papers/arxiv_2212_11280/AnnularChaosModel.lean): Two-stage stretching along paths (`Lemma 3.1`) and annular polar-twist / vertical-shear horseshoe geometry (`Theorem 3.2`).
- [ChaoticDynamics.lean](Papers/arxiv_2212_11280/ChaoticDynamics.lean): Chaotic dynamics on $\ell \ge 2$ symbols for overlapping weights and $\ell/2$ symbols for degenerate alternating weights (`Theorem 3.1`), subharmonic coexistence states, and $C^1$ periodic bump witnesses.
- [IdealHorseshoeConjugacy.lean](Papers/arxiv_2212_11280/IdealHorseshoeConjugacy.lean): Dyadic horizontal/vertical strip fragmentation, Cantor intersection, full topological conjugacy to the two-sided Bernoulli shift (`Appendix`), and explicit Smale tent horseshoe instantiation.
- [PaperLib/Dynamics/Topological/StretchingAlongPaths.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Topological/StretchingAlongPaths.lean): Reusable topological `OrientedRect`, `StretchesAlongPaths`, and composition theorems (`Lemma 3.1`).

## Source-to-Lean Correspondence

| Compiled Source Item (`LG-MH-Z4.tex`) | Lean Declaration(s) in `Papers.arxiv_2212_11280` | Notes |
| :--- | :--- | :--- |
| Definition 1.1 (L554–568) | `StretchesAlongPaths`, `InducesChaoticDynamics`, `HasTopologicalHorseshoe` | Topological stretching across oriented rectangles (`PaperLib`) and coin-tossing chaos |
| Theorem 2.1 (L882–891) | `singleHumpAB_unique_T_periodic`, `singleHumpAB_twoT_ncard`, `singleHumpAB_subharmonics_diag` | $k = \ell = 1$ (`AB` order): unique $T$-periodic state $(1,1)$, exact $2$ states of period $2T$, and $\ge 2\lfloor n/2\rfloor$ diagonal $nT$-subharmonics |
| Remark 2.1 (L1021–1041) | `singleHumpBA_timeShift_ab`, `coexistenceStateEquivABToBA` | Half-period time-shift conjugacy between `BA` and `AB` configurations |
| Theorem 2.2 (L1050–1061) | `singleHumpBA_unique_T_periodic`, `singleHumpBA_twoT_ncard`, `singleHumpBA_twoT_antidiagonal`, `singleHumpBA_subharmonics_diag`, `singleHumpBA_even_antidiagonal_at_least_two`, `theorem2_2_even_antidiagonal_counterexample` | Formalization Note #1: exact $2$ antidiagonal states for $n = 2$ and $\ge 2$ for all even $n \ge 2$; disproved exact-$2$ claim at $n = 8$ |
| Proposition 2.1 (L1200–1212) | `qBifPoly_two_mul_sub_one`, `eval_qBifPoly_two_mul_div`, `qBifPoly_rec`, `pBifPoly_rec` | Parity identities and three-term recurrences for $p_n(\lambda)$ and $q_n(\lambda)$ |
| Lemma 2.1 (L1360–1374) | `lemma2_1_AB`, `lemma2_1_BA` | Equal-mass $m$-hump Poincaré iterate reduction `(P_{T'})^n = (P_T)^{nm}` |
| Theorem 2.3 (L1450–1464) | `theorem2_3_AB`, `theorem2_3_BA` | At least $\nu(nm)$ nontrivial $nT$-periodic coexistence states ($\nu(nm) = nm$ for even $nm$, $nm - 1$ for odd $nm$; split into $\mu(nm)$ diagonal plus $2$ antidiagonal when $nm$ is even under `BA`) for $k = \ell = m \ge 2$ equal-mass humps |
| Proposition 2.2 (L1519–1532) | `proposition2_2_counterexample`, `proposition2_2_repaired`, `proposition2_2_pBifPoly`, `proposition2_2_qBifPoly` | Formalization Note #2: disproof of literal divisor condition and gcd-root-closed repair yielding $\varphi(n)$ |
| Theorem 2.4 (L1576–1580) | `theorem2_4_AB`, `theorem2_4_BA` | At least $\varphi(nm)$ minimal-period $nT$-subharmonics for $k = \ell = m \ge 1$ ($nm > 2$) |
| Proposition 2.3 (L1622–1639) | `proposition2_3_iff_AB`, `proposition2_3_iff_BA`, `proposition2_3_odd_AB`, `proposition2_3_odd_BA`, `proposition2_3_even_AB`, `proposition2_3_even_BA` | Odd/even parity periodicity-class characterization for minimal $nmT$-periodic coexistence states ($k = \ell = 1$, $nm > 2$): $\varphi(n)$ distinct classes when $n \ge 3$ is odd, at least $\varphi(n)/2$ when $n > 2$ is even |
| Theorem 2.5 (L1740–1763) | `theorem2_5_AB`, `theorem2_5_BA`, `theorem2_5_minimalPeriod_AB`, `theorem2_5_minimalPeriod_BA` | Asymmetric equal-mass cases $k = m + 1, \ell = m$ and $k = m, \ell = m + 1$ ($m \ge 1$) |
| Lemma 2.2 (L1796–1803) | `lemma2_2_i_constant_counterexample`, `lemma2_2_i_nonconstant`, `lemma2_2_ii` | Formalization Note #3: nonconstant repair for $k + \ell = 1$ and nonexistence of $T$-periodic coexistence for $k + \ell = 3$ |
| Theorem 2.6 (L1840–1843) | `theorem2_6_T_periodic_iff`, `theorem2_6_subharmonics_iff`, `symmetricDegenerateAltConfig_nonvacuous_witness` | Complete characterization: $T$-periodic coexistence iff $k + \ell \ge 4$, minimal-period subharmonics iff $k + \ell \ge 2$ |
| Theorem 2.7 (L1882–1891, L2079–2129) | `theorem2_7_existence_ii41`, `theorem2_7_existence_ii42`, `theorem2_7_existence_ii53`, `theorem2_7_existence_ii54`, `theorem2_7_bifurcation_ii41`, `theorem2_7_subcritical_ii41`, `theorem2_7_bifurcation_ii42`, `theorem2_7_subcritical_ii42` | Formalization Notes #4–#5: limiting $2 \times 2$ and $3+2$/$2+3$ transcritical bifurcation branches, true thresholds, and subcritical multiplicity |
| Theorem 3.1 (L2238–2255) | `exists_chaoticDynamics_of_overlappingWeights`, `exists_chaoticDynamics_of_degenerateAlternatingWeights`, `exists_subharmonic_coexistenceStates_of_chaoticLogVolterra`, `exists_smoothPeriodicWeights_chaoticLogVolterra_overlapping`, `exists_smoothPeriodicWeights_chaoticLogVolterra_degenerate` | Topological horseshoe chaos and subharmonics of every minimal period for large $\lambda$ |
| Lemma 3.1 (L2697–2707) | `stretchesAlong_comp`, `stretchesAlongMulti_comp`, `exists_chaoticDynamics_of_twoStage_stretching` | Two-stage composition of path-stretching maps across oriented rectangles |
| Theorem 3.2 (L2966–2982) | `stretchesAlongMulti_of_polarTwist`, `stretchesAlong_of_verticalShear`, `volterraPeriod`, `strictMonoOn_volterraPeriod`, `tendsto_volterraPeriod_atTop`, `tendsto_volterraPeriod_nhdsWithin`, `planarFlow_minimalPeriod_volterraEnergy` | Annular twist-and-shear horseshoe chaos and Waldvogel autonomous period monotonicity |
| Appendix (L3217–3440) | `idealHorseshoe_topologicalConjugacy`, `inducesCoinTossingChaos_of_idealHorseshoe`, `smaleHorseshoe_conjugacy` | Dyadic strip fragmentation, Cantor intersection, full Bernoulli-shift conjugacy, and Smale tent model |

## Formalization Notes

Source pinned: Julián López-Gómez, Eduardo Muñoz-Hernández, Fabio Zanolin, *"Subharmonic solutions for a class of predator-prey models with degenerate weights in periodic environments"*, `arXiv:2212.11280v1` (`LG-MH-Z4.tex`).

All five items below are localized discrepancies in the compiled preprint that admit sharp repairs preserving all main conclusions of the paper. Every discrepancy is formally witnessed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) alongside its repaired theorem and downstream proofs.

---

### 1. Theorem 2.2 (`LG-MH-Z4.tex:1059–1060`): Antidiagonal Subharmonic Multiplicity for Even `n ≥ 4`

- **Compiled statement:** Under condition `(ii.11)` with $A_1 = B_1$, $\lambda > 2 / A_1$, and even $n \ge 2$, the system `(ii.1)` is stated to possess *exact two* nontrivial $nT$-periodic coexistence states with $u_0 + v_0 = 2$.
- **Discrepancy:** Exact multiplicity $2$ holds for $n = 2$ (where the antidiagonal condition characterizes the two $2T$-periodic coexistence states), but fails for general even $n \ge 4$. At $n = 8$, higher-order minimal-period subharmonics can also cross the antidiagonal $u_0 + v_0 = 2$.
- **Formal disproof:** `Papers.arxiv_2212_11280.theorem2_2_even_antidiagonal_counterexample` (`Papers/arxiv_2212_11280/SingleHumpCounterexample.lean`) constructs continuous $1$-periodic single-hump `BA` weights with $A_1 = B_1 = 1$ and a parameter $\lambda > 2$ admitting at least $4$ distinct nontrivial $8T$-periodic coexistence states satisfying $(z(0))_1 + (z(0))_2 = 2$: the two $2T$-periodic states plus a conjugate pair of minimal-period-$8T$ states.
- **Sharp repair:** For $n = 2$, exact multiplicity $2$ is proved in `Papers.arxiv_2212_11280.singleHumpBA_twoT_antidiagonal` (`Papers/arxiv_2212_11280/SingleHumpBifurcation.lean`). For every even $n \ge 2$, the existence of *at least* two nontrivial $nT$-periodic coexistence states with $u_0 + v_0 = 2$ is proved in `Papers.arxiv_2212_11280.singleHumpBA_even_antidiagonal_at_least_two` (`Papers/arxiv_2212_11280/SingleHumpSubharmonics.lean`).

---

### 2. Proposition 2.2 (`LG-MH-Z4.tex:1519–1532`): Proper Divisors and GCD-Root Closure

- **Compiled statement:** For a sequence $\{h_n\}_{n \ge 2} \subset \mathbb{K}[X]$ over a field of characteristic zero satisfying (1) $\deg(h_n) = n - 1$, (2) $\mathrm{card}\{r \in \mathbb{R} : h_n(r) = 0\} = n - 1$, and (3) $h_{n_1} \mid h_{n_2} \iff n_1 \mid n_2$, the proposition asserts
  $$\varphi(n) = \mathrm{card}\{r \in \mathbb{R} : h_n(r) = 0 \text{ and } h_d(r) \ne 0 \text{ if } d \mid n\}.$$
- **Discrepancy:**
  1. Literally quantifying over all divisors $d \mid n$ includes $d = n$, which forces the filtered root set to be empty (cardinality $0 \ne \varphi(2) = 1$).
  2. Even after restricting to proper divisors $1 < d < n$, hypotheses (1)–(3) alone do not prevent two distinct proper divisors $d_1, d_2 \mid n$ from sharing a root that is not a root of $h_{\gcd(d_1, d_2)}$ (for example when $\gcd(d_1, d_2) = 1$, or when $\gcd(d_1, d_2) \ge 2$ lacks that root), breaking the disjoint minimal-divisor decomposition used in the Möbius-inversion proof.
- **Formal disproof:** `Papers.arxiv_2212_11280.proposition2_2_counterexample` (`Papers/arxiv_2212_11280/MinimalPeriodDivisors.lean`) proves both that the literal `d ∣ n` set is empty at $n = 2$ for every family $h$, and exhibits an explicit sequence `cePoly` in $\mathbb{R}[X]$ satisfying all three hypotheses (1)–(3) for all $n \ge 2$ yet giving cardinality $5 \ne \varphi(12) = 4$ under the proper-divisor filter at $n = 12$.
- **Sharp repair:** Restricting to proper divisors $1 < d < n$ and adding the gcd-root closure condition ($\forall d_1, d_2 \ge 2, \forall r,\, h_{d_1}(r) = 0 \land h_{d_2}(r) = 0 \implies \gcd(d_1, d_2) \ge 2 \land h_{\gcd(d_1, d_2)}(r) = 0$) yields the exact totient identity for all $n \ge 2$ (`Papers.arxiv_2212_11280.proposition2_2_repaired`). Both bifurcation polynomial sequences $p_n$ and $q_n$ satisfy this closure condition (`pBifPoly_gcd_root`, `proposition2_2_pBifPoly`, `proposition2_2_qBifPoly`), so Theorem 2.4 and Proposition 2.3 follow unconditionally.

---

### 3. Lemma 2.2(i) (`LG-MH-Z4.tex:1796–1805`): Constant Nontrivial Coexistence States when `k + ℓ = 1`

- **Compiled statement:** Lemma 2.2(i) asserts that `(ii.1)` cannot admit any *nontrivial* $nT$-periodic coexistence state ($n \in \mathbb{N}$) if $k + \ell = 1$.
- **Discrepancy:** When $k = 1, \ell = 0$ ($\beta \equiv 0$, $\int_0^T \alpha > 0$), the predator equation gives $v' \equiv 0$, so every constant pair $(u_0, 1)$ with $u_0 > 0, u_0 \ne 1$ solves `(ii.1)` and is a nontrivial constant $nT$-periodic coexistence state (and symmetrically $(1, v_0)$ with $v_0 > 0, v_0 \ne 1$ when $k = 0, \ell = 1$).
- **Formal disproof:** `Papers.arxiv_2212_11280.lemma2_2_i_constant_counterexample` (`Papers/arxiv_2212_11280/AsymmetricHumpsAndNonexistence.lean`) exhibits explicit continuous $1$-periodic weights with $k = 1, \ell = 0$ and the constant solution $z(t) \equiv (2, 1)$ satisfying `IsNontrivialCoexistenceState (n * 1) 1 α β z` for every $n \in \mathbb{N}$.
- **Sharp repair:** `Papers.arxiv_2212_11280.lemma2_2_i_nonconstant` proves the sharp intended statement: when $k + \ell = 1$, `(ii.1)` admits no *nonconstant* $nT$-periodic coexistence state ($n \ge 1$). This directly supports Theorem 2.6 (`theorem2_6_T_periodic_iff` and `theorem2_6_subharmonics_iff`).

---

### 4. Section 2.5 (`LG-MH-Z4.tex:2121–2129`): Swapped Critical Threshold Formulas for `(ii.53)` and `(ii.54)`

- **Compiled statement:** Extending Theorem 2.7 to the `3 + 2` configuration `(ii.53)` (three $\alpha$-humps $A_1, A_2, A_3$ and two $\beta$-humps $B_1, B_2$) and the `2 + 3` configuration `(ii.54)` (three $\beta$-humps $B_1, B_2, B_3$ and two $\alpha$-humps $A_1, A_2$), lines 2123 and 2127 print the `2 + 3` formula for `(ii.53)` and the `3 + 2` formula for `(ii.54)`.
- **Discrepancy:** Merging the boundary humps across $t = 0 \equiv T$ combines $A_1 + A_3$ under `(ii.53)` (reducing via conjugation to `(ii.41)` with $\alpha$-masses $A_1 + A_3, A_2$ and $\beta$-masses $B_1, B_2$) and combines $B_1 + B_3$ under `(ii.54)` (reducing to `(ii.42)` with $\beta$-masses $B_1 + B_3, B_2$ and $\alpha$-masses $A_1, A_2$). For asymmetric masses, the two threshold expressions are unequal.
- **Formal witness & repair:** `Papers.arxiv_2212_11280.swapped_ii53_ii54_thresholds_distinct` (`Papers/arxiv_2212_11280/LimitingTranscritical.lean`) confirms the two formulas strictly differ, and `theorem2_7_existence_ii53` / `theorem2_7_existence_ii54` prove the existence of at least two nontrivial $T$-periodic coexistence states above the respective true thresholds:
  - `(ii.53)`: $\lambda_0 = \sqrt{\dfrac{(A_1 + A_2 + A_3)(B_1 + B_2)}{A_2(A_1 + A_3)B_1 B_2}}$,
  - `(ii.54)`: $\lambda_0 = \sqrt{\dfrac{(B_1 + B_2 + B_3)(A_1 + A_2)}{B_2(B_1 + B_3)A_1 A_2}}$.

---

### 5. Theorem 2.7 Proof (`LG-MH-Z4.tex:2079–2097`): Second Derivative, Slope `λ₁`, and Subcriticality Criterion for `Ψ` under `(ii.42)`

- **Compiled statement:** In the `(ii.42)` half of the proof of Theorem 2.7, the preprint writes:
  - `LG-MH-Z4.tex:2080`: $\frac{\partial^2 \Psi}{\partial x^2}(\lambda_0, 1) = \lambda_0^2 \frac{A_1 A_2 B_1 B_2}{(A_1 + A_2)^2}\bigl[(A_1 + A_2)(-\lambda_0 B_1 - 2) + \lambda_0 A_1 B_1(\lambda_0 A_2 - 2)\bigr]$;
  - `LG-MH-Z4.tex:2087`: $\lambda_1 = \frac{\lambda_0}{4(A_1 + A_2)}\bigl[-(B_1 + B_2)(\lambda_0 A_1 + 2) + \lambda_0 A_1 B_1(\lambda_0 B_2 - 2)\bigr]$;
  - `LG-MH-Z4.tex:2089–2097`: if $B_2 < A_1 < B_1$ and $A_1 < A_2$, then $\lambda_0^2 B_2^2 < 4$ and consequently $\lambda_1 < 0$.
- **Discrepancy:**
  1. The printed $\frac{\partial^2 \Psi}{\partial x^2}(\lambda_0, 1)$ has the wrong sign in $(\lambda_0 A_2 - 2)$ (the true factor is $\lambda_0 A_2 + 2$, matching $\Phi$ via the exact duality $\Psi(A_1, A_2, B_1, B_2, \lambda, x) = \Phi(B_1, B_2, A_1, A_2, -\lambda, x)$) and is strictly smaller than the true second derivative for all positive weights.
  2. The printed $\lambda_1$ formula at line 2087 disagrees with the true bifurcation slope $\lambda'(1)$ (for instance, at $(A_1, A_2, B_1, B_2) = (1, 1, 1, 1)$ with $\lambda_0 = 2$, the true slope is $0$ whereas the printed formula gives $-2$).
  3. The sufficient condition $B_2 < A_1 < B_1$, $A_1 < A_2$ (which indeed gives $\lambda_0^2 B_2^2 < 4$) does not imply $\lambda_1 < 0$: at $(A_1, A_2, B_1, B_2) = (1, 2, 3/2, 1/2)$, all inequalities hold with $\lambda_0 = 2$, yet the true branch derivative is $\lambda'(1) = +1/2 > 0$.
- **Formal disproofs:** `Papers.arxiv_2212_11280.erratum5_psi_second_deriv_ne_all`, `erratum5_psi_second_deriv_disproof`, `erratum5_psi_lam1_formula_disproof`, and `erratum5_psi_neg_criteria_counterexample` (`Papers/arxiv_2212_11280/LimitingTranscriticalBifurcation.lean`).
- **Sharp repair:** The qualitative conclusion of Theorem 2.7 under `(ii.42)` remains true. Using the exact duality $\lambda_1^{\Psi}(A_1, A_2, B_1, B_2) = -\lambda_1^{\Phi}(B_1, B_2, A_1, A_2)$, `lam₁_psi_neg_of_asym` gives sharp parameter regions with $\lambda_1^{\Psi} < 0$, `lam₁_psi_neg_witness` witnesses $(1, 1, 1, 8)$ ($\lambda_0 = 3/2$, $\lambda_1^{\Psi} = -21/64 < 0$), and `theorem2_7_bifurcation_ii42` / `theorem2_7_subcritical_ii42` prove the smooth local transcritical bifurcation branch and subcritical coexistence solutions for $\lambda < \lambda_0$.
