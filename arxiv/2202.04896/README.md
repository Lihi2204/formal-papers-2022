# Faulty Isogenies: A New Kind of Leakage (`arXiv:2202.04896v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Faulty isogenies: a new kind of leakage* by Gora Adj,
Jesús-Javier Chi-Domínguez, Víctor Mateu, and Francisco Rodríguez-Henríquez.

## Formalization Notes

All references below are to the compiled LaTeX source of Gora Adj, Jesús-Javier Chi-Domínguez,
Víctor Mateu, and Francisco Rodríguez-Henríquez, *Faulty isogenies: a new kind of leakage*,
`arXiv:2202.04896v2` (2022-02-10 source). All Lean declarations referenced below reside in
`namespace Papers.arxiv_2202_04896`.

1. **Montgomery $j$-invariant formula (`preliminaries.tex`, `eq:jinvariant`)**
   - *Source statement*: Equation (2) (`eq:jinvariant`) prints
     $j(E) = \frac{256(A^2 - 2)^3}{A^2 - 4}$.
   - *Discrepancy*: The standard $j$-invariant of the Montgomery curve $B y^2 = x^3 + A x^2 + x$
     is $\frac{256(A^2 - 3)^3}{A^2 - 4}$. With $A = 6$, the corrected formula yields
     $256(36 - 3)^3 / 32 = 287496$ (matching Section 2.3 of the paper), whereas the printed
     formula yields $256(36 - 2)^3 / 32 = 314432$.
   - *Formalization*: `model_j_eq` and `model_six_j_eq` prove the exact formula on
     `TauCeti.Montgomery.model A B`, and `j_invariant_typo_counterexample` in
     `Papers/arxiv_2202_04896/ProjectiveInvariant.lean` gives a concrete witness over
     $\mathbb{F}_{11}$ (the smallest SIDH prime $11 = 2^2 \cdot 3 - 1$) showing
     $j(E) \neq 256(6^2 - 2)^3/(6^2 - 4)$.

2. **Non-degeneracy side condition in Lemma 1 (`analysis.tex`, `lemma:curve`) and Remark 1 (`analysis.tex`, `remark:point`)**
   - *Source statement*: Lemma 1 states that for any Montgomery curve $E$ with affine
     $A$-coefficient in $\mathbb{F}_p$, if $(a + ib : c + id)$ is a projective curve coefficient
     of $E$, then so is $(a : c)$. Remark 1 states analogously that $(x_0 : z_0)$ describes the
     same affine point in $\mathbb{F}_p$ as $(x_0 + ix_1 : z_0 + iz_1)$ if and only if
     $x_0 z_1 = z_0 x_1$.
   - *Discrepancy*: When $a = c$ (with $b \neq d$, e.g. $(a + ib : c + id) = (2i : i)$), the
     projective pair $(a + ib : c + id)$ is a valid projective representation of an
     $\mathbb{F}_p$-curve ($A = 2(3i)/i = 6 \in \mathbb{F}_p$ on the paper's starting curve
     $y^2 = x^3 + 6x^2 + x$), whereas $(a : c) = (0 : 0)$ has $a - c = 0$ (corresponding to
     $C = 0$) and is not a valid projective curve coefficient. Similarly, Remark 1 requires
     $z_0 \neq 0$ (as well as $z_0 + iz_1 \neq 0$).
   - *Formalization*: `projCoeffToAffine_realPart_eq` and `projCoeffToAffine_realPart_eq_iff`
     prove Lemma 1 under $a \neq c$, while `projCoeffToAffine_realPart_counterexample_eq`
     exhibits $(2i : i)$ for $A = 6$ over $\mathbb{F}_{11}$. `projPoint_realPart_eq_iff`
     proves Remark 1 under $z_0 \neq 0$, and `projPoint_realPart_counterexample_z0_zero`
     exhibits $(2i : i)$ over $\mathbb{F}_{11}$.

3. **Base-field codomain criterion on general $\mathbb{F}_p$-Montgomery curves (`experiments.tex`, Section 4, lines 116–117; `analysis.tex`, Section 3.2, lines 174–175)**
   - *Source statement*: Section 3.2 states that for $E_0 : y^2 = x^3 + 6x^2 + x$, the
     $3$-isogenous curve $E_1$ has Montgomery coefficient in $\mathbb{F}_p$ if and only if the
     kernel generator $K$ satisfies $x(K) \in \mathbb{F}_p$. Section 4 asserts that the attack
     is not limited to $A = 6$ and only requires a Montgomery curve with affine $A$-coefficient
     in $\mathbb{F}_p$.
   - *Discrepancy*: On the SIDH starting curve $A = 6$, the equivalence
     $A' \in \mathbb{F}_p \iff x(K) \in \mathbb{F}_p$ holds without exception for every prime
     $p \equiv 11 \pmod{12}$ (`isBaseField_xisog3Coeff_iff_of_A_eq_six`). For general
     supersingular Montgomery curves defined over $\mathbb{F}_p$, however, a non-$\mathbb{F}_p$
     $3$-torsion kernel $x(K) \in \mathbb{F}_{p^2} \setminus \mathbb{F}_p$ can map to a
     codomain curve with $A' \in \mathbb{F}_p$ precisely when
     $(A^2 - 8)(A^4 - 456 A^2 + 784) = 0$ in $\mathbb{F}_p$
     (`isBaseField_xisog3Coeff_obstruction`). This exceptional locus occurs for every SIDH
     prime $p \equiv 7 \pmod{8}$ (e.g. $p = 23, 47, 71, 191, 383, \dots$).
   - *Formalization*: `xisog3Coeff_baseField_counterexample_mod23` in
     `Papers/arxiv_2202_04896/Montgomery3Isogeny.lean` exhibits the elliptic curve
     $E : y^2 = x^3 + 10x^2 + x$ over $\mathbb{F}_{23}$ ($23 = 2^3 \cdot 3 - 1$, $j = 19$
     matching $j(y^2 = x^3 + 6x^2 + x)$ over $\mathbb{F}_{23}$) and its exact order-$3$ point
     $(6 + 8i, 2 + 8i)$ ($P + P = -P$, $x(K) = 6 + 8i \in \mathbb{F}_{23^2} \setminus
     \mathbb{F}_{23}$) whose $3$-isogenous codomain $y^2 = x^3 + 13x^2 + x$ is elliptic with
     $A' = 13 \in \mathbb{F}_{23}$.

4. **Scaling factor in the pairing-check bypass (`experiments.tex`, Section 4, lines 99–101)**
   - *Source statement*: Given a forged basis $(P', Q')$ on $E_i$ with Weil pairing
     $e(P', Q') = e(P, Q)^\mu$, Section 4 sets $\theta = \mu / 2^{e_2}$ so that $\sqrt{\theta}$
     is invertible modulo $3^{e_3}$, and then writes $P' \gets [1/\sqrt{\mu}] P'$ and
     $Q' \gets [1/\sqrt{\mu}] Q'$.
   - *Discrepancy*: To match the Weil pairing $e(\phi_A(P), \phi_A(Q)) = e(P, Q)^{2^{e_2}}$ of
     a legitimate Alice public key, the scaling factor must be $1/\sqrt{\theta}$ (giving
     $e(P, Q)^{\mu / \theta} = e(P, Q)^{2^{e_2}}$), whereas scaling by $1/\sqrt{\mu}$ gives
     $e(P, Q)^1$.
   - *Formalization*: `weilPairing_bypass_repaired` proves the exact two-curve Weil pairing
     identity with scaling factor $a \equiv 1/\sqrt{\theta} \pmod{N}$ on
     `TauCeti.Isogeny.weilPairing`, `pairing_bypass_sqrt_typo_counterexample` refutes the
     $1/\sqrt{\mu}$ factor directly on `TauCeti.Isogeny.weilPairing`, and
     `pairing_bypass_sqrt_typo_sidh_p107` in `Papers/arxiv_2202_04896/Countermeasures.lean`
     instantiates the refutation over $\mathbb{F}_{107}$ ($p = 107 = 2^2 \cdot 3^3 - 1$,
     $N = 27$, $e_2 = 2$, $\mu = 4$, $\theta = 1$, $1/\sqrt{\mu} = 14 \bmod 27$) on
     $E : y^2 = x^3 + 6x^2 + x$.

5. **Heuristic supersingularity check in the fault oracle (`analysis.tex`, Section 3.2 and Section 3.4)**
   - *Source statement*: Section 3.2 and Section 3.4 define $\mathbf{O}_{\mathrm{sk}_3}(\mathrm{pk}_2, i)$
     to run Algorithm 1 (`alg:strategy:eval3`) with imaginary-part zeroing on $A_{i+1}$ and return
     $1$ if supersingularity is preserved for $E_{e_3}$ and $0$ otherwise, stating that corrupted
     $A_{i+1}$ produces degenerated outputs and non-supersingular curves.
   - *Discrepancy*: When $A_{i+1} \in \mathbb{F}_p$ (with $a \neq c$), Lemma 1 ensures that zeroing
     the imaginary parts preserves $A_{i+1}$ identically, so the faulted strategy evaluation
     produces the exact same supersingular final curve $E_{e_3}$
     (`faultyStrategyEval3_eq_strategyEval3_of_isBaseField`). When $A_{i+1} \notin \mathbb{F}_p$,
     zeroing strictly changes $A_{i+1}$ (`faultyStrategyEval3_step_ne_of_not_isBaseField`), though
     whether the perturbed curve $E'_{e_3}$ fails supersingularity is heuristic (for instance, over
     $\mathbb{F}_{11}$, zeroing $(2 + i : 9 + i)$ yields $A' = 0$, which is itself supersingular).
   - *Formalization*: `Papers/arxiv_2202_04896/StrategyEval.lean` formalizes stack-based
     Algorithm 1 (`strategyEval3`, `faultyStrategyEval3`), proving the $A_{i+1} \in \mathbb{F}_p$
     invariance unconditionally, and `attackFullKey_geometric_correct` and
     `attackFullKey_sidh_prime` wire the oracle directly through `isSupersingular
     (faultyStrategyEval3 ...)` with the heuristic fault-detection property recorded explicitly as
     hypotheses (`hHeuristicDetect₁`, `hHeuristicDetect₂`).

6. **Full-chain $\mathbb{F}_p$-rejection countermeasure at steps $i \ge 1$ (`experiments.tex`, Section 4)**
   - *Source statement*: Section 4 considers a naive countermeasure where Bob rejects Alice's
     public key if any of his intermediate secret $3$-isogeny computations returns an
     $A$-coefficient in $\mathbb{F}_p$, and claims in steps 1–7 that an attacker recovers $s_0$
     and then repeats the same attack flow to recover $s_1, \dots, s_{e_3 - 2}$.
   - *Discrepancy*: For $i = 0$ (steps 1–6), $E_0 = E$ is the public starting curve, so the check
     tests $E_1$ first and recovers $s_0$ provided none of the subsequent intermediate curves
     $E_2, \dots, E_{e_3}$ accidentally lands in $\mathbb{F}_p$. For $i \ge 1$ (step 7), however,
     the backtracking construction (`subsec:A6`) forces Bob's $i$-th intermediate curve $E_i$ to
     be $E : y^2 = x^3 + 6x^2 + x$ (with $A_i = 6 \in \mathbb{F}_p$), so Bob's literal check
     across all intermediate curves rejects unconditionally at step $i$ regardless of $s_i$.
     Moreover, at general steps $i \ge 1$, the backtracked $E[3]$-basis $(P_3, Q_3)$ may lie in
     any of the six rows of Table 1 (`tb:instances`), not only Row 1.
   - *Formalization*: `naiveCountermeasure_fullChain_i0_correct` proves $i = 0$ recovery under
     Row 1 and no accidental later $\mathbb{F}_p$ hit; `naiveCountermeasure_fullChain_ge_one_rejects`
     proves that for any $1 \le i < e_3$, backtracking through $A_i = 6 \in \mathbb{F}_p$ makes
     `naiveCountermeasureFullChainReject` unconditionally `true`; and
     `naiveCountermeasure_backtrack_correct` generalizes step-$(i+1)$ recovery across all six rows
     of `Table1Row` without a Row-1 restriction.

## Source & Attribution

- **Title**: *Faulty isogenies: a new kind of leakage*
- **Author(s)**: Gora Adj, Jesús-Javier Chi-Domínguez, Víctor Mateu, Francisco Rodríguez-Henríquez
- **Copyright**: Copyright © 2022 Gora Adj, Jesús-Javier Chi-Domínguez, Víctor Mateu, Francisco
  Rodríguez-Henríquez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.04896 (`arXiv:2202.04896v2`, 2022-02-10 LaTeX source);
  arXiv math.NT (2022).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules
  (`Papers/arxiv_2202_04896/*.lean`) and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical statements in `arXiv:2202.04896v2` are formalized and proved in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations
scoped inside `namespace Papers.arxiv_2202_04896`:

- **Section 2 (`preliminaries.tex`)**: Montgomery elliptic curves (`TauCeti.Montgomery.model`),
  Montgomery $j$-invariant formula $256 (A^2 - 3)^3 / (A^2 - 4)$, evaluation at $A = 6$
  ($j = 287496$), and explicit Montgomery $3$-isogeny formulas (`xisog3Coeff`, `xeval3`,
  `yeval3Factor`) verified algebraically against the Montgomery curve equation, plus projective
  $x$-only tripling (`xtplPair`, `xtplePair`) and `xeval3Pair`.
- **Section 3.1 (`analysis.tex`, `subsec:projective`)**: The quadratic extension
  $\mathbb{F}_{p^2} = \mathbb{F}_p[i]/(i^2 + 1)$ via Mathlib's `QuadraticAlgebra K (-1) 0`,
  projective curve-coefficient expansion (Equation (6), `eqs:coeffs:three`), base-field
  criterion $A \in \mathbb{F}_p \iff ad = bc$, real-part zeroing invariance (Lemma 1,
  `lemma:curve`), and the projective point $x$-coordinate extension (Remark 1, `remark:point`).
- **Section 3.2 (`analysis.tex`, `subsec:faulty3`)**: Stack-based $3^{e_3}$-isogeny strategy
  evaluation (`alg:strategy:eval3`: `strategyEval3`, `faultyStrategyEval3`), the $3$-torsion
  equation on `TauCeti.Montgomery.model A 1`, the exact base-field codomain criterion
  $A' \in \mathbb{F}_p \iff x(K) \in \mathbb{F}_p$ and the $2$-in / $2$-out $3$-torsion root
  splitting on the SIDH starting curve $E : y^2 = x^3 + 6x^2 + x$ for all primes
  $p \equiv 11 \pmod{12}$, the general algebraic obstruction
  $(A^2 - 8)(A^4 - 456 A^2 + 784) = 0$ for arbitrary $\mathbb{F}_p$-Montgomery curves, the
  complete $6$-row / $18$-case Table 1 (`tb:instances`) trit-recovery analysis, and the exact
  average query count $5/3$ (Remark 2).
- **Section 3.3 (`analysis.tex`, `subsec:A6`)**: Dual-isogeny backtracking (Lemma 2,
  `main:lemma`) on genuine elliptic curves (`WeierstrassCurve.Affine`), Vélu quotients
  (`WeierstrassCurve.Affine.veluIsogeny`), and dual isogenies (`TauCeti.Isogeny.dual`), plus
  the exact $(i+1)$-th order-$3$ kernel formulas (Equation (9), `eq:instances3`).
- **Section 3.4 & Section 4 (`analysis.tex`, `subsec:attack3`; `experiments.tex`)**:
  Algorithm 2 (`alg:attack3`) iterative key recovery wired through `faultyStrategyEval3` and a
  final-curve `isSupersingular` oracle, SIDH ($\frac{5}{3} k$) and SIKE ($\frac{8}{3} k$)
  expected query counts, Weil pairing bypass scaling on `TauCeti.Isogeny.weilPairing`,
  commutative-diagram correctness of the coprime-degree randomized countermeasure, the fault-free
  attack on naive $\mathbb{F}_p$-rejection (full-chain `i = 0` recovery, full-chain `i ≥ 1`
  backtracking obstruction, and general Table 1 step-`i+1` recovery), and concrete worked
  verifications on $E : y^2 = x^3 + 6x^2 + x$ over $\mathbb{F}_{11^2}$ and $\mathbb{F}_{71^2}$.

Empirical C-code benchmarks (Tables 2 and 3 clock-cycle / runtime measurements) and narrative
hardware-feasibility commentary are experimental/engineering material rather than mathematical
theorems and are outside formalization scope.

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_2202_04896`.

| Source section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2.1 (`eq:jinvariant`), §2.3 | `ProjectiveInvariant.lean` | `model_j_eq`, `model_six_j_eq`, `j_invariant_typo_counterexample` |
| §3.1 (`eqs:coeffs:three`, `lemma:curve`, `remark:point`) | `ProjectiveInvariant.lean` | `projCoeffToAffine_eq_real_imag`, `isBaseField_projCoeffToAffine_iff`, `projCoeffToAffine_realPart_eq`, `projCoeffToAffine_realPart_eq_iff`, `projPoint_realPart_eq_iff` |
| §2.2, §3.2 (`subsec:faulty3`) | `Montgomery3Isogeny.lean` | `threeTorsionEval_eq_zero_of_add_self_eq_neg`, `xisog3_curve_equation`, `xisog3_affine_equation`, `xisog3_isElliptic`, `isBaseField_xisog3Coeff_obstruction`, `isBaseField_xisog3Coeff_iff_of_A_eq_six`, `threeTorsion_six_two_in_base_two_out`, `threeTorsion_six_two_in_base_two_out_zmod`, `sidh_prime_mod_twelve`, `threeTorsion_six_two_in_base_two_out_sidh_prime` |
| §2.2, §3.2 (`alg:strategy:eval3`) | `StrategyEval.lean` | `xtplPair`, `xtplePair`, `xtplPair_coordinates`, `xtplPair_z_eq_zero_iff`, `xtplePair_coordinates`, `xeval3Pair`, `strategyEval3`, `faultyStrategyEval3`, `strategyStepCoeff`, `faultyStrategyEval3_eq_strategyEval3_of_isBaseField`, `faultyStrategyEval3_step_ne_of_not_isBaseField`, `sidh_p71_strategy_eval_witness` |
| §3.2 (`tb:instances`, Remark 2) | `Table1Recovery.lean` | `Table1Row`, `existsUnique_table1Row_of_two_in_base`, `recoverTrit_correct`, `table1_one_query_count`, `table1_two_query_count`, `table1_average_queries`, `existsUnique_table1Row_of_orderThreeBasis`, `existsUnique_table1Row_of_orderThreeBasis_zmod` |
| §3.3 (`subsec:A6`, `main:lemma`, `eq:instances3`) | `Backtracking.lean` | `backtrack_kernel_eq_first`, `backtrack_kernel_eq_second`, `dual_kernel_eq_zmultiples`, `backtrack_quotient_isomorphic_to_start`, `step_kernel_eq_first`, `step_kernel_eq_second`, `forgedPointPAlt_sub_forgedPointQ` |
| §4 (pairing bypass, randomized countermeasure & `veluIsogeny` realizations) | `Countermeasures.lean` | `weilPairing_bypass_repaired`, `pairing_bypass_sqrt_typo_counterexample`, `pairing_bypass_sqrt_typo_sidh_p107`, `randomized_countermeasure_codomain_isomorphic`, `backtrack_quotient_witness`, `randomized_countermeasure_witness` |
| §3.4 (`subsec:attack3`, `alg:attack3`), §4 (SIKE queries & naive countermeasure) | `KeyRecoveryAttack.lean` | `attackLoop_correct`, `attackFullKey_correct`, `attackFullKey_geometric_correct`, `attackFullKey_sidh_prime`, `attackLoopQueryCount_bounds`, `attackLoop_expected_queries`, `sike_expected_queries`, `naiveCountermeasureRecover_correct`, `naiveCountermeasureFullChainReject`, `naiveCountermeasure_fullChain_i0_correct`, `naiveCountermeasure_fullChain_ge_one_rejects`, `naiveCountermeasure_backtrack_correct`, `naiveCountermeasure_average_queries`, `sidh_p11_concrete_instance` |
