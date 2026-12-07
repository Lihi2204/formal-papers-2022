# Recursive QAOA outperforms the original QAOA for the MAX-CUT problem on complete graphs (`arXiv:2211.15832`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Recursive QAOA outperforms the original QAOA for the MAX-CUT problem on complete graphs*
- **Author(s)**: Eunok Bae, Soojoon Lee
- **Copyright**: Copyright © 2022 Eunok Bae, Soojoon Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.15832 (`arXiv:2211.15832v1`); DOI: https://doi.org/10.1007/s11128-024-04286-0
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the complete mathematical content of Eunok Bae and Soojoon Lee, *Recursive QAOA outperforms the original QAOA for the MAX-CUT problem on complete graphs* (`arXiv:2211.15832`, `main.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All quantum states, multi-qubit Pauli operators, and Hamiltonians are represented directly on `EuclideanSpace ℂ (V → Bool)` and `Matrix (V → Bool) (V → Bool) ℂ` using `Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow`, `Cslib.Quantum.pauliString`, `Cslib.BitString.signVal`, Mathlib's `SimpleGraph`, and `NormedSpace.exp` (`Mathlib.Analysis.Normed.Algebra.MatrixExponential`). The Wang–Hadfield–Jiang–Rieffel exact level-1 QAOA expectation formula cited in Section 4 is proved from first principles without external axioms.

## Formalized Results

Every compiled mathematical definition, algorithm, and theorem in `main.tex` is formalized in `namespace Papers.arxiv_2211_15832`:

| Source item (`main.tex`) | Lean declaration | Summary |
| :--- | :--- | :--- |
| MAX-CUT cost & optimum (`L100-104`, `L132`) | `maxCutCost`, `maxCutOpt`, `maxCutOpt_complete_even` | Classical MAX-CUT objective and exact optimum `n^2` on `K_{2n}` |
| Problem & Ising Hamiltonians (`L108`, `L140`) | `IsingHamiltonian`, `IsingHamiltonian.maxCut`, `IsingHamiltonian.problemMatrix` | Weighted Ising Hamiltonians and `H_C = (1/2) ∑ (I - Z_i Z_j)` |
| Algorithm 1: QAOA$_p$ (`L112-129`, `L131`) | `qaoaState`, `qaoaExpect`, `qaoa1ApproxRatio` | Level-`p` variational state via `NormedSpace.exp` and approximation ratio |
| Section 3: RQAOA$_1$ (`L139-177`) | `IsingHamiltonian.eliminate`, `reconstructAssign`, `IsRQAOA1Output` | Exact variable elimination, reconstruction, and nondeterministic RQAOA$_1$ semantics |
| Theorem 1, Part 1 (`L189`, `L199-282`) | `exists_isRQAOA1Output_complete_even`, `rqaoa1_approxRatio_eq_one` | RQAOA$_1$ always exists on `K_{2n}` (`n ≥ 2`) and attains exact ratio `1` for every threshold `nc` |
| Theorem 1, Part 2 (`L190-193`, `L285-433`) | `theorem_1_part2_qaoa1_lt_one`, `theorem_1_part2_qaoa1_bound`, `qaoa1ApproxRatio_complete_even_lt_sharp` | QAOA$_1$ approximation ratio on `K_{2n}` is `< 1` and `< 1 - 1 / (8n^2)` for all `n ≥ 2` (strengthening the `n ≥ 4` statement in `main.tex:191`) |
| Appendix A (`L464-540`) | `auxPolyG`, `hasDerivAt_auxPolyG`, `auxPolyG_pos_of_four_le`, `auxPolyG_pos` | Positivity of `g(t)` on `[0, 1]` via critical-point monotonicity (`n ≥ 4`) and direct verification (`n = 2, 3`) |
| Unified Theorem 1 (`L186-195`) | `theorem_1_rqaoa1_outperforms_qaoa1` | Full statement of Theorem 1 combining Parts 1 and 2 |
| Non-vacuity witnesses | `witness_complete_four_and_eight` | Concrete intended-domain witness on `K_4` and `K_8` with `nc = 2` |

## Module Structure

- `Papers/arxiv_2211_15832/Defs.lean`: classical MAX-CUT, `IsingHamiltonian`, Pauli operators, QAOA$_p$ states, variable elimination, and `IsRQAOA1Output`.
- `Papers/arxiv_2211_15832/QAOABound.lean`: closed-form maximization of `edgeSurplus` over `β`, equivalence with `auxPolyG`, and positivity of `auxPolyG` on `[0, 1]`.
- `Papers/arxiv_2211_15832/QuantumExpectation.lean`: first-principles derivation of `qaoa1EdgeCorr` and `qaoa1Expect` on clique-supported Hamiltonians `cliqueOn A offset`.
- `Papers/arxiv_2211_15832/RQAOA.lean`: exact edge cancellation under `Z_k = -Z_l` and inductive proof of RQAOA$_1$ exactness and existence on `K_{2n}`.
- `Papers/arxiv_2211_15832/MainTheorem.lean`: Theorem 1, sharp QAOA$_1$ separation, non-vacuity witnesses, and proof-text clarification witnesses.

## Formalization Notes

Theorem 1 (`main.tex:186-195`, `arXiv:2211.15832`) holds unconditionally as stated. The following modeling conventions and proof-internal clarifications are recorded:

1. **RQAOA$_1$ nondeterministic semantics and overlapping couplings (`main.tex:143-177`)**: Because QAOA$_1$ maximizers `(γ*, β*)`, tied maximum-magnitude edges `(k, l)`, and classical base-case maximizers are not unique, `IsRQAOA1Output` models all valid executions for any stopping threshold `nc : ℕ` (stopping once `|V| ≤ nc` or all couplings vanish). Consistent with the substitution algebra in `main.tex:154-155` and the edge cancellation in `main.tex:225-233`, `IsingHamiltonian.eliminate` sums existing and transferred couplings `J'_{lv} = J_{lv} + sgn(M_{kl}) J_{kv}` when both `(l, v)` and `(k, v)` carry nonzero weights.
2. **Intermediate correlation display (`main.tex:212-215`)**: In the proof of Theorem 1(1), the printed display for `M_{ij} = ⟨ψ_1| Z_i Z_j |ψ_1⟩` prints `⟨C_{ij}⟩ - 1/2 = -(1/2) M_{ij}` (missing the factor `-2`, and writing exponent `n - 1` instead of `2n - 2` on line 214). The formula for `⟨C_{ij}⟩` in `main.tex:288` is exact, and `M_{ij} = -2 f(γ*, β*) < 0` (`main.tex:218`) holds as claimed. Both the true correlation formula (`qaoa1EdgeCorr_cliqueOn_mem`) and a concrete witness on `K_4` (`proof_note_edgeCorr_K4_witness`) are proved.
3. **Global `β`-optimization without division by zero (`main.tex:312-346`)**: Rather than dividing by `1 - cos^{2n-2}(2γ)` and applying `arctan` (where `main.tex:315` omits the factor `1/4` before `arctan`), `edgeSurplus_le_maxBeta` and `exists_beta_edgeSurplus_eq_maxBeta` establish `max_β f(γ, β) = f(γ)` globally for all `γ ∈ ℝ` via Cauchy–Schwarz and the complex argument.
4. **Endpoint value of `g` and `n = 2, 3` completion (`main.tex:492`, `main.tex:540`)**: At `t = 0` and `t = 1`, `auxPolyG n 0 = auxPolyG n 1 = 4 / (4n - 1)^2 > 0` (`auxPolyG_zero`, `auxPolyG_one`, `proof_note_auxPolyG_zero_witness`), whereas `main.tex:492` writes `1 / (4n - 1)^2`. Appendix A's critical-point lower bound `(4n - 13) / (4(n - 1)(4n - 1)^2) > 0` covers all `n ≥ 4` (`auxPolyG_pos_of_four_le`); we additionally prove `0 < auxPolyG n t` directly on `[0, 1]` for `n = 2` (`auxPolyG_pos_two`) and `n = 3` (`auxPolyG_pos_three`), completing the `n ≥ 2` bound in `theorem_1_part2_qaoa1_bound` and `theorem_1_rqaoa1_outperforms_qaoa1` (which therefore also holds for `n ≥ 4` as stated in `main.tex:191-193`).
