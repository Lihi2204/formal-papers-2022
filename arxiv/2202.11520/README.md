# Bounding the Frobenius Norm of a $q$-Deformed Commutator

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dariusz Chruściński, Gen Kimura, Hiromichi Ohno, and Tanmay Singal**, *Bounding the Frobenius norm of a $q$-deformed commutator*, `arXiv:2202.11520`.

## Formalization Notes

Source: Dariusz Chruściński, Gen Kimura, Hiromichi Ohno, and Tanmay Singal, *Bounding the Frobenius norm of a $q$-deformed commutator*, `arXiv:2202.11520` (`arxiv.tex`).

### 1. Boundary Equality at $q_{\min}(n)$ and $q_{\max}(n)$ in Section 3 (`arxiv.tex`, l. 499)

- **Source location**: `arxiv.tex`, Section 3 (*Bound for traceless matrices*), lines 489–499 (`arXiv:2202.11520`).
- **Statement in source**: For $n \ge 4$ and $A = B = \mathrm{diag}[n - 1, -1, \dots, -1]$, after defining $q_{\min}(n)$ and $q_{\max}(n)$ in Eqs. (25a)–(25b), line 499 writes: *"Then, for any $q \in [q_{\min}, q_{\max}]$, inequality (7) is violated."*
- **Mathematical note**: By construction, $q_{\min}(n)$ and $q_{\max}(n)$ are the two real roots of the quadratic equation $g(n)(1 - q)^2 = 1 + q^2$, where $g(n) = \frac{n^2 - 3n + 3}{n(n - 1)}$. Since $\frac{\|[A, B]_q\|_F^2}{\|A\|_F^2 \|B\|_F^2} = g(n)(1 - q)^2$ for $A = B = \mathrm{diag}[n - 1, -1, \dots, -1]$, inequality (7) ($\|[A, B]_q\|_F^2 \le (1 + q^2) \|A\|_F^2 \|B\|_F^2$) holds with equality at both endpoints $q = q_{\min}(n)$ and $q = q_{\max}(n)$, and is strictly violated precisely on the open interval $(q_{\min}(n), q_{\max}(n))$ (while on the closed interval $[q_{\min}(n), q_{\max}(n)]$ one has $1 + q^2 \le g(n)(1 - q)^2$, matching line 513).
- **Lean formalization (`Papers/arxiv_2202_11520/TracelessNegative.lean`)**:
  - Concrete $n = 4$ endpoint witness on $M_4(\mathbb{C})$: `Papers.arxiv_2202_11520.tracelessDiagCounterexample_four_endpoint_counterexample` (and general $n \ge 4$ endpoint equalities `frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_at_tracelessQMin` and `frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_eq_at_tracelessQMax`).
  - Repaired strict-violation characterization on the open interval $(q_{\min}(n), q_{\max}(n))$: `Papers.arxiv_2202_11520.one_add_sq_lt_tracelessNegFactor_mul_iff_mem_Ioo` and `Papers.arxiv_2202_11520.frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_gt_of_mem_Ioo` (together with the closed-interval `max` identity `max_tracelessNegFactor_eq_of_mem_Icc`).

## Source & Attribution

- **Title**: *Bounding the Frobenius norm of a $q$-deformed commutator*
- **Author(s)**: Dariusz Chruściński, Gen Kimura, Hiromichi Ohno, Tanmay Singal
- **Copyright**: Copyright © 2022 Dariusz Chruściński, Gen Kimura, Hiromichi Ohno, Tanmay Singal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.11520 (`arXiv:2202.11520v2`); DOI: https://doi.org/10.1016/j.laa.2022.03.021; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2202_11520` and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Analytical results**: Every definition, proposition, remark, sharpness witness, and parametric counterexample family in Sections 1–3 of `arXiv:2202.11520` is proved under standard Lean axioms on canonical `Matrix ι ι ℂ` and `Matrix (Fin n) (Fin n) ℂ` carriers equipped with Mathlib and `TauCeti` Frobenius, operator (`L2Operator`), and singular-value structures.
- **Open conjectures**: Conjecture 1 (`PosTracelessQCommutatorConjecture`, for $q > 0$ with a traceless factor) and Conjecture 2 (`NegTracelessQCommutatorConjecture`, for $q \le 0$ with a traceless factor) remain open in the paper for general $n \ge 3$ and are formalized as `Prop` predicates, together with conditional corollaries (such as recovery of the Böttcher–Wenzel inequality at $q = 1$) and unconditional proofs for $n = 2$ (all $q \in \mathbb{R}$) and for traceless rank-one matrices in arbitrary dimension.
- **Numerical plots**: Figures 1–4 in `arxiv.tex` display numerical optimization scatter plots illustrating the analytical bounds and conjectures; no analytical statements depend on those plots.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 & Notation: $[A, B]_q$, $\|A\|_{(2),2}$, $c(n)$, vectorization $M_A$ (Eqs. (2)–(4), (12)–(16)) | `Papers/arxiv_2202_11520/Defs.lean` | `qCommutator`, `kyFanTwoTwoNorm`, `l2_opNorm_le_kyFanTwoTwoNorm`, `kyFanTwoTwoNorm_le_frobenius_norm`, `qCommutatorOptimalBound`, `qCommutatorKronecker`, `vec_qCommutator_eq_mulVec`, `forall_frobenius_norm_sq_qCommutator_le_bw_iff_l2_opNorm_sq_le` |
| Section 1 (Case 1) & Section 2: $q \le 0$ sharp $(1 - q)^2$ bound, anti-commutator, Proposition 1 (normal Ky Fan $(2),2$ bound), Proposition 2 (normal Frobenius bound), sharpness (Section 2, Eqs. (5)–(9), Propositions 1–2) | `Papers/arxiv_2202_11520/GeneralBounds.lean` | `frobenius_norm_sq_qCommutator_le_one_sub_sq`, `frobenius_norm_sq_anticommutator_le_four`, `qCommutatorOptimalBound_eq_one_sub_sq`, `frobenius_norm_sq_qCommutator_le_kyFanTwoTwoNorm_left_of_isStarNormal`, `frobenius_norm_sq_qCommutator_le_kyFanTwoTwoNorm_right_of_isStarNormal`, `frobenius_norm_sq_qCommutator_le_of_isStarNormal_or`, `exists_isStarNormal_ne_zero_frobenius_norm_sq_qCommutator_eq_kyFanTwoTwoNorm` |
| Section 2: $q = 2$ non-normal counterexample ($23953 > 23805$), parametric $2 \times 2$ family $(A(q, t), B(q, t))$, maximizer $t_{\max}(q)$, lifting to $c(n) > 1 + q^2$ (Eqs. (10)–(11)) | `Papers/arxiv_2202_11520/NonNormalCounterexample.lean` | `counterexampleTwoA`, `counterexampleTwoB`, `one_add_two_sq_mul_lt_frobenius_norm_sq_qCommutator_two_counterexampleTwo`, `nonNormalFamilyA`, `nonNormalFamilyB`, `nonNormalRatio`, `hasDerivAt_nonNormalRatio`, `nonNormalRatio_tMax`, `nonNormalRatio_le_tMax`, `strictAntiOn_nonNormalRatio_Ici`, `one_add_sq_lt_qCommutatorOptimalBound` |
| Section 3: Conjecture 1, conditional Böttcher–Wenzel recovery, Proposition 3 ($n = 2$ traceless bound, both proofs and sharpness) (Conjecture 1, Proposition 3, Eqs. (17)–(19)) | `Papers/arxiv_2202_11520/TracelessDimTwo.lean` | `PosTracelessQCommutatorConjecture`, `frobenius_norm_sq_commutator_le_two_of_posTracelessQCommutatorConjecture`, `exists_mem_unitaryGroup_star_mul_mul_eq_hollowFinTwo`, `hollowFinTwo_bw_gap_nonneg`, `l2_opNorm_sq_qCommutatorKronecker_le_of_trace_eq_zero_fin_two`, `frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_fin_two`, `exists_trace_eq_zero_ne_zero_frobenius_norm_sq_qCommutator_eq_fin_two` |
| Section 3: Remark 1 ($\mathfrak{sl}_2(\mathbb{C})$ / complex Pauli expansion, Eqs. (20)–(22)) and Remark 2 (traceless rank-one SVD normal form and bound) | `Papers/arxiv_2202_11520/TracelessRemarks.lean` | `pauliComplex`, `qCommutator_pauliComplex`, `frobenius_norm_sq_qCommutator_le_of_both_trace_eq_zero_fin_two`, `exists_mem_unitaryGroup_star_mul_mul_eq_single_of_trace_eq_zero_of_rank_eq_one`, `frobenius_norm_sq_qCommutator_le_of_trace_eq_zero_of_rank_eq_one` |
| Section 3: Negative-$q$ traceless diagonal family, $g(n)$, roots $[q_{\min}(n), q_{\max}(n)]$, Conjecture 2, $n = 2$ proof, and sharpness (Eqs. (23)–(26), Conjecture 2) | `Papers/arxiv_2202_11520/TracelessNegative.lean` | `tracelessDiagCounterexample`, `tracelessNegFactor`, `tracelessQMin`, `tracelessQMax`, `one_add_sq_lt_tracelessNegFactor_mul_iff_mem_Ioo`, `frobenius_norm_sq_qCommutator_tracelessDiagCounterexample_gt_of_mem_Ioo`, `NegTracelessQCommutatorConjecture`, `negTracelessQCommutatorConjectureAt_two`, `exists_trace_eq_zero_ne_zero_frobenius_norm_sq_eq_max` |
| Top-level paper export | `Papers/arxiv_2202_11520.lean` | Re-exports all six modules above |
