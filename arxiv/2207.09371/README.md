# Polynomial Threshold Functions for Decision Lists (`arXiv:2207.09371`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Vladimir Podolskii and Nikolay V. Proskurin, *Polynomial Threshold Functions for Decision Lists*
(`arXiv:2207.09371`, DOI `10.4230/LIPIcs.ISAAC.2022.52`).

## Source & Attribution

- **Title**: *Polynomial Threshold Functions for Decision Lists*
- **Author(s)**: Vladimir Podolskii, Nikolay V. Proskurin
- **Copyright**: Copyright © 2022 Vladimir Podolskii, Nikolay V. Proskurin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09371 (`arXiv:2207.09371`); DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2022.52; Published (cs.CC, DOI 10.4230/LIPIcs.ISAAC.2022.52)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers.arxiv_2207_09371` (`Papers/arxiv_2207_09371.lean`): Root re-export module and
  non-degenerate joint non-vacuity witnesses (`oddMaxBit_nondegenerate_ptf_witness`,
  `decisionList_nondegenerate_witness`).
- `Papers.arxiv_2207_09371.Defs` (`Papers/arxiv_2207_09371/Defs.lean`): Polynomial $\ell_1$-weight
  (`polyWeight`, `mvPolyWeight`), Hamming balls (`hammingBall`), integer PTFs (`ComputesOn`,
  `IsIntPTFOn`, plus bridge `IsIntPTFOn.to_cslib_isPTF` to `Cslib.BitString.IsPTF`), pointwise
  $\varepsilon$-approximation (`EpsApproxOn`, `HasEpsApproxOn`), literals (`Literal`), decision lists
  (`DecisionList`), modified decision lists (`ModifiedDecisionList`), literal deduplication
  (`dedupRules`), and $\mathrm{ODD\text{-}MAX\text{-}BIT}_n$ (`oddMaxBit`, `oddMaxBitDecisionList`).
- `Papers.arxiv_2207_09371.ChebyshevBounds` (`Papers/arxiv_2207_09371/ChebyshevBounds.lean`):
  Chebyshev closed form `\eqref{chebyshev}`, Claims ,
  , and , binomial identities, and integer
  denominator-clearing helpers (`ClearedBy`).
- `Papers.arxiv_2207_09371.ChebyshevApprox` (`Papers/arxiv_2207_09371/ChebyshevApprox.lean`):
  Unconditional proof of Theorem  (`exists_univariate_approximator`).
- `Papers.arxiv_2207_09371.BooleanCube` (`Papers/arxiv_2207_09371/BooleanCube.lean`):
  Counterexamples to literal $p(0^n) = 0$ on negated-literal lists, shared approximation core
  (`approx_modifiedDecisionList_core`), Theorem , and shared-constant and
  standard Corollary .
- `Papers.arxiv_2207_09371.OptimalPTF` (`Papers/arxiv_2207_09371/OptimalPTF.lean`): Appendix A
  block decomposition proving Theorem , Klivans–Servedio Theorem 7, degree-1 PTF
  fallback, Corollary , and the $O(n^{1/3})$-degree /
  $2^{O(n^{1/3}\log n)}$-weight corollary.
- `Papers.arxiv_2207_09371.HammingBall` (`Papers/arxiv_2207_09371/HammingBall.lean`): Section 4.1
  Hamming-ball approximation theorem and Corollary , Section 4.2 Hamming-ball
  $\mathrm{ODD\text{-}MAX\text{-}BIT}_n$ weight lower bound (Theorem ), and Beigel's
  full-cube lower bound (Theorem ).
- `Papers.arxiv_2207_09371.OnlineLearning` (`Papers/arxiv_2207_09371/OnlineLearning.lean`):
  Generic Balanced Winnow (`balancedWinnow`, `mistakes_balancedWinnow_le`), signed monomial features
  (`MonomialFeature`, `card_monomialFeature_le`), Expanded-Winnow (`expandedWinnow`, Theorem
  ), and the online-learning corollaries on $\{0, 1\}^n$ and
  $\{0, 1\}^n_{\le k}$.

## Source Claim to Lean Declaration Mapping

All declarations live in `namespace Papers.arxiv_2207_09371`.

| Paper item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Definition of PTF degree and weight (§1, lines 43–45; §2, line 98) | `polyWeight`, `mvPolyWeight`, `ComputesOn`, `IsIntPTFOn`, `IsIntPTFOn.to_cslib_isPTF` | Bridges directly to `Cslib.BitString.IsPTF` |
| Definition of decision list and modified decision list (§1, lines 55–61; §2, lines 90–100) | `Literal`, `Rule`, `DecisionList`, `ModifiedDecisionList`, `evalRules`, `dedupRules` | Full literal arithmetization $\tilde{\ell}$ |
| Definition of $\varepsilon$-approximation (§2, lines 103–105) | `EpsApproxOn`, `HasEpsApproxOn` | Over arbitrary $S \subseteq \{0, 1\}^n$ |
| Equation `\eqref{chebyshev}` (§2, line 116) | `eval_chebyshevT_closed_form` | Uses Mathlib `Polynomial.Chebyshev.T` |
| Claim  (§2, lines 120–122) | `chebyshev_lower_bound` | Recalls `Polynomial.Chebyshev.one_add_sq_mul_le_eval_T` |
| Claim  (§2, lines 123–125) | `chebyshev_upper_bound` | Proved directly from `eval_chebyshevT_closed_form` |
| Claim  (§2, lines 131–133) | `chebyshev_weight_int_le`, `chebyshev_weight_real_le` | $|||T_d||| \le 2^{2d}$ over $\mathbb{Z}$ and $\mathbb{R}$ |
| Theorem  (§2, lines 136–138) | `balancedWinnow`, `mistakes_balancedWinnow_le`, `expandedWinnow`, `expandedWinnow_mistakeBound` | Uses `Cslib.MachineLearning.OnlineLearning.MistakeBound`; see note below on $O(W^2 d \log n)$ |
| Klivans–Servedio Theorem 7 (§3, lines 142–144) | `klivans_servedio_decisionList_ptf` | Deduced from `optimal_decisionList_ptf` |
| Theorem  (§3, lines 150–156) | `exists_univariate_approximator` | Unconditional Sherstov-style construction with degree, weight, and denominator bounds |
| Theorem  (§3, lines 176–178) | `approximate_modifiedDecisionList`, `modifiedDecisionList_approx_zero_counterexample` | Sharp vanishing repair; see Formalization Notes |
| Corollary  (§3, lines 194–196) | `ptf_modifiedDecisionList`, `ptf_modifiedDecisionList_sharedC`, `modifiedDecisionList_ptf_zero_counterexample` | Sharp vanishing repair; see Formalization Notes |
| Theorem  (§3, lines 202–204; Appendix A, lines 309–328) | `optimal_decisionList_ptf` | Full Appendix A block decomposition |
| Corollary  (§3, lines 206–208) | `optimal_deg_decisionList_ptf`, `decisionList_degree_one_ptf` | Full trade-off for $1 \le d < \sqrt{n}$ |
| Definition of $\mathrm{ODD\text{-}MAX\text{-}BIT}_n$ (§3, lines 211–213) | `oddMaxBit`, `oddMaxBitDecisionList`, `oddMaxBitDecisionList_eval` | Verified as a length-$n$ decision list |
| Theorem  (§3, lines 214–216) | `beigel_oddMaxBit_weight_lower_bound` | Deduced from `oddMaxBit_hammingBall_weight_lower_bound` |
| Corollary (§3, lines 221–223) | `cube_root_decisionList_ptf` | Degree $O(n^{1/3})$, weight $2^{O(n^{1/3}\log n)}$ |
| Corollary (§3, lines 227–229) | `learn_decisionLists_booleanCube` | $n^{O(n^{1/3})}$ features, $2^{O(n^{1/3}\log n)}$ mistake bound |
| Theorem (§4.1, lines 239–241) | `approximate_modifiedDecisionList_hammingBall`, `modifiedDecisionList_hammingBall_zero_counterexample` | Sharp vanishing repair; see Formalization Notes |
| Corollary  (§4.1, lines 251–253) | `ptf_decisionList_hammingBall` | Degree $O(\sqrt{k})$, weight $n^{O(\sqrt{k})}$ |
| Corollary (§4.1, lines 262–264) | `learn_decisionLists_hammingBall` | $n^{O(\sqrt{k})}$ features, $n^{O(\sqrt{k})}$ mistake bound |
| Theorem  (§4.2, lines 270–272) | `oddMaxBit_hammingBall_weight_lower_bound_nat`, `oddMaxBit_hammingBall_weight_lower_bound` | Uses `Cslib.QueryComplexity.card_le_six_mul_approxDegree_threshold_one_right_sq` |

## Upstream Reuse

This formalization builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier`
declarations:

- `Mathlib`: `Polynomial.Chebyshev.T`, `MvPolynomial`, `Real.rpow`, `Real.log`, `Real.arcsin`,
  `Real.cos`, `Real.sin`, `Nat.sqrt`.
- `Cslib` and `CslibFrontier`:
  - `Cslib.BitString`, `Cslib.BitString.bitVal`, `Cslib.BitString.signVal`,
    `Cslib.BitString.weight`, `Cslib.BitString.bitPoint`, `Cslib.BitString.IsPTF`,
    `Cslib.BitString.lowDegree`, `Cslib.BitString.card_filter_card_le_le_pow`, `Cslib.threshold`.
  - `Polynomial.Chebyshev.one_add_sq_mul_le_eval_T` and
    `Cslib.QueryComplexity.card_le_six_mul_approxDegree_threshold_one_right_sq` from
    `CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or`.
  - `Cslib.MachineLearning.OnlineLearning.MistakeBound.OnlineLearner`, `mistakes`, `mistakesFrom`,
    `Realizable`, `mistakeBound`, and `Cslib.MachineLearning.PACLearning.ConceptClass`.

## Formalization Notes

1. **Vanishing condition on modified decision lists (`main.tex:177`, `main.tex:195`, `main.tex:240`,
   `arXiv:2207.09371`)**:
   The compiled statements of Theorem  (`main.tex:177`), Corollary
    (`main.tex:195`), and the Hamming-ball approximation theorem (`main.tex:240`)
   conclude with the literal requirement $p(0^n) = 0$. When a modified decision list contains a
   negated literal, however, $0^n$ can satisfy a rule; for instance, for every $n \ge 1$, the
   length-1 modified decision list $L = ((\neg x_0, +1))$ evaluates to $L(0^n) = 1$, so no
   $\varepsilon$-approximator ($\varepsilon < 1$) and no PTF computing $L$ can satisfy
   $p(0^n) = 0$. We verify this under standard Lean axioms via three public counterexamples:
   - `Papers.arxiv_2207_09371.modifiedDecisionList_approx_zero_counterexample`
   - `Papers.arxiv_2207_09371.modifiedDecisionList_ptf_zero_counterexample`
   - `Papers.arxiv_2207_09371.modifiedDecisionList_hammingBall_zero_counterexample`

   The sharp condition established by the construction $p(x) = \sum_i b_i \tilde{\ell}_i(x) p_i(x)$
   is `∀ x, L.evalInt x = 0 → MvPolynomial.eval (bitPoint x) p = 0` (i.e., $p(x) = 0$ whenever no
   literal of $L$ is satisfied by $x$, which specializes to $p(0^n) = 0$ for positive-literal
   lists). We prove this repaired vanishing condition in `approximate_modifiedDecisionList`,
   `ptf_modifiedDecisionList`, `ptf_modifiedDecisionList_sharedC`, and
   `approximate_modifiedDecisionList_hammingBall`, and verify that it suffices verbatim for
   Appendix A (`main.tex:317–327`), Theorem , Corollary , and all
   downstream results.

2. **Expanded-Winnow mistake bound parameters (`main.tex:136–138`, `arXiv:2207.09371`)**:
   Theorem  cites Klivans and Servedio's Expanded-Winnow theorem
   (*J. Mach. Learn. Res.* 2006, Theorem 2) and prints the mistake bound as
   $O(W \cdot d^2 \cdot \log n)$. In Klivans and Servedio's Expanded-Winnow analysis (Balanced
   Winnow over the $O(n^d)$ signed multilinear monomials of degree at most $d$ with margin
   $\gamma = 1/W$), the mistake bound scales as $O(W^2 \cdot d \cdot \log n)$ (quadratic in $W$ and
   linear in $d$). Our `Papers.arxiv_2207_09371.expandedWinnow_mistakeBound` formalizes this
   explicit Expanded-Winnow bound $\lfloor 8 W^2 (d \ln(n + 1) + \ln 2) \rfloor$ over at most
   $2(n + 1)^d$ signed monomial features; both online-learning corollaries
   (`Papers.arxiv_2207_09371.learn_decisionLists_booleanCube` and
   `Papers.arxiv_2207_09371.learn_decisionLists_hammingBall`) follow unchanged since squaring
   $W = 2^{O(n^{1/3}\log n)}$ or $W = n^{O(\sqrt{k})}$ only adjusts the constant factor in the
   exponent. Note also that `Cslib.MachineLearning.OnlineLearning.MistakeBound.OnlineLearner`
   models predictions over $\mathbb{R}$ without a bit-complexity clock, so per-example update
   complexity is represented structurally by the explicit feature-space cardinality bound
   `Fintype.card (MonomialFeature n d) ≤ 2 * (n + 1) ^ d` (`card_monomialFeature_le`).
