# Counterexamples to a Conjecture of Dombi in Additive Number Theory (`arXiv:2212.12473`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Jason P. Bell and Jeffrey Shallit, *Counterexamples to a Conjecture of Dombi in Additive Number Theory* (`arXiv:2212.12473`, submitted 2022-12-23, v2 2022-12-28; `main.tex`).

## Source & Attribution

- **Title**: Counterexamples to a Conjecture of Dombi in Additive Number Theory
- **Authors**: Jason P. Bell, Jeffrey Shallit
- **Source**: [https://arxiv.org/abs/2212.12473](https://arxiv.org/abs/2212.12473) (`arXiv:2212.12473v3`, submitted 2022-12-23, v2 2022-12-28)
- **Copyright**: Copyright © 2022 Jason P. Bell and Jeffrey Shallit (original preprint).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided as-is and without warranties of any kind, to the extent permitted under Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv_2212_12473.lean` and `Papers/arxiv_2212_12473/*.lean`) together with `Papers/arxiv_2212_12473/README.md` are an AI-generated adaptation translating and formalizing the mathematical definitions, theorem statements, tables, automata, linear representations, and proofs of the preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

- **Scope**: All compiled mathematical content from Sections 1–4 of `main.tex` is formalized directly inside `namespace Papers.arxiv_2212_12473` on canonical types (`Set ℕ`, `PowerSeries ℤ`, `TauCeti.DFAO`, `TauCeti.LinearRep`, `TauCeti.IsAutomatic`, `TauCeti.IsRegularSeq`), including:
  - the general asymptotic criterion (Theorem 1, both exact with `0 ∉ F` and sharp without the unused `0 ∉ F` assumption),
  - the `b`-regularity and Bell–Hare–Shallit census dichotomy results for automatic sets,
  - the explicit forbidden set $F = \{2^{m + 2} - 1 \mid m \in \mathbb{N}\}$ and $A = \mathbb{N} \setminus F$,
  - the exact `28`-state binary DFAO (Table 2) and rank-`10` rational linear representation `(v, γ, w)`,
  - Table 1 (`0 ≤ n ≤ 17`),
  - global strict monotonicity for `k = 3` and all `k ≥ 3` (Theorem 2 and the `k = 4` Remark 3), and
  - the unconditional refutation `Papers.arxiv_2212_12473.not_dombiConjecture` of Dombi's conjecture.
- **Reusable infrastructure**: Built on `PaperLib.Combinatorics.Additive.CompositionCount`, `PaperLib.Computability.AutomaticSequence.RegularSequence`, and `PaperLib.Computability.AutomaticSequence.SparseDichotomy`.
- **Formalization notes**: One reversed inequality direction in Section 4 (`main.tex` lines 403–404) and the redundant `0 ∉ F` assumption in Section 2 (Theorem 1) are documented below in `## Formalization Notes`.

## Formalization Notes

### Reversed Inequality in Section 4 Lower Bound

- **Compiled source location**: `main.tex`, Section 4, lines 401–406 (`arXiv:2212.12473`, submitted 2022-12-23, v2 2022-12-28):
  > "It is easy to see that $0 \le g(n) \le 2$ and $0 \le h(n) \le 6$ for all $n$. Hence for $n \ge 1$ we have $d(n) \le n + 1 - 3 \lfloor \log_2(n+1) \rfloor - 3$, which by standard estimates is positive for $n \ge 12$."
- **Statement discrepancy**: Substituting $g(n) \ge 0$, $h(n) \le 6$, and $h(n - 1) \ge 0$ into the identity
  $d(n) = (n + 1) - 3 \lfloor \log_2(n + 1) \rfloor + 3 + 3 g(n) - (h(n) - h(n - 1))$
  gives a **lower** bound rather than an upper bound:
  $$d(n) \ge n + 1 - 3 \lfloor \log_2(n + 1) \rfloor - 3 \qquad (n \ge 1).$$
  The printed inequality $d(n) \le n + 1 - 3 \lfloor \log_2(n + 1) \rfloor - 3$ is false already at $n = 1$ (where $d(1) = 2$ and $1 + 1 - 3 \lfloor \log_2 2 \rfloor - 3 = -4$), and fails for every $n \ge 1$ since $3 + 3g(n) - h(n) + h(n-1) \ge -3$. Moreover, an upper bound on $d(n)$ would not imply positivity of $d(n)$ for $n \ge 12$.
- **Lean counterexample**: `Papers.arxiv_2212_12473.not_forall_compCountDiff_three_dombiExample_le` in [`ExplicitExample.lean`](Papers/arxiv_2212_12473/ExplicitExample.lean) proves
  $$\neg \forall n \ge 1,\quad \mathrm{compCountDiff}\; 3\; \mathrm{dombiExample}\; n \le (n + 1 : \mathbb{Z}) - 3 \lfloor \log_2(n + 1) \rfloor - 3$$
  using $n = 1$, where $\mathrm{compCountDiff}\; 3\; \mathrm{dombiExample}\; 1 = 2 > -4$.
- **Repaired statement**: `Papers.arxiv_2212_12473.le_compCountDiff_three_dombiExample` in [`ExplicitExample.lean`](Papers/arxiv_2212_12473/ExplicitExample.lean) proves the valid lower bound
  $$(n + 1 : \mathbb{Z}) - 3 \lfloor \log_2(n + 1) \rfloor - 3 \le \mathrm{compCountDiff}\; 3\; \mathrm{dombiExample}\; n \qquad (1 \le n),$$
  from which `Papers.arxiv_2212_12473.pos_compCountDiff_three_dombiExample_of_twelve_le` establishes $0 < d(n)$ for all $n \ge 12$.

### Unused Hypothesis in Section 2 General Criterion

- In Section 2 (Theorem 1, `main.tex`, lines 170–182), the assumption $0 \notin F$ is not needed for **eventual** strict monotonicity of $n \mapsto r(k, \mathbb{N} \setminus F, n)$ (since $0 \notin F$ only affects small $n$ or global strict monotonicity from $n = 0$, whereas $A(X) = (1 - X)^{-1} - F(X)$ holds identically for every $F \subseteq \mathbb{N}$). `Papers.arxiv_2212_12473.eventually_strictMono_compCount_compl_of_natCount_isLittleO` in [`GeneralConstruction.lean`](Papers/arxiv_2212_12473/GeneralConstruction.lean) omits the redundant condition `0 ∉ F` and therefore strictly generalizes the stated criterion, while `Papers.arxiv_2212_12473.eventually_strictMono_compCount_compl_of_zero_notMem_natCount_isLittleO` records the exact 1-to-1 statement with `0 ∉ F`. (For the concrete set `Papers.arxiv_2212_12473.dombiForbidden`, `Papers.arxiv_2212_12473.zero_notMem_dombiForbidden` and `Papers.arxiv_2212_12473.zero_mem_dombiExample` are also proved separately in [`ExplicitAutomaton.lean`](Papers/arxiv_2212_12473/ExplicitAutomaton.lean).)

## Module Structure and Source Correspondence

- Umbrella module: [`Papers/arxiv_2212_12473.lean`](Papers/arxiv_2212_12473/) (`Papers.arxiv_2212_12473`).

| Module | Source section (`main.tex`) | Key Lean declarations (`Papers.arxiv_2212_12473.*`) |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2212_12473/Defs.lean) | Sections 1–4 shared definitions | `DombiConjecture`, `compCountDiff`, `dombiForbidden`, `dombiForbidden0`, `dombiExample`, `dombiU`, `dombiEFormula`, `dombiAutE`, `dombiRepG0Int`, `dombiRepG1Int`, `dombiRepWInt`, `dombiRepE` |
| [`GeneralConstruction.lean`](Papers/arxiv_2212_12473/GeneralConstruction.lean) | Sections 1–2 (lines 98–212, Eq. (1), Theorem 1) | `dombiConjecture_iff_ssubset`, `dombiConjecture_iff_eventually_le_succ`, `one_sub_X_mul_indicatorSeries_compl_pow`, `sum_range_compCount_le_natCount_pow`, `abs_coeff_mk_one_pow_mul_indicatorSeries_pow_le`, `abs_coeff_one_sub_X_mul_indicatorSeries_pow_le`, `eventually_strictMono_compCount_compl_of_natCount_isLittleO`, `eventually_strictMono_compCount_compl_of_zero_notMem_natCount_isLittleO`, `not_dombiConjecture_of_infinite_natCount_isLittleO` |
| [`AutomaticSets.lean`](Papers/arxiv_2212_12473/AutomaticSets.lean) | Section 3 (lines 214–276) | `isRegularSeq_compCount`, `isRegularSeq_compCountDiff`, `exists_linearRep_compCountDiff_eval_digits`, `isAutomatic_compCountDiff_of_finite_range`, `natCount_dichotomy_of_isAutomatic`, `dfao_sparse_dichotomy`, `decidableNatCountIsBigOLogPow`, `decidableFrequentlyRpowLeNatCount`, `eventually_strictMono_compCount_compl_of_isBigO_log_pow`, `eventually_strictMono_compCount_compl_of_isSparse_dfao`, `not_dombiConjecture_of_infinite_isSparse_dfao` |
| [`ExplicitAutomaton.lean`](Papers/arxiv_2212_12473/ExplicitAutomaton.lean) | Section 4 (lines 277–498, Table 2) | `natCount_dombiForbidden`, `ncard_powTwo_Ioc_eq_log`, `compCount_two_dombiForbidden_even`, `compCount_three_dombiForbidden_odd`, `dombiAutE_output_eval`, `isAutomatic_dombiEFormula`, `compCount_two_dombiForbidden_le`, `compCount_three_dombiForbidden_le`, `compCount_two_dombiForbidden_ten`, `compCount_three_dombiForbidden_25` |
| [`ExplicitLinearRep.lean`](Papers/arxiv_2212_12473/ExplicitLinearRep.lean) | Section 4 (lines 337–393, rank-10 linear rep) | `dombiRepE_eval`, `dombiRepE_computes` |
| [`ExplicitExample.lean`](Papers/arxiv_2212_12473/ExplicitExample.lean) | Section 4 (lines 277–498, Table 1, Theorem 2, Remark 3) | `one_sub_X_mul_indicatorSeries_dombiExample_cube`, `compCountDiff_three_dombiExample_eq_aut`, `compCountDiff_three_dombiExample_linearRep`, `le_compCountDiff_three_dombiExample`, `not_forall_compCountDiff_three_dombiExample_le`, `pos_compCountDiff_three_dombiExample_of_twelve_le`, `compCount_three_dombiExample_table`, `compCountDiff_three_dombiExample_table`, `strictMono_compCount_three_dombiExample`, `strictMono_compCount_dombiExample`, `strictMono_compCount_four_dombiExample`, `exists_coinfinite_strictMono_compCount_four`, `not_dombiConjecture` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2212_12473
```
