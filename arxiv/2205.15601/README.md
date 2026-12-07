# Linear independence of certain numbers in the base-$b$ number system (`arXiv:2205.15601v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Shintaro Murakami and Yohei Tachiya,
*"Linear independence of certain numbers in the base-$b$ number system"*, `arXiv:2205.15601v2`
(published in *Archiv der Mathematik*, 2023, DOI `10.1007/s00013-023-01919-1`), matching the
compiled source `main.tex`.

## Source & Attribution

- **Title**: *Linear independence of certain numbers in the base-$b$ number system*
- **Author(s)**: Shintaro Murakami, Yohei Tachiya
- **Copyright**: Copyright © 2022 Shintaro Murakami, Yohei Tachiya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.15601 (`arXiv:2205.15601v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and foundations

All theorems, lemmas, corollaries, and formalizable remarks in the paper are proved in Lean under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external or
domain-specific axiom extensions. In particular:

- **Finiteness of exponential-free power differences** ($i_0 x^{j_0} - i y^j = \pm u$ for
  $\max\{j_0, j\} \ge 3$ and quadratic forms when $i_0 i$ is square) and **infinitude of Pell
  solutions** are proved in `PaperLib.NumberTheory.Diophantine.PowerDifference` via splitting
  fields, Selmer-group reduction, and the $S$-unit / Thue–Mahler finiteness machinery.
- **Schur congruence prime lifting** uses Cassels' $p$-adic / modular embedding for nonconstant
  polynomials over $\mathbb{Z}$ from `PaperLib.NumberTheory.Padics.CasselsEmbedding` combined
  with Hensel lifting modulo $p^2$.
- **Jacobi theta values** $\vartheta_3(1/b^i)$ and $\vartheta_4(1/b^i)$ are connected directly to
  `Real.jacobiTheta₃`, `Real.jacobiTheta₄`, and `Real.riemannPsi` from
  `PaperLib.NumberTheory.ModularForms.JacobiTheta` evaluated at $x = i \log b / \pi$.

Literature citations to third-party transcendence and algebraic-independence results in Remark 1.1
(`main.tex`, lines 295–311) and lines 334–341 are outside the scope
of theorems proved in the paper itself.

## Formalization Notes

In `main.tex` (`arXiv:2205.15601v2`), two formal theorem environments
omit regularity hypotheses that are stated in the abstract and surrounding prose and used in the
proofs:

1. **Coefficient boundedness in Eq. (1.2) (`main.tex:234-242`, defining $f_{i,j}(z)$) and
   Theorem 1.2 (`main.tex:247-256`, the linear-independence statement)**: In lines 234–240,
   $a_{i,j}(n)$ is introduced merely as "a nonzero integer-valued function on $S_{i,j}$" and
   Theorem 1.2 repeats only this assumption via Eq. (1.2) (note that Eq. (1.2) is the series
   definition of $f_{i,j}(z)$ in Section 1, distinct from Theorem 1.2 itself), whereas the
   abstract (`main.tex:134`) specifies that $a_{i,j}(n)$ are bounded on $S_{i,j}$ and the Section 2
   proof (`main.tex:575-580`) uses $C_1 := \max_{i,j}\{|a_{i,j}(n)| \mid n \in S_{i,j}\}$ in the
   tail estimate. Without boundedness, $f_{i,j}(z) = \sum_{n \in S_{i,j}} a_{i,j}(n) z^{in^j}$
   need not converge on $|z| < 1$ (for instance, $a_{i,j}(n) = b^{in^j}$ diverges for
   $|z| \ge 1/b$), and even when $f_{i,j}(z)$ converges on the entire open unit disk $|z| < 1$,
   taking $S_{i,j} = \mathbb{N}_{\ge 1}$, $a_{1,2}(n) = 2(b^{2n-1} - 1)$, and $a_{i,j}(n) = 1$ for
   $(i, j) \neq (1, 2)$ satisfies every prime-progression, infinitude, nonzero-integer, and
   unit-disk convergence hypothesis while telescoping at $z = 1/b$ to $f_{1,2}(1/b) = 2 \in \mathbb{Q}$.
   - **Formal counterexample**: `Papers.arxiv_2205_15601.erratum_thm1_unbounded_counterexample`
     in `Papers/arxiv_2205_15601/Errata.lean` proves for every integer $b \ge 2$ that `a 1 2` is
     nonzero on `Set.Ici 1`, `lacunaryPowerSeries` converges for all `‖z‖ < 1`,
     `lacunaryBaseSeries b (S 1 2) (a 1 2) 1 2 = 2`, and `{1, f_{i,j}(1/b)}` is $\mathbb{Q}$-linearly
     dependent both as an indexed family and as a subset of $\mathbb{R}$.
   - **Repaired statements**: `Papers.arxiv_2205_15601.linearIndependent_lacunaryBaseSeries_primesInAP`
     and `Papers.arxiv_2205_15601.linearIndepOn_lacunaryBaseSeries_primesInAP` in
     `Papers/arxiv_2205_15601/TheoremOne.lean` restore the boundedness hypothesis
     `(ha_bdd : ∀ i j, 1 ≤ i → 2 ≤ j → ∃ C : ℕ, ∀ n ∈ S i j, |a i j n| ≤ (C : ℤ))`, and
     `Papers.arxiv_2205_15601.summable_lacunaryPowerSeries` /
     `Papers.arxiv_2205_15601.summable_lacunaryBaseSeries` in `Papers/arxiv_2205_15601/Defs.lean`
     explicitly assume boundedness of `a` on `S`.

2. **Subset infinitude and coefficient boundedness in Theorem 1.3 (`main.tex:357-379`)**: The
   formal theorem environment quantifies "for any subsets $T_{i,j}$ $((i,j) \in \mathcal{A})$ of
   $\mathbb{N}$ and for any nonzero integer-valued functions $a_{i,j}(n)$ on $T_{i,j}$"
   (`main.tex:361-364`), omitting two hypotheses stated in the abstract and introductory prose
   (`main.tex:134, 143, 353-354`) and used in the Section 3 proof:
   - *Infinitude of $T_{i,j}$*: `main.tex:732` chooses an arbitrarily large $t \in T_{i_0,j_0}$ with
     $t > M$. Allowing finite subsets $T_{i,j}$ permits $\mathcal{A} = \{(1, 2)\}$, which satisfies
     conditions (i) and (ii), together with $T_{1,2} = \{1\}$ and $a_{1,2}(1) = 1$, giving
     $f_{1,2}(1/b) = 1/b \in \mathbb{Q}$ (`Papers.arxiv_2205_15601.erratum_thm3_finite_subset_counterexample`).
   - *Boundedness of $a_{i,j}$*: `main.tex:739` invokes the quantitative vanishing argument from
     Section 2 (`main.tex:575-580`), which relies on a uniform bound $|a_{i,j}(n)| \le C$ on
     $T_{i,j}$; taking $\mathcal{A} = \{(1, 2)\}$, $T_{1,2} = \mathbb{N}_{\ge 1}$, and
     $a_{1,2}(n) = 2(b^{2n-1} - 1)$ yields unit-disk convergence on $|z| < 1$ and $f_{1,2}(1/b) = 2 \in \mathbb{Q}$
     (`Papers.arxiv_2205_15601.erratum_thm3_unbounded_counterexample`).
   - **Repaired statements**: `Papers.arxiv_2205_15601.linearIndependent_lacunaryBaseSeries_iff`
     and `Papers.arxiv_2205_15601.linearIndepOn_lacunaryBaseSeries_iff` in
     `Papers/arxiv_2205_15601/TheoremThree.lean` quantify over infinite subsets `T p ⊆ Set.Ici 1`
     with `(T p).Infinite` and nonzero bounded integer functions `a p` on `T p`.

## Module layout

- `Papers/arxiv_2205_15601.lean`: umbrella module re-exporting all paper modules.
- `Papers/arxiv_2205_15601/Defs.lean`: definitions of $f_{i,j}(z)$
  (`Papers.arxiv_2205_15601.lacunaryPowerSeries`), $f_{i,j}(1/b)$
  (`Papers.arxiv_2205_15601.lacunaryBaseSeries`), sparse digit coefficients
  `Papers.arxiv_2205_15601.lacunaryDigit`, and unit-disk summability.
- `Papers/arxiv_2205_15601/Vanishing.lean`: quantitative base-$b$ digit-isolation vanishing lemma
  (`Papers.arxiv_2205_15601.vanishing_coeff_sum_at_isolated_exp`) and denominator-clearing
  reductions (`Papers.arxiv_2205_15601.linearIndependent_option_one_of_int`,
  `Papers.arxiv_2205_15601.linearIndepOn_insert_one_of_linearIndependent`).
- `Papers/arxiv_2205_15601/SchurCongruence.lean`: Lemma 2.1
  (`Papers.arxiv_2205_15601.exists_prime_gt_and_exists_modEq_sq`,
  `Papers.arxiv_2205_15601.infinite_setOf_prime_exists_modEq_sq`) and the simultaneous CRT +
  Dirichlet prime-in-progression isolation lemma
  (`Papers.arxiv_2205_15601.exists_prime_in_ap_isolated_power`).
- `Papers/arxiv_2205_15601/TheoremOne.lean`: Theorem 1.2
  (`Papers.arxiv_2205_15601.linearIndependent_lacunaryBaseSeries_primesInAP`,
  `Papers.arxiv_2205_15601.linearIndepOn_lacunaryBaseSeries_primesInAP`), Corollary 1.1
  ($\alpha_{i,j}$, $\beta_{i,j}$), unconditional generalization of Kumar's Theorem 1.1
  (`Papers.arxiv_2205_15601.linearIndependent_one_alphaLacunarySeries_const_pow`), Remark 1.1
  (Jacobi theta identities and $\mathbb{Q}$-linear independence), Corollary 1.2 (primes and
  squarefree integers), and a concrete intended-domain witness.
- `Papers/arxiv_2205_15601/TheoremThree.lean`: Theorem 1.3
  (`Papers.arxiv_2205_15601.linearIndependent_lacunaryBaseSeries_iff`,
  `Papers.arxiv_2205_15601.linearIndepOn_lacunaryBaseSeries_iff`), Corollary 1.3
  (arbitrary-subseries Kumar extension for $k \ge 3$), and a multi-element intended-domain
  witness.
- `Papers/arxiv_2205_15601/Errata.lean`: formal counterexamples
  (`Papers.arxiv_2205_15601.erratum_thm1_unbounded_counterexample`,
  `Papers.arxiv_2205_15601.erratum_thm3_finite_subset_counterexample`,
  `Papers.arxiv_2205_15601.erratum_thm3_unbounded_counterexample`).

## Source-to-Lean correspondence

| Compiled source reference (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Eq. (1.2), Eq. (2.8), Eq. (3.4) (lines 236–242, 534–549, 718–731) | `Papers.arxiv_2205_15601.lacunaryPowerSeries`, `Papers.arxiv_2205_15601.summable_lacunaryPowerSeries`, `Papers.arxiv_2205_15601.lacunaryBaseSeries`, `Papers.arxiv_2205_15601.summable_lacunaryBaseSeries`, `Papers.arxiv_2205_15601.lacunaryDigit`, `Papers.arxiv_2205_15601.lacunaryBaseSeries_eq_tsum_lacunaryDigit` | Unit-disk convergence assumes bounded `a` (see Formalization Notes). |
| Theorem 1.1 (lines 187–197) & Corollary 1.1 note (line 280) | `Papers.arxiv_2205_15601.linearIndependent_one_alphaLacunarySeries_const_pow`, `Papers.arxiv_2205_15601.linearIndepOn_one_alphaLacunarySeries_const_pow` | Strictly generalizes Theorem 1.1 by dropping $\sqrt[k]{a_r/a_{r'}} \notin \mathbb{Q}$. |
| Theorem 1.2 (lines 247–256) | `Papers.arxiv_2205_15601.linearIndependent_lacunaryBaseSeries_primesInAP`, `Papers.arxiv_2205_15601.linearIndepOn_lacunaryBaseSeries_primesInAP` | Restores boundedness of `a` (see Formalization Notes); drops unused `1 ≤ h` and `S ⊆ Ici 1` restrictions. |
| Corollary 1.1 (lines 261–278) | `Papers.arxiv_2205_15601.alphaLacunarySeries`, `Papers.arxiv_2205_15601.betaLacunarySeries`, `Papers.arxiv_2205_15601.linearIndependent_one_alphaLacunarySeries`, `Papers.arxiv_2205_15601.linearIndepOn_one_alphaLacunarySeries`, `Papers.arxiv_2205_15601.linearIndependent_one_betaLacunarySeries`, `Papers.arxiv_2205_15601.linearIndepOn_one_betaLacunarySeries` | Unconditional linear independence for `b ≥ 2`. |
| Remark 1.1 (lines 282–294) | `Papers.arxiv_2205_15601.alphaLacunarySeries_two_eq_riemannPsi`, `Papers.arxiv_2205_15601.alphaLacunarySeries_two_eq_jacobiTheta₃`, `Papers.arxiv_2205_15601.betaLacunarySeries_two_eq_jacobiTheta₄`, `Papers.arxiv_2205_15601.linearIndependent_one_jacobiTheta₃_inv_pow`, `Papers.arxiv_2205_15601.linearIndependent_jacobiTheta₃_inv_pow`, `Papers.arxiv_2205_15601.linearIndependent_one_jacobiTheta₄_inv_pow`, `Papers.arxiv_2205_15601.linearIndependent_jacobiTheta₄_inv_pow` | Evaluates real Jacobi theta at $x = i \log b / \pi$ (`q = 1 / b^i`). |
| Corollary 1.2 (lines 315–331) | `Papers.arxiv_2205_15601.gammaLacunarySeries`, `Papers.arxiv_2205_15601.linearIndependent_one_gammaLacunarySeries`, `Papers.arxiv_2205_15601.squarefreeLacunarySeries`, `Papers.arxiv_2205_15601.linearIndependent_one_squarefreeLacunarySeries` | Prime and positive squarefree index sets. |
| Theorem 1.3 (lines 357–379) | `Papers.arxiv_2205_15601.linearIndependent_lacunaryBaseSeries_iff`, `Papers.arxiv_2205_15601.linearIndepOn_lacunaryBaseSeries_iff` | Restores boundedness of `a` and infinitude of `T` (see Formalization Notes). |
| Corollary 1.3 (lines 386–398) | `Papers.arxiv_2205_15601.linearIndependent_one_lacunaryBaseSeries_const_pow_of_irrational`, `Papers.arxiv_2205_15601.linearIndepOn_one_lacunaryBaseSeries_const_pow_of_irrational` | Arbitrary infinite subseries for $k \ge 3$ under $k$-th root irrationality. |
| Lemma 2.1 (lines 422–452) | `Papers.arxiv_2205_15601.exists_prime_gt_and_exists_modEq_sq`, `Papers.arxiv_2205_15601.infinite_setOf_prime_exists_modEq_sq` | Uses Cassels' lemma and Hensel lifting mod $p^2$. |
| Section 2, Eq. (2.4)–Eq. (2.12) (lines 472–619) | `Papers.arxiv_2205_15601.exists_prime_in_ap_isolated_power`, `Papers.arxiv_2205_15601.vanishing_coeff_sum_at_isolated_exp` | CRT + Dirichlet isolation and quantitative base-$b$ vanishing criterion. |

## Verification

Build, lint, and module-system checks for the umbrella target:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2205_15601
```
