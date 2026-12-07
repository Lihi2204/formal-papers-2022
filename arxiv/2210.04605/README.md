# Formalization of `arXiv:2210.04605`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mehdi Hassani and Mohammadreza Esfandiari, *On the geometric mean of the
values of positive multiplicative arithmetical functions*.

## Source & Attribution

- **Title**: *On the geometric mean of the values of positive multiplicative arithmetical functions*
- **Author(s)**: Mehdi Hassani, Mohammadreza Esfandiari
- **Copyright**: Copyright © 2022 Mehdi Hassani, Mohammadreza Esfandiari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04605 (`arXiv:2210.04605v2`); DOI: https://doi.org/10.46298/cm.10133; Communications in Mathematics, Volume 31 (2023), Issue 1 (October 18, 2022) cm:10133
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, identity, proposition, theorem, and corollary in
`CiM-728-Hassani_Esfandiari.tex` is formalized in Lean 4 without
`sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with no
additional axioms (`megatheorem`s, `RH`, or `GRH`).

Notes on canonical representation and scope:

- The geometric mean $G_f(n) = (\prod_{k=1}^n f(k))^{1/n}$ and the square-free kernel
  $\kappa(n) = \prod_{p \mid n} p$ use the shared carriers `ArithmeticFunction.geomMean` and
  `ArithmeticFunction.radical`.
- Statements indexed by an integer expansion order $r \ge 1$ in the source paper are proved for all
  `r : ℕ` (at `r = 0` the correction sum over `Finset.Icc 1 0` is empty).
- Proposition 2.1 (`prop_S2_expansion`) and Corollary 1.2 (`corollary_squarefree_kernel_geom_mean`)
  hold unconditionally with computable coefficients `c j = 0` via the sharper $O(\sqrt{n} \log n)$
  bound `sumS2_sub_asymptotic`.
- Zero source discrepancies were found; see [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2210_04605.lean`](Papers/arxiv_2210_04605/): top-level export module importing the
  three paper submodules.
- [`Defs.lean`](Papers/arxiv_2210_04605/Defs.lean): auxiliary prime sums $S_1, S_2, S_3$, constants $C_Q, \eta_0, \varrho_f$,
  and exact prime-power logarithmic identities.
- [`SumEstimates.lean`](Papers/arxiv_2210_04605/SumEstimates.lean): asymptotic expansions for $S_1, S_2, S_3$, absolute
  convergence of $C_Q$, and Theorem 1.3.
- [`MainTheorems.lean`](Papers/arxiv_2210_04605/MainTheorems.lean): exponential Taylor expansion, Euler product convergence
  for $\varrho_f$, Theorem 1.1, Corollary 1.2, and non-vacuity witnesses.
- [Formalization Notes](#formalization-notes): errata log (`None.`).

Shared supporting foundations:

- `PaperLib/NumberTheory/ArithmeticFunction/StronglyMultiplicative.lean`
- `PaperLib/NumberTheory/ArithmeticFunction/OmegaAsymptotic.lean`
- `PaperLib/NumberTheory/EulerProduct/MertensFirst.lean`

## Source Correspondence

| Source reference (`CiM-728-Hassani_Esfandiari.tex`) | Lean declaration (`Papers.arxiv_2210_04605`) |
| --- | --- |
| Section 1, Eq. `(1)` (`nGn-key`, lines 68–76) | `mul_log_geomMean_eq_sum_prime_pow`, `mul_log_geomMean_eq_sum_prime_add_prime_pow` |
| Section 1, Eq. `(2)` (`nGn-key-strong`, lines 78–80) | `mul_log_geomMean_stronglyMultiplicative` |
| Section 1, Theorem 1.1 (`strong-mult-gem-mean-thm`, lines 83–99) | `constRho`, `multipliable_rho_factor`, `constRho_eq_exp_constCQ`, `theorem_strong_mult_geom_mean`, `theorem_strong_mult_geom_mean_mul`, `nonvacuity_strong_mult_geom_mean` |
| Section 1, Corollary 1.2 (`sq-ker-gem-mean-cor`, lines 101–108) | `corollary_squarefree_kernel_geom_mean` |
| Section 1, Theorem 1.3 & Eqs. `(3)–(4)` (`sum-Q-thm`, `eta-0`, `CQ`, lines 112–126) | `constCQ`, `constEta0`, `summable_constCQ`, `theorem_sum_Q`, `nonvacuity_theorem_sum_Q` |
| Section 2, breakup & $S_1, S_2, S_3$ (lines 130–141) | `sumS1`, `sumS2`, `sumS3`, `sum_primesLE_div_mul_log_Q_eq` |
| Section 2, Eq. `(omega)` & $\sum_{k \le n} \omega(k) = S_1(n)$ (lines 143–152) | `sum_Icc_cardDistinctFactors_eq_sumS1` |
| Section 2, Eqs. `(Ro-approx-Diac)`, `(aj)`, `(S1(n)-expan)` (lines 153–164) | `avg_omega_asymptotic_expansion`, `saffariCoeff_one_eq`, `sumS1_asymptotic_expansion` |
| Section 2, Proposition 2.1 (`S2(n)-expan-prop`, lines 167–171, 181–303) | `sum_Icc_log_radical_eq_sumS2`, `sumS2_sub_asymptotic`, `prop_S2_expansion` |
| Section 2, Proposition 2.2 (`S3(n)-expan-prop`, lines 173–177, 306–340) | `prop_S3_expansion` |
| Section 2, Eq. `(exp-sum)` & proofs (lines 342–359) | `exp_asymptotic_poly`, `mul_log_geomMean_radical_eq_sumS2` |

## Verification

```bash
lake build
lake exe runLinter --no-build 'Papers.arxiv_2210_04605.Defs' 'Papers.arxiv_2210_04605.SumEstimates' 'Papers.arxiv_2210_04605.MainTheorems'
lake exe module-system 'Papers.arxiv_2210_04605' 'Papers.arxiv_2210_04605.Defs' 'Papers.arxiv_2210_04605.SumEstimates' 'Papers.arxiv_2210_04605.MainTheorems'
lake exe axioms --module 'Papers.arxiv_2210_04605' 'Papers.arxiv_2210_04605.Defs' 'Papers.arxiv_2210_04605.SumEstimates' 'Papers.arxiv_2210_04605.MainTheorems'
```

## Formalization Notes

Source: Mehdi Hassani and Mohammadreza Esfandiari, *On the geometric mean of the values of positive
multiplicative arithmetical functions*, Communications in Mathematics 31 (2023), no. 1, 21–31
(`arXiv:2210.04605`, DOI `10.46298/cm.10133`).
