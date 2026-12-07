# A Robust Version of Hegedűs's Lemma, with Applications

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *A Robust Version of Hegedűs's Lemma, with Applications* by
Srikanth Srinivasan (`arXiv:2202.04982`, TheoretiCS 2 (2023)), proved solely under standard Lean
axioms with zero megatheorem axioms.

## Source & Attribution

- **Title**: *A Robust Version of Hegedűs's Lemma, with Applications*
- **Author(s)**: Srikanth Srinivasan
- **Copyright**: Copyright © 2023 Srikanth Srinivasan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.04982 (`arXiv:2202.04982v4`); DOI: https://doi.org/10.46298/theoretics.23.5; TheoretiCS, Volume 2 (February 24, 2023) theoretics:9143
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All paper declarations live in `namespace Papers.arxiv_2202_04982` and are re-exported by
`Papers/arxiv_2202_04982.lean` (module `Papers.arxiv_2202_04982`), building on upstream
Boolean-analysis carriers from `Cslib` and `CslibFrontier` (`Cslib.BitString`,
`Cslib.BooleanFunction`, `Cslib.BitString.weight`, `Cslib.BitString.weightLayer`,
`Cslib.BooleanFunction.IsSymmetric`, `Cslib.strictMajority`, `Cslib.threshold`,
`Cslib.BitString.lowDegree`, `Cslib.BitString.multilinearExtension`,
`Cslib.BitString.bernoulliAverage`, and `Cslib.BitString.card_agree_phaseChar_le`) and reusable
`PaperLib` leaves (`PaperLib.Probability.Concentration.BernoulliBernstein`,
`PaperLib.Computability.Circuit.BooleanDegreeClosure`,
`PaperLib.Computability.Circuit.HegedusLemma`,
`PaperLib.Computability.Circuit.ProbabilisticDegree`, and
`PaperLib.Computability.Circuit.SmolenskyLowerBound`):

| Module | Sections | Main declarations |
| :--- | :--- | :--- |
| `Preliminaries.lean` | §1, §2.1–2.4, App. A–B | `lemma_hegedus` (`lem:Hegedus`), `claim_remark1` (`clm:remark1`), `lemma_bernstein` (`lem:bernstein`), `spec`, `symPeriod`, `IsKBounded`, `boundedness`, `IsStandardDecomp`, `exists_standardDecomp`, `observation_decomp` & `not_observation_decomp_literal` (`obs:decomp`), `maj`, `thr`, `ethr`, `modFun`, `modZero`, `fact_pdeg_error_reduction`, `fact_pdeg_comp`, `fact_pdeg_sum` (`fac:pdeg`), `lemma_string` (`lem:string`), `corollary_string` (`cor:string`), `theorem_lucas` (`thm:lucas`), `corollary_lucas` (`cor:lucas`) |
| `LowWeightFilter.lean` & `UpperBounds.lean` | §2.2 | `theorem_ubd_stv_periodic`, `theorem_ubd_stv_bounded`, `theorem_ubd_stv` (`thm:ubd-STV`, items 1–3) |
| `SpecialCase.lean` & `MainLemma.lean` | §1, §3.1–3.4 | `nonzeroLayer`, `layerNonzeroProb`, `fact_int_set` (`fac:int-set`), `lemma_technical_binom` & `not_lemma_technical_binom_literal` (`lem:technical-binom`), `theorem_nie_wang` (`thm:NW`), `claim_q1` (`clm:Q1`), `claim_q2` (`clm:Q2`), `lemma_special_case` (`lem:Dij`), `lemma_special_case_upper` (`rem:negation`), `lemma_repetition` (`lem:repetition`), `lemma_main` (`lem:main`), `lemma_main_informal` (`lem:main-informal`), `lemma_alman_williams` (`lem:AW`), `theorem_tight` & `theorem_tight_asymptotic` (`thm:tight`), `lemma_main_extension` (`lem:main-extension`), `lemma_main_nonvacuous` |
| `CoinProblem.lean` & `GalvinProblem.lean` | §4.1, §4.3, App. C | `SolvesCoinProblem` (`def:coinproblem`), `PolyComputes`, `PolySolvesCoinProblem`, `theorem_coin_problem` & `theorem_coin_problem_nonvanish` (`thm:coinproblem`), `theorem_coin_problem_nonvacuous`, `theorem_hegedus` (`thm:Hegedus`), `claim_hypergeometric` (`clm:hypergeometric`), `theorem_robust_hegedus` (`thm:robustHegedus`), `theorem_robust_hegedus_nonvacuous` |
| `ProbDegreeExamples.lean` & `ProbDegreeLower.lean` | §4.2 | `symRestrict`, `IsSymRestriction`, `observation_pdeg_restriction` (`obs:pdeg-restriction`), `lemma_thr_lbd` (`lem:thr-lbd`), `lemma_maj_lbd` (`lem:majlbd`), `lemma_mod_lbd` (`lem:modlbd`), `corollary_special_case_pdeg` (`cor:Dij`), `corollary_lbd_modq` (`cor:lbd-modq`), `lemma_aperiodic` (`lem:aperiodic`), `lemma_pdeg_f_weak` & `not_lemma_pdeg_f_weak_const` (`lem:preg-f-weak-char+`), `lemma_pdeg_h` (`lem:preg-h-char+`), `symPdegLowerBound`, `theorem_pdeg_lbd` & `not_theorem_pdeg_lbd_const` (`thm:pdeglbd`), `theorem_pdeg_lbd_nonvacuous` |

## Formalization Notes

Three minor, locally repairable boundary or sign slips in `arXiv:2202.04982` were identified during
formalization; none affects any downstream asymptotic result, and each is accompanied by a
compiling counterexample under standard Lean axioms together with the sharp repaired statement:

1. **Observation 2.2 (`obs:decomp`, `main.tex:258–261`, `arXiv:2202.04982`)**: Because a standard
   decomposition `(g, h)` requires `g` to agree with `f` on `I = [⌈n / 3⌉ + 1, ⌊2 n / 3⌋]`
   (`main.tex:256`), the weight `w = ⌈n / 3⌉` lies immediately below `I`. For every `n ≥ 5`, the
   exact threshold `f = EThr_n^{⌈n / 3⌉}` vanishes throughout `I`, so its unique standard
   decomposition is `(0, f)` with `B(h) = ⌈n / 3⌉ + 1 > ⌈n / 3⌉` (witnessed by
   `Papers.arxiv_2202_04982.not_observation_decomp_literal`). The sharp bound
   `per(g) ≤ ⌊n / 3⌋` (for `n ≥ 3`) and `B(h) ≤ ⌈n / 3⌉ + 1` is proved in
   `Papers.arxiv_2202_04982.observation_decomp`, and all downstream arguments (`lemma_pdeg_h`,
   `theorem_pdeg_lbd`) hold unchanged.
2. **Lemma 3.4 (`lem:technical-binom`, `main.tex:432–438`, `arXiv:2202.04982`)**: For
   `0 ≤ r ≤ s ≤ n / 4`, the displayed inequality writes `r - s` in place of `s - r` in both
   exponents (`e^{-8 s (r - s) / n} ≤ C(n, ⌊n/2⌋ - s) / C(n, ⌊n/2⌋ - r) ≤ e^{-2 r (r - s) / n}`).
   For `r < s` (for instance `n = 8, r = 1, s = 2`), `e^{-8 s (r - s) / n} = e^2 > 1 > 1 / 2 =
   C(8, 2) / C(8, 3)` (witnessed by
   `Papers.arxiv_2202_04982.not_lemma_technical_binom_literal`). The intended positive difference
   `s - r` gives `e^{-8 s (s - r) / n} ≤ C(n, ⌊n/2⌋ - s) / C(n, ⌊n/2⌋ - r) ≤ e^{-2 r (s - r) / n}`,
   proved in `Papers.arxiv_2202_04982.lemma_technical_binom` and matching every application in
   `claim_q2`.
3. **Lemma 4.10 (`lem:preg-f-weak-char+`, `main.tex:1085–1093`) and Theorem 4.3 (`thm:pdeglbd`,
   `main.tex:905–920`, `arXiv:2202.04982`)**: For a constant symmetric Boolean function `f` (such
   as `f ≡ 0` on `n ≥ 1` variables), the standard decomposition `(g, h) = (f, 0)` has
   `per(g) = 1 = p^0` and `B(h) = 0`, so `min {√(n ln (1 / ε)), per(g)} = 1 > 0` whereas
   `pdeg_ε^F(f) = 0` (matching Item 1 of Theorem 2.5; witnessed by
   `Papers.arxiv_2202_04982.not_lemma_pdeg_f_weak_const` and
   `Papers.arxiv_2202_04982.not_theorem_pdeg_lbd_const`). Adding the nonconstancy condition
   `∃ x y, f x ≠ f y` gives the exact three-branch lower bounds for every nonconstant symmetric
   Boolean function in `Papers.arxiv_2202_04982.lemma_pdeg_f_weak` and
   `Papers.arxiv_2202_04982.theorem_pdeg_lbd` (including the case `per(g) = 1` with `B(h) ≥ 1`).
