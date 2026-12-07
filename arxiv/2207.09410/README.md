# An Elementary Proof of a Theorem of Hardy and Ramanujan (`arXiv:2207.09410v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the elementary proof of the Hardy–Ramanujan asymptotic for the counting function $Q(n)$ of integers $1 \le q \le n$ whose prime factorizations $q = \prod_{i=1}^t p_i^{a_i}$ have non-increasing exponents $a_1 \ge a_2 \ge \dots \ge a_t$.

## Source & Attribution

- **Title**: *An Elementary Proof of a Theorem of Hardy and Ramanujan*
- **Author(s)**: Asaf Cohen Antonir, Asaf Shapira
- **Copyright**: Copyright © 2022 Asaf Cohen Antonir, Asaf Shapira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09410 (`arXiv:2207.09410v1`); DOI: https://doi.org/10.1007/s11139-023-00808-z (The Ramanujan Journal)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

- **Namespace**: All declarations in `Papers/arxiv_2207_09410/` live strictly inside `namespace Papers.arxiv_2207_09410`.
- **Canonical carriers & upstream asymptotics**: Reuses `Nat.primorialProd` (`PaperLib.NumberTheory.Jacobsthal.Basic`) via `public noncomputable abbrev firstPrimesProd`, together with `Nat.nth_prime_isEquivalent_mul_log` and `Nat.log_primorialProd_isEquivalent_mul_log` (`PaperLib.NumberTheory.PrimeCounting.NthPrimeAsymptotic`) and the Prime Number Theorem asymptotics from `PaperLib.NumberTheory.SelbergDelange.PrimePowerSums`.
- **Main proof (Sections 1–4 & Appendix A)**: Formalizes every definition, lemma, inequality, and inductive step of the elementary proof of
  $$\log Q(n) \sim \frac{2\pi}{\sqrt{3}}\sqrt{\frac{\log n}{\log\log n}} \qquad (n \to \infty)$$
  without invoking the Prime Number Theorem or Tauberian machinery, covering all prime-factorization counting formulations of $Q(n)$ (including the explicit $t \ge 1$ prime-power product form).
- **Appendix B**: Formalizes both the conditional derivations of $\phi(\delta) \sim \delta^{-1}/\log(1/\delta)$ and $\Phi(\delta) \sim \delta^{-2}/\log(1/\delta)$ from $\log \ell_k \sim k \log k$ and their unconditional proofs via the Prime Number Theorem.
- **Intermediate calculation notes**: Three minor intermediate calculation slips in Sections 3 and 4 (two canceling sign slips on differentiating $\phi(\delta)$ and integrating $f_C(\delta)$ by parts, and a missing factor $M$ in the Section 4 arithmetico-geometric tail bound) are documented with compiling disproofs, concrete witnesses, and repaired lemmas under `## Formalization Notes` below; all main results of the paper hold verbatim.

## Module Map

| File | Contents |
| :--- | :--- |
| [Papers/arxiv_2207_09410.lean](Papers/arxiv_2207_09410/) | Root module exporting all paper submodules |
| [Basic.lean](Papers/arxiv_2207_09410/Basic.lean) | Primorials $\ell_k$ (`firstPrimesProd := Nat.primorialProd`), $\mathcal{Q}$, $Q(n)$, $W(n)$, primorial pseudo-recurrence (Lemma 1.2, Eq. (3)), and elementary Chebyshev bounds |
| [ElementaryInequalities.lean](Papers/arxiv_2207_09410/ElementaryInequalities.lean) | Appendix A Taylor bounds (Lemma A.1), exponential rational bounds (Lemma A.2), and series tail bounds |
| [PrimorialSeries.lean](Papers/arxiv_2207_09410/PrimorialSeries.lean) | $\phi(\delta)$, $\Phi(\delta)$, $f_C(\delta)$, Hardy–Ramanujan identity (Eq. (7)), integral formula for $\Phi(\delta)$, and Section 3 sign-slip disproof |
| [TechnicalSum.lean](Papers/arxiv_2207_09410/TechnicalSum.lean) | Elementary proof of Lemma 1.1 via Chebyshev linear bounds and Section 3 integration-by-parts disproofs |
| [UpperBound.lean](Papers/arxiv_2207_09410/UpperBound.lean) | Section 2 inductive upper bound on $Q(n)$ (Eq. (4)) |
| [LowerBoundSeries.lean](Papers/arxiv_2207_09410/LowerBoundSeries.lean) | Section 4 truncated double-sum estimates $S_1 - S_2 + S_3 \ge \log n$ |
| [LowerBound.lean](Papers/arxiv_2207_09410/LowerBound.lean) | Section 4 inductive lower bound on $Q(n)$ |
| [MainTheorem.lean](Papers/arxiv_2207_09410/MainTheorem.lean) | Headline Hardy–Ramanujan asymptotic (Eq. (1)) for all counting formulations of $Q(n)$ |
| [AppendixPhiIntegrals.lean](Papers/arxiv_2207_09410/AppendixPhiIntegrals.lean) | Prime Number Theorem asymptotics ($\vartheta(x) \sim x$, $p_k \sim k \log k$, $\log \ell_k \sim k \log k$) and Appendix B integral asymptotics |
| [AppendixPhi.lean](Papers/arxiv_2207_09410/AppendixPhi.lean) | Appendix B series-to-integral comparison and asymptotics for $\phi(\delta)$ and $\Phi(\delta)$ |

## Paper-to-Lean Correspondence

| Paper Reference | Key Declarations in `Papers.arxiv_2207_09410` |
| :--- | :--- |
| Abstract & Section 1 (primorial vs. prime-factorization $Q(n)$) | `firstPrimesProd`, `primeExpAntitoneSet`, `IsPrimeExpAntitone`, `mem_primeExpAntitoneSet_iff_isPrimeExpAntitone`, `isPrimeExpAntitone_iff_exists_prod_prime_pow`, `isPrimeExpAntitone_iff_exists_prod_prime_pow_pos`, `primeExpAntitoneCount_eq_ncard_isPrimeExpAntitone`, `primeExpAntitoneCount_eq_ncard_prod_prime_pow`, `primeExpAntitoneCount_eq_ncard_prod_prime_pow_pos` |
| Abstract & Section 1 (Eq. (1)) | `tendsto_log_primeExpAntitoneCount_div`, `log_primeExpAntitoneCount_isEquivalent`, `log_ncard_isPrimeExpAntitone_isEquivalent`, `log_ncard_prod_prime_pow_isEquivalent`, `log_ncard_prod_prime_pow_pos_isEquivalent`, `tendsto_log_primeExpAntitoneCount_atTop`, `tendsto_primeExpAntitoneCount_atTop` |
| Lemma 1.1 | `primorialLogSeries_isEquivalent`, `primorialLogSeries_isEquivalent_inv_sq`, `exists_delta_abs_primorialLogSeries_sub_le` |
| Lemma 1.2 (Eq. (3)) | `primeExpAntitoneProd_eq_finprod_pow_tsum`, `primeExpAntitoneProd_eq_prod_Icc`, `log_primeExpAntitoneProd_eq_sum_Icc`, `log_primeExpAntitoneProd_eq_tsum` |
| Section 2 | `log_primeExpAntitoneProd_le_tsum_of_upper_bound`, `eventually_tsum_log_firstPrimesProd_rpow_le`, `exists_primeExpAntitoneProd_log_upper_bound`, `exists_primeExpAntitoneCount_upper_bound`, `eventually_log_primeExpAntitoneCount_le` |
| Section 3 (Eq. (7)) | `primorialSeries_eq_sub_tsum_intervalIntegral`, `primorialSeries_eq_sub_integral_Ioi`, `primorialLogSeries_eq_sub_integrals`, `chebyshevLaplaceIntegral_eq_sub_integral_Ioi` |
| Section 4 | `eventually_lower_bound_double_sum_ge_log`, `eventually_log_primeExpAntitoneProd_ge_sum_of_lower_bound`, `exists_primeExpAntitoneCount_lower_bound`, `eventually_log_primeExpAntitoneCount_ge` |
| Lemma A.1 | `sqrtDivLog_sub_le`, `sqrtDivLog_sub_ge` |
| Lemma A.2 | `inv_sq_sub_one_div_twelve_le_exp_div_exp_sub_one_sq`, `exp_div_exp_sub_one_sq_le_inv_sq`, `inv_sq_sub_one_div_twelve_le_exp_cubic_quot`, `exp_cubic_quot_le_inv_sq_add_one`, `exp_neg_div_one_sub_exp_neg_pow_four_le` |
| Appendix B | `log_firstPrimesProd_isEquivalent_mul_log`, `approxPrimorialSeries_isEquivalent_integral`, `approxPrimorialSeries_isEquivalent`, `approxPrimorialLogSeries_isEquivalent_integral`, `approxPrimorialLogSeries_isEquivalent`, `primorialSeries_isEquivalent_of_log_isEquivalent`, `primorialSeries_isEquivalent`, `primorialLogSeries_isEquivalent_of_log_isEquivalent`, `primorialLogSeries_isEquivalent_via_pnt` |

## Formalization Notes

All main results of `arXiv:2207.09410v1` — Lemma 1.1, Lemma 1.2 (Eq. (3)), the Section 2 upper bound, the Section 4 lower bound, the Hardy–Ramanujan asymptotic (Eq. (1)), Lemma A.1, Lemma A.2, and the Appendix B asymptotics for $\phi(\delta)$ and $\Phi(\delta)$ — hold verbatim as stated. In Sections 3 and 4 (`main.tex`, `arXiv:2207.09410v1`), three minor intermediate calculation slips cancel or are absorbed by stretched-exponential decay; each is documented below with compiling standard-Lean-axioms disproofs, concrete witnesses, and repaired lemmas whose downstream proofs establish the paper's main theorems:

1. **Sign upon Differentiating the Primorial Series (Section 3, `main.tex:320–323` and Eq. (12) at `main.tex:346`, `arXiv:2207.09410v1`)**:
   - **Compiled statement**: Differentiating Eq. (7) for $\phi(\delta) = \sum_{k=1}^{\infty} \ell_k^{-\delta}$ with respect to $\delta$, lines 320–323 write
     $$\Phi(\delta) = -\frac{2^{\delta}\log(2)}{(2^{\delta}-1)^2} + \int_2^{\infty} \frac{\delta \vartheta(x) x^{\delta} e^{-\delta \vartheta(x)}}{(x^{\delta}-1)^2 x}\,dx + \int_2^{\infty} \frac{x^{\delta}((x^{\delta}+1)\log(x^{\delta}) - x^{\delta} + 1)}{(x^{\delta}-1)^3}\frac{e^{-\delta \vartheta(x)}}{x}\,dx,$$
     and Eq. (12) (`main.tex:346`) correspondingly writes
     $$\left|\Phi(\delta) - \int_2^{\infty} \frac{(\delta \vartheta(x) + 1) e^{-\delta \vartheta(x)}}{\delta^2 \log^2(x) x}\,dx + \frac{1}{\log(2)\delta^2}\right| \le \frac{\varepsilon / 2}{\delta^2 \log(1/\delta)}.$$
   - **Mathematical note**: Because $\frac{d}{d\delta}\ell_k^{-\delta} = -(\log \ell_k)\ell_k^{-\delta}$, one has $\phi'(\delta) = -\Phi(\delta)$ (`Papers.arxiv_2207_09410.hasDerivAt_primorialSeries`) rather than $+\Phi(\delta)$, so the right-hand side of lines 320–323 carries the opposite overall sign. For every $\delta > 0$, $\Phi(\delta) > 0$ whereas the printed right-hand side equals $-\Phi(\delta) < 0$.
   - **Disproofs & witnesses**:
     - `Papers.arxiv_2207_09410.primorialLogSeries_ne_printed_decomp` (`Papers/arxiv_2207_09410/PrimorialSeries.lean`, for all $\delta > 0$) and witness `Papers.arxiv_2207_09410.primorialLogSeries_one_ne_printed_decomp` (at $\delta = 1$).
     - `Papers.arxiv_2207_09410.not_eventually_printed_eq_last_integral` (`Papers/arxiv_2207_09410/TechnicalSum.lean`, as $\delta \to 0^+$ with $\varepsilon = 1$).
   - **Formalized repairs & downstream proofs**:
     - `Papers.arxiv_2207_09410.primorialLogSeries_eq_sub_integrals` (`Papers/arxiv_2207_09410/PrimorialSeries.lean`) and `Papers.arxiv_2207_09410.eventually_abs_primorialLogSeries_add_integral_sub_le` (`Papers/arxiv_2207_09410/TechnicalSum.lean`), feeding directly into `Papers.arxiv_2207_09410.primorialLogSeries_isEquivalent` (Lemma 1.1).

2. **Sign in Integration by Parts for $f_C(\delta)$ (Section 3, Eq. (13) at `main.tex:351` and Eq. (14) at `main.tex:355`, `arXiv:2207.09410v1`)**:
   - **Compiled statement**: For $C > 0$ and $f_C(\delta) = \int_2^{\infty} \frac{(\delta C x + 1) e^{-\delta C x}}{\delta^2 \log^2(x) x}\,dx$, Eq. (14) (`main.tex:355`) writes
     $$f_C(\delta) = \frac{(2\delta C + 1) e^{-2\delta C}}{\log(2)\delta^2} + C^2 \int_2^{\infty} \frac{x e^{-\delta C x}}{\log x}\,dx = \frac{(2\delta C + 1) e^{-2\delta C}}{\log(2)\delta^2} + \frac{1}{\delta^2} \int_{2\delta C}^{\infty} \frac{z e^{-z}}{\log(z/(C\delta))}\,dz,$$
     and Eq. (13) (`main.tex:351`) writes $\left|f_C(\delta) - \frac{1}{\log(2)\delta^2} - \frac{1}{\delta^2 \log(1/\delta)}\right| \le \frac{\varepsilon / 2}{\delta^2 \log(1/\delta)}$.
   - **Mathematical note**: Integrating by parts with $u(x) = (\delta C x + 1) e^{-\delta C x}$ ($u'(x) = -\delta^2 C^2 x e^{-\delta C x}$) and $v(x) = -\frac{1}{\delta^2 \log x}$ ($v'(x) = \frac{1}{\delta^2 \log^2(x) x}$) gives $\left[u v\right]_2^{\infty} - \int_2^{\infty} u'(x) v(x)\,dx = \frac{(2\delta C + 1) e^{-2\delta C}}{\log(2)\delta^2} - C^2 \int_2^{\infty} \frac{x e^{-\delta C x}}{\log x}\,dx$, with a minus sign before the integral. This second sign slip cancels the sign slip in item 1 when combining Eq. (12) and Eq. (13), so Lemma 1.1 (`Papers.arxiv_2207_09410.primorialLogSeries_isEquivalent`) holds unchanged.
   - **Disproofs & witnesses**:
     - `Papers.arxiv_2207_09410.chebyshevLaplaceIntegral_ne_printed_add` (`Papers/arxiv_2207_09410/TechnicalSum.lean`, for all $C > 0, \delta > 0$) and witness `Papers.arxiv_2207_09410.chebyshevLaplaceIntegral_one_one_ne_printed_add` (at $C = 1, \delta = 1$).
     - `Papers.arxiv_2207_09410.not_eventually_printed_eq_star_of_pos` (`Papers/arxiv_2207_09410/TechnicalSum.lean`, as $\delta \to 0^+$ for any $C > 0$) and witness `Papers.arxiv_2207_09410.not_eventually_printed_eq_star` (at $C = 1$).
   - **Formalized repairs & downstream proofs**:
     - `Papers.arxiv_2207_09410.chebyshevLaplaceIntegral_eq_sub_integral_Ioi`, `Papers.arxiv_2207_09410.chebyshevLaplaceIntegral_eq_sub_integral_change_var`, and `Papers.arxiv_2207_09410.eventually_abs_chebyshevLaplaceIntegral_sub_add_le` (`Papers/arxiv_2207_09410/TechnicalSum.lean`), feeding directly into `Papers.arxiv_2207_09410.primorialLogSeries_isEquivalent` (Lemma 1.1).

3. **Arithmetico-Geometric Tail Prefactor in Bounding $S_2$ (Section 4, `main.tex:417`, `arXiv:2207.09410v1`)**:
   - **Compiled statement**: To justify the first step in bounding $S_2$ on line 415, line 417 states that for all $M > 0$ and $0 < x < 1$, $\sum_{k=M}^{\infty} k x^k \le \frac{x^M}{(1 - x)^2}$.
   - **Mathematical note**: The exact closed form is $\sum_{k=M}^{\infty} k x^k = \frac{(M - (M - 1)x) x^M}{(1 - x)^2}$ (`Papers.arxiv_2207_09410.tsum_Ici_mul_pow_eq`). At $M = 2$ and $x = 1/2$, the left-hand side equals $3/2$ while $\frac{x^M}{(1 - x)^2} = 1$. Including the sharp factor $M$ in the numerator gives $\sum_{k=M}^{\infty} k x^k \le \frac{M x^M}{(1 - x)^2}$; at $M = \lfloor (\log n)^{3/4} \rfloor + 1$, this polynomial factor is absorbed by $\exp(-\alpha f'(m) (\log n)^{3/4})$, so $S_2 \le \frac{1}{4}\varepsilon \log n$ and the Section 4 lower bound hold unchanged.
   - **Disproofs & witnesses**:
     - `Papers.arxiv_2207_09410.not_forall_tsum_Ici_mul_pow_le_without_factor` and witness `Papers.arxiv_2207_09410.not_tsum_Ici_mul_pow_le_without_factor` (`Papers/arxiv_2207_09410/ElementaryInequalities.lean`, at $M = 2$ and $x = 1/2$).
   - **Formalized repairs & downstream proofs**:
     - `Papers.arxiv_2207_09410.tsum_Ici_mul_pow_eq` and `Papers.arxiv_2207_09410.tsum_Ici_mul_pow_le_mul` (`Papers/arxiv_2207_09410/ElementaryInequalities.lean`), feeding into `Papers.arxiv_2207_09410.eventually_lower_bound_double_sum_ge_log` (`Papers/arxiv_2207_09410/LowerBoundSeries.lean`) and `Papers.arxiv_2207_09410.exists_primeExpAntitoneCount_lower_bound` (`Papers/arxiv_2207_09410/LowerBound.lean`).

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
```
