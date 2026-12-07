# Hausdorff Moment Problem for Combinatorial Numbers of Brown and Tutte: Exact Solution

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. A. Penson, K. Górska, A. Horzela, and G. H. E. Duchamp, *"Hausdorff moment problem for combinatorial numbers of Brown and Tutte: exact solution"* (`arXiv:2209.06574`, *Enumerative Combinatorics and Applications* 3:2 (2023) Article #S2R15).

## Source & Attribution

- **Title**: *Hausdorff moment problem for combinatorial numbers of Brown and Tutte: exact solution*
- **Author(s)**: K. A. Penson, K. Górska, A. Horzela, G. H. E. Duchamp
- **Copyright**: Copyright © 2022 K. A. Penson, K. Górska, A. Horzela, G. H. E. Duchamp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.06574 (`arXiv:2209.06574v2`); DOI: https://doi.org/10.54550/ECA2023V3S2R15; Enumerative Combinatorics and Applications, ECA 3:2 (2023) Article #S2R15, 10 pages
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

All definitions, lemmas, and theorems in `Papers/arxiv_2209_06574/` live strictly inside `namespace Papers.arxiv_2209_06574` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`MeasureTheory.mellin`, `MeasureTheory.holomorphicMellinInv`, `Complex.meijerGKernel`, `Real.meijerG`, `Hypergeometric.generalized`).

Every mathematical result of Sections 1–4 of `Tutte-arXiv-cor.tex` is formalized in full, including both Mellin–Barnes contour-shift theorems (Slater's ${}_3 F_2$ / ${}_4 F_3$ expansion of $G^{4, 0}_{4, 4}$ on $(0, 1)$, proved in `PaperLib.Analysis.SpecialFunctions.MeijerG.Slater`; the Barnes–Mellin $G^{1, p}_{p, q+1}$ representation of ${}_p F_q$, proved in `PaperLib.Analysis.SpecialFunctions.MeijerG.BarnesMellin`; and the right-contour residue expansion of $G^{4, 1}_{4, 4}$ on $\|w\| > 1$ including $w < -1$, proved in `PaperLib.Analysis.SpecialFunctions.MeijerG.RightContour`).

1. **Combinatorial sequence, support radius, and canonical Meijer G weights (`Papers/arxiv_2209_06574/Defs.lean`)**:
   - Defines the Brown–Tutte numbers $A(M, n) = \frac{2(2M + 3)!}{(M + 2)! M!} \frac{(4n + 2M + 1)!}{n! (3n + 2M + 3)!}$, proves positivity, verifies the initial tables for $0 \le M \le 4$ and the Catalan specialization $A(M, 0) = \mathrm{Cat}(M + 1)$, and defines $R = 4^4 / 3^3 = 256 / 27$, prefactors $r_W(M)$ and $r_G(M)$ with $r_G(M) / r_W(M) = R$, parameter tuples $\Delta(k, a)$, and the weight functions $W_M(x)$ and $\tilde{W}_M(x) = W_M(x) / A(M, 0)$ via canonical `Real.meijerG`.
2. **Integrality and asymptotic growth radius (`Papers/arxiv_2209_06574/Combinatorics.lean`)**:
   - Proves $A(M, n) \in \mathbb{N}$ ($1 \le A(M, n)$) for all $M, n \in \mathbb{N}$ via $p$-adic valuations and Legendre's formula (`brownTutte_eq_natCast`, `brownTutteNat`, `natCast_brownTutteNat`).
   - Proves the ratio and $n$-th root limits $\lim_{n \to \infty} A(M, n+1)/A(M, n) = R$ and $\lim_{n \to \infty} [A(M, n)]^{1/n} = R$ (`brownTutte_succ_div`, `tendsto_brownTutte_ratio`, `tendsto_brownTutte_rpow_inv`).
3. **Mellin laws, Gauss–Legendre multiplication, and Mellin transform of $W_M(x)$ (`Papers/arxiv_2209_06574/GammaMellin.lean`)**:
   - Proves Mellin convolution symmetry (`hasMellin_mellinMulConv_symm`), Mellin power-scaling (`mellin_cpow_mul_comp_rpow`, `hasMellin_cpow_mul_comp_rpow`), Gauss–Legendre quadruplication ($n = 4$) and triplication ($n = 3$) formulas for `Complex.Gamma` and `Real.Gamma`, the Gamma-ratio identity for $\tilde{A}(M, s)$, Meijer G inversion and power-shift identities (`meijerG_inv_eq`, `cpow_mul_meijerG_eq`), vertical-strip decay, vanishing of $G^{4, 0}_{4, 4}(u \mid 0, \Delta(3, 2M+1); \Delta(4, 2M-2))$ on $(1, \infty)$, and $\mathcal{M}[W_M; s] = \tilde{A}(M, s)$ on $\mathrm{Re}(s) > \frac{1}{2} - \frac{M}{2}$.
4. **Exact Hausdorff moment solution, uniqueness, positivity ($M = 0, 1$), sign change ($M \ge 2$), and endpoint vanishing (`Papers/arxiv_2209_06574/MomentSolution.lean`)**:
   - Proves $\int_0^R x^n W_M(x)\,dx = A(M, n)$ (`integral_pow_mul_tutteWeight_eq_brownTutte`), $\int_0^R \tilde{W}_M(x)\,dx = 1$ (`integral_tutteNormWeight_eq_one`), and compact moment uniqueness on $(0, R)$ (`eqOn_Ioo_of_forall_integral_pow_eq_tutteWeight`).
   - Proves the Euler Beta Mellin transform $\mathcal{M}[E_{a, b}; s] = \Gamma(s + a) / \Gamma(s + b)$ (`hasMellin_eulerBetaKernel`), non-negativity $W_0(x) \ge 0$ and $W_1(x) \ge 0$ via Beta-kernel Mellin convolutions (`tutteWeight_zero_nonneg`, `tutteWeight_one_nonneg`), strict sign change of $W_M$ on $(0, R)$ for every $M \ge 2$ (`not_forall_nonneg_tutteWeight_of_two_le`, `exists_pos_and_neg_tutteWeight_of_two_le`), and endpoint vanishing at $x \to 0^+$ ($M \ge 1$) and $x \to R^-$ ($M \ge 0$).
5. **Exact Slater ${}_3 F_2$ and ${}_4 F_3$ closed forms and probability measures (`Papers/arxiv_2209_06574/HypergeometricForms.lean`)**:
   - Proves the general Slater expansion `tutteNormWeight_eq_slater_sum` for all $M \in \mathbb{N}$ and the exact identities $\tilde{W}_M(x) = \mathrm{tutteNormWeightHG}_M(x)$ on $(0, R)$ for $M = 0, 1, 2, 3$ (`tutteNormWeight_zero_eq_hg0`–`tutteNormWeight_three_eq_hg3`), together with series convergence on $(0, R)$, blowup $\tilde{W}_0(x) \to +\infty$ as $x \to 0^+$ (`tendsto_tutteNormWeight_zero_nhdsRight_zero`), and `MeasureTheory.IsProbabilityMeasure` for $\tilde{W}_0$ and $\tilde{W}_1$ (`isProbabilityMeasure_tutteNormWeight_zero`, `isProbabilityMeasure_tutteNormWeight_one`).
6. **Ordinary generating function, Barnes–Mellin $G^{1,4}_{4,4}$ / $G^{4,1}_{4,4}$ identities, and Stieltjes–Hilbert Meijer G equations (`Papers/arxiv_2209_06574/GeneratingFunction.lean`)**:
   - Proves the ${}_4 F_3$ evaluation $G(M, z) = \frac{2(2M + 1)!}{(M + 2)! M!} \, {}_4 F_3(\Delta(4, 2M + 2); \Delta(3, 2M + 4); R z)$ (`tutteOGF_eq_hypergeometric`) and the Barnes–Mellin representation $G(M, z) = r_G(M) G^{1, 4}_{4, 4}(-R z \mid \dots)$ (`tutteOGF_eq_meijerG_one_four`) on $0 < \|z\| < R^{-1}$, the Stieltjes Cauchy-kernel integral representations on $\|z\| < R^{-1}$ and $\|z\| > R$, the right-contour identity $\frac{1}{z} G(M, \frac{1}{z}) = -\frac{r_G(M)}{R} G^{4, 1}_{4, 4}(-z / R \mid \dots)$ on $\|z\| > R$ (`inv_mul_tutteOGF_inv_eq_meijerG_four_one`), the exact Stieltjes–Hilbert Meijer G integral equations on $z > R$ (`stieltjes_meijerG_integral_relation`, `stieltjes_meijerG_integral_relation_eq_sub`, `stieltjes_meijerG_bare_relation`), and the general reciprocal ${}_p F_q$-to-$G^{p, 1}_{q+1, p}$ identity (`inv_mul_generalized_inv_eq_meijerG_p_one`).
7. **Source typographical slip witnesses (`Papers/arxiv_2209_06574/Errata.lean`)**:
   - Provides compiling counterexamples on genuine carriers for the five minor typographical slips noted in `## Formalization Notes` below.

## Section-to-Module Mapping

| Source Section (`Tutte-arXiv-cor.tex`) | Equations | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 1 (Introduction) | Eqs. (1), (2)–(6), (7), lines 83 & 100 | `Defs.lean`, `Combinatorics.lean` | `brownTutte`, `tutteRadius`, `tuttePrefactor`, `brownTutte_zero_eq_catalan`, `brownTutte_zero_table`..`brownTutte_four_table`, `brownTutte_eq_natCast`, `tendsto_brownTutte_rpow_inv` |
| Section 2 (Definitions and preliminaries) | Eqs. (10)–(22) | `Defs.lean`, `GammaMellin.lean`, `GeneratingFunction.lean` | `hasMellin_mellinMulConv_symm`, `hasMellin_cpow_mul_comp_rpow`, `deltaTuple`, `complex_Gamma_four_mul`, `complex_Gamma_three_mul`, `generalized_eq_meijerG_one_p`, `meijerG_inv_eq`, `cpow_mul_meijerG_eq` |
| Section 3 (Solving the moment problem) | Eqs. (23)–(27), (28)–(29), line 207 | `GammaMellin.lean`, `MomentSolution.lean` | `tildeA_eq_weightConst_mul_meijerGKernel`, `hasMellin_tutteWeight`, `mellin_tutteWeight_eq`, `integral_pow_mul_tutteWeight_eq_brownTutte`, `integral_tutteNormWeight_eq_one`, `eqOn_Ioo_of_forall_integral_pow_eq_tutteWeight` |
| Section 3 (Positivity, sign change, endpoints) | Eqs. (30)–(36), Figs. 1–2 captions | `MomentSolution.lean`, `HypergeometricForms.lean` | `eulerBetaKernel`, `hasMellin_eulerBetaKernel`, `tutteWeight_zero_nonneg`, `tutteWeight_one_nonneg`, `not_forall_nonneg_tutteWeight_of_two_le`, `exists_pos_and_neg_tutteWeight_of_two_le`, `tendsto_tutteNormWeight_zero_nhdsRight_zero`, `tendsto_tutteWeight_nhdsRight_zero`, `tendsto_tutteWeight_nhdsLeft_radius`, `isProbabilityMeasure_tutteNormWeight_zero`, `isProbabilityMeasure_tutteNormWeight_one` |
| Section 3 (Explicit hypergeometric forms) | Eqs. (37)–(41), line 250 | `HypergeometricForms.lean` | `tutteNormWeight_eq_slater_sum`, `tutteNormWeightHG0`..`tutteNormWeightHG3`, `summable_tutteNormWeightHG0`..`summable_tutteNormWeightHG3`, `tutteNormWeight_zero_eq_hg0`..`tutteNormWeight_three_eq_hg3` |
| Section 4 (Generating & weight functions) | Eqs. (42)–(60) | `GeneratingFunction.lean` | `tutteOGF`, `tutteOGF_eq_hypergeometric`, `tutteOGF_eq_integral_div_one_sub`, `inv_mul_tutteOGF_inv_eq_integral_div_sub`, `tutteOGF_eq_meijerG_one_four`, `ogf_meijerG_one_four_to_four_one`, `inv_mul_tutteOGF_inv_eq_meijerG_four_one`, `stieltjes_meijerG_integral_relation`, `stieltjes_meijerG_integral_relation_eq_sub`, `stieltjes_meijerG_bare_relation`, `inv_mul_generalized_inv_eq_meijerG_p_one` |

## Formalization Notes

During formalization of `Tutte-arXiv-cor.tex` (`arXiv:2209.06574`), five minor repairable typographical slips in displayed intermediate expressions were identified, verified by Lean counterexamples under standard Lean axioms in `Papers/arxiv_2209_06574/Errata.lean`, and formalized with their exact repaired statements across the main modules:

1. **Lower strip bound in Eqs. (28) and (29) (`Tutte-arXiv-cor.tex:211`–`213`, `arXiv:2209.06574`)**:
   - The printed text substitutes $-\beta_2 = \frac{1}{4} - \frac{M}{2}$ instead of $-\min_{1 \le j \le 4} \beta_j = -\beta_1 = \frac{1}{2} - \frac{M}{2}$, yielding $\frac{1}{4} - \frac{M}{2} \le s$ (and $-\frac{3}{4} - \frac{M}{2} \le n'$).
   - **Witnesses**: `Papers.arxiv_2209_06574.erratum_28_06_1_counterexample` and `Papers.arxiv_2209_06574.not_mellinConvergent_tutteWeight_zero_one_half` show that at $M = 0$ and $s = 1/2$, $\frac{1}{4} \le s$ holds while $\Gamma(s - \frac{1}{2} + \frac{M}{2})$ hits the simple pole at $0$ and the Mellin integral of $W_0$ diverges.
   - **Repair**: `hasMellin_tutteWeight` and `mellin_tutteWeight_eq` (`GammaMellin.lean`) prove convergence and exact evaluation on the sharp open half-plane $\frac{1}{2} - \frac{M}{2} < \mathrm{Re}(s)$ (which still contains all moments $s = n + 1$, $n \in \mathbb{N}$).

2. **Exponent sign on $(1 - x)$ in Eq. (30) (`Tutte-arXiv-cor.tex:220`, `arXiv:2209.06574`)**:
   - The printed formula writes $(1 - x)^{1 - a + b} x^a / \Gamma(b - a)$ instead of $(1 - x)^{b - a - 1} x^a / \Gamma(b - a)$.
   - **Witness**: `Papers.arxiv_2209_06574.erratum_26_06_1_counterexample` verifies that at $a = 0 < b = 2$ and $s = 1$, $\int_0^1 (1 - x)^3\,dx = 1/4 \neq 1/2 = \Gamma(1) / \Gamma(3)$.
   - **Repair**: `eulerBetaKernel` and `hasMellin_eulerBetaKernel` (`MomentSolution.lean`) use the exact exponent $b - a - 1$ and establish $\mathcal{M}[E_{a, b}; s] = \Gamma(s + a) / \Gamma(s + b)$ for all $a < b$ and $\mathrm{Re}(s) > -a$.

3. **Sign of the $\frac{1}{4}$ shift in $M = 1$ Beta factorization, Eqs. (33) and (34) (`Tutte-arXiv-cor.tex:234`, `238`, `arXiv:2209.06574`)**:
   - For $M = 1$, $\Delta(4, 2M - 2) = \Delta(4, 0) = (0, \frac{1}{4}, \frac{1}{2}, \frac{3}{4})$, whereas Eqs. (33)–(34) print $-\frac{1}{4}$ in place of $+\frac{1}{4}$ in the lower shift list and first Gamma ratio.
   - **Witness**: `Papers.arxiv_2209_06574.erratum_26_06_4_counterexample` shows that at $s = 5/4$ the printed Gamma-ratio product disagrees with `Complex.meijerGKernel 4 0 (tutteUpperParam 1) (tutteLowerParam 1) (5 / 4)`.
   - **Repair**: `tutteWeight_one_nonneg` (`MomentSolution.lean`) uses the exact shifts $(1/4, 1)$, $(1/2, 4/3)$, $(3/4, 5/3)$ (after cancelling $\Gamma(s) / \Gamma(s)$) to prove $W_1(x) \ge 0$ unconditionally.

4. **Convergence domain in Eq. (46) (`Tutte-arXiv-cor.tex:320`, `arXiv:2209.06574`)**:
   - Eq. (46) prints $z < R$ instead of $|z| < 1/R$ (which is stated correctly on lines 301 and 309).
   - **Witness**: `Papers.arxiv_2209_06574.erratum_30_06_4a_counterexample` shows that at $M = 0$ and $z = 1 < R$, $\sum_{n=0}^\infty A(0, n) z^n$ diverges since $A(0, n) \ge 1$ for all $n$.
   - **Repair**: `summable_brownTutte_mul_pow` and `tutteOGF_eq_hypergeometric` (`GeneratingFunction.lean`) prove convergence and the ${}_4 F_3$ identity on the exact open disk $\|z\| < R^{-1} = 27 / 256$.

5. **Lower parameter entry in intermediate Eqs. (51) and (52) (`Tutte-arXiv-cor.tex:340`, `346`, `arXiv:2209.06574`)**:
   - Applying $1 - a_i$ to Eq. (47) produces lower parameters $(\frac{1}{2} + \frac{M}{2}, \frac{3}{4} + \frac{M}{2}, 1 + \frac{M}{2}, \frac{5}{4} + \frac{M}{2})$, whereas Eqs. (51)–(52) print $\frac{3}{2} + \frac{M}{2}$ in place of $\frac{1}{2} + \frac{M}{2}$ (Eq. (54) on line 356 recovers the exact shifted tuple $\Delta(4, 2M - 2)$).
   - **Witness**: `Papers.arxiv_2209_06574.erratum_2_07_2_counterexample` shows that at $M = 0$ and $s = 1/4$ the printed $G^{4, 1}_{4, 4}$ kernel differs from the inverted $G^{1, 4}_{4, 4}$ kernel by a factor of $3/4$.
   - **Repair**: `ogf_meijerG_one_four_to_four_one` and `inv_mul_tutteOGF_inv_eq_meijerG_four_one` (`GeneratingFunction.lean`) use the exact inverted parameter tuple and recover Eq. (54) verbatim.
