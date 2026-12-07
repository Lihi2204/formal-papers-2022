# Formalization of `arXiv:2205.05905v1` — Generalizations and Variants of Knuth's Old Sum

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Generalizations and variants of Knuth's old sum*
- **Author(s)**: Arjun K. Rathie, John M. Campbell
- **Copyright**: Copyright © 2022 Arjun K. Rathie, John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.05905 (`arXiv:2205.05905v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, corollaries, examples, remarks, and proof arguments compiled in `main.tex` (`arXiv:2205.05905v1`) inside `namespace Papers.arxiv_2205_05905`. Every declaration is proved without `sorry` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero axiomatized external theorems and zero open-conjecture hypotheses.

The informal remark in Section 3 (`main.tex`, lines 375–380) noting Tauraso's 2018 WZ identity (reproduced in Chen 2022) is background literature motivation rather than a result stated or proved by Rathie and Campbell, and is left outside the formalization scope. Three proof-body discrepancies in `main.tex` (Sections 2 and 5) are recorded with compiling Lean counterexamples and repaired derivations in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers/arxiv_2205_05905/`)

- [`Papers/arxiv_2205_05905.lean`](Papers/arxiv_2205_05905/): root import module exporting all sections below.
- [`Defs.lean`](Papers/arxiv_2205_05905/Defs.lean): rational odd harmonic numbers `oddHarmonicNum` (`O_r = H_{2r} - H_r / 2`, bridged to `Harmonic.oddHarmonic _ 1`) and the sequence difference operators `nablaDiff` ($\nabla$) and `dotDeltaDiff` ($\dot{\Delta}$).
- [`ComplexGammaBinomial.lean`](Papers/arxiv_2205_05905/ComplexGammaBinomial.lean): complex Gamma-binomial coefficient `gammaChoose`, `Ring.choose` and rising-factorial duplication bridges, integer/half-integer digamma identities, and complex logarithmic derivatives.
- [`HypergeometricProofs.lean`](Papers/arxiv_2205_05905/HypergeometricProofs.lean): Reed Dawson / Knuth's old sum (`reedDawson_knuthOldSum`), Proposition 1 (`prop1_knuthOldSum_gammaChoose`, bounded-disk `prop1_knuthOldSum_of_norm_lt`, algebraic `Ring.choose` generalization `prop1_knuthOldSum_ringChoose`, plus the independent Second Proof `prop1_knuthOldSum_gammaChoose_second_proof`), Proposition 2 (`prop2_knuthOldSum_ratio_gammaChoose`, `prop2_knuthOldSum_ratio_of_norm_lt`), joint parameter witness (`prop1_prop2_joint_witness`), and Section 2 errata counterexamples and repaired Gamma formula (`prop1_secondProof_repaired_gamma`).
- [`WilfZeilberger.lean`](Papers/arxiv_2205_05905/WilfZeilberger.lean): Section 2 Remark 1 WZ summand `wzKernel`, rational certificate `wzCert`, singularity-free companion `wzCompanion`, telescoping recurrence `wzKernel_telescope`, constant-sum proof `wzKernel_sum_eq_one`, deduction `prop1_even_via_wz`, and Proposition 2 coincidence `wzKernel_prop2_eq`.
- [`BinomialHarmonic.lean`](Papers/arxiv_2205_05905/BinomialHarmonic.lean): Section 3 digamma Gauss series (`digamma_eq_neg_eulerMascheroni_add_tsum`), Euler–Mascheroni limit (`tendsto_harmonic_sub_log_eulerMascheroni`), Example 1 via differentiating both Proposition 1 (`example1_reedDawson_harmonic`, `example1_reedDawson_harmonic_real`) and Proposition 2 (`example1_reedDawson_harmonic_via_prop2`), and the `₃F₂(2)` / generating-function / binomial-absorption setup for Corollary 1 (`cor1_deriv_prop1_at_half`, `cor1_sq_sum_eq_threeFtwo`, `cor1_generating_sum`, `cor1_binomial_identity`).
- [`Corollary1.lean`](Papers/arxiv_2205_05905/Corollary1.lean): Section 3 Corollary 1 (`corollary1_binomialHarmonicSum`, `corollary1_binomialHarmonicSum_real`) via hypergeometric-plus-logarithm antiderivatives (`cor1EvenAntideriv`, `cor1OddAntideriv`), termwise differentiation, fundamental theorem of calculus on `(0, 1)`, and concrete rational witnesses (`corollary1_witness_two_three`).
- [`FourierLegendre.lean`](Papers/arxiv_2205_05905/FourierLegendre.lean): Section 4 convergence and `₄F₃(1)` representation of the Catalan-companion series (`summable_catalan_companion_series`, `fourFthree_catalan_companion_eq_tsum`), Beta-moment evaluation `legendre_inv_sqrt_binomial_eval`, Theorem 1 (proving Equation (4), `theorem1_oddKnuthSum`, `theorem1_oddKnuthSum_real`), and evaluations at `n = 0, 1, 2`.
- [`ModifiedAbel.lean`](Papers/arxiv_2205_05905/ModifiedAbel.lean): Section 5 modified Abel summation-by-parts lemma in finite, improper-limit, and `tsum` forms (`modifiedAbel_sum_Icc`, `modifiedAbel_tendsto_of_left`, `modifiedAbel_tendsto_of_right`, `modifiedAbel_tsum`, `modifiedAbel_tsum_of_eventually_zero`), first application (`abel_knuthOldSum_first`, `abel_knuthOldSum_first_of_norm_lt`), second ansatz boundary-limit counterexample (`erratum_secondAbel_ansatz_not_tendsto`), repaired ansatz (`secondAbelRepairedA`, `abel_knuthOldSum_second`), and joint witnesses (`abel_knuthOldSum_witness`).

### Reusable Library Foundations (`PaperLib/`)

- `PaperLib.Analysis.SpecialFunctions.GaussSecond`: Pfaff's terminating transformation, odd/even terminating `₂F₁(-n, a; 2a; 2)` and `₂F₁(-n, b; (b + 1) / 2 - m; 1 / 2)` evaluations, and Gauss's second summation theorem over `ℝ` and `ℂ`.
- `PaperLib.Analysis.SpecialFunctions.LegendreMoment`: shifted Legendre binomial expansion `Polynomial.legendre_comp_two_mul_X_sub_one`, power moment `Real.integral_rpow_mul_legendre_two_mul_sub_one`, parametric Beta derivative, and logarithmic inverse-square-root moment `Real.integral_log_div_sqrt_mul_legendre_two_mul_sub_one`.

## Formalization Notes

All references below are to `main.tex` (`arXiv:2205.05905v1`: Arjun K. Rathie and John M. Campbell, *Generalizations and variants of Knuth's old sum*). None of the three proof-body statement discrepancies below affect the main statements of Proposition 1, Proposition 2, Example 1, Corollary 1, Theorem 1, or the final Section 5 summation identities.

### 1. Section 2, First Proof of Proposition 1 (`main.tex`, lines 166–181)

- **Printed statements**: Line 166 writes *"For odd/even $n$, respectively, we have that"*, reversing the order of the parity cases, and lines 176–180 display
  $${}_{2}F_{1}\!\left[\begin{matrix}-2n,\, a \\ 2a + 1\end{matrix}\;\middle|\; 2\right] = 0.$$
- **Discrepancy**: The first displayed identity (lines 168–173) evaluates ${}_{2}F_{1}(-2n, a; 2a; 2)$ (the *even*-degree case). For the second identity, ${}_{2}F_{1}(-2n, a; 2a + 1; 2)$ is nonzero in general, while the *odd*-degree identity from Rainville (*Special Functions*, 1960, §70) needed in Proposition 1 is
  $${}_{2}F_{1}\!\left[\begin{matrix}-(2n + 1),\, a \\ 2a\end{matrix}\;\middle|\; 2\right] = 0.$$
- **Lean counterexample**: [`erratum_firstProof_2F1_counterexample`](Papers/arxiv_2205_05905/HypergeometricProofs.lean) establishes over `ℂ` that
  - at $a = 1/2$ (corresponding to $\ell = 0$, inside every neighborhood $\|\ell\| < r$) and $n = 1$, ${}_{2}F_{1}(-2, 1/2; 2; 2) \ne 0$ (it evaluates to $1/2$);
  - at $a = 1$, ${}_{2}F_{1}(0, 1; 3; 2) = 1 \ne 0$ ($n = 0$) and ${}_{2}F_{1}(-2, 1; 3; 2) = 1/3 \ne 0$ ($n = 1$).
- **Repaired formula and proof**: Proved as `Hypergeometric.ordinaryHypergeometric_neg_two_mul_add_one_two` (`PaperLib/Analysis/SpecialFunctions/GaussSecond.lean`) and applied in [`prop1_knuthOldSum_gammaChoose`](Papers/arxiv_2205_05905/HypergeometricProofs.lean).

### 2. Section 2, Second Proof of Proposition 1 (`main.tex`, lines 224–231)

- **Printed statement**: After rewriting the reversed sum in lines 216–223 as
  $$\frac{(-1)^n 2^{n + 2\ell} \Gamma(n + \ell + \frac{1}{2}) \Gamma(n + \ell + 1)}{\sqrt{\pi}\,\Gamma(n + 1)\,\Gamma(n + 2\ell + 1)}\,{}_{2}F_{1}\!\left[\begin{matrix}-n,\, -n - 2\ell \\ \frac{1}{2} - n - \ell\end{matrix}\;\middle|\; \frac{1}{2}\right]$$
  and applying Gauss's second summation theorem (Equation (5)), lines 226–230 print
  $$S = \frac{2^{n + 2\ell} \Gamma(\frac{1}{2} - n)\,\Gamma(n + \ell + 1)}{\Gamma(n + 1)\,\Gamma(n + 2\ell + 1)\,\Gamma(-\frac{n}{2} + \frac{1}{2})\,\Gamma(\frac{n}{2} - \ell + \frac{1}{2})}.$$
- **Discrepancy**: Substituting Gauss's second summation theorem with $a = -n$, $b = -n - 2\ell$, and $\frac{1}{2}(a + b + 1) = \frac{1}{2} - n - \ell$ yields instead
  $$S = \frac{(-1)^n 2^{n + 2\ell} \Gamma(n + \ell + \frac{1}{2})\,\Gamma(n + \ell + 1)\,\Gamma(\frac{1}{2} - n - \ell)}{\Gamma(n + 1)\,\Gamma(n + 2\ell + 1)\,\Gamma(-\frac{n}{2} + \frac{1}{2})\,\Gamma(-\frac{n}{2} - \ell + \frac{1}{2})}.$$
  The printed formula drops $(-1)^n$, replaces $\Gamma(n + \ell + \frac{1}{2})\Gamma(\frac{1}{2} - n - \ell)$ by $\Gamma(\frac{1}{2} - n)$, and writes $+\frac{n}{2}$ in place of $-\frac{n}{2}$ in the final denominator factor.
- **Lean counterexample**: [`erratum_secondProof_gamma_counterexample`](Papers/arxiv_2205_05905/HypergeometricProofs.lean) proves under all standing assumptions ($\ell = 0$, $\|\ell\| < 1/2$) that at $n = 2, \ell = 0$ the Proposition 1 sum equals $1/2$ while the printed Gamma quotient equals $-8 / (3\sqrt{\pi}) \ne 1/2$, and at $n = 0, \ell = 0$ the sum equals $1$ while the printed quotient equals $1 / \sqrt{\pi} \ne 1$.
- **Repaired formula and proof**: Proved as [`prop1_secondProof_repaired_gamma`](Papers/arxiv_2205_05905/HypergeometricProofs.lean) and [`prop1_secondProof_repaired_gamma_of_norm_lt`](Papers/arxiv_2205_05905/HypergeometricProofs.lean), and the full Second Proof of Proposition 1 is completed in [`prop1_knuthOldSum_gammaChoose_second_proof`](Papers/arxiv_2205_05905/HypergeometricProofs.lean).

### 3. Section 5, Second Modified-Abel Ansatz (`main.tex`, lines 452–455)

- **Printed statement**: Lines 453–454 define
  $$A_k := \frac{(-1)^k (k + \ell + 1)\binom{\ell + n}{k + \ell + 1} + \ell \binom{\ell + n}{\ell}}{\ell + n}, \qquad B_k := \left(\frac{1}{2}\right)^k \binom{2k + 2\ell}{k}$$
  (printing $l$ for $\ell$ in $B_k$), in order to apply Equation (11) (which requires $\lim_{m \to \infty} A_m B_{m+1}$ to exist).
- **Discrepancy**: While the constant shift $\ell \binom{\ell + n}{\ell} / (\ell + n)$ cancels in $\nabla A_k = A_k - A_{k - 1}$ for $k \ge 1$, it prevents $A_m$ from vanishing for $m \ge n$ when $\ell \ne 0$: for $m \ge n$, $A_m = \ell \binom{\ell + n}{\ell} / (\ell + n) \ne 0$ while $B_{m+1} \to +\infty$ for $\ell > 0$, so $\lim_{m \to \infty} A_m B_{m+1}$ fails to converge.
- **Lean counterexample**: [`erratum_secondAbel_ansatz_not_tendsto`](Papers/arxiv_2205_05905/ModifiedAbel.lean) proves that for the literally printed [`secondAbelPrintedA`](Papers/arxiv_2205_05905/ModifiedAbel.lean) and [`secondAbelB`](Papers/arxiv_2205_05905/ModifiedAbel.lean), the boundary sequence $m \mapsto A_m B_{m+1}$ fails to converge in $\mathbb{C}$ both at $(n, \ell) = (1, 1)$ (the specialization used for lines 458–465) and at $(n, \ell) = (1, 1/4)$ (satisfying $\|\ell\| < 1/2$).
- **Repaired formula and proof**: Removing the constant shift gives [`secondAbelRepairedA`](Papers/arxiv_2205_05905/ModifiedAbel.lean), which preserves $\nabla A_k$ for all $k \ge 1$ (`nablaDiff_secondAbelPrintedA_eq_repaired`), vanishes for all $k \ge n$ (`secondAbelRepairedA_eq_zero_of_le`), makes the boundary limit $0$, and proves [`abel_knuthOldSum_second`](Papers/arxiv_2205_05905/ModifiedAbel.lean) matching lines 458–466.
