# Convex Ordering of Pólya Random Variables and Error Monotonicity of Bernstein–Stancu Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2201.05870v1`, exported through `Papers/arxiv_2201_05870.lean`.

## Source & Attribution

- **Title**: *Convex ordering of Pólya random variables and monotonicity of the error estimate of Bernstein-Stancu operators*
- **Author(s)**: Diana Meleşteu, Mihai N. Pascu, and Nicolae R. Pascu
- **Copyright**: Copyright © 2022 Diana Meleşteu, Mihai N. Pascu, and Nicolae R. Pascu (retained under the source paper license below)
- **Source**: https://arxiv.org/abs/2201.05870 (`arXiv:2201.05870v1`, submitted 2022-01-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal text: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2201_05870/`, `Papers/arxiv_2201_05870.lean`, and the companion documentation in `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2201.05870v1`, translating its definitions, lemmas, theorems, and proofs into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, auxiliary lemmas, main theorems, and optimality corollaries of `arXiv:2201.05870v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations and zero external axiomatized pillars:

1. **Step rising factorials and real-parameter Pólya–Eggenberger urn laws (`PaperLib/Probability/PolyaUrn/StepFactorialLaw.lean`)**:
   - Step rising factorials $x^{(n, h)} = \prod_{j=0}^{n-1} (x + j h)$ (`Polynomial.ascStepFactorial`), their Nörlund–Chu–Vandermonde binomial theorem (`Polynomial.add_ascStepFactorial`), and step polynomials in the replacement parameter (`Polynomial.ascStepPoly`).
   - Real-parameter Pólya–Eggenberger urn admissibility (`ProbabilityTheory.IsPolyaStepAdmissible`), probabilities $p_{n, k}^{a, b, c}$ (`ProbabilityTheory.polyaStepProb`), probability mass functions (`ProbabilityTheory.polyaStepPMF`), atomic Borel probability laws (`ProbabilityTheory.polyaStepLaw`), mean invariance, and Koźniewska's partial centered first-moment identity (`ProbabilityTheory.kozniewska_polyaStepProb_unit`).
2. **Three-set interlacing partition (`Papers/arxiv_2201_05870/Interlacing.lean`)**:
   - Lemma 3.1 (`Papers.arxiv_2201_05870.exists_interlacing_partition` and `Papers.arxiv_2201_05870.exists_interlacing_finset_partition`): for $x \in (0, 1)$, $n \ge 3$, and $k \in \{1, \ldots, n - 2\}$, $\{1, \ldots, n - 1\}$ admits a disjoint partition $\{n_1, \ldots, n_k\} \sqcup \{m_1, \ldots, m_{n - k - 1}\}$ satisfying $n_i \le i / x$ and $m_i \le i / (1 - x)$.
   - Strict rational-sum inequality (`Papers.arxiv_2201_05870.sum_div_polya_step_gt`) underlying the logarithmic-derivative comparison in Section 3.
3. **Partial moment monotonicity and convex stochastic ordering (`Papers/arxiv_2201_05870/PolyaConvexOrder.lean`)**:
   - Lemma 3.2 (`Papers.arxiv_2201_05870.polyaPartialCenteredSum_le`, `Papers.arxiv_2201_05870.monotoneOn_polyaPartialCenteredSum`, `Papers.arxiv_2201_05870.polyaPartialCenteredSum_lt`, `Papers.arxiv_2201_05870.strictMonoOn_polyaPartialCenteredSum`): non-decreasing and strict monotonicity of $\sum_{i=0}^{k} (x - i / n) p_{n, i}^{x, 1 - x, c}$ with respect to admissible replacement parameters $c$.
   - Theorem 3.3 (`Papers.arxiv_2201_05870.isConvexOrderLe_polyaUnitLaw`, `Papers.arxiv_2201_05870.convexOrder_polyaUnitLaw`, `Papers.arxiv_2201_05870.isConvexOrderLe_polyaUnitLaw_of_ge_neg_min_div`, `Papers.arxiv_2201_05870.HasLaw.integral_convex_le_of_polyaUnitLaw`): convex ordering $X_n^{x, 1 - x, c} \le_{\mathrm{cx}} X_n^{x, 1 - x, c'}$ for all $n \ge 1$, $x \in [0, 1]$, and admissible $c \le c'$, together with the lower stop-loss characterization (`Papers.arxiv_2201_05870.isConvexOrderLe_iff_forall_integral_posPart_sub_le`).
4. **Bernstein–Stancu operators and pointwise error monotonicity (`Papers/arxiv_2201_05870/BernsteinStancu.lean` and `Papers/arxiv_2201_05870/ErrorMonotonicity.lean`)**:
   - General Pólya operators $P_n^{a, b, c}$ (`Papers.arxiv_2201_05870.polyaApproxOperator`), Bernstein–Stancu operators $P_n^c$ (`Papers.arxiv_2201_05870.bernsteinStancuOperator`), bridges at $c = 0$ to `Polynomial.bernsteinOperator` and `bernsteinApproximation`, the Pascu–Pascu–Tripşa minimal-step operator $R_n$ (`Papers.arxiv_2201_05870.pascuOperator`), Jensen's inequality (`Papers.arxiv_2201_05870.le_bernsteinStancuOperator_of_convexOn`), and polynomial-ratio rigidity in $c$ (`Papers.arxiv_2201_05870.eval_bernsteinOperator_eq_one_of_bernsteinStancuOperator_const`).
   - Theorem 4.1 (`Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_le`, `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_le_of_lt`, `Papers.arxiv_2201_05870.monotoneOn_abs_bernsteinStancuOperator_sub`, `Papers.arxiv_2201_05870.abs_bernsteinStancuOperator_sub_lt`, `Papers.arxiv_2201_05870.strictMonoOn_abs_bernsteinStancuOperator_sub`, `Papers.arxiv_2201_05870.strictMonoOn_abs_bernsteinStancuOperator_sub_iff`): non-decreasing and strict monotonicity (when $B_n f(x) \ne B_1 f(x)$) of $|P_n^c f(x) - f(x)|$ for convex functions $f$ on $[0, 1]$, optimality of $B_n$ among $c \ge 0$ (`Papers.arxiv_2201_05870.abs_eval_bernsteinOperator_sub_le`), global optimality of $R_n$ among all admissible replacement parameters (`Papers.arxiv_2201_05870.abs_pascuOperator_sub_le`, `Papers.arxiv_2201_05870.abs_pascuOperator_sub_lt_eval_bernsteinOperator`), and non-vacuity and sharpness witnesses.

## Module Layout

| Source section (`arXiv:2201.05870v1`) | Lean module | Contents |
|:--- |:--- |:--- |
| Section 2 (Preliminaries, urn laws & moments) | `PaperLib/Probability/PolyaUrn/StepFactorialLaw.lean` | Step rising factorials, step polynomials, Pólya–Eggenberger laws, and Koźniewska's identity |
| Section 2 (Preliminaries, operators) & Section 4 (rigidity) | `Papers/arxiv_2201_05870/BernsteinStancu.lean` | Operators $P_n^{a,b,c}$, $P_n^c$, $B_n$, $R_n$, Jensen's inequality, and polynomial-ratio rigidity |
| Section 3 (Lemma 3.1) | `Papers/arxiv_2201_05870/Interlacing.lean` | Three-set interlacing partition lemma and strict rational-sum bound |
| Section 3 (Lemma 3.2 & Theorem 3.3) | `Papers/arxiv_2201_05870/PolyaConvexOrder.lean` | Partial moment monotonicity, stop-loss characterization, and convex ordering of Pólya laws |
| Section 1 & Section 4 (Theorem 4.1 & corollaries) | `Papers/arxiv_2201_05870/ErrorMonotonicity.lean` | Error monotonicity and strictness for convex functions, $B_n$ and $R_n$ optimality, and witnesses |
| Umbrella | `Papers/arxiv_2201_05870.lean` | Public re-export of all paper modules |
