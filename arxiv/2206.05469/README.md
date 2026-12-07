# On the Boundedness of Certain Generalized Hilbert Operators in $\ell^p$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nikolaos Athanasiou, *"On the boundedness of certain generalized Hilbert operators in $\ell^p$"*, `arXiv:2206.05469v1` (2022).

## Formalization Notes

Notes on Nikolaos Athanasiou, *"On the boundedness of certain generalized Hilbert operators in $\ell^p$"*, `arXiv:2206.05469v1` (2022).

### 1. Endpoint Subscript in Intermediate $\ell^\infty$ Row Formula (Section 2.1.2, Equations (2.28) and (2.30))

- **Source location**: `arXiv:2206.05469v1`, Section 2.1.2, proof of Theorem 2.2 ($p = \infty$ case), `main.tex` lines 295–298 (Equation (2.28), specifically line 297) and lines 305–309 (Equation (2.30), specifically line 307).
- **Source statement**: For a sequence $(a_n) \in \ell^\infty$ and a finite positive Borel measure $\mu$ on $[0, 1]$ with $c_1 = \mu(\{1\}) = 0$ and $c_0 = \mu(\{0\})$, Equation (2.28) writes
  $$b_n = \sum_{m=0}^{\infty} \binom{n+m}{m} \int_{(0,1)} (1-t)^n t^m a_m \, \mathrm{d}\mu(t) + c_0 a_n,$$
  and Equation (2.30) repeats the same first line when specializing to a non-zero constant sequence.
- **Note**: As computed earlier in Section 2.1.2 (`main.tex` line 260, Equation (2.22)), when $c_1 = 0$ the $(n, m)$ entry of the endpoint matrix $\hat{\mathcal{C}}^\mu$ equals $c_0$ for $m = 0$ and $0$ for all $m \ge 1$. Consequently, the endpoint contribution to the $n$-th coordinate $b_n = (\mathcal{C}^\mu a)_n$ is $c_0 a_0$ for every $n \ge 0$, rather than $c_0 a_n$. For non-constant sequences $(a_n) \in \ell^\infty$ and indices $n \ge 1$ with $a_n \ne a_0$, the two expressions differ when $c_0 > 0$.
- **Lean counterexample**: [`Papers.arxiv_2206_05469.counterexample_top_row_apply_sub_n`](Papers/arxiv_2206_05469/EndpointAtoms.lean) evaluates the operator induced by the finite Borel measure $\mu = \delta_0 + \delta_{1/2}$ (`endpointWitnessZero`, satisfying $|c_0| + |c_1| = 1 > 0$, $c_1 = 0$, $\mu((0, 1)) > 0$, and $\int_{[0, 1)} (1 - t)^{-1}\,\mathrm{d}\mu(t) = 3 < \infty$) on the standard basis vector $a = e_0 = (1, 0, 0, \dots) \in \ell^\infty$ at row $n = 1$, where $c_0 a_0 = 1 \ne 0 = c_0 a_1$.
- **Amended statement and downstream impact**: [`Papers.arxiv_2206_05469.lpMatrixOp_generalizedHilbertMatrix_top_apply`](Papers/arxiv_2206_05469/EndpointAtoms.lean) proves the exact identity with $+ c_0 a_0$ for all $(a_n) \in \ell^\infty$ and $n \in \mathbb{N}$, and [`Papers.arxiv_2206_05469.lpMatrixOp_generalizedHilbertMatrix_top_apply_of_const`](Papers/arxiv_2206_05469/EndpointAtoms.lean) specializes it to constant sequences $(a_k)$ (where $a_0 = a_n$, matching the second line of Equation (2.30)). Because $|c_0 a_0| \le c_0 \|(a_n)\|_{\ell^\infty}$, taking the supremum over $n$ yields Equation (2.29) (`main.tex` line 299) and all conclusions of Theorem 2.2 without modification.

## Source & Attribution

- **Title**: *On the boundedness of certain generalized Hilbert operators in $\ell^p$*
- **Author(s)**: Nikolaos Athanasiou
- **Copyright**: Copyright © 2022 Nikolaos Athanasiou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05469 (`arXiv:2206.05469v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, equations, and theorems in `arXiv:2206.05469v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or conditional conjecture hypotheses.

Given a finite positive Borel measure $\mu$ on the unit interval $[0, 1]$ (`MeasureTheory.Measure unitInterval`, `[MeasureTheory.IsFiniteMeasure μ]`), the generalized Hilbert matrix $\mathcal{C}^\mu$ has $(n, k)$ entry
$$\mathcal{C}^\mu_{n, k} = \binom{n + k}{k} \int_0^1 (1 - t)^n t^k \, \mathrm{d}\mu(t) \qquad (n, k \in \mathbb{N}).$$
When $\mu$ is Lebesgue measure on $[0, 1]$, $\mathcal{C}^\mu_{n, k} = (n + k + 1)^{-1}$ recovers the classical Hilbert matrix. Sequence spaces $\ell^p$ ($1 \le p \le \infty$) are represented directly by `lp (fun _ : ℕ ↦ ℝ) p`, and matrix-induced bounded operators (`IsBoundedLpMatrixOp`, `lpMatrixOp`) are connected via the Closed Graph Theorem to sequence matrix classes `(ℓ^p, ℓ^p)` so that mapping every sequence in $\ell^p$ into $\ell^p$ via convergent row partial sums is equivalent to inducing a continuous linear operator `lp (fun _ : ℕ ↦ ℝ) p →L[ℝ] lp (fun _ : ℕ ↦ ℝ) p`.

### Main Results Formalized

1. **Classical Hilbert inequality and Lebesgue specialization** ([`HilbertInequality.lean`](Papers/arxiv_2206_05469/HilbertInequality.lean)):
   - Both the classical $1$-indexed Hilbert inequality (Theorem 1.1, `hilbert_inequality`) and the sharp $0$-indexed inequality (Equation (1.1), `hilbert_inequality_zero_indexed`) for Hölder-conjugate exponents $p, q > 1$, together with the Euler beta and reflection evaluation $\mathcal{N}_p^{\mathrm{volume}} = \pi / \sin(\pi / p)$ (`generalizedHilbertNorm_volume_eq_of_one_lt`).
   - Exact characterization `IsBoundedLpMatrixOp classicalHilbertMatrix p ↔ 1 < p ∧ p ≠ ⊤` (`isBoundedLpMatrixOp_classicalHilbertMatrix_iff`) and exact operator norm `‖lpMatrixOp classicalHilbertMatrix p h‖ = π / sin(π / p)` (`norm_lpMatrixOp_classicalHilbertMatrix`).
2. **Analytic preliminaries** ([`Preliminaries.lean`](Papers/arxiv_2206_05469/Preliminaries.lean)):
   - Negative-binomial series $\sum_{n=0}^\infty \binom{n+m}{m} s^n = (1 - s)^{-m - 1}$ for $s \in (0, 1)$ (Lemma 1.3, `hasSum_choose_mul_pow`, `tsum_choose_mul_pow`).
   - Exponential-rational inequality $(1 - t) / (1 - t \mathrm{e}^{-x}) \ge \mathrm{e}^{-(t / (1 - t)) x}$ for $x \ge 0$ and $t \in [0, 1)$ (Lemma 1.4, `exp_neg_mul_div_le_one_sub_div`).
   - Scaled Gamma integral $\Gamma(w)^{-1} \int_0^\infty \mathrm{e}^{-a x} x^{w - 1}\,\mathrm{d}x = a^{-w}$ for $a, w > 0$ (Lemma 1.5, `one_div_gamma_mul_integral_exp_neg_mul_rpow`).
   - Bernstein kernel bounds, row series $e_n(t)$, countable Minkowski integral inequality (`lintegral_tsum_rpow_le`), and power test-sequence lower bounds (`rpow_mul_le_hilbertRowEval_of_div_le`).
3. **Boundedness and exact norm without endpoint Dirac masses** ([`AtomlessBoundedness.lean`](Papers/arxiv_2206_05469/AtomlessBoundedness.lean)):
   - Theorem 2.1 (`isBoundedLpMatrixOp_generalizedHilbertMatrix_iff`, `isBoundedLpMatrixOp_generalizedHilbertMatrix_iff_integrable`, `norm_lpMatrixOp_generalizedHilbertMatrix`, `norm_lpMatrixOp_generalizedHilbertMatrix_eq_integral`): for $1 \le p \le \infty$ and $\mu(\{0\}) = \mu(\{1\}) = 0$, $\mathcal{C}^\mu$ is bounded on $\ell^p$ if and only if
     $$\mathcal{N}_p^\mu = \int_0^1 \frac{1}{(1 - t)^{1 - 1/p} t^{1/p}} \, \mathrm{d}\mu(t) < \infty,$$
     in which case its operator norm equals $\mathcal{N}_p^\mu$ (with $\mathcal{N}_\infty^\mu = \int_0^1 (1 - t)^{-1}\,\mathrm{d}\mu(t)$).
4. **Endpoint Dirac-mass classification and unified synthesis** ([`Defs.lean`](Papers/arxiv_2206_05469/Defs.lean), [`EndpointAtoms.lean`](Papers/arxiv_2206_05469/EndpointAtoms.lean)):
   - Endpoint decomposition $\mathcal{C}^\mu = \tilde{\mathcal{C}}^\mu + \hat{\mathcal{C}}^\mu$ (`generalizedHilbertMatrix_eq_interior_add_endpoint`), Lemma 2.3 (`not_isBoundedLpMatrixOp_of_diracMassZero_ne_zero`), and Lemma 2.4 (`not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero`, `not_isBoundedLpMatrixOp_of_diracMassOne_ne_zero_of_diracMassZero_eq_zero`).
   - Theorem 2.2 (`diracMass_and_eq_one_of_isBoundedLpMatrixOp`, `isBoundedLpMatrixOp_of_endpoint_atoms_iff`, `norm_lpMatrixOp_of_endpoint_atoms`, `isBoundedLpMatrixOp_top_of_endpoint_atoms_iff`, `norm_lpMatrixOp_top_of_endpoint_atoms`): complete boundedness criteria and exact operator norms $\int_{(0, 1]} t^{-1}\,\mathrm{d}\mu(t) = \int_{(0, 1)} t^{-1}\,\mathrm{d}\mu(t) + c_1$ at $p = 1$ ($c_1 \ne 0 = c_0$) and $\int_{[0, 1)} (1 - t)^{-1}\,\mathrm{d}\mu(t) = \int_{(0, 1)} (1 - t)^{-1}\,\mathrm{d}\mu(t) + c_0$ at $p = \infty$ ($c_0 \ne 0 = c_1$) whenever $|c_0| + |c_1| > 0$.
   - Unified all-measures synthesis (`isBoundedLpMatrixOp_generalizedHilbertMatrix_all_iff`, `norm_lpMatrixOp_generalizedHilbertMatrix_all`) across all finite positive Borel measures on $[0, 1]$ and all $1 \le p \le \infty$.

## Module Structure

| Module | Paper Coverage |
|:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2206_05469/Preliminaries.lean) | Section 1.2 (Lemmas 1.3–1.5), Bernstein-type kernel $g_{n,k}(t)$, row series $e_n(t)$, countable Minkowski inequality, and power test-sequence lower bounds |
| [`Defs.lean`](Papers/arxiv_2206_05469/Defs.lean) | Section 1.1 (Definition 1.2, $\mathcal{C}^\mu$, $\ell^p$ matrix operators `IsBoundedLpMatrixOp` and `lpMatrixOp`), norm functional $\mathcal{N}_p^\mu$, and Section 2.1.1 endpoint decomposition $\mathcal{C}^\mu = \tilde{\mathcal{C}}^\mu + \hat{\mathcal{C}}^\mu$ |
| [`HilbertInequality.lean`](Papers/arxiv_2206_05469/HilbertInequality.lean) | Section 1.1 (Theorem 1.1, sharp $0$-indexed Hilbert inequality Equation (1.1), beta-reflection evaluation of $\mathcal{N}_p^{\mathrm{volume}}$, boundedness equivalence and exact norm $\pi / \sin(\pi / p)$ of the classical Hilbert matrix) |
| [`AtomlessBoundedness.lean`](Papers/arxiv_2206_05469/AtomlessBoundedness.lean) | Section 2 (Theorem 2.1: necessary and sufficient condition and exact operator norm $\mathcal{N}_p^\mu$ on $\ell^p$ for $1 \le p \le \infty$ without endpoint Dirac masses, plus interior Dirac and Lebesgue endpoint witnesses) |
| [`EndpointAtoms.lean`](Papers/arxiv_2206_05469/EndpointAtoms.lean) | Section 2.1.2 (Lemmas 2.3 and 2.4, Theorem 2.2: full endpoint Dirac-mass classification and exact operator norms on $\ell^1$ and $\ell^\infty$, unified all-measures synthesis, and concrete non-degenerate witnesses) |
| [`../arxiv_2206_05469.lean`](Papers/arxiv_2206_05469/) | Top-level re-export umbrella for `Papers.arxiv_2206_05469` |
