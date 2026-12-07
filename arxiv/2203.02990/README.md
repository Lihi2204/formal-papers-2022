# Collocation-Based Harmonic Balance Framework for Highly Accurate Periodic Solution of Nonlinear Dynamical System

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalized in Lean 4 (`v4.36.0`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s, of:

> **Title:** Collocation-based harmonic balance framework for highly accurate periodic solution of nonlinear dynamical system
> **Authors:** Honghua Dai, Zipu Yan, Xuechuan Wang, Xiaokui Yue, Satya N. Atluri
> **Source:** `arXiv:2203.02990v2` (submitted `2022-03-06`)

All Lean declarations in this formalization live under the namespace `Papers.arxiv_2203_02990.HarmonicBalance`.

## Formalization Notes

The notes below record two minor formula discrepancies identified during the formalization of:

> Honghua Dai, Zipu Yan, Xuechuan Wang, Xiaokui Yue, and Satya N. Atluri, *Collocation-based harmonic balance framework for highly accurate periodic solution of nonlinear dynamical system*, `arXiv:2203.02990v2` (submitted `2022-03-06`).

Both items below occur in the proof of Theorem 2 (Section 2.4) under all standing hypotheses of the paper ($N \ge 1$, $\phi \ge 2$, $\omega > 0$, uniform collocation nodes, and $\mathrm{rank}(\mathbf{E}) = 2N + 1$, i.e., $M \ge 2N + 1$). Neither affects the main theorem statement ($M > (\phi + 1)N \implies \mathbf{E}_{\mathrm{A}} = 0$).

---

### 1. Index Shift in Table 1, Row 4 ($i = 1$, Even $j$)

- **Source location:** Section 2.4, Table 1, row 4 ($j$ even, $i = 1$).
- **Discrepancy:** For $1$-based even column $j$ and row $i = 1$ of the aliasing matrix $\mathbf{E}_{\mathrm{A}} = \mathbf{E}^+ \mathbf{E}_1$, Table 1 prints the entry formula
  $$\frac{1}{M}\sum_{n=1}^{M} \sin\!\left(\left(N + \frac{j+1}{2}\right)\omega t_n\right).$$
  Because the even columns of $\mathbf{E}_1$ carry the sine harmonic $\sin((N + \frac{j}{2})\omega t_n)$, the true $(1, j)$-entry of $\mathbf{E}_{\mathrm{A}}$ is
  $$\frac{1}{M}\sum_{n=1}^{M} \sin\!\left(\left(N + \frac{j}{2}\right)\omega t_n\right)$$
  (which matches the expression later analyzed in item 2 of the proof of Theorem 2). Because $j$ is even, $(j+1)/2$ is a half-integer, so the printed sum does not vanish in general even when $M \ge 2N + 1$.
- **Lean counterexample:** `Papers.arxiv_2203_02990.HarmonicBalance.erratum_table1_row4_counterexample` in [`AliasingMatrix.lean`](Papers/arxiv_2203_02990/AliasingMatrix.lean) shows that for $M = 3, N = 1, \phi = 3$ (satisfying $N \ge 1$, $\phi \ge 2$, and $M \ge 2N + 1$) and $1$-based even column $j = 2$ ($0$-based index `⟨1, _⟩`), the printed formula `table1Row4PrintedFormula 3 1 2` equals $-\sqrt{3}/3 \neq 0$, whereas the true matrix entry `aliasingMatrix 3 1 3 0 ⟨1, by decide⟩` equals $0$.
- **Amended statement:** `Papers.arxiv_2203_02990.HarmonicBalance.aliasingMatrix_zero_two_mul_add_one` and `Papers.arxiv_2203_02990.HarmonicBalance.aliasingMatrix_zero_two_mul_add_one_eq_zero` establish the corrected formula $(1/M)\sum_{m} \sin((N + r + 1)\theta_m) = 0$ for every even $1$-based column $j = 2r + 2$.

---

### 2. Parity Mismatch in Item 1 ($i = 1$, Odd $j$)

- **Source location:** Section 2.4, proof of Theorem 2, itemized list item 1.
- **Discrepancy:** Item 1 analyzes the $(1, j)$-entry for odd $1$-based column $j$ ($1 \le j \le 2(\phi - 1)N - 1$), namely $\frac{1}{M}\sum_{n=1}^{M}\cos((N + \frac{j+1}{2})\omega t_n)$, and states:
  > "This term is equal to 1 when $i + j = 2(kM - N) - 1$ and $M \le \phi N$ hold, where $k$ is any positive integer satisfying $kM \le \phi N$."

  Because this entry lies in row $i = 1$ (from Table 1) and $j$ is odd, the left-hand side $i + j = 1 + j$ is **always even**, whereas the right-hand side $2(kM - N) - 1$ is **always odd**. Consequently, the stated equality $i + j = 2(kM - N) - 1$ can never hold, and in particular fails when the entry equals $1$ (the resonance condition $N + \frac{j+1}{2} = kM$ is equivalent to $j = 2(kM - N) - 1$, i.e., $1 + j = 2(kM - N)$).
- **Lean counterexample:**
  - `Papers.arxiv_2203_02990.HarmonicBalance.erratum_item1_parity_impossibility` proves `(1 : ℤ) + j₁ ≠ 2 * ((k : ℤ) * M - N) - 1` for all $M, N, k \in \mathbb{N}$ and odd $j_1$.
  - `Papers.arxiv_2203_02990.HarmonicBalance.erratum_item1_counterexample` exhibits the explicit instance $M = 3, N = 1, \phi = 3$ (satisfying $N \ge 1$, $\phi \ge 2$, $2N + 1 \le M \le \phi N$), $1$-based odd column $j_1 = 3$ ($0$-based `⟨2, _⟩`), and $k = 1$ ($1 \le k$ and $kM = 3 \le \phi N$), where `aliasingMatrix 3 1 3 0 ⟨2, by decide⟩ = 1` yet `1 + 3 ≠ 2 * (1 * 3 - 1) - 1`.
- **Amended statement:** `Papers.arxiv_2203_02990.HarmonicBalance.aliasingMatrix_zero_two_mul_eq_one_iff` proves the sharp characterization (for $M \ge 1$ and $r < (\phi - 1)N$):
  $$\mathbf{E}_{\mathrm{A}}(1, 2r + 1) = 1 \iff \exists k \ge 1,\; kM \le \phi N \land 1 + (2r + 1) = 2(kM - N),$$
  together with `Papers.arxiv_2203_02990.HarmonicBalance.aliasingMatrix_zero_two_mul_eq_zero_of_lt` showing the entry vanishes whenever $M > \phi N$.

## Source & Attribution

- **Title**: *Collocation-based harmonic balance framework for highly accurate periodic solution of nonlinear dynamical system*
- **Author(s)**: Honghua Dai, Zipu Yan, Xuechuan Wang, Xiaokui Yue, Satya N. Atluri
- **Copyright**: Copyright © 2022 Honghua Dai, Zipu Yan, Xuechuan Wang, Xiaokui Yue, Satya N. Atluri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02990v2 (`arXiv:2203.02990v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Limitations

This formalization covers all mathematical definitions, equations, theorems, proofs, and analytical ODE models present in the main body of `arXiv:2203.02990v2` (Sections 1–2 and the analytical Duffing and Rayleigh–Plesset systems of Sections 3.1–3.2):

- **Formalized in full:**
  - Discrete trigonometric orthogonality on uniform collocation grids (`TrigSumsAndNodes.lean`).
  - Truncated Fourier representation, differentiation matrix $\mathbf{A}$, and HB system (`FourierHarmonicSystem.lean`).
  - Collocation matrix $\mathbf{E}$, Moore–Penrose pseudoinverse $\mathbf{E}^+$, and RHB system (`CollocationAndPseudoinverse.lean`).
  - Rules of aliasing, Theorem 1 (Dealiasing) and its sharpness, higher-harmonic matrix $\mathbf{E}_1$, aliasing matrix $\mathbf{E}_{\mathrm{A}} = \mathbf{E}^+ \mathbf{E}_1$, repaired Table 1 / items 1–6, and exact vanishing threshold (`AliasingMatrix.lean`).
  - Multivariate polynomial trig-degree closure, the conditional identity $\mathbf{E}^+\tilde{f}(\tilde{\mathbf{x}}) = \hat{f}(\hat{\mathbf{x}})$, Theorem 2 (Conditional equivalence), and HDHB/RHB/AFT unification (`ConditionalEquivalence.lean`).
  - Polynomial recasting for the Duffing and Rayleigh–Plesset systems (`PolynomialRecasting.lean`) and concrete RHB–HB instantiations with non-degenerate aliasing witnesses (`NonlinearApplications.lean`).
- **Outside formalization scope:**
  - Auxiliary derivations and CRTBP equations deferred to the separate `Supplementary.pdf` (Supplementary Parts 1–13) are not included in the main paper text and are not formalized.
  - Empirical numerical benchmarks in Section 3 (Monte Carlo solution histograms, CPU timing ratios, $N = 250$ Rayleigh–Plesset numerical waveforms, and CRTBP halo/Lyapunov/DRO orbit plots) are computational experiments rather than formal theorems and are not formalized.
  - Minor typographical conventions handled quietly in formalization: index typos in the paper prose ($\mathbf{x}_{2n}$ for $\mathbf{x}_{2N}$ in Section 2.2; $\mathbf{h}_{\phi N}$ for $\mathbf{h}_{2\phi N}$ in Section 2.4), the standard standing assumptions $\phi \ge 1$, $\omega \ne 0$, and $\mathrm{rank}(\mathbf{E}) = 2N + 1$ ($M \ge 2N + 1$ in Eq. (5)), and the missing second dot on the Rayleigh–Plesset inertial term ($R\dot{R}$ for $R\ddot{R}$ in Section 3.2). Two substantive formula discrepancies in the proof of Theorem 2 are documented in `## Formalization Notes`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`TrigSumsAndNodes.lean`](Papers/arxiv_2203_02990/TrigSumsAndNodes.lean) | Uniform collocation angles $\theta_n = 2\pi n/M$, temporal nodes $t_n = \theta_n/\omega$, root-of-unity sine/cosine sums, product-to-sum orthogonality, and $1$-based indexing equivalence. |
| [`FourierHarmonicSystem.lean`](Papers/arxiv_2203_02990/FourierHarmonicSystem.lean) | Real trigonometric modes, Eq. (2) Fourier expansion `fourierSeriesEval`, Eq. (3) term-by-term derivative, Eq. (4) skew-symmetric matrix $\mathbf{A}$, continuous Euler–Fourier orthogonality, and `IsHBAlgebraicSol`. |
| [`CollocationAndPseudoinverse.lean`](Papers/arxiv_2203_02990/CollocationAndPseudoinverse.lean) | Collocation matrix $\mathbf{E}$ (Eq. (5)), explicit pseudoinverse $\mathbf{E}^+$ (Eq. (6)), Gram matrix $\mathbf{E}^\top\mathbf{E}$, rank criterion $2N+1 \le M$, verification of all four Moore–Penrose axioms (`E.pinv = E⁺`), and `IsRHBAlgebraicSol` (Eq. (7)). |
| [`AliasingMatrix.lean`](Papers/arxiv_2203_02990/AliasingMatrix.lean) | Rules of aliasing, Theorem 1 (Dealiasing) and sharpness, higher-harmonic matrix $\mathbf{E}_1$, aliasing matrix $\mathbf{E}_{\mathrm{A}} = \mathbf{E}^+\mathbf{E}_1$, repaired Table 1 & items 1–6, vanishing criterion $\mathbf{E}_{\mathrm{A}} = 0 \iff (\phi+1)N < M$, and formalization notes counterexamples. |
| [`ConditionalEquivalence.lean`](Papers/arxiv_2203_02990/ConditionalEquivalence.lean) | Bounded-degree real trigonometric polynomials `IsRealTrigPolyDegLE`, `MvPolynomial` degree closure, exact decomposition $\tilde{f} = \mathbf{E}\hat{f} + \mathbf{E}_1\hat{f}'$, conditional identity $\mathbf{E}^+\tilde{f}(\tilde{\mathbf{x}}) = \hat{f}(\hat{\mathbf{x}})$, Theorem 2 (Conditional equivalence), and HDHB / RHB / AFT collocation counts. |
| [`PolynomialRecasting.lean`](Papers/arxiv_2203_02990/PolynomialRecasting.lean) | Second-order Duffing ODE & `MvPolynomial` state-space equivalence (Section 3.1), and second-order Rayleigh–Plesset ODE, degree-4 polynomial recasting, Grönwall invariant conservation $u_0 u_2 = 1$, and exact recasting equivalence (Section 3.2). |
| [`NonlinearApplications.lean`](Papers/arxiv_2203_02990/NonlinearApplications.lean) | Instantiation of RHB–HB conditional equivalence on the Duffing and recast Rayleigh–Plesset systems, damped forced cubic Duffing solution with HDHB aliasing failure, Rayleigh–Plesset equilibrium witness, and quartic aliasing separation. |

## Source-to-Lean Correspondence

All paper-defined declarations below are in namespace `Papers.arxiv_2203_02990.HarmonicBalance`.

| Paper Location (`arXiv:2203.02990v2`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2.1, Fig. 1: HDHB / RHB / AFT counts | `hdhbCollocCount`, `rhbCollocCount`, `aftCollocCount`, `hdhbCollocCount_lt_rhbCollocCount`, `rhbCollocCount_lt_aftCollocCount`, `aliasingMatrix_hdhb_ne_zero`, `aliasingMatrix_rhb_eq_zero`, `aliasingMatrix_aft_eq_zero` |
| Section 2.2, Eq. (1) | `IsNonautPeriodicODESol`, `isHBAlgebraicSol_iff_isNonautPeriodicODESol_of_closed` |
| Section 2.2, Eq. (2) | `trigMode`, `fourierSeriesEval`, `fourierSeriesEval_eq_sum_Icc` |
| Section 2.2, Eq. (3) | `hasDerivAt_fourierSeriesEval_sum_Icc`, `hasDerivAt_fourierSeriesEval` |
| Section 2.2, Eq. (4) | `harmonicBlockJ`, `harmonicDerivMatrix`, `IsHBAlgebraicSol`, `hbVectorFieldOperator` |
| Section 2.2, Eq. (5) | `collocationMatrix`, `collocationEval_eq_matrixVecAct` |
| Section 2.2, Eq. (6) & $\mathbf{E}^+$ | `collocationPinv`, `collocationPinv_mul_collocationMatrix`, `rank_collocationMatrix_eq_iff`, `isMoorePenroseInverse_collocationMatrix`, `collocationMatrix_pinv_eq` |
| Section 2.2, Eq. (7) | `IsRHBAlgebraicSol`, `rhbCollocationOperator`, `isRHBAlgebraicSol_collocationMatrix_iff` |
| Section 2.3, Rules of aliasing | `aliasingLimit`, `aliasedWavenumber`, `cos_aliasedWavenumber_eq`, `sin_aliasedWavenumber_eq` |
| Section 2.3, Theorem 1 (Dealiasing) | `dealiasing_intervals_disjoint`, `dealiasing_all_modes_disjoint`, `not_dealiasing_of_le`, `dealiasing_iff` |
| Section 2.4, Higher-harmonic & aliasing matrices $\mathbf{E}_1, \mathbf{E}_{\mathrm{A}}$ | `higherHarmonicMatrix`, `aliasingMatrix`, `collocationEval_highOrder_eq_matrixVecAct`, `collocationPinv_highOrder_eval_eq` |
| Section 2.4, Table 1 & items 1–6 | `aliasingMatrix_zero_two_mul*`, `aliasingMatrix_zero_two_mul_add_one*`, `aliasingMatrix_two_mul_two_mul*`, `aliasingMatrix_two_mul_two_mul_add_one*`, `aliasingMatrix_two_mul_sub_one_two_mul*`, `aliasingMatrix_two_mul_sub_one_two_mul_add_one*`, `aliasingMatrix_eq_zero_iff` |
| Section 2.4, Theorem 2 (Conditional equivalence) & conditional identity | `conditional_identity_trigPoly`, `conditional_identity_operator`, `conditional_identity_mvPolynomial`, `conditional_equivalence_rhb_hb`, `conditional_equivalence_rhb_hb_of_range`, `conditional_equivalence_mvPolynomial` |
| Section 3.1, Nonlinear Duffing equation | `IsDuffingPeriodicSol`, `duffingPolyField`, `duffingVectorField`, `isNonautPeriodicODESol_duffing_iff`, `duffing_rhb_iff_hb`, `cubicDuffing_hb_sol`, `cubicDuffing_rhb_sol`, `cubicDuffing_hdhb_aliasing_failure` |
| Section 3.2, Rayleigh–Plesset equation & degree-4 recasting | `IsRayleighPlessetPeriodicSol`, `recastRayleighPlessetPolyField`, `recastRayleighPlessetVectorField`, `recastRayleighPlesset_invariant`, `rayleighPlesset_iff_recastPolyODE`, `recastRayleighPlesset_rhb_iff_hb`, `rayleighPlesset_equilibrium_witness`, `rayleighPlesset_quartic_aliasing_separation` |
