# Smooth Linearization of Nonautonomous Dynamics under Polynomial Behaviour

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2210.04804v1` by Lucas Backes, Davor Dragičević, and Wenmeng Zhang.

## Formalization Notes

The following discrepancies in `arXiv:2210.04804v1` were identified during formalization and
verified with compiling Lean 4 counterexamples in `Papers/arxiv_2210_04804/ExamplesLinear.lean` and
`Papers/arxiv_2210_04804/ExamplesAndCounterexamples.lean`.

### 1. Upper bound $\alpha_1 \le 1$ on the local Hölder exponent in Theorems 2, 4, and 6

- **Source location (`arXiv:2210.04804v1`)**:
  - Theorem 2 (Section 3.2, Eq. (3.7));
  - Theorem 4 (Section 4.2, Eq. (4.19));
  - Theorem 6 (Section 5.4, local Hölder estimates for the conjugacies).
- **Note**:
  Eq. (3.7) allows any constant $\alpha_1 \in \mathbb{R}$ satisfying
  $$0 < \alpha_1 < \min\left\{\frac{\ln a_{k+1} - \ln b_k}{\ln b_r},\; \frac{\ln a_{k+1} - \ln b_k}{\ln a_1^{-1}}\right\}$$
  without recording $\alpha_1 \le 1$ (which is explicitly required as $\alpha_1 \in (0, 1]$ in the
  cited external result `[DZZ20, Lemma 4]`, *Proc. London Math. Soc.* **121** (2020), 32–50). When
  the center spectral gap $a_{k+1} / b_k$ exceeds $\max\{b_r, a_1^{-1}\}$ — as occurs in Examples 1
  and 2, where $r = 2$, $k = 1$, $a_1 = b_1 = 1/2$, and $a_2 = b_2 = 2$ give the upper bound
  $(\ln 2 - \ln(1/2)) / \ln 2 = 2$ — any choice $\alpha_1 \in (1, 2)$ satisfies Eq. (3.7) and all
  remaining hypotheses of Theorems 2, 4, and 6. However, on any nontrivial real normed space, a
  function satisfying $\|h(x) - h(y)\| \le L \|x - y\|^{\alpha_1}$ on a closed ball of positive
  radius $\rho > 0$ with $\alpha_1 > 1$ has zero derivative on the open ball and is therefore
  constant there, contradicting injectivity of the conjugating homeomorphisms $h_n$, $\psi_n$, and
  $H(t, \cdot)$. (In addition, the statements of Theorems 4 and 6 refer to Theorem 3 rather than
  Theorem 2 when recalling $\alpha_1$ and $\varrho$.)
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2210_04804.counterexample_theorem2_alpha1_gt_one`
    (`Papers/arxiv_2210_04804/ExamplesAndCounterexamples.lean`), using $\alpha_1 = 3/2$ on the
    dyadic block sequence of Example 1 on $\mathbb{R}^2$;
  - `Papers.arxiv_2210_04804.counterexample_theorem4_alpha1_gt_one`
    (`Papers/arxiv_2210_04804/ExamplesAndCounterexamples.lean`), using $\alpha_1 = 3/2$ on Example 1;
  - `Papers.arxiv_2210_04804.counterexample_theorem6_alpha1_gt_one`
    (`Papers/arxiv_2210_04804/ExamplesAndCounterexamples.lean`), using $\alpha_1 = 3/2$ on Example 2.
- **Amended Lean statements**:
  `Papers.arxiv_2210_04804.exists_nat_holder_diff_linearization`,
  `Papers.arxiv_2210_04804.exists_poly_holder_diff_linearization`, and
  `Papers.arxiv_2210_04804.exists_cont_poly_holder_diff_linearization` (together with their
  `_euclidean` specializations) include the explicit hypothesis `hα₁_le_one : α₁ ≤ 1`, matching
  `[DZZ20, Lemma 4]`, and are instantiated at $\alpha_1 = 1$ on Examples 1 and 2 in
  `exampleDyadic_holder_diff_linearization`, `exampleDiscrete_holder_diff_linearization`, and
  `exampleCont_holder_diff_linearization`.

### 2. Nonuniformity bound $\varepsilon < \lambda$ in Examples 1 and 2 (Definition 2)

- **Source location (`arXiv:2210.04804v1`)**:
  - Definition 2 (Section 2.1, Eqs. (2.5)–(2.6));
  - Example 1 (Section 4.1);
  - Example 2 (Section 5.3).
- **Note**:
  Examples 1 and 2 note that their linear parts $A_n = \mathrm{diag}(n/(n+1), (n+1)/n)$ and
  $A(t) = \mathrm{diag}(-1/t, 1/t)$ do not admit a nonuniform strong exponential dichotomy. In
  Definition 2, the parameters are constrained only by $K > 0$, $a \ge \lambda > 0$, and
  $\varepsilon \ge 0$ without the standard Barreira–Pesin nonuniformity condition
  $\varepsilon < \lambda$. If $\varepsilon \ge \lambda$ is permitted, setting $P = 0$,
  $K = a = \lambda = 1$, and $\varepsilon = 2$ makes
  $\exp(-\lambda(m - n) + \varepsilon m) = \exp(m + n)$ dominate the polynomial cocycle norm
  $(m + 1)/(n + 1)$ for all $m \ge n \ge 0$ (and similarly $t/s \le \exp(t + s)$ for
  $t \ge s \ge 1$).
- **Compiling Lean counterexamples and amended statements**:
  - Unconstrained $\varepsilon \ge \lambda$ witnesses:
    `Papers.arxiv_2210_04804.hasNonunifStrongExpDichotomyOnWith_ge_exampleDiscreteOp`
    (`Papers/arxiv_2210_04804/ExamplesLinear.lean`) and
    `Papers.arxiv_2210_04804.hasContNonunifStrongExpDichotomyWith_ge_exampleContGen`
    (`Papers/arxiv_2210_04804/ExamplesAndCounterexamples.lean`).
  - Sharp non-existence under $\varepsilon < \lambda$ (including uniform $\varepsilon = 0$):
    `Papers.arxiv_2210_04804.not_hasNonunifStrongExpDichotomyOnWith_lt_exampleDiscreteOp` and
    `Papers.arxiv_2210_04804.not_hasUnifStrongExpDichotomyOn_exampleDiscreteOp`
    (`Papers/arxiv_2210_04804/ExamplesLinear.lean`), and
    `Papers.arxiv_2210_04804.not_hasContNonunifStrongExpDichotomyWith_lt_exampleContGen`
    (`Papers/arxiv_2210_04804/ExamplesAndCounterexamples.lean`).

## Source & Attribution

- **Title**: *Smooth linearization of nonautonomous dynamics under polynomial behaviour*
- **Author(s)**: Lucas Backes, Davor Dragičević, Wenmeng Zhang
- **Copyright**: Copyright © 2022 Lucas Backes, Davor Dragičević, Wenmeng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04804 (`arXiv:2210.04804v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundational Assumptions

All definitions, propositions, lemmas, corollaries, theorems, infinite-dimensional Hilbert-space
extensions (Section 4.3), and examples from `arXiv:2210.04804v1` are formalized in
`namespace Papers.arxiv_2210_04804`:

- **Proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - Discrete cocycles, nonuniform and norm-sequence polynomial and exponential dichotomies, and
    dichotomy spectra (Definitions 1–6);
  - Lyapunov-norm characterizations and dyadic block reduction $B_n = \mathcal{A}(2^{n+1}, 2^n)$
    (Propositions 1–3 and Corollary 1);
  - Appendix B weighted stable subspaces, uniqueness of initial ranges, closedness and local
    constancy on the resolvent, and finite closed-interval decomposition of the one-sided
    exponential and polynomial dichotomy spectra (Lemmas 2–6, Corollary 4, Proposition 4, and
    Corollary 2), together with the complexification modulus-spectrum identity
    $|\sigma(B^*)| = \Sigma_{ED, \mathbb{B}, \mathcal{S}'}$
    (`Dynamics.complexModulusSpectrum_seqShiftCLE`);
  - Hilbert-space orthogonal spectral decomposition and two-sided extension from $\mathbb{Z}^+$ to
    $\mathbb{Z}$ in the proofs of Theorems 1 and 2 and Section 4.3;
  - Discrete Gronwall inequality (Lemma 1) and forward/backward Duhamel and $C^{1,1}$ estimates for
    the invertible nonlinear discrete cocycle $\mathcal{G}(m, n)$;
  - Continuous-time linear evolution families on $[1, \infty)$, Lyapunov norms, time-one
    discretization equivalence, and spectrum equality (Definitions 7–8, Propositions 5–6, and
    Corollary 3);
  - Global semilinear ODE flow $\varphi(t, s; x)$ on $[1, \infty)$, variation of constants, joint
    $C^1$ smoothness, and unit-interval Gronwall estimates;
  - Planar linear and Gaussian-bump systems in Examples 1 and 2, exponential-dichotomy comparisons,
    and counterexamples for $\alpha_1 > 1$ (see `## Formalization Notes`).

- **External published megatheorem imported from `PaperLib`**:
  The Banach-space shift-operator linearization steps in Appendix A and Theorems 1–6 use standard
  Lean axioms together with the peer-reviewed published megatheorem registered in
  `PaperLib.Dynamics.Nonautonomous.SpectralBandLinearization`:
  - `PaperLib.Dynamics.banach_spectral_band_linearization` (instantiated via its shift-space
    corollaries `PaperLib.Dynamics.dragicevic_zhang_zhang_c1_shift_linearization` and
    `PaperLib.Dynamics.dragicevic_zhang_zhang_holder_diff_shift_linearization`) — Zhang, Zhang, and
    Jarczyk, *Math. Ann.* **358** (2014), 69–113, Theorem 1; Rodrigues and Solà-Morales,
    *J. Dynam. Differential Equations* **16** (2004), 767–793; Dragičević, Zhang, and Zhang,
    *Math. Z.* **292** (2019), 1175–1193, Theorem 2 and Appendix (global fiber-preserving $C^1$
    shift linearization under spectral-band gap and narrow-band conditions, used in Theorem 7 and
    Theorems 1, 3, and 5); and Dragičević, Zhang, and Zhang, *Proc. London Math. Soc.* **121**
    (2020), 32–50, Lemma 4 (global fiber-preserving homeomorphism shift linearization simultaneously
    tangent to the identity at $0$ and locally $\alpha_1$-Hölder continuous for $0 < \alpha_1 \le 1$
    under narrow-band conditions without spectral gap, used in Theorems 2, 4, and 6).

Two source repairs (including the standard metric bound $\alpha_1 \le 1$ in Theorems 2, 4, and 6)
are documented with compiling counterexamples in `## Formalization Notes`.

## Module Structure

| Module | Paper Sections & Results |
|:--- |:--- |
| `Papers/arxiv_2210_04804/Defs.lean` | §2.1–§2.3: Discrete cocycles `pnatCocycle` and `natCocycle`, dyadic blocks `dyadicBlockOp`, and Definitions 1–6. |
| `Papers/arxiv_2210_04804/NormEquivalence.lean` | §2.2–§2.3: Propositions 1, 2, and 3, explicit Lyapunov norm sequence `polyLyapunovNormSeq`, and Corollary 1. |
| `Papers/arxiv_2210_04804/DichotomySpectrum.lean` | §2.3 & Appendix B: Weighted stable subspaces `natStableSubspace`, Lemmas 2–6, Corollary 4, and Proposition 4. |
| `Papers/arxiv_2210_04804/ExponentialLinearization.lean` | §2.3, §3.1–§3.2, §4.3 & Appendix A: Corollary 2, Appendix A Theorem 7, Hilbert-space two-sided spectral extension, Theorem 1, and Theorem 2. |
| `Papers/arxiv_2210_04804/NonlinearCocycle.lean` | §4.1: Discrete Gronwall inequality (Lemma 1), harmonic-logarithmic bounds, invertible nonlinear cocycle `polyNonlinearCocycle`, and dyadic perturbation estimates Eqs. (4.9) and (4.13). |
| `Papers/arxiv_2210_04804/DiscreteLinearization.lean` | §4.1–§4.3: Theorem 3 and Theorem 4 on general real Hilbert spaces and `EuclideanSpace ℝ (Fin d)`. |
| `Papers/arxiv_2210_04804/ContinuousDichotomy.lean` | §5.1–§5.2: Continuous evolution family `contLinearEvol` on $[1, \infty)$, Definitions 7–8, Propositions 5 and 6, and spectrum equality of Corollary 3. |
| `Papers/arxiv_2210_04804/SemilinearFlow.lean` | §5.3–§5.4: Semilinear ODE flow `semilinearFlow` on $[1, \infty)$, variation-of-constants formula, variational derivative identity, joint $C^1$ smoothness, and unit-interval Gronwall bounds. |
| `Papers/arxiv_2210_04804/ContinuousLinearization.lean` | §5.2–§5.4: Finite-band part of Corollary 3, Theorem 5, and Theorem 6. |
| `Papers/arxiv_2210_04804/ExamplesLinear.lean` | §4.1 & §5.3: Gaussian bump $\xi(s) = s^2 e^{-s^2}$ bounds, planar systems of Examples 1 and 2, polynomial dichotomy spectra $\{-1, 1\}$, and discrete exponential-dichotomy comparisons. |
| `Papers/arxiv_2210_04804/ExamplesAndCounterexamples.lean` | §4.1–§4.2 & §5.3–§5.4: Nonlinear instantiations of Theorems 1–6 on Examples 1 and 2, continuous exponential-dichotomy comparisons, and compiling counterexamples at $\alpha_1 = 3/2$ for `## Formalization Notes`. |
