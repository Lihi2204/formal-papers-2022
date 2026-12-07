# Formalization of `arxiv-2212.00835` (`arXiv:2212.00835v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`module` system) formalization of **Anna Canale (A. Canale)**, *Multipolar potentials and
weighted Hardy inequalities*, `arXiv:2212.00835v1`, built on `Mathlib`, `TauCeti`, and
`PaperLib` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Multipolar potentials and weighted Hardy inequalities*
- **Author(s)**: A. Canale
- **Copyright**: Copyright © 2022 A. Canale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00835 (`arXiv:2212.00835`, formalized version `arXiv:2212.00835v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancy Summary

- **Canonical carriers**: Built on `WeightedSobolev.WeightedH1`, `WeightedSobolev.MemWeightedH1`,
  `MeasureTheory.weightedLebesgue`, `TauCeti.W1p`, `TauCeti.MemW1pLoc`, and
  `TauCeti.Distributions.TestFunction` (`𝓓(⊤, ℝ)`).
- **Formalized mathematical content**: All definitions, hypotheses $H_1)$–$H_4)$, near-pole
  asymptotic $V(x)|x - a_i|^2 \to n - 1$ (`main.tex` L308), unweighted and weighted multipolar
  remainder identities (Eq. (2.10), Eq. (2.11)), classical directional
  derivative and divergence formulas (Eq. (2.8), `main.tex` L421–424, and repaired
  Eq. (2.9)), main weighted multipolar Hardy inequality (Theorem 2.1,
  Eq. (2.4), Eq. (2.5)), Remarks 2.2–2.4
  ($H_1) \implies H_3)$, density and extension from $C_c^\infty(\mathbb{R}^N \setminus \{a_1,\dots,a_n\})$,
  $\mu = 1$ specialization to Cazacu–Zuazua, and parametric / optimal pole-splitting bounds
  Eq. (2.12) with constant $c_{N,n,\mu}$), local Sobolev regularity
  $f \in H^1_{\mu,\mathrm{loc}}$ under $H_4)(i)$, and sharpness / optimality (Theorem 3.1,
  Eq. (3.1)), plus explicit concrete witnesses in $\mathbb{R}^3$
  and $\mathbb{R}^2$.
- **Background survey prose**: Section 1 (`main.tex` L94–238) surveys
  motivating literature and parabolic evolution problems `(P)`; its potential definition Eq. (1.4)
  and unweighted multipolar Hardy limit are formalized, while survey citations to external parabolic
  existence/blow-up papers are outside the scope of Canale's own theorems.
- **Discrepancies repaired** (see [Formalization Notes](#formalization-notes)):
  1. `main.tex` L383–386 omits the factor $\beta^2 = (N - 2)^2 / n^2$ in $V = -\Delta f / f$ at
     $\beta = (N - 2) / n$; refuted by `counterexample_neg_laplacian_div_eq_potential_printed` and
     proved exactly by `neg_trace_fderiv_gradient_multipolarProfile_div_eq`.
  2. `main.tex` L412–418 and L429–440 apply whole-space Hardy's inequality directly on an arbitrary
     compact set $K$ without a cutoff function; refuted for $\mu = 1$ by
     `counterexample_compact_hardy_field_printed` and
     `counterexample_compact_hardy_coordDeriv_printed`, and repaired via local cutoff Hardy bounds
     yielding `locallyIntegrable_multipolarField`, `locallyIntegrable_multipolarFieldCoordDeriv`,
     and `locallyIntegrable_multipolarFieldDiv`.
  3. Eq. (2.9) (`main.tex` L446–455, esp. L451) prints `-2` before
     $\int |\nabla(\varphi/f)|^2 f^2\,d\mu$ instead of `-1`; refuted by
     `counterexample_divF_right_printed` and proved exactly with `-1` by
     `integral_multipolarFieldDiv_mul_sq_eq_repaired`.

## Module Map

| Module | Source correspondence (`main.tex`, `arXiv:2212.00835v1`) | Main declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2212_00835.lean` | Umbrella re-export of all paper modules | Re-exports `Defs` through `Examples` |
| `Papers/arxiv_2212_00835/Defs.lean` | Eq. (1.4), Eq. (2.3), L308 pole asymptotic, Eq. (2.1), Eq. (2.2), Eq. (2.6), Eq. (2.7), $H_1)$–$H_4)$ | `multipolarPotential`, `tendsto_multipolarPotential_mul_norm_sub_sq`, `multipolarProfile`, `multipolarLogGrad`, `multipolarField`, `weightedMultipolarDrift`, `canaleBeta`, `canaleConstant`, `canaleBetaOpt`, `canaleConstantOpt`, `canaleWeight`, `HypothesisH1`–`HypothesisH4`, `trace_fderiv_gradient_multipolarProfile_div_eq`, `neg_trace_fderiv_gradient_multipolarProfile_div_eq`, `weightedMultipolarDrift_ae_eq_of_contDiffOn` |
| `Papers/arxiv_2212_00835/UnweightedRemainder.lean` | Unweighted Cazacu–Zuazua remainder & $L^1_{\mathrm{loc}}$ estimates for $F_j, \partial_j F_j, \mathrm{div}\,F$ (`L403–443`) | `w1pIntegralNormGradientSqEqMultipolarRemainder`, `w1pIntegralMultipolarPotentialMulValueSqLe`, `integral_abs_multipolarField_inner_le`, `locallyIntegrable_multipolarField`, `integral_abs_multipolarFieldCoordDeriv_le`, `locallyIntegrable_multipolarFieldCoordDeriv`, `locallyIntegrable_multipolarFieldDiv` |
| `Papers/arxiv_2212_00835/Remainder.lean` | Weighted integrability, Eq. (2.10), Eq. (2.11), Eq. (2.8), `L421–424` directional derivative, repaired Eq. (2.9) | `integral_norm_gradient_sq_eq_multipolar_remainder`, `integral_norm_gradient_sq_eq_optimal_multipolar_remainder`, `trace_fderiv_multipolarField_eq_div`, `fderiv_multipolarField_inner_eq`, `fderiv_multipolarField_inner_ae_eq_multipolarFieldCoordDeriv`, `integral_multipolarFieldDiv_mul_sq_eq`, `integral_multipolarFieldDiv_mul_sq_eq_repaired` |
| `Papers/arxiv_2212_00835/WeightedInequality.lean` | Theorem 2.1 (Eq. (2.4), Eq. (2.5)), Remarks 2.2 (`L530–535`) & 2.3 (`L537–539`) | `weightedMultipolarHardy`, `hypothesisH3_of_hypothesisH1`, `exists_testFunction_compl_poles_approx`, `exists_bdd_compactSupport_compl_poles_approx`, `weightedMultipolarHardy_testFunction`, `weightedMultipolarHardy_testFunction_of_compl_poles`, `cazacuZuazua_of_weightedMultipolarHardy` |
| `Papers/arxiv_2212_00835/ParametricInequality.lean` | Remark 2.4 (Eq. (2.12), $c_{N,n,\mu}$, `L541–568`) | `canaleQuadratic_eq`, `canaleQuadratic_le_canaleConstantOpt`, `weightedMultipolarHardy_parametric`, `weightedMultipolarHardy_parametric_doubleSum`, `weightedMultipolarHardy_optBeta`, `weightedMultipolarHardy_optBeta_doubleSum` |
| `Papers/arxiv_2212_00835/Optimality.lean` | Section 3: $f \in H^1_{\mu,\mathrm{loc}}$ under $H_4)(i)$ (`L601–602`), Eq. (3.1), Theorem 3.1 | `memWeightedH1_multipolarProfile`, `exists_optimality_test_sequence`, `weightedMultipolarHardy_optimal`, `not_forall_weightedMultipolarHardy_of_lt` |
| `Papers/arxiv_2212_00835/Examples.lean` | Gaussian weight Eq. (2.2) witness, errata counterexamples (`L383–386`, `L412–440`, Eq. (2.9)), 2D failure (`N ≥ 3` sharpness) | `gaussianPoles`, `gaussianWeight`, `gaussian_witness_joint_nonvacuity`, `counterexample_divF_right_printed`, `counterexample_neg_laplacian_div_eq_potential_printed`, `counterexample_compact_hardy_field_printed`, `counterexample_compact_hardy_coordDeriv_printed`, `exists_testFunction_not_integrable_multipolarPotential_mul_sq`, `exists_testFunction_compl_poles_integral_norm_gradient_sq_lt` |

## Joint Non-Vacuity & Sharpness Witnesses

- `gaussian_witness_joint_nonvacuity` constructs an explicit witness on `EuclideanSpace ℝ (Fin 3)`
  with distinct poles $a_0 = 0$, $a_1 = e_0$, Gaussian weight $\mu(x) = \exp(-(\|x\|^2 + \|x - e_0\|^2))$,
  parameters $K_\mu = -1/2$, $C_\mu = 3$, and a nonzero test function $\varphi \in H^1_\mu$
  simultaneously satisfying $H_1)$, $H_2)$ (at both `canaleBeta` and `canaleBetaOpt`), $H_3)$,
  $H_4)$, $c_{3,\mu} = 1/16 > 0$, and $0 < \int V \varphi^2\,d\mu$.
- `exists_testFunction_not_integrable_multipolarPotential_mul_sq` and
  `exists_testFunction_compl_poles_integral_norm_gradient_sq_lt` show that in dimension $N = 2$ both
  $V \varphi^2 \in L^1$ on $C_c^\infty(\mathbb{R}^2)$ and any positive Cazacu–Zuazua constant on
  $C_c^\infty(\mathbb{R}^2 \setminus \{a_0, a_1\})$ fail.

## Formalization Notes

### Formalization Errata: `arxiv-2212.00835` (`arXiv:2212.00835v1`)

All citations below refer strictly to the compiled body of `main.tex`
(`arXiv:2212.00835v1`, A. Canale, *Multipolar potentials and weighted Hardy inequalities*).

### 1. Omitted factor $\beta^2 = (N - 2)^2 / n^2$ in $V = -\Delta f / f$ (Section 2, `main.tex` L383–386)

- **Source statement (`arXiv:2212.00835v1`, Section 2, `main.tex` L383–386)**:
  Following Eq. (2.7), the paper observes:
  $$
  V = -\frac{\Delta f}{f} \qquad \text{if} \quad \beta = \frac{N - 2}{n}.
  $$
- **Statement discrepancy**:
  Substituting $\beta = \frac{N - 2}{n}$ into Eq. (2.7) (`L363`),
  $$
  \frac{\Delta f}{f} = \sum_{i=1}^n \frac{n\beta^2 - \beta(N - 2)}{|x - a_i|^2} - \beta^2 V,
  $$
  cancels the first sum and yields
  $$
  -\frac{\Delta f}{f} = \beta^2 V = \frac{(N - 2)^2}{n^2} V,
  $$
  which differs from $V$ whenever $N - 2 \ne n$ and $V(x) > 0$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2212_00835.counterexample_neg_laplacian_div_eq_potential_printed` in
  `Papers/arxiv_2212_00835/Examples.lean` takes `EuclideanSpace ℝ (Fin 3)` (`N = 3`), distinct
  poles `gaussianPoles` (`n = 2`, $\beta = 1/2$), and $x_0 = 3 e_1 \notin \{a_0, a_1\}$, proving
  $0 < V(x_0)$ and $-(\Delta f / f)(x_0) = \frac{1}{4} V(x_0) \ne V(x_0)$.
- **Repaired Lean statement**:
  `Papers.arxiv_2212_00835.neg_trace_fderiv_gradient_multipolarProfile_div_eq` in
  `Papers/arxiv_2212_00835/Defs.lean` proves the exact identity
  $-(\Delta f / f)(x) = \frac{(N - 2)^2}{n^2} V(x)$ for every $n \ge 1$ and $x \notin \mathrm{range}\,a$.

### 2. Compact-set Hardy bounds on $F_j$ and $\partial_j F_j$ without cutoff (Section 2, `main.tex` L412–418 and L429–440)

- **Source statements (`arXiv:2212.00835v1`, Section 2, `main.tex` L409–419 and L427–441)**:
  To justify $F_j, \partial_j F_j \in L^1_{\mathrm{loc}}(\mathbb{R}^N)$ under $H_1)$, the paper
  applies classical whole-space Hardy's inequality directly to $\sqrt{\mu} \in H^1_{\mathrm{loc}}(\mathbb{R}^N)$
  on an arbitrary compact set $K \subset \mathbb{R}^N$, writing:
  $$
  \int_K |F_j|\,dx
  \le \frac{2\beta n}{N - 2} \left(\int_K |\nabla\sqrt{\mu}|^2\,dx\right)^{1/2}
      \left(\int_K \mu(x)\,dx\right)^{1/2}
  $$
  (`L412–418`) and
  $$
  \int_K \left|\frac{\partial F_j}{\partial x_j}\right|\,dx
  \le \frac{3\beta n}{c_o(N)} \int_K |\nabla\sqrt{\mu}|^2\,dx
    + 2\beta \sum_{i=1}^n \left(\int_K \frac{\mu(x)}{|x - a_i|^2}\,dx\right)^{1/2}
      \left(\int_K |\nabla\sqrt{\mu}|^2\,dx\right)^{1/2}
  $$
  (`L429–440`, with $c_o(N) = \frac{(N - 2)^2}{4}$).
- **Statement discrepancy**:
  Classical Hardy's inequality $\int \frac{v^2}{|x - a_i|^2}\,dx \le c_o(N)^{-1} \int |\nabla v|^2\,dx$
  requires $v \in H^1(\mathbb{R}^N)$ (or $v \in H^1_0(K)$ vanishing on $\partial K$), not merely
  $v = \sqrt{\mu} \in H^1_{\mathrm{loc}}(\mathbb{R}^N)$ on an arbitrary compact set $K$. For the
  constant unit weight $\mu \equiv 1$ (which satisfies $H_1)$ and $H_2)$ with $K_\mu = C_\mu = 0$),
  $\nabla\sqrt{\mu} = 0$ a.e., so the printed right-hand sides of both estimates vanish identically
  on every compact set $K$, whereas both left-hand sides are strictly positive on compact balls with
  nonempty interior.
- **Compiling Lean counterexamples**:
  `Papers.arxiv_2212_00835.counterexample_compact_hardy_field_printed` and
  `Papers.arxiv_2212_00835.counterexample_compact_hardy_coordDeriv_printed` in
  `Papers/arxiv_2212_00835/Examples.lean` exhibit explicit witnesses on `EuclideanSpace ℝ (Fin 3)`
  with $\mu \equiv 1$, distinct poles `gaussianPoles`, $\beta = 1/2$, unit coordinate directions,
  and compact ball $K = \overline{B}(3 e_0, 1/2)$, proving the printed right-hand sides are $0$
  while both left-hand sides are strictly positive.
- **Repaired Lean statements**:
  Multiplying $\sqrt{\mu}$ by a smooth compactly supported cutoff $\chi \equiv 1$ on $K$ and
  applying whole-space Hardy's inequality to $\chi \sqrt{\mu} \in H^1(\mathbb{R}^N)$ establishes
  $\mu / |x - a_i|^2 \in L^1_{\mathrm{loc}}(\mathbb{R}^N)$
  (`WeightedSobolev.locallyIntegrable_div_norm_sub_sq_of_memW1pLoc_sqrt`). Combining this with the
  exact Cauchy–Schwarz compact-set bounds `integral_abs_multipolarField_inner_le` and
  `integral_abs_multipolarFieldCoordDeriv_le` yields the desired local integrability
  `locallyIntegrable_multipolarField`, `locallyIntegrable_multipolarFieldCoordDeriv`, and
  `locallyIntegrable_multipolarFieldDiv` in `Papers/arxiv_2212_00835/UnweightedRemainder.lean`.

### 3. Coefficient `-2` vs `-1` in Eq. (2.9) (Section 2, `main.tex` L446–455, esp. L451)

- **Source statement (`arXiv:2212.00835v1`, Section 2, `main.tex` L446–455)**:
  In the proof of Theorem 2.1, Eq. (2.9) states that for
  smooth compactly supported test functions $\varphi \in C_c^\infty(\mathbb{R}^N)$:
  $$
  \int_{\mathbb{R}^N} \mathrm{div}\,F\,\varphi^2\,dx
  = 2 \int_{\mathbb{R}^N} \varphi \nabla\varphi \cdot \frac{\nabla f}{f}\,\mu\,dx
  = -2 \int_{\mathbb{R}^N} \left|\nabla\frac{\varphi}{f}\right|^2 f^2\,d\mu
    + \int_{\mathbb{R}^N} |\nabla\varphi|^2\,d\mu
    + \int_{\mathbb{R}^N} \left|\frac{\nabla f}{f}\right|^2 \varphi^2\,d\mu.
  $$
- **Statement discrepancy**:
  In the second equality (`L451`), the coefficient preceding $\int_{\mathbb{R}^N} |\nabla(\varphi/f)|^2 f^2\,d\mu$
  is printed as $-2$ rather than $-1$. Expanding the squared gradient on the preceding lines (`L458–462`),
  $$
  \left|\nabla\frac{\varphi}{f}\right|^2 f^2
  = |\nabla\varphi|^2 + \left|\frac{\nabla f}{f}\right|^2 \varphi^2 - 2\varphi\nabla\varphi\cdot\frac{\nabla f}{f},
  $$
  gives
  $$
  2\varphi\nabla\varphi\cdot\frac{\nabla f}{f}
  = -\left|\nabla\frac{\varphi}{f}\right|^2 f^2 + |\nabla\varphi|^2 + \left|\frac{\nabla f}{f}\right|^2 \varphi^2,
  $$
  with coefficient $-1$. This $-1$ coefficient is in fact what yields Eq. (2.10) (`L464–478`).
  Whenever $\int_{\mathbb{R}^N} |\nabla(\varphi/f)|^2 f^2\,d\mu > 0$, the printed `-2` formula strictly
  underestimates $\int_{\mathbb{R}^N} \mathrm{div}\,F\,\varphi^2\,dx$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2212_00835.counterexample_divF_right_printed` in
  `Papers/arxiv_2212_00835/Examples.lean` constructs an explicit witness on
  `EuclideanSpace ℝ (Fin 3)` with unit weight `μ = 1` (`HypothesisH1` and `HypothesisH2` with
  `K_μ = 0, C_μ = 0`), injective poles `gaussianPoles` (`a₀ = 0`, `a₁ = e₀`), critical exponent
  `β = canaleBeta 3 2 0 = 1 / 2`, and a smooth compactly supported bump `φ` centered away from the
  poles, proving `0 < ∫ ‖∇(φ/f)‖² f² dμ` and strictly refuting the `-2` equality.
- **Repaired Lean statements**:
  `Papers.arxiv_2212_00835.two_mul_value_inner_multipolarLogGrad_eq` (pointwise) and
  `Papers.arxiv_2212_00835.integral_multipolarFieldDiv_mul_sq_eq_repaired` (integral) in
  `Papers/arxiv_2212_00835/Remainder.lean` prove the exact identity with coefficient `-1`.
