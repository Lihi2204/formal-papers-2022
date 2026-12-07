# Formalization of *so(2,1) algebra, local Fermi velocity, and position-dependent mass Dirac equation*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *So (2, 1) algebra, local Fermi velocity, and position-dependent mass Dirac equation*
- **Author(s)**: Bijan Bagchi, Rahul Ghosh, Christiane Quesne
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2205.02017 (`arXiv:2205.02017v2`); DOI: https://doi.org/10.1088/1751-8121/ac8588; J. Phys. A55 (Math. Theor.) 375204 (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all analytical mathematical definitions, Lie-algebraic and differential
identities, operator factorizations, Riccati projections, potential classifications, ladder
eigenfunctions, qualitative potential-plot behaviors (Figures 1 and 2, `first0.1.png`,
`first1.png`, `second-0.1.png`, `second-10.png`), and asymptotic remarks across Sections 2–5 of the
compiled LaTeX source (`main-bis.tex`, `arXiv:2205.02017v2`) under
standard Lean axioms. Five discrepancies identified in the compiled source are formally disproved
by public zero-`sorry` counterexamples under standard Lean axioms and accompanied by sharp repaired
formulations (see `## Formalization Notes` below).

## Formalization Notes

Five mathematical discrepancies were identified in `main-bis.tex`
(`arXiv:2205.02017v2`). Each is verified with compiling standard-Lean-axioms counterexamples
together with a sharp repaired formulation inside `Papers.arxiv_2205_02017`, and all downstream
formulas, Riccati characterizations, Dirac correspondences, and qualitative Figure 1–2 properties are
formally proved under those sharp repairs (zero downstream results omitted):

1. **Prefactor and exponent in the first excited ladder state $\chi_1$ (`main-bis.tex:269`, Eq. (4.6))**:
   Given the ground state $\chi_0 \sim G^{k - 1/2} \exp(\int \sqrt{M} G\,dx)$ (Eq. (4.5)),
   evaluating `soGenJPlus` (`Papers.arxiv_2205_02017.soGenJPlus_ladderGroundState`) gives
   $$J_+\bigl(\chi_0(x) e^{ik\phi}\bigr) = 2\bigl(G(x) - k F(x)\bigr)\chi_0(x) e^{i(k+1)\phi},$$
   yielding prefactor $G - k F$ and exponent $k - 1/2$ (`ladderFirstExcitedRepaired`, proved in
   `soInvSqrtSchrodingerOp_ladderFirstExcitedRepaired` and `soCasimirOp_ladderFirstExcitedRepaired`)
   rather than $[G - (k - 1)F] G^{k - 3/2}$. Under all standing hypotheses (`IsSo21CoupledODE`,
   `HasDerivAt Φ`, `0 < G`) on $(M \equiv 1, F = \tanh, G = \operatorname{sech},
   \Phi = \arcsin \circ \tanh)$, `ladderFirstExcitedPaper_not_eigenfunction_forall_k` shows that
   `ladderFirstExcitedPaper` (and every nonzero complex multiple $c$) has operator residual
   $-3c \neq 0$ at $x = 0$ for every $k \in \mathbb{R}$.
2. **Bounded-domain first excited state $\chi_1$ (`main-bis.tex:326`, Eq. (4.18))**:
   On $|x| < 1$ with $F(x) = x$, $G(x) = b\sqrt{1 - x^2}$, and $k = 1/2$, the printed formula
   $\chi_1 \sim \bigl[b\sqrt{1 - x^2} + \frac{1}{2}x\bigr] (1 - x^2)^{-1/2} e^{b \arcsin x}$ inherits both
   the sign discrepancy and the spurious factor $(1 - x^2)^{-1/2}$ from Eq. (4.6).
   `modelAChi1Paper_not_eigenfunction` proves residual $-3b \neq 0$ at $x = 0$ (and failure for
   all nonzero multiples) whenever $b \neq 0$, `modelAChi1Paper_zero_not_eigenfunction` disproves
   the $b = 0$ case at $x = 1/2$, and `modelAChi1Repaired_eigenfunction` establishes the sharp
   solution $\chi_1^{\mathrm{rep}}(x) = (b\sqrt{1 - x^2} - \frac{x}{2}) e^{b \arcsin x}$.
3. **Exterior-domain PCT sign, $(F, G)$, and $V_s$ (`main-bis.tex:337-357`, Eqs. (4.19), (4.20), (4.23))**:
   On $|x| > 1$ with $M(x) = (x^2 - 1)^{-2}$, the choice $u(x) - c = \coth^{-1} x =
   \operatorname{artanh}(x^{-1})$ satisfies $u'(x) = -(x^2 - 1)^{-1} = -\sqrt{M(x)}$ rather than
   $+\sqrt{M(x)}$ (`modelC_paper_pct_sign_disproof`), and $(F(x) = x, G(x) = b\sqrt{x^2 - 1})$
   violates Eq. (2.9) (`modelC_paper_coupledODE_disproof`, `modelC_paper_coupledODE_disproof_pos`).
   Taking $u_{\mathrm{rep}}(x) - c = -\operatorname{artanh}(x^{-1})$ (`hasDerivAt_neg_artanh_inv`)
   gives $F(x) = -x$, $G(x) = b\sqrt{x^2 - 1}$, satisfying `IsSo21CoupledODE` on `{x | 1 < |x|}`
   (`isSo21CoupledODE_modelC_repaired`) and producing
   $V_s^{\mathrm{rep}} = (-\frac{1}{4} + k^2 + b^2)(x^2 - 1) + 2kbx\sqrt{x^2 - 1}$
   (`modelCVsRepaired`, `soPotential_modelC_repaired`). At $s = k = 1/2$,
   `modelCVsRepaired_half_eq_paper` shows both potentials agree identically, so $W$, $\chi_0$, and
   Figure 2 at $k = 1/2$ are unaffected.
4. **Exterior-domain first excited state $\chi_1$ and decay threshold (`main-bis.tex:373-375`, Eq. (4.27))**:
   Dropping the spurious $(x^2 - 1)^{-1/2}$ factor yields
   $\chi_1^{\mathrm{rep}}(x) = (b\sqrt{x^2 - 1} + \frac{x}{2}) e^{b \operatorname{arcosh} x}$,
   which solves the $s = 3/2$ eigenvalue equation for all $b \in \mathbb{R}$ and $x > 1$
   (`modelCChi1Repaired_eigenfunction`), while `modelCChi1Paper_not_eigenfunction` refutes
   `modelCChi1Paper (-1)` (and all nonzero multiples) at $x = 2$ under both `modelCVsRepaired` and
   `modelCVsPaper`. Moreover, while $\chi_0$ decays to $0$ as $x \to +\infty$ for all $b < 0$
   (`modelCChi0_tendsto_zero`), the repaired $\chi_1^{\mathrm{rep}}$ decays to $0$ for
   $b < -1$ (`modelCChi1Repaired_tendsto_zero`) and at the isolated cancellation point $b = -1/2$
   (`modelCChi1Repaired_neg_half_tendsto_zero`, where
   $-\frac{1}{2}\sqrt{x^2 - 1} + \frac{x}{2} = \frac{1}{2}e^{-\operatorname{arcosh} x}$): at
   $b = -1$ it tends to $-1/4$ (`modelCChi1Repaired_tendsto_neg_quarter`), and for
   $-1 < b < 0, b \neq -1/2$ its norm diverges to $+\infty$
   (`modelCChi1Repaired_norm_tendsto_atTop`). Note also that `main-bis.tex:375` calls
   $[1, +\infty)$ the "range" of $\cosh^{-1}(x)$, referring to its real domain $[1, +\infty)$.
5. **Symmetry and asymptotic behavior of $M(x)$ (`main-bis.tex:415`)**:
   $M(x) = (1 - x^2)^{-2} = (x^2 - 1)^{-2}$ is even about $x = 0$ (`modelAMass_even`,
   `modelCMass_even`), singular at $x = \pm 1$ (`modelAMass_tendsto_atTop_*`,
   `modelCMass_tendsto_atTop_*`), not symmetric about $x = 1$ or $x = -1$
   (`modelCMass_not_symm_one`, `modelCMass_not_symm_neg_one`), and decays to $0$ as $|x| \to \infty$
   (`modelCMass_tendsto_zero`, `modelCMass_tendsto_atBot_zero`) rather than approaching $1$
   (`modelCMass_not_tendsto_one`).

## Module Map

| Module | Source Coverage | Summary |
| :--- | :--- | :--- |
| [`Defs`](Papers/arxiv_2205_02017/Defs.lean) | Sections 2–3 | Shared $\mathrm{so}(2, 1)$, von Roos PDM, differential, and Dirac operator definitions |
| [`AlgebraAndPDM`](Papers/arxiv_2205_02017/AlgebraAndPDM.lean) | Section 2 | $\mathrm{so}(2, 1)$ triple and $\mathfrak{sl}_2$ equivalence, Casimir centrality and ladder shifts, von Roos PDM reduction and orderings, differential generators, Casimir reduction, and Liouville equivalence |
| [`DiracLFV`](Papers/arxiv_2205_02017/DiracLFV.lean) | Section 3 | Pauli matrices via `TauCeti.pauli`, constant and PDM + LFV Dirac Hamiltonians, upper/lower spinor disentanglement, Mustafa constancy condition, mass–LFV identity, Riccati projection, real-energy bound, and threshold zero mode |
| [`PotentialFamilies`](Papers/arxiv_2205_02017/PotentialFamilies.lean) | Section 4 (intro & 4.1) | First integral $\omega = (F^2 - 1)/G^2$, three PCT solution families and connected-domain classification, ladder ground state $\chi_0$, excited-state counterexample and repair, and constant-mass pseudoscalar potentials |
| [`BoundedAndLinearModels`](Papers/arxiv_2205_02017/BoundedAndLinearModels.lean) | Sections 4.2(a)–4.2(b) | Bounded-domain ($\lvert x \rvert < 1$) and linear ($u(x) = x$) LFV models, excited-state disproofs and sharp repair, Figure 1 global extrema/sign profile, and mass singularities at $x = \pm 1$ |
| [`ExteriorModel`](Papers/arxiv_2205_02017/ExteriorModel.lean) | Sections 4.2(c)–5 | Exterior-domain ($\lvert x \rvert > 1$) LFV model, PCT sign discrepancy and repair, excited-state disproof/repair, `b < -1` and `b = -1/2` decay analysis, complex continuation across $(-1, 1)$, Figure 2 branch profiles, Hartmann pole, and mass symmetry/asymptotic checks |

## Shared Upstream Foundations

Canonical mathematical infrastructure is imported from `Mathlib`, `TauCeti`, and `PaperLib`:
- `Mathlib.Algebra.Lie.Sl2` (`IsSl2Triple`)
- `TauCeti.LinearAlgebra.Matrix.Pauli` (`TauCeti.pauli`, Hermiticity, and product identities)
- `TauCeti.Analysis.SpecialFunctions.Hyperbolic` and `TauCeti.Analysis.SpecialFunctions.Artanh`
- `PaperLib.Analysis.SpecialFunctions.Arcosh`
- `Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv` and
  `TauCeti.Analysis.Calculus.ContDiff.Differentiable`
