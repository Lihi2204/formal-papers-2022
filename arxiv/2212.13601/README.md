# $q$-Deformed Coherent States Associated with $x_n^{q,\alpha} = (1 + \alpha q^{n-1})[n]_q$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *$q$-deformed coherent states associated with the sequence $x_n^{q,\alpha }=(1+\alpha q^{n-1})[n]_q$*
- **Authors**: Othmane El Moize, Zouhaïr Mouayn, Khalid Ahbli
- **Identifier**: `arXiv:2212.13601v1` (`math-ph`, submitted 2022-12-27)

## Overview & Scope

All mathematical statements in `arXiv:2212.13601v1` (Sections 1–4) are formalized in Lean 4 inside `namespace Papers.arxiv_2212_13601` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), reusing the canonical `q`-Pochhammer, `q`-analogue, and basic hypergeometric libraries from `PaperLib` alongside `Mathlib`'s inner product, `L^2`, and reproducing kernel Hilbert space infrastructure. (Remarks 4.1–4.2 are non-theorem historical/identification remarks outside the formalized theorem scope.)

1. **Generalized factorial, normalization factor & Rogers–Szegő generating function** (`Basic.lean`): parameter domain $0 < q < 1$, $-1 < \alpha < q$ (`IsValidParam`), convergence disk $\mathbb{C}_q = \{z \in \mathbb{C} : (1-q)|z|^2 < 1\}$ (`diskQ`), sequence $x_n^{q,\alpha}$ (`qAlphaSeq`), generalized factorial $x_n^{q,\alpha}!$ (`qAlphaFactorial`), coherent-state normalization $\mathcal{N}_{q,\alpha}(z\bar{z})$ (`normFactor`), Arïk–Coon specialization at $\alpha = 0$ (`normFactor_zero_eq_inv_qPochhammerInf`), and the Rogers–Szegő generating identity (`hasSum_rogersSzego_div_qPochhammer`).
2. **Coherent states & resolution of the identity** (`CoherentStates.lean`, `ResolutionOfIdentity.lean`): generalized $q$-coherent states $\vartheta_z^{q,\alpha}$ (`coherentState`), discrete radial measure (`radialMeasure`), planar measure $\nu_{q,\alpha}$ (`nuMeasure`), Stieltjes moment identity (`hasSum_radialMeasure_moment`), resolution of the identity on $\mathcal{H}_{q,\alpha}$ (`resolution_of_identity_basis`, `resolution_of_identity_finite`, `resolution_of_identity_span`), and specialization of radial weights to Arïk–Coon coherent states at $\alpha = 0$ (`radialWeight_zero`).
3. **$q$-Oscillator operators & Al-Salam–Chihara realization** (`ShiftOperators.lean`, `AlSalamChihara.lean`, `AlSalamChiharaGenerating.lean`, `AskeyWilsonBeta.lean`, `OrthogMeasure.lean`, `OrthogonalBasis.lean`, `OrthogonalBasisCompleteness.lean`): weighted shift operators $A_{q,\alpha}^-, A_{q,\alpha}^+$, position/momentum operators $X_{q,\alpha}, P_{q,\alpha}$ (`positionOp_apply_basis_succ`, `isSelfAdjoint_positionOp`), Al-Salam–Chihara polynomials $Q_n(\cos\theta; \sqrt{\alpha}, -\sqrt{\alpha} \mid q)$ (`alSalamChihara`, `alSalamChiharaTrig`), three-term recurrence (`polyBasis_three_term_recurrence`), generating function (`hasSum_polyBasis_generating`), Rogers–Szegő linearization and Jacobi triple product orthogonality (`rogersSzegoR_mul_rogersSzegoR`, `integral_jtp_mul_rogersSzego_trig`), orthogonality weight $\omega_{q,\alpha}$ (`orthogWeight`, `orthogMeasure`, `integral_polyBasis_mul_orthogMeasure`), and the orthonormal polynomial basis of $L^2(\mathcal{I}_q, \omega_{q,\alpha}(\xi)\,d\xi)$ (`polyOrthogBasis`, `coeFn_polyOrthogBasis`).
4. **Generalized Arïk–Coon space & Bargmann-type transform** (`ArikCoonAlphaSpace.lean`, `BargmannTransform.lean`, `BargmannCorollaries.lean`): closed subspace $\mathcal{A}_{q,\alpha}^2(\mathbb{C}) \subset L^2(\mathbb{C}, \nu_{q,\alpha})$ (`ArikCoonAlphaSpace`) with reproducing kernel $K_{q,\alpha}(z, w)$ (`reproducingKernel`, `reproducing_property`), coherent-state wavefunctions (`waveFunction_eq_phi21`), integral kernel $\mathcal{T}(z, \xi)$ (`bargmannKernel`), unitary Bargmann-type isomorphism $\mathcal{B}_\alpha^{(q)} : L^2(\mathcal{I}_q, \omega_{q,\alpha}) \xrightarrow{\sim} \mathcal{A}_{q,\alpha}^2(\mathbb{C})$ (`bargmannTransform`), repaired integral representation of Al-Salam–Chihara polynomials with Abel dilation and $\rho \to 1^-$ limit (Corollary 1, Eq. (378); see `## Formalization Notes`), and the $\alpha = 0$ Arïk–Coon specialization (Corollary 2, Eq. (384), `bargmannTransform_zero`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2212_13601/Basic.lean) | `IsValidParam`, `diskQ`, `qAlphaSeq`, `qAlphaFactorial`, `normFactor`, `normFactor_zero_eq_inv_qPochhammerInf`, `rogersSzego`, `hasSum_rogersSzego_div_qPochhammer` |
| [`CoherentStates.lean`](Papers/arxiv_2212_13601/CoherentStates.lean) | `coherentState`, `radialPoint`, `radialWeight`, `radialWeight_zero`, `radialMeasure`, `polarToComplex`, `nuMeasure`, `hasSum_radialMeasure_moment` |
| [`ResolutionOfIdentity.lean`](Papers/arxiv_2212_13601/ResolutionOfIdentity.lean) | `resolution_of_identity_basis`, `resolution_of_identity_finite`, `resolution_of_identity_span` |
| [`ShiftOperators.lean`](Papers/arxiv_2212_13601/ShiftOperators.lean) | `annihilationOp`, `creationOp`, `positionOp`, `momentumOp`, `positionOp_apply_basis_succ`, `isSelfAdjoint_positionOp` |
| [`AlSalamChihara.lean`](Papers/arxiv_2212_13601/AlSalamChihara.lean) | `alSalamChihara`, `alSalamChiharaTrig`, `polyBasis`, `polyBasis_three_term_recurrence` |
| [`AlSalamChiharaGenerating.lean`](Papers/arxiv_2212_13601/AlSalamChiharaGenerating.lean) | `polyBasis_eq_alSalamChihara`, `hasSum_polyBasis_generating` |
| [`AskeyWilsonBeta.lean`](Papers/arxiv_2212_13601/AskeyWilsonBeta.lean) | `rogersSzegoR`, `rogersSzegoR_mul_rogersSzegoR`, `hasSum_inv_qPochhammer_pair_trig`, `integral_jtp_mul_rogersSzego_trig` |
| [`OrthogMeasure.lean`](Papers/arxiv_2212_13601/OrthogMeasure.lean) | `orthogInterval`, `orthogWeight`, `orthogMeasure`, `integrableOn_orthogWeight` |
| [`OrthogonalBasis.lean`](Papers/arxiv_2212_13601/OrthogonalBasis.lean) | `integral_polyBasis_mul_orthogWeight`, `integral_polyBasis_mul_orthogMeasure` |
| [`OrthogonalBasisCompleteness.lean`](Papers/arxiv_2212_13601/OrthogonalBasisCompleteness.lean) | `polyOrthogBasis` (`OrthonormalBasis ℕ ℂ (Lp ℂ 2 (orthogMeasure q α))`), `coeFn_polyOrthogBasis` |
| [`ArikCoonAlphaSpace.lean`](Papers/arxiv_2212_13601/ArikCoonAlphaSpace.lean) | `arikCoonAlphaSubmodule`, `ArikCoonAlphaSpace`, `arikCoonAlphaBasis`, `reproducingKernel`, `reproducing_property` |
| [`BargmannTransform.lean`](Papers/arxiv_2212_13601/BargmannTransform.lean) | `waveFunction`, `waveFunction_eq_phi21`, `bargmannKernel`, `hasSum_bargmannKernel`, `bargmannTransform`, `bargmannTransform_eq_integral` |
| [`BargmannCorollaries.lean`](Papers/arxiv_2212_13601/BargmannCorollaries.lean) | Amended Corollary 1 (`integral_conj_mul_bargmannKernel_dilated_nuMeasure`, `tendsto_integral_conj_mul_bargmannKernel_dilated_nuMeasure`, `integral_conj_mul_bargmannKernel_diskQ_nuMeasure`), counterexamples to printed Eq. (378), and Corollary 2 (`arikCoonKernel`, `bargmannKernel_zero`, `bargmannTransform_zero`) |

## Formalization Notes

Formalization notes identified in the compiled LaTeX source of Othmane El Moize, Zouhaïr Mouayn, and Khalid Ahbli, *"$q$-deformed coherent states associated with the sequence $x_n^{q,\alpha }=(1+\alpha q^{n-1})[n]_q$"*, `arXiv:2212.13601v1`:

### 1. Section 4, Corollary 1, Eq. (378) (Integral Representation of Al-Salam–Chihara Polynomials)

#### Compiled Statement (`arXiv:2212.13601v1`, Section 4, Corollary 1, Eq. (378))

For $0 < q < 1$ and $-1 < \alpha < q$, Corollary 1 states:
$$Q_n\left(\frac{\xi\sqrt{1-q}}{2};\sqrt{\alpha},-\sqrt{\alpha}\;\middle|\;q\right) = \int_{\mathbb{C}_q} (z\sqrt{1-q})^n \, \mathcal{T}(z,\xi) \, \nu_{q,\alpha}(d^2z), \qquad \xi \in \mathcal{I}_q.$$

#### Note

1. **Missing complex conjugation on $z\sqrt{1-q}$**:
   In the series expansion $\mathcal{T}(z, \xi) = \sum_{k=0}^\infty \frac{z^k}{\sqrt{x_k^{q,\alpha}!}} \psi_k^{q,\alpha}(\xi)$, orthogonality of the monomials against $\nu_{q,\alpha}(d^2z)$ requires $\bar{z}^n z^k$ rather than $z^n z^k$. Because $\mathcal{T}(z, \xi)$ is holomorphic in $z$ on $\mathbb{C}_q$ and $\nu_{q,\alpha}$ is rotation-invariant, integrating $(z\sqrt{1-q})^n \mathcal{T}(z, \xi)$ vanishes identically for every $n \ge 1$.
   - **Formalized counterexample**: [`corollary1_unconjugated_counterexample`](Papers/arxiv_2212_13601/BargmannCorollaries.lean) proves at $q = 1/2$, $\alpha = 1/4$, $n = 1$, and $\xi = 1 \in \mathcal{I}_{1/2}$ that
     $$\int_{\mathbb{C}_q} (z\sqrt{1-q})^1 \, \mathcal{T}(z, 1) \, \nu_{1/2, 1/4}(d^2z) = 0 \ne \sqrt{1/2} = Q_1\left(\frac{\sqrt{1/2}}{2}; \sqrt{1/4}, -\sqrt{1/4} \;\middle|\; 1/2\right).$$

2. **Mismatch between the open disk $\mathbb{C}_q$ and the support of $\nu_{q,\alpha}$**:
   By Eq. (214), the resolution-of-identity measure $\nu_{q,\alpha}(d^2z)$ is supported on the concentric circles $|z| = r_m = (1-q)^{-1/2} q^{m/2}$ ($m \in \mathbb{N}$), so the $m = 0$ circle $|z| = (1-q)^{-1/2}$ lies on the boundary $\partial\mathbb{C}_q$ outside the open disk $\mathbb{C}_q = \{z \in \mathbb{C} : (1-q)|z|^2 < 1\}$.
   - For $\alpha \ne 0$, integrating $(\bar{z}\sqrt{1-q})^n \mathcal{T}(z, \xi)$ over the open disk $\mathbb{C}_q$ omits the $m = 0$ circle and yields
     $$\int_{\mathbb{C}_q} (\bar{z}\sqrt{1-q})^n \, \mathcal{T}(z, \xi) \, \nu_{q,\alpha}(d^2z) = \bigl(1 - (-\alpha q^n; q)_\infty (q^{n+1}; q)_\infty\bigr) Q_n\left(\frac{\xi\sqrt{1-q}}{2}; \sqrt{\alpha}, -\sqrt{\alpha} \;\middle|\; q\right)$$
     ([`integral_conj_mul_bargmannKernel_diskQ_nuMeasure`](Papers/arxiv_2212_13601/BargmannCorollaries.lean)), which fails at $n = 0$ (`corollary1_diskQ_n_zero_counterexample`: at $q = 1/2$, $\alpha = 1/4$, $n = 0$, $\xi = 0$, the integral equals $1 - (-1/4; 1/2)_\infty (1/2; 1/2)_\infty \ne 1 = Q_0$).
   - On the $m = 0$ boundary circle $|z| = (1-q)^{-1/2}$, the defining ${}_2\phi_1$ series of $\mathcal{T}(z, \xi)$ has argument $|z\sqrt{1-q}e^{i\theta}| = 1$ and diverges for $\alpha \ne 0$ (`not_summable_bargmannKernel_phi21_on_circle0`), while for $\alpha = 0$ the closed-form Arïk–Coon kernel $\mathcal{T}_0(z, \xi) = (z\sqrt{1-q}e^{-i\theta}, z\sqrt{1-q}e^{i\theta}; q)_\infty^{-1}$ has non-integrable poles on $|z| = (1-q)^{-1/2}$ and is not $\nu_{q,0}$-integrable (`not_integrable_arikCoonKernel_nuMeasure`).

#### Formalization

Replacing $z$ by its Abel dilation $\rho z$ ($0 \le \rho < 1$) maps the entire support of $\nu_{q,\alpha}$ strictly inside $\mathbb{C}_q$, yielding the exact identity
$$\int_{\mathbb{C}} (\bar{z}\sqrt{1-q})^n \, \mathcal{T}(\rho z, \xi) \, \nu_{q,\alpha}(d^2z) = \rho^n \, Q_n\left(\frac{\xi\sqrt{1-q}}{2}; \sqrt{\alpha}, -\sqrt{\alpha} \;\middle|\; q\right)$$
([`integral_conj_mul_bargmannKernel_dilated_nuMeasure`](Papers/arxiv_2212_13601/BargmannCorollaries.lean)), whose radial limit as $\rho \to 1^-$ recovers $Q_n\bigl(\frac{\xi\sqrt{1-q}}{2}; \sqrt{\alpha}, -\sqrt{\alpha} \;\big|\; q\bigr)$ ([`tendsto_integral_conj_mul_bargmannKernel_dilated_nuMeasure`](Papers/arxiv_2212_13601/BargmannCorollaries.lean)).

## Source & Attribution

- **Original Work**: *$q$-deformed coherent states associated with the sequence $x_n^{q,\alpha }=(1+\alpha q^{n-1})[n]_q$*, by Othmane El Moize, Zouhaïr Mouayn, and Khalid Ahbli (`arXiv:2212.13601v1`, `https://arxiv.org/abs/2212.13601`).
- **Copyright**: Copyright © 2022 Othmane El Moize, Zouhaïr Mouayn, Khalid Ahbli (retained by the original authors under CC BY 4.0).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — summary at `https://creativecommons.org/licenses/by/4.0/` and full legal code at `https://creativecommons.org/licenses/by/4.0/legalcode`.
- **Warranty Disclaimer**: In accordance with Section 5 of the CC BY 4.0 Public License (`https://creativecommons.org/licenses/by/4.0/legalcode#s5`), the original material and this adapted formalization are provided "as-is" without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: This directory and [`../arxiv-2212.13601.lean`](Papers/arxiv_2212_13601/) constitute an AI-generated Lean 4 formalization adapted from `arXiv:2212.13601v1`, translating the paper's definitions, theorem statements, and proofs into formal Lean 4 code and documenting and repairing the integral representation in Corollary 1 (Eq. (378)) as detailed in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement of this formalization or its modifications by Othmane El Moize, Zouhaïr Mouayn, or Khalid Ahbli is implied.
