# Effect of Non-local Grazing on Dry-land Vegetation Dynamics (`arXiv:2206.06691v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results in Section II of Mrinal Kanti Pal and Swarup Poria, *Effect of non-local grazing on dry-land vegetation dynamics* (`arXiv:2206.06691v2`), proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All analytical statements in Section II of Mrinal Kanti Pal and Swarup Poria, *Effect of non-local grazing on dry-land vegetation dynamics* (`arXiv:2206.06691v2`, `Vegetation_PRE_Revision.tex`), hold as stated under the paper's standing positivity assumptions on the model parameters (`DimensionlessParams.IsPos`, `0 < σ`, `0 < w`).

## Source & Attribution

- **Title**: *Effect of Non-local Grazing on Dry-land Vegetation Dynamics*
- **Author(s)**: Mrinal Kanti Pal, Swarup Poria
- **Copyright**: Copyright © 2022 Mrinal Kanti Pal, Swarup Poria (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.06691 (`arXiv:2206.06691v2`); arXiv q-bio.PE (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all analytical derivations, existence thresholds, Fourier-analytic kernel identities, and linear/Turing stability results of Section II (`Model Description and Analyses`) of `arXiv:2206.06691v2` under standard Lean axioms:

- **PDE Formulation & Non-dimensionalization (`Model.lean`)**: Formalizes the dimensional and dimensionless one-dimensional non-local Klausmeier reaction-diffusion-integro-differential systems, the three grazing functional responses (Type I local constant grazing, Type II sustained Holling type II grazing, and Type III natural Holling type III grazing), their derivatives, the normalized spatial convolution density $\tilde{n}(x) = \int \rho(|x - x'|) n(x')\,dx'$, the exact rescaling theorem `isDimensionlessSolution_of_isDimensionalSolution`, and the characterization of spatially homogeneous steady states.
- **Homogeneous Steady States (`SteadyStates.lean`)**: Proves the bare-vs-vegetated steady-state dichotomy, the exact quadratic saddle and node branches $(w_S, n_S)$ and $(w_N, n_N)$ and saddle-node tipping point $a = 2(m_0 + m_{loc})$ for local grazing, the cubic polynomial reduction and low-precipitation bare-state uniqueness threshold $a < \min(m_0 K_{sus} + m_{sus}, m_0 / K_{sus})$ (plus two-branch existence for large $a$) for sustained grazing, and the quartic polynomial reduction and threshold $a < \min(m_{nat}, m_{nat} / K_{nat}^2)$ (plus two-branch existence for large $a$) for natural grazing.
- **Averaging Kernels & Fourier Transforms (`Kernels.lean`)**: Formalizes the kernel Fourier transform $\hat{\rho}(k)$, proves reality and the uniform bound $|\hat{\rho}(k)| \le 1$ for normalized symmetric kernels, proves the convolution-to-multiplication action on Fourier modes, verifies normalization and derives the closed-form complex error-function Fourier transform for the cut-off Gaussian kernel $\rho_1$ and $\sin(kw)/(kw)$ for the uniform boxcar kernel $\rho_2$, and proves both pointwise and Fourier convergence $\rho_1(\sigma, w) \to \rho_2(w)$ as $\sigma \to \infty$.
- **Linear & Turing Stability (`Stability.lean`)**: Derives the first-order linearized system and $2 \times 2$ dispersion matrix $L(k)$ around homogeneous steady states, proves unconditional linear stability of the bare state $\mathcal{B} = (a, 0)$ against both homogeneous ($k = 0$) and heterogeneous ($k \in \mathbb{R}$) perturbations across all three grazing types, classifies the Type I saddle and node branches, proves the Routh–Hurwitz homogeneous stability criterion and absence of Hopf instability for homogeneously stable vegetated states under Type I and Type II grazing, proves existence of a positive real growth rate $\lambda > 0$ whenever $\det(L(k)) < 0$ (Turing instability), and verifies the parameter regimes of Figures 1 and 2.

Sections III and IV of `arXiv:2206.06691v2` report finite-difference numerical PDE simulations and ecological discussion rather than mathematical theorems and are outside the formalization scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2206_06691.Model` | Dimensional and dimensionless non-local Klausmeier PDEs, grazing responses $G(\tilde{n})$ and $G'(\tilde{n})$, non-dimensionalization equivalence, and HSS equations |
| `Papers.arxiv_2206_06691.SteadyStates` | Bare and vegetated HSS classification, Type I quadratic branches, Type II cubic and Type III quartic low-precipitation uniqueness and high-precipitation multiplicity |
| `Papers.arxiv_2206_06691.Kernels` | Normalized kernel Fourier transform bounds, cut-off Gaussian $\rho_1$ and uniform boxcar $\rho_2$ Fourier transforms, and broad-kernel limit $\sigma \to \infty$ |
| `Papers.arxiv_2206_06691.Stability` | Linearized dispersion matrix $L(k)$, bare-state Hurwitz stability, vegetated Routh–Hurwitz and no-Hopf criteria, Turing instability, and parameter benchmarks |
| `Papers.arxiv_2206_06691` | Top-level umbrella export |
