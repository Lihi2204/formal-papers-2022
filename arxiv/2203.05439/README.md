# Spectral form factor in a minimal bosonic model of many-body quantum chaos (`arXiv:2203.05439v2`)

Lean 4 formalization of the analytical constructions and mathematical results of:

- **Authors**: Dibyendu Roy, Divij Mishra, and Tomaž Prosen
- **Title**: *Spectral form factor in a minimal bosonic model of many-body quantum chaos*
- **Preprint / Journal**: `arXiv:2203.05439v2`, *Phys. Rev. E* **106**, 024208 (2022)

## Scope

All formalized definitions, algebraic identities, spectral decompositions, and asymptotic scaling theorems compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

The formalization covers every analytical definition and mathematical derivation in the compiled manuscript (`ChaosJClat12.tex`, Eqs. (1)–(22) and the $\mathfrak{su}(1,1)$ multiplet and Thouless-time scaling arguments). Numerical exact-diagonalization plots, finite-size power-law fits, and Monte Carlo disorder-averaging figures are empirical numerical observations in the paper rather than mathematical theorems.

## Module Structure

| Module | Mathematical Content |
|:--- |:--- |
| [`Papers.arxiv_2203_05439.FockOperators`](Papers/arxiv_2203_05439/FockOperators.lean) | $L$-site spinless bosonic Fock space $\mathcal{F}_L$, fixed-particle-number sectors $\mathcal{H}_N$ of dimension $\binom{N+L-1}{N}$, truncated Fock spaces of dimension $\sum_{N=0}^{N_{\max}} \binom{N+L-1}{N}$, and creation/annihilation/number/square-root operators $\hat{a}_i^\dagger, \hat{a}_i, \hat{n}_i, \sqrt{\hat{n}_i}$ with canonical commutation relations. |
| [`Papers.arxiv_2203_05439.KickedBosonModel`](Papers/arxiv_2203_05439/KickedBosonModel.lean) | Periodic chord distance $d(i,j)$, long-range interaction $U_{ij} = U_0 / d(i,j)^\alpha$, static and driving Hamiltonians $\hat{H}_0, \hat{H}_1 = \hat{H}_J + \hat{H}_\Delta$ (Eqs. (1)–(3)), $U(1)$ conservation $[\hat{H}_1, \hat{N}] = 0 \iff \Delta = 0$, Floquet operator $\hat{U} = \hat{V}\hat{W}$, spectral form factor $K(t)$ (Eqs. (4)–(9)), and doubly stochastic symmetric Markov matrix $\mathcal{M}_{\underline{n},\underline{n}'} = \lvert\langle \underline{n} \mid \hat{V} \mid \underline{n}' \rangle\rvert^2$ (Eq. (8)) with eigenvalue $1$ and spectral radius $\le 1$. |
| [`Papers.arxiv_2203_05439.HadamardTrotter`](Papers/arxiv_2203_05439/HadamardTrotter.lean) | Fock-basis Hadamard product $(A \bullet B)_{\underline{m},\underline{n}} = A_{\underline{m},\underline{n}} B_{\underline{m},\underline{n}}$, identity $\mathcal{M}(e^{-iH}) = e^{-iH} \odot e^{iH}$, third-order Trotter expansion $\mathbf{1} + H \odot H - H^2 \odot \mathbf{1} + \mathcal{O}(H^4)$, vanishing cross terms $\hat{H}_J \bullet \hat{H}_\Delta = 0$ and $\hat{H}_J\hat{H}_\Delta \bullet \mathbf{1} = 0$, explicit Hadamard squares and diagonal projections (Eqs. (10)–(16)), and the effective Trotter generating Hamiltonian (Eq. (17)). |
| [`Papers.arxiv_2203_05439.SU11Symmetry`](Papers/arxiv_2203_05439/SU11Symmetry.lean) | Local and global $\mathfrak{su}(1,1)$ generators $\hat{K}_i^0 = -(\hat{n}_i + \frac{1}{2})$, $\hat{K}_i^+ = \hat{a}_i \sqrt{\hat{n}_i}$, $\hat{K}_i^- = \sqrt{\hat{n}_i}\hat{a}_i^\dagger$ (Eqs. (18)–(19)), `IsSl2Triple` realization, $\mathfrak{su}(1,1)$-invariant Heisenberg form of $\mathcal{M}_{\mathrm{Trotter}}(J, 0)$ (Eq. (20)), commutation $[\hat{K}^\alpha, \mathcal{M}_{\mathrm{Trotter}}(J, 0)] = 0$ (Eq. (21)), symmetry breaking $[\hat{K}^0, \mathcal{M}_{\mathrm{Trotter}}(J, \Delta)] = 0 \iff \Delta = 0$, injectivity of $\hat{K}^-$, and exact descendant eigenvalue transfer across all boson-number sectors $N$. |
| [`Papers.arxiv_2203_05439.SpectrumThouless`](Papers/arxiv_2203_05439/SpectrumThouless.lean) | Single-boson ($N = 1$) restriction of $\mathcal{M}_{\mathrm{Trotter}}(J, 0)$ as a symmetric circulant matrix (Eq. (22)), exact Fourier-mode eigenvalues $\mu_k = 1 - 4J^2\sin^2(\pi k / L)$, subleading eigenvalue $\lambda_1(L) = 1 - 4J^2\sin^2(\pi / L)$, asymptotic gap $L^2(1 - \lambda_1(L)) \to 4\pi^2 J^2$, quadratic Thouless-time scaling $t^*(L) / L^2 \to 1 / (4\pi^2 J^2)$, exponential SFF relaxation $(1 - 1/t^*(L))^{\lfloor \tau t^*(L) \rfloor} \to e^{-\tau}$, and $N$-independent subleading eigenvalue persistence across every sector $N \ge 1$. |

## Formalization Notes

None. All compiled mathematical definitions, algebraic identities, $\mathfrak{su}(1,1)$ commutation relations, circulant spectral formulas, and Thouless-time scaling asymptotics in `ChaosJClat12.tex` (`arXiv:2203.05439v2`) hold as stated (subject to standard non-degeneracy conditions such as chain length $L \ge 3$ for distinct periodic nearest neighbors and $J \ne 0$ for finite Thouless time $t^*(L) = 1 / (1 - \lambda_1(L))$).

## Source & Attribution

- **Title**: *Spectral form factor in a minimal bosonic model of many-body quantum chaos*
- **Author(s)**: Dibyendu Roy, Divij Mishra, Tomaž Prosen
- **Copyright**: Copyright © 2022 Dibyendu Roy, Divij Mishra, Tomaž Prosen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.05439 (`arXiv:2203.05439v2`); DOI: https://doi.org/10.1103/PhysRevE.106.024208; Phys. Rev. E 106, 024208 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
