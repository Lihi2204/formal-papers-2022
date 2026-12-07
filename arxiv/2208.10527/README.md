# On symmetric Tetranacci polynomials in mathematics and physics

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Nico G. Leumer, *"On symmetric Tetranacci polynomials in
mathematics and physics"* (`arXiv:2208.10527`), built on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below refer to the compiled LaTeX source `Tetranacci.tex`
(compiled under `iopart.cls`) of Nico G. Leumer, *"On symmetric
Tetranacci polynomials in mathematics and physics"* (`arXiv:2208.10527`, DOI
`10.1088/1751-8121/acfbcd`). Each entry is accompanied by a compiling counterexample on the genuine
mathematical carrier in `Papers/arxiv_2208_10527/Errata.lean` and the corresponding repaired
theorem.

### 1. Left-hand index typo in the eigenvalue recurrence (Section 4.1, Eq. (47))

- **Source location**: `Tetranacci.tex`, line 730, Eq. (47).
- **Source statement**: Writes
  $\xi_{j+1} = \zeta \xi_j - \xi_{j-2} + \eta(\xi_{j+1} + \xi_{j-1})$
  instead of $\xi_{j+2}$ on the left-hand side.
- **Counterexample**: `erratum_recurrence_and_nondeg_zero_counterexample` in `Errata.lean` exhibits
  the genuine eigenvector $\psi = (0, 1, 0)^T$ of `nnnChainMatrix 3 0 0 1` ($N = 3$, $\mu = 0$,
  $t_1 = 0$, $t_2 = 1$, $E = 0$, so $\zeta = \eta = 0$), whose extension $\xi$ satisfies
  $\xi_{j+2} = -\xi_{j-2}$ for all $j \in \mathbb{Z}$ while at $j = 1$ we have
  $\xi_2 = 1 \neq 0 = -\xi_{-1}$.
- **Formalization**: Formalized with the intended symmetric Tetranacci left-hand side $\xi_{j+2}$ in
  `LatticeModel.lean` (`nnnChain_mulVec_eq_smul_iff_chainEigenSeq`).

### 2. Vanishing of $\mathcal{T}_{-2}(N+1)$ and $\mathcal{T}_{-2}(N+2)$ for non-degenerate eigenvalues (Section 4.3, Eq. (58))

- **Source location**: `Tetranacci.tex`, lines 857–862, discussion following Eq. (58).
- **Source statement**: Asserts that in the non-degenerate case both $\mathcal{T}_{-2}(N+1)$ and
  $\mathcal{T}_{-2}(N+2)$ are nonzero, so that Eq. (58) always yields a well-defined nonzero
  eigenvector after dividing by $\mathcal{T}_{-2}(N+2)$ or $\mathcal{T}_{-2}(N+1)$.
- **Counterexample**: `erratum_recurrence_and_nondeg_zero_counterexample` in `Errata.lean` shows
  that at $N = 3$, $\mu = 0$, $t_1 = 0$, $t_2 = 1$, $E = 0$, the eigenspace has dimension $1$
  (non-degenerate, spanned by $(0, 1, 0)^T$), yet
  $\mathcal{T}_{-2}(N+1) = \mathcal{T}_{-2}(4) = 0$ and
  $\mathcal{T}_{-2}(N+2) = \mathcal{T}_{-2}(5) = 0$, while $\mathcal{T}_{-2}(6) = 1 \neq 0$.
- **Formalization**: `DegeneracyAndParity.lean` proves both the conditional formula under the explicit
  hypothesis $\mathcal{T}_{-2}(N+2) \neq 0$ (`chainEigenSeq_eq_of_basicTetranacci_ne_zero`) and an
  unconditional denominator-free pair of adjugate eigenvectors $(u_1, u_2)$ in
  `nnnChain_adjugate_eigenvectors`, proving that at least one of $u_1, u_2$ is nonzero and spans
  every simple eigenspace.

### 3. Spin-squared typo in Eq. (60) and non-Hermitian pairing term in Eq. (61) (Section 5.1)

- **Source locations**: `Tetranacci.tex`, line 936, Eq. (60), and line 946, Eq. (61) (comparing with Majorana Eq. (63) at line 965).
- **Source statements**:
  1. Eq. (60) writes the Zeeman term in the anisotropic XY spin-$1/2$ chain as $-h \sum_j S_j^2$
     rather than $-h \sum_j S_j^z$.
  2. Eq. (61) writes the superconducting pairing term in the Kitaev chain as
     $\Delta \sum_j (c_{j+1}^\dagger c_j^\dagger + c_{j+1} c_j)$ instead of the Hermitian
     combination $\Delta \sum_j (c_{j+1}^\dagger c_j^\dagger + c_j c_{j+1})$.
- **Counterexample**: `erratum_spin_sq_and_kitaev_pairing_counterexample` in `Errata.lean` (built
  on `KitaevMajorana.lean`) proves on the genuine complexified Clifford-algebra carrier
  `KitaevAlg N` that:
  1. $(S_j^x)^2 + (S_j^y)^2 + (S_j^z)^2 = \tfrac{3}{4} \cdot 1$ is a constant scalar distinct from
     $S_j^z$ (witnessed at $N = 1$);
  2. At $N = 2$, $\mu = t = 0$, $\Delta = 1$, the un-conjugated pairing Hamiltonian
     `kitaevHamiltonianSource 2 0 0 1` is not self-adjoint
     (`algStar 2 H_source ≠ H_source`) and strictly differs from the Hermitian Majorana Hamiltonian
     in Eq. (63).
- **Formalization**: `KitaevMajorana.lean` formalizes the XY chain with $S_j^z$ (`xyHamiltonian`) and
  the Hermitian Kitaev Hamiltonian with $c_{j+1}^\dagger c_j^\dagger + c_j c_{j+1}$
  (`kitaevHamiltonian`), proving exact Jordan-Wigner equivalence (`xyHamiltonian_eq_kitaevHamiltonian`)
  and exact Majorana equivalence (`kitaevHamiltonian_eq_majorana`).

### 4. Coefficient index, $2\times 2$ determinant, and Green's-function entry index in Appendix C

- **Source locations**: `Tetranacci.tex`, lines 1228 (Eq. (C.10c)), 1242 (Eq. (C.11)), and 1249.
- **Source statements**:
  1. Eq. (C.10c) writes $c = -t_2 \mathcal{T}_1(N+2) + \Sigma_R \mathcal{T}_{-2}(N)$ instead of
     $c = -t_2 \mathcal{T}_{-2}(N+2) + \Sigma_R \mathcal{T}_{-2}(N)$.
  2. Eq. (C.11) writes the inverse of $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with
     denominator $ab - cd$ instead of $ad - bc$.
  3. Line 1249 identifies $G^r_{1N} \equiv \sigma_N$, whereas the $N$-th column of $G^r$ satisfies
     $G^r_{1N} = \sigma_1 = g_1$ and $G^r_{NN} = \sigma_N$.
- **Counterexample**: `erratum_transport_appendixC_counterexample` in `Errata.lean` (wrapping
  `appendixC_repairs_separation_witness` in `QuantumTransport.lean`) witnesses all three
  discrepancies simultaneously on genuine resolvent carriers at $N = 2$ ($E = 1$, $t_2 = 1$,
  $t_1 = \mu = \Lambda = \gamma = 0$) and $N = 1$ ($\zeta = 1$, $\eta = 0$, $t_2 = 1$):
  $c \neq -t_2 \mathcal{T}_1(N+2)$, $ab - cd = 0$ while $ad - bc = -1 \neq 0$, and
  $G^r_{12} = 0 \neq 1 = G^r_{22}$.
- **Formalization**: `QuantumTransport.lean` proves the repaired $2 \times 2$ boundary system
  (`transportCoeffC_def`, `transportDet_def`), exact invertibility criterion
  (`isUnit_transportResolvent_iff_transportDet_ne_zero`), and exact Tetranacci formulas for
  $G^r_{1N}$ (`retardedGreens_topRight_eq`), $G^r_{NN}$ (`retardedGreens_bottomRight_eq`), and
  $T(E)$ (`transmissionProb_eq_tetranacci`).

## Source & Attribution

- **Title**: *On symmetric Tetranacci polynomials in mathematics and physics*
- **Author(s)**: Nico G. Leumer
- **Copyright**: Copyright © 2022 Nico G. Leumer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.10527 (`arXiv:2208.10527v2`); DOI: https://doi.org/10.1088/1751-8121/acfbcd; J. Phys. A: Math. Theor. 56 435202 (2023) (Rank #164)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure and Paper Correspondence

All declarations live inside `namespace Papers.arxiv_2208_10527` and are exported through
`Papers/arxiv_2208_10527.lean`:

| Module | Paper Section(s) | Formalized Content |
| --- | --- | --- |
| `Defs.lean` | Sec. 1–3, Sec. 4–5 | `IsSymTetranacci`, `LinearRecurrence` bridge (`symTetranacciRecurrence`), `symTetranacci`, `basicTetranacci`, generalized Fibonacci polynomials (`genFibPoly` via `Polynomial.Chebyshev.S`), and `boundaryPerturbedToeplitz` (via `Matrix.bandedToeplitz`). |
| `BasicIdentities.lean` | Sec. 2 (Lemmas 1–3) | Power-series generating function, spatial reflection & basis reduction identities (`T₁(j) = -T_{-2}(j+1)`, `T₀`, `T_{-1}`, `T_{-2}(-j)`), characteristic equation, and unique exponential/standing-wave decompositions. |
| `FibonacciDecomp.lean` | Sec. 3 (Thms. 1–2, Lemma 4, Prop. 4), Table 2, App. A–B | `η = 0` decoupling, inclusion of generalized Fibonacci sequences with non-equivalence witness, Binet/trigonometric/hyperbolic/degenerate forms, weighted index sums (Appendix A), and closed-form Tetranacci decompositions across all six root-multiplicity regimes (Appendix B). |
| `LatticeModel.lean` | Sec. 4.1 | Open tight-binding chain with nearest- (`t₁`) and next-nearest-neighbor (`t₂`) hopping, `2 × 2` boundary matrix & determinant, eigenspace linear equivalence with `ker(boundaryMatrix2)`, plane-wave quantization equation, and complete `t₁ = 0` even/odd chain spectrum. |
| `DegeneracyAndParity.lean` | Sec. 4.2–4.3 | Eigenspace dimension bound `≤ 2`, three-consecutive-zero degeneracy criterion, impossibility of two-fold degeneracy for double roots, trigonometric crossing characterization, half-angle `(n, l)` bijection, exact crossing count `N²/4` (even `N`) or `(N² - 1)/4` (odd `N`), spatial inversion symmetry `ℐ`, denominator-free eigenvector basis, and parity-branch law `s_Q * λ_I = -1`. |
| `TetranacciArrow.lean` | Sec. 4.4 | Strict positivity of `boundaryDet` on `ζ = -2 - η²/4`, Parseval-Rayleigh strict spectral enclosure within the bulk dispersion band, exact characterization of `InTetranacciArrow` via real wavevectors, and proof that every spectral point outside the arrow (including all eigenvalues for `|t₁| > 4 |t₂|`) has one real and one strictly complex wavevector. |
| `KitaevMajorana.lean` | Sec. 5.1, Fig. 6 | Clifford-algebra Majorana and CAR realization on `TauCeti.realCliffordForm 0 (2 * N)`, Jordan-Wigner equivalence between the anisotropic XY spin chain and the Kitaev chain, BdG Hamiltonian squaring (`K * Kᴴ = h`), exact match with `boundaryPerturbedToeplitz`, and Tetranacci eigenvector bridge. |
| `QuantumTransport.lean` | Sec. 5.2, App. C | Open-chain resolvent, Dyson equation, and spectral bounds via `TauCeti.Analysis.Matrix.Resolvent.Basic`, retarded and advanced Green's functions, Landauer-Caroli trace formula `T(E) = 4 γ_L γ_R |G^r_{1N}|²`, invertibility equivalence with `transportDet ≠ 0`, and closed-form Tetranacci formulas for `G^r_{1N}`, `G^r_{NN}`, and `T(E)`. |
| `Errata.lean` | Formalization notes & Joint Witnesses | Compiling genuine-carrier counterexamples for all four verified mathematical discrepancies in the source preprint (detailed in `## Formalization Notes`) and concrete `N = 4` non-degenerate witnesses verifying simultaneous satisfiability of main theorem hypotheses. |

## Scope

- **Scope**: Every compiled definition, lemma, proposition, theorem, corollary, analytical table
  entry, and mathematical diagram relation in `Tetranacci.tex` is
  formalized. Descriptive numerical plots in Figures 1–5 are reflected through the exact analytical
  theorems that govern them (crossing counts, parity-branch laws, spectral enclosures, Tetranacci
  arrow boundaries, and transmission resonances) rather than floating-point plotting routines.
- **Formalization notes**: Four minor typographical/sign discrepancies in the source preprint are documented with
  compiling counterexamples and adjusted formulations in `## Formalization Notes`.
