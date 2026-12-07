# Formalization of `arxiv-2207.08961`: A Note on Polydegree $(n,1)$ Rational Inner Functions, Slice Matrices, and Singularities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of:

- **Title**: *A note on polydegree $(n,1)$ rational inner functions, slice matrices, and singularities*
- **Author**: Alan Sola
- **Preprint / Publication**: [`arXiv:2207.08961`](https://arxiv.org/abs/2207.08961) (initial preprint submitted July 2022), DOI: [`10.1007/s00013-022-01812-3`](https://doi.org/10.1007/s00013-022-01812-3) (*Archiv der Mathematik*, published online December 9, 2022)

All paper declarations live strictly inside `namespace Papers.arxiv_2207_08961`, built on top of canonical shared foundations in `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

Every definition, lemma, proposition, theorem, corollary, and worked example in `main.tex` (`arXiv:2207.08961`, `DOI: 10.1007/s00013-022-01812-3`) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three mathematical discrepancies in the source paper were identified and resolved (with the two substantive statements formally witnessed by concrete counterexamples):

1. **Global $z_d$-derivative integrability index: maximum vs. minimum (Definition 1, `main.tex:157`)**:
   - *Source statement (`main.tex:157`)*: "The global $z_d$-derivative integrability index of $\phi$ is the maximum of all the local $z_d$-derivative integrability indices of the finite-singularity RIF $\phi$."
   - *Mathematical note*: A function lies in $L^{\mathfrak{p}}(\mathbb{T}^d)$ globally if and only if it lies in $L^{\mathfrak{p}}_{\mathrm{loc}}(\mathbb{T}^d)$ at every boundary singularity $\zeta \in \mathbb{T}^d$. Consequently, the global $z_d$-derivative integrability index is the **minimum** (infimum) of the local $z_d$-derivative integrability indices over all boundary singularities, rather than the maximum.
   - *Concrete counterexample (`Papers/arxiv_2207_08961/BPSExample.lean`)*: For the bidegree $(3,1)$ rational inner function from Section 4 (`main.tex:260`, Example 7 / Bickel–Pascoe–Sola Example 7.4),
     $$\phi(z_1, z_2) = \frac{4 z_1^3 z_2 + z_1^3 - z_1^2 + 3 z_1 + 1}{4 + z_2 - z_1 z_2 + 3 z_1^2 z_2 + z_1^3 z_2},$$
     formalized as `Papers.arxiv_2207_08961.bpsRatInner`:
     - The boundary singularity set is $\{(-1, -1), (1, -1)\}$ (`polydiscSingularitySet_bpsRatInner`).
     - At $(-1, -1)$, the contact order is $4$ (`contactOrder_bpsDenom_neg_one`) and the local $z_2$-derivative integrability index is $5/4$ (`localDerivIntegrabilityIndex_bpsRatInner_neg_one`).
     - At $(1, -1)$, the contact order is $2$ (`contactOrder_bpsDenom_one`) and the local $z_2$-derivative integrability index is $3/2$ (`localDerivIntegrabilityIndex_bpsRatInner_one`).
     - The global $z_2$-derivative integrability index is $\min(5/4, 3/2) = 5/4$ (`globalDerivIntegrabilityIndex_bpsRatInner`), whereas the supremum of the local indices is $\max(5/4, 3/2) = 3/2$ (`sSup_localDerivIntegrabilityIndex_bpsRatInner`).
     - Formally refuted in `Papers.arxiv_2207_08961.globalDerivIntegrabilityIndex_ne_sSup_bpsRatInner` and `Papers.arxiv_2207_08961.not_forall_globalDerivIntegrabilityIndex_eq_sSup`.
   - *Sharp repair (`Papers/arxiv_2207_08961/LocalIntegrability.lean`)*: `Papers.arxiv_2207_08961.globalDerivIntegrabilityIndex` is defined via the global $L^{\mathfrak{p}}(\mathbb{T}^d)$ condition and proved equal to the infimum of local indices across all boundary singularities in `Papers.arxiv_2207_08961.globalDerivIntegrabilityIndex_eq_sInf` and `Papers.arxiv_2207_08961.globalDerivIntegrabilityIndex_eq_iInf`.

2. **Necessity of slice-matrix power non-vanishing at singularities in dimension $d \ge 3$ (Lemma 3, `main.tex:215-217`, and Theorem 5, `main.tex:234-238`)**:
   - *Source statements (`main.tex:215-217`, `main.tex:234-238`)*:
     - Lemma 3: "Suppose $\phi^N=\tilde{p}_N/p_N$ is as in Definition 3 and does not experience a polydegree drop. Then $\phi^N$ is a finite-singularity RIF with the same singularities as $\phi$."
     - Theorem 5: "Suppose $\phi=\tilde{p}/p$ is a finite-singularity RIF of polydegree $(n,1)$, with a singularity at $\vec{1}=(1,\ldots, 1)$. Suppose the local $z_d$-derivative integrability index of $\phi$ at $\vec{1}$ is equal to $\mathfrak{p}^*=1+\mathfrak{q}^*$, where $\mathfrak{q}^*\geq 0$. If $N\in \mathbb{N}$ and $\phi^N$ has full polydegree, then the RIF $\phi^N=\tilde{p}_N/p_N$ has local $z_d$-derivative integrability index equal to $1+\mathfrak{q}^*/N$ near $\vec{1}$."
   - *Mathematical note*: In dimension $d = 2$, relative primality of $\tilde{p}_N$ and $p_N$ together with full polydegree $(N n_1, 1)$ automatically forces $M_\phi(\hat{\zeta})^N \ne 0$ at every boundary point (`sliceMatrix_pow_ne_zero_of_hasFullPolydegree_bidisc`), so no additional hypothesis is required when $d = 2$. However, in dimension $d \ge 3$, $\tilde{p}_N$ and $p_N$ can be relatively prime and attain full polydegree $(N n_1, \ldots, N n_{d-1}, 1)$ while $M_\phi(\hat{\zeta})$ is nonzero and nilpotent ($M_\phi(\hat{\zeta})^N = 0$, equivalently $\mathrm{tr}\, M_\phi(\hat{\zeta}) = 0$ with $N \ge 2$) at a boundary singularity $\zeta = (\hat{\zeta}, \eta)$. When $M_\phi(\hat{\zeta})^N = 0$, both $(p_N)_1(\hat{\zeta}) = 0$ and $(p_N)_2(\hat{\zeta}) = 0$, creating an entire vertical circle $\{\hat{\zeta}\} \times \mathbb{T}$ of singularities for $\phi^N$ (destroying both finite-singularity status and singularity preservation) and altering the local $z_d$-derivative integrability index at $\zeta$.
   - *Concrete $d = 3$ counterexample (`Papers/arxiv_2207_08961/TridiscMatrixVanishing.lean`)*: Take $d = 3$ and $p(z_0, z_1, z_2) = i (3 - z_0 - z_1 - z_2)$ (`Papers.arxiv_2207_08961.tridiscVanishDenom`), with $c = 1$ and $N = 2$:
     - $p$ is irreducible, polydisc-stable, and atoral, has polydegree $(1, 1, 1)$, and has singleton singularity set $\{(1, 1, 1)\}$ (`isFiniteSingularityPoly_tridiscVanishDenom`, `polydiscSingularitySet_tridiscVanishDenom`).
     - Its $2$-fold iterated slice composition $\phi^2$ has relatively prime numerator and denominator and full tridegree $(2, 2, 1)$ (`hasFullPolydegree_tridiscVanishDenom_two`).
     - Yet $M_\phi(1, 1) = \begin{pmatrix} -i & i \\ -i & i \end{pmatrix}$ has trace $0$ and satisfies $M_\phi(1, 1)^2 = 0$ (`sliceMatrix_tridiscVanishDenom_one_sq`).
     - Consequently, every point $(1, 1, w)$ with $|w| = 1$ is a boundary singularity of $\phi^2$ (`mem_polydiscSingularitySet_iteratedSliceFun_tridiscVanishDenom_of_norm_eq_one`), making the singularity set of $\phi^2$ infinite (`infinite_polydiscSingularitySet_iteratedSliceFun_tridiscVanishDenom`) and strictly larger than $\{(1, 1, 1)\}$ (`polydiscSingularitySet_iteratedSliceFun_tridiscVanishDenom_ne`, `not_literal_lem_samesings_tridisc`).
     - Furthermore, at $(1, 1, 1)$, $\phi$ has local $z_3$-derivative integrability index $1 + \mathfrak{q}^* = 2$ ($\mathfrak{q}^* = 1$, `localDerivIntegrabilityIndex_tridiscVanishDenom_one`), whereas $\phi^2$ has local $z_3$-derivative integrability index at least $2$ (`two_le_localDerivIntegrabilityIndex_iteratedSliceFun_tridiscVanishDenom`) rather than $1 + \mathfrak{q}^*/2 = 3/2$ (`localDerivIntegrabilityIndex_iteratedSliceFun_tridiscVanishDenom_ne`, `not_literal_thm_main_tridisc`).
   - *Sharp repair (`Papers/arxiv_2207_08961/IteratedScaling.lean`, `Papers/arxiv_2207_08961/BidiscContactScaling.lean`)*:
     - In general dimension $d \ge 2$, both `polydiscSingularitySet_iteratedSliceFun_eq` and `localDerivIntegrabilityIndex_iteratedSliceFun` (and `localDerivIntegrabilityIndex_iteratedSliceFun_one`) are proved under the sharp non-vanishing hypothesis `∀ ζ ∈ polydiscSingularitySet (ratInner p c 0), sliceMatrix p c (Fin.init ζ) ^ N ≠ 0`.
     - In dimension $d = 2$ (`m = 1`), `sliceMatrix_pow_ne_zero_of_hasFullPolydegree_bidisc` discharges this hypothesis automatically from `HasFullPolydegree p c N`, yielding the unconditioned bidisc theorems `polydiscSingularitySet_iteratedSliceFun_eq_bidisc`, `localDerivIntegrabilityIndex_iteratedSliceFun_bidisc`, and `cor_thm_2main_bidisc`.

3. **Minor index notation typo in (1.2) (`main.tex:128`)**:
   - *Source text (`main.tex:128`)*: $J = \{(j_1, \ldots, j_{d-1}) \in \mathbb{N}^d \colon 1 \le j_1 < j_1 < \cdots < j_{d-1} \le d\}$ contains a typographical duplicate $< j_1$ (for the $(d-1)$-element strictly increasing index tuple $1 \le j_1 < j_2 < \cdots < j_{d-1} \le d$, equivalently the $(d-1)$-fold products $\prod_{k \ne j} z_k$ for $j \in \{1, \ldots, d\}$).
   - *Formalization (`Papers/arxiv_2207_08961/SymPowerFamily.lean`)*: Formalized faithfully as `symNum m = C ((m + 1 : ℕ) : ℂ) * (∏ k : Fin (m + 1), X k) - ∑ j : Fin (m + 1), ∏ k ∈ Finset.univ.erase j, X k` and verified to equal `(symDenom m).reflection` in `reflection_symDenom`.

## Modules

### Reusable `PaperLib` Prerequisites
- `PaperLib.Analysis.Complex.PoissonMoment` (`PaperLib/Analysis/Complex/PoissonMoment.lean`) — $L^q(\mathbb{T})$ moment bounds and upper/lower estimates for the unit-disk Poisson kernel.
- `PaperLib.Analysis.SeveralComplexVariables.PolydiscRationalInner.Reflection` (`PaperLib/Analysis/SeveralComplexVariables/PolydiscRationalInner/Reflection.lean`) — Multivariate polynomial reflection `MvPolynomial.reflectWith` and `MvPolynomial.reflection`.
- `PaperLib.Analysis.SeveralComplexVariables.PolydiscRationalInner.RudinStout` (`PaperLib/Analysis/SeveralComplexVariables/PolydiscRationalInner/RudinStout.lean`) — Polydisc stability (`MvPolynomial.IsStableOnPolydisc`), atorality (`MvPolynomial.IsAtoral`), polydisc inner functions (`Complex.IsPolydiscInner`), rational inner functions (`Complex.IsPolydiscRationalInner`), and the Rudin–Stout characterization (`Complex.rudinStout_iff`).
- `PaperLib.Analysis.SeveralComplexVariables.PolydiscRationalInner.Boundary` (`PaperLib/Analysis/SeveralComplexVariables/PolydiscRationalInner/Boundary.lean`) — `Complex.ratInner`, Carathéodory–Julia weights, boundary singularities (`Complex.IsPolydiscBoundarySingularity`, `Complex.polydiscSingularitySet`), finite Blaschke products, and the canonical bidisc example `Complex.bidiscExampleFun`.

### Paper Modules (`Papers.arxiv_2207_08961`)
- `Papers.arxiv_2207_08961` (`Papers/arxiv_2207_08961.lean`) — Umbrella re-export module.
- `Papers.arxiv_2207_08961.SliceMatrix` (`Papers/arxiv_2207_08961/SliceMatrix.lean`) — Last-coordinate slice decomposition (`slicePoly₁`, `slicePoly₂`, `sliceRefl₁`, `sliceRefl₂`), `IsFiniteSingularityPoly`, `sliceMatrix`, `sliceDet`, constant-slice and singularity characterizations, and the Möbius–Poisson $z_d$-derivative identity (`norm_partialDeriv_last_ratInner_eq_poissonKernel`).
- `Papers.arxiv_2207_08961.LocalIntegrability` (`Papers/arxiv_2207_08961/LocalIntegrability.lean`) — Local and global $L^{\mathfrak{p}}$ derivative integrability (`IsLocalLpDerivAt`, `localDerivIntegrabilityIndex`, `IsGlobalLpDeriv`, `globalDerivIntegrabilityIndex`), infimum characterization (`globalDerivIntegrabilityIndex_eq_sInf`), reflection-difference and slice-determinant integrability criteria (Theorem 1 and Lemma 2), and general $1 + (d - 1)/2$ upper bound.
- `Papers.arxiv_2207_08961.IteratedComposition` (`Papers/arxiv_2207_08961/IteratedComposition.lean`) — Iterated slice composition `iteratedSliceFun` (Definition 3), matrix-power polynomials `iteratedNum` and `iteratedDenom`, reflection duality, polydisc stability, and rational inner property of $\phi^N$.
- `Papers.arxiv_2207_08961.IteratedScaling` (`Papers/arxiv_2207_08961/IteratedScaling.lean`) — `HasFullPolydegree`, Cayley–Hamilton slice-matrix power identities, automatic bidisc non-vanishing, sharp singularity preservation (Lemma 3), and sharp $1 + \mathfrak{q}^*/N$ local integrability scaling (Theorem 5).
- `Papers.arxiv_2207_08961.ContactOrder` (`Papers/arxiv_2207_08961/ContactOrder.lean`) — Univariate slice determinant `sliceDetUnivar`, automatic bidisc finiteness of singularities (`finite_polydiscSingularitySet_of_bidisc`), algebraic and analytic $z_2$-contact orders (`contactOrder`, `HasContactOrderAt`), evenness, and the $1 + 1/(2K)$ index formula.
- `Papers.arxiv_2207_08961.BidiscIterationExamples` (`Papers/arxiv_2207_08961/BidiscIterationExamples.lean`) — Section 3 bidisc examples (Example 4) on $(2 z_1 z_2 - z_1 - z_2)/(2 - z_1 - z_2)$ for $c = -1$ (polydegree drop for all $N \ge 2$) and $c = 1$ (full polydegree for $N = 2$ and index scaling $3/2 \to 5/4$).
- `Papers.arxiv_2207_08961.SymPowerFamily` (`Papers/arxiv_2207_08961/SymPowerFamily.lean`) — Symmetric $d$-variable family (1.2) (`symDenom`, `symNum`, `symRatInner`), stability, irreducibility, atorality, Chebyshev matrix-power coprimality, full polydegree of $\phi_d^N$, and explicit $p_{3,2}$ formula.
- `Papers.arxiv_2207_08961.SymPowerExample` (`Papers/arxiv_2207_08961/SymPowerExample.lean`) — Quadratic asymptotics and dyadic-shell integrability cutoffs (4.1) proving $\mathfrak{p}^*(d, N) = 1 + (d - 1)/(2N)$ (Example 8), $d = 2$ contact order $2N$, and $d = 3, N = 2$ cutoff $3/2$.
- `Papers.arxiv_2207_08961.BidiscContactScaling` (`Papers/arxiv_2207_08961/BidiscContactScaling.lean`) — Bidisc contact-order scaling `cor_thm_2main_bidisc` and `exists_singularity_enumeration_cor_thm_2main_bidisc` (Corollary 6) covering both $s \ge 1$ and $s = 0$ empty singularity sets.
- `Papers.arxiv_2207_08961.BPSExample` (`Papers/arxiv_2207_08961/BPSExample.lean`) — Section 4 Example 7 (Bickel–Pascoe–Sola Example 7.4) and counterexample refuting the literal "maximum" wording in Definition 1.
- `Papers.arxiv_2207_08961.TridiscMatrixVanishing` (`Papers/arxiv_2207_08961/TridiscMatrixVanishing.lean`) — Three-variable counterexample demonstrating necessity of $(M_\phi(\hat{\zeta}))^N \ne 0$ in Lemma 3 and Theorem 5.

## Source & Attribution

- **Title**: *A note on polydegree $(n,1)$ rational inner functions, slice matrices, and singularities*
- **Author(s)**: Alan Sola
- **Copyright**: Copyright © 2022 Alan Sola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.08961 (`arXiv:2207.08961v1`, initial preprint submitted July 2022); DOI: https://doi.org/10.1007/s00013-022-01812-3 (*Archiv der Mathematik*, published online December 9, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
