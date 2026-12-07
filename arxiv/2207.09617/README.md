# Smallest Number of Functions Representing Isotropic Functions of Scalars, Vectors and Tensors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. H. B. M. Shariff, *On the Smallest Number of Functions Representing Isotropic Functions of Scalars, Vectors and Tensors*, `arXiv:2207.09617v1` (`math.GM`, CC BY 4.0).

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing M. H. B. M. Shariff,
*On the Smallest Number of Functions Representing Isotropic Functions of Scalars, Vectors and Tensors*,
`arXiv:2207.09617v1` (`main.tex`). All statements below refer
exclusively to the compiled LaTeX source (`main.tex`, lines 1–751).

### 1. Incomplete SVD Invariant Set in Section 4.3 (`main.tex`, lines 521–523)

- **Source statement**: In Section 4.3 (non-symmetric tensor representation via the singular
  value decomposition $\mathbf{H}_1 = \sum_{i=1}^3 \lambda_i \mathbf{v}_i \otimes \mathbf{u}_i$),
  the preprint asserts that the spectral coefficients $\hat{h}_{ij} = \mathbf{v}_i \cdot \mathbf{H} \mathbf{u}_j$
  are functions of the $9M + 6N + 3P - 3$ invariants
  $$\lambda_i, \quad \mathbf{u}_i \cdot \mathbf{v}_i, \quad \mathbf{v}_i \cdot \mathbf{H}_t \mathbf{u}_j \; (t \ge 2), \quad \mathbf{v}_i \cdot \mathbf{A}_r \mathbf{u}_j, \quad \mathbf{a}_s \cdot \mathbf{v}_i.$$
- **Note**:
  1. For a symmetric tensor $\mathbf{A}_r \in \mathrm{Sym}$ and distinct left/right singular
     frames $\{\mathbf{v}_i\} \ne \{\mathbf{u}_j\}$, $\mathbf{v}_i \cdot \mathbf{A}_r \mathbf{u}_j = \mathbf{u}_j \cdot \mathbf{A}_r \mathbf{v}_i \ne \mathbf{v}_j \cdot \mathbf{A}_r \mathbf{u}_i$
     in general, so $\{\mathbf{v}_i \cdot \mathbf{A}_r \mathbf{u}_j\}_{i,j=1}^3$ comprises $9$
     components rather than $6$.
  2. The diagonal inner products $\mathbf{u}_i \cdot \mathbf{v}_i$ ($i = 1, 2, 3$) do not
     determine the full orthogonal transition matrix $R_{ij} = \mathbf{u}_i \cdot \mathbf{v}_j \in O(3)$
     or the orientation of $\mathbf{u}_j$ relative to $\mathbf{v}_i$: rotating $(\mathbf{u}_2, \mathbf{u}_3)$
     by $+\theta$ versus $-\theta$ in $\mathrm{span}(\mathbf{v}_2, \mathbf{v}_3)$ leaves all
     $\lambda_i$, $\mathbf{u}_i \cdot \mathbf{v}_i$, and $\mathbf{a}_s \cdot \mathbf{v}_i$
     unchanged while altering $O(3)$-invariant quantities such as $\mathbf{a}_1 \cdot \mathbf{H}_1 \mathbf{a}_1$
     ($17/5 \ne 9/5$).
- **Formalized counterexamples & repair**:
  - Counterexamples: `Papers.arxiv_2207_09617.erratum_svd_invariant_list_incomplete` and
    `Papers.arxiv_2207_09617.erratum_svd_sym_tensor_non_symmetric_comp` in
    [NonSymTensors.lean](Papers/arxiv_2207_09617/NonSymTensors.lean).
  - Repair: Expressing $\mathbf{A}_r$ in the single orthonormal frame $\{\mathbf{v}_i\}$
    ($6$ symmetric components $\mathbf{v}_i \cdot \mathbf{A}_r \mathbf{v}_j$, $i \le j$) together
    with the full $O(3)$ overlap matrix $R_{ij} = \mathbf{u}_i \cdot \mathbf{v}_j$ ($3$ degrees
    of freedom in $O(3)$) restores the complete $9M + 6N + 3P - 3$ invariant count.

### 2. Non-Potential Isotropic Vectors and Tensors in Section 6 (`main.tex`, lines 606–607)

- **Source statement**: At the end of Section 6, the preprint states: *"In general, following the
  above example, it can be easily shown that a non-potential vector/tensor can always be
  represented by a potential vector/tensor."*
- **Note**: While every isotropic vector or symmetric tensor lies in the pointwise
  algebraic span of the same spectral basis ($\{\mathbf{v}_i\}$ for vectors; $\{\mathbf{v}_i \otimes \mathbf{v}_i, \mathbf{v}_i \otimes \mathbf{v}_j + \mathbf{v}_j \otimes \mathbf{v}_i\}$
  for symmetric tensors), a potential vector $\mathbf{g} = \partial W / \partial \mathbf{a}_1$ or
  potential stress $\mathbf{S} = \partial W / \partial \mathbf{E}$ must satisfy integrability
  (Schwarz symmetry of second partial derivatives), which constrains its scalar coefficient
  functions.
- **Formalized counterexamples**:
  - Vector counterexample (`Papers.arxiv_2207_09617.erratum_nonpotential_vector_counterexample`
    in [PotentialsAndErrata.lean](Papers/arxiv_2207_09617/PotentialsAndErrata.lean)): the smooth map
    $\mathbf{g}(\mathbf{a}_1, \mathbf{a}_2) = \|\mathbf{a}_1\|^2 \mathbf{a}_2$ is $O(3)$-isotropic,
    yet $\partial \mathbf{g} / \partial \mathbf{a}_1 = 2 \mathbf{a}_2 \otimes \mathbf{a}_1$ is
    asymmetric whenever $\mathbf{a}_1, \mathbf{a}_2$ are linearly independent, so $\mathbf{g} \ne \partial W / \partial \mathbf{a}_1$
    for any $C^2$ scalar potential $W$.
  - Symmetric tensor counterexample (`Papers.arxiv_2207_09617.erratum_nonpotential_tensor_counterexample`
    in [PotentialsAndErrata.lean](Papers/arxiv_2207_09617/PotentialsAndErrata.lean)): for $\mathbf{C} = \mathrm{diag}(1, 2, 3)$
    and $\mathbf{L} = \mathbf{a} \otimes \mathbf{a}$ with unit preferred direction
    $\mathbf{a} = (1/3, 2/3, 2/3)$ ($\|\mathbf{a}\| = 1$), the smooth
    $O(3)$-isotropic symmetric tensor $\mathbf{S}(\mathbf{C}, \mathbf{L}) = \mathbf{C}^2\mathbf{L} + \mathbf{L}\mathbf{C}^2$
    is linearly independent of $\{\mathbf{I}, \mathbf{C}, \mathbf{C}^2, \mathbf{L}, \mathbf{C}\mathbf{L} + \mathbf{L}\mathbf{C}\}$
    and therefore cannot arise as $\partial W / \partial \mathbf{E}$ from any transversely
    isotropic hyperelastic potential $W(\mathbf{C}, \mathbf{L}) = \hat{W}(I_1, I_2, I_3, I_4, I_5)$.

### 3. Minor Algebraic Typographical Slips (`main.tex`, lines 591, 593, 651)

- Line 591 writes $I_3 = \mathbf{C}^3$ instead of $I_3 = \mathrm{tr}(\mathbf{C}^3)$ (cf. line 265).
- Line 593 writes $\frac{\partial \hat{W}}{\partial I_5}(\mathbf{C}\mathbf{L} + \mathbf{L}\mathbf{C})$
  omitting the factor of $2$ coming from $\partial W / \partial \mathbf{E} = 2\,\partial W / \partial \mathbf{C}$
  (repaired in `hyperelasticSecondPiolaKirchhoff` in [PotentialsAndErrata.lean](Papers/arxiv_2207_09617/PotentialsAndErrata.lean)).
- Line 651 writes $\mathbf{a} \otimes \mathbf{a} = \lambda \mathbf{v}_1$ with $\lambda = \sqrt{\mathbf{a}\cdot\mathbf{a}}$
  and $\mathbf{v}_1 = \lambda^{-1}\mathbf{a}$; the rank-one tensor is $\mathbf{a} \otimes \mathbf{a} = \lambda^2 \mathbf{v}_1 \otimes \mathbf{v}_1$,
  while the definitions $\lambda = \|\mathbf{a}\|$ and $\mathbf{v}_1 = \mathbf{a}/\|\mathbf{a}\|$ used
  throughout lines 652–670 and 555–558 are consistent and formalized in `vector_potential_spectral_formula`.

### 4. Frame-Relative $O(3)$-Invariance of Spectral Coefficients in Theorems 1–2 (`main.tex`, lines 302, 331, 351)

- **Source statement**: In the proofs of Theorems 1 and 2 (`main.tex`, lines 302, 331, 351),
  the preprint refers to the individual basis projections $g_i = \mathbf{g} \cdot \mathbf{v}_i$
  and $t_{ij} = \mathbf{v}_i \cdot \mathbf{G} \mathbf{v}_j$ as $P$-scalar-valued isotropic functions
  of $\{\mathbf{A}_r, \mathbf{a}_s\}$.
- **Note**: An eigenframe $\{\mathbf{v}_1, \mathbf{v}_2, \mathbf{v}_3\}$ of $\mathbf{A}_1$ is only
  determined up to eigenvector sign flips $\mathbf{v}_i \mapsto -\mathbf{v}_i$ (even when eigenvalues
  are simple). Such a sign flip leaves $(\mathbf{A}_r, \mathbf{a}_s)$ unchanged while reversing the
  sign of $g_i$ (for example, $\mathbf{g}(\mathbf{A}_1, \mathbf{a}_1) = \mathbf{a}_1$ has
  $g_i = \mathbf{a}_1 \cdot \mathbf{v}_i$) and of off-diagonal components $t_{ij}$ ($i \ne j$, for
  example $\mathbf{G}(\mathbf{A}_1, \mathbf{a}_1) = \mathbf{a}_1 \otimes \mathbf{a}_1$), so
  $g_i$ and $t_{ij}$ are in general not frame-independent ($P$-property) functions of
  $(\mathbf{A}_r, \mathbf{a}_s)$ alone. Rather, they are $O(3)$-invariant *jointly* in
  $(\mathbf{A}_r, \mathbf{a}_s, \mathbf{v})$ (invariant under simultaneous orthogonal action
  $(\mathbf{A}_r, \mathbf{a}_s, \mathbf{v}) \mapsto (Q\mathbf{A}_r Q^T, Q\mathbf{a}_s, Q\mathbf{v})$),
  or equivalently functions of the frame-relative spectral invariants $(\lambda_k, A^{(r)}_{kl}, a^{(s)}_k)$
  that satisfy sign/eigenbasis equivariance jointly with the basis vectors $\mathbf{v}_i$. The Lean
  formalizations (`vector_isotropic_iff`, `symTensor_isotropic_iff`, `vector_nonsym_isotropic_iff`,
  `tensor_nonsym_isotropic_iff`) state this exact joint $O(3)$-invariance and spectral-invariant
  dependence.

## Source & Attribution

- **Title**: *On the Smallest Number of Functions Representing Isotropic Functions of Scalars, Vectors and Tensors*
- **Author(s)**: M. H. B. M. Shariff
- **Copyright**: Copyright © 2022 M. H. B. M. Shariff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09617 (`arXiv:2207.09617v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2207_09617` across the five modules below:

- [Defs.lean](Papers/arxiv_2207_09617/Defs.lean) — Euclidean 3-space $\mathbb{E}^3$, second-order tensors $\mathrm{Lin}$, the orthogonal group $O(3)$ and its actions on vectors, tensors, and orthonormal frames, dyadic products $\mathbf{u} \otimes \mathbf{v}$, spectral frames (`IsEigenframe`), and $O(3)$-isotropy predicates (`IsIsotropicScalar`, `IsIsotropicVector`, `IsIsotropicTensor`) (Section 2).
- [ScalarInvariants.lean](Papers/arxiv_2207_09617/ScalarInvariants.lean) — Spectral invariants of symmetric tensors and vectors ($3P + 6N - 3$ invariants for $N \ge 1$), the $P$-property (`HasPProperty`) including permutations, eigenvalue coalescence, and the quadratic-form worked example $\mathbf{a} \cdot \mathbf{A}_1 \mathbf{a}$ (`appendixA_quadForm_*`, Appendix A), representation of scalar-valued isotropic functions, Boehler polynomial reductions, the $N = 0$ purely vector case, and Examples 1–2 (Section 3.1 & Appendix A).
- [VectorAndSymTensor.lean](Papers/arxiv_2207_09617/VectorAndSymTensor.lean) — Minimal 3-element spectral basis $\{v_1, v_2, v_3\}$ for isotropic vector-valued functions (Theorem 1), minimal 6-element spectral basis $\{v_i \otimes v_i, v_i \otimes v_j + v_j \otimes v_i\}$ for isotropic symmetric tensor-valued functions (Theorem 2), Smith polynomial reductions, coaxiality when $N = 1$ (single symmetric tensor, $M = 0, N = 1, P = 0$, Theorem 3), and reduced basis sizes under two-equal ($2$ generators, $\mathbf{I}$ and $\mathbf{v}_k \otimes \mathbf{v}_k$) and three-equal ($1$ generator, $\mathbf{I}$) eigenvalue coalescence (Theorem 4) (Sections 3.2–3.3).
- [NonSymTensors.lean](Papers/arxiv_2207_09617/NonSymTensors.lean) — Spectral representations of isotropic scalar-, vector-, and general tensor-valued functions of non-symmetric tensors $\mathbf{H}_t$, symmetric tensors $\mathbf{A}_r$, and vectors $\mathbf{a}_s$ ($3P + 9M + 6N - 3$ invariants, 9-element tensor basis, 3-element skew-symmetric basis, and $3P + 3M + 6N - 3$ invariants for skew-symmetric tensors), the $N = 0$ purely non-symmetric case, singular value decomposition representations (`tensor_nonsym_svd_rep` for the repaired $9M + 6N + 3P - 3$ SVD invariant list), and formal counterexamples (`erratum_svd_invariant_list_incomplete`, `erratum_svd_sym_tensor_non_symmetric_comp`) to Section 4.3 (Section 4).
- [PotentialsAndErrata.lean](Papers/arxiv_2207_09617/PotentialsAndErrata.lean) — Spectral derivative formulas for scalar-valued isotropic potentials with respect to a vector (Section 5.1 & Appendix B), a symmetric tensor with simple eigenvalues (Section 5.2), and a general tensor with distinct singular values (Section 5.3), the chain-rule derivation (`hyperelasticSecondPiolaKirchhoff_hasFDerivAt`) and spectral generator expansions (`transverse_isotropic_generators_in_spectral_basis`) for transversely isotropic hyperelasticity (Section 6), and explicit counterexamples (`erratum_nonpotential_vector_counterexample` and `erratum_nonpotential_tensor_counterexample`) refuting the claim at the end of Section 6 that every non-potential isotropic vector or tensor is representable as a gradient potential.
- `## Formalization Notes` — Detailed formalization notes for `arXiv:2207.09617v1` with references to the compiling Lean counterexamples and repairs.

## Scope

- Every theorem and counterexample in this formalization is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Where the compiled preprint (`arXiv:2207.09617v1`) contains statements that do not hold as stated (Section 4.3 lines 521–523 and Section 6 lines 606–607), the formalization proves explicit counterexamples on the canonical Euclidean carriers and formalizes the corrected statements; see `## Formalization Notes`.
