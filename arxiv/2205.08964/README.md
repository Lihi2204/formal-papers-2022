# Skew Constacyclic Codes over a Class of Finite Commutative Semisimple Rings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ying Zhao, *"Skew constacyclic codes over a class of finite commutative semisimple rings"*, `arXiv:2205.08964v1` (https://arxiv.org/abs/2205.08964).

## Formalization Notes

- **Paper**: Ying Zhao, *"Skew constacyclic codes over a class of finite commutative semisimple rings"*, `arXiv:2205.08964v1` (`https://arxiv.org/abs/2205.08964`).

During formalization of `arXiv:2205.08964v1`, three minor typographical misstatements in the compiled LaTeX source were identified. For each item below, the formalization proves both an explicit counterexample to the literal text under the paper's standing assumptions and the intended corrected statement.

### 1. Skew Polynomial Factorization over $\mathbb{F}_4[x; \theta]$ (`CodeoverF.tex`, Section 2.1, Example 2.1, line 107)

- **Compiled statement**: Over $F_4 = \{0, 1, \alpha, 1 + \alpha\}$ with $\alpha^2 = 1 + \alpha$ and nontrivial Frobenius automorphism $\theta(u) = u^2$, line 107 writes
  $$x^3 - \alpha = (x + \alpha)(x^2 + \alpha^2 x + 1) = (x^2 + \alpha^2 x + 1)(x + \alpha).$$
- **Note**: The first factorization $(x + \alpha)(x^2 + \alpha^2 x + 1) = x^3 - \alpha$ holds, whereas in the second product the skew commutation rule $x \cdot \alpha = \theta(\alpha)x = \alpha^2 x$ gives
  $$(x^2 + \alpha^2 x + 1)(x + \alpha) = x^3 + x^2 + (\alpha + 1)x + \alpha \neq x^3 - \alpha.$$
  The intended right-hand factorization has middle coefficient $\alpha$ rather than $\alpha^2$:
  $$(x^2 + \alpha x + 1)(x + \alpha) = x^3 - \alpha.$$
- **Lean declarations** (`Papers/arxiv_2205_08964/SkewConstacyclicOverField.lean`):
  - Counterexample: `Papers.arxiv_2205_08964.erratum_gf4_skew_factorization_ne`
  - Corrected example: `Papers.arxiv_2205_08964.gf4_skew_factorization_example`

### 2. Degree Index in the Skew Reciprocal Polynomial $\tilde{g}(x)$ (`CodeoverF.tex`, Section 2.2, lines 194 and 196–199)

- **Compiled statement**: For a nontrivial $\theta$-$\lambda$-cyclic code $C$ of length $n$ over $F_q$ whose monic generator skew polynomial $g(x) = a_0 + a_1 x + \dots + a_{n-k} x^{n-k}$ has degree $n - k$ (with $a_i = 0$ for $i > n - k$), line 194 defines
  $$\tilde{g}(x) = \theta^{-k}(a_k) + \theta^{-(k-1)}(a_{k-1}) x + \dots + a_0 x^k$$
  and states that $1 - \lambda x^n = \hbar^\ast(x)\tilde{g}(x)$, followed in Theorem 2.13 (lines 196–199) by the self-orthogonality characterization $C \subset C^\perp \iff (x^n - \lambda^{-1}) \mid_r g(x)\tilde{g}(x)$ and $\lambda^{-1} = \lambda$.
- **Note**: Indexing $\tilde{g}(x)$ up to $k = \dim C$ instead of $n - k = \deg g(x)$ truncates $\tilde{g}(x)$ whenever $k < n - k$. Over $F_4$ with $\theta(u) = u^2$, $n = 3$, and $k = 1$ ($n - k = 2$):
  1. Taking $\lambda = \alpha$ and $g(x) = x^2 + \alpha^2 x + 1$ gives $\deg \hbar^\ast(x) \le 1$ and $\deg \tilde{g}_{\mathrm{lit}}(x) \le 1$, so $\deg(\hbar^\ast(x)\tilde{g}_{\mathrm{lit}}(x)) \le 2 < 3 = \deg(1 - \alpha x^3)$.
  2. Taking $\lambda = 1$ and $g(x) = x^2 + x + 1$ gives $\tilde{g}_{\mathrm{lit}}(x) = x - 1$, so $g(x)\tilde{g}_{\mathrm{lit}}(x) = x^3 - 1$ is right-divisible by $x^3 - 1$ and $1^{-1} = 1$, yet $C = \mathrm{span}_{F_4}\{(1, 1, 1)\} \not\subset C^\perp$ because $(1, 1, 1) \cdot (1, 1, 1) = 1 \neq 0$.
  Replacing $k$ by $n - k$ in $\tilde{g}(x) = \sum_{j=0}^{n-k} \theta^{-(n-k-j)}(a_{n-k-j}) x^j$ (`skewReciprocalPoly θ (n - k) g`) restores both $1 - \lambda x^n = \hbar^\ast(x)\tilde{g}(x)$ and the characterization of $C \subset C^\perp$.
- **Lean declarations** (`Papers/arxiv_2205_08964/SkewConstacyclicDualOverField.lean`):
  - Counterexample: `Papers.arxiv_2205_08964.erratum_tildeG_counterexample`
  - Corrected reciprocal identity and dual-containment theorem: `Papers.arxiv_2205_08964.one_sub_mul_X_pow_eq_hbarStar_mul_tildeG`, `Papers.arxiv_2205_08964.le_euclideanDual_iff_of_isSkewConstacyclicCode`

### 3. Shift Constant of Component Duals $C_j^\perp$ in Special Case One (`CodeoverR.tex`, Section 4.1, Corollary 4.6, line 431)

- **Compiled statement**: For $\theta \in G_1$ (inducing component automorphisms $\psi_j \in \mathrm{Aut}(F_q)$) and a $\theta$-$\lambda$-cyclic code $C = C_1 e_1 + \dots + C_t e_t$ of length $n$ over $\mathcal{R} = \prod_{j=1}^t F_q$, Corollary 4.6 on line 431 states that $C^\perp$ is $\theta$-$\lambda^{-1}$-cyclic over $\mathcal{R}$ and that each component dual $C_j^\perp$ is a $\psi_j$-$\lambda_j$-cyclic code of length $n$ over $F_q$.
- **Note**: By Theorem 2.10 (`CodeoverF.tex`, line 140), the Euclidean dual of a $\psi_j$-$\lambda_j$-cyclic code $C_j$ over $F_q$ is $\psi_j$-$\lambda_j^{-1}$-cyclic (matching the quotient $\langle x^n - \lambda^{-1} \rangle$ on lines 433–435), and need not be $\psi_j$-$\lambda_j$-cyclic when $\lambda_j \neq \lambda_j^{-1}$. Over $\mathbb{F}_7 \times \mathbb{F}_7$ ($t = 2$, $n = 2$, $\theta = \mathrm{id} \in G_1$, $\lambda = (2, 2)$), the code $C = C_0 e_0 + C_1 e_1$ with $C_0 = C_1 = \mathrm{span}_{\mathbb{F}_7}\{(4, 1)\}$ has nontrivial components and is $\theta$-$\lambda$-cyclic, and $(C^\perp)_0 = \mathrm{span}_{\mathbb{F}_7}\{(1, 3)\}$ is $4$-cyclic ($2^{-1} = 4$ in $\mathbb{F}_7$) but not $2$-cyclic since $(2 \cdot 3, 1) = (6, 1) \notin C_0^\perp$.
- **Lean declarations** (`Papers/arxiv_2205_08964/SkewConstacyclicOverRing.lean`):
  - Counterexample: `Papers.arxiv_2205_08964.erratum_case1_dual_lambda_counterexample`
  - Corrected corollary: `Papers.arxiv_2205_08964.isSkewConstacyclicCode_componentCode_euclideanDual_of_mem_G1`, `Papers.arxiv_2205_08964.dual_of_isSkewConstacyclicCode_of_mem_G1`

## Source & Attribution

- **Title**: *Skew constacyclic codes over a class of finite commutative semisimple rings*
- **Author(s)**: Ying Zhao
- **Copyright**: Copyright © 2022 Ying Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.08964 (`arXiv:2205.08964v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every declaration in `Papers/arxiv_2205_08964/` is placed inside `namespace Papers.arxiv_2205_08964` and exported via `Papers/arxiv_2205_08964.lean`.
- **Coverage**: All compiled definitions, algebraic characterizations, dual-code theorems, homomorphism-image constructions, remarks, and explicit binary and ternary optimal code examples across Sections 2–5 (`CodeoverF.tex`, `CodeoverR.tex`, and `Image.tex`) are formalized, including self-contained optimality proofs (Singleton bound, sphere-packing bound, and Bose's $\mathrm{PG}(3, 3)$ cap bound) for all optimal code parameters cited from Grassl's code tables.

## Module Map

| Module | Source Section | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2205_08964/SkewConstacyclicOverField.lean` | `CodeoverF.tex` §2.1 | Skew constacyclic codes over fields, left $F_q[x; \theta]/\langle x^n - \lambda \rangle$-submodule correspondence, monic generator skew polynomials and generator matrices, $\mathbb{F}_4[x; \theta]$ factorization example, and quasi-$\lambda$-cyclic (`TauCeti.IsQuasiTwistedCode`) reduction |
| `Papers/arxiv_2205_08964/SkewConstacyclicDualOverField.lean` | `CodeoverF.tex` §2.2 | Euclidean duals of skew constacyclic codes over fields, Boucher–Ulmer factorization lemma, dual generator skew polynomial $g^\perp(x)$, skew reciprocal polynomial $\tilde{g}(x)$, and dual-containment characterizations |
| `Papers/arxiv_2205_08964/RingAutomorphisms.lean` | `CodeoverR.tex` §3.1 | Algebraic invariants, unit group, ideals, maximal ideals, pairwise orthogonal primitive idempotents, and automorphism group factorization $\mathrm{Aut}(\mathcal{R}) = G_1 G_2 \cong \mathbb{Z}_r^t \rtimes S_t$ of $\mathcal{R} = \prod_{j=1}^t F_q$ |
| `Papers/arxiv_2205_08964/RingCodeDecomposition.lean` | `CodeoverR.tex` §3.2 | Gray isomorphism $\varphi$, Gray weight and distance isometry, idempotent decomposition $C = C_1 e_1 + \dots + C_t e_t$, block generator matrices, minimum Gray distance, and Euclidean dual decomposition |
| `Papers/arxiv_2205_08964/SkewConstacyclicOverRing.lean` | `CodeoverR.tex` §4, §4.1 | Left $\mathcal{R}[x; \theta]/\langle x^n - \lambda \rangle$-submodule isomorphism, Euclidean duals over $\mathcal{R}$, and Special Case One ($\theta \in G_1$) componentwise and single-generator skew polynomial characterizations |
| `Papers/arxiv_2205_08964/SkewConstacyclicGeneralCase.lean` | `CodeoverR.tex` §4.2, §4.3 | Special Case Two ($\theta \in G_2$ cyclic permutation of idempotents) quasi-cyclic and cyclic characterizations and enumeration formulas, and the general $\theta \in \mathrm{Aut}(\mathcal{R})$ semilinear shift characterization |
| `Papers/arxiv_2205_08964/RingCodeHomomorphisms.lean` | `Image.tex` §5.1, §5.2 | Gray image parameters, Kronecker linear isomorphisms $\eta_M$, Euclidean duality when $M M^{\mathsf{T}} = k I_t$, matrix product codes, Plotkin $(u \mid u + v)$ construction, Vandermonde constacyclic-to-cyclic equivalence, and surjective sum map $\Psi$ |
| `Papers/arxiv_2205_08964/CodeOptimalityBounds.lean` | `CodeoverF.tex` §2; `Image.tex` §5 | Maximum minimum Hamming distance $d_H(n, k, q)$, optimal linear code predicate, Singleton bound, sphere-packing optimality criterion, Plotkin distance lower bound, and Bose's $\mathrm{PG}(3, 3)$ cap bound ($\neg \exists [12, 8, 4]_3$) |
| `Papers/arxiv_2205_08964/GeneratorMatrixCriteria.lean` | `Image.tex` §5 | Systematic, Toeplitz, parity-check, and Plotkin/sum generator-matrix and minimum-Hamming-distance verification criteria |
| `Papers/arxiv_2205_08964/OptimalCodeExamples.lean` | `Image.tex` §5.1 (Examples 5.1, 5.4) | Binary $[6, 4, 2]$ and $[9, 6, 2]$ optimal Gray-image codes, binary $[12, 8, 2]$ non-optimal code (witnessed by $[12, 8, 3]_2$), and ternary $[20, 15, 4]$ optimal Plotkin-image code with explicit $15 \times 20$ generator matrix |
| `Papers/arxiv_2205_08964/TernarySumCodeExamples.lean` | `Image.tex` §5.1–5.2 (Examples 5.5, 5.8–5.10) | Ternary $[22, 16, 4]$ optimal Plotkin-image code and ternary $[8, 6, 2]$, $[10, 9, 2]$, and $[12, 8, 3]$ optimal $\Psi$-sum codes with explicit generator matrices |
