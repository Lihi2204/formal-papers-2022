# On Explicit Computation of Curtis Homomorphisms for $\mathrm{GL}(n, \mathbb{F}_q)$

Lean 4 formalization of Xuantong Qu, *On explicit computation of Curtis homomorphisms for
$GL(n,\mathbb{F}_q)$*, `arXiv:2209.03389v1` (2022), inside `namespace Papers.arxiv_2209_03389`.
While all sound maximal-parabolic, minor/Cauchy–Binet, Gelfand–Graev/Bessel/Hecke, and $n = 2$
minimal-parabolic results are formalized and verified under standard Lean axioms, the
minimal-parabolic statements for $n \ge 3$ (**Theorem 4.1**, `main.tex:861`, and **Theorem 2.3**
for $n \ge 3$, `main.tex:668`) do not hold as stated under the paper's standing hypotheses and
are formally refuted under standard Lean axioms (see `## Refuted Key Results` and
[Formalization Notes](#formalization-notes)), alongside proved Gelfand–Tsetlin-locus and Bruhat-fiber formulations.

## Formalization Notes

This file records four statement discrepancies and refutations encountered while formalizing
Xuantong Qu, *On explicit computation of Curtis homomorphisms for $GL(n,\mathbb{F}_q)$*,
`arXiv:2209.03389v1` (`main.tex`). Every counterexample and
refutation below is formalized in `Papers/arxiv_2209_03389/BoundaryStrata.lean` over the finite
field $\mathbb{F}_3$ (`ZMod 3`, an odd prime power $q = 3$) with a nontrivial additive character
$\psi \neq 1$ (`zmod3NontrivialAddChar`), satisfying all standing assumptions of
`arXiv:2209.03389v1` (jointly witnessed by
`Papers.arxiv_2209_03389.standing_hypotheses_nonvacuous`).

---

### 1. Opposite Bruhat Inner-Product Expansion (Section 1.2, eq. (1.4))

- **Source location**: `arXiv:2209.03389v1`, Section 1.2, equation (1.4) (`main.tex:386`–388).
- **Source statement**: For $f_1, f_2 \in \mathcal{V}_{\underline{\chi}_n} =
  \mathrm{Ind}_{B_n^-}^{G_n} \underline{\chi}_n$, equation (1.4) rewrites the normalized inner
  product $\langle f_1, f_2 \rangle = |G_n|^{-1} \sum_{g \in G_n} f_1(g)\overline{f_2(g)}$ as
  $$\langle f_1, f_2 \rangle = \frac{1}{[G_n : B_n^-]} \sum_{u \in U_n} \sum_{w \in W_n}
    f_1(w u)\overline{f_2(w u)}.$$
- **Analysis**: In the disjoint opposite Bruhat decomposition
  $G_n = \bigsqcup_{w \in W_n} B_n^- w U_n$ (`main.tex`, eq. (1.2)), right multiplication of
  $B_n^- w$ by $U_n$ has stabilizer $U_n \cap w^{-1} B_n^- w$, which is trivial only at $w = I_n$
  and has order $q^{\ell(w)}$ in general. Consequently, summing over all $(u, w) \in U_n \times W_n$
  evaluates $n!\, q^{n(n-1)/2}$ terms rather than $[G_n: B_n^-] =
  \sum_{w \in W_n} q^{n(n-1)/2 - \ell(w)}$ coset representatives. Note that this discrepancy does
  not propagate to equation (1.6) (`main.tex`, line 416) because the Whittaker vector $\psi_n$
  vanishes outside the big cell $w = I_n$, where the stabilizer is trivial.
- **Counterexample**: `Papers.arxiv_2209_03389.counterexample_bruhat_inner_sum_finThree_zmodThree`
  (`BoundaryStrata.lean`). Over $\mathbb{F}_3$ for $n = 3$, taking the constant-$1$ function
  $f_0 \equiv 1$ in $\mathcal{V}_1$, one has $\langle f_0, f_0 \rangle = 1$, whereas the unsliced
  sum over $U_3(\mathbb{F}_3) \times S_3$ divided by $[\mathrm{GL}_3(\mathbb{F}_3):
  B_3^-(\mathbb{F}_3)] = 52$ equals $(27 \cdot 6) / 52 = 81 / 26 \neq 1$.
- **Formalized statement**: `Papers.arxiv_2209_03389.gelfandGraevInner_principalSeriesSpace_eq_sum_bruhat`
  (`PrincipalSeries.lean`), which sums over $w \in W_n$ and $u$ in the inversion cross-section
  `lowerBruhatSlice n F w` $= \{u \in U_n \mid \forall i < j,\; w(j) < w(i) \implies u_{i,j} = 0\}$.

---

### 2. Double-Coset Generator Scaling in the Corner-to-Hecke Isomorphism (Section 2.1, eq. (2.1))

- **Source location**: `arXiv:2209.03389v1`, Section 2.1, equation (2.1) (`main.tex:519`–523).
- **Source statement**: With $e_{\psi_n} = |U_n|^{-1} \sum_{u \in U_n} \overline{\psi(u)} u \in
  \mathbb{C}[G_n]$, equation (2.1) identifies the corner algebra $e_{\psi_n}\mathbb{C}[G_n]e_{\psi_n}$
  with the unipotent Hecke algebra $\mathcal{H}_\psi(G_n, U_n)$ via
  $$e_{\psi_n} g_{n_1,\dots,n_s}(c_1,\dots,c_s) e_{\psi_n} \longmapsto
    |U_n|^2 C_{g_{n_1,\dots,n_s}(c_1,\dots,c_s)^{-1}},$$
  where $C_{h}$ is the $\psi$-bi-equivariant function supported on $U_n h U_n$ normalized by
  $C_h(h) = 1$ (following Curtis 1993, Section 3).
- **Analysis**: Expanding $e_{\psi_n} g e_{\psi_n} = |U_n|^{-2} \sum_{u_1, u_2 \in U_n}
  \overline{\psi(u_1 u_2)} u_1 g u_2$ for a supported representative $g$, the pairs
  $(u_1, u_2) \in U_n \times U_n$ with $u_1 g u_2 = g$ are in bijection with
  $U_n \cap g U_n g^{-1}$ of cardinality $|U_n| / \mathrm{ind}(g)$, where
  $\mathrm{ind}(g) = |U_n g U_n| / |U_n|$. Thus the coefficient of $g$ in $e_{\psi_n} g e_{\psi_n}$
  is $(|U_n| \cdot \mathrm{ind}(g))^{-1}$, which depends on $g$ through $\mathrm{ind}(g)$ rather
  than equaling $|U_n|^2$. Equation (2.2) (`main.tex`, line 525),
  $\mathcal{J}_\pi(e_{\psi_n} g e_{\psi_n}) = J_\pi(g)$, remains unaffected because summing $J_\pi$
  over $U_n g U_n$ multiplies $(|U_n| \cdot \mathrm{ind}(g))^{-1}$ by
  $|U_n g U_n| = |U_n| \cdot \mathrm{ind}(g)$ (`besselAlgHom_heckeCornerBasisGen` in
  `GelfandGraev.lean`).
- **Counterexample**: `Papers.arxiv_2209_03389.counterexample_hecke_corner_scale_finTwo_zmodThree`
  (`BoundaryStrata.lean`). Over $\mathbb{F}_3$ for $n = 2$ ($|U_2(\mathbb{F}_3)| = 3$), the image
  of $e_{\psi_2} I_2 e_{\psi_2} = e_{\psi_2}$ in $\mathcal{H}_\psi(\mathrm{GL}_2(\mathbb{F}_3),
  U_2(\mathbb{F}_3))$ takes value $1/3$ at $I_2$ rather than $|U_2|^2 C_{I_2}(I_2) = 9$; moreover,
  $(e_{\psi_2} I_2 e_{\psi_2})(I_2) = 1/3$ while $(e_{\psi_2} w_0 e_{\psi_2})(w_0) = 1/9$, so no
  $g$-independent scalar factor can relate $e_{\psi_2} g e_{\psi_2}$ to $C_{g^{-1}}$ across all
  supported double-coset representatives.
- **Amended statements**: `Papers.arxiv_2209_03389.coeff_ePsi_mul_single_mul_ePsi_self_of_supported`,
  `Papers.arxiv_2209_03389.heckeCornerOpAlgEquivUnipotentHecke_heckeCornerBasisGen`
  (`UnipotentHecke.lean`), and `Papers.arxiv_2209_03389.heckeCornerAlgEquivUnipotentHecke`
  (`GelfandAntiAut.lean`), using the exact factor $(|U_n| \cdot \mathrm{ind}(g))^{-1}$.

---

### 3. Minimal-Parabolic Gelfand–Tsetlin Whittaker Recursion for $n \ge 3$ (Section 4, Theorem 4.1)

- **Source location**: `arXiv:2209.03389v1`, Section 4, Theorem 4.1 (`main.tex:861`–879; equation (4.8) at
  `main.tex:925`–928).
- **Source statement**: For all $n \ge 3$ and $a = \mathrm{diag}(a_1, \dots, a_n)$, Theorem 4.1
  states
  $$\Psi_{\underline{\chi}_n}^{\mathrm{GL}_n}(a_1, \dots, a_n) =
    \frac{q - 1}{q^n - 1} \sum_{t_1, \dots, t_{n-1} \in \mathbb{F}_q^\times}
    Q_{\mathrm{GL}_{n-1}}^{\mathrm{GL}_n}(a_1, \dots, a_n; t_1, \dots, t_{n-1} \mid \chi_n)
    \Psi_{\underline{\chi}_{n-1}}^{\mathrm{GL}_{n-1}}(t_1, \dots, t_{n-1}).$$
- **Analysis**: Every matrix $u \in U_n(\mathbb{F}_q)$ in the image of the factored Gelfand–Tsetlin
  word $u^{(n)}(y) = \prod_{k=1}^{n-1} (I_n + \sum_{i=1}^k y_{k,i} E_{i,i+1})$ satisfies
  $u^{(n)}(y) a w_0 \in B_n^- U_n$ if and only if all $y_{k,i} \in \mathbb{F}_q^\times$
  (`exists_lu_gtWord_mul_diag_antiDiag_iff` in `Minors.lean`). However, for $n \ge 3$ the map
  $\mathbb{F}_q^{n(n-1)/2} \to U_n(\mathbb{F}_q)$, $y \mapsto u^{(n)}(y)$, is not surjective onto
  $U_n(\mathbb{F}_q)$: for instance, in $\mathrm{GL}_3(\mathbb{F}_q)$ the word map produces
  $\left(\begin{smallmatrix} 1 & y_{1,1} + y_{2,1} & y_{1,1} y_{2,2} \\ 0 & 1 & y_{2,2} \\
  0 & 0 & 1 \end{smallmatrix}\right)$, which misses matrices of the form
  $u = \left(\begin{smallmatrix} 1 & x & z \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{smallmatrix}\right)$ with
  $z \in \mathbb{F}_q^\times$. For such a matrix, $u w_0 =
  \left(\begin{smallmatrix} z & x & 1 \\ 0 & 1 & 0 \\ 1 & 0 & 0 \end{smallmatrix}\right)$ has
  leading principal minors $\Delta_1 = z \neq 0$ and $\Delta_2 = z \neq 0$, so $u a w_0$ lies in
  the opposite big cell $B_n^- U_n$ and contributes a strictly positive finite-field measure to
  $\Psi_{\underline{\chi}_n}^{\mathrm{GL}_n}(a w_0)$ in equation (1.6) while being omitted when
  equation (4.8) restricts the sum to $y_{k,i} \in \mathbb{F}_q^\times$. Consequently, Theorem 4.1
  cannot be saved as a Gelfand–Tsetlin recursion for the full Whittaker function
  $\Psi_{\underline{\chi}_n}^{\mathrm{GL}_n}(a w_0)$ when $n \ge 3$, and its downstream $n \ge 3$
  Gelfand–Tsetlin diagram formula (Theorem 2.3, eq. (2.17)) is likewise not holding as written.
- **Refutation and counterexample**: `Papers.arxiv_2209_03389.theorem4_1_refuted` and
  `Papers.arxiv_2209_03389.counterexample_whittaker_gAntiDiag_recursion_finThree_zmodThree`
  (`BoundaryStrata.lean`). Over $\mathbb{F}_3$ for $n = 3$, trivial Borel characters
  $\underline{\chi}_3 = 1$, $\underline{\chi}_2 = 1$, and $a = (1, 1, 1)$, the Whittaker value
  $\Psi_1^{\mathrm{GL}_3}(w_0)$ equals $5/52$, whereas the right-hand side of equation (4.1)
  evaluates to $1/26$.
- **Sound GT-locus formulations**: In `MinimalParabolics.lean`, `gtWhittakerFunction` defines the
  normalized Whittaker sum over the injective unit-parameterized Gelfand–Tsetlin locus `gtUnitWord`
  (`gtUnitWord_injective`), `whittakerFunction_gAntiDiag_eq_gt_add_boundary` decomposes
  $\Psi_{\underline{\chi}_n}^{\mathrm{GL}_n}(a w_0) = \mathrm{gtWhittakerFunction} +
  \mathrm{gtBoundaryWhittakerSum}$ (with `gtBoundaryWhittakerSum` $= 0$ for $n = 2$ by
  `gtWhittakerFunction_finTwo_eq`), and `gtWhittakerFunction_succ_eq` proves that the recursion
  (4.1) holds identically on `gtWhittakerFunction` for all $n \ge 2$.

---

### 4. Minimal-Parabolic Split-Torus Curtis Formula for $n \ge 3$ (Section 2.2, Theorem 2.3)

- **Source location**: `arXiv:2209.03389v1`, Section 2.2, Theorem 2.3 (`main.tex:668`–690; proof at
  `main.tex:692`–715).
- **Source statement**: For each $n \ge 2$, Theorem 2.3 states that
  $f_{T_n}(e_{\psi_n} g_{1,\dots,1}(a_1,\dots,a_n) e_{\psi_n})(t) \neq 0$ (written shorthand as
  $f_{T_n}(g_{1,\dots,1}(a_1,\dots,a_n))(t)$) if and only if
  $\det(t) = (-1)^{n(n-1)/2} a_1 \cdots a_n$, and that under the parameterization
  $d_j = (-1)^{j-1} y_{j,j} \prod_{k=1}^{j-1} (y_{j,k} / y_{j-1,k})$ ($y_{n,k} = a_k$,
  $y_{0,k} = 1$),
  $$f_{T_n}(e_{\psi_n} g_{1,\dots,1}(a_1,\dots,a_n) e_{\psi_n})(\mathrm{diag}(d_1,\dots,d_n)) =
    \frac{1}{|U_n|} \psi\left(\sum_{i=2}^n \sum_{k=1}^{i-1}
      \left(\frac{y_{i,k}}{y_{i-1,k}} - \frac{y_{i-1,k}}{y_{i,k+1}}\right)\right).$$
- **Analysis**: For $n = 2$, both the closed formula and the $\iff$ non-vanishing criterion hold
  identically. For $n \ge 3$, two distinct effects invalidate the closed-form statement:
  1. The proof (`main.tex`, lines 693–697) resolves the minimal-parabolic recursion of Theorem 4.1
     and therefore omits the big-cell boundary strata outside $(\mathbb{F}_q^\times)^{n(n-1)/2}$
     described in Item 3.
  2. Even on the Gelfand–Tsetlin locus (`main.tex`, lines 700–713), the map
     $(y_{j,k})_{1 \le k \le j \le n-1} \mapsto \mathrm{diag}(d_1,\dots,d_n)$ sends
     $(\mathbb{F}_q^\times)^{n(n-1)/2}$ onto the $(n - 1)$-dimensional torus locus
     $\{t \in T_n(\mathbb{F}_q) \mid \det(t) = (-1)^{n(n-1)/2} a_1 \cdots a_n\}$ with uniform fiber
     cardinality $(q - 1)^{(n-1)(n-2)/2}$ (`natCard_gtTorusDiag_fiber`). When $n \ge 3$ and
     $q > 2$, multiple interior Gelfand–Tsetlin diagrams map to the same torus element $t$ with
     distinct arrow sums, so collecting the coefficient of $\underline{\chi}_n(t)$ between equations
     (2.19) and (2.20) yields a sum over the fiber of diagrams over $t$ rather than a single phase
     term $|U_n|^{-1} \psi(\cdots)$.
- **Refutation and counterexample**: `Papers.arxiv_2209_03389.theorem2_3_refuted` and
  `Papers.arxiv_2209_03389.counterexample_curtis_gAntiDiag_finThree_zmodThree`
  (`BoundaryStrata.lean`). Over $\mathbb{F}_3$ for $n = 3$ and $a = (1, 1, 1)$, both
  $t_1 = \mathrm{diag}(1, 1, 2)$ and $t_2 = \mathrm{diag}(1, 2, 1)$ satisfy
  $\det(t_i) = 2 = (-1)^3 \cdot 1 \in \mathbb{F}_3$, and the true split-torus Curtis coefficient at
  both $t_1$ and $t_2$ equals $2/27$:
  - At $t_2 = \mathrm{diag}(1, 2, 1)$, the modulus $|2/27| = 2/27$ strictly exceeds
    $|U_3(\mathbb{F}_3)|^{-1} = 1/27$, so the coefficient cannot equal $|U_3|^{-1} \psi(x)$ for any
    $x \in \mathbb{F}_3$; in particular, any interior diagram in the fiber over $t_2$ (such as
    $y_{1,1} = 1, y_{2,1} = 2, y_{2,2} = 2$) refutes eq. (2.17).
  - At $t_1 = \mathrm{diag}(1, 1, 2)$, the two interior diagrams $(y_{1,1}; y_{2,1}, y_{2,2}) \in
    \{(1; 1, 2), (1; 2, 1)\}$ in the Gelfand–Tsetlin fiber give distinct phases $|U_3|^{-1} \psi(2)$
    and $|U_3|^{-1} \psi(1)$ whose fiber sum is $-1/27 \neq 2/27$ (the difference $3/27 = 1/9$ comes
    from the big-cell boundary strata).
- **Sound formulations and $n = 2$ case**:
  - Universal Bruhat-fiber formula and determinant support necessity for all $n$:
    `Papers.arxiv_2209_03389.curtisHomSplitTorus_gAntiDiag_coeff` and
    `Papers.arxiv_2209_03389.curtisHomSplitTorus_gAntiDiag_coeff_eq_zero_of_det_ne`
    (`BoundaryStrata.lean`).
  - Exact $n = 2$ single-diagram formula and $\iff$ non-vanishing criterion:
    `Papers.arxiv_2209_03389.curtisHomSplitTorus_gAntiDiag_finTwo` and
    `Papers.arxiv_2209_03389.curtisHomSplitTorus_gAntiDiag_finTwo_ne_zero_iff`
    (`BoundaryStrata.lean`), together with `Papers.arxiv_2209_03389.curtisHomSplitTorus_finTwo_gAntiDiag`
    (`MinimalParabolics.lean`).
  - Resolved Gelfand–Tsetlin diagram expansion, fiber-summed torus coefficient `gtCurtisCoeff`, and
    uniform fiber size $(q - 1)^{(n-1)(n-2)/2}$ on the Gelfand–Tsetlin locus for all $n \ge 1$:
    `Papers.arxiv_2209_03389.gtWhittakerFunction_eq_sum_diagrams`,
    `Papers.arxiv_2209_03389.gtWhittakerFunction_torusChar_sum`, and
    `Papers.arxiv_2209_03389.natCard_gtTorusDiag_fiber` (`MinimalParabolics.lean`).
  - Remark 2.2's double-coset index formula $\mathrm{ind}(g_{1,\dots,1}(a)) = |U_n|$ is
    independent of eq. (2.17) and proved unconditionally as
    `Papers.arxiv_2209_03389.doubleCosetIndex_gAntiDiag_eq_pow` (`Bruhat.lean`).

## Source & Attribution

- **Title**: *On explicit computation of Curtis homomorphisms for $GL(n,\mathbb{F}_q)$*
- **Author(s)**: Xuantong Qu
- **Copyright**: Copyright © 2022 Xuantong Qu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03389 (`arXiv:2209.03389v1`); arXiv math.RT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2209.03389v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All sound definitions, constructions, lemmas, propositions, theorems, and remarks of
`arXiv:2209.03389v1` for the maximal split diagonal torus $T = T_n \le \mathrm{GL}(n, \mathbb{F}_q)$
over $\mathbb{C}$ (Sections 1–5)—including all maximal-parabolic results (Theorems 2.1, 2.2, 3.1,
and 3.2), the $n = 2$ case of Theorem 2.3, all minor identities and Cauchy–Binet formulas
(Propositions 4.1 & 5.1, Theorems 5.1–5.3), and the Gelfand–Graev / Bessel / Hecke framework—are
formalized in Lean 4 and verified under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture hypotheses.

In Section 0 (eq. (0.1)) and Section 2.1, the paper cites Curtis (1993, Theorem 4.2) for the
factorization $f_{T, \theta} = \widehat{\theta} \circ f_T$ for an arbitrary maximal torus $T$ over
$\overline{\mathbb{Q}_l} \cong \mathbb{C}$ constructed via Deligne–Lusztig Green functions as
background motivation, before fixing $T = T_n$ over $\mathbb{C}$ for the paper's constructions and
explicit theorems. Working over $\mathbb{C}$ with the split diagonal torus $T = T_n$,
`PrincipalSeries.lean` constructs `curtisHomSplitTorus` and proves the factorization and uniqueness
(`torusAlgChar_comp_curtisHomSplitTorus`, `curtisHomSplitTorus_unique`) directly and
unconditionally by finite-torus Fourier inversion under standard Lean axioms.

Two minimal-parabolic statements for $n \ge 3$ (**Theorem 4.1** and **Theorem 2.3** for $n \ge 3$)
do not hold as stated under the paper's standing assumptions (odd prime power $q$ and nontrivial
$\psi \neq 1$) and are formally refuted under standard Lean axioms (see `## Refuted Key Results`
and [Formalization Notes](#formalization-notes)), alongside repaired Gelfand–Tsetlin-locus and universal Bruhat-fiber
theorems. Two additional local equation discrepancies in `arXiv:2209.03389v1` are repaired with
$\mathbb{F}_3$ counterexamples in `BoundaryStrata.lean` and [Formalization Notes](#formalization-notes):

1. **Opposite Bruhat inner-product expansion (Section 1.2, eq. (1.4))**: summing over the exact
   right-coset cross-section `lowerBruhatSlice n F w` inside $U_n(F)$ rather than all of
   $U_n(F) \times W_n$ (`gelfandGraevInner_principalSeriesSpace_eq_sum_bruhat`).
2. **Corner-to-Hecke generator scaling (Section 2.1, eq. (2.1))**: identifying the corner algebra
   generator $e_{\psi_n} g e_{\psi_n}$ with $(|U_n| \cdot \mathrm{ind}(g))^{-1} C_{g^{-1}}$ rather
   than $|U_n|^2 C_{g^{-1}}$ (`coeff_ePsi_mul_single_mul_ePsi_self_of_supported`,
   `heckeCornerOpAlgEquivUnipotentHecke_heckeCornerBasisGen`, `heckeCornerAlgEquivUnipotentHecke`).

While `arXiv:2209.03389v1` states a standing assumption that $q$ is a power of an odd prime, the
sound and amended results formalized here hold over arbitrary finite fields (and the algebraic
Bruhat and minor identities hold over arbitrary fields or commutative rings).

## Refuted Key Results

Under all standing assumptions of `arXiv:2209.03389v1` (finite field $\mathbb{F}_q$ of odd
prime-power order and nontrivial additive character $\psi \neq 1$, jointly witnessed by
`Papers.arxiv_2209_03389.standing_hypotheses_nonvacuous`), two minimal-parabolic statements for
$n \ge 3$ are refuted under **standard Lean axioms**:

- **Theorem 4.1** (`main.tex:861`, `arXiv:2209.03389v1`): refuted by
  `Papers.arxiv_2209_03389.theorem4_1_refuted` and
  `Papers.arxiv_2209_03389.counterexample_whittaker_gAntiDiag_recursion_finThree_zmodThree`
  (see [Formalization Notes](#formalization-notes)). Because the unit-parameterized word map omits big-cell boundary
  strata in $U_n(\mathbb{F}_q)$ for $n \ge 3$, the Gelfand–Tsetlin recursion holds on the
  restricted locus `gtWhittakerFunction` (`Papers.arxiv_2209_03389.gtWhittakerFunction_succ_eq`,
  with full decomposition `whittakerFunction_gAntiDiag_eq_gt_add_boundary` whose boundary term
  vanishes for $n = 2$ by `gtWhittakerFunction_finTwo_eq`) rather than for the full Whittaker
  function $\Psi_{\underline{\chi}_n}^{\mathrm{GL}_n}(a w_0)$. Downstream results not formalized
  (depend on refuted Theorem 4.1): the $n \ge 3$ Gelfand–Tsetlin diagram formula of Theorem 2.3
  (eq. (2.17)).
- **Theorem 2.3 for $n \ge 3$** (`main.tex:668`, `arXiv:2209.03389v1`): the universal
  single-diagram Gelfand–Tsetlin formula (eq. (2.17)) is refuted by
  `Papers.arxiv_2209_03389.theorem2_3_refuted` and
  `Papers.arxiv_2209_03389.counterexample_curtis_gAntiDiag_finThree_zmodThree` (see
  [Formalization Notes](#formalization-notes)). Downstream results not formalized (depend on refuted Theorem 2.3 for
  $n \ge 3$): none (the $n = 2$ case holds and is formalized unconditionally as
  `Papers.arxiv_2209_03389.curtisHomSplitTorus_gAntiDiag_finTwo` and
  `Papers.arxiv_2209_03389.curtisHomSplitTorus_gAntiDiag_finTwo_ne_zero_iff`; the universal
  Bruhat-fiber formula and determinant support law for all $n$ are formalized as
  `Papers.arxiv_2209_03389.curtisHomSplitTorus_gAntiDiag_coeff` and
  `Papers.arxiv_2209_03389.curtisHomSplitTorus_gAntiDiag_coeff_eq_zero_of_det_ne`; the
  resolved Gelfand–Tsetlin fiber-summed coefficient `gtCurtisCoeff` and uniform fiber cardinality
  $(q - 1)^{(n-1)(n-2)/2}$ are formalized in `MinimalParabolics.lean`; and Remark 2.2's
  double-coset index identity $\mathrm{ind}(g_{1,\dots,1}(a)) = |U_n|$ is independent and proved
  unconditionally as `Papers.arxiv_2209_03389.doubleCosetIndex_gAntiDiag_eq_pow`).

## Module Map

Umbrella module: `Papers/arxiv_2209_03389.lean` (`Papers.arxiv_2209_03389`).

| Module | Contents |
|:--- |:--- |
| `Bruhat.lean` | Diagonal projection and splitting on lower-triangular $B_n^-$ (`Matrix.lowerTriangularGroup`) and lower-unitriangular $U_n^-$ (`Matrix.lowerUnitriangularGroup`, from `PaperLib.LinearAlgebra.Matrix.TriangularGroup`), Weyl elements $w_0$ (`w0GL`) and $w_1$ (`w1GL`), block anti-diagonal representatives `blockAntiDiagGL`, `gMaxI`, `gMaxII`, `gAntiDiag`, Bruhat decompositions (1.1)–(1.2) and exact normal form via `lowerBruhatSlice`, finite-field orders/indices, and double-coset indices `doubleCosetIndex` (Remarks 2.1–2.2). |
| `Minors.lean` | Shifted principal minors (with `Matrix.leadingPrincipalMinor` from `PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower`), block Cauchy–Binet formula (Theorem 5.3), Gauss–Bruhat LU criterion and diagonal/superdiagonal factor formulas, Gelfand–Tsetlin word `gtWord` and truncated word `gtWordPrev`, and minor recursions and closed forms for $u^{(n)} w_0^{(n)}$ and $u^{(n)} a w_0^{(n)}$ (Propositions 4.1 & 5.1, Theorems 5.1–5.2). |
| `GelfandGraevSpace.lean` | Generic linear character `unipotentChar` on $U_n(F)$, Gelfand–Graev space and representation `gelfandGraevRep` / `gelfandGraevFDRep`, cyclic vector `gelfandGraevBaseVec`, dimension formula, and invariant Hermitian inner product `gelfandGraevInner` (eq. (1.3)). |
| `UnipotentHecke.lean` | Idempotent `ePsi`, corner algebra `HeckeCorner` and generators `heckeCornerBasisGen`, unipotent Hecke algebra `UnipotentHecke`, double-coset indicators `doubleCosetIndicator`, exact generator scaling $(|U_n| \cdot \mathrm{ind}(g))^{-1}$, and algebra isomorphism `unipotentHeckeAlgEquivEnd`. |
| `GelfandAntiAut.lean` | Block anti-diagonal support characterization for `UnipotentHecke` (Theorem 1.1), Gelfand's anti-automorphism `gelfandTranspose`, commutativity of `UnipotentHecke` and `HeckeCorner`, corner-to-Hecke isomorphism `heckeCornerAlgEquivUnipotentHecke`, and Steinberg's multiplicity-free theorem `isMultiplicityFree_gelfandGraevFDRep`. |
| `GelfandGraev.lean` | Generic irreducible representations `IsGeneric`, existence and uniqueness of Whittaker models `whittakerModel`, existence and uniqueness of the Bessel function `besselFunction` (Definition 1.1), and the Bessel character homomorphism `besselAlgHom` (eq. (2.2)). |
| `PrincipalSeries.lean` | Borel characters `borelChar`, principal series representations `principalSeriesRep` / `principalSeriesFDRep`, sliced opposite Bruhat inner-product formula, Whittaker vector `whittakerVector` (Lemma 1.1), matrix coefficients `whittakerMatrixCoeff` and `whittakerFunction` (Definition 1.2), Kilmoyer's generalized Steinberg representation `generalizedSteinberg`, Whittaker model identification (Proposition 1.1), Bessel proportionality (Proposition 1.2), inverse duality (eq. (3.11)), and split-torus Curtis homomorphisms `curtisHomSplitTorus` (eqs. (2.3)–(2.5)). |
| `MaximalParabolics.lean` | Explicit Bessel support theorem `support_besselFunction` (Theorem 1.1), maximal-parabolic minor and LU formulas (Section 3), Gelfand–Tsetlin Whittaker recursions and closed sums for `gMaxI` and `gMaxII` (eqs. (2.7), (2.12), (3.6); Theorems 3.1–3.2), torus determinant-fiber bijections, and split-torus Curtis formulas for maximal parabolics (Theorems 2.1–2.2, Remark 2.1). |
| `MinimalParabolics.lean` | Direct `gtWordPrev` formulations of Theorems 5.1–5.2, unit Gelfand–Tsetlin parameterization `gtUnitWord` and its injectivity `gtUnitWord_injective`, Whittaker evaluation on the Gelfand–Tsetlin locus (Proposition 4.1 & eq. (4.6)), `gtWhittakerFunction` recursion `gtWhittakerFunction_succ_eq` and boundary decomposition `whittakerFunction_gAntiDiag_eq_gt_add_boundary`, and Gelfand–Tsetlin diagram expansion `gtWhittakerFunction_eq_sum_diagrams`, fiber-summed coefficient `gtCurtisCoeff`, and uniform fiber cardinality `natCard_gtTorusDiag_fiber`. |
| `BoundaryStrata.lean` | Universal Bruhat-fiber formula `curtisHomSplitTorus_heckeCornerBasisGen_coeff` and determinant support law `curtisHomSplitTorus_heckeCornerBasisGen_coeff_eq_zero_of_det_ne`, minimal-parabolic specializations and exact $n = 2$ Curtis formula and non-vanishing criterion (`curtisHomSplitTorus_gAntiDiag_finTwo`, `curtisHomSplitTorus_gAntiDiag_finTwo_ne_zero_iff`), standing-hypothesis witness `standing_hypotheses_nonvacuous`, direct refutations `theorem4_1_refuted` and `theorem2_3_refuted`, and the four $\mathbb{F}_3$ counterexamples documented in `## Formalization Notes`. |
