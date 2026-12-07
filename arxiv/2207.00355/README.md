# Radix Form in Hyperbolic and Dual Numbers (`arXiv:2207.00355v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Radix form in Hyperbolic and Dual numbers* by Sayed Kossentini
(`arXiv:2207.00355v1`). Every definition, proposition, and theorem in Sections 1–5 of the preprint
is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external pillar axioms or unproven conjecture hypotheses (incorporating two sharp boundary
refinements in Section 3 documented in `## Formalization Notes`).

## Source & Attribution

- **Title**: *Radix form in Hyperbolic and Dual numbers*
- **Author(s)**: Sayed Kossentini (Université de Tunis El Manar, Faculté des Sciences de Tunis,
  Department of Mathematics, Tunis, Tunisia)
- **Copyright**: Copyright © 2022 Sayed Kossentini (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2207.00355 (`arXiv:2207.00355v1`, 2022-07-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind
  pursuant to Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2207_00355.lean` and
  `Papers/arxiv_2207_00355/*.lean`) together with `README.md` constitute an AI-generated
  formalization adapted from `arXiv:2207.00355v1`, translating its mathematical definitions,
  statements, and proofs into Lean 4 (including the two boundary refinements in Section 3
  documented below). No endorsement by or affiliation with the original author or copyright holder
  is implied.

## Mathematical Scope & Carriers

- **Hyperbolic (split-complex) numbers $\mathbb{D}$**: modeled on `SplitComplex ℝ`
  (`QuadraticAlgebra ℝ 1 0`, generator $\mathbf{j} = \omega$ with $\omega^2 = 1$), equipped with
  the idempotent basis $\mathbf{e}_1 = \frac{1+\mathbf{j}}{2}$ (`SplitComplex.ePlus`) and
  $\mathbf{e}_2 = \frac{1-\mathbf{j}}{2}$ (`SplitComplex.eMinus`), spectral coordinate ring
  homomorphisms `pi1RingHom` ($\pi_1(x + \mathbf{j}y) = x + y$) and `pi2RingHom`
  ($\pi_2(x + \mathbf{j}y) = x - y$), Archimedean $f$-algebra lattice order
  (`VectorLattice.IsFAlgebra (SplitComplex ℝ)`), and Banach lattice algebra supremum norm
  `hyperbolicNorm` ($\|x + \mathbf{j}y\|_{\mathbb{D}} = \max\{|x + y|, |x - y|\}$) bundled on
  `RieszSplitComplex`.
- **Hyperbolic integer rings $\mathcal{Z}_h$ and $\mathcal{G}_{\mathbb{D}}$**: $\mathcal{Z}_h =
  \mathbb{Z}\mathbf{e}_1 + \mathbb{Z}\mathbf{e}_2$ is formalized as the subring
  `Papers.arxiv_2207_00355.Hyperbolic.hyperbolicInts : Subring (SplitComplex ℝ)` with scoped
  lattice-ordered ring structure, unit classification $\{\pm 1, \pm \mathbf{j}\}$, Euclidean
  division algorithm, and quotient cardinality
  $|\mathcal{Z}_h / \omega\mathcal{Z}_h| = N_{\mathbb{D}}(|\omega|)$; hyperbolic Gaussian integers
  $\mathcal{G}_{\mathbb{D}} = \mathbb{Z}[\mathbf{j}]$ are formalized both on `SplitComplex ℤ` and
  as `hyperbolicGaussianSubring ≤ hyperbolicInts`.
- **Dual numbers $\mathbb{A}$ and dual Gaussian integers $\mathcal{G}_{\mathbb{A}}$**: modeled on
  `DualNumber ℝ` (`ℝ[ε]` with $\varepsilon^2 = 0$) and `DualNumber ℤ`
  (`Papers.arxiv_2207_00355.Dual.dualGaussianSubring`), with Wickstead's planar cones
  `planarCone` ($P_\alpha^\beta$), Riesz algebra structures for $P_\alpha^\infty$ ($\alpha \ge 0$)
  and $P_{-\infty}^\beta$ ($\beta \le 0$), conjugation order-algebra isomorphism
  $(P_0^\infty) \simeq (P_{-\infty}^0)$, Euclidean operator norm `rieszNorm` via
  `EuclideanSpace ℝ (Fin 2)` and its trigonometric supremum formula on $[0, 2\pi]$, and the Banach
  lattice algebra `RieszDualNumber` homeomorphic to `DualNumber ℝ`.

## Formalization Notes

Source audited: Sayed Kossentini, *Radix form in Hyperbolic and Dual numbers*,
`arXiv:2207.00355v1` (`main.tex`).

Two boundary cases in Section 3 require strengthening the stated base inequalities so that neither
spectral coordinate of the base $q$ can equal $-1$. Note that this refinement also brings
Theorems 3.2 and 3.3 into direct alignment with Section 5 (Proposition 5.1 and Theorem 5.1), where
the paper explicitly assumes $q \le -2$ for hyperbolic bases. All counterexamples and sharp
characterizations below are proved under standard Lean axioms.

### 1. Theorem 3.2 (, `main.tex:229–234`): Boundary Case $N_{\mathbb{D}}(q) = 2$ in $\mathcal{Z}_h$

- **Compiled source statement (`arXiv:2207.00355v1`, Section 3.1, Theorem 3.2, `main.tex:229–234`)**:
  States that $(q, \mathfrak{N}_0^{\mathbb{D}})$ is a canonical number system for
  $\mathcal{Z}_h = \mathbb{Z}\mathbf{e}_1 + \mathbb{Z}\mathbf{e}_2$ if and only if
  $$q \le 0, \quad N_{\mathbb{D}}(q) \ge 2, \quad \text{and} \quad 2\,\mathrm{Im}(q) = \pm 1.$$
- **Boundary analysis**:
  Consider $q = -\mathbf{e}_1 - 2\mathbf{e}_2 \in \mathcal{Z}_h$ (corresponding to $a = -1$ in
  $q = a\mathbf{e}_1 + (a - 1)\mathbf{e}_2$, eq. (3.6), `main.tex:248`) and its conjugate
  $\bar{q} = -2\mathbf{e}_1 - \mathbf{e}_2 \in \mathcal{Z}_h$. Both elements satisfy every stated
  condition: $q \le 0$ (since $\pi_1(q) = -1 \le 0$ and $\pi_2(q) = -2 \le 0$),
  $N_{\mathbb{D}}(q) = (-1)(-2) = 2 \ge 2$, and $2\,\mathrm{Im}(q) = \pi_1(q) - \pi_2(q) = 1$
  (respectively $-1$), with canonical digit set $\mathfrak{N}_0^{\mathbb{D}} = \{0, 1\}$.
  However, $\mathbf{e}_1 \in \mathcal{Z}_h$ admits no finite representation
  $\mathbf{e}_1 = \sum_{i=0}^k r_i q^i$ with $r_i \in \{0, 1\}$: applying the ring homomorphism
  $\pi_2$ gives $0 = \pi_2(\mathbf{e}_1) = \sum_{i=0}^k r_i (-2)^i$, which by uniqueness of
  base-$(-2)$ representations with digits $\{0, 1\}$ forces $r_0 = \cdots = r_k = 0$, contradicting
  $\pi_1(\mathbf{e}_1) = 1$. In the sufficiency proof (`main.tex:285` and `main.tex:301`), at
  $a = -1$ the shifted linear coefficient $a^2 + a - 1 = -1$ is negative, and
  $q^m = ((-1)^m, (-2)^m)$ divides the nonzero element $\mathbf{e}_1 = (1, 0)$ for every $m \ge 1$.
- **Formalized counterexamples and literal refutation** (`Papers/arxiv_2207_00355/HyperbolicNumberSystem.lean`):
  - `Papers.arxiv_2207_00355.Hyperbolic.not_isNumberSystem_canonicalDigitSet_neg_e₁_sub_two_e₂`
  - `Papers.arxiv_2207_00355.Hyperbolic.not_isNumberSystem_canonicalDigitSet_neg_two_e₁_sub_e₂`
  - `Papers.arxiv_2207_00355.Hyperbolic.exists_counterexample_th2h_source`
  - `Papers.arxiv_2207_00355.Hyperbolic.not_source_th2h`
- **Sharp repaired characterizations** (`Papers/arxiv_2207_00355/HyperbolicNumberSystem.lean`):
  Replacing $q \le 0$ and $N_{\mathbb{D}}(q) \ge 2$ by $q \le -2$ (equivalently $q \le 0$ and
  $N_{\mathbb{D}}(q) > 2$) excludes only these two elements and gives the exact necessary and
  sufficient condition:
  - `Papers.arxiv_2207_00355.Hyperbolic.isNumberSystem_canonicalDigitSet_iff`
  - `Papers.arxiv_2207_00355.Hyperbolic.isNumberSystem_canonicalDigitSet_iff_intNorm_gt_two`

### 2. Theorem 3.3 (, `main.tex:320–322`): Boundary Case $a = -2$ in $\mathcal{G}_{\mathbb{D}}$

- **Compiled source statement (`arXiv:2207.00355v1`, Section 3.2, Theorem 3.3, `main.tex:320–322`)**:
  States that for a hyperbolic Gaussian integer $q \in \mathcal{G}_{\mathbb{D}} = \mathbb{Z}[\mathbf{j}]$,
  $(q, \mathfrak{N}_0^{\mathbb{D}})$ is a canonical number system for $\mathcal{G}_{\mathbb{D}}$ if
  and only if $q = a \pm \mathbf{j}$ with $a \le -2$.
- **Boundary analysis**:
  At $a = -2$, consider $q = -2 + \mathbf{j} \in \mathcal{G}_{\mathbb{D}}$ (and its conjugate
  $\bar{q} = -2 - \mathbf{j} \in \mathcal{G}_{\mathbb{D}}$). Here $N_{\mathbb{D}}(q) = (-2)^2 - 1 = 3$,
  $\mathfrak{N}_0^{\mathbb{D}} = \{0, 1, 2\}$, $\pi_1(q) = -1$, and $\pi_2(q) = -3$. For
  $1 + \mathbf{j} \in \mathcal{G}_{\mathbb{D}}$, any expansion
  $1 + \mathbf{j} = \sum_{i=0}^k r_i (-2 + \mathbf{j})^i$ with $r_i \in \{0, 1, 2\}$ satisfies
  $0 = \pi_2(1 + \mathbf{j}) = \sum_{i=0}^k r_i (-3)^i$, which in base $-3$ with digits
  $\{0, 1, 2\}$ forces $r_0 = \cdots = r_k = 0$, contradicting $\pi_1(1 + \mathbf{j}) = 2$. In the
  sufficiency proof (`main.tex:329`), the cubic identity
  $N_{\mathbb{D}}(q) = q^3 - (2a + 1)q^2 + (a^2 + 2a - 1)q$ has linear coefficient
  $a^2 + 2a - 1 = -1 < 0$ when $a = -2$ (whereas in Theorem 4.1 for dual integers $q = a \pm \varepsilon$,
  the corresponding coefficient $a^2 + 2a$ equals $0$ at $a = -2$, so $a \le -2$ holds unchanged in
  Theorem 4.1).
- **Formalized counterexamples and literal refutation** (`Papers/arxiv_2207_00355/HyperbolicCanonicalSystem.lean`):
  - `Papers.arxiv_2207_00355.Hyperbolic.not_isNumberSystem_gaussCanonicalDigitSet_neg_two_add_omega`
  - `Papers.arxiv_2207_00355.Hyperbolic.not_isNumberSystem_gaussCanonicalDigitSet_neg_two_sub_omega`
  - `Papers.arxiv_2207_00355.Hyperbolic.exists_counterexample_th3h_source`
  - `Papers.arxiv_2207_00355.Hyperbolic.not_source_th3h`
- **Sharp repaired characterizations** (`Papers/arxiv_2207_00355/HyperbolicCanonicalSystem.lean`):
  Strengthening $a \le -2$ to $a \le -3$ (equivalently requiring $q \le -2$ in the hyperbolic
  order on $q = a \pm \mathbf{j}$) gives the exact characterization:
  - `Papers.arxiv_2207_00355.Hyperbolic.isNumberSystem_gaussCanonicalDigitSet_iff`
  - `Papers.arxiv_2207_00355.Hyperbolic.isNumberSystem_gaussianSubringCanonicalDigitSet_iff`
  - `Papers.arxiv_2207_00355.Hyperbolic.coe_le_neg_two_of_isNumberSystem_gaussianSubringCanonicalDigitSet`

## Section-to-Module Mapping

| Paper Section (`arXiv:2207.00355v1`) | Lean Module | Key Formalized Results |
| :--- | :--- | :--- |
| Section 1 (Introduction, lines 74–97) | `Papers/arxiv_2207_00355/NumberSystem.lean` | `evalDigits`, `IsCompleteResidueSystem`, `IsNumberSystem`, uniqueness over regular bases, `natDigitSet`, `isNumberSystem_negBaseDigits_iff` ($b \le -2$) |
| Section 1 eq. (1.1) & §2.2 (Planar cones & dual order, lines 90–106, 158–167) | `Papers/arxiv_2207_00355/DualOrder.lean` | `Dual.planarCone`, `Dual.isUnit_real_iff_norm_ne_zero`, `Dual.inv_eq_sub_eps`, `Dual.ConePosDual`, `Dual.ConeNegDual`, `Dual.conjPosNegIso`, `Dual.conjPosNegOrderIso` |
| Section 2.2 & §5 bounds (Dual Banach lattice & $\mathcal{G}_{\mathbb{A}}$, lines 168–186) | `Papers/arxiv_2207_00355/DualAlgebra.lean` | `Dual.toMatrix2`, `Dual.rieszNorm`, `Dual.rieszNorm_eq_sSup_trig`, `Dual.RieszDualNumber`, `Dual.not_isFAlgebra_rieszDualNumber`, `Dual.dualGaussianSubring`, `Dual.sq_sub_two_fst_mul_add_norm_int` |
| Section 4 (Dual canonical number systems, lines 342–369) | `Papers/arxiv_2207_00355/DualNumberSystem.lean` | `Dual.canonicalDigitSet`, `Dual.gaussianSubringCanonicalDigitSet`, Theorem 4.1 (`Dual.isNumberSystem_canonicalDigitSet_iff`, `Dual.isNumberSystem_gaussianSubringCanonicalDigitSet_iff`, $q = a \pm \varepsilon$ with $a \le -2$) |
| Section 5 (General normed-ring radix engine, lines 370–429) | `Papers/arxiv_2207_00355/RadixEngine.lean` | `fundamentalDomain`, `isCompact_fundamentalDomain`, `exists_add_mem_fundamentalDomain`, `exists_hasSum_radix`, `exists_tsum_radix` |
| Section 5 (Dual radix representations, lines 370–429) | `Papers/arxiv_2207_00355/DualRadix.lean` | Proposition 5.1 (`Dual.isCompact_fundamentalDomain_canonicalDigitSet`, `Dual.isCompact_fundamentalDomain_gaussianSubringCanonicalDigitSet`), Theorem 5.1 (`Dual.exists_radix_canonicalDigitSet`, `Dual.exists_radix_gaussianSubringCanonicalDigitSet`), `Dual.exists_radix_neg_two_add_eps` |
| Section 2 & §2.1 (Hyperbolic numbers, lines 98–133, & §5 topology) | `Papers/arxiv_2207_00355/HyperbolicAlgebra.lean` | Spectral coordinates `Hyperbolic.pi1RingHom` / `pi2RingHom`, idempotent basis, Archimedean $f$-algebra (`Hyperbolic.instIsFAlgebraReal`), `Hyperbolic.hyperbolicNorm`, `Hyperbolic.RieszSplitComplex` |
| Section 2.1 & §5 bounds (Hyperbolic integers, lines 133–157) | `Papers/arxiv_2207_00355/HyperbolicIntegers.lean` | `Hyperbolic.hyperbolicInts`, quadratic identity, Euclidean division (`Hyperbolic.existsUnique_div_mod_hyperbolicInts`), quotient size (`Hyperbolic.card_quotient_span_singleton`), `Hyperbolic.hyperbolicGaussianSubring`, `Hyperbolic.gaussInHyperbolicInts` |
| Section 3.1 (Hyperbolic number systems in $\mathcal{Z}_h$, lines 187–319) | `Papers/arxiv_2207_00355/HyperbolicNumberSystem.lean` | `Hyperbolic.hyperbolicDigitSet`, `Hyperbolic.canonicalDigitSet`, Theorem 3.1 (`Hyperbolic.isNumberSystem_hyperbolicDigitSet_iff`), Theorem 3.2 counterexamples (`Hyperbolic.not_source_th2h`) & sharp iff (`Hyperbolic.isNumberSystem_canonicalDigitSet_iff`) |
| Section 3 line 319 & §3.2 (Hyperbolic canonical systems in $\mathcal{G}_{\mathbb{D}}$, lines 319–341) | `Papers/arxiv_2207_00355/HyperbolicCanonicalSystem.lean` | `Hyperbolic.gaussCanonicalDigitSet`, `Hyperbolic.gaussianSubringCanonicalDigitSet`, Theorem 3.3 counterexamples (`Hyperbolic.not_source_th3h`) & sharp iff (`Hyperbolic.isNumberSystem_gaussCanonicalDigitSet_iff`, `Hyperbolic.isNumberSystem_gaussianSubringCanonicalDigitSet_iff`) |
| Section 2.1 line 124 & Section 5 (Hyperbolic radix representations, lines 370–429) | `Papers/arxiv_2207_00355/HyperbolicRadix.lean` | Planar-cone characterization of $\mathbb{D}^+$, Proposition 5.1 (`IsCompact` on $\mathbb{D}$), Theorem 5.1 full radix expansions over $\mathcal{Z}_h$ and $\mathcal{G}_{\mathbb{D}}$, concrete end-to-end benchmarks |
| Umbrella re-export | `Papers/arxiv_2207_00355.lean` | Public entry point re-exporting all 11 submodules |
