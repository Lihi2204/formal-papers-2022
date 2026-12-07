# Formalization of `arXiv:2210.14311v3`: *Composite Ramsey theorems via trees*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matt Bowen, *Composite Ramsey theorems via trees* (`arXiv:2210.14311v3`,
published in *Discrete Analysis* 2026:4, DOI `10.19086/da.165253`), compiled from
`main_formatted.tex` and exported under [`Papers/arxiv_2210_14311/`](Papers/arxiv_2210_14311/)
inside `namespace Papers.arxiv_2210_14311`.

## Formalization Notes

Statement adjustments and convention clarifications observed in Matt Bowen, *Composite Ramsey
theorems via trees* (`arXiv:2210.14311v3`; published in *Discrete Analysis* 2026:4, DOI
`10.19086/da.165253`; packaged source `main_formatted.tex`), together with the repaired
statements formalized in `Papers.arxiv_2210_14311` and verified counterexample theorems
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Zero-Constant Polynomial Condition in Theorem 1.2 (`thm:main`)

- **Packaged source statement** (`main_formatted.tex`, Theorem 1.2): Point (2) of Theorem 1.2
  states that if $\mathcal{B} \in \mathbb{T}$, then for *any* finite set $P$ of integral
  polynomials and $m \in \mathbb{N}$, the composite family
  $\{\{a, ab, a + p(b) : a \in A, b \in B, p \in P\} : A \in \binom{\mathbb{N}}{m}, B \in \mathcal{B}\}$
  belongs to $\mathbb{T}$, and the corresponding infinite-$A$ family is Ramsey.
- **Note**: The hypothesis $p(0) = 0$ is omitted. For general integral polynomials with nonzero
  constant term $p(0) \neq 0$ (e.g., $p(x) = 1$), the polynomial van der Waerden theorem
  (Theorem 2.4, `pvd`) does not apply, and the claimed composite family need not be Ramsey even
  at the base level.
- **Formal counterexample** (`Papers.arxiv_2210_14311.not_thmMain_literal_const_one`, in
  `Papers/arxiv_2210_14311/Main.lean`): Takes $m = 1$, $P = \{1\}$, the trivial $1$-variable
  linear Rado system, and the parity $2$-coloring $c(n) = n \bmod 2$ on $\mathbb{N}^+$; no
  monochromatic triple $\{x, x a, x + 1\}$ can exist since $c(x + 1) \neq c(x)$.
- **Formalization**: Integral polynomials in point (2) are modeled by
  `Papers.arxiv_2210_14311.IntZeroPoly` (`{p : Polynomial ℤ // p.eval 0 = 0}` in
  `Papers/arxiv_2210_14311/Defs.lean`), used in `composeNatFamily`, `InTreeClass`, and
  `thmMain`. Every application in the paper ($n \mapsto 0$, $n \mapsto n$, and $n \mapsto i n$)
  satisfies $p(0) = 0$.

### 2. Additive Thickness in $\mathbb{P}_n$ (Definition 2.2)

- **Packaged source statement** (`main_formatted.tex`, Definition 2.2): Defines $S \subseteq
  \mathbb{P}_n$ as syndetic if $\mathbb{P}_n \subseteq S - F$ for some finite $F \subset
  \mathbb{P}_n$, $T \subseteq \mathbb{P}_n$ as thick if for every finite $F$ there exists
  $t \in T$ with $t + F \subset T$ (additive), and $A \subseteq \mathbb{P}_n$ as piecewise
  syndetic if $S \cap T \subseteq A$ for some syndetic $S$ and thick $T$.
- **Note**: An earlier preprint version (`arXiv:2210.14311v3`) printed multiplicative thickness
  ($t F \subset T$), which breaks both Lemma 2.3 (`lemma tech`, finite-partition regularity)
  and Theorem 2.4 (`pvd`, piecewise-syndetic polynomial van der Waerden under additive shifts
  $A - p(d)$). The packaged Discrete Analysis manuscript (`main_formatted.tex`) already uses
  additive thickness $t + F \subset T$.
- **Formal witnesses** (in `Papers/arxiv_2210_14311/Main.lean`):
  - `Papers.arxiv_2210_14311.exists_empty_isLiteralMixedPiecewiseSyndetic`: under the mixed
    predicate `IsLiteralMixedPiecewiseSyndetic` (additive syndeticity + multiplicative thickness),
    $\emptyset \subseteq \mathbb{P}_0$ is piecewise syndetic (witnessed by the odd positive
    integers and the even positive integers), contradicting infinitude and Lemma 2.3.
  - `Papers.arxiv_2210_14311.exists_mulThick_poly_shift_finite`: the set
    $T = \bigcup_{m \ge 1} \{(m!)^2 j : 1 \le j \le m\} \subseteq \mathbb{P}_0$ is infinite and
    multiplicatively thick (hence mixed piecewise syndetic via $S = \mathbb{P}_0$), yet
    $T \cap (T - d)$ is finite for every $d \in \mathbb{P}_0$, refuting Theorem 2.4 under
    multiplicative thickness.
- **Formalization**: Piecewise syndeticity on $\mathbb{P}_n$ is formalized inside the ambient
  additive commutative group `PolyAmbient n` using additive thickness (`Set.IsAddThickSet`),
  additive syndeticity (`Set.IsAddSyndeticSet`), and additive piecewise syndeticity
  (`Set.IsAddPiecewiseSyndeticSet`). Note that `PolySpace n` itself is proved additively thick
  in `PolyAmbient n` (`isAddThickSet_isPosPoly` in `Papers/arxiv_2210_14311/PolyEval.lean`),
  so the additive notions coincide on $\mathbb{P}_n$ and support Lemma 2.3 and Theorem 2.4.

### 3. Algebraic Closure of the Polynomial Spaces $\mathbb{P}_{n+1}$ (Definition 2.1)

- **Packaged source statement** (`main_formatted.tex`, Definition 2.1): Defines $\mathbb{P}_0 =
  \mathbb{N}$ and $\mathbb{P}_{n+1}$ as formal expressions
  $\sum_{j=1}^k \frac{a_j}{b_j} x_{n+1}^j$ with $k \in \mathbb{N}$ and
  $a_j, b_j \in \bigcup_{0 \le i \le n} \mathbb{P}_i$ ($b_j \neq 0$), and notes
  $\mathbb{P}_1 = x \mathbb{Q}_+[x]$ together with the $0$-polynomial $n \mapsto 0$.
- **Note**: Literally forbidding zero intermediate terms and restricting each coefficient
  to a single ratio $a_j / b_j$ from $\bigcup_{0 \le i \le n} \mathbb{P}_i$ does not close under
  polynomial multiplication (cross terms add fractions with distinct denominators) or zero
  coefficients (even for $x^2 \in \mathbb{P}_1$, or the constant-zero polynomial $0 \cdot x$
  used in the discussion of Proposition 3.1).
- **Formalization**: `Papers.arxiv_2210_14311.PolySpace (n + 1)` (in
  `Papers/arxiv_2210_14311/PolySpace.lean`) consists of nonzero zero-constant polynomials in
  `PolyAmbient (n + 1)` whose coefficients are either `0` or belong to the positive rational
  function semifield `IsPosFrac` (quotients $a / b$ of nonzero nonnegative-coefficient
  multivariable polynomials in `posPolySubmonoid n`). For $n = 0$, this matches nonzero
  zero-constant polynomials in $x \mathbb{Q}_{\ge 0}[x]$; the explicit `n ↦ 0` shift in
  Theorem 1.2 / Proposition 3.1 is handled inside `PolyAmbient`, while `evalIntAmbient` permits
  any `IntZeroPoly` (including `0`) in `thmMain`.

### 4. Section 3 Propositions and Claims (Proposition 3.1, Claim 3.2, Proposition 3.3, Claim 3.5)

- **Packaged source statements** (`main_formatted.tex`, Section 3):
  - **Proposition 3.1 (`geom2`)**: States the 7-tuple $\{a, ab, ac, abc, a + b, a + c, a + bc\}$.
    Our `geom2` and `claim_geo_simple` (`Papers/arxiv_2210_14311/Concrete.lean`) strictly
    generalize this to the 8-tuple $\{a, ab, ac, abc, a + b, a + c, a + bc, a + b + c\}$ by
    including pairwise-sum shifts $b_0(d_0) + c_0(d_0)$ and
    $b_0(d_0) b_1(d_1) + c_0(d_0) c_1(d_1)$ alongside single shifts from $P_0(d_0)$ and
    $P_0(d_0) P_1(d_1)$.
  - **Proposition 3.3 (`iterated 2`) and Claim 3.5 (`tree iterated 2`)**: In Proposition 3.3,
    $b_0 + c_0$ and $b_0 c_0$ are evaluated at $d_0$ and $b_1, c_1, b_1 + \frac{c_1}{b_0(d_0) +
    c_0(d_0)}$ are evaluated at $d_1$, requiring evaluation consistency on the constituent
    polynomials $b_0, c_0, b_1, c_1, \frac{c_1}{b_0(d_0) + c_0(d_0)}$.
- **Formalization**: Formalized in `claim_geo_simple`, `geom2`, `claim_tree_iterated_2`, and
  `iterated_2` (`Papers/arxiv_2210_14311/Concrete.lean`) with the `i ≤ j ≤ k` product indices,
  pairwise sum shifts, and witness evaluation identities on the constituent terms.

### 5. Section 4 Color-Focusing Trees and Evaluation Closure (Claims 4.2, 4.4, 4.6 and Propositions 4.3, 4.5)

- **Claim 4.2 (`geo`)**: Item (2) in `main_formatted.tex` prints the coloring exponent
  $R^{|P_{i+1}|\cdot\dots\cdot|P_R|+1}$, which simplifies the full multi-depth descendant-query
  count across depths $i < k \le R$; formalized in `claim_geo` via the exact finite
  descendant-query type `SubtreeQuery R P_fin r`.
- **Proposition 4.3 (`linear proof`) / Claim 4.4 (`arith claim`)**: In `main_formatted.tex`,
  Proposition 4.3 defines $b = \prod_{k=i+1}^{j-1} b_k(d_k) \in \mathbb{P}_n$ and writes
  $B = b B_j(d_j)$ (evaluating $B_j \subset \mathbb{P}_{n+1}$ at $d_j$ before scaling by $b$ in
  $\mathbb{P}_n$); formalized explicitly in `linear_proof_ambient` and `linear_proof`
  (`Papers/arxiv_2210_14311/GeneralGeoLinear.lean`).
- **Proposition 4.5 (`prop iterated full`) and Claim 4.6 (`iterated full`)**:
  - Proposition 4.5 implicitly requires level-polymorphic evaluation closure of $\mathcal{B}$ to
    transport $B_r \in \mathcal{B}_{n+1}$ to $\mathcal{B}_n$ (formalized explicitly via
    `IsEvalClosedFamily ℬ`, and proved for all `InTreeTower` families in
    `InTreeTower.isEvalClosedFamily`), and assumes $0 \in P$ (captured by the explicit
    monochromatic $X$ conclusion).
  - Claim 4.6 item (2) in `main_formatted.tex` prints $\prod_{i \le j \le k < r} P_j(d_j)$ for
    the denominator index (whereas the intended prefix-product denominators are contiguous
    suffixes $\prod_{a \le j < r} \mathrm{ev}_j(q_j)$ for $0 \le a < r$, modeled by
    `iterDenomSet P_fin ev r`), and lifts $P' \subset \mathbb{P}_{n+1}$ to $\mathbb{P}_{n+2}$
    explicitly via `iterShiftPolySet`.
  - Formalized uniformly over $\mathbb{P}_n$ in `propIterBaseFamily`, `claim_iterated_full`,
    `prop_iterated_full_ambient`, and `prop_iterated_full`
    (`Papers/arxiv_2210_14311/IteratedAmbient.lean`,
    `Papers/arxiv_2210_14311/GeneralIterated.lean`).

### 6. Non-Identity Condition for Geometric Rado Families (Section 1)

- **Packaged source statement** (`main_formatted.tex`, Section 1, lines 109–110): Introduces
  geometric Rado families by mapping linear Rado configurations via $n \mapsto 2^n \in
  \mathbb{N}_{\ge 2}$ (e.g., $\{\{2^x, 2^y, 2^z\} : x + y = z\}$) alongside the multiplicative
  shorthand $\{\{x, y, z\} : x y = z\}$.
- **Clarification**: Over $\mathbb{N}^+$, the literal multiplicative equation
  $\prod_j x_j^{a_{i,j}} = 1$ admits the trivial multiplicative-identity solution $x_j = 1$,
  yielding the degenerate singleton $\{1\}$ in every geometric Rado family (whereas linear Rado
  families exclude $0 \notin \mathbb{N}^+$).
- **Formalization**: `RadoSystem.geomNatSet` requires $1 < x_j$ for every coordinate, and
  `RadoSystem.geomTuplePred` / `RadoSystem.geomPolySet` (`Papers/arxiv_2210_14311/Defs.lean`)
  require `ambientToFrac n (t j).1 ≠ 1` (automatic at levels $n \ge 1$, and equivalent to
  $1 < \text{polySpaceZeroEquiv}^{-1}(t_j)$ at level $n = 0$). Consistently,
  `IsGeomRamseySystem.eval_mem`, `IsEvalClosedFamily`, and `geomPolySet_eval_mem` carry the
  avoidance guard `ambientToFrac n (f w).1 ≠ 1`, discharged via `pvd_ambient_ne_one`. Verified by
  `not_singleton_one_mem_geomNatSet` and `not_singleton_one_mem_geomPolySet_zero` in
  `Papers/arxiv_2210_14311/Main.lean`.

## Source & Attribution

- **Title**: *Composite Ramsey theorems via trees*
- **Author(s)**: Matt Bowen
- **Copyright**: Copyright © 2026 Matt Bowen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14311 (`arXiv:2210.14311v3`); DOI: https://doi.org/10.19086/da.165253; Discrete Analysis 2026:4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, claims, lemmas, propositions, theorems, and
  corollaries from Sections 1–4 of the paper, together with the four open problems from Sections 1
  and 5 (stated as explicit `Prop` definitions), verified non-vacuity checks, and counterexample
  theorems for the statement adjustments documented in [Formalization Notes](#formalization-notes).
- **Number-system convention**: Throughout the paper, $\mathbb{N} = \{1, 2, 3, \dots\}$ denotes
  the positive integers; this formalization uniformly models $\mathbb{N}$ by Lean's `ℕ+`
  (`PNat`) and identifies it with level `0` of the polynomial hierarchy via
  `polySpaceZeroEquiv : ℕ+ ≃ PolySpace 0`.
- **Statement repairs**: Minor local omissions and index/closure discrepancies in the source text
  (most notably $p(0) = 0$ on integral polynomials in Theorem 1.2, `SubtreeQuery` in Claim 4.2,
  and contiguous prefix-product denominators in Claim 4.6) are amended in the main statements and
  accompanied by compiling counterexample theorems in [Formalization Notes](#formalization-notes).

## Shared Upstream Foundations

- **Rado's theorem**: `Matrix.IsPartitionRegular.of_satisfiesColumnsCondition`,
  `Matrix.IsPartitionRegular.exists_mono_pow_eq_commMonoid`, and
  `Matrix.IsPartitionRegular.exists_mono_mulVec_eq_zero` from
  `PaperLib.Combinatorics.Ramsey.RadoTheorem`.
- **Piecewise syndeticity & polynomial van der Waerden**: `Set.IsAddThickSet`,
  `Set.IsAddSyndeticSet`, `Set.IsAddPiecewiseSyndeticSet`, and
  `Set.IsAddPiecewiseSyndeticSet.exists_poly_shift_isAddPiecewiseSyndeticSet` from
  `PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet`,
  `PaperLib.Combinatorics.CentralSet.Basic`, and
  `PaperLib.Combinatorics.Ramsey.PolyPiecewiseSyndetic`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2210_14311/`](Papers/arxiv_2210_14311/) | Ten-module standalone formalization library (`globs = ["Papers.arxiv_2210_14311.+"]`) |
| [`PolySpace.lean`](Papers/arxiv_2210_14311/PolySpace.lean) | Positive-denominator semifields `IsPosDenom`/`IsPosFrac`, ambient groups `PolyAmbient n`, and polynomial spaces `PolySpace n` ($\mathbb{P}_n$) |
| [`PolyEval.lean`](Papers/arxiv_2210_14311/PolyEval.lean) | Additive thickness of `PolySpace n`, evaluation `evalFrac`, composition `compAmbient`, variable lifting `liftPoly`, denominator clearing, and `LevelTree` |
| [`Defs.lean`](Papers/arxiv_2210_14311/Defs.lean) | Ramsey predicates, Tychonoff compactness, `lemma_tech`, `pvd`, `RadoSystem`, `IsGeomRamseySystem`, `IsLinearRamseySystem`, `InTreeTower`, `InTreeClass` |
| [`TreeTools.lean`](Papers/arxiv_2210_14311/TreeTools.lean) | Unit-free interval products `intervalProd`, lower-level scaling/division, `IsAmbientCompositeRamsey`, `IsEvalClosedFamily`, and `iterDenomSet`/`iterShiftPolySet` |
| [`IteratedTree.lean`](Papers/arxiv_2210_14311/IteratedTree.lean) | Shared forward color-focusing tree builder `buildFocusingTree`, prefix products, and tree-extension helpers |
| [`IteratedAmbient.lean`](Papers/arxiv_2210_14311/IteratedAmbient.lean) | Ambient iterated composite Ramsey preservation (`prop_iterated_full_ambient`) |
| [`GeneralGeoLinear.lean`](Papers/arxiv_2210_14311/GeneralGeoLinear.lean) | Section 4 geometric and linear tree-focusing theorems (`claim_geo`, `geo_proof`, `claim_linear`, `linear_proof`) |
| [`GeneralIterated.lean`](Papers/arxiv_2210_14311/GeneralIterated.lean) | Section 4 iterated focusing tree and composite Ramsey theorem (`propIterBaseFamily`, `claim_iterated_full`, `prop_iterated_full`) |
| [`Concrete.lean`](Papers/arxiv_2210_14311/Concrete.lean) | Section 3 two-color proofs (`claim_geo_simple`, `geom2`, `mor`, `claim_tree_iterated_2`, `iterated_2`) |
| [`Main.lean`](Papers/arxiv_2210_14311/Main.lean) | Theorem 1.2 (`thmMain`), Corollaries 1.3–1.5 (`corKmrr`, `corExampleStar`, `corIterated`, `corArithGeom`), open questions, formalization notes witnesses, non-vacuity |

## Source Correspondence

| Source Reference (`main_formatted.tex`) | Lean Declaration(s) in `Papers.arxiv_2210_14311` | Notes |
|:--- |:--- |:--- |
| Def 1.1 (Section 1) | `IsNatRamsey`, `IsRamseyOn` (`Defs.lean`) | Ramsey families over `ℕ+` |
| Thm 1.2 (`thm:main`) | `InTreeClass`, `thmMain`, `thmMain_infinite_step` (`Defs.lean`, `Main.lean`) | Repaired with `IntZeroPoly` ($p(0)=0$); literal counterexample `not_thmMain_literal_const_one` |
| Cor 1.3 (`cor:kmrr`) | `vdwRadoSystem`, `corKmrr` (`Main.lean`) | Infinite `A` and `m`-element `B` with `(A + B) ∪ (A * B)` monochromatic |
| Eq. `(*)` (Section 1) | `corExampleStar` (`Main.lean`) | Infinite `A` and `m`-element `B, C` |
| Cor 1.4 (`cor iterated`) | `rightAssocEval`, `corIterated` (`Main.lean`) | Arbitrarily long right-associated `+`/`*` expressions on `m`-element sets |
| Cor 1.5 (Section 1) | `geomProgRadoSystem`, `corArithGeom` (`Main.lean`) | Common arithmetic/geometric extension `{x + i*y, x*y, z*x*y^i : i ≤ k}` |
| Question 1 (`double vdw`) | `DoubleVanDerWaerdenQuestion` (`Main.lean`) | Open problem (`Prop` definition) |
| §2.1 Trees | `LevelTree`, `LevelTree.level`, `LevelTree.snoc` (`PolyEval.lean`) | Finite-level product trees |
| §2.2 Def 2.1 Poly spaces | `PolyAmbient`, `IsPosPoly`, `PolySpace`, `evalFrac`, `compAmbient` (`PolySpace.lean`, `PolyEval.lean`) | Algebraic closure under `+`, `*`, positive scaling (`## Formalization Notes` §3) |
| §2.2 Def 2.2 Size & $x_n \mathbb{P}_n$ | `isAddThickSet_isPosPoly`, `not_isAddPiecewiseSyndeticSet_varX_mul` (`PolyEval.lean`, `Defs.lean`) | Additive thickness; mixed counterexamples in `Main.lean` |
| Lemma 2.3 (`lemma tech`) | `lemma_tech` (`Defs.lean`) | Finite partition regularity of additive piecewise syndeticity |
| Thm 2.4 (`pvd`) | `pvd_ambient`, `pvd` (`Defs.lean`) | Rational-coefficient polynomial van der Waerden on `PolySpace n` |
| Def 2.5 (`def ramsey`) | `IsPolyRamsey`, `IsLinearRamseySystem`, `IsGeomRamseySystem` (`Defs.lean`) | $\mathbb{P}_n$-Ramsey and linear/geometric Ramsey systems |
| Prop 3.1 & Claim 3.2 (`geom2`, `geo simple claim`) | `claim_geo_simple`, `geom2` (`Concrete.lean`) | Depth-2 Schur tree (`## Formalization Notes` §4) |
| Prop 3.3 & Claim 3.5 (`iterated 2`, `tree iterated 2`) | `claim_tree_iterated_2`, `iterated_2` (`Concrete.lean`) | Depth-2 iterated tree (`## Formalization Notes` §4) |
| Thm 3.4 (`mor`) | `divNatPoly1`, `mor` (`Concrete.lean`) | Deduced from `geo_proof` |
| Prop 4.1 & Claim 4.2 (`geo proof`, `geo`) | `claim_geo`, `geo_proof_ambient`, `geo_proof` (`GeneralGeoLinear.lean`) | General geometric composite Ramsey theorem |
| Prop 4.3 & Claim 4.4 (`linear proof`, `arith claim`) | `claim_linear`, `linear_proof_ambient`, `linear_proof` (`GeneralGeoLinear.lean`) | General linear composite Ramsey theorem |
| Prop 4.5 & Claim 4.6 (`prop iterated full`, `iterated full`) | `IsEvalClosedFamily`, `prop_iterated_full_ambient`, `propIterBaseFamily`, `claim_iterated_full`, `prop_iterated_full` (`TreeTools.lean`, `IteratedTree.lean`, `IteratedAmbient.lean`, `GeneralIterated.lean`) | General iterated composite Ramsey theorem and focusing tree (`## Formalization Notes` §5) |
| §5 Open Questions | `RationalsFSFPQuestion`, `RationalsShiftFSFPQuestion`, `BalancedBracketingQuestion` (`Main.lean`) | Open problems (`Prop` definitions) |
