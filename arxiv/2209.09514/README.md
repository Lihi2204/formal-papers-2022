# On the Dimension of Non-Abelian Tensor Square of Lie Superalgebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rudra Narayan Padhan, Ibrahem Yakzan Hasan, and Sushree Sangeeta Pradhan,
*On the dimension of non-abelian tensor square of Lie superalgebras* (`arXiv:2209.09514v1`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing
`main.tex` (`arXiv:2209.09514v1`, Padhan, Hasan, and Pradhan,
*On the dimension of non-abelian tensor square of Lie superalgebras*), together with their sharp
repairs and compiling Lean 4 counterexamples.

### 1. Omitted Algebraic Closure Hypothesis in Theorem 2.1

- **Source location**: `main.tex` (`arXiv:2209.09514v1`),
  Section 2, line 123 (standing assumption: `char(𝔽) ≠ 2, 3`) and Theorem 2.1 (`\label{th3.4}`,
  lines 158–172).
- **Note**: Theorem 2.1 states over an arbitrary field `𝔽` of characteristic
  different from `2, 3` that every finite-dimensional even-center Heisenberg Lie superalgebra is
  isomorphic to the unit-weight model `H(m, n)` (`[y_j, y_j] = z` for all `j = 1, ..., n`). Over
  a general field `F` of characteristic `≠ 2`, diagonalizing the nondegenerate symmetric bilinear
  form `[·, ·] : L_1 × L_1 → Z(L) ≃ F` yields diagonal models `H_c(m, n)` (`[y_j, y_j] = c_j z`)
  with nonzero weights `c : Fin n → Fˣ`, which normalize to `H(m, n)` when square roots exist in
  `F` (in particular, when `F` is algebraically closed).
- **Compiling counterexample**: Over `ℝ`, the `(1 | 2)`-dimensional split form
  `RealSplitEvenHeisenberg` (`H_{(1, -1)}(0, 2)`, where `[y_0, y_0] = z` and `[y_1, y_1] = -z`)
  is a finite-dimensional even-center Heisenberg Lie superalgebra
  (`Papers.arxiv_2209_09514.isEvenHeisenberg_realSplitEvenHeisenberg`), yet it admits no Lie
  superalgebra isomorphism onto `EvenHeisenberg ℝ 0 2` (`H(0, 2)`, whose symmetric form on `L_1`
  is positive definite):
  - `Papers.arxiv_2209_09514.not_nonempty_equiv_realSplitEvenHeisenberg_evenHeisenberg` in
    [HeisenbergClassification.lean](Papers/arxiv_2209_09514/HeisenbergClassification.lean).
- **Repair formalized**:
  - Over any field `F` with `[NeZero (2 : F)]`, every finite-dimensional even-center Heisenberg
    Lie superalgebra is isomorphic to `DiagEvenHeisenberg F m n c` (`H_c(m, n)`) for some
    `1 ≤ m + n` and `c : Fin n → Fˣ` (`Papers.arxiv_2209_09514.classify_isEvenHeisenberg_diag` in
    [HeisenbergClassification.lean](Papers/arxiv_2209_09514/HeisenbergClassification.lean)).
  - Over any algebraically closed field `F` with `[NeZero (2 : F)]`, every finite-dimensional
    even-center Heisenberg Lie superalgebra is isomorphic to `EvenHeisenberg F m n` (`H(m, n)`)
    (`Papers.arxiv_2209_09514.classify_isEvenHeisenberg_algClosed` in
    [HeisenbergClassification.lean](Papers/arxiv_2209_09514/HeisenbergClassification.lean)).
  - Moreover, all tensor-square computations in Proposition 4.4 (`m + n ≥ 2`, `(1, 0)`, and
    `(0, 1)` when `(3 : F) ≠ 0`) and Main Theorem 4.6 hold uniformly for `DiagEvenHeisenberg F m n c`
    over any field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, without requiring algebraic closure
    ([HeisenbergTensor.lean](Papers/arxiv_2209_09514/HeisenbergTensor.lean), [MainResults.lean](Papers/arxiv_2209_09514/MainResults.lean)).

### 2. Ungraded Quadratic Maps vs. Koszul-Symmetric Superquadratic Pairs (Definition 3.9 & Proposition 3.10)

- **Source location**: `main.tex` (`arXiv:2209.09514v1`),
  Section 3, Definition 3.9 (lines 409–416) and Proposition 3.10 (lines 423–426).
- **Note**: Definition 3.9 defines an ungraded quadratic map `φ : M → N` on the
  entire superspace `M` whose polarization `b_φ(m, m') = φ(m + m') - φ(m) - φ(m')` is symmetric
  (`b_φ(m, m') = b_φ(m', m)`). Proposition 3.10 then refers to the universal pair
  `γ_M = (γ_0, b_γ)` — with `γ_0 : M_0 → Γ(M)` (typeset `Γ(M_0)` in line 424) and
  `b_γ : M × M → Γ(M)` — as a quadratic map. Because `b_γ` satisfies Koszul graded symmetry
  `b_γ(x, y) = (-1)^{|x||y|} b_γ(y, x)` (relation (3.3), line 351), `b_γ` is skew-symmetric rather
  than symmetric on odd elements and cannot be realized as the polarization of any ungraded map
  `φ : M → Γ(M)` once `M_1` has rank at least `2` and `2` is invertible.
- **Compiling counterexample**: On the `(0 | 2)`-dimensional purely odd superspace
  `oddPlaneGrading R` over any nontrivial commutative ring `R` with `Invertible (2 : R)`,
  `bGamma (oddPlaneGrading R) e_0 e_1 ≠ bGamma (oddPlaneGrading R) e_1 e_0`
  (`Papers.arxiv_2209_09514.bGamma_oddPlaneGrading_ne_comm`) and no map `φ : (R × R) → Gamma ...`
  satisfies `φ(x + y) - φ(x) - φ(y) = bGamma (oddPlaneGrading R) x y` for all `x, y`
  (`Papers.arxiv_2209_09514.not_exists_ungraded_quadratic_bGamma_oddPlaneGrading` in
  [QuadraticFunctorBasis.lean](Papers/arxiv_2209_09514/QuadraticFunctorBasis.lean)).
- **Repair formalized**:
  - `gammaZero ℳ : ↥(ℳ 0) → Gamma ℳ` is an ungraded quadratic map in the sense of Definition 3.9
    (`Papers.arxiv_2209_09514.isQuadraticMap_gammaZero` in
    [QuadraticFunctor.lean](Papers/arxiv_2209_09514/QuadraticFunctor.lean)).
  - The full universal property of `Γ(M)` is formulated via the graded predicate
    `IsSuperQuadraticPair` (`Papers.arxiv_2209_09514.isSuperQuadraticPair_gamma` and
    `Papers.arxiv_2209_09514.gammaLift` in [QuadraticFunctor.lean](Papers/arxiv_2209_09514/QuadraticFunctor.lean)).

### 3. Formalization Notes on Standing Hypotheses and Arithmetic Bounds

- **Characteristic `≠ 2, 3` sharpness**: Section 2 (line 123) assumes `char(𝔽) ≠ 2, 3` throughout
  the paper. Our Lean statements record `(h2 : (2 : F) ≠ 0)` and `(h3 : (3 : F) ≠ 0)` explicitly
  where used, accompanied by positive-characteristic sharpness witnesses showing that the unit-rank
  tensor-square formulas change in characteristics `2` and `3`:
  - Over `ZMod 3`, `H(0, 1) ⊗ H(0, 1) ≃ A(1 | 1)` has dimension `2` rather than `1`
    (`Papers.arxiv_2209_09514.evenHeisenbergZeroOneTensorSquare_zmod3` in
    [HeisenbergTensor.lean](Papers/arxiv_2209_09514/HeisenbergTensor.lean),
    `Papers.arxiv_2209_09514.mainTheorem_char_three_witness` in
    [MainResults.lean](Papers/arxiv_2209_09514/MainResults.lean)).
  - Over `ZMod 2`, `H_1 ⊗ H_1 ≃ A(3 | 3)` has dimension `6` rather than `5`
    (`Papers.arxiv_2209_09514.oddHeisenbergOneTensorSquare_zmod2` in
    [OddHeisenbergTensor.lean](Papers/arxiv_2209_09514/OddHeisenbergTensor.lean)).
- **Natural-number subtraction guard in Main Theorem 4.6**: In the equality characterization for
  `r = 1, s = 0` (`L ≃ H(1, 0) × A(k - 3 | l)`), the explicit guard `3 ≤ k` is included so that
  `k - 3 : ℕ` reflects the exact even dimension `k = 3 + (k - 3)`
  (`Papers.arxiv_2209_09514.finrank_nonabelianTensorSquare_eq_iff_of_derived_even_one` in
  [MainResults.lean](Papers/arxiv_2209_09514/MainResults.lean)).

## Source & Attribution

- **Title**: *On the dimension of non-abelian tensor square of Lie superalgebras*
- **Author(s)**: Rudra Narayan Padhan, Ibrahem Yakzan Hasan, Sushree Sangeeta Pradhan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2209.09514 (`arXiv:2209.09514v1`); arXiv math.RA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, auxiliary propositions, classifications, tensor-square
computations, and main results of `main.tex` (`arXiv:2209.09514v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Superspaces, Nilpotent Lie Superalgebras, and Abelian Models (Section 2)**:
   `ZMod 2`-graded vector spaces and Lie superalgebras (`LieSuperalgebra R ℒ`), superdimension
   `(m | n)` (`HasSuperdim`), graded ideals, quotients, abelianization `M^{ab} = M / [M, M]`,
   lower central series, nilpotency structure theorems (`exists_one_dim_central_derived_ideal`,
   `derivedSubmodule_ne_top_of_isNilpotent`), and canonical abelian models `A(m | n)`.
2. **Classification and Schur Multipliers of Heisenberg Lie Superalgebras (Theorems 2.1 & 2.2)**:
   Normal forms for nondegenerate alternating and symmetric bilinear forms (`BilinearForms.lean`),
   classification of finite-dimensional even-center Heisenberg Lie superalgebras into diagonal
   models `H_c(m, n)` over fields of characteristic `≠ 2` and into `H(m, n)` over algebraically
   closed fields of characteristic `≠ 2` (`classify_isEvenHeisenberg_diag`,
   `classify_isEvenHeisenberg_algClosed`), classification of odd-center Heisenberg Lie superalgebras
   into `H_m` (`classify_isOddHeisenberg`), direct-product splitting of nilpotent Lie superalgebras
   with `1`-dimensional derived subalgebra (`nilpotent_derived_one_prod_splitting`), and the exact
   Schur multiplier superdimension formulas for `H(m, n)` and `H_m` (`MainResults.lean`).
3. **Non-Abelian Tensor Products, Exterior Squares, and Whitehead's Quadratic Superfunctor
   (Section 3)**:
   Lie superalgebra actions, semidirect products `M ⋊ P`, crossed modules, compatible mutual
   actions, Lie superpairings, universal non-abelian tensor products `M ⊗ N` (`NonabelianTensor`),
   central-derived exact sequences `N ⊗ L → L ⊗ L → (L/N) ⊗ (L/N) → 0` (Proposition 3.1),
   trivial-action tensor product isomorphisms `M ⊗ N ≃ M^{ab} ⊗_{mod} N^{ab}` (Proposition 3.2),
   direct-product decompositions (Proposition 3.3), the central graded square ideal `M □ M`
   (Lemma 3.4), exterior squares `M ∧ M` (Definition 3.5), Whitehead's universal quadratic
   superfunctor `Γ(M)` with ordered homogeneous bases and injectivity into `M ⊗_R M`
   (Definition 3.6, Propositions 3.8, 3.10, 3.11), and the exact sequences linking `Γ(M^{ab})`,
   `M ⊗ M`, and `M ∧ M` (Propositions 3.7, 3.12, Corollary 3.13).
4. **Main Results on Tensor Squares of Nilpotent Lie Superalgebras (Section 4)**:
   Square submodule decompositions (Lemmas 4.1 & 4.2, Corollary 4.3), explicit non-abelian tensor
   square computations for `H_c(m, n)` / `H(m, n)` and `H_m` across all parameter regimes
   (Propositions 4.4 & 4.5), and **Main Theorem 4.6**: for any `(k | l)`-dimensional non-abelian
   nilpotent Lie superalgebra `L` over a field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0` whose
   derived subalgebra `[L, L]` has superdimension `(r | s)`,
   $$\dim (L \otimes L) \leq (k + l - (r + s))(k + l - 1) + 2,$$
   with equality for `(r, s) = (1, 0)` if and only if `3 ≤ k` and
   `L ≃ H(1, 0) × A(k - 3 | l)` (`finrank_nonabelianTensorSquare_le_of_isNilpotent`,
   `finrank_nonabelianTensorSquare_eq_iff_of_derived_even_one`).

Two minor statement discrepancies in `arXiv:2209.09514v1` (omitted algebraic closure in the
unit-weight normalization `H(m, n)` of Theorem 2.1, and ungraded vs. Koszul-graded quadratic map
terminology in Definition 3.9 / Proposition 3.10) are documented with compiling counterexamples in
`## Formalization Notes`.

## Module Map

- [Papers/arxiv_2209_09514.lean](Papers/arxiv_2209_09514/): Root umbrella importing all modules below.
- [Basic.lean](Papers/arxiv_2209_09514/Basic.lean): Superspaces, superdimension, Lie superalgebra morphisms, ideals,
  quotients, nilpotency structure lemmas, and abelian models `A(m | n)`.
- [QuadraticFunctor.lean](Papers/arxiv_2209_09514/QuadraticFunctor.lean): Whitehead's universal quadratic superfunctor
  `Γ(M)`, superquadratic pairs, and universal lifting.
- [QuadraticFunctorBasis.lean](Papers/arxiv_2209_09514/QuadraticFunctorBasis.lean): Binary direct-sum splitting of `Γ`,
  ordered homogeneous bases, dimension formulas, tensor injectivity, and `A(0 | 2)` counterexample.
- [BilinearForms.lean](Papers/arxiv_2209_09514/BilinearForms.lean): Symplectic and orthogonal/orthonormal normal forms for
  nondegenerate alternating and symmetric bilinear forms.
- [HeisenbergModels.lean](Papers/arxiv_2209_09514/HeisenbergModels.lean): Abstract Heisenberg predicates and concrete
  `H_c(m, n)`, `H(m, n)`, and `H_m` models.
- [HeisenbergClassification.lean](Papers/arxiv_2209_09514/HeisenbergClassification.lean): Classification of even- and
  odd-center Heisenberg Lie superalgebras and real split counterexample `H_{(1, -1)}(0, 2)`.
- [NilpotentDerivedOne.lean](Papers/arxiv_2209_09514/NilpotentDerivedOne.lean): Direct-product splitting of nilpotent Lie
  superalgebras with `1`-dimensional derived subalgebra.
- [NonabelianTensor.lean](Papers/arxiv_2209_09514/NonabelianTensor.lean): Actions, semidirect products, crossed modules,
  Lie superpairings, and universal non-abelian tensor products `M ⊗ N`.
- [NonabelianTensorProps.lean](Papers/arxiv_2209_09514/NonabelianTensorProps.lean): Exact sequences, trivial-action
  isomorphisms, and direct-product decompositions of `M ⊗ N`.
- [ExteriorSquare.lean](Papers/arxiv_2209_09514/ExteriorSquare.lean): Square submodule `M □ M`, exterior square `M ∧ M`,
  Schur multiplier `ℳ(M)`, and dimension decomposition.
- [SquareSubmodule.lean](Papers/arxiv_2209_09514/SquareSubmodule.lean): Exact sequences with `Γ(M^{ab})` and square
  submodule isomorphisms.
- [HeisenbergTensor.lean](Papers/arxiv_2209_09514/HeisenbergTensor.lean): Non-abelian tensor squares of even-center
  Heisenberg Lie superalgebras `H_c(m, n)` and `H(m, n)` and `ZMod 3` sharpness witness.
- [OddHeisenbergTensor.lean](Papers/arxiv_2209_09514/OddHeisenbergTensor.lean): Non-abelian tensor squares of odd-center
  Heisenberg Lie superalgebras `H_m` and `ZMod 2` sharpness witness.
- [MainResults.lean](Papers/arxiv_2209_09514/MainResults.lean): Schur multiplier superdimensions (Theorems 2.1 & 2.2),
  Main Theorem 4.6 upper bound and equality characterization, and intended-domain witnesses.
