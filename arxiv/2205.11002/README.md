# Dendrification of Hom-Malcev Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Dendrification of Hom-Malcev algebras* by F. Harrathi, S.
Mabrouk, O. Ncib, and S. Silvestrov (`arXiv:2205.11002v1`), proving every definition,
proposition, lemma, theorem, and corollary in the compiled LaTeX source under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), together with constructive characteristic-zero
counterexamples over `ℚ` (and `M₂(ℚ)`) for statement discrepancies in the preprint.

## Formalization Notes

All references below are to the compiled text of `main.tex`
(`arXiv:2205.11002v1`, 2022-05-22). Every discrepancy noted here is witnessed by a compiling,
`sorry`-free counterexample over `ℚ` (or `Matrix (Fin 2) (Fin 2) ℚ`) satisfying all standing
assumptions of the paper.

### 1. Multiplicativity Assumptions in Hom-Algebras and Representations

1. **Equivalence of `(1.1)` and `(1.2)` (Definition 1.1, lines 266–282)**:
   `arXiv:2205.11002v1` states that the Hom-Jacobian identity `(1.1)`
   is equivalent to the four-variable Sagle-type Hom-Malcev identity `(1.2)`
   without explicitly listing multiplicativity `α([x, y]) = [α(x), α(y)]`. Without
   multiplicativity, the five-dimensional regular nilpotent Hom-bracket algebra
   `nonMultCounterexample` over `ℚ` (`Papers/arxiv_2205_11002/HomMalcev.lean`) satisfies `(1.1)`
   identically (`nonMultCounterexample_satisfiesJacobian`) while failing `(1.2)`
   (`nonMultCounterexample_not_satisfiesSagle`). The formalization takes `(1.2)` (matching Yau's
   and `PaperLib.Algebra.HomAlgebra.Malcev`'s `HomBracketAlgebra.IsHomMalcev`) as the defining
   axiom of `HomMalcevAlgebra`, and proves the equivalence `(1.1) ↔ (1.2)` under
   `IsMultiplicativeBracket` and `Invertible (2 : R)`
   (`isMultiplicative_satisfiesHomMalcevJacobian_iff_sagle`).

2. **`α^s`-adjoint representations (Example 2.1, lines 330–335)**:
   Example 2.1 defines `ad^s_x(y) = [α^s(x), y]` for a Hom-Malcev algebra without requiring
   multiplicativity `α([x, y]) = [α(x), α(y)]`. On the 3-dimensional Heisenberg algebra
   `nonMultAdjointCounterexample` over `ℚ` with `α(e₀, e₁, e₂) = (e₀, e₁, 2 e₂)`, `(1.1)` and
   `(1.2)` both hold, yet `ad^0` fails representation twist-commutation
   (`nonMultAdjointCounterexample_fails_adjoint_comm_twist`). Adding `H.IsMultiplicative` (for
   `s ≥ 0`, or regularity + `H.IsMultiplicative` for `s : ℤ`) yields valid `HomMalcevRep`
   constructions (`HomMalcevAlgebra.adjointPowNat`, `RegularHomMalcevAlgebra.adjointPowInt`).

3. **`α^s`-regular, coadjoint, and M-dendriform representations (Example 3.1, Proposition 3.2,
   Corollary 3.1, Remark 4.1, Proposition 4.2, Corollary 4.1)**:
   Example 3.1 (regular rep at `s = 0`), Corollary 3.1 (coadjoint rep), Remark 4.1 (Yau twist of
   a Hom-M-dendriform algebra along a morphism `γ`), Proposition 4.2 (`(A, L_◀, R_▶, α)`), and
   Corollary 4.1 (horizontal/vertical dual reps) omit multiplicativity of the underlying algebra
   (whereas Proposition 3.2 explicitly states multiplicativity). Without multiplicativity, the
   2-dimensional regular Hom-pre-Malcev algebra `nonMultRegularPreMalcev` (`e₀ · e₀ = e₁`,
   `α(x₀, x₁) = (2 x₀, 7 x₁)`) violates twist commutation in both `regularRep` and `coadjointRep`
   (`nonMultRegularPreMalcev_fails_regular_comm_twist`,
   `nonMultRegularPreMalcev_fails_coadjoint_comm_twist` in `PreMalcevRep.lean`), and the
   2-dimensional regular Hom-M-dendriform algebra `nonMultMDendriform` (`e₀ ◀ e₀ = e₁`, `▶ = 0`,
   `α(x₀, x₁) = (2 x₀, 7 x₁)`) violates twist commutation in Proposition 4.2
   (`nonMultMDendriform_fails_rep_comm_twist` in `HomMDendriform.lean`) and produces a
   non-multiplicative Yau twist along `γ = id`
   (`nonMultMDendriform_yauTwist_id_not_isMultiplicative` in `HomMDendriform.lean`), refuting
   Remark 4.1 (`main.tex:711–721`). Adding `IsMultiplicative` validates all of these results.

4. **Multiplicativity in Theorem 4.2 (lines 941–961)**:
   Theorem 4.2 asserts that a Hom-pre-Malcev algebra `(A, ·, α)` admits a compatible
   Hom-M-dendriform algebra structure if and only if it admits an invertible $\mathcal{O}$-operator
   associated to a representation `(V, ℓ, r, β)`, invoking Proposition 4.2 on `(A, L_◀, R_▶, α)`
   in the converse direction. In fact, any surjective (in particular invertible)
   $\mathcal{O}$-operator forces `P.IsMultiplicative`
   (`HomPreMalcevOOperator.isMultiplicative_of_surjective`), and every invertible
   $\mathcal{O}$-operator induces a *multiplicative* compatible Hom-M-dendriform algebra
   (`compatibleOfEquiv_isMultiplicative`). Over `ℚ`, `nonMultMDendriform.toHomMDendriformAlgebra`
   is compatible with its horizontal Hom-pre-Malcev algebra `P₀`, yet `P₀` admits no surjective
   (hence no invertible) $\mathcal{O}$-operator on any `ℚ`-module `V`
   (`nonMultMDendriform_not_exists_surjective_oOperator` in `MDendriformOOp.lean`). Adding
   `D.IsMultiplicative` yields the exact equivalence
   `exists_compatible_multiplicative_homMDendriform_iff_invertible_oOperator`.

### 2. Semidirect Products, Signs, and Typographical Operations

5. **Semidirect bracket and converse hypothesis in Proposition 2.1 (lines 347–356)**:
   - Line 351 prints `[x + a, y + b]_ρ = [x, y] + ρ(x)a - ρ(y)b`, pairing `x` with `a` and `y` with
     `b` rather than `[x, y] + ρ(x)b - ρ(y)a`. On `(ℚ, 0, id)` with regular multiplication
     representation, the printed formula maps `((1, 1), (0, 0))` to `(0, 1) ≠ (0, 0)`, failing
     right zero preservation (`printedSemidirectBracket_not_right_zero` in `HomMalcev.lean`).
   - Lines 348–349 state an unqualified `iff` between representations and Hom-Malcev semidirect
     products, omitting the twist-commutation condition `ρ(α(x)) ∘ β = β ∘ ρ(x)` in the converse
     direction. On the abelian multiplicative regular Hom-Malcev algebra `H = (ℚ, 0, id)` and
     `V = Fin 2 → ℚ` with `ρ(x)(v₀, v₁) = (0, x v₀)` and invertible `β(v₀, v₁) = (2 v₀, 3 v₁)`,
     the semidirect product satisfies both `(1.1)` and `(1.2)` while violating
     `ρ(α(x)) ∘ β = β ∘ ρ(x)` (`semidirect_homMalcev_not_implies_comm_twist` in
     `PreMalcevRep.lean`).

6. **Sign in Definition 3.1, Eq. `(3.2)` (line 447) and Bidual Action in
   Proposition 3.4 (lines 575–582)**:
   - Line 447 prints `+ ℓ(α([y, z])) r(α(x)) β` in Eq. `(3.2)`, whereas Proposition 3.1 (the
     semidirect-product characterization) requires `- ℓ(α([y, z])) r(α(x)) β`. On the 2-dimensional
     right-unital pre-Malcev algebra `twoDimRightUnitalPreMalcev` over `ℚ`, the regular
     representation satisfies the repaired `(3.2)` while violating the printed `+` sign
     (`twoDimRightUnitalPreMalcev_not_satisfiesPrintedRep2` in `PreMalcevRep.lean`).
   - Line 576 states that for finite-dimensional `(V, ℓ, r, β)` with invertible `β`, the dual of
     `(V^*, ℓ^⋆ - r^⋆, -r^⋆, (β⁻¹)^*)` is `(V, ρ, r, β)` with `ρ = ℓ - r`, because line 580
     computes `(ℓ^⋆ - r^⋆)^⋆ = ρ^⋆^⋆ = ρ` without subtracting the right-action term `(-r^⋆)^⋆`.
     Under Theorem 3.1 (`(rep)^* = (V^*, ℓ^⋆ - r^⋆, -r^⋆, ...)`), the left action of the bidual is
     `ρ - (-r) = (ℓ - r) + r = ℓ`, so the bidual recovers `(V, ℓ, r, β)` up to canonical reflexivity
     isomorphism (`HomPreMalcevRep.bidual_congr_of_finiteDimensional`), and on
     `twoDimRightUnitalPreMalcev` over `ℚ`, `rep.ℓ ≠ rep.ρ`
     (`twoDimRightUnitalPreMalcev_bidual_left_ne_ρ` in `PreMalcevRep.lean`).

7. **Algebra morphism condition in Example 3.2 (lines 594–611)**:
   Example 3.2 constructs a Hom-pre-Malcev algebra `(A, ·_{ϕ_A}, ϕ_A)` via `x ·_{ϕ_A} y = ϕ_A(x · y)`
   from a map `ϕ_A` satisfying `T ∘ ϕ_V = ϕ_A ∘ T` and representation intertwining, without
   explicitly stating that `ϕ_A` preserves `·`. On `twoDimRightUnitalPreMalcev` over `ℚ` with
   `V = ℚ`, the zero representation, injective `T(c) = (0, c)`, `ϕ_A(x₀, x₁) = (2 x₀, x₁)`, and
   `ϕ_V = id`, all three printed intertwining conditions hold yet `(A, ·_{ϕ_A}, ϕ_A)` fails to be
   a Hom-pre-Malcev algebra (`twoDimRightUnitalPreMalcev_twist_not_homPreMalcev` in
   `PreMalcevRep.lean`). Assuming `ϕ_A : HomPreMalcevHom P P` validates the Yau-twisted
   $\mathcal{O}$-operator construction (`HomPreMalcevOOperator.yauTwist`).

8. **Operation symbol in Definition 4.1, Eq. `(4.6)` (line 650) and vertical dual
   right action in Corollary 4.1 (line 814)**:
   - Line 650 prints `α²(z) ◀ (α(x) · (y · t))` as the first term of `(4.6)` instead of
     `α²(z) ▶ (α(x) · (y · t))`. Theorem 4.1 and Proposition 4.3
     require `▶`: on the 10-dimensional untwisted algebra
     `(Fin 10 → ℚ, printedDend3CounterLt, printedDend3CounterRt, LinearMap.id)` over `ℚ`, the
     printed `(4.6)` holds together with `(4.4)`, `(4.5)`, and `(4.7)` while `(A, ·, id)` is not a
     Hom-pre-Malcev algebra (`printedDend3Counterexample_not_homPreMalcev` in
     `HomMDendriform.lean`).
   - Line 814 (Corollary 4.1) prints the vertical dual representation as
     `(A*, L_▶^⋆ + L_◀^⋆, L_◀^⋆, (α⁻¹)^*)` instead of `(A*, L_▶^⋆ + L_◀^⋆, L_▶^⋆, (α⁻¹)^*)`. On the
     1-dimensional multiplicative regular Hom-M-dendriform algebra `(ℚ, ◀ := ·, ▶ := 0, id)`, the
     printed right action `L_◀^⋆` violates `HomPreMalcevRep.rep2` (and `rep3`) at `1, 1, 1`
     (`printedVerticalDualRep_not_homPreMalcevRep` in `HomMDendriform.lean`), while right action
     `L_▶^⋆` yields the valid dual representation `RegularHomMDendriformAlgebra.verticalDualRep`.

9. **Definition 5.1, Proposition 5.1, and Lemma 5.1**:
   - In Definition 5.1, the total product is printed as `x * y = x ≺ y + y ≻ x` (rather than the
     total product `x * y = x ≺ y + x ≻ y` of Proposition 5.1), and the printed Eqs. `(5.4)`,
     `(5.5)`, `(5.6)`, and `(5.8)` contain subscript/argument
     typos relative to the split null extension equivalence (Proposition 5.1) and regular
     representation `(A, L_≻, R_≻, L_≺, R_≺, α)`; likewise Proposition 5.1 prints
     `R_≻(x) a` instead of `R_≻(y) a` in `(x + a) ≫ (y + b)`. Each of these representation and
     semidirect-product typos is disproved over `ℚ` in `HomPreAltOOp.lean`
     (`printedPreAltRepEq4_false_on_regular`, `printedPreAltRepEq5_false_on_regular`,
     `printedPreAltRepEq6_false_on_regular`, `printedPreAltRepEq8_false_on_regular`,
     `printedSemidirectSucc_not_right_zero`), while the corrected equations give the exact iff
     characterization `isHomPreAlternativeRep_iff_semidirect` in `HomPreAlt.lean`.
   - In Lemma 5.1, the vertical Hom-pre-alternative structure is printed as
     `(A, ∨, ∧, α)` in `(prec, succ)` order rather than `(A, ∧, ∨, α)` (`prec := ∧`, `succ := ∨`).
     On the `ℚ[ε] / (ε³)` Hom-alternative quadri-algebra `truncPoly3Quadri`, taking
     `prec := Q.vee`, `succ := Q.wedge` violates the first Hom-pre-alternative axiom (`ax1`) at
     `((1, 0, 0), (1, 0, 0), (1, 0, 0))` (`printedVerticalPreAlt_swapped_not_homPreAlt` in
     `HomPreAltOOp.lean`), whereas `HomAlternativeQuadriAlgebra.verticalPreAlt` (`prec := ∧`,
     `succ := ∨`) satisfies all four axioms.

10. **Shorthand arrow labels in the closing commutative diagram of Section 5**:
    The middle horizontal arrow writes `· = ≺ - ≻` as shorthand for Proposition 5.2's
    `x · y = x ≻ y - y ≺ x`, and the top horizontal arrow writes `▶ = ↗ - ↙`, `◀ = ↘ - ↖` as
    shorthand for Theorem 5.1's `x ▶ y = x ↗ y - y ↙ x` and `x ◀ y = x ↘ y - y ↖ x`. Taking
    the unflipped differences `x ≺ y - x ≻ y` or `(x ↗ y - x ↙ y, x ↘ y - x ↖ y)` fails to make
    the closing commutative diagram commute on `Matrix (Fin 2) (Fin 2) ℚ`
    (`printedDiagramDotShorthand_not_commute` and `printedDiagramDendShorthand_not_commute` in
    `QuadriDendriform.lean`).

## Source & Attribution

- **Title**: *Dendrification of Hom-Malcev algebras*
- **Author(s)**: F. Harrathi, S. Mabrouk, O. Ncib, S. Silvestrov
- **Copyright**: Copyright © 2022 F. Harrathi, S. Mabrouk, O. Ncib, S. Silvestrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.11002 (`arXiv:2205.11002v1`, 2022-05-22); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiom footprint**: Purely standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  No custom axioms or external axiomatic pillars are used.
- **Generality**: Algebraic identities and representation/operator constructions are formalized
  over an arbitrary commutative ring `R`, adding `[Invertible (2 : R)]` (or `[Invertible a₅]`)
  only where division by `2` (respectively `a₅`) is mathematically required (such as the
  Jacobi-to-Sagle equivalence, Hom-Malcev admissibility of Hom-alternative algebras, and the 4D/5D
  families).
- **Canonical carriers**: `HomMalcevAlgebra` extends `PaperLib.Algebra.HomAlgebra.Malcev`'s
  `HomBracketAlgebra`, Hom-alternative algebras and split null extensions reuse
  `PaperLib.Algebra.HomAlgebra.{Basic,Bimodule}`, and non-associative / non-Lie witnesses
  build directly on `TauCeti.Octonion` and `PaperLib.Algebra.NonAssoc.Malcev`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2205_11002` and are re-exported by
[`Papers/arxiv_2205_11002.lean`](Papers/arxiv_2205_11002/).

| Module | Source Coverage | Key Results & Constructions |
|:--- |:--- |:--- |
| [`HomMalcev.lean`](Papers/arxiv_2205_11002/HomMalcev.lean) | Sections 1–2 (Def 1.1, Def 2.1–2.3, Ex 2.1–2.3, Prop 2.1–2.3, Cor 2.1) | Hom-Malcev identities `(1.1)` vs `(1.2)`, `HomMalcevRep`, `adjointPowInt`, `dual`, semidirect product, Hom-pre-Malcev algebras, sub-adjacent `A^C`, $\mathcal{O}$-operators, Rota-Baxter operators, split-octonion witness |
| [`PreMalcevRep.lean`](Papers/arxiv_2205_11002/PreMalcevRep.lean) | Section 3 (Def 3.1–3.2, Ex 3.1–3.2, Prop 3.1–3.4, Thm 3.1, Cor 3.1) | Hom-pre-Malcev representations, semidirect product iff, $\alpha^s$-regular and `(ℓ - r)` sub-adjacent reps, dual and coadjoint reps, reflexive/finite-dimensional bidual theorem, Yau-twisted $\mathcal{O}$-operators |
| [`HomMDendriform.lean`](Papers/arxiv_2205_11002/HomMDendriform.lean) | Subsection 4.1 (Def 4.1–4.2, Prop 4.1–4.3, Rem 4.1–4.2, Thm 4.1, Cor 4.1) | Hom-M-dendriform algebras, Yau twists, horizontal `(A, ·, α)` and vertical `(A, ◇, α)` Hom-pre-Malcev algebras, regular `(A, L_◀, R_▶, α)` and dual representations, transpose involution |
| [`MDendriformOOp.lean`](Papers/arxiv_2205_11002/MDendriformOOp.lean) | Subsection 4.2, Part 1 (Def 4.3, Prop 4.4, Lem 4.1, Thm 4.2, Cor 4.2–4.3) | `O`-operator induced Hom-M-dendriform on `V` and unconditionally on `range T`, Rota-Baxter construction, invertible `O`-operator iff compatible multiplicative Hom-M-dendriform, commuting Rota-Baxter pairs |
| [`MDendriformHessian.lean`](Papers/arxiv_2205_11002/MDendriformHessian.lean) | Subsection 4.2, Part 2 (Ex 4.1–4.2, Def 4.4, Prop 4.5) | 4D Sagle Malcev and 5D nilpotent Malcev Hom-M-dendriform families, `HomPreMalcevHessian`, coadjoint invertible `O`-operator characterization (Proposition 4.5) + uniqueness, concrete `ℚ` witnesses |
| [`HomAlternative.lean`](Papers/arxiv_2205_11002/HomAlternative.lean) | Section 5 foundations (Def 5.2, Rem 5.1) | `IsHomMalcevAdmissible`, Yau's Hom-alternative to Hom-Malcev theorem, Hom-alternative bimodules, split null extensions, `O`-operators, weight-zero Rota-Baxter operators |
| [`HomPreAlt.lean`](Papers/arxiv_2205_11002/HomPreAlt.lean) | Section 5, Part 1 (Def 5.1, Prop 5.1–5.2, Cor 5.1) | Hom-pre-alternative algebras, total Hom-alternative and Hom-pre-Malcev `a ≻ b - b ≺ a` constructions, bimodule representations, semidirect product iff, regular rep |
| [`HomAltQuadri.lean`](Papers/arxiv_2205_11002/HomAltQuadri.lean) | Section 5, Part 2a (Def 5.3, Lem 5.1, Prop 5.3, Rem 5.2) | Multiplicative Hom-alternative quadri-algebras, `horizontalPreAlt` and `verticalPreAlt`, `totalHomAlgebra`, canonical `toHorizontalPreAltRep`, morphisms, Yau twisting |
| [`HomPreAltOOp.lean`](Papers/arxiv_2205_11002/HomPreAltOOp.lean) | Section 5, Part 2b (Def 5.4, Prop 5.4–5.6, Cor 5.2) | Hom-pre-alternative `O`-operators and Rota-Baxter operators, induced Hom-alternative quadri-algebras, commuting Rota-Baxter pairs, Section 5 `ℚ` counterexamples |
| [`QuadriDendriform.lean`](Papers/arxiv_2205_11002/QuadriDendriform.lean) | Section 5, Part 3 (Thm 5.1, Cor 5.3, closing diagram) | Characteristic-free Theorem 5.1 and Corollary 5.3, `HomAlternativeQuadriAlgebra.toHomMDendriformAlgebra`, all five commutative squares of the closing commutative diagram, non-Lie `TauCeti.Octonion ℚ` witness, `M₂(ℚ)` shorthand counterexamples |

## Verification

Build and check all modules under standard Lean axioms from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2205_11002
lake exe axioms --module Papers.arxiv_2205_11002
```
