# Kupershmidt Operators on Hom-Malcev Algebras and Their Deformation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fattoum Harrathi, Sami Mabrouk, Othmen Ncib, and Sergei Silvestrov,
*Kupershmidt operators on Hom-Malcev algebras and their deformation*, `arXiv:2205.03762v1`
(2022-05-07; DOI: `10.1142/S0219887823500469`).

## Source & Attribution

- **Title**: *Kupershmidt operators on Hom-Malcev algebras and their deformation*
- **Author(s)**: Fattoum Harrathi, Sami Mabrouk, Othmen Ncib, Sergei Silvestrov
- **Copyright**: Copyright © 2022 Fattoum Harrathi, Sami Mabrouk, Othmen Ncib, Sergei Silvestrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.03762 (`arXiv:2205.03762v1`); DOI: https://doi.org/10.1142/S0219887823500469; arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2205.03762v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, remark, example, and main-result
commutative diagram (Diagram (3.15)) in Sections 1–4 of the compiled source
`main.tex` (`arXiv:2205.03762v1`) is formalized inside
`namespace Papers.arxiv_2205_03762` under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses (the
introductory Diagram (1.3) summarizes prior Hom-dendriform/Hom-pre-Lie/
Hom-associative/Hom-Lie literature cited as background in Section 1).

Where individual statements in `arXiv:2205.03762v1` omit a multiplicativity or derivation
compatibility hypothesis or contain a sign/variable-order typographical slip in a displayed formula,
both the repaired theorem and a concrete counterexample on genuine finite-dimensional algebra
carriers are proved; see [Formalization Notes](#formalization-notes) for the full list of statement discrepancies.

## Upstream Mathematical Carriers

All constructions are stated over universe-polymorphic modules over a commutative ring `R` (or a
characteristic-zero field `K` where division by `2` is used in the paper, alongside general
`[IsAddTorsionFree]` and `[Invertible (2 : R)]` formulations) and interface directly with the
canonical upstream carriers:

- `_root_.HomModule`, `_root_.HomModuleHom`, `_root_.HomAlgebra`, `HomAlgebra.IsHomAlternative`
  (`PaperLib.Algebra.HomAlgebra.Basic`)
- `_root_.HomBracketAlgebra`, `HomBracketAlgebra.IsHomMalcev`, `HomBracketAlgebra.IsMultiplicative`,
  `_root_.HomBracketHom`, `HomBracketAlgebra.SagleMalcev4` (`PaperLib.Algebra.HomAlgebra.Malcev`)
- `MalcevRing`, `MalcevAlgebra`, `MalcevHom`, `MalcevEquiv`, `malcevJacobian`
  (`PaperLib.Algebra.NonAssoc.Malcev.Basic`)
- `IsAlternative`, `IsLeftAlternative`, `IsRightAlternative`
  (`PaperLib.Algebra.NonAssociative.Alternative`)
- `TauCeti.Octonion` (`TauCeti.Algebra.Octonion.Basic`, `PaperLib.Algebra.Octonion.Basic`)
- `LeftPreLieRing`, `LeftPreLieAlgebra` (`Mathlib.Algebra.NonAssoc.PreLie.Basic`)
- `Module.End`, `Module.Dual`, `LinearMap`, `LinearEquiv`, `Submodule` (`Mathlib`)

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2205_03762.lean` | Top-level umbrella re-exporting all seven modules of the formalization. |
| `Papers/arxiv_2205_03762/Defs.lean` | Core algebraic structures and predicates extending `_root_.HomModule` and `_root_.HomBracketAlgebra`: `HomAlgebra`, `HomAlternativeAlgebra`, `HomPreMalcevAlgebra`, `PreMalcevAlgebra`, `HomPreLieAlgebra`, `HomPreAlternativeAlgebra`, morphisms, subalgebras, representations, bimodules, Kupershmidt and Rota–Baxter operators, Nijenhuis operators and elements, symplectic forms, and one-parameter infinitesimal deformations. |
| `Papers/arxiv_2205_03762/PreAlternative.lean` | Hom-pre-Malcev defect identities, the five-term Hom-pre-Lie defect decomposition and `HomPreLieAlgebra.toHomPreMalcevAlgebra`, untwisting and Yau composition twisting (`untwistOfIsRegular`, `compTwist`, `PreMalcevAlgebra.twist`, `compTwistHom`), the `n`-th derived tower, Kupershmidt-induced Hom-pre-Malcev structures, and Hom-pre-alternative splittings. |
| `Papers/arxiv_2205_03762/Representations.lean` | Section 2: equivalence of Hom-Malcev and four-variable Sagle-type Hom identities, Hom-Malcev admissibility of multiplicative Hom-alternative algebras (`toHomBracketAlgebra`), semidirect-product `_root_.HomBracketAlgebra`, adjoint and `α²`-twisted representations, Yau twisting of Malcev algebras/representations/Kupershmidt operators, contragredient dual and coadjoint representations, and graph and `2 × 2` Nijenhuis characterizations of Kupershmidt operators. |
| `Papers/arxiv_2205_03762/HomPreMalcev.lean` | Section 3.1: Hom-Malcev admissibility of multiplicative Hom-pre-Malcev algebras (`toHomBracketAlgebra`, `hpmDefect_cyclic_sum_eq_commutator_sagle`), the `n`-th derived Hom-bracket tower, Kupershmidt and Rota–Baxter splittings, Yau twisting of Rota–Baxter operators, invertible Kupershmidt characterization of compatible Hom-pre-Malcev structures, symplectic Hom-Malcev splittings, and compatibility with Hom-alternative bimodules and Hom-pre-alternative algebras (Diagram (3.15)). |
| `Papers/arxiv_2205_03762/HomPreMalcevExamples.lean` | Canonical `LeftPreLieAlgebra` bridges, Sagle's 4D (Example 3.2, equated with `HomBracketAlgebra.SagleMalcev4`) and 5D (Example 3.3) non-Lie Malcev / pre-Malcev / Hom-pre-Malcev examples, a 4D symplectic non-Lie Hom-Malcev witness, Section 3 sharpness counterexamples, and a non-associative Zorn split-octonion (`TauCeti.Octonion ℚ`) witness (`octonionHomAlt`, `octonionPreAlt`). |
| `Papers/arxiv_2205_03762/Bimodules.lean` | Section 3.2: Hom-pre-Malcev bimodules, semidirect-product Hom-pre-Malcev algebras, induced Hom-Malcev representations (`ℓ` and `ℓ - r`) and contragredient duals, the left-multiplication representation characterization of multiplicative Hom-pre-Malcev algebras, Kupershmidt operators on Hom-pre-Malcev bimodules, and `α²`-twisted bimodule representations. |
| `Papers/arxiv_2205_03762/Deformations.lean` | Section 4: morphisms and isomorphisms of Kupershmidt operators and their induced Hom-pre-Malcev / Hom-Malcev morphisms, one-parameter infinitesimal deformations, equivalence and triviality of deformations, Nijenhuis elements and trivial deformations, Nijenhuis operators on Hom-pre-Malcev algebras, and a 5D non-Lie twisted Hom-Malcev witness. |

## Formalization Notes

This section documents statement and formula discrepancies encountered when formalizing Fattoum
Harrathi, Sami Mabrouk, Othmen Ncib, and Sergei Silvestrov, *Kupershmidt operators on Hom-Malcev
algebras and their deformation*, `arXiv:2205.03762v1` (`main.tex`).
Every item below is accompanied by a compiling counterexample on genuine finite-dimensional algebra
carriers and the corresponding sharp repaired statement inside `namespace Papers.arxiv_2205_03762`.

### Section 2 (`Representations.lean`)

1. **Equivalence of the Hom-Malcev identity (Eq. (2.2), `main.tex:433`) and the four-variable
   Sagle-type Hom identity (Eq. (2.3), `main.tex:445`), and multiplicativity in the
   adjoint/coadjoint representations (`main.tex:492–496`, Corollary 2.1, `main.tex:621–636`)**:
   - In Yau's original derivation, passing between `J_α(α(x), α(y), [x, z]) = [J_α(x, y, z), α²(x)]`
     and the four-variable Sagle-type identity uses multiplicativity `α([x, y]) = [α(x), α(y)]`, and
     the adjoint representation `(ad, α)` satisfies `ad_{α(x)}(α(y)) = α(ad_x(y))` if and only if
     `α` is multiplicative. The coadjoint dual representation `ad^⋆` (Corollary 2.1,
     `main.tex:621–628`) and the coadjoint semidirect product on `A ⊕ A*` (Corollary 2.2,
     `main.tex:632–636`) inherit this multiplicativity hypothesis from `(ad, α)`. In contrast,
     Lemma 2.1 (`main.tex:563–601`, dual representation) holds for any representation `(V, ϱ, β)`
     with invertible `β` without requiring multiplicativity of `A`. Likewise, the bidual identity
     of Lemma 2.2 (`main.tex:603–617`) requires no multiplicativity of `A` (while
     `HomMalcev.dualAction_not_isRepresentation` confirms the remark at `main.tex:554` that
     untwisted `ϱ*` need not be a representation).
   - **Counterexample**: `HomMalcev.so3ScaledHomMalcev` (`Representations.lean`) equips `Fin 3 → K`
     with the `𝔰𝔬(3)` cross-product bracket and twisting map `α = 2 · Id` (`twist := (2 : R) •
     LinearMap.id`); over any characteristic-zero field `K`, it is a regular non-multiplicative
     Hom-Malcev algebra (`so3ScaledHomMalcev_isRegular`, `so3ScaledHomMalcev_not_isMultiplicative`)
     that violates `SatisfiesSagleHom` (`so3ScaledHomMalcev_not_satisfiesSagleHom`) and for which
     `(adjoint, α)` and `(coadjointRep, (α⁻¹)*)` fail `IsRepresentation`
     (`so3ScaledHomMalcev_not_isRepresentation_adjoint`,
     `so3ScaledHomMalcev_not_isRepresentation_coadjointRep`).
   - **Repaired statements**: `HomMalcev.satisfiesSagleHom_of_invertible_two`,
     `HomMalcev.satisfiesSagleHom_of_isMultiplicative`,
     `HomAlgebra.homMalcevOfSagleHom`, `HomMalcev.adjoint_isRepresentation`,
     `HomMalcev.adjoint_isRepresentation_of_charZero`, `HomMalcev.coadjointRep_isRepresentation`, and
     `HomMalcev.coadjointSemidirectHomBracket` (all under `IsMultiplicative`, while
     `HomMalcev.dualRep_isRepresentation`, `HomMalcev.dualRep_dualRep_eval`, and
     `HomMalcev.dualRep_dualRep_equiv` hold without multiplicativity).

2. **Hom-Malcev admissibility of Hom-alternative algebras (Theorem 2.1, `main.tex:464–465`)**:
   - Yau's commutator theorem for Hom-alternative algebras requires multiplicativity of `α`.
   - **Counterexample**: `HomAlternative.nonMultHomAltCounterexample` (`Representations.lean`) is a
     19-dimensional non-multiplicative Hom-alternative algebra on `Fin 19 → K`
     (`nonMultHomAltCounterexample_not_isMultiplicative`) whose commutator Hom-algebra violates the
     Hom-Malcev identity (`nonMultHomAltCounterexample_not_isHomMalcevAdmissible`).
   - **Repaired statements**: `HomAlternative.HomAlternativeAlgebra.isHomMalcevAdmissible`,
     `HomAlternative.HomAlternativeAlgebra.satisfiesSagleHom_commutator`, and
     `HomAlternative.HomAlternativeAlgebra.toHomBracketAlgebra` (assuming `A.IsMultiplicative`).

3. **Semidirect-product Hom-Malcev bracket formula and multiplicativity (Proposition 2.1,
   `main.tex:482–491`)**:
   - The displayed bracket formula in Proposition 2.1 (`main.tex:486`) prints `[x + a, y + b]_ϱ =
     [x, y] + ϱ(x)a - ϱ(y)b`, whereas every subsequent semidirect-product and graph calculation in
     the paper (`main.tex:675–678`, `1171`, `1333`) uses the standard cross-term
     `[x + a, y + b]_ϱ = [x, y] + ϱ(x)b - ϱ(y)a`. Moreover, the forward semidirect-product
     construction uses `A.IsMultiplicative` (to pass via Sagle's identity and yield a multiplicative
     semidirect product), and in the converse direction, recovering `ϱ(α(x))(β(a)) = β(ϱ(x)a)` from
     the Hom-Malcev identity on `A ⊕ V` requires multiplicativity of the semidirect product: even
     over the multiplicative abelian Hom-Malcev algebra `(K, 0, id)`, `(A ⊕ V, [-, -]_ϱ, α + β)`
     can be Hom-Malcev when `(V, ϱ, β)` violates Eq. (2.4).
   - **Counterexamples**: `HomMalcev.semidirectPrintedFormula_not_additive` (`Representations.lean`)
     shows that `((x, a), (y, b)) ↦ ([x, y], ϱ(x)a - ϱ(y)b)` fails additivity in its first
     argument whenever `ϱ ≠ 0`, and `HomMalcev.not_isRepresentation_nonMultSemidirect` proves that
     `(Fin 2 → K, nonMultSemidirectRep K, nonMultSemidirectEnd K)` fails `IsRepresentation` over
     `abelianHomMalcev K K` while `nonMultSemidirectHomMalcev K` is still a non-multiplicative
     Hom-Malcev algebra.
   - **Repaired statements**: `HomMalcev.semidirectHomBracket`,
     `HomMalcev.isRepresentation_iff_exists_semidirectHomBracket`, and
     `HomMalcev.isRepresentation_iff_exists_semidirectHomBracket_of_charZero` (characterizing
     representations via multiplicative semidirect extensions when `A` is multiplicative).

### Section 3.1 (`PreAlternative.lean`, `HomPreMalcev.lean`, `HomPreMalcevExamples.lean`)

4. **Expanded Hom-pre-Malcev identity (Eq. (3.2), `main.tex:730–739`), regular untwisting
   (Theorem 3.1, `main.tex:776–790`), and Hom-Malcev admissibility (Proposition 3.2,
   `main.tex:822–845`)**:
   - The expanded 10-term polynomial Eq. (3.2) writes `α(y · z) - α(z · y)` in place of
     `[α(y), α(z)] = α(y) · α(z) - α(z) · α(y)`, Theorem 3.1 untwists a regular Hom-pre-Malcev
     algebra by `α⁻¹`, and Proposition 3.2 proves that the commutator `[x, y] = x · y - y · x` is
     Hom-Malcev. All three steps use multiplicativity `α(x · y) = α(x) · α(y)`.
   - **Counterexample**: `HomPreMalcev.nonMultInvolutiveHPMCounterexample` (`PreAlternative.lean`)
     is a 7-dimensional regular, involutive Hom-pre-Malcev algebra
     (`nonMultInvolutiveHPMCounterexample_isInvolutive`,
     `nonMultInvolutiveHPMCounterexample_isRegular`,
     `nonMultInvolutiveHPMCounterexample_not_isMultiplicative`) satisfying Eq. (3.1)
     (`hpmDefect = 0`) that violates Eq. (3.2)
     (`nonMultInvolutiveHPMCounterexample_exists_hpmExpanded_ne_zero`), whose `α⁻¹`-untwist fails
     the pre-Malcev identity (`nonMultInvolutiveHPMCounterexample_untwist_not_preMalcev`), and whose
     commutator Hom-algebra violates the Hom-Malcev identity
     (`nonMultInvolutiveHPMCounterexample_not_isHomMalcevAdmissible`).
   - **Repaired statements**: `HomPreMalcev.hpmDefect_eq_zero_iff_hpmExpanded_eq_zero`,
     `HomPreMalcev.HomPreMalcevAlgebra.hpmExpanded_eq_zero`,
     `HomPreMalcev.HomPreMalcevAlgebra.untwistOfIsRegular`, and
     `HomPreMalcev.HomPreMalcevAlgebra.toHomBracketAlgebra` (all under `IsMultiplicative` where
     required).

5. **Five-term Hom-pre-Lie decomposition of the Hom-pre-Malcev defect (`main.tex:753–761`)**:
   - The displayed equation on `main.tex:756–760` expressing `HPM(x, y, z, t)` in terms of the
     Hom-pre-Lie defect `HPL` includes a spurious extra term `-HPL([y, x], α(z), α(t))` (doubling
     `HPL([x, y], α(z), α(t))`) and replaces products `z · t`, `x · t`, `α²(z) · -`, `α²(y) · -`
     with commutator brackets `[z, t]`, `[x, t]`, `[α²(z), -]`, `[α²(y), -]`; moreover, passing
     from `HPL = 0` to `HPM = 0` uses multiplicativity of `α`.
   - **Counterexample**: `HomPreMalcev.hpmDefect_ne_printed_hpl_formula` (`PreAlternative.lean`)
     gives a multiplicative untwisted Hom-algebra on `Fin 2 → K` where `hpmDefect` evaluates to
     `![1, 0]` while the printed six-term `HPL` combination evaluates to `![2, 0]`.
   - **Repaired statements**: `HomPreMalcev.hpmDefect_eq_hplDefect_sum` (exact 5-term decomposition
     under `IsMultiplicative`) and `HomPreMalcev.HomPreLieAlgebra.toHomPreMalcevAlgebra` (under
     `IsMultiplicative`).

6. **Morphism preservation under Yau composition twisting (Proposition 3.1, `main.tex:794–816`)**:
   - Given a Hom-pre-Malcev algebra `(A, ·, α)`, an endomorphism `γ` of `A`, a pre-Malcev algebra
     `(A', ·')` with endomorphism `α'` (`main.tex:798` writes `α' : A → A'`), and a product-preserving
     linear map `f : A → A'` satisfying `f ∘ γ = α' ∘ f` (where `main.tex:799` prints `(A, ·_γ, βα)`
     for `(A, ·_γ, γ ∘ α)`), the proof checks only weak multiplicativity
     `f(x ·_γ y) = f(x) ·'_{α'} f(y)`. Full twisting-map compatibility between `(A, ·_γ, γ ∘ α)`
     and `(A', ·'_{α'}, α')` holds when `α = id_A` or under the explicit hypothesis
     `f ∘ (γ ∘ α) = α' ∘ f`, and can fail when `α ≠ id_A`.
   - **Counterexample**: `HomPreMalcev.compTwist_not_map_twist_counterexample` (`PreAlternative.lean`)
     shows that `f ∘ γ = α' ∘ f` alone does not make `f` a `HomPreMalcevHom` between
     `(A, ·_γ, γ ∘ α)` and `(A', ·'_{α'}, α')` when `A.twist = (2 : K) • LinearMap.id`.
   - **Repaired statements**: `HomPreMalcev.compTwist_isWeakHom`, `HomPreMalcev.compTwistHom`, and
     `HomPreMalcev.compTwistHomOfTwistEqId`.

7. **Multiplicativity in Rota–Baxter Hom-pre-Malcev splittings (Corollary 3.2, `main.tex:899–903`),
   compatible Hom-pre-Malcev characterization (Proposition 3.4, `main.tex:1061–1081`), and
   symplectic Hom-pre-Malcev splittings (Eq. (3.6) and Corollary 3.3, `main.tex:1090–1113`)**:
   - Corollary 3.2 applies Proposition 3.3 to the adjoint representation `(ad, α)`, which requires
     `A.IsMultiplicative`. In Proposition 3.4, any compatible Hom-pre-Malcev
     algebra induced by an invertible Kupershmidt operator is multiplicative (which forces
     `A.IsMultiplicative`), and in the converse proof (`main.tex:1065`) `id_A` is a Kupershmidt
     operator with respect to left multiplication `L_·` rather than `ad` (since
     `[id x, id y] = 2[x, y] ≠ [x, y]` whenever `[-, -] ≠ 0`). Corollary 3.3 similarly requires
     `A.IsMultiplicative` (via the coadjoint representation; `main.tex:1109` also drops an `α⁻²`
     factor in an intermediate step while the stated formula `ω(x · y, α(z)) = ω(α(y), [z, x])` on
     `main.tex:1094` holds verbatim).
   - **Counterexamples**: `Section3Counterexamples.nonMultRotaBaxter_not_hpm`
     (`HomPreMalcevExamples.lean`), `HomPreMalcev.not_isKupershmidt_adjoint_id_of_bracket_ne_zero`
     (`HomPreMalcev.lean`), and `Section3Counterexamples.nonMultSymplectic_counterexample`
     (`HomPreMalcevExamples.lean`).
   - **Repaired statements**: `HomPreMalcev.rotaBaxterHomPreMalcevOfInvertibleTwo` (and
     `rotaBaxterHomPreMalcev`),
     `HomPreMalcev.exists_isMultiplicative_isCompatible_iff_exists_invertible_kupershmidt`,
     `HomPreMalcev.HomPreMalcevAlgebra.isKupershmidt_id`, and
     `HomPreMalcev.symplecticHomPreMalcevOfInvertibleTwo` (and `symplecticHomPreMalcev`).

8. **Four- and five-dimensional Sagle non-Lie Malcev examples (Example 3.2, `main.tex:932–994`, and
   Example 3.3, `main.tex:995–1060`)**:
   - In Example 3.2 (`main.tex:964–967`), the printed map `α(e₁) = e₁ + a₄ e₄`,
     `α(e₂) = -e₂ + b₃ e₃`, `α(e₃) = -e₃`, `α(e₄) = -e₄` satisfies
     `α([e₂, e₃]) = -2 e₄ ≠ 2 e₄ = [α(e₂), α(e₃)]`, so `(A, α ∘ [-, -], α)` fails both
     multiplicativity and the Hom-Malcev identity (`Sagle4DExample.printedAlpha_lie_e₂_e₃_ne`,
     `Sagle4DExample.printedTwisted_not_homMalcev`). Flipping the sign on `e₄` (`morphismPosE4`, with
     `ℛ` commuting with `α` when `a₄ = 0`) or on `e₂` (`morphismPosE2`, with `ℛ` commuting with `α`
     when `λ₁ = 0`) restores `MalcevHom` and yields multiplicative Hom-pre-Malcev algebras
     (`twistedHomPreMalcevPosE4`, `twistedHomPreMalcevPosE2`).
   - In Example 3.3 (`main.tex:1029–1058`), the printed `α` (`Sagle5DExample.twistMorphism`) is both
     a `MalcevHom` and an untwisted `PreMalcevAlgebra` endomorphism (`preMalcevTwistEnd`), yielding
     the displayed `5 × 5` Hom-pre-Malcev table via `PreMalcevAlgebra.twist`
     (`Sagle5DExample.twistedHomPreMalcev`, `Sagle5DExample.twistedHomPreMalcev_properties`), while
     `ℛ` commutes with `α` (and hence is Rota–Baxter on
     `(_root_.HomBracketAlgebra.ofMalcevAlgebra K (Sagle5D K)).twistBy
     (twistMorphism a₄ a₅ l₂ : Sagle5D K →ₗ[K] Sagle5D K)`) if and only if `a₄ = 0 ∨ λ₂ = 0`
     (`Sagle5DExample.isRotaBaxter_twistBy_iff`), and unconditionally under the sign-adjusted
     morphism `α(e₅) = -(a₄ / a₅) λ₂ e₃ + e₅` (`Sagle5DExample.twistMorphismNeg`,
     `Sagle5DExample.isRotaBaxter_twistBy_neg`).

9. **Hom-alternative bimodule descent (`main.tex:1161–1180`) and the top arrow of Diagram (3.15)
   (`main.tex:1218–1226`)**:
   - Descending from a Hom-alternative bimodule `(V, 𝔩, 𝔯, β)` to the Hom-Malcev representation
     `(V, 𝔩 - 𝔯, β)` uses bimodule multiplicativity (`IsMultiplicativeBimodule`, alongside
     `A.IsMultiplicative` for Hom-Malcev admissibility of `A`). Above Diagram (3.15)
     (`main.tex:1221`), the sub-adjacent Hom-pre-Malcev product of a Hom-pre-alternative algebra
     `(A, ≺, ≻, α)` is printed as `· = ≺ - ≻`, whose commutator does not match
     `x * y - y * x = (x ≺ y + x ≻ y) - (y ≺ x + y ≻ x)`; the compatible sub-adjacent product used
     in Theorem 3.2 (`main.tex:1181`) and Corollary 3.4 (`main.tex:1206`) is `x · y = x ≻ y - y ≺ x`
     (with Hom-pre-Malcev and Hom-Malcev admissibility holding under multiplicativity).
   - **Counterexamples**: `Section3Counterexamples.nonMultAltBimodule_not_isRepresentation` and
     `Section3Counterexamples.diagramTopArrow_printed_not_hpm` (`HomPreMalcevExamples.lean`).
   - **Repaired statements**: `HomAlternative.IsMultiplicativeBimodule.isRepresentation_sub`,
     `HomPreAlternative.HomPreAlternativeAlgebra.toHomPreMalcevAlgebra`,
     `HomPreAlternative.HomPreAlternativeAlgebra.toHomPreMalcevAlgebra_toHomBracketAlgebra_eq`,
     and `HomPreAlternative.HomPreAlternativeAlgebra.toHomPreMalcevAlgebraOfInvertibleTwo`.

### Section 3.2 (`Bimodules.lean`)

10. **Hom-pre-Malcev bimodule axioms (Definition 3.7, `main.tex:1237–1265`) and semidirect-product
    multiplicativity (Proposition 3.7, `main.tex:1272–1314`)**:
    - In the first three-variable bimodule axiom, Eq. (3.20) (`main.tex:1245`) prints
      `ℓ(α([y, z])) r(α(x)) β` in its fourth term, whereas expanding the four-variable
      Hom-pre-Malcev identity in the semidirect product `(A ⊕ V, ·_⋉, α + β)` in Proposition 3.7
      (`main.tex:1282–1283`) requires `ℓ(α([z, y])) r(α(x)) β = -ℓ(α([y, z])) r(α(x)) β`
      (`HomPreMalcev.IsBimodule`). Moreover, both constructing the multiplicative semidirect
      product and recovering the intertwining axioms of Definition 3.7 from it require
      multiplicativity.
    - **Counterexamples**: `HomPreMalcev.rightProjHPM_isBimodule_and_not_isPrintedBimodule` shows
      that the regular bimodule `(A, L_·, R_·, α)` of a concrete multiplicative Hom-pre-Malcev
      algebra satisfies `IsBimodule` (making `A ⋉ A` a Hom-pre-Malcev algebra) while violating
      verbatim `IsPrintedBimodule`; `HomPreMalcev.nonMultSemidirectHPM_not_isBimodule` shows
      necessity of multiplicativity for the converse of Proposition 3.7.
    - **Repaired statements**: `HomPreMalcev.semidirectHomPreMalcev` and
      `HomPreMalcev.isBimodule_iff_exists_semidirectHomPreMalcev`.

11. **Left-multiplication characterization of Hom-pre-Malcev algebras (Proposition 3.9,
    `main.tex:1358–1370`) and multiplicativity in induced bimodule representations (Proposition 3.8,
    `main.tex:1315–1324`; dual representations in Corollary 3.5, `main.tex:1337–1341`; and
    Remark 3.2, `main.tex:1381–1392`)**:
    - Proposition 3.9 states that `(A, ·, α)` is a Hom-pre-Malcev algebra if and only if `(A, [-, -],
      α)` is a Hom-Malcev algebra and `(A, L_·, α)` is a representation (printed as `"representation
      of (A, ·, α)"`, meaning `(A, [-, -], α)`), while its proof (`main.tex:1368`) prints
      `L_·(α(x)) L_·(x)` in the last term for `L_·(α(x)) L_·(y)` applied to `z`/`t`. Because
      `L_·(α(x))(α(y)) = α(L_·(x)y)` is equivalent to `α(x · y) = α(x) · α(y)`, Proposition 3.9
      characterizes *multiplicative* Hom-pre-Malcev algebras. Likewise, part (2) of Proposition 3.8
      uses `A.IsMultiplicative` for Hom-Malcev admissibility of `A` and for `(V, l - r, β)` to
      satisfy the representation law via semidirect-product admissibility. For the same reason, the
      dual representation `(V*, l^⋆ - r^⋆, (β⁻¹)*)` in Corollary 3.5, the sentence at
      `main.tex:1357`, and Remark 3.2 also require `A.IsMultiplicative`.
    - **Counterexample**: `HomPreMalcev.nonMultInvolutiveHPM_not_leftMul_representation`
      (`Bimodules.lean`) exhibits a regular involutive Hom-pre-Malcev algebra failing both
      Hom-Malcev admissibility and the intertwining law for `L_·`.
    - **Repaired statements**: `HomAlgebra.exists_homPreMalcevAlgebra_iff_leftMul_isRepresentation`,
      `HomAlgebra.hpmDefect_eq_zero_and_isMultiplicative_iff_leftMul_isRepresentation`, and
      `HomPreMalcev.HomPreMalcevAlgebra.isRepresentation_leftMul_toHomBracketAlgebra`.

### Section 4 (`Deformations.lean`)

12. **Nijenhuis elements (Definition 4.5, `main.tex:1544–1551`), trivial deformations (Theorem 4.1,
    `main.tex:1561–1608`), and Nijenhuis operators (Propositions 4.3–4.4, `main.tex:1622–1654`)**:
    - Definition 4.5 (`main.tex:1544–1551`) defines `Nij(T)` solely by `α(x) = x` together with the
      three quadratic Nijenhuis conditions of Definition 4.5 extracted from the `t²`
      coefficients in `main.tex:1510–1538`. However, for `φ_t = Id_A + t ad_x` and
      `ψ_t = Id_V + t ϱ(x)` to form a morphism of Kupershmidt operators (as required by triviality
      in Theorem 4.1) and for the proof steps on `main.tex:1588–1599` and `1649–1651` to hold,
      `ad_x` and `ϱ(x)` must also satisfy the linear `t¹` derivation/action laws
      `[x, [y, z]] = [[x, y], z] + [y, [x, z]]`, `ϱ([x, y])a = ϱ(x)ϱ(y)a - ϱ(y)ϱ(x)a`, and
      `α([x, y]) = [x, α(y)]` (the last being automatic when `A` is multiplicative and `α(x) = x`,
      whereas the first two are nontrivial for general Hom-Malcev algebras and twisted/non-Lie
      representations, and are extracted directly from any trivial deformation when `2` is
      torsion-free/invertible). Similarly, Proposition 4.3 (`main.tex:1622–1634`) invokes
      Proposition 3.2, so multiplicativity of the Hom-pre-Malcev algebra is needed for the
      sub-adjacent algebra to be Hom-Malcev while the Nijenhuis operator identity itself passes
      unconditionally to `P.toHomBracketAlgebra`.
    - **Counterexample**: `HomMalcev.verbatimNijenhuisCounterexample_sharpness` (`Deformations.lean`)
      constructs on the multiplicative, regular, involutive Hom-Malcev algebra
      `abelianHomMalcev K (Fin 3 → K)` a representation `(ϱ, id)` (`β = id`), Kupershmidt operator
      `T`, and element `x ∈ nijenhuisSet A ϱ T` satisfying verbatim Definition 4.5 for which
      `𝓣_x = T ∘ ϱ(x) + [T(-), x]` is neither an infinitesimal deformation of `T` nor a trivial
      deformation of `T`, and `ϱ(x)` is not a Nijenhuis operator on `kupershmidtHomPreMalcev`.
    - **Repaired statements**: `HomMalcev.IsTrivialDeformation.exists_isStrongNijenhuisElement`,
      `HomMalcev.IsStrongNijenhuisElement.trivial_infDeformation`,
      `HomPreMalcev.IsNijenhuis.toHomBracketAlgebra`,
      `HomPreMalcev.IsNijenhuis.toHomBracketAlgebra_of_isMultiplicative`,
      `HomMalcev.IsStrongNijenhuisElement.isNijenhuis_kupershmidtHomPreMalcev`, and
      `HomMalcev.IsStrongNijenhuisElement.isNijenhuis_kupershmidtAssociatedHomBracket` (with joint
      non-Lie intended-domain witness `HomMalcev.twistedMalcev5DNijenhuis_joint_witness`).
