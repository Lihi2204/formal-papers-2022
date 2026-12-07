# On Additive MDS Codes with Linear Projections (`arXiv:2209.09767`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sam Adriaensen and Simeon Ball, *"On additive MDS codes with linear
projections"* (`arXiv:2209.09767`, DOI: `10.1016/j.ffa.2023.102255`), formalized on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_2209_09767`.

All original results of the paper — Sections 1, 2, 3, and 5, including the main theorems for
$k = 3$ (Theorems 1.1 / 5.15) and $k > 3$ (Theorems 1.2 / 5.7), the Singleton bound, the
code–projective-system–pseudo-arc correspondence, Desarguesian spread characterizations, code and
geometric projections, standard form and $\mathbb{F}_q$-equivalence, the $k = 4$ tightness
construction (Lemma 5.8 and its MDS criterion), the Dickson-matrix and $(Prop_m)$ analysis
(Lemmas 5.10–5.14), and all non-vacuity witnesses — together with all cited Section 4
spread-extension theorems and their coding-theoretic translations (`result_4_2` and
`result_4_5_part1` with the strict bound $A.\mathrm{ncard} < |\iota|$ of Penttila–Van de Voorde
2013, Theorem 3.1 rather than `main.tex`'s informal `"at least"`; `result_4_3` and
`result_4_5_part2`; `result_4_4`, `result_4_4_of_odd`, `result_4_6`, and `result_4_6_of_odd` with
the repaired sharp bounds; and the $\mathbb{F}_4$ sharpness counterexample) are proved with zero
`sorry` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
Results 4.2–4.4 imported from
`PaperLib.LinearAlgebra.Projectivization.DesarguesianSpreadExtension`, the coding-theoretic
bridges in `Geometry.lean`, and the observation recovering Result 4.6 for $n \ge 2q + 3$ from
Theorem 1.1 (`resGamboaCodes_of_thmMainK3`).

## Source & Attribution

- **Title**: *On additive MDS codes with linear projections*
- **Author(s)**: Sam Adriaensen, Simeon Ball
- **Copyright**: Copyright © 2022 Sam Adriaensen, Simeon Ball (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.09767 (`arXiv:2209.09767v1`); DOI: https://doi.org/10.1016/j.ffa.2023.102255
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Paper modules (`Papers/arxiv_2209_09767/`)

- [`Papers/arxiv_2209_09767.lean`](Papers/arxiv_2209_09767/) — Re-export umbrella for the package.
- [`Defs.lean`](Papers/arxiv_2209_09767/Defs.lean) — Core paper definitions (`FLinearCode`, `IsFqEquivalent`,
  `IsEquivalentToSubfieldLinear`, `IsEquivalentToLinear`, `IsAdditiveMDS`, `codeProj`,
  `codeProjSet`, `IsHyperplane`, `projSystemMinDist`, `IsProjectiveHSystem`, `IsPGLEquivalent`,
  `IsGeneralizedQuadrangleOfOrder`, `standardFormCode`, `IsInStandardForm`,
  `IsSubfieldSemilinear`, `HasPropM`, `IsMonomialEndo`, `maxLinearMDSLength`) and recalls of
  `PaperLib` pseudo-arc / Desarguesian spread definitions.
- [`CodesAndProjSystems.lean`](Papers/arxiv_2209_09767/CodesAndProjSystems.lean) — Section 2–3 preliminaries: Singleton
  bound, invariance of parameters under $\mathbb{F}_q$-equivalence, MDS characteristic
  restriction-bijectivity property, stability of MDS and linearity under projections, basis
  independence of associated projective $h$-systems, and the bijection between
  $\mathbb{F}_q$-equivalence classes of codes and $\mathrm{PGL}$-orbits of projective $h$-systems.
- [`Geometry.lean`](Papers/arxiv_2209_09767/Geometry.lean) — Section 3–4 geometry: matrix model of Desarguesian spreads,
  additive MDS codes $\iff$ pseudo-arcs (Result 3.4), equivalence to linear codes $\iff$
  containment in a Desarguesian spread (Lemma 3.6), compatibility of code projection with geometric
  projection (Lemma 3.10 and its subset generalization), generalized quadrangle bridge
  (`Configuration.IsGeneralizedQuadrangle`), and geometric-to-coding projection bridges.
- [`Section4Results.lean`](Papers/arxiv_2209_09767/Section4Results.lean) — Section 4 cited classification results
  (`result_4_2`, `result_4_3`, `result_4_4`, `result_4_4_of_odd`), the $\mathbb{F}_4$ sharpness
  counterexample (`exists_counterexample_result_4_4_card_four`), and their coding-theoretic
  translations (`result_4_5_part1`, `result_4_5_part2`, `result_4_6`, `result_4_6_of_odd`).
- [`StandardFormAndKLarge.lean`](Papers/arxiv_2209_09767/StandardFormAndKLarge.lean) — Section 5 foundation: placing
  additive MDS codes into standard form, Lemma 5.2 (`lmEqLin`), Remark 5.4 (`conj_comp_qFrobPow`,
  `exists_conj_coeff_zero_ne_zero`), and elementary bounds and monotonicity for $n_q(k)$
  (`maxLinearMDSLength`).
- [`CaseKLarge.lean`](Papers/arxiv_2209_09767/CaseKLarge.lean) — Section 5.1 ($k \ge 4$): Lemma 5.6 (`lmSemiLin`),
  Theorems 5.7 and 1.2 (`thmMainKLarge_part1`, `thmMainKLarge_part2`, `thmMainKLargeIntro_part1`,
  `thmMainKLargeIntro_part2`), and the $k = 4$ tightness example (Lemma 5.8 `lemma_5_8` and MDS
  criterion `isAdditiveMDS_modifiedK4Code`).
- [`CaseK3.lean`](Papers/arxiv_2209_09767/CaseK3.lean) — Section 5.2 ($k = 3$) Dickson-matrix and linearized-polynomial
  machinery: Lemma 5.12 (`lmAtLeastOneZeroCoeff` and sharp version `lmAtLeastOneZeroCoeff_sharp`),
  Lemma 5.13 (`HasPropM.inv_left`, `HasPropM.inv_right`), Lemma 5.14 (`lmTwoNonZeroCoeff`), and
  monomiality consequences for $h = 2$ and $h = 3$.
- [`CaseK3Main.lean`](Papers/arxiv_2209_09767/CaseK3Main.lean) — Section 5.2 main results: Lemma 5.10 (`lmProp`),
  Theorems 1.1 / 5.15 (`thmMainK3_h2`, `thmMainK3_h3`, `thmMainK3`), the Section 4 observation
  recovering Result 4.6 for $n \ge 2q + 3$ (`resGamboaCodes_of_thmMainK3`), and concrete
  non-vacuity witnesses for $h = 2$ ($\mathbb{F}_9 / \mathbb{F}_3$, length $10$) and $h = 3$
  ($\mathbb{F}_8 / \mathbb{F}_2$, length $9$).
- [`Witnesses.lean`](Papers/arxiv_2209_09767/Witnesses.lean) — Unconditional non-degenerate joint-hypothesis witnesses
  under standard Lean axioms for Theorems 1.2 / 5.7, Lemma 5.8, generalized quadrangles of order
  $(s, t)$, property $(Prop_m)$, and standard-form codes.

### Supporting `PaperLib/` modules

- `PaperLib.FieldTheory.Finite.DicksonAlgebra` — Evaluation isomorphism between
  $q$-linearized coefficient tuples and $\mathbb{F}_q$-linear endomorphisms of $\mathbb{F}_{q^h}$,
  Dickson ($q$-circulant) matrix multiplicativity, invertibility, and cofactor/submatrix
  determinant identities (standard Lean axioms only).
- `PaperLib.LinearAlgebra.Projectivization.PseudoArc` — Projective pseudo-arcs, pseudo-ovals,
  Desarguesian spreads, projective projections, projection stability, and concrete finite-field
  witnesses (standard Lean axioms only).
- `PaperLib.LinearAlgebra.Projectivization.OddConicArc` — Nondegenerate ternary quadratic form
  in characteristic $\ne 2$ and explicit construction of a $6$-point non-conic planar arc over
  finite fields of odd order $q \ge 9$ (standard Lean axioms only).
- `PaperLib.LinearAlgebra.Projectivization.PseudoArcCoords` — Trace-adjoint conjugation on
  $\mathrm{End}_F(E)$, algebra-homomorphism embedding from Desarguesian spreads on $W \times W$,
  normalized coordinates for parameter-$3$ pseudo-arcs with a Desarguesian projection, and the
  associated planar arc via trace adjoints (standard Lean axioms only).
- `PaperLib.LinearAlgebra.Projectivization.OddPseudoSpread` — Quadratic $q$-linearized rigidity
  and the odd-characteristic Desarguesian spread extension theorem for parameter-$3$ pseudo-arcs,
  plus the $5$-element non-Desarguesian sharpness witness over $\mathbb{F}_9 / \mathbb{F}_3$
  (standard Lean axioms only).
- `PaperLib.LinearAlgebra.Projectivization.EvenOvalRigid` — Even-characteristic prime-degree
  unit-coset rigidity, affine-coset collineation characterization, and exclusion of nontrivial
  semilinear $q$-linearized power relations (standard Lean axioms only).
- `PaperLib.LinearAlgebra.Projectivization.EvenOvalSpread` — Subfield algebra embeddings,
  missing-slope completion in characteristic $2$, the Rottey–Van de Voorde–Thas prime-degree
  even-characteristic pseudo-oval spread extension theorem, and its $65$-element
  $\mathbb{F}_{64}/\mathbb{F}_4$ witness (standard Lean axioms only).
- `PaperLib.LinearAlgebra.Projectivization.SpreadAlgebra` — Bose's odd-order planar-arc bound,
  Desarguesian spread algebra embedding on a direct square, and double-ratio rigidity for distinct
  quadratic subfields inside $\mathrm{End}_F(W)$ (standard Lean axioms only).
- `PaperLib.LinearAlgebra.Projectivization.LineSpreadBound` — Cardinality obstruction for
  non-Desarguesian pseudo-arcs of lines whose $(k - 2)$-subset projections from a $(k + 1)$-frame
  lie in Desarguesian spreads modeled on $E^2$ (standard Lean axioms only).
- `PaperLib.LinearAlgebra.Projectivization.LineSpreadCounterexample` — Explicit $\mathbb{F}_4$
  sharpness counterexample at $k = 3$, $|\iota| = 7 = |F| + k$ proving that the strict bound
  $|\iota| > |F| + k$ cannot be relaxed in even characteristic (standard Lean axioms only).
- `PaperLib.LinearAlgebra.Projectivization.DesarguesianSpreadExtension` — Shared Desarguesian
  spread containment and non-conic planar-arc cardinality predicates (`SubsetDesarguesianSpread`,
  `ExceedsNonConicPlanarArcCard`), the Penttila–Van de Voorde odd-characteristic theorem
  (`penttila_van_de_voorde_pseudoArc_spread`), the Rottey–Van de Voorde–Thas even-characteristic
  theorem (`rottey_van_de_voorde_thas_pseudoOval_spread`), the Ball–Gamboa–Lavrauw theorems
  (`ball_gamboa_lavrauw_pseudoArc_line_spread`,
  `ball_gamboa_lavrauw_pseudoArc_line_spread_of_odd`), unconditional base cases, and the explicit
  $\mathbb{F}_4$ sharpness counterexample
  (`exists_counterexample_ball_gamboa_lavrauw_card_four`), all proved strictly under standard Lean
  axioms.

## Paper-to-Lean Index

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2209_09767.*`) | Module |
|---|---|---|
| Theorem 1.1 / Theorem 5.15 (`ThmMainK=3`, L123, L1209) | `thmMainK3`, `thmMainK3_h2`, `thmMainK3_h3` | `CaseK3Main.lean` |
| Theorem 1.2 (`ThmMainKLargeIntro`, L134) | `thmMainKLargeIntro_part1`, `thmMainKLargeIntro_part2` | `CaseKLarge.lean` |
| Definition 2.1 (`DefEq`, L184) | `IsFqEquivalent` | `Defs.lean` |
| Theorem 2.2 (Singleton bound, L198) | `singleton_bound`, `singleton_bound_fLinearCode` | `CodesAndProjSystems.lean` |
| Remark 3.1 (basis independence, L238) | `associatedProjSystem_basis_indep` | `CodesAndProjSystems.lean` |
| Definition 3.2 (projective $h$-system, L267) | `IsProjectiveHSystem`, `isFqEquivalent_iff_associatedProjSystem_pglEquivalent` | `Defs.lean`, `CodesAndProjSystems.lean` |
| Definition 3.3 (pseudo-arc, L311) | `IsPseudoArc` | `Defs.lean` |
| Result 3.4 (Gamboa: MDS $\iff$ pseudo-arc, L319) | `isAdditiveMDS_iff_isPseudoArc` | `Geometry.lean` |
| Definition 3.5 (spread / Desarguesian spread, L325) | `stdDesarguesianSpread`, `IsDesarguesianSpread`, `map_coordEquivFin_span_eq_range_blockMulMatrix` | `Defs.lean`, `Geometry.lean` |
| Lemma 3.6 (linear $\iff$ Desarguesian spread, L369) | `isEquivalentToLinear_iff_subset_desarguesianSpread` | `Geometry.lean` |
| Definition 3.7 (code projection / shortening, L424) | `codeProj`, `codeProjSet` | `Defs.lean` |
| Definition 3.9 (projective projection, L446) | `projSystemProj`, `projSystemProjSet` | `Defs.lean` |
| Lemma 3.10 (`LmProjDifferentDef`, L451, L486) | `associatedProjSystem_codeProj_pglEquivalent`, `associatedProjSystem_codeProjSet_pglEquivalent` | `Geometry.lean` |
| Definition 4.1 (generalized quadrangle, L496) | `IsGeneralizedQuadrangleOfOrder`, `isGeneralizedQuadrangle_of_order` | `Defs.lean`, `Geometry.lean` |
| Results 4.2–4.4 (spread extensions, L531–549) | `result_4_2` (strict bound $A.\mathrm{ncard} < |\iota|$ matching Penttila–Van de Voorde 2013 Thm. 3.1), `result_4_3`, `result_4_4` (sharp strict bound $|F| + k < |\iota|$), `result_4_4_of_odd` ($|F| + k \le |\iota|$ for odd $|F|$), `exists_counterexample_result_4_4_card_four` | `Section4Results.lean` |
| Results 4.5–4.6 (coding translations, L553–568) | `result_4_5_part1` (strict bound $A.\mathrm{ncard} < |\iota|$ matching Penttila–Van de Voorde 2013 Thm. 3.1), `result_4_5_part2`, `result_4_6` (sharp strict bound $|F| + k < |\iota|$), `result_4_6_of_odd` ($|F| + k \le |\iota|$ for odd $|F|$) | `Section4Results.lean` |
| Observation (L570: Result 4.6 for $n \ge 2q+3$) | `resGamboaCodes_of_thmMainK3` | `CaseK3Main.lean` |
| Definition 5.1 (standard form, L610) | `IsInStandardForm`, `exists_standardForm_of_isAdditiveMDS` | `Defs.lean`, `StandardFormAndKLarge.lean` |
| Lemma 5.2 (`LmEqLin`, L624) | `lmEqLin` | `StandardFormAndKLarge.lean` |
| Remark 5.4 (`RmkLinCoeff`, L704) | `conj_comp_qFrobPow`, `exists_conj_coeff_zero_ne_zero` | `StandardFormAndKLarge.lean` |
| Definition 5.5 ($n_q(k)$ and bounds, L715–722) | `maxLinearMDSLength`, `maxLinearMDSLength_le_card_add_sub_one`, `card_add_one_le_maxLinearMDSLength`, `maxLinearMDSLength_eq_add_one_of_card_le`, `maxLinearMDSLength_mono_extension` | `Defs.lean`, `StandardFormAndKLarge.lean` |
| Lemma 5.6 (`LmSemiLin`, L724) | `lmSemiLin` | `CaseKLarge.lean` |
| Theorem 5.7 (`ThmMainKLarge`, L753) | `thmMainKLarge_part1`, `thmMainKLarge_part2` | `CaseKLarge.lean` |
| Lemma 5.8 & MDS criterion (L852, L879) | `lemma_5_8`, `isAdditiveMDS_modifiedK4Code` | `CaseKLarge.lean` |
| Definition 5.9 (`DfProp`, L907) | `HasPropM` | `Defs.lean` |
| Lemma 5.10 (`LmProp`, L918) | `lmProp` | `CaseK3Main.lean` |
| Definition 5.11 (Dickson matrix, L950) | `FiniteField.dicksonMatrix_qLinearizedComp`, `FiniteField.dicksonMatrix_submatrix_zero_det` | `PaperLib/.../DicksonAlgebra.lean` |
| Lemma 5.12 (`LmAtLeastOneZeroCoeff`, L1023) | `lmAtLeastOneZeroCoeff`, `lmAtLeastOneZeroCoeff_sharp` | `CaseK3.lean` |
| Lemma 5.13 (`LmInverse`, L1124) | `HasPropM.inv_left`, `HasPropM.inv_right` | `CaseK3.lean` |
| Lemma 5.14 (`LmTwoNonZeroCoeff`, L1141) | `lmTwoNonZeroCoeff` | `CaseK3.lean` |

## Scope Clarifications

- **Strict planar-arc bound in Result 4.2 and Result 4.5, Part 1 (`main.tex:531-534`, `main.tex:553-560`)**:
  The informal prose of `main.tex:532, 557` states the cardinality threshold as *"at least the size of
  the largest arc in $\mathrm{PG}(2, q^h)$ which isn't contained in a conic"* ($n \ge M$), whereas
  Penttila and Van de Voorde (*Extending pseudo-arcs in odd characteristic*, Finite Fields Appl.
  **22** (2013), 101–113, Theorem 3.1) prove the theorem under the **strict** inequality $n > M$
  (`A.ncard < Fintype.card ι` for every non-conic planar arc $A \subseteq \mathrm{PG}(2, E)$, so
  that every $n$-arc in $\mathrm{PG}(2, q^h)$ lies in a conic). `result_4_2` and
  `result_4_5_part1` (as well as `PaperLib.Projectivization.penttila_van_de_voorde_pseudoArc_spread`)
  formalize this exact strict bound; no counterexample at the equality threshold $n = M$ is
  asserted or known.

## Formalization Notes

- **Boundary condition in Result 4.4 and Result 4.6 (`main.tex:546-549`, `main.tex:563-568`, `arXiv:2209.09767`)**:
  The source preprint states Result 4.4 (and its coding-theoretic translation Result 4.6) with the
  size lower bound $n \ge q + k$ for arbitrary prime powers $q$. In even characteristic, the
  equality boundary $n = q + k$ admits a counterexample: over $F = \mathbb{F}_4$ with quadratic
  extension $E = \mathbb{F}_{16}$ and $k = 3$, taking six scalar lines corresponding to a
  $6$-point hyperoval in $\mathrm{PG}(2, \mathbb{F}_4)$ together with a seventh non-commuting line
  $\{(A w, B w, w) : w \in \mathbb{F}_4^2\}$ yields a $7$-element pseudo-arc of lines
  ($|\iota| = 7 = q + k$) whose four $1$-element projections from the standard $4$-frame $S_0$ all
  lie in Desarguesian spreads modeled on $\mathbb{F}_{16}^2$, yet the pseudo-arc is not contained
  in any Desarguesian spread modeled on $\mathbb{F}_{16}^3$ (proved under standard Lean axioms in
  `Papers.arxiv_2209_09767.exists_counterexample_result_4_4_card_four` and
  `PaperLib.Projectivization.exists_counterexample_ball_gamboa_lavrauw_card_four`). For general
  finite fields $F$, tightening the hypothesis to the sharp strict inequality $n > q + k$
  (`result_4_4`, `result_4_6`), and for odd $q$ keeping $n \ge q + k$ (`result_4_4_of_odd`,
  `result_4_6_of_odd`), restores validity; all four theorems are proved strictly under standard Lean
  axioms.
