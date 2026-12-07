# Categorification of Negative Information using Enrichment (`arXiv:2207.13589`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the category-theoretic framework of *nategories*, its motivating examples
(thin categories, canonical constructions, $\mathbf{Berg}_{h,\sigma}$, and co-design $\mathbf{DP}$),
and its characterization via enrichment in the Dialectica category $\mathbf{GSet}$.

## Formalization Notes

Compiled-source statement discrepancies identified during the Lean 4 formalization of Andrea
Censi, Emilio Frazzoli, Jonathan Lorand, and Gioele Zardini, *Categorification of Negative
Information using Enrichment* (`arXiv:2207.13589`, EPTCS 380, 2023, pp. 22–40,
`doi:10.4204/EPTCS.380.2`; compiled source in `main.tex` under
`proceedings=true`, `showslides=false`).

### 1. Exactness of the `ℝ≥0 ∪ {+∞}` Lower-Bound Nategory on $\mathbf{Berg}_{h,\sigma}$

- **Source location**: `50-berg-ex.tex`, Section 5,
  lines 195–201 (`arXiv:2207.13589`).
- **Note**: For the nategory `bergNonnegNategory` on $\mathbf{Berg}_{h,\sigma}$ with
  norphisms $\mathrm{Nom}(a, b) = \mathbb{R}_{\geq 0} \cup \{+\infty\}$ and catalyst composition
  $f \triangleright n = \max\{n - \mathrm{length}(f), 0\}$, the paper asserts that when
  $n < \mathrm{length}(f)$ the set
  $J(f \triangleright n) = \{g : \mathrm{length}(g) < \max\{n - \mathrm{length}(f), 0\}\}$ is
  empty and differs from
  $\mathrm{pre}_f^{-1}(J(n)) = \{g : \mathrm{length}(g) + \mathrm{length}(f) < n\}$, concluding
  that "The nategory is not exact."
  However, every morphism $g$ in $\mathbf{Berg}_{h,\sigma}$ has nonnegative arc length
  $\mathrm{length}(g) \geq 0$ (`Papers.arxiv_2207_13589.Berg.BergHom.length_nonneg`). Therefore,
  whenever $n \leq \mathrm{length}(f)$, we have $\mathrm{length}(f) + \mathrm{length}(g) \geq
  \mathrm{length}(f) \geq n$, so $\mathrm{pre}_f^{-1}(J(n))$ is also empty. Consequently, the two
  sets coincide for all $n \in \mathbb{R}_{\geq 0} \cup \{+\infty\}$ and all $f, g$, and
  `bergNonnegNategory` is in fact exact. (By contrast, in the integer version `bergIntNategory`,
  $\lfloor n - \mathrm{length}(f) \rfloor$ genuinely breaks exactness.)
- **Formal verification**:
  - `Papers.arxiv_2207_13589.Berg.isExact_bergNonnegNategory` in
    [`BergNategories.lean`](Papers/arxiv_2207_13589/BergNategories.lean#L129) proves
    `(bergNonnegNategory h σL σU).IsExact` for every elevation function `h` and steepness interval
    `[σL, σU]`, directly contradicting the non-exactness claim at `50-berg-ex.tex` lines 195–201.
  - `Papers.arxiv_2207_13589.Berg.incompatSet_bergNonnegNategory_eq_empty_of_le` in
    [`BergNategories.lean`](Papers/arxiv_2207_13589/BergNategories.lean#L154) explicitly verifies that both sets equal `∅`
    whenever $n \leq \mathrm{length}(f)$.

### 2. Sign of the Downhill Steepness-Altitude Schema

- **Source location**: `50-berg-ex.tex`, Section 5,
  display  at lines 330–334 (`arXiv:2207.13589`).
- **Note**: For objects $a = \langle p^1, v^1 \rangle$ and $b = \langle p^2, v^2 \rangle$
  with $p^1_z - p^2_z > 0$ (hiking downhill), the schema proposes the norphism
  $|p^1_z - p^2_z| / \sigma_L : a \nrightarrow b$ inside the `ℝ≥0 ∪ {+∞}` lower-bound setting.
  Whenever downhill motion is permitted by the steepness interval $\sigma = [\sigma_L, \sigma_U]$,
  we must have $\sigma_L < 0$ (for instance $\sigma = [-0.57, 0.57]$ or $\sigma = [-0.57, 0]$ in
  lines 90–92; when $\sigma_L \geq 0$, no downhill paths exist at all). For $\sigma_L < 0$, the
  ratio $|p^1_z - p^2_z| / \sigma_L$ is strictly negative and thus does not lie in
  $\mathbb{R}_{\geq 0} \cup \{+\infty\}$.
- **Sharp amended statement and counterexample**:
  - `Papers.arxiv_2207_13589.Berg.altitude_downhill_div_neg` in
    [`BergSchemas.lean`](Papers/arxiv_2207_13589/BergSchemas.lean#L342) proves $|a.\mathrm{pos}_z - b.\mathrm{pos}_z| /
    \sigma_L < 0$ whenever $\sigma_L < 0$ and $b.\mathrm{pos}_z < a.\mathrm{pos}_z$, and
    `Papers.arxiv_2207_13589.Berg.exists_downhill_div_neg_sloped_mountain` in
    [`BergSchemas.lean`](Papers/arxiv_2207_13589/BergSchemas.lean#L354) exhibits a concrete $C^1$ downhill mountain and
    valid path witnessing this strict negativity.
  - `Papers.arxiv_2207_13589.Berg.altitude_lower_bound` in
    [`BergSchemas.lean`](Papers/arxiv_2207_13589/BergSchemas.lean#L304) proves the sharp positive lower bound
    $|a.\mathrm{pos}_z - b.\mathrm{pos}_z| / |\sigma_L| \leq \mathrm{length}(f)$ for all
    $f : a \to b$ when $\sigma_L < 0$ and $b.\mathrm{pos}_z < a.\mathrm{pos}_z$.
  - `Papers.arxiv_2207_13589.Berg.isEmpty_hom_of_altitude_decrease_of_nonneg` in
    [`BergSchemas.lean`](Papers/arxiv_2207_13589/BergSchemas.lean#L324) proves `IsEmpty (a ⟶ b)` when $0 \leq \sigma_L$
    and $b.\mathrm{pos}_z < a.\mathrm{pos}_z$.

## Source & Attribution

- **Title**: *Categorification of Negative Information using Enrichment*
- **Author(s)**: Andrea Censi, Emilio Frazzoli, Jonathan Lorand, Gioele Zardini
- **Copyright**: Copyright © 2022–2023 Andrea Censi, Emilio Frazzoli, Jonathan Lorand, Gioele
  Zardini (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2207.13589> (`arXiv:2207.13589v3`, published in *Proceedings
  of the Fifth International Conference on Applied Category Theory (ACT 2022)*, EPTCS 380, 2023,
  pp. 22–40, DOI: <https://doi.org/10.4204/EPTCS.380.2>)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope & Foundations

Every formalizable compiled statement in `main.tex` (with
`proceedings=true`, `showslides=false`, excluding commented-out material and uncompiled appendices)
is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s. All paper-local declarations live inside `namespace Papers.arxiv_2207_13589`.

The formalization builds directly on canonical mathematical carriers:

- **Dialectica categories**:
  [`PaperLib/CategoryTheory/Dialectica/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/CategoryTheory/CategoricalLogic/Dialectica/Basic.lean)
  and
  [`PaperLib/CategoryTheory/Dialectica/Monoidal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/CategoryTheory/CategoricalLogic/Dialectica/Monoidal.lean)
  formalize Valeria de Paiva's category `CategoryTheory.Dialectica.GSet` and its disjunctive
  symmetric monoidal structure `CategoryTheory.Dialectica.DisjGSet`, corresponding to
  $(\mathbf{GSet}, \sqcup)$.
- **Mountain hiking $\mathbf{Berg}_{h,\sigma}$**: [`Berg.lean`](Papers/arxiv_2207_13589/Berg.lean),
  [`BergNategories.lean`](Papers/arxiv_2207_13589/BergNategories.lean), and [`BergSchemas.lean`](Papers/arxiv_2207_13589/BergSchemas.lean) model
  the embedded $C^1$ surface $\mathbb{M}_h \subset \mathbb{R}^3$ in `EuclideanSpace ℝ (Fin 3)`,
  its tangent bundle $T\mathbb{M}_h$, $C^1$ curves with nonvanishing horizontal speed and
  steepness in $[\sigma_L, \sigma_U]$, associative path concatenation, Euclidean arc length via
  interval integrals and the Fundamental Theorem of Calculus, all three lower-bound nategories,
  and all four lower-bound schemas.
- **Co-design $\mathbf{DP}$**: [`DesignProblems.lean`](Papers/arxiv_2207_13589/DesignProblems.lean) builds directly on
  Mathlib's `PartOrd` and monotone profunctors `OrderDual F × R →o Bool`.
- **Enriched categories**: [`Enrichment.lean`](Papers/arxiv_2207_13589/Enrichment.lean) instantiates Mathlib's
  `CategoryTheory.EnrichedCategory DisjGSet C`, connects it to `ForgetEnrichment`, proves the
  five action-compatibility axioms, and establishes an explicit equivalence with action-compatible
  nategories.

## Module Structure

- [`Papers/arxiv_2207_13589.lean`](Papers/arxiv_2207_13589/): umbrella module re-exporting all
  sections.
- [`PaperLib/CategoryTheory/Dialectica/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/CategoryTheory/CategoricalLogic/Dialectica/Basic.lean)
  and
  [`PaperLib/CategoryTheory/Dialectica/Monoidal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/CategoryTheory/CategoricalLogic/Dialectica/Monoidal.lean)
  (Paper Section 7): `GSet`, Boolean-morphism equivalence, `DisjGSet`, and
  `DisjGSet.unitHomEquivAnswer`.
- [`Nategory.lean`](Papers/arxiv_2207_13589/Nategory.lean) (Paper Sections 2–3): thin-category duality and catalyst rules,
  `thinRefutation`, `Papers.arxiv_2207_13589.Nategory`, `IsExact`, `IsActionCompatible`, and the
  set-theoretic `precomp`/`postcomp` preimage characterization.
- [`Canonical.lean`](Papers/arxiv_2207_13589/Canonical.lean) (Paper Section 4): the four canonical constructions `empty`,
  `singleton`, `powerset`, and `weak`, including uniqueness, exactness, and failure-of-neutrality
  proofs.
- [`Berg.lean`](Papers/arxiv_2207_13589/Berg.lean) (Paper Section 5): $\mathbf{Berg}_{h,\sigma}$, embedded surface
  $\mathbb{M}_h$, tangent bundle $T\mathbb{M}_h$, $C^1$ paths, arc length additivity, and
  explicit linear-slope path constructions.
- [`BergNategories.lean`](Papers/arxiv_2207_13589/BergNategories.lean) (Paper Section 5): the `ℝ≥0∞`, `WithTop ℝ`, and
  `WithTop ℤ` lower-bound nategories, path optimality via lower bounds, and flat-plane
  counterexamples (`not_isExact_bergIntNategory_flat`, `not_ncompLeft_comp_bergIntNategory_flat`,
  `not_isActionCompatible_bergIntNategory_flat`, `ceil_violates_incompat_ncompLeft`,
  `ceil_violates_incompat_ncompRight`, `round_violates_incompat_ncompLeft`,
  `round_violates_incompat_ncompRight`).
- [`BergSchemas.lean`](Papers/arxiv_2207_13589/BergSchemas.lean) (Paper Section 5): all four norphism lower-bound schemas
  (nonnegativity, ambient Euclidean distance, intrinsic geodesic distance, and steepness-altitude
  bounds), plus concrete $C^1$ sloped-mountain witnesses (`exists_downhill_div_neg_sloped_mountain`,
  `exists_optimal_path_sloped_mountain`).
- [`DesignProblems.lean`](Papers/arxiv_2207_13589/DesignProblems.lean) (Paper Section 6): `DP`, `dpNategory`, exactness
  and action compatibility, the pears–CHF–raisins example (`pears_raisins_eval`), and the
  strictly-more conservation norphism schema (`strictIncreaseNP`).
- [`Enrichment.lean`](Papers/arxiv_2207_13589/Enrichment.lean) (Paper Section 8): `PN`, `categoryOfEnrichedDisjGSet`,
  `nategoryOfEnrichedDisjGSet`, `isActionCompatible_nategoryOfEnrichedDisjGSet`,
  `isExact_nategoryOfEnrichedDisjGSet_iff`, `enrichedDisjGSetEquivActionCompatibleNategory`,
  counterexamples (`weak_ne_nategoryOfEnrichedDisjGSet`,
  `bergIntNategory_flat_ne_nategoryOfEnrichedDisjGSet`), and positive enrichment lifts.
- `## Formalization Notes`: two compiled-source statement discrepancies identified during
  formalization, with Lean proofs.
