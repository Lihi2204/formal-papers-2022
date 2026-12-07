# `arxiv-2203.04492`: Bounds for sets with few distances distinct modulo a prime ideal

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Hiroshi Nozaki,
*Bounds for sets with few distances distinct modulo a prime ideal* (`arXiv:2203.04492v3`,
`main.tex`), exported through `Papers/arxiv_2203_04492.lean` under
`namespace Papers.arxiv_2203_04492`. All theorems depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below document the standard mathematical conventions made explicit in the Lean 4
formalization of `arXiv:2203.04492v3`, together with the properness hypothesis needed in
Theorem 3.4. All paper-specific declarations below reside in `namespace Papers.arxiv_2203_04492`.

### 1. Nonzero Prime Ideals $\mathfrak{p} \neq (0)$ in Section 2 Remarks

In algebraic number theory, "prime ideal of $\mathcal{O}_K$" is frequently read as a *nonzero*
prime ideal, whereas Lean's `Ideal.IsPrime` also includes the zero ideal $\mathfrak{p} = (0) = \bot$.
In Section 2 of `main.tex`, the remarks that every prime ideal of $\mathcal{O}_K$ is maximal and
that the natural map $A/\mathfrak{p} \to A_{\mathfrak{p}}/\mathfrak{p} A_{\mathfrak{p}}$ is a
field isomorphism apply to nonzero prime ideals: at $\mathfrak{p} = \bot$, $\mathcal{O}_K$ is not a
field, so $\bot$ is not maximal, and the canonical map $\mathcal{O}_K / \bot \to A_{\bot} / \bot A_{\bot}$
identifies with the non-surjective inclusion $\mathcal{O}_K \hookrightarrow K$ (e.g., $1/2$ lies
outside its image).

- **Boundary checks** (`Papers/arxiv_2203_04492/ModPrimeBound.lean`):
  `Ideal.bot_not_isMaximal_ringOfIntegers` and
  `Ideal.not_surjective_quotient_localizationAtPrime_bot` record the $\mathfrak{p} = \bot$ case.
- **Explicit hypotheses** (`Papers/arxiv_2203_04492/ModPrimeBound.lean`):
  `Ideal.LocalizationAtPrime.isDiscreteValuationRing` and `Ideal.equivQuotLocalizationAtPrime`
  explicitly require `(hp : p ≠ ⊥)`. By contrast, `Ideal.LocalizationAtPrime.isPrincipalIdealRing`,
  Theorem 3.1 (`Set.ncard_le_of_sqDistances_mod_atPrime`), and Corollary 3.2
  (`Set.ncard_le_of_sqDistances_mod_prime`) remain valid for all prime ideals including `p = ⊥`.

### 2. Properness $I \ne \mathcal{O}_K$ (`I ≠ ⊤`) in Theorem 3.4

Theorem 3.4 states the general-ideal bound for an ideal $I$ of $A = \mathcal{O}_K$ using the
localization $A_I = S^{-1} A = \{a / s \mid a \in A, s \in S\}$ where
$S = \bigcup_{R \in (A/I)^\times} R$. For this localization to embed into $K$, the ideal $I$ must
be proper ($I \ne \mathcal{O}_K$): when $I = \top$, $0 = 1$ is a unit in the trivial ring
$A / \top$, so $0 \in S$ and $A_\top$ collapses to the zero ring. Even under a fraction-field
reading with nonzero denominators ($A_\top = K$, $I A_\top = K$), any finite collinear set
$X_N = \{(k, 0) \mid 0 \le k < N\} \subset \mathbb{R}^2$ has all squared distances in $K^\times$
and congruent to $1 \pmod{\top}$, exceeding the $s = 1$ bound
$\binom{2 + 1}{1} + \binom{2}{0} = 4$ whenever $N \ge 5$.

- **Boundary checks** (`Papers/arxiv_2203_04492/ModPrimeBound.lean`):
  `Ideal.zero_mem_unitPreimageSubmonoid_top`, `Ideal.subsingleton_localization_unitPreimage_top`,
  and `Set.not_ncard_le_of_fractionSubring_top` verify the failure at $I = \top$.
- **Formalized statements**: `Ideal.unitPreimageSubmonoid_le_nonZeroDivisors`
  (`Papers/arxiv_2203_04492/LocalizationSubring.lean`) and
  `Set.ncard_le_of_sqDistances_mod_ideal_inner` / `Set.ncard_le_of_sqDistances_mod_ideal`
  (`Papers/arxiv_2203_04492/ModPrimeBound.lean`) include the sharp hypothesis `(hI : I ≠ ⊤)`. Under
  `I ≠ ⊤`, even `I = ⊥` is sound since `unitPreimageSubmonoid ⊥ = Aˣ` and `A_⊥` embeds into `K`.
- *Minor prose remark*: In the discussion following Theorem 3.4, `main.tex` writes
  $A_{\mathfrak{p}_j}^\times = A \setminus \mathfrak{p}_j$ where the unit group of the localization
  is $A_{\mathfrak{p}_j} \setminus \mathfrak{p}_j A_{\mathfrak{p}_j}$; our formalization uses
  `(Localization.AtPrime p)ˣ` and `Ideal.unitPreimageSubmonoid_le_primeCompl` directly.

### 3. Positivity $t > 0$ in Theorem 4.1

Theorem 4.1 assumes $|X| \ge N + (N + 1)/t$ for some $t \in \mathbb{N}$, following the standard
mathematical convention $\mathbb{N} = \{1, 2, \ldots\}$ so that division by $t$ is defined. Because
Lean's `ℕ` includes `0` and real division is totalized with `a / 0 = 0`, the formalization makes
the positivity convention explicit by adding `(ht : 0 < t)` to
`Set.isIntegral_and_natDegree_minpoly_lrsRatio` and
`Set.isIntegral_and_natDegree_minpoly_lrsRatio_inner` (`Papers/arxiv_2203_04492/LRSBound.lean`).
The auxiliary lemma `Set.not_isIntegral_and_natDegree_le_zero_of_three_points` records that under
Lean's totalized `a / 0 = 0`, omitting `0 < t` would allow the vacuous $t = 0$ specialization on
$\{0, 1, 2\} \subset \mathbb{R}^1$ where the LRS ratios $4/3$ and $-1/3$ are neither integral nor
of degree $\le 0$.

## Source & Attribution

- **Title**: *Bounds for sets with few distances distinct modulo a prime ideal*
- **Author(s)**: Hiroshi Nozaki
- **Copyright**: Copyright © 2022 Hiroshi Nozaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04492 (`arXiv:2203.04492v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Layout

### Shared Library Dependencies (`PaperLib.Geometry.Euclidean.DistanceSet`)
- `PaperLib/Geometry/Euclidean/DistanceSet.lean`: umbrella export.
- `PaperLib/Geometry/Euclidean/DistanceSet/Basic.lean`: `Set.distances`, `Set.sqDistances`,
  `Set.IsDistanceSet`, congruence/similarity invariance, and injective squared-distance
  enumerations.
- `PaperLib/Geometry/Euclidean/DistanceSet/PolynomialSpace.lean`: Bannai–Bannai–Stanton
  polynomial space `EuclideanGeometry.distancePolySpace` ($P_s(R, d)$), distance-factor product
  closure, graded slice decomposition, freeness/finiteness, and exact dimension formula
  $\binom{d + s}{s} + \binom{d + s - 1}{s - 1}$.
- `PaperLib/Geometry/Euclidean/DistanceSet/LRS.lean`: characteristic-polynomial integrality and
  rational minimal-polynomial degree bounds, evaluation-matrix rank-nullity bound, and the
  Delsarte–Bannai–Bannai–Stanton bound `Set.IsDistanceSet.ncard_le`.

### Paper Modules (`Papers.arxiv_2203_04492`)
- `Papers/arxiv_2203_04492.lean`: paper umbrella module.
- `Papers/arxiv_2203_04492/LocalizationSubring.lean`: Nakayama's lemma (Theorem 2.1),
  `Localization.toFractionRing`, `Ideal.unitPreimageSubmonoid`, Jacobson containment, and
  prime-comparison maps.
- `Papers/arxiv_2203_04492/ModPrimeBound.lean`: Section 2 algebraic remarks (with `p = ⊥`
  boundary checks), Dedekind/CRT prime-dominance chain, Theorem 3.1, Theorem 3.4 (with `I ≠ ⊤`
  and `I = ⊤` boundary checks), Corollary 3.2, Theorem 1.1 (Blokhuis), and Section 3 witnesses
  (including Example 3.3 over $\mathbb{Q}(\sqrt{3})$).
- `Papers/arxiv_2203_04492/LRSBound.lean`: Section 4 LRS ratios and maximal degrees, Theorem 4.1
  (with `0 < t` and the Lean `t = 0` boundary check), Corollary 4.2, Corollary 4.3, the modular
  non-integrality obstruction in Equation (4.1), and three Section 4 intended-domain joint
  witnesses.

## Source Correspondence

All paper-specific Lean declarations listed below live in `namespace Papers.arxiv_2203_04492`
(shared polynomial-space declarations live in `PaperLib.Geometry.Euclidean.DistanceSet`).

| Source item (`arXiv:2203.04492v3`, `main.tex`) | Lean declaration(s) | Status / Notes |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 (Blokhuis mod-$p$ bound) | `Set.ncard_le_of_sqDistances_mod_natPrime`, `Set.ncard_le_of_sqDistances_mod_natPrime_inner` | Faithful (`¬ (p : ℤ) ∣ a i` ↔ `a i ≢ 0 [ZMOD p]`) + general inner-product version |
| Section 2, Algebraic remarks on $A_{\mathfrak{p}}$ | `Ideal.LocalizationAtPrime.isDiscreteValuationRing`, `.isPrincipalIdealRing`, `Ideal.equivQuotLocalizationAtPrime` | Explicit `p ≠ ⊥` for DVR and residue-field isomorphism; `p = ⊥` checks in `bot_not_isMaximal_ringOfIntegers`, `not_surjective_quotient_localizationAtPrime_bot` |
| Section 2, Theorem 2.1 (Nakayama's lemma) | `Submodule.subsingleton_of_forall_isMaximal_of_smul_top_eq_top`, `Submodule.eq_bot_of_le_smul_of_forall_isMaximal` | Faithful |
| Section 2, $P_s(\mathbb{R}^d)$ & dimension formula | `EuclideanGeometry.distancePolySpace`, `iSupIndep_distancePolyOptionFamily`, `isInternal_distancePolyOptionFamily`, `distancePolySlice_free`, `finrank_distancePolySpace_of_pos`, `finrank_distancePolySpace` | Generalizes to commutative rings / integral domains (`PaperLib`) |
| Section 3, Theorem 3.1 (mod-$\mathfrak{p}$ bound) | `Set.ncard_le_of_sqDistances_mod_atPrime`, `Set.ncard_le_of_sqDistances_mod_atPrime_inner` | Faithful + general inner-product version (also proves `X.Finite`) |
| Section 3, Corollary 3.2 (integral mod-$\mathfrak{p}$ bound) | `Set.ncard_le_of_sqDistances_mod_prime`, `Set.ncard_le_of_sqDistances_mod_prime_inner` | Faithful + general inner-product version |
| Section 3, Example 3.3 ($\mathbb{Q}(\sqrt{3})$) | `EuclideanSpace.exists_example_modPrime_tight` | Joint tightness witness (`|X| = 4`, `p = (1 + √3)`) |
| Section 3, Theorem 3.4 (general-ideal bound) | `Set.ncard_le_of_sqDistances_mod_ideal`, `Set.ncard_le_of_sqDistances_mod_ideal_inner` | Adds necessary properness `I ≠ ⊤` (`I = ⊤` checked in `zero_mem_unitPreimageSubmonoid_top`, `subsingleton_localization_unitPreimage_top`, `not_ncard_le_of_fractionSubring_top`); witnessed by `exists_example_any_ideal_nonprime` |
| Section 3, CRT & prime-ideal dominance | `Ideal.quotientUnitPreimageEquivPiPow`, `Ideal.quotientUnitPreimageToPiModAtPrime`, `Ideal.ncard_image_mod_atPrime_le_mod_ideal` | Full Dedekind CRT isomorphism chain and prime-dominance inequality |
| Section 4, LRS ratios $K_j$ & maximal degrees | `EuclideanGeometry.lrsRatio`, `EuclideanGeometry.maxLrsDegree`, `EuclideanGeometry.maxIntLrsDegree` | Faithful (`Finset.univ.erase j` over `Fin s`) |
| Section 4, Theorem 4.1 (generalized LRS theorem) | `Set.isIntegral_and_natDegree_minpoly_lrsRatio`, `Set.isIntegral_and_natDegree_minpoly_lrsRatio_inner` | Clarifies `0 < t` for $t \in \mathbb{N} = \mathbb{Z}_{>0}$; Lean `t = 0` check `not_isIntegral_and_natDegree_le_zero_of_three_points`; witnessed by `exists_octahedron_lrs_witness` |
| Section 4, Corollary 4.2 (non-integral LRS ratio) | `Set.ncard_le_of_exists_not_isIntegral_lrsRatio`, `Set.ncard_le_of_exists_not_isIntegral_lrsRatio_inner` | Faithful + general inner-product version |
| Section 4, Corollary 4.3 (improved degree bound) | `Set.ncard_lt_of_isIntegral_lrsRatio`, `Set.ncard_lt_of_isIntegral_lrsRatio_inner`, `Set.ncard_lt_of_one_lt_maxLrsDegree`, `Set.ncard_lt_of_one_lt_maxLrsDegree_inner` | Faithful (via `maxIntLrsDegree`) + rational-degree strengthening; witnessed by `exists_isosceles_coro_imp_witness` |
| Section 4, Equation (4.1) & modular non-integrality bound | `EuclideanGeometry.not_isIntegral_lrsRatio_of_mod_prime`, `Set.ncard_le_of_sqDistances_congr_prime` | Faithful + joint $\mathbb{Q}(\sqrt{3})$ witness `exists_example_eq_no_witness` |

## Verification

```bash
lake build --no-ansi -q PaperLib.Geometry.Euclidean.DistanceSet Papers.arxiv_2203_04492
lake exe runLinter --no-build PaperLib.Geometry.Euclidean.DistanceSet Papers.arxiv_2203_04492 \
  Papers.arxiv_2203_04492.LocalizationSubring Papers.arxiv_2203_04492.ModPrimeBound \
  Papers.arxiv_2203_04492.LRSBound
lake exe axioms --module Papers.arxiv_2203_04492
lake exe axioms --module PaperLib.Geometry.Euclidean.DistanceSet
```
