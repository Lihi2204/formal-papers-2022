# Formalization of `arXiv:2211.16055v2` in Lean 4

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization of *Invariant and Preserving Transforms for Cross Ratio of 4-Points in a line on Desargues Affine Plane* by Orgest Zaka and James F. Peters (`arXiv:2211.16055v2`), carried out in Lean 4 inside `namespace Papers.arxiv_2211_16055` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record (1)–(3) mathematical statements in the compiled preprint *Invariant and Preserving Transforms for Cross Ratio of 4-Points in a line on Desargues Affine Plane* by Orgest Zaka and James F. Peters (`arXiv:2211.16055v2`) that do not hold as stated under the paper's standing assumptions, together with explicit counterexamples formalized in [ErrataCounterexamples.lean](Papers/arxiv_2211_16055/ErrataCounterexamples.lean) and the corrected sharp statements proved in [SkewFieldRatio.lean](Papers/arxiv_2211_16055/SkewFieldRatio.lean), as well as (4)–(6) non-zero and non-degeneracy side conditions made explicit in [InvariantTransforms.lean](Papers/arxiv_2211_16055/InvariantTransforms.lean).

---

### 1. Section 1.4 (2-Point Ratio with Multiplicative Denominator)

- **Compiled statement (`arXiv:2211.16055v2`, Section 1.4, properties of `r(a : b) = b⁻¹ a`)**:
  The paper states that for $a, b, c \in \mathcal{K}$ with $b, c \neq 0$,
  $$r(a : bc) = c^{-1} r(a : c).$$
- **Counterexample**:
  Take $\mathcal{K} = \mathbb{R}$, $a = 1$, $b = 2$, and $c = 3$. Then
  $$r(1 : 2 \cdot 3) = 6^{-1} \cdot 1 = \frac{1}{6} \neq \frac{1}{9} = 3^{-1} \cdot (3^{-1} \cdot 1) = 3^{-1} r(1 : 3).$$
  Formalized in `erratum1_ratioTwo_mul_left_counterexample` ([ErrataCounterexamples.lean](Papers/arxiv_2211_16055/ErrataCounterexamples.lean#L35)).
- **Formalization**:
  Since $(bc)^{-1} a = c^{-1} (b^{-1} a)$ in every division ring $\mathcal{K}$, the true identity is
  $$r(a : bc) = c^{-1} r(a : b),$$
  proved in `ratioTwo_mul_left` ([SkewFieldRatio.lean](Papers/arxiv_2211_16055/SkewFieldRatio.lean#L195)).

---

### 2. Section 1.4 (Symmetry Criterion for 2-Point Ratios)

- **Compiled statement (`arXiv:2211.16055v2`, Section 1.4, properties of `r(a : b)`)**:
  The paper states that for $a, b \in \mathcal{K}$ with $b \neq 0$,
  $$r(a : b) = r(b : a) \iff a = b.$$
- **Counterexample**:
  Take $\mathcal{K} = \mathbb{R}$, $a = -1$, and $b = 1$. Then $b \neq 0$ and
  $$r(-1 : 1) = 1^{-1} (-1) = -1 = (-1)^{-1} \cdot 1 = r(1 : -1),$$
  even though $-1 \neq 1$.
  Formalized in `erratum2_ratioTwo_swap_counterexample` ([ErrataCounterexamples.lean](Papers/arxiv_2211_16055/ErrataCounterexamples.lean#L43)).
- **Formalization**:
  For nonzero $a, b \in \mathcal{K}$, $b^{-1} a = a^{-1} b$ holds if and only if $(b^{-1} a)^2 = 1$, which in a division ring is equivalent to $b^{-1} a = \pm 1$, i.e.,
  $$r(a : b) = r(b : a) \iff a = b \lor a = -b,$$
  proved in `ratioTwo_eq_swap_iff` ([SkewFieldRatio.lean](Papers/arxiv_2211_16055/SkewFieldRatio.lean#L201)).

---

### 3. Section 1.5 (Cross-Ratio of Inverses for Central First Argument)

- **Compiled statement (`arXiv:2211.16055v2`, Section 1.5, properties of `c_r(a, b; c, d)`)**:
  Following the general skew-field formula $c_r(a^{-1}, b^{-1}; c^{-1}, d^{-1}) = a \, c_r(a, b; c, d) \, a^{-1}$, the paper states that when $a$ belongs to the center $Z(\mathcal{K})$ of the skew field,
  $$c_r(a, c; b, d) = c_r(a^{-1}, b^{-1}; c^{-1}, d^{-1}).$$
- **Counterexample**:
  Take $\mathcal{K} = \mathbb{R}$ (so $Z(\mathbb{R}) = \mathbb{R}$) and $(a, b, c, d) = (1, 2, 3, 4)$. Then $1 \in Z(\mathbb{R})$, whereas
  $$c_r(1, 3; 2, 4) = \bigl[(1 - 4)^{-1}(3 - 4)\bigr] \cdot \bigl[(3 - 2)^{-1}(1 - 2)\bigr] = (-3)^{-1}(-1) \cdot 1^{-1}(-1) = -\frac{1}{3} \neq \frac{4}{3} = c_r(1^{-1}, 2^{-1}; 3^{-1}, 4^{-1}).$$
  Formalized in `erratum3_crossRatio_center_inv_counterexample` ([ErrataCounterexamples.lean](Papers/arxiv_2211_16055/ErrataCounterexamples.lean#L52)).
- **Formalization**:
  When $a \in Z(\mathcal{K})$ is nonzero (and $b, c, d \neq 0$), conjugation by $a$ acts trivially on $c_r(a, b; c, d)$ without swapping $b$ and $c$:
  $$c_r(a^{-1}, b^{-1}; c^{-1}, d^{-1}) = c_r(a, b; c, d),$$
  proved in `crossRatio_inv_of_mem_center` ([SkewFieldRatio.lean](Papers/arxiv_2211_16055/SkewFieldRatio.lean#L678)).

---

### 4. Section 2, Theorem 2 (Natural Dilation Invariance — Non-Zero / Characteristic Hypothesis)

- **Compiled statement (`arXiv:2211.16055v2`, Section 2, Theorem 2)**:
  The paper states that cross-ratios are invariant under the natural dilation $\delta_n(x) = n \cdot x$ for any fixed $n \in \mathbb{Z}$, cancelling $n^{-1} n = 1$ in the proof.
- **Formalization**:
  Over an arbitrary division ring $K$, $\delta_0(x) = 0$ collapses all points to $0$ (and more generally $n \cdot x = 0$ whenever $\operatorname{char}(K) \mid n$), so $n^{-1}$ does not exist when $(n : K) = 0$ and the cross-ratio is not preserved. The formalization makes the required non-zero / characteristic non-divisibility hypothesis `(n : K) ≠ 0` explicit in `crossRatio_naturalDilation` and `crossRatio_naturalDilation_of_neg` (and `n ≠ 0` under `[CharZero K]` in `crossRatio_naturalDilation_of_charZero`, [InvariantTransforms.lean](Papers/arxiv_2211_16055/InvariantTransforms.lean)).

---

### 5. Section 2, Theorem 3 (Inversion Invariance — Non-Zero Multiplier `p ≠ 0`)

- **Compiled statement (`arXiv:2211.16055v2`, Section 2, Theorem 3)**:
  The paper states that cross-ratios are invariant under inversion $j_P(A) = P \cdot A$ for a given point $P \in \ell^{OI}$, cancelling $P^{-1} P = I$ in the proof.
- **Formalization**:
  Because $P = O$ ($0$) has no multiplicative inverse (and collapses all points to $0$), the formalization makes the implicit side condition `p ≠ 0` explicit in `crossRatio_inversionMap` ([InvariantTransforms.lean](Papers/arxiv_2211_16055/InvariantTransforms.lean)).

---

### 6. Section 2, Theorem 4 (Möbius Transform Invariance — Non-Degeneracy Side Conditions)

- **Compiled statement (`arXiv:2211.16055v2`, Section 2, Theorem 4)**:
  The paper states that cross-ratios are invariant under the Möbius transform $\mu(X) = c_r(X, B; C, D)$, evaluating $\mu(B) = I$, $\mu(C) = O$, and $\mu(D) = \infty$.
- **Formalization**:
  To ensure $\mu(B) = 1$, $\mu(C) = 0$, $\mu(D) = \infty$, and $c_r(\mu(A), \mu(B); \mu(C), \mu(D)) = c_r(A, B; C, D)$ are well-defined without degenerate $0^{-1}$ divisions in `OnePoint K`, the formalization makes explicit the non-degeneracy hypotheses `b ≠ c`, `b ≠ d`, `c ≠ d`, and `a ≠ d` in `crossRatio_mobiusTransform` (and the corresponding hypotheses in `mobiusTransform_coe_first` and `mobiusTransform_coe_second`, [InvariantTransforms.lean](Papers/arxiv_2211_16055/InvariantTransforms.lean)).

## Source & Attribution

- **Title**: *Invariant and Preserving Transforms for Cross Ratio of 4-Points in a line on Desargues Affine Plane*
- **Author(s)**: Orgest Zaka, James F. Peters
- **Copyright**: Copyright © 2023 Orgest Zaka, James F. Peters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16055 (`arXiv:2211.16055v2`); Journal of Prime Research in Mathematics. Vol. 20 (2024), Issue 2, pp. 48 - 63
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, intermediate lemmas, propositions, theorems, and corollaries of `arXiv:2211.16055v2` (Sections 1–3) are formalized unconditionally from `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three minor algebraic misstatements in Sections 1.4 and 1.5, together with the side conditions made explicit in Section 2 Theorems 2–4, are recorded with compiling counterexamples and adjusted formulations in `## Formalization Notes` and [ErrataCounterexamples.lean](Papers/arxiv_2211_16055/ErrataCounterexamples.lean).

## Module Map

| Module | Paper Section(s) | Key Formalized Contents |
| --- | --- | --- |
| [DesarguesPlane.lean](Papers/arxiv_2211_16055/DesarguesPlane.lean) | Section 1.1 | `AreDesarguesianTriangles`, `IsDesarguesian`, `IsDilatation`, `IsTranslation`, `dilatationSubgroup`, `translationSubgroup`, `translationSubgroup_normal`, coordinate Desarguesian planes `LeftAffineLine K`, and `quaternionReal_isDesarguesian` |
| [LineOperations.lean](Papers/arxiv_2211_16055/LineOperations.lean) | Section 1.2 | `LineFrame`, `LineCoord`, geometric addition (`lineAddAux`, `lineAddAux_indep`) and multiplication (`lineMulAux`, `lineMulAux_indep`), negation, inverses, and identity laws |
| [LineMorphisms.lean](Papers/arxiv_2211_16055/LineMorphisms.lean) | Section 1.2 | Functoriality of collineations (`LineCoord.mapIso`, `iso_lineCoord_add`, `iso_lineCoord_mul`), line actions of translations/dilatations (`translation_selfLineCoord_eq_add`, `dilatation_selfLineCoord_eq_mul`), and parallel projection (`LineCoord.parallelProj`) |
| [ParallelProjection.lean](Papers/arxiv_2211_16055/ParallelProjection.lean) | Section 1.2 | Parallel-ray independence (`parallelProj_of_parallel_rays`), functorial composition (`LineFrame.parallelProj_comp`), and full additivity/multiplicativity (`parallelProj_add`, `parallelProj_mul`) |
| [LineSkewField.lean](Papers/arxiv_2211_16055/LineSkewField.lean) | Section 1.2 | Associativity, distributivity, commutativity of addition, `instDivisionRingLineCoord` (Theorem 1), Pappian commutativity (`instFieldLineCoord`), and ring isomorphisms `collineationRingEquiv` (Proposition 1), `dilatationRingEquiv` (Proposition 2), `translationRingEquiv` (Proposition 3), and `parallelProjRingEquiv` (Proposition 4) |
| [SkewFieldRatio.lean](Papers/arxiv_2211_16055/SkewFieldRatio.lean) | Sections 1.3–1.5 | Center and centralizers (`center_isField`, `centralizerDivisionRing`), conjugacy classes, 2-point ratio `ratioTwo` and range sub-skew-field $\mathcal{R}_2$ (`ratioTwoRangeSubfield`), 3-point ratio `ratioThree` and range sub-skew-field $\mathcal{R}_3$ (`ratioThreeRangeSubfield`), and 4-point cross-ratio `crossRatio` / `crossRatioOnePoint` with anharmonic, inverse, and pair-swap identities |
| [InvariantTransforms.lean](Papers/arxiv_2211_16055/InvariantTransforms.lean) | Section 2 | Cross-ratio invariance on a fixed line under natural translations (`crossRatio_naturalTranslation`, Theorem 1), natural dilations (`crossRatio_naturalDilation`, Theorem 2), inversions (`crossRatio_inversionMap`, Theorem 3), reflections (`crossRatio_reflectionMap`, Corollary), and Möbius transformations (`crossRatio_mobiusTransform`, Theorem 4), plus non-vacuity witness `quaternion_crossRatio_invariance_witness` |
| [PreservingTransforms.lean](Papers/arxiv_2211_16055/PreservingTransforms.lean) | Section 3 | Cross-ratio preservation under division-ring isomorphisms (`ringEquiv_crossRatio`), collineations (`collineation_preserves_crossRatio`), translations (`translation_preserves_crossRatio` and `crossRatio_translation_same_frame`, Theorem 5), parallel projections (`parallelProj_preserves_crossRatio`, Theorem 6), and dilatations (`dilatation_preserves_crossRatio` and `crossRatio_dilatation_same_frame`, Theorem 7), plus geometric non-vacuity witness `quaternion_plane_preserving_witness` |
| [ErrataCounterexamples.lean](Papers/arxiv_2211_16055/ErrataCounterexamples.lean) | Sections 1.4, 1.5 | Explicit counterexamples disproving the three formalization notes recorded in `## Formalization Notes` |
| [../arxiv-2211.16055.lean](Papers/arxiv_2211_16055/) | Root export | Public umbrella module re-exporting all nine submodules |
