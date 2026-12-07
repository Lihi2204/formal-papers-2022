# Formalization of *Linear families of smooth hypersurfaces over finitely generated fields*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement discrepancies and typographical slips observed while
formalizing *Linear families of smooth hypersurfaces over finitely generated fields* by
Shamil Asgarli, Dragos Ghioca, and Zinovy Reichstein (`arXiv:2207.00918v2`,
`main.tex`).

1. **Characteristic divisibility expression in Section 1 prose (line 109)**
   - **Compiled text**: *"Note that the assumption $p \nmid \gcd(d, p+1)$ on the characteristic
     of $K$ holds automatically when $\operatorname{char}(K) = 0$."*
   - **Discrepancy and repair**: Both the abstract (line 65) and Theorem 2(2)
     (line 104) state the condition $p \nmid \gcd(d, n+1)$. Writing $\gcd(d, p+1)$ instead of
     $\gcd(d, n+1)$ on line 109 is a typographical slip (for any prime $p$, $p \nmid \gcd(d, p+1)$
     holds trivially because $p \nmid p + 1$, whereas $0 \nmid \gcd(d, n+1)$ for $d \ge 1$ is the
     contentful check in characteristic $0$). Both `Papers.arxiv_2207_00918.main_theorem` and
     `Papers.arxiv_2207_00918.exists_isKSmoothLinearSystem_of_fg` use the intended condition
     `¬ ringChar K ∣ Nat.gcd d (n + 1)` (`Papers/arxiv_2207_00918/FinitelyGeneratedFields.lean`).

2. **Exponent in Case 2 of the finite-field construction (Section 3, line 256)**
   - **Compiled text**: *"**Case 2:** $p \mid d$ but $p \nmid (n+1)$. Define $y_0, \ldots, y_n$
     by the formula (3.3), and set $F_i = y_i^{q} y_{i+1}$ for $0 \leqslant i
     \leqslant n-1$ and $F_n = y_n^{q} y_0$."*
   - **Discrepancy and counterexample**: The intended exponent is $d - 1$ (matching Lemma 4
     on line 177, where $F = \sum c_i x_i^{d-1} x_{i+1}$ has
     degree $d$), rather than $q = |K|$. When $q \neq d - 1$, the literal formula
     $y_i^q y_{i+1}$ has degree $q + 1 \neq d$. For $K = \mathbb{F}_2$ ($q = 2$), $d = 2$, and
     $n = 2$ (satisfying $p \mid d$ and $p \nmid n + 1$),
     `Papers.arxiv_2207_00918.case2_literal_exponent_q_not_homogeneous` and
     `Papers.arxiv_2207_00918.exists_case2_literal_exponent_q_not_homogeneous`
     (`Papers/arxiv_2207_00918/FiniteFieldConstruction.lean`) exhibit a cubic extension
     $E / \mathbb{F}_2$ and normal element $\alpha \in E$ for which each literal form
     $y_i^q y_{i+1}$ has `totalDegree = 3` and fails `IsHomogeneous 2`.
   - **Formalization**: Using `y_i^(d - 1) * y_{i+1}` (as in `exists_isKSmoothLinearSystem_of_finite`)
     gives degree-$d$ homogeneous forms while preserving Frobenius equivariance and smoothness via
     `isKSmoothHypersurface_klein`.

3. **Stray quantifier "for any $d \geqslant 2$" in Theorem 6 (Section 5, lines 295–299)**
   - **Compiled text**: *"Suppose $n$ is an odd positive integer, and $K$ be a field of
     characteristic $2$ (not necessarily finitely generated). Then for any $d \geqslant 2$ there
     does **not** exist a linear system $\mathcal{L} = \langle F_0, \ldots, F_n \rangle \subset
     K[x_0, \ldots, x_n]_2$ of (projective) dimension $n$ over $K$ such that each $K$-member of
     $\mathcal{L}$ is a smooth quadric hypersurface in $\mathbb{P}^n$."*
   - **Discrepancy and counterexample**: The surrounding prose (line 293, *"We will focus on
     the case, where $p = d = 2$ and $n$ is odd"*) and the proof (lines 365–386) specifically
     treat quadrics ($d = 2$, matching $\subset K[x_0, \ldots, x_n]_2$ and *"smooth quadric
     hypersurface"*), whereas the phrase *"for any $d \geqslant 2$"* on line 297 makes the
     literal statement contradictory/false for degrees $d > 2$. In fact, for odd $n$ over any
     finitely generated field of characteristic $2$, Theorem 2(2)
     gives smooth linear systems of every odd degree $d$; furthermore, even when $p \mid d$ and
     $p \mid (n+1)$, `Papers.arxiv_2207_00918.not_forall_ge_two_thm_quadrics`
     (`Papers/arxiv_2207_00918/UpperBoundAndQuadrics.lean`) provides a counterexample to the literal universal
     statement over `d ≥ 2` using the $1$-dimensional $\mathbb{F}_2$-smooth linear system of
     quartics ($n = 1$, $d = 4$) in $\mathbb{P}^1$ spanned by
     `erratum2F0 = x₀⁴ + x₀ x₁³` and `erratum2F1 = x₀³ x₁ + x₀² x₁² + x₁⁴`.
   - **Formalization**: The formalization proves the intended $d = 2$ theorem as
     `Papers.arxiv_2207_00918.not_isKSmoothLinearSystem_quadric_of_odd_of_charP_two`.

## Source & Attribution

- **Title**: *Linear families of smooth hypersurfaces over finitely generated fields*
- **Author(s)**: Shamil Asgarli, Dragos Ghioca, Zinovy Reichstein
- **Copyright**: Copyright © 2022 Shamil Asgarli, Dragos Ghioca, Zinovy Reichstein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.00918v2 (`arXiv:2207.00918v2`, submitted 2022-07-02, revised 2022-12-20); arXiv math.AG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, remarks, and explicit
examples in `main.tex` (`arXiv:2207.00918v2`, 2022-12-20), proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero additional axioms.

Three minor typographical/statement slips in the source LaTeX (detailed in
`## Formalization Notes`) are accompanied by compiling Lean counterexamples and formalized under
the authors' intended hypotheses (`p ∤ gcd(d, n + 1)` in Section 1, exponent `d - 1` in Case 2
of Section 3, and degree `d = 2` in Theorem 6 of Section 5).

## Module Map

| Module | Source Section(s) | Key Declarations |
|:--- |:--- |:--- |
| [SmoothLinearSystem.lean](Papers/arxiv_2207_00918/SmoothLinearSystem.lean) | Section 1 (Question 1), Section 3 (line 212) | `IsKSmoothHypersurface`, `IsKSmoothLinearSystem`, `IsKSmoothSubspace`, `isKSmoothHypersurface_iff_smoothOfRelativeDimension`, `isKSmoothLinearSystem_iff_projectivization`, `exists_isKSmoothLinearSystem_iff_exists_isKSmoothSubspace`, `exists_isKSmoothLinearSystem_of_le` |
| [FiniteFieldConstruction.lean](Papers/arxiv_2207_00918/FiniteFieldConstruction.lean) | Section 3 | `isKSmoothHypersurface_fermat`, `isKSmoothHypersurface_klein`, `det_frobeniusMooreMatrix_ne_zero`, `exists_algebraMap_eq_of_pow_card`, `exists_isKSmoothLinearSystem_of_finite`, `case2_literal_exponent_q_not_homogeneous` |
| [UpperBoundAndQuadrics.lean](Papers/arxiv_2207_00918/UpperBoundAndQuadrics.lean) | Section 2, Section 5 | `truncCoord`, `truncMap`, `not_isKSmoothLinearSystem_of_le`, `exists_singular_point_add_sq_of_charP_two`, `exists_rational_singular_point_add_sq_of_charP_two`, `isKSmoothHypersurface_smoothEvenQuadric`, `not_isKSmoothLinearSystem_quadric_of_odd_of_charP_two`, `not_forall_ge_two_thm_quadrics`, `example9_isKSmoothLinearSystem` |
| [DvrLifting.lean](Papers/arxiv_2207_00918/DvrLifting.lean) | Section 4 (Lemma 5) | `isKSmoothHypersurface_map_algebraMap_of_isLocalRing`, `isKSmoothLinearSystem_map_algebraMap_of_dvr`, `exists_lift_isKSmoothLinearSystem_of_dvr` |
| [FinitelyGeneratedFields.lean](Papers/arxiv_2207_00918/FinitelyGeneratedFields.lean) | Section 1 (Theorem 2, pencil corollaries), Section 4 | `fgFieldDim`, `ringKrullDim_eq_fgFieldDim_of_charP`, `ringKrullDim_ringOfIntegers_eq_fgFieldDim`, `finite_of_fgFieldDim_eq_zero`, `exists_dvr_residue_finite_of_numberField`, `exists_dvr_step_of_trdeg_pos`, `exists_isKSmoothLinearSystem_of_fg`, `main_theorem`, `exists_isKSmoothPencil_P2_of_ringChar_ne_three`–`P5` |
| [../arxiv_2207_00918.lean](Papers/arxiv_2207_00918/) | Root export | Re-exports all submodules under `Papers.arxiv_2207_00918` |
