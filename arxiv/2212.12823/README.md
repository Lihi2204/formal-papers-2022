# A New Proof of Rédei's Theorem on the Number of Directions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Gábor Somlai
- **Paper**: *A new proof of Rédei's theorem on the number of directions*
- **Journal / DOI**: *Archiv der Mathematik* (2024), `10.1007/s00013-024-01979-x`
- **Source**: `arXiv:2212.12823v1` (`main.tex`, compiled body lines 232–385)

## Source & Attribution

- **Title**: *A new proof of Rédei's theorem on the number of directions*
- **Author(s)**: Gábor Somlai
- **Copyright**: Copyright © 2022 Gábor Somlai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.12823 (`arXiv:2212.12823v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

This directory formalizes the mathematical content of Somlai's paper (`main.tex`, `arXiv:2212.12823v1`, lines 232–385, stopping strictly at `\end{document}` and excluding commented-out text) inside `namespace Papers.arxiv_2212_12823`. All theorems, propositions, lemmas, and sharpness examples proved in Sections 1–3 are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms or unproved external pillars. Passing literature surveys in Sections 1–2 and the open problems posed at the end of Section 3 (`lines 356–361`) are outside the paper's proved results and are not formalized.

## Formalization Notes

1. **Missing non-constancy hypothesis in Lemma 2.1 (`main.tex:281–284`, `arXiv:2212.12823v1`)**:
   - **Source statement**: States that if $A \subset \mathbb{F}_p^2$ has cardinality $kp$ and determines $d$ special directions, and $r(i) = |\{j \in \mathbb{F}_p \mid (i, j) \in A\}|$, then $d \ge \deg(r) + 2$.
   - **Clarification**: The statement omits the requirement that $r \pmod p$ is non-constant (equivalently `1 ≤ (reducedProjPoly A).natDegree`, or `¬ IsConstPolyFun (reducedProjPoly A)`). When every vertical fiber has size congruent to a single constant modulo $p$—in particular, when $A$ is the horizontal line `{(i, 0) | i : ZMod p}` with `k = 1`—`reducedProjPoly A = 1` has degree $0$, yet only $1$ direction is $1$-special ($1 < 0 + 2$).
   - **Counterexample, negation, and repaired statements (`Papers/arxiv_2212_12823/KissSomlai.lean`)**: `Papers.arxiv_2212_12823.kiss_somlai_unrepaired_counterexample` proves the counterexample for every prime `p`, and `Papers.arxiv_2212_12823.not_kiss_somlai_unrepaired` negates the un-repaired universal claim. The repaired theorems `Papers.arxiv_2212_12823.kiss_somlai_lemma` (assuming `1 ≤ (reducedProjPoly A).natDegree`) and `Papers.arxiv_2212_12823.kiss_somlai_lemma_of_not_isConst` (assuming `¬ IsConstPolyFun (reducedProjPoly A)`), together with affine and horizontal versions (`Papers.arxiv_2212_12823.kiss_somlai_lemma_affine`, `Papers.arxiv_2212_12823.kiss_somlai_lemma_horiz`), are proved in full.

2. **Missing non-collinearity hypothesis in Theorem 2.3 (`main.tex:309–314`, `arXiv:2212.12823v1`)**:
   - **Source statement**: States that for any $p$-element subset $H \subset \mathbb{F}_p^2$ whose coordinate projections have sizes $a$ and $b$, the number of directions determined by $H$ is at least $p - \min\{a, b\} + 2$.
   - **Clarification**: First, the statement omits the assumption that $H$ is not collinear (`¬ Collinear (ZMod p) H`); any line of cardinality $p$ determines only $1$ direction, strictly less than $p - \min\{a, b\} + 2 \ge 2$ for every prime $p$. Second, in the proof (`lines 312–314`), the bound $\deg(r) \ge p - a$ arises because $r$ vanishes at the $p - a$ elements of $\mathbb{F}_p$ outside the $x$-projection of $H$ (rather than from the multiplicity of $0$ as a single root), with non-collinearity ensuring $r \ne 0$ when $a < p$ (and similarly for $b < p$, whereas for $H_1 = \{(i, 0)\}$ the horizontal projection polynomial is identically zero modulo $p$).
   - **Counterexamples, negation, and repaired statements (`Papers/arxiv_2212_12823/ProjDirectionBound.lean`)**: `Papers.arxiv_2212_12823.proj_dirs_min_unrepaired_counterexample` proves both the horizontal line (`a = p`, `b = 1`) and diagonal (`a = p`, `b = p`) counterexamples for every prime `p`, and `Papers.arxiv_2212_12823.not_proj_dirs_min_unrepaired` negates the un-repaired universal claim. The repaired theorems `Papers.arxiv_2212_12823.card_projDirs_ge_sub_min_proj` and `Papers.arxiv_2212_12823.card_projDirs_ge_sub_min_proj_eq` include `¬ Collinear (ZMod p) H`.

3. **Summation index in Theorem 1.2 and Proposition 2.2 (`main.tex:264–276, 292–307, 339–344`, `arXiv:2212.12823v1`)**:
   - Both Theorem 1.2 (`line 275`) and Proposition 2.2 (`line 293`) write $\sum_{i=1}^{p-1} g(i) = p$ omitting $i = 0$, whereas the motivation polynomial $q(x) = x^{(p-1)/2} + 1$ (`lines 264–272`, where $q(0) = 1$), the proof of Proposition 2.2 (`line 302`), the proof of Theorem 1.2 (`lines 341–342`), and the Section 3 deduction of Theorem 1.1 (`lines 353–355`, using $\sum_{x \in \mathbb{F}_p} r(x) = |A| = p$) all sum over the entire field $\mathbb{F}_p$.
   - Both versions of both results are mathematically valid and formalized (`Papers.arxiv_2212_12823.prop_polyValueSum_*` and `Papers.arxiv_2212_12823.main_polyValueSum_*` for full-field sums; `Papers.arxiv_2212_12823.prop_polyPuncturedValueSum_*` and `Papers.arxiv_2212_12823.main_polyPuncturedValueSum_*` for punctured sums, with general odd-prime sharpness witnesses `Papers.arxiv_2212_12823.polyValueSum_sharpValueSumPoly` and `Papers.arxiv_2212_12823.exists_sharp_polyPuncturedValueSum_of_prime`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`AffineDirections.lean`](Papers/arxiv_2212_12823/AffineDirections.lean) | Projective directions `slopeDir` and `verticalDir` in `ℙ F (F × F)`, determined directions `projDirs` (backed by `Projectivization.affineDirectionSet`), bridge `projDirs_graph_eq` to `FiniteField.directionSet`, and affine action `affineProjDirEquiv` (backed by `Projectivization.mapEquiv`) |
| [`SpecialDirections.lean`](Papers/arxiv_2212_12823/SpecialDirections.lean) | `k`-special directions `IsSpecialDir` and `specialDirs`, vertical fiber counts `verticalProjCount`, coincidence `specialDirs_one_eq_projDirs`, collinearity characterizations, and `ZMod 5` witnesses |
| [`PolyValueSum.lean`](Papers/arxiv_2212_12823/PolyValueSum.lean) | Lifted residue sums `polyValueSum` and `polyPuncturedValueSum`, constant polynomial-function predicate `IsConstPolyFun`, vanishing-sum degree criterion, and the one-third value-sum degree bound (Proposition 2.2) |
| [`PolyValueSumMain.lean`](Papers/arxiv_2212_12823/PolyValueSumMain.lean) | Section 3 quadratic substitution identity (equation (2)), sharp half-degree value-sum bound (Theorem 1.2), and odd-prime sharpness witnesses |
| [`KissSomlai.lean`](Papers/arxiv_2212_12823/KissSomlai.lean) | Lagrange-interpolated reduced projection polynomials `reducedProjPoly` and `horizProjPoly`, repaired Kiss–Somlai lemma (Lemma 2.1), constant-projection counterexample and negation, and `ZMod 3`/`ZMod 5` witnesses |
| [`ProjDirectionBound.lean`](Papers/arxiv_2212_12823/ProjDirectionBound.lean) | Section 2 projection-size direction bound (Theorem 2.3) `card_projDirs_ge_sub_min_proj`, collinear counterexamples and negation, and `ZMod 5` parabola witness |
| [`RedeiTheorem.lean`](Papers/arxiv_2212_12823/RedeiTheorem.lean) | Section 3 proof of the Rédei–Megyesi theorem (Theorem 1.1), dichotomy, general odd-prime non-vacuity witness, and `ZMod 2`/`ZMod 5` witnesses including the sharp cubic graph `y = x ^ 3` |
| [`../arxiv_2212_12823.lean`](Papers/arxiv_2212_12823/) | Root module re-exporting all submodules |

## Source Correspondence

| Source location (`main.tex`) | Description | Lean declaration(s) (`namespace Papers.arxiv_2212_12823`) |
| :--- | :--- | :--- |
| Abstract (`line 242`) | `p`-element subset determines `1` or `≥ (p + 3) / 2` directions | `redei_megyesi_dichotomy` |
| Section 1 (`lines 246–247`) | Projective line `PG(1, \F_p)` and direction set `D(H)` | `slopeDir`, `verticalDir`, `eq_verticalDir_or_exists_unique_slopeDir`, `projDirs`, `projDirs_eq_affineDirectionSet`, `projDirs_graph_eq` |
| Section 1 (Theorem 1.1, `lines 250–253`) | Rédei–Megyesi theorem for non-lines of size `p` | `redei_megyesi_of_not_affineLine`, `redei_megyesi_theorem`, `exists_noncollinear_card_eq_prime` |
| Section 1 (`lines 261–273`) | Residue-lifted value sums and sharpness of `q(x) = x^{(p-1)/2} + 1` | `polyValueSum`, `polyPuncturedValueSum`, `sharpValueSumPoly`, `eval_sharpValueSumPoly_*`, `polyValueSum_sharpValueSumPoly`, `natDegree_sharpValueSumPoly`, `not_isConstPolyFun_sharpValueSumPoly` |
| Section 1 (Theorem 1.2, `lines 274–276`) | Value sum `p` implies `deg ≥ (p - 1) / 2` or constant function | `main_polyValueSum_natDegree_ge`, `main_polyValueSum_two_mul_natDegree_ge`, `main_polyPuncturedValueSum_natDegree_ge`, `exists_sharp_polyPuncturedValueSum_of_prime`, `exists_sharp_polyPuncturedValueSum_five` |
| Section 2 (Lemma 2.1, `lines 281–285`) | Kiss–Somlai lemma (`d ≥ deg(r) + 2`) and affine invariance | `reducedProjPoly`, `horizProjPoly`, `kiss_somlai_lemma`, `kiss_somlai_lemma_of_not_isConst`, `kiss_somlai_lemma_affine`, `kiss_somlai_lemma_horiz`, `kiss_somlai_unrepaired_counterexample`, `not_kiss_somlai_unrepaired` |
| Section 2 (Proposition 2.2, `lines 292–307`) | Weak one-third value-sum degree bound | `prop_polyValueSum_natDegree_ge`, `prop_polyValueSum_div_three`, `prop_polyValueSum_natDegree_modByMonic_ge`, `prop_polyPuncturedValueSum_natDegree_ge`, `prop_polyPuncturedValueSum_div_three`, `prop_polyPuncturedValueSum_natDegree_modByMonic_ge` |
| Section 2 (Theorem 2.3, `lines 309–314`) | Projection-size direction bound `p - min(a, b) + 2` | `card_projDirs_ge_sub_min_proj`, `card_projDirs_ge_sub_min_proj_eq`, `proj_dirs_min_unrepaired_counterexample`, `not_proj_dirs_min_unrepaired` |
| Section 3 (`lines 327–330`) | Degree `< p - 1` vanishing sum criterion | `sum_eval_eq_zero_of_natDegree_lt_sub_one` |
| Section 3 (equation (2), `lines 332–352`) | Quadratic substitution `g(x^2)` proof of Theorem 1.2 | `polyValueSum_comp_X_sq_eq_two_mul_squares`, `main_polyValueSum_natDegree_modByMonic_ge` |
| Section 3 (`lines 353–355`) | Deduction of Rédei–Megyesi via `reducedProjPoly` | `redei_megyesi_two_mul_ncard_ge` |

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2212_12823
```
