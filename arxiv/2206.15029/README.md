# Refined Ehrhart series and bigraded rings (`arXiv:2206.15029v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Praise Adeyemo and Balázs Szendrői, *Refined Ehrhart series and bigraded
rings* (`arXiv:2206.15029v1`, compiled source `main.tex`).

Every compiled definition, example, proposition, corollary, and proof in the paper is formalized
inside `namespace Papers.arxiv_2206_15029` and verified solely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Three minor printed discrepancies in
`arXiv:2206.15029v1` are formally demonstrated and repaired in the corresponding modules and
documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Refined Ehrhart series and bigraded rings*
- **Author(s)**: Praise Adeyemo, Balázs Szendrői
- **Copyright**: Copyright © 2022 Praise Adeyemo, Balázs Szendrői (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.15029 (`arXiv:2206.15029v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

Exported via [`Papers/arxiv_2206_15029.lean`](Papers/arxiv_2206_15029/):

| Module | Source Sections | Summary |
| :--- | :--- | :--- |
| `Defs.lean` | §1.1–§1.2 | Benchmark polytopes ($\Delta_d$, $\Xi_d$, $C_d$), cone semigroup ring $R_\Sigma$, standard grading and Hilbert series, normality, free algebra $S_\Sigma$, projective toric closed immersion $\nu_\Sigma : \mathrm{Proj}\, R_\Sigma \hookrightarrow \mathrm{Proj}\, S_\Sigma$. |
| `RefinedEhrhart.lean` | §1.1, §2.1, §2.4 | Chapoton's slice counts $L^{\mathbf{a}}_\Sigma(r, k)$, slice Laurent polynomials $L^{\mathbf{a}}_{\Sigma, r}(q)$, refined Ehrhart series $E^{\mathbf{a}}_\Sigma(t, q)$, $(\mathbb{N} \times \mathbb{Z})$-bigrading on $R_\Sigma$ and Hilbert series equality, $q = 1$ specialization, Eulerian and refined Eulerian polynomials $A_d(t)$, $\tilde{A}_d(t, q)$. |
| `Simplex.lean` | §1.1 Ex 1.1, §1.2 Ex 1.4, §2.2 | Standard $d$-simplex $\Delta_d$: Ehrhart polynomial/series, $R_{\Delta_d} \cong k[x_0, \dots, x_d]$, $\mathrm{Proj}\, R_{\Delta_d} \cong \mathbb{P}^d_k$, symmetric and staircase refinements (Eq. (2.1)), Proposition 2.1, Gaussian $q$-binomial theorem, and `main.tex:287` discrepancy witness. |
| `CrossPolytopeSeries.lean` | §1.1 Ex 1.2, §1.2 Ex 1.6, §2.3 | Cross-polytope $\Xi_d$: Ehrhart polynomial/series (Eq. (1.1)), unique interior lattice point, Proposition 2.2 and Eq. (2.2), $(0, \dots, 0, 1)$ specialization, sharp cancellation criterion ($2|\{j : a_j = 0\}| \ge d - 1$), and `main.tex:300-303` counterexample. |
| `CrossPolytopeRing.lean` | §1.2 Ex 1.6, §2.3 | Complete-intersection presentation of $R_{\Xi_d}$, regular sequence proof and bidegree $(2, 0)$ homogeneity for $x_{0j} x_{1j} - x_0^2$ (Proposition 2.2), projective complete-intersection embedding into $\mathbb{P}^{2d}$, and $d = 2$ degree-$4$ del Pezzo surface with four singular points. |
| `HypercubeSeries.lean` | §1.1 Ex 1.3, §1.2 Ex 1.5 | Unit hypercube $C_d$: Ehrhart polynomial and Eulerian series (Eq. (1.2)), quadratic binomial kernel $I_{C_d}$ and quotient isomorphism $R_{C_d} \cong S_{C_d} / I_{C_d}$, $d = 2, 3$ series (Eq. (1.3)), and `main.tex:192` transposed-ideal counterexample. |
| `HypercubeRefined.lean` | §2.4 | Product-of-$q$-integers series (Eq. (2.3)), Garsia–Stanton cone bijection and MacMahon–Carlitz identity (Eq. (2.4)), Proposition 2.3, Corollary 2.4, Proposition 2.5, $(1, 1, 1)$ specialization, and Corollary 2.6. |
| `HypercubeSegre.lean` | §1.2 Ex 1.5, §2.4 | Multidegree Segre ring isomorphism for $R_{C_d}$, closed immersion $X_{C_d} \hookrightarrow \mathbb{P}^{2^d - 1}$ and $d = 2$ scheme identification with `AlgebraicGeometry.segreEmbedding`, quadric count $c_d = \binom{2^d + 1}{2} - 3^d$ ($c_3 = 9$, $16$ cubic syzygies, codimension $4$; $c_4 = 55$, codimension $11$), symmetric linear forms $y_0, \dots, y_d$, and vanishing-locus emptiness on $(\mathbb{P}^1)^d$. |
| `EulerianQuotient.lean` | §2.4 | Garsia–Stanton free module basis of $R_{C_d}$ over $k[y_0, \dots, y_d]$, Cohen–Macaulayness of $R_{C_d}$, and Proposition 2.7: regular sequence $[y_0], \dots, [y_d]$, finite-dimensionality ($\dim_k T_{C_d} = d!$), and bigraded Hilbert series equality $H_{T_{C_d}}(t, q) = \tilde{A}_d(t, q)$. |

## Key Results Correspondence

- **Example 1.1 (`main.tex:118-125`)**: `Papers.arxiv_2206_15029.ehrCount_stdSimplex`, `simplexEhrhartPoly`, `ehrhartSeries_stdSimplex_eq_inv`, `hStarPoly_stdSimplex`.
- **Example 1.2 (`main.tex:127-135`) & Eq. (1.1)**: `ehrCount_crossPolytope`, `crossEhrhartPoly`, `ehrhartSeries_crossPolytope_eq_mul_inv`, `hStarPoly_crossPolytope`.
- **Example 1.3 (`main.tex:137-152`) & Eq. (1.2)**: `ehrCount_unitHypercube`, `cubeEhrhartPoly`, `one_sub_X_pow_mul_ehrhartSeries_unitHypercube`, `hStarPoly_unitHypercube`, `eulerianPoly_two`–`eulerianPoly_five`, `coeff_eulerianPoly_pos`.
- **Example 1.4 (`main.tex:183-187`)**: `stdSimplexPolyAlgEquiv`, `stdSimplexProjIsoProjectiveSpace`.
- **Example 1.5 (`main.tex:189-216`) & Eq. (1.3)**: `ker_polytopeEvalHom_unitHypercube`, `unitHypercubeQuotientAlgEquiv`, `unitSquareQuotientAlgEquiv`, `segreRingEquiv`, `unitSquareProjIsoSegreProduct`, `unitSquare_toricProjEmbedding_eq_segreEmbedding`, `ehrhartSeries_unitSquare_eq`, `ehrhartSeries_unitCube_eq`, `finrank_cubeQuadricIdeal_deg_two_three`, `finrank_ker_cubeQuadricMulMap_three`.
- **Example 1.6 (`main.tex:218-236`)**: `interior_latticePoints_crossPolytope`, `ker_crossEvalHom`, `crossPolytopeQuotientAlgEquiv`, `isClosedImmersion_toricProjEmbedding_crossPolytope`, `crossPolytope_completeIntersection_proj`, `crossPolytopeTwoQuotientAlgEquiv`, `crossEhrhartPoly_two`, `crossTwoJacobian_rank_lt_two_iff_four_sing_pts`.
- **Proposition 2.1 (`main.tex:277-280`) & Eq. (2.1) (`main.tex:268`)**: `one_sub_mul_prod_mul_refinedEhrhartSeries_stdSimplex`, `map_refinedEhrhartSeries_stdSimplex`, `sliceLaurentPoly_stdSimplex_ones`, `sliceLaurentPoly_stdSimplex_staircase`, `map_prod_inv_eq_qBinom_series`.
- **Proposition 2.2 (`main.tex:292-299`) & Eq. (2.2)**: `prod_mul_refinedEhrhartSeries_crossPolytope`, `map_refinedEhrhartSeries_crossPolytope_of_pos`, `isRegular_crossRel_list`, `crossRel_bihomogeneous`, `one_sub_mul_refinedEhrhartSeries_crossPolytope_single_last`, `refinedEhrhartSeries_crossPolytope_cancel_of_zeros`.
- **MacMahon–Carlitz identity (Eq. (2.4), `main.tex:319-332`)**: `refinedEhrhartSeries_unitHypercube`, `cubeConeGarsiaStantonEquiv`, `prod_one_sub_mul_refinedEhrhartSeries_unitHypercube_ones`, `refinedEhrhartSeries_unitHypercube_ones_eq_mul_inv`, `refinedEulerianPoly_two`–`refinedEulerianPoly_four`, `map_evalOneLaurent_symm_cube_formula`.
- **Proposition 2.3 & Corollary 2.4 (`main.tex:339-350`)**: `refinedEhrhartSeries_unitSquare_mul_denom`, `coe_refinedEhrhartSeries_unitSquare_div`, `refinedEhrhartSeries_unitSquare_ones_mul_denom`, `cor_two_terms_qInt_series`.
- **Proposition 2.5 & Corollary 2.6 (`main.tex:356-376`)**: `cubeThreeNumerator`, `refinedEhrhartSeries_unitCube_mul_denom`, `coe_refinedEhrhartSeries_unitCube_div`, `refinedEhrhartSeries_unitCube_ones_eq_refinedEulerianPoly`, `cor_three_terms_qInt_series`.
- **Proposition 2.7 (`main.tex:398-418`)**: `segre_vanishingLocus_symmCubeForm_empty`, `cubeFreeModuleEquiv`, `isCohenMacaulay_polytopeRing_unitHypercube`, `isRegular_symmCubeImage`, `moduleFinite_cubeQuotientRing`, `finrank_cubeQuotientRing`, `bigradedHilbertSeries_cubeQuotientBigrading`.

## Formalization Notes

Below are three minor mathematical discrepancies identified in the compiled source
`main.tex` of Praise Adeyemo and Balázs Szendrői, *Refined Ehrhart
series and bigraded rings* (`arXiv:2206.15029v1`). Each item is locally repairable; every
discrepancy is accompanied by a formal counterexample and its sharp repair proved under standard
Lean axioms inside `namespace Papers.arxiv_2206_15029`.

1. **Example 1.5 (`main.tex:192`)**: transposed vector-sum condition $\mathbf{v} + \mathbf{w}' = \mathbf{w} + \mathbf{v}'$ in the definition of $I_{C_d}$ (`Papers.arxiv_2206_15029.cubeTransposedIdeal_ne_ker_polytopeEvalHom`; repaired with $\mathbf{v} + \mathbf{v}' = \mathbf{w} + \mathbf{w}'$ in `ker_polytopeEvalHom_unitHypercube`).
2. **Section 2.2 (`main.tex:287`)**: index shift $\left[\binom{k+d-1}{d-1}\right]_q$ in the staircase $q$-binomial generating series (`Papers.arxiv_2206_15029.erratum_staircase_qBinom_index_shift`; repaired with $\left[\binom{r+d}{d}\right]_q$ in `map_prod_inv_eq_qBinom_series`).
3. **Section 2.3 (`main.tex:300-303`)**: claim that $\mathbf{a} = (0, \dots, 0, 1)$ is the unique non-zero weight cancelling all negative numerator terms in Eq. (2.2) (`Papers.arxiv_2206_15029.erratum_crossPolytope_cancel_zero_one_one` at $d = 3$, $\mathbf{a} = (0, 1, 1)$; sharp general condition $2|\{j : a_j = 0\}| \ge d - 1$ proved in `refinedEhrhartSeries_crossPolytope_cancel_of_zeros`).

### 1. Transposed vector-sum condition in the hypercube ideal $I_{C_d}$ (`main.tex:192`)

- **Location**: §1.2, Example 1.5, `main.tex:192` (`arXiv:2206.15029v1`).
- **Printed statement**:
  $$I_{C_d} = \langle x_{\mathbf{v}, 1} x_{\mathbf{v}', 1} - x_{\mathbf{w}, 1} x_{\mathbf{w}', 1} : \mathbf{v} + \mathbf{w}' = \mathbf{w} + \mathbf{v}' \rangle \lhd S_{C_d}.$$
- **Discrepancy**: The condition $\mathbf{v} + \mathbf{w}' = \mathbf{w} + \mathbf{v}'$ transposes $\mathbf{v}'$ and $\mathbf{w}'$ relative to the semigroup multiplication relation $x_{\mathbf{v}, 1} x_{\mathbf{v}', 1} = x_{\mathbf{v} + \mathbf{v}', 2}$. Under the printed condition, taking $\mathbf{v} = \mathbf{v}' = \mathbf{e}_1$ and $\mathbf{w} = \mathbf{w}' = \mathbf{0}$ satisfies $\mathbf{v} + \mathbf{w}' = \mathbf{e}_1 = \mathbf{w} + \mathbf{v}'$, so $x_{\mathbf{e}_1, 1}^2 - x_{\mathbf{0}, 1}^2$ belongs to the printed ideal, whereas its image in $R_{C_d}$ is $x_{2\mathbf{e}_1, 2} - x_{\mathbf{0}, 2} \neq 0$.
- **Formal counterexample**: `Papers.arxiv_2206_15029.cubeTransposedIdeal_ne_ker_polytopeEvalHom` (for every $d \ge 1$ over any nontrivial commutative ring $k$) and `Papers.arxiv_2206_15029.cubeTransposedIdeal_two_rat_ne_ker` (concrete witness over $\mathbb{Q}$ at $d = 2$) in `Papers/arxiv_2206_15029/HypercubeSeries.lean`.
- **Sharp repair**: Replacing the condition by $\mathbf{v} + \mathbf{v}' = \mathbf{w} + \mathbf{w}'$ (`Papers.arxiv_2206_15029.cubeQuadricIdeal`) recovers $\ker(S_{C_d} \to R_{C_d})$ for all $d \in \mathbb{N}$ over any commutative ring $k$ (`Papers.arxiv_2206_15029.ker_polytopeEvalHom_unitHypercube`, `unitHypercubeQuotientAlgEquiv`).

### 2. Shifted Gaussian $q$-binomial index in the staircase simplex generating series (`main.tex:287`)

- **Location**: §2.2, `main.tex:287` (`arXiv:2206.15029v1`).
- **Printed statement**:
  $$E^{(1, 2, \dots, d)}_{\Delta_d}(t, q) = \prod_{j = 0}^d (1 - q^j t)^{-1} = \sum_{r = 0}^\infty \left[\binom{k + d - 1}{d - 1}\right]_q t^r.$$
- **Discrepancy**: Even reading the stray variable $k$ as the summation index $r$, the coefficient $\left[\binom{r + d - 1}{d - 1}\right]_q$ has both upper and lower parameters shifted down by $1$ relative to Eq. (2.1) (`main.tex:268`), which gives $L^{(1, 2, \dots, d)}_{\Delta_d, r}(q) = \left[\binom{r + d}{d}\right]_q$. For example, at $d = 2$ and $r = 1$, $\left[\binom{1 + 2}{2}\right]_q = 1 + q + q^2$ whereas $\left[\binom{1 + 2 - 1}{2 - 1}\right]_q = 1 + q$.
- **Formal counterexample**: `Papers.arxiv_2206_15029.erratum_staircase_qBinom_index_shift` in `Papers/arxiv_2206_15029/Simplex.lean`.
- **Sharp repair**: Replacing $\left[\binom{k + d - 1}{d - 1}\right]_q$ by $\left[\binom{r + d}{d}\right]_q$ matches both Eq. (2.1) and the $q$-binomial theorem (`Papers.arxiv_2206_15029.sliceLaurentPoly_stdSimplex_staircase`, `prod_one_sub_mul_qBinom_series_staircase`, `map_prod_inv_eq_qBinom_series`).

### 3. Non-uniqueness of full negative-term cancellation in the cross-polytope series (`main.tex:300-303`)

- **Location**: §2.3, remark following Proposition 2.2 (Eq. (2.2)), `main.tex:300-303` (`arXiv:2206.15029v1`).
- **Printed statement**: *"Apart from the trivial case $\mathbf{a} = \mathbf{0}$, the only time all negative terms in the numerator cancel is $E^{(0, \dots, 0, 1)}_{\Xi_d}(t, q) = \frac{(1 + t)^d}{(1 - q t)(1 - q^{-1} t)(1 - t)^{d - 1}}$."*
- **Discrepancy**: In Eq. (2.2), each coordinate with $a_j = 0$ contributes two factors $(1 - q^0 t)(1 - q^{-0} t) = (1 - t)^2$ to the denominator, whereas the numerator carries $(1 - t)^{d - 1}$. Consequently, all $d - 1$ factors of $(1 - t)$ cancel whenever $2 \cdot |\{j : a_j = 0\}| \ge d - 1$, not only when $d - 1$ coordinates vanish. In particular, at $d = 3$ with $\mathbf{a} = (0, 1, 1)$ (only one zero entry, hence neither $\mathbf{0}$ nor a permutation/sign/rescaling of $(0, 0, 1)$), all factors of $(1 - t)^2$ cancel:
  $$E^{(0, 1, 1)}_{\Xi_3}(t, q) = \frac{(1 + t)^3}{(1 - q t)^2 (1 - q^{-1} t)^2}.$$
  Similarly, for $d = 1$ the numerator $(1 + t)^1 (1 - t)^0 = 1 + t$ has no negative terms for any integer weight $a_1 \in \mathbb{Z}$.
- **Formal counterexample**: `Papers.arxiv_2206_15029.erratum_crossPolytope_cancel_zero_one_one` and `map_erratum_crossPolytope_cancel_zero_one_one` (at $d = 3$, $\mathbf{a} = (0, 1, 1)$), plus `refinedEhrhartSeries_crossPolytope_dim_one` (at $d = 1$), in `Papers/arxiv_2206_15029/CrossPolytopeSeries.lean`.
- **Sharp repair**: Whenever $d \ge 1$ and $2 \cdot |\{j : a_j = 0\}| \ge d - 1$, all $(1 - t)^{d - 1}$ factors cancel cleanly, leaving numerator $(1 + t)^d$ (`Papers.arxiv_2206_15029.refinedEhrhartSeries_crossPolytope_cancel_of_zeros`, `map_refinedEhrhartSeries_crossPolytope_cancel_of_zeros`).
