# Flat Tori with Large Laplacian Eigenvalues in Dimensions up to Eight

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chiu-Yen Kao, Braxton Osting, and Jackson C. Turner,
*Flat tori with large Laplacian eigenvalues in dimensions up to eight*,
arXiv:2202.08351v1 (published in *SIAM Journal on Applied Algebra and Geometry*, 2023,
DOI `10.1137/22m1478823`).

All definitions, lemmas, theorems, numerical observations (proved analytically for all $k \ge 1$
and $1 \le d \le 8$), tables (`t:Lam1`, `t:EigTable`, `t:Lamkd`, `t:LattVecs`, `t:c`), worked
examples, degeneracy asymptotics, and Appendix A linearization / norm-bound results from the
compiled LaTeX source (`main.tex`, `LamVals.tex`, `LattVecs.tex`) are formalized in Lean 4 with
zero `sorry`s on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. The paper's
illustration plots (`LamVals.png`, `degenTori.png`, `draw_contour_k_2.eps`,
`draw_contour_k_3.eps`) and external Magma/Sage/Gurobi scripts are not executed; instead, the
underlying mathematical statements they support (`p:OptLattice`, `no:Stat`, `t:Lamkd`,
`s:Degeneracy`, and Appendix A) are proved rigorously in Lean.

## Module Structure

Top-level umbrella: `Papers/arxiv_2202_08351.lean` (`Papers.arxiv_2202_08351`).

### Paper Modules (`Papers/arxiv_2202_08351/`)

| Module | Contents |
| :--- | :--- |
| `Basic.lean` | Volume-normalized Laplacian eigenvalues $\Lambda_{k,d}(B)$, scale and isometry invariance, Weyl's law (`e:Weyl`), Minkowski upper bounds, Mahler compactness attainment of $\Lambda^\star_{k,d}$ (`e:OptProb`), $d = 1$ optimum, Kao–Lai–Osting family $B_{k,2}$ (`e:Bk2`), Berger's $d = 2, k = 1$ optimality, and Lagacé's lower bound (`e:lowBnd`). |
| `CandidateLatticeData.lean` | Even ceiling $\kappa(k) = 2\lceil k/2 \rceil$, integer/real Gram matrices $\mathcal{G}_k$ and $G^\circ_{k,d}$, explicit Cholesky bases $B^\circ_{k,d}$, positive definiteness and Schur-complement lower bounds, determinant polynomials, scale/shift constants $h_d$ and Weyl ratios $h_d/g_d$, and 3-decimal verification of `LamVals.tex`. |
| `LatticeVectors.lean` | Full 120-vector ($k = 1, 2$) and 91-vector ($k \ge 3$) tables from `LattVecs.tex`, quadratic-form evaluations $v^\top G^\circ_{k,d} v = 2\kappa^2$, injectivity/antipodal distinctness, complete enumeration of all vectors with $v^\top G^\circ_{k,d} v \le 2\kappa^2$, and exact cardinalities. |
| `PerturbationStationarity.lean` | Eigenvalue perturbation formulas (`t:EigPertSimp`, `t:EigPertMult`, `e:M`), scale invariance $\langle M_j, \varepsilon G_0 \rangle_F = 0$, stationary points and strict local maxima, linear-independence necessary condition (`t:linInd`), Gordan stationarity characterization (`t:NeccCond`), epigraph reformulation (`e:Opt2`), and Appendix A linearization $\Sigma_k$ and operator-norm bounds (`opNorm_linfty_le_two_mul`, `opNorm_l1_le_two_mul`, `opNorm_l2_le_two_mul`). |
| `PackingEquivalence.lean` | Principal-eigenvalue / sphere-packing equivalence (`p:Equiv`), Hermite constant identity (`Hermite`), Table `t:Lam1` ($A_1, \dots, E_8$: eigenvalues, kissing numbers, and packing densities), Remark 3.5 relating Voronoi perfection and eutaxy to `t:linInd` and `t:NeccCond`, and $A_2$ witness (`nonvacuity_perfect_eutactic_A2`). |
| `LinIndStationarity.lean` | Section 4.1 (`s:LinInd`) $36 \times 36$ block matrix $F$ and sub-blocks $F_d$ with $|\det F_d| = \kappa^2 / 4 \ne 0$, spanning of symmetric matrices by $\{v_j v_j^\top\}$, Section 4.2 (`s:LocOpt`) coefficients $a_{k,d}, b_{k,d}$ (Table `t:c`) and red index set $I$, stationarity matrix identities for all $k \ge 1$ and $2 \le d \le 8$, and the worked $d = 3$ inverse/sum formulas. |
| `OptLattice.lean` | Complete analytical proof of Numerical Observation `p:OptLattice` ($\Lambda^\circ_{k,d}$, lower bounds $\Lambda^\circ_{k,d} \ge h_d \pi^2 \kappa^{2/d}$, exact multiplicities, shortest-vector characterizations, and `LamVals.tex` verification), laminated dual basis structure, proof of Numerical Observation `no:Stat`, stationarity non-uniqueness for $4 \le d \le 8$, Appendix A.2 $\ell^2$-minimum uniqueness, and non-vacuity witnesses (`nonvacuity_candTorus_3_3`, `nonvacuity_candTorus_1_8`, `nonvacuity_isStrictLocalMax_1_2`). |
| `Degeneracy.lean` | Section 4.2 (`s:Degeneracy`) normalized Gram eigenvalues $\mu^k_i$, exact asymptotics $\mu^k_1 = \Theta(k^{-2(d-1)/d})$ and $\mu^k_i = \Theta(k^{2/d})$ ($2 \le i \le d$), exact dual successive minima $\gamma_1 = 2\sqrt{2}$ and $\gamma_2 = \dots = \gamma_d = \sqrt{2}\kappa$, primal shortest-vector scaling $\Theta(k^{-1})$, and unit-volume scaled injectivity radius $\Theta(k^{-1/d})$. |
| `SourceDisproofs.lean` | Public disproofs (under standard Lean axioms) of the compiled source inaccuracies recorded under `## Formalization Notes` below. |

### Shared `PaperLib` Prerequisites Added

- `PaperLib.Geometry.Riemannian.LatticeFlatTorus.{Metric,Volume,Operators,Isometry,Spectrum,Weyl}`: flat Riemannian metrics $g_B$ on $\mathbb{T}^d \cong \mathbb{R}^d / B\mathbb{Z}^d$, total volume $|\det B|$ and Green's identities, gradient/Levi-Civita/divergence/Hessian/Laplace–Beltrami formulas, isometry equivalence in $O(d,\mathbb{R}) \backslash \mathrm{GL}(d,\mathbb{R}) / \mathrm{GL}(d,\mathbb{Z})$, exact Laplacian spectrum and Courant–Fischer characterization of `TauCeti.Manifold.laplaceEigenvalue`, even multiplicity, and Weyl's law.
- `PaperLib.NumberTheory.GeometryOfNumbers.LatticeCompactness`: Mahler compactness for sequences of unimodular lattices in $\mathbb{R}^d$ with uniformly bounded shortest nonzero vector norm.

## Paper-to-Lean Claim Map

| Paper item (`arXiv:2202.08351v1`) | Lean declarations (`Papers.arxiv_2202_08351.*`) |
| :--- | :--- |
| Courant–Fischer (`e:CF`), `e:Lambda`, `e:Weyl` | `volumeNormEigenvalue`, `volumeNormEigenvalue_smul`, `volumeNormEigenvalue_orthogonal_mul_unimodular`, `tendsto_volumeNormEigenvalue_div_weyl` |
| Attainment `e:OptProb`, Minkowski bounds, $d = 1$, `e:Bk2`, Berger ($d=2,k=1$), Lagacé `e:lowBnd` | `exists_isMax_volumeNormEigenvalue`, `volumeNormEigenvalue_one_le_minkowski`, `volumeNormEigenvalue_le_minkowski`, `optVolumeNormEigenvalue_dim_one`, `volumeNormEigenvalue_kaoLaiOstingBasis`, `optVolumeNormEigenvalue_one_two`, `volumeNormEigenvalue_lagaceBasis`, `optVolumeNormEigenvalue_ge_lagace` |
| Lemma `p:Equiv`, `Hermite`, Table `t:Lam1` | `volumeNormEigenvalue_one_eq_packingDensity`, `kissingNumber_eq_multiplicity_one`, `isMax_volumeNormEigenvalue_one_iff_isDensestLattice`, `optVolumeNormEigenvalue_one_div_eq_sSup_posDef`, `volumeNormEigenvalue_candBasis_one_d1`..`_d8`, `kissingNumber_candBasis_one_d1`..`_d8`, `canonicalPackingDensity_candBasis_one_d1`..`_d8` |
| Numerical Observation `p:OptLattice`, Tables `t:EigTable`, `t:Lamkd`, `t:LattVecs` | `volumeNormEigenvalue_candBasis`, `candBasis_eigenvalue_lower_bound`, `optVolumeNormEigenvalue_ge_candScaleConst`, `multiplicity_candBasis_k12`, `multiplicity_candBasis_k3`, `eigenvectors_candBasis_k12`, `eigenvectors_candBasis_k3`, `strictlyShorter_candBasis`, `volumeNormEigenvalue_candBasis_lamValsTable_approx`, `exists_laminated_dualBasis` |
| Theorems `t:EigPertSimp`, `t:EigPertMult` (`e:M`), `t:linInd`, `t:NeccCond`, Remark 3.5 | `eigPertSimp_torus_isLittleO`, `eigPertMult_torus_splitting`, `frobInner_perturbationMatrix_self`, `span_outerProducts_of_isStrictLocalMax`, `isStationaryPoint_iff_exists_nonneg_comb`, `voronoi_implies_necessary_conditions` |
| Theorem in Section 4.1 (`s:LinInd`) | `abs_det_linIndBlock`, `outerProducts_span_symm_k3`, `outerProducts_span_symm_k12` |
| Numerical Observation `no:Stat`, Table `t:c`, $d = 3$ worked example (`s:LocOpt`) | `candGram_isStationaryPoint_k12`, `candGram_isStationaryPoint_k3`, `candGram_three_worked_stationarity`, `candGram_stationarity_nonunique` |
| Section 4.2 (`s:Degeneracy`) | `isTheta_normCandGramEig_zero`, `isTheta_normCandGramEig_pos`, `sum_degeneracyExponents_eq_zero`, `successiveMin_zero_candDual`, `successiveMin_pos_candDual`, `isTheta_successiveMin_zero_candBasis`, `isTheta_successiveMin_zero_unitVolScale_candBasis` |
| Appendix A (`s:NumMeth`, `e:Opt2`, `e:LinOpt`, `s:c`) | `epigraph_normLaplaceEigenvalue_iff`, `basisPerturb_isLittleO`, `opNorm_linfty_le_two_mul`, `opNorm_l1_le_two_mul`, `opNorm_l2_le_two_mul`, `unique_min_l2_stationarity` |

## Formalization Notes

The following minor mathematical slips in the compiled source of `arXiv:2202.08351v1` were
identified during formalization; each is refuted under the paper's standing hypotheses in
`Papers/arxiv_2202_08351/SourceDisproofs.lean` (under standard Lean axioms) and replaced by its
exact repaired form across the main modules:

1. **Table `t:EigTable` $d = 6$ constant $h_6$ and Weyl ratio (`main.tex:65, 302, 312, 322, 382`)**:
   `main.tex:302` prints $h_6 = 2^{11/6}$, yielding $h_6 / g_6 = \pi / (\sqrt{2}\sqrt[3]{3})
   \approx 1.54$ (`main.tex:312, 322`) and the range "between 1.54 and 2.01" (`main.tex:65, 382`).
   From $|\det G^\circ_{k,6}| / 8 = 2\kappa^8(2\kappa^2 - 5)$, one has $\det G^\circ_{k,6} =
   32\kappa^8(\kappa^2 - 5/2)$ and therefore $h_6 = 8 \cdot 32^{-1/6} = 2^{13/6}$, giving
   $h_6 / g_6 = \pi \cdot 2^{-1/6} 3^{-1/3} \approx 1.946 > 1.94$ (matching `LamVals.tex`).
   Disproofs: `Papers.arxiv_2202_08351.not_paper_h6_formula` and
   `Papers.arxiv_2202_08351.not_paper_h6_weylRatio`. Repaired formulas: `candScaleConst_six`,
   `weylRatioConst_six`, `weylRatioConst_six_gt`, and `volumeNormEigenvalue_candBasis`.
2. **Table `t:EigTable` multiplicity split $k = 1$ vs. $k \ge 2$ (`main.tex:326, 328, 346`)**:
   Table `t:EigTable` labels rows 6--7 "$k = 1$ mult." and "$k \ge 2$ mult.", whereas
   $\kappa(2) = \kappa(1) = 2$ implies $G^\circ_{2,d} = G^\circ_{1,d}$, so the $k = 2$
   multiplicities coincide with $k = 1$ (`24, 40, 72, 126, 240` for $d = 4,\dots,8$), and the
   smaller multiplicities (`22, 38, 62, 106, 182`) apply to $k \ge 3$ (as correctly labeled in
   `LattVecs.tex:2`).
   Disproof: `Papers.arxiv_2202_08351.not_paper_k2_multiplicity`. Repaired theorems:
   `multiplicity_candBasis_k12` and `multiplicity_candBasis_k3`.
3. **Strict local maximum definition (`main.tex:564`)**:
   The text defines $G_0$ to be a strict local maximum if for every $\delta G$ with
   $\langle \delta G, G_0 \rangle = 0$ some $\mu_j < 0$, omitting $\delta G \ne 0$ (and symmetry).
   Taking $\delta G = 0$ makes the literal condition unsatisfiable for every $G_0$.
   Disproof: `Papers.arxiv_2202_08351.not_literal_strictLocalMax`. Repaired definition and
   proof of Theorem `t:linInd`: `IsStrictLocalMax` and `span_outerProducts_of_isStrictLocalMax`.
4. **Appendix A diagonally dominant operator-norm bound (`main.tex:984-988`)**:
   The text states that $|\varepsilon_{ii}| \le \beta$ and $|\varepsilon_{ij}| \le \beta/(d-1)$
   ($i \ne j$) ensure the strict inequality $\|\varepsilon\| < 2\beta$. For every $d \ge 2$ and
   $\beta > 0$, the all-positive extremal matrix attains $\|\varepsilon\|_\infty = \|\varepsilon\|_2
   = 2\beta$, so only the non-strict bound $\|\varepsilon\| \le 2\beta$ holds.
   Disproofs: `Papers.arxiv_2202_08351.not_strict_diagDom_linfty_norm_bound` and
   `Papers.arxiv_2202_08351.not_strict_diagDom_l2_norm_bound`. Repaired bounds:
   `opNorm_linfty_le_two_mul`, `opNorm_l1_le_two_mul`, and `opNorm_l2_le_two_mul`.
5. **Lagacé / Weyl unit-ball volume inequality (`main.tex:239`)**:
   The text states that Lagacé's lower bound beats Weyl's law "if $\omega_d \le 2 = \omega_1$,
   which holds for $2 \le d \le 10$." The inequality is reversed: $\omega_d > 2$ for
   $2 \le d \le 10$ (and $\omega_{11} < 2$), and $g_d < 2^{2 - 2/d}$ holds if and only if
   $\omega_d > 2$.
   Disproof: `Papers.arxiv_2202_08351.not_unitBall_vol_le_two`. Repaired theorems:
   `lagace_gt_weyl_iff`, `two_lt_volume_real_euclideanUnitBall`, and
   `volume_real_euclideanUnitBall_eleven_lt_two`.
6. **Section 4.2 worked $d = 3$ Gram matrix entry (`main.tex:785-790, 801`)**:
   The displayed matrix for $G^\circ_{k,3}$ prints $(G^\circ_{k,3})_{3,3} = 8\kappa^2$ rather than
   $8$ (the $(8,8)$ entry of $\mathcal{G}_k$ in `main.tex:260`), whereas the displayed inverse and
   determinant $8\kappa^2(3\kappa^2 - 4)$ (`main.tex:793-801`) belong to the matrix with entry $8$.
   Disproof: `Papers.arxiv_2202_08351.not_printed_d3_gram_det`. Repaired verification:
   `candGram_three_inv` and `candGram_three_worked_stationarity`.
7. **Symmetric-matrix dimension notation (`main.tex:648, 660, 724`) and table row numbering
   (`LattVecs.tex:32`)**:
   Sections 4.1--4.2 write $\binom{d}{2}$ where $\binom{d+1}{2} = d(d+1)/2$ is intended (as shown
   by $F \in \mathbb{R}^{36 \times 36}$ for $d = 8$ and $m > d(d+1)$ in `main.tex:724`); see
   `Papers.arxiv_2202_08351.choose_two_lt_symmMat_dim`. In `LattVecs.tex:32`, row index `24`
   in the $k = 1, 2$ column is misprinted as `34`; `LatticeVectors.lean` uses sequential 0-based
   indices `Fin 120` and `Fin 91`.

## Source & Attribution

- **Title:** Flat tori with large Laplacian eigenvalues in dimensions up to eight
- **Authors:** Chiu-Yen Kao, Braxton Osting, Jackson C. Turner
- **Copyright:** Original paper copyright © 2022 the author(s)
- **Source URL:** https://arxiv.org/abs/2202.08351 (`arXiv:2202.08351v1`), DOI: https://doi.org/10.1137/22m1478823
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of warranties (CC BY 4.0 §5):** The licensed material is provided as-is and
  as-available, without representations or warranties of any kind.
- **Adaptation notice:** This directory contains an AI-generated Lean 4 formalization adapted from
  the source paper above, translating and formalizing its mathematical statements and proofs into
  Lean 4 (with the minor source adjustments documented in `## Formalization Notes`). No endorsement
  by the original authors is implied.
