# Riemannian Geometry and Molecular Surfaces I: Spectrum of the Laplacian (`arXiv:2201.04230v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Daniel J. Cole, Stuart J. Hall, and Rachael Pirie, *Riemannian Geometry and Molecular Surfaces I: Spectrum of the Laplacian* (`arXiv:2201.04230v1`), together with reusable spherical cap Hausdorff measure theorems in `PaperLib/Geometry/Sphere/CapArea.lean`.

## Scope & Formalization Summary

All compiled definitions, propositions, lemmas, and theorems in Sections 2 and 3 of `template.tex` are formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including formal counterexamples and adjusted formulations for two typographical discrepancies in Section 2.3 (see `## Formalization Notes`). Section 4 (`sec:4`) is an empirical cheminformatics case study on PDE5 inhibitors (Sildenafil, Vardenafil, Tadalafil) and decoy molecules using RDKit, Open3DAlign, and Mathematica; its mathematical formulas (the worked example disc structure in `fig:Sildenafil_disc` and surface-area weighting $\lambda_0 = a / A$ in `section:SAweight`) are covered in `PiecewiseMetric.lean` and `Defs.lean`.

## Modules & Main Results

1. **`PaperLib/Geometry/Sphere/CapArea.lean`**
   - Reusable 2-dimensional normalized Euclidean Hausdorff measure (`μHE[2]`) identities on spheres in $\mathbb{R}^3$, spherical caps, open/closed half-spaces, and intersecting balls (`Metric.euclideanHausdorffMeasure_sphere_fin_three`, `Metric.euclideanHausdorffMeasure_sphere_inter_ball_fin_three`).
2. **`Papers/arxiv-2201.04230/Defs.lean`**
   - Molecular sphere-union data (`MolecularData`, `MolecularData.ofSpheres`, `ringReplacementRadius`, `centroid`, `molecularSurface`).
   - **Proposition 2.1 (`eqn:surf_area`, `eq:lambda`, `template.tex:200-216`)**: `molLambda`, `molIntersectionPoint`, `mem_sphere_inter_sphere_iff_inner_eq`, `molecularSurfaceArea`, `euclideanHausdorffMeasure_molecularSurface_eq`, and two-sphere witness `molecularSurfaceArea_two_equal_spheres`.
   - Area rescaling to $4\pi$ (`areaScaleFactor`, `molecularSurfaceArea_smul`, `molecularSurfaceArea_rescaled_eq_four_pi`).
   - Surface-area weighted descriptor (`shapeDescriptorWeighted`, `shapeDescriptor`) and inverse Bray--Curtis similarity (`invBrayCurtis`, `invBrayCurtis_symm`, `invBrayCurtis_self`, `zero_le_invBrayCurtis`, `invBrayCurtis_le_one`, `invBrayCurtis_eq_one_iff`, `invBrayCurtis_scaleInvariant`).
3. **`Papers/arxiv-2201.04230/StereographicRotation.lean`**
   - Stereographic projection $\varphi_r : \mathbb{C} \to \mathbb{S}^2_r \setminus \{(0,0,r)\}$ and inverse (`stereoProj`, `stereoProjInv`, `range_stereoProj`, `stereoProj_two_le_iff_norm_le_sqrt`).
   - Two-atom piecewise stereographic projection (`Phi2ALiteral` counterexample `exists_not_mem_sphere_Phi2ALiteral`, repaired `Phi2A`, `Phi2A_seam_eq`, `continuous_Phi2A`, `firstFundForm_Phi2A_of_lt`, `firstFundForm_Phi2A_of_gt`).
   - **Lemma 2.1 (`lem:rot_lem`, `template.tex:339-354`)**: rotation matrix `rotMatrix`, intertwining `rotMatrix_mulVec_stereoProj`, literal counterexample `lem_rot_lem_literal_counterexample`, sharp squared disc-preimage equivalences `mem_image_closedBall_rotMobius_pos` and `mem_image_closedBall_rotMobius_neg`, and skew two-atom metric (`skewCenter`, `skewRadiusSq`, `skewMetricFactor_eq`).
4. **`Papers/arxiv-2201.04230/PiecewiseChartAndTree.lean` & `Papers/arxiv-2201.04230/PiecewiseMetric.lean`**
   - Fractional-linear charts (`LinearFrac`), conformal round-metric pullbacks (`roundPullbackCenter`, `roundPullbackShift`, `roundPullbackScale`, `firstFundForm_rigid_stereoProj_comp_linearFrac`), inductive `SphereTree`, `NodeFrame`, `piecewiseStereoProj`, and `PatchData`.
   - **Theorem 2.1 (`eqn:metric_form_gen`, `template.tex:400-418`)**: `childFrame_seam_eq`, `continuous_piecewiseStereoProj`, `disjoint_exposedDom_of_valid`, `theorem_2_1_piecewise_metric`, and concrete depth-2 three-atom non-vacuity witness `threeAtomTree_valid`, `threeAtomTree_nonvacuous`.
5. **`Papers/arxiv-2201.04230/RayleighRitzAndStiffness.lean`**
   - Rayleigh--Ritz weak formulation, 2D conformal invariance of Dirichlet energy, spherical harmonics $f_0, \dots, f_8$ (`harmonicTestFun`, `harmonicPoly3`), and **Proposition 3.1 (`template.tex:496-505`)**: `stiffnessMatrix_eq_diagonal`, `proposition_stiffnessMatrix`, `stiffnessMatrix_rescale_sphere_eq`.
6. **`Papers/arxiv-2201.04230/PSU2ActionAndIntegrals.lean`**
   - **Lemma 3.1 (`template.tex:523-584`)**: $PSU(2)$ action on the 1-, 3-, and 5-dimensional spherical harmonic eigenspaces (`psu2Mat1`, `psu2Mat2`, `lemma_3_1_psu2_action`, `lemma_3_1_psu2_action_witness`).
   - Mass-matrix integral reductions (`eqn:A_integral`, `template.tex:507-620`): $PSU(2)$ change of variables (`gramEntryIntegral_psu2_reduction`), polar-coordinate and unit-circle contour integral representation (`gramEntryIntegral_closedBall_zero_eq_polar`, `thetaIntegral_eq_circleIntegral`), pole localization (`norm_thetaPoleIn_lt_one`, `one_lt_norm_thetaPoleOut`), and closed-form residue evaluations (`thetaIntegral_const_one`, `gramEntryIntegral_closedBall_zero_const_one`).
7. **`Papers/arxiv-2201.04230.lean`**
   - Root umbrella module re-exporting all six formalization submodules.

## Formalization Notes

Formalization notes for Daniel J. Cole, Stuart J. Hall, and Rachael Pirie, *Riemannian Geometry and Molecular Surfaces I: Spectrum of the Laplacian* (`arXiv:2201.04230v1`, `template.tex`).

### 1. Two-Atom Piecewise Stereographic Projection $\Phi_{2A}$ (`template.tex:296`)

- **Compiled statement (`template.tex:295-299`)**:
  $$\Phi_{2A}(z) = \begin{cases} \dfrac{r_1}{1+|\tau z|^2}(2\mathrm{Re}(\tau z), 2\mathrm{Im}(\tau z), |\tau z|^2 - 1 + c) & \text{if } |z| \ge R_2, \\ \dfrac{r_2}{1+|z|^2}(2\mathrm{Re}(z), 2\mathrm{Im}(z), |z|^2 - 1) & \text{if } |z| < R_2. \end{cases}$$
- **Note**: In the $|z| \ge R_2$ branch, $+c$ is written inside the third coordinate before multiplying by $\frac{r_1}{1+|\tau z|^2}$, rather than translating the sphere center to $(0,0,c)$ via $\varphi_{r_1}(\tau z) + (0,0,c)$ as stated on `template.tex:277` and `template.tex:283`. With $+c$ inside the factor, the image point does not lie on the sphere of radius $r_1$ centered at $(0,0,c)$ and fails to match the $|z| < R_2$ branch continuously along $|z| = R_2$.
- **Formalized counterexample & repair (`Papers/arxiv-2201.04230/StereographicRotation.lean`)**:
  - `Papers.arxiv_2201_04230.exists_not_mem_sphere_Phi2ALiteral` exhibits intersecting radii $r_1 = r_2 = 1$, separation $c = 1$, and $z = 3$ with $|z| = 3 \ge R_2 = \sqrt{3}$ where the literal formula `Phi2ALiteral` lies strictly outside the sphere centered at $(0,0,c)$ of radius $r_1$.
  - `Papers.arxiv_2201_04230.Phi2A` implements the intended translation $\varphi_{r_1}(\tau z) + (0,0,c)$ for $|z| \ge R_2$, and `Papers.arxiv_2201_04230.Phi2A_mem_sphere_of_le`, `Papers.arxiv_2201_04230.Phi2A_seam_eq`, `Papers.arxiv_2201_04230.continuous_Phi2A`, and `Papers.arxiv_2201_04230.firstFundForm_Phi2A_of_gt` verify sphere membership, seam continuity, and the induced metric on `template.tex:304-308`.

### 2. Missing Square in Disc Image Inequality of Lemma 2.1 (`lem:rot_lem`, `template.tex:351`)

- **Compiled statement (`template.tex:349-353`)**:
  $$\bigg|w - \frac{(1+R^2)\alpha\beta}{\alpha^2 - R^2|\beta|^2}\bigg| \sim \frac{R^2}{(\alpha^2 - R^2|\beta|^2)^2},$$
  where $\sim$ is $\le$ if $\alpha^2 - R^2|\beta|^2 > 0$ and $\ge$ if $\alpha^2 - R^2|\beta|^2 < 0$.
- **Note**: The left-hand side omits the exponent $2$ (it should be $|w - \cdots|^2$, matching the squared denominator on the right-hand side and the subsequent display at `template.tex:360-362`).
- **Formalized counterexample & repair (`Papers/arxiv-2201.04230/StereographicRotation.lean`)**:
  - `Papers.arxiv_2201_04230.lem_rot_lem_literal_counterexample` constructs $v = e_3 = (0,0,1)$ ($\alpha = 1$, $\beta = 0$, $d = \alpha^2 - R^2|\beta|^2 = 1$, $c = 0$), radius $R = 2$, and $w = 3 \notin \eta(\mathbb{D}(2))$ yet $\|3 - 0\| \le 4 = R^2 / d^2$.
  - `Papers.arxiv_2201_04230.mem_image_closedBall_rotMobius_pos` and `Papers.arxiv_2201_04230.mem_image_closedBall_rotMobius_neg` prove the sharp squared characterization $|w - c|^2 \le R^2 / (\alpha^2 - R^2|\beta|^2)^2$ (for $\alpha^2 - R^2|\beta|^2 > 0$) and $|w - c|^2 \ge R^2 / (\alpha^2 - R^2|\beta|^2)^2$ (for $\alpha^2 - R^2|\beta|^2 < 0$).

### 3. Clarification on Nested Disc Domains in Theorem 2.1 (`eqn:metric_form_gen`, `template.tex:402-417`)

- In `template.tex:402-417`, the piecewise metric is indexed by $z \in \mathbb{D}(a_i, R_i)$ for $i = 1, \dots, N-1$. As explained on `template.tex:391-394` and illustrated in Figure 6 (`fig:Sildenafil_disc`, `template.tex:689-692`), higher-level spheres (level $\ge 2$) correspond to child discs nested strictly inside their parent discs. Accordingly, in `Papers.arxiv_2201_04230.PatchData` and `Papers.arxiv_2201_04230.theorem_2_1_piecewise_metric` (`Papers/arxiv-2201.04230/PiecewiseMetric.lean`), the exposed domain of each sphere $i$ is formalized as $\mathbb{D}(a_i, R_i) \setminus \bigcup_{j \in \mathrm{children}(i)} \overline{\mathbb{D}}(a_j, R_j)$, partitioning $\mathbb{C}$ into mutually disjoint open regions.

## Source & Attribution

- **Title**: *Riemannian Geometry and Molecular Surfaces I: Spectrum of the Laplacian*
- **Author(s)**: Daniel J. Cole, Stuart J. Hall, Rachael Pirie
- **Copyright**: Copyright © 2022 Daniel J. Cole, Stuart J. Hall, Rachael Pirie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.04230 (`arXiv:2201.04230v1`); arXiv q-bio.QM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
