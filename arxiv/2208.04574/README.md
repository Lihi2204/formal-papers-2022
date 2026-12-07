# Linear Isotropic Cosserat Shell Model Including Terms up to $O(h^5)$: Existence and Uniqueness

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ionel-Dumitrel Ghiba, Mircea Bîrsan, and Patrizio Neff, *"A linear isotropic Cosserat shell model including terms up to $O(h^5)$. Existence and uniqueness"*, `arXiv:2208.04574v1` (`math.AP`, 2022).

## Formalization Notes

**Paper**: Ionel-Dumitrel Ghiba, Mircea Bîrsan, Patrizio Neff, *"A linear isotropic Cosserat shell model including terms up to $O(h^5)$. Existence and uniqueness"*, `arXiv:2208.04574v1` (`https://arxiv.org/abs/2208.04574`, `linear-models.tex`).

The notes below record six mathematical statement and formula discrepancies in the compiled source of `arXiv:2208.04574v1` (`linear-models.tex`, lines 1–1643), together with their repaired Lean 4 statements and compiling counterexamples on genuine geometric and Sobolev carriers in `namespace Papers.arxiv_2208_04574`.

---

### 1. Sign of the `(3, α)` Block in Equation (2.21) (`linear-models.tex`, lines 480–508)

- **Compiled statement**: In Section 2.4, equation (2.21) (`linear-models.tex`, lines 480–508; unnumbered third row at line 505) writes
  $$\mathcal{E}_{m,s}\mathrm{B}_{y_0}^2 + \mathrm{C}_{y_0}\mathcal{K}_{e,s}\mathrm{B}_{y_0} = -[\nabla\Theta]^{-T}\begin{pmatrix} (\mathcal{R} - \mathcal{G}\mathrm{L}_{y_0})\mathrm{L}_{y_0} & 0 \\ +\mathcal{T}\mathrm{L}_{y_0}^2 & 0 \end{pmatrix}[\nabla\Theta]^{-1}.$$
- **Note**: In `[\nabla\Theta]^T (\mathcal{E}_{m,s}\mathrm{B}_{y_0}^2 + \mathrm{C}_{y_0}\mathcal{K}_{e,s}\mathrm{B}_{y_0}) [\nabla\Theta]`, the `(3, α)` row of `[\nabla\Theta]^T \mathcal{E}_{m,s}\mathrm{B}_{y_0}^2 [\nabla\Theta]` equals `+\mathcal{T}\mathrm{L}_{y_0}^2` while `[\nabla\Theta]^T \mathrm{C}_{y_0}\mathcal{K}_{e,s}\mathrm{B}_{y_0} [\nabla\Theta]` has zero third row. Factoring out the overall minus sign in `-[\nabla\Theta]^{-T}(\cdots)[\nabla\Theta]^{-1}` therefore gives `-\mathcal{T}\mathrm{L}_{y_0}^2` rather than `+\mathcal{T}\mathrm{L}_{y_0}^2` in the bottom-left block.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2208_04574.erratum_eq5_bottom_left_sign` (`Papers/arxiv_2208_04574/KoiterAndLinearization.lean`), evaluated on the smooth regular parabolic cylinder `ParametricSurface.parabolicCylinderParam` at `0` with smooth deformation `m(x₁, x₂) = (x₁, x₂, x₁)` and microrotation `Q̄ ≡ 1 ∈ SO(3)`.
  - Amended identity: `Papers.arxiv_2208_04574.nonlinCurvChange_eq_block` (`Papers/arxiv_2208_04574/ShellGeometry.lean`).

---

### 2. Omission of the Cosserat Couple Modulus `μc` in Theorem 3.3 (`linear-models.tex`, lines 987–1009)

- **Compiled statement**: In Section 3.3.2, Theorem 3.3 (lines 987–1009) asserts existence and uniqueness of a weak solution `(u, ϑ) ∈ \mathcal{A}_{\mathrm{lin}} = H₀¹(ω; ℝ³) × H₀¹(ω; ℝ³)` to the truncated $O(h^3)$ linear Cosserat shell variational problem (3.51) (lines 960–962) under the standing Cosserat assumption `μc > 0` (from Section 2.3 and Theorem 3.2; omitted in line 1007, which states `μ > 0`, `2λ + μ > 0`, `b₁, b₂, b₃ > 0`, `Lc > 0`) whenever the thickness `h > 0` satisfies either
  - `(i)` `h |κ₁|, h |κ₂| < α` (`0 < α < 2√3`) and `h² < \frac{(5 - 2√6)(α² - 12)²}{4α²} \frac{c₂⁺}{C₁⁺}`, or
  - `(ii)` `h |κ₁|, h |κ₂| < \frac{1}{a}` with `a > \max\{1 + \frac{√2}{2}, \frac{1 + \sqrt{1 + 3(C₁⁺/c₁⁺)}}{2}\}`,
  where `c₁⁺ = \min\{\mu, \frac{2\mu(2\lambda+\mu)}{\lambda+2\mu}\}`, `C₁⁺ = \max\{\mu, \frac{2\mu(2\lambda+\mu)}{\lambda+2\mu}\}`, and `c₂⁺ = \mu L_{\mathrm{c}}^2 \min\{b_1, b_2, 3 b_3\}` denote the smallest and largest eigenvalues of `W_{\mathrm{shell}}^\infty(S)` and the smallest eigenvalue of `W_{\mathrm{curv}}(S)` (so `C₁⁺`, `c₁⁺` depend only on `(μ, λ)`).
- **Note**: Unlike the algebraic coercivity Proposition 2.2 (lines 424–444), which explicitly uses `\max\{C₁⁺, \mu_{\mathrm{c}}\}` and `\min\{c₁⁺, \mu_{\mathrm{c}}\}`, the printed thickness conditions `(i)` and `(ii)` in Theorem 3.3 omit `\mu_{\mathrm{c}}`. Because the truncated $O(h^3)$ energy drops the stabilizing $O(h^5)$ term `\frac{h^5}{80} W_{\mathrm{shell}}(\mathcal{E}_{m,s}^{\mathrm{lin}}\mathrm{B}_{y_0}^2 + \mathrm{C}_{y_0}\mathcal{K}_{e,s}^{\mathrm{lin}}\mathrm{B}_{y_0})` while retaining the indefinite `-\frac{h^3}{12}` cross-term `W_{\mathrm{shell}}(\mathcal{E}_{m,s}^{\mathrm{lin}}, (\mathcal{E}_{m,s}^{\mathrm{lin}}\mathrm{B}_{y_0} + \mathrm{C}_{y_0}\mathcal{K}_{e,s}^{\mathrm{lin}})\mathrm{B}_{y_0})` whose skew-symmetric part scales linearly with `\mu_{\mathrm{c}}`, fixing `(μ, λ, b₁, b₂, b₃, Lc, h)` inside both printed regimes `(i)` and `(ii)` on a curved shell (such as a circular cylinder with `\mathrm{K} = 0` and `\mathrm{H} = 1/2`) and choosing `\mu_{\mathrm{c}} > 1 > 0` sufficiently large drives the $O(h^3)$ bilinear form to strictly negative values on `H₀¹(ω; ℝ³)²` and produces a parameter value `\mu_{\mathrm{c}} > 1 > 0` at which weak existence/uniqueness fails.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2208_04574.erratum_th1h3_not_coercive` and `Papers.arxiv_2208_04574.erratum_th1h3_not_existsUnique` (`Papers/arxiv_2208_04574/Th1h3Counterexample.lean`), constructed on the smooth injective circular cylinder `y₀(x₁, x₂) = (sin x₁, x₂, -cos x₁)` over the open unit disk `ω = B(0, 1) ⊂ ℝ²` (`Papers/arxiv_2208_04574/CircularCylinderShell.lean`) satisfying all standing and local regularity, constitutive (`μc > 1 > 0`), and printed thickness hypotheses `(i)` and `(ii)`.
  - Amended theorems (replacing `C₁⁺` by `\max\{C₁⁺, \mu_{\mathrm{c}}\}` and `c₁⁺` by `\min\{c₁⁺, \mu_{\mathrm{c}}\}`, matching Proposition 2.2): `Papers.arxiv_2208_04574.isCoercive_shellBilinFormH3`, `Papers.arxiv_2208_04574.th1h3_existence_uniqueness_h3`, `Papers.arxiv_2208_04574.th1h3_existence_uniqueness_h3_i`, and `Papers.arxiv_2208_04574.th1h3_existence_uniqueness_h3_ii` (`Papers/arxiv_2208_04574/ExistenceUniqueness.lean`), with curved-shell joint non-vacuity verified in `Papers.arxiv_2208_04574.circularCylinder_th100_and_th1h3_witness` (`Papers/arxiv_2208_04574/Th1h3Counterexample.lean`).

---

### 3. Coefficient of `‖skew R^{lin,plate}‖²` in Equations (4.10)–(4.11) (`linear-models.tex`, lines 1112–1123)

- **Compiled statement**: In Section 4, equations (4.10)–(4.11) (lines 1112–1123, the expanded flat-plate energy display) write the flat-plate $O(h)$ bending-type curvature energy contribution inside `h μ Lc² (...)` at lines 1117–1118 with coefficient `(8 b₃ + b₁ / 3) ‖\mathrm{skew}\,\mathcal{R}^{\mathrm{lin,plate}}‖²`.
- **Note**: For the flat plate `y₀(x₁, x₂) = (x₁, x₂, 0)`, `\mathcal{K}_{e,s}^{\mathrm{lin,plate}}` has upper-left `2 × 2` block `-(R_{12}, -R_{11}; R_{22}, -R_{21})`, so `[\mathrm{tr}(\mathcal{K}_{e,s}^{\mathrm{lin,plate}})]² = (R_{21} - R_{12})² = 2 ‖\mathrm{skew}\,\mathcal{R}^{\mathrm{lin,plate}}‖²` rather than `8 ‖\mathrm{skew}\,\mathcal{R}^{\mathrm{lin,plate}}‖²`. Together with `\frac{b₁}{3} ‖\mathrm{skew}\,\mathcal{R}^{\mathrm{lin,plate}}‖²` from `b₁ ‖\mathrm{dev}\,\mathrm{sym}\,\mathcal{K}_{e,s}^{\mathrm{lin,plate}}‖²`, the exact coefficient is `(2 b₃ + b₁ / 3)`.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2208_04574.erratum_e89lplate_pointwise` and `Papers.arxiv_2208_04574.erratum_e89lplate_integral` (`Papers/arxiv_2208_04574/FlatPlateReduction.lean`), showing both pointwise and integrated strict inequality on any nonempty open domain `Ω ⊆ ℝ²` for smooth compactly supported fields when `μ, Lc, b₃, h > 0`.
  - Amended identities: `Papers.arxiv_2208_04574.shellEnergyH5_flatPlaneParam_eq_plateEnergyExpanded` and `Papers.arxiv_2208_04574.plateEnergyPaperClaimed_sub_plateEnergyExpanded` (`Papers/arxiv_2208_04574/FlatPlateReduction.lean`).

---

### 4. Lamé Stiffness Expressions for `C ν` and `D ν` in Section 5 (`linear-models.tex`, lines 1159–1161)

- **Compiled statement**: Following equation (4.12) (lines 1137–1140; equations in Section 5 continue the Section 4 equation counter), the unnumbered Lamé conversion display for `C = \frac{Eh}{1 - ν²}` and `D = \frac{Eh³}{12(1 - ν²)}` (lines 1158–1162) writes
  $$C\nu = \frac{4\mu(\lambda+\mu)}{\lambda+2\mu}\,h, \qquad D\nu = \frac{4\mu(\lambda+\mu)}{\lambda+2\mu}\,\frac{h^3}{12}.$$
- **Note**: The right-hand sides above equal `C` and `D` themselves; multiplying by `\nu = \frac{\lambda}{2(\lambda+\mu)}` yields
  $$C\nu = \frac{2\mu\lambda}{\lambda+2\mu}\,h, \qquad D\nu = \frac{2\mu\lambda}{\lambda+2\mu}\,\frac{h^3}{12}.$$
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2208_04574.erratum_pietraszkiewicz_C_nu` and `Papers.arxiv_2208_04574.erratum_pietraszkiewicz_D_nu` (`Papers/arxiv_2208_04574/SixParameterComparison.lean`), valid for all `μ > 0`, `2λ + μ > 0`, and `h > 0`.
  - Amended identities: `Papers.arxiv_2208_04574.stretchingStiffness_eq`, `Papers.arxiv_2208_04574.stretchingStiffness_mul_poissonRatio`, `Papers.arxiv_2208_04574.bendingStiffness_eq`, and `Papers.arxiv_2208_04574.bendingStiffness_mul_poissonRatio` (`Papers/arxiv_2208_04574/SixParameterComparison.lean`).

---

### 5. Coefficient `β₁` in Remark 5.1 (i) (`linear-models.tex`, lines 1177–1181)

- **Compiled statement**: In Section 5, Remark 5.1 (i) (equation (4.15), lines 1177–1181, with `β₁` on line 1179; equations in Section 5 continue the Section 4 equation counter) matches the leading curvature energy `(h - \mathrm{K}\frac{h^3}{12}) W_{\mathrm{curv}}(\mathcal{K}_{e,s}^{\mathrm{lin}})` against the quadratic 6-parameter Eremeyev–Pietraszkiewicz energy (4.14) (lines 1165–1168) with
  $$\beta_1 = 2\Bigl(h - \mathrm{K}\frac{h^3}{12}\Bigr)\mu L_{\mathrm{c}}^2\,\frac{12\,b_3 - b_1}{3}.$$
- **Note**: Since `W_{\mathrm{curv}}(K) = \mu L_{\mathrm{c}}^2\bigl(b_1(\lVert\mathrm{sym}\,K\rVert^2 - \frac{1}{3}(\mathrm{tr}\,K)^2) + b_2\lVert\mathrm{skew}\,K\rVert^2 + b_3(\mathrm{tr}\,K)^2\bigr)` and equation (4.14) carries an outer factor of `\frac{1}{2}`, matching `\frac{1}{2}\beta_1 [\mathrm{tr}(K^\parallel)]^2` against `(h - \mathrm{K}\frac{h^3}{12})\mu L_{\mathrm{c}}^2\bigl(b_3 - \frac{b_1}{3}\bigr)[\mathrm{tr}(K^\parallel)]^2` yields `(3 b₃ - b₁) / 3` rather than `(12 b₃ - b₁) / 3`:
  $$\beta_1 = 2\Bigl(h - \mathrm{K}\frac{h^3}{12}\Bigr)\mu L_{\mathrm{c}}^2\,\frac{3\,b_3 - b_1}{3}.$$
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2208_04574.erratum_remark_5_1_beta1` (`Papers/arxiv_2208_04574/SixParameterComparison.lean`).
  - Amended identities: `Papers.arxiv_2208_04574.two_mul_curvEnergy_eq_tangential`, `Papers.arxiv_2208_04574.shellMembEnergy_add_curvEnergy_eq_energyEP`, and `Papers.arxiv_2208_04574.shellMembEnergy_add_curvEnergy_lin_eq_energyEP` (`Papers/arxiv_2208_04574/SixParameterComparison.lean`).

---

### 6. Swapped Christoffel Summation Indices in Equation (A.5) (`linear-models.tex`, lines 1594–1597)

- **Compiled statement**: In Appendix A, equation (A.5) (`linear-models.tex`, lines 1594–1597) writes the fifth term in the covariant expression for the classical linearized Koiter bending tensor `\mathcal{R}_{\mathrm{Koiter}}^{\mathrm{lin}}` (line 1595) as
  $$+\sum_{\gamma=1,2} b_\beta^\gamma\Bigl(\partial_{x_\alpha} v_\gamma - \sum_{\tau=1,2} \Gamma_{\alpha\tau}^\gamma v_\gamma\Bigr).$$
- **Note**: In the covariant derivative `v_{\gamma|\alpha} = \partial_{x_\alpha} v_\gamma - \sum_{\tau=1,2} \Gamma_{\alpha\gamma}^\tau v_\tau` (compare the fourth term `+\sum_{\gamma=1,2} b_\alpha^\gamma(\partial_{x_\beta} v_\gamma - \sum_{\tau=1,2} \Gamma_{\beta\gamma}^\tau v_\tau)` on line 1595 and Ciarlet, *Mathematical Elasticity, Vol. III: Theory of Shells*, 2000, p. 181), the summation index `τ` contracts against `v_τ` rather than `Γ_{\alpha\tau}^\gamma`. With the printed indices `Γ_{\alpha\tau}^\gamma v_\gamma`, the tensor fails to vanish under rigid-body translations of curved surfaces.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2208_04574.erratum_formR_index_swap` (`Papers/arxiv_2208_04574/KoiterAndLinearization.lean`), evaluated on the smooth elliptic paraboloid `y₀(x₁, x₂) = (x₁, x₂, (x₁² + x₂²)/2)` at `x = (1, 0)` with constant displacement `v ≡ (1, 0, 0)`, where `linKoiterBendingStrain y₀ v x = 0` whereas the printed formula evaluates at entry `(2, 1)` (`Fin` index `(1, 0)`) to `-1 / (4√2) ≠ 0`.
  - Amended identity: `Papers.arxiv_2208_04574.linKoiterBendingStrain_eq_covariant` and exact discrepancy formula `Papers.arxiv_2208_04574.paperFormRBendingStrain_sub_linKoiterBendingStrain` (`Papers/arxiv_2208_04574/KoiterAndLinearization.lean`).

## Source & Attribution

- **Title**: *A linear isotropic Cosserat shell model including terms up to $O(h^5)$. Existence and uniqueness*
- **Author(s)**: Ionel-Dumitrel Ghiba, Mircea Bîrsan, Patrizio Neff
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2208.04574 (`arXiv:2208.04574v1`); arXiv math.AP (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2208.04574v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations reside in `namespace Papers.arxiv_2208_04574` and are exported via [`Papers/arxiv_2208_04574.lean`](Papers/arxiv_2208_04574/).
- **Mathematical coverage (`linear-models.tex`, Sections 1–5 and Appendix A)**:
  - **Section 2**: Matrix axial/cross-product algebra, geometrically nonlinear Cosserat shell kinematics (`\mathcal{E}_{m,s}`, `\mathcal{K}_{e,s}`, `\mathcal{G}`, `\mathcal{T}`, `\mathcal{R}`, `\mathcal{N}`), fundamental surface tensors `A_{y₀}`, `B_{y₀}`, `C_{y₀}`, Gauss and mean curvature identities (Remark 2.3 (i)–(v)), $O(h^5)$ and truncated $O(h^3)$ elastic shell energy densities, and algebraic coercivity bounds (Propositions 2.1 and 2.2).
  - **Section 3**: Exact Fréchet/Gateaux linearization on `SO(3)` via `NormedSpace.exp` (`m_t = y₀ + t v`, `Q̄_t = exp(t anti ϑ)`), linearized strain and curvature tensors (`\mathcal{E}_{m,s}^{\mathrm{lin}}`, `\mathcal{K}_{e,s}^{\mathrm{lin}}`, Remark 3.1 and equation (3.13)), Sobolev weak formulations on `\mathcal{A}_{\mathrm{lin}} = H₀¹(ω; ℝ³) × H₀¹(ω; ℝ³)`, Poincaré and Cosserat–Korn-type inequalities on `H₀¹(ω; ℝ³)²`, Lax–Milgram existence and uniqueness for the $O(h^5)$ model (Theorem 3.2) and the repaired truncated $O(h^3)$ model (Theorem 3.3), Remark 3.4 comparisons, curved circular-cylinder Sobolev witnesses, and the Hilbert-space counterexample to the unamended statement of Theorem 3.3.
  - **Section 4**: Consistency reduction to the linear isotropic Cosserat flat plate (`y₀(x₁, x₂) = (x₁, x₂, 0)`), decoupled in-plane vs. Reissner–Mindlin bending/transverse-shear subsystems, and exact plate energy expansion (equations (4.4) and (4.10)–(4.11)).
  - **Section 5**: Tangential/normal Frobenius orthogonal splitting, Lamé vs. engineering shell stiffnesses `C` and `D`, comparison with the 6-parameter Pietraszkiewicz–Chróścielewski and Eremeyev–Pietraszkiewicz linear shell energies (equations (4.12) and (4.14)), and Remark 5.1 (i)–(v) including Cayley–Hamilton `B_{y₀}² = 2 H B_{y₀} - K A_{y₀}` expansions.
  - **Appendix A**: Classical linear (first) Koiter membrane-bending model (`\mathcal{G}_{\mathrm{Koiter}}^{\mathrm{lin}}`, `\mathcal{R}_{\mathrm{Koiter}}^{\mathrm{lin}}`), exact normal-vector and second-fundamental-form linearization, and covariant Christoffel/Weingarten tensor representations (including equation (A.5)).
- **Source discrepancies**: Six typographical or statement discrepancies in `arXiv:2208.04574v1` (in equation (2.21), Theorem 3.3, equations (4.10)–(4.11), the Section 5 `C ν` / `D ν` conversion display, Remark 5.1 (i) / equation (4.15), and Appendix A equation (A.5)) are documented with compiling genuine-carrier counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`MatrixAlgebra.lean`](Papers/arxiv_2208_04574/MatrixAlgebra.lean) | Matrix cross products (`vecCrossMat`, `matTransposeCrossVec`), skew-symmetric `anti` / `axl` isomorphism (`so(3) ≅ ℝ³`), `2 × 2 → 3 × 3` and `3 × 2 → 3 × 3` lifting/column maps (`liftFlat`, `liftHat`, `appendCol`, `appendZero`, `extractCols`), Frobenius norm identities, and orthogonal Cartan decomposition (`cartan_decomp`, `frobenius_norm_sq_cartan`) (Sections 2.1 and 3.1). |
| [`EnergyCoercivity.lean`](Papers/arxiv_2208_04574/EnergyCoercivity.lean) | Elastic moduli and Footnote 1 (`youngModulus`, `poissonRatio`, `bulkModulus`, `lame_pos_iff_poisson_young`), membrane-shear `shellEnergy`, mixed `mpEnergy`, curvature `curvEnergy`, $O(h^5)$/`O(h^3)` energy densities (`shellEnergyH5`, `shellEnergyH3`), symmetric bilinear polarizations, spectral constants `shellInftyMinEig`, `shellInftyMaxEig`, `curvMinEig`, `curvMaxEig`, sharpness attainment, and algebraic coercivity Propositions 2.1 (`propcoerh5_coercive_h5`) and 2.2 (`coerh3r_coercive_h3`) (Sections 2.3–2.4). |
| [`ShellGeometry.lean`](Papers/arxiv_2208_04574/ShellGeometry.lean) | Midsurface frame `gradTheta0 = (∇y₀ \vert n₀)`, block matrix helper `blockMat`, contravariant basis `contraVec`, fundamental tensors `tensorA`, `tensorB`, `tensorC`, Gauss/mean/principal curvatures, Cayley–Hamilton identity, Remark 2.3 (i)–(v), Remark 3.1 (equations (3.13), (3.14), and (3.16)), nonlinear/linearized strain and curvature measures, and nonlinear factorizations in equation (2.21) (Sections 2.2, 2.4, 3.1, and 3.2.1). |
| [`LinearizationCalculus.lean`](Papers/arxiv_2208_04574/LinearizationCalculus.lean) | Exact `t = 0` derivatives along `m_t = y₀ + t v` and `Q̄_t = exp(t anti ϑ) ∈ SO(3)` (`NormedSpace.exp`) recovering `\mathcal{E}_{m,s}^{\mathrm{lin}}`, `\mathcal{K}_{e,s}^{\mathrm{lin}}`, `\mathcal{G}^{\mathrm{lin}}`, `\mathcal{T}^{\mathrm{lin}}`, `\mathcal{R}^{\mathrm{lin}}`, nonlinear Koiter frame-indifference, and Gauss/Weingarten/Christoffel covariant identities (Sections 2.4, 3.1, and Appendix A). |
| [`KoiterAndLinearization.lean`](Papers/arxiv_2208_04574/KoiterAndLinearization.lean) | Classical linear Koiter membrane-bending model (`linKoiterBendingStrain`, `koiterShellEnergy`), exact linearization of unit normal and second fundamental form, covariant Christoffel/Weingarten formulas (including equation (A.5)), and counterexamples `erratum_eq5_bottom_left_sign` and `erratum_formR_index_swap` (Appendix A & Section 2.4). |
| [`FlatPlateReduction.lean`](Papers/arxiv_2208_04574/FlatPlateReduction.lean) | Specialization to `ParametricSurface.flatPlaneParam`, decoupled stretching/drilling vs. bending/transverse-shear strains, exact plate energy identity (`shellEnergyH5_flatPlaneParam_eq_plateEnergyExpanded`), and counterexamples `erratum_e89lplate_pointwise` / `erratum_e89lplate_integral` (Section 4). |
| [`SixParameterComparison.lean`](Papers/arxiv_2208_04574/SixParameterComparison.lean) | Tangential/normal projection splitting (`tangentialPart`, `normalPart`), engineering stiffnesses `stretchingStiffness` / `bendingStiffness`, 6-parameter `energyPietraszkiewicz` and `energyEP` matching, Remark 5.1 (i)–(v), parabolic-cylinder witness `remark_5_1_v_parabolicCylinder_witness`, and counterexamples `erratum_pietraszkiewicz_C_nu`, `erratum_pietraszkiewicz_D_nu`, `erratum_remark_5_1_beta1` (Section 5). |
| [`ShellKinematics.lean`](Papers/arxiv_2208_04574/ShellKinematics.lean) | Section 2.2 shell kinematics (`shellRefMap`, `rhoMemb`, `rhoBend`, `quadraticAnsatz`, `rcondh5_implies_ch5in`) and canonical Sobolev/`L²` function spaces (`ShellH10`, `AdmissibleSpace`, `ShellL2`, `ShellL2Mat`) on `TauCeti.W1p` / `TauCeti.W1p0`, bounded `L^\infty` multipliers, continuous matrix projections (`symL2MatL`, `skewL2MatL`, `traceL2MatL`, `devSymL2MatL`), and weighted bilinear builders (Sections 2.2, 2.3, and 3.2–3.3). |
| [`SurfaceRegularity.lean`](Papers/arxiv_2208_04574/SurfaceRegularity.lean) | Pointwise continuity of reference-surface geometric fields and uniform `L^\infty(\omega)` measurability/boundedness estimates (`gradSurfaceMat_ext_meas_bd`, `inv_gradTheta0_meas_bd`, `geom_tensors_meas_bd`) under equation (3.35) (Sections 2.2, 3.2, and 3.3). |
| [`WeakFormulation.lean`](Papers/arxiv_2208_04574/WeakFormulation.lean) | Weak strain and curvature operators `linStrainOp` and `linCurvOp` (equation (3.31)) on `AdmissibleSpace ω`, weighted `L²` shell/curvature bilinear builders, and continuous symmetric $O(h^5)$ variational bilinear form `shellBilinFormH5` (equation (3.34)) and energy functional `shellEnergyFunctionalH5` (equation (3.27)) (Sections 3.2 and 3.3.1). |
| [`WeakFormulationH3.lean`](Papers/arxiv_2208_04574/WeakFormulationH3.lean) | Continuous symmetric truncated $O(h^3)$ Sobolev bilinear form `shellBilinFormH3` (equation (3.51)) and energy functional `shellEnergyFunctionalH3` (equation (3.50)) (Section 3.3.2). |
| [`ExistenceUniqueness.lean`](Papers/arxiv_2208_04574/ExistenceUniqueness.lean) | Componentwise Poincaré inequality, Cosserat–Korn-type inequality on `AdmissibleSpace ω`, coercivity and Lax–Milgram existence/uniqueness for the $O(h^5)$ model (`th100_existence_uniqueness_h5`, `th100_existence_uniqueness_h5_sSup`) and repaired $O(h^3)$ model (`th1h3_existence_uniqueness_h3`, `th1h3_existence_uniqueness_h3_i`, `th1h3_existence_uniqueness_h3_ii`), and Remark 3.4 analysis (Section 3.3). |
| [`CircularCylinderShell.lean`](Papers/arxiv_2208_04574/CircularCylinderShell.lean) | Smooth injective circular-cylinder midsurface `circularCylinderParam` on the open unit disk `unitDiskOpens`, smooth compactly supported `ShellH10` state builder `mkShellH10UnitDisk`, affine `μc`-decomposition of `shellBilinFormH3`, and negative-energy state `th1h3CounterexampleState` for large `μc` (Section 3.3.2). |
| [`Th1h3Counterexample.lean`](Papers/arxiv_2208_04574/Th1h3Counterexample.lean) | Abstract Hilbert-space clopen connectedness breakdown lemma `exists_not_existsUnique_of_coercive_and_neg`, curved-shell Sobolev non-vacuity witness `circularCylinder_th100_and_th1h3_witness`, and full Sobolev counterexamples `erratum_th1h3_not_coercive` and `erratum_th1h3_not_existsUnique` to the printed statement of Theorem 3.3 (Section 3.3.2). |
