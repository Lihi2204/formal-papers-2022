# Formalization of `arxiv-2207.05625`

Lean 4 (`v4.36.0`, `module` system) formalization of A. C. Alvarez, J. Bruining, and D. Marchesin, *Nonlinear wave interactions in geochemical modeling* (*J. Differential Equations* **362**, 2023; [arXiv:2207.05625](https://arxiv.org/abs/2207.05625), formalized version `arXiv:2207.05625v1`), from `Surfacecomplexx1.tex`.

All definitions, theorems, witnesses, and statement-discrepancy counterexamples are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms or external megatheorems. All mathematical theory and analytical four-component Riemann–Goursat examples (§§1–8, including the open $3$-Lax perturbation family) are formalized symbolically; Section 7.1's numerical PHREEQC lookup-table coefficients and discretized solver plots are represented via explicit smooth symbolic densities and exact analytical Buckley–Leverett/carbonated-water witnesses rather than external PHREEQC datasets.

## Formalization Notes

Source inspected: `Surfacecomplexx1.tex` (A. C. Alvarez, J. Bruining, and D. Marchesin, *Nonlinear wave interactions in geochemical modeling*, *J. Differential Equations* **362**, 2023, `arXiv:2207.05625v1`).

### 1. Statement Discrepancies & Compiled Counterexamples

#### Note 1 — Missing `f_y` block in `A` (`\eqref{matrixA}`), unpulled left & swapped right eigenvector lifts (`\eqref{eigeqs2a}`, `\eqref{eiget1a}`–`\eqref{eiget1a2}`), row-scaling determinant factor (line 441), and missing `\varphi` factors (`\eqref{ueq1n}`, `\eqref{sd1}`–`\eqref{sd4}`)

- **Source location**: `Surfacecomplexx1.tex`, Section 3 (, Proposition ):
  - Eq. `\eqref{matrixA}` (lines 283–285): $A_{i, k+1} = u(\partial_{y_k}\rho_{wi} f + \partial_{y_k}\rho_{oi} f_o)$
  - Proposition , `\eqref{eigeqs2a}` (lines 318–323): states the left eigenvectors of $A - \lambda B$ are $(0, l_{\vec{v}_i}, 0)$
  - Line 441: writes $\det(A - \lambda B) = \mathcal{G}_{1,1}(\lambda) \det(G^{(2)}_{l,r}) \nu_{n+1}$, omitting the Gaussian-elimination row-scaling factor $[\rho_1]^n \nu_{n+1}^{n-1}$
  - Eq. `\eqref{ueq1n}` (line 460): $\xi_3(\lambda_{\Lambda_i}) = u f_o - \varphi \lambda_{\Lambda_i} s_o = u(1-f) - \lambda_{\Lambda_i}(1-s)$
  - Eqs. `\eqref{sd1}`–`\eqref{sd4}` (lines 480–506) and `\eqref{e40}` (line 510)
  - Eqs. `\eqref{eiget1a}`–`\eqref{eiget1a1}`, `\eqref{eA}`–`\eqref{eiget1a2}` (lines 532–559)
- **Why the literal formulas do not hold unconditionally**:
  1. When $f$ depends on $y$, the true Fréchet Jacobian of $u F(s, y)$ in the $y_k$-column includes $+u [\rho_i] \partial_{y_k} f(s, y)$ (which cancels in Step 1 elimination `reducedBlockMatrix` but shifts the first eigenvector coordinate $r_\Lambda^1$).
  2. In Proposition  (`\eqref{eigeqs2a}`), $(0, l_{\vec{v}_i}, 0)$ annihilates the eliminated block matrix $(E_2 E_1)(A - \lambda B)$, so the left eigenvector of $A - \lambda B$ is $(0, l_{\vec{v}_i}, 0) E_2 E_1$ rather than $(0, l_{\vec{v}_i}, 0)$.
  3. In `\eqref{eiget1a}`, the denominator $\mathcal{G}_{n+1, n+1}$ omits the Step-1 elimination pivot $\nu_{n+1}$ (`elimNu rw ro y (Fin.last (m + 1))`), `\eqref{eA}`–`\eqref{eB}` swap `a_j` and `b_j` across rows $1$ and $n + 1$, and `\eqref{eiget1a2}` writes $\delta_{i,j+1}$ for the middle block indices.
  4. Eq. `\eqref{ueq1n}` drops $\varphi$ from $\varphi \lambda_{\Lambda_i} (1 - s)$, while `\eqref{sd1}`–`\eqref{sd2}` drop the overall porosity factor $\varphi$ on $\mathcal{A}, \mathcal{B}$ and swap $\vartheta \leftrightarrow \varsigma$, and `\eqref{sd4}` writes $-\frac{-1}{s-f} \tau_{i,j}$.
- **Compiled Lean counterexample**: `Papers.arxiv_2207_05625.exists_paper_eigenvector_lift_mismatch` (`Papers/arxiv_2207_05625/LinearDegeneracy.lean:451`) constructs an explicit intended-domain `StateSpace 1` eigenstate (`0 < φ < 1`, `s ∈ (0, 1)`, `0 < u`, `IsParamSShapedFlow f sStar`, nonzero pivots `[ρ_0]`, `ν_{last}`, `ξ_1`, and nondegenerate `chemMatB φ rw ro y ≠ 0`) with nontrivial left/right reduced eigenvectors `l ≠ 0`, `v ≠ 0` such that both the literal unpulled left vector `(0, l, 0)` and the literal swapped/unpivoted right-lift vector fail to annihilate `pencilMatrix`.
- **Amended formalization**: `ConservationSystem.lean`, `SpectralReduction.lean`, and `EigenpairLifting.lean` define the exact Fréchet Jacobian `jacobianA` (matching `hasFDerivAt_flux` unconditionally and recovering `\eqref{matrixA}` when `fderiv ℝ (f s) y = 0` via `jacobianA_eq_paper_of_fderiv_y_eq_zero`), exact determinant identity `det_pencilMatrix_factorization` (with row-scaling factor `rhoJump^n * elimNu^(n-1)`), exact `xi3_chemicalSpeed`, exact `chemMatA`/`chemMatB`/`chemMatA1`/`chemMatB1` satisfying `reducedBlockMatrix_chemicalSpeed`, and exact `rightLiftMatrix`/`leftLiftRow` satisfying `pencilMatrix_mulVec_rightLiftMatrix_eq_zero` and `leftLiftRow_vecMul_pencilMatrix_eq_zero`.

#### Note 2 — Unconditional linear degeneracy at `\Lambda = 0` and `\Lambda = 1` (Corollary )

- **Source location**: `Surfacecomplexx1.tex`, Section 3, Corollary  (lines 577–581): *"If $\lambda_\Lambda = uf / (\varphi s)$ ($\Lambda_i = 0$) or $\lambda_\Lambda = u(1-f)/(\varphi(1-s))$ ($\Lambda_i = 1$), then the field associated to $\lambda_\Lambda$ is linearly degenerate."*
- **Note**: Without a conserved tracer species vanishing to first order in the complementary fluid phase and having stationary rock adsorption, $\Lambda = 0$ can be an isolated eigenvalue of a nondegenerate chemical pencil $\mathcal{A}(y) - \Lambda \mathcal{B}(y)$ ($\mathcal{B}(y) \neq 0$) whose lifted state-space eigenvector satisfies $\nabla \lambda_0 \cdot r \neq 0$.
- **Compiled Lean counterexample**: `Papers.arxiv_2207_05625.exists_not_linearlyDegenerate_zero_without_tracer` (`Papers/arxiv_2207_05625/LinearDegeneracy.lean:350`) constructs a smooth $m = 1$ (`Fin 3`) model satisfying all Section 2–3 hypotheses (`0 < φ < 1` at `φ = 1 / 2`, `s = 1 / 4 ∈ (0, 1)`, `u = 1 > 0`, `IsParamSShapedFlow f sStar` via `cubicBuckleyLeverett`, smooth `rw, ro, rr` with every species partitioning into both fluid phases, and nondegenerate `chemMatB φ rw ro y ≠ 0` with isolated eigenvalue `Λ = 0`) where `(A - λ_0 B) r = 0` (`r ≠ 0`) yet `fderiv ℝ (fun p ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 0) (s, y, u) r ≠ 0`.
- **Amended formalization**: `Papers.arxiv_2207_05625.linearlyDegenerate_zero_eigenvalue_of_conserved_water` and `Papers.arxiv_2207_05625.linearlyDegenerate_one_eigenvalue_of_conserved_oil` (`LinearDegeneracy.lean`) prove exact linear degeneracy under the sharp first-order conserved-tracer and stationary-adsorption hypotheses, instantiated in Section 7 on species `0` (hydrogen, absent in oil) via `Papers.arxiv_2207_05625.carb_linearlyDegenerate_zero` (`RiemannProblem.lean`).

#### Note 3 — Chemical inflection factorization `\nabla \lambda_{\Lambda_i} \cdot \vec{r}_{\Lambda_i}` (Proposition , `\eqref{fint}`) and `\partial_s \mathcal{G}_{\Lambda_i}` (Lemma )

- **Source location**: `Surfacecomplexx1.tex`, Section 4:
  - Proof of Lemma  (line 618): writes $\partial_s \mathcal{G}_{\Lambda_i}(s, y) = \partial_s^2 f(s, y) + (\lambda_{\Lambda_i} - \lambda_s) / (s - \Lambda_i)$, omitting the factor $\varphi / u$.
  - Section 4.2 (line 634): writes $\nabla \lambda_s \cdot \vec{r}_s = (1 / \varphi) \partial_s^2 f$, omitting the Darcy velocity factor $u$.
  - Proposition  (`\eqref{fint}`, `\eqref{wee}`, lines 645–675): claims $(\lambda_s - \lambda_{\Lambda_i})$ unconditionally factors out of $\nabla \lambda_{\Lambda_i} \cdot \vec{r}_{\Lambda_i}$ (leading lines 674–675 to classify $\Gamma_{\Lambda_i} = \{\lambda_s = \lambda_{\Lambda_i}\}$ as a component of the chemical inflection locus $\mathcal{I}_{\Lambda_i}$), omits $u$ in `\eqref{wee}`/`\varpi_j`, duplicates $1/\varphi$, swaps $a_j, b_j$, and contracts `\eqref{wee}` inconsistently.
- **Note**: When $\partial_y f \neq 0$ (explicitly allowed by Assumption `\ref{assumption1}` when phase viscosity depends on composition $y$), a state on the coincidence locus $\lambda_s = \lambda_\Lambda$ can fail to be an inflection point along $\vec{r}_\Lambda$. In contrast, the fixed-point locus $\mathcal{C}_s = \{f(s, y) = s\}$ unconditionally annihilates $\nabla \lambda_\Lambda \cdot \vec{r}_\Lambda$ when $\rho_r$ is stationary.
- **Compiled Lean counterexample**: `Papers.arxiv_2207_05625.exists_fderiv_chemicalSpeed_ne_zero_at_coincidence` (`Papers/arxiv_2207_05625/BifurcationWitnesses.lean:280`) constructs a smooth $m = 1$ eigenstate satisfying all Section 2–4 hypotheses (`0 < φ < 1` at `φ = 1 / 2`, `u = 1 > 0`, `IsParamSShapedFlow f sStar` via composition-dependent `quadraticBrooksCoreyFlow 1 (exp y_0)` with `fderiv ℝ (f s) y ≠ 0`, smooth positive exponential phase densities, constant rock adsorption `rr = 0`, nondegenerate `chemMatB φ rw ro y ≠ 0` with external eigenvalue `Λ = 9 / 2 > 1`, `(s, y) = (3 / 4, 0) ∈ coincidenceLocus f Λ`, `saturationSpeed = chemicalSpeed = 48 / 25`, and nontrivial eigenpair `(v, r)`) such that `fderiv (chemicalSpeed ·) (s, y, u) r = -6 / 25 ≠ 0`.
- **Amended formalization**: `hasDerivAt_coincidenceResidual` (`CoincidenceLoci.lean`), `deriv_saturationSpeed`, `chemicalSpeedGrad`, `fderiv_chemicalSpeed_rightLiftMatrix`, and `fderiv_chemicalSpeed_eq_zero_on_cs` (`BifurcationLoci.lean`, demonstrated on an active $D_y f \neq 0$ state in `exists_chemicalSpeed_barrier_witness` in `BifurcationWitnesses.lean`).

#### Note 4 — Unscaled Rankine–Hugoniot first component `\Phi_{i1}` in `\eqref{rank1}`

- **Source location**: `Surfacecomplexx1.tex`, Section 5, `\eqref{rank1}` (line 693):
  $$\Phi_{i1} = s^+(\rho_{wi}^+ - \rho_{oi}^+) + \rho_{oi}^+ - (s^-(\rho_{wi}^- - \rho_{oi}^-) + \rho_{oi}^-) + (\rho_{ri}^+ - \rho_{ri}^+).$$
- **Note**: Line 693 omits the porosity factor $\varphi$ multiplying the fluid accumulation jump, omits $(1 - \varphi)$ multiplying the rock adsorption jump, and writes $\rho_{ri}^+ - \rho_{ri}^+$ (`= 0`) instead of $\rho_{ri}^+ - \rho_{ri}^-$. Consequently, at $0 < \varphi < 1$ with $\rho_r^+ \neq \rho_r^-$, an exact Rankine–Hugoniot shock $[G_i] \sigma - F_i^+ u^+ + F_i^- u^- = 0$ fails the literal dot product with `![σ, u^+, u^-]`.
- **Compiled Lean counterexample**: `Papers.arxiv_2207_05625.exists_paper_rhVector_zero_mismatch` (`Papers/arxiv_2207_05625/SaturationBranch.lean:279`) constructs an explicit $m = 1$, $\varphi = 1 / 2$ Rankine–Hugoniot shock with compositional S-shaped fractional flow (`IsParamSShapedFlow` via `cubicBuckleyLeverett`), interior saturations $s^-, s^+ \in (0, 1)$, and positive Darcy velocities $u^-, u^+ > 0$ whose literal `\eqref{rank1}` vector has nonzero inner product with `![σ, uR, uL]`.
- **Amended formalization**: `Papers.arxiv_2207_05625.rhVector` (`HugoniotLocus.lean`) defines component `0` as `accJump φ rw ro rr sL yL sR yR i` (`rhVector_zero_eq_expanded`), proving full equivalence `rhVector_dotProduct_eq_zero_iff` and recovering the unscaled fluid formula when `φ = 1` (`rhVector_zero_of_porosity_one`).

#### Note 5 — Geometrical compatibility speed inequality in Section 7.1.1

- **Source location**: `Surfacecomplexx1.tex`, Section 7.1.1:
  - Line 976 writes $\lambda_{\Lambda_2}(C) = \sigma(C, R)$ for the 4-wave solution $L \to A \to B \to C \to R$, contradicting line 971's numerical speeds $\lambda_{\Lambda_2}(C) = 3.42 \times 10^{-5} < 5.26 \times 10^{-5} = \lambda_s(C) = \sigma(C, R)$ and lines 842–845 (`\eqref{sequence}`) where geometrical compatibility only requires non-decreasing wave speeds $\sigma_{\mathrm{prev}} \le \sigma_{\mathrm{next}}$. (In the `Figure` `\ref{satu2}` caption on line 971, `R = (0.15, 0.03, 2.74)` and `\sigma(C, L)` are likewise typos for `R = (0.27, 0.3, 2.74)` and `\sigma(C, R)`.)
- **Compiled Lean verification & counterwitness**:
  - `Papers.arxiv_2207_05625.exists_carb_fourWave_riemann_witness` (`Papers/arxiv_2207_05625/CarbonatedWaterRiemann.lean:769`) constructs an exact analytical 4-component (`m = 2`, `Fin 4`) cross-plane 4-wave Riemann solution `L → A → B → C → R` at physical porosity `φ = 1 / 2 ∈ (0, 1)` with active surface-complexation rock adsorption (`(1 - φ) ρ_{r3} ≠ 0`) and S-shaped fractional flow satisfying $\lambda_{\Lambda_2}(C) < \lambda_s(C) = \sigma(C, R)$, together with the open family of strict $3$-Lax shocks $C \to R^*$.
  - `Papers.arxiv_2207_05625.not_riemannSolution_speed_drop` (`RiemannProblem.lean:248`) and `Papers.arxiv_2207_05625.exists_not_isRiemannSolution_speed_reversal` (`Papers/arxiv_2207_05625/CarbonatedWaterRiemann.lean:943`) confirm on genuine Buckley–Leverett saturation shocks at `φ = 1 / 2` that reversing the speed ordering violates `IsRiemannSolution`.

### 2. Minor Typographical, Figure & Notational Notes

- **Section 2**: In `Surfacecomplexx1.tex` lines 225–254, Brooks–Corey boundary derivative vanishing $\partial_s f(1, y) = 0$ holds as the one-sided interior limit $\lim_{s \to 1^-} \partial_s f(s, y) = 0$ for non-integer exponents, formalized cleanly via `Tendsto (deriv f) (𝓝[<] 1) (𝓝 0)` in `ConservationLaw.IsSShapedFlow`.
- **Section 3 (lines 287, 369–372, 392, 404, 409, 411)**: Lines 287 and 392 write `k=1,n-1` and `j=1,n-1` (missing ellipses); lines 369–372 (`\eqref{gamma1}`–`\eqref{gamma}`) specialize $n + 1$ to $4$ ($\nu_4, \gamma_{4,j}, \varrho_{4,j}, \pi_{4,j}$); lines 404 and 411 write `i=2,n` and `i=2,\dots,n-1` for $i = 2, \dots, n$; and line 409 writes $\nu_{n+1}(-\nu_i) - \nu_{n+1}\nu_i = 0$ instead of $\nu_{n+1}\nu_i - \nu_i\nu_{n+1} = 0$.
- **Section 6 (lines 745–753, 764, 778–781, 808–810)**: `\eqref{equvv}`–`\eqref{useses}` write both $(s, y, u)(0) = (s^-, y^-, u^-)$ and $u(\xi^-) = u^-$ with lower integral limit $\xi^- = \lambda(s^-, y^-)$ (formalized cleanly for arbitrary initial parameter $\xi_0$ with $u(\xi_0) = u^-$); line 764 writes "$n - 1$ kinds of shocks" for $n$ wave families ($1$ saturation + $n-1$ chemical); lines 778–781 use upper index $n$ instead of $n - 1$ for chemical eigenvalues; and line 810 duplicates line 808 ($\mathcal{R}_{\Lambda_i}\mathcal{H}_{\Lambda_i}$).
- **Section 7 text & figures (lines 904–1003)**:
  - Figures `\ref{surfaI1}` (`coincidence2A1.eps`, line 906) and `\ref{surfaI}` (`infleccao1.eps`, line 916) swap the $y_1$ and $y_2$ axis labels relative to line 941's domain $[0, 1] \times [0, 0.4] \times [2.7, 4]$ and Figures `\ref{satu2aa}`–`\ref{satu3}` (which plot $y_1 \in [0, 0.3]$ and $y_2 \in [2.7, 2.9]$); Figure `\ref{surfaI}` (`infleccao1.eps`) also repeats the label $\nabla \lambda_{\Lambda_1} \cdot R_{\Lambda_1} = 0$ on all three chemical inflection sheets.
  - Line 943 writes $\nabla \Lambda_s \cdot \vec{r}_s < 0$ ("infection surface") for $\nabla \lambda_s \cdot \vec{r}_s < 0$ ("inflection surface").
  - Figure `\ref{satu2aa}` caption (line 955) writes $y_2 = 0.3$ where the graphic (`Finalab2022a.eps`) labels plane $\mathcal{R}$ at $y_1 = 0.3$.
  - Figure `\ref{satu2}` (`Final13b2022.eps`, line 969) swaps the curve labels $\mathcal{R}_{\Lambda_1}$ and $\mathcal{R}_{\Lambda_2}$ on the graphic path $A \to B \to C$ (text lines 947, 966 place $\mathcal{R}_{\Lambda_1}$ on $A \to B$ inside $y_1 = 0.03$ and $\mathcal{R}_{\Lambda_2}$ on $B \to C$ crossing to $y_1 = 0.3$).
  - Figure `\ref{satu3}` caption (lines 999–1000) writes `2.73.15 × 10^{-5}`, `\mathcal{R}_{\Lambda_1}(B)`, `\mathcal{H}_s(C)`, and `\sigma(C, L)` for the extended curve and `\mathcal{H}_s(B)` / `\sigma(B, R)`.

## Source & Attribution

- **Title**: *Nonlinear wave interactions in geochemical modeling*
- **Author(s)**: A. C. Alvarez, J. Bruining, D. Marchesin
- **Copyright**: Copyright © 2023 A. C. Alvarez, J. Bruining, D. Marchesin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.05625 (`arXiv:2207.05625v1`); DOI: https://doi.org/10.1016/j.jde.2022.12.034; *Journal of Differential Equations* **362** (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Reusable Conservation-Law Modules (`PaperLib.Analysis.ConservationLaw`)

- [`PaperLib/Analysis/ConservationLaw/BuckleyLeverett.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ConservationLaw/BuckleyLeverett.lean) (583 lines): canonical S-shaped fractional flow predicate `ConservationLaw.IsSShapedFlow` on $[0, 1]$, derivative monotonicity, strict convexity/concavity, super-unit inflection slope $f'(s^*) > 1$, unique unit-slope points `ConservationLaw.unitSlopeLeft` and `ConservationLaw.unitSlopeRight`, and unique interior fixed point `ConservationLaw.fixedPoint`.
- [`PaperLib/Analysis/ConservationLaw/ChordTangency.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ConservationLaw/ChordTangency.lean) (493 lines): chord-tangency residual `ConservationLaw.chordResidual`, unique disjoint left and right external tangency branches `ConservationLaw.chordTangentLeft` and `ConservationLaw.chordTangentRight` for $\Lambda < 0 \lor 1 < \Lambda$, complete two-branch locus characterization `ConservationLaw.setOf_deriv_eq_div_eq_pair`, and endpoint degeneration at $\Lambda \in \{0, 1\}$.
- [`PaperLib/Analysis/ConservationLaw/BrooksCorey.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ConservationLaw/BrooksCorey.lean) (565 lines): cubic Buckley–Leverett flow `ConservationLaw.cubicBuckleyLeverett` (with non-tautology and $\Lambda = 1/2$ sharpness checks), globally smooth quadratic Brooks–Corey fractional flow `ConservationLaw.quadraticBrooksCoreyFlow` (`contDiff_quadraticBrooksCoreyFlow`, `existsUnique_isSShapedFlow_quadraticBrooksCoreyFlow`), and general real-exponent Brooks–Corey relative permeabilities and fractional flows `ConservationLaw.brooksCoreyRelPermWater`, `ConservationLaw.brooksCoreyRelPermOil`, and `ConservationLaw.brooksCoreyFlow`.

### Paper Modules (`Papers/arxiv_2207_05625/`)

All declarations in the modules below live inside `namespace Papers.arxiv_2207_05625`.

| Module | Lines | Source Section & Labels | Key Declarations |
|:--- |:--- |:--- |:--- |
| [`Papers/arxiv_2207_05625.lean`](Papers/arxiv_2207_05625/) | 144 | Root export (`§§1–8`) | Re-exports all 16 paper modules below |
| [`FractionalFlow.lean`](Papers/arxiv_2207_05625/FractionalFlow.lean) | 564 | `§2` (, `\eqref{frac1ab}`) | `effectiveSaturation`, `connateBrooksCoreyRelPermWater`, `connateBrooksCoreyRelPermOil`, `connateBrooksCoreyFlow`, `connateOilFractionalFlow`, `strictMonoOn_connateBrooksCoreyFlow` |
| [`CompositionalFlow.lean`](Papers/arxiv_2207_05625/CompositionalFlow.lean) | 466 | `§2` (, , `\eqref{star}`, `\eqref{s1s2}`) | `CompSpace`, `IsParamSShapedFlow`, `unitSlopeLeftAt`, `unitSlopeRightAt`, `fixedPointAt`, `existsUnique_isParamSShapedFlow_quadraticBrooksCoreyFlow`, `exists_isParamSShapedFlow_compQuadraticWitness`, `not_isParamSShapedFlow_fst` |
| [`ConservationSystem.lean`](Papers/arxiv_2207_05625/ConservationSystem.lean) | 551 | `§§1, 3` (`\eqref{eqt}`, `\eqref{eqt2}`, `\eqref{ge1}`, `\eqref{matrixB}`, `\eqref{matrixA}`) | `StateSpace`, `stateTangent`, `stateVec`, `accumulationMap`, `fluxBaseMap`, `fluxMap`, `rhoJump`, `jacobianB`, `jacobianA`, `hasFDerivAt_accumulation`, `hasFDerivAt_flux`, `selfSimilar_conservation_eq_zero_iff` |
| [`SpectralReduction.lean`](Papers/arxiv_2207_05625/SpectralReduction.lean) | 648 | `§3` (, `\eqref{matrixnew}`–`\eqref{gge}`) | `xi1`, `xi2`, `xi3`, `pencilMatrix`, `elimGamma`, `elimVarrho`, `elimPi`, `elimNu`, `elimVartheta`, `elimVarsigma`, `elimTau`, `step1Matrix`, `step2Matrix`, `reducedBlockMatrix`, `det_pencilMatrix_factorization`, `det_pencilMatrix_eq_zero_iff` |
| [`EigenpairLifting.lean`](Papers/arxiv_2207_05625/EigenpairLifting.lean) | 678 | `§§3, 4.1` (, , `\eqref{lambdasa}`–`\eqref{eiget1a2}`) | `saturationSpeed`, `saturationEigenvector`, `chemicalSpeed`, `chemMatA`, `chemMatB`, `chemMatA1`, `chemMatB1`, `reducedBlockMatrix_chemicalSpeed`, `det_pencilMatrix_chemicalSpeed_eq_zero_iff`, `chemPencil_const_rr`, `rightLiftMatrix`, `leftLiftRow` |
| [`LinearDegeneracy.lean`](Papers/arxiv_2207_05625/LinearDegeneracy.lean) | 510 | `§3` (, `\eqref{eigeqs2a}`, `\eqref{eiget1a}`–`\eqref{eiget1a2}`) | `linearlyDegenerate_zero_eigenvalue_of_conserved_water`, `linearlyDegenerate_one_eigenvalue_of_conserved_oil`, `exists_nontrivial_chemical_eigenpair`, `exists_not_linearlyDegenerate_zero_without_tracer`, `exists_paper_eigenvector_lift_mismatch` |
| [`CoincidenceLoci.lean`](Papers/arxiv_2207_05625/CoincidenceLoci.lean) | 904 | `§4.1` (, , , `\eqref{gfun}`–`\eqref{gam1a}`) | `coincidenceResidual`, `coincidenceLocus`, `coincidenceLeftBranch`, `coincidenceRightBranch`, `coincidenceLocus_inter_eq_union`, `not_isPreconnected_coincidenceLocus_inter`, `contDiffAt_coincidenceLeftMap`, `contDiffAt_coincidenceRightMap`, `chemicalSpeed_eq_iff` |
| [`BifurcationLoci.lean`](Papers/arxiv_2207_05625/BifurcationLoci.lean) | 620 | `§4.2` (, `\eqref{is}`, `\eqref{fint}`, `\eqref{wee}`) | `saturationInflectionLocus`, `deriv_saturationSpeed`, `fderiv_saturationSpeed_stateTangent`, `contDiff_sStar_graph_of_deriv3_ne_zero`, `chemicalSpeedGrad`, `hasFDerivAt_chemicalSpeed`, `chemInflectionWeight`, `fderiv_chemicalSpeed_rightLiftMatrix`, `fderiv_chemicalSpeed_eq_zero_on_cs` |
| [`BifurcationWitnesses.lean`](Papers/arxiv_2207_05625/BifurcationWitnesses.lean) | 518 | `§4` (`\eqref{gfun}`–`\eqref{fint}`) | `exists_fderiv_chemicalSpeed_ne_zero_at_coincidence`, `exists_coincidenceLocus_two_branch_witness`, `exists_chemicalSpeed_barrier_witness` |
| [`HugoniotLocus.lean`](Papers/arxiv_2207_05625/HugoniotLocus.lean) | 675 | `§§1, 5` (, `\eqref{eqrt2a}`, `\eqref{rh1aa}`–`\eqref{hl2a1}`) | `RankineHugoniotEq`, `accJump`, `rhVector`, `travelingShock`, `integral_conservation_travelingShock_iff`, `rowTripleMat`, `hugoniotLocus`, `mem_hugoniotLocus_iff_det_eq_zero`, `mem_hugoniotLocus_iff_of_linearIndependent` |
| [`SaturationBranch.lean`](Papers/arxiv_2207_05625/SaturationBranch.lean) | 400 | `§5` (`\eqref{key1}`, saturation-branch lemma) | `rankineHugoniot_darcyVelocity_eq`, `rankineHugoniot_darcyVelocity_div_eq`, `saturationBranch_mem_hugoniotLocus`, `rankineHugoniot_saturationBranch`, `rankineHugoniotEq_saturationBranch_iff`, `exists_paper_rhVector_zero_mismatch`, `exists_nontrivial_compositional_shock` |
| [`RarefactionSplitting.lean`](Papers/arxiv_2207_05625/RarefactionSplitting.lean) | 789 | `§6` (`\eqref{equvv}`–`\eqref{useses}`) | `chemPencil_stationary_rr`, `chemicalLiftCoeffG`, `chemicalLiftCoeffB`, `IsSaturationRarefactionCurve`, `IsChemicalRarefactionCurve`, `darcyVelocity_eq_mul_exp_integral_of_chemicalODE`, `hasDerivAt_mul_exp_integral`, `abs_darcyVelocity_sub_le_of_integral_le` |
| [`WaveInteractions.lean`](Papers/arxiv_2207_05625/WaveInteractions.lean) | 757 | `§6` (`\S 6` collisions & overtaking) | `WaveFamily`, `WaveKind`, `IsSaturationShock`, `IsChemicalShock`, `IsCompositeSaturationWave`, `IsCompositeChemicalWave`, `IsElementaryWave`, `IsWaveInteraction`, `IsDistinctFamilyCollision`, `IsSameFamilyOvertaking` |
| [`RiemannProblem.lean`](Papers/arxiv_2207_05625/RiemannProblem.lean) | 684 | `§7` (, , `\eqref{sequence}`, `\eqref{fsombre1}`, `\eqref{fsombre}`) | `IsRiemannChain`, `IsRiemannSolution`, `not_riemannSolution_speed_drop`, `carbWaterDensities`, `carbOilDensities`, `carbRockAdsorption`, `carb_det_chemMatA_eq_zero`, `carb_linearlyDegenerate_zero`, `riemannSolution_fourWave_of_compatible`, `riemannSolution_threeWave_of_compatible` |
| [`CharacteristicShock.lean`](Papers/arxiv_2207_05625/CharacteristicShock.lean) | 451 | `§7.1.1` (backward BL shock tangency & $3$-Lax shocks) | `shockChordResidual`, `existsUnique_characteristicShockPoint`, `characteristicShockPoint`, `not_exists_characteristicShockPoint_inflection`, `deriv_lt_deriv_characteristicShockPoint`, `strictLaxThreeShock_of_lt_characteristicShockPoint`, `characteristicShockPoint_cubicBuckleyLeverett_sixth` |
| [`CarbonatedWaterRiemann.lean`](Papers/arxiv_2207_05625/CarbonatedWaterRiemann.lean) | 972 | `§7.1.1` (analytical 4-wave & 3-wave Riemann–Goursat solutions) | `exists_carb_fourWave_riemann_witness`, `exists_carb_threeWave_riemann_witness`, `exists_not_isRiemannSolution_speed_reversal` |

## Formalization Notes & Witnesses

See `## Formalization Notes` for mathematical statement discrepancies and compiled Lean 4 counterexamples:
- `Papers.arxiv_2207_05625.exists_paper_eigenvector_lift_mismatch` (`LinearDegeneracy.lean`)
- `Papers.arxiv_2207_05625.exists_not_linearlyDegenerate_zero_without_tracer` (`LinearDegeneracy.lean`)
- `Papers.arxiv_2207_05625.exists_fderiv_chemicalSpeed_ne_zero_at_coincidence` (`BifurcationWitnesses.lean`)
- `Papers.arxiv_2207_05625.exists_paper_rhVector_zero_mismatch` (`SaturationBranch.lean`)
- `Papers.arxiv_2207_05625.exists_not_isRiemannSolution_speed_reversal` (`CarbonatedWaterRiemann.lean`)

## Verification

From the repository root:

```bash
lake build --no-ansi -q \
  PaperLib.Analysis.ConservationLaw.BuckleyLeverett \
  PaperLib.Analysis.ConservationLaw.ChordTangency \
  PaperLib.Analysis.ConservationLaw.BrooksCorey \
  'Papers.arxiv_2207_05625'
lake exe runLinter --no-build \
  PaperLib.Analysis.ConservationLaw.BuckleyLeverett \
  PaperLib.Analysis.ConservationLaw.ChordTangency \
  PaperLib.Analysis.ConservationLaw.BrooksCorey \
  'Papers.arxiv_2207_05625'
lake exe axioms \
  --module PaperLib.Analysis.ConservationLaw.BuckleyLeverett \
  --module PaperLib.Analysis.ConservationLaw.ChordTangency \
  --module PaperLib.Analysis.ConservationLaw.BrooksCorey \
  --module 'Papers.arxiv_2207_05625'
lake exe module-system \
  PaperLib.Analysis.ConservationLaw.BuckleyLeverett \
  PaperLib.Analysis.ConservationLaw.ChordTangency \
  PaperLib.Analysis.ConservationLaw.BrooksCorey \
  'Papers.arxiv_2207_05625'
```
