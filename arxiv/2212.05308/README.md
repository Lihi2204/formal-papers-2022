# Controllability of periodic linear systems, the Poincaré sphere, and quasi-affine systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Controllability of periodic linear systems, the Poincare sphere, and quasi-affine systems*
- **Author(s)**: Fritz Colonius, Alexandre Santana, Juliana Setti
- **Copyright**: Copyright © 2023 Fritz Colonius, Alexandre Santana, Juliana Setti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05308 (`arXiv:2212.05308`); DOI: https://doi.org/10.1007/s00498-023-00369-y; Mathematics of Control, Signals, and Systems (Rank #171)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 (`v4.36.0`) formalization of Fritz Colonius, Alexandre Santana, and Juliana Setti, *Controllability of periodic linear systems, the Poincaré sphere, and quasi-affine systems*, formalized from `main.tex` (`arXiv:2212.05308v1`, compiled source dated December 2, 2022).

All definitions, lemmas, propositions, theorems, corollaries, and Section 6 examples in the formalization—together with the general global Carathéodory propagator library `PaperLib.Analysis.ODE.CaratheodoryPropagator`—are proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no external megatheorems.

**Scope summary**:
- **Formalized results**: All 20 core compiled mathematical items across Sections 2–7 (Lemmas 2.1, 2.2, 3.3, 3.4, 4.1, 4.2, 4.5; Propositions 2.3, 2.6, 5.2; Theorems 2.4, 3.1, 4.3, 4.6, 5.3, 7.1, 7.2 + its Claim; Definition 4.4; Corollary 7.3), the scalar (`d = 1`) corollary of Section 6, and all analytical claims of Examples 6.1, 6.2, and 6.3, together with sharp repairs and compiling counterexamples for three displayed formula discrepancies in Section 6 (see [Formalization Notes](#formalization-notes)).
- **Non-theorem commentary & figures**: Qualitative phase-portrait figures (`Figures 1–3`) and the narrative commentary in Remark 5.4 summarizing Colonius–Kliemann on Morse decompositions of projective chain-recurrent components are outside the formal theorem inventory, while the underlying equator skew-flow conjugacy (`equatorHomeomorph_sphereSkewFlow_coe`) is formally proved.
- **Explicit instantiations**: Domain-level realizations verify joint hypothesis satisfiability across the linear, periodic, control-set, and quasi-affine theories (`jordanHalfMatrix`, `mixedBlockMatrix`, `squareWave_floquetExponents_witness`, `mixed_periodic_controlSet_witness`, and `hyperbolic_quasiAffine_1d_witness`).

## Module Map

| Module | Paper Coverage & Mathematical Role | Key Declarations |
| :--- | :--- | :--- |
| [`CaratheodoryPropagator.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/CaratheodoryPropagator.lean) | Global $L^1_{\mathrm{loc}}$ linear propagators, variation of constants, Floquet conjugation, Volterra/Coppel–Lozinskii comparison | `ODE.l1LinearPropagatorEquiv`, `ODE.l1VariationOfConstants`, `ODE.existsUnique_ae_hasDerivAt_l1VariationOfConstants` |
| [`ModulusPolynomial.lean`](Papers/arxiv_2212_05308/ModulusPolynomial.lean) | Modulus factorization of real polynomials & `realGenEigenspace` over `ℂ` | `exists_isCoprime_mul_eq_of_norm`, `moduliSet`, `realGenEigenspace` |
| [`ModulusSubspace.lean`](Papers/arxiv_2212_05308/ModulusSubspace.lean) | Modulus subspaces `E⁻, E⁰, E⁺`, kernel characterization, internal direct sums | `modulusSubspace`, `stableSubspace`, `centerSubspace`, `unstableSubspace`, `isInternal_modulusSubspace_moduliSet` |
| [`ModulusProjections.lean`](Papers/arxiv_2212_05308/ModulusProjections.lean) | Bounded idempotent modulus projections & uniform Gelfand contraction bounds | `modulusProjL`, `stableProjL`, `centerProjL`, `unstableProjL`, `exists_uniform_norm_pow_le_on_stableSubspace_conj` |
| [`DiscreteLyapunov.lean`](Papers/arxiv_2212_05308/DiscreteLyapunov.lean) | Inversion symmetry for modulus projections & discrete two-sided Lyapunov exponents | `exists_bounds_on_modulusSubspace_eq`, `tendsto_log_norm_zpow_div_iff` |
| [`ModulusWitnesses.lean`](Papers/arxiv_2212_05308/ModulusWitnesses.lean) | Matrix conjugation covariance & explicit 2D/4D mixed-spectrum realizations | `modulusSubspace_toEuclideanLin_conj`, `jordanHalfMatrix`, `mixedBlockMatrix` |
| [`FloquetFlow.lean`](Papers/arxiv_2212_05308/FloquetFlow.lean) | Phase shift on `AddCircle T`, `propagatorAt`, `monodromyAt`, `skewFlow`, `timeReverse` | `phaseShift`, `propagatorAt`, `monodromyAt`, `skewFlow`, `timeReverse` |
| [`FloquetSpaces.lean`](Papers/arxiv_2212_05308/FloquetSpaces.lean) | Sec. 3 (`Theorem 3.1`): Floquet multipliers, exponents, invariant Floquet spaces, Lyapunov characterization | `floquetMultipliers`, `floquetExponents`, `floquetSpace`, `isInternal_floquetSpace`, `tendsto_lyapunov_skewFlow_iff_mem_floquetSpace` |
| [`SpectralBundles.lean`](Papers/arxiv_2212_05308/SpectralBundles.lean) | Sec. 3–4 (`\eqref{bundle1}`): spectral fibers, Whitney subbundles, uniform contraction/expansion & square-wave realization | `stableFiber`, `centerFiber`, `unstableFiber`, `stableBundle`, `centerBundle`, `unstableBundle`, `squareWave_floquetExponents_witness` |
| [`PeriodicLinear.lean`](Papers/arxiv_2212_05308/PeriodicLinear.lean) | Sec. 2 (`Lemmas 2.1–2.2`, `Prop 2.3`, `Thm 2.4` Brunovsky): trajectories, reachable/controllable sets, time reversal | `admissibleControls`, `controlTrajectory`, `reachableSet`, `controllableSet`, `IsUnconstrainedControllable`, `brunovsky_controllability_tfae` |
| [`AutonomizedSystem.lean`](Papers/arxiv_2212_05308/AutonomizedSystem.lean) | Sec. 2–3 (`Prop 2.6`, `\eqref{aug1}`, `Lemmas 3.3–3.4`): period unions & autonomized system on `AddCircle T × E` | `reachablePeriodUnion`, `controllablePeriodUnion`, `autonomizedTrajectory`, `autonomizedReachableFrom`, `autonomizedControllableTo`, `univ_prod_zero_subset_interior_autonomized` |
| [`SpectralControl.lean`](Papers/arxiv_2212_05308/SpectralControl.lean) | Sec. 4 (`Lemmas 4.1–4.2`, `Thm 4.3`): `d`-period shift, bounded core slices, spectral sandwich of `R^a` & `C^a` | `dPeriodPropagator`, `stableCoreBundle`, `unstableCoreBundle`, `autonomizedReachableFrom_spectral_sandwich`, `autonomizedControllableTo_spectral_sandwich`, `spectral_characterization_reachable_controllable` |
| [`ControlSetTheory.lean`](Papers/arxiv_2212_05308/ControlSetTheory.lean) | Sec. 4/5/7 (`Def 4.4`, `Rem 4.7`): abstract control sets, Zorn existence, uniqueness along interior curves, conjugacy, local accessibility | `IsControlSet`, `exists_isControlSet_superset`, `IsControlSet.eq_of_continuous_curve_in_interior`, `isControlSet_image_homeomorph_unique`, `IsLocallyAccessible` |
| [`ControlSet.lean`](Papers/arxiv_2212_05308/ControlSet.lean) | Sec. 4 (`Def 4.4`, `Lemma 4.5`, `Thm 4.6`): unique control set `D^a`, spectral sandwich, boundedness criterion & 3D mixed realization | `IsAutonomizedControlSet`, `autonomizedControlSet`, `existsUnique_isAutonomizedControlSet_interior_nonempty`, `autonomizedControlSet_characterization`, `mixed_periodic_controlSet_witness` |
| [`PoincareGeometry.lean`](Papers/arxiv_2212_05308/PoincareGeometry.lean) | Sec. 5 (`Prop 5.2`, `Thm 5.3` geometry): Poincaré sphere `S^d`, equator `S^{d,0}`, upper hemisphere `S^{d,+}`, `e_P^0`, `e_P`, `e_S` | `PoincareSphere`, `poincareEquator`, `poincareUpperHemisphere`, `poincarePointDiffeomorph`, `poincareDiffeomorph`, `equatorHomeomorph` |
| [`PoincareFlow.lean`](Papers/arxiv_2212_05308/PoincareFlow.lean) | Sec. 5 (`\eqref{ext}`, `\eqref{5.3}`, `\eqref{hom_S}`): extended ODE, projected Poincaré trajectories, conjugacy intertwinings | `extendedGen`, `poincareVectorField`, `poincareTrajectory`, `poincareUpperTrajectory`, `sphereHomTrajectory`, `poincareHomeomorph_intertwine` |
| [`PoincareControl.lean`](Papers/arxiv_2212_05308/PoincareControl.lean) | Sec. 5 (`Prop 5.2`, `Thm 5.3`): Poincaré sphere control set `D_P^a = e_P(D^a)`, uniqueness, equator trace & boundedness equivalence | `poincareUpperAutonomizedTrajectory`, `poincareControlSet`, `existsUnique_isControlSet_poincareUpper_interior_nonempty`, `poincareControlSet_characterization` |
| [`ExampleScalar.lean`](Papers/arxiv_2212_05308/ExampleScalar.lean) | Sec. 6 (`d = 1` trichotomy & `Example 6.1`): scalar control-set trichotomy, `2`-periodic example, Claim & two discrepancy repairs | `scalar_controlSet_trichotomy`, `ex61_controlSet_eq_closure_reachable`, `ex61_claim_summary`, `ex61_step_diff_erratum_1865`, `ex61_tau_ineq_erratum_1874` |
| [`ExamplePlanar.lean`](Papers/arxiv_2212_05308/ExamplePlanar.lean) | Sec. 6 (`Examples 6.2 & 6.3`): saddle & unstable-node Poincaré sphere portraits, equator reduction, linearizations & discrepancy repair | `ex62_poincareVectorField_coords`, `ex62_controlSet_characterization`, `ex62_sphere_linearizations`, `ex62_linearization_e2_erratum`, `ex63_controlSet_and_reachable_equator`, `ex63_equator_floquet_and_asymptotics` |
| [`QuasiAffineFlows.lean`](Papers/arxiv_2212_05308/QuasiAffineFlows.lean) | Sec. 7 (`\eqref{qaffine2}`, `\eqref{bilinear}`, `\eqref{periodic_v}`): quasi-affine & bilinear shift flows, Gronwall shrinking, hyperbolic fixed-point map | `quasiAffineTrajectory`, `bilinearTrajectory`, `quasiAffineSysPhi`, `quasiAffinePeriodicTraj`, `hyperbolicFixedPoint` |
| [`QuasiAffine.lean`](Papers/arxiv_2212_05308/QuasiAffine.lean) | Sec. 7 (`Thms 7.1–7.2`, `Claim`, `Cor 7.3`): control set `D` containing `π₂(D_v^a)`, uniqueness, closure formula, Poincaré projection & 1D realization | `exists_quasiAffine_controlSet_superset_periodic`, `exists_periodic_hyperbolic_near_interior`, `existsUnique_quasiAffine_controlSet_closure_eq`, `quasiAffine_poincare_unique_controlSet`, `hyperbolic_quasiAffine_1d_witness` |
| [`arxiv-2212.05308.lean`](Papers/arxiv_2212_05308/) | Root umbrella module re-exporting all 20 paper modules in `Papers.arxiv_2212_05308` | — |

## Verification

```bash
lake build PaperLib.Analysis.ODE.CaratheodoryPropagator
lake exe runLinter --no-build PaperLib.Analysis.ODE.CaratheodoryPropagator
lake exe module-system 'Papers.arxiv_2212_05308' PaperLib.Analysis.ODE.CaratheodoryPropagator
lake exe axioms --module 'Papers.arxiv_2212_05308'
lake exe axioms --module PaperLib.Analysis.ODE.CaratheodoryPropagator
```

## Formalization Notes

All discrepancies listed below refer to the compiled source `main.tex` (`arXiv:2212.05308v1`). Each item is disproved in Lean 4 under the paper's standing hypotheses and accompanied by its repaired statement.

### 1. Example 6.1 (`main.tex:1865`): Omitted `e^{-3k}` factor on `τ ∈ [1, 2]`

- **Compiled source (`main.tex:1858–1868`)**: For `k ∈ ℕ` and `τ ∈ [1, 2]`, the period-step difference is written as
  ```latex
  \varphi(2(k+1)+\tau;0,0)-\varphi(2k+\tau;0,0)
    = e^{-2\tau+1}\left[e^{-3}\left(\frac{1}{2}e-1\right)+\frac{1}{2}\right] > 0.
  ```
- **Discrepancy**: The factor `e^{-3k}` from `(e^{-3(k+1)} - e^{-3k})\varphi(\tau;0,0) + e^{-3k}r(\tau)` was inadvertently dropped on the second branch (`τ ∈ [1, 2]`). The displayed expression agrees only at `k = 0` and is strictly too large for every `k ≥ 1`. The positivity conclusion (`> 0`) remains true.
- **Counterexample in Lean (`k = 1`, `τ = 1`)**: [`ex61_step_diff_erratum_1865`](Papers/arxiv_2212_05308/ExampleScalar.lean#L767-L774) proves
  ```lean
  (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * ((1 + 1 : ℕ) : ℝ) + 1)) 0 -
    (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (1 : ℕ) + 1)) 0 ≠
      Real.exp (-2 * 1 + 1) * (Real.exp (-3) * ((1 / 2 : ℝ) * Real.exp 1 - 1) + 1 / 2)
  ```
- **Repaired theorem**: [`ex61_step_diff_Icc_one_two`](Papers/arxiv_2212_05308/ExampleScalar.lean#L743-L760) restores the factor `Real.exp (-3 * (k : ℝ))` for all `k : ℕ` and `τ ∈ [1, 2]`, and [`ex61_k_strictMono`](Papers/arxiv_2212_05308/ExampleScalar.lean#L776-L782) establishes strict positivity across `[0, 2]`.

### 2. Example 6.1 (`main.tex:1874`): Reversed inequality direction for `0 ≤ σ ≤ τ ≤ 1`

- **Compiled source (`main.tex:1870–1877`)**: To prove that `R_{2k+\tau}(0, 0)` is increasing with `τ ∈ [0, 1]`, the text writes for `0 ≤ σ ≤ τ ≤ 1`:
  ```latex
  \varphi(2k+\tau;0,0)=\varphi(\tau;0,\varphi(2k;0,0))=e^{-\tau}(\varphi(2k;0,0)-1)+1\leq\varphi(2k+\sigma;0,0).
  ```
- **Discrepancy**: As noted immediately afterward in `main.tex:1876–1877`, one has `e^{-\tau} ≤ e^{-\sigma}` and `\varphi(2k; 0, 0) - 1 ≤ 0`. Multiplying the nonpositive quantity `\varphi(2k; 0, 0) - 1` reverses the order relation, giving `\varphi(2k+\sigma;0,0) ≤ e^{-\tau}(\varphi(2k;0,0)-1)+1 = \varphi(2k+\tau;0,0)` (`≥` at line 1874 rather than `≤`), which is the inequality required for `R_{2k+\tau}(0, 0)` to increase with `τ`.
- **Counterexample in Lean (`k = 0`, `σ = 0`, `τ = 1`)**: [`ex61_tau_ineq_erratum_1874`](Papers/arxiv_2212_05308/ExampleScalar.lean#L820-L824) proves
  ```lean
  ¬ (Real.exp (-1) * ((controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (0 : ℝ))) 0 - 1) + 1 ≤
    (controlTrajectory ex61A ex61B 0 0 (fun _ ↦ euc1 1) (2 * (0 : ℝ) + 0)) 0)
  ```
- **Repaired theorems**: [`ex61_tau_ineq_sharp`](Papers/arxiv_2212_05308/ExampleScalar.lean#L804-L818) proves `φ(2k + σ; 0, 0) ≤ exp (-τ) * (φ(2k; 0, 0) - 1) + 1`, and [`ex61_tau_mono_Icc_zero_one`](Papers/arxiv_2212_05308/ExampleScalar.lean#L826-L831) deduces `φ(2k + σ; 0, 0) ≤ φ(2k + τ; 0, 0)` for `0 ≤ σ ≤ τ ≤ 1`.

### 3. Example 6.2 (`main.tex:1936–1944`): Sign of the `(2, 2)` entry in the sphere linearization at `e²`

- **Compiled source (`main.tex:1934–1944`)**: Linearizing the Poincaré sphere system `\eqref{Ex6.2}` at `e¹ = (1, 0, 0)` and `e² = (0, 1, 0)` in the remaining two coordinates yields the combined matrix
  ```latex
  \begin{pmatrix} \mp 2 & u \\ 0 & -1 \end{pmatrix}
  ```
  with stated eigenvalues `\mp 2` and `\mp 1` and eigenvectors `(x, 0)^T` and `(\pm u \cdot x, x)^T` (`x ≠ 0`).
- **Discrepancy**: For `e² = (0, 1, 0)` (bottom signs), substituting `s₂ = \sqrt{1 - s₁² - s₃²}` into the `(s₁, s₃)` equations of `\eqref{Ex6.2}` and differentiating at `(s₁, s₃) = (0, 0)` yields the Jacobian `[[2, u], [0, 1]]`, with `(2, 2)` entry `+1` rather than `-1` (corresponding to `\mp 1` in the combined matrix, consistent with the paper's own stated eigenvalue `+1` and eigenvector `(-u \cdot x, x)^T` at `e²`).
- **Counterexample in Lean**: [`ex62_linearization_e2_erratum`](Papers/arxiv_2212_05308/ExamplePlanar.lean#L595-L613) proves that for the true Jacobian `J₂ = Matrix.of ![![2, u0], ![0, 1]]` at `e²`, one has `J₂ 1 1 ≠ -1`, `J₂.charpoly ≠ (X - C 2) * (X - C (-1))`, `-1` is not an eigenvalue of `J₂`, and for every `x ≠ 0`, `J₂.mulVec ![-u0 * x, x] ≠ (-1) • ![-u0 * x, x]`.
- **Repaired theorem**: [`ex62_sphere_linearizations`](Papers/arxiv_2212_05308/ExamplePlanar.lean#L539-L591) proves the exact `HasFDerivAt` linearizations `J₁ = Matrix.of ![![-2, u0], ![0, -1]]` at `e¹` and `J₂ = Matrix.of ![![2, u0], ![0, 1]]` at `e²` together with their eigenvalues and eigenvectors.

### Minor Notational Slips (No Statement Impact)

- In the proof of Theorem 7.2 (`main.tex:2180`), "By the hyperbolicity assumption (ii)" refers to assumption (iii) of Theorem 7.2, and `main.tex:2175, 2177` write `\varphi` for the quasi-affine trajectory `\psi`. The formalization follows the intended assumption (iii) and `\psi` in [`exists_periodic_hyperbolic_near_interior`](Papers/arxiv_2212_05308/QuasiAffine.lean#L589-L696).
