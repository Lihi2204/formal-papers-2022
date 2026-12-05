# Formalization of *The Herglotz variational principle for dissipative field theories* (`arXiv:2211.17058v1`)

Lean 4 (`v4.36.0`, module system) formalization of Jordi Gaset, Manuel Lainz, Arnau Mas, and Xavier Rivas, *The Herglotz variational principle for dissipative field theories* (`arXiv:2211.17058v1`, DOI `10.1142/S2972458924500060`). Every compiled definition, lemma, theorem, corollary, and Section 5 example of the paper is formalized inside `namespace Papers.arxiv_2211_17058` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with verified counterexamples and repairs for the compiled source discrepancies documented in `## Formalization Notes`.

## Formalization Notes

The notes below record compiled mathematical discrepancies and typographical slips identified during the Lean 4 formalization of Jordi Gaset, Manuel Lainz, Arnau Mas, and Xavier Rivas, *The Herglotz variational principle for dissipative field theories* (`arXiv:2211.17058v1`, DOI `10.1142/S2972458924500060`). Each substantive discrepancy is paired with a formal counterexample and amended formulation proved under standard Lean axioms in `Papers.arxiv_2211_17058`.

### Substantive Mathematical Discrepancies (Repaired)

#### 1. Missing global action-Lipschitz hypothesis for the Cauchy problem (`§2.1`, `main.tex:291-298`)

- **Compiled claim**: In Section 2.1 (Eq. (5), `main.tex:291-298`, `arXiv:2211.17058v1`), the paper defines `𝒵_{z₀} : Ω(q₀, q₁) → C^∞([0, 1] → ℝ)` as the unique solution to `dζ/dt = L(c, ċ, ζ)`, `ζ(0) = z₀`, stating that *"This map is well-defined because the Cauchy problem (5) always has a unique solution."*
- **Issue**: Under the standing smoothness assumption `L ∈ C^∞(TQ × ℝ)` alone, solutions need not exist on all of `[0, 1]` due to finite-time blow-up.
- **Formal counterexample**: `Papers.arxiv_2211_17058.riccati_blowup_counterexample` ([`MechanicsImplicit.lean`](Papers/arxiv_2211_17058/MechanicsImplicit.lean)) constructs the smooth Lagrangian `L(p, z) := z²` on the compact, connected, second-countable smooth manifold `Q = AddCircle (2 * Real.pi)` with constant curve `c(t) = 0` and initial action `z₀ = 2`, and proves that no continuous solution `ζ` exists on `[0, 1]` (since `ζ(t) = 2 / (1 - 2t)` blows up at `t = 1/2`).
- **Formal repair**: Adding the uniform action-Lipschitz hypothesis `LocallyUniformlyLipschitzInAction` ([`MechanicsDefs.lean`](Papers/arxiv_2211_17058/MechanicsDefs.lean)) guarantees global existence, uniqueness, and `C^∞` regularity of `herglotzActionODE` on `[0, 1]` and yields Theorem 2.1 (`herglotz_principle_implicit`), demonstrated non-vacuously on `AddCircle (2 * Real.pi)` in `exists_addCircle_herglotz_witness`.

#### 2. Endpoint-increment action collapse under Chetaev admissibility (`§2.3`, `main.tex:478-497`)

- **Compiled claim**: Definition 2.4 (`main.tex:478-480`, `arXiv:2211.17058v1`) tests `T_{c̃} 𝒜(δc) = 0` over variations satisfying `dϕ_L(ℐ(δc)) = 0`, where `𝒜(c, ζ) = ζ(1) - ζ(0)` was defined in Section 2.2 (`main.tex:387-390`), and Theorem 2.5 (`main.tex:488-497`) asserts equivalence with Herglotz's equations.
- **Issue**: Along any extended variation `(C, Z)` with fixed spatial endpoints `C(s, 1) = c(1)`, we have `δc(1) = 0`, and Chetaev admissibility `δz = (∂L / ∂q̇)(δc)` (`main.tex:484`) forces `δz(1) = 0`. Since `Z(s, 0) = z₀` is fixed, `(d/ds)|_{s=0} (Z(s, 1) - Z(s, 0)) = δz(1) = 0` holds identically for **every** constrained curve, whether or not it solves Herglotz's equations.
- **Formal counterexample**:
  - `Papers.arxiv_2211_17058.extendedActionFunctional_deriv_eq_zero_of_chetaev` ([`MechanicsNonholonomic.lean`](Papers/arxiv_2211_17058/MechanicsNonholonomic.lean)) proves `deriv (fun s ↦ Z s 1 - Z s 0) 0 = 0` for every Chetaev-admissible extended variation.
  - `Papers.arxiv_2211_17058.unrepaired_nonholonomic_action_collapse` exhibits an explicit smooth damped kinetic Lagrangian `L(v, z) = (1/2) ‖v‖² - z` and constant-speed path `(c(t), ζ(t)) = (↑t, 1/2)` on `AddCircle (2 * Real.pi)` that satisfies `ζ'(t) = L(c, ċ, ζ)` and fails Herglotz's equations, yet has zero derivative of `Z s 1 - Z s 0` along all Chetaev-admissible variations.
- **Formal repair**: Varying the Lagrangian integral functional `lagrangianIntegralAction` (`∫₀¹ L(C s t, Ċ s t, Z s t) dt`) along Chetaev-admissible variations preserves `IsNonholonomicHerglotzMech` and proves Theorem 2.5 (`herglotz_principle_nonholonomic`, `herglotz_principle_nonholonomic_ode`).

#### 3. Unguarded first-order vakonomic definition and abnormal multiplier `λ ≡ 1` (`§3.3`, `main.tex:737-777`)

- **Compiled claim**: Definition 3.3 (`main.tex:737-743`, `arXiv:2211.17058v1`), Corollary 3.4 (`main.tex:756-762`), and Theorem 3.5 (`main.tex:766-777`) characterize critical sections via variations satisfying `ℒ_{ξ¹} Φ = 0` (respectively unconstrained variations of `𝒜_λ` with `λ ∈ C^∞(M)`).
- **Issue**: Because interior variations `ξ` vanish on `∂D` in both the `u` and `z` directions, `ℒ_{ξ¹} Φ = 0` forces `ℒ_{ξ¹} L = ∂_μ ξ^μ_z`, whose integral over `D` vanishes identically by the divergence theorem for **every** constrained section `ρ ∈ Ω`. Correspondingly, the abnormal multiplier `λ ≡ 1` makes `L_λ = z^μ_μ` a null divergence (`main.tex:747`), so `T_ρ 𝒜_1(ξ) = 0` for every `ξ`. Theorem 3.5's proof already divides by `1 - λ` at `main.tex:801`.
- **Formal counterexamples**:
  - `Papers.arxiv_2211_17058.isUnguardedVakonomicField_of_constrained`, `isMultiplierStationary1_const_one`, and `isUnguardedVakonomicField_iff_exists_multiplier` ([`FieldsVakonomic.lean`](Papers/arxiv_2211_17058/FieldsVakonomic.lean)) establish the unconditional collapse of literal Definition 3.3 and unguarded Corollary 3.4.
  - `Papers.arxiv_2211_17058.unguarded_vakonomic_field_collapse_counterexample` constructs an explicit smooth Lagrangian and constrained section on `Metric.ball 0 1 ⊆ Fin 2 → ℝ` satisfying literal Definition 3.3 and `IsMultiplierStationary1` (via `λ ≡ 1`) while failing both the Herglotz field equations and closed action dependence.
- **Formal repair**: Adding the normality guard `∃ x ∈ D, λ x ≠ 1` in `IsVakonomicHerglotzField` (propagating to `∀ x ∈ D, λ x ≠ 1` on connected domains via `lam_ne_one_of_isConnected`) proves Corollary 3.4 (`cor_vakonomic_iff_nowhere_abnormal_multiplier`) and Theorem 3.5 (`herglotz_principle_fields_vakonomic`) on open star-convex domains (matching `main.tex:735`). Topological sharpness of star-convexity / simple connectedness is verified on a planar annulus in `not_exists_normal_multiplier_annulus`.

#### 4. Unguarded higher-order vakonomic definition and abnormal multiplier `λ ≡ 1` (`§4`, `main.tex:900-925`)

- **Compiled claim**: Definition 4.3 (`main.tex:900-906`, `arXiv:2211.17058v1`) and Corollary 4.4 (`main.tex:919-925`) repeat the first-order vakonomic and multiplier statements at order `r` without excluding `λ ≡ 1`.
- **Issue**: By the same divergence-theorem mechanism as in Section 3.3, literal Definition 4.3 (`IsUnguardedHigherOrderVakonomicField`) and unguarded `𝒜_λ` stationarity (`λ ≡ 1`) hold unconditionally for every constrained smooth section `ρ ∈ Ω`.
- **Formal verification**: `Papers.arxiv_2211_17058.isUnguardedHigherOrderVakonomicField_of_constrained`, `isMultiplierStationaryHO_const_one`, and `isUnguardedHigherOrderVakonomicField_iff_exists_multiplier` ([`FieldsHigherOrder.lean`](Papers/arxiv_2211_17058/FieldsHigherOrder.lean)).
- **Formal repair**: `IsHigherOrderVakonomicField` requires `∃ x ∈ D, λ x ≠ 1`, yielding Corollary 4.4 (`cor_higherOrder_vakonomic_iff_nowhere_abnormal`) and Theorem 4.5 (`herglotz_principle_fields_higherOrder`).

#### 5. Intermediate equality in the higher-order multiplier conjugation (`§4`, `main.tex:987`)

- **Compiled claim**: In the proof of Theorem 4.5 (`main.tex:987`, `arXiv:2211.17058v1`), the paper writes `D_μ((1 - λ) F) = -D_μ(λ F) = -λ D^ℒ_μ F`.
- **Issue**: The first equality `D_μ((1 - λ) F) = -D_μ(λ F)` fails whenever `D_μ F ≠ 0`, since `D_μ((1 - λ) F) = D_μ F - D_μ(λ F)`. The multiplier PDE `main.tex:976` instead gives `D_μ((1 - λ) F) = (1 - λ) D^ℒ_μ F` (which cancels the `(1 - λ)` factor left on the first term, rather than `-λ`).
- **Formal counterexample and repair**: `Papers.arxiv_2211_17058.not_totalDeriv_one_sub_mul_eq_neg_mul` ([`FieldsHigherOrder.lean`](Papers/arxiv_2211_17058/FieldsHigherOrder.lean)) exhibits `λ ≡ 1/2` and `G(x) = x₀` violating `D_μ((1 - λ) F) = -D_μ(λ F)`. The true single-step and iterated identities `dirDeriv_one_sub_lam_smul_at` and `multiPartial_one_sub_lam_smul` ([`FieldsHigherOrderOps.lean`](Papers/arxiv_2211_17058/FieldsHigherOrderOps.lean)) yield the proof of Theorem 4.5.

#### 6. Dissipative KdV product-rule placement in displayed eq. (47) (`§5.3`, `main.tex:1099-1102`)

- **Compiled claim**: In Section 5.3 (`main.tex:1099-1102`, `arXiv:2211.17058v1`), the paper displays the dissipative KdV Herglotz equation as
  `∂_t ∂_x u + (1/2)(γ_x ∂_t u + γ_t ∂_x u) + 6 ∂_x u ∂_x² u + 3 γ_x (∂_x u)² + ∂_x⁴ u + (2 γ_x + ∂_x γ_x) ∂_x³ u + γ_x² ∂_x² u = 0`.
- **Issue**: In Theorem 4.5 (`(-1)² (D^ℒ_x)² (∂L/∂u_{xx}) = (∂_x - γ_x)² (-u_{xx})`), the spatial derivative `∂_x γ_x` from differentiating `γ_x ∂_x² u` multiplies `∂_x² u` rather than `∂_x³ u`. Thus the exact coefficient of `∂_x³ u` is `2 γ_x`, and the exact coefficient of `∂_x² u` is `∂_x γ_x + γ_x²` (`+ 2 γ_x ∂_x³ u + (∂_x γ_x + γ_x²) ∂_x² u`).
- **Formal counterexample and characterization**:
  - `Papers.arxiv_2211_17058.kdv_eq47_discrepancy_counterexample` ([`ExamplesKdV.lean`](Papers/arxiv_2211_17058/ExamplesKdV.lean)) constructs a smooth closed-action coupling `γ` agreeing with `(0, 1/x)` on `Metric.ball ![0, 2] 1` and an explicit section `u(t, x) = (4/3) x⁻¹`, `ζ(t, x) = (-(160/27) t x⁻⁶, 0)` satisfying the second-order constraint, closed action dependence, and the exact higher-order Herglotz field equation `IsHigherOrderHerglotzFieldSolution`, whereas displayed eq. (47) (`kdvDisplayedEq47`) evaluates at `(0, 2)` to `5/24 ≠ 0`.
  - `dissipativeKdvL_herglotz_iff`, `dissipativeKdvL_vakonomic_iff`, and `dissipativeKdvL_herglotz_iff_eq47_of_deriv_zero` give the exact PDE and show that displayed eq. (47) coincides with it if and only if `∂_x γ_x = 0` on `D`.

### Minor Typographical Display Notes

- **Introduction mechanics Herglotz sign (`main.tex:276`, `arXiv:2211.17058v1`)**: The introductory display writes `∂L/∂q^i - (d/dt)(∂L/∂q̇^i) = (∂L/∂q̇^i)(∂L/∂z)`, which reverses the sign of the left-hand side relative to Theorems 2.1, 2.2, and 2.5 (`main.tex:315, 412-414, 492-493`, formalized in `IsHerglotzSolution`).
- **Introduction field Herglotz RHS subscript (`main.tex:556`, Eq. (20), `arXiv:2211.17058v1`)**: The right-hand side of Eq. (20) prints `(∂L/∂u^a)(∂L/∂z^μ)` with a missing subscript `μ` on the first factor, whereas Theorem 3.2 (`main.tex:701`, formalized in `IsFirstOrderHerglotzFieldSolution`) has `(∂L/∂u^a_μ)(∂L/∂z^μ)`.
- **Multiplier `z`-equation free index (`main.tex:795`, `main.tex:976`, `arXiv:2211.17058v1`)**: Both displays print `(1 - λ) ∂L/∂z^ν - ∂λ/∂x^μ = 0` with `μ` in place of `ν` on `∂λ/∂x^ν` (formalized correctly with matching index `ν` in `isMultiplierStationary1_iff_eulerLagrange` and `isMultiplierStationaryHO_iff_eulerLagrange`).
- **KdV second-jet coordinate names (`main.tex:1081`, `arXiv:2211.17058v1`)**: The coordinate tuple prints `u_{xx}, u_{xy}, u_{yy}` instead of `u_{tt}, u_{tx}, u_{xx}` for the second derivatives in `(t, x)` (formalized with the `(t, x)` multi-indices `idxTT`, `idxTX`, `idxXX` in `ExamplesKdV.lean`).

## Source & Attribution

- **Title**: *The Herglotz variational principle for dissipative field theories*
- **Author(s)**: Jordi Gaset, Manuel Lainz, Arnau Mas, Xavier Rivas
- **Copyright**: Copyright © 2022 Jordi Gaset, Manuel Lainz, Arnau Mas, Xavier Rivas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.17058v1 (`arXiv:2211.17058v1`); DOI: https://doi.org/10.1142/S2972458924500060; Published (math-ph, DOI 10.1142/S2972458924500060)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**:
  - Section 2 (`§2`) mechanics results (`MechanicsDefs.lean`–`MechanicsNonholonomic.lean`) are formalized on arbitrary smooth boundaryless real manifolds `Q` (`[ChartedSpace HQ Q] [IsManifold IQ ∞ Q] [IQ.Boundaryless]`) without assuming finite dimensionality.
  - Section 3 (`§3`) and Section 4 (`§4`) field-theory results (`FieldFirstOrderDefs.lean`–`FieldsHigherOrder.lean`) are formalized on open spacetime domains `D ⊆ Fin m → ℝ` (open star-convex `D` for the vakonomic characterizations Theorems 3.5 and 4.5 via the Poincaré lemma) with arbitrary Banach-space field fibers `U` (`[NormedAddCommGroup U] [NormedSpace ℝ U]`).
  - Reusable infinite-dimensional Lagrange multiplier theory on real Banach spaces, `C¹` Banach manifolds, regular embedded submanifolds, and real Hilbert spaces is factored into `PaperLib/Analysis/Variational/BanachLagrangeMultipliers.lean`.
- **Source repairs & counterexamples**: Compiled discrepancies in `main.tex` (global ODE well-posedness in `§2.1`, Chetaev endpoint-increment collapse in `§2.3`, unguarded abnormal multiplier `λ ≡ 1` collapse in `§§3.3, 4`, the intermediate equality in `main.tex:987`, and the KdV product-rule placement in `§5.3` eq. (47)) are formally witnessed by standard-Lean-axiom counterexamples and proved in amended form; see `## Formalization Notes`.

## Module Map

### Shared Library Foundation

- [`PaperLib/Analysis/Variational/BanachLagrangeMultipliers.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Variational/BanachLagrangeMultipliers.lean): Infinite-dimensional Lagrange multiplier theorem on real Banach spaces, `C¹` Banach manifolds, regular submanifolds, and real Hilbert spaces (`ContinuousLinearMap.exists_dual_comp_add_eq_zero_of_surjective`, `Variational.mfderiv_add_dual_comp_eq_zero_iff_of_surjective`, `Variational.mfderiv_add_inner_eq_zero_iff_of_surjective`, plus `lp` non-vacuity and singularity witnesses).

### Paper Root Umbrella

- [`Papers/arxiv_2211_17058.lean`](Papers/arxiv_2211_17058/): Root umbrella re-exporting all 14 paper modules in `Papers.arxiv_2211_17058`.

### Mechanics (`§2`)

- [`Papers/arxiv_2211_17058/MechanicsDefs.lean`](Papers/arxiv_2211_17058/MechanicsDefs.lean): Velocity lifts `tangentLift`, `FixedEndpointCurve`, `IsFixedEndpointVariation`, chart-covariant Herglotz equations `IsHerglotzSolution`, Cauchy action operator `herglotzActionODE` (via `ODE.nonautFlow`), `contactActionFunctional`, `LocallyUniformlyLipschitzInAction`, `ExtendedFixedCurve`, `constraintPhiL`, `ConstrainedHerglotzPaths`, `IsCriticalVakonomicAction`, `verticalEndomorphism`, `chetaevAdmissible`, `lagrangianIntegralAction`, and `IsNonholonomicHerglotzMech`.
- [`Papers/arxiv_2211_17058/MechanicsVariation.lean`](Papers/arxiv_2211_17058/MechanicsVariation.lean): Smoothness of the Herglotz action trajectory (`contDiffOn_herglotzActionODE`), exponential integrating factor `herglotzIntegratingFactor`, linearized variation ODE `herglotzVariationODE`, Grönwall parametric differentiation `hasDerivAt_herglotzActionODE_variation`, and contact action variation `deriv_contactActionFunctional_eq`.
- [`Papers/arxiv_2211_17058/MechanicsImplicit.lean`](Papers/arxiv_2211_17058/MechanicsImplicit.lean): Chart covariance (`herglotzEulerLagrangeChart_eq_comp`), subinterval integration by parts, **Theorem 2.1** (`herglotz_principle_implicit`), non-vacuity witness `exists_addCircle_herglotz_witness`, and Riccati blow-up counterexample `riccati_blowup_counterexample`.
- [`Papers/arxiv_2211_17058/MechanicsFirstVariation.lean`](Papers/arxiv_2211_17058/MechanicsFirstVariation.lean): Path-space equivalence `implicitToVakonomicEquiv`, criticality equivalence `isCriticalVakonomicAction_iff_isCriticalContactAction`, **Theorem 2.3** (`lagrange_multiplier_banach`, `lagrange_multiplier_banach_ker`), Hilbert `L²([0, 1])` Riesz duality `riesz_l2_unit_interval`, weighted first-variation formula `first_variation_weighted_lagrangian`, Chetaev variation formula `deriv_lagrangianIntegralAction_of_chetaev`, and `exists_smooth_action_extension`.
- [`Papers/arxiv_2211_17058/MechanicsConstrained.lean`](Papers/arxiv_2211_17058/MechanicsConstrained.lean): Augmented mechanics Lagrangian `augmentedMechanicsL`, multiplier Euler–Lagrange equivalence `isMultiplierStationaryMech_iff_eulerLagrange`, explicit multiplier `herglotzMultiplier`, and **Theorem 2.2** (`herglotz_principle_vakonomic`, `herglotz_principle_vakonomic_ode`).
- [`Papers/arxiv_2211_17058/MechanicsNonholonomic.lean`](Papers/arxiv_2211_17058/MechanicsNonholonomic.lean): Vertical endomorphism Chetaev formula `verticalEndomorphism_chetaev_formula`, **Theorem 2.5** (`herglotz_principle_nonholonomic`, `herglotz_principle_nonholonomic_ode`), `AddCircle` witness `exists_addCircle_nonholonomic_witness`, and endpoint-increment collapse counterexample (`extendedActionFunctional_deriv_eq_zero_of_chetaev`, `unrepaired_nonholonomic_action_collapse`).

### First-Order Field Theories (`§3`)

- [`Papers/arxiv_2211_17058/FieldFirstOrderDefs.lean`](Papers/arxiv_2211_17058/FieldFirstOrderDefs.lean): Volume form `spacetimeVolumeForm`, contracted basis `(m - 1)`-forms `contractedVolumeForm`, `canonicalDiffActionForm` (`dα`), `FirstOrderJet`, `constraintPhi1`, `ConstrainedFieldSections1`, vertical-lift contraction `constraintForce1`, `IsNonholonomicHerglotzField`, `IsFirstOrderHerglotzFieldSolution`, `augmentedLagrangian1`, `IsUnguardedVakonomicField`, `IsVakonomicHerglotzField`, `HasClosedActionDependenceAlong1`, and `dissipationFormPullback1`.
- [`Papers/arxiv_2211_17058/FieldsFirstOrder.lean`](Papers/arxiv_2211_17058/FieldsFirstOrder.lean): Coordinate formula `constraintForce1_eq`, divergence-theorem and compact-support integration by parts (`setIntegral_actionDiv_eq_zero`, `setIntegral_clm_dirDeriv_eq_neg`), fundamental lemma `eqOn_zero_of_setIntegral_smul_eq_zero`, and **Theorem 3.2** (`herglotz_principle_fields_nonholonomic`).
- [`Papers/arxiv_2211_17058/FieldsVakonomic.lean`](Papers/arxiv_2211_17058/FieldsVakonomic.lean): Unguarded collapse & `λ ≡ 1` stationarity (`isUnguardedVakonomicField_of_constrained`, `isMultiplierStationary1_const_one`, `unguarded_vakonomic_field_collapse_counterexample`), multiplier Euler–Lagrange characterization `isMultiplierStationary1_iff_eulerLagrange`, **Corollary 3.4** (`cor_vakonomic_iff_nowhere_abnormal_multiplier`), **Theorem 3.5** (`herglotz_principle_fields_vakonomic`), closed action 1-form characterization `extDeriv_dissipationFormPullback1_eq_zero_iff`, equivalence `vakonomic_iff_nonholonomic_of_closedActionDependence`, constrained `ζ`-variations (`fieldAction1_deriv_zeta_eq_zero_of_constrained`, `action_variation_zeta_eq_zero_of_closedActionDependence`), and annulus topological sharpness `not_exists_normal_multiplier_annulus`.

### Higher-Order Field Theories (`§4`)

- [`Papers/arxiv_2211_17058/FieldHigherOrderDefs.lean`](Papers/arxiv_2211_17058/FieldHigherOrderDefs.lean): Bounded multi-indices `JetMultiIndex`, jet spaces `JetSpace`, prolongation `jetProlong`, total derivative `totalDeriv`, Herglotz operators `herglotzOp` / `iteratedHerglotzOp` / `herglotzSectionOp`, `HasClosedActionDependenceHO`, `HasClosedActionDependenceAlongHO`, `IsUnguardedHigherOrderVakonomicField`, `IsHigherOrderVakonomicField`, and `IsHigherOrderHerglotzFieldSolution`.
- [`Papers/arxiv_2211_17058/FieldsHigherOrderOps.lean`](Papers/arxiv_2211_17058/FieldsHigherOrderOps.lean): `Manifold.HasSameJetAt` bridge `jetProlong_u_eq_of_hasSameJetAt`, total derivative pullback `totalDeriv_jetProlong` and commutativity `totalDeriv_comm`, Herglotz commutator `herglotzOp_comm_sub`, **Lemma 4.2** (`herglotzOp_comm_iff_closedActionDependence`, `herglotzSectionOp_comm_iff`), prolongation identity `iteratedHerglotzOp_jetProlong`, and multiplier conjugation `multiPartial_one_sub_lam_smul`.
- [`Papers/arxiv_2211_17058/FieldsHigherOrder.lean`](Papers/arxiv_2211_17058/FieldsHigherOrder.lean): Higher-order integration by parts `setIntegral_clm_multiPartial_eq`, clarification `not_totalDeriv_one_sub_mul_eq_neg_mul` of `main.tex:987`, unguarded collapse (`isUnguardedHigherOrderVakonomicField_of_constrained`, `isMultiplierStationaryHO_const_one`), **Corollary 4.4** (`cor_higherOrder_vakonomic_iff_nowhere_abnormal`), and **Theorem 4.5** (`herglotz_principle_fields_higherOrder_sectionOp`, `herglotz_principle_fields_higherOrder`).

### Examples & Counterexamples (`§5`)

- [`Papers/arxiv_2211_17058/Examples.lean`](Papers/arxiv_2211_17058/Examples.lean): **Section 5.1** damped vibrating string (`stringUndampedL`, `dampedStringL`, `dampedStringL_closedActionDependence`, `dampedStringL_herglotz_iff`, `dampedStringL_vakonomic_iff_nonholonomic`, `dampedStringL_witness`) and **Section 5.2** non-equivalence of non-holonomic and vakonomic principles (`nonEquivExampleL`, `nonEquivExampleSection`, `nonEquivExample_main`, `nonEquivExample_ball`).
- [`Papers/arxiv_2211_17058/ExamplesKdV.lean`](Papers/arxiv_2211_17058/ExamplesKdV.lean): **Section 5.3** dissipative Korteweg–De Vries equation (`kdvUndampedL`, `dissipativeKdvL`, `dissipativeKdvL_closedActionDependence_iff`, `dissipativeKdvL_herglotz_iff`, `dissipativeKdvL_vakonomic_iff`, `dissipativeKdvL_herglotz_iff_eq47_of_deriv_zero`, `dissipativeKdvL_constant_damping_witness`, and eq. (47) discrepancy counterexample `kdv_eq47_discrepancy_counterexample`).

## Source-to-Lean Correspondence

| Paper Item | Source Location | Primary Lean Declarations |
| --- | --- | --- |
| Contact ODE & action `𝒜_{z₀}` | `§2.1`, Eqs. (4)–(6) | `herglotzActionODE`, `contactActionFunctional`, `riccati_blowup_counterexample` |
| **Theorem 2.1** (Implicit Herglotz) | `§2.1`, Theorem 2.1 | `herglotz_principle_implicit`, `exists_addCircle_herglotz_witness` |
| **Theorem 2.2** (Vakonomic mechanics) | `§2.2`, Theorem 2.2 | `herglotz_principle_vakonomic`, `herglotz_principle_vakonomic_ode` |
| **Theorem 2.3** (Banach multipliers) | `§2.2`, Theorem 2.3 | `Variational.mfderiv_add_dual_comp_eq_zero_iff_of_surjective`, `lagrange_multiplier_banach`, `riesz_l2_unit_interval` |
| **Definition 2.4** & **Theorem 2.5** (Non-holonomic) | `§2.3`, Definition 2.4 & Theorem 2.5 | `IsNonholonomicHerglotzMech`, `herglotz_principle_nonholonomic`, `unrepaired_nonholonomic_action_collapse` |
| Canonical differential action form | `§3.1`, `main.tex:592-615` | `spacetimeVolumeForm`, `contractedVolumeForm`, `canonicalDiffActionForm`, `canonicalDiffActionForm_actionDensityForm` |
| **Definition 3.1** & **Theorem 3.2** (Non-holonomic fields) | `§3.2`, Definition 3.1 & Theorem 3.2 | `IsNonholonomicHerglotzField`, `IsFirstOrderHerglotzFieldSolution`, `herglotz_principle_fields_nonholonomic` |
| **Definition 3.3**, **Corollary 3.4**, **Theorem 3.5** (Vakonomic fields) | `§3.3`, Definition 3.3, Corollary 3.4 & Theorem 3.5 | `IsVakonomicHerglotzField`, `cor_vakonomic_iff_nowhere_abnormal_multiplier`, `herglotz_principle_fields_vakonomic`, `unguarded_vakonomic_field_collapse_counterexample` |
| **Definition 3.6** & closed action equivalence | `§3.4`, Definition 3.6 | `HasClosedActionDependenceAlong1`, `dissipationFormPullback1`, `extDeriv_dissipationFormPullback1_eq_zero_iff`, `vakonomic_iff_nonholonomic_of_closedActionDependence`, `not_exists_normal_multiplier_annulus` |
| **Definition 4.1** & **Lemma 4.2** (Higher-order Herglotz operator) | `§4`, `main.tex:866-882` | `herglotzOp`, `herglotzOp_comm_sub`, `herglotzOp_comm_iff_closedActionDependence` |
| **Definition 4.3**, **Corollary 4.4**, **Theorem 4.5** | `§4`, Definition 4.3, Corollary 4.4 & Theorem 4.5 | `IsHigherOrderVakonomicField`, `cor_higherOrder_vakonomic_iff_nowhere_abnormal`, `herglotz_principle_fields_higherOrder` |
| **Section 5.1** (Damped vibrating string) | `§5.1`, `main.tex:1000-1026` | `stringUndampedL`, `dampedStringL`, `dampedStringL_herglotz_iff`, `dampedStringL_vakonomic_iff_nonholonomic`, `dampedStringL_witness` |
| **Section 5.2** (Non-equivalence example) | `§5.2`, `main.tex:1028-1044` | `nonEquivExampleL`, `nonEquivExampleSection`, `nonEquivExample_main`, `nonEquivExample_ball` |
| **Section 5.3** (Dissipative KdV) | `§5.3`, `main.tex:1077-1108` | `kdvUndampedL`, `dissipativeKdvL`, `dissipativeKdvL_herglotz_iff`, `dissipativeKdvL_vakonomic_iff`, `kdv_eq47_discrepancy_counterexample` |
