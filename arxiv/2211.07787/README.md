# Formalization of `arXiv:2211.07787v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Richard Friedberg's translation and commentary on Olinde Rodrigues's 1840
memoir *"Des lois géométriques qui régissent les déplacements d'un système solide dans l'espace,
et de la variation des coordonnées provenant de ces déplacements considérés indépendamment des
causes qui peuvent les produire"* (`arXiv:2211.07787v1`).

## Formalization Notes

The notes below record statement discrepancies and typographical slips identified in the compiled
source `RF.tex` (`arXiv:2211.07787v1`, Richard Friedberg's
translation and commentary on Olinde Rodrigues's 1840 memoir) during formalization in Lean 4.
Every item below is accompanied by a compiling counterexample on canonical Euclidean and `SO(3)`
carriers in `Papers/arxiv_2211_07787/Errata.lean` and, where applicable, the corresponding
amended theorem proved under standard Lean axioms.

### 1. Section 8 Commentary (`RF.tex`, lines 787–793): Reversing Order of Three or More Rotations

- **Source text (`arXiv:2211.07787v1`)**: The translator commentary remarks that "the resultant
  amplitude will be unaltered if the order is completely inverted, as from 1234 to 4321, no matter
  how long the succession is", and concludes that the amplitude cannot be altered by any
  permutation of fewer than 4 rotations.
- **Note**: In `SO(3)`, trace (hence rotation amplitude) is invariant under cyclic
  permutations (`trace_cyclic_invariant`) and under complete reversal *combined with inverting
  every rotation* (`tr (R_n⁻¹ ... R_1⁻¹) = tr ((R_1 ... R_n)ᵀ) = tr (R_1 ... R_n)`,
  `trace_reverse_inv_invariant`), as well as under swapping two rotations. Without inverting the
  individual angles, reversing three rotations can change both the trace and the amplitude.
- **Counterexample (`Errata.lean`)**: `erratum_sec8_reverse_order_changes_amplitude` uses
  quarter-turns `R₁ = rotMatX (π/2)`, `R₂ = rotMatY (π/2)`, `R₃ = rotMatZ (π/2)` in `SO(3)`,
  showing `tr (R₁ R₂ R₃) = -1` (eigenangle `π`) while `tr (R₃ R₂ R₁) = 1` (eigenangle `π/2`).
- **Formalized valid statements (`RotationComposition.lean`)**: `trace_cyclic_invariant`,
  `trace_reverse_inv_invariant`, and `composition_reverse_order_reflects_axis`.

### 2. Section 12 Commentary (`RF.tex`, lines 1130–1133): Origin Dependence of Relative Translation

- **Source text (`arXiv:2211.07787v1`)**: The commentary asks whether the composite translation
  obtained by transporting a sequence of rotation axes to a chosen origin `p` is independent of
  `p`, and answers yes.
- **Note**: While the *absolute* translation along the central axis (the projection of any
  point's displacement onto the resultant axis direction) is independent of `p`, the *relative*
  translation vector `f(p) - p` accompanying the transported rotation through `p` depends on `p`
  whenever the resultant rotation is nontrivial.
- **Counterexample (`Errata.lean`)**: `erratum_sec12_relative_translation_depends_on_origin` takes
  a quarter-turn about the `z`-axis through `0`: the relative translation at `p = 0` is `0`,
  whereas at `p = (1, 0, 0)` it is `(-1, 1, 0) ≠ 0`.
- **Formalized valid statements (`GeometricFoundations.lean`, `RotationComposition.lean`)**:
  `fundamental_theorem_decomp_at_origin`, `displacement_inner_axis_const`, and
  `comp_list_axisRotation_decomp`.

### 3. Section 18.1, `\eqref{Deldelq}` (`RF.tex`, line 2088): Multiplication vs. Division by `1 + q² / 4`

- **Source text (`arXiv:2211.07787v1`)**: Equation `\eqref{Deldelq}` prints
  `Δ = δ + [q × r + (1/2)(q (q · r) - q² r)](1 + (1/4) q²)`, multiplying by `(1 + (1/4) q²)`
  rather than dividing by it (as immediately follows from `\eqref{intermedtanhalf}` on line 2083).
- **Note**: The factor `(1 + (1/4) q²)` belongs in the denominator, matching the rational
  transformation matrix `(M)` in Section 18.2.
- **Counterexample (`Errata.lean`)**: `erratum_sec18_deldelq_missing_division` evaluates
  `q = (0, 0, 2)` and `r = (1, 0, 0)`, where `rodriguesRationalMatrix q *ᵥ r - r = (-1, 1, 0)`
  agrees with division by `1 + q² / 4 = 2`, whereas multiplication yields `(-4, 4, 0)`.
- **Amended theorem (`AnalyticFormulas.lean`)**: `displacement_rational_formula`.

### 4. Section 19, `\eqref{Delqq}`, `\eqref{Ddef}`, `\eqref{sTH/2}` (`RF.tex`, lines 2432, 2478, 2511)

Three typographical slips occur in the intermediate formulas of Section 19 (while the surrounding
equations `\eqref{bvec}`, `\eqref{sdef}`, `\eqref{Dsq}`, and `\eqref{Qstan}` use the exact forms):

1. **`\eqref{Delqq}` (line 2432)**: Drops the factor `1/2` before `(q'' × q') × ω` that appears in
   `\eqref{bvec}` (line 2425) and reappears in `\eqref{sdef}` (line 2445).
   - **Counterexample (`Errata.lean`)**: `erratum_sec19_delqq_missing_half` takes `q' = (2, 0, 0)`,
     `q'' = (0, 2, 0)`, and midpoint `ω = (0, 1, 0)`, giving true displacement `(2, 0, 2)` versus
     `(4, 0, 2)` without the `1/2`.
2. **`\eqref{Ddef}` (line 2478)**: Prints `D = 1 - (1/4) cos ν` instead of
   `D = 1 - (1/4)(q' · q'') = 1 - tan(θ'/2) tan(θ''/2) cos ν` (the latter is the expression squared
   in `\eqref{Dsq}`, line 2491).
   - **Counterexample (`Errata.lean`)**: `erratum_sec19_ddef_missing_tan_factors` evaluates coaxial
     quarter-turns `q' = q'' = (2, 0, 0)`, where `1 - (1/4)(q' · q'') = 0` whereas
     `1 - (1/4) cos ν = 3/4`.
3. **`\eqref{sTH/2}` (line 2511)**: Prints the self-cross product `\hat{q}'' × \hat{q}''` (which
   is identically zero) in place of `\hat{q}'' × \hat{q}'` (consistent with `\eqref{Qstan}`,
   line 2521; note also the transcription slip `\hat{q}''` in `\eqref{qgens}`, line 2516).
   - **Counterexample (`Errata.lean`)**: `erratum_sec19_sTH_self_cross_typo` evaluates orthogonal
     quarter-turns `u' = (1, 0, 0)`, `u'' = (0, 1, 0)`, showing that `\hat{q}'' × \hat{q}'`
     contributes `(0, 0, -1/2)` and yields squared norm `3/4 = sin²(Θ/2)`, whereas replacing it by
     `\hat{q}'' × \hat{q}''` drops this component and yields squared norm `1/2`.
- **Amended theorems (`AnalyticFormulas.lean`)**: `rodrigues_vec_composition`,
  `rodrigues_perfect_square_identity`, `euler_rodrigues_half_angle_composition`, and
  `euler_rodrigues_half_angle_composition_lh`.

### 5. Section 21, `\eqref{xyzGHL}` and Prose (`RF.tex`, lines 2809, 2814): Cross Term in `sin² H`

- **Source text (`arXiv:2211.07787v1`)**: The second line of `\eqref{xyzGHL}` and the following
  sentence print `sin² H = (1 - cos θ cos θ'' + sin(θ/2) sin(θ'/2) sin(θ''/2)) / (2 sin²(Θ/2))`
  with half-angles in the triple sine product.
- **Note**: Expanding the `(1, 1)` entry of the composite rotation matrix for three
  successive coordinate rotations gives the full-angle product `sin θ sin θ' sin θ''` in the
  numerator: `sin² H = (1 - cos θ cos θ'' + sin θ sin θ' sin θ'') / (2 sin²(Θ/2))` (with the sign
  matching the left-handed coordinate convention of Section 21).
- **Counterexample (`Errata.lean`)**: `erratum_sec21_xyzGHL_half_angle_sinH` evaluates
  `θ = θ' = θ'' = π/2`, where the composite rotation has `tr R = -1`, `sin²(Θ/2) = 1`, and
  `sin² H = (1 - R₁₁)/2 = 1`, matching the full-angle numerator `1`, whereas the half-angle sine
  product gives `(1 + (√2/2)³)/2 ≠ 1`.
- **Amended theorem (`AnalyticFormulas.lean`)**: `three_orthogonal_rotations_half_angle`.

### 6. Section 24, `\eqref{compinftes}` (`RF.tex`, lines 3021–3023): Direction-Cosine Indices

- **Source text (`arXiv:2211.07787v1`)**: The second and third lines of `\eqref{compinftes}` print
  `Σβ - T cos H + Θ Z cos L - Θ X cos L = 0` and `Σγ - T cos L + Θ X cos L - Θ Y cos G = 0`.
- **Note**: Expanding `Σδ - T U + W × (Θ U) = 0` in coordinates requires cyclic direction
  cosines: `Θ(Z cos G - X cos L)` in the `y`-equation and `Θ(X cos H - Y cos G)` in the
  `z`-equation.
- **Counterexample (`Errata.lean`)**: `erratum_sec24_compinftes_cosine_indices` takes a unit
  infinitesimal rotation about the `x`-axis through `(0, 0, 1)`, where the exact `y`-equation
  vanishes (`0`) while the printed expression with `Z cos L` evaluates to `-1 ≠ 0`.
- **Amended theorem (`InfinitesimalStatics.lean`)**: `infinitesimal_screw_composition`.

### 7. Section 26, `\eqref{TThetc0}` (`RF.tex`, lines 3151–3153): Repeated `cos h` Factor

- **Source text (`arXiv:2211.07787v1`)**: The three coordinate moment equations of `\eqref{TThetc0}`
  print `cos h` in every term (`Z cos h - Y cos h`, `X cos h - Z cos h`, `Y cos h - X cos h`).
- **Note**: Expanding the vector cross product `Σ θ (u × W)` requires cyclic components
  `Z cos h - Y cos l`, `X cos l - Z cos g`, and `Y cos g - X cos h`.
- **Counterexample (`Errata.lean`)**: `erratum_sec26_TThetc0_cosine_indices` takes a unit
  infinitesimal rotation about the `x`-axis through `(0, 1, 0)`, where `δ₂ = 1` matches
  `θ(Y cos g - X cos h)` while the printed `θ(Y cos h - X cos h)` gives `0 ≠ 1`.
- **Amended theorem (`InfinitesimalStatics.lean`)**: `parallel_rotations_center_of_gravity`.

### 8. Section 30 (`RF.tex`, lines 3479–3502): Midpoint Coplanarity Under Proper Half-Turns

- **Source text (`arXiv:2211.07787v1`)**: Section 30 asserts that for a proper rigid motion, the
  midpoints of the chords of four points can be coplanar (`μ(ω - ω₀) + ν(ω₁ - ω₀) + π(ω₂ - ω₀) = 0`
  with `(μ, ν, π) ≠ 0`) only when the four original points are themselves coplanar, and uses this
  to conclude that the first factor in `\eqref{xtetriglinmunupi}` cannot vanish without the second
  factor vanishing.
- **Note**: Any proper half-turn (`θ = π`, characterized algebraically by `1 + tr R = 0`),
  including a general screw motion with `θ = π`, is orientation-preserving yet maps every point's
  chord midpoint onto the 1-dimensional central axis line `{p₀ + s • u | s ∈ ℝ}` (`I + R = 2 u uᵀ`
  has rank 1), making any four midpoints collinear and hence coplanar even for a non-degenerate
  tetrahedron while the corresponding linear combination of displacements is nonzero. The claim
  holds cleanly once proper half-turns are excluded (`1 + tr R ≠ 0`, i.e. `I + R` invertible).
- **Counterexample (`Errata.lean`)**: `erratum_sec30_halfturn_coplanar_midpoints` applies a proper
  half-turn about the `z`-axis to the affinely independent unit tetrahedron
  `{0, e₁, e₂, e₃}`: all four midpoints lie on the `z`-axis, giving `0` for the midpoint
  combination with `(μ, ν, π) = (0, 1, 0)` while the `x`-displacement combination equals `-2 ≠ 0`.
- **Amended theorems (`AnalyticDeductions.lean`)**: `sec30_repaired_midpoint_coplanarity` and
  `sec29_algebraic_deduction_of_midpoint_formula` (stating the explicit non-half-turn hypothesis
  `1 + (linearToMatrix f.linearIsometryEquiv).trace ≠ 0`).

### 9. Section 31 Commentary (`RF.tex`, line 3620): Midpoint Difference vs. Initial Side Difference

- **Source text (`arXiv:2211.07787v1`)**: Restating the quadrilateral theorem of Section 31, the
  commentary writes that `(ω₁ - ω₂)` is orthogonal to `(Δ₁ - Δ₂)` "as well as to `r₁ - r₂`".
- **Note**: Equality of lengths `‖r₁' - r₂'‖ = ‖r₁ - r₂‖` is equivalent to
  `⟪ω₁ - ω₂, Δ₁ - Δ₂⟫ = 0`, which means that `r₁ - r₂` and `r₁' - r₂'` have *equal projections*
  onto `ω₁ - ω₂` (`⟪ω₁ - ω₂, r₁' - r₂'⟫ = ⟪ω₁ - ω₂, r₁ - r₂⟫`), not that either projection
  vanishes.
- **Counterexamples (`Errata.lean`)**: `erratum_sec31_midpoint_diff_not_orth_to_initial_diff`
  (identity motion, inner product `1 ≠ 0`) and
  `erratum_sec31_midpoint_diff_not_orth_rotation_witness` (nontrivial quarter-turn about the
  `z`-axis, inner product `1/2 ≠ 0`).
- **Formalized theorem (`AnalyticDeductions.lean`)**: `quadrilateral_equal_projection_theorem`.

## Source & Attribution

- **Title**: *Rodrigues, Olinde: "Des lois g\'{e}om\'{e}triques qui r\'{e}gissent les d\'{e}placements d'un syst\`{e}me solide...", translation and commentary*
- **Author(s)**: Richard Friedberg
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2211.07787 (`arXiv:2211.07787v1`); arXiv math.HO (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All 33 mathematical sections of `RF.tex`
  (`arXiv:2211.07787v1`, including Subsections 1.1, 2.1, 4.1, 10.1, 14.1, 16.1, 18.1, 18.2, and
  33.1; Section 34 is the Acknowledgment).
- **Discrepancies & Repairs**: Nine statement discrepancies and transcription slips identified in
  `arXiv:2211.07787v1` are documented in `## Formalization Notes`, each paired with a compiling
  Lean counterexample in `Papers/arxiv_2211_07787/Errata.lean` and the corresponding repaired
  theorem.
- **Orientation Convention**: The formalization uses the canonical right-handed active rotation
  `rotMatrix u θ = exp (θ • [u]×)` on `E3 := EuclideanSpace ℝ (Fin 3)`, yielding the midpoint law
  `Δ = Γ + q × ω` with `q = 2 tan(θ/2) u`. Rodrigues's original left-handed coordinate arrays
  (`Δ = Γ + ω × q`, corresponding to `θ ↦ -θ` / `q ↦ -q`) are explicitly bridged in
  `AnalyticFormulas.lean` (`displacement_left_handed_components`,
  `euler_rodrigues_half_angle_composition_lh`).

## Canonical Carriers

- `E3 := EuclideanSpace ℝ (Fin 3)` (`Mathlib.Analysis.InnerProductSpace.PiL2`), bridged via
  `toE3`/`ofE3` (`EuclideanSpace.equiv (Fin 3) ℝ`) to `Fin 3 → ℝ`.
- Proper rigid motions: `f : E3 ≃ᵃⁱ[ℝ] E3` (`Mathlib.Analysis.Normed.Affine.Isometry`) satisfying
  `IsProperRigidMotion f := LinearMap.det f.linear.toLinearMap = 1`.
- Rotations and matrices: `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, `crossProduct` (`⨯₃`),
  `TauCeti.crossProductMatrix`, `NormedSpace.exp`, `Matrix.eigenangle`, `Matrix.orthCayley`,
  `Dynamics.rotMatX`/`rotMatY`/`rotMatZ`, and `Dynamics.skewAxialVec`.
- Infinitesimal motions and calculus of variations: `EuclideanGeometry.IsInfinitesimalRigidMotion`
  and `fderivDivergence` (`PaperLib.Analysis.CalculusOfVariations.IdentityPerturbation`).

## Module Layout

| Module | Source Sections (`RF.tex`) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2211_07787.lean` | Sections 1–33 | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2211_07787/Defs.lean` | Core definitions (Secs. 1, 2, 4, 15, 18.2) | `E3`, `crossE`, `IsProperRigidMotion`, `SO(3)` bridges, `translation`, `rotMatrix`/`axisRotation`, `rodriguesRationalMatrix`, `displacement`, `dispMidpoint`, `IsCentralAxisPoint` |
| `Papers/arxiv_2211_07787/GeometricFoundations.lean` | Sections 1–6 (incl. 1.1, 2.1, 4.1) | Rigid placement uniqueness, distant-axis limit, parallel transport, polygon law of translations, Euler's fixed-point theorem (Rodrigues's pyramid proof), Chasles's screw theorem, Rodrigues & Lévy central-axis constructions, consequences (a)–(f) |
| `Papers/arxiv_2211_07787/RotationComposition.lean` | Sections 7–14 (incl. 10.1, 14.1) | Plane-reflection factorization & dihedral composition, order reversal, trace invariants, spherical law of sines, infinitesimal rotation additivity, parallel axes & couples, general two-rotation decomposition, skew-axis composition & conjugate-axis / tetrahedron-volume invariant |
| `Papers/arxiv_2211_07787/AnalyticFormulas.lean` | Sections 15–21 (incl. 16.1, 18.1, 18.2) | Midpoint-displacement formula `Δ = Γ + q × ω`, origin displacement, central-axis equations, infinitesimal linearization, Rodrigues's rational formula & matrix `(M)`, analytic midpoint-elimination & Euler–Rodrigues half-angle composition, analytic skew axes & infinitesimal limit, three orthogonal axes |
| `Papers/arxiv_2211_07787/InfinitesimalStatics.lean` | Sections 22–26, 33, 33.1 | 3D infinitesimal rigid-motion classification, additive composition, elementary coordinate rotations, line moments & infinitesimal screw composition, equilibrium conditions, Poinsot's wrench axis, center of parallel rotations, general law of statics, principle of virtual work, Lagrange multipliers, and `n`-dimensional variational multiple-integral formula |
| `Papers/arxiv_2211_07787/AnalyticDeductions.lean` | Sections 27–32 | Cayley–Rodrigues extraction from `SO(3)`, infinitesimal skew-symmetry, 4-point tetrahedral algebraic deduction (with explicit non-half-turn hypothesis `1 + tr R ≠ 0`), quadrilateral equal-projection & `C²` Killing-equation differential deduction, and Section 32 recapitulation |
| `Papers/arxiv_2211_07787/Errata.lean` | Discrepancies & non-vacuity | Compiling counterexamples for all nine `## Formalization Notes` items and `screw_motion_intended_domain_witness` |

## Verification

Build and check the umbrella module with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2211_07787'
lake exe axioms --module 'Papers.arxiv_2211_07787'
```
