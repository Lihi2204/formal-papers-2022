# Contactomorphisms of the sphere without translated points (`arXiv:2210.11002`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Dylan Cant, *"Contactomorphisms of the sphere without translated points"* (`arXiv:2210.11002`, `sandon_conjecture.tex`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Formalization Notes

None. All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and remarks in `sandon_conjecture.tex` (`arXiv:2210.11002`) hold as stated and are formalized directly under standard Lean axioms.

## Source & Attribution

- **Title**: *Contactomorphisms of the sphere without translated points*
- **Author(s)**: Dylan Cant
- **Copyright**: Copyright © 2022 Dylan Cant (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.11002 (`arXiv:2210.11002v1`); arXiv math.SG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2210_11002` and are re-exported by `Papers/arxiv_2210_11002.lean`:

1. **`Papers/arxiv_2210_11002/StandardSphere.lean`** (Section 2 & Section 3 Hopf-orbit separation):
   - Standard contact form `stdSphereContactForm n` (`α_{\mathrm{std}}`) on the unit sphere `StdSphere n` (`S^{2n-1} ⊂ ℂ^n`) and its real Euclidean coordinate expression `stdSphereContactForm_realCoords` (`α_{\mathrm{std}} = ∑_{i=1}^n (x_i dy_i - y_i dx_i)` on `ℝ^{2n}`).
   - Reeb vector field `mvfderiv_reebVectorField_stdSphereContactForm` (`R(z) = i • z`, or `R(x, y) = (-y, x)` in real coordinates) and global Reeb flow `stdSphereReebFlow` (`z_j(t) = e^{it} z_j(0)`).
   - Equivalence of Reeb orbits with fibers of the Hopf fibration `hopfProj : StdSphere n → CP^{n-1}` (`hopfProj_eq_iff_exists_reebFlow`) and Hausdorff separation of disjoint Reeb orbits by open neighborhoods (`exists_disjoint_reebOrbit_open_nhds`).

2. **`Papers/arxiv_2210_11002/TranslatedPoints.lean`** (Section 1):
   - Conformal scaling factor `scalingFactor` (`φ^* α = e^g α`), smoothness, uniqueness, identity/composition/iterate (`scalingFactor_iterate`, eq. (2)) and conjugation (`scalingFactor_conj`) formulas.
   - Contact volume rescaling `mpullback_contactVolumeForm_eq_exp_smul` (`φ^*(α ∧ dα^{n-1}) = e^{ng} α ∧ dα^{n-1}`, eq. (1)).
   - Zero-scaling locus `zeroScalingSet` (`Σ_φ = {g = 0}`), Reeb orbit relation `OnSameReebOrbit`, translated points `IsTranslatedPoint`, orbit-separation criterion `no_isTranslatedPoint_of_disjoint_reebOrbit`, and Sandon's conjecture `SandonConjecture`.
   - Remark 1 (`exists_two_zeros_scalingFactor_circle`, `exists_isTranslatedPoint_circle`): every coorientation-preserving contactomorphism of `(S^1, α)` admits at least two zeros of `g` and hence at least one translated point.
   - Remark 4 (`isTranslatedPoint_of_isCriticalPoint_reebInvariant`): any critical point of a Reeb-invariant autonomous contact Hamiltonian (`R ⌟ dH = 0`) is a translated point of the generated flow for all `t`.

3. **`Papers/arxiv_2210_11002/FocalProperty.lean`** (Section 3 & Section 4 Lemma 4):
   - Definition 5 (`defn:focal`): `IsFocalContactomorphism` for `(p, q)` on a compact contact manifold `(Y, α)`, plus compact attraction `IsFocalContactomorphism.eventually_mapsTo_of_isCompact`.
   - Footnote 3 (`image_zeroScalingSet_eq_zeroScalingSet_symm`): `φ_n(Σ_n) = { (φ_n⁻¹)^* α = α }`.
   - Lemma 2 (`lemma:technical_1`): eventual containment `IsFocalContactomorphism.eventually_zeroScalingSet_subset` (`Σ_n ⊆ U_p` and `φ_n(Σ_n) ⊆ U_q`), supremum distance limit `IsFocalContactomorphism.tendsto_sSup_dist_zeroScalingSet`, and infimum distance limit `IsFocalContactomorphism.tendsto_infDist_zeroScalingSet`.
   - Corollary 3 (`cor:cor`): `IsFocalContactomorphism.eventually_no_isTranslatedPoint_stdSphere` — if `φ` is focal for `(p, q)` on `(S^{2n-1}, α_{\mathrm{std}})` and `q` does not lie on the Hopf circle through `p`, then all sufficiently high iterates `φ^k` have no translated points.
   - Section 4 Lemma 4 (`IsFocalContactomorphism.conj`): conjugation invariance of the focal property.

4. **`Papers/arxiv_2210_11002/UnitaryAction.lean`** (Section 4):
   - Indefinite Hermitian form `indefHermitian` (`H(u, w) = -conj(u_0) w_0 + ⟪u', w'⟫_ℂ`) and quadratic form `indefQuad` on `ℂ × ℂ^n`, and the indefinite unitary group `UnitaryIndef n` (`U(n, 1)`).
   - Projective action `UnitaryIndef.toSphereDiffeomorph` (`ψ_A : S^{2n-1} ≃ₘ S^{2n-1}`) by coorientation-preserving contactomorphisms (`UnitaryIndef.preservesCoorientation`) with explicit scaling factor `g_A(z) = -2 log ‖(A(1, z))_0‖` (`UnitaryIndef.scalingFactor_eq`).
   - Standard embedding `U(n) ↪ U(n, 1)` (`UnitaryIndef.ofLinearIsometryEquiv`), Heisenberg translations `UnitaryIndef.heisenberg`, and explicit 2-transitivity `UnitaryIndef.exists_unitaryIndef_map_poles` mapping `(P, Q) = ((-1, 0, …, 0), (1, 0, …, 0))` to any distinct pair `(p, q)` on `S^{2n-1}`.

5. **`Papers/arxiv_2210_11002/ExplicitConstruction.lean`** (Section 4):
   - Explicit `U(n, 1)` Möbius transformation `mobiusMatrix` (`M_a`), induced contactomorphism `mobiusContactomorphism` (`φ_a`), explicit coordinate formulas (`mobiusContactomorphism_apply_zero`, `mobiusContactomorphism_apply_ne`), smooth contact isotopy to the identity `mobiusDiffeotopy`, fixed-point classification (`mobiusContactomorphism_fix_iff`), and pole scaling factors (`scalingFactor_mobiusContactomorphism_poleP`, `scalingFactor_mobiusContactomorphism_poleQ`).

6. **`Papers/arxiv_2210_11002/MainTheorem.lean`** (Section 4 Proposition 5 & Section 1 Theorem 1):
   - Exact ambient differentials at `P` and `Q` (`fderiv_projAct_mobiusMatrix_poleP`, `fderiv_projAct_mobiusMatrix_poleQ`), attracting ball invariance (`mapsTo_mobiusContactomorphism_ball_poleQ`), basin convergence (`tendsto_mobiusContactomorphism_iterate_poleQ`), and Proposition 5 (`prop:explicit`: `isFocalContactomorphism_mobiusContactomorphism`).
   - Theorem 1 (`theorem:main_result`): `exists_contactomorphism_without_translatedPoints` (on `StdSphere n`) and `exists_realSphere_contactomorphism_without_translatedPoints` (on `Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1`), plus `not_sandonConjecture` refuting `SandonConjecture`.

## Source-to-Lean Correspondence Table

| Source item (`sandon_conjecture.tex`) | Lean declaration (`Papers.arxiv_2210_11002`) |
|:--- |:--- |
| Section 1, eq. (1) | `mpullback_contactVolumeForm_eq_exp_smul` |
| Section 1, translated point & Sandon conjecture | `scalingFactor`, `zeroScalingSet`, `OnSameReebOrbit`, `IsTranslatedPoint`, `SandonConjecture` |
| Section 1, Remark 1 (`Y = (S^1, α)`) | `exists_two_zeros_scalingFactor_circle`, `exists_isTranslatedPoint_circle` |
| Section 1, Remark 4 | `isTranslatedPoint_of_isCriticalPoint_reebInvariant` |
| Section 1, Theorem 1 | `exists_contactomorphism_without_translatedPoints`, `exists_realSphere_contactomorphism_without_translatedPoints`, `not_sandonConjecture` |
| Section 2 | `stdSphereContactForm`, `stdSphereContactForm_realCoords`, `mvfderiv_reebVectorField_stdSphereContactForm`, `stdSphereReebFlow`, `hopfProj_eq_iff_exists_reebFlow` |
| Section 3, Hopf-orbit separation | `exists_disjoint_reebOrbit_open_nhds`, `no_isTranslatedPoint_of_disjoint_reebOrbit` |
| Section 3, Definition 5 | `IsFocalContactomorphism`, `IsFocalContactomorphism.eventually_mapsTo_of_isCompact` |
| Section 3, Lemma 2 & eq. (2) | `scalingFactor_iterate`, `image_zeroScalingSet_eq_zeroScalingSet_symm`, `IsFocalContactomorphism.eventually_zeroScalingSet_subset`, `IsFocalContactomorphism.tendsto_sSup_dist_zeroScalingSet`, `IsFocalContactomorphism.tendsto_infDist_zeroScalingSet` |
| Section 3, Corollary 3 | `IsFocalContactomorphism.eventually_no_isTranslatedPoint_stdSphere` |
| Section 4, Lemma 4 (conjugation invariance) | `IsFocalContactomorphism.conj` |
| Section 4, `U(n, 1)` action & 2-transitivity | `indefHermitian`, `UnitaryIndef`, `UnitaryIndef.toSphereDiffeomorph`, `UnitaryIndef.preservesCoorientation`, `UnitaryIndef.scalingFactor_eq`, `UnitaryIndef.exists_unitaryIndef_map_poles` |
| Section 4, Proposition 5 | `mobiusMatrix`, `mobiusContactomorphism`, `mobiusDiffeotopy`, `fderiv_projAct_mobiusMatrix_poleP`, `fderiv_projAct_mobiusMatrix_poleQ`, `isFocalContactomorphism_mobiusContactomorphism` |
