# An Extremal Property of the Square Lattice (`arXiv:2212.01929v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paige Helms, *An Extremal Property of the Square Lattice*
(`arXiv:2212.01929v2`, Sections 1–3), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

## Source & Attribution

- **Title**: *An Extremal Property of the Square Lattice*
- **Author**: Paige Helms
- **Copyright**: Copyright © 2022 Paige Helms (retained under the Creative Commons Attribution 4.0
  International license).
- **Source**: <https://arxiv.org/abs/2212.01929> (`arXiv:2212.01929v2`, posted 2022-12-04; staged
  from `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided
  as-is without warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2212_01929.lean` and
  `Papers/arxiv_2212_01929/`, together with `README.md`, are an AI-generated formalization adapted
  from the source preprint. Mathematical definitions, derivative and Hessian computations,
  statements, and proofs were translated and formalized in Lean 4, with explicit repaired
  statements and counterexamples documented in `## Formalization Notes` below. No endorsement by
  or affiliation with the original author or copyright holder is implied.

---

## Mathematical Scope

- **Sections 1–3 formalized**: All formalizable definitions, symmetry lemmas, partial-derivative
  and Hessian computations, eigenvalue bounds, and shell growth theorems from Sections 1–3 of
  `main.tex` (`arXiv:2212.01929v2`) are formalized and exported
  through `Papers.arxiv_2212_01929`, verified under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- **Canonical carriers**: The formalization builds on `ZLattice.stdUnitLattice`,
  `ZLattice.unitTriangularLattice`, `ZLattice.covolume`, `ZLattice.IsUnitCovolume`,
  `ZLattice.cosetShell`, `ZLattice.cosetRepresentationNumber`, `ZLattice.halfFundamentalDomain`,
  `UpperHalfPlane`, and `Matrix.IsIwasawaDecomposition`.
- **Section 4 excluded**: Section 4 ("Further research") consists of informal conjectures and open
  directions regarding higher-dimensional lattices, sphere packings, translation surfaces, and
  quasicrystals; it contains no formal theorems and is outside the scope of this formalization.

---

## Formalization Notes

All references below are to `main.tex` (`arXiv:2212.01929v2`).
Compiling counterexamples on the canonical lattice, matrix, and shell carriers are proved under
standard Lean axioms in `Papers/arxiv_2212_01929/Errata.lean`.

1. **Theorem 1 (linear distance display, `main.tex:165`): implicit positive multiplicative constant
   (`≥` vs `≳`).**
   The first display of Theorem 1 writes `≥` with multiplicative constant `1`, whereas Section 3
   (`main.tex:263`, `372`, `534`, `537`) writes `≳` (allowing an implicit constant `c > 0`). On the
   minimal nonempty shell `r = 1 / √2` (`|A_r| = 4`) and any upper-half-plane shear
   `Δ = U(x, 1) ℤ²` with `x ≠ 0` (where `latticeBasisDist g = quotLatticeDist g = |x|`), the
   left-hand side equals
   `√((x - 1/2)² + 1/4) + √((x + 1/2)² + 1/4) - √2 < 2 √2 x² = r |A_r| d(Δ, ℤ²)²` (and behaves as
   `(1 / √2) x² + O(x⁴)` as `x → 0`, one-quarter of the right-hand side).
   - Counterexample: `Papers.arxiv_2212_01929.erratum_eq_dist2_const_one`.
   - Repaired formalization: `Papers.arxiv_2212_01929.theoremOne_linear`,
     `Papers.arxiv_2212_01929.theoremOne_linear_upperHalf`,
     `Papers.arxiv_2212_01929.theoremOne_linear_so2Quot`, and
     `Papers.arxiv_2212_01929.sum_perturbedShellFinset_dist_sub_ge` (uniform constant `1 / 9` for
     `quotLatticeDist g ≤ 1` and global constant `(2 (√(4 + d²) + 2))⁻¹` approaching `1 / 8`),
     plus `Papers.arxiv_2212_01929.strict_sum_perturbedShellFinset_dist` for all `g ≠ 1`.

2. **Theorem 1 (convex display, `main.tex:169`): implicit positive multiplicative constant.**
   The second part of Theorem 1 writes `≥ r φ'(r) |A_r| d(Δ, ℤ²)²` with constant `1` (whereas
   Section 3.2.3, `main.tex:537` writes `≳`). For `φ(t) = t²` on `(0, ∞)`, `r = 1 / √2`, and
   `Δ = U(x, 1) ℤ²` with `x ≠ 0`, the left-hand side is `2 x² < 4 x² = r φ'(r) |A_r| d(Δ, ℤ²)²`.
   - Counterexample: `Papers.arxiv_2212_01929.erratum_eq_dist3_const_one`.
   - Repaired formalization: `Papers.arxiv_2212_01929.theoremOne_convex`,
     `Papers.arxiv_2212_01929.theoremOne_convex_rightDeriv`,
     `Papers.arxiv_2212_01929.theoremOne_convex_leftDeriv`,
     `Papers.arxiv_2212_01929.theoremOne_convex_upperHalf`, and
     `Papers.arxiv_2212_01929.theoremOne_convex_so2Quot` (uniform constant `1 / 9` for
     `quotLatticeDist g ≤ 1 / 4` and any monotone nondecreasing convex `φ` on `(0, ∞)`, without
     requiring `C²` smoothness).

3. **Theorem 1 and Section 1.2 / 1.2.2 (`main.tex:163–165`, `183`, `197`, `268`): `SO(2, ℝ)`-quotient
   metric vs. unquotiented basis distance.**
   `main.tex:183` defines `d(Δ, ℤ²) = √(|v - v'|² + |w - w'|²)` without quotienting by `SO(2, ℝ)`,
   while `main.tex:197` identifies `L(ℝ²)` modulo rotation (`SO(2, ℝ) \ SL(2, ℝ) / SL(2, ℤ)`) and
   `main.tex:268` rotates the lattice so `v₁` is horizontal. With a fixed deep hole `p = (1/2, 1/2)`
   and the unquotiented metric `latticeBasisDist`, pure rotations `g = rotationMatrix θ` satisfy
   `∑_{δ ∈ C_r} ‖p - δ‖ - ∑_{z ∈ A_r} ‖p - z‖ ≤ (|A_r| / (8 r)) latticeBasisDist(R_θ)²`, which
   decays as `r⁻¹ |A_r| d²` rather than growing as `r |A_r| d²` as `r → ∞`.
   - Counterexample: `Papers.arxiv_2212_01929.erratum_unquotiented_rotation_nonuniform`.
   - Repaired formalization: `Papers.arxiv_2212_01929.theoremOne_linear` / `theoremOne_convex`
     (in `quotLatticeDist`) and `theoremOne_linear_so2Quot` / `theoremOne_convex_so2Quot` (in the
     exact `SO(2, ℝ)`-infimum metric `so2QuotLatticeDist`), together with the fixed-radius local
     bounds `Papers.arxiv_2212_01929.theoremOne_linear_local_basisDist` and
     `Papers.arxiv_2212_01929.theoremOne_convex_local_basisDist` in `latticeBasisDist`.

4. **Section 2 (Lemma 1, `main.tex:218`, `223`, `228–235`, and Figure 2 at `242–257`):
   orientation of the `π/2` rotation matrix `R` and orbit translation `p +`.**
   `main.tex:218` defines `R = [[0, 1], [-1, 0]]` (clockwise `π/2` rotation `rot90CW`), whereas
   `main.tex:228–235` evaluate `R v = w` and `R w = -v` and Figure 2 depicts counterclockwise
   rotation through `0°` to `89°`, matching `R⁻¹ = [[0, -1], [1, 0]]` (`rot90CCW`, also used on
   `main.tex:272`). Line `223` also writes `R^i q` instead of `p + R^i q` when stating the orbit
   inclusion in `ℤ²` (lines `227–239` compute `p + R^i q`).
   - Counterexample: `Papers.arxiv_2212_01929.erratum_lemma1_rot90CW_apply`.
   - Repaired formalization: Since `rot90CCW` and `rot90CW` are mutual inverses, both preserve
     `p + ℤ²`; both `Papers.arxiv_2212_01929.deepHole_add_rot90CCW_pow_mem_orbit` and
     `Papers.arxiv_2212_01929.deepHole_add_rot90CW_pow_mem_orbit` are proved.

5. **Section 3.1 (`main.tex:362`, `366`, `368–369`): sign and numerical lower bound for the
   squared-distance Hessian eigenvalue.**
   `main.tex:357` gives the exact eigenvalue `h₁ + (-1 ± √5) / 2` and `main.tex:362` notes
   `min h₁ = 4`, but then substitutes `4 - (-1 - √5) / 2 = (9 + √5) / 2` instead of
   `4 + (-1 - √5) / 2 = (7 - √5) / 2 ≈ 2.382`; lines `368–369` propagate this into
   `λ_min ≥ (9 - √2 + √5) / 2 ≈ 4.9109` (and line `366` writes `r² = k² + l²` rather than
   `(k - 1/2)² + (l - 1/2)²` at `(0, 0)`). Line `273` also writes `[[0, -1], [-1, 0]]` instead
   of `[[-1, 0], [0, -1]]` for `R² = -I`, and lines `290–292` place `) 4y` after the first three
   terms rather than factoring `1 / (4y)` out of the remaining three terms.
   - Counterexample: `Papers.arxiv_2212_01929.erratum_sqHessianMinEig_bound`.
   - Repaired formalization: `Papers.arxiv_2212_01929.sqHessianMinEig_ge`,
     `Papers.arxiv_2212_01929.sqHessianMinEig_eq_min_iff`,
     `Papers.arxiv_2212_01929.dist_sq_lt_sqHessianMinEig`, and
     `Papers.arxiv_2212_01929.quadSqDist_eq`.

6. **Section 3.2 (`main.tex:468–474`, `477`, `493`, `502`): split determinant sign and minimum
   integer eigenvalue.**
   In `main.tex:468–474`, splitting the determinant `h₁ h₃ - h₂²` across two lines as
   `N₁ / (8 D²) - (16 k³(...) + 2 k²(...) - 2 k(...))) / (8 D²)` negates the `+ 2 k²(...)` and
   `- 2 k(...)` blocks when distributing the leading minus sign (evaluating to `-269 / 8 < 0` at
   `(1, 0)` instead of `19 / 8`). Line `477` lists three pairs `{(0, 0), (0, 1), (1, 0)}` before
   separately mentioning `(1, 1)`. In line `502`, the minimum integer eigenvalue is written
   `(9 - √5) / (2 √2)` and approximated as `0.6180` (with only `(0, 0)` and `(1, 1)` named); an
   outer factor of `1 / 2` from the quadratic formula was omitted, so the actual value at all four
   corners `(0, 0), (0, 1), (1, 0), (1, 1)` is `(9 - √5) / (4 √2) ≈ 1.1957`, whereas `0.618034`
   is the unconstrained numerical minimum over `ℝ²` in the unnumbered root-approximation table of
   Section 3.2.2 (`main.tex:493`). Minor typos also appear in intermediate displays at lines `382`,
   `415`, `421`, `437`, `442`, and `447`.
   - Counterexamples: `Papers.arxiv_2212_01929.erratum_distHessianDet_literal_at_one_zero` and
     `Papers.arxiv_2212_01929.erratum_distHessianMinEig_value`.
   - Repaired formalization: `Papers.arxiv_2212_01929.distHessianDet_eq`,
     `Papers.arxiv_2212_01929.nineteen_div_eight_le_distHessianDet`,
     `Papers.arxiv_2212_01929.distHessianDet_eq_min_iff`,
     `Papers.arxiv_2212_01929.distHessianMinEig_ge`, and
     `Papers.arxiv_2212_01929.distHessianMinEig_eq_min_iff`.

---

## Module Overview

| Module | Source correspondence | Key declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2212_01929.Defs` | Sections 1–2 & 3.1 definitions | `stdBasisZero`, `stdBasisOne`, `deepHole`, `squareLattice`, `hexagonalLattice`, `unimodularLattice`, `latticeDensity`, `latticeBasisDist`, `upperHalfBasisMatrix`, `upperHalfPlaneBasisMatrix`, `iwasawaX`, `iwasawaY`, `iwasawaRot`, `quotLatticeDist`, `so2QuotLatticeDist`, `squareShellFinset`, `perturbedShellFinset`, `rot90CCW`, `rot90CW`, `rotStep` |
| `Papers.arxiv_2212_01929.LatticeQuotient` | Sections 1 & 3.1 (`U(x, y)` and `SO(2, ℝ)` quotient) | `unimodularLattice_mul_sl2z`, `unimodularLattice_eq_iff_exists_sl2z`, `hexagonalLattice_eq_helms_span`, `iwasawaRot_mul_upperHalfBasisMatrix`, `isUnitCovolume_unimodularLattice`, `exists_upperHalfPlaneBasisMatrix_isIsometric`, `exists_sl2_eq_unimodularLattice`, `quotLatticeDist_le_sqrt_two_mul_so2QuotLatticeDist` |
| `Papers.arxiv_2212_01929.ShellSymmetry` | Sections 1–2 (Lemma 1) | `latticeShell_eq_cosetShell`, `squareShell_eq_cosetShell`, `finite_latticeShell`, `card_squareShellFinset_eq_cosetRepresentationNumber`, `deepHole_add_rot90CCW_pow_mem_orbit`, `deepHole_add_rot90CW_pow_mem_orbit`, `four_dvd_card_squareShellFinset`, `four_mul_sum_perturbedShellFinset` |
| `Papers.arxiv_2212_01929.SquaredDistance` | Section 3.1 ("Squared Distance", lines 268–374) | `quadSqDist`, `quadSqDist_eq`, `fderiv_quadSqDist_zero_one`, `sqHessianMatrix`, `sqHessianMinEig_ge`, `posDef_sqHessianMatrix`, `sum_perturbedShellFinset_dist_sq_sub`, `sum_perturbedShellFinset_so2Quot_dist_sq_sub`, `sum_squareShellFinset_dist_sq_lt_perturbed` |
| `Papers.arxiv_2212_01929.Hessian` | Section 3.2 ("Distance", lines 376–505) | `termDist`, `quadDist`, `fderiv_quadDist_zero_one`, `distHessianXX`, `distHessianXY`, `distHessianYY`, `distHessianMatrix`, `distHessianDet_eq`, `distHessianQuadForm_ge_r`, `nineteen_div_eight_le_distHessianDet`, `posDef_distHessianMatrix`, `distHessianMinEig_ge`, `distHessianMinEig_eq_min_iff` |
| `Papers.arxiv_2212_01929.MainTheorem` | Section 1.2 (Theorem 1) and Section 3.2.3 ("Convex Functions") | `orbit_dist_sum_ge`, `orbit_dist_sum_gt`, `sum_perturbedShellFinset_dist_sub_ge`, `theoremOne_linear`, `theoremOne_linear_upperHalf`, `theoremOne_linear_so2Quot`, `strict_sum_perturbedShellFinset_dist`, `theoremOne_linear_local_basisDist`, `theoremOne_convex_rightDeriv`, `theoremOne_convex`, `theoremOne_convex_upperHalf`, `theoremOne_convex_so2Quot`, `theoremOne_convex_local_basisDist`, `joint_nonvacuity_witness` |
| `Papers.arxiv_2212_01929.Errata` | Compiled-source divergence witnesses (`## Formalization Notes`) | `erratum_eq_dist2_const_one`, `erratum_eq_dist3_const_one`, `erratum_unquotiented_rotation_nonuniform`, `erratum_lemma1_rot90CW_apply`, `erratum_sqHessianMinEig_bound`, `erratum_distHessianDet_literal_at_one_zero`, `erratum_distHessianMinEig_value` |
| `Papers.arxiv_2212_01929` | Umbrella module | Re-exports all seven submodules above |
