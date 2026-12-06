# Formalization of `arXiv:2208.12745v1`

Lean 4 formalization of Orgest Zaka and James F. Peters, *Advances in the Geometry of the Ratio
of Linear Points in the Desargues Affine Plane Skew Field* (`arXiv:2208.12745v1`).

**Scope and Axiom Summary**:
- **Sections 2 and 3** (`Defs.lean`, `RatioTwoPoints.lean`, `RatioThreePoints.lean`,
  `DesarguesPlaneRatios.lean`): All definitions, constructions, algebraic ratio theorems (with
  explicit nonzero-denominator domain guards matching the manuscript), characteristic `2` vs `≠ 2`
  analyses, bijections, and `R₂` / `R₃` sub-skew-field structures are formalized completely, with
  adjusted formulations and counterexamples under standard Lean axioms logged in
  `## Formalization Notes`. All results—including the abstract combinatorial plane coordinatization
  and ratio theorems in `DesarguesPlaneRatios.lean` (via `Configuration.desargues_lineIsSkewFieldOps`
  and `Configuration.pappus_lineIsFieldOps` in `PaperLib.Combinatorics.Configuration.DesarguesCoordinatization`),
  all skew-field theorems in `Defs.lean`, `RatioTwoPoints.lean`, and `RatioThreePoints.lean`, all
  concrete quaternion/Euclidean/characteristic-2 plane witnesses, and all counterexamples—hold
  solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Section 4** (`DyckPolygonRefutation.lean`): Sound definitions (`DyckPolygon R` over any
  linearly ordered division ring `R`, where `(R × R, LeftAffineLine R)` is Desarguesian, together
  with incidence-level `CombinatorialDyckPolygon P L` over arbitrary combinatorial Desarguesian
  affine planes `(P, L)`), examples (`ex3Triangles`), and boundary graph connectivity
  (`dyckPolygon_vertex_reachable`, `combinatorialDyckPolygon_vertex_reachable`) are proved, a joint
  non-vacuity witness (`Papers.arxiv_2208_12745.dyckPolygon_standing_hypotheses_inhabited`) is
  established, and the key inconsistent Section 4 claims (Definition 5, Theorem 20, Definition 6,
  Lemma 3, Lemma 4, Notation 3, and Lemma 5) are formally refuted solely under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`). The strictly dependent downstream claims (Lemma 2,
  Theorem 21, and Theorem 22) are omitted; see `## Refuted Key Results` and `## Formalization Notes`.

## Formalization Notes

Formalization notes and statement discrepancies observed in Orgest Zaka and James F. Peters,
*Advances in the Geometry of the Ratio of Linear Points in the Desargues Affine Plane Skew
Field*, `arXiv:2208.12745v1` (`Paper.1.Ratio.22.August.2022.tex`).

All counterexamples, statement repairs, refutations, and non-vacuity witnesses referenced
below are formalized solely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

All algebraic 2-point and 3-point ratio theorems in `RatioTwoPoints.lean`,
`RatioThreePoints.lean`, and `DesarguesPlaneRatios.lean` carry explicit nonzero-denominator domain
guards (`B ≠ 0`, `C ≠ 0`, `B ≠ C`, `C ≠ A`, `C ≠ B`) matching Definitions 2–3 and avoiding
unintended reliance on division by zero.

---

### Local Statement Discrepancies Amended in Sections 3.1–3.2

1. **Properties 1, third bullet (`Paper.1.Ratio.22.August.2022.tex:297`, `arXiv:2208.12745v1`)**
   - *Printed statement*: For `A = I` and `B ≠ O`, prints `r(A : B) = r(O : I) = B⁻¹ · I = I`.
   - *Discrepancy*: Evaluating `r(I : B) = B⁻¹ · 1 = B⁻¹` yields `B⁻¹`, which differs from both
     `1` and `r(O : I) = 0` whenever `B ≠ 0, 1` (witnessed over `ℝ` at `B = 2` in
     `Papers.arxiv_2208_12745.ratio2_one_left_counterexample`).
   - *Repair*: Formalized as `Papers.arxiv_2208_12745.ratio2_one_left` (`ratio2 1 B = B⁻¹`).

2. **Properties 1, fourth bullet (`Paper.1.Ratio.22.August.2022.tex:298`, `arXiv:2208.12745v1`)**
   - *Printed statement*: Under `A = I` and `B ≠ I`, writes `r(A : B) = r(I : I) = I⁻¹ · I = I`.
   - *Discrepancy*: When `B ≠ 0` and `B ≠ 1`, `r(1 : B) = B⁻¹ ≠ 1`
     (`Papers.arxiv_2208_12745.ratio2_one_left_ne_one`), whereas `r(1 : 1) = 1` holds only at
     `B = 1` (`Papers.arxiv_2208_12745.ratio2_one_one`).

3. **Theorem 3, part 2 (`Paper.1.Ratio.22.August.2022.tex:345`, `arXiv:2208.12745v1`)**
   - *Printed statement*: `r(A : B · C) = C⁻¹ · r(A : C)`.
   - *Discrepancy*: `(B · C)⁻¹ · A = (C⁻¹ · B⁻¹) · A = C⁻¹ · r(A : B)`, not `C⁻¹ · r(A : C)`.
     Witnessed at `A = 1, B = 2, C = 1` over `ℝ` in
     `Papers.arxiv_2208_12745.ratio2_mul_right_counterexample`.
   - *Repair*: Formalized as `Papers.arxiv_2208_12745.ratio2_mul_right`
     (`ratio2 A (B * C) = C⁻¹ * ratio2 A B`).

4. **Theorem 4 on `r(A : B) = r(B : A)` (`Paper.1.Ratio.22.August.2022.tex:373-377`, `arXiv:2208.12745v1`)**
   - *Printed statement*: `r(A : B) = r(B : A) ↔ A = B` without characteristic assumptions.
   - *Discrepancy*: The equality `(A⁻¹ B)⁻¹ = A⁻¹ B` means `(A⁻¹ B)² = 1` (involutive, rather than
     idempotent as printed at L384), whose solutions are `A⁻¹ B = ±1`, i.e., `A = B ∨ A = -B`.
     Over `ℝ` (`Char ≠ 2`), `r(-1 : 1) = -1 = r(1 : -1)` with `-1 ≠ 1`
     (`Papers.arxiv_2208_12745.ratio2_eq_swap_counterexample`).
   - *Repair*: Sharp general characterization `Papers.arxiv_2208_12745.ratio2_eq_swap_iff`
     (`A = B ∨ A = -B`) and characteristic-`2` equivalence
     `Papers.arxiv_2208_12745.ratio2_eq_swap_iff_of_charP_two`.

5. **Ratio-map evaluation slip (`Paper.1.Ratio.22.August.2022.tex:439`, `arXiv:2208.12745v1`)**
   - *Printed statement*: `r_B(O) = r(O : B) = B⁻¹ · O = I`.
   - *Discrepancy*: `B⁻¹ · 0 = 0 ≠ 1` (`Papers.arxiv_2208_12745.ratio2Map_zero_ne_one`);
     formalized as `Papers.arxiv_2208_12745.ratio2Map_zero`.

6. **Theorem 7 (`Paper.1.Ratio.22.August.2022.tex:508-542`, `arXiv:2208.12745v1`)**
   - *Printed statement*: `R₂ = {r_B(X) | ∀ X ∈ ℓ^{OI}}` forms a multiplicative group.
   - *Discrepancy*: `0 = r_B(0) ∈ R₂` has no multiplicative inverse
     (`Papers.arxiv_2208_12745.ratio2Set_not_mulGroup`).
   - *Repair*: Removing `0` makes `R₂ \ {0}` a multiplicative group with identity `r_B(B) = 1` and
     inverse `r_X(B)` (`Papers.arxiv_2208_12745.ratio2Map_mul_swap_inv`), yielding the full
     `Subfield` `Papers.arxiv_2208_12745.ratio2Subfield`.

7. **Theorem 13, part 2 (`Paper.1.Ratio.22.August.2022.tex:719-725`, `arXiv:2208.12745v1`)**
   - *Printed statement*: If `r(A, B; C) = R`, then `A = C → A = C = B`.
   - *Discrepancy*: When `A = C = 0`, `B = 1`, and `R = 0`, `(B - C) · R = A - C` and
     `r(A, B; C) = 0 = R` hold, yet `A ≠ B`
     (`Papers.arxiv_2208_12745.ratio3_eq_left_ne_counterexample`).
   - *Repair*: Sharp hypothesis `R ≠ 0` gives `A = C ∧ C = B`
     (`Papers.arxiv_2208_12745.ratio3_luneburg_eq_left`).

8. **Proof typo in Theorem 14 (`Paper.1.Ratio.22.August.2022.tex:760`, `arXiv:2208.12745v1`)**
   - *Printed line*: Writes `B[r(B, A; C)]A⁻¹` in the final line of the proof instead of
     `B[r(A, B; C)]A⁻¹` as stated at L729; the theorem statement at L729 is sound and proved as
     `Papers.arxiv_2208_12745.ratio3_inverses`.

9. **Simultaneous line-equation identity (`Paper.1.Ratio.22.August.2022.tex:806`, `arXiv:2208.12745v1`)**
   - *Printed statement*: For `X ∈ ℓ^{OI}`, writes `r_{CA}(X) = M · X + N` and
     `r_{CB}(X) = M · X + N` with the same `(M, N)`.
   - *Discrepancy*: Requiring both equalities for all `X` forces `A = B` whenever `C ≠ A, B`
     (`Papers.arxiv_2208_12745.ratio3Map_same_linear_forces_eq`,
     `Papers.arxiv_2208_12745.ratio3Map_same_linear_counterexample`). The ensuing derivation
     (L810–884) actually evaluates at `X = B` and `X = A`, which is formalized faithfully in
     `Papers.arxiv_2208_12745.ratio3Map_eval_midpoint_char`.

10. **Proof slips in Theorem 16 (`Paper.1.Ratio.22.August.2022.tex:1022,1028,1053`, `arXiv:2208.12745v1`)**
    - *Printed lines*: Misprint `B⁻¹(X - C)` for `(B - C)⁻¹(X - C)` at L1022/1028/1029 and
      `r_B(2C - X)` for `r_{BC}(2C - X)` at L1053; the additive subgroup result is sound and
      formalized in `Papers.arxiv_2208_12745.ratio3AddSubgroup`.

11. **Theorem 17 (`Paper.1.Ratio.22.August.2022.tex:1065-1110`, `arXiv:2208.12745v1`)**
    - *Printed statement*: `R₃ = {r_{BC}(X) | ∀ X ∈ ℓ^{OI}}` forms a multiplicative group.
    - *Discrepancy*: `0 = r_{BC}(C) ∈ R₃` lacks a multiplicative inverse
      (`Papers.arxiv_2208_12745.ratio3Set_not_mulGroup`).
    - *Repair*: Removing `0` makes `R₃ \ {0}` a multiplicative group with identity `r_{BC}(B) = 1`
      and inverse `r_{XC}(B)` (`Papers.arxiv_2208_12745.ratio3Map_mul_swap_inv`), yielding
      `Papers.arxiv_2208_12745.ratio3Subfield`.

---

### Refuted Claims and Omitted Dependent Claims in Section 4

All refutation theorems and non-vacuity witnesses below live in `Papers/arxiv_2208_12745/DyckPolygonRefutation.lean`
and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Definition 5 of free group (`Paper.1.Ratio.22.August.2022.tex:1190-1193`, `arXiv:2208.12745v1`)**
   - *Claim*: Defines a free group `G(β, +)` on a basis `β ⊂ G` as a nonempty finite set of `n`
     elements where every `a ∈ G` is `∑_{g ∈ β} k g` (`k mod n`).
   - *Refutation*: For every nonempty `β`, `FreeAddGroup β` is infinite and not finite
     (`Papers.arxiv_2208_12745.freeAddGroup_infinite_and_not_finite`), and for `|β| ≥ 2`,
     `FreeGroup β` is infinite, not finite, and non-abelian
     (`Papers.arxiv_2208_12745.freeGroup_infinite_and_nonabelian`).

2. **Theorem 20 (`Paper.1.Ratio.22.August.2022.tex:1202-1214`, `arXiv:2208.12745v1`)**
   - *Claim*: Every vertex in a Dyck polygon containing collinear ratio points is a `ℤ`-linear
     combination of those ratio points.
   - *Refutation*: In the Desarguesian Euclidean affine plane `(ℝ × ℝ, AffinePlaneLine ℝ)`,
     `Papers.arxiv_2208_12745.dyckQuad` (`DyckPolygon ℝ`, i.e., `TauCeti.SimplePolygon ℝ (ℝ × ℝ)`)
     is a genuine 4-vertex simple polygon containing three distinct collinear ratio points
     `(1, 0), (2, 0), (3, 0)` on `ℓ^{OI}`, yet its fourth vertex `(0, 1)` does not lie on
     `ℓ^{OI}` and is outside the `ℤ`-span, `ℝ`-linear combinations, and `ℝ`-linear span of
     `ℓ^{OI}` (`Papers.arxiv_2208_12745.dyckQuad_vertex_not_linear_comb_of_collinear`). Even
     among collinear points on `ℓ^{OI}`, `(√2, 0)` is not an integer multiple of `(1, 0)`
     (`Papers.arxiv_2208_12745.dyckSum_collinear_integer_coeff_false`).

3. **Definition 6, Lemma 4, Notation 3, and Lemma 5 (`Paper.1.Ratio.22.August.2022.tex:1216-1235,1260-1291`, `arXiv:2208.12745v1`)**
   - *Claims*: Assert simultaneously that `0 · v = v` is the additive identity (`0 + 1g = v` in
     Notation 3, L1277) and that `v + (-v) = kg - kg = 0g = v` (Definition 6, L1232; Lemma 5, L1288).
   - *Refutation*: In any additive group satisfying `∀ v, v + (-v) = v`
     (`Papers.arxiv_2208_12745.dyck_add_neg_eq_self_collapse`), `∀ v, (0 : ℤ) • v = v`
     (`Papers.arxiv_2208_12745.dyck_zsmul_zero_eq_self_collapse`), or
     `∀ g, (0 : ℤ) • g = 0 + (1 : ℤ) • g`
     (`Papers.arxiv_2208_12745.dyck_zsmul_zero_eq_one_trivial`), `G` collapses to a
     `Subsingleton`, contradicting the fact that every simple Dyck polygon (`DyckPolygon R` over
     any linearly ordered division ring `R`, or `CombinatorialDyckPolygon P L` in any
     combinatorial Desarguesian affine plane) has at least `3` vertices and at least two distinct
     vertices (`Papers.arxiv_2208_12745.dyck_laws_contradict_polygon_nontrivial`,
     `Papers.arxiv_2208_12745.combinatorialDyck_laws_contradict_polygon_nontrivial`).

4. **Lemma 3 (`Paper.1.Ratio.22.August.2022.tex:1245-1258`, `arXiv:2208.12745v1`)**
   - *Claim*: Every free groupoid (free magma) `G(β, +)` is associative, hence a free semigroup.
   - *Refutation*: For every nonempty `β`, `FreeMagma β` fails associativity
     (`Papers.arxiv_2208_12745.freeMagma_not_associative`).

5. **Minor cycle typo in Example 3 (`Paper.1.Ratio.22.August.2022.tex:1171`, `arXiv:2208.12745v1`)**
   - *Printed line*: Writes `cyc E₃ = C → O → B₁ → B`, whereas Figure `3cycles.png` depicts the
     closed triangle `C → O → B₁ → C`.

6. **Strictly dependent omitted claims (`Paper.1.Ratio.22.August.2022.tex:1237-1243,1293-1306`, Abstract claim (4))**
   - Lemma 2 (L1237), Theorem 21 (L1293), and Theorem 22 (L1301) depend directly on the refuted
     claims above and are not formalized.

## Source & Attribution

- **Title**: *Advances in the Geometry of the Ratio of Linear Points in the Desargues Affine Plane Skew Field*
- **Author(s)**: Orgest Zaka, James F. Peters
- **Copyright**: Copyright © 2022 Orgest Zaka, James F. Peters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.12745 (`arXiv:2208.12745v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All Section 4 disproofs below are proved solely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Definition 5 (free group definition)** (`Paper.1.Ratio.22.August.2022.tex:1190`, `arXiv:2208.12745v1`):
  `Papers.arxiv_2208_12745.freeAddGroup_infinite_and_not_finite` and
  `Papers.arxiv_2208_12745.freeGroup_infinite_and_nonabelian` disprove the finite `k mod n`
  free-group characterization (see `## Formalization Notes`).
- **Theorem 20 and Abstract claim (4)**
  (`Paper.1.Ratio.22.August.2022.tex:1202`, `arXiv:2208.12745v1`):
  `Papers.arxiv_2208_12745.dyckQuad_vertex_not_linear_comb_of_collinear` (together with
  `Papers.arxiv_2208_12745.dyckSum_collinear_integer_coeff_false`) exhibits a genuine simple
  polygon `dyckQuad : DyckPolygon ℝ` in the Desarguesian plane `(ℝ × ℝ, AffinePlaneLine ℝ)` with
  three collinear ratio vertices on `ℓ^{OI}` and an off-line vertex `(0, 1)` outside the
  `ℤ`-span and `ℝ`-span of `ℓ^{OI}` (see `## Formalization Notes`).
- **Definition 6 (move operation `+`), Lemma 4, Notation 3, and Lemma 5**
  (`Paper.1.Ratio.22.August.2022.tex:1216,1260,1270,1283`, `arXiv:2208.12745v1`):
  `Papers.arxiv_2208_12745.dyck_add_neg_eq_self_collapse`,
  `Papers.arxiv_2208_12745.dyck_zsmul_zero_eq_self_collapse`,
  `Papers.arxiv_2208_12745.dyck_zsmul_zero_eq_one_trivial`,
  `Papers.arxiv_2208_12745.dyck_laws_contradict_polygon_nontrivial`, and
  `Papers.arxiv_2208_12745.combinatorialDyck_laws_contradict_polygon_nontrivial` prove these laws
  force a singleton collapse, contradicting `3 ≤ numVertices` (see `## Formalization Notes`).
- **Lemma 3** (`Paper.1.Ratio.22.August.2022.tex:1245`, `arXiv:2208.12745v1`):
  `Papers.arxiv_2208_12745.freeMagma_not_associative` shows free magmas on nonempty bases fail
  associativity (see `## Formalization Notes`).

Downstream results not formalized (depend on refuted Theorem 20, Definition 6, Lemma 3, Lemma 4,
and Lemma 5): Lemma 2 (`Paper.1.Ratio.22.August.2022.tex:1237`), Theorem 21
(`Paper.1.Ratio.22.August.2022.tex:1293`), and Theorem 22
(`Paper.1.Ratio.22.August.2022.tex:1301`).

## Module Inventory

- `Papers/arxiv_2208_12745/Defs.lean`: Affine plane / Desargues definitions, Euclidean example,
  line addition/multiplication algorithms, skew-field center/centralizer/conjugacy classes,
  `ratio2` / `ratio3` definitions, and `CombinatorialDyckPolygon P L`.
- `Papers/arxiv_2208_12745/RatioTwoPoints.lean`: Section 3.1 2-point ratio theory over
  `[DivisionRing K]`, including nonzero-denominator guards, statement repairs, and characteristic
  `2` vs `≠ 2` cases.
- `Papers/arxiv_2208_12745/RatioThreePoints.lean`: Section 3.2 3-point ratio theory over
  `[DivisionRing K]`, including nonzero-denominator guards, Lüneburg equation, inverse formula,
  midpoint equation, and `R₃`.
- `Papers/arxiv_2208_12745/DesarguesPlaneRatios.lean`: Transfer of Sections 2.2–2.3 and 3.1–3.2
  to combinatorial Desarguesian affine planes `AffinePlane.LinePoint (lineOf L hOI)` (including
  invariance laws on `ℓ^{OI}` and nonzero-denominator guards) plus non-vacuity across quaternion,
  real, and characteristic-`2` planes.
- `Papers/arxiv_2208_12745/DyckPolygonRefutation.lean`: Section 4 sound constructions
  (`DyckPolygon R`, `DyckPolygon.toCombinatorial`, `ex3Triangles`), vertex-graph reachability,
  standard Lean axioms refutations, and standing-hypothesis non-vacuity.

## Verification

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2208_12745.Defs Papers.arxiv_2208_12745.RatioTwoPoints Papers.arxiv_2208_12745.RatioThreePoints Papers.arxiv_2208_12745.DesarguesPlaneRatios Papers.arxiv_2208_12745.DyckPolygonRefutation
lake exe axioms --module Papers.arxiv_2208_12745.Defs --module Papers.arxiv_2208_12745.RatioTwoPoints --module Papers.arxiv_2208_12745.RatioThreePoints --module Papers.arxiv_2208_12745.DesarguesPlaneRatios --module Papers.arxiv_2208_12745.DyckPolygonRefutation
```
