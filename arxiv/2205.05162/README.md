# Simplifying the Axiomatization for the Order Affine Geometry (`arXiv:2205.05162v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title:** *Simplifying the axiomatization for the order affine geometry*
- **Author(s):** Dafa Li (Department of Mathematical Sciences, Tsinghua University)
- **Copyright:** Copyright © 2022 Dafa Li (retained under CC BY 4.0).
- **Source:** https://arxiv.org/abs/2205.05162 (`arXiv:2205.05162v1`, submitted 2022-04-24; arXiv math.LO, 2022)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 modules under `Papers/arxiv_2205_05162.lean` and `Papers/arxiv_2205_05162/` together with `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint `arXiv:2205.05162v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete Lean 4 formalization of `arXiv:2205.05162v1` proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero conditional conjecture hypotheses.

In von Plato's constructive theory of ordered affine geometry (*Indag. Mathem.*, N.S. 9(4), 549–562, 1998), the directional fragment (axioms `I.5`–`I.8`) is formulated solely in terms of a primitive binary relation `Undir(l, m)` ("`l` and `m` are unequally directed lines") and a unary line-reversal map `rev(l)`, with derived relations for convergence `Con`, inopposite direction `Inopp`, equal direction `Dir`, and opposite direction `Opp`. Li shows that:

1. **Redundancy analysis of axiom `I.7` (Section 2.2):** Axiom `I.7` (`Con(l, m) → Con(l, n) ∨ Con(m, n)`) decomposes equivalently into four four-literal disjunctive clauses `W1`–`W4` (`\label{W-1}`–`\label{W-4}`), or equivalently four `Dir`/`Opp` implications `W1'`–`W4'` (`\label{w1}`–`\label{w4}`). Clauses `W1` and `W4` follow from `I.6` alone, while the `Dir(l, m) ∨ Opp(l, m)` conclusions of `W1'`–`W4'` collapse under `I.5`, `I.6`, `I.8`, and `ODO` to single definite `Dir` or `Opp` relations.
2. **Replacing `I.7` with `ODO` (Section 2.3, Theorem 1 & Appendices A–D):** Replacing `I.7` in `{I.5, I.6, I.7, I.8}` by the simpler opposite/equal-direction transfer law
   $$\mathrm{ODO}:\quad \mathrm{Opp}(l, m) \land \mathrm{Dir}(l, n) \longrightarrow \mathrm{Opp}(m, n)$$
   yields an equivalent axiomatization (`IsVonPlatoDirected ↔ IsAxiomatization1`). Moreover, `ODO` follows unconditionally from `{I.5, I.6, I.7}` without requiring `I.8`, and `I.7` follows from `{I.6, ODO}` without requiring `I.5`.
3. **Replacing `I.6` with `ODO` (Section 4, Theorem 2 & Appendix E):** Replacing `I.6` in `{I.5, I.6, I.7, I.8}` by `ODO` also yields an equivalent axiomatization (`IsVonPlatoDirected ↔ IsAxiomatization2`), as `{I.7, I.8, ODO}` entails `I.6`.
4. **Canonical geometric models and axiom independence:** Alongside the abstract relational theorems over any carrier `L`, the formalization instantiates all axioms on the canonical geometric carrier `DirectedAffineLine k V P` of directed 1-dimensional affine subspaces in an affine space `P` over an arbitrary linearly ordered field `k` (proving that in dimension 2, `Con(l₁, l₂)` holds if and only if `l₁` and `l₂` intersect in a unique point, with concrete witnesses in `ℝ²`), and establishes universe-polymorphic independence and finite cardinality-minimality results on `1`–`4` elements.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Reusable directed-line calculus, ordered-field affine plane models & finite independence | `PaperLib.Geometry.OrderedAffine.Basic`, `PaperLib.Geometry.OrderedAffine.PlaneModel`, `PaperLib.Geometry.OrderedAffine.AxiomIndependence` | `OrderedAffineGeometry.Con`, `OrderedAffineGeometry.Inopp`, `OrderedAffineGeometry.Dir`, `OrderedAffineGeometry.Opp`, `OrderedAffineGeometry.AxiomI5`–`OrderedAffineGeometry.AxiomI8`, `OrderedAffineGeometry.IsVonPlatoDirected`, `OrderedAffineGeometry.opp_of_opp_and_dir_of_axiomI5_axiomI6_axiomI7`, `OrderedAffineGeometry.DirectedAffineLine`, `OrderedAffineGeometry.con_directedAffineLine_iff_existsUnique_mem`, `OrderedAffineGeometry.unitTrueUndir_separates_axiomI5`, `OrderedAffineGeometry.unitFalseUndir_separates_axiomI8`, `OrderedAffineGeometry.fin3SepI7_separates_axiomI7`, `OrderedAffineGeometry.fin4SepI6_separates_axiomI6` |
| Section 2.1, Section 2.2 (`\label{W-1}`–`\label{W-4}`, `\label{w1}`–`\label{w4}`), Section 2.3 (`ODO`), Section 3 wffs | `Papers.arxiv_2205_05162.AxiomsAndRedundancy` | `Papers.arxiv_2205_05162.W1`–`Papers.arxiv_2205_05162.W4`, `Papers.arxiv_2205_05162.W1'`–`Papers.arxiv_2205_05162.W4'`, `Papers.arxiv_2205_05162.axiomI7_iff_w1_w2_w3_w4`, `Papers.arxiv_2205_05162.axiomI7_iff_w1'_w2'_w3'_w4'`, `Papers.arxiv_2205_05162.AxiomODO`, `Papers.arxiv_2205_05162.axiomODO_iff_opp_dir`, `Papers.arxiv_2205_05162.dir_and_not_opp_of_dir_dir`, `Papers.arxiv_2205_05162.opp_and_not_dir_of_dir_opp`, `Papers.arxiv_2205_05162.opp_and_not_dir_of_opp_dir`, `Papers.arxiv_2205_05162.dir_and_not_opp_of_opp_opp`, `Papers.arxiv_2205_05162.IsAxiomatization1`, `Papers.arxiv_2205_05162.IsAxiomatization2` |
| Appendices A, B (`\label{oo}`, B.1, B.2), C, D, and E | `Papers.arxiv_2205_05162.Appendices` | `Papers.arxiv_2205_05162.w1_of_axiomI6`, `Papers.arxiv_2205_05162.EqOO`, `Papers.arxiv_2205_05162.eqOO_of_not_exists_undir_self_axiomODO`, `Papers.arxiv_2205_05162.eqOO_of_axiomI5_axiomODO`, `Papers.arxiv_2205_05162.w2_of_axiomI5_axiomI6_eqOO`, `Papers.arxiv_2205_05162.w2_of_axiomI5_axiomI6_axiomODO`, `Papers.arxiv_2205_05162.w3_of_axiomI5_axiomI6_axiomODO`, `Papers.arxiv_2205_05162.w4_of_axiomI6`, `Papers.arxiv_2205_05162.axiomI6_of_axiomI7_axiomI8_axiomODO` |
| Section 2.3 (Theorem 1), Section 4 (Theorem 2), Euclidean plane non-vacuity & universe-polymorphic independence | `Papers.arxiv_2205_05162.Equivalence` | `Papers.arxiv_2205_05162.axiomODO_of_axiomI5_axiomI6_axiomI7`, `Papers.arxiv_2205_05162.isVonPlatoDirected_iff_isAxiomatization1`, `Papers.arxiv_2205_05162.isVonPlatoDirected_iff_isAxiomatization2`, `Papers.arxiv_2205_05162.directedLineAxioms_tfae`, `Papers.arxiv_2205_05162.axiomI7_of_axiomI6_axiomODO`, `Papers.arxiv_2205_05162.directedAffineLine_satisfies_all`, `Papers.arxiv_2205_05162.directedAffineLine_euclideanPlane_nonvacuity`, `Papers.arxiv_2205_05162.fin2SepODO_separates_axiomODO` |
| Root paper umbrella | `Papers.arxiv_2205_05162` | Re-exports all modules above |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Geometry.OrderedAffine.Basic PaperLib.Geometry.OrderedAffine.PlaneModel PaperLib.Geometry.OrderedAffine.AxiomIndependence 'Papers.arxiv_2205_05162'
lake exe runLinter --no-build PaperLib.Geometry.OrderedAffine.Basic PaperLib.Geometry.OrderedAffine.PlaneModel PaperLib.Geometry.OrderedAffine.AxiomIndependence 'Papers.arxiv_2205_05162'
lake exe axioms --module 'Papers.arxiv_2205_05162'
```
