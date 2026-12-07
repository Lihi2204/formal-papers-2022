# Common Best Proximity Point Theorems under Proximal $F$-Weak Dominance (`arXiv:2204.07831`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All formalizable definitions, lemmas, propositions, theorems, corollaries, remarks, and examples in the compiled source `main.tex` (`arXiv:2204.07831`) hold as stated and are formalized unconditionally under standard Lean axioms, with routine standing assumptions (Hausdorffness of locally convex real topological vector spaces in Theorem 1 and nonemptiness of the ambient metric space in Theorems 2 and 5) made explicit in the Lean signatures.

## Source & Attribution

- **Title**: *Common best proximity point theorems under proximal $F$-weak dominance in complete metric spaces*
- **Author(s)**: Aman Deep, Rakesh Batra
- **Copyright**: Copyright © 2022 Aman Deep, Rakesh Batra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.07831 (`arXiv:2204.07831v1`); arXiv math.GN (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks, and examples in the compiled source `main.tex` (`arXiv:2204.07831`, dated 2022-04-16). Every theorem and example is proved unconditionally under standard Lean axioms with zero `sorry`s, reusing canonical metric fixed-point and best-proximity carriers (`Metric.setInfDist`, `Metric.proximalSubset`, `Metric.IsBestProximityPoint`, `IsWardowskiFunction`, `IsFContraction`, `kyFanPosSet`, `kyFanLevelSet`, `exists_isKyFanEquilibriumPtOn`) from `PaperLib`.

Routine standing assumptions left implicit in the prose are explicit in the Lean signatures: Hausdorffness (`[T2Space M]`) for locally convex real topological vector spaces in Ky Fan's best approximation theorem (Theorem 1), and nonemptiness (`[Nonempty M]`) of the ambient complete metric space in the fixed-point theorems (Theorems 2 and 5).

## Module & Section Mapping

- [`Papers/arxiv_2204_07831.lean`](Papers/arxiv_2204_07831/): Top-level module re-exporting all submodules.
- [`Preliminaries.lean`](Papers/arxiv_2204_07831/Preliminaries.lean) (Sections 1–2):
  - Theorem 1 (Ky Fan best approximation theorem): `kyFan_best_approximation`, `kyFan_best_approximation_on`, `kyFan_best_approximation_Icc_witness`
  - Definition 1 & Remark 1 (sequentially closed graphs and `x ↦ x⁻¹` counterexample): `HasSeqClosedGraph`, `Continuous.hasSeqClosedGraph`, `invZeroMap`, `hasSeqClosedGraph_invZeroMap`, `not_continuous_invZeroMap`, `exists_hasSeqClosedGraph_not_continuous`
  - Example 1 (Wardowski family $\mathcal{F}$ examples $F_1, F_2, F_3, F_4$): `example_F1_mem_wardowski`–`example_F4_mem_wardowski` (via `PaperLib.Topology.FixedPoint.Wardowski`)
  - Ćirić four-point max functional $M_d$, Definition 5 ($F$-weak contractions), and Theorem 2 (Wardowski–Dung fixed-point and global convergence theorem): `ciricQuadMax`, `IsFWeakContractionWith`, `IsFWeakContraction`, `existsUnique_fixedPt_of_isFWeakContraction`, `existsUnique_fixedPt_half`
- [`MainResults.lean`](Papers/arxiv_2204_07831/MainResults.lean) (Sections 2–3):
  - Canonical proximal subsets $S_1^0, S_2^0$ (`Metric.proximalSubset`, `Metric.setInfDist`, `Metric.IsBestProximityPoint` from `PaperLib.Topology.FixedPoint.BestProximity`), restrictions, and pullback $\xi$: `imageOn`, `restrictToImage`, `proximalPullback`
  - Definitions 2, 3, 4, 6, 7 & Propositions 1–2: `ProximallyCommuting`, `IsCommonBestProximityPt`, `IsCommonBestProximityPt.isMinOn`, `ProximallyFDominates`, `ProximallyFWeaklyDominates`, `ProximallyFDominates.proximallyFWeaklyDominates`, `FWeaklyDominates`, `fWeaklyDominates_id_iff_isFWeakContraction`
  - Lemmas 1–2: `exists_seq_proximal_convergent`, `existsUnique_commonBestProximityPt_of_coincidence`
  - Theorems 3–5 & Corollary 1: `existsUnique_commonBestProximityPt_of_continuous_of_closed`, `existsUnique_commonBestProximityPt_of_injective_of_closed`, `existsUnique_commonFixedPt_of_continuous_of_closed`, `existsUnique_commonBestProximityPt_of_proximallyFDominates`
- [`Examples.lean`](Papers/arxiv_2204_07831/Examples.lean) (Section 3):
  - Example 2 ($\ell^2$-product lifting): `withLp2_prod_dist_eq`, `cartesianLeft`, `cartesianRight`, `cartesianLiftLeft`, `cartesian_setInfDist_eq`, `cartesian_proximalSubset_left_eq`, `cartesian_proximalSubset_right_eq`, `cartesian_proximallyCommuting_iff`
  - Example 3 & Figure 1 (concentric circles in $\mathbb{C}$): `circleInner`, `circleOuter`, `circleNearMap`, `circleFarMap`, `circle_diameter_intersections`, `circle_setInfDist_eq`, `circle_dist_eq_setInfDist_iff`, `circle_proximallyCommuting`
  - Example 4 (counterexample to Lemma 1 without proximal $F$-weak dominance): `circle_proximalSubset_left_nonempty`, `circle_proximalSubset_left_isClosed`, `not_circle_proximallyFWeaklyDominates`, `not_circle_sequence_lemma_conclusion`
  - Example 5 (counterexample to Lemma 2 without $F$-weak dominance): `ex5Phi`, `ex5Psi`, `ex5_coincidence_in_proximalSubset`, `ex5_no_common_fixedPt`, `ex5_no_common_bestProximityPt`, `ex5_not_fWeaklyDominates`, `ex5_not_proximallyFWeaklyDominates`
- [`SeparationExample.lean`](Papers/arxiv_2204_07831/SeparationExample.lean) (Section 3):
  - Example 6 & Proposition 1 converse failure (separation between Theorem 3 and Corollary 1 on $\mathbb{R} \times ((-\infty, -1] \cup [1, \infty))$): `ex6Set`, `isClosed_ex6Set`, `ex6Phi`, `ex6Psi`, `ex6_proximallyFWeaklyDominates`, `ex6_unique_commonBestProximityPt`, `ex6_commonBestProximityPt_eq`, `ex6_not_proximallyFDominates`, `exists_proximallyFWeaklyDominates_not_proximallyFDominates`
  - Intended-domain non-vacuity witnesses for Theorem 4, Theorem 5, and Corollary 1: `ex6_unique_commonBestProximityPt_of_injective_of_closed`, `existsUnique_commonFixedPt_half_id`, `existsUnique_commonBestProximityPt_cartesian_half_id`
