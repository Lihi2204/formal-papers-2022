# Formalization of *On homogeneity of $\mathbb N^\tau$* (`arXiv:2205.07105`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: A. Karassev, E. Shchepin, V. Valov, *"On homogeneity of $\mathbb N^\tau$"*, `arXiv:2205.07105` (CC BY 4.0, https://arxiv.org/abs/2205.07105).

None.

## Source & Attribution

- **Title**: *On homogeneity of $\mathbb N^\tau$*
- **Author(s)**: A. Karassev, E. Shchepin, V. Valov
- **Copyright**: Copyright © 2022 A. Karassev, E. Shchepin, V. Valov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.07105 (`arXiv:2205.07105v1`); arXiv math.GN (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of A. Karassev, E. Shchepin, and V. Valov, *"On homogeneity of $\mathbb N^\tau$"* (`arXiv:2205.07105`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, intermediate claims, lemmas, main theorems, corollaries, and supporting topological prerequisites (Pollard's homeomorphism extension theorem on zero-dimensional Polish nowhere locally compact spaces, Michael's zero-dimensional selection theorem, and Chigogidze's compact-metric extension theorem) are proved from first principles on canonical `Mathlib` and `PaperLib` carriers.

## Main Results Formalized

| Paper Reference | Lean Declaration (`Papers.arxiv_2205_07105.*`) | Summary |
|:--- |:--- |:--- |
| Section 1 (line 165) | `not_exists_homeomorph_extending_of_isGδ_ne`, `exists_closed_isNowhereDense_homeomorph_not_extendable_aleph1` | Sharpness obstruction on $\mathbb{N}^{\aleph_1}$: homeomorphic closed nowhere dense subsets ($G_\delta$ vs. non-$G_\delta$) with no extending autohomeomorphism |
| Theorem 1.1 | `exists_homeomorph_prod_extending_isCompact_of_hasZeroDimCompactification`, `exists_homeomorph_prod_extending_isCompact` | Fiber-preserving homeomorphism extension between compact subsets of $Y \times \mathbb{N}^I$ ($Y$ zero-dimensional Tychonoff, $I$ infinite) |
| Corollary 1.2 | `exists_homeomorph_piNat_extending_isCompact` | Homeomorphism extension between compact subsets of $\mathbb{N}^I$ ($I$ infinite), deduced from Theorem 1.1 at $Y = \mathrm{PUnit}$ |
| Title Theorem | `isTopologicallyHomogeneous_piNat`, `isNHomogeneous_piNat` | Topological homogeneity and $n$-homogeneity of $\mathbb{N}^I$ for every infinite index type $I$ |
| Lemma 2.1 | `exists_homeomorph_prod_piNat_extending_isCompact`, `exists_homeomorph_prod_countable_extending_isCompact` | Countable-power fibered extension via Michael's selection theorem, Pollard's extension theorem, and compact-metric extension |
| Lemma 2.2 | `exists_countable_isAdmissible_mem` | Every coordinate $\alpha \in A$ lies in a countable $f$-admissible subset |
| Claim 2.3 | `exists_countable_factorization`, `exists_countable_factorization_pair` | Countable coordinate factorization of continuous maps on compact subsets of $Y \times \mathbb{N}^A$ |
| Section 2 (line 282) | `isAdmissible_iUnion`, `isAdmissible_sUnion` | Closure of $f$-admissible coordinate subsets under arbitrary unions |

## Module Map

- [`Papers/arxiv_2205_07105.lean`](Papers/arxiv_2205_07105/): Root module re-exporting all paper files.
- [`Papers/arxiv_2205_07105/AdmissibleSubsets.lean`](Papers/arxiv_2205_07105/AdmissibleSubsets.lean): Coordinate/product projections, $f$-admissible subsets, Claim 2.3, Lemma 2.2, and arbitrary unions of $f$-admissible subsets.
- [`Papers/arxiv_2205_07105/CountablePower.lean`](Papers/arxiv_2205_07105/CountablePower.lean): Lemma 2.1 for `X × (ℕ → ℕ)` and countably infinite `X × (I → ℕ)`.
- [`Papers/arxiv_2205_07105/TransfiniteTower.lean`](Papers/arxiv_2205_07105/TransfiniteTower.lean): Inverse-limit gluing of compatible fibered autohomeomorphisms, successor countable extension, and transfinite induction along `(Cardinal.mk A).ord`.
- [`Papers/arxiv_2205_07105/MainTheorem.lean`](Papers/arxiv_2205_07105/MainTheorem.lean): Theorem 1.1, Corollary 1.2, homogeneity and $n$-homogeneity of `I → ℕ`, the Section 1 $\mathbb{N}^{\aleph_1}$ sharpness counterexample, and joint non-vacuity witnesses (`witness_theorem_1_1_uncountable`, `witness_corollary_1_2_uncountable`, `witness_lemma_2_1`, `witness_lemma_2_2_admissible`).
- Reusable topological prerequisites in `PaperLib`:
  - `PaperLib.Topology.ZeroDimBaire.PollardExtension`: nowhere locally compact spaces, Alexandrov--Urysohn characterization of Baire space, and Pollard's homeomorphism extension theorem.
  - `PaperLib.Topology.ZeroDimBaire.ZeroDimSelection`: zero-dimensional Hausdorff compactifications, Michael's zero-dimensional selection theorem, compact-metric extension on zero-dimensional spaces, and bilateral uniform metric on `Homeomorph.UniformBilateral`.
  - `PaperLib.Topology.Homeomorph.Homogeneous`: topological homogeneity (`IsTopologicallyHomogeneous`) and $n$-homogeneity (`IsNHomogeneous`).
