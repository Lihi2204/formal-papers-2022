# Joint Spectrum Shrinking Maps on Projections (`arXiv:2212.12895v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Joint spectrum shrinking maps on projections*
- **Author(s)**: Wenhua Qian, Dandan Xiao, Tanghong Tao, Wenming Wu, Xin Yi
- **Copyright**: Copyright © 2022 Wenhua Qian, Dandan Xiao, Tanghong Tao, Wenming Wu, Xin Yi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.12895 (`arXiv:2212.12895v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes all results of Wenhua Qian, Dandan Xiao, Tanghong Tao, Wenming Wu, and Xin Yi, *"Joint spectrum shrinking maps on projections"* (`arXiv:2212.12895v1`), on a finite-dimensional complex Hilbert space `H`:

1. **Lattice isomorphism and pairwise joint-spectrum preservation (`3 ≤ finrank ℂ H`, Theorem 1.1)**: Any surjective map `φ : StarProj H → StarProj H` shrinking the joint spectrum of every pair of orthogonal projections fixes `0` and `1`, preserves projection rank and Grassmann strata, is a lattice automorphism, preserves pairwise joint spectra, and is induced by an orthonormal basis `α`, a basis `β`, and a ring automorphism `f : ℂ ≃+* ℂ` via `(φ P)(H) = {f̂(P ξ) | ξ ∈ H}`. In dimension `2`, a surjective map preserves pairwise joint spectra if and only if it is bijective and fixes `0` and `1` (Remark 2.9).
2. **Unitary and antiunitary rigidity for `k ≥ 3` projections (`3 ≤ finrank ℂ H`, Theorem 1.2)**: A surjective map `φ : StarProj H → StarProj H` shrinks (equivalently, preserves) the joint spectrum of any `k₀ ≥ 3` (equivalently, all `k ≥ 3`) orthogonal projections if and only if `φ(P) = U^* P U` for a unitary or antiunitary operator `U` on `H`.
3. **Semilinear characterization on rank-one projections (`3 ≤ n = finrank ℂ H`, Theorem 1.3)**: A surjective map `ϕ : GrassmannProj H 1 → GrassmannProj H 1` preserves the joint spectrum of any `n` rank-one projections if and only if `(ϕ P)(H) = {f̂(P ξ) | ξ ∈ H}` for an orthonormal basis `α`, a basis `β`, and a ring automorphism `f : ℂ ≃+* ℂ`. For `m < n`, every map on `GrassmannProj H 1` preserves `m`-tuple rank-one joint spectra.
4. **Unitary and antiunitary rigidity on rank-one projections (`3 ≤ n = finrank ℂ H`, Theorem 1.4)**: A surjective map `ϕ : GrassmannProj H 1 → GrassmannProj H 1` shrinks (equivalently, preserves) the joint spectrum of any `k₀ ≥ n + 1` (equivalently, all `k ≥ n + 1`) rank-one projections if and only if `ϕ(P) = U^* P U` for a unitary or antiunitary operator `U` on `H`. A `3`-dimensional counterexample (Remark 4.7) confirms that `n`-tuple rank-one joint-spectrum preservation does not force orthogonality preservation.

## Module Map

- `Papers/arxiv_2212_12895.lean`: Root umbrella module re-exporting all six formalization modules.
- `Papers/arxiv_2212_12895/Defs.lean`: Projection spaces `StarProj` and `GrassmannProj`, lattice operations, `k`-tuple joint-spectrum shrinking and preserving predicates, and `inducedProjMap`.
- `Papers/arxiv_2212_12895/LatticeIso.lean`: Rank invariance, codimension-one order reflection, bijectivity, lattice-isomorphism identities, and pairwise joint-spectrum preservation (Lemma 2.1–Theorem 2.8).
- `Papers/arxiv_2212_12895/SemilinearChar.lean`: Two-dimensional characterization (Remark 2.9) and semilinear basis characterization for `3 ≤ finrank ℂ H` (Lemma 2.10–Remark 2.18 and Theorem 1.1).
- `Papers/arxiv_2212_12895/UnitaryRigidity.lean`: Orthogonality preservation for `3`-tuple shrinking maps (Lemma 3.1), basis normalization (Remark 3.2), rigidity of `f : ℂ ≃+* ℂ` (Lemma 3.3), and unitary/antiunitary realization of `inducedProjMap`.
- `Papers/arxiv_2212_12895/RankOnePreserving.lean`: Joint spectrum of `m ≤ n` rank-one projections (Lemma 4.1), spanning-rank invariance (Lemmas 4.2–4.4), extension to `StarProj H`, and semilinear characterization on `GrassmannProj H 1` (Theorem 1.3).
- `Papers/arxiv_2212_12895/RankOneRigidity.lean`: Full `TFAE` unitary/antiunitary rigidity for `k ≥ 3` general projections (Theorem 1.2), orthogonality and orthogonal-sum preservation for `(n + 1)`-tuple rank-one shrinking maps (Lemmas 4.5–4.6), rigidity for `k ≥ n + 1` rank-one projections (Theorem 1.4), and the `3`-dimensional sharpness and non-vacuity witnesses (Remark 4.7).

### Reusable Spectral-Theory Foundations (`PaperLib`)

- `PaperLib/Analysis/Spectral/JointSpectrum/Basic.lean`: Joint spectrum in unital algebras (`Algebra.jointSpectrum`), unitary and antiunitary conjugation of bounded operators, and joint-spectrum invariance.
- `PaperLib/Analysis/Spectral/JointSpectrum/ProjectionLattice.lean`: Range, rank, lattice join/meet, indexed suprema/infima, De Morgan dualities, and rank-one/codimension-one decompositions of orthogonal projections.
- `PaperLib/Analysis/Spectral/JointSpectrum/TwoProjections.lean`: Invertibility criteria for `P`, `P + Q`, `P - Q`, and `∑ i, P i`, explicit pairwise joint spectrum of orthogonal projections, and `3`-dimensional witnesses.

## Theorem Correspondence

| Paper Result (`arXiv:2212.12895v1`) | Lean Declaration (`Papers.arxiv_2212_12895`) |
| --- | --- |
| Lemma 2.1 | `map_one_of_isJointSpectrumShrinking`, `map_zero_of_isJointSpectrumShrinking` |
| Lemma 2.2 | `projJoinS_map_eq_one_of_isJointSpectrumShrinking` |
| Lemma 2.3 | `projJoinS_and_projMeetS_map_of_isJointSpectrumShrinking` |
| Lemma 2.4 | `projRank_map_eq_of_projRank_eq`, `projRank_map_eq_of_isJointSpectrumShrinking`, `image_projRank_eq_of_isJointSpectrumShrinking` |
| Lemma 2.5 | `le_of_map_le_of_projRank_eq_finrank_sub_one`, `codimOneMap_bijective`, `bijOn_codimOne_of_isJointSpectrumShrinking`, `codimOneEquiv` |
| Proposition 2.6 | `eq_projIInfS_codimOneEquiv_symm`, `bijective_of_isJointSpectrumShrinking` |
| Corollary 2.7 | `shrinkingEquiv_symm_eq_projIInfS_of_codimOne`, `shrinkingEquiv_symm_mono`, `shrinkingEquiv_symm_projMeetS`, `shrinkingEquiv_symm_projJoinS` |
| Theorem 2.8 | `isJointSpectrumPreserving_two_of_isJointSpectrumShrinking` |
| Remark 2.9 | `isJointSpectrumPreserving_two_of_finrank_eq_two`, `isJointSpectrumPreserving_two_iff_of_finrank_eq_two` |
| Lemma 2.10 | `map_rankOneStarProj_add_eq_rescaled`, `rescaledBasis` |
| Remark 2.11 | `inducedScalarMap`, `inducedScalarMap_zero`, `inducedScalarMap_one`, `inducedScalarMap_bijective` |
| Lemma 2.12 | `map_rankOneStarProj_zero_add_smul` |
| Lemma 2.13 | `inducedScalarMap_add`, `inducedScalarMap_mul`, `inducedRingAut` |
| Corollary 2.14 | `map_rankOneStarProj_add_smul` |
| Lemma 2.15 | `map_rankOneStarProj_perm_add_sum` |
| Corollary 2.16 | `map_rankOneStarProj_sum` |
| Definition 2.17 | `semilinearBasisEquiv` |
| Remark 2.18 | `inducedProjMap`, `inducedProjEquiv`, `projRank_inducedProjMap`, `inducedProjMap_projJoinS`, `inducedProjMap_projMeetS`, `isJointSpectrumPreserving_two_inducedProjMap` |
| Theorem 1.1 | `tfae_of_surjective_finrank_ge_three`, `tfae_inducedProjMap_of_surjective_finrank_ge_three` |
| Lemma 3.1 | `preserves_orthogonality_of_isJointSpectrumShrinking_three`, `pairwise_orthogonal_of_inducedProjMap_preserves_orth` |
| Remark 3.2 | `norm_eq_of_inducedProjMap_preserves_orth`, `orthonormalBasis_of_inducedProjMap_preserves_orth` |
| Lemma 3.3 | `ringAut_eq_id_or_conj_of_inducedProjMap_preserves_orth`, `ringAut_eq_id_or_conj_of_inducedProjMap_shrinking_three` |
| Theorem 1.2 | `tfae_three_of_surjective_finrank_ge_three`, `tfae_three_starProj_of_surjective_finrank_ge_three` |
| Section 4 opening (`m < n`) | `jointSpectrum_rankOne_eq_univ_of_lt_finrank`, `isJointSpectrumPreservingRankOne_of_lt_finrank` |
| Lemma 4.1 | `jointSpectrum_rankOne_finrank_of_projISupS_ne_one`, `jointSpectrum_rankOne_finrank_of_projISupS_eq_one` |
| Lemma 4.2 | `projRank_projISupS_map_eq_iff_of_isJointSpectrumPreservingRankOne`, `bijective_of_isJointSpectrumPreservingRankOne` |
| Lemma 4.3 | `projRank_projISupS_map_eq_of_isJointSpectrumPreservingRankOne` |
| Lemma 4.4 | `le_projISupS_map_iff_of_isJointSpectrumPreservingRankOne`, `projISupS_map_eq_iff_of_isJointSpectrumPreservingRankOne` |
| Theorem 1.3 | `extendRankOneMap`, `tfae_rankOne_of_surjective_finrank_ge_three`, `tfae_inducedRankOneProjMap_of_surjective_finrank_ge_three` |
| Lemma 4.5 | `preserves_orthogonality_of_isJointSpectrumShrinkingRankOne_succ` |
| Lemma 4.6 | `le_sum_map_of_isJointSpectrumShrinkingRankOne_succ`, `sum_map_eq_of_isJointSpectrumShrinkingRankOne_succ` |
| Theorem 1.4 | `tfae_rankOne_more_of_surjective_finrank_ge_three`, `tfae_rankOne_more_starProj_of_surjective_finrank_ge_three` |
| Remark 4.7 | `remark_rankOne_nTuple_not_orthogonal` |

## Formalization Notes

None.

Every compiled theorem, lemma, proposition, corollary, and remark in `arXiv:2212.12895v1` is formalized and proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Joint-hypothesis non-vacuity for Theorems 1.1–1.4 on `EuclideanSpace ℂ (Fin 3)` is certified by `Papers.arxiv_2212_12895.exists_nontrivial_jointSpectrum_maps_fin_three`.
