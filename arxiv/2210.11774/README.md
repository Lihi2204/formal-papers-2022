# Left ideal LRPC codes and a ROLLO-type cryptosystem based on group algebras (`arXiv:2210.11774v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Left ideal LRPC codes and a ROLLO-type cryptosystem based on group algebras*
- **Author(s)**: Martino Borello, Paolo Santonastaso, Ferdinando Zullo
- **Copyright**: Copyright © 2022 Martino Borello, Paolo Santonastaso, Ferdinando Zullo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.11774 (`arXiv:2210.11774v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of *Left ideal LRPC codes and a ROLLO-type cryptosystem based on group algebras* (`arXiv:2210.11774v1`) inside `namespace Papers.arxiv_2210_11774`. All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms.

Every compiled definition, remark, proposition, theorem, and algebraic construction from Sections 1–4 of `arXiv:2210.11774v1` is formalized on canonical Mathlib, `TauCeti`, and `PaperLib` carriers (`MonoidAlgebra K G`, `Matrix`, `Matrix.circulant`, `Submodule` multiplication `E_sub * F_sub`, `TauCeti.LinearCode`, `RankMetric.colSupport`, `RankMetric.rankWeight`, `TauCeti.IsQuasiCyclicCode`, `GaloisField`, `Equiv.Perm (Fin 3)`). For the ROLLO-I Key-Encapsulation Mechanism (Section 4), the algebraic key-generation, encapsulation, and decapsulation identities, the concrete algebraic Rank Support Recovery (RSR) subspace intersection operator (`rsrSubspace`), and end-to-end key recovery (`rolloDecap_rsrSubspace_eq`, `rolloDecap_recovers_key`) under syndrome saturation and unique basis intersection are proved alongside concrete finite-field witnesses over $\mathbb{F}_4 / \mathbb{F}_2$ and $\mathbb{F}_8 / \mathbb{F}_2$ on $S_3$ (`exists_rollo_s3_gf4_witness`, `exists_rollo_s3_gf8_rsr_witness`), and Problem 4.1 is characterized structurally via the equivalence `isROLLOSystematicElement_iff_isLeftIdealLRPCCode`.

## Module Map

| Source section | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Umbrella entrypoint | [`Papers/arxiv_2210_11774.lean`](Papers/arxiv_2210_11774/) | Re-exports all four paper modules |
| Section 2 (Def. 2.1, Rem. 2.2, Prop. 2.3) | [`LeftIdealMatrix.lean`](Papers/arxiv_2210_11774/LeftIdealMatrix.lean) | $\Psi : K^n \simeq_K K[G]$ (`psiLinearEquiv`), $\mathcal{LIM}(a)$ (`leftIdealMatrix`), principal left-ideal correspondence (`map_psiLinearEquiv_generatedBy_leftIdealMatrix_eq_span`), vector-matrix multiplication identity, algebra embedding (`leftIdealMatrixAlgHom`), invertibility (`isUnit_iff_isUnit_leftIdealMatrix`), and row/column/entry-set permutation invariance |
| Section 3 (Def. 3.1, Def. 3.2, Thm. 3.3) | [`LeftIdealLRPC.lean`](Papers/arxiv_2210_11774/LeftIdealLRPC.lean) | `IsLRPCCode`, `IsLeftIdealLRPCCode`, full-rank and $(\lambda, n, 2n)$ parameter theorems (`isLRPCCode_leftIdealCodeFin`), systematic parity-check matrix existence & uniqueness (`checkedBy_leftIdealParityCheckMatrix_systematic`, `eq_transpose_leftIdealMatrix_of_checkedBy_fromCols_one_eq`), combined Theorem 3.3 (`leftIdealLRPCCode_params_and_systematic`, `leftIdealLRPCCodeFin_params_and_systematic`), and forced left invertibility of systematic representations (`eq_mul_inv_of_checkedBy_leftIdealParityCheckMatrix_eq_one`) |
| Section 4 (ROLLO-I KEM, RSR, Problem 4.1) | [`RolloKEM.lean`](Papers/arxiv_2210_11774/RolloKEM.lean) | ROLLO-I `KeyGen`/`Encap`/`Decap` (`IsROLLOSecretKey`, `rolloPublicKey`, `IsROLLOError`, `rolloEncapCiphertext`, `rolloDecapSyndrome`), syndrome containment in `E_sub * F_sub` (`colSupport_rolloDecapSyndrome_le_mul`), concrete algebraic RSR subspace intersection (`rsrSubspace`, `rolloDecap_rsrSubspace_eq`, `rolloDecap_recovers_key`), and Problem 4.1 structural equivalence (`isROLLOSystematicElement_iff_isLeftIdealLRPCCode`) |
| Section 4 (cyclic specialization & finite-field witnesses) | [`CyclicAndWitness.lean`](Papers/arxiv_2210_11774/CyclicAndWitness.lean) | Circulant equivalence for cyclic groups (`leftIdealParityCheckMatrix_cyclic_eq_fromCols_circulant`, `fromCols_circulant_eq_leftIdealParityCheckMatrix_cyclic`), blockwise quasi-cyclic invariance (`mem_leftIdealCode_cyclic_blockShift`) and canonical `TauCeti.IsQuasiCyclicCode 2` bridge (`isQuasiCyclicCode_two_leftIdealCodeInterleaved`), non-abelian/non-cyclic $S_3$, and joint finite-field witnesses over $\mathbb{F}_4 / \mathbb{F}_2$ (`exists_rollo_s3_gf4_witness`) and $\mathbb{F}_8 / \mathbb{F}_2$ (`exists_rollo_s3_gf8_rsr_witness`) with $g(0) = 1_{S_3}$ |
