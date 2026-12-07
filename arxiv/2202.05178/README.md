# Semidirect Product Key Exchange: the State of Play (`arXiv:2202.05178v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Semidirect Product Key Exchange: the State of Play*
- **Author(s)**: Christopher Battarbee, Delaram Kahrobaei, Siamak Shahandashti
- **Copyright**: Copyright © 2022 Christopher Battarbee, Delaram Kahrobaei, Siamak Shahandashti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.05178v1 (`arXiv:2202.05178v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the algebraic constructions, protocols, proposed platforms, and cryptanalytic attacks presented in Christopher Battarbee, Delaram Kahrobaei, and Siamak Shahandashti, *Semidirect Product Key Exchange: the State of Play* (`arXiv:2202.05178v1`). Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2202_05178`, reusing canonical carriers from `Mathlib` (`SemidirectProduct`, `MonoidAlgebra`, `FreeGroup`, `Subgroup.lowerCentralSeries`, `MinTropical`, `Matrix`, `Matrix.GeneralLinearGroup`, `alternatingGroup`), `Cslib` (`Cslib.Algorithms.StatefulProcesses.DiffieHellman`), and `CslibFrontier` (`Cslib.BitString`).

## Modules & Main Results

| Source Section (`main.tex`) | Module | Key Declarations |
| :--- | :--- | :--- |
| §1.1 Diffie-Hellman (`main.tex:32-43`) | `Semidirect.lean`, `CryptoBridges.lean` | `dhke_key_agreement_nat`, `dhke_key_agreement_int`, `dhke_zmod_correct` |
| §1.2.1 & §2 Semidirect product & holomorph (`main.tex:48-55`, `89`) | `Semidirect.lean` | `RightSemidirectProduct`, `RightGroupSemidirect`, `rightGroupSemidirectEquiv`, `Holomorph`, `EndoSemidirect`, `sdpkePower`, `sdpkePowerPos`, `holomorph_pow_eq`, `endoSemidirect_pow_succ` |
| §1.2.2 SDPKE (`main.tex:57-75`) | `Semidirect.lean` | `sdpke_key_agreement_semigroup`, `sdpke_key_agreement`, `sdpke_prod_chain`, `sdpke_id_eq`, `sdpke_id_ne_dhke` |
| §1.2.3 MR encryption & ElGamal (`main.tex:77-86`) | `Semidirect.lean`, `CryptoBridges.lean` | `mrPublicKey`, `mrEncrypt`, `mrDecrypt`, `mr_decryption_correct`, `elGamal_decryption_correct`, `mr_id_ne_elGamal` |
| §2.1 Matrices over group rings & `GL(r, K)` (`main.tex:91-96`) | `Platforms.lean` | `HabeebPlatform`, `habeeb_groupRing_finrank`, `conjAut`, `conjugation_sdpke_closed_form`, `conjugation_sdpke_shared_key`, `conjugation_commute_degenerate`, `mr_gl_correct` |
| §2.2 Free nilpotent `p`-groups (`main.tex:98-100`) | `Platforms.lean` | `finite_pGroup_isNilpotent`, `FreeNilpotentPGroup`, `freeNilpotentPGroup_isNilpotent`, `freeNilpotentPGroup_nilpotencyClass_le`, `freeNilpotentPGroup_pow_eq_one`, `freeNilpotentPGroup_isPGroup`, `freeNilpotentPGroup_finite`, `freeNilpotentPGroup_exists_orderOf_sq` |
| §2.3 & §3.1 Tropical algebras & monotonicity (`main.tex:104-110`, `125`) | `Platforms.lean` | `TropicalMatrix`, `adjointMul`, `adjointMul_assoc`, `adjointMul_add_left`, `adjointMul_add_right`, `adjointMul_not_distrib_real`, `tropicalAdjointAction`, `tropical_adjoint_sdpke_agreement`, `tropicalExchangeSeq_antitone` |
| §2.4 MAKE (`main.tex:111-116`) | `Platforms.lean` | `makeEndo`, `makeExchangeValue`, `makeActingSemigroup`, `makeRightAction`, `make_sdpke_eq`, `make_semidirect_pow`, `make_key_agreement` |
| §2.5 MOBS (`main.tex:117-119`) | `Platforms.lean` | `BitStringSemiring`, `bitStringPermEquiv`, `mobsPermAut`, `mobsPermAut_orderOf` |
| §3.2 Representations (`main.tex:127-129`) | `DimensionAttack.lean` | `cayleyGroupRep`, `cayley_faithful_group_rep`, `cayleySemigroupRep`, `cayley_faithful_semigroup_rep` |
| §3.3 Dimension Attack, MR break & Janusz bound (`main.tex:130-148`) | `DimensionAttack.lean` | `dimension_attack_spanning_prefix`, `dimension_attack_key_recovery`, `dimension_attack_breaks_sdpke`, `dimension_attack_breaks_mr`, `dimension_attack_breaks_mr_gl`, `janusz_faithful_rep_dim_lower_bound`, `freeNilpotentPGroup_rep_dim_lower_bound` |
| §3.4.1 MAKE cryptanalysis & group-ring embedding (`main.tex:150-162`) | `TelescopingAttack.lean` | `monico_identity_repaired`, `make_telescoping_eq`, `make_recover_conjugate`, `makeVec`, `makeL`, `matrix_pow_linear_comb`, `make_cayley_hamilton_vector`, `makeL_kernel_shift`, `make_key_recovery`, `groupRingToMatrix`, `matrixGroupRingEmbed`, `make_over_groupRing_key_recovery` |
| §3.4.2 General telescoping attack (`main.tex:163-171`) | `TelescopingAttack.lean` | `sdpke_telescoping_eq_semigroup`, `sdpke_telescoping_eq`, `telescoping_unique_of_isRightCancelMul`, `telescoping_unique_in_group`, `telescoping_nonunique_in_mobs` |
| §3.4.3 Generalized telescoping & MOBS (`main.tex:172-180`) | `TelescopingAttack.lean` | `generalized_telescoping_attack_semigroup`, `generalized_telescoping_attack`, `mobs_telescoping_eq`, `mobs_perm_recovery`, `leftPrincipalIdeal`, `sum_card_telescopingSolutions_eq_card`, `exists_many_telescopingSolutions` |
| Intended-domain witnesses | `Witnesses.lean` | `witness_holomorph_nonabelian`, `witness_conjugation_noncommuting`, `witness_freeNilpotentPGroup`, `witness_tropical_adjoint`, `witness_make_noninvertible`, `witness_mobs_separating` |

## Formalization Notes

1. **Monico's MAKE identity (`main.tex:154`, `arXiv:2202.05178v1`)**: The displayed identity
   `H^n A H^n + ∑_{i=0}^{n-1} H^i M H^i = H A H + M` (with `A = ∑_{i=0}^{n-1} H^i M H^i`)
   contains a typographical `A` in place of `M` in the leading term `H^n A H^n`.
   `Papers.arxiv_2202_05178.monico_literal_identity_false` exhibits a concrete counterexample
   in `M_2(ℤ_5)` with invertible `H = I`, `M = I`, and `n = 2`, while
   `Papers.arxiv_2202_05178.monico_identity_repaired` proves the intended identity
   `H^n M H^n + ∑_{i=0}^{n-1} H^i M H^i = H A H + M` (matching `main.tex:156` at `H₁ = H₂ = H`).

2. **Identity-automorphism specialization (`main.tex:73` and `main.tex:86`, `arXiv:2202.05178v1`)**:
   The text remarks that taking `φ = id` recovers Diffie-Hellman key exchange and classical ElGamal
   as special cases. Under the SDPKE exponentiation formula (`main.tex:54`), setting `φ = id`
   produces `A = g^x`, `B = g^y`, and shared key `K = B A = g^(x + y)` (proved in
   `Papers.arxiv_2202_05178.sdpke_id_eq` and `Papers.arxiv_2202_05178.mr_id_eq`), rather than
   Diffie-Hellman's `g^(x * y)` or ElGamal's `g^(n * r)`.
   `Papers.arxiv_2202_05178.sdpke_id_ne_dhke` and `Papers.arxiv_2202_05178.mr_id_ne_elGamal`
   witness that these values differ in `(ℤ_7)ˣ` at `g = 2`, `x = n = 1`, `y = r = 2`.

3. **Composition order in the semidirect product and holomorph (`main.tex:50-52`, `arXiv:2202.05178v1`)**:
   For `(g, h)(g', h') = (ρ(h')(g) g', h h')` and `(g, φ)(h, ψ) = (ψ(g) h, φ ∘ ψ)` to be
   associative, `ρ` must act on the right (`ρ(h₁ h₂)(g) = ρ(h₂)(ρ(h₁)(g))`) and `∘` must be
   diagrammatic left-to-right composition (`(MulAut G)ᵐᵒᵖ`). Under standard right-to-left function
   composition, `Papers.arxiv_2202_05178.holomorph_right_to_left_not_assoc` proves associativity
   fails on `S_3`. With diagrammatic composition, `RightGroupSemidirect` and `Holomorph` form
   groups isomorphic to Mathlib's `SemidirectProduct` (`rightGroupSemidirectEquiv`).
