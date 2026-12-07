# An Alternative Proof for the Irreducibility of the $p$-th Cyclotomic Polynomial

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An alternative proof for the irreducibility of the $p$-th cyclotomic polynomial*
- **Author(s)**: Tom Moshaiov
- **Copyright**: Copyright © 2022 Tom Moshaiov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.15467 (`arXiv:2210.15467v1`); arXiv math.HO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical claims, equivalent reformulations, and proofs from `main.tex` (`arXiv:2210.15467v1`).

## Module Overview

- `Papers/arxiv_2210_15467.lean`: Public umbrella module re-exporting all formalized results.
- `Papers/arxiv_2210_15467/CirculantDetModPrime.lean`: Cyclic shift operator `circulantShiftPerm` on permutations of `Fin p`, sign and order-inversion invariance (`sign_circulantShiftPerm`, `orderInversions_circulantShiftPerm_of_last`), and Moshaiov's Claim on the determinant of a prime-order circulant matrix modulo $p$ (`circulant_det_mod_prime_mvPoly`, `circulant_det_mod_prime_zmod`, `circulant_det_mod_prime_int`, `circulant_det_charP`).
- `Papers/arxiv_2210_15467/KroneckerLemma.lean`: Kernel vector `rootOfUnityVec`, circulant determinant vanishing (`det_rowCirculant_int_eq_zero_of_sum_rootOfUnity`), Kronecker's Lemma via Fermat's Little Theorem (`kronecker_lemma_sum`, `kronecker_lemma_poly`), and the equivalence of its sum and polynomial formulations (`kronecker_lemma_equiv`).
- `Papers/arxiv_2210_15467/GaussTheorem.lean`: Complex roots of $\Phi_p$ (`isRoot_cyclotomic_prime_complex_iff`), irreducibility of $\Phi_p$ over $\mathbb{Z}[t]$ and $\mathbb{Q}[t]$ via Kronecker's Lemma and Gauss's Lemma (`irreducible_cyclotomic_prime_int`, `irreducible_cyclotomic_prime_rat`), Gauss's Theorem on the minimal polynomial of $e^{2\pi i / p}$ over $\mathbb{Q}$ (`minpoly_exp_two_pi_I_div_prime`, `rat_linear_relation_exp_two_pi_I_div_prime`, `gauss_theorem_equiv`), and non-vacuity checks for $p = 2, 3, 5$.

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Informal Role | Lean Declaration (`Papers.arxiv_2210_15467`) | Lean File | Status | Fidelity | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Claim (lines 53–59) & Proof of claim (lines 84–96) | Circulant determinant congruence $\det A \equiv \sum_{j=0}^{p-1} a_j^p \pmod p$ via permutation shift orbits | `circulantShiftPerm`, `orderInversions`, `circulantTerm`, `circulant_det_mod_prime_mvPoly`, `circulant_det_mod_prime_zmod`, `circulant_det_mod_prime_int`, `circulant_det_charP`, `matrix_circulant_det_mod_prime_int` | `CirculantDetModPrime.lean` | Formalized | Exact | Covers both $p = 2$ and odd prime $p$, plus inversion-count invariance |
| Lemma (Kronecker) (lines 65–69) & Proof of Lemma (lines 102–116) | Divisibility $p \mid \sum a_j$ / $p \mid f(1)$ when vanishing at primitive $p$-th root of unity | `rootOfUnityVec`, `rowCirculant_mulVec_rootOfUnityVec`, `det_rowCirculant_int_eq_zero_of_sum_rootOfUnity`, `kronecker_lemma_of_pow_eq_one`, `kronecker_lemma_sum`, `kronecker_lemma_poly`, `kronecker_lemma_equiv` | `KroneckerLemma.lean` | Formalized | Exact | Uses Claim and Fermat's Little Theorem; proves sum-vs-polynomial equivalence directly |
| Theorem (Gauss) (lines 75–78) & Proof of theorem (lines 122–130) | Irreducibility of $\Phi_p$ over $\mathbb{Z}[t]$ and $\mathbb{Q}[t]$, minimal polynomial of $e^{2\pi i / p}$ over $\mathbb{Q}$, and $\mathbb{Q}$-linear independence | `isRoot_cyclotomic_prime_complex_iff`, `not_exists_nonconst_mul_eq_cyclotomic_int`, `irreducible_cyclotomic_prime_int`, `irreducible_cyclotomic_prime_rat`, `minpoly_exp_two_pi_I_div_prime`, `minpoly_exp_two_pi_I_div_prime_eq_geomSum`, `rat_linear_relation_exp_two_pi_I_div_prime`, `gauss_theorem_equiv` | `GaussTheorem.lean` | Formalized | Exact | Deduces irreducibility from Kronecker's Lemma and Gauss's Lemma without circular Mathlib shortcuts; includes $p = 2, 3, 5$ witnesses |
