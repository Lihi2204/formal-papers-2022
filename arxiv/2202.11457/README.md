# Duality of Generalized Twisted Reed–Solomon Codes and Hermitian Self-Dual MDS or NMDS Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guanmin Guo, Ruihu Li, Yang Liu, and Hao Song, *"Duality of generalized twisted Reed-Solomon codes and Hermitian self-dual MDS or NMDS codes"* ([arXiv:2202.11457v1](https://arxiv.org/abs/2202.11457)).

## Source & Attribution

- **Title:** Duality of generalized twisted Reed-Solomon codes and Hermitian self-dual MDS or NMDS codes
- **Authors:** Guanmin Guo, Ruihu Li, Yang Liu, Hao Song
- **Source:** [https://arxiv.org/abs/2202.11457](https://arxiv.org/abs/2202.11457) (`arXiv:2202.11457v1`, `cs.IT` / `math.IT`, 2022)
- **Source License:** CC0 1.0 Universal Public Domain Dedication ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/), legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Adaptation Notice:** This repository contains an AI-authored Lean 4 formalization adapted from the source paper, provided without warranties (§5) and without any implied endorsement by the original authors.

## Formalization Notes

During formalization against `Duality_of_generalized_twisted_Reed-Solomon_codes.tex` (`arXiv:2202.11457v1`), four minor issues in the source paper's statements and proof steps were identified, verified with concrete counterexamples or witnesses, and sharply repaired:

1. **Corollary 3 (`Duality_of_generalized_twisted_Reed-Solomon_codes.tex:738-739`, `arXiv:2202.11457v1`):**
   The literal polynomial-set representation of `GTRS_{k,n}[α, 1, 1, k-1, η]^{⊥_E}` imposes the nonzero leading-coefficient constraint `g_{n-k-1} ≠ 0`, which excludes the zero codeword `0` as well as every codeword of lower degree (`deg g < n - k - 1`, such as `u = (u_1, ..., u_n)` when `n - k ≥ 2`).
   - **Verified counterexample:** `Papers.arxiv_2202_11457.counterexample_corollary3_nonzero_leading` (over `GaloisField 3 2` with `q = 3, n = 4, k = 1`).
   - **Sharp repair:** `Papers.arxiv_2202_11457.mem_euclideanDual_gtrsPlusCode_one` quantifies over all `g ∈ Polynomial.degreeLT F (n - k)` without restricting `g.coeff (n - k - 1)`.

2. **Theorem 4 (`Duality_of_generalized_twisted_Reed-Solomon_codes.tex:752-768`, `arXiv:2202.11457v1`):**
   The theorem statement omits the universal quantifier over `f` and imposes `g_{k-1} ≠ 0` on the dual polynomial `g`. Even on genuinely Hermitian self-dual codes (for example Table 1, Row 1 over `𝔽_{49}`), taking `f = 0` (or `f = 1` when `k ≥ 2`) forces `g_{k-1} = 0`.
   - **Verified counterexample:** `Papers.arxiv_2202_11457.counterexample_theorem4_nonzero_leading`.
   - **Sharp repair:** `Papers.arxiv_2202_11457.isHermitianSelfDual_gtrsPlusCode_iff` universally quantifies over all `f ∈ Polynomial.degreeLT F k` and existentially over all `g ∈ Polynomial.degreeLT F k`.

3. **Theorems 5 and 6 proof-step edge cases (`Duality_of_generalized_twisted_Reed-Solomon_codes.tex:906-1178`, `arXiv:2202.11457v1`):**
   The theorem statements themselves hold unconditionally as written (`Papers.arxiv_2202_11457.exists_hermitianSelfDual_mds_of_mem_affineCoset`, `Papers.arxiv_2202_11457.exists_hermitianSelfDual_mds_of_mem_scaledAffineCoset`). In Case (2) (`a ≠ 0`) of the paper's proof, however, the coefficients `A = k(ξ^{q+1} - 2ω)a_l + a` (eq. (23)) and `B = (k(1 - β_m^{q-1})a_l + a β_m^{q-1}) / β_m^{q-1}` (eq. (30)) can vanish (so Lemma 5's `q`-root count does not directly apply), when `q = 2` and `A = 0` (or `B = 0`) the unique root satisfies `1 + aη = 0` (so Theorem 4 does not apply), and proving the MDS minimum distance `n/2 + 1` requires choosing a root avoiding `-2a⁻¹` when `q ≥ 3`.
   - **Verified edge-case witnesses:** `Papers.arxiv_2202_11457.witness_theorem5_proof_A_eq_zero_q_three` (`GaloisField 3 2`) and `Papers.arxiv_2202_11457.witness_theorem5_proof_A_eq_zero_q_two` (`GaloisField 2 2`).
   - **Complete proof:** `HermitianSelfDualMDS.lean` handles `A = 0`, `B = 0`, `q = 2`, `q = 3`, `q = 4`, and `q ≥ 5` uniformly and establishes both Hermitian self-duality and `[n, n/2, n/2 + 1]` MDS parameters.

4. **Corollary 8 (`Duality_of_generalized_twisted_Reed-Solomon_codes.tex:1200-1206`, `arXiv:2202.11457v1`):**
   The `"Otherwise"` branch (`aη + 2 ≠ 0 → MDS`) holds unconditionally (`Papers.arxiv_2202_11457.isMDS_of_isHermitianSelfDual_add_mul_two_ne_zero_affineCoset`, `Papers.arxiv_2202_11457.isMDS_of_isHermitianSelfDual_add_mul_two_ne_zero_scaledAffineCoset`, as well as the equation-based forms `isMDS_of_add_mul_two_ne_zero_*`). However, the `aη + 2 = 0 → NMDS` branch fails when no `k`-element subset of evaluation points sums to `a / 2`: for `q = 7, k = 2, n = 4`, `α = (0, 1, 2, 5) ∈ 𝔽_7 ⊆ 𝔽_{49}`, and `η = 5`, all hypotheses of Theorem 5 and `aη + 2 = 0` are satisfied, yet the code is Hermitian self-dual and MDS rather than NMDS.
   - **Verified counterexample:** `Papers.arxiv_2202_11457.counterexample_corollary8_nmds`.
   - **Sharp repair:** Under `aη + 2 = 0` and `(2 : F) ≠ 0`, `gtrsPlusCode α v k η` is NMDS if and only if `∃ s : Finset ι, s.card = k ∧ 2 * ∑ i ∈ s, α i = a` (`Papers.arxiv_2202_11457.isNMDS_iff_exists_two_mul_sum_eq_of_add_mul_two_eq_zero`), and MDS otherwise (`Papers.arxiv_2202_11457.isMDS_iff_forall_two_mul_sum_ne_of_add_mul_two_eq_zero`).

## Module Structure & Paper Mapping

| Module | Paper Section | Key Lean Declarations (`Papers.arxiv_2202_11457.*`) |
| :--- | :--- | :--- |
| `Defs.lean` | §2, Defs 1–3, §3.1, §3.4 | `euclideanDualCode`, `hermitianInner`, `hermitianDualCode`, `IsHermitianSelfOrthogonalCode`, `IsHermitianSelfDualCode`, `twistedPolys`, `gtrsCode`, `IsAlmostMDSCode`, `IsNearMDSCode`, `gtrsPlusCode`, `gtrsHookTwistMatrix`, `affineCoset`, `scaledAffineCoset` |
| `EuclideanDual.lean` | §3.1 (Eq. (11), Thms 1–2) | `vandermonde_mul_reversal_mul_transpose_vandermonde_mul_diag`, `isGeneratorMatrix_euclideanDual_of_subgroup`, `gtrsHookTwistMatrix_dual_eq`, `isMonomialEquivalent_euclideanDual_gtrsCode_of_subgroup` |
| `PlusGTRSDual.lean` | §§3.2–3.3 (Lemmas 1–3, Remarks 1–2, Cor 3, Thm 4) | `isMDS_gtrsPlusCode_iff`, `isNMDS_gtrsPlusCode_iff`, `isMDS_or_isNMDS_gtrsPlusCode`, `euclideanDual_gtrsPlusCode`, `euclideanDual_gtrsPlusCode_of_subgroup`, `mem_euclideanDual_gtrsPlusCode_one`, `isHermitianSelfDual_gtrsPlusCode_iff` |
| `FiniteFieldLemmas.lean` | §3.4 (Lemmas 4–5 & bridges) | `add_q_pow_eq_pow_succ_of_primitive`, `natCard_pow_add_pow_pred_add_one_eq`, `exists_pow_add_pow_pred_add_one_eq_zero_ne_two`, `twistedPlusPoly_frobenius_eval`, `twistedPlusPoly_comp_affine_div`, `not_mul_eq_neg_one_of_pow_q_eq_neg_and_fixed`, `two_mul_sum_eq_of_twisted_eq_zero` |
| `HermitianSelfDualMDS.lean` | §3.4 (Thms 5–6, Remark 3, Cors 7–8) | `exists_hermitianSelfDual_mds_of_mem_affineCoset`, `exists_hermitianSelfDual_mds_of_mem_scaledAffineCoset`, `not_isSelfDual_gtrsPlusCode_of_sum_eq_zero_and_sq_eq`, `isMDS_of_isHermitianSelfDual_sum_eq_zero_affineCoset`, `isMDS_of_isHermitianSelfDual_sum_eq_zero_scaledAffineCoset`, `isMDS_of_isHermitianSelfDual_add_mul_two_ne_zero_affineCoset`, `isMDS_of_isHermitianSelfDual_add_mul_two_ne_zero_scaledAffineCoset`, `isNMDS_iff_exists_two_mul_sum_eq_of_add_mul_two_eq_zero` |
| `Examples.lean` | §3.4 (Example 1 / Table 1, counterexamples, witnesses) | `exists_primitive_f49`, `example1_table1_row1`–`example1_table1_row6`, `counterexample_corollary3_nonzero_leading`, `counterexample_theorem4_nonzero_leading`, `counterexample_corollary8_nmds`, `witness_theorem5_proof_A_eq_zero_q_three`, `witness_theorem5_proof_A_eq_zero_q_two`, `witness_theorem1_subgroup`, `witness_theorem2_subgroup`, `witness_theorem4_table1_row1` |

## Verification

Build and verify the formalization with:

```bash
lake build
```
