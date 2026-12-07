# A New Perspective on the Fictitious Space Lemma (`arXiv:2207.03865`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies encountered when formalizing Xavier Claeys, *"A new perspective on the fictitious space lemma"* (`arXiv:2207.03865v1`, `main.tex`). Each item below is accompanied by a compiling Lean counterexample on genuine Hilbert-space operators satisfying all stated standing and local assumptions of the corresponding result, together with the amended statement.

### 1. Uniform coercivity of `B` in Section 2 and Lemma 2.1

- **Source location**: `main.tex` (`arXiv:2207.03865v1`), Section 2, lines 155–192 (Eq. (4), Eq. (5), and Lemma 2.1).
- **Note**: Section 2 assumes that `B : V → V` is continuous and self-adjoint (lines 158–159) — and tacitly positive definite so that `(·, ·)_B` and `‖·‖_B` behave as a scalar product and norm — and then defines the bounded weighted pseudoinverse `R†_B : H → V` via Eq. (4) and states `R B⁻¹ R* = ((R†_B)* B R†_B)⁻¹` in Lemma 2.1 (line 183). In finite dimensions, self-adjointness and pointwise positive definiteness (`∀ v ≠ 0, 0 < Re ⟪B v, v⟫`) automatically yield uniform coercivity and bounded invertibility of `B`. On an infinite-dimensional Hilbert space `V`, however, boundedness, self-adjointness, and strict pointwise positive definiteness of `B` do not imply that `B` is uniformly coercive (`∃ c > 0, ∀ v, c * ‖v‖² ≤ Re ⟪v, B v⟫`) or boundedly invertible (`IsUnit B`), that `(V, (·, ·)_B)` is complete, or that the variational problem Eq. (4) attains a minimizer `R†_B y ∈ V`.
- **Lean counterexample**: `Papers.arxiv_2207_03865.counterexample_section2_uncoercive_lp` (`Papers/arxiv_2207_03865/WeightedPseudoInverse.lean`). Taking `V = ℓ²(ℕ, ℝ)`, `H = ℝ`, `R x = ∑' n, (n + 1)⁻¹ x_n` (bounded and surjective), and `B x n = (n + 1)⁻³ x_n` (bounded, self-adjoint, and strictly pointwise positive definite `∀ v ≠ 0, 0 < ⟪B v, v⟫_ℝ`), the proof verifies:
  1. `¬ IsUnit B` (`B` has no bounded inverse on `ℓ²(ℕ, ℝ)`),
  2. `R.adjoint 1 ∉ Set.range B` (`B⁻¹` is not even defined algebraically on `R* (1)`),
  3. `sInf {‖x‖_B | R x = 1} = 0` while every `x` with `R x = 1` satisfies `‖x‖_B > 0`, so no minimizer `R†_B 1 ∈ V` exists, and
  4. `R ∘L Ring.inverse B ∘L R.adjoint = 0` is not invertible.
- **Amended formalization**: `weightedPseudoInverse` (Eq. (4)), Eq. (5), and `formuleInverse` / `formuleInverse_symm` (Lemma 2.1) are formalized in infinite dimensions under `IsStrictlyPositive B` (uniform coercivity / bounded invertibility of `B`), while `formuleInverse_finiteDimensional` recovers the un-strengthened hypotheses (`IsSelfAdjoint B` and `∀ v ≠ 0, 0 < Re ⟪B v, v⟫`) under `[FiniteDimensional 𝕜 V]`.

### 2. Uniform coercivity of `B` in Lemma 3.2

- **Source location**: `main.tex` (`arXiv:2207.03865v1`), Section 3, Lemma 3.2 (lines 229–251, Eq. (6), and proof lines 254–290; cf. Introduction line 112).
- **Note**: Lemma 3.2 assumes that `H` and `V` are Hilbert spaces, `A : H → H` and `B : V → V` are bounded, self-adjoint, and pointwise positive definite (`∀ u ≠ 0, (A u, u)_H > 0` and `∀ v ≠ 0, (B v, v)_V > 0`), `R : V → H` is bounded and surjective, and `c_± > 0` satisfy conditions (i)–(ii), and concludes `c₋ (u, u)_A ≤ (R B⁻¹ R* A u, u)_A ≤ c₊ (u, u)_A` for all `u ∈ H` (Eq. (6)), noting that the proof applies directly in infinite dimensions (line 112). In infinite dimensions, however, pointwise positive definiteness of `B` together with conditions (i)–(ii) does not force `B` to be boundedly invertible (`IsUnit B`) or ensure that `R* (A u)` lies in the range of `B`; consequently `B⁻¹` may fail to exist either as a bounded operator on `V` or even unboundedly on `R* (A u)`. (On the other hand, once `B` is uniformly coercive and (i) holds with `c₋ > 0`, uniform coercivity of `A` follows automatically from `IsSelfAdjoint A` via `isStrictlyPositive_of_fictitious_lower`, without needing pointwise positivity of `A` as a separate assumption.)
- **Lean counterexample**: `Papers.arxiv_2207_03865.counterexample_lemma32_uncoercive_lp` (`Papers/arxiv_2207_03865/FictitiousSpace.lean`). Taking `H = V = ℓ²(ℕ, ℝ)`, `R = 1`, `B x n = (n + 1)⁻² x_n`, and `A = B + ⟪v₀, ·⟫ v₀` with `v₀ n = (n + 1)⁻²`, all stated hypotheses of Lemma 3.2 hold (`R` is bounded and surjective, `A` and `B` are bounded, self-adjoint, and strictly pointwise positive definite, and (i)–(ii) hold with `c_lo = 1 > 0` and `c_hi = 1 + ‖w‖² > 0` where `w n = (n + 1)⁻¹`), yet:
  1. `¬ IsUnit B`,
  2. `R.adjoint (A (lp.single 2 0 1)) ∉ Set.range B` (`B⁻¹ (R* (A e₀))` does not exist in `V` even as an unbounded preimage), and
  3. with `Ring.inverse B = 0`, the lower spectral bound in Eq. (6) fails strictly at `u₀ = lp.single 2 0 1`.
- **Amended formalization**: `fictitious_space_lemma` and `fictitious_space_lemma_rayleigh_optimal` are formalized for arbitrary complete Hilbert spaces under `IsStrictlyPositive B` (and `IsSelfAdjoint A`, strictly generalizing the hypothesis on `A`), while `fictitious_space_lemma_finiteDimensional` recovers the un-strengthened pointwise positive-definiteness hypothesis on `B` under `[FiniteDimensional 𝕜 V]`.

## Source & Attribution

- **Title**: *A new perspective on the fictitious space lemma*
- **Author(s)**: Xavier Claeys
- **Copyright**: Copyright © 2022 Xavier Claeys (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.03865 (`arXiv:2207.03865v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Xavier Claeys, *"A new perspective on the fictitious space lemma"* (`arXiv:2207.03865v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms.

- **Exact formalized source**: `main.tex` (`arXiv:2207.03865v1`, 2022-07-08).
- **Infinite-dimensional coercivity boundary**: On arbitrary complete Hilbert spaces over `𝕜` with `[RCLike 𝕜]`, Sections 2 and 3 require uniform coercivity / bounded invertibility of the weight operator `B : V →L[𝕜] V` (`IsStrictlyPositive B`), whereas the un-strengthened pointwise positive-definiteness assumption `∀ v ≠ 0, 0 < Re ⟪B v, v⟫` holds as stated in finite dimensions (`formuleInverse_finiteDimensional`, `fictitious_space_lemma_finiteDimensional`). When `dim V = ∞`, pointwise positive definiteness without uniform coercivity does not ensure boundedness or existence of `R†_B` or `B⁻¹`; concrete `ℓ²(ℕ, ℝ)` counterexamples and the amended statements are documented in `## Formalization Notes`. Meanwhile, pointwise positive definiteness of `A` is derived automatically from `IsSelfAdjoint A`, `IsStrictlyPositive B`, `c_lo > 0`, and condition (i) (`isStrictlyPositive_of_fictitious_lower`).

## Modules & Source Mapping

| Source section | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Umbrella | [`Papers/arxiv_2207_03865.lean`](Papers/arxiv_2207_03865/) | Re-exports all three paper modules |
| Section 1 (Eq. (1), Eq. (2), `V_R := ker(R)ᗮ`, Eq. (3)) | [`PseudoInverse.lean`](Papers/arxiv_2207_03865/PseudoInverse.lean) | `pseudoInverse`, `sInf_norm_eq_norm_pseudoInverse`, `pseudoInverse_injective`, `restrictionEquiv`, `pythagoras_of_mem_ker_orthogonal`, `pseudoInverse_eq_restrictionEquiv_symm`, `pseudoInverse_comp_idem`, `ker_pseudoInverse_comp`, `range_pseudoInverse_comp`, `pseudoInverse_comp_eq_starProjection`, `isSelfAdjoint_pseudoInverse_comp`, `inner_pseudoInverse_comp`, `witness_pseudoInverse_finTwo` |
| Section 2 (Eq. (4), Eq. (5), Lemma 2.1) | [`WeightedPseudoInverse.lean`](Papers/arxiv_2207_03865/WeightedPseudoInverse.lean) | `weightedPseudoInverse`, `sInf_weightedNorm_eq_weightedPseudoInverse`, `existsUnique_minWeightedNorm_preimage`, `b_orthogonal_of_mem_ker_of_mem_range_weightedPseudoInverse`, `comp_weightedPseudoInverse_comp_eq_adjoint_comp`, `isStrictlyPositive_schurComplement`, `isStrictlyPositive_weightedGram`, `formuleInverse`, `formuleInverse_symm`, `formuleInverse_finiteDimensional`, `counterexample_section2_uncoercive_lp`, `witness_weightedPseudoInverse_finTwo` |
| Section 3 (Lemma 3.1, scalar-product invariance, Lemma 3.2, Eq. (6)–(8)) | [`FictitiousSpace.lean`](Papers/arxiv_2207_03865/FictitiousSpace.lean) | `minimax_sInf_spectrum`, `minimax_sSup_spectrum`, `minimax_isLeast_spectrum`, `minimax_isGreatest_spectrum`, `rayleigh_invariance_isStrictlyPositive_sInf`, `rayleigh_invariance_isStrictlyPositive_sSup`, `rayleigh_invariance_linearEquiv_sInf`, `rayleigh_invariance_linearEquiv_sSup`, `fictitious_bounds_iff_spectralEstimat2`, `isStrictlyPositive_of_fictitious_lower`, `weightedGram_comp_precond_eq_adjoint_comp`, `selfAdjoint_comp_precond_eq_adjoint_comp`, `fictitious_bounds_iff_spectralEstimate`, `fictitious_space_lemma`, `fictitious_space_lemma_rayleigh_optimal`, `fictitious_space_lemma_finiteDimensional`, `counterexample_lemma32_uncoercive_lp`, `witness_fictitiousSpace_finTwo`, `witness_fictitiousSpace_lp` |

## Joint Non-Vacuity Witnesses

- `witness_pseudoInverse_finTwo`: `R(x₀, x₁) = x₀ + x₁` on `ℝ²` (`R†(1) = (1/2, 1/2)`).
- `witness_weightedPseudoInverse_finTwo`: `R(x₀, x₁) = x₀ + x₁` and `B = diag(1, 4)` on `ℝ²` (`R†_B(1) = (4/5, 1/5)`, `R B⁻¹ R*(1) = 5/4`).
- `witness_fictitiousSpace_finTwo`: `R(x₀, x₁) = x₀ + x₁`, `B = diag(1, 4)`, and `A = 2 • 1` on `ℝ`, with sharp constants `c_lo = c_hi = 5 / 2`.
- `witness_fictitiousSpace_lp`: infinite-dimensional two-subdomain additive Schwarz setup on `H = ℓ²(ℕ, ℝ)` and `V = WithLp 2 (H × H)` with `R(x₁, x₂) = x₁ + x₂`, `A = diag(2 + (n + 1)⁻¹)`, and `B = diag(1, diag(1 + (n + 1)⁻¹))` (`c_lo = 1`, `c_hi = 6`, nontrivial `R.ker`, non-scalar `A` and `B`).

## Building

```bash
lake build
```
