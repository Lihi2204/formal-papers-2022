# Exponential Automorphisms and a Problem of Mycielski (`arXiv:2209.01027`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Melvyn B. Nathanson, *Exponential automorphisms and a problem of Mycielski* (`arXiv:2209.01027`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Exponential automorphisms and a problem of Mycielski*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2022 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01027 (`arXiv:2209.01027v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate calculations, and theorems in the compiled paper (`main.tex`, Sections 1–4 and Appendix A) are formalized inside `namespace Papers.arxiv_2209_01027` on canonical Mathlib carriers (`ℂ`, `ℝ`, `ℚ`, `ℂ →+* ℂ`, `ℂ ≃+* ℂ`, `ℝ →+* ℝ`, `ℝ ≃+* ℝ`, `Complex.exp`, `Complex.log`, `Real.log`, `Real.rpow`, `rootsOfUnity`, `starRingEnd ℂ`) under standard Lean axioms (noting that `main.tex:204` contains a typographical `+` in `\sigma(z_1 z_2) = \sigma(z_1) + \sigma(z_2)` where multiplication `\sigma(z_1) \sigma(z_2)` is intended and used throughout the proofs):

- **Exponential automorphisms and rational values (Section 1)**: defines `IsExponentialAutomorphism α` for `α : ℂ → ℂ` satisfying `α (z₁ + z₂) = α z₁ + α z₂` and `α (Complex.exp z) = Complex.exp (α z)`, verifies the identity and complex conjugation examples, proves `α t = t` for every `t : ℚ`, and proves `α (Real.log t) = Real.log t + 2πni` (`n : ℤ`) for every positive rational `t` (in particular `t = 2`).
- **Complex logarithm and principal branch product law (Section 2)**: defines the multi-valued logarithm set `complexLogSet z`, establishes uniqueness of the `2π`-shift into `(-π, π]`, characterizes `complexLogSet z` via `Complex.log z`, proves `Complex.log (z₁ * z₂) = Complex.log z₁ + Complex.log z₂ + 2πδi` for a unique `δ ∈ {0, 1, -1}`, and includes non-degenerate witnesses (`complexLogSet_neg_one_nontrivial`, `principal_log_mul_neg_one_shift`).
- **Multiplicativity, roots of rationals, and conditional resolution of Mycielski's problem (Sections 3–4)**: proves `α (z₁ * z₂) = α z₁ * α z₂` (bundling `α` as `IsExponentialAutomorphism.toRingHom : ℂ →+* ℂ`), proves `α (r ^ (1 / k)) = ζ * r ^ (1 / k)` for a `k`-th root of unity `ζ` whenever `0 < r ∈ ℚ` and `0 < k`, proves that `α` is the identity or complex conjugation (and hence answers Mycielski's question affirmatively for `ln 2` and `2 ^ (1 / k)`) whenever `α` maps `ℝ` into `ℝ` or is continuous, proves non-vacuity on the non-identity witness `starRingEnd ℂ`, and proves the equivalence of the three open questions stated at the end of Section 4.
- **Automorphisms of `ℝ` and `ℂ` (Appendix A)**: proves that the identity is the unique unital ring endomorphism (and automorphism) of `ℝ`, and that the identity and complex conjugation are the only unital ring endomorphisms (and automorphisms) of `ℂ` that either preserve `ℝ` or are continuous.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2209_01027.Basic`](Papers/arxiv_2209_01027/Basic.lean) | Section 1 | `IsExponentialAutomorphism`, `isExponentialAutomorphism_id`, `isExponentialAutomorphism_conj`, `IsExponentialAutomorphism.map_ratCast`, `IsExponentialAutomorphism.exists_int_map_log_ratCast`, `IsExponentialAutomorphism.exists_int_map_log_two` |
| [`Papers.arxiv_2209_01027.Logarithm`](Papers/arxiv_2209_01027/Logarithm.lean) | Section 2 | `complexLogSet`, `existsUnique_int_add_two_pi_mul_mem_Ioc`, `complexLogSet_eq_principal`, `existsUnique_delta_of_mem_Ioc`, `existsUnique_delta_principal_log_mul`, `principal_log_mul_eq_add_delta` |
| [`Papers.arxiv_2209_01027.FieldAutomorphisms`](Papers/arxiv_2209_01027/FieldAutomorphisms.lean) | Appendix A | `real_ringHom_eq_id`, `real_ringEquiv_eq_refl`, `complex_ringHom_eq_id_or_conj_of_mapsTo_real`, `complex_ringEquiv_eq_id_or_conj_of_mapsTo_real`, `complex_ringHom_eq_id_or_conj_of_continuous`, `complex_ringEquiv_eq_id_or_conj_of_continuous` |
| [`Papers.arxiv_2209_01027.MainTheorems`](Papers/arxiv_2209_01027/MainTheorems.lean) | Sections 3–4 | `IsExponentialAutomorphism.map_mul`, `IsExponentialAutomorphism.toRingHom`, `IsExponentialAutomorphism.exists_rootOfUnity_map_ratCast_rpow`, `IsExponentialAutomorphism.exists_mem_rootsOfUnity_map_ratCast_rpow`, `IsExponentialAutomorphism.mycielski_yes_of_mapsTo_real_or_continuous`, `open_problem_iff_mapsTo_real`, `open_problem_iff_continuous`, `exists_nontrivial_exponentialAutomorphism_mapsTo_real_and_continuous` |
| [`Papers.arxiv_2209_01027`](Papers/arxiv_2209_01027/) | Root export | Re-exports all modules above |
