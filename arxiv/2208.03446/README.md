# A Short Proof of a Convex Representation for Stationary Distributions of Markov Chains with an Application to State Space Truncation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zeyu Zheng, Alex Infanger, and Peter W. Glynn,
*"A Short Proof of a Convex Representation for Stationary Distributions of Markov Chains with an
Application to State Space Truncation"* (`arXiv:2208.03446v1`, `2022-08-06`).

## Source & Attribution

- **Title**: *A Short Proof of a Convex Representation for Stationary Distributions of Markov
  Chains with an Application to State Space Truncation*
- **Authors**: Zeyu Zheng, Alex Infanger, and Peter W. Glynn
- **Copyright**: Copyright © 2022 Zeyu Zheng, Alex Infanger, and Peter W. Glynn (retained under
  CC BY 4.0)
- **Source**: [arXiv:2208.03446](https://arxiv.org/abs/2208.03446) (`arXiv:2208.03446v1`,
  submitted `2022-08-06`; compiled TeX `elsarticle-template.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided
  as-is, without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules together with `README.md` constitute
  an AI-generated Lean 4 formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, equation, and theorem in Sections 1–3 of
`elsarticle-template.tex` (`arXiv:2208.03446v1`) is formalized on
arbitrary measurable state spaces `S` and `Sstar` (without countability, finiteness, topological,
or irreducibility assumptions), together with the finite-matrix specialization
`G = P₁₁ + P₁₂ (I - P₂₂)⁻¹ P₂₁` and explicit non-reversible concrete witnesses on `Fin 4` and `ℕ`.
Three Section 3 side conditions omitted or misstated in the source text are repaired cleanly and
documented with compiling counterexamples in [Formalization Notes](#formalization-notes).

## Formalization Notes

Three statements in Section 3 of `elsarticle-template.tex`
(`arXiv:2208.03446v1`) require mild side-condition clarifications as literally phrased; each is
accompanied by a compiling counterexample in
[ErrataCounterexamples.lean](Papers/arxiv_2208_03446/ErrataCounterexamples.lean) on a Markov chain satisfying all standing
assumptions of the preprint, together with a standing-hypothesis non-vacuity witness
(`Papers.arxiv_2208_03446.errata_standing_hypotheses_nonvacuous`):

1. **Null-set completion of `P` and domination `P ≥ G` (`elsarticle-template.tex`, lines 253–254 vs. line 272)**:
   When defining the embedded transition kernel `P(x, dy) = P(Y_{T₁} ∈ dy | Y₀ = x)` on `S`, the
   source remarks that `P(x, ·)` *"can be defined via any probability on `S` on the subset of `x`'s
   in `S` having `π`-measure `0` for which `P(T₁ < ∞ | Y₀ = x) < 1`"*, and then asserts pointwise
   domination `P ≥ G` (`line 272`). If `x ∈ S` has `π({x}) = 0` and
   `0 < G(x, S) ≤ ℙ_x(T₁ < ∞) < 1`, replacing `P(x, ·)` by an arbitrary probability measure on `S`
   (such as a Dirac mass disjoint from the support of `G(x, ·)`) preserves stationarity of `π` and
   the law of the embedded chain started from `π`, yet violates `P(x, B) ≥ G(x, B)` pointwise on
   `S`.
   - **Counterexample**: `Papers.arxiv_2208_03446.err1_arbitrary_breaks_domination` in
     [ErrataCounterexamples.lean](Papers/arxiv_2208_03446/ErrataCounterexamples.lean) constructs a 4-state Markov chain
     `err1Pstar` on `Fin 4` (`S = {0, 1}`, `A = {0, 1, 2}`, `π* = (2/3, 0, 0, 1/3)`,
     `neumannMass G x < ⊤` everywhere on `S`) where modifying the `π`-null state `x = 1` to `δ₁`
     preserves `P_bad.Invariant π` and `π`-a.e. equality with `returnSubKernel`, yet `¬ (G ≤ P_bad)`.
   - **Resolution**: Define `P` on `S` by adding the missing mass `1 - ℙ_x(T₁ < ∞)` to the
     defective first-return subkernel (`inducedMarkovKernel Pstar hS ρ x = returnSubKernel Pstar hS x + (1 - returnSubKernel Pstar hS x Set.univ) • ρ`),
     so `G ≤ P` holds pointwise (`truncationSubKernel_le_inducedMarkovKernel` in
     [StateTruncation.lean](Papers/arxiv_2208_03446/StateTruncation.lean)) while `π`-a.e. agreement, invariance of `π`, and
     the embedded Markov property `HasLaw` are preserved.

2. **First exit time `T` indexing `X_n` instead of `Y_n` (`elsarticle-template.tex`, line 256)**:
   Line 256 writes *"If `T = inf { n ≥ 0 : X_n ∈ Aᶜ }` is the first exit time from `A`, put
   `G(x, dy) = P(Y_{T₁} ∈ dy, T₁ < T | Y₀ = x)`"*. Since `X_m = Y_{T_m}` takes values exclusively in
   `S ⊆ A`, the set `{ n ≥ 0 : X_n ∈ Aᶜ }` is always empty, making `T ≡ ∞` and collapsing
   `G(x, dy)` to the full return subkernel `P(Y_{T₁} ∈ dy, T₁ < ∞ | Y₀ = x)`.
   - **Counterexample**: `Papers.arxiv_2208_03446.err2_embedded_exit_time_eq_top` in
     [ErrataCounterexamples.lean](Papers/arxiv_2208_03446/ErrataCounterexamples.lean) uses the deterministic 3-cycle
     `0 → 1 → 2 → 0` (`cycle3Pstar`) with `S = {0}` and `A = {0, 1}` (`π* = (1/3, 1/3, 1/3)`),
     showing `T_embedded ω = ⊤` everywhere and `ℙ₀(T₁ < T_embedded) = 1`, whereas the true
     truncation subkernel has `G(0, {0}) = 0`.
   - **Resolution**: Define `firstExitTime A` on the ambient chain `Y` (`{n ≥ 0 : Y_n ∈ Aᶜ}`),
     matching `G(x, dy) = P(Y_{T₁} ∈ dy, T₁ < T | Y₀ = x)` and the block-partition identity
     `G = P₁₁ + P₁₂ (I - P₂₂)⁻¹ P₂₁` in `lines 258–270` (`firstExitTime` and
     `truncationSubKernel` in [StateTruncation.lean](Papers/arxiv_2208_03446/StateTruncation.lean)).

3. **Implicit invertibility of `I - P₂₂` and finite Neumann potential of `G` (`elsarticle-template.tex`, lines 270–315 and Remark 3)**:
   Section 3 writes `G = P₁₁ + P₁₂ (I - P₂₂)⁻¹ P₂₁` (`line 270`) and applies Theorem 1 to deduce
   `π = ∫ η(dx) ν_x` and the bounds (10) and (12) without assuming
   irreducibility (Remark 3, `lines 283–285`) and without restating Theorem 1's finite Neumann
   mass hypothesis `0 < ∑_{n=0}^∞ G^n(x, S) < ∞` (`x ∈ S`) or invertibility of `I - P₂₂`.
   - **Counterexamples**:
     - `Papers.arxiv_2208_03446.err3_reducible_not_isUnit_one_sub` in
       [ErrataCounterexamples.lean](Papers/arxiv_2208_03446/ErrataCounterexamples.lean) takes the identity kernel `Kernel.id`
       on `Fin 3` with `π* = δ₀`, `S = {0}`, `A = {0, 1}` (`π*(S) = 1 > 0`), where `P₂₂ = 1`,
       `¬ IsUnit (1 - realMatrix P₂₂)`, and `neumannMass G 0 = ⊤`.
     - `Papers.arxiv_2208_03446.err3_irreducible_neumannMass_eq_top` in
       [ErrataCounterexamples.lean](Papers/arxiv_2208_03446/ErrataCounterexamples.lean) takes the irreducible 3-cycle
       `cycle3Pstar` with `S = A = Set.univ`, yielding `neumannMass G x = ⊤` for all `x ∈ S` so
       no scalar multiple `c • neumannPotential G x` has total mass `1`.
   - **Resolution**: Make the standing hypotheses explicit:
     `isUnit_one_sub_realMatrix_iff_neumannMass_lt_top` characterizes `IsUnit (1 - realMatrix G)` on
     finite spaces via finite Neumann mass, `realMatrix_truncationSubKernel_eq` assumes
     `IsUnit (1 - realMatrix P₂₂)` (with `realMatrix_truncationSubKernel_eq_of_neumannMass_lt_top`
     assuming finite Neumann mass on `A \ S`), and `condProbOnSubset_eq_neumannMixture_of_lt_top`,
     `condProbOnSubset_lintegral_bounds`, `condProbOnSubset_integral_bounds`,
     `condProbOnSubset_tvHalfDist_le`, and `condProbOnSubset_tvDist_le` assume
     `∀ x : S, neumannMass G x < ⊤`.

## Module & Section Map

| Source section (`elsarticle-template.tex`) | Module | Main formalized content |
| :--- | :--- | :--- |
| Umbrella export | [arxiv-2208.03446.lean](Papers/arxiv_2208_03446/) | Re-exports all modules below |
| Section 1 (`lines 101–126`) & Section 2 (`lines 145–241`) | [ConvexRep.lean](Papers/arxiv_2208_03446/ConvexRep.lean) | `IsSubMarkov`, `neumannPotential`, `neumannMass`, `normalizedNeumannKernel`, `invariant_iff_forall_measurableSet`, `dominatedInvariantMeasures`, `courtois_semal_convex_rep`, `dominatedInvariantMeasures_convex_comb`, `convex_coe_dominatedInvariantMeasures` |
| Section 3 (`lines 244–255`) | [EmbeddedChain.lean](Papers/arxiv_2208_03446/EmbeddedChain.lean) | `condProbOnSubset`, Poincaré recurrence (`ae_infinite_mem_cond_of_invariant`), `returnVisitTime`, `embeddedChain`, `returnSubKernel`, `inducedMarkovKernel`, `hasLaw_embeddedChain_of_agrees`, `hasLaw_embeddedChain_of_hasLaw` |
| Section 3 (`lines 256–275`) | [StateTruncation.lean](Papers/arxiv_2208_03446/StateTruncation.lean) | `firstExitTime`, `restrictedSubKernel`, `truncationSubKernel`, `truncationSubKernelOfSubKernel`, `truncationSubKernel_le_inducedMarkovKernel`, `condProbOnSubset_mem_dominatedInvariantMeasures`, `truncationSubKernel_apply_eq_tsum`, `realMatrix_truncationSubKernel_eq` |
| Section 3 (`lines 276–316`) | [TruncationBounds.lean](Papers/arxiv_2208_03446/TruncationBounds.lean) | `tvHalfDist`, `ℝ≥0∞` and Bochner `ℝ` expectation bounds (10) with sharpness, `tvHalfDist_neumannMixture_le`, `sSup_tvHalfDist_neumannMixture_eq` ((11)), `tvHalfDist_neumannMixtureProb_le_of_mem` ((12)) |
| Section 3 end-to-end (`lines 256–316`) | [SectionThreeEndToEnd.lean](Papers/arxiv_2208_03446/SectionThreeEndToEnd.lean) | `condProbOnSubset_lintegral_bounds`, `condProbOnSubset_integral_bounds`, `condProbOnSubset_tvHalfDist_le`, `condProbOnSubset_tvDist_le`, `sSup_tvHalfDist_truncation_eq`, `neumannPotential_singleton_of_left_inv` |
| Section 3 concrete witnesses (`lines 101–316`) | [TruncationWitnesses.lean](Papers/arxiv_2208_03446/TruncationWitnesses.lean) | `fin4_truncation_values_and_bounds`, `fin4_convex_comb_witness`, `fin4_end_to_end_and_courtois_semal_witness`, and `nat_end_to_end_bounds` |
| Section 3 source discrepancies (`lines 253–315`) | [ErrataCounterexamples.lean](Papers/arxiv_2208_03446/ErrataCounterexamples.lean) | `err1_arbitrary_breaks_domination`, `err2_embedded_exit_time_eq_top`, `err3_reducible_not_isUnit_one_sub`, `err3_irreducible_neumannMass_eq_top`, `errata_standing_hypotheses_nonvacuous` |
