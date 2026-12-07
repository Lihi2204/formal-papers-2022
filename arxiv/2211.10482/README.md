# Compiling Structured Tensor Algebra (`arXiv:2211.10482`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Compiling Structured Tensor Algebra* by Mahdi Ghorbani, Mathieu Huot, Shideh Hashemian, and Amir Shaikhha (`arXiv:2211.10482`).

All formalized results compile with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Six mathematical statements in the source preprint require sharpened hypotheses or corrected definitions to hold in general; for each one we include a public counterexample theorem under standard Lean axioms alongside the sharpened theorem and full downstream proofs (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Compiling Structured Tensor Algebra*
- **Author(s)**: Mahdi Ghorbani, Mathieu Huot, Shideh Hashemian, Amir Shaikhha
- **Copyright**: Copyright © 2022 Mahdi Ghorbani, Mathieu Huot, Shideh Hashemian, Amir Shaikhha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.10482 (`arXiv:2211.10482v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2211_10482`, built on canonical Mathlib carriers (`Matrix`, `Matrix.hadamard`, `Matrix.kronecker`, `Matrix.fromBlocks`, `Matrix.diagonal`, `Matrix.mulVec`, `Matrix.IsSymm`, `CommSemiring`, `Finset`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2211_10482/Defs.lean` | Core carriers: `MultiIdx`, `tensorHadamard`, `tensorOuter`, `tensorDirectSum`, `forget`, `IsPartialInjRel`, `IsOrthogonalProj`, `IsCoordProj`, `RawReductionSolution`, `ReductionSolution`, `ReductionSolution.IsTight`, `TensorStructure`, `exactImpl`, `projImpl`, `HasReductionProps`, `ValidTensorStructure`. |
| `Papers/arxiv_2211_10482/StructuredLA.lean` | Section 2 structured linear algebra (`fig:structla`) & Diagonal Kronecker Eq. (1)–(2); Section 3 degree-2 polynomial regression covariance block decomposition & unique-element count; Section 4 matrix structure solutions (`fig:structureIR`). |
| `Papers/arxiv_2211_10482/ReductionProps.lean` | Section 6.1 theory: partial injective relation and coordinate projection characterizations, Properties 1–5 (`exactImpl_hasReductionProps`, `projImpl_validTensorStructure`), equivalence `reductionSolutionOfValid`, tightening `ReductionSolution.tighten`, and sharpness counterexamples. |
| `Papers/arxiv_2211_10482/Soundness.lean` | Section 6.2 Soundness Theorem for Figure 9 special-case rules (Rules 1–5) and the Default fallback rule, plus `ReductionSolution.reindex` and Rule 1 / Rule 3 / Rule 5 counterexamples. |
| `Papers/arxiv_2211_10482/SoundnessGeneral.lean` | Section 6.2 Soundness Theorem for Figure 9 general rules (Rules 6–8), Figure 8 unique-set rules, Corollary (Soundness of Inference) for all nine Figure 9 rules, Section 5.3–5.4 use cases (UHS, RMD, DTTV), and Rule 6 / Rule 7 / Rule 8 counterexamples. |
| `Papers/arxiv_2211_10482/STUR.lean` | Section 4 STUR syntax (`fig:grammar`), free-variable rules (`fig:freevars`), `BoolSemiring` and general `CommSemiring` denotational semantics, Section 5.2 logical simplifications, Section 6.2 Substitution Lemma + head-capture counterexample, and unconditional non-vacuity witnesses. |

## Formalized Results

All names below live in `namespace Papers.arxiv_2211_10482`.

### Sections 2–4: Structured Linear Algebra, Polynomial Regression & Matrix Structures

- **Section 2 (`fig:structla`, `main.tex:176-258`)**: Matrix structure predicates (`IsDiagonal`, `IsRowOnly`, `IsColOnly`, `IsSingleEntry`, `IsZeroMatrix`), all inference rules (`mul_transpose_of_colOnly`, `mul_isZero_of_colOnly_rowOnly_ne`, `mul_colOnly_rowOnly_eq_outer`, `mul_colOnly_rowOnly_dense_witness`, `mul_isSingleEntry_of_rowOnly_colOnly`, `mul_isRowOnly_of_rowOnly_rowOnly`, `mul_isColOnly_of_colOnly_colOnly`, `hadamard_isDiagonal`, `kronecker_isDiagonal`, `mul_isDiagonal`, `directSum_isDiagonal`), and Diagonal Kronecker entry identity Eq. (1)–(2) (`kronecker_diagonal_entry`).
- **Section 3 (`main.tex:303-338`, `fig:PR2Covar`)**: Degree-2 polynomial regression feature vector `polyReg2Feature`, covariance blocks `polyReg2M1`, `polyReg2M2`, `polyReg2M3`, block decomposition `polyReg2_covariance_block_decomp`, symmetry identities (`polyReg2M2_symm_swap12`, `polyReg2M2_symm_swap23`, `polyReg2M3_symm_swap13`), and exact unique-entry count for $n = 4$ (`polyReg2_unique_count_n4`: $10 + 20 + 35 = 65$).
- **Section 4 (`fig:structureIR`, `main.tex:507-514, 572-618`)**: Verified `ReductionSolution`s for all seven matrix structures (`zeroMatrixSolution`, `generalMatrixSolution`, `singleEntryMatrixSolution`, `diagonalMatrixSolution`, `rowOnlyMatrixSolution`, `colOnlyMatrixSolution`, `symmetricMatrixSolution`) and the identical-row matrix (`identicalRowMatrixSolution`), together with explicit `(T_U, T_R)` formulas (`zeroMatrixSolution_projImpl`, `generalMatrixSolution_projImpl`, `singleEntryMatrixSolution_projImpl`, `diagonalMatrixSolution_projImpl`, `rowOnlyMatrixSolution_projImpl`, `colOnlyMatrixSolution_projImpl`, `symmetricMatrixSolution_projImpl`, `identicalRowMatrixSolution_projImpl`).

### Section 6.1: Abstract Reduction Problem & Properties 1–5

- **Partial injective relations (`main.tex:1055-1061`)**: Characterization via Hadamard-product preservation `isPartialInjRel_iff_mulVec_hadamard`, commutation with support `forget_mulVec_of_isPartialInjRel`, non-additivity of support `forget_not_additive`, and support identities (`tensorHadamard_forget`, `forget_tensorHadamard`, `forget_tensorOuter`, `forget_tensorDirectSum`).
- **Coordinate projections (`main.tex:1056-1057, 1085`)**: Inner-product characterization `isOrthogonalProj_iff_dotProduct`, coordinate-projection characterizations `isCoordProj_iff_isPartialInjRel_and_isOrthogonalProj` and `isCoordProj_iff_hadamard_selfAdj_idem`, plus counterexamples `not_isOrthogonalProj_of_isPartialInjRel_idempotent` and `not_isPartialInjRel_of_isOrthogonalProj`.
- **Proposition (Properties 1–5, `main.tex:1073-1113`)**: `rawSolution_props_2_4_5` (Properties 2, 4, 5 without retraction compatibility), `raw_solution_fails_prop1_and_prop3` (counterexample to Properties 1 and 3 without `P * R = P` and `R * P = R`), `exactImpl_hasReductionProps` (all five Properties 1–5 for `exactImpl`), `projImpl_validTensorStructure` (all five Properties 1–5 plus structural invariants for `projImpl`), exact inverse `reductionSolutionOfValid` (`projImpl_reductionSolutionOfValid`, `reductionSolutionOfValid_projImpl`), and tightening `ReductionSolution.tighten` (`ReductionSolution.tighten_isTight`).

### Sections 5.3–5.4 & 6.2: Soundness of Structure Inference & Use Cases

- **Theorem (Soundness of Figure 9 Rules, `main.tex:702-795, 1122-1140`)**:
  - **Rule 1 (Self outer product)**: `rule1SelfOuterSolution`, `soundness_rule1_selfOuter` (general entrywise `T_U` and `T_R` for arbitrary `M_R`), `soundness_rule1_selfOuter_of_R_eq_zero`, `rule1SelfOuterSolution_isTight`, and counterexamples `literal_rule1_counterexample`, `literal_rule1_swapped_term4_still_fails_with_MR`.
  - **Rule 2 (Disjoint outer product)**: `rule2OuterSolution`, `soundness_rule2_outer`, `rule2OuterSolution_isTight`.
  - **Rule 3 (Identical-structure addition)**: `rule3AddSameSolution`, `soundness_rule3_addSame`, `rule3AddSameSolution_isTight`, and cancellation counterexample `rule3_exact_support_cancellation_counterexample`.
  - **Rule 4 (Direct sum / concatenation)**: `rule4DirectSumSolution`, `soundness_rule4_directSum`, `rule4DirectSumSolution_isTight`, `ReductionSolution.reindex`, and `rule4ConcatFinSolution`.
  - **Rule 5 (Box tensor)**: `boxTensor`, `boxCorner`, `rule5BoxSolution`, `soundness_rule5_box`, and empty-box counterexample `rule5_empty_box_exact_support_counterexample`.
  - **Rule 6 (General overlapping multiplication)**: `soundness_rule6_mul_repaired_valid`, `rule6MulRepairedSolution`, `soundness_rule6_mul_compatible` (literal Rule 6 under `RedundancyCompatible`), and counterexamples `literal_rule6_counterexample_vec`, `literal_rule6_counterexample_matrix`.
  - **Rule 7 (General addition)**: `rule7AddSolution`, `soundness_rule7_add`, and cancellation counterexample `rule7_exact_support_cancellation_counterexample`.
  - **Rule 8 (Projection / marginalization)**: `rule8ProjSolution`, `soundness_rule8_proj`, and cancellation counterexample `rule8_exact_support_cancellation_counterexample`.
  - **Default fallback rule**: `defaultRuleSolution`, `soundness_default_rule`.
- **Figure 8 (Unique-set rules under empty redundancy maps, `main.tex:638-660`)**: `soundness_figure8_unique_sets`.
- **Corollary [Soundness of Inference] (`main.tex:1144-1145`)**: `corollary_soundness_of_inference_rule1`, `corollary_soundness_of_inference_rule2`, `corollary_soundness_of_inference_rule3`, `corollary_soundness_of_inference_rule4`, `corollary_soundness_of_inference_rule5`, `corollary_soundness_of_inference_rule6`, `corollary_soundness_of_inference_rule7`, `corollary_soundness_of_inference_rule8`, and `corollary_soundness_of_inference_default`.
- **Use Cases (`main.tex:869-970`)**: Upper-triangular Hadamard product with a symmetric matrix (`useCase_UHS`), row-only matrix multiplied by a diagonal matrix (`useCase_RMD`), and diagonal 3D tensor times a vector (`useCase_DTTV`).

### Sections 4, 5.2 & 6.2: STUR Language, Logical Simplifications & Substitution Lemma

- **STUR syntax, free variables, and semantics (`fig:grammar`, `fig:freevars`, `main.tex:396-487`)**: `BoolSemiring`, `instCommSemiringBoolSemiring`, `TensorKind`, `ArithOp`, `CmpOp`, `IdxTerm`, `Access`, `Expr`, `Factor`, `Body`, `Rule`, `Program`, `*.fv`, `Rule.WellFormed` (`Rule.wellFormed_nil`, `Rule.wellFormed_iff`, `Rule.wellFormed_iff_of_ne_nil`), `evalExpr`, `evalFactor`, `evalFactorMarg`, `evalBodyMarg`.
- **Logical simplifications (`main.tex:838-847`)**: `evalBodyMarg_empty_add`, `evalFactor_contradiction_le_gt`, `evalFactor_bool_dedup`, `boolSemiring_mul_self`, `boolSemiring_add_self`.
- **Proposition [Substitution Lemma] (`main.tex:1149-1151`)**: `substitution_lemma_factor_sound`, `substitution_lemma_body_sound` (over any commutative semiring `S`, including both `ℝ` and `BoolSemiring`), and head-variable capture counterexample `substitution_lemma_head_capture_counterexample`.
- **Joint non-vacuity witnesses**: `nonvacuity_reduction_solution_symmetric` and `nonvacuity_substitution_lemma_real_and_bool`.

## Formalization Notes

During formalization of `arXiv:2211.10482`, six mathematical statements in `main.tex` required clarified definitions or sharpened side conditions. Every discrepancy is witnessed by a compiled counterexample theorem under standard Lean axioms and paired with a sharp repaired theorem used throughout the downstream proofs:

1. **Coordinate projections vs. orthogonal / idempotent partial injective maps (`main.tex:1056-1057, 1085`, `arXiv:2211.10482`)**:
   The text states that a partial injective relation `P_T` that is a projection (`P_T ∘ P_T = P_T`) is automatically an orthogonal projection, that every orthogonal projection is a partial injective relation, and that every orthogonal projection satisfies `P(A) ⊙ B = A ⊙ P(B) = P(A) ⊙ P(B)`. Both implications fail in general:
   - `Papers.arxiv_2211_10482.not_isOrthogonalProj_of_isPartialInjRel_idempotent`: `P = !![1, 0; 1, 0]` is a `{0, 1}` partial injective idempotent that is not symmetric (not orthogonal) and violates both `P(A) ⊙ B = A ⊙ P(B)` and Property (2) (`P(T) = ⌊P(T)⌋ ⊙ T`).
   - `Papers.arxiv_2211_10482.not_isPartialInjRel_of_isOrthogonalProj`: `P = !![1/2, 1/2; 1/2, 1/2]` is an orthogonal projection that is not `{0, 1}`-valued (not a partial injective relation) and violates `P(A) ⊙ B = A ⊙ P(B)`.
   - **Sharpened formulation**: Requiring `P` to be a `{0, 1}`-diagonal coordinate projection (`IsCoordProj`) is equivalent both to `IsPartialInjRel P ∧ IsOrthogonalProj P` (`isCoordProj_iff_isPartialInjRel_and_isOrthogonalProj`) and to the Hadamard property `∀ A B, P(A) ⊙ B = A ⊙ P(B) = P(A) ⊙ P(B)` (`isCoordProj_iff_hadamard_selfAdj_idem`).

2. **Retraction compatibility for Properties 1 and 3 (`main.tex:1049, 1067-1081`, `arXiv:2211.10482`)**:
   Assuming only `R_T ∘ P_T(T) = T` with `R_T` a partial injective relation and `P_T` a coordinate projection suffices for Properties 2, 4, and 5 (`rawSolution_props_2_4_5`), but does not guarantee Properties 1 and 3 (`T_U(x) * T_R(x, x') = 0` and `T_C(x) * T_R(x, x') = 0`):
   - `Papers.arxiv_2211_10482.raw_solution_fails_prop1_and_prop3`: for `T = ![1, 1]`, `P = 1` (identity), and `R = !![0, 1; 1, 0]` (coordinate swap), `R(P(T)) = T` holds, yet `T_R = R - P` has negative diagonal entries `-1` and both Property 1 and Property 3 fail.
   - **Sharpened formulation**: Adding the standard retraction-compatibility equations `P * R = P` and `R * P = R` (matching the intended structure in `main.tex:288, 504, 1075`) defines `ReductionSolution`, ensures `T_R = R - P` is a `{0, 1}` partial injective relation (`ReductionSolution.isPartialInjRel_sub`), yields all five Properties 1–5 (`exactImpl_hasReductionProps`, `projImpl_validTensorStructure`), and establishes an exact bijection with `ValidTensorStructure` (`reductionSolutionOfValid`, `projImpl_reductionSolutionOfValid`, `reductionSolutionOfValid_projImpl`).
   - **Corollary [Soundness of Inference] (`main.tex:1142-1145`)**: While `main.tex:1144-1145` literally states "Assume Property 5 holds for `M, V`", Property 5 alone is insufficient (e.g., `sM = ⟨0, 0, M⟩` satisfies Property 5 for `M`, yet yields `T_U = 0, T_R = 0` under Rule 2 and fails Property 5 for `T` whenever `M ⊗ V ≠ 0`). Matching the preceding prose (`main.tex:1142`, "As a direct corollary of the theorem above"), `corollary_soundness_of_inference_rule1`–`corollary_soundness_of_inference_rule8` take `ValidTensorStructure` hypotheses on the inputs (converting them to `ReductionSolution`s via `reductionSolutionOfValid`).

3. **Exact support `⌊P_T(T)⌋` vs. projection support `diag(P_T)` under additive cancellation (`main.tex:1067, 1137`, Figure 9 Rules 3, 5, 7, 8, `arXiv:2211.10482`)**:
   Equation (4) (`main.tex:1067`) writes `T_U := ⌊P_T(T)⌋`, whereas the proof sketch (`main.tex:1137`) identifies `P_T` with multiplication by `T_U` (`P_T = diag(T_U)`). When tensor entries cancel under addition or marginalization, or when a Rule 5 box tensor has an empty interval (`c ≤ b`), the syntactic unique set inferred by Figure 9 strictly over-approximates `⌊P_T(T)⌋`:
   - `Papers.arxiv_2211_10482.rule3_exact_support_cancellation_counterexample` (`M + (-M) = 0`),
   - `Papers.arxiv_2211_10482.rule5_empty_box_exact_support_counterexample` (empty box `c ≤ b`),
   - `Papers.arxiv_2211_10482.rule7_exact_support_cancellation_counterexample` (`M + (-M) = 0`),
   - `Papers.arxiv_2211_10482.rule8_exact_support_cancellation_counterexample` (marginalizing `[1, -1]` to `0`).
   - **Sharpened formulation**: Using the projection-support implementation `projImpl` (`T_U = diag(P_T)`, `T_R = R_T - P_T`, `T_C = P_T(T)`, matching `main.tex:1137`) satisfies all five Properties 1–5 (`projImpl_validTensorStructure`) and coincides with `exactImpl` whenever `sol.IsTight` (`projImpl_eq_exactImpl`). Under `projImpl`, repaired Rule 1 (`rule1SelfOuterSolution`), Rules 2, 3, 4, 7, 8, and Default are unconditionally sound, Rule 5 is sound under the nonempty-box side condition `∀ j, b j < c j ∧ b j < dims j` (`soundness_rule5_box`), and Rule 6 is sound either under `RedundancyCompatible` for literal Rule 6 (`soundness_rule6_mul_compatible`) or unconditionally via `repairedRule6Unique` (`soundness_rule6_mul_repaired_valid`). Rules 1, 2, 4, and 3 (when `M + V` has no new cancellations) preserve tightness (`rule1SelfOuterSolution_isTight`, `rule2OuterSolution_isTight`, `rule3AddSameSolution_isTight`, `rule4DirectSumSolution_isTight`), and any solution can be post-tightened via `ReductionSolution.tighten` (`ReductionSolution.tighten_isTight`).

4. **Figure 9 Rule 1 — Self outer product (`main.tex:709-716, 1028-1029`, `arXiv:2211.10482`)**:
   The fourth summand of `T_R` in Rule 1 writes `(y = y') * (z = z') * (y > z)` instead of swapping `(y' = z) * (z' = y)` (and implicitly requires a linear order on indices), and even after fixing that swap, Terms 1–3 fail to canonicalize `(y', z')` into the upper triangle `y' ≤ z'` when `M_R ≠ 0`:
   - `Papers.arxiv_2211_10482.literal_rule1_counterexample`: on `M = ![1, 1]` with `M_U = ![1, 1]` and `M_R = 0`, the literal rule maps `(1, 0)` to itself rather than `(0, 1)`, failing reconstruction `T_C + T_R *ᵥ T_C = T`.
   - `Papers.arxiv_2211_10482.literal_rule1_swapped_term4_still_fails_with_MR`: on `M = ![1, 2, 1]` with `M_U = ![1, 1, 0]` and `M_R(2, 0) = 1`, even with Term 4 swapped to `(y' = z) * (z' = y)`, Term 1 (`M_R(1, 1) * M_R(2, 0)`) is `0` at `((1, 2), (1, 0))`, whereas Term 2 (`M_U(1) * (1 = 1) * M_R(2, 0)`) maps `(1, 2)` to `(1, 0)` outside `T_U` (`1 > 0`), failing reconstruction at `(1, 2)`.
   - **Sharpened formulation**: Composing the symmetric-pair projection and reconstruction `(symmProj, symmRecon)` with `P_M ⊗ₖ P_M` and `R_M ⊗ₖ R_M` gives `rule1SelfOuterSolution`, which is unconditionally sound (`soundness_rule1_selfOuter`, `corollary_soundness_of_inference_rule1`), preserves tightness (`rule1SelfOuterSolution_isTight`), and canonicalizes all redundant pairs `(y, z)` into `T_U`.

5. **Figure 9 Rule 6 — General overlapping multiplication (`main.tex:765-770`, `arXiv:2211.10482`)**:
   Rule 6 defines `T_U(a, b, c) := M_U(a, b) * V_U(b, c) + M_U(a, b) * V_R((b, c), (b', c')) + M_R((a, b), (a', b')) * V_U(b, c)` and `T_R((a, b, c), (a', b', c')) := M_R((a, b), (a', b')) * V_R((b, c), (b', c'))` (the two cross terms belong to `T_U`, not `T_R`). Whenever one operand is unique (`M_U(a, b) = 1`) and the other is redundant (`V_R((b, c), (b', c')) = 1`), the cross term `M_U * V_R` places `(a, b, c)` directly in `T_U` (which is why literal Rule 6 is sound whenever either redundancy map is empty, including Use Case UHS). The sole failure mode occurs when both `(a, b)` is redundant under `M_R` (mapped to `(a', b₁)`) and `(b, c)` is redundant under `V_R` (mapped to `(b₂, c')`) while their targets disagree on the shared index (`b₁ ≠ b₂`): then `(a, b, c)` is neither in `T_U` nor in the support of any row of `T_R`, losing the entry `M(a, b) * V(b, c)`:
   - `Papers.arxiv_2211_10482.literal_rule6_counterexample_vec`: 1D Hadamard product of `M = ![2, 3, 2]` (`M_R(2, 0) = 1`) and `V = ![5, 7, 7]` (`V_R(2, 1) = 1`) fails reconstruction at index `2` (`0 ≠ 14`).
   - `Papers.arxiv_2211_10482.literal_rule6_counterexample_matrix`: `2 × 2` Hadamard product of an identical-row matrix and an identical-column matrix fails reconstruction at `(1, 1)`.
   - **Sharpened formulations**:
     - Under `RedundancyCompatible (projImpl solM).R (projImpl solV).R` (holding whenever either redundancy map is empty, or both agree on the shared index `b` — in particular in Use Cases UHS, RMD, and DTTV), the literal Rule 6 formula is sound (`soundness_rule6_mul_compatible`).
     - In general, adjoining the disagreement locus to `T_U` (`repairedRule6Unique`) yields `rule6MulRepairedSolution`, which is unconditionally sound for all valid inputs (`soundness_rule6_mul_repaired_valid`, `corollary_soundness_of_inference_rule6`).

6. **Proposition [Substitution Lemma] (`main.tex:1149-1151`, `arXiv:2211.10482`)**:
   The stated side condition `x' ∩ y' = x ∩ y' = ∅` omits `x' ∩ y = ∅`, permitting a bound variable `x'` of the inlined rule `T₁(x) := B₁(x, x')` to be captured by a head variable `y` of the outer rule `T₂(y) := B₂(y, y')`:
   - `Papers.arxiv_2211_10482.substitution_lemma_head_capture_counterexample`: for `T₁(0) := M(0, 1)` (`x = {0}`, `x' = {1}`) and `T₂(0, 1) := T₁(0) * V(1)` (`y = {0, 1}`, `y' = ∅`), both `x' ∩ y' = ∅` and `x ∩ y' = ∅` hold, yet unrenamed inlining `T₂(0, 1) := M(0, 1) * V(1)` evaluates to `1 ≠ 2` over `D = {0, 1}` with `M ≡ 1, V ≡ 1`.
   - **Sharpened formulation**: Requiring `Disjoint (Factor.fv G \ R₁.head.fv) (headVars ∪ Factor.fv (F_pre ++ F_post))` for each summand `G ∈ R₁.body` (equivalently `x' ∩ y = ∅` and `x' ∩ y' = ∅`) makes both factor-level and body-level inlining exact over every commutative semiring `S` (`substitution_lemma_factor_sound`, `substitution_lemma_body_sound`).
