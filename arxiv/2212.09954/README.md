# Singularities of Fitzpatrick and convex functions (`arXiv:2212.09954`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dmitry Kramkov and Mihai Sîrbu, *"Singularities of Fitzpatrick and convex functions"* (`arXiv:2212.09954`).

## Formalization Notes

Formalization notes on statement discrepancies and technical refinements identified in Dmitry Kramkov and Mihai Sîrbu, *"Singularities of Fitzpatrick and convex functions"* (`arXiv:2212.09954`, compiled source `main.tex`). All counterexamples and amended theorems are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2212_09954/`.

### Summary

In Section 3 (Theorem 3.1, `main.tex:744-745`), the authors explicitly separated the degenerate case where all elements of `A` agree on coordinate `j` (so `Σ^j_A(∂f) = ∅`) from the existence of covering `c-c` surfaces `h_n ∈ ℋ^j_{θ^j(C_n)}` with `C_n ⊂ A - A` and `y^j > 0` on `C_n`. In Section 4 (Theorems 4.5, 4.6, 4.7, and 4.8), that degenerate-branch check was omitted from the theorem statements, leaving each literal universal statement false on `S`-monotone sets whose eligible point pairs all share the same `j`-th coordinate.

All four standing hypotheses of Section 4 (`S ∈ 𝒮^d_m`, `G ∈ ℳ(S)`, and `interior (dom ψ_G) ≠ ∅`) are jointly inhabited on the flat line witness `d = 2`, `m = 1`, `S = canonDiagMatrix 2 1` (`diag(1, -1)`), `G = {x ∈ ℝ² | x 1 = 0}`, `j = 1` (proved in `Papers.arxiv_2212_09954.canonLine_witness_valid`, where `fitzpatrickS S G x = 1/2 * (x 0)^2 < ∞` everywhere on `ℝ²`), so these counterexamples do not depend on vacuous domains or degenerate `G`.

### Itemized Discrepancies

1. **Missing non-constancy branch in Theorem 4.5 (`main.tex:1224-1237`, `arXiv:2212.09954`)**:
   - **Literal statement**: Claims that for every `S ∈ 𝒮^d_m`, `G ∈ ℳ(S)`, `j ∈ {1, …, d}`, and `interior (dom ψ_G) ≠ ∅`, there exist compact `C_n ⊂ G - G` (in the domain `{y | y^j > 0}` of `θ^j`) and `h_n ∈ ℋ^j_{θ^j(C_n)}` covering `Σ^j(\overline{∂}^S ψ_G) ⊂ Σ^j(P_G)`.
   - **Note**: When `y^j = z^j` for all `y, z ∈ G`, `G - G ⊆ {y | y^j = 0}`. Any `C_n ⊆ G - G` in `{y | y^j > 0}` must be empty, forcing `θ^j(C_n) = ∅` and `ℋ^j_∅ = ∅`.
   - **Counterexample**: `Papers.arxiv_2212_09954.literal_th3_false` (using `canonLine_witness_valid`).
   - **Formalization**: Two-branch formalization via `Papers.arxiv_2212_09954.theorem_3_empty_of_const_coord` (when `∀ y ∈ G, ∀ z ∈ G, y j = z j`, giving empty singular sets) and `Papers.arxiv_2212_09954.theorem_3_repaired` (assuming `∃ y ∈ G, ∃ z ∈ G, y j ≠ z j`).

2. **Missing non-isotropic-pair branch in Theorem 4.6 (`main.tex:1291-1307`, `arXiv:2212.09954`)**:
   - **Literal statement**: Claims that for every `S ∈ 𝒮^d_m`, `G ∈ ℳ(S)`, `j ∈ {1, …, d}`, and `interior (dom ψ_G) ≠ ∅`, there exist compact `C_n ⊂ G - G` with `x^j > 0` and `S(x, x) > 0` on `C_n`, and `h_n ∈ ℋ^j_{θ^j(C_n)}` covering `Σ^j_1(P_G)`.
   - **Note**: On `G = {x ∈ ℝ² | x 1 = 0}` under `S = diag(1, -1)`, `j = 1`, `C_n ⊆ G - G` with `y 1 > 0` forces `C_n = ∅` and `ℋ^1_∅ = ∅`.
   - **Counterexample**: `Papers.arxiv_2212_09954.literal_th4_false`.
   - **Formalization**: `Papers.arxiv_2212_09954.theorem_4_empty_of_no_pos_pair` (when `∀ y₁ ∈ G, ∀ y₂ ∈ G, sProd S (y₁ - y₂) (y₁ - y₂) = 0 ∨ y₁ j = y₂ j`) and `Papers.arxiv_2212_09954.theorem_4_repaired` (assuming `∃ y₁ ∈ G, ∃ y₂ ∈ G, 0 < sProd S (y₁ - y₂) (y₁ - y₂) ∧ y₁ j ≠ y₂ j`).

3. **Missing isotropic-pair branch in Theorem 4.7 (`main.tex:1360-1378`, `arXiv:2212.09954`)**:
   - **Literal statement**: Claims that for every `S ∈ 𝒮^d_m`, `G ∈ ℳ(S)`, `j ∈ {1, …, d}`, `interior (dom ψ_G) ≠ ∅`, and `δ > 0`, there exist compact `C_n ⊂ G - G` with `x^j > 0` on `C_n`, `0 ≤ S(x, x) ≤ δ` on `θ^j(C_n)`, and `h_n ∈ ℋ^j_{θ^j(C_n)}` covering `\overline{Σ}^j_0(P_G)`. (Note also that `main.tex:1388` proves the strict upper bound `S(x, x) < δ`, which directly yields `≤ δ`.)
   - **Note**: On `G = {x ∈ ℝ² | x 1 = 0}` under `S = diag(1, -1)`, `j = 1`, `C_n ⊆ G - G` with `x 1 > 0` forces `C_n = ∅` and `ℋ^1_∅ = ∅`.
   - **Counterexample**: `Papers.arxiv_2212_09954.literal_th5_false`.
   - **Formalization**: `Papers.arxiv_2212_09954.theorem_5_empty_of_no_iso_pair` (when `∀ y₁ ∈ G, ∀ y₂ ∈ G, sProd S (y₁ - y₂) (y₁ - y₂) = 0 → y₁ j = y₂ j`) and `Papers.arxiv_2212_09954.theorem_5_repaired` (assuming `∃ y₁ ∈ G, ∃ y₂ ∈ G, sProd S (y₁ - y₂) (y₁ - y₂) = 0 ∧ y₁ j ≠ y₂ j`).

4. **Missing isotropic-pair branch in Theorem 4.8 (`main.tex:1409-1424`, `arXiv:2212.09954`)**:
   - **Literal statement**: Claims that for every `S ∈ 𝒮^d_1`, `G ∈ ℳ(S)`, `j ∈ {1, …, d}`, and `interior (dom ψ_G) ≠ ∅`, there exist sequences `(y_n), (z_n) ⊂ G` satisfying `y_n^j - z_n^j > 0` and `S(y_n - z_n, y_n - z_n) = 0` whose isotropic hyperplanes cover `\overline{Σ}^j_0(P_G)`.
   - **Note**: On `G = {x ∈ ℝ² | x 1 = 0}` under `S = diag(1, -1)`, `j = 1`, every pair `y, z ∈ G` satisfies `y 1 - z 1 = 0`, so no points `y_n, z_n ∈ G` can satisfy `0 < y_n 1 - z_n 1`.
   - **Counterexample**: `Papers.arxiv_2212_09954.literal_th6_false`.
   - **Formalization**: `Papers.arxiv_2212_09954.theorem_6_empty_of_no_iso_pair` and `Papers.arxiv_2212_09954.theorem_6_repaired` (assuming `∃ y ∈ G, ∃ z ∈ G, sProd S (y - z) (y - z) = 0 ∧ y j ≠ z j`).

### Technical Refinements & Unconditional Variants

- **Unconditional strengthenings for Theorems 4.6–4.8 and Example 4.9**: In addition to the versions assuming `interior (dom ψ_G) ≠ ∅`, the formalization proves unconditional strengthenings (`theorem_4_repaired_unconditional`, `theorem_5_repaired_unconditional`, `theorem_6_repaired_unconditional`, and `example_3`) that drop the nonempty-interior assumption. In particular, for Example 4.9 (the planar standard form `S(x, y) = x₁y₂ + x₂y₁`), `stdFormMatrix1_nonempty_interior_of_exists_pos` shows that `interior (dom ψ_G) ≠ ∅` follows automatically whenever `G` contains two points with strictly positive `S`-square, and `example_3` holds unconditionally for every `G ∈ ℳ(S)`.
- **Implicit conventions made explicit**: In Theorem 2.2 (`exists_ccSurfaceFamily_pairSingSet`) and Lemma 2.3 (`envelopeFun_char_of_isCompact`), the paper's implicit nonemptiness and properness conventions (`C₁.Nonempty`, `C₂.Nonempty`, `∀ x, f x ≠ ⊥`, and `∃ x, f x ≠ ⊤`) are stated explicitly.

## Source & Attribution

- **Title**: *Singularities of Fitzpatrick and convex functions*
- **Author(s)**: Dmitry Kramkov, Mihai Sîrbu
- **Copyright**: Copyright © 2022 Dmitry Kramkov, Mihai Sîrbu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.09954 (`arXiv:2212.09954v3`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations in `Papers.arxiv_2212_09954` (exported by `Papers/arxiv_2212_09954.lean`) are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms.
- Every formalizable mathematical definition, lemma, proposition, theorem, and example from the compiled source (`main.tex`) is formalized faithfully on canonical `Mathlib` and `TauCeti` carriers.
- **Statement discrepancies**: The literal universal statements of Theorems 4.5, 4.6, 4.7, and 4.8 in `main.tex` omit the degenerate non-existence branch where `G` has no pair differing in the `j`-th coordinate (with positive or zero `S`-square as applicable). Under all standing hypotheses—including `S ∈ 𝒮^d_m`, `G ∈ ℳ(S)`, and `(interior (dom ψ_G)).Nonempty`—each literal universal statement is formally refuted on `G = {x ∈ ℝ² | x_1 = 0}` under `S = diag(1, -1)` (`canonLine_witness_valid`), and formalized cleanly as two-branch theorems covering both the empty-stratum case and the countable covering case. See [Formalization Notes](#formalization-notes) for details.

## Module Overview

- `Papers.arxiv_2212_09954.Defs`: Core definitions and `@[simp]`/`_def`/`_iff` APIs for Sections 1–3 (`HasLinearGrowth`, `domGrad`, `rangeGrad`, `splitCoord`, `dropCoord`, `insertCoord`, `normalizedCompactClass`, `rescaleSet`, `HasCCDecompWith`, `ccSurfaceFamily`, `IsRegularNormal`, `IsNormal`, `pairSingSet`, `envelopeFun`, `argMaxEnvelope`, `multivaluedDom`, `coordSingSet`, `singSet`, `clarkeConvexSubdiff`).
- `Papers.arxiv_2212_09954.FitzpatrickDefs`: Section 4 pseudo-Euclidean bilinear forms, Fitzpatrick function `fitzpatrickS`, projection `sProj`, `S`-monotone sets, `S`-subdifferentials and `S`-normals, `S`-isotropic sets, singular strata (`isoSingSet`, `posSingSet`, `posCoordSingSet`, `barZeroCoordSingSet`, `barZeroSingSet`), `stdFormMatrix`, and `canonDiagMatrix`.
- `Papers.arxiv_2212_09954.SaddleAndEnvelope`: Finite-dimensional convex continuity, dense differentiability, singleton subdifferential vs. differentiability/interiority, compact envelope bounds and subdifferential duality, saddle functions `saddleFun`, and 1D concave mean-value subgradient existence.
- `Papers.arxiv_2212_09954.Parametrization`: Section 2 parametrization results (Lemma 2.1, Theorem 2.2, Lemma 2.3).
- `Papers.arxiv_2212_09954.PseudoEuclideanForms`: Standard form & `MonotoneOperator.fitzpatrick` bridge (Example 4.1), canonical diagonal form & Kirszbraun maximality characterization (Example 4.2), and general Sylvester congruence `S = Vᵀ Λ V` with invariance theorems.
- `Papers.arxiv_2212_09954.ConvexSingularities`: Section 3 convex singularity results (Theorem 3.1, Lemma 3.2, Lemma 3.3, Lemma 3.4, Proposition 3.5).
- `Papers.arxiv_2212_09954.FitzpatrickProjections`: Section 4 duality (Lemma 4.3), normal-cone equivalence (Lemma 4.4), two-branch countable `c-c` surface coverings (Theorems 4.5, 4.6, 4.7), and literal statement counterexamples (`literal_th3_false`, `literal_th4_false`, `literal_th5_false`).
- `Papers.arxiv_2212_09954.LorentzianIndexOne`: Section 4 Lorentzian index-`1` isotropic hyperplane covering (Theorem 4.8 + `literal_th6_false`), unconditional planar decomposition (Example 4.9), and joint non-vacuity witness `example_3_joint_nonvacuity`.

## Source Correspondence

| Paper statement (`main.tex`) | Lean 4 declaration(s) in `Papers.arxiv_2212_09954` | Notes |
|:--- |:--- |:--- |
| Lemma 2.1 (L345–405) | `hasCCDecompWith_iff_forall_isNormal`, `ccSurfaceFamily_iff_forall_isNormal` | Normal-cone characterization of `ℋ^j_C` |
| Theorem 2.2 (L422–438, L547–637) | `exists_ccSurfaceFamily_pairSingSet` | Explicit nonemptiness `C₁.Nonempty`, `C₂.Nonempty` |
| Lemma 2.3 (L465–545) | `envelopeFun_char_of_isCompact` | Explicit properness hypotheses `∀ x, f x ≠ ⊥` and `∃ x, f x ≠ ⊤` |
| Theorem 3.1 (L730–756, L935–976) | `convex_coordSingSet_eq_and_subset`, `convex_coordSingSet_empty_of_const_coord`, `exists_ccSurfaceFamily_coordSingSet`, `exists_ccSurfaceFamily_singSet` | `c-c` covering of `Σ^j_A(∂f)` and `Σ(\overline{∂} f)` |
| Lemma 3.2 (L784–813) | `exists_gap_of_strict_min`, `strict_min_lt_iInf_sphere_compl`, `strict_min_lt_iInf_sphere_compl_of_nontrivial` | Strict minimum gap off `x₀` |
| Lemma 3.3 (L818–861) | `rangeGrad_nonempty_of_interior_nonempty`, `envelopeFun_eq_on_closure_iff_rangeGrad_subset` | Minimality of `cl range ∇f` |
| Lemma 3.4 (L863–931) | `clarkeConvexSubdiff_subset_subdifferential`, `multivaluedDom_clarkeConvexSubdiff_eq`, `clarkeConvexSubdiff_eq_subdifferential_of_mem_interior`, `lemma_5` | Envelope/Clarke subdifferential duality |
| Proposition 3.5 (L991–1017) | `image_rangeGrad_eq_exposedPoints_epigraph_fenchelConjugate` | Graph over `range ∇f` = exposed points of `epi f^*` |
| Example 4.1 (L1064–1075) | `stdFormMatrix_isSymm`, `stdFormMatrix_sProd`, `stdFormMatrix_isPseudoEuclidean`, `isSMonotoneSet_stdFormMatrix_iff_isSetMonotone`, `fitzpatrickS_stdFormMatrix_eq_fitzpatrick` | Standard form `𝒮^{2m}_m` and `MonotoneOperator.fitzpatrick` |
| Example 4.2 (L1077–1095) | `canonDiagMatrix_isSymm`, `canonDiagMatrix_isPseudoEuclidean`, `isSMonotoneSet_canonDiagMatrix_iff`, `isMaximalSMonotone_canonDiagMatrix_iff`, `isMaximalSMonotone_canonDiagMatrix_graph_iff_eq_univ` | `1`-Lipschitz graphs & Kirszbraun maximality |
| Lemma 4.3 (L1109–1167) | `fitzpatrickS_convex_lsc_ne_bot`, `lemma_6` | Fitzpatrick duality and `P_G = ∂^S ψ_G ∩ G` |
| Lemma 4.4 (L1187–1215) | `isSRegularNormal_iff_isRegularNormal_image`, `isSNormal_iff_isNormal_image`, `ccSurfaceFamily_iff_forall_isSNormal` | `S`-normal characterization of `h ∘ S = 0` |
| Theorem 4.5 (L1224–1257) | `theorem_3_empty_of_const_coord`, `theorem_3_repaired`, `literal_th3_false` | Two-branch formalization + disproof of literal form |
| Theorem 4.6 (L1291–1344) | `theorem_4_empty_of_no_pos_pair`, `theorem_4_repaired_unconditional`, `theorem_4_repaired`, `literal_th4_false` | Two-branch formalization + disproof of literal form |
| Theorem 4.7 (L1360–1402) | `theorem_5_empty_of_no_iso_pair`, `theorem_5_repaired_unconditional`, `theorem_5_repaired`, `literal_th5_false` | Two-branch formalization + disproof of literal form |
| Theorem 4.8 (L1409–1476) | `collinear_of_oneLipschitz_norm_eq`, `theorem_6_empty_of_no_iso_pair`, `theorem_6_repaired_unconditional`, `theorem_6_repaired`, `literal_th6_false` | Two-branch formalization + disproof of literal form via Sylvester congruence |
| Example 4.9 (L1478–1512) | `stdFormMatrix1_box_subset_dom`, `stdFormMatrix1_nonempty_interior_of_exists_pos`, `example_3`, `example_3_joint_nonvacuity` | Unconditional planar decomposition & joint non-vacuity witness |
