# `arXiv:2205.04141v2` — Exponential Tractability of $L_2$-Approximation with Function Values

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> **David Krieg, Paweł Siedlecki, Mario Ullrich, and Henryk Woźniakowski**, *Exponential
> tractability of $L_2$-approximation with function values*, Advances in Computational Mathematics
> **49**, 18 (2023), DOI `10.1007/s10444-023-10021-7` (`arXiv:2205.04141v2`,
> `20230202-std-exp-tract.tex`).

## Source & Attribution

- **Title**: *Exponential tractability of $L_2$-approximation with function values*
- **Author(s)**: David Krieg, Paweł Siedlecki, Mario Ullrich, and Henryk Woźniakowski
- **Source**: https://arxiv.org/abs/2205.04141 (`arXiv:2205.04141v2`; published in *Advances in
  Computational Mathematics* **49**, 18 (2023), DOI `10.1007/s10444-023-10021-7`)
- **Copyright**: Copyright © 2022–2023 David Krieg, Paweł Siedlecki, Mario Ullrich, and Henryk
  Woźniakowski (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see
  Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2205_04141.lean` and
  `Papers/arxiv_2205_04141/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted and translated into Lean 4 from the source preprint
  `arXiv:2205.04141v2`. No endorsement by, or affiliation with, the original authors or copyright
  holders is implied.

---

## Scope

Every definition, theorem, corollary, and technical lemma in the paper is formalized inside
`namespace Papers.arxiv_2205_04141` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and no additional axioms:

- Canonical representation of separable Banach spaces of real- or complex-valued functions
  continuously embedded in $L_2(\mathcal{D}, \mu)$ with continuous point evaluations
  (`MeasureTheory.FunctionSpaceL2`), the four worst-case unit-ball approximation widths
  ($e_n, g_n, a_n, c_n$), and `ℕ∞`-valued information-based complexities
  ($n^{\mathrm{std}}, n^{\mathrm{all}}, n^{\mathrm{std\text{-}lin}}$).
- Equivalence between polylogarithmic complexity bounds and stretched-exponential Gelfand width
  decay (Equations (1) and (2) in Section 1).
- **Theorem 1**: the sharp $L_2$ sampling bound of Dolbeault, Krieg, and Ullrich
  (*Appl. Comput. Harmon. Anal.* **63** (2023), 113–134, Theorem 3) is imported from
  `PaperLib.Analysis.Approximation.L2SamplingWidth.DolbeaultKriegUllrich` (proved in full from
  `Matrix.srivastava_spectral_partition` in `PaperLib.Analysis.Matrix.SpectralPartition.KadisonSinger`)
  and recalled directly as `Papers.arxiv_2205_04141.dolbeault_krieg_ullrich_samplingWidth_le`.
- **Theorem 2**: Pietsch's universal bound $a_n(F, L_2) \le (1 + \sqrt{n})\, c_n(F, L_2)$, proved
  from the Garling–Gordon finite-codimension projection theorem.
- All five notions of exponential tractability (`EXP-SPT`, `EXP-PT`, `EXP-QPT`, `EXP-UWT`,
  `EXP-WT`), the logical hierarchy `EXP-SPT ⟹ EXP-PT ⟹ EXP-QPT ⟹ EXP-UWT ⟹ EXP-WT`, and the
  comparisons from standard to general linear information (Section 2).
- **Theorem 4**, the **Introductory Theorem** (Section 1, unnumbered), **Corollary 5**,
  **Corollary 6**, and **Theorem 7**, together with all equivalences among
  $\Lambda^{\mathrm{all}}$, $\Lambda^{\mathrm{std}}$, and $\Lambda^{\mathrm{std\text{-}lin}}$
  for `EXP-SPT`, `EXP-PT`, `EXP-UWT`, and `EXP-WT`.
- **Lemmas 8, 9, and 10** (Section 4): stretched-exponential series-integral comparison,
  incomplete-Gamma tail integral estimate, and exponential-power absorption trade-off.
- Concrete infinite-dimensional multivariate analytic trigonometric Hilbert spaces on the
  $d$-dimensional torus $\mathbb{T}^d$ with exact linear and Gelfand widths
  $\mathrm{e}^{-(\lfloor n / d \rfloor + 1)}$ witnessing the hypotheses and instantiating every
  main result.

---

## Formalization Notes

- **Numbering convention**: In `20230202-std-exp-tract.tex`, theorems, corollaries, lemmas, and
  remarks share a single counter: Theorem 1, Theorem 2, Remark 3 (an expository remark on the
  non-constructivity of Theorem 1), Theorem 4, Corollary 5, Corollary 6, Theorem 7, Lemma 8,
  Lemma 9, and Lemma 10.
- **Scalar field**: Over a general scalar field $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$
  (`[RCLike 𝕜]`), nonlinear reconstruction algorithms $\phi$ in $g_n(F, L_2)$ and $c_n(F, L_2)$
  take inputs in $\mathbb{K}^n$ (`Fin n → 𝕜`), coinciding with $\mathbb{R}^n$ in the real-valued
  case $\mathbb{K} = \mathbb{R}$.
- **Logarithm at zero in `EXP-UWT` and `EXP-WT`**: In `EXP-UWT` and `EXP-WT`, the logarithmic
  numerator is written as $\ln \max(n^{\mathrm{x}}(\varepsilon, F_d), 1)$ together with explicit
  finiteness $n^{\mathrm{x}}(\varepsilon, F_d) \neq \top$ on $d \ge 1$, $\varepsilon \in (0, 1)$,
  matching the standard IBC convention when zero evaluations suffice without evaluating
  `Real.log 0`.
- **Minor notation slip in Theorem 4**: In the conclusion of Theorem 4 in
  `20230202-std-exp-tract.tex`, $n^{\mathrm{std\text{-}lin}}(\varepsilon, F_d)$ appears in place
  of $n^{\mathrm{std\text{-}lin}}(\varepsilon, F)$ for a single space $F \in \mathcal{A}$; the
  formalized statement `stdComplexity_le_stdLinComplexity_le_of_allComplexity_le` uses $F$
  consistently throughout.

---

## Section-to-Module Mapping

- Umbrella: `Papers/arxiv_2205_04141.lean`
- Reusable foundations:
  - `PaperLib/Analysis/Approximation/L2SamplingWidth/Basic.lean`:
    `MeasureTheory.FunctionSpaceL2`, `MeasureTheory.linearSamplingWidth`,
    `MeasureTheory.samplingWidth`, `MeasureTheory.linearWidth`, `MeasureTheory.gelfandWidth`,
    operator $s$-number bridges, and concrete `C(D, 𝕜)`, `EuclideanSpace`, and `ℓ_2(ℕ)` instances.
  - `PaperLib/Analysis/Approximation/L2SamplingWidth/DolbeaultKriegUllrich.lean`:
    `MeasureTheory.dolbeault_krieg_ullrich_samplingWidth_le` (Theorem 1), summable real-valued
    corollaries, and Euclidean / $\ell_2(\mathbb{N})$ sharpness results.
  - `PaperLib/Analysis/OperatorIdeal/GelfandBernstein/Pietsch.lean`:
    `ContinuousLinearMap.singularValue_le_one_add_sqrt_mul_gelfandNumber` and
    `ContinuousLinearMap.singularValue_le_one_add_sqrt_mul_kolmogorovNumber`.
  - `PaperLib/Analysis/SpecialFunctions/IncompleteGammaTail.lean`:
    incomplete-Gamma tail bounds and stretched-exponential series-integral comparisons.
- Paper modules (`Papers/arxiv_2205_04141/`, all declarations in `namespace Papers.arxiv_2205_04141`):
  1. `InformationComplexity.lean` (Section 1, Exposition): `ℕ∞`-valued complexities
     `stdComplexity`, `allComplexity`, and `stdLinComplexity`; equivalence between Equations (1)
     and (2); Theorem 1 recall; and Theorem 2.
  2. `TractabilityDefs.lean` (Section 2, Exponential tractability of approximation): `logPlus`,
     asymptotic filter `tractabilityFilter` ($d + \varepsilon^{-1} \to \infty$), exponential
     tractability predicates (`IsExpSPT*`, `IsExpPT*`, `IsExpQPT*`, `IsExpUWT*`, `IsExpWT*`), and
     the hierarchy `EXP-SPT ⟹ EXP-PT ⟹ EXP-QPT ⟹ EXP-UWT ⟹ EXP-WT`.
  3. `TechnicalLemmas.lean` (Section 4, Appendix): Lemma 8, Lemma 9, Lemma 10, and
     stretched-exponential threshold estimates for Theorem 4.
  4. `PolynomialAndQuasiPolynomial.lean` (Section 1 Introductory Theorem & Section 3): universal
     $r = 1$ sampling constant `dkuConstantOne`, Theorem 4, Corollary 5 and `EXP-SPT` / `EXP-PT`
     equivalences, and Corollary 6.
  5. `WeakTractability.lean` (Section 2 equivalences & Section 3): sublinear logarithmic limit
     transfer (Equation (3)), Theorem 7, and `EXP-UWT` / `EXP-WT` equivalences.
  6. `AnalyticWitness.lean` & `AnalyticTractability.lean` (Section 1 analytic function-space
     benchmarks): infinite-dimensional multivariate analytic trigonometric Hilbert spaces on
     $\mathbb{T}^d$ with exact widths $\mathrm{e}^{-(\lfloor n / d \rfloor + 1)}$ and end-to-end
     instantiations of Theorem 4, Corollaries 5–6, and Theorem 7.

---

## Source Correspondence Table (`20230202-std-exp-tract.tex`)

All paper declarations below live in `namespace Papers.arxiv_2205_04141`.

| Source item (`20230202-std-exp-tract.tex`) | Lines | Lean declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Section 1: Class $\mathcal{A}$ & widths $e_n, g_n, a_n, c_n$ | 162–207 | `MeasureTheory.FunctionSpaceL2`, `MeasureTheory.linearSamplingWidth`, `MeasureTheory.samplingWidth`, `MeasureTheory.linearWidth`, `MeasureTheory.gelfandWidth` | `L2SamplingWidth/Basic.lean` |
| Section 1: Complexities $n^{\mathrm{std}}, n^{\mathrm{all}}, n^{\mathrm{std\text{-}lin}}$ | 212–238 | `stdComplexity`, `allComplexity`, `stdLinComplexity`, `allComplexity_le_stdComplexity`, `stdComplexity_le_stdLinComplexity` | `InformationComplexity.lean` |
| Section 1: Equations (1) and (2) | 256–273 | `gelfandWidth_le_exp_of_allComplexity_le_Ioc`, `gelfandWidth_le_exp_of_allComplexity_le_Ioo`, `allComplexity_le_of_gelfandWidth_le_exp` | `InformationComplexity.lean` |
| Section 1: Introductory Theorem (unnumbered; see Corollary 5) | 280–292 | `exists_const_stdLinComplexity_le_of_poly_log`, `exists_stdLinComplexity_le_of_allComplexity_poly_log` | `PolynomialAndQuasiPolynomial.lean` |
| Theorem 1 | 381–395 | `dolbeault_krieg_ullrich_samplingWidth_le`, `exists_nat_linearSamplingWidth_le_of_summable` | `InformationComplexity.lean` |
| Theorem 2 | 402–407 | `linearWidth_le_one_add_sqrt_mul_gelfandWidth`, `linearWidth_le_two_sqrt_mul_gelfandWidth` | `InformationComplexity.lean` |
| Section 2: Tractability notions & hierarchy | 441–475 | `IsExpSPTComplexity`..`IsExpWTComplexity`, `IsExpSPTAll`..`IsExpWTStdLin`, `IsExpSPTComplexity.isExpPTComplexity`..`IsExpUWTComplexity.isExpWTComplexity` | `TractabilityDefs.lean` |
| Section 2: Tractability equivalences (`EXP-SPT`, `EXP-PT`, `EXP-UWT`, `EXP-WT`) | 478–490 | `isExpSPTAll_iff_isExpSPTStd`, `isExpPTAll_iff_isExpPTStd`, `isExpUWTAll_iff_isExpUWTStd`, `isExpWTAll_iff_isExpWTStd` | `PolynomialAndQuasiPolynomial.lean`, `WeakTractability.lean` |
| Theorem 4 | 520–623 | `stdComplexity_le_stdLinComplexity_le_of_allComplexity_le` | `PolynomialAndQuasiPolynomial.lean` |
| Corollary 5 | 629–652 | `exists_const_stdLinComplexity_le_of_poly_log`, `IsExpSPTAll.isExpSPTStd`, `IsExpPTAll.isExpPTStd` | `PolynomialAndQuasiPolynomial.lean` |
| Corollary 6 | 666–732 | `exists_const_stdComplexity_le_of_qpt`, `exists_stdComplexity_le_of_allComplexity_qpt`, `IsExpQPTAll.isExpUWTStd` | `PolynomialAndQuasiPolynomial.lean` |
| Theorem 7 and Equation (3) | 740–801 | `tendsto_log_stdLinComplexity_of_tendsto_log_allComplexity`, `IsExpUWTAll.isExpUWTStd`, `IsExpWTAll.isExpWTStd` | `WeakTractability.lean` |
| Lemma 8 | 811–825 | `tsum_add_one_rpow_one_half_mul_exp_le_integral`, `tsum_nat_add_one_rpow_one_half_mul_exp_le_integral` | `TechnicalLemmas.lean` |
| Lemma 9 | 827–864 | `integral_Ioi_rpow_one_half_mul_exp_le`, `integral_Ioi_nat_rpow_one_half_mul_exp_le` | `TechnicalLemmas.lean` |
| Lemma 10 | 866–891 | `rpow_mul_exp_neg_div_rpow_le`, `nat_rpow_mul_exp_neg_div_rpow_le` | `TechnicalLemmas.lean` |
