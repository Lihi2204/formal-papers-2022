# Formalization of arXiv:2212.01776

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Igor S. Sergeev,
*Notes on the complexity of coverings for Kronecker powers of symmetric matrices*
(`arXiv:2212.01776`, original Russian title: *Замечание о сложности покрытий для кронекеровых
степеней симметрических матриц*).

All definitions and theorems live in `namespace Papers.arxiv_2212_01776` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Notes on the complexity of coverings for Kronecker powers of symmetric matrices*
- **Author(s)**: Igor S. Sergeev
- **Copyright**: Copyright © 2022 Igor S. Sergeev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01776 (`arXiv:2212.01776v1`); arXiv:2212.01776
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The source paper is written in Russian; its two numbered results are **Теорема 1** (`\label{main}`,
Theorem 1) and **Следствие 1** (Corollary 1), alongside Section 1 foundational properties, the
commutative-semiring remark, the asymmetric matrix counterexample `[[1, 1], [0, 0]]`, the running
`D_4` (`t = 2`) examples, and the general Kneser–Sierpiński covering family `F_t`, `G_t`.

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2212_01776` | Thin umbrella re-exporting all public modules below. |
| `Papers.arxiv_2212_01776.Defs` | Combinatorial rectangles (`Rectangle`), complexity `w`, narrowness `ρ`, spectral weight `σ`, covering modes (`SUM`, `OR`, `XOR`), `matrixComplexity`, `matrixSpectralWeight`, `kroneckerBool`/`kroneckerPowBool` bridged to `CslibFrontier` (`Matrix.kroneckerPow`), `TauCeti` (`Matrix.kroneckerPower`), and `Cslib` (`Cslib.Circuits.orDepthComplexity`), the asymmetric `[[1, 1], [0, 0]]` counterexample, and commutative-semiring weighted rectangles (`WeightedRectangle`, `semiringComplexity`). |
| `Papers.arxiv_2212_01776.Characteristic` | Covering functionals (`charFun` `χ_F`, `IsCompact`, `lambdaInf`, `lambdaRoot` `λ_F`, `IsOneSided`, `muCoeff` `μ_G`, `piFun` `π_G`), convexity and root structure of `χ_F`, compactness characterization `χ'_F(0) > 0`, one-sided behavior (`λ_F = -∞`), quality-coefficient bounds and limit `π_G(x) → μ_G` as `x → 1⁺`, existence of discretization parameters `(λ, τ, γ)`, and binary simplex entropy / multinomial inequalities `(\ref{H+})`. |
| `Papers.arxiv_2212_01776.SynthesisDims` | Internal non-dependent dimension-pair synthesis engine proving the step-I bucket majorization, migration-window invariant, exact iterated `G`-evolution potential, and `O(σ(F)^n)` complexity bound. |
| `Papers.arxiv_2212_01776.Synthesis` | Boolean and commutative-semiring instantiations of the adaptive Kronecker synthesis algorithm and **Theorem 1** (`theorem_main`, `theorem_main_isBigO`, `theorem_main_of_compact`, `theorem_main_oneSided`, `theorem_main_semiring`). |
| `Papers.arxiv_2212_01776.KneserSierpinski` | Kneser–Sierpiński matrices `D_{2^t} ≅ D_2^{⊗t}` (`(\ref{D})`), block-splitting complexity lifting to all `n : ℕ`, binomial tail sums `s(m, k)`, greedy width-1 coverings `F_t` with exact `σ(F_t)` and `χ_{F_t}` formulas, and column coverings `G_t` with `σ(G_t) = (√2 + 1)^t` and `μ_{G_t} = (2 / (√2 + 1))^t`. |
| `Papers.arxiv_2212_01776.Corollary` | Running `D_4` (`t = 2`) bounds, formal counterexample `footnote_four_counterexample` for footnote 4, rational-arithmetic verification for `t = 15`, **Corollary 1** (`corol_kneserSierpinski`, `corol_kneserSierpinski_isBigO`, `corol_kneserSierpinski_isLittleO`, `corol_kneserSierpinski_explicit_1251`), and a concrete `ℤ`-semiring witness `theorem_main_semiring_witness_int`. |

## Coverage of Paper Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2212_01776` |
| :--- | :--- |
| Section 1: `w(R) ≥ 2 σ(R)`, `L_2(A) ≥ 2 σ(A)` (lines 94–98) | `Rectangle.two_mul_spectralWeight_le_complexity`, `two_mul_matrixSpectralWeight_le_matrixComplexity` |
| Section 1: `σ(F ⊗ H) = σ(F) σ(H)` & Kronecker composition (lines 107–110) | `IsCovering.kroneckerCovering`, `coveringSpectralWeight_kroneckerCovering`, `IsCovering.kroneckerChoice_covering` |
| Section 1: Asymmetric matrix `[[1, 1], [0, 0]]` example (line 120) | `asymTwoMatrix_spectralWeight_le`, `asymTwoMatrix_complexity_ge` |
| Section 1, footnote 2: `w(R) = (√ρ(R) + √(1/ρ(R))) σ(R)` (line 125) | `Rectangle.complexity_eq_narrowness_mul_spectralWeight` |
| Section 1, eq. `(\ref{D})`: `D_{2^t} ≅ D_2^{⊗t}` (lines 135–145) | `kneserSierpinskiMatrix_eq_reindex_kroneckerPow` |
| Section 2: `χ'_F(0) > 0` compactness criterion (lines 318–319) | `isCompact_iff_deriv_pos` |
| Section 2: `μ_G = (1/σ(G)) ∑ b_i`, `π_G(x) ≥ μ_G`, `π_G(x) → μ_G` (lines 335–341) | `muCoeff_eq_sum_cols_div`, `muCoeff_le_piFun`, `tendsto_piFun_nhdsWithin_one` |
| Section 2: Running `D_4` (`t = 2`) notes (lines 193–199, 324–329, 343–346, 360–364) | `coveringSpectralWeight_greedyCovering_two`, `coveringSpectralWeight_columnCovering_two`, `muCoeff_columnCovering_two`, `charFun_greedyCovering_two`, `lambdaRoot_greedyCovering_two_lt`, `logb_four_four_add_sqrt_three_lt`, `kneserSierpinski_bound_from_D4` |
| Section 2, **Теорема 1** (`\label{main}`, lines 348–358) | `theorem_main`, `theorem_main_isBigO`, `theorem_main_of_compact`, `theorem_main_oneSided`, `theorem_main_of_exists_lambda` |
| Section 1 remark: Commutative semiring extension (lines 82–91) | `theorem_main_semiring`, `theorem_main_semiring_witness_int` |
| Section 2, eq. `(\ref{H+})` & multinomial bound (lines 730–746) | `simplexEntropy_add_sum_logb_le`, `multinomial_le_two_rpow_simplexEntropy` |
| Section 3: Greedy covering `F_t` & `σ(F_t)` formula (lines 790–812) | `isCovering_sum_greedyCovering`, `coveringSpectralWeight_greedyCovering`, `charFun_greedyCovering` |
| Section 3: Column covering `G_t`, `σ(G_t)`, `μ_{G_t}` (lines 818–821) | `isCovering_sum_columnCovering`, `coveringSpectralWeight_columnCovering`, `muCoeff_columnCovering` |
| Section 3: `t = 15` bounds (`σ(F_{15}) < 442412`, `λ_{F_{15}} < -0.04`) (lines 824–825) | `coveringSpectralWeight_greedyCovering_15_lt`, `charFun_greedyCovering_15_neg_004`, `lambdaRoot_greedyCovering_15_lt`, `logb_spectralWeight_greedyCovering_15_lt` |
| Section 3, **Следствие 1** (`corol`, lines 827–829) | `corol_kneserSierpinski`, `corol_kneserSierpinski_isBigO`, `corol_kneserSierpinski_isLittleO`, `corol_kneserSierpinski_explicit_1251` |

## Upstream Reused Declarations

- `Mathlib.LinearAlgebra.Matrix.Kronecker` (`Matrix.kroneckerMap`)
- `Mathlib.Data.Nat.Choose.Multinomial` (`Nat.multinomial`, `Finset.sum_pow_eq_sum_piAntidiag`)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank` (`Matrix.kroneckerPow`, bridged via `kroneckerPowBool_toNat_eq_kroneckerPow` and used directly in `theorem_main_semiring`)
- `TauCeti.LinearAlgebra.Matrix.Kronecker.Power` (`Matrix.kroneckerPower`, bridged via `kroneckerPowBool_toNat_eq_kroneckerPower`)
- `CslibFrontier.Computability.Circuit.Rectifier.Basic` (`Cslib.Circuits.RectifierCircuit`, `Cslib.Circuits.orDepthComplexity`, bridged via `orDepthComplexity_two_le_matrixComplexity`)

## Formalization Notes

- **Original language and labels:** The source preprint (`arXiv:2212.01776`, `main.tex`) is written in Russian; its main statements are labeled `Теорема 1` (Theorem 1) and `Следствие 1` (Corollary 1). All Lean declarations, docstrings, and documentation here are presented in English with 1:1 mappings to the Russian labels.
- **Footnote 4 (`main.tex` lines 312–316, `arXiv:2212.01776`):** Footnote 4 observes that compactness of a covering `F` implies `b_i < a_i` for some rectangle `R_i ∈ F`, and infers from this that `χ_F(x) → +∞` as `x → -∞`, making the minimal real root `λ_F` well-defined. While compactness does indeed imply `∃ R ∈ F, R.cols.card < R.rows.card` (`Papers.arxiv_2212_01776.IsCompact.exists_gt`), terms with `b_i < a_i` satisfy `(a_i / b_i)^x → 0` as `x → -∞`; divergence to `+∞` and existence of a finite negative root instead require a rectangle with `a_i < b_i` (two-sidedness). For any one-sided compact covering — such as the paper's own compensating covering `G_2` of `D_4` (`main.tex` lines 196–198, 331–333) — `χ_F(x) < 0` for all `x < 0`, `χ_F` approaches a negative finite limit as `x → -∞`, and no negative real root exists. This behavior is formally witnessed under standard Lean axioms by `Papers.arxiv_2212_01776.footnote_four_counterexample` (showing `G_2` is a compact `SUM`-covering of `D_4` with `χ_{G_2}(x) → 1 - (3 + 2√2) < 0` as `x → -∞` and no negative real root). Accordingly, Theorem 1 is formalized in two complementary forms:
  1. `Papers.arxiv_2212_01776.theorem_main` (and `theorem_main_isBigO`), which adds the exact two-sidedness hypothesis `∃ R ∈ F, R.rows.card < R.cols.card` ensuring `lambdaRoot F : ℝ` is the unique negative root of `χ_F` (this holds for all greedy coverings `F_t`, including `F_2` and `F_{15}`);
  2. `Papers.arxiv_2212_01776.theorem_main_of_compact` (and `theorem_main_oneSided`), which replaces `lambdaRoot F` with the extended-real infimum `lambdaInf F : EReal` (taking value `⊥ = -∞` on one-sided compact coverings) and holds for every compact covering `F` without a two-sidedness assumption.
- **Numerical verification for `t = 15` (`main.tex` lines 824–828):** The bounds `σ(F_{15}) < 442412`, `χ_{F_{15}}(-0.04) < 0` (hence `λ_{F_{15}} < -0.04`), `σ(G_{15}) / σ(F_{15}) < μ_{G_{15}}^{2 λ_{F_{15}}}`, and `log_{2^{15}} σ(F_{15}) < 1.251` are proved directly in Lean via exact rational radical inequalities under standard Lean axioms (`norm_num` / `linarith`, with zero `native_decide`).
