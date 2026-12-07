# Better Bounds for the Union-Closed Sets Conjecture (`arXiv:2212.12500v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stijn Cambie, *"Better bounds for the union-closed sets conjecture using
the entropy approach"* (`arXiv:2212.12500v2`).

## Source & Attribution

- **Title**: *Better bounds for the union-closed sets conjecture using the entropy approach*
- **Author(s)**: Stijn Cambie
- **Copyright**: Copyright © 2022 Stijn Cambie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.12500 (`arXiv:2212.12500v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every module and theorem in `Papers/arxiv_2212_12500/` is verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

In Section 3.3 of the preprint, the four-variable optimization over
three-point distributions supported on `{a₁, a₂, 1}` is checked numerically using Maple. In this
formalization, that step is proved unconditionally in Lean under standard Lean axioms by combining an
analytic concavity reduction (`Verification.lean`) with certified dyadic-reduced rational `atanh`
entropy enclosures (`Defs.lean`, `QInterval.lean`) and verified 2D Bernstein biquadratic
box-subdivision certificates (`BoxCert.lean`, `Family1.lean`, `FamilyVerification.lean`,
`RangeVerification.lean`).

Theorem 3 in the preprint omits the non-triviality hypothesis `ℱ ≠ {∅}`
(`∃ A ∈ ℱ, A.Nonempty`); see [Formalization Notes](#formalization-notes) and `counterexample_thr_improvement_singleton_empty`.

## Module Map

| Module | Source section / contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2212_12500/Defs.lean) | Constants `alpha₀ = 0.0356069`, `c₀ = 0.3823455`, base-2 binary entropy `binEntropy₂`, `SawinInequality` (Question 2, Equation (1)), `DiscreteSawinInequality`, `ThreePointSawinBound`, computable `atanh` enclosures |
| [`UpperBound.lean`](Papers/arxiv_2212_12500/UpperBound.lean) | `{0, 1}` equality (`sawinGap_eq_zero_of_zero_one`), roots `b₁, b₂` of `cambieRootFn`, `cOfRoot b₂ ∈ (0.38234553, 0.38234554)` (`> c₀`), optimal mixture `alphaOpt b₂`, perturbation refutations above `cOfRoot b₂`, endpoint refutations at `α = 0, 1` (Section 2.3) |
| [`QInterval.lean`](Papers/arxiv_2212_12500/QInterval.lean) | Computable rational interval arithmetic `QVal`, tangent linearization, partition checks, and small-argument `[0, 1/100]` estimates |
| [`BoxCert.lean`](Papers/arxiv_2212_12500/BoxCert.lean) | Concavity/secant bounds and 2D Bernstein biquadratic box-subdivision soundness (`BoxCert`, `checkBoxCert_sound`, `sawinBiQuadOk_sound`, `sawinBiQuadOkRangeSlack_sound`) |
| [`Family1.lean`](Papers/arxiv_2212_12500/Family1.lean) | Verification of Family 1 (`p₁ = 0 ∨ p₂ = 0`, two-point boundary distributions) at `(alpha₀, c₀)` (`family1_nonneg`) and uniformly across the optimal box (`family1_nonneg_of_zero_slope`) |
| [`Verification.lean`](Papers/arxiv_2212_12500/Verification.lean) | Analytic concavity reduction from 4-parameter three-point distributions to Families 1–3 (`threePointSawinGap_nonneg_of_families`, `threePointSawinGap_nonneg_of_families_gen`) |
| [`FamilyVerification.lean`](Papers/arxiv_2212_12500/FamilyVerification.lean) | Verification of Families 2 and 3, `threePointSawinBound_alpha₀_c₀`, and strict constant-RV bound `strict_const_sawin_bound` |
| [`RangeVerification.lean`](Papers/arxiv_2212_12500/RangeVerification.lean) | Uniform verification of Families 2–3 over `[0.0356068, 0.0356072] × [0.3823455, 0.38234554]`, `threePointSawinBound_of_zero_slope`, and `strict_const_sawin_bound_of_range` |
| [`Quantization.lean`](Papers/arxiv_2212_12500/Quantization.lean) | Uniform mesh quantization + dominated convergence lifting `DiscreteSawinInequality` to `SawinInequalityLe` and `SawinInequality` |
| [`SupportReduction.lean`](Papers/arxiv_2212_12500/SupportReduction.lean) | Mass-splitting lemmas `lem_red1_finite` (Lemma 4), `lem_red_part2_finite` (Lemma 5), support reduction off `(1/2, 1)`, and Karamata submodularity (Claim 7) |
| [`ThreePointCoupling.lean`](Papers/arxiv_2212_12500/ThreePointCoupling.lean) | Rearrangement / quantile-coupling variational lower bound (`quantile_coupling_lower_bound`, Lemma 6) on `[0, 1/2]` |
| [`ThreePointKKT.lean`](Papers/arxiv_2212_12500/ThreePointKKT.lean) | Compactness of `sawinFeasible`, boundary zero-support estimate, and separating-hyperplane KKT multipliers (`kkt_multipliers`, Lemma 8) |
| [`ThreePointReduction.lean`](Papers/arxiv_2212_12500/ThreePointReduction.lean) | Full reduction `discreteSawinInequality_of_threePoint` from finite-support distributions to `ThreePointSawinBound` (Section 3.2) |
| [`Coupling.lean`](Papers/arxiv_2212_12500/Coupling.lean) | Dependent element-wise coupling `(A, B, C)` on `couplingSpace n`, entropy bounds, chain-rule feasibility, data processing, and `k = 0` reduction (Section 4) |
| [`MainTheorem.lean`](Papers/arxiv_2212_12500/MainTheorem.lean) | `sawinInequality_alpha₀_c₀`, exact Question 2 optimum `sawinInequality_at_root` & `question2_sawinInequality_isGreatest` (`IsGreatest` at `cOfRoot b₂`), sharp repaired `exists_mem_freq_ge_c₀`, `exists_mem_freq_ge_c₀_type`, `exists_mem_freq_ge_cOfRoot`, consistency with Conjecture 1, and `counterexample_thr_improvement_singleton_empty` |

## Main Formalized Results

- `Papers.arxiv_2212_12500.question2_sawinInequality_isGreatest` /
  `question2_sawinInequalityLe_isGreatest` / `question2_discreteSawinInequality_isGreatest`
  (and `isGreatest_sawinInequality_cOfRoot` / `sawinInequality_at_root`): resolves Question 2
  with zero gap by certifying Sawin's entropy inequality at the exact transcendental optimum
  `(alphaOpt b₂, cOfRoot b₂)` and proving `IsGreatest {c | ∃ α ∈ [0, 1], SawinInequality α c} cOpt`
  with `cOpt = cOfRoot b₂ ∈ (0.38234553, 0.38234554)`.
- `Papers.arxiv_2212_12500.sawinInequality_alpha₀_c₀` / `sawinInequalityLe_alpha₀_c₀` /
  `discreteSawinInequality_alpha₀_c₀`: Sawin's entropy inequality holds for all `[0, 1]`-valued
  identically distributed random variables `(p, q, r)` (`p, q` independent) with `E[p] ≤ 0.3823455`
  at mixture weight `alpha₀ = 0.0356069`.
- `Papers.arxiv_2212_12500.exists_root_b₂` / `cOfRoot_gt_c₀` /
  `not_sawinInequality_of_gt_cOpt`: certifies `cOfRoot b₂ > 0.38234553 > c₀` and proves that
  Sawin's inequality fails for every `c > cOfRoot b₂` and every `α ∈ [0, 1]`.
- `Papers.arxiv_2212_12500.not_sawinInequality_alpha_one_quarter` and
  `not_sawinInequality_alpha_zero`: neither pure dependent (`α = 1`) nor pure independent
  (`α = 0`) sampling reaches `c₀`.
- `Papers.arxiv_2212_12500.exists_mem_freq_ge_c₀` / `exists_mem_freq_ge_c₀_type` (and
  `exists_mem_freq_ge_cOfRoot` / `exists_mem_freq_ge_cOfRoot_type`): every union-closed family `ℱ`
  containing at least one nonempty set has an element belonging to at least `0.3823455 * ℱ.card`
  (and `cOfRoot b₂ * ℱ.card`) sets of `ℱ`.
- `Papers.arxiv_2212_12500.unionClosedSetsConjecture_implies_exists_mem_freq_ge_c₀`: consistency
  with Frankl's union-closed conjecture `Finset.FranklUnionClosedConjecture` (Conjecture 1).
- `Papers.arxiv_2212_12500.counterexample_thr_improvement_singleton_empty`: counterexample on
  `ℱ = {∅}` to Theorem 3 when `∃ A ∈ ℱ, A.Nonempty` is omitted.

## Formalization Notes

This section records discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2212.12500v2`) when formalizing the arguments
in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing non-triviality assumption in Theorem 3

- **Source location**: `main.tex`, lines 141–144 (Theorem 3) and lines 634–636
  (Proof of Theorem 3, `arXiv:2212.12500v2`).
- **Discrepancy**: Theorem 3 is stated for any *"nonempty union-closed family $\mathcal{F} \subset 2^{[n]}$"*,
  and its proof immediately asserts *"Without loss of generality, we can assume that $1$ appears in
  at least one set in $\mathcal{F}$."* Without excluding the singleton empty family
  $\mathcal{F} = \{\emptyset\}$ (equivalently assuming $\mathcal{F}$ contains at least one nonempty
  set, as stated earlier in `main.tex:82` and Conjecture 1 at `main.tex:85–87`),
  no element appears in any set of $\mathcal{F}$.
- **Counterexample in Lean**: `Papers.arxiv_2212_12500.counterexample_thr_improvement_singleton_empty`
  in `Papers/arxiv_2212_12500/MainTheorem.lean` constructs $\mathcal{F} = \{\emptyset\}$ on `Fin 1`,
  verifies `ℱ.Nonempty` and `ℱ.IsUnionClosed`, and proves that no `i : Fin 1` satisfies
  `(c₀ : ℝ) * (ℱ.card : ℝ) ≤ (ℱ.memberFreq i : ℝ)` since every member frequency is `0` while
  `0 < c₀`.
- **Formalized repair**: `Papers.arxiv_2212_12500.exists_mem_freq_ge_c₀`,
  `Papers.arxiv_2212_12500.exists_mem_freq_ge_c₀_type`, and their exact-root counterparts
  `exists_mem_freq_ge_cOfRoot` / `exists_mem_freq_ge_cOfRoot_type` replace the bare nonemptiness
  condition with `∃ A ∈ ℱ, A.Nonempty` (equivalent for nonempty union-closed families to
  `ℱ ≠ {∅}`), matching the paper's proof on line 635 and Conjecture 1.
