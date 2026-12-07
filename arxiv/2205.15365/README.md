# Metrics on $\mathbb{N}$ and the Distribution of Sequences (`arXiv:2205.15365v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All discrepancies listed below refer to the compiled LaTeX source `main.tex` (`arXiv:2205.15365v1`), under the paper's standing assumptions. Each item is accompanied by a compiling Lean 4 counterexample on genuine mathematical carriers and a formal repair inside `Papers.arxiv_2205_15365`.

### 1. Preimage interval in the definition of asymptotic distribution function
- **Location**: `main.tex`, Section 2.2, lines 208–212, asymptotic distribution equation (labeled `asdf`).
- **Note**: The equation labeled `asdf` defines the asymptotic distribution function via $F(x) = d(v^{-1}([0, x)))$, rather than $d(v^{-1}((-\infty, x)))$ (whereas line 120 of Section 1 writes $v(n) < x$ and line 267 writes $(-\infty, x_j)$). For bounded sequences taking negative values, $d(v^{-1}([0, x)))$ fails to capture the distribution and does not converge to $1$ as $x \to \infty$.
- **Counterexample**: [`counterexample_asdf_nonneg_preimage`](Papers/arxiv_2205_15365/ErrataCounterexamples.lean) constructs $v(n) = \{n\sqrt{2}\} - 1 \in [-1, 0]$ and $F(x) = \max(0, \min(x + 1, 1))$, showing that $F$ is the continuous monotone asymptotic distribution function of $v$ on $(-\infty, x)$ with $F(-1) = 0$ and $F(0) = 1$, yet $v^{-1}([0, x)) = \emptyset$ has asymptotic density $0$ for every $x \in \mathbb{R}$.
- **Formalization**: [`HasAsymptoticDistFun`](Papers/arxiv_2205_15365/Distribution.lean) uses `v ⁻¹' Set.Iio x` (`(-\infty, x)`).

### 2. Omitted statistical independence in sum of sequences with continuous asymptotic distribution functions
- **Location**: `main.tex`, Section 2.2, lines 280–282 (Point 5).
- **Note**: The statement cites "the conditions of Point 4 (labeled `INDEP`)" (value interval $[a, b]$ with $a < b$ and continuous marginal asymptotic distribution functions) without explicitly including statistical independence of $v_1, \dots, v_k$ (and $k \ge 1$ implicit in 1-based indexing). Without independence, the sum $v_1 + \dots + v_k$ need not have a continuous asymptotic distribution function.
- **Counterexample**: [`counterexample_sum_continuous_adf_without_indep`](Papers/arxiv_2205_15365/ErrataCounterexamples.lean) exhibits $v_0(n) = \{n\sqrt{2}\}$ and $v_1(n) = 1 - \{n\sqrt{2}\}$ in $[0, 1]$, both uniformly distributed modulo $1$ (hence having continuous asymptotic distribution functions), whose sum $v_0 + v_1 \equiv 1$ has a step distribution function jumping at $1$ and admits no continuous asymptotic distribution function.
- **Formalization**: [`hasAsymptoticDistFun_sum_of_areStatisticallyIndependent`](Papers/arxiv_2205_15365/Distribution.lean) includes `0 < k` and `AreStatisticallyIndependent v`.

### 3. Converse of closure characterization of $\nu^*$-measurability
- **Location**: `main.tex`, Section 3, lines 389–402 (Point 12, labeled `measrpcont`).
- **Note**: The statement asserts that $S \subset \mathbb{N}$ is $\nu^*$-measurable if and only if $\mathrm{cl}(\iota(S))$ is a $P$-continuity set. While the forward implication holds, the proof in lines 396–400 rewrites $P(\mathrm{cl}(S) \cap \mathrm{cl}(\mathbb{N} \setminus S))$ as $P(\partial \mathrm{cl}(S))$, which requires $\mathrm{int}(\mathrm{cl}(\iota(S))) \cap \mathrm{cl}(\iota(S^c))$ to be $P$-null. When both $\iota(S)$ and $\iota(S^c)$ are dense in $M$, $\mathrm{cl}(\iota(S)) = M$ is a $P$-continuity set ($\partial M = \emptyset$), yet $\nu^*(S) + \nu^*(S^c) = 2 \neq 1$, so $S \notin \mathcal{D}_\nu$.
- **Counterexample**: [`exists_isPContinuitySet_closure_not_mem_measureDensityMeasurable`](Papers/arxiv_2205_15365/MeasureDensity.lean) constructs an explicit injective dense embedding `ℕ+ → [0, 1]` (using rationals and $\{q + \sqrt{2}\}$ under Lebesgue measure) and a subset `S ⊆ ℕ+` whose closure is `[0, 1]` (a $P$-continuity set), yet `S ∉ measureDensityMeasurable X`.
- **Formalization**: [`mem_measureDensityMeasurable_iff_measure_inter_eq_zero`](Papers/arxiv_2205_15365/MeasureDensity.lean) gives the unconditional equivalence via `X.P (closure (X.emb '' S) ∩ closure (X.emb '' Sᶜ)) = 0`, and [`mem_measureDensityMeasurable_iff_isPContinuitySet_closure`](Papers/arxiv_2205_15365/MeasureDensity.lean) proves the $P$-continuity equivalence under the hypothesis `X.P (interior (closure (X.emb '' S)) ∩ closure (X.emb '' Sᶜ)) = 0`.

### 4. Linear regression intercept, residual dispersion, and unit correlation
- **Location**: `main.tex`, Section 4, lines 722–733 (regression formulas and Point 25).
- **Discrepancies**:
  1. Line 724 defines $b = E(v) - a E(u)$ instead of $b = E(u) - a E(v)$, inconsistent with the linear relation $u(n) = a v(n) + b$ in line 732.
  2. Line 728 prints $D^2(u(n) - a v(n) + b) = (1 - \rho(u, v)) D^2(u)$, omitting the square on $\rho(u, v)$ (it should be $(1 - \rho(u, v)^2) D^2(u)$) and writing $+ b$ rather than $- b$.
  3. Point 25 (lines 731–733) omits the non-constancy assumption on $u$ and $v$ from line 716: when $u = 0$ and $v$ is non-constant, $u = a v + b$ holds ($a = b = 0$), while $D^2(u) = 0$ makes the denominator of $\rho(v, u)$ vanish (evaluating to `0` under totalized division rather than `1`).
- **Counterexamples**: [`counterexample_regIntercept_swapped`](Papers/arxiv_2205_15365/ErrataCounterexamples.lean), [`counterexample_dispersion_sub_reg_unsquared`](Papers/arxiv_2205_15365/ErrataCounterexamples.lean), and [`counterexample_corrCoeff_eq_one_const`](Papers/arxiv_2205_15365/ErrataCounterexamples.lean) construct explicit residue-class indicator witnesses uniformly continuous with respect to `polyadicMetric` refuting each literal formula/omission.
- **Repairs**: [`regIntercept`](Papers/arxiv_2205_15365/NaturalMetric.lean), [`dispersion_sub_reg_eq`](Papers/arxiv_2205_15365/NaturalMetric.lean), and [`corrCoeff_eq_one_iff`](Papers/arxiv_2205_15365/NaturalMetric.lean) include the corrected definitions, squared correlation factor, and non-constancy hypotheses.

### 5. Fractional-part reduction in $v_1(n) = v(n) + 1/n$
- **Location**: `main.tex`, Section 6, lines 918–920 (Example 5).
- **Note**: For a sequence $\{v(n)\}$ uniformly distributed modulo $1$, Example 5 sets $v_1(n) = v(n) + \frac{1}{n}$ without reducing modulo $1$. Without fractional-part reduction, $v_1(n)$ need not remain in $[0, 1]$, and whenever any term exceeds $1$ while having the $[0, 1]$ uniform distribution function, $v_1$ fails both `[0, 1]`-valued uniform distribution modulo $1$ and natural continuity (for instance when $v(n) = \{n\sqrt{2}\}$, where $v_1(1) = \sqrt{2} > 1$).
- **Counterexample**: [`not_isNaturallyContinuous_fract_nat_mul_sqrt_two_add_one_div`](Papers/arxiv_2205_15365/MetricConstructions.lean) proves that unreduced $n \mapsto \{n\sqrt{2}\} + 1/n$ is not naturally continuous.
- **Formalization**: Taking the fractional part $n \mapsto \{v(n) + 1/n\}$ preserves uniform distribution modulo $1$ ([`isUniformlyDistributedModOne_fract_add_one_div`](Papers/arxiv_2205_15365/MetricConstructions.lean)) and natural continuity when injective (in particular for $v(n) = \{n\sqrt{2}\}$ in [`isNaturallyContinuous_fract_fract_nat_mul_sqrt_two_add_one_div`](Papers/arxiv_2205_15365/MetricConstructions.lean)), while remaining not jointly naturally continuous with $v$ ([`not_isJointlyNaturallyContinuous_fract_add_one_div`](Papers/arxiv_2205_15365/MetricConstructions.lean)).

### 6. Omitted statistical independence in Point 32 (labeled `naturalmetric1`)
- **Location**: `main.tex`, Section 7, lines 956–966 (Point 32, labeled `naturalmetric1`).
- **Note**: Lines 956–960 state that one-to-one sequences $\{v_k(n)\}$ in $[a, b]$ having continuous increasing asymptotic distribution functions $F_k$ are jointly naturally continuous, omitting the statistical independence hypothesis (which is immediately assumed in the proof starting at line 963 and used in the decomposition equations labeled `eee`–`eeee`). Without statistical independence, the family need not be jointly naturally continuous.
- **Counterexample**: [`counterexample_jointlyNaturallyContinuous_without_indep`](Papers/arxiv_2205_15365/ErrataCounterexamples.lean) exhibits a countable family of pairwise distinct, injective, `[0, 1]`-valued, individually naturally continuous sequences having common asymptotic distribution function $\max(0, \min(x, 1))$ (taking $v_0(n) = \{n\sqrt{2}\}$, $v_1(n) = \{v_0(n) + 1/n\}$, and $v_{k+2} = \mathrm{haltonCoord}_k$) that fails `IsJointlyNaturallyContinuousFamily`.
- **Formalization**: [`isJointlyNaturallyContinuousFamily_of_statisticallyIndependent`](Papers/arxiv_2205_15365/IndepNaturalMetric.lean) (and [`isJointlyNaturallyContinuousFamily_of_statisticallyIndependent_of_injective_zero`](Papers/arxiv_2205_15365/IndepNaturalMetric.lean)) includes `∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1)`.

## Source & Attribution

- **Title**: *Metrics on N and the distribution of sequences*
- **Author(s)**: Milan Paštéka
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2205.15365 (`arXiv:2205.15365`); arXiv math.NT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes Milan Paštéka, *Metrics on $\mathbb{N}$ and the distribution of sequences* (`arXiv:2205.15365v1`, `main.tex`) in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.

Every compiled section, definition, construction, numbered theorem, lemma/point, and mathematical example in `main.tex` (Sections 2–7, lines 131–1055) is formalized inside `namespace Papers.arxiv_2205_15365`. All statements are built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- `PNat.upperNaturalDensity` (`PaperLib.Combinatorics.Additive.AbstractDensity`) and `Dynamics.upperNaturalDensity` (`PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic`), bridged to `upperAsymptoticDensity` and `asymptoticDensity`;
- `TauCeti.Probability.empiricalMeasure` and `Measure.continuous_cdf_of_noAtoms` (`TauCeti.Probability.Process.EmpiricalMeasure`, `TauCeti.Probability.Cdf`);
- Weyl equidistribution and Halton radical-inverse discrepancy (`PaperLib.NumberTheory.Equidistribution.{Basic,Polynomial}`, `PaperLib.NumberTheory.Discrepancy.Sequence`);
- Bounded strong law of large numbers `ProbabilityTheory.iIndepFun.ae_tendsto_sum_range_div_atTop_of_abs_le` (`PaperLib.Probability.Concentration.BoundedLil`);
- Mathlib `MetricSpace`, `UniformSpace.Completion`, `CompactSpace`, `StieltjesFunction`, `RealRMK.rieszMeasure`, `MeasureTheory.Measure`, and `ProbabilityTheory.iIndepFun`.

Several theorems strictly generalize the source statements (e.g., `ae_tendsto_sum_comp_seqExt_sub_integral` and `ae_exists_antitone_pos_tendsto_sum_comp_sub_integral` hold for any function continuous on `[a, b]` without requiring monotonicity of `f` or continuous asymptotic distributions for `f(v_j)`), and `isJointlyNaturallyContinuousFamily_haltonCoord`, `exists_isNaturalMeasure_haltonIndepMetric`, and `haltonCoord_section7_witness` verify joint satisfiability of the multi-sequence hypotheses on the genuine Halton sequence. Compiled-source discrepancies requiring adjusted hypotheses or formulas are documented with compiling genuine-carrier counterexamples in `## Formalization Notes`.

## Module Map

| Module | Source Coverage (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`AsymptoticDensity.lean`](Papers/arxiv_2205_15365/AsymptoticDensity.lean) | Section 1 Notation & Section 2.1 (L131–205) | `cesaroAvg`, `hasMeanVal`, `meanVal`, `dispersion`, `upperAsymptoticDensity`, `asymptoticDensitySystem`, `IsQAlgebra`, `IsDensityOn`, `isQAlgebra_asymptoticDensitySystem`, `isDensityOn_asymptoticDensitySystem` |
| [`Distribution.lean`](Papers/arxiv_2205_15365/Distribution.lean) | Section 2.2 (L206–283) | `HasAsymptoticDistFun`, `HasWeakAsymptoticDistFun`, `hasAsymptoticDistFun_iff_tendsto_cesaroAvg_integral`, `IsUniformlyDistributedModOne`, `isUniformlyDistributedModOne_iff_tendsto_pow`, `AreStatisticallyIndependent`, `HasJointAsymptoticDistFun`, `areStatisticallyIndependent_iff_joint_eq_prod`, `hasAsymptoticDistFun_sum_of_areStatisticallyIndependent` |
| [`MetricSpaceUD.lean`](Papers/arxiv_2205_15365/MetricSpaceUD.lean) | Section 2.3 (L284–368) | `IsUniformlyDistributedIn`, `weaklyRegular_of_metric_probabilityMeasure`, `IsPContinuitySet`, `isUniformlyDistributedIn_iff_forall_isPContinuitySet`, `isSetAlgebra_isPContinuitySet`, `countable_not_isPContinuitySet_ball`, `exists_strictMono_tendsto_isPContinuitySet_ball`, `isTopologicalBasis_isPContinuitySet_ball` |
| [`MeasureDensity.lean`](Papers/arxiv_2205_15365/MeasureDensity.lean) | Section 3 (L369–579) | `MeasureDensitySpace`, `measureOuterDensity`, `measureDensityMeasurable`, `mem_measureDensityMeasurable_iff_isPContinuitySet_closure`, `exists_isPContinuitySet_closure_not_mem_measureDensityMeasurable`, `seqExt`, `measureDensityMeasurable_preimage_Iio_of_continuousAt`, `continuous_measureDistFun_iff_measure_seqExt_eq_zero`, `map_seqExt_eq_stieltjes`, `continuous_measureDistFun_comp_of_absolutelyContinuous`, `AreMeasureIndependent`, `iIndepFun_seqExt_of_areMeasureIndependent` |
| [`NaturalMetric.lean`](Papers/arxiv_2205_15365/NaturalMetric.lean) | Sections 4–5 (L584–872) | `IsNaturalMeasure`, `IsNaturalMetric`, `IsNaturallyContinuous`, `IsJointlyNaturallyContinuous`, `IsJointlyNaturallyContinuousFamily`, `upperAsymptoticDensity_le_measureOuterDensity`, `mem_asymptoticDensitySystem_of_mem_measureDensityMeasurable`, `hasAsymptoticDistFun_iff_cdf_seqExt_eq`, `hasMeanVal_eq_integral_seqExt`, `dispersion_eq_zero_iff_const`, `corrCoeff`, `regSlope`, `regIntercept`, `dispersion_sub_reg_eq`, `corrCoeff_eq_one_iff`, `eq_of_same_weakAsymptoticDistFun_of_meanVal_mul`, `isNaturalMetric_iff_exists_meanVal_and_pos_of_closedBall`, `isNaturalMetric_iff_ball_density_and_partition` |
| [`MetricConstructions.lean`](Papers/arxiv_2205_15365/MetricConstructions.lean) | Section 6 (L873–920) | `IsDecompSystem`, `partitionMetric`, `isNaturalMetric_partitionMetric`, `polyadicMetric`, `isNaturalMetric_polyadicMetric`, `isNaturallyContinuous_iff_exists_weakAsymptoticDistFun_strictMonoOn`, `not_isNaturallyContinuous_one_div`, `not_isJointlyNaturallyContinuous_fract_add_one_div`, `not_isNaturallyContinuous_fract_nat_mul_sqrt_two_add_one_div` |
| [`IndepNaturalMetric.lean`](Papers/arxiv_2205_15365/IndepNaturalMetric.lean) | Section 7, Part 1 (L924–994) | `exists_continuous_hasAsymptoticDistFun_iff_dense_and_tendsto`, `exists_continuous_hasAsymptoticDistFun_comp_of_piecewiseStrictMono`, `indepDyadicDecomp`, `indepSeqMetric`, `isNaturalMetric_indepSeqMetric`, `uniformContinuous_indepSeqMetric`, `isJointlyNaturallyContinuousFamily_of_statisticallyIndependent`, `iIndepFun_seqExt_of_statisticallyIndependent` |
| [`LawsOfLargeNumbers.lean`](Papers/arxiv_2205_15365/LawsOfLargeNumbers.lean) | Section 7, Part 2 (L997–1055) | `wllnGoodSet`, `wllnGoodSet_mem_and_density_ge`, `ae_tendsto_sum_comp_seqExt_sub_integral`, `ae_exists_antitone_pos_tendsto_sum_comp_sub_integral`, `ae_isUniformlyDistributedModOne_seqExt`, `ae_exists_strictAnti_pos_isUniformlyDistributedModOne` (and `_indepSeqMetric` specializations) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2205_15365/ErrataCounterexamples.lean) | Bridges, witness & formalization notes | `asymptoticDensity_eq_pnatUpperNaturalDensity`, `haltonCoord`, `haltonCoord_section7_witness`, `counterexample_asdf_nonneg_preimage`, `counterexample_sum_continuous_adf_without_indep`, `counterexample_regIntercept_swapped`, `counterexample_dispersion_sub_reg_unsquared`, `counterexample_corrCoeff_eq_one_const`, `counterexample_jointlyNaturallyContinuous_without_indep` |

## Verification

Verified under standard Lean axioms (`#print axioms`) with `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2205_15365'`, and `lake exe axioms --module 'Papers.arxiv_2205_15365'`.
