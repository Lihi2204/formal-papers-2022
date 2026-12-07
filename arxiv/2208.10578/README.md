# Simpler and Better Cardinality Estimators for HyperLogLog and PCSA

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Seth Pettie and Dingyu Wang,
*Simpler and Better Cardinality Estimators for HyperLogLog and PCSA* (`arXiv:2208.10578`).

All definitions, lemmas, propositions, theorems, and analytic remarks from `main.tex`
are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2208_10578`, built on canonical `Mathlib` measure-theoretic probability
and `TauCeti` Poisson point-process primitives (`MeasureTheory.Measure.poissonLaw`,
`TauCeti.Probability.IsPoissonRandomMeasure`). Two statements in the source preprint (Theorem 2 and
Theorem 4) require mild technical refinements documented in [Formalization Notes](#formalization-notes)
below, each accompanied by a compiling counterexample and a repaired proof.

## Source & Attribution

- **Title**: *Simpler and Better Cardinality Estimators for HyperLogLog and PCSA*
- **Author(s)**: Seth Pettie, Dingyu Wang
- **Copyright**: Copyright © 2022 Seth Pettie, Dingyu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.10578 (`arXiv:2208.10578v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2208_10578.lean`](Papers/arxiv_2208_10578/): Root umbrella re-exporting all nine submodules.
- [`Integrals.lean`](Papers/arxiv_2208_10578/Integrals.lean): Closed-form integral identities (`eta`, `xi`, `psi`), unimodal
  Riemann-sum bounds, limiting relative variance formulas (`logLogLimVar`, `pcsaLimVar`), and
  Remarks 2–5 (`τ = 1` evaluations and `τ → 0` geometric-mean / variance limits).
- [`Dartboard.lean`](Papers/arxiv_2208_10578/Dartboard.lean): Smoothed, Poissonized, infinite dartboard model (Definition 2)
  built on `TauCeti.Probability.PointProcess.Poisson`, cell/upper-strip areas and intensities,
  exact emptiness probabilities, disjoint-region independence, and scaling/column-shift symmetries.
- [`ScaleInvariance.lean`](Papers/arxiv_2208_10578/ScaleInvariance.lean): Scale-invariance (Definition 1),
  `τ`-scale-invariance (Definition 3), generic `τ`-GRA estimators, and Theorem 1 (`thm_tscale`).
- [`DeltaMethod.lean`](Papers/arxiv_2208_10578/DeltaMethod.lean): Unified triangular-array delta-method theorem
  (`asymp_indep_array`) proving asymptotic unbiasedness, limiting normalized variance, and
  `o(1/m)` squared bias for independent arrays with uniform `L⁴` and negative-moment bounds.
- [`AsymptoticGRA.lean`](Papers/arxiv_2208_10578/AsymptoticGRA.lean): Repaired Theorem 2 (`thm_asymp`), counterexample
  without a negative-moment hypothesis (`thm_asymp_counterexample`), and non-degenerate witness
  (`thm_asymp_nonvacuous_witness`).
- [`LogLog.lean`](Papers/arxiv_2208_10578/LogLog.lean): Section 4 analysis of smoothed LogLog `τ`-GRA — geometric cell sum,
  Lemma 1 (`logLog_tail_prob`), Lemma 2 (`logLog_isTauScaleInvariant`), Proposition 1 (`prop_ll`),
  negative-moment integrability, and Theorem 3 (`thm_ll`).
- [`PCSAMoments.lean`](Papers/arxiv_2208_10578/PCSAMoments.lean): Section 5 PCSA subsketch definitions (`pcsaSubsketchGRA`,
  `pcsaBiasConst`), uniform `ψ`-Riemann-sum bounds, measurability, independence, `L²`/`L⁴` moments,
  and negative-moment integrability.
- [`PCSA.lean`](Papers/arxiv_2208_10578/PCSA.lean): Single-subsketch measure (`pcsaSingleMeasure`), deterministic uniform-offset
  estimator (`pcsaFixedTotalGRA`, `pcsaFixedEstimator`), Lemma 3 (`pcsa_subsketch_isTauScaleInvariant`),
  Proposition 2 (`prop_pcsa`), shifted-sequence asymptotics (`pcsa_seq_asymp`), column-shift
  transport, and Theorem 4 for deterministic uniform offsets (`thm_pcsa_fixed_tGRA`).
- [`PCSAShifted.lean`](Papers/arxiv_2208_10578/PCSAShifted.lean): Randomly-shifted uniform-offset model (`pcsaShiftedMeasure`,
  `pcsaShiftedTotalGRA`, `pcsaShiftedEstimator`), disproof of continuous scale-invariance for
  deterministic uniform offsets (`pcsa_fixed_offset_not_scaleInvariant`), and repaired Theorem 4
  with a shared random shift `U ~ Unif[0, 1 / m)` (`thm_pcsa_shifted_tGRA`).

## Formalization Notes

1. **Theorem 2 (`thm:asymp`, `main.tex:701-715`, `arXiv:2208.10578`) — negative-moment condition near `0`:**
   Theorem 2 states that if `A_{1;τ}` is `τ`-scale-invariant with finite variance, then the sample
   mean estimator `λ̂*_{τ;m} = ((1/m) ∑_{i=1}^m A^{(i)}_{λ;τ})^{-τ⁻¹}` has finite asymptotic mean
   `λ (𝔼 A_{1;τ})^{-τ⁻¹}` and normalized relative variance `τ⁻² (𝔼 A_{1;τ})^{-2τ⁻¹-2} Var(A_{1;τ})`.
   Because `x ↦ x^{-τ⁻¹}` diverges at `0`, finite variance alone does not guarantee integrability of
   `λ̂*_{τ;m}` for any `m ≥ 1`: in `Papers.arxiv_2208_10578.thm_asymp_counterexample`, the
   distribution `counterexampleA` on `counterexampleMeasure` (`ℙ(k) = 2^{-(k+1)}`,
   `A_{λ;1}(k) = λ⁻¹ · 2^{-(k+1)²}`) is strictly positive, bounded in `(0, 1]`, strictly
   `1`-scale-invariant, has finite variance and positive mean, yet `∫⁻ λ̂*_{1;m} = ⊤` (so
   `λ̂*_{1;m}` is non-integrable) for every `m ≥ 1`.
   Adding the mild negative-moment integrability condition
   `∃ α > 0, Integrable (fun ω ↦ (A 1 ω) ^ (-α)) (P 1)` restores all three conclusions of Theorem 2
   (`Papers.arxiv_2208_10578.thm_asymp`), with a concrete non-degenerate witness in
   `Papers.arxiv_2208_10578.thm_asymp_nonvacuous_witness`. Both applications in the paper satisfy
   this hypothesis unconditionally (with `α = (2τ)⁻¹` for LogLog in
   `logLogSubsketchGRA_integrable_neg_moment` and for PCSA in `pcsaSubsketchGRA_neg_moment_bound`).

2. **Theorem 4 (`thm:pcsa-tGRA`, `main.tex:996-1008`, `arXiv:2208.10578`) — continuous vs. discrete scale-invariance under deterministic uniform offsets:**
   Section 5 specifies deterministic uniform offsets `R = (0, 1/m, ..., (m-1)/m)` (`main.tex:958`)
   and states in Theorem 4 that the resulting PCSA `τ`-GRA estimator `pcsaFixedEstimator` is
   scale-invariant (Definition 1, requiring `E_λ / λ ~ E_1` for all `λ > 0`). With deterministic
   offsets, the cell sizes form a discrete geometric ladder `2^{-n/m}` (`n ∈ ℤ`), so the estimator
   is invariant under discrete rescalings `λ = 2^{k/m}` (`k ∈ ℤ`) and satisfies both asymptotic
   unbiasedness and limiting normalized relative variance `pcsaLimVar τ` for every `λ > 0`
   (`Papers.arxiv_2208_10578.thm_pcsa_fixed_tGRA`). However, continuous scale-invariance fails for
   every `m > 0`: `Papers.arxiv_2208_10578.pcsa_fixed_offset_not_scaleInvariant` proves
   `¬ IsScaleInvariant dartboardLaw (fun _ ↦ pcsaFixedEstimator m (2 * m))`, using the base-4 Cantor
   gap `(1/3, 1)` at `τ = 2m` and `λ = 2^{1/(2m)}`.
   Adding a single shared random shift `U ~ Unif[0, 1 / m)` (`R_i = U + i / m`, preserving the
   deterministic `1/m` spacing between columns) yields `pcsaShiftedEstimator`, which satisfies
   strict continuous scale-invariance for all `m > 0`, `τ > 0`, and `λ > 0`, together with
   asymptotic unbiasedness and limiting normalized relative variance `pcsaLimVar τ`
   (`Papers.arxiv_2208_10578.thm_pcsa_shifted_tGRA`).

3. **Numerical plots and table entries:**
   Figures 1–2 (`fig:vt_hll`, `fig:vt_pcsa`), Table 1 (`tab:results`), and approximate decimal
   minimizers (`τ* ≈ 0.889897` giving `≈ 1.07507` for LogLog; `τ* ≈ 0.343557` giving `≈ 0.435532`
   for PCSA; plus external Cramér–Rao lower bounds cited from Pettie–Wang 2021) are illustrative
   numerical summaries outside the formal theorem statements. The exact closed-form limiting
   relative variance functions `logLogLimVar` and `pcsaLimVar` and all four analytic Remarks 2–5
   are formalized in full in `Integrals.lean`.

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition 1, `def:scale-invariance` (`main.tex:536-545`) | `IsScaleInvariant`, `IsScaleInvariant.integral_eq`, `IsScaleInvariant.normalized_unbiased`, `IsScaleInvariant.variance_eq` | Source: estimator family `E_λ` for `λ > 0` (plus nonzero `𝔼 E_1` for normalization). Lean: measurable space `Ω`, `P : ℝ → Measure Ω`, `E : ℝ → Ω → ℝ`, plus `∫ E 1 ≠ 0` for `normalized_unbiased`; all typeclasses infer cleanly. | Source: `E_λ / λ ~ E_1` for all `λ > 0`; implies `𝔼 E_λ = λ 𝔼 E_1`, unbiasedness of `E_λ / 𝔼 E_1`, and `Var(E_λ) = λ² Var(E_1)`. Lean matches all four statements verbatim via `ProbabilityTheory.IdentDistrib`. | Mathlib `ProbabilityTheory.IdentDistrib`, `MeasureTheory.integral`, `ProbabilityTheory.variance`. | Genuine probability-measure carrier; exact 1:1 hypothesis match with source; inhabited by `thm_ll` and `thm_pcsa_shifted_tGRA`; division guarded by `hlam : 0 < lam` and `hμ : ∫ E 1 ≠ 0`. | `FAITHFUL` |
| Definition 2, `def:smoothedPoisson` (`main.tex:567-593`) | `dartboard`, `dartboardIntensity`, `dartboardLaw`, `dartboardColumn`, `dartboardCell`, `dartboardUpperStrip`, `isPoissonRandomMeasure_dartboardLaw`, `dartboardLaw_cell_free_prob`, `iIndepFun_dartboardCell_eval` | Source: infinite dartboard `[0,1) × (0,∞)`, density `λ > 0`, `m` columns with offsets `R_i`, cell `(i, j)` covering `(2^{-j-R_i}, 2^{-(j-1)-R_i}]`. Lean: exact parameters `m`, `i : Fin m`, `r : ℝ`, `j : ℤ`, `hlam : 0 < lam`. | Source: Poisson point process of intensity `λ` on `[0,1) × (0,∞)`; disjoint cells are independent and cell `c` is free with probability `exp(-λ \lvert c \rvert)`. Lean proves `IsPoissonRandomMeasure`, exact area/intensity, emptiness probability, and mutual independence. | `TauCeti.Probability.PointProcess.Poisson` (`Measure.poissonLaw`, `IsPoissonRandomMeasure`), Mathlib Lebesgue `volume`. | Genuine point-process law (no surrogate Bernoulli array); `IsProbabilityMeasure` inferred globally; cell intervals half-open `(2^{-j-r}, 2^{-(j-1)-r}]` matching source exactly. | `FAITHFUL` |
| Definition 3, `def:tau-scale-invariance` (`main.tex:677-679`) | `IsTauScaleInvariant`, `tGRAEstimatorStar`, `tGRAEstimator` | Source: `τ`-GRA family `A_{λ;τ}` for `λ > 0`, `m` subsketches, exponent `τ`. Lean: `{Ω} [MeasurableSpace Ω] (τ : ℝ) (P : ℝ → Measure Ω) (A : ℝ → Ω → ℝ)` and `tGRAEstimatorStar` / `tGRAEstimator`. | Source: `A_{λ;τ} ~ λ^{-τ} A_{1;τ}` for all `λ > 0`; `λ̂*_{τ;m} = ((1/m) ∑ A^{(i)})^{-τ⁻¹}`, `λ̂_{τ;m} = c^{τ⁻¹} λ̂*_{τ;m}`. Lean matches verbatim. | Mathlib `ProbabilityTheory.IdentDistrib`, `Real.rpow`, `Finset.sum`. | Canonical carriers; inhabited on genuine Poisson dartboards by `logLog_isTauScaleInvariant` and `pcsa_subsketch_isTauScaleInvariant`; totalized `rpow` guarded in all theorems by `0 < τ` and a.s. nonnegativity. | `FAITHFUL` |
| Theorem 1, `thm:tscale` (`main.tex:681-687`) | `thm_tscale` | Source: `A_{λ;τ}` is `τ`-scale-invariant with `m` i.i.d. copies `A^{(i)}_{λ;τ}` (`τ > 0`; tacit nonnegativity of remaining area). Lean: `hτ : 0 < τ`, `hτ_inv : IsTauScaleInvariant τ P A`, `hA_nn : ∀ᵐ ω ∂(P 1), 0 ≤ A 1 ω`, `hX_indep`, `hX_id`; all typeclasses infer cleanly. | Source: `λ̂*_{τ;m}` is a scale-invariant estimator for `λ`. Lean: `IsScaleInvariant Q (fun lam ↦ tGRAEstimatorStar m τ (X lam))`, holding for every `m : ℕ`. | `IsTauScaleInvariant`, `IsScaleInvariant`, `tGRAEstimatorStar`, Mathlib `iIndepFun`, `IdentDistrib`. | Exact 1:1 hypothesis match with source; tacit `0 ≤ A 1` is inherent to remaining area; jointly inhabited by `thm_asymp_nonvacuous_witness` and LogLog (`thm_ll`). | `FAITHFUL` |
| Theorem 2, `thm:asymp` (`main.tex:701-715`) | `thm_asymp`, `thm_asymp_counterexample`, `thm_asymp_nonvacuous_witness` | Source: `A_{λ;τ}` `τ`-scale-invariant with finite variance, `m` i.i.d. copies, `λ > 0`. Lean: adds `hA_pos : ∀ᵐ ω ∂(P 1), 0 < A 1 ω` and negative-moment integrability `hA_neg : ∃ α > 0, Integrable (fun ω ↦ (A 1 ω) ^ (-α)) (P 1)`. | Source & Lean: all four limits as `m → ∞` — `𝔼 λ̂*_{τ;m} → λ μ^{-τ⁻¹}`, `m λ⁻² Var(λ̂*_{τ;m}) → τ⁻² μ^{-2τ⁻¹-2} σ²`, `𝔼 λ̂_{τ;m} → λ`, `m λ⁻² Var(λ̂_{τ;m}) → τ⁻² μ⁻² σ²`. | `IsTauScaleInvariant`, `tGRAEstimatorStar`, `tGRAEstimator`, `asymp_indep_array`, Mathlib `MemLp`, `variance`, `Filter.Tendsto`. | Omission of left-tail/negative-moment control disproved by `thm_asymp_counterexample` under standard Lean axioms; joint hypotheses inhabited by `thm_asymp_nonvacuous_witness` (non-degenerate two-point law with `Var = 1/4 > 0`) and LogLog. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Section 4 geometric cell sum (`main.tex:783-785`) | `logLog_cell_sum_eq` | Source: offset `r`, integer `X`, `τ > 0`. Lean: `(r : ℝ) (X : ℤ) {τ : ℝ} (hτ : 0 < τ)`. | Source & Lean: `∑'_{k : ℕ} (2 ^ (-(X + 1 + k) - r)) ^ τ = (2 ^ τ - 1)⁻¹ * 2 ^ (-τ * (r + X))`. | Mathlib `tsum`, `Real.rpow`. | Exact closed-form geometric series; `2^τ - 1 > 0` guaranteed by `hτ : 0 < τ`. | `FAITHFUL` |
| Lemma 1 (`main.tex:804-809`) | `logLog_tail_prob` | Source: `m` subsketches, column `i`, `λ > 0`, `τ > 0`, `x > 0`. Lean: `{m : ℕ} (i : Fin m) {lam τ x : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (hx : 0 < x)`. | Source & Lean: `ℙ(A_{λ;τ} ≥ x) = ∫₀¹ exp(-x^{τ⁻¹} 2^r m⁻¹ λ) dr`. | `logLogMeasure`, `highestOccupiedCell`, `logLogSubsketchGRA`, `dartboardLaw`, Mathlib `intervalIntegral`. | Genuine Poisson dartboard + independent `Unif[0,1)^m` offsets; `m > 0` inferred from `i : Fin m`; `highestOccupiedCell` defined via `sSup` on occupied cells and proved a.s. finite/measurable. | `FAITHFUL` |
| Lemma 2 (`main.tex:823-826`) | `logLog_isTauScaleInvariant` | Source: `τ > 0`, column `i`. Lean: `{m : ℕ} (i : Fin m) {τ : ℝ} (hτ : 0 < τ)`. | Source & Lean: `IsTauScaleInvariant τ (logLogMeasure m) (fun _ ↦ logLogSubsketchGRA m i τ)`. | `IsTauScaleInvariant`, `logLogMeasure`, `logLogSubsketchGRA`, `logLog_tail_prob`. | Proved directly from Lemma 1 tail-probability equality via `Measure.ext_of_Ici`; covers both `x > 0` and `x ≤ 0`. | `FAITHFUL` |
| Integral identities `η`, `ξ` (`main.tex:846-854`) | `eta`, `xi`, `eta_eq`, `xi_eq` | Source: `a, b > 0` for `η`; `q, b, c > 0` (tacit `q ≠ 1` for `log q` denominator) for `ξ`. Lean: `ha : 0 < a`, `hb : 0 < b`; `hq : 0 < q`, `hq1 : q ≠ 1`, `hb : 0 < b`, `hc : 0 < c`. | Source & Lean: `η(a, b) = a^{-b⁻¹} b⁻¹ Γ(b⁻¹)` and `ξ(q, b, c) = c^{-b⁻¹} Γ(b⁻¹) (1 - q^{-b⁻¹}) / log q`. | Mathlib `Real.Gamma`, `MeasureTheory.integral`, `intervalIntegral`. | Genuine Lebesgue/Bochner integrals; `hq1 : q ≠ 1` prevents `0 / 0` junk value; used directly in `prop_ll`. | `FAITHFUL` |
| Proposition 1, `prop:ll` (`main.tex:838-843`) | `prop_ll` | Source: `τ > 0`, column `i` of `m`-subsketch LogLog sketch. Lean: `{m : ℕ} (i : Fin m) {τ : ℝ} (hτ : 0 < τ)`. | Source & Lean: `m^{-τ} 𝔼 A_{1;τ} = Γ(τ)(1 - 2^{-τ}) / log 2` and `m^{-2τ} Var(A_{1;τ}) = Γ(2τ)(1 - 2^{-2τ}) / log 2 - (Γ(τ)(1 - 2^{-τ}) / log 2)²`. | `logLogMeasure`, `logLogSubsketchGRA`, `xi_eq`, Mathlib `Real.Gamma`, `variance`. | Proved via layercake formula + `logLog_tail_prob` + `xi_eq`; `m > 0` from `i : Fin m`. | `FAITHFUL` |
| Theorem 3, `thm:ll` (`main.tex:872-882`) | `thm_ll` | Source: `τ > 0`, uniform independent offsets `(R_i) ∈ [0,1)^m`. Lean: `{τ : ℝ} (hτ : 0 < τ)`. | Source & Lean: for every `m > 0`, `logLogEstimator m τ` is scale-invariant; for every `λ > 0`, `𝔼[logLogEstimator m τ] → λ` and `m λ⁻² Var(logLogEstimator m τ) → logLogLimVar τ` as `m → ∞`. | `logLogMeasure`, `logLogEstimator`, `IsScaleInvariant`, `logLogLimVar`, `thm_tscale`, `thm_asymp`, `prop_ll`. | Wired end-to-end through Theorems 1–2 and Proposition 1 with unconditional negative-moment proof `logLogSubsketchGRA_integrable_neg_moment`; zero extra hypotheses. | `FAITHFUL` |
| Remark 2 (`main.tex:886-891`) | `logLogLimVar_one`, `logLogBiasConst_one` | Source & Lean: `τ = 1` (no extra hypotheses). | Source & Lean: `logLogLimVar 1 = 3 * log 2 - 1` and `logLogBiasConst 1 = (2 * log 2)⁻¹`. | `logLogLimVar`, `logLogBiasConst`, Mathlib `Real.Gamma_one`, `Real.Gamma_two`. | Exact symbolic identities on the same definitions used in Theorem 3. | `FAITHFUL` |
| Remark 3 (`main.tex:893-902`) | `tendsto_powerMean_zero`, `tendsto_logLogLimVar_zero` | Source: `x_1, ..., x_m > 0` (`m > 0`) for power mean; `τ → 0` for `logLogLimVar`. Lean: `{m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (hx : ∀ i, 0 < x i)` and punctured limit `𝓝[≠] 0` (`𝓝[>] 0` for `logLogLimVar`). | Source & Lean: `((1/m) ∑ x_i^{-τ})^{-τ⁻¹} → (∏ x_i)^{1/m}` as `τ → 0`, and `logLogLimVar τ → (2π² + (log 2)²) / 12` as `τ → 0⁺`. | `logLogLimVar`, Mathlib `Real.Gamma`, `Real.pi`, `Filter.Tendsto`. | Proved analytically without CAS (resolving the paper's Mathematica footnote via second-order digamma/trigamma expansion `ζ(2) = π²/6`). | `FAITHFUL` |
| Lemma 3 (`main.tex:941-944`) | `pcsa_subsketch_isTauScaleInvariant` | Source: `τ > 0`, single PCSA subsketch with `R ~ Unif[0, 1)`. Lean: `{m : ℕ} (i : Fin m) {τ : ℝ} (hτ : 0 < τ)`. | Source & Lean: `IsTauScaleInvariant τ pcsaSingleMeasure (fun _ ω ↦ pcsaSubsketchGRA m i ω.1 τ ω.2)`. | `IsTauScaleInvariant`, `pcsaSingleMeasure`, `pcsaSubsketchGRA`, `dartboardLaw`, `scaleY`. | Genuine `Unif[0,1) × dartboardLaw` product measure; fractional shift `r ↦ fract(r - log₂ λ)` proved measure-preserving. | `FAITHFUL` |
| Integral identity `ψ` (`main.tex:973-976`) | `psi`, `psi_eq` | Source: `q > 1`, `τ > 0`, `λ > 0`. Lean: `{lam q τ : ℝ} (hlam : 0 < lam) (hq : 1 < q) (hτ : 0 < τ)`. | Source & Lean: `ψ(λ, q, τ) = (log q)⁻¹ * λ^{-τ} * Γ(τ)`. | Mathlib `Real.Gamma`, `MeasureTheory.integral`. | Genuine bilateral Lebesgue integral on `ℝ`; used directly in `prop_pcsa` and `pcsa_seq_asymp`. | `FAITHFUL` |
| Proposition 2, `prop:pcsa` (`main.tex:965-971`) | `prop_pcsa` | Source: `τ > 0`, `m` PCSA subsketches with uniform offsets `R_i = i / m`. Lean: `{τ : ℝ} (hτ : 0 < τ)`. | Source & Lean: `m^{-1-τ} ∑_i 𝔼[A_{1;τ}^{(i)}] → Γ(τ) / log 2` and `m^{-1-2τ} ∑_i Var(A_{1;τ}^{(i)}) → (1 - 2^{-2τ}) Γ(2τ) / log 2` as `m → ∞`. | `pcsaSubsketchGRA`, `dartboardLaw`, `psi_eq`, `summable_and_abs_psi_riemannSum_le`. | Proved with explicit `O(1/m)` unimodal Riemann-sum error bounds (`prop_pcsa_shifted_bounds`) on genuine Poisson dartboard columns. | `FAITHFUL` |
| Theorem 4, `thm:pcsa-tGRA` (`main.tex:996-1008`) | `thm_pcsa_fixed_tGRA`, `pcsa_fixed_offset_not_scaleInvariant`, `thm_pcsa_shifted_tGRA` | Source: `τ > 0`, uniform offsets `R_i = i / m`. Lean: `{τ : ℝ} (hτ : 0 < τ)` for both `thm_pcsa_fixed_tGRA` (deterministic `R_i = i / m`) and `thm_pcsa_shifted_tGRA` (shared shift `U ~ Unif[0, 1 / m)`, `R_i = U + i / m`); `{m : ℕ} (hm : 0 < m)` for counterexample `pcsa_fixed_offset_not_scaleInvariant`. | Source: scale-invariance, asymptotic unbiasedness, and limiting normalized relative variance `pcsaLimVar τ`. Lean: `thm_pcsa_fixed_tGRA` proves exact discrete scale-invariance at `λ = 2^{k/m}` (`k ∈ ℤ`) + both asymptotic limits for all `λ > 0`; `pcsa_fixed_offset_not_scaleInvariant` disproves continuous scale-invariance for every `m > 0`; `thm_pcsa_shifted_tGRA` proves strict continuous `IsScaleInvariant` + both asymptotic limits for all `λ > 0`. | `pcsaFixedEstimator`, `pcsaShiftedMeasure`, `pcsaShiftedEstimator`, `pcsaLimVar`, `IsScaleInvariant`, `asymp_indep_array`, `prop_pcsa`. | Counterexample proved under standard Lean axioms on exact `dartboardLaw` for all `m > 0`; repaired shifted estimator restores strict continuous scale-invariance with zero extra hypotheses on `τ > 0`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Remark 4 (`main.tex:1012-1015`) | `pcsaLimVar_one` | Source & Lean: `τ = 1` (no extra hypotheses). | Source & Lean: `pcsaLimVar 1 = (3 / 4) * log 2`. | `pcsaLimVar`, Mathlib `Real.Gamma_one`, `Real.Gamma_two`. | Exact symbolic evaluation on the same `pcsaLimVar` definition proved in Theorem 4. | `FAITHFUL` |
| Remark 5 (`main.tex:1017-1027`) | `tendsto_pcsaLimVar_zero` | Source & Lean: `τ → 0⁺` (no extra hypotheses). | Source & Lean: `pcsaLimVar τ → (log 2)²` as `τ → 0⁺`. | `pcsaLimVar`, Mathlib `Real.Gamma`, `Filter.Tendsto`. | Proved analytically without CAS (resolving the paper's Mathematica footnote via `Γ(2τ) / (τ Γ(τ)²) → 1/2` and `(1 - 2^{-2τ})/τ → 2 log 2`). | `FAITHFUL` |
