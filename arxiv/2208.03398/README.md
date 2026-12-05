# Formalization of *Geometric Approach For Majorizing Measures* (`arXiv:2208.03398`)

Lean 4 formalization of Shih-Yu Chang, *Geometric Approach For Majorizing Measures*
(`arXiv:2208.03398`, `GeometricApproach_GC_v2.tex`, submitted 2022-08-05), verified under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms
or megatheorems.

**Scope notice**: All well-posed definitions (`Definitions 1–2`), finite-dimensional volume-ratio
results (`Lemmas 1–3`), covering bounds (`Eq. (17)`, `Lemmas 4–5`), and finite-dimensional
majorizing-measure theorems (`Theorems 2–3`) are formalized in `Papers/arxiv_2208_03398/`.
**Theorem 1** (`thm:rev-BM Inequality`) is literally false for `m ≠ n`, so we prove both its
general scaling disproofs and two sharp repairs (`m = n` and `m = 1` with `s + t = 1`).
**Theorem 4** (`thm:the existence of L`) is irreparably false in infinite-dimensional Banach spaces
and is formally refuted in `ℓ¹(ℕ)` (`disproof_thm_the_existence_of_L`), with zero downstream
results depending on it.

## Source & Attribution

- **Title**: *Geometric Approach For Majorizing Measures*
- **Author(s)**: Shih-Yu Chang
- **Copyright**: Copyright © 2022 Shih-Yu Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.03398 (`arXiv:2208.03398`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 4** (`thm:the existence of L`, `GeometricApproach_GC_v2.tex:505`,
  `arXiv:2208.03398`): Refuted under standard Lean axioms by
  `Papers.arxiv_2208_03398.disproof_thm_the_existence_of_L` (with joint standing-hypothesis
  witness `Papers.arxiv_2208_03398.nonvacuity_counterSet_standing`) in
  [InfiniteDimRefutation.lean](Papers/arxiv_2208_03398/InfiniteDimRefutation.lean); see [Formalization Notes](#formalization-notes). In
  `L1Seq = lp (fun _ : ℕ ↦ ℝ) 1`, the compact set `counterSet = counterT1 ∪ counterT2` has
  positive diameter and `0 < γ₂(counterSet) < ∞`, satisfies both internal and external
  log-covering-ratio bounds `log N(conv(counterSet), ε) / log N(counterSet, ε) ≤ C ε^(-3/4)`
  with `ε ↦ C ε^(-3/4)` integrable on `(0, diam(counterSet)]`, yet `γ₂(conv(counterSet)) = ∞`
  and finite subsets of `conv(counterSet)` attain arbitrarily large finite `gamma2`.

Downstream results not formalized (depend on refuted `thm:the existence of L`): None.

## Formalization Notes

See [Formalization Notes](#formalization-notes) for full mathematical details and counterexample witnesses:

1. **Theorem 1 and Eq. (7)** (`thm:rev-BM Inequality`, `GeometricApproach_GC_v2.tex:212-236`):
   literally false for any `m ≠ n` by homogeneity scaling (`disproof_thm_rev_BM_inequality`,
   `disproof_thm_rev_BM_inequality_forall_maps`, `disproof_thm_rev_BM_inequality_m_one`); sharply
   repaired at `m = n` (`thm_rev_BM_inequality_repaired_dim`) and for convex combinations `s + t = 1`
   at `m = 1` (`thm_rev_BM_inequality_repaired_convex_comb`).
2. **Lemmas 4 and 5** (`lma:Th convering num upper bound poly`/`gen`,
   `GeometricApproach_GC_v2.tex:346-400`): the source proofs invoke the upper bound of `Eq. (17)`
   (`GeometricApproach_GC_v2.tex:337-342`) without checking `ε B ⊂ conv(T)`. The Lean
   formalization retains that guard in `eq12_covering_volume_upper` and proves Lemmas 4 and 5
   unconditionally for all `ε > 0` via homothetic packing (`coveringNumber_convexHull_le_volRatio_mul`).
3. **Theorems 2 and 3** (`thm:eq 2.130 in talagrand2021upper Book Poly`/`Gen`,
   `GeometricApproach_GC_v2.tex:411-465`): the source proofs appeal to an invalid reverse Dudley
   inequality (`reverse_dudley_counterexample`) and an untruncated integral. Both theorems are
   proved unconditionally for all bounded `T ⊆ ℝ^n` via dyadic Euclidean grid covers
   (`exists_const_gammaAlpha_convexHull_le`).

All counterexamples, disproofs, and repaired bounds below are formalized and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) against the compiled source
`GeometricApproach_GC_v2.tex` (`arXiv:2208.03398`, submitted
2022-08-05).

### 1. Theorem 1 and Eq. (7): Arbitrary Exponent in Reverse Brunn–Minkowski (Disproved and Repaired)

- **Source location**: `GeometricApproach_GC_v2.tex:212-214` (`eq:old rev-BM inequality`) and
  `GeometricApproach_GC_v2.tex:226-236` (`thm:rev-BM Inequality`, Theorem 1).
- **Discrepancy**: Theorem 1 states that for any compact sets `A, B ⊆ ℝ^n` with non-empty interior,
  volume-preserving linear maps `ρ, ϱ`, positive reals `s, t > 0`, and natural number `m`:
  $$[\mathrm{Vol}_n(s \rho(A) \oplus t \varrho(B))]^{1/m} \le C_1 \left( s [\beta_{\rho(A)} \mathrm{Vol}_n(\rho(A))]^{1/m} + t [\beta_{\varrho(B)} \mathrm{Vol}_n(\varrho(B))]^{1/m} \right)$$
  (Note also the typographical `C_2` for `C_1` at `GeometricApproach_GC_v2.tex:234`.) Under uniform
  rescaling `(s, t) ↦ (λ s, λ t)`, the left-hand side scales as `λ^(n/m)` whereas the right-hand
  side scales as `λ`, so the inequality fails whenever `m ≠ n` (including `m = 1`, `n ≥ 2` as
  invoked in Lemma 2 at `GeometricApproach_GC_v2.tex:289`), regardless of whether `ρ, ϱ` are
  quantified universally or existentially.
- **Formal disproofs** (`Papers/arxiv_2208_03398/VolumeRatio.lean`):
  - `Papers.arxiv_2208_03398.disproof_thm_rev_BM_inequality` (`1 ≤ n`, `1 ≤ m`, `m ≠ n`);
  - `Papers.arxiv_2208_03398.disproof_thm_rev_BM_inequality_forall_maps` (holds on
    `A = B = closedBall 0 1` for every pair of volume-preserving linear maps `ρ, ϱ`);
  - `Papers.arxiv_2208_03398.disproof_thm_rev_BM_inequality_m_one` (`m = 1`, `n ≥ 2`).
- **Sharp repairs** (`Papers/arxiv_2208_03398/VolumeRatio.lean`):
  - `Papers.arxiv_2208_03398.thm_rev_BM_inequality_repaired_dim` (dimensional exponent `m = n`
    for `1 ≤ n`, `1 ≤ C₁`);
  - `Papers.arxiv_2208_03398.thm_rev_BM_inequality_repaired_convex_comb` (convex combinations
    `s + t = 1` at `m = 1`, `1 ≤ C₁`), which suffices for the iterative proofs of
    `lemma2_vol_minkowskiAvg_le` and `lemma3_vol_ratio_general`.

### 2. Lemmas 4 and 5: Inner-Ball Hypothesis in Eq. (17) (Source Proof Repaired)

- **Source location**: `GeometricApproach_GC_v2.tex:337-342` (`eq:CoveringAndPacking2016`),
  `GeometricApproach_GC_v2.tex:346-372` (`lma:Th convering num upper bound poly`), and
  `GeometricApproach_GC_v2.tex:374-400` (`lma:Th convering num upper bound gen`).
- **Discrepancy**: Eq. (17) explicitly requires `A` to be convex and satisfy `ε B ⊂ A` for its
  upper bound (`GeometricApproach_GC_v2.tex:342`), yet the proofs of Lemmas 4 and 5 at
  `GeometricApproach_GC_v2.tex:363, 391` invoke that upper bound on `conv(T)` for arbitrary `ε > 0`
  without checking `ε B ⊂ conv(T)` (which fails whenever `ε` exceeds the inradius of `conv(T)`).
- **Formalization & repair** (`Papers/arxiv_2208_03398/CoveringAndMajorizing.lean`):
  - `Papers.arxiv_2208_03398.eq12_covering_volume_lower` and
    `Papers.arxiv_2208_03398.eq12_covering_volume_upper` formalize Eq. (17) faithfully with the
    explicit inner-ball guard `∃ x₀, closedBall x₀ ε ⊆ A`;
  - `Papers.arxiv_2208_03398.coveringNumber_convexHull_le_volRatio_mul`,
    `Papers.arxiv_2208_03398.externalCoveringNumber_convexHull_le_volRatio_mul`, and
    `Papers.arxiv_2208_03398.coveringNumber_convexHull_le_volRatio_mul_coveringNumber` establish
    the statements of Lemmas 4 and 5 unconditionally for all `ε > 0` via disjoint homothetic
    packing inside `conv(T)` summed over a minimal `ε`-cover of `T`, yielding
    `lemma4_coveringNumber_polyhedra` and `lemma5_coveringNumber_general`.

### 3. Theorems 2 and 3: Reverse Dudley Inequality in Source Proofs (Source Proof Repaired)

- **Source location**: `GeometricApproach_GC_v2.tex:411-436`
  (`thm:eq 2.130 in talagrand2021upper Book Poly`) and `GeometricApproach_GC_v2.tex:440-465`
  (`thm:eq 2.130 in talagrand2021upper Book Gen`).
- **Discrepancy**: At `GeometricApproach_GC_v2.tex:428, 431, 457, 460`, the proofs invoke both a
  Dudley upper bound with an untruncated `(0, ∞)` integral and a reversed Dudley inequality
  `∫₀^∞ (log N(T, ε))^(1/α) dε ≤_α γ_α(T)`. In general metric spaces (even finite ones), no
  constant `C` makes `∫₀^∞ (log N(T, ε))^(1/α) dε ≤ C · γ_α(T)` hold, as witnessed by
  `Papers.arxiv_2208_03398.reverse_dudley_counterexample` (calling
  `ProbabilityTheory.not_lintegral_metricEntropy_le_const_mul_gammaAlpha`).
- **Formalization & repair** (`Papers/arxiv_2208_03398/CoveringAndMajorizing.lean`):
  - The conclusions of Theorems 2 and 3 are true in `ℝ^n` and are proved unconditionally for all
    bounded sets `T ⊆ ℝ^n` in `Papers.arxiv_2208_03398.exists_const_gammaAlpha_convexHull_le`
    via dyadic Euclidean grid covers, yielding `theorem2_majorizing_measures_polyhedra` and
    `theorem3_majorizing_measures_general`.

### 4. Theorem 4: Covering-Ratio Integrability Criterion in Infinite Dimension (Refuted)

- **Source location**: `GeometricApproach_GC_v2.tex:505-528` (`thm:the existence of L`,
  Theorem 4).
- **Discrepancy**: Theorem 4 asserts that in an infinite-dimensional Banach or Hilbert space
  (`GeometricApproach_GC_v2.tex:470`), if `f(ε)` bounds `(log N(T_h, ε)) / (log N(T, ε))` for
  `0 < ε ≤ Δ(T)` and `∫₀^{Δ(T)} f(ε) dε` exists, then there exists a constant `L` satisfying
  `γ₂(T_h) ≤ L γ₂(T)` (Eq. (3) / Talagrand Theorem 2.11.1). Both the proof (which reuses the
  invalid reverse-Dudley argument of Theorems 2–3) and the statement itself fail.
- **Formal refutation** (`Papers/arxiv_2208_03398/InfiniteDim{Setup,Gamma2,ConvexCover,Refutation}.lean`):
  - **Standing-hypothesis non-vacuity**: `Papers.arxiv_2208_03398.nonvacuity_counterSet_standing`
    verifies on `L1Seq = lp (fun _ : ℕ ↦ ℝ) 1` and `counterSet = counterT1 ∪ counterT2` that
    `L1Seq` is an infinite-dimensional Banach space and `counterSet` is compact, nonempty, has
    `0 < diam(counterSet)`, and satisfies `0 < γ₂(counterSet) < ∞`.
  - **Refutation theorem**: `Papers.arxiv_2208_03398.disproof_thm_the_existence_of_L` proves
    that with `f(ε) = C * ε ^ (-3/4)` (non-negative and integrable on `(0, diam(counterSet)]`),
    both the internal and external log-covering ratios `(log N(conv(counterSet), ε)) /
    (log N(counterSet, ε))` are bounded above by `f(ε)` for all `0 < ε ≤ diam(counterSet)` (and
    `log N(conv(counterSet), ε) ≤ f(ε) * log N(counterSet, ε)` everywhere on that interval), yet
    `ennrealGamma2 (convexHull ℝ counterSet) dist = ⊤`, finite subsets `S ⊆ conv(counterSet)`
    achieve arbitrarily large finite `gamma2`, and no `L : ℝ` satisfies
    `γ₂(conv(counterSet)) ≤ L γ₂(counterSet)`.
- **Downstream results not formalized (depend on refuted `thm:the existence of L`)**: None.
  Theorem 4 is the concluding theorem of `GeometricApproach_GC_v2.tex`, and no subsequent claims
  depend on it.

## Canonical Upstream Carriers Reused

- `EuclideanSpace ℝ (Fin n)` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- `TauCeti.IsConvexPolyhedron`, `TauCeti.isConvexPolyhedron_setOf_forall`
  (`TauCeti.Analysis.Convex.Polyhedron.Basic`)
- `TauCeti.volume_rpow_mul_volume_rpow_le`
  (`TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic`)
- `Metric.minBallRadius`, `Metric.exists_isApproxCenter`, `Metric.half_diam_le_minBallRadius`
  (`PaperLib.Analysis.GromovHyperbolicDomains.GeodesicGeometry`)
- `Convex.isCompact_convexHull_of_isCompact` (`PaperLib.Analysis.Convex.AtomicGauge`)
- `Metric.coveringNumber`, `Metric.externalCoveringNumber`, `Metric.packingNumber`,
  `Metric.maximalSeparatedSet` (`Mathlib.Topology.MetricSpace.CoveringNumbers`)
- `ProbabilityTheory.ennrealGammaAlpha`, `ProbabilityTheory.gammaAlpha`,
  `ProbabilityTheory.ennrealGamma2`, `ProbabilityTheory.gamma2`,
  `ProbabilityTheory.IsPseudoQuasiMetric.ennrealGammaAlpha_le_of_externalCovers`,
  `ProbabilityTheory.quasiEDiam_le_ennrealGammaAlpha`,
  `ProbabilityTheory.not_lintegral_metricEntropy_le_const_mul_gammaAlpha`
  (`PaperLib.Probability.GenericChaining.GammaAlpha`)
- `lp (fun _ : ℕ ↦ ℝ) 1` (`Mathlib.Analysis.Normed.Lp.lpSpace`)

## Module Map and Formalized Results

- [Papers/arxiv-2208.03398.lean](Papers/arxiv_2208_03398/): umbrella module re-exporting all
  seven formalization modules.
- [Defs.lean](Papers/arxiv_2208_03398/Defs.lean): shared definitions and basic API (`IsCompactPolyhedron`, `volRatio`,
  `circumBallVol`, `betaRatio`, `minkowskiSumPow`, `minkowskiAvg`, `IsVolumePreservingLinear`,
  `isCompact_convexHull_euclidean`, `exists_circumscribed_closedBall`, `betaRatio_closedBall`).
- [VolumeRatio.lean](Papers/arxiv_2208_03398/VolumeRatio.lean): Section 2 results — Lemma 1 (`lemma1_vol_ratio_polyhedra`,
  `volRatio_ge_one`, `volRatio_eq_one_of_convex`, `nonconvex_polyhedron_witness`), Theorem 1
  disproofs and sharp repairs, uniform circumscribed-ball ratio bound via Brunn–Minkowski
  (`volume_le_volume_minkowskiAvg`, `exists_uniform_betaRatio_bound`), Lemma 2
  (`lemma2_vol_minkowskiAvg_le`), and Lemma 3 (`lemma3_vol_ratio_general`,
  `nonconvex_minkowskiAvg_witness`).
- [CoveringAndMajorizing.lean](Papers/arxiv_2208_03398/CoveringAndMajorizing.lean): Sections 3–4 — Eq. (12)
  (`eq12_covering_volume_lower`, `eq12_covering_volume_upper`), unconditional convex-homothety
  covering bounds (`coveringNumber_convexHull_le_volRatio_mul`,
  `externalCoveringNumber_convexHull_le_volRatio_mul`,
  `coveringNumber_convexHull_le_volRatio_mul_coveringNumber`), Lemmas 4–5
  (`lemma4_coveringNumber_polyhedra`, `lemma5_coveringNumber_general`), Theorems 2–3
  (`exists_const_gammaAlpha_convexHull_le`, `theorem2_majorizing_measures_polyhedra`,
  `theorem3_majorizing_measures_general`), and `reverse_dudley_counterexample`.
- [InfiniteDimSetup.lean](Papers/arxiv_2208_03398/InfiniteDimSetup.lean): `counterSet = counterT1 ∪ counterT2` in `ℓ¹(ℕ)`,
  compactness, positive diameter, `0 < γ₂(counterSet) < ∞`, and Gilbert–Varshamov Hamming packing
  (`exists_hamming_separated_finset`).
- [InfiniteDimGamma2.lean](Papers/arxiv_2208_03398/InfiniteDimGamma2.lean): infinite dimensionality
  (`not_finiteDimensional_L1Seq`), `ennrealGamma2_convexHull_counterSet_eq_top`, and
  `exists_finite_subset_convexHull_counterSet_gamma2_gt`.
- [InfiniteDimConvexCover.lean](Papers/arxiv_2208_03398/InfiniteDimConvexCover.lean): polynomial-in-`ε⁻¹` upper bound
  `log N(conv(counterSet), ε) ≤ cHi * ε^(-29/12)` (`coveringNumber_convexHull_upper_small`) and
  single-ball persistence (`coveringNumber_convexHull_le_one_of_le_one`,
  `externalCoveringNumber_convexHull_le_one_of_le_one`).
- [InfiniteDimRefutation.lean](Papers/arxiv_2208_03398/InfiniteDimRefutation.lean): Gilbert–Varshamov lower bound
  `cLo * ε^(-5/3) ≤ log N_ext(counterSet, ε)` (`externalCoveringNumber_counterSet_lower`),
  standing-hypothesis witness (`nonvacuity_counterSet_standing`), and formal refutation of
  Theorem 4 (`disproof_thm_the_existence_of_L`).
