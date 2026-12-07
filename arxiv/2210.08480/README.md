# Formalization of `arXiv:2210.08480v1`: Analytical Volume Analysis for Finite-Time Controllable Regions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Mingwang Zhao, *"Analytical Volume
Analysis for the Finite-time Controllable Region of the Linear Discrete-time Systems"*
(`arXiv:2210.08480v1`, `paper13_2.tex`), inside
`namespace Papers.arxiv_2210_08480` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems.

## Scope

All mathematical definitions, lemmas, propositions, theorems, and equations compiled in
`paper13_2.tex` (up to `\end{document}` at line 1025) are
formalized in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Compiled placeholder sections**: Sections 7 and 8 (`paper13_2.tex:1019–1021`, titled
  *Numerical Experiments (Not available here)* and *Conclusions (Not available here)*) contain no
  mathematical statements in the compiled source, and lines `1026–1353` lie after `\end{document}`.
- **Source discrepancies**: Minor sign, scaling, and hypothesis discrepancies in the preprint are
  verified with explicit Lean 4 counterexamples and repaired cleanly in [Formalization Notes](#formalization-notes).

## Module Map

- [../arxiv-2210.08480.lean](Papers/arxiv_2210_08480/): top-level umbrella exporting all 12 submodules.
- [Defs.lean](Papers/arxiv_2210_08480/Defs.lean): matrix zonotopes (`Convex.zonotope`), controllable and reachable regions
  (`Matrix.controlTrajectory`), single-input specializations, quasi-Vandermonde matrices, and
  analytical subset factors.
- [ZonotopeVolume.lean](Papers/arxiv_2210_08480/ZonotopeVolume.lean): combinatorial complexity, Shephard–McMullen zonotope
  volume formula and full-row-rank positivity (Theorem 1), `2^n` scaling, linear conversions, and
  similarity transformations.
- [RecursiveVolume.lean](Papers/arxiv_2210_08480/RecursiveVolume.lean): quasi-Vandermonde positivity (Lemma 1) and
  recursive volume identities (Theorem 2), with negative-eigenvalue repair and counterexample.
- [PhiIdentities.lean](Papers/arxiv_2210_08480/PhiIdentities.lean): extraction, substitution, residue, and subset-deletion
  identities for `Φ` over arbitrary fields `[Field K]` and `ℂ` (Lemmas 2 and 3).
- [AnalyticalBaseCase.lean](Papers/arxiv_2210_08480/AnalyticalBaseCase.lean): base step `N = n` via polynomial
  interpolation and continuity extension off the discriminant locus.
- [AnalyticalVolume.lean](Papers/arxiv_2210_08480/AnalyticalVolume.lean): closed-form analytical volume formula (Theorem 4),
  cross-factor sign repair, non-diagonal `n = 3` witness, and explicit `n = 2, 3` formulas.
- [InfiniteVolume.lean](Papers/arxiv_2210_08480/InfiniteVolume.lean): all-`N` equivalence and infinite-time Schur-stable
  reachable volume (Theorem 3), plus unstable-eigenvalue counterexample.
- [CapabilityFactors.lean](Papers/arxiv_2210_08480/CapabilityFactors.lean): shape factors, finite/infinite circumscribed
  side lengths, modal controllability, and unstable-mode asymptotic dominance.
- [DiscreteExtensions.lean](Papers/arxiv_2210_08480/DiscreteExtensions.lean): narrow controllable region (Theorem 5) and
  all-negative eigenvalue volume formulas (Theorem 6), with repairs and counterexamples.
- [ContinuousTimeRegion.lean](Papers/arxiv_2210_08480/ContinuousTimeRegion.lean): continuous-time reachable region (`R_T`),
  exponential and signed rational subset factors, and continuous-time capability factors.
- [ContinuousTimeApprox.lean](Papers/arxiv_2210_08480/ContinuousTimeApprox.lean): piecewise-constant discrete-to-continuous
  zonotope sandwiching and step-size limit `Δ → 0⁺`.
- [ContinuousTime.lean](Papers/arxiv_2210_08480/ContinuousTime.lean): continuous-time reachable volume (Theorem 7),
  non-diagonal `n = 2` witness, and sign-discrepancy counterexamples.
- [Formalization Notes](#formalization-notes): detailed log of source discrepancies, Lean 4 counterexamples, and repairs.

## Source & Attribution

- **Title**: *Analytical Volume Analysis for the Finite-time Controllable Region of the Linear
  Discrete-time Systems*
- **Author / Creator**: Mingwang Zhao
- **Copyright**: Copyright © 2022 Mingwang Zhao
- **Source**: [https://arxiv.org/abs/2210.08480](https://arxiv.org/abs/2210.08480)
  (`arXiv:2210.08480v1`, arXiv eess.SY (2022), submitted 2022-10-16)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: This adaptation and the underlying original work are provided as-is
  without warranties of any kind (see CC BY 4.0 Section 5 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice**: Adapted (AI-generated Lean 4 formalization and accompanying documentation)
  from the `arXiv:2210.08480v1` LaTeX source; mathematical statements and proofs were translated and
  formalized in Lean 4, with source discrepancies documented and repaired in [Formalization Notes](#formalization-notes).
- **Non-Endorsement**: No endorsement of this formalization by the original author is implied.

## Formalization Notes

This document records concrete mathematical discrepancies found in the compiled text of
Mingwang Zhao, *"Analytical Volume Analysis for the Finite-time Controllable Region of the Linear
Discrete-time Systems"* (`paper13_2.tex`, `arXiv:2210.08480v1`,
compiled up to `\end{document}` at line 1025). Each entry cites the source location, gives a
verified Lean 4 counterexample theorem in `namespace Papers.arxiv_2210_08480` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), and summarizes the repaired statement proved in
the formalization.

### 1. Definition 2 (`\label{de:d22020102}`, `paper13_2.tex:223–226`)

- **Discrepancy**: Equates the `[-1, 1]`-bounded discrete-time reachable region
  `R_N^d(A, B)` (`reachableRegion`) directly as a set with the `[0, 1]`-parameterized
  controllability zonotope `C(P_N^d)` (`controllabilityZonotope`).
- **Counterexample**:
  `Papers.arxiv_2210_08480.errata_def2_reachable_ne_controllabilityZonotope` (`ZonotopeVolume.lean`)
  proves that for `n = 1, r = 1, A = 1, B = 1, N = 1`, `-1 ∈ reachableRegion 1 1 1 = [-1, 1]`
  whereas `-1 ∉ controllabilityZonotope 1 1 1 = [0, 1]`.
- **Repair**: `reachableRegion_eq_vadd_smul_controllabilityZonotope` proves the exact affine
  scaling relation `R_N^d(A, B) = (-∑_{k=0}^{N-1} A^k B 1) +ᵥ 2 • C(P_N^d)`, and
  `volumeReal_reachableRegion_eq_two_pow_mul_controllabilityZonotope` proves the resulting
  `2^n` Lebesgue volume ratio used in `\label{eq:e220214}` and `\label{eq:e220242}`.

### 2. Theorem 2 (`\label{th:t22020102}`, `paper13_2.tex:275–279`)

- **Discrepancy**: States `volume(R_N^d) = 2^n |det(W⁻¹) ∏ β_i| |V_N^{λ_1 ⋯ λ_n}|` for negative
  eigenvalues `λ_i < 0` without taking absolute values of the eigenvalues inside the determinant sum
  `V_N^{λ_1 ⋯ λ_n}`. When `N > n`, alternating powers `λ_i^{k_j} = (-1)^{k_j} |λ_i|^{k_j}` allow
  cancellation among `n × n` submatrix determinants of `P_N^d`.
- **Counterexample**: `Papers.arxiv_2210_08480.errata_thm2_neg_eigenvalues_counterexample` and
  `Papers.arxiv_2210_08480.errata_thm2_volumeReal_neg_eigenvalues_counterexample`
  (`RecursiveVolume.lean`) prove that for `n = 2, N = 3, A = diag(-2, -1), b = (1, 1)`,
  `volume.real (singleInputReachableRegion A b 3) = 24` (`zonotopeDetSum = 6`), whereas
  `|volumeFactorSum 3 ![-2, -1]| = 0`.
- **Repair**: `volumeReal_singleInputReachableRegion_diagonal_of_neg` replaces `lam` in
  `volumeFactorSum` with `(fun i ↦ |lam i|)` for all-negative distinct eigenvalues.

### 3. Theorem 3 (`\label{th:t22020103}`, `paper13_2.tex:304–313`)

- **Discrepancy**: States the infinite-horizon volume formula without assuming Schur stability
  `|λ_i| < 1`. When `|λ_i| ≥ 1`, the infinite-time reachable union can diverge to an unbounded set
  with infinite Lebesgue measure `volume = ⊤`, whereas the rational RHS `|phiAbsFull lam|`
  remains finite and nonzero (`⊤ ≠ ENNReal.ofReal (...)`).
- **Counterexample**:
  `Papers.arxiv_2210_08480.errata_thm3_unstable_eigenvalue_counterexample` (`InfiniteVolume.lean`)
  proves that for `n = 1, A = [[2]], b = [1]`,
  `singleInputInfiniteReachableRegion A b = Set.univ` has `volume = ⊤`, whereas the Theorem 3
  RHS evaluates to `2` (`⊤ ≠ ENNReal.ofReal 2`).
- **Repair**: `volumeReal_singleInputInfiniteReachableRegion_eq` proves Theorem 3 under
  `∀ i, |lam i| < 1`, distinctness, and uniform sign (`(∀ i, 0 < lam i) ∨ (∀ i, lam i < 0)`).

### 4. Cross-Subset Factorization (`\label{eq:e220245}`, `paper13_2.tex:482–483`)

- **Discrepancy**: Writes `Φ_J Φ_{Jᶜ} = F_J^{Jᶜ} Φ_{1 ⋯ n}`, omitting the inversion parity sign
  `(-1)^{|(J ×ˢ Jᶜ).filter (p.2 < p.1)|}` contributed by pairs `(i, k) ∈ J ×ˢ Jᶜ` with `k < i`.
- **Counterexample**:
  `Papers.arxiv_2210_08480.errata_eq45_crossFactor_sign_counterexample` (`AnalyticalVolume.lean`)
  exhibits `n = 2, N = 2, λ = (1/3, 1/2)` (satisfying all Theorem 4 hypotheses), where
  `analyticalVolumeSum 2 lam = 1/6` while the unsigned `\label{eq:e220245}` sum gives `5/3 ≠ 1/6`.
- **Repair**: `phiFactor_mul_compl_eq_signed_crossFactor_mul_phiFull` proves the exact identity with
  the inversion-count sign `(-1)^{|(J ×ˢ Jᶜ).filter (p.2 < p.1)|}`.

### 5. Finite-Time Circumscribed Side Length (`\label{eq:e220279}`, `paper13_2.tex:880`)

- **Discrepancy**: Contains an unmatched `|` in the numerator and omits `|·|` around the denominator
  `1 - λ_i`. For `0 < λ_i ≠ 1`, `(1 - λ_i^N)/(1 - λ_i)` matches `|1 - λ_i^N|/|1 - λ_i|`; however,
  keeping `|·|` only in the numerator yields a negative value whenever `λ_i > 1`, and dropping both
  `|·|` yields a negative value for `λ_i < 0` and even `N`.
- **Counterexample**:
  `Papers.arxiv_2210_08480.errata_eq79_sideLength_sign_counterexample` (`CapabilityFactors.lean`)
  reconciles the positive-eigenvalue case and refutes the numerator-only `|·|` form at
  `λ = [2], N = 1` (`-1 ≠ 1`) and the unguarded form at `λ = [-2], N = 2` (`-1 ≠ 1`).
- **Repair**: `circumscribedSideLength` takes `|1 - lam i ^ N| / |1 - lam i|`.

### 6. Theorem 5 (`\label{th:t22020105}`, `paper13_2.tex:900–917`)

- **Discrepancy**: Omits the global sign factor `(-1)^{n(n+1)/2}` (or outer `|·|`) around the narrow
  controllable region volume sum `narrowAnalyticalVolumeSum N lam` coming from `λ_i ↦ λ_{n+1-i}⁻¹`.
- **Counterexample**: `Papers.arxiv_2210_08480.errata_thm5_sign_counterexample`
  (`DiscreteExtensions.lean`) proves that for `n = 1, N = 1, A = [[2]], b = [1]`,
  `volume.real (singleInputNarrowRegion A b 1) = 1`, whereas the unguarded formula evaluates to `-1`.
- **Repair**: `volumeReal_singleInputNarrowRegion_eq` (with outer `|·|`) and
  `volumeReal_singleInputNarrowRegion_eq_signed` (with `(-1)^{n(n+1)/2}` for `0 < λ_1 < ⋯ < λ_n`,
  `N ≥ n`).

### 7. Narrow Circumscribed Side Length (`\label{eq:e220286}`, `paper13_2.tex:934`)

- **Discrepancy**: Omits `|·|` around the denominator `1 - λ_i` (with a stray `|` in the numerator),
  producing negative side lengths when `λ_i > 1` under either reading of the numerator.
- **Counterexample**:
  `Papers.arxiv_2210_08480.errata_eq86_narrowSideLength_sign_counterexample`
  (`DiscreteExtensions.lean`) proves that for `n = 1, W = 1, b = [1], λ = [2], N = 1`,
  `narrowCircumscribedSideLength W b lam 1 0 = 1/2`, whereas both
  `|q_0 b| |1 - λ_0^{-1}| / (1 - λ_0)` and `|q_0 b| (1 - λ_0^{-1}) / (1 - λ_0)` equal `-1/2`.
- **Repair**: `narrowCircumscribedSideLength` takes `|1 - (lam i) ^ (-N : ℤ)| / |1 - lam i|`.

### 8. Theorem 6 (`\label{th:t22020106}`, `\label{eq:e220288}`–`\label{eq:e220291}`, `paper13_2.tex:949–967`)

- **Discrepancy**: Wraps only the pairwise ratio in `|·|` inside `\label{eq:e220291}` without
  re-indexing eigenvalues by magnitude `|λ_i|`, omitting the parity sign `(-1)^{(n+1)|J|}` for even
  `n`, and displays `2^n` for the `[0, 1]`-zonotope `E_n(P_N)` (repeating the Definition 2 scaling
  discrepancy).
- **Counterexample**: `Papers.arxiv_2210_08480.errata_thm6_even_dim_counterexample`
  (`DiscreteExtensions.lean`) proves that for `n = 2, N = 2, A = diag(-3, -2), b = [1, 1]`,
  `volume.real (singleInputReachableRegion A b 2) = 4`, whereas `negPaperVolumeSum` gives `-4`.
- **Repair**: `negPaperVolumeSum_eq_of_neg_gt_neg_one` establishes the exact `(-1)^{(n+1)|J|}`
  relation; `volumeReal_singleInputReachableRegion_of_neg` proves the `[-1, 1]`-reachable volume
  using `analyticalVolumeSum N (fun i ↦ |lam (Fin.rev i)|)`; and
  `volumeReal_singleInputControllabilityZonotope_of_neg` proves the `[0, 1]`-zonotope volume
  without `2^n`.

### 9. Theorem 7 (`\label{th:t22020107}`, `\label{eq:e220293}`–`\label{eq:e220296}`, `paper13_2.tex`, Sec. 6.3)

- **Discrepancy**:
  1. `\label{eq:e220293}` omits the outer `|·|` around the continuous-time analytical sum.
  2. `\label{eq:e220296}` wraps the pairwise ratio product `∏_{i<k} (λ_{j_k} - λ_{j_i}) / (λ_{j_i} + λ_{j_k})`
     in `|·|` instead of keeping signed products.
  3. `\label{eq:e220294}` omits the `(-1)^{|J| |Jᶜ|}` pair-limit parity arising from
     `1 - exp((λ_i + λ_k) Δ) ~ -(λ_i + λ_k) Δ`.
- **Counterexamples** (`ContinuousTime.lean`):
  - `Papers.arxiv_2210_08480.errata_thm7_n1_sign_counterexample` (`n = 1, A = [[1]], b = [1], T = 1`):
    `volume.real = 2(exp 1 - 1) > 0`, whereas `2 * ctPaperVolumeSum 1 ![1] = 2(1 - exp 1) < 0`.
  - `Papers.arxiv_2210_08480.errata_thm7_pair_abs_counterexample` (`λ = (-2, 1), J = {0, 1}`):
    `ctSignedPhiFactor = 3/2` vs `ctPaperPhiFactor = -3/2`.
  - `Papers.arxiv_2210_08480.errata_thm7_n2_sign_counterexample` (`n = 2, A = diag(-1, 2), b = [1, 1], T = 1`):
    `volume.real < 4`, whereas both `4 * ctPaperVolumeSum` and `4 * |ctPaperVolumeSum|` exceed `24`.
- **Repair**: `volumeReal_ctSingleInputReachableRegion_eq` uses signed `ctSignedPhiFactor`,
  `ctSignCoeff` (`(-1)^{|J| |Jᶜ|} c_J^{(n)}`), and outer absolute value `|ctSignedVolumeSum T lam|`.

### 10. Continuous-Time Circumscribed Side Length (`\label{eq:e220299}`, `paper13_2.tex:1007`)

- **Discrepancy**: Divides by `λ_i` instead of `|λ_i|`, yielding a negative side length when
  `λ_i < 0` and `T > 0`.
- **Counterexample**:
  `Papers.arxiv_2210_08480.errata_eq99_ctSideLength_sign_counterexample` (`ContinuousTime.lean`)
  proves that for `n = 1, W = 1, b = [1], λ = [-1], T = 1`,
  `ctCircumscribedSideLength W b lam 1 0 = 1 - exp(-1) > 0`, whereas dividing by `λ_0 = -1` gives
  `-(1 - exp(-1)) < 0`.
- **Repair**: `ctCircumscribedSideLength` takes `|1 - Real.exp (lam i * T)| / |lam i|`.
