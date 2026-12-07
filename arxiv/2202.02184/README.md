# Singleton Bounds for Entanglement-Assisted Classical and Quantum Error Correcting Codes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Manideep Mamindlapally and Andreas Winter,
*"Singleton Bounds for Entanglement-Assisted Classical and Quantum Error Correcting Codes"*
(`arXiv:2202.02184`, DOI `10.1109/TIT.2023.3277808`).

All compiled numbered lemmas and theorems of the paper (Lemmas 1–4 and Theorems 5–8), together with
the Section 5 geometric analysis of the erasure rate region, the Section 8 Singleton bound
specializations for EAQECCs, QECCs, and classical codes, and unconditional non-degenerate ground
witnesses, are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Singleton Bounds for Entanglement-Assisted Classical and Quantum Error Correcting Codes*
- **Author(s)**: Manideep Mamindlapally, Andreas Winter
- **Copyright**: Copyright © 2022 Manideep Mamindlapally, Andreas Winter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.02184 (`arXiv:2202.02184`); DOI: https://doi.org/10.1109/TIT.2023.3277808
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

This formalization builds directly on canonical finite-dimensional quantum information and
combinatorics APIs from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`:

- **`Mathlib`**: `Real.binEntropy`, `Real.negMulLog`, `Real.logb`, `Convex`, `convexHull`,
  `Set.extremePoints`, compactness, and finite-dimensional complex matrix algebra.
- **`TauCeti`**: `TauCeti.Analysis.Matrix.StrongSubadditivity` (Lieb–Ruskai strong subadditivity
  of von Neumann entropy) and `TauCeti.Analysis.InnerProductSpace.CourantFischer`
  (Courant–Fischer / Weyl eigenvalue inequalities for Fannes–Audenaert continuity).
- **`Cslib`**: `Cslib.Quantum` (`IsDensityMatrix`, `partialTraceLeft`, `partialTraceRight`,
  `vonNeumannEntropy`, `traceNorm`).
- **`CslibFrontier`**: `CslibFrontier.Foundations.Quantum.Bell`,
  `CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo` (concavity and mixing bounds for von
  Neumann entropy), `CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing`
  (contractivity of trace distance under CPTP maps), and
  `CslibFrontier.Foundations.Combinatorics.BinomialTail` (Hoeffding/Chernoff binomial tail bound).

## Module Overview

All declarations live inside `namespace Papers.arxiv_2202_02184` and are exported via
`Papers/arxiv_2202_02184.lean`:

- `QuantumEntropy.lean`: binary entropy `binaryEntropy`, AFW function `afwFunc`, conditional
  entropy `condEntropy`, coherent information `coherentInfo`, mutual and conditional mutual
  information (`mutualInfo`, `condMutualInfo`), strong subadditivity, weak monotonicity,
  block-diagonal classical–quantum states (`blockDiagState`), `classicalCorrState`, and
  `maxEntangledState`.
- `ContinuityBounds.lean`: Fannes–Audenaert continuity (`lemma_fannes`, Lemma 1) and
  Alicki–Fannes–Winter conditional entropy continuity (`lemma_alicki_fannes`, Lemma 2).
- `Channels.lean`: completely positive trace-preserving channels (`QuantumChannel`), Choi–Kraus
  representations, quantum data processing inequalities (`coherentInfo_dataProcessing`,
  `mutualInfo_dataProcessing`), and diamond norm (`diamondNorm`).
- `ErasureChannels.lean`: single-letter (`erasureChannel`), subset (`eraseSubsetChannel`), block
  (`blockErasureChannel`), and i.i.d. (`iidErasureChannel`) quantum erasure channels, convex
  decomposition into block erasure channels, and block-erasure degradability.
- `MultipartiteEntropy.lean`: subset marginals (`subsetMarginalPlain`, `subsetMarginalWithEnv`),
  average subset entropies (`lemma_average_entropies_plain`, `lemma_average_entropies_cond`,
  Lemma 3), and the multipartite inequality (`lemma_crazy_inequality`, Lemma 4).
- `Purification.lean`: equal-dimension SVD purifications (`exists_equalDim_purification`),
  spectral pure-state ensembles, classical–quantum channel outputs (`cqChannelOutput`), and the
  one-shot weak converse rate region (`oneShotRateRegion`).
- `EACQCode.lean`: quantum instruments (`QuantumInstrument`), catalytic EACQ codes (`EACQCode`),
  net rates (`netC`, `netQ`, `netE`), snapshot states (`Gamma`, `Omega`, `OmegaBar`, `GammaBar`),
  ideal output (`GammaBarIdeal`), operational error (`HasError`), and marginal error bounds
  (`hasError_marginals`).
- `Converse.lean`: the general one-shot converse (`thm_converse`, Theorem 5) and its zero-error
  specialization (`thm_converse_zero_error`).
- `ErasureGeometry.lean`: parameterized (`erasureParamRegion`), Fourier–Motzkin eliminated
  (`erasureEliminatedRegion`), and cleared-denominator (`erasureEliminatedRegionCleared`) erasure
  regions, Theorem 7 (`thm_iid_erasure_eliminated`, `thm_iid_erasure_eliminated_cleared`),
  closedness, simplicial cone decomposition, extremal rays, convex hull, and extreme points
  (`extremePoints_erasureParamRegion`).
- `BlockErasure.lean`: `blockErasureRegion`, Theorem 8 (`thm_block_erasure`,
  `thm_block_erasure_mem`), and Section 8 specializations (`singleton_eaqecc`, `singleton_qecc`,
  `singleton_classical`).
- `SingleLetterErasure.lean`: single-letter erasure region (`oneShotRateRegion_erasureChannel_eq`)
  and tensor-power superadditivity (`nsmul_erasureParamRegion_subset_oneShotRateRegion_iid`).
- `IidErasure.lean`: binomial tail truncation (`erasureTailProb_le_exp`,
  `exists_truncErasureChannel`), finite-`n` additivity (`oneShotRateRegion_iidErasure_eq`),
  regularized erasure rate region (`regularizedErasureRateRegion`), and Theorem 6
  (`thm_iid_erasure`, `thm_iid_erasure_eliminated_eq_regularized`, `thm_iid_erasure_operational`).
- `Witnesses.lean`: unconditional non-degenerate ground witnesses (`witness_fannes`,
  `witness_alicki_fannes`, `witness_multipartite_lemmas`, `witness_converse_catalytic`,
  `witness_block_erasure_singleton`, `witness_iid_erasure_and_geometry`), with all registers of
  cardinality at least `2`.

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Lemma 1 (`main.tex:401-409`) | `Papers.arxiv_2202_02184.lemma_fannes` | Source: density matrices `ρ, σ` on finite-dim `A` with `\frac{1}{2}\Vert ρ - σ\Vert_1 ≤ ε ≤ 1`. Lean: `[Fintype ι] [DecidableEq ι]`, `IsDensityMatrix ρ`, `IsDensityMatrix σ`, `traceDistance ρ σ ≤ ε`, `ε ≤ 1`. Exact 1:1 match. | Source & Lean: `\lvert S(ρ) - S(σ)\rvert ≤ ε \log_2 \lvert A\rvert + H_2(ε)`. Exact match. | `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.vonNeumannEntropy`, `traceDistance`, `binaryEntropy` (`Real.binEntropy / Real.log 2`). | Ground witness `witness_fannes` on qubit `|0⟩⟨0|` vs maximally mixed state; `traceDistance ≥ 0` and `ε ≤ 1` guard `H_2`; every binder matches the source statement. | `FAITHFUL` |
| Lemma 2 (`main.tex:411-423`) | `Papers.arxiv_2202_02184.lemma_alicki_fannes`, `abs_coherentInfo_sub_eq_abs_condEntropy_sub` | Source: states `ρ, σ` on `AB` with `\frac{1}{2}\Vert ρ - σ\Vert_1 ≤ ε ≤ 1`. Lean: `IsDensityMatrix ρ`, `IsDensityMatrix σ`, `traceDistance ρ σ ≤ ε` (drops `ε ≤ 1`, valid for all `ε ≥ 0`). | Source & Lean: `\lvert S(A\mid B)_ρ - S(A\mid B)_σ\rvert = \lvert I(A\rangle B)_ρ - I(A\rangle B)_σ\rvert ≤ 2ε \log_2 \lvert A\rvert + g(ε)`. | `Cslib.Quantum.IsDensityMatrix`, `condEntropy`, `coherentInfo`, `traceDistance`, `afwFunc`. | Ground witness `witness_alicki_fannes` on 2-qubit Bell vs maximally mixed state; `afwFunc` matches `(1+x)H_2(x/(1+x))` for `x ≥ 0`. | `GENERALIZES` |
| Lemma 3 (`main.tex:438-453`) | `Papers.arxiv_2202_02184.lemma_average_entropies_plain`, `lemma_average_entropies_cond` | Source: `(n+1)`-party state `ρ` on `A^n Z`, integers `1 ≤ μ ≤ m ≤ n`. Lean: arbitrary finite local dimensions `A : Fin n → Type*` (`[Fintype (A i)]`), `IsDensityMatrix ρ`, `1 ≤ μ`, `μ ≤ m`, `m ≤ n`. Exact 1:1 match. | Source & Lean: `m⁻¹ 𝔼_{\lvert I\rvert = m} S(A_I)_ρ ≤ μ⁻¹ 𝔼_{\lvert J\rvert = μ} S(A_J)_ρ` and conditional version with `S(A_I\mid Z)_ρ`. | `subsetMarginalPlain`, `subsetMarginalWithEnv`, `avgSubsetEntropy`, `avgSubsetCondEntropy`. | Ground witness `witness_multipartite_lemmas` on 3-qubit GHZ state with auxiliary qubit `Z = Fin 2`; `1 ≤ μ ≤ m ≤ n` guards binomial and `m⁻¹` denominators. | `FAITHFUL` |
| Lemma 4 (`main.tex:457-502`) | `Papers.arxiv_2202_02184.lemma_crazy_inequality` | Source: `n`-party state `ρ` on `A^n` (`\lvert A_i\rvert = q`), `d > n/2 + 1` (with tacit `d ≤ n + 1` so `0 ≤ n - d + 1` and `d - 1 ≤ n`). Lean: `∀ i, Fintype.card (A i) = q`, `IsDensityMatrix ρ`, `n + 2 < 2 * d`, `d ≤ n + 1`. | Source & Lean: with `(n - 2d + 2) t = 𝔼_{\lvert J\rvert = n+1-d} S(A_J) - 𝔼_{\lvert I\rvert = d-1} S(A_I)`, gives `0 ≤ t ≤ s̄_{d-1} ≤ \log_2 q` and `S(A^n) ≤ 𝔼_{\lvert J\rvert = n+1-d} S(A_J) + (d-1) t`. | `expectedSubsetEntropy`, `avgSubsetEntropy`, `subsetMarginalPlain`. | Ground witness `witness_multipartite_lemmas` at `n = 3, q = 2, d = 3`; `n + 2 < 2 * d` guards `n - 2d + 2 ≠ 0`; boundary `d = n + 1` proved explicitly. | `FAITHFUL` |
| Section 2 marginal bounds (`main.tex:377-385`) | `Papers.arxiv_2202_02184.EACQCode.hasError_marginals` | Source: EACQ code `code` over `𝓝` with `HasError ε`. Lean: `code : EACQCode N`, `code.HasError ε`. Exact 1:1 match. | Source & Lean: trace distance `≤ ε` on each of the three marginals `M \hat{M}`, `R \hat{X}`, and `T_A' T_B'`. | `EACQCode`, `EACQCode.GammaBar`, `EACQCode.GammaBarIdeal`, `EACQCode.HasError`, `traceDistance`. | Verified on genuine catalytic codes in `Witnesses.lean`; proved from `CslibFrontier` trace-distance contractivity under partial trace. | `FAITHFUL` |
| Theorem 5 (`main.tex:509-617`) | `Papers.arxiv_2202_02184.thm_converse`, `thm_converse_zero_error` | Source: catalytic EACQ code with error `ε` over channel `𝓝`. Lean: `code : EACQCode N` with finite nonempty registers `M, X, TA, TB, TA', TB', V, W` and `code.HasError ε` (or `code.HasError 0`). Exact 1:1 match. | Source & Lean: `∃` finite pure ensemble `(p(u), φ_u^{AA'})` with `\lvert A\rvert = \lvert A'\rvert` whose output `σ^{UAB} = cqChannelOutput N p φ` satisfies all three AFW-perturbed rate inequalities (and `(C, Q, E) ∈ oneShotRateRegion N` at `ε = 0`). | `EACQCode`, `QuantumInstrument`, `QuantumChannel`, `cqChannelOutput`, `cqCoherentInfo`, `cqMarginalUB`, `oneShotRateRegion`. | Ground witness `witness_converse_catalytic` on `QuantumChannel.id (Fin 2)` with all 8 registers of size `≥ 2` (`\lvert X\rvert = 4`, `netQ = 1`, `HasError 0`); every binder matches the source statement. | `FAITHFUL` |
| Theorem 6 (`main.tex:641-732`) | `Papers.arxiv_2202_02184.thm_iid_erasure`, `oneShotRateRegion_erasureChannel_eq`, `oneShotRateRegion_iidErasure_eq`, `thm_iid_erasure_operational` | Source: i.i.d. erasure channel `𝓔_{q,δ}^{⊗ n}` with `q ≥ 1`, `δ ∈ [0, 1]`, `n → ∞`, `ε → 0`. Lean: `1 ≤ q`, `0 ≤ δ ≤ 1` for regularized & finite-`n` additivity; operational theorem takes `code n` with `ε n → 0`, vanishing AFW error per use, and converging amortized rates `(C, Q, E)`. | Source & Lean: `𝓡(𝓔_{q,δ}) = erasureParamRegion q δ`, `𝓡^{(1)}(𝓔_{q,δ}^{⊗ n}) = n • erasureParamRegion q δ`, `𝓡^{(1)}(𝓔_{q,δ}) = erasureParamRegion q δ`, and operational limit `(C, Q, E) ∈ erasureParamRegion q δ`. | `erasureChannel`, `iidErasureChannel`, `oneShotRateRegion`, `regularizedErasureRateRegion`, `erasureParamRegion`. | Ground witness `witness_iid_erasure_and_geometry` at `q = 2, δ = 1/3`; proved for ALL `δ ∈ [0, 1]` via Hoeffding tail truncation (`BinomialTail`) and Theorem 8. | `FAITHFUL` |
| Theorem 7 (`main.tex:737-757`) | `Papers.arxiv_2202_02184.thm_iid_erasure_eliminated`, `thm_iid_erasure_eliminated_cleared`, `thm_iid_erasure_eliminated_eq_regularized` | Source: `𝓔_{q,δ}` with `q ≥ 1`, `δ ∈ [0, 1]` (literal fractions divide by `1 - δ`). Lean: `thm_iid_erasure_eliminated` takes `1 ≤ q`, `0 ≤ δ < 1`; `thm_iid_erasure_eliminated_cleared` covers all `0 ≤ δ ≤ 1` including `δ = 1`. | Source & Lean: `erasureParamRegion q δ = erasureEliminatedRegion q δ` (`= regularizedErasureRateRegion q δ`) and cleared-denominator equality on `[0, 1]`. | `erasureParamRegion`, `erasureEliminatedRegion`, `erasureEliminatedRegionCleared`, `regularizedErasureRateRegion`. | Ground witness `witness_iid_erasure_and_geometry` at `q = 2, δ = 1/3`; `δ < 1` guards `1 - δ ≠ 0` totalization in literal form while cleared form covers `δ = 1`. | `FAITHFUL` |
| Section 5 geometry (`main.tex:760-795, 918`) | `erasureCone_eq_apex_add_S'`, `simplicialConeS'_eq_rays`, `erasureParamRegion_eq_segment_add_S'`, `erasureParamRegion_eq_convexHull`, `extremePoints_erasureParamRegion` | Source: `q ≥ 1` (`q ≥ 2` and `0 < δ < 1` for two distinct extreme points). Lean: exact matching hypotheses `1 ≤ q` (and `2 ≤ q, 0 < δ < 1` for extreme points). | Source & Lean: `S_t = a_t + S'`, `S' = TP + RC + DC`, `erasureParamRegion = [a_0, a_{\log_2 q}] + S' = convexHull (S_0 ∪ S_{\log_2 q})`, and `extremePoints = {a_0, a_{\log_2 q}}`. | `erasureCone`, `erasureApex`, `simplicialConeS'`, `rayTP`, `rayRC`, `rayDC`, `Mathlib` `convexHull` & `Set.extremePoints`. | Ground witness `witness_iid_erasure_and_geometry` verifies the exact extreme-point pair `{(2/3, 0, 0), (0, 2/3, 1/3)}` and distinctness at `q = 2, δ = 1/3`. | `FAITHFUL` |
| Theorem 8 (`main.tex:804-910`) | `Papers.arxiv_2202_02184.thm_block_erasure`, `thm_block_erasure_mem`, `oneShotRateRegion_blockErasure_subset` | Source: zero-error (`ε = 0`) EACQ code over `𝓔_{q, d-1, n}` (`1 ≤ q`, `1 ≤ d ≤ n + 1`). Lean: `1 ≤ q`, `1 ≤ d`, `d ≤ n + 1`, `code : EACQCode (blockErasureChannel q (d - 1) n _)`, `code.HasError 0`. Exact 1:1 match. | Source & Lean: `∃ t ∈ [0, \log_2 q]` with `C + 2Q ≤ (n - d + 1)(\log_2 q + t)`, `Q - E ≤ (n - 2d + 2) t`, and `C + Q - E ≤ (n - d + 1)\log_2 q - (d - 1) t`. | `blockErasureChannel`, `blockErasureRegion`, `EACQCode`, `EACQCode.HasError`. | Ground witness `witness_block_erasure_singleton` constructs a zero-error 2-qubit classical repetition code on `blockErasureChannel 2 1 2` with all 8 registers of size `≥ 2`, attaining `C = 1` sharply. | `FAITHFUL` |
| Section 7–8 specializations (`main.tex:920, 933`) | `singleton_eaqecc`, `singleton_qecc`, `singleton_classical`, `singleton_eaqecc_bounds`, `singleton_qecc_of_region`, `singleton_classical_of_region` | Source: zero-error EACQ code on `𝓔_{q, d-1, n}` restricted to `C = 0` (EAQECC), `C = E = 0` (QECC), or `Q = E = 0` (classical). Lean: exact matching hypotheses on `code` and `blockErasureRegion`. | Source & Lean: Grassl–Huber–Winter EAQECC Singleton bounds, quantum Singleton bound `Q ≤ \max\{0, n - 2d + 2\} \log_2 q`, and classical Singleton bound `C ≤ (n - d + 1) \log_2 q`. | `blockErasureChannel`, `blockErasureRegion`, `EACQCode`. | Ground witness `witness_block_erasure_singleton` attains `singleton_classical` with exact equality `C = (2 - 2 + 1) \log_2 2 = 1`. | `FAITHFUL` |
