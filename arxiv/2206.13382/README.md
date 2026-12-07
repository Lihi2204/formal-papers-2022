# Orthogonal Delay-Doppler Division Multiplexing (`arXiv:2206.13382v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hai Lin and Jinhong Yuan, *Multicarrier Modulation on Delay-Doppler Plane: Achieving Orthogonality with Fine Resolutions* (`arXiv:2206.13382v1`, `icc2022_CR.tex`).

## Source & Attribution

- **Title**: *Multicarrier Modulation on Delay-Doppler Plane: Achieving Orthogonality with Fine Resolutions*
- **Author(s)**: Hai Lin, Jinhong Yuan
- **Copyright**: Copyright © 2022 Hai Lin, Jinhong Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.13382 (`arXiv:2206.13382v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations and proofs are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`, building on canonical upstream structures including `Gabor.Euclidean.stftFun` / `Gabor.Euclidean.ambiguityFun` (`PaperLib.Analysis.Gabor.Ambiguity`), `Matrix.circulant` (`Mathlib.LinearAlgebra.Matrix.Circulant`), and `Matrix.IsBlockCirculant` / `Matrix.IsBlockCyclicBanded` (`PaperLib.LinearAlgebra.Matrix.BlockCyclicBand`).

- **Formalized mathematical content (Sections II–IV and Appendix A)**:
  - Delay-Doppler (DD) and time-frequency (TF) resolution grids `Γ` and `Π`, cell areas, bandwidth-duration degrees of freedom `B₀ T₀ = M N`, and real-valued symmetric square-root Nyquist pulses `SqrtNyquistPulse` with a concrete normalized witness `SqrtNyquistPulse.rect`.
  - ODDM transmit pulse train `u(t)` (eq. (2)), cyclic-prefix pulse train `u_{cp}(t)`, unit energy normalization, ambiguity function bridged to `Gabor.Euclidean.ambiguityFun`, and Lemma 1 / Appendix A orthogonality proofs plus exact boundary formulas and quantitative bounds.
  - Staggered upsampled-OFDM digital sequence (Section II-B, Fig. 1), PS-OFDM symbols `\tilde x_m(t)`, ODDM waveform `x(t)` (eq. (3)), CP-included waveform `x_{cp}(t)` (eq. (4)), time-support properties, and the Section IV `a(t)`-filtering approximation bound.
  - Doubly-selective received signal `y(t)` (eq. (6)), matched filter `Y(m, n)`, sharp and general sample-wise DD domain input-output relations (eq. (7)), equivalent `MN × MN` DD channel matrix `H` (eqs. (8)–(9)), circulant sub-blocks `H_l^m`, `N = 1` block-circulant specialization, block cyclic bandedness, and row sparsity (`≤ P` generally and `= P` when `2K < N`).
- **Statement discrepancies and repairs**: Four boundary, wrap-around, and phase-prefactor statements in `arXiv:2206.13382v1` are formally witnessed by concrete counterexamples in `Papers/arxiv_2206_13382/Errata.lean` and sharply repaired in the main modules; see `## Formalization Notes` below.
- **Non-theorem empirical content**: Section V (5 GHz Extended Vehicular A channel simulations, PSD comparison in Fig. 4, and message-passing BER curves in Fig. 5) presents numerical simulation benchmarks rather than mathematical theorems and is not formalized.

## Formalization Notes

All references below are to the compiled LaTeX source `icc2022_CR.tex` (`arXiv:2206.13382v1`). Each note is witnessed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine `DDSystemParams` and `SqrtNyquistPulse` carriers in `Papers/arxiv_2206_13382/Errata.lean`, together with the joint standing-hypothesis non-vacuity witness `Papers.arxiv_2206_13382.standing_hypotheses_nonvacuous`, and sharply repaired in the main formalization modules.

1. **Lemma 1 (eq. (5), `icc2022_CR.tex:563-570`) and Appendix A (`icc2022_CR.tex:720-741`) — Boundary Ambiguity (`M - 2Q < |m| ≤ M - 1`, `0 < |n| ≤ N - 1`)**:
   - Lemma 1 states `A_{u,u}(m T / M, n / (N T)) = \delta(m) \delta(n)` as an exact equality for all `|m| ≤ M - 1` and `|n| ≤ N - 1`. Appendix A proves exact equality for `|m| ≤ M - 2Q` (`icc2022_CR.tex:706-718`) and for `n = 0` (`icc2022_CR.tex:728-733`), whereas in the boundary regime `M - 2Q < |m| ≤ M - 1` with `n ≠ 0` (`icc2022_CR.tex:734-741`) it approximates `e^{j 2π n \dot\tau / (N T)} ≈ 1` and writes the resulting integral eq. (12) as `= 0`. For `n ≠ 0`, the boundary integral is generically nonzero of order `O(Q / (M N^2))`.
   - **Witness**: `Papers.arxiv_2206_13382.lemma1_boundary_counterexample` constructs an explicit piecewise-constant symmetric `SqrtNyquistPulse` for `M = 8`, `N = 4`, `Q = 1`, `T = 1` (satisfying `4Q ≤ M`), `m = 7`, `n = 1` with `ddAmbiguityReal P (pulseTrain P a) (pulseTrain P a) 7 1 ≠ 0`.
   - **Sharp repair** (`Papers/arxiv_2206_13382/PulseOrthogonality.lean`): `ambiguity_u_interior_eq` (exact equality for `|m| ≤ M - 2Q`, `|n| ≤ N - 1`), `ambiguity_u_zero_doppler` (exact equality for `n = 0`, `|m| ≤ M - 1`), and `ambiguity_u_boundary_pos_formula`, `ambiguity_u_boundary_neg_formula`, `norm_ambiguity_u_boundary_le` (exact boundary formulas and the bound `‖A_{u,u}(m T / M, n / (N T))‖ ≤ (2π |n| Q) / (M N^2)` for `M - 2Q < |m| ≤ M - 1`, `0 < |n| ≤ N - 1` under `4Q ≤ M`).

2. **Appendix A, Eq. (12) (`icc2022_CR.tex:722-726, 739`) — Spurious `+T` / `ṁ = m - M` Leading Phase Factor**:
   - In step `(a)` (`icc2022_CR.tex:724`), an extra `+ T` enters the exponent `e^{-j 2π n (t - m T / M) / (N T)}`, introducing an extra factor `e^{-j 2π n / N}` (`≠ 1` for `0 < |n| ≤ N - 1`) that replaces `m` by `\dot m = m - M` in the leading exponential `e^{j 2π \dot m n / (M N)}` of eq. (12) (`icc2022_CR.tex:726, 739`). This unit-modulus factor cancels when `n = 0` and does not affect the magnitude bound, while the literal equality in eq. (12) differs by `e^{-j 2π n / N}`.
   - **Witness**: `Papers.arxiv_2206_13382.eq12_phase_prefactor_counterexample` (`M = 8`, `N = 4`, `Q = 1`, `T = 1`, `m = 7`, `n = 1`) proves `ddAmbiguityReal` differs from the literal eq. (12) right-hand side with `\dot m = -1` by `e^{-j 2π / 4} = -i ≠ 1`.
   - **Sharp repair** (`Papers/arxiv_2206_13382/PulseOrthogonality.lean`): `ambiguity_u_boundary_pos_formula` proves the exact positive-boundary identity with the true leading exponential `e^{j 2π m n / (M N)}`.

3. **Section III-A, Eq. (7) (`icc2022_CR.tex:593-599`) — Doppler Index Wrap-Around Factor (`(n : ℤ) - k_p ∉ {0, ..., N - 1}`)**:
   - Writing `(n : ℤ) - k_p = \dot n - r N` with `\dot n = [n - k_p]_N ∈ {0, ..., N - 1}` and `r = -⌊(n - k_p) / N⌋`, the single-symbol matched-filter integral evaluates to `dopplerWrapFactor P a r = N ∫ a(\tau)^2 e^{j 2π r \tau / T} d\tau` times the phase-shifted symbol term. This factor equals `1` when `r = 0` (`0 ≤ n - k_p < N`), and for `r ≠ 0` is `1 + O(|r| Q / M)` rather than identically `1`.
   - **Witness**: `Papers.arxiv_2206_13382.eq7_doppler_wrap_counterexample` (`M = 8`, `N = 4`, `Q = 1`, `T = 1`, `L = 1`, `SqrtNyquistPulse.rect`, single unit path `{h = 1, l = 0, k = 1}`, unit symbol at `(0, 3)`) satisfies all standing and isolating hypotheses (`4Q ≤ M`, `L + 2Q ≤ M + 1`, `m = 0 ≤ M - 2Q`, `2 |k_p| < N`, `NoCrossDelayOverlap`, `NoTailSuffixLeak`) and proves the matched-filter output at `(0, 0)` equals `(8 / π) * sin(π / 8) ≠ 1`.
   - **Sharp repair** (`Papers/arxiv_2206_13382/DemodulationKernel.lean`, `Demodulation.lean`): `dopplerWrapFactor`, `dopplerWrapFactor_zero`, `norm_dopplerWrapFactor_sub_one_le` (`‖dopplerWrapFactor P a r - 1‖ ≤ (2π |r| Q) / M`), `ddDemod_eq_sum_general`, and exact eqs. (7)–(8) equalities `ddDemod_eq_sum_of_no_doppler_wrap(_interior)`, `ddDemod_eq_channelMatrix_mulVec_add(_interior)`, and `ddDemod_noiseless_eq_channelMatrix_mulVec(_interior)` whenever `0 ≤ (n : ℤ) - p.k < N` (`K ≤ n < N - K`).

4. **Section II-C and Section III-A, Eq. (7) (`icc2022_CR.tex:555-561, 593-599`) — Cyclic-Suffix Tail Overlap (`m > M - 2Q`)**:
   - Eq. (7) is written for all `0 ≤ m ≤ M - 1` using `u_{cp}(t) = ∑_{\dot n = -1}^{N - 1} a(t - \dot n T)` (`icc2022_CR.tex:556`), which prepends a cyclic prefix (`\dot n = -1`) without appending a cyclic suffix (`\dot n = N`). For `m ≤ M - 2Q`, all `N` lobes of `u(t - m T / M)` pair cleanly with lobes of `u_{cp}(t - (m' + l_p) T / M)`. For `m > M - 2Q` and `(m' : ℤ) + l_p - m < -(M - 2Q)`, only `N - 1` lobes overlap, breaking the `N`-th-root-of-unity cancellation when `n ≠ n' + k_p` unless those head symbols vanish (`NoTailSuffixLeak`) or a cyclic suffix is included.
   - **Witness**: `Papers.arxiv_2206_13382.eq7_tail_boundary_counterexample` (`M = 8`, `N = 4`, `Q = 1`, `T = 1`, `L = 1`, single identity path `{h = 1, l = 0, k = 0}`, unit symbol at `(0, 1)`, no Doppler wrap) proves the matched-filter output at `(7, 0)` is strictly nonzero while the eq. (7) RHS is `0`.
   - **Sharp repair** (`Papers/arxiv_2206_13382/Demodulation.lean`): `NoTailSuffixLeak`, `noTailSuffixLeak_of_le`, `noTailSuffixLeak_of_headGuard`, `noTailSuffixLeak_of_noCrossDelayOverlap`, unconditional interior equalities `ddDemod_eq_sum_of_no_doppler_wrap_interior` / `ddDemod_eq_channelMatrix_mulVec_add_interior` / `ddDemod_noiseless_eq_channelMatrix_mulVec_interior` for `m ≤ M - 2Q`, and full-range `Fin M` equalities under `NoTailSuffixLeak`.

5. **Explicit Domain and Regularity Conditions (Sections II–III and Appendix A, `icc2022_CR.tex:473, 593-642, 720`)**:
   - Appendix A (`icc2022_CR.tex:720`) uses `2Q ≤ M - 2Q` (`4Q ≤ M`) for the boundary ambiguity decomposition (`ambiguity_u_boundary_pos_formula`, `ambiguity_u_boundary_neg_formula`, `norm_ambiguity_u_boundary_le`), while zero-Doppler orthogonality (`ambiguity_u_zero_doppler`) holds across `|m| ≤ M - 1` without `4Q ≤ M`.
   - Section III-A channel demodulation (`DemodulationKernel.lean`, `Demodulation.lean`) uses `L + 2Q ≤ M + 1` so the `(L - 1) T / M` cyclic prefix fits within the `T - 2Q T / M` guard interval without `2T` overlap, causal integer delays `l : ℕ` matching `0 ≤ l ≤ L - 1` (`icc2022_CR.tex:601, 610`), `MemLp z 2 volume` for $L^2$ noise integrability in `ddMatchedFilter`, and `2K < N` (`ddEquivalentChannelMatrix_row_nnz_eq`, `ChannelMatrix.lean`) to avoid Doppler aliasing modulo `N` in the exact row-sparsity equality `= P` (`ddEquivalentChannelMatrix_row_nnz_le` gives `≤ P` unconditionally).

## Module Map

- `Papers/arxiv_2206_13382/Defs.lean`: system parameters `DDSystemParams`, channel path `DDChannelPath`, grids `tfGrid` / `ddGrid`, area/DoF identities (`tfGrid_cell_area`, `ddGrid_cell_area`, `ddGrid_total_area`, `bandwidth_mul_frameDuration`), and `SqrtNyquistPulse` with `SqrtNyquistPulse.rect`.
- `Papers/arxiv_2206_13382/PulseOrthogonality.lean`: `pulseTrain`, `cpPulseTrain`, `ddAmbiguity` / `ddAmbiguityReal`, Gabor ambiguity bridges (`ddAmbiguity_eq_exp_mul_stftFun`, `ddAmbiguity_eq_exp_mul_ambiguityFun`), `pulseTrain_energy`, `ambiguity_u_interior_formula`, `ambiguity_u_interior_eq`, `ambiguity_u_zero_doppler`, `ambiguity_u_boundary_pos_formula` (repairing the eq. (12) prefactor), `ambiguity_u_boundary_neg_formula`, and `norm_ambiguity_u_boundary_le`.
- `Papers/arxiv_2206_13382/Modulation.lean`: `psOfdmSymbol`, `oddmWaveform`, `cpOddmWaveform`, support/guard identities (`oddmWaveform_eq_zero_of_lt`, `oddmWaveform_eq_zero_of_gt`, `cpOddmWaveform_cpSpan_subset`, `cpOddmWaveform_eq_oddmWaveform_of_gt`), `oddmDigitalSeq`, `discreteFilteredWaveform`, `norm_oddmWaveform_sub_discreteFilteredWaveform_le`, and `oddmWaveform_eq_discreteFilteredWaveform_of_zero_doppler`.
- `Papers/arxiv_2206_13382/ChannelMatrix.lean`: `dopplerOffset`, `DDChannelGrid`, `cyclicShiftPow`, `cyclicShiftMatrix`, `ddSubBlock` (`H_l^m`), `ddSubBlock_isCirculant`, `ddSubBlock_single_path`, `ddSubBlock_eq_zero`, `cpPhaseDiagMatrix` (`D`), `ddEquivalentChannelMatrix` (`H`), `ddCyclicShiftSymbol`, `ddEquivalentChannelMatrix_mulVec`, `ddEquivalentChannelMatrix_isBlockCirculant_of_N_eq_one`, `ddEquivalentChannelMatrix_isBlockCyclicBanded_sub_one`, `ddEquivalentChannelMatrix_row_nnz_le`, and `ddEquivalentChannelMatrix_row_nnz_eq`.
- `Papers/arxiv_2206_13382/DemodulationKernel.lean`: `ddReceivedSignal`, `ddMatchedFilter`, `dopplerWrapFactor`, `dopplerWrapFactor_zero`, `norm_dopplerWrapFactor_sub_one_le`, `ddPathKernelIntegral_of_le_eq`, `ddPathKernelIntegral_of_lt_eq`, and cross-delay vanishing theorems.
- `Papers/arxiv_2206_13382/Demodulation.lean`: `ddReceivedSignal_eq_sum_cpOddmWaveform` (eq. (6) channel-output bridge), `NoCrossDelayOverlap`, `NoTailSuffixLeak`, `noTailSuffixLeak_of_le`, `noTailSuffixLeak_of_headGuard`, `ddDemod_eq_sum_general`, `ddDemod_eq_sum_of_no_doppler_wrap`, `ddDemod_eq_sum_of_no_doppler_wrap_interior`, `ddChannelGridPaths`, `ddDemod_eq_channelMatrix_mulVec_add`, `ddDemod_eq_channelMatrix_mulVec_add_interior`, `ddDemod_noiseless_eq_channelMatrix_mulVec`, and `ddDemod_noiseless_eq_channelMatrix_mulVec_interior`.
- `Papers/arxiv_2206_13382/Errata.lean`: non-degenerate standing-hypothesis witness `standing_hypotheses_nonvacuous` and formal counterexamples `lemma1_boundary_counterexample`, `eq12_phase_prefactor_counterexample`, `eq7_tail_boundary_counterexample`, and `eq7_doppler_wrap_counterexample`.

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2206_13382.Errata'
```
