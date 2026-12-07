# Formalization of *A New OFDM System for IIR Channels* (`arXiv:2212.04817v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Xiang-Gen Xia, *A New OFDM System for IIR Channels* (`arXiv:2212.04817v1`, `paper.tex`).

### 1. $G$-Sample Block Offset in Equations `(2.5)`, `(2.9)`, `(3.4)`, and `(3.6)`

- **Compiled location**: `paper.tex`, Section 2 (`sec2`), Equations `(2.5)` (line 193) and `(2.9)` (line 221); Section 3 (`sec3`), Equations `(3.4)` (line 314) and `(3.6)` (line 328); Figures 1 and 2 (`fig1`, `fig2`).
- **Source statements**: Under the signal framing defined by `(2.2)`–`(2.3)` and Figures 1–2, each block $y^i = (y_0^i, \dots, y_{N-1}^i)$ is followed by its length-$G$ cyclic prefix $(y_0^i, \dots, y_{G-1}^i)$, whereas the aligned payload blocks $x^i = (x_0^i, \dots, x_{N-1}^i)$ and $u^i = (u_0^i, \dots, u_{N-1}^i)$ begin after the length-$G$ guard interval (i.e., at offset $G$ relative to $y_0^i$, ending at $x_{N-1}^i$ aligned with $y_{G-1}^i$). The paper writes:
  - `(2.5)`: $x_n^i = a(n) \otimes y_n^i$ and `(2.9)`: $X_k^i = A_k Y_k^i$, $Y_k^i = \frac{1}{A_k} X_k^i$,
  - `(3.4)`: $u_n^i = b(n) \otimes y_n^i$ and `(3.6)`: $U_k^i = B_k Y_k^i = \frac{B_k}{A_k} X_k^i$,
  where $X_k^i = \mathrm{FFT}(x_n^i)$, $Y_k^i = \mathrm{FFT}(y_n^i)$, and $U_k^i = \mathrm{FFT}(u_n^i)$.
- **Note**: Because $x_0^i, \dots, x_{N-1}^i$ is aligned with the $N$-sample window $(y_G^i, \dots, y_{N-1}^i, y_0^i, \dots, y_{G-1}^i)$ rather than $(y_0^i, \dots, y_{N-1}^i)$, the block entering the $N$-point cyclic convolution is the $G$-sample cyclic shift $\tilde{y}_n^i = y_{(n+G) \bmod N}^i$. Taking the $N$-point DFT multiplies $Y_k^i$ by the unit-modulus linear-phase factor $W_N^{-Gk} = e^{2\pi i G k / N} = \mathrm{stdAddChar}(G \cdot k)$, which differs from $1$ whenever $N \nmid Gk$.
- **Counterexample (`Papers/arxiv_2212_04817/Errata.lean`)**: Take $N = 2$, $G = 1$ ($0 < G < N$), $a(0) = 1$, $a(1) = 0$ ($A_0 = A_1 = 1 \ne 0$), and $y^1 = (1, 0)$ ($Y_0^1 = Y_1^1 = 1$). Then the extracted block is $x^1 = (0, 1) \ne (1, 0) = a \otimes y^1$, and at subcarrier $k = 1 \in \mathbb{Z}/2\mathbb{Z}$ we have $X_1^1 = -1 \ne 1 = A_1 Y_1^1$ (formalized in `counterexample_eq_2_5_and_2_9` and `counterexample_eq_3_4_and_3_6`).
- **Formalization**: Replacing $y_n^i$ in `(2.5)` and `(3.4)` by its $G$-step cyclic shift $\tilde{y}_n^i = y_{(n+G) \bmod N}^i$ yields
  $$X_k^i = W_N^{-Gk} A_k Y_k^i, \qquad Y_k^i = \frac{W_N^{Gk}}{A_k} X_k^i, \qquad U_k^i = W_N^{-Gk} B_k Y_k^i.$$
  Because $|W_N^{-Gk}| = 1 \ne 0$, all $N$ subchannels remain ISI-free and invertible; furthermore, substituting $Y_k^i = \frac{W_N^{Gk}}{A_k} X_k^i$ into $U_k^i = W_N^{-Gk} B_k Y_k^i$ cancels $W_N^{\pm Gk}$ identically, so the end-to-end mixed-channel relations $U_k^i = \frac{B_k}{A_k} X_k^i$ (`(3.6)`, second equality) and $X_k^i = \frac{A_k}{B_k} U_k^i$ (`(3.7)`) hold literally as written (`mixedIIR_subchannel_eq`, `mixedIIR_subchannel_inv`).

## Source & Attribution

- **Title**: *A New OFDM System for IIR Channels*
- **Author(s)**: Xiang-Gen Xia
- **Copyright**: Copyright © 2022 Xiang-Gen Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.04817 (`arXiv:2212.04817v1`); arXiv eess.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This project formalizes in Lean 4, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the mathematical results of Xiang-Gen Xia's preprint *A New OFDM System for IIR Channels* (`arXiv:2212.04817v1`, `paper.tex`).

The paper designs an orthogonal frequency-division multiplexing (OFDM) transmission scheme with $N$ subcarriers over a discrete-time infinite impulse response (IIR) channel $H(z) = B(z)/A(z)$, where $A(z) = \sum_{k=0}^G a(k) z^{-k}$ and $B(z) = \sum_{k=0}^G b(k) z^{-k}$ have order at most $G < N$. Rather than pre-distorting payload blocks at the transmitter, the transmitter inserts a length-$G$ guard interval $\bar{x}_n$ determined by adjacent blocks and the denominator coefficients $a(0), \dots, a(G)$ so that the intermediate sequence $y_n$ satisfies $x_n = \sum_{k=0}^G a(k) y_{n-k}$ while automatically acquiring a length-$G$ cyclic prefix (CP) on every length-$N$ block. Removing the CP at the receiver converts the IIR channel into $N$ intersymbol-interference-free (ISI-free) subchannels.

All theorems are stated on canonical `ZMod N → ℂ` DFT carriers (`Mathlib.Analysis.Fourier.ZMod` and `PaperLib.Analysis.Fourier.CyclicPlancherel`) and `ℤ → ℂ` discrete-time streams. The formalization covers noiseless algebraic and harmonic channel decoupling (Sections 2 and 3, Equations `(2.1)`–`(3.7)`, Figures 1 and 2, general guard/CP lengths $L \ge \max(G_A, G_B)$, transmitter independence from $B(z)$, and causal IIR uniqueness for $a(0) \ne 0$). Qualitative engineering remarks regarding additive receiver noise and future sensitivity studies under channel estimation errors (Section 4) are not theorem statements in the source.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2212_04817.lean` | Umbrella module re-exporting all declarations in `Papers.arxiv_2212_04817`. |
| `Papers/arxiv_2212_04817/Defs.lean` | Root of unity $W_N$, $z$-domain polynomials $A(z), B(z)$, frequency responses $A_k, B_k$, zero-padded impulse response `padCoeff`, discrete-time FIR filter `firFilter`, guard interval `guardInterval`, cyclic-prefix stream `cpStream`, and aligned guard-interval stream `guardStream`. |
| `Papers/arxiv_2212_04817/PureIIR.lean` | Section 2 (`sec2`, Eqs. `(2.1)`–`(2.9)`, Fig. 1): global time-domain identity `(2.4)`, two-block guard interval `(2.6)`, frequency-domain subchannel decoupling `(2.9)`, end-to-end transmitter/receiver recovery, causal IIR uniqueness ($a(0) \ne 0$), and general guard/CP length $L \ge G$. |
| `Papers/arxiv_2212_04817/MixedIIR.lean` | Section 3 (`sec3`, Eqs. `(3.1)`–`(3.7)`, Fig. 2): mixed FIR–IIR stream decomposition, two-block guard interval `(3.3)`, end-to-end ISI-free subchannel relations `(3.6)`–`(3.7)` with exact phase-factor cancellation, transmitter independence from $B(z)$, and general guard/CP length $L \ge \max(G_A, G_B)$. |
| `Papers/arxiv_2212_04817/Errata.lean` | Concrete $N = 2, G = 1$ counterexample and sharp necessary-and-sufficient characterization for the $G$-sample cyclic-shift offset omitted in Equations `(2.5)`, `(2.9)`, `(3.4)`, and `(3.6)`. |

## Correspondence with Source Preprint

| Source Location (`paper.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Eq. `(2.1)` (`sec2`, line 162) | `firTransferPoly`, `firTransferPoly_def` |
| Eqs. `(2.2)`–`(2.3)` & Fig. 1 (`sec2`, lines 177–182, 271–276) | `cpStream`, `guardStream`, `cpStream_block_offset`, `guardStream_guard_offset`, `guardStream_payload_offset` |
| Eq. `(2.4)` (`sec2`, line 189) | `firFilter`, `eq_2_4_firFilter_cpStream` |
| Eqs. `(2.5)`–`(2.6)` (`sec2`, lines 193, 201) | `firFilter_cpStream_payload`, `firFilter_cpStream_guard`, `twoBlock_guardInterval_eq` |
| Eqs. `(2.7)`–`(2.8)` (`sec2`, lines 208, 215) | `twiddleFactor`, `firFreqResponse`, `dft_padCoeff_eq_firFreqResponse` |
| Eq. `(2.9)` & demodulation (`sec2`, lines 221, 226–244) | `pureIIR_subchannel_eq`, `pureIIR_subchannel_inv`, `pureIIR_tx_rx_roundtrip`, `causal_iir_unique_solution` |
| Remark on guard/CP length $L \ge G$ (`sec2`, lines 245–247) | `pureIIR_general_guard_length` |
| Eqs. `(3.1)`–`(3.4)` & Fig. 2 (`sec3`, lines 286–315, 356–361) | `mixedIIR_output_eq_guardStream`, `twoBlock_mixed_guardInterval_eq` |
| Eqs. `(3.5)`–`(3.7)` (`sec3`, lines 319–334) | `mixedIIR_subchannel_eq`, `mixedIIR_subchannel_inv`, `mixedIIR_tx_rx_roundtrip` |
| Remarks on $B(z)$-independence & length $L$ (`sec3`, lines 343–351) | `guardStream_independent_of_B`, `mixedIIR_general_guard_length` |
