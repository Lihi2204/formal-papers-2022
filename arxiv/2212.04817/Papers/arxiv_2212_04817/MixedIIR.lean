module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-Gen Xia, "A New OFDM System for IIR
   Channels", arXiv:2212.04817 (v1), https://arxiv.org/abs/2212.04817. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04817.PureIIR

/-!
# OFDM Transmission Over a Mixed FIR–IIR Channel

This module formalizes Section 3 (`sec3`) of arXiv:2212.04817v1 for a general mixed FIR and IIR
channel $H(z) = B(z) / A(z)$ with $B(z) = \sum_{k=0}^G b(k) z^{-k}$,
$A(z) = \sum_{k=0}^G a(k) z^{-k}$, and $N > G$ subcarriers.

## Main declarations

- `Papers.arxiv_2212_04817.mixedIIR_output_eq_guardStream`: global time-domain output
  $u_n = \sum_{k=0}^G b(k) y_{n-k}$ interleaved into guard intervals $\bar{u}_n$ and payload
  blocks $u_n^m$.
- `Papers.arxiv_2212_04817.twoBlock_mixed_guardInterval_eq`: two-block guard-interval formula
  `(3.3)` for $\bar{u}_n$ ($0 \le n < G$).
- `Papers.arxiv_2212_04817.mixedIIR_subchannel_eq` and
  `Papers.arxiv_2212_04817.mixedIIR_subchannel_inv`: exact end-to-end ISI-free subchannel
  relations `(3.6)` ($U_k^i = \frac{B_k}{A_k} X_k^i$) and `(3.7)`
  ($X_k^i = \frac{A_k}{B_k} U_k^i$), showing exact cancellation of the $G$-sample offset phase
  factors.
- `Papers.arxiv_2212_04817.mixedIIR_tx_rx_roundtrip`: end-to-end transmitter synthesis and
  receiver demodulation over $B(z)/A(z)$.
- `Papers.arxiv_2212_04817.guardStream_independent_of_B`: independence of the transmitted signal
  $x_n$ from $B(z)$ (`sec3`, lines 343–348).
- `Papers.arxiv_2212_04817.mixedIIR_general_guard_length`: extension to guard/CP lengths
  $L \ge \max(G_A, G_B)$ (`sec3`, lines 349–351).

## Source correspondence

- Equations `(3.1)`–`(3.7)`, Figure 2, and the remarks in `paper.tex`
  (`sec3`, lines 284–361).

## Formalization notes

Equation `(3.4)` and the intermediate equality $U_k^i = B_k Y_k^i$ in `(3.6)` omit the $G$-sample
block-offset phase factor $\mathrm{stdAddChar}(G \cdot k)$, which cancels against
$\mathrm{stdAddChar}(-G \cdot k)$ in $Y_k^i = \frac{\mathrm{stdAddChar}(-Gk)}{A_k} X_k^i$ so that
$U_k^i = \frac{B_k}{A_k} X_k^i$ and $X_k^i = \frac{A_k}{B_k} U_k^i$ hold literally. See
`Papers/arxiv_2212_04817/Errata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_04817

open Complex Finset
open scoped FourierTransform

/-! ### Time-Domain Mixed Channel Output (`sec3`, Equations `(3.1)`–`(3.4)`) -/

/-- Global time-domain output of the mixed channel $B(z)/A(z)$: when
$x = \mathrm{guardStream}\ N\ G\ a\ y_{\mathrm{blocks}}$ and
$y = \mathrm{cpStream}\ N\ G\ y_{\mathrm{blocks}}$ satisfies $a * y = x$, the FIR stage
$u = b * y$ equals $\mathrm{guardStream}\ N\ G\ b\ y_{\mathrm{blocks}}$ on $\mathbb{Z}$. -/
theorem mixedIIR_output_eq_guardStream (N G : ℕ) [NeZero N] (hGN : G < N)
    (a b : ℕ → ℂ) (yBlocks : ℤ → ZMod N → ℂ) :
    (∀ t : ℤ, firFilter G a (cpStream N G yBlocks) t = guardStream N G a yBlocks t) ∧
    (∀ t : ℤ, firFilter G b (cpStream N G yBlocks) t = guardStream N G b yBlocks t) :=
  ⟨eq_2_4_firFilter_cpStream N G hGN a yBlocks, eq_2_4_firFilter_cpStream N G hGN b yBlocks⟩

/-- Two-block guard-interval formula `(3.3)` for $\bar{u}_n$ ($0 \le n < G$) connecting blocks
`yBlocks 1` and `yBlocks 2` (Figure 2). -/
theorem twoBlock_mixed_guardInterval_eq (N G : ℕ) [NeZero N]
    (b : ℕ → ℂ) (yBlocks : ℤ → ZMod N → ℂ) {n : ℕ} (hn : n < G) :
    firFilter G b (cpStream N G yBlocks) (2 * ((N + G : ℕ) : ℤ) + (n : ℤ)) =
      ∑ k ∈ Finset.range (n + 1), b k * yBlocks 2 ((n - k : ℕ) : ZMod N) +
        ∑ k ∈ Finset.Ioc n G, b k * yBlocks 1 ((n + G - k : ℕ) : ZMod N) :=
  twoBlock_guardInterval_eq N G b yBlocks hn

/-! ### Frequency-Domain ISI-Free Subchannels (`sec3`, Equations `(3.5)`–`(3.7)`) -/

/-- End-to-end subchannel relation `(3.6)` for the mixed channel $B(z)/A(z)$:
when $A_k \ne 0$, the $G$-sample offset phase factors in $U_k = \mathrm{stdAddChar}(Gk) B_k Y_k$
and $Y_k = \frac{\mathrm{stdAddChar}(-Gk)}{A_k} X_k$ cancel identically, yielding
$U_k = \frac{B_k}{A_k} X_k$. -/
theorem mixedIIR_subchannel_eq (N G : ℕ) [NeZero N] (hGN : G < N)
    (a b : ℕ → ℂ) (yBlock : ZMod N → ℂ) (k : ZMod N)
    (hAk : firFreqResponse N G a k ≠ 0) :
    let xBlock := ZMod.cyclicConv (padCoeff N G a)
      (ZMod.cyclicTranslate (-(G : ZMod N)) yBlock)
    let uBlock := ZMod.cyclicConv (padCoeff N G b)
      (ZMod.cyclicTranslate (-(G : ZMod N)) yBlock)
    ZMod.dft uBlock k =
      (firFreqResponse N G b k / firFreqResponse N G a k) * ZMod.dft xBlock k := by
  intro xBlock uBlock
  rw [pureIIR_subchannel_eq N G hGN b yBlock k, pureIIR_subchannel_inv N G hGN a yBlock k hAk]
  have hchar : ZMod.stdAddChar ((G : ZMod N) * k) * ZMod.stdAddChar (-((G : ZMod N) * k)) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  calc
    ZMod.stdAddChar ((G : ZMod N) * k) * firFreqResponse N G b k *
        ((ZMod.stdAddChar (-((G : ZMod N) * k)) / firFreqResponse N G a k) *
          ZMod.dft xBlock k)
        = (ZMod.stdAddChar ((G : ZMod N) * k) * ZMod.stdAddChar (-((G : ZMod N) * k))) *
            (firFreqResponse N G b k / firFreqResponse N G a k) * ZMod.dft xBlock k := by ring
    _ = 1 * (firFreqResponse N G b k / firFreqResponse N G a k) * ZMod.dft xBlock k := by
        rw [hchar]
    _ = (firFreqResponse N G b k / firFreqResponse N G a k) * ZMod.dft xBlock k := by ring

/-- End-to-end subchannel inversion `(3.7)` for the mixed channel $B(z)/A(z)$:
when $A_k \ne 0$ and $B_k \ne 0$, $X_k = \frac{A_k}{B_k} U_k$. -/
theorem mixedIIR_subchannel_inv (N G : ℕ) [NeZero N] (hGN : G < N)
    (a b : ℕ → ℂ) (yBlock : ZMod N → ℂ) (k : ZMod N)
    (hAk : firFreqResponse N G a k ≠ 0) (hBk : firFreqResponse N G b k ≠ 0) :
    let xBlock := ZMod.cyclicConv (padCoeff N G a)
      (ZMod.cyclicTranslate (-(G : ZMod N)) yBlock)
    let uBlock := ZMod.cyclicConv (padCoeff N G b)
      (ZMod.cyclicTranslate (-(G : ZMod N)) yBlock)
    ZMod.dft xBlock k =
      (firFreqResponse N G a k / firFreqResponse N G b k) * ZMod.dft uBlock k := by
  intro xBlock uBlock
  dsimp only [xBlock, uBlock]
  rw [mixedIIR_subchannel_eq N G hGN a b yBlock k hAk]
  field_simp [hAk, hBk]

/-- Full end-to-end mixed-IIR transmitter synthesis and receiver ISI-free demodulation:
given frequency-domain information symbols `XBlocks m` and nonvanishing responses $A_k \ne 0$,
$B_k \ne 0$, the transmitted signal $x$ (constructed without knowledge of $b$) passes through
$B(z)/A(z)$ to produce CP-removed received blocks $u^m$ whose $N$ subcarriers satisfy
$X_k^m = \frac{A_k}{B_k} U_k^m$ with zero intersymbol interference. -/
theorem mixedIIR_tx_rx_roundtrip (N G : ℕ) [NeZero N] (hGN : G < N)
    (a b : ℕ → ℂ)
    (hA : ∀ k : ZMod N, firFreqResponse N G a k ≠ 0)
    (hB : ∀ k : ZMod N, firFreqResponse N G b k ≠ 0)
    (XBlocks : ℤ → ZMod N → ℂ) :
    let yBlocks : ℤ → ZMod N → ℂ := fun m ↦
      ZMod.dft.symm fun k ↦
        (ZMod.stdAddChar (-((G : ZMod N) * k)) / firFreqResponse N G a k) * XBlocks m k
    let x : ℤ → ℂ := guardStream N G a yBlocks
    let u : ℤ → ℂ := firFilter G b (cpStream N G yBlocks)
    (∀ t : ℤ, firFilter G a (cpStream N G yBlocks) t = x t) ∧
    (∀ m : ℤ, ∀ k : ZMod N,
      let uBlock : ZMod N → ℂ := fun s ↦ u (m * ((N + G : ℕ) : ℤ) + ((G + s.val : ℕ) : ℤ))
      (firFreqResponse N G a k / firFreqResponse N G b k) * ZMod.dft uBlock k = XBlocks m k) := by
  intro yBlocks x u
  refine ⟨fun t ↦ eq_2_4_firFilter_cpStream N G hGN a yBlocks t, fun m k ↦ ?_⟩
  intro uBlock
  have huBlock_eq :
      uBlock = ZMod.cyclicConv (padCoeff N G b)
        (ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m)) := by
    ext s
    dsimp only [uBlock, u]
    have hsN : s.val < N := ZMod.val_lt s
    rw [firFilter_cpStream_payload N G hGN b yBlocks m hsN, ZMod.natCast_zmod_val]
  have hxBlock_dft :
      ZMod.dft (ZMod.cyclicConv (padCoeff N G a)
        (ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m))) k = XBlocks m k := by
    rw [pureIIR_subchannel_eq N G hGN a (yBlocks m) k]
    have hdft : ZMod.dft (yBlocks m) k =
        (ZMod.stdAddChar (-((G : ZMod N) * k)) / firFreqResponse N G a k) * XBlocks m k := by
      simp only [yBlocks, LinearEquiv.apply_symm_apply]
    rw [hdft]
    have hchar :
        ZMod.stdAddChar ((G : ZMod N) * k) * ZMod.stdAddChar (-((G : ZMod N) * k)) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hAk := hA k
    calc
      ZMod.stdAddChar ((G : ZMod N) * k) * firFreqResponse N G a k *
          ((ZMod.stdAddChar (-((G : ZMod N) * k)) / firFreqResponse N G a k) * XBlocks m k)
          = (ZMod.stdAddChar ((G : ZMod N) * k) * ZMod.stdAddChar (-((G : ZMod N) * k))) *
              (firFreqResponse N G a k / firFreqResponse N G a k) * XBlocks m k := by ring
      _ = 1 * 1 * XBlocks m k := by rw [hchar, div_self hAk]
      _ = XBlocks m k := by ring
  rw [huBlock_eq, ← mixedIIR_subchannel_inv N G hGN a b (yBlocks m) k (hA k) (hB k), hxBlock_dft]

/-- Transmitter independence from $B(z)$ (`sec3`, lines 343–348): the transmitted signal
$x = \mathrm{guardStream}\ N\ G\ a\ y_{\mathrm{blocks}}$ depends only on `XBlocks` and `a`, so the
same transmitted sequence $x$ achieves exact ISI-free demodulation for every numerator FIR filter
`b : ℕ → ℂ` whose frequency response $B_k$ is nonvanishing. -/
theorem guardStream_independent_of_B (N G : ℕ) [NeZero N] (hGN : G < N)
    (a : ℕ → ℂ) (hA : ∀ k : ZMod N, firFreqResponse N G a k ≠ 0)
    (XBlocks : ℤ → ZMod N → ℂ) :
    let yBlocks : ℤ → ZMod N → ℂ := fun m ↦
      ZMod.dft.symm fun k ↦
        (ZMod.stdAddChar (-((G : ZMod N) * k)) / firFreqResponse N G a k) * XBlocks m k
    let x : ℤ → ℂ := guardStream N G a yBlocks
    ∀ b : ℕ → ℂ, (∀ k : ZMod N, firFreqResponse N G b k ≠ 0) →
      (∀ t : ℤ, firFilter G a (cpStream N G yBlocks) t = x t) ∧
      (∀ m : ℤ, ∀ k : ZMod N,
        let u : ℤ → ℂ := firFilter G b (cpStream N G yBlocks)
        let uBlock : ZMod N → ℂ := fun s ↦ u (m * ((N + G : ℕ) : ℤ) + ((G + s.val : ℕ) : ℤ))
        (firFreqResponse N G a k / firFreqResponse N G b k) * ZMod.dft uBlock k = XBlocks m k) :=
  fun b hB ↦ mixedIIR_tx_rx_roundtrip N G hGN a b hA hB XBlocks

/-- General guard/CP length $L \ge \max(G_A, G_B)$ (`sec3`, lines 349–351): if $a(k) = 0$ for
$k > G_A$, $b(k) = 0$ for $k > G_B$, and $\max(G_A, G_B) \le L < N$, then guard/CP length $L$
simultaneously decouples both the IIR denominator $A(z)$ and the FIR numerator $B(z)$. -/
theorem mixedIIR_general_guard_length (N G_A G_B L : ℕ) [NeZero N]
    (hAL : G_A ≤ L) (hBL : G_B ≤ L) (hLN : L < N)
    (a b : ℕ → ℂ)
    (ha_tail : ∀ k : ℕ, G_A < k → a k = 0)
    (hb_tail : ∀ k : ℕ, G_B < k → b k = 0) :
    (∀ yBlocks : ℤ → ZMod N → ℂ, ∀ t : ℤ,
      firFilter G_A a (cpStream N L yBlocks) t = guardStream N L a yBlocks t) ∧
    (∀ yBlocks : ℤ → ZMod N → ℂ, ∀ t : ℤ,
      firFilter G_B b (cpStream N L yBlocks) t = guardStream N L b yBlocks t) ∧
    (∀ k : ZMod N, firFreqResponse N L a k = firFreqResponse N G_A a k) ∧
    (∀ k : ZMod N, firFreqResponse N L b k = firFreqResponse N G_B b k) := by
  obtain ⟨_, hfreqA, hstreamA⟩ := pureIIR_general_guard_length N G_A L hAL hLN a ha_tail
  obtain ⟨_, hfreqB, hstreamB⟩ := pureIIR_general_guard_length N G_B L hBL hLN b hb_tail
  exact ⟨hstreamA, hstreamB, hfreqA, hfreqB⟩

end Papers.arxiv_2212_04817
