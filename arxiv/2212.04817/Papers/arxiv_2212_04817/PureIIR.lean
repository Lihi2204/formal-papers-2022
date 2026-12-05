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

public import Papers.arxiv_2212_04817.Defs

/-!
# OFDM Transmission Over a Pure IIR Channel

This module formalizes Section 2 (`sec2`) of arXiv:2212.04817v1 for a pure IIR channel
$H(z) = 1 / A(z)$ with $A(z) = \sum_{k=0}^G a(k) z^{-k}$ and $N > G$ subcarriers.

## Main declarations

- `Papers.arxiv_2212_04817.firFilter_cpStream_payload`: payload cyclic-convolution identity at
  offsets $G \le r < N + G$.
- `Papers.arxiv_2212_04817.firFilter_cpStream_guard`: guard-interval identity `(2.6)` at offsets
  $0 \le r < G$.
- `Papers.arxiv_2212_04817.eq_2_4_firFilter_cpStream`: global linear convolution `(2.4)`
  $x_n = \sum_{k=0}^G a(k) y_{n-k}$ for all integers $n \in \mathbb{Z}$.
- `Papers.arxiv_2212_04817.pureIIR_subchannel_eq` and
  `Papers.arxiv_2212_04817.pureIIR_subchannel_inv`: conversion of $1/A(z)$ into $N$ ISI-free
  subchannels `(2.9)` (including the exact $G$-sample offset phase factor).
- `Papers.arxiv_2212_04817.pureIIR_tx_rx_roundtrip`: full transmitter guard-interval synthesis and
  receiver ISI-free symbol recovery.
- `Papers.arxiv_2212_04817.causal_iir_unique_solution`: uniqueness of causal IIR response when
  $a(0) \ne 0$.
- `Papers.arxiv_2212_04817.pureIIR_general_guard_length`: extension to guard/CP lengths $L \ge G$
  (Remark in `sec2`).

## Source correspondence

- Equations `(2.4)`–`(2.9)`, Figure 1, and the remarks in `paper.tex`
  (`sec2`, lines 186–276).

## Formalization notes

Equations `(2.5)` and `(2.9)` in `paper.tex` omit the cyclic-shift offset of $G$ samples between
$(y_0^i, \dots, y_{N-1}^i)$ and $(x_0^i, \dots, x_{N-1}^i)$ shown in Figure 1, which introduces the
exact unit-modulus phase factor $\mathrm{stdAddChar}(G \cdot k) = W_N^{-Gk}$. See
`Papers/arxiv_2212_04817/Errata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_04817

open Complex Finset
open scoped FourierTransform

/-! ### Time-Domain Block Convolution and Guard-Interval Identities -/

/-- At payload offsets $G + s$ ($0 \le s < N$) of block `m`, applying the FIR filter `a` to
`cpStream N G yBlocks` equals the $N$-point cyclic convolution of `padCoeff N G a` with the
$G$-shifted block `ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m)`. -/
theorem firFilter_cpStream_payload (N G : ℕ) [NeZero N] (hGN : G < N)
    (a : ℕ → ℂ) (yBlocks : ℤ → ZMod N → ℂ) (m : ℤ) {s : ℕ} (hs : s < N) :
    firFilter G a (cpStream N G yBlocks) (m * ((N + G : ℕ) : ℤ) + ((G + s : ℕ) : ℤ)) =
      ZMod.cyclicConv (padCoeff N G a)
        (ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m)) (s : ZMod N) := by
  have hNG : 0 < N + G := Nat.add_pos_left (NeZero.pos N) G
  rw [firFilter_apply, ZMod.cyclicConv_apply]
  have hrhs :
      (∑ t : ZMod N, padCoeff N G a t *
        ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m) ((s : ZMod N) - t)) =
      ∑ k ∈ Finset.range (G + 1), a k *
        ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m) ((s : ZMod N) - (k : ZMod N)) := by
    have hterm : ∀ t : ZMod N,
        padCoeff N G a t *
          ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m) ((s : ZMod N) - t) =
        if t.val ≤ G then
          a t.val * ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m)
            ((s : ZMod N) - (t.val : ZMod N))
        else 0 := by
      intro t
      rw [padCoeff_apply]
      split_ifs with ht
      · rw [ZMod.natCast_zmod_val]
      · exact zero_mul _
    simp_rw [hterm]
    have hsum :
        (∑ t : ZMod N, if t.val ≤ G then
          a t.val * ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m)
            ((s : ZMod N) - (t.val : ZMod N)) else 0) =
        ∑ k ∈ Finset.range N, if k ≤ G then
          a k * ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m)
            ((s : ZMod N) - (k : ZMod N)) else 0 := by
      cases N with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ n =>
        exact Fin.sum_univ_eq_sum_range
          (fun k ↦ if k ≤ G then
            a k * ZMod.cyclicTranslate (-(G : ZMod (n + 1))) (yBlocks m)
              ((s : ZMod (n + 1)) - (k : ZMod (n + 1))) else 0) (n + 1)
    rw [hsum, ← Finset.sum_filter]
    have hfilt : (Finset.range N).filter (· ≤ G) = Finset.range (G + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
  rw [hrhs]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkG : k ≤ G := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hshift :
      m * ((N + G : ℕ) : ℤ) + ((G + s : ℕ) : ℤ) - (k : ℤ) =
        m * ((N + G : ℕ) : ℤ) + ((G + s - k : ℕ) : ℤ) := by
    push_cast
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hshift, cpStream_block_offset N G hNG yBlocks m (by omega), ZMod.cyclicTranslate_apply]
  congr 2
  have hnat : G + s - k + k = G + s := Nat.sub_add_cancel (by omega)
  have hcast : ((G + s - k : ℕ) : ZMod N) + (k : ZMod N) = (G : ZMod N) + (s : ZMod N) := by
    rw [← Nat.cast_add, hnat, Nat.cast_add]
  calc
    ((G + s - k : ℕ) : ZMod N)
        = ((G + s - k : ℕ) : ZMod N) + (k : ZMod N) - (k : ZMod N) := by ring
    _ = (G : ZMod N) + (s : ZMod N) - (k : ZMod N) := by rw [hcast]
    _ = (s : ZMod N) - (k : ZMod N) - -(G : ZMod N) := by ring

/-- At guard-interval offsets $r < G$ of block `m`, applying the FIR filter `a` to
`cpStream N G yBlocks` equals `guardInterval N G a (yBlocks (m - 1)) (yBlocks m) r` (`(2.6)`). -/
theorem firFilter_cpStream_guard (N G : ℕ) [NeZero N]
    (a : ℕ → ℂ) (yBlocks : ℤ → ZMod N → ℂ) (m : ℤ) {r : ℕ} (hr : r < G) :
    firFilter G a (cpStream N G yBlocks) (m * ((N + G : ℕ) : ℤ) + (r : ℤ)) =
      guardInterval N G a (yBlocks (m - 1)) (yBlocks m) r := by
  have hNG : 0 < N + G := Nat.add_pos_left (NeZero.pos N) G
  rw [firFilter_apply, guardInterval_apply]
  have hunion : Finset.range (G + 1) = Finset.range (r + 1) ∪ Finset.Ioc r G := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.range (r + 1)) (Finset.Ioc r G) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_Ioc] at hk2
    omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hshift :
        m * ((N + G : ℕ) : ℤ) + (r : ℤ) - (k : ℤ) =
          m * ((N + G : ℕ) : ℤ) + ((r - k : ℕ) : ℤ) := by
      rw [Nat.cast_sub hkr]
      ring
    rw [hshift, cpStream_block_offset N G hNG yBlocks m (by omega)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Ioc.mp hk with ⟨hrk, hkG⟩
    have hshift :
        m * ((N + G : ℕ) : ℤ) + (r : ℤ) - (k : ℤ) =
          (m - 1) * ((N + G : ℕ) : ℤ) + ((N + (r + G - k) : ℕ) : ℤ) := by
      push_cast
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hshift, cpStream_block_offset N G hNG yBlocks (m - 1) (by omega)]
    congr 2
    push_cast
    rw [ZMod.natCast_self, zero_add]

/-- Equation `(2.4)` globally on $\mathbb{Z}$: for any block sequence `yBlocks` and any $G < N$,
the FIR channel inverse `firFilter G a (cpStream N G yBlocks)` equals `guardStream N G a yBlocks`
at every integer index $t \in \mathbb{Z}$. -/
theorem eq_2_4_firFilter_cpStream (N G : ℕ) [NeZero N] (hGN : G < N)
    (a : ℕ → ℂ) (yBlocks : ℤ → ZMod N → ℂ) (t : ℤ) :
    firFilter G a (cpStream N G yBlocks) t = guardStream N G a yBlocks t := by
  have hNG : 0 < N + G := Nat.add_pos_left (NeZero.pos N) G
  have hP : (0 : ℤ) < ((N + G : ℕ) : ℤ) := Int.natCast_pos.mpr hNG
  set P : ℤ := ((N + G : ℕ) : ℤ)
  set m : ℤ := t / P
  set r : ℕ := (t % P).toNat
  have hr_nonneg : (0 : ℤ) ≤ t % P := Int.emod_nonneg t (ne_of_gt hP)
  have hr_eq : (r : ℤ) = t % P := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < N + G := by
    rw [← Int.ofNat_lt, hr_eq]
    exact Int.emod_lt_of_pos t hP
  have ht : t = m * P + (r : ℤ) := by
    have hdivmod := Int.mul_ediv_add_emod t P
    linarith
  rw [ht]
  by_cases hrG : r < G
  · rw [firFilter_cpStream_guard N G a yBlocks m hrG,
      guardStream_guard_offset N G a yBlocks m hrG]
  · set s : ℕ := r - G
    have hrs : r = G + s := by omega
    have hsN : s < N := by omega
    have hcast : ((G + s : ℕ) : ℤ) = (r : ℤ) := by exact_mod_cast hrs.symm
    rw [← hcast, firFilter_cpStream_payload N G hGN a yBlocks m hsN,
      guardStream_payload_offset N G a yBlocks m hsN]

/-- Two-block guard-interval formula `(2.6)` connecting consecutive blocks `yBlocks 1` and
`yBlocks 2` (Figure 1). -/
theorem twoBlock_guardInterval_eq (N G : ℕ) [NeZero N]
    (a : ℕ → ℂ) (yBlocks : ℤ → ZMod N → ℂ) {n : ℕ} (hn : n < G) :
    firFilter G a (cpStream N G yBlocks) (2 * ((N + G : ℕ) : ℤ) + (n : ℤ)) =
      ∑ k ∈ Finset.range (n + 1), a k * yBlocks 2 ((n - k : ℕ) : ZMod N) +
        ∑ k ∈ Finset.Ioc n G, a k * yBlocks 1 ((n + G - k : ℕ) : ZMod N) := by
  have h := firFilter_cpStream_guard N G a yBlocks 2 hn
  simpa [guardInterval_apply] using h

/-! ### Frequency-Domain ISI-Free Subchannel Decoupling (`sec2`, Equations `(2.7)`–`(2.9)`) -/

/-- Exact frequency-domain subchannel relation for the payload block:
$X_k = \mathrm{stdAddChar}(G \cdot k) \, A_k \, Y_k$. -/
theorem pureIIR_subchannel_eq (N G : ℕ) [NeZero N] (hGN : G < N)
    (a : ℕ → ℂ) (yBlock : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (ZMod.cyclicConv (padCoeff N G a)
      (ZMod.cyclicTranslate (-(G : ZMod N)) yBlock)) k =
      ZMod.stdAddChar ((G : ZMod N) * k) * firFreqResponse N G a k * ZMod.dft yBlock k := by
  rw [ZMod.dft_cyclicConv_apply, dft_padCoeff_eq_firFreqResponse N G hGN,
    ZMod.dft_cyclicTranslate, smul_eq_mul, neg_mul, neg_neg]
  ring

/-- Subchannel inversion formula `(2.9)` (with exact $G$-shift phase factor):
when $A_k \ne 0$, $Y_k = \frac{\mathrm{stdAddChar}(-G \cdot k)}{A_k} X_k$. -/
theorem pureIIR_subchannel_inv (N G : ℕ) [NeZero N] (hGN : G < N)
    (a : ℕ → ℂ) (yBlock : ZMod N → ℂ) (k : ZMod N)
    (hAk : firFreqResponse N G a k ≠ 0) :
    ZMod.dft yBlock k =
      (ZMod.stdAddChar (-((G : ZMod N) * k)) / firFreqResponse N G a k) *
        ZMod.dft (ZMod.cyclicConv (padCoeff N G a)
          (ZMod.cyclicTranslate (-(G : ZMod N)) yBlock)) k := by
  rw [pureIIR_subchannel_eq N G hGN a yBlock k]
  have hchar : ZMod.stdAddChar (-((G : ZMod N) * k)) * ZMod.stdAddChar ((G : ZMod N) * k) = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  calc
    ZMod.dft yBlock k
        = 1 * ZMod.dft yBlock k := (one_mul _).symm
    _ = (ZMod.stdAddChar (-((G : ZMod N) * k)) * ZMod.stdAddChar ((G : ZMod N) * k)) *
          ZMod.dft yBlock k := by rw [hchar]
    _ = (ZMod.stdAddChar (-((G : ZMod N) * k)) / firFreqResponse N G a k) *
          (ZMod.stdAddChar ((G : ZMod N) * k) * firFreqResponse N G a k * ZMod.dft yBlock k) := by
        field_simp [hAk]

/-- End-to-end pure-IIR transmitter synthesis and receiver ISI-free demodulation:
given frequency-domain information symbols `XBlocks m : ZMod N → ℂ` and a channel `a` with
$A_k \ne 0$ for all $k$, constructing $Y_k^m = \frac{\mathrm{stdAddChar}(-Gk)}{A_k} X_k^m$ and
$y^m = \mathcal{F}^-(Y^m)$ produces $x = \mathrm{guardStream}\ N\ G\ a\ y_{\mathrm{blocks}}$
whose payload blocks equal $\mathcal{F}^-(X^m)$ (no symbol distortion before guard-interval
insertion) and whose received CP-removed blocks $y^m$ demodulate exactly to $X^m$. -/
theorem pureIIR_tx_rx_roundtrip (N G : ℕ) [NeZero N] (hGN : G < N)
    (a : ℕ → ℂ) (hA : ∀ k : ZMod N, firFreqResponse N G a k ≠ 0)
    (XBlocks : ℤ → ZMod N → ℂ) :
    let yBlocks : ℤ → ZMod N → ℂ := fun m ↦
      ZMod.dft.symm fun k ↦
        (ZMod.stdAddChar (-((G : ZMod N) * k)) / firFreqResponse N G a k) * XBlocks m k
    let x : ℤ → ℂ := guardStream N G a yBlocks
    (∀ t : ℤ, firFilter G a (cpStream N G yBlocks) t = x t) ∧
    (∀ m : ℤ, ∀ s : ℕ, s < N →
      x (m * ((N + G : ℕ) : ℤ) + ((G + s : ℕ) : ℤ)) = ZMod.dft.symm (XBlocks m) (s : ZMod N)) ∧
    (∀ m : ℤ, ∀ k : ZMod N,
      ZMod.stdAddChar ((G : ZMod N) * k) * firFreqResponse N G a k *
        ZMod.dft (yBlocks m) k = XBlocks m k) := by
  intro yBlocks x
  have hchar : ∀ k : ZMod N,
      ZMod.stdAddChar ((G : ZMod N) * k) * ZMod.stdAddChar (-((G : ZMod N) * k)) = 1 := by
    intro k
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hdemod : ∀ m : ℤ, ∀ k : ZMod N,
      ZMod.stdAddChar ((G : ZMod N) * k) * firFreqResponse N G a k *
        ZMod.dft (yBlocks m) k = XBlocks m k := by
    intro m k
    have hdft : ZMod.dft (yBlocks m) k =
        (ZMod.stdAddChar (-((G : ZMod N) * k)) / firFreqResponse N G a k) * XBlocks m k := by
      simp only [yBlocks, LinearEquiv.apply_symm_apply]
    rw [hdft]
    have hAk := hA k
    calc
      ZMod.stdAddChar ((G : ZMod N) * k) * firFreqResponse N G a k *
          ((ZMod.stdAddChar (-((G : ZMod N) * k)) / firFreqResponse N G a k) * XBlocks m k)
          = (ZMod.stdAddChar ((G : ZMod N) * k) * ZMod.stdAddChar (-((G : ZMod N) * k))) *
              (firFreqResponse N G a k / firFreqResponse N G a k) * XBlocks m k := by ring
      _ = 1 * 1 * XBlocks m k := by rw [hchar k, div_self hAk]
      _ = XBlocks m k := by ring
  refine ⟨fun t ↦ eq_2_4_firFilter_cpStream N G hGN a yBlocks t, ?_, hdemod⟩
  intro m s hs
  dsimp only [x]
  rw [guardStream_payload_offset N G a yBlocks m hs]
  have hdft_eq :
      ZMod.dft (ZMod.cyclicConv (padCoeff N G a)
        (ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m))) = XBlocks m := by
    ext k
    rw [pureIIR_subchannel_eq N G hGN a (yBlocks m) k, hdemod m k]
  calc
    ZMod.cyclicConv (padCoeff N G a)
        (ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m)) (s : ZMod N)
        = ZMod.dft.symm (ZMod.dft (ZMod.cyclicConv (padCoeff N G a)
            (ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m)))) (s : ZMod N) := by
          rw [LinearEquiv.symm_apply_apply]
    _ = ZMod.dft.symm (XBlocks m) (s : ZMod N) := by rw [hdft_eq]

/-! ### Causal IIR Recurrence Uniqueness and General Guard/CP Length $L \ge G$ -/

/-- Causal IIR uniqueness: when $a(0) \ne 0$, two discrete-time sequences $y_1, y_2$ satisfying
the same causal difference equation $\sum_{k=0}^G a(k) y_{t-k} = x_t$ for all $t \ge t_0$ and
agreeing on the $G$ initial samples $t_0 - G \le t < t_0$ coincide for all $t \ge t_0$. -/
theorem causal_iir_unique_solution (G : ℕ) (a : ℕ → ℂ) (ha0 : a 0 ≠ 0)
    (y₁ y₂ : ℤ → ℂ) (t₀ : ℤ)
    (hinit : ∀ j : ℕ, j < G → y₁ (t₀ - (G : ℤ) + (j : ℤ)) = y₂ (t₀ - (G : ℤ) + (j : ℤ)))
    (hrec : ∀ t : ℤ, t₀ ≤ t → firFilter G a y₁ t = firFilter G a y₂ t) :
    ∀ d : ℕ, y₁ (t₀ + (d : ℤ)) = y₂ (t₀ + (d : ℤ)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hstep := hrec (t₀ + (d : ℤ)) (by omega)
    rw [firFilter_apply, firFilter_apply, Finset.sum_range_succ', Finset.sum_range_succ'] at hstep
    simp only [Nat.cast_zero, sub_zero] at hstep
    have htail :
        (∑ k ∈ Finset.range G, a (k + 1) * y₁ (t₀ + (d : ℤ) - ((k + 1 : ℕ) : ℤ))) =
          ∑ k ∈ Finset.range G, a (k + 1) * y₂ (t₀ + (d : ℤ) - ((k + 1 : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkG : k < G := Finset.mem_range.mp hk
      congr 1
      by_cases hkd : k + 1 ≤ d
      · have hidx : t₀ + (d : ℤ) - ((k + 1 : ℕ) : ℤ) = t₀ + ((d - (k + 1) : ℕ) : ℤ) := by
          rw [Nat.cast_sub hkd]
          push_cast
          omega
        rw [hidx]
        exact ih (d - (k + 1)) (by omega)
      · have hidx :
            t₀ + (d : ℤ) - ((k + 1 : ℕ) : ℤ) =
              t₀ - (G : ℤ) + ((G + d - (k + 1) : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          omega
        rw [hidx]
        exact hinit (G + d - (k + 1)) (by omega)
    rw [htail] at hstep
    have hmul : a 0 * y₁ (t₀ + (d : ℤ)) = a 0 * y₂ (t₀ + (d : ℤ)) :=
      add_left_cancel hstep
    exact mul_left_cancel₀ ha0 hmul

/-- General guard/CP length $L \ge G$ (Remark in `sec2`, `paper.tex:245-247`): if $a(k) = 0$
for all $k > G$ and $G \le L < N$, then `firFilter G a (cpStream N L yBlocks)` coincides with
`guardStream N L a yBlocks` on $\mathbb{Z}$, and `firFreqResponse N L a = firFreqResponse N G a`. -/
theorem pureIIR_general_guard_length (N G L : ℕ) [NeZero N] (hGL : G ≤ L) (hLN : L < N)
    (a : ℕ → ℂ) (ha_tail : ∀ k : ℕ, G < k → a k = 0) :
    (∀ y : ℤ → ℂ, ∀ t : ℤ, firFilter G a y t = firFilter L a y t) ∧
    (∀ k : ZMod N, firFreqResponse N L a k = firFreqResponse N G a k) ∧
    (∀ yBlocks : ℤ → ZMod N → ℂ, ∀ t : ℤ,
      firFilter G a (cpStream N L yBlocks) t = guardStream N L a yBlocks t) := by
  have hfilter : ∀ y : ℤ → ℂ, ∀ t : ℤ, firFilter G a y t = firFilter L a y t := by
    intro y t
    rw [firFilter_apply, firFilter_apply]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hGL)) fun k hkL hkG ↦ ?_
    rw [Finset.mem_range] at hkL hkG
    rw [ha_tail k (by omega), zero_mul]
  have hfreq : ∀ k : ZMod N, firFreqResponse N L a k = firFreqResponse N G a k := by
    intro k
    rw [firFreqResponse_def, firFreqResponse_def]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hGL)) fun n hnL hnG ↦ ?_
    rw [Finset.mem_range] at hnL hnG
    rw [ha_tail n (by omega), zero_mul]
  refine ⟨hfilter, hfreq, fun yBlocks t ↦ ?_⟩
  rw [hfilter, eq_2_4_firFilter_cpStream N L hLN a yBlocks t]

end Papers.arxiv_2212_04817
