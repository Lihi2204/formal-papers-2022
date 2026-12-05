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

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.Fourier.ZMod

/-!
# Core Definitions for OFDM Transmission Over IIR Channels

This module defines the discrete-time signals, causal FIR filter convolutions, frequency-domain
transfer responses, guard-interval construction, and cyclic-prefix (CP) block framing for the
OFDM transmission scheme over pure and mixed IIR channels.

## Main declarations

- `Papers.arxiv_2212_04817.twiddleFactor`: the $N$-th root of unity $W_N = e^{-2\pi i / N}$.
- `Papers.arxiv_2212_04817.firTransferPoly`: the causal $z$-domain FIR polynomial
  $A(z) = \sum_{k=0}^G a(k) z^{-k}$.
- `Papers.arxiv_2212_04817.firFreqResponse`: the $N$-point frequency response
  $A_k = \sum_{n=0}^G a(n) W_N^{nk}$.
- `Papers.arxiv_2212_04817.padCoeff`: zero-padded length-$N$ impulse response vector on `ZMod N`.
- `Papers.arxiv_2212_04817.firFilter`: causal discrete-time FIR convolution
  $(a * y)_n = \sum_{k=0}^G a(k) y_{n-k}$ on `ℤ → ℂ`.
- `Papers.arxiv_2212_04817.guardInterval`: the length-$G$ guard interval $\bar{x}_n$
  (or $\bar{u}_n$) connecting two adjacent OFDM blocks.
- `Papers.arxiv_2212_04817.cpStream`: the multi-block signal $y_n$ with appended length-$G$ cyclic
  prefixes.
- `Papers.arxiv_2212_04817.guardStream`: the aligned multi-block signal $x_n$ (or $u_n$)
  interleaving length-$G$ guard intervals with length-$N$ payload blocks.

## Source correspondence

- Equations `(2.1)`–`(2.8)` and Figure 1 in `paper.tex` (`sec2`).
- Equations `(3.1)`–`(3.5)` and Figure 2 in `paper.tex` (`sec3`).

## Formalization notes

See `Papers/arxiv_2212_04817/Errata.lean` and `README.md#formalization-notes` for the
$G$-sample block-offset phase factor in Equations `(2.5)`, `(2.9)`, `(3.4)`, and `(3.6)`.
-/

public section

namespace Papers.arxiv_2212_04817

open Complex Finset
open scoped FourierTransform

/-- The primitive $N$-th root of unity $W_N = \exp(-2\pi i / N)$ used in the $N$-point DFT. -/
noncomputable def twiddleFactor (N : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))

/-- Definitional formula for `twiddleFactor`. -/
theorem twiddleFactor_def (N : ℕ) :
    twiddleFactor N = Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)) := by rfl

/-- Identification of integer powers of `twiddleFactor N` with `ZMod.stdAddChar`. -/
theorem twiddleFactor_zpow (N : ℕ) [NeZero N] (m : ℤ) :
    twiddleFactor N ^ m = ZMod.stdAddChar (-(m : ZMod N)) := by
  rw [twiddleFactor_def, ← Complex.exp_int_mul, ← Int.cast_neg, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Identification of natural powers of `twiddleFactor N` with `ZMod.stdAddChar`. -/
theorem twiddleFactor_pow (N : ℕ) [NeZero N] (m : ℕ) :
    twiddleFactor N ^ m = ZMod.stdAddChar (-(m : ZMod N)) := by
  simpa using twiddleFactor_zpow N (m : ℤ)

/-- The primitive $N$-th root of unity $W_N$ is nonzero. -/
@[simp]
theorem twiddleFactor_ne_zero (N : ℕ) :
    twiddleFactor N ≠ 0 :=
  Complex.exp_ne_zero _

/-- Every natural power of `twiddleFactor N` is nonzero. -/
theorem twiddleFactor_pow_ne_zero (N : ℕ) (m : ℕ) :
    twiddleFactor N ^ m ≠ 0 :=
  pow_ne_zero m (twiddleFactor_ne_zero N)

/-- The causal $z$-domain FIR polynomial $A(z) = \sum_{k=0}^G a(k) z^{-k}$. -/
noncomputable def firTransferPoly (G : ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (G + 1), a k * z ^ (-(k : ℤ))

/-- Definitional formula for `firTransferPoly`. -/
theorem firTransferPoly_def (G : ℕ) (a : ℕ → ℂ) (z : ℂ) :
    firTransferPoly G a z = ∑ k ∈ Finset.range (G + 1), a k * z ^ (-(k : ℤ)) := by rfl

/-- The $N$-point frequency response $A_k = \sum_{n=0}^G a(n) W_N^{n k}$ at subcarrier `k`. -/
noncomputable def firFreqResponse (N G : ℕ) (a : ℕ → ℂ) (k : ZMod N) : ℂ :=
  ∑ n ∈ Finset.range (G + 1), a n * twiddleFactor N ^ (n * k.val)

/-- Definitional formula for `firFreqResponse`. -/
theorem firFreqResponse_def (N G : ℕ) (a : ℕ → ℂ) (k : ZMod N) :
    firFreqResponse N G a k = ∑ n ∈ Finset.range (G + 1), a n * twiddleFactor N ^ (n * k.val) := by
  rfl

/-- Evaluation of the $z$-domain FIR polynomial $A(z)$ at $z = W_N^{-k}$ equals $A_k$. -/
theorem firFreqResponse_eq_firTransferPoly (N G : ℕ) (a : ℕ → ℂ) (k : ZMod N) :
    firFreqResponse N G a k = firTransferPoly G a (twiddleFactor N ^ (-(k.val : ℤ))) := by
  rw [firFreqResponse_def, firTransferPoly_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast
  ring

/-- Zero-padding of causal filter taps $a(0), \dots, a(G)$ to a length-$N$ signal on `ZMod N`. -/
def padCoeff (N G : ℕ) (a : ℕ → ℂ) (j : ZMod N) : ℂ :=
  if j.val ≤ G then a j.val else 0

/-- Definitional formula for `padCoeff`. -/
theorem padCoeff_def (N G : ℕ) (a : ℕ → ℂ) :
    padCoeff N G a = fun j : ZMod N ↦ if j.val ≤ G then a j.val else 0 := by rfl

/-- Pointwise evaluation of `padCoeff`. -/
@[simp]
theorem padCoeff_apply (N G : ℕ) (a : ℕ → ℂ) (j : ZMod N) :
    padCoeff N G a j = if j.val ≤ G then a j.val else 0 := by rfl

/-- The $N$-point DFT of `padCoeff N G a` equals `firFreqResponse N G a` when `G < N`. -/
theorem dft_padCoeff_eq_firFreqResponse (N G : ℕ) [NeZero N] (hGN : G < N)
    (a : ℕ → ℂ) (k : ZMod N) :
    ZMod.dft (padCoeff N G a) k = firFreqResponse N G a k := by
  rw [ZMod.dft_apply, firFreqResponse_def]
  have hterm : ∀ j : ZMod N,
      ZMod.stdAddChar (-(j * k)) • padCoeff N G a j =
        if j.val ≤ G then a j.val * twiddleFactor N ^ (j.val * k.val) else 0 := by
    intro j
    rw [smul_eq_mul, padCoeff_apply]
    split_ifs with hj
    · rw [mul_comm, twiddleFactor_pow]
      congr 2
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · exact mul_zero _
  simp_rw [hterm]
  have hsum :
      (∑ j : ZMod N, if j.val ≤ G then a j.val * twiddleFactor N ^ (j.val * k.val) else 0) =
      ∑ n ∈ Finset.range N, if n ≤ G then a n * twiddleFactor N ^ (n * k.val) else 0 := by
    cases N with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m =>
      exact Fin.sum_univ_eq_sum_range
        (fun n ↦ if n ≤ G then a n * twiddleFactor (m + 1) ^ (n * k.val) else 0) (m + 1)
  rw [hsum, ← Finset.sum_filter]
  have hfilt : (Finset.range N).filter (· ≤ G) = Finset.range (G + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]

/-- Causal discrete-time FIR filter convolution $(a * y)_n = \sum_{k=0}^G a(k) y_{n-k}$
for all integers $n \in \mathbb{Z}$. -/
def firFilter (G : ℕ) (a : ℕ → ℂ) (y : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ k ∈ Finset.range (G + 1), a k * y (n - (k : ℤ))

/-- Definitional formula for `firFilter`. -/
theorem firFilter_def (G : ℕ) (a : ℕ → ℂ) (y : ℤ → ℂ) :
    firFilter G a y = fun n ↦ ∑ k ∈ Finset.range (G + 1), a k * y (n - (k : ℤ)) := by rfl

/-- Pointwise evaluation of `firFilter`. -/
@[simp]
theorem firFilter_apply (G : ℕ) (a : ℕ → ℂ) (y : ℤ → ℂ) (n : ℤ) :
    firFilter G a y n = ∑ k ∈ Finset.range (G + 1), a k * y (n - (k : ℤ)) := by rfl

/-- The length-$G$ guard interval $\bar{x}_n$ (or $\bar{u}_n$) for $0 \le n \le G - 1$,
formed from the cyclic prefix of the preceding block `yPrev` and the leading samples of `yCurr`. -/
def guardInterval (N G : ℕ) (a : ℕ → ℂ) (yPrev yCurr : ZMod N → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), a k * yCurr ((n - k : ℕ) : ZMod N) +
    ∑ k ∈ Finset.Ioc n G, a k * yPrev ((n + G - k : ℕ) : ZMod N)

/-- Definitional formula for `guardInterval`. -/
theorem guardInterval_def (N G : ℕ) (a : ℕ → ℂ) (yPrev yCurr : ZMod N → ℂ) :
    guardInterval N G a yPrev yCurr = fun n ↦
      ∑ k ∈ Finset.range (n + 1), a k * yCurr ((n - k : ℕ) : ZMod N) +
        ∑ k ∈ Finset.Ioc n G, a k * yPrev ((n + G - k : ℕ) : ZMod N) := by rfl

/-- Pointwise evaluation of `guardInterval`. -/
@[simp]
theorem guardInterval_apply (N G : ℕ) (a : ℕ → ℂ) (yPrev yCurr : ZMod N → ℂ) (n : ℕ) :
    guardInterval N G a yPrev yCurr n =
      ∑ k ∈ Finset.range (n + 1), a k * yCurr ((n - k : ℕ) : ZMod N) +
        ∑ k ∈ Finset.Ioc n G, a k * yPrev ((n + G - k : ℕ) : ZMod N) := by rfl

/-- Multi-block discrete-time sequence $y_n$ formed by appending a length-$G$ cyclic prefix
$y_0^m, \dots, y_{G-1}^m$ after each length-$N$ block $y_0^m, \dots, y_{N-1}^m$. -/
def cpStream (N G : ℕ) (yBlocks : ℤ → ZMod N → ℂ) (t : ℤ) : ℂ :=
  let P : ℤ := ((N + G : ℕ) : ℤ)
  yBlocks (t / P) (((t % P).toNat : ℕ) : ZMod N)

/-- Definitional formula for `cpStream`. -/
theorem cpStream_def (N G : ℕ) (yBlocks : ℤ → ZMod N → ℂ) :
    cpStream N G yBlocks = fun t ↦
      let P : ℤ := ((N + G : ℕ) : ℤ)
      yBlocks (t / P) (((t % P).toNat : ℕ) : ZMod N) := by rfl

/-- Evaluation of `cpStream` at block index `m` and local offset `r < N + G`. -/
theorem cpStream_block_offset (N G : ℕ) (hNG : 0 < N + G)
    (yBlocks : ℤ → ZMod N → ℂ) (m : ℤ) {r : ℕ} (hr : r < N + G) :
    cpStream N G yBlocks (m * ((N + G : ℕ) : ℤ) + (r : ℤ)) = yBlocks m (r : ZMod N) := by
  have hP : (0 : ℤ) < ((N + G : ℕ) : ℤ) := Int.natCast_pos.mpr hNG
  have hr_nonneg : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
  have hr_lt : (r : ℤ) < ((N + G : ℕ) : ℤ) := Int.ofNat_lt.mpr hr
  have hdiv : (m * ((N + G : ℕ) : ℤ) + (r : ℤ)) / ((N + G : ℕ) : ℤ) = m := by
    rw [Int.mul_add_ediv_right _ _ (ne_of_gt hP), Int.ediv_eq_zero_of_lt hr_nonneg hr_lt, add_zero]
  have hmod : (m * ((N + G : ℕ) : ℤ) + (r : ℤ)) % ((N + G : ℕ) : ℤ) = (r : ℤ) := by
    rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt hr_nonneg hr_lt]
  rw [cpStream_def]
  dsimp only
  rw [hdiv, hmod, Int.toNat_natCast]

/-- Multi-block discrete-time sequence $x_n$ (or $u_n$) interleaving length-$G$ guard intervals
at offsets $0 \le r < G$ with length-$N$ payload blocks at offsets $G \le r < N + G$. -/
def guardStream (N G : ℕ) [NeZero N] (a : ℕ → ℂ) (yBlocks : ℤ → ZMod N → ℂ) (t : ℤ) : ℂ :=
  let P : ℤ := ((N + G : ℕ) : ℤ)
  let m : ℤ := t / P
  let r : ℕ := (t % P).toNat
  if r < G then
    guardInterval N G a (yBlocks (m - 1)) (yBlocks m) r
  else
    ZMod.cyclicConv (padCoeff N G a)
      (ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m)) ((r - G : ℕ) : ZMod N)

/-- Definitional formula for `guardStream`. -/
theorem guardStream_def (N G : ℕ) [NeZero N] (a : ℕ → ℂ) (yBlocks : ℤ → ZMod N → ℂ) :
    guardStream N G a yBlocks = fun t ↦
      let P : ℤ := ((N + G : ℕ) : ℤ)
      let m : ℤ := t / P
      let r : ℕ := (t % P).toNat
      if r < G then
        guardInterval N G a (yBlocks (m - 1)) (yBlocks m) r
      else
        ZMod.cyclicConv (padCoeff N G a)
          (ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m)) ((r - G : ℕ) : ZMod N) := by rfl

/-- Evaluation of `guardStream` inside the guard interval (`r < G`) of block `m`. -/
theorem guardStream_guard_offset (N G : ℕ) [NeZero N]
    (a : ℕ → ℂ) (yBlocks : ℤ → ZMod N → ℂ) (m : ℤ) {r : ℕ} (hr : r < G) :
    guardStream N G a yBlocks (m * ((N + G : ℕ) : ℤ) + (r : ℤ)) =
      guardInterval N G a (yBlocks (m - 1)) (yBlocks m) r := by
  have hNG : 0 < N + G := Nat.add_pos_left (NeZero.pos N) G
  have hP : (0 : ℤ) < ((N + G : ℕ) : ℤ) := Int.natCast_pos.mpr hNG
  have hr_nonneg : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
  have hr_lt : (r : ℤ) < ((N + G : ℕ) : ℤ) := Int.ofNat_lt.mpr (by omega)
  have hdiv : (m * ((N + G : ℕ) : ℤ) + (r : ℤ)) / ((N + G : ℕ) : ℤ) = m := by
    rw [Int.mul_add_ediv_right _ _ (ne_of_gt hP), Int.ediv_eq_zero_of_lt hr_nonneg hr_lt, add_zero]
  have hmod : (m * ((N + G : ℕ) : ℤ) + (r : ℤ)) % ((N + G : ℕ) : ℤ) = (r : ℤ) := by
    rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt hr_nonneg hr_lt]
  rw [guardStream_def]
  dsimp only
  rw [hdiv, hmod, Int.toNat_natCast]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

/-- Evaluation of `guardStream` inside the payload block (`G ≤ r < N + G`) of block `m`. -/
theorem guardStream_payload_offset (N G : ℕ) [NeZero N]
    (a : ℕ → ℂ) (yBlocks : ℤ → ZMod N → ℂ) (m : ℤ) {s : ℕ} (hs : s < N) :
    guardStream N G a yBlocks (m * ((N + G : ℕ) : ℤ) + ((G + s : ℕ) : ℤ)) =
      ZMod.cyclicConv (padCoeff N G a)
        (ZMod.cyclicTranslate (-(G : ZMod N)) (yBlocks m)) (s : ZMod N) := by
  have hNG : 0 < N + G := Nat.add_pos_left (NeZero.pos N) G
  have hP : (0 : ℤ) < ((N + G : ℕ) : ℤ) := Int.natCast_pos.mpr hNG
  have hr_nonneg : (0 : ℤ) ≤ ((G + s : ℕ) : ℤ) := Int.natCast_nonneg _
  have hr_lt : ((G + s : ℕ) : ℤ) < ((N + G : ℕ) : ℤ) := Int.ofNat_lt.mpr (by omega)
  have hdiv : (m * ((N + G : ℕ) : ℤ) + ((G + s : ℕ) : ℤ)) / ((N + G : ℕ) : ℤ) = m := by
    rw [Int.mul_add_ediv_right _ _ (ne_of_gt hP), Int.ediv_eq_zero_of_lt hr_nonneg hr_lt, add_zero]
  have hmod : (m * ((N + G : ℕ) : ℤ) + ((G + s : ℕ) : ℤ)) % ((N + G : ℕ) : ℤ) =
      ((G + s : ℕ) : ℤ) := by
    rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt hr_nonneg hr_lt]
  have hnotlt : ¬ (G + s < G) := by omega
  rw [guardStream_def]
  dsimp only
  rw [hdiv, hmod, Int.toNat_natCast, ite_eq_right_iff.mpr (fun h ↦ absurd h hnotlt),
    Nat.add_sub_cancel_left]

end Papers.arxiv_2212_04817
