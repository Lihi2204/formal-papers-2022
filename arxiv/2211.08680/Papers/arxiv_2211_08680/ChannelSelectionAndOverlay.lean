module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipnarayan Das, Asha Durafe, Vinod Patidar,
   "An Efficient Light-weight LSB steganography with Deep learning Steganalysis",
   arXiv:2211.08680, https://arxiv.org/abs/2211.08680, DOI:
   https://doi.org/10.1201/9781003218111-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Defs
public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Papers.arxiv_2211_08680.Defs
public import Papers.arxiv_2211_08680.EmbeddingExtraction
import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
import Cslib.Probability.PMF
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum-SD Channel Selection, Layer-2 Graphical Overlay, and Security Bounds

This module formalizes:
1. Empirical variance and standard-deviation bounds for the channel-wise embedding residual
   (Section 2; Section 2.1 step 9; Appendix 5), including optimality of `selectChannel` and
   Formalization Note 4 (Appendix 7's hardcoded Red-channel extraction failure when Blue or Green
   minimizes residual standard deviation).
2. Layer-2 graphical key overlay non-interference for both the single-overlay-channel design
   (Section 2 line 60; Section 3.3 line 166) and Appendix 6's dual-complement-channel overlay,
   along with noisy-block color diversity bounds and Formalization Note 5 (same-channel offset
   overflow corruption and Appendix 6's glyph-overlap bug with its disjoint repair).
3. Full end-to-end two-layer steganography round-trip soundness and a direct instantiation of
   both the Layer-1 Caesar cipher and the full two-layer steganographic protocol as
   `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, proving impossibility of perfect secrecy via
   Shannon's theorem (`EncScheme.perfectlySecret_keySpace_ge`).
-/

public section

namespace Papers.arxiv_2211_08680

open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy

/-! ### Empirical Variance and Residual Standard-Deviation Bounds -/

/-- Empirical variance is always nonnegative. -/
theorem empiricalVariance_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ empiricalVariance x := by
  rw [empiricalVariance_eq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

/-- Empirical standard deviation is always nonnegative. -/
theorem empiricalStdDev_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ empiricalStdDev x := by
  rw [empiricalStdDev_eq]
  exact Real.sqrt_nonneg _

/-- The empirical mean of a constant vector equals the constant when `0 < n`. -/
theorem empiricalMean_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    empiricalMean (fun _ : Fin n ↦ c) = c := by
  rw [empiricalMean_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  exact mul_div_cancel_left₀ c hn'

/-- The empirical variance of a constant vector is zero. -/
theorem empiricalVariance_const {n : ℕ} (c : ℝ) :
    empiricalVariance (fun _ : Fin n ↦ c) = 0 := by
  by_cases hn : n = 0
  · subst hn
    rw [empiricalVariance_eq]
    simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    rw [empiricalVariance_eq, empiricalMean_const hpos c]
    simp

/-- The empirical standard deviation of a constant vector is zero. -/
theorem empiricalStdDev_const {n : ℕ} (c : ℝ) :
    empiricalStdDev (fun _ : Fin n ↦ c) = 0 := by
  rw [empiricalStdDev_eq, empiricalVariance_const, Real.sqrt_zero]

/-- On a nonempty domain `0 < n`, empirical variance vanishes if and only if the vector is
constant. -/
theorem empiricalVariance_eq_zero_iff_const {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    empiricalVariance x = 0 ↔ ∀ i j : Fin n, x i = x j := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  constructor
  · intro hv i j
    rw [empiricalVariance_eq, div_eq_zero_iff] at hv
    have hsum : ∑ k : Fin n, (x k - empiricalMean x) ^ 2 = 0 := hv.resolve_right hn'
    have hall :=
      (Finset.sum_sq_eq_zero_iff (s := Finset.univ) (f := fun k : Fin n ↦ x k - empiricalMean x)).mp
        hsum
    have hi : x i - empiricalMean x = 0 := hall i (Finset.mem_univ i)
    have hj : x j - empiricalMean x = 0 := hall j (Finset.mem_univ j)
    linarith
  · intro hconst
    let i₀ : Fin n := ⟨0, hn⟩
    have hx : x = fun _ : Fin n ↦ x i₀ := funext fun i ↦ hconst i i₀
    rw [hx]
    exact empiricalVariance_const (x i₀)

/-- Parallel-axis identity: `∑ (x i - μ)² = ∑ x i² - n · μ²`. -/
theorem sum_sq_sub_empiricalMean {n : ℕ} (x : Fin n → ℝ) :
    ∑ i : Fin n, (x i - empiricalMean x) ^ 2 =
      (∑ i : Fin n, x i ^ 2) - (n : ℝ) * empiricalMean x ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    simp [empiricalMean_eq]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsum : ∑ i : Fin n, x i = (n : ℝ) * empiricalMean x := by
      rw [empiricalMean_eq, mul_div_cancel₀ _ hn']
    have hexp :
        ∑ i : Fin n, (x i - empiricalMean x) ^ 2 =
          (∑ i : Fin n, x i ^ 2) - 2 * empiricalMean x * (∑ i : Fin n, x i) +
            (n : ℝ) * empiricalMean x ^ 2 := by
      calc
        ∑ i : Fin n, (x i - empiricalMean x) ^ 2
            = ∑ i : Fin n, (x i ^ 2 - 2 * empiricalMean x * x i + empiricalMean x ^ 2) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                ring
        _ = (∑ i : Fin n, x i ^ 2) - (∑ i : Fin n, 2 * empiricalMean x * x i) +
              (∑ _i : Fin n, empiricalMean x ^ 2) := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ i : Fin n, x i ^ 2) - 2 * empiricalMean x * (∑ i : Fin n, x i) +
              (n : ℝ) * empiricalMean x ^ 2 := by
                rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
    rw [hexp, hsum]
    ring

/-- Empirical variance is bounded above by the empirical second moment `(∑ xᵢ²) / n`. -/
theorem empiricalVariance_le_mean_sq {n : ℕ} (x : Fin n → ℝ) :
    empiricalVariance x ≤ (∑ i : Fin n, x i ^ 2) / (n : ℝ) := by
  rw [empiricalVariance_eq, sum_sq_sub_empiricalMean]
  have hsub : (∑ i : Fin n, x i ^ 2) - (n : ℝ) * empiricalMean x ^ 2 ≤ ∑ i : Fin n, x i ^ 2 := by
    have hnn : 0 ≤ (n : ℝ) * empiricalMean x ^ 2 := by positivity
    linarith
  exact div_le_div_of_nonneg_right hsub (Nat.cast_nonneg n)

/-- Every entry of the Layer-1 channel residual satisfies `|Δᵢ| ≤ 9`. -/
theorem channelResidual_abs_le_nine {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel) (i : Fin (rows * cols)) :
    |channelResidual img digits ch i| ≤ 9 := by
  rw [channelResidual_apply]
  by_cases hi : i.val < digits.length
  · rw [embedChannelNat_apply_of_lt _ digits i hi]
    have hZ := embedDigitNat_abs_diff_le_nine (img.serializeChannelFn ch i).val digits[i.val]
    rw [abs_le] at hZ ⊢
    have h1 : (-9 : ℝ) ≤ ((embedDigitNat (img.serializeChannelFn ch i).val digits[i.val] : ℤ) : ℝ) -
        (((img.serializeChannelFn ch i).val : ℤ) : ℝ) := by exact_mod_cast hZ.1
    have h2 : ((embedDigitNat (img.serializeChannelFn ch i).val digits[i.val] : ℤ) : ℝ) -
        (((img.serializeChannelFn ch i).val : ℤ) : ℝ) ≤ (9 : ℝ) := by exact_mod_cast hZ.2
    push_cast at h1 h2
    constructor <;> linarith
  · have hge : digits.length ≤ i.val := by omega
    rw [embedChannelNat_apply_of_ge _ digits i hge, sub_self, abs_zero]
    norm_num

/-- Every suffix pixel beyond `digits.length` has zero embedding residual. -/
theorem channelResidual_eq_zero_of_ge {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel) (i : Fin (rows * cols))
    (hi : digits.length ≤ i.val) :
    channelResidual img digits ch i = 0 := by
  rw [channelResidual_apply, embedChannelNat_apply_of_ge _ digits i hi, sub_self]

/-- The empirical variance of the Layer-1 embedding residual on any channel is bounded above by
`81 * min(|digits|, rows * cols) / (rows * cols)`. -/
theorem channelResidual_variance_le_payload_ratio {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel) :
    empiricalVariance (channelResidual img digits ch) ≤
      81 * ((min digits.length (rows * cols) : ℕ) : ℝ) / ((rows * cols : ℕ) : ℝ) := by
  have h1 := empiricalVariance_le_mean_sq (channelResidual img digits ch)
  refine h1.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  let active : Finset (Fin (rows * cols)) :=
    Finset.univ.filter (fun i : Fin (rows * cols) ↦ i.val < digits.length)
  have hsum_eq :
      ∑ i : Fin (rows * cols), channelResidual img digits ch i ^ 2 =
        ∑ i ∈ active, channelResidual img digits ch i ^ 2 := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun i : Fin (rows * cols) ↦ i.val < digits.length) Finset.univ)]
    intro i _ hnot
    have hge : digits.length ≤ i.val := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    rw [channelResidual_eq_zero_of_ge img digits ch i hge, zero_pow (by decide)]
  have hsum_le :
      ∑ i ∈ active, channelResidual img digits ch i ^ 2 ≤ (active.card : ℝ) * 81 := by
    calc
      ∑ i ∈ active, channelResidual img digits ch i ^ 2
          ≤ ∑ _i ∈ active, (81 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have habs := channelResidual_abs_le_nine img digits ch i
              have hsq : channelResidual img digits ch i ^ 2 =
                  |channelResidual img digits ch i| ^ 2 := (sq_abs _).symm
              rw [hsq]
              nlinarith [abs_nonneg (channelResidual img digits ch i)]
      _ = (active.card : ℝ) * 81 := by
              rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : active.card = min digits.length (rows * cols) := by
    have hbij :
        active.card = (Finset.range (min digits.length (rows * cols))).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr (lt_min hi i.isLt)
      · intro i₁ _ i₂ _ hval
        exact Fin.ext hval
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨k, lt_of_lt_of_le hk (Nat.min_le_right _ _)⟩, ?_, rfl⟩
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_lt_of_le hk (Nat.min_le_left _ _)
    rw [hbij, Finset.card_range]
  rw [hsum_eq]
  calc
    ∑ i ∈ active, channelResidual img digits ch i ^ 2
        ≤ (active.card : ℝ) * 81 := hsum_le
    _ = 81 * ((min digits.length (rows * cols) : ℕ) : ℝ) := by
        rw [hcard, mul_comm]

/-- Uniform variance bound: `empiricalVariance (channelResidual img digits ch) ≤ 81`. -/
theorem channelResidual_variance_le_81 {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel) :
    empiricalVariance (channelResidual img digits ch) ≤ 81 := by
  by_cases hrc : rows * cols = 0
  · rw [empiricalVariance_eq, Nat.cast_eq_zero.mpr hrc, div_zero]
    norm_num
  · have hpos : (0 : ℝ) < ((rows * cols : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrc)
    have hle := channelResidual_variance_le_payload_ratio img digits ch
    have hmin : ((min digits.length (rows * cols) : ℕ) : ℝ) ≤ ((rows * cols : ℕ) : ℝ) := by
      exact_mod_cast Nat.min_le_right digits.length (rows * cols)
    have h81 :
        81 * ((min digits.length (rows * cols) : ℕ) : ℝ) / ((rows * cols : ℕ) : ℝ) ≤ 81 := by
      rw [div_le_iff₀ hpos]
      linarith
    exact hle.trans h81

/-- Uniform standard-deviation bound: `channelResidualStdDev img digits ch ≤ 9`. -/
theorem channelResidual_stdDev_le_9 {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel) :
    channelResidualStdDev img digits ch ≤ 9 := by
  rw [channelResidualStdDev_eq, empiricalStdDev_eq]
  calc
    Real.sqrt (empiricalVariance (channelResidual img digits ch))
        ≤ Real.sqrt 81 := Real.sqrt_le_sqrt (channelResidual_variance_le_81 img digits ch)
    _ = 9 := by
        rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### Minimum-SD Channel Selection Optimality and Appendix 7 Analysis -/

/-- `selectChannel` attains the minimum residual standard deviation across all three color
channels (Section 2 line 58; Section 2.1 step 9; Appendix 5). -/
theorem selectChannel_minimal_stdDev {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (c : Channel) :
    channelResidualStdDev img digits (selectChannel img digits) ≤
      channelResidualStdDev img digits c := by
  rw [selectChannel_eq]
  split_ifs with h1 h2
  · cases c
    · exact le_rfl
    · exact h1.1
    · exact h1.2
  · cases c
    · by_contra hlt
      push Not at hlt
      exact h1 ⟨le_of_lt hlt, le_trans (le_of_lt hlt) h2⟩
    · exact le_rfl
    · exact h2
  · cases c
    · by_contra hlt
      push Not at hlt
      have hrg : channelResidualStdDev img digits .red <
          channelResidualStdDev img digits .green := lt_of_not_ge h2
      exact h1 ⟨le_of_lt (lt_trans hlt hrg), le_of_lt hlt⟩
    · exact le_of_lt (lt_of_not_ge h2)
    · exact le_rfl

/-- Minimizing residual standard deviation is equivalent to minimizing residual variance across
all three channels. -/
theorem selectChannel_minimal_variance {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (c : Channel) :
    empiricalVariance (channelResidual img digits (selectChannel img digits)) ≤
      empiricalVariance (channelResidual img digits c) := by
  have hsd := selectChannel_minimal_stdDev img digits c
  rw [channelResidualStdDev_eq, channelResidualStdDev_eq,
    empiricalStdDev_eq, empiricalStdDev_eq] at hsd
  have hnn1 := empiricalVariance_nonneg (channelResidual img digits (selectChannel img digits))
  have hnn2 := empiricalVariance_nonneg (channelResidual img digits c)
  have hsqrt1 :=
    Real.sqrt_nonneg (empiricalVariance (channelResidual img digits (selectChannel img digits)))
  have hsq :
      Real.sqrt (empiricalVariance (channelResidual img digits (selectChannel img digits))) ^ 2 ≤
        Real.sqrt (empiricalVariance (channelResidual img digits c)) ^ 2 := by
    nlinarith
  rwa [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2] at hsq

/-- If every embedded index of channel `ch` already matches the target secret digit, then its
residual is identically zero and its residual standard deviation is `0`. -/
theorem channelResidualStdDev_eq_zero_of_matching {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel)
    (hmatch : ∀ (i : Fin (rows * cols)) (hi : i.val < digits.length),
      extractDigit (img.serializeChannelFn ch i).val = digits[i.val]) :
    channelResidualStdDev img digits ch = 0 := by
  have hres : channelResidual img digits ch = fun _ ↦ (0 : ℝ) := by
    funext i
    rw [channelResidual_apply]
    by_cases hi : i.val < digits.length
    · rw [embedChannelNat_apply_of_lt _ digits i hi, ← hmatch i hi, embedDigitNat_self, sub_self]
    · rw [embedChannelNat_apply_of_ge _ digits i (by omega), sub_self]
  rw [channelResidualStdDev_eq, hres]
  exact empiricalStdDev_const 0

/-- Formalization Note 4 (Appendix 7 hardcoded Red-channel extraction failure, `paper.md` line 664):
there exists a concrete `1 × 3` cover image, ASCII letter key `'A'`, and secret character `'a'`
(`97`) for which `selectChannel` chooses `Channel.blue` (residual SD `0`, strictly smaller than
`Channel.red` and `Channel.green`), embedding into the selected channel succeeds with zero
overflow and recovers `[97]` from `Channel.blue`, whereas Appendix 7's hardcoded Red-channel
extraction (`zip(*[iter(red1)]*3)`) outputs `[835] ≠ [97]`. -/
theorem appendix7_hardcoded_red_fails_when_other_selected :
    ∃ (img : RGBImage 1 3) (k : ASCIIKey) (msg : List Byte)
      (hno : ChannelNoOverflow
        (img.serializeChannelFn (selectChannel img (encodeSecretDigits k msg)))
        (encodeSecretDigits k msg)),
      selectChannel img (encodeSecretDigits k msg) = .blue ∧
      let cStar := selectChannel img (encodeSecretDigits k msg)
      let stego := img.setChannelFromFn cStar
        (embedChannelSafe (img.serializeChannelFn cStar) (encodeSecretDigits k msg) hno)
      extractChannelMessage (stego.serializeChannelFn cStar) msg.length k = msg.map (·.val) ∧
      extractChannelMessage (stego.serializeChannelFn .red) msg.length k ≠ msg.map (·.val) := by
  let keyA : ASCIIKey := { code := ⟨65, by decide⟩, isLetter := Or.inl ⟨by decide, by decide⟩ }
  let msg : List Byte := [⟨97, by decide⟩]
  let digits : List (Fin 10) := encodeSecretDigits keyA msg
  let bluePix : Fin 3 → Byte := ![⟨101, by decide⟩, ⟨106, by decide⟩, ⟨102, by decide⟩]
  let greenPix : Fin 3 → Byte := ![⟨100, by decide⟩, ⟨100, by decide⟩, ⟨100, by decide⟩]
  let redPix : Fin 3 → Byte := ![⟨109, by decide⟩, ⟨100, by decide⟩, ⟨100, by decide⟩]
  let img : RGBImage 1 3 :=
    { pixel := fun _ c ch ↦
        match ch with
        | .blue => bluePix c
        | .green => greenPix c
        | .red => redPix c }
  have hdigits_val : digits = [⟨1, by decide⟩, ⟨6, by decide⟩, ⟨2, by decide⟩] := by
    simp only [digits, keyA, msg, encodeSecretDigits_eq, caesarEncryptList_eq,
      caesarEncryptCode_eq, List.map_cons, List.map_nil, encodeDec3List_cons,
      encodeDec3List_nil, List.cons.injEq, and_true]
    refine ⟨Fin.ext (by simp), Fin.ext (by simp), Fin.ext (by simp)⟩
  have hf0 : (⟨0, by decide⟩ : Fin (1 * 3)) = finProdFinEquiv (0, 0) := by decide
  have hf1 : (⟨1, by decide⟩ : Fin (1 * 3)) = finProdFinEquiv (0, 1) := by decide
  have hf2 : (⟨2, by decide⟩ : Fin (1 * 3)) = finProdFinEquiv (0, 2) := by decide
  have hblue0 : img.serializeChannelFn .blue ⟨0, by decide⟩ = ⟨101, by decide⟩ := by
    rw [hf0, img.serializeChannelFn_finProdFinEquiv]; rfl
  have hblue1 : img.serializeChannelFn .blue ⟨1, by decide⟩ = ⟨106, by decide⟩ := by
    rw [hf1, img.serializeChannelFn_finProdFinEquiv]; rfl
  have hblue2 : img.serializeChannelFn .blue ⟨2, by decide⟩ = ⟨102, by decide⟩ := by
    rw [hf2, img.serializeChannelFn_finProdFinEquiv]; rfl
  have hblue_sd : channelResidualStdDev img digits .blue = 0 := by
    refine channelResidualStdDev_eq_zero_of_matching img digits .blue ?_
    intro i hi
    have hget :
        digits[i.val] =
          ([⟨1, by decide⟩, ⟨6, by decide⟩, ⟨2, by decide⟩] : List (Fin 10))[i.val]'(by
            simp only [hdigits_val] at hi
            exact hi) := by
      simp [hdigits_val]
    rw [hget]
    fin_cases i
    · rw [hblue0]; ext; simp
    · rw [hblue1]; ext; simp
    · rw [hblue2]; ext; simp
  have hsel : selectChannel img digits = .blue := by
    rw [selectChannel_eq, hblue_sd]
    have hg : 0 ≤ channelResidualStdDev img digits .green := by
      rw [channelResidualStdDev_eq]
      exact empiricalStdDev_nonneg _
    have hr : 0 ≤ channelResidualStdDev img digits .red := by
      rw [channelResidualStdDev_eq]
      exact empiricalStdDev_nonneg _
    simp [hg, hr]
  have hno : ChannelNoOverflow (img.serializeChannelFn (selectChannel img digits)) digits := by
    refine channelNoOverflow_of_all_le_249 _ _ fun i _ ↦ ?_
    rw [hsel]
    fin_cases i
    · rw [hblue0]; decide
    · rw [hblue1]; decide
    · rw [hblue2]; decide
  refine ⟨img, keyA, msg, hno, hsel, ?_, ?_⟩
  · rw [RGBImage.serializeChannelFn_setChannelFromFn_self]
    exact extractChannelMessage_embedChannelSafe _ keyA msg (by decide) hno
  · have hred_ne : (Channel.red : Channel) ≠ selectChannel img digits := by
      rw [hsel]
      decide
    rw [RGBImage.serializeChannelFn_setChannelFromFn_ne img hred_ne]
    have hred_list : List.ofFn (img.serializeChannelFn .red) =
        [⟨109, by decide⟩, ⟨100, by decide⟩, ⟨100, by decide⟩] := by
      have h0 : img.serializeChannelFn .red ⟨0, by decide⟩ = ⟨109, by decide⟩ := by
        rw [hf0, img.serializeChannelFn_finProdFinEquiv]; rfl
      have h1 : img.serializeChannelFn .red ⟨1, by decide⟩ = ⟨100, by decide⟩ := by
        rw [hf1, img.serializeChannelFn_finProdFinEquiv]; rfl
      have h2 : img.serializeChannelFn .red ⟨2, by decide⟩ = ⟨100, by decide⟩ := by
        rw [hf2, img.serializeChannelFn_finProdFinEquiv]; rfl
      apply List.ext_getElem (by simp)
      intro idx h1' h2'
      simp only [List.getElem_ofFn]
      match idx with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | _ + 3 => simp at h2'
    rw [extractChannelMessage_eq, extractChannelDigits_eq, hred_list]
    simp only [msg, keyA, List.length_singleton, Nat.mul_one, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, decodeDec3List_cons_triple, decodeDec3List_nil,
      caesarDecryptList_eq, caesarDecryptCode_eq, Dec3.toNat_mk, val_extractDigit]
    decide

/-! ### Layer-2 Graphical Key Overlay Non-Interference and Subtlety Analysis -/

/-- Single-channel graphical overlay leaves every channel `ch ≠ overlayCh` byte-for-byte
identical (Section 2 line 60; Section 2.1 line 91). -/
theorem overlayMaskSingle_preserves_channel {rows cols : ℕ} (img : RGBImage rows cols)
    {overlayCh ch : Channel} (hne : ch ≠ overlayCh)
    (mask : Fin rows → Fin cols → Bool) (offset : ℕ) :
    (overlayMaskSingle img overlayCh mask offset).serializeChannelFn ch =
      img.serializeChannelFn ch := by
  funext idx
  rcases finProdFinEquiv.surjective idx with ⟨⟨r, c⟩, rfl⟩
  rw [RGBImage.serializeChannelFn_finProdFinEquiv, RGBImage.serializeChannelFn_finProdFinEquiv]
  exact overlayMaskSingle_pixel_ne img hne mask offset r c

/-- Section 3.3 (`paper.md` line 166): when Layer-1 embeds into `embedCh` and Layer-2 overlays
a distinct channel `overlayCh ≠ embedCh`, there is a unique third channel `untouchedCh` that
remains completely identical to the original cover image. -/
theorem overlayMaskSingle_preserves_third_channel {rows cols : ℕ} (img : RGBImage rows cols)
    {embedCh overlayCh : Channel} (hne : overlayCh ≠ embedCh)
    (vals : Fin (rows * cols) → Byte) (mask : Fin rows → Fin cols → Bool) (offset : ℕ) :
    ∃ untouchedCh : Channel,
      untouchedCh ≠ embedCh ∧ untouchedCh ≠ overlayCh ∧
      ((overlayMaskSingle (img.setChannelFromFn embedCh vals) overlayCh mask
          offset).serializeChannelFn untouchedCh = img.serializeChannelFn untouchedCh) := by
  have hex : ∃ u : Channel, u ≠ embedCh ∧ u ≠ overlayCh := by
    cases embedCh <;> cases overlayCh
    · exact absurd rfl hne
    · exact ⟨.red, by decide, by decide⟩
    · exact ⟨.green, by decide, by decide⟩
    · exact ⟨.red, by decide, by decide⟩
    · exact absurd rfl hne
    · exact ⟨.blue, by decide, by decide⟩
    · exact ⟨.green, by decide, by decide⟩
    · exact ⟨.blue, by decide, by decide⟩
    · exact absurd rfl hne
  rcases hex with ⟨u, hu1, hu2⟩
  refine ⟨u, hu1, hu2, ?_⟩
  rw [overlayMaskSingle_preserves_channel _ hu2,
    RGBImage.serializeChannelFn_setChannelFromFn_ne img hu1]

/-- Appendix 6 dual-complement-channel graphical overlay leaves the text-bearing channel
`selectedCh` byte-for-byte identical (`paper.md` lines 632–640). -/
theorem overlayMaskDual_preserves_selected {rows cols : ℕ} (img : RGBImage rows cols)
    (selectedCh : Channel) (mask : Fin rows → Fin cols → Bool) (offset : ℕ) :
    (overlayMaskDual img selectedCh mask offset).serializeChannelFn selectedCh =
      img.serializeChannelFn selectedCh := by
  funext idx
  rcases finProdFinEquiv.surjective idx with ⟨⟨r, c⟩, rfl⟩
  rw [RGBImage.serializeChannelFn_finProdFinEquiv, RGBImage.serializeChannelFn_finProdFinEquiv]
  exact overlayMaskDual_pixel_selected img selectedCh mask offset r c

/-- Formalization Note 5a (same-channel overlay subtlety): adding an offset divisible by `10`
(such as `+10` in Section 2 or `+30` in Appendix 6) to a pixel *without* 8-bit overflow leaves
its decimal last digit invariant. -/
theorem same_channel_offset_multiple_of_ten_preserves_digit (p : Byte) (offset : ℕ)
    (hno : p.val + offset < 256) (hdiv : 10 ∣ offset) :
    extractDigit (addOffsetWrap p offset).val = extractDigit p.val := by
  ext
  rw [val_extractDigit, val_extractDigit, val_addOffsetWrap, Nat.mod_eq_of_lt hno]
  rcases hdiv with ⟨k, rfl⟩
  omega

/-- Formalization Note 5a (same-channel overlay wrap corruption): with Appendix 6's offset `30`,
an 8-bit pixel at `230` wraps modulo `256` to `4`, corrupting its last decimal digit from `0`
to `4`. -/
theorem same_channel_offset_30_overflow_corrupts :
    let p : Byte := ⟨230, by decide⟩
    (addOffsetWrap p 30).val = 4 ∧
      extractDigit (addOffsetWrap p 30).val ≠ extractDigit p.val := by
  dsimp only
  refine ⟨by rw [val_addOffsetWrap]; norm_num, ?_⟩
  intro h
  have hv := congrArg Fin.val h
  rw [val_extractDigit, val_extractDigit, val_addOffsetWrap] at hv
  norm_num at hv

/-- Formalization Note 5a (non-multiple-of-10 offset corruption): any overlay offset not divisible
by `10` corrupts the decimal last digit immediately even without 8-bit overflow. -/
theorem same_channel_offset_not_div_ten_corrupts (p : Byte) (offset : ℕ)
    (hno : p.val + offset < 256) (hndiv : offset % 10 ≠ 0) :
    extractDigit (addOffsetWrap p offset).val ≠ extractDigit p.val := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_extractDigit, val_extractDigit, val_addOffsetWrap, Nat.mod_eq_of_lt hno] at hv
  omega

/-- Formalization Note 5b (Appendix 6 glyph horizontal overlap, `paper.md` lines 630–633):
incrementing `diff += maxv - minv` *before* placing glyph `k` causes consecutive glyphs of
widths `[10, 4]` to overlap (`glyph 0` spans `[50, 60]` while `glyph 1` starts at `54 < 60`). -/
theorem appendix6_glyph_overlap_counterexample :
    app6GlyphStart [10, 4] 0 = 50 ∧
      app6GlyphStart [10, 4] 1 = 54 ∧
      app6GlyphStart [10, 4] 1 < app6GlyphStart [10, 4] 0 + 10 := by
  simp only [app6GlyphStart_eq]
  norm_num

/-- Formalization Note 5b (repaired disjoint glyph placement): incrementing `diff` *after*
drawing each glyph with a 1-pixel gap guarantees strict horizontal separation between every
pair of consecutive glyphs. -/
theorem repairedGlyphStart_disjoint (widths : List ℕ) (k : ℕ) (hk : k < widths.length) :
    repairedGlyphStart widths k + widths[k] < repairedGlyphStart widths (k + 1) := by
  rw [repairedGlyphStart_eq, repairedGlyphStart_eq, List.take_succ_eq_append_getElem hk,
    List.sum_append, List.sum_singleton]
  omega

/-! ### Noisy-Region Color Diversity Bounds (Section 2 line 60) -/

/-- Any nonempty pixel block contains at least `1` distinct RGB color. -/
theorem blockColorCount_pos_of_nonempty {rows cols : ℕ} (img : RGBImage rows cols)
    {block : Finset (Fin rows × Fin cols)} (hne : block.Nonempty) :
    0 < blockColorCount img block := by
  rw [blockColorCount_eq]
  exact Finset.card_pos.mpr (hne.image _)

/-- The number of distinct colors in a block cannot exceed the number of pixels in the block. -/
theorem blockColorCount_le_card {rows cols : ℕ} (img : RGBImage rows cols)
    (block : Finset (Fin rows × Fin cols)) :
    blockColorCount img block ≤ block.card := by
  rw [blockColorCount_eq]
  exact Finset.card_image_le

/-- Over any nonempty finite set of candidate blocks, there exists a noisiest block achieving the
maximum distinct color count (Section 2 line 60). -/
theorem exists_noisiest_block {rows cols : ℕ} (img : RGBImage rows cols)
    {blocks : Finset (Finset (Fin rows × Fin cols))} (hne : blocks.Nonempty) :
    ∃ b ∈ blocks, ∀ b' ∈ blocks, blockColorCount img b' ≤ blockColorCount img b :=
  Finset.exists_max_image blocks (blockColorCount img) hne

/-! ### Full Two-Layer Steganography Protocol and `Cslib` Perfect-Secrecy Analysis -/

/-- Complete two-layer embedding with single-channel graphical key overlay
(Sections 2, 2.1, 3.3). Returns the stego image and the selected secret-bearing channel. -/
noncomputable def embedTwoLayerSingle {rows cols : ℕ} (img : RGBImage rows cols)
    (k : ASCIIKey) (msg : List Byte)
    (hno : ChannelNoOverflow
      (img.serializeChannelFn (selectChannel img (encodeSecretDigits k msg)))
      (encodeSecretDigits k msg))
    (overlayCh : Channel) (mask : Fin rows → Fin cols → Bool) (offset : ℕ) :
    RGBImage rows cols × Channel :=
  let digits := encodeSecretDigits k msg
  let cStar := selectChannel img digits
  let layer1 :=
    img.setChannelFromFn cStar (embedChannelSafe (img.serializeChannelFn cStar) digits hno)
  (overlayMaskSingle layer1 overlayCh mask offset, cStar)

/-- Complete two-layer embedding with Appendix 6 dual-complement-channel graphical key overlay.
Returns the stego image and the selected secret-bearing channel. -/
noncomputable def embedTwoLayerDual {rows cols : ℕ} (img : RGBImage rows cols)
    (k : ASCIIKey) (msg : List Byte)
    (hno : ChannelNoOverflow
      (img.serializeChannelFn (selectChannel img (encodeSecretDigits k msg)))
      (encodeSecretDigits k msg))
    (mask : Fin rows → Fin cols → Bool) (offset : ℕ) :
    RGBImage rows cols × Channel :=
  let digits := encodeSecretDigits k msg
  let cStar := selectChannel img digits
  let layer1 :=
    img.setChannelFromFn cStar (embedChannelSafe (img.serializeChannelFn cStar) digits hno)
  (overlayMaskDual layer1 cStar mask offset, cStar)

/-- End-to-end correctness of the two-layer steganography protocol with single-channel overlay
(Sections 2.1, 2.2, 3.3): whenever `3 * msg.length ≤ rows * cols`, `ChannelNoOverflow` holds on
the selected channel, and `overlayCh ≠ c*`, extraction recovers `msg` identically. -/
theorem twoLayerStego_roundtrip_singleOverlay {rows cols : ℕ} (img : RGBImage rows cols)
    (k : ASCIIKey) (msg : List Byte)
    (hfit : 3 * msg.length ≤ rows * cols)
    (hno : ChannelNoOverflow
      (img.serializeChannelFn (selectChannel img (encodeSecretDigits k msg)))
      (encodeSecretDigits k msg))
    (overlayCh : Channel)
    (hne : selectChannel img (encodeSecretDigits k msg) ≠ overlayCh)
    (mask : Fin rows → Fin cols → Bool) (offset : ℕ) :
    let res := embedTwoLayerSingle img k msg hno overlayCh mask offset
    extractChannelMessage (res.1.serializeChannelFn res.2) msg.length k = msg.map (·.val) := by
  dsimp only [embedTwoLayerSingle]
  rw [overlayMaskSingle_preserves_channel _ hne, RGBImage.serializeChannelFn_setChannelFromFn_self]
  exact extractChannelMessage_embedChannelSafe _ k msg hfit hno

/-- End-to-end correctness of the two-layer steganography protocol with Appendix 6 dual-channel
overlay (Sections 2.1, 2.2; Appendices 4–7). -/
theorem twoLayerStego_roundtrip_dualOverlay {rows cols : ℕ} (img : RGBImage rows cols)
    (k : ASCIIKey) (msg : List Byte)
    (hfit : 3 * msg.length ≤ rows * cols)
    (hno : ChannelNoOverflow
      (img.serializeChannelFn (selectChannel img (encodeSecretDigits k msg)))
      (encodeSecretDigits k msg))
    (mask : Fin rows → Fin cols → Bool) (offset : ℕ) :
    let res := embedTwoLayerDual img k msg hno mask offset
    extractChannelMessage (res.1.serializeChannelFn res.2) msg.length k = msg.map (·.val) := by
  dsimp only [embedTwoLayerDual]
  rw [overlayMaskDual_preserves_selected, RGBImage.serializeChannelFn_setChannelFromFn_self]
  exact extractChannelMessage_embedChannelSafe _ k msg hfit hno

/-- Lift a 7-bit ASCII code (`Fin 128`) into a `Cslib.Crypto.Byte`. -/
def ascii7ToByte (c : Fin 128) : Byte :=
  ⟨c.val, by omega⟩

/-- Value of `ascii7ToByte c` equals `c.val`. -/
@[simp] theorem val_ascii7ToByte (c : Fin 128) : (ascii7ToByte c).val = c.val := by rfl

/-- The paper's Layer-1 Caesar shift cipher on `L`-character 7-bit ASCII messages and uniform
single-letter keys `ASCIIKey`, instantiated as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`
via `EncScheme.ofPure`. -/
noncomputable def caesarEncScheme (L : ℕ) :
    EncScheme (Fin L → Fin 128) ASCIIKey (Fin L → ℕ) :=
  EncScheme.ofPure
    (Cslib.Probability.PMF.uniformOfFintype ASCIIKey)
    (fun k m i ↦ caesarEncryptCode k (ascii7ToByte (m i)))
    (fun k ct i ↦ ⟨caesarDecryptCode k (ct i) % 128, Nat.mod_lt _ (by decide)⟩)
    (fun k m ↦ by
      funext i
      ext
      simp only [caesarDecryptCode_caesarEncryptCode, val_ascii7ToByte]
      exact Nat.mod_eq_of_lt (m i).isLt)

/-- Information-theoretic security boundary for Layer 1: for every message length `L ≥ 1`,
the paper's single-letter Caesar shift cipher (`52` keys vs. `128^L` ASCII messages) cannot
satisfy perfect secrecy, proved via Shannon's theorem
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_keySpace_ge`. -/
theorem caesarEncScheme_not_perfectlySecret {L : ℕ} (hL : 1 ≤ L) :
    ¬ (caesarEncScheme L).PerfectlySecret := by
  intro hps
  have hshannon := EncScheme.perfectlySecret_keySpace_ge (caesarEncScheme L) hps
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_asciiKey,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hshannon
  have hpow : 128 ≤ 128 ^ L := by
    calc
      128 = 128 ^ 1 := (pow_one 128).symm
      _ ≤ 128 ^ L := Nat.pow_le_pow_right (by decide) hL
  omega

/-- Full two-layer steganography protocol on a safe cover image (all pixels `≤ 249`), packaged as
a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` whose ciphertext is `(stegoImg, selectedCh)`. -/
noncomputable def twoLayerStegoEncScheme {rows cols : ℕ} (img : RGBImage rows cols)
    (hsafe : ∀ r c ch, (img.pixel r c ch).val ≤ 249)
    (L : ℕ) (hfit : 3 * L ≤ rows * cols)
    (mask : Fin rows → Fin cols → Bool) (offset : ℕ) :
    EncScheme (Fin L → Fin 128) ASCIIKey (RGBImage rows cols × Channel) :=
  EncScheme.ofPure
    (Cslib.Probability.PMF.uniformOfFintype ASCIIKey)
    (fun k m ↦
      let msg : List Byte := List.ofFn (fun i ↦ ascii7ToByte (m i))
      let hno : ChannelNoOverflow
          (img.serializeChannelFn (selectChannel img (encodeSecretDigits k msg)))
          (encodeSecretDigits k msg) :=
        channelNoOverflow_of_all_le_249 _ _ fun i _ ↦ by
          rcases finProdFinEquiv.surjective i with ⟨⟨r, c⟩, rfl⟩
          rw [RGBImage.serializeChannelFn_finProdFinEquiv]
          exact hsafe r c _
      embedTwoLayerDual img k msg hno mask offset)
    (fun k res i ↦
      let out := extractChannelMessage (res.1.serializeChannelFn res.2) L k
      ⟨out.getD i.val 0 % 128, Nat.mod_lt _ (by decide)⟩)
    (fun k m ↦ by
      funext i
      ext
      dsimp only
      let msg : List Byte := List.ofFn (fun j ↦ ascii7ToByte (m j))
      have hlen : msg.length = L := by simp [msg]
      have hfit' : 3 * msg.length ≤ rows * cols := by omega
      have hno : ChannelNoOverflow
          (img.serializeChannelFn (selectChannel img (encodeSecretDigits k msg)))
          (encodeSecretDigits k msg) :=
        channelNoOverflow_of_all_le_249 _ _ fun idx _ ↦ by
          rcases finProdFinEquiv.surjective idx with ⟨⟨r, c⟩, rfl⟩
          rw [RGBImage.serializeChannelFn_finProdFinEquiv]
          exact hsafe r c _
      have hrt := twoLayerStego_roundtrip_dualOverlay img k msg hfit' hno mask offset
      dsimp only at hrt
      rw [hlen] at hrt
      rw [hrt]
      have hmap : msg.map (·.val) = List.ofFn (fun j : Fin L ↦ (m j).val) := by
        simp [msg, List.map_ofFn, Function.comp_def]
      rw [hmap, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [i.isLt, ↓reduceDIte, Option.getD_some]
      exact Nat.mod_eq_of_lt (m i).isLt)

/-- By Shannon's theorem (`EncScheme.perfectlySecret_keySpace_ge`), the two-layer steganographic
protocol with single-letter `ASCIIKey` cannot achieve information-theoretic perfect secrecy for
any positive message length `L ≥ 1`. -/
theorem twoLayerStegoEncScheme_not_perfectlySecret {rows cols : ℕ} (img : RGBImage rows cols)
    (hsafe : ∀ r c ch, (img.pixel r c ch).val ≤ 249)
    {L : ℕ} (hL : 1 ≤ L) (hfit : 3 * L ≤ rows * cols)
    (mask : Fin rows → Fin cols → Bool) (offset : ℕ) :
    ¬ (twoLayerStegoEncScheme img hsafe L hfit mask offset).PerfectlySecret := by
  intro hps
  have hshannon :=
    EncScheme.perfectlySecret_keySpace_ge (twoLayerStegoEncScheme img hsafe L hfit mask offset) hps
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_asciiKey,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hshannon
  have hpow : 128 ≤ 128 ^ L := by
    calc
      128 = 128 ^ 1 := (pow_one 128).symm
      _ ≤ 128 ^ L := Nat.pow_le_pow_right (by decide) hL
  omega

/-- Unconditional non-degenerate intended-domain joint witness for the full two-layer protocol:
a `2 × 6` 3-channel RGB image with distinct non-uniform intensities across all channels (all
`≤ 249`), message `"abcd"` (`[97, 98, 99, 100]`), key `'K'` (`75`), and a nontrivial graphical
overlay mask with offset `30`, verifying simultaneous satisfaction of every hypothesis and exact
round-trip recovery. -/
theorem twoLayerStego_concrete_witness :
    ∃ (img : RGBImage 2 6) (k : ASCIIKey) (msg : List Byte)
      (mask : Fin 2 → Fin 6 → Bool)
      (hno : ChannelNoOverflow
        (img.serializeChannelFn (selectChannel img (encodeSecretDigits k msg)))
        (encodeSecretDigits k msg)),
      3 * msg.length ≤ 2 * 6 ∧
      msg.length = 4 ∧
      (∃ r c, mask r c = true) ∧
      (∃ r c, img.pixel r c .blue ≠ img.pixel r c .red) ∧
      let res := embedTwoLayerDual img k msg hno mask 30
      extractChannelMessage (res.1.serializeChannelFn res.2) msg.length k = [97, 98, 99, 100] := by
  let img : RGBImage 2 6 :=
    { pixel := fun r c ch ↦
        match ch with
        | .blue => ⟨40 + 10 * r.val + c.val, by omega⟩
        | .green => ⟨110 + 7 * r.val + 2 * c.val, by omega⟩
        | .red => ⟨180 + 5 * r.val + 3 * c.val, by omega⟩ }
  let keyK : ASCIIKey := { code := ⟨75, by decide⟩, isLetter := Or.inl ⟨by decide, by decide⟩ }
  let abcd : List Byte := [⟨97, by decide⟩, ⟨98, by decide⟩, ⟨99, by decide⟩, ⟨100, by decide⟩]
  let mask : Fin 2 → Fin 6 → Bool := fun r c ↦ decide (r.val = 0 ∧ c.val < 3)
  have hfit : 3 * abcd.length ≤ 2 * 6 := by decide
  have hno : ChannelNoOverflow
      (img.serializeChannelFn (selectChannel img (encodeSecretDigits keyK abcd)))
      (encodeSecretDigits keyK abcd) :=
    channelNoOverflow_of_all_le_249 _ _ fun idx _ ↦ by
      rcases finProdFinEquiv.surjective idx with ⟨⟨r, c⟩, rfl⟩
      rw [RGBImage.serializeChannelFn_finProdFinEquiv]
      cases selectChannel img (encodeSecretDigits keyK abcd) <;> dsimp [img] <;> omega
  refine ⟨img, keyK, abcd, mask, hno, hfit, rfl, ⟨0, 0, by decide⟩, ⟨0, 0, by decide⟩, ?_⟩
  simpa [abcd] using twoLayerStego_roundtrip_dualOverlay img keyK abcd hfit hno mask 30

end Papers.arxiv_2211_08680

end
