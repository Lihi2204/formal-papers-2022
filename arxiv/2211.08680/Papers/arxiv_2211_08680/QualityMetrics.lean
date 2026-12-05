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

public import Papers.arxiv_2211_08680.ChannelSelectionAndOverlay
public import Papers.arxiv_2211_08680.Defs
public import Papers.arxiv_2211_08680.EmbeddingExtraction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Image Fidelity (`MSE`, `PSNR`, `SSIM`) and Steganalysis Evaluation Metrics

This module formalizes the quality and dataset evaluation metrics of `arXiv:2211.08680`
(Sections 3, 3.4, 4.2, and Appendices 8–9):
1. Mean Squared Error (`imageMSE`) and Peak Signal-to-Noise Ratio (`imagePSNR`), including the
   universal Layer-1 distortion bound `imageMSE ≤ 27` and `imagePSNR > 33.75 dB` for all
   overflow-free stego images, plus a combined two-layer MSE bound accounting for Layer-2 overlay.
2. Empirical Structural Similarity Index (`sampleSSIM`): symmetry, normalization `SSIM(x, x) = 1`,
   universal range bound `|SSIM(x, y)| ≤ 1`, and strict identity characterization
   `SSIM(x, y) = 1 ↔ x = y` for positive stabilization constants `C₁, C₂ > 0`.
3. Section 4.2 SSIM threshold dataset partitioning (`1000 = 832 + 168`), Table 5 feature-count
   identities, and balanced binary steganalysis accuracy formulas.
-/

public section

namespace Papers.arxiv_2211_08680

open Cslib.Crypto

/-! ### Mean Squared Error (`MSE`) and Peak Signal-to-Noise Ratio (`PSNR`) -/

/-- `imageMSE` is always nonnegative. -/
theorem imageMSE_nonneg {rows cols : ℕ} (img₁ img₂ : RGBImage rows cols) :
    0 ≤ imageMSE img₁ img₂ := by
  rw [imageMSE_eq]
  refine div_nonneg ?_ (by positivity)
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `imageMSE` is symmetric in its two image arguments. -/
theorem imageMSE_symm {rows cols : ℕ} (img₁ img₂ : RGBImage rows cols) :
    imageMSE img₁ img₂ = imageMSE img₂ img₁ := by
  rw [imageMSE_eq, imageMSE_eq]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun ch _ ↦ ?_
  ring

/-- The MSE of an image with itself is zero. -/
@[simp] theorem imageMSE_self {rows cols : ℕ} (img : RGBImage rows cols) :
    imageMSE img img = 0 := by
  rw [imageMSE_eq]
  simp

/-- For nonempty dimensions (`0 < rows`, `0 < cols`), `imageMSE img₁ img₂ = 0` if and only if
`img₁ = img₂`. -/
theorem imageMSE_eq_zero_iff {rows cols : ℕ} (hr : 0 < rows) (hc : 0 < cols)
    (img₁ img₂ : RGBImage rows cols) :
    imageMSE img₁ img₂ = 0 ↔ img₁ = img₂ := by
  constructor
  · intro h
    rw [imageMSE_eq, div_eq_zero_iff] at h
    have hden : (3 * (rows : ℝ) * (cols : ℝ)) ≠ 0 := by positivity
    have hsum : ∑ r : Fin rows, ∑ c : Fin cols, ∑ ch : Channel,
        (((img₁.pixel r c ch).val : ℝ) - ((img₂.pixel r c ch).val : ℝ)) ^ 2 = 0 :=
      h.resolve_right hden
    ext r c ch
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum r
      (Finset.mem_univ r)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp h1 c (Finset.mem_univ c)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun ch' _ ↦ sq_nonneg _)).mp h2 ch
      (Finset.mem_univ ch)
    have hsub : ((img₁.pixel r c ch).val : ℝ) - ((img₂.pixel r c ch).val : ℝ) = 0 :=
      sq_eq_zero_iff.mp h3
    have heq : ((img₁.pixel r c ch).val : ℝ) = ((img₂.pixel r c ch).val : ℝ) := by linarith
    exact Nat.cast_injective heq
  · rintro rfl
    exact imageMSE_self img₁

/-- Helper bounding the sum of squared Layer-1 pixel residuals on a single channel by
`81 * min(|digits|, rows * cols)`. -/
private theorem sum_sq_channelResidual_le {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel) :
    ∑ idx : Fin (rows * cols), channelResidual img digits ch idx ^ 2 ≤
      81 * ((min digits.length (rows * cols) : ℕ) : ℝ) := by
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
    have hbij : active.card = (Finset.range (min digits.length (rows * cols))).card := by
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

/-- Helper identifying the pixel squared-difference sum of safe Layer-1 embedding on channel `ch`
with the sum of squared entries of `channelResidual`. -/
private theorem sum_sq_layer1_eq_channelResidual {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel)
    (hno : ChannelNoOverflow (img.serializeChannelFn ch) digits) :
    let stego := img.setChannelFromFn ch (embedChannelSafe (img.serializeChannelFn ch) digits hno)
    ∑ r : Fin rows, ∑ c : Fin cols,
        (((img.pixel r c ch).val : ℝ) - ((stego.pixel r c ch).val : ℝ)) ^ 2 =
      ∑ idx : Fin (rows * cols), channelResidual img digits ch idx ^ 2 := by
  dsimp only
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun p ↦ ?_
  rw [RGBImage.pixel_setChannelFromFn_self, channelResidual_apply,
    RGBImage.serializeChannelFn_finProdFinEquiv]
  congr 2
  by_cases hi : (finProdFinEquiv p).val < digits.length
  · rw [embedChannelSafe_apply_of_lt _ digits hno _ hi, val_embedDigitByte,
      embedChannelNat_apply_of_lt _ digits _ hi]
  · have hge : digits.length ≤ (finProdFinEquiv p).val := by omega
    rw [embedChannelSafe_apply_of_ge _ digits hno _ hge,
      embedChannelNat_apply_of_ge _ digits _ hge]

/-- Payload-proportional Layer-1 MSE upper bound: safe decimal last-digit embedding into one of
the three RGB channels satisfies
`imageMSE img stego ≤ 27 * min(|digits|, rows * cols) / (rows * cols)`. -/
theorem layer1_imageMSE_le_payload_ratio {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel)
    (hno : ChannelNoOverflow (img.serializeChannelFn ch) digits) :
    let stego := img.setChannelFromFn ch (embedChannelSafe (img.serializeChannelFn ch) digits hno)
    imageMSE img stego ≤
      27 * ((min digits.length (rows * cols) : ℕ) : ℝ) / ((rows * cols : ℕ) : ℝ) := by
  dsimp only
  set stego := img.setChannelFromFn ch (embedChannelSafe (img.serializeChannelFn ch) digits hno)
  rw [imageMSE_eq]
  have hinner : ∀ (r : Fin rows) (c : Fin cols),
      ∑ ch' : Channel, (((img.pixel r c ch').val : ℝ) - ((stego.pixel r c ch').val : ℝ)) ^ 2 =
        (((img.pixel r c ch).val : ℝ) - ((stego.pixel r c ch).val : ℝ)) ^ 2 := by
    intro r c
    refine Finset.sum_eq_single ch ?_ (fun h ↦ absurd (Finset.mem_univ ch) h)
    intro ch' _ hne
    rw [RGBImage.pixel_setChannelFromFn_ne img hne, sub_self, zero_pow (by decide)]
  simp_rw [hinner]
  rw [sum_sq_layer1_eq_channelResidual img digits ch hno]
  have hle := sum_sq_channelResidual_le img digits ch
  have hden : (3 * (rows : ℝ) * (cols : ℝ)) = 3 * ((rows * cols : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hden]
  calc
    (∑ idx : Fin (rows * cols), channelResidual img digits ch idx ^ 2) /
        (3 * ((rows * cols : ℕ) : ℝ))
        ≤ (81 * ((min digits.length (rows * cols) : ℕ) : ℝ)) /
            (3 * ((rows * cols : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hle (by positivity)
    _ = 27 * ((min digits.length (rows * cols) : ℕ) : ℝ) / ((rows * cols : ℕ) : ℝ) := by
          by_cases hrc : ((rows * cols : ℕ) : ℝ) = 0
          · rw [hrc, mul_zero, div_zero, div_zero]
          · field_simp [hrc]
            ring

/-- Universal Layer-1 MSE upper bound: every overflow-free Layer-1 stego image satisfies
`imageMSE img stego ≤ 27` (independent of image resolution and payload content). -/
theorem layer1_imageMSE_le_27 {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel)
    (hno : ChannelNoOverflow (img.serializeChannelFn ch) digits) :
    let stego := img.setChannelFromFn ch (embedChannelSafe (img.serializeChannelFn ch) digits hno)
    imageMSE img stego ≤ 27 := by
  dsimp only
  by_cases hrc : rows * cols = 0
  · rw [imageMSE_eq]
    have hzero : (3 * (rows : ℝ) * (cols : ℝ)) = 0 := by
      have hcast : ((rows * cols : ℕ) : ℝ) = 0 := Nat.cast_eq_zero.mpr hrc
      push_cast at hcast
      linarith
    rw [hzero, div_zero]
    norm_num
  · have hpos : (0 : ℝ) < ((rows * cols : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrc)
    have hle := layer1_imageMSE_le_payload_ratio img digits ch hno
    dsimp only at hle
    have hmin : ((min digits.length (rows * cols) : ℕ) : ℝ) ≤ ((rows * cols : ℕ) : ℝ) := by
      exact_mod_cast Nat.min_le_right digits.length (rows * cols)
    have h27 :
        27 * ((min digits.length (rows * cols) : ℕ) : ℝ) / ((rows * cols : ℕ) : ℝ) ≤ 27 := by
      rw [div_le_iff₀ hpos]
      linarith
    exact hle.trans h27

/-- Combined two-layer MSE upper bound when Layer-1 embeds into `embedCh` (without overflow) and
Layer-2 `overlayMaskSingle` modifies `G` masked pixels on a distinct channel `overlayCh ≠ embedCh`
by `offset` (without 8-bit wrap overflow on masked pixels), leaving the third channel untouched. -/
theorem twoLayer_singleOverlay_imageMSE_le {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (embedCh overlayCh : Channel) (hne : overlayCh ≠ embedCh)
    (hno : ChannelNoOverflow (img.serializeChannelFn embedCh) digits)
    (mask : Fin rows → Fin cols → Bool) (offset : ℕ)
    (hmask_no : ∀ r c, mask r c = true → (img.pixel r c overlayCh).val + offset < 256) :
    let layer1 :=
      img.setChannelFromFn embedCh (embedChannelSafe (img.serializeChannelFn embedCh) digits hno)
    let stego := overlayMaskSingle layer1 overlayCh mask offset
    let G := (Finset.univ.filter (fun p : Fin rows × Fin cols ↦ mask p.1 p.2 = true)).card
    imageMSE img stego ≤
      (81 * ((min digits.length (rows * cols) : ℕ) : ℝ) + (offset : ℝ) ^ 2 * (G : ℝ)) /
        (3 * (rows : ℝ) * (cols : ℝ)) := by
  dsimp only
  set layer1 :=
    img.setChannelFromFn embedCh (embedChannelSafe (img.serializeChannelFn embedCh) digits hno)
  set stego := overlayMaskSingle layer1 overlayCh mask offset
  rw [imageMSE_eq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsplit : ∀ (r : Fin rows) (c : Fin cols),
      ∑ ch : Channel, (((img.pixel r c ch).val : ℝ) - ((stego.pixel r c ch).val : ℝ)) ^ 2 =
        (((img.pixel r c embedCh).val : ℝ) - ((layer1.pixel r c embedCh).val : ℝ)) ^ 2 +
        (if mask r c = true then (offset : ℝ) ^ 2 else 0) := by
    intro r c
    have hch_em : stego.pixel r c embedCh = layer1.pixel r c embedCh :=
      overlayMaskSingle_pixel_ne layer1 hne.symm mask offset r c
    have hch_ov :
        (((img.pixel r c overlayCh).val : ℝ) - ((stego.pixel r c overlayCh).val : ℝ)) ^ 2 =
          if mask r c = true then (offset : ℝ) ^ 2 else 0 := by
      have hov_l1 : layer1.pixel r c overlayCh = img.pixel r c overlayCh :=
        RGBImage.pixel_setChannelFromFn_ne img hne _ r c
      rw [show stego.pixel r c overlayCh =
          if mask r c then addOffsetWrap (layer1.pixel r c overlayCh) offset
          else layer1.pixel r c overlayCh from
        overlayMaskSingle_pixel_self layer1 overlayCh mask offset r c, hov_l1]
      cases hm : mask r c
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_self, zero_pow (by decide : 2 ≠ 0)]
      · simp only [↓reduceIte, val_addOffsetWrap]
        rw [Nat.mod_eq_of_lt (hmask_no r c hm)]
        push_cast
        ring
    have hch_other : ∀ ch : Channel, ch ≠ embedCh → ch ≠ overlayCh →
        (((img.pixel r c ch).val : ℝ) - ((stego.pixel r c ch).val : ℝ)) ^ 2 = 0 := by
      intro ch h1 h2
      rw [show stego.pixel r c ch = layer1.pixel r c ch from
            overlayMaskSingle_pixel_ne layer1 h2 mask offset r c,
          RGBImage.pixel_setChannelFromFn_ne img h1, sub_self, zero_pow (by decide)]
    have hpair : ({embedCh, overlayCh} : Finset Channel).sum
        (fun ch ↦ (((img.pixel r c ch).val : ℝ) - ((stego.pixel r c ch).val : ℝ)) ^ 2) =
        (((img.pixel r c embedCh).val : ℝ) - ((layer1.pixel r c embedCh).val : ℝ)) ^ 2 +
        (if mask r c = true then (offset : ℝ) ^ 2 else 0) := by
      rw [Finset.sum_pair hne.symm, hch_em, hch_ov]
    rw [← hpair]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun ch _ hnot ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hch_other ch hnot.1 hnot.2
  simp_rw [hsplit]
  simp_rw [Finset.sum_add_distrib]
  have hl1 : ∑ r : Fin rows, ∑ c : Fin cols,
      (((img.pixel r c embedCh).val : ℝ) - ((layer1.pixel r c embedCh).val : ℝ)) ^ 2 ≤
      81 * ((min digits.length (rows * cols) : ℕ) : ℝ) := by
    rw [sum_sq_layer1_eq_channelResidual img digits embedCh hno]
    exact sum_sq_channelResidual_le img digits embedCh
  have hl2 : ∑ r : Fin rows, ∑ c : Fin cols,
      (if mask r c = true then (offset : ℝ) ^ 2 else 0) =
      (offset : ℝ) ^ 2 *
        ((Finset.univ.filter (fun p : Fin rows × Fin cols ↦ mask p.1 p.2 = true)).card : ℝ) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- `psnrOfMSE` is antitone on `(0, ∞)`: smaller MSE yields higher PSNR. -/
theorem psnrOfMSE_anti {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hle : m₁ ≤ m₂) :
    psnrOfMSE m₂ ≤ psnrOfMSE m₁ := by
  rw [psnrOfMSE_eq, psnrOfMSE_eq]
  have hm₂ : 0 < m₂ := lt_of_lt_of_le hm₁ hle
  have hdiv : (255 : ℝ) ^ 2 / m₂ ≤ (255 : ℝ) ^ 2 / m₁ :=
    div_le_div_of_nonneg_left (by norm_num) hm₁ hle
  have hlog : Real.logb 10 ((255 : ℝ) ^ 2 / m₂) ≤ Real.logb 10 ((255 : ℝ) ^ 2 / m₁) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv
  linarith

/-- Explicit numerical lower bound: `psnrOfMSE 27 > 33.75 dB`
(`135 / 4 < 10 * log₁₀(255² / 27)`). -/
theorem psnrOfMSE_27_gt_33_75 : (135 : ℝ) / 4 < psnrOfMSE 27 := by
  rw [psnrOfMSE_eq]
  have hpow : (10 : ℝ) ^ (27 : ℕ) < ((255 : ℝ) ^ 2 / 27) ^ (8 : ℕ) := by norm_num
  have hlog : Real.logb 10 ((10 : ℝ) ^ (27 : ℕ)) <
      Real.logb 10 (((255 : ℝ) ^ 2 / 27) ^ (8 : ℕ)) :=
    (Real.logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)).mpr hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at hlog
  push_cast at hlog
  linarith

/-- Universal Layer-1 PSNR lower bound: every non-identical overflow-free Layer-1 stego image
achieves PSNR at least `10 * log₁₀(255² / 27) > 33.75 dB` (Section 3; Figure 6). -/
theorem layer1_imagePSNR_gt_33_75 {rows cols : ℕ} (img : RGBImage rows cols)
    (digits : List (Fin 10)) (ch : Channel)
    (hno : ChannelNoOverflow (img.serializeChannelFn ch) digits)
    (hpos : 0 < imageMSE img
      (img.setChannelFromFn ch (embedChannelSafe (img.serializeChannelFn ch) digits hno))) :
    (135 : ℝ) / 4 < imagePSNR img
      (img.setChannelFromFn ch (embedChannelSafe (img.serializeChannelFn ch) digits hno)) := by
  rw [imagePSNR_eq]
  have hle : imageMSE img
      (img.setChannelFromFn ch (embedChannelSafe (img.serializeChannelFn ch) digits hno)) ≤ 27 :=
    layer1_imageMSE_le_27 img digits ch hno
  exact lt_of_lt_of_le psnrOfMSE_27_gt_33_75 (psnrOfMSE_anti hpos hle)

/-! ### Empirical SSIM Fundamental Properties (Sections 3, 3.4, 4.2; Appendix 9) -/

/-- Empirical covariance is symmetric. -/
theorem empiricalCovariance_symm {n : ℕ} (x y : Fin n → ℝ) :
    empiricalCovariance x y = empiricalCovariance y x := by
  rw [empiricalCovariance_eq, empiricalCovariance_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Empirical covariance of a vector with itself equals its empirical variance. -/
@[simp] theorem empiricalCovariance_self {n : ℕ} (x : Fin n → ℝ) :
    empiricalCovariance x x = empiricalVariance x := by
  rw [empiricalCovariance_eq, empiricalVariance_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ (sq _).symm

/-- Quadratic difference identity:
`Var(x) + Var(y) - 2 Cov(x, y) = (∑ ((xᵢ - μₓ) - (yᵢ - μᵧ))²) / n`. -/
theorem empiricalVariance_sub_two_cov {n : ℕ} (x y : Fin n → ℝ) :
    empiricalVariance x + empiricalVariance y - 2 * empiricalCovariance x y =
      (∑ i : Fin n, ((x i - empiricalMean x) - (y i - empiricalMean y)) ^ 2) / (n : ℝ) := by
  rw [empiricalVariance_eq, empiricalVariance_eq, empiricalCovariance_eq,
    ← add_div, mul_div_assoc', ← sub_div]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Quadratic sum identity:
`Var(x) + Var(y) + 2 Cov(x, y) = (∑ ((xᵢ - μₓ) + (yᵢ - μᵧ))²) / n`. -/
theorem empiricalVariance_add_two_cov {n : ℕ} (x y : Fin n → ℝ) :
    empiricalVariance x + empiricalVariance y + 2 * empiricalCovariance x y =
      (∑ i : Fin n, ((x i - empiricalMean x) + (y i - empiricalMean y)) ^ 2) / (n : ℝ) := by
  rw [empiricalVariance_eq, empiricalVariance_eq, empiricalCovariance_eq,
    ← add_div, mul_div_assoc', ← add_div]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Covariance AM-GM bound: `|2 · Cov(x, y)| ≤ Var(x) + Var(y)`. -/
theorem abs_two_mul_empiricalCovariance_le {n : ℕ} (x y : Fin n → ℝ) :
    |2 * empiricalCovariance x y| ≤ empiricalVariance x + empiricalVariance y := by
  have hsub : 0 ≤ empiricalVariance x + empiricalVariance y - 2 * empiricalCovariance x y := by
    rw [empiricalVariance_sub_two_cov]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)
  have hadd : 0 ≤ empiricalVariance x + empiricalVariance y + 2 * empiricalCovariance x y := by
    rw [empiricalVariance_add_two_cov]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)
  rw [abs_le]
  constructor <;> linarith

/-- `sampleSSIM` is symmetric in `x` and `y`. -/
theorem sampleSSIM_symm {n : ℕ} (x y : Fin n → ℝ) (C₁ C₂ : ℝ) :
    sampleSSIM x y C₁ C₂ = sampleSSIM y x C₁ C₂ := by
  rw [sampleSSIM_eq, sampleSSIM_eq, ssimFormula_eq, ssimFormula_eq, empiricalCovariance_symm]
  ring

/-- `sampleSSIM x x C₁ C₂ = 1` for positive stabilization constants `C₁, C₂ > 0`. -/
theorem sampleSSIM_self {n : ℕ} (x : Fin n → ℝ) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    sampleSSIM x x C₁ C₂ = 1 := by
  rw [sampleSSIM_eq, ssimFormula_eq, empiricalCovariance_self]
  have hv := empiricalVariance_nonneg x
  have hden :
      ((empiricalMean x ^ 2 + empiricalMean x ^ 2 + C₁) *
        (empiricalVariance x + empiricalVariance x + C₂)) ≠ 0 := by
    have h1 : 0 < empiricalMean x ^ 2 + empiricalMean x ^ 2 + C₁ := by positivity
    have h2 : 0 < empiricalVariance x + empiricalVariance x + C₂ := by linarith
    exact mul_ne_zero (ne_of_gt h1) (ne_of_gt h2)
  rw [div_eq_one_iff_eq hden]
  ring

/-- Universal range bound: `|sampleSSIM x y C₁ C₂| ≤ 1` for all `C₁, C₂ > 0`. -/
theorem sampleSSIM_abs_le_one {n : ℕ} (x y : Fin n → ℝ) {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    |sampleSSIM x y C₁ C₂| ≤ 1 := by
  rw [sampleSSIM_eq, ssimFormula_eq]
  set μx := empiricalMean x
  set μy := empiricalMean y
  set vx := empiricalVariance x
  set vy := empiricalVariance y
  set cxy := empiricalCovariance x y
  have hvx : 0 ≤ vx := empiricalVariance_nonneg x
  have hvy : 0 ≤ vy := empiricalVariance_nonneg y
  have hcov : |2 * cxy| ≤ vx + vy := abs_two_mul_empiricalCovariance_le x y
  have hden1 : 0 < μx ^ 2 + μy ^ 2 + C₁ := by positivity
  have hden2 : 0 < vx + vy + C₂ := by linarith
  have hnum1 : |2 * μx * μy + C₁| ≤ μx ^ 2 + μy ^ 2 + C₁ := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (μx - μy), sq_nonneg (μx + μy)]
  have hnum2 : |2 * cxy + C₂| ≤ vx + vy + C₂ := by
    rw [abs_le] at hcov ⊢
    constructor <;> linarith
  rw [abs_div, abs_mul, abs_mul, abs_of_pos hden1, abs_of_pos hden2]
  rw [div_le_one (mul_pos hden1 hden2)]
  exact mul_le_mul hnum1 hnum2 (abs_nonneg _) (le_of_lt hden1)

/-- Strict identity characterization of SSIM: for any nonempty patch (`0 < n`) and positive
stabilization constants `C₁, C₂ > 0`, `sampleSSIM x y C₁ C₂ = 1` if and only if `x = y`. -/
theorem sampleSSIM_eq_one_iff {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    sampleSSIM x y C₁ C₂ = 1 ↔ x = y := by
  constructor
  · intro h
    rw [sampleSSIM_eq, ssimFormula_eq] at h
    set μx := empiricalMean x
    set μy := empiricalMean y
    set vx := empiricalVariance x
    set vy := empiricalVariance y
    set cxy := empiricalCovariance x y
    have hvx : 0 ≤ vx := empiricalVariance_nonneg x
    have hvy : 0 ≤ vy := empiricalVariance_nonneg y
    have hcov : |2 * cxy| ≤ vx + vy := abs_two_mul_empiricalCovariance_le x y
    have hd1 : 0 < μx ^ 2 + μy ^ 2 + C₁ := by positivity
    have hd2 : 0 < vx + vy + C₂ := by linarith
    have heq : (2 * μx * μy + C₁) * (2 * cxy + C₂) =
        (μx ^ 2 + μy ^ 2 + C₁) * (vx + vy + C₂) :=
      (div_eq_one_iff_eq (mul_ne_zero (ne_of_gt hd1) (ne_of_gt hd2))).mp h
    have hL_le : 2 * μx * μy + C₁ ≤ μx ^ 2 + μy ^ 2 + C₁ := by
      nlinarith [sq_nonneg (μx - μy)]
    have hL_gt : -(μx ^ 2 + μy ^ 2 + C₁) < 2 * μx * μy + C₁ := by
      nlinarith [sq_nonneg (μx + μy)]
    have hCS_le : 2 * cxy + C₂ ≤ vx + vy + C₂ := by
      rw [abs_le] at hcov
      linarith
    have hCS_gt : -(vx + vy + C₂) < 2 * cxy + C₂ := by
      rw [abs_le] at hcov
      linarith
    have hL_eq : 2 * μx * μy + C₁ = μx ^ 2 + μy ^ 2 + C₁ := by
      by_contra hne
      have hL_lt : 2 * μx * μy + C₁ < μx ^ 2 + μy ^ 2 + C₁ := lt_of_le_of_ne hL_le hne
      have habsL : |2 * μx * μy + C₁| < μx ^ 2 + μy ^ 2 + C₁ := abs_lt.mpr ⟨hL_gt, hL_lt⟩
      have habsCS : |2 * cxy + C₂| ≤ vx + vy + C₂ := abs_le.mpr ⟨le_of_lt hCS_gt, hCS_le⟩
      have hprod_lt : |(2 * μx * μy + C₁) * (2 * cxy + C₂)| <
          (μx ^ 2 + μy ^ 2 + C₁) * (vx + vy + C₂) := by
        rw [abs_mul]
        calc
          |2 * μx * μy + C₁| * |2 * cxy + C₂|
              ≤ |2 * μx * μy + C₁| * (vx + vy + C₂) :=
                mul_le_mul_of_nonneg_left habsCS (abs_nonneg _)
          _ < (μx ^ 2 + μy ^ 2 + C₁) * (vx + vy + C₂) :=
                mul_lt_mul_of_pos_right habsL hd2
      have habs_eq : |(2 * μx * μy + C₁) * (2 * cxy + C₂)| =
          (μx ^ 2 + μy ^ 2 + C₁) * (vx + vy + C₂) := by
        rw [heq, abs_of_pos (mul_pos hd1 hd2)]
      linarith
    have hμ_eq : μx = μy := by
      have hsq : (μx - μy) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq]
    have hCS_eq : 2 * cxy + C₂ = vx + vy + C₂ := by
      rw [hL_eq] at heq
      exact mul_left_cancel₀ (ne_of_gt hd1) heq
    have hdiff_zero : vx + vy - 2 * cxy = 0 := by linarith
    have hvar_sub := empiricalVariance_sub_two_cov x y
    change vx + vy - 2 * cxy = _ at hvar_sub
    rw [hdiff_zero] at hvar_sub
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hsum_zero : ∑ i : Fin n, ((x i - μx) - (y i - μy)) ^ 2 = 0 := by
      have := (div_eq_zero_iff.mp hvar_sub.symm).resolve_right hn'
      exact this
    have hall :=
      (Finset.sum_sq_eq_zero_iff (s := Finset.univ)
        (f := fun i : Fin n ↦ (x i - μx) - (y i - μy))).mp hsum_zero
    funext i
    have hi : (x i - μx) - (y i - μy) = 0 := hall i (Finset.mem_univ i)
    linarith
  · rintro rfl
    exact sampleSSIM_self x hC₁ hC₂

/-! ### Section 4.2 Dataset Filtering and Balanced Binary Steganalysis Accuracy -/

/-- `ssimGoodSubset D score τ` is a subset of `D`. -/
theorem ssimGoodSubset_subset {α : Type*} (D : Finset α) (score : α → ℝ) (τ : ℝ) :
    ssimGoodSubset D score τ ⊆ D := by
  intro x hx
  exact (mem_ssimGoodSubset.mp hx).1

/-- `ssimBelowSubset D score τ` is a subset of `D`. -/
theorem ssimBelowSubset_subset {α : Type*} (D : Finset α) (score : α → ℝ) (τ : ℝ) :
    ssimBelowSubset D score τ ⊆ D := by
  intro x hx
  exact (mem_ssimBelowSubset.mp hx).1

/-- The good (`τ ≤ score x`) and destroyed (`score x < τ`) subsets are disjoint. -/
theorem disjoint_ssimGoodSubset_ssimBelowSubset {α : Type*} (D : Finset α) (score : α → ℝ)
    (τ : ℝ) :
    Disjoint (ssimGoodSubset D score τ) (ssimBelowSubset D score τ) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have h1 := (mem_ssimGoodSubset.mp hx1).2
  have h2 := (mem_ssimBelowSubset.mp hx2).2
  linarith

/-- The good and destroyed subsets partition `D` by cardinality. -/
theorem card_ssimGoodSubset_add_below {α : Type*} (D : Finset α) (score : α → ℝ) (τ : ℝ) :
    (ssimGoodSubset D score τ).card + (ssimBelowSubset D score τ).card = D.card := by
  classical
  have hunion : ssimGoodSubset D score τ ∪ ssimBelowSubset D score τ = D := by
    ext x
    simp only [Finset.mem_union, mem_ssimGoodSubset, mem_ssimBelowSubset]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases h : τ ≤ score x
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, lt_of_not_ge h⟩
  rw [← Finset.card_union_of_disjoint (disjoint_ssimGoodSubset_ssimBelowSubset D score τ), hunion]

/-- Formalization Note 6 (Section 4.2 dataset partition arithmetic, `paper.md` lines 379–385):
on a `1000`-image CALTECH-BMP dataset where `832` images satisfy `SSIM ≥ 0.9` ("Good Case"),
exactly `168` images have `SSIM < 0.9` (clarifying that the `1000`-image "Worst Case" dataset is
the full unfiltered set `D`, not the disjoint `SSIM < 0.9` complement written in the piecewise
display formula). -/
theorem caltech_bmp_filter_count {α : Type*} (D : Finset α) (score : α → ℝ)
    (hD : D.card = 1000) (hgood : (ssimGoodSubset D score (9 / 10)).card = 832) :
    (ssimBelowSubset D score (9 / 10)).card = 168 := by
  have hpart := card_ssimGoodSubset_add_below D score (9 / 10)
  omega

/-- Balanced binary steganalysis accuracy identity (Tables 5–7): with `N` cover and `N` stego
images (`0 < N`), accuracy equals `(TPR + (1 - FPR)) / 2`. -/
theorem balanced_binary_accuracy_eq {N tp fp : ℕ} (hN : 0 < N) :
    ((tp : ℝ) + ((N : ℝ) - (fp : ℝ))) / (2 * (N : ℝ)) =
      ((tp : ℝ) / (N : ℝ) + (1 - (fp : ℝ) / (N : ℝ))) / 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp [hN']

/-- At random-chance classification (`TPR = FPR`, i.e., `tp = fp`), balanced binary steganalysis
accuracy equals `1 / 2` (`50%`, matching the Section 4.2.2 Good Case upper bound `49.93%`). -/
theorem balanced_binary_accuracy_random_chance {N tp : ℕ} (hN : 0 < N) :
    ((tp : ℝ) + ((N : ℝ) - (tp : ℝ))) / (2 * (N : ℝ)) = 1 / 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp [hN']
  ring

/-- Table 5 feature-extraction counts (`paper.md` lines 391, 395): `2000 * 2047 = 4,094,000`
(Worst Case) and `1664 * 2047 = 3,406,208` (Good Case). -/
theorem table5_feature_counts :
    2000 * 2047 = 4094000 ∧ 1664 * 2047 = 3406208 := by
  norm_num

end Papers.arxiv_2211_08680

end
