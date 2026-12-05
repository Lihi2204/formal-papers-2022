module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fawad Ahmed, Muneeb Ur Rehman, Jawad Ahmad,
   Muhammad Shahbaz Khan, Wadii Boulila, Gautam Srivastava, Jerry Chun-Wei Lin, William J.
   Buchanan, "A DNA Based Colour Image Encryption Scheme Using A Convolutional Autoencoder",
   arXiv:2211.03662, https://arxiv.org/abs/2211.03662, DOI: https://doi.org/10.1145/3570165.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_03662.EncryptionScheme
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Convolutional Autoencoder Architecture Counts, Security Metrics, and Keyspace Bounds

Formalization of the exact quantitative architecture claims in Section 4.1 (Table 2,
`main.tex:451-482`), the standard differential and reconstruction metrics discussed in
Sections 4.1 and 5.2 (`main.tex:518, 760`), and the keyspace inequalities in Section 5.3
(Table 6, `main.tex:768-787`) of arXiv:2211.03662.

## Main definitions

- `Papers.arxiv_2211_03662.Conv2DLayer`, `conv2dParamCount`, `encoderLayers`,
  `decoderLayers`: 2D convolutional / transposed-convolutional layer dimensions and standard
  trainable parameter counts (`kernelH · kernelW · inChannels · outChannels + outChannels`)
  matching Table 2 (`main.tex:455-478`).
- `Papers.arxiv_2211_03662.latentReshapeEquiv`: canonical bijection witnessing the
  flatten/reshape step between the `64 × 96 × 32` feature tensor and the `384 × 512` reduced
  grayscale image (`196,608` scalars, `main.tex:466-471, 481`).
- `Papers.arxiv_2211_03662.npcr`, `uaci`, `mse`, `psnr`: standard NPCR, UACI, MSE, and PSNR
  evaluation functionals on `GrayscaleImage P Q`.

## Main results

- `Papers.arxiv_2211_03662.encoder_trainable_params` and `decoder_trainable_params`: the
  proposed encoder and decoder have exactly `95,840` and `29,475` trainable parameters
  respectively (`main.tex:481`).
- `Papers.arxiv_2211_03662.compression_ratio_six` and `latent_vector_size`: the input
  colour image `512 × 768 × 3` and compressed grayscale image `384 × 512` stand in exact
  `6 : 1` ratio, with latent size `64 × 96 × 32 = 196,608 = 384 × 512` (`main.tex:466-481`).
- `Papers.arxiv_2211_03662.prose_dimension_discrepancies`: arithmetic verification of the
  two prose typos (`512 × 786 × 3` and `64 × 92 × 32`) relative to Table 2.
- `Papers.arxiv_2211_03662.npcr_bounds`, `npcr_eq_zero_iff`, `uaci_bounds`,
  `uaci_eq_zero_iff`, `mse_eq_zero_iff`, `psnr_strictAnti_mse`: exact metric bounds,
  identity-of-indiscernibles characterizations, and monotonicity.
- `Papers.arxiv_2211_03662.proposed_keyspace_gt_brute_force`,
  `proposed_keyspace_bit_bounds`, and `proposed_keyspace_gt_table6`: exact proofs of
  `2¹⁰⁰ < 10²⁸⁵`, `2⁹⁴⁶ < 10²⁸⁵ < 2⁹⁴⁷`, `10²⁸⁵ = (10¹⁵)¹⁹`, and all Table 6 comparisons
  (`main.tex:769-786`).
-/

public section

namespace Papers.arxiv_2211_03662

/-! ### 1. Convolutional Autoencoder Architecture & Parameter Counts (Section 4.1, Table 2) -/

/-- Specification of a 2D convolutional (or transposed-convolutional) layer with bias. -/
@[ext]
structure Conv2DLayer where
  /-- Number of input feature channels. -/
  inChannels : ℕ
  /-- Number of output feature channels (filters). -/
  outChannels : ℕ
  /-- Kernel height. -/
  kernelH : ℕ
  /-- Kernel width. -/
  kernelW : ℕ

/-- Standard trainable parameter count (weights + biases) of a 2D convolutional layer. -/
def conv2dParamCount (L : Conv2DLayer) : ℕ :=
  L.kernelH * L.kernelW * L.inChannels * L.outChannels + L.outChannels

/-- Total trainable parameter count across a list of convolutional layers. -/
def totalParamCount (layers : List Conv2DLayer) : ℕ :=
  (layers.map conv2dParamCount).sum

/-- The three convolutional layers of the proposed encoder (`Conv2d_1`, `Conv2d_2`, `Conv2d_3`,
Table 2, `main.tex:461-466`). -/
def encoderLayers : List Conv2DLayer :=
  [ ⟨3, 128, 3, 3⟩,
    ⟨128, 64, 3, 3⟩,
    ⟨64, 32, 3, 3⟩ ]

/-- The three transposed-convolutional layers of the proposed decoder (`Conv2d_transpose1`,
`Conv2d_transpose2`, `Conv2d_transpose3`, Table 2, `main.tex:472-474`). -/
def decoderLayers : List Conv2DLayer :=
  [ ⟨32, 32, 3, 3⟩,
    ⟨32, 64, 3, 3⟩,
    ⟨64, 3, 3, 3⟩ ]

/-- Exact encoder trainable parameter count (`main.tex:481`): `3,584 + 73,792 + 18,464 = 95,840`.
-/
theorem encoder_trainable_params : totalParamCount encoderLayers = 95840 := by
  decide

/-- Exact decoder trainable parameter count (`main.tex:481`): `9,248 + 18,496 + 1,731 = 29,475`.
-/
theorem decoder_trainable_params : totalParamCount decoderLayers = 29475 := by
  decide

/-- Exact latent vector size (`main.tex:466-471, 481`):
`64 × 96 × 32 = 196,608 = 384 × 512`. -/
theorem latent_vector_size :
    64 * 96 * 32 = 196608 ∧ 384 * 512 = 196608 := by
  decide

/-- Exact `6 : 1` dimensionality compression ratio (`main.tex:481`):
a `512 × 768 × 3` RGB image has `6` times as many scalar entries as the `384 × 512` reduced
grayscale representation. -/
theorem compression_ratio_six :
    512 * 768 * 3 = 6 * (384 * 512) := by
  decide

/-- Explicit flatten/reshape bijection between the `64 × 96 × 32` encoder output tensor and
the `384 × 512` grayscale matrix (Layers 5–10 of Table 2, `main.tex:466-471`). -/
def latentReshapeEquiv : (Fin 64 × Fin 96 × Fin 32) ≃ (Fin 384 × Fin 512) :=
  let e1 : (Fin 64 × Fin 96 × Fin 32) ≃ Fin (64 * (96 * 32)) :=
    (Equiv.prodCongrRight fun _ => finProdFinEquiv).trans finProdFinEquiv
  let e2 : Fin (64 * (96 * 32)) ≃ Fin (384 * 512) := finCongr (by decide)
  (e1.trans e2).trans finProdFinEquiv.symm

/-- Arithmetic check of the two prose dimension typos in `main.tex:452, 481` (`512 × 786 × 3`
and `64 × 92 × 32`) against the consistent Table 2 dimensions (`512 × 768 × 3` and
`64 × 96 × 32`). -/
theorem prose_dimension_discrepancies :
    512 * 786 * 3 ≠ 6 * (384 * 512) ∧ 64 * 92 * 32 ≠ 196608 := by
  decide

/-! ### 2. Differential and Reconstruction Image Metrics (Sections 4.1 & 5.2) -/

/-- Number of Pixels Change Rate (NPCR, normalized to `[0, 1]`; percentage is `100 · npcr`)
between two `P × Q` grayscale images (`main.tex:760`). -/
noncomputable def npcr {P Q : ℕ} (C₁ C₂ : GrayscaleImage P Q) : ℝ :=
  ((Finset.univ.filter fun p : Fin P × Fin Q => C₁ p.1 p.2 ≠ C₂ p.1 p.2).card : ℝ) /
    ((P * Q : ℕ) : ℝ)

/-- Unified Average Changing Intensity (UACI, normalized to `[0, 1]`; percentage is `100 · uaci`)
between two `P × Q` grayscale images (`main.tex:760`). -/
noncomputable def uaci {P Q : ℕ} (C₁ C₂ : GrayscaleImage P Q) : ℝ :=
  (∑ p : Fin P × Fin Q, |((C₁ p.1 p.2).toNat : ℝ) - ((C₂ p.1 p.2).toNat : ℝ)|) /
    (255 * ((P * Q : ℕ) : ℝ))

/-- Mean Squared Error (MSE) between two `P × Q` grayscale images. -/
noncomputable def mse {P Q : ℕ} (I₁ I₂ : GrayscaleImage P Q) : ℝ :=
  (∑ p : Fin P × Fin Q, (((I₁ p.1 p.2).toNat : ℝ) - ((I₂ p.1 p.2).toNat : ℝ)) ^ 2) /
    ((P * Q : ℕ) : ℝ)

/-- Peak Signal-to-Noise Ratio (PSNR, in dB) for 8-bit images with peak value `255`
(`main.tex:518, 548`). -/
noncomputable def psnr {P Q : ℕ} (I₁ I₂ : GrayscaleImage P Q) : ℝ :=
  10 * Real.logb 10 ((255 : ℝ) ^ 2 / mse I₁ I₂)

/-- `npcr` lies in `[0, 1]` for all `P, Q`. -/
theorem npcr_bounds {P Q : ℕ} (C₁ C₂ : GrayscaleImage P Q) :
    0 ≤ npcr C₁ C₂ ∧ npcr C₁ C₂ ≤ 1 := by
  unfold npcr
  constructor
  · positivity
  · by_cases hPQ : P * Q = 0
    · simp [hPQ]
    · have hpos : (0 : ℝ) < ((P * Q : ℕ) : ℝ) := by positivity
      rw [div_le_one hpos]
      have hcard :
          (Finset.univ.filter fun p : Fin P × Fin Q => C₁ p.1 p.2 ≠ C₂ p.1 p.2).card ≤ P * Q := by
        calc (Finset.univ.filter fun p : Fin P × Fin Q => C₁ p.1 p.2 ≠ C₂ p.1 p.2).card
            ≤ (Finset.univ : Finset (Fin P × Fin Q)).card := Finset.card_filter_le _ _
          _ = P * Q := by simp [Fintype.card_prod]
      exact_mod_cast hcard

/-- `npcr` is symmetric in its two image arguments. -/
theorem npcr_symm {P Q : ℕ} (C₁ C₂ : GrayscaleImage P Q) : npcr C₁ C₂ = npcr C₂ C₁ := by
  unfold npcr
  congr 3
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ne_comm

/-- For nonempty images (`P > 0`, `Q > 0`), `npcr C₁ C₂ = 0` iff `C₁ = C₂`. -/
theorem npcr_eq_zero_iff {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (C₁ C₂ : GrayscaleImage P Q) :
    npcr C₁ C₂ = 0 ↔ C₁ = C₂ := by
  have hPQ : ((P * Q : ℕ) : ℝ) ≠ 0 := by positivity
  unfold npcr
  rw [div_eq_zero_iff, or_iff_left hPQ, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i j
    by_contra hne
    exact h (Finset.mem_univ (i, j)) hne
  · rintro rfl p _
    exact not_not.mpr rfl

/-- `uaci` lies in `[0, 1]` for all `P, Q`. -/
theorem uaci_bounds {P Q : ℕ} (C₁ C₂ : GrayscaleImage P Q) :
    0 ≤ uaci C₁ C₂ ∧ uaci C₁ C₂ ≤ 1 := by
  unfold uaci
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · by_cases hPQ : P * Q = 0
    · simp [hPQ]
    · have hpos : (0 : ℝ) < 255 * ((P * Q : ℕ) : ℝ) := by positivity
      rw [div_le_one hpos]
      have hterm : ∀ p : Fin P × Fin Q,
          |((C₁ p.1 p.2).toNat : ℝ) - ((C₂ p.1 p.2).toNat : ℝ)| ≤ 255 := by
        intro p
        have h1 : ((C₁ p.1 p.2).toNat : ℝ) ≤ 255 := by
          have : (C₁ p.1 p.2).toNat < 256 := (C₁ p.1 p.2).isLt
          exact_mod_cast Nat.le_of_lt_succ this
        have h2 : ((C₂ p.1 p.2).toNat : ℝ) ≤ 255 := by
          have : (C₂ p.1 p.2).toNat < 256 := (C₂ p.1 p.2).isLt
          exact_mod_cast Nat.le_of_lt_succ this
        have h10 : (0 : ℝ) ≤ ((C₁ p.1 p.2).toNat : ℝ) := Nat.cast_nonneg _
        have h20 : (0 : ℝ) ≤ ((C₂ p.1 p.2).toNat : ℝ) := Nat.cast_nonneg _
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc ∑ p : Fin P × Fin Q, |((C₁ p.1 p.2).toNat : ℝ) - ((C₂ p.1 p.2).toNat : ℝ)|
          ≤ ∑ _p : Fin P × Fin Q, (255 : ℝ) := Finset.sum_le_sum fun p _ => hterm p
        _ = 255 * ((P * Q : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, mul_comm]

/-- `uaci` is symmetric in its two image arguments. -/
theorem uaci_symm {P Q : ℕ} (C₁ C₂ : GrayscaleImage P Q) : uaci C₁ C₂ = uaci C₂ C₁ := by
  unfold uaci
  congr 1
  refine Finset.sum_congr rfl fun p _ => abs_sub_comm _ _

/-- For nonempty images (`P > 0`, `Q > 0`), `uaci C₁ C₂ = 0` iff `C₁ = C₂`. -/
theorem uaci_eq_zero_iff {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (C₁ C₂ : GrayscaleImage P Q) :
    uaci C₁ C₂ = 0 ↔ C₁ = C₂ := by
  have hden : (255 : ℝ) * ((P * Q : ℕ) : ℝ) ≠ 0 := by positivity
  unfold uaci
  rw [div_eq_zero_iff, or_iff_left hden,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _]
  constructor
  · intro h
    funext i j
    have hij := h (i, j) (Finset.mem_univ _)
    rw [abs_eq_zero, sub_eq_zero] at hij
    exact BitVec.eq_of_toNat_eq (Nat.cast_injective hij)
  · rintro rfl p _
    simp

/-- `mse` is always nonnegative. -/
theorem mse_nonneg {P Q : ℕ} (I₁ I₂ : GrayscaleImage P Q) : 0 ≤ mse I₁ I₂ := by
  unfold mse
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- For nonempty images (`P > 0`, `Q > 0`), `mse I₁ I₂ = 0` iff `I₁ = I₂`. -/
theorem mse_eq_zero_iff {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (I₁ I₂ : GrayscaleImage P Q) :
    mse I₁ I₂ = 0 ↔ I₁ = I₂ := by
  have hden : ((P * Q : ℕ) : ℝ) ≠ 0 := by positivity
  unfold mse
  rw [div_eq_zero_iff, or_iff_left hden,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  constructor
  · intro h
    funext i j
    have hij := h (i, j) (Finset.mem_univ _)
    rw [sq_eq_zero_iff, sub_eq_zero] at hij
    exact BitVec.eq_of_toNat_eq (Nat.cast_injective hij)
  · rintro rfl p _
    simp

/-- Strictly lower positive MSE yields strictly higher PSNR. -/
theorem psnr_strictAnti_mse {P Q : ℕ} {I₁ I₂ J₁ J₂ : GrayscaleImage P Q}
    (h1 : 0 < mse I₁ I₂) (h12 : mse I₁ I₂ < mse J₁ J₂) :
    psnr J₁ J₂ < psnr I₁ I₂ := by
  unfold psnr
  have h2 : 0 < mse J₁ J₂ := h1.trans h12
  have hdiv : (255 : ℝ) ^ 2 / mse J₁ J₂ < (255 : ℝ) ^ 2 / mse I₁ I₂ :=
    div_lt_div_of_pos_left (by positivity) h1 h12
  have hlog : Real.logb 10 ((255 : ℝ) ^ 2 / mse J₁ J₂) <
      Real.logb 10 ((255 : ℝ) ^ 2 / mse I₁ I₂) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hdiv
  linarith

/-! ### 3. Keyspace Comparison Inequalities (Section 5.3, Table 6, `main.tex:768-787`) -/

/-- The reported keyspace `10²⁸⁵` corresponds to `19` independent parameters at IEEE floating-point
precision `10¹⁵` (`main.tex:769`). -/
theorem proposed_keyspace_eq_ieee_pow : (10 : ℕ) ^ 285 = (10 ^ 15) ^ 19 := by
  have h : 285 = 15 * 19 := by decide
  rw [h, pow_mul]

/-- Brute-force threshold comparison (`main.tex:769`): the reported keyspace `10²⁸⁵` strictly
exceeds the `2¹⁰⁰` brute-force threshold. -/
theorem proposed_keyspace_gt_brute_force : (2 : ℕ) ^ 100 < 10 ^ 285 := by
  have h1 : (2 : ℕ) ^ 10 < 10 ^ 4 := by decide
  have h100 : (2 : ℕ) ^ 100 = (2 ^ 10) ^ 10 := by
    have h : 100 = 10 * 10 := by decide
    rw [h, pow_mul]
  have h40 : ((10 : ℕ) ^ 4) ^ 10 = 10 ^ 40 := by
    have h : 40 = 4 * 10 := by decide
    rw [h, pow_mul]
  calc (2 : ℕ) ^ 100 = (2 ^ 10) ^ 10 := h100
    _ < (10 ^ 4) ^ 10 := pow_lt_pow_left₀ h1 (Nat.zero_le _) (by decide)
    _ = 10 ^ 40 := h40
    _ < 10 ^ 285 := pow_lt_pow_right₀ (by decide) (by decide)

/-- Positivity of `a ^ n` for positive `a : ℕ`, polymorphic in `n` to avoid numeral reduction. -/
private theorem nat_pow_pos_of_pos {a : ℕ} (ha : 0 < a) (n : ℕ) : 0 < a ^ n :=
  Nat.pow_pos ha

/-- Helper for `a ^ m < b ^ n → a ^ (m + k) < (b * a) ^ k` when `k = n`. -/
private theorem pow_mul_lt_mul_pow {a b m n : ℕ} (ha : 0 < a) (h : a ^ m < b ^ n) :
    a ^ (m + n) < (b * a) ^ n := by
  rw [pow_add, mul_pow]
  exact Nat.mul_lt_mul_of_pos_right h (nat_pow_pos_of_pos ha n)

/-- Helper for `b ^ n < a ^ m → (b * a) ^ n < a ^ (m + n)`. -/
private theorem mul_pow_lt_pow_add {a b m n : ℕ} (ha : 0 < a) (h : b ^ n < a ^ m) :
    (b * a) ^ n < a ^ (m + n) := by
  rw [pow_add, mul_pow]
  exact Nat.mul_lt_mul_of_pos_right h (nat_pow_pos_of_pos ha n)

/-- Exact binary-exponent bracket for the reported keyspace `10²⁸⁵`:
`2⁹⁴⁶ < 10²⁸⁵ < 2⁹⁴⁷` (roughly `946.75` bits). -/
theorem proposed_keyspace_bit_bounds :
    (2 : ℕ) ^ 946 < 10 ^ 285 ∧ 10 ^ 285 < 2 ^ 947 := by
  have h10 : (10 : ℕ) = 5 * 2 := by decide
  have hlo : (2 : ℕ) ^ 946 < 10 ^ 285 := by
    have hstep : (2 : ℕ) ^ 116 < 5 ^ 50 := by norm_num
    have hpow5 : ((2 : ℕ) ^ 116) ^ 5 < (5 ^ 50) ^ 5 :=
      pow_lt_pow_left₀ hstep (Nat.zero_le _) (by decide)
    have hrem : (2 : ℕ) ^ 81 < 5 ^ 35 := by norm_num
    have hmul : (2 : ℕ) ^ 661 < 5 ^ 285 := by
      have h2eq : (2 : ℕ) ^ 661 = ((2 ^ 116) ^ 5) * 2 ^ 81 := by
        have h : 661 = 116 * 5 + 81 := by decide
        rw [h, pow_add, pow_mul]
      have h5eq : (5 : ℕ) ^ 285 = ((5 ^ 50) ^ 5) * 5 ^ 35 := by
        have h : 285 = 50 * 5 + 35 := by decide
        rw [h, pow_add, pow_mul]
      rw [h2eq, h5eq]
      exact Nat.mul_lt_mul_of_lt_of_lt hpow5 hrem
    have h946 : 946 = 661 + 285 := by decide
    rw [h946, h10]
    exact pow_mul_lt_mul_pow (by decide) hmul
  have hhi : (10 : ℕ) ^ 285 < 2 ^ 947 := by
    have h1 : (5 : ℕ) ^ 96 < 2 ^ 223 := by norm_num
    have h1sq : ((5 : ℕ) ^ 96) ^ 2 < (2 ^ 223) ^ 2 :=
      pow_lt_pow_left₀ h1 (Nat.zero_le _) (by decide)
    have h2 : (5 : ℕ) ^ 93 < 2 ^ 216 := by norm_num
    have hmul : (5 : ℕ) ^ 285 < 2 ^ 662 := by
      have h5eq : (5 : ℕ) ^ 285 = ((5 ^ 96) ^ 2) * 5 ^ 93 := by
        have h : 285 = 96 * 2 + 93 := by decide
        rw [h, pow_add, pow_mul]
      have h2eq : (2 : ℕ) ^ 662 = ((2 ^ 223) ^ 2) * 2 ^ 216 := by
        have h : 662 = 223 * 2 + 216 := by decide
        rw [h, pow_add, pow_mul]
      rw [h5eq, h2eq]
      exact Nat.mul_lt_mul_of_lt_of_lt h1sq h2
    have h947 : 947 = 662 + 285 := by decide
    rw [h947, h10]
    exact mul_pow_lt_pow_add (by decide) hmul
  exact ⟨hlo, hhi⟩

/-- Table 6 keyspace comparisons (`main.tex:784`): `10²⁸⁵` exceeds every baseline keyspace
tabulated in Table 6 (`10⁷⁵`, `10⁹⁶`, `10¹⁶⁸`, `10¹⁷⁰`). -/
theorem proposed_keyspace_gt_table6 :
    (10 : ℕ) ^ 75 < 10 ^ 285 ∧ (10 : ℕ) ^ 96 < 10 ^ 285 ∧
      (10 : ℕ) ^ 168 < 10 ^ 285 ∧ (10 : ℕ) ^ 170 < 10 ^ 285 :=
  ⟨pow_lt_pow_right₀ (by decide) (by decide),
    pow_lt_pow_right₀ (by decide) (by decide),
    pow_lt_pow_right₀ (by decide) (by decide),
    pow_lt_pow_right₀ (by decide) (by decide)⟩

/-- Concrete non-vacuity witness for NPCR, UACI, and MSE on distinct `2 × 2` grayscale images. -/
theorem imageMetrics_nonvacuity :
    ∃ (I₁ I₂ : GrayscaleImage 2 2),
      0 < npcr I₁ I₂ ∧ 0 < uaci I₁ I₂ ∧ 0 < mse I₁ I₂ := by
  let I₁ : GrayscaleImage 2 2 := fun _ _ => 0#8
  let I₂ : GrayscaleImage 2 2 := fun i j => if i = 0 ∧ j = 0 then 255#8 else 0#8
  have hne : I₁ ≠ I₂ := by
    intro h
    have h00 : I₁ 0 0 = I₂ 0 0 := congrFun (congrFun h 0) 0
    have : (0#8 : BitVec 8) ≠ 255#8 := by decide
    exact this h00
  have hnpcr : 0 < npcr I₁ I₂ :=
    lt_of_le_of_ne (npcr_bounds I₁ I₂).1 fun h =>
      hne ((npcr_eq_zero_iff (by omega) (by omega) I₁ I₂).mp h.symm)
  have huaci : 0 < uaci I₁ I₂ :=
    lt_of_le_of_ne (uaci_bounds I₁ I₂).1 fun h =>
      hne ((uaci_eq_zero_iff (by omega) (by omega) I₁ I₂).mp h.symm)
  have hmse : 0 < mse I₁ I₂ :=
    lt_of_le_of_ne (mse_nonneg I₁ I₂) fun h =>
      hne ((mse_eq_zero_iff (by omega) (by omega) I₁ I₂).mp h.symm)
  exact ⟨I₁, I₂, hnpcr, huaci, hmse⟩

end Papers.arxiv_2211_03662
