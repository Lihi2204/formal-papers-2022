module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Shariatzadeh, Mohammad Javad Rostami,
   Mahdi Eftekhari, "An Adaptive Image Encryption Scheme Guided by Fuzzy Models",
   arXiv:2208.07825, https://arxiv.org/abs/2208.07825, DOI:
   https://doi.org/10.22111/IJFS.2023.7876. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Entropy
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2208_07825.PhaseOne

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Security Metrics: Entropy, Pixel Correlation, NPCR, and UACI

This module formalizes the mathematical security evaluation metrics in Section 4 of
Shariatzadeh, Rostami, and Eftekhari, *"An Adaptive Image Encryption Scheme Guided by
Fuzzy Models"* (`arXiv:2208.07825`):

- **Section 4.3 (Information Entropy, Eq. 6, `main.tex:572-579`)**: Defined on the empirical pixel
  PMF using `Cslib.Probability.PMF.entropy` from `CslibFrontier.Probability.Entropy`, proving the
  paper's exact maximum entropy bound `0 ≤ H ≤ 8` (`main.tex:578`), equality `H = 8` for uniform
  histograms, zero entropy for constant images, and invariance under pixel shuffling and constant
  XOR masks.
- **Section 4.4 (Correlation of Adjacent Pixels, Eq. 7 `eq:corr`, `main.tex:707-720`)**: Sample
  mean `E_x`, variance `D_x`, covariance `cov(x, y)`, and Pearson correlation `r_{xy}`, with
  Cauchy–Schwarz bound `|r_{xy}| ≤ 1`, symmetry, self-correlation `1`, and affine invariance.
- **Section 4.5 (Differential Attack Metrics, Eq. 8 `eq:npcr` & Eq. 9, `main.tex:784-807`)**:
  `NPCR` (built directly on Mathlib's `hammingDist`) and `UACI`, proving metric axioms, `[0, 1]`
  bounds, the sharp two-sided inequality `NPCR / 255 ≤ UACI ≤ NPCR`, and invariance under pixel
  shuffling and keystream XOR.

## Main definitions

- `pixelPMF`, `imageEntropy`: empirical pixel distribution and Shannon entropy (Eq. 6).
- `pixelIntensity`, `sampleMean`, `sampleVariance`, `sampleCovariance`, `pearsonCorr`:
  adjacent-pixel correlation statistics (Eq. 7).
- `npcr`, `uaci`, `npcrGrid`, `uaciGrid`: differential attack resistance metrics (Eq. 8 & Eq. 9).

## Main results

- `imageEntropy_eq_paper_formula`, `imageEntropy_nonneg`, `imageEntropy_le_eight`,
  `imageEntropy_const`, `imageEntropy_eq_eight_of_uniform`, `imageEntropy_pixelShuffle`,
  `imageEntropy_xorWithMask_const`.
- `sampleVariance_nonneg`, `sampleVariance_eq_zero_iff_const`,
  `sq_sampleCovariance_le_mul_sampleVariance`, `abs_pearsonCorr_le_one`, `pearsonCorr_self`,
  `pearsonCorr_comm`, `pearsonCorr_add_const_left`, `pearsonCorr_const_mul_left`.
- `npcr_eq_sum`, `npcr_nonneg`, `npcr_le_one`, `npcr_comm`, `npcr_triangle`, `npcr_eq_zero_iff`,
  `uaci_nonneg`, `uaci_le_one`, `uaci_comm`, `uaci_triangle`, `uaci_eq_zero_iff`,
  `npcr_div_255_le_uaci`, `uaci_le_npcr`, `npcr_pixelShuffle`, `uaci_pixelShuffle`,
  `npcr_xorWithMask`.
-/

public section

namespace Papers.arxiv_2208_07825

open Cslib

/-! ### Section 4.3: Information Entropy (Eq. 6, `main.tex:572-579`) -/

/-- Empirical gray-level probability distribution `P(S_i)` of a nonempty `L`-pixel grayscale image
(`main.tex:575-578`). -/
noncomputable def pixelPMF {L : ℕ} [NeZero L] (img : FlatImage L) : PMF Pixel :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin L)).map img

/-- Shannon information entropy `H(s)` (in bits) of a nonempty grayscale image (`main.tex:575`,
Eq. 6), reusing `Cslib.Probability.PMF.entropy`. -/
noncomputable def imageEntropy {L : ℕ} [NeZero L] (img : FlatImage L) : ℝ :=
  Cslib.Probability.PMF.entropy (pixelPMF img)

/-- Exact 1:1 match with Eq. 6 (`main.tex:575`):
`H(s) = ∑_{i=0}^{255} P(S_i) log₂(1 / P(S_i))`. -/
theorem imageEntropy_eq_paper_formula {L : ℕ} [NeZero L] (img : FlatImage L) :
    imageEntropy img =
      ∑ s : Pixel, (pixelPMF img s).toReal * Real.logb 2 (1 / (pixelPMF img s).toReal) := by
  unfold imageEntropy
  rw [Cslib.Probability.PMF.entropy_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Real.negMulLog_def, Real.logb, one_div, Real.log_inv]
  ring

/-- Image information entropy is always nonnegative. -/
theorem imageEntropy_nonneg {L : ℕ} [NeZero L] (img : FlatImage L) :
    0 ≤ imageEntropy img :=
  Cslib.Probability.PMF.entropy_nonneg (pixelPMF img)

/-- Maximum entropy theorem (`main.tex:578`): for any nonempty 8-bit grayscale image,
`H(s) ≤ 8`. -/
theorem imageEntropy_le_eight {L : ℕ} [NeZero L] (img : FlatImage L) :
    imageEntropy img ≤ 8 := by
  have hle := Cslib.Probability.PMF.entropy_le_log_card (pixelPMF img)
  have hcard : (Fintype.card Pixel : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by
    have hc : Fintype.card Pixel = 2 ^ 8 := BitString.card
    exact_mod_cast hc
  have hlog : Real.logb 2 (Fintype.card Pixel) = 8 := by
    rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  simpa only [imageEntropy, hlog] using hle

/-- A constant (uniformly colored) image has zero information entropy. -/
theorem imageEntropy_const {L : ℕ} [NeZero L] (p : Pixel) :
    imageEntropy (fun _ : Fin L ↦ p) = 0 := by
  have hpmf : pixelPMF (fun _ : Fin L ↦ p) = PMF.pure p := by
    unfold pixelPMF
    exact PMF.map_const (Cslib.Probability.PMF.uniformOfFintype (Fin L)) p
  rw [imageEntropy, hpmf, Cslib.Probability.PMF.entropy_pure]

/-- Any image whose pixel assignment is a bijection with all `256` gray levels has the uniform
pixel distribution `PMF.uniformOfFintype Pixel`. -/
theorem pixelPMF_eq_uniform_of_bijective {L : ℕ} [NeZero L] (img : FlatImage L)
    (hbij : Function.Bijective img) :
    pixelPMF img = Cslib.Probability.PMF.uniformOfFintype Pixel := by
  let e : Fin L ≃ Pixel := Equiv.ofBijective img hbij
  have hcard : Fintype.card (Fin L) = Fintype.card Pixel := Fintype.card_congr e
  unfold pixelPMF
  ext p
  change ((Cslib.Probability.PMF.uniformOfFintype (Fin L)).map e) p = _
  rw [Cslib.Probability.PMF.map_equiv_apply]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, hcard]

/-- An image with a perfectly uniform 256-level histogram attains the maximum entropy `8`
(`main.tex:578`). -/
theorem imageEntropy_eq_eight_of_uniform {L : ℕ} [NeZero L] (img : FlatImage L)
    (hunif : pixelPMF img = Cslib.Probability.PMF.uniformOfFintype Pixel) :
    imageEntropy img = 8 := by
  rw [imageEntropy, hunif, Cslib.Probability.PMF.entropy_uniform]
  have hcard : (Fintype.card Pixel : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by
    have hc : Fintype.card Pixel = 2 ^ 8 := BitString.card
    exact_mod_cast hc
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- Pixel shuffling preserves the empirical gray-level histogram (`pixelPMF`). -/
theorem pixelPMF_pixelShuffle {L : ℕ} [NeZero L] (σ : Equiv.Perm (Fin L)) (img : FlatImage L) :
    pixelPMF (pixelShuffle σ img) = pixelPMF img := by
  unfold pixelPMF
  have hcomp : pixelShuffle σ img = img ∘ σ := by
    funext i
    exact pixelShuffle_apply σ img i
  rw [hcomp, ← PMF.map_comp]
  have hmap :
      (Cslib.Probability.PMF.uniformOfFintype (Fin L)).map σ =
        Cslib.Probability.PMF.uniformOfFintype (Fin L) := by
    ext i
    rw [Cslib.Probability.PMF.map_equiv_apply]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [hmap]

/-- Pixel shuffling leaves image information entropy completely invariant. -/
theorem imageEntropy_pixelShuffle {L : ℕ} [NeZero L] (σ : Equiv.Perm (Fin L)) (img : FlatImage L) :
    imageEntropy (pixelShuffle σ img) = imageEntropy img := by
  unfold imageEntropy
  rw [pixelPMF_pixelShuffle]

/-- XORing every pixel with the same constant byte preserves image information entropy. -/
theorem imageEntropy_xorWithMask_const {L : ℕ} [NeZero L] (c : Pixel) (img : FlatImage L) :
    imageEntropy (xorWithMask (fun _ ↦ c) img) = imageEntropy img := by
  unfold imageEntropy pixelPMF
  have hcomp : xorWithMask (fun _ ↦ c) img = (fun p : Pixel ↦ p + c) ∘ img := by
    funext i
    exact xorWithMask_apply (fun _ ↦ c) img i
  rw [hcomp, ← PMF.map_comp]
  refine Cslib.Probability.PMF.entropy_map_of_injective _ ?_
  intro a b hab
  have h := congrArg (· + c) hab
  simpa only [BitString.add_cancel_right] using h

/-! ### Section 4.4: Correlation of Adjacent Pixels (Eq. 7 `eq:corr`, `main.tex:707-720`) -/

/-- Real-valued gray-level intensity of an 8-bit pixel in `{0, …, 255}`. -/
def pixelIntensity (p : Pixel) : ℝ :=
  (bi2de p : ℝ)

/-- Sample mean `E_x = (1 / N) ∑_{i=1}^N x_i` (`main.tex:714`). -/
noncomputable def sampleMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, x i) / (N : ℝ)

/-- Sample variance `D_x = (1 / N) ∑_{i=1}^N (x_i - E_x)^2` (`main.tex:716`). -/
noncomputable def sampleVariance {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (x i - sampleMean x) ^ 2) / (N : ℝ)

/-- Sample covariance `cov(x, y) = (1 / N) ∑_{i=1}^N (x_i - E_x)(y_i - E_y)` (`main.tex:718`). -/
noncomputable def sampleCovariance {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)) / (N : ℝ)

/-- Pearson correlation coefficient `r_{xy} = cov(x, y) / √(D_x D_y)` (`main.tex:712`, Eq. 7). -/
noncomputable def pearsonCorr {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  sampleCovariance x y / Real.sqrt (sampleVariance x * sampleVariance y)

/-- Sample variance is always nonnegative. -/
theorem sampleVariance_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ sampleVariance x := by
  unfold sampleVariance
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

/-- Sample variance of a nonempty sequence vanishes iff all entries are equal. -/
theorem sampleVariance_eq_zero_iff_const {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    sampleVariance x = 0 ↔ ∀ i j : Fin N, x i = x j := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  unfold sampleVariance
  rw [div_eq_zero_iff, or_iff_left hN.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  constructor
  · intro h i j
    have hi : x i - sampleMean x = 0 := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    have hj : x j - sampleMean x = 0 := sq_eq_zero_iff.mp (h j (Finset.mem_univ j))
    linarith
  · intro h i _
    have hmean : sampleMean x = x i := by
      unfold sampleMean
      have hsum : ∑ j : Fin N, x j = ∑ _j : Fin N, x i :=
        Finset.sum_congr rfl fun j _ ↦ h j i
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN.ne']
    rw [hmean, sub_self, zero_pow (by decide : 2 ≠ 0)]

/-- Symmetry of sample covariance. -/
theorem sampleCovariance_comm {N : ℕ} (x y : Fin N → ℝ) :
    sampleCovariance x y = sampleCovariance y x := by
  unfold sampleCovariance
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Self-covariance equals sample variance. -/
theorem sampleCovariance_self {N : ℕ} (x : Fin N → ℝ) :
    sampleCovariance x x = sampleVariance x := by
  unfold sampleCovariance sampleVariance
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm

/-- Cauchy–Schwarz inequality for sample covariance and variance:
`cov(x, y)² ≤ D_x · D_y`. -/
theorem sq_sampleCovariance_le_mul_sampleVariance {N : ℕ} (x y : Fin N → ℝ) :
    (sampleCovariance x y) ^ 2 ≤ sampleVariance x * sampleVariance y := by
  by_cases hN : N = 0
  · subst hN
    simp only [sampleCovariance, sampleVariance, Nat.cast_zero, div_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    unfold sampleCovariance sampleVariance
    rw [div_pow, div_mul_div_comm, ← sq]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ x i - sampleMean x) (fun i ↦ y i - sampleMean y)

/-- Boundedness of the Pearson correlation coefficient (`main.tex:712`):
whenever `D_x > 0` and `D_y > 0`, `|r_{xy}| ≤ 1`. -/
theorem abs_pearsonCorr_le_one {N : ℕ} (x y : Fin N → ℝ)
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    |pearsonCorr x y| ≤ 1 := by
  have hprod : 0 < sampleVariance x * sampleVariance y := mul_pos hx hy
  have hsqrt : 0 < Real.sqrt (sampleVariance x * sampleVariance y) := Real.sqrt_pos.mpr hprod
  unfold pearsonCorr
  rw [abs_div, abs_of_pos hsqrt, div_le_one hsqrt]
  have hcs := sq_sampleCovariance_le_mul_sampleVariance x y
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

/-- Symmetry of Pearson correlation: `r_{xy} = r_{yx}`. -/
theorem pearsonCorr_comm {N : ℕ} (x y : Fin N → ℝ) :
    pearsonCorr x y = pearsonCorr y x := by
  unfold pearsonCorr
  rw [sampleCovariance_comm, mul_comm (sampleVariance x)]

/-- Any non-constant pixel sequence has unit self-correlation `r_{xx} = 1`. -/
theorem pearsonCorr_self {N : ℕ} (x : Fin N → ℝ) (hx : 0 < sampleVariance x) :
    pearsonCorr x x = 1 := by
  unfold pearsonCorr
  rw [sampleCovariance_self, Real.sqrt_mul_self hx.le, div_self hx.ne']

private theorem sampleMean_add_const {N : ℕ} [NeZero N] (x : Fin N → ℝ) (c : ℝ) :
    sampleMean (fun i ↦ x i + c) = sampleMean x + c := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  unfold sampleMean
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, add_div, mul_div_cancel_left₀ c hN.ne']

private theorem sampleVariance_add_const {N : ℕ} [NeZero N] (x : Fin N → ℝ) (c : ℝ) :
    sampleVariance (fun i ↦ x i + c) = sampleVariance x := by
  unfold sampleVariance
  rw [sampleMean_add_const]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem sampleCovariance_add_const_left {N : ℕ} [NeZero N] (x y : Fin N → ℝ) (c : ℝ) :
    sampleCovariance (fun i ↦ x i + c) y = sampleCovariance x y := by
  unfold sampleCovariance
  rw [sampleMean_add_const]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Shift invariance of Pearson correlation in the first variable. -/
theorem pearsonCorr_add_const_left {N : ℕ} [NeZero N] (x y : Fin N → ℝ) (c : ℝ) :
    pearsonCorr (fun i ↦ x i + c) y = pearsonCorr x y := by
  unfold pearsonCorr
  rw [sampleCovariance_add_const_left, sampleVariance_add_const]

/-- Positive scaling invariance of Pearson correlation in the first variable. -/
theorem pearsonCorr_const_mul_left {N : ℕ} (x y : Fin N → ℝ) {c : ℝ} (hc : 0 < c) :
    pearsonCorr (fun i ↦ c * x i) y = pearsonCorr x y := by
  have hmean : sampleMean (fun i ↦ c * x i) = c * sampleMean x := by
    unfold sampleMean
    rw [← Finset.mul_sum, mul_div_assoc]
  have hvar : sampleVariance (fun i ↦ c * x i) = c ^ 2 * sampleVariance x := by
    unfold sampleVariance
    rw [hmean, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcov : sampleCovariance (fun i ↦ c * x i) y = c * sampleCovariance x y := by
    unfold sampleCovariance
    rw [hmean, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  unfold pearsonCorr
  rw [hcov, hvar, mul_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [mul_div_mul_left _ _ hc.ne']

/-! ### Section 4.5: Differential Attack Metrics — NPCR & UACI (Eqs. 8–9, `main.tex:784-807`) -/

/-- Number of Pixel Change Rate `NPCR(C₁, C₂)` on flattened `L`-pixel images (`main.tex:790-796`,
Eq. 8), built directly on Mathlib's `hammingDist`. -/
noncomputable def npcr {L : ℕ} (c₁ c₂ : FlatImage L) : ℝ :=
  (hammingDist c₁ c₂ : ℝ) / (L : ℝ)

/-- Unified Averaged Changed Intensity `UACI(C₁, C₂)` on flattened `L`-pixel images
(`main.tex:805`, Eq. 9). -/
noncomputable def uaci {L : ℕ} (c₁ c₂ : FlatImage L) : ℝ :=
  (∑ i : Fin L, |(bi2de (c₁ i) : ℝ) - (bi2de (c₂ i) : ℝ)| / 255) / (L : ℝ)

/-- 2D grid version of `NPCR` (`main.tex:790`). -/
noncomputable def npcrGrid {M N : ℕ} (c₁ c₂ : GridImage M N) : ℝ :=
  npcr (flattenImage c₁) (flattenImage c₂)

/-- 2D grid version of `UACI` (`main.tex:805`). -/
noncomputable def uaciGrid {M N : ℕ} (c₁ c₂ : GridImage M N) : ℝ :=
  uaci (flattenImage c₁) (flattenImage c₂)

/-- Exact 1:1 sum formula matching Eq. 8 (`main.tex:790-796`). -/
theorem npcr_eq_sum {L : ℕ} (c₁ c₂ : FlatImage L) :
    npcr c₁ c₂ = (∑ i : Fin L, if c₁ i = c₂ i then (0 : ℝ) else 1) / (L : ℝ) := by
  unfold npcr
  congr 1
  rw [hammingDist, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : c₁ i = c₂ i
  · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, Nat.cast_zero]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, Nat.cast_one]

/-- `NPCR` is nonnegative. -/
theorem npcr_nonneg {L : ℕ} (c₁ c₂ : FlatImage L) : 0 ≤ npcr c₁ c₂ := by
  unfold npcr
  positivity

/-- `NPCR` is bounded above by `1`. -/
theorem npcr_le_one {L : ℕ} (c₁ c₂ : FlatImage L) : npcr c₁ c₂ ≤ 1 := by
  by_cases hL : L = 0
  · subst hL
    simp only [npcr, Nat.cast_zero, div_zero, zero_le_one]
  · have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    unfold npcr
    rw [div_le_one hLpos]
    have hle : hammingDist c₁ c₂ ≤ Fintype.card (Fin L) := hammingDist_le_card_fintype
    rw [Fintype.card_fin] at hle
    exact_mod_cast hle

/-- `NPCR(C, C) = 0`. -/
theorem npcr_self {L : ℕ} (c : FlatImage L) : npcr c c = 0 := by
  simp only [npcr, hammingDist_self, Nat.cast_zero, zero_div]

/-- Symmetry `NPCR(C₁, C₂) = NPCR(C₂, C₁)`. -/
theorem npcr_comm {L : ℕ} (c₁ c₂ : FlatImage L) : npcr c₁ c₂ = npcr c₂ c₁ := by
  simp only [npcr, hammingDist_comm]

/-- Triangle inequality for `NPCR`. -/
theorem npcr_triangle {L : ℕ} (c₁ c₂ c₃ : FlatImage L) :
    npcr c₁ c₃ ≤ npcr c₁ c₂ + npcr c₂ c₃ := by
  unfold npcr
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg L)
  have htri : hammingDist c₁ c₃ ≤ hammingDist c₁ c₂ + hammingDist c₂ c₃ :=
    hammingDist_triangle c₁ c₂ c₃
  exact_mod_cast htri

/-- On a nonempty image, `NPCR(C₁, C₂) = 0 ↔ C₁ = C₂`. -/
theorem npcr_eq_zero_iff {L : ℕ} [NeZero L] (c₁ c₂ : FlatImage L) :
    npcr c₁ c₂ = 0 ↔ c₁ = c₂ := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  unfold npcr
  rw [div_eq_zero_iff, or_iff_left hL.ne', Nat.cast_eq_zero, hammingDist_eq_zero]

/-- Exact 1:1 sum formula matching Eq. 9 (`main.tex:805`). -/
theorem uaci_eq_sum {L : ℕ} (c₁ c₂ : FlatImage L) :
    uaci c₁ c₂ = (∑ i : Fin L, |(bi2de (c₁ i) : ℝ) - (bi2de (c₂ i) : ℝ)| / 255) / (L : ℝ) := by
  rfl

/-- `UACI` is nonnegative. -/
theorem uaci_nonneg {L : ℕ} (c₁ c₂ : FlatImage L) : 0 ≤ uaci c₁ c₂ := by
  unfold uaci
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity) (Nat.cast_nonneg L)

/-- `UACI(C, C) = 0`. -/
theorem uaci_self {L : ℕ} (c : FlatImage L) : uaci c c = 0 := by
  simp only [uaci, sub_self, abs_zero, zero_div, Finset.sum_const_zero]

/-- Symmetry `UACI(C₁, C₂) = UACI(C₂, C₁)`. -/
theorem uaci_comm {L : ℕ} (c₁ c₂ : FlatImage L) : uaci c₁ c₂ = uaci c₂ c₁ := by
  unfold uaci
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_sub_comm]

/-- Triangle inequality for `UACI`. -/
theorem uaci_triangle {L : ℕ} (c₁ c₂ c₃ : FlatImage L) :
    uaci c₁ c₃ ≤ uaci c₁ c₂ + uaci c₂ c₃ := by
  unfold uaci
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg L)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num : (0 : ℝ) ≤ 255)
  exact abs_sub_le (bi2de (c₁ i) : ℝ) (bi2de (c₂ i) : ℝ) (bi2de (c₃ i) : ℝ)

/-- Sharp upper comparison `UACI(C₁, C₂) ≤ NPCR(C₁, C₂)`. -/
theorem uaci_le_npcr {L : ℕ} (c₁ c₂ : FlatImage L) : uaci c₁ c₂ ≤ npcr c₁ c₂ := by
  rw [uaci, npcr_eq_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg L)
  by_cases h : c₁ i = c₂ i
  · simp only [h, sub_self, abs_zero, zero_div, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]
    rw [div_le_one (by norm_num : (0 : ℝ) < 255)]
    have h1 : bi2de (c₁ i) ≤ 255 := Nat.lt_succ_iff.mp (bi2de_lt (c₁ i))
    have h2 : bi2de (c₂ i) ≤ 255 := Nat.lt_succ_iff.mp (bi2de_lt (c₂ i))
    have h1' : (bi2de (c₁ i) : ℝ) ≤ 255 := by exact_mod_cast h1
    have h2' : (bi2de (c₂ i) : ℝ) ≤ 255 := by exact_mod_cast h2
    have h10 : (0 : ℝ) ≤ bi2de (c₁ i) := Nat.cast_nonneg _
    have h20 : (0 : ℝ) ≤ bi2de (c₂ i) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith

/-- `UACI` is bounded above by `1`. -/
theorem uaci_le_one {L : ℕ} (c₁ c₂ : FlatImage L) : uaci c₁ c₂ ≤ 1 :=
  (uaci_le_npcr c₁ c₂).trans (npcr_le_one c₁ c₂)

/-- Sharp lower comparison `NPCR(C₁, C₂) / 255 ≤ UACI(C₁, C₂)`. -/
theorem npcr_div_255_le_uaci {L : ℕ} (c₁ c₂ : FlatImage L) :
    npcr c₁ c₂ / 255 ≤ uaci c₁ c₂ := by
  rw [npcr_eq_sum, uaci, div_right_comm, Finset.sum_div]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg L)
  refine div_le_div_of_nonneg_right ?_ (by norm_num : (0 : ℝ) ≤ 255)
  by_cases h : c₁ i = c₂ i
  · simp only [h, ↓reduceIte, sub_self, abs_zero, le_refl]
  · simp only [h, ↓reduceIte]
    have hne : bi2de (c₁ i) ≠ bi2de (c₂ i) := fun heq ↦ h (bi2de_injective heq)
    have hge : (1 : ℝ) ≤ |(bi2de (c₁ i) : ℝ) - (bi2de (c₂ i) : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsucc : bi2de (c₁ i) + 1 ≤ bi2de (c₂ i) := hlt
        have hsucc' : (bi2de (c₁ i) : ℝ) + 1 ≤ (bi2de (c₂ i) : ℝ) := by exact_mod_cast hsucc
        rw [abs_of_neg (by linarith)]
        linarith
      · have hsucc : bi2de (c₂ i) + 1 ≤ bi2de (c₁ i) := hgt
        have hsucc' : (bi2de (c₂ i) : ℝ) + 1 ≤ (bi2de (c₁ i) : ℝ) := by exact_mod_cast hsucc
        rw [abs_of_pos (by linarith)]
        linarith
    exact hge

/-- On a nonempty image, `UACI(C₁, C₂) = 0 ↔ C₁ = C₂`. -/
theorem uaci_eq_zero_iff {L : ℕ} [NeZero L] (c₁ c₂ : FlatImage L) :
    uaci c₁ c₂ = 0 ↔ c₁ = c₂ := by
  constructor
  · intro h
    have hle : npcr c₁ c₂ / 255 ≤ 0 := h ▸ npcr_div_255_le_uaci c₁ c₂
    have hnp : npcr c₁ c₂ ≤ 0 := by linarith
    have heq : npcr c₁ c₂ = 0 := le_antisymm hnp (npcr_nonneg c₁ c₂)
    exact (npcr_eq_zero_iff c₁ c₂).mp heq
  · intro h
    subst h
    exact uaci_self c₁

/-- `NPCR` is invariant under pixel shuffling. -/
theorem npcr_pixelShuffle {L : ℕ} (σ : Equiv.Perm (Fin L)) (c₁ c₂ : FlatImage L) :
    npcr (pixelShuffle σ c₁) (pixelShuffle σ c₂) = npcr c₁ c₂ := by
  rw [npcr_eq_sum, npcr_eq_sum]
  congr 1
  simp only [pixelShuffle_apply]
  exact Equiv.sum_comp σ (fun i ↦ if c₁ i = c₂ i then (0 : ℝ) else 1)

/-- `UACI` is invariant under pixel shuffling. -/
theorem uaci_pixelShuffle {L : ℕ} (σ : Equiv.Perm (Fin L)) (c₁ c₂ : FlatImage L) :
    uaci (pixelShuffle σ c₁) (pixelShuffle σ c₂) = uaci c₁ c₂ := by
  unfold uaci
  congr 1
  simp only [pixelShuffle_apply]
  exact Equiv.sum_comp σ (fun i ↦ |(bi2de (c₁ i) : ℝ) - (bi2de (c₂ i) : ℝ)| / 255)

/-- `NPCR` is invariant under XORing both images with the same byte mask. -/
theorem npcr_xorWithMask {L : ℕ} (mask c₁ c₂ : FlatImage L) :
    npcr (xorWithMask mask c₁) (xorWithMask mask c₂) = npcr c₁ c₂ := by
  rw [npcr_eq_sum, npcr_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : xorWithMask mask c₁ i = xorWithMask mask c₂ i ↔ c₁ i = c₂ i := by
    constructor
    · intro h
      have h' := congrArg (· + mask i) h
      simpa only [xorWithMask_apply, BitString.add_cancel_right] using h'
    · intro h
      simp only [xorWithMask_apply, h]
  by_cases hc : c₁ i = c₂ i
  · simp only [hc, hiff.mpr hc, ↓reduceIte]
  · simp only [hc, mt hiff.mp hc, ↓reduceIte]

end Papers.arxiv_2208_07825
