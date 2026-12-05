module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinod Patidar, Gurpreet Kaur, "A novel
   conservative chaos driven dynamic DNA coding for image encryption", arXiv:2207.05475,
   https://arxiv.org/abs/2207.05475, DOI: https://doi.org/10.3389/fams.2022.1100839. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.Analysis.Fourier.ZModProd
public import CslibFrontier.Probability.ChiSquare
public import CslibFrontier.Probability.Entropy
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2207_05475.DNACoding

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Performance and Security Analysis Metrics (Section 3)

Formalizes the mathematical definitions, identities, bounds, and formalization notes for the
quantitative performance and security metrics in Section 3 of Patidar and Kaur, *"A novel
conservative chaos driven dynamic DNA coding for image encryption"*
(`arXiv:2207.05475`, `paper.md:209-550`), reusing canonical upstream carriers:

* `Mathlib.InformationTheory.Hamming` (`hammingDist`) for DNA Hamming distance (`HD`) and
  pixel-change metrics (`NPCR` / `KS1` / `FPR`);
* `CslibFrontier.Probability.Entropy` (`Cslib.Probability.PMF.entropy`) for global and local
  Shannon information entropy (`Section 3.5`);
* `CslibFrontier.Probability.ChiSquare` (`Cslib.Probability.PMF.chiSquare`) and
  `Cslib.Probability.StatisticalDistance` (`dist`) for histogram $\chi^2$ and Deviation from
  Ideality (`Section 3.1`);
* `CslibFrontier.Foundations.Analysis.Fourier.ZModProd` (`ZMod.dftProd`, Parseval's identity)
  for 2D Spectral Distortion (`Section 3.6`).

## Main definitions

* `Papers.arxiv_2207_05475.pixelCount`, `pixelPMF`, `IsUniformHistogram`: empirical image
  histogram and pixel probability mass function.
* `Papers.arxiv_2207_05475.chiSquareHist`, `histVar`, `literalDI`, `repairedDI`,
  `maxDeviation`, `irregularDeviation`: Section 3.1 histogram uniformity and deviation metrics.
* `Papers.arxiv_2207_05475.dnaHammingDist`, `baseRatio`, `fixedPointRatio`: Sections 3.2–3.3.
* `Papers.arxiv_2207_05475.pearsonCorr`: Section 3.4 Pearson correlation coefficient.
* `Papers.arxiv_2207_05475.globalEntropy`, `flattenBlocks`, `localEntropy`: Section 3.5.
* `Papers.arxiv_2207_05475.mae`, `mse`, `psnr`, `spectralDistortion`, `ssim`, `fsim`:
  Section 3.6 perceptual quality metrics.
* `Papers.arxiv_2207_05475.npcr`, `uaci`, `ks1`, `ks2`: Sections 3.7–3.8 sensitivity metrics.

## Main results

* `Papers.arxiv_2207_05475.chiSquareHist_eq_mul_pmfChiSquare`, `chiSquareHist_eq_zero_iff`,
  `chiSquareHist_const`, `histVar_eq_scale_chiSquareHist`: exact histogram $\chi^2$ and
  variance characterization (`paper.md:234-256`).
* `Papers.arxiv_2207_05475.literalDI_eq_zero`, `repairedDI_eq_two_mul_dist`,
  `repairedDI_le_sqrt_chiSquare`: Section 3.1(ii) formalization note proving the literal
  absolute-value-free `DI` formula (`paper.md:263`) vanishes identically on every image,
  together with the repaired absolute-value `DI` and its $\chi^2$ upper bound.
* `Papers.arxiv_2207_05475.dnaHammingDist_encodeImage_rule_independent`, `sum_baseRatio`,
  `fixedPointRatio_add_npcr`: Sections 3.2–3.3 and 3.7 exact identities.
* `Papers.arxiv_2207_05475.abs_pearsonCorr_le_one`, `pearsonCorr_self`: Section 3.4 bounds.
* `Papers.arxiv_2207_05475.globalEntropy_const`, `globalEntropy_uniform`,
  `globalEntropy_le_eight`, `localEntropy_le_globalEntropy`: Section 3.5 exact entropy values
  and local-vs-global concavity bound (`paper.md:398, 418`).
* `Papers.arxiv_2207_05475.mae_sq_le_mse`, `spectralDistortion_le_mul_sqrt_mse`,
  `ssim_self`, `abs_ssim_le_one`, `fsim_self`, `fsim_le_one`: Section 3.6 perceptual bounds.
-/

public section

namespace Papers.arxiv_2207_05475

open Finset InformationTheory.Coding
open scoped Cslib.Probability.PMF ENNReal

/-! ### Section 3.1: Histogram analysis ($\chi^2$, HistVar, DI, MD, ID) -/

private lemma card_bitVec8 : Fintype.card (BitVec 8) = 256 := by
  rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
  norm_num

private lemma card_bitVec8_real : (Fintype.card (BitVec 8) : ℝ) = 256 := by
  rw [card_bitVec8]
  norm_num

/-- Number of pixels in image `I` having 8-bit intensity `v`. -/
def pixelCount {L : ℕ} (I : Fin L → BitVec 8) (v : BitVec 8) : ℕ :=
  (Finset.univ.filter fun k : Fin L ↦ I k = v).card

/-- Filter cardinality formula for `pixelCount`. -/
theorem pixelCount_eq_card_filter {L : ℕ} (I : Fin L → BitVec 8) (v : BitVec 8) :
    pixelCount I v = (Finset.univ.filter fun k : Fin L ↦ I k = v).card := by
  rfl

/-- The histogram counts over all 256 intensity levels sum to the total number of pixels `L`. -/
theorem sum_pixelCount {L : ℕ} (I : Fin L → BitVec 8) :
    ∑ v : BitVec 8, pixelCount I v = L := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin L))) (t := (Finset.univ : Finset (BitVec 8)))
    (f := I) (fun _ _ ↦ mem_univ _)
  simpa [pixelCount] using h.symm

/-- Predicate stating that image `I` has a perfectly uniform 256-level histogram
(`f_v = L / 256` for every intensity `v : BitVec 8`). -/
def IsUniformHistogram {L : ℕ} (I : Fin L → BitVec 8) : Prop :=
  ∀ v : BitVec 8, (pixelCount I v : ℝ) = (L : ℝ) / 256

/-- Characterization of `IsUniformHistogram`. -/
theorem isUniformHistogram_iff {L : ℕ} {I : Fin L → BitVec 8} :
    IsUniformHistogram I ↔ ∀ v : BitVec 8, (pixelCount I v : ℝ) = (L : ℝ) / 256 :=
  Iff.rfl

private lemma mem_support_uniformOfFintype_bitVec8 (v : BitVec 8) :
    v ∈ (Cslib.Probability.PMF.uniformOfFintype (BitVec 8)).support := by
  rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply, card_bitVec8]
  norm_num

/-- Empirical pixel probability mass function on `BitVec 8` induced by sampling a uniform pixel
location of a nonempty `L`-pixel image `I`. -/
noncomputable def pixelPMF {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) : PMF (BitVec 8) :=
  let _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin L)).map I

/-- Exact real mass of `pixelPMF hL I` at intensity `v`: `pixelCount I v / L`. -/
theorem pixelPMF_apply_toReal {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) (v : BitVec 8) :
    (pixelPMF hL I v).toReal = (pixelCount I v : ℝ) / (L : ℝ) := by
  have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have htsum : (pixelPMF hL I v) =
      ∑ k : Fin L, if v = I k then ((L : ℝ≥0∞)⁻¹) else 0 := by
    simp only [pixelPMF, PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_fin]
    rw [tsum_fintype]
  rw [htsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hcard : (Finset.univ.filter fun k : Fin L ↦ v = I k).card = pixelCount I v := by
    unfold pixelCount
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and, eq_comm]
  rw [hcard, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- `pixelPMF hL I` equals the uniform distribution on `BitVec 8` iff `I` has a uniform
histogram. -/
theorem pixelPMF_eq_uniform_iff {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) :
    pixelPMF hL I = Cslib.Probability.PMF.uniformOfFintype (BitVec 8) ↔ IsUniformHistogram I := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  constructor
  · intro h v
    have hv := congrArg (fun p : PMF (BitVec 8) ↦ (p v).toReal) h
    rw [pixelPMF_apply_toReal, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, card_bitVec8_real] at hv
    rw [div_eq_iff hLne] at hv
    linarith
  · intro h
    ext v
    have hv : (pixelPMF hL I v).toReal =
        (Cslib.Probability.PMF.uniformOfFintype (BitVec 8) v).toReal := by
      rw [pixelPMF_apply_toReal, h v, Cslib.Probability.PMF.uniformOfFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, card_bitVec8_real]
      field_simp [hLne]
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hv

/-- Histogram chi-square statistic (`paper.md:234`):
$\chi^2(I) = \sum_{v=0}^{255} \frac{(f_v - f_0)^2}{f_0}$ where $f_0 = L / 256$. -/
noncomputable def chiSquareHist {L : ℕ} (I : Fin L → BitVec 8) : ℝ :=
  ∑ v : BitVec 8, ((pixelCount I v : ℝ) - (L : ℝ) / 256) ^ 2 / ((L : ℝ) / 256)

/-- Exact bridge between `chiSquareHist I` and `Cslib.Probability.PMF.chiSquare` of the
empirical pixel distribution relative to the uniform distribution on `BitVec 8`. -/
theorem chiSquareHist_eq_mul_pmfChiSquare {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) :
    chiSquareHist I =
      (L : ℝ) * Cslib.Probability.PMF.chiSquare (pixelPMF hL I)
        (Cslib.Probability.PMF.uniformOfFintype (BitVec 8)) := by
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  have hsupp : (pixelPMF hL I).support ⊆
      (Cslib.Probability.PMF.uniformOfFintype (BitVec 8)).support :=
    fun v _ ↦ mem_support_uniformOfFintype_bitVec8 v
  rw [Cslib.Probability.PMF.chiSquare_eq_sum hsupp, Finset.mul_sum]
  unfold chiSquareHist
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [pixelPMF_apply_toReal, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, card_bitVec8_real]
  field_simp [hLne]

/-- The histogram $\chi^2$ statistic is always nonnegative. -/
theorem chiSquareHist_nonneg {L : ℕ} (I : Fin L → BitVec 8) : 0 ≤ chiSquareHist I := by
  unfold chiSquareHist
  refine Finset.sum_nonneg fun v _ ↦ div_nonneg (sq_nonneg _) (by positivity)

/-- For any nonempty image, $\chi^2(I) = 0$ iff its histogram is perfectly uniform
(`paper.md:238`). -/
theorem chiSquareHist_eq_zero_iff {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) :
    chiSquareHist I = 0 ↔ IsUniformHistogram I := by
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  have hsupp : (pixelPMF hL I).support ⊆
      (Cslib.Probability.PMF.uniformOfFintype (BitVec 8)).support :=
    fun v _ ↦ mem_support_uniformOfFintype_bitVec8 v
  rw [chiSquareHist_eq_mul_pmfChiSquare hL, mul_eq_zero, or_iff_right hLne,
    Cslib.Probability.PMF.chiSquare_eq_zero_iff hsupp, pixelPMF_eq_uniform_iff]

/-- Exact $\chi^2$ value for a constant (flat) image (`AllBlack`/`AllWhite`):
$\chi^2(I_{\text{flat}}) = 255 L$ (yielding $10{,}200{,}000$ for $200 \times 200$ in Table 5). -/
theorem chiSquareHist_const {L : ℕ} (hL : 0 < L) (c : BitVec 8) :
    chiSquareHist (fun _ : Fin L ↦ c) = 255 * (L : ℝ) := by
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  have hcount : ∀ v : BitVec 8, pixelCount (fun _ : Fin L ↦ c) v = if c = v then L else 0 := by
    intro v
    unfold pixelCount
    split_ifs with h
    · subst h; simp
    · simp [h]
  unfold chiSquareHist
  have hterm : ∀ v : BitVec 8,
      ((pixelCount (fun _ : Fin L ↦ c) v : ℝ) - (L : ℝ) / 256) ^ 2 / ((L : ℝ) / 256) =
        if v = c then (255 ^ 2 / 256 : ℝ) * (L : ℝ) else (1 / 256 : ℝ) * (L : ℝ) := by
    intro v
    rw [hcount v]
    by_cases hv : v = c
    · subst hv
      simp only [ite_true]
      field_simp [hLne]
      ring
    · have hcv : c ≠ v := Ne.symm hv
      simp only [hv, hcv, ite_false, Nat.cast_zero]
      field_simp [hLne]
      ring
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (mem_univ c)]
  simp only [ite_true]
  have hrest : ∑ x ∈ Finset.univ.erase c, ((1 / 256 : ℝ) * (L : ℝ)) =
      (255 / 256 : ℝ) * (L : ℝ) := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ c), Finset.card_univ, card_bitVec8,
      nsmul_eq_mul]
    norm_num
    ring
  have hsum_er : ∑ x ∈ Finset.univ.erase c,
      (if x = c then (255 ^ 2 / 256 : ℝ) * (L : ℝ) else (1 / 256 : ℝ) * (L : ℝ)) =
      ∑ x ∈ Finset.univ.erase c, ((1 / 256 : ℝ) * (L : ℝ)) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [(mem_erase.mp hx).1]
  rw [hsum_er, hrest]
  ring

/-- Histogram variance (`paper.md:254`):
$\mathrm{HistVar}(I) = \frac{1}{256^2} \sum_{u,v} \frac{1}{2}(f_u - f_v)^2$. -/
noncomputable def histVar {L : ℕ} (I : Fin L → BitVec 8) : ℝ :=
  (1 / (256 : ℝ) ^ 2) *
    ∑ u : BitVec 8, ∑ v : BitVec 8, (1 / 2 : ℝ) * ((pixelCount I u : ℝ) - (pixelCount I v : ℝ)) ^ 2

/-- Algebraic variance identity: `histVar I` equals the mean squared deviation from `L / 256`. -/
theorem histVar_eq_mean_sq_dev {L : ℕ} (I : Fin L → BitVec 8) :
    histVar I = (1 / 256 : ℝ) * ∑ v : BitVec 8, ((pixelCount I v : ℝ) - (L : ℝ) / 256) ^ 2 := by
  have hsum : ∑ v : BitVec 8, (pixelCount I v : ℝ) = (L : ℝ) := by
    exact_mod_cast sum_pixelCount I
  have hexp : ∀ u v : BitVec 8,
      (1 / 2 : ℝ) * ((pixelCount I u : ℝ) - (pixelCount I v : ℝ)) ^ 2 =
        (1 / 2 : ℝ) * (pixelCount I u : ℝ) ^ 2 - (pixelCount I u : ℝ) * (pixelCount I v : ℝ) +
          (1 / 2 : ℝ) * (pixelCount I v : ℝ) ^ 2 := by
    intro u v; ring
  have hsq : ∀ v : BitVec 8,
      ((pixelCount I v : ℝ) - (L : ℝ) / 256) ^ 2 =
        (pixelCount I v : ℝ) ^ 2 - 2 * ((L : ℝ) / 256) * (pixelCount I v : ℝ) +
          ((L : ℝ) / 256) ^ 2 := by
    intro v; ring
  unfold histVar
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_bitVec8_real, hsum]
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_bitVec8_real, hsum]
  ring

/-- Exact proportionality linking `histVar I` and `chiSquareHist I` (`paper.md:234, 254`,
matching Table 5's exact ratio $40000 / 65536$). -/
theorem histVar_eq_scale_chiSquareHist {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) :
    histVar I = ((L : ℝ) / 256 ^ 2) * chiSquareHist I := by
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  rw [histVar_eq_mean_sq_dev, chiSquareHist, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  field_simp [hLne]

/-- Histogram variance is nonnegative. -/
theorem histVar_nonneg {L : ℕ} (I : Fin L → BitVec 8) : 0 ≤ histVar I := by
  rw [histVar_eq_mean_sq_dev]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Histogram variance vanishes iff the histogram is perfectly uniform. -/
theorem histVar_eq_zero_iff {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) :
    histVar I = 0 ↔ IsUniformHistogram I := by
  have hpos : (0 : ℝ) < (L : ℝ) / 256 ^ 2 := by positivity
  rw [histVar_eq_scale_chiSquareHist hL, mul_eq_zero, or_iff_right (ne_of_gt hpos),
    chiSquareHist_eq_zero_iff hL]

/-- Exact histogram variance of a flat image (`AllBlack`/`AllWhite`):
$(255 / 256^2) L^2$ (matching Table 5's $6.2256 \times 10^6$ for $L = 40000$). -/
theorem histVar_const {L : ℕ} (hL : 0 < L) (c : BitVec 8) :
    histVar (fun _ : Fin L ↦ c) = (255 / 256 ^ 2 : ℝ) * (L : ℝ) ^ 2 := by
  rw [histVar_eq_scale_chiSquareHist hL, chiSquareHist_const hL]
  ring

/-- Literal Deviation from Ideality formula printed at `paper.md:263` (missing absolute values):
$DI = \frac{1}{L} \sum_{v=0}^{255} (f_v - f_0)$. -/
noncomputable def literalDI {L : ℕ} (I : Fin L → BitVec 8) : ℝ :=
  (1 / (L : ℝ)) * ∑ v : BitVec 8, ((pixelCount I v : ℝ) - (L : ℝ) / 256)

/-- **Section 3.1(ii) formalization note (`paper.md:263`)**: because the printed `DI` formula
omits absolute values around $f_v - f_0$, it evaluates identically to `0` for *every* image
(including completely flat images such as `AllBlack`). -/
theorem literalDI_eq_zero {L : ℕ} (I : Fin L → BitVec 8) : literalDI I = 0 := by
  have hsum : ∑ v : BitVec 8, (pixelCount I v : ℝ) = (L : ℝ) := by
    exact_mod_cast sum_pixelCount I
  unfold literalDI
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_bitVec8_real]
  ring

/-- Repaired Deviation from Ideality (`paper.md:263-267`) restoring absolute values:
$DI_{\mathrm{abs}}(I) = \frac{1}{L} \sum_{v=0}^{255} |f_v - f_0|$. -/
noncomputable def repairedDI {L : ℕ} (I : Fin L → BitVec 8) : ℝ :=
  (1 / (L : ℝ)) * ∑ v : BitVec 8, |(pixelCount I v : ℝ) - (L : ℝ) / 256|

/-- Exact bridge between `repairedDI I` and `Cslib.Probability.PMF` statistical distance
`dist` to the uniform distribution on `BitVec 8`. -/
theorem repairedDI_eq_two_mul_dist {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) :
    repairedDI I = 2 * dist (pixelPMF hL I)
      (Cslib.Probability.PMF.uniformOfFintype (BitVec 8)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  rw [Cslib.Probability.PMF.dist_eq, mul_div_cancel₀ _ two_ne_zero]
  unfold repairedDI
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [pixelPMF_apply_toReal, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, card_bitVec8_real]
  have hrew : (pixelCount I v : ℝ) / (L : ℝ) - (256 : ℝ)⁻¹ =
      (1 / (L : ℝ)) * ((pixelCount I v : ℝ) - (L : ℝ) / 256) := by
    field_simp [hLne]
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (L : ℝ))]

/-- `repairedDI I` is nonnegative. -/
theorem repairedDI_nonneg {L : ℕ} (I : Fin L → BitVec 8) : 0 ≤ repairedDI I := by
  unfold repairedDI
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `repairedDI I = 0` iff the histogram of `I` is perfectly uniform (`paper.md:267`). -/
theorem repairedDI_eq_zero_iff {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) :
    repairedDI I = 0 ↔ IsUniformHistogram I := by
  rw [repairedDI_eq_two_mul_dist hL, mul_eq_zero, or_iff_right two_ne_zero,
    dist_eq_zero, pixelPMF_eq_uniform_iff]

/-- Cauchy–Schwarz / Cslib $\chi^2$ comparison bound:
$DI_{\mathrm{abs}}(I) \le \sqrt{\chi^2(I) / L}$. -/
theorem repairedDI_le_sqrt_chiSquare {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) :
    repairedDI I ≤ Real.sqrt (chiSquareHist I / (L : ℝ)) := by
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  have hsupp : (pixelPMF hL I).support ⊆
      (Cslib.Probability.PMF.uniformOfFintype (BitVec 8)).support :=
    fun v _ ↦ mem_support_uniformOfFintype_bitVec8 v
  rw [repairedDI_eq_two_mul_dist hL, chiSquareHist_eq_mul_pmfChiSquare hL,
    mul_div_cancel_left₀ _ hLne]
  have h := Cslib.Probability.PMF.dist_le_sqrt_chiSquare_div_two hsupp
  linarith

/-- Exact `repairedDI` value for any nonempty flat (constant) image: `255 / 128` (`> 0`),
in sharp contrast to `literalDI = 0`. -/
theorem repairedDI_const {L : ℕ} (hL : 0 < L) (c : BitVec 8) :
    repairedDI (fun _ : Fin L ↦ c) = 255 / 128 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  have hcount : ∀ v : BitVec 8, pixelCount (fun _ : Fin L ↦ c) v = if v = c then L else 0 := by
    intro v
    unfold pixelCount
    by_cases hv : v = c
    · subst hv; simp
    · have hne : c ≠ v := Ne.symm hv
      simp [hv, hne]
  unfold repairedDI
  simp_rw [hcount]
  rw [← Finset.add_sum_erase _ _ (mem_univ c)]
  simp only [ite_true]
  have hrest : ∑ x ∈ Finset.univ.erase c,
      |((if x = c then L else 0 : ℕ) : ℝ) - (L : ℝ) / 256| = 255 * ((L : ℝ) / 256) := by
    have hcongr : ∑ x ∈ Finset.univ.erase c,
        |((if x = c then L else 0 : ℕ) : ℝ) - (L : ℝ) / 256| =
        ∑ _x ∈ Finset.univ.erase c, ((L : ℝ) / 256) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ c := (mem_erase.mp hx).1
      simp only [hne, ite_false, Nat.cast_zero, zero_sub, abs_neg]
      exact abs_of_pos (by positivity)
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (mem_univ c), Finset.card_univ,
      card_bitVec8, nsmul_eq_mul]
    norm_num
  rw [hrest, abs_of_pos (by linarith : (0 : ℝ) < (L : ℝ) - (L : ℝ) / 256)]
  field_simp [hLne]
  ring

/-- Absolute histogram difference `d_v = |f_v(P) - f_v(C)|` between images `P` and `C`. -/
noncomputable def histDiff {L : ℕ} (P C : Fin L → BitVec 8) (v : BitVec 8) : ℝ :=
  |(pixelCount P v : ℝ) - (pixelCount C v : ℝ)|

/-- Maximum Deviation (MD) metric between histograms of `P` and `C` (`paper.md:271`). -/
noncomputable def maxDeviation {L : ℕ} (P C : Fin L → BitVec 8) : ℝ :=
  (1 / (L : ℝ)) *
    ((histDiff P C 0#8 + histDiff P C 255#8) / 2 +
      ∑ v ∈ Finset.univ.filter (fun v : BitVec 8 ↦ v ≠ 0#8 ∧ v ≠ 255#8), histDiff P C v)

/-- Irregular Deviation (ID) metric between histograms of `P` and `C` (`paper.md:277`). -/
noncomputable def irregularDeviation {L : ℕ} (P C : Fin L → BitVec 8) : ℝ :=
  let Md : ℝ := (1 / 256 : ℝ) * ∑ v : BitVec 8, histDiff P C v
  (1 / (L : ℝ)) * ∑ v : BitVec 8, |histDiff P C v - Md|

/-- `maxDeviation` is nonnegative. -/
theorem maxDeviation_nonneg {L : ℕ} (P C : Fin L → BitVec 8) : 0 ≤ maxDeviation P C := by
  unfold maxDeviation histDiff
  exact mul_nonneg (by positivity)
    (add_nonneg (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- `maxDeviation` is symmetric in `P` and `C`. -/
theorem maxDeviation_comm {L : ℕ} (P C : Fin L → BitVec 8) :
    maxDeviation P C = maxDeviation C P := by
  unfold maxDeviation histDiff
  simp_rw [abs_sub_comm]

/-- `maxDeviation` vanishes for identical images. -/
@[simp]
theorem maxDeviation_self {L : ℕ} (I : Fin L → BitVec 8) : maxDeviation I I = 0 := by
  simp [maxDeviation, histDiff]

/-- `irregularDeviation` is nonnegative. -/
theorem irregularDeviation_nonneg {L : ℕ} (P C : Fin L → BitVec 8) :
    0 ≤ irregularDeviation P C := by
  unfold irregularDeviation
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `irregularDeviation` is symmetric in `P` and `C`. -/
theorem irregularDeviation_comm {L : ℕ} (P C : Fin L → BitVec 8) :
    irregularDeviation P C = irregularDeviation C P := by
  unfold irregularDeviation histDiff
  simp_rw [abs_sub_comm]

/-- `irregularDeviation` vanishes for identical images. -/
@[simp]
theorem irregularDeviation_self {L : ℕ} (I : Fin L → BitVec 8) : irregularDeviation I I = 0 := by
  simp [irregularDeviation, histDiff]

/-! ### Section 3.2: DNA sequence-based analysis (HD and BR) -/

/-- DNA-sequence Hamming distance (`paper.md:298`) summed over all `4 * L` nucleotides, using
Mathlib's canonical `hammingDist`. -/
def dnaHammingDist {L : ℕ} (D₁ D₂ : Fin L → DNAWord 4) : ℕ :=
  ∑ i : Fin L, hammingDist (D₁ i) (D₂ i)

/-- DNA Hamming distance is bounded above by the total number of bases `4 * L`. -/
theorem dnaHammingDist_le {L : ℕ} (D₁ D₂ : Fin L → DNAWord 4) :
    dnaHammingDist D₁ D₂ ≤ 4 * L := by
  calc
    dnaHammingDist D₁ D₂ = ∑ i : Fin L, hammingDist (D₁ i) (D₂ i) := rfl
    _ ≤ ∑ _i : Fin L, 4 := Finset.sum_le_sum fun i _ ↦ by
      simpa using hammingDist_le_card_fintype (x := D₁ i) (y := D₂ i)
    _ = 4 * L := by simp [mul_comm]

/-- DNA Hamming distance vanishes iff the two DNA-encoded images are identical. -/
theorem dnaHammingDist_eq_zero_iff {L : ℕ} (D₁ D₂ : Fin L → DNAWord 4) :
    dnaHammingDist D₁ D₂ = 0 ↔ D₁ = D₂ := by
  unfold dnaHammingDist
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext i
    exact hammingDist_eq_zero.mp (h i (mem_univ i))
  · intro h i _
    subst h
    exact hammingDist_self _

/-- DNA Hamming distance is symmetric. -/
theorem dnaHammingDist_comm {L : ℕ} (D₁ D₂ : Fin L → DNAWord 4) :
    dnaHammingDist D₁ D₂ = dnaHammingDist D₂ D₁ := by
  unfold dnaHammingDist
  refine Finset.sum_congr rfl fun i _ ↦ hammingDist_comm _ _

/-- DNA Hamming distance satisfies the triangle inequality. -/
theorem dnaHammingDist_triangle {L : ℕ} (D₁ D₂ D₃ : Fin L → DNAWord 4) :
    dnaHammingDist D₁ D₃ ≤ dnaHammingDist D₁ D₂ + dnaHammingDist D₂ D₃ := by
  unfold dnaHammingDist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ hammingDist_triangle _ _ _

/-- Applying the same per-pixel DNA encoding rule sequence `r` to two images yields a DNA Hamming
distance equal to their 2-bit block Hamming distance, independent of `r`. -/
theorem dnaHammingDist_encodeImage_rule_independent {L : ℕ} (r : Fin L → Fin 8)
    (P C : Fin L → BitVec 8) :
    dnaHammingDist (fun i ↦ encodePixel (r i) (P i)) (fun i ↦ encodePixel (r i) (C i)) =
      ∑ i : Fin L, hammingDist (pixelToBitPairs (P i)) (pixelToBitPairs (C i)) := by
  unfold dnaHammingDist
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  have hP : encodePixel (r i) (P i) =
      fun j : Fin 4 ↦ dnaRuleEquiv (r i) (pixelToBitPairs (P i) j) :=
    funext fun j ↦ encodePixel_apply (r i) (P i) j
  have hC : encodePixel (r i) (C i) =
      fun j : Fin 4 ↦ dnaRuleEquiv (r i) (pixelToBitPairs (C i) j) :=
    funext fun j ↦ encodePixel_apply (r i) (C i) j
  rw [hP, hC]
  exact hammingDist_comp (fun _ : Fin 4 ↦ dnaRuleEquiv (r i))
    (fun _ ↦ (dnaRuleEquiv (r i)).injective)

/-- Base Ratio (`paper.md:316`): percentage occurrence of nucleotide `b` in an `L`-pixel DNA
sequence (`4 * L` bases total). -/
noncomputable def baseRatio {L : ℕ} (D : Fin L → DNAWord 4) (b : Nucleotide) : ℝ :=
  ((∑ i : Fin L, (Finset.univ.filter fun j : Fin 4 ↦ D i j = b).card : ℕ) : ℝ) /
    (4 * (L : ℝ)) * 100

/-- Every base ratio is nonnegative. -/
theorem baseRatio_nonneg {L : ℕ} (D : Fin L → DNAWord 4) (b : Nucleotide) :
    0 ≤ baseRatio D b := by
  unfold baseRatio
  positivity

/-- Every base ratio is at most `100` (percent). -/
theorem baseRatio_le_100 {L : ℕ} (hL : 0 < L) (D : Fin L → DNAWord 4) (b : Nucleotide) :
    baseRatio D b ≤ 100 := by
  have hden : (0 : ℝ) < 4 * (L : ℝ) := by positivity
  unfold baseRatio
  have hle : (∑ i : Fin L, (Finset.univ.filter fun j : Fin 4 ↦ D i j = b).card : ℕ) ≤ 4 * L := by
    calc
      ∑ i : Fin L, (Finset.univ.filter fun j : Fin 4 ↦ D i j = b).card
        ≤ ∑ _i : Fin L, 4 := Finset.sum_le_sum fun i _ ↦ by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin 4)) (fun j ↦ D i j = b)
      _ = 4 * L := by simp [mul_comm]
  have hreal : ((∑ i : Fin L, (Finset.univ.filter fun j : Fin 4 ↦ D i j = b).card : ℕ) : ℝ) ≤
      4 * (L : ℝ) := by exact_mod_cast hle
  have hdiv : ((∑ i : Fin L, (Finset.univ.filter fun j : Fin 4 ↦ D i j = b).card : ℕ) : ℝ) /
      (4 * (L : ℝ)) ≤ 1 := (div_le_one hden).mpr hreal
  linarith

/-- The four base ratios (A, C, T, G) sum to `100` (percent) for any nonempty image. -/
theorem sum_baseRatio {L : ℕ} (hL : 0 < L) (D : Fin L → DNAWord 4) :
    ∑ b : Nucleotide, baseRatio D b = 100 := by
  have hden : (4 * (L : ℝ)) ≠ 0 := by positivity
  unfold baseRatio
  rw [← Finset.sum_mul, ← Finset.sum_div]
  have hsum : (∑ b : Nucleotide,
      ∑ i : Fin L, (Finset.univ.filter fun j : Fin 4 ↦ D i j = b).card) = 4 * L := by
    rw [Finset.sum_comm]
    have hi : ∀ i : Fin L,
        ∑ b : Nucleotide, (Finset.univ.filter fun j : Fin 4 ↦ D i j = b).card = 4 := by
      intro i
      have h := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset Nucleotide))
        (f := D i) (fun _ _ ↦ mem_univ _)
      simpa using h.symm
    simp [hi, mul_comm]
  have hsumR : ∑ b : Nucleotide,
      ((∑ i : Fin L, (Finset.univ.filter fun j : Fin 4 ↦ D i j = b).card : ℕ) : ℝ) =
      4 * (L : ℝ) := by
    rw [← Nat.cast_sum, hsum]
    push_cast
    ring
  rw [hsumR, div_self hden, one_mul]

/-! ### Sections 3.3, 3.7, and 3.8: FPR, NPCR, UACI, KS1, and KS2 -/

/-- Fixed-Point Ratio (`paper.md:341`): percentage of pixels unchanged between `P` and `C`. -/
noncomputable def fixedPointRatio {L : ℕ} (P C : Fin L → BitVec 8) : ℝ :=
  ((Finset.univ.filter fun i : Fin L ↦ P i = C i).card : ℝ) / (L : ℝ) * 100

/-- Net Pixel Change Rate (`paper.md:467`), expressed directly via Mathlib's `hammingDist`. -/
noncomputable def npcr {L : ℕ} (C₁ C₂ : Fin L → BitVec 8) : ℝ :=
  (hammingDist C₁ C₂ : ℝ) / (L : ℝ) * 100

/-- Unified Average Change Intensity (`paper.md:471`). -/
noncomputable def uaci {L : ℕ} (C₁ C₂ : Fin L → BitVec 8) : ℝ :=
  ((1 / (L : ℝ)) * ∑ i : Fin L, |((C₁ i).toNat : ℝ) - ((C₂ i).toNat : ℝ)| / 255) * 100

/-- Encryption-level key sensitivity metric `KS1` (`paper.md:496`), equal to `npcr`. -/
noncomputable abbrev ks1 {L : ℕ} (C₁ C₂ : Fin L → BitVec 8) : ℝ := npcr C₁ C₂

/-- Encryption-level key sensitivity metric `KS2` (`paper.md:500`), equal to `uaci`. -/
noncomputable abbrev ks2 {L : ℕ} (C₁ C₂ : Fin L → BitVec 8) : ℝ := uaci C₁ C₂

/-- Exact complementarity between Fixed-Point Ratio and NPCR: `FPR(P, C) + NPCR(P, C) = 100`. -/
theorem fixedPointRatio_add_npcr {L : ℕ} (hL : 0 < L) (P C : Fin L → BitVec 8) :
    fixedPointRatio P C + npcr P C = 100 := by
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  have hpart : (Finset.univ.filter fun i : Fin L ↦ P i = C i).card + hammingDist P C = L := by
    rw [hammingDist]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin L ↦ P i = C i)
        (Finset.univ.filter fun i : Fin L ↦ P i ≠ C i) := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; exact h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter fun i : Fin L ↦ P i = C i) ∪
        (Finset.univ.filter fun i : Fin L ↦ P i ≠ C i) = Finset.univ := by
      ext i; simp [em]
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hpartR : ((Finset.univ.filter fun i : Fin L ↦ P i = C i).card : ℝ) +
      (hammingDist P C : ℝ) = (L : ℝ) := by exact_mod_cast hpart
  unfold fixedPointRatio npcr
  rw [← add_mul, ← add_div, hpartR, div_self hLne, one_mul]

/-- `fixedPointRatio` is nonnegative and at most `100`. -/
theorem fixedPointRatio_bounds {L : ℕ} (hL : 0 < L) (P C : Fin L → BitVec 8) :
    0 ≤ fixedPointRatio P C ∧ fixedPointRatio P C ≤ 100 := by
  have h1 : 0 ≤ fixedPointRatio P C := by unfold fixedPointRatio; positivity
  have h2 : 0 ≤ npcr P C := by unfold npcr; positivity
  have hsum := fixedPointRatio_add_npcr hL P C
  exact ⟨h1, by linarith⟩

/-- `fixedPointRatio I I = 100` for any nonempty image. -/
theorem fixedPointRatio_self {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) :
    fixedPointRatio I I = 100 := by
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  simp [fixedPointRatio, hLne]

/-- `npcr` lies in `[0, 100]`. -/
theorem npcr_bounds {L : ℕ} (hL : 0 < L) (C₁ C₂ : Fin L → BitVec 8) :
    0 ≤ npcr C₁ C₂ ∧ npcr C₁ C₂ ≤ 100 := by
  have h1 : 0 ≤ fixedPointRatio C₁ C₂ := by unfold fixedPointRatio; positivity
  have h2 : 0 ≤ npcr C₁ C₂ := by unfold npcr; positivity
  have hsum := fixedPointRatio_add_npcr hL C₁ C₂
  exact ⟨h2, by linarith⟩

/-! ### Section 3.4: Correlation analysis -/

/-- Arithmetic mean of a finite real sample. -/
noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, x i

/-- Sample covariance (`paper.md:366, 388`). -/
noncomputable def sampleCov {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (x i - sampleMean x) * (y i - sampleMean y)

/-- Sample variance (`paper.md:366, 388`). -/
noncomputable def sampleVar {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sampleCov x x

/-- Pearson correlation coefficient (`paper.md:366, 388`). -/
noncomputable def pearsonCorr {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  sampleCov x y / Real.sqrt (sampleVar x * sampleVar y)

/-- Sample variance is always nonnegative. -/
theorem sampleVar_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sampleVar x := by
  unfold sampleVar sampleCov
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i - sampleMean x))

/-- A constant sample (such as `AllBlack` or `AllWhite` plain images) has zero sample variance. -/
theorem sampleVar_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    sampleVar (fun _ : Fin n ↦ c) = 0 := by
  have hne : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  have hmean : sampleMean (fun _ : Fin n ↦ c) = c := by
    simp [sampleMean, hne]
  simp [sampleVar, sampleCov, hmean]

/-- Pearson correlation is symmetric. -/
theorem pearsonCorr_comm {n : ℕ} (x y : Fin n → ℝ) : pearsonCorr x y = pearsonCorr y x := by
  unfold pearsonCorr sampleCov sampleVar
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · rw [mul_comm]

/-- Self-correlation equals `1` whenever sample variance is positive. -/
theorem pearsonCorr_self {n : ℕ} {x : Fin n → ℝ} (hx : 0 < sampleVar x) :
    pearsonCorr x x = 1 := by
  unfold pearsonCorr
  change sampleVar x / Real.sqrt (sampleVar x * sampleVar x) = 1
  rw [Real.sqrt_mul_self (le_of_lt hx), div_self (ne_of_gt hx)]

/-- Cauchy–Schwarz bound on sample covariance: `(sampleCov x y)^2 ≤ sampleVar x * sampleVar y`. -/
theorem sampleCov_sq_le {n : ℕ} (x y : Fin n → ℝ) :
    sampleCov x y ^ 2 ≤ sampleVar x * sampleVar y := by
  unfold sampleVar sampleCov
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i ↦ x i - sampleMean x) (fun i ↦ y i - sampleMean y)
  have hsq : ∀ z : Fin n → ℝ, ∑ i : Fin n, (z i - sampleMean z) ^ 2 =
      ∑ i : Fin n, (z i - sampleMean z) * (z i - sampleMean z) := fun z ↦
    Finset.sum_congr rfl fun _ _ ↦ sq _
  rw [hsq x, hsq y] at hcs
  have hinv : (0 : ℝ) ≤ (1 / (n : ℝ)) ^ 2 := sq_nonneg _
  calc
    ((1 / (n : ℝ)) * ∑ i : Fin n, (x i - sampleMean x) * (y i - sampleMean y)) ^ 2
      = (1 / (n : ℝ)) ^ 2 * (∑ i : Fin n, (x i - sampleMean x) * (y i - sampleMean y)) ^ 2 := by
        ring
    _ ≤ (1 / (n : ℝ)) ^ 2 *
          ((∑ i : Fin n, (x i - sampleMean x) * (x i - sampleMean x)) *
           (∑ i : Fin n, (y i - sampleMean y) * (y i - sampleMean y))) :=
        mul_le_mul_of_nonneg_left hcs hinv
    _ = ((1 / (n : ℝ)) * ∑ i : Fin n, (x i - sampleMean x) * (x i - sampleMean x)) *
        ((1 / (n : ℝ)) * ∑ i : Fin n, (y i - sampleMean y) * (y i - sampleMean y)) := by ring

/-- Pearson correlation always lies in `[-1, 1]` whenever both variances are positive. -/
theorem abs_pearsonCorr_le_one {n : ℕ} {x y : Fin n → ℝ}
    (hx : 0 < sampleVar x) (hy : 0 < sampleVar y) :
    |pearsonCorr x y| ≤ 1 := by
  have hprod : 0 < sampleVar x * sampleVar y := mul_pos hx hy
  have hden : 0 < Real.sqrt (sampleVar x * sampleVar y) := Real.sqrt_pos.mpr hprod
  unfold pearsonCorr
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  have hsq := sampleCov_sq_le x y
  calc
    |sampleCov x y| = Real.sqrt (sampleCov x y ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (sampleVar x * sampleVar y) := Real.sqrt_le_sqrt hsq

/-! ### Section 3.5: Global and local information entropy -/

/-- Global Shannon information entropy of an 8-bit grayscale image (`paper.md:398`), defined
directly via `Cslib.Probability.PMF.entropy` of the empirical pixel PMF. -/
noncomputable def globalEntropy {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) : ℝ :=
  Cslib.Probability.PMF.entropy (pixelPMF hL I)

/-- Global information entropy is always nonnegative. -/
theorem globalEntropy_nonneg {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) :
    0 ≤ globalEntropy hL I :=
  Cslib.Probability.PMF.entropy_nonneg _

/-- Any image having an intensity `v` occurring strictly between `0` and `L` times has strictly
positive global Shannon entropy. -/
theorem globalEntropy_pos_of_lt_count {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) {v : BitVec 8}
    (h0 : 0 < pixelCount I v) (hlt : pixelCount I v < L) :
    0 < globalEntropy hL I := by
  rw [globalEntropy, Cslib.Probability.PMF.entropy_eq_sum_surprisal]
  have hnonneg : ∀ a : BitVec 8,
      0 ≤ (pixelPMF hL I a).toReal * Cslib.Probability.PMF.surprisal (pixelPMF hL I) a :=
    fun a ↦ mul_nonneg ENNReal.toReal_nonneg (Cslib.Probability.PMF.surprisal_nonneg _ a)
  have hle := Finset.single_le_sum (fun a _ ↦ hnonneg a) (mem_univ v)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hp0 : 0 < (pixelPMF hL I v).toReal := by
    rw [pixelPMF_apply_toReal]
    exact div_pos (Nat.cast_pos.mpr h0) hLpos
  have hp1 : (pixelPMF hL I v).toReal < 1 := by
    rw [pixelPMF_apply_toReal, div_lt_one hLpos]
    exact_mod_cast hlt
  have hsurp : 0 < Cslib.Probability.PMF.surprisal (pixelPMF hL I) v := by
    rw [Cslib.Probability.PMF.surprisal]
    have hneg : Real.logb 2 (pixelPMF hL I v).toReal < 0 :=
      Real.logb_neg (by norm_num) hp0 hp1
    linarith
  exact lt_of_lt_of_le (mul_pos hp0 hsurp) hle

/-- For a flat (constant) image, global information entropy is `0` (`paper.md:398`). -/
theorem globalEntropy_const {L : ℕ} (hL : 0 < L) (c : BitVec 8) :
    globalEntropy hL (fun _ : Fin L ↦ c) = 0 := by
  have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hpmf : pixelPMF hL (fun _ : Fin L ↦ c) = PMF.pure c := by
    ext v
    simp only [pixelPMF, PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_fin, PMF.pure_apply, tsum_fintype]
    by_cases hv : v = c
    · subst hv
      simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hL.ne') (ENNReal.natCast_ne_top L)
    · simp [hv]
  rw [globalEntropy, hpmf, Cslib.Probability.PMF.entropy_pure]

/-- For an image with a perfectly uniform 256-level pixel distribution, global information
entropy is `8` bits per pixel (`paper.md:398`). -/
theorem globalEntropy_uniform {L : ℕ} (hL : 0 < L) {I : Fin L → BitVec 8}
    (hunif : IsUniformHistogram I) : globalEntropy hL I = 8 := by
  rw [globalEntropy, (pixelPMF_eq_uniform_iff hL I).mpr hunif,
    Cslib.Probability.PMF.entropy_uniform]
  have hcard : (Fintype.card (BitVec 8) : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by
    rw [card_bitVec8_real]; norm_num
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  norm_num

/-- Global information entropy of any 8-bit grayscale image is at most `8` bits per pixel
(`paper.md:398`). -/
theorem globalEntropy_le_eight {L : ℕ} (hL : 0 < L) (I : Fin L → BitVec 8) :
    globalEntropy hL I ≤ 8 := by
  have h := Cslib.Probability.PMF.entropy_le_log_card (pixelPMF hL I)
  have hcard : (Fintype.card (BitVec 8) : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by
    rw [card_bitVec8_real]; norm_num
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  exact h

/-- Flattens `k` non-overlapping blocks of size `m` into a single `(k * m)`-pixel image. -/
def flattenBlocks {k m : ℕ} (B : Fin k → Fin m → BitVec 8) : Fin (k * m) → BitVec 8 :=
  fun idx ↦ let p := finProdFinEquiv.symm idx; B p.1 p.2

/-- Coordinate evaluation of `flattenBlocks`. -/
theorem flattenBlocks_apply {k m : ℕ} (B : Fin k → Fin m → BitVec 8) (idx : Fin (k * m)) :
    flattenBlocks B idx = B (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  rfl

/-- Local information entropy (`paper.md:418`): average Shannon entropy across `k`
non-overlapping blocks of size `m`. -/
noncomputable def localEntropy {k m : ℕ} (hm : 0 < m)
    (B : Fin k → Fin m → BitVec 8) : ℝ :=
  (1 / (k : ℝ)) * ∑ i : Fin k, globalEntropy hm (B i)

/-- Average-over-blocks formula for `localEntropy`. -/
theorem localEntropy_eq_avg {k m : ℕ} (hm : 0 < m) (B : Fin k → Fin m → BitVec 8) :
    localEntropy hm B = (1 / (k : ℝ)) * ∑ i : Fin k, globalEntropy hm (B i) := by
  rfl

/-- Local information entropy is nonnegative. -/
theorem localEntropy_nonneg {k m : ℕ} (hm : 0 < m)
    (B : Fin k → Fin m → BitVec 8) : 0 ≤ localEntropy hm B := by
  unfold localEntropy
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ globalEntropy_nonneg hm (B i))

/-- Local information entropy is at most `8` bits per pixel. -/
theorem localEntropy_le_eight {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (B : Fin k → Fin m → BitVec 8) : localEntropy hm B ≤ 8 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  unfold localEntropy
  calc
    (1 / (k : ℝ)) * ∑ i : Fin k, globalEntropy hm (B i)
      ≤ (1 / (k : ℝ)) * ∑ _i : Fin k, (8 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ globalEntropy_le_eight hm (B i))
          (by positivity)
    _ = 8 := by simp [hkne]

/-- **Concavity bound (`paper.md:418`, Table 11)**: for any partition of an image into `k`
equal-size non-overlapping blocks of size `m`, local information entropy never exceeds global
information entropy, proved via `Cslib.Probability.PMF.sum_mul_entropy_le_entropy_bind`. -/
theorem localEntropy_le_globalEntropy {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (B : Fin k → Fin m → BitVec 8) :
    localEntropy hm B ≤ globalEntropy (Nat.mul_pos hk hm) (flattenBlocks B) := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have _ : Nonempty (Fin (k * m)) := ⟨⟨0, Nat.mul_pos hk hm⟩⟩
  have hbind : (Cslib.Probability.PMF.uniformOfFintype (Fin k)).bind (fun i ↦ pixelPMF hm (B i)) =
      pixelPMF (Nat.mul_pos hk hm) (flattenBlocks B) := by
    ext v
    simp only [PMF.bind_apply, pixelPMF, PMF.map_apply,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [tsum_fintype, tsum_fintype]
    simp_rw [tsum_fintype, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin k × Fin m ↦ (k : ℝ≥0∞)⁻¹ * if v = B p.1 p.2 then (m : ℝ≥0∞)⁻¹ else 0)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [flattenBlocks, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hk.ne'))
      (Or.inl (ENNReal.natCast_ne_top k))]
    split_ifs <;> simp
  have hineq := Cslib.Probability.PMF.sum_mul_entropy_le_entropy_bind
    (Cslib.Probability.PMF.uniformOfFintype (Fin k)) (fun i ↦ pixelPMF hm (B i))
  rw [hbind] at hineq
  have hlhs : ∑ i : Fin k, ((Cslib.Probability.PMF.uniformOfFintype (Fin k) i).toReal *
      Cslib.Probability.PMF.entropy (pixelPMF hm (B i))) = localEntropy hm B := by
    unfold localEntropy globalEntropy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Cslib.Probability.PMF.uniformOfFintype_apply, one_div]
  rwa [hlhs] at hineq

/-! ### Section 3.6: Perceptual quality metrics (MAE, MSE, PSNR, SD, SSIM, FSIM) -/

/-- Mean Absolute Error (`paper.md:430`). -/
noncomputable def mae {L : ℕ} (P C : Fin L → BitVec 8) : ℝ :=
  (1 / (L : ℝ)) * ∑ i : Fin L, |((P i).toNat : ℝ) - ((C i).toNat : ℝ)|

/-- Mean Squared Error (`paper.md:431`). -/
noncomputable def mse {L : ℕ} (P C : Fin L → BitVec 8) : ℝ :=
  (1 / (L : ℝ)) * ∑ i : Fin L, |((P i).toNat : ℝ) - ((C i).toNat : ℝ)| ^ 2

/-- Peak Signal-to-Noise Ratio (`paper.md:432`) for 8-bit images ($\max = 255$). -/
noncomputable def psnr {L : ℕ} (P C : Fin L → BitVec 8) : ℝ :=
  10 * Real.logb 10 ((255 : ℝ) ^ 2 / mse P C)

/-- Exact scaling relation `UACI = (100 / 255) * MAE` (`paper.md:430, 471`). -/
theorem uaci_eq_scale_mae {L : ℕ} (P C : Fin L → BitVec 8) :
    uaci P C = (100 / 255 : ℝ) * mae P C := by
  unfold uaci mae
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  ring

/-- `mae` is nonnegative and bounded above by `255`. -/
theorem mae_bounds {L : ℕ} (hL : 0 < L) (P C : Fin L → BitVec 8) :
    0 ≤ mae P C ∧ mae P C ≤ 255 := by
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), ?_⟩
  unfold mae
  calc
    (1 / (L : ℝ)) * ∑ i : Fin L, |((P i).toNat : ℝ) - ((C i).toNat : ℝ)|
      ≤ (1 / (L : ℝ)) * ∑ _i : Fin L, (255 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        have hP : ((P i).toNat : ℝ) ≤ 255 := by exact_mod_cast Nat.le_of_lt_succ (P i).isLt
        have hC : ((C i).toNat : ℝ) ≤ 255 := by exact_mod_cast Nat.le_of_lt_succ (C i).isLt
        have hP0 : (0 : ℝ) ≤ ((P i).toNat : ℝ) := Nat.cast_nonneg _
        have hC0 : (0 : ℝ) ≤ ((C i).toNat : ℝ) := Nat.cast_nonneg _
        rw [abs_le]
        constructor <;> linarith
    _ = 255 := by simp [hLne]

/-- `uaci` lies in `[0, 100]`. -/
theorem uaci_bounds {L : ℕ} (hL : 0 < L) (C₁ C₂ : Fin L → BitVec 8) :
    0 ≤ uaci C₁ C₂ ∧ uaci C₁ C₂ ≤ 100 := by
  rw [uaci_eq_scale_mae]
  have ⟨h0, h1⟩ := mae_bounds hL C₁ C₂
  exact ⟨by positivity, by linarith⟩

/-- `mae P C = 0 ↔ P = C` for nonempty images. -/
theorem mae_eq_zero_iff {L : ℕ} (hL : 0 < L) (P C : Fin L → BitVec 8) :
    mae P C = 0 ↔ P = C := by
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  unfold mae
  rw [mul_eq_zero, or_iff_right (one_div_ne_zero hLne),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  constructor
  · intro h
    funext i
    have hi := h i (mem_univ i)
    rw [abs_eq_zero, sub_eq_zero] at hi
    exact BitVec.eq_of_toNat_eq (Nat.cast_injective hi)
  · intro h i _; subst h; simp

/-- `mse` is nonnegative and bounded above by `255^2`. -/
theorem mse_bounds {L : ℕ} (hL : 0 < L) (P C : Fin L → BitVec 8) :
    0 ≤ mse P C ∧ mse P C ≤ 255 ^ 2 := by
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ?_⟩
  unfold mse
  calc
    (1 / (L : ℝ)) * ∑ i : Fin L, |((P i).toNat : ℝ) - ((C i).toNat : ℝ)| ^ 2
      ≤ (1 / (L : ℝ)) * ∑ _i : Fin L, (255 : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        have hP : ((P i).toNat : ℝ) ≤ 255 := by exact_mod_cast Nat.le_of_lt_succ (P i).isLt
        have hC : ((C i).toNat : ℝ) ≤ 255 := by exact_mod_cast Nat.le_of_lt_succ (C i).isLt
        have hP0 : (0 : ℝ) ≤ ((P i).toNat : ℝ) := Nat.cast_nonneg _
        have hC0 : (0 : ℝ) ≤ ((C i).toNat : ℝ) := Nat.cast_nonneg _
        have habs : |((P i).toNat : ℝ) - ((C i).toNat : ℝ)| ≤ 255 := by
          rw [abs_le]; constructor <;> linarith
        nlinarith [abs_nonneg (((P i).toNat : ℝ) - ((C i).toNat : ℝ))]
    _ = 255 ^ 2 := by simp [hLne]

/-- `mse P C = 0 ↔ P = C` for nonempty images. -/
theorem mse_eq_zero_iff {L : ℕ} (hL : 0 < L) (P C : Fin L → BitVec 8) :
    mse P C = 0 ↔ P = C := by
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  unfold mse
  rw [mul_eq_zero, or_iff_right (one_div_ne_zero hLne),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    funext i
    have hi := h i (mem_univ i)
    rw [sq_eq_zero_iff, abs_eq_zero, sub_eq_zero] at hi
    exact BitVec.eq_of_toNat_eq (Nat.cast_injective hi)
  · intro h i _; subst h; simp

/-- Cauchy–Schwarz inequality between MAE and MSE: `(mae P C)^2 ≤ mse P C`. -/
theorem mae_sq_le_mse {L : ℕ} (hL : 0 < L) (P C : Fin L → BitVec 8) :
    mae P C ^ 2 ≤ mse P C := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |((P i).toNat : ℝ) - ((C i).toNat : ℝ)|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  unfold mae mse
  have hinv : (0 : ℝ) ≤ (1 / (L : ℝ)) ^ 2 := sq_nonneg _
  calc
    ((1 / (L : ℝ)) * ∑ i : Fin L, |((P i).toNat : ℝ) - ((C i).toNat : ℝ)|) ^ 2
      = (1 / (L : ℝ)) ^ 2 * (∑ i : Fin L, |((P i).toNat : ℝ) - ((C i).toNat : ℝ)|) ^ 2 := by ring
    _ ≤ (1 / (L : ℝ)) ^ 2 *
          ((L : ℝ) * ∑ i : Fin L, |((P i).toNat : ℝ) - ((C i).toNat : ℝ)| ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hinv
    _ = (1 / (L : ℝ)) * ∑ i : Fin L, |((P i).toNat : ℝ) - ((C i).toNat : ℝ)| ^ 2 := by
        field_simp [hLne]

/-- 2D Mean Squared Error on a square `N × N` grid `ZMod N × ZMod N`. -/
noncomputable def mse2D {N : ℕ} [NeZero N] (P C : ZMod N × ZMod N → BitVec 8) : ℝ :=
  (1 / ((N : ℝ) ^ 2)) * ∑ v : ZMod N × ZMod N, |((P v).toNat : ℝ) - ((C v).toNat : ℝ)| ^ 2

/-- 2D Spectral Distortion (`paper.md:437`) on a square `N × N` image, defined directly via
`ZMod.dftProd` from `CslibFrontier.Foundations.Analysis.Fourier.ZModProd`. -/
noncomputable def spectralDistortion {N : ℕ} [NeZero N]
    (P C : ZMod N × ZMod N → BitVec 8) : ℝ :=
  let Fp := ZMod.dftProd (fun v ↦ ((P v).toNat : ℂ))
  let Fc := ZMod.dftProd (fun v ↦ ((C v).toNat : ℂ))
  (1 / ((N : ℝ) ^ 2)) * ∑ ξ : ZMod N × ZMod N, ‖Fp ξ - Fc ξ‖

/-- `spectralDistortion` is nonnegative. -/
theorem spectralDistortion_nonneg {N : ℕ} [NeZero N]
    (P C : ZMod N × ZMod N → BitVec 8) : 0 ≤ spectralDistortion P C := by
  unfold spectralDistortion
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- `spectralDistortion` is symmetric. -/
theorem spectralDistortion_comm {N : ℕ} [NeZero N]
    (P C : ZMod N × ZMod N → BitVec 8) :
    spectralDistortion P C = spectralDistortion C P := by
  unfold spectralDistortion
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦
    norm_sub_rev (ZMod.dftProd (fun v ↦ ((P v).toNat : ℂ)) ξ)
      (ZMod.dftProd (fun v ↦ ((C v).toNat : ℂ)) ξ)

/-- `spectralDistortion P C = 0 ↔ P = C`, via injectivity of the 2D DFT `ZMod.dftProd`. -/
theorem spectralDistortion_eq_zero_iff {N : ℕ} [NeZero N]
    (P C : ZMod N × ZMod N → BitVec 8) :
    spectralDistortion P C = 0 ↔ P = C := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN2ne : (1 / ((N : ℝ) ^ 2)) ≠ 0 := by positivity
  unfold spectralDistortion
  rw [mul_eq_zero, or_iff_right hN2ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  constructor
  · intro h
    have hdft : ZMod.dftProd (fun v ↦ ((P v).toNat : ℂ)) =
        ZMod.dftProd (fun v ↦ ((C v).toNat : ℂ)) := by
      funext ξ
      exact sub_eq_zero.mp (norm_eq_zero.mp (h ξ (mem_univ ξ)))
    have hfun := ZMod.dftProd_injective hdft
    funext v
    have hv : ((P v).toNat : ℂ) = ((C v).toNat : ℂ) := congrFun hfun v
    exact BitVec.eq_of_toNat_eq (Nat.cast_injective hv)
  · intro h ξ _
    subst h
    simp

/-- Parseval + Cauchy–Schwarz spectral-spatial bound:
$\mathrm{SD}(P, C) \le N \cdot \sqrt{\mathrm{MSE}_{2\mathrm{D}}(P, C)}$, proved via
`ZMod.sum_norm_sq_dftProd`. -/
theorem spectralDistortion_le_mul_sqrt_mse2D {N : ℕ} [NeZero N]
    (P C : ZMod N × ZMod N → BitVec 8) :
    spectralDistortion P C ≤ (N : ℝ) * Real.sqrt (mse2D P C) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hcard : (Fintype.card (ZMod N × ZMod N) : ℝ) = (N : ℝ) ^ 2 := by
    simp [ZMod.card, sq]
  let fP : ZMod N × ZMod N → ℂ := fun v ↦ ((P v).toNat : ℂ)
  let fC : ZMod N × ZMod N → ℂ := fun v ↦ ((C v).toNat : ℂ)
  let diff : ZMod N × ZMod N → ℂ := fP - fC
  have hsub : ∀ ξ, ZMod.dftProd (fun v ↦ ((P v).toNat : ℂ)) ξ -
      ZMod.dftProd (fun v ↦ ((C v).toNat : ℂ)) ξ = ZMod.dftProd diff ξ := by
    intro ξ
    exact (congrFun (ZMod.dftProd_sub fP fC) ξ).symm
  have hparseval := ZMod.sum_norm_sq_dftProd diff
  have hnorm_eq : ∑ v : ZMod N × ZMod N, ‖diff v‖ ^ 2 =
      ∑ v : ZMod N × ZMod N, |((P v).toNat : ℝ) - ((C v).toNat : ℝ)| ^ 2 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcast : diff v = (((((P v).toNat : ℝ) - ((C v).toNat : ℝ)) : ℝ) : ℂ) := by
      simp only [diff, fP, fC, Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_natCast]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N × ZMod N))
    (fun _ ↦ (1 : ℝ)) (fun ξ ↦ ‖ZMod.dftProd diff ξ‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hcard] at hcs
  have hsq : spectralDistortion P C ^ 2 ≤ (N : ℝ) ^ 2 * mse2D P C := by
    unfold spectralDistortion mse2D
    dsimp only
    simp_rw [hsub]
    calc
      ((1 / (N : ℝ) ^ 2) * ∑ ξ, ‖ZMod.dftProd diff ξ‖) ^ 2
        = (1 / (N : ℝ) ^ 2) ^ 2 * (∑ ξ, ‖ZMod.dftProd diff ξ‖) ^ 2 := by ring
      _ ≤ (1 / (N : ℝ) ^ 2) ^ 2 * ((N : ℝ) ^ 2 * ∑ ξ, ‖ZMod.dftProd diff ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (1 / (N : ℝ) ^ 2) ^ 2 *
            ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * ∑ v, |((P v).toNat : ℝ) - ((C v).toNat : ℝ)| ^ 2)) := by
          rw [hparseval, hnorm_eq]
      _ = (N : ℝ) ^ 2 * ((1 / (N : ℝ) ^ 2) *
            ∑ v, |((P v).toNat : ℝ) - ((C v).toNat : ℝ)| ^ 2) := by
          field_simp [hNne]
  have hmse : 0 ≤ mse2D P C :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc
    spectralDistortion P C = Real.sqrt (spectralDistortion P C ^ 2) :=
      (Real.sqrt_sq (spectralDistortion_nonneg P C)).symm
    _ ≤ Real.sqrt ((N : ℝ) ^ 2 * mse2D P C) := Real.sqrt_le_sqrt hsq
    _ = (N : ℝ) * Real.sqrt (mse2D P C) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hNpos)]

/-- Structural Similarity Index Measure (`paper.md:439`):
$\mathrm{SSIM}(a, b) = \frac{(2\mu_a\mu_b + C_1)(2\sigma_{ab} + C_2)}
{(\mu_a^2 + \mu_b^2 + C_1)(\sigma_a^2 + \sigma_b^2 + C_2)}$. -/
noncomputable def ssim {n : ℕ} (C₁ C₂ : ℝ) (a b : Fin n → ℝ) : ℝ :=
  ((2 * sampleMean a * sampleMean b + C₁) * (2 * sampleCov a b + C₂)) /
    ((sampleMean a ^ 2 + sampleMean b ^ 2 + C₁) * (sampleVar a + sampleVar b + C₂))

/-- For perfectly identical images, `SSIM(a, a) = 1` whenever `C₁ > 0` and `C₂ > 0`
(`paper.md:439`). -/
theorem ssim_self {n : ℕ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (a : Fin n → ℝ) :
    ssim C₁ C₂ a a = 1 := by
  have hv : 0 ≤ sampleVar a := sampleVar_nonneg a
  have hd1 : 0 < sampleMean a ^ 2 + sampleMean a ^ 2 + C₁ := by nlinarith [sq_nonneg (sampleMean a)]
  have hd2 : 0 < sampleVar a + sampleVar a + C₂ := by linarith
  have hd : (sampleMean a ^ 2 + sampleMean a ^ 2 + C₁) * (sampleVar a + sampleVar a + C₂) ≠ 0 :=
    ne_of_gt (mul_pos hd1 hd2)
  unfold ssim
  have hcov : sampleCov a a = sampleVar a := rfl
  rw [hcov]
  have hnum : (2 * sampleMean a * sampleMean a + C₁) * (2 * sampleVar a + C₂) =
      (sampleMean a ^ 2 + sampleMean a ^ 2 + C₁) * (sampleVar a + sampleVar a + C₂) := by ring
  rw [hnum, div_self hd]

/-- `SSIM` is symmetric in `a` and `b`. -/
theorem ssim_comm {n : ℕ} (C₁ C₂ : ℝ) (a b : Fin n → ℝ) :
    ssim C₁ C₂ a b = ssim C₁ C₂ b a := by
  have hcov : sampleCov a b = sampleCov b a := by
    unfold sampleCov
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  unfold ssim
  rw [hcov]
  ring

/-- `|SSIM(a, b)| ≤ 1` for nonnegative signals and positive stabilization constants `C₁, C₂ > 0`. -/
theorem abs_ssim_le_one {n : ℕ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    |ssim C₁ C₂ a b| ≤ 1 := by
  have hma : 0 ≤ sampleMean a := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ha i)
  have hmb : 0 ≤ sampleMean b := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hb i)
  have hva : 0 ≤ sampleVar a := sampleVar_nonneg a
  have hvb : 0 ≤ sampleVar b := sampleVar_nonneg b
  have hd1 : 0 < sampleMean a ^ 2 + sampleMean b ^ 2 + C₁ := by
    nlinarith [sq_nonneg (sampleMean a), sq_nonneg (sampleMean b)]
  have hd2 : 0 < sampleVar a + sampleVar b + C₂ := by linarith
  have h1 : |2 * sampleMean a * sampleMean b + C₁| ≤ sampleMean a ^ 2 + sampleMean b ^ 2 + C₁ := by
    rw [abs_of_pos (by nlinarith)]
    nlinarith [sq_nonneg (sampleMean a - sampleMean b)]
  have hcov : 2 * |sampleCov a b| ≤ sampleVar a + sampleVar b := by
    have hcs := sampleCov_sq_le a b
    have ham : 2 * Real.sqrt (sampleVar a * sampleVar b) ≤ sampleVar a + sampleVar b := by
      have hsq : (Real.sqrt (sampleVar a) - Real.sqrt (sampleVar b)) ^ 2 ≥ 0 := sq_nonneg _
      have hmul : Real.sqrt (sampleVar a * sampleVar b) =
          Real.sqrt (sampleVar a) * Real.sqrt (sampleVar b) := Real.sqrt_mul hva _
      nlinarith [Real.sq_sqrt hva, Real.sq_sqrt hvb]
    have hle : |sampleCov a b| ≤ Real.sqrt (sampleVar a * sampleVar b) := by
      calc
        |sampleCov a b| = Real.sqrt (sampleCov a b ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (sampleVar a * sampleVar b) := Real.sqrt_le_sqrt hcs
    linarith
  have h2 : |2 * sampleCov a b + C₂| ≤ sampleVar a + sampleVar b + C₂ := by
    rw [abs_le]
    have hcov' := abs_le.mp (show |sampleCov a b| ≤ (sampleVar a + sampleVar b) / 2 by linarith)
    constructor <;> linarith
  unfold ssim
  rw [abs_div, abs_mul, abs_of_pos (mul_pos hd1 hd2), div_le_one (mul_pos hd1 hd2)]
  exact mul_le_mul h1 h2 (abs_nonneg _) (le_of_lt hd1)

/-- Single-feature similarity term used in FSIM (`paper.md:443`):
$S(f_a, f_b) = \frac{2 f_a f_b + c}{f_a^2 + f_b^2 + c}$. -/
noncomputable def fsimFeature (c f_a f_b : ℝ) : ℝ :=
  (2 * f_a * f_b + c) / (f_a ^ 2 + f_b ^ 2 + c)

/-- Combined Feature Similarity Index Measure (`paper.md:443`), multiplying phase congruency
(`PC`) and gradient magnitude (`GM`) feature similarities. -/
noncomputable def fsim (c_pc c_gm pc_a pc_b gm_a gm_b : ℝ) : ℝ :=
  fsimFeature c_pc pc_a pc_b * fsimFeature c_gm gm_a gm_b

/-- Single-feature similarity equals `1` for identical features when `c > 0`. -/
theorem fsimFeature_self {c : ℝ} (hc : 0 < c) (f : ℝ) : fsimFeature c f f = 1 := by
  have hd : 0 < f ^ 2 + f ^ 2 + c := by nlinarith [sq_nonneg f]
  unfold fsimFeature
  have hnum : 2 * f * f + c = f ^ 2 + f ^ 2 + c := by ring
  rw [hnum, div_self (ne_of_gt hd)]

/-- For perfectly identical features, `FSIM = 1` when `c_pc, c_gm > 0` (`paper.md:443`). -/
theorem fsim_self {c_pc c_gm : ℝ} (hpc : 0 < c_pc) (hgm : 0 < c_gm) (pc gm : ℝ) :
    fsim c_pc c_gm pc pc gm gm = 1 := by
  rw [fsim, fsimFeature_self hpc, fsimFeature_self hgm, one_mul]

/-- `FSIM` is symmetric in the two images' feature pairs. -/
theorem fsim_comm (c_pc c_gm pc_a pc_b gm_a gm_b : ℝ) :
    fsim c_pc c_gm pc_a pc_b gm_a gm_b = fsim c_pc c_gm pc_b pc_a gm_b gm_a := by
  unfold fsim fsimFeature
  ring

/-- `fsimFeature` lies in `(0, 1]` for nonnegative features and `c > 0`. -/
theorem fsimFeature_bounds {c f_a f_b : ℝ} (hc : 0 < c) (ha : 0 ≤ f_a) (hb : 0 ≤ f_b) :
    0 < fsimFeature c f_a f_b ∧ fsimFeature c f_a f_b ≤ 1 := by
  have hd : 0 < f_a ^ 2 + f_b ^ 2 + c := by nlinarith [sq_nonneg f_a, sq_nonneg f_b]
  have hn : 0 < 2 * f_a * f_b + c := by nlinarith
  unfold fsimFeature
  refine ⟨div_pos hn hd, (div_le_one hd).mpr ?_⟩
  nlinarith [sq_nonneg (f_a - f_b)]

/-- `FSIM` lies in `(0, 1]` for nonnegative features and positive constants `c_pc, c_gm > 0`. -/
theorem fsim_bounds {c_pc c_gm pc_a pc_b gm_a gm_b : ℝ}
    (hpc : 0 < c_pc) (hgm : 0 < c_gm)
    (hpa : 0 ≤ pc_a) (hpb : 0 ≤ pc_b) (hga : 0 ≤ gm_a) (hgb : 0 ≤ gm_b) :
    0 < fsim c_pc c_gm pc_a pc_b gm_a gm_b ∧ fsim c_pc c_gm pc_a pc_b gm_a gm_b ≤ 1 := by
  have ⟨h1p, h1le⟩ := fsimFeature_bounds hpc hpa hpb
  have ⟨h2p, h2le⟩ := fsimFeature_bounds hgm hga hgb
  unfold fsim
  exact ⟨mul_pos h1p h2p, by nlinarith⟩

end Papers.arxiv_2207_05475
