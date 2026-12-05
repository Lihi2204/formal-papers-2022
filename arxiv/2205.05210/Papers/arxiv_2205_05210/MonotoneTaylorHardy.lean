module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Shuan Tang, Xiaogao Feng,
   "Hilbert-type operators acting between weighted Fock spaces", arXiv:2205.05210,
   https://arxiv.org/abs/2205.05210, DOI: https://doi.org/10.1007/s11785-022-01284-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05210.DiskRemarks

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Hardy Inequality Infrastructure and Property $(\star)$ for $H^p(\mathbb{D})$ ($1 < p < \infty$)

Establishes the continuous and head discrete Hardy inequalities, Abel summation bounds, and
two-sided $L^p(\mathbb{T})$ radial mean estimates for monotone real power series, proving
Remark 6.1(1) (`mem_diskHardy_iff_summable_of_antitone`, `hasMonotoneTaylorProperty_diskHardy`)
and Proposition 6.2 for `DiskHardySpace p` under standard Lean axioms for all $1 < p < \infty$.

## Main declarations

* `Papers.«arxiv-2205.05210».continuous_hardy_ineq`,
  `Papers.«arxiv-2205.05210».discrete_hardy_head`: continuous and head discrete Hardy
  inequalities.
* `Papers.«arxiv-2205.05210».powerSeriesFun`,
  `Papers.«arxiv-2205.05210».powerSeriesFun_radialMean_lower`,
  `Papers.«arxiv-2205.05210».powerSeriesFun_radialMean_upper`: two-sided $L^p$ circle bounds.
* `Papers.«arxiv-2205.05210».mem_diskHardy_iff_summable_of_antitone`,
  `Papers.«arxiv-2205.05210».hasMonotoneTaylorProperty_diskHardy`,
  `Papers.«arxiv-2205.05210».one_le_of_isBoundedDiskHilbertTypeOp_diskHardy`: explicit-exponent
  characterization (`G = p - 2`), Property $(\star)$, and Proposition 6.2 bound $1 \le \lambda$ for
  `DiskHardySpace p` ($1 < p < \infty$).

## Source correspondence

From `main.tex`, Section 6, lines 460--514.
-/

public noncomputable section

namespace Papers.arxiv_2205_05210

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Elementary Hardy Inequalities -/

/-- Elementary power difference bound $b^p - a^p \le p (b - a) b^{p - 1}$ for $p > 1$. -/
theorem rpow_sub_rpow_le {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ p - a ^ p ≤ p * (b - a) * b ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / p) (w₂ := (p - 1) / p)
    (p₁ := a ^ p) (p₂ := b ^ p) (by positivity) (div_nonneg (sub_nonneg.mpr hp.le) hp0.le)
    (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p) (by field_simp [hp0.ne']; ring)
  rw [← Real.rpow_mul ha, mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul hb, show p * ((p - 1) / p) = p - 1 by field_simp [hp0.ne']] at hgm
  have hmul : p * (a * b ^ (p - 1)) ≤ p * (1 / p * a ^ p + (p - 1) / p * b ^ p) :=
    mul_le_mul_of_nonneg_left hgm hp0.le
  have hbp : b * b ^ (p - 1) = b ^ p := by
    rcases hb.eq_or_lt with rfl | hb_pos
    · rw [zero_mul, Real.zero_rpow hp0.ne']
    · rw [← Real.rpow_one_add' hb_pos.le (by linarith : 1 + (p - 1) ≠ 0)]; congr 1; ring
  have hrhs : p * (1 / p * a ^ p + (p - 1) / p * b ^ p) = a ^ p + (p - 1) * b ^ p := by
    field_simp [hp0.ne']
  rw [hrhs] at hmul
  nlinarith

/-- Continuous Hardy inequality on $(0, T]$ for non-negative continuous functions ($p > 1$). -/
theorem continuous_hardy_ineq {p T : ℝ} (hp : 1 < p) (hT : 0 < T) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 T)) (hg_nn : ∀ t ∈ Icc 0 T, 0 ≤ g t) :
    let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
    IntegrableOn (fun t : ℝ ↦ (t⁻¹ * G t) ^ p) (Ioc 0 T) ∧
      ∫ t in Ioc (0 : ℝ) T, (t⁻¹ * G t) ^ p ≤
        (p / (p - 1)) ^ p * ∫ t in Ioc (0 : ℝ) T, g t ^ p := by
  intro G
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hg_le_M : ∀ t ∈ Icc 0 T, g t ≤ M := fun t ht ↦
    (le_abs_self (g t)).trans ((hM₀ t ht).trans (le_max_left M₀ 0))
  have hG_nn : ∀ t ∈ Icc 0 T, 0 ≤ G t := fun t ht ↦
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hg_nn s ⟨hs.1, hs.2.trans ht.2⟩
  have hG_le : ∀ t ∈ Icc 0 T, G t ≤ M * t := fun t ht ↦ by
    have hmono := intervalIntegral.integral_mono_on ht.1
      ((hg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (intervalIntegrable_const (μ := volume)) fun s hs ↦ hg_le_M s ⟨hs.1, hs.2.trans ht.2⟩
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  have hG_cont : ContinuousOn G (Icc 0 T) :=
    (intervalIntegral.continuousOn_primitive (μ := volume)
      (hg_cont.integrableOn_compact (μ := volume) isCompact_Icc)).congr fun t ht ↦ by
      dsimp only [G]; rw [intervalIntegral.integral_of_le ht.1]
  have hF_meas : AEStronglyMeasurable (fun t : ℝ ↦ (t⁻¹ * G t) ^ p)
      (volume.restrict (Ioc 0 T)) := by
    have hc : ContinuousOn (fun t : ℝ ↦ (t⁻¹ * G t) ^ p) (Ioc 0 T) :=
      ((continuousOn_id.inv₀ fun t (ht : t ∈ Ioc 0 T) ↦ ht.1.ne').mul
        (hG_cont.mono Ioc_subset_Icc_self)).rpow_const fun _ _ ↦ Or.inr hp0.le
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntegrableOn (fun t : ℝ ↦ (t⁻¹ * G t) ^ p) (Ioc 0 T) := by
    refine (integrableOn_const (C := M ^ p) (by simp)).mono' hF_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hle : t⁻¹ * G t ≤ M := by
      have h1 := mul_le_mul_of_nonneg_left (hG_le t (Ioc_subset_Icc_self ht))
        (inv_pos.mpr ht.1).le
      rwa [← mul_assoc, mul_comm t⁻¹ M, mul_assoc, inv_mul_cancel₀ ht.1.ne', mul_one] at h1
    have hnn : 0 ≤ t⁻¹ * G t :=
      mul_nonneg (inv_pos.mpr ht.1).le (hG_nn t (Ioc_subset_Icc_self ht))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn p)]
    exact Real.rpow_le_rpow hnn hle hp0.le
  have hgp_int : IntegrableOn (fun t : ℝ ↦ g t ^ p) (Ioc 0 T) := by
    have hc : ContinuousOn (fun t : ℝ ↦ g t ^ p) (Icc 0 T) :=
      hg_cont.rpow_const fun _ _ ↦ Or.inr hp0.le
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h_eps : ∀ ε ∈ Ioo 0 T,
      ∫ t in Ioc ε T, (t⁻¹ * G t) ^ p ≤
        (p / (p - 1)) * M ^ p * ε + (p / (p - 1)) ^ p * ∫ t in Ioc 0 T, g t ^ p := by
    intro ε ⟨hε0, hεT⟩
    let H : ℝ → ℝ := fun t ↦ -(p - 1)⁻¹ * t ^ (1 - p) * G t ^ p
    have hH_cont : ContinuousOn H (Icc ε T) := by
      refine (continuousOn_const.mul (continuousOn_id.rpow_const fun t (ht : t ∈ Icc ε T) ↦
        Or.inl (hε0.trans_le ht.1).ne')).mul ?_
      exact (hG_cont.mono (Icc_subset_Icc_left hε0.le)).rpow_const fun _ _ ↦ Or.inr hp0.le
    have hH_deriv : ∀ t ∈ Ioo ε T, HasDerivAt H
        ((t⁻¹ * G t) ^ p - (p / (p - 1)) * (t⁻¹ * G t) ^ (p - 1) * g t) t := by
      intro t ⟨hεt, htT⟩
      have ht_pos : 0 < t := hε0.trans hεt
      have ht_icc : t ∈ Icc 0 T := ⟨ht_pos.le, htT.le⟩
      have hd_t : HasDerivAt (fun x : ℝ ↦ -(p - 1)⁻¹ * x ^ (1 - p)) (t ^ (-p)) t := by
        have h1 := (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := 1 - p)).const_mul
          (-(p - 1)⁻¹)
        convert h1 using 1
        rw [show (1 - p) - 1 = -p by ring, ← mul_assoc]
        field_simp [hp1.ne']
        ring
      have hg_at : ContinuousAt g t := hg_cont.continuousAt (Icc_mem_nhds ht_pos htT)
      have hG_at : HasDerivAt G (g t) t := by
        have hci : IntervalIntegrable g volume 0 t :=
          (hg_cont.mono (Icc_subset_Icc_right htT.le)).intervalIntegrable_of_Icc ht_pos.le
        have hmeas_at : StronglyMeasurableAtFilter g (𝓝 t) volume :=
          ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
            (fun y hy ↦ hg_cont.continuousAt (Icc_mem_nhds (hε0.trans hy.1) hy.2)) t ⟨hεt, htT⟩
        exact intervalIntegral.integral_hasDerivAt_right hci hmeas_at hg_at
      have hd_Gp : HasDerivAt (fun x : ℝ ↦ G x ^ p) (p * G t ^ (p - 1) * g t) t := by
        convert hG_at.rpow_const (Or.inr hp.le) using 1
        ring
      have hmul := hd_t.mul hd_Gp
      convert hmul using 1
      have h1 : t ^ (-p) * G t ^ p = (t⁻¹ * G t) ^ p := by
        rw [Real.rpow_neg ht_pos.le, ← Real.inv_rpow ht_pos.le,
          Real.mul_rpow (inv_pos.mpr ht_pos).le (hG_nn t ht_icc)]
      have h2 : -(p - 1)⁻¹ * t ^ (1 - p) * (p * G t ^ (p - 1) * g t) =
          -(p / (p - 1) * (t⁻¹ * G t) ^ (p - 1) * g t) := by
        rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg ht_pos.le,
          ← Real.inv_rpow ht_pos.le]
        rw [show -(p - 1)⁻¹ * t⁻¹ ^ (p - 1) * (p * G t ^ (p - 1) * g t) =
            -(p / (p - 1)) * (t⁻¹ ^ (p - 1) * G t ^ (p - 1)) * g t by ring,
          ← Real.mul_rpow (inv_pos.mpr ht_pos).le (hG_nn t ht_icc)]
        ring
      rw [h1, h2]; ring
    have h_rhs_int : IntervalIntegrable
        (fun t : ℝ ↦ (t⁻¹ * G t) ^ p - (p / (p - 1)) * (t⁻¹ * G t) ^ (p - 1) * g t)
        volume ε T := by
      have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹ * G t) (Icc ε T) :=
        (continuousOn_id.inv₀ fun t (ht : t ∈ Icc ε T) ↦ (hε0.trans_le ht.1).ne').mul
          (hG_cont.mono (Icc_subset_Icc_left hε0.le))
      have hc : ContinuousOn
          (fun t : ℝ ↦ (t⁻¹ * G t) ^ p - (p / (p - 1)) * (t⁻¹ * G t) ^ (p - 1) * g t)
          (Icc ε T) :=
        (hinv.rpow_const fun _ _ ↦ Or.inr hp0.le).sub
          ((continuousOn_const.mul (hinv.rpow_const fun _ _ ↦ Or.inr hp1.le)).mul
            (hg_cont.mono (Icc_subset_Icc_left hε0.le)))
      exact hc.intervalIntegrable_of_Icc hεT.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hεT.le hH_cont
      hH_deriv h_rhs_int
    have hHT : H T ≤ 0 := by
      dsimp only [H]
      have : 0 ≤ (p - 1)⁻¹ * T ^ (1 - p) * G T ^ p :=
        mul_nonneg (mul_nonneg (inv_pos.mpr hp1).le (Real.rpow_nonneg hT.le _))
          (Real.rpow_nonneg (hG_nn T ⟨hT.le, le_rfl⟩) _)
      linarith
    have hHε : -H ε ≤ (p - 1)⁻¹ * M ^ p * ε := by
      dsimp only [H]
      have hGε : G ε ^ p ≤ (M * ε) ^ p :=
        Real.rpow_le_rpow (hG_nn ε ⟨hε0.le, hεT.le⟩) (hG_le ε ⟨hε0.le, hεT.le⟩) hp0.le
      rw [Real.mul_rpow hM_nn hε0.le] at hGε
      have hmul : (p - 1)⁻¹ * ε ^ (1 - p) * G ε ^ p ≤
          (p - 1)⁻¹ * ε ^ (1 - p) * (M ^ p * ε ^ p) :=
        mul_le_mul_of_nonneg_left hGε
          (mul_nonneg (inv_pos.mpr hp1).le (Real.rpow_nonneg hε0.le _))
      have heq : (p - 1)⁻¹ * ε ^ (1 - p) * (M ^ p * ε ^ p) = (p - 1)⁻¹ * M ^ p * ε := by
        calc (p - 1)⁻¹ * ε ^ (1 - p) * (M ^ p * ε ^ p)
            = (p - 1)⁻¹ * M ^ p * (ε ^ (1 - p) * ε ^ p) := by ring
          _ = (p - 1)⁻¹ * M ^ p * ε := by
            rw [← Real.rpow_add hε0, show (1 - p) + p = 1 by ring, Real.rpow_one]
      linarith
    have hIoc_le : ∫ t in Ioc ε T, (t⁻¹ * G t) ^ p -
        (p / (p - 1)) * (t⁻¹ * G t) ^ (p - 1) * g t ≤ (p - 1)⁻¹ * M ^ p * ε := by
      rw [← intervalIntegral.integral_of_le hεT.le, hftc]; linarith
    have h_young : ∀ t ∈ Ioc ε T,
        (p / (p - 1)) * (t⁻¹ * G t) ^ (p - 1) * g t ≤
          ((p - 1) / p) * (t⁻¹ * G t) ^ p +
            (1 / p) * ((p / (p - 1)) ^ p * g t ^ p) := by
      intro t ht
      have ht0 : 0 < t := hε0.trans ht.1
      have htc : t ∈ Icc 0 T := ⟨ht0.le, ht.2⟩
      have hA_nn : 0 ≤ t⁻¹ * G t := mul_nonneg (inv_pos.mpr ht0).le (hG_nn t htc)
      have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := (p - 1) / p) (w₂ := 1 / p)
        (p₁ := (t⁻¹ * G t) ^ p) (p₂ := (p / (p - 1) * g t) ^ p)
        (div_nonneg hp1.le hp0.le) (by positivity)
        (Real.rpow_nonneg hA_nn p)
        (Real.rpow_nonneg (mul_nonneg (div_nonneg hp0.le hp1.le) (hg_nn t htc)) p)
        (by field_simp [hp0.ne']; ring)
      rw [← Real.rpow_mul hA_nn, show p * ((p - 1) / p) = p - 1 by field_simp [hp0.ne'],
        ← Real.rpow_mul (mul_nonneg (div_nonneg hp0.le hp1.le) (hg_nn t htc)),
        mul_one_div_cancel hp0.ne', Real.rpow_one,
        Real.mul_rpow (div_nonneg hp0.le hp1.le) (hg_nn t htc)] at hgm
      nlinarith
    have hF_ε : IntegrableOn (fun t : ℝ ↦ (t⁻¹ * G t) ^ p) (Ioc ε T) :=
      hF_int.mono_set (Ioc_subset_Ioc_left hε0.le)
    have hgp_ε : IntegrableOn (fun t : ℝ ↦ g t ^ p) (Ioc ε T) :=
      hgp_int.mono_set (Ioc_subset_Ioc_left hε0.le)
    have hmid_ε : IntegrableOn (fun t : ℝ ↦ (p / (p - 1)) * (t⁻¹ * G t) ^ (p - 1) * g t)
        (Ioc ε T) := by
      have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹ * G t) (Icc ε T) :=
        (continuousOn_id.inv₀ fun t (ht : t ∈ Icc ε T) ↦ (hε0.trans_le ht.1).ne').mul
          (hG_cont.mono (Icc_subset_Icc_left hε0.le))
      have hc : ContinuousOn (fun t : ℝ ↦ (p / (p - 1)) * (t⁻¹ * G t) ^ (p - 1) * g t)
          (Icc ε T) :=
        (continuousOn_const.mul (hinv.rpow_const fun _ _ ↦ Or.inr hp1.le)).mul
          (hg_cont.mono (Icc_subset_Icc_left hε0.le))
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    let I : ℝ := ∫ t in Ioc ε T, (t⁻¹ * G t) ^ p
    let J : ℝ := ∫ t in Ioc ε T, (p / (p - 1)) * (t⁻¹ * G t) ^ (p - 1) * g t
    have hsub_int : I - J ≤ (p - 1)⁻¹ * M ^ p * ε := by
      dsimp only [I, J]; rw [← integral_sub hF_ε hmid_ε]; exact hIoc_le
    have hy_int : J ≤ ((p - 1) / p) * I +
        (1 / p) * ((p / (p - 1)) ^ p * ∫ t in Ioc ε T, g t ^ p) := by
      calc J ≤ ∫ t in Ioc ε T, ((p - 1) / p) * (t⁻¹ * G t) ^ p +
              ((1 / p) * (p / (p - 1)) ^ p) * g t ^ p :=
            setIntegral_mono_on hmid_ε ((hF_ε.const_mul _).add (hgp_ε.const_mul _))
              measurableSet_Ioc fun t ht ↦ by simpa [Pi.add_apply, mul_assoc] using h_young t ht
        _ = ((p - 1) / p) * I + (1 / p) * ((p / (p - 1)) ^ p * ∫ t in Ioc ε T, g t ^ p) := by
            rw [integral_add (hF_ε.const_mul _) (hgp_ε.const_mul _),
              integral_const_mul, integral_const_mul, mul_assoc (1 / p)]
    have hgp_mono : ∫ t in Ioc ε T, g t ^ p ≤ ∫ t in Ioc 0 T, g t ^ p :=
      setIntegral_mono_set hgp_int (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        Real.rpow_nonneg (hg_nn t (Ioc_subset_Icc_self ht)) p)
        (Ioc_subset_Ioc_left hε0.le).eventuallySubset
    have h1p : (1 / p) * I ≤ (p - 1)⁻¹ * M ^ p * ε +
        (1 / p) * ((p / (p - 1)) ^ p * ∫ t in Ioc 0 T, g t ^ p) := by
      have hfrac : (1 : ℝ) - (p - 1) / p = 1 / p := by field_simp [hp0.ne']; ring
      have hgp_mul : (1 / p) * ((p / (p - 1)) ^ p * ∫ t in Ioc ε T, g t ^ p) ≤
          (1 / p) * ((p / (p - 1)) ^ p * ∫ t in Ioc 0 T, g t ^ p) := by gcongr
      calc (1 / p) * I = (1 - (p - 1) / p) * I := by rw [hfrac]
        _ = I - ((p - 1) / p) * I := by ring
        _ ≤ _ := by linarith [hsub_int, hy_int, hgp_mul]
    calc I = p * ((1 / p) * I) := by field_simp [hp0.ne']
      _ ≤ p * ((p - 1)⁻¹ * M ^ p * ε +
            (1 / p) * ((p / (p - 1)) ^ p * ∫ t in Ioc 0 T, g t ^ p)) :=
          mul_le_mul_of_nonneg_left h1p hp0.le
      _ = (p / (p - 1)) * M ^ p * ε + (p / (p - 1)) ^ p * ∫ t in Ioc 0 T, g t ^ p := by
          field_simp [hp0.ne', hp1.ne']
  refine ⟨hF_int, ?_⟩
  let seq : ℕ → ℝ := fun n ↦ T / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo 0 T := fun n ↦ by
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨div_pos hT (by linarith), div_lt_self hT hn⟩
  have hseq_lim : Tendsto seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hLHS_lim :
      Tendsto (fun n : ℕ ↦ ∫ t in Ioc (seq n) T, (t⁻¹ * G t) ^ p) atTop
        (𝓝 (∫ t in Ioc 0 T, (t⁻¹ * G t) ^ p)) := by
    have heq : (fun n : ℕ ↦ ∫ t in Ioc (seq n) T, (t⁻¹ * G t) ^ p) =
        fun n : ℕ ↦ ∫ t in Ioc 0 T, (Ioc (seq n) T).indicator (fun t ↦ (t⁻¹ * G t) ^ p) t := by
      funext n
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc_left (hseq_mem n).1.le)]
    rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ ‖(t⁻¹ * G t) ^ p‖)
      (Eventually.of_forall fun n ↦ hF_meas.indicator measurableSet_Ioc)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun t ↦
        norm_indicator_le_norm_self _ _)
      hF_int.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hlt : ∀ᶠ n : ℕ in atTop, seq n < t := (tendsto_order.mp hseq_lim).2 t ht.1
    refine tendsto_const_nhds.congr' (hlt.mono fun n hn ↦ ?_)
    exact (indicator_of_mem (mem_Ioc.mpr ⟨hn, ht.2⟩) (fun t ↦ (t⁻¹ * G t) ^ p)).symm
  have hRHS_lim :
      Tendsto (fun n : ℕ ↦
        (p / (p - 1)) * M ^ p * seq n + (p / (p - 1)) ^ p * ∫ t in Ioc 0 T, g t ^ p)
        atTop (𝓝 ((p / (p - 1)) ^ p * ∫ t in Ioc 0 T, g t ^ p)) := by
    simpa using ((tendsto_const_nhds.mul hseq_lim).add tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim
    (Eventually.of_forall fun n ↦ h_eps _ (hseq_mem n))

private lemma discrete_hardy_head_fin {p : ℝ} (hp : 1 < p) {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (K : ℕ) :
    ∑ k ∈ Finset.range K,
        ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * (∑ n ∈ Finset.range (k + 1), c n) ^ p ≤
      (2 * p) ^ p * ∑ n ∈ Finset.range K, ((n + 1 : ℕ) : ℝ) ^ (p - 2) * c n ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let S : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range (k + 1), c n
  let Sp : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range k, c n
  let A : ℕ → ℝ := fun k ↦ (((k + 1 : ℕ) : ℝ))⁻¹
  have hS_nn : ∀ k, 0 ≤ S k := fun k ↦ Finset.sum_nonneg fun n _ ↦ hc n
  have hSp_nn : ∀ k, 0 ≤ Sp k := fun k ↦ Finset.sum_nonneg fun n _ ↦ hc n
  have htele : ∀ N : ℕ, ∑ k ∈ Finset.range N, (A k - A (k + 1)) * S k ^ p =
      ∑ k ∈ Finset.range N, A k * (S k ^ p - Sp k ^ p) - A N * Sp N ^ p := by
    intro N; induction N with
    | zero => simp [Sp, Real.zero_rpow hp0.ne']
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, show Sp (N + 1) = S N from rfl]
      ring
  have htele_le :
      ∑ k ∈ Finset.range K, (A k - A (k + 1)) * S k ^ p ≤
        ∑ k ∈ Finset.range K, A k * (S k ^ p - Sp k ^ p) := by
    rw [htele K]
    have hnn : 0 ≤ A K * Sp K ^ p :=
      mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.rpow_nonneg (hSp_nn K) p)
    linarith
  have hw_le : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤ 2 * (A k - A (k + 1)) := fun k ↦ by
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hdiff : A k - A (k + 1) = (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))⁻¹ := by
      dsimp only [A]; push_cast; field_simp [hk1.ne', hk2.ne']; ring
    have hle2 : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hdiff, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk1.le,
      Real.rpow_natCast, sq, inv_eq_one_div, inv_eq_one_div]
    have hden : ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ≤
        2 * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by nlinarith
    calc 1 / (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))
        = 2 / (2 * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) := by ring
      _ ≤ 2 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by gcongr
      _ = 2 * (1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) := by ring
  let L : ℝ := ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * S k ^ p
  have hy_term : ∀ k : ℕ, 2 * (A k * (S k ^ p - Sp k ^ p)) ≤
      (1 / p) * ((2 * p) ^ p * (((k + 1 : ℕ) : ℝ) ^ (p - 2) * c k ^ p)) +
        ((p - 1) / p) * (((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * S k ^ p) := fun k ↦ by
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsub : S k - Sp k = c k := by
      dsimp only [S, Sp]; rw [Finset.sum_range_succ]; ring
    have hrpow := rpow_sub_rpow_le hp (hSp_nn k) (hS_nn k)
    rw [hsub] at hrpow
    have hA_le : 2 * (A k * (S k ^ p - Sp k ^ p)) ≤
        (2 * p) * (((k + 1 : ℕ) : ℝ)⁻¹ * c k * S k ^ (p - 1)) := by
      have := mul_le_mul_of_nonneg_left hrpow (mul_nonneg zero_le_two (inv_pos.mpr hk1).le)
      dsimp only [A]; linarith
    have hp1_nonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ ((p - 2) / p) * c k :=
      mul_nonneg (Real.rpow_nonneg hk1.le _) (hc k)
    have hp2_nonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (-2 / p) * S k :=
      mul_nonneg (Real.rpow_nonneg hk1.le _) (hS_nn k)
    have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / p) (w₂ := (p - 1) / p)
      (p₁ := (2 * p * (((k + 1 : ℕ) : ℝ) ^ ((p - 2) / p) * c k)) ^ p)
      (p₂ := (((k + 1 : ℕ) : ℝ) ^ (-2 / p) * S k) ^ p)
      (by positivity) (div_nonneg hp1.le hp0.le)
      (Real.rpow_nonneg (mul_nonneg (by positivity) hp1_nonneg) p)
      (Real.rpow_nonneg hp2_nonneg p) (by field_simp [hp0.ne']; ring)
    rw [← Real.rpow_mul (mul_nonneg (by positivity) hp1_nonneg),
      mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul hp2_nonneg, show p * ((p - 1) / p) = p - 1 by field_simp [hp0.ne'],
      Real.mul_rpow (Real.rpow_nonneg hk1.le _) (hS_nn k),
      ← Real.rpow_mul hk1.le, show (-2 / p) * (p - 1) = (-2 * (p - 1)) / p by ring] at hgm
    have hpow_eq : ((k + 1 : ℕ) : ℝ) ^ ((p - 2) / p) * ((k + 1 : ℕ) : ℝ) ^ (-2 * (p - 1) / p) =
        ((k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [← Real.rpow_add hk1,
        show (p - 2) / p + -2 * (p - 1) / p = -1 by field_simp [hp0.ne']; ring,
        Real.rpow_neg_one]
    have hlhs :
        2 * p * (((k + 1 : ℕ) : ℝ) ^ ((p - 2) / p) * c k) *
            (((k + 1 : ℕ) : ℝ) ^ (-2 * (p - 1) / p) * S k ^ (p - 1)) =
          2 * p * (((k + 1 : ℕ) : ℝ)⁻¹ * c k * S k ^ (p - 1)) := by
      calc _ = 2 * p * ((((k + 1 : ℕ) : ℝ) ^ ((p - 2) / p) *
            ((k + 1 : ℕ) : ℝ) ^ (-2 * (p - 1) / p)) * c k * S k ^ (p - 1)) := by ring
        _ = _ := by rw [hpow_eq]
    rw [hlhs, Real.mul_rpow (by positivity) hp1_nonneg,
      Real.mul_rpow (Real.rpow_nonneg hk1.le _) (hc k), ← Real.rpow_mul hk1.le,
      show (p - 2) / p * p = p - 2 by field_simp [hp0.ne'],
      Real.mul_rpow (Real.rpow_nonneg hk1.le _) (hS_nn k), ← Real.rpow_mul hk1.le,
      show (-2 / p) * p = -2 by field_simp [hp0.ne']] at hgm
    nlinarith
  have hL_le : L ≤ (1 / p) * ((2 * p) ^ p *
        ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) ^ (p - 2) * c k ^ p) +
      ((p - 1) / p) * L := by
    calc L ≤ ∑ k ∈ Finset.range K, (2 * (A k - A (k + 1))) * S k ^ p :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (hw_le k) (Real.rpow_nonneg (hS_nn k) p)
      _ = 2 * ∑ k ∈ Finset.range K, (A k - A (k + 1)) * S k ^ p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ 2 * ∑ k ∈ Finset.range K, A k * (S k ^ p - Sp k ^ p) := by linarith
      _ = ∑ k ∈ Finset.range K, 2 * (A k * (S k ^ p - Sp k ^ p)) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range K,
            ((1 / p) * ((2 * p) ^ p * (((k + 1 : ℕ) : ℝ) ^ (p - 2) * c k ^ p)) +
              ((p - 1) / p) * (((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * S k ^ p)) :=
          Finset.sum_le_sum fun k _ ↦ hy_term k
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsplit : L - ((p - 1) / p) * L = (1 / p) * L := by
    calc L - ((p - 1) / p) * L = (1 - (p - 1) / p) * L := by ring
      _ = (1 / p) * L := by rw [show (1 : ℝ) - (p - 1) / p = 1 / p by field_simp [hp0.ne']; ring]
  have h1p : (1 / p) * L ≤ (1 / p) * ((2 * p) ^ p *
      ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) ^ (p - 2) * c k ^ p) := by
    linarith [hL_le, hsplit]
  have hmul := mul_le_mul_of_nonneg_left h1p hp0.le
  rwa [← mul_assoc, mul_one_div_cancel hp0.ne', one_mul,
    ← mul_assoc, mul_one_div_cancel hp0.ne', one_mul] at hmul

/-- Discrete head Hardy inequality with weight $(k + 1)^{-2}$ ($p > 1$). -/
theorem discrete_hardy_head {p : ℝ} (hp : 1 < p) {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hc_sum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (p - 2) * c n ^ p)) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * (∑ n ∈ Finset.range (k + 1), c n) ^ p) ∧
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * (∑ n ∈ Finset.range (k + 1), c n) ^ p ≤
        (2 * p) ^ p * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (p - 2) * c n ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbd : ∀ K : ℕ,
      ∑ k ∈ Finset.range K,
          ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * (∑ n ∈ Finset.range (k + 1), c n) ^ p ≤
        (2 * p) ^ p * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (p - 2) * c n ^ p := fun K ↦
    (discrete_hardy_head_fin hp hc K).trans (mul_le_mul_of_nonneg_left
      (hc_sum.sum_le_tsum (Finset.range K) fun n _ ↦
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hc n) _))
      (by positivity))
  have hs : Summable
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * (∑ n ∈ Finset.range (k + 1), c n) ^ p) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦ hc n) p)) hbd
  exact ⟨hs, hs.tsum_le_of_sum_range_le hbd⟩

/-! ### 2. Power Series, Abel Summation, and $L^p(\mathbb{T})$ Two-Sided Bounds -/

/-- Power series $\sum_{n=0}^\infty a_n z^n$ associated with a real sequence `a`. -/
def powerSeriesFun (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (a n : ℂ) * z ^ n

/-- Definitional expansion of `powerSeriesFun`. -/
theorem powerSeriesFun_def (a : ℕ → ℝ) (z : ℂ) :
    powerSeriesFun a z = ∑' n : ℕ, (a n : ℂ) * z ^ n := by rfl

/-- Convergence of `powerSeriesFun a` on `Metric.ball (0 : ℂ) 1` for bounded `a ≥ 0`. -/
theorem hasSum_powerSeriesFun {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_anti : Antitone a)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (powerSeriesFun a z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnorm : Summable (fun n : ℕ ↦ ‖(a n : ℂ) * z ^ n‖) := by
    refine ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left (a 0)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, Complex.norm_of_nonneg (ha_nn n), norm_pow]
    exact mul_le_mul_of_nonneg_right (ha_anti (Nat.zero_le n)) (pow_nonneg (norm_nonneg z) n)
  exact hnorm.of_norm.hasSum

/-- Holomorphicity and Taylor coefficients of `powerSeriesFun a` on the open unit disc. -/
theorem differentiableOn_powerSeriesFun {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    (ha_anti : Antitone a) :
    DifferentiableOn ℂ (powerSeriesFun a) (Metric.ball (0 : ℂ) 1) ∧
      ∀ n : ℕ, entireTaylorCoeff (powerSeriesFun a) n = (a n : ℂ) :=
  entireTaylorCoeff_of_hasSum_ball zero_lt_one fun _ hz ↦
    hasSum_powerSeriesFun ha_nn ha_anti hz

/-- Termwise derivative series for `deriv (powerSeriesFun a)` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_deriv_powerSeriesFun {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    (ha_anti : Antitone a) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (a (n + 1) : ℂ) * z ^ n)
      (deriv (powerSeriesFun a) z) := by
  obtain ⟨hf_diff, hf_coeff⟩ := differentiableOn_powerSeriesFun ha_nn ha_anti
  have hd_diff : DifferentiableOn ℂ (deriv (powerSeriesFun a)) (Metric.ball (0 : ℂ) 1) :=
    hf_diff.deriv isOpen_ball
  refine (hasSum_entireTaylorCoeff_mul_pow_ball hd_diff hz).congr_fun fun n ↦ ?_
  have hn1 := hf_coeff (n + 1)
  rw [entireTaylorCoeff_def, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one] at hn1
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn_ne : (n : ℂ) + 1 ≠ 0 := mod_cast Nat.succ_ne_zero n
  have hd_coeff : entireTaylorCoeff (deriv (powerSeriesFun a)) n =
      ((n + 1 : ℕ) : ℂ) * (a (n + 1) : ℂ) := by
    rw [entireTaylorCoeff_def, ← iteratedDeriv_succ']
    field_simp [hfac_ne, hn_ne] at hn1 ⊢
    push_cast
    linear_combination hn1
  rw [hd_coeff]

/-- Summability of $(n + 1) r^n$ for $0 \le r < 1$. -/
theorem summable_nat_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) := by
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := r)
      (by rwa [Real.norm_of_nonneg hr0])
  have h0 : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  exact (h1.add h0).congr fun n ↦ by push_cast; ring

/-- Points $r e^{it}$ with $0 \le r < 1$ lie in `Metric.ball (0 : ℂ) 1`. -/
theorem circle_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0,
    mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1

/-- Continuity of $t \mapsto \|g(r e^{it})\|^p$ on $\mathbb{R}$ for $0 \le r < 1$. -/
theorem continuous_norm_circle_rpow {p : ℝ} (hp : 0 < p) {g : ℂ → ℂ}
    (hg_cont : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun t : ℝ ↦ ‖g ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ p) :=
  ((hg_cont.comp_continuous (continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)))
    (circle_mem_ball hr0 hr1)).norm).rpow_const fun _ ↦ Or.inr hp.le

private lemma norm_eval_circle_symm {c : ℕ → ℝ} {g : ℂ → ℂ}
    (hg : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ (c n : ℂ) * z ^ n) (g z))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    ‖g ((r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi - t : ℝ) : ℂ)))‖ =
      ‖g ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ := by
  have hmem1 := circle_mem_ball hr0 hr1 t
  have hmem2 := circle_mem_ball hr0 hr1 (2 * Real.pi - t)
  have hstar_z : (r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi - t : ℝ) : ℂ)) =
      star ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
    have hexp : Complex.exp (Complex.I * ((2 * Real.pi - t : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * (t : ℂ))) := by
      rw [show Complex.I * ((2 * Real.pi - t : ℝ) : ℂ) =
        2 * Real.pi * Complex.I - Complex.I * (t : ℂ) by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, Complex.exp_neg]
    rw [hexp, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]; simp
  have hg_star : star (g ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) =
      g (star ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) := by
    have h2 : HasSum (fun n : ℕ ↦ (c n : ℂ) * (star ((r : ℂ) *
        Complex.exp (Complex.I * (t : ℂ)))) ^ n)
        (star (g ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))))) :=
      (Complex.conjCLE.toContinuousLinearMap.hasSum (hg _ hmem1)).congr_fun fun n ↦ by simp
    exact h2.unique (hg _ (by simpa [← hstar_z] using hmem2))
  rw [hstar_z, ← hg_star, norm_star]

/-- Half-circle symmetry formula for `DiskHardySpace.radialMean` of real power series. -/
theorem radialMean_eq_pi_inv_integral {p : ℝ} (hp : 0 < p) {c : ℕ → ℝ} {g : ℂ → ℂ}
    (hg : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ (c n : ℂ) * z ^ n) (g z))
    (hg_cont : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Complex.DiskHardySpace.radialMean p g r =
      Real.pi⁻¹ * ∫ t in (0 : ℝ)..Real.pi,
        ‖g ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ p := by
  rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
  have hcont := continuous_norm_circle_rpow hp hg_cont hr0 hr1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hcomp : ∫ t in Real.pi..(2 * Real.pi),
        ‖g ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ p =
      ∫ t in (0 : ℝ)..Real.pi,
        ‖g ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ p := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ ‖g ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ p) (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr fun t _ ↦
      congrArg (· ^ p) (norm_eval_circle_symm hg hr0 hr1 t)
  rw [hcomp]; ring

/-- Quarter-circle `Ioc 0 (π / 2)` integral bound by $2\pi$ times `radialMean`. -/
theorem integral_Ioc_zero_pi_div_two_le_two_pi_mul_radialMean {p : ℝ} (hp : 0 < p)
    {g : ℂ → ℂ} (hg_cont : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    ∫ t in Ioc (0 : ℝ) (Real.pi / 2),
        ‖g ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ p ≤
      2 * Real.pi * Complex.DiskHardySpace.radialMean p g r := by
  have hcont := continuous_norm_circle_rpow hp hg_cont hr0 hr1
  rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral, ← mul_assoc,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine setIntegral_mono_set
    ((hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (Ioc_subset_Ioc_right (by linarith [Real.pi_pos])).eventuallySubset

/-- Termwise integration of $\sum_{n=0}^\infty c_n \sin((n + 1) s)$ over $[0, t]$. -/
theorem integral_tsum_sin_succ {c : ℕ → ℝ} (hc_nn : ∀ n, 0 ≤ c n) (hc_sum : Summable c)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (∑' n : ℕ, c n * Real.sin (((n + 1 : ℕ) : ℝ) * s)) =
      ∑' n : ℕ, c n * (2 * Real.sin (((n + 1 : ℕ) : ℝ) * t / 2) ^ 2 / ((n + 1 : ℕ) : ℝ)) := by
  rw [intervalIntegral.integral_of_le ht]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun s : ℝ ↦ c n * Real.sin (((n + 1 : ℕ) : ℝ) * s)) (volume.restrict (Ioc 0 t)) :=
    fun n ↦ (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hbound : ∑' n : ℕ, ∫⁻ s in Ioc 0 t,
      ‖c n * Real.sin (((n + 1 : ℕ) : ℝ) * s)‖ₑ ≠ ⊤ := by
    have hle : ∀ n : ℕ, ∫⁻ s in Ioc 0 t, ‖c n * Real.sin (((n + 1 : ℕ) : ℝ) * s)‖ₑ ≤
        ENNReal.ofReal t * ENNReal.ofReal (c n) := fun n ↦ by
      calc ∫⁻ s in Ioc 0 t, ‖c n * Real.sin (((n + 1 : ℕ) : ℝ) * s)‖ₑ
          ≤ ∫⁻ _ in Ioc 0 t, ENNReal.ofReal (c n) := by
            refine setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hc_nn n)]
            exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hc_nn n)
              (Real.abs_sin_le_one _))
        _ = ENNReal.ofReal (c n) * volume (Ioc 0 t) := setLIntegral_const _ _
        _ = ENNReal.ofReal t * ENNReal.ofReal (c n) := by
            rw [Real.volume_Ioc, sub_zero, mul_comm]
    have hsum_le : (∑' n : ℕ, ∫⁻ s in Ioc 0 t, ‖c n * Real.sin (((n + 1 : ℕ) : ℝ) * s)‖ₑ) ≤
        ENNReal.ofReal t * ∑' n : ℕ, ENNReal.ofReal (c n) := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum hle
    rw [← ENNReal.ofReal_tsum_of_nonneg hc_nn hc_sum, ← ENNReal.ofReal_mul ht] at hsum_le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
  rw [MeasureTheory.integral_tsum hmeas hbound]
  refine tsum_congr fun n ↦ ?_
  rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul]
  congr 1
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_left Real.sin (a := (0 : ℝ)) (b := t) hn
  rw [mul_zero] at hcomp
  rw [hcomp, integral_sin, Real.cos_zero, smul_eq_mul]
  have hsin_sq := Real.sin_sq_eq_half_sub (((n + 1 : ℕ) : ℝ) * t / 2)
  rw [show 2 * (((n + 1 : ℕ) : ℝ) * t / 2) = ((n + 1 : ℕ) : ℝ) * t by ring] at hsin_sq
  have hcos_eq : 1 - Real.cos (((n + 1 : ℕ) : ℝ) * t) =
      2 * Real.sin (((n + 1 : ℕ) : ℝ) * t / 2) ^ 2 := by linarith
  rw [hcos_eq]; ring

/-- Dyadic interval lower bound over $(0, \pi/2]$ for `radialMean` lower estimates. -/
theorem sum_Ico_le_integral_Ioc_pi_div_two {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Ioc 0 (Real.pi / 2)))
    (hF_int : IntegrableOn F (Ioc 0 (Real.pi / 2)))
    (hF_nn : ∀ t ∈ Ioc 0 (Real.pi / 2), 0 ≤ F t) {u : ℕ → ℝ} (hu_nn : ∀ k, 0 ≤ u k)
    (K : ℕ)
    (hbd : ∀ k ∈ Finset.Ico 1 (K + 1),
      ∀ t ∈ Ioc (Real.pi / (2 * ((k + 1 : ℕ) : ℝ))) (Real.pi / (2 * (k : ℝ))), u k ≤ F t) :
    ∑ k ∈ Finset.Ico 1 (K + 1), (Real.pi / 4) * ((k : ℝ) ^ (-2 : ℝ)) * u k ≤
      ∫ t in Ioc (0 : ℝ) (Real.pi / 2), F t := by
  have hci : ∀ a b : ℝ, a ∈ Ioc 0 (Real.pi / 2) → b ∈ Ioc 0 (Real.pi / 2) → a ≤ b →
      IntervalIntegrable F volume a b := fun a b ha hb hab ↦
    (hF_cont.mono (Icc_subset_Ioc_left ha.1 |>.trans (Ioc_subset_Ioc_right hb.2)))
      |>.intervalIntegrable_of_Icc hab
  have hmem : ∀ k : ℕ, 1 ≤ k →
      Real.pi / (2 * (k : ℝ)) ∈ Ioc 0 (Real.pi / 2) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine ⟨div_pos Real.pi_pos (by positivity), ?_⟩
    exact div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by linarith)
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.Ico 1 (N + 1),
          ∫ t in (Real.pi / (2 * ((k + 1 : ℕ) : ℝ)))..(Real.pi / (2 * (k : ℝ))), F t =
        ∫ t in (Real.pi / (2 * ((N + 1 : ℕ) : ℝ)))..(Real.pi / 2), F t := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Ico_succ_top (by omega), ih, add_comm]
      have h1 : Real.pi / (2 * ((N + 1 + 1 : ℕ) : ℝ)) ≤
          Real.pi / (2 * ((N + 1 : ℕ) : ℝ)) := by
        gcongr; omega
      have h2 : Real.pi / (2 * ((N + 1 : ℕ) : ℝ)) ≤ Real.pi / 2 :=
        (hmem (N + 1) (by omega)).2
      exact intervalIntegral.integral_add_adjacent_intervals
        (hci _ _ (hmem (N + 1 + 1) (by omega)) (hmem (N + 1) (by omega)) h1)
        (hci _ _ (hmem (N + 1) (by omega)) ⟨div_pos Real.pi_pos two_pos, le_rfl⟩ h2)
  have hterm : ∀ k ∈ Finset.Ico 1 (K + 1),
      (Real.pi / 4) * ((k : ℝ) ^ (-2 : ℝ)) * u k ≤
        ∫ t in (Real.pi / (2 * ((k + 1 : ℕ) : ℝ)))..(Real.pi / (2 * (k : ℝ))), F t := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk_succ_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hle_end : Real.pi / (2 * ((k + 1 : ℕ) : ℝ)) ≤ Real.pi / (2 * (k : ℝ)) := by
      gcongr; exact_mod_cast Nat.le_succ k
    rw [intervalIntegral.integral_of_le hle_end]
    have hconst : ∫ _t in Ioc (Real.pi / (2 * ((k + 1 : ℕ) : ℝ))) (Real.pi / (2 * (k : ℝ))),
        u k ≤ ∫ t in Ioc (Real.pi / (2 * ((k + 1 : ℕ) : ℝ))) (Real.pi / (2 * (k : ℝ))), F t :=
      setIntegral_mono_on (integrableOn_const (by simp))
        ((hci _ _ (hmem (k + 1) (by omega)) (hmem k hk1) hle_end).1) measurableSet_Ioc
        (fun t ht ↦ hbd k hk t ht)
    have hlen : (Real.pi / 4) * ((k : ℝ) ^ (-2 : ℝ)) ≤
        Real.pi / (2 * (k : ℝ)) - Real.pi / (2 * ((k + 1 : ℕ) : ℝ)) := by
      have hk_le2 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
      have hdiff : Real.pi / (2 * (k : ℝ)) - Real.pi / (2 * ((k + 1 : ℕ) : ℝ)) =
          Real.pi / (2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk_pos.ne']; ring
      have hrpow : (k : ℝ) ^ (-2 : ℝ) = ((k : ℝ) * (k : ℝ))⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_pos.le,
          Real.rpow_natCast, sq]
      rw [hdiff, hrpow]
      calc (Real.pi / 4) * ((k : ℝ) * (k : ℝ))⁻¹ = Real.pi / (4 * ((k : ℝ) * (k : ℝ))) := by ring
        _ ≤ Real.pi / (2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by nlinarith [hk_le2])
    have hconst_eval :
        ∫ _t in Ioc (Real.pi / (2 * ((k + 1 : ℕ) : ℝ))) (Real.pi / (2 * (k : ℝ))), u k =
          (Real.pi / (2 * (k : ℝ)) - Real.pi / (2 * ((k + 1 : ℕ) : ℝ))) * u k := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hle_end, smul_eq_mul]
    calc (Real.pi / 4) * ((k : ℝ) ^ (-2 : ℝ)) * u k
        ≤ (Real.pi / (2 * (k : ℝ)) - Real.pi / (2 * ((k + 1 : ℕ) : ℝ))) * u k :=
          mul_le_mul_of_nonneg_right hlen (hu_nn k)
      _ = _ := hconst_eval.symm
      _ ≤ _ := hconst
  calc ∑ k ∈ Finset.Ico 1 (K + 1), (Real.pi / 4) * ((k : ℝ) ^ (-2 : ℝ)) * u k
      ≤ ∑ k ∈ Finset.Ico 1 (K + 1),
          ∫ t in (Real.pi / (2 * ((k + 1 : ℕ) : ℝ)))..(Real.pi / (2 * (k : ℝ))), F t :=
        Finset.sum_le_sum hterm
    _ = ∫ t in (Real.pi / (2 * ((K + 1 : ℕ) : ℝ)))..(Real.pi / 2), F t := hpart K
    _ = ∫ t in Ioc (Real.pi / (2 * ((K + 1 : ℕ) : ℝ))) (Real.pi / 2), F t :=
        intervalIntegral.integral_of_le (hmem (K + 1) (by omega)).2
    _ ≤ ∫ t in Ioc (0 : ℝ) (Real.pi / 2), F t :=
        setIntegral_mono_set hF_int
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hF_nn t ht)
          (Ioc_subset_Ioc_left (hmem (K + 1) (by omega)).1.le).eventuallySubset

/-- Dyadic decomposition upper bound over $[0, \pi]$ for `radialMean` upper estimates. -/
theorem integral_Ioc_zero_pi_le_of_dyadic {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc 0 Real.pi)) (hF_nn : ∀ t ∈ Icc 0 Real.pi, 0 ≤ F t)
    {u₀ : ℝ} (hu₀ : ∀ t ∈ Ioc (1 : ℝ) Real.pi, F t ≤ u₀)
    {u : ℕ → ℝ} (hu_nn : ∀ k, 0 ≤ u k)
    (hu_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k))
    (hbd : ∀ k : ℕ, 1 ≤ k →
      ∀ t ∈ Ioc (((k + 1 : ℕ) : ℝ)⁻¹) (((k : ℕ) : ℝ)⁻¹), F t ≤ u k) :
    ∫ t in (0 : ℝ)..Real.pi, F t ≤
      Real.pi * u₀ + 2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k := by
  have hci : ∀ a b : ℝ, a ∈ Icc 0 Real.pi → b ∈ Icc 0 Real.pi → a ≤ b →
      IntervalIntegrable F volume a b := fun a b ha hb hab ↦
    (hF_cont.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
  have h1pi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hsplit : ∫ t in (0 : ℝ)..Real.pi, F t =
      (∫ t in (0 : ℝ)..1, F t) + ∫ t in (1 : ℝ)..Real.pi, F t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hci 0 1 ⟨le_rfl, by positivity⟩ ⟨zero_le_one, h1pi⟩ zero_le_one)
      (hci 1 Real.pi ⟨zero_le_one, h1pi⟩ ⟨by positivity, le_rfl⟩ h1pi)).symm
  have h_tail : ∫ t in (1 : ℝ)..Real.pi, F t ≤ Real.pi * u₀ := by
    rw [intervalIntegral.integral_of_le h1pi]
    have h1 : ∫ t in Ioc (1 : ℝ) Real.pi, F t ≤ ∫ _t in Ioc (1 : ℝ) Real.pi, u₀ :=
      setIntegral_mono_on (hci 1 Real.pi ⟨zero_le_one, h1pi⟩ ⟨by positivity, le_rfl⟩ h1pi).1
        (integrableOn_const (by simp)) measurableSet_Ioc hu₀
    have hu₀_nn : 0 ≤ u₀ := (hF_nn Real.pi ⟨by positivity, le_rfl⟩).trans
      (hu₀ Real.pi ⟨by linarith [Real.two_le_pi], le_rfl⟩)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le h1pi, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hu₀_nn)
  have hpart : ∀ N : ℕ,
      ∫ t in (((N + 1 : ℕ) : ℝ)⁻¹)..(1 : ℝ), F t =
        ∑ k ∈ Finset.Ico 1 (N + 1),
          ∫ t in (((k + 1 : ℕ) : ℝ)⁻¹)..(((k : ℕ) : ℝ)⁻¹), F t := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Ico_succ_top (by omega), ← ih]
      have ha : (((N + 1 + 1 : ℕ) : ℝ)⁻¹) ∈ Icc 0 Real.pi :=
        ⟨by positivity, (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos _)).trans h1pi⟩
      have hb : (((N + 1 : ℕ) : ℝ)⁻¹) ∈ Icc 0 Real.pi :=
        ⟨by positivity, (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos _)).trans h1pi⟩
      have h1 : (((N + 1 + 1 : ℕ) : ℝ)⁻¹) ≤ (((N + 1 : ℕ) : ℝ)⁻¹) := by
        gcongr; omega
      have h2 : (((N + 1 : ℕ) : ℝ)⁻¹) ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos N)
      exact (intervalIntegral.integral_add_adjacent_intervals (hci _ _ ha hb h1)
        (hci _ _ hb ⟨zero_le_one, h1pi⟩ h2)).symm.trans (add_comm _ _)
  have h_fin : ∀ N : ℕ,
      ∫ t in (((N + 1 : ℕ) : ℝ)⁻¹)..(1 : ℝ), F t ≤
        2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k := by
    intro N
    rw [hpart N]
    have hterm : ∀ k ∈ Finset.Ico 1 (N + 1),
        ∫ t in (((k + 1 : ℕ) : ℝ)⁻¹)..(((k : ℕ) : ℝ)⁻¹), F t ≤
          2 * (((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hk_succ_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hle : (((k + 1 : ℕ) : ℝ)⁻¹) ≤ (((k : ℕ) : ℝ)⁻¹) := by
        gcongr; exact_mod_cast Nat.le_succ k
      have ha : (((k + 1 : ℕ) : ℝ)⁻¹) ∈ Icc 0 Real.pi :=
        ⟨by positivity, (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos _)).trans h1pi⟩
      have hb : (((k : ℕ) : ℝ)⁻¹) ∈ Icc 0 Real.pi :=
        ⟨by positivity, (inv_le_one_of_one_le₀ (by exact_mod_cast hk1)).trans h1pi⟩
      rw [intervalIntegral.integral_of_le hle]
      have h1 := setIntegral_mono_on (hci _ _ ha hb hle).1 (integrableOn_const (by simp))
        measurableSet_Ioc (hbd k hk1)
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul] at h1
      have hlen : (((k : ℕ) : ℝ)⁻¹) - (((k + 1 : ℕ) : ℝ)⁻¹) ≤
          2 * ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
        have hdiff : (((k : ℕ) : ℝ)⁻¹) - (((k + 1 : ℕ) : ℝ)⁻¹) =
            ((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp [hk_pos.ne']; ring
        have hrpow : ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) =
            (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_succ_pos.le,
            Real.rpow_natCast, sq]
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
          push_cast; linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
        rw [hdiff, hrpow, inv_eq_one_div, inv_eq_one_div]
        calc 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))
            = 2 / (2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
          _ ≤ 2 / (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by gcongr
          _ = 2 * (1 / (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) := by ring
      exact h1.trans ((mul_le_mul_of_nonneg_right hlen (hu_nn k)).trans_eq (mul_assoc _ _ _))
    calc ∑ k ∈ Finset.Ico 1 (N + 1),
          ∫ t in (((k + 1 : ℕ) : ℝ)⁻¹)..(((k : ℕ) : ℝ)⁻¹), F t
        ≤ ∑ k ∈ Finset.Ico 1 (N + 1), 2 * (((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k) :=
          Finset.sum_le_sum hterm
      _ = 2 * ∑ k ∈ Finset.Ico 1 (N + 1), ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            fun k _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (hu_nn k)) zero_le_two
      _ ≤ 2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k :=
          mul_le_mul_of_nonneg_left (hu_sum.sum_le_tsum (Finset.range (N + 1))
            fun k _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (hu_nn k)) zero_le_two
  have h_head : ∫ t in (0 : ℝ)..1, F t ≤ 2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k := by
    have hF_01 : IntegrableOn F (Ioc 0 1) :=
      (hci 0 1 ⟨le_rfl, by positivity⟩ ⟨zero_le_one, h1pi⟩ zero_le_one).1
    have heq : (fun N : ℕ ↦ ∫ t in (((N + 1 : ℕ) : ℝ)⁻¹)..(1 : ℝ), F t) =
        fun N : ℕ ↦ ∫ t in Ioc 0 1,
          (Ioc (((N + 1 : ℕ) : ℝ)⁻¹) 1).indicator F t := by
      funext N
      have hle : (((N + 1 : ℕ) : ℝ)⁻¹) ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos N)
      rw [intervalIntegral.integral_of_le hle, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc_left (by positivity))]
    have hlim : Tendsto (fun N : ℕ ↦ ∫ t in (((N + 1 : ℕ) : ℝ)⁻¹)..(1 : ℝ), F t) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, F t)) := by
      rw [heq, intervalIntegral.integral_of_le zero_le_one]
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖F t‖)
        (Eventually.of_forall fun N ↦ hF_01.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Eventually.of_forall fun N ↦ Eventually.of_forall fun t ↦
          norm_indicator_le_norm_self _ _)
        hF_01.norm ?_
      have hinv_lim : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp
          (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)).congr
          fun N ↦ by push_cast; rfl
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hlt : ∀ᶠ N : ℕ in atTop, (((N + 1 : ℕ) : ℝ)⁻¹) < t :=
        (tendsto_order.mp hinv_lim).2 t ht.1
      exact tendsto_const_nhds.congr'
        (hlt.mono fun N hN ↦ (indicator_of_mem (mem_Ioc.mpr ⟨hN, ht.2⟩) F).symm)
    exact le_of_tendsto hlim (Eventually.of_forall h_fin)
  linarith [hsplit, h_head, h_tail]

private lemma norm_one_sub_exp_I_mul_ge {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    2 * t / Real.pi ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))‖ := by
  have hsin : t / Real.pi ≤ Real.sin (t / 2) :=
    (Real.mul_le_sin (div_nonneg ht0 zero_le_two) (by linarith)).trans_eq' (by ring)
  have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul' (t / 2)
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith
    have hsc := Real.sin_sq_add_cos_sq t
    calc (1 - Real.cos t) * (1 - Real.cos t) + (0 - Real.sin t) * (0 - Real.sin t)
        = 2 - 2 * Real.cos t - (1 - (Real.sin t ^ 2 + Real.cos t ^ 2)) := by ring
      _ = 2 - 2 * (1 - 2 * Real.sin (t / 2) ^ 2) - 0 := by rw [hsc, hcos]; ring
      _ = 4 * Real.sin (t / 2) ^ 2 := by ring
  have hsq_le : (2 * t / Real.pi) ^ 2 ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 := by
    rw [hsq, show (2 * t / Real.pi) ^ 2 = 4 * (t / Real.pi) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg ht0 Real.pi_pos.le) hsin 2) (by norm_num)
  rw [← Real.sqrt_sq (div_nonneg (mul_nonneg zero_le_two ht0) Real.pi_pos.le),
    ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq_le

private lemma abel_summation_identity (c : ℕ → ℝ) (z : ℂ) (L : ℕ) :
    (1 - z) * ∑ k ∈ Finset.range L, (c k : ℂ) * z ^ k =
      (c 0 : ℂ) - (c L : ℂ) * z ^ L +
        ∑ k ∈ Finset.range L, ((c (k + 1) - c k : ℝ) : ℂ) * z ^ (k + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    push_cast; ring

/-- Abel summation norm bound for power series on the closed unit disc ($z \neq 1$). -/
theorem norm_tsum_mul_pow_le_abel {c : ℕ → ℝ} {z : ℂ} (hz1 : ‖z‖ ≤ 1) (hzne : z ≠ 1)
    (hc_sum : Summable (fun k : ℕ ↦ (c k : ℂ) * z ^ k)) {B : ℝ}
    (hB : ∀ L : ℕ, |c 0| + |c L| + ∑ k ∈ Finset.range L, |c (k + 1) - c k| ≤ B) :
    ‖∑' k : ℕ, (c k : ℂ) * z ^ k‖ ≤ B / ‖1 - z‖ := by
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne.symm)
  have hfin : ∀ L : ℕ, ‖∑ k ∈ Finset.range L, (c k : ℂ) * z ^ k‖ ≤ B / ‖1 - z‖ := fun L ↦ by
    have hmul : ‖1 - z‖ * ‖∑ k ∈ Finset.range L, (c k : ℂ) * z ^ k‖ ≤ B := by
      rw [← norm_mul, abel_summation_identity]
      calc ‖(c 0 : ℂ) - (c L : ℂ) * z ^ L +
              ∑ k ∈ Finset.range L, ((c (k + 1) - c k : ℝ) : ℂ) * z ^ (k + 1)‖
          ≤ ‖(c 0 : ℂ) - (c L : ℂ) * z ^ L‖ +
              ‖∑ k ∈ Finset.range L, ((c (k + 1) - c k : ℝ) : ℂ) * z ^ (k + 1)‖ :=
            norm_add_le _ _
        _ ≤ (‖(c 0 : ℂ)‖ + ‖(c L : ℂ) * z ^ L‖) +
              ∑ k ∈ Finset.range L, ‖((c (k + 1) - c k : ℝ) : ℂ) * z ^ (k + 1)‖ :=
            add_le_add (norm_sub_le _ _) (norm_sum_le _ _)
        _ ≤ (|c 0| + |c L|) + ∑ k ∈ Finset.range L, |c (k + 1) - c k| := by
            refine add_le_add (add_le_add (by simp) ?_) (Finset.sum_le_sum fun k _ ↦ ?_)
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
              exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1)
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
              exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1)
        _ ≤ B := hB L
    exact (le_div_iff₀' h1z_pos).mpr hmul
  exact le_of_tendsto (hc_sum.hasSum.tendsto_sum_nat.norm) (Eventually.of_forall hfin)

private lemma norm_tsum_antitone_mul_exp_le {b : ℕ → ℝ} (hb_nn : ∀ n, 0 ≤ b n)
    (hb_anti : Antitone b) (hb_sum : Summable b) {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    ‖∑' k : ℕ, (b k : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ^ k‖ ≤
      (Real.pi / t) * b 0 := by
  let z : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hz1 : ‖z‖ = 1 := by
    dsimp [z]; rw [mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I]
  have hz_ge : 2 * t / Real.pi ≤ ‖1 - z‖ := norm_one_sub_exp_I_mul_ge ht0.le htpi
  have h1z_pos : 0 < ‖1 - z‖ := lt_of_lt_of_le (by positivity) hz_ge
  have hzne : z ≠ 1 := fun h ↦ by
    rw [h, sub_self, norm_zero] at h1z_pos; exact lt_irrefl 0 h1z_pos
  have hsum : Summable (fun k : ℕ ↦ (b k : ℂ) * z ^ k) :=
    (hb_sum.congr fun k ↦ by
      rw [norm_mul, Complex.norm_of_nonneg (hb_nn k), norm_pow, hz1, one_pow, mul_one]).of_norm
  have hB : ∀ L : ℕ, |b 0| + |b L| + ∑ k ∈ Finset.range L, |b (k + 1) - b k| ≤ 2 * b 0 := by
    intro L
    have htele : ∑ k ∈ Finset.range L, |b (k + 1) - b k| = b 0 - b L := by
      calc ∑ k ∈ Finset.range L, |b (k + 1) - b k|
          = ∑ k ∈ Finset.range L, (b k - b (k + 1)) := Finset.sum_congr rfl fun k _ ↦ by
              rw [abs_of_nonpos (sub_nonpos.mpr (hb_anti (Nat.le_succ k)))]; ring
        _ = b 0 - b L := by
              induction L with
              | zero => simp
              | succ L ih => rw [Finset.sum_range_succ, ih]; ring
    rw [abs_of_nonneg (hb_nn 0), abs_of_nonneg (hb_nn L), htele]; ring_nf; rfl
  calc ‖∑' k : ℕ, (b k : ℂ) * z ^ k‖
      ≤ 2 * b 0 / ‖1 - z‖ := norm_tsum_mul_pow_le_abel hz1.le hzne hsum hB
    _ ≤ 2 * b 0 / (2 * t / Real.pi) :=
        div_le_div_of_nonneg_left (mul_nonneg zero_le_two (hb_nn 0)) (by positivity) hz_ge
    _ = (Real.pi / t) * b 0 := by field_simp [Real.pi_ne_zero, ht0.ne']

/-- Summability of $(n + 1)^s (a_n r^n)^p$ for antitone `a ≥ 0` and $0 \le r < 1$. -/
theorem summable_rpow_mul_antitone_mul_pow {p : ℝ} (hp : 0 < p) (s : ℝ) {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_anti : Antitone a) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ s * (a n * r ^ n) ^ p) := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    rw [zero_pow hn, mul_zero, Real.zero_rpow hp.ne', mul_zero]
  · let K : ℕ := Nat.ceil (max s 0)
    have hrp0 : 0 < r ^ p := Real.rpow_pos_of_pos hr_pos p
    have hrp1 : r ^ p < 1 := Real.rpow_lt_one hr0 hr1 hp
    have hshift : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ K * (r ^ p) ^ (n + 1)) :=
      ((summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) K
        (r := r ^ p) (by simpa [Real.norm_of_nonneg hrp0.le] using hrp1))).congr
        fun n ↦ by push_cast; rfl
    refine (hshift.mul_left ((a 0 ^ p) * (r ^ p)⁻¹)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (mul_nonneg (ha_nn n) (pow_nonneg hr0 n)) p)) fun n ↦ ?_
    have hr_eq : (r ^ n) ^ p = (r ^ p) ^ n := by
      rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr0, mul_comm (n : ℝ) p, Real.rpow_mul hr0,
        Real.rpow_natCast]
    have ha_le : (a n * r ^ n) ^ p ≤ a 0 ^ p * (r ^ p) ^ n := by
      rw [Real.mul_rpow (ha_nn n) (pow_nonneg hr0 n), hr_eq]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (ha_nn n) (ha_anti (Nat.zero_le n)) hp.le) (pow_nonneg hrp0.le n)
    have hpow_le : ((n + 1 : ℕ) : ℝ) ^ s ≤ ((n + 1 : ℕ) : ℝ) ^ K := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n)
        ((le_max_left s 0).trans (Nat.le_ceil _))
    calc ((n + 1 : ℕ) : ℝ) ^ s * (a n * r ^ n) ^ p
        ≤ ((n + 1 : ℕ) : ℝ) ^ K * (a 0 ^ p * (r ^ p) ^ n) :=
          mul_le_mul hpow_le ha_le (Real.rpow_nonneg (mul_nonneg (ha_nn n) (pow_nonneg hr0 n)) p)
            (pow_nonneg (by positivity) K)
      _ = ((a 0 ^ p) * (r ^ p)⁻¹) * (((n + 1 : ℕ) : ℝ) ^ K * (r ^ p) ^ (n + 1)) := by
          rw [pow_succ']; field_simp [hrp0.ne']

/-- Lower bound for `radialMean p (powerSeriesFun a) r` by weighted Taylor terms. -/
theorem powerSeriesFun_radialMean_lower {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_anti : Antitone a) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (K : ℕ) :
    ∑ n ∈ Finset.range K, ((n + 1 : ℕ) : ℝ) ^ (p - 2) * (a (n + 1) * r ^ (n + 1)) ^ p ≤
      ((2 * Real.pi) * (p / (p - 1)) ^ p * ((4 * Real.pi) ^ p * (4 / Real.pi))) *
        Complex.DiskHardySpace.radialMean p (powerSeriesFun a) r := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hf_diff := (differentiableOn_powerSeriesFun ha_nn ha_anti).1
  let g : ℝ → ℝ := fun s ↦ ‖powerSeriesFun a ((r : ℂ) * Complex.exp (Complex.I * (s : ℂ)))‖
  have hg_cont : Continuous g := by
    simpa only [g, Real.rpow_one] using
      continuous_norm_circle_rpow one_pos hf_diff.continuousOn hr0 hr1
  have hhardy := continuous_hardy_ineq hp (by positivity : 0 < Real.pi / 2)
    hg_cont.continuousOn fun _ _ ↦ norm_nonneg _
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  let F : ℝ → ℝ := fun t ↦ (t⁻¹ * G t) ^ p
  have hG_cont : ContinuousOn G (Icc 0 (Real.pi / 2)) :=
    (intervalIntegral.continuousOn_primitive (μ := volume)
      (hg_cont.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc)).congr
      fun t ht ↦ by dsimp only [G]; rw [intervalIntegral.integral_of_le ht.1]
  have hF_cont : ContinuousOn F (Ioc 0 (Real.pi / 2)) :=
    ((continuousOn_id.inv₀ fun t (ht : t ∈ Ioc 0 (Real.pi / 2)) ↦ ht.1.ne').mul
      (hG_cont.mono Ioc_subset_Icc_self)).rpow_const fun _ _ ↦ Or.inr hp0.le
  have hF_nn : ∀ t ∈ Ioc 0 (Real.pi / 2), 0 ≤ F t := fun t ht ↦
    Real.rpow_nonneg (mul_nonneg (inv_pos.mpr ht.1).le
      (intervalIntegral.integral_nonneg ht.1.le fun _ _ ↦ norm_nonneg _)) p
  let c : ℕ → ℝ := fun m ↦ a (m + 1) * r ^ (m + 1)
  have hc_nn : ∀ m, 0 ≤ c m := fun m ↦ mul_nonneg (ha_nn _) (pow_nonneg hr0 _)
  have hc_sum : Summable c :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (a 0)).comp_injective Nat.succ_injective
      |>.of_nonneg_of_le hc_nn fun m ↦
        mul_le_mul_of_nonneg_right (ha_anti (Nat.zero_le _)) (pow_nonneg hr0 _)
  have him_eq : ∀ s : ℝ,
      (powerSeriesFun a ((r : ℂ) * Complex.exp (Complex.I * (s : ℂ)))).im =
        ∑' m : ℕ, c m * Real.sin (((m + 1 : ℕ) : ℝ) * s) := fun s ↦ by
    have him_term : ∀ n : ℕ,
        (((a n : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ^ n)).im =
          a n * r ^ n * Real.sin ((n : ℝ) * s) := fun n ↦ by
      have hpow : ((r : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ^ n =
          ((r ^ n : ℝ) : ℂ) * Complex.exp (((n : ℝ) * s : ℝ) * Complex.I) := by
        rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
      rw [hpow, ← mul_assoc, ← Complex.ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im]
    have h0 := (Complex.imCLM.hasSum (hasSum_powerSeriesFun ha_nn ha_anti
      (circle_mem_ball hr0 hr1 s))).tsum_eq.symm
    simp_rw [Complex.imCLM_apply, him_term] at h0
    have hsumm_im : Summable (fun n : ℕ ↦ a n * r ^ n * Real.sin ((n : ℝ) * s)) :=
      (Complex.imCLM.summable (hasSum_powerSeriesFun ha_nn ha_anti
        (circle_mem_ball hr0 hr1 s)).summable).congr fun n ↦ by simp [him_term]
    rw [h0, hsumm_im.tsum_eq_zero_add]; simp [c]
  let u : ℕ → ℝ := fun k ↦ ((4 * Real.pi)⁻¹ * (k : ℝ) * (a k * r ^ k)) ^ p
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg k))
      (mul_nonneg (ha_nn k) (pow_nonneg hr0 k))) p
  have hbd : ∀ k ∈ Finset.Ico 1 (K + 1),
      ∀ t ∈ Ioc (Real.pi / (2 * ((k + 1 : ℕ) : ℝ))) (Real.pi / (2 * (k : ℝ))), u k ≤ F t := by
    intro k hk t ht
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have ht0 : 0 < t := lt_trans (div_pos Real.pi_pos (by positivity)) ht.1
    have hG_ge_im :
        ∫ s in (0 : ℝ)..t, (∑' m : ℕ, c m * Real.sin (((m + 1 : ℕ) : ℝ) * s)) ≤ G t := by
      rw [intervalIntegral.integral_of_le ht0.le]
      dsimp only [G]; rw [intervalIntegral.integral_of_le ht0.le]
      have hcont_im : Continuous
          (fun s : ℝ ↦ (powerSeriesFun a ((r : ℂ) * Complex.exp (Complex.I * (s : ℂ)))).im) :=
        Complex.continuous_im.comp (hf_diff.continuousOn.comp_continuous
          (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))) (circle_mem_ball hr0 hr1))
      refine setIntegral_mono_on
        ((hcont_im.congr fun s ↦ him_eq s).continuousOn.integrableOn_compact isCompact_Icc
          |>.mono_set Ioc_subset_Icc_self)
        ((hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun s _ ↦ by
          rw [← him_eq s]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    rw [integral_tsum_sin_succ hc_nn hc_sum ht0.le] at hG_ge_im
    have hsum_term_nn : ∀ m : ℕ,
        0 ≤ c m * (2 * Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 / ((m + 1 : ℕ) : ℝ)) :=
      fun m ↦ mul_nonneg (hc_nn m)
        (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (by positivity))
    have hsumm_sin : Summable
        (fun m : ℕ ↦ c m * (2 * Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 / ((m + 1 : ℕ) : ℝ))) :=
      (hc_sum.mul_left 2).of_nonneg_of_le hsum_term_nn fun m ↦ by
        have h1 : Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 ≤ 1 := by
          nlinarith [Real.sin_le_one (((m + 1 : ℕ) : ℝ) * t / 2),
            Real.neg_one_le_sin (((m + 1 : ℕ) : ℝ) * t / 2)]
        have h2 : 2 * Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 / ((m + 1 : ℕ) : ℝ) ≤ 2 :=
          div_le_of_le_mul₀ (by positivity) (by positivity) (by
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            nlinarith)
        exact (mul_le_mul_of_nonneg_left h2 (hc_nn m)).trans_eq (mul_comm _ _)
    have hpart_le :
        ∑ m ∈ Finset.range k,
            c m * (2 * Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 / ((m + 1 : ℕ) : ℝ)) ≤ G t :=
      (hsumm_sin.sum_le_tsum (Finset.range k) fun m _ ↦ hsum_term_nn m).trans hG_ge_im
    have hsin_m : ∀ m ∈ Finset.range k,
        (a k * r ^ k) * (2 * ((m + 1 : ℕ) : ℝ) * t ^ 2 / Real.pi ^ 2) ≤
          c m * (2 * Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 / ((m + 1 : ℕ) : ℝ)) := by
      intro m hm
      have hmk : m + 1 ≤ k := Finset.mem_range.mp hm
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have harg_le : ((m + 1 : ℕ) : ℝ) * t / 2 ≤ Real.pi / 2 := by
        have hm_le_k : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
        calc ((m + 1 : ℕ) : ℝ) * t / 2 ≤ (k : ℝ) * (Real.pi / (2 * (k : ℝ))) / 2 := by
              gcongr; exact ht.2
          _ = Real.pi / 4 := by field_simp [hk_pos.ne']; ring
          _ ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      have hsin_div : ((m + 1 : ℕ) : ℝ) * t / Real.pi ≤ Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) :=
        (Real.mul_le_sin (by positivity) harg_le).trans_eq' (by ring)
      have hsq : (((m + 1 : ℕ) : ℝ) * t / Real.pi) ^ 2 ≤
          Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsin_div 2
      have hterm_sin : 2 * ((m + 1 : ℕ) : ℝ) * t ^ 2 / Real.pi ^ 2 ≤
          2 * Real.sin (((m + 1 : ℕ) : ℝ) * t / 2) ^ 2 / ((m + 1 : ℕ) : ℝ) := by
        calc 2 * ((m + 1 : ℕ) : ℝ) * t ^ 2 / Real.pi ^ 2
            = 2 * (((m + 1 : ℕ) : ℝ) * t / Real.pi) ^ 2 / ((m + 1 : ℕ) : ℝ) := by
              field_simp [hm_pos.ne', Real.pi_ne_zero]
          _ ≤ _ := by gcongr
      have hc_ge : a k * r ^ k ≤ c m :=
        mul_le_mul (ha_anti hmk) (pow_le_pow_of_le_one hr0 hr1.le hmk)
          (pow_nonneg hr0 k) (ha_nn (m + 1))
      exact mul_le_mul hc_ge hterm_sin (by positivity) (hc_nn m)
    have hsum_nat : ∀ m : ℕ, m * m ≤ ∑ j ∈ Finset.range m, 2 * (j + 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ]; nlinarith
    have hsum_k : (k : ℝ) * (k : ℝ) ≤ ∑ m ∈ Finset.range k, 2 * ((m + 1 : ℕ) : ℝ) :=
      calc (k : ℝ) * (k : ℝ) = ((k * k : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((∑ m ∈ Finset.range k, 2 * (m + 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat k
        _ = _ := by push_cast; rfl
    have hG_lower : (a k * r ^ k) * ((k : ℝ) * (k : ℝ) * t ^ 2 / Real.pi ^ 2) ≤ G t := by
      calc (a k * r ^ k) * ((k : ℝ) * (k : ℝ) * t ^ 2 / Real.pi ^ 2)
          ≤ (a k * r ^ k) * ((∑ m ∈ Finset.range k, 2 * ((m + 1 : ℕ) : ℝ)) *
              t ^ 2 / Real.pi ^ 2) := by gcongr; exact mul_nonneg (ha_nn k) (pow_nonneg hr0 k)
        _ = ∑ m ∈ Finset.range k,
              (a k * r ^ k) * (2 * ((m + 1 : ℕ) : ℝ) * t ^ 2 / Real.pi ^ 2) := by
            rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
        _ ≤ _ := (Finset.sum_le_sum hsin_m).trans hpart_le
    have hdiv_lower : (4 * Real.pi)⁻¹ * (k : ℝ) * (a k * r ^ k) ≤ t⁻¹ * G t := by
      have hk_le2 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
      have ht_lower : Real.pi / (4 * (k : ℝ)) ≤ t :=
        calc Real.pi / (4 * (k : ℝ))
            = Real.pi / (2 * (2 * (k : ℝ))) := by ring
          _ ≤ Real.pi / (2 * ((k + 1 : ℕ) : ℝ)) := by gcongr
          _ ≤ t := ht.1.le
      calc (4 * Real.pi)⁻¹ * (k : ℝ) * (a k * r ^ k)
          = (a k * r ^ k) * ((k : ℝ) * (k : ℝ) * (Real.pi / (4 * (k : ℝ))) / Real.pi ^ 2) := by
            field_simp [hk_pos.ne', Real.pi_ne_zero]
        _ ≤ (a k * r ^ k) * ((k : ℝ) * (k : ℝ) * t / Real.pi ^ 2) := by
            gcongr; exact mul_nonneg (ha_nn k) (pow_nonneg hr0 k)
        _ = t⁻¹ * ((a k * r ^ k) * ((k : ℝ) * (k : ℝ) * t ^ 2 / Real.pi ^ 2)) := by
            field_simp [ht0.ne']
        _ ≤ t⁻¹ * G t := mul_le_mul_of_nonneg_left hG_lower (inv_pos.mpr ht0).le
    exact Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg (by positivity) hk_pos.le)
        (mul_nonneg (ha_nn k) (pow_nonneg hr0 k)))
      hdiv_lower hp0.le
  have htotal :
      ∑ k ∈ Finset.Ico 1 (K + 1), (Real.pi / 4) * ((k : ℝ) ^ (-2 : ℝ)) * u k ≤
        (p / (p - 1)) ^ p *
          (2 * Real.pi * Complex.DiskHardySpace.radialMean p (powerSeriesFun a) r) :=
    (sum_Ico_le_integral_Ioc_pi_div_two hF_cont hhardy.1 hF_nn hu_nn K hbd).trans
      (hhardy.2.trans (mul_le_mul_of_nonneg_left
        (integral_Ioc_zero_pi_div_two_le_two_pi_mul_radialMean hp0 hf_diff.continuousOn hr0 hr1)
        (by positivity)))
  have hrewrite :
      ∑ n ∈ Finset.range K, ((n + 1 : ℕ) : ℝ) ^ (p - 2) * (a (n + 1) * r ^ (n + 1)) ^ p =
        ((4 * Real.pi) ^ p * (4 / Real.pi)) *
          ∑ k ∈ Finset.Ico 1 (K + 1), (Real.pi / 4) * ((k : ℝ) ^ (-2 : ℝ)) * u k := by
    rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
    have hu_eq : u (1 + n) =
        ((4 * Real.pi)⁻¹) ^ p * ((n + 1 : ℕ) : ℝ) ^ p * (a (n + 1) * r ^ (n + 1)) ^ p := by
      dsimp only [u]
      rw [show 1 + n = n + 1 by omega,
        Real.mul_rpow (mul_nonneg (by positivity) hn_pos.le)
          (mul_nonneg (ha_nn (n + 1)) (pow_nonneg hr0 (n + 1))),
        Real.mul_rpow (by positivity) hn_pos.le]
    have hk_pow : ((1 + n : ℕ) : ℝ) ^ (-2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ p =
        ((n + 1 : ℕ) : ℝ) ^ (p - 2) := by
      rw [show 1 + n = n + 1 by omega, ← Real.rpow_add hn_pos]; congr 1; ring
    have h4pi_cancel : (4 * Real.pi) ^ p * ((4 * Real.pi)⁻¹) ^ p = 1 := by
      rw [← Real.mul_rpow h4pi.le (inv_pos.mpr h4pi).le, mul_inv_cancel₀ h4pi.ne', Real.one_rpow]
    rw [hu_eq]
    calc ((n + 1 : ℕ) : ℝ) ^ (p - 2) * (a (n + 1) * r ^ (n + 1)) ^ p
        = (((4 * Real.pi) ^ p * ((4 * Real.pi)⁻¹) ^ p) * ((4 / Real.pi) * (Real.pi / 4))) *
            ((((1 + n : ℕ) : ℝ) ^ (-2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ p) *
              (a (n + 1) * r ^ (n + 1)) ^ p) := by
          rw [h4pi_cancel, hk_pow]; field_simp [Real.pi_ne_zero]
      _ = _ := by ring
  rw [hrewrite]
  exact (mul_le_mul_of_nonneg_left htotal (by positivity)).trans_eq (by ring)

/-- Upper bound for `radialMean p (powerSeriesFun a) r` by weighted Taylor terms. -/
theorem powerSeriesFun_radialMean_upper {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_anti : Antitone a) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Complex.DiskHardySpace.radialMean p (powerSeriesFun a) r ≤
      ((1 + Real.pi) ^ p * (1 + 2 * Real.pi⁻¹ * (2 * p) ^ p * max 1 ((2 : ℝ) ^ (p - 2)))) *
        (a 0 ^ p + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (p - 2) * (a (n + 1) * r ^ (n + 1)) ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hf_diff := (differentiableOn_powerSeriesFun ha_nn ha_anti).1
  let F : ℝ → ℝ := fun t ↦ ‖powerSeriesFun a ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ p
  have hF_cont : ContinuousOn F (Icc 0 Real.pi) :=
    (continuous_norm_circle_rpow hp0 hf_diff.continuousOn hr0 hr1).continuousOn
  have hF_nn : ∀ t ∈ Icc 0 Real.pi, 0 ≤ F t := fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  let b : ℕ → ℝ := fun n ↦ a n * r ^ n
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ mul_nonneg (ha_nn n) (pow_nonneg hr0 n)
  have hb_anti : Antitone b := fun m n hmn ↦
    mul_le_mul (ha_anti hmn) (pow_le_pow_of_le_one hr0 hr1.le hmn) (pow_nonneg hr0 _) (ha_nn _)
  have hb_sum : Summable b :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (a 0)).of_nonneg_of_le hb_nn fun n ↦
      mul_le_mul_of_nonneg_right (ha_anti (Nat.zero_le n)) (pow_nonneg hr0 n)
  have htail_bound : ∀ (m : ℕ) {t : ℝ}, 0 < t → t ≤ Real.pi →
      ‖powerSeriesFun a ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤
        ∑ n ∈ Finset.range m, b n + (Real.pi / t) * b m := by
    intro m t ht0 htpi
    let z : ℂ := Complex.exp (Complex.I * (t : ℂ))
    have hz1 : ‖z‖ = 1 := by
      dsimp [z]; rw [mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I]
    have hsum_ps : HasSum (fun n : ℕ ↦ (b n : ℂ) * z ^ n)
        (powerSeriesFun a ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) :=
      (hasSum_powerSeriesFun ha_nn ha_anti (circle_mem_ball hr0 hr1 t)).congr_fun fun n ↦ by
        dsimp only [b, z]; rw [mul_pow, ← Complex.ofReal_pow, Complex.ofReal_mul]; ring
    have hsplit : powerSeriesFun a ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) =
        ∑ n ∈ Finset.range m, (b n : ℂ) * z ^ n + z ^ m * ∑' k : ℕ, (b (k + m) : ℂ) * z ^ k := by
      rw [← hsum_ps.tsum_eq, ← hsum_ps.summable.sum_add_tsum_nat_add m]
      congr 1; rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_add]; ring
    have hhead : ‖∑ n ∈ Finset.range m, (b n : ℂ) * z ^ n‖ ≤ ∑ n ∈ Finset.range m, b n :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by
        rw [norm_mul, Complex.norm_of_nonneg (hb_nn n), norm_pow, hz1, one_pow, mul_one])
    have htail : ‖z ^ m * ∑' k : ℕ, (b (k + m) : ℂ) * z ^ k‖ ≤ (Real.pi / t) * b m := by
      rw [norm_mul, norm_pow, hz1, one_pow, one_mul]
      exact (norm_tsum_antitone_mul_exp_le (fun k ↦ hb_nn (k + m))
        (fun i j hij ↦ hb_anti (Nat.add_le_add_right hij m))
        ((summable_nat_add_iff m).mpr hb_sum) ht0 htpi).trans_eq (by simp)
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hhead htail)
  let u₀ : ℝ := (1 + Real.pi) ^ p * a 0 ^ p
  have hu₀ : ∀ t ∈ Ioc (1 : ℝ) Real.pi, F t ≤ u₀ := fun t ht ↦ by
    have hnorm := htail_bound 1 (lt_trans zero_lt_one ht.1) ht.2
    rw [Finset.sum_range_one] at hnorm
    have hb1 : b 1 ≤ a 0 := (hb_anti (Nat.zero_le 1)).trans_eq (by simp [b])
    have hle : ‖powerSeriesFun a ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤
        (1 + Real.pi) * a 0 :=
      hnorm.trans (by
        rw [show b 0 = a 0 by simp [b]]
        exact (add_le_add le_rfl (mul_le_mul (div_le_self Real.pi_pos.le ht.1.le) hb1 (hb_nn 1)
          Real.pi_pos.le)).trans_eq (by ring))
    exact (Real.rpow_le_rpow (norm_nonneg _) hle hp0.le).trans_eq
      (Real.mul_rpow (by positivity) (ha_nn 0))
  let u : ℕ → ℝ := fun k ↦ (1 + Real.pi) ^ p * (∑ n ∈ Finset.range (k + 1), b n) ^ p
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦ hb_nn n) p)
  have hb_wsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (p - 2) * b n ^ p) :=
    summable_rpow_mul_antitone_mul_pow hp0 (p - 2) ha_nn ha_anti hr0 hr1
  have hu_hardy := discrete_hardy_head hp hb_nn hb_wsum
  have hu_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k) :=
    (hu_hardy.1.mul_left ((1 + Real.pi) ^ p)).congr fun k ↦ by dsimp only [u]; ring
  have hbd : ∀ k : ℕ, 1 ≤ k →
      ∀ t ∈ Ioc (((k + 1 : ℕ) : ℝ)⁻¹) (((k : ℕ) : ℝ)⁻¹), F t ≤ u k := fun k hk t ht ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have ht0 : 0 < t := lt_trans (by positivity) ht.1
    have ht_pi : t ≤ Real.pi := by
      have ht1 : t ≤ 1 := ht.2.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hk))
      linarith [Real.two_le_pi]
    have htail_le : (Real.pi / t) * b (k + 1) ≤ Real.pi * ∑ n ∈ Finset.range (k + 1), b n := by
      have ht_inv : t⁻¹ ≤ ((k + 1 : ℕ) : ℝ) := (inv_le_comm₀ ht0 (by positivity)).mpr ht.1.le
      have hk_sum : ((k + 1 : ℕ) : ℝ) * b (k + 1) ≤ ∑ n ∈ Finset.range (k + 1), b n :=
        (Finset.sum_le_sum fun n hn ↦ hb_anti (Finset.mem_range.mp hn).le).trans_eq'
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      calc (Real.pi / t) * b (k + 1) = Real.pi * (t⁻¹ * b (k + 1)) := by ring
        _ ≤ Real.pi * (((k + 1 : ℕ) : ℝ) * b (k + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_inv (hb_nn _)) Real.pi_pos.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hk_sum Real.pi_pos.le
    have hsum_le : ‖powerSeriesFun a ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤
        (1 + Real.pi) * ∑ n ∈ Finset.range (k + 1), b n :=
      (htail_bound (k + 1) ht0 ht_pi).trans
        ((add_le_add le_rfl htail_le).trans_eq (by ring))
    exact (Real.rpow_le_rpow (norm_nonneg _) hsum_le hp0.le).trans_eq
      (Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ hb_nn _))
  have hint_pi := integral_Ioc_zero_pi_le_of_dyadic hF_cont hF_nn hu₀ hu_nn hu_sum hbd
  have hk2_le : ∀ k : ℕ, ((k + 1 + 1 : ℕ) : ℝ) ^ (p - 2) ≤
      max 1 ((2 : ℝ) ^ (p - 2)) * ((k + 1 : ℕ) : ℝ) ^ (p - 2) := fun k ↦ by
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rcases le_or_gt p 2 with hp2 | hp2
    · exact (Real.rpow_le_rpow_of_nonpos hk1 (by push_cast; linarith) (sub_nonpos.mpr hp2)).trans
        ((one_mul _).symm.trans_le
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hk1.le _)))
    · have hle2 : ((k + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (Real.rpow_le_rpow (by positivity) hle2 (sub_nonneg.mpr hp2.le)).trans
        ((Real.mul_rpow zero_le_two hk1.le).trans_le
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hk1.le _)))
  have hshift_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (p - 2) * b (k + 1) ^ p) := by
    have h := (summable_rpow_mul_antitone_mul_pow hp0 (p - 2) (fun n ↦ ha_nn (n + 1))
      (fun _ _ hmn ↦ ha_anti (Nat.add_le_add_right hmn 1)) hr0 hr1).mul_left (r ^ p)
    refine h.congr fun k ↦ ?_
    have hb_eq : b (k + 1) = r * (a (k + 1) * r ^ k) := by dsimp only [b]; rw [pow_succ']; ring
    rw [hb_eq, Real.mul_rpow hr0 (mul_nonneg (ha_nn _) (pow_nonneg hr0 k))]; ring
  have hbw_le : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (p - 2) * b n ^ p ≤
      a 0 ^ p + max 1 ((2 : ℝ) ^ (p - 2)) *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (a (k + 1) * r ^ (k + 1)) ^ p := by
    rw [hb_wsum.tsum_eq_zero_add,
      show ((0 + 1 : ℕ) : ℝ) ^ (p - 2) * b 0 ^ p = a 0 ^ p by simp [b]]
    refine add_le_add le_rfl ?_
    rw [← tsum_mul_left]
    refine ((summable_nat_add_iff 1).mpr hb_wsum).tsum_le_tsum (fun k ↦ ?_)
      (hshift_sum.mul_left _)
    calc ((k + 1 + 1 : ℕ) : ℝ) ^ (p - 2) * b (k + 1) ^ p
        ≤ (max 1 ((2 : ℝ) ^ (p - 2)) * ((k + 1 : ℕ) : ℝ) ^ (p - 2)) * b (k + 1) ^ p :=
          mul_le_mul_of_nonneg_right (hk2_le k) (Real.rpow_nonneg (hb_nn _) _)
      _ = max 1 ((2 : ℝ) ^ (p - 2)) *
            (((k + 1 : ℕ) : ℝ) ^ (p - 2) * (a (k + 1) * r ^ (k + 1)) ^ p) := by
          dsimp only [b]; ring
  have hu_tsum : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k =
      (1 + Real.pi) ^ p *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * (∑ n ∈ Finset.range (k + 1), b n) ^ p := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ by dsimp only [u]; ring
  rw [radialMean_eq_pi_inv_integral hp0 (fun _ hz ↦ hasSum_powerSeriesFun ha_nn ha_anti hz)
    hf_diff.continuousOn hr0 hr1]
  have hS_nn : 0 ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (a (k + 1) * r ^ (k + 1)) ^ p :=
    tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (mul_nonneg (ha_nn _) (pow_nonneg hr0 _)) _)
  have hm1 : 1 ≤ max 1 ((2 : ℝ) ^ (p - 2)) := le_max_left _ _
  calc Real.pi⁻¹ * ∫ t in (0 : ℝ)..Real.pi, F t
      ≤ Real.pi⁻¹ * (Real.pi * u₀ + 2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * u k) :=
        mul_le_mul_of_nonneg_left hint_pi (inv_pos.mpr Real.pi_pos).le
    _ = u₀ + (2 * Real.pi⁻¹ * (1 + Real.pi) ^ p) *
          ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * (∑ n ∈ Finset.range (k + 1), b n) ^ p := by
        rw [hu_tsum, mul_add, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]; ring
    _ ≤ (1 + Real.pi) ^ p * a 0 ^ p + (2 * Real.pi⁻¹ * (1 + Real.pi) ^ p) *
          ((2 * p) ^ p * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (p - 2) * b n ^ p) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hu_hardy.2 (by positivity))
    _ ≤ (1 + Real.pi) ^ p * a 0 ^ p + (2 * Real.pi⁻¹ * (1 + Real.pi) ^ p) *
          ((2 * p) ^ p * (a 0 ^ p + max 1 ((2 : ℝ) ^ (p - 2)) *
            ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (a (k + 1) * r ^ (k + 1)) ^ p)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbw_le
          (by positivity)) (by positivity))
    _ = (1 + Real.pi) ^ p * ((1 + 2 * Real.pi⁻¹ * (2 * p) ^ p) * a 0 ^ p +
          (2 * Real.pi⁻¹ * (2 * p) ^ p * max 1 ((2 : ℝ) ^ (p - 2))) *
            ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (p - 2) * (a (k + 1) * r ^ (k + 1)) ^ p) := by ring
    _ ≤ ((1 + Real.pi) ^ p * (1 + 2 * Real.pi⁻¹ * (2 * p) ^ p * max 1 ((2 : ℝ) ^ (p - 2)))) *
          (a 0 ^ p + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (p - 2) * (a (n + 1) * r ^ (n + 1)) ^ p) := by
        rw [mul_assoc ((1 + Real.pi) ^ p)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right
            (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hm1))
            (Real.rpow_nonneg (ha_nn 0) p))
          (mul_le_mul_of_nonneg_right (by linarith) hS_nn)

/-- **Remark 6.1(1)**: explicit-exponent monotone Taylor coefficient characterization for
`DiskHardySpace p` ($1 < p < \infty$), with exponent $G = p - 2$. -/
theorem mem_diskHardy_iff_summable_of_antitone (p : ℝ) (hp : 1 < p) {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_anti : Antitone a) :
    (∃ g : DiskHardySpace p, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (g z)) ↔
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (p - 2) * a (n + 1) ^ p) := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ha_sum ↦ ?_⟩
  · let C : ℝ := (2 * Real.pi) * (p / (p - 1)) ^ p * ((4 * Real.pi) ^ p * (4 / Real.pi))
    have hC_nn : 0 ≤ C := by positivity
    refine summable_of_sum_range_le (c := C * ‖g‖ ^ p)
      (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (ha_nn (n + 1)) p)) fun K ↦ ?_
    have hlim : Tendsto
        (fun r : ℝ ↦ ∑ n ∈ Finset.range K,
          ((n + 1 : ℕ) : ℝ) ^ (p - 2) * (a (n + 1) * r ^ (n + 1)) ^ p)
        (𝓝[<] (1 : ℝ))
        (𝓝 (∑ n ∈ Finset.range K, ((n + 1 : ℕ) : ℝ) ^ (p - 2) * a (n + 1) ^ p)) := by
      have hcont : Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.range K,
          ((n + 1 : ℕ) : ℝ) ^ (p - 2) * (a (n + 1) * r ^ (n + 1)) ^ p) := by fun_prop
      simpa only [one_pow, mul_one] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hlow := powerSeriesFun_radialMean_lower hp ha_nn ha_anti hr0.le hr1 K
    have hmean_eq : Complex.DiskHardySpace.radialMean p (powerSeriesFun a) r =
        Complex.DiskHardySpace.radialMean p g r := by
      rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral,
        Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hmem := circle_mem_ball hr0.le hr1 θ
      rw [(hasSum_powerSeriesFun ha_nn ha_anti hmem).unique (hg _ hmem)]
    calc ∑ n ∈ Finset.range K, ((n + 1 : ℕ) : ℝ) ^ (p - 2) * (a (n + 1) * r ^ (n + 1)) ^ p
        ≤ C * Complex.DiskHardySpace.radialMean p (powerSeriesFun a) r := hlow
      _ = C * Complex.DiskHardySpace.radialMean p g r := by rw [hmean_eq]
      _ ≤ C * ‖g‖ ^ p := mul_le_mul_of_nonneg_left (g.radialMean_le_norm_rpow ⟨hr0.le, hr1⟩) hC_nn
  · let C : ℝ := (1 + Real.pi) ^ p *
        (1 + 2 * Real.pi⁻¹ * (2 * p) ^ p * max 1 ((2 : ℝ) ^ (p - 2)))
    have hC_nn : 0 ≤ C := by positivity
    let M : ℝ := C * (a 0 ^ p + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (p - 2) * a (n + 1) ^ p)
    have hbdd : Complex.DiskHardySpace.SatisfiesHardyBound p (powerSeriesFun a) := by
      refine (Complex.DiskHardySpace.satisfiesHardyBound_iff p _).mpr ⟨M, fun r hr ↦ ?_⟩
      have hup := powerSeriesFun_radialMean_upper hp ha_nn ha_anti hr.1 hr.2
      have hterm_le : ∀ n : ℕ,
          ((n + 1 : ℕ) : ℝ) ^ (p - 2) * (a (n + 1) * r ^ (n + 1)) ^ p ≤
            ((n + 1 : ℕ) : ℝ) ^ (p - 2) * a (n + 1) ^ p := fun n ↦
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg (ha_nn _) (pow_nonneg hr.1 _))
            (mul_le_of_le_one_right (ha_nn _) (pow_le_one₀ hr.1 hr.2.le)) hp0.le)
          (Real.rpow_nonneg (by positivity) _)
      have hsum_r : Summable
          (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (p - 2) * (a (n + 1) * r ^ (n + 1)) ^ p) :=
        ha_sum.of_nonneg_of_le (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (mul_nonneg (ha_nn _) (pow_nonneg hr.1 _)) p)) hterm_le
      exact hup.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (hsum_r.tsum_le_tsum hterm_le ha_sum)) hC_nn)
    let g : Complex.DiskHardySpace p :=
      Complex.DiskHardySpace.mkOfDifferentiableOn (powerSeriesFun a)
        (differentiableOn_powerSeriesFun ha_nn ha_anti).1 hbdd
    refine ⟨g, fun z hz ↦ ?_⟩
    rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]
    exact hasSum_powerSeriesFun ha_nn ha_anti hz

/-- **Remark 6.1(1)**: Property $(\star)$ (`HasMonotoneTaylorProperty`) on the unit-disc Hardy
space `DiskHardySpace p` for all $1 < p < \infty$, with exponent $G = p - 2$. -/
theorem hasMonotoneTaylorProperty_diskHardy (p : ℝ) (hp : 1 < p) :
    have : Fact (1 ≤ p) := ⟨hp.le⟩
    HasMonotoneTaylorProperty (DiskHardySpace p) p := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  exact ⟨⟨p - 2, by linarith, fun _ ha_nn ha_anti ↦
    mem_diskHardy_iff_summable_of_antitone p hp ha_nn ha_anti⟩⟩

/-- Corollary of Proposition 6.2 for `DiskHardySpace p` for all `1 < p < ∞`. -/
theorem one_le_of_isBoundedDiskHilbertTypeOp_diskHardy (p : ℝ) (hp : 1 < p) {lam : ℝ}
    (hlam : 0 < lam)
    (hbdd : have : Fact (1 ≤ p) := ⟨hp.le⟩
      IsBoundedDiskHilbertTypeOp (DiskHardySpace p) lam) : 1 ≤ lam := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  have : HasMonotoneTaylorProperty (DiskHardySpace p) p :=
    hasMonotoneTaylorProperty_diskHardy p hp
  exact one_le_of_isBoundedDiskHilbertTypeOp (zero_lt_one.trans hp) hlam hbdd

end Papers.arxiv_2205_05210

