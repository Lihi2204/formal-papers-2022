module

/- Source paper attribution (adapted work):
   Adapted from: Laurestine Bradford, Hannah Kohut, and Yuveshen Mooroogen,
   "Large subsets of Euclidean space avoiding infinite arithmetic progressions",
   arXiv:2205.04786 (2023-04-19), https://arxiv.org/abs/2205.04786,
   Proc. Amer. Math. Soc. (2023), https://doi.org/10.1090/proc/16404.
   Copyright (c) 2023 Laurestine Bradford, Hannah Kohut, and Yuveshen Mooroogen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2205_04786.Defs

import Papers.arxiv_2205_04786.Avoidance
import Papers.arxiv_2205_04786.Construction

/-!
# Repka's Problem, Irrational-Gap Reduction, and Higher Dimensions

This file formalizes Section 3 ("Solution to Repka's problem and higher dimensions") of Bradford,
Kohut, and Mooroogen, *Large subsets of Euclidean space avoiding infinite arithmetic progressions*
(`arXiv:2205.04786`).

We establish:
* the positive answer to Repka's problem in `ℝ` for every $\lambda \in [0, 1)$, obtained by
  choosing `N` with $2 / N \le 1 - \lambda$ and estimating `avoidSet N ∩ I` on any unit-length
  interval `I` using two adjacent integer unit intervals `[m, m + 1]` and `[m + 1, m + 2]`;
* the anonymous referee's irrational-to-all-gaps reduction: from Lebesgue measurable subsets
  avoiding irrational-gap progressions with arbitrary density $\mu \in [0, 1)$ on unit intervals,
  taking $T = S \cap r S$ for an irrational scale $r > 1$ yields a Lebesgue measurable subset
  avoiding all infinite arithmetic progressions with density at least $\lambda$ on every unit
  interval (together with the Borel-measurable variant);
* the $n$-dimensional extension to `EuclideanSpace ℝ (Fin n)` ($n \ge 1$) via Cartesian product
  avoidance and product Lebesgue measure on axis-parallel unit cubes, plus non-degenerate
  witnesses.

## Main declarations

* `volume_avoidSet_inter_unitInterval_ge`: lower bound
  `ENNReal.ofReal (1 - 2 / (N : ℝ)) ≤ volume (avoidSet N ∩ I)` for every `1 ≤ N` and unit
  interval `I`.
* `exists_unitInterval_avoid_infArithProg`: Repka's problem in `ℝ` for all $\lambda \in [0, 1)$.
* `exists_unitInterval_avoid_of_irrational_avoid` and
  `exists_unitInterval_avoid_of_irrational_avoid_measurable`: the referee's
  irrational-to-all-gaps reduction for unit-interval measure bounds.
* `not_containsInfArithProg_prod`, `not_containsInfArithProg_euclideanPi_family`, and
  `not_containsInfArithProg_euclideanPi`: Cartesian products and $n$-fold Euclidean products of
  progression-avoiding sets avoid infinite arithmetic progressions.
* `exists_axisUnitCube_avoid_infArithProg`: the higher-dimensional extension on
  `EuclideanSpace ℝ (Fin n)` for $n \ge 1$ and $\lambda \in [0, 1)$.

## Source correspondence

* `main.tex`:
  * Section 3 (, lines 270–289):
    `volume_avoidSet_inter_unitInterval_ge`, `exists_unitInterval_avoid_infArithProg`.
  * Section 3 (lines 293–311):
    `exists_unitInterval_avoid_of_irrational_avoid`,
    `exists_unitInterval_avoid_of_irrational_avoid_measurable`.
  * Section 3 (lines 315–344):
    `not_containsInfArithProg_prod`, `not_containsInfArithProg_euclideanPi_family`,
    `not_containsInfArithProg_euclideanPi`, `exists_axisUnitCube_avoid_infArithProg`.
-/

public section

namespace Papers.arxiv_2205_04786

open MeasureTheory

section RepkaProblem

private lemma volume_Icc_sdiff_avoidSet {N : ℕ} (hN : 1 ≤ N) (k : ℤ) :
    volume (Set.Icc (k : ℝ) ((k : ℝ) + 1) \ (avoidSet N ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1))) =
      ENNReal.ofReal (1 / (N : ℝ)) := by
  have hS_meas : MeasurableSet (avoidSet N) := measurableSet_avoidSet N
  have hsub : avoidSet N ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Icc (k : ℝ) ((k : ℝ) + 1) :=
    Set.inter_subset_right
  have hfin : volume (avoidSet N ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) ≠ ⊤ := by
    rw [volume_avoidSet_inter_Icc hN k]
    exact ENNReal.ofReal_ne_top
  rw [measure_sdiff hsub (hS_meas.inter measurableSet_Icc).nullMeasurableSet hfin,
    volume_avoidSet_inter_Icc hN k, Real.volume_Icc]
  have hsub1 : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
  rw [hsub1]
  have hN_nonneg : (0 : ℝ) ≤ 1 - 1 / (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hle : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hN1 (by positivity)
    linarith
  rw [← ENNReal.ofReal_sub 1 hN_nonneg]
  congr 1
  ring

/-- For any `1 ≤ N` and unit-length interval `I`, `avoidSet N ∩ I` has Lebesgue measure at least
`1 - 2 / N`. -/
theorem volume_avoidSet_inter_unitInterval_ge {N : ℕ} (hN : 1 ≤ N) {I : Set ℝ}
    (hI : IsUnitInterval I) :
    ENNReal.ofReal (1 - 2 / (N : ℝ)) ≤ volume (avoidSet N ∩ I) := by
  obtain ⟨m, hm⟩ := hI.exists_int_subset_Icc
  have hS_meas : MeasurableSet (avoidSet N) := measurableSet_avoidSet N
  have hI_vol : volume I = 1 := hI.volume_eq_one
  have hdiff_sub : I \ (avoidSet N ∩ I) ⊆
      (Set.Icc (m : ℝ) ((m : ℝ) + 1) \ (avoidSet N ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1))) ∪
      (Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2) \
        (avoidSet N ∩ Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2))) := by
    rintro x ⟨hxI, hxn⟩
    have hxcc := hm hxI
    have hx_notS : x ∉ avoidSet N := fun hxS ↦ hxn ⟨hxS, hxI⟩
    rcases le_or_gt x ((m : ℝ) + 1) with hle | hgt
    · left
      exact ⟨⟨hxcc.1, hle⟩, fun h ↦ hx_notS h.1⟩
    · right
      exact ⟨⟨hgt.le, by linarith [hxcc.2]⟩, fun h ↦ hx_notS h.1⟩
  have hdiff1 := volume_Icc_sdiff_avoidSet hN m
  have hdiff2 : volume (Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2) \
      (avoidSet N ∩ Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2))) = ENNReal.ofReal (1 / (N : ℝ)) := by
    have hcast1 : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((m : ℝ) + 1) + 1 = (m : ℝ) + 2 := by ring
    have h := volume_Icc_sdiff_avoidSet hN (m + 1)
    rwa [hcast1, hcast2] at h
  have hdiff_le : volume (I \ (avoidSet N ∩ I)) ≤ ENNReal.ofReal (2 / (N : ℝ)) := by
    calc volume (I \ (avoidSet N ∩ I))
        ≤ volume ((Set.Icc (m : ℝ) ((m : ℝ) + 1) \
            (avoidSet N ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1))) ∪
            (Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2) \
            (avoidSet N ∩ Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2)))) := measure_mono hdiff_sub
      _ ≤ volume (Set.Icc (m : ℝ) ((m : ℝ) + 1) \
            (avoidSet N ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1))) +
          volume (Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2) \
            (avoidSet N ∩ Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2))) := measure_union_le _ _
      _ = ENNReal.ofReal (1 / (N : ℝ)) + ENNReal.ofReal (1 / (N : ℝ)) := by rw [hdiff1, hdiff2]
      _ = ENNReal.ofReal (2 / (N : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hadd : volume (avoidSet N ∩ I) + volume (I \ (avoidSet N ∩ I)) = 1 := by
    have h1 := measure_inter_add_sdiff (μ := volume) I hS_meas
    rw [Set.inter_comm] at h1
    have h2 : I \ avoidSet N = I \ (avoidSet N ∩ I) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [h2] at h1
    rwa [hI_vol] at h1
  have hfin_diff : volume (I \ (avoidSet N ∩ I)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiff_le
  have hsub_eq : volume (avoidSet N ∩ I) = 1 - volume (I \ (avoidSet N ∩ I)) := by
    calc volume (avoidSet N ∩ I)
        = volume (avoidSet N ∩ I) + volume (I \ (avoidSet N ∩ I)) -
            volume (I \ (avoidSet N ∩ I)) := (ENNReal.add_sub_cancel_right hfin_diff).symm
      _ = 1 - volume (I \ (avoidSet N ∩ I)) := by rw [hadd]
  rw [hsub_eq]
  have hsub_ofReal : ENNReal.ofReal (1 - 2 / (N : ℝ)) = 1 - ENNReal.ofReal (2 / (N : ℝ)) := by
    rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
  rw [hsub_ofReal]
  exact tsub_le_tsub_left hdiff_le 1

/-- **Repka's problem in `ℝ`**: for every `lam < 1` (in particular every `lam ∈ [0, 1)`), there
exists a measurable subset `S` of `ℝ` intersecting every unit-length interval `I` in a set of
measure at least `ENNReal.ofReal lam`, while avoiding all infinite arithmetic progressions with
nonzero gap. -/
theorem exists_unitInterval_avoid_infArithProg {lam : ℝ} (hlam1 : lam < 1) :
    ∃ S : Set ℝ, MeasurableSet S ∧
      (∀ I : Set ℝ, IsUnitInterval I → ENNReal.ofReal lam ≤ volume (S ∩ I)) ∧
      ¬ ContainsInfArithProg S := by
  have hgap : 0 < 1 - lam := sub_pos.mpr hlam1
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (2 / (1 - lam)))
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast this.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hle : lam ≤ 1 - 2 / (N : ℝ) := by
    have h2 : 2 / (1 - lam) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    have hmul : 2 < (N : ℝ) * (1 - lam) := by
      have hmul' := (div_lt_iff₀ hgap).mp h2
      linarith
    have hdiv : 2 / (N : ℝ) < 1 - lam := (div_lt_iff₀ hN_pos).mpr (by linarith)
    linarith
  refine ⟨avoidSet N, measurableSet_avoidSet N, fun I hI ↦ ?_,
    not_containsInfArithProg_avoidSet hN1⟩
  exact (ENNReal.ofReal_le_ofReal hle).trans (volume_avoidSet_inter_unitInterval_ge hN1 hI)

end RepkaProblem

section IrrationalReduction

private lemma referee_reduction_measure_and_avoid
    {S : Set ℝ} (hSm : NullMeasurableSet S volume)
    {μ lam : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hlam1 : lam < 1)
    (hμ_eq : μ = (lam + √2) / (1 + √2))
    (hS_vol : ∀ I : Set ℝ, IsUnitInterval I → ENNReal.ofReal μ ≤ volume (S ∩ I))
    (hS_avoid : ¬ ContainsIrrationalGapArithProg S) :
    let r : ℝ := √2
    let T : Set ℝ := S ∩ ((fun x ↦ r * x) '' S)
    (∀ I : Set ℝ, IsUnitInterval I → ENNReal.ofReal lam ≤ volume (T ∩ I)) ∧
      ¬ ContainsInfArithProg T := by
  intro r T
  have hr_irr : Irrational r := irrational_sqrt_two
  have hr_gt : 1 < r := Real.one_lt_sqrt_two
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have h1r_pos : 0 < 1 + r := by positivity
  let rS : Set ℝ := (fun x ↦ r * x) '' S
  have hrS_meas : NullMeasurableSet rS volume := by
    have heq : rS = (fun x : ℝ ↦ r⁻¹ • x) ⁻¹' S := by
      ext y
      simp only [rS, Set.mem_image, Set.mem_preimage, smul_eq_mul]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [hr_ne] using hx
      · intro hy
        exact ⟨r⁻¹ * y, hy, by field_simp [hr_ne]⟩
    rw [heq]
    exact hSm.preimage (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hr_ne))
  have hT_meas : NullMeasurableSet T volume := hSm.inter hrS_meas
  refine ⟨?_, ?_⟩
  · intro I hI
    have hI_vol : volume I = 1 := hI.volume_eq_one
    obtain ⟨J, hJ, hJ_sub⟩ := hI.exists_unitInterval_image_inv_mul hr_gt
    have hdiff_unit : ∀ K : Set ℝ, IsUnitInterval K →
        volume (K \ S) ≤ ENNReal.ofReal (1 - μ) := by
      intro K hK
      have hK_vol : volume K = 1 := hK.volume_eq_one
      have hKS_fin : volume (S ∩ K) ≠ ⊤ := by
        have hle : volume (S ∩ K) ≤ 1 := hK_vol ▸ measure_mono Set.inter_subset_right
        exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
      have hadd := measure_inter_add_sdiff₀ (μ := volume) K hSm
      rw [Set.inter_comm] at hadd
      have hKS_eq : K \ S = K \ (S ∩ K) := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_inter_iff]
        tauto
      rw [hKS_eq] at hadd
      rw [hK_vol] at hadd
      have hsub_eq : volume (K \ (S ∩ K)) = 1 - volume (S ∩ K) := by
        have := congrArg (· - volume (S ∩ K)) hadd
        simpa [ENNReal.add_sub_cancel_left hKS_fin] using this
      rw [hKS_eq, hsub_eq, ENNReal.ofReal_sub 1 hμ0, ENNReal.ofReal_one]
      exact tsub_le_tsub_left (hS_vol K hK) 1
    have hIS : volume (I \ S) ≤ ENNReal.ofReal (1 - μ) := hdiff_unit I hI
    have hIrS : volume (I \ rS) ≤ ENNReal.ofReal r * ENNReal.ofReal (1 - μ) := by
      have hpre_eq : I \ rS = (fun y ↦ r⁻¹ * y) ⁻¹' (((fun x ↦ r⁻¹ * x) '' I) \ S) := by
        ext y
        simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_image, rS]
        constructor
        · rintro ⟨hyI, hyn⟩
          refine ⟨⟨y, hyI, rfl⟩, fun hyS ↦ hyn ⟨r⁻¹ * y, hyS, by field_simp [hr_ne]⟩⟩
        · rintro ⟨⟨x, hxI, hxy⟩, hyn⟩
          have hxeqy : x = y := by
            have hmul := congrArg (r * ·) hxy
            simpa [hr_ne] using hmul
          refine ⟨hxeqy ▸ hxI, ?_⟩
          rintro ⟨z, hzS, rfl⟩
          apply hyn
          simpa [hr_ne] using hzS
      have hinv_ne : r⁻¹ ≠ 0 := inv_ne_zero hr_ne
      rw [hpre_eq, Real.volume_preimage_mul_left hinv_ne, inv_inv, abs_of_pos hr_pos]
      calc ENNReal.ofReal r * volume (((fun x ↦ r⁻¹ * x) '' I) \ S)
          ≤ ENNReal.ofReal r * volume (J \ S) :=
            mul_le_mul_right (measure_mono (Set.sdiff_subset_sdiff_left hJ_sub)) _
        _ ≤ ENNReal.ofReal r * ENNReal.ofReal (1 - μ) :=
            mul_le_mul_right (hdiff_unit J hJ) _
    have hIT_sub : I \ T ⊆ (I \ S) ∪ (I \ rS) := by
      rintro x ⟨hxI, hxT⟩
      by_cases hxS : x ∈ S
      · right
        exact ⟨hxI, fun hxrS ↦ hxT ⟨hxS, hxrS⟩⟩
      · left
        exact ⟨hxI, hxS⟩
    have hIT_le : volume (I \ T) ≤ ENNReal.ofReal (1 - lam) := by
      calc volume (I \ T)
          ≤ volume ((I \ S) ∪ (I \ rS)) := measure_mono hIT_sub
        _ ≤ volume (I \ S) + volume (I \ rS) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 - μ) + ENNReal.ofReal r * ENNReal.ofReal (1 - μ) :=
            add_le_add hIS hIrS
        _ = ENNReal.ofReal (1 - lam) := by
            have h1μ_nonneg : 0 ≤ 1 - μ := sub_nonneg.mpr hμ1.le
            rw [← ENNReal.ofReal_mul hr_pos.le, ← ENNReal.ofReal_add h1μ_nonneg
              (mul_nonneg hr_pos.le h1μ_nonneg)]
            congr 1
            rw [hμ_eq]
            dsimp only [r]
            field_simp [h1r_pos.ne']
            ring
    have haddT := measure_inter_add_sdiff₀ (μ := volume) I hT_meas
    rw [Set.inter_comm] at haddT
    have h2 : I \ T = I \ (T ∩ I) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [h2, hI_vol] at haddT
    have hIT_fin : volume (I \ (T ∩ I)) ≠ ⊤ := by
      rw [← h2]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hIT_le
    have hsubT : volume (T ∩ I) = 1 - volume (I \ (T ∩ I)) := by
      calc volume (T ∩ I)
          = volume (T ∩ I) + volume (I \ (T ∩ I)) - volume (I \ (T ∩ I)) :=
              (ENNReal.add_sub_cancel_right hIT_fin).symm
        _ = 1 - volume (I \ (T ∩ I)) := by rw [haddT]
    have hlam_eq : ENNReal.ofReal lam = 1 - ENNReal.ofReal (1 - lam) := by
      have h1lam : (1 : ℝ) - (1 - lam) = lam := by ring
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hlam1.le), h1lam]
    rw [hsubT, ← h2, hlam_eq]
    exact tsub_le_tsub_left hIT_le 1
  · intro hAP
    rcases containsInfArithProg_iff.mp hAP with ⟨x, Δ, hΔ, hmem⟩
    by_cases hΔ_irr : Irrational Δ
    · apply hS_avoid
      rw [containsIrrationalGapArithProg_iff]
      exact ⟨x, Δ, hΔ_irr, fun n ↦ by simpa [smul_eq_mul] using (hmem n).1⟩
    · obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational hΔ_irr
      have hq : q ≠ 0 := Rat.cast_ne_zero.mp hΔ
      have hgap_irr : Irrational ((q : ℝ) / r) := hr_irr.ratCast_div hq
      apply hS_avoid
      rw [containsIrrationalGapArithProg_iff]
      refine ⟨x / r, (q : ℝ) / r, hgap_irr, fun n ↦ ?_⟩
      have hnT : x + (n : ℝ) • (q : ℝ) ∈ rS := (hmem n).2
      rcases hnT with ⟨y, hyS, hy_eq⟩
      have hy_eq' : y = x / r + (n : ℝ) * ((q : ℝ) / r) := by
        have hmul : r * y = r * (x / r + (n : ℝ) * ((q : ℝ) / r)) := by
          dsimp only at hy_eq
          rw [hy_eq]
          simp only [smul_eq_mul]
          field_simp [hr_ne]
        exact mul_left_cancel₀ hr_ne hmul
      rwa [← hy_eq']

/-- **Referee's irrational-to-all-gaps reduction** (for Lebesgue measurable sets
`NullMeasurableSet`): if for every `μ ∈ [0, 1)` there exists a Lebesgue measurable subset `S` of
`ℝ` intersecting every unit-length interval in measure at least `μ` and avoiding infinite
arithmetic progressions with irrational gap, then for every `lam ∈ [0, 1)` there exists a Lebesgue
measurable subset `T` of `ℝ` intersecting every unit-length interval in measure at least `lam` and
avoiding all infinite arithmetic progressions with nonzero gap. -/
theorem exists_unitInterval_avoid_of_irrational_avoid
    (h_irr : ∀ μ : ℝ, 0 ≤ μ → μ < 1 →
      ∃ S : Set ℝ, NullMeasurableSet S volume ∧
        (∀ I : Set ℝ, IsUnitInterval I → ENNReal.ofReal μ ≤ volume (S ∩ I)) ∧
        ¬ ContainsIrrationalGapArithProg S)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ T : Set ℝ, NullMeasurableSet T volume ∧
      (∀ I : Set ℝ, IsUnitInterval I → ENNReal.ofReal lam ≤ volume (T ∩ I)) ∧
      ¬ ContainsInfArithProg T := by
  let r : ℝ := √2
  have hr_gt : 1 < r := Real.one_lt_sqrt_two
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let μ : ℝ := (lam + r) / (1 + r)
  have h1r_pos : 0 < 1 + r := by positivity
  have hμ0 : 0 ≤ μ := div_nonneg (add_nonneg hlam0 hr_pos.le) h1r_pos.le
  have hμ1 : μ < 1 := (div_lt_one h1r_pos).mpr (by linarith)
  obtain ⟨S, hS_meas, hS_vol, hS_avoid⟩ := h_irr μ hμ0 hμ1
  let rS : Set ℝ := (fun x ↦ r * x) '' S
  let T : Set ℝ := S ∩ rS
  have hrS_meas : NullMeasurableSet rS volume := by
    have heq : rS = (fun x : ℝ ↦ r⁻¹ • x) ⁻¹' S := by
      ext y
      simp only [rS, Set.mem_image, Set.mem_preimage, smul_eq_mul]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [hr_ne] using hx
      · intro hy
        exact ⟨r⁻¹ * y, hy, by field_simp [hr_ne]⟩
    rw [heq]
    exact hS_meas.preimage (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hr_ne))
  obtain ⟨hT_vol, hT_avoid⟩ :=
    referee_reduction_measure_and_avoid hS_meas hμ0 hμ1 hlam1 rfl hS_vol hS_avoid
  exact ⟨T, hS_meas.inter hrS_meas, hT_vol, hT_avoid⟩

/-- Borel-measurable (`MeasurableSet`) variant of the referee's irrational-to-all-gaps
reduction. -/
theorem exists_unitInterval_avoid_of_irrational_avoid_measurable
    (h_irr : ∀ μ : ℝ, 0 ≤ μ → μ < 1 →
      ∃ S : Set ℝ, MeasurableSet S ∧
        (∀ I : Set ℝ, IsUnitInterval I → ENNReal.ofReal μ ≤ volume (S ∩ I)) ∧
        ¬ ContainsIrrationalGapArithProg S)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ T : Set ℝ, MeasurableSet T ∧
      (∀ I : Set ℝ, IsUnitInterval I → ENNReal.ofReal lam ≤ volume (T ∩ I)) ∧
      ¬ ContainsInfArithProg T := by
  let r : ℝ := √2
  have hr_gt : 1 < r := Real.one_lt_sqrt_two
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let μ : ℝ := (lam + r) / (1 + r)
  have h1r_pos : 0 < 1 + r := by positivity
  have hμ0 : 0 ≤ μ := div_nonneg (add_nonneg hlam0 hr_pos.le) h1r_pos.le
  have hμ1 : μ < 1 := (div_lt_one h1r_pos).mpr (by linarith)
  obtain ⟨S, hS_meas, hS_vol, hS_avoid⟩ := h_irr μ hμ0 hμ1
  let rS : Set ℝ := (fun x ↦ r * x) '' S
  let T : Set ℝ := S ∩ rS
  have hrS_meas : MeasurableSet rS := by
    have heq : rS = (fun x ↦ r⁻¹ * x) ⁻¹' S := by
      ext y
      simp only [rS, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [hr_ne] using hx
      · intro hy
        exact ⟨r⁻¹ * y, hy, by field_simp [hr_ne]⟩
    rw [heq]
    exact hS_meas.preimage (measurable_const.mul measurable_id)
  obtain ⟨hT_vol, hT_avoid⟩ :=
    referee_reduction_measure_and_avoid hS_meas.nullMeasurableSet hμ0 hμ1 hlam1 rfl
      hS_vol hS_avoid
  exact ⟨T, hS_meas.inter hrS_meas, hT_vol, hT_avoid⟩

end IrrationalReduction

section HigherDimensions

/-- If neither `A : Set E` nor `B : Set F` contains an infinite arithmetic progression with nonzero
gap, then their Cartesian product `A ×ˢ B` does not contain one either. -/
theorem not_containsInfArithProg_prod {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {A : Set E} {B : Set F}
    (hA : ¬ ContainsInfArithProg A) (hB : ¬ ContainsInfArithProg B) :
    ¬ ContainsInfArithProg (A ×ˢ B) := by
  intro hAP
  rcases containsInfArithProg_iff.mp hAP with ⟨x, Δ, hΔ, hmem⟩
  by_cases hΔ1 : Δ.1 ≠ 0
  · apply hA
    rw [containsInfArithProg_iff]
    exact ⟨x.1, Δ.1, hΔ1, fun n ↦ (hmem n).1⟩
  · have hΔ2 : Δ.2 ≠ 0 := by
      intro h2
      apply hΔ
      ext
      · exact not_ne_iff.mp hΔ1
      · exact h2
    apply hB
    rw [containsInfArithProg_iff]
    exact ⟨x.2, Δ.2, hΔ2, fun n ↦ (hmem n).2⟩

/-- If each coordinate set `S i : Set ℝ` contains no infinite arithmetic progression with nonzero
gap, then the box `{x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ S i}` contains no infinite
arithmetic progression with nonzero gap. -/
theorem not_containsInfArithProg_euclideanPi_family {n : ℕ} {S : Fin n → Set ℝ}
    (hS : ∀ i, ¬ ContainsInfArithProg (S i)) :
    ¬ ContainsInfArithProg {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ S i} := by
  intro hAP
  rcases containsInfArithProg_iff.mp hAP with ⟨x, Δ, hΔ, hmem⟩
  have hex : ∃ i : Fin n, Δ i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hΔ
    ext i
    exact hzero i
  obtain ⟨i, hi⟩ := hex
  apply hS i
  rw [containsInfArithProg_iff]
  refine ⟨x i, Δ i, hi, fun k ↦ ?_⟩
  have hk := hmem k i
  simpa [smul_eq_mul] using hk

/-- If `S : Set ℝ` contains no infinite arithmetic progression with nonzero gap, then its `n`-fold
Euclidean product `{x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ S}` contains no infinite arithmetic
progression with nonzero gap. -/
theorem not_containsInfArithProg_euclideanPi {n : ℕ} {S : Set ℝ}
    (hS : ¬ ContainsInfArithProg S) :
    ¬ ContainsInfArithProg {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ S} :=
  not_containsInfArithProg_euclideanPi_family fun _ ↦ hS

/-- **Higher-dimensional extension**: for every `lam ∈ [0, 1)` and `n ≥ 1`, there exists a Lebesgue
measurable subset `E` of `EuclideanSpace ℝ (Fin n)` intersecting every axis-parallel unit cube `Q`
in a set of measure at least `lam`, while avoiding all infinite arithmetic progressions with nonzero
gap. -/
theorem exists_axisUnitCube_avoid_infArithProg {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E ∧
      (∀ Q : Set (EuclideanSpace ℝ (Fin n)), IsAxisUnitCube Q →
        ENNReal.ofReal lam ≤ volume (E ∩ Q)) ∧
      ¬ ContainsInfArithProg E := by
  have hn_ne : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let μ : ℝ := lam ^ ((n : ℝ)⁻¹)
  have hμ0 : 0 ≤ μ := Real.rpow_nonneg hlam0 _
  have hμ1 : μ < 1 := Real.rpow_lt_one hlam0 hlam1 (inv_pos.mpr hn_pos)
  obtain ⟨S, hS_meas, hS_vol, hS_avoid⟩ := exists_unitInterval_avoid_infArithProg hμ1
  let E : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ S}
  have hE_eq : E = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (Set.univ.pi fun _ ↦ S) := by
    ext x
    simp [E, Set.mem_pi]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact (MeasurableSet.univ_pi fun _ ↦ hS_meas).preimage
      (PiLp.volume_preserving_ofLp (Fin n)).measurable
  refine ⟨E, hE_meas, ?_, not_containsInfArithProg_euclideanPi hS_avoid⟩
  intro Q hQ
  rcases isAxisUnitCube_def Q |>.mp hQ with ⟨I, hI, rfl⟩
  have hIQ_eq : E ∩ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I i} =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (Set.univ.pi fun i ↦ S ∩ I i) := by
    ext x
    simp [E, Set.mem_pi, forall_and]
  rw [hIQ_eq, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ (hS_meas.inter (hI i).measurableSet)).nullMeasurableSet,
    volume_pi_pi]
  have hprod_ge : (ENNReal.ofReal μ) ^ n ≤ ∏ i : Fin n, volume (S ∩ I i) := by
    calc (ENNReal.ofReal μ) ^ n
        = ∏ _i : Fin n, ENNReal.ofReal μ := by simp
      _ ≤ ∏ i : Fin n, volume (S ∩ I i) :=
          Finset.prod_le_prod fun i _ ↦ hS_vol (I i) (hI i)
  have hpow_eq : (ENNReal.ofReal μ) ^ n = ENNReal.ofReal lam := by
    rw [← ENNReal.ofReal_pow hμ0 n, Real.rpow_inv_natCast_pow hlam0 hn_ne]
  rwa [← hpow_eq]

end HigherDimensions

section Witnesses

/-- Non-degenerate witness for `exists_unitInterval_avoid_infArithProg`: at `N = 5`, `avoidSet 5`
is nonempty, measurable, intersects every unit-length interval `I` in measure at least `1 / 2`,
and avoids all infinite arithmetic progressions. -/
theorem exists_unitInterval_avoid_witness :
    (1 / 2 : ℝ) ∈ avoidSet 5 ∧ MeasurableSet (avoidSet 5) ∧
      (∀ I : Set ℝ, IsUnitInterval I → ENNReal.ofReal (1 / 2) ≤ volume (avoidSet 5 ∩ I)) ∧
      ¬ ContainsInfArithProg (avoidSet 5) := by
  refine ⟨?_, measurableSet_avoidSet 5, fun I hI ↦ ?_,
    not_containsInfArithProg_avoidSet (by decide : 1 ≤ 5)⟩
  · rw [mem_avoidSet_iff]
    refine ⟨0, ?_⟩
    rw [avoidPiece_zero, mem_deletedUnitInterval_iff, mem_subintervalQ_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · have hle : (1 / 2 : ℝ) ≤ 1 - 2 / ((5 : ℕ) : ℝ) := by norm_num
    exact (ENNReal.ofReal_le_ofReal hle).trans
      (volume_avoidSet_inter_unitInterval_ge (by decide : 1 ≤ 5) hI)

/-- Non-degenerate witness for `exists_axisUnitCube_avoid_infArithProg` in dimension `n = 2`:
the product `{x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ avoidSet 5}` is nonempty, measurable,
intersects every axis-parallel unit square `Q` in measure at least `1 / 4`, and avoids all
infinite arithmetic progressions. -/
theorem exists_axisUnitCube_avoid_witness :
    let E : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ avoidSet 5}
    E.Nonempty ∧ MeasurableSet E ∧
      (∀ Q : Set (EuclideanSpace ℝ (Fin 2)), IsAxisUnitCube Q →
        ENNReal.ofReal (1 / 4) ≤ volume (E ∩ Q)) ∧
      ¬ ContainsInfArithProg E := by
  intro E
  have hS := exists_unitInterval_avoid_witness
  have hE_eq : E = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (Set.univ.pi fun _ ↦ avoidSet 5) := by
    ext x; simp [E, Set.mem_pi]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact (MeasurableSet.univ_pi fun _ ↦ hS.2.1).preimage
      (PiLp.volume_preserving_ofLp (Fin 2)).measurable
  refine ⟨⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)), fun _ ↦ hS.1⟩, hE_meas, ?_,
    not_containsInfArithProg_euclideanPi hS.2.2.2⟩
  intro Q hQ
  rcases isAxisUnitCube_def Q |>.mp hQ with ⟨I, hI, rfl⟩
  have hIQ_eq : E ∩ {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ I i} =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (Set.univ.pi fun i ↦ avoidSet 5 ∩ I i) := by
    ext x; simp [E, Set.mem_pi, forall_and]
  rw [hIQ_eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ (hS.2.1.inter (hI i).measurableSet)).nullMeasurableSet,
    volume_pi_pi]
  have hprod : (ENNReal.ofReal (1 / 2)) ^ 2 ≤ ∏ i : Fin 2, volume (avoidSet 5 ∩ I i) := by
    calc (ENNReal.ofReal (1 / 2)) ^ 2
        = ∏ _i : Fin 2, ENNReal.ofReal (1 / 2) := by simp
      _ ≤ ∏ i : Fin 2, volume (avoidSet 5 ∩ I i) :=
          Finset.prod_le_prod fun i _ ↦ hS.2.2.1 (I i) (hI i)
  have hquarter : ENNReal.ofReal (1 / 4) = (ENNReal.ofReal (1 / 2)) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by norm_num) 2]
    congr 1; norm_num
  rwa [hquarter]

/-- Non-degenerate witness for `exists_unitInterval_avoid_of_irrational_avoid`: the
irrational-gap avoidance hypothesis is unconditionally satisfied by `avoidSet`, yielding a
Lebesgue measurable subset `T` of `ℝ` avoiding all infinite arithmetic progressions with measure at
least `1 / 2` on every unit-length interval. -/
theorem exists_unitInterval_avoid_of_irrational_avoid_witness :
    ∃ T : Set ℝ, NullMeasurableSet T volume ∧
      (∀ I : Set ℝ, IsUnitInterval I → ENNReal.ofReal (1 / 2) ≤ volume (T ∩ I)) ∧
      ¬ ContainsInfArithProg T :=
  exists_unitInterval_avoid_of_irrational_avoid
    (fun _ _ hμ1 ↦
      let ⟨S, hSm, hvol, havoid⟩ := exists_unitInterval_avoid_infArithProg hμ1
      ⟨S, hSm.nullMeasurableSet, hvol, fun h ↦ havoid h.containsInfArithProg⟩)
    (by norm_num) (by norm_num)

end Witnesses

end Papers.arxiv_2205_04786
