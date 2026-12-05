module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Xi Geng, "On the lack
   of Gaussian tail for rough line integrals along fractional Brownian paths", arXiv:2206.12161,
   https://arxiv.org/abs/2206.12161, DOI: https://doi.org/10.1007/s00440-023-01242-4. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2206_12161.SobolevFunctional
public import Papers.arxiv_2206_12161.WeierstrassGrowth

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Growth of `J(λ h_α)` Along the Weierstrass Cameron–Martin Path

This module formalizes Lemma `lem:JGrowth` and `\label{eq:JGrowthSim}` of Boedihardjo–Geng
(arXiv:2206.12161): for `H ∈ (1/4, 1/2)`, `α ∈ (H + 1/2, 1)`, and `φ` of class `C^2` with bounded
first and second derivatives satisfying the non-degeneracy condition `\label{eq:NonDegPhi}`, there
exists `C > 0` such that
$$J(\lambda \rho h_\alpha) \ge C \lambda^{\frac{1 - 2H}{\alpha}} \quad (\forall \lambda > 1)$$
and equivalently `J(λ h_α) ≥ C' λ^((1 - 2H) / α)` for all sufficiently large `λ`.

## Main declarations

* `hasFiniteHolder01_weierstrassPath`
* `sobolevTriFunctional_weierstrass_growth`
* `sobolevTriFunctional_weierstrass_growth_large`

## Source correspondence

Corresponds to `main.tex`:
* `\label{lem:JGrowth}`, `\label{eq:JPf1}`, `\label{eq:BeforeBranchingIntoTwoMethods}`,
  `\label{eq:JLowerPf}`, `\label{eq:JGrowthSim}`: `sobolevTriFunctional_weierstrass_growth`,
  `sobolevTriFunctional_weierstrass_growth_large`.

## Formalization notes

See `Papers/arxiv-2206.12161/README.md` (`## Formalization Notes`) for the minor typographical
`ρ μ` vs `(ρ μ)^2` factor in `\label{eq:BeforeBranchingIntoTwoMethods}` and `\label{eq:JLowerPf}`.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2206_12161

private lemma two_rpow_pos''' (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x :=
  Real.rpow_pos_of_pos two_pos x

/-- `weierstrassPath α` has finite `α`-Hölder seminorm on `[0, 1]` for `α ∈ (0, 1)`. -/
theorem hasFiniteHolder01_weierstrassPath {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasFiniteHolder01 α (weierstrassPath α) := by
  refine ⟨weierstrassLowLipConst α + weierstrassHighHolderConst α,
    add_nonneg (weierstrassLowLipConst_pos hα1).le (weierstrassHighHolderConst_pos hα0 hα1).le,
    fun s hs t ht ↦ ?_⟩
  have hinc := weierstrassPath_increment_bound hα0 hα1 s t
  have hd_le1 : |t - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hd_pow : |t - s| ≤ |t - s| ^ α := by
    rcases (abs_nonneg (t - s)).eq_or_lt with heq | hpos
    · rw [← heq, Real.zero_rpow hα0.ne']
    · have h1 := Real.rpow_le_rpow_of_exponent_ge hpos hd_le1 hα1.le
      rwa [Real.rpow_one] at h1
  calc |weierstrassPath α t - weierstrassPath α s|
      ≤ weierstrassLowLipConst α * |t - s| + weierstrassHighHolderConst α * |t - s| ^ α := hinc
    _ ≤ weierstrassLowLipConst α * |t - s| ^ α +
          weierstrassHighHolderConst α * |t - s| ^ α :=
          add_le_add (mul_le_mul_of_nonneg_left hd_pow (weierstrassLowLipConst_pos hα1).le) le_rfl
    _ = (weierstrassLowLipConst α + weierstrassHighHolderConst α) * |t - s| ^ α := by ring

private lemma Ioo_sub_subset_Icc {c ε' : ℝ} (hε'0 : 0 < ε')
    (hc : Ioo (c - ε') (c + ε') ⊆ Ioo (0 : ℝ) 1) :
    0 ≤ c - ε' ∧ c + ε' ≤ 1 := by
  constructor
  · by_contra hlt; push Not at hlt
    have hpt : (c - ε' + min 0 (c + ε')) / 2 ∈ Ioo (c - ε') (c + ε') := by
      rcases le_total 0 (c + ε') with h0 | h0
      · rw [min_eq_left h0]; constructor <;> linarith
      · rw [min_eq_right h0]; constructor <;> linarith
    have h01 := hc hpt
    rcases le_total 0 (c + ε') with h0 | h0
    · rw [min_eq_left h0] at h01; linarith [h01.1]
    · rw [min_eq_right h0] at h01; linarith [h01.1]
  · by_contra hgt; push Not at hgt
    have hpt : (max 1 (c - ε') + (c + ε')) / 2 ∈ Ioo (c - ε') (c + ε') := by
      rcases le_total 1 (c - ε') with h1 | h1
      · rw [max_eq_right h1]; constructor <;> linarith
      · rw [max_eq_left h1]; constructor <;> linarith
    have h01 := hc hpt
    rcases le_total 1 (c - ε') with h1 | h1
    · rw [max_eq_right h1] at h01; linarith [h01.2]
    · rw [max_eq_left h1] at h01; linarith [h01.2]

private lemma dyadic_rescaling_triangle_integrable {H S M₁ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hS_pos : 0 < S) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hM₁ : 0 ≤ M₁)
    (hψ_hol : ∀ a b : ℝ, |a - b| ≤ 1 → |ψ a - ψ b| ≤ M₁ * |a - b| ^ (H + 1 / 2)) :
    let G : ℝ × ℝ → ℝ := fun q ↦ (ψ (S * q.1) - ψ (S * (q.1 - q.2))) ^ 2 * q.2 ^ (2 * H - 2)
    let T₁ : Set (ℝ × ℝ) := {q | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) q.1}
    Integrable (T₁.indicator G) (volume.prod volume) := by
  intro G T₁
  obtain ⟨B_S, hB_S⟩ := isCompact_Icc.bddAbove_image hψ_cont.abs.continuousOn
  set M_S : ℝ := max M₁ (2 * max 0 B_S)
  have hM_S_nn : 0 ≤ M_S := le_trans hM₁ (le_max_left _ _)
  have hhol_Icc : ∀ a ∈ Icc (0 : ℝ) S, ∀ b ∈ Icc (0 : ℝ) S,
      |ψ a - ψ b| ≤ M_S * |a - b| ^ (H + 1 / 2) := fun a ha b hb ↦ by
    by_cases h1 : |a - b| ≤ 1
    · exact (hψ_hol a b h1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))
    · push Not at h1
      have ha_le : |ψ a| ≤ max 0 B_S := (hB_S ⟨a, ha, rfl⟩).trans (le_max_right 0 B_S)
      have hb_le : |ψ b| ≤ max 0 B_S := (hB_S ⟨b, hb, rfl⟩).trans (le_max_right 0 B_S)
      have hpow1 : 1 ≤ |a - b| ^ (H + 1 / 2) := Real.one_le_rpow h1.le (by linarith)
      calc |ψ a - ψ b| ≤ |ψ a| + |ψ b| := abs_sub _ _
        _ ≤ 2 * max 0 B_S := by linarith
        _ ≤ M_S * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ M_S * |a - b| ^ (H + 1 / 2) := mul_le_mul_of_nonneg_left hpow1 hM_S_nn
  have hT₁_meas : MeasurableSet T₁ :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioi.preimage measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
  have hG_cont : ContinuousOn G T₁ := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ (ψ (S * q.1) - ψ (S * (q.1 - q.2))) ^ 2) T₁ :=
      ((hψ_cont.comp_continuousOn (continuousOn_const.mul continuousOn_fst)).sub
        (hψ_cont.comp_continuousOn (continuousOn_const.mul
          (continuousOn_fst.sub continuousOn_snd)))).pow 2
    have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 ^ (2 * H - 2)) T₁ :=
      continuousOn_snd.rpow_const fun q hq ↦ Or.inl hq.2.1.ne'
    exact h1.mul h2
  have haesm_T₁ : AEStronglyMeasurable (T₁.indicator G) (volume.prod volume) := by
    change AEStronglyMeasurable (T₁.indicator G) (volume : Measure (ℝ × ℝ))
    exact (aestronglyMeasurable_indicator_iff hT₁_meas).mpr (hG_cont.aestronglyMeasurable hT₁_meas)
  have hpt_bound : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) t,
      G (t, w) ≤ (M_S * S ^ (H + 1 / 2)) ^ 2 * w ^ (4 * H - 1) := by
    intro t ht w hw
    have hw_pos : 0 < w := hw.1
    have htS : S * t ∈ Icc (0 : ℝ) S :=
      ⟨mul_nonneg hS_pos.le ht.1.le, mul_le_of_le_one_right hS_pos.le ht.2.le⟩
    have htwS : S * (t - w) ∈ Icc (0 : ℝ) S :=
      ⟨mul_nonneg hS_pos.le (sub_nonneg.mpr hw.2.le),
        mul_le_of_le_one_right hS_pos.le (by linarith [ht.2, hw.1])⟩
    have hinc := hhol_Icc (S * t) htS (S * (t - w)) htwS
    have hdiff_eq : |S * t - S * (t - w)| = S * w := by
      rw [show S * t - S * (t - w) = S * w by ring, abs_of_pos (mul_pos hS_pos hw_pos)]
    rw [hdiff_eq, Real.mul_rpow hS_pos.le hw_pos.le] at hinc
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hinc 2
    rw [sq_abs] at hsq
    calc (ψ (S * t) - ψ (S * (t - w))) ^ 2 * w ^ (2 * H - 2)
        ≤ (M_S * (S ^ (H + 1 / 2) * w ^ (H + 1 / 2))) ^ 2 * w ^ (2 * H - 2) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hw_pos.le _)
      _ = (M_S * S ^ (H + 1 / 2)) ^ 2 * ((w ^ (H + 1 / 2)) ^ 2 * w ^ (2 * H - 2)) := by ring
      _ = (M_S * S ^ (H + 1 / 2)) ^ 2 * w ^ (4 * H - 1) := by
          rw [← Real.rpow_natCast (w ^ (H + 1 / 2)) 2, ← Real.rpow_mul hw_pos.le,
            ← Real.rpow_add hw_pos]
          congr 2; push_cast; ring
  have hslice_int : ∀ t ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun w ↦ G (t, w)) (Ioo (0 : ℝ) t) := by
    intro t ht
    have hdom : IntegrableOn (fun w : ℝ ↦ (M_S * S ^ (H + 1 / 2)) ^ 2 * w ^ (4 * H - 1))
        (Ioo (0 : ℝ) t) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff ht.1).mpr (by linarith)).const_mul _
    have hcont_w : ContinuousOn (fun w ↦ G (t, w)) (Ioo (0 : ℝ) t) :=
      hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun w hw ↦ ⟨ht, hw⟩
    refine hdom.mono' (hcont_w.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hw.1.le _))]
    exact hpt_bound t ht w hw
  rw [integrable_prod_iff haesm_T₁]
  constructor
  · filter_upwards with t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have hfun : (fun w : ℝ ↦ T₁.indicator G (t, w)) =
          (Ioo (0 : ℝ) t).indicator (fun w ↦ G (t, w)) := by
        ext w
        by_cases hw : w ∈ Ioo (0 : ℝ) t
        · simp [Set.indicator_of_mem (show (t, w) ∈ T₁ from ⟨ht, hw⟩), Set.indicator_of_mem hw]
        · simp [Set.indicator_of_notMem (show (t, w) ∉ T₁ from fun h ↦ hw h.2),
            Set.indicator_of_notMem hw]
      rw [hfun, integrable_indicator_iff measurableSet_Ioo]
      exact hslice_int t ht
    · have hfun : (fun w : ℝ ↦ T₁.indicator G (t, w)) = fun _ ↦ 0 := by
        ext w; simp [Set.indicator_of_notMem (show (t, w) ∉ T₁ from fun h ↦ ht h.1)]
      rw [hfun]; exact integrable_zero _ _ _
  · have hdom_t : IntegrableOn
        (fun t : ℝ ↦ (M_S * S ^ (H + 1 / 2)) ^ 2 * (t ^ (4 * H) / (4 * H))) (Ioo (0 : ℝ) 1) :=
      (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 4 * H) (t := 1) zero_lt_one).mpr
        (by linarith)).div_const (4 * H)).const_mul _
    rw [← integrable_indicator_iff measurableSet_Ioo] at hdom_t
    refine hdom_t.mono' haesm_T₁.norm.integral_prod_right' ?_
    filter_upwards with t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have hfun : (fun w : ℝ ↦ ‖T₁.indicator G (t, w)‖) =
          (Ioo (0 : ℝ) t).indicator (fun w ↦ G (t, w)) := by
        ext w
        by_cases hw : w ∈ Ioo (0 : ℝ) t
        · rw [Set.indicator_of_mem (show (t, w) ∈ T₁ from ⟨ht, hw⟩), Set.indicator_of_mem hw,
            Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hw.1.le _))]
        · rw [Set.indicator_of_notMem (show (t, w) ∉ T₁ from fun h ↦ hw h.2), norm_zero,
            Set.indicator_of_notMem hw]
      rw [hfun, integral_indicator measurableSet_Ioo,
        Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun w hw ↦
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hw.1.le _))]
      have hle_dom : ∫ w in Ioo (0 : ℝ) t, G (t, w) ≤
          ∫ w in Ioo (0 : ℝ) t, (M_S * S ^ (H + 1 / 2)) ^ 2 * w ^ (4 * H - 1) :=
        setIntegral_mono_on (hslice_int t ht)
          (((intervalIntegral.integrableOn_Ioo_rpow_iff ht.1).mpr (by linarith)).const_mul _)
          measurableSet_Ioo (hpt_bound t ht)
      have hval_w : ∫ w in Ioo (0 : ℝ) t, w ^ (4 * H - 1) = t ^ (4 * H) / (4 * H) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.1.le,
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 4 * H - 1)),
          show 4 * H - 1 + 1 = 4 * H by ring,
          Real.zero_rpow (by linarith : 4 * H ≠ 0), sub_zero]
      rw [integral_const_mul, hval_w] at hle_dom
      exact hle_dom
    · rw [Set.indicator_of_notMem ht]
      have hfun : (fun w : ℝ ↦ ‖T₁.indicator G (t, w)‖) = fun _ ↦ 0 := by
        ext w; simp [Set.indicator_of_notMem (show (t, w) ∉ T₁ from fun h ↦ ht h.1)]
      rw [hfun, integral_zero, norm_zero]

private lemma rectangle_rescaling_eval {H S ε' c_k : ℝ} {k : ℕ}
    (hS_pos : 0 < S) (hε'0 : 0 < ε') {ψ : ℝ → ℝ}
    (hR_int : IntegrableOn
      (fun q : ℝ × ℝ ↦ (ψ (S * q.1) - ψ (S * (q.1 - q.2))) ^ 2 * q.2 ^ (2 * H - 2))
      (Ioo (S⁻¹ * (c_k - ε' + k)) (S⁻¹ * (c_k + ε' + k)) ×ˢ Ioo (0 : ℝ) (S⁻¹ * ε'))) :
    ∫ q in Ioo (S⁻¹ * (c_k - ε' + k)) (S⁻¹ * (c_k + ε' + k)) ×ˢ Ioo (0 : ℝ) (S⁻¹ * ε'),
        (ψ (S * q.1) - ψ (S * (q.1 - q.2))) ^ 2 * q.2 ^ (2 * H - 2) =
      S ^ (-2 * H) * ∫ u in Ioo (0 : ℝ) ε',
        u ^ (2 * H - 2) *
          (∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2) := by
  have hS_inv_pos : 0 < S⁻¹ := inv_pos.mpr hS_pos
  let G : ℝ × ℝ → ℝ := fun q ↦ (ψ (S * q.1) - ψ (S * (q.1 - q.2))) ^ 2 * q.2 ^ (2 * H - 2)
  let I_k : Set ℝ := Ioo (S⁻¹ * (c_k - ε' + k)) (S⁻¹ * (c_k + ε' + k))
  have hμ_prod : (volume : Measure (ℝ × ℝ)).restrict (I_k ×ˢ Ioo (0 : ℝ) (S⁻¹ * ε')) =
      (volume.restrict I_k).prod (volume.restrict (Ioo (0 : ℝ) (S⁻¹ * ε'))) :=
    (Measure.prod_restrict I_k (Ioo (0 : ℝ) (S⁻¹ * ε'))).symm
  have hprod_G : Integrable G
      ((volume.restrict I_k).prod (volume.restrict (Ioo (0 : ℝ) (S⁻¹ * ε')))) := by
    rwa [← hμ_prod]
  have h_fub : ∫ q in I_k ×ˢ Ioo (0 : ℝ) (S⁻¹ * ε'), G q =
      ∫ w in Ioo (0 : ℝ) (S⁻¹ * ε'), ∫ t in I_k, G (t, w) := by
    rw [show (∫ q in I_k ×ˢ Ioo (0 : ℝ) (S⁻¹ * ε'), G q) =
        ∫ q, G q ∂((volume : Measure (ℝ × ℝ)).restrict (I_k ×ˢ Ioo (0 : ℝ) (S⁻¹ * ε'))) from rfl,
      hμ_prod, MeasureTheory.integral_prod_symm _ hprod_G]
  have hinner_v : ∀ w : ℝ,
      ∫ t in I_k, G (t, w) =
        S⁻¹ * w ^ (2 * H - 2) *
          ∫ v in (c_k - ε')..(c_k + ε'),
            (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - S * w)) ^ 2 := fun w ↦ by
    dsimp only [G]
    rw [integral_mul_const]
    have hscale :
        (∫ t in I_k, (ψ (S * t) - ψ (S * (t - w))) ^ 2) =
          S⁻¹ * ∫ v in (c_k - ε')..(c_k + ε'),
            (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - S * w)) ^ 2 := by
      dsimp only [I_k]
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left (by linarith) hS_inv_pos.le)]
      have heq_f : (fun t : ℝ ↦ (ψ (S * t) - ψ (S * (t - w))) ^ 2) =
          (fun t : ℝ ↦ (ψ (S * t) - ψ (S * t - S * w)) ^ 2) := funext fun t ↦ by
        rw [mul_sub]
      rw [heq_f]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun x : ℝ ↦ (ψ x - ψ (x - S * w)) ^ 2) hS_pos.ne'
        (a := S⁻¹ * (c_k - ε' + k)) (b := S⁻¹ * (c_k + ε' + k))
      have hs1 : S * (S⁻¹ * (c_k - ε' + k)) = c_k - ε' + k := by
        rw [← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul]
      have hs2 : S * (S⁻¹ * (c_k + ε' + k)) = c_k + ε' + k := by
        rw [← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul]
      rw [smul_eq_mul, hs1, hs2] at hcomp
      have hshift := intervalIntegral.integral_comp_add_right
        (fun x : ℝ ↦ (ψ x - ψ (x - S * w)) ^ 2) (k : ℝ)
        (a := c_k - ε') (b := c_k + ε')
      have hshift_eq : ∫ x in (c_k - ε' + (k : ℝ))..(c_k + ε' + (k : ℝ)),
            (ψ x - ψ (x - S * w)) ^ 2 =
          ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - S * w)) ^ 2 :=
        hshift.symm
      rw [hshift_eq] at hcomp
      exact hcomp
    rw [hscale]; ring
  rw [h_fub]
  simp_rw [hinner_v]
  let F : ℝ → ℝ := fun u ↦ S⁻¹ * (S⁻¹ * u) ^ (2 * H - 2) *
    ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2
  have hchg : (∫ w in Ioo (0 : ℝ) (S⁻¹ * ε'),
      S⁻¹ * w ^ (2 * H - 2) *
        ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - S * w)) ^ 2) =
      ∫ w in Ioo (0 : ℝ) (S⁻¹ * ε'), F (S * w) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
    dsimp only [F]
    rw [← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
  rw [hchg, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (mul_nonneg hS_inv_pos.le hε'0.le)]
  have hcomp_u := intervalIntegral.integral_comp_mul_left F hS_pos.ne' (a := 0) (b := S⁻¹ * ε')
  rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul, smul_eq_mul] at hcomp_u
  rw [hcomp_u, intervalIntegral.integral_of_le hε'0.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← integral_const_mul]
  have hpow_fac : EqOn (fun u : ℝ ↦ S⁻¹ * F u)
      (fun u : ℝ ↦ S ^ (-2 * H) * (u ^ (2 * H - 2) *
        ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2))
      (Ioo (0 : ℝ) ε') := fun u hu ↦ by
    dsimp only [F]
    rw [Real.mul_rpow hS_inv_pos.le hu.1.le, Real.inv_rpow hS_pos.le,
      ← Real.rpow_neg hS_pos.le, ← Real.rpow_neg_one S]
    have h1 : S ^ (-1 : ℝ) * S ^ (-1 : ℝ) = S ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hS_pos]; norm_num
    have h2 : S ^ (-2 : ℝ) * S ^ (-(2 * H - 2)) = S ^ (-2 * H) := by
      rw [← Real.rpow_add hS_pos]; congr 1; ring
    calc S ^ (-1 : ℝ) * (S ^ (-1 : ℝ) * (S ^ (-(2 * H - 2)) * u ^ (2 * H - 2)) *
          ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2)
        = ((S ^ (-1 : ℝ) * S ^ (-1 : ℝ)) * S ^ (-(2 * H - 2))) * (u ^ (2 * H - 2) *
            ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2) := by
              ring
      _ = S ^ (-2 * H) * (u ^ (2 * H - 2) *
            ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2) := by
              rw [h1, h2]
  rw [setIntegral_congr_fun measurableSet_Ioo hpow_fac, integral_const_mul]

/-- Dyadic rescaling and Fubini lower bound (`\label{eq:JPf1}`). -/
private lemma sobolevTriFunctional_dyadic_rescaling_lower {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hψ_hol : ∀ a b : ℝ, |a - b| ≤ 1 → |ψ a - ψ b| ≤ M₁ * |a - b| ^ (H + 1 / 2))
    (N : ℕ) {ε' : ℝ} (hε'0 : 0 < ε')
    (c_seq : ℕ → ℝ) (hc_seq : ∀ k, Ioo (c_seq k - ε') (c_seq k + ε') ⊆ Ioo (0 : ℝ) 1) :
    (2 : ℝ) ^ (-2 * (N : ℝ) * H) *
      ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ N),
        ∫ u in Ioo (0 : ℝ) ε',
          u ^ (2 * H - 2) *
            (∫ v in (c_seq k - ε')..(c_seq k + ε'),
              (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2) ≤
    sobolevTriFunctional H ψ (fun t ↦ (2 : ℝ) ^ (N : ℝ) * t) := by
  set S : ℝ := (2 : ℝ) ^ (N : ℝ)
  have hS_eq : S = (2 : ℝ) ^ N := Real.rpow_natCast 2 N
  have hS_pos : 0 < S := Real.rpow_pos_of_pos two_pos _
  have hS_inv_pos : 0 < S⁻¹ := inv_pos.mpr hS_pos
  let G : ℝ × ℝ → ℝ := fun q ↦ (ψ (S * q.1) - ψ (S * (q.1 - q.2))) ^ 2 * q.2 ^ (2 * H - 2)
  let T₁ : Set (ℝ × ℝ) := {q | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) q.1}
  have hT₁_meas : MeasurableSet T₁ :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioi.preimage measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
  have hT₁_int : Integrable (T₁.indicator G) (volume.prod volume) :=
    dyadic_rescaling_triangle_integrable hH0 hH1 hS_pos hψ_cont hM₁ hψ_hol
  have hinner_sub : ∀ t ∈ Ioo (0 : ℝ) 1,
      (∫ s in Ioo (0 : ℝ) t, (ψ (S * t) - ψ (S * s)) ^ 2 / |t - s| ^ (2 - 2 * H)) =
        ∫ w in Ioo (0 : ℝ) t, G (t, w) := fun t ht ↦ by
    have h1 : EqOn
        (fun s ↦ (ψ (S * t) - ψ (S * s)) ^ 2 / |t - s| ^ (2 - 2 * H))
        (fun s ↦ (ψ (S * t) - ψ (S * s)) ^ 2 * (t - s) ^ (2 * H - 2))
        (Ioo (0 : ℝ) t) := fun s hs ↦ by
      dsimp only
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [abs_of_pos hts, div_eq_mul_inv, ← Real.rpow_neg hts.le]
      congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioo h1,
      setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le ht.1.le, ← intervalIntegral.integral_of_le ht.1.le]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun w ↦ G (t, w)) t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hcomp
    refine (intervalIntegral.integral_congr fun x _ ↦ ?_).trans hcomp
    dsimp only [G]; rw [sub_sub_cancel]
  have htri_2d : sobolevTriFunctional H ψ (fun t ↦ S * t) = ∫ q in T₁, G q := by
    rw [sobolevTriFunctional_def, setIntegral_congr_fun measurableSet_Ioo hinner_sub,
      ← integral_indicator hT₁_meas]
    change _ = ∫ q : ℝ × ℝ, T₁.indicator G q ∂(volume.prod volume)
    rw [MeasureTheory.integral_prod _ hT₁_int]
    have hslice : ∀ t : ℝ,
        (∫ w : ℝ, T₁.indicator G (t, w)) =
          (Ioo (0 : ℝ) 1).indicator (fun t ↦ ∫ w in Ioo (0 : ℝ) t, G (t, w)) t := fun t ↦ by
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
        have hfun : (fun w : ℝ ↦ T₁.indicator G (t, w)) =
            (Ioo (0 : ℝ) t).indicator (fun w ↦ G (t, w)) := by
          ext w
          by_cases hw : w ∈ Ioo (0 : ℝ) t
          · simp [Set.indicator_of_mem (show (t, w) ∈ T₁ from ⟨ht, hw⟩), Set.indicator_of_mem hw]
          · simp [Set.indicator_of_notMem (show (t, w) ∉ T₁ from fun h ↦ hw h.2),
              Set.indicator_of_notMem hw]
        rw [hfun, integral_indicator measurableSet_Ioo]
      · rw [Set.indicator_of_notMem ht]
        have hfun : (fun w : ℝ ↦ T₁.indicator G (t, w)) = fun _ ↦ 0 := by
          ext w; simp [Set.indicator_of_notMem (show (t, w) ∉ T₁ from fun h ↦ ht h.1)]
        rw [hfun, integral_zero]
    simp_rw [hslice]
    rw [integral_indicator measurableSet_Ioo]
  let I_k : ℕ → Set ℝ := fun k ↦
    Ioo (S⁻¹ * (c_seq k - ε' + k)) (S⁻¹ * (c_seq k + ε' + k))
  let R_k : ℕ → Set (ℝ × ℝ) := fun k ↦ I_k k ×ˢ Ioo (0 : ℝ) (S⁻¹ * ε')
  have hR_meas : ∀ k, MeasurableSet (R_k k) := fun _ ↦ measurableSet_Ioo.prod measurableSet_Ioo
  have hc_bounds : ∀ k, 0 ≤ c_seq k - ε' ∧ c_seq k + ε' ≤ 1 :=
    fun k ↦ Ioo_sub_subset_Icc hε'0 (hc_seq k)
  have hR_sub_T₁ : ∀ k ∈ Finset.Ico (1 : ℕ) (2 ^ N), R_k k ⊆ T₁ := by
    intro k hk ⟨t, w⟩ ⟨ht, hw⟩
    simp only [Finset.mem_Ico] at hk
    obtain ⟨hc_low, hc_high⟩ := hc_bounds k
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hk1_le_S : (k : ℝ) + 1 ≤ S := by
      rw [hS_eq]; exact_mod_cast (hk.2 : k + 1 ≤ 2 ^ N)
    have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht.1
    have ht_lt1 : t < 1 := by
      calc t < S⁻¹ * (c_seq k + ε' + k) := ht.2
        _ ≤ S⁻¹ * (1 + k) := mul_le_mul_of_nonneg_left (by linarith) hS_inv_pos.le
        _ ≤ S⁻¹ * S := mul_le_mul_of_nonneg_left (by linarith) hS_inv_pos.le
        _ = 1 := inv_mul_cancel₀ hS_pos.ne'
    have hw_lt_t : w < t := by
      calc w < S⁻¹ * ε' := hw.2
        _ ≤ S⁻¹ * (c_seq k - ε' + k) :=
            mul_le_mul_of_nonneg_left (by linarith) hS_inv_pos.le
        _ < t := ht.1
    exact ⟨⟨ht_pos, ht_lt1⟩, ⟨hw.1, hw_lt_t⟩⟩
  have hR_disj : (Finset.Ico (1 : ℕ) (2 ^ N) : Set ℕ).PairwiseDisjoint R_k := by
    intro j _ k _ hjk
    refine Set.disjoint_left.mpr fun ⟨t, w⟩ hRj hRk ↦ ?_
    obtain ⟨hj_low, hj_high⟩ := hc_bounds j
    obtain ⟨hk_low, hk_high⟩ := hc_bounds k
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hjk1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      have hle : S⁻¹ * (c_seq j + ε' + j) ≤ S⁻¹ * (c_seq k - ε' + k) :=
        mul_le_mul_of_nonneg_left (by linarith) hS_inv_pos.le
      linarith [hRj.1.2, hRk.1.1]
    · have hkj1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
      have hle : S⁻¹ * (c_seq k + ε' + k) ≤ S⁻¹ * (c_seq j - ε' + j) :=
        mul_le_mul_of_nonneg_left (by linarith) hS_inv_pos.le
      linarith [hRk.1.2, hRj.1.1]
  have hT₁_intOn : IntegrableOn G T₁ := (integrable_indicator_iff hT₁_meas).mp hT₁_int
  have hG_nn_T₁ : 0 ≤ᵐ[volume.restrict T₁] G :=
    ae_restrict_of_forall_mem hT₁_meas fun q hq ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hq.2.1.le _)
  have hmono_union : ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ N), ∫ q in R_k k, G q ≤ ∫ q in T₁, G q := by
    rw [← integral_biUnion_finset (Finset.Ico (1 : ℕ) (2 ^ N)) (fun k _ ↦ hR_meas k)
      hR_disj (fun k hk ↦ hT₁_intOn.mono_set (hR_sub_T₁ k hk))]
    exact setIntegral_mono_set hT₁_intOn hG_nn_T₁
      (Eventually.of_forall (Set.iUnion₂_subset hR_sub_T₁))
  have hsum_R : ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ N), ∫ q in R_k k, G q =
      (2 : ℝ) ^ (-2 * (N : ℝ) * H) *
        ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ N),
          ∫ u in Ioo (0 : ℝ) ε',
            u ^ (2 * H - 2) *
              (∫ v in (c_seq k - ε')..(c_seq k + ε'),
                (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2) := by
    have hR_eval : ∀ k ∈ Finset.Ico (1 : ℕ) (2 ^ N),
        ∫ q in R_k k, G q =
          S ^ (-2 * H) * ∫ u in Ioo (0 : ℝ) ε',
            u ^ (2 * H - 2) *
              (∫ v in (c_seq k - ε')..(c_seq k + ε'),
                (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2) :=
      fun k hk ↦ rectangle_rescaling_eval hS_pos hε'0 (hT₁_intOn.mono_set (hR_sub_T₁ k hk))
    rw [Finset.sum_congr rfl hR_eval, ← Finset.mul_sum]
    congr 1; dsimp only [S]; rw [← Real.rpow_mul two_pos.le]; congr 1; ring
  rw [htri_2d, ← hsum_R]
  exact hmono_union

private lemma jGrowth_term_k_lower {H α M₁ η ρ ε ε' C₂ L_head μ δ₀ A_const B_const c_k : ℝ}
    {M k : ℕ}
    (hα_pos : 0 < α) (hα1 : α < 1) (h2α_1 : 0 < 2 * α + 2 * H - 1)
    (hH_pos : 0 < 2 * H + 1) (h4H_pos : 0 < 4 * H)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₁ : ∀ y : ℝ, |deriv φ y| ≤ M₁)
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 4) (hε'_half : ε' < ε / 2)
    (hε'_eq : ε' = (2 : ℝ) ^ (-((M + 2 : ℕ) : ℝ)))
    (hL_head : L_head = ∑ n ∈ Finset.Ico 1 (M + 2), (2 : ℝ) ^ ((n : ℝ) * (1 - α)) * Real.pi)
    (hC₂ : C₂ = weierstrassLowLipConst α + L_head)
    (hρ : 0 < ρ) (hμ0 : 0 < μ) (hμ_lb : (2 : ℝ) ^ (-α) < μ) (hη : 0 < η)
    (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < ε')
    (hA : A_const = (4 : ℝ) ^ α / 2 * ε' / (2 * α + 2 * H - 1))
    (hB : B_const = 2 * ε' * C₂ ^ 2 / (2 * H + 1))
    (hgap_nonneg : 0 ≤ A_const * δ₀ ^ (2 * α + 2 * H - 1) - B_const * δ₀ ^ (2 * H + 1))
    (hv_lb : ∀ u ∈ Ioo (0 : ℝ) (ε / 2), ∀ v ∈ Ioo (c_k - ε') (c_k + ε'),
      (η / 4) * |ρ * μ * weierstrassPath α (v + (k : ℝ)) -
        ρ * μ * weierstrassPath α (v + (k : ℝ) - u)| ≤
      |φ (ρ * μ * weierstrassPath α (v + (k : ℝ))) -
        φ (ρ * μ * weierstrassPath α (v + (k : ℝ) - u))|)
    (hψ_hol : ∀ a b : ℝ, |a - b| ≤ 1 →
      |φ (ρ * μ * weierstrassPath α a) - φ (ρ * μ * weierstrassPath α b)| ≤
        M₁ * (ρ * μ * (weierstrassLowLipConst α + weierstrassHighHolderConst α)) *
          |a - b| ^ (H + 1 / 2)) :
    (η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) *
        (A_const * δ₀ ^ (2 * α + 2 * H - 1) - B_const * δ₀ ^ (2 * H + 1)) ≤
      ∫ u in Ioo (0 : ℝ) ε', u ^ (2 * H - 2) *
        ∫ v in (c_k - ε')..(c_k + ε'),
          (φ (ρ * μ * weierstrassPath α (v + (k : ℝ))) -
            φ (ρ * μ * weierstrassPath α (v + (k : ℝ) - u))) ^ 2 := by
  set ψ : ℝ → ℝ := fun x ↦ φ (ρ * μ * weierstrassPath α x)
  have hψ_cont : Continuous ψ :=
    hφ.continuous.comp (continuous_const.mul (continuous_weierstrassPath hα_pos hα1))
  set L : ℝ := weierstrassLowLipConst α
  set L' : ℝ := weierstrassHighHolderConst α
  set L_h : ℝ := L + L'
  have hcomp_v : ∀ u ∈ Ioo (0 : ℝ) ε',
      (η * ρ * μ / 4) ^ 2 *
          ∫ v in (c_k - ε')..(c_k + ε'),
            (weierstrassPath α (v + (k : ℝ)) - weierstrassPath α (v + (k : ℝ) - u)) ^ 2 ≤
        ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2 := by
    intro u hu
    have hu_half : u ∈ Ioo (0 : ℝ) (ε / 2) := ⟨hu.1, hu.2.trans hε'_half⟩
    rw [← intervalIntegral.integral_const_mul]
    have h1 : IntervalIntegrable
        (fun v : ℝ ↦ (η * ρ * μ / 4) ^ 2 *
          (weierstrassPath α (v + (k : ℝ)) - weierstrassPath α (v + (k : ℝ) - u)) ^ 2)
        volume (c_k - ε') (c_k + ε') :=
      ((((continuous_weierstrassPath hα_pos hα1).comp
        (continuous_id.add continuous_const)).sub
        ((continuous_weierstrassPath hα_pos hα1).comp
          ((continuous_id.add continuous_const).sub continuous_const))).pow 2
        |>.const_mul _).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun v : ℝ ↦ (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2)
        volume (c_k - ε') (c_k + ε') :=
      (((hψ_cont.comp (continuous_id.add continuous_const)).sub
        (hψ_cont.comp ((continuous_id.add continuous_const).sub continuous_const))).pow 2
        |>.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_mono_on h1.1 h2.1 measurableSet_Ioc fun v hv ↦ ?_
    have hv_ge : (η * ρ * μ / 4) ^ 2 *
        (weierstrassPath α (v + (k : ℝ)) - weierstrassPath α (v + (k : ℝ) - u)) ^ 2 ≤
        (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2 := by
      rcases hv.2.eq_or_lt with rfl | hv_lt
      · have hlim_lhs : Continuous fun x : ℝ ↦
            (η * ρ * μ / 4) ^ 2 *
              (weierstrassPath α (x + (k : ℝ)) - weierstrassPath α (x + (k : ℝ) - u)) ^ 2 :=
          continuous_const.mul
            ((((continuous_weierstrassPath hα_pos hα1).comp
                (continuous_id.add continuous_const)).sub
              ((continuous_weierstrassPath hα_pos hα1).comp
                ((continuous_id.add continuous_const).sub continuous_const))).pow 2)
        have hlim_rhs : Continuous fun x : ℝ ↦ (ψ (x + (k : ℝ)) - ψ (x + (k : ℝ) - u)) ^ 2 :=
          ((hψ_cont.comp (continuous_id.add continuous_const)).sub
            (hψ_cont.comp ((continuous_id.add continuous_const).sub continuous_const))).pow 2
        have hclosure : c_k + ε' ∈ closure (Ioo (c_k - ε') (c_k + ε')) := by
          rw [closure_Ioo (by linarith : c_k - ε' ≠ c_k + ε')]
          exact ⟨by linarith, le_rfl⟩
        refine ContinuousWithinAt.closure_le hclosure hlim_lhs.continuousWithinAt
          hlim_rhs.continuousWithinAt fun x hx ↦ ?_
        have hlb := hv_lb u hu_half x hx
        have hsq := pow_le_pow_left₀ (by positivity) hlb 2
        rw [mul_pow, sq_abs, ← mul_sub, sq_abs, mul_pow] at hsq
        refine le_trans (le_of_eq (by ring)) hsq
      · have hlb := hv_lb u hu_half v ⟨hv.1, hv_lt⟩
        have hsq := pow_le_pow_left₀ (by positivity) hlb 2
        rw [mul_pow, sq_abs, ← mul_sub, sq_abs, mul_pow] at hsq
        refine le_trans (le_of_eq (by ring)) hsq
    exact hv_ge
  have hsplit_v : ∀ u ∈ Ioo (0 : ℝ) ε',
      (4 : ℝ) ^ α / 2 * ε' * u ^ (2 * α) - 2 * ε' * C₂ ^ 2 * u ^ 2 ≤
        ∫ v in (c_k - ε')..(c_k + ε'),
          (weierstrassPath α (v + (k : ℝ)) - weierstrassPath α (v + (k : ℝ) - u)) ^ 2 := by
    intro u hu
    set head : ℝ → ℝ := fun v ↦
      (weierstrassLow α (v + (k : ℝ)) - weierstrassLow α (v + (k : ℝ) - u)) +
        (weierstrassHighHead α (M + 2) v - weierstrassHighHead α (M + 2) (v - u))
    set tail : ℝ → ℝ := fun v ↦
      weierstrassHighTail α (M + 2) v - weierstrassHighTail α (M + 2) (v - u)
    have hdecomp : ∀ v : ℝ,
        weierstrassPath α (v + (k : ℝ)) - weierstrassPath α (v + (k : ℝ) - u) =
          tail v + head v := fun v ↦ by
      have hg1 := weierstrassHigh_eq_head_add_tail hα_pos (M := M + 2) (by omega) v
      have hg2 := weierstrassHigh_eq_head_add_tail hα_pos (M := M + 2) (by omega) (v - u)
      have hp1 : weierstrassHigh α (v + (k : ℝ)) = weierstrassHigh α v :=
        weierstrassHigh_add_nat α v k
      have hp2 : weierstrassHigh α (v + (k : ℝ) - u) = weierstrassHigh α (v - u) := by
        rw [show v + (k : ℝ) - u = (v - u) + (k : ℝ) by ring, weierstrassHigh_add_nat]
      rw [weierstrassPath_def, weierstrassPath_def, hp1, hp2, hg1, hg2]
      dsimp only [tail, head]; ring
    have hhead_bound : ∀ v : ℝ, |head v| ≤ C₂ * u := fun v ↦ by
      have h1 := weierstrassLow_lipschitz_bound hα1 (v + (k : ℝ) - u) (v + (k : ℝ))
      have hd1 : |v + (k : ℝ) - (v + (k : ℝ) - u)| = u := by
        rw [show v + (k : ℝ) - (v + (k : ℝ) - u) = u by ring, abs_of_pos hu.1]
      rw [hd1] at h1
      have h2 := weierstrassHighHead_lipschitz_bound α (M + 2) (v - u) v
      have hd2 : |v - (v - u)| = u := by
        rw [show v - (v - u) = u by ring, abs_of_pos hu.1]
      rw [hd2] at h2
      have h2' : |weierstrassHighHead α (M + 2) v - weierstrassHighHead α (M + 2) (v - u)| ≤
          L_head * u := h2.trans_eq (by rw [hL_head])
      calc |head v| ≤ |weierstrassLow α (v + (k : ℝ)) - weierstrassLow α (v + (k : ℝ) - u)| +
            |weierstrassHighHead α (M + 2) v - weierstrassHighHead α (M + 2) (v - u)| :=
              abs_add_le _ _
        _ ≤ L * u + L_head * u := add_le_add h1 h2'
        _ = C₂ * u := by rw [hC₂]; ring
    have hpt_ineq : ∀ v : ℝ, (tail v) ^ 2 / 2 - C₂ ^ 2 * u ^ 2 ≤
        (weierstrassPath α (v + (k : ℝ)) - weierstrassPath α (v + (k : ℝ) - u)) ^ 2 := fun v ↦ by
      rw [hdecomp v]
      have hsq : (head v) ^ 2 ≤ (C₂ * u) ^ 2 := by
        rw [← sq_abs (head v)]; exact pow_le_pow_left₀ (abs_nonneg _) (hhead_bound v) 2
      have hbin : (tail v) ^ 2 / 2 - (head v) ^ 2 ≤ (tail v + head v) ^ 2 := by
        nlinarith [sq_nonneg (tail v + 2 * head v)]
      nlinarith
    have hcont_tail_fn : Continuous (weierstrassHighTail α (M + 2)) := by
      have hfun : weierstrassHighTail α (M + 2) = fun t ↦
          weierstrassHigh α t - weierstrassHighHead α (M + 2) t := funext fun t ↦ by
        linarith [weierstrassHigh_eq_head_add_tail hα_pos (M := M + 2) (by omega) t]
      rw [hfun]
      refine (continuous_weierstrassHigh hα_pos hα1).sub ?_
      rw [show weierstrassHighHead α (M + 2) = fun t : ℝ ↦ ∑ n ∈ Finset.Ico 1 (M + 2),
          (2 : ℝ) ^ (-((n : ℝ) * α)) * Real.sin ((2 : ℝ) ^ (n : ℝ) * Real.pi * t) from
        funext (weierstrassHighHead_def α (M + 2))]
      classical
      exact Finset.induction_on (Finset.Ico 1 (M + 2))
        (by simp only [Finset.sum_empty]; exact continuous_const)
        fun a s ha ih ↦ by
          simp only [Finset.sum_insert ha]
          exact (continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul continuous_id))).add ih
    have htail_cont : Continuous tail :=
      hcont_tail_fn.sub (hcont_tail_fn.comp (continuous_id.sub continuous_const))
    have hfull_cont : Continuous fun v : ℝ ↦
        (weierstrassPath α (v + (k : ℝ)) - weierstrassPath α (v + (k : ℝ) - u)) ^ 2 :=
      (((continuous_weierstrassPath hα_pos hα1).comp (continuous_id.add continuous_const)).sub
        ((continuous_weierstrassPath hα_pos hα1).comp
          ((continuous_id.add continuous_const).sub continuous_const))).pow 2
    have hlow_int : IntervalIntegrable (fun v : ℝ ↦ (tail v) ^ 2 / 2 - C₂ ^ 2 * u ^ 2)
        volume (c_k - ε') (c_k + ε') :=
      ((htail_cont.pow 2).div_const 2 |>.sub continuous_const).intervalIntegrable _ _
    have hfull_int : IntervalIntegrable (fun v : ℝ ↦
        (weierstrassPath α (v + (k : ℝ)) - weierstrassPath α (v + (k : ℝ) - u)) ^ 2)
        volume (c_k - ε') (c_k + ε') := hfull_cont.intervalIntegrable (c_k - ε') (c_k + ε')
    have hmono := intervalIntegral.integral_mono (by linarith) hlow_int hfull_int hpt_ineq
    have htail_int : IntervalIntegrable (fun v : ℝ ↦ (tail v) ^ 2)
        volume (c_k - ε') (c_k + ε') := (htail_cont.pow 2).intervalIntegrable (c_k - ε') (c_k + ε')
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ C₂ ^ 2 * u ^ 2)
        volume (c_k - ε') (c_k + ε') := continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (htail_int.div_const 2) hconst_int,
      intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : c_k + ε' - (c_k - ε') = 2 * ε' := by ring
    rw [hlen] at hmono
    have hu_lt_M2 : u < (2 : ℝ) ^ (-((M + 2 : ℕ) : ℝ)) := hε'_eq ▸ hu.2
    have htail_lb := weierstrassHighTail_l2_lower_bound hα_pos hα1 (M + 2) c_k hu.1 hu_lt_M2
    rw [← hε'_eq] at htail_lb
    have h12 : (4 : ℝ) ^ α * ε' * u ^ (2 * α) / 2 ≤
        (∫ v in (c_k - ε')..(c_k + ε'), (tail v) ^ 2) / 2 :=
      div_le_div_of_nonneg_right htail_lb (by norm_num)
    linarith
  have hu_integrable : IntegrableOn
      (fun u : ℝ ↦ u ^ (2 * H - 2) *
        ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2)
      (Ioo (0 : ℝ) ε') := by
    set C_hol := M₁ * (ρ * μ * L_h)
    have hM₁_nn : 0 ≤ M₁ := (abs_nonneg (deriv φ 0)).trans (hM₁ 0)
    have hL_h_nn : 0 ≤ L_h := add_nonneg (weierstrassLowLipConst_pos hα1).le
      (weierstrassHighHolderConst_pos hα_pos hα1).le
    have hC_hol_nn : 0 ≤ C_hol := mul_nonneg hM₁_nn (mul_nonneg (mul_nonneg hρ.le hμ0.le) hL_h_nn)
    have hdom : IntegrableOn
        (fun u : ℝ ↦ (2 * ε' * C_hol ^ 2) * u ^ (4 * H - 1)) (Ioo (0 : ℝ) ε') :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hε'0).mpr (by linarith)).const_mul _
    have hcont_u : ContinuousOn
        (fun u : ℝ ↦ u ^ (2 * H - 2) *
          ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2)
        (Ioo (0 : ℝ) ε') := by
      have h1 : ContinuousOn (fun u : ℝ ↦ u ^ (2 * H - 2)) (Ioo (0 : ℝ) ε') :=
        continuousOn_id.rpow_const fun u hu ↦ Or.inl hu.1.ne'
      have h2 : ContinuousOn
          (fun u : ℝ ↦ ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2)
          (Ioo (0 : ℝ) ε') := by
        refine Continuous.continuousOn ?_
        have hjoint : Continuous fun p : ℝ × ℝ ↦ (ψ (p.2 + k) - ψ (p.2 + k - p.1)) ^ 2 :=
          ((hψ_cont.comp (continuous_snd.add continuous_const)).sub
            (hψ_cont.comp ((continuous_snd.add continuous_const).sub continuous_fst))).pow 2
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hjoint (c_k - ε') (c_k + ε')
      exact h1.mul h2
    refine hdom.mono' (hcont_u.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hpt : ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2 ≤
        (2 * ε' * C_hol ^ 2) * u ^ (2 * H + 1) := by
      have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ C_hol ^ 2 * u ^ (2 * H + 1))
          volume (c_k - ε') (c_k + ε') := continuous_const.intervalIntegrable _ _
      have hsub_cont : IntervalIntegrable
          (fun v : ℝ ↦ (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2)
          volume (c_k - ε') (c_k + ε') :=
        (((hψ_cont.comp (continuous_id.add continuous_const)).sub
          (hψ_cont.comp ((continuous_id.add continuous_const).sub continuous_const))).pow 2
          |>.intervalIntegrable (c_k - ε') (c_k + ε'))
      have hm := intervalIntegral.integral_mono (by linarith) hsub_cont hconst_int fun v ↦ by
        have hu1 : |v + (k : ℝ) - (v + (k : ℝ) - u)| ≤ 1 := by
          rw [show v + (k : ℝ) - (v + (k : ℝ) - u) = u by ring, abs_of_pos hu.1]
          linarith [hu.2, hε'1]
        have hhol := hψ_hol (v + k) (v + k - u) hu1
        rw [show v + (k : ℝ) - (v + (k : ℝ) - u) = u by ring, abs_of_pos hu.1] at hhol
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hhol 2
        rw [sq_abs, mul_pow, ← Real.rpow_natCast (u ^ (H + 1 / 2)) 2,
          ← Real.rpow_mul hu.1.le] at hsq
        refine hsq.trans_eq ?_
        congr 2; push_cast; ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      refine hm.trans_eq ?_
      have hlen : c_k + ε' - (c_k - ε') = 2 * ε' := by ring
      rw [hlen]; ring
    have hnn : 0 ≤ u ^ (2 * H - 2) *
        ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2 := by
      refine mul_nonneg (Real.rpow_nonneg hu.1.le _) ?_
      exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hnn]
    calc u ^ (2 * H - 2) *
          ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2
        ≤ u ^ (2 * H - 2) * ((2 * ε' * C_hol ^ 2) * u ^ (2 * H + 1)) :=
            mul_le_mul_of_nonneg_left hpt (Real.rpow_nonneg hu.1.le _)
      _ = (2 * ε' * C_hol ^ 2) * (u ^ (2 * H - 2) * u ^ (2 * H + 1)) := by ring
      _ = (2 * ε' * C_hol ^ 2) * u ^ (4 * H - 1) := by
            rw [← Real.rpow_add hu.1]; congr 2; ring
  have hsub_δ₀ : Ioo (0 : ℝ) δ₀ ⊆ Ioo (0 : ℝ) ε' := fun u hu ↦ ⟨hu.1, hu.2.trans hδ₀_lt⟩
  have hmono_δ₀ :
      ∫ u in Ioo (0 : ℝ) δ₀, u ^ (2 * H - 2) *
        (∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2) ≤
      ∫ u in Ioo (0 : ℝ) ε', u ^ (2 * H - 2) *
        (∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2) :=
    setIntegral_mono_set hu_integrable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
        mul_nonneg (Real.rpow_nonneg hu.1.le _)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _))
      (Eventually.of_forall hsub_δ₀)
  have hl1_int : IntegrableOn
      (fun u : ℝ ↦ (4 : ℝ) ^ α / 2 * ε' * u ^ (2 * α + 2 * H - 2)) (Ioo (0 : ℝ) δ₀) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ₀_pos).mpr (by linarith)).const_mul _
  have hl2_int : IntegrableOn
      (fun u : ℝ ↦ 2 * ε' * C₂ ^ 2 * u ^ (2 * H)) (Ioo (0 : ℝ) δ₀) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ₀_pos).mpr (by linarith)).const_mul _
  have hcomb_lb :
      (η * ρ * μ / 4) ^ 2 *
        ∫ u in Ioo (0 : ℝ) δ₀,
          ((4 : ℝ) ^ α / 2 * ε' * u ^ (2 * α + 2 * H - 2) -
            2 * ε' * C₂ ^ 2 * u ^ (2 * H)) ≤
      ∫ u in Ioo (0 : ℝ) δ₀, u ^ (2 * H - 2) *
        (∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hl1_int.sub hl2_int).const_mul _) (hu_integrable.mono_set hsub_δ₀)
      measurableSet_Ioo fun u hu ↦ ?_
    have hu_ε' := hsub_δ₀ hu
    have h1 := hsplit_v u hu_ε'
    have h2 := hcomp_v u hu_ε'
    have hu_pow_nn : 0 ≤ u ^ (2 * H - 2) := Real.rpow_nonneg hu.1.le _
    have hterm1 : u ^ (2 * H - 2) * ((4 : ℝ) ^ α / 2 * ε' * u ^ (2 * α)) =
        (4 : ℝ) ^ α / 2 * ε' * u ^ (2 * α + 2 * H - 2) := by
      calc u ^ (2 * H - 2) * ((4 : ℝ) ^ α / 2 * ε' * u ^ (2 * α))
          = (4 : ℝ) ^ α / 2 * ε' * (u ^ (2 * α) * u ^ (2 * H - 2)) := by ring
        _ = (4 : ℝ) ^ α / 2 * ε' * u ^ (2 * α + (2 * H - 2)) := by rw [← Real.rpow_add hu.1]
        _ = _ := by congr 2; ring
    have hterm2 : u ^ (2 * H - 2) * (2 * ε' * C₂ ^ 2 * u ^ 2) =
        2 * ε' * C₂ ^ 2 * u ^ (2 * H) := by
      calc u ^ (2 * H - 2) * (2 * ε' * C₂ ^ 2 * u ^ 2)
          = 2 * ε' * C₂ ^ 2 * (u ^ (2 : ℝ) * u ^ (2 * H - 2)) := by
              rw [Real.rpow_two]; ring
        _ = 2 * ε' * C₂ ^ 2 * u ^ (2 + (2 * H - 2)) := by rw [← Real.rpow_add hu.1]
        _ = _ := by congr 2; ring
    have h3 : u ^ (2 * H - 2) *
          ((4 : ℝ) ^ α / 2 * ε' * u ^ (2 * α) - 2 * ε' * C₂ ^ 2 * u ^ 2) ≤
        u ^ (2 * H - 2) *
          ∫ v in (c_k - ε')..(c_k + ε'),
            (weierstrassPath α (v + (k : ℝ)) - weierstrassPath α (v + (k : ℝ) - u)) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 hu_pow_nn
    have h4 : (η * ρ * μ / 4) ^ 2 *
          (u ^ (2 * H - 2) *
            ∫ v in (c_k - ε')..(c_k + ε'),
              (weierstrassPath α (v + (k : ℝ)) - weierstrassPath α (v + (k : ℝ) - u)) ^ 2) ≤
        u ^ (2 * H - 2) *
          ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2 := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h2 hu_pow_nn
    calc (η * ρ * μ / 4) ^ 2 *
          ((4 : ℝ) ^ α / 2 * ε' * u ^ (2 * α + 2 * H - 2) - 2 * ε' * C₂ ^ 2 * u ^ (2 * H))
        = (η * ρ * μ / 4) ^ 2 *
            (u ^ (2 * H - 2) *
              ((4 : ℝ) ^ α / 2 * ε' * u ^ (2 * α) - 2 * ε' * C₂ ^ 2 * u ^ 2)) := by
              rw [mul_sub (u ^ (2 * H - 2)), hterm1, hterm2]
      _ ≤ u ^ (2 * H - 2) *
            ∫ v in (c_k - ε')..(c_k + ε'), (ψ (v + (k : ℝ)) - ψ (v + (k : ℝ) - u)) ^ 2 :=
            le_trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) h4
  have heval_δ₀ :
      ∫ u in Ioo (0 : ℝ) δ₀,
        ((4 : ℝ) ^ α / 2 * ε' * u ^ (2 * α + 2 * H - 2) - 2 * ε' * C₂ ^ 2 * u ^ (2 * H)) =
        A_const * δ₀ ^ (2 * α + 2 * H - 1) - B_const * δ₀ ^ (2 * H + 1) := by
    rw [integral_sub hl1_int hl2_int, integral_const_mul, integral_const_mul]
    have hi1 : ∫ u in Ioo (0 : ℝ) δ₀, u ^ (2 * α + 2 * H - 2) =
        δ₀ ^ (2 * α + 2 * H - 1) / (2 * α + 2 * H - 1) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hδ₀_pos.le,
        integral_rpow (Or.inl (by linarith)),
        show 2 * α + 2 * H - 2 + 1 = 2 * α + 2 * H - 1 by ring,
        Real.zero_rpow h2α_1.ne', sub_zero]
    have hi2 : ∫ u in Ioo (0 : ℝ) δ₀, u ^ (2 * H) = δ₀ ^ (2 * H + 1) / (2 * H + 1) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hδ₀_pos.le,
        integral_rpow (Or.inl (by linarith)), Real.zero_rpow hH_pos.ne', sub_zero]
    rw [hi1, hi2, hA, hB]; ring
  have hμ_sq_lb : η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16 ≤ (η * ρ * μ / 4) ^ 2 := by
    have hμ_sq : (2 : ℝ) ^ (-2 * α) ≤ μ ^ 2 := by
      have hsq := pow_le_pow_left₀ (two_rpow_pos''' _).le hμ_lb.le 2
      refine le_trans (le_of_eq ?_) hsq
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) 2, ← Real.rpow_mul two_pos.le]
      congr 1; push_cast; ring
    calc η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16
        = (η * ρ / 4) ^ 2 * (2 : ℝ) ^ (-2 * α) := by ring
      _ ≤ (η * ρ / 4) ^ 2 * μ ^ 2 := mul_le_mul_of_nonneg_left hμ_sq (sq_nonneg _)
      _ = (η * ρ * μ / 4) ^ 2 := by ring
  have hprod_lb : (η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) *
      (A_const * δ₀ ^ (2 * α + 2 * H - 1) - B_const * δ₀ ^ (2 * H + 1)) ≤
      (η * ρ * μ / 4) ^ 2 *
        (A_const * δ₀ ^ (2 * α + 2 * H - 1) - B_const * δ₀ ^ (2 * H + 1)) :=
    mul_le_mul_of_nonneg_right hμ_sq_lb hgap_nonneg
  rw [heval_δ₀] at hcomb_lb
  exact hprod_lb.trans (hcomb_lb.trans hmono_δ₀)


/-- **Lemma `lem:JGrowth`**: let `H ∈ (1/4, 1/2)`, `α ∈ (H + 1/2, 1)`, and let `φ : ℝ → ℝ` be
`C²` with bounded first and second derivatives satisfying the non-degeneracy condition
`\label{eq:NonDegPhi}`: `∀ x : ℝ, ∃ y ∈ [x, x + r], η ≤ |φ'(y)|`.
Set `ρ := 2^α r / weierstrassOscInf α`. Then there exists `C > 0` such that for all `lam > 1`,
$$J(lam \cdot ρ \cdot h_\alpha) \ge C \, lam^{(1 - 2H) / α}.$$ -/
theorem sobolevTriFunctional_weierstrass_growth {H α M₁ M₂ r η : ℝ}
    (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    (hα0 : H + 1 / 2 < α) (hα1 : α < 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₁ : ∀ y : ℝ, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y : ℝ, |deriv (deriv φ) y| ≤ M₂)
    (hr : 0 < r) (hη : 0 < η)
    (hnondeg : ∀ x : ℝ, ∃ y ∈ Icc x (x + r), η ≤ |deriv φ y|) :
    let ρ : ℝ := (2 : ℝ) ^ α * r / weierstrassOscInf α
    ∃ C > 0, ∀ lam : ℝ, 1 < lam →
      C * lam ^ ((1 - 2 * H) / α) ≤
        sobolevTriFunctional H φ (fun t ↦ lam * ρ * weierstrassPath α t) := by
  intro ρ
  have hH_pos : 0 < H := by linarith
  have hα_pos : 0 < α := by linarith
  have h2α_1 : 0 < 2 * α + 2 * H - 1 := by linarith
  have h2H1 : 0 < 2 * H + 1 := by linarith
  have h4H : 0 < 4 * H := by linarith
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg (deriv φ 0)).trans (hM₁ 0)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg (deriv (deriv φ) 0)).trans (hM₂ 0)
  have hosc_pos : 0 < weierstrassOscInf α := weierstrassPath_oscillation_pos hα_pos hα1
  have hρ_pos : 0 < ρ := by positivity
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hlip_φ : ∀ a b : ℝ, |φ a - φ b| ≤ M₁ * |a - b| := fun a b ↦ by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun x _ ↦ hd1.differentiableAt) (fun x _ ↦ by simpa [Real.norm_eq_abs] using hM₁ x)
      convex_univ (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using h
  set L : ℝ := weierstrassLowLipConst α
  set L' : ℝ := weierstrassHighHolderConst α
  have hL_pos : 0 < L := weierstrassLowLipConst_pos hα1
  have hL'_pos : 0 < L' := weierstrassHighHolderConst_pos hα_pos hα1
  set target_eps : ℝ := η / (4 * (M₂ + 1) * ρ)
  have htarget_pos : 0 < target_eps := by positivity
  obtain ⟨M, hM_eps, _⟩ : ∃ M : ℕ,
      L * (2 : ℝ) ^ (-(M : ℝ)) + L' * ((2 : ℝ) ^ (-(M : ℝ))) ^ α < target_eps ∧ 2 ≤ M := by
    have ht0 : Tendsto (fun m : ℕ ↦ L * (2 : ℝ) ^ (-(m : ℝ)) + L' * ((2 : ℝ) ^ (-(m : ℝ))) ^ α)
        atTop (𝓝 0) := by
      have h2m : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℝ))) atTop (𝓝 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
        refine h.congr fun m ↦ ?_
        rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
      have h1 := tendsto_const_nhds.mul h2m (a := L)
      have h2 := tendsto_const_nhds.mul (h2m.rpow_const (Or.inr hα_pos.le)) (a := L')
      simpa [Real.zero_rpow hα_pos.ne'] using h1.add h2
    exact (ht0.eventually (gt_mem_nhds htarget_pos) |>.and (eventually_ge_atTop 2)).exists
  set ε : ℝ := (2 : ℝ) ^ (-(M : ℝ))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos two_pos _
  set ε' : ℝ := ε / 4
  have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
  have hε'_eq : ε' = (2 : ℝ) ^ (-((M + 2 : ℕ) : ℝ)) := by
    dsimp only [ε', ε]
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, div_eq_mul_inv,
      ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  have hε'_le : ε' ≤ 1 / 4 := by
    rw [hε'_eq]
    have hpow : (2 : ℝ) ^ (-((M + 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-2 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have : (2 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ M + 2)
      linarith
    have h14 : (2 : ℝ) ^ (-2 : ℝ) = (1 / 4 : ℝ) := by norm_num
    exact hpow.trans_eq h14
  have hε'_lt_half : ε' < ε / 2 := by dsimp only [ε']; linarith
  set L_head : ℝ := ∑ n ∈ Finset.Ico 1 (M + 2), (2 : ℝ) ^ ((n : ℝ) * (1 - α)) * Real.pi
  set C₂ : ℝ := L + L_head
  have hC₂_nn : 0 ≤ C₂ := by
    have h1 : 0 ≤ L := hL_pos.le
    have h2 : 0 ≤ L_head := Finset.sum_nonneg fun n _ ↦ by positivity
    positivity
  set A_const : ℝ := (4 : ℝ) ^ α / 2 * ε' / (2 * α + 2 * H - 1)
  set B_const : ℝ := 2 * ε' * C₂ ^ 2 / (2 * H + 1)
  have hA_pos : 0 < A_const := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hδ₀_gap⟩ :
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < ε' ∧
        A_const * δ₀ ^ (2 * α + 2 * H - 1) / 2 ≤
          A_const * δ₀ ^ (2 * α + 2 * H - 1) - B_const * δ₀ ^ (2 * H + 1) := by
    have hexp_pos : 0 < 2 - 2 * α := by linarith
    rcases (by positivity : 0 ≤ B_const).eq_or_lt with hB0 | hB_pos
    · refine ⟨ε' / 2, by positivity, by linarith, ?_⟩
      rw [← hB0, zero_mul, sub_zero]
      have : 0 ≤ A_const * (ε' / 2) ^ (2 * α + 2 * H - 1) := by positivity
      linarith
    · have hbase : 0 < (A_const / (2 * B_const)) ^ (1 / (2 - 2 * α)) := by positivity
      set δ₀ : ℝ := min (ε' / 2) ((A_const / (2 * B_const)) ^ (1 / (2 - 2 * α)))
      have hδ₀_p : 0 < δ₀ := lt_min (by positivity) hbase
      have hδ₀_l : δ₀ < ε' := (min_le_left _ _).trans_lt (by linarith)
      have hratio : B_const * δ₀ ^ (2 - 2 * α) ≤ A_const / 2 := by
        have h1 : δ₀ ≤ (A_const / (2 * B_const)) ^ (1 / (2 - 2 * α)) := min_le_right _ _
        have h2 : δ₀ ^ (2 - 2 * α) ≤
            ((A_const / (2 * B_const)) ^ (1 / (2 - 2 * α))) ^ (2 - 2 * α) :=
          Real.rpow_le_rpow hδ₀_p.le h1 hexp_pos.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h2
        calc B_const * δ₀ ^ (2 - 2 * α)
            ≤ B_const * (A_const / (2 * B_const)) :=
              mul_le_mul_of_nonneg_left h2 hB_pos.le
          _ = A_const / 2 := by field_simp [hB_pos.ne']
      have hpow_mul : δ₀ ^ (2 * H + 1) = δ₀ ^ (2 * α + 2 * H - 1) * δ₀ ^ (2 - 2 * α) := by
        rw [← Real.rpow_add hδ₀_p]; congr 1; ring
      have hB_le : B_const * δ₀ ^ (2 * H + 1) ≤ A_const * δ₀ ^ (2 * α + 2 * H - 1) / 2 := by
        rw [hpow_mul, ← mul_assoc, mul_comm B_const (δ₀ ^ (2 * α + 2 * H - 1)), mul_assoc]
        calc δ₀ ^ (2 * α + 2 * H - 1) * (B_const * δ₀ ^ (2 - 2 * α))
            ≤ δ₀ ^ (2 * α + 2 * H - 1) * (A_const / 2) :=
              mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hδ₀_p.le _)
          _ = A_const * δ₀ ^ (2 * α + 2 * H - 1) / 2 := by ring
      exact ⟨δ₀, hδ₀_p, hδ₀_l, by linarith⟩
  set C₃ : ℝ := A_const * δ₀ ^ (2 * α + 2 * H - 1) / 2
  have hC₃_pos : 0 < C₃ := by
    have : 0 < δ₀ ^ (2 * α + 2 * H - 1) := Real.rpow_pos_of_pos hδ₀_pos _
    positivity
  have hgap_nn : 0 ≤ A_const * δ₀ ^ (2 * α + 2 * H - 1) - B_const * δ₀ ^ (2 * H + 1) :=
    hC₃_pos.le.trans hδ₀_gap
  have h12H : 0 < 1 - 2 * H := by linarith
  have hgeom_fac_pos : 0 < 1 - (2 : ℝ) ^ (-(1 - 2 * H)) := by
    have hlt1 : (2 : ℝ) ^ (-(1 - 2 * H)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    linarith
  set C : ℝ := (η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) * C₃ *
      (1 - (2 : ℝ) ^ (-(1 - 2 * H))) * (2 : ℝ) ^ (-(1 - 2 * H))
  refine ⟨C, by positivity, fun lam hlam ↦ ?_⟩
  have hlog_pos : 0 < Real.logb 2 lam / α :=
    div_pos (Real.logb_pos one_lt_two hlam) hα_pos
  set N : ℕ := Nat.ceil (Real.logb 2 lam / α)
  have hN_ge1 : 1 ≤ N := Nat.ceil_pos.mpr hlog_pos
  have hN_upper : Real.logb 2 lam / α ≤ (N : ℝ) := Nat.le_ceil _
  have hN_lower : (N : ℝ) - 1 < Real.logb 2 lam / α := by
    have hlt := Nat.ceil_lt_add_one hlog_pos.le
    linarith
  have hlam_le_2N : lam ≤ (2 : ℝ) ^ ((N : ℝ) * α) := by
    have h1 : Real.logb 2 lam ≤ (N : ℝ) * α := (div_le_iff₀ hα_pos).mp hN_upper
    calc lam = (2 : ℝ) ^ Real.logb 2 lam :=
          (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
      _ ≤ (2 : ℝ) ^ ((N : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le one_le_two h1
  have h2N1_lt_lam : (2 : ℝ) ^ (((N : ℝ) - 1) * α) < lam := by
    have h1 : ((N : ℝ) - 1) * α < Real.logb 2 lam := (lt_div_iff₀ hα_pos).mp hN_lower
    calc (2 : ℝ) ^ (((N : ℝ) - 1) * α)
        < (2 : ℝ) ^ Real.logb 2 lam := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1
      _ = lam := Real.rpow_logb two_pos (by norm_num) (by linarith)
  set μ : ℝ := (2 : ℝ) ^ (-((N : ℝ) * α)) * lam
  have hμ_gt : (2 : ℝ) ^ (-α) < μ := by
    dsimp only [μ]
    have h1 : (2 : ℝ) ^ (-((N : ℝ) * α)) * (2 : ℝ) ^ (((N : ℝ) - 1) * α) <
        (2 : ℝ) ^ (-((N : ℝ) * α)) * lam :=
      mul_lt_mul_of_pos_left h2N1_lt_lam (two_rpow_pos''' _)
    have hexp : (2 : ℝ) ^ (-((N : ℝ) * α)) * (2 : ℝ) ^ (((N : ℝ) - 1) * α) =
        (2 : ℝ) ^ (-α) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    linarith
  have hμ_le : μ ≤ 1 := by
    dsimp only [μ]
    have h1 : (2 : ℝ) ^ (-((N : ℝ) * α)) * lam ≤
        (2 : ℝ) ^ (-((N : ℝ) * α)) * (2 : ℝ) ^ ((N : ℝ) * α) :=
      mul_le_mul_of_nonneg_left hlam_le_2N (two_rpow_pos''' _).le
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero] at h1
    exact h1
  have hμ_pos : 0 < μ := lt_trans (two_rpow_pos''' _) hμ_gt
  set ψ : ℝ → ℝ := fun x ↦ φ (ρ * μ * weierstrassPath α x)
  have hψ_cont : Continuous ψ :=
    hφ.continuous.comp (continuous_const.mul (continuous_weierstrassPath hα_pos hα1))
  set L_h : ℝ := L + L'
  have hL_h_nn : 0 ≤ L_h := by positivity
  have hψ_hol : ∀ a b : ℝ, |a - b| ≤ 1 →
      |ψ a - ψ b| ≤ M₁ * (ρ * μ * L_h) * |a - b| ^ (H + 1 / 2) := fun a b hab ↦ by
    have hinc := weierstrassPath_increment_bound hα_pos hα1 b a
    have hd_pow_α : |a - b| ≤ |a - b| ^ α := by
      rcases (abs_nonneg (a - b)).eq_or_lt with heq | hpos
      · rw [← heq, Real.zero_rpow hα_pos.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hab hα1.le
    have hd_pow_H : |a - b| ^ α ≤ |a - b| ^ (H + 1 / 2) := by
      rcases (abs_nonneg (a - b)).eq_or_lt with heq | hpos
      · rw [← heq, Real.zero_rpow hα_pos.ne', Real.zero_rpow (by linarith)]
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hab hα0.le
    have hwh : |weierstrassPath α a - weierstrassPath α b| ≤ L_h * |a - b| ^ α := by
      calc |weierstrassPath α a - weierstrassPath α b|
          ≤ L * |a - b| + L' * |a - b| ^ α := hinc
        _ ≤ L * |a - b| ^ α + L' * |a - b| ^ α :=
              add_le_add (mul_le_mul_of_nonneg_left hd_pow_α hL_pos.le) le_rfl
        _ = L_h * |a - b| ^ α := by dsimp only [L_h]; ring
    calc |φ (ρ * μ * weierstrassPath α a) - φ (ρ * μ * weierstrassPath α b)|
        ≤ M₁ * |ρ * μ * weierstrassPath α a - ρ * μ * weierstrassPath α b| := hlip_φ _ _
      _ = M₁ * (ρ * μ * |weierstrassPath α a - weierstrassPath α b|) := by
            rw [← mul_sub, abs_mul, abs_of_pos (mul_pos hρ_pos hμ_pos)]
      _ ≤ M₁ * (ρ * μ * (L_h * |a - b| ^ α)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hwh (mul_pos hρ_pos hμ_pos).le) hM₁_nn
      _ ≤ M₁ * (ρ * μ * (L_h * |a - b| ^ (H + 1 / 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hd_pow_H hL_h_nn)
                (mul_pos hρ_pos hμ_pos).le) hM₁_nn
      _ = M₁ * (ρ * μ * L_h) * |a - b| ^ (H + 1 / 2) := by ring
  have hcomp_exists : ∀ k : ℕ, ∃ v_k ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Ioo (0 : ℝ) (ε / 2), ∀ v ∈ Ioo (v_k - ε / 2) (v_k + ε / 2),
        (η / 4) * |ρ * μ * weierstrassPath α (v + k) - ρ * μ * weierstrassPath α (v + k - u)| ≤
          |ψ (v + k) - ψ (v + k - u)| :=
    fun k ↦ composition_lower_bound hα_pos hα1 hM₂_nn hφ hM₂ hr hη hnondeg hε_pos hM_eps k
      hμ_gt hμ_le
  choose v_seq hv_mem hv_lb using hcomp_exists
  let c_seq : ℕ → ℝ := fun k ↦ if v_seq k ≤ 1 / 2 then v_seq k + ε' else v_seq k - ε'
  have hc_sub_comp : ∀ k, Ioo (c_seq k - ε') (c_seq k + ε') ⊆
      Ioo (v_seq k - ε / 2) (v_seq k + ε / 2) := fun k x hx ↦ by
    have hε4 : 4 * ε' = ε := by dsimp only [ε']; ring
    dsimp only [c_seq] at hx
    split_ifs at hx <;> constructor <;> linarith [hx.1, hx.2, hε4]
  have hc_sub_01 : ∀ k, Ioo (c_seq k - ε') (c_seq k + ε') ⊆ Ioo (0 : ℝ) 1 := fun k x hx ↦ by
    have hv := hv_mem k
    dsimp only [c_seq] at hx
    split_ifs at hx with h
    · constructor <;> linarith [hx.1, hx.2, hv.1, h, hε'_pos, hε'_le]
    · push Not at h
      constructor <;> linarith [hx.1, hx.2, hv.2, h, hε'_pos, hε'_le]
  have hpath_scale : (fun t : ℝ ↦ lam * ρ * weierstrassPath α t) =
      fun t : ℝ ↦ ρ * μ * weierstrassPath α ((2 : ℝ) ^ (N : ℝ) * t) := by
    ext t
    have hsc := weierstrassPath_scale hα_pos hα1 (N : ℤ) t
    rw [Int.cast_natCast] at hsc
    rw [hsc]
    dsimp only [μ]
    have hinv : (2 : ℝ) ^ ((N : ℝ) * α) * (2 : ℝ) ^ (-((N : ℝ) * α)) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    calc lam * ρ * weierstrassPath α t
        = ρ * (lam * ((2 : ℝ) ^ ((N : ℝ) * α) * (2 : ℝ) ^ (-((N : ℝ) * α)))) *
            weierstrassPath α t := by rw [hinv, mul_one]; ring
      _ = ρ * ((2 : ℝ) ^ (-((N : ℝ) * α)) * lam) *
            ((2 : ℝ) ^ ((N : ℝ) * α) * weierstrassPath α t) := by ring
  have hscale_eq : sobolevTriFunctional H φ (fun t ↦ lam * ρ * weierstrassPath α t) =
      sobolevTriFunctional H ψ (fun t ↦ (2 : ℝ) ^ (N : ℝ) * t) := by
    rw [sobolevTriFunctional_def, sobolevTriFunctional_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
      setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have ht := congrFun hpath_scale t
    have hs := congrFun hpath_scale s
    exact congrArg (fun x ↦ x / |t - s| ^ (2 - 2 * H))
      (congrArg (· ^ 2) (congrArg₂ (· - ·) (congrArg φ ht) (congrArg φ hs)))
  rw [hscale_eq]
  have hM₁_hol_nn : 0 ≤ M₁ * (ρ * μ * L_h) :=
    mul_nonneg hM₁_nn (mul_nonneg (mul_nonneg hρ_pos.le hμ_pos.le) hL_h_nn)
  have hrescaled := sobolevTriFunctional_dyadic_rescaling_lower hH_pos hH1 hψ_cont
    hM₁_hol_nn hψ_hol N hε'_pos c_seq hc_sub_01
  have hterm_k : ∀ k ∈ Finset.Ico (1 : ℕ) (2 ^ N),
      (η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) * C₃ ≤
        ∫ u in Ioo (0 : ℝ) ε',
          u ^ (2 * H - 2) *
            (∫ v in (c_seq k - ε')..(c_seq k + ε'), (ψ (v + k) - ψ (v + k - u)) ^ 2) := by
    intro k _
    have hbase := jGrowth_term_k_lower hα_pos hα1 h2α_1 h2H1 h4H hφ hM₁
      hε'_pos hε'_le hε'_lt_half hε'_eq rfl rfl hρ_pos hμ_pos hμ_gt hη hδ₀_pos hδ₀_lt rfl rfl
      hgap_nn (fun u hu v hv ↦ hv_lb k u hu v (hc_sub_comp k hv)) hψ_hol
    have hmul_gap : (η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) * C₃ ≤
        (η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) *
          (A_const * δ₀ ^ (2 * α + 2 * H - 1) - B_const * δ₀ ^ (2 * H + 1)) :=
      mul_le_mul_of_nonneg_left hδ₀_gap (by positivity)
    exact hmul_gap.trans hbase
  have hsum_lb : ((2 ^ N - 1 : ℕ) : ℝ) * ((η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) * C₃) ≤
      ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ N),
        ∫ u in Ioo (0 : ℝ) ε',
          u ^ (2 * H - 2) *
            (∫ v in (c_seq k - ε')..(c_seq k + ε'), (ψ (v + k) - ψ (v + k - u)) ^ 2) := by
    have hcard : (Finset.Ico (1 : ℕ) (2 ^ N)).card = 2 ^ N - 1 := by simp [Nat.card_Ico]
    have hconst_sum := Finset.sum_le_sum fun k hk ↦ hterm_k k hk
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hconst_sum
    exact hconst_sum
  have hgeo_1 : (1 - (2 : ℝ) ^ (-(1 - 2 * H))) * (2 : ℝ) ^ ((N : ℝ) * (1 - 2 * H)) ≤
      (2 : ℝ) ^ (-2 * (N : ℝ) * H) * ((2 ^ N - 1 : ℕ) : ℝ) := by
    have h2N_ge2 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    have hcast : ((2 ^ N - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (N : ℝ) - 1 := by
      rw [Nat.cast_sub h2N_ge2, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast, Nat.cast_one]
    rw [hcast]
    have hm1 : (2 : ℝ) ^ (-2 * (N : ℝ) * H) * ((2 : ℝ) ^ (N : ℝ) - 1) =
        (2 : ℝ) ^ ((N : ℝ) * (1 - 2 * H)) * (1 - (2 : ℝ) ^ (-(N : ℝ))) := by
      have h1 : (2 : ℝ) ^ (-2 * (N : ℝ) * H) * (2 : ℝ) ^ (N : ℝ) =
          (2 : ℝ) ^ ((N : ℝ) * (1 - 2 * H)) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      have h2 : (2 : ℝ) ^ ((N : ℝ) * (1 - 2 * H)) * (2 : ℝ) ^ (-(N : ℝ)) =
          (2 : ℝ) ^ (-2 * (N : ℝ) * H) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      linarith
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
    have hN_pos : 0 < (N : ℝ) := by linarith
    have hexp_cmp : -(N : ℝ) ≤ -(1 - 2 * H) := by nlinarith
    have h2N_cmp : (2 : ℝ) ^ (-(N : ℝ)) ≤ (2 : ℝ) ^ (-(1 - 2 * H)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hexp_cmp
    have hfac' : 1 - (2 : ℝ) ^ (-(1 - 2 * H)) ≤ 1 - (2 : ℝ) ^ (-(N : ℝ)) := by linarith
    rw [hm1, mul_comm (1 - (2 : ℝ) ^ (-(1 - 2 * H)))]
    exact mul_le_mul_of_nonneg_left hfac' (two_rpow_pos''' _).le
  have hcomb_final : C * lam ^ ((1 - 2 * H) / α) ≤
      (2 : ℝ) ^ (-2 * (N : ℝ) * H) *
        ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ N),
          ∫ u in Ioo (0 : ℝ) ε',
            u ^ (2 * H - 2) *
              (∫ v in (c_seq k - ε')..(c_seq k + ε'), (ψ (v + k) - ψ (v + k - u)) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_lb
      (two_rpow_pos''' (-2 * (N : ℝ) * H)).le
    refine le_trans ?_ h1
    have h2 : (2 : ℝ) ^ (-2 * (N : ℝ) * H) *
        (((2 ^ N - 1 : ℕ) : ℝ) * ((η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) * C₃)) =
        ((η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) * C₃) *
          ((2 : ℝ) ^ (-2 * (N : ℝ) * H) * ((2 ^ N - 1 : ℕ) : ℝ)) := by ring
    rw [h2]
    have hC_pos : 0 ≤ (η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) * C₃ := by positivity
    have h3 : ((η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) * C₃) *
        ((1 - (2 : ℝ) ^ (-(1 - 2 * H))) * (2 : ℝ) ^ ((N : ℝ) * (1 - 2 * H))) ≤
        ((η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) * C₃) *
          ((2 : ℝ) ^ (-2 * (N : ℝ) * H) * ((2 ^ N - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hgeo_1 hC_pos
    refine le_trans ?_ h3
    dsimp only [C]
    have hlam_eq : lam ^ ((1 - 2 * H) / α) ≤ (2 : ℝ) ^ ((N : ℝ) * (1 - 2 * H)) := by
      have h_le := Real.rpow_le_rpow (by linarith) hlam_le_2N (div_nonneg h12H.le hα_pos.le)
      rw [← Real.rpow_mul two_pos.le,
        show (N : ℝ) * α * ((1 - 2 * H) / α) = (N : ℝ) * (1 - 2 * H) by
          field_simp [hα_pos.ne']] at h_le
      exact h_le
    have h2_le1 : (2 : ℝ) ^ (-(1 - 2 * H)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    calc (η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) * C₃ *
          (1 - (2 : ℝ) ^ (-(1 - 2 * H))) * (2 : ℝ) ^ (-(1 - 2 * H)) * lam ^ ((1 - 2 * H) / α)
        ≤ (η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) * C₃ *
            (1 - (2 : ℝ) ^ (-(1 - 2 * H))) * 1 * lam ^ ((1 - 2 * H) / α) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
              exact mul_le_mul_of_nonneg_left h2_le1 (by positivity)
      _ = (η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) * C₃ *
            (1 - (2 : ℝ) ^ (-(1 - 2 * H))) * lam ^ ((1 - 2 * H) / α) := by rw [mul_one]
      _ ≤ (η ^ 2 * ρ ^ 2 * (2 : ℝ) ^ (-2 * α) / 16) * C₃ *
            (1 - (2 : ℝ) ^ (-(1 - 2 * H))) * (2 : ℝ) ^ ((N : ℝ) * (1 - 2 * H)) :=
              mul_le_mul_of_nonneg_left hlam_eq (by positivity)
      _ = _ := by ring
  exact hcomb_final.trans hrescaled

/-- **Rescaled version (`\label{eq:JGrowthSim}`)**: absorbing `ρ` into `lam`, for any
`H ∈ (1/4, 1/2)`, `α ∈ (H + 1/2, 1)`, and `φ` satisfying `\label{eq:NonDegPhi}`, there exists
`C > 0` such that `J(lam • h_α) ≥ C * lam^((1 - 2H) / α)` for all sufficiently large `lam`. -/
theorem sobolevTriFunctional_weierstrass_growth_large {H α M₁ M₂ r η : ℝ}
    (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    (hα0 : H + 1 / 2 < α) (hα1 : α < 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₁ : ∀ y : ℝ, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y : ℝ, |deriv (deriv φ) y| ≤ M₂)
    (hr : 0 < r) (hη : 0 < η)
    (hnondeg : ∀ x : ℝ, ∃ y ∈ Icc x (x + r), η ≤ |deriv φ y|) :
    ∃ C > 0, ∃ lam₀ > 0, ∀ lam : ℝ, lam₀ ≤ lam →
      C * lam ^ ((1 - 2 * H) / α) ≤
        sobolevTriFunctional H φ (fun t ↦ lam * weierstrassPath α t) := by
  have hα_pos : 0 < α := by linarith
  have h12H : 0 < 1 - 2 * H := by linarith
  obtain ⟨C', hC'_pos, hgrowth⟩ :=
    sobolevTriFunctional_weierstrass_growth hH0 hH1 hα0 hα1 hφ hM₁ hM₂ hr hη hnondeg
  set ρ : ℝ := (2 : ℝ) ^ α * r / weierstrassOscInf α
  have hosc_pos : 0 < weierstrassOscInf α := weierstrassPath_oscillation_pos hα_pos hα1
  have hρ_pos : 0 < ρ := by positivity
  refine ⟨C' * ρ ^ (-((1 - 2 * H) / α)), by positivity, 2 * ρ, by positivity, fun lam hlam ↦ ?_⟩
  have hlt : 1 < lam / ρ := by rw [one_lt_div hρ_pos]; linarith
  have hg := hgrowth (lam / ρ) hlt
  have hpath : (fun t ↦ lam / ρ * ρ * weierstrassPath α t) = fun t ↦ lam * weierstrassPath α t := by
    ext t; field_simp [hρ_pos.ne']
  rw [hpath] at hg
  refine le_trans ?_ hg
  have hrhs : C' * (lam / ρ) ^ ((1 - 2 * H) / α) =
      C' * ρ ^ (-((1 - 2 * H) / α)) * lam ^ ((1 - 2 * H) / α) := by
    rw [Real.div_rpow (by linarith) hρ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hρ_pos.le]
    ring
  exact hrhs.symm.le

end Papers.arxiv_2206_12161
