module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Multiplier
public import Papers.arxiv_2206_02174.Compactness.Vanishing

/-!
# Section 5: Separated-Potential Decay and Strict Subadditivity Helpers for Dichotomy Exclusion

Develops the potential-decay, energy-splitting, and strict-subadditivity estimates underlying Step 2
(exclusion of dichotomy) in the proof of Theorem `5.1` (`\label{lm4.1}`) in Section 5
(`\label{sect4}`) of Shanfa Lai, Guolin Qin, and Weicheng Zhan, *Existence and Stability of the
Lamb Dipoles for the Quasi-Geostrophic Shallow-Water Equations*
(`main.tex`, `arXiv:2206.02174v1`), proved under standard Lean
axioms:

1. **Separated cross-potential and impulse-remainder potential decay**
   (`tendsto_cross_potential_zero_of_dist_atTop`,
   `tendsto_remainder_potential_zero_of_impulse_zero`,
   `qgswEnergy_le_add_cross_and_remainder`): controls `∫_Π ω_{1,k} 𝒢(ω_{2,k})` by
   `ν² exp(-d_k / 2) → 0` under diverging support separation `d_k → ∞`, controls
   `∫_Π ω_k 𝒢(ω_{3,k})` via `integral_mul_besselPotential_subset_le` and
   `tendsto_sup_strip_besselGreenHalfPlane_sq_inv_atTop` when `∫_Π y₂ ω_{3,k} → 0`, and bounds
   `qgswEnergy lam ω_k` by `qgswEnergy lam ω_{1,k} + qgswEnergy lam ω_{2,k}` plus those two error
   terms.
2. **Strict subadditivity of `supEnergy` via separated compactly supported maximizers**
   (`qgswEnergy_eq_zero_of_impulse_zero`, `strict_subadditivity_supEnergy_contradiction`): combines
   compactly supported maximizers (`maximizerSet_nonempty`, `lemma_4_3_maximizer_compact_support`),
   horizontal translation apart, strict positivity `PDE.besselGreenHalfPlane_pos`, and strict
   impulse monotonicity `supEnergy_strictMono_mu` to rule out `supEnergy μ ν lam ≤
   supEnergy α₁ ν₁ lam + supEnergy β₁ ν₂ lam` whenever `0 < α₁`, `0 < β₁`, `0 < ν₁`, `0 < ν₂`,
   `ν₁ + ν₂ ≤ ν`, and `α₁ + β₁ ≤ μ`.

## Main declarations

* `Papers.«arxiv-2206.02174».tendsto_cross_potential_zero_of_dist_atTop`: decay of separated
  half-plane Green interactions `∫_Π ω_{1,k} 𝒢(ω_{2,k}) → 0`.
* `Papers.«arxiv-2206.02174».tendsto_remainder_potential_zero_of_impulse_zero`: decay of remainder
  half-plane Green interactions `∫_Π ω_k 𝒢(ω_{3,k}) → 0` under `∫_Π y₂ ω_{3,k} → 0`.
* `Papers.«arxiv-2206.02174».qgswEnergy_le_add_cross_and_remainder`: three-part energy splitting
  inequality for `ω = (ω₁ + ω₂) + ω₃` on `Π`.
* `Papers.«arxiv-2206.02174».qgswEnergy_eq_zero_of_impulse_zero`,
  `Papers.«arxiv-2206.02174».strict_subadditivity_supEnergy_contradiction`: zero-impulse vanishing
  of `qgswEnergy` and strict-interaction contradiction for `supEnergy`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`, Section 5 / `\label{sect4}`):
  - Proof of Theorem `5.1` (`\label{lm4.1}`), Step 2 (lines 1179–1207 and 1232–1252):
    `tendsto_cross_potential_zero_of_dist_atTop`,
    `tendsto_remainder_potential_zero_of_impulse_zero`,
    `qgswEnergy_le_add_cross_and_remainder`,
    `qgswEnergy_eq_zero_of_impulse_zero`,
    `strict_subadditivity_supEnergy_contradiction`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Cross-Interaction Decay, Remainder Decay, and Energy Splitting -/

/-- If `ω₁ k, ω₂ k ≥ 0` a.e. on `Π` have `L¹(Π)` masses `≤ ν` (with `ω₂ k ∈ L²(Π)`) and supports
separated by `d k → ∞`, then `∫_Π ω₁ k(x) 𝒢(ω₂ k)(x) dx → 0`. -/
theorem tendsto_cross_potential_zero_of_dist_atTop
    {ω₁ ω₂ : ℕ → E2 → ℝ} {d : ℕ → ℝ} {ν : ℝ} (hν : 0 ≤ ν)
    (hω₁0 : ∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω₁ k x)
    (hω₂0 : ∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω₂ k x)
    (hω₁1 : ∀ k, MemLp (ω₁ k) 1 (volume.restrict PDE.upperHalfPlane))
    (hω₂1 : ∀ k, MemLp (ω₂ k) 1 (volume.restrict PDE.upperHalfPlane))
    (hω₂2 : ∀ k, MemLp (ω₂ k) 2 (volume.restrict PDE.upperHalfPlane))
    (hmass₁ : ∀ k, (∫ x in PDE.upperHalfPlane, ω₁ k x) ≤ ν)
    (hmass₂ : ∀ k, (∫ x in PDE.upperHalfPlane, ω₂ k x) ≤ ν)
    (hd_lim : Tendsto d atTop atTop)
    (hd_sep : ∀ k, ∀ x ∈ Function.support (ω₁ k), ∀ z ∈ Function.support (ω₂ k), d k ≤ dist x z) :
    Tendsto
      (fun k ↦ ∫ x in PDE.upperHalfPlane, ω₁ k x * PDE.besselPotentialHalfPlane (ω₂ k) x)
      atTop (𝓝 0) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hnn : ∀ k, 0 ≤ ∫ x in PDE.upperHalfPlane, ω₁ k x * PDE.besselPotentialHalfPlane (ω₂ k) x :=
    fun k ↦ by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hω₁0 k] with x hxU hx_nn
      exact mul_nonneg hx_nn
        (PDE.besselPotentialHalfPlane_nonneg (hω₂0 k) (PDE.mem_upperHalfPlane_iff.mp hxU).le)
  have hub : ∀ᶠ k in atTop,
      ∫ x in PDE.upperHalfPlane, ω₁ k x * PDE.besselPotentialHalfPlane (ω₂ k) x ≤
        ν ^ 2 * Real.exp (-d k / 2) := by
    filter_upwards [hd_lim.eventually (eventually_ge_atTop (2 : ℝ))] with k hdk2
    set B : ℝ := Real.exp (-d k / 2) * ν
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hω₁_int : Integrable (ω₁ k) μU := memLp_one_iff_integrable.mp (hω₁1 k)
    have hω₂_int : Integrable (ω₂ k) μU := memLp_one_iff_integrable.mp (hω₂1 k)
    have hae_x : ∀ᵐ x ∂μU, ω₁ k x * PDE.besselPotentialHalfPlane (ω₂ k) x ≤ ω₁ k x * B := by
      filter_upwards [hω₁0 k] with x hx_nn
      by_cases hx_supp : x ∈ Function.support (ω₁ k)
      · have hpot_le : PDE.besselPotentialHalfPlane (ω₂ k) x ≤ B := by
          rw [PDE.besselPotentialHalfPlane_def]
          have hae_y : ∀ᵐ y ∂μU,
              PDE.besselGreenHalfPlane x y * ω₂ k y ≤ Real.exp (-d k / 2) * ω₂ k y := by
            filter_upwards [hω₂0 k] with y hy_nn
            by_cases hy_supp : y ∈ Function.support (ω₂ k)
            · have hdist : d k ≤ ‖x - y‖ := by
                simpa [dist_eq_norm] using hd_sep k x hx_supp y hy_supp
              have hG_le : PDE.besselGreenHalfPlane x y ≤ Real.exp (-d k / 2) :=
                (PDE.besselGreenHalfPlane_le_besselFundamental2D x y).trans
                  ((PDE.besselFundamental2D_le_exp_neg_half_of_two_le_norm
                    (hdk2.trans hdist)).trans (Real.exp_le_exp.mpr (by linarith)))
              exact mul_le_mul_of_nonneg_right hG_le hy_nn
            · rw [Function.notMem_support.mp hy_supp, mul_zero, mul_zero]
          calc ∫ y, PDE.besselGreenHalfPlane x y * ω₂ k y ∂μU
              ≤ ∫ y, Real.exp (-d k / 2) * ω₂ k y ∂μU :=
                integral_mono_ae
                  (PDE.integrableOn_besselGreenHalfPlane_mul (hω₂1 k) (hω₂2 k) x)
                  (hω₂_int.const_mul _) hae_y
            _ = Real.exp (-d k / 2) * ∫ y in PDE.upperHalfPlane, ω₂ k y :=
                integral_const_mul _ _
            _ ≤ B := mul_le_mul_of_nonneg_left (hmass₂ k) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hpot_le hx_nn
      · rw [Function.notMem_support.mp hx_supp, zero_mul, zero_mul]
    calc ∫ x, ω₁ k x * PDE.besselPotentialHalfPlane (ω₂ k) x ∂μU
        ≤ ∫ x, ω₁ k x * B ∂μU :=
          integral_mono_ae
            (PDE.integrableOn_mul_besselPotentialHalfPlane (hω₁1 k) (hω₂1 k) (hω₂2 k))
            (hω₁_int.mul_const B) hae_x
      _ = (∫ x in PDE.upperHalfPlane, ω₁ k x) * B := integral_mul_const B _
      _ ≤ ν * B := mul_le_mul_of_nonneg_right (hmass₁ k) hB_nn
      _ = ν ^ 2 * Real.exp (-d k / 2) := by dsimp only [B]; ring
  have hrhs_tend : Tendsto (fun k ↦ ν ^ 2 * Real.exp (-d k / 2)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun k ↦ -d k / 2) atTop atBot := by
      have h1 : Tendsto (fun k ↦ (-1 / 2 : ℝ) * d k) atTop atBot :=
        hd_lim.const_mul_atTop_of_neg (by norm_num)
      exact h1.congr fun k ↦ by ring
    have he := (Real.tendsto_exp_atBot.comp hneg).const_mul (ν ^ 2)
    rwa [mul_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Eventually.of_forall hnn) hub

/-- If `ω k ≥ 0` a.e. has `L¹(Π)` mass `≤ ν` and `ω₃ k ≥ 0` a.e. has `L²(Π)` norm `≤ C` with
`∫_Π y₂ ω₃ k(y) dy → 0`, then `∫_Π ω k(x) 𝒢(ω₃ k)(x) dx → 0`. -/
theorem tendsto_remainder_potential_zero_of_impulse_zero
    {ω ω₃ : ℕ → E2 → ℝ} {ν C : ℝ} (hν : 0 ≤ ν)
    (hω0 : ∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω k x)
    (hω1 : ∀ k, MemLp (ω k) 1 (volume.restrict PDE.upperHalfPlane))
    (hmass : ∀ k, (∫ x in PDE.upperHalfPlane, ω k x) ≤ ν)
    (hω₃0 : ∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω₃ k x)
    (hω₃1 : ∀ k, MemLp (ω₃ k) 1 (volume.restrict PDE.upperHalfPlane))
    (hω₃2 : ∀ k, MemLp (ω₃ k) 2 (volume.restrict PDE.upperHalfPlane))
    (hL2_3 : ∀ k, (eLpNorm (ω₃ k) 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ C)
    (himp₃ : ∀ k, IntegrableOn (fun y ↦ y 1 * ω₃ k y) PDE.upperHalfPlane volume)
    (himp₃_lim : Tendsto (fun k ↦ ∫ y in PDE.upperHalfPlane, y 1 * ω₃ k y) atTop (𝓝 0)) :
    Tendsto
      (fun k ↦ ∫ x in PDE.upperHalfPlane, ω k x * PDE.besselPotentialHalfPlane (ω₃ k) x)
      atTop (𝓝 0) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hC : 0 ≤ C := ENNReal.toReal_nonneg.trans (hL2_3 0)
  set C₀ : ℝ := (eLpNorm PDE.besselFundamental2D 4 volume).toReal
  have hC₀_nn : 0 ≤ C₀ := ENNReal.toReal_nonneg
  let stripSq : ℝ → ℝ := fun M ↦
    sSup ((fun x ↦ ∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / M},
      PDE.besselGreenHalfPlane x y ^ 2) '' PDE.upperHalfPlane)
  have hstrip_nn : ∀ M, 0 ≤ stripSq M := fun M ↦ by
    obtain ⟨x₀, hx₀⟩ := PDE.nonempty_upperHalfPlane
    have hbdd : BddAbove ((fun x ↦ ∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / M},
        PDE.besselGreenHalfPlane x y ^ 2) '' PDE.upperHalfPlane) := by
      refine ⟨∫ z : E2, PDE.besselFundamental2D z ^ 2, ?_⟩
      rintro _ ⟨x, hxU, rfl⟩
      let strip : Set E2 := {y : E2 | 0 < y 1 ∧ y 1 < 1 / M}
      have hsub : strip ⊆ PDE.upperHalfPlane := fun _ hy ↦ PDE.mem_upperHalfPlane_iff.mpr hy.1
      have hdom : Integrable (fun y : E2 ↦ PDE.besselFundamental2D (x - y) ^ 2) volume := by
        have hcomm : (fun y : E2 ↦ PDE.besselFundamental2D (x - y) ^ 2) =
            fun y : E2 ↦ PDE.besselFundamental2D (y - x) ^ 2 := by
          ext y; rw [PDE.besselFundamental2D_sub_comm]
        rw [hcomm]
        exact PDE.integrable_besselFundamental2D_sq.comp_sub_right x
      have hae_nn : ∀ᵐ y ∂volume.restrict strip, 0 ≤ PDE.besselGreenHalfPlane x y :=
        ae_mono (Measure.restrict_mono hsub le_rfl)
          (PDE.ae_besselGreenHalfPlane_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le)
      have hae_le : ∀ᵐ y ∂volume.restrict strip,
          PDE.besselGreenHalfPlane x y ^ 2 ≤ PDE.besselFundamental2D (x - y) ^ 2 := by
        filter_upwards [hae_nn] with y hy
        exact pow_le_pow_left₀ hy (PDE.besselGreenHalfPlane_le_besselFundamental2D x y) 2
      have hG_int : IntegrableOn (fun y ↦ PDE.besselGreenHalfPlane x y ^ 2) strip volume :=
        hdom.integrableOn.mono'
          ((PDE.measurable_besselGreenHalfPlane.comp
            (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
          (hae_le.mono fun y hy ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hy)
      exact (integral_mono_ae hG_int hdom.integrableOn hae_le).trans
        ((setIntegral_le_integral hdom (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans_eq
          (integral_sub_left_eq_self (fun z : E2 ↦ PDE.besselFundamental2D z ^ 2) volume x))
    exact (integral_nonneg fun _ ↦ sq_nonneg _).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hst_tend : Tendsto (fun M : ℝ ↦ ν * (C * stripSq M ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hrp := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp
      tendsto_sup_strip_besselGreenHalfPlane_sq_inv_atTop
    rw [Real.zero_rpow (by positivity)] at hrp
    have hc := (hrp.const_mul C).const_mul ν
    rwa [mul_zero, mul_zero] at hc
  obtain ⟨M, hM_pos, hM_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hst_tend.eventually (eventually_lt_nhds (half_pos hε)))).exists
  have hmid_tend : Tendsto (fun k : ℕ ↦
      ν * (C₀ * (M * ∫ y in PDE.upperHalfPlane, y 1 * ω₃ k y) ^ (1 / 2 : ℝ) *
        C ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hM_mul : Tendsto (fun k : ℕ ↦ M * ∫ y in PDE.upperHalfPlane, y 1 * ω₃ k y)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using himp₃_lim.const_mul M
    have hrp := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp
      hM_mul
    rw [Real.zero_rpow (by positivity)] at hrp
    have hm := ((hrp.const_mul C₀).mul_const (C ^ (1 / 2 : ℝ))).const_mul ν
    rwa [mul_zero, zero_mul, mul_zero] at hm
  filter_upwards [hmid_tend.eventually (eventually_lt_nhds (half_pos hε))] with k hk_lt
  have hnn_k : 0 ≤ ∫ x in PDE.upperHalfPlane, ω k x * PDE.besselPotentialHalfPlane (ω₃ k) x := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hω0 k] with x hxU hx_nn
    exact mul_nonneg hx_nn
      (PDE.besselPotentialHalfPlane_nonneg (hω₃0 k) (PDE.mem_upperHalfPlane_iff.mp hxU).le)
  have hind_eq : ∀ x,
      PDE.besselPotentialHalfPlane (PDE.upperHalfPlane.indicator (ω₃ k)) x =
        PDE.besselPotentialHalfPlane (ω₃ k) x := fun x ↦ by
    rw [PDE.besselPotentialHalfPlane_def, PDE.besselPotentialHalfPlane_def]
    exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun y hyU ↦ by simp [hyU]
  have hsub_le := integral_mul_besselPotential_subset_le (hω0 k) (hω1 k) (hω₃0 k) (hω₃1 k)
    (hω₃2 k) (himp₃ k) PDE.measurableSet_upperHalfPlane Subset.rfl hM_pos
  simp_rw [hind_eq] at hsub_le
  have hn1_le : (eLpNorm (ω k) 1 μU).toReal ≤ ν :=
    (eLpNorm_one_toReal_eq_integral (hω1 k) (hω0 k)).trans_le (hmass k)
  have himp₃_nn : 0 ≤ ∫ y in PDE.upperHalfPlane, y 1 * ω₃ k y := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hω₃0 k] with y hyU hy_nn
    exact mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hyU).le hy_nn
  have hub_k : ∫ x in PDE.upperHalfPlane, ω k x * PDE.besselPotentialHalfPlane (ω₃ k) x ≤
      ν * (C₀ * (M * ∫ y in PDE.upperHalfPlane, y 1 * ω₃ k y) ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ)) +
        ν * (C * stripSq M ^ (1 / 2 : ℝ)) := by
    refine hsub_le.trans ?_
    have hl2_k := hL2_3 k
    have hl2_nn : 0 ≤ (eLpNorm (ω₃ k) 2 μU).toReal := ENNReal.toReal_nonneg
    have hst_nn : 0 ≤ stripSq M := hstrip_nn M
    have hprod_nn : 0 ≤ C₀ * (M * ∫ y in PDE.upperHalfPlane, y 1 * ω₃ k y) ^ (1 / 2 : ℝ) :=
      mul_nonneg hC₀_nn (Real.rpow_nonneg (mul_nonneg hM_pos.le himp₃_nn) _)
    have hinner_le :
        C₀ * (M * ∫ y in PDE.upperHalfPlane, y 1 * ω₃ k y) ^ (1 / 2 : ℝ) *
            (eLpNorm (ω₃ k) 2 μU).toReal ^ (1 / 2 : ℝ) +
          (eLpNorm (ω₃ k) 2 μU).toReal * stripSq M ^ (1 / 2 : ℝ) ≤
        C₀ * (M * ∫ y in PDE.upperHalfPlane, y 1 * ω₃ k y) ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) +
          C * stripSq M ^ (1 / 2 : ℝ) := by
      gcongr
    have hinner_nn : 0 ≤
        C₀ * (M * ∫ y in PDE.upperHalfPlane, y 1 * ω₃ k y) ^ (1 / 2 : ℝ) *
            (eLpNorm (ω₃ k) 2 μU).toReal ^ (1 / 2 : ℝ) +
          (eLpNorm (ω₃ k) 2 μU).toReal * stripSq M ^ (1 / 2 : ℝ) := by
      positivity
    calc (eLpNorm (ω k) 1 μU).toReal *
          (C₀ * (M * ∫ y in PDE.upperHalfPlane, y 1 * ω₃ k y) ^ (1 / 2 : ℝ) *
              (eLpNorm (ω₃ k) 2 μU).toReal ^ (1 / 2 : ℝ) +
            (eLpNorm (ω₃ k) 2 μU).toReal * stripSq M ^ (1 / 2 : ℝ))
        ≤ ν * (C₀ * (M * ∫ y in PDE.upperHalfPlane, y 1 * ω₃ k y) ^ (1 / 2 : ℝ) *
            C ^ (1 / 2 : ℝ) + C * stripSq M ^ (1 / 2 : ℝ)) :=
          mul_le_mul hn1_le hinner_le hinner_nn hν
      _ = ν * (C₀ * (M * ∫ y in PDE.upperHalfPlane, y 1 * ω₃ k y) ^ (1 / 2 : ℝ) *
            C ^ (1 / 2 : ℝ)) + ν * (C * stripSq M ^ (1 / 2 : ℝ)) := mul_add _ _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_k]
  linarith

/-- For a decomposition `ω = (ω₁ + ω₂) + ω₃` of a.e. nonnegative functions in `L¹(Π) ∩ L²(Π)` and
`0 < lam`, `qgswEnergy lam ω` is bounded above by `qgswEnergy lam ω₁ + qgswEnergy lam ω₂` plus the
cross-potential `∫_Π ω₁ 𝒢(ω₂)` and remainder `∫_Π ω 𝒢(ω₃)`. -/
theorem qgswEnergy_le_add_cross_and_remainder {lam : ℝ} (hlam : 0 < lam)
    {ω ω₁ ω₂ ω₃ : E2 → ℝ}
    (hsum : ω = (ω₁ + ω₂) + ω₃)
    (hω₁0 : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω₁ x)
    (hω₂0 : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω₂ x)
    (hω₃0 : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω₃ x)
    (hω₁1 : MemLp ω₁ 1 (volume.restrict PDE.upperHalfPlane))
    (hω₁2 : MemLp ω₁ 2 (volume.restrict PDE.upperHalfPlane))
    (hω₂1 : MemLp ω₂ 1 (volume.restrict PDE.upperHalfPlane))
    (hω₂2 : MemLp ω₂ 2 (volume.restrict PDE.upperHalfPlane))
    (hω₃1 : MemLp ω₃ 1 (volume.restrict PDE.upperHalfPlane))
    (hω₃2 : MemLp ω₃ 2 (volume.restrict PDE.upperHalfPlane)) :
    qgswEnergy lam ω ≤
      qgswEnergy lam ω₁ + qgswEnergy lam ω₂ +
        ((∫ x in PDE.upperHalfPlane, ω₁ x * PDE.besselPotentialHalfPlane ω₂ x) +
          ∫ x in PDE.upperHalfPlane, ω x * PDE.besselPotentialHalfPlane ω₃ x) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have h12_1 : MemLp (ω₁ + ω₂) 1 μU := hω₁1.add hω₂1
  have h12_2 : MemLp (ω₁ + ω₂) 2 μU := hω₁2.add hω₂2
  have hω1 : MemLp ω 1 μU := hsum ▸ h12_1.add hω₃1
  have hω2 : MemLp ω 2 μU := hsum ▸ h12_2.add hω₃2
  have hkin_eq : PDE.besselKineticEnergy ω =
      PDE.besselKineticEnergy ω₁ + PDE.besselKineticEnergy ω₂ +
        (∫ x in PDE.upperHalfPlane, ω₁ x * PDE.besselPotentialHalfPlane ω₂ x) +
        (PDE.besselKineticEnergy ω₃ +
          ∫ x in PDE.upperHalfPlane, (ω₁ + ω₂) x * PDE.besselPotentialHalfPlane ω₃ x) := by
    conv_lhs => rw [hsum]
    rw [PDE.besselKineticEnergy_add h12_1 h12_2 hω₃1 hω₃2,
      PDE.besselKineticEnergy_add hω₁1 hω₁2 hω₂1 hω₂2]
    ring
  have hrem_le : PDE.besselKineticEnergy ω₃ +
        (∫ x in PDE.upperHalfPlane, (ω₁ + ω₂) x * PDE.besselPotentialHalfPlane ω₃ x) ≤
      ∫ x in PDE.upperHalfPlane, ω x * PDE.besselPotentialHalfPlane ω₃ x := by
    rw [PDE.besselKineticEnergy_def]
    have hi3 := PDE.integrableOn_mul_besselPotentialHalfPlane hω₃1 hω₃1 hω₃2
    have hi12 := PDE.integrableOn_mul_besselPotentialHalfPlane h12_1 hω₃1 hω₃2
    have hiω := PDE.integrableOn_mul_besselPotentialHalfPlane hω1 hω₃1 hω₃2
    rw [← integral_const_mul, ← integral_add (hi3.const_mul (1 / 2)) hi12]
    refine integral_mono_ae ((hi3.const_mul (1 / 2)).add hi12) hiω ?_
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hω₃0] with x hxU hx3_nn
    have hpot_nn : 0 ≤ PDE.besselPotentialHalfPlane ω₃ x :=
      PDE.besselPotentialHalfPlane_nonneg hω₃0 (PDE.mem_upperHalfPlane_iff.mp hxU).le
    have hωx : ω x = ω₁ x + ω₂ x + ω₃ x := by rw [hsum]; rfl
    have hcoef : (1 / 2 : ℝ) * ω₃ x + (ω₁ + ω₂) x ≤ ω x := by
      simp only [Pi.add_apply, hωx]
      linarith
    calc (1 / 2 : ℝ) * (ω₃ x * PDE.besselPotentialHalfPlane ω₃ x) +
          (ω₁ + ω₂) x * PDE.besselPotentialHalfPlane ω₃ x
        = ((1 / 2 : ℝ) * ω₃ x + (ω₁ + ω₂) x) * PDE.besselPotentialHalfPlane ω₃ x := by ring
      _ ≤ ω x * PDE.besselPotentialHalfPlane ω₃ x :=
          mul_le_mul_of_nonneg_right hcoef hpot_nn
  have hsq_le : (∫ x in PDE.upperHalfPlane, (ω₁ x) ^ 2) +
        (∫ x in PDE.upperHalfPlane, (ω₂ x) ^ 2) ≤
      ∫ x in PDE.upperHalfPlane, (ω x) ^ 2 := by
    rw [← integral_add hω₁2.integrable_sq hω₂2.integrable_sq]
    refine integral_mono_ae (hω₁2.integrable_sq.add hω₂2.integrable_sq) hω2.integrable_sq ?_
    filter_upwards [hω₁0, hω₂0, hω₃0] with x hx1 hx2 hx3
    have hωx : ω x = ω₁ x + ω₂ x + ω₃ x := by rw [hsum]; rfl
    rw [hωx]
    nlinarith
  have hsq_mul := mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ 1 / (2 * lam))
  rw [qgswEnergy_apply, qgswEnergy_apply, qgswEnergy_apply, hkin_eq]
  linarith

/-! ### 2. Strict Subadditivity of `supEnergy` via Separated Compactly Supported Maximizers -/

/-- If `f ≥ 0` a.e. on `Π` has integrable vertical impulse `x₂ f` with `impulseHalfPlane f = 0`,
then `f = 0` a.e. on `Π` and `qgswEnergy lam f = 0`. -/
theorem qgswEnergy_eq_zero_of_impulse_zero (lam : ℝ) {f : E2 → ℝ}
    (hf0 : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ f x)
    (himp_int : IntegrableOn (fun x ↦ x 1 * f x) PDE.upperHalfPlane volume)
    (himp0 : impulseHalfPlane f = 0) :
    qgswEnergy lam f = 0 := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hae_imp_nn : ∀ᵐ x ∂μU, 0 ≤ x 1 * f x := by
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hf0] with x hxU hx_nn
    exact mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le hx_nn
  rw [impulseHalfPlane_def] at himp0
  have hae_mul0 := (integral_eq_zero_iff_of_nonneg_ae hae_imp_nn himp_int).mp himp0
  have hf_ae0 : f =ᵐ[μU] 0 := by
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hae_mul0] with x hxU hmul
    exact (mul_eq_zero.mp hmul).resolve_left (PDE.mem_upperHalfPlane_iff.mp hxU).ne'
  rw [qgswEnergy_congr_ae lam hf_ae0, qgswEnergy_apply]
  have hpot0 : ∀ x, PDE.besselPotentialHalfPlane 0 x = 0 := fun x ↦ by
    rw [PDE.besselPotentialHalfPlane_def]; simp
  have hkin0 : PDE.besselKineticEnergy 0 = 0 := by
    rw [PDE.besselKineticEnergy_def]; simp [hpot0]
  rw [hkin0]
  simp

private lemma horizTranslate_mem_maximizerSet {lam μ ν : ℝ} (c : ℝ) {f : E2 → ℝ}
    (hf : f ∈ maximizerSet μ ν lam) :
    horizTranslate c f ∈ maximizerSet μ ν lam := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hmp := measurePreserving_add_horizUnit_upperHalfPlane c
  let τ : E2 ≃ₜ E2 := Homeomorph.addRight (c • horizUnit)
  rw [mem_maximizerSet_iff] at hf ⊢
  obtain ⟨hf_adm, hf_E⟩ := hf
  rw [mem_admissibleSet_iff] at hf_adm ⊢
  obtain ⟨hf2, hf1, himp_int, hf_nn, himp_eq, hmass_le⟩ := hf_adm
  have htr2 : MemLp (horizTranslate c f) 2 μU := by
    rw [horizTranslate_def]; exact hf2.comp_measurePreserving hmp
  have htr1 : MemLp (horizTranslate c f) 1 μU := by
    rw [horizTranslate_def]; exact hf1.comp_measurePreserving hmp
  have htr_nn : ∀ᵐ x ∂μU, 0 ≤ horizTranslate c f x := by
    simpa only [horizTranslate_apply] using hmp.quasiMeasurePreserving.ae hf_nn
  have htr_mass : (∫ x in PDE.upperHalfPlane, horizTranslate c f x) =
      ∫ x in PDE.upperHalfPlane, f x := by
    simpa only [horizTranslate_apply] using hmp.integral_comp τ.measurableEmbedding f
  have htr_sq : (∫ x in PDE.upperHalfPlane, (horizTranslate c f x) ^ 2) =
      ∫ x in PDE.upperHalfPlane, (f x) ^ 2 := by
    simpa only [horizTranslate_apply] using
      hmp.integral_comp τ.measurableEmbedding (fun x ↦ (f x) ^ 2)
  have himp_comp : (fun x : E2 ↦ x 1 * horizTranslate c f x) =
      (fun y : E2 ↦ y 1 * f y) ∘ τ := by
    ext x; simp [τ, horizTranslate_apply]
  have htr_imp_int :
      IntegrableOn (fun x ↦ x 1 * horizTranslate c f x) PDE.upperHalfPlane volume := by
    rw [IntegrableOn, himp_comp]
    exact (hmp.integrable_comp_emb τ.measurableEmbedding).mpr himp_int
  have htr_imp_eq : impulseHalfPlane (horizTranslate c f) = impulseHalfPlane f := by
    rw [impulseHalfPlane_def, impulseHalfPlane_def, himp_comp]
    exact hmp.integral_comp τ.measurableEmbedding (fun y ↦ y 1 * f y)
  have hvec_eq : c • horizUnit = (!₂[c, 0] : E2) := by
    ext i; fin_cases i <;> simp
  have hkin_eq : PDE.besselKineticEnergy (horizTranslate c f) = PDE.besselKineticEnergy f := by
    have hfun : horizTranslate c f = fun y ↦ f (y + !₂[c, 0]) := by
      ext y; rw [horizTranslate_apply, hvec_eq]
    rw [hfun, PDE.besselKineticEnergy_comp_add_horiz]
  refine ⟨⟨htr2, htr1, htr_imp_int, htr_nn, htr_imp_eq.trans himp_eq,
    htr_mass.trans_le hmass_le⟩, ?_⟩
  rw [qgswEnergy_apply, hkin_eq, htr_sq, ← qgswEnergy_apply, hf_E]

private lemma integral_mul_besselPotentialHalfPlane_pos_of_impulse_pos
    {α₁ β₁ : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) {ω₁ ω₂ : E2 → ℝ}
    (hω₁0 : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω₁ x)
    (hω₂0 : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω₂ x)
    (hω₁1 : MemLp ω₁ 1 (volume.restrict PDE.upperHalfPlane))
    (hω₂1 : MemLp ω₂ 1 (volume.restrict PDE.upperHalfPlane))
    (hω₂2 : MemLp ω₂ 2 (volume.restrict PDE.upperHalfPlane))
    (himp₁ : impulseHalfPlane ω₁ = α₁) (himp₂ : impulseHalfPlane ω₂ = β₁) :
    0 < ∫ x in PDE.upperHalfPlane, ω₁ x * PDE.besselPotentialHalfPlane ω₂ x := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hpot_pos : ∀ x ∈ PDE.upperHalfPlane, 0 < PDE.besselPotentialHalfPlane ω₂ x := by
    intro x hxU
    have hx0 : 0 ≤ x 1 := (PDE.mem_upperHalfPlane_iff.mp hxU).le
    have hnn : 0 ≤ PDE.besselPotentialHalfPlane ω₂ x :=
      PDE.besselPotentialHalfPlane_nonneg hω₂0 hx0
    rcases hnn.eq_or_lt with h0 | hpos
    · exfalso
      rw [PDE.besselPotentialHalfPlane_def] at h0
      have hae_nn : ∀ᵐ y ∂μU, 0 ≤ PDE.besselGreenHalfPlane x y * ω₂ y := by
        filter_upwards [PDE.ae_besselGreenHalfPlane_nonneg hx0, hω₂0] with y hG hy
        exact mul_nonneg hG hy
      have hae_prod0 := (integral_eq_zero_iff_of_nonneg_ae hae_nn
        (PDE.integrableOn_besselGreenHalfPlane_mul hω₂1 hω₂2 x)).mp h0.symm
      have hne_x : ∀ᵐ y ∂μU, y ≠ x :=
        ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton x))
      have hae_imp0 : (fun y : E2 ↦ y 1 * ω₂ y) =ᵐ[μU] 0 := by
        filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hae_prod0, hne_x]
          with y hyU hmul hyx
        have hG_pos := PDE.besselGreenHalfPlane_pos hxU hyU (Ne.symm hyx)
        have hy0 : ω₂ y = 0 := (mul_eq_zero.mp hmul).resolve_left hG_pos.ne'
        simp [hy0]
      have hz : ∫ y in PDE.upperHalfPlane, y 1 * ω₂ y = 0 := by
        simpa using integral_congr_ae hae_imp0
      rw [impulseHalfPlane_def, hz] at himp₂
      linarith
    · exact hpos
  have hae_int_nn : ∀ᵐ x ∂μU, 0 ≤ ω₁ x * PDE.besselPotentialHalfPlane ω₂ x := by
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hω₁0] with x hxU hx_nn
    exact mul_nonneg hx_nn (hpot_pos x hxU).le
  have hnn_int : 0 ≤ ∫ x in PDE.upperHalfPlane, ω₁ x * PDE.besselPotentialHalfPlane ω₂ x :=
    integral_nonneg_of_ae hae_int_nn
  rcases hnn_int.eq_or_lt with h0 | hpos
  · exfalso
    have hae_prod0 := (integral_eq_zero_iff_of_nonneg_ae hae_int_nn
      (PDE.integrableOn_mul_besselPotentialHalfPlane hω₁1 hω₂1 hω₂2)).mp h0.symm
    have hae_imp0 : (fun x : E2 ↦ x 1 * ω₁ x) =ᵐ[μU] 0 := by
      filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hae_prod0] with x hxU hmul
      have hx0 : ω₁ x = 0 := (mul_eq_zero.mp hmul).resolve_right (hpot_pos x hxU).ne'
      simp [hx0]
    have hz : ∫ x in PDE.upperHalfPlane, x 1 * ω₁ x = 0 := by
      simpa using integral_congr_ae hae_imp0
    rw [impulseHalfPlane_def, hz] at himp₁
    linarith
  · exact hpos

/-- Strict subadditivity contradiction for `supEnergy`: if `1 < lam`, `0 < ν`, `0 < α₁`,
`0 < β₁`, `0 < ν₁`, `0 < ν₂`, `ν₁ + ν₂ ≤ ν`, and `α₁ + β₁ ≤ μ`, choosing compactly supported
maximizers `ωc₁ ∈ maximizerSet α₁ ν₁ lam` and `ωc₂ ∈ maximizerSet β₁ ν₂ lam` translated apart
horizontally yields
`supEnergy α₁ ν₁ lam + supEnergy β₁ ν₂ lam < qgswEnergy lam (ωc₁ + ωc₂) ≤ supEnergy μ ν lam`,
contradicting `supEnergy μ ν lam ≤ supEnergy α₁ ν₁ lam + supEnergy β₁ ν₂ lam`. -/
theorem strict_subadditivity_supEnergy_contradiction {lam μ ν α₁ β₁ ν₁ ν₂ : ℝ}
    (hlam : 1 < lam) (hν : 0 < ν)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hν_sum : ν₁ + ν₂ ≤ ν) (hμ_sum : α₁ + β₁ ≤ μ)
    (hsup_le : supEnergy μ ν lam ≤ supEnergy α₁ ν₁ lam + supEnergy β₁ ν₂ lam) :
    False := by
  obtain ⟨⟨ω₁_raw, hω₁_raw⟩, -⟩ := maximizerSet_nonempty hlam hα₁ hν₁
  obtain ⟨-, ⟨ωc₁, -, hωc₁_nn, hωc₁_comp, -, hae₁⟩⟩ :=
    lemma_4_3_maximizer_compact_support hlam hα₁ hν₁ hω₁_raw
  have hωc₁_max : ωc₁ ∈ maximizerSet α₁ ν₁ lam := (maximizerSet_congr_ae hae₁).mp hω₁_raw
  obtain ⟨⟨ω₂_raw, hω₂_raw⟩, -⟩ := maximizerSet_nonempty hlam hβ₁ hν₂
  obtain ⟨-, ⟨ω₂_0, -, hω₂0_nn, hω₂0_comp, -, hae₂⟩⟩ :=
    lemma_4_3_maximizer_compact_support hlam hβ₁ hν₂ hω₂_raw
  have hω₂0_max : ω₂_0 ∈ maximizerSet β₁ ν₂ lam := (maximizerSet_congr_ae hae₂).mp hω₂_raw
  obtain ⟨r₁, hr₁_sub⟩ := hωc₁_comp.isCompact.isBounded.subset_ball (0 : E2)
  obtain ⟨r₂, hr₂_sub⟩ := hω₂0_comp.isCompact.isBounded.subset_ball (0 : E2)
  set R₁ : ℝ := max r₁ 1
  set R₂ : ℝ := max r₂ 1
  have hsupp₁ : Function.support ωc₁ ⊆ Metric.ball (0 : E2) R₁ :=
    subset_tsupport ωc₁ |>.trans (hr₁_sub.trans (ball_subset_ball (le_max_left _ _)))
  have hsupp₂ : Function.support ω₂_0 ⊆ Metric.ball (0 : E2) R₂ :=
    subset_tsupport ω₂_0 |>.trans (hr₂_sub.trans (ball_subset_ball (le_max_left _ _)))
  set c : ℝ := R₁ + R₂ + 1
  let ωc₂ : E2 → ℝ := horizTranslate c ω₂_0
  have hωc₂_max : ωc₂ ∈ maximizerSet β₁ ν₂ lam := horizTranslate_mem_maximizerSet c hω₂0_max
  have hωc₂_nn : ∀ x, 0 ≤ ωc₂ x := fun x ↦ by
    dsimp only [ωc₂]; rw [horizTranslate_apply]; exact hω₂0_nn _
  have hmul_zero : ∀ x : E2, ωc₁ x * ωc₂ x = 0 := fun x ↦ by
    by_cases hx1 : x ∈ Function.support ωc₁
    · by_cases hx2 : x ∈ Function.support ωc₂
      · exfalso
        have hb1 : ‖x‖ < R₁ := mem_ball_zero_iff.mp (hsupp₁ hx1)
        have hx2' : x + c • horizUnit ∈ Function.support ω₂_0 := by
          rw [Function.mem_support]
          have hx2_ne := Function.mem_support.mp hx2
          dsimp only [ωc₂] at hx2_ne
          rwa [horizTranslate_apply] at hx2_ne
        have hb2 : ‖x + c • horizUnit‖ < R₂ := mem_ball_zero_iff.mp (hsupp₂ hx2')
        have hc0 : |x 0| ≤ ‖x‖ := by
          have hsq : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
            nlinarith [sq_nonneg (x 1)]
          exact le_of_sq_le_sq hsq (norm_nonneg _)
        have hc_shift : |x 0 + c| ≤ ‖x + c • horizUnit‖ := by
          have hsq : |x 0 + c| ^ 2 ≤ ‖x + c • horizUnit‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
            simp only [PiLp.add_apply, PiLp.smul_apply, horizUnit_apply_zero, smul_eq_mul, mul_one]
            nlinarith [sq_nonneg ((x + c • horizUnit) 1)]
          exact le_of_sq_le_sq hsq (norm_nonneg _)
        have hlt1 := (abs_lt.mp (hc0.trans_lt hb1)).1
        have hlt2 := (abs_lt.mp (hc_shift.trans_lt hb2)).2
        dsimp only [c] at hlt2
        linarith
      · rw [Function.notMem_support.mp hx2, mul_zero]
    · rw [Function.notMem_support.mp hx1, zero_mul]
  obtain ⟨h1_adm, h1_E⟩ := mem_maximizerSet_iff.mp hωc₁_max
  obtain ⟨h1_2, h1_1, h1_imp, h1_ae_nn, h1_imp_eq, h1_mass⟩ := mem_admissibleSet_iff.mp h1_adm
  obtain ⟨h2_adm, h2_E⟩ := mem_maximizerSet_iff.mp hωc₂_max
  obtain ⟨h2_2, h2_1, h2_imp, h2_ae_nn, h2_imp_eq, h2_mass⟩ := mem_admissibleSet_iff.mp h2_adm
  let ωc : E2 → ℝ := ωc₁ + ωc₂
  have hωc_adm : ωc ∈ admissibleSet (α₁ + β₁) ν := by
    rw [mem_admissibleSet_iff]
    refine ⟨h1_2.add h2_2, h1_1.add h2_1, ?_, ?_, ?_, ?_⟩
    · have hadd_imp : (fun x : E2 ↦ x 1 * ωc x) =
          fun x ↦ x 1 * ωc₁ x + x 1 * ωc₂ x := by
        ext x; simp [ωc, mul_add]
      rw [hadd_imp]
      exact h1_imp.add h2_imp
    · exact Eventually.of_forall fun x ↦ add_nonneg (hωc₁_nn x) (hωc₂_nn x)
    · rw [impulseHalfPlane_def]
      have hadd_imp : (fun x : E2 ↦ x 1 * ωc x) =
          fun x ↦ x 1 * ωc₁ x + x 1 * ωc₂ x := by
        ext x; simp [ωc, mul_add]
      rw [hadd_imp, integral_add h1_imp h2_imp, ← impulseHalfPlane_def, ← impulseHalfPlane_def,
        h1_imp_eq, h2_imp_eq]
    · rw [show ωc = fun x ↦ ωc₁ x + ωc₂ x from rfl,
        integral_add (memLp_one_iff_integrable.mp h1_1) (memLp_one_iff_integrable.mp h2_1)]
      linarith
  have hsq_add : (∫ x in PDE.upperHalfPlane, (ωc x) ^ 2) =
      (∫ x in PDE.upperHalfPlane, (ωc₁ x) ^ 2) + ∫ x in PDE.upperHalfPlane, (ωc₂ x) ^ 2 := by
    rw [← integral_add h1_2.integrable_sq h2_2.integrable_sq]
    refine setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ ?_
    dsimp only [ωc, Pi.add_apply]
    have hm := hmul_zero x
    nlinarith
  have hE_add : qgswEnergy lam ωc = qgswEnergy lam ωc₁ + qgswEnergy lam ωc₂ +
      ∫ x in PDE.upperHalfPlane, ωc₁ x * PDE.besselPotentialHalfPlane ωc₂ x := by
    rw [qgswEnergy_apply, qgswEnergy_apply, qgswEnergy_apply,
      PDE.besselKineticEnergy_add h1_1 h1_2 h2_1 h2_2, hsq_add]
    ring
  have hcross_pos : 0 < ∫ x in PDE.upperHalfPlane, ωc₁ x * PDE.besselPotentialHalfPlane ωc₂ x :=
    integral_mul_besselPotentialHalfPlane_pos_of_impulse_pos hα₁ hβ₁ h1_ae_nn h2_ae_nn
      h1_1 h2_1 h2_2 h1_imp_eq h2_imp_eq
  obtain ⟨-, hbdd_sum, -, -⟩ := supEnergy_pos_and_le hlam (add_pos hα₁ hβ₁) hν
  have hωc_le_sup : qgswEnergy lam ωc ≤ supEnergy (α₁ + β₁) ν lam := by
    rw [supEnergy_def]
    exact le_csSup hbdd_sum ⟨ωc, hωc_adm, rfl⟩
  have hsup_mono : supEnergy (α₁ + β₁) ν lam ≤ supEnergy μ ν lam := by
    rcases hμ_sum.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (supEnergy_strictMono_mu hlam hν (add_pos hα₁ hβ₁) hlt).le
  linarith

end Papers.arxiv_2206_02174

end
