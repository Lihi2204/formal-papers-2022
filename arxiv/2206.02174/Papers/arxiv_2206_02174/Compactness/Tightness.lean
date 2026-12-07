module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v2),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Compactness.TightnessAux
public import Papers.arxiv_2206_02174.Compactness.Vanishing
public import Papers.arxiv_2206_02174.Multiplier

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Section 5: Tightness to Strong `L²(Π)` and Weighted `L¹(Π)` Convergence

Formalizes Step 3 (compactness / impulse tightness) of the proof of Theorem `5.1` (`\label{lm4.1}`)
in Section 5 (`\label{sect4}`) of Shanfa Lai, Guolin Qin, and Weicheng Zhan, *Existence and
Stability of the Lamb Dipoles for the Quasi-Geostrophic Shallow-Water Equations*
(`main.tex`, `arXiv:2206.02174v2`), proved under standard Lean
axioms, and re-exports `Compactness.TightnessAux`:

1. **Kinetic-energy sequential continuity under impulse tightness**
   (`tendsto_besselKineticEnergy_of_weak_tight`, equation `(5.11)` / `\label{4.11}`, lines
   1318–1341): combines weak-`L²(Π)` local Green quadratic continuity on `Π ∩ B_R(0)`
   (`tendsto_local_green_quadratic_of_weak`), monotone/dominated exhaustion on `Π ∩ B_L(0)` as
   `L → ∞`, and the `1 / M` height-split exterior tail bound (`exists_eps_subset_potential_lt`)
   to prove `PDE.besselKineticEnergy (ωSeq j) → PDE.besselKineticEnergy ωLim`.
2. **Strong `L²(Π)` and `x₂ L¹(Π)` subconvergence onto `maximizerSet μ ν lam`**
   (`exists_maximizer_tendsto_of_impulse_tight`, lines 1255–1317): upgrades weak `L²(Π)`
   convergence via `qgswEnergy` convergence (`‖u (ψ j)‖ → ‖uLim‖` in the Hilbert space `L²(Π)`) to
   strong `L²(Π)` convergence onto `ωLim ∈ maximizerSet μ ν lam`, and combines Cauchy–Schwarz on
   `Π ∩ B_R(0)` with uniform exterior `x₂`-impulse tails to establish `x₂ (ω̃_{ψ_j} - ωLim) → 0` in
   `L¹(Π)`.

## Main declarations

* `Papers.«arxiv-2206.02174».tendsto_besselKineticEnergy_of_weak_tight`: equation `(5.11)`
  (`\label{4.11}`) in Theorem `5.1`, Step 3.
* `Papers.«arxiv-2206.02174».exists_maximizer_tendsto_of_impulse_tight`: Theorem `5.1`, Step 3,
  deducing strong `L²(Π)` and `x₂`-weighted `L¹(Π)` subconvergence up to horizontal translations
  onto `maximizerSet μ ν lam` from impulse tightness.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v2`, Section 5 / `\label{sect4}`):
  - Proof of Theorem `5.1` (`\label{lm4.1}`), Step 3 (lines 1255–1342):
    `tendsto_besselKineticEnergy_of_weak_tight`, `exists_maximizer_tendsto_of_impulse_tight`.

## Formalization notes

* Section 5, equation `(5.8)` (`\label{4.8}`) and line 1293 (`main.tex` lines 1257 and 1293,
  `arXiv:2206.02174v2`): inherits from Lemma `5.2(i)` (`\label{lm4.2}`) the eventual (`∀ᶠ k in
  atTop`) interior impulse lower bound `μ - ε ≤ ∫_{Π ∩ B_R(y_k)} x₂ ω_k dx` together with the
  uniform (`∀ k`) exterior tail bound `∫_{Π \ B_R(y_k)} x₂ ω_k dx ≤ ε`; see
  `Papers/arxiv-2206.02174/Compactness/Lions.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Kinetic-Energy Continuity Under Weak `L²(Π)` Convergence and Impulse Tightness -/

/-- If an almost-everywhere nonnegative sequence `ωSeq` uniformly bounded in `L¹(Π)` (`≤ ν`) and
`L²(Π)` (`≤ C`) has uniformly small exterior `x₂`-impulse tails outside balls around `0` and
converges weakly in `L²(Π)` to `uLim` (with `uLim ∈ L¹(Π)` and `0 ≤ uLim` a.e.), then
`PDE.besselKineticEnergy (ωSeq j)` converges to `PDE.besselKineticEnergy (uLim : E2 → ℝ)`. -/
theorem tendsto_besselKineticEnergy_of_weak_tight
    {ωSeq : ℕ → E2 → ℝ} {u : ℕ → Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    {uLim : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)} {ν C : ℝ}
    (hν : 0 < ν)
    (hω0 : ∀ j, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ωSeq j x)
    (hω1 : ∀ j, MemLp (ωSeq j) 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : ∀ j, MemLp (ωSeq j) 2 (volume.restrict PDE.upperHalfPlane))
    (himp : ∀ j, IntegrableOn (fun x ↦ x 1 * ωSeq j x) PDE.upperHalfPlane volume)
    (hmass : ∀ j, (∫ x in PDE.upperHalfPlane, ωSeq j x) ≤ ν)
    (hL2 : ∀ j, (eLpNorm (ωSeq j) 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ C)
    (hu_coe : ∀ j, (u j : E2 → ℝ) =ᵐ[volume.restrict PDE.upperHalfPlane] ωSeq j)
    (hu_weak : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) (u j))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) uLim)))
    (hLim1 : MemLp (uLim : E2 → ℝ) 1 (volume.restrict PDE.upperHalfPlane))
    (hLim_nn : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ (uLim : E2 → ℝ) x)
    (hext_tail : ∀ ε > 0, ∃ R > 0,
      ∀ j, ∫ x in PDE.upperHalfPlane \ Metric.ball (0 : E2) R, x 1 * ωSeq j x ≤ ε) :
    Tendsto (fun j ↦ PDE.besselKineticEnergy (ωSeq j)) atTop
      (𝓝 (PDE.besselKineticEnergy (uLim : E2 → ℝ))) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let ωLim : E2 → ℝ := (uLim : E2 → ℝ)
  have hωLim2 : MemLp ωLim 2 μU := Lp.memLp uLim
  have hloc_congr : ∀ (R : ℝ) (j : ℕ),
      (∫ x in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R,
        ∫ y in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R,
          (u j : E2 → ℝ) x * PDE.besselGreenHalfPlane x y * (u j : E2 → ℝ) y) =
      ∫ x in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R,
        ∫ y in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R,
          ωSeq j x * PDE.besselGreenHalfPlane x y * ωSeq j y := fun R j ↦ by
    let B_R : Set E2 := PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R
    have hBm : MeasurableSet B_R := PDE.measurableSet_upperHalfPlane.inter measurableSet_ball
    have hBR_inter : B_R ∩ PDE.upperHalfPlane = B_R := inter_eq_left.mpr inter_subset_left
    have hle_B : volume.restrict B_R ≤ μU := by
      dsimp only [μU]; rw [← hBR_inter, ← Measure.restrict_restrict hBm]
      exact Measure.restrict_le_self
    have hae_B : (u j : E2 → ℝ) =ᵐ[volume.restrict B_R] ωSeq j :=
      (hu_coe j).filter_mono (ae_mono hle_B)
    exact integral_congr_ae (hae_B.mono fun x hx ↦
      integral_congr_ae (hae_B.mono fun y hy ↦ by dsimp only; rw [hx, hy]))
  let F_lim : E2 × E2 → ℝ := fun p ↦ ωLim p.1 * PDE.besselGreenHalfPlane p.1 p.2 * ωLim p.2
  have hF_lim_int : Integrable F_lim (μU.prod μU) :=
    integrable_besselGreenHalfPlane_prod hLim1 hωLim2
  have hball_lim : Tendsto
      (fun N : ℕ ↦ (1 / 2 : ℝ) *
        ∫ x in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) (N : ℝ),
          ∫ y in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) (N : ℝ),
            ωLim x * PDE.besselGreenHalfPlane x y * ωLim y)
      atTop (𝓝 (PDE.besselKineticEnergy ωLim)) := by
    let B : ℕ → Set E2 := fun N ↦ PDE.upperHalfPlane ∩ Metric.ball (0 : E2) (N : ℝ)
    have hBm : ∀ N, MeasurableSet (B N) := fun _ ↦
      PDE.measurableSet_upperHalfPlane.inter measurableSet_ball
    have hdom : Tendsto
        (fun N : ℕ ↦ ∫ p, (B N ×ˢ B N).indicator F_lim p ∂(μU.prod μU))
        atTop (𝓝 (∫ p, F_lim p ∂(μU.prod μU))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖F_lim p‖)
        (Eventually.of_forall fun N ↦
          hF_lim_int.aestronglyMeasurable.indicator ((hBm N).prod (hBm N)))
        (Eventually.of_forall fun N ↦ Eventually.of_forall fun p ↦ norm_indicator_le_norm_self _ _)
        hF_lim_int.norm ?_
      have hU_mem : ∀ᵐ x ∂μU, x ∈ PDE.upperHalfPlane :=
        ae_restrict_mem PDE.measurableSet_upperHalfPlane
      filter_upwards [(Measure.quasiMeasurePreserving_fst.ae hU_mem).and
        (Measure.quasiMeasurePreserving_snd.ae hU_mem)] with ⟨x, y⟩ ⟨hxU, hyU⟩
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max ‖x‖ ‖y‖)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hlt : max ‖x‖ ‖y‖ < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hN)
      have hxB : x ∈ B N := ⟨hxU, by simpa [mem_ball_zero_iff] using (le_max_left _ _).trans_lt hlt⟩
      have hyB : y ∈ B N :=
        ⟨hyU, by simpa [mem_ball_zero_iff] using (le_max_right _ _).trans_lt hlt⟩
      exact (indicator_of_mem (Set.mk_mem_prod hxB hyB) F_lim).symm
    have hrep_N : ∀ N : ℕ,
        (∫ x in B N, ∫ y in B N, ωLim x * PDE.besselGreenHalfPlane x y * ωLim y) =
          ∫ p, (B N ×ˢ B N).indicator F_lim p ∂(μU.prod μU) := fun N ↦ by
      have hBN_inter : B N ∩ PDE.upperHalfPlane = B N := inter_eq_left.mpr inter_subset_left
      have hrestr : μU.restrict (B N) = volume.restrict (B N) := by
        dsimp only [μU]; rw [Measure.restrict_restrict (hBm N), hBN_inter]
      have hi := hF_lim_int.indicator ((hBm N).prod (hBm N))
      rw [integrable_indicator_iff ((hBm N).prod (hBm N)), IntegrableOn] at hi
      change Integrable F_lim ((μU.prod μU).restrict (B N ×ˢ B N)) at hi
      rw [← Measure.prod_restrict, hrestr] at hi
      rw [integral_indicator ((hBm N).prod (hBm N)), ← Measure.prod_restrict, hrestr,
        integral_prod _ hi]
    have hhalf := hdom.const_mul (1 / 2 : ℝ)
    rw [← besselKineticEnergy_eq_half_prod_integral hLim1 hωLim2] at hhalf
    exact hhalf.congr fun N ↦ by rw [← hrep_N N]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨N, hN_ev⟩ := (hball_lim.eventually
    (eventually_gt_nhds (by linarith : PDE.besselKineticEnergy ωLim - δ / 2 <
      PDE.besselKineticEnergy ωLim))).exists
  let B_N : Set E2 := PDE.upperHalfPlane ∩ Metric.ball (0 : E2) (N : ℝ)
  have hBN_m : MeasurableSet B_N := PDE.measurableSet_upperHalfPlane.inter measurableSet_ball
  have hloc_N := (tendsto_local_green_quadratic_of_weak hBN_m inter_subset_left inter_subset_right
    hu_weak).const_mul (1 / 2 : ℝ)
  have hev_lb : ∀ᶠ j in atTop,
      PDE.besselKineticEnergy ωLim - δ < PDE.besselKineticEnergy (ωSeq j) := by
    filter_upwards [(Metric.tendsto_nhds.mp hloc_N) (δ / 2) (half_pos hδ)] with j hj
    rw [Real.dist_eq, ← mul_sub, hloc_congr (N : ℝ) j, mul_sub] at hj
    have h1 := neg_lt_of_abs_lt hj
    have h2 := (besselKineticEnergy_subset_bounds (hω0 j) (hω1 j) (hω2 j) hBN_m
      inter_subset_left).2.1
    linarith [hN_ev, h1, h2]
  obtain ⟨ε, hε_pos, htail_lt⟩ := exists_eps_subset_potential_lt (C := C) hν
    (by positivity : 0 < 2 * δ / 3)
  obtain ⟨R, _, hR_ext⟩ := hext_tail ε hε_pos
  let B_R : Set E2 := PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R
  let A_R : Set E2 := PDE.upperHalfPlane \ B_R
  have hBR_m : MeasurableSet B_R := PDE.measurableSet_upperHalfPlane.inter measurableSet_ball
  have hAR_m : MeasurableSet A_R := PDE.measurableSet_upperHalfPlane.diff hBR_m
  have hAR_eq : A_R = PDE.upperHalfPlane \ Metric.ball (0 : E2) R := by ext x; simp [A_R, B_R]
  have hloc_R := (tendsto_local_green_quadratic_of_weak hBR_m inter_subset_left inter_subset_right
    hu_weak).const_mul (1 / 2 : ℝ)
  have hLim_BR_le := (besselKineticEnergy_subset_bounds hLim_nn hLim1 hωLim2 hBR_m
    inter_subset_left).2.1
  have hev_ub : ∀ᶠ j in atTop,
      PDE.besselKineticEnergy (ωSeq j) < PDE.besselKineticEnergy ωLim + δ := by
    filter_upwards [(Metric.tendsto_nhds.mp hloc_R) (δ / 3) (by positivity)] with j hj
    rw [Real.dist_eq, ← mul_sub, hloc_congr R j, mul_sub] at hj
    have hloc_lt := lt_of_abs_lt hj
    have hub_j := (besselKineticEnergy_subset_bounds (hω0 j) (hω1 j) (hω2 j) hBR_m
      inter_subset_left).2.2
    have hrem_lt := htail_lt (hω0 j) (hω1 j) (hω2 j) ((himp j).mono_set Set.sdiff_subset) hAR_m
      Set.sdiff_subset (hmass j) (hL2 j)
      (by change ∫ y in A_R, y 1 * ωSeq j y ≤ ε; rw [hAR_eq]; exact hR_ext j)
    linarith [hub_j, hloc_lt, hLim_BR_le, hrem_lt]
  filter_upwards [hev_lb, hev_ub] with j hlb hub
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Radon–Riesz Strong `L²(Π)` Upgrade, Weighted `L¹(Π)` Convergence, and Main Theorem -/

private lemma tendsto_norm_sub_zero_of_weak_and_norm_sq
    {u : ℕ → Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    {uLim : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    (hu_weak : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) (u j))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) uLim)))
    (hnorm_sq : Tendsto (fun j ↦ ‖u j‖ ^ 2) atTop (𝓝 (‖uLim‖ ^ 2))) :
    Tendsto (fun j ↦ ‖u j - uLim‖) atTop (𝓝 0) := by
  have hinner : Tendsto (fun j ↦ ⟪uLim, u j⟫_ℝ) atTop (𝓝 (‖uLim‖ ^ 2)) := by
    have heval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak (innerSL ℝ uLim)
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using heval
  have hsub_sq : Tendsto (fun j ↦ ‖u j - uLim‖ ^ 2) atTop (𝓝 0) := by
    have hrew : (fun j ↦ ‖u j - uLim‖ ^ 2) =
        fun j ↦ ‖u j‖ ^ 2 - 2 * ⟪uLim, u j⟫_ℝ + ‖uLim‖ ^ 2 := by
      ext j; rw [norm_sub_sq_real, real_inner_comm]
    rw [hrew]
    have ht := (hnorm_sq.sub (hinner.const_mul 2)).add (tendsto_const_nhds (x := ‖uLim‖ ^ 2))
    have hz : ‖uLim‖ ^ 2 - 2 * ‖uLim‖ ^ 2 + ‖uLim‖ ^ 2 = 0 := by ring
    rwa [hz] at ht
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsub_sq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun j ↦ Real.sqrt_sq (norm_nonneg _)

private lemma integral_mul_le_eLpNorm_two_mul_local {g f : E2 → ℝ}
    (hg : MemLp g 2 (volume.restrict PDE.upperHalfPlane))
    (hf : MemLp f 2 (volume.restrict PDE.upperHalfPlane)) :
    ∫ y in PDE.upperHalfPlane, g y * f y ≤
      (eLpNorm g 2 (volume.restrict PDE.upperHalfPlane)).toReal *
        (eLpNorm f 2 (volume.restrict PDE.upperHalfPlane)).toReal := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hle : ‖∫ y, g y * f y ∂μU‖ₑ ≤ eLpNorm g 2 μU * eLpNorm f 2 μU := by
    calc ‖∫ y, g y * f y ∂μU‖ₑ
        ≤ ∫⁻ y, ‖g y * f y‖ₑ ∂μU := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y, ‖g y‖ₑ * ‖f y‖ₑ ∂μU := lintegral_congr fun y ↦ eNorm_mul _ _
      _ ≤ (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μU) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μU) ^ (1 / 2 : ℝ) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μU Real.HolderConjugate.two_two
            hg.aestronglyMeasurable.eNorm hf.aestronglyMeasurable.eNorm
      _ = eLpNorm g 2 μU * eLpNorm f 2 μU := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hg.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
            ENNReal.ofNat_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_ne_top hf.eLpNorm_ne_top) hle
  rw [toReal_eNorm, ENNReal.toReal_mul] at htr
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le htr)

private lemma tendsto_weighted_l1_of_strong_l2_and_tight
    {ωSeq : ℕ → E2 → ℝ} {ωLim : E2 → ℝ}
    (hω0 : ∀ j, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ωSeq j x)
    (hω2 : ∀ j, MemLp (ωSeq j) 2 (volume.restrict PDE.upperHalfPlane))
    (himp : ∀ j, IntegrableOn (fun x ↦ x 1 * ωSeq j x) PDE.upperHalfPlane volume)
    (hLim_nn : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ωLim x)
    (hLim2 : MemLp ωLim 2 (volume.restrict PDE.upperHalfPlane))
    (himp_Lim : IntegrableOn (fun x ↦ x 1 * ωLim x) PDE.upperHalfPlane volume)
    (hstrong : Tendsto
      (fun j ↦ (eLpNorm (ωSeq j - ωLim) 2 (volume.restrict PDE.upperHalfPlane)).toReal)
      atTop (𝓝 0))
    (htails : ∀ ε > 0, ∃ R > 0,
      (∀ j, ∫ x in PDE.upperHalfPlane \ Metric.ball (0 : E2) R, x 1 * ωSeq j x ≤ ε) ∧
      ∫ x in PDE.upperHalfPlane \ Metric.ball (0 : E2) R, x 1 * ωLim x ≤ ε) :
    Tendsto
      (fun j ↦ eLpNorm (fun x ↦ x 1 * (ωSeq j x - ωLim x)) 1 (volume.restrict PDE.upperHalfPlane))
      atTop (𝓝 0) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have htend_real : Tendsto
      (fun j ↦ ∫ x in PDE.upperHalfPlane, |x 1 * (ωSeq j x - ωLim x)|) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨R, _, hR_ext, hLim_ext⟩ := htails (δ / 4) (by positivity)
    let B_R : Set E2 := PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R
    let A_R : Set E2 := PDE.upperHalfPlane \ Metric.ball (0 : E2) R
    have hBR_m : MeasurableSet B_R := PDE.measurableSet_upperHalfPlane.inter measurableSet_ball
    have hAR_m : MeasurableSet A_R := PDE.measurableSet_upperHalfPlane.diff measurableSet_ball
    let g : E2 → ℝ := B_R.indicator (fun x : E2 ↦ x 1)
    have hg2 : MemLp g 2 μU := memLp_indicator_snd_ball R
    have hcs_tend : Tendsto
        (fun j ↦ (eLpNorm g 2 μU).toReal * (eLpNorm (ωSeq j - ωLim) 2 μU).toReal) atTop (𝓝 0) := by
      have hm := hstrong.const_mul (eLpNorm g 2 μU).toReal
      rwa [mul_zero] at hm
    filter_upwards [hcs_tend.eventually (eventually_lt_nhds (half_pos hδ))] with j hj_lt
    have hint_diff : IntegrableOn (fun x ↦ |x 1 * (ωSeq j x - ωLim x)|)
        PDE.upperHalfPlane volume := by
      have hsub : IntegrableOn (fun x ↦ x 1 * ωSeq j x - x 1 * ωLim x)
          PDE.upperHalfPlane volume := (himp j).sub himp_Lim
      exact (show IntegrableOn _ PDE.upperHalfPlane volume from hsub.norm).congr_fun
        (fun x _ ↦ by dsimp only; rw [Real.norm_eq_abs, ← mul_sub])
        PDE.measurableSet_upperHalfPlane
    have hdisj : Disjoint B_R A_R := Set.disjoint_left.mpr fun _ hxB hxA ↦ hxA.2 hxB.2
    have hsplit : (∫ x in PDE.upperHalfPlane, |x 1 * (ωSeq j x - ωLim x)|) =
        (∫ x in B_R, |x 1 * (ωSeq j x - ωLim x)|) +
          (∫ x in A_R, |x 1 * (ωSeq j x - ωLim x)|) := by
      conv_lhs => rw [← Set.inter_union_sdiff PDE.upperHalfPlane (Metric.ball (0 : E2) R)]
      exact setIntegral_union hdisj hAR_m (hint_diff.mono_set inter_subset_left)
        (hint_diff.mono_set Set.sdiff_subset)
    have hBR_le : (∫ x in B_R, |x 1 * (ωSeq j x - ωLim x)|) ≤
        (eLpNorm g 2 μU).toReal * (eLpNorm (ωSeq j - ωLim) 2 μU).toReal := by
      let f_j : E2 → ℝ := fun x ↦ |ωSeq j x - ωLim x|
      have hfj2 : MemLp f_j 2 μU := ((hω2 j).sub hLim2).abs
      have hfj_norm : (eLpNorm f_j 2 μU).toReal = (eLpNorm (ωSeq j - ωLim) 2 μU).toReal := by
        have hfn_eq : f_j = fun x ↦ ‖(ωSeq j - ωLim) x‖ := by ext x; simp [f_j, Real.norm_eq_abs]
        rw [hfn_eq, eLpNorm_norm _ ((hω2 j).sub hLim2).aestronglyMeasurable]
      have hBR_inter : B_R ∩ PDE.upperHalfPlane = B_R := inter_eq_left.mpr inter_subset_left
      have hrew_BR : (∫ x in PDE.upperHalfPlane, g x * f_j x) =
          ∫ x in B_R, |x 1 * (ωSeq j x - ωLim x)| := by
        have hfn : (fun x ↦ g x * f_j x) =
            B_R.indicator (fun x ↦ |x 1 * (ωSeq j x - ωLim x)|) := by
          ext x; by_cases hxB : x ∈ B_R
          · simp [g, f_j, hxB, abs_mul, abs_of_pos (PDE.mem_upperHalfPlane_iff.mp hxB.1)]
          · simp [g, hxB]
        rw [hfn, integral_indicator hBR_m, Measure.restrict_restrict hBR_m, hBR_inter]
      rw [← hrew_BR, ← hfj_norm]
      exact integral_mul_le_eLpNorm_two_mul_local hg2 hfj2
    have hAR_le : (∫ x in A_R, |x 1 * (ωSeq j x - ωLim x)|) ≤ δ / 2 := by
      have hae_tri : ∀ᵐ x ∂volume.restrict A_R,
          |x 1 * (ωSeq j x - ωLim x)| ≤ x 1 * ωSeq j x + x 1 * ωLim x := by
        filter_upwards [ae_restrict_mem hAR_m,
          ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset (hω0 j),
          ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hLim_nn] with x hx hx1_nn hx2_nn
        have hx_pos : 0 ≤ x 1 := (PDE.mem_upperHalfPlane_iff.mp hx.1).le
        rw [mul_sub]
        calc |x 1 * ωSeq j x - x 1 * ωLim x|
            ≤ |x 1 * ωSeq j x| + |x 1 * ωLim x| := abs_sub _ _
          _ = x 1 * ωSeq j x + x 1 * ωLim x := by
              rw [abs_of_nonneg (mul_nonneg hx_pos hx1_nn),
                abs_of_nonneg (mul_nonneg hx_pos hx2_nn)]
      have hi1 := (himp j).mono_set (Set.sdiff_subset : A_R ⊆ PDE.upperHalfPlane)
      have hi2 := himp_Lim.mono_set (Set.sdiff_subset : A_R ⊆ PDE.upperHalfPlane)
      calc ∫ x in A_R, |x 1 * (ωSeq j x - ωLim x)|
          ≤ ∫ x in A_R, (x 1 * ωSeq j x + x 1 * ωLim x) :=
            integral_mono_ae (hint_diff.mono_set Set.sdiff_subset) (hi1.add hi2) hae_tri
        _ = (∫ x in A_R, x 1 * ωSeq j x) + (∫ x in A_R, x 1 * ωLim x) := integral_add hi1 hi2
        _ ≤ δ / 4 + δ / 4 := add_le_add (hR_ext j) hLim_ext
        _ = δ / 2 := by ring
    have hnn_int : 0 ≤ ∫ x in PDE.upperHalfPlane, |x 1 * (ωSeq j x - ωLim x)| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_int, hsplit]
    linarith [hBR_le, hj_lt, hAR_le]
  have hof := (ENNReal.continuous_ofReal.tendsto 0).comp htend_real
  rw [ENNReal.ofReal_zero] at hof
  refine hof.congr fun j ↦ ?_
  let d : E2 → ℝ := fun x ↦ x 1 * (ωSeq j x - ωLim x)
  change ENNReal.ofReal (∫ x in PDE.upperHalfPlane, |d x|) = eLpNorm d 1 μU
  have hd_int : Integrable d μU :=
    ((himp j).sub himp_Lim).congr_fun (fun x _ ↦ (mul_sub _ _ _).symm)
      PDE.measurableSet_upperHalfPlane
  have hd1 : MemLp d 1 μU := memLp_one_iff_integrable.mpr hd_int
  have htr : (eLpNorm d 1 μU).toReal = ∫ x in PDE.upperHalfPlane, |d x| := by
    rw [← eLpNorm_norm d hd1.aestronglyMeasurable]
    exact eLpNorm_one_toReal_eq_integral hd1.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
  rw [← htr, ENNReal.ofReal_toReal hd1.eLpNorm_ne_top]

/-- If a nonnegative sequence `ω_k ∈ L¹(Π) ∩ L²(Π)` with uniformly bounded `L¹(Π)` mass `≤ ν` and
`L²(Π)` norm `≤ C` has half-plane impulse converging to `μ > 0`, QGSW energy `qgswEnergy lam (ω_k)`
converging to `supEnergy μ ν lam` (`1 < lam`, `0 < ν`), and impulse tight around centers
`y_k ∈ PDE.upperHalfPlane`, then up to horizontal translations `horizTranslate (c j)` a strictly
increasing subsequence `ψ` converges strongly in both `L²(Π)` and `x₂`-weighted `L¹(Π)` to a
maximizer `ωLim ∈ maximizerSet μ ν lam`. -/
theorem exists_maximizer_tendsto_of_impulse_tight
    {ω : ℕ → E2 → ℝ} {lam μ ν C : ℝ}
    (hlam : 1 < lam) (hμ : 0 < μ) (hν : 0 < ν)
    (hω0 : ∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω k x)
    (hωLp : ∀ k, MemLp (ω k) 1 (volume.restrict PDE.upperHalfPlane) ∧
      MemLp (ω k) 2 (volume.restrict PDE.upperHalfPlane))
    (himp : ∀ k, IntegrableOn (fun x ↦ x 1 * ω k x) PDE.upperHalfPlane volume)
    (hmass : ∀ k, (∫ x in PDE.upperHalfPlane, ω k x) ≤ ν)
    (hL2 : ∀ k, (eLpNorm (ω k) 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ C)
    (himp_lim : Tendsto (fun k ↦ impulseHalfPlane (ω k)) atTop (𝓝 μ))
    (hE_lim : Tendsto (fun k ↦ qgswEnergy lam (ω k)) atTop (𝓝 (supEnergy μ ν lam)))
    (htight : ∃ y : ℕ → E2, (∀ k, y k ∈ PDE.upperHalfPlane) ∧
      ∀ ε > 0, ∃ R > 0,
        (∀ᶠ k in atTop,
          μ - ε ≤ ∫ x in PDE.upperHalfPlane ∩ Metric.ball (y k) R, x 1 * ω k x) ∧
        (∀ k, ∫ x in PDE.upperHalfPlane \ Metric.ball (y k) R, x 1 * ω k x ≤ ε)) :
    ∃ ωLim ∈ maximizerSet μ ν lam, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c : ℕ → ℝ,
      Tendsto (fun j ↦
        eLpNorm (horizTranslate (c j) (ω (ψ j)) - ωLim) 2
          (volume.restrict PDE.upperHalfPlane)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦
        eLpNorm (fun x ↦ x 1 * (horizTranslate (c j) (ω (ψ j)) x - ωLim x)) 1
          (volume.restrict PDE.upperHalfPlane)) atTop (𝓝 0) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨-, hbdd_S, -, -⟩ := supEnergy_pos_and_le hlam hμ hν
  set S : ℝ := supEnergy μ ν lam
  obtain ⟨y, hyU, htight_y⟩ := htight
  let ω₁ : ℕ → E2 → ℝ := fun k ↦ horizTranslate (y k 0) (ω k)
  have htr := fun k ↦
    horizTranslate_tightness_invariance lam (y k) (hω0 k) (hωLp k).1 (hωLp k).2 (himp k)
  have hω₁0 : ∀ k, ∀ᵐ x ∂μU, 0 ≤ ω₁ k x := fun k ↦ (htr k).1
  have hω₁1 : ∀ k, MemLp (ω₁ k) 1 μU := fun k ↦ (htr k).2.1
  have hω₁2 : ∀ k, MemLp (ω₁ k) 2 μU := fun k ↦ (htr k).2.2.1
  have himp₁ : ∀ k, IntegrableOn (fun x ↦ x 1 * ω₁ k x) PDE.upperHalfPlane volume :=
    fun k ↦ (htr k).2.2.2.2.2.1
  have hmass₁ : ∀ k, (∫ x in PDE.upperHalfPlane, ω₁ k x) ≤ ν :=
    fun k ↦ ((htr k).2.2.2.2.1).trans_le (hmass k)
  have hL2₁ : ∀ k, (eLpNorm (ω₁ k) 2 μU).toReal ≤ C :=
    fun k ↦ (congrArg ENNReal.toReal (htr k).2.2.2.1).trans_le (hL2 k)
  have himp₁_lim : Tendsto (fun k ↦ impulseHalfPlane (ω₁ k)) atTop (𝓝 μ) :=
    himp_lim.congr fun k ↦ ((htr k).2.2.2.2.2.2.1).symm
  have hE₁_lim : Tendsto (fun k ↦ qgswEnergy lam (ω₁ k)) atTop (𝓝 S) :=
    hE_lim.congr fun k ↦ ((htr k).2.2.2.2.2.2.2.1).symm
  have htight_z : ∀ ε > 0, ∃ R > 0,
      (∀ᶠ k in atTop,
        μ - ε ≤ ∫ x in PDE.upperHalfPlane ∩ Metric.ball (!₂[0, y k 1] : E2) R, x 1 * ω₁ k x) ∧
      (∀ k, ∫ x in PDE.upperHalfPlane \ Metric.ball (!₂[0, y k 1] : E2) R, x 1 * ω₁ k x ≤ ε) := by
    intro ε hε
    obtain ⟨R, hR_pos, hint_y, hext_y⟩ := htight_y ε hε
    refine ⟨R, hR_pos, ?_, fun k ↦ ?_⟩
    · filter_upwards [hint_y] with k hk; rwa [((htr k).2.2.2.2.2.2.2.2 R).1]
    · rw [((htr k).2.2.2.2.2.2.2.2 R).2]; exact hext_y k
  have htight0 := origin_tight_of_impulse_tight hlam hμ hν hyU hω₁0 hω₁1 hω₁2 himp₁
    hmass₁ hL2₁ himp₁_lim hE₁_lim htight_z
  let u : ℕ → Lp ℝ 2 μU := fun k ↦ (hω₁2 k).toLp (ω₁ k)
  have hu_coe : ∀ k, (u k : E2 → ℝ) =ᵐ[μU] ω₁ k := fun k ↦ (hω₁2 k).coeFn_toLp
  have hu_norm_eq : ∀ k, ‖u k‖ = (eLpNorm (ω₁ k) 2 μU).toReal := fun k ↦ by
    rw [Lp.norm_def, eLpNorm_congr_ae (hu_coe k)]
  obtain ⟨uLim, ψ, hψ, hu_weak⟩ :=
    exists_tendsto_subseq_toWeakSpace_lp_two fun k ↦ (hu_norm_eq k).trans_le (hL2₁ k)
  let ωLim : E2 → ℝ := (uLim : E2 → ℝ)
  have hωLim2 : MemLp ωLim 2 μU := Lp.memLp uLim
  have htight0_ψ : ∀ ε > 0, ∃ R > 0,
      (∀ᶠ j in atTop,
        μ - ε ≤ ∫ x in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R, x 1 * ω₁ (ψ j) x) ∧
      (∀ j, ∫ x in PDE.upperHalfPlane \ Metric.ball (0 : E2) R, x 1 * ω₁ (ψ j) x ≤ ε) := by
    intro ε hε
    obtain ⟨R, hR_pos, hR_int, hR_ext⟩ := htight0 ε hε
    exact ⟨R, hR_pos, hψ.tendsto_atTop.eventually hR_int, fun j ↦ hR_ext (ψ j)⟩
  obtain ⟨hωLim_adm, hωLim_tail⟩ := admissible_and_tail_of_weak_tight hν
    (fun j ↦ hω₁0 (ψ j)) (fun j ↦ hω₁1 (ψ j)) (fun j ↦ himp₁ (ψ j)) (fun j ↦ hmass₁ (ψ j))
    (himp₁_lim.comp hψ.tendsto_atTop) (fun j ↦ hu_coe (ψ j)) hu_weak htight0_ψ
  have hωLim_adm_parts := mem_admissibleSet_iff.mp hωLim_adm
  have hωLim1 : MemLp ωLim 1 μU := hωLim_adm_parts.2.1
  have himp_Lim : IntegrableOn (fun x ↦ x 1 * ωLim x) PDE.upperHalfPlane volume :=
    hωLim_adm_parts.2.2.1
  have hωLim_nn : ∀ᵐ x ∂μU, 0 ≤ ωLim x := hωLim_adm_parts.2.2.2.1
  have htend_kin : Tendsto (fun j ↦ PDE.besselKineticEnergy (ω₁ (ψ j))) atTop
      (𝓝 (PDE.besselKineticEnergy ωLim)) :=
    tendsto_besselKineticEnergy_of_weak_tight hν
      (fun j ↦ hω₁0 (ψ j)) (fun j ↦ hω₁1 (ψ j)) (fun j ↦ hω₁2 (ψ j)) (fun j ↦ himp₁ (ψ j))
      (fun j ↦ hmass₁ (ψ j)) (fun j ↦ hL2₁ (ψ j)) (fun j ↦ hu_coe (ψ j)) hu_weak hωLim1 hωLim_nn
      (fun ε hε ↦ let ⟨R, hR_pos, _, hR_ext⟩ := htight0_ψ ε hε; ⟨R, hR_pos, hR_ext⟩)
  have hnorm_sq_lim : Tendsto (fun j ↦ ‖u (ψ j)‖ ^ 2) atTop
      (𝓝 (2 * lam * (PDE.besselKineticEnergy ωLim - S))) := by
    have hrew : (fun j ↦ ‖u (ψ j)‖ ^ 2) =
        fun j ↦ 2 * lam * (PDE.besselKineticEnergy (ω₁ (ψ j)) - qgswEnergy lam (ω₁ (ψ j))) := by
      ext j
      rw [hu_norm_eq (ψ j), eLpNorm_two_toReal_sq_eq_integral_sq (hω₁2 (ψ j)), qgswEnergy_apply]
      field_simp [hlam_pos.ne']; ring
    rw [hrew]; exact (htend_kin.sub (hE₁_lim.comp hψ.tendsto_atTop)).const_mul (2 * lam)
  have hS_le_lim : S ≤ qgswEnergy lam ωLim := by
    have hnorm_rpow : Tendsto (fun j ↦ ‖u (ψ j)‖ ^ (2 : ℝ)) atTop
        (𝓝 (2 * lam * (PDE.besselKineticEnergy ωLim - S))) :=
      hnorm_sq_lim.congr fun j ↦ (Real.rpow_two ‖u (ψ j)‖).symm
    have hlsc := TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace (by norm_num : (1 : ℝ) ≤ 2)
      hu_weak
    rw [hnorm_rpow.liminf_eq, Real.rpow_two, Lp.norm_def,
      eLpNorm_two_toReal_sq_eq_integral_sq hωLim2] at hlsc
    rw [qgswEnergy_apply]
    have hdiv := mul_le_mul_of_nonneg_left hlsc (by positivity : (0 : ℝ) ≤ 1 / (2 * lam))
    have hrhs : (1 / (2 * lam)) * (2 * lam * (PDE.besselKineticEnergy ωLim - S)) =
        PDE.besselKineticEnergy ωLim - S := by field_simp [hlam_pos.ne']
    linarith
  have hS_eq : qgswEnergy lam ωLim = S := le_antisymm
    (by rw [show S = sSup (qgswEnergy lam '' admissibleSet μ ν) from supEnergy_def μ ν lam]
        exact le_csSup hbdd_S ⟨ωLim, hωLim_adm, rfl⟩)
    hS_le_lim
  have hωLim_max : ωLim ∈ maximizerSet μ ν lam := mem_maximizerSet_iff.mpr ⟨hωLim_adm, hS_eq⟩
  have hnorm_sq_uLim : Tendsto (fun j ↦ ‖u (ψ j)‖ ^ 2) atTop (𝓝 (‖uLim‖ ^ 2)) := by
    have heq_sq : 2 * lam * (PDE.besselKineticEnergy ωLim - S) = ‖uLim‖ ^ 2 := by
      rw [← hS_eq, qgswEnergy_apply, Lp.norm_def, eLpNorm_two_toReal_sq_eq_integral_sq hωLim2]
      field_simp [hlam_pos.ne']; ring
    rwa [heq_sq] at hnorm_sq_lim
  have hstrong_u : Tendsto (fun j ↦ ‖u (ψ j) - uLim‖) atTop (𝓝 0) :=
    tendsto_norm_sub_zero_of_weak_and_norm_sq hu_weak hnorm_sq_uLim
  let c : ℕ → ℝ := fun j ↦ y (ψ j) 0
  have hdiff_coe : ∀ j, ⇑(u (ψ j) - uLim) =ᵐ[μU] ω₁ (ψ j) - ωLim := fun j ↦ by
    filter_upwards [Lp.coeFn_sub (u (ψ j)) uLim, hu_coe (ψ j)] with x hx1 hx2
    dsimp only [Pi.sub_apply] at hx1 ⊢; rw [hx1, hx2]
  have hstrong_toReal : Tendsto
      (fun j ↦ (eLpNorm (ω₁ (ψ j) - ωLim) 2 μU).toReal) atTop (𝓝 0) :=
    hstrong_u.congr fun j ↦ by rw [Lp.norm_def, eLpNorm_congr_ae (hdiff_coe j)]
  have htend_L2 : Tendsto (fun j ↦
      eLpNorm (horizTranslate (c j) (ω (ψ j)) - ωLim) 2 μU) atTop (𝓝 0) := by
    have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hstrong_u
    rw [ENNReal.ofReal_zero] at hof
    refine hof.congr fun j ↦ ?_
    change ENNReal.ofReal ‖u (ψ j) - uLim‖ = eLpNorm (ω₁ (ψ j) - ωLim) 2 μU
    rw [← eLpNorm_congr_ae (hdiff_coe j), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (u (ψ j) - uLim))]
  have htend_wL1 : Tendsto (fun j ↦
      eLpNorm (fun x ↦ x 1 * (horizTranslate (c j) (ω (ψ j)) x - ωLim x)) 1 μU) atTop (𝓝 0) :=
    tendsto_weighted_l1_of_strong_l2_and_tight
      (fun j ↦ hω₁0 (ψ j)) (fun j ↦ hω₁2 (ψ j)) (fun j ↦ himp₁ (ψ j))
      hωLim_nn hωLim2 himp_Lim hstrong_toReal fun ε hε ↦ by
        obtain ⟨R, hR_pos, hR_int, hR_ext⟩ := htight0_ψ ε hε
        exact ⟨R, hR_pos, hR_ext, hωLim_tail hR_int⟩
  exact ⟨ωLim, hωLim_max, ψ, hψ, c, htend_L2, htend_wL1⟩

end Papers.arxiv_2206_02174

end
