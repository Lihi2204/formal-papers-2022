module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v2),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.MeasureTheory.Function.SteinerSymmetrization
public import Papers.arxiv_2206_02174.Defs

/-!
# Section 3: Potential Estimates, Spatial Decay, and Steiner Symmetrization

Formalizes the potential and kinetic-energy bounds, spatial infinity decay, horizontal Steiner
symmetrization properties, and Burton-type horizontal potential decay of Section 3 (`\label{sect2}`)
of Shanfa Lai, Guolin Qin, and Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations* (`main.tex`,
`arXiv:2206.02174v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2206.02174».lemma_3_1_potential_and_energy_le`: uniform `L^∞(Π)` potential bound
  and kinetic-energy bound for nonnegative `ω ∈ L¹(Π) ∩ L²(Π)`.
* `Papers.«arxiv-2206.02174».lemma_3_2_potential_tendsto_zero`: decay `𝒢 ω(x) → 0` as `‖x‖ → ∞` on
  `Π` for nonnegative `ω ∈ L¹(Π) ∩ L²(Π)`.
* `Papers.«arxiv-2206.02174».integrable_besselGreenHalfPlane_prod`,
  `Papers.«arxiv-2206.02174».besselKineticEnergy_eq_half_prod_integral`: product integrability and
  Fubini identity for `PDE.besselKineticEnergy` on `Π × Π`.
* `Papers.«arxiv-2206.02174».lemma_3_3_steiner_symmetrization`: horizontal Steiner symmetrization
  on `Π` preserving `Lˢ(Π)` norms (`s ∈ [1, 2]`) and `impulseHalfPlane` while nondecreasing
  `PDE.besselKineticEnergy` and `qgswEnergy`.
* `Papers.«arxiv-2206.02174».besselPotentialHalfPlane_decay_of_antitone_pos`,
  `Papers.«arxiv-2206.02174».lemma_3_4_steiner_potential_decay`: horizontal potential decay on
  `{x ∈ Π | 4 < |x₁|}` for horizontally even, `(0, ∞)`-nonincreasing or `IsSteinerSymmFirst`
  vorticities.
* `Papers.«arxiv-2206.02174».eLpNorm_one_toReal_eq_integral`,
  `Papers.«arxiv-2206.02174».eLpNorm_two_toReal_sq_eq_integral_sq`: `L¹(Π)` and `L²(Π)` norm-to-
  integral identities.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v2`, Section 3 / `\label{sect2}`):
  - Lemma `3.1` (`\label{lm2.1}`, equations `(3.2)`–`(3.3)` / `\label{2.1}`, `\label{2.3}`):
    `lemma_3_1_potential_and_energy_le`.
  - Lemma `3.2` (`\label{lm2.22}`, equation `(3.4)` / `\label{2.2}`):
    `lemma_3_2_potential_tendsto_zero`.
  - Lemma `3.3` (`\label{lm2.2}`, equation `(3.5)`): `lemma_3_3_steiner_symmetrization`.
  - Lemma `3.4` (`\label{lm2.3}`, equation `(3.6)` / `\label{2.5}`):
    `lemma_3_4_steiner_potential_decay`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private lemma upperHalfPlane_eq_snd_Ioi :
    PDE.upperHalfPlane = {x : E2 | x 1 ∈ Ioi (0 : ℝ)} :=
  PDE.upperHalfPlane_def

/-! ### 1. Basic `L^∞` / Kinetic-Energy Estimates and Spatial Decay (Lemmas 3.1–3.2) -/

/-- Uniform `L^∞(Π)` potential bound and kinetic-energy bound for nonnegative
`ω ∈ L¹(Π) ∩ L²(Π)`. -/
theorem lemma_3_1_potential_and_energy_le :
    ∃ C > 0, ∀ ω : E2 → ℝ,
      (∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω x) →
      MemLp ω 1 (volume.restrict PDE.upperHalfPlane) →
      MemLp ω 2 (volume.restrict PDE.upperHalfPlane) →
      (∀ x ∈ PDE.upperHalfPlane,
        |PDE.besselPotentialHalfPlane ω x| ≤
          C * (eLpNorm ω 1 (volume.restrict PDE.upperHalfPlane)).toReal ^ (1 / 2 : ℝ) *
            (eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane)).toReal ^ (1 / 2 : ℝ)) ∧
      PDE.besselKineticEnergy ω ≤
        C * (eLpNorm ω 1 (volume.restrict PDE.upperHalfPlane)).toReal ^ (3 / 2 : ℝ) *
          (eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane)).toReal ^ (1 / 2 : ℝ) :=
  PDE.exists_const_besselPotentialHalfPlane_le_and_energy_le

/-- For nonnegative `ω ∈ L¹(Π) ∩ L²(Π)`, the half-plane Bessel potential `𝒢 ω(x)` tends to `0` as
`‖x‖ → ∞` in `Π`. -/
theorem lemma_3_2_potential_tendsto_zero {ω : E2 → ℝ}
    (hω_nn : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω x)
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane)) :
    Tendsto (PDE.besselPotentialHalfPlane ω)
      (cocompact E2 ⊓ 𝓟 PDE.upperHalfPlane) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, _, hR⟩ := PDE.exists_norm_ge_abs_besselPotentialHalfPlane_lt hω1 hω2 ε hε
  have hnorm : Tendsto (fun x : E2 ↦ ‖x‖) (cocompact E2 ⊓ 𝓟 PDE.upperHalfPlane) atTop :=
    tendsto_norm_cocompact_atTop.mono_left inf_le_left
  have hmem : ∀ᶠ x : E2 in cocompact E2 ⊓ 𝓟 PDE.upperHalfPlane, x ∈ PDE.upperHalfPlane :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hx ↦ hx)
  filter_upwards [hnorm.eventually (eventually_ge_atTop R), hmem] with x hxR hxU
  have hnn : 0 ≤ PDE.besselPotentialHalfPlane ω x :=
    PDE.besselPotentialHalfPlane_nonneg hω_nn (PDE.mem_upperHalfPlane_iff.mp hxU).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact (le_abs_self _).trans_lt (hR x hxU hxR)

/-! ### 2. Horizontal Steiner Symmetrization and Potential Decay (Lemmas 3.3–3.4) -/

/-- `MemLp` interpolation between `L¹` and `L²`: if `ω ∈ L¹(μ) ∩ L²(μ)` and `s ∈ [1, 2]`, then
`ω ∈ Lˢ(μ)`. -/
private lemma memLp_of_mem_Icc_one_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ω : α → ℝ} (hω1 : MemLp ω 1 μ) (hω2 : MemLp ω 2 μ) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) :
    MemLp ω (ENNReal.ofReal s) μ := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs.1
  have hp0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs_pos).ne'
  have hptop : ENNReal.ofReal s ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hω1.aestronglyMeasurable,
    ENNReal.toReal_ofReal hs_pos.le]
  have hle : ∀ x : α, ‖ω x‖ₑ ^ s ≤ ‖ω x‖ₑ + ‖ω x‖ₑ ^ (2 : ℝ) := fun x ↦ by
    rcases le_or_gt ‖ω x‖ₑ 1 with hx | hx
    · calc ‖ω x‖ₑ ^ s ≤ ‖ω x‖ₑ ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_ge hx hs.1
        _ = ‖ω x‖ₑ := ENNReal.rpow_one _
        _ ≤ ‖ω x‖ₑ + ‖ω x‖ₑ ^ (2 : ℝ) := le_self_add
    · calc ‖ω x‖ₑ ^ s ≤ ‖ω x‖ₑ ^ (2 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hx.le hs.2
        _ = ‖ω x‖ₑ ^ (2 : ℝ) := rfl
        _ ≤ ‖ω x‖ₑ + ‖ω x‖ₑ ^ (2 : ℝ) := le_add_self
  have h1_lt : ∫⁻ x, ‖ω x‖ₑ ∂μ < (∞ : ℝ≥0∞) := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hω1.aestronglyMeasurable]
    exact hω1.eLpNorm_lt_top
  have h2_lt : ∫⁻ x, ‖ω x‖ₑ ^ (2 : ℝ) ∂μ < (∞ : ℝ≥0∞) := by
    have h := hω2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hω2.aestronglyMeasurable, ENNReal.toReal_ofNat] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / 2)).mp h
  have hsum_lt : ∫⁻ x, ‖ω x‖ₑ ^ s ∂μ < (∞ : ℝ≥0∞) :=
    (lintegral_mono hle).trans_lt ((lintegral_add_left' hω1.aestronglyMeasurable.eNorm _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨h1_lt, h2_lt⟩))
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hs_pos.le) hsum_lt.ne

/-- Product integrability of `(x, y) ↦ ω x * besselGreenHalfPlane x y * ω y` on `Π × Π` for
`ω ∈ L¹(Π) ∩ L²(Π)`. -/
theorem integrable_besselGreenHalfPlane_prod {ω : E2 → ℝ}
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane)) :
    Integrable (fun p : E2 × E2 ↦ ω p.1 * PDE.besselGreenHalfPlane p.1 p.2 * ω p.2)
      ((volume.restrict PDE.upperHalfPlane).prod (volume.restrict PDE.upperHalfPlane)) := by
  let μ : Measure E2 := volume.restrict PDE.upperHalfPlane
  let F : E2 × E2 → ℝ := fun p ↦ ω p.1 * PDE.besselGreenHalfPlane p.1 p.2 * ω p.2
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
    (hω1.aestronglyMeasurable.comp_fst.mul
      PDE.measurable_besselGreenHalfPlane.aestronglyMeasurable).mul
      hω1.aestronglyMeasurable.comp_snd
  refine ⟨hF_meas, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hF_meas.eNorm]
  set M : ℝ := (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
    (eLpNorm ω 1 μ).toReal ^ (1 / 2 : ℝ) * (eLpNorm ω 2 μ).toReal ^ (1 / 2 : ℝ)
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hae_x : ∀ᵐ x ∂μ, ∫⁻ y, ‖F (x, y)‖ₑ ∂μ ≤ ‖ω x‖ₑ * ENNReal.ofReal M := by
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hx
    have hx0 : 0 ≤ x 1 := (PDE.mem_upperHalfPlane_iff.mp hx).le
    have hω_abs1 : MemLp (fun y ↦ |ω y|) 1 μ := hω1.abs
    have hω_abs2 : MemLp (fun y ↦ |ω y|) 2 μ := hω2.abs
    have hpot := PDE.abs_besselPotentialHalfPlane_le hω_abs1 hω_abs2 hx0
    have hpot_nn : 0 ≤ PDE.besselPotentialHalfPlane (fun y ↦ |ω y|) x :=
      PDE.besselPotentialHalfPlane_nonneg (Eventually.of_forall fun y ↦ abs_nonneg _) hx0
    rw [abs_of_nonneg hpot_nn] at hpot
    have he1 : eLpNorm (fun y ↦ |ω y|) 1 μ = eLpNorm ω 1 μ :=
      eLpNorm_norm ω hω1.aestronglyMeasurable
    have he2 : eLpNorm (fun y ↦ |ω y|) 2 μ = eLpNorm ω 2 μ :=
      eLpNorm_norm ω hω2.aestronglyMeasurable
    rw [he1, he2] at hpot
    have hint_y := PDE.integrableOn_besselGreenHalfPlane_mul hω_abs1 hω_abs2 x
    have hae_nn : ∀ᵐ y ∂μ, 0 ≤ PDE.besselGreenHalfPlane x y * |ω y| := by
      filter_upwards [PDE.ae_besselGreenHalfPlane_nonneg hx0] with y hG
      exact mul_nonneg hG (abs_nonneg _)
    have hlint_eq : ∫⁻ y, ‖PDE.besselGreenHalfPlane x y * ω y‖ₑ ∂μ =
        ENNReal.ofReal (PDE.besselPotentialHalfPlane (fun y ↦ |ω y|) x) := by
      rw [PDE.besselPotentialHalfPlane_def, ofReal_integral_eq_lintegral_ofReal hint_y hae_nn]
      refine lintegral_congr_ae ?_
      filter_upwards [PDE.ae_besselGreenHalfPlane_nonneg hx0] with y hG
      rw [eNorm_mul, Real.eNorm_eq_ofReal hG, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_mul hG]
    have hpull : ∫⁻ y, ‖F (x, y)‖ₑ ∂μ =
        ‖ω x‖ₑ * ∫⁻ y, ‖PDE.besselGreenHalfPlane x y * ω y‖ₑ ∂μ := by
      have hint_orig := PDE.integrableOn_besselGreenHalfPlane_mul hω1 hω2 x
      have hcongr : ∀ y, ‖F (x, y)‖ₑ = ‖ω x‖ₑ * ‖PDE.besselGreenHalfPlane x y * ω y‖ₑ := fun y ↦ by
        dsimp only [F]; rw [mul_assoc, eNorm_mul]
      simp_rw [hcongr]
      exact lintegral_const_mul'' _ hint_orig.aestronglyMeasurable.eNorm
    rw [hpull, hlint_eq]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hpot) bot_le
  calc ∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ ∂μ ∂μ
      ≤ ∫⁻ x, ‖ω x‖ₑ * ENNReal.ofReal M ∂μ := lintegral_mono_ae hae_x
    _ = eLpNorm ω 1 μ * ENNReal.ofReal M := by
        rw [lintegral_mul_const'' _ hω1.aestronglyMeasurable.eNorm,
          eLpNorm_one_eq_lintegral_eNorm hω1.aestronglyMeasurable]
    _ < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top hω1.eLpNorm_lt_top ENNReal.ofReal_lt_top

/-- Product-measure representation of `PDE.besselKineticEnergy` on `Π × Π` for
`ω ∈ L¹(Π) ∩ L²(Π)`. -/
theorem besselKineticEnergy_eq_half_prod_integral {ω : E2 → ℝ}
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane)) :
    PDE.besselKineticEnergy ω =
      (1 / 2 : ℝ) * ∫ p, ω p.1 * PDE.besselGreenHalfPlane p.1 p.2 * ω p.2
        ∂((volume.restrict PDE.upperHalfPlane).prod (volume.restrict PDE.upperHalfPlane)) := by
  rw [integral_prod _ (integrable_besselGreenHalfPlane_prod hω1 hω2), PDE.besselKineticEnergy_def]
  congr 1
  refine setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ ?_
  rw [PDE.besselPotentialHalfPlane_def, ← integral_const_mul]
  exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun y _ ↦ by ring

/-- Horizontal Steiner symmetrization on `Π` produces a nonnegative, horizontally even,
`(0, ∞)`-nonincreasing function `ωStar` preserving all `Lˢ(Π)` norms for `s ∈ [1, 2]`, the `L¹(Π)`
mass, and the `x₂`-impulse `impulseHalfPlane`, while nondecreasing `PDE.besselKineticEnergy` and
`qgswEnergy lam`. -/
theorem lemma_3_3_steiner_symmetrization {ω : E2 → ℝ}
    (hω_nn : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω x)
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane))
    (himp : IntegrableOn (fun x ↦ x 1 * ω x) PDE.upperHalfPlane volume) :
    ∃ ωStar : E2 → ℝ,
      (∀ x, 0 ≤ ωStar x) ∧
      (∀ x₁ x₂, ωStar !₂[-x₁, x₂] = ωStar !₂[x₁, x₂]) ∧
      (∀ x₂ a b, 0 < a → a ≤ b → ωStar !₂[b, x₂] ≤ ωStar !₂[a, x₂]) ∧
      (∀ s ∈ Icc (1 : ℝ) 2,
        eLpNorm ωStar (ENNReal.ofReal s) (volume.restrict PDE.upperHalfPlane) =
          eLpNorm ω (ENNReal.ofReal s) (volume.restrict PDE.upperHalfPlane)) ∧
      MemLp ωStar 1 (volume.restrict PDE.upperHalfPlane) ∧
      MemLp ωStar 2 (volume.restrict PDE.upperHalfPlane) ∧
      (∫ x in PDE.upperHalfPlane, ωStar x) = (∫ x in PDE.upperHalfPlane, ω x) ∧
      (∫ x in PDE.upperHalfPlane, (ωStar x) ^ 2) = (∫ x in PDE.upperHalfPlane, (ω x) ^ 2) ∧
      IntegrableOn (fun x ↦ x 1 * ωStar x) PDE.upperHalfPlane volume ∧
      impulseHalfPlane ωStar = impulseHalfPlane ω ∧
      PDE.besselKineticEnergy ω ≤ PDE.besselKineticEnergy ωStar ∧
      ∀ lam : ℝ, qgswEnergy lam ω ≤ qgswEnergy lam ωStar := by
  let F : E2 → ℝ := PDE.upperHalfPlane.indicator (hω1.aestronglyMeasurable.mk ω)
  have hFm : Measurable F :=
    hω1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator
      PDE.measurableSet_upperHalfPlane
  have hF_ae : F =ᵐ[volume.restrict PDE.upperHalfPlane] ω := by
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane,
      hω1.aestronglyMeasurable.ae_eq_mk] with x hx hmk
    dsimp only [F]
    rw [indicator_of_mem hx, hmk.symm]
  let ωStar : E2 → ℝ := MeasureTheory.steinerSymmFirst F
  have hStar_ae : ωStar =ᵐ[volume.restrict PDE.upperHalfPlane]
      MeasureTheory.steinerSymmFirst ω := by
    have hF_ae' : F =ᵐ[volume.restrict {x : E2 | x 1 ∈ Ioi (0 : ℝ)}] ω := by
      rw [← upperHalfPlane_eq_snd_Ioi]; exact hF_ae
    rw [upperHalfPlane_eq_snd_Ioi]
    exact MeasureTheory.steinerSymmFirst_congr_ae_restrict (Ioi 0) hF_ae'
  have hswap : Measurable fun p : ℝ × ℝ ↦ (!₂[p.2, p.1] : E2) :=
    ((MeasurableEquiv.prodComm.trans MeasurableEquiv.finTwoArrow.symm).trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).measurable
  have hslice_m : ∀ x₂ : ℝ, AEMeasurable (fun t : ℝ ↦ F !₂[t, x₂]) volume := fun x₂ ↦
    (hFm.comp (hswap.comp (measurable_const.prodMk measurable_id))).aemeasurable
  have hω_nn' : 0 ≤ᵐ[volume.restrict {x : E2 | x 1 ∈ Ioi (0 : ℝ)}] ω := by
    rw [← upperHalfPlane_eq_snd_Ioi]; exact hω_nn
  have hω1' : MemLp ω 1 (volume.restrict {x : E2 | x 1 ∈ Ioi (0 : ℝ)}) := by
    rw [← upperHalfPlane_eq_snd_Ioi]; exact hω1
  have hω2' : MemLp ω 2 (volume.restrict {x : E2 | x 1 ∈ Ioi (0 : ℝ)}) := by
    rw [← upperHalfPlane_eq_snd_Ioi]; exact hω2
  have himp' : IntegrableOn (fun x ↦ x 1 * ω x) {x : E2 | x 1 ∈ Ioi (0 : ℝ)} volume := by
    rw [← upperHalfPlane_eq_snd_Ioi]; exact himp
  have hStar1 : MemLp ωStar 1 (volume.restrict PDE.upperHalfPlane) := by
    refine ( ?_ : MemLp (MeasureTheory.steinerSymmFirst ω) 1
      (volume.restrict PDE.upperHalfPlane)).ae_eq hStar_ae.symm
    rw [upperHalfPlane_eq_snd_Ioi]
    exact MeasureTheory.memLp_steinerSymmFirst le_rfl ENNReal.one_ne_top hω_nn' hω1'
  have hStar2 : MemLp ωStar 2 (volume.restrict PDE.upperHalfPlane) := by
    refine ( ?_ : MemLp (MeasureTheory.steinerSymmFirst ω) 2
      (volume.restrict PDE.upperHalfPlane)).ae_eq hStar_ae.symm
    rw [upperHalfPlane_eq_snd_Ioi]
    exact MeasureTheory.memLp_steinerSymmFirst one_le_two ENNReal.ofNat_ne_top hω_nn' hω2'
  have hs_norm : ∀ s ∈ Icc (1 : ℝ) 2,
      eLpNorm ωStar (ENNReal.ofReal s) (volume.restrict PDE.upperHalfPlane) =
        eLpNorm ω (ENNReal.ofReal s) (volume.restrict PDE.upperHalfPlane) := by
    intro s hs
    have hωs : MemLp ω (ENNReal.ofReal s) (volume.restrict {x : E2 | x 1 ∈ Ioi (0 : ℝ)}) :=
      memLp_of_mem_Icc_one_two hω1' hω2' hs
    have hp1 : 1 ≤ ENNReal.ofReal s := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hs.1
    rw [eLpNorm_congr_ae hStar_ae, upperHalfPlane_eq_snd_Ioi]
    exact MeasureTheory.eLpNorm_steinerSymmFirst hp1 ENNReal.ofReal_ne_top hω_nn' hωs
  have hint_eq : (∫ x in PDE.upperHalfPlane, ωStar x) = (∫ x in PDE.upperHalfPlane, ω x) := by
    rw [integral_congr_ae hStar_ae, upperHalfPlane_eq_snd_Ioi]
    exact MeasureTheory.setIntegral_steinerSymmFirst hω_nn' (memLp_one_iff_integrable.mp hω1')
  have hsq_eq : (∫ x in PDE.upperHalfPlane, (ωStar x) ^ 2) =
      (∫ x in PDE.upperHalfPlane, (ω x) ^ 2) := by
    have hsq_ae : (fun x ↦ (ωStar x) ^ 2) =ᵐ[volume.restrict PDE.upperHalfPlane]
        fun x ↦ (MeasureTheory.steinerSymmFirst ω x) ^ 2 :=
      hStar_ae.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae hsq_ae, upperHalfPlane_eq_snd_Ioi]
    exact MeasureTheory.setIntegral_sq_steinerSymmFirst hω_nn' hω2'
  have himp_Star : IntegrableOn (fun x ↦ x 1 * ωStar x) PDE.upperHalfPlane volume := by
    have hw_ae : (fun x : E2 ↦ x 1 * ωStar x) =ᵐ[volume.restrict PDE.upperHalfPlane]
        fun x ↦ x 1 * MeasureTheory.steinerSymmFirst ω x :=
      hStar_ae.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [IntegrableOn, integrable_congr hw_ae, ← IntegrableOn, upperHalfPlane_eq_snd_Ioi]
    exact MeasureTheory.integrableOn_weight_mul_steinerSymmFirst (w := id) measurableSet_Ioi
      (fun _ ht ↦ ht.le) hω_nn' himp'
  have himp_eq : impulseHalfPlane ωStar = impulseHalfPlane ω := by
    rw [impulseHalfPlane_def, impulseHalfPlane_def]
    have hw_ae : (fun x : E2 ↦ x 1 * ωStar x) =ᵐ[volume.restrict PDE.upperHalfPlane]
        fun x ↦ x 1 * MeasureTheory.steinerSymmFirst ω x :=
      hStar_ae.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae hw_ae, upperHalfPlane_eq_snd_Ioi]
    exact MeasureTheory.integral_weight_mul_steinerSymmFirst (w := id) measurableSet_Ioi
      (fun _ ht ↦ ht.le) hω_nn' himp'
  have hE_le : PDE.besselKineticEnergy ω ≤ PDE.besselKineticEnergy ωStar := by
    have hF_nn' : 0 ≤ᵐ[volume.restrict {x : E2 | x 1 ∈ Ioi (0 : ℝ)}] F := by
      rw [← upperHalfPlane_eq_snd_Ioi]
      filter_upwards [hF_ae, hω_nn] with x hx hnn
      exact hx.symm ▸ hnn
    have hF1' : MemLp F 1 (volume.restrict {x : E2 | x 1 ∈ Ioi (0 : ℝ)}) := by
      rw [← upperHalfPlane_eq_snd_Ioi]; exact hω1.ae_eq hF_ae.symm
    have hfin_F := MeasureTheory.ae_steinerSymmFirstENN_ofReal_lt_top_of_memLp
      one_ne_zero ENNReal.one_ne_top hF1'
    have hprod_Star : Integrable
        (fun p : E2 × E2 ↦ ωStar p.1 * PDE.besselGreenHalfPlane p.1 p.2 * ωStar p.2)
        ((volume.restrict {x : E2 | x 1 ∈ Ioi (0 : ℝ)}).prod
          (volume.restrict {x : E2 | x 1 ∈ Ioi (0 : ℝ)})) := by
      rw [← upperHalfPlane_eq_snd_Ioi]
      exact integrable_besselGreenHalfPlane_prod hStar1 hStar2
    have hriesz := (MeasureTheory.integral_riesz_steinerSymmFirst_le_of_ne measurableSet_Ioi
      hF1'.aestronglyMeasurable hF_nn' hfin_F PDE.measurable_besselGreenHalfPlane
      (fun x₂ hx₂ y₂ hy₂ hne ↦ ⟨fun t ↦ PDE.besselGreenHalfPlane !₂[t, x₂] !₂[0, y₂],
        fun t ↦ PDE.besselGreenHalfPlane_nonneg hx₂.le hy₂.le (fun h ↦ hne (congrArg (· 1) h)),
        fun t ↦ PDE.besselGreenHalfPlane_horiz_even t x₂ y₂,
        (PDE.strictAntiOn_besselGreenHalfPlane_horiz_Ioi hx₂ hy₂).antitoneOn,
        fun x₁ y₁ ↦ by
          have htr := PDE.besselGreenHalfPlane_translate_first !₂[x₁ - y₁, x₂] !₂[0, y₂] y₁
          have h1 : (!₂[x₁ - y₁, x₂] : E2) + !₂[y₁, 0] = !₂[x₁, x₂] := by
            ext i; fin_cases i <;> simp
          have h2 : (!₂[0, y₂] : E2) + !₂[y₁, 0] = !₂[y₁, y₂] := by
            ext i; fin_cases i <;> simp
          rw [h1, h2] at htr
          exact htr⟩) hprod_Star).2
    rw [← upperHalfPlane_eq_snd_Ioi] at hriesz
    have hkin_eq : ∀ g : E2 → ℝ,
        PDE.besselKineticEnergy g =
          (1 / 2 : ℝ) * ∫ x in PDE.upperHalfPlane,
            ∫ y in PDE.upperHalfPlane, g x * PDE.besselGreenHalfPlane x y * g y := fun g ↦ by
      rw [PDE.besselKineticEnergy_def]
      congr 1
      refine setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ ?_
      rw [PDE.besselPotentialHalfPlane_def, ← integral_const_mul]
      refine setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun y _ ↦ ?_
      ring
    have hF_kin : PDE.besselKineticEnergy ω = PDE.besselKineticEnergy F := by
      rw [PDE.besselKineticEnergy_def, PDE.besselKineticEnergy_def]
      congr 1
      refine integral_congr_ae (hF_ae.symm.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, PDE.besselPotentialHalfPlane_def, PDE.besselPotentialHalfPlane_def]
      congr 1
      exact integral_congr_ae (hF_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [hF_kin, hkin_eq F, hkin_eq ωStar]
    exact mul_le_mul_of_nonneg_left hriesz (by positivity)
  refine ⟨ωStar, MeasureTheory.steinerSymmFirst_nonneg F,
    MeasureTheory.steinerSymmFirst_neg_first F,
    fun x₂ a b ha hab ↦ MeasureTheory.steinerSymmFirst_antitone_pos_first (hslice_m x₂) ha hab,
    hs_norm, hStar1, hStar2, hint_eq, hsq_eq, himp_Star, himp_eq, hE_le, fun lam ↦ ?_⟩
  rw [qgswEnergy_apply, qgswEnergy_apply, hsq_eq]
  linarith

/-- Horizontal potential decay on `{x ∈ Π | 4 < |x₀|}` assuming nonnegativity, horizontal evenness,
and `(0, ∞)`-monotonicity on each horizontal slice. -/
theorem besselPotentialHalfPlane_decay_of_antitone_pos {ω : E2 → ℝ}
    (hω_nn : ∀ x, 0 ≤ ω x)
    (hω_even : ∀ y₁ y₂, ω !₂[-y₁, y₂] = ω !₂[y₁, y₂])
    (hω_anti : ∀ y₂ a b, 0 < a → a ≤ b → ω !₂[b, y₂] ≤ ω !₂[a, y₂])
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane))
    {x : E2} (hx : x ∈ PDE.upperHalfPlane) (hx4 : 4 < |x 0|) :
    PDE.besselPotentialHalfPlane ω x ≤
      max (eLpNorm PDE.besselFundamental2D 4 volume).toReal 1 *
        (|x 0| ^ (-(3 / 8 : ℝ)) *
            (eLpNorm ω 1 (volume.restrict PDE.upperHalfPlane)).toReal ^ (1 / 2 : ℝ) *
            (eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane)).toReal ^ (1 / 2 : ℝ) +
          Real.exp (-Real.sqrt |x 0| / 2) *
            (eLpNorm ω 1 (volume.restrict PDE.upperHalfPlane)).toReal) := by
  let μ : Measure E2 := volume.restrict PDE.upperHalfPlane
  set C₀ : ℝ := (eLpNorm PDE.besselFundamental2D 4 volume).toReal
  set C : ℝ := max C₀ 1
  have hx0 : 0 ≤ x 1 := (PDE.mem_upperHalfPlane_iff.mp hx).le
  have hx0_pos : 0 < |x 0| := by linarith
  have hr_pos : 0 < Real.sqrt |x 0| := Real.sqrt_pos.mpr hx0_pos
  have hr_gt2 : 2 < Real.sqrt |x 0| := by
    have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hr_lt : Real.sqrt |x 0| < |x 0| := by
    calc Real.sqrt |x 0| < Real.sqrt (|x 0| ^ 2) := Real.sqrt_lt_sqrt hx0_pos.le (by nlinarith)
      _ = |x 0| := Real.sqrt_sq hx0_pos.le
  let S : Set E2 := {y : E2 | |y 0 - x 0| < Real.sqrt |x 0|}
  have hSm : MeasurableSet S := measurableSet_lt
    (continuous_abs.measurable.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).sub measurable_const))
    measurable_const
  let ω₁ : E2 → ℝ := S.indicator ω
  let ω₂ : E2 → ℝ := Sᶜ.indicator ω
  have hsum : ω = ω₁ + ω₂ := by
    ext y; by_cases hy : y ∈ S <;> simp [ω₁, ω₂, hy]
  have hω₁1 : MemLp ω₁ 1 μ := hω1.indicator hSm.nullMeasurableSet
  have hω₁2 : MemLp ω₁ 2 μ := hω2.indicator hSm.nullMeasurableSet
  have hω₂1 : MemLp ω₂ 1 μ := hω1.indicator hSm.compl.nullMeasurableSet
  have hω₂2 : MemLp ω₂ 2 μ := hω2.indicator hSm.compl.nullMeasurableSet
  have hanti_ae : ∀ᵐ y₂ ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ a b : ℝ, 0 < a → a ≤ b → |ω !₂[b, y₂]| ≤ |ω !₂[a, y₂]| :=
    Eventually.of_forall fun y₂ a b ha hab ↦ by
      rw [abs_of_nonneg (hω_nn _), abs_of_nonneg (hω_nn _)]
      exact hω_anti y₂ a b ha hab
  have hslab_p : ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ (∞ : ℝ≥0∞) → MemLp ω p μ →
      (eLpNorm ω₁ p μ).toReal ≤ |x 0| ^ (-1 / (2 * p.toReal)) * (eLpNorm ω p μ).toReal := by
    intro p hp1 hptop hmem
    have hhp : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hptop
    have he := MeasureTheory.eLpNorm_indicator_slab_le_of_antitone_pos (T := Ioi (0 : ℝ))
      hω_even hanti_ae hp1 hptop hr_pos hr_lt
    rw [← upperHalfPlane_eq_snd_Ioi] at he
    have hfac : (Real.sqrt |x 0| / (|x 0| + Real.sqrt |x 0|)) ^ (1 / p.toReal) ≤
        |x 0| ^ (-1 / (2 * p.toReal)) := by
      have hdiv : Real.sqrt |x 0| / (|x 0| + Real.sqrt |x 0|) ≤ |x 0| ^ (-(1 / 2 : ℝ)) := by
        calc Real.sqrt |x 0| / (|x 0| + Real.sqrt |x 0|)
            ≤ Real.sqrt |x 0| / |x 0| :=
              div_le_div_of_nonneg_left hr_pos.le hx0_pos (by linarith)
          _ = (Real.sqrt |x 0|)⁻¹ := by
              conv_lhs => arg 2; rw [← Real.mul_self_sqrt hx0_pos.le]
              rw [div_mul_eq_div_div, div_self hr_pos.ne', one_div]
          _ = |x 0| ^ (-(1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx0_pos.le]
      calc (Real.sqrt |x 0| / (|x 0| + Real.sqrt |x 0|)) ^ (1 / p.toReal)
          ≤ (|x 0| ^ (-(1 / 2 : ℝ))) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (div_nonneg hr_pos.le (by linarith)) hdiv (one_div_nonneg.mpr hhp.le)
        _ = |x 0| ^ (-1 / (2 * p.toReal)) := by rw [← Real.rpow_mul hx0_pos.le]; congr 1; ring
    have he' : eLpNorm ω₁ p μ ≤
        ENNReal.ofReal (|x 0| ^ (-1 / (2 * p.toReal))) * eLpNorm ω p μ :=
      he.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hfac) bot_le)
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem.eLpNorm_ne_top) he'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hx0_pos.le _)] at htr
  have hslab1 : (eLpNorm ω₁ 1 μ).toReal ≤ |x 0| ^ (-(1 / 2 : ℝ)) * (eLpNorm ω 1 μ).toReal := by
    have h := hslab_p le_rfl ENNReal.one_ne_top hω1
    have hexp1 : (-1 : ℝ) / (2 * (1 : ℝ≥0∞).toReal) = -(1 / 2 : ℝ) := by norm_num
    rwa [hexp1] at h
  have hslab2 : (eLpNorm ω₁ 2 μ).toReal ≤ |x 0| ^ (-(1 / 4 : ℝ)) * (eLpNorm ω 2 μ).toReal := by
    have h := hslab_p one_le_two ENNReal.ofNat_ne_top hω2
    have hexp2 : (-1 : ℝ) / (2 * (2 : ℝ≥0∞).toReal) = -(1 / 4 : ℝ) := by norm_num
    rwa [hexp2] at h
  have hpot1 : PDE.besselPotentialHalfPlane ω₁ x ≤
      C₀ * (|x 0| ^ (-(3 / 8 : ℝ)) * (eLpNorm ω 1 μ).toReal ^ (1 / 2 : ℝ) *
        (eLpNorm ω 2 μ).toReal ^ (1 / 2 : ℝ)) := by
    have hb1 := (le_abs_self _).trans (PDE.abs_besselPotentialHalfPlane_le hω₁1 hω₁2 hx0)
    have hr1 : (eLpNorm ω₁ 1 μ).toReal ^ (1 / 2 : ℝ) ≤
        (|x 0| ^ (-(1 / 2 : ℝ)) * (eLpNorm ω 1 μ).toReal) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hslab1 (by positivity)
    have hr2 : (eLpNorm ω₁ 2 μ).toReal ^ (1 / 2 : ℝ) ≤
        (|x 0| ^ (-(1 / 4 : ℝ)) * (eLpNorm ω 2 μ).toReal) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hslab2 (by positivity)
    calc PDE.besselPotentialHalfPlane ω₁ x
        ≤ C₀ * (eLpNorm ω₁ 1 μ).toReal ^ (1 / 2 : ℝ) *
            (eLpNorm ω₁ 2 μ).toReal ^ (1 / 2 : ℝ) := hb1
      _ ≤ C₀ * ((|x 0| ^ (-(1 / 2 : ℝ)) * (eLpNorm ω 1 μ).toReal) ^ (1 / 2 : ℝ)) *
            ((|x 0| ^ (-(1 / 4 : ℝ)) * (eLpNorm ω 2 μ).toReal) ^ (1 / 2 : ℝ)) := by
          have hC₀_nn : 0 ≤ C₀ := ENNReal.toReal_nonneg
          gcongr
      _ = C₀ * ((|x 0| ^ (-(1 / 4 : ℝ)) * |x 0| ^ (-(1 / 8 : ℝ))) *
            (eLpNorm ω 1 μ).toReal ^ (1 / 2 : ℝ) * (eLpNorm ω 2 μ).toReal ^ (1 / 2 : ℝ)) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hx0_pos.le _) ENNReal.toReal_nonneg,
            Real.mul_rpow (Real.rpow_nonneg hx0_pos.le _) ENNReal.toReal_nonneg,
            ← Real.rpow_mul hx0_pos.le, ← Real.rpow_mul hx0_pos.le]
          norm_num
          ring
      _ = C₀ * (|x 0| ^ (-(3 / 8 : ℝ)) * (eLpNorm ω 1 μ).toReal ^ (1 / 2 : ℝ) *
            (eLpNorm ω 2 μ).toReal ^ (1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hx0_pos]
          norm_num
  have hpot2 : PDE.besselPotentialHalfPlane ω₂ x ≤
      Real.exp (-Real.sqrt |x 0| / 2) * (eLpNorm ω 1 μ).toReal := by
    rw [PDE.besselPotentialHalfPlane_def]
    have hω_int : Integrable ω μ := memLp_one_iff_integrable.mp hω1
    have hae_le : ∀ᵐ y ∂μ,
        PDE.besselGreenHalfPlane x y * ω₂ y ≤ Real.exp (-Real.sqrt |x 0| / 2) * ω y := by
      filter_upwards [PDE.ae_besselGreenHalfPlane_nonneg hx0] with y hG
      by_cases hy : y ∈ S
      · simp only [ω₂, mem_compl_iff, not_not.mpr hy, not_false_eq_true, indicator_of_notMem,
          mul_zero]
        exact mul_nonneg (Real.exp_pos _).le (hω_nn y)
      · have hyc : y ∈ Sᶜ := hy
        simp only [ω₂, indicator_of_mem hyc]
        have hge : Real.sqrt |x 0| ≤ |y 0 - x 0| := not_lt.mp hy
        have hnorm_ge : Real.sqrt |x 0| ≤ ‖x - y‖ := by
          have hsq : |y 0 - x 0| ^ 2 ≤ ‖x - y‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
            simp only [PiLp.sub_apply]
            nlinarith [sq_nonneg (x 1 - y 1)]
          exact hge.trans (le_of_sq_le_sq hsq (norm_nonneg _))
        have h2le : 2 ≤ ‖x - y‖ := hr_gt2.le.trans hnorm_ge
        have hG_le : PDE.besselGreenHalfPlane x y ≤ Real.exp (-Real.sqrt |x 0| / 2) :=
          (PDE.besselGreenHalfPlane_le_besselFundamental2D x y).trans
            ((PDE.besselFundamental2D_le_exp_neg_half_of_two_le_norm h2le).trans
              (Real.exp_le_exp.mpr (by linarith)))
        exact mul_le_mul_of_nonneg_right hG_le (hω_nn y)
    have hint_eq : ∫ y, ω y ∂μ = (eLpNorm ω 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hω1.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hω1.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only; rw [Real.norm_of_nonneg (hω_nn y)])
    calc ∫ y, PDE.besselGreenHalfPlane x y * ω₂ y ∂μ
        ≤ ∫ y, Real.exp (-Real.sqrt |x 0| / 2) * ω y ∂μ :=
          integral_mono_ae (PDE.integrableOn_besselGreenHalfPlane_mul hω₂1 hω₂2 x)
            (hω_int.const_mul _) hae_le
      _ = Real.exp (-Real.sqrt |x 0| / 2) * (eLpNorm ω 1 μ).toReal := by
          rw [integral_const_mul, hint_eq]
  conv_lhs => rw [hsum, PDE.besselPotentialHalfPlane_add hω₁1 hω₁2 hω₂1 hω₂2]
  have ht1_nn : 0 ≤ |x 0| ^ (-(3 / 8 : ℝ)) * (eLpNorm ω 1 μ).toReal ^ (1 / 2 : ℝ) *
      (eLpNorm ω 2 μ).toReal ^ (1 / 2 : ℝ) := by positivity
  have ht2_nn : 0 ≤ Real.exp (-Real.sqrt |x 0| / 2) * (eLpNorm ω 1 μ).toReal := by positivity
  have hC₀_le : C₀ ≤ C := le_max_left C₀ 1
  have h1_le : 1 ≤ C := le_max_right C₀ 1
  calc PDE.besselPotentialHalfPlane ω₁ x + PDE.besselPotentialHalfPlane ω₂ x
      ≤ C₀ * (|x 0| ^ (-(3 / 8 : ℝ)) * (eLpNorm ω 1 μ).toReal ^ (1 / 2 : ℝ) *
          (eLpNorm ω 2 μ).toReal ^ (1 / 2 : ℝ)) +
        1 * (Real.exp (-Real.sqrt |x 0| / 2) * (eLpNorm ω 1 μ).toReal) := by
        linarith
    _ ≤ C * (|x 0| ^ (-(3 / 8 : ℝ)) * (eLpNorm ω 1 μ).toReal ^ (1 / 2 : ℝ) *
          (eLpNorm ω 2 μ).toReal ^ (1 / 2 : ℝ)) +
        C * (Real.exp (-Real.sqrt |x 0| / 2) * (eLpNorm ω 1 μ).toReal) :=
        add_le_add (mul_le_mul_of_nonneg_right hC₀_le ht1_nn)
          (mul_le_mul_of_nonneg_right h1_le ht2_nn)
    _ = C * (|x 0| ^ (-(3 / 8 : ℝ)) * (eLpNorm ω 1 μ).toReal ^ (1 / 2 : ℝ) *
          (eLpNorm ω 2 μ).toReal ^ (1 / 2 : ℝ) +
          Real.exp (-Real.sqrt |x 0| / 2) * (eLpNorm ω 1 μ).toReal) := by ring

/-- Horizontal potential decay on `{x ∈ Π | 4 < |x₁|}` for functions in `L¹(Π) ∩ L²(Π)` that are
Steiner symmetric in `x₁` (`MeasureTheory.IsSteinerSymmFirst`). -/
theorem lemma_3_4_steiner_potential_decay :
    ∃ C > 0, ∀ ω : E2 → ℝ,
      MeasureTheory.IsSteinerSymmFirst ω →
      MemLp ω 1 (volume.restrict PDE.upperHalfPlane) →
      MemLp ω 2 (volume.restrict PDE.upperHalfPlane) →
      ∀ x ∈ PDE.upperHalfPlane, 4 < |x 0| →
        PDE.besselPotentialHalfPlane ω x ≤
          C * (|x 0| ^ (-(3 / 8 : ℝ)) *
              (eLpNorm ω 1 (volume.restrict PDE.upperHalfPlane)).toReal ^ (1 / 2 : ℝ) *
              (eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane)).toReal ^ (1 / 2 : ℝ) +
            Real.exp (-Real.sqrt |x 0| / 2) *
              (eLpNorm ω 1 (volume.restrict PDE.upperHalfPlane)).toReal) := by
  refine ⟨max (eLpNorm PDE.besselFundamental2D 4 volume).toReal 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun ω hω hω1 hω2 x hx hx4 ↦ ?_⟩
  rw [MeasureTheory.isSteinerSymmFirst_iff] at hω
  exact besselPotentialHalfPlane_decay_of_antitone_pos hω.1 hω.2.1
    (fun y₂ a b ha hab ↦ hω.2.2 y₂ a b ha.le hab) hω1 hω2 hx hx4

/-! ### 3. `L¹(Π)` and `L²(Π)` Norm-to-Integral Identities -/

/-- For an almost-everywhere nonnegative `ω ∈ L¹(Π)`, the real `L¹(Π)` norm equals `∫_Π ω`. -/
theorem eLpNorm_one_toReal_eq_integral {ω : E2 → ℝ}
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω_nn : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω x) :
    (eLpNorm ω 1 (volume.restrict PDE.upperHalfPlane)).toReal =
      ∫ x in PDE.upperHalfPlane, ω x := by
  rw [eLpNorm_one_eq_lintegral_eNorm hω1.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hω1.aestronglyMeasurable]
  exact integral_congr_ae (hω_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])

/-- For `ω ∈ L²(Π)`, the squared real `L²(Π)` norm equals `∫_Π ω²`. -/
theorem eLpNorm_two_toReal_sq_eq_integral_sq {ω : E2 → ℝ}
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane)) :
    (eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane)).toReal ^ 2 =
      ∫ x in PDE.upperHalfPlane, (ω x) ^ 2 := by
  let μ : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hsq : eLpNorm ω 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal ((ω x) ^ 2) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hω2.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, Nat.cast_ofNat,
      one_div, ENNReal.rpow_inv_rpow two_ne_zero]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ← sq_abs (ω x), ← Real.rpow_two |ω x|,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
  rw [← ENNReal.toReal_pow, hsq,
    ← ofReal_integral_eq_lintegral_ofReal hω2.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

end Papers.arxiv_2206_02174

end
