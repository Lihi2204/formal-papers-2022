module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Compactness.Lions

/-!
# Section 5: Height-Split Subset-Potential Tail Bounds and Vanishing Exclusion

Formalizes the reusable `1 / M` height-split potential and bilinear tail bounds and Step 1
(exclusion of vanishing) of the proof of Theorem `5.1` (`\label{lm4.1}`) in Section 5
(`\label{sect4}`) of Shanfa Lai, Guolin Qin, and Weicheng Zhan, *Existence and Stability of the
Lamb Dipoles for the Quasi-Geostrophic Shallow-Water Equations*
(`main.tex`, `arXiv:2206.02174v1`), proved under standard Lean
axioms:

1. **Reusable subset-potential tail estimates**
   (`tendsto_sup_strip_besselGreenHalfPlane_sq_inv_atTop`,
   `besselPotentialHalfPlane_indicator_subset_le`, `integral_mul_besselPotential_subset_le`):
   splits `A ⊆ Π` at height `y₂ = 1 / M` (`M > 0`), controlling `{y₂ ≥ 1 / M}` by Chebyshev's
   inequality via `∫_A y₂ ω₂(y) dy` and `{0 < y₂ < 1 / M}` by Cauchy–Schwarz and uniform thin-strip
   `L²` decay of `PDE.besselGreenHalfPlane`.
2. **Theorem 5.1 Step 1 — vanishing exclusion**
   (`tendsto_besselKineticEnergy_zero_of_impulse_vanishing`,
   `not_vanishing_of_maximizing_sequence`): proves `PDE.besselKineticEnergy (ω_k) → 0` under
   vanishing of `x₂ ω_k`, ruling out vanishing along sequences with positive limiting QGSW energy.

## Main declarations

* `Papers.«arxiv-2206.02174».tendsto_sup_strip_besselGreenHalfPlane_sq_inv_atTop`: uniform decay
  `sup_{x ∈ Π} ∫_{0 < y₂ < 1 / M} G_Π(x, y)² dy → 0` as `M → ∞`.
* `Papers.«arxiv-2206.02174».besselPotentialHalfPlane_indicator_subset_le`,
  `Papers.«arxiv-2206.02174».integral_mul_besselPotential_subset_le`: pointwise and bilinear
  `1 / M` height-split subset-potential bounds on `Π`.
* `Papers.«arxiv-2206.02174».tendsto_besselKineticEnergy_zero_of_impulse_vanishing`,
  `Papers.«arxiv-2206.02174».not_vanishing_of_maximizing_sequence`: Step 1 of Theorem `5.1`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`, Section 5 / `\label{sect4}`):
  - Proof of Theorem `5.1` (`\label{lm4.1}`), Step 1 (`(5.6)` / `\label{4.6}`, lines 1122–1167) and
    shared `1 / M` height-split tail estimates (lines 1146–1161, 1190–1196, 1280–1286, 1320–1326):
    `tendsto_sup_strip_besselGreenHalfPlane_sq_inv_atTop`,
    `besselPotentialHalfPlane_indicator_subset_le`, `integral_mul_besselPotential_subset_le`,
    `tendsto_besselKineticEnergy_zero_of_impulse_vanishing`,
    `not_vanishing_of_maximizing_sequence`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Reusable Height-Split Subset-Potential Tail Bounds -/

private lemma measurableSet_thinStrip (δ : ℝ) :
    MeasurableSet {y : E2 | 0 < y 1 ∧ y 1 < δ} :=
  ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      continuous_const)).measurableSet

private lemma memLp_besselGreenHalfPlane_two (x : E2) :
    MemLp (PDE.besselGreenHalfPlane x) 2 (volume.restrict PDE.upperHalfPlane) := by
  have h1 : MemLp (fun y : E2 ↦ PDE.besselFundamental2D (x - y)) 2 volume := by
    have hcomm : (fun y : E2 ↦ PDE.besselFundamental2D (x - y)) =
        fun y : E2 ↦ PDE.besselFundamental2D (y - x) := by
      ext y; exact PDE.besselFundamental2D_sub_comm x y
    rw [hcomm]
    exact PDE.memLp_besselFundamental2D_two.comp_measurePreserving
      (measurePreserving_sub_right volume x)
  have h2 : MemLp (fun y : E2 ↦ PDE.besselFundamental2D (PDE.reflectSecond x - y)) 2 volume := by
    have hcomm : (fun y : E2 ↦ PDE.besselFundamental2D (PDE.reflectSecond x - y)) =
        fun y : E2 ↦ PDE.besselFundamental2D (y - PDE.reflectSecond x) := by
      ext y; exact PDE.besselFundamental2D_sub_comm (PDE.reflectSecond x) y
    rw [hcomm]
    exact PDE.memLp_besselFundamental2D_two.comp_measurePreserving
      (measurePreserving_sub_right volume (PDE.reflectSecond x))
  have hsub : MemLp (PDE.besselGreenHalfPlane x) 2 volume := by
    refine (h1.sub h2).ae_eq (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.sub_apply]
    exact (PDE.besselGreenHalfPlane_def x y).symm
  exact hsub.restrict PDE.upperHalfPlane

private lemma integral_mul_le_eLpNorm_two_mul {g ω : E2 → ℝ}
    (hg : MemLp g 2 (volume.restrict PDE.upperHalfPlane))
    (hω : MemLp ω 2 (volume.restrict PDE.upperHalfPlane)) :
    ∫ y in PDE.upperHalfPlane, g y * ω y ≤
      (eLpNorm g 2 (volume.restrict PDE.upperHalfPlane)).toReal *
        (eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane)).toReal := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hle : ‖∫ y, g y * ω y ∂μU‖ₑ ≤ eLpNorm g 2 μU * eLpNorm ω 2 μU := by
    calc ‖∫ y, g y * ω y ∂μU‖ₑ
        ≤ ∫⁻ y, ‖g y * ω y‖ₑ ∂μU := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y, ‖g y‖ₑ * ‖ω y‖ₑ ∂μU := lintegral_congr fun y ↦ eNorm_mul _ _
      _ ≤ (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μU) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖ω y‖ₑ ^ (2 : ℝ) ∂μU) ^ (1 / 2 : ℝ) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μU Real.HolderConjugate.two_two
            hg.aestronglyMeasurable.eNorm hω.aestronglyMeasurable.eNorm
      _ = eLpNorm g 2 μU * eLpNorm ω 2 μU := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hg.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
            ENNReal.ofNat_ne_top hω.aestronglyMeasurable, ENNReal.toReal_ofNat]
  have hfin : eLpNorm g 2 μU * eLpNorm ω 2 μU ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top hg.eLpNorm_ne_top hω.eLpNorm_ne_top
  have htr := ENNReal.toReal_mono hfin hle
  rw [toReal_eNorm, ENNReal.toReal_mul] at htr
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le htr)

private lemma bddAbove_strip_besselGreenHalfPlane_sq (δ : ℝ) :
    BddAbove ((fun x ↦ ∫ y in {y : E2 | 0 < y 1 ∧ y 1 < δ},
      PDE.besselGreenHalfPlane x y ^ 2) '' PDE.upperHalfPlane) := by
  refine ⟨∫ z : E2, PDE.besselFundamental2D z ^ 2, ?_⟩
  rintro _ ⟨x, hxU, rfl⟩
  let strip : Set E2 := {y : E2 | 0 < y 1 ∧ y 1 < δ}
  have hG2 := memLp_besselGreenHalfPlane_two x
  have hstrip_sub : strip ⊆ PDE.upperHalfPlane := fun _ hy ↦ PDE.mem_upperHalfPlane_iff.mpr hy.1
  have hint_G : IntegrableOn (fun y ↦ PDE.besselGreenHalfPlane x y ^ 2) strip volume :=
    IntegrableOn.mono_set hG2.integrable_sq hstrip_sub
  have hdom_int : Integrable (fun y : E2 ↦ PDE.besselFundamental2D (x - y) ^ 2) volume := by
    have hcomm : (fun y : E2 ↦ PDE.besselFundamental2D (x - y) ^ 2) =
        fun y : E2 ↦ PDE.besselFundamental2D (y - x) ^ 2 := by
      ext y; rw [PDE.besselFundamental2D_sub_comm]
    rw [hcomm]
    exact PDE.integrable_besselFundamental2D_sq.comp_sub_right x
  have hae_nn : ∀ᵐ y ∂volume.restrict strip, 0 ≤ PDE.besselGreenHalfPlane x y :=
    ae_mono (Measure.restrict_mono hstrip_sub le_rfl)
      (PDE.ae_besselGreenHalfPlane_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le)
  have hae_le : ∀ᵐ y ∂volume.restrict strip,
      PDE.besselGreenHalfPlane x y ^ 2 ≤ PDE.besselFundamental2D (x - y) ^ 2 := by
    filter_upwards [hae_nn] with y hy
    exact pow_le_pow_left₀ hy (PDE.besselGreenHalfPlane_le_besselFundamental2D x y) 2
  calc ∫ y in strip, PDE.besselGreenHalfPlane x y ^ 2
      ≤ ∫ y in strip, PDE.besselFundamental2D (x - y) ^ 2 :=
        integral_mono_ae hint_G hdom_int.integrableOn hae_le
    _ ≤ ∫ y : E2, PDE.besselFundamental2D (x - y) ^ 2 :=
        setIntegral_le_integral hdom_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    _ = ∫ z : E2, PDE.besselFundamental2D z ^ 2 :=
        integral_sub_left_eq_self (fun z : E2 ↦ PDE.besselFundamental2D z ^ 2) volume x

/-- Uniform thin-strip `L²` decay of `PDE.besselGreenHalfPlane` as `M → ∞`:
`sup_{x ∈ Π} ∫_{0 < y₂ < 1 / M} G_Π(x, y)² dy → 0`. -/
theorem tendsto_sup_strip_besselGreenHalfPlane_sq_inv_atTop :
    Tendsto (fun M : ℝ ↦
      sSup ((fun x ↦ ∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / M},
        PDE.besselGreenHalfPlane x y ^ 2) '' PDE.upperHalfPlane))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := PDE.tendsto_sup_setIntegral_besselGreenHalfPlane_sq_strip (ε / 2)
    (half_pos hε)
  filter_upwards [eventually_gt_atTop (max 1 (1 / δ))] with M hM
  have hM_pos : 0 < M := zero_lt_one.trans ((le_max_left _ _).trans_lt hM)
  have hinv_lt : 1 / M < δ := by
    have hgt : 1 / δ < M := (le_max_right _ _).trans_lt hM
    exact (one_div_lt hM_pos hδ_pos).mpr hgt
  have hnn : 0 ≤ sSup ((fun x ↦ ∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / M},
      PDE.besselGreenHalfPlane x y ^ 2) '' PDE.upperHalfPlane) := by
    obtain ⟨x₀, hx₀⟩ := PDE.nonempty_upperHalfPlane
    exact (integral_nonneg fun _ ↦ sq_nonneg _).trans
      (le_csSup (bddAbove_strip_besselGreenHalfPlane_sq (1 / M)) ⟨x₀, hx₀, rfl⟩)
  have hub : sSup ((fun x ↦ ∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / M},
      PDE.besselGreenHalfPlane x y ^ 2) '' PDE.upperHalfPlane) ≤ ε / 2 := by
    refine csSup_le (PDE.nonempty_upperHalfPlane.image _) ?_
    rintro _ ⟨x, hxU, rfl⟩
    have hsub : {y : E2 | 0 < y 1 ∧ y 1 < 1 / M} ⊆ {y : E2 | 0 < y 1 ∧ y 1 < δ} :=
      fun _ hy ↦ ⟨hy.1, hy.2.trans hinv_lt⟩
    have hG2 := memLp_besselGreenHalfPlane_two x
    have hint_δ : IntegrableOn (fun y ↦ PDE.besselGreenHalfPlane x y ^ 2)
        {y : E2 | 0 < y 1 ∧ y 1 < δ} volume :=
      IntegrableOn.mono_set hG2.integrable_sq (fun _ hy ↦ PDE.mem_upperHalfPlane_iff.mpr hy.1)
    exact (setIntegral_mono_set hint_δ (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hsub)).trans (hδ x hxU).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hub.trans_lt (half_lt_self hε)

/-- Pointwise height-split upper bound on `PDE.besselPotentialHalfPlane (A.indicator ω)` for a
measurable subset `A ⊆ Π` and height parameter `M > 0`, splitting `A` at `y₂ = 1 / M`. -/
theorem besselPotentialHalfPlane_indicator_subset_le
    {ω : E2 → ℝ} {A : Set E2} {M : ℝ}
    (hω0 : ∀ᵐ y ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω y)
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane))
    (himp : IntegrableOn (fun y ↦ y 1 * ω y) A volume)
    (hAm : MeasurableSet A) (hA_sub : A ⊆ PDE.upperHalfPlane) (hM : 0 < M)
    {x : E2} (hx : x ∈ PDE.upperHalfPlane) :
    PDE.besselPotentialHalfPlane (A.indicator ω) x ≤
      (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
          (M * ∫ y in A, y 1 * ω y) ^ (1 / 2 : ℝ) *
          (eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane)).toReal ^ (1 / 2 : ℝ) +
        (eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane)).toReal *
          (∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / M},
            PDE.besselGreenHalfPlane x y ^ 2) ^ (1 / 2 : ℝ) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let H : Set E2 := {y : E2 | 1 / M ≤ y 1}
  have hHm : MeasurableSet H :=
    measurableSet_le measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  let A₁ : Set E2 := A ∩ H
  let A₂ : Set E2 := A ∩ Hᶜ
  have hA₁m : MeasurableSet A₁ := hAm.inter hHm
  have hA₂m : MeasurableSet A₂ := hAm.inter hHm.compl
  have hsum : A.indicator ω = A₁.indicator ω + A₂.indicator ω := by
    ext y
    by_cases hyA : y ∈ A <;> by_cases hyH : y ∈ H <;> simp [A₁, A₂, hyA, hyH]
  have hA₁_1 : MemLp (A₁.indicator ω) 1 μU := hω1.indicator hA₁m.nullMeasurableSet
  have hA₁_2 : MemLp (A₁.indicator ω) 2 μU := hω2.indicator hA₁m.nullMeasurableSet
  have hA₂_1 : MemLp (A₂.indicator ω) 1 μU := hω1.indicator hA₂m.nullMeasurableSet
  have hA₂_2 : MemLp (A₂.indicator ω) 2 μU := hω2.indicator hA₂m.nullMeasurableSet
  rw [hsum, PDE.besselPotentialHalfPlane_add hA₁_1 hA₁_2 hA₂_1 hA₂_2 x]
  have hx0 : 0 ≤ x 1 := (PDE.mem_upperHalfPlane_iff.mp hx).le
  have hbound₁ : PDE.besselPotentialHalfPlane (A₁.indicator ω) x ≤
      (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
        (M * ∫ y in A, y 1 * ω y) ^ (1 / 2 : ℝ) *
        (eLpNorm ω 2 μU).toReal ^ (1 / 2 : ℝ) := by
    have hpot := (le_abs_self _).trans (PDE.abs_besselPotentialHalfPlane_le hA₁_1 hA₁_2 hx0)
    have hA₁_nn : ∀ᵐ y ∂μU, 0 ≤ A₁.indicator ω y :=
      hω0.mono fun y hy ↦ Set.indicator_nonneg (fun _ _ ↦ hy) y
    have hA₁_sub_U : A₁ ⊆ PDE.upperHalfPlane := Set.inter_subset_left.trans hA_sub
    have hn1_le : (eLpNorm (A₁.indicator ω) 1 μU).toReal ≤ M * ∫ y in A, y 1 * ω y := by
      rw [eLpNorm_one_toReal_eq_integral hA₁_1 hA₁_nn, integral_indicator hA₁m,
        Measure.restrict_restrict hA₁m, Set.inter_eq_left.mpr hA₁_sub_U]
      have hω_A₁ : IntegrableOn ω A₁ volume :=
        IntegrableOn.mono_set (memLp_one_iff_integrable.mp hω1) hA₁_sub_U
      have himp_A₁ : IntegrableOn (fun y ↦ y 1 * ω y) A₁ volume :=
        himp.mono_set Set.inter_subset_left
      have hae_cheb : ∀ᵐ y ∂volume.restrict A₁, ω y ≤ M * (y 1 * ω y) := by
        filter_upwards [ae_restrict_mem hA₁m,
          ae_restrict_of_ae_restrict_of_subset hA₁_sub_U hω0] with y hy hy_nn
        have hyM : 1 / M ≤ y 1 := hy.2
        have h1le : 1 ≤ M * y 1 := by
          have := mul_le_mul_of_nonneg_left hyM hM.le
          rwa [mul_one_div_cancel hM.ne'] at this
        calc ω y = 1 * ω y := (one_mul _).symm
          _ ≤ (M * y 1) * ω y := mul_le_mul_of_nonneg_right h1le hy_nn
          _ = M * (y 1 * ω y) := mul_assoc _ _ _
      have hae_imp_nn : ∀ᵐ y ∂volume.restrict A, 0 ≤ y 1 * ω y := by
        filter_upwards [ae_restrict_mem hAm,
          ae_restrict_of_ae_restrict_of_subset hA_sub hω0] with y hy hy_nn
        exact mul_nonneg (PDE.mem_upperHalfPlane_iff.mp (hA_sub hy)).le hy_nn
      calc ∫ y in A₁, ω y
          ≤ ∫ y in A₁, M * (y 1 * ω y) :=
            integral_mono_ae hω_A₁ (himp_A₁.const_mul M) hae_cheb
        _ = M * ∫ y in A₁, y 1 * ω y := integral_const_mul _ _
        _ ≤ M * ∫ y in A, y 1 * ω y :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set himp hae_imp_nn (Eventually.of_forall Set.inter_subset_left))
              hM.le
    have hn2_le : (eLpNorm (A₁.indicator ω) 2 μU).toReal ≤ (eLpNorm ω 2 μU).toReal :=
      ENNReal.toReal_mono hω2.eLpNorm_ne_top (eLpNorm_indicator_le ω hA₁m.nullMeasurableSet)
    refine hpot.trans ?_
    have hC₀_nn : 0 ≤ (eLpNorm PDE.besselFundamental2D 4 volume).toReal := ENNReal.toReal_nonneg
    have hprod_nn : 0 ≤ (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
        (M * ∫ y in A, y 1 * ω y) ^ (1 / 2 : ℝ) :=
      mul_nonneg hC₀_nn (Real.rpow_nonneg (ENNReal.toReal_nonneg.trans hn1_le) _)
    gcongr
  have hbound₂ : PDE.besselPotentialHalfPlane (A₂.indicator ω) x ≤
      (eLpNorm ω 2 μU).toReal *
        (∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / M},
          PDE.besselGreenHalfPlane x y ^ 2) ^ (1 / 2 : ℝ) := by
    let strip : Set E2 := {y : E2 | 0 < y 1 ∧ y 1 < 1 / M}
    have hstrip_m : MeasurableSet strip := measurableSet_thinStrip (1 / M)
    have hstrip_sub : strip ⊆ PDE.upperHalfPlane := fun _ hy ↦ PDE.mem_upperHalfPlane_iff.mpr hy.1
    have hA₂_sub_strip : A₂ ⊆ strip := fun y hy ↦
      ⟨PDE.mem_upperHalfPlane_iff.mp (hA_sub hy.1), not_le.mp hy.2⟩
    let g : E2 → ℝ := strip.indicator (PDE.besselGreenHalfPlane x)
    have hg2 : MemLp g 2 μU :=
      (memLp_besselGreenHalfPlane_two x).indicator hstrip_m.nullMeasurableSet
    have hae_le : ∀ᵐ y ∂μU,
        PDE.besselGreenHalfPlane x y * A₂.indicator ω y ≤ g y * ω y := by
      filter_upwards [PDE.ae_besselGreenHalfPlane_nonneg hx0, hω0] with y hG hy_nn
      by_cases hyA₂ : y ∈ A₂
      · simp [g, hyA₂, hA₂_sub_strip hyA₂]
      · simp only [Set.indicator_of_notMem hyA₂, mul_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hG) y) hy_nn
    have hg_norm : (eLpNorm g 2 μU).toReal =
        (∫ y in strip, PDE.besselGreenHalfPlane x y ^ 2) ^ (1 / 2 : ℝ) := by
      have hsq := eLpNorm_two_toReal_sq_eq_integral_sq hg2
      have hind_sq : (fun y : E2 ↦ (g y) ^ 2) =
          strip.indicator (fun y ↦ PDE.besselGreenHalfPlane x y ^ 2) := by
        ext y; by_cases hys : y ∈ strip <;> simp [g, hys]
      rw [hind_sq, integral_indicator hstrip_m, Measure.restrict_restrict hstrip_m,
        Set.inter_eq_left.mpr hstrip_sub] at hsq
      rw [← hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq ENNReal.toReal_nonneg]
    rw [PDE.besselPotentialHalfPlane_def]
    calc ∫ y, PDE.besselGreenHalfPlane x y * A₂.indicator ω y ∂μU
        ≤ ∫ y, g y * ω y ∂μU :=
          integral_mono_ae (PDE.integrableOn_besselGreenHalfPlane_mul hA₂_1 hA₂_2 x)
            (hg2.integrable_mul hω2) hae_le
      _ ≤ (eLpNorm g 2 μU).toReal * (eLpNorm ω 2 μU).toReal :=
          integral_mul_le_eLpNorm_two_mul hg2 hω2
      _ = (eLpNorm ω 2 μU).toReal *
            (∫ y in strip, PDE.besselGreenHalfPlane x y ^ 2) ^ (1 / 2 : ℝ) := by
          rw [hg_norm, mul_comm]
  exact add_le_add hbound₁ hbound₂

/-- Bilinear subset-potential tail bound on `Π`: for a.e. nonnegative `ω₁ ∈ L¹(Π)` and
`ω₂ ∈ L¹(Π) ∩ L²(Π)` with `y₂ ω₂ ∈ L¹(A)` on measurable `A ⊆ Π` and any `M > 0`, bounds
`∫_Π ω₁(x) (𝒢 (1_A ω₂))(x) dx` via `M * ∫_A y₂ ω₂(y) dy` and the uniform thin-strip `L²` norm of
`PDE.besselGreenHalfPlane` on `{0 < y₂ < 1 / M}`. -/
theorem integral_mul_besselPotential_subset_le
    {ω₁ ω₂ : E2 → ℝ} {A : Set E2} {M : ℝ}
    (hω₁0 : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω₁ x)
    (hω₁1 : MemLp ω₁ 1 (volume.restrict PDE.upperHalfPlane))
    (hω₂0 : ∀ᵐ y ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω₂ y)
    (hω₂1 : MemLp ω₂ 1 (volume.restrict PDE.upperHalfPlane))
    (hω₂2 : MemLp ω₂ 2 (volume.restrict PDE.upperHalfPlane))
    (himp₂ : IntegrableOn (fun y ↦ y 1 * ω₂ y) A volume)
    (hAm : MeasurableSet A) (hA_sub : A ⊆ PDE.upperHalfPlane) (hM : 0 < M) :
    ∫ x in PDE.upperHalfPlane, ω₁ x * PDE.besselPotentialHalfPlane (A.indicator ω₂) x ≤
      (eLpNorm ω₁ 1 (volume.restrict PDE.upperHalfPlane)).toReal *
        ((eLpNorm PDE.besselFundamental2D 4 volume).toReal *
            (M * ∫ y in A, y 1 * ω₂ y) ^ (1 / 2 : ℝ) *
            (eLpNorm ω₂ 2 (volume.restrict PDE.upperHalfPlane)).toReal ^ (1 / 2 : ℝ) +
          (eLpNorm ω₂ 2 (volume.restrict PDE.upperHalfPlane)).toReal *
            sSup ((fun x ↦ ∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / M},
              PDE.besselGreenHalfPlane x y ^ 2) '' PDE.upperHalfPlane) ^ (1 / 2 : ℝ)) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  set B : ℝ := (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
      (M * ∫ y in A, y 1 * ω₂ y) ^ (1 / 2 : ℝ) * (eLpNorm ω₂ 2 μU).toReal ^ (1 / 2 : ℝ) +
    (eLpNorm ω₂ 2 μU).toReal *
      sSup ((fun x ↦ ∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / M},
        PDE.besselGreenHalfPlane x y ^ 2) '' PDE.upperHalfPlane) ^ (1 / 2 : ℝ)
  have hA1 : MemLp (A.indicator ω₂) 1 μU := hω₂1.indicator hAm.nullMeasurableSet
  have hA2 : MemLp (A.indicator ω₂) 2 μU := hω₂2.indicator hAm.nullMeasurableSet
  have hω₁_int : Integrable ω₁ μU := memLp_one_iff_integrable.mp hω₁1
  have hae : ∀ᵐ x ∂μU,
      ω₁ x * PDE.besselPotentialHalfPlane (A.indicator ω₂) x ≤ ω₁ x * B := by
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hω₁0] with x hxU hx_nn
    have hpt := besselPotentialHalfPlane_indicator_subset_le hω₂0 hω₂1 hω₂2 himp₂ hAm hA_sub hM
      hxU
    have hle_sup : ∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / M}, PDE.besselGreenHalfPlane x y ^ 2 ≤
        sSup ((fun z ↦ ∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / M},
          PDE.besselGreenHalfPlane z y ^ 2) '' PDE.upperHalfPlane) :=
      le_csSup (bddAbove_strip_besselGreenHalfPlane_sq (1 / M)) ⟨x, hxU, rfl⟩
    have hrpow_le :
        (∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / M},
          PDE.besselGreenHalfPlane x y ^ 2) ^ (1 / 2 : ℝ) ≤
        sSup ((fun z ↦ ∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / M},
          PDE.besselGreenHalfPlane z y ^ 2) '' PDE.upperHalfPlane) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hle_sup (by positivity)
    have hptB : PDE.besselPotentialHalfPlane (A.indicator ω₂) x ≤ B := by
      refine hpt.trans ?_
      dsimp only [B]
      have hn2 : 0 ≤ (eLpNorm ω₂ 2 μU).toReal := ENNReal.toReal_nonneg
      gcongr
    exact mul_le_mul_of_nonneg_left hptB hx_nn
  calc ∫ x, ω₁ x * PDE.besselPotentialHalfPlane (A.indicator ω₂) x ∂μU
      ≤ ∫ x, ω₁ x * B ∂μU :=
        integral_mono_ae (PDE.integrableOn_mul_besselPotentialHalfPlane hω₁1 hA1 hA2)
          (hω₁_int.mul_const B) hae
    _ = (eLpNorm ω₁ 1 μU).toReal * B := by
        rw [integral_mul_const, eLpNorm_one_toReal_eq_integral hω₁1 hω₁0]

/-! ### 2. Theorem 5.1 Step 1: Kinetic-Energy Decay and Exclusion of Vanishing -/

/-- Kinetic-energy decay under impulse vanishing: if a sequence `ω_k ≥ 0` a.e. on `Π` is uniformly
bounded in `L¹(Π)` and `L²(Π)` with `x₂ ω_k ∈ L¹(Π)` satisfying
`sup_{y ∈ Π} ∫_{B_R(y) ∩ Π} x₂ ω_k(x) dx → 0` for every `R > 0`, then
`PDE.besselKineticEnergy (ω_k) → 0` as `k → ∞`. -/
theorem tendsto_besselKineticEnergy_zero_of_impulse_vanishing
    {ω : ℕ → E2 → ℝ} {ν C : ℝ}
    (hω0 : ∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω k x)
    (hωLp : ∀ k, MemLp (ω k) 1 (volume.restrict PDE.upperHalfPlane) ∧
      MemLp (ω k) 2 (volume.restrict PDE.upperHalfPlane))
    (himp : ∀ k, IntegrableOn (fun x ↦ x 1 * ω k x) PDE.upperHalfPlane volume)
    (hmass : ∀ k, (∫ x in PDE.upperHalfPlane, ω k x) ≤ ν)
    (hL2 : ∀ k, (eLpNorm (ω k) 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ C)
    (hvan : ∀ R > 0,
      Tendsto (fun k ↦
        sSup ((fun y ↦ ∫ x in Metric.ball y R ∩ PDE.upperHalfPlane, x 1 * ω k x) ''
          PDE.upperHalfPlane))
        atTop (𝓝 0)) :
    Tendsto (fun k ↦ PDE.besselKineticEnergy (ω k)) atTop (𝓝 0) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hν_nn : 0 ≤ ν := (integral_nonneg_of_ae (hω0 0)).trans (hmass 0)
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg.trans (hL2 0)
  set C₀ : ℝ := (eLpNorm PDE.besselFundamental2D 4 volume).toReal
  have hC₀_nn : 0 ≤ C₀ := ENNReal.toReal_nonneg
  let Q : ℝ → ℕ → ℝ := fun R k ↦
    sSup ((fun y ↦ ∫ x in Metric.ball y R ∩ PDE.upperHalfPlane, x 1 * ω k x) ''
      PDE.upperHalfPlane)
  let stripSq : ℝ → ℝ := fun R ↦
    sSup ((fun x ↦ ∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / R},
      PDE.besselGreenHalfPlane x y ^ 2) '' PDE.upperHalfPlane)
  have hQ_bdd : ∀ R k, BddAbove
      ((fun y ↦ ∫ x in Metric.ball y R ∩ PDE.upperHalfPlane, x 1 * ω k x) ''
        PDE.upperHalfPlane) := fun R k ↦ by
    refine ⟨∫ x in PDE.upperHalfPlane, x 1 * ω k x, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    have hae_imp : ∀ᵐ x ∂μU, 0 ≤ x 1 * ω k x := by
      filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hω0 k] with x hxU hx_nn
      exact mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le hx_nn
    exact setIntegral_mono_set (himp k) hae_imp (Eventually.of_forall Set.inter_subset_right)
  have hQ_nn : ∀ R k, 0 ≤ Q R k := fun R k ↦ by
    obtain ⟨y₀, hy₀⟩ := PDE.nonempty_upperHalfPlane
    have hae_imp : ∀ᵐ x ∂volume.restrict (Metric.ball y₀ R ∩ PDE.upperHalfPlane),
        0 ≤ x 1 * ω k x := by
      filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.inter
        PDE.measurableSet_upperHalfPlane),
        ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hω0 k)] with x hx hx_nn
      exact mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hx.2).le hx_nn
    exact (setIntegral_nonneg_of_ae_restrict hae_imp).trans
      (le_csSup (hQ_bdd R k) ⟨y₀, hy₀, rfl⟩)
  have hstrip_nn : ∀ R, 0 ≤ stripSq R := fun R ↦ by
    obtain ⟨x₀, hx₀⟩ := PDE.nonempty_upperHalfPlane
    exact (integral_nonneg fun _ ↦ sq_nonneg _).trans
      (le_csSup (bddAbove_strip_besselGreenHalfPlane_sq (1 / R)) ⟨x₀, hx₀, rfl⟩)
  have hkin_le : ∀ {R : ℝ}, 2 ≤ R → ∀ k : ℕ,
      PDE.besselKineticEnergy (ω k) ≤
        (1 / 2 : ℝ) * ν *
          (Real.exp (-R / 2) * ν +
            C₀ * (R * Q R k) ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) +
            C * stripSq R ^ (1 / 2 : ℝ)) := by
    intro R hR2 k
    have hR_pos : 0 < R := by linarith
    set U : ℝ := Real.exp (-R / 2) * ν +
      C₀ * (R * Q R k) ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) +
      C * stripSq R ^ (1 / 2 : ℝ)
    have hU_nn : 0 ≤ U := by
      have hRQ : 0 ≤ R * Q R k := mul_nonneg hR_pos.le (hQ_nn R k)
      have hsR : 0 ≤ stripSq R := hstrip_nn R
      dsimp only [U]
      positivity
    have hpot_le : ∀ x ∈ PDE.upperHalfPlane, PDE.besselPotentialHalfPlane (ω k) x ≤ U := by
      intro x hxU
      let Bx : Set E2 := Metric.ball x R ∩ PDE.upperHalfPlane
      let Fx : Set E2 := (Metric.ball x R)ᶜ ∩ PDE.upperHalfPlane
      have hBxm : MeasurableSet Bx :=
        isOpen_ball.measurableSet.inter PDE.measurableSet_upperHalfPlane
      have hFxm : MeasurableSet Fx :=
        isOpen_ball.measurableSet.compl.inter PDE.measurableSet_upperHalfPlane
      have hB1 : MemLp (Bx.indicator (ω k)) 1 μU := (hωLp k).1.indicator hBxm.nullMeasurableSet
      have hB2 : MemLp (Bx.indicator (ω k)) 2 μU := (hωLp k).2.indicator hBxm.nullMeasurableSet
      have hF1 : MemLp (Fx.indicator (ω k)) 1 μU := (hωLp k).1.indicator hFxm.nullMeasurableSet
      have hF2 : MemLp (Fx.indicator (ω k)) 2 μU := (hωLp k).2.indicator hFxm.nullMeasurableSet
      have hsplit_pot : PDE.besselPotentialHalfPlane (ω k) x =
          PDE.besselPotentialHalfPlane (Fx.indicator (ω k)) x +
            PDE.besselPotentialHalfPlane (Bx.indicator (ω k)) x := by
        rw [← PDE.besselPotentialHalfPlane_add hF1 hF2 hB1 hB2 x,
          PDE.besselPotentialHalfPlane_def, PDE.besselPotentialHalfPlane_def]
        refine setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun y hyU ↦ ?_
        by_cases hyB : y ∈ Metric.ball x R <;> simp [Bx, Fx, hyU, hyB]
      have hfar : PDE.besselPotentialHalfPlane (Fx.indicator (ω k)) x ≤
          Real.exp (-R / 2) * ν := by
        rw [PDE.besselPotentialHalfPlane_def]
        have hω_int : Integrable (ω k) μU := memLp_one_iff_integrable.mp (hωLp k).1
        have hae_far : ∀ᵐ y ∂μU,
            PDE.besselGreenHalfPlane x y * Fx.indicator (ω k) y ≤
              Real.exp (-R / 2) * ω k y := by
          filter_upwards [PDE.ae_besselGreenHalfPlane_nonneg
            (PDE.mem_upperHalfPlane_iff.mp hxU).le, hω0 k] with y _ hy_nn
          by_cases hyF : y ∈ Fx
          · rw [Set.indicator_of_mem hyF]
            have hgeR : R ≤ ‖x - y‖ := by
              have hnot : y ∉ Metric.ball x R := hyF.1
              rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hnot
              exact not_lt.mp hnot
            have hG_le : PDE.besselGreenHalfPlane x y ≤ Real.exp (-R / 2) :=
              (PDE.besselGreenHalfPlane_le_besselFundamental2D x y).trans
                ((PDE.besselFundamental2D_le_exp_neg_half_of_two_le_norm
                  (hR2.trans hgeR)).trans (Real.exp_le_exp.mpr (by linarith)))
            exact mul_le_mul_of_nonneg_right hG_le hy_nn
          · rw [Set.indicator_of_notMem hyF, mul_zero]
            exact mul_nonneg (Real.exp_pos _).le hy_nn
        calc ∫ y, PDE.besselGreenHalfPlane x y * Fx.indicator (ω k) y ∂μU
            ≤ ∫ y, Real.exp (-R / 2) * ω k y ∂μU :=
              integral_mono_ae (PDE.integrableOn_besselGreenHalfPlane_mul hF1 hF2 x)
                (hω_int.const_mul _) hae_far
          _ = Real.exp (-R / 2) * ∫ y in PDE.upperHalfPlane, ω k y := integral_const_mul _ _
          _ ≤ Real.exp (-R / 2) * ν :=
              mul_le_mul_of_nonneg_left (hmass k) (Real.exp_pos _).le
      have hnear : PDE.besselPotentialHalfPlane (Bx.indicator (ω k)) x ≤
          C₀ * (R * Q R k) ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) +
            C * stripSq R ^ (1 / 2 : ℝ) := by
        have hpt := besselPotentialHalfPlane_indicator_subset_le (hω0 k) (hωLp k).1 (hωLp k).2
          ((himp k).mono_set Set.inter_subset_right) hBxm Set.inter_subset_right hR_pos hxU
        have hBx_le_Q : ∫ y in Bx, y 1 * ω k y ≤ Q R k :=
          le_csSup (hQ_bdd R k) ⟨x, hxU, rfl⟩
        have hBx_nn : 0 ≤ ∫ y in Bx, y 1 * ω k y := by
          refine setIntegral_nonneg_of_ae_restrict ?_
          filter_upwards [ae_restrict_mem hBxm,
            ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hω0 k)] with y hy hy_nn
          exact mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hy.2).le hy_nn
        have hst_le : ∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / R},
            PDE.besselGreenHalfPlane x y ^ 2 ≤ stripSq R :=
          le_csSup (bddAbove_strip_besselGreenHalfPlane_sq (1 / R)) ⟨x, hxU, rfl⟩
        refine hpt.trans ?_
        have hl2_k := hL2 k
        have hl2_nn : 0 ≤ (eLpNorm (ω k) 2 μU).toReal := ENNReal.toReal_nonneg
        have hst_nn : 0 ≤ ∫ y in {y : E2 | 0 < y 1 ∧ y 1 < 1 / R},
            PDE.besselGreenHalfPlane x y ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
        have hprod_nn : 0 ≤ (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
            (R * Q R k) ^ (1 / 2 : ℝ) :=
          mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (mul_nonneg hR_pos.le (hQ_nn R k)) _)
        dsimp only [C₀]
        gcongr
      rw [hsplit_pot]
      dsimp only [U]
      linarith
    rw [PDE.besselKineticEnergy_def]
    have hω_int : Integrable (ω k) μU := memLp_one_iff_integrable.mp (hωLp k).1
    have hae_x : ∀ᵐ x ∂μU, ω k x * PDE.besselPotentialHalfPlane (ω k) x ≤ ω k x * U := by
      filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hω0 k] with x hxU hx_nn
      exact mul_le_mul_of_nonneg_left (hpot_le x hxU) hx_nn
    have hint_le : ∫ x, ω k x * PDE.besselPotentialHalfPlane (ω k) x ∂μU ≤ ν * U := by
      calc ∫ x, ω k x * PDE.besselPotentialHalfPlane (ω k) x ∂μU
          ≤ ∫ x, ω k x * U ∂μU :=
            integral_mono_ae
              (PDE.integrableOn_mul_besselPotentialHalfPlane (hωLp k).1 (hωLp k).1 (hωLp k).2)
              (hω_int.mul_const U) hae_x
        _ = (∫ x in PDE.upperHalfPlane, ω k x) * U := integral_mul_const U _
        _ ≤ ν * U := mul_le_mul_of_nonneg_right (hmass k) hU_nn
    calc (1 / 2 : ℝ) * ∫ x, ω k x * PDE.besselPotentialHalfPlane (ω k) x ∂μU
        ≤ (1 / 2 : ℝ) * (ν * U) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (1 / 2 : ℝ) * ν * U := (mul_assoc _ _ _).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hexp_zero : Tendsto (fun R : ℝ ↦ Real.exp (-R / 2) * ν) atTop (𝓝 0) := by
    have hneg : Tendsto (fun R : ℝ ↦ -R / 2) atTop atBot := by
      have h1 : Tendsto (fun R : ℝ ↦ (-1 / 2 : ℝ) * R) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by norm_num)
      exact h1.congr fun R ↦ by ring
    have he := (Real.tendsto_exp_atBot.comp hneg).mul_const ν
    rwa [zero_mul] at he
  have hst_rpow_zero : Tendsto (fun R : ℝ ↦ C * stripSq R ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hrp := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp
      tendsto_sup_strip_besselGreenHalfPlane_sq_inv_atTop
    rw [Real.zero_rpow (by positivity)] at hrp
    have hc := hrp.const_mul C
    rwa [mul_zero] at hc
  have htail_R : Tendsto (fun R : ℝ ↦
      (1 / 2 : ℝ) * ν * (Real.exp (-R / 2) * ν + C * stripSq R ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have ht := (hexp_zero.add hst_rpow_zero).const_mul ((1 / 2 : ℝ) * ν)
    rwa [add_zero, mul_zero] at ht
  obtain ⟨R, hR2, hR_lt⟩ := ((eventually_ge_atTop (2 : ℝ)).and
    (htail_R.eventually (eventually_lt_nhds (half_pos hε)))).exists
  have hR_pos : 0 < R := by linarith
  have hmid_zero : Tendsto (fun k : ℕ ↦
      (1 / 2 : ℝ) * ν * (C₀ * (R * Q R k) ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have hRQ : Tendsto (fun k : ℕ ↦ R * Q R k) atTop (𝓝 0) := by
      have h1 := (hvan R hR_pos).const_mul R
      rwa [mul_zero] at h1
    have hrp := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp hRQ
    rw [Real.zero_rpow (by positivity)] at hrp
    have hm := ((hrp.const_mul C₀).mul_const (C ^ (1 / 2 : ℝ))).const_mul ((1 / 2 : ℝ) * ν)
    rwa [mul_zero, zero_mul, mul_zero] at hm
  filter_upwards [hmid_zero.eventually (eventually_lt_nhds (half_pos hε))] with k hk_lt
  have hnn : 0 ≤ PDE.besselKineticEnergy (ω k) := PDE.besselKineticEnergy_nonneg (hω0 k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hbd := hkin_le hR2 k
  linarith

/-- Exclusion of impulse vanishing along positive-energy sequences: if `ω_k ≥ 0` a.e. on `Π` is
uniformly bounded in `L¹(Π)` and `L²(Π)` with `x₂ ω_k ∈ L¹(Π)` and `qgswEnergy lam (ω_k) → S > 0`
for `lam > 0`, then `sup_{y ∈ Π} ∫_{B_R(y) ∩ Π} x₂ ω_k(x) dx` cannot converge to `0` for every
`R > 0`. -/
theorem not_vanishing_of_maximizing_sequence
    {ω : ℕ → E2 → ℝ} {lam ν C S : ℝ}
    (hlam : 0 < lam) (hS : 0 < S)
    (hω0 : ∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω k x)
    (hωLp : ∀ k, MemLp (ω k) 1 (volume.restrict PDE.upperHalfPlane) ∧
      MemLp (ω k) 2 (volume.restrict PDE.upperHalfPlane))
    (himp : ∀ k, IntegrableOn (fun x ↦ x 1 * ω k x) PDE.upperHalfPlane volume)
    (hmass : ∀ k, (∫ x in PDE.upperHalfPlane, ω k x) ≤ ν)
    (hL2 : ∀ k, (eLpNorm (ω k) 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ C)
    (hE_lim : Tendsto (fun k ↦ qgswEnergy lam (ω k)) atTop (𝓝 S)) :
    ¬ (∀ R > 0,
      Tendsto (fun k ↦
        sSup ((fun y ↦ ∫ x in Metric.ball y R ∩ PDE.upperHalfPlane, x 1 * ω k x) ''
          PDE.upperHalfPlane))
        atTop (𝓝 0)) := by
  intro hvan
  have hkin_zero : Tendsto (fun k ↦ PDE.besselKineticEnergy (ω k)) atTop (𝓝 0) :=
    tendsto_besselKineticEnergy_zero_of_impulse_vanishing hω0 hωLp himp hmass hL2 hvan
  have hle_kin : ∀ k, qgswEnergy lam (ω k) ≤ PDE.besselKineticEnergy (ω k) := fun k ↦ by
    rw [qgswEnergy_apply]
    have hsq_nn : 0 ≤ (1 / (2 * lam)) * ∫ x in PDE.upperHalfPlane, (ω k x) ^ 2 :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hS_le_zero : S ≤ 0 :=
    le_of_tendsto_of_tendsto hE_lim hkin_zero (Eventually.of_forall hle_kin)
  linarith

end Papers.arxiv_2206_02174

end
