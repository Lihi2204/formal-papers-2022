module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v2),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Compactness.Vanishing
public import Papers.arxiv_2206_02174.Multiplier

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Section 5: Horizontal Recentering, Vertical Boundedness, and Weak-Limit Admissibility

Auxiliary estimates for Step 3 (impulse tightness) of the proof of Theorem `5.1` (`\label{lm4.1}`)
in Section 5 (`\label{sect4}`) of Shanfa Lai, Guolin Qin, and Weicheng Zhan, *Existence and
Stability of the Lamb Dipoles for the Quasi-Geostrophic Shallow-Water Equations*
(`main.tex`, `arXiv:2206.02174v2`), proved under standard Lean
axioms:

1. **Horizontal recentering and subset kinetic-energy decomposition**
   (`horizTranslate_tightness_invariance`, `besselKineticEnergy_subset_bounds`,
   `exists_eps_subset_potential_lt`, `memLp_indicator_snd_ball`): invariance of norms, moments,
   and QGSW energy under horizontal translation `horizTranslate`, two-sided local Green quadratic
   bounds around measurable subsets `B ⊆ Π`, and uniform `1 / M` height-split tail control.
2. **Vertical boundedness and origin-centered impulse tightness**
   (`origin_tight_of_impulse_tight`): rules out `y_{k,2} → ∞` along positive-energy maximizing
   sequences (`main.tex` equation `(5.9)` / `\label{4.9}`, lines 1260–1294), upgrading tightness
   around `(0, y_{k,2})` to tightness around `0 ∈ ℝ²`.
3. **Admissibility and exterior tail preservation under weak `L²(Π)` convergence**
   (`admissible_and_tail_of_weak_tight`): proves `ωLim ∈ admissibleSet μ ν`
   (`impulseHalfPlane ωLim = μ`) and `∫_{Π \ B_R(0)} x₂ ωLim dx ≤ ε` (`main.tex` lines 1295–1300).

## Main declarations

* `Papers.«arxiv-2206.02174».horizTranslate_tightness_invariance`: norm, moment, energy, and
  ball-integral invariance under horizontal recentering by `y 0`.
* `Papers.«arxiv-2206.02174».besselKineticEnergy_subset_bounds`,
  `Papers.«arxiv-2206.02174».exists_eps_subset_potential_lt`,
  `Papers.«arxiv-2206.02174».memLp_indicator_snd_ball`: subset kinetic-energy split and tail
  helpers.
* `Papers.«arxiv-2206.02174».origin_tight_of_impulse_tight`: vertical boundedness and
  origin-centered impulse tightness.
* `Papers.«arxiv-2206.02174».admissible_and_tail_of_weak_tight`: weak-`L²(Π)` limit admissibility
  and exterior `x₂`-impulse tail bound.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v2`, Section 5 / `\label{sect4}`):
  - Proof of Theorem `5.1` (`\label{lm4.1}`), Step 3, equations `(5.8)`–`(5.10)`
    (`\label{4.8}`–`\label{4.10}`) and weak-limit admissibility (lines 1255–1300):
    `origin_tight_of_impulse_tight`, `admissible_and_tail_of_weak_tight`.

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

/-! ### 1. Horizontal Translation, Subset Kinetic-Energy Split, and Tail Helpers -/

/-- Horizontal recentering by `y 0` preserves almost-everywhere nonnegativity, `L¹(Π)` and `L²(Π)`
membership and `L²(Π)` norm, total mass, `x₂`-impulse integrability and value, and `qgswEnergy`,
while shifting `B_R(y)` integrals on `Π` to `B_R((0, y₂))`. -/
theorem horizTranslate_tightness_invariance (lam : ℝ) (y : E2) {ω : E2 → ℝ}
    (hω0 : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω x)
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane))
    (himp : IntegrableOn (fun x ↦ x 1 * ω x) PDE.upperHalfPlane volume) :
    (∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ horizTranslate (y 0) ω x) ∧
      MemLp (horizTranslate (y 0) ω) 1 (volume.restrict PDE.upperHalfPlane) ∧
      MemLp (horizTranslate (y 0) ω) 2 (volume.restrict PDE.upperHalfPlane) ∧
      eLpNorm (horizTranslate (y 0) ω) 2 (volume.restrict PDE.upperHalfPlane) =
        eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane) ∧
      (∫ x in PDE.upperHalfPlane, horizTranslate (y 0) ω x) =
        (∫ x in PDE.upperHalfPlane, ω x) ∧
      IntegrableOn (fun x ↦ x 1 * horizTranslate (y 0) ω x) PDE.upperHalfPlane volume ∧
      impulseHalfPlane (horizTranslate (y 0) ω) = impulseHalfPlane ω ∧
      qgswEnergy lam (horizTranslate (y 0) ω) = qgswEnergy lam ω ∧
      ∀ R : ℝ,
        (∫ x in PDE.upperHalfPlane ∩ Metric.ball (!₂[0, y 1] : E2) R,
            x 1 * horizTranslate (y 0) ω x) =
          (∫ x in PDE.upperHalfPlane ∩ Metric.ball y R, x 1 * ω x) ∧
        (∫ x in PDE.upperHalfPlane \ Metric.ball (!₂[0, y 1] : E2) R,
            x 1 * horizTranslate (y 0) ω x) =
          (∫ x in PDE.upperHalfPlane \ Metric.ball y R, x 1 * ω x) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  set c : ℝ := y 0
  have hmp := measurePreserving_add_horizUnit_upperHalfPlane c
  let τ : E2 ≃ₜ E2 := Homeomorph.addRight (c • horizUnit)
  have htr_nn : ∀ᵐ x ∂μU, 0 ≤ horizTranslate c ω x := by
    simpa only [horizTranslate_apply] using hmp.quasiMeasurePreserving.ae hω0
  have htr1 : MemLp (horizTranslate c ω) 1 μU := by
    rw [horizTranslate_def]; exact hω1.comp_measurePreserving hmp
  have htr2 : MemLp (horizTranslate c ω) 2 μU := by
    rw [horizTranslate_def]; exact hω2.comp_measurePreserving hmp
  have hn2 : eLpNorm (horizTranslate c ω) 2 μU = eLpNorm ω 2 μU := by
    rw [horizTranslate_def]; exact eLpNorm_comp_measurePreserving hω2.aestronglyMeasurable hmp
  have htr_mass : (∫ x in PDE.upperHalfPlane, horizTranslate c ω x) =
      ∫ x in PDE.upperHalfPlane, ω x := by
    simpa only [horizTranslate_apply] using hmp.integral_comp τ.measurableEmbedding ω
  have htr_sq : (∫ x in PDE.upperHalfPlane, (horizTranslate c ω x) ^ 2) =
      ∫ x in PDE.upperHalfPlane, (ω x) ^ 2 := by
    simpa only [horizTranslate_apply] using
      hmp.integral_comp τ.measurableEmbedding (fun x ↦ (ω x) ^ 2)
  have himp_comp : (fun x : E2 ↦ x 1 * horizTranslate c ω x) =
      (fun w : E2 ↦ w 1 * ω w) ∘ τ := by ext x; simp [τ, horizTranslate_apply]
  have htr_imp_int :
      IntegrableOn (fun x ↦ x 1 * horizTranslate c ω x) PDE.upperHalfPlane volume := by
    rw [IntegrableOn, himp_comp]
    exact (hmp.integrable_comp_emb τ.measurableEmbedding).mpr himp
  have htr_imp_eq : impulseHalfPlane (horizTranslate c ω) = impulseHalfPlane ω := by
    rw [impulseHalfPlane_def, impulseHalfPlane_def, himp_comp]
    exact hmp.integral_comp τ.measurableEmbedding (fun w ↦ w 1 * ω w)
  have hkin_eq : PDE.besselKineticEnergy (horizTranslate c ω) = PDE.besselKineticEnergy ω := by
    have hfun : horizTranslate c ω = fun w ↦ ω (w + !₂[c, 0]) := by
      ext w; rw [horizTranslate_apply]; congr 1; ext i; fin_cases i <;> simp
    rw [hfun, PDE.besselKineticEnergy_comp_add_horiz]
  have hE_eq : qgswEnergy lam (horizTranslate c ω) = qgswEnergy lam ω := by
    rw [qgswEnergy_apply, qgswEnergy_apply, hkin_eq, htr_sq]
  refine ⟨htr_nn, htr1, htr2, hn2, htr_mass, htr_imp_int, htr_imp_eq, hE_eq, fun R ↦ ?_⟩
  have hmp_vol : MeasurePreserving τ volume volume :=
    measurePreserving_add_right volume (c • horizUnit)
  have hz_add : (!₂[0, y 1] : E2) + c • horizUnit = y := by ext i; fin_cases i <;> simp [c]
  have hpre_U : τ ⁻¹' PDE.upperHalfPlane = PDE.upperHalfPlane := by ext x; simp [τ]
  have hpre_ball : τ ⁻¹' Metric.ball y R = Metric.ball (!₂[0, y 1] : E2) R := by
    ext x; simp only [mem_preimage, mem_ball, τ, Homeomorph.coe_addRight]
    rw [show dist (x + c • horizUnit) y =
      dist (x + c • horizUnit) ((!₂[0, y 1] : E2) + c • horizUnit) by rw [hz_add],
      dist_add_right]
  have hfun : (fun x : E2 ↦ x 1 * horizTranslate c ω x) = fun x ↦ (τ x) 1 * ω (τ x) := by
    ext x; simp [τ, horizTranslate_apply]
  have h1 := hmp_vol.setIntegral_preimage_emb τ.measurableEmbedding
    (fun x : E2 ↦ x 1 * ω x) (PDE.upperHalfPlane ∩ Metric.ball y R)
  rw [Set.preimage_inter, hpre_U, hpre_ball] at h1
  have h2 := hmp_vol.setIntegral_preimage_emb τ.measurableEmbedding
    (fun x : E2 ↦ x 1 * ω x) (PDE.upperHalfPlane \ Metric.ball y R)
  rw [Set.preimage_sdiff, hpre_U, hpre_ball] at h2
  rw [hfun]; exact ⟨h1, h2⟩

/-- For an almost-everywhere nonnegative `ω ∈ L¹(Π) ∩ L²(Π)` and measurable `B ⊆ Π` with
complement `A = Π \ B`, decomposes `2 * PDE.besselKineticEnergy ω` into interior and exterior
potential integrals and bounds `PDE.besselKineticEnergy ω` below and above via the local Green
quadratic form on `B × B` and `∫_Π ω * 𝒢(1_A ω)`. -/
theorem besselKineticEnergy_subset_bounds {ω : E2 → ℝ}
    (hω0 : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω x)
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane))
    {B : Set E2} (hBm : MeasurableSet B) (hB_sub : B ⊆ PDE.upperHalfPlane) :
    let A := PDE.upperHalfPlane \ B
    2 * PDE.besselKineticEnergy ω =
        (∫ x in B, ω x * PDE.besselPotentialHalfPlane ω x) +
          (∫ x in PDE.upperHalfPlane,
            ω x * PDE.besselPotentialHalfPlane (A.indicator ω) x) ∧
      (1 / 2 : ℝ) *
          (∫ x in B, ∫ y in B, ω x * PDE.besselGreenHalfPlane x y * ω y) ≤
        PDE.besselKineticEnergy ω ∧
      PDE.besselKineticEnergy ω ≤
        (1 / 2 : ℝ) *
            (∫ x in B, ∫ y in B, ω x * PDE.besselGreenHalfPlane x y * ω y) +
          (∫ x in PDE.upperHalfPlane,
            ω x * PDE.besselPotentialHalfPlane (A.indicator ω) x) := by
  intro A
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hAm : MeasurableSet A := PDE.measurableSet_upperHalfPlane.diff hBm
  have hA_sub : A ⊆ PDE.upperHalfPlane := Set.sdiff_subset
  have hB1 : MemLp (B.indicator ω) 1 μU := hω1.indicator hBm.nullMeasurableSet
  have hB2 : MemLp (B.indicator ω) 2 μU := hω2.indicator hBm.nullMeasurableSet
  have hA1 : MemLp (A.indicator ω) 1 μU := hω1.indicator hAm.nullMeasurableSet
  have hA2 : MemLp (A.indicator ω) 2 μU := hω2.indicator hAm.nullMeasurableSet
  have hB_nn : ∀ᵐ x ∂μU, 0 ≤ B.indicator ω x :=
    hω0.mono fun x hx ↦ Set.indicator_nonneg (fun _ _ ↦ hx) x
  have hA_nn : ∀ᵐ x ∂μU, 0 ≤ A.indicator ω x :=
    hω0.mono fun x hx ↦ Set.indicator_nonneg (fun _ _ ↦ hx) x
  have hae_sum : ω =ᵐ[μU] B.indicator ω + A.indicator ω := by
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hxU
    by_cases hxB : x ∈ B
    · simp [A, hxB]
    · have hxA : x ∈ A := ⟨hxU, hxB⟩; simp [hxB, hxA]
  have hkin_sum : PDE.besselKineticEnergy ω =
      PDE.besselKineticEnergy (B.indicator ω) + PDE.besselKineticEnergy (A.indicator ω) +
        ∫ x in PDE.upperHalfPlane,
          B.indicator ω x * PDE.besselPotentialHalfPlane (A.indicator ω) x := by
    have heq : PDE.besselKineticEnergy ω =
        PDE.besselKineticEnergy (B.indicator ω + A.indicator ω) := by
      rw [PDE.besselKineticEnergy_def, PDE.besselKineticEnergy_def]; congr 1
      refine integral_congr_ae (hae_sum.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, besselPotentialHalfPlane_congr_ae hae_sum x]
    rw [heq, PDE.besselKineticEnergy_add hB1 hB2 hA1 hA2]
  have hsplit_2E : 2 * PDE.besselKineticEnergy ω =
      (∫ x in B, ω x * PDE.besselPotentialHalfPlane ω x) +
        ∫ x in PDE.upperHalfPlane, ω x * PDE.besselPotentialHalfPlane (A.indicator ω) x := by
    have hint_ω := PDE.integrableOn_mul_besselPotentialHalfPlane hω1 hω1 hω2
    have h1 : 2 * PDE.besselKineticEnergy ω =
        ∫ x in PDE.upperHalfPlane, ω x * PDE.besselPotentialHalfPlane ω x := by
      rw [PDE.besselKineticEnergy_def]; ring
    have h2 : (∫ x in PDE.upperHalfPlane, ω x * PDE.besselPotentialHalfPlane ω x) =
        (∫ x in B, ω x * PDE.besselPotentialHalfPlane ω x) +
          ∫ x in A, ω x * PDE.besselPotentialHalfPlane ω x := by
      conv_lhs => rw [← Set.union_sdiff_cancel hB_sub]
      exact setIntegral_union disjoint_sdiff_self_right hAm (hint_ω.mono_set hB_sub)
        (hint_ω.mono_set hA_sub)
    have hind_A : (∫ x in PDE.upperHalfPlane, A.indicator ω x * PDE.besselPotentialHalfPlane ω x) =
        ∫ x in A, ω x * PDE.besselPotentialHalfPlane ω x := by
      have hfn : (fun x ↦ A.indicator ω x * PDE.besselPotentialHalfPlane ω x) =
          A.indicator (fun x ↦ ω x * PDE.besselPotentialHalfPlane ω x) := by
        ext x; by_cases hxA : x ∈ A <;> simp [hxA]
      have hA_inter : A ∩ PDE.upperHalfPlane = A := Set.inter_eq_left.mpr hA_sub
      rw [hfn, integral_indicator hAm, Measure.restrict_restrict hAm, hA_inter]
    rw [h1, h2, ← hind_A, PDE.integral_mul_besselPotentialHalfPlane_symm hA1 hω1 hω2]
  have hB_quad : PDE.besselKineticEnergy (B.indicator ω) =
      (1 / 2 : ℝ) * ∫ x in B, ∫ y in B, ω x * PDE.besselGreenHalfPlane x y * ω y := by
    rw [PDE.besselKineticEnergy_def]; congr 1
    have hB_inter : B ∩ PDE.upperHalfPlane = B := Set.inter_eq_left.mpr hB_sub
    have hpt : (fun x : E2 ↦ B.indicator ω x * PDE.besselPotentialHalfPlane (B.indicator ω) x) =
        B.indicator (fun x ↦ ∫ y in B, ω x * PDE.besselGreenHalfPlane x y * ω y) := by
      ext x; by_cases hxB : x ∈ B
      · rw [indicator_of_mem hxB, indicator_of_mem hxB, PDE.besselPotentialHalfPlane_def,
          ← integral_const_mul]
        have hfn : (fun y : E2 ↦ ω x * (PDE.besselGreenHalfPlane x y * B.indicator ω y)) =
            B.indicator (fun y ↦ ω x * PDE.besselGreenHalfPlane x y * ω y) := by
          ext y; by_cases hyB : y ∈ B <;> simp [hyB, mul_assoc]
        rw [hfn, integral_indicator hBm, Measure.restrict_restrict hBm, hB_inter]
      · simp [hxB]
    rw [hpt, integral_indicator hBm, Measure.restrict_restrict hBm, hB_inter]
  have hEA_nn : 0 ≤ PDE.besselKineticEnergy (A.indicator ω) := PDE.besselKineticEnergy_nonneg hA_nn
  have hcross_nn : 0 ≤ ∫ x in PDE.upperHalfPlane,
      B.indicator ω x * PDE.besselPotentialHalfPlane (A.indicator ω) x :=
    integral_nonneg_of_ae ((ae_restrict_mem PDE.measurableSet_upperHalfPlane).and hB_nn |>.mono
      fun x ⟨hxU, hxB_nn⟩ ↦ mul_nonneg hxB_nn
        (PDE.besselPotentialHalfPlane_nonneg hA_nn (PDE.mem_upperHalfPlane_iff.mp hxU).le))
  have hA_int_nn : 0 ≤ ∫ x in PDE.upperHalfPlane,
      A.indicator ω x * PDE.besselPotentialHalfPlane (A.indicator ω) x :=
    integral_nonneg_of_ae ((ae_restrict_mem PDE.measurableSet_upperHalfPlane).and hA_nn |>.mono
      fun x ⟨hxU, hxA_nn⟩ ↦ mul_nonneg hxA_nn
        (PDE.besselPotentialHalfPlane_nonneg hA_nn (PDE.mem_upperHalfPlane_iff.mp hxU).le))
  have hEA_le : PDE.besselKineticEnergy (A.indicator ω) ≤
      ∫ x in PDE.upperHalfPlane,
        A.indicator ω x * PDE.besselPotentialHalfPlane (A.indicator ω) x := by
    rw [PDE.besselKineticEnergy_def]; linarith
  have hsum_AB :
      (∫ x in PDE.upperHalfPlane,
          A.indicator ω x * PDE.besselPotentialHalfPlane (A.indicator ω) x) +
        (∫ x in PDE.upperHalfPlane,
          B.indicator ω x * PDE.besselPotentialHalfPlane (A.indicator ω) x) =
      ∫ x in PDE.upperHalfPlane, ω x * PDE.besselPotentialHalfPlane (A.indicator ω) x := by
    rw [← integral_add (PDE.integrableOn_mul_besselPotentialHalfPlane hA1 hA1 hA2)
      (PDE.integrableOn_mul_besselPotentialHalfPlane hB1 hA1 hA2)]
    exact integral_congr_ae (hae_sum.mono fun x hx ↦ by
      dsimp only [Pi.add_apply] at hx ⊢; rw [hx]; ring)
  exact ⟨hsplit_2E, by linarith, by linarith⟩

/-- Given mass bound `ν > 0`, `L²(Π)` bound `C`, and target tolerance `η > 0`, produces `ε > 0`
such that any nonnegative `ω ∈ L¹(Π) ∩ L²(Π)` with mass `≤ ν`, `L²(Π)` norm `≤ C`, and subset
impulse `∫_A y₂ ω(y) dy ≤ ε` on measurable `A ⊆ Π` satisfies
`∫_Π ω(x) 𝒢(1_A ω)(x) dx < η`. -/
theorem exists_eps_subset_potential_lt {ν C η : ℝ} (hν : 0 < ν) (hη : 0 < η) :
    ∃ ε > 0, ∀ {ω : E2 → ℝ} {A : Set E2},
      (∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω x) →
      MemLp ω 1 (volume.restrict PDE.upperHalfPlane) →
      MemLp ω 2 (volume.restrict PDE.upperHalfPlane) →
      IntegrableOn (fun x ↦ x 1 * ω x) A volume →
      MeasurableSet A → A ⊆ PDE.upperHalfPlane →
      (∫ x in PDE.upperHalfPlane, ω x) ≤ ν →
      (eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ C →
      (∫ y in A, y 1 * ω y) ≤ ε →
      ∫ x in PDE.upperHalfPlane, ω x * PDE.besselPotentialHalfPlane (A.indicator ω) x < η := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  set C₀ : ℝ := (eLpNorm PDE.besselFundamental2D 4 volume).toReal
  let stripSq : ℝ → ℝ := fun M ↦
    sSup ((fun x ↦ ∫ w in {w : E2 | 0 < w 1 ∧ w 1 < 1 / M},
      PDE.besselGreenHalfPlane x w ^ 2) '' PDE.upperHalfPlane)
  have hst_tend : Tendsto (fun M : ℝ ↦ ν * (C * stripSq M ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hrp := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp
      tendsto_sup_strip_besselGreenHalfPlane_sq_inv_atTop
    rw [Real.zero_rpow (by positivity)] at hrp
    have hc := (hrp.const_mul C).const_mul ν
    rwa [mul_zero, mul_zero] at hc
  obtain ⟨M, hM_gt1, hM_lt⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (hst_tend.eventually (eventually_lt_nhds (half_pos hη)))).exists
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
  have heps_tend : Tendsto
      (fun ε : ℝ ↦ ν * (C₀ * (M * ε) ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ ν * (C₀ * (M * ε) ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ))) :=
      continuous_const.mul ((continuous_const.mul
        ((continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr (by positivity))).mul
        continuous_const)
    have h0 := hcont.tendsto 0
    rw [mul_zero, Real.zero_rpow (by positivity), mul_zero, zero_mul, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε_pos, hε_lt⟩ := ((eventually_mem_nhdsWithin).and
    (heps_tend.eventually (eventually_lt_nhds (half_pos hη)))).exists
  change 0 < ε at hε_pos
  have hst_nn : 0 ≤ stripSq M := by
    obtain ⟨x₀, hx₀⟩ := PDE.nonempty_upperHalfPlane
    have hbdd : BddAbove ((fun x ↦ ∫ w in {w : E2 | 0 < w 1 ∧ w 1 < 1 / M},
        PDE.besselGreenHalfPlane x w ^ 2) '' PDE.upperHalfPlane) := by
      refine ⟨∫ z : E2, PDE.besselFundamental2D z ^ 2, ?_⟩
      rintro _ ⟨x, hxU, rfl⟩
      let strip : Set E2 := {w : E2 | 0 < w 1 ∧ w 1 < 1 / M}
      have hstrip_sub : strip ⊆ PDE.upperHalfPlane :=
        fun _ hw ↦ PDE.mem_upperHalfPlane_iff.mpr hw.1
      have hdom : Integrable (fun w : E2 ↦ PDE.besselFundamental2D (x - w) ^ 2) volume := by
        have hcomm : (fun w : E2 ↦ PDE.besselFundamental2D (x - w) ^ 2) =
            fun w : E2 ↦ PDE.besselFundamental2D (w - x) ^ 2 := by
          ext w; rw [PDE.besselFundamental2D_sub_comm]
        rw [hcomm]; exact PDE.integrable_besselFundamental2D_sq.comp_sub_right x
      have hae_G : ∀ᵐ w ∂volume.restrict strip,
          0 ≤ PDE.besselGreenHalfPlane x w ∧
            PDE.besselGreenHalfPlane x w ^ 2 ≤ PDE.besselFundamental2D (x - w) ^ 2 := by
        filter_upwards [ae_mono (Measure.restrict_mono hstrip_sub le_rfl)
          (PDE.ae_besselGreenHalfPlane_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le)]
          with w hw_nn
        exact ⟨hw_nn,
          pow_le_pow_left₀ hw_nn (PDE.besselGreenHalfPlane_le_besselFundamental2D x w) 2⟩
      have hG_sq : IntegrableOn (fun w ↦ PDE.besselGreenHalfPlane x w ^ 2) strip volume :=
        hdom.integrableOn.mono'
          (PDE.measurable_besselGreenHalfPlane.comp
            (measurable_const.prodMk measurable_id) |>.pow_const 2).aestronglyMeasurable
          (hae_G.mono fun _ hw ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le hw.2)
      exact (integral_mono_ae hG_sq hdom.integrableOn (hae_G.mono fun _ hw ↦ hw.2)).trans
        ((setIntegral_le_integral hdom (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans_eq
          (integral_sub_left_eq_self (fun z : E2 ↦ PDE.besselFundamental2D z ^ 2) volume x))
    exact (integral_nonneg fun _ ↦ sq_nonneg _).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  refine ⟨ε, hε_pos, fun {ω A} hω0 hω1 hω2 himpA hAm hA_sub hmass hL2 hA_le ↦ ?_⟩
  have hbd := integral_mul_besselPotential_subset_le hω0 hω1 hω0 hω1 hω2 himpA hAm hA_sub hM_pos
  have hn1_le : (eLpNorm ω 1 μU).toReal ≤ ν :=
    (eLpNorm_one_toReal_eq_integral hω1 hω0).trans_le hmass
  have hA_nn : 0 ≤ ∫ y in A, y 1 * ω y :=
    setIntegral_nonneg_of_ae_restrict ((ae_restrict_mem hAm).and
      (ae_restrict_of_ae_restrict_of_subset hA_sub hω0) |>.mono fun y ⟨hy, hy_nn⟩ ↦
        mul_nonneg (PDE.mem_upperHalfPlane_iff.mp (hA_sub hy)).le hy_nn)
  have hstep : (eLpNorm ω 1 μU).toReal *
        (C₀ * (M * ∫ y in A, y 1 * ω y) ^ (1 / 2 : ℝ) * (eLpNorm ω 2 μU).toReal ^ (1 / 2 : ℝ) +
          (eLpNorm ω 2 μU).toReal * stripSq M ^ (1 / 2 : ℝ)) ≤
      ν * (C₀ * (M * ε) ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) + C * stripSq M ^ (1 / 2 : ℝ)) := by
    have hn1_nn : 0 ≤ (eLpNorm ω 1 μU).toReal := ENNReal.toReal_nonneg
    have hn2_nn : 0 ≤ (eLpNorm ω 2 μU).toReal := ENNReal.toReal_nonneg
    have hC₀_nn : 0 ≤ C₀ := ENNReal.toReal_nonneg
    have hprod_nn : 0 ≤ C₀ * (M * ε) ^ (1 / 2 : ℝ) := by positivity
    have hinner_nn : 0 ≤ C₀ * (M * ∫ y in A, y 1 * ω y) ^ (1 / 2 : ℝ) *
        (eLpNorm ω 2 μU).toReal ^ (1 / 2 : ℝ) +
        (eLpNorm ω 2 μU).toReal * stripSq M ^ (1 / 2 : ℝ) := by positivity
    gcongr
  exact (hbd.trans hstep).trans_lt (by linarith [hM_lt, hε_lt])

/-- The truncated vertical coordinate `(Π ∩ B_R(0)).indicator (fun x ↦ x 1)` belongs to `L²(Π)`. -/
theorem memLp_indicator_snd_ball (R : ℝ) :
    MemLp ((PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R).indicator (fun x : E2 ↦ x 1)) 2
      (volume.restrict PDE.upperHalfPlane) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let S : Set E2 := PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R
  have hSm : MeasurableSet S := PDE.measurableSet_upperHalfPlane.inter measurableSet_ball
  have hS_inter : S ∩ PDE.upperHalfPlane = S := inter_eq_left.mpr inter_subset_left
  have hS_fin : μU S ≠ (∞ : ℝ≥0∞) := by
    dsimp only [μU]; rw [Measure.restrict_apply hSm, hS_inter]
    exact ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hconst : MemLp (S.indicator (fun _ : E2 ↦ max R 0)) 2 μU :=
    memLp_indicator_const 2 hSm.nullMeasurableSet (max R 0) (Or.inr hS_fin)
  refine hconst.mono'
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable).indicator
      hSm).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, indicator_of_mem hx,
      Real.norm_of_nonneg (PDE.mem_upperHalfPlane_iff.mp hx.1).le]
    have hx_norm : ‖x‖ < R := by simpa [mem_ball_zero_iff] using hx.2
    have hx1_le : |x 1| ≤ ‖x‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg x)
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
      nlinarith [sq_nonneg (x 0)]
    exact ((le_abs_self _).trans (hx1_le.trans hx_norm.le)).trans (le_max_left R 0)
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero]

/-! ### 2. Vertical Boundedness and Origin-Centered Impulse Tightness -/

private lemma setIntegral_ball_pot_lt_of_large_height {ω : E2 → ℝ} {y₂ R₀ ν C μ S : ℝ}
    (hν : 0 < ν) (hC_nn : 0 ≤ C) (hS_pos : 0 < S)
    (hω0 : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω x)
    (hω1 : MemLp ω 1 (volume.restrict PDE.upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict PDE.upperHalfPlane))
    (himp : IntegrableOn (fun x ↦ x 1 * ω x) PDE.upperHalfPlane volume)
    (hmass : (∫ x in PDE.upperHalfPlane, ω x) ≤ ν)
    (hL2 : (eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ C)
    (himp_le : impulseHalfPlane ω ≤ 2 * μ)
    (hy_gt : R₀ + 1 + 6 * ((eLpNorm PDE.besselFundamental2D 4 volume).toReal *
      ν ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) * μ) / S < y₂) :
    ∫ x in PDE.upperHalfPlane ∩ Metric.ball (!₂[0, y₂] : E2) R₀,
      ω x * PDE.besselPotentialHalfPlane ω x < S / 3 := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  set K_pot : ℝ := (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
    ν ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ)
  have hK_pot_nn : 0 ≤ K_pot := by dsimp only [K_pot]; positivity
  set z : E2 := !₂[0, y₂]
  let B : Set E2 := PDE.upperHalfPlane ∩ Metric.ball z R₀
  have hBm : MeasurableSet B := PDE.measurableSet_upperHalfPlane.inter measurableSet_ball
  set D : ℝ := y₂ - R₀
  have hD_gt1 : 1 < D := by
    have hnn : 0 ≤ 6 * (K_pot * μ) / S := by
      have himp_nn : 0 ≤ impulseHalfPlane ω := by
        rw [impulseHalfPlane_def]
        exact integral_nonneg_of_ae
          ((ae_restrict_mem PDE.measurableSet_upperHalfPlane).and hω0 |>.mono fun x ⟨hxU, hx⟩ ↦
            mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le hx)
      have hμ0 : 0 ≤ μ := by linarith [himp_nn, himp_le]
      positivity
    dsimp only [D, K_pot] at hy_gt hnn ⊢
    linarith
  have hD_pos : 0 < D := zero_lt_one.trans hD_gt1
  have hD_gt_bound : 6 * (K_pot * μ) / S < D := by dsimp only [D, K_pot] at hy_gt ⊢; linarith
  have hn1_le : (eLpNorm ω 1 μU).toReal ≤ ν :=
    (eLpNorm_one_toReal_eq_integral hω1 hω0).trans_le hmass
  have hpot_le : ∀ x ∈ PDE.upperHalfPlane, PDE.besselPotentialHalfPlane ω x ≤ K_pot := by
    intro x hxU
    refine ((le_abs_self _).trans (PDE.abs_besselPotentialHalfPlane_le hω1 hω2
      (PDE.mem_upperHalfPlane_iff.mp hxU).le)).trans ?_
    dsimp only [K_pot]
    have hn1_nn : 0 ≤ (eLpNorm ω 1 μU).toReal := ENNReal.toReal_nonneg
    have hn2_nn : 0 ≤ (eLpNorm ω 2 μU).toReal := ENNReal.toReal_nonneg
    have hprod_nn : 0 ≤ (eLpNorm PDE.besselFundamental2D 4 volume).toReal *
        ν ^ (1 / 2 : ℝ) := by positivity
    gcongr
  have hω_B : IntegrableOn ω B volume :=
    (show IntegrableOn ω PDE.upperHalfPlane volume from
      memLp_one_iff_integrable.mp hω1).mono_set inter_subset_left
  have himp_B : IntegrableOn (fun x ↦ x 1 * ω x) B volume := himp.mono_set inter_subset_left
  have hae_B_ω : ∀ᵐ x ∂volume.restrict B, ω x ≤ D⁻¹ * (x 1 * ω x) := by
    filter_upwards [ae_restrict_mem hBm,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hω0] with x hx hx_nn
    have hdist : ‖x - z‖ < R₀ := by simpa [mem_ball, dist_eq_norm] using hx.2
    have h1_diff : |x 1 - y₂| ≤ ‖x - z‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
      simp only [PiLp.sub_apply, z]
      change (x 1 - y₂) ^ 2 ≤ (x 0 - 0) ^ 2 + (x 1 - y₂) ^ 2
      nlinarith [sq_nonneg (x 0 - 0)]
    have hD_le_x1 : D ≤ x 1 := by
      have hb := (abs_sub_le_iff.mp (h1_diff.trans hdist.le)).2
      dsimp only [D]; linarith
    have h1_le : 1 ≤ D⁻¹ * x 1 := by rw [inv_mul_eq_div, one_le_div hD_pos]; exact hD_le_x1
    calc ω x = 1 * ω x := (one_mul _).symm
      _ ≤ (D⁻¹ * x 1) * ω x := mul_le_mul_of_nonneg_right h1_le hx_nn
      _ = D⁻¹ * (x 1 * ω x) := mul_assoc _ _ _
  have hae_imp_nn : ∀ᵐ x ∂μU, 0 ≤ x 1 * ω x :=
    (ae_restrict_mem PDE.measurableSet_upperHalfPlane).and hω0 |>.mono fun x ⟨hxU, hx_nn⟩ ↦
      mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le hx_nn
  have hmass_B : ∫ x in B, ω x ≤ D⁻¹ * (2 * μ) := by
    calc ∫ x in B, ω x
        ≤ ∫ x in B, D⁻¹ * (x 1 * ω x) := integral_mono_ae hω_B (himp_B.const_mul D⁻¹) hae_B_ω
      _ = D⁻¹ * ∫ x in B, x 1 * ω x := integral_const_mul _ _
      _ ≤ D⁻¹ * impulseHalfPlane ω := by
          rw [impulseHalfPlane_def]
          exact mul_le_mul_of_nonneg_left
            (setIntegral_mono_set himp hae_imp_nn inter_subset_left.eventuallySubset)
            (inv_nonneg.mpr hD_pos.le)
      _ ≤ D⁻¹ * (2 * μ) := mul_le_mul_of_nonneg_left himp_le (inv_nonneg.mpr hD_pos.le)
  have hae_pot_B : ∀ᵐ x ∂volume.restrict B,
      ω x * PDE.besselPotentialHalfPlane ω x ≤ ω x * K_pot := by
    filter_upwards [ae_restrict_mem hBm,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hω0] with x hx hx_nn
    exact mul_le_mul_of_nonneg_left (hpot_le x hx.1) hx_nn
  have hint_pot_B : IntegrableOn (fun x ↦ ω x * PDE.besselPotentialHalfPlane ω x) B volume :=
    (PDE.integrableOn_mul_besselPotentialHalfPlane hω1 hω1 hω2).mono_set inter_subset_left
  have hprod_le : ∫ x in B, ω x * PDE.besselPotentialHalfPlane ω x ≤ K_pot * (2 * μ) / D := by
    calc ∫ x in B, ω x * PDE.besselPotentialHalfPlane ω x
        ≤ ∫ x in B, ω x * K_pot := integral_mono_ae hint_pot_B (hω_B.mul_const K_pot) hae_pot_B
      _ = (∫ x in B, ω x) * K_pot := integral_mul_const _ _
      _ ≤ (D⁻¹ * (2 * μ)) * K_pot := mul_le_mul_of_nonneg_right hmass_B hK_pot_nn
      _ = K_pot * (2 * μ) / D := by ring
  have hstrict : K_pot * (2 * μ) / D < S / 3 := by
    rw [div_lt_iff₀ hD_pos]
    have hmul := (div_lt_iff₀ hS_pos).mp hD_gt_bound
    nlinarith
  exact hprod_le.trans_lt hstrict

/-- For a horizontally recentered maximizing sequence `ω₁ k` whose `x₂`-impulse is tight around
`(0, y_{k,2}) ∈ Π`, the vertical heights `y_{k,2}` are uniformly bounded above and `x₂ ω₁ k` is
impulse-tight around `0 ∈ ℝ²`. -/
theorem origin_tight_of_impulse_tight
    {ω₁ : ℕ → E2 → ℝ} {y : ℕ → E2} {lam μ ν C : ℝ}
    (hlam : 1 < lam) (hμ : 0 < μ) (hν : 0 < ν)
    (hyU : ∀ k, y k ∈ PDE.upperHalfPlane)
    (hω₁0 : ∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ω₁ k x)
    (hω₁1 : ∀ k, MemLp (ω₁ k) 1 (volume.restrict PDE.upperHalfPlane))
    (hω₁2 : ∀ k, MemLp (ω₁ k) 2 (volume.restrict PDE.upperHalfPlane))
    (himp₁ : ∀ k, IntegrableOn (fun x ↦ x 1 * ω₁ k x) PDE.upperHalfPlane volume)
    (hmass₁ : ∀ k, (∫ x in PDE.upperHalfPlane, ω₁ k x) ≤ ν)
    (hL2₁ : ∀ k, (eLpNorm (ω₁ k) 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ C)
    (himp_lim : Tendsto (fun k ↦ impulseHalfPlane (ω₁ k)) atTop (𝓝 μ))
    (hE_lim : Tendsto (fun k ↦ qgswEnergy lam (ω₁ k)) atTop (𝓝 (supEnergy μ ν lam)))
    (htight_z : ∀ ε > 0, ∃ R > 0,
      (∀ᶠ k in atTop,
        μ - ε ≤ ∫ x in PDE.upperHalfPlane ∩ Metric.ball (!₂[0, y k 1] : E2) R, x 1 * ω₁ k x) ∧
      (∀ k, ∫ x in PDE.upperHalfPlane \ Metric.ball (!₂[0, y k 1] : E2) R, x 1 * ω₁ k x ≤ ε)) :
    ∀ ε > 0, ∃ R > 0,
      (∀ᶠ k in atTop,
        μ - ε ≤ ∫ x in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R, x 1 * ω₁ k x) ∧
      (∀ k, ∫ x in PDE.upperHalfPlane \ Metric.ball (0 : E2) R, x 1 * ω₁ k x ≤ ε) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg.trans (hL2₁ 0)
  obtain ⟨-, -, hS_pos, -⟩ := supEnergy_pos_and_le hlam hμ hν
  set S : ℝ := supEnergy μ ν lam
  obtain ⟨ε₀, hε₀_pos, htail_lt⟩ := exists_eps_subset_potential_lt (C := C) hν
    (by positivity : 0 < 2 * S / 3)
  obtain ⟨R₀, _, -, hR₀_ext⟩ := htight_z ε₀ hε₀_pos
  have hev_E : ∀ᶠ k in atTop, S / 2 ≤ PDE.besselKineticEnergy (ω₁ k) := by
    filter_upwards [hE_lim.eventually (eventually_gt_nhds (half_lt_self hS_pos))] with k hk
    rw [qgswEnergy_apply] at hk
    have hsq : 0 ≤ (1 / (2 * lam)) * ∫ x in PDE.upperHalfPlane, (ω₁ k x) ^ 2 :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hev_imp : ∀ᶠ k in atTop, impulseHalfPlane (ω₁ k) ≤ 2 * μ :=
    himp_lim.eventually (eventually_le_nhds (by linarith))
  set Y_ev : ℝ := R₀ + 1 + 6 * ((eLpNorm PDE.besselFundamental2D 4 volume).toReal *
    ν ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) * μ) / S
  have hev_y : ∀ᶠ k in atTop, y k 1 ≤ Y_ev := by
    filter_upwards [hev_E, hev_imp] with k hkE hkImp
    by_contra! hy_gt
    let B : Set E2 := PDE.upperHalfPlane ∩ Metric.ball (!₂[0, y k 1] : E2) R₀
    let A : Set E2 := PDE.upperHalfPlane \ B
    have hBm : MeasurableSet B := PDE.measurableSet_upperHalfPlane.inter measurableSet_ball
    have hAm : MeasurableSet A := PDE.measurableSet_upperHalfPlane.diff hBm
    have hA_eq : A = PDE.upperHalfPlane \ Metric.ball (!₂[0, y k 1] : E2) R₀ := by
      ext x; simp [A, B]
    have hsplit := (besselKineticEnergy_subset_bounds (hω₁0 k) (hω₁1 k) (hω₁2 k)
      hBm inter_subset_left).1
    have hB_lt := setIntegral_ball_pot_lt_of_large_height hν hC_nn hS_pos (hω₁0 k) (hω₁1 k)
      (hω₁2 k) (himp₁ k) (hmass₁ k) (hL2₁ k) hkImp hy_gt
    have hA_lt := htail_lt (hω₁0 k) (hω₁1 k) (hω₁2 k) ((himp₁ k).mono_set Set.sdiff_subset) hAm
      Set.sdiff_subset (hmass₁ k) (hL2₁ k)
      (by change ∫ w in A, w 1 * ω₁ k w ≤ ε₀; rw [hA_eq]; exact hR₀_ext k)
    linarith [hkE, hsplit, hB_lt, hA_lt]
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_y
  have hfin_max : ∀ n : ℕ, ∃ B > 0, ∀ k < n, y k 1 ≤ B := fun n ↦ by
    induction n with
    | zero => exact ⟨1, zero_lt_one, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨B, hB_pos, hB⟩ := ih
      refine ⟨max B (y m 1), lt_of_lt_of_le hB_pos (le_max_left _ _), fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact (hB k hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := hfin_max K₀
  set Y : ℝ := max Y_ev B₀
  have hY_pos : 0 < Y := lt_of_lt_of_le hB₀_pos (le_max_right _ _)
  have hy_le : ∀ k : ℕ, y k 1 ≤ Y := fun k ↦ by
    rcases lt_or_ge k K₀ with hlt | hge
    · exact (hB₀ k hlt).trans (le_max_right _ _)
    · exact (hK₀ k hge).trans (le_max_left _ _)
  have hball_sub_all : ∀ (R_y : ℝ) (k : ℕ),
      Metric.ball (!₂[0, y k 1] : E2) R_y ⊆ Metric.ball (0 : E2) (R_y + Y) := fun R_y k x hx ↦ by
    rw [mem_ball, dist_zero_right]
    have hzk_norm : ‖(!₂[0, y k 1] : E2)‖ = y k 1 := by
      have hpos : 0 < y k 1 := PDE.mem_upperHalfPlane_iff.mp (hyU k)
      have hsq : ‖(!₂[0, y k 1] : E2)‖ ^ 2 = (y k 1) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (!₂[0, y k 1] : E2), hpos]
    calc ‖x‖ ≤ dist x (!₂[0, y k 1] : E2) + ‖(!₂[0, y k 1] : E2)‖ := by
          rw [dist_eq_norm]; exact norm_le_norm_sub_add x _
      _ < R_y + Y := add_lt_add_of_lt_of_le (mem_ball.mp hx) (hzk_norm.trans_le (hy_le k))
  intro ε hε
  obtain ⟨R_y, hRy_pos, hRy_int, hRy_ext⟩ := htight_z ε hε
  refine ⟨R_y + Y, add_pos hRy_pos hY_pos, ?_, fun k ↦ ?_⟩
  · filter_upwards [hRy_int] with k hk
    have hae_nn : ∀ᵐ x ∂volume.restrict (PDE.upperHalfPlane ∩ Metric.ball (0 : E2) (R_y + Y)),
        0 ≤ x 1 * ω₁ k x := by
      filter_upwards [ae_restrict_mem (PDE.measurableSet_upperHalfPlane.inter measurableSet_ball),
        ae_restrict_of_ae_restrict_of_subset inter_subset_left (hω₁0 k)] with x hx hx_nn
      exact mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hx.1).le hx_nn
    exact hk.trans (setIntegral_mono_set ((himp₁ k).mono_set inter_subset_left) hae_nn
      (Set.inter_subset_inter_right PDE.upperHalfPlane (hball_sub_all R_y k)).eventuallySubset)
  · have hae_nn : ∀ᵐ x ∂volume.restrict
        (PDE.upperHalfPlane \ Metric.ball (!₂[0, y k 1] : E2) R_y), 0 ≤ x 1 * ω₁ k x := by
      filter_upwards [ae_restrict_mem
        (PDE.measurableSet_upperHalfPlane.diff measurableSet_ball),
        ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset (hω₁0 k)] with x hx hx_nn
      exact mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hx.1).le hx_nn
    exact (setIntegral_mono_set ((himp₁ k).mono_set Set.sdiff_subset) hae_nn
      (Set.sdiff_subset_sdiff_right (hball_sub_all R_y k)).eventuallySubset).trans (hRy_ext k)

/-! ### 3. Weak-`L²(Π)` Limit Admissibility and Exterior Impulse Tail -/

private lemma tendsto_setIntegral_snd_mul_ball_of_weak (R : ℝ)
    {u : ℕ → Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    {uLim : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    (hu_weak : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) (u j))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) uLim))) :
    Tendsto
      (fun j ↦ ∫ x in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R, x 1 * (u j : E2 → ℝ) x)
      atTop
      (𝓝 (∫ x in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R, x 1 * (uLim : E2 → ℝ) x)) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let S : Set E2 := PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R
  have hSm : MeasurableSet S := PDE.measurableSet_upperHalfPlane.inter measurableSet_ball
  have hS_inter : S ∩ PDE.upperHalfPlane = S := inter_eq_left.mpr inter_subset_left
  have hw : MemLp (S.indicator (fun x : E2 ↦ x 1)) 2 μU := memLp_indicator_snd_ball R
  let wLp : Lp ℝ 2 μU := hw.toLp (S.indicator (fun x : E2 ↦ x 1))
  have heval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak (innerSL ℝ wLp)
  have hrep : ∀ v : Lp ℝ 2 μU, innerSL ℝ wLp v = ∫ x in S, x 1 * (v : E2 → ℝ) x := fun v ↦ by
    rw [innerSL_apply_apply, MeasureTheory.L2.inner_def]
    have hae : (fun x : E2 ↦ ⟪(wLp : E2 → ℝ) x, (v : E2 → ℝ) x⟫_ℝ) =ᵐ[μU]
        S.indicator (fun x ↦ x 1 * (v : E2 → ℝ) x) := by
      filter_upwards [hw.coeFn_toLp] with x hx
      dsimp only [wLp]; rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, hx]
      by_cases hxs : x ∈ S <;> simp [hxs, mul_comm (x 1)]
    rw [integral_congr_ae hae, integral_indicator hSm, Measure.restrict_restrict hSm, hS_inter]
  simpa only [hrep] using heval

/-- If an almost-everywhere nonnegative sequence `ωSeq` with mass `≤ ν`, `impulseHalfPlane → μ`,
and `x₂`-impulse tight around `0 ∈ ℝ²` converges weakly in `L²(Π)` to `uLim`, then
`(uLim : E2 → ℝ) ∈ admissibleSet μ ν` (`impulseHalfPlane (uLim : E2 → ℝ) = μ`) and any eventual
interior lower bound `μ - ε ≤ ∫_{Π ∩ B_R(0)} x₂ ωSeq_j` yields the exterior tail bound
`∫_{Π \ B_R(0)} x₂ uLim ≤ ε`. -/
theorem admissible_and_tail_of_weak_tight
    {ωSeq : ℕ → E2 → ℝ} {u : ℕ → Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)}
    {uLim : Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)} {μ ν : ℝ}
    (hν : 0 < ν)
    (hω0 : ∀ j, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ωSeq j x)
    (hω1 : ∀ j, MemLp (ωSeq j) 1 (volume.restrict PDE.upperHalfPlane))
    (himp : ∀ j, IntegrableOn (fun x ↦ x 1 * ωSeq j x) PDE.upperHalfPlane volume)
    (hmass : ∀ j, (∫ x in PDE.upperHalfPlane, ωSeq j x) ≤ ν)
    (himp_lim : Tendsto (fun j ↦ impulseHalfPlane (ωSeq j)) atTop (𝓝 μ))
    (hu_coe : ∀ j, (u j : E2 → ℝ) =ᵐ[volume.restrict PDE.upperHalfPlane] ωSeq j)
    (hu_weak : Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) (u j))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict PDE.upperHalfPlane)) uLim)))
    (htight0 : ∀ ε > 0, ∃ R > 0,
      (∀ᶠ j in atTop,
        μ - ε ≤ ∫ x in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R, x 1 * ωSeq j x) ∧
      (∀ j, ∫ x in PDE.upperHalfPlane \ Metric.ball (0 : E2) R, x 1 * ωSeq j x ≤ ε)) :
    (uLim : E2 → ℝ) ∈ admissibleSet μ ν ∧
      ∀ {ε R : ℝ},
        (∀ᶠ j in atTop,
          μ - ε ≤ ∫ x in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R, x 1 * ωSeq j x) →
        ∫ x in PDE.upperHalfPlane \ Metric.ball (0 : E2) R, x 1 * (uLim : E2 → ℝ) x ≤ ε := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let ωLim : E2 → ℝ := (uLim : E2 → ℝ)
  have hu_nn : ∀ j, ∀ᵐ x ∂μU, 0 ≤ (u j : E2 → ℝ) x := fun j ↦
    (hu_coe j).and (hω0 j) |>.mono fun _ ⟨hx, hx_nn⟩ ↦ hx.symm ▸ hx_nn
  have hωLim_nn : ∀ᵐ x ∂μU, 0 ≤ ωLim x := ae_nonneg_of_weak_nonneg hu_nn hu_weak
  have hωLim2 : MemLp ωLim 2 μU := Lp.memLp uLim
  have hmass_lim : IntegrableOn ωLim PDE.upperHalfPlane volume ∧
      (∫ x in PDE.upperHalfPlane, ωLim x) ≤ ν := by
    have hw1 := integrableOn_weight_mul_and_le_of_weak (w := fun _ ↦ (1 : ℝ)) continuous_const
      (fun _ _ ↦ zero_le_one) hu_nn hu_weak hν.le
      (fun j ↦ (show IntegrableOn (ωSeq j) PDE.upperHalfPlane volume from
        memLp_one_iff_integrable.mp (hω1 j)).congr_fun_ae <| by
          filter_upwards [hu_coe j] with x hx; simp [hx])
      (fun j ↦ (integral_congr_ae ((hu_coe j).mono fun x hx ↦ by
        rw [one_mul, hx])).trans_le (hmass j))
    simpa only [one_mul] using hw1
  have hωLim1 : MemLp ωLim 1 μU := memLp_one_iff_integrable.mpr hmass_lim.1
  have himp_upper : ∀ δ > 0, 0 ≤ μ + δ →
      IntegrableOn (fun x ↦ x 1 * ωLim x) PDE.upperHalfPlane volume ∧
        impulseHalfPlane ωLim ≤ μ + δ := fun δ hδ hμδ ↦ by
    obtain ⟨J, hJ⟩ := eventually_atTop.mp
      (himp_lim.eventually (eventually_le_nhds (lt_add_of_pos_right μ hδ)))
    have hw2 := integrableOn_weight_mul_and_le_of_weak (w := fun x : E2 ↦ x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      (fun _ hxU ↦ (PDE.mem_upperHalfPlane_iff.mp hxU).le)
      (fun j ↦ hu_nn (j + J)) (hu_weak.comp (tendsto_add_atTop_nat J)) hμδ
      (fun j ↦ (himp (j + J)).congr_fun_ae <| by
        filter_upwards [hu_coe (j + J)] with x hx; exact congrArg (x 1 * ·) hx.symm)
      (fun j ↦ by
        have hcongr : (∫ x in PDE.upperHalfPlane, x 1 * (u (j + J) : E2 → ℝ) x) =
            impulseHalfPlane (ωSeq (j + J)) := by
          rw [impulseHalfPlane_def]
          exact integral_congr_ae ((hu_coe (j + J)).mono fun x hx ↦ congrArg (x 1 * ·) hx)
        exact hcongr.trans_le (hJ (j + J) (Nat.le_add_left J j)))
    exact ⟨hw2.1, (impulseHalfPlane_def ωLim).trans_le hw2.2⟩
  have hμ_nn : 0 ≤ μ := ge_of_tendsto himp_lim (Eventually.of_forall fun j ↦ by
    rw [impulseHalfPlane_def]
    exact integral_nonneg_of_ae ((ae_restrict_mem PDE.measurableSet_upperHalfPlane).and (hω0 j)
      |>.mono fun x ⟨hxU, hx_nn⟩ ↦ mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le hx_nn))
  have himp_Lim_int : IntegrableOn (fun x ↦ x 1 * ωLim x) PDE.upperHalfPlane volume :=
    (himp_upper 1 zero_lt_one (by linarith)).1
  have himp_le_mu : impulseHalfPlane ωLim ≤ μ :=
    le_of_forall_pos_le_add fun δ hδ ↦ (himp_upper δ hδ (by linarith)).2
  have hball_lb : ∀ {ε R : ℝ},
      (∀ᶠ j in atTop,
        μ - ε ≤ ∫ x in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R, x 1 * ωSeq j x) →
      μ - ε ≤ ∫ x in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R, x 1 * ωLim x := by
    intro ε R hev
    let B_R : Set E2 := PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R
    have hBM : MeasurableSet B_R := PDE.measurableSet_upperHalfPlane.inter measurableSet_ball
    have hBR_inter : B_R ∩ PDE.upperHalfPlane = B_R := inter_eq_left.mpr inter_subset_left
    have hrestr : volume.restrict B_R ≤ μU := by
      dsimp only [μU]; rw [← hBR_inter, ← Measure.restrict_restrict hBM]
      exact Measure.restrict_le_self
    have hev_u : ∀ᶠ j in atTop, μ - ε ≤ ∫ x in B_R, x 1 * (u j : E2 → ℝ) x := by
      filter_upwards [hev] with j hj
      have hcongr : (∫ x in B_R, x 1 * ωSeq j x) = ∫ x in B_R, x 1 * (u j : E2 → ℝ) x :=
        integral_congr_ae (((hu_coe j).filter_mono (ae_mono hrestr)).symm.mono fun x hx ↦
          congrArg (x 1 * ·) hx)
      exact hcongr ▸ hj
    exact ge_of_tendsto (tendsto_setIntegral_snd_mul_ball_of_weak R hu_weak) hev_u
  have hae_Lim_imp_nn : ∀ᵐ x ∂μU, 0 ≤ x 1 * ωLim x :=
    (ae_restrict_mem PDE.measurableSet_upperHalfPlane).and hωLim_nn |>.mono fun x ⟨hxU, hx_nn⟩ ↦
      mul_nonneg (PDE.mem_upperHalfPlane_iff.mp hxU).le hx_nn
  have hmu_le_imp : μ ≤ impulseHalfPlane ωLim := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨R, _, hR_int, -⟩ := htight0 ε hε
    have hle_tot : (∫ x in PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R, x 1 * ωLim x) ≤
        impulseHalfPlane ωLim := by
      rw [impulseHalfPlane_def]
      exact setIntegral_mono_set himp_Lim_int hae_Lim_imp_nn inter_subset_left.eventuallySubset
    linarith [hball_lb hR_int, hle_tot]
  have himp_eq_mu : impulseHalfPlane ωLim = μ := le_antisymm himp_le_mu hmu_le_imp
  refine ⟨mem_admissibleSet_iff.mpr ⟨hωLim2, hωLim1, himp_Lim_int, hωLim_nn, himp_eq_mu,
    hmass_lim.2⟩, fun {ε R} hev ↦ ?_⟩
  let B_R : Set E2 := PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R
  let A_R : Set E2 := PDE.upperHalfPlane \ Metric.ball (0 : E2) R
  have hdisj : Disjoint B_R A_R := Set.disjoint_left.mpr fun _ hxB hxA ↦ hxA.2 hxB.2
  have hAm : MeasurableSet A_R := PDE.measurableSet_upperHalfPlane.diff measurableSet_ball
  have hsum : (∫ x in B_R, x 1 * ωLim x) + (∫ x in A_R, x 1 * ωLim x) = μ := by
    rw [← setIntegral_union hdisj hAm (himp_Lim_int.mono_set inter_subset_left)
      (himp_Lim_int.mono_set Set.sdiff_subset), Set.inter_union_sdiff, ← impulseHalfPlane_def,
      himp_eq_mu]
  linarith [hball_lb hev, hsum]

end Papers.arxiv_2206_02174

end
