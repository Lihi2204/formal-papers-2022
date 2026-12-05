/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05809.Bogovskii
public import Papers.arxiv_2212_05809.CylindricalBoxIntegrals

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Parametric `L²` Slices and Jointly Measurable Representatives on the Unit Square

Constructs unit-square `L²` parameter embeddings, weighted `θ`-differentiable `L²` slice maps
(`weightedSliceLp2D`, `hasDerivAt_weightedSliceLp2D`), jointly measurable Borellian pointwise
representatives (`SliceRep2DP`, `mkSliceRep2DP`), and rectangle/box Fubini identities used by
`ParametricBogovskii2D.lean`.

## Main declarations

* `Papers.arxiv_2212_05809.weightedSliceLp2D`,
  `Papers.arxiv_2212_05809.hasDerivAt_weightedSliceLp2D`:
  smoothly `θ`-dependent weighted `L²(unitSquareOpen)` slices and their `θ`-derivative.
* `Papers.arxiv_2212_05809.SliceRep2DP`, `Papers.arxiv_2212_05809.mkSliceRep2DP`:
  jointly measurable pointwise representative for continuous `2π`-periodic `L²` curves.

## Source correspondence

Corresponds to the parametric `L²` slice regularity and joint measurability layer supporting
`main.tex` (`arXiv:2212.05809`), Section 3.1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Real Interval

section ParametricSlices

/-- 2D Euclidean space for unit-square coordinate representations. -/
abbrev Euclid2P := EuclideanSpace ℝ (Fin 2)

/-- Lebesgue measure restricted to the open unit square `(0, 1) × (0, 1)`. -/
abbrev μSqP : Measure Euclid2P := volume.restrict (unitSquareOpen : Set Euclid2P)

lemma isFiniteMeasure_μSqP : IsFiniteMeasure μSqP :=
  ⟨by simpa using bornology_isBounded_unitSquareOpen.measure_lt_top⟩

/-- Embedding `ℝ × ℝ → Euclid2P` sending `(r, z)` to `WithLp.toLp 2 ![r, z]`. -/
def toEuclid2P (p : ℝ × ℝ) : Euclid2P := WithLp.toLp 2 ![p.1, p.2]

@[simp] lemma toEuclid2P_zero (p : ℝ × ℝ) : toEuclid2P p 0 = p.1 := rfl
@[simp] lemma toEuclid2P_one (p : ℝ × ℝ) : toEuclid2P p 1 = p.2 := rfl

lemma toEuclid2P_def (p : ℝ × ℝ) : toEuclid2P p = WithLp.toLp 2 ![p.1, p.2] := rfl

private def equivEuclid2P : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := (@MeasurableEquiv.finTwoArrow ℝ _).symm

lemma measurableEmbedding_toEuclid2P : MeasurableEmbedding toEuclid2P := by
  have heq : toEuclid2P = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ∘ equivEuclid2P := by
    funext p; ext i; fin_cases i <;> rfl
  rw [heq]; exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.comp
    equivEuclid2P.measurableEmbedding

lemma measurePreserving_toEuclid2P : MeasurePreserving toEuclid2P volume volume := by
  have heq : toEuclid2P = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ∘ equivEuclid2P := by
    funext p; ext i; fin_cases i <;> rfl
  rw [heq]; exact (PiLp.volume_preserving_toLp (ι := Fin 2)).comp
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm

lemma preimage_unitSquareOpenP :
    toEuclid2P ⁻¹' (unitSquareOpen : Set Euclid2P) = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  ext p; change toEuclid2P p ∈ (unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2))) ↔ _
  rw [mem_unitSquareOpen_iff]; simp [mem_prod]

lemma integrableOn_unitSquareOpen_iffP {h : Euclid2P → ℝ} :
    IntegrableOn h (unitSquareOpen : Set Euclid2P) volume ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ h (toEuclid2P p)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume := by
  rw [← measurePreserving_toEuclid2P.integrableOn_comp_preimage measurableEmbedding_toEuclid2P
      (s := (unitSquareOpen : Set Euclid2P)),
    preimage_unitSquareOpenP, IntegrableOn, IntegrableOn,
    Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Icc]; rfl

lemma integral_unitSquareOpen_eqP {h : Euclid2P → ℝ}
    (hh : IntegrableOn h (unitSquareOpen : Set Euclid2P) volume) :
    (∫ x in (unitSquareOpen : Set Euclid2P), h x) =
      ∫ s in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, h (toEuclid2P (s, z)) := by
  have hh' : IntegrableOn (fun p : ℝ × ℝ ↦ h (toEuclid2P p))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← preimage_unitSquareOpenP]
    exact (measurePreserving_toEuclid2P.integrableOn_comp_preimage measurableEmbedding_toEuclid2P
      (s := (unitSquareOpen : Set Euclid2P))).mpr hh
  rw [← measurePreserving_toEuclid2P.setIntegral_preimage_emb measurableEmbedding_toEuclid2P
      h (unitSquareOpen : Set Euclid2P),
    preimage_unitSquareOpenP, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod _ hh',
    intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]

lemma integral_shift_rect2DP (R : ℝ) {g : ℝ → ℝ → ℝ} :
    (∫ s in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, g (R - 1 + s) z) = rectIntP R g := by
  simpa [rectIntP_def, sub_add_cancel] using intervalIntegral.integral_comp_add_left
    (fun r ↦ ∫ z in (0 : ℝ)..1, g r z) (R - 1) (a := 0) (b := 1)

lemma integrableOn_shift_rect2D_iffP (R : ℝ) {g : ℝ → ℝ → ℝ} :
    IntegrableOn (fun p : ℝ × ℝ ↦ g (R - 1 + p.1) p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (rectDomP R) volume := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.addLeft (R - 1)).prodCongr (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (measurePreserving_add_left (volume : Measure ℝ) (R - 1)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  have hpre : e ⁻¹' rectDomP R = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext p
    change (R - 1 + p.1, p.2) ∈ rectDomP R ↔ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    simp only [rectDomP_def, mem_prod, mem_Icc]
    exact ⟨fun h ↦ ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩,
      fun h ↦ ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩⟩
  rw [← hmp.integrableOn_comp_preimage e.measurableEmbedding (s := rectDomP R), hpre]; rfl

lemma rectIntP_eq_unitSquareOpen (R : ℝ) (g : ℝ → ℝ → ℝ)
    (hg : IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (rectDomP R) volume) :
    rectIntP R g = ∫ x in (unitSquareOpen : Set Euclid2P), g (R - 1 + x 0) (x 1) := by
  have hh : IntegrableOn (fun x : Euclid2P ↦ g (R - 1 + x 0) (x 1))
      (unitSquareOpen : Set Euclid2P) volume := by
    rw [integrableOn_unitSquareOpen_iffP]
    exact (integrableOn_shift_rect2D_iffP R).mpr hg
  rw [← integral_shift_rect2DP R, integral_unitSquareOpen_eqP hh]
  refine intervalIntegral.integral_congr fun s _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
  simp [toEuclid2P]

lemma boxIntP_swap_r_theta {R : ℝ} {h : ℝ → ℝ → ℝ → ℝ}
    (hint : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 q.1.2 q.2) (boxDomP R) volume) :
    boxIntP R h =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (R - 1)..R, ∫ z in (0 : ℝ)..1, h r θ z := by
  have hint_prod : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 q.1.2 q.2)
      (((volume.restrict (Icc (R - 1) R)).prod (volume.restrict (Icc (0 : ℝ) (2 * Real.pi)))).prod
        (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod,
      ← Measure.volume_eq_prod]
    exact hint
  simp_rw [boxIntP_def, intervalIntegral.integral_of_le (by linarith : R - 1 ≤ R),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    intervalIntegral.integral_of_le zero_le_one,
    restrict_Ioc_eq_restrict_Icc]
  exact MeasureTheory.integral_integral_swap hint_prod.integral_prod_left

lemma rectIntP_add (R : ℝ) {g1 g2 : ℝ → ℝ → ℝ}
    (hg1 : IntegrableOn (fun q : ℝ × ℝ ↦ g1 q.1 q.2) (rectDomP R) volume)
    (hg2 : IntegrableOn (fun q : ℝ × ℝ ↦ g2 q.1 q.2) (rectDomP R) volume) :
    rectIntP R (fun r z ↦ g1 r z + g2 r z) = rectIntP R g1 + rectIntP R g2 := by
  have hs_of : ∀ (g : ℝ → ℝ → ℝ),
      IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (rectDomP R) volume →
      rectIntP R g = ∫ q in rectDomP R, g q.1 q.2 := fun g hg ↦ by
    have hg' : IntegrableOn (fun q : ℝ × ℝ ↦ g q.1 q.2)
        (Icc (R - 1) R ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod, ← rectDomP_def]
    rw [rectIntP_def, rectDomP_def, intervalIntegral.integral_of_le (by linarith),
      restrict_Ioc_eq_restrict_Icc]
    simp_rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
    rw [Measure.volume_eq_prod, ← MeasureTheory.setIntegral_prod _ hg']
  rw [hs_of _ (hg1.add hg2), hs_of _ hg1, hs_of _ hg2]; exact integral_add hg1 hg2

lemma jointlyMeasurableRep2DP (w : ℝ → Lp ℝ 2 μSqP) (hw : Continuous w)
    (hper : ∀ θ : ℝ, w (θ + 2 * Real.pi) = w θ) :
    ∃ rep : ℝ → Euclid2P → ℝ,
      Measurable (fun q : ℝ × Euclid2P ↦ rep q.1 q.2) ∧
      ∀ θ : ℝ, rep θ =ᵐ[μSqP] (w θ : Euclid2P → ℝ) := by
  let L : ℝ := 2 * Real.pi
  have hL : 0 < L := by simp only [L]; positivity
  have hw_per : ∀ k : ℤ, ∀ θ : ℝ, w (θ + (k : ℝ) * L) = w θ := by
    intro k; induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      have heq : θ + ((n + 1 : ℤ) : ℝ) * L = (θ + ((n : ℤ) : ℝ) * L) + L := by push_cast; ring
      rw [heq, hper, ih]
    | pred n ih =>
      intro θ; have h2 := hper (θ + ((-n - 1 : ℤ) : ℝ) * L)
      have heq : θ + ((-n - 1 : ℤ) : ℝ) * L + L = θ + ((-n : ℤ) : ℝ) * L := by push_cast; ring
      rw [heq, ih] at h2; exact h2.symm
  let wrap : ℝ → ℝ := fun θ ↦ θ - L * (⌊θ / L⌋ : ℝ)
  have hwrap_mem : ∀ θ : ℝ, wrap θ ∈ Icc (0 : ℝ) L := fun θ ↦
    ⟨by have := (le_div_iff₀ hL).1 (Int.floor_le (θ / L)); dsimp only [wrap]; linarith,
     by have := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one (θ / L)); dsimp only [wrap]; linarith⟩
  have hw_wrap : ∀ θ : ℝ, w (wrap θ) = w θ := fun θ ↦ by
    conv_rhs => rw [show θ = wrap θ + (⌊θ / L⌋ : ℝ) * L by dsimp only [wrap]; ring, hw_per]
  have hunif :=
    (isCompact_Icc (a := (0 : ℝ)) (b := L)).uniformContinuousOn_of_continuous hw.continuousOn
  have hexN : ∀ m : ℕ, ∃ N : ℕ, ∀ t₁ ∈ Icc (0 : ℝ) L, ∀ t₂ ∈ Icc (0 : ℝ) L,
      dist t₁ t₂ ≤ L / (2 : ℝ) ^ N → ‖w t₁ - w t₂‖ ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.uniformContinuousOn_iff.1 hunif ((1 / 2 : ℝ) ^ m) (by positivity)
    obtain ⟨N, hN⟩ :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).eventually
        (gt_mem_nhds (div_pos hδ_pos hL))).exists
    refine ⟨N, fun t₁ ht₁ t₂ ht₂ hdist ↦ ?_⟩
    rw [← dist_eq_norm]
    refine (hδ t₁ ht₁ t₂ ht₂ ?_).le
    have hmul : (1 / 2 : ℝ) ^ N * L < δ := by rw [← lt_div_iff₀ hL]; exact hN
    rw [one_div, inv_pow, inv_mul_eq_div] at hmul
    exact lt_of_le_of_lt hdist hmul
  let N : ℕ → ℕ := fun m ↦ Classical.choose (hexN m)
  let idx : ℕ → ℝ → ℕ := fun m θ ↦ min (2 ^ N m - 1) ⌊wrap θ / L * (2 : ℝ) ^ N m⌋₊
  let gridPt : ℕ → ℝ → ℝ := fun m θ ↦ (idx m θ : ℝ) / (2 : ℝ) ^ N m * L
  have hgrid_mem : ∀ m θ, gridPt m θ ∈ Icc (0 : ℝ) L := fun m θ ↦ by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N m := by positivity
    have hle_pow : (idx m θ : ℝ) ≤ (2 : ℝ) ^ N m := by
      exact_mod_cast (min_le_left _ _).trans (Nat.sub_le _ _)
    refine ⟨by dsimp only [gridPt]; positivity, ?_⟩
    dsimp only [gridPt]; have := (div_le_one hpow_pos).2 hle_pow; nlinarith
  have hgrid_dist : ∀ m : ℕ, ∀ θ : ℝ, dist (wrap θ) (gridPt m θ) ≤ L / (2 : ℝ) ^ N m :=
    fun m θ ↦ by
      have hθ := hwrap_mem θ; have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N m := by positivity
      set u : ℝ := wrap θ / L * (2 : ℝ) ^ N m
      have hu_nn : 0 ≤ u := mul_nonneg (div_nonneg hθ.1 hL.le) hpow_pos.le
      have hu_le : u ≤ (2 : ℝ) ^ N m := by
        dsimp only [u]; have := (div_le_one hL).2 hθ.2; nlinarith
      have hsub : wrap θ - gridPt m θ = (u - (idx m θ : ℝ)) * (L / (2 : ℝ) ^ N m) := by
        dsimp only [gridPt, u]; field_simp [hL.ne', hpow_pos.ne']
      have hdiff_nn : 0 ≤ u - (idx m θ : ℝ) :=
        sub_nonneg.2 ((by exact_mod_cast min_le_right _ _ : (idx m θ : ℝ) ≤ ⌊u⌋₊).trans
          (Nat.floor_le hu_nn))
      have hdiff_le : u - (idx m θ : ℝ) ≤ 1 := by
        by_cases hcase : ⌊u⌋₊ ≤ 2 ^ N m - 1
        · rw [show idx m θ = ⌊u⌋₊ from min_eq_right hcase]; linarith [Nat.lt_floor_add_one u]
        · have hlt : 2 ^ N m - 1 < ⌊u⌋₊ := Nat.lt_of_not_ge hcase
          have hpow_ge : 1 ≤ 2 ^ N m := Nat.one_le_two_pow
          rw [show idx m θ = 2 ^ N m - 1 from min_eq_left hlt.le, Nat.cast_sub hpow_ge,
            Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; linarith
      rw [Real.dist_eq, hsub,
        abs_of_nonneg (mul_nonneg hdiff_nn (div_nonneg hL.le hpow_pos.le))]
      exact mul_le_of_le_one_left (div_nonneg hL.le hpow_pos.le) hdiff_le
  let F : ℕ → ℝ × Euclid2P → ℝ := fun m q ↦
    ∑ k ∈ Finset.range (2 ^ N m),
      if idx m q.1 = k then (w ((k : ℝ) / (2 : ℝ) ^ N m * L) : Euclid2P → ℝ) q.2 else 0
  have hF_eq : ∀ m q, F m q = (w (gridPt m q.1) : Euclid2P → ℝ) q.2 := fun m q ↦ by
    have hlt : idx m q.1 < 2 ^ N m :=
      lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt Nat.one_le_two_pow zero_lt_one)
    dsimp only [F, gridPt]; rw [Finset.sum_eq_single (idx m q.1)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.2 hlt))
  have hF_meas : ∀ m : ℕ, Measurable (F m) := fun m ↦ by
    have hfl : Measurable (fun θ : ℝ ↦ (⌊θ / L⌋ : ℝ)) :=
      measurable_from_top.comp
        (Int.floor_mono.measurable.comp (measurable_id.div_const L))
    have hwrap_meas : Measurable wrap := measurable_id.sub (measurable_const.mul hfl)
    have hidx_meas : Measurable (fun q : ℝ × Euclid2P ↦ idx m q.1) :=
      measurable_const.min (Nat.floor_mono.measurable.comp
        (((hwrap_meas.comp measurable_fst).div_const L).mul_const _))
    refine Finset.measurable_sum _ fun k _ ↦
      Measurable.ite (hidx_meas (measurableSet_singleton k))
        ((Lp.stronglyMeasurable _).measurable.comp measurable_snd) measurable_const
  let rep : ℝ → Euclid2P → ℝ := fun θ x ↦
    (Filter.liminf (fun m ↦ ENNReal.ofReal (F m (θ, x))) Filter.atTop).toReal -
      (Filter.liminf (fun m ↦ ENNReal.ofReal (-F m (θ, x))) Filter.atTop).toReal
  refine ⟨rep,
    ((Measurable.liminf fun m ↦ ENNReal.measurable_ofReal.comp (hF_meas m)).ennreal_toReal).sub
      ((Measurable.liminf fun m ↦ ENNReal.measurable_ofReal.comp (hF_meas m).neg).ennreal_toReal),
    fun θ ↦ ?_⟩
  have hnorm_le : ∀ m : ℕ, ‖w (gridPt m θ) - w θ‖ ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    rw [← hw_wrap θ]
    exact Classical.choose_spec (hexN m) (gridPt m θ) (hgrid_mem m θ) (wrap θ) (hwrap_mem θ)
      (by rw [dist_comm]; exact hgrid_dist m θ)
  let bad : ℕ → Set Euclid2P := fun m ↦
    {x | (1 / 2 : ℝ) ^ ((m : ℝ) / 2) ≤ ‖(w (gridPt m θ) - w θ) x‖}
  have hbad_le : ∀ m : ℕ, μSqP (bad m) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := fun m ↦ by
    have hc_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hsq_c : ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = (1 / 2 : ℝ) ^ (m : ℝ) := by
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
        Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    have hint_sq : Integrable (fun x : Euclid2P ↦
        ‖(w (gridPt m θ) - w θ) x‖ ^ 2) μSqP := by
      simpa [ENNReal.toReal_ofNat] using
        (Lp.memLp (w (gridPt m θ) - w θ)).integrable_norm_rpow
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top
    have hsub : bad m ⊆ {x | ENNReal.ofReal ((1 / 2 : ℝ) ^ m) ≤
        ENNReal.ofReal (‖(w (gridPt m θ) - w θ) x‖ ^ 2)} := fun x hx ↦ by
      simp only [bad, Set.mem_ofPred_eq] at hx ⊢
      rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), ← Real.rpow_natCast, ← hsq_c]
      exact pow_le_pow_left₀ hc_pos.le hx 2
    have hlint_eq : (∫⁻ x, ENNReal.ofReal (‖(w (gridPt m θ) - w θ) x‖ ^ 2) ∂μSqP) =
        ENNReal.ofReal (‖w (gridPt m θ) - w θ‖ ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      congr 1; rw [norm_sq_lp2_sqP]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (w (gridPt m θ)) (w θ)] with x hx
      simp [Real.norm_eq_abs, sq_abs]
    have hle_mul : ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * μSqP (bad m) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
      calc ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * μSqP (bad m)
          ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * μSqP {x | ENNReal.ofReal ((1 / 2 : ℝ) ^ m) ≤
              ENNReal.ofReal (‖(w (gridPt m θ) - w θ) x‖ ^ 2)} :=
            mul_le_mul_right (measure_mono hsub) _
        _ ≤ ∫⁻ x, ENNReal.ofReal (‖(w (gridPt m θ) - w θ) x‖ ^ 2) ∂μSqP :=
            mul_meas_ge_le_lintegral₀ (hint_sq.aemeasurable.ennreal_ofReal) _
        _ = ENNReal.ofReal (‖w (gridPt m θ) - w θ‖ ^ 2) := hlint_eq
        _ ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ m) ^ 2) :=
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le m) 2)
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
            rw [sq, ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top).1 hle_mul
  have hsum : (∑' m : ℕ, μSqP (bad m)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbad_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]; exact ENNReal.ofReal_ne_top
  filter_upwards [MeasureTheory.ae_eventually_notMem hsum,
    ae_all_iff.2 fun m ↦ Lp.coeFn_sub (w (gridPt m θ)) (w θ)] with x hx_not hx_sub
  have htend_diff : Filter.Tendsto (fun m : ℕ ↦ F m (θ, x) - (w θ : Euclid2P → ℝ) x)
      Filter.atTop (nhds 0) := by
    have hbase0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hbase1 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hlim0 : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ ((m : ℝ) / 2))
        Filter.atTop (nhds 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hbase0 hbase1
      convert hpow using 2 with m
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) m, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [hx_not] with m hm
    rw [hF_eq]; dsimp only
    rw [← Pi.sub_apply, ← hx_sub m]
    dsimp only [bad] at hm; rw [Set.mem_ofPred_eq, not_le] at hm; exact hm.le
  have htend : Filter.Tendsto (fun m : ℕ ↦ F m (θ, x)) Filter.atTop
      (nhds ((w θ : Euclid2P → ℝ) x)) := by
    simpa using htend_diff.add (tendsto_const_nhds (x := (w θ : Euclid2P → ℝ) x))
  dsimp only [rep]
  change (Filter.liminf (ENNReal.ofReal ∘ fun m ↦ F m (θ, x)) Filter.atTop).toReal -
      (Filter.liminf (ENNReal.ofReal ∘ fun m ↦ -F m (θ, x)) Filter.atTop).toReal =
    (w θ : Euclid2P → ℝ) x
  rw [(ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend).liminf_eq,
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend.neg).liminf_eq,
    ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rcases le_total 0 ((w θ : Euclid2P → ℝ) x) with hx | hx
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
  · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]

lemma memLp_weightedSliceLp2D (R : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (R - 1) R))
    {F : ℝ → ℝ → ℝ → ℝ} (hF : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (θ : ℝ) :
    MemLp (fun x : Euclid2P ↦ w (R - 1 + x 0) * F (R - 1 + x 0) θ (x 1)) 2 μSqP := by
  have : IsFiniteMeasure μSqP := isFiniteMeasure_μSqP
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  obtain ⟨MF, hMF⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (R - 1) R ×ˢ Icc (0 : ℝ) 1)
    (hF.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)).continuousOn
  have haes : AEStronglyMeasurable
      (fun x : Euclid2P ↦ w (R - 1 + x 0) * F (R - 1 + x 0) θ (x 1)) μSqP := by
    refine ContinuousOn.aestronglyMeasurable ?_ unitSquareOpen.isOpen.measurableSet
    have h0 : Continuous (fun x : Euclid2P ↦ R - 1 + x 0) :=
      continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : Continuous (fun x : Euclid2P ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    refine (hw.comp h0.continuousOn fun x hx ↦ ?_).mul
      (hF.comp ((h0.prodMk continuous_const).prodMk h1)).continuousOn
    rw [mem_unitSquareOpen_iff] at hx
    exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  refine (memLp_top_of_bound haes (|Mw| * |MF|) ((ae_restrict_iff'
    unitSquareOpen.isOpen.measurableSet).2
    (Filter.Eventually.of_forall fun x hx ↦ ?_))).mono_exponent le_top
  rw [mem_unitSquareOpen_iff] at hx
  have h1 := hMw (R - 1 + x 0) ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  have h2 := hMF (R - 1 + x 0, x 1)
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (h1.trans (le_abs_self _)) (h2.trans (le_abs_self _)) (abs_nonneg _)
    (abs_nonneg _)

/-- `L²(unitSquareOpen)` slice of `(r, z) ↦ w(r) F(r, θ, z)` translated to `(0, 1)²`. -/
def weightedSliceLp2D (R : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (R - 1) R))
    {F : ℝ → ℝ → ℝ → ℝ} (hF : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (θ : ℝ) : Lp ℝ 2 μSqP :=
  (memLp_weightedSliceLp2D R hw hF θ).toLp _

lemma weightedSliceLp2D_ae (R : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (R - 1) R))
    {F : ℝ → ℝ → ℝ → ℝ} (hF : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (θ : ℝ) :
    (weightedSliceLp2D R hw hF θ : Euclid2P → ℝ) =ᵐ[μSqP]
      fun x : Euclid2P ↦ w (R - 1 + x 0) * F (R - 1 + x 0) θ (x 1) :=
  (memLp_weightedSliceLp2D R hw hF θ).coeFn_toLp

lemma hasDerivAt_weightedSliceLp2D (R : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (R - 1) R))
    {F : ℝ → ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2))
    (θ : ℝ) :
    HasDerivAt (weightedSliceLp2D R hw hF.continuous)
      (weightedSliceLp2D R hw (contDiff_cylPartialTheta hF).continuous θ) θ := by
  let dF : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ cylPartialTheta F q.1.1 q.1.2 q.2
  have hdF_cont : Continuous dF := (contDiff_cylPartialTheta hF).continuous
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hK_unif : UniformContinuousOn dF ((Icc (R - 1) R ×ˢ Icc (θ - 1) (θ + 1)) ×ˢ Icc (0 : ℝ) 1) :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).uniformContinuousOn_of_continuous
      hdF_cont.continuousOn
  set C0 : ℝ := |Mw| * Real.sqrt (volume (unitSquareOpen : Set Euclid2P)).toReal
  have hC0_nn : 0 ≤ C0 := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.uniformContinuousOn_iff.1 hK_unif (ε / (C0 + 1)) (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁_pos, fun φ hφ_dist ↦ ?_⟩
  rw [Real.dist_eq] at hφ_dist
  have hφ_one : |φ - θ| ≤ 1 := (lt_min_iff.1 hφ_dist).1.le
  have hφ_δ₁ : |φ - θ| < δ₁ := (lt_min_iff.1 hφ_dist).2
  have hpt : ∀ x ∈ (unitSquareOpen : Set Euclid2P),
      |w (R - 1 + x 0) * F (R - 1 + x 0) φ (x 1) - w (R - 1 + x 0) * F (R - 1 + x 0) θ (x 1) -
        (φ - θ) * (w (R - 1 + x 0) * dF ((R - 1 + x 0, θ), x 1))| ≤
        |Mw| * (ε / (C0 + 1)) * |φ - θ| := fun x hx ↦ by
    rw [mem_unitSquareOpen_iff] at hx
    let ψ : ℝ → ℝ := fun t ↦ F (R - 1 + x 0) t (x 1) - t * dF ((R - 1 + x 0, θ), x 1)
    have hψ_hasDeriv : ∀ t : ℝ, HasDerivAt ψ
        (dF ((R - 1 + x 0, t), x 1) - dF ((R - 1 + x 0, θ), x 1)) t := fun t ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ ((R - 1 + x 0, s), x 1)) ((0, 1), 0) t := by
        simpa using (((hasFDerivAt_const (R - 1 + x 0) t).prodMk (hasFDerivAt_id t)).prodMk
          (hasFDerivAt_const (x 1) t)).hasDerivAt
      have hd1 : HasDerivAt (fun s ↦ F (R - 1 + x 0) s (x 1)) (dF ((R - 1 + x 0, t), x 1)) t := by
        rw [show dF ((R - 1 + x 0, t), x 1) = fderiv ℝ
          (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2) ((R - 1 + x 0, t), x 1) ((0, 1), 0) from
          deriv_snd3_eq_fderivP ((hF.differentiable (by simp)) ((R - 1 + x 0, t), x 1))]
        exact (hF.differentiable (by simp) ((R - 1 + x 0, t), x 1)).hasFDerivAt.comp_hasDerivAt
          t hp
      have hd2 : HasDerivAt (fun s ↦ s * dF ((R - 1 + x 0, θ), x 1))
          (dF ((R - 1 + x 0, θ), x 1)) t := by
        simpa using (hasDerivAt_id t).mul_const (dF ((R - 1 + x 0, θ), x 1))
      exact hd1.sub hd2
    have hψ_cont : Continuous (fun t ↦ dF ((R - 1 + x 0, t), x 1) - dF ((R - 1 + x 0, θ), x 1)) :=
      (hdF_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)).sub
        continuous_const
    have hftc : ∫ t in θ..φ, (dF ((R - 1 + x 0, t), x 1) - dF ((R - 1 + x 0, θ), x 1)) =
        ψ φ - ψ θ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hψ_hasDeriv t)
        (hψ_cont.intervalIntegrable θ φ)
    have hlin : ψ φ - ψ θ = F (R - 1 + x 0) φ (x 1) - F (R - 1 + x 0) θ (x 1) -
        (φ - θ) * dF ((R - 1 + x 0, θ), x 1) := by dsimp only [ψ]; ring
    have hF_est : |F (R - 1 + x 0) φ (x 1) - F (R - 1 + x 0) θ (x 1) -
        (φ - θ) * dF ((R - 1 + x 0, θ), x 1)| ≤ (ε / (C0 + 1)) * |φ - θ| := by
      rw [← hlin, ← hftc, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [Real.norm_eq_abs]
      have ht_le : |t - θ| ≤ |φ - θ| := by
        rcases Set.mem_uIoc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have ht_icc : t ∈ Icc (θ - 1) (θ + 1) := by
        have := abs_sub_le_iff.1 (ht_le.trans hφ_one); exact ⟨by linarith, by linarith⟩
      have hdist_pt : dist ((R - 1 + x 0, t), x 1) ((R - 1 + x 0, θ), x 1) < δ₁ := by
        simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt ht_le hφ_δ₁
      simpa [Real.dist_eq] using (hδ₁ _ ⟨⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ht_icc⟩,
        ⟨hx.2.1.le, hx.2.2.le⟩⟩ _ ⟨⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
        ⟨by linarith, by linarith⟩⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩ hdist_pt).le
    have hfac : w (R - 1 + x 0) * F (R - 1 + x 0) φ (x 1) -
        w (R - 1 + x 0) * F (R - 1 + x 0) θ (x 1) -
        (φ - θ) * (w (R - 1 + x 0) * dF ((R - 1 + x 0, θ), x 1)) =
        w (R - 1 + x 0) * (F (R - 1 + x 0) φ (x 1) - F (R - 1 + x 0) θ (x 1) -
          (φ - θ) * dF ((R - 1 + x 0, θ), x 1)) := by ring
    have hw_le : |w (R - 1 + x 0)| ≤ |Mw| :=
      (hMw (R - 1 + x 0) ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩).trans (le_abs_self _)
    rw [hfac, abs_mul]
    calc |w (R - 1 + x 0)| * |F (R - 1 + x 0) φ (x 1) - F (R - 1 + x 0) θ (x 1) -
            (φ - θ) * dF ((R - 1 + x 0, θ), x 1)|
        ≤ |Mw| * ((ε / (C0 + 1)) * |φ - θ|) :=
          mul_le_mul hw_le hF_est (abs_nonneg _) (abs_nonneg _)
      _ = |Mw| * (ε / (C0 + 1)) * |φ - θ| := by ring
  let dLp := weightedSliceLp2D R hw hdF_cont θ
  let diffLp : Lp ℝ 2 μSqP :=
    weightedSliceLp2D R hw hF.continuous φ - weightedSliceLp2D R hw hF.continuous θ - (φ - θ) • dLp
  have hae_diff : (diffLp : Euclid2P → ℝ) =ᵐ[μSqP] fun x : Euclid2P ↦
      w (R - 1 + x 0) * F (R - 1 + x 0) φ (x 1) - w (R - 1 + x 0) * F (R - 1 + x 0) θ (x 1) -
        (φ - θ) * (w (R - 1 + x 0) * dF ((R - 1 + x 0, θ), x 1)) := by
    filter_upwards [Lp.coeFn_sub
        (weightedSliceLp2D R hw hF.continuous φ - weightedSliceLp2D R hw hF.continuous θ)
        ((φ - θ) • dLp),
      Lp.coeFn_sub (weightedSliceLp2D R hw hF.continuous φ)
        (weightedSliceLp2D R hw hF.continuous θ),
      Lp.coeFn_smul (φ - θ) dLp,
      weightedSliceLp2D_ae R hw hF.continuous φ, weightedSliceLp2D_ae R hw hF.continuous θ,
      weightedSliceLp2D_ae R hw hdF_cont θ] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h4, h5, h6]
  have hnorm_diff : ‖diffLp‖ ≤ (ε / (C0 + 1)) * |φ - θ| * C0 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_lp2_sqP, integral_congr_ae (hae_diff.mono fun x hx ↦ by rw [hx])]
    calc ∫ x in (unitSquareOpen : Set Euclid2P),
          (w (R - 1 + x 0) * F (R - 1 + x 0) φ (x 1) -
            w (R - 1 + x 0) * F (R - 1 + x 0) θ (x 1) -
            (φ - θ) * (w (R - 1 + x 0) * dF ((R - 1 + x 0, θ), x 1))) ^ 2
        ≤ ∫ _x in (unitSquareOpen : Set Euclid2P), (|Mw| * (ε / (C0 + 1)) * |φ - θ|) ^ 2 :=
          setIntegral_mono_on (((Lp.memLp diffLp).ae_eq hae_diff).integrable_sq)
            (integrableOn_const (hs := bornology_isBounded_unitSquareOpen.measure_lt_top.ne))
            unitSquareOpen.isOpen.measurableSet fun x hx ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx) 2
      _ = ((ε / (C0 + 1)) * |φ - θ| * C0) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
          have hsq0 : Real.sqrt (volume (unitSquareOpen : Set Euclid2P)).toReal ^ 2 =
              (volume (unitSquareOpen : Set Euclid2P)).toReal :=
            Real.sq_sqrt ENNReal.toReal_nonneg
          dsimp only [C0]
          calc (volume (unitSquareOpen : Set Euclid2P)).toReal *
                (|Mw| * (ε / (C0 + 1)) * |φ - θ|) ^ 2
              = (|Mw| * (ε / (C0 + 1)) * |φ - θ|) ^ 2 *
                  Real.sqrt (volume (unitSquareOpen : Set Euclid2P)).toReal ^ 2 := by
                rw [hsq0]; ring
            _ = ((ε / (C0 + 1)) * |φ - θ| *
                  (|Mw| * Real.sqrt (volume (unitSquareOpen : Set Euclid2P)).toReal)) ^ 2 := by
                ring
  by_cases hφθ : φ = θ
  · subst hφθ; simpa using hε
  · have hpos : 0 < |φ - θ| := abs_pos.2 (sub_ne_zero.2 hφθ)
    have hsmul : (φ - θ)⁻¹ •
        (weightedSliceLp2D R hw hF.continuous φ - weightedSliceLp2D R hw hF.continuous θ) - dLp =
        (φ - θ)⁻¹ • diffLp := by
      dsimp only [diffLp]
      conv_rhs => rw [smul_sub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hφθ), one_smul]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    calc ‖φ - θ‖⁻¹ * ‖diffLp‖
        = |φ - θ|⁻¹ * ‖diffLp‖ := by rw [Real.norm_eq_abs]
      _ ≤ |φ - θ|⁻¹ * ((ε / (C0 + 1)) * |φ - θ| * C0) :=
          mul_le_mul_of_nonneg_left hnorm_diff (inv_nonneg.2 hpos.le)
      _ = ε * (C0 / (C0 + 1)) := by field_simp [hpos.ne']
      _ < ε * 1 := mul_lt_mul_of_pos_left (by rw [div_lt_one (by linarith)]; linarith) hε
      _ = ε := mul_one ε

lemma continuous_weightedSliceLp2D (R : ℝ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc (R - 1) R)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2)) :
    Continuous (weightedSliceLp2D R hw hF.continuous) :=
  continuous_iff_continuousAt.2 fun θ ↦ (hasDerivAt_weightedSliceLp2D R hw hF θ).continuousAt

lemma integral_sq_evalRep2D (R : ℝ) (w0 : Lp ℝ 2 μSqP) (rep0 : Euclid2P → ℝ)
    (hae0 : rep0 =ᵐ[μSqP] (w0 : Euclid2P → ℝ)) :
    rectIntP R (fun r z ↦ rep0 (toEuclid2P (r - (R - 1), z)) ^ 2) = ‖w0‖ ^ 2 := by
  have hint0 : IntegrableOn (fun x : Euclid2P ↦ rep0 x ^ 2)
      (unitSquareOpen : Set Euclid2P) volume :=
    ((Lp.memLp w0).ae_eq hae0.symm).integrable_sq
  rw [← integral_shift_rect2DP R (g := fun s z ↦ rep0 (toEuclid2P (s - (R - 1), z)) ^ 2)]
  simp only [add_sub_cancel_left]
  rw [← integral_unitSquareOpen_eqP hint0, norm_sq_lp2_sqP]
  exact integral_congr_ae (hae0.mono fun x hx ↦ by simp [hx])

lemma integrableOn_sq_evalRep2D (R : ℝ) (w0 : Lp ℝ 2 μSqP) (rep0 : Euclid2P → ℝ)
    (hae0 : rep0 =ᵐ[μSqP] (w0 : Euclid2P → ℝ)) :
    IntegrableOn (fun q : ℝ × ℝ ↦ rep0 (toEuclid2P (q.1 - (R - 1), q.2)) ^ 2)
      (rectDomP R) volume := by
  rw [← integrableOn_shift_rect2D_iffP R
    (g := fun s z ↦ rep0 (toEuclid2P (s - (R - 1), z)) ^ 2)]
  simp only [add_sub_cancel_left]
  rw [← integrableOn_unitSquareOpen_iffP (h := fun x : Euclid2P ↦ rep0 x ^ 2)]
  exact ((Lp.memLp w0).ae_eq hae0.symm).integrable_sq

lemma integrableOn_rep2D_sqP (R : ℝ) (w : ℝ → Lp ℝ 2 μSqP) (hw : Continuous w)
    (rep : ℝ → Euclid2P → ℝ) (hrep_meas : Measurable (fun q : ℝ × Euclid2P ↦ rep q.1 q.2))
    (hrep_ae : ∀ θ : ℝ, rep θ =ᵐ[μSqP] (w θ : Euclid2P → ℝ)) :
    IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ rep q.1.2 (toEuclid2P (q.1.1 - (R - 1), q.2)) ^ 2)
      (boxDomP R) volume := by
  have hm3 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      rep q.1.2 (toEuclid2P (q.1.1 - (R - 1), q.2)) ^ 2) :=
    (hrep_meas.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurableEmbedding_toEuclid2P.measurable.comp
        (((measurable_fst.comp measurable_fst).sub measurable_const).prodMk
          measurable_snd)))).pow_const 2
  refine ⟨hm3.aestronglyMeasurable,
    (MeasureTheory.hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).2 ?_⟩
  have hslice_int : ∀ θ : ℝ,
      (∫⁻ r in Icc (R - 1) R, ∫⁻ z in Icc (0 : ℝ) 1,
        ENNReal.ofReal (rep θ (toEuclid2P (r - (R - 1), z)) ^ 2)) =
      ENNReal.ofReal (‖w θ‖ ^ 2) := fun θ ↦ by
    have hsq := integrableOn_sq_evalRep2D R (w θ) (rep θ) (hrep_ae θ)
    have hm_th : Measurable (fun q : ℝ × ℝ ↦
        ENNReal.ofReal (rep θ (toEuclid2P (q.1 - (R - 1), q.2)) ^ 2)) :=
      ((hrep_meas.comp (measurable_const.prodMk
        (measurableEmbedding_toEuclid2P.measurable.comp
          ((measurable_fst.sub measurable_const).prodMk measurable_snd)))).pow_const 2
        |>.ennreal_ofReal)
    rw [← MeasureTheory.setLIntegral_prod
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal (rep θ (toEuclid2P (q.1 - (R - 1), q.2)) ^ 2))
        hm_th.aemeasurable,
      ← Measure.volume_eq_prod, ← rectDomP_def,
      ← ofReal_integral_eq_lintegral_ofReal hsq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    congr 1
    have hsq' : IntegrableOn (fun q : ℝ × ℝ ↦ rep θ (toEuclid2P (q.1 - (R - 1), q.2)) ^ 2)
        (Icc (R - 1) R ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod, ← rectDomP_def]
    rw [rectDomP_def, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hsq']
    have hsq_eq := integral_sq_evalRep2D R (w θ) (rep θ) (hrep_ae θ)
    rw [rectIntP_def, intervalIntegral.integral_of_le (by linarith),
      restrict_Ioc_eq_restrict_Icc] at hsq_eq
    simp_rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc] at hsq_eq
    exact hsq_eq
  have hm_z : Measurable (fun q : ℝ × ℝ ↦
      ∫⁻ z in Icc (0 : ℝ) 1, ENNReal.ofReal (rep q.2 (toEuclid2P (q.1 - (R - 1), z)) ^ 2)) :=
    Measurable.lintegral_prod_right' hm3.ennreal_ofReal
  have hswap : (∫⁻ r in Icc (R - 1) R, ∫⁻ θ in Icc (0 : ℝ) (2 * Real.pi),
      ∫⁻ z in Icc (0 : ℝ) 1, ENNReal.ofReal (rep θ (toEuclid2P (r - (R - 1), z)) ^ 2)) =
      ∫⁻ θ in Icc (0 : ℝ) (2 * Real.pi), ∫⁻ r in Icc (R - 1) R,
        ∫⁻ z in Icc (0 : ℝ) 1, ENNReal.ofReal (rep θ (toEuclid2P (r - (R - 1), z)) ^ 2) :=
    MeasureTheory.lintegral_lintegral_swap hm_z.aemeasurable
  have hinner : (∫⁻ r in Icc (R - 1) R, ∫⁻ θ in Icc (0 : ℝ) (2 * Real.pi),
      ∫⁻ z in Icc (0 : ℝ) 1, ENNReal.ofReal (rep θ (toEuclid2P (r - (R - 1), z)) ^ 2)) =
      ∫⁻ θ in Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (‖w θ‖ ^ 2) := by
    rw [hswap]; exact lintegral_congr hslice_int
  have h1 : (∫⁻ q in Icc (R - 1) R ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      ∫⁻ z in Icc (0 : ℝ) 1, ENNReal.ofReal (rep q.2 (toEuclid2P (q.1 - (R - 1), z)) ^ 2)) =
      ∫⁻ θ in Icc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (‖w θ‖ ^ 2) := by
    rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod
      (fun q : ℝ × ℝ ↦ ∫⁻ z in Icc (0 : ℝ) 1,
        ENNReal.ofReal (rep q.2 (toEuclid2P (q.1 - (R - 1), z)) ^ 2))
      hm_z.aemeasurable]
    exact hinner
  rw [boxDomP_def, Measure.volume_eq_prod,
    MeasureTheory.setLIntegral_prod _ hm3.ennreal_ofReal.aemeasurable]
  dsimp only
  rw [h1]
  have hint_th : IntegrableOn (fun θ : ℝ ↦ ‖w θ‖ ^ 2) (Icc (0 : ℝ) (2 * Real.pi)) volume :=
    ((continuous_norm.comp hw).pow 2).continuousOn.integrableOn_compact isCompact_Icc
  exact (MeasureTheory.hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).1 hint_th.2

/-- Jointly measurable pointwise representative and `L²(boxDomP R)` energy certificate for a
continuous `2π`-periodic family `w : ℝ → Lp ℝ 2 μSqP`. -/
structure SliceRep2DP (R : ℝ) where
  /-- Continuous `2π`-periodic family of `L²(unitSquareOpen)` slices. -/
  w : ℝ → Lp ℝ 2 μSqP
  hw : Continuous w
  /-- Jointly measurable pointwise representative `(θ, x) ↦ rep θ x`. -/
  rep : ℝ → Euclid2P → ℝ
  hmeas : Measurable (fun q : ℝ × Euclid2P ↦ rep q.1 q.2)
  hae : ∀ θ : ℝ, rep θ =ᵐ[μSqP] (w θ : Euclid2P → ℝ)
  hsq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦
    rep q.1.2 (toEuclid2P (q.1.1 - (R - 1), q.2)) ^ 2) (boxDomP R) volume

/-- Evaluation of a `SliceRep2DP` family in cylindrical parameter coordinates `(r, θ, z)`. -/
def SliceRep2DP.fn {R : ℝ} (s : SliceRep2DP R) (r θ z : ℝ) : ℝ :=
  s.rep θ (toEuclid2P (r - (R - 1), z))

lemma SliceRep2DP.fn_def {R : ℝ} (s : SliceRep2DP R) (r θ z : ℝ) :
    s.fn r θ z = s.rep θ (toEuclid2P (r - (R - 1), z)) := rfl

/-- Constructs a `SliceRep2DP` from a continuous `2π`-periodic `L²(unitSquareOpen)` curve. -/
def mkSliceRep2DP (R : ℝ) (w : ℝ → Lp ℝ 2 μSqP) (hw : Continuous w)
    (hper : ∀ θ : ℝ, w (θ + 2 * Real.pi) = w θ) : SliceRep2DP R :=
  let h := jointlyMeasurableRep2DP w hw hper
  { w := w, hw := hw, rep := Classical.choose h,
    hmeas := (Classical.choose_spec h).1, hae := (Classical.choose_spec h).2,
    hsq := integrableOn_rep2D_sqP R w hw _ (Classical.choose_spec h).1
      (Classical.choose_spec h).2 }

lemma mkSliceRep2DP_w (R : ℝ) (w : ℝ → Lp ℝ 2 μSqP) (hw : Continuous w)
    (hper : ∀ θ : ℝ, w (θ + 2 * Real.pi) = w θ) :
    (mkSliceRep2DP R w hw hper).w = w := rfl

end ParametricSlices

end Papers.arxiv_2212_05809
