module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Arnold, C. Coine, "Growth rate of
   eventually positive Kreiss bounded $C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$",
   arXiv:2207.08443, https://arxiv.org/abs/2207.08443, DOI:
   https://doi.org/10.1007/s00028-022-00860-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08443.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.Identity
import TauCeti.Analysis.Semigroups.Resolvent.Complex
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Sharp Weighted-Translation Growth Witness on `L¹(ℝ₊)` and Concrete Non-Vacuity Witnesses

This module formalizes Remark 4.3 of `arXiv:2207.08443` (L. Arnold and C. Coine, *Growth rate of
eventually positive Kreiss bounded $C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$*, J. Evol. Equ.
2022), together with concrete non-vacuity witnesses on `Lp ℂ 2 (volume : Measure ℝ)` and
`C(Icc (0 : ℝ) 1, ℂ)`, proved under standard Lean axioms:

1. **Remark 4.3 (`exists_weighted_translation_kreiss_l1_growth`)**: for every $\varepsilon \in
   (0, 1)$, the weighted left-translation $C_0$-semigroup
   $$(T_t f)(x) = \left(\frac{x + t + 1}{x + 1}\right)^{1 - \varepsilon} f(x + t) \quad (x \ge 0,\;
   t \ge 0)$$
   on `Lp ℂ 1 (volume.restrict (Ici (0 : ℝ)))` is complex-linear, positive
   (`IsLpPositiveSemigroup`), Kreiss bounded (`IsKreissBounded`), and satisfies the exact operator
   norm identity $\|T_t\| = (t + 1)^{1 - \varepsilon}$ for every $t \ge 0$, demonstrating the
   sharpness of Theorem 4.1.
2. **Concrete non-vacuity witnesses**: `exists_kreiss_positive_l2_witness` on
   `Lp ℂ 2 (volume : Measure ℝ)` and `exists_kreiss_positive_continuousMap_unitInterval_witness`
   on `C(Icc (0 : ℝ) 1, ℂ)` simultaneously inhabiting every hypothesis of the $L^p$ and
   $\mathcal{C}(K)$ main theorems with positive operator norm.

## Main declarations

- `Papers.arxiv_2207_08443.exists_weighted_translation_kreiss_l1_growth`
- `Papers.arxiv_2207_08443.exists_kreiss_positive_l2_witness`
- `Papers.arxiv_2207_08443.exists_kreiss_positive_continuousMap_unitInterval_witness`

## Source correspondence

In `main.tex` (`arXiv:2207.08443`):
- Remark 4.3 (`main.tex:681-683`): `exists_weighted_translation_kreiss_l1_growth`.
- Theorems 3.1, 4.1, and 4.6 non-vacuity: `exists_kreiss_positive_l2_witness`,
  `exists_kreiss_positive_continuousMap_unitInterval_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08443

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal
open TauCeti.Semigroups

/-! ### 1. Concrete Identity-Semigroup Non-Vacuity Witnesses on `L²(ℝ)` and `C([0, 1], ℂ)` -/

section IdentityWitnesses

private lemma isComplexLinear_id (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    (StronglyContinuousSemigroup.id X).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x
  simp

private lemma isKreissBounded_id (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] :
    IsKreissBounded (StronglyContinuousSemigroup.id X) (isComplexLinear_id X) := by
  refine isKreissBounded_iff.mpr ⟨1, zero_lt_one, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · exact (StronglyContinuousSemigroup.id X).mem_resolventSet_complexGenerator
      (isComplexLinear_id X) StronglyContinuousSemigroup.id_hasGrowthBound hlam
  · simpa using (StronglyContinuousSemigroup.id X).norm_resolvent_complexGenerator_le
      (isComplexLinear_id X) StronglyContinuousSemigroup.id_hasGrowthBound hlam

/-- Concrete non-vacuity witness on `Lp ℂ 2 (volume : Measure ℝ)` simultaneously satisfying
`IsLpPositiveSemigroup`, `IsKreissBounded`, and `‖S.realOperator t‖ = 1` for all $t \ge 0$. -/
theorem exists_kreiss_positive_l2_witness :
    ∃ (S : StronglyContinuousSemigroup (Lp ℂ 2 (volume : Measure ℝ))) (hS : S.IsComplexLinear),
      IsLpPositiveSemigroup S ∧ IsKreissBounded S hS ∧
      ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ = 1 := by
  refine ⟨StronglyContinuousSemigroup.id _, isComplexLinear_id _, ?_, isKreissBounded_id _,
    fun t _ ↦ ?_⟩
  · rw [isLpPositiveSemigroup_iff]
    intro t f hf
    simpa [StronglyContinuousSemigroup.id_apply_apply] using hf
  · rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]
    have hne : Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) := by
      let u := indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))
        (by simp : volume (Icc (0 : ℝ) 1) ≠ ∞) (1 : ℂ)
      have hu : ‖u‖ ≠ 0 := by
        rw [norm_indicatorConstLp (by norm_num) (by simp)]
        simp [Real.volume_real_Icc_of_le zero_le_one]
      exact ⟨⟨u, 0, fun h ↦ hu (by simp [h])⟩⟩
    exact ContinuousLinearMap.norm_id

/-- Concrete non-vacuity witness on `C(Icc (0 : ℝ) 1, ℂ)` simultaneously satisfying
`IsContinuousMapUniformlyEventuallyPositive`, `IsKreissBounded`, and `‖S.realOperator t‖ = 1` for
all $t \ge 0$. -/
theorem exists_kreiss_positive_continuousMap_unitInterval_witness :
    ∃ (S : StronglyContinuousSemigroup C(Icc (0 : ℝ) 1, ℂ)) (hS : S.IsComplexLinear),
      IsContinuousMapUniformlyEventuallyPositive S ∧ IsKreissBounded S hS ∧
      ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ = 1 := by
  refine ⟨StronglyContinuousSemigroup.id _, isComplexLinear_id _, ?_, isKreissBounded_id _,
    fun t _ ↦ ?_⟩
  · rw [isContinuousMapUniformlyEventuallyPositive_iff]
    exact ⟨0, fun t _ _ hf x ↦ by simpa [StronglyContinuousSemigroup.id_apply_apply] using hf x⟩
  · rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]
    have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
    exact ContinuousLinearMap.norm_id

end IdentityWitnesses

/-! ### 2. Remark 4.3: Sharp Weighted-Translation Semigroup on `L¹(ℝ₊)` -/

section WeightedShiftL1

private noncomputable abbrev μPlus : Measure ℝ := volume.restrict (Ici (0 : ℝ))

private noncomputable def shiftWeight (γ : ℝ) (t : ℝ≥0) (x : ℝ) : ℝ :=
  if 0 ≤ x then ((x + (t : ℝ) + 1) / (x + 1)) ^ γ else 0

private lemma shiftWeight_of_nonneg {γ : ℝ} {t : ℝ≥0} {x : ℝ} (hx : 0 ≤ x) :
    shiftWeight γ t x = ((x + (t : ℝ) + 1) / (x + 1)) ^ γ := by
  simp [shiftWeight, hx]

private lemma shiftWeight_nonneg (γ : ℝ) (t : ℝ≥0) (x : ℝ) : 0 ≤ shiftWeight γ t x := by
  dsimp [shiftWeight]; split_ifs with hx
  · exact Real.rpow_nonneg (div_nonneg (by positivity) (by linarith)) γ
  · exact le_rfl

private lemma shiftWeight_le_of_nonneg {γ : ℝ} (hγ0 : 0 ≤ γ) (t : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    shiftWeight γ t x ≤ ((t : ℝ) + 1) ^ γ := by
  rw [shiftWeight_of_nonneg hx]
  refine Real.rpow_le_rpow (div_nonneg (by positivity) (by linarith)) ?_ hγ0
  rw [div_le_iff₀ (by linarith)]
  have ht : 0 ≤ (t : ℝ) := t.coe_nonneg
  nlinarith

private lemma shiftWeight_measurable (γ : ℝ) (t : ℝ≥0) : Measurable (shiftWeight γ t) := by
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact ((measurable_id.add_const (t : ℝ)).add_const 1).div (measurable_id.add_const 1)
    |>.pow_const γ

private lemma shiftWeight_zero (γ : ℝ) {x : ℝ} (hx : 0 ≤ x) : shiftWeight γ 0 x = 1 := by
  rw [shiftWeight_of_nonneg hx]
  simp [div_self (by linarith : x + 1 ≠ 0)]

private lemma shiftWeight_cocycle (γ : ℝ) (s t : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    shiftWeight γ s x * shiftWeight γ t (x + (s : ℝ)) = shiftWeight γ (s + t) x := by
  have hxs : 0 ≤ x + (s : ℝ) := add_nonneg hx s.coe_nonneg
  rw [shiftWeight_of_nonneg hx, shiftWeight_of_nonneg hxs, shiftWeight_of_nonneg hx]
  rw [← Real.mul_rpow (div_nonneg (by positivity) (by linarith))
    (div_nonneg (by positivity) (by linarith))]
  congr 1
  have h1 : x + 1 ≠ 0 := by linarith
  have h2 : x + (s : ℝ) + 1 ≠ 0 := by linarith
  push_cast
  field_simp
  ring

private lemma measurePreserving_add_Ici (t : ℝ≥0) :
    MeasurePreserving (fun x : ℝ ↦ x + (t : ℝ)) μPlus (volume.restrict (Ici (t : ℝ))) := by
  have hpre : (fun x : ℝ ↦ x + (t : ℝ)) ⁻¹' Ici (t : ℝ) = Ici (0 : ℝ) := by
    ext x; simp
  simpa [μPlus, hpre] using
    (measurePreserving_add_right volume (t : ℝ)).restrict_preimage_emb
      (measurableEmbedding_addRight (t : ℝ)) (Ici (t : ℝ))

private lemma weightedShift_memLp_one {γ : ℝ} (hγ0 : 0 ≤ γ) (t : ℝ≥0) {f : ℝ → ℂ}
    (hf : MemLp f 1 μPlus) :
    MemLp (fun x : ℝ ↦ (shiftWeight γ t x : ℂ) * f (x + (t : ℝ))) 1 μPlus := by
  have htrans : MemLp (fun x : ℝ ↦ f (x + (t : ℝ))) 1 μPlus :=
    hf.comp_add_right_restrict_of_mapsTo fun x hx ↦ add_nonneg hx t.coe_nonneg
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ (shiftWeight γ t x : ℂ) * f (x + (t : ℝ))) μPlus :=
    (Complex.continuous_ofReal.measurable.comp
      (shiftWeight_measurable γ t)).aestronglyMeasurable.mul htrans.aestronglyMeasurable
  rw [memLp_one_iff_integrable] at htrans ⊢
  refine (htrans.norm.const_mul (((t : ℝ) + 1) ^ γ)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (shiftWeight_nonneg γ t x)]
  exact mul_le_mul_of_nonneg_right (shiftWeight_le_of_nonneg hγ0 t hx) (norm_nonneg _)

private noncomputable def weightedShiftOp {γ : ℝ} (hγ0 : 0 ≤ γ) (t : ℝ≥0) :
    Lp ℂ 1 μPlus →L[ℂ] Lp ℂ 1 μPlus :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (weightedShift_memLp_one hγ0 t (Lp.memLp f)).toLp
        (fun x ↦ (shiftWeight γ t x : ℂ) * f (x + (t : ℝ)))
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine (MemLp.toLp_eq_toLp_iff _ _).mpr ?_
        have hadd : ∀ᵐ y ∂volume.restrict (Ici (t : ℝ)), (f + g) y = f y + g y :=
          ae_mono (Measure.restrict_mono (Ici_subset_Ici.mpr t.coe_nonneg) le_rfl)
            (Lp.coeFn_add f g)
        have hcomp := (measurePreserving_add_Ici t).quasiMeasurePreserving.ae_eq_comp hadd
        refine hcomp.mono fun x hx ↦ ?_
        dsimp only [Function.comp_def, Pi.add_apply] at hx ⊢
        rw [hx, mul_add]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]
        refine ((MemLp.toLp_const_smul c _).symm.trans ?_).symm
        refine (MemLp.toLp_eq_toLp_iff _ _).mpr ?_
        have hsmul : ∀ᵐ y ∂volume.restrict (Ici (t : ℝ)), (c • f) y = c * f y := by
          filter_upwards [ae_mono (Measure.restrict_mono (Ici_subset_Ici.mpr t.coe_nonneg) le_rfl)
            (Lp.coeFn_smul c f)] with y hy
          simpa using hy
        refine ((measurePreserving_add_Ici t).quasiMeasurePreserving.ae_eq_comp hsmul).mono
          fun x hx ↦ ?_
        dsimp only [Function.comp_def, Pi.smul_apply, smul_eq_mul] at hx ⊢
        rw [hx]; ring }
    (((t : ℝ) + 1) ^ γ) fun f ↦ by
      have hf_int : Integrable f μPlus := memLp_one_iff_integrable.mp (Lp.memLp f)
      have htrans_int : Integrable (fun x : ℝ ↦ f (x + (t : ℝ))) μPlus :=
        memLp_one_iff_integrable.mp
          ((Lp.memLp f).comp_add_right_restrict_of_mapsTo fun x hx ↦ add_nonneg hx t.coe_nonneg)
      rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hcoe := (weightedShift_memLp_one hγ0 t (Lp.memLp f)).coeFn_toLp
      rw [integral_congr_ae (hcoe.mono fun x hx ↦ congrArg norm hx)]
      have hpt : ∀ᵐ x ∂μPlus,
          ‖(shiftWeight γ t x : ℂ) * f (x + (t : ℝ))‖ ≤
            ((t : ℝ) + 1) ^ γ * ‖f (x + (t : ℝ))‖ := by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (shiftWeight_nonneg γ t x)]
        exact mul_le_mul_of_nonneg_right (shiftWeight_le_of_nonneg hγ0 t hx) (norm_nonneg _)
      have hint1 : Integrable (fun x : ℝ ↦ ‖(shiftWeight γ t x : ℂ) * f (x + (t : ℝ))‖) μPlus :=
        (memLp_one_iff_integrable.mp (weightedShift_memLp_one hγ0 t (Lp.memLp f))).norm
      calc ∫ x, ‖(shiftWeight γ t x : ℂ) * f (x + (t : ℝ))‖ ∂μPlus
          ≤ ∫ x, ((t : ℝ) + 1) ^ γ * ‖f (x + (t : ℝ))‖ ∂μPlus :=
            integral_mono_ae hint1 (htrans_int.norm.const_mul _) hpt
        _ = ((t : ℝ) + 1) ^ γ * ∫ x, ‖f (x + (t : ℝ))‖ ∂μPlus := integral_const_mul _ _
        _ = ((t : ℝ) + 1) ^ γ * ∫ y in Ici (t : ℝ), ‖f y‖ := by
            rw [(measurePreserving_add_Ici t).integral_comp (measurableEmbedding_addRight (t : ℝ))
              (fun y ↦ ‖f y‖)]
        _ ≤ ((t : ℝ) + 1) ^ γ * ∫ y, ‖f y‖ ∂μPlus := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) γ)
            exact setIntegral_mono_set hf_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ hy ↦ t.coe_nonneg.trans hy)

private lemma weightedShiftOp_coeFn {γ : ℝ} (hγ0 : 0 ≤ γ) (t : ℝ≥0) (f : Lp ℂ 1 μPlus) :
    ∀ᵐ x ∂μPlus, weightedShiftOp hγ0 t f x = (shiftWeight γ t x : ℂ) * f (x + (t : ℝ)) :=
  (weightedShift_memLp_one hγ0 t (Lp.memLp f)).coeFn_toLp

private lemma weightedShiftOp_norm_eq {γ : ℝ} (hγ0 : 0 ≤ γ) (t : ℝ≥0) :
    ‖weightedShiftOp hγ0 t‖ = ((t : ℝ) + 1) ^ γ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (by positivity) γ) _) ?_
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hcont : ContinuousAt (fun u : ℝ ↦ ((u + (t : ℝ) + 1) / (u + 1)) ^ γ) 0 := by
    refine ContinuousAt.rpow (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
      continuousAt_const (Or.inl (by positivity))
  have h0 : (((0 : ℝ) + (t : ℝ) + 1) / ((0 : ℝ) + 1)) ^ γ = ((t : ℝ) + 1) ^ γ := by simp
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨r, hr_pos, hr⟩ := hcont δ hδ
  let η : ℝ := min (r / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hr_pos) zero_lt_one
  let S_set : Set ℝ := Icc (t : ℝ) ((t : ℝ) + η)
  have hS_sub : S_set ⊆ Ici (0 : ℝ) := fun y hy ↦ t.coe_nonneg.trans hy.1
  have hμS : μPlus S_set = ENNReal.ofReal η := by
    dsimp [μPlus, S_set]
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hS_sub, Real.volume_Icc]
    ring_nf
  have hμS_lt : μPlus S_set ≠ ∞ := by rw [hμS]; exact ENNReal.ofReal_ne_top
  let g : Lp ℂ 1 μPlus := indicatorConstLp 1 measurableSet_Icc hμS_lt 1
  have hg_norm : ‖g‖ = η := by
    rw [norm_indicatorConstLp one_ne_zero (by simp), Measure.real, hμS,
      ENNReal.toReal_ofReal hη_pos.le]
    simp
  have hTg_ge : (((t : ℝ) + 1) ^ γ - δ) * η ≤ ‖weightedShiftOp hγ0 t g‖ := by
    rw [L1.norm_eq_integral_norm]
    have hcoe_g : ∀ᵐ y ∂volume.restrict (Ici (t : ℝ)), g y = S_set.indicator 1 y :=
      ae_mono (Measure.restrict_mono (Ici_subset_Ici.mpr t.coe_nonneg) le_rfl)
        indicatorConstLp_coeFn
    have hcomp_g := (measurePreserving_add_Ici t).quasiMeasurePreserving.ae_eq_comp hcoe_g
    have hae_Tg : ∀ᵐ x ∂μPlus, ‖weightedShiftOp hγ0 t g x‖ =
        (Icc (0 : ℝ) η).indicator (fun x ↦ shiftWeight γ t x) x := by
      filter_upwards [weightedShiftOp_coeFn hγ0 t g, hcomp_g] with x hx hgx
      dsimp only [Function.comp_def] at hgx
      rw [hx, hgx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (shiftWeight_nonneg γ t x)]
      by_cases hxI : x ∈ Icc (0 : ℝ) η
      · have hxS : x + (t : ℝ) ∈ S_set := ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
        simp [hxI, hxS]
      · have hxS : x + (t : ℝ) ∉ S_set := fun h ↦ hxI ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [hxI, hxS]
    rw [integral_congr_ae hae_Tg, integral_indicator measurableSet_Icc]
    have hrest : μPlus.restrict (Icc (0 : ℝ) η) = volume.restrict (Icc (0 : ℝ) η) := by
      dsimp [μPlus]
      rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr Icc_subset_Ici_self]
    rw [hrest]
    have hlow : ∀ x ∈ Icc (0 : ℝ) η, ((t : ℝ) + 1) ^ γ - δ ≤ shiftWeight γ t x := fun x hx ↦ by
      rw [shiftWeight_of_nonneg hx.1]
      have hdist : dist x 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
        exact lt_of_le_of_lt hx.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
      have hball := hr hdist
      rw [h0, Real.dist_eq] at hball
      linarith [(abs_lt.mp hball).1]
    have hint_w : IntegrableOn (shiftWeight γ t) (Icc (0 : ℝ) η) volume := by
      refine ContinuousOn.integrableOn_Icc ?_
      refine ContinuousOn.congr ?_ fun x hx ↦ shiftWeight_of_nonneg hx.1
      exact ContinuousOn.rpow_const
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ by linarith [(mem_Icc.mp hx).1])
        fun x hx ↦ Or.inl (div_ne_zero (by linarith [(mem_Icc.mp hx).1, t.coe_nonneg])
          (by linarith [(mem_Icc.mp hx).1]))
    calc (((t : ℝ) + 1) ^ γ - δ) * η
        = ∫ _ in Icc (0 : ℝ) η, (((t : ℝ) + 1) ^ γ - δ) := by
          simp [Real.volume_real_Icc_of_le hη_pos.le, mul_comm]
      _ ≤ ∫ x in Icc (0 : ℝ) η, shiftWeight γ t x :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint_w measurableSet_Icc hlow
  have hop := (weightedShiftOp hγ0 t).le_opNorm g
  rw [hg_norm] at hop
  have hle : ((t : ℝ) + 1) ^ γ - δ ≤ ‖weightedShiftOp hγ0 t‖ :=
    le_of_mul_le_mul_right (hTg_ge.trans hop) hη_pos
  linarith

private lemma weightedShiftOp_continuousAt_zero {γ : ℝ} (hγ0 : 0 ≤ γ) (f : Lp ℂ 1 μPlus) :
    ContinuousAt (fun t : ℝ≥0 ↦ weightedShiftOp hγ0 t f) 0 := by
  have hf_int : Integrable f μPlus := memLp_one_iff_integrable.mp (Lp.memLp f)
  let F_ext : ℝ → ℂ := (Ici (0 : ℝ)).indicator f
  have hF_int : Integrable F_ext volume :=
    (integrable_indicator_iff measurableSet_Ici).mpr hf_int
  have hzero : weightedShiftOp hγ0 0 f = f := by
    refine Lp.ext ?_
    filter_upwards [weightedShiftOp_coeFn hγ0 0 f, ae_restrict_mem measurableSet_Ici] with x hx hx0
    rw [hx, shiftWeight_zero γ hx0]; simp
  rw [ContinuousAt, hzero, Metric.tendsto_nhds]
  intro ε hε
  let Cγ : ℝ := (2 : ℝ) ^ γ + 1
  have hCγ_pos : 0 < Cγ := by positivity
  have htrans_cont : Tendsto (fun t : ℝ≥0 ↦ ∫ x : ℝ, ‖F_ext (x - (-(t : ℝ))) - F_ext (x - 0)‖)
      (𝓝 0) (𝓝 0) :=
    hF_int.tendsto_integral_norm_translate_sub
      ((continuous_neg.comp NNReal.continuous_coe).tendsto' 0 0 (by simp))
  have hw_unif : Tendsto (fun t : ℝ≥0 ↦ (((t : ℝ) + 1) ^ γ - 1) * ‖f‖) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ≥0 ↦ (((t : ℝ) + 1) ^ γ - 1) * ‖f‖) 0 :=
      ((ContinuousAt.rpow (NNReal.continuous_coe.continuousAt.add continuousAt_const)
        continuousAt_const (Or.inl (by norm_num))).sub continuousAt_const).mul continuousAt_const
    simpa using hc.tendsto
  have hev1 := htrans_cont.eventually (gt_mem_nhds (show 0 < ε / (4 * Cγ) by positivity))
  have hev2 := hw_unif.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))
  have hev3 : ∀ᶠ t : ℝ≥0 in 𝓝 0, (t : ℝ) < 1 :=
    NNReal.continuous_coe.continuousAt.tendsto.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hev1, hev2, hev3] with t ht_tr ht_w ht1
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  have hae : ∀ᵐ x ∂μPlus, ‖(weightedShiftOp hγ0 t f - f) x‖ ≤
      Cγ * ‖F_ext (x + (t : ℝ)) - F_ext x‖ + (((t : ℝ) + 1) ^ γ - 1) * ‖f x‖ := by
    filter_upwards [Lp.coeFn_sub (weightedShiftOp hγ0 t f) f,
      weightedShiftOp_coeFn hγ0 t f, ae_restrict_mem measurableSet_Ici] with x hsub hx hx0
    have hx0' : 0 ≤ x := mem_Ici.mp hx0
    rw [hsub, Pi.sub_apply, hx]
    have hFx : F_ext x = f x := indicator_of_mem hx0 f
    have hFxt : F_ext (x + (t : ℝ)) = f (x + (t : ℝ)) :=
      indicator_of_mem (add_nonneg hx0' t.coe_nonneg) f
    rw [hFx, hFxt]
    have hsplit : (shiftWeight γ t x : ℂ) * f (x + (t : ℝ)) - f x =
        (shiftWeight γ t x : ℂ) * (f (x + (t : ℝ)) - f x) +
          ((shiftWeight γ t x - 1 : ℝ) : ℂ) * f x := by push_cast; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (shiftWeight_nonneg γ t x)]
      have hw_le : shiftWeight γ t x ≤ Cγ := by
        refine (shiftWeight_le_of_nonneg hγ0 t hx0').trans ?_
        have h2 : (t : ℝ) + 1 ≤ 2 := by linarith
        exact (Real.rpow_le_rpow (by positivity) h2 hγ0).trans (by dsimp [Cγ]; linarith)
      exact mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)
    · rw [norm_mul, Complex.norm_real]
      have hw_ge1 : 1 ≤ shiftWeight γ t x := by
        rw [shiftWeight_of_nonneg hx0']
        exact Real.one_le_rpow ((one_le_div (by linarith)).mpr (by linarith [t.coe_nonneg])) hγ0
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hw_ge1)]
      exact mul_le_mul_of_nonneg_right
        (sub_le_sub_right (shiftWeight_le_of_nonneg hγ0 t hx0') 1) (norm_nonneg _)
  have hint_lhs : Integrable (fun x ↦ ‖(weightedShiftOp hγ0 t f - f) x‖) μPlus :=
    (memLp_one_iff_integrable.mp (Lp.memLp _)).norm
  have hint_tr_plus : Integrable (fun x ↦ ‖F_ext (x + (t : ℝ)) - F_ext x‖) μPlus :=
    ((hF_int.comp_add_right (t : ℝ)).sub hF_int).norm.integrableOn
  have hint_rhs : Integrable (fun x ↦ Cγ * ‖F_ext (x + (t : ℝ)) - F_ext x‖ +
      (((t : ℝ) + 1) ^ γ - 1) * ‖f x‖) μPlus :=
    (hint_tr_plus.const_mul Cγ).add (hf_int.norm.const_mul _)
  have hint_le := integral_mono_ae hint_lhs hint_rhs hae
  rw [integral_add (hint_tr_plus.const_mul Cγ) (hf_int.norm.const_mul _),
    integral_const_mul, integral_const_mul] at hint_le
  have hfnorm : ∫ x, ‖f x‖ ∂μPlus = ‖f‖ := (L1.norm_eq_integral_norm f).symm
  rw [hfnorm] at hint_le
  have htr_le : ∫ x, ‖F_ext (x + (t : ℝ)) - F_ext x‖ ∂μPlus ≤
      ∫ x : ℝ, ‖F_ext (x - (-(t : ℝ))) - F_ext (x - 0)‖ := by
    have heq_fn : (fun x : ℝ ↦ ‖F_ext (x + (t : ℝ)) - F_ext x‖) =
        fun x : ℝ ↦ ‖F_ext (x - (-(t : ℝ))) - F_ext (x - 0)‖ := by
      ext x; simp [sub_neg_eq_add]
    rw [heq_fn]
    exact setIntegral_le_integral
      (((hF_int.comp_add_right (t : ℝ)).sub hF_int).norm.congr
        (Eventually.of_forall fun x ↦ by simp [sub_neg_eq_add]))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
  calc ∫ x, ‖(weightedShiftOp hγ0 t f - f) x‖ ∂μPlus
      ≤ Cγ * (∫ x, ‖F_ext (x + (t : ℝ)) - F_ext x‖ ∂μPlus) +
          (((t : ℝ) + 1) ^ γ - 1) * ‖f‖ := hint_le
    _ ≤ Cγ * (∫ x : ℝ, ‖F_ext (x - (-(t : ℝ))) - F_ext (x - 0)‖) +
          (((t : ℝ) + 1) ^ γ - 1) * ‖f‖ :=
        add_le_add (mul_le_mul_of_nonneg_left htr_le hCγ_pos.le) le_rfl
    _ < Cγ * (ε / (4 * Cγ)) + ε / 4 :=
        add_lt_add (mul_lt_mul_of_pos_left ht_tr hCγ_pos) ht_w
    _ = ε / 2 := by field_simp; ring
    _ < ε := half_lt_self hε

private noncomputable def weightedShiftSemigroup {γ : ℝ} (hγ0 : 0 ≤ γ) :
    StronglyContinuousSemigroup (Lp ℂ 1 μPlus) where
  toFun t := (weightedShiftOp hγ0 t).restrictScalars ℝ
  map_zero' := ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    change ∀ᵐ x ∂μPlus,
      ((weightedShiftOp hγ0 0) f) x = ((ContinuousLinearMap.id ℝ (Lp ℂ 1 μPlus)) f) x
    filter_upwards [weightedShiftOp_coeFn hγ0 0 f, ae_restrict_mem measurableSet_Ici] with x hx hx0
    simp [hx, shiftWeight_zero γ hx0]
  map_add' s t := ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    change ∀ᵐ x ∂μPlus,
      ((weightedShiftOp hγ0 (s + t)) f) x = ((weightedShiftOp hγ0 s) ((weightedShiftOp hγ0 t) f)) x
    have hcoe_t : ∀ᵐ y ∂volume.restrict (Ici (s : ℝ)),
        weightedShiftOp hγ0 t f y = (shiftWeight γ t y : ℂ) * f (y + (t : ℝ)) :=
      ae_mono (Measure.restrict_mono (Ici_subset_Ici.mpr s.coe_nonneg) le_rfl)
        (weightedShiftOp_coeFn hγ0 t f)
    have hcomp_t := (measurePreserving_add_Ici s).quasiMeasurePreserving.ae_eq_comp hcoe_t
    filter_upwards [weightedShiftOp_coeFn hγ0 (s + t) f,
      weightedShiftOp_coeFn hγ0 s (weightedShiftOp hγ0 t f), hcomp_t,
      ae_restrict_mem measurableSet_Ici] with x hst hs htx hx0
    dsimp only [Function.comp_def] at htx
    rw [hst, hs, htx, ← mul_assoc, ← Complex.ofReal_mul, shiftWeight_cocycle γ s t hx0]
    push_cast; ring_nf
  continuousAt_zero' f := weightedShiftOp_continuousAt_zero hγ0 f

private lemma weightedShiftSemigroup_isComplexLinear {γ : ℝ} (hγ0 : 0 ≤ γ) :
    (weightedShiftSemigroup hγ0).IsComplexLinear :=
  (StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun t z f ↦ by
    change weightedShiftOp hγ0 t (z • f) = z • weightedShiftOp hγ0 t f
    exact (weightedShiftOp hγ0 t).map_smul z f

private lemma weightedShiftSemigroup_hasGrowthBound {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    (weightedShiftSemigroup hγ0).HasGrowthBound δ (Real.exp δ * max 1 (δ⁻¹)) := by
  have hM1 : 1 ≤ Real.exp δ * max 1 (δ⁻¹) := by
    have h1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ.le
    have h2 : 1 ≤ max 1 (δ⁻¹) := le_max_left _ _
    nlinarith
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound hM1 fun t ht ↦ ?_
  rw [StronglyContinuousSemigroup.realOperator_def]
  have hnorm_eq : ‖(weightedShiftSemigroup hγ0) t.toNNReal‖ = (t + 1) ^ γ := by
    change ‖(weightedShiftOp hγ0 t.toNNReal).restrictScalars ℝ‖ = _
    rw [ContinuousLinearMap.norm_restrictScalars, weightedShiftOp_norm_eq hγ0 t.toNNReal,
      Real.coe_toNNReal t ht]
  rw [hnorm_eq]
  have hrpow_le : (t + 1) ^ γ ≤ t + 1 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hγ1).trans_eq (Real.rpow_one _)
  have hexp : δ * (t + 1) ≤ Real.exp (δ * (t + 1)) := by
    linarith [Real.add_one_le_exp (δ * (t + 1))]
  rw [show Real.exp (δ * (t + 1)) = Real.exp δ * Real.exp (δ * t) by
    rw [← Real.exp_add]; ring_nf] at hexp
  have ht1_le : t + 1 ≤ (Real.exp δ * δ⁻¹) * Real.exp (δ * t) := by
    calc t + 1 ≤ Real.exp δ * Real.exp (δ * t) / δ := (le_div_iff₀' hδ).mpr hexp
      _ = (Real.exp δ * δ⁻¹) * Real.exp (δ * t) := by ring
  refine hrpow_le.trans (ht1_le.trans ?_)
  gcongr
  exact le_max_right 1 δ⁻¹

private lemma kernel_integral_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {α : ℝ} (hα : 0 < α)
    (y : ℝ) (hy : 0 ≤ y) :
    ∫ t in Ioo (0 : ℝ) y, Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε) ≤
      (4 + 4 / ε) / α := by
  by_cases hy0 : y = 0
  · subst hy0
    simp only [Ioo_self, Measure.restrict_empty, integral_zero_measure]
    positivity
  have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  have hint_lhs_on : ∀ s ⊆ Icc (0 : ℝ) y, IntegrableOn
      (fun t : ℝ ↦ Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε)) s := fun s hs ↦ by
    refine IntegrableOn.mono_set ?_ hs
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.mul (by fun_prop) ?_)
    exact ContinuousOn.rpow_const
      (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ by linarith [ht.2])
      fun _ _ ↦ Or.inr (by linarith)
  have hle2_pt : ∀ t ∈ Ioo (0 : ℝ) (y / 2 + 1 / 2),
      Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε) ≤ 2 * Real.exp (-α * t) := by
    intro t ht
    have hdiv : (y + 1) / (y - t + 1) ≤ 2 :=
      (div_le_iff₀ (by linarith [ht.2])).mpr (by linarith [ht.1, ht.2])
    have hw2 : ((y + 1) / (y - t + 1)) ^ (1 - ε) ≤ 2 := by
      calc ((y + 1) / (y - t + 1)) ^ (1 - ε)
          ≤ (2 : ℝ) ^ (1 - ε) := Real.rpow_le_rpow
            (div_nonneg (by linarith) (by linarith [ht.2])) hdiv (by linarith)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw2 (Real.exp_pos _).le
  have hexp_int : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-α * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul 2
  have hexp_val : ∫ t in Ioi (0 : ℝ), 2 * Real.exp (-α * t) = 2 / α := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  by_cases hy1 : y ≤ 1
  · calc ∫ t in Ioo (0 : ℝ) y, Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε)
        ≤ ∫ t in Ioo (0 : ℝ) y, 2 * Real.exp (-α * t) :=
          setIntegral_mono_on (hint_lhs_on _ Ioo_subset_Icc_self)
            (hexp_int.mono_set fun _ h ↦ h.1) measurableSet_Ioo fun t ht ↦
              hle2_pt t ⟨ht.1, by linarith [ht.2, hy1]⟩
      _ ≤ ∫ t in Ioi (0 : ℝ), 2 * Real.exp (-α * t) :=
          setIntegral_mono_set hexp_int
            (Eventually.of_forall fun _ ↦ mul_nonneg zero_le_two (Real.exp_pos _).le)
            (Eventually.of_forall fun _ h ↦ h.1)
      _ = 2 / α := hexp_val
      _ ≤ (4 + 4 / ε) / α := by
          refine div_le_div_of_nonneg_right ?_ hα.le
          have h4e : 0 ≤ 4 / ε := by positivity
          linarith
  · push Not at hy1
    have hrpow_split : ∀ t : ℝ, t < y + 1 →
        ((y + 1) / (y - t + 1)) ^ (1 - ε) = (y + 1) ^ (1 - ε) * (y - t + 1) ^ (ε - 1) := by
      intro t ht
      rw [Real.div_rpow (by linarith) (by linarith), div_eq_mul_inv,
        ← Real.rpow_neg (by linarith), show -(1 - ε) = ε - 1 by ring]
    have hint_rhs : IntegrableOn
        (fun t : ℝ ↦ (y + 1) ^ (1 - ε) * (y - t + 1) ^ (ε - 1)) (Ioc 0 y) := by
      refine IntegrableOn.mono_set ?_ Ioc_subset_Icc_self
      refine ContinuousOn.integrableOn_Icc (ContinuousOn.const_mul ?_ _)
      exact ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl (by linarith [ht.2])
    have heval : ∫ t in Ioc (0 : ℝ) y, (y + 1) ^ (1 - ε) * (y - t + 1) ^ (ε - 1) =
        (y + 1) ^ (1 - ε) * (((y + 1) ^ ε - 1) / ε) := by
      rw [← intervalIntegral.integral_of_le hy_pos.le, intervalIntegral.integral_const_mul]
      congr 1
      have hsub_eq : (fun t : ℝ ↦ (y - t + 1) ^ (ε - 1)) =
          fun t : ℝ ↦ ((y + 1) - t) ^ (ε - 1) := funext fun _ ↦ by ring_nf
      rw [hsub_eq, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (ε - 1)) (y + 1),
        add_sub_cancel_left, sub_zero, integral_rpow (Or.inl (by linarith)),
        show ε - 1 + 1 = ε by ring, Real.one_rpow]
    have hprod : (y + 1) ^ (1 - ε) * (((y + 1) ^ ε - 1) / ε) ≤ (y + 1) / ε := by
      calc (y + 1) ^ (1 - ε) * (((y + 1) ^ ε - 1) / ε)
          ≤ (y + 1) ^ (1 - ε) * ((y + 1) ^ ε / ε) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hε0.le)
              (Real.rpow_nonneg (by linarith) _)
        _ = ((y + 1) ^ (1 - ε) * (y + 1) ^ ε) / ε := by ring
        _ = (y + 1) / ε := by
            rw [← Real.rpow_add (by linarith), show 1 - ε + ε = 1 by ring, Real.rpow_one]
    by_cases hy2α : y ≤ 2 / α
    · have hmono : ∀ t ∈ Ioo (0 : ℝ) y,
          Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε) ≤
            (y + 1) ^ (1 - ε) * (y - t + 1) ^ (ε - 1) := fun t ht ↦ by
        have hexp1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
        rw [hrpow_split t (by linarith [ht.2])]
        exact mul_le_of_le_one_left
          (mul_nonneg (Real.rpow_nonneg (by linarith) _)
            (Real.rpow_nonneg (by linarith [ht.2]) _)) hexp1
      have hle1 : ∫ t in Ioo (0 : ℝ) y,
            Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε) ≤
          ∫ t in Ioc (0 : ℝ) y, (y + 1) ^ (1 - ε) * (y - t + 1) ^ (ε - 1) := by
        rw [integral_Ioc_eq_integral_Ioo]
        exact setIntegral_mono_on (hint_lhs_on _ Ioo_subset_Icc_self)
          (hint_rhs.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo hmono
      rw [heval] at hle1
      have h_y1_le : y + 1 ≤ 4 / α := by
        have h2y : y + 1 ≤ 2 * y := by linarith
        have h4 : 2 * (2 / α) = 4 / α := by ring
        linarith
      have hdiv_le : (y + 1) / ε ≤ (4 / ε) / α := by
        calc (y + 1) / ε ≤ (4 / α) / ε := div_le_div_of_nonneg_right h_y1_le hε0.le
          _ = (4 / ε) / α := by ring
      calc ∫ t in Ioo (0 : ℝ) y, Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε)
          ≤ (y + 1) / ε := hle1.trans hprod
        _ ≤ (4 / ε) / α := hdiv_le
        _ ≤ (4 + 4 / ε) / α := div_le_div_of_nonneg_right (by linarith) hα.le
    · push Not at hy2α
      have hy2_pos : 0 < y / 2 := half_pos hy_pos
      have hy2_lt : y / 2 < y := half_lt_self hy_pos
      have hunion : Ioc (0 : ℝ) y = Ioc 0 (y / 2) ∪ Ioc (y / 2) y :=
        (Ioc_union_Ioc_eq_Ioc hy2_pos.le hy2_lt.le).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) (y / 2)) (Ioc (y / 2) y) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1.2
      have hint1 : IntegrableOn
          (fun t : ℝ ↦ Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε)) (Ioc 0 (y / 2)) :=
        hint_lhs_on _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hy2_lt.le))
      have hint2 : IntegrableOn
          (fun t : ℝ ↦ Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε)) (Ioc (y / 2) y) :=
        hint_lhs_on _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hy2_pos.le))
      have hsplit_int : ∫ t in Ioo (0 : ℝ) y,
            Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε) =
          (∫ t in Ioc (0 : ℝ) (y / 2),
            Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε)) +
          (∫ t in Ioc (y / 2) y,
            Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε)) := by
        rw [← integral_Ioc_eq_integral_Ioo, hunion,
          setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
      have hpart1 : ∫ t in Ioc (0 : ℝ) (y / 2),
            Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε) ≤ 2 / α := by
        have hle_pt1 : ∀ t ∈ Ioo (0 : ℝ) (y / 2),
            Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε) ≤ 2 * Real.exp (-α * t) :=
          fun t ht ↦ hle2_pt t ⟨ht.1, by linarith [ht.2]⟩
        calc ∫ t in Ioc (0 : ℝ) (y / 2),
              Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε)
            = ∫ t in Ioo (0 : ℝ) (y / 2),
                Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε) :=
              integral_Ioc_eq_integral_Ioo
          _ ≤ ∫ t in Ioo (0 : ℝ) (y / 2), 2 * Real.exp (-α * t) :=
              setIntegral_mono_on (hint1.mono_set Ioo_subset_Ioc_self)
                (hexp_int.mono_set fun _ h ↦ h.1) measurableSet_Ioo hle_pt1
          _ ≤ ∫ t in Ioi (0 : ℝ), 2 * Real.exp (-α * t) :=
              setIntegral_mono_set hexp_int
                (Eventually.of_forall fun _ ↦ mul_nonneg zero_le_two (Real.exp_pos _).le)
                (Eventually.of_forall fun _ h ↦ h.1)
          _ = 2 / α := hexp_val
      have hpart2 : ∫ t in Ioc (y / 2) y,
            Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε) ≤ (4 / ε) / α := by
        let E0 : ℝ := Real.exp (-α * y / 2)
        have hE0_pos : 0 < E0 := Real.exp_pos _
        have hle_pt2 : ∀ t ∈ Ioc (y / 2) y,
            Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε) ≤
              E0 * ((y + 1) ^ (1 - ε) * (y - t + 1) ^ (ε - 1)) := fun t ht ↦ by
          have hexp_le : Real.exp (-α * t) ≤ E0 :=
            Real.exp_le_exp.mpr (by nlinarith [ht.1])
          rw [hrpow_split t (by linarith [ht.2])]
          exact mul_le_mul_of_nonneg_right hexp_le
            (mul_nonneg (Real.rpow_nonneg (by linarith) _)
              (Real.rpow_nonneg (by linarith [ht.2]) _))
        have hsub_int : ∫ t in Ioc (y / 2) y,
              E0 * ((y + 1) ^ (1 - ε) * (y - t + 1) ^ (ε - 1)) ≤
            E0 * ((y + 1) / ε) := by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ hE0_pos.le
          have hsub_mono : ∫ t in Ioc (y / 2) y,
                (y + 1) ^ (1 - ε) * (y - t + 1) ^ (ε - 1) ≤
              ∫ t in Ioc (0 : ℝ) y, (y + 1) ^ (1 - ε) * (y - t + 1) ^ (ε - 1) :=
            setIntegral_mono_set hint_rhs
              ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
                mul_nonneg (Real.rpow_nonneg (by linarith) _)
                  (Real.rpow_nonneg (by linarith [ht.2]) _))
              (Eventually.of_forall fun t ht ↦ ⟨hy2_pos.trans ht.1, ht.2⟩)
          exact hsub_mono.trans (heval ▸ hprod)
        have hE0_le : E0 ≤ 2 / (α * y) := by
          have hexp_ge : α * y / 2 ≤ Real.exp (α * y / 2) := by
            linarith [Real.add_one_le_exp (α * y / 2)]
          have hinv := inv_anti₀ (by positivity : 0 < α * y / 2) hexp_ge
          dsimp [E0]
          rw [show -α * y / 2 = -(α * y / 2) by ring, Real.exp_neg]
          exact hinv.trans_eq (by field_simp)
        have hy1_lt : y + 1 ≤ 2 * y := by linarith
        calc ∫ t in Ioc (y / 2) y,
              Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε)
            ≤ ∫ t in Ioc (y / 2) y, E0 * ((y + 1) ^ (1 - ε) * (y - t + 1) ^ (ε - 1)) :=
              setIntegral_mono_on hint2
                (hint_rhs.mono_set (Ioc_subset_Ioc_left hy2_pos.le) |>.const_mul E0)
                measurableSet_Ioc hle_pt2
          _ ≤ E0 * ((y + 1) / ε) := hsub_int
          _ ≤ (2 / (α * y)) * ((2 * y) / ε) :=
              mul_le_mul hE0_le (div_le_div_of_nonneg_right hy1_lt hε0.le)
                (div_nonneg (by linarith) hε0.le) (by positivity)
          _ = (4 / ε) / α := by
              have hy_ne : y ≠ 0 := hy_pos.ne'
              field_simp
              norm_num
      calc ∫ t in Ioo (0 : ℝ) y, Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε)
          = (∫ t in Ioc (0 : ℝ) (y / 2),
              Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε)) +
            (∫ t in Ioc (y / 2) y,
              Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε)) := hsplit_int
        _ ≤ 2 / α + (4 / ε) / α := add_le_add hpart1 hpart2
        _ = (2 + 4 / ε) / α := by ring
        _ ≤ (4 + 4 / ε) / α := div_le_div_of_nonneg_right (by linarith) hα.le

private lemma weightedShiftSemigroup_isLpPositive {γ : ℝ} (hγ0 : 0 ≤ γ) :
    IsLpPositiveSemigroup (weightedShiftSemigroup hγ0) := by
  rw [isLpPositiveSemigroup_iff]
  intro t f hf
  filter_upwards [weightedShiftOp_coeFn hγ0 t f,
    (measurePreserving_add_Ici t).quasiMeasurePreserving.tendsto_ae.eventually
      (ae_mono (Measure.restrict_mono (Ici_subset_Ici.mpr t.coe_nonneg) le_rfl) hf),
    ae_restrict_mem measurableSet_Ici] with x hwx hfx hx0
  have hx0' : 0 ≤ x := mem_Ici.mp hx0
  change (((weightedShiftOp hγ0 t) f x).im = 0 ∧ 0 ≤ ((weightedShiftOp hγ0 t) f x).re)
  rw [hwx]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, hfx.1,
    zero_mul, mul_zero, add_zero, sub_zero]
  exact ⟨trivial, mul_nonneg (shiftWeight_nonneg γ t x) hfx.2⟩

private lemma weightedShiftSemigroup_isKreissBounded {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsKreissBounded (weightedShiftSemigroup (show 0 ≤ 1 - ε by linarith))
      (weightedShiftSemigroup_isComplexLinear (show 0 ≤ 1 - ε by linarith)) := by
  have hγ0 : 0 ≤ 1 - ε := by linarith
  have hγ1 : 1 - ε ≤ 1 := by linarith
  let S := weightedShiftSemigroup hγ0
  have hS : S.IsComplexLinear := weightedShiftSemigroup_isComplexLinear hγ0
  refine isKreissBounded_iff.mpr ⟨4 + 4 / ε, by positivity, ?_, ?_⟩
  · intro lam hlam
    exact S.mem_resolventSet_complexGenerator hS
      (weightedShiftSemigroup_hasGrowthBound hγ0 hγ1 (half_pos hlam)) (half_lt_self hlam)
  · intro lam hlam
    set α := lam.re
    have hα : 0 < α := hlam
    have hb := weightedShiftSemigroup_hasGrowthBound hγ0 hγ1 (half_pos hlam)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    rw [S.resolvent_complexGenerator_apply hS hb (half_lt_self hlam) f]
    have h_int_orb : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-(lam * (t : ℂ))) • S.realOperator t f) (Ioi 0) := by
      let δ := α / 2
      have hδ : 0 < δ := half_pos hα
      let M := Real.exp δ * max 1 δ⁻¹
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ ↦ Complex.exp (-(lam * (t : ℂ))) • S.realOperator t f)
          (volume.restrict (Ioi 0)) :=
        ((Complex.continuous_exp.comp
          (continuous_neg.comp (continuous_const.mul Complex.continuous_ofReal))).smul
          (S.continuous_realOperator_apply f)).aestronglyMeasurable
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr (half_lt_self hα)))
          0).const_mul (M * ‖f‖)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      rw [norm_smul, Complex.norm_exp, show (-(lam * (t : ℂ))).re = -α * t by simp [α]]
      have hSf : ‖S.realOperator t f‖ ≤ M * Real.exp (δ * t) * ‖f‖ :=
        ((S.realOperator t).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right (hb.bound t ht0) (norm_nonneg f))
      calc Real.exp (-α * t) * ‖S.realOperator t f‖
          ≤ Real.exp (-α * t) * (M * Real.exp (δ * t) * ‖f‖) :=
            mul_le_mul_of_nonneg_left hSf (Real.exp_pos _).le
        _ = M * ‖f‖ * (Real.exp (-α * t) * Real.exp (δ * t)) := by ring
        _ = M * ‖f‖ * Real.exp (-(α - δ) * t) := by
            rw [← Real.exp_add]; congr 2; ring
    have hg_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * ‖S.realOperator t f‖) (Ioi 0) :=
      IntegrableOn.congr_fun h_int_orb.norm
        (fun t _ ↦ by
          rw [norm_smul, Complex.norm_exp, show (-(lam * (t : ℂ))).re = -α * t by simp [α]])
        measurableSet_Ioi
    have hnorm_le : ‖∫ t in Ioi (0 : ℝ),
          Complex.exp (-(lam * (t : ℂ))) • S.realOperator t f‖ ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * ‖S.realOperator t f‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [norm_smul, Complex.norm_exp, show (-(lam * (t : ℂ))).re = -α * t by simp [α]]
    let k : ℝ → ℝ → ℝ := fun t y ↦
      if 0 < t ∧ t ≤ y then Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε) else 0
    have hk_nn : ∀ t y : ℝ, 0 ≤ k t y := fun t y ↦ by
      dsimp [k]; split_ifs with h
      · exact mul_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg (div_nonneg (by linarith [h.1, h.2]) (by linarith [h.2])) _)
      · exact le_rfl
    have hk_meas : Measurable (fun p : ℝ × ℝ ↦ k p.1 p.2) := by
      have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ p.2} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_le measurable_fst measurable_snd)
      refine Measurable.ite hset ?_ measurable_const
      refine (Real.continuous_exp.measurable.comp (measurable_fst.const_mul (-α))).mul ?_
      exact (((measurable_snd.add_const 1).div
        ((measurable_snd.sub measurable_fst).add_const 1)).pow_const (1 - ε))
    have hf_norm_meas : Measurable (fun y : ℝ ↦ ‖f y‖) :=
      (Lp.stronglyMeasurable f).measurable.norm
    let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (k p.1 p.2 * ‖f p.2‖)
    have hF_meas : Measurable F :=
      ENNReal.measurable_ofReal.comp (hk_meas.mul (hf_norm_meas.comp measurable_snd))
    have h_inner_eq : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-α * t) * ‖S.realOperator t f‖) =
          ∫⁻ y in Ici (0 : ℝ), F (t, y) := by
      intro t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      have hS_eq : S.realOperator t f = weightedShiftOp hγ0 t.toNNReal f := by
        rw [S.realOperator_def]; rfl
      have hcoe_fn := weightedShiftOp_coeFn hγ0 t.toNNReal f
      have hint_x : Integrable (fun x : ℝ ↦
          Real.exp (-α * t) * (shiftWeight (1 - ε) t.toNNReal x * ‖f (x + t)‖)) μPlus := by
        have hint_n : Integrable (fun x : ℝ ↦ ‖weightedShiftOp hγ0 t.toNNReal f x‖) μPlus :=
          (memLp_one_iff_integrable.mp (Lp.memLp _)).norm
        refine (hint_n.const_mul (Real.exp (-α * t))).congr ?_
        filter_upwards [hcoe_fn] with x hx
        rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (shiftWeight_nonneg _ _ _),
          Real.coe_toNNReal t ht_pos.le]
      have hreal_eq : Real.exp (-α * t) * ‖S.realOperator t f‖ =
          ∫ x, Real.exp (-α * t) * (shiftWeight (1 - ε) t.toNNReal x * ‖f (x + t)‖) ∂μPlus := by
        rw [hS_eq, L1.norm_eq_integral_norm, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hcoe_fn] with x hx
        rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (shiftWeight_nonneg _ _ _),
          Real.coe_toNNReal t ht_pos.le]
      rw [hreal_eq, ofReal_integral_eq_lintegral_ofReal hint_x
        (Eventually.of_forall fun x ↦ mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (shiftWeight_nonneg _ _ _) (norm_nonneg _)))]
      have hcongr_x : ∫⁻ x, ENNReal.ofReal
            (Real.exp (-α * t) * (shiftWeight (1 - ε) t.toNNReal x * ‖f (x + t)‖)) ∂μPlus =
          ∫⁻ x, F (t, x + t) ∂μPlus := by
        refine setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
        have hx0 : 0 ≤ x := mem_Ici.mp hx
        dsimp [F, k]
        rw [shiftWeight_of_nonneg hx0, Real.coe_toNNReal t ht_pos.le]
        have hcond : 0 < t ∧ t ≤ x + t := ⟨ht_pos, le_add_of_nonneg_left hx0⟩
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte, add_sub_cancel_right]
        congr 1; ring
      have htrans_emb := (measurePreserving_add_Ici t.toNNReal).lintegral_comp_emb
        (measurableEmbedding_addRight (t.toNNReal : ℝ)) (fun y ↦ F (t, y))
      rw [Real.coe_toNNReal t ht_pos.le] at htrans_emb
      have hset_eq : ∫⁻ y in Ici t, F (t, y) = ∫⁻ y in Ici (0 : ℝ), F (t, y) := by
        have hsub : Ici t ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr ht_pos.le
        have hzero : ∀ y ∈ Ici (0 : ℝ), y ∉ Ici t → F (t, y) = 0 := fun y _ hyt ↦ by
          have hnot : ¬ (0 < t ∧ t ≤ y) := fun h ↦ hyt h.2
          dsimp [F, k]; simp only [hnot, ↓reduceIte, zero_mul, ENNReal.ofReal_zero]
        have hcongr : ∫⁻ y in Ici (0 : ℝ), F (t, y) =
            ∫⁻ y in Ici (0 : ℝ), (Ici t).indicator (fun y ↦ F (t, y)) y := by
          refine setLIntegral_congr_fun measurableSet_Ici fun y hy ↦ ?_
          by_cases hyt : y ∈ Ici t
          · rw [indicator_of_mem hyt]
          · rw [indicator_of_notMem hyt, hzero y hy hyt]
        rw [hcongr, setLIntegral_indicator measurableSet_Ici, inter_eq_left.mpr hsub]
      rw [hcongr_x, htrans_emb]
      exact hset_eq
    have h_lint_le : ENNReal.ofReal
          (∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * ‖S.realOperator t f‖) ≤
        ENNReal.ofReal (((4 + 4 / ε) / α) * ‖f‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int
        (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
      calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-α * t) * ‖S.realOperator t f‖)
          = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ici (0 : ℝ), F (t, y) :=
            setLIntegral_congr_fun measurableSet_Ioi h_inner_eq
        _ = ∫⁻ z in Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ), F z ∂(volume.prod volume) :=
            (setLIntegral_prod F hF_meas.aemeasurable).symm
        _ = ∫⁻ y in Ici (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), F (t, y) :=
            setLIntegral_prod_symm F hF_meas.aemeasurable
        _ ≤ ∫⁻ y in Ici (0 : ℝ),
              ENNReal.ofReal ((4 + 4 / ε) / α) * ENNReal.ofReal ‖f y‖ := by
            refine setLIntegral_mono_ae
              ((ENNReal.measurable_ofReal.comp hf_norm_meas).const_mul _).aemeasurable
              (Eventually.of_forall fun y hy ↦ ?_)
            have hy0 : 0 ≤ y := mem_Ici.mp hy
            have hsplit_F : (fun t : ℝ ↦ F (t, y)) =
                fun t : ℝ ↦ ENNReal.ofReal (k t y) * ENNReal.ofReal ‖f y‖ := funext fun t ↦ by
              dsimp [F]; rw [ENNReal.ofReal_mul (hk_nn t y)]
            have hkm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (k t y)) :=
              ENNReal.measurable_ofReal.comp (hk_meas.comp (measurable_id'.prodMk measurable_const))
            rw [hsplit_F, lintegral_mul_const _ hkm]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            by_cases hy_eq0 : y = 0
            · subst hy_eq0
              have hk0 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (k t 0) = 0 := fun t ht ↦ by
                have hnot : ¬ (0 < t ∧ t ≤ (0 : ℝ)) := fun h ↦ not_le_of_gt h.1 h.2
                dsimp [k]; simp only [hnot, ↓reduceIte, ENNReal.ofReal_zero]
              rw [setLIntegral_congr_fun measurableSet_Ioi hk0, lintegral_zero]
              exact by positivity
            · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy_eq0)
              have hind_k : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (k t y) =
                  (Ioc 0 y).indicator
                    (fun t ↦ ENNReal.ofReal
                      (Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε))) t := by
                intro t ht
                by_cases hty : t ≤ y
                · have hmem : t ∈ Ioc 0 y := ⟨mem_Ioi.mp ht, hty⟩
                  rw [indicator_of_mem hmem]
                  dsimp [k]
                  have hcond : 0 < t ∧ t ≤ y := ⟨mem_Ioi.mp ht, hty⟩
                  simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
                · have hnot : t ∉ Ioc 0 y := fun h ↦ hty h.2
                  rw [indicator_of_notMem hnot]
                  dsimp [k]
                  have hnotk : ¬ (0 < t ∧ t ≤ y) := fun h ↦ hty h.2
                  simp only [hnotk, ↓reduceIte, ENNReal.ofReal_zero]
              rw [setLIntegral_congr_fun measurableSet_Ioi hind_k,
                setLIntegral_indicator measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
              have hint_kern : IntegrableOn
                  (fun t : ℝ ↦ Real.exp (-α * t) * ((y + 1) / (y - t + 1)) ^ (1 - ε))
                  (Ioc 0 y) := by
                refine IntegrableOn.mono_set ?_ Ioc_subset_Icc_self
                refine ContinuousOn.integrableOn_Icc (ContinuousOn.mul (by fun_prop) ?_)
                exact ContinuousOn.rpow_const
                  (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ by linarith [ht.2])
                  fun _ _ ↦ Or.inr (by linarith)
              rw [← ofReal_integral_eq_lintegral_ofReal hint_kern
                ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
                  mul_nonneg (Real.exp_pos _).le
                    (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith [ht.2])) _))]
              rw [integral_Ioc_eq_integral_Ioo]
              exact ENNReal.ofReal_le_ofReal (kernel_integral_bound hε0 hε1 hα y hy0)
        _ = ENNReal.ofReal ((4 + 4 / ε) / α) * ∫⁻ y in Ici (0 : ℝ), ENNReal.ofReal ‖f y‖ :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hf_norm_meas)
        _ = ENNReal.ofReal ((4 + 4 / ε) / α) * ENNReal.ofReal (∫ y, ‖f y‖ ∂μPlus) := by
            rw [ofReal_integral_eq_lintegral_ofReal (memLp_one_iff_integrable.mp (Lp.memLp f)).norm
              (Eventually.of_forall fun _ ↦ norm_nonneg _)]
        _ = ENNReal.ofReal (((4 + 4 / ε) / α) * ‖f‖) := by
            rw [← L1.norm_eq_integral_norm f,
              ← ENNReal.ofReal_mul (div_nonneg (by positivity) hα.le)]
    have h_real_le : ∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * ‖S.realOperator t f‖ ≤
        ((4 + 4 / ε) / α) * ‖f‖ :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg (by positivity) hα.le)
        (norm_nonneg f))).mp h_lint_le
    exact hnorm_le.trans h_real_le

/-- **Remark 4.3 (`main.tex:681-683`)**: For every $\varepsilon \in (0, 1)$, there exists a
complex-linear positive Kreiss-bounded $C_0$-semigroup $S$ on `L¹(ℝ₊)` (`Lp ℂ 1 (volume.restrict
(Ici 0))`) satisfying `‖S.realOperator t‖ = (t + 1) ^ (1 - ε)` for all $t \ge 0$. In particular,
$\|S(t)\| = O(t^{1-\varepsilon})$ and $\|S(t)\| \neq O(t^{1-\delta})$ for every $\delta >
\varepsilon$, showing sharpness of the growth rate on `(AL)`-spaces. -/
theorem exists_weighted_translation_kreiss_l1_growth {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (S : StronglyContinuousSemigroup (Lp ℂ 1 (volume.restrict (Ici (0 : ℝ)))))
      (hS : S.IsComplexLinear),
      IsLpPositiveSemigroup S ∧ IsKreissBounded S hS ∧
      (∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ = (t + 1) ^ (1 - ε)) ∧
      ((fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] fun t : ℝ ↦ t ^ (1 - ε)) ∧
      ∀ δ : ℝ, ε < δ →
        ¬ ((fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] fun t : ℝ ↦ t ^ (1 - δ)) := by
  have hγ0 : 0 ≤ 1 - ε := by linarith
  let S := weightedShiftSemigroup hγ0
  have hS : S.IsComplexLinear := weightedShiftSemigroup_isComplexLinear hγ0
  have hnorm_eq : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ = (t + 1) ^ (1 - ε) := fun t ht ↦ by
    rw [StronglyContinuousSemigroup.realOperator_def]
    change ‖(weightedShiftOp hγ0 t.toNNReal).restrictScalars ℝ‖ = _
    rw [ContinuousLinearMap.norm_restrictScalars, weightedShiftOp_norm_eq hγ0 t.toNNReal,
      Real.coe_toNNReal t ht]
  refine ⟨S, hS, weightedShiftSemigroup_isLpPositive hγ0,
    weightedShiftSemigroup_isKreissBounded hε0 hε1, hnorm_eq, ?_, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨(2 : ℝ) ^ (1 - ε),
      eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
    rw [hnorm_eq t (zero_le_one.trans ht), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    calc (t + 1) ^ (1 - ε) ≤ (2 * t) ^ (1 - ε) :=
          Real.rpow_le_rpow (by linarith) (by linarith) hγ0
      _ = (2 : ℝ) ^ (1 - ε) * t ^ (1 - ε) :=
          Real.mul_rpow (by norm_num) (by linarith)
  · intro δ hδ hO
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    let t : ℝ := max (max N 1) ((max C 0 + 1) ^ ((δ - ε)⁻¹) + 1)
    have ht1 : 1 ≤ t := (le_max_right N 1).trans (le_max_left _ _)
    have htN : N ≤ t := (le_max_left N 1).trans (le_max_left _ _)
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have ht_pow_gt : max C 0 + 1 < t ^ (δ - ε) := by
      have hbase_pos : 0 < max C 0 + 1 := by positivity
      have h_pow_lt : (max C 0 + 1) ^ ((δ - ε)⁻¹) < t :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      have h_rpow := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_pos.le _) h_pow_lt (sub_pos.mpr hδ)
      rwa [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ (sub_pos.mpr hδ).ne', Real.rpow_one]
        at h_rpow
    have hbound := hN t htN
    rw [hnorm_eq t ht_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)] at hbound
    have h_low : t ^ (1 - ε) ≤ (t + 1) ^ (1 - ε) :=
      Real.rpow_le_rpow ht_pos.le (by linarith) hγ0
    have h_chain : t ^ (1 - ε) ≤ max C 0 * t ^ (1 - δ) :=
      h_low.trans (hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
        (Real.rpow_nonneg ht_pos.le _)))
    have h_div : t ^ (δ - ε) ≤ max C 0 := by
      have hpos_rpow : 0 < t ^ (1 - δ) := Real.rpow_pos_of_pos ht_pos _
      calc t ^ (δ - ε) = t ^ ((1 - ε) - (1 - δ)) := by ring_nf
        _ = t ^ (1 - ε) / t ^ (1 - δ) := Real.rpow_sub ht_pos _ _
        _ ≤ max C 0 := (div_le_iff₀ hpos_rpow).mpr h_chain
    linarith

end WeightedShiftL1

end Papers.arxiv_2207_08443

end
