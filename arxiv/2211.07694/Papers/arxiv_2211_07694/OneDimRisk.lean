module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07694.OneDimAssets
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# One-Dimensional Spectral Risk Maximization: Section 4 (Theorem 22)

This module formalizes Theorem 22 (`\label{thm: optimizer is alpha risk}`) of Section 4 of
Ennaji–Mérigot–Nenna–Pass for one-dimensional asset marginals `μ` supported on `[a j, b j]` and
compatible coordinate-monotone payouts `f`, establishing optimality of the `s`-comonotone coupling
`sComonotoneCoupling S_pos μ`, the explicit quantile-integral risk formula eq. (10), the exact
decomposition of every optimal risk coupling into a `q₀`-mass low-quantile component and the
`(q₀, 1)`-comonotone coupling, global uniqueness when `spectralMeasure α {0} = 0`, active-tail-box
uniqueness away from boundary quantile atoms, and a genuine-carrier boundary-atom counterexample,
using standard Lean axioms.

## Main declarations

* `isMultiCoupling_map_augRealHomeomorph`, `tailMarginal_eq_map_finTail_augRealHomeomorph`,
  `isOptimalMultiPlan_map_augRealHomeomorph`, `multiOTSupValue_effectiveSurplus_eq`: bridge API
  between `augMarginals α μ` / `effectiveSurplus f` and `Fin.cons (spectralMeasure α) μ`.
* `isOptimalRiskCoupling_sComonotoneCoupling`, `spectralRiskMeasure_map_sComonotoneCoupling`,
  `maxSpectralRisk_eq_integral_comonotone`: Theorem 22 optimality and eq. (10) value formulas.
* `exists_low_add_comonotone_of_isOptimalRiskCoupling`,
  `exists_low_add_comonotone_of_isOptimalRiskCoupling_of_strict`,
  `eq_sComonotoneCoupling_of_isOptimalRiskCoupling`,
  `eq_sComonotoneCoupling_of_isOptimalRiskCoupling_of_strict`: decomposition and uniqueness of
  optimal risk couplings.
* `activeTailBox`, `restrict_activeTailBox_eq_of_isOptimalRiskCoupling`,
  `restrict_activeTailBox_eq_of_isOptimalRiskCoupling_of_strict`,
  `counterexample_boundary_atom_restrict_active`: active-tail-box uniqueness and boundary-atom
  counterexample.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace Papers.arxiv_2211_07694

open scoped FinCases

/-! ### 1. Bridge between `augMarginals α μ` and `Fin.cons (spectralMeasure α) μ` -/

private lemma measurable_augRealHomeomorph (d : ℕ) : Measurable (augRealHomeomorph d) :=
  (augRealHomeomorph d).continuous.measurable

private lemma measurable_augRealHomeomorph_symm (d : ℕ) : Measurable (augRealHomeomorph d).symm :=
  (augRealHomeomorph d).symm.continuous.measurable

/-- Pushing a coupling of `augMarginals α μ` forward along `augRealHomeomorph d` yields a coupling
of `Fin.cons (spectralMeasure α) μ` on `Fin (d + 1) → ℝ`, and conversely. -/
theorem isMultiCoupling_map_augRealHomeomorph {d : ℕ} {α : ℝ → ℝ} {μ : Fin d → Measure ℝ}
    {π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin d ↦ ℝ) i)} :
    TauCeti.Measure.IsMultiCoupling (π.map (augRealHomeomorph d))
        (Fin.cons (spectralMeasure α) μ) ↔
      TauCeti.Measure.IsMultiCoupling π (augMarginals α μ) := by
  have hm := measurable_augRealHomeomorph d
  have hc0 : (Function.eval 0 : (Fin (d + 1) → ℝ) → ℝ) ∘ augRealHomeomorph d =
      Function.eval 0 := funext fun x ↦ augRealHomeomorph_zero x
  have hcs (j : Fin d) : (Function.eval j.succ : (Fin (d + 1) → ℝ) → ℝ) ∘ augRealHomeomorph d =
      Function.eval j.succ := funext fun x ↦ augRealHomeomorph_succ x j
  constructor
  · intro h
    refine ⟨fun i ↦ Fin.cases ?_ ?_ i⟩
    · have h0 := h.marginal_eq 0
      rw [Measure.map_map (measurable_pi_apply 0) hm, hc0, Fin.cons_zero] at h0
      rwa [augMarginals_zero]
    · intro j
      have hj := h.marginal_eq j.succ
      rw [Measure.map_map (measurable_pi_apply j.succ) hm, hcs j, Fin.cons_succ] at hj
      rwa [augMarginals_succ]
  · intro h
    refine ⟨fun i ↦ Fin.cases ?_ ?_ i⟩
    · rw [Measure.map_map (measurable_pi_apply 0) hm, hc0, Fin.cons_zero]
      exact (h.marginal_eq 0).trans (augMarginals_zero α μ)
    · intro j
      rw [Measure.map_map (measurable_pi_apply j.succ) hm, hcs j, Fin.cons_succ]
      exact (h.marginal_eq j.succ).trans (augMarginals_succ α μ j)

/-- Pushing a coupling `π` on `∀ i, Fin.cases ℝ (fun _ ↦ ℝ) i` onto `tailMarginal π` coincides with
pushing `π.map (augRealHomeomorph d)` forward by `Fin.tail`. -/
theorem tailMarginal_eq_map_finTail_augRealHomeomorph {d : ℕ}
    (π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin d ↦ ℝ) i)) :
    (tailMarginal π : Measure (Fin d → ℝ)) = (π.map (augRealHomeomorph d)).map Fin.tail := by
  have htail_m : Measurable (Fin.tail : (Fin (d + 1) → ℝ) → Fin d → ℝ) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply j.succ
  rw [tailMarginal_def, Measure.map_map htail_m (measurable_augRealHomeomorph d)]
  congr 1; ext x j; exact (augRealHomeomorph_succ x j).symm

private lemma effectiveSurplus_eq_comp_augRealHomeomorph {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    effectiveSurplus (X := fun _ : Fin d ↦ ℝ) f =
      (fun y : Fin (d + 1) → ℝ ↦ y 0 * f (Fin.tail y)) ∘ augRealHomeomorph d := by
  ext x
  rw [effectiveSurplus_apply]
  change (show ℝ from x 0) * f (fun j ↦ x j.succ) =
    augRealHomeomorph d x 0 * f (Fin.tail (augRealHomeomorph d x))
  rw [augRealHomeomorph_zero]
  congr 2; ext j; exact (augRealHomeomorph_succ x j).symm

private lemma mul_finTail_eq_comp_augRealHomeomorph_symm {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    (fun y : Fin (d + 1) → ℝ ↦ y 0 * f (Fin.tail y)) =
      effectiveSurplus (X := fun _ : Fin d ↦ ℝ) f ∘ (augRealHomeomorph d).symm := by
  ext y
  change y 0 * f (Fin.tail y) = effectiveSurplus f ((augRealHomeomorph d).symm y)
  rw [effectiveSurplus_apply]
  change y 0 * f (Fin.tail y) =
    (show ℝ from (augRealHomeomorph d).symm y 0) *
      f (fun j : Fin d ↦ (show ℝ from (augRealHomeomorph d).symm y j.succ))
  have htail :
      (fun j : Fin d ↦ (show ℝ from (augRealHomeomorph d).symm y j.succ)) = Fin.tail y :=
    funext fun j ↦ augRealHomeomorph_symm_succ y j
  rw [augRealHomeomorph_symm_zero, htail]

private lemma integrable_mul_finTail_map_augRealHomeomorph_iff {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (η : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin d ↦ ℝ) i)) :
    Integrable (fun y : Fin (d + 1) → ℝ ↦ y 0 * f (Fin.tail y)) (η.map (augRealHomeomorph d)) ↔
      Integrable (effectiveSurplus f) η := by
  have hm := measurable_augRealHomeomorph d
  have hms := measurable_augRealHomeomorph_symm d
  constructor
  · intro h
    rw [effectiveSurplus_eq_comp_augRealHomeomorph]
    exact (integrable_map_measure h.aestronglyMeasurable hm.aemeasurable).mp h
  · intro h
    rw [mul_finTail_eq_comp_augRealHomeomorph_symm]
    have hmap_id : (η.map (augRealHomeomorph d)).map (augRealHomeomorph d).symm = η := by
      rw [Measure.map_map hms hm, (augRealHomeomorph d).symm_comp_self, Measure.map_id]
    have hasm : AEStronglyMeasurable (effectiveSurplus f ∘ (augRealHomeomorph d).symm)
        (η.map (augRealHomeomorph d)) :=
      (hmap_id.symm ▸ h.aestronglyMeasurable).comp_measurable hms
    refine (integrable_map_measure hasm hm.aemeasurable).mpr ?_
    rwa [show (effectiveSurplus f ∘ (augRealHomeomorph d).symm) ∘ augRealHomeomorph d =
      effectiveSurplus f from funext fun x ↦ congrArg (effectiveSurplus f)
        ((augRealHomeomorph d).symm_apply_apply x)]

private lemma integral_mul_finTail_map_augRealHomeomorph {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (η : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin d ↦ ℝ) i))
    (h : Integrable (fun y : Fin (d + 1) → ℝ ↦ y 0 * f (Fin.tail y))
      (η.map (augRealHomeomorph d))) :
    ∫ y, y 0 * f (Fin.tail y) ∂(η.map (augRealHomeomorph d)) =
      ∫ x, effectiveSurplus f x ∂η := by
  rw [integral_map (measurable_augRealHomeomorph d).aemeasurable h.aestronglyMeasurable,
    effectiveSurplus_eq_comp_augRealHomeomorph]
  rfl

/-- Optimality of an augmented plan `π` for `(augMarginals α μ, effectiveSurplus f)` is equivalent
to optimality of `π.map (augRealHomeomorph d)` for `Fin.cons (spectralMeasure α) μ` and
`y ↦ y 0 * f (Fin.tail y)`. -/
theorem isOptimalMultiPlan_map_augRealHomeomorph {d : ℕ} {α : ℝ → ℝ} {f : (Fin d → ℝ) → ℝ}
    {μ : Fin d → Measure ℝ}
    {π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin d ↦ ℝ) i)} :
    IsOptimalMultiPlan (Fin.cons (spectralMeasure α) μ) (fun y ↦ y 0 * f (Fin.tail y))
        (π.map (augRealHomeomorph d)) ↔
      IsOptimalMultiPlan (augMarginals α μ) (effectiveSurplus f) π := by
  have hm := measurable_augRealHomeomorph d
  have hms := measurable_augRealHomeomorph_symm d
  have hmap_inv (ρ : Measure (Fin (d + 1) → ℝ)) :
      (ρ.map (augRealHomeomorph d).symm).map (augRealHomeomorph d) = ρ := by
    rw [Measure.map_map hm hms, (augRealHomeomorph d).self_comp_symm, Measure.map_id]
  rw [isOptimalMultiPlan_iff, isOptimalMultiPlan_iff, isMultiCoupling_map_augRealHomeomorph,
    integrable_mul_finTail_map_augRealHomeomorph_iff f π]
  refine ⟨fun ⟨hπ, hs, hmax⟩ ↦ ⟨hπ, hs, fun π' hπ' hs' ↦ ?_⟩,
    fun ⟨hπ, hs, hmax⟩ ↦ ⟨hπ, hs, fun ρ hρ hρ_s ↦ ?_⟩⟩
  · have hs'_m := (integrable_mul_finTail_map_augRealHomeomorph_iff f π').mpr hs'
    have hs_m := (integrable_mul_finTail_map_augRealHomeomorph_iff f π).mpr hs
    rw [← integral_mul_finTail_map_augRealHomeomorph f π' hs'_m,
      ← integral_mul_finTail_map_augRealHomeomorph f π hs_m]
    exact hmax _ (isMultiCoupling_map_augRealHomeomorph.mpr hπ') hs'_m
  · let π' := ρ.map (augRealHomeomorph d).symm
    have hρ_eq : π'.map (augRealHomeomorph d) = ρ := hmap_inv ρ
    have hπ' : TauCeti.Measure.IsMultiCoupling π' (augMarginals α μ) :=
      isMultiCoupling_map_augRealHomeomorph.mp (hρ_eq.symm ▸ hρ)
    have hs'_m : Integrable (fun y ↦ y 0 * f (Fin.tail y)) (π'.map (augRealHomeomorph d)) :=
      hρ_eq.symm ▸ hρ_s
    have hs' := (integrable_mul_finTail_map_augRealHomeomorph_iff f π').mp hs'_m
    have hs_m := (integrable_mul_finTail_map_augRealHomeomorph_iff f π).mpr hs
    rw [← hρ_eq, integral_mul_finTail_map_augRealHomeomorph f π' hs'_m,
      integral_mul_finTail_map_augRealHomeomorph f π hs_m]
    exact hmax π' hπ' hs'

/-- Equality of supremal multi-marginal transport values across `augRealHomeomorph d`. -/
theorem multiOTSupValue_effectiveSurplus_eq {d : ℕ} (α : ℝ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (μ : Fin d → Measure ℝ) :
    multiOTSupValue (augMarginals α μ) (effectiveSurplus f) =
      multiOTSupValue (Fin.cons (spectralMeasure α) μ)
        (fun y : Fin (d + 1) → ℝ ↦ y 0 * f (Fin.tail y)) := by
  have hm := measurable_augRealHomeomorph d
  have hms := measurable_augRealHomeomorph_symm d
  rw [multiOTSupValue_apply, multiOTSupValue_apply]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨π, ⟨hπ, hs⟩, rfl⟩
    have hs_m := (integrable_mul_finTail_map_augRealHomeomorph_iff f π).mpr hs
    exact ⟨π.map (augRealHomeomorph d), ⟨isMultiCoupling_map_augRealHomeomorph.mpr hπ, hs_m⟩,
      integral_mul_finTail_map_augRealHomeomorph f π hs_m⟩
  · rintro ⟨ρ, ⟨hρ, hs⟩, rfl⟩
    let π := ρ.map (augRealHomeomorph d).symm
    have hρ_eq : π.map (augRealHomeomorph d) = ρ := by
      rw [Measure.map_map hm hms, (augRealHomeomorph d).self_comp_symm, Measure.map_id]
    have hs_m : Integrable (fun y ↦ y 0 * f (Fin.tail y)) (π.map (augRealHomeomorph d)) :=
      hρ_eq.symm ▸ hs
    refine ⟨π, ⟨isMultiCoupling_map_augRealHomeomorph.mp (hρ_eq.symm ▸ hρ),
      (integrable_mul_finTail_map_augRealHomeomorph_iff f π).mp hs_m⟩, ?_⟩
    rw [← hρ_eq, integral_mul_finTail_map_augRealHomeomorph f π hs_m]

/-! ### 2. Theorem 22(a): Optimality of `sComonotoneCoupling` and value formulas -/

private lemma integrable_of_isC2OnBox_coupling {d : ℕ} [NeZero d] {a b : Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ} (hc2 : IsC2OnBox a b f) (hf_meas : Measurable f)
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1)
    {γ : Measure (Fin d → ℝ)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    Integrable f γ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  have hcomp : IsCompact (box a b) := box_def a b ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : ContinuousOn f (box a b) :=
    fun y hy ↦ ((isC2OnBox_iff.mp hc2) y hy).continuousAt.continuousWithinAt
  have hon : IntegrableOn f (box a b) γ := hcont.integrableOn_compact hcomp
  have hae : ∀ᵐ y ∂γ, y ∈ box a b := by
    rw [ae_iff]
    have hsub : (box a b)ᶜ ⊆ ⋃ j : Fin d, Function.eval j ⁻¹' (Set.Icc (a j) (b j))ᶜ :=
      fun y hy ↦ by
        rw [Set.mem_compl_iff, mem_box_iff, not_forall] at hy; exact Set.mem_iUnion.mpr hy
    have hz (j : Fin d) : γ (Function.eval j ⁻¹' (Set.Icc (a j) (b j))ᶜ) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply j) measurableSet_Icc.compl, hγ.marginal_eq j,
        prob_compl_eq_zero_iff measurableSet_Icc]
      exact hsupp j
    exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans
      ((measure_iUnion_fintype_le γ _).trans (by simp only [hz, Finset.sum_const_zero, le_refl])))
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at hon
  exact ⟨hf_meas.aestronglyMeasurable, hon.hasFiniteIntegral⟩

private lemma map_finTail_sComonotoneCoupling_augPosSet {d : ℕ} (α : ℝ → ℝ)
    (S_pos : Set (Fin d)) (μ : Fin d → Measure ℝ) :
    (sComonotoneCoupling (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ)).map Fin.tail =
      sComonotoneCoupling S_pos μ := by
  have htail_m : Measurable (Fin.tail : (Fin (d + 1) → ℝ) → Fin d → ℝ) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply j.succ
  have hG_m : Measurable (fun m i ↦ comonotoneCoord (augPosSet S_pos)
      (Fin.cons (spectralMeasure α) μ) i m) :=
    Measurable.of_eval fun i ↦ measurable_comonotoneCoord _ _ i
  rw [sComonotoneCoupling_def, sComonotoneCoupling_def, Measure.map_map htail_m hG_m]
  congr 1; ext m j
  change comonotoneCoord (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ) j.succ m =
    comonotoneCoord S_pos μ j m
  by_cases hj : j ∈ S_pos
  · rw [comonotoneCoord_of_mem (succ_mem_augPosSet_iff.mpr hj), comonotoneCoord_of_mem hj]; rfl
  · rw [comonotoneCoord_of_notMem (mt succ_mem_augPosSet_iff.mp hj),
      comonotoneCoord_of_notMem hj]; rfl

/-- **Theorem 22(a) (optimality of `sComonotoneCoupling S_pos μ`)**: for `d ≥ 1`, any bounded
spectral function `α`, any measurable `S_pos`-compatible and `S_pos`-monotone payout `f` on
`box a b`, and one-dimensional probability marginals `μ j` supported on `[a j, b j]`, the
`s`-comonotone coupling `sComonotoneCoupling S_pos μ` maximizes `spectralRiskMeasure α (γ.map f)`
over all couplings `γ` of `μ`. -/
theorem isOptimalRiskCoupling_sComonotoneCoupling {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {S_pos : Set (Fin d)}
    {f : (Fin d → ℝ) → ℝ} (hf_comp : IsCompatibleWrt a b S_pos f)
    (hf_mono : IsCoordMonotoneWrt a b S_pos f) (hf_meas : Measurable f)
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    IsOptimalRiskCoupling α f μ (sComonotoneCoupling S_pos μ) := by
  let π_real := sComonotoneCoupling (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ)
  let π := π_real.map (augRealHomeomorph d).symm
  have hmap_π : π.map (augRealHomeomorph d) = π_real := by
    rw [Measure.map_map (measurable_augRealHomeomorph d) (measurable_augRealHomeomorph_symm d),
      (augRealHomeomorph d).self_comp_symm, Measure.map_id]
  have hopt_real : IsOptimalMultiPlan (Fin.cons (spectralMeasure α) μ)
      (fun y ↦ y 0 * f (Fin.tail y)) (π.map (augRealHomeomorph d)) := by
    rw [hmap_π]
    exact isOptimalMultiPlan_sComonotoneCoupling_effectiveSurplus hα hf_comp hf_mono hsupp
  have hopt_aug : IsOptimalMultiPlan (augMarginals α μ) (effectiveSurplus f) π :=
    isOptimalMultiPlan_map_augRealHomeomorph.mp hopt_real
  have hint_all : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable f γ' := fun _ hγ' ↦
    integrable_of_isC2OnBox_coupling (isCompatibleWrt_iff.mp hf_comp).1 hf_meas hsupp hγ'
  have hopt_tail := (isOptimalMultiPlan_iff_isOptimalRiskCoupling_and_monotone hα hf_meas
    hint_all).mp hopt_aug |>.2.1
  have htail_eq : (tailMarginal π : Measure (Fin d → ℝ)) = sComonotoneCoupling S_pos μ := by
    rw [tailMarginal_eq_map_finTail_augRealHomeomorph, hmap_π,
      map_finTail_sComonotoneCoupling_augPosSet]
  rwa [htail_eq] at hopt_tail

/-- **Theorem 22(a) (maximal spectral risk value formula, eq. (10))**: under the hypotheses of
Theorem 22(a), `maxSpectralRisk α f μ` equals
`∫ m in Set.Ioo 0 1, α m * f (fun j ↦ comonotoneCoord S_pos μ j m)`. -/
theorem maxSpectralRisk_eq_integral_comonotone {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {S_pos : Set (Fin d)}
    {f : (Fin d → ℝ) → ℝ} (hf_comp : IsCompatibleWrt a b S_pos f)
    (hf_mono : IsCoordMonotoneWrt a b S_pos f) (hf_meas : Measurable f)
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    maxSpectralRisk α f μ =
      ∫ m in Set.Ioo (0 : ℝ) 1, α m * f (fun j ↦ comonotoneCoord S_pos μ j m) := by
  have hint_all : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable f γ' := fun _ hγ' ↦
    integrable_of_isC2OnBox_coupling (isCompatibleWrt_iff.mp hf_comp).1 hf_meas hsupp hγ'
  rw [← multiOTSupValue_eq_maxSpectralRisk hα hf_meas hint_all,
    multiOTSupValue_effectiveSurplus_eq,
    multiOTSupValue_effectiveSurplus_eq_integral hα hf_comp hf_mono hsupp]

/-- **Theorem 22(a) (spectral risk of `sComonotoneCoupling S_pos μ`, eq. (10))**: under the
hypotheses of Theorem 22(a), `spectralRiskMeasure α ((sComonotoneCoupling S_pos μ).map f)` equals
`∫ m in Set.Ioo 0 1, α m * f (fun j ↦ comonotoneCoord S_pos μ j m)`. -/
theorem spectralRiskMeasure_map_sComonotoneCoupling {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {S_pos : Set (Fin d)}
    {f : (Fin d → ℝ) → ℝ} (hf_comp : IsCompatibleWrt a b S_pos f)
    (hf_mono : IsCoordMonotoneWrt a b S_pos f) (hf_meas : Measurable f)
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) :
    ProbabilityTheory.spectralRiskMeasure α ((sComonotoneCoupling S_pos μ).map f) =
      ∫ m in Set.Ioo (0 : ℝ) 1, α m * f (fun j ↦ comonotoneCoord S_pos μ j m) := by
  obtain ⟨hcouple, hint, hmax⟩ := isOptimalRiskCoupling_iff.mp
    (isOptimalRiskCoupling_sComonotoneCoupling hα hf_comp hf_mono hf_meas hsupp)
  have hsup : maxSpectralRisk α f μ =
      ProbabilityTheory.spectralRiskMeasure α ((sComonotoneCoupling S_pos μ).map f) := by
    rw [maxSpectralRisk_apply]
    exact IsGreatest.csSup_eq ⟨⟨_, ⟨hcouple, hint⟩, rfl⟩,
      fun _ ⟨γ', ⟨hγ', hf'⟩, heq⟩ ↦ heq ▸ hmax γ' hγ' hf'⟩
  rw [← hsup, maxSpectralRisk_eq_integral_comonotone hα hf_comp hf_mono hf_meas hsupp]

/-! ### 3. Theorem 22(b): Decomposition and uniqueness of optimal risk couplings -/

private lemma isCoordMonotoneWrt_of_strict {d : ℕ} {a b : Fin d → ℝ} {S_pos : Set (Fin d)}
    {f : (Fin d → ℝ) → ℝ} (hf : IsCoordStrictMonoWrt a b S_pos f) :
    IsCoordMonotoneWrt a b S_pos f := by
  rw [isCoordMonotoneWrt_iff]
  intro j
  refine ⟨fun hj x hx y hy hother hle ↦ ?_, fun hnj x hx y hy hother hle ↦ ?_⟩
  · rcases eq_or_lt_of_le hle with heq | hlt
    · rw [show x = y from funext fun k ↦ if hk : k = j then hk ▸ heq else hother k hk]
    · exact ((isCoordStrictMonoWrt_iff.mp hf j).1 hj x hx y hy hother hlt).le
  · rcases eq_or_lt_of_le hle with heq | hlt
    · rw [show x = y from funext fun k ↦ if hk : k = j then hk ▸ heq else hother k hk]
    · exact ((isCoordStrictMonoWrt_iff.mp hf j).2 hnj x hx y hy hother hlt).le

private lemma spectralMeasure_Iio_zero {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α) :
    spectralMeasure α (Set.Iio (0 : ℝ)) = 0 := by
  have h0 : 0 ≤ α 0 := (isBoundedSpectralFunction_iff.mp hα).1 0 ⟨le_rfl, zero_le_one⟩
  have hae : ∀ᵐ x ∂(spectralMeasure α), x ∈ Set.Icc (α 0) (α 1) := by
    rw [spectralMeasure_def]
    exact (ae_map_iff hα.aemeasurable_restrict_Ioo measurableSet_Icc).mpr
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ hm ↦
        hα.mem_Icc_of_mem_Icc (Set.Ioo_subset_Icc_self hm))
  have hsub : Set.Iio (0 : ℝ) ⊆ (Set.Icc (α 0) (α 1))ᶜ :=
    fun _ hx hmem ↦ by linarith [Set.mem_Iio.mp hx, hmem.1]
  exact measure_mono_null hsub (ae_iff.mp hae)

private lemma spectralMeasure_Iic_zero_eq_singleton {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) :
    spectralMeasure α (Set.Iic (0 : ℝ)) = spectralMeasure α {0} := by
  rw [show Set.Iic (0 : ℝ) = Set.Iio (0 : ℝ) ∪ {0} by ext x; simp [le_iff_lt_or_eq],
    measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl 0)) (measurableSet_singleton 0),
    spectralMeasure_Iio_zero hα, zero_add]

private lemma cdf_spectralMeasure_zero {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α) :
    cdf (spectralMeasure α) 0 = (spectralMeasure α {0}).toReal := by
  rw [cdf_eq_real, measureReal_def, spectralMeasure_Iic_zero_eq_singleton hα]

private lemma restrict_Ioi_sComonotoneCoupling_map_finTail {d : ℕ} {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) (S_pos : Set (Fin d)) (μ : Fin d → Measure ℝ) :
    (((sComonotoneCoupling (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ)).restrict
        {x : Fin (d + 1) → ℝ | 0 < x 0}).map Fin.tail) =
      (volume.restrict (Set.Ioo (spectralMeasure α {0}).toReal 1)).map
        (fun m j ↦ comonotoneCoord S_pos μ j m) := by
  let q₀ := (spectralMeasure α {0}).toReal
  let μ_aug : Fin (d + 1) → Measure ℝ := Fin.cons (spectralMeasure α) μ
  let G_aug : ℝ → Fin (d + 1) → ℝ := fun m i ↦ comonotoneCoord (augPosSet S_pos) μ_aug i m
  let G_tail : ℝ → Fin d → ℝ := fun m j ↦ comonotoneCoord S_pos μ j m
  have hG_aug_m : Measurable G_aug :=
    Measurable.of_eval fun i ↦ measurable_comonotoneCoord (augPosSet S_pos) μ_aug i
  have hG_tail_m : Measurable G_tail :=
    Measurable.of_eval fun j ↦ measurable_comonotoneCoord S_pos μ j
  have htail_m : Measurable (Fin.tail : (Fin (d + 1) → ℝ) → Fin d → ℝ) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply j.succ
  have hA_m : MeasurableSet {x : Fin (d + 1) → ℝ | 0 < x 0} :=
    (isOpen_lt continuous_const (continuous_apply 0)).measurableSet
  have hcomp : (Fin.tail : (Fin (d + 1) → ℝ) → Fin d → ℝ) ∘ G_aug = G_tail := by
    ext m j
    change comonotoneCoord (augPosSet S_pos) μ_aug j.succ m = comonotoneCoord S_pos μ j m
    by_cases hj : j ∈ S_pos
    · rw [comonotoneCoord_of_mem (succ_mem_augPosSet_iff.mpr hj), comonotoneCoord_of_mem hj]; rfl
    · rw [comonotoneCoord_of_notMem (mt succ_mem_augPosSet_iff.mp hj),
        comonotoneCoord_of_notMem hj]; rfl
  ext E hE
  rw [Measure.map_apply htail_m hE, Measure.restrict_apply (hE.preimage htail_m),
    sComonotoneCoupling_def,
    Measure.map_apply hG_aug_m ((hE.preimage htail_m).inter hA_m),
    Measure.restrict_apply (((hE.preimage htail_m).inter hA_m).preimage hG_aug_m),
    Measure.map_apply hG_tail_m hE,
    Measure.restrict_apply (hE.preimage hG_tail_m)]
  congr 1; ext m
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioo]
  have htail_eq : Fin.tail (G_aug m) = G_tail m := congrFun hcomp m
  have h0_eq : G_aug m 0 = (spectralMeasure α).quantile m := by
    dsimp [G_aug, μ_aug]
    rw [comonotoneCoord_of_mem (zero_mem_augPosSet S_pos), Fin.cons_zero]
  rw [htail_eq, h0_eq]
  constructor
  · rintro ⟨⟨hmE, hq_pos⟩, hm0, hm1⟩
    refine ⟨hmE, ?_, hm1⟩
    rw [Measure.lt_quantile_iff (spectralMeasure α) hm0 hm1, cdf_spectralMeasure_zero hα] at hq_pos
    exact hq_pos
  · rintro ⟨hmE, hq_lt, hm1⟩
    have hq₀_nn : 0 ≤ q₀ := ENNReal.toReal_nonneg
    have hm0 : 0 < m := hq₀_nn.trans_lt hq_lt
    refine ⟨⟨hmE, ?_⟩, hm0, hm1⟩
    rw [Measure.lt_quantile_iff (spectralMeasure α) hm0 hm1, cdf_spectralMeasure_zero hα]
    exact hq_lt

private lemma volume_Ioo_split_map_comonotoneCoord {d : ℕ} (S_pos : Set (Fin d))
    (μ : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {q₀ : ℝ}
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (j : Fin d) :
    (volume.restrict (Set.Ioo 0 q₀)).map (comonotoneCoord S_pos μ j) +
        (volume.restrict (Set.Ioo q₀ 1)).map (comonotoneCoord S_pos μ j) = μ j := by
  have hm : Measurable (comonotoneCoord S_pos μ j) := measurable_comonotoneCoord S_pos μ j
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) q₀) (Set.Ioo q₀ 1) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2.not_gt hx2.1
  have hunion : (volume : Measure ℝ).restrict (Set.Ioo 0 q₀ ∪ Set.Ioo q₀ 1) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    rcases eq_or_lt_of_le hq₀.1 with rfl | hpos
    · simp
    · rcases eq_or_lt_of_le hq₀.2 with rfl | hlt1
      · simp
      · have hdiff : Set.Ioo (0 : ℝ) 1 \ {q₀} = Set.Ioo 0 q₀ ∪ Set.Ioo q₀ 1 := by
          ext t; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_union]
          exact ⟨fun ⟨⟨ht0, ht1⟩, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨ht0, h⟩)
              (fun h ↦ ⟨h, ht1⟩),
            fun h ↦ h.elim (fun ⟨ht0, htq⟩ ↦ ⟨⟨ht0, htq.trans hlt1⟩, htq.ne⟩)
              (fun ⟨htq, ht1⟩ ↦ ⟨⟨hpos.trans htq, ht1⟩, htq.ne'⟩)⟩
        rw [← hdiff]
        ext E hE
        rw [Measure.restrict_apply hE, Measure.restrict_apply hE, ← Set.inter_sdiff_assoc,
          measure_sdiff_null (measure_singleton q₀)]
  have hsum : (volume : Measure ℝ).restrict (Set.Ioo 0 q₀) + volume.restrict (Set.Ioo q₀ 1) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    rw [← Measure.restrict_union hdisj measurableSet_Ioo, hunion]
  have hmap_add : ((volume : Measure ℝ).restrict (Set.Ioo 0 q₀) +
        volume.restrict (Set.Ioo q₀ 1)).map (comonotoneCoord S_pos μ j) =
      (volume.restrict (Set.Ioo 0 q₀)).map (comonotoneCoord S_pos μ j) +
        (volume.restrict (Set.Ioo q₀ 1)).map (comonotoneCoord S_pos μ j) := by
    ext E hE
    simp [Measure.map_apply hm hE]
  rw [← hmap_add, hsum]
  have hc := (isMultiCoupling_sComonotoneCoupling S_pos μ).marginal_eq j
  have hG_m : Measurable (fun m i ↦ comonotoneCoord S_pos μ i m) :=
    Measurable.of_eval fun i ↦ measurable_comonotoneCoord S_pos μ i
  rw [sComonotoneCoupling_def, Measure.map_map (measurable_pi_apply j) hG_m] at hc
  exact hc

private lemma exists_low_add_comonotone_of_restrict_Ioi_eq {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {S_pos : Set (Fin d)}
    {f : (Fin d → ℝ) → ℝ} (hf_c2 : IsC2OnBox a b f) (hf_meas : Measurable f)
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) {γ : Measure (Fin d → ℝ)}
    (hopt : IsOptimalRiskCoupling α f μ γ)
    (huniq : ∀ π_r : Measure (Fin (d + 1) → ℝ),
      IsOptimalMultiPlan (Fin.cons (spectralMeasure α) μ) (fun x ↦ x 0 * f (Fin.tail x)) π_r →
      π_r.restrict {x | 0 < x 0} =
        (sComonotoneCoupling (augPosSet S_pos) (Fin.cons (spectralMeasure α) μ)).restrict
          {x | 0 < x 0}) :
    ∃ γ_low : Measure (Fin d → ℝ),
      γ = γ_low + (volume.restrict (Set.Ioo (spectralMeasure α {0}).toReal 1)).map
        (fun m j ↦ comonotoneCoord S_pos μ j m) ∧
      γ_low Set.univ = ENNReal.ofReal (spectralMeasure α {0}).toReal ∧
      ∀ j : Fin d, γ_low.map (Function.eval j) =
        (volume.restrict (Set.Ioo 0 (spectralMeasure α {0}).toReal)).map
          (comonotoneCoord S_pos μ j) := by
  let q₀ : ℝ := (spectralMeasure α {0}).toReal
  have hγ_couple := (isOptimalRiskCoupling_iff.mp hopt).1
  obtain ⟨π, hπ_couple, htail_eq, _, hmono2D⟩ :=
    exists_isMultiCoupling_tailMarginal_eq_isMonotoneSupport2D α hf_meas hγ_couple
  have hint_all : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable f γ' :=
    fun _ hγ' ↦ integrable_of_isC2OnBox_coupling hf_c2 hf_meas hsupp hγ'
  have hopt_π : IsOptimalMultiPlan (augMarginals α μ) (effectiveSurplus f) π :=
    (isOptimalMultiPlan_iff_isOptimalRiskCoupling_and_monotone hα hf_meas hint_all).mpr
      ⟨hπ_couple, htail_eq.symm ▸ hopt, hmono2D⟩
  let π_r := π.map (augRealHomeomorph d)
  have hopt_r : IsOptimalMultiPlan (Fin.cons (spectralMeasure α) μ)
      (fun x ↦ x 0 * f (Fin.tail x)) π_r :=
    isOptimalMultiPlan_map_augRealHomeomorph.mpr hopt_π
  have hcouple_r := (isOptimalMultiPlan_iff.mp hopt_r).1
  have htail_m : Measurable (Fin.tail : (Fin (d + 1) → ℝ) → Fin d → ℝ) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply j.succ
  let L : Set (Fin (d + 1) → ℝ) := {x | x 0 ≤ 0}
  let A : Set (Fin (d + 1) → ℝ) := {x | 0 < x 0}
  have hA_m : MeasurableSet A := (isOpen_lt continuous_const (continuous_apply 0)).measurableSet
  have hdisj : Disjoint L A := Set.disjoint_left.mpr fun _ h1 h2 ↦
    (Set.mem_ofPred.mp h2).not_ge (Set.mem_ofPred.mp h1)
  have hunion : L ∪ A = Set.univ := Set.ext fun x ↦ by simp [L, A, le_or_gt]
  have hπ_split : π_r = π_r.restrict L + π_r.restrict A := by
    rw [← Measure.restrict_union hdisj hA_m, hunion, Measure.restrict_univ]
  let γ_low : Measure (Fin d → ℝ) := (π_r.restrict L).map Fin.tail
  let γ_high : Measure (Fin d → ℝ) :=
    (volume.restrict (Set.Ioo q₀ 1)).map (fun m j ↦ comonotoneCoord S_pos μ j m)
  have hhigh_eq : (π_r.restrict A).map Fin.tail = γ_high := by
    rw [huniq π_r hopt_r]
    exact restrict_Ioi_sComonotoneCoupling_map_finTail hα S_pos μ
  have hγ_eq : γ = γ_low + γ_high := by
    rw [← htail_eq, tailMarginal_eq_map_finTail_augRealHomeomorph]
    change π_r.map Fin.tail = γ_low + γ_high
    rw [hπ_split, Measure.map_add _ _ htail_m, hhigh_eq]
  have hq₀_mem : q₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using prob_le_one (μ := spectralMeasure α) (s := {0}))⟩
  have hlow_univ : γ_low Set.univ = ENNReal.ofReal q₀ := by
    dsimp [γ_low, q₀]
    rw [Measure.map_apply htail_m MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, show L = Function.eval 0 ⁻¹' Set.Iic 0 from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic,
      hcouple_r.marginal_eq 0, Fin.cons_zero, spectralMeasure_Iic_zero_eq_singleton hα,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ⟨γ_low, hγ_eq, hlow_univ, fun j ↦ ?_⟩
  have heval_m : Measurable (Function.eval j : (Fin d → ℝ) → ℝ) := measurable_pi_apply j
  have hsum_j : γ_low.map (Function.eval j) + γ_high.map (Function.eval j) =
      (volume.restrict (Set.Ioo 0 q₀)).map (comonotoneCoord S_pos μ j) +
        γ_high.map (Function.eval j) := by
    have h1 : γ_low.map (Function.eval j) + γ_high.map (Function.eval j) = μ j := by
      rw [← Measure.map_add _ _ heval_m, ← hγ_eq, hγ_couple.marginal_eq j]
    have h2 : γ_high.map (Function.eval j) =
        (volume.restrict (Set.Ioo q₀ 1)).map (comonotoneCoord S_pos μ j) := by
      dsimp [γ_high]
      rw [Measure.map_map heval_m
        (Measurable.of_eval fun k ↦ measurable_comonotoneCoord S_pos μ k)]
      rfl
    rw [h1, h2, volume_Ioo_split_map_comonotoneCoord S_pos μ hq₀_mem j]
  have _ : IsFiniteMeasure (γ_high.map (Function.eval j)) := by
    dsimp [γ_high]
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioo q₀ 1)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    have _ : IsFiniteMeasure
        ((volume.restrict (Set.Ioo q₀ 1)).map (fun m k ↦ comonotoneCoord S_pos μ k m)) :=
      Measure.isFiniteMeasure_map _ _
    exact Measure.isFiniteMeasure_map _ _
  exact (Measure.add_left_inj (γ_high.map (Function.eval j)) _ _).mp hsum_j

/-- **Theorem 22(b) (low-quantile + comonotone decomposition of optimal risk couplings)**: for
`d ≥ 1`, any bounded spectral function `α` with no positive atoms in `spectralMeasure α`, any
measurable `S_pos`-compatible and strictly `S_pos`-monotone payout `f` on `box a b`, and marginals
`μ j` supported on `[a j, b j]`, let `q₀ = (spectralMeasure α {0}).toReal`. Every optimal risk
coupling `γ` decomposes as `γ = γ_low + (volume.restrict (Set.Ioo q₀ 1)).map G`, where `γ_low` has
total mass `q₀` and `j`-th marginal
`(volume.restrict (Set.Ioo 0 q₀)).map (comonotoneCoord S_pos μ j)`. -/
theorem exists_low_add_comonotone_of_isOptimalRiskCoupling {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) (hno_atom : ∀ c > 0, spectralMeasure α {c} = 0)
    {a b : Fin d → ℝ} {S_pos : Set (Fin d)} {f : (Fin d → ℝ) → ℝ}
    (hf_comp : IsCompatibleWrt a b S_pos f) (hf_smono : IsCoordStrictMonoWrt a b S_pos f)
    (hf_meas : Measurable f) {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) {γ : Measure (Fin d → ℝ)}
    (hopt : IsOptimalRiskCoupling α f μ γ) :
    let q₀ : ℝ := (spectralMeasure α {0}).toReal
    ∃ γ_low : Measure (Fin d → ℝ),
      γ = γ_low + (volume.restrict (Set.Ioo q₀ 1)).map (fun m j ↦ comonotoneCoord S_pos μ j m) ∧
      γ_low Set.univ = ENNReal.ofReal q₀ ∧
      ∀ j : Fin d,
        γ_low.map (Function.eval j) =
          (volume.restrict (Set.Ioo 0 q₀)).map (comonotoneCoord S_pos μ j) :=
  exists_low_add_comonotone_of_restrict_Ioi_eq hα (isCompatibleWrt_iff.mp hf_comp).1 hf_meas hsupp
    hopt fun _ hopt_r ↦
      restrict_Ioi_eq_of_isOptimalMultiPlan_effectiveSurplus hα hno_atom hf_comp hf_smono hsupp
        hopt_r

/-- **Unconditional decomposition of optimal risk couplings under strict compatibility**: when `f`
is *strictly* `S_pos`-compatible and strictly `S_pos`-monotone on `box a b`, the decomposition of
`exists_low_add_comonotone_of_isOptimalRiskCoupling` holds for every bounded spectral function `α`
without assuming `spectralMeasure α` has no positive atoms. -/
theorem exists_low_add_comonotone_of_isOptimalRiskCoupling_of_strict {d : ℕ} [NeZero d]
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α) {a b : Fin d → ℝ} {S_pos : Set (Fin d)}
    {f : (Fin d → ℝ) → ℝ} (hf_scomp : IsStrictlyCompatibleWrt a b S_pos f)
    (hf_smono : IsCoordStrictMonoWrt a b S_pos f) (hf_meas : Measurable f)
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) {γ : Measure (Fin d → ℝ)}
    (hopt : IsOptimalRiskCoupling α f μ γ) :
    let q₀ : ℝ := (spectralMeasure α {0}).toReal
    ∃ γ_low : Measure (Fin d → ℝ),
      γ = γ_low + (volume.restrict (Set.Ioo q₀ 1)).map (fun m j ↦ comonotoneCoord S_pos μ j m) ∧
      γ_low Set.univ = ENNReal.ofReal q₀ ∧
      ∀ j : Fin d,
        γ_low.map (Function.eval j) =
          (volume.restrict (Set.Ioo 0 q₀)).map (comonotoneCoord S_pos μ j) :=
  exists_low_add_comonotone_of_restrict_Ioi_eq hα (isStrictlyCompatibleWrt_iff.mp hf_scomp).1
    hf_meas hsupp hopt fun _ hopt_r ↦
      restrict_Ioi_eq_of_isOptimalMultiPlan_effectiveSurplus_of_strict hα hf_scomp hf_smono hsupp
        hopt_r

/-- **Theorem 22(b) (global uniqueness when `spectralMeasure α {0} = 0`)**: under the hypotheses of
`exists_low_add_comonotone_of_isOptimalRiskCoupling`, if `spectralMeasure α {0} = 0`, then
`sComonotoneCoupling S_pos μ` is the unique optimal risk coupling. -/
theorem eq_sComonotoneCoupling_of_isOptimalRiskCoupling {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) (hno_atom : ∀ c > 0, spectralMeasure α {c} = 0)
    (hzero_atom : spectralMeasure α {0} = 0)
    {a b : Fin d → ℝ} {S_pos : Set (Fin d)} {f : (Fin d → ℝ) → ℝ}
    (hf_comp : IsCompatibleWrt a b S_pos f) (hf_smono : IsCoordStrictMonoWrt a b S_pos f)
    (hf_meas : Measurable f) {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) {γ : Measure (Fin d → ℝ)}
    (hopt : IsOptimalRiskCoupling α f μ γ) :
    γ = sComonotoneCoupling S_pos μ := by
  obtain ⟨γ_low, hγ_eq, hlow_univ, _⟩ :=
    exists_low_add_comonotone_of_isOptimalRiskCoupling hα hno_atom hf_comp hf_smono hf_meas hsupp
      hopt
  have hq0 : (spectralMeasure α {0}).toReal = 0 := by simp [hzero_atom]
  rw [hq0, ENNReal.ofReal_zero, Measure.measure_univ_eq_zero] at hlow_univ
  rw [hγ_eq, hlow_univ, zero_add, hq0, ← sComonotoneCoupling_def]

/-- **Global uniqueness under strict compatibility when `spectralMeasure α {0} = 0`**: companion to
`eq_sComonotoneCoupling_of_isOptimalRiskCoupling` without the no-positive-atom hypothesis. -/
theorem eq_sComonotoneCoupling_of_isOptimalRiskCoupling_of_strict {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) (hzero_atom : spectralMeasure α {0} = 0)
    {a b : Fin d → ℝ} {S_pos : Set (Fin d)} {f : (Fin d → ℝ) → ℝ}
    (hf_scomp : IsStrictlyCompatibleWrt a b S_pos f) (hf_smono : IsCoordStrictMonoWrt a b S_pos f)
    (hf_meas : Measurable f) {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) {γ : Measure (Fin d → ℝ)}
    (hopt : IsOptimalRiskCoupling α f μ γ) :
    γ = sComonotoneCoupling S_pos μ := by
  obtain ⟨γ_low, hγ_eq, hlow_univ, _⟩ :=
    exists_low_add_comonotone_of_isOptimalRiskCoupling_of_strict hα hf_scomp hf_smono hf_meas hsupp
      hopt
  have hq0 : (spectralMeasure α {0}).toReal = 0 := by simp [hzero_atom]
  rw [hq0, ENNReal.ofReal_zero, Measure.measure_univ_eq_zero] at hlow_univ
  rw [hγ_eq, hlow_univ, zero_add, hq0, ← sComonotoneCoupling_def]

/-! ### 4. Active tail box and uniqueness away from boundary quantile atoms -/

/-- The active tail product box of Theorem 22 corresponding to quantile levels above `q₀`:
* for `q₀ ≤ 0`, the full support box `∏ j, [a j, b j]`;
* for `0 < q₀ < 1`, `∏ j, [G_j(q₀), b j]` (`j ∈ S_pos`) and `[a j, G_j(q₀)]` (`j ∉ S_pos`);
* for `1 ≤ q₀`, the empty set `∅`.
Separating the boundary cases `q₀ ≤ 0` and `1 ≤ q₀` avoids totalized boundary values of
`Measure.quantile` outside `(0, 1)`. -/
def activeTailBox {d : ℕ} (S_pos : Set (Fin d)) (μ : Fin d → Measure ℝ)
    (a b : Fin d → ℝ) (q₀ : ℝ) : Set (Fin d → ℝ) := by
  classical exact
    if q₀ ≤ 0 then box a b
    else if q₀ < 1 then
      Set.univ.pi fun j ↦
        if j ∈ S_pos then Set.Icc ((μ j).quantile q₀) (b j)
        else Set.Icc (a j) ((μ j).quantile (1 - q₀))
    else ∅

/-- Definitional equality for `activeTailBox`. -/
theorem activeTailBox_def {d : ℕ} (S_pos : Set (Fin d)) (μ : Fin d → Measure ℝ)
    (a b : Fin d → ℝ) (q₀ : ℝ) :
    activeTailBox S_pos μ a b q₀ = by
      classical exact
        if q₀ ≤ 0 then box a b
        else if q₀ < 1 then
          Set.univ.pi fun j ↦
            if j ∈ S_pos then Set.Icc ((μ j).quantile q₀) (b j)
            else Set.Icc (a j) ((μ j).quantile (1 - q₀))
        else ∅ := by
  classical simp [activeTailBox]

/-- Membership characterization for `activeTailBox`. -/
@[simp] theorem mem_activeTailBox_iff {d : ℕ} {S_pos : Set (Fin d)} {μ : Fin d → Measure ℝ}
    {a b : Fin d → ℝ} {q₀ : ℝ} {y : Fin d → ℝ} :
    y ∈ activeTailBox S_pos μ a b q₀ ↔
      (q₀ ≤ 0 ∧ y ∈ box a b) ∨
      (0 < q₀ ∧ q₀ < 1 ∧ ∀ j : Fin d,
        (j ∈ S_pos → (μ j).quantile q₀ ≤ y j ∧ y j ≤ b j) ∧
        (j ∉ S_pos → a j ≤ y j ∧ y j ≤ (μ j).quantile (1 - q₀))) := by
  classical
  rw [activeTailBox_def]
  by_cases hq0 : q₀ ≤ 0
  · simp [hq0, not_lt.mpr hq0]
  · have hpos : 0 < q₀ := lt_of_not_ge hq0
    by_cases hq1 : q₀ < 1
    · simp only [hq0, ↓reduceIte, hq1, hpos, false_and, true_and, false_or, Set.mem_univ_pi]
      refine forall_congr' fun j ↦ ?_
      by_cases hj : j ∈ S_pos <;> simp [hj]
    · simp [hq0, hq1]

private lemma measurableSet_activeTailBox {d : ℕ} (S_pos : Set (Fin d)) (μ : Fin d → Measure ℝ)
    (a b : Fin d → ℝ) (q₀ : ℝ) : MeasurableSet (activeTailBox S_pos μ a b q₀) := by
  classical
  rw [activeTailBox_def]
  split_ifs with h0 h1
  · rw [box_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  · refine MeasurableSet.univ_pi fun j ↦ ?_
    split_ifs <;> exact measurableSet_Icc
  · exact MeasurableSet.empty

private lemma low_region_activeTailBox_eq_zero {d : ℕ} [NeZero d] {S_pos : Set (Fin d)}
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)] {a b : Fin d → ℝ} {q₀ : ℝ}
    (hq0 : 0 < q₀) (hq1 : q₀ < 1)
    (hno_bdry : ∀ j : Fin d, μ j {comonotoneCoord S_pos μ j q₀} = 0)
    {γ_low : Measure (Fin d → ℝ)}
    (hlow_marg : ∀ j : Fin d,
      γ_low.map (Function.eval j) =
        (volume.restrict (Set.Ioo 0 q₀)).map (comonotoneCoord S_pos μ j)) :
    γ_low.restrict (activeTailBox S_pos μ a b q₀) = 0 := by
  rw [Measure.restrict_eq_zero]
  let j₀ : Fin d := 0
  have hj₀_atom := hno_bdry j₀
  by_cases hj₀ : j₀ ∈ S_pos
  · rw [comonotoneCoord_of_mem hj₀] at hj₀_atom
    let E : Set ℝ := Set.Ici ((μ j₀).quantile q₀)
    have hsub : activeTailBox S_pos μ a b q₀ ⊆ Function.eval j₀ ⁻¹' E := fun y hy ↦ by
      rcases mem_activeTailBox_iff.mp hy with ⟨hle, _⟩ | ⟨_, _, hall⟩
      · linarith
      · exact ((hall j₀).1 hj₀).1
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply (measurable_pi_apply j₀) measurableSet_Ici, hlow_marg j₀,
      Measure.map_apply (measurable_comonotoneCoord S_pos μ j₀) measurableSet_Ici,
      Measure.restrict_apply (measurableSet_Ici.preimage (measurable_comonotoneCoord S_pos μ j₀))]
    have hcdf_eq : cdf (μ j₀) ((μ j₀).quantile q₀) = q₀ :=
      Measure.cdf_quantile' (μ j₀) hq0 hq1 hj₀_atom
    have hpre_sub : comonotoneCoord S_pos μ j₀ ⁻¹' E ∩ Set.Ioo 0 q₀ ⊆
        {m ∈ Set.Ioo 0 q₀ | (μ j₀).quantile m = (μ j₀).quantile q₀} := by
      intro m ⟨hmE, hm0, hmq⟩
      rw [Set.mem_preimage, comonotoneCoord_of_mem hj₀, Set.mem_Ici] at hmE
      exact ⟨⟨hm0, hmq⟩, le_antisymm
        ((μ j₀).monotoneOn_quantile ⟨hm0, hmq.trans hq1⟩ ⟨hq0, hq1⟩ hmq.le) hmE⟩
    have hempty : {m ∈ Set.Ioo 0 q₀ | (μ j₀).quantile m = (μ j₀).quantile q₀} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hm0, hmq⟩ heq
      have hjump : ∀ y < (μ j₀).quantile q₀, cdf (μ j₀) y ≤ m := fun y hy ↦ by
        rw [← heq] at hy
        exact ((Measure.lt_quantile_iff (μ j₀) hm0 (hmq.trans hq1)).mp hy).le
      have hleft : (μ j₀).real (Set.Iio ((μ j₀).quantile q₀)) ≤ m :=
        (Measure.measureReal_Iio_le_iff_forall_cdf_le (μ j₀)).mpr hjump
      have hcdf_le : cdf (μ j₀) ((μ j₀).quantile q₀) ≤ m := by
        rwa [cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic' hj₀_atom)]
      linarith
    exact measure_mono_null hpre_sub (by rw [hempty, measure_empty])
  · rw [comonotoneCoord_of_notMem hj₀] at hj₀_atom
    let E : Set ℝ := Set.Iic ((μ j₀).quantile (1 - q₀))
    have hsub : activeTailBox S_pos μ a b q₀ ⊆ Function.eval j₀ ⁻¹' E := fun y hy ↦ by
      rcases mem_activeTailBox_iff.mp hy with ⟨hle, _⟩ | ⟨_, _, hall⟩
      · linarith
      · exact ((hall j₀).2 hj₀).2
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply (measurable_pi_apply j₀) measurableSet_Iic, hlow_marg j₀,
      Measure.map_apply (measurable_comonotoneCoord S_pos μ j₀) measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage (measurable_comonotoneCoord S_pos μ j₀))]
    have h1q0 : 0 < 1 - q₀ := sub_pos.mpr hq1
    have h1q1 : 1 - q₀ < 1 := sub_lt_self 1 hq0
    have hpre_empty : comonotoneCoord S_pos μ j₀ ⁻¹' E ∩ Set.Ioo 0 q₀ = ∅ := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_preimage, comonotoneCoord_of_notMem hj₀, E,
        Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
      intro hle hm0 hmq
      have hm1_0 : 0 < 1 - m := by linarith
      have hm1_1 : 1 - m < 1 := by linarith
      have hcdf_eq : cdf (μ j₀) ((μ j₀).quantile (1 - q₀)) = 1 - q₀ :=
        Measure.cdf_quantile' (μ j₀) h1q0 h1q1 hj₀_atom
      have hle_cdf := (Measure.quantile_le_iff (μ j₀) hm1_0 hm1_1).mp hle
      linarith
    rw [hpre_empty, measure_empty]

private lemma high_region_mem_activeTailBox_ae {d : ℕ} {S_pos : Set (Fin d)}
    {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)] {a b : Fin d → ℝ}
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1) {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) :
    ∀ᵐ y ∂((volume.restrict (Set.Ioo q₀ 1)).map (fun m j ↦ comonotoneCoord S_pos μ j m)),
      y ∈ activeTailBox S_pos μ a b q₀ := by
  have hG_m : Measurable (fun m j ↦ comonotoneCoord S_pos μ j m) :=
    Measurable.of_eval fun j ↦ measurable_comonotoneCoord S_pos μ j
  refine (ae_map_iff hG_m.aemeasurable (measurableSet_activeTailBox S_pos μ a b q₀)).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
  have hm0 : 0 < m := hq0.trans hm.1
  have hm1 : m < 1 := hm.2
  change (fun j ↦ comonotoneCoord S_pos μ j m) ∈ activeTailBox S_pos μ a b q₀
  rw [mem_activeTailBox_iff]
  refine Or.inr ⟨hq0, hq1, fun j ↦ ?_⟩
  have hae_j : ∀ᵐ x ∂(μ j), x ∈ Set.Icc (a j) (b j) :=
    ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr (hsupp j))
  refine ⟨fun hj ↦ ?_, fun hnj ↦ ?_⟩
  · rw [comonotoneCoord_of_mem hj]
    exact ⟨(μ j).monotoneOn_quantile ⟨hq0, hq1⟩ ⟨hm0, hm1⟩ hm.1.le,
      (Set.ordConnected_Icc.quantile_mem hae_j hm0 hm1).2⟩
  · rw [comonotoneCoord_of_notMem hnj]
    exact ⟨(Set.ordConnected_Icc.quantile_mem hae_j (sub_pos.mpr hm1) (sub_lt_self 1 hm0)).1,
      (μ j).monotoneOn_quantile ⟨sub_pos.mpr hm1, sub_lt_self 1 hm0⟩
        ⟨sub_pos.mpr hq1, sub_lt_self 1 hq0⟩ (by linarith [hm.1])⟩

private lemma restrict_activeTailBox_eq_of_decomp {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    {a b : Fin d → ℝ} {S_pos : Set (Fin d)} {μ : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1)
    (hno_bdry : ∀ j : Fin d,
      0 < (spectralMeasure α {0}).toReal → (spectralMeasure α {0}).toReal < 1 →
      μ j {comonotoneCoord S_pos μ j (spectralMeasure α {0}).toReal} = 0)
    {γ : Measure (Fin d → ℝ)}
    (hdecomp : ∀ η : Measure (Fin d → ℝ), η = γ ∨ η = sComonotoneCoupling S_pos μ →
      ∃ η_low : Measure (Fin d → ℝ),
        η = η_low + (volume.restrict (Set.Ioo (spectralMeasure α {0}).toReal 1)).map
          (fun m j ↦ comonotoneCoord S_pos μ j m) ∧
        η_low Set.univ = ENNReal.ofReal (spectralMeasure α {0}).toReal ∧
        ∀ j : Fin d, η_low.map (Function.eval j) =
          (volume.restrict (Set.Ioo 0 (spectralMeasure α {0}).toReal)).map
            (comonotoneCoord S_pos μ j)) :
    γ.restrict (activeTailBox S_pos μ a b (spectralMeasure α {0}).toReal) =
      (sComonotoneCoupling S_pos μ).restrict
        (activeTailBox S_pos μ a b (spectralMeasure α {0}).toReal) := by
  set q₀ := (spectralMeasure α {0}).toReal
  have hq₀_nn : 0 ≤ q₀ := ENNReal.toReal_nonneg
  have hq₀_le1 : q₀ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using prob_le_one (μ := spectralMeasure α) (s := {0}))
  rcases eq_or_lt_of_le hq₀_nn with h0 | hpos
  · obtain ⟨γ_low, hγ_eq, hlow_u, _⟩ := hdecomp γ (Or.inl rfl)
    rw [← h0, ENNReal.ofReal_zero, Measure.measure_univ_eq_zero] at hlow_u
    have hγ_com : γ = sComonotoneCoupling S_pos μ := by
      rw [hγ_eq, hlow_u, zero_add, ← h0, ← sComonotoneCoupling_def]
    rw [hγ_com]
  · rcases eq_or_lt_of_le hq₀_le1 with h1 | hlt1
    · have hempty : activeTailBox S_pos μ a b q₀ = ∅ := by
        rw [activeTailBox_def]; simp [not_le.mpr hpos, not_lt.mpr h1.ge]
      rw [hempty, Measure.restrict_empty, Measure.restrict_empty]
    · have heval_η : ∀ η : Measure (Fin d → ℝ), η = γ ∨ η = sComonotoneCoupling S_pos μ →
          η.restrict (activeTailBox S_pos μ a b q₀) =
            (volume.restrict (Set.Ioo q₀ 1)).map (fun m j ↦ comonotoneCoord S_pos μ j m) := by
        intro η hη
        obtain ⟨η_low, hη_eq, _, hη_marg⟩ := hdecomp η hη
        rw [hη_eq, Measure.restrict_add,
          low_region_activeTailBox_eq_zero hpos hlt1 (fun j ↦ hno_bdry j hpos hlt1) hη_marg,
          zero_add,
          Measure.restrict_eq_self_of_ae_mem (high_region_mem_activeTailBox_ae hsupp hpos hlt1)]
      rw [heval_η γ (Or.inl rfl), heval_η (sComonotoneCoupling S_pos μ) (Or.inr rfl)]

/-- **Theorem 22(b) (active-tail-box uniqueness away from boundary quantile atoms)**: under the
hypotheses of `exists_low_add_comonotone_of_isOptimalRiskCoupling`, if `μ j` has no atom at the
boundary quantile `comonotoneCoord S_pos μ j q₀` when `0 < q₀ < 1` (where
`q₀ = (spectralMeasure α {0}).toReal`), then every optimal risk coupling `γ` coincides with
`sComonotoneCoupling S_pos μ` on `activeTailBox S_pos μ a b q₀`. -/
theorem restrict_activeTailBox_eq_of_isOptimalRiskCoupling {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) (hno_atom : ∀ c > 0, spectralMeasure α {c} = 0)
    {a b : Fin d → ℝ} {S_pos : Set (Fin d)} {f : (Fin d → ℝ) → ℝ}
    (hf_comp : IsCompatibleWrt a b S_pos f) (hf_smono : IsCoordStrictMonoWrt a b S_pos f)
    (hf_meas : Measurable f) {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1)
    (hno_bdry : ∀ j : Fin d,
      0 < (spectralMeasure α {0}).toReal → (spectralMeasure α {0}).toReal < 1 →
      μ j {comonotoneCoord S_pos μ j (spectralMeasure α {0}).toReal} = 0)
    {γ : Measure (Fin d → ℝ)} (hopt : IsOptimalRiskCoupling α f μ γ) :
    γ.restrict (activeTailBox S_pos μ a b (spectralMeasure α {0}).toReal) =
      (sComonotoneCoupling S_pos μ).restrict
        (activeTailBox S_pos μ a b (spectralMeasure α {0}).toReal) := by
  have hopt_com := isOptimalRiskCoupling_sComonotoneCoupling hα hf_comp
    (isCoordMonotoneWrt_of_strict hf_smono) hf_meas hsupp
  refine restrict_activeTailBox_eq_of_decomp hsupp hno_bdry fun η hη ↦ ?_
  rcases hη with rfl | rfl
  · exact exists_low_add_comonotone_of_isOptimalRiskCoupling hα hno_atom hf_comp hf_smono hf_meas
      hsupp hopt
  · exact exists_low_add_comonotone_of_isOptimalRiskCoupling hα hno_atom hf_comp hf_smono hf_meas
      hsupp hopt_com

/-- **Unconditional active-tail-box uniqueness under strict compatibility**: companion to
`restrict_activeTailBox_eq_of_isOptimalRiskCoupling` when `f` is strictly `S_pos`-compatible,
without assuming `spectralMeasure α` has no positive atoms. -/
theorem restrict_activeTailBox_eq_of_isOptimalRiskCoupling_of_strict {d : ℕ} [NeZero d]
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {a b : Fin d → ℝ} {S_pos : Set (Fin d)} {f : (Fin d → ℝ) → ℝ}
    (hf_scomp : IsStrictlyCompatibleWrt a b S_pos f) (hf_smono : IsCoordStrictMonoWrt a b S_pos f)
    (hf_meas : Measurable f) {μ : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1)
    (hno_bdry : ∀ j : Fin d,
      0 < (spectralMeasure α {0}).toReal → (spectralMeasure α {0}).toReal < 1 →
      μ j {comonotoneCoord S_pos μ j (spectralMeasure α {0}).toReal} = 0)
    {γ : Measure (Fin d → ℝ)} (hopt : IsOptimalRiskCoupling α f μ γ) :
    γ.restrict (activeTailBox S_pos μ a b (spectralMeasure α {0}).toReal) =
      (sComonotoneCoupling S_pos μ).restrict
        (activeTailBox S_pos μ a b (spectralMeasure α {0}).toReal) := by
  have hf_comp : IsCompatibleWrt a b S_pos f := isCompatibleWrt_iff.mpr
    ⟨(isStrictlyCompatibleWrt_iff.mp hf_scomp).1, fun i j hij x hx ↦
      ⟨fun h ↦ ((isStrictlyCompatibleWrt_iff.mp hf_scomp).2 i j hij x hx).1 h |>.le,
       fun h ↦ ((isStrictlyCompatibleWrt_iff.mp hf_scomp).2 i j hij x hx).2 h |>.le⟩⟩
  have hopt_com := isOptimalRiskCoupling_sComonotoneCoupling hα hf_comp
    (isCoordMonotoneWrt_of_strict hf_smono) hf_meas hsupp
  refine restrict_activeTailBox_eq_of_decomp hsupp hno_bdry fun η hη ↦ ?_
  rcases hη with rfl | rfl
  · exact exists_low_add_comonotone_of_isOptimalRiskCoupling_of_strict hα hf_scomp hf_smono
      hf_meas hsupp hopt
  · exact exists_low_add_comonotone_of_isOptimalRiskCoupling_of_strict hα hf_scomp hf_smono
      hf_meas hsupp hopt_com

/-! ### 5. Counterexample: Boundary quantile atom splits mass across `activeTailBox` -/

/-- **Counterexample when `μ j` has an atom at the boundary quantile `G_j(q₀)`**: for `d = 2`,
`α m = max (8 * m - 4) 0` (normalized bounded spectrum with `spectralMeasure α {0} = 1 / 2` and no
positive atoms), `f y = y 0 + y 1`, and Bernoulli marginals `μ j = (1/4) δ_0 + (3/4) δ_1` on
`[0, 1]`, the boundary quantile is `G_j(1/2) = 1` and `activeTailBox = {(1, 1)}`. Rearranging the
`q₀ = 1/2` low-quantile coupling antitoniely produces an optimal risk coupling `γ'` whose
restriction to `activeTailBox` assigns mass `1/2` rather than `3/4` under `sComonotoneCoupling`. -/
theorem counterexample_boundary_atom_restrict_active :
    let α : ℝ → ℝ := fun m ↦ max (8 * m - 4) 0
    let a : Fin 2 → ℝ := fun _ ↦ 0
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let f : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 + y 1
    let μ : Fin 2 → Measure ℝ := fun _ ↦
      ENNReal.ofReal (1 / 4) • Measure.dirac 0 + ENNReal.ofReal (3 / 4) • Measure.dirac 1
    let p01 : Fin 2 → ℝ := ![0, 1]
    let p10 : Fin 2 → ℝ := ![1, 0]
    let p11 : Fin 2 → ℝ := ![1, 1]
    let γ' : Measure (Fin 2 → ℝ) :=
      ENNReal.ofReal (1 / 4) • Measure.dirac p01 +
        ENNReal.ofReal (1 / 4) • Measure.dirac p10 +
        ENNReal.ofReal (1 / 2) • Measure.dirac p11
    let q₀ : ℝ := (spectralMeasure α {0}).toReal
    IsNormalizedBoundedSpectrum α ∧
      (∀ c > 0, spectralMeasure α {c} = 0) ∧
      q₀ = 1 / 2 ∧
      IsCompatibleWrt a b Set.univ f ∧
      IsCoordStrictMonoWrt a b Set.univ f ∧
      (∀ j, IsProbabilityMeasure (μ j)) ∧
      (∀ j, μ j (Set.Icc (a j) (b j)) = 1) ∧
      IsOptimalRiskCoupling α f μ (sComonotoneCoupling Set.univ μ) ∧
      IsOptimalRiskCoupling α f μ γ' ∧
      γ'.restrict (activeTailBox Set.univ μ a b q₀) ≠
        (sComonotoneCoupling Set.univ μ).restrict (activeTailBox Set.univ μ a b q₀) := by
  intro α a b f μ p01 p10 p11 γ' q₀
  have hα_meas : Measurable α := ((measurable_const.mul measurable_id).sub measurable_const).max
    measurable_const
  have hα_bdd : IsBoundedSpectralFunction α := isBoundedSpectralFunction_iff.mpr
    ⟨fun _ _ ↦ le_max_right _ _, fun x _ y _ hxy ↦ max_le_max_right 0 (by linarith)⟩
  have hα_int : ∫ m in Set.Ioo (0 : ℝ) 1, α m = 1 := by
    have hsplit : ∫ m in Set.Ioo (0 : ℝ) 1, α m =
        (∫ m in (0 : ℝ)..(1 / 2 : ℝ), α m) + ∫ m in (1 / 2 : ℝ)..(1 : ℝ), α m := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← intervalIntegral.integral_add_adjacent_intervals
          (Continuous.intervalIntegrable (by continuity) _ _)
          (Continuous.intervalIntegrable (by continuity) _ _)]
    have h1 : ∫ m in (0 : ℝ)..(1 / 2 : ℝ), α m = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun m hm ↦ ?_
      dsimp [α]; exact max_eq_right (by linarith [hm.2])
    have h2 : ∫ m in (1 / 2 : ℝ)..(1 : ℝ), α m = 1 := by
      have heq : Set.EqOn α (fun m ↦ 8 * m - 4) (Set.uIcc (1 / 2 : ℝ) 1) := fun m hm ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hm
        dsimp [α]; exact max_eq_left (by linarith [hm.1])
      rw [intervalIntegral.integral_congr heq]
      have hderiv : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2 - 4 * t) (8 * x - 4) x := fun x _ ↦
        (((hasDerivAt_pow 2 x).const_mul 4).fun_sub ((hasDerivAt_id x).const_mul 4)).congr_deriv
          (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by continuity) _ _)]
      norm_num
    rw [hsplit, h1, h2, zero_add]
  have hα_norm : IsNormalizedBoundedSpectrum α :=
    isNormalizedBoundedSpectrum_iff.mpr ⟨hα_bdd, hα_int⟩
  have hno_atom : ∀ c > 0, spectralMeasure α {c} = 0 := fun c hc ↦ by
    rw [spectralMeasure_apply_of_measurable hα_meas (measurableSet_singleton c),
      Measure.restrict_apply ((measurableSet_singleton c).preimage hα_meas)]
    have hsub : α ⁻¹' {c} ∩ Set.Ioo (0 : ℝ) 1 ⊆ {(c + 4) / 8} := fun m ⟨hmc, _⟩ ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hmc
      have hmax : max (8 * m - 4) 0 = c := hmc
      have hlin : 8 * m - 4 = c := by
        rcases le_total 0 (8 * m - 4) with hnn | hnp
        · rwa [max_eq_left hnn] at hmax
        · rw [max_eq_right hnp] at hmax; linarith
      rw [Set.mem_singleton_iff]; linarith
    exact measure_mono_null hsub (measure_singleton _)
  have hspec0 : spectralMeasure α {0} = ENNReal.ofReal (1 / 2) := by
    rw [spectralMeasure_apply_of_measurable hα_meas (measurableSet_singleton 0),
      Measure.restrict_apply ((measurableSet_singleton 0).preimage hα_meas)]
    have hpre : α ⁻¹' {0} ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 (1 / 2) := by
      ext m; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo,
        Set.mem_Ioc, α]
      exact ⟨fun ⟨hm0, h0, _⟩ ↦ ⟨h0, by
          have hle : 8 * m - 4 ≤ max (8 * m - 4) 0 := le_max_left _ _
          linarith⟩,
        fun ⟨h0, hhalf⟩ ↦ ⟨max_eq_right (by linarith), h0, by linarith⟩⟩
    rw [hpre, Real.volume_Ioc, sub_zero]
  have hq₀_eq : q₀ = 1 / 2 := by
    dsimp [q₀]; rw [hspec0, ENNReal.toReal_ofReal (by norm_num)]
  have hf_c2 : ContDiff ℝ 2 f :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).add (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)
  have hf_meas : Measurable f := hf_c2.continuous.measurable
  have hf_sm : IsSupermodularOn a b f := isSupermodularOn_iff.mpr
    ⟨isC2OnBox_iff.mpr fun _ _ ↦ hf_c2.contDiffAt, fun i j _ x _ ↦ by
      let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0 +
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1
      have hpd : partialDeriv j f = Function.const _ (L (Pi.single j 1)) := funext fun y ↦ by
        rw [partialDeriv_apply]; exact congrArg (· (Pi.single j 1)) (L.hasFDerivAt (x := y)).fderiv
      rw [mixedPartial_apply, hpd, fderiv_const]; simp⟩
  have hf_comp : IsCompatibleWrt a b Set.univ f := hf_sm.isCompatibleWrt_univ
  have hf_smono : IsCoordStrictMonoWrt a b Set.univ f := isCoordStrictMonoWrt_iff.mpr fun i ↦
    ⟨fun _ x _ y _ hother hlt ↦ by
      fin_cases i
      · have := hother 1 (by decide); change x 0 < y 0 at hlt; dsimp [f]; linarith
      · have := hother 0 (by decide); change x 1 < y 1 at hlt; dsimp [f]; linarith,
    fun hni ↦ absurd (Set.mem_univ i) hni⟩
  have h14_34 : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (3 / 4) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  have h14_14 : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  have h14_12 : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) = ENNReal.ofReal (3 / 4) := by
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have h12_12 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hprob_μ : ∀ j, IsProbabilityMeasure (μ j) := fun _ ↦ ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact h14_34⟩
  have hsupp : ∀ j, μ j (Set.Icc (a j) (b j)) = 1 := fun _ ↦ by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    simp only [μ, a, b, add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem h0, Set.indicator_of_mem h1, Pi.one_apply, smul_eq_mul, mul_one]
    exact h14_34
  have hopt_com := @isOptimalRiskCoupling_sComonotoneCoupling 2 _ α hα_bdd a b Set.univ f
    hf_comp (isCoordMonotoneWrt_of_strict hf_smono) hf_meas μ hprob_μ hsupp
  have hcdf_μ (j : Fin 2) (x : ℝ) :
      cdf (μ j) x = if x < 0 then 0 else if x < 1 then 1 / 4 else 1 := by
    have _ := hprob_μ j
    rw [cdf_eq_real, measureReal_def]
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
    by_cases hx0 : x < 0
    · have hn0 : (0 : ℝ) ∉ Set.Iic x := not_le.mpr hx0
      have hn1 : (1 : ℝ) ∉ Set.Iic x := not_le.mpr (by linarith)
      simp [hx0, hn0, hn1]
    · by_cases hx1 : x < 1
      · have hy0 : (0 : ℝ) ∈ Set.Iic x := le_of_not_gt hx0
        have hn1 : (1 : ℝ) ∉ Set.Iic x := not_le.mpr hx1
        simp only [hx0, ↓reduceIte, hx1, Set.indicator_of_mem hy0, Set.indicator_of_notMem hn1,
          Pi.one_apply, mul_one, mul_zero, add_zero]
        exact ENNReal.toReal_ofReal (by norm_num)
      · have hy0 : (0 : ℝ) ∈ Set.Iic x := le_of_not_gt hx0
        have hy1 : (1 : ℝ) ∈ Set.Iic x := le_of_not_gt hx1
        simp only [hx0, ↓reduceIte, hx1, Set.indicator_of_mem hy0, Set.indicator_of_mem hy1,
          Pi.one_apply, mul_one, h14_34, ENNReal.toReal_one]
  have hquant_μ (j : Fin 2) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      (μ j).quantile t = if t ≤ 1 / 4 then 0 else 1 := by
    have _ := hprob_μ j
    split_ifs with hle
    · refine le_antisymm ((Measure.quantile_le_iff (μ j) ht.1 ht.2).mpr ?_)
        (le_of_not_gt fun hlt ↦ ?_)
      · rw [hcdf_μ j 0]; norm_num; exact hle
      · obtain ⟨y, hyq, hy0⟩ := exists_between hlt
        have hle_cdf := (Measure.quantile_le_iff (μ j) ht.1 ht.2).mp hyq.le
        rw [hcdf_μ j y, ite_eq_left hy0] at hle_cdf
        linarith [ht.1]
    · push Not at hle
      refine le_antisymm ((Measure.quantile_le_iff (μ j) ht.1 ht.2).mpr ?_)
        (le_of_not_gt fun hlt ↦ ?_)
      · rw [hcdf_μ j 1]; norm_num; exact ht.2.le
      · obtain ⟨y, hyq, hy1⟩ := exists_between hlt
        have hle_cdf := (Measure.quantile_le_iff (μ j) ht.1 ht.2).mp hyq.le
        rw [hcdf_μ j y] at hle_cdf
        split_ifs at hle_cdf <;> linarith [ht.1]
  have hcouple_γ' : TauCeti.Measure.IsMultiCoupling γ' μ := ⟨fun j ↦ by
    have hj_m : Measurable (Function.eval j : (Fin 2 → ℝ) → ℝ) := measurable_pi_apply j
    dsimp [γ', μ]
    rw [Measure.map_add _ _ hj_m, Measure.map_add _ _ hj_m,
      Measure.map_smul _ hj_m.aemeasurable, Measure.map_smul _ hj_m.aemeasurable,
      Measure.map_smul _ hj_m.aemeasurable,
      Measure.map_dirac' hj_m p01, Measure.map_dirac' hj_m p10, Measure.map_dirac' hj_m p11]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [show Function.eval (0 : Fin 2) p01 = (0 : ℝ) from rfl,
        show Function.eval (0 : Fin 2) p10 = (1 : ℝ) from rfl,
        show Function.eval (0 : Fin 2) p11 = (1 : ℝ) from rfl,
        add_assoc, ← add_smul, h14_12]
    · have hj1 : j = 1 := Fin.ext (by omega)
      subst hj1
      rw [show Function.eval (1 : Fin 2) p01 = (1 : ℝ) from rfl,
        show Function.eval (1 : Fin 2) p10 = (0 : ℝ) from rfl,
        show Function.eval (1 : Fin 2) p11 = (1 : ℝ) from rfl,
        add_right_comm, ← add_smul, h14_12, add_comm]⟩
  have hint_γ' : Integrable f γ' :=
    @integrable_of_isC2OnBox_coupling 2 _ a b f (isCompatibleWrt_iff.mp hf_comp).1 hf_meas μ
      hprob_μ hsupp γ' hcouple_γ'
  have hcdf_map_γ' : ∀ x : ℝ,
      cdf (γ'.map f) x = if x < 1 then 0 else if x < 2 then 1 / 2 else 1 := fun x ↦ by
    have _ : IsProbabilityMeasure γ' := @TauCeti.Measure.IsMultiCoupling.isProbabilityMeasure
      _ _ _ _ _ hcouple_γ' 0 (hprob_μ 0)
    have _ : IsProbabilityMeasure (γ'.map f) := ⟨by
      rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hf_meas measurableSet_Iic]
    have hp01_m : p01 ∈ f ⁻¹' Set.Iic x ↔ 1 ≤ x := by simp [f, p01]
    have hp10_m : p10 ∈ f ⁻¹' Set.Iic x ↔ 1 ≤ x := by simp [f, p10]
    have hp11_m : p11 ∈ f ⁻¹' Set.Iic x ↔ 1 + 1 ≤ x := by simp [f, p11]
    simp only [γ', add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_Iic.preimage hf_meas), smul_eq_mul]
    by_cases hx1 : x < 1
    · have hn1 : ¬(1 ≤ x) := not_le.mpr hx1
      have hn2 : ¬((1 : ℝ) + 1 ≤ x) := not_le.mpr (by linarith)
      simp [hx1, mt hp01_m.mp hn1, mt hp10_m.mp hn1, mt hp11_m.mp hn2]
    · by_cases hx2 : x < 2
      · have hy1 : 1 ≤ x := le_of_not_gt hx1
        have hn2 : ¬((1 : ℝ) + 1 ≤ x) := not_le.mpr (by linarith)
        simp only [hx1, ↓reduceIte, hx2, Set.indicator_of_mem (hp01_m.mpr hy1),
          Set.indicator_of_mem (hp10_m.mpr hy1), Set.indicator_of_notMem (mt hp11_m.mp hn2),
          Pi.one_apply, mul_one, mul_zero, add_zero, h14_14]
        exact ENNReal.toReal_ofReal (by norm_num)
      · have hy1 : 1 ≤ x := le_of_not_gt hx1
        have hy2 : (1 : ℝ) + 1 ≤ x := by linarith
        simp only [hx1, ↓reduceIte, hx2, Set.indicator_of_mem (hp01_m.mpr hy1),
          Set.indicator_of_mem (hp10_m.mpr hy1), Set.indicator_of_mem (hp11_m.mpr hy2),
          Pi.one_apply, mul_one, h14_14, h12_12, ENNReal.toReal_one]
  have hquant_γ'_high {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t < 1) : (γ'.map f).quantile t = 2 := by
    have _ : IsProbabilityMeasure γ' := @TauCeti.Measure.IsMultiCoupling.isProbabilityMeasure
      _ _ _ _ _ hcouple_γ' 0 (hprob_μ 0)
    have _ : IsProbabilityMeasure (γ'.map f) := ⟨by
      rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
    have ht_pos : 0 < t := by linarith
    refine le_antisymm ((Measure.quantile_le_iff (γ'.map f) ht_pos ht1).mpr ?_)
      (le_of_not_gt fun hlt ↦ ?_)
    · rw [hcdf_map_γ' 2]; norm_num; exact ht1.le
    · obtain ⟨y, hyq, hy2⟩ := exists_between hlt
      have hle_cdf := (Measure.quantile_le_iff (γ'.map f) ht_pos ht1).mp hyq.le
      rw [hcdf_map_γ' y] at hle_cdf
      split_ifs at hle_cdf <;> linarith
  have hsr_γ' : ProbabilityTheory.spectralRiskMeasure α (γ'.map f) =
      ProbabilityTheory.spectralRiskMeasure α ((sComonotoneCoupling Set.univ μ).map f) := by
    rw [@spectralRiskMeasure_map_sComonotoneCoupling 2 _ α hα_bdd a b Set.univ f hf_comp
        (isCoordMonotoneWrt_of_strict hf_smono) hf_meas μ hprob_μ hsupp,
      ProbabilityTheory.spectralRiskMeasure_apply]
    refine setIntegral_congr_fun measurableSet_Ioo fun m hm ↦ ?_
    rcases le_or_gt m (1 / 2) with hle | hgt
    · have hα0 : α m = 0 := max_eq_right (by linarith)
      simp [hα0]
    · rw [hquant_γ'_high hgt hm.2]
      have hG (j : Fin 2) : comonotoneCoord Set.univ μ j m = 1 := by
        rw [comonotoneCoord_of_mem (Set.mem_univ j), hquant_μ j hm, ite_eq_right (by linarith)]
      dsimp [f]; rw [hG 0, hG 1]; ring
  have hopt_γ' : IsOptimalRiskCoupling α f μ γ' := by
    obtain ⟨_, _, hmax_com⟩ := isOptimalRiskCoupling_iff.mp hopt_com
    exact isOptimalRiskCoupling_iff.mpr ⟨hcouple_γ', hint_γ',
      fun ρ hρ hρ_f ↦ (hmax_com ρ hρ hρ_f).trans hsr_γ'.symm.le⟩
  have hbox_eq : activeTailBox Set.univ μ a b q₀ = {p11} := by
    ext y
    rw [mem_activeTailBox_iff, hq₀_eq]
    have hq_half (j : Fin 2) : (μ j).quantile (1 / 2) = 1 := by
      rw [hquant_μ j ⟨by norm_num, by norm_num⟩]; norm_num
    simp only [show ¬((1 / 2 : ℝ) ≤ 0) by norm_num, false_and, false_or,
      show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num, true_and,
      Set.mem_univ, not_true_eq_false, IsEmpty.forall_iff, and_true, true_implies, hq_half, b,
      Set.mem_singleton_iff]
    constructor
    · intro h; ext j; fin_cases j
      · exact le_antisymm (h 0).2 (h 0).1
      · exact le_antisymm (h 1).2 (h 1).1
    · rintro rfl j; fin_cases j <;> simp [p11]
  have hneq : γ'.restrict (activeTailBox Set.univ μ a b q₀) ≠
      (sComonotoneCoupling Set.univ μ).restrict (activeTailBox Set.univ μ a b q₀) := by
    intro heq
    have hu := congrArg (· Set.univ) heq
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, hbox_eq] at hu
    have hp01_ne : p01 ≠ p11 := fun h ↦ by have := congrFun h 0; norm_num [p01, p11] at this
    have hp10_ne : p10 ≠ p11 := fun h ↦ by have := congrFun h 1; norm_num [p10, p11] at this
    have hγ'_val : γ' {p11} = ENNReal.ofReal (1 / 2) := by
      simp [γ', Measure.dirac_apply' _ (measurableSet_singleton p11), hp01_ne, hp10_ne]
    have hcom_val : sComonotoneCoupling Set.univ μ {p11} = ENNReal.ofReal (3 / 4) := by
      have hG_m : Measurable (fun m j ↦ comonotoneCoord Set.univ μ j m) :=
        Measurable.of_eval fun j ↦ measurable_comonotoneCoord Set.univ μ j
      rw [sComonotoneCoupling_def, Measure.map_apply hG_m (measurableSet_singleton p11),
        Measure.restrict_apply ((measurableSet_singleton p11).preimage hG_m)]
      have hpre : (fun m j ↦ comonotoneCoord Set.univ μ j m) ⁻¹' {p11} ∩ Set.Ioo (0 : ℝ) 1 =
          Set.Ioo (1 / 4) 1 := by
        ext m; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo]
        constructor
        · rintro ⟨hm_eq, hm0, hm1⟩
          refine ⟨?_, hm1⟩
          have h0 := congrFun hm_eq 0
          rw [comonotoneCoord_of_mem (Set.mem_univ 0), hquant_μ 0 ⟨hm0, hm1⟩] at h0
          change (if m ≤ 1 / 4 then (0 : ℝ) else 1) = 1 at h0
          by_contra hle; push Not at hle
          rw [ite_eq_left hle] at h0; norm_num at h0
        · rintro ⟨hm_q, hm1⟩
          have hm0 : 0 < m := by linarith
          refine ⟨funext fun j ↦ ?_, hm0, hm1⟩
          rw [comonotoneCoord_of_mem (Set.mem_univ j), hquant_μ j ⟨hm0, hm1⟩,
            ite_eq_right (not_le.mpr hm_q)]
          fin_cases j <;> rfl
      rw [hpre, Real.volume_Ioo]; norm_num
    rw [hγ'_val, hcom_val, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at hu
    norm_num at hu
  exact ⟨hα_norm, hno_atom, hq₀_eq, hf_comp, hf_smono, hprob_μ, hsupp, hopt_com, hopt_γ', hneq⟩

end Papers.arxiv_2211_07694
