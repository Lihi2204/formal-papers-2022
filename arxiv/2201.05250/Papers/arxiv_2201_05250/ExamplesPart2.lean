module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "Consistent
   approximations in composite optimization", arXiv:2201.05250,
   https://arxiv.org/abs/2201.05250, DOI: https://doi.org/10.1007/s10107-022-01909-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2201_05250.OptimalityRegularity
public import Papers.arxiv_2201_05250.QuantitativeExamples
public import Papers.arxiv_2201_05250.SufficientConditionsRefinements

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Composite Approximation Examples: Interior-Point Barrier and Sample Average Models

Formalizes Section 3 interior-point logarithmic barrier and sample-average approximation examples of
Johannes O. Royset, *Consistent approximations in composite optimization* (`arXiv:2201.05250`,
lines 571–601; oracle, homotopy, monitoring, and DC models continue in `ExamplesPart2b`).

## Main declarations
- Interior-point barrier: `interiorFeasibleCone`, `interiorActualOuter`, `logBarrierOuter`,
  `inGamma0_interiorActualOuter`, `inGamma0_logBarrierOuter`, `tendstoGamma_logBarrierOuter`,
  `interior_isConsistentApprox`.
- Expectation and SAA: `expectationCoord`, `saaCoord`, `continuous_expectationCoord`,
  `saa_ae_forall_tendsto`, `contDiff_expectationCoord_of_ae`,
  `saa_ae_isCoordSubdiffStable_of_contDiffOn`, `saa_ae_isCoordSubdiffStable_of_contDiff`.

## Source correspondence
Read against `Royset_consistency_approx_rev.tex` (`2201.05250`):
- Example 3.7 (, lines 571–582): `interiorFeasibleCone`,
  `interior_interiorFeasibleCone_eq`, `interiorActualOuter`, `logBarrierOuter`,
  `inGamma0_interiorActualOuter`, `inGamma0_logBarrierOuter`, `tendstoGamma_logBarrierOuter`,
  `interior_isConsistentApprox`.
- Example 3.8 (, lines 589–601): `expectationCoord`, `saaCoord`,
  `continuous_expectationCoord`, `saa_ae_forall_tendsto`, `contDiff_expectationCoord_of_ae`,
  `saa_ae_isCoordSubdiffStable_of_contDiffOn`, `saa_ae_isCoordSubdiffStable_of_contDiff`.

## Formalization Notes
None. -/

public section
noncomputable section
namespace Papers.arxiv_2201_05250
open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal Pointwise InnerProductSpace ProbabilityTheory

/-! ### Interior-Point Logarithmic Barrier Method -/
section InteriorPointMethod
variable {n m : ℕ}
private lemma continuous_coord_p2 (i : Fin m) :
    Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i) := PiLp.continuous_apply 2 _ i
/-- Nonpositive inequality-constraint cone `{z ∈ ℝ^m | ∀ i ≠ 0, z_i ≤ 0}` for `1 ≤ m`. -/
def interiorFeasibleCone (hm : 1 ≤ m) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z | ∀ i ≠ (⟨0, hm⟩ : Fin m), z.ofLp i ≤ 0}
/-- Definitional unfolding of `interiorFeasibleCone`. -/
theorem interiorFeasibleCone_def (hm : 1 ≤ m) : interiorFeasibleCone hm =
    {z | ∀ i ≠ (⟨0, hm⟩ : Fin m), z.ofLp i ≤ 0} := by unfold interiorFeasibleCone; rfl
@[simp, grind =] theorem mem_interiorFeasibleCone_iff {hm : 1 ≤ m} {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ interiorFeasibleCone hm ↔ ∀ i ≠ (⟨0, hm⟩ : Fin m), z.ofLp i ≤ 0 := by
  unfold interiorFeasibleCone; rfl
/-- The topological interior of `interiorFeasibleCone hm` is the strict negative orthant on
coordinates `i ≠ ⟨0, hm⟩`. -/
theorem interior_interiorFeasibleCone_eq (hm : 1 ≤ m) :
    interior (interiorFeasibleCone hm) = {z | ∀ i ≠ (⟨0, hm⟩ : Fin m), z.ofLp i < 0} := by
  refine Subset.antisymm (fun z hz i hi ↦ ?_) ?_
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    let w : EuclideanSpace ℝ (Fin m) := z + (r / 2) • EuclideanSpace.single i (1 : ℝ)
    have hw_mem : w ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, EuclideanSpace.single,
        PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]; linarith
    have hle := mem_interiorFeasibleCone_iff.1 (hball hw_mem) i hi
    have hwi : w.ofLp i = z.ofLp i + r / 2 := (by simp [w]); linarith
  · refine interior_maximal (fun z hz i hi ↦ (hz i hi).le) ?_
    rw [show {z : EuclideanSpace ℝ (Fin m) | ∀ i ≠ (⟨0, hm⟩ : Fin m), z.ofLp i < 0} =
      ⋂ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), {z | z.ofLp i < 0} by
        ext z; simp [Finset.mem_erase]]
    exact isOpen_biInter_finset fun i _ ↦ isOpen_lt (continuous_coord_p2 i) continuous_const
/-- Target outer function `h(z) = z_1 + ι_{(-∞, 0]^{m-1}}(z_2, …, z_m)` for inequality-constrained
composite optimization. -/
def interiorActualOuter (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m)) : EReal :=
  ((z.ofLp ⟨0, hm⟩ : ℝ) : EReal) + charIndicator (interiorFeasibleCone hm) z
/-- Definitional unfolding of `interiorActualOuter`. -/
theorem interiorActualOuter_def (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    interiorActualOuter hm z = ((z.ofLp ⟨0, hm⟩ : ℝ) : EReal) +
      charIndicator (interiorFeasibleCone hm) z := by unfold interiorActualOuter; rfl
/-- Logarithmic barrier outer approximation
`z_1 - (1 / θ) ∑_{i ≠ 0} ln(-z_i)` on `{z | ∀ i ≠ 0, z_i < 0}`, extended by `⊤` outside. -/
def logBarrierOuter (hm : 1 ≤ m) (θ : ℝ) (z : EuclideanSpace ℝ (Fin m)) : EReal :=
  if ∀ i ≠ (⟨0, hm⟩ : Fin m), z.ofLp i < 0 then (((z.ofLp ⟨0, hm⟩ -
    (1 / θ) * ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), Real.log (-z.ofLp i)) : ℝ) : EReal) else ⊤
/-- Definitional unfolding of `logBarrierOuter`. -/
theorem logBarrierOuter_def (hm : 1 ≤ m) (θ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    logBarrierOuter hm θ z = if ∀ i ≠ (⟨0, hm⟩ : Fin m), z.ofLp i < 0 then (((z.ofLp ⟨0, hm⟩ -
      (1 / θ) * ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), Real.log (-z.ofLp i)) : ℝ) : EReal)
    else ⊤ := by unfold logBarrierOuter; rfl
/-- For `1 ≤ m`, `interiorActualOuter hm` belongs to `InGamma0`. -/
theorem inGamma0_interiorActualOuter (hm : 1 ≤ m) : InGamma0 (interiorActualOuter hm) := by
  have hcl : IsClosed (interiorFeasibleCone hm) := by
    rw [show interiorFeasibleCone hm = ⋂ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
      {z | z.ofLp i ≤ 0} by ext z; simp [Finset.mem_erase]]
    exact isClosed_biInter fun i _ ↦ isClosed_le (continuous_coord_p2 i) continuous_const
  exact inGamma0_coe_add_charIndicator (continuous_coord_p2 ⟨0, hm⟩)
    ((EuclideanSpace.proj (⟨0, hm⟩ : Fin m)).toLinearMap.convexOn convex_univ) (z₀ := 0)
    (fun _ _ ↦ by simp) hcl fun u hu v hv a b ha hb _ i hi ↦ add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos ha (hu i hi)) (mul_nonpos_of_nonneg_of_nonpos hb (hv i hi))
private def negLogNeg1D (t : ℝ) : EReal := if t < 0 then ((-Real.log (-t) : ℝ) : EReal) else ⊤
private lemma inGamma0_negLogNeg1D : InGamma0 negLogNeg1D := by
  refine ⟨⟨fun t ↦ by dsimp [negLogNeg1D]; split_ifs <;> simp, ⟨-1, by simp [negLogNeg1D]⟩⟩,
    fun t₀ ↦ ?_, ?_⟩
  · rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
    · have hcont : ContinuousAt (fun t : ℝ ↦ ((-Real.log (-t) : ℝ) : EReal)) t₀ :=
        continuous_coe_real_ereal.continuousAt.comp
          ((Real.continuousAt_log (neg_pos.2 ht₀).ne').comp continuous_neg.continuousAt).neg
      intro y hy; simp only [negLogNeg1D, ht₀, ↓reduceIte] at hy
      filter_upwards [Iio_mem_nhds ht₀, hcont.eventually (Ioi_mem_nhds hy)] with t ht hgt
      simpa only [negLogNeg1D, show t < 0 from ht, ↓reduceIte] using hgt
    · intro y hy; simp only [negLogNeg1D, lt_irrefl, ↓reduceIte] at hy
      obtain ⟨M, hyM, -⟩ := EReal.lt_iff_exists_real_btwn.1 hy
      filter_upwards [Ioi_mem_nhds (neg_neg_of_pos (Real.exp_pos (-M)))] with t ht
      refine hyM.trans ?_; have ht_gt : -Real.exp (-M) < t := mem_Ioi.1 ht
      dsimp only [negLogNeg1D]; split_ifs with hlt
      · rw [EReal.coe_lt_coe_iff, lt_neg]; exact (Real.log_lt_iff_lt_exp (neg_pos.2 hlt)).2
          (by linarith)
      · exact EReal.coe_lt_top M
    · intro y hy; simp only [negLogNeg1D, not_lt.2 ht₀.le, ↓reduceIte] at hy
      filter_upwards [Ioi_mem_nhds ht₀] with t ht
      simpa only [negLogNeg1D, not_lt.2 (mem_Ioi.1 ht).le, ↓reduceIte] using hy
  · rintro ⟨t₁, r₁⟩ h₁ ⟨t₂, r₂⟩ h₂ a b ha hb hab
    dsimp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, negLogNeg1D] at h₁ h₂ ⊢
    have ht₁ : t₁ < 0 := by by_contra h; simp [h] at h₁
    have ht₂ : t₂ < 0 := by by_contra h; simp [h] at h₂
    simp only [ht₁, ht₂, ↓reduceIte, EReal.coe_le_coe_iff] at h₁ h₂
    have hcomb : a * t₁ + b * t₂ < 0 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab; subst hab; simpa using ht₂
      · exact add_lt_of_lt_of_nonpos (mul_neg_of_pos_of_neg ha_pos ht₁)
          (mul_nonpos_of_nonneg_of_nonpos hb ht₂.le)
    simp only [hcomb, ↓reduceIte, EReal.coe_le_coe_iff]
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (show -t₁ ∈ Ioi (0 : ℝ) from neg_pos.2 ht₁)
      (show -t₂ ∈ Ioi (0 : ℝ) from neg_pos.2 ht₂) ha hb hab
    simp only [smul_eq_mul] at hconc; rw [show a * -t₁ + b * -t₂ = -(a * t₁ + b * t₂) by ring]
      at hconc; linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← EReal.coe_add]
private lemma logBarrierOuter_eq_sum (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 < θ)
    (z : EuclideanSpace ℝ (Fin m)) : logBarrierOuter hm θ z = ((z.ofLp ⟨0, hm⟩ : ℝ) : EReal) +
      ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
        ((1 / θ : ℝ) : EReal) * negLogNeg1D (z.ofLp i) := by
  have h1θ : 0 < 1 / θ := div_pos one_pos hθ
  have hterm_bot : ∀ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
      ((1 / θ : ℝ) : EReal) * negLogNeg1D (z.ofLp i) ≠ ⊥ := fun i _ ↦ by
    dsimp [negLogNeg1D]; split_ifs
    · rw [← EReal.coe_neg, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
    · rw [EReal.coe_mul_top_of_pos h1θ]; simp
  rw [logBarrierOuter_def]; split_ifs with hall
  · have hcongr : ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
        ((1 / θ : ℝ) : EReal) * negLogNeg1D (z.ofLp i) = ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
          (((1 / θ) * (-Real.log (-z.ofLp i)) : ℝ) : EReal) := Finset.sum_congr rfl fun i hi ↦ by
      simp only [negLogNeg1D, hall i (Finset.mem_erase.1 hi).1, ↓reduceIte, ← EReal.coe_mul]
    rw [hcongr, ereal_coe_finset_sum, ← EReal.coe_add]; congr 1
    simp only [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  · push Not at hall; obtain ⟨i₀, hi₀_ne, hi₀_ge⟩ := hall
    have hi₀_mem : i₀ ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m) :=
      Finset.mem_erase.2 ⟨hi₀_ne, Finset.mem_univ i₀⟩
    have hrest_bot : ∑ j ∈ (Finset.univ.erase (⟨0, hm⟩ : Fin m)).erase i₀,
        ((1 / θ : ℝ) : EReal) * negLogNeg1D (z.ofLp j) ≠ ⊥ := by
      classical exact Finset.sum_induction _ (· ≠ ⊥) (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.2
        ⟨ha, hb⟩) EReal.zero_ne_bot fun j hj ↦ hterm_bot j (Finset.mem_of_mem_erase hj)
    rw [← Finset.insert_erase hi₀_mem, Finset.sum_insert (Finset.notMem_erase _ _)]
    have htop : ((1 / θ : ℝ) : EReal) * negLogNeg1D (z.ofLp i₀) = ⊤ := by
      simp only [negLogNeg1D, not_lt.2 hi₀_ge, ↓reduceIte]; exact EReal.coe_mul_top_of_pos h1θ
    rw [htop, EReal.top_add_of_ne_bot hrest_bot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
/-- For `1 ≤ m` and `0 < θ`, `logBarrierOuter hm θ` belongs to `InGamma0`. -/
theorem inGamma0_logBarrierOuter (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 < θ) :
    InGamma0 (logBarrierOuter hm θ) := by
  rw [funext (logBarrierOuter_eq_sum hm hθ)]
  let z₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  have h1θ : 0 < 1 / θ := div_pos one_pos hθ
  have hterm : ∀ i : Fin m, InGamma0 (fun z : EuclideanSpace ℝ (Fin m) ↦
      ((1 / θ : ℝ) : EReal) * negLogNeg1D (z.ofLp i)) ∧
      ((1 / θ : ℝ) : EReal) * negLogNeg1D (z₀.ofLp i) ≠ ⊤ := fun i ↦ by
    have hcomp : InGamma0 (fun z : EuclideanSpace ℝ (Fin m) ↦ negLogNeg1D (z.ofLp i)) :=
      ⟨⟨fun z ↦ inGamma0_negLogNeg1D.ne_bot (z.ofLp i), ⟨z₀, by simp [z₀, negLogNeg1D]⟩⟩,
        inGamma0_negLogNeg1D.lowerSemicontinuous.comp (continuous_coord_p2 i),
        fun ⟨u, t₁⟩ h₁ ⟨v, t₂⟩ h₂ a b ha hb hab ↦ inGamma0_negLogNeg1D.convex_epigraph
          (x := (u.ofLp i, t₁)) (y := (v.ofLp i, t₂)) h₁ h₂ ha hb hab⟩
    exact ⟨hcomp.smul_pos h1θ, by simp [z₀, negLogNeg1D]⟩
  have hsum : ∀ s : Finset (Fin m), InGamma0 (fun z : EuclideanSpace ℝ (Fin m) ↦
      ∑ i ∈ s, ((1 / θ : ℝ) : EReal) * negLogNeg1D (z.ofLp i)) ∧
      (∑ i ∈ s, ((1 / θ : ℝ) : EReal) * negLogNeg1D (z₀.ofLp i)) ≠ ⊤ := fun s ↦ by
    classical induction s using Finset.induction with
    | empty => exact ⟨⟨⟨fun _ ↦ EReal.zero_ne_bot, ⟨z₀, EReal.zero_ne_top⟩⟩,
        lowerSemicontinuous_const, fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ _ _ ha hb _ ↦ by
          simp only [Finset.sum_empty, mem_ofPred_eq] at h₁ h₂ ⊢
          exact EReal.coe_nonneg.2 (add_nonneg (mul_nonneg ha (EReal.coe_nonneg.1 h₁))
            (mul_nonneg hb (EReal.coe_nonneg.1 h₂)))⟩, EReal.zero_ne_top⟩
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact ⟨(hterm a).1.add_of_exists_ne_top
        ih.1 ⟨z₀, (hterm a).2, ih.2⟩, EReal.add_ne_top (hterm a).2 ih.2⟩
  have hlin : InGamma0 (fun z : EuclideanSpace ℝ (Fin m) ↦ ((z.ofLp ⟨0, hm⟩ : ℝ) : EReal)) := by
    simpa using inGamma0_coe_add_charIndicator (continuous_coord_p2 ⟨0, hm⟩)
      ((EuclideanSpace.proj (⟨0, hm⟩ : Fin m)).toLinearMap.convexOn convex_univ)
      (mem_univ z₀) isClosed_univ convex_univ
  exact hlin.add_of_exists_ne_top (hsum _).1 ⟨z₀, EReal.coe_ne_top _, (hsum _).2⟩
/-- Epi-convergence (`TauCeti.TendstoGamma`) of `logBarrierOuter hm (θSeq ν)` to
`interiorActualOuter hm` as `θSeq → ∞` with `θSeq ν > 0`. -/
theorem tendstoGamma_logBarrierOuter (hm : 1 ≤ m) {θSeq : ℕ → ℝ} (hθ_pos : ∀ ν, 0 < θSeq ν)
    (hθ : Tendsto θSeq atTop atTop) :
    TauCeti.TendstoGamma (fun ν ↦ logBarrierOuter hm (θSeq ν)) (interiorActualOuter hm) where
  le_liminf z zSeq hz := by
    by_cases hz_feas : z ∈ interiorFeasibleCone hm
    · rw [interiorActualOuter_def, charIndicator_of_mem hz_feas, add_zero]
      have hz_norm := (continuous_norm.tendsto z).comp hz
      have hcard : ((Finset.univ.erase (⟨0, hm⟩ : Fin m)).card : ℝ) ≤ m := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
      have hlog_nn : 0 ≤ Real.log (‖z‖ + 1) := Real.log_nonneg (by linarith [norm_nonneg z])
      let lb : ℕ → ℝ :=
        fun ν ↦ (zSeq ν).ofLp ⟨0, hm⟩ - (1 / θSeq ν) * ((m : ℝ) * Real.log (‖z‖ + 1))
      have hev_le : ∀ᶠ ν in atTop, (lb ν : EReal) ≤ logBarrierOuter hm (θSeq ν) (zSeq ν) :=
        (hz_norm.eventually (Iic_mem_nhds (lt_add_one ‖z‖))).mono fun ν hzn ↦ by
          dsimp only [Function.comp_apply, mem_Iic] at hzn; rw [logBarrierOuter_def]
          split_ifs with hall
          · refine EReal.coe_le_coe_iff.2 ?_; dsimp only [lb]
            have hsum_le : ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), Real.log (-(zSeq ν).ofLp i) ≤
                (m : ℝ) * Real.log (‖z‖ + 1) := by
              refine (Finset.sum_le_sum (g := fun _ ↦ Real.log (‖z‖ + 1)) fun i hi ↦ ?_).trans ?_
              · have hcoord : |(zSeq ν).ofLp i| ≤ ‖zSeq ν‖ := by
                  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (zSeq ν) i
                exact Real.log_le_log (neg_pos.2 (hall i (Finset.mem_erase.1 hi).1))
                  ((neg_le_abs _).trans (hcoord.trans hzn))
              · rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hlog_nn
            linarith [mul_le_mul_of_nonneg_left hsum_le (div_pos one_pos (hθ_pos ν)).le]
          · exact le_top
      have h1θ_lim : Tendsto (fun ν ↦ 1 / θSeq ν) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hθ
      have hlb_lim : Tendsto (fun ν ↦ (lb ν : EReal)) atTop (𝓝 (z.ofLp ⟨0, hm⟩ : EReal)) := by
        refine EReal.tendsto_coe.2 ?_; simpa [lb] using
          (((continuous_coord_p2 ⟨0, hm⟩).tendsto z).comp hz).sub
            (h1θ_lim.mul_const ((m : ℝ) * Real.log (‖z‖ + 1)))
      exact hlb_lim.liminf_eq.symm.trans_le (liminf_le_liminf hev_le)
    · rw [interiorActualOuter_def, charIndicator_of_notMem hz_feas,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      rw [mem_interiorFeasibleCone_iff] at hz_feas; push Not at hz_feas
      obtain ⟨iStar, hiStar_ne, hiStar_pos⟩ := hz_feas
      have hev_top : ∀ᶠ ν in atTop, logBarrierOuter hm (θSeq ν) (zSeq ν) = ⊤ :=
        ((((continuous_coord_p2 iStar).tendsto z).comp hz).eventually
          (Ioi_mem_nhds hiStar_pos)).mono fun ν hpos ↦ by
          dsimp only [Function.comp_apply, mem_Ioi] at hpos
          simp only [logBarrierOuter_def, show ¬ ∀ i ≠ (⟨0, hm⟩ : Fin m), (zSeq ν).ofLp i < 0 from
            fun hall ↦ (hall iStar hiStar_ne).not_gt hpos, ↓reduceIte]
      rw [liminf_congr hev_top, liminf_const]
  exists_tendsto_limsup_le z := by
    by_cases hz_feas : z ∈ interiorFeasibleCone hm
    · let zSeq : ℕ → EuclideanSpace ℝ (Fin m) := fun ν ↦ WithLp.toLp 2 fun i : Fin m ↦
        if i = ⟨0, hm⟩ then z.ofLp ⟨0, hm⟩ else if z.ofLp i < 0 then z.ofLp i
        else -Real.exp (-Real.sqrt (θSeq ν))
      have hsqrt_top : Tendsto (fun ν ↦ Real.sqrt (θSeq ν)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp hθ
      have hz_lim : Tendsto zSeq atTop (𝓝 z) := by
        refine ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).tendsto z.ofLp).comp
          (tendsto_pi_nhds.2 fun i ↦ ?_); dsimp only; split_ifs with hi0 hlt
        · subst hi0; exact tendsto_const_nhds
        · exact tendsto_const_nhds
        · simpa [le_antisymm (hz_feas i hi0) (not_lt.1 hlt)] using
            (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsqrt_top)).neg
      refine ⟨zSeq, hz_lim, ?_⟩
      have hall_neg : ∀ ν, ∀ i ≠ (⟨0, hm⟩ : Fin m), (zSeq ν).ofLp i < 0 := fun ν i hi ↦ by
        dsimp [zSeq]; simp only [hi, ↓reduceIte]
        split_ifs with hlt <;> [exact hlt; exact neg_neg_of_pos (Real.exp_pos _)]
      have hval_lim : Tendsto (fun ν ↦ logBarrierOuter hm (θSeq ν) (zSeq ν)) atTop
          (𝓝 (interiorActualOuter hm z)) := by
        rw [interiorActualOuter_def, charIndicator_of_mem hz_feas, add_zero]
        have h1θ_lim : Tendsto (fun ν ↦ 1 / θSeq ν) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hθ
        have hsum0 : Tendsto (fun ν ↦ ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
            (1 / θSeq ν) * Real.log (-(zSeq ν).ofLp i)) atTop (𝓝 0) := by
          rw [show (0 : ℝ) = ∑ _ ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), (0 : ℝ) by simp]
          refine tendsto_finsetSum (Finset.univ.erase (⟨0, hm⟩ : Fin m)) fun i hi ↦ ?_
          have hne0 : i ≠ ⟨0, hm⟩ := (Finset.mem_erase.1 hi).1
          simp_rw [show ∀ ν, (zSeq ν).ofLp i = if z.ofLp i < 0 then z.ofLp i else
            -Real.exp (-Real.sqrt (θSeq ν)) from fun ν ↦ by simp [zSeq, hne0]]
          split_ifs with hlt
          · simpa using h1θ_lim.mul_const (Real.log (-z.ofLp i))
          · rw [show (fun ν ↦ (1 / θSeq ν) * Real.log (- -Real.exp (-Real.sqrt (θSeq ν)))) =
              fun ν ↦ -(1 / Real.sqrt (θSeq ν)) from funext fun ν ↦ by
                rw [neg_neg, Real.log_exp]; have hsq := Real.mul_self_sqrt (hθ_pos ν).le
                field_simp [(Real.sqrt_pos.2 (hθ_pos ν)).ne', (hθ_pos ν).ne']; linarith [hsq]]
            simpa using (tendsto_inv_atTop_zero.comp hsqrt_top).neg
        have hreal : Tendsto (fun ν ↦ (zSeq ν).ofLp ⟨0, hm⟩ - (1 / θSeq ν) *
            ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), Real.log (-(zSeq ν).ofLp i)) atTop
            (𝓝 (z.ofLp ⟨0, hm⟩)) := by
          simp_rw [show ∀ ν, (zSeq ν).ofLp ⟨0, hm⟩ = z.ofLp ⟨0, hm⟩ from fun ν ↦ by simp [zSeq],
            Finset.mul_sum]; simpa using tendsto_const_nhds.sub hsum0
        exact (EReal.tendsto_coe.2 hreal).congr fun ν ↦ by
          rw [logBarrierOuter_def]; split_ifs with h <;> [rfl; exact absurd (hall_neg ν) h]
      exact hval_lim.limsup_eq.le
    · refine ⟨fun _ ↦ z, tendsto_const_nhds, ?_⟩; rw [interiorActualOuter_def,
        charIndicator_of_notMem hz_feas, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
/-- Full consistency (`IsConsistentApprox`) of logarithmic barrier approximations as `θSeq → ∞`
under strict-feasibility approximability of feasible points in `X`. -/
theorem interior_isConsistentApprox {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hm : 1 ≤ m) {θSeq : ℕ → ℝ}
    (hθ_pos : ∀ ν, 0 < θSeq ν) (hθ : Tendsto θSeq atTop atTop)
    (hp : IsCompositeProblem X (interiorActualOuter hm) F)
    (hSlater : ∀ x ∈ X, (∀ i ≠ (⟨0, hm⟩ : Fin m), (F x).ofLp i ≤ 0) →
      ∃ u : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, u k ∈ X) ∧ Tendsto u atTop (𝓝 x) ∧
        ∀ k, ∀ i ≠ (⟨0, hm⟩ : Fin m), (F (u k)).ofLp i < 0) :
    IsConsistentApprox (fun ν ↦ compositeObj X (logBarrierOuter hm (θSeq ν)) F)
      (fun ν ↦ compositeOptMap X (logBarrierOuter hm (θSeq ν)) F)
      (compositeObj X (interiorActualOuter hm) F)
      (compositeOptMap X (interiorActualOuter hm) F) := by
  have hdom_eq : {z : EuclideanSpace ℝ (Fin m) | interiorActualOuter hm z < ⊤} =
      interiorFeasibleCone hm := by
    ext z; simp only [mem_ofPred_eq, interiorActualOuter_def]
    by_cases hz : z ∈ interiorFeasibleCone hm
    · rw [charIndicator_of_mem hz, add_zero]; simp [hz]
    · rw [charIndicator_of_notMem hz, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; simp [hz]
  refine isConsistentApprox_of_eq_set_of_eq_map (XSeq := fun _ ↦ X) (FSeq := fun _ ↦ F)
    (fun ν ↦ ⟨hp.nonempty, hp.isClosed, inGamma0_logBarrierOuter hm (hθ_pos ν),
      hp.locallyLipschitz⟩) hp (tendstoGamma_logBarrierOuter hm hθ_pos hθ) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (.interiorApprox ?_ (fun _ ↦ Subset.rfl) fun x hx hbdry ↦ ?_)
  · rw [hdom_eq]; exact (continuous_coe_real_ereal.comp (continuous_coord_p2 ⟨0, hm⟩)).continuousOn
      |>.congr fun z hz ↦ by
        change interiorActualOuter hm z = ((z.ofLp ⟨0, hm⟩ : ℝ) : EReal)
        rw [interiorActualOuter_def, charIndicator_of_mem hz, add_zero]
  · obtain ⟨u, huX, hu_lim, hu_neg⟩ := hSlater x hx
      (mem_interiorFeasibleCone_iff.1 (hdom_eq ▸ hbdry.1))
    exact ⟨u, huX, hu_lim, fun k ↦ by
      rw [hdom_eq, interior_interiorFeasibleCone_eq]; exact hu_neg k⟩
end InteriorPointMethod
/-! ### Expectation Functions and Sample Average Approximation -/
section ExpectationAndSAA
variable {n : ℕ} {Ω Ξ : Type*}
/-- Sample average approximation `(ν + 1)⁻¹ ∑_{j=0}^ν g (ξ j ω) x` of sample size `ν + 1`. -/
def saaCoord (g : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) (ν : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := ((ν : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (ν + 1), g (ξ j ω) x
/-- Definitional unfolding of `saaCoord`. -/
theorem saaCoord_def (g : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) (ν : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : saaCoord g ξ ω ν x =
      ((ν : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (ν + 1), g (ξ j ω) x := by unfold saaCoord; rfl
variable [MeasurableSpace Ω]
/-- Expectation coordinate `f(x) = ∫ ω, g (ξ₀ ω) x ∂μ` of a random integrand `g : Ξ → ℝ^n → ℝ`. -/
def expectationCoord (μ : MeasureTheory.Measure Ω) (g : Ξ → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ₀ : Ω → Ξ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∫ ω, g (ξ₀ ω) x ∂μ
/-- Definitional unfolding of `expectationCoord`. -/
theorem expectationCoord_def (μ : MeasureTheory.Measure Ω) (g : Ξ → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ₀ : Ω → Ξ) (x : EuclideanSpace ℝ (Fin n)) :
    expectationCoord μ g ξ₀ x = ∫ ω, g (ξ₀ ω) x ∂μ := by unfold expectationCoord; rfl
variable [MeasurableSpace Ξ]
/-- Under measurability, continuity in `x`, and local `L¹`-domination, `expectationCoord` is
continuous and integrable at every `x : EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_expectationCoord (μ : MeasureTheory.Measure Ω)
    {g : Ξ → EuclideanSpace ℝ (Fin n) → ℝ} {ξ₀ : Ω → Ξ} (hξ₀ : AEMeasurable ξ₀ μ)
    (hg_meas : ∀ x, Measurable (fun ξ' ↦ g ξ' x)) (hg_cont : ∀ ξ', Continuous (g ξ'))
    (h_dom : ∀ x : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∃ M : Ξ → ℝ,
      MeasureTheory.Integrable (fun ω ↦ M (ξ₀ ω)) μ ∧
        ∀ ξ', ∀ y ∈ Metric.ball x r, |g ξ' y| ≤ M ξ') :
    Continuous (expectationCoord μ g ξ₀) ∧
      ∀ x, MeasureTheory.Integrable (fun ω ↦ g (ξ₀ ω) x) μ := by
  have hint : ∀ x, MeasureTheory.Integrable (fun ω ↦ g (ξ₀ ω) x) μ := fun x ↦ by
    obtain ⟨r, hr, M, hM_int, hM_bd⟩ := h_dom x
    refine hM_int.mono' ((hg_meas x).aestronglyMeasurable.comp_aemeasurable hξ₀)
      (Eventually.of_forall fun ω ↦ ?_); rw [Real.norm_eq_abs]
    exact hM_bd (ξ₀ ω) x (Metric.mem_ball_self hr)
  refine ⟨continuous_iff_seqContinuous.2 fun u x hu ↦ ?_, hint⟩; classical
  obtain ⟨r, hr, M, hM_int, hM_bd⟩ := h_dom x
  let uTrunc : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ if u k ∈ Metric.ball x r then u k else x
  have hev_eq : ∀ᶠ k in atTop, expectationCoord μ g ξ₀ (uTrunc k) = expectationCoord μ g ξ₀ (u k) :=
    (hu.eventually (Metric.ball_mem_nhds x hr)).mono fun k hk ↦ by simp [uTrunc, hk]
  have huT_lim : Tendsto uTrunc atTop (𝓝 x) :=
    hu.congr' ((hu.eventually (Metric.ball_mem_nhds x hr)).mono fun k hk ↦ by simp [uTrunc, hk])
  refine (MeasureTheory.tendsto_integral_of_dominated_convergence (fun ω ↦ M (ξ₀ ω))
    (fun k ↦ (hg_meas (uTrunc k)).aestronglyMeasurable.comp_aemeasurable hξ₀) hM_int
    (fun k ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun ω ↦ ((hg_cont (ξ₀ ω)).tendsto x).comp huT_lim)).congr' hev_eq
  rw [Real.norm_eq_abs]; dsimp [uTrunc]; split_ifs with hk <;>
    [exact hM_bd (ξ₀ ω) (u k) hk; exact hM_bd (ξ₀ ω) x (Metric.mem_ball_self hr)]
private lemma slln_shifted_real {μ : MeasureTheory.Measure Ω} {X : ℕ → Ω → ℝ}
    (hint : MeasureTheory.Integrable (X 0) μ)
    (hindep : Pairwise (Function.onFun (ProbabilityTheory.IndepFun · · μ) X))
    (hident : ∀ j, ProbabilityTheory.IdentDistrib (X j) (X 0) μ μ) : ∀ᵐ ω ∂μ,
    Tendsto (fun ν : ℕ ↦ ((ν : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (ν + 1), X j ω)
      atTop (𝓝 (∫ ω', X 0 ω' ∂μ)) := by
  filter_upwards [ProbabilityTheory.strong_law_ae_real X hint hindep hident] with ω hω
  exact (hω.comp (tendsto_add_atTop_nat 1)).congr fun ν ↦ by
    dsimp only [Function.comp_apply]; rw [Nat.cast_add, Nat.cast_one, div_eq_inv_mul]
/-- Almost sure continuous convergence of sample average approximations: if `g` is measurable in
`ξ`, continuous in `x`, and locally `L¹`-dominated, then almost surely,
`saaCoord g ξ ω ν (xSeq ν) → expectationCoord μ g (ξ 0) x` along every `xSeq → x` in `ℝ^n`. -/
theorem saa_ae_forall_tendsto (μ : MeasureTheory.Measure Ω)
    {g : Ξ → EuclideanSpace ℝ (Fin n) → ℝ} {ξ : ℕ → Ω → Ξ}
    (h_indep : Pairwise (Function.onFun (ProbabilityTheory.IndepFun · · μ) ξ))
    (h_ident : ∀ j, ProbabilityTheory.IdentDistrib (ξ j) (ξ 0) μ μ)
    (hg_meas : ∀ x, Measurable (fun ξ' ↦ g ξ' x)) (hg_cont : ∀ ξ', Continuous (g ξ'))
    (h_dom : ∀ x : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∃ M : Ξ → ℝ,
      MeasureTheory.Integrable (fun ω ↦ M (ξ 0 ω)) μ ∧
        ∀ ξ', ∀ y ∈ Metric.ball x r, |g ξ' y| ≤ M ξ') :
    ∀ᵐ ω ∂μ, ∀ (x : EuclideanSpace ℝ (Fin n)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)),
      Tendsto xSeq atTop (𝓝 x) →
        Tendsto (fun ν ↦ saaCoord g ξ ω ν (xSeq ν)) atTop (𝓝 (expectationCoord μ g (ξ 0) x)) := by
  have hξ0_ae : AEMeasurable (ξ 0) μ := (h_ident 0).aemeasurable_fst
  obtain ⟨_, hint_pt⟩ := continuous_expectationCoord μ hξ0_ae hg_meas hg_cont h_dom
  obtain ⟨D, hD_cnt, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (α := EuclideanSpace ℝ (Fin n))
  obtain ⟨q, hq_eq⟩ := hD_cnt.exists_eq_range hD_dense.nonempty
  have hq_dense : Dense (Set.range q) := hq_eq ▸ hD_dense
  let S : ℕ → ℕ → Set ℕ := fun k m ↦ {l : ℕ | q l ∈ Metric.ball (q k) (((m : ℝ) + 1)⁻¹)}
  let oscENN : ℕ → ℕ → Ξ → ℝ≥0∞ := fun k m ξ' ↦
    ⨆ l : S k m, ENNReal.ofReal |g ξ' (q l.1) - g ξ' (q k)|
  let osc : ℕ → ℕ → Ξ → ℝ := fun k m ξ' ↦ (oscENN k m ξ').toReal
  have hosc_meas : ∀ k m, Measurable (osc k m) := fun k m ↦ ENNReal.measurable_toReal.comp <|
    Measurable.iSup fun l ↦ ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hg_meas (q l.1)).sub (hg_meas (q k))))
  have hae_val : ∀ᵐ ω ∂μ, ∀ k : ℕ, Tendsto (fun ν ↦ saaCoord g ξ ω ν (q k)) atTop
      (𝓝 (expectationCoord μ g (ξ 0) (q k))) := MeasureTheory.ae_all_iff.2 fun k ↦
    slln_shifted_real (hint_pt (q k)) (fun _ _ hij ↦ (h_indep hij).comp (hg_meas (q k))
      (hg_meas (q k))) (fun j ↦ (h_ident j).comp (hg_meas (q k)))
  have hae_osc : ∀ᵐ ω ∂μ, ∀ k m : ℕ, MeasureTheory.Integrable (fun ω' ↦ osc k m (ξ 0 ω')) μ →
      Tendsto (fun ν : ℕ ↦ ((ν : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (ν + 1), osc k m (ξ j ω))
        atTop (𝓝 (∫ ω', osc k m (ξ 0 ω') ∂μ)) := by
    rw [MeasureTheory.ae_all_iff]; intro k; rw [MeasureTheory.ae_all_iff]; intro m
    by_cases hint_km : MeasureTheory.Integrable (fun ω' ↦ osc k m (ξ 0 ω')) μ
    · filter_upwards [slln_shifted_real hint_km (fun _ _ hij ↦ (h_indep hij).comp
        (hosc_meas k m) (hosc_meas k m)) (fun j ↦ (h_ident j).comp (hosc_meas k m))] with ω hω _
        using hω
    · exact Eventually.of_forall fun _ h ↦ (hint_km h).elim
  have hosc_sup_ball : ∀ (k m : ℕ) (ξ' : Ξ), oscENN k m ξ' < ⊤ →
      ∀ y ∈ Metric.ball (q k) (((m : ℝ) + 1)⁻¹), |g ξ' y - g ξ' (q k)| ≤ osc k m ξ' := by
    intro k m ξ' hfin y hy; refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨δ, hδ, hcont_y⟩ := Metric.continuousAt_iff.1 (hg_cont ξ').continuousAt η hη
    obtain ⟨r_in, hr_in, hsub_ball⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball y hy
    obtain ⟨_, ⟨hq_ball, l, rfl⟩⟩ := hq_dense.inter_open_nonempty
      (Metric.ball y (min δ r_in)) Metric.isOpen_ball ⟨y, Metric.mem_ball_self (lt_min hδ hr_in)⟩
    have hl_S : l ∈ S k m := hsub_ball (Metric.ball_subset_ball (min_le_right _ _) hq_ball)
    have hle_r : |g ξ' (q l) - g ξ' (q k)| ≤ osc k m ξ' := by
      have h1 := ENNReal.toReal_mono hfin.ne
        (le_iSup (fun idx : S k m ↦ ENNReal.ofReal |g ξ' (q idx.1) - g ξ' (q k)|) ⟨l, hl_S⟩)
      rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h1
    have hdist_ql : |g ξ' y - g ξ' (q l)| < η := by
      rw [← Real.dist_eq, dist_comm]
      exact hcont_y (Metric.ball_subset_ball (min_le_left _ _) hq_ball)
    rw [show g ξ' y - g ξ' (q k) = (g ξ' y - g ξ' (q l)) + (g ξ' (q l) - g ξ' (q k)) by ring]
    linarith [abs_add_le (g ξ' y - g ξ' (q l)) (g ξ' (q l) - g ξ' (q k))]
  filter_upwards [hae_val, hae_osc] with ω hω_val hω_osc x xSeq hx_lim
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨r_x, hr_x, M_x, hMx_int, hMx_bd⟩ := h_dom x
  have hMx_nn : ∀ ξ', 0 ≤ M_x ξ' := fun ξ' ↦
    (abs_nonneg _).trans (hMx_bd ξ' x (Metric.mem_ball_self hr_x))
  have hex_k : ∀ m : ℕ, ∃ k : ℕ, q k ∈ Metric.ball x (1 / (2 * ((m : ℝ) + 1))) := fun m ↦ by
    obtain ⟨_, ⟨hq_b, k, rfl⟩⟩ := hq_dense.inter_open_nonempty
      (Metric.ball x (1 / (2 * ((m : ℝ) + 1)))) Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self (by positivity)⟩; exact ⟨k, hq_b⟩
  choose kSeq hkSeq using hex_k
  have hball_sub : ∀ {m : ℕ} {ρ : ℝ}, 2 / ((m : ℝ) + 1) ≤ ρ →
      Metric.ball (q (kSeq m)) (((m : ℝ) + 1)⁻¹) ⊆ Metric.ball x ρ := fun {m ρ} hρ y hy ↦ by
    rw [Metric.mem_ball] at hy ⊢; have hqk := Metric.mem_ball.1 (hkSeq m)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsum : (((m : ℝ) + 1)⁻¹) + 1 / (2 * ((m : ℝ) + 1)) < 2 / ((m : ℝ) + 1) := by
      field_simp [hm_pos.ne']; norm_num
    linarith [dist_triangle y (q (kSeq m)) x]
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 / r_x)
  have hrad_rx : ∀ m ≥ m₀, 2 / ((m : ℝ) + 1) ≤ r_x := fun m hm ↦ by
    rw [div_le_iff₀ (by positivity)]
    have hlt : 2 / r_x < (m : ℝ) + 1 := hm₀.trans_le (by exact_mod_cast Nat.le_add_right_of_le hm)
    nlinarith [(div_lt_iff₀ hr_x).1 hlt]
  have hosc_bd : ∀ m ≥ m₀, ∀ ξ', oscENN (kSeq m) m ξ' < ⊤ ∧ 0 ≤ osc (kSeq m) m ξ' ∧
      osc (kSeq m) m ξ' ≤ 2 * M_x ξ' := fun m hm ξ' ↦ by
    have hsub := hball_sub (hrad_rx m hm)
    have hqk_rx : q (kSeq m) ∈ Metric.ball x r_x :=
      hsub (Metric.mem_ball_self (inv_pos.2 (by positivity)))
    have h1 : oscENN (kSeq m) m ξ' ≤ ENNReal.ofReal (2 * M_x ξ') := iSup_le fun l ↦
      ENNReal.ofReal_le_ofReal <| by
        have htri : |g ξ' (q l.1) - g ξ' (q (kSeq m))| ≤ |g ξ' (q l.1)| + |g ξ' (q (kSeq m))| := by
          rw [sub_eq_add_neg]; simpa [abs_neg] using abs_add_le (g ξ' (q l.1)) (-g ξ' (q (kSeq m)))
        linarith [hMx_bd ξ' (q l.1) (hsub l.2), hMx_bd ξ' (q (kSeq m)) hqk_rx]
    exact ⟨h1.trans_lt ENNReal.ofReal_lt_top, ENNReal.toReal_nonneg,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
        (ENNReal.toReal_ofReal (by linarith [hMx_nn ξ']))⟩
  have hosc_pt_lim : ∀ ξ', Tendsto (fun m ↦ osc (kSeq m) m ξ') atTop (𝓝 0) := fun ξ' ↦ by
    refine Metric.tendsto_atTop.2 fun η hη ↦ ?_
    obtain ⟨δ, hδ, hcont_x⟩ := Metric.continuousAt_iff.1 (hg_cont ξ').continuousAt (η / 3)
      (by positivity)
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt (2 / δ); refine ⟨max m₀ m₁, fun m hm ↦ ?_⟩
    have hrad_δ : 2 / ((m : ℝ) + 1) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have hlt : 2 / δ < (m : ℝ) + 1 :=
        hm₁.trans_le (by exact_mod_cast Nat.le_add_right_of_le ((le_max_right m₀ m₁).trans hm))
      nlinarith [(div_lt_iff₀ hδ).1 hlt]
    have hsub := hball_sub hrad_δ
    have hqk_δ : dist (q (kSeq m)) x < δ := hsub (Metric.mem_ball_self (inv_pos.2 (by positivity)))
    have hle_enn : oscENN (kSeq m) m ξ' ≤ ENNReal.ofReal (2 * η / 3) := iSup_le fun l ↦
      ENNReal.ofReal_le_ofReal <| by
        have h1 : |g ξ' (q l.1) - g ξ' x| < η / 3 := by
          rw [← Real.dist_eq]; exact hcont_x (hsub l.2)
        have h2 : |g ξ' (q (kSeq m)) - g ξ' x| < η / 3 := by
          rw [← Real.dist_eq]; exact hcont_x hqk_δ
        rw [show g ξ' (q l.1) - g ξ' (q (kSeq m)) =
          (g ξ' (q l.1) - g ξ' x) - (g ξ' (q (kSeq m)) - g ξ' x) by ring]
        exact (abs_sub _ _).trans (by linarith)
    have hle_r : osc (kSeq m) m ξ' ≤ 2 * η / 3 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      hle_enn).trans_eq (ENNReal.toReal_ofReal (by positivity))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hosc_bd m ((le_max_left m₀ m₁).trans hm) ξ').2.1]
    linarith
  have hint_lim : Tendsto (fun m ↦ ∫ ω', osc (kSeq (m + m₀)) (m + m₀) (ξ 0 ω') ∂μ) atTop (𝓝 0) := by
    simpa only [MeasureTheory.integral_zero, Function.comp_def] using
      MeasureTheory.tendsto_integral_of_dominated_convergence (fun ω' ↦ 2 * M_x (ξ 0 ω'))
        (fun m ↦ (hosc_meas _ _).aestronglyMeasurable.comp_aemeasurable hξ0_ae)
        (hMx_int.const_mul 2) (fun m ↦ Eventually.of_forall fun ω' ↦ by
          obtain ⟨-, h0, hle⟩ := hosc_bd (m + m₀) (Nat.le_add_left m₀ m) (ξ 0 ω')
          dsimp only [Function.comp_apply]; rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle)
        (Eventually.of_forall fun ω' ↦ (hosc_pt_lim (ξ 0 ω')).comp (tendsto_add_atTop_nat m₀))
  obtain ⟨mShift, hmShift⟩ :=
    (hint_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))).exists
  let mStar : ℕ := mShift + m₀; let k : ℕ := kSeq mStar
  have hmStar_ge : m₀ ≤ mStar := Nat.le_add_left m₀ mShift
  have hosc_int : MeasureTheory.Integrable (fun ω' ↦ osc k mStar (ξ 0 ω')) μ :=
    (hMx_int.const_mul 2).mono' ((hosc_meas k mStar).aestronglyMeasurable.comp_aemeasurable hξ0_ae)
      (Eventually.of_forall fun ω' ↦ by
        obtain ⟨-, h0, hle⟩ := hosc_bd mStar hmStar_ge (ξ 0 ω')
        rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle)
  have hint_osc_lt : ∫ ω', osc k mStar (ξ 0 ω') ∂μ < ε / 4 := hmShift
  have hr_half_pos : (0 : ℝ) < 1 / (2 * ((mStar : ℝ) + 1)) := by positivity
  have hqk_ball : q k ∈ Metric.ball x (1 / (2 * ((mStar : ℝ) + 1))) := hkSeq mStar
  have hx_in_qk : x ∈ Metric.ball (q k) (((mStar : ℝ) + 1)⁻¹) := by
    rw [Metric.mem_ball, dist_comm]; refine (Metric.mem_ball.1 hqk_ball).trans ?_
    have h1 : (0 : ℝ) < (mStar : ℝ) + 1 := by positivity
    field_simp [h1.ne']; norm_num
  have hexp_diff : |expectationCoord μ g (ξ 0) (q k) - expectationCoord μ g (ξ 0) x| < ε / 4 := by
    rw [expectationCoord_def, expectationCoord_def,
      ← MeasureTheory.integral_sub (hint_pt (q k)) (hint_pt x)]
    refine MeasureTheory.abs_integral_le_integral_abs.trans_lt ((MeasureTheory.integral_mono
      ((hint_pt (q k)).sub (hint_pt x)).abs hosc_int fun ω' ↦ ?_).trans_lt hint_osc_lt)
    dsimp only [Pi.abs_apply, Pi.sub_apply]; rw [abs_sub_comm]
    exact hosc_sup_ball k mStar (ξ 0 ω') (hosc_bd mStar hmStar_ge (ξ 0 ω')).1 x hx_in_qk
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hx_lim.eventually (Metric.ball_mem_nhds x hr_half_pos)).and
    (((hω_val k).eventually (Metric.ball_mem_nhds (expectationCoord μ g (ξ 0) (q k))
      (by positivity : 0 < ε / 4))).and ((hω_osc k mStar hosc_int).eventually
        (Iio_mem_nhds (by linarith : ∫ ω', osc k mStar (ξ 0 ω') ∂μ < ε / 2)))))
  refine ⟨N, fun ν hν ↦ ?_⟩; obtain ⟨hxν_ball, hval_ν, hosc_ν⟩ := hN ν hν
  have hxν_qk : xSeq ν ∈ Metric.ball (q k) (((mStar : ℝ) + 1)⁻¹) := by
    rw [Metric.mem_ball]; have h1 : dist (xSeq ν) x < 1 / (2 * ((mStar : ℝ) + 1)) := hxν_ball
    have h2 : dist x (q k) < 1 / (2 * ((mStar : ℝ) + 1)) := by rw [dist_comm]; exact hqk_ball
    have hp : (0 : ℝ) < (mStar : ℝ) + 1 := by positivity
    have hsum : 1 / (2 * ((mStar : ℝ) + 1)) + 1 / (2 * ((mStar : ℝ) + 1)) =
        (((mStar : ℝ) + 1)⁻¹) := by field_simp [hp.ne']; ring
    linarith [dist_triangle (xSeq ν) x (q k)]
  have hsaa_diff : |saaCoord g ξ ω ν (xSeq ν) - saaCoord g ξ ω ν (q k)| < ε / 2 := by
    rw [saaCoord_def, saaCoord_def, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < (ν : ℝ) + 1))]
    have hsum_le : |∑ j ∈ Finset.range (ν + 1), (g (ξ j ω) (xSeq ν) - g (ξ j ω) (q k))| ≤
        ∑ j ∈ Finset.range (ν + 1), osc k mStar (ξ j ω) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦
        hosc_sup_ball k mStar (ξ j ω) (hosc_bd mStar hmStar_ge (ξ j ω)).1 (xSeq ν) hxν_qk
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_lt hosc_ν
  have hval_diff : |saaCoord g ξ ω ν (q k) - expectationCoord μ g (ξ 0) (q k)| < ε / 4 := by
    rwa [← Real.dist_eq]
  rw [Real.dist_eq, show saaCoord g ξ ω ν (xSeq ν) - expectationCoord μ g (ξ 0) x =
    (saaCoord g ξ ω ν (xSeq ν) - saaCoord g ξ ω ν (q k)) +
    ((saaCoord g ξ ω ν (q k) - expectationCoord μ g (ξ 0) (q k)) +
      (expectationCoord μ g (ξ 0) (q k) - expectationCoord μ g (ξ 0) x)) by ring]
  linarith [abs_add_le (saaCoord g ξ ω ν (xSeq ν) - saaCoord g ξ ω ν (q k))
    ((saaCoord g ξ ω ν (q k) - expectationCoord μ g (ξ 0) (q k)) +
      (expectationCoord μ g (ξ 0) (q k) - expectationCoord μ g (ξ 0) x)),
    abs_add_le (saaCoord g ξ ω ν (q k) - expectationCoord μ g (ξ 0) (q k))
      (expectationCoord μ g (ξ 0) (q k) - expectationCoord μ g (ξ 0) x)]
private def gradOn (B : Set Ξ) (g : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) (l : Fin n) (ξ' : Ξ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := B.indicator (fun ξ₀ ↦ (gradient (g ξ₀) x).ofLp l) ξ'
private lemma gradOn_props {B : Set Ξ} {g : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hB_meas : MeasurableSet B) (hg_meas : ∀ x, Measurable (fun ξ' ↦ g ξ' x))
    (hg_smooth : ∀ ξ' ∈ B, ContDiff ℝ 1 (g ξ')) (l : Fin n) :
    (∀ x, Measurable (fun ξ' ↦ gradOn B g l ξ' x)) ∧ (∀ ξ', Continuous (gradOn B g l ξ')) := by
  refine ⟨fun x ↦ ?_, fun ξ' ↦ ?_⟩
  · let dq : ℕ → Ξ → ℝ := fun k ξ' ↦ B.indicator (fun ξ₀ ↦ ((k : ℝ) + 1) *
      (g ξ₀ (x + ((k : ℝ) + 1)⁻¹ • EuclideanSpace.single l (1 : ℝ)) - g ξ₀ x)) ξ'
    refine measurable_of_tendsto_metrizable (f := dq) (fun k ↦ (measurable_const.mul
      ((hg_meas _).sub (hg_meas x))).indicator hB_meas) (tendsto_pi_nhds.2 fun ξ' ↦ ?_)
    by_cases hξ' : ξ' ∈ B
    · simp only [dq, gradOn, indicator_of_mem hξ']
      have hdiff := ((hg_smooth ξ' hξ').differentiable one_ne_zero).differentiableAt (x := x)
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single l (1 : ℝ))
          (EuclideanSpace.single l (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single l 1)).const_add x
      have hf : HasFDerivAt (g ξ') (InnerProductSpace.toDual ℝ _ (gradient (g ξ') x))
          (x + (0 : ℝ) • EuclideanSpace.single l (1 : ℝ)) := by
        rw [zero_smul, add_zero]; exact hdiff.hasGradientAt.hasFDerivAt
      have hcomp : HasDerivAt (fun t : ℝ ↦ g ξ' (x + t • EuclideanSpace.single l (1 : ℝ)))
          ((gradient (g ξ') x).ofLp l) 0 := by
        simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply,
          EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] using
          HasFDerivAt.comp_hasDerivAt 0 hf hline
      have ht_lim : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          (Eventually.of_forall fun k ↦ inv_ne_zero (by positivity))
      exact ((hasDerivAt_iff_tendsto_slope_zero.1 hcomp).comp ht_lim).congr fun k ↦ by
        simp [Function.comp_apply, smul_eq_mul, inv_inv]
    · simp [dq, gradOn, indicator_of_notMem hξ']
  · by_cases hξ' : ξ' ∈ B
    · rw [show gradOn B g l ξ' = fun x ↦ (gradient (g ξ') x).ofLp l from
        funext fun x ↦ by simp [gradOn, indicator_of_mem hξ']]
      exact (PiLp.continuous_apply 2 _ l).comp <| (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
          (contDiff_one_iff_fderiv.1 (hg_smooth ξ' hξ')).2
    · rw [show gradOn B g l ξ' = fun _ ↦ 0 from
        funext fun x ↦ by simp [gradOn, indicator_of_notMem hξ']]; exact continuous_const
omit [MeasurableSpace Ξ] in
private lemma gradOn_dom_l {μ : MeasureTheory.Measure Ω} {B : Set Ξ}
    {g : Ξ → EuclideanSpace ℝ (Fin n) → ℝ} {ξ₀ : Ω → Ξ} (hgrad_dom : ∀ x, ∃ r > 0, ∃ L : Ξ → ℝ,
      MeasureTheory.Integrable (fun ω ↦ L (ξ₀ ω)) μ ∧
        ∀ ξ' ∈ B, ∀ y ∈ Metric.ball x r, ‖gradient (g ξ') y‖ ≤ L ξ') (l : Fin n) (x) :
    ∃ r > 0, ∃ M : Ξ → ℝ, MeasureTheory.Integrable (fun ω ↦ M (ξ₀ ω)) μ ∧
      ∀ ξ', ∀ y ∈ Metric.ball x r, |gradOn B g l ξ' y| ≤ M ξ' := by
  obtain ⟨r, hr, L, hL_int, hL_bd⟩ := hgrad_dom x
  refine ⟨r, hr, fun ξ' ↦ |L ξ'|, hL_int.abs, fun ξ' y hy ↦ ?_⟩; by_cases hξ' : ξ' ∈ B
  · simp only [gradOn, indicator_of_mem hξ']
    exact le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient (g ξ') y) l)
      ((hL_bd ξ' hξ' y hy).trans (le_abs_self _))
  · simp [gradOn, indicator_of_notMem hξ']
/-- Differentiation under the integral sign and `C¹` smoothness of `expectationCoord` when `g ξ'`
is `C¹` smooth on a full-measure set `B` with locally `L¹`-dominated gradients. -/
theorem contDiff_expectationCoord_of_ae (μ : MeasureTheory.Measure Ω)
    {B : Set Ξ} {g : Ξ → EuclideanSpace ℝ (Fin n) → ℝ} {ξ₀ : Ω → Ξ} (hξ₀ : AEMeasurable ξ₀ μ)
    (hB_meas : MeasurableSet B) (hB_ae : ∀ᵐ ω ∂μ, ξ₀ ω ∈ B)
    (hg_meas : ∀ x, Measurable (fun ξ' ↦ g ξ' x))
    (h_int_pt : ∀ x, MeasureTheory.Integrable (fun ω ↦ g (ξ₀ ω) x) μ)
    (hg_smooth : ∀ ξ' ∈ B, ContDiff ℝ 1 (g ξ'))
    (hgrad_dom : ∀ x : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∃ L : Ξ → ℝ,
      MeasureTheory.Integrable (fun ω ↦ L (ξ₀ ω)) μ ∧
        ∀ ξ' ∈ B, ∀ y ∈ Metric.ball x r, ‖gradient (g ξ') y‖ ≤ L ξ') :
    ContDiff ℝ 1 (expectationCoord μ g ξ₀) ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (l : Fin n),
      (gradient (expectationCoord μ g ξ₀) x).ofLp l =
        ∫ ω, B.indicator (fun ξ' ↦ (gradient (g ξ') x).ofLp l) (ξ₀ ω) ∂μ := by
  have hgrad_cont_int : ∀ l : Fin n, Continuous (expectationCoord μ (gradOn B g l) ξ₀) ∧
      ∀ x, MeasureTheory.Integrable (fun ω ↦ gradOn B g l (ξ₀ ω) x) μ := fun l ↦
    continuous_expectationCoord μ hξ₀ (gradOn_props hB_meas hg_meas hg_smooth l).1
      (gradOn_props hB_meas hg_meas hg_smooth l).2 (gradOn_dom_l hgrad_dom l)
  let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    WithLp.toLp 2 fun l : Fin n ↦ expectationCoord μ (gradOn B g l) ξ₀ x
  have hhas_grad : ∀ x₀ : EuclideanSpace ℝ (Fin n),
      HasGradientAt (expectationCoord μ g ξ₀) (V x₀) x₀ := fun x₀ ↦ by
    obtain ⟨r, hr, L, hL_int, hL_bd⟩ := hgrad_dom x₀
    let vecΩ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      WithLp.toLp 2 fun l : Fin n ↦ gradOn B g l (ξ₀ ω) x₀
    let F' : Ω → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := fun ω ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (vecΩ ω)
    have hvec_int : MeasureTheory.Integrable vecΩ μ := by
      rw [show vecΩ = fun ω ↦ ∑ l : Fin n, gradOn B g l (ξ₀ ω) x₀ •
        EuclideanSpace.single l (1 : ℝ) by ext ω l; simp [vecΩ, Pi.single_apply]]
      have hfin : ∀ s : Finset (Fin n), MeasureTheory.Integrable
          (fun ω ↦ ∑ l ∈ s, gradOn B g l (ξ₀ ω) x₀ • EuclideanSpace.single l (1 : ℝ)) μ :=
        fun s ↦ by
          classical induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]; exact (((hgrad_cont_int a).2 x₀).smul_const _).add ih
      exact hfin Finset.univ
    have hdiff_int := hasFDerivAt_integral_of_dominated_loc_of_lip' (s := Metric.ball x₀ r)
      (F := fun x ω ↦ g (ξ₀ ω) x) (F' := F') (bound := fun ω ↦ |L (ξ₀ ω)|)
      (Metric.ball_mem_nhds x₀ hr)
      (fun x _ ↦ (hg_meas x).aestronglyMeasurable.comp_aemeasurable hξ₀) (h_int_pt x₀)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp_aestronglyMeasurable
        hvec_int.aestronglyMeasurable)
      (hB_ae.mono fun ω hω x hx ↦ by
        have hdf : ∀ y ∈ Metric.ball x₀ r, DifferentiableAt ℝ (g (ξ₀ ω)) y :=
          fun y _ ↦ ((hg_smooth (ξ₀ ω) hω).differentiable one_ne_zero).differentiableAt
        have hbd : ∀ y ∈ Metric.ball x₀ r, ‖fderiv ℝ (g (ξ₀ ω)) y‖ ≤ |L (ξ₀ ω)| := fun y hy ↦ by
          rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
          exact (hL_bd (ξ₀ ω) hω y hy).trans (le_abs_self _)
        exact Convex.norm_image_sub_le_of_norm_fderiv_le hdf hbd (convex_ball x₀ r)
          (Metric.mem_ball_self hr) hx) hL_int.abs
      (hB_ae.mono fun ω hω ↦ by
        have hvec_eq : vecΩ ω = gradient (g (ξ₀ ω)) x₀ := by
          ext l; simp [vecΩ, gradOn, indicator_of_mem hω]
        rw [show F' ω = fderiv ℝ (g (ξ₀ ω)) x₀ by dsimp [F']; rw [hvec_eq, toDual_gradient]]
        exact (((hg_smooth (ξ₀ ω) hω).differentiable one_ne_zero).differentiableAt).hasFDerivAt)
    have hint_vec : ∫ ω, vecΩ ω ∂μ = V x₀ := by
      ext l; simpa [vecΩ, V, expectationCoord_def] using
        (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj l) hvec_int).symm
    let toDualLI := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearIsometry
    have hc := ContinuousLinearMap.integral_comp_comm toDualLI.toContinuousLinearMap hvec_int
    dsimp only [F', toDualLI, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry] at hc
    rw [hint_vec] at hc; rw [hasGradientAt_iff_hasFDerivAt, ← hc]; exact hdiff_int.2
  have hgrad_eq : gradient (expectationCoord μ g ξ₀) = V := funext fun x ↦ (hhas_grad x).gradient
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun x ↦ (hhas_grad x).differentiableAt, ?_⟩,
    fun x l ↦ by rw [hgrad_eq]; rfl⟩
  rw [show fderiv ℝ (expectationCoord μ g ξ₀) =
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) ∘ V by
      ext x : 1; rw [← toDual_gradient, hgrad_eq]; rfl]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun l ↦ (hgrad_cont_int l).1))
/-- Almost sure coordinate subdifferential stability (`IsCoordSubdiffStable`) of sample average
approximations when `g ξ'` is `C¹` smooth on a measurable set `B` of probability `1` with locally
`L¹`-dominated gradients. -/
theorem saa_ae_isCoordSubdiffStable_of_contDiffOn (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {B : Set Ξ} {g : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} (h_indep : Pairwise (Function.onFun (ProbabilityTheory.IndepFun · · μ) ξ))
    (h_ident : ∀ j, ProbabilityTheory.IdentDistrib (ξ j) (ξ 0) μ μ) (hB_meas : MeasurableSet B)
    (hB_prob : μ (ξ 0 ⁻¹' B) = 1) (hg_meas : ∀ x, Measurable (fun ξ' ↦ g ξ' x))
    (hg_cont : ∀ ξ', Continuous (g ξ')) (h_dom : ∀ x : EuclideanSpace ℝ (Fin n), ∃ r > 0,
      ∃ M : Ξ → ℝ, MeasureTheory.Integrable (fun ω ↦ M (ξ 0 ω)) μ ∧
        ∀ ξ', ∀ y ∈ Metric.ball x r, |g ξ' y| ≤ M ξ') (hg_smooth : ∀ ξ' ∈ B, ContDiff ℝ 1 (g ξ'))
    (hgrad_dom : ∀ x : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∃ L : Ξ → ℝ,
      MeasureTheory.Integrable (fun ω ↦ L (ξ 0 ω)) μ ∧
        ∀ ξ' ∈ B, ∀ y ∈ Metric.ball x r, ‖gradient (g ξ') y‖ ≤ L ξ') :
    ∀ᵐ ω ∂μ, ∀ (XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))) (X : Set (EuclideanSpace ℝ (Fin n))),
      IsCoordSubdiffStable XSeq X (saaCoord g ξ ω) (expectationCoord μ g (ξ 0)) := by
  have hae_B_all : ∀ᵐ ω ∂μ, ∀ j : ℕ, ξ j ω ∈ B := MeasureTheory.ae_all_iff.2 fun j ↦ by
    have hprob_j : μ (ξ j ⁻¹' B) = 1 := ((h_ident j).measure_mem_eq hB_meas).trans hB_prob
    rw [MeasureTheory.ae_iff]; change μ (ξ j ⁻¹' B)ᶜ = 0
    rw [MeasureTheory.measure_compl₀ ((h_ident j).aemeasurable_fst.nullMeasurable hB_meas)
      (MeasureTheory.measure_ne_top μ _), MeasureTheory.IsProbabilityMeasure.measure_univ,
      hprob_j, tsub_self]
  have hξ0_ae : AEMeasurable (ξ 0) μ := (h_ident 0).aemeasurable_fst
  obtain ⟨_, hint_pt⟩ := continuous_expectationCoord μ hξ0_ae hg_meas hg_cont h_dom
  obtain ⟨hexp_cd, hexp_grad⟩ := contDiff_expectationCoord_of_ae μ hξ0_ae hB_meas
    (hae_B_all.mono fun ω hω ↦ hω 0) hg_meas hint_pt hg_smooth hgrad_dom
  have hae_grad : ∀ᵐ ω ∂μ, ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n))
      (xSeq : ℕ → EuclideanSpace ℝ (Fin n)), Tendsto xSeq atTop (𝓝 x) →
        Tendsto (fun ν ↦ saaCoord (gradOn B g l) ξ ω ν (xSeq ν)) atTop
          (𝓝 (expectationCoord μ (gradOn B g l) (ξ 0) x)) := MeasureTheory.ae_all_iff.2 fun l ↦
    saa_ae_forall_tendsto μ h_indep h_ident (gradOn_props hB_meas hg_meas hg_smooth l).1
      (gradOn_props hB_meas hg_meas hg_smooth l).2 (gradOn_dom_l hgrad_dom l)
  filter_upwards [hae_B_all, saa_ae_forall_tendsto μ h_indep h_ident hg_meas hg_cont h_dom,
    hae_grad] with ω hω_B hω_val hω_grad XSeq X
  have hsaa_cd : ∀ ν, ContDiff ℝ 1 (saaCoord g ξ ω ν) := fun ν ↦ by
    rw [funext (saaCoord_def g ξ ω ν)]
    exact contDiff_const.mul (ContDiff.sum fun j _ ↦ hg_smooth (ξ j ω) (hω_B j))
  have hsaa_grad : ∀ ν y (l : Fin n),
      (gradient (saaCoord g ξ ω ν) y).ofLp l = saaCoord (gradOn B g l) ξ ω ν y := fun ν y l ↦ by
    have hsum := HasFDerivAt.sum (x := y) (u := Finset.range (ν + 1)) (A := fun j z ↦ g (ξ j ω) z)
      fun j _ ↦ (((hg_smooth (ξ j ω) (hω_B j)).differentiable
        one_ne_zero).differentiableAt (x := y)).hasGradientAt.hasFDerivAt
    have hgrad_at : HasGradientAt (saaCoord g ξ ω ν)
        (((ν : ℝ) + 1)⁻¹ • ∑ j ∈ Finset.range (ν + 1), gradient (g (ξ j ω)) y) y := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul, map_sum]
      exact (hsum.const_smul (((ν : ℝ) + 1)⁻¹)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [saaCoord_def, Finset.sum_apply])
    rw [hgrad_at.gradient]; simp [saaCoord_def, gradOn, indicator_of_mem (hω_B _)]
  rw [isCoordSubdiffStable_iff_tendsto_and_tendsto_gradient_of_contDiff hsaa_cd hexp_cd]
  intro x _ xSeq _ hx_lim; refine ⟨hω_val x xSeq hx_lim, ((PiLp.continuous_toLp 2
    (fun _ : Fin n ↦ ℝ)).tendsto (gradient (expectationCoord μ g (ξ 0)) x).ofLp).comp
      (tendsto_pi_nhds.2 fun l ↦ ?_)⟩
  have hl := hω_grad l x xSeq hx_lim; dsimp only [expectationCoord, gradOn] at hl
  rw [← hexp_grad x l] at hl; exact hl.congr fun ν ↦ (hsaa_grad ν (xSeq ν) l).symm
/-- Specialization of `saa_ae_isCoordSubdiffStable_of_contDiffOn` when `g ξ'` is `C¹` smooth for
every `ξ' : Ξ`. -/
theorem saa_ae_isCoordSubdiffStable_of_contDiff (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {g : Ξ → EuclideanSpace ℝ (Fin n) → ℝ} {ξ : ℕ → Ω → Ξ}
    (h_indep : Pairwise (Function.onFun (ProbabilityTheory.IndepFun · · μ) ξ))
    (h_ident : ∀ j, ProbabilityTheory.IdentDistrib (ξ j) (ξ 0) μ μ)
    (hg_meas : ∀ x, Measurable (fun ξ' ↦ g ξ' x)) (h_dom : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ r > 0, ∃ M : Ξ → ℝ, MeasureTheory.Integrable (fun ω ↦ M (ξ 0 ω)) μ ∧
        ∀ ξ', ∀ y ∈ Metric.ball x r, |g ξ' y| ≤ M ξ') (hg_smooth : ∀ ξ', ContDiff ℝ 1 (g ξ'))
    (hgrad_dom : ∀ x : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∃ L : Ξ → ℝ,
      MeasureTheory.Integrable (fun ω ↦ L (ξ 0 ω)) μ ∧
        ∀ ξ', ∀ y ∈ Metric.ball x r, ‖gradient (g ξ') y‖ ≤ L ξ') :
    ∀ᵐ ω ∂μ, ∀ (XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))) (X : Set (EuclideanSpace ℝ (Fin n))),
      IsCoordSubdiffStable XSeq X (saaCoord g ξ ω) (expectationCoord μ g (ξ 0)) :=
  saa_ae_isCoordSubdiffStable_of_contDiffOn μ h_indep h_ident (B := Set.univ) MeasurableSet.univ
    (by simp) hg_meas (fun ξ' ↦ (hg_smooth ξ').continuous) h_dom (fun ξ' _ ↦ hg_smooth ξ')
    (fun x ↦ let ⟨r, hr, L, hL, hbd⟩ := hgrad_dom x; ⟨r, hr, L, hL, fun ξ' _ ↦ hbd ξ'⟩)
end ExpectationAndSAA
end Papers.arxiv_2201_05250
