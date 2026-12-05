module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhriti Ranjan Dolai, M. krishna,
   "Smoothness of integrated density of states of the Anderson model on Bethe lattice in high
   disorder", arXiv:2204.08660, https://arxiv.org/abs/2204.08660. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08660.FiniteVolumeDerivatives

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Finite-Volume Imaginary-Part Bound (Proposition 2.3)

Formalization of Proposition 2.3 and the uniform imaginary-part
bound on the origin-concentrated derivative term `constOriginExpectedGreenTerm` for
`arXiv:2204.08660` under standard Lean axioms.

## Main declarations

* `im_iteratedDeriv_expectedFiniteGreen_bounded`: Proposition 2.3, uniform imaginary-part bound
  on finite-volume derivatives.
* `Papers.arxiv_2204_08660.constOriginExpectedGreenTerm`,
  `Papers.arxiv_2204_08660.constOriginExpectedGreenTerm_def`,
  `Papers.arxiv_2204_08660.im_constOriginExpectedGreenTerm_le`: volume-independent imaginary-part
  bound on the single-site origin term in the energy-shift derivative expansion.

## Source correspondence

* Section 2 of `main.tex` (Proposition 2.3
  ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08660

open MeasureTheory Complex Filter Set Topology
open scoped ENNReal InnerProductSpace Real

/-! ### Proposition 2.3 -/

section Proposition23

private lemma integral_cauchyReal_im_abs_le {lam : ℝ} (hlam : 0 < lam) (h : ℝ → ℝ)
    (hc : Continuous h) (hs : HasCompactSupport h) {a : ℂ} (ha : a.im < 0) :
    |(∫ t : ℝ, ((lam : ℂ) * (t : ℂ) + a)⁻¹ * (h t : ℂ)).im| ≤
      (sSup (Set.range fun t : ℝ ↦ |h t|)) * (Real.pi / lam) := by
  let B : ℝ := -a.im
  have hB : 0 < B := neg_pos.mpr ha
  have hne : ∀ t : ℝ, (lam : ℂ) * (t : ℂ) + a ≠ 0 := fun t h0 ↦ by
    have him : ((lam : ℂ) * (t : ℂ) + a).im = 0 := by simp [h0]
    rw [Complex.add_im, ← Complex.ofReal_mul, Complex.ofReal_im, zero_add] at him
    linarith
  have hcont_inv : Continuous fun t : ℝ ↦ ((lam : ℂ) * (t : ℂ) + a)⁻¹ :=
    Continuous.inv₀ ((continuous_const.mul Complex.continuous_ofReal).add continuous_const) hne
  have hint : Integrable (fun t : ℝ ↦ ((lam : ℂ) * (t : ℂ) + a)⁻¹ * (h t : ℂ)) volume :=
    (hcont_inv.mul (Complex.continuous_ofReal.comp hc)).integrable_of_hasCompactSupport
      (hs.comp_left Complex.ofReal_zero).mul_left
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
  simp only [Complex.imCLM_apply]
  have him_eq : ∀ t : ℝ, (((lam : ℂ) * (t : ℂ) + a)⁻¹ * (h t : ℂ)).im =
      (B / ((lam * t + a.re) ^ 2 + B ^ 2)) * h t := fun t ↦ by
    have hre : ((lam : ℂ) * (t : ℂ) + a).re = lam * t + a.re := by
      rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    have him : ((lam : ℂ) * (t : ℂ) + a).im = a.im := by
      rw [Complex.add_im, ← Complex.ofReal_mul, Complex.ofReal_im, zero_add]
    have hnormSq : Complex.normSq ((lam : ℂ) * (t : ℂ) + a) = (lam * t + a.re) ^ 2 + B ^ 2 := by
      rw [Complex.normSq_apply, hre, him]
      dsimp only [B]
      ring
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.inv_im, hnormSq, him]
  simp_rw [him_eq]
  obtain ⟨R_h, hRh⟩ := hs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -R_h) (b := R_h)).exists_bound_of_continuousOn
    hc.continuousOn
  have hbdd_range : BddAbove (Set.range fun t : ℝ ↦ |h t|) := by
    refine ⟨max M₀ 0, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : t ∈ Set.Icc (-R_h) R_h
    · exact (Real.norm_eq_abs _ ▸ hM₀ t ht).trans (le_max_left _ _)
    · have hz : h t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        ht (by simpa [Real.closedBall_eq_Icc] using hRh hm)
      simp [hz]
  let H_sup : ℝ := sSup (Set.range fun t : ℝ ↦ |h t|)
  have hH_le : ∀ t : ℝ, |h t| ≤ H_sup := fun t ↦ le_csSup hbdd_range ⟨t, rfl⟩
  have hint_cauchy : Integrable (fun t : ℝ ↦ B / ((lam * t + a.re) ^ 2 + B ^ 2)) volume := by
    have h0 : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    have h1 : Integrable (fun u : ℝ ↦ B⁻¹ * (1 + (u / B) ^ 2)⁻¹) volume :=
      ((h0.comp_div hB.ne').const_mul B⁻¹).congr (ae_of_all _ fun u ↦ rfl)
    have h2 : Integrable (fun t : ℝ ↦ B⁻¹ * (1 + ((lam * t + a.re) / B) ^ 2)⁻¹) volume :=
      (h1.comp_add_right a.re).comp_mul_left' hlam.ne'
    refine h2.congr (ae_of_all _ fun t ↦ ?_)
    have hBne : B ≠ 0 := hB.ne'
    field_simp [hBne]
    ring
  have h_abs_int :
      |∫ t : ℝ, (B / ((lam * t + a.re) ^ 2 + B ^ 2)) * h t| ≤
        ∫ t : ℝ, H_sup * (B / ((lam * t + a.re) ^ 2 + B ^ 2)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ?_ (hint_cauchy.const_mul H_sup) fun t ↦ ?_
    · exact (hint_cauchy.const_mul H_sup).mono'
        (Continuous.aestronglyMeasurable
          (((Continuous.div continuous_const
            (((continuous_const.mul continuous_id).add continuous_const).pow 2 |>.add
              continuous_const) fun s ↦ by
                have hs : 0 < (lam * s + a.re) ^ 2 + B ^ 2 := by positivity
                exact hs.ne').mul hc).norm))
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
            Real.norm_of_nonneg (div_nonneg hB.le (by positivity)), Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hH_le t) (div_nonneg hB.le (by positivity)))
    · rw [norm_mul, Real.norm_of_nonneg (div_nonneg hB.le (by positivity)),
        Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hH_le t) (div_nonneg hB.le (by positivity))
  have hcauchy_val : ∫ t : ℝ, B / ((lam * t + a.re) ^ 2 + B ^ 2) = Real.pi / lam := by
    have hstep1 : (fun t : ℝ ↦ B / ((lam * t + a.re) ^ 2 + B ^ 2)) =
        fun t : ℝ ↦ B⁻¹ * (1 + ((lam * t + a.re) / B) ^ 2)⁻¹ := by
      ext t
      have hBne : B ≠ 0 := hB.ne'
      field_simp [hBne]
      ring
    rw [hstep1, integral_const_mul,
      Measure.integral_comp_mul_left (fun s : ℝ ↦ (1 + ((s + a.re) / B) ^ 2)⁻¹) lam,
      smul_eq_mul, abs_of_pos (inv_pos.mpr hlam),
      integral_add_right_eq_self (fun s : ℝ ↦ (1 + (s / B) ^ 2)⁻¹) a.re,
      Measure.integral_comp_div (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) B,
      smul_eq_mul, abs_of_pos hB, integral_univ_inv_one_add_sq]
    field_simp [hB.ne', hlam.ne']
  calc |∫ t : ℝ, (B / ((lam * t + a.re) ^ 2 + B ^ 2)) * h t|
      ≤ ∫ t : ℝ, H_sup * (B / ((lam * t + a.re) ^ 2 + B ^ 2)) := h_abs_int
    _ = H_sup * ∫ t : ℝ, B / ((lam * t + a.re) ^ 2 + B ^ 2) := integral_const_mul _ _
    _ = H_sup * (Real.pi / lam) := by rw [hcauchy_val]

private lemma finiteGreenOfTuple_split_origin {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (M : ℕ) (x : ↥(ballVertices G origin M) → ℝ) {z : ℂ} (hz : 0 < z.im) :
    let v₀ : ↥(ballVertices G origin M) := ⟨origin, self_mem_ballVertices G origin M⟩
    ⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
        (greenOp (finiteAndersonOpOfTuple G hd origin lam M x) z
          (ballRestriction G origin M (delta B origin)))⟫_ℂ =
      ((lam : ℂ) * (x v₀ : ℂ) +
        (⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam M (Function.update x v₀ 0)) z
            (ballRestriction G origin M (delta B origin)))⟫_ℂ)⁻¹)⁻¹ := by
  intro v₀
  let ω : B → ℝ := fun b ↦ if hb : b ∈ ballVertices G origin M then x ⟨b, hb⟩ else 0
  have hω_up : (ballVertices G origin M).restrict (Function.update ω origin 0) =
      Function.update x v₀ 0 := by
    ext ⟨b, hb⟩
    change Function.update ω origin 0 b = Function.update x v₀ 0 ⟨b, hb⟩
    by_cases hbo : b = origin
    · subst hbo
      change Function.update ω b 0 b = Function.update x v₀ 0 v₀
      rw [Function.update_self, Function.update_self]
    · have hne : (⟨b, hb⟩ : ↥(ballVertices G origin M)) ≠ v₀ := fun h ↦
        hbo (congrArg Subtype.val h)
      simp [ω, hb, hbo, hne]
  have hω_upt : (ballVertices G origin M).restrict (Function.update ω origin (x v₀)) = x := by
    ext ⟨b, hb⟩
    change Function.update ω origin (x v₀) b = x ⟨b, hb⟩
    by_cases hbo : b = origin
    · subst hbo
      change Function.update ω b (x v₀) b = x v₀
      rw [Function.update_self]
    · simp [ω, hb, hbo]
  have h1 := finiteGreen_update_origin_eq G hd origin lam M ω (x v₀) hz
  rw [finiteGreen_eq_ofTuple, hω_upt] at h1
  rw [finiteGreen_eq_ofTuple, hω_up] at h1
  exact h1

private lemma im_integral_prod_origin_slice_le {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) {lam : ℝ}
    (hlam : 0 < lam) {g : ℝ → ℝ} {m : ℕ} (hg_smooth : ContDiff ℝ m g)
    (hg_supp : HasCompactSupport g) (M : ℕ) {k₀ : ℕ} (hk₀ : k₀ ≤ m)
    (hrest : ↥(ballVertices G origin M) → ℕ) (hrest_le : ∀ v, hrest v ≤ m)
    {B_g : ℝ} (hBg_le : ∀ k ≤ m, ∀ t : ℝ, |iteratedDeriv k g t| ≤ B_g) (I_rest : ℝ)
    (hI_le : ∀ v : ↥(ballVertices G origin M), v.1 ≠ origin →
      ∫ t : ℝ, |iteratedDeriv (hrest v) g t| ≤ I_rest)
    {z : ℂ} (hz : 0 < z.im) :
    |(∫ x : ↥(ballVertices G origin M) → ℝ,
        ⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam M x) z
            (ballRestriction G origin M (delta B origin)))⟫_ℂ *
          ((iteratedDeriv k₀ g (x ⟨origin, self_mem_ballVertices G origin M⟩) : ℝ) : ℂ) *
          ∏ v ∈ (Finset.univ : Finset ↥(ballVertices G origin M)).erase
            ⟨origin, self_mem_ballVertices G origin M⟩,
            ((iteratedDeriv (hrest v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume)).im| ≤
      B_g * (Real.pi / lam) * I_rest ^ (Fintype.card ↥(ballVertices G origin M) - 1) := by
  let ι := ↥(ballVertices G origin M)
  let v₀ : ι := ⟨origin, self_mem_ballVertices G origin M⟩
  let ι' := {v : ι // v ≠ v₀}
  let e_homeo := Homeomorph.piSplitAt (ι := ι) v₀ (fun _ : ι ↦ ℝ)
  let e_eqv := Equiv.piSplitAt v₀ (fun _ : ι ↦ ℝ)
  let e : (ι → ℝ) ≃ᵐ ℝ × (ι' → ℝ) :=
    { toEquiv := e_eqv
      measurable_toFun := e_homeo.continuous.measurable
      measurable_invFun := e_homeo.symm.continuous.measurable }
  have he_symm_v₀ : ∀ q : ℝ × (ι' → ℝ), e.symm q v₀ = q.1 := fun q ↦ by
    change e_eqv.symm q v₀ = q.1; simp [e_eqv]
  have he_symm_ne : ∀ (q : ℝ × (ι' → ℝ)) (v : ι) (hv : v ≠ v₀),
      e.symm q v = q.2 ⟨v, hv⟩ := fun q v hv ↦ by
    change e_eqv.symm q v = q.2 ⟨v, hv⟩; simp [e_eqv, hv]
  have hmp : MeasurePreserving e (Measure.pi fun _ : ι ↦ (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : ι' ↦ (volume : Measure ℝ))) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ (volume : Measure ℝ)) v₀
  let h₀ : ℝ → ℝ := iteratedDeriv k₀ g
  have hh₀_cont : Continuous h₀ :=
    hg_smooth.continuous_iteratedDeriv k₀ (by exact_mod_cast hk₀)
  have hh₀_supp : HasCompactSupport h₀ := hasCompactSupport_iteratedDeriv hg_supp k₀
  have hh₀_int : Integrable h₀ volume := hh₀_cont.integrable_of_hasCompactSupport hh₀_supp
  have hR_int : ∀ v : ι', Integrable (fun t : ℝ ↦ iteratedDeriv (hrest v.1) g t) volume :=
    fun v ↦ (hg_smooth.continuous_iteratedDeriv (hrest v.1) (by
      exact_mod_cast hrest_le v.1)).integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv hg_supp _)
  let G_fn : (ι → ℝ) → ℂ := fun x ↦
    ⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam M x) z
        (ballRestriction G origin M (delta B origin)))⟫_ℂ
  let F_split : ℝ × (ι' → ℝ) → ℂ := fun q ↦
    G_fn (e.symm q) *
      ((h₀ q.1 : ℂ) * ∏ v : ι', ((iteratedDeriv (hrest v.1) g (q.2 v) : ℝ) : ℂ))
  have hprod_erase_eq : ∀ q : ℝ × (ι' → ℝ),
      ∏ v ∈ Finset.univ.erase v₀, ((iteratedDeriv (hrest v) g (e.symm q v) : ℝ) : ℂ) =
        ∏ v : ι', ((iteratedDeriv (hrest v.1) g (q.2 v) : ℝ) : ℂ) := fun q ↦ by
    rw [← Finset.prod_coe_sort (Finset.univ.erase v₀)]
    refine Fintype.prod_equiv
      (Equiv.subtypeEquivRight fun v ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ v)))
      _ _ fun v ↦ ?_
    rw [he_symm_ne q v.1 (Finset.mem_erase.mp v.2).1]
    rfl
  have hF_int : Integrable F_split
      ((volume : Measure ℝ).prod (Measure.pi fun _ : ι' ↦ volume)) := by
    let fac : ι → ℝ → ℝ := fun v t ↦ if v = v₀ then h₀ t else iteratedDeriv (hrest v) g t
    have hfac_int : ∀ v : ι, Integrable (fac v) volume := fun v ↦ by
      by_cases hv : v = v₀
      · subst hv; simpa [fac] using hh₀_int
      · simpa [fac, hv] using hR_int ⟨v, hv⟩
    have hG_int : Integrable (fun x : ι → ℝ ↦ G_fn x * ∏ v : ι, (fac v (x v) : ℂ))
        (Measure.pi fun _ ↦ volume) :=
      (integrable_density_prod fac hfac_int).bdd_mul
        ((continuous_finiteGreen_ofTuple G hd origin lam M hz.ne' origin
          origin).measurable.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ norm_greenOp_finiteAndersonOpOfTuple_le G hd origin lam M x hz.ne')
    refine (hmp.symm.integrable_comp_of_integrable hG_int).congr (ae_of_all _ fun q ↦ ?_)
    have hprod_f : ∏ v : ι, (fac v (e.symm q v) : ℂ) =
        (h₀ q.1 : ℂ) * ∏ v : ι', ((iteratedDeriv (hrest v.1) g (q.2 v) : ℝ) : ℂ) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀), he_symm_v₀ q]
      simp only [fac, ↓reduceIte]
      congr 1
      rw [← Finset.prod_coe_sort (Finset.univ.erase v₀)]
      refine Fintype.prod_equiv
        (Equiv.subtypeEquivRight fun v ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ v)))
        _ _ fun v ↦ ?_
      have hv_ne : v.1 ≠ v₀ := (Finset.mem_erase.mp v.2).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv_ne), he_symm_ne q v.1 hv_ne]
      rfl
    change G_fn (e.symm q) * ∏ v : ι, (fac v (e.symm q v) : ℂ) = F_split q
    dsimp only [F_split]
    rw [hprod_f]
  have he_eq :
      ∫ x : ι → ℝ, G_fn x * (h₀ (x v₀) : ℂ) *
          ∏ v ∈ Finset.univ.erase v₀, ((iteratedDeriv (hrest v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) =
        ∫ q : ℝ × (ι' → ℝ), F_split q
          ∂((volume : Measure ℝ).prod (Measure.pi fun _ : ι' ↦ volume)) := by
    have hcomp := (hmp.symm.integral_comp' (g := fun x : ι → ℝ ↦ G_fn x * (h₀ (x v₀) : ℂ) *
      ∏ v ∈ Finset.univ.erase v₀, ((iteratedDeriv (hrest v) g (x v) : ℝ) : ℂ))).symm
    rw [hcomp]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    change G_fn (e.symm q) * (h₀ (e.symm q v₀) : ℂ) *
      ∏ v ∈ Finset.univ.erase v₀, ((iteratedDeriv (hrest v) g (e.symm q v) : ℝ) : ℂ) = F_split q
    rw [he_symm_v₀ q, hprod_erase_eq q, mul_assoc]
  rw [he_eq, integral_prod_symm _ hF_int]
  let inner_im : (ι' → ℝ) → ℝ := fun y ↦ (∫ t : ℝ, G_fn (e.symm (t, y)) * (h₀ t : ℂ)).im
  have h_outer_eq : (∫ y : ι' → ℝ, (∫ t : ℝ, F_split (t, y))
      ∂(Measure.pi fun _ : ι' ↦ volume)).im =
      ∫ y : ι' → ℝ, inner_im y * ∏ v : ι', iteratedDeriv (hrest v.1) g (y v)
        ∂(Measure.pi fun _ : ι' ↦ volume) := by
    have hint_y : Integrable (fun y : ι' → ℝ ↦ ∫ t : ℝ, F_split (t, y))
        (Measure.pi fun _ : ι' ↦ volume) := hF_int.integral_prod_right
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_y]
    simp only [Complex.imCLM_apply]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    let c : ℂ := ((∏ v : ι', iteratedDeriv (hrest v.1) g (y v) : ℝ) : ℂ)
    have hmul_c : (fun t : ℝ ↦ F_split (t, y)) =
        fun t ↦ (G_fn (e.symm (t, y)) * (h₀ t : ℂ)) * c := by
      ext t; dsimp only [F_split, c]; push_cast; ring
    change (∫ t : ℝ, F_split (t, y)).im = inner_im y * ∏ v : ι', iteratedDeriv (hrest v.1) g (y v)
    rw [hmul_c, integral_mul_const, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add]
  have hinner_le : ∀ y : ι' → ℝ, |inner_im y| ≤ B_g * (Real.pi / lam) := fun y ↦ by
    let x₀ : ι → ℝ := Function.update (e.symm (0, y)) v₀ 0
    let a : ℂ := (G_fn x₀)⁻¹
    have ha_im : a.im < 0 := by
      let ω₀ : B → ℝ := fun b ↦ if hb : b ∈ ballVertices G origin M then x₀ ⟨b, hb⟩ else 0
      have hω₀_res : (ballVertices G origin M).restrict ω₀ = x₀ := by
        ext ⟨b, hb⟩; simp [ω₀, hb]
      have him := im_inv_finiteGreen_diag_lt_zero G hd origin lam M ω₀
        (self_mem_ballVertices G origin M) hz
      rwa [finiteGreen_eq_ofTuple, hω₀_res] at him
    have hG_t : ∀ t : ℝ, G_fn (e.symm (t, y)) = ((lam : ℂ) * (t : ℂ) + a)⁻¹ := fun t ↦ by
      have hsplit := finiteGreenOfTuple_split_origin G hd origin lam M (e.symm (t, y)) hz
      have he_up : Function.update (e.symm (t, y)) v₀ 0 = x₀ := by
        ext v
        by_cases hv : v = v₀
        · subst hv; simp [x₀]
        · simp only [x₀, Function.update_of_ne hv]
          rw [he_symm_ne (t, y) v hv, he_symm_ne (0, y) v hv]
      dsimp only [G_fn, a]
      rw [hsplit, he_symm_v₀ (t, y), he_up]
    have him_bound := integral_cauchyReal_im_abs_le hlam h₀ hh₀_cont hh₀_supp ha_im
    have hsup_le : sSup (Set.range fun t : ℝ ↦ |h₀ t|) ≤ B_g := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      exact hBg_le _ hk₀ t
    dsimp only [inner_im]
    simp_rw [hG_t]
    exact him_bound.trans (mul_le_mul_of_nonneg_right hsup_le (div_nonneg Real.pi_pos.le hlam.le))
  have hint_prod_abs : Integrable (fun y : ι' → ℝ ↦
      ∏ v : ι', |iteratedDeriv (hrest v.1) g (y v)|) (Measure.pi fun _ : ι' ↦ volume) :=
    Integrable.fintype_prod fun v : ι' ↦ (hR_int v).abs
  have hprod_int_le : ∫ y : ι' → ℝ, ∏ v : ι', |iteratedDeriv (hrest v.1) g (y v)|
      ∂(Measure.pi fun _ ↦ volume) ≤ I_rest ^ (Fintype.card ι - 1) := by
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (fun v : ι' ↦ fun t : ℝ ↦ |iteratedDeriv (hrest v.1) g t|)
      (μ := fun _ : ι' ↦ (volume : Measure ℝ))]
    have hcard_eq : Fintype.card ι' = Fintype.card ι - 1 := by
      have hcomp := Fintype.card_subtype_compl (fun v : ι ↦ v = v₀)
      have huniq : Fintype.card {v : ι // v = v₀} = 1 := Fintype.card_unique
      rw [huniq] at hcomp
      exact hcomp
    calc ∏ v : ι', ∫ t : ℝ, |iteratedDeriv (hrest v.1) g t|
        ≤ ∏ _v : ι', I_rest :=
          Finset.prod_le_prod₀ (fun v _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun v _ ↦
            hI_le v.1 fun h ↦ v.2 (Subtype.ext h)
      _ = I_rest ^ Fintype.card ι' := by simp
      _ = I_rest ^ (Fintype.card ι - 1) := by rw [hcard_eq]
  have houter_int : Integrable (fun y : ι' → ℝ ↦
      inner_im y * ∏ v : ι', iteratedDeriv (hrest v.1) g (y v))
      (Measure.pi fun _ : ι' ↦ volume) := by
    refine hF_int.integral_prod_right.im.congr (ae_of_all _ fun y ↦ ?_)
    let c : ℂ := ((∏ v : ι', iteratedDeriv (hrest v.1) g (y v) : ℝ) : ℂ)
    have hmul_c : (fun t : ℝ ↦ F_split (t, y)) =
        fun t ↦ (G_fn (e.symm (t, y)) * (h₀ t : ℂ)) * c := by
      ext t; dsimp only [F_split, c]; push_cast; ring
    change (∫ t : ℝ, F_split (t, y)).im = _
    rw [hmul_c, integral_mul_const, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add]
  have hBg_nn : 0 ≤ B_g := (abs_nonneg _).trans (hBg_le 0 (Nat.zero_le m) 0)
  rw [h_outer_eq]
  calc |∫ y : ι' → ℝ, inner_im y * ∏ v : ι', iteratedDeriv (hrest v.1) g (y v)
        ∂(Measure.pi fun _ ↦ volume)|
      ≤ ∫ y : ι' → ℝ, |inner_im y * ∏ v : ι', iteratedDeriv (hrest v.1) g (y v)|
        ∂(Measure.pi fun _ ↦ volume) := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        simp only [Real.norm_eq_abs]
    _ ≤ ∫ y : ι' → ℝ, (B_g * (Real.pi / lam)) * ∏ v : ι', |iteratedDeriv (hrest v.1) g (y v)|
        ∂(Measure.pi fun _ ↦ volume) := by
        refine integral_mono houter_int.abs (hint_prod_abs.const_mul _) fun y ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_right (hinner_le y) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    _ = (B_g * (Real.pi / lam)) *
          ∫ y : ι' → ℝ, ∏ v : ι', |iteratedDeriv (hrest v.1) g (y v)|
        ∂(Measure.pi fun _ ↦ volume) := integral_const_mul _ _
    _ ≤ (B_g * (Real.pi / lam)) * I_rest ^ (Fintype.card ι - 1) :=
        mul_le_mul_of_nonneg_left hprod_int_le
          (mul_nonneg hBg_nn (div_nonneg Real.pi_pos.le hlam.le))

/-- **Proposition 2.3:** For any fixed box radius `M`, all
derivatives of order `0 ≤ ℓ ≤ p ≤ m` of `expectedFiniteGreen ... M` have uniformly bounded
imaginary part on the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem im_iteratedDeriv_expectedFiniteGreen_bounded {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B)
    {lam : ℝ} (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {m : ℕ}
    (hg_smooth : ContDiff ℝ m g) (hg_supp : HasCompactSupport g) (hg_nonneg : ∀ x : ℝ, 0 ≤ g x)
    (hμ : μ = densityMeasure g) (M : ℕ) {p : ℕ} (hp : p ≤ m) :
    ∃ C_M > 0, ∀ ℓ ≤ p, ∀ z : ℂ, 0 < z.im →
      |(iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ M) z).im| ≤ C_M := by
  let ι := ↥(ballVertices G origin M)
  let v₀ : ι := ⟨origin, self_mem_ballVertices G origin M⟩
  obtain ⟨B_g, hBg_nn, hBg_le⟩ := exists_sup_bound_iteratedDeriv hg_smooth hg_supp
  let I_max : ℝ := 1 + ∑ k ∈ Finset.range (m + 1), ∫ t : ℝ, |iteratedDeriv k g t|
  have hI_max : ∀ k ≤ m, ∫ t : ℝ, |iteratedDeriv k g t| ≤ I_max := fun k hk ↦ by
    have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hle := Finset.single_le_sum (f := fun j : ℕ ↦ ∫ t : ℝ, |iteratedDeriv j g t|)
      (fun j _ ↦ integral_nonneg fun _ ↦ abs_nonneg (iteratedDeriv j g _)) hmem
    linarith
  have hI_pos : 0 < I_max := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1), ∫ t : ℝ, |iteratedDeriv k g t| :=
      Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    linarith
  let N_card : ℕ := Fintype.card ι
  let C_term : ℝ := B_g * (Real.pi / lam) * I_max ^ (N_card - 1)
  let C_M : ℝ := 1 + ∑ ℓ ∈ Finset.range (p + 1),
    (lam⁻¹) ^ ℓ * ((N_card : ℝ) ^ ℓ * C_term)
  have hC_M_pos : 0 < C_M := by
    have hterm_nn : 0 ≤ C_term := mul_nonneg (mul_nonneg hBg_nn (div_nonneg Real.pi_pos.le hlam.le))
      (pow_nonneg hI_pos.le _)
    have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.range (p + 1),
        (lam⁻¹) ^ ℓ * ((N_card : ℝ) ^ ℓ * C_term) :=
      Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) _)
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hterm_nn)
    linarith
  refine ⟨C_M, hC_M_pos, fun ℓ hℓ z hz ↦ ?_⟩
  rw [iteratedDeriv_expectedFiniteGreen_eq G hd origin hlam hg_smooth hg_supp hg_nonneg hμ M
    (hℓ.trans hp) hz]
  have hlam_real : (((lam : ℂ)⁻¹) ^ ℓ) = (((lam⁻¹ ^ ℓ : ℝ)) : ℂ) := by push_cast; rfl
  rw [hlam_real, Complex.im_ofReal_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) _)]
  let G_fn : (ι → ℝ) → ℂ := fun x ↦
    ⟪delta B origin, (ballInclusion G origin M).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam M x) z
        (ballRestriction G origin M (delta B origin)))⟫_ℂ
  have hterm_im_le : ∀ α : Fin ℓ → ι,
      |(∫ x : ι → ℝ, G_fn x * ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume)).im| ≤ C_term := fun α ↦ by
    have hcongr : (fun x : ι → ℝ ↦
        G_fn x * ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)) =
        fun x ↦ G_fn x * ((iteratedDeriv (siteDerivCount α v₀) g (x v₀) : ℝ) : ℂ) *
          ∏ v ∈ Finset.univ.erase v₀,
            ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ) := by
      ext x
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀), mul_assoc]
    rw [hcongr]
    exact im_integral_prod_origin_slice_le G hd origin hlam hg_smooth hg_supp M
      ((siteDerivCount_le α v₀).trans (hℓ.trans hp)) (siteDerivCount α)
      (fun v ↦ (siteDerivCount_le α v).trans (hℓ.trans hp)) hBg_le I_max
      (fun v _ ↦ hI_max _ ((siteDerivCount_le α v).trans (hℓ.trans hp))) hz
  have hsum_im : |(∑ α : Fin ℓ → ι,
      ∫ x : ι → ℝ, G_fn x * ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume)).im| ≤ (N_card : ℝ) ^ ℓ * C_term := by
    rw [Complex.im_sum]
    calc |∑ α : Fin ℓ → ι, (∫ x : ι → ℝ,
          G_fn x * ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
          ∂(Measure.pi fun _ ↦ volume)).im|
        ≤ ∑ α : Fin ℓ → ι, |(∫ x : ι → ℝ,
          G_fn x * ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
          ∂(Measure.pi fun _ ↦ volume)).im| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _α : Fin ℓ → ι, C_term := Finset.sum_le_sum fun α _ ↦ hterm_im_le α
      _ = (N_card : ℝ) ^ ℓ * C_term := by simp [Fintype.card_fin, N_card]
  have hmem : ℓ ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ)
  have hsum_le := Finset.single_le_sum
    (f := fun j : ℕ ↦ (lam⁻¹) ^ j * ((N_card : ℝ) ^ j * C_term))
    (fun j _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) _)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg
        (mul_nonneg hBg_nn (div_nonneg Real.pi_pos.le hlam.le)) (pow_nonneg hI_pos.le _)))) hmem
  calc lam⁻¹ ^ ℓ * |(∑ α : Fin ℓ → ι,
        ∫ x : ι → ℝ, G_fn x * ∏ v : ι, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume)).im|
      ≤ lam⁻¹ ^ ℓ * ((N_card : ℝ) ^ ℓ * C_term) :=
        mul_le_mul_of_nonneg_left hsum_im (pow_nonneg (inv_nonneg.mpr hlam.le) _)
    _ ≤ 1 + ∑ j ∈ Finset.range (p + 1), (lam⁻¹) ^ j * ((N_card : ℝ) ^ j * C_term) := by
        linarith [hsum_le]

end Proposition23

/-! ### Uniform Imaginary-Part Bound on the Origin-Concentrated Derivative Term -/

section ConstOriginTerm

/-- The single energy-shift derivative term at level `L` and order `ℓ` in which all `ℓ`
derivatives fall on the origin vertex `origin`. -/
noncomputable def constOriginExpectedGreenTerm {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (g : ℝ → ℝ) (L ℓ : ℕ) (z : ℂ) : ℂ :=
  ((lam : ℂ)⁻¹) ^ ℓ *
    ∫ x : ↥(ballVertices G origin L) → ℝ,
      ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
        (greenOp (finiteAndersonOpOfTuple G hd origin lam L x) z
          (ballRestriction G origin L (delta B origin)))⟫_ℂ *
        ∏ v : ↥(ballVertices G origin L),
          ((iteratedDeriv (if v.1 = origin then ℓ else 0) g (x v) : ℝ) : ℂ)
      ∂(Measure.pi fun _ ↦ volume)

/-- Definitional unfolding for `constOriginExpectedGreenTerm`. -/
theorem constOriginExpectedGreenTerm_def {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (g : ℝ → ℝ) (L ℓ : ℕ) (z : ℂ) :
    constOriginExpectedGreenTerm G hd origin lam g L ℓ z =
      ((lam : ℂ)⁻¹) ^ ℓ *
        ∫ x : ↥(ballVertices G origin L) → ℝ,
          ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
            (greenOp (finiteAndersonOpOfTuple G hd origin lam L x) z
              (ballRestriction G origin L (delta B origin)))⟫_ℂ *
            ∏ v : ↥(ballVertices G origin L),
              ((iteratedDeriv (if v.1 = origin then ℓ else 0) g (x v) : ℝ) : ℂ)
          ∂(Measure.pi fun _ ↦ volume) := by
  rfl

/-- Uniform volume-independent bound on `|(constOriginExpectedGreenTerm ... L ℓ z).im|` when
`ℓ ≤ m` and `g ∈ C^m_c(ℝ)` is a probability density. -/
theorem im_constOriginExpectedGreenTerm_le {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) {lam : ℝ}
    (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {m : ℕ}
    (hg_smooth : ContDiff ℝ m g) (hg_supp : HasCompactSupport g) (hg_nonneg : ∀ x : ℝ, 0 ≤ g x)
    (hμ : μ = densityMeasure g) {ℓ : ℕ} (hℓ : ℓ ≤ m) :
    ∃ C_0 > 0, ∀ L : ℕ, ∀ z : ℂ, 0 < z.im →
      |(constOriginExpectedGreenTerm G hd origin lam g L ℓ z).im| ≤ C_0 := by
  obtain ⟨B_g, hBg_nn, hBg_le⟩ := exists_sup_bound_iteratedDeriv hg_smooth hg_supp
  let C_0 : ℝ := 1 + (lam⁻¹) ^ ℓ * (B_g * (Real.pi / lam))
  have hC0_pos : 0 < C_0 := by positivity
  have hg1 : ∫ t : ℝ, g t = 1 := by
    have h1 : ∫ x : ℝ, (1 : ℝ) ∂μ = 1 := by simp
    rw [hμ, integral_densityMeasure hg_smooth.continuous.measurable hg_nonneg] at h1
    simpa using h1
  refine ⟨C_0, hC0_pos, fun L z hz ↦ ?_⟩
  let ι := ↥(ballVertices G origin L)
  let v₀ : ι := ⟨origin, self_mem_ballVertices G origin L⟩
  let G_fn : (ι → ℝ) → ℂ := fun x ↦
    ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam L x) z
        (ballRestriction G origin L (delta B origin)))⟫_ℂ
  rw [constOriginExpectedGreenTerm_def]
  have hlam_real : (((lam : ℂ)⁻¹) ^ ℓ) = (((lam⁻¹ ^ ℓ : ℝ)) : ℂ) := by push_cast; rfl
  rw [hlam_real, Complex.im_ofReal_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) _)]
  have hcongr : (fun x : ι → ℝ ↦ G_fn x * ∏ v : ι,
      ((iteratedDeriv (if v.1 = origin then ℓ else 0) g (x v) : ℝ) : ℂ)) =
      fun x ↦ G_fn x * ((iteratedDeriv ℓ g (x v₀) : ℝ) : ℂ) *
        ∏ v ∈ Finset.univ.erase v₀, ((iteratedDeriv 0 g (x v) : ℝ) : ℂ) := by
    ext x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀), mul_assoc]
    have hv0_eq : (v₀.1 = origin) := rfl
    simp only [hv0_eq, ↓reduceIte]
    congr 2
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hne : v.1 ≠ origin := fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)
    simp [hne]
  rw [hcongr]
  have him := im_integral_prod_origin_slice_le G hd origin hlam hg_smooth hg_supp L hℓ
    (fun _ ↦ 0) (fun _ ↦ Nat.zero_le m) hBg_le 1 (fun v _ ↦ by
      simp_rw [iteratedDeriv_zero, abs_of_nonneg (hg_nonneg _)]
      exact hg1.le) hz
  rw [one_pow, mul_one] at him
  calc lam⁻¹ ^ ℓ * |(∫ x : ι → ℝ, G_fn x * ((iteratedDeriv ℓ g (x v₀) : ℝ) : ℂ) *
        ∏ v ∈ Finset.univ.erase v₀, ((iteratedDeriv 0 g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume)).im|
      ≤ lam⁻¹ ^ ℓ * (B_g * (Real.pi / lam)) :=
        mul_le_mul_of_nonneg_left him (pow_nonneg (inv_nonneg.mpr hlam.le) _)
    _ ≤ C_0 := by dsimp only [C_0]; linarith

end ConstOriginTerm

end Papers.arxiv_2204_08660
