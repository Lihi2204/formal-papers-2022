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

public import Papers.arxiv_2204_08660.FiniteVolumeImaginaryBound

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Volume Derivative Lifting and Non-Origin Decomposition

Lifting the level-`L` energy-shift derivative expansion of `expectedFiniteGreen` to the
product space over `ballVertices G origin (L + 1)`, splitting into `constOriginExpectedGreenTerm`
and `nonConstExpectedGreenTerm`, and volume/integrability utilities for `arXiv:2204.08660` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_08660.lift_finiteGreen_L_to_succ`: lifting level-`L` derivatives to the
  `(L + 1)` product domain.
* `Papers.arxiv_2204_08660.nonConstExpectedGreenTerm`,
  `Papers.arxiv_2204_08660.nonConstExpectedGreenTerm_def`: non-origin remainder in the
  energy-shift derivative expansion.
* `Papers.arxiv_2204_08660.iteratedDeriv_expectedFiniteGreen_eq_add_nonConst`,
  `Papers.arxiv_2204_08660.lift_nonConstExpectedGreenTerm`: decomposition and level-`(L + 1)`
  lift of `nonConstExpectedGreenTerm`.

## Source correspondence

* Section 2 of `main.tex` (coordinate lift in Proposition 2.6
  ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08660

open MeasureTheory Complex Filter Set Topology
open scoped ENNReal InnerProductSpace Real

section DerivativeLift

private lemma integral_iteratedDeriv_eq_zero {g : ℝ → ℝ} (hg_supp : HasCompactSupport g)
    {j : ℕ} (hj : 1 ≤ j) (hj_c1 : ContDiff ℝ 1 (iteratedDeriv (j - 1) g)) :
    ∫ t : ℝ, iteratedDeriv j g t = 0 := by
  have hj_eq : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
  rw [hj_eq, iteratedDeriv_succ]
  have hcont : Continuous (deriv (iteratedDeriv (j - 1) g)) := hj_c1.continuous_deriv_one
  have hsupp : HasCompactSupport (iteratedDeriv (j - 1) g) :=
    hasCompactSupport_iteratedDeriv hg_supp (j - 1)
  have hint_deriv : Integrable (deriv (iteratedDeriv (j - 1) g)) volume :=
    hcont.integrable_of_hasCompactSupport hsupp.deriv
  have hint_fn : Integrable (iteratedDeriv (j - 1) g) volume :=
    hj_c1.continuous.integrable_of_hasCompactSupport hsupp
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t ↦ (hj_c1.differentiable_one t).hasDerivAt) hint_deriv hint_fn

/-- If `μ = densityMeasure g` is a probability measure with continuous `g ≥ 0`, then
`∫ t, g t = 1`. -/
theorem integral_densityMeasure_univ_one {g : ℝ → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hg_cont : Continuous g)
    (hg_nn : ∀ x, 0 ≤ g x) (hμ : μ = densityMeasure g) :
    ∫ t : ℝ, g t = 1 := by
  have h1 : ∫ x : ℝ, (1 : ℝ) ∂μ = 1 := by simp
  rw [hμ, integral_densityMeasure hg_cont.measurable hg_nn] at h1
  simpa using h1

/-- `C^1` regularity of `iteratedDeriv k g` when `k + 1 ≤ n` and `g ∈ C^n`. -/
theorem contDiff_one_iteratedDeriv {g : ℝ → ℝ} {n k : ℕ} (hg : ContDiff ℝ n g)
    (hk : k + 1 ≤ n) : ContDiff ℝ 1 (iteratedDeriv k g) := by
  rw [contDiff_one_iff_deriv]
  have h := contDiff_nat_iff_iteratedDeriv.mp hg
  exact ⟨h.2 k (Nat.lt_of_succ_le hk), by simpa [← iteratedDeriv_succ] using h.1 (k + 1) hk⟩

private lemma integral_ballSucc_prod_factor {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (z : ℂ) (f : ↥(ballVertices G origin (L + 1)) → ℝ → ℝ) :
    ∫ x : ↥(ballVertices G origin (L + 1)) → ℝ,
        ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam L
            (fun v ↦ x ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩)) z
            (ballRestriction G origin L (delta B origin)))⟫_ℂ *
          ∏ v : ↥(ballVertices G origin (L + 1)), (f v (x v) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) =
      (∫ y : ↥(ballVertices G origin L) → ℝ,
          ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
            (greenOp (finiteAndersonOpOfTuple G hd origin lam L y) z
              (ballRestriction G origin L (delta B origin)))⟫_ℂ *
            ∏ v : ↥(ballVertices G origin L),
              (f ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩ (y v) : ℂ)
          ∂(Measure.pi fun _ ↦ volume)) *
        ∏ v : {v : ↥(ballVertices G origin (L + 1)) // v.1 ∉ ballVertices G origin L},
          ∫ t : ℝ, (f v.1 t : ℂ) := by
  let ιL := ↥(ballVertices G origin L)
  let ιL1 := ↥(ballVertices G origin (L + 1))
  let incl : ιL → ιL1 := fun v ↦ ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩
  let G_L : (ιL → ℝ) → ℂ := fun y ↦
    ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam L y) z
        (ballRestriction G origin L (delta B origin)))⟫_ℂ
  let p : ιL1 → Prop := fun v ↦ v.1 ∈ ballVertices G origin L
  let e_split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ιL1 ↦ ℝ) p
  have hmp_split : MeasurePreserving e_split (Measure.pi fun _ : ιL1 ↦ (volume : Measure ℝ))
      ((Measure.pi fun _ : {v : ιL1 // p v} ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {v : ιL1 // ¬p v} ↦ (volume : Measure ℝ))) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : ιL1 ↦ volume) p
  let e_L : {v : ιL1 // p v} ≃ ιL :=
    { toFun := fun v ↦ ⟨v.1.1, v.2⟩
      invFun := fun v ↦ ⟨incl v, v.2⟩
      left_inv := fun v ↦ by ext; rfl
      right_inv := fun v ↦ by ext; rfl }
  have hmp_L : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_L)
      (Measure.pi fun _ : {v : ιL1 // p v} ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : ιL ↦ (volume : Measure ℝ)) :=
    measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ)) e_L
  have he_symm_pos : ∀ q : ({v : ιL1 // p v} → ℝ) × ({v : ιL1 // ¬p v} → ℝ),
      ∀ (v : ιL1) (hv : p v), e_split.symm q v = q.1 ⟨v, hv⟩ := fun q v hv ↦ by
    change (Equiv.piEquivPiSubtypeProd p (fun _ : ιL1 ↦ ℝ)).symm q v = q.1 ⟨v, hv⟩
    simp [Equiv.piEquivPiSubtypeProd, hv]
  have he_symm_neg : ∀ q : ({v : ιL1 // p v} → ℝ) × ({v : ιL1 // ¬p v} → ℝ),
      ∀ (v : ιL1) (hv : ¬p v), e_split.symm q v = q.2 ⟨v, hv⟩ := fun q v hv ↦ by
    change (Equiv.piEquivPiSubtypeProd p (fun _ : ιL1 ↦ ℝ)).symm q v = q.2 ⟨v, hv⟩
    simp [Equiv.piEquivPiSubtypeProd, hv]
  have he_symm_incl : ∀ q : ({v : ιL1 // p v} → ℝ) × ({v : ιL1 // ¬p v} → ℝ),
      (fun v : ιL ↦ e_split.symm q (incl v)) = fun v ↦ q.1 ⟨incl v, v.2⟩ := fun q ↦ by
    ext v
    exact he_symm_pos q (incl v) v.2
  have hcomp := (hmp_split.symm.integral_comp' (g := fun x : ιL1 → ℝ ↦
    G_L (fun v ↦ x (incl v)) * ∏ v : ιL1, (f v (x v) : ℂ))).symm
  have heq_f : ∀ q : ({v : ιL1 // p v} → ℝ) × ({v : ιL1 // ¬p v} → ℝ),
      G_L (fun v ↦ e_split.symm q (incl v)) * ∏ v : ιL1, (f v (e_split.symm q v) : ℂ) =
        (G_L (fun v ↦ q.1 ⟨incl v, v.2⟩) *
          ∏ v : {v : ιL1 // p v}, (f v.1 (q.1 v) : ℂ)) *
          ∏ v : {v : ιL1 // ¬p v}, (f v.1 (q.2 v) : ℂ) := fun q ↦ by
    have h2 : ∏ v : ιL1, (f v (e_split.symm q v) : ℂ) =
        (∏ v : {v : ιL1 // p v}, (f v.1 (q.1 v) : ℂ)) *
          ∏ v : {v : ιL1 // ¬p v}, (f v.1 (q.2 v) : ℂ) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype p]
      congr 1
      · exact Finset.prod_congr rfl fun v _ ↦ by rw [he_symm_pos q v.1 v.2]
      · exact Finset.prod_congr rfl fun v _ ↦ by rw [he_symm_neg q v.1 v.2]
    rw [he_symm_incl q, h2, mul_assoc]
  rw [hcomp]
  simp_rw [heq_f]
  have hpmul := integral_prod_mul
    (μ := Measure.pi fun _ : {v : ιL1 // p v} ↦ (volume : Measure ℝ))
    (ν := Measure.pi fun _ : {v : ιL1 // ¬p v} ↦ (volume : Measure ℝ))
    (fun q1 ↦ G_L (fun v ↦ q1 ⟨incl v, v.2⟩) * ∏ v : {v : ιL1 // p v}, (f v.1 (q1 v) : ℂ))
    (fun q2 ↦ ∏ v : {v : ιL1 // ¬p v}, (f v.1 (q2 v) : ℂ))
  have hp2 := integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (fun v : {v : ιL1 // ¬p v} ↦ fun t : ℝ ↦ (f v.1 t : ℂ))
    (μ := fun _ : {v : ιL1 // ¬p v} ↦ (volume : Measure ℝ))
  rw [hpmul, hp2]
  congr 1
  have hcomp_L := (hmp_L.symm.integral_comp'
    (fun q1 : {v : ιL1 // p v} → ℝ ↦ G_L (fun v ↦ q1 ⟨incl v, v.2⟩) *
      ∏ v : {v : ιL1 // p v}, (f v.1 (q1 v) : ℂ))).symm
  rw [hcomp_L]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hcongr_symm : ∀ (y : ιL → ℝ) (v : {v : ιL1 // p v}),
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_L).symm y v = y (e_L v) := fun y v ↦ by
    have h0 : (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_L)
        ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_L).symm y) (e_L v) =
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_L).symm y v :=
      MeasurableEquiv.piCongrLeft_apply_apply e_L (β := fun _ : ιL ↦ ℝ)
        ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_L).symm y) v
    have h0' : (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_L)
        ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_L).symm y) (e_L v) = y (e_L v) := by
      rw [MeasurableEquiv.apply_symm_apply]
    rw [← h0, h0']
  have hy1 : (fun v : ιL ↦
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_L).symm y ⟨incl v, v.2⟩) = y := by
    ext v
    rw [hcongr_symm y ⟨incl v, v.2⟩]
    rfl
  have hy2 : ∏ v : {v : ιL1 // p v},
        (f v.1 ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_L).symm y v) : ℂ) =
      ∏ v : ιL, (f (incl v) (y v) : ℂ) := by
    refine Fintype.prod_equiv e_L _ (fun v : ιL ↦ (f (incl v) (y v) : ℂ)) fun v ↦ ?_
    have hv_eq : v.1 = incl (e_L v) := rfl
    rw [hcongr_symm y v, hv_eq]
  change G_L (fun v ↦ (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_L).symm y ⟨incl v, v.2⟩) *
      ∏ v : {v : ιL1 // p v},
        (f v.1 ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_L).symm y v) : ℂ) =
    G_L y * ∏ v : ιL, (f (incl v) (y v) : ℂ)
  rw [hy1, hy2]

private lemma lift_alpha_integral_eq {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ x : ℝ, 0 ≤ g x) (hμ : μ = densityMeasure g) (L ℓ : ℕ) (z : ℂ)
    (α₀ : Fin ℓ → ↥(ballVertices G origin L)) :
    ∫ x : ↥(ballVertices G origin (L + 1)) → ℝ,
        ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam L
            (fun v ↦ x ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩)) z
            (ballRestriction G origin L (delta B origin)))⟫_ℂ *
          ∏ v : ↥(ballVertices G origin (L + 1)),
            ((iteratedDeriv (siteDerivCount
              ((fun v : ↥(ballVertices G origin L) ↦
                (⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩ :
                  ↥(ballVertices G origin (L + 1)))) ∘ α₀) v) g (x v) : ℝ) : ℂ)
      ∂(Measure.pi fun _ ↦ volume) =
    ∫ y : ↥(ballVertices G origin L) → ℝ,
        ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam L y) z
            (ballRestriction G origin L (delta B origin)))⟫_ℂ *
          ∏ v : ↥(ballVertices G origin L),
            ((iteratedDeriv (siteDerivCount α₀ v) g (y v) : ℝ) : ℂ)
      ∂(Measure.pi fun _ ↦ volume) := by
  let ιL := ↥(ballVertices G origin L)
  let ιL1 := ↥(ballVertices G origin (L + 1))
  let incl : ιL → ιL1 := fun v ↦ ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩
  have hincl_inj : Function.Injective incl := fun u v h ↦
    Subtype.ext (congrArg (Subtype.val : ιL1 → B) h)
  have hcnt_in : ∀ v : ιL, siteDerivCount (incl ∘ α₀) (incl v) = siteDerivCount α₀ v :=
    fun v ↦ by
      simp only [siteDerivCount_def, Function.comp_def]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hincl_inj.eq_iff
  have hcnt_out : ∀ v : ιL1, v.1 ∉ ballVertices G origin L →
      siteDerivCount (incl ∘ α₀) v = 0 := fun v hv ↦ by
    simp only [siteDerivCount_def, Function.comp_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro i _ hEq
    exact hv (hEq ▸ (α₀ i).2)
  rw [integral_ballSucc_prod_factor G hd origin lam L z
    fun v t ↦ iteratedDeriv (siteDerivCount (incl ∘ α₀) v) g t]
  have hprod_one :
      (∏ v : {v : ιL1 // v.1 ∉ ballVertices G origin L},
        ∫ t : ℝ, ((iteratedDeriv (siteDerivCount (incl ∘ α₀) v.1) g t : ℝ) : ℂ)) = 1 := by
    have hg1 : ∫ t : ℝ, (g t : ℂ) = 1 := by
      rw [integral_complex_ofReal, integral_densityMeasure_univ_one hg_cont hg_nn hμ]
      simp
    refine Finset.prod_eq_one fun v _ ↦ ?_
    rw [hcnt_out v.1 v.2, iteratedDeriv_zero, hg1]
  rw [hprod_one, mul_one]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  congr 1
  exact Finset.prod_congr rfl fun v _ ↦ by rw [hcnt_in v]

/-- Lifting the level-`L` derivative expansion of `expectedFiniteGreen` onto the product space
`↥(ballVertices G origin (L + 1)) → ℝ`. -/
theorem lift_finiteGreen_L_to_succ {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) {lam : ℝ}
    (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {m : ℕ}
    (hg_smooth : ContDiff ℝ m g) (hg_supp : HasCompactSupport g) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hμ : μ = densityMeasure g) (L : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ m)
    (hk_c1 : ∀ k < ℓ, ContDiff ℝ 1 (iteratedDeriv k g)) {z : ℂ} (hz : 0 < z.im) :
    iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ L) z =
      ((lam : ℂ)⁻¹) ^ ℓ * ∑ α : Fin ℓ → ↥(ballVertices G origin (L + 1)),
        ∫ x : ↥(ballVertices G origin (L + 1)) → ℝ,
          ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
            (greenOp (finiteAndersonOpOfTuple G hd origin lam L
              (fun v ↦ x ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩)) z
              (ballRestriction G origin L (delta B origin)))⟫_ℂ *
            ∏ v : ↥(ballVertices G origin (L + 1)),
              ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
          ∂(Measure.pi fun _ ↦ volume) := by
  rw [iteratedDeriv_expectedFiniteGreen_eq G hd origin hlam hg_smooth hg_supp hg_nn hμ L hℓ hz]
  congr 1
  let ιL := ↥(ballVertices G origin L)
  let ιL1 := ↥(ballVertices G origin (L + 1))
  let incl : ιL → ιL1 := fun v ↦ ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩
  let p : ιL1 → Prop := fun v ↦ v.1 ∈ ballVertices G origin L
  have hterm_zero : ∀ α : Fin ℓ → ιL1, (∃ v : ιL1, ¬p v ∧ 0 < siteDerivCount α v) →
      ∫ x : ιL1 → ℝ,
          ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
            (greenOp (finiteAndersonOpOfTuple G hd origin lam L (fun v ↦ x (incl v))) z
              (ballRestriction G origin L (delta B origin)))⟫_ℂ *
            ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) = 0 := fun α ⟨v_sh, hv_sh_not, hv_sh_pos⟩ ↦ by
    rw [integral_ballSucc_prod_factor G hd origin lam L z
      fun v t ↦ iteratedDeriv (siteDerivCount α v) g t]
    have hj_lt : siteDerivCount α v_sh - 1 < ℓ := by
      have h1 := siteDerivCount_le α v_sh
      omega
    have hzero_fac : (∫ t : ℝ, ((iteratedDeriv (siteDerivCount α v_sh) g t : ℝ) : ℂ)) = 0 := by
      rw [integral_complex_ofReal, integral_iteratedDeriv_eq_zero hg_supp hv_sh_pos
        (hk_c1 _ hj_lt)]
      simp
    have hprod0 : (∏ v : {v : ιL1 // ¬p v},
        ∫ t : ℝ, ((iteratedDeriv (siteDerivCount α v.1) g t : ℝ) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨v_sh, hv_sh_not⟩ : {v : ιL1 // ¬p v})) hzero_fac
    rw [hprod0, mul_zero]
  have hterm_L : ∀ α₀ : Fin ℓ → ιL,
      ∫ x : ιL1 → ℝ,
          ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
            (greenOp (finiteAndersonOpOfTuple G hd origin lam L (fun v ↦ x (incl v))) z
              (ballRestriction G origin L (delta B origin)))⟫_ℂ *
            ∏ v : ιL1, ((iteratedDeriv (siteDerivCount (incl ∘ α₀) v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) =
      ∫ y : ιL → ℝ,
          ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
            (greenOp (finiteAndersonOpOfTuple G hd origin lam L y) z
              (ballRestriction G origin L (delta B origin)))⟫_ℂ *
            ∏ v : ιL, ((iteratedDeriv (siteDerivCount α₀ v) g (y v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) := fun α₀ ↦
    lift_alpha_integral_eq G hd origin lam hg_smooth.continuous hg_nn hμ L ℓ z α₀
  let S_in : Finset (Fin ℓ → ιL1) :=
    Finset.univ.filter fun α ↦ ∀ v : ιL1, ¬p v → siteDerivCount α v = 0
  have hzero_sum : ∑ α ∈ (Finset.univ : Finset (Fin ℓ → ιL1)).filter
      (fun α ↦ ¬∀ v : ιL1, ¬p v → siteDerivCount α v = 0),
      ∫ x : ιL1 → ℝ,
        ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam L (fun v ↦ x (incl v))) z
            (ballRestriction G origin L (delta B origin)))⟫_ℂ *
        ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) = 0 := by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hα
    obtain ⟨v, hnv, hne0⟩ := hα
    exact hterm_zero α ⟨v, hnv, Nat.pos_of_ne_zero fun h ↦ hne0 h⟩
  let e_dom : (Fin ℓ → ιL) ≃ {α : Fin ℓ → ιL1 // ∀ v : ιL1, ¬p v → siteDerivCount α v = 0} :=
    { toFun := fun α₀ ↦ ⟨incl ∘ α₀, fun v hv ↦ by
        simp only [siteDerivCount_def, Function.comp_def, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro i _ hEq
        exact hv (hEq ▸ (α₀ i).2)⟩
      invFun := fun α i ↦ ⟨α.1 i, by
        by_contra hnot
        have hpos : 0 < siteDerivCount α.1 (α.1 i) := by
          rw [siteDerivCount_def]
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
        exact absurd (α.2 (α.1 i) hnot) hpos.ne'⟩
      left_inv := fun α₀ ↦ by ext i; rfl
      right_inv := fun α ↦ by ext i; rfl }
  have hsum_eq : ∑ α : Fin ℓ → ιL1, ∫ x : ιL1 → ℝ,
        ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam L (fun v ↦ x (incl v))) z
            (ballRestriction G origin L (delta B origin)))⟫_ℂ *
        ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) =
      ∑ α₀ : Fin ℓ → ιL, ∫ y : ιL → ℝ,
        ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam L y) z
            (ballRestriction G origin L (delta B origin)))⟫_ℂ *
        ∏ v : ιL, ((iteratedDeriv (siteDerivCount α₀ v) g (y v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) :=
    calc ∑ α : Fin ℓ → ιL1, ∫ x : ιL1 → ℝ,
          ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
            (greenOp (finiteAndersonOpOfTuple G hd origin lam L (fun v ↦ x (incl v))) z
              (ballRestriction G origin L (delta B origin)))⟫_ℂ *
          ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
          ∂(Measure.pi fun _ ↦ volume)
        = (∑ α ∈ S_in, ∫ x : ιL1 → ℝ,
              ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
                (greenOp (finiteAndersonOpOfTuple G hd origin lam L (fun v ↦ x (incl v))) z
                  (ballRestriction G origin L (delta B origin)))⟫_ℂ *
              ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
              ∂(Measure.pi fun _ ↦ volume)) +
            ∑ α ∈ (Finset.univ : Finset (Fin ℓ → ιL1)).filter
              (fun α ↦ ¬∀ v : ιL1, ¬p v → siteDerivCount α v = 0),
              ∫ x : ιL1 → ℝ,
                ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
                  (greenOp (finiteAndersonOpOfTuple G hd origin lam L (fun v ↦ x (incl v))) z
                    (ballRestriction G origin L (delta B origin)))⟫_ℂ *
                ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
                ∂(Measure.pi fun _ ↦ volume) :=
          (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin ℓ → ιL1))
            (fun α ↦ ∀ v : ιL1, ¬p v → siteDerivCount α v = 0)
            (fun α ↦ ∫ x : ιL1 → ℝ,
              ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
                (greenOp (finiteAndersonOpOfTuple G hd origin lam L (fun v ↦ x (incl v))) z
                  (ballRestriction G origin L (delta B origin)))⟫_ℂ *
              ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
              ∂(Measure.pi fun _ ↦ volume))).symm
      _ = ∑ α ∈ S_in, ∫ x : ιL1 → ℝ,
            ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
              (greenOp (finiteAndersonOpOfTuple G hd origin lam L (fun v ↦ x (incl v))) z
                (ballRestriction G origin L (delta B origin)))⟫_ℂ *
            ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
            ∂(Measure.pi fun _ ↦ volume) := by rw [hzero_sum, add_zero]
      _ = ∑ α : {α : Fin ℓ → ιL1 // ∀ v : ιL1, ¬p v → siteDerivCount α v = 0},
            ∫ x : ιL1 → ℝ,
              ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
                (greenOp (finiteAndersonOpOfTuple G hd origin lam L (fun v ↦ x (incl v))) z
                  (ballRestriction G origin L (delta B origin)))⟫_ℂ *
              ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α.1 v) g (x v) : ℝ) : ℂ)
              ∂(Measure.pi fun _ ↦ volume) := by
          rw [← Finset.sum_coe_sort S_in]
          exact Fintype.sum_equiv
            (Equiv.subtypeEquivRight fun α ↦ by simp [S_in]) _ _ fun α ↦ rfl
      _ = ∑ α₀ : Fin ℓ → ιL,
            ∫ x : ιL1 → ℝ,
              ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
                (greenOp (finiteAndersonOpOfTuple G hd origin lam L (fun v ↦ x (incl v))) z
                  (ballRestriction G origin L (delta B origin)))⟫_ℂ *
              ∏ v : ιL1, ((iteratedDeriv (siteDerivCount (incl ∘ α₀) v) g (x v) : ℝ) : ℂ)
              ∂(Measure.pi fun _ ↦ volume) :=
          (Fintype.sum_equiv e_dom _ _ fun α₀ ↦ rfl).symm
      _ = ∑ α₀ : Fin ℓ → ιL,
            ∫ y : ιL → ℝ,
              ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
                (greenOp (finiteAndersonOpOfTuple G hd origin lam L y) z
                  (ballRestriction G origin L (delta B origin)))⟫_ℂ *
              ∏ v : ιL, ((iteratedDeriv (siteDerivCount α₀ v) g (y v) : ℝ) : ℂ)
              ∂(Measure.pi fun _ ↦ volume) := Finset.sum_congr rfl fun α₀ _ ↦ hterm_L α₀
  exact hsum_eq.symm

/-- Cardinality bound `(ballVertices G origin (L + 1)).card ≤ 2 * (K + 1) ^ (L + 2)` valid for
all `K : ℕ` on a `(K + 1)`-regular graph. -/
theorem card_ballVertices_succ_le_two_mul_pow {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B)
    (L : ℕ) : (ballVertices G origin (L + 1)).card ≤ 2 * (K + 1) ^ (L + 2) := by
  by_cases hK : 1 ≤ K
  · exact (card_ballVertices_le hd hK origin (L + 1)).trans (Nat.le_mul_of_pos_left _ (by omega))
  · have hK0 : K = 0 := by omega
    subst hK0
    have hreg1 : G.IsRegularOfDegree 1 := hd
    obtain ⟨u, hu_adj, hu_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp (hreg1 origin)
    obtain ⟨w₀, _, hw₀_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp (hreg1 u)
    have h_u_uniq : ∀ w : B, G.Adj u w → w = origin := fun w h ↦
      (hw₀_uniq w h).trans (hw₀_uniq origin hu_adj.symm).symm
    have hsub_n : ∀ n : ℕ, ballVertices G origin n ⊆ {origin, u} := fun n ↦ by
      induction n with
      | zero =>
        intro w hw
        rw [ballVertices_zero, Finset.mem_singleton] at hw
        exact hw ▸ Finset.mem_insert_self _ _
      | succ n ih =>
        intro w hw
        rw [ballVertices_succ, Finset.mem_union, Finset.mem_biUnion] at hw
        rcases hw with hw1 | ⟨v, hv1, hvw⟩
        · exact ih hw1
        · rw [SimpleGraph.mem_neighborFinset] at hvw
          have hv_mem := ih hv1
          rw [Finset.mem_insert, Finset.mem_singleton] at hv_mem
          rcases hv_mem with rfl | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hu_uniq w hvw))
          · rw [h_u_uniq w hvw]
            exact Finset.mem_insert_self _ _
    calc (ballVertices G origin (L + 1)).card
        ≤ ({origin, u} : Finset B).card := Finset.card_le_card (hsub_n (L + 1))
      _ ≤ 2 := Finset.card_le_two
      _ = 2 * (0 + 1) ^ (L + 2) := by simp

/-- Product integrability of the resolvent difference weighted by factor densities `ρ`. -/
theorem integrable_expected_diff_factor {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) {z : ℂ} (hz : 0 < z.im) (ρ : ↥(ballVertices G origin (L + 1)) → ℝ → ℝ)
    (hρ_int : ∀ v, Integrable (ρ v) volume) :
    Integrable (fun x : ↥(ballVertices G origin (L + 1)) → ℝ ↦
      (⟪delta B origin, (ballInclusion G origin (L + 1)).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam (L + 1) x) z
            (ballRestriction G origin (L + 1) (delta B origin)))⟫_ℂ -
        ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam L
            (fun v ↦ x ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩)) z
            (ballRestriction G origin L (delta B origin)))⟫_ℂ) *
        ∏ v : ↥(ballVertices G origin (L + 1)), (ρ v (x v) : ℂ))
      (Measure.pi fun _ ↦ volume) := by
  let ι := ↥(ballVertices G origin (L + 1))
  let G_L : (↥(ballVertices G origin L) → ℝ) → ℂ := fun y ↦
    ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam L y) z
        (ballRestriction G origin L (delta B origin)))⟫_ℂ
  let G_L1 : (ι → ℝ) → ℂ := fun x ↦
    ⟪delta B origin, (ballInclusion G origin (L + 1)).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam (L + 1) x) z
        (ballRestriction G origin (L + 1) (delta B origin)))⟫_ℂ
  let incl : ↥(ballVertices G origin L) → ι :=
    fun v ↦ ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩
  have hz_ne : z.im ≠ 0 := hz.ne'
  have hG1_meas : AEStronglyMeasurable G_L1 (Measure.pi fun _ : ι ↦ volume) :=
    (continuous_finiteGreen_ofTuple G hd origin lam (L + 1) hz_ne origin
      origin).measurable.aestronglyMeasurable
  have hG0_meas : AEStronglyMeasurable (fun x : ι → ℝ ↦ G_L (fun v ↦ x (incl v)))
      (Measure.pi fun _ : ι ↦ volume) :=
    ((continuous_finiteGreen_ofTuple G hd origin lam L hz_ne origin origin).comp
      (continuous_pi fun v ↦ continuous_apply (incl v))).measurable.aestronglyMeasurable
  have hbdd : ∀ x : ι → ℝ, ‖G_L1 x - G_L (fun v ↦ x (incl v))‖ ≤ 2 * |z.im|⁻¹ := fun x ↦
    (norm_sub_le _ _).trans (by
      linarith [norm_greenOp_finiteAndersonOpOfTuple_le G hd origin lam (L + 1) x hz_ne,
        norm_greenOp_finiteAndersonOpOfTuple_le G hd origin lam L (fun v ↦ x (incl v)) hz_ne])
  exact (integrable_density_prod ρ hρ_int).bdd_mul (hG1_meas.sub hG0_meas) (ae_of_all _ hbdd)

/-- Difference of the `(L + 1)` and lifted-`L` integrals for a derivative index tuple `α`. -/
theorem integral_diff_alpha_eq_sub {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    {g : ℝ → ℝ} {m : ℕ} (hg_smooth : ContDiff ℝ m g) (hg_supp : HasCompactSupport g)
    (L : ℕ) {ℓ : ℕ} (hℓ_le : ℓ ≤ m) {z : ℂ} (hzim : 0 < z.im)
    (α : Fin ℓ → ↥(ballVertices G origin (L + 1))) :
    ∫ x : ↥(ballVertices G origin (L + 1)) → ℝ,
        ⟪delta B origin, (ballInclusion G origin (L + 1)).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam (L + 1) x) z
            (ballRestriction G origin (L + 1) (delta B origin)))⟫_ℂ *
          ∏ v : ↥(ballVertices G origin (L + 1)),
            ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) -
      ∫ x : ↥(ballVertices G origin (L + 1)) → ℝ,
        ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam L
            (fun v ↦ x ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩)) z
            (ballRestriction G origin L (delta B origin)))⟫_ℂ *
          ∏ v : ↥(ballVertices G origin (L + 1)),
            ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) =
      ∫ x : ↥(ballVertices G origin (L + 1)) → ℝ,
        (⟪delta B origin, (ballInclusion G origin (L + 1)).toContinuousLinearMap
            (greenOp (finiteAndersonOpOfTuple G hd origin lam (L + 1) x) z
              (ballRestriction G origin (L + 1) (delta B origin)))⟫_ℂ -
          ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
            (greenOp (finiteAndersonOpOfTuple G hd origin lam L
              (fun v ↦ x ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩)) z
              (ballRestriction G origin L (delta B origin)))⟫_ℂ) *
          ∏ v : ↥(ballVertices G origin (L + 1)),
            ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) := by
  let ιL := ↥(ballVertices G origin L)
  let ιL1 := ↥(ballVertices G origin (L + 1))
  let incl : ιL → ιL1 := fun v ↦ ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩
  let G_L : (ιL → ℝ) → ℂ := fun y ↦
    ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam L y) z
        (ballRestriction G origin L (delta B origin)))⟫_ℂ
  let G_L1 : (ιL1 → ℝ) → ℂ := fun x ↦
    ⟪delta B origin, (ballInclusion G origin (L + 1)).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam (L + 1) x) z
        (ballRestriction G origin (L + 1) (delta B origin)))⟫_ℂ
  have hfac_int : ∀ v : ιL1, Integrable (fun t : ℝ ↦
      iteratedDeriv (siteDerivCount α v) g t) volume := fun v ↦
    (hg_smooth.continuous_iteratedDeriv _ (by
      exact_mod_cast (siteDerivCount_le α v).trans hℓ_le)).integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv hg_supp _)
  have hz_ne : z.im ≠ 0 := hzim.ne'
  have h1_int : Integrable (fun x : ιL1 → ℝ ↦
      G_L1 x * ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ))
      (Measure.pi fun _ ↦ volume) :=
    (integrable_density_prod _ hfac_int).bdd_mul
      ((continuous_finiteGreen_ofTuple G hd origin lam (L + 1) hz_ne origin
        origin).measurable.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ norm_greenOp_finiteAndersonOpOfTuple_le G hd origin lam (L + 1) x hz_ne)
  have h0_int : Integrable (fun x : ιL1 → ℝ ↦
      G_L (fun v ↦ x (incl v)) *
        ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ))
      (Measure.pi fun _ ↦ volume) :=
    (integrable_density_prod _ hfac_int).bdd_mul
      (((continuous_finiteGreen_ofTuple G hd origin lam L hz_ne origin origin).comp
        (continuous_pi fun v ↦ continuous_apply (incl v))).measurable.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ norm_greenOp_finiteAndersonOpOfTuple_le G hd origin lam L
        (fun v ↦ x (incl v)) hz_ne)
  rw [← integral_sub h1_int h0_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

end DerivativeLift

/-! ### Non-Origin Derivative Remainder and Level Lifting -/

section NonConstTerm

/-- Remainder of the energy-shift `ℓ`-th derivative expansion at level `L` obtained by excluding
the single term `α = fun _ ↦ origin` where all `ℓ` derivatives hit `origin`. -/
noncomputable def nonConstExpectedGreenTerm {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (g : ℝ → ℝ) (L ℓ : ℕ) (z : ℂ) : ℂ :=
  ((lam : ℂ)⁻¹) ^ ℓ *
    ∑ α ∈ (Finset.univ : Finset (Fin ℓ → ↥(ballVertices G origin L))).erase
      (fun _ ↦ ⟨origin, self_mem_ballVertices G origin L⟩),
      ∫ x : ↥(ballVertices G origin L) → ℝ,
        ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
          (greenOp (finiteAndersonOpOfTuple G hd origin lam L x) z
            (ballRestriction G origin L (delta B origin)))⟫_ℂ *
          ∏ v : ↥(ballVertices G origin L),
            ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume)

/-- Definitional unfolding for `nonConstExpectedGreenTerm`. -/
theorem nonConstExpectedGreenTerm_def {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (g : ℝ → ℝ) (L ℓ : ℕ) (z : ℂ) :
    nonConstExpectedGreenTerm G hd origin lam g L ℓ z =
      ((lam : ℂ)⁻¹) ^ ℓ *
        ∑ α ∈ (Finset.univ : Finset (Fin ℓ → ↥(ballVertices G origin L))).erase
          (fun _ ↦ ⟨origin, self_mem_ballVertices G origin L⟩),
          ∫ x : ↥(ballVertices G origin L) → ℝ,
            ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
              (greenOp (finiteAndersonOpOfTuple G hd origin lam L x) z
                (ballRestriction G origin L (delta B origin)))⟫_ℂ *
              ∏ v : ↥(ballVertices G origin L),
                ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
            ∂(Measure.pi fun _ ↦ volume) := by
  rfl

private lemma siteDerivCount_const_origin {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] (origin : B) (L ℓ : ℕ) (v : ↥(ballVertices G origin L)) :
    siteDerivCount (fun _ : Fin ℓ ↦ (⟨origin, self_mem_ballVertices G origin L⟩ :
        ↥(ballVertices G origin L))) v = if v.1 = origin then ℓ else 0 := by
  simp only [siteDerivCount_def]
  by_cases hv : v.1 = origin
  · have hveq : (⟨origin, self_mem_ballVertices G origin L⟩ :
        ↥(ballVertices G origin L)) = v := Subtype.ext hv.symm
    simp [hv, hveq, Fintype.card_fin]
  · have hvne : (⟨origin, self_mem_ballVertices G origin L⟩ :
        ↥(ballVertices G origin L)) ≠ v := fun h ↦ hv (congrArg Subtype.val h).symm
    simp [hv, hvne]

/-- Exact decomposition of `iteratedDeriv ℓ (expectedFiniteGreen ... L) z` into
`constOriginExpectedGreenTerm` and `nonConstExpectedGreenTerm`. -/
theorem iteratedDeriv_expectedFiniteGreen_eq_add_nonConst {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B)
    {lam : ℝ} (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {m : ℕ}
    (hg_smooth : ContDiff ℝ m g) (hg_supp : HasCompactSupport g) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hμ : μ = densityMeasure g) (L : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ m) {z : ℂ} (hz : 0 < z.im) :
    iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ L) z =
      constOriginExpectedGreenTerm G hd origin lam g L ℓ z +
        nonConstExpectedGreenTerm G hd origin lam g L ℓ z := by
  let ιL := ↥(ballVertices G origin L)
  let v₀ : ιL := ⟨origin, self_mem_ballVertices G origin L⟩
  let f : (Fin ℓ → ιL) → ℂ := fun α ↦
    ∫ x : ιL → ℝ, ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam L x) z
        (ballRestriction G origin L (delta B origin)))⟫_ℂ *
      ∏ v : ιL, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
      ∂(Measure.pi fun _ ↦ volume)
  rw [iteratedDeriv_expectedFiniteGreen_eq G hd origin hlam hg_smooth hg_supp hg_nn hμ L hℓ hz,
    constOriginExpectedGreenTerm_def, nonConstExpectedGreenTerm_def]
  have hsplit : ∑ α : Fin ℓ → ιL, f α =
      f (fun _ ↦ v₀) + ∑ α ∈ (Finset.univ : Finset (Fin ℓ → ιL)).erase (fun _ ↦ v₀), f α :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ (fun _ ↦ v₀))).symm
  have hf0 : f (fun _ ↦ v₀) =
      ∫ x : ιL → ℝ, ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
        (greenOp (finiteAndersonOpOfTuple G hd origin lam L x) z
          (ballRestriction G origin L (delta B origin)))⟫_ℂ *
        ∏ v : ιL, ((iteratedDeriv (if v.1 = origin then ℓ else 0) g (x v) : ℝ) : ℂ)
        ∂(Measure.pi fun _ ↦ volume) := by
    dsimp only [f]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ congrArg
      (fun k : ℕ ↦ ((iteratedDeriv k g (x v) : ℝ) : ℂ)) ?_
    dsimp only [v₀]
    exact siteDerivCount_const_origin G origin L ℓ v
  change ((lam : ℂ)⁻¹) ^ ℓ * ∑ α : Fin ℓ → ιL, f α = _
  rw [hsplit, mul_add, hf0]

/-- Lifting the level-`L` remainder `nonConstExpectedGreenTerm` onto the product space
`↥(ballVertices G origin (L + 1)) → ℝ`. -/
theorem lift_nonConstExpectedGreenTerm {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) {lam : ℝ}
    (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {m : ℕ}
    (hg_smooth : ContDiff ℝ m g) (hg_supp : HasCompactSupport g) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hμ : μ = densityMeasure g) (L : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ m) {z : ℂ} (hz : 0 < z.im) :
    nonConstExpectedGreenTerm G hd origin lam g L ℓ z =
      ((lam : ℂ)⁻¹) ^ ℓ *
        ∑ α ∈ (Finset.univ : Finset (Fin ℓ → ↥(ballVertices G origin (L + 1)))).erase
          (fun _ ↦ ⟨origin, self_mem_ballVertices G origin (L + 1)⟩),
          ∫ x : ↥(ballVertices G origin (L + 1)) → ℝ,
            ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
              (greenOp (finiteAndersonOpOfTuple G hd origin lam L
                (fun v ↦ x ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩)) z
                (ballRestriction G origin L (delta B origin)))⟫_ℂ *
              ∏ v : ↥(ballVertices G origin (L + 1)),
                ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
            ∂(Measure.pi fun _ ↦ volume) := by
  let ιL := ↥(ballVertices G origin L)
  let ιL1 := ↥(ballVertices G origin (L + 1))
  let incl : ιL → ιL1 := fun v ↦ ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩
  let v₀L : ιL := ⟨origin, self_mem_ballVertices G origin L⟩
  let v₀L1 : ιL1 := ⟨origin, self_mem_ballVertices G origin (L + 1)⟩
  let G_L : (ιL → ℝ) → ℂ := fun y ↦
    ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam L y) z
        (ballRestriction G origin L (delta B origin)))⟫_ℂ
  let flift : (Fin ℓ → ιL1) → ℂ := fun α ↦
    ∫ x : ιL1 → ℝ, G_L (fun v ↦ x (incl v)) *
      ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
      ∂(Measure.pi fun _ ↦ volume)
  have hdecomp := iteratedDeriv_expectedFiniteGreen_eq_add_nonConst G hd origin hlam hg_smooth
    hg_supp hg_nn hμ L hℓ hz
  have hlift := lift_finiteGreen_L_to_succ G hd origin hlam hg_smooth hg_supp hg_nn hμ L hℓ
    (fun k hk ↦ contDiff_one_iteratedDeriv hg_smooth (by omega)) hz
  have hsplit : ∑ α : Fin ℓ → ιL1, flift α =
      flift (fun _ ↦ v₀L1) +
        ∑ α ∈ (Finset.univ : Finset (Fin ℓ → ιL1)).erase (fun _ ↦ v₀L1), flift α :=
    (Finset.add_sum_erase Finset.univ flift (Finset.mem_univ (fun _ ↦ v₀L1))).symm
  have hconst_lift : ((lam : ℂ)⁻¹) ^ ℓ * flift (fun _ ↦ v₀L1) =
      constOriginExpectedGreenTerm G hd origin lam g L ℓ z := by
    have halpha := lift_alpha_integral_eq G hd origin lam hg_smooth.continuous hg_nn hμ L ℓ z
      (fun _ : Fin ℓ ↦ v₀L)
    have hcomp_eq : (fun v : ιL ↦
        (⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩ : ιL1)) ∘ (fun _ : Fin ℓ ↦ v₀L) =
        fun _ : Fin ℓ ↦ v₀L1 := rfl
    rw [hcomp_eq] at halpha
    change ((lam : ℂ)⁻¹) ^ ℓ * flift (fun _ ↦ v₀L1) = _
    dsimp only [flift, G_L, incl]
    rw [halpha, constOriginExpectedGreenTerm_def]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ congrArg
      (fun k : ℕ ↦ ((iteratedDeriv k g (y v) : ℝ) : ℂ)) ?_
    exact siteDerivCount_const_origin G origin L ℓ v
  change _ = ((lam : ℂ)⁻¹) ^ ℓ *
      ∑ α ∈ (Finset.univ : Finset (Fin ℓ → ιL1)).erase (fun _ ↦ v₀L1), flift α
  have hfull : iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ L) z =
      ((lam : ℂ)⁻¹) ^ ℓ * ∑ α : Fin ℓ → ιL1, flift α := hlift
  rw [hsplit, mul_add, hconst_lift] at hfull
  linear_combination hfull - hdecomp

end NonConstTerm

end Papers.arxiv_2204_08660
