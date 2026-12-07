module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v2),
   https://arxiv.org/abs/2203.09871v2, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.HeatInputChannel1D
public import Papers.arxiv_2203_09871.AdmissiblePerturbation

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regular Linear System Properties for Quadratic-Multiplier Diagonal Semigroups on $\ell^2$

Constructs the admissible scalar boundary channel `lpBoundaryChannel` and proves all Weiss
well-posedness and regularity properties (`unforced_obs_l2`, `stateInput_obs_l2`,
`obsLambda_tendsto`, `transferOp_tendsto`, `traj_obs_integral`) for any diagonal contraction
$C_0$-semigroup `lpDiagSemigroup m` on `HeatState1D = lp (fun _ : ℕ ↦ ℂ) 2` whose multipliers grow
quadratically ($m_k \ge c_0 k^2$ for $k \ge 1$, $c_0 > 0$). These theorems apply simultaneously to
both the open-loop 1D Neumann heat semigroup (`neumannMultiplier`) and the diagonalized
output-injection semigroup (`shiftedHeatMultiplier`) in Section 5 of Paunonen and Humaloja (2022)
(`arXiv:2203.09871v2`).

## Main declarations

- `lpBoundaryChannel`: scalar boundary `AdmissibleControlOperator` with zero feedthrough.
- `lpDiag_unforced_obs_l2`, `lpDiag_stateInput_obs_l2`: unforced and Duhamel state-input
  observation $L^2$-regularity.
- `lpDiag_traj_obs_integral`: integrated output identity (`[TW09, Thm. 4.5.2]`).

## Source correspondence

Compiled source `PauHumCDC22-arXiv-ver2.tex` (`arXiv:2203.09871v2`):
- Section 5 (`lines 763–771, 799–800`): well-posedness and Weiss regularity of the 1D Neumann heat
  equation with Neumann boundary control/disturbance and Dirichlet boundary observation.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2203_09871

private def scalarProj0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ :=
  EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)

private theorem heatState1D_add_apply (x y : HeatState1D) (k : ℕ) :
    (x + y) k = x k + y k := rfl

theorem lpDiagSemigroup_realOperator_apply (m : ℕ → ℝ≥0) {t : ℝ} (ht : 0 ≤ t)
    (x : HeatState1D) (k : ℕ) :
    (lpDiagSemigroup m).realOperator t x k =
      (Real.exp (-(t * (m k : ℝ))) : ℂ) * x k := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, lpDiagSemigroup_apply,
    Real.coe_toNNReal t ht]

private theorem continuousOn_coord {g : ℝ → HeatState1D} {A : Set ℝ} (hg : ContinuousOn g A)
    (k : ℕ) : ContinuousOn (fun s ↦ g s k) A := by
  simpa only [Function.comp_def, heatCoordCLM_apply] using
    (heatCoordCLM k).continuous.comp_continuousOn hg

private theorem integrableOn_Ioc_const {E : Type*} [NormedAddCommGroup E] (T : ℝ) (c : E) :
    IntegrableOn (fun _ : ℝ ↦ c) (Ioc 0 T) volume :=
  (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set
    (Ioc_subset_Icc_self : Ioc (0 : ℝ) T ⊆ Icc 0 T)

private theorem finset_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] (s : Finset ℕ) {f : ℕ → X → Y}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem finset_continuousOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] (s : Finset ℕ) {A : Set X} {f : ℕ → X → Y}
    (hf : ∀ i ∈ s, ContinuousOn (f i) A) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem finset_integrableOn {E : Type*} [NormedAddCommGroup E] (s : Finset ℕ)
    {A : Set ℝ} {f : ℕ → ℝ → E} (hf : ∀ i ∈ s, IntegrableOn (f i) A volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) A volume := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem finset_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ℕ) {A : Set ℝ} {f : ℕ → ℝ → E} (hf : ∀ i ∈ s, IntegrableOn (f i) A volume) :
    (∫ x in A, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in A, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, IntegrableOn (f i) A volume :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa (finset_integrableOn s hfs), ih hfs]

private theorem finset_lintegral (s : Finset ℕ) {μ : Measure ℝ} {f : ℕ → ℝ → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AEMeasurable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' hfa, ih hfs]

/-! ### 1. Scalar Diagonal Boundary `AdmissibleControlOperator` -/

private theorem mode_integral_weak {t : ℝ} (ht : 0 ≤ t) (a : ℝ) (βk : ℝ)
    {u : ℝ → EuclideanSpace ℂ (Fin 1)} (hu : MemL2Loc u) :
    ((βk : ℂ) * ∫ r in Ioc 0 t, (Real.exp (-((t - r) * a)) : ℂ) * u r 0) =
      ∫ s in Ioc 0 t,
        (-(a : ℂ) * ((βk : ℂ) * ∫ r in Ioc 0 s, (Real.exp (-((s - r) * a)) : ℂ) * u r 0) +
          (βk : ℂ) * u s 0) := by
  have hu_t : MemL2Ioc t u := MemL2Ioc.of_memL2Loc hu ht
  let μt := volume.restrict (Ioc 0 t)
  have hu0_aem : AEMeasurable (fun r : ℝ ↦ u r 0) μt :=
    (scalarProj0.continuous.comp_aestronglyMeasurable hu_t.1).aemeasurable
  let u0_m : ℝ → ℂ := hu0_aem.mk (fun r : ℝ ↦ u r 0)
  have hu0_meas : Measurable u0_m := hu0_aem.measurable_mk
  have hu0_ae : (fun r ↦ u r 0) =ᵐ[μt] u0_m := hu0_aem.ae_eq_mk
  have hu0_int : Integrable u0_m μt :=
    (scalarProj0.integrable_comp (hu_t.integrableOn ht)).congr hu0_ae
  let G_prod : ℝ → ℝ → ℂ := fun s r ↦
    if r ≤ s then (-(a : ℂ)) * (βk : ℂ) * (Real.exp (-((s - r) * a)) : ℂ) * u0_m r else 0
  have hG_meas : Measurable (Function.uncurry G_prod) := by
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    have hexp_m : Measurable (fun p : ℝ × ℝ ↦ (Real.exp (-((p.1 - p.2) * a)) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          (((measurable_fst.sub measurable_snd).mul_const a).neg))
    exact ((measurable_const.mul hexp_m).mul (hu0_meas.comp measurable_snd))
  let C_e : ℝ := |a| * |βk| * Real.exp (|a| * t)
  have hG_int : Integrable (Function.uncurry G_prod) (μt.prod μt) := by
    have hdom_prod : Integrable (fun p : ℝ × ℝ ↦ C_e * ‖u0_m p.2‖) (μt.prod μt) := by
      simpa only [Function.uncurry_def] using
        (integrable_const (C_e : ℝ) (μ := μt)).mul_prod hu0_int.norm
    refine hdom_prod.mono' hG_meas.aestronglyMeasurable ?_
    have hmem_prod : ∀ᵐ p ∂(μt.prod μt), p.1 ∈ Ioc 0 t ∧ p.2 ∈ Ioc 0 t := by
      dsimp only [μt]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hmem_prod] with p ⟨hs, hr⟩
    dsimp only [Function.uncurry_def, G_prod]
    split_ifs with hrs
    · rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le : Real.exp (-((p.1 - p.2) * a)) ≤ Real.exp (|a| * t) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 := neg_le_abs ((p.1 - p.2) * a)
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hrs)] at h1
        have h2 : (p.1 - p.2) * |a| ≤ t * |a| :=
          mul_le_mul_of_nonneg_right (by linarith [hs.2, hr.1]) (abs_nonneg a)
        linarith [mul_comm t |a|]
      calc (|a| * |βk| * Real.exp (-((p.1 - p.2) * a))) * ‖u0_m p.2‖
          ≤ (|a| * |βk| * Real.exp (|a| * t)) * ‖u0_m p.2‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (norm_nonneg _)
        _ = C_e * ‖u0_m p.2‖ := rfl
    · rw [norm_zero]; exact mul_nonneg (by dsimp [C_e]; positivity) (norm_nonneg _)
  have hswap := integral_integral_swap hG_int
  have hG_slice_s : ∀ s ∈ Ioc 0 t,
      (∫ r, G_prod s r ∂μt) =
        (-(a : ℂ)) * ((βk : ℂ) * ∫ r in Ioc 0 s, (Real.exp (-((s - r) * a)) : ℂ) * u r 0) :=
    fun s hs ↦ by
      have hu0_s : (fun r ↦ u r 0) =ᵐ[volume.restrict (Ioc 0 s)] u0_m :=
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hs.2) hu0_ae
      have hind_eq : (∫ r, G_prod s r ∂μt) =
          ∫ r in Ioc 0 s, (-(a : ℂ)) * (βk : ℂ) * (Real.exp (-((s - r) * a)) : ℂ) * u0_m r := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
        by_cases hr0 : 0 < r <;> by_cases hrs : r ≤ s
        · have hrt : r ≤ t := hrs.trans hs.2
          simp [G_prod, hr0, hrs, hrt]
        · simp [G_prod, Set.indicator_apply, hr0, hrs]
        · simp [G_prod, hr0]
        · simp [G_prod, hr0]
      rw [hind_eq]
      have hc_u : (∫ r in Ioc 0 s,
            (-(a : ℂ)) * (βk : ℂ) * (Real.exp (-((s - r) * a)) : ℂ) * u0_m r) =
          ∫ r in Ioc 0 s,
            (-(a : ℂ)) * ((βk : ℂ) * ((Real.exp (-((s - r) * a)) : ℂ) * u r 0)) := by
        refine integral_congr_ae ?_
        filter_upwards [hu0_s] with r hr
        rw [hr]; ring
      rw [hc_u, integral_const_mul, integral_const_mul]
  have h_lhs_s : (∫ s, (∫ r, G_prod s r ∂μt) ∂μt) =
      ∫ s in Ioc 0 t,
        (-(a : ℂ)) * ((βk : ℂ) * ∫ r in Ioc 0 s, (Real.exp (-((s - r) * a)) : ℂ) * u r 0) :=
    setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) t)) hG_slice_s
  have h_rhs_r : (∫ r, (∫ s, G_prod s r ∂μt) ∂μt) =
      ∫ r in Ioc 0 t,
        ((βk : ℂ) * ((Real.exp (-((t - r) * a)) : ℂ) - 1) * u r 0) := by
    have hinner_r : ∀ r ∈ Ioc 0 t,
        (∫ s, G_prod s r ∂μt) =
          (βk : ℂ) * ((Real.exp (-((t - r) * a)) : ℂ) - 1) * u0_m r := fun r hr ↦ by
      have hind_r : (∫ s, G_prod s r ∂μt) =
          ∫ s in Icc r t, (-(a : ℂ)) * (βk : ℂ) * (Real.exp (-((s - r) * a)) : ℂ) * u0_m r := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        by_cases hrs : r ≤ s <;> by_cases hst : s ≤ t
        · have hs0 : 0 < s := lt_of_lt_of_le hr.1 hrs
          simp [G_prod, hrs, hst, hs0]
        · simp [G_prod, hrs, hst]
        · simp [G_prod, Set.indicator_apply, hrs]
        · simp [G_prod, hrs, hst]
      have h_no_atom : volume.restrict (Icc r t) = volume.restrict (Ioc r t) :=
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
      rw [hind_r, h_no_atom]
      have hpull : (∫ s in Ioc r t,
            (-(a : ℂ)) * (βk : ℂ) * (Real.exp (-((s - r) * a)) : ℂ) * u0_m r) =
          ((βk : ℂ) * u0_m r) * ∫ s in Ioc r t, (-(a : ℂ)) * (Real.exp (-((s - r) * a)) : ℂ) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc r t)) fun s _ ↦ by ring
      have hftc_r : (∫ s in Ioc r t, (-(a : ℂ)) * (Real.exp (-((s - r) * a)) : ℂ)) =
          (Real.exp (-((t - r) * a)) : ℂ) - 1 := by
        have hderR : ∀ s ∈ uIcc r t,
            HasDerivAt (fun τ : ℝ ↦ Real.exp (-((τ - r) * a)))
              (-a * Real.exp (-((s - r) * a))) s := fun s _ ↦ by
          have hdR : HasDerivAt (fun τ : ℝ ↦ -((τ - r) * a)) (-a) s :=
            ((((hasDerivAt_id s).sub_const r).mul_const a).neg).congr_deriv (by ring)
          exact hdR.exp.congr_deriv (by ring)
        have hintR : IntervalIntegrable
            (fun τ : ℝ ↦ -a * Real.exp (-((τ - r) * a))) volume r t :=
          (continuous_const.mul (Real.continuous_exp.comp
            (((continuous_id.sub continuous_const).mul continuous_const).neg))
            ).intervalIntegrable r t
        have hfR := intervalIntegral.integral_eq_sub_of_hasDerivAt hderR hintR
        rw [intervalIntegral.integral_of_le hr.2, sub_self, zero_mul, neg_zero,
          Real.exp_zero] at hfR
        have hintR_on : IntegrableOn (fun τ : ℝ ↦ -a * Real.exp (-((τ - r) * a)))
            (Ioc r t) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2).mp hintR
        have hcomp := Complex.ofRealCLM.integral_comp_comm hintR_on
        have heq_fn : (fun s : ℝ ↦ (-(a : ℂ)) * (Real.exp (-((s - r) * a)) : ℂ)) =
            fun s : ℝ ↦ Complex.ofRealCLM (-a * Real.exp (-((s - r) * a))) :=
          funext fun s ↦ by simp only [Complex.ofRealCLM_apply]; push_cast; ring
        rw [heq_fn, hcomp, Complex.ofRealCLM_apply, hfR]
        push_cast; rfl
      rw [hpull, hftc_r]; ring
    rw [setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) t)) hinner_r]
    refine integral_congr_ae ?_
    filter_upwards [hu0_ae] with r hr
    rw [hr]
  rw [h_lhs_s, h_rhs_r] at hswap
  have hi_1 : IntegrableOn
      (fun s ↦ -(a : ℂ) * ((βk : ℂ) * ∫ r in Ioc 0 s, (Real.exp (-((s - r) * a)) : ℂ) * u r 0))
      (Ioc 0 t) volume :=
    hG_int.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hG_slice_s s hs)
  have hi_2 : IntegrableOn (fun s ↦ (βk : ℂ) * u s 0) (Ioc 0 t) volume :=
    (scalarProj0.integrable_comp (hu_t.integrableOn ht)).const_mul (βk : ℂ)
  rw [integral_add hi_1 hi_2, hswap]
  have hi_e : IntegrableOn (fun r ↦ (βk : ℂ) * ((Real.exp (-((t - r) * a)) : ℂ) * u r 0))
      (Ioc 0 t) volume :=
    (integrableOn_exp_mul_coord ht a hu_t).const_mul (βk : ℂ)
  have hcomb : (∫ r in Ioc 0 t, (βk : ℂ) * ((Real.exp (-((t - r) * a)) : ℂ) - 1) * u r 0) +
      (∫ s in Ioc 0 t, (βk : ℂ) * u s 0) =
      ∫ r in Ioc 0 t, (βk : ℂ) * ((Real.exp (-((t - r) * a)) : ℂ) * u r 0) := by
    have hsub_eq : (fun r ↦ (βk : ℂ) * ((Real.exp (-((t - r) * a)) : ℂ) - 1) * u r 0) =
        fun r ↦ (βk : ℂ) * ((Real.exp (-((t - r) * a)) : ℂ) * u r 0) - (βk : ℂ) * u r 0 :=
      funext fun r ↦ by ring
    rw [hsub_eq, integral_sub hi_e hi_2, sub_add_cancel]
  rw [hcomb, integral_const_mul]

/-- Constructive admissible scalar boundary control and observation channel on `lpDiagSemigroup m`
with zero feedthrough (`D = 0`). -/
@[expose] def lpBoundaryChannel (m : ℕ → ℝ≥0) {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    (γ : ℕ → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ) (hγ : ∀ k : ℕ, |γ k| ≤ Γ)
    (β : ℕ → ℝ) {B_w : ℝ} (hB : 0 ≤ B_w) (hβ : ∀ k : ℕ, |β k| ≤ B_w) :
    AdmissibleControlOperator (lpDiagSemigroup m) (lpDiagSemigroup_isComplexLinear m)
      (lpWeightObsLambda γ hγ) (EuclideanSpace ℂ (Fin 1)) where
  controlAdj := lpWeightControlAdj m hc0 hm β hβ
  feedthrough := 0
  inputMap := lpInputMap m hc0 hm β hB hβ
  inputMap_nonpos := fun {t} u ht ↦ by
    ext k; exact lpInputMapCoord_of_nonpos m β ht u k
  inputMap_congr := fun {t u1 u2} _ h ↦ by
    classical
    ext k; change lpInputMapCoord m β t u1 k = lpInputMapCoord m β t u2 k
    rw [lpInputMapCoord_def, lpInputMapCoord_def]
    have hiff := MemL2Ioc.congr_ae h
    by_cases hc1 : 0 < t ∧ MemL2Ioc t u1
    · have hc2 : 0 < t ∧ MemL2Ioc t u2 := ⟨hc1.1, hiff.mp hc1.2⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hc1 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hc2 hn]
      refine congrArg ((β k : ℂ) * ·) (integral_congr_ae ?_)
      filter_upwards [h] with s hs; rw [hs]
    · have hc2 : ¬ (0 < t ∧ MemL2Ioc t u2) := fun ⟨hp, hm2⟩ ↦ hc1 ⟨hp, hiff.mpr hm2⟩
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hc1,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hc2]
  inputMap_add := fun t {u1 u2} hu1 hu2 ↦ by
    by_cases ht : 0 < t
    · ext k
      have hi1 := integrableOn_exp_mul_coord ht.le (m k) (MemL2Ioc.of_memL2Loc hu1 ht.le)
      have hi2 := integrableOn_exp_mul_coord ht.le (m k) (MemL2Ioc.of_memL2Loc hu2 ht.le)
      rw [lpInputMap_apply_of_pos_memL2Ioc hc0 hm hB hβ ht
          (MemL2Ioc.of_memL2Loc (hu1.add hu2) ht.le) k,
        lp.coeFn_add, Pi.add_apply,
        lpInputMap_apply_of_pos_memL2Ioc hc0 hm hB hβ ht (MemL2Ioc.of_memL2Loc hu1 ht.le) k,
        lpInputMap_apply_of_pos_memL2Ioc hc0 hm hB hβ ht (MemL2Ioc.of_memL2Loc hu2 ht.le) k,
        ← mul_add, ← integral_add hi1 hi2]
      refine congrArg ((β k : ℂ) * ·)
        (setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) t)) fun s _ ↦ ?_)
      simp [PiLp.add_apply, mul_add]
    · ext k; change lpInputMapCoord m β t _ k =
        lpInputMapCoord m β t u1 k + lpInputMapCoord m β t u2 k
      rw [lpInputMapCoord_of_nonpos m β (not_lt.mp ht),
        lpInputMapCoord_of_nonpos m β (not_lt.mp ht),
        lpInputMapCoord_of_nonpos m β (not_lt.mp ht), add_zero]
  inputMap_smul := fun t c {u} hu ↦ by
    by_cases ht : 0 < t
    · ext k
      rw [lpInputMap_apply_of_pos_memL2Ioc hc0 hm hB hβ ht
          (MemL2Ioc.of_memL2Loc (hu.const_smul c) ht.le) k,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lpInputMap_apply_of_pos_memL2Ioc hc0 hm hB hβ ht (MemL2Ioc.of_memL2Loc hu ht.le) k,
        ← mul_assoc, mul_comm c (β k : ℂ), mul_assoc]
      refine congrArg ((β k : ℂ) * ·) ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) t)) fun s _ ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    · ext k; change lpInputMapCoord m β t _ k = c * lpInputMapCoord m β t u k
      rw [lpInputMapCoord_of_nonpos m β (not_lt.mp ht),
        lpInputMapCoord_of_nonpos m β (not_lt.mp ht), mul_zero]
  inputMap_cocycle := fun {s t u} hs ht hu ↦ by
    refine lp.ext (funext fun k ↦ ?_)
    have hlhs := lpInputMap_apply_of_memL2Loc hc0 hm hB hβ (add_nonneg hs ht) hu k
    have hrhs1 := lpDiagSemigroup_realOperator_apply m hs (lpInputMap m hc0 hm β hB hβ t u) k
    have hrhs2 := lpInputMap_apply_of_memL2Loc hc0 hm hB hβ ht hu k
    have hrhs3 := lpInputMap_apply_of_memL2Loc hc0 hm hB hβ hs (hu.shift ht) k
    have hrhs : ((lpDiagSemigroup m).realOperator s (lpInputMap m hc0 hm β hB hβ t u) +
        lpInputMap m hc0 hm β hB hβ s (fun r ↦ u (r + t))) k =
        (Real.exp (-(s * (m k : ℝ))) : ℂ) *
          ((β k : ℂ) * ∫ r in Ioc 0 t, (Real.exp (-((t - r) * (m k : ℝ))) : ℂ) * u r 0) +
        (β k : ℂ) * ∫ r in Ioc 0 s,
          (Real.exp (-((s - r) * (m k : ℝ))) : ℂ) * u (r + t) 0 :=
      congrArg₂ (· + ·) (hrhs1.trans (congrArg _ hrhs2)) hrhs3
    refine hlhs.trans (Eq.trans ?_ hrhs.symm)
    have hi_tot := integrableOn_exp_mul_coord (add_nonneg hs ht) (m k)
      (MemL2Ioc.of_memL2Loc hu (add_nonneg hs ht))
    have hii1 : IntervalIntegrable
        (fun r ↦ (Real.exp (-((s + t - r) * (m k : ℝ))) : ℂ) * u r 0) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
        (hi_tot.mono_set (Ioc_subset_Ioc_right (by linarith)))
    have hii2 : IntervalIntegrable
        (fun r ↦ (Real.exp (-((s + t - r) * (m k : ℝ))) : ℂ) * u r 0) volume t (s + t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (hi_tot.mono_set (fun r hr ↦ ⟨lt_of_le_of_lt ht hr.1, hr.2⟩))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hii1 hii2
    rw [intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le (by linarith : t ≤ s + t),
      intervalIntegral.integral_of_le (add_nonneg hs ht)] at hsplit
    rw [← hsplit, mul_add]
    congr 1
    · rw [← mul_assoc, mul_comm (Real.exp _ : ℂ) (β k : ℂ), mul_assoc]
      refine congrArg ((β k : ℂ) * ·) ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) t)) fun r _ ↦ ?_
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 1; congr 2; ring
    · refine congrArg ((β k : ℂ) * ·) ?_
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun r ↦ (Real.exp (-((s + t - r) * (m k : ℝ))) : ℂ) * u r 0) t (a := 0) (b := s)
      rw [zero_add, intervalIntegral.integral_of_le hs,
        intervalIntegral.integral_of_le (by linarith : t ≤ s + t)] at hcomp
      rw [← hcomp]
      refine setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) s)) fun r _ ↦ ?_
      have hsub_t : s + t - (r + t) = s - r := by ring
      rw [hsub_t]
  inputMap_bound_unit := by
    let C_in : ℝ := Real.sqrt (B_w ^ 2 + B_w ^ 2 * (1 / (2 * c0)) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹)
    refine ⟨C_in, Real.sqrt_nonneg _, fun {t u} ht ht1 _ ↦ ?_⟩
    have hC_sq : C_in ^ 2 = B_w ^ 2 + B_w ^ 2 * (1 / (2 * c0)) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹ :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _)
        (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)))
    rw [heatState1D_norm_sq_eq, hC_sq]
    have hsum_dom : Summable fun k : ℕ ↦
        ((if k = 0 then B_w ^ 2 else 0) +
          B_w ^ 2 * (1 / (2 * c0)) * ((k : ℝ) ^ 2)⁻¹) * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 :=
      ((summable_single_zero (B_w ^ 2)).add
        (pSeries_two_summable.mul_left (B_w ^ 2 * (1 / (2 * c0))))).mul_right _
    refine (Summable.tsum_le_tsum (fun k ↦ ?_)
      (heatState1D_summable_norm_sq (lpInputMap m hc0 hm β hB hβ t u)) hsum_dom).trans ?_
    · refine (norm_sq_lpInputMapCoord_le hc0 hm hB hβ ht u k).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte]
        have hBt : B_w ^ 2 * t ≤ B_w ^ 2 := mul_le_of_le_one_right (sq_nonneg B_w) ht1
        have hnn : 0 ≤ B_w ^ 2 * (1 / (2 * c0)) * (((0 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
        linarith
      · simp [hk]
    · rw [tsum_mul_right, (summable_single_zero (B_w ^ 2)).tsum_add
        (pSeries_two_summable.mul_left _), tsum_ite_eq, tsum_mul_left]
  inputMap_weak := fun {u} hu t phi ht ↦ by
    have hadj : ((lpDiagSemigroup m).complexGenerator
        (lpDiagSemigroup_isComplexLinear m)).adjoint = lpDiagGenerator m := by
      rw [lpDiagSemigroup_complexGenerator_eq, lpDiagGenerator_adjoint_eq]
    have hphi_dom : (phi : HeatState1D) ∈ (lpDiagGenerator m).domain :=
      (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ (phi : HeatState1D) ∈ T.domain)
        hadj).mp phi.property
    let phi_d : (lpDiagGenerator m).domain := ⟨(phi : HeatState1D), hphi_dom⟩
    have hadj_coord : ∀ k : ℕ,
        ((lpDiagSemigroup m).complexGenerator
          (lpDiagSemigroup_isComplexLinear m)).adjoint phi k =
        -(m k : ℂ) * (phi : HeatState1D) k := fun k ↦ by
      rw [linearPMap_apply_eq hadj phi phi_d rfl]; exact lpDiagGenerator_apply m phi_d k
    have hphi_sum : Summable fun k : ℕ ↦ ‖(phi : HeatState1D) k‖ :=
      summable_norm_iff.mpr (summable_of_mem_lpDiagGenerator_domain hc0 hm hphi_dom)
    let z := fun s ↦ lpInputMap m hc0 hm β hB hβ s u
    have h_mode_eq : ∀ k : ℕ,
        ⟪z t k, (phi : HeatState1D) k⟫_ℂ =
          ∫ s in Ioc 0 t,
            (⟪z s k, ((lpDiagSemigroup m).complexGenerator
                (lpDiagSemigroup_isComplexLinear m)).adjoint phi k⟫_ℂ +
              (phi : HeatState1D) k * starRingEnd ℂ ((β k : ℂ) * u s 0)) := fun k ↦ by
      have hm_w := mode_integral_weak ht (m k : ℝ) (β k) hu
      have hzk_t : z t k = (β k : ℂ) *
          ∫ r in Ioc 0 t, (Real.exp (-((t - r) * (m k : ℝ))) : ℂ) * u r 0 :=
        lpInputMap_apply_of_memL2Loc hc0 hm hB hβ ht hu k
      have hm_w' : z t k = ∫ s in Ioc 0 t, (-(m k : ℂ) * z s k + (β k : ℂ) * u s 0) := by
        rw [hzk_t, hm_w]
        refine setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) t))
          fun s hs ↦ ?_
        rw [← lpInputMap_apply_of_memL2Loc hc0 hm hB hβ hs.1.le hu k]
      have hconj := congrArg (fun v : ℂ ↦ (phi : HeatState1D) k * starRingEnd ℂ v) hm_w'
      dsimp only at hconj
      rw [← integral_conj, ← integral_const_mul] at hconj
      rw [RCLike.inner_apply, hconj]
      refine setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) t)) fun s _ ↦ ?_
      rw [hadj_coord k, RCLike.inner_apply]
      simp only [map_add, map_mul, map_neg, Complex.conj_ofReal]
      ring
    let F_k : ℕ → ℝ → ℂ := fun k s ↦
      ⟪z s k, ((lpDiagSemigroup m).complexGenerator
          (lpDiagSemigroup_isComplexLinear m)).adjoint phi k⟫_ℂ +
        (phi : HeatState1D) k * starRingEnd ℂ ((β k : ℂ) * u s 0)
    have hFk_int : ∀ k : ℕ, Integrable (F_k k) (volume.restrict (Ioc 0 t)) := fun k ↦ by
      have hz_i : IntegrableOn (fun s ↦ z s k) (Ioc 0 t) volume :=
        (((continuousOn_lpInputMap_coord hc0 hm hB hβ hu k).mono Icc_subset_Ici_self
          ).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hu_i : IntegrableOn (fun s ↦ u s 0) (Ioc 0 t) volume :=
        scalarProj0.integrable_comp
          ((MemL2Ioc.of_memL2Loc hu ht).integrableOn ht)
      have h1 : IntegrableOn (fun s ↦
          (((lpDiagSemigroup m).complexGenerator
              (lpDiagSemigroup_isComplexLinear m)).adjoint phi k) *
            starRingEnd ℂ (z s k)) (Ioc 0 t) volume :=
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp hz_i).const_mul _
      have h2 : IntegrableOn (fun s ↦
          ((phi : HeatState1D) k * (β k : ℂ)) * starRingEnd ℂ (u s 0)) (Ioc 0 t) volume :=
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp hu_i).const_mul _
      refine (h1.add h2).congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
      simp only [F_k, Pi.add_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    have hFk_sum : Summable fun k : ℕ ↦ ∫ s in Ioc 0 t, ‖F_k k s‖ := by
      let U2 : ℝ := ∫ r in Ioc 0 t, ‖u r‖ ^ 2
      let U1 : ℝ := ∫ r in Ioc 0 t, ‖u r‖
      let ψ_adj := ((lpDiagSemigroup m).complexGenerator
        (lpDiagSemigroup_isComplexLinear m)).adjoint phi
      have hdom_k : ∀ k : ℕ, ∫ s in Ioc 0 t, ‖F_k k s‖ ≤
          t * ((1 / 2) * ((if k = 0 then B_w ^ 2 * t
            else B_w ^ 2 * (1 / (2 * c0)) * ((k : ℝ) ^ 2)⁻¹) * U2 + ‖ψ_adj k‖ ^ 2)) +
          B_w * U1 * ‖(phi : HeatState1D) k‖ := fun k ↦ by
        let C_k : ℝ := (1 / 2) * ((if k = 0 then B_w ^ 2 * t
          else B_w ^ 2 * (1 / (2 * c0)) * ((k : ℝ) ^ 2)⁻¹) * U2 + ‖ψ_adj k‖ ^ 2)
        have hpt : ∀ s ∈ Ioc 0 t, ‖F_k k s‖ ≤
            C_k + B_w * ‖(phi : HeatState1D) k‖ * ‖u s‖ := fun s hs ↦ by
          have htri : ‖F_k k s‖ ≤ ‖z s k‖ * ‖ψ_adj k‖ +
              B_w * ‖(phi : HeatState1D) k‖ * ‖u s‖ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
            · rw [norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              calc ‖(phi : HeatState1D) k‖ * (|β k| * ‖u s 0‖)
                  ≤ ‖(phi : HeatState1D) k‖ * (B_w * ‖u s‖) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul (hβ k) (PiLp.norm_apply_le (u s) 0) (norm_nonneg _) hB)
                      (norm_nonneg _)
                _ = B_w * ‖(phi : HeatState1D) k‖ * ‖u s‖ := by ring
          have hz_sq : ‖z s k‖ ^ 2 ≤
              (if k = 0 then B_w ^ 2 * t
                else B_w ^ 2 * (1 / (2 * c0)) * ((k : ℝ) ^ 2)⁻¹) * U2 := by
            refine (norm_sq_lpInputMapCoord_le hc0 hm hB hβ hs.1.le u k).trans ?_
            have hU_sub : (∫ r in Ioc 0 s, ‖u r‖ ^ 2) ≤ U2 :=
              setIntegral_mono_set (hu.integrableOn_norm_sq ht)
                (Eventually.of_forall fun _ ↦ sq_nonneg _)
                (Eventually.of_forall fun _ hr ↦ ⟨hr.1, hr.2.trans hs.2⟩)
            by_cases hk0 : k = 0
            · subst hk0; simp only [↓reduceIte]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)) hU_sub
                (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
            · simp only [hk0, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left hU_sub (by positivity)
          have ham : ‖z s k‖ * ‖ψ_adj k‖ ≤ (1 / 2) * (‖z s k‖ ^ 2 + ‖ψ_adj k‖ ^ 2) := by
            nlinarith [sq_nonneg (‖z s k‖ - ‖ψ_adj k‖)]
          dsimp only [C_k]; linarith
        have hi_c : IntegrableOn (fun _ : ℝ ↦ C_k) (Ioc 0 t) volume :=
          integrableOn_Ioc_const t C_k
        have hi_u : IntegrableOn (fun s ↦ (B_w * ‖(phi : HeatState1D) k‖) * ‖u s‖)
            (Ioc 0 t) volume :=
          (((MemL2Ioc.of_memL2Loc hu ht).integrableOn ht).norm).const_mul _
        refine (setIntegral_mono_on (hFk_int k).norm (hi_c.add hi_u) measurableSet_Ioc hpt
          ).trans ?_
        simp only [Pi.add_apply]
        rw [integral_add hi_c hi_u, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal ht, smul_eq_mul, integral_const_mul]
        dsimp only [U1, C_k]; ring_nf; exact le_rfl
      have hs1 : Summable fun k : ℕ ↦
          (if k = 0 then B_w ^ 2 * t else B_w ^ 2 * (1 / (2 * c0)) * ((k : ℝ) ^ 2)⁻¹) * U2 := by
        refine Summable.mul_right _ ?_
        refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun k ↦ ?_)
          ((summable_single_zero (B_w ^ 2 * t)).add
            (pSeries_two_summable.mul_left (B_w ^ 2 * (1 / (2 * c0)))))
        by_cases hk : k = 0 <;> simp [hk]
      have hs_all := (((hs1.add (heatState1D_summable_norm_sq ψ_adj)).mul_left (1 / 2)).mul_left t
        ).add (hphi_sum.mul_left (B_w * U1))
      exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hdom_k hs_all
    rw [lp.inner_eq_tsum]
    have hlhs : (∑' i : ℕ, ⟪z t i, (phi : HeatState1D) i⟫_ℂ) =
        ∑' k : ℕ, ∫ s in Ioc 0 t, F_k k s := tsum_congr h_mode_eq
    rw [hlhs, integral_tsum_of_summable_integral_norm hFk_int hFk_sum]
    refine setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) t)) fun s _ ↦ ?_
    have hs_a : Summable fun k : ℕ ↦ ⟪z s k, ((lpDiagSemigroup m).complexGenerator
        (lpDiagSemigroup_isComplexLinear m)).adjoint phi k⟫_ℂ :=
      lp.summable_inner (z s) _
    have hs_b : Summable fun k : ℕ ↦
        (phi : HeatState1D) k * starRingEnd ℂ ((β k : ℂ) * u s 0) := by
      have hs_p := summable_bounded_real_mul hβ
        (summable_of_mem_lpDiagGenerator_domain hc0 hm hphi_dom)
      exact (hs_p.mul_left (starRingEnd ℂ (u s 0))).congr fun k ↦ by
        simp only [map_mul, Complex.conj_ofReal]; ring
    rw [show (fun k ↦ F_k k s) = _ from rfl, hs_a.tsum_add hs_b, ← lp.inner_eq_tsum]
    congr 1
    rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      RCLike.inner_apply, lpWeightControlAdj_apply_zero, ← tsum_mul_right]
    exact tsum_congr fun k ↦ by simp only [map_mul, Complex.conj_ofReal]; ring
  traj_obs_l2 := by
    let M_K1 : ℝ := 1 + (1 / c0) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹
    refine ⟨Γ * B_w * M_K1, by
      have hnn : 0 ≤ (1 / c0) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹ :=
        mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
      dsimp [M_K1]; positivity, fun {u} hu ↦ ?_⟩
    let y : ℝ → EuclideanSpace ℂ (Fin 1) := fun t ↦
      (∑' k : ℕ, (γ k : ℂ) * lpInputMap m hc0 hm β hB hβ t u k) • scalarOne
    have hae_sum : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
        Summable fun k : ℕ ↦ lpInputMap m hc0 hm β hB hβ t u k := by
      have hcov : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1) := by
        ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
        exact ⟨fun ht ↦ ⟨⌊t⌋₊, ht, (Nat.lt_floor_add_one t).le⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
      rw [hcov, ae_restrict_iUnion_iff]
      intro n
      exact (lpInputMap_l1_l2_bound hc0 hm hB hβ hu (by positivity : (0 : ℝ) < (n : ℝ) + 1)).1
    have hy_aem : AEStronglyMeasurable y (volume.restrict (Ioi 0)) := by
      let y_N : ℕ → ℝ → EuclideanSpace ℂ (Fin 1) := fun N t ↦
        (∑ k ∈ Finset.range N, (γ k : ℂ) * lpInputMap m hc0 hm β hB hβ t u k) • scalarOne
      have hyN_aem : ∀ N : ℕ, AEStronglyMeasurable (y_N N) (volume.restrict (Ioi 0)) := fun N ↦ by
        have hc : ContinuousOn
            (fun t ↦ ∑ k ∈ Finset.range N, (γ k : ℂ) * lpInputMap m hc0 hm β hB hβ t u k)
            (Ici 0) :=
          finset_continuousOn _ fun k _ ↦
            continuousOn_const.mul (continuousOn_lpInputMap_coord hc0 hm hB hβ hu k)
        exact ((hc.smul continuousOn_const).mono Ioi_subset_Ici_self).aestronglyMeasurable
          measurableSet_Ioi
      refine aestronglyMeasurable_of_tendsto_ae atTop hyN_aem ?_
      filter_upwards [hae_sum] with t ht_sum
      exact ((summable_bounded_real_mul hγ ht_sum).hasSum.tendsto_sum_nat).smul_const scalarOne
    have hy_int_T : ∀ {T : ℝ}, 0 < T →
        let M_KT : ℝ := T + (1 / c0) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹
        IntegrableOn (fun t ↦ ‖y t‖ ^ 2) (Ioc 0 T) volume ∧
          ∫ t in Ioc 0 T, ‖y t‖ ^ 2 ≤ (Γ * B_w * M_KT) ^ 2 * ∫ s in Ioc 0 T, ‖u s‖ ^ 2 := by
      intro T hT M_KT
      obtain ⟨hae_T, hlint_T⟩ := lpInputMap_l1_l2_bound hc0 hm hB hβ hu hT
      have hpt_T : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
          ENNReal.ofReal (‖y t‖ ^ 2) ≤
            ENNReal.ofReal (Γ ^ 2) *
              (∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖) ^ 2 := by
        filter_upwards [hae_T] with t ht_sum
        have hy_eq : y t = lpWeightObsLambda γ hγ ⟨lpInputMap m hc0 hm β hB hβ t u, ht_sum⟩ := rfl
        have hn_le : ‖y t‖ ≤ Γ * ∑' k : ℕ, ‖lpInputMap m hc0 hm β hB hβ t u k‖ := by
          rw [hy_eq]; exact norm_lpWeightObsLambda_le hγ _
        have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hn_le 2
        rw [mul_pow] at hsq_le
        refine (ENNReal.ofReal_le_ofReal hsq_le).trans ?_
        rw [ENNReal.ofReal_mul (sq_nonneg Γ)]
        refine mul_le_mul_right ?_ _
        rw [ENNReal.ofReal_pow (tsum_nonneg fun _ ↦ norm_nonneg _),
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (summable_norm_iff.mpr ht_sum)]
      have hlint_y : (∫⁻ t in Ioc 0 T, ENNReal.ofReal (‖y t‖ ^ 2)) ≤
          ENNReal.ofReal ((Γ * B_w * M_KT) ^ 2 * ∫ s in Ioc 0 T, ‖u s‖ ^ 2) := by
        calc (∫⁻ t in Ioc 0 T, ENNReal.ofReal (‖y t‖ ^ 2))
            ≤ ∫⁻ t in Ioc 0 T, ENNReal.ofReal (Γ ^ 2) *
                (∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖) ^ 2 :=
              lintegral_mono_ae hpt_T
          _ = ENNReal.ofReal (Γ ^ 2) * ∫⁻ t in Ioc 0 T,
                (∑' k : ℕ, ENNReal.ofReal ‖lpInputMap m hc0 hm β hB hβ t u k‖) ^ 2 := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal (Γ ^ 2) *
                ENNReal.ofReal (B_w ^ 2 * M_KT ^ 2 * ∫ s in Ioc 0 T, ‖u s‖ ^ 2) :=
              mul_le_mul_right hlint_T _
          _ = ENNReal.ofReal ((Γ * B_w * M_KT) ^ 2 * ∫ s in Ioc 0 T, ‖u s‖ ^ 2) := by
              rw [← ENNReal.ofReal_mul (sq_nonneg Γ)]; congr 1; ring
      have hy_aem_T : AEStronglyMeasurable (fun t ↦ ‖y t‖ ^ 2) (volume.restrict (Ioc 0 T)) :=
        ((hy_aem.mono_set Ioc_subset_Ioi_self).norm).pow 2
      have hint_T : IntegrableOn (fun t ↦ ‖y t‖ ^ 2) (Ioc 0 T) volume := by
        refine ⟨hy_aem_T, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact hlint_y.trans_lt ENNReal.ofReal_lt_top
      refine ⟨hint_T, ?_⟩
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_y
      have hM_nn : 0 ≤ (Γ * B_w * M_KT) ^ 2 * ∫ s in Ioc 0 T, ‖u s‖ ^ 2 :=
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_T (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
        ENNReal.toReal_ofReal hM_nn] at htr
      exact htr
    refine ⟨y, ⟨hy_aem, fun T hT ↦ (hy_int_T hT).1⟩, ?_, (hy_int_T zero_lt_one).2⟩
    filter_upwards [hae_sum] with t ht_sum
    exact ⟨ht_sum, by simp only [zero_apply, add_zero]; rfl⟩

/-! ### 2. Unforced Semigroup Observation $L^2$-Regularity -/

theorem heatState1D_norm_coord_le (z : HeatState1D) (k : ℕ) : ‖z k‖ ≤ ‖z‖ := by
  have hsq : ‖z k‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [heatState1D_norm_sq_eq]
    exact (heatState1D_summable_norm_sq z).le_tsum k fun _ _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (z k), norm_nonneg z]

theorem summable_lpDiagSemigroup_of_pos {m : ℕ → ℝ≥0} {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    {t : ℝ} (ht : 0 < t) (x0 : HeatState1D) :
    Summable fun k : ℕ ↦ (lpDiagSemigroup m).realOperator t x0 k := by
  rw [← summable_norm_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_single_zero ‖x0 0‖).add
      (pSeries_two_summable.mul_left (‖x0‖ * (1 / (t * c0)))))
  rw [lpDiagSemigroup_realOperator_apply m ht.le,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte]
    have he1 : Real.exp (-(t * (m 0 : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (NNReal.coe_nonneg (m 0))))
    have hnn : 0 ≤ ‖x0‖ * (1 / (t * c0)) * (((0 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
    nlinarith [norm_nonneg (x0 0)]
  · simp only [hk, ↓reduceIte, zero_add]
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have htm_le : t * (c0 * ((k : ℝ) ^ 2)) ≤ Real.exp (t * (m k : ℝ)) := by
      have h1 : t * (c0 * ((k : ℝ) ^ 2)) ≤ t * (m k : ℝ) :=
        mul_le_mul_of_nonneg_left (hm k hk) ht.le
      linarith [Real.add_one_le_exp (t * (m k : ℝ))]
    have hexp_le : Real.exp (-(t * (m k : ℝ))) ≤ (1 / (t * c0)) * ((k : ℝ) ^ 2)⁻¹ := by
      rw [Real.exp_neg]
      refine (inv_anti₀ (by positivity : 0 < t * (c0 * ((k : ℝ) ^ 2))) htm_le).trans_eq ?_
      field_simp [ht.ne', hc0.ne', hkpos.ne']
    calc Real.exp (-(t * (m k : ℝ))) * ‖x0 k‖
        ≤ ((1 / (t * c0)) * ((k : ℝ) ^ 2)⁻¹) * ‖x0‖ :=
          mul_le_mul hexp_le (heatState1D_norm_coord_le x0 k) (norm_nonneg _) (by positivity)
      _ = ‖x0‖ * (1 / (t * c0)) * ((k : ℝ) ^ 2)⁻¹ := by ring

/-- Unforced observation $L^2_{\mathrm{loc}}$ regularity and unit-interval $L^2$ admissibility for
`lpDiagSemigroup m` with `lpWeightObsLambda γ hγ`. -/
theorem lpDiag_unforced_obs_l2 (m : ℕ → ℝ≥0) {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    (γ : ℕ → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ) (hγ : ∀ k : ℕ, |γ k| ≤ Γ) :
    ∃ C_obs : ℝ, 0 ≤ C_obs ∧ ∀ x0 : HeatState1D,
      ∃ y : ℝ → EuclideanSpace ℂ (Fin 1), MemL2Loc y ∧
        (∀ᵐ t ∂(volume.restrict (Ioi 0)),
          ∃ hx : (lpDiagSemigroup m).realOperator t x0 ∈ (lpWeightObsLambda γ hγ).domain,
            y t = lpWeightObsLambda γ hγ ⟨(lpDiagSemigroup m).realOperator t x0, hx⟩) ∧
        ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤ C_obs ^ 2 * ‖x0‖ ^ 2 := by
  let P2 : ℝ := ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹
  have hP2_nn : 0 ≤ P2 := tsum_nonneg fun _ ↦ by positivity
  let C_obs : ℝ := Real.sqrt (2 * Γ ^ 2 * (1 + (1 / c0) * P2))
  refine ⟨C_obs, Real.sqrt_nonneg _, fun x0 ↦ ?_⟩
  let y : ℝ → EuclideanSpace ℂ (Fin 1) := fun t ↦
    (∑' k : ℕ, (γ k : ℂ) * (lpDiagSemigroup m).realOperator t x0 k) • scalarOne
  let y_N : ℕ → ℝ → EuclideanSpace ℂ (Fin 1) := fun N t ↦
    (∑ k ∈ Finset.range N, (γ k : ℂ) * ((Real.exp (-(t * (m k : ℝ))) : ℂ) * x0 k)) • scalarOne
  have hyN_cont : ∀ N : ℕ, Continuous (y_N N) := fun N ↦
    (finset_continuous _ fun k _ ↦ continuous_const.mul
      ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg))).mul
        continuous_const)).smul continuous_const
  have hyN_tendsto : ∀ {t : ℝ}, 0 < t → Tendsto (fun N ↦ y_N N t) atTop (nhds (y t)) :=
    fun {t} ht ↦ by
      have hs := summable_bounded_real_mul hγ (summable_lpDiagSemigroup_of_pos hc0 hm ht x0)
      have hterm : ∀ k : ℕ, (γ k : ℂ) * (lpDiagSemigroup m).realOperator t x0 k =
          (γ k : ℂ) * ((Real.exp (-(t * (m k : ℝ))) : ℂ) * x0 k) := fun k ↦ by
        rw [lpDiagSemigroup_realOperator_apply m ht.le]
      simpa only [y, y_N, hterm] using hs.hasSum.tendsto_sum_nat.smul_const scalarOne
  have hy_aem : AEStronglyMeasurable y (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ (hyN_cont N).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hyN_tendsto ht)
  have hScalarOne : ‖scalarOne‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; simp
  have hy_bound_T : ∀ {T : ℝ}, 0 < T →
      IntegrableOn (fun t ↦ ‖y t‖ ^ 2) (Ioc 0 T) volume ∧
        ∫ t in Ioc 0 T, ‖y t‖ ^ 2 ≤ 2 * Γ ^ 2 * (T + (1 / c0) * P2) * ‖x0‖ ^ 2 := by
    intro T hT
    let M_T : ℝ := 2 * Γ ^ 2 * (T + (1 / c0) * P2) * ‖x0‖ ^ 2
    have hMT_nn : 0 ≤ M_T := by dsimp [M_T]; positivity
    have hN_int : ∀ N : ℕ, (∫ t in Ioc 0 T, ‖y_N N t‖ ^ 2) ≤ M_T := fun N ↦ by
      let I_N : Finset ℕ := (Finset.range N).erase 0
      have hpt_N : ∀ t ∈ Ioc 0 T, ‖y_N N t‖ ^ 2 ≤
          2 * Γ ^ 2 * ‖x0‖ ^ 2 +
            2 * Γ ^ 2 * ∑ j ∈ I_N, ∑ k ∈ I_N,
              (‖x0 j‖ * ‖x0 k‖) * Real.exp (-(t * ((m j : ℝ) + (m k : ℝ)))) := fun t ht ↦ by
        have hn1 : ‖y_N N t‖ ≤ Γ * ‖x0‖ +
            Γ * ∑ k ∈ I_N, Real.exp (-(t * (m k : ℝ))) * ‖x0 k‖ := by
          dsimp only [y_N]
          rw [norm_smul, hScalarOne, mul_one]
          refine (norm_sum_le _ _).trans ?_
          have hterm_b : ∀ k : ℕ,
              ‖(γ k : ℂ) * ((Real.exp (-(t * (m k : ℝ))) : ℂ) * x0 k)‖ ≤
                Γ * (Real.exp (-(t * (m k : ℝ))) * ‖x0 k‖) := fun k ↦ by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_right (hγ k) (by positivity)
          refine (Finset.sum_le_sum fun k _ ↦ hterm_b k).trans ?_
          rw [← Finset.mul_sum]
          by_cases hN0 : 0 ∈ Finset.range N
          · rw [← Finset.add_sum_erase _ _ hN0, mul_add]
            refine add_le_add ?_ le_rfl
            have he0 : Real.exp (-(t * (m 0 : ℝ))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.1.le (m 0).2))
            calc Γ * (Real.exp (-(t * (m 0 : ℝ))) * ‖x0 0‖)
                ≤ Γ * (1 * ‖x0‖) := mul_le_mul_of_nonneg_left
                    (mul_le_mul he0 (heatState1D_norm_coord_le x0 0) (norm_nonneg _) zero_le_one) hΓ
              _ = Γ * ‖x0‖ := by ring
          · have hI_eq : I_N = Finset.range N := Finset.erase_eq_of_notMem hN0
            rw [hI_eq]
            linarith [mul_nonneg hΓ (norm_nonneg x0)]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hn1 2
        have h2ab : (Γ * ‖x0‖ + Γ * ∑ k ∈ I_N, Real.exp (-(t * (m k : ℝ))) * ‖x0 k‖) ^ 2 ≤
            2 * (Γ * ‖x0‖) ^ 2 +
              2 * (Γ * ∑ k ∈ I_N, Real.exp (-(t * (m k : ℝ))) * ‖x0 k‖) ^ 2 := by
          nlinarith [sq_nonneg (Γ * ‖x0‖ - Γ * ∑ k ∈ I_N, Real.exp (-(t * (m k : ℝ))) * ‖x0 k‖)]
        have hexp_sum : (∑ k ∈ I_N, Real.exp (-(t * (m k : ℝ))) * ‖x0 k‖) ^ 2 =
            ∑ j ∈ I_N, ∑ k ∈ I_N,
              (‖x0 j‖ * ‖x0 k‖) * Real.exp (-(t * ((m j : ℝ) + (m k : ℝ)))) := by
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have he : Real.exp (-(t * (m j : ℝ))) * Real.exp (-(t * (m k : ℝ))) =
              Real.exp (-(t * ((m j : ℝ) + (m k : ℝ)))) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (Real.exp (-(t * (m j : ℝ))) * ‖x0 j‖) * (Real.exp (-(t * (m k : ℝ))) * ‖x0 k‖)
              = (‖x0 j‖ * ‖x0 k‖) *
                  (Real.exp (-(t * (m j : ℝ))) * Real.exp (-(t * (m k : ℝ)))) := by ring
            _ = (‖x0 j‖ * ‖x0 k‖) * Real.exp (-(t * ((m j : ℝ) + (m k : ℝ)))) := by rw [he]
        calc ‖y_N N t‖ ^ 2
            ≤ 2 * (Γ * ‖x0‖) ^ 2 +
                2 * (Γ * ∑ k ∈ I_N, Real.exp (-(t * (m k : ℝ))) * ‖x0 k‖) ^ 2 := hsq.trans h2ab
          _ = 2 * Γ ^ 2 * ‖x0‖ ^ 2 +
                2 * Γ ^ 2 * ∑ j ∈ I_N, ∑ k ∈ I_N,
                  (‖x0 j‖ * ‖x0 k‖) * Real.exp (-(t * ((m j : ℝ) + (m k : ℝ)))) := by
              rw [mul_pow, mul_pow, hexp_sum]; ring
      have hint_lhs : IntegrableOn (fun t ↦ ‖y_N N t‖ ^ 2) (Ioc 0 T) volume :=
        ((((hyN_cont N).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self)
      have hint_exp : ∀ j k : ℕ, IntegrableOn
          (fun t ↦ (‖x0 j‖ * ‖x0 k‖) * Real.exp (-(t * ((m j : ℝ) + (m k : ℝ)))))
          (Ioc 0 T) volume := fun j k ↦
        (((continuous_const.mul (Real.continuous_exp.comp
          ((continuous_id.mul continuous_const).neg))).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self)
      have hint_c : IntegrableOn (fun _ : ℝ ↦ 2 * Γ ^ 2 * ‖x0‖ ^ 2) (Ioc 0 T) volume :=
        integrableOn_Ioc_const T (2 * Γ ^ 2 * ‖x0‖ ^ 2)
      have hint_sum : IntegrableOn
          (fun t ↦ ∑ j ∈ I_N, ∑ k ∈ I_N,
            (‖x0 j‖ * ‖x0 k‖) * Real.exp (-(t * ((m j : ℝ) + (m k : ℝ)))))
          (Ioc 0 T) volume :=
        finset_integrableOn _ fun j _ ↦ finset_integrableOn _ fun k _ ↦ hint_exp j k
      refine (setIntegral_mono_on hint_lhs (hint_c.add (hint_sum.const_mul (2 * Γ ^ 2)))
        measurableSet_Ioc hpt_N).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add hint_c (hint_sum.const_mul _), setIntegral_const, Measure.real,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le, smul_eq_mul, integral_const_mul,
        finset_integral _ fun j _ ↦ finset_integrableOn _ fun k _ ↦ hint_exp j k]
      have hdouble_le : (∑ j ∈ I_N, ∫ t in Ioc 0 T, ∑ k ∈ I_N,
            (‖x0 j‖ * ‖x0 k‖) * Real.exp (-(t * ((m j : ℝ) + (m k : ℝ))))) ≤
          (1 / c0) * P2 * ‖x0‖ ^ 2 := by
        have hstep_jk : ∀ j ∈ I_N, ∀ k ∈ I_N,
            (∫ t in Ioc 0 T, (‖x0 j‖ * ‖x0 k‖) * Real.exp (-(t * ((m j : ℝ) + (m k : ℝ))))) ≤
              (1 / c0) * ((1 / 2) * ‖x0 j‖ ^ 2 * ((k : ℝ) ^ 2)⁻¹ +
                (1 / 2) * ‖x0 k‖ ^ 2 * ((j : ℝ) ^ 2)⁻¹) := fun j hj k hk ↦ by
          have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
          have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
          have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
          have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
          have hjk_lb : c0 * ((j : ℝ) ^ 2 + (k : ℝ) ^ 2) ≤ (m j : ℝ) + (m k : ℝ) := by
            linarith [hm j hj0, hm k hk0]
          have hm_pos : 0 < (m j : ℝ) + (m k : ℝ) := lt_of_lt_of_le (by positivity) hjk_lb
          rw [integral_const_mul]
          have he_int : (∫ t in Ioc 0 T, Real.exp (-(t * ((m j : ℝ) + (m k : ℝ))))) ≤
              (1 / c0) * ((j : ℝ) ^ 2 + (k : ℝ) ^ 2)⁻¹ := by
            refine (integral_exp_neg_mul_le_inv hm_pos hT.le).trans ?_
            convert inv_anti₀ (by positivity : 0 < c0 * ((j : ℝ) ^ 2 + (k : ℝ) ^ 2)) hjk_lb
              using 1
            field_simp [hc0.ne', (show (j : ℝ) ^ 2 + (k : ℝ) ^ 2 ≠ 0 by positivity)]
          refine (mul_le_mul_of_nonneg_left he_int (by positivity)).trans ?_
          have halg : (‖x0 j‖ * ‖x0 k‖) * ((j : ℝ) ^ 2 + (k : ℝ) ^ 2)⁻¹ ≤
              (1 / 2) * ‖x0 j‖ ^ 2 * ((k : ℝ) ^ 2)⁻¹ +
                (1 / 2) * ‖x0 k‖ ^ 2 * ((j : ℝ) ^ 2)⁻¹ := by
            have ham : ‖x0 j‖ * ‖x0 k‖ ≤ (1 / 2) * ‖x0 j‖ ^ 2 + (1 / 2) * ‖x0 k‖ ^ 2 := by
              nlinarith [sq_nonneg (‖x0 j‖ - ‖x0 k‖)]
            have hinv_k : ((j : ℝ) ^ 2 + (k : ℝ) ^ 2)⁻¹ ≤ ((k : ℝ) ^ 2)⁻¹ :=
              inv_anti₀ (sq_pos_of_pos hkpos) (le_add_of_nonneg_left (sq_nonneg _))
            have hinv_j : ((j : ℝ) ^ 2 + (k : ℝ) ^ 2)⁻¹ ≤ ((j : ℝ) ^ 2)⁻¹ :=
              inv_anti₀ (sq_pos_of_pos hjpos) (le_add_of_nonneg_right (sq_nonneg _))
            calc (‖x0 j‖ * ‖x0 k‖) * ((j : ℝ) ^ 2 + (k : ℝ) ^ 2)⁻¹
                ≤ ((1 / 2) * ‖x0 j‖ ^ 2 + (1 / 2) * ‖x0 k‖ ^ 2) *
                    ((j : ℝ) ^ 2 + (k : ℝ) ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_right ham (by positivity)
              _ = (1 / 2) * ‖x0 j‖ ^ 2 * ((j : ℝ) ^ 2 + (k : ℝ) ^ 2)⁻¹ +
                    (1 / 2) * ‖x0 k‖ ^ 2 * ((j : ℝ) ^ 2 + (k : ℝ) ^ 2)⁻¹ := by ring
              _ ≤ (1 / 2) * ‖x0 j‖ ^ 2 * ((k : ℝ) ^ 2)⁻¹ +
                    (1 / 2) * ‖x0 k‖ ^ 2 * ((j : ℝ) ^ 2)⁻¹ :=
                  add_le_add (mul_le_mul_of_nonneg_left hinv_k (by positivity))
                    (mul_le_mul_of_nonneg_left hinv_j (by positivity))
          calc (‖x0 j‖ * ‖x0 k‖) * ((1 / c0) * ((j : ℝ) ^ 2 + (k : ℝ) ^ 2)⁻¹)
              = (1 / c0) * ((‖x0 j‖ * ‖x0 k‖) * ((j : ℝ) ^ 2 + (k : ℝ) ^ 2)⁻¹) := by ring
            _ ≤ (1 / c0) * ((1 / 2) * ‖x0 j‖ ^ 2 * ((k : ℝ) ^ 2)⁻¹ +
                  (1 / 2) * ‖x0 k‖ ^ 2 * ((j : ℝ) ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_left halg (by positivity)
        have hsum1 : (∑ j ∈ I_N, ∫ t in Ioc 0 T, ∑ k ∈ I_N,
              (‖x0 j‖ * ‖x0 k‖) * Real.exp (-(t * ((m j : ℝ) + (m k : ℝ))))) ≤
            (1 / c0) * ((∑ j ∈ I_N, ‖x0 j‖ ^ 2) * (∑ k ∈ I_N, ((k : ℝ) ^ 2)⁻¹)) := by
          have hsum_mid : (∑ j ∈ I_N, ∫ t in Ioc 0 T, ∑ k ∈ I_N,
                (‖x0 j‖ * ‖x0 k‖) * Real.exp (-(t * ((m j : ℝ) + (m k : ℝ))))) ≤
              ∑ j ∈ I_N, ∑ k ∈ I_N,
                (1 / c0) * ((1 / 2) * ‖x0 j‖ ^ 2 * ((k : ℝ) ^ 2)⁻¹ +
                  (1 / 2) * ‖x0 k‖ ^ 2 * ((j : ℝ) ^ 2)⁻¹) :=
            Finset.sum_le_sum fun j hj ↦ by
              rw [finset_integral _ fun k _ ↦ hint_exp j k]
              exact Finset.sum_le_sum fun k hk ↦ hstep_jk j hj k hk
          refine hsum_mid.trans ?_
          have hsym : (∑ j ∈ I_N, ∑ k ∈ I_N,
              (1 / c0) * ((1 / 2) * ‖x0 j‖ ^ 2 * ((k : ℝ) ^ 2)⁻¹ +
                (1 / 2) * ‖x0 k‖ ^ 2 * ((j : ℝ) ^ 2)⁻¹)) =
              (1 / c0) * ((∑ j ∈ I_N, ‖x0 j‖ ^ 2) * (∑ k ∈ I_N, ((k : ℝ) ^ 2)⁻¹)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            have ha : (∑ j ∈ I_N, ∑ k ∈ I_N,
                  (1 / c0) * ((1 / 2) * ‖x0 j‖ ^ 2 * ((k : ℝ) ^ 2)⁻¹)) =
                (1 / 2) * (1 / c0) * ((∑ j ∈ I_N, ‖x0 j‖ ^ 2) *
                  (∑ k ∈ I_N, ((k : ℝ) ^ 2)⁻¹)) := by
              rw [Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
            have hb : (∑ j ∈ I_N, ∑ k ∈ I_N,
                  (1 / c0) * ((1 / 2) * ‖x0 k‖ ^ 2 * ((j : ℝ) ^ 2)⁻¹)) =
                (1 / 2) * (1 / c0) * ((∑ k ∈ I_N, ‖x0 k‖ ^ 2) *
                  (∑ j ∈ I_N, ((j : ℝ) ^ 2)⁻¹)) := by
              rw [Finset.sum_comm, Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [ha, hb]; ring
          exact le_of_eq hsym
        refine hsum1.trans ?_
        have hx_le : (∑ j ∈ I_N, ‖x0 j‖ ^ 2) ≤ ‖x0‖ ^ 2 := by
          rw [heatState1D_norm_sq_eq]
          exact (heatState1D_summable_norm_sq x0).sum_le_tsum I_N fun _ _ ↦ sq_nonneg _
        have hp_le : (∑ k ∈ I_N, ((k : ℝ) ^ 2)⁻¹) ≤ P2 :=
          pSeries_two_summable.sum_le_tsum I_N fun _ _ ↦ by positivity
        calc (1 / c0) * ((∑ j ∈ I_N, ‖x0 j‖ ^ 2) * (∑ k ∈ I_N, ((k : ℝ) ^ 2)⁻¹))
            ≤ (1 / c0) * (‖x0‖ ^ 2 * P2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hx_le hp_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (sq_nonneg _))
                (by positivity)
          _ = (1 / c0) * P2 * ‖x0‖ ^ 2 := by ring
      calc T * (2 * Γ ^ 2 * ‖x0‖ ^ 2) +
            2 * Γ ^ 2 * ∑ j ∈ I_N, ∫ t in Ioc 0 T, ∑ k ∈ I_N,
              (‖x0 j‖ * ‖x0 k‖) * Real.exp (-(t * ((m j : ℝ) + (m k : ℝ))))
          ≤ T * (2 * Γ ^ 2 * ‖x0‖ ^ 2) + 2 * Γ ^ 2 * ((1 / c0) * P2 * ‖x0‖ ^ 2) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hdouble_le (by positivity))
        _ = M_T := by dsimp [M_T]; ring
    have hlint_y : (∫⁻ t in Ioc 0 T, ENNReal.ofReal (‖y t‖ ^ 2)) ≤ ENNReal.ofReal M_T := by
      have hlim_eq : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
          ENNReal.ofReal (‖y t‖ ^ 2) =
            Filter.liminf (fun N ↦ ENNReal.ofReal (‖y_N N t‖ ^ 2)) atTop := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hconv : Tendsto (fun N ↦ ENNReal.ofReal (‖y_N N t‖ ^ 2)) atTop
            (nhds (ENNReal.ofReal (‖y t‖ ^ 2))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp
            (((continuous_norm.tendsto _).comp (hyN_tendsto ht.1)).pow 2)
        exact hconv.liminf_eq.symm
      rw [lintegral_congr_ae hlim_eq]
      refine (lintegral_liminf_le fun N ↦
        ENNReal.measurable_ofReal.comp (((hyN_cont N).norm.pow 2).measurable)).trans ?_
      have hN_l : ∀ N : ℕ, (∫⁻ t in Ioc 0 T, ENNReal.ofReal (‖y_N N t‖ ^ 2)) ≤
          ENNReal.ofReal M_T := fun N ↦ by
        have hiN : IntegrableOn (fun t ↦ ‖y_N N t‖ ^ 2) (Ioc 0 T) volume :=
          ((((hyN_cont N).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self)
        rw [← ofReal_integral_eq_lintegral_ofReal hiN (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hN_int N)
      have hc_lim : Filter.liminf (fun _ : ℕ ↦ ENNReal.ofReal M_T) atTop = ENNReal.ofReal M_T :=
        liminf_const (ENNReal.ofReal M_T)
      rw [← hc_lim]
      exact Filter.liminf_le_liminf (Eventually.of_forall hN_l)
    have hy_aem_T : AEStronglyMeasurable (fun t ↦ ‖y t‖ ^ 2) (volume.restrict (Ioc 0 T)) :=
      ((hy_aem.mono_set Ioc_subset_Ioi_self).norm).pow 2
    have hint_T : IntegrableOn (fun t ↦ ‖y t‖ ^ 2) (Ioc 0 T) volume := by
      refine ⟨hy_aem_T, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact hlint_y.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint_T, ?_⟩
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_y
    rw [← ofReal_integral_eq_lintegral_ofReal hint_T (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal hMT_nn] at htr
    exact htr
  refine ⟨y, ⟨hy_aem, fun T hT ↦ (hy_bound_T hT).1⟩, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht_mem
    have ht : 0 < t := ht_mem
    exact ⟨summable_lpDiagSemigroup_of_pos hc0 hm ht x0, rfl⟩
  · have hb1 := (hy_bound_T zero_lt_one).2
    have hC_sq : C_obs ^ 2 = 2 * Γ ^ 2 * (1 + (1 / c0) * P2) :=
      Real.sq_sqrt (by positivity)
    rwa [← hC_sq] at hb1

/-! ### 3. State-Input Duhamel Observation $L^2$-Regularity -/

theorem duhamelIntegral_lpDiag_coord (m : ℕ → ℝ≥0) {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    {f : ℝ → HeatState1D} (hf : MemL2Loc f) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    duhamelIntegral (lpDiagSemigroup m) f t k =
      lpInputMap m hc0 hm (fun _ ↦ 1) zero_le_one (fun _ ↦ by norm_num) t
        (fun s ↦ (f s k) • scalarOne) k := by
  have huk_clm : MemL2Loc (fun s ↦ ((heatCoordCLM k).smulRight scalarOne) (f s)) :=
    hf.comp_clm ((heatCoordCLM k).smulRight scalarOne)
  have huk_eq : (fun s ↦ ((heatCoordCLM k).smulRight scalarOne) (f s)) =
      fun s ↦ (f s k) • scalarOne :=
    funext fun s ↦ by rw [ContinuousLinearMap.smulRight_apply, heatCoordCLM_apply]
  have huk : MemL2Loc (fun s ↦ (f s k) • scalarOne) := huk_eq ▸ huk_clm
  rw [lpInputMap_apply_of_memL2Loc hc0 hm zero_le_one (fun _ ↦ by norm_num) ht huk k,
    Complex.ofReal_one, one_mul]
  have hcomm : duhamelIntegral (lpDiagSemigroup m) f t k =
      ∫ s in Ioc 0 t, heatCoordCLM k ((lpDiagSemigroup m).realOperator (t - s) (f s)) := by
    rw [← heatCoordCLM_apply k]
    exact ((heatCoordCLM k).integral_comp_comm
      (integrableOn_duhamel_integrand (lpDiagSemigroup m) hf ht)).symm
  refine hcomm.trans
    (setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) t)) fun s hs ↦ ?_)
  rw [heatCoordCLM_apply, lpDiagSemigroup_realOperator_apply m (sub_nonneg.mpr hs.2)]
  simp only [PiLp.smul_apply, scalarOne_apply, smul_eq_mul, mul_one]

private theorem tsum_sq_le_of_sq_le_mul {c a b : ℕ → ℝ}
    (hc_nn : ∀ k, 0 ≤ c k) (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k)
    (hsq : ∀ k, c k ^ 2 ≤ a k * b k) (ha_sum : Summable a) (hb_sum : Summable b) :
    Summable c ∧ (∑' k : ℕ, c k) ^ 2 ≤ (∑' k : ℕ, a k) * (∑' k : ℕ, b k) := by
  have hc_sum : Summable c := by
    refine Summable.of_nonneg_of_le hc_nn (fun k ↦ ?_) ((ha_sum.add hb_sum).mul_left (1 / 2))
    have h1 := hsq k
    have h2 : a k * b k ≤ ((1 / 2) * (a k + b k)) ^ 2 := by
      nlinarith [sq_nonneg (a k - b k)]
    have h3 : c k ^ 2 ≤ ((1 / 2) * (a k + b k)) ^ 2 := h1.trans h2
    have hr_nn : 0 ≤ (1 / 2) * (a k + b k) := by linarith [ha_nn k, hb_nn k]
    nlinarith [hc_nn k]
  refine ⟨hc_sum, ?_⟩
  let SA : ℝ := ∑' k : ℕ, a k
  let SB : ℝ := ∑' k : ℕ, b k
  let SC : ℝ := ∑' k : ℕ, c k
  have hSA_nn : 0 ≤ SA := tsum_nonneg ha_nn
  have hSB_nn : 0 ≤ SB := tsum_nonneg hb_nn
  have hSC_nn : 0 ≤ SC := tsum_nonneg hc_nn
  have hamgm : ∀ {η : ℝ}, 0 < η → 2 * SC ≤ η * SA + η⁻¹ * SB := fun {η} hη ↦ by
    have hpt : ∀ k : ℕ, 2 * c k ≤ η * a k + η⁻¹ * b k := fun k ↦ by
      have h1 : (2 * c k) ^ 2 ≤ (η * a k + η⁻¹ * b k) ^ 2 := by
        have hdiff : (η * a k + η⁻¹ * b k) ^ 2 - 4 * (a k * b k) =
            (η * a k - η⁻¹ * b k) ^ 2 := by
          field_simp [hη.ne']; ring
        nlinarith [hsq k, sq_nonneg (η * a k - η⁻¹ * b k)]
      have hr : 0 ≤ η * a k + η⁻¹ * b k := add_nonneg (mul_nonneg hη.le (ha_nn k))
        (mul_nonneg (inv_nonneg.mpr hη.le) (hb_nn k))
      nlinarith [hc_nn k]
    calc 2 * SC = ∑' k : ℕ, (2 * c k) := (tsum_mul_left).symm
      _ ≤ ∑' k : ℕ, (η * a k + η⁻¹ * b k) :=
          Summable.tsum_le_tsum hpt (hc_sum.mul_left 2)
            ((ha_sum.mul_left η).add (hb_sum.mul_left η⁻¹))
      _ = η * SA + η⁻¹ * SB := by
          rw [(ha_sum.mul_left η).tsum_add (hb_sum.mul_left η⁻¹), tsum_mul_left, tsum_mul_left]
  rcases hSA_nn.eq_or_lt with hSA0 | hSA_pos
  · have hSC0 : SC = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hSC_nn
      rw [zero_add]
      by_cases hSB0 : SB = 0
      · have h := hamgm zero_lt_one; rw [← hSA0, hSB0] at h; linarith
      · have hSB_pos : 0 < SB := lt_of_le_of_ne hSB_nn (Ne.symm hSB0)
        have h := hamgm (show 0 < SB / (2 * ε) by positivity)
        rw [← hSA0, mul_zero, zero_add, inv_div, div_mul_cancel₀ _ hSB_pos.ne'] at h; linarith
    change SC ^ 2 ≤ SA * SB; rw [hSC0, ← hSA0]; simp
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let B' : ℝ := SB + ε / (SA + 1)
    have hB'_pos : 0 < B' := by dsimp [B']; positivity
    let η0 : ℝ := Real.sqrt (B' / SA)
    have hη0_pos : 0 < η0 := Real.sqrt_pos.mpr (div_pos hB'_pos hSA_pos)
    have h := hamgm hη0_pos
    have hsq_η : η0 ^ 2 = B' / SA := Real.sq_sqrt (div_nonneg hB'_pos.le hSA_pos.le)
    have h_id1 : η0 * SA = Real.sqrt (SA * B') := by
      have hs : (η0 * SA) ^ 2 = SA * B' := by rw [mul_pow, hsq_η]; field_simp [hSA_pos.ne']
      rw [← hs, Real.sqrt_sq (by positivity)]
    have h_id2 : η0⁻¹ * B' = Real.sqrt (SA * B') := by
      have hs : (η0⁻¹ * B') ^ 2 = SA * B' := by
        rw [mul_pow, inv_pow, hsq_η]; field_simp [hSA_pos.ne', hB'_pos.ne']
      rw [← hs, Real.sqrt_sq (by positivity)]
    have hle_B' : η0 * SA + η0⁻¹ * SB ≤ 2 * Real.sqrt (SA * B') := by
      have hm : η0⁻¹ * SB ≤ η0⁻¹ * B' :=
        mul_le_mul_of_nonneg_left (by dsimp [B']; linarith [show 0 ≤ ε / (SA + 1) by positivity])
          (inv_nonneg.mpr hη0_pos.le)
      linarith
    have hSC_le : SC ≤ Real.sqrt (SA * B') := by linarith
    have hsq_le : SC ^ 2 ≤ SA * B' := by
      have hp := pow_le_pow_left₀ hSC_nn hSC_le 2
      rwa [Real.sq_sqrt (by positivity)] at hp
    have hSA_div : SA * (ε / (SA + 1)) ≤ ε := by
      calc SA * (ε / (SA + 1)) = ε * (SA / (SA + 1)) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hε.le
        _ = ε := mul_one ε
    change SC ^ 2 ≤ SA * SB + ε
    dsimp only [B'] at hsq_le; linarith

/-- Uniform $\ell^1$-summability and norm bound on $(0, T]$ for the Duhamel convolution
`duhamelIntegral (lpDiagSemigroup m) f t`. -/
theorem duhamelIntegral_lpDiag_l1_bound (m : ℕ → ℝ≥0) {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    {f : ℝ → HeatState1D} (hf : MemL2Loc f) {T : ℝ} (hT : 0 ≤ T) :
    (∃ b : ℕ → ℝ, Summable b ∧ ∀ {t : ℝ}, 0 ≤ t → t ≤ T → ∀ k : ℕ,
      ‖duhamelIntegral (lpDiagSemigroup m) f t k‖ ≤ b k) ∧
    ∀ {t : ℝ}, 0 ≤ t → t ≤ T →
      (Summable fun k : ℕ ↦ duhamelIntegral (lpDiagSemigroup m) f t k) ∧
        (∑' k : ℕ, ‖duhamelIntegral (lpDiagSemigroup m) f t k‖) ^ 2 ≤
          2 * (T + (1 / (2 * c0)) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹) *
            ∫ s in Ioc 0 T, ‖f s‖ ^ 2 := by
  let a_f : ℕ → ℝ := fun k ↦ ∫ s in Ioc 0 T, ‖f s k‖ ^ 2
  have haf_nn : ∀ k, 0 ≤ a_f k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hfk_int : ∀ k, IntegrableOn (fun s ↦ ‖f s k‖ ^ 2) (Ioc 0 T) volume := fun k ↦ by
    have heq : (fun s ↦ ‖heatCoordCLM k (f s)‖ ^ 2) = fun s ↦ ‖f s k‖ ^ 2 :=
      funext fun s ↦ by rw [heatCoordCLM_apply]
    exact heq ▸ (hf.comp_clm (heatCoordCLM k)).integrableOn_norm_sq hT
  have hF_le : ∀ F : Finset ℕ, ∑ k ∈ F, a_f k ≤ ∫ s in Ioc 0 T, ‖f s‖ ^ 2 := fun F ↦ by
    dsimp only [a_f]
    rw [← finset_integral F fun k _ ↦ hfk_int k]
    refine integral_mono_ae (finset_integrableOn F fun k _ ↦ hfk_int k)
      (hf.integrableOn_norm_sq hT) (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    exact (heatState1D_norm_sq_eq (f s)).symm ▸
      (heatState1D_summable_norm_sq (f s)).sum_le_tsum F fun _ _ ↦ sq_nonneg _
  have haf_sum : Summable a_f := summable_of_sum_le haf_nn hF_le
  have haf_tsum : ∑' k : ℕ, a_f k ≤ ∫ s in Ioc 0 T, ‖f s‖ ^ 2 :=
    haf_sum.tsum_le_of_sum_le hF_le
  let w_k : ℕ → ℝ := fun k ↦ if k = 0 then T else (1 / (2 * c0)) * ((k : ℝ) ^ 2)⁻¹
  have hwk_nn : ∀ k, 0 ≤ w_k k := fun k ↦ by dsimp [w_k]; split_ifs <;> positivity
  have hwk_sum : Summable w_k := by
    refine Summable.of_nonneg_of_le hwk_nn (fun k ↦ ?_)
      ((summable_single_zero T).add (pSeries_two_summable.mul_left (1 / (2 * c0))))
    by_cases hk : k = 0 <;> simp [w_k, hk]
  let b_k : ℕ → ℝ := fun k ↦ Real.sqrt (w_k k * a_f k)
  obtain ⟨hb_sum, _⟩ := tsum_sq_le_of_sq_le_mul (fun _ ↦ Real.sqrt_nonneg _) hwk_nn haf_nn
    (fun k ↦ by rw [Real.sq_sqrt (mul_nonneg (hwk_nn k) (haf_nn k))]) hwk_sum haf_sum
  have hcoord_sq : ∀ {t : ℝ}, 0 ≤ t → t ≤ T → ∀ k : ℕ,
      ‖duhamelIntegral (lpDiagSemigroup m) f t k‖ ^ 2 ≤ w_k k * a_f k :=
    fun {t} ht htT k ↦ by
      rw [duhamelIntegral_lpDiag_coord m hc0 hm hf ht k]
      have h1 := norm_sq_lpInputMapCoord_le (β := fun _ ↦ 1) hc0 hm zero_le_one
        (fun _ ↦ by norm_num) ht (fun s ↦ (f s k) • scalarOne) k
      have hScalarOne : ‖scalarOne‖ = 1 := by
        rw [PiLp.norm_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; simp
      have hint_sub : (∫ s in Ioc 0 t, ‖(f s k) • scalarOne‖ ^ 2) ≤ a_f k := by
        have heq_n : (fun s ↦ ‖(f s k) • scalarOne‖ ^ 2) = fun s ↦ ‖f s k‖ ^ 2 :=
          funext fun s ↦ by rw [norm_smul, hScalarOne, mul_one]
        rw [heq_n]
        exact setIntegral_mono_set (hfk_int k) (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans htT⟩)
      refine h1.trans ?_
      by_cases hk : k = 0
      · subst hk; simp only [w_k, ↓reduceIte, one_pow, one_mul]
        exact mul_le_mul htT hint_sub (integral_nonneg fun _ ↦ sq_nonneg _) hT
      · simp only [w_k, hk, ↓reduceIte, one_pow, one_mul]
        exact mul_le_mul_of_nonneg_left hint_sub (by positivity)
  refine ⟨⟨b_k, hb_sum, fun {t} ht htT k ↦ ?_⟩, fun {t} ht htT ↦ ?_⟩
  · have hsq := hcoord_sq ht htT k
    have hrt : ‖duhamelIntegral (lpDiagSemigroup m) f t k‖ ≤ Real.sqrt (w_k k * a_f k) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    exact hrt
  · obtain ⟨ht_sum_n, ht_cs⟩ := tsum_sq_le_of_sq_le_mul
      (c := fun k ↦ if k = 0 then 0 else ‖duhamelIntegral (lpDiagSemigroup m) f t k‖)
      (a := fun k ↦ if k = 0 then 0 else (1 / (2 * c0)) * ((k : ℝ) ^ 2)⁻¹)
      (b := a_f)
      (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> positivity)
      haf_nn
      (fun k ↦ by
        by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          simpa [w_k, hk] using hcoord_sq ht htT k)
      (by
        refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun k ↦ by by_cases hk : k = 0 <;> simp [hk])
          (pSeries_two_summable.mul_left (1 / (2 * c0))))
      haf_sum
    have hfull_sum : Summable fun k : ℕ ↦ ‖duhamelIntegral (lpDiagSemigroup m) f t k‖ := by
      refine ((summable_single_zero ‖duhamelIntegral (lpDiagSemigroup m) f t 0‖).add
        ht_sum_n).congr fun k ↦ ?_
      by_cases hk : k = 0 <;> simp [hk]
    refine ⟨summable_norm_iff.mp hfull_sum, ?_⟩
    have hsplit : (∑' k : ℕ, ‖duhamelIntegral (lpDiagSemigroup m) f t k‖) =
        ‖duhamelIntegral (lpDiagSemigroup m) f t 0‖ +
          ∑' k : ℕ, (if k = 0 then 0 else ‖duhamelIntegral (lpDiagSemigroup m) f t k‖) := by
      calc (∑' k : ℕ, ‖duhamelIntegral (lpDiagSemigroup m) f t k‖)
          = ∑' k : ℕ, ((if k = 0 then ‖duhamelIntegral (lpDiagSemigroup m) f t 0‖ else 0) +
              (if k = 0 then 0 else ‖duhamelIntegral (lpDiagSemigroup m) f t k‖)) :=
            tsum_congr fun k ↦ by by_cases hk : k = 0 <;> simp [hk]
        _ = (∑' k : ℕ, if k = 0 then ‖duhamelIntegral (lpDiagSemigroup m) f t 0‖ else 0) +
              ∑' k : ℕ, (if k = 0 then 0 else ‖duhamelIntegral (lpDiagSemigroup m) f t k‖) :=
            (summable_single_zero _).tsum_add ht_sum_n
        _ = ‖duhamelIntegral (lpDiagSemigroup m) f t 0‖ +
              ∑' k : ℕ, (if k = 0 then 0 else ‖duhamelIntegral (lpDiagSemigroup m) f t k‖) := by
            rw [tsum_ite_eq]
    rw [hsplit]
    have h0_sq : ‖duhamelIntegral (lpDiagSemigroup m) f t 0‖ ^ 2 ≤
        T * ∫ s in Ioc 0 T, ‖f s‖ ^ 2 := by
      have h0 := hcoord_sq ht htT 0
      dsimp [w_k] at h0
      have ha0 : a_f 0 ≤ ∫ s in Ioc 0 T, ‖f s‖ ^ 2 :=
        (haf_sum.le_tsum 0 fun _ _ ↦ haf_nn _).trans haf_tsum
      exact h0.trans (mul_le_mul_of_nonneg_left ha0 hT)
    have htail_sq : (∑' k : ℕ,
          (if k = 0 then 0 else ‖duhamelIntegral (lpDiagSemigroup m) f t k‖)) ^ 2 ≤
        ((1 / (2 * c0)) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹) * ∫ s in Ioc 0 T, ‖f s‖ ^ 2 := by
      refine ht_cs.trans ?_
      have hs_if : Summable fun k : ℕ ↦ if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹ :=
        Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun k ↦ by by_cases hk : k = 0 <;> simp [hk]) pSeries_two_summable
      have hw_le : (∑' k : ℕ, if k = 0 then (0 : ℝ) else (1 / (2 * c0)) * ((k : ℝ) ^ 2)⁻¹) ≤
          (1 / (2 * c0)) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹ := by
        have hcongr : (∑' k : ℕ, if k = 0 then (0 : ℝ) else (1 / (2 * c0)) * ((k : ℝ) ^ 2)⁻¹) =
            (1 / (2 * c0)) * ∑' k : ℕ, if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹ := by
          rw [← tsum_mul_left]
          exact tsum_congr fun k ↦ by by_cases hk : k = 0 <;> simp [hk]
        rw [hcongr]
        exact mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum (fun k ↦ by by_cases hk : k = 0 <;> simp [hk])
            hs_if pSeries_two_summable)
          (by positivity)
      exact mul_le_mul hw_le haf_tsum (tsum_nonneg haf_nn)
        (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
    have h2 : (‖duhamelIntegral (lpDiagSemigroup m) f t 0‖ +
        ∑' k : ℕ, (if k = 0 then 0 else ‖duhamelIntegral (lpDiagSemigroup m) f t k‖)) ^ 2 ≤
        2 * ‖duhamelIntegral (lpDiagSemigroup m) f t 0‖ ^ 2 +
          2 * (∑' k : ℕ, (if k = 0 then 0 else ‖duhamelIntegral (lpDiagSemigroup m) f t k‖)) ^ 2 :=
      by nlinarith [sq_nonneg (‖duhamelIntegral (lpDiagSemigroup m) f t 0‖ -
        ∑' k : ℕ, (if k = 0 then 0 else ‖duhamelIntegral (lpDiagSemigroup m) f t k‖))]
    linarith

/-- Bounded-state-input observation $L^2_{\mathrm{loc}}$ regularity and unit-interval $L^2$
admissibility for `lpDiagSemigroup m` with `lpWeightObsLambda γ hγ`. -/
theorem lpDiag_stateInput_obs_l2 (m : ℕ → ℝ≥0) {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    (γ : ℕ → ℝ) {Γ : ℝ} (_hΓ : 0 ≤ Γ) (hγ : ∀ k : ℕ, |γ k| ≤ Γ) :
    ∃ C_sio : ℝ, 0 ≤ C_sio ∧ ∀ {f : ℝ → HeatState1D}, MemL2Loc f →
      ∃ yf : ℝ → EuclideanSpace ℂ (Fin 1), MemL2Loc yf ∧
        (∀ᵐ t ∂(volume.restrict (Ioi 0)),
          ∃ hx : (∫ s in Ioc 0 t, (lpDiagSemigroup m).realOperator (t - s) (f s)) ∈
              (lpWeightObsLambda γ hγ).domain,
            yf t = lpWeightObsLambda γ hγ
              ⟨∫ s in Ioc 0 t, (lpDiagSemigroup m).realOperator (t - s) (f s), hx⟩) ∧
        ∫ t in Ioc 0 1, ‖yf t‖ ^ 2 ≤ C_sio ^ 2 * ∫ t in Ioc 0 1, ‖f t‖ ^ 2 := by
  let P2 : ℝ := ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹
  have hP2_nn : 0 ≤ P2 := tsum_nonneg fun _ ↦ by positivity
  let C_sio : ℝ := Real.sqrt (2 * Γ ^ 2 * (1 + (1 / (2 * c0)) * P2))
  refine ⟨C_sio, Real.sqrt_nonneg _, fun {f} hf ↦ ?_⟩
  have hmem_all : ∀ {t : ℝ}, 0 ≤ t →
      Summable fun k : ℕ ↦ duhamelIntegral (lpDiagSemigroup m) f t k :=
    fun {t} ht ↦ ((duhamelIntegral_lpDiag_l1_bound m hc0 hm hf ht).2 ht le_rfl).1
  let yf : ℝ → EuclideanSpace ℂ (Fin 1) := fun t ↦
    (∑' k : ℕ, (γ k : ℂ) * duhamelIntegral (lpDiagSemigroup m) f t k) • scalarOne
  have hyf_aem : AEStronglyMeasurable yf (volume.restrict (Ioi 0)) := by
    let yf_N : ℕ → ℝ → EuclideanSpace ℂ (Fin 1) := fun N t ↦
      (∑ k ∈ Finset.range N, (γ k : ℂ) * duhamelIntegral (lpDiagSemigroup m) f t k) • scalarOne
    have hyfN_aem : ∀ N : ℕ, AEStronglyMeasurable (yf_N N) (volume.restrict (Ioi 0)) := fun N ↦ by
      have hc : ContinuousOn
          (fun t ↦ ∑ k ∈ Finset.range N, (γ k : ℂ) * duhamelIntegral (lpDiagSemigroup m) f t k)
          (Ici 0) :=
        finset_continuousOn _ fun k _ ↦ continuousOn_const.mul
          (continuousOn_coord (duhamelIntegral_continuousOn (lpDiagSemigroup m) hf) k)
      exact ((hc.smul continuousOn_const).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi
    refine aestronglyMeasurable_of_tendsto_ae atTop hyfN_aem ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht_mem
    have ht : 0 < t := ht_mem
    exact ((summable_bounded_real_mul hγ (hmem_all ht.le)).hasSum.tendsto_sum_nat).smul_const
      scalarOne
  have hyf_T : ∀ {T : ℝ}, 0 < T →
      IntegrableOn (fun t ↦ ‖yf t‖ ^ 2) (Ioc 0 T) volume ∧
        ∫ t in Ioc 0 T, ‖yf t‖ ^ 2 ≤
          T * (2 * Γ ^ 2 * (T + (1 / (2 * c0)) * P2) * ∫ s in Ioc 0 T, ‖f s‖ ^ 2) := by
    intro T hT
    let K_T : ℝ := 2 * Γ ^ 2 * (T + (1 / (2 * c0)) * P2) * ∫ s in Ioc 0 T, ‖f s‖ ^ 2
    have hpt : ∀ t ∈ Ioc 0 T, ‖yf t‖ ^ 2 ≤ K_T := fun t ht ↦ by
      have hy_eq : yf t =
          lpWeightObsLambda γ hγ ⟨duhamelIntegral (lpDiagSemigroup m) f t, hmem_all ht.1.le⟩ :=
        rfl
      have hn : ‖yf t‖ ≤ Γ * ∑' k : ℕ, ‖duhamelIntegral (lpDiagSemigroup m) f t k‖ := by
        rw [hy_eq]; exact norm_lpWeightObsLambda_le hγ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      rw [mul_pow] at hsq
      have hl1 := ((duhamelIntegral_lpDiag_l1_bound m hc0 hm hf hT.le).2 ht.1.le ht.2).2
      calc ‖yf t‖ ^ 2
          ≤ Γ ^ 2 * (2 * (T + (1 / (2 * c0)) * P2) * ∫ s in Ioc 0 T, ‖f s‖ ^ 2) :=
            hsq.trans (mul_le_mul_of_nonneg_left hl1 (sq_nonneg Γ))
        _ = K_T := by dsimp [K_T]; ring
    have hc_int : IntegrableOn (fun _ : ℝ ↦ K_T) (Ioc 0 T) volume :=
      integrableOn_Ioc_const T K_T
    have hint : IntegrableOn (fun t ↦ ‖yf t‖ ^ 2) (Ioc 0 T) volume := by
      refine hc_int.mono' (((hyf_aem.mono_set Ioc_subset_Ioi_self).norm).pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt t ht
    refine ⟨hint, ?_⟩
    calc ∫ t in Ioc 0 T, ‖yf t‖ ^ 2
        ≤ ∫ _ in Ioc 0 T, K_T := setIntegral_mono_on hint hc_int measurableSet_Ioc hpt
      _ = T * K_T := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT.le, smul_eq_mul]
  refine ⟨yf, ⟨hyf_aem, fun T hT ↦ (hyf_T hT).1⟩, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht_mem
    have ht : 0 < t := ht_mem
    exact ⟨hmem_all ht.le, rfl⟩
  · have hb1 := (hyf_T zero_lt_one).2
    rw [one_mul] at hb1
    have hC_sq : C_sio ^ 2 = 2 * Γ ^ 2 * (1 + (1 / (2 * c0)) * P2) :=
      Real.sq_sqrt (by positivity)
    rwa [← hC_sq] at hb1

/-! ### 4. Integrated Output Identity (`[TW09, Thm. 4.5.2]`) -/

/-- Integrated output identity for `lpDiagSemigroup m` with `lpBoundaryChannel` and zero
feedthrough. -/
theorem lpDiag_traj_obs_integral (m : ℕ → ℝ≥0) {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    (γ : ℕ → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ) (hγ : ∀ k : ℕ, |γ k| ≤ Γ)
    (β : ℕ → ℝ) {B_w : ℝ} (hB : 0 ≤ B_w) (hβ : ∀ k : ℕ, |β k| ≤ B_w)
    {x0 : HeatState1D} {u : ℝ → EuclideanSpace ℂ (Fin 1)}
    {f : ℝ → HeatState1D} {y : ℝ → EuclideanSpace ℂ (Fin 1)} {t : ℝ}
    (ht : 0 ≤ t) (hu : MemL2Loc u) (hf : MemL2Loc f) (hy : MemL2Loc y)
    (hy_ae : ∀ᵐ s ∂(volume.restrict (Ioi 0)),
      ∃ hx : ((lpDiagSemigroup m).realOperator s x0 +
          (lpBoundaryChannel m hc0 hm γ hΓ hγ β hB hβ).inputMap s u +
          ∫ r in Ioc 0 s, (lpDiagSemigroup m).realOperator (s - r) (f r)) ∈
          (lpWeightObsLambda γ hγ).domain,
        y s = lpWeightObsLambda γ hγ ⟨(lpDiagSemigroup m).realOperator s x0 +
          (lpBoundaryChannel m hc0 hm γ hΓ hγ β hB hβ).inputMap s u +
          ∫ r in Ioc 0 s, (lpDiagSemigroup m).realOperator (s - r) (f r), hx⟩ +
          (0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) (u s))
    (hX : (∫ s in Ioc 0 t, ((lpDiagSemigroup m).realOperator s x0 +
        (lpBoundaryChannel m hc0 hm γ hΓ hγ β hB hβ).inputMap s u +
        ∫ r in Ioc 0 s, (lpDiagSemigroup m).realOperator (s - r) (f r))) ∈
        (lpWeightObsLambda γ hγ).domain) :
    lpWeightObsLambda γ hγ ⟨∫ s in Ioc 0 t, ((lpDiagSemigroup m).realOperator s x0 +
        (lpBoundaryChannel m hc0 hm γ hΓ hγ β hB hβ).inputMap s u +
        ∫ r in Ioc 0 s, (lpDiagSemigroup m).realOperator (s - r) (f r)), hX⟩ +
      (0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) (∫ s in Ioc 0 t, u s) =
      ∫ s in Ioc 0 t, y s := by
  simp only [zero_apply, add_zero] at hy_ae ⊢
  rcases ht.eq_or_lt with h0 | ht_pos
  · subst h0
    have hzero : (⟨∫ s in Ioc (0 : ℝ) 0, ((lpDiagSemigroup m).realOperator s x0 +
        (lpBoundaryChannel m hc0 hm γ hΓ hγ β hB hβ).inputMap s u +
        ∫ r in Ioc 0 s, (lpDiagSemigroup m).realOperator (s - r) (f r)), hX⟩ :
        (lpWeightObsLambda γ hγ).domain) = 0 := Subtype.ext (by simp)
    rw [hzero, (lpWeightObsLambda γ hγ).map_zero]; simp
  · let ch := lpBoundaryChannel m hc0 hm γ hΓ hγ β hB hβ
    let φ := lpInputMap m hc0 hm β hB hβ
    let x_traj : ℝ → HeatState1D := fun s ↦
      (lpDiagSemigroup m).realOperator s x0 + φ s u +
        duhamelIntegral (lpDiagSemigroup m) f s
    have hx_cont : ContinuousOn x_traj (Ici 0) :=
      (((lpDiagSemigroup m).continuous_realOperator_apply x0).continuousOn.add
        (ch.inputMap_continuousOn hu)).add (duhamelIntegral_continuousOn (lpDiagSemigroup m) hf)
    have hx_int : IntegrableOn x_traj (Ioc 0 t) volume :=
      ((hx_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
        (Ioc_subset_Icc_self : Ioc (0 : ℝ) t ⊆ Icc 0 t)
    have hX_coord : ∀ k : ℕ, (∫ s in Ioc 0 t, x_traj s) k = ∫ s in Ioc 0 t, x_traj s k :=
      fun k ↦ by
        simpa only [heatCoordCLM_apply] using ((heatCoordCLM k).integral_comp_comm hx_int).symm
    have h_l1_x0 : Summable fun k : ℕ ↦ ∫ s in Ioc 0 t, ‖(lpDiagSemigroup m).realOperator s x0 k‖ :=
      by
        refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun k ↦ ?_)
          ((summable_single_zero (t * ‖x0 0‖)).add
            (pSeries_two_summable.mul_left ((1 / c0) * ‖x0‖)))
        have h_eq_s : ∀ s ∈ Ioc 0 t, ‖(lpDiagSemigroup m).realOperator s x0 k‖ =
            Real.exp (-(s * (m k : ℝ))) * ‖x0 k‖ := fun s hs ↦ by
          rw [lpDiagSemigroup_realOperator_apply m hs.1.le,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) t)) h_eq_s,
          integral_mul_const]
        by_cases hk : k = 0
        · subst hk; simp only [↓reduceIte]
          have he0 : (∫ s in Ioc 0 t, Real.exp (-(s * (m 0 : ℝ)))) ≤ t := by
            refine (setIntegral_mono_on
              (((Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)
                ).continuousOn.integrableOn_compact isCompact_Icc).mono_set
                (Ioc_subset_Icc_self : Ioc (0 : ℝ) t ⊆ Icc 0 t))
              (integrableOn_Ioc_const t 1)
              measurableSet_Ioc fun s hs ↦
                Real.exp_le_one_iff.mpr
                  (neg_nonpos.mpr (mul_nonneg hs.1.le (NNReal.coe_nonneg (m 0))))).trans_eq ?_
            rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal ht, smul_eq_mul, mul_one]
          have hnn : 0 ≤ (1 / c0) * ‖x0‖ * (((0 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
          linarith [mul_le_mul_of_nonneg_right he0 (norm_nonneg (x0 0))]
        · simp only [hk, ↓reduceIte, zero_add]
          have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
          have hmk_pos : 0 < (m k : ℝ) := lt_of_lt_of_le (by positivity) (hm k hk)
          have hek : (∫ s in Ioc 0 t, Real.exp (-(s * (m k : ℝ)))) ≤
              (1 / c0) * ((k : ℝ) ^ 2)⁻¹ := by
            refine (integral_exp_neg_mul_le_inv hmk_pos ht).trans ?_
            convert inv_anti₀ (by positivity : 0 < c0 * ((k : ℝ) ^ 2)) (hm k hk) using 1
            field_simp [hc0.ne', hkpos.ne']
          calc (∫ s in Ioc 0 t, Real.exp (-(s * (m k : ℝ)))) * ‖x0 k‖
              ≤ ((1 / c0) * ((k : ℝ) ^ 2)⁻¹) * ‖x0‖ :=
                mul_le_mul hek (heatState1D_norm_coord_le x0 k) (norm_nonneg _) (by positivity)
            _ = (1 / c0) * ‖x0‖ * ((k : ℝ) ^ 2)⁻¹ := by ring
    have h_l1_u : Summable fun k : ℕ ↦ ∫ s in Ioc 0 t, ‖φ s u k‖ := by
      obtain ⟨_, hlint_sq⟩ := lpInputMap_l1_l2_bound hc0 hm hB hβ hu ht_pos
      let M_KT : ℝ := t + (1 / c0) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹
      let C_u : ℝ := t + B_w ^ 2 * M_KT ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2
      refine summable_of_sum_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (c := C_u)
        fun F ↦ ?_
      have hi_k : ∀ k : ℕ, IntegrableOn (fun s ↦ ‖φ s u k‖) (Ioc 0 t) volume := fun k ↦
        (((continuousOn_lpInputMap_coord hc0 hm hB hβ hu k).norm.mono Icc_subset_Ici_self
          ).integrableOn_compact isCompact_Icc).mono_set
          (Ioc_subset_Icc_self : Ioc (0 : ℝ) t ⊆ Icc 0 t)
      have h1 : ENNReal.ofReal (∑ k ∈ F, ∫ s in Ioc 0 t, ‖φ s u k‖) ≤
          ENNReal.ofReal C_u := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _]
        have hk_eq : ∀ k : ℕ, ENNReal.ofReal (∫ s in Ioc 0 t, ‖φ s u k‖) =
            ∫⁻ s in Ioc 0 t, ENNReal.ofReal ‖φ s u k‖ := fun k ↦
          ofReal_integral_eq_lintegral_ofReal (hi_k k) (Eventually.of_forall fun _ ↦ norm_nonneg _)
        have hsum_eq : (∑ k ∈ F, ENNReal.ofReal (∫ s in Ioc 0 t, ‖φ s u k‖)) =
            ∫⁻ s in Ioc 0 t, ∑ k ∈ F, ENNReal.ofReal ‖φ s u k‖ := by
          refine (Finset.sum_congr rfl fun k _ ↦ hk_eq k).trans ?_
          exact (finset_lintegral F (f := fun k s ↦ ENNReal.ofReal ‖φ s u k‖) fun k _ ↦
            ENNReal.measurable_ofReal.comp_aemeasurable (hi_k k).1.aemeasurable).symm
        rw [hsum_eq]
        have hpt_am : ∀ s : ℝ,
            (∑ k ∈ F, ENNReal.ofReal ‖φ s u k‖) ≤
              ENNReal.ofReal 1 +
                (∑' k : ℕ, ENNReal.ofReal ‖φ s u k‖) ^ 2 := fun s ↦ by
          let S_s := ∑' k : ℕ, ENNReal.ofReal ‖φ s u k‖
          refine (sum_le_tsum F).trans ?_
          change S_s ≤ ENNReal.ofReal 1 + S_s ^ 2
          by_cases hle1 : S_s ≤ 1
          · rw [ENNReal.ofReal_one]; exact hle1.trans (le_add_right le_rfl)
          · have hgt1 : 1 ≤ S_s := le_of_not_ge hle1
            have hsq_ge : S_s ≤ S_s ^ 2 := by
              rw [sq]; exact le_mul_of_one_le_right zero_le hgt1
            exact hsq_ge.trans (le_add_left le_rfl)
        calc (∫⁻ s in Ioc 0 t, ∑ k ∈ F, ENNReal.ofReal ‖φ s u k‖)
            ≤ ∫⁻ s in Ioc 0 t, (ENNReal.ofReal 1 +
                (∑' k : ℕ, ENNReal.ofReal ‖φ s u k‖) ^ 2) :=
              lintegral_mono hpt_am
          _ = (∫⁻ _ in Ioc 0 t, ENNReal.ofReal 1) +
                ∫⁻ s in Ioc 0 t,
                  (∑' k : ℕ, ENNReal.ofReal ‖φ s u k‖) ^ 2 :=
              lintegral_add_left measurable_const _
          _ ≤ ENNReal.ofReal t + ENNReal.ofReal (B_w ^ 2 * M_KT ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2) :=
            by
              refine add_le_add ?_ hlint_sq
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, one_mul]
          _ = ENNReal.ofReal C_u := by
              rw [← ENNReal.ofReal_add ht
                (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))]
      have hCu_nn : 0 ≤ C_u :=
        add_nonneg ht (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
      exact (ENNReal.ofReal_le_ofReal_iff hCu_nn).mp h1
    have h_l1_f : Summable fun k : ℕ ↦
        ∫ s in Ioc 0 t, ‖duhamelIntegral (lpDiagSemigroup m) f s k‖ := by
      obtain ⟨⟨b_k, hb_sum, hb_le⟩, _⟩ := duhamelIntegral_lpDiag_l1_bound m hc0 hm hf ht
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (hb_sum.mul_left t)
      have hi_dk : IntegrableOn (fun s ↦ ‖duhamelIntegral (lpDiagSemigroup m) f s k‖)
          (Ioc 0 t) volume :=
        (((continuousOn_coord (duhamelIntegral_continuousOn (lpDiagSemigroup m) hf) k
          ).norm.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
          (Ioc_subset_Icc_self : Ioc (0 : ℝ) t ⊆ Icc 0 t)
      have hc_bk : IntegrableOn (fun _ : ℝ ↦ b_k k) (Ioc 0 t) volume :=
        integrableOn_Ioc_const t (b_k k)
      refine (setIntegral_mono_on hi_dk hc_bk measurableSet_Ioc fun s hs ↦
        hb_le hs.1.le hs.2 k).trans_eq ?_
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht,
        smul_eq_mul]
    have h_int_k : ∀ k : ℕ, Integrable (fun s ↦ (γ k : ℂ) * x_traj s k)
        (volume.restrict (Ioc 0 t)) := fun k ↦ by
      simpa only [heatCoordCLM_apply] using
        ((heatCoordCLM k).integrable_comp hx_int).const_mul (γ k : ℂ)
    have h_sum_norm : Summable fun k : ℕ ↦ ∫ s in Ioc 0 t, ‖(γ k : ℂ) * x_traj s k‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (((h_l1_x0.add h_l1_u).add h_l1_f).mul_left Γ)
      have hi_1 : IntegrableOn (fun s ↦ ‖(lpDiagSemigroup m).realOperator s x0 k‖)
          (Ioc 0 t) volume :=
        (((continuousOn_coord
          ((lpDiagSemigroup m).continuous_realOperator_apply x0).continuousOn k
          ).norm.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
          (Ioc_subset_Icc_self : Ioc (0 : ℝ) t ⊆ Icc 0 t)
      have hi_2 : IntegrableOn (fun s ↦ ‖φ s u k‖) (Ioc 0 t) volume :=
        (((continuousOn_lpInputMap_coord hc0 hm hB hβ hu k).norm.mono Icc_subset_Ici_self
          ).integrableOn_compact isCompact_Icc).mono_set
          (Ioc_subset_Icc_self : Ioc (0 : ℝ) t ⊆ Icc 0 t)
      have hi_3 : IntegrableOn (fun s ↦ ‖duhamelIntegral (lpDiagSemigroup m) f s k‖)
          (Ioc 0 t) volume :=
        (((continuousOn_coord (duhamelIntegral_continuousOn (lpDiagSemigroup m) hf) k
          ).norm.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
          (Ioc_subset_Icc_self : Ioc (0 : ℝ) t ⊆ Icc 0 t)
      have hi_12 : IntegrableOn
          (fun s ↦ ‖(lpDiagSemigroup m).realOperator s x0 k‖ + ‖φ s u k‖) (Ioc 0 t) volume :=
        hi_1.add hi_2
      refine (setIntegral_mono_on (h_int_k k).norm ((hi_12.add hi_3).const_mul Γ)
        measurableSet_Ioc fun s _ ↦ ?_).trans_eq ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have htri : ‖x_traj s k‖ ≤ ‖(lpDiagSemigroup m).realOperator s x0 k‖ +
            ‖φ s u k‖ + ‖duhamelIntegral (lpDiagSemigroup m) f s k‖ := by
          dsimp only [x_traj]
          rw [heatState1D_add_apply, heatState1D_add_apply]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        exact mul_le_mul (hγ k) htri (norm_nonneg _) hΓ
      · simp only [Pi.add_apply]
        rw [integral_const_mul, integral_add hi_12 hi_3, integral_add hi_1 hi_2]
    have hzero_coord : (∫ s in Ioc 0 t, y s) 0 =
        ∑' k : ℕ, (γ k : ℂ) * (∫ s in Ioc 0 t, x_traj s) k := by
      have hlhs : (∑' k : ℕ, (γ k : ℂ) * (∫ s in Ioc 0 t, x_traj s) k) =
          ∑' k : ℕ, ∫ s in Ioc 0 t, (γ k : ℂ) * x_traj s k :=
        tsum_congr fun k ↦ by rw [hX_coord k, ← integral_const_mul]
      have hy0 : (∫ s in Ioc 0 t, y s) 0 = ∫ s in Ioc 0 t, y s 0 :=
        (scalarProj0.integral_comp_comm (hy.integrableOn ht)).symm
      rw [hy0, hlhs, integral_tsum_of_summable_integral_norm h_int_k h_sum_norm]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hy_ae] with s ⟨_, hs⟩
      rw [hs, lpWeightObsLambda_apply_zero]; rfl
    ext i; fin_cases i
    change (lpWeightObsLambda γ hγ ⟨_, hX⟩) 0 = (∫ s in Ioc 0 t, y s) 0
    rw [lpWeightObsLambda_apply_zero, hzero_coord]; rfl

end Papers.arxiv_2203_09871
